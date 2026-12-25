/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Loops
import LvccNautyProofs.Model.Cells

/-!
# `fmptn` (nautil.c:425-446), and the cell loop

```c
EMPTYSET(fix,m); EMPTYSET(mcr,m);
for (i = 0; i < n; ++i)
    if (ptn[i] <= level) { ADDELEMENT(fix,lab[i]); ADDELEMENT(mcr,lab[i]); }
    else
    {
        lmin = lab[i];
        do if (lab[++i] < lmin) lmin = lab[i]; while (ptn[i] > level);
        ADDELEMENT(mcr,lmin);
    }
```

The C walks the cells of the partition at `level`: at a cell start `i`
it is at Hex's next pair `(i, cellEnd ptn level i)`, and the round leaves
`i` at the cell's end, so `++i` is the next start (`cells_go_cons`). The
singleton test `ptn[i] <= level` is Hex's `c1 == c2` (`cellEnd_eq_self_iff`).
`CellLoop` is the outer loop's invariant for any such cell walk (also
`bestcell`'s first loop): the cells still to come are `cells.go F i`, and
the fuel suffices (`CellLoop.step`, `CellLoop.done`).

* `fmptn_fold`: Hex's `fmptn` is a fold of `fpStep` over the cells; the
  `lmin` loop is a fold of `minStep` over the cell's interior.
* `MinInv`: the `do` loop's invariant (`MinInv.start`, `MinInv.step`,
  `MinInv.done`).
-/

namespace LvccNautyProofs

open Hex.GraphIso.Nauty

/-! ### Cells -/

theorem cells_eq (ptn : Array Nat) (level n : Nat) : cells ptn level n = cells.go ptn level n n 0 := rfl

theorem cells_go_cons {ptn : Array Nat} {level n F c : Nat} (hc : c < n) :
    cells.go ptn level n (F + 1) c = (c, cellEnd ptn level c) :: cells.go ptn level n F (cellEnd ptn level c + 1) := by
  rw [cells.go, if_pos hc]

theorem cells_go_nil {ptn : Array Nat} {level n F c : Nat} (hc : ¬ c < n) : cells.go ptn level n F c = [] := by
  cases F <;> simp [cells.go, hc]

/-- A cell start's singleton test. -/
theorem cellEnd_eq_self_iff {ptn : Array Nat} {level i : Nat} (hi : i < ptn.size) :
    cellEnd ptn level i = i ↔ ¬ ptn[i]! > level := by
  constructor
  · intro h ho
    rw [cellEnd_succ_of_open hi ho] at h
    have := le_cellEnd ptn level (i + 1); omega
  · exact cellEnd_of_closed hi

/-- The cell loop's invariant at a cell start `i`: the cells still to come
are `cells.go F i`, with fuel enough to reach `n`. -/
structure CellLoop (ptn : Array Nat) (level n : Nat) (rest : List (Nat × Nat)) (F i : Nat) : Prop where
  rest_eq : cells.go ptn level n F i = rest
  fuel : n ≤ F + i

theorem CellLoop.start (ptn : Array Nat) (level n : Nat) : CellLoop ptn level n (cells ptn level n) n 0 :=
  ⟨rfl, by omega⟩

/-- At `i < n` the next cell is `(i, cellEnd i)`, and after it the loop is at `cellEnd i + 1`. -/
theorem CellLoop.step {ptn : Array Nat} {level n : Nat} {rest : List (Nat × Nat)} {F i : Nat}
    (h : CellLoop ptn level n rest F i) (hi : i < n) :
    ∃ rest', rest = (i, cellEnd ptn level i) :: rest' ∧ CellLoop ptn level n rest' (F - 1) (cellEnd ptn level i + 1) := by
  have hF : 0 < F := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have := h.fuel; omega
  refine ⟨cells.go ptn level n (F - 1) (cellEnd ptn level i + 1), ?_, rfl, ?_⟩
  · rw [← h.rest_eq, show F = (F - 1) + 1 by omega, cells_go_cons hi]; rfl
  · have := h.fuel; have := le_cellEnd ptn level i; omega

/-- At `i ≥ n` no cells remain. -/
theorem CellLoop.done {ptn : Array Nat} {level n : Nat} {rest : List (Nat × Nat)} {F i : Nat}
    (h : CellLoop ptn level n rest F i) (hi : ¬ i < n) : rest = [] := by
  rw [← h.rest_eq, cells_go_nil hi]

/-! ### `fmptn` as a fold -/

/-- One step of the `lmin` loop. -/
def minStep (lab : Array Nat) (lmin i : Nat) : Nat := if lab[i]! < lmin then lab[i]! else lmin

/-- One cell of the C loop. -/
def fpStep {n : Nat} (lab : Array Nat) (s : VSet n × VSet n) (c : Nat × Nat) : VSet n × VSet n :=
  if c.1 == c.2 then (s.1.insert lab[c.1]!, s.2.insert lab[c.1]!)
  else (s.1, s.2.insert ((List.range' (c.1 + 1) (c.2 - c.1)).foldl (minStep lab) lab[c.1]!))

theorem forIn_min (lab : Array Nat) (L : List Nat) (lmin : Nat) :
    (forIn L lmin (fun i l => if lab[i]! < l then pure (ForInStep.yield lab[i]!) else pure (ForInStep.yield l)) :
      Id Nat) = L.foldl (minStep lab) lmin := by
  rw [← forIn_yield_eq_foldl]
  apply forIn_congr_body
  intro i l
  simp only [minStep]
  split <;> rfl

/-- **Hex's `fmptn` as the C loop's fold over the cells.** -/
theorem fmptn_fold (lab ptn : Array Nat) (level n : Nat) :
    fmptn lab ptn level n = (cells ptn level n).foldl (fpStep lab) (VSet.empty, VSet.empty) := by
  rw [fmptn]
  simp only [forIn_range_eq, forIn_min, show ∀ a b : Nat, b + 1 - (a + 1) = b - a from fun a b => by omega]
  rw [forIn_yield_of (fpStep lab)]
  · rfl
  · intro c s
    obtain ⟨c1, c2⟩ := c
    simp only [fpStep]
    split <;> rfl

/-! ### The `lmin` loop -/

/-- The `do` loop's invariant at index `i` of the cell from `c1`: `lmin` is the
minimum of `lab[c1 .. i]`, as Hex's fold. -/
def MinInv (lab : Array Nat) (c1 i lmin : Nat) : Prop :=
  c1 ≤ i ∧ lmin = (List.range' (c1 + 1) (i - c1)).foldl (minStep lab) lab[c1]!

theorem MinInv.start (lab : Array Nat) (c1 : Nat) : MinInv lab c1 c1 lab[c1]! := ⟨Nat.le_refl _, by simp⟩

/-- `if (lab[++i] < lmin) lmin = lab[i]`. -/
theorem MinInv.step {lab : Array Nat} {c1 i lmin : Nat} (h : MinInv lab c1 i lmin) :
    MinInv lab c1 (i + 1) (minStep lab lmin (i + 1)) := by
  refine ⟨by have := h.1; omega, ?_⟩
  rw [show i + 1 - c1 = (i - c1) + 1 by have := h.1; omega, List.range'_1_concat, List.foldl_append, ← h.2,
    show c1 + 1 + (i - c1) = i + 1 by have := h.1; omega]
  rfl

/-- At the cell's end `i = c2`, `lmin` is Hex's. -/
theorem MinInv.done {lab : Array Nat} {c1 c2 lmin : Nat} (h : MinInv lab c1 c2 lmin) :
    lmin = (List.range' (c1 + 1) (c2 - c1)).foldl (minStep lab) lab[c1]! := h.2

/-- The `lmin` loop's test `ptn[i] > level` continues exactly inside the cell. -/
theorem min_loop_test {ptn : Array Nat} {level c1 i : Nat} (hend : ptn[ptn.size - 1]! ≤ level)
    (hc1 : c1 < ptn.size) (ho : ptn[c1]! > level) (hi : c1 + 1 ≤ i) (hie : i ≤ cellEnd ptn level c1) :
    (ptn[i]! > level ↔ i < cellEnd ptn level c1) := by
  constructor
  · intro hgt
    refine Nat.lt_of_le_of_ne hie fun e => ?_
    have := cellEnd_closed' hend hc1; rw [← e] at this; exact this hgt
  · intro hlt; exact cellEnd_interior (by omega) hlt

end LvccNautyProofs

/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Arrays
import HexGraphIso.Nauty.Equitable.Cells
import HexGraphIso.Nauty.Equitable.Individualize
import HexGraphIso.Nauty.Spec.Achieved

/-!
# Reading nauty's `int` arrays, and the cell walks

The C functions read `lab[i]` and `ptn[i]` as `int`s. Under `IntArr` and
`PtnArr` those reads are the Hex array's entries (`IntArr.getD`), and the
test `ptn[i] > level` is Hex's (`PtnArr.gt_iff`, for `level` below
`NAUTY_INFINITY`). Writes are `set!` (`IntArr.set`, `PtnArr.set`).

Every walk `while (ptn[j] > level) ++j` (or `while (ptn[++j] > level)`) ends at
Hex's `cellEnd`: `cellEnd j` is `j` at a closed entry and `cellEnd (j + 1)` at an
open one (HexGraphIso's `cellEnd_of_closed`, `cellEnd_succ_of_open`), and with
the last entry closed (`ptn[n-1] ≤ level`) it is below `n` (`cellEnd_lt`), so
the walk stays in the array.

Then `cheapautom` (naugraph.c:496-515): `cheapC` is its loop with the C's
`int` counter, and `cheapC_value` says it gives Hex's `cheapautom`.
-/

namespace LvccNautyProofs

open Hex.GraphIso.Nauty

/-! ### Reads and writes -/

theorem getElem!_set!_ne {α : Type} [Inhabited α] (a : Array α) {i j : Nat} (v : α) (h : i ≠ j) :
    (a.set! i v)[j]! = a[j]! := by
  simp only [Array.set!, getElem!_def, Array.getElem?_setIfInBounds, h, ite_false]

theorem getElem!_set!_self {α : Type} [Inhabited α] (a : Array α) {i : Nat} (v : α) (h : i < a.size) :
    (a.set! i v)[i]! = v := by
  simp only [Array.set!, getElem!_def, Array.getElem?_setIfInBounds, ite_true, h]

theorem IntArr.getD {cs : List Int} {a : Array Nat} (h : IntArr cs a) {i : Nat} (hi : i < a.size) :
    cs.getD i 0 = (a[i]! : Int) := by
  rw [List.getD_eq_getElem?_getD, h.2 i hi, getElem!_pos a i hi]; rfl

theorem PtnArr.getD {inf : Nat} {cs : List Int} {a : Array Nat} (h : PtnArr inf cs a) {i : Nat} (hi : i < a.size) :
    cs.getD i 0 = if inf ≤ a[i]! then nautyInfinity else (a[i]! : Int) := by
  rw [List.getD_eq_getElem?_getD, h.2 i hi, getElem!_pos a i hi]; rfl

/-- **`ptn[i] > level`** is Hex's test, for `level < inf` and `level` below `NAUTY_INFINITY`. -/
theorem PtnArr.gt_iff {inf : Nat} {cs : List Int} {a : Array Nat} (h : PtnArr inf cs a) {level i : Nat}
    (hl : level < inf) (hli : (level : Int) < nautyInfinity) (hi : i < a.size) :
    (level : Int) < cs.getD i 0 ↔ level < a[i]! := by
  rw [h.getD hi]
  by_cases hc : inf ≤ a[i]!
  · simp only [hc, if_true]; constructor <;> intro <;> omega
  · simp only [hc, if_false]; omega

theorem IntArr.set {cs : List Int} {a : Array Nat} (h : IntArr cs a) {i : Nat} (hi : i < a.size) (v : Nat) :
    IntArr (cs.set i v) (a.set! i v) := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  simp only [Array.size_set!] at hj
  rw [List.getElem?_set]
  by_cases hij : i = j
  · subst hij; simp [h.1, hi, Array.set!, Array.setIfInBounds]
  · rw [if_neg hij, h.2 j hj]
    simp [Array.set!, Array.setIfInBounds, hi, Array.getElem_set, hij]

theorem PtnArr.set {inf : Nat} {cs : List Int} {a : Array Nat} (h : PtnArr inf cs a) {i : Nat} (hi : i < a.size)
    {v : Nat} (hv : v < inf) : PtnArr inf (cs.set i v) (a.set! i v) := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  simp only [Array.size_set!] at hj
  rw [List.getElem?_set]
  by_cases hij : i = j
  · subst hij; simp [h.1, hi, Array.set!, Array.setIfInBounds, show ¬ inf ≤ v by omega]
  · rw [if_neg hij, h.2 j hj]
    simp [Array.set!, Array.setIfInBounds, hi, Array.getElem_set, hij]

/-! ### Cell walks -/

theorem le_cellEnd (ptn : Array Nat) (level i : Nat) : i ≤ cellEnd ptn level i := by
  unfold cellEnd
  suffices ∀ fuel j, j ≤ cellEnd.go ptn level fuel j from this _ _
  intro fuel
  induction fuel with
  | zero => intro j; exact Nat.le_refl _
  | succ f ih =>
    intro j
    rw [cellEnd.go]
    split
    · exact Nat.le_trans (Nat.le_succ j) (ih (j + 1))
    · exact Nat.le_refl _

/-- With the last entry closed, a walk from `i < size` ends below `size`. -/
theorem cellEnd_lt {ptn : Array Nat} {level i : Nat} (hend : ptn[ptn.size - 1]! ≤ level) (hi : i < ptn.size) :
    cellEnd ptn level i < ptn.size :=
  Nat.lt_of_le_of_lt (cellEnd_le (j := ptn.size - 1) (by omega) hend (by omega)) (by omega)

/-- The walk's end is closed. -/
theorem cellEnd_closed' {ptn : Array Nat} {level i : Nat} (hend : ptn[ptn.size - 1]! ≤ level) (hi : i < ptn.size) :
    ¬ ptn[cellEnd ptn level i]! > level := by
  have := cellEnd_closed hend hi; omega

/-- From an open entry the walk `while (ptn[++i] > level)` starts at `i + 1`, still in the array. -/
theorem succ_lt_of_open {ptn : Array Nat} {level i : Nat} (hend : ptn[ptn.size - 1]! ≤ level) (hi : i < ptn.size)
    (ho : ptn[i]! > level) : i + 1 < ptn.size := by
  refine Classical.byContradiction fun h => ?_
  have : i = ptn.size - 1 := by omega
  rw [this] at ho; omega

/-! ### `cheapautom` -/

/-- `cheapautom`'s loop as the C runs it, `k` an `int`:

```c
k = n; nnt = 0;
for (i = 0; i < n; ++i)
{ --k; if (ptn[i] > level) { ++nnt; while (ptn[++i] > level) {} } }
```

The inner walk leaves `i` at `cellEnd ptn level (i + 1)`. -/
def cheapC (ptn : Array Nat) (level n : Nat) : Nat → Nat → Int → Nat → Int × Nat
  | 0, _, k, nnt => (k, nnt)
  | fuel + 1, i, k, nnt =>
    if i < n then
      if ptn[i]! > level then cheapC ptn level n fuel (cellEnd ptn level (i + 1) + 1) (k - 1) (nnt + 1)
      else cheapC ptn level n fuel (i + 1) (k - 1) nnt
    else (k, nnt)

/-- The C's return value. -/
def cheapResult (ptn : Array Nat) (level n : Nat) : Bool :=
  let r := cheapC ptn level n n 0 n 0
  decide (r.1 ≤ r.2 + 1 ∨ r.1 ≤ 4)

theorem cheapC_eq {ptn : Array Nat} {level n : Nat} (hs : ptn.size = n) :
    ∀ fuel i (k : Nat) nnt, n ≤ k + i →
      cheapC ptn level n fuel i k nnt =
        ((((cheapautom.go ptn level fuel i k nnt).1 : Nat) : Int), (cheapautom.go ptn level fuel i k nnt).2)
  | 0, _, _, _, _ => by simp [cheapC, cheapautom.go]
  | fuel + 1, i, k, nnt, hk => by
    unfold cheapC cheapautom.go
    rw [hs]
    by_cases hi : i < n
    · simp only [hi, if_true]
      have hk1 : ((k : Int) - 1) = ((k - 1 : Nat) : Int) := by omega
      rw [hk1]
      split
      · exact cheapC_eq hs fuel _ _ _ (by have := le_cellEnd ptn level (i + 1); omega)
      · exact cheapC_eq hs fuel _ _ _ (by omega)
    · simp [hi]

/-- **`cheapautom`'s value**: the C loop's test is Hex's `cheapautom`. -/
theorem cheapC_value {ptn : Array Nat} {level n : Nat} (hs : ptn.size = n) :
    cheapResult ptn level n = cheapautom ptn level n := by
  unfold cheapResult cheapautom
  rw [cheapC_eq hs n 0 n 0 (by omega)]
  simp only
  generalize cheapautom.go ptn level n 0 n 0 = r
  obtain ⟨a, b⟩ := r
  simp only [decide_eq_decide]
  omega

end LvccNautyProofs

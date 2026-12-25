/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Cells

/-!
# `cheapautom`'s two loops, on their ghost state

For the C-side proof (`c_loop` with an invariant on the ghost values and a
measure on them). The loops (naugraph.c:496-515):

```c
for (i = 0; i < n; ++i)
{
    --k;
    if (ptn[i] > level) { ++nnt; while (ptn[++i] > level) {} }
}
```

* Outer loop, ghost `(F, i, k, nnt)`: `OutInv R` says the rest of
  `cheapC` from here is `R`, with enough fuel; measure `n + 1 - i`.
  `OutInv.closed` (a singleton cell), `OutInv.open` (after the inner loop),
  `OutInv.exit`.
* Inner loop, ghost `i`, from the open entry `i₀`: `InInv i₀ i` says the walk
  ends at `E = cellEnd ptn level (i₀ + 1)` and `i + 1 ≤ E < n`, so the read
  `ptn[++i]` is in the array; measure `E - i`. `InInv.start`, `InInv.cont`,
  `InInv.stop`.
-/

namespace LvccNautyProofs

open Hex.GraphIso.Nauty

variable {ptn : Array Nat} {level n : Nat}

/-- The outer loop's invariant at the head (`i < n` is the test). -/
structure OutInv (ptn : Array Nat) (level n : Nat) (R : Int × Nat) (F i : Nat) (k : Int) (nnt : Nat) : Prop where
  rest : cheapC ptn level n F i k nnt = R
  i_le : i ≤ n
  fuel : n ≤ F + i

theorem OutInv.start (ptn : Array Nat) (level n : Nat) :
    OutInv ptn level n (cheapC ptn level n n 0 n 0) n 0 n 0 := ⟨rfl, Nat.zero_le _, by omega⟩

/-- A singleton cell: `ptn[i] <= level`, then `++i`. -/
theorem OutInv.closed {R : Int × Nat} {F i : Nat} {k : Int} {nnt : Nat} (h : OutInv ptn level n R F i k nnt)
    (hi : i < n) (hc : ¬ ptn[i]! > level) : OutInv ptn level n R (F - 1) (i + 1) (k - 1) nnt := by
  have hF : 0 < F := by have := h.fuel; omega
  refine ⟨?_, hi, by have := h.fuel; omega⟩
  have e := h.rest
  rw [show F = (F - 1) + 1 by omega, cheapC, if_pos hi, if_neg hc] at e
  exact e

/-- An open cell: after the inner loop leaves `i` at `cellEnd (i + 1)`, then `++i`. -/
theorem OutInv.open {R : Int × Nat} {F i : Nat} {k : Int} {nnt : Nat} (hs : ptn.size = n)
    (hend : ptn[ptn.size - 1]! ≤ level) (h : OutInv ptn level n R F i k nnt) (hi : i < n) (ho : ptn[i]! > level) :
    OutInv ptn level n R (F - 1) (cellEnd ptn level (i + 1) + 1) (k - 1) (nnt + 1) := by
  have hF : 0 < F := by have := h.fuel; omega
  have h1 := succ_lt_of_open hend (by omega) ho
  have h2 := cellEnd_lt (level := level) hend h1
  have h3 := le_cellEnd ptn level (i + 1)
  refine ⟨?_, by omega, by have := h.fuel; omega⟩
  have e := h.rest
  rw [show F = (F - 1) + 1 by omega, cheapC, if_pos hi, if_pos ho] at e
  exact e

/-- The exit, `i == n`: the result is the current `(k, nnt)`. -/
theorem OutInv.exit {R : Int × Nat} {F i : Nat} {k : Int} {nnt : Nat} (h : OutInv ptn level n R F i k nnt)
    (hi : ¬ i < n) : R = (k, nnt) := by
  have e := h.rest
  cases F with
  | zero => exact e.symm
  | succ F => rw [cheapC, if_neg hi] at e; exact e.symm

/-- The outer measure decreases on both rounds. -/
theorem out_measure_closed {i : Nat} (hi : i < n) : n + 1 - (i + 1) < n + 1 - i := by omega

theorem out_measure_open (i : Nat) (hi : i < n) : n + 1 - (cellEnd ptn level (i + 1) + 1) < n + 1 - i := by
  have := le_cellEnd ptn level (i + 1); omega

/-- The inner loop's invariant at its head (before `ptn[++i]`). -/
structure InInv (ptn : Array Nat) (level i₀ i : Nat) : Prop where
  ends : cellEnd ptn level (i + 1) = cellEnd ptn level (i₀ + 1)
  room : i + 1 ≤ cellEnd ptn level (i₀ + 1)
  lt : cellEnd ptn level (i₀ + 1) < ptn.size

theorem InInv.start (hend : ptn[ptn.size - 1]! ≤ level) {i₀ : Nat} (hi : i₀ < ptn.size) (ho : ptn[i₀]! > level) :
    InInv ptn level i₀ i₀ :=
  ⟨rfl, le_cellEnd ptn level (i₀ + 1), cellEnd_lt hend (succ_lt_of_open hend hi ho)⟩

/-- `ptn[++i]` is in the array. -/
theorem InInv.read_lt {i₀ i : Nat} (h : InInv ptn level i₀ i) : i + 1 < ptn.size := by
  have := h.room; have := h.lt; omega

/-- `ptn[i + 1] > level`: the loop goes on, and `E - i` decreases. -/
theorem InInv.cont {i₀ i : Nat} (h : InInv ptn level i₀ i) (ho : ptn[i + 1]! > level) :
    InInv ptn level i₀ (i + 1) ∧ cellEnd ptn level (i₀ + 1) - (i + 1) < cellEnd ptn level (i₀ + 1) - i := by
  have e := cellEnd_succ_of_open h.read_lt ho
  have hr := h.ends
  rw [e] at hr
  have := le_cellEnd ptn level (i + 1 + 1)
  exact ⟨⟨hr, by omega, h.lt⟩, by omega⟩

/-- `ptn[i + 1] <= level`: the loop stops with `i + 1` the cell's end. -/
theorem InInv.stop {i₀ i : Nat} (h : InInv ptn level i₀ i) (hc : ¬ ptn[i + 1]! > level) :
    i + 1 = cellEnd ptn level (i₀ + 1) := by
  rw [← h.ends, cellEnd_of_closed h.read_lt hc]

end LvccNautyProofs

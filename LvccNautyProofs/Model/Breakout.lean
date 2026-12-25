/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.SetOps
import LvccNautyProofs.Model.Cells

/-!
# `breakout` (nautil.c:613-633)

```c
EMPTYSET(active,m);
ADDELEMENT(active,tc);
i = tc; prev = tv;
do { next = lab[i]; lab[i++] = prev; prev = next; } while (prev != tv);
ptn[tc] = level;
```

The `do` loop is Hex's `breakout.go` step for step (`next == tv` is the
loop's exit test on the new `prev`). Its invariant (`BInv`) carries the
Hex result as `breakout.go F lab i prev` for the remaining fuel `F`, with
`tv` still ahead at `j ≥ i` (untouched, since the loop writes only below
`i`). `BInv.step` is one round, `BInv.stop` the exit, and the fuel never
runs out because `j < size` (`BInv.fuel_pos`).

`active` is `EMPTYSET` then `ADDELEMENT`: `breakout_active`.
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

variable {tv : Nat}

/-- The loop's invariant: the Hex result `R` is the rest of the Hex walk
from the C state `(lab, i, prev)` with fuel `F`; `tv` is still at `j`. -/
structure BInv (tv : Nat) (R : Array Nat) (lab : Array Nat) (i prev F j : Nat) : Prop where
  rest : breakout.go tv F lab i prev = R
  i_le : i ≤ j
  j_lt : j < lab.size
  at_j : lab[j]! = tv
  fuel : lab.size + 1 ≤ F + i

/-- The start: `i = tc`, `prev = tv`, fuel `size + 1`. -/
theorem BInv.start {lab : Array Nat} {tc j : Nat} (h1 : tc ≤ j) (h2 : j < lab.size) (h3 : lab[j]! = tv) :
    BInv tv (breakout.go tv (lab.size + 1) lab tc tv) lab tc tv (lab.size + 1) j :=
  ⟨rfl, h1, h2, h3, by omega⟩

theorem BInv.fuel_pos {R lab : Array Nat} {i prev F j : Nat} (h : BInv tv R lab i prev F j) : 0 < F := by
  have := h.fuel; have := h.i_le; have := h.j_lt; omega

theorem BInv.i_lt {R lab : Array Nat} {i prev F j : Nat} (h : BInv tv R lab i prev F j) : i < lab.size :=
  Nat.lt_of_le_of_lt h.i_le h.j_lt

/-- One round that does not exit: `next = lab[i] ≠ tv`. -/
theorem BInv.step {R lab : Array Nat} {i prev F j : Nat} (h : BInv tv R lab i prev F j) (hn : lab[i]! ≠ tv) :
    BInv tv R (lab.set! i prev) (i + 1) lab[i]! (F - 1) j := by
  have hF := h.fuel_pos
  have hij : i ≠ j := fun e => hn (e ▸ h.at_j)
  refine ⟨?_, by have := h.i_le; omega, by simp [h.j_lt], ?_, by simp; have := h.fuel; omega⟩
  · have e := h.rest
    rw [show F = (F - 1) + 1 by omega, breakout.go] at e
    simpa [hn] using e
  · rw [getElem!_set!_ne _ _ hij]; exact h.at_j

/-- The exit round: `next = lab[i] = tv`, and the result is the array with `lab[i] = prev`. -/
theorem BInv.stop {R lab : Array Nat} {i prev F j : Nat} (h : BInv tv R lab i prev F j) (hn : lab[i]! = tv) :
    R = lab.set! i prev := by
  have hF := h.fuel_pos
  have e := h.rest
  rw [show F = (F - 1) + 1 by omega, breakout.go] at e
  simpa [hn] using e.symm

/-- `active` after `EMPTYSET` and `ADDELEMENT(active, tc)`: Hex's `{tc}`. -/
theorem breakout_active {n : Nat} {ws : List (BitVec 64)} (hl : ws.length = Graphs.words n) {tc : Nat}
    (htc : tc < n) : Rep n (addEl (zeroFrom ws 0) tc) (VSet.empty.insert tc) := by
  rw [zeroFrom_zero hl]
  exact (rep_empty n).addEl htc

/-- The pieces of Hex's `breakout`. -/
theorem breakout_eq (n : Nat) (lab ptn : Array Nat) (level tc tv : Nat) :
    breakout n lab ptn level tc tv = (breakout.go tv (lab.size + 1) lab tc tv, ptn.set! tc level, VSet.empty.insert tc) :=
  rfl

end LvccNautyProofs

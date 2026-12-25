/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Breakout
import LvccNautyProofs.Model.SetLoop

/-!
# `breakout`'s loops, on their ghost state

For the C-side proof, in the shape of `CheapLoop`.

* `EMPTYSET(active, m)`: `EmptyInv` (`SetLoop`); then `ADDELEMENT(active,
  tc)` writes word `tc / 64` (`addEl_word_lt`), and the set is `{tc}`
  (`breakout_active`).
* The `do` loop, ghost `(lab, i, prev, F)` with `tv` at `j`: `BInv` of
  `Breakout`; measure `F`. The body reads and writes `lab[i]`, inside the
  array (`BInv.i_lt`); `BInv.round` is a body followed by a true test
  (`prev != tv`), `BInv.stop` one followed by a false test.
* `ptn[tc] = level`: `breakout_ptn`.
* `breakout_start`: the spec's premises give `BInv.start`.
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

variable {tv : Nat}

/-- A round whose test `prev != tv` holds: the invariant again, with `F` smaller. -/
theorem BInv.round {R lab : Array Nat} {i prev F j : Nat} (h : BInv tv R lab i prev F j) (hn : lab[i]! ≠ tv) :
    BInv tv R (lab.set! i prev) (i + 1) lab[i]! (F - 1) j ∧ F - 1 < F :=
  ⟨h.step hn, by have := h.fuel_pos; omega⟩

/-- The C write `lab[i++] = prev` on the cells, inside the array. -/
theorem BInv.write {R lab : Array Nat} {i prev F j : Nat} {cs : List Int} (h : BInv tv R lab i prev F j)
    (hc : IntArr cs lab) : i < cs.length ∧ IntArr (cs.set i prev) (lab.set! i prev) :=
  ⟨by rw [hc.1]; exact h.i_lt, hc.set h.i_lt prev⟩

/-- The spec's premises start the loop (`i = tc`, `prev = tv`). -/
theorem breakout_start {n : Nat} {lab : Array Nat} {tc : Nat} (hs : lab.size = n)
    (hj : ∃ j, tc ≤ j ∧ j < n ∧ lab[j]! = tv) :
    ∃ j, BInv tv (breakout.go tv (lab.size + 1) lab tc tv) lab tc tv (lab.size + 1) j := by
  obtain ⟨j, h1, h2, h3⟩ := hj
  exact ⟨j, BInv.start h1 (hs ▸ h2) h3⟩

/-- `ptn[tc] = level`. -/
theorem breakout_ptn {inf : Nat} {cs : List Int} {ptn : Array Nat} (h : PtnArr inf cs ptn) {tc level : Nat}
    (htc : tc < ptn.size) (hl : level < inf) : tc < cs.length ∧ PtnArr inf (cs.set tc level) (ptn.set! tc level) :=
  ⟨by rw [h.1]; exact htc, h.set htc hl⟩

end LvccNautyProofs

/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Fmptn
import LvccNautyProofs.Model.SetLoop

/-!
# `fmptn`'s loops, on their ghost state

For the C-side proof, in the shape of `CheapLoop`. The ghost sets are the
Hex values `(fix, mcr)` the C words represent (`Rep`, kept by `Rep.addEl`
for each `ADDELEMENT`, whose word is inside the set by `addEl_word_lt`).
`EMPTYSET` on each is `EmptyInv` (`SetLoop`). Premises: `ptn.size = n`,
`ptn[n-1] <= level` (the spec's `PtnClosed`), `lab[i] < n` (`IsPerm`).

* The cell loop, ghost `(done, rest, F, i, s)`: `FInv` says the cells done
  and to come split Hex's `cells`, and `s` is the fold of `fpStep` over the
  cells done; measure `n - i`. `FInv.start`, `FInv.closed` (`ptn[i] <=
  level`), `FInv.open` (after the `do` loop leaves `i` at the cell's end),
  `FInv.exit` (Hex's `fmptn`).
* The `do` loop of an open cell from `c1`, ghost `(i, lmin)` before
  `++i`: `LInv` says `lmin` is the minimum so far (`MinInv`), `i` is inside
  the cell and `lmin < n`; measure `cellEnd c1 - i`. `LInv.start`,
  `LInv.round` (the reads `lab[i+1]` and `ptn[i+1]` are below `n`; the test
  continues iff `i + 1 < cellEnd c1`), `LInv.cont`, `LInv.stop`.
-/

namespace LvccNautyProofs

open Hex.GraphIso.Nauty

variable {lab ptn : Array Nat} {level n : Nat}

/-- At the head of `for (i = 0; i < n; ++i)`, at a cell start `i`. -/
structure FInv (lab ptn : Array Nat) (level n : Nat) (done rest : List (Nat × Nat)) (F i : Nat)
    (s : VSet n × VSet n) : Prop where
  split : done ++ rest = cells ptn level n
  loop : CellLoop ptn level n rest F i
  acc : s = done.foldl (fpStep lab) (VSet.empty, VSet.empty)
  i_le : i ≤ n

theorem FInv.start (lab ptn : Array Nat) (level n : Nat) :
    FInv lab ptn level n [] (cells ptn level n) n 0 (VSet.empty, VSet.empty) :=
  ⟨rfl, CellLoop.start ptn level n, rfl, Nat.zero_le _⟩

theorem FInv.next {done rest : List (Nat × Nat)} {F i : Nat} {s : VSet n × VSet n}
    (h : FInv lab ptn level n done rest F i s) (hs : ptn.size = n) (hend : ptn[n - 1]! ≤ level) (hi : i < n) :
    ∃ rest', FInv lab ptn level n (done ++ [(i, cellEnd ptn level i)]) rest' (F - 1) (cellEnd ptn level i + 1)
      (fpStep lab s (i, cellEnd ptn level i)) := by
  obtain ⟨rest', hr, hl⟩ := h.loop.step hi
  have := cellEnd_lt (level := level) (i := i) (by rw [hs]; exact hend) (by omega)
  refine ⟨rest', ⟨by rw [← h.split, hr]; simp, hl, ?_, by omega⟩⟩
  rw [List.foldl_append, ← h.acc]; rfl

/-- A singleton cell (`ptn[i] <= level`): both sets get `lab[i]`, then `++i`; `n - i` decreases. -/
theorem FInv.closed {done rest : List (Nat × Nat)} {F i : Nat} {s : VSet n × VSet n}
    (h : FInv lab ptn level n done rest F i s) (hs : ptn.size = n) (hend : ptn[n - 1]! ≤ level) (hi : i < n)
    (hc : ¬ ptn[i]! > level) :
    (∃ rest', FInv lab ptn level n (done ++ [(i, i)]) rest' (F - 1) (i + 1) (s.1.insert lab[i]!, s.2.insert lab[i]!)) ∧
      n - (i + 1) < n - i := by
  have he := (cellEnd_eq_self_iff (by omega)).mpr hc
  obtain ⟨rest', h'⟩ := h.next hs hend hi
  rw [he] at h'
  exact ⟨⟨rest', by simpa [fpStep] using h'⟩, by omega⟩

/-- An open cell, after the `do` loop with `lmin` Hex's minimum, then `++i`; `n - i` decreases. -/
theorem FInv.open {done rest : List (Nat × Nat)} {F i : Nat} {s : VSet n × VSet n}
    (h : FInv lab ptn level n done rest F i s) (hs : ptn.size = n) (hend : ptn[n - 1]! ≤ level) (hi : i < n)
    (ho : ptn[i]! > level) {lmin : Nat}
    (hm : lmin = (List.range' (i + 1) (cellEnd ptn level i - i)).foldl (minStep lab) lab[i]!) :
    (∃ rest', FInv lab ptn level n (done ++ [(i, cellEnd ptn level i)]) rest' (F - 1) (cellEnd ptn level i + 1)
      (s.1, s.2.insert lmin)) ∧ n - (cellEnd ptn level i + 1) < n - i := by
  have hne : cellEnd ptn level i ≠ i := fun e => ((cellEnd_eq_self_iff (by omega)).mp e) ho
  obtain ⟨rest', h'⟩ := h.next hs hend hi
  have hfp : fpStep lab s (i, cellEnd ptn level i) = (s.1, s.2.insert lmin) := by
    simp [fpStep, Ne.symm hne, hm]
  rw [hfp] at h'
  have := le_cellEnd ptn level i
  exact ⟨⟨rest', h'⟩, by omega⟩

/-- `i == n`: the sets are Hex's `fmptn`. -/
theorem FInv.exit {done rest : List (Nat × Nat)} {F i : Nat} {s : VSet n × VSet n}
    (h : FInv lab ptn level n done rest F i s) (hi : ¬ i < n) : s = fmptn lab ptn level n := by
  rw [fmptn_fold, h.acc, ← h.split, h.loop.done hi, List.append_nil]

/-! ### The `lmin` loop -/

/-- Before `++i` in the `do` loop of the open cell from `c1`. -/
structure LInv (lab ptn : Array Nat) (level n c1 i lmin : Nat) : Prop where
  min : MinInv lab c1 i lmin
  i_lt : i < cellEnd ptn level c1
  lmin_lt : lmin < n

theorem LInv.start (hs : ptn.size = n) (hlab : ∀ i, i < n → lab[i]! < n) {c1 : Nat} (hc1 : c1 < n)
    (ho : ptn[c1]! > level) : LInv lab ptn level n c1 c1 lab[c1]! := by
  have hne : cellEnd ptn level c1 ≠ c1 := fun e => ((cellEnd_eq_self_iff (by omega)).mp e) ho
  have := le_cellEnd ptn level c1
  exact ⟨MinInv.start lab c1, by omega, hlab c1 hc1⟩

/-- The body `if (lab[++i] < lmin) lmin = lab[i]` reads below `n`; the test
`ptn[i] > level` holds iff the new `i` is inside the cell. -/
theorem LInv.round (hs : ptn.size = n) (hend : ptn[n - 1]! ≤ level) (hlab : ∀ i, i < n → lab[i]! < n)
    {c1 i lmin : Nat} (h : LInv lab ptn level n c1 i lmin) (hc1 : c1 < n) (ho : ptn[c1]! > level) :
    i + 1 < n ∧ MinInv lab c1 (i + 1) (minStep lab lmin (i + 1)) ∧ minStep lab lmin (i + 1) < n ∧
      (ptn[i + 1]! > level ↔ i + 1 < cellEnd ptn level c1) := by
  have hE := cellEnd_lt (level := level) (i := c1) (by rw [hs]; exact hend) (by omega)
  have hi1 := h.i_lt
  refine ⟨by omega, h.min.step, ?_, min_loop_test (by rw [hs]; exact hend) (by omega) ho
    (by have := h.min.1; omega) (by omega)⟩
  unfold minStep; split
  · exact hlab _ (by omega)
  · exact h.lmin_lt

/-- The test holds: the invariant at `i + 1`, and `cellEnd c1 - i` decreases. -/
theorem LInv.cont {c1 i lmin : Nat} (h : LInv lab ptn level n c1 i lmin)
    (hm : MinInv lab c1 (i + 1) (minStep lab lmin (i + 1))) (hl : minStep lab lmin (i + 1) < n)
    (hlt : i + 1 < cellEnd ptn level c1) :
    LInv lab ptn level n c1 (i + 1) (minStep lab lmin (i + 1)) ∧
      cellEnd ptn level c1 - (i + 1) < cellEnd ptn level c1 - i :=
  ⟨⟨hm, hlt, hl⟩, by omega⟩

/-- The test fails: `i + 1` is the cell's end, and `lmin` is Hex's minimum (`FInv.open`). -/
theorem LInv.stop {c1 i lmin : Nat} (h : LInv lab ptn level n c1 i lmin)
    (hm : MinInv lab c1 (i + 1) (minStep lab lmin (i + 1))) (hge : ¬ i + 1 < cellEnd ptn level c1) :
    i + 1 = cellEnd ptn level c1 ∧
      minStep lab lmin (i + 1) = (List.range' (c1 + 1) (cellEnd ptn level c1 - c1)).foldl (minStep lab) lab[c1]! := by
  have he : i + 1 = cellEnd ptn level c1 := by have := h.i_lt; omega
  refine ⟨he, ?_⟩
  have := hm.done; rw [he] at this ⊢; exact this

end LvccNautyProofs

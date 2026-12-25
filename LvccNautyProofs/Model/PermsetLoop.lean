/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Permset
import LvccNautyProofs.Model.SetLoop

/-!
# `permset`'s loops, on their ghost state

For the C-side proof, in the shape of `CheapLoop`; the invariants are
`Permset`'s.

* `m > 1`: `EMPTYSET0(set2, m)` (`EmptyInv`), then the word loop, ghost
  `w`: `WInv` (everything below word `w` taken, `w ≤ M`); measure `M - w`.
  The `TAKEBIT` loop inside, ghost `setw = x`: `PInv` of `Permset`; measure
  `x.toNat`. `WInv.start`, `WInv.enter`, `PInv.take'`, `PInv.leave`,
  `WInv.exit`.
* `m == 1`: `*set2 = 0` is the empty set (`one_word_empty`), and the one
  `TAKEBIT` loop runs at `w = 0` (`one_word_start`, `one_word_exit`);
  `*set2 |= bit[perm[b]]` is `ADDELEMENT` at word 0 (`addEl_word0`).

`PInv.take'` gives the bounds for each round's cells: `64 w + b < n` (the
`perm` read) and `pos / 64 < M` (`ADDELEMENT0`'s word of `set2`).
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

variable {n : Nat}

theorem partImg_below_zero (s : VSet n) (perm : Array Nat) :
    partImg s perm (fun v => decide (v < 64 * 0)) = VSet.empty := by
  rw [partImg_congr s perm (Q := fun _ => false) fun v _ => by simp, partImg_false]

/-- At the head of `for (w = 0; w < m; ++w)`, `set2 = acc`. -/
structure WInv (s : VSet n) (perm : Array Nat) (w : Nat) (acc : List (BitVec 64)) : Prop where
  rep : Rep n acc (partImg s perm fun v => decide (v < 64 * w))
  w_le : w ≤ Graphs.words n

/-- After `EMPTYSET0` (`EmptyInv.exit`). -/
theorem WInv.start (s : VSet n) (perm : Array Nat) {acc : List (BitVec 64)} (h : Rep n acc VSet.empty) :
    WInv s perm 0 acc :=
  ⟨by rw [partImg_below_zero]; exact h, Nat.zero_le _⟩

/-- `w < m`: `setw = set1[w]` starts the `TAKEBIT` loop. -/
theorem WInv.enter {ws : List (BitVec 64)} {s : VSet n} {perm : Array Nat} (hr : Rep n ws s) {w : Nat}
    {acc : List (BitVec 64)} (h : WInv s perm w acc) : PInv ws s perm w (wd ws w) acc :=
  PInv.word_start hr h.rep

/-- `setw != 0`: one `TAKEBIT` round, with its cells' bounds, and `setw` decreases. -/
theorem PInv.take' {ws : List (BitVec 64)} {s : VSet n} {perm : Array Nat} (hr : Rep n ws s)
    (hp : ∀ i, i < n → perm[i]! < n) {w : Nat} {x : BitVec 64} {acc : List (BitVec 64)}
    (h : PInv ws s perm w x acc) (hx : x ≠ 0) :
    64 * w + takeB x < n ∧ perm[64 * w + takeB x]! / 64 < acc.length ∧
      PInv ws s perm w (takeRest x) (addEl acc perm[64 * w + takeB x]!) ∧ (takeRest x).toNat < x.toNat := by
  obtain ⟨h1, h2⟩ := PInv.take hr hp h hx
  exact ⟨h1, addEl_word_lt h.rep (hp _ h1), h2, take_lt hx⟩

/-- `setw == 0`: `++w`, and `M - w` decreases. -/
theorem PInv.leave {ws : List (BitVec 64)} {s : VSet n} {perm : Array Nat} {w : Nat} {acc : List (BitVec 64)}
    (h : PInv ws s perm w 0 acc) (hw : w < Graphs.words n) :
    WInv s perm (w + 1) acc ∧ Graphs.words n - (w + 1) < Graphs.words n - w :=
  ⟨⟨h.word_end, hw⟩, by omega⟩

/-- `w == m`: `set2` represents the spec's `permImage`. -/
theorem WInv.exit {s : VSet n} {perm : Array Nat} {w : Nat} {acc : List (BitVec 64)} (h : WInv s perm w acc)
    (hw : ¬ w < Graphs.words n) : Rep n acc (permImg s perm) := by
  have e : w = Graphs.words n := by have := h.w_le; omega
  exact PInv.final s perm (e ▸ h.rep)

/-- `m == 1`: `*set2 = 0` is the empty set. -/
theorem one_word_empty (h1 : Graphs.words n = 1) : Rep n [0] VSet.empty := by
  have := rep_empty n
  rw [emptyWs, h1] at this
  exact this

/-- `m == 1`: `setw = set1[0]` starts the one `TAKEBIT` loop. -/
theorem one_word_start {ws : List (BitVec 64)} {s : VSet n} {perm : Array Nat} (hr : Rep n ws s)
    (h1 : Graphs.words n = 1) : PInv ws s perm 0 (wd ws 0) [0] :=
  (WInv.start s perm (one_word_empty h1)).enter hr

/-- `m == 1`, `setw == 0`: `*set2` represents `permImage`. -/
theorem one_word_exit {ws : List (BitVec 64)} {s : VSet n} {perm : Array Nat} {acc : List (BitVec 64)}
    (h1 : Graphs.words n = 1) (h : PInv ws s perm 0 0 acc) : Rep n acc (permImg s perm) :=
  (h.leave (by omega)).1.exit (by omega)

end LvccNautyProofs

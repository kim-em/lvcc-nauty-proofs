/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Fmperm
import LvccNautyProofs.Model.SetLoop
import LvccNautyProofs.Model.OrbjoinLoop

/-!
# `fmperm`'s loops, on their ghost state

For the C-side proof, in the shape of `CheapLoop`. `fix` and `mcr` are
cleared by `EmptyInv` (`SetLoop`); `workperm` is Hex's `seen` (`SeenRep`).

* The clearing loop `for (i = n; --i >= 0;) workperm[i] = 0`, ghost `j`
  (`i = j` before `--i`): `ZeroFrom` of `Fmperm`; measure `j`
  (`ZeroFrom.round`; `ZeroFrom.done` at `j = 0`).
* The main loop, ghost `(s, i)`, `s = (fix, mcr, seen)`: `MInv` says `s`
  is the fold of `fmStep` over `0 .. i-1`; measure `n - i`. `MInv.start`,
  `MInv.step`, and the round's three cases (`fmStep_fixed`, `fmStep_new`,
  `fmStep_seen`); `MInv.exit` gives Hex's `fmperm`.
* The `do` loop, ghost `(F, seen, l)`: `CyInv` of `Fmperm`; measure `F`
  (`CyInv.round`). Its reads `perm[l]` and write `workperm[l]` are below `n`.
-/

namespace LvccNautyProofs

open Hex.GraphIso.Nauty

/-- `--i >= 0`: `workperm[j - 1] = 0`, and `j` decreases. -/
theorem ZeroFrom.round {n : Nat} {cs : List Int} {j : Nat} (h : ZeroFrom n cs j) (hj : 0 < j) (hjn : j ≤ n) :
    j - 1 < cs.length ∧ ZeroFrom n (cs.set (j - 1) 0) (j - 1) ∧ j - 1 < j := by
  have h' : ZeroFrom n cs (j - 1 + 1) := by rw [show j - 1 + 1 = j by omega]; exact h
  exact ⟨by have := h.1; omega, h'.step (by omega), by omega⟩

/-- The start of the main loop. -/
def fmInit (n : Nat) : VSet n × VSet n × Array Bool := (VSet.empty, VSet.empty, Array.replicate n false)

/-- At the head of `for (i = 0; i < n; ++i)`. -/
structure MInv (perm : Array Nat) (n : Nat) (s : VSet n × VSet n × Array Bool) (i : Nat) : Prop where
  s_eq : s = (List.range i).foldl (fmStep perm n) (fmInit n)
  i_le : i ≤ n

theorem MInv.start (perm : Array Nat) (n : Nat) : MInv perm n (fmInit n) 0 := ⟨rfl, Nat.zero_le _⟩

/-- Round `i`, and `n - i` decreases. -/
theorem MInv.step {perm : Array Nat} {n : Nat} {s : VSet n × VSet n × Array Bool} {i : Nat} (h : MInv perm n s i)
    (hi : i < n) : MInv perm n (fmStep perm n s i) (i + 1) ∧ n - (i + 1) < n - i :=
  ⟨⟨by rw [foldl_range_succ, ← h.s_eq], hi⟩, by omega⟩

theorem MInv.exit {perm : Array Nat} {n : Nat} {s : VSet n × VSet n × Array Bool} {i : Nat} (h : MInv perm n s i)
    (hi : ¬ i < n) : (s.1, s.2.1) = fmperm perm n := by
  rw [fmperm_fold, h.s_eq, show i = n by have := h.i_le; omega]; rfl

/-- `seen` keeps its size through the loop. -/
theorem cyc_size (perm : Array Nat) (i : Nat) : ∀ F (seen : Array Bool) l, (cyc perm i F seen l).1.size = seen.size
  | 0, _, _ => rfl
  | F + 1, seen, l => by
    rw [cyc]; split
    · simp
    · rw [cyc_size perm i F]; simp

theorem MInv.size {perm : Array Nat} {n : Nat} {s : VSet n × VSet n × Array Bool} {i : Nat} (h : MInv perm n s i) :
    s.2.2.size = n := by
  rw [h.s_eq]
  suffices ∀ k (t : VSet n × VSet n × Array Bool), t.2.2.size = n →
      ((List.range k).foldl (fmStep perm n) t).2.2.size = n from this i _ (by simp [fmInit])
  intro k
  induction k with
  | zero => intro t ht; exact ht
  | succ k ih =>
    intro t ht
    rw [foldl_range_succ]
    have := ih t ht
    unfold fmStep; split
    · exact this
    · split
      · rw [cyc_size]; exact this
      · exact this

/-- `perm[i] == i`: `ADDELEMENT(fix, i); ADDELEMENT(mcr, i)`. -/
theorem fmStep_fixed {perm : Array Nat} {n : Nat} {s : VSet n × VSet n × Array Bool} {i : Nat} (he : perm[i]! = i) :
    fmStep perm n s i = (s.1.insert i, s.2.1.insert i, s.2.2) := by
  simp [fmStep, he]

/-- `perm[i] != i`, `workperm[i] == 0`: the `do` loop, then `ADDELEMENT(mcr, i)`. -/
theorem fmStep_new {perm : Array Nat} {n : Nat} {s : VSet n × VSet n × Array Bool} {i : Nat} (hne : perm[i]! ≠ i)
    (hs : ¬ s.2.2[i]! = true) : fmStep perm n s i = (s.1, s.2.1.insert i, (cyc perm i n s.2.2 i).1) := by
  simp [fmStep, hne, hs]

/-- `perm[i] != i`, `workperm[i] != 0`: nothing. -/
theorem fmStep_seen {perm : Array Nat} {n : Nat} {s : VSet n × VSet n × Array Bool} {i : Nat} (hne : perm[i]! ≠ i)
    (hs : s.2.2[i]! = true) : fmStep perm n s i = s := by
  simp [fmStep, hne, hs]

/-- A `do` round that continues (`perm[l] != i`), with `F` decreasing; `l < n` for the cells. -/
theorem CyInv.round {perm : Array Nat} {n i : Nat} {R : Array Bool × Nat} {F : Nat} {seen : Array Bool} {l : Nat}
    (hp : PermN n perm) (h : CyInv perm n i R F seen l) (hne : perm[l]! ≠ i) :
    l < n ∧ CyInv perm n i R (F - 1) (seen.set! l true) perm[l]! ∧ F - 1 < F := by
  obtain ⟨d, hd1, hdF, _⟩ := h.dist
  exact ⟨h.l_lt, h.step hp hne, by omega⟩

end LvccNautyProofs

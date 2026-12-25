/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Search
import LvccNautyProofs.Spec.Specs
import HexGraphIso.Nauty.Policy.ReturnOrigin
import HexGraphIso.Nauty.Policy.Prepared

/-!
# The C facts the search invariant gives

`SearchInv` (Spec/Search) is HexGraphIso's reachable-state invariant at a
node call. This file derives from it the facts the C proofs of the search
functions need, where C and Hex would otherwise differ (Spec/Search's
table):

* `offMid_eq`: processnode's state is HexGraphIso's `prepareOther`.
* `SearchInv.leaf_lt`: an off-path leaf's exit is strictly below its level,
  so nauty.c:816's `if (rtnlevel < level) return rtnlevel;` returns exactly
  when Hex's `node false` does.
* `isPerm_of_perm_range`: a labelling that is a permutation of
  `List.range n` is `IsPerm`. It turns `RunInv.first` and `canonical` into
  the scatter's and the callees' premise.
-/

namespace LvccNautyProofs.Search

open Hex.GraphIso Hex.GraphIso.Nauty LvccNautyProofs.Spec

variable {n : Nat}

/-- processnode's state (`offMid`) is the last component of HexGraphIso's
`prepareOther` at `tcLevel` 100, with its refined cell count. -/
theorem offMid_eq (ctx : Ctx n) (level numcells : Nat) (st : Search n) :
    offMid ctx level numcells st =
      ((prepareOther ctx 100 level numcells st).1, (prepareOther ctx 100 level numcells st).2.2.2.2.2) := rfl

/-- **An off-path leaf returns strictly above its level** (nauty.c:816). -/
theorem SearchInv.leaf_lt {ctx : Ctx n} {level numcells fuel : Nat} {st : Search n}
    (h : SearchInv false ctx level numcells fuel st) {target : Nat} {short : Bool} :
    let p := offMid ctx level numcells st
    let c := classify ctx level p.1 p.2
    (leafExit c.1 level c.2).1 = .unwind target short → target < level := by
  obtain ⟨-, -, ⟨k, G, -, hpre⟩, -, -⟩ := h
  simp only [Bool.false_eq_true, ↓reduceIte] at hpre
  exact hpre.leaf_bound

/-- The leaf exit is `.done` or an unwind strictly above the level: never
`.fuel`. -/
theorem leafExit_ne_fuel {κ : Type} (leaf : Leaf) (level : Nat) (st : SearchState n κ) :
    (leafExit leaf level st).1 ≠ .fuel := by
  cases leaf <;> unfold leafExit <;> simp only [Id.run_pure, apply_ite Id.run, apply_ite Prod.fst]
  all_goals repeat' split
  all_goals first | (intro h; cases h) | (unfold pruneReturn; dsimp only; split <;> (intro h; cases h))

/-- So C's test at nauty.c:816 (`rtnlevel < level`, with `rtnlevel` the exit's
level) holds exactly for Hex's non-`.done` exits. -/
theorem SearchInv.leaf_return {ctx : Ctx n} {level numcells fuel : Nat} {st : Search n}
    (h : SearchInv false ctx level numcells fuel st) :
    let p := offMid ctx level numcells st
    let c := classify ctx level p.1 p.2
    let e := (leafExit c.1 level c.2).1
    (exitLevel level e < level ↔ e ≠ .done) := by
  intro p c e
  have hlt := fun t s => SearchInv.leaf_lt h (target := t) (short := s)
  have hnf := leafExit_ne_fuel c.1 level c.2
  generalize he : e = x at *
  cases x with
  | done => simp [exitLevel]
  | unwind t s =>
    have := hlt t s he
    simp only [exitLevel, ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
    omega
  | fuel => exact absurd he hnf

/-- A permutation of `List.range n`, as an array, is `IsPerm`. -/
theorem isPerm_of_perm_range {a : Array Nat} (h : a.toList.Perm (List.range n)) : IsPerm n a := by
  have hsz : a.size = n := by simpa using h.length_eq
  refine ⟨hsz, fun i hi => ?_, fun i j hi hj he => ?_⟩
  · have hmem : a[i]! ∈ a.toList := by
      rw [getElem!_pos a i (by omega)]; exact Array.getElem_mem_toList _
    exact List.mem_range.mp (h.mem_iff.mp hmem)
  · have hnd : a.toList.Nodup := h.symm.nodup List.nodup_range
    rw [getElem!_pos a i (by omega), getElem!_pos a j (by omega)] at he
    exact (List.Nodup.getElem_inj hnd (i := i) (j := j) (hi := by simp; omega)
      (hj := by simp; omega)).mp (by simpa using he)

/-- **The root's bounds** (for WP5): HexGraphIso's `initial` satisfies
`SearchBounds true`. -/
theorem initial_searchBounds (lab0 : Array Nat) (cellEnds : List Nat) :
    SearchBounds true (initial n lab0 cellEnds) := by
  refine ⟨Nat.le_refl _, fun h => absurd h (by decide), ?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · simp [initial]
  · simp [initial]
  · simp [initial]
  · simp [initial]
  · simp only [initial]
    rw [getElem!_pos _ i (by simpa using hi)]
    simp; omega

end LvccNautyProofs.Search

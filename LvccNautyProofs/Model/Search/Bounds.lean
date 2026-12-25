/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Search.Firstterminal
import LvccNautyProofs.Model.Search.Leaf
import LvccNautyProofs.Model.Search.Recover
import HexGraphIso.Nauty.Policy.Preserve
import HexGraphIso.Nauty.Policy.Instance
import HexGraphIso.Nauty.Policy.Bounds

/-!
# The unconditional part of `SearchBounds`, kept by the whole search

`Sized st` holds when `noncheaplevel ≥ 1` and the code and target arrays
have `n + 2` entries. Every policy operation keeps it, so HexGraphIso's
`Generic.Preserve.sound` engine carries it through every node and sweep
(`node_sized`, `sweep_sized`). The parts of `SearchBounds` it does not
cover are conditional on reachability: `allsamelevel ≥ 1` after the first
leaf, the range of `firsttc`'s entries, and `orbits`' size, which comes
from `OrbitsOk` via `Descending`.
-/

namespace LvccNautyProofs.Search

open Hex.GraphIso.Nauty

variable {n : Nat}

/-- The unconditional bounds. -/
def Sized (st : Search n) : Prop :=
  1 ≤ st.noncheaplevel ∧ st.firstcode.size = n + 2 ∧ st.canoncode.size = n + 2 ∧ st.firsttc.size = n + 2

/-- An operation that keeps the four fields' sizes and does not lower
`noncheaplevel` below 1 keeps `Sized`. -/
theorem Sized.of {st out : Search n} (h : Sized st) (h1 : 1 ≤ out.noncheaplevel)
    (h2 : out.firstcode.size = st.firstcode.size) (h3 : out.canoncode.size = st.canoncode.size)
    (h4 : out.firsttc.size = st.firsttc.size) : Sized out :=
  ⟨h1, h2.trans h.2.1, h3.trans h.2.2.1, h4.trans h.2.2.2⟩

theorem pushAuto_fields {κ : Type} (st : SearchState n κ) (p : VSet n × VSet n) :
    (pushAuto st p).noncheaplevel = st.noncheaplevel ∧ (pushAuto st p).firstcode = st.firstcode ∧
      (pushAuto st p).canoncode = st.canoncode ∧ (pushAuto st p).firsttc = st.firsttc := by
  rw [pushAuto_eq]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem leafExit_sized (leaf : Leaf) (level : Nat) (st : Search n) (h : Sized st) :
    Sized (leafExit leaf level st).2 := by
  have hp : ∀ s : Search n, Sized s → ∀ p, Sized (pushAuto s p) := fun s hs p => by
    obtain ⟨a, b, c, d⟩ := pushAuto_fields s p
    exact hs.of (a ▸ hs.1) (by rw [b]) (by rw [c]) (by rw [d])
  have hpr : ∀ s : Search n, Sized s → Sized (pruneReturn level s).2 := fun s hs => by
    unfold pruneReturn; dsimp only; split
    · exact hp s hs _
    · exact hs
  have had : ∀ s : Search n, Sized s → Sized (admit s) := fun s hs => by
    unfold admit; dsimp only
    have := hp { s with genTrace := s.genTrace.push s.workperm } hs (fmperm s.workperm n)
    exact this.of this.1 rfl rfl rfl
  cases leaf <;> unfold leafExit <;> dsimp only
  all_goals repeat' split
  all_goals first
    | exact h
    | exact (h.of h.1 rfl rfl rfl)
    | exact had _ (h.of h.1 rfl rfl rfl)
    | exact (had _ (h.of h.1 rfl rfl rfl)).of (had _ (h.of h.1 rfl rfl rfl)).1 rfl rfl rfl
    | exact hpr _ ((h.of h.1 rfl rfl rfl).of h.1 rfl (by simp [install]) rfl)
    | exact hpr _ (h.of h.1 rfl rfl rfl)
    | skip

theorem classify_sized (ctx : Ctx n) (level numcells : Nat) (st : Search n) (h : Sized st) :
    Sized (classify ctx level numcells st).2 := by
  unfold classify
  simp only [Id.run, scatter_eq]
  repeat' split
  all_goals first | exact h | exact h.of h.1 rfl rfl rfl | skip

theorem chooseTarget_sized (first : Bool) (ctx : Ctx n) (level numcells : Nat) (st : Search n) (h : Sized st) :
    Sized (chooseTarget first ctx 100 level numcells st).2.2.2 := by
  unfold chooseTarget
  simp only [Id.run]
  repeat' split
  all_goals first | exact h | exact h.of h.1 rfl rfl rfl | exact h.of h.1 rfl rfl (Array.size_setIfInBounds ..) | skip

theorem firstterminal_sized (level : Nat) (st : Search n) (h : Sized st) :
    Sized (firstterminal level st) := by
  obtain ⟨h1, -, -, -, h5, h6⟩ := firstterminal_fields level st
  rw [h6]
  refine h.of h.1 (by simp [h1]) ?_ ?_
  · change (firstterminal level st).canoncode.size = _
    rw [h5, Array.size_set!, foldl_copyAt_size]
  · simp [(firstterminal_fields level st).2.1]

theorem recover_sized (inf level : Nat) (st : Search n) (h : Sized st) :
    Sized (Hex.GraphIso.Nauty.recover inf level st) := by
  rw [recover_frame]
  refine h.of ?_ rfl rfl rfl
  change 1 ≤ (Hex.GraphIso.Nauty.recover inf level st).noncheaplevel
  rw [recover_noncheap]
  have := h.1
  split <;> omega

/-- **`Sized` is kept by every operation of the search.** -/
theorem sizedPreserve (ctx : Ctx n) (inf : Nat) :
    Generic.Preserve ctx inf 100 (Sized (n := n)) where
  visit := fun level numcells st h => h.of h.1 rfl rfl rfl
  record := fun level code st h => h.of h.1 (Array.size_setIfInBounds ..) rfl rfl
  compare := fun level code st h => by
    change Sized (compareCodes level code st)
    unfold compareCodes; simp only [Id.run]
    repeat' split
    all_goals first | exact h | exact h.of h.1 rfl rfl rfl | exact h.of h.1 rfl (Array.size_setIfInBounds ..) rfl | skip
  target := fun first level numcells st h => chooseTarget_sized first ctx level numcells st h
  terminal := fun level st h => firstterminal_sized level st h
  classify := fun level numcells st h => classify_sized ctx level numcells st h
  leaf := fun leaf level st h => leafExit_sized leaf level st h
  cheap := fun first level st h => by
    change Sized (cheapCheck first level st)
    unfold cheapCheck; split
    · exact h.of (by simp) rfl rfl rfl
    · exact h
  child := fun first level tc tv st h => by
    change Sized (child first level tc tv st)
    unfold child; dsimp only; split <;> exact h.of h.1 rfl rfl rfl
  afterChild := fun level tv st h => h.of h.1 rfl rfl rfl
  leave := fun tv st h => h.of h.1 rfl rfl rfl
  recover := fun level st h => recover_sized inf level st h
  afterSweep := fun first level size index st h => by
    change Sized (afterSweep first level size index st)
    unfold afterSweep; split
    · exact h.of h.1 rfl rfl rfl
    · exact h

/-- Every node call keeps `Sized`. -/
theorem node_sized (first : Bool) (ctx : Ctx n) (inf fuel level numcells : Nat) (st : Search n)
    (h : Sized st) : Sized (node first ctx inf 100 fuel level numcells st).2 := by
  rw [node_eq_generic]
  exact Generic.node_sound (sizedPreserve ctx inf).sound first fuel level numcells st h

/-- Every sweep keeps `Sized`. -/
theorem sweep_sized (first : Bool) (ctx : Ctx n) (inf fuel cfuel level numcells tc tv1 : Nat)
    (cursor : Option Nat) (cell : VSet n) (index : Nat) (st : Search n) (h : Sized st) :
    Sized (sweep first ctx inf 100 fuel cfuel level numcells tc tv1 cursor cell index st).2.2 := by
  rw [sweep_eq_generic]
  exact Generic.sweep_sound (sizedPreserve ctx inf).sound first fuel cfuel level numcells tc tv1 cursor cell
    index st h

end LvccNautyProofs.Search

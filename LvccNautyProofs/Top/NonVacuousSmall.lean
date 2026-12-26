/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Search.Bounds

/-!
# The small bounds along the first path and its first sibling

`Small st` collects the bounds a search state needs to be held in memory
(`NonVacuousGen.Fits`) that the search invariants (`SearchInv`,
`DefinedInv`) do not give: the canonical graph's size, the codes at most
`codeSentinel`, the saved labellings' sizes and entries, the workspace, and
every scalar within `n + 2` of zero. The operations the first path and its
first sibling run keep it, each at a level at most `n + 1`.
-/

namespace LvccNautyProofs.Top.NonVacuousSmall

open Hex.GraphIso.Nauty LvccNautyProofs.Search

variable {n : Nat}

/-- **The small bounds.** -/
structure Small {n : Nat} (st : Search n) : Prop where
  canong : st.canong.size = n
  samerows : st.samerows ≤ n
  firstcode : ∀ i : Nat, st.firstcode[i]! ≤ codeSentinel
  canoncode : ∀ i : Nat, st.canoncode[i]! ≤ codeSentinel
  firstlabSize : st.firstlab.size = n
  firstlab : ∀ i : Nat, i < n → st.firstlab[i]! < n
  canonlabSize : st.canonlab.size = n
  canonlab : ∀ i : Nat, i < n → st.canonlab[i]! < n
  wsCap : st.wsCap = 500
  autos : st.autos.size ≤ 500
  compLo : -1 ≤ st.compCanon
  compHi : st.compCanon ≤ 1
  eqlevFirst : st.eqlevFirst ≤ n + 1
  eqlevLo : -1 ≤ st.eqlevCanon
  eqlevHi : st.eqlevCanon ≤ n + 1
  gcaFirst : st.gcaFirst ≤ n + 1
  gcaCanon : st.gcaCanon ≤ n + 1
  canonlevel : st.canonlevel ≤ n + 1
  noncheaplevel : st.noncheaplevel ≤ n + 2
  allsamelevel : st.allsamelevel ≤ n + 1
  cosetindex : st.cosetindex < n
  stabvertex : st.stabvertex < n
  maxlevel : st.maxlevel ≤ n + 1

theorem getElem!_set!_le {a : Array Nat} {B i v : Nat} (ha : ∀ j : Nat, a[j]! ≤ B) (hv : v ≤ B) (j : Nat) :
    (a.set! i v)[j]! ≤ B := by
  by_cases hj : j < a.size
  · have hj' : j < (a.set! i v).size := by simpa using hj
    rw [getElem!_pos (a.set! i v) j hj']
    by_cases hij : i = j
    · subst hij; simp [Array.set!, hv]
    · have := ha j
      rw [getElem!_pos a j hj] at this
      simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_ne hj hij]; exact this
  · have hj' : ¬ j < (a.set! i v).size := by simpa using hj
    rw [getElem!_neg (a.set! i v) j hj']; exact Nat.zero_le _

theorem foldl_copyAt_le {src : Array Nat} {B : Nat} (hs : ∀ j : Nat, src[j]! ≤ B) :
    ∀ (l : List Nat) (r : Array Nat), (∀ j : Nat, r[j]! ≤ B) → ∀ j : Nat, (l.foldl (copyAt src) r)[j]! ≤ B
  | [], _, hr => hr
  | i :: l, _, hr => foldl_copyAt_le hs l _ (getElem!_set!_le hr (hs i))

/-- `initial`'s state is small. -/
theorem small_initial (hn : 0 < n) (lab0 : Array Nat) (cellEnds : List Nat) :
    Small (initial n lab0 cellEnds) := by
  have hrep : ∀ (k : Nat) (j : Nat), (Array.replicate k (0 : Nat))[j]! = 0 := fun k j => by
    by_cases h : j < k
    · rw [getElem!_pos (Array.replicate k (0 : Nat)) j (by simpa using h)]; simp
    · rw [getElem!_neg (Array.replicate k (0 : Nat)) j (by simpa using h)]; rfl
  refine ⟨(by simp [initial]; try omega), (by simp [initial]; try omega), fun i => ?_, fun i => ?_, (by simp [initial]; try omega), fun i _ => ?_,
    (by simp [initial]; try omega), fun i _ => ?_, rfl, (by simp [initial]; try omega), (by simp [initial]; try omega), (by simp [initial]; try omega),
    (by simp [initial]; try omega), (by simp [initial]; try omega), (by simp [initial]; try omega), (by simp [initial]; try omega), (by simp [initial]; try omega),
    (by simp [initial]; try omega), (by simp [initial]; try omega), (by simp [initial]; try omega), (by simp [initial]; try omega),
    (by simp [initial]; try omega), (by simp [initial]; try omega)⟩
  all_goals simp only [initial, hrep]
  all_goals first | exact Nat.zero_le _ | exact hn

/-! ## The operations -/

/-- Close a `Small` goal for a record update of a small state `h`: each
field is the old one, a `set!` of a bounded value, or arithmetic. -/
macro "small_close" h:ident : tactic => `(tactic| (
  obtain ⟨_, _, hfc, hcc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := $h
  constructor <;> (try dsimp only [pure]) <;>
    first
      | assumption
      | omega
      | (simp only [Int.ofNat_eq_natCast] at *; omega)
      | exact getElem!_set!_le hfc (by assumption)
      | exact getElem!_set!_le hcc (by assumption)
      | exact getElem!_set!_le hcc (by unfold codeSentinel; omega)
      | exact getElem!_set!_le hfc (by unfold codeSentinel; omega)
      | (intro i hi; simp only [*]; omega)))

theorem Small.visit {st : Search n} (h : Small st) (ctx : Ctx n) (level numcells : Nat) :
    Small (visit ctx level numcells st).2.2 := by
  cases h
  constructor <;> assumption

theorem Small.recordFirst {st : Search n} (h : Small st) {level code : Nat} (hc : code ≤ codeSentinel) :
    Small (recordFirst level code st) :=
  { h with firstcode := getElem!_set!_le h.firstcode hc }

theorem Small.compareCodes {st : Search n} (h : Small st) {level code : Nat} (hl : level ≤ n + 1)
    (hc : code ≤ codeSentinel) : Small (compareCodes level code st) := by
  unfold Hex.GraphIso.Nauty.compareCodes
  simp only [Id.run]
  repeat' split
  all_goals small_close h

theorem Small.chooseTarget {st : Search n} (h : Small st) (first : Bool) (ctx : Ctx n) (level numcells : Nat)
    (hl : level ≤ n + 1) : Small (chooseTarget first ctx 100 level numcells st).2.2.2 := by
  unfold Hex.GraphIso.Nauty.chooseTarget
  simp only [Id.run]
  repeat' split
  all_goals small_close h

theorem Small.cheapCheck {st : Search n} (h : Small st) (first : Bool) {level : Nat} (hl : level ≤ n) :
    Small (cheapCheck first level st) := by
  unfold Hex.GraphIso.Nauty.cheapCheck
  split
  all_goals small_close h

theorem Small.child {st : Search n} (h : Small st) (first : Bool) (level tc : Nat) {tv : Nat} (htv : tv < n) :
    Small (child first level tc tv st) := by
  unfold Hex.GraphIso.Nauty.child
  cases first <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals small_close h

theorem Small.afterChildFirst {st : Search n} (h : Small st) {level tv : Nat} (hl : level ≤ n + 1)
    (htv : tv < n) : Small (afterChildFirst level tv st) := by
  unfold Hex.GraphIso.Nauty.afterChildFirst
  small_close h

theorem Small.erase {st : Search n} (h : Small st) (tv : Nat) :
    Small { st with fixedpts := st.fixedpts.erase tv } := by
  small_close h

theorem Small.recover {st : Search n} (h : Small st) (inf : Nat) {level : Nat} (hl : level ≤ n) :
    Small (Hex.GraphIso.Nauty.recover inf level st) := by
  have hp : Small (recoverPtn inf level st) := by
    rw [recoverPtn_eq]; small_close h
  unfold Hex.GraphIso.Nauty.recover recoverLevels
  simp only [Id.run]
  repeat' split
  all_goals small_close hp

theorem Small.firstterminal {st : Search n} (h : Small st) {level : Nat} (hl : level ≤ n)
    (hls : st.lab.size = n) (hlv : ∀ i : Nat, i < n → st.lab[i]! < n) :
    Small (firstterminal level st) := by
  obtain ⟨-, -, -, -, h5, h6⟩ := firstterminal_fields level st
  rw [h6]
  have hfc := getElem!_set!_le (i := level + 1) h.firstcode (Nat.le_refl codeSentinel)
  have hcc := getElem!_set!_le (i := level + 1)
    (foldl_copyAt_le hfc (List.range (level + 1)) st.canoncode h.canoncode) (Nat.le_refl codeSentinel)
  rw [← h5] at hcc
  small_close h

end LvccNautyProofs.Top.NonVacuousSmall

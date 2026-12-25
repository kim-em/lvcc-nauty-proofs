/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Search.Scatter

/-!
# processnode (nauty.c:923-1056), branch by branch

The C function decides a `code` (lines 929-973), then acts on it (974-1056).
HexGraphIso's `classify` and `leafExit` follow the same tree. This file
states each C branch as an equation on Hex's functions, for the Phase 2
walk over the body to consume.

* Classification, `classify_*`: one lemma per exit of lines 929-973, under
  that branch's C condition.
* Return value, `pruneReturn_c`: lines 1039-1056 compute `newlevel` in
  `int`. Hex's `toNat` loses nothing once `allsamelevel ≥ 1` (true
  after the first leaf) and `noncheaplevel ≥ 1` (always).
* The workspace pointer, `pushAuto_slot`: `if (fmptr == worktop) fmptr -=
  2*M; …; fmptr += 2*M` writes pair slot `k`. That is the last slot when
  the store is full, else the next one, and it is Hex's `pushAuto`.
* `unsigned long` counters, `succ_mod`: `++` wraps mod `2^64`.
-/

set_option linter.deprecated false

namespace LvccNautyProofs.Search

open Hex.GraphIso.Nauty LvccNautyProofs.Spec

variable {n : Nat}

/-! ### Lines 929-973: the classification -/

/-- 929-930: `code = 4`. -/
theorem classify_bad₀ (ctx : Ctx n) (level numcells : Nat) (st : Search n)
    (h : st.eqlevFirst ≠ level ∧ st.compCanon < 0) : classify ctx level numcells st = (.bad, st) := by
  unfold classify
  simp [h.1, h.2]

/-- 931 false: `code = 0`. -/
theorem classify_internal (ctx : Ctx n) (level numcells : Nat) (st : Search n)
    (h : ¬ (st.eqlevFirst ≠ level ∧ st.compCanon < 0)) (hc : numcells ≠ n) :
    classify ctx level numcells st = (.internal, st) := by
  unfold classify
  have : ¬ (st.eqlevFirst ≠ level ∧ st.compCanon < 0) := h
  by_cases h1 : st.eqlevFirst = level
  · simp [hc, h1]
  · have h2 : ¬ st.compCanon < 0 := fun h2 => h ⟨h1, h2⟩
    simp [h2, hc]

/-- 933-941: `code = 1`, the scatter through `firstlab` passing the test. -/
theorem classify_autoFirst (ctx : Ctx n) (level numcells : Nat) (st : Search n)
    (hc : numcells = n) (he : st.eqlevFirst = level)
    (ht : (scatter st.firstlab st).gcaFirst ≥ (scatter st.firstlab st).noncheaplevel ∨
      isautom ctx (scatter st.firstlab st).workperm = true) :
    classify ctx level numcells st = (.autoFirst, scatter st.firstlab st) := by
  unfold classify
  have ht' : (decide ((scatter st.firstlab st).gcaFirst ≥ (scatter st.firstlab st).noncheaplevel) ||
      isautom ctx (scatter st.firstlab st).workperm) = true := by
    rcases ht with h | h <;> simp [h]
  simp only [he, hc, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    Id.run, ht']
  rfl

/-- The state classification reaches line 942 in, with `code` still 0: the
scatter through `firstlab` when `eqlev_first == level` (whose test failed),
else unchanged. -/
def afterFirst (level : Nat) (st : Search n) : Search n :=
  if st.eqlevFirst == level then scatter st.firstlab st else st

/-- Lines 942-973 on the state `s` (`afterFirst`): the canonical comparison
and its three outcomes. `testcanlab` (957) runs only when `comp_canon == 0`
and `level >= canonlevel`. -/
def canonTail (ctx : Ctx n) (level : Nat) (s : Search n) : Leaf × Search n := Id.run do
  let mut st := s
  let mut sr := 0
  if st.compCanon == 0 then
    if level < st.canonlevel then
      st := { st with compCanon := 1 }
    else
      st := { st with
        canong := updatecan ctx st.canong st.canonlab st.samerows
        samerows := n }
      let (c, s) := testcanlab ctx st.canong st.lab
      st := { st with compCanon := c }
      sr := s
  if st.compCanon == 0 then
    st := scatter st.canonlab st
    return (.autoCanon, st)
  else if st.compCanon > 0 then
    return (.better sr, st)
  else
    return (.bad, st)

/-- 942-973: a leaf (`numcells == n`) that is not code 4 at 929 and not
code 1 follows `canonTail`. -/
theorem classify_tail (ctx : Ctx n) (level numcells : Nat) (st : Search n)
    (h : ¬ (st.eqlevFirst ≠ level ∧ st.compCanon < 0)) (hc : numcells = n)
    (ht : st.eqlevFirst = level →
      ¬ ((scatter st.firstlab st).gcaFirst ≥ (scatter st.firstlab st).noncheaplevel ∨
        isautom ctx (scatter st.firstlab st).workperm = true)) :
    classify ctx level numcells st = canonTail ctx level (afterFirst level st) := by
  unfold classify canonTail afterFirst
  have hguard : (st.eqlevFirst != level && decide (st.compCanon < 0)) = false := by
    by_cases h1 : st.eqlevFirst = level
    · simp [h1]
    · have h2 : ¬ st.compCanon < 0 := fun h2 => h ⟨h1, h2⟩
      simp [h2]
  by_cases he : st.eqlevFirst = level
  · have ht' := ht he
    have hf : (decide ((scatter st.firstlab st).gcaFirst ≥ (scatter st.firstlab st).noncheaplevel) ||
        isautom ctx (scatter st.firstlab st).workperm) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨fun h => ht' (.inl h), by simpa using fun h => ht' (.inr h)⟩
    simp only [hc, he, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, beq_self_eq_true, hf,
      Bool.false_and]
  · simp only [hguard, hc, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false,
      show (st.eqlevFirst == level) = false by simpa using he]

/-! ### Lines 1039-1056: the return level, in `int` -/

/-- `pushAuto` changes only the store. -/
theorem pushAuto_eq {κ : Type} (st : SearchState n κ) (pair : VSet n × VSet n) :
    pushAuto st pair = { st with autos := (pushAuto st pair).autos } := by
  unfold pushAuto; split <;> rfl

/-- `newlevel` (1051-1052) in C's `int` arithmetic. -/
def cNewlevel (noncheap allsame eqlevCanon : Int) : Int :=
  let save := if allsame > eqlevCanon then allsame - 1 else eqlevCanon
  if noncheap ≤ save then noncheap - 1 else save

/-- Lines 1039-1056: the C return value is Hex's target, and the flag is
Hex's short flag, once `allsamelevel ≥ 1` and `noncheaplevel ≥ 1`. -/
theorem pruneReturn_c {κ : Type} (level : Nat) (st : SearchState n κ) (ha : 1 ≤ st.allsamelevel)
    (hc : 1 ≤ st.noncheaplevel) :
    let v := cNewlevel st.noncheaplevel st.allsamelevel st.eqlevCanon
    0 ≤ v ∧ (pruneReturn level st).1 = .unwind v.toNat (level != st.noncheaplevel && v != (st.gcaFirst : Int)) := by
  intro v
  have hv : 0 ≤ v := by
    simp only [v, cNewlevel]
    by_cases h1 : (st.allsamelevel : Int) > st.eqlevCanon
    · rw [if_pos h1]
      by_cases h2 : (st.noncheaplevel : Int) ≤ st.allsamelevel - 1
      · rw [if_pos h2]; omega
      · rw [if_neg h2]; omega
    · rw [if_neg h1]
      by_cases h2 : (st.noncheaplevel : Int) ≤ st.eqlevCanon
      · rw [if_pos h2]; omega
      · rw [if_neg h2]; omega
  refine ⟨hv, ?_⟩
  unfold pruneReturn
  dsimp only
  split
  · rw [pushAuto_eq]; rfl
  · rfl

/-- The exit level of an unwind is its target, so a nonnegative `int` round-trips. -/
theorem exitLevel_unwind (level t : Nat) (s : Bool) : exitLevel level (.unwind t s) = t := rfl

/-! ### The workspace pointer -/

/-- The pair slot nauty.c:981-983 (and 995-997, 1042-1044) writes:
`fmptr` is at slot `autos.size`, `worktop` at slot `wsCap`. -/
def pairSlot {κ : Type} (st : SearchState n κ) : Nat :=
  if st.autos.size = st.wsCap then st.wsCap - 1 else st.autos.size

/-- **`pushAuto` is the C slot write**: the store after it has the pair at
`pairSlot`, the old pairs elsewhere, and `pairSlot + 1` pairs, which is where
`fmptr` ends (`fmptr += 2*M`). -/
theorem pushAuto_slot {κ : Type} (st : SearchState n κ) (pair : VSet n × VSet n)
    (hcap : 1 ≤ st.wsCap) (_hle : st.autos.size ≤ st.wsCap) :
    (pushAuto st pair).autos.size = pairSlot st + 1 ∧
      (∀ i (h : i < (pushAuto st pair).autos.size), (pushAuto st pair).autos[i] =
        if i = pairSlot st then pair else st.autos[i]!) ∧
      pushAuto st pair = { st with autos := (pushAuto st pair).autos } := by
  refine ⟨?_, ?_, pushAuto_eq st pair⟩
  · unfold pushAuto pairSlot
    by_cases hf : st.autos.size = st.wsCap
    · simp [hf]; omega
    · simp [hf]
  · intro i h
    unfold pushAuto pairSlot at *
    by_cases hf : st.autos.size = st.wsCap
    · simp only [hf, beq_self_eq_true, ↓reduceIte, Array.set!, Array.size_setIfInBounds] at h ⊢
      rw [Array.getElem_setIfInBounds]
      by_cases hi : i = st.wsCap - 1
      · simp [hi]
      · rw [if_neg (fun h' => hi h'.symm), if_neg hi, getElem!_pos st.autos i (by omega)]
    · simp only [hf, ↓reduceIte, show (st.autos.size == st.wsCap) = false by simpa using hf,
        Bool.false_eq_true, Array.size_push] at h ⊢
      rw [Array.getElem_push]
      by_cases hi : i < st.autos.size
      · rw [dif_pos hi, if_neg (by omega), getElem!_pos st.autos i hi]
      · rw [dif_neg hi, if_pos (by omega)]

/-! ### `unsigned long` counters -/

/-- `++x` on an `unsigned long` holding `x mod 2^64` holds `(x + 1) mod 2^64`. -/
theorem succ_mod (x : Nat) : (x % 2 ^ 64 + 1) % 2 ^ 64 = (x + 1) % 2 ^ 64 := by
  omega

/-- `x += y` likewise (`stats->tctotal += tcellsize`, nauty.c:614, 806). -/
theorem add_mod64 (x y : Nat) : (x % 2 ^ 64 + y) % 2 ^ 64 = (x + y) % 2 ^ 64 := by
  omega

end LvccNautyProofs.Search

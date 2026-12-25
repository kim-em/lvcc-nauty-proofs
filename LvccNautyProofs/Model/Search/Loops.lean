/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Arrays

/-!
# HexGraphIso's `for i in [0 : n]` array loops as folds and maps

The search's leaf and recovery code (`recoverPtn`, `firstterminal`,
`scatter`) writes arrays in `for` loops over `[0 : n]`. These lemmas turn
each loop into a `List.foldl` over `List.range n`, and the pointwise and
copying loops into closed forms, so that the C loops' results can be
compared with them cell by cell.
-/

set_option linter.deprecated false

namespace LvccNautyProofs.Search

/-- A `for` loop over `[0 : n]` in `Id` is the same loop over `List.range n`. -/
theorem forIn_range_eq {β : Type} (n : Nat) (init : β) (f : Nat → β → Id (ForInStep β)) :
    (forIn [0:n] init f : Id β) = forIn (List.range n) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrange : List.range' [0:n].start [0:n].size [0:n].step = List.range n := by
    simp [List.range_eq_range']
  rw [hrange]

/-- A `for` loop whose body always yields is a left fold. -/
theorem forIn_yield_eq_foldl {α β : Type} (l : List α) (init : β) (f : α → β → β) :
    (forIn l init (fun a b => pure (ForInStep.yield (f a b))) : Id β) = l.foldl (fun b a => f a b) init := by
  rw [List.forIn_pure_yield_eq_foldl]; rfl

/-- The pointwise conditional update `r[i] := c` where `p r[i]`. -/
def condSet (p : Nat → Bool) (c : Nat) (r : Array Nat) (i : Nat) : Array Nat :=
  if p r[i]! then r.set! i c else r

theorem condSet_size (p : Nat → Bool) (c : Nat) (r : Array Nat) (i : Nat) :
    (condSet p c r i).size = r.size := by
  unfold condSet; split <;> simp

theorem foldl_condSet_size (p : Nat → Bool) (c : Nat) :
    ∀ (l : List Nat) (r : Array Nat), (l.foldl (condSet p c) r).size = r.size
  | [], _ => rfl
  | i :: l, r => by rw [List.foldl_cons, foldl_condSet_size p c l, condSet_size]

/-- The pointwise loop over `[0, m)`, element by element. -/
theorem foldl_condSet_get (p : Nat → Bool) (c : Nat) :
    ∀ (m : Nat) (r : Array Nat) (q : Nat),
      ((List.range m).foldl (condSet p c) r)[q]! =
        if q < m ∧ q < r.size ∧ p r[q]! then c else r[q]! := by
  intro m
  induction m with
  | zero => intro r q; simp
  | succ m ih =>
    intro r q
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsz := foldl_condSet_size p c (List.range m) r
    generalize hR : (List.range m).foldl (condSet p c) r = R at hsz
    have ihq := ih r
    rw [hR] at ihq
    unfold condSet
    rcases Decidable.em (q = m) with rfl | hne
    · have hRq : R[q]! = r[q]! := by rw [ihq q]; simp
      rw [hRq]
      by_cases hq : q < r.size
      · by_cases hp : p r[q]! = true
        · rw [if_pos hp, Array.getElem!_set!_self _ _ _ (by omega), if_pos ⟨by omega, hq, hp⟩]
        · rw [if_neg hp, hRq, if_neg (by rintro ⟨-, -, h⟩; exact hp h)]
      · have hR' : R[q]! = r[q]! := hRq
        split
        · rw [getElem!_neg _ _ (by rw [Array.size_set!]; omega), if_neg (by rintro ⟨-, h, -⟩; exact hq h)]
          rw [getElem!_neg r q (by omega)]
        · rw [hR', if_neg (by rintro ⟨-, h, -⟩; exact hq h)]
    · have hstep : (if p R[m]! = true then R.set! m c else R)[q]! = R[q]! := by
        split
        · exact Array.getElem!_set!_ne _ _ _ _ (fun h => hne h.symm)
        · rfl
      rw [hstep, ihq q]
      by_cases hc : q < m ∧ q < r.size ∧ p r[q]! = true
      · rw [if_pos hc, if_pos ⟨by omega, hc.2⟩]
      · rw [if_neg hc, if_neg (by rintro ⟨h1, h2⟩; exact hc ⟨by omega, h2⟩)]

/-- Over the whole array, the pointwise loop is a `map`. -/
theorem foldl_condSet_eq_map (p : Nat → Bool) (c : Nat) (r : Array Nat) :
    (List.range r.size).foldl (condSet p c) r = r.map (fun v => if p v then c else v) := by
  apply Array.ext
  · rw [foldl_condSet_size, Array.size_map]
  · intro q h1 h2
    have := foldl_condSet_get p c r.size r q
    rw [getElem!_pos _ q h1, getElem!_pos r q (by rwa [foldl_condSet_size] at h1)] at this
    rw [this, Array.getElem_map]
    have hq : q < r.size := by rwa [foldl_condSet_size] at h1
    by_cases hp : p r[q] = true
    · rw [if_pos ⟨hq, hq, hp⟩, if_pos hp]
    · rw [if_neg (by rintro ⟨-, -, h⟩; exact hp h), if_neg hp]

/-! ### Copies -/

/-- The copy `r[i] := src[i]`. -/
def copyAt (src r : Array Nat) (i : Nat) : Array Nat := r.set! i src[i]!

theorem foldl_copyAt_size (src : Array Nat) :
    ∀ (l : List Nat) (r : Array Nat), (l.foldl (copyAt src) r).size = r.size
  | [], _ => rfl
  | i :: l, r => by rw [List.foldl_cons, foldl_copyAt_size src l]; simp [copyAt]

theorem foldl_copyAt_get (src : Array Nat) :
    ∀ (m : Nat) (r : Array Nat) (q : Nat),
      ((List.range m).foldl (copyAt src) r)[q]! = if q < m ∧ q < r.size then src[q]! else r[q]! := by
  intro m
  induction m with
  | zero => intro r q; simp
  | succ m ih =>
    intro r q
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsz := foldl_copyAt_size src (List.range m) r
    unfold copyAt
    unfold copyAt at hsz
    rcases Decidable.em (q = m) with rfl | hne
    · by_cases hq : q < r.size
      · rw [Array.getElem!_set!_self _ _ _ (by omega), if_pos ⟨by omega, hq⟩]
      · rw [getElem!_neg _ _ (by rw [Array.size_set!]; omega), if_neg (by rintro ⟨-, h⟩; exact hq h),
          getElem!_neg r q (by omega)]
    · rw [Array.getElem!_set!_ne _ _ _ _ (fun h => hne h.symm)]
      have := ih r q
      unfold copyAt at this
      rw [this]
      by_cases hc : q < m ∧ q < r.size
      · rw [if_pos hc, if_pos ⟨by omega, hc.2⟩]
      · rw [if_neg hc, if_neg (by rintro ⟨h1, h2⟩; exact hc ⟨by omega, h2⟩)]

end LvccNautyProofs.Search

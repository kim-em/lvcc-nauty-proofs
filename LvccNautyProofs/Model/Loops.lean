/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import Init

/-!
# HexGraphIso's `for` loops as folds

HexGraphIso writes nauty's loops in `Id.run do` with `for i in [a : b]`.
These lemmas turn such a loop into a list `forIn`, and a loop that only
`yield`s into a `foldl`, so the C loop's state after `k` rounds can be
compared with a fold over the first `k` indices.
-/

namespace LvccNautyProofs

theorem forIn_range_eq {β : Type} (a b : Nat) (init : β) (f : Nat → β → Id (ForInStep β)) :
    (forIn [a : b] init f : Id β) = forIn (List.range' a (b - a)) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size]

theorem forIn_range0_eq {β : Type} (b : Nat) (init : β) (f : Nat → β → Id (ForInStep β)) :
    (forIn [: b] init f : Id β) = forIn (List.range b) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size, List.range_eq_range']

/-- A loop body that always yields is a fold. -/
theorem forIn_yield_eq_foldl {α β : Type} (l : List α) (g : β → α → β) (b : β) :
    (forIn l b (fun i b => pure (ForInStep.yield (g b i))) : Id β) = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih => rw [List.forIn_cons, List.foldl_cons]; exact ih _

/-- A loop whose body is pointwise a yield of `g` is a fold of `g`. -/
theorem forIn_yield_of {α β : Type} {l : List α} {b : β} {f : α → β → Id (ForInStep β)} (g : β → α → β)
    (h : ∀ i b, f i b = pure (ForInStep.yield (g b i))) : (forIn l b f : Id β) = l.foldl g b := by
  rw [← forIn_yield_eq_foldl]
  have : f = fun i b => pure (ForInStep.yield (g b i)) := funext fun i => funext fun b => h i b
  rw [this]

/-- `forIn` congruence in the body, pointwise. -/
theorem forIn_congr_body {α β : Type} (l : List α) (b : β) {f g : α → β → Id (ForInStep β)}
    (h : ∀ i b, f i b = g i b) : (forIn l b f : Id β) = forIn l b g := by
  have : f = g := funext fun i => funext fun b => h i b
  rw [this]

end LvccNautyProofs

/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Loops
import LvccNautyProofs.Model.Cells

/-!
# `orbjoin` (nautil.c:266-287)

```c
for (i = 0; i < n; ++i)
if (map[i] != i)
{
    j1 = orbits[i];
    while (orbits[j1] != j1) j1 = orbits[j1];
    j2 = orbits[map[i]];
    while (orbits[j2] != j2) j2 = orbits[j2];
    if (j1 < j2)      orbits[j2] = j1;
    else if (j1 > j2) orbits[j1] = j2;
}
j1 = 0;
for (i = 0; i < n; ++i)
    if ((orbits[i] = orbits[orbits[i]]) == i) ++j1;
return j1;
```

* `orbjoin_fold`: Hex's `orbjoin` is a fold of `joinStep` over `0 .. n-1`,
  then a fold of `compressStep`; each round is the C round.
* The C `while` walks never run out of Hex's fuel `n`: `ChInv` is the walk's
  invariant (`ChInv.start`, `ChInv.step`, `ChInv.stop`), from `Desc`
  (every `orbits[v] ≤ v`, the spec's premise), which both loops keep
  (`Desc.joinStep`, `Desc.compressStep`). Under `Desc` every index the C
  reads is below `n`.
-/

namespace LvccNautyProofs

open Hex.GraphIso.Nauty

/-- Follow parent pointers with `fuel` steps, stopping at a root. -/
def chase (o : Array Nat) : Nat → Nat → Nat
  | 0, j => j
  | f + 1, j => if o[j]! == j then j else chase o f o[j]!

theorem forIn_chase (o : Array Nat) :
    ∀ (l : List Nat) (j : Nat),
      (forIn l j (fun _ j => if (o[j]! == j) = true then pure (ForInStep.done j)
        else pure (ForInStep.yield o[j]!)) : Id Nat) = chase o l.length j
  | [], _ => rfl
  | _ :: l, j => by
    rw [List.forIn_cons, List.length_cons, chase]
    by_cases h : (o[j]! == j) = true
    · simp only [h, ite_true]; rfl
    · simp only [h, ite_false, Bool.false_eq_true]; exact forIn_chase o l _

/-- Round `i` of the first loop. -/
def joinStep (map : Array Nat) (n : Nat) (o : Array Nat) (i : Nat) : Array Nat :=
  if map[i]! != i then
    let a := chase o n o[i]!
    let b := chase o n o[map[i]!]!
    if a < b then o.set! b a else if a > b then o.set! a b else o
  else o

/-- Round `i` of the second loop. -/
def compressStep (s : Array Nat × Nat) (i : Nat) : Array Nat × Nat :=
  let o := s.1.set! i s.1[s.1[i]!]!
  (o, if o[i]! == i then s.2 + 1 else s.2)

/-- **Hex's `orbjoin` as the two C loops' folds.** -/
theorem orbjoin_fold (o map : Array Nat) (n : Nat) :
    orbjoin o map n = (List.range n).foldl compressStep ((List.range n).foldl (joinStep map n) o, 0) := by
  rw [orbjoin]
  simp only [forIn_range0_eq, forIn_chase, List.length_range]
  have hjoin : ∀ o : Array Nat,
      (forIn (List.range n) o (fun i o =>
        if (map[i]! != i) = true then
          (let a := chase o n o[i]!
           let b := chase o n o[map[i]!]!
           if a < b then pure (ForInStep.yield (o.set! b a))
           else if a > b then pure (ForInStep.yield (o.set! a b))
           else pure (ForInStep.yield o))
        else pure (ForInStep.yield o)) : Id (Array Nat)) =
        (List.range n).foldl (joinStep map n) o := by
    intro o
    rw [← forIn_yield_eq_foldl]
    apply forIn_congr_body
    intro i o
    simp only [joinStep]
    split <;> try rfl
    split <;> try rfl
    split <;> rfl
  simp only [bind, pure, Id.run] at hjoin ⊢
  rw [hjoin]
  change (forIn (List.range n) _ _ : Id (Array Nat × Nat)) = _
  rw [← forIn_yield_eq_foldl (List.range n) compressStep]
  apply forIn_congr_body
  intro i s
  simp only [compressStep]
  split <;> rfl

/-! ### The invariant `orbits[v] ≤ v` -/

/-- Every parent pointer is at most its vertex. -/
def Desc (o : Array Nat) (n : Nat) : Prop := o.size = n ∧ ∀ v, v < n → o[v]! ≤ v

theorem Desc.lt {o : Array Nat} {n : Nat} (h : Desc o n) {v : Nat} (hv : v < n) : o[v]! < n :=
  Nat.lt_of_le_of_lt (h.2 v hv) hv

theorem Desc.set {o : Array Nat} {n : Nat} (h : Desc o n) {p q : Nat} (hq : q < n) (hp : p ≤ q) :
    Desc (o.set! q p) n := by
  refine ⟨by simp [h.1], fun v hv => ?_⟩
  by_cases hqv : q = v
  · subst hqv; rw [getElem!_set!_self _ _ (by rw [h.1]; exact hq)]; exact hp
  · rw [getElem!_set!_ne _ _ hqv]; exact h.2 v hv

/-- The walk's invariant: the Hex root `R` is the rest of the walk from `j`
with fuel `F`, which exceeds `j`. -/
structure ChInv (o : Array Nat) (n R F j : Nat) : Prop where
  rest : chase o F j = R
  j_lt_F : j < F
  j_lt : j < n

theorem ChInv.start {o : Array Nat} {n : Nat} (h : Desc o n) {j : Nat} (hj : j < n) :
    ChInv o n (chase o n j) n j := ⟨rfl, hj, hj⟩

/-- `orbits[j] != j`: one step. -/
theorem ChInv.step {o : Array Nat} {n R F j : Nat} (hd : Desc o n) (h : ChInv o n R F j) (hne : o[j]! ≠ j) :
    ChInv o n R (F - 1) o[j]! := by
  have hlt : o[j]! < j := Nat.lt_of_le_of_ne (hd.2 j h.j_lt) hne
  refine ⟨?_, by have := h.j_lt_F; omega, hd.lt h.j_lt⟩
  have e := h.rest
  rw [show F = (F - 1) + 1 by have := h.j_lt_F; omega, chase] at e
  simpa [hne] using e

/-- `orbits[j] == j`: the walk ends at the Hex root. -/
theorem ChInv.stop {o : Array Nat} {n R F j : Nat} (h : ChInv o n R F j) (he : o[j]! = j) : R = j := by
  have e := h.rest
  rw [show F = (F - 1) + 1 by have := h.j_lt_F; omega, chase] at e
  simpa [he] using e.symm

/-- The walk ends at a root below `n`. -/
theorem chase_root {o : Array Nat} {n : Nat} (hd : Desc o n) :
    ∀ F j, j < F → j < n → o[chase o F j]! = chase o F j ∧ chase o F j < n
  | 0, _, h, _ => by omega
  | F + 1, j, hF, hj => by
    rw [chase]
    by_cases he : o[j]! = j
    · simp [he, hj]
    · simp only [he, beq_iff_eq, if_false]
      have hlt : o[j]! < j := Nat.lt_of_le_of_ne (hd.2 j hj) he
      exact chase_root hd F _ (by omega) (hd.lt hj)

theorem chase_le {o : Array Nat} {n : Nat} (hd : Desc o n) : ∀ F j, j < n → chase o F j ≤ j
  | 0, _, _ => Nat.le_refl _
  | F + 1, j, hj => by
    rw [chase]
    by_cases he : o[j]! = j
    · simp [he]
    · simp only [he, beq_iff_eq, if_false]
      exact Nat.le_trans (chase_le hd F _ (hd.lt hj)) (hd.2 j hj)

theorem Desc.join_step {o map : Array Nat} {n : Nat} (hd : Desc o n) {i : Nat} (hi : i < n) (hm : map[i]! < n) :
    Desc (LvccNautyProofs.joinStep map n o i) n := by
  have ha := chase_root hd n o[i]! (hd.lt hi) (hd.lt hi)
  have hb := chase_root hd n o[map[i]!]! (hd.lt hm) (hd.lt hm)
  unfold LvccNautyProofs.joinStep
  split
  · dsimp only
    split
    · exact hd.set hb.2 (by omega)
    · split
      · exact hd.set ha.2 (by omega)
      · exact hd
  · exact hd

theorem Desc.compress_step {s : Array Nat × Nat} {n : Nat} (hd : Desc s.1 n) {i : Nat} (hi : i < n) :
    Desc (LvccNautyProofs.compressStep s i).1 n :=
  hd.set hi (Nat.le_trans (hd.2 _ (hd.lt hi)) (hd.2 i hi))

theorem Desc.foldl_join {map : Array Nat} {n : Nat} (hm : ∀ i, i < n → map[i]! < n) :
    ∀ k o, k ≤ n → Desc o n → Desc ((List.range k).foldl (joinStep map n) o) n
  | 0, _, _, hd => hd
  | k + 1, o, hk, hd => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (Desc.foldl_join hm k o (by omega) hd).join_step (by omega) (hm k (by omega))

theorem Desc.foldl_compress {n : Nat} :
    ∀ k (s : Array Nat × Nat), k ≤ n → Desc s.1 n → Desc ((List.range k).foldl compressStep s).1 n
  | 0, _, _, hd => hd
  | k + 1, s, hk, hd => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (Desc.foldl_compress k s (by omega) hd).compress_step (by omega)

/-- **`orbjoin`'s value** (the connecting lemma): after the first loop's `n`
rounds and the second's, the C state is Hex's `orbjoin`, and every array the
C indexes is the `Desc` array, so its indices are below `n`. -/
theorem orbjoin_value {o map : Array Nat} {n : Nat} (hd : Desc o n) (hm : ∀ i, i < n → map[i]! < n) :
    let o₁ := (List.range n).foldl (joinStep map n) o
    Desc o₁ n ∧ Desc ((List.range n).foldl compressStep (o₁, 0)).1 n ∧
      orbjoin o map n = (List.range n).foldl compressStep (o₁, 0) := by
  have h1 := Desc.foldl_join hm n o (Nat.le_refl _) hd
  exact ⟨h1, Desc.foldl_compress n (_, 0) (Nat.le_refl _) h1, orbjoin_fold o map n⟩

end LvccNautyProofs

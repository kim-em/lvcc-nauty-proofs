/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Loops
import LvccNautyProofs.Model.Cells

/-!
# `fmperm` (nautil.c:379-411)

```c
EMPTYSET(fix,m); EMPTYSET(mcr,m);
for (i = n; --i >= 0;) workperm[i] = 0;
for (i = 0; i < n; ++i)
    if (perm[i] == i) { ADDELEMENT(fix,i); ADDELEMENT(mcr,i); }
    else if (workperm[i] == 0)
    {
        l = i;
        do { k = l; l = perm[l]; workperm[k] = 1; } while (l != i);
        ADDELEMENT(mcr,i);
    }
```

* `fmperm_fold`: Hex's `fmperm` is a fold of `fmStep` over `0 .. n-1`, whose
  cycle walk is `cyc` (Hex's inner loop, fuel `n`), the C `do` loop step for
  step. Hex's `seen` is the C's `workperm` read as `!= 0` (`SeenRep`).
* The `do` loop never runs out of Hex's fuel, because a permutation returns
  to `i` within `n` steps (`cycle_exists`, by pigeonhole). `CyInv` is the
  loop's invariant (`CyInv.start`, `CyInv.step`, `CyInv.stop`).
* The clearing loop: `ZeroFrom` (`ZeroFrom.start`, `ZeroFrom.step`,
  `ZeroFrom.done`).
-/

namespace LvccNautyProofs

open Hex.GraphIso.Nauty

/-- `a` is a permutation of `0 .. n-1` (the spec's `IsPerm`). -/
def PermN (n : Nat) (a : Array Nat) : Prop :=
  a.size = n ∧ (∀ i, i < n → a[i]! < n) ∧ ∀ i j, i < n → j < n → a[i]! = a[j]! → i = j

/-! ### Cycles of a permutation -/

/-- `perm` applied `k` times. -/
def iter (perm : Array Nat) : Nat → Nat → Nat
  | 0, l => l
  | k + 1, l => perm[iter perm k l]!

theorem iter_succ' (perm : Array Nat) : ∀ k l, iter perm (k + 1) l = iter perm k perm[l]!
  | 0, _ => rfl
  | k + 1, l => by rw [iter, iter_succ' perm k l]; rfl

theorem iter_lt {perm : Array Nat} {n : Nat} (hp : PermN n perm) : ∀ k l, l < n → iter perm k l < n
  | 0, _, h => h
  | k + 1, l, h => hp.2.1 _ (iter_lt hp k l h)

/-- **Pigeonhole**: `n + 1` values below `n` repeat. -/
theorem pigeonhole (f : Nat → Nat) (n : Nat) (hf : ∀ k, k ≤ n → f k < n) :
    ∃ a b, a < b ∧ b ≤ n ∧ f a = f b := by
  refine Classical.byContradiction fun hne => ?_
  have hnd : ((List.range (n + 1)).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro a b ha hb hab he
    exact hne ⟨a, b, hab, by simp at hb; omega, he⟩
  have := hnd.length_le_of_subset (l₂ := List.range n) (fun x hx => by
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    exact List.mem_range.mpr (hf k (by omega)))
  simp at this; omega

theorem iter_cancel {perm : Array Nat} {n : Nat} (hp : PermN n perm) {l : Nat} (hl : l < n) :
    ∀ a b, iter perm a l = iter perm (a + b) l → iter perm b l = l
  | 0, b, h => by rw [Nat.zero_add] at h; exact h.symm
  | a + 1, b, h => by
    rw [show a + 1 + b = (a + b) + 1 by omega, iter, iter] at h
    exact iter_cancel hp hl a b (hp.2.2 _ _ (iter_lt hp a l hl) (iter_lt hp (a + b) l hl) h)

/-- **A permutation returns to `i` within `n` steps.** -/
theorem cycle_exists {perm : Array Nat} {n : Nat} (hp : PermN n perm) {i : Nat} (hi : i < n) :
    ∃ d, 1 ≤ d ∧ d ≤ n ∧ iter perm d i = i := by
  obtain ⟨a, b, hab, hb, he⟩ := pigeonhole (fun k => iter perm k i) n fun k _ => iter_lt hp k i hi
  refine ⟨b - a, by omega, by omega, iter_cancel hp hi a (b - a) ?_⟩
  rw [show a + (b - a) = b by omega]; exact he

/-! ### Hex's `fmperm` as a fold -/

/-- The cycle walk from `l`, back to `i`, marking each vertex left. -/
def cyc (perm : Array Nat) (i : Nat) : Nat → Array Bool → Nat → Array Bool × Nat
  | 0, seen, l => (seen, l)
  | f + 1, seen, l =>
    if perm[l]! == i then (seen.set! l true, perm[l]!) else cyc perm i f (seen.set! l true) perm[l]!

theorem forIn_cyc (perm : Array Nat) (i : Nat) :
    ∀ (L : List Nat) (seen : Array Bool) (l : Nat),
      (forIn L (seen, l) (fun _ (s : Array Bool × Nat) =>
        if (perm[s.2]! == i) = true then pure (ForInStep.done (s.1.set! s.2 true, perm[s.2]!))
        else pure (ForInStep.yield (s.1.set! s.2 true, perm[s.2]!))) : Id (Array Bool × Nat)) =
        cyc perm i L.length seen l
  | [], _, _ => rfl
  | _ :: L, seen, l => by
    rw [List.forIn_cons, List.length_cons, cyc]
    by_cases h : (perm[l]! == i) = true
    · simp only [h, ite_true]; rfl
    · simp only [h, ite_false, Bool.false_eq_true]; exact forIn_cyc perm i L _ _

/-- Round `i` of the C's main loop. -/
def fmStep (perm : Array Nat) (n : Nat) (s : VSet n × VSet n × Array Bool) (i : Nat) :
    VSet n × VSet n × Array Bool :=
  if perm[i]! == i then (s.1.insert i, s.2.1.insert i, s.2.2)
  else if ¬ s.2.2[i]! = true then (s.1, s.2.1.insert i, (cyc perm i n s.2.2 i).1)
  else s

/-- **Hex's `fmperm` as the C loop's fold.** -/
theorem fmperm_fold (perm : Array Nat) (n : Nat) :
    fmperm perm n =
      let r := (List.range n).foldl (fmStep perm n) (VSet.empty, VSet.empty, Array.replicate n false)
      (r.1, r.2.1) := by
  rw [fmperm]
  simp only [forIn_range0_eq]
  have hin : ∀ (seen : Array Bool) (i : Nat),
      (forIn (List.range n) (seen, i) (fun _ (s : Array Bool × Nat) =>
        if (perm[s.2]! == i) = true then pure (ForInStep.done (s.1.set! s.2 true, perm[s.2]!))
        else pure (ForInStep.yield (s.1.set! s.2 true, perm[s.2]!))) : Id (Array Bool × Nat)) =
        cyc perm i n seen i := by
    intro seen i; rw [forIn_cyc, List.length_range]
  simp only [bind, pure, Id.run] at hin ⊢
  rw [← forIn_yield_eq_foldl]
  have hbody := forIn_congr_body (List.range n) (VSet.empty, VSet.empty, Array.replicate n false)
    (f := fun i (s : VSet n × VSet n × Array Bool) =>
      (if (perm[i]! == i) = true then ForInStep.yield (s.1.insert i, s.2.1.insert i, s.2.2)
      else if ¬s.2.2[i]! = true then
        ForInStep.yield (s.1, s.2.1.insert i,
          (forIn (List.range n) (s.2.2, i) fun _ (t : Array Bool × Nat) =>
            if (perm[t.2]! == i) = true then ForInStep.done (t.1.set! t.2 true, perm[t.2]!)
            else ForInStep.yield (t.1.set! t.2 true, perm[t.2]!) : Id (Array Bool × Nat)).1)
      else ForInStep.yield (s.1, s.2.1, s.2.2) : Id (ForInStep (VSet n × VSet n × Array Bool))))
    (g := fun i b => pure (ForInStep.yield (fmStep perm n b i))) (by
      intro i s
      obtain ⟨fix, mcr, seen⟩ := s
      simp only [fmStep]
      split
      · rfl
      · split
        · rw [← hin seen i]
          rfl
        · rfl)
  rw [← hbody]

/-! ### The C `do` loop -/

/-- The `do` loop's invariant at the top of a round: the Hex walk from `l`
with fuel `F` gives `R`, and `l` reaches `i` in `d` steps, `1 ≤ d ≤ F`. -/
structure CyInv (perm : Array Nat) (n i : Nat) (R : Array Bool × Nat) (F : Nat) (seen : Array Bool) (l : Nat) :
    Prop where
  rest : cyc perm i F seen l = R
  l_lt : l < n
  dist : ∃ d, 1 ≤ d ∧ d ≤ F ∧ iter perm d l = i

theorem CyInv.start {perm : Array Nat} {n : Nat} (hp : PermN n perm) {i : Nat} (hi : i < n) (seen : Array Bool) :
    CyInv perm n i (cyc perm i n seen i) n seen i :=
  ⟨rfl, hi, cycle_exists hp hi⟩

/-- A round that continues: `l = perm[l]` is not `i`. -/
theorem CyInv.step {perm : Array Nat} {n i : Nat} {R : Array Bool × Nat} {F : Nat} {seen : Array Bool} {l : Nat}
    (hp : PermN n perm) (h : CyInv perm n i R F seen l) (hne : perm[l]! ≠ i) :
    CyInv perm n i R (F - 1) (seen.set! l true) perm[l]! := by
  obtain ⟨d, hd1, hdF, hd⟩ := h.dist
  have hd2 : 2 ≤ d := by
    refine Classical.byContradiction fun h2 => ?_
    have : d = 1 := by omega
    subst this; exact hne hd
  refine ⟨?_, hp.2.1 _ h.l_lt, ⟨d - 1, by omega, by omega, ?_⟩⟩
  · have e := h.rest
    rw [show F = (F - 1) + 1 by omega, cyc] at e
    simpa [hne] using e
  · rw [← iter_succ', show d - 1 + 1 = d by omega]; exact hd

/-- The exit round: `l = perm[l]` is `i`. -/
theorem CyInv.stop {perm : Array Nat} {n i : Nat} {R : Array Bool × Nat} {F : Nat} {seen : Array Bool} {l : Nat}
    (h : CyInv perm n i R F seen l) (he : perm[l]! = i) : R = (seen.set! l true, perm[l]!) := by
  obtain ⟨d, hd1, hdF, _⟩ := h.dist
  have e := h.rest
  rw [show F = (F - 1) + 1 by omega, cyc] at e
  simpa [he] using e.symm

/-! ### `workperm` as `seen` -/

/-- The C's `workperm` (its first `n` cells) is Hex's `seen`: `0` for unseen, `1` for seen. -/
def SeenRep (n : Nat) (cs : List Int) (seen : Array Bool) : Prop :=
  seen.size = n ∧ n ≤ cs.length ∧ ∀ i, i < n → cs.getD i 0 = if seen[i]! then 1 else 0

theorem SeenRep.test {n : Nat} {cs : List Int} {seen : Array Bool} (h : SeenRep n cs seen) {i : Nat} (hi : i < n) :
    (cs.getD i 0 = 0) ↔ ¬ seen[i]! = true := by
  rw [h.2.2 i hi]; cases seen[i]! <;> simp

theorem SeenRep.set {n : Nat} {cs : List Int} {seen : Array Bool} (h : SeenRep n cs seen) {l : Nat} (hl : l < n) :
    SeenRep n (cs.set l 1) (seen.set! l true) := by
  refine ⟨by simp [h.1], by simp [h.2.1], fun i hi => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hli : l = i
  · subst hli; rw [getElem!_set!_self _ _ (by rw [h.1]; exact hl)]; simp [show l < cs.length by have := h.2.1; omega]
  · rw [if_neg hli, ← List.getD_eq_getElem?_getD, h.2.2 i hi, getElem!_set!_ne _ _ hli]

/-- The clearing loop `for (i = n; --i >= 0;) workperm[i] = 0`, at `j`: cells `j ..< n` are `0`. -/
def ZeroFrom (n : Nat) (cs : List Int) (j : Nat) : Prop :=
  n ≤ cs.length ∧ ∀ i, j ≤ i → i < n → cs.getD i 0 = 0

theorem ZeroFrom.start {n : Nat} {cs : List Int} (h : n ≤ cs.length) : ZeroFrom n cs n :=
  ⟨h, fun i h1 h2 => by omega⟩

theorem ZeroFrom.step {n : Nat} {cs : List Int} {j : Nat} (h : ZeroFrom n cs (j + 1)) (hj : j < n) :
    ZeroFrom n (cs.set j 0) j := by
  refine ⟨by simp [h.1], fun i h1 h2 => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hji : j = i
  · subst hji; simp [show j < cs.length by have := h.1; omega]
  · rw [if_neg hji, ← List.getD_eq_getElem?_getD]; exact h.2 i (by omega) h2

theorem ZeroFrom.done {n : Nat} {cs : List Int} (h : ZeroFrom n cs 0) : SeenRep n cs (Array.replicate n false) :=
  ⟨by simp, h.1, fun i hi => by
    rw [h.2 i (Nat.zero_le _) hi]
    simp [getElem!_def, hi]⟩

end LvccNautyProofs

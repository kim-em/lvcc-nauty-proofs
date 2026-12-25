/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Loops
import LvccNautyProofs.Model.Permset
import LvccNautyProofs.Model.Fmperm
import HexGraphIso.Nauty.Cert.CanonForm

/-!
# `testcanlab` and `updatecan` (naugraph.c:101-157)

```c
for (i = 0; i < n; ++i) workperm[lab[i]] = i;
for (i = 0, ph = canong; i < n; ++i, ph += M)
{
    permset(GRAPHROW(g,lab[i],M),workset,M,workperm);
    for (j = 0; j < M; ++j)
        if (workset[j] < ph[j])      { *samerows = i; return -1; }
        else if (workset[j] > ph[j]) { *samerows = i; return 1; }
}
*samerows = n; return 0;
```

`updatecan` builds the same `workperm`, then `permset`s rows `samerows ..
n-1` of `g^lab` into `canong`.

* `workperm`: the scatter loop leaves `workperm[j] = (invPerm lab)[j]` for
  `j < n`, for a permutation `lab` (`scatter_get`, via `perm_surj`).
  `permset` through it is Hex's `permset` through `invPerm lab`
  (`permImg_congr_perm`, `permImg_eq_permset`).
* The word comparison (`wcmp`, unsigned words, word 0 first) is
  `VSet.rowCmp` on represented sets (`wcmp_eq_rowCmp`): the first
  differing word's highest differing bit is the least differing vertex.
* `testcanlab_eq`: Hex's `testcanlab` is the first row whose comparison is
  not `.eq`; the C loop's invariant `TclInv` (`TclInv.step`, `TclInv.hit`,
  `TclInv.done`).
* `updatecan_fold`: Hex's `updatecan` is a fold of `set!` over
  `samerows .. n-1`.
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

variable {n : Nat}

/-! ### The scatter loop -/

/-- A permutation is onto. -/
theorem perm_surj {lab : Array Nat} (hp : PermN n lab) {j : Nat} (hj : j < n) : ∃ i, i < n ∧ lab[i]! = j := by
  refine Classical.byContradiction fun hne => ?_
  have hnd : ((List.range n).map (lab[·]!)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro a b ha hb hab he
    exact absurd (hp.2.2 a b (List.mem_range.mp ha) (List.mem_range.mp hb) he) (by omega)
  have := hnd.length_le_of_subset (l₂ := (List.range n).erase j) (fun x hx => by
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    refine (List.mem_erase_of_ne fun e => hne ⟨k, hk, e⟩).mpr (List.mem_range.mpr (hp.2.1 k hk)))
  rw [List.length_map, List.length_range, List.length_erase_of_mem (List.mem_range.mpr hj), List.length_range] at this
  omega

/-- The C's scatter loop on `workperm`'s cells. -/
def scatterC (lab : Array Nat) (cs : List Int) (k : Nat) : List Int :=
  (List.range k).foldl (fun (cs : List Int) (i : Nat) => cs.set lab[i]! (i : Int)) cs

theorem scatterC_length (lab : Array Nat) (cs : List Int) (k : Nat) : (scatterC lab cs k).length = cs.length := by
  unfold scatterC
  induction k generalizing cs with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append]; simp [ih]

theorem scatterC_succ (lab : Array Nat) (cs : List Int) (k : Nat) :
    scatterC lab cs (k + 1) = (scatterC lab cs k).set lab[k]! (k : Int) := by
  unfold scatterC; rw [List.range_succ, List.foldl_append]; rfl

theorem scatterC_at {lab : Array Nat} (hp : PermN n lab) {cs : List Int} (hl : n ≤ cs.length) :
    ∀ k, k ≤ n → ∀ i, i < k → (scatterC lab cs k).getD lab[i]! 0 = i
  | 0, _, _, h => absurd h (by omega)
  | k + 1, hk, i, hi => by
    rw [scatterC_succ, List.getD_eq_getElem?_getD, List.getElem?_set]
    have hlen : lab[k]! < (scatterC lab cs k).length := by
      rw [scatterC_length]; have := hp.2.1 k (by omega); omega
    by_cases hik : i = k
    · subst hik; simp [hlen]
    · have hne : lab[k]! ≠ lab[i]! := fun e => hik (hp.2.2 i k (by omega) (by omega) e.symm)
      rw [if_neg hne, ← List.getD_eq_getElem?_getD]
      exact scatterC_at hp hl k (by omega) i (by omega)

/-- **The scatter loop builds `invPerm lab`** on the first `n` cells. -/
theorem scatter_get {lab : Array Nat} (hp : PermN n lab) {cs : List Int} (hl : n ≤ cs.length) {j : Nat} (hj : j < n) :
    (scatterC lab cs n).getD j 0 = ((invPerm lab)[j]! : Int) := by
  obtain ⟨i, hi, rfl⟩ := perm_surj hp hj
  rw [scatterC_at hp hl n (Nat.le_refl _) i hi,
    getElem!_invPerm lab (fun a b ha hb => hp.2.2 a b (hp.1 ▸ ha) (hp.1 ▸ hb)) (hp.1 ▸ hi) (hp.1 ▸ hp.2.1 i hi)]

theorem invPerm_lt {lab : Array Nat} (hp : PermN n lab) {j : Nat} (hj : j < n) : (invPerm lab)[j]! < n := by
  have := getElem!_invPerm_lt (lab := lab) (by rw [hp.1]; omega) j
  rwa [hp.1] at this

/-- The image depends on the map only below `n`. -/
theorem permImg_congr_perm (s : VSet n) {p q : Array Nat} (h : ∀ v, v < n → p[v]! = q[v]!) :
    permImg s p = permImg s q := by
  refine VSet.ext fun u => ?_
  rw [permImg, permImg, VSet.mem_ofFn, VSet.mem_ofFn]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨v, hv, hs, he⟩; exact ⟨v, hv, hs, (h v hv) ▸ he⟩
  · rintro ⟨v, hv, hs, he⟩; exact ⟨v, hv, hs, (h v hv).symm ▸ he⟩

/-! ### Comparing words -/

theorem lt_of_high_bit {x y p : Nat} (hx : x.testBit p = false) (hy : y.testBit p = true)
    (hh : ∀ j, p < j → x.testBit j = y.testBit j) : x < y := by
  have e : x >>> (p + 1) = y >>> (p + 1) :=
    Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_shiftRight]; exact hh _ (by omega)
  have hx' : x % 2 ^ (p + 1) < 2 ^ p := by
    rw [Nat.mod_pow_succ]
    have : x / 2 ^ p % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hx; simp at hx; omega
    rw [this]; simp; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hy' : 2 ^ p ≤ y % 2 ^ (p + 1) := by
    rw [Nat.mod_pow_succ]
    have : y / 2 ^ p % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hy; simp at hy; omega
    rw [this]; omega
  have dx := Nat.div_add_mod x (2 ^ (p + 1))
  have dy := Nat.div_add_mod y (2 ^ (p + 1))
  rw [← Nat.shiftRight_eq_div_pow] at dx dy
  rw [e] at dx
  omega

/-- The C's word comparison from word `j`, `fuel` words. -/
def wcmp (a b : List (BitVec 64)) : Nat → Nat → Ordering
  | 0, _ => .eq
  | f + 1, j =>
    if (wd a j).toNat < (wd b j).toNat then .lt
    else if (wd a j).toNat > (wd b j).toNat then .gt
    else wcmp a b f (j + 1)

theorem wcmp_eq_of_eq (a b : List (BitVec 64)) :
    ∀ f j, (∀ k, j ≤ k → k < j + f → wd a k = wd b k) → wcmp a b f j = .eq
  | 0, _, _ => rfl
  | f + 1, j, h => by
    rw [wcmp, h j (Nat.le_refl _) (by omega)]
    simp only [Nat.lt_irrefl, if_false, gt_iff_lt]
    exact wcmp_eq_of_eq a b f (j + 1) fun k h1 h2 => h k (by omega) (by omega)

theorem wcmp_eq_of_ne (a b : List (BitVec 64)) :
    ∀ f j k, j ≤ k → k < j + f → (∀ k', j ≤ k' → k' < k → wd a k' = wd b k') → wd a k ≠ wd b k →
      wcmp a b f j = if (wd a k).toNat < (wd b k).toNat then .lt else .gt
  | 0, _, _, _, h, _, _ => by omega
  | f + 1, j, k, h1, h2, hpre, hne => by
    rw [wcmp]
    by_cases hjk : j = k
    · subst hjk
      have : (wd a j).toNat ≠ (wd b j).toNat := fun e => hne (BitVec.eq_of_toNat_eq e)
      by_cases hl : (wd a j).toNat < (wd b j).toNat
      · simp [hl]
      · simp only [hl, if_false, gt_iff_lt, show (wd b j).toNat < (wd a j).toNat by omega, if_true]
    · rw [hpre j (Nat.le_refl _) (by omega)]
      simp only [Nat.lt_irrefl, if_false, gt_iff_lt]
      exact wcmp_eq_of_ne a b f (j + 1) k (by omega) (by omega) (fun k' h1 h2 => hpre k' (by omega) h2) hne

theorem exists_least {P : Nat → Prop} : ∀ d, P d → ∃ d', P d' ∧ ∀ i, i < d' → ¬ P i := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    by_cases h : ∃ i, i < d ∧ P i
    · obtain ⟨i, hi, hpi⟩ := h; exact ih i hi hpi
    · exact ⟨d, hd, fun i hi hp => h ⟨i, hi, hp⟩⟩

/-- **The word comparison is `rowCmp`.** -/
theorem wcmp_eq_rowCmp {a b : List (BitVec 64)} {s t : VSet n} (ha : Rep n a s) (hb : Rep n b t) :
    wcmp a b (Graphs.words n) 0 = s.rowCmp t := by
  by_cases hst : s = t
  · subst hst
    rw [VSet.rowCmp_eq_iff.mpr rfl]
    exact wcmp_eq_of_eq a b _ 0 fun k _ _ => ha.wd_eq hb k
  · have hex : ∃ d, s.mem d ≠ t.mem d := Classical.byContradiction fun h =>
      hst (VSet.ext fun v => Classical.byContradiction fun hv => h ⟨v, hv⟩)
    obtain ⟨d0, hd0⟩ := hex
    obtain ⟨d, hd, hmin⟩ := exists_least (P := fun d => s.mem d ≠ t.mem d) d0 hd0
    have hagree : ∀ i, i < d → s.mem i = t.mem i := fun i hi => Classical.byContradiction (hmin i hi)
    have hdn : d < n := by
      refine Classical.byContradiction fun h => hd ?_
      rw [VSet.mem_of_ge (by omega), VSet.mem_of_ge (by omega)]
    have hk : d / 64 < Graphs.words n := div_lt_words hdn
    have hpre : ∀ k', 0 ≤ k' → k' < d / 64 → wd a k' = wd b k' := fun k' _ hk' =>
      (ha.wd_eq_iff hb k').mpr fun b' hb' => hagree _ (by omega)
    have hbit := ha.bit (d / 64) (d % 64) (Nat.mod_lt _ (by decide))
    have hbit' := hb.bit (d / 64) (d % 64) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at hbit hbit'
    have hne : wd a (d / 64) ≠ wd b (d / 64) := fun e => hd (by rw [← hbit, ← hbit', e])
    rw [wcmp_eq_of_ne a b _ 0 (d / 64) (Nat.zero_le _) (by omega) hpre hne]
    have hhigh : ∀ j, 63 - d % 64 < j → (wd a (d / 64)).toNat.testBit j = (wd b (d / 64)).toNat.testBit j := by
      intro j hj
      by_cases hj64 : j < 64
      · have e1 := ha.bit (d / 64) (63 - j) (by omega)
        have e2 := hb.bit (d / 64) (63 - j) (by omega)
        simp only [BitVec.getLsbD, show 63 - (63 - j) = j by omega] at e1 e2
        rw [e1, e2]; exact hagree _ (by omega)
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (wd a _).isLt (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (wd b _).isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp only [BitVec.getLsbD] at hbit hbit'
    cases hsd : s.mem d
    · have htd : t.mem d = true := by cases h : t.mem d <;> simp_all
      have hlt := lt_of_high_bit (hbit.trans hsd) (hbit'.trans htd) hhigh
      rw [if_pos hlt]
      exact (VSet.rowCmp_lt_iff.mpr ⟨d, hsd, htd, hagree⟩).symm
    · have htd : t.mem d = false := by cases h : t.mem d <;> simp_all
      have hgt := lt_of_high_bit (hbit'.trans htd) (hbit.trans hsd) fun j hj => (hhigh j hj).symm
      rw [if_neg (by omega)]
      exact (VSet.rowCmp_gt_iff.mpr ⟨d, hsd, htd, hagree⟩).symm

/-! ### `testcanlab`'s scan -/

/-- Row `i` of `g^lab` (HexGraphIso's `leafRow`). -/
def lrow (ctx : Ctx n) (lab : Array Nat) (i : Nat) : VSet n := ctx.g[lab[i]!]!.permset (invPerm lab)

/-- Row `i`'s outcome: stop with `(-1, i)` or `(1, i)`, or go on. -/
def tclHit (ctx : Ctx n) (canong : Array (VSet n)) (lab : Array Nat) (i : Nat) : Option (Int × Nat) :=
  match (lrow ctx lab i).rowCmp canong[i]! with
  | .lt => some (-1, i)
  | .gt => some (1, i)
  | .eq => none

/-- The first stop. -/
def firstHit {β : Type} (f : Nat → Option β) : List Nat → Option β
  | [] => none
  | a :: as => match f a with
    | some v => some v
    | none => firstHit f as

theorem forIn_tcl (ctx : Ctx n) (canong : Array (VSet n)) (lab : Array Nat) :
    ∀ L : List Nat, (forIn L ((none : Option (Int × Nat)), ()) (fun i _ =>
        testcanlab.match_1 (fun _ => Id (ForInStep (Option (Int × Nat) × Unit)))
          ((ctx.g[lab[i]!]!.permset (invPerm lab)).rowCmp canong[i]!)
          (fun _ => pure (ForInStep.done (some (-1, i), ()))) (fun _ => pure (ForInStep.done (some (1, i), ())))
          fun _ => pure (ForInStep.yield (none, ()))) : Id (Option (Int × Nat) × Unit)).1 =
      firstHit (tclHit ctx canong lab) L
  | [] => rfl
  | i :: L => by
    rw [List.forIn_cons, firstHit]
    unfold tclHit lrow
    cases (ctx.g[lab[i]!]!.permset (invPerm lab)).rowCmp canong[i]! with
    | lt => rfl
    | gt => rfl
    | eq => exact forIn_tcl ctx canong lab L

/-- **Hex's `testcanlab`** is the first stop, else `(0, n)`. -/
theorem testcanlab_eq (ctx : Ctx n) (canong : Array (VSet n)) (lab : Array Nat) :
    testcanlab ctx canong lab = (firstHit (tclHit ctx canong lab) (List.range n)).getD (0, n) := by
  rw [testcanlab]
  simp only [forIn_range0_eq]
  rw [← forIn_tcl ctx canong lab (List.range n)]
  generalize (forIn (List.range n) _ _ : Id (Option (Int × Nat) × Unit)) = r
  obtain ⟨o, _⟩ := r
  cases o <;> rfl

theorem firstHit_append {β : Type} (f : Nat → Option β) (l₁ l₂ : List Nat) (h : ∀ i ∈ l₁, f i = none) :
    firstHit f (l₁ ++ l₂) = firstHit f l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a as ih =>
    rw [List.cons_append, firstHit, h a (List.mem_cons_self ..)]
    exact ih fun i hi => h i (List.mem_cons_of_mem _ hi)

theorem range_split {i n : Nat} (hi : i < n) :
    List.range n = List.range i ++ i :: List.range' (i + 1) (n - (i + 1)) := by
  rw [List.range_eq_range', List.range_eq_range', ← List.range'_succ]
  have := @List.range'_append_1 0 i (n - (i + 1) + 1)
  rw [Nat.zero_add] at this
  rw [this]; congr 1; omega

/-- The C loop's invariant at row `i`: the rows before compared equal. -/
def TclInv (ctx : Ctx n) (canong : Array (VSet n)) (lab : Array Nat) (i : Nat) : Prop :=
  i ≤ n ∧ ∀ i', i' < i → tclHit ctx canong lab i' = none

theorem TclInv.zero (ctx : Ctx n) (canong : Array (VSet n)) (lab : Array Nat) : TclInv ctx canong lab 0 :=
  ⟨Nat.zero_le _, fun _ h => absurd h (by omega)⟩

theorem TclInv.step {ctx : Ctx n} {canong : Array (VSet n)} {lab : Array Nat} {i : Nat} (h : TclInv ctx canong lab i)
    (hi : i < n) (he : (lrow ctx lab i).rowCmp canong[i]! = .eq) : TclInv ctx canong lab (i + 1) := by
  refine ⟨hi, fun i' hi' => ?_⟩
  by_cases hii : i' = i
  · subst hii; unfold tclHit; rw [he]
  · exact h.2 i' (by omega)

theorem TclInv.hit {ctx : Ctx n} {canong : Array (VSet n)} {lab : Array Nat} {i : Nat} (h : TclInv ctx canong lab i)
    (hi : i < n) {r : Int × Nat} (hr : tclHit ctx canong lab i = some r) : testcanlab ctx canong lab = r := by
  rw [testcanlab_eq, range_split hi,
    firstHit_append _ _ _ fun i' hi' => h.2 i' (List.mem_range.mp hi'), firstHit, hr]
  rfl

theorem TclInv.done {ctx : Ctx n} {canong : Array (VSet n)} {lab : Array Nat} (h : TclInv ctx canong lab n) :
    testcanlab ctx canong lab = (0, n) := by
  rw [testcanlab_eq, show List.range n = List.range n ++ [] by simp,
    firstHit_append _ _ _ fun i' hi' => h.2 i' (List.mem_range.mp hi')]
  rfl

/-- The row comparison's outcome as the C returns it. -/
theorem tclHit_of_cmp {ctx : Ctx n} {canong : Array (VSet n)} {lab : Array Nat} {i : Nat} :
    ((lrow ctx lab i).rowCmp canong[i]! = .lt → tclHit ctx canong lab i = some (-1, i)) ∧
    ((lrow ctx lab i).rowCmp canong[i]! = .gt → tclHit ctx canong lab i = some (1, i)) := by
  constructor <;> intro h <;> unfold tclHit <;> rw [h]

/-! ### `updatecan` -/

/-- **Hex's `updatecan`** as a fold over `samerows .. n-1`. -/
theorem updatecan_fold (ctx : Ctx n) (canong : Array (VSet n)) (lab : Array Nat) (samerows : Nat) :
    updatecan ctx canong lab samerows =
      (List.range' samerows (n - samerows)).foldl (fun c i => c.set! i (lrow ctx lab i)) canong := by
  rw [updatecan]
  simp only [forIn_range_eq]
  exact forIn_yield_eq_foldl (List.range' samerows (n - samerows)) (fun (c : Array (VSet n)) i => c.set! i (lrow ctx lab i)) canong

end LvccNautyProofs

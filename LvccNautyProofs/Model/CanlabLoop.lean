/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Canlab
import LvccNautyProofs.Model.OrbjoinLoop
import LvccNautyProofs.Spec.Specs

/-!
# `testcanlab`'s and `updatecan`'s loops, on their ghost state

For the C-side proofs, in the shape of `CheapLoop`. `lab` is a permutation
(`PermN n lab`).

* The scatter loop `workperm[lab[i]] = i`, ghost `k`: `ScInv` says the
  cells are `scatterC lab cs₀ k`; measure `n - k`. `ScInv.step` (the write
  is below `n`), `ScInv.exit`: the first `n` cells represent `invPerm lab`
  (`IntArr`, the `perm` the `permset` call takes).
* The `permset` call's value is row `i` of `g^lab` (`lrow_eq`).
* The word loop, ghost `j`: `WcInv` says words below `j` are equal;
  measure `M - j`. `WcInv.step`, `WcInv.lt`, `WcInv.gt`, `WcInv.exit`,
  each giving `rowCmp` (`wcmp_eq_rowCmp`).
* `testcanlab`'s row loop: `TclInv` of `Canlab`, measure `n - i`
  (`TclInv.round`).
* `updatecan`'s row loop, ghost `(c, i)` from `samerows`: `UcInv`; measure
  `n - i`. `UcInv.start`, `UcInv.step`, `UcInv.exit`.
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

variable {n : Nat}

/-! ### The scatter loop -/

/-- At the head of `for (i = 0; i < n; ++i) workperm[lab[i]] = i`. -/
structure ScInv (lab : Array Nat) (n : Nat) (cs₀ cs : List Int) (k : Nat) : Prop where
  cs_eq : cs = scatterC lab cs₀ k
  k_le : k ≤ n
  len : n ≤ cs₀.length

theorem ScInv.start (lab : Array Nat) {cs₀ : List Int} (hl : n ≤ cs₀.length) : ScInv lab n cs₀ cs₀ 0 :=
  ⟨rfl, Nat.zero_le _, hl⟩

/-- Round `k`: the write `workperm[lab[k]]` is below `n`, and `n - k` decreases. -/
theorem ScInv.step {lab : Array Nat} (hp : PermN n lab) {cs₀ cs : List Int} {k : Nat} (h : ScInv lab n cs₀ cs k)
    (hk : k < n) : lab[k]! < n ∧ lab[k]! < cs.length ∧ ScInv lab n cs₀ (cs.set lab[k]! (k : Int)) (k + 1) ∧
      n - (k + 1) < n - k := by
  have h1 := hp.2.1 k hk
  have hl : cs.length = cs₀.length := by rw [h.cs_eq, scatterC_length]
  exact ⟨h1, by have := h.len; omega, ⟨by rw [scatterC_succ, ← h.cs_eq], hk, h.len⟩, by omega⟩

/-- The end: the first `n` cells represent `invPerm lab`. -/
theorem ScInv.exit {lab : Array Nat} (hp : PermN n lab) {cs₀ cs : List Int} {k : Nat} (h : ScInv lab n cs₀ cs k)
    (hk : ¬ k < n) : IntArr (cs.take n) (invPerm lab) := by
  have hkn : k = n := by have := h.k_le; omega
  have hl : cs.length = cs₀.length := by rw [h.cs_eq, scatterC_length]
  have hsz : (invPerm lab).size = n := by rw [invPerm_size, hp.1]
  refine ⟨by simp [hsz]; have := h.len; omega, fun j hj => ?_⟩
  have hjn : j < n := by rw [hsz] at hj; exact hj
  have hlen := h.len
  have e := scatter_get hp h.len hjn
  rw [← hkn, ← h.cs_eq] at e
  rw [List.getElem?_take, if_pos hjn, List.getElem?_eq_getElem (by omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at e
  simp only [Option.getD_some] at e
  rw [e, getElem!_pos (invPerm lab) j (by omega)]

/-- The `permset` call (its spec's `permImage` through `invPerm lab`) gives row `i` of `g^lab`. -/
theorem lrow_eq (ctx : Ctx n) {lab : Array Nat} (hp : PermN n lab) (i : Nat) :
    Spec.permImage ctx.g[lab[i]!]! (invPerm lab) = lrow ctx lab i :=
  permImg_eq_permset _ fun _ hj => invPerm_lt hp hj

/-! ### The word comparison -/

/-- At the head of `for (j = 0; j < M; ++j)`: words below `j` are equal. -/
structure WcInv (a b : List (BitVec 64)) (M j : Nat) : Prop where
  j_le : j ≤ M
  eq : ∀ k, k < j → wd a k = wd b k

theorem WcInv.start (a b : List (BitVec 64)) (M : Nat) : WcInv a b M 0 := ⟨Nat.zero_le _, fun _ h => absurd h (by omega)⟩

/-- Neither test fires: word `j` is equal; `M - j` decreases. -/
theorem WcInv.step {a b : List (BitVec 64)} {M j : Nat} (h : WcInv a b M j) (hj : j < M)
    (h1 : ¬ (wd a j).toNat < (wd b j).toNat) (h2 : ¬ (wd a j).toNat > (wd b j).toNat) :
    WcInv a b M (j + 1) ∧ M - (j + 1) < M - j := by
  refine ⟨⟨hj, fun k hk => ?_⟩, by omega⟩
  by_cases hkj : k = j
  · subst hkj; exact BitVec.eq_of_toNat_eq (by omega)
  · exact h.eq k (by omega)

theorem WcInv.cmp_of_ne {a b : List (BitVec 64)} {M j : Nat} (h : WcInv a b M j) (hj : j < M)
    (hne : (wd a j).toNat ≠ (wd b j).toNat) :
    wcmp a b M 0 = if (wd a j).toNat < (wd b j).toNat then .lt else .gt :=
  wcmp_eq_of_ne a b M 0 j (Nat.zero_le _) (by omega) (fun k _ hk => h.eq k hk)
    fun e => hne (congrArg BitVec.toNat e)

/-- `workset[j] < ph[j]`: the rows compare `.lt`. -/
theorem WcInv.lt {m : Nat} {a b : List (BitVec 64)} {s t : VSet m} (ha : Rep m a s) (hb : Rep m b t) {j : Nat}
    (h : WcInv a b (Graphs.words m) j) (hj : j < Graphs.words m) (hl : (wd a j).toNat < (wd b j).toNat) :
    s.rowCmp t = .lt := by
  rw [← wcmp_eq_rowCmp ha hb, h.cmp_of_ne hj (by omega), if_pos hl]

/-- `workset[j] > ph[j]`: the rows compare `.gt`. -/
theorem WcInv.gt {m : Nat} {a b : List (BitVec 64)} {s t : VSet m} (ha : Rep m a s) (hb : Rep m b t) {j : Nat}
    (h : WcInv a b (Graphs.words m) j) (hj : j < Graphs.words m) (hg : (wd a j).toNat > (wd b j).toNat) :
    s.rowCmp t = .gt := by
  rw [← wcmp_eq_rowCmp ha hb, h.cmp_of_ne hj (by omega), if_neg (by omega)]

/-- `j == M`: the rows compare `.eq`. -/
theorem WcInv.exit {m : Nat} {a b : List (BitVec 64)} {s t : VSet m} (ha : Rep m a s) (hb : Rep m b t) {j : Nat}
    (h : WcInv a b (Graphs.words m) j) (hj : ¬ j < Graphs.words m) : s.rowCmp t = .eq := by
  rw [← wcmp_eq_rowCmp ha hb]
  exact wcmp_eq_of_eq a b _ 0 fun k _ hk => h.eq k (by have := h.j_le; omega)

/-! ### `testcanlab`'s row loop -/

/-- A row that compares `.eq`: the invariant at `i + 1`, and `n - i` decreases. -/
theorem TclInv.round {ctx : Ctx n} {canong : Array (VSet n)} {lab : Array Nat} {i : Nat} (h : TclInv ctx canong lab i)
    (hi : i < n) (he : (lrow ctx lab i).rowCmp canong[i]! = .eq) :
    TclInv ctx canong lab (i + 1) ∧ n - (i + 1) < n - i :=
  ⟨h.step hi he, by omega⟩

/-! ### `updatecan`'s row loop -/

/-- At the head of `for (i = samerows; i < n; ++i)`. -/
structure UcInv (ctx : Ctx n) (canong : Array (VSet n)) (lab : Array Nat) (samerows : Nat) (c : Array (VSet n))
    (i : Nat) : Prop where
  c_eq : c = (List.range' samerows (i - samerows)).foldl (fun c i => c.set! i (lrow ctx lab i)) canong
  ge : samerows ≤ i
  le : i ≤ n ∨ i = samerows

theorem UcInv.start (ctx : Ctx n) (canong : Array (VSet n)) (lab : Array Nat) (samerows : Nat) :
    UcInv ctx canong lab samerows canong samerows :=
  ⟨by simp, Nat.le_refl _, Or.inr rfl⟩

/-- Row `i` of `canong` becomes row `i` of `g^lab`; `n - i` decreases. -/
theorem UcInv.step {ctx : Ctx n} {canong : Array (VSet n)} {lab : Array Nat} {samerows : Nat} {c : Array (VSet n)}
    {i : Nat} (h : UcInv ctx canong lab samerows c i) (hi : i < n) :
    UcInv ctx canong lab samerows (c.set! i (lrow ctx lab i)) (i + 1) ∧ n - (i + 1) < n - i := by
  refine ⟨⟨?_, by have := h.ge; omega, Or.inl hi⟩, by omega⟩
  rw [show i + 1 - samerows = (i - samerows) + 1 by have := h.ge; omega, List.range'_1_concat, List.foldl_append,
    ← h.c_eq, show samerows + (i - samerows) = i by have := h.ge; omega]
  rfl

theorem UcInv.exit {ctx : Ctx n} {canong : Array (VSet n)} {lab : Array Nat} {samerows : Nat} {c : Array (VSet n)}
    {i : Nat} (h : UcInv ctx canong lab samerows c i) (hi : ¬ i < n) : c = updatecan ctx canong lab samerows := by
  rw [updatecan_fold, h.c_eq]
  have := h.ge
  rcases h.le with h1 | h1
  · rw [show i = n by omega]
  · rw [show i - samerows = 0 by omega, show n - samerows = 0 by omega]

end LvccNautyProofs

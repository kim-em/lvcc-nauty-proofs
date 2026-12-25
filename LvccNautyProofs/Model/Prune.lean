/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.SetOps

/-!
# `shortprune` and `longprune` on the words

nautil.c:

```c
void shortprune(set *set1, const set *set2, int m)
{ for (i = 0; i < M; ++i) INTERSECT(set1[i],set2[i]); }

void longprune(set *tcell, set *fix, set *bottom, set *top, int m)
{
    while (bottom < top)
    {
        for (i = 0; i < M; ++i) if (NOTSUBSET(fix[i],bottom[i])) break;
        bottom += M;
        if (i == M) for (i = 0; i < M; ++i) INTERSECT(tcell[i],bottom[i]);
        bottom += M;
    }
}
```

* `andUpTo ws ws' i`: `set1` after `i` rounds of the `INTERSECT` loop
  (`andUpTo_zero`, `andUpTo_succ`, and `andUpTo_words`: all `M` rounds are
  `interWs`, which represents `inter`).
* `nsScan a b m i`: the index the `NOTSUBSET` loop stops at, from `i`
  (`nsScan_eq_iff`: it is `m` iff `fix ⊆ bottom`).
* `lpC`: the outer loop over the stored pairs, with the C tests
  (`lpC_rep`: it represents Hex's `longprune`).
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

/-! ### The `INTERSECT` loop -/

/-- `set1` after the `INTERSECT` loop's first `i` words. -/
def andUpTo (ws ws' : List (BitVec 64)) (i : Nat) : List (BitVec 64) :=
  (List.range ws.length).map fun k => if k < i then wd ws k &&& wd ws' k else wd ws k

theorem andUpTo_length (ws ws' : List (BitVec 64)) (i : Nat) : (andUpTo ws ws' i).length = ws.length := by
  simp [andUpTo]

theorem wd_andUpTo (ws ws' : List (BitVec 64)) (i k : Nat) :
    wd (andUpTo ws ws' i) k = if k < ws.length then (if k < i then wd ws k &&& wd ws' k else wd ws k) else 0 := by
  unfold wd andUpTo
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k < ws.length
  · rw [List.getElem?_range hk]; simp [hk, wd]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [hk]

theorem list_ext_wd {ws ws' : List (BitVec 64)} (hl : ws.length = ws'.length) (h : ∀ k, wd ws k = wd ws' k) :
    ws = ws' := by
  apply List.ext_getElem hl
  intro k h1 h2
  have := h k
  unfold wd at this
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] at this
  exact this

theorem wd_lt_length {ws : List (BitVec 64)} {k : Nat} (hk : ¬ k < ws.length) : wd ws k = 0 := by
  unfold wd; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem andUpTo_zero (ws ws' : List (BitVec 64)) : andUpTo ws ws' 0 = ws := by
  refine list_ext_wd (andUpTo_length _ _ _) fun k => ?_
  rw [wd_andUpTo]
  by_cases hk : k < ws.length
  · simp [hk]
  · simp [hk, wd_lt_length hk]

/-- One round: word `i` of `set1` is and-ed with word `i` of `set2`. -/
theorem andUpTo_succ (ws ws' : List (BitVec 64)) {i : Nat} (hi : i < ws.length) :
    andUpTo ws ws' (i + 1) = (andUpTo ws ws' i).set i (wd (andUpTo ws ws' i) i &&& wd ws' i) := by
  refine list_ext_wd (by simp [andUpTo_length]) fun k => ?_
  rw [wd_set (by rw [andUpTo_length]; exact hi), wd_andUpTo, wd_andUpTo, wd_andUpTo]
  by_cases hk : k = i
  · subst hk; simp [hi]
  · rw [if_neg hk]
    by_cases hk' : k < ws.length
    · simp only [hk', if_true]
      by_cases h1 : k < i
      · simp [h1, show k < i + 1 by omega]
      · simp [h1, show ¬ k < i + 1 by omega]
    · simp [hk']

theorem andUpTo_all {ws ws' : List (BitVec 64)} (hl : ws.length = ws'.length) :
    andUpTo ws ws' ws.length = interWs ws ws' := by
  refine list_ext_wd (by simp [andUpTo_length, interWs, hl]) fun k => ?_
  rw [wd_andUpTo, interWs, wd_zipWith _ (by decide) hl]
  by_cases hk : k < ws.length
  · simp [hk]
  · simp [hk, wd_lt_length hk]

/-- **`shortprune`'s value**: after all `M` rounds, `set1` represents `s1 ∩ s2`. -/
theorem shortprune_value {n : Nat} {ws ws' : List (BitVec 64)} {s t : VSet n} (h : Rep n ws s)
    (h' : Rep n ws' t) : Rep n (andUpTo ws ws' (Graphs.words n)) (s.inter t) := by
  rw [← h.1, andUpTo_all (by rw [h.1, h'.1])]
  exact h.interWs h'

/-! ### The `NOTSUBSET` loop -/

/-- The index the `NOTSUBSET` loop stops at, from word `i`, with `fuel` words left. -/
def nsScan (a b : List (BitVec 64)) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i => if wd a i &&& ~~~ wd b i ≠ 0 then i else nsScan a b fuel (i + 1)

theorem nsScan_eq_iff (a b : List (BitVec 64)) :
    ∀ fuel i, nsScan a b fuel i = i + fuel ↔ ∀ k, i ≤ k → k < i + fuel → wd a k &&& ~~~ wd b k = 0
  | 0, i => by simp [nsScan]; intro k h1 h2; omega
  | fuel + 1, i => by
    unfold nsScan
    by_cases hz : wd a i &&& ~~~ wd b i ≠ 0
    · rw [if_pos hz]
      constructor
      · intro h; omega
      · intro h; exact absurd (h i (by omega) (by omega)) hz
    · rw [if_neg hz, show i + (fuel + 1) = (i + 1) + fuel by omega, nsScan_eq_iff a b fuel (i + 1)]
      constructor
      · intro h k hk1 hk2
        by_cases hki : k = i
        · subst hki; exact Classical.byContradiction hz
        · exact h k (by omega) hk2
      · intro h k hk1 hk2; exact h k (by omega) hk2

/-- **The `NOTSUBSET` loop**: it runs to `M` iff `fix ⊆ bottom`. -/
theorem nsScan_value {n : Nat} {ws ws' : List (BitVec 64)} {s t : VSet n} (h : Rep n ws s) (h' : Rep n ws' t) :
    nsScan ws ws' (Graphs.words n) 0 = Graphs.words n ↔ s.subset t = true := by
  have e := nsScan_eq_iff ws ws' (Graphs.words n) 0
  simp only [Nat.zero_add, Nat.zero_le, true_implies] at e
  rw [e, ← h.subset_iff h']

/-! ### The pair loop -/

/-- One pair of the store: `fix` and `mcr` words. -/
abbrev Pair := List (BitVec 64) × List (BitVec 64)

/-- The pair loop of `longprune` with the C tests: `tcell` and-ed with each
pair's `mcr` whose `fix` contains `fixedpts`. -/
def lpC (m : Nat) (fx : List (BitVec 64)) (tw : List (BitVec 64)) : List Pair → List (BitVec 64)
  | [] => tw
  | p :: ps => lpC m fx (if nsScan fx p.1 m 0 = m then andUpTo tw p.2 m else tw) ps

/-- The stored pairs represent Hex's: pair `i` of words represents pair `i`. -/
def PairsRep (n : Nat) : List Pair → List (VSet n × VSet n) → Prop
  | [], [] => True
  | p :: ps, a :: autos => (Rep n p.1 a.1 ∧ Rep n p.2 a.2) ∧ PairsRep n ps autos
  | _, _ => False

/-- **`longprune`'s value**: the pair loop represents Hex's `longprune`. -/
theorem lpC_rep {n : Nat} {fx : List (BitVec 64)} {fixedpts : VSet n} (hf : Rep n fx fixedpts) :
    ∀ (ps : List Pair) (autos : List (VSet n × VSet n)) (tw : List (BitVec 64)) (tcell : VSet n),
      PairsRep n ps autos → Rep n tw tcell →
      Rep n (lpC (Graphs.words n) fx tw ps) (autos.foldl
        (fun tcell (fix, mcr) => if fixedpts.subset fix then tcell.inter mcr else tcell) tcell)
  | [], [], _, _, _, ht => ht
  | [], _ :: _, _, _, hp, _ => hp.elim
  | _ :: _, [], _, _, hp, _ => hp.elim
  | p :: ps, a :: autos, tw, tcell, hp, ht => by
      obtain ⟨⟨h1, h2⟩, hps⟩ := hp
      simp only [lpC, List.foldl_cons]
      apply lpC_rep hf ps autos _ _ hps
      by_cases hs : fixedpts.subset a.1 = true
      · rw [if_pos ((nsScan_value hf h1).mpr hs)]
        simp only [hs, if_true]
        exact shortprune_value ht h2
      · rw [if_neg (fun e => hs ((nsScan_value hf h1).mp e))]
        simp only [hs]
        exact ht

theorem longprune_value {n : Nat} {fx tw : List (BitVec 64)} {fixedpts tcell : VSet n} (hf : Rep n fx fixedpts)
    (ht : Rep n tw tcell) {ps : List Pair} {autos : Array (VSet n × VSet n)} (hp : PairsRep n ps autos.toList) :
    Rep n (lpC (Graphs.words n) fx tw ps) (longprune tcell fixedpts autos) := by
  unfold longprune
  rw [← Array.foldl_toList]
  exact lpC_rep hf ps autos.toList tw tcell hp ht

end LvccNautyProofs

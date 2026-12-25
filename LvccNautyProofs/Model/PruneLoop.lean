/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Prune
import LvccNautyProofs.Spec.State

/-!
# `shortprune`'s and `longprune`'s loops, on their ghost state

For the C-side proofs (a loop rule with an invariant on the ghost values and
a measure on them), in the shape of `CheapLoop`. `M = words n ≥ 1`.

* The `INTERSECT` loop (`shortprune`, and `longprune`'s second inner loop),
  ghost `i`: `AndInv a b cur i` says `set1`'s words are `andUpTo a b i`;
  measure `M - i`. `AndInv.start`, `AndInv.step` (`set1[i] &= set2[i]`),
  `AndInv.exit`.
* The `NOTSUBSET` loop, ghost `i`: `NsInv a b i` says the loop's value from
  here is the value from `0`; measure `M - i`. `NsInv.start`, `NsInv.step`
  (the word is clear), `NsInv.brk` (it is not: the value is `i`),
  `NsInv.exit` (the value is `M`).
* The pair loop, ghost `k` (pairs done, `bottom = bw + 16 M k` at the
  head): `PairInv` says `tcell`'s words are `lpC` of the first `k` pairs;
  measure `K - k`. `PairInv.start`, `PairInv.step`, `PairInv.exit`;
  `bottom < top` is `k < K` (`pair_test`).
* `StoreAt.pairs`: the store's words, as the `Pair` list `lpC` runs on.

The cell offsets are word offsets inside `SetAt`/`StoreAt` ranges
(`word_off_lt`); nothing here uses a block's alignment.
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty VerifiedCC VerifiedCC.C Spec

/-- Word `i < M` of an `M`-word set at `off` is the cell at `off + 8 i`, inside the set's range. -/
theorem word_off_lt {off M i : Nat} (hi : i < M) : off + 8 * i + 8 ≤ off + 8 * M := by omega

theorem wd_eq_getElem {ws : List (BitVec 64)} {i : Nat} (hi : i < ws.length) : wd ws i = ws[i] := by
  unfold wd; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-! ### The `INTERSECT` loop -/

/-- At the head of `for (i = 0; i < M; ++i) INTERSECT(set1[i], set2[i])`. -/
structure AndInv (a b cur : List (BitVec 64)) (i : Nat) : Prop where
  cur_eq : cur = andUpTo a b i
  i_le : i ≤ a.length

theorem AndInv.start (a b : List (BitVec 64)) : AndInv a b a 0 := ⟨(andUpTo_zero a b).symm, Nat.zero_le _⟩

theorem AndInv.length {a b cur : List (BitVec 64)} {i : Nat} (h : AndInv a b cur i) : cur.length = a.length := by
  rw [h.cur_eq, andUpTo_length]

/-- Word `i` of `set1` is still `a`'s, before round `i`. -/
theorem AndInv.wd_cur {a b cur : List (BitVec 64)} {i : Nat} (h : AndInv a b cur i) (hi : i < a.length) :
    wd cur i = wd a i := by
  rw [h.cur_eq, wd_andUpTo]; simp [hi]

/-- One round: `set1[i] &= set2[i]`, and `M - i` decreases. -/
theorem AndInv.step {a b cur : List (BitVec 64)} {i : Nat} (h : AndInv a b cur i) (hi : i < a.length) :
    AndInv a b (cur.set i (wd cur i &&& wd b i)) (i + 1) ∧ a.length - (i + 1) < a.length - i := by
  refine ⟨⟨?_, hi⟩, by omega⟩
  rw [andUpTo_succ a b hi, ← h.cur_eq]

theorem AndInv.exit {a b cur : List (BitVec 64)} {i : Nat} (h : AndInv a b cur i) (hi : ¬ i < a.length) :
    cur = andUpTo a b a.length := by
  rw [h.cur_eq, show i = a.length by have := h.i_le; omega]

/-- **`shortprune`'s loop exit**: `set1` represents `s ∩ t`. -/
theorem AndInv.exit_rep {n : Nat} {a b cur : List (BitVec 64)} {s t : VSet n} (ha : Rep n a s) (hb : Rep n b t)
    {i : Nat} (h : AndInv a b cur i) (hi : ¬ i < Graphs.words n) : Rep n cur (s.inter t) := by
  rw [← ha.1] at hi
  rw [h.exit hi, ha.1]
  exact shortprune_value ha hb

/-! ### The `NOTSUBSET` loop -/

/-- At the head of `for (i = 0; i < M; ++i) if (NOTSUBSET(a[i], b[i])) break;`. -/
structure NsInv (a b : List (BitVec 64)) (M i : Nat) : Prop where
  rest : nsScan a b (M - i) i = nsScan a b M 0
  i_le : i ≤ M

theorem NsInv.start (a b : List (BitVec 64)) (M : Nat) : NsInv a b M 0 := ⟨rfl, Nat.zero_le _⟩

/-- The word is clear: `++i`, and `M - i` decreases. -/
theorem NsInv.step {a b : List (BitVec 64)} {M i : Nat} (h : NsInv a b M i) (hi : i < M)
    (hz : ¬ wd a i &&& ~~~ wd b i ≠ 0) : NsInv a b M (i + 1) ∧ M - (i + 1) < M - i := by
  refine ⟨⟨?_, hi⟩, by omega⟩
  rw [← h.rest, show M - i = (M - (i + 1)) + 1 by omega, nsScan, if_neg hz]

/-- The word is not clear: `break`, with the loop's value `i`. -/
theorem NsInv.brk {a b : List (BitVec 64)} {M i : Nat} (h : NsInv a b M i) (hi : i < M)
    (hz : wd a i &&& ~~~ wd b i ≠ 0) : nsScan a b M 0 = i := by
  rw [← h.rest, show M - i = (M - i - 1) + 1 by omega, nsScan, if_pos hz]

/-- The loop runs out: its value is `M`. -/
theorem NsInv.exit {a b : List (BitVec 64)} {M i : Nat} (h : NsInv a b M i) (hi : ¬ i < M) :
    nsScan a b M 0 = M := by
  rw [← h.rest, show M - i = 0 by omega, show i = M by have := h.i_le; omega]; rfl

theorem nsScan_le (a b : List (BitVec 64)) : ∀ fuel i, nsScan a b fuel i ≤ i + fuel
  | 0, i => by simp [nsScan]
  | fuel + 1, i => by
    unfold nsScan
    split
    · omega
    · have := nsScan_le a b fuel (i + 1); omega

/-! ### The pair loop -/

theorem lpC_append (m : Nat) (fx : List (BitVec 64)) :
    ∀ (ps qs : List Pair) (tw : List (BitVec 64)), lpC m fx tw (ps ++ qs) = lpC m fx (lpC m fx tw ps) qs
  | [], _, _ => rfl
  | _ :: ps, qs, _ => lpC_append m fx ps qs _

/-- One pair's step. -/
def lpStep (m : Nat) (fx tw : List (BitVec 64)) (p : Pair) : List (BitVec 64) :=
  if nsScan fx p.1 m 0 = m then andUpTo tw p.2 m else tw

theorem lpC_take_succ (m : Nat) (fx tw : List (BitVec 64)) (ps : List Pair) {k : Nat} (hk : k < ps.length) :
    lpC m fx tw (ps.take (k + 1)) = lpStep m fx (lpC m fx tw (ps.take k)) ps[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, lpC_append]; rfl

/-- At the head of `while (bottom < top)`, `k` pairs done. -/
structure PairInv (m : Nat) (fx tw : List (BitVec 64)) (ps : List Pair) (cur : List (BitVec 64)) (k : Nat) : Prop where
  cur_eq : cur = lpC m fx tw (ps.take k)
  k_le : k ≤ ps.length

theorem PairInv.start (m : Nat) (fx tw : List (BitVec 64)) (ps : List Pair) : PairInv m fx tw ps tw 0 :=
  ⟨by simp [lpC], Nat.zero_le _⟩

/-- `bottom < top` with `bottom = 16 M k`, `top = 16 M K`. -/
theorem pair_test {M k K : Nat} (hM : 0 < M) : 8 * 2 * M * k < 8 * 2 * M * K ↔ k < K := by
  constructor
  · intro h; exact Nat.lt_of_mul_lt_mul_left h
  · intro h; exact Nat.mul_lt_mul_of_pos_left h (by omega)

/-- `bottom += M` twice: the next pair's offset. -/
theorem pair_off_succ (M k : Nat) : 8 * 2 * M * k + 8 * M + 8 * M = 8 * 2 * M * (k + 1) := by
  rw [Nat.mul_add, Nat.mul_one]; omega

/-- One round: `tcell` is the pair's step of the current words, and `K - k` decreases. -/
theorem PairInv.step {m : Nat} {fx tw cur : List (BitVec 64)} {ps : List Pair} {k : Nat}
    (h : PairInv m fx tw ps cur k) (hk : k < ps.length) :
    PairInv m fx tw ps (lpStep m fx cur ps[k]) (k + 1) ∧ ps.length - (k + 1) < ps.length - k := by
  refine ⟨⟨?_, hk⟩, by omega⟩
  rw [lpC_take_succ m fx tw ps hk, ← h.cur_eq]

theorem PairInv.exit {m : Nat} {fx tw cur : List (BitVec 64)} {ps : List Pair} {k : Nat}
    (h : PairInv m fx tw ps cur k) (hk : ¬ k < ps.length) : cur = lpC m fx tw ps := by
  rw [h.cur_eq, show k = ps.length by have := h.k_le; omega, List.take_length]

/-- The round's body, by its two tests: the `NOTSUBSET` loop's value `r`, then the `INTERSECT` loop. -/
theorem lpStep_hit {m : Nat} {fx tw : List (BitVec 64)} {p : Pair} (h : nsScan fx p.1 m 0 = m) :
    lpStep m fx tw p = andUpTo tw p.2 m := by
  simp [lpStep, h]

theorem lpStep_miss {m : Nat} {fx tw : List (BitVec 64)} {p : Pair} (h : ¬ nsScan fx p.1 m 0 = m) :
    lpStep m fx tw p = tw := by
  simp [lpStep, h]

/-- `PairsRep` pointwise. -/
theorem pairsRep_iff {n : Nat} :
    ∀ (ps : List Pair) (autos : List (VSet n × VSet n)), PairsRep n ps autos ↔
      ps.length = autos.length ∧ ∀ k (h1 : k < ps.length) (h2 : k < autos.length),
        Rep n ps[k].1 autos[k].1 ∧ Rep n ps[k].2 autos[k].2
  | [], [] => by simp [PairsRep]
  | [], _ :: _ => by simp [PairsRep]
  | _ :: _, [] => by simp [PairsRep]
  | p :: ps, a :: autos => by
    rw [PairsRep, pairsRep_iff ps autos]
    constructor
    · rintro ⟨h0, hl, h⟩
      refine ⟨by simp [hl], fun k h1 h2 => ?_⟩
      cases k with
      | zero => exact h0
      | succ k => exact h k (by simpa using h1) (by simpa using h2)
    · rintro ⟨hl, h⟩
      exact ⟨h 0 (by simp) (by simp), by simpa using hl, fun k h1 h2 => h (k + 1) (by simp; omega) (by simp; omega)⟩

/-- **The store's words**: `StoreAt` gives the `Pair` list `lpC` runs on,
pair `k` at byte offsets `16 M k` and `8 (2 M k + M)`. -/
theorem StoreAt.pairs {m : Mem} {n : Nat} {b : BlockId} {autos : Array (VSet n × VSet n)} (h : StoreAt m n b autos) :
    ∃ ps : List Pair, ps.length = autos.size ∧ PairsRep n ps autos.toList ∧
      ∀ k (hk : k < ps.length), WordsAt m b (8 * 2 * Graphs.words n * k) ps[k].1 ∧
        WordsAt m b (8 * (2 * Graphs.words n * k + Graphs.words n)) ps[k].2 := by
  have h1 : ∀ k (hk : k < autos.size), ∃ ws, WordsAt m b (8 * 2 * Graphs.words n * k) ws ∧ Rep n ws autos[k].1 :=
    fun k hk => (h k hk).1
  have h2 : ∀ k (hk : k < autos.size), ∃ ws, WordsAt m b (8 * (2 * Graphs.words n * k + Graphs.words n)) ws ∧
      Rep n ws autos[k].2 := fun k hk => (h k hk).2
  refine ⟨List.ofFn fun (k : Fin autos.size) => ((h1 k k.2).choose, (h2 k k.2).choose), by simp, ?_, ?_⟩
  · rw [pairsRep_iff]
    refine ⟨by simp, fun k hk1 hk2 => ?_⟩
    simp only [List.getElem_ofFn, Array.getElem_toList]
    exact ⟨(h1 k _).choose_spec.2, (h2 k _).choose_spec.2⟩
  · intro k hk
    simp only [List.getElem_ofFn]
    exact ⟨(h1 k _).choose_spec.1, (h2 k _).choose_spec.1⟩

end LvccNautyProofs

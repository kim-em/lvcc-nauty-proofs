/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Words

/-!
# nauty's set macros on represented sets

The word-level operations nautil.c and naugraph.c apply to a set of
`words n` setwords, and the `VSet` operation each one is under `Rep`:

* `wd ws k`: word `k` (`set1[k]`), zero past the end.
* `bitw j`: `bit[j]`, the word with only bit `63 - j` set (nauty.h's `bit`
  table, MSB first).
* `EMPTYSET` (`emptyWs`) represents `VSet.empty` (`rep_empty`).
* `ADDELEMENT(set, v)` (`addEl`) represents `insert` (`Rep.addEl`).
* `ISELEMENT(set, v)` is `mem` (`Rep.isEl`).
* `set1[i] &= set2[i]` for each word (`interWs`, `INTERSECT`) represents
  `inter` (`Rep.interWs`).
* `NOTSUBSET(a[i], b[i])` clear for every word iff `subset` (`Rep.subset_iff`).
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

/-- Word `k` of a set, zero past the end. -/
def wd (ws : List (BitVec 64)) (k : Nat) : BitVec 64 := ws.getD k 0

/-- `bit[j]` (nauty.h): bit `63 - j` alone. -/
def bitw (j : Nat) : BitVec 64 := BitVec.twoPow 64 (63 - j)

@[simp] theorem getLsbD_zero64 (i : Nat) : (0 : BitVec 64).getLsbD i = false := BitVec.getLsbD_zero

theorem wmem_eq (ws : List (BitVec 64)) (v : Nat) : wmem ws v = (wd ws (v / 64)).getLsbD (63 - v % 64) := rfl

theorem getLsbD_bitw {j i : Nat} (hj : j < 64) : (bitw j).getLsbD i = decide (i = 63 - j) := by
  unfold bitw
  rw [BitVec.getLsbD_twoPow]
  by_cases h : i = 63 - j
  · simp [h]; omega
  · simp only [h, decide_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

/-- Membership in a represented set, by its word and bit. -/
theorem Rep.bit {n : Nat} {ws : List (BitVec 64)} {s : VSet n} (h : Rep n ws s) (k b : Nat) (hb : b < 64) :
    (wd ws k).getLsbD (63 - b) = s.mem (64 * k + b) := by
  rw [← h.2, wmem_eq, show (64 * k + b) / 64 = k by omega, show (64 * k + b) % 64 = b by omega]

/-- The bits of a word of a represented set, at any position. -/
theorem Rep.getLsbD {n : Nat} {ws : List (BitVec 64)} {s : VSet n} (h : Rep n ws s) (k i : Nat) :
    (wd ws k).getLsbD i = (decide (i < 64) && s.mem (64 * k + (63 - i))) := by
  by_cases hi : i < 64
  · rw [← h.bit k (63 - i) (by omega), show 63 - (63 - i) = i by omega]; simp [hi]
  · simp only [hi, decide_false, Bool.false_and]
    exact BitVec.getLsbD_of_ge _ _ (by omega)

/-- Two represented sets with the same members have the same words. -/
theorem Rep.wd_eq {n : Nat} {ws ws' : List (BitVec 64)} {s : VSet n} (h : Rep n ws s) (h' : Rep n ws' s) (k : Nat) :
    wd ws k = wd ws' k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [h.getLsbD, h'.getLsbD]

/-- Words of two represented sets are equal iff the sets agree on the word's vertices. -/
theorem Rep.wd_eq_iff {n : Nat} {ws ws' : List (BitVec 64)} {s t : VSet n} (h : Rep n ws s) (h' : Rep n ws' t)
    (k : Nat) : wd ws k = wd ws' k ↔ ∀ b, b < 64 → s.mem (64 * k + b) = t.mem (64 * k + b) := by
  constructor
  · intro e b hb
    rw [← h.bit k b hb, ← h'.bit k b hb, e]
  · intro e
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [h.getLsbD, h'.getLsbD, e (63 - i) (by omega)]

/-- Words past the end of a represented set are zero. -/
theorem Rep.wd_ge {n : Nat} {ws : List (BitVec 64)} {s : VSet n} (h : Rep n ws s) {k : Nat}
    (hk : Graphs.words n ≤ k) : wd ws k = 0 := by
  unfold wd
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.1]; exact hk)]
  rfl

theorem lt_words_of_lt {n v : Nat} (hv : v < n) : v / 64 < Graphs.words n := div_lt_words hv

/-- A vertex in a word's range of a represented set is below `n` when it is a member. -/
theorem words_mul_le {n : Nat} (h : 0 < n) : n ≤ 64 * Graphs.words n := by
  unfold Graphs.words; omega

/-! ### `EMPTYSET` -/

/-- `EMPTYSET(set, m)`: `m` zero words. -/
def emptyWs (n : Nat) : List (BitVec 64) := List.replicate (Graphs.words n) 0

theorem wd_emptyWs (n k : Nat) : wd (emptyWs n) k = 0 := by
  unfold wd emptyWs
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem rep_empty (n : Nat) : Rep n (emptyWs n) VSet.empty := by
  refine ⟨by simp [emptyWs], fun v => ?_⟩
  rw [wmem_eq, wd_emptyWs, VSet.mem_empty]
  simp


/-! ### `ADDELEMENT` and `ISELEMENT` -/

/-- `ADDELEMENT(set, v)`: word `v / 64` or-ed with `bit[v % 64]`. -/
def addEl (ws : List (BitVec 64)) (v : Nat) : List (BitVec 64) :=
  ws.set (v / 64) (wd ws (v / 64) ||| bitw (v % 64))

theorem wd_set {ws : List (BitVec 64)} {k : Nat} (hk : k < ws.length) (x : BitVec 64) (j : Nat) :
    wd (ws.set k x) j = if j = k then x else wd ws j := by
  unfold wd
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : k = j
  · subst h; simp [hk]
  · simp [h, Ne.symm h]

/-- `EMPTYSET`'s loop (nauty.h:683, from the top word down): the words at
`j` and above cleared. -/
def zeroFrom (ws : List (BitVec 64)) (j : Nat) : List (BitVec 64) :=
  (List.range ws.length).map fun k => if j ≤ k then 0 else wd ws k

theorem zeroFrom_length (ws : List (BitVec 64)) (j : Nat) : (zeroFrom ws j).length = ws.length := by
  simp [zeroFrom]

theorem wd_zeroFrom (ws : List (BitVec 64)) (j k : Nat) :
    wd (zeroFrom ws j) k = if k < ws.length ∧ ¬ j ≤ k then wd ws k else 0 := by
  unfold zeroFrom
  conv => lhs; unfold wd
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k < ws.length
  · rw [List.getElem?_range hk]; by_cases hj : j ≤ k <;> simp [hk, hj, wd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [hk]

theorem list_eq_of_wd {ws ws' : List (BitVec 64)} (hl : ws.length = ws'.length) (h : ∀ k, wd ws k = wd ws' k) :
    ws = ws' := by
  apply List.ext_getElem hl
  intro k h1 h2
  have := h k
  unfold wd at this
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] at this
  exact this

theorem zeroFrom_length_eq (ws : List (BitVec 64)) : zeroFrom ws ws.length = ws := by
  refine list_eq_of_wd (zeroFrom_length _ _) fun k => ?_
  rw [wd_zeroFrom]
  by_cases hk : k < ws.length
  · simp [hk, show ¬ ws.length ≤ k by omega]
  · simp only [hk, false_and, if_false]
    unfold wd; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

/-- One round: `*--es = 0` clears word `j - 1`. -/
theorem zeroFrom_step (ws : List (BitVec 64)) {j : Nat} (hj : j - 1 < ws.length) (hj0 : 0 < j) :
    zeroFrom ws (j - 1) = (zeroFrom ws j).set (j - 1) 0 := by
  refine list_eq_of_wd (by simp [zeroFrom_length]) fun k => ?_
  rw [wd_set (by rw [zeroFrom_length]; exact hj), wd_zeroFrom, wd_zeroFrom]
  by_cases hk : k = j - 1
  · subst hk; simp
  · rw [if_neg hk]
    by_cases h2 : j ≤ k
    · simp [h2, show j - 1 ≤ k by omega]
    · simp [h2, show ¬ j - 1 ≤ k by omega]

/-- All rounds: `EMPTYSET` on a set of `words n` words. -/
theorem zeroFrom_zero {n : Nat} {ws : List (BitVec 64)} (hl : ws.length = Graphs.words n) :
    zeroFrom ws 0 = emptyWs n := by
  refine list_eq_of_wd (by simp [zeroFrom_length, emptyWs, hl]) fun k => ?_
  rw [wd_zeroFrom, wd_emptyWs]
  simp

theorem Rep.addEl {n : Nat} {ws : List (BitVec 64)} {s : VSet n} (h : Rep n ws s) {v : Nat} (hv : v < n) :
    Rep n (LvccNautyProofs.addEl ws v) (s.insert v) := by
  have hk : v / 64 < ws.length := by rw [h.1]; exact div_lt_words hv
  refine ⟨by simp [LvccNautyProofs.addEl, h.1], fun u => ?_⟩
  have hu := h.2 u
  rw [wmem_eq] at hu
  rw [wmem_eq, LvccNautyProofs.addEl, wd_set hk, VSet.mem_insert]
  by_cases hw : u / 64 = v / 64
  · rw [if_pos hw, BitVec.getLsbD_or, getLsbD_bitw (Nat.mod_lt _ (by decide)), ← hw, hu]
    by_cases huv : u = v
    · subst huv; simp [hv]
    · have : ¬ (63 - u % 64 = 63 - v % 64) := by omega
      simp [this, Ne.symm huv]
  · rw [if_neg hw, hu]
    have : v ≠ u := fun e => hw (e ▸ rfl)
    simp [this]

theorem VSet.mem_insert' {n : Nat} (s : VSet n) (v w : Nat) :
    (s.insert v).mem w = (s.mem w || (decide (v = w) && decide (v < n))) := by
  rw [VSet.mem_insert]
  by_cases h : v = w <;> by_cases h' : v < n <;> simp [h, h']

/-- `ISELEMENT(set, v)`: word `v / 64` and-ed with `bit[v % 64]` is nonzero iff `v` is a member. -/
theorem Rep.isEl {n : Nat} {ws : List (BitVec 64)} {s : VSet n} (h : Rep n ws s) (v : Nat) :
    (wd ws (v / 64) &&& bitw (v % 64) ≠ 0) = (s.mem v = true) := by
  have hv : v % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [← h.2, wmem_eq]
  apply propext
  constructor
  · intro hne
    refine Classical.byContradiction fun hb => hne (BitVec.eq_of_getLsbD_eq fun i _ => ?_)
    rw [BitVec.getLsbD_and, getLsbD_bitw hv, getLsbD_zero64]
    by_cases hi : i = 63 - v % 64
    · subst hi; simpa using hb
    · simp [hi]
  · intro hb he
    have := congrArg (fun x : BitVec 64 => x.getLsbD (63 - v % 64)) he
    simp only [BitVec.getLsbD_and, getLsbD_bitw hv, getLsbD_zero64, hb] at this
    simp at this

/-! ### Word-wise operations -/

theorem wd_zipWith (f : BitVec 64 → BitVec 64 → BitVec 64) (hf : f 0 0 = 0) {ws ws' : List (BitVec 64)}
    (hl : ws.length = ws'.length) (k : Nat) : wd (List.zipWith f ws ws') k = f (wd ws k) (wd ws' k) := by
  unfold wd
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  by_cases hk : k < ws.length
  · rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hl ▸ hk)]; rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    exact hf.symm

/-- `set1[i] &= set2[i]` for every word. -/
def interWs (ws ws' : List (BitVec 64)) : List (BitVec 64) := List.zipWith (· &&& ·) ws ws'

theorem Rep.interWs {n : Nat} {ws ws' : List (BitVec 64)} {s t : VSet n} (h : Rep n ws s) (h' : Rep n ws' t) :
    Rep n (LvccNautyProofs.interWs ws ws') (s.inter t) := by
  have hl : ws.length = ws'.length := by rw [h.1, h'.1]
  refine ⟨by simp [LvccNautyProofs.interWs, h.1, h'.1], fun v => ?_⟩
  rw [wmem_eq, LvccNautyProofs.interWs, wd_zipWith _ (by decide) hl, BitVec.getLsbD_and, ← wmem_eq, ← wmem_eq,
    h.2, h'.2, VSet.mem_inter]

/-- Word `k` with the bits of a word of `ws'` cleared (`NOTSUBSET`). -/
theorem Rep.notSubset_eq_zero {n : Nat} {ws ws' : List (BitVec 64)} {s t : VSet n} (h : Rep n ws s)
    (h' : Rep n ws' t) (k : Nat) :
    (wd ws k &&& ~~~ wd ws' k = 0) ↔ ∀ b, b < 64 → s.mem (64 * k + b) = true → t.mem (64 * k + b) = true := by
  constructor
  · intro e b hb hs
    have := congrArg (fun x : BitVec 64 => x.getLsbD (63 - b)) e
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_zero64, h.bit k b hb, hs, Bool.true_and,
      h'.bit k b hb] at this
    simpa [show 63 - b < 64 by omega] using this
  · intro e
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_zero64, h.getLsbD, h'.getLsbD, hi,
      decide_true, Bool.true_and]
    cases hs : s.mem (64 * k + (63 - i))
    · simp
    · simp [e (63 - i) (by omega) hs]

/-- **`NOTSUBSET` clear on every word** iff `subset`. -/
theorem Rep.subset_iff {n : Nat} {ws ws' : List (BitVec 64)} {s t : VSet n} (h : Rep n ws s) (h' : Rep n ws' t) :
    (∀ k, k < Graphs.words n → wd ws k &&& ~~~ wd ws' k = 0) ↔ s.subset t = true := by
  rw [VSet.subset_iff]
  constructor
  · intro e v hv
    have hvn := VSet.mem_lt hv
    have := (h.notSubset_eq_zero h' (v / 64)).mp (e _ (div_lt_words hvn)) (v % 64) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at this
    exact this hv
  · intro e k _
    exact (h.notSubset_eq_zero h' k).mpr fun b _ hs => e _ hs

end LvccNautyProofs

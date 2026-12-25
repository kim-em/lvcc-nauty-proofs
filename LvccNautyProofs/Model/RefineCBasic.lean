/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.RefineC

/-!
# `refineC`'s primitives on represented data

The C arrays `refine` reads and writes, under `IntArr` and `PtnArr`, are the
encodings `encI` and `encP` of the Hex arrays, so reads (`rd`) and writes
(`List.set`) commute with the encodings. The set macros act on `Rep` as
`VSet.mem`, `insert` and `erase`, and the `POPCOUNT` loop computes
`cardInter`. `nextelC` and the loop condition `pickC` compute `pickSplit`.
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

namespace RefineModel

/-! ## Array encodings -/

/-- A Hex `Array Nat` as the C `int` cells. -/
def encI (a : Array Nat) : List Int := a.toList.map fun (x : Nat) => (x : Int)

/-- A Hex `ptn` entry as the C one, at the bound `inf`. -/
def encV (inf x : Nat) : Int := if inf ≤ x then nautyInfinity else (x : Int)

/-- A Hex `ptn` as the C `int` cells. -/
def encP (inf : Nat) (a : Array Nat) : List Int := a.toList.map (encV inf)

theorem intArr_iff {cs : List Int} {a : Array Nat} : IntArr cs a ↔ cs = encI a := by
  constructor
  · rintro ⟨hl, h⟩
    apply List.ext_getElem?
    intro i
    rw [encI, List.getElem?_map, @Array.getElem?_toList _ a]
    by_cases hi : i < a.size
    · rw [h i hi, Array.getElem?_eq_getElem hi]; rfl
    · rw [List.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]; rfl
  · rintro rfl
    refine ⟨by simp [encI], fun i h => ?_⟩
    rw [encI, List.getElem?_map, @Array.getElem?_toList _ a _, Array.getElem?_eq_getElem h]; rfl

theorem ptnArr_iff {inf : Nat} {cs : List Int} {a : Array Nat} : PtnArr inf cs a ↔ cs = encP inf a := by
  constructor
  · rintro ⟨hl, h⟩
    apply List.ext_getElem?
    intro i
    rw [encP, List.getElem?_map, @Array.getElem?_toList _ a]
    by_cases hi : i < a.size
    · rw [h i hi, Array.getElem?_eq_getElem hi]; rfl
    · rw [List.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]; rfl
  · rintro rfl
    refine ⟨by simp [encP], fun i h => ?_⟩
    rw [encP, List.getElem?_map, @Array.getElem?_toList _ a _, Array.getElem?_eq_getElem h]; rfl

@[simp] theorem length_encI (a : Array Nat) : (encI a).length = a.size := by simp [encI]
@[simp] theorem length_encP (inf : Nat) (a : Array Nat) : (encP inf a).length = a.size := by simp [encP]

theorem rd_encI (a : Array Nat) (i : Nat) : rd (encI a) i = (a[i]! : Int) := by
  rw [rd, List.getD_eq_getElem?_getD, encI, List.getElem?_map, @Array.getElem?_toList _ a]
  by_cases hi : i < a.size
  · rw [Array.getElem?_eq_getElem hi, getElem!_pos a i hi]; rfl
  · rw [Array.getElem?_eq_none (by omega), getElem!_neg a i hi]; rfl

theorem rd_encP (inf : Nat) (a : Array Nat) (i : Nat) (hi : i < a.size) :
    rd (encP inf a) i = encV inf a[i]! := by
  rw [rd, List.getD_eq_getElem?_getD, encP, List.getElem?_map, @Array.getElem?_toList _ a _,
    Array.getElem?_eq_getElem hi, getElem!_pos a i hi]; rfl

/-- The C test `ptn[i] > level` is the Hex one. -/
theorem rd_encP_gt {inf level : Nat} (hl : level < inf) (hinf : inf ≤ nautyInfinity.toNat) (a : Array Nat)
    (i : Nat) : (rd (encP inf a) i > (level : Int)) = (a[i]! > level) := by
  by_cases hi : i < a.size
  · rw [rd_encP inf a i hi, encV]
    unfold nautyInfinity at hinf ⊢
    by_cases h : inf ≤ a[i]!
    · simp only [h, ↓reduceIte]
      apply propext; constructor <;> intro _ <;> omega
    · simp only [h, ↓reduceIte]
      apply propext; constructor <;> intro _ <;> omega
  · rw [rd, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), getElem!_neg a i hi]
    simp

theorem encI_set (a : Array Nat) (i v : Nat) : (encI a).set i (v : Int) = encI (a.set! i v) := by
  rw [encI, encI, ← List.map_set, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]

theorem encP_set {inf : Nat} (a : Array Nat) (i v : Nat) (hv : v < inf) :
    (encP inf a).set i (v : Int) = encP inf (a.set! i v) := by
  have : (v : Int) = encV inf v := by simp [encV, show ¬ inf ≤ v by omega]
  rw [this, encP, encP, ← List.map_set, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]

theorem rd_set_self (l : List Int) {i : Nat} (h : i < l.length) (v : Int) : rd (l.set i v) i = v := by
  rw [rd, List.getD_eq_getElem?_getD, List.getElem?_set_self h]; rfl

theorem rd_set_ne (l : List Int) {i j : Nat} (h : i ≠ j) (v : Int) : rd (l.set i v) j = rd l j := by
  rw [rd, rd, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem rd_set (l : List Int) (i j : Nat) (v : Int) :
    rd (l.set i v) j = if i = j ∧ i < l.length then v else rd l j := by
  by_cases h : i = j
  · subst h
    by_cases hl : i < l.length
    · rw [rd_set_self l hl, ite_eq_left ⟨rfl, hl⟩]
    · rw [ite_eq_right (by omega), List.set_eq_of_length_le (by omega)]
  · rw [rd_set_ne l h, ite_eq_right (by omega)]

/-! ## The set macros -/

theorem bitC_ne_zero {i : Nat} (hi : i < 64) : bitC i ≠ 0 := by
  intro h
  have := congrArg (fun x => BitVec.getLsbD x (63 - i)) h
  simp [bitC, BitVec.getLsbD_twoPow] at this
  omega

theorem isElt_eq_wmem (s : List (BitVec 64)) (v : Nat) : isElt s v = wmem s v := by
  rw [isElt, wmem, bitC, BitVec.and_twoPow]
  have h1 := bitC_ne_zero (i := v % 64) (Nat.mod_lt _ (by decide))
  rw [bitC] at h1
  cases (s.getD (v / 64) 0).getLsbD (63 - v % 64)
  · simp
  · simpa using h1

theorem isElt_rep {n : Nat} {ws : List (BitVec 64)} {s : VSet n} (h : Rep n ws s) (v : Nat) :
    isElt ws v = s.mem v := by
  rw [isElt_eq_wmem, h.2]

theorem getLsbD_bitC (i b : Nat) (hi : i < 64) : (bitC i).getLsbD b = decide (63 - i = b) := by
  rw [bitC, BitVec.getLsbD_twoPow]; simp; omega

theorem wmem_set (ws : List (BitVec 64)) (k : Nat) (x : BitVec 64) (u : Nat) :
    wmem (ws.set k x) u = if u / 64 = k ∧ k < ws.length then x.getLsbD (63 - u % 64) else wmem ws u := by
  unfold wmem
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases h : u / 64 = k
  · subst h
    by_cases hl : u / 64 < ws.length
    · rw [List.getElem?_set_self hl, ite_eq_left ⟨rfl, hl⟩]; rfl
    · rw [ite_eq_right (by omega), List.set_eq_of_length_le (by omega)]
  · rw [List.getElem?_set_ne (Ne.symm h), ite_eq_right (by omega)]

theorem wmem_addElt (ws : List (BitVec 64)) (v u : Nat) (hv : v / 64 < ws.length) :
    wmem (addElt ws v) u = (wmem ws u || v == u) := by
  rw [addElt, wmem_set]
  by_cases h : u / 64 = v / 64
  · rw [ite_eq_left ⟨h, hv⟩, BitVec.getLsbD_or, getLsbD_bitC _ _ (Nat.mod_lt _ (by decide))]
    unfold wmem
    rw [h]
    have e : decide (63 - v % 64 = 63 - u % 64) = (v == u) := by
      by_cases hvu : v = u
      · simp [hvu]
      · simp only [hvu, beq_false_of_ne, Ne, not_false_eq_true, decide_eq_false_iff_not]; omega
    rw [e]
  · rw [ite_eq_right (by omega)]
    have : (v == u) = false := by simp only [beq_eq_false_iff_ne]; omega
    rw [this, Bool.or_false]

theorem wmem_delElt (ws : List (BitVec 64)) (v u : Nat) :
    wmem (delElt ws v) u = (wmem ws u && !(v == u)) := by
  rw [delElt, wmem_set]
  by_cases h : u / 64 = v / 64
  · by_cases hl : v / 64 < ws.length
    · rw [ite_eq_left ⟨h, hl⟩, BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_bitC _ _ (Nat.mod_lt _ (by decide))]
      unfold wmem
      rw [h]
      have e : decide (63 - v % 64 = 63 - u % 64) = (v == u) := by
        by_cases hvu : v = u
        · simp [hvu]
        · simp only [hvu, beq_false_of_ne, Ne, not_false_eq_true, decide_eq_false_iff_not]; omega
      rw [e]
      have : 63 - u % 64 < 64 := by omega
      simp [this]
    · rw [ite_eq_right (by omega)]
      have : wmem ws u = false := by
        unfold wmem; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
      rw [this, Bool.false_and]
  · rw [ite_eq_right (by omega)]
    have : (v == u) = false := by simp only [beq_eq_false_iff_ne]; omega
    rw [this]; simp

theorem Rep.addElt {n : Nat} {ws : List (BitVec 64)} {s : VSet n} (h : Rep n ws s) {v : Nat} (hv : v < n) :
    Rep n (RefineModel.addElt ws v) (s.insert v) := by
  refine ⟨by rw [RefineModel.addElt, List.length_set]; exact h.1, fun u => ?_⟩
  rw [wmem_addElt _ _ _ (by rw [h.1]; exact div_lt_words hv), h.2, VSet.mem_insert_of_lt s hv]

theorem Rep.delElt {n : Nat} {ws : List (BitVec 64)} {s : VSet n} (h : Rep n ws s) (v : Nat) :
    Rep n (RefineModel.delElt ws v) (s.erase v) := by
  refine ⟨by rw [RefineModel.delElt, List.length_set]; exact h.1, fun u => ?_⟩
  rw [wmem_delElt, h.2, VSet.mem_erase]

theorem rep_empty (n : Nat) : Rep n (List.replicate (Graphs.words n) 0) (VSet.empty : VSet n) := by
  refine ⟨by simp, fun v => ?_⟩
  rw [VSet.mem_empty, wmem, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp

/-! ## `POPCOUNT` and the count loop -/

theorem countP_range_rev (p : Nat → Bool) :
    ∀ k, (List.range k).countP (fun b => p (k - 1 - b)) = (List.range k).countP p
  | 0 => rfl
  | k + 1 => by
    conv => lhs; rw [List.range_succ (n := k), List.countP_append]
    conv => rhs; rw [List.range_succ_eq_map (n := k), List.countP_cons, List.countP_map]
    have ih := countP_range_rev (fun b => p (b + 1)) k
    have e : (List.range k).countP (fun b => p (k + 1 - 1 - b)) =
        (List.range k).countP (fun b => p (k - 1 - b + 1)) := by
      apply List.countP_congr; intro b hb; rw [List.mem_range] at hb
      rw [show k + 1 - 1 - b = k - 1 - b + 1 by omega]
    rw [e, ih]
    simp only [Nat.add_sub_cancel, Nat.sub_self, List.countP_singleton, Function.comp_def, Nat.succ_eq_add_one]

theorem countP_range_add (p : Nat → Bool) (a b : Nat) :
    (List.range (a + b)).countP p = (List.range a).countP p + (List.range b).countP (fun j => p (a + j)) := by
  rw [List.range_add, List.countP_append, List.countP_map]; rfl

theorem bytecount_getD {b : Nat} (hb : b < 256) :
    bytecountTab.getD b 0 = (List.range 8).countP fun j => b.testBit j := by
  rw [bytecountTab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]; rfl

/-- One byte of `x` in `POPCOUNTMAC`. -/
theorem byte_count (N s : Nat) :
    bytecountTab.getD ((N >>> s) &&& 0xFF) 0 = (List.range 8).countP fun j => N.testBit (s + j) := by
  have e : (N >>> s) &&& 0xFF = (N >>> s) % 2 ^ 8 := Nat.and_two_pow_sub_one_eq_mod _ 8
  rw [e, bytecount_getD (Nat.mod_lt _ (by decide))]
  apply List.countP_congr; intro j hj; rw [List.mem_range] at hj
  have h1 : ((N >>> s) % 256).testBit j = N.testBit (s + j) := by
    rw [show (256 : Nat) = 2 ^ 8 by rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]; simp [hj]
  rw [h1]

/-- **`POPCOUNT`** counts the set bits. -/
theorem popcountC_eq (x : BitVec 64) : popcountC x = (List.range 64).countP fun b => x.getLsbD b := by
  rw [popcountC]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, BitVec.toNat_ushiftRight, byte_count]
  have h : ∀ k, (List.range (8 * k)).countP (fun b => x.getLsbD b) =
      ((List.range k).map fun i => (List.range 8).countP fun j => x.toNat.testBit (8 * i + j)).sum := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 8 * (k + 1) = 8 * k + 8 by omega, countP_range_add, ih, List.range_succ (n := k), List.map_append,
        List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, BitVec.testBit_toNat]
  have h8 := h 8
  simp only [show 8 * 8 = 64 from rfl] at h8
  rw [h8]
  simp only [List.range_succ_eq_map (n := 7), List.range_succ_eq_map (n := 6), List.range_succ_eq_map (n := 5),
    List.range_succ_eq_map (n := 4), List.range_succ_eq_map (n := 3), List.range_succ_eq_map (n := 2),
    List.range_succ_eq_map (n := 1), List.range_succ_eq_map (n := 0), List.range_zero, List.map_nil,
    List.map_cons, List.sum_cons, List.sum_nil, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul,
    Nat.zero_add]
  omega

theorem popcountC_zero : popcountC 0 = 0 := by
  rw [popcountC_eq]; simp

/-- The members of word `k` of a C set, MSB first. -/
theorem popcountC_word (x : BitVec 64) :
    popcountC x = (List.range 64).countP fun b => x.getLsbD (63 - b) := by
  rw [popcountC_eq, ← countP_range_rev (fun b => x.getLsbD b) 64]

theorem cntLoop_eq (s1 s2 : List (BitVec 64)) :
    ∀ f k cnt, cntLoop s1 s2 f k cnt =
      cnt + ((List.range f).map fun i => popcountC (s1.getD (k + i) 0 &&& s2.getD (k + i) 0)).sum
  | 0, _, cnt => by simp [cntLoop]
  | f + 1, k, cnt => by
    rw [cntLoop, cntLoop_eq s1 s2 f (k + 1), List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.map_map]
    have e : (fun i => popcountC (s1.getD (k + i) 0 &&& s2.getD (k + i) 0)) ∘ Nat.succ =
        (fun i => popcountC (s1.getD (k + 1 + i) 0 &&& s2.getD (k + 1 + i) 0)) := by
      funext i; simp only [Function.comp, Nat.succ_eq_add_one]; rw [show k + (i + 1) = k + 1 + i by omega]
    rw [e]; simp only [Nat.add_zero]
    split
    · omega
    · rename_i h; simp only [Decidable.not_not] at h; rw [h, popcountC_zero]; omega

theorem wmem_word (ws : List (BitVec 64)) (k b : Nat) (hb : b < 64) :
    wmem ws (64 * k + b) = (ws.getD k 0).getLsbD (63 - b) := by
  rw [wmem, show (64 * k + b) / 64 = k by omega, show (64 * k + b) % 64 = b by omega]

theorem sum_popcount (s1 s2 : List (BitVec 64)) :
    ∀ m, ((List.range m).map fun i => popcountC (s1.getD i 0 &&& s2.getD i 0)).sum =
      (List.range (64 * m)).countP fun v => wmem s1 v && wmem s2 v
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_popcount s1 s2 m,
      show 64 * (m + 1) = 64 * m + 64 by omega, countP_range_add]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [popcountC_word]
    congr 1
    apply List.countP_congr; intro b hb; rw [List.mem_range] at hb
    rw [wmem_word _ _ _ hb, wmem_word _ _ _ hb, BitVec.getLsbD_and]

theorem countP_range_of_ge (p : Nat → Bool) {n N : Nat} (hN : n ≤ N) (h : ∀ v, n ≤ v → p v = false) :
    (List.range N).countP p = (List.range n).countP p := by
  rw [show N = n + (N - n) by omega, countP_range_add]
  have : (List.range (N - n)).countP (fun j => p (n + j)) = 0 := by
    rw [List.countP_eq_zero]; intro j _; simp [h (n + j) (by omega)]
  omega

theorem cardInter_eq_countP {n : Nat} (s t : VSet n) :
    s.cardInter t = (List.range n).countP fun v => s.mem v && t.mem v := by
  rw [VSet.cardInter_eq, VSet.card_eq_countBelow, VSet.countBelow]
  apply List.countP_congr; intro v _; rw [VSet.mem_inter]

/-- **The C count is `cardInter`.** -/
theorem cntLoop_rep {n : Nat} {ws rs : List (BitVec 64)} {s t : VSet n} (hs : Rep n ws s) (ht : Rep n rs t) :
    cntLoop ws rs (Graphs.words n) 0 0 = s.cardInter t := by
  rw [cntLoop_eq, Nat.zero_add]
  simp only [Nat.zero_add]
  rw [sum_popcount, cardInter_eq_countP]
  have hN : n ≤ 64 * Graphs.words n := by unfold Graphs.words; omega
  rw [countP_range_of_ge _ hN (fun v hv => by rw [hs.2, VSet.mem_of_ge hv, Bool.false_and])]
  apply List.countP_congr; intro v _; rw [hs.2, ht.2]

/-! ## The loop condition -/

theorem nextelC_rep {n : Nat} {ws : List (BitVec 64)} {s : VSet n} (h : Rep n ws s) (pos : Int) (hp : pos < n) :
    nextelC ws (Graphs.words n) pos = nextResult s (if pos < 0 then none else some pos.toNat) := by
  rw [nextelC, ← nextelement_value h pos hp]

theorem nextResult_nonneg {n : Nat} (s : VSet n) (pos : Option Nat) :
    (nextResult s pos ≥ 0) = (s.nextElem pos).isSome := by
  unfold nextResult
  cases s.nextElem pos <;> simp

/-- **The loop condition picks `pickSplit`'s cell.** -/
theorem pickC_rep {n : Nat} (s : CSt) {act : VSet n} (h : Rep n s.active act) (hh : s.hint < n) :
    pickC (Graphs.words n) s = pickSplit act s.hint := by
  rw [pickC, pickSplit, isElt_rep h]
  cases act.mem s.hint
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [nextelC_rep h _ (by omega), nextelC_rep h _ (by omega)]
    simp only [show ¬ ((s.hint : Int) < 0) by omega, ↓reduceIte, show ((-1 : Int) < 0) by decide,
      Int.toNat_natCast]
    unfold nextResult
    cases act.nextElem (some s.hint) with
    | some v => simp
    | none =>
      simp only [show ¬ ((-1 : Int) ≥ 0) by decide, ↓reduceIte]
      cases act.nextElem none with
      | some v => simp
      | none => simp
  · rfl

end RefineModel

end LvccNautyProofs

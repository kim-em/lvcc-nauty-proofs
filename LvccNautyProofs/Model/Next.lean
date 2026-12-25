/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Words

/-!
# `nextelement`'s scan, as arithmetic on the words

nauty's `nextelement(set1, m, pos)` (nautil.c:110-145) returns the least
member of `set1` above `pos` (from 0 when `pos < 0`), or -1. Its parts, on
the words' values as naturals:

* `FIRSTBITNZ(x)` with `HAVE_HWLZCNT = 0` (nauty.h:608) is a tree of six
  mask tests and one lookup in `leftbit` (`fbN`, with the table `lbN`). For
  `0 < x < 2^64` it is the MSB-first index of `x`'s highest bit
  (`fbN_spec`): bit `63 - fbN x` is set, and every bit above it clear.
* `BITMASK(p) = 0x7FFFFFFFFFFFFFFF >> p` keeps the bits below `63 - p`
  (`bitmask_eq`), so `x & BITMASK(p)` is `x % 2^(63 - p)`.

The scan's invariant (`Inv`): at word `w` with `setwd = x`, no member in
`[st, 64 w)`, and the bits of `x` the members of word `w` at or above `st`.
From it, a nonzero `x` gives `nextElem = some (64 w + fbN x)`
(`Inv.found`), and a zero `x` at the last word gives `none` (`Inv.none`),
or moves to the next word (`Inv.next`).
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

/-! ### `leftbit` and `FIRSTBITNZ` -/

/-- nauty's `leftbit` table (nautil.c:57-74): `leftbit[b]` is the number
of leading zeros of the byte `b`. -/
def leftbitTab : List Nat :=
  [8, 7, 6, 6] ++ List.replicate 4 5 ++ List.replicate 8 4 ++ List.replicate 16 3 ++ List.replicate 32 2 ++
    List.replicate 64 1 ++ List.replicate 128 0

/-- `leftbit[j]`. -/
def lbN (j : Nat) : Nat := leftbitTab.getD j 0

theorem leftbitTab_length : leftbitTab.length = 256 := by decide +kernel

/-- The table's bounds: byte `y ≠ 0` has its top bit at `7 - lbN y`. -/
theorem lbN_spec : ∀ y, 1 ≤ y → y < 256 → lbN y ≤ 7 ∧ 2 ^ (7 - lbN y) ≤ y ∧ y < 2 ^ (8 - lbN y) := by
  have h : (List.range 256).all (fun y => y == 0 || (decide (lbN y ≤ 7) && decide (2 ^ (7 - lbN y) ≤ y) &&
      decide (y < 2 ^ (8 - lbN y)))) = true := by decide +kernel
  intro y h1 h2
  have := List.all_eq_true.mp h y (List.mem_range.mpr h2)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at this
  omega

/-- `FIRSTBITNZ(x)` (nauty.h:608-615). -/
def fbN (x : Nat) : Nat :=
  if x &&& 0xFFFFFFFF00000000 ≠ 0 then
    if x &&& 0xFFFF000000000000 ≠ 0 then
      if x &&& 0xFF00000000000000 ≠ 0 then 0 + lbN ((x >>> 56) &&& 255) else 8 + lbN (x >>> 48)
    else if x &&& 0x0000FF0000000000 ≠ 0 then 16 + lbN (x >>> 40) else 24 + lbN (x >>> 32)
  else if x &&& 0xFFFF0000 ≠ 0 then
    if x &&& 0xFF000000 ≠ 0 then 32 + lbN (x >>> 24) else 40 + lbN (x >>> 16)
  else if x &&& 0xFF00 ≠ 0 then 48 + lbN (x >>> 8) else 56 + lbN x

theorem ite_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem ite_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by simp [h]

/-- A mask of the bits `[k, hi)` of `x < 2^hi` meets `x` iff `2^k ≤ x`. -/
theorem mask_ne_zero {x k hi : Nat} (hx : x < 2 ^ hi) (hk : k ≤ hi) :
    x &&& ((2 ^ (hi - k) - 1) <<< k) ≠ 0 ↔ 2 ^ k ≤ x := by
  constructor
  · intro h
    refine Nat.le_of_not_lt fun hlt => h (Nat.eq_of_testBit_eq fun i => ?_)
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit, Nat.testBit_two_pow_sub_one]
    by_cases hik : k ≤ i
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hik))]; simp
    · simp [show ¬ i ≥ k by omega]
  · intro h h0
    have : ∃ i, k ≤ i ∧ x.testBit i = true := by
      refine Classical.byContradiction fun hn => ?_
      have : x < 2 ^ k := Nat.lt_pow_two_of_testBit x fun i hi => by
        cases hb : x.testBit i
        · rfl
        · exact absurd ⟨i, hi, hb⟩ hn
      omega
    obtain ⟨i, hki, hb⟩ := this
    have hih : i < hi := Nat.lt_of_not_le fun hle => by
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hle))] at hb; cases hb
    have := congrArg (fun y => y.testBit i) h0
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit, Nat.testBit_two_pow_sub_one, hb] at this
    simp [show i ≥ k by omega, show i - k < hi - k by omega] at this

/-- A leaf of the tree: `x` with its top bit in `[k, k + 8)`. -/
theorem leaf {x k c : Nat} (h1 : 2 ^ k ≤ x) (h2 : x < 2 ^ (k + 8)) (hc : c + k = 56) :
    c + lbN (x >>> k) ≤ 63 ∧ 2 ^ (63 - (c + lbN (x >>> k))) ≤ x ∧ x < 2 ^ (64 - (c + lbN (x >>> k))) := by
  rw [Nat.shiftRight_eq_div_pow]
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have hy1 : 1 ≤ x / 2 ^ k := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hy2 : x / 2 ^ k < 256 := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.pow_add] at h2; omega)
  obtain ⟨ht, hl, hu⟩ := lbN_spec _ hy1 hy2
  generalize lbN (x / 2 ^ k) = t at ht hl hu
  refine ⟨by omega, ?_, ?_⟩
  · rw [show 63 - (c + t) = (7 - t) + k by omega, Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hl) (Nat.div_mul_le_self x _)
  · rw [show 64 - (c + t) = (8 - t) + k by omega, Nat.pow_add]
    exact (Nat.div_lt_iff_lt_mul hp).mp hu

/-- **`FIRSTBITNZ`**: for `0 < x < 2^64`, `fbN x ≤ 63` and `x`'s top bit
is bit `63 - fbN x`. -/
theorem fbN_spec {x : Nat} (h0 : 0 < x) (h1 : x < 2 ^ 64) :
    fbN x ≤ 63 ∧ 2 ^ (63 - fbN x) ≤ x ∧ x < 2 ^ (64 - fbN x) := by
  have m1 := mask_ne_zero (x := x) (k := 32) (hi := 64) h1 (by decide)
  have m2 := mask_ne_zero (x := x) (k := 48) (hi := 64) h1 (by decide)
  have m3 := mask_ne_zero (x := x) (k := 56) (hi := 64) h1 (by decide)
  simp only [show (2 ^ (64 - 32) - 1) <<< 32 = 0xFFFFFFFF00000000 by decide,
    show (2 ^ (64 - 48) - 1) <<< 48 = 0xFFFF000000000000 by decide,
    show (2 ^ (64 - 56) - 1) <<< 56 = 0xFF00000000000000 by decide] at m1 m2 m3
  unfold fbN
  by_cases c1 : 2 ^ 32 ≤ x
  · rw [ite_t (m1.mpr c1)]
    by_cases c2 : 2 ^ 48 ≤ x
    · rw [ite_t (m2.mpr c2)]
      by_cases c3 : 2 ^ 56 ≤ x
      · rw [ite_t (m3.mpr c3)]
        have : (x >>> 56) &&& 255 = x >>> 56 := by
          rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
          exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega))
        rw [this]; exact leaf c3 (by omega) (by decide)
      · rw [ite_f (fun h => c3 (m3.mp h))]
        exact leaf c2 (by omega) (by decide)
    · rw [ite_f (fun h => c2 (m2.mp h))]
      have m4 := mask_ne_zero (x := x) (k := 40) (hi := 48) (by omega) (by decide)
      simp only [show (2 ^ (48 - 40) - 1) <<< 40 = 0x0000FF0000000000 by decide] at m4
      by_cases c4 : 2 ^ 40 ≤ x
      · rw [ite_t (m4.mpr c4)]; exact leaf c4 (by omega) (by decide)
      · rw [ite_f (fun h => c4 (m4.mp h))]; exact leaf c1 (by omega) (by decide)
  · rw [ite_f (fun h => c1 (m1.mp h))]
    have m5 := mask_ne_zero (x := x) (k := 16) (hi := 32) (by omega) (by decide)
    have m6 := mask_ne_zero (x := x) (k := 24) (hi := 32) (by omega) (by decide)
    simp only [show (2 ^ (32 - 16) - 1) <<< 16 = 0xFFFF0000 by decide,
      show (2 ^ (32 - 24) - 1) <<< 24 = 0xFF000000 by decide] at m5 m6
    by_cases c5 : 2 ^ 16 ≤ x
    · rw [ite_t (m5.mpr c5)]
      by_cases c6 : 2 ^ 24 ≤ x
      · rw [ite_t (m6.mpr c6)]; exact leaf c6 (by omega) (by decide)
      · rw [ite_f (fun h => c6 (m6.mp h))]; exact leaf c5 (by omega) (by decide)
    · rw [ite_f (fun h => c5 (m5.mp h))]
      have m7 := mask_ne_zero (x := x) (k := 8) (hi := 16) (by omega) (by decide)
      simp only [show (2 ^ (16 - 8) - 1) <<< 8 = 0xFF00 by decide] at m7
      by_cases c7 : 2 ^ 8 ≤ x
      · rw [ite_t (m7.mpr c7)]; exact leaf c7 (by omega) (by decide)
      · rw [ite_f (fun h => c7 (m7.mp h))]
        have := leaf (x := x) (k := 0) (c := 56) (by omega) (by omega) (by decide)
        simpa using this

/-- The bits of `x` from its top bit `fbN x` (MSB first): set there,
clear before. -/
theorem fbN_bits {x : Nat} (h0 : 0 < x) (h1 : x < 2 ^ 64) :
    fbN x ≤ 63 ∧ x.testBit (63 - fbN x) = true ∧ ∀ i, i < fbN x → x.testBit (63 - i) = false := by
  obtain ⟨hle, hl, hu⟩ := fbN_spec h0 h1
  refine ⟨hle, ?_, fun i hi => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide)
    (by omega)))⟩
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hp := Nat.two_pow_pos (63 - fbN x)
  have e1 : 1 ≤ x / 2 ^ (63 - fbN x) := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have e2 : x / 2 ^ (63 - fbN x) < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by
    rw [show 64 - fbN x = (63 - fbN x) + 1 by omega, Nat.pow_succ] at hu; omega)
  simp only [decide_eq_true_eq]; omega

/-! ### `BITMASK` -/

/-- `BITMASK(p) = 0x7FFFFFFFFFFFFFFF >> p` is `2^(63 - p) - 1`. -/
theorem bitmask_eq {p : Nat} (hp : p ≤ 63) : 0x7FFFFFFFFFFFFFFF >>> p = 2 ^ (63 - p) - 1 := by
  rw [Nat.shiftRight_eq_div_pow]
  have h2 : (0x7FFFFFFFFFFFFFFF : Nat) = 2 ^ 63 - 1 := by decide
  have hp2 := Nat.two_pow_pos p
  have hq := Nat.two_pow_pos (63 - p)
  have e : (2 : Nat) ^ 63 = 2 ^ (63 - p) * 2 ^ p := by rw [← Nat.pow_add]; congr 1; omega
  rw [h2]
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul, e]; omega
  · rw [Nat.add_mul, Nat.sub_mul, e]; omega

/-- `x & BITMASK(p)`. -/
theorem and_bitmask {x p : Nat} (hp : p ≤ 63) : x &&& (0x7FFFFFFFFFFFFFFF >>> p) = x % 2 ^ (63 - p) := by
  rw [bitmask_eq hp, Nat.and_two_pow_sub_one_eq_mod]

/-! ### The scan -/

/-- Word `w` of the C set, as a natural. -/
def wordN (ws : List (BitVec 64)) (w : Nat) : Nat := (ws.getD w 0).toNat

theorem wordN_lt (ws : List (BitVec 64)) (w : Nat) : wordN ws w < 2 ^ 64 := (ws.getD w 0).isLt

theorem wordN_bit {n : Nat} {ws : List (BitVec 64)} {s : VSet n} (h : Rep n ws s) {w b : Nat} (hb : b < 64) :
    (wordN ws w).testBit (63 - b) = s.mem (64 * w + b) := by
  rw [← h.2, wmem, wordN, show (64 * w + b) / 64 = w by omega, show (64 * w + b) % 64 = b by omega]
  rfl

variable {n : Nat}

/-- **The scan's invariant** at word `w` with `setwd = x`, from `st`. -/
structure Inv (s : VSet n) (st w x : Nat) : Prop where
  lt : x < 2 ^ 64
  st_le : st ≤ 64 * (w + 1)
  below : ∀ v, st ≤ v → v < 64 * w → s.mem v = false
  bits : ∀ b, b < 64 → x.testBit (63 - b) = (decide (st ≤ 64 * w + b) && s.mem (64 * w + b))

section
variable {s : VSet n} {st w x : Nat}

/-- A nonzero `setwd`: the member at its top bit. -/
theorem Inv.found (h : Inv s st w x) (hx : x ≠ 0) {pos : Option Nat} (hst : VSet.scanStart pos = st) :
    s.nextElem pos = some (64 * w + fbN x) := by
  obtain ⟨hle, hb, hlt⟩ := fbN_bits (Nat.pos_of_ne_zero hx) h.lt
  rw [VSet.nextElem_eq_some_iff, hst]
  have e := h.bits _ (by omega : fbN x < 64)
  rw [hb] at e
  simp only [Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq] at e
  refine ⟨e.2, e.1, fun v hv hvl => ?_⟩
  by_cases hw : v < 64 * w
  · exact h.below v hv hw
  · have e' := h.bits (v - 64 * w) (by omega)
    rw [hlt _ (by omega), show 64 * w + (v - 64 * w) = v by omega] at e'
    simp only [hv, decide_true, Bool.true_and] at e'
    exact e'.symm

/-- A zero `setwd` at the last word: no member. -/
theorem Inv.none (h : Inv s st w 0) (hend : ∀ v, 64 * (w + 1) ≤ v → s.mem v = false) {pos : Option Nat}
    (hst : VSet.scanStart pos = st) : s.nextElem pos = none := by
  rw [VSet.nextElem_eq_none_iff, hst]
  intro v hv
  by_cases h1 : v < 64 * w
  · exact h.below v hv h1
  · by_cases h2 : v < 64 * (w + 1)
    · have e := h.bits (v - 64 * w) (by omega)
      rw [Nat.zero_testBit, show 64 * w + (v - 64 * w) = v by omega] at e
      simp only [hv, decide_true, Bool.true_and] at e
      exact e.symm
    · exact hend v (by omega)

/-- A zero `setwd`, then the next word. -/
theorem Inv.next {ws : List (BitVec 64)} (hr : Rep n ws s) (h : Inv s st w 0) :
    Inv s st (w + 1) (wordN ws (w + 1)) := by
  refine ⟨wordN_lt _ _, by have := h.st_le; omega, fun v hv hvl => ?_, fun b hb => ?_⟩
  · by_cases h1 : v < 64 * w
    · exact h.below v hv h1
    · have e := h.bits (v - 64 * w) (by omega)
      rw [Nat.zero_testBit, show 64 * w + (v - 64 * w) = v by omega] at e
      simp only [hv, decide_true, Bool.true_and] at e
      exact e.symm
  · rw [wordN_bit hr hb, show 64 * (w + 1) + b = 64 * (w + 1) + b from rfl]
    have := h.st_le
    simp only [show st ≤ 64 * (w + 1) + b by omega, decide_true, Bool.true_and]

end

/-- The start for `pos < 0`: word 0, whole. -/
theorem inv_start_none {ws : List (BitVec 64)} {s : VSet n} (hr : Rep n ws s) : Inv s 0 0 (wordN ws 0) :=
  ⟨wordN_lt _ _, by omega, fun v _ hv => absurd hv (by omega), fun b hb => by
    rw [wordN_bit hr hb]; simp⟩

/-- The start for `pos = p ≥ 0`: word `p / 64`, masked by `BITMASK(p % 64)`. -/
theorem inv_start_some {ws : List (BitVec 64)} {s : VSet n} (hr : Rep n ws s) (p : Nat) :
    Inv s (p + 1) (p / 64) (wordN ws (p / 64) % 2 ^ (63 - p % 64)) := by
  refine ⟨Nat.lt_of_le_of_lt (Nat.mod_le _ _) (wordN_lt _ _), by omega, fun v hv hvl => absurd hvl (by omega),
    fun b hb => ?_⟩
  rw [Nat.testBit_mod_two_pow, wordN_bit hr hb]
  by_cases hbp : p % 64 < b
  · simp only [show 63 - b < 63 - p % 64 by omega, decide_true, Bool.true_and, show p + 1 ≤ 64 * (p / 64) + b by omega]
  · simp only [show ¬ 63 - b < 63 - p % 64 by omega, decide_false, Bool.false_and, show ¬ p + 1 ≤ 64 * (p / 64) + b by omega]

/-- Past the last word, no member. -/
theorem rep_end {ws : List (BitVec 64)} {s : VSet n} (hr : Rep n ws s) {w : Nat} (hw : w + 1 = Graphs.words n) :
    ∀ v, 64 * (w + 1) ≤ v → s.mem v = false := by
  intro v hv
  rw [← hr.2]
  exact hr.wmem_ge (by unfold Graphs.words at hw; omega)

/-! ### The connecting lemma -/

/-- **`nextelement`'s value, as a function of the words**: the scan from
word `w` with `setwd = x` over `fuel` words, as the C loop runs it. -/
def scanC (ws : List (BitVec 64)) (m : Nat) : Nat → Nat → Nat → Int
  | 0, _, _ => -1
  | fuel + 1, w, x =>
    if x ≠ 0 then ((64 * w + fbN x : Nat) : Int)
    else if w + 1 = m then -1 else scanC ws m fuel (w + 1) (wordN ws (w + 1))

/-- The result `nextelement` must return: `-1` for `none`. -/
def nextResult {n : Nat} (s : VSet n) (pos : Option Nat) : Int :=
  match s.nextElem pos with
  | none => -1
  | some v => v

/-- **The scan computes `nextElem`** under `Rep`, from the invariant with
enough fuel. -/
theorem scanC_eq {ws : List (BitVec 64)} {s : VSet n} (hr : Rep n ws s) {pos : Option Nat} :
    ∀ fuel w x, w + fuel = Graphs.words n → w < Graphs.words n → Inv s (VSet.scanStart pos) w x →
      scanC ws (Graphs.words n) fuel w x = nextResult s pos := by
  intro fuel
  induction fuel with
  | zero => intro w x hw hlt _; omega
  | succ f ih =>
    intro w x hw hlt h
    unfold scanC nextResult
    by_cases hx : x ≠ 0
    · rw [ite_t hx, h.found hx rfl]
    · rw [ite_f hx]
      obtain rfl : x = 0 := by omega
      by_cases he : w + 1 = Graphs.words n
      · rw [ite_t he, h.none (rep_end hr he) rfl]
      · rw [ite_f he]
        exact ih _ _ (by omega) (by omega) (h.next hr)

/-- **`nextelement`'s value** (the connecting lemma): for `pos < n`,
the C scan from its start returns `nextElem`'s result. -/
theorem nextelement_value {ws : List (BitVec 64)} {s : VSet n} (hr : Rep n ws s) (pos : Int) (h1 : pos < n) :
    (if pos < 0 then scanC ws (Graphs.words n) (Graphs.words n) 0 (wordN ws 0)
      else scanC ws (Graphs.words n) (Graphs.words n - pos.toNat / 64) (pos.toNat / 64)
        (wordN ws (pos.toNat / 64) % 2 ^ (63 - pos.toNat % 64))) =
      nextResult s (if pos < 0 then none else some pos.toNat) := by
  by_cases hp : pos < 0
  · simp only [hp, ↓reduceIte]
    exact scanC_eq hr _ 0 _ (by omega) words_pos (inv_start_none hr)
  · simp only [hp, ↓reduceIte]
    have := div_lt_words (n := n) (v := pos.toNat) (by omega)
    exact scanC_eq hr _ _ _ (by omega) this (inv_start_some hr pos.toNat)

end LvccNautyProofs

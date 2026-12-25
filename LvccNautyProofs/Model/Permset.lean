/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.SetOps
import LvccNautyProofs.Model.Next

/-!
# `permset` (nautil.c:154-184)

```c
if (m == 1)
{
    *set2 = 0; setw = set1[0];
    while (setw != 0) { TAKEBIT(b,setw); *set2 |= bit[perm[b]]; }
}
else
{
    EMPTYSET0(set2,m);
    for (w = 0; w < m; ++w)
    {
        setw = set1[w];
        while (setw != 0) { TAKEBIT(b,setw); pos = perm[TIMESWORDSIZE(w)+b]; ADDELEMENT0(set2,pos); }
    }
}
```

`TAKEBIT(b, setw)` is `b = FIRSTBITNZ(setw); setw ^= bit[b]` (nauty.h:741):
`b = fbN setw` (the pilot's `fbN_bits`), the least member of the rest of
the word. At `m = 1` the `|= bit[perm[b]]` is `ADDELEMENT` at word 0, since
`perm[b] < n ≤ 64` (`addEl_word0`).

The invariant (`PInv`) at word `w` with `setw = x`: `set2` represents the
image of the members already taken (`partImg` of `procd w x`: below word
`w`, or in word `w` with their bit cleared in `x`), and `x`'s bits are word
`w`'s. `PInv.take` is one `TAKEBIT` round (and `x` decreases, `take_lt`),
`PInv.word_start` and `PInv.word_end` move between words, `PInv.init`
starts on the empty set and `PInv.final` ends with the whole image:
`permImg` (the spec's `permImage`), which is Hex's `permset` for a map
into `n` (`permImg_eq_permset`).
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

variable {n : Nat}

/-- The image of the members `v` of `s` with `P v`. -/
def partImg (s : VSet n) (perm : Array Nat) (P : Nat → Bool) : VSet n :=
  VSet.ofFn fun u => (List.range n).any fun v => s.mem v && P v && perm[v]! == u

/-- The whole image (the spec's `permImage`). -/
def permImg (s : VSet n) (perm : Array Nat) : VSet n :=
  VSet.ofFn fun j => (List.range n).any fun i => s.mem i && perm[i]! == j

theorem mem_partImg (s : VSet n) (perm : Array Nat) (P : Nat → Bool) (u : Nat) :
    (partImg s perm P).mem u = (decide (u < n) && (List.range n).any fun v => s.mem v && P v && perm[v]! == u) :=
  VSet.mem_ofFn _ _

theorem partImg_congr (s : VSet n) (perm : Array Nat) {P Q : Nat → Bool} (h : ∀ v, s.mem v = true → P v = Q v) :
    partImg s perm P = partImg s perm Q := by
  refine VSet.ext fun u => ?_
  rw [mem_partImg, mem_partImg]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨v, hv, ⟨hs, hp⟩, he⟩; exact ⟨v, hv, ⟨hs, h v hs ▸ hp⟩, he⟩
  · rintro ⟨v, hv, ⟨hs, hp⟩, he⟩; exact ⟨v, hv, ⟨hs, (h v hs).symm ▸ hp⟩, he⟩

theorem partImg_false (s : VSet n) (perm : Array Nat) : partImg s perm (fun _ => false) = VSet.empty := by
  refine VSet.ext fun u => ?_
  rw [mem_partImg, VSet.mem_empty]; simp

theorem partImg_true (s : VSet n) (perm : Array Nat) : partImg s perm (fun _ => true) = permImg s perm := by
  refine VSet.ext fun u => ?_
  rw [mem_partImg, permImg, VSet.mem_ofFn]; simp

/-- For a map into `n`, the image is Hex's `permset`. -/
theorem permImg_eq_permset (s : VSet n) {perm : Array Nat} (hp : ∀ i, i < n → perm[i]! < n) :
    permImg s perm = s.permset perm := by
  refine VSet.ext fun u => ?_
  rw [permImg, VSet.mem_ofFn, VSet.permset, VSet.mem_image]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq, List.mem_range]
  constructor
  · rintro ⟨hu, v, hv, hs, he⟩; exact ⟨v, hv, ⟨hs, he⟩, he ▸ hp v hv⟩
  · rintro ⟨v, hv, ⟨hs, he⟩, _⟩; exact ⟨he ▸ hp v hv, v, hv, hs, he⟩

/-- Taking one more member `v` adds `perm[v]`. -/
theorem partImg_insert (s : VSet n) (perm : Array Nat) {P Q : Nat → Bool} {v : Nat} (hv : s.mem v = true)
    (hQ : ∀ v', s.mem v' = true → Q v' = (P v' || v' == v)) (hpv : perm[v]! < n) :
    partImg s perm Q = (partImg s perm P).insert perm[v]! := by
  have hvn := VSet.mem_lt hv
  refine VSet.ext fun u => ?_
  rw [VSet.mem_insert' , mem_partImg, mem_partImg]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq, List.mem_range, Bool.or_eq_true]
  constructor
  · rintro ⟨hu, v', hv', ⟨hs, hq⟩, he⟩
    rw [hQ v' hs] at hq
    simp only [Bool.or_eq_true, beq_iff_eq] at hq
    rcases hq with hq | rfl
    · exact Or.inl ⟨hu, v', hv', ⟨hs, hq⟩, he⟩
    · exact Or.inr ⟨he, hpv⟩
  · rintro (⟨hu, v', hv', ⟨hs, hq⟩, he⟩ | ⟨he, _⟩)
    · exact ⟨hu, v', hv', ⟨hs, by rw [hQ v' hs]; simp [hq]⟩, he⟩
    · exact ⟨he ▸ hpv, v, hvn, ⟨hv, by rw [hQ v hv]; simp⟩, he⟩

/-- Taken at word `w` with `setw = x`. -/
def procd (w : Nat) (x : BitVec 64) (v : Nat) : Bool :=
  decide (v < 64 * w) || (decide (v / 64 = w) && !x.getLsbD (63 - v % 64))

/-- `TAKEBIT`'s `b`, and the word after. -/
def takeB (x : BitVec 64) : Nat := fbN x.toNat
def takeRest (x : BitVec 64) : BitVec 64 := x ^^^ bitw (takeB x)

theorem takeB_spec {x : BitVec 64} (hx : x ≠ 0) :
    takeB x ≤ 63 ∧ x.getLsbD (63 - takeB x) = true ∧ ∀ i, i < takeB x → x.getLsbD (63 - i) = false := by
  have h0 : 0 < x.toNat := by
    refine Nat.pos_of_ne_zero fun h => hx ?_
    exact BitVec.eq_of_toNat_eq (by simp [h])
  obtain ⟨h1, h2, h3⟩ := fbN_bits h0 x.isLt
  exact ⟨h1, by rw [BitVec.getLsbD_eq_getElem (by omega)]; simpa [takeB, BitVec.getElem_eq_testBit_toNat] using h2,
    fun i hi => by
      have := h3 i hi
      rw [BitVec.getLsbD]; exact this⟩

theorem getLsbD_takeRest {x : BitVec 64} (hx : x ≠ 0) (i : Nat) :
    (takeRest x).getLsbD i = (x.getLsbD i && !decide (i = 63 - takeB x)) := by
  obtain ⟨h1, h2, _⟩ := takeB_spec hx
  unfold takeRest
  rw [BitVec.getLsbD_xor, getLsbD_bitw (by omega)]
  by_cases hi : i = 63 - takeB x
  · subst hi; simp [h2]
  · simp [hi]

/-- `TAKEBIT` clears a set bit, so `setw` decreases. -/
theorem take_lt {x : BitVec 64} (hx : x ≠ 0) : (takeRest x).toNat < x.toNat := by
  obtain ⟨h1, h2, _⟩ := takeB_spec hx
  have hle : (takeRest x).toNat ≤ x.toNat := Nat.le_of_testBit fun i hi => by
    have := getLsbD_takeRest hx i
    simp only [BitVec.getLsbD] at this
    rw [this] at hi
    simp only [Bool.and_eq_true] at hi
    exact hi.1
  have hne : (takeRest x).toNat ≠ x.toNat := fun e => by
    have h := getLsbD_takeRest hx (63 - takeB x)
    simp only [BitVec.getLsbD, e] at h
    simp only [BitVec.getLsbD] at h2
    rw [h2] at h; simp at h
  omega

/-! ### The invariant -/

/-- **`permset`'s invariant** at word `w`, `setw = x`, `set2 = acc`. -/
structure PInv (ws : List (BitVec 64)) (s : VSet n) (perm : Array Nat) (w : Nat) (x : BitVec 64)
    (acc : List (BitVec 64)) : Prop where
  rep : Rep n acc (partImg s perm (procd w x))
  sub : ∀ i, x.getLsbD i = true → (wd ws w).getLsbD i = true

/-- One `TAKEBIT` round: `b = takeB x`, `pos = perm[64 w + b]`, `ADDELEMENT(set2, pos)`. -/
theorem PInv.take {ws : List (BitVec 64)} {s : VSet n} {perm : Array Nat} (hr : Rep n ws s)
    (hp : ∀ i, i < n → perm[i]! < n) {w : Nat} {x : BitVec 64} {acc : List (BitVec 64)}
    (h : PInv ws s perm w x acc) (hx : x ≠ 0) :
    64 * w + takeB x < n ∧ PInv ws s perm w (takeRest x) (addEl acc perm[64 * w + takeB x]!) := by
  obtain ⟨hb63, hbit, _⟩ := takeB_spec hx
  have hmem : s.mem (64 * w + takeB x) = true := by
    rw [← hr.bit w (takeB x) (by omega)]; exact h.sub _ hbit
  have hvn := VSet.mem_lt hmem
  refine ⟨hvn, ⟨?_, fun i hi => ?_⟩⟩
  · rw [partImg_insert s perm (P := procd w x) hmem (fun v' hv' => ?_) (hp _ hvn)]
    · exact h.rep.addEl (hp _ hvn)
    · unfold procd
      rw [getLsbD_takeRest hx]
      by_cases hv1 : v' < 64 * w
      · simp [hv1]
      · by_cases hv2 : v' / 64 = w
        · have e : (63 - v' % 64 = 63 - takeB x) ↔ v' = 64 * w + takeB x := by omega
          by_cases hv3 : v' = 64 * w + takeB x
          · subst hv3
            have h1 : (64 * w + takeB x) / 64 = w := by omega
            have h2 : (64 * w + takeB x) % 64 = takeB x := by omega
            simp [h1, h2]
          · simp [hv1, hv2, hv3, show ¬ (63 - v' % 64 = 63 - takeB x) by omega]
        · have : v' ≠ 64 * w + takeB x := by omega
          simp [hv1, hv2, this]
  · rw [getLsbD_takeRest hx] at hi
    simp only [Bool.and_eq_true] at hi
    exact h.sub i hi.1

/-- The start of word `w` (`setw = set1[w]`), from "everything below word `w` taken". -/
theorem PInv.word_start {ws : List (BitVec 64)} {s : VSet n} {perm : Array Nat} (hr : Rep n ws s) {w : Nat}
    {acc : List (BitVec 64)} (h : Rep n acc (partImg s perm fun v => decide (v < 64 * w))) :
    PInv ws s perm w (wd ws w) acc := by
  refine ⟨?_, fun i hi => hi⟩
  rw [partImg_congr s perm (Q := fun v => decide (v < 64 * w)) fun v hv => ?_]
  · exact h
  · unfold procd
    by_cases hv1 : v < 64 * w
    · simp [hv1]
    · by_cases hv2 : v / 64 = w
      · have := hr.bit w (v % 64) (Nat.mod_lt _ (by decide))
        rw [show 64 * w + v % 64 = v by omega, hv] at this
        rw [show v / 64 = w from hv2] at *
        simp [hv1, this]
      · simp [hv1, hv2]

/-- The end of word `w` (`setw == 0`): everything below word `w + 1` taken. -/
theorem PInv.word_end {ws : List (BitVec 64)} {s : VSet n} {perm : Array Nat} {w : Nat} {acc : List (BitVec 64)}
    (h : PInv ws s perm w 0 acc) : Rep n acc (partImg s perm fun v => decide (v < 64 * (w + 1))) := by
  rw [← partImg_congr s perm (P := procd w 0) fun v _ => ?_]
  · exact h.rep
  · unfold procd
    by_cases hv1 : v < 64 * w
    · simp [hv1, show v < 64 * (w + 1) by omega]
    · by_cases hv2 : v / 64 = w
      · simp [hv1, hv2, show v < 64 * (w + 1) by omega]
      · simp [hv1, hv2, show ¬ v < 64 * (w + 1) by omega]

/-- The start: `set2` empty, nothing taken. -/
theorem PInv.init (s : VSet n) (perm : Array Nat) :
    Rep n (emptyWs n) (partImg s perm fun v => decide (v < 64 * 0)) := by
  rw [partImg_congr s perm (Q := fun _ => false) fun v _ => by simp]
  rw [partImg_false]; exact rep_empty n

/-- The end, after the `m` words: the whole image. -/
theorem PInv.final (s : VSet n) (perm : Array Nat) {acc : List (BitVec 64)}
    (h : Rep n acc (partImg s perm fun v => decide (v < 64 * Graphs.words n))) : Rep n acc (permImg s perm) := by
  rw [← partImg_true, ← partImg_congr s perm (P := fun v => decide (v < 64 * Graphs.words n)) fun v hv => ?_]
  · exact h
  · have := VSet.mem_lt hv
    have : v < 64 * Graphs.words n := by unfold Graphs.words; omega
    simp [this]

/-- At `m = 1` the C's `*set2 |= bit[perm[b]]` is `ADDELEMENT` at word 0. -/
theorem addEl_word0 {acc : List (BitVec 64)} {v : Nat} (hv : v < 64) :
    addEl acc v = acc.set 0 (wd acc 0 ||| bitw v) := by
  unfold addEl; rw [show v / 64 = 0 by omega, show v % 64 = v by omega]

end LvccNautyProofs

/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.IO

/-!
# canonio's `main`: its four loops on their ghost state (WP5, phase 2 ghost layer)

For the C-side proof, `c_loop` with an invariant on ghost values and a
measure. The loops of scripts/tracker/packages/nauty/canonio.c:

```c
n = 0;
for (k = 0; k < 4; ++k) { if (!getbyte(&b)) return 1; n |= (long)(b << (8 * k)); }   // (1)
...
for (i = 0; i < (size_t)n * m; ++i) {                                                  // (2)
    v = 0;
    for (k = 0; k < 8; ++k) { if (!getbyte(&b)) return 1; v |= b << (8 * k); }        // (2')
    g[i] = v;
}
...
for (i = 0; i < (size_t)n; ++i)                                                        // (3)
    for (k = 0; k < 4; ++k)
        if (!putbyte((unsigned long)((unsigned)lab[i] >> (8 * k)))) return 1;
for (i = 0; i < (size_t)n * m; ++i)                                                    // (4)
    for (k = 0; k < 8; ++k)
        if (!putbyte(h[i] >> (8 * k))) return 1;
```

* **The byte loops (1) and (2')**: ghost `(k, acc)` with `acc = partLE bs k`,
  the OR of the first `k` bytes `bs` shifted into place (`partLE_succ`, the
  step; `partLE_lt`, the bound that makes the casts and `|=` exact; `partLE_full`,
  the exit: `decodeLE`). Measure `w - k`.
* **The input position**: byte `k` of the vertex count is input byte `k`
  (`stdin_n`), byte `k` of word `i` is input byte `4 + 8 i + k` (`stdin_word`),
  and the input has exactly `4 + 8 n m` bytes (`length_stdinOf`), so no
  `getchar` returns `EOF` (the `return 1` branches are dead).
* **The output loops (3) and (4)**: ghost `j`, the bytes written so far, with
  the written text `(outC cs ws).take j` (`take_succ_outC`). Byte `4 i + k` is
  `ubyte32 cs[i] k` (`outC_lab`), byte `4 n + 8 i + k` is word `i`'s byte `k`
  (`outC_word`). At the end the text is `outOf (labOf n G) (canon n G)`
  (`outC_eq`, from `out_eq`). A `putchar` returning `EOF` ends the run with the
  text a prefix of that (`Says`' failed-output case).
-/

namespace LvccNautyProofs

open TrackerTheorems TrackerTheorems.Graphs Hex.GraphIso.Nauty

/-! ## Byte accumulation -/

/-- The first `k` bytes of `bs`, ORed in at `8 j`. -/
def partLE (bs : List Nat) (k : Nat) : Nat :=
  (List.range k).foldl (fun acc j => acc ||| (bs.getD j 0 <<< (8 * j))) 0

theorem partLE_zero (bs : List Nat) : partLE bs 0 = 0 := rfl

/-- **The step** `acc |= b << (8*k)`. -/
theorem partLE_succ (bs : List Nat) (k : Nat) :
    partLE bs (k + 1) = partLE bs k ||| (bs.getD k 0 <<< (8 * k)) := by
  simp [partLE, List.range_succ, List.foldl_append]

/-- **The exit**: all the bytes, `decodeLE`. -/
theorem partLE_full (bs : List Nat) : partLE bs bs.length = decodeLE bs := rfl

theorem shiftLeft_lt_of_byte {b : Nat} (hb : b < 256) (k : Nat) : b <<< (8 * k) < 2 ^ (8 * (k + 1)) := by
  rw [Nat.shiftLeft_eq, show 8 * (k + 1) = 8 * k + 8 by omega, Nat.pow_add, Nat.mul_comm]
  exact Nat.mul_lt_mul_of_pos_left (by simpa using hb) (Nat.two_pow_pos _)

theorem or_lt_two_pow {a b w : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) : a ||| b < 2 ^ w :=
  Nat.or_lt_two_pow ha hb

/-- **The bound**: with bytes below 256, the first `k` fit in `8 k` bits. -/
theorem partLE_lt {bs : List Nat} (hb : ∀ b ∈ bs, b < 256) (k : Nat) : partLE bs k < 2 ^ (8 * k) := by
  induction k with
  | zero => simp [partLE]
  | succ k ih =>
    rw [partLE_succ]
    have hbk : bs.getD k 0 < 256 := by
      rw [List.getD_eq_getElem?_getD]
      cases h : bs[k]? with
      | none => simp
      | some b => exact hb b (List.mem_of_getElem? h)
    refine or_lt_two_pow (Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega) (by omega)))
      (shiftLeft_lt_of_byte hbk k)

/-- Each shifted byte of the loop fits its C type: below `2^32` for the count's
4 bytes (so `(long)(b << 8k)` is the value), below `2^64` for a word's 8 (so
`b << 8k` does not wrap). -/
theorem shifted_lt {b : Nat} (hb : b < 256) {k w : Nat} (hk : k < w) : b <<< (8 * k) < 2 ^ (8 * w) :=
  Nat.lt_of_lt_of_le (shiftLeft_lt_of_byte hb k) (Nat.pow_le_pow_right (by omega) (by omega))

theorem bytes_lt_256 (l : List (BitVec 8)) : ∀ b ∈ l.map (·.toNat), b < 256 := by
  intro b hb
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb
  exact x.isLt

/-! ## The input, by position -/

variable {n : Nat}

/-- A flatMap of lists of uniform length `w`, read at `w * i + k`. -/
theorem getElem?_flatMap_uniform {α β : Type} (f : α → List β) (w : Nat) :
    ∀ (l : List α), (∀ a ∈ l, (f a).length = w) → ∀ i k, k < w →
      (l.flatMap f)[w * i + k]? = (l[i]?).bind fun a => (f a)[k]?
  | [], _, i, k, _ => by simp
  | a :: l, hf, i, k, hk => by
    rw [List.flatMap_cons]
    have ha := hf a (List.mem_cons_self ..)
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [ha]; exact hk)]
      simp
    | succ i =>
      rw [List.getElem?_append_right (by rw [ha]; rw [Nat.mul_succ]; omega), ha,
        show w * (i + 1) + k - w = w * i + k by rw [Nat.mul_succ]; omega,
        getElem?_flatMap_uniform f w l (fun b hb => hf b (List.mem_cons_of_mem _ hb)) i k hk]
      simp

theorem length_flatMap_uniform {α β : Type} (f : α → List β) (w : Nat) :
    ∀ (l : List α), (∀ a ∈ l, (f a).length = w) → (l.flatMap f).length = w * l.length
  | [], _ => by simp
  | a :: l, hf => by
    rw [List.flatMap_cons, List.length_append, hf a (List.mem_cons_self ..),
      length_flatMap_uniform f w l (fun b hb => hf b (List.mem_cons_of_mem _ hb))]
    simp [Nat.mul_succ]; omega

theorem length_le32 (v : BitVec 32) : (le32 v).length = 4 := rfl
theorem length_le64 (v : BitVec 64) : (le64 v).length = 8 := by simp [le64]

/-- **The input's length**: `getchar` answers `4 + 8 n m` bytes, then `EOF`. -/
theorem length_stdinOf (G : Graph n) :
    (NautyCanonIO.stdinOf G).length = 4 + 8 * (n * words n) := by
  rw [stdinOf_eq, List.length_append, length_le32,
    length_flatMap_uniform le64 8 _ (fun a _ => length_le64 a), length_gWords]

/-- Input byte `k < 4` is byte `k` of the vertex count. -/
theorem stdin_n (G : Graph n) {k : Nat} (hk : k < 4) :
    (NautyCanonIO.stdinOf G)[k]? = (le32 (BitVec.ofNat 32 n))[k]? := by
  rw [stdinOf_eq, List.getElem?_append_left (by rw [length_le32]; exact hk)]

/-- Input byte `4 + 8 i + k` is byte `k` of word `i` of the graph. -/
theorem stdin_word (G : Graph n) {i k : Nat} (hi : i < n * words n) (hk : k < 8) :
    (NautyCanonIO.stdinOf G)[4 + 8 * i + k]? =
      (le64 ((gWords G)[i]'(by rw [length_gWords]; exact hi)))[k]? := by
  rw [stdinOf_eq, List.getElem?_append_right (by rw [length_le32]; omega), length_le32,
    show 4 + 8 * i + k - 4 = 8 * i + k by omega,
    getElem?_flatMap_uniform le64 8 _ (fun a _ => length_le64 a) i k hk,
    List.getElem?_eq_getElem (by rw [length_gWords]; exact hi)]
  rfl

/-- The vertex count's bytes, as the loop reads them, decode to `n`. -/
theorem partLE_n {n : Nat} (hn : n ≤ NautyCanonIO.nMax) :
    partLE ((le32 (BitVec.ofNat 32 n)).map (·.toNat)) 4 = n := by
  have : ((le32 (BitVec.ofNat 32 n)).map (·.toNat)).length = 4 := by simp [length_le32]
  rw [← this, partLE_full, decodeLE_n hn]

/-- A word's bytes, as the inner loop reads them, decode to the word. -/
theorem partLE_word (w : BitVec 64) : partLE ((le64 w).map (·.toNat)) 8 = w.toNat := by
  have h := partLE_full ((le64 w).map (·.toNat))
  rw [List.length_map, length_le64] at h
  rw [h, decodeLE_le64]

/-! ## The output, by position -/

/-- What the C writes, all of it: `lab`'s bytes, then `h`'s words' bytes. -/
def outC (cs : List Int) (ws : List (BitVec 64)) : List Nat := labOut cs ++ wordsOut ws

theorem length_labOut (cs : List Int) : (labOut cs).length = 4 * cs.length :=
  length_flatMap_uniform _ 4 cs (fun _ _ => by simp)

theorem length_wordsOut (ws : List (BitVec 64)) : (wordsOut ws).length = 8 * ws.length :=
  length_flatMap_uniform _ 8 ws (fun _ _ => length_encodeLE _ _)

/-- **The output step**: writing byte `j` extends the text by it. -/
theorem take_succ_outC (cs : List Int) (ws : List (BitVec 64)) {j : Nat} (hj : j < (outC cs ws).length) :
    (outC cs ws).take (j + 1) = (outC cs ws).take j ++ [(outC cs ws)[j]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl

/-- Byte `4 i + k` is byte `k` of `(unsigned)lab[i]`. -/
theorem outC_lab (cs : List Int) (ws : List (BitVec 64)) {i k : Nat} (hi : i < cs.length) (hk : k < 4) :
    (outC cs ws)[4 * i + k]? = some (ubyte32 cs[i] k) := by
  rw [outC, List.getElem?_append_left (by rw [length_labOut]; omega), labOut,
    getElem?_flatMap_uniform _ 4 cs (fun _ _ => by simp) i k hk, List.getElem?_eq_getElem hi]
  simp [hk]

/-- Byte `4 n + 8 i + k` is byte `k` of `h[i]`, `(h[i] >> (8*k)) & 0xff`. -/
theorem outC_word (cs : List Int) (ws : List (BitVec 64)) {i k : Nat} (hi : i < ws.length) (hk : k < 8) :
    (outC cs ws)[4 * cs.length + 8 * i + k]? = some ((ws[i].toNat >>> (8 * k)) % 256) := by
  rw [outC, List.getElem?_append_right (by rw [length_labOut]; omega), length_labOut,
    show 4 * cs.length + 8 * i + k - 4 * cs.length = 8 * i + k by omega, wordsOut,
    getElem?_flatMap_uniform _ 8 ws (fun _ _ => length_encodeLE _ _) i k hk, List.getElem?_eq_getElem hi]
  simp [encodeLE, hk]

/-- `putbyte`'s value: `(int)(b & 0xff)` of `b < 2^64` is `b % 256`, which `putchar`
writes as the `unsigned char` of that value. -/
theorem byte_of_and (b : Nat) : b &&& 0xff = b % 256 := by
  rw [show (0xff : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- **The output's end**: the whole text is `outOf (labOf n G) (canon n G)`, for
the `lab` and `h` densenauty returns. -/
theorem outC_eq (G : Graph n) (h : 0 < n) (hn : n ≤ NautyCanonIO.nMax) {cs : List Int}
    (hcs : IntArr cs (res G h).canonlab) (rows : Fin n → List (BitVec 64))
    (hr : ∀ i, Rep n (rows i) ((res G h).canong[i.val]!)) :
    (outC cs ((List.finRange n).flatMap rows)).map Char.ofNat = NautyCanonIO.outOf (labOf n G) (canon n G) :=
  out_eq G h hn hcs rows hr

/-- The lengths at the loops' bounds: `lab` has `n` entries, `h` has `n m` words. -/
theorem length_cs (G : Graph n) (h : 0 < n) {cs : List Int} (hcs : IntArr cs (res G h).canonlab) :
    cs.length = n := hcs.1.trans (canonlab_size' G h)

theorem length_rows (rows : Fin n → List (BitVec 64)) (hr : ∀ i, (rows i).length = words n) :
    ((List.finRange n).flatMap rows).length = n * words n := by
  rw [length_flatMap_uniform _ (words n) _ (fun a _ => hr a), List.length_finRange, Nat.mul_comm]

/-- Word `m r + k` of `h`, as the C reads it, is word `k` of row `r`. -/
theorem rows_word (rows : Fin n → List (BitVec 64)) (hr : ∀ i, (rows i).length = words n) (r : Fin n) {k : Nat}
    (hk : k < words n) : ((List.finRange n).flatMap rows)[words n * r.val + k]? = (rows r)[k]? := by
  rw [getElem?_flatMap_uniform _ (words n) _ (fun a _ => hr a) r.val k hk]
  simp

/-! ## The measures -/

theorem byte_measure {k w : Nat} (hk : k < w) : w - (k + 1) < w - k := by omega

end LvccNautyProofs

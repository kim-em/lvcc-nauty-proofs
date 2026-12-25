/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Start
import LvccNautyProofs.Model.Arrays
import LvccNautyProofs.Math.Canon
import TrackerTheorems.NautyCanonIO.Canon

/-!
# canonio's input and output, as pure functions (WP5, phase 1)

canonio's `main` (scripts/tracker/packages/nauty/canonio.c) reads with
`getchar` the 4 bytes of `n`, low byte first, and then `n * m` setwords, 8
bytes each, low byte first, ORing each byte `b` in at `b << (8*k)`. It writes
with `putchar` each `lab[i]` as `(unsigned)lab[i] >> (8*k)` for `k < 4`, and
each word of `h` as `h[i] >> (8*k)` for `k < 8`, each byte `& 0xff`.

This file proves, with no reference to the C semantics:
- **decode**: the OR-of-shifted-bytes loop inverts the little-endian
  encoding (`decodeLE_encodeLE`), so `n` and every word read back exactly
  (`decodeLE_le32`, `decodeLE_le64`); the words of the input, in read order,
  are the rows of `G` (`gWords`, `getElem_gWords`), and `Graph.bytes` is
  their bytes (`bytes_eq_gWords`);
- **output**: what the C writes for the `lab` and `h` densenauty returns
  (`DensenautySpec`'s post: `res`'s `canonlab` and `canong`) is
  `outOf (labOf n G) (canon n G)` (`out_eq`). The labelling is HexGraphIso's
  checked label read off `canonlab` (`labOf_fn`), and the canonical rows are
  the rows of the canonical form (`canong_mem`); a represented set has
  exactly one word list (`Rep.words_unique`).
-/

namespace LvccNautyProofs

open TrackerTheorems TrackerTheorems.Graphs Hex.GraphIso.Nauty

/-! ## Little-endian bytes -/

/-- The C loop `v = 0; for k < w: v |= b[k] << (8*k)`, on naturals. -/
def decodeLE (bs : List Nat) : Nat :=
  (List.range bs.length).foldl (fun acc k => acc ||| (bs.getD k 0 <<< (8 * k))) 0

/-- The `w` bytes of `x`, low byte first: `(x >> (8*k)) & 0xff`. -/
def encodeLE (x w : Nat) : List Nat :=
  (List.range w).map fun k => (x >>> (8 * k)) % 256

theorem length_encodeLE (x w : Nat) : (encodeLE x w).length = w := by simp [encodeLE]

theorem testBit_foldl_encode (x w i : Nat) :
    ((List.range w).foldl (fun acc k => acc ||| ((encodeLE x w).getD k 0 <<< (8 * k))) 0).testBit i =
      (decide (i < 8 * w) && x.testBit i) := by
  -- generalise the list being read, keeping its entries
  suffices h : ∀ w' ≤ w, ((List.range w').foldl
      (fun acc k => acc ||| ((encodeLE x w).getD k 0 <<< (8 * k))) 0).testBit i =
      (decide (i < 8 * w') && x.testBit i) from h w (Nat.le_refl _)
  intro w' hw'
  induction w' with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.testBit_or, ih (by omega)]
    have hj : j < (encodeLE x w).length := by rw [length_encodeLE]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    simp only [encodeLE, List.getElem_map, List.getElem_range, Nat.testBit_shiftLeft]
    rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases h1 : i < 8 * j
    · have : ¬ (i ≥ 8 * j) := by omega
      simp [h1, show i < 8 * (j + 1) by omega, this]
    · by_cases h2 : i < 8 * (j + 1)
      · have e : 8 * j + (i - 8 * j) = i := by omega
        simp [h1, h2, show i ≥ 8 * j by omega, show i - 8 * j < 8 by omega, e]
      · simp [h1, h2, show ¬ (i - 8 * j < 8) by omega]

/-- **Decoding inverts encoding** below `2^(8w)`. -/
theorem decodeLE_encodeLE {x w : Nat} (hx : x < 2 ^ (8 * w)) : decodeLE (encodeLE x w) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [decodeLE, length_encodeLE, testBit_foldl_encode]
  by_cases hi : i < 8 * w
  · simp [hi]
  · simp only [hi, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))).symm

/-- `le32`'s bytes are the encoding. -/
theorem le32_toNat (v : BitVec 32) : (le32 v).map (·.toNat) = encodeLE v.toNat 4 := by
  simp [le32, encodeLE, List.range_succ, BitVec.extractLsb'_toNat]

/-- `le64`'s bytes are the encoding. -/
theorem le64_toNat (v : BitVec 64) : (le64 v).map (·.toNat) = encodeLE v.toNat 8 := by
  simp [le64, encodeLE, BitVec.extractLsb'_toNat]

/-- The C reads back `n` from its 4 input bytes. -/
theorem decodeLE_le32 (v : BitVec 32) : decodeLE ((le32 v).map (·.toNat)) = v.toNat := by
  rw [le32_toNat]; exact decodeLE_encodeLE v.isLt

/-- The C reads back each word from its 8 input bytes. -/
theorem decodeLE_le64 (v : BitVec 64) : decodeLE ((le64 v).map (·.toNat)) = v.toNat := by
  rw [le64_toNat]; exact decodeLE_encodeLE v.isLt

/-- The vertex count's bytes: `n < 2^32`. -/
theorem decodeLE_n {n : Nat} (hn : n ≤ NautyCanonIO.nMax) : decodeLE ((le32 (BitVec.ofNat 32 n)).map (·.toNat)) = n := by
  rw [decodeLE_le32, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hn (by decide))

/-- Each byte the C reads is below 256 (`getchar`'s `unsigned char`). -/
theorem toNat_lt_256 (b : BitVec 8) : b.toNat < 256 := b.isLt

/-! ## The input words in read order -/

/-- The input's `n * m` words, in the order the C reads them into `g`. -/
def gWords {n : Nat} (G : Graph n) : List (BitVec 64) :=
  (List.range n).flatMap fun i => if h : i < n then row G ⟨i, h⟩ else []

theorem length_row {n : Nat} (G : Graph n) (i : Fin n) : (row G i).length = words n := by simp [row]

/-- A flatMap of lists of length `m`, read at `m * i + k`. -/
theorem getElem_flatMap_uniform {α : Type} (f : Nat → List α) (m : Nat) :
    ∀ (N : Nat) (hf : ∀ i, i < N → (f i).length = m),
      ((List.range N).flatMap f).length = N * m ∧
      ∀ i k (hi : i < N) (hk : k < m) (h : m * i + k < ((List.range N).flatMap f).length),
        ((List.range N).flatMap f)[m * i + k] = (f i)[k]'(by rw [hf i hi]; exact hk)
  | 0, _ => ⟨by simp, fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | N + 1, hf => by
    obtain ⟨hl, hg⟩ := getElem_flatMap_uniform f m N (fun i hi => hf i (by omega))
    have hl' : ((List.range (N + 1)).flatMap f).length = (N + 1) * m := by
      rw [List.range_succ, List.flatMap_append, List.length_append, hl]; simp [hf N (by omega), Nat.succ_mul]
    refine ⟨hl', fun i k hi hk h => ?_⟩
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hiN : i < N
    · have hlt : m * i + k < ((List.range N).flatMap f).length := by
        rw [hl]
        have : m * i + m ≤ m * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hiN
        rw [Nat.mul_comm N]; omega
      rw [List.getElem_append_left hlt]
      exact hg i k hiN hk hlt
    · have hiN' : i = N := by omega
      subst hiN'
      have hge : ((List.range i).flatMap f).length ≤ m * i + k := by rw [hl, Nat.mul_comm]; omega
      rw [List.getElem_append_right hge]
      congr 1
      rw [hl, Nat.mul_comm]; omega

/-- The input has `n * m` words. -/
theorem length_gWords {n : Nat} (G : Graph n) : (gWords G).length = n * words n :=
  (getElem_flatMap_uniform _ (words n) n fun i hi => by simp [hi, length_row]).1

/-- **Word `m * i + k` of the input is word `k` of row `i`**: the block `g`
the C fills holds row `i` at byte offset `8 * m * i`. -/
theorem getElem_gWords {n : Nat} (G : Graph n) (i : Fin n) (k : Nat) (hk : k < words n)
    (h : words n * i.val + k < (gWords G).length) :
    (gWords G)[words n * i.val + k] = (row G i)[k]'(by rw [length_row]; exact hk) := by
  have := (getElem_flatMap_uniform (fun i => if h : i < n then row G ⟨i, h⟩ else []) (words n) n
    fun i hi => by simp [hi, length_row]).2 i.val k i.isLt hk h
  unfold gWords
  rw [this]
  simp [i.isLt]

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  simp only [List.flatMap_def]; rw [List.map_congr_left h]

theorem map_val_finRange (n : Nat) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun i _ _ => by simp

theorem flatMap_finRange {β : Type} (n : Nat) (f : Fin n → List β) :
    (List.finRange n).flatMap f = (List.range n).flatMap fun i => if h : i < n then f ⟨i, h⟩ else [] := by
  rw [← map_val_finRange, List.flatMap_map]
  congr 1
  funext i
  simp [i.isLt]

/-- **The graph's bytes are its input words' bytes**, in read order. -/
theorem bytes_eq_gWords {n : Nat} (G : Graph n) : G.bytes = (gWords G).flatMap le64 := by
  unfold Graph.bytes gWords
  rw [flatMap_finRange, List.flatMap_assoc]
  congr 1
  funext i
  by_cases h : i < n
  · simp [h, row, List.flatMap_map]
  · simp [h]

/-- The input, as the C reads it. -/
theorem stdinOf_eq {n : Nat} (G : Graph n) :
    NautyCanonIO.stdinOf G = le32 (BitVec.ofNat 32 n) ++ (gWords G).flatMap le64 := by
  rw [NautyCanonIO.stdinOf, bytes_eq_gWords]

/-! ## The canonical labelling and rows -/

variable {n : Nat}

/-- The run `densenauty`'s specification names (`DensenautySpec`). -/
def res (G : Graph n) (h : 0 < n) : RunResult n :=
  run n (rowsOf ((toHex G).singleColor h)) (List.range n).toArray [n - 1]

theorem res_eq (G : Graph n) (h : 0 < n) : res G h = runColored ((toHex G).singleColor h) := by
  rw [runColored, runColoredTraced]
  rw [initialPartition_singleColor]
  rfl

/-- **The labelling is the search's `canonlab`.** -/
theorem labOf_fn (G : Graph n) (h : 0 < n) (i : Fin n) :
    ((labOf n G).fn i).val = (res G h).canonlab[i.val]! := by
  have hs := searchResult?_isSome ((toHex G).singleColor h)
  obtain ⟨l, hl⟩ : ∃ l, Hex.GraphIso.Label.ofArray? n (runColored ((toHex G).singleColor h)).canonlab = some l := by
    rw [searchResult?, Option.isSome_map] at hs
    exact Option.isSome_iff_exists.mp hs
  have hlab : Hex.Graph.label (toHex G) h = l := by
    simp only [Hex.Graph.label, Hex.GraphIso.label, Hex.GraphIso.canonicalize]
    have : searchResult? ((toHex G).singleColor h) = some { form := ((toHex G).singleColor h).relabel l, label := l } := by
      rw [searchResult?, hl]; rfl
    simp [this]
  simp only [labOf, h, ↓reduceDIte, fn_ofLabel, hlab]
  rw [Hex.GraphIso.Label.ofArray?_get hl i.val i.isLt, res_eq]

theorem canonlab_size' (G : Graph n) (h : 0 < n) : (res G h).canonlab.size = n := by
  rw [res_eq]; exact canonlab_size _

/-- Every `canonlab` entry is a vertex. -/
theorem canonlab_lt (G : Graph n) (h : 0 < n) (i : Nat) (hi : i < n) : (res G h).canonlab[i]! < n := by
  rw [← labOf_fn G h ⟨i, hi⟩]; exact ((labOf n G).fn _).isLt

/-- **The canonical rows are the canonical form's rows.** -/
theorem canong_mem (G : Graph n) (h : 0 < n) (i j : Fin n) :
    ((res G h).canong[i.val]!).mem j.val = (canon n G).adj i j := by
  let C := (toHex G).singleColor h
  have hl : ∀ (k : Nat) (hk : k < n), ((Hex.Graph.label (toHex G) h).get ⟨k, hk⟩).val = (res G h).canonlab[k]! :=
    fun k hk => by rw [← labOf_fn G h ⟨k, hk⟩]; simp [labOf, h]
  have hrows := rowsOf_relabel_eq_leafRows (G := C) (l := Hex.Graph.label (toHex G) h) (canonlab_size' G h) hl
  have hc := canong_rows C
  rw [← res_eq] at hc
  -- entry `i` of both row lists
  have e1 : (res G h).canong[i.val]! = (leafRows { g := rowsOf C } (res G h).canonlab)[i.val]'(by
      simp [leafRows]) := by
    have := congrArg (fun l => l[i.val]?) hc
    simp only [List.getElem?_map, List.getElem?_range i.isLt, Option.map_some] at this
    rw [List.getElem?_eq_getElem (by simp [leafRows])] at this
    exact Option.some.inj this
  have e2 := congrArg (fun a => a[i.val]!) hrows
  rw [getElem!_rowsOf _ i.isLt, List.getElem!_toArray,
    getElem!_pos _ _ (by simp [leafRows])] at e2
  rw [e1, ← e2, mem_rowOf_lt _ i.isLt j.isLt]
  rw [canon_eq_relabel]
  simp only [Graph.relabel, Hex.GraphIso.Colored.relabel, Hex.Graph.adj_relabel]
  have hfn : ∀ k : Fin n, (labOf n G).fn k = (Hex.Graph.label (toHex G) h).get k := fun k => by
    simp [labOf, h]
  rw [hfn, hfn]
  exact adj_toHex G _ _

/-! ## A represented set's words -/

theorem wmem_eq_getLsbD {ws : List (BitVec 64)} {k b : Nat} (hb : b < 64) :
    wmem ws (64 * k + (63 - b)) = (ws.getD k 0).getLsbD b := by
  unfold wmem
  rw [show (64 * k + (63 - b)) / 64 = k by omega, show 63 - (64 * k + (63 - b)) % 64 = b by omega]

/-- **A set has one word list.** -/
theorem Rep.words_unique {ws ws' : List (BitVec 64)} {s : VSet n} (h : Rep n ws s) (h' : Rep n ws' s) : ws = ws' := by
  apply List.ext_getElem (h.1.trans h'.1.symm)
  intro k hk hk'
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have e := (h.2 (64 * k + (63 - b))).trans (h'.2 (64 * k + (63 - b))).symm
  rw [wmem_eq_getLsbD hb, wmem_eq_getLsbD hb, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] at e
  exact e

/-- The canonical rows, as words, are the canonical form's rows. -/
theorem rep_canong_words (G : Graph n) (h : 0 < n) (i : Fin n) {ws : List (BitVec 64)}
    (hw : Rep n ws ((res G h).canong[i.val]!)) : ws = row (canon n G) i := by
  refine hw.words_unique ⟨by simp [row], fun v => ?_⟩
  rw [wmem_row]
  by_cases hv : v < n
  · simp only [hv, ↓reduceDIte]; exact (canong_mem G h i ⟨v, hv⟩).symm
  · simp only [hv, ↓reduceDIte]
    cases hm : ((res G h).canong[i.val]!).mem v
    · rfl
    · exact absurd (VSet.mem_lt hm) hv

/-! ## The output -/

/-- The C's byte `k` of `(unsigned)v`: `((unsigned)v >> (8*k)) & 0xff`. -/
def ubyte32 (v : Int) (k : Nat) : Nat := ((v % 2 ^ 32).toNat >>> (8 * k)) % 256

/-- What the C writes for `lab`: each entry's 4 bytes. -/
def labOut (cs : List Int) : List Nat := cs.flatMap fun v => (List.range 4).map (ubyte32 v)

/-- What the C writes for `h`: each word's 8 bytes, `(h[i] >> (8*k)) & 0xff`. -/
def wordsOut (ws : List (BitVec 64)) : List Nat := ws.flatMap fun w => encodeLE w.toNat 8

theorem ubyte32_nat {a : Nat} (ha : a < 2 ^ 32) (k : Nat) : ubyte32 (a : Int) k = (a >>> (8 * k)) % 256 := by
  unfold ubyte32
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  rfl

/-- **The labelling's bytes**: the `int` array representing `canonlab` is written
as `labOf`'s bytes. -/
theorem labOut_eq (G : Graph n) (h : 0 < n) (hn : n ≤ NautyCanonIO.nMax) {cs : List Int}
    (hcs : IntArr cs (res G h).canonlab) : labOut cs = ((labOf n G).bytes).map (·.toNat) := by
  have hlen : cs.length = n := hcs.1.trans (canonlab_size' G h)
  have hcs' : cs = (List.range n).map fun i => (((res G h).canonlab[i]! : Nat) : Int) := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    have hi : i < (res G h).canonlab.size := by rw [canonlab_size']; omega
    have := hcs.2 i hi
    rw [List.getElem?_eq_getElem h1] at this
    simp only [List.getElem_map, List.getElem_range]
    rw [Option.some.inj this, getElem!_pos (res G h).canonlab i hi]
  rw [hcs', labOut, Perm.bytes, flatMap_finRange, List.map_flatMap, List.flatMap_map]
  refine flatMap_congr' fun i hm => ?_
  have hi : i < n := List.mem_range.mp hm
  · simp only [hi, ↓reduceDIte]
    rw [le32_toNat, BitVec.toNat_ofNat, labOf_fn G h ⟨i, hi⟩]
    have hlt : (res G h).canonlab[i]! < 2 ^ 32 :=
      Nat.lt_of_lt_of_le (canonlab_lt G h i hi)
        (Nat.le_trans hn (by decide))
    rw [Nat.mod_eq_of_lt hlt, encodeLE]
    exact List.map_congr_left fun k _ => ubyte32_nat hlt k

/-- **The canonical graph's bytes**: the rows representing `canong` are written
as `canon`'s bytes. -/
theorem wordsOut_eq (G : Graph n) (h : 0 < n) (rows : Fin n → List (BitVec 64))
    (hr : ∀ i, Rep n (rows i) ((res G h).canong[i.val]!)) :
    wordsOut ((List.finRange n).flatMap rows) = ((canon n G).bytes).map (·.toNat) := by
  rw [Graph.bytes, wordsOut, List.flatMap_assoc, List.map_flatMap]
  congr 1
  funext i
  rw [rep_canong_words G h i (hr i), row, List.flatMap_map, List.map_flatMap]
  congr 1

/-- **The output**: what the C writes, `lab`'s bytes then `h`'s, as characters,
is `outOf (labOf n G) (canon n G)`. -/
theorem out_eq (G : Graph n) (h : 0 < n) (hn : n ≤ NautyCanonIO.nMax) {cs : List Int}
    (hcs : IntArr cs (res G h).canonlab) (rows : Fin n → List (BitVec 64))
    (hr : ∀ i, Rep n (rows i) ((res G h).canong[i.val]!)) :
    (labOut cs ++ wordsOut ((List.finRange n).flatMap rows)).map Char.ofNat =
      NautyCanonIO.outOf (labOf n G) (canon n G) := by
  rw [labOut_eq G h hn hcs, wordsOut_eq G h rows hr, NautyCanonIO.outOf, List.map_append, List.map_append,
    List.map_map, List.map_map]
  rfl

end LvccNautyProofs

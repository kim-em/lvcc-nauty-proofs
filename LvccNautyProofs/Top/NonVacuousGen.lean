/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Top.NonVacuousSearch

/-!
# A memory for any search state (non-vacuity, off the first path)

`NonVacuous.mem` holds the root state's bytes. This module builds, for any
search state `T` of the 65-vertex graph and any length `c` of the `tcnode`
chain, a memory `memG S T c` holding `T`'s arrays, sets and scalars, the
chain's `c` nodes and cells, and otherwise `NonVacuous.mem`'s statics and
tables. Its `MemOK` and `AllTables` hold for every `T` and `c ≤ nV`
(`memOK`, `allTables`); its `NautyState` holds given the bounds `Fits`
(`nautyState`).
-/

namespace LvccNautyProofs.Top.NonVacuousGen

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems TrackerTheorems.NautyCanonIO LvccNautyProofs LvccNautyProofs.Spec LvccNautyProofs.Top
  Hex.GraphIso.Nauty
open LvccNautyProofs.Top.NonVacuous LvccNautyProofs.Top.NonVacuousSearch

/-! ## Encodings -/

/-- Word `w` of a vertex set: vertex `64 w + j` at bit `63 - j` (`wmem`'s layout). -/
def setWord {n : Nat} (s : VSet n) (w : Nat) : BitVec 64 :=
  (BitVec.ofBoolListLE ((List.range 64).map fun i => s.mem (64 * w + (63 - i)))).setWidth 64

/-- A vertex set's words. -/
def wordsOf {n : Nat} (s : VSet n) : List (BitVec 64) := (List.range (Graphs.words n)).map (setWord s)

theorem rep_wordsOf {n : Nat} (s : VSet n) : Rep n (wordsOf s) s := by
  refine ⟨by simp [wordsOf], fun v => ?_⟩
  simp only [wmem, wordsOf]
  by_cases hv : v / 64 < Graphs.words n
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
    simp only [Option.map_some, Option.getD_some, setWord, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
    have h1 : 63 - v % 64 < 64 := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h1]
    simp only [Option.map_some, Option.getD_some, decide_eq_true h1, Bool.true_and]
    congr 1; omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hv)]
    simp only [Option.getD_none]
    rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, BitVec.getLsbD_ofNat, Nat.zero_testBit, Bool.and_false]
    symm
    cases h : s.mem v
    · rfl
    · have := VSet.mem_lt h
      simp only [Graphs.words] at hv
      omega

/-- An `int`'s cell value, as `intTab` takes it. -/
def i32 (v : Int) : Nat := (v % 2 ^ 32).toNat

/-- `ptn`'s cell: `NAUTY_INFINITY` from `inf`. -/
def ptnEnc (v : Nat) : Nat := if inf ≤ v then 2000000002 else v

/-- Word `j` of the automorphism store: pair `j / 4`, its `fix` then `mcr`. -/
def autoWord {n : Nat} (autos : Array (VSet n × VSet n)) (j : Nat) : Nat :=
  if h : j / 4 < autos.size then
    if j % 4 < 2 then (setWord autos[j / 4].1 (j % 4)).toNat else (setWord autos[j / 4].2 (j % 4 - 2)).toNat
  else 0

/-- Eight bytes of an unsigned value. -/
def u8s (v : Nat) : List AByte := (bytesOfInt 8 v).map .int

variable (T : Search nV) (c : Nat)

/-- The `statsblk`'s bytes (`stOff`'s layout). -/
def statsBytesG : List AByte :=
  List.replicate 12 (.int 0) ++ ints4 [(T.numorbits : Int), (T.numgenerators : Int), 0] ++
    u8s (T.numnodes % 2 ^ 64) ++ u8s (T.numbadleaves % 2 ^ 64) ++ ints4 [(T.maxlevel : Int), 0] ++
    u8s (T.tctotal % 2 ^ 64) ++ u8s (T.canupdates % 2 ^ 64) ++ List.replicate 24 (.int 0)

variable {L : Linked} (S : NautyLink L)

/-- Eight zero bytes. -/
def z8 : List AByte := List.replicate 8 (.int 0)

/-- **The heap's bytes**: blocks 0 to 15 as `NonVacuous.heapBytes` lays
them out, holding `T`; then chain node `i` (block `16 + 2 i`: `next`, then
`tcellptr` to block `17 + 2 i`) and its cell (16 zero bytes). -/
def heapBytesG : Nat → List AByte
  | 0 => intTab 4 (fun j => T.lab[j]!) nV
  | 1 => intTab 4 (fun j => ptnEnc T.ptn[j]!) nV
  | 2 => intTab 4 (fun j => T.orbits[j]!) nV
  | 3 => intTab 8 gw (nV * Graphs.words nV)
  | 4 => intTab 8 (fun j => (setWord T.canong[j / 2]! (j % 2)).toNat) (nV * Graphs.words nV)
  | 5 => statsBytesG T
  | 6 => intTab 8 (fun j => (setWord T.active j).toNat) (Graphs.words nV)
  | 7 => intTab 8 (fun j => (setWord T.fixedpts j).toNat) (Graphs.words nV)
  | 8 => intTab 2 (fun j => T.firstcode[j]!) (nV + 2)
  | 9 => intTab 2 (fun j => T.canoncode[j]!) (nV + 2)
  | 10 => intTab 4 (fun j => i32 T.firsttc[j]!) (nV + 2)
  | 11 => intTab 4 (fun j => T.firstlab[j]!) nV
  | 12 => intTab 4 (fun j => T.canonlab[j]!) nV
  | 13 => intTab 4 (fun _ => 0) nV
  | 14 => intTab 8 (autoWord T.autos) workWords
  | 15 => intTab 8 (fun _ => 0) (2 * Graphs.words nV)
  | k + 16 =>
    if k % 2 = 0 then (if k / 2 + 1 < c then fr (hp S (k + 18) 0) else z8) ++ fr (hp S (k + 17) 0)
    else List.replicate 16 (.int 0)

/-- Heap block `k`'s address: `NonVacuous.heapAddr` for the first 15, the
chain's past `killAd`. -/
def heapAddrG (k : Nat) : Nat := if k < 15 then heapAddr k else 2 ^ 20 * (k + 2)

/-- The number of heap blocks. -/
abbrev nH : Nat := 16 + 2 * c

/-- The pointer `fmptr` holds: `2 m autos.size` words into the workspace. -/
def fmOff : Nat := 8 * 2 * Graphs.words nV * T.autos.size

/-- **The statics holding something other than zero bytes**, as
`NonVacuous.specials`, with `T`'s scalars, `fmptr` at `T`'s store, and
`tcnode0.next` the chain's first node. -/
def specialsG : List (String × List AByte) :=
  [("n", pad 64 (ints4 [(nV : Int)])), ("m", pad 64 (ints4 [2])),
   ("g", pad 64 (fr (hp S 3 0))), ("canong", pad 64 (fr (hp S 4 0))), ("orbits", pad 64 (fr (hp S 2 0))),
   ("stats", pad 64 (fr (hp S 5 0))), ("active", pad 64 (fr (hp S 6 0))), ("fixedpts", pad 64 (fr (hp S 7 0))),
   ("firstcode", pad 64 (fr (hp S 8 0))), ("canoncode", pad 64 (fr (hp S 9 0))),
   ("firsttc", pad 64 (fr (hp S 10 0))), ("firstlab", pad 64 (fr (hp S 11 0))),
   ("canonlab", pad 64 (fr (hp S 12 0))), ("workperm", pad 64 (fr (hp S 13 0))),
   ("workspace", pad 64 (fr (hp S 14 0))), ("worktop", pad 64 (fr (hp S 14 (8 * workWords)))),
   ("fmptr", pad 64 (fr (hp S 14 (fmOff T)))), ("defltwork", pad 64 (fr (hp S 15 0))),
   ("getcanon", pad 64 (ints4 [1])), ("tc_level", pad 64 (ints4 [100])),
   ("samerows", pad 64 (ints4 [(T.samerows : Int)])), ("comp_canon", pad 64 (ints4 [T.compCanon])),
   ("eqlev_first", pad 64 (ints4 [(T.eqlevFirst : Int)])), ("eqlev_canon", pad 64 (ints4 [T.eqlevCanon])),
   ("gca_first", pad 64 (ints4 [(T.gcaFirst : Int)])), ("gca_canon", pad 64 (ints4 [(T.gcaCanon : Int)])),
   ("canonlevel", pad 64 (ints4 [(T.canonlevel : Int)])), ("noncheaplevel", pad 64 (ints4 [(T.noncheaplevel : Int)])),
   ("allsamelevel", pad 64 (ints4 [(T.allsamelevel : Int)])), ("cosetindex", pad 64 (ints4 [(T.cosetindex : Int)])),
   ("stabvertex", pad 64 (ints4 [(T.stabvertex : Int)])),
   ("tcnode0", pad 64 (if 0 < c then fr (hp S 16 0) else [])),
   ("invarproc", pad 64 (fr (.addr 0))), ("usernodeproc", pad 64 (fr (.addr 0))),
   ("userautomproc", pad 64 (fr (.addr 0))), ("userlevelproc", pad 64 (fr (.addr 0))),
   ("usercanonproc", pad 64 (fr (.addr 0))),
   ("firsttc_sz", pad 64 (ints4 [((nV + 2 : Nat) : Int)])), ("canoncode_sz", pad 64 (ints4 [((nV + 2 : Nat) : Int)])),
   ("firstcode_sz", pad 64 (ints4 [((nV + 2 : Nat) : Int)])), ("workperm_sz", pad 64 (ints4 [(nV : Int)])),
   ("canonlab_sz", pad 64 (ints4 [(nV : Int)])), ("firstlab_sz", pad 64 (ints4 [(nV : Int)])),
   ("defltwork_sz", pad 64 (ints4 [4])), ("fixedpts_sz", pad 64 (ints4 [2])), ("active_sz", pad 64 (ints4 [2])),
   ("alloc_m", pad 64 (ints4 [2])),
   ("dispatch", dispatchBytes S)]

/-- **The blocks**: heap block `k < nH c` past `base S`; below it,
`NonVacuous.blocks`' kinds, with `specialsG`. -/
noncomputable def blocksG (b : BlockId) : Option Block :=
  if base S ≤ b then
    if b - base S < nH c then
      some (heapBlk (heapBytesG T c S (b - base S)).length (heapAddrG (b - base S)) (heapBytesG T c S (b - base S)))
    else none
  else if b = S.blk 0 "nauty_kill_request" then some killBlk
  else if h : ∃ q ∈ tabPairs, S.blk q.1 q.2 = b then some (tabBlk (Classical.choose h).2)
  else if h : ∃ q ∈ specialsG T c S, S.blk 0 q.1 = b then some (stBlk (Classical.choose h).2)
  else if b ∈ staticBlocks S then some (stBlk (pad 64 []))
  else if h : ∃ q ∈ fnPairs, S.blk q.1 q.2 = b then some (fnBlock (Classical.choose h).1 (Classical.choose h).2)
  else none

/-- **The memory.** -/
noncomputable def memG : Mem := { Mem.empty with blocks := blocksG T c S, next := base S + nH c }

/-- **The ghost heap**: `NonVacuous.H`, with the chain and the written extents `d`. -/
def HG (d : Defined) : Heap :=
  { H S with tcells := (List.range c).map (fun i => (base S + 16 + 2 * i, base S + 17 + 2 * i)), dfn := d }

theorem specialsG_names : (specialsG T c S).map Prod.fst =
    ["n", "m", "g", "canong", "orbits", "stats", "active", "fixedpts", "firstcode", "canoncode", "firsttc",
     "firstlab", "canonlab", "workperm", "workspace", "worktop", "fmptr", "defltwork", "getcanon", "tc_level", "samerows",
     "comp_canon", "eqlev_first", "eqlev_canon", "gca_first", "gca_canon", "canonlevel", "noncheaplevel",
     "allsamelevel", "cosetindex", "stabvertex", "tcnode0", "invarproc", "usernodeproc", "userautomproc",
     "userlevelproc", "usercanonproc", "firsttc_sz", "canoncode_sz", "firstcode_sz", "workperm_sz", "canonlab_sz",
     "firstlab_sz", "defltwork_sz", "fixedpts_sz", "active_sz", "alloc_m", "dispatch"] := rfl

theorem specialsG_static {q : String × List AByte} (hq : q ∈ specialsG T c S) : (0, q.1) ∈ staticPairs := by
  have : q.1 ∈ (specialsG T c S).map Prod.fst := List.mem_map_of_mem hq
  rw [specialsG_names] at this
  revert this
  generalize q.1 = x
  intro h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem specialsG_blk_static {q : String × List AByte} (hq : q ∈ specialsG T c S) :
    S.blk 0 q.1 ∈ staticBlocks S := by
  rw [staticBlocks_eq]; exact List.mem_map.2 ⟨_, specialsG_static T c S hq, rfl⟩

/-! ## The blocks, looked up -/

theorem blocksG_tab {q : Nat × String} (hq : q ∈ tabPairs) :
    blocksG T c S (S.blk q.1 q.2) = some (tabBlk q.2) := by
  have hex : ∃ q' ∈ tabPairs, S.blk q'.1 q'.2 = S.blk q.1 q.2 := ⟨q, hq, rfl⟩
  simp only [blocksG, Nat.not_le.2 (tab_lt S hq), ↓reduceIte, tab_ne_kill S hq, hex, ↓reduceDIte]
  obtain ⟨hm, he⟩ := Classical.choose_spec hex
  rw [tab_inj S hm hq he]

theorem blocksG_special {x : String} {bs : List AByte} (hq : (x, bs) ∈ specialsG T c S) :
    blocksG T c S (S.blk 0 x) = some (stBlk bs) := by
  have hlt := static_lt S (specialsG_blk_static T c S hq)
  have hex : ∃ q ∈ specialsG T c S, S.blk 0 q.1 = S.blk 0 x := ⟨_, hq, rfl⟩
  have hk := static_ne_kill S (specialsG_blk_static T c S hq)
  have ht := static_not_tab S (specialsG_blk_static T c S hq)
  simp only [blocksG, Nat.not_le.2 hlt, ↓reduceIte, hk, ht, hex, ↓reduceDIte]
  obtain ⟨hm, he⟩ := Classical.choose_spec hex
  have h1 := blk0_inj S (specialsG_static T c S hm) (specialsG_static T c S hq) he
  have hnd : ((specialsG T c S).map Prod.fst).Nodup := by rw [specialsG_names]; decide
  have := inj_of_nodup (f := Prod.fst) hnd _ hm _ hq h1
  rw [this]

theorem blocksG_other {b : BlockId} (hs : b ∈ staticBlocks S) (hn : ¬ ∃ q ∈ specialsG T c S, S.blk 0 q.1 = b) :
    blocksG T c S b = some (stBlk (pad 64 [])) := by
  simp only [blocksG, Nat.not_le.2 (static_lt S hs), ↓reduceIte, static_ne_kill S hs, static_not_tab S hs, hn,
    ↓reduceDIte, hs]

theorem blocksG_heap {k : Nat} (hk : k < nH c) :
    blocksG T c S (base S + k) = some (heapBlk (heapBytesG T c S k).length (heapAddrG k) (heapBytesG T c S k)) := by
  simp only [blocksG, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, hk]

theorem blocksG_kill : blocksG T c S (S.blk 0 "nauty_kill_request") = some killBlk := by
  simp only [blocksG, Nat.not_le.2 (kill_lt S), ↓reduceIte]

theorem blocksG_zero {x : String} (hx : (0, x) ∈ staticPairs) (hn : x ∉ (specialsG T c S).map Prod.fst) :
    blocksG T c S (S.blk 0 x) = some (stBlk (pad 64 [])) := by
  have hs : S.blk 0 x ∈ staticBlocks S := by rw [staticBlocks_eq]; exact List.mem_map.2 ⟨_, hx, rfl⟩
  refine blocksG_other T c S hs ?_
  rintro ⟨q, hq, he⟩
  exact hn (blk0_inj S (specialsG_static T c S hq) hx he ▸ List.mem_map_of_mem hq)

theorem memG_blocks : (memG T c S).blocks = blocksG T c S := rfl

/-- **A function's block.** -/
theorem blocksG_fn {q : Nat × String} (hq : q ∈ fnPairs) : blocksG T c S (S.blk q.1 q.2) = some (fnBlock q.1 q.2) := by
  have hnk := fn_not_kept S hq
  have hs : S.blk q.1 q.2 ∉ staticBlocks S := fun h => hnk (List.mem_append_left _ (List.mem_append_left _ h))
  have hc : S.blk q.1 q.2 ∉ constBlocks S := fun h => hnk (List.mem_append_left _ (List.mem_append_right _ h))
  have hk : S.blk q.1 q.2 ≠ S.blk 0 "nauty_kill_request" := fun h => hc (h ▸ kill_mem S)
  have ht : ¬ ∃ q' ∈ tabPairs, S.blk q'.1 q'.2 = S.blk q.1 q.2 := fun ⟨_, hq', he⟩ => hc (he ▸ tab_const S hq')
  have hsp : ¬ ∃ q' ∈ specialsG T c S, S.blk 0 q'.1 = S.blk q.1 q.2 :=
    fun ⟨_, hq', he⟩ => hs (he ▸ specialsG_blk_static T c S hq')
  have hex : ∃ q' ∈ fnPairs, S.blk q'.1 q'.2 = S.blk q.1 q.2 := ⟨q, hq, rfl⟩
  simp only [blocksG, Nat.not_le.2 (fn_lt S hq), ↓reduceIte, hk, ht, hsp, hs, hex, ↓reduceDIte]
  obtain ⟨hm, he⟩ := Classical.choose_spec hex
  rw [fn_inj S hm hq he]

/-! ## `MemOK` -/

theorem z8_mem {x : AByte} (h : x ∈ z8) : x = .int 0 := (List.mem_replicate.1 h).2

theorem statsBytesG_int {x : AByte} (h : x ∈ statsBytesG T) : ∃ v, x = .int v := by
  simp only [statsBytesG, u8s, ints4, List.mem_append, List.mem_replicate, List.mem_flatMap, List.mem_map,
    List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with (((((((⟨-, rfl⟩ | ⟨_, -, v, -, rfl⟩) | ⟨v, -, rfl⟩) | ⟨v, -, rfl⟩) | ⟨_, -, v, -, rfl⟩) |
    ⟨v, -, rfl⟩) | ⟨v, -, rfl⟩) | ⟨-, rfl⟩) <;> exact ⟨_, rfl⟩

/-- Every byte of the heap is an integer byte or a fragment of a pointer to
the start of a heap block. -/
theorem heapBytesG_byte {k : Nat} (hk : k < nH c) {x : AByte} (h : x ∈ heapBytesG T c S k) :
    (∃ v, x = .int v) ∨ ∃ k' i, k' < nH c ∧ x = .frag (hp S k' 0) i := by
  match k, hk, h with
  | 0, _, h | 1, _, h | 2, _, h | 3, _, h | 4, _, h | 6, _, h | 7, _, h | 8, _, h | 9, _, h | 10, _, h
  | 11, _, h | 12, _, h | 13, _, h | 14, _, h | 15, _, h => exact .inl (intTab_int h)
  | 5, _, h => exact .inl (statsBytesG_int T h)
  | k + 16, hk, h =>
    simp only [heapBytesG] at h
    split at h
    · rename_i he
      unfold nH at hk
      rcases List.mem_append.1 h with h | h
      · split at h
        · rename_i _hlt
          simp only [fr, List.mem_map, List.mem_range] at h
          obtain ⟨i, -, rfl⟩ := h
          exact .inr ⟨_, i, by unfold nH; omega, rfl⟩
        · exact .inl ⟨0, z8_mem h⟩
      · simp only [fr, List.mem_map, List.mem_range] at h
        obtain ⟨i, -, rfl⟩ := h
        exact .inr ⟨_, i, by unfold nH; omega, rfl⟩
    · exact .inl ⟨0, (List.mem_replicate.1 h).2⟩

theorem len_ints4 (cs : List Int) : (ints4 cs).length = 4 * cs.length := by
  rw [ints4, length_flatMap_uniform _ 4 _ (fun _ _ => by simp [bytesOfInt])]

theorem heapBytesG_len (k : Nat) : (heapBytesG T c S k).length ≤ 16000 := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
    simp only [heapBytesG, length_intTab, words_nV, workWords, nV]; omega
  | 5 => simp [heapBytesG, statsBytesG, u8s, len_ints4, bytesOfInt]
  | k + 16 =>
    simp only [heapBytesG]
    split
    · split <;> simp [fr, z8]
    · simp

/-- Every special static's bytes fit a `sz ≤ 4096` block. -/
theorem specialsG_len : ∀ q ∈ specialsG T c S, q.2.length ≤ 4096 := by
  intro q hq
  simp only [specialsG, List.mem_cons, List.mem_nil_iff, or_false] at hq
  repeat' rcases hq with rfl | hq
  all_goals first
    | exact pad64_len (by rw [ints4_len]; decide)
    | exact pad64_len (by rw [fr_len]; decide)
    | exact pad64_len (by split <;> simp [fr_len])
    | (rw [dispatchBytes, List.length_append, dispatchPtrs_bytes]; decide)

theorem lowBlocks_mem {b : Nat} {blk : Block}
    (h : (if h : ∃ q ∈ tabPairs, S.blk q.1 q.2 = b then some (tabBlk (Classical.choose h).2)
      else if h : ∃ q ∈ specialsG T c S, S.blk 0 q.1 = b then some (stBlk (Classical.choose h).2)
      else if b ∈ staticBlocks S then some (stBlk (pad 64 []))
      else if h : ∃ q ∈ fnPairs, S.blk q.1 q.2 = b then some (fnBlock (Classical.choose h).1 (Classical.choose h).2)
      else none) = some blk) :
    (b ∈ lowBlocks S ∧ ∃ sz bs, sz ≤ 4096 ∧ blk = mkBlk sz 8 none false .unit bs) ∨
      (b ∈ fnBlocks S ∧ ∃ q : Nat × String, blk = fnBlock q.1 q.2) := by
  by_cases ht : ∃ q ∈ tabPairs, S.blk q.1 q.2 = b
  · simp only [ht, ↓reduceDIte, Option.some.injEq] at h
    obtain ⟨q, hq, he⟩ := ht
    refine .inl ⟨List.mem_append_right _ (List.mem_map.2 ⟨q, hq, he⟩), _, _, ?_, h.symm⟩
    simp only [tabBytes]
    split
    · rw [bitBytes, length_intTab]; decide
    · split
      · rw [leftBytes, length_intTab]; decide
      · split
        · decide
        · rw [countBytes, length_intTab]; decide
  · simp only [ht, ↓reduceDIte] at h
    by_cases hs : ∃ q ∈ specialsG T c S, S.blk 0 q.1 = b
    · simp only [hs, ↓reduceDIte, Option.some.injEq] at h
      have hlen := specialsG_len T c S _ (Classical.choose_spec hs).1
      obtain ⟨q, hq, he⟩ := hs
      exact .inl ⟨List.mem_append_left _ (he ▸ specialsG_blk_static T c S hq), _, _, hlen, h.symm⟩
    · simp only [hs, ↓reduceDIte] at h
      by_cases hst : b ∈ staticBlocks S
      · simp only [hst, ↓reduceIte, Option.some.injEq] at h
        exact .inl ⟨List.mem_append_left _ hst, 64, _, by decide, h.symm⟩
      · simp only [hst, ↓reduceIte] at h
        by_cases hf : ∃ q ∈ fnPairs, S.blk q.1 q.2 = b
        · simp only [hf, ↓reduceDIte, Option.some.injEq] at h
          exact .inr ⟨by obtain ⟨q, hq, rfl⟩ := hf; exact List.mem_map_of_mem hq, _, h.symm⟩
        · simp [hf] at h

/-- **Every block**: a heap block, `nauty_kill_request`'s, or a low block. -/
theorem blocksG_cases {b : Nat} {blk : Block} (h : (memG T c S).blocks b = some blk) :
    (base S ≤ b ∧ b - base S < nH c ∧ ∃ bs, bs = heapBytesG T c S (b - base S) ∧
        blk = heapBlk bs.length (heapAddrG (b - base S)) bs) ∨
      (b = S.blk 0 "nauty_kill_request" ∧ blk = killBlk) ∨
      (b < base S ∧ b ≠ S.blk 0 "nauty_kill_request" ∧ b ∈ lowBlocks S ∧
        ∃ sz bs, sz ≤ 4096 ∧ blk = mkBlk sz 8 none false .unit bs) ∨
      (b ∈ fnBlocks S ∧ ∃ q : Nat × String, blk = fnBlock q.1 q.2) := by
  rw [memG_blocks] at h
  unfold blocksG at h
  by_cases hb : base S ≤ b
  · simp only [hb, ↓reduceIte] at h
    by_cases hk : b - base S < nH c
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      exact .inl ⟨hb, hk, _, rfl, h.symm⟩
    · simp [hk] at h
  · simp only [hb, ↓reduceIte] at h
    have hlt : b < base S := Nat.lt_of_not_le hb
    by_cases hk : b = S.blk 0 "nauty_kill_request"
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      exact .inr (.inl ⟨hk, h.symm⟩)
    · simp only [hk, ↓reduceIte] at h
      rcases lowBlocks_mem T c S h with h' | h'
      · exact .inr (.inr (.inl ⟨hlt, hk, h'⟩))
      · exact .inr (.inr (.inr h'))

/-- The placement. -/
noncomputable def plG (b : Nat) : Nat :=
  if base S ≤ b then heapAddrG (b - base S)
  else if b = S.blk 0 "nauty_kill_request" then killAd
  else if b ∈ fnBlocks S then fnAddr ((fnBlocks S).idxOf b)
  else 4096 * ((lowBlocks S).idxOf b + 1)

theorem extentG {b : Nat} {blk : Block} (h : (memG T c S).blocks b = some blk) :
    (base S ≤ b ∧ b - base S < nH c ∧ plG S b = heapAddrG (b - base S) ∧ blk.size ≤ 16000) ∨
      (b = S.blk 0 "nauty_kill_request" ∧ plG S b = killAd ∧ blk.size = 64) ∨
      (b ∈ lowBlocks S ∧ plG S b = 4096 * ((lowBlocks S).idxOf b + 1) ∧ blk.size ≤ 4096) ∨
      (b ∈ fnBlocks S ∧ plG S b = fnAddr ((fnBlocks S).idxOf b) ∧ blk.size = 1) := by
  rcases blocksG_cases T c S h with ⟨hb, hk, bs, hbs, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hb, hk, hl, sz, bs, hsz, rfl⟩ |
    ⟨hf, q, rfl⟩
  · exact .inl ⟨hb, hk, by simp [plG, hb], show bs.length ≤ 16000 from hbs ▸ heapBytesG_len T c S _⟩
  · exact .inr (.inl ⟨rfl, by simp [plG, Nat.not_le.2 (kill_lt S)], rfl⟩)
  · exact .inr (.inr (.inl ⟨hl, by simp [plG, Nat.not_le.2 hb, hk, low_not_fn S hl], hsz⟩))
  · exact .inr (.inr (.inr ⟨hf, by simp [plG, Nat.not_le.2 (fn_lt' S hf), fn_ne_kill S hf, hf], rfl⟩))

variable {c} in
theorem consistentG (hc : c ≤ 1000) : Consistent (memG T c S) (plG S) := by
  have hfa : ∀ i, fnAddr i = 2 ^ 19 + 8 * (i + 1) := fun _ => rfl
  have hha : ∀ k, heapAddrG k = if k < 15 then 2 ^ 20 * (k + 1) else 2 ^ 20 * (k + 2) := fun k => by
    unfold heapAddrG heapAddr
    split
    · rw [Nat.div_eq_of_lt ‹_›, Nat.mul_zero, Nat.add_zero]
    · rfl
  have hka : killAd = 2 ^ 20 * 16 := rfl
  have hab : addrBound = 2 ^ 47 := rfl
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by cases hc⟩
  · rcases blocksG_cases T c S hb with ⟨hb₁, hk, bs, hbs, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hb₁, hk, hl, sz, bs, hsz, rfl⟩ |
      ⟨hf, q, rfl⟩
    · have hpl : plG S b = heapAddrG (b - base S) := by simp [plG, hb₁]
      have hl : bs.length ≤ 16000 := hbs ▸ heapBytesG_len T c S (b - base S)
      unfold nH at hk
      refine Block.placed_of_le (Nat.mod_one _) ?_ ?_ ?_
      · rw [hpl, hha]; split <;> omega
      · simp only [heapBlk, mkBlk]; rw [hpl, hha, hab]; split <;> omega
      · intro a ha; simp only [heapBlk, mkBlk, Option.some.injEq] at ha; rw [hpl, ha]
    · have hpl : plG S (S.blk 0 "nauty_kill_request") = killAd := by simp [plG, Nat.not_le.2 (kill_lt S)]
      refine Block.placed_of_le ?_ ?_ ?_ ?_
      · rw [hpl, hka]; rfl
      · rw [hpl, hka]; omega
      · simp only [killBlk, mkBlk]; rw [hpl, hka, hab]; omega
      · intro a ha; simp only [killBlk, mkBlk, Option.some.injEq] at ha; rw [hpl, ha]
    · have hi := idx_lt S hl
      rw [show plG S b = 4096 * ((lowBlocks S).idxOf b + 1) by simp [plG, Nat.not_le.2 hb₁, hk, low_not_fn S hl]]
      refine Block.placed_of_le ?_ (by omega) ?_ (fun a ha => by simp [mkBlk] at ha)
      · show 4096 * ((lowBlocks S).idxOf b + 1) % 8 = 0; omega
      · show 4096 * ((lowBlocks S).idxOf b + 1) + sz ≤ addrBound; rw [hab]; omega
    · have hi := fn_idx_lt S hf
      rw [show plG S b = fnAddr ((fnBlocks S).idxOf b) by
        simp [plG, Nat.not_le.2 (fn_lt' S hf), fn_ne_kill S hf, hf], hfa]
      refine Block.placed_of_le ?_ (by omega) ?_ (fun a ha => by simp [fnBlock] at ha)
      · show (2 ^ 19 + 8 * ((fnBlocks S).idxOf b + 1)) % 8 = 0; omega
      · show 2 ^ 19 + 8 * ((fnBlocks S).idxOf b + 1) + 1 ≤ addrBound; rw [hab]; omega
  · have hne' : @Ne Nat b b' := hne
    rcases extentG T c S hb with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rcases extentG T c S hb' with ⟨h1', h2', h3', h4'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
    all_goals (try simp only [hha, hka, hfa] at h2 h3 h2' h3')
    all_goals (try have := idx_lt S h1)
    all_goals (try have := idx_lt S h1')
    all_goals (try have := fn_idx_lt S h1)
    all_goals (try have := fn_idx_lt S h1')
    all_goals (try rw [h3]) <;> (try rw [h2]) <;> (try rw [h3']) <;> (try rw [h2'])
    all_goals first
      | omega
      | (split <;> omega)
      | (split <;> split <;> omega)
      | exact absurd (h1.trans h1'.symm) hne
      | (have : (lowBlocks S).idxOf b ≠ (lowBlocks S).idxOf b' := fun e => hne (idx_inj S h1 h1' e)
         omega)
      | (have : (fnBlocks S).idxOf b ≠ (fnBlocks S).idxOf b' := fun e => hne (idx_inj' h1 h1' e)
         omega)

theorem blkG_died {b : Nat} {blk : Block} (h : (memG T c S).blocks b = some blk) : blk.died = none := by
  rcases blocksG_cases T c S h with ⟨-, -, _, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, -, _, _, -, rfl⟩ | ⟨-, _, rfl⟩ <;> rfl

theorem blkG_exposed {b : Nat} {blk : Block} (h : (memG T c S).blocks b = some blk) : blk.exposed = blk.shared := by
  rcases blocksG_cases T c S h with ⟨-, -, _, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, -, _, _, -, rfl⟩ | ⟨-, _, rfl⟩ <;> rfl

/-- A shared block's bytes: integers, or fragments of pointers to heap blocks. -/
theorem sharedG_byte {b : Nat} {blk : Block} (h : (memG T c S).blocks b = some blk) (hs : blk.shared = true)
    (i : Nat) : (∃ v, blk.contents i = .int v) ∨ blk.contents i = .undef ∨
      ∃ k' j, k' < nH c ∧ blk.contents i = .frag (hp S k' 0) j := by
  have hgd : ∀ bs : List AByte, (∀ x ∈ bs, (∃ v, x = .int v) ∨ ∃ k' j, k' < nH c ∧ x = .frag (hp S k' 0) j) →
      (∃ v, bs.getD i .undef = .int v) ∨ bs.getD i .undef = .undef ∨
        ∃ k' j, k' < nH c ∧ bs.getD i .undef = .frag (hp S k' 0) j := by
    intro bs hb
    rw [List.getD_eq_getElem?_getD]
    by_cases hi : i < bs.length
    · rw [List.getElem?_eq_getElem hi, Option.getD_some]
      rcases hb _ (List.getElem_mem hi) with h | h
      · exact .inl h
      · exact .inr (.inr h)
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]; exact .inr (.inl rfl)
  rcases blocksG_cases T c S h with ⟨-, hk, bs, hbs, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, -, _, _, -, rfl⟩ | ⟨-, _, rfl⟩
  · exact hgd _ (fun x hx => heapBytesG_byte T c S hk (hbs ▸ hx))
  · exact hgd _ (fun x hx => by
      simp only [pad, List.length_nil, List.nil_append, List.mem_replicate] at hx
      exact .inl ⟨0, hx.2⟩)
  · cases hs
  · cases hs

theorem heapG_shared {k : Nat} (hk : k < nH c) :
    ∃ blk, (memG T c S).blocks (base S + k) = some blk ∧ blk.shared = true ∧ blk.addr.isSome = true :=
  ⟨_, blocksG_heap T c S hk, rfl, rfl⟩

theorem ptrBlock_hp {k b₀ : Nat} (h : PtrBlock (hp S k 0) b₀) : b₀ = base S + k := by
  rcases h with ⟨o, s, he⟩ | ⟨b₁, b₂, i, s, he, -⟩
  · simp only [hp, Ptr.blk.injEq] at he; exact he.1.symm
  · cases he

theorem specialsG_noAmb : ∀ q ∈ specialsG T c S, ∀ x ∈ q.2, NoAmbByte x := by
  intro q hq
  simp only [specialsG, List.mem_cons, List.mem_nil_iff, or_false] at hq
  repeat' rcases hq with rfl | hq
  all_goals first
    | exact noAmb_pad _ (ints4_noAmb _)
    | exact noAmb_pad _ (noAmb_fr (blk_ne_amb _ _ _))
    | exact noAmb_pad _ (noAmb_fr (addr_ne_amb _))
    | exact dispatchBytes_noAmb S
    | (apply noAmb_pad; split
       · exact noAmb_fr (blk_ne_amb _ _ _)
       · exact nil_noAmb)

theorem heapBytesG_noAmb {k : Nat} (hk : k < nH c) : ∀ x ∈ heapBytesG T c S k, NoAmbByte x := fun x hx => by
  rcases heapBytesG_byte T c S hk hx with ⟨v, rfl⟩ | ⟨k', i, -, rfl⟩
  · exact noAmb_int v
  · exact noAmb_frag (blk_ne_amb _ _ _) i

/-- **No byte of `memG` is an ambiguous fragment.** -/
theorem blocksG_noAmb {b : BlockId} {blk : Block} (h : (memG T c S).blocks b = some blk) (i : Nat) :
    NoAmbByte (blk.contents i) := by
  rw [memG_blocks] at h
  unfold blocksG at h
  split at h
  · split at h
    · rename_i hk; rw [← Option.some.inj h]; exact heapBlk_noAmb (heapBytesG_noAmb T c S hk) i
    · cases h
  · split at h
    · rw [← Option.some.inj h]; exact killBlk_noAmb i
    · split at h
      · rw [← Option.some.inj h]; exact tabBlk_noAmb _ i
      · split at h
        · rename_i hs; rw [← Option.some.inj h]
          exact stBlk_noAmb (specialsG_noAmb T c S _ (Classical.choose_spec hs).1) i
        · split at h
          · rw [← Option.some.inj h]; exact stBlk_noAmb (noAmb_pad _ nil_noAmb) i
          · split at h
            · rw [← Option.some.inj h]; exact fun _ _ _ _ _ e => by cases e
            · cases h

theorem memG_amb : AmbFresh (memG T c S) ∧ AmbAdj (memG T c S) :=
  amb_of rfl (fun _ => rfl) rfl fun _ _ h => blocksG_noAmb T c S h

/-- **No pointer cell of `memG` holds an ambiguous pointer** (v17 item 14). -/
theorem ptrCellG_not_amb {b : BlockId} {off al : Nat} {q : Ptr} (h : ptrCellAt (memG T c S) b off al = some q) :
    ∀ b₁ b₂ i s, q ≠ .amb b₁ b₂ i s := by
  intro b₁ b₂ i s hq
  subst hq
  unfold ptrCellAt at h
  split at h
  · rename_i blk hb
    split at h
    · exact blocksG_noAmb T c S hb off _ _ _ _ _ (wholePtr_head h)
    · cases h
  · cases h

variable {c} in
/-- **`MemOK` holds.** -/
theorem memOK (hc : c ≤ 1000) : MemOK (memG T c S) where
  minv := ⟨fun b hb => by
      show blocksG T c S b = none
      have hb' : base S + nH c ≤ b := hb
      have h1 : base S ≤ b := by omega
      have h2 : ¬ b - base S < nH c := Nat.not_lt.2 (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hb'))
      simp only [blocksG, h1, h2, ↓reduceIte],
    fun b blk hb _ => blkG_died T c S hb, ⟨plG S, consistentG T S hc⟩⟩
  clocked := fun b blk d hb hd => by rw [blkG_died T c S hb] at hd; cases hd
  cons := fun c hc => by cases hc
  exposed := fun b blk hb he => by rw [← blkG_exposed T c S hb]; exact he
  words := fun b blk i p hb hs _ hw b₀ hp₀ => by
    unfold Mem.wholePtr at hw
    split at hw
    · rename_i q _ he
      have hq : q = p := by
        split at hw
        · exact Option.some.inj hw
        · cases hw
      subst hq
      have h0 := congrArg (fun l => l[0]?) he
      simp only [Mem.getBytes, List.getElem?_map, List.getElem?_range (show 0 < 8 by decide), Option.map_some,
        Nat.add_zero, List.getElem?_cons_zero] at h0
      rcases sharedG_byte T c S hb hs i with ⟨v, hv⟩ | hv | ⟨k', j, hk', hv⟩
      · rw [hv] at h0; cases h0
      · rw [hv] at h0; cases h0
      · rw [hv] at h0
        simp only [Option.some.injEq, AByte.frag.injEq] at h0
        obtain ⟨rfl, -⟩ := h0
        rw [ptrBlock_hp S hp₀]
        obtain ⟨blk₀, h₀, hs₀, -⟩ := heapG_shared T c S hk'
        exact ⟨blk₀, h₀, hs₀⟩
    · cases hw
  frags := fun b blk i p k hb _ hs _ hcb b₀ hp₀ => by
    rcases sharedG_byte T c S hb hs i with ⟨v, hv⟩ | hv | ⟨k', j, hk', hv⟩
    · rw [hv] at hcb; cases hcb
    · rw [hv] at hcb; cases hcb
    · rw [hv] at hcb
      simp only [AByte.frag.injEq] at hcb
      obtain ⟨rfl, -⟩ := hcb
      rw [ptrBlock_hp S hp₀]
      exact heapG_shared T c S hk'
  ambFresh := (memG_amb T c S).1
  ambAdj := (memG_amb T c S).2

/-! ## The tables -/

theorem xtabG {q : Nat × String} (hq : q ∈ tabPairs) : XBlk (memG T c S) (S.blk q.1 q.2) 8 (tabBytes q.2) :=
  ⟨⟨_, blocksG_tab T c S hq, rfl, rfl, rfl, .inl (Nat.dvd_refl 8), .inl (Nat.dvd_refl 8), rfl, fun _ => rfl⟩⟩


/-- **`AllTables` holds.** -/
theorem allTablesG : AllTables S (memG T c S) := by
  refine ⟨fun u hu => ⟨?_, ?_, ?_⟩, fun b hb => ?_, fun b hb => ?_,
    fnBlocks_of S fun q hq => blocksG_fn T c S hq⟩
  · have hx : XBlk (memG T c S) (S.blk u "bit") 8 bitBytes := xtabG T c S (tab_mem u hu).1
    refine ⟨by obtain ⟨blk, hg, ha, ho, hs, -⟩ := hx.ex; exact ⟨blk, hg, ha, ho, by rw [hs, len_bit]; decide⟩,
      fun i hi => ?_⟩
    rw [hx.cell (by decide) (Nat.dvd_refl _) ⟨i, rfl⟩ (by rw [len_bit]; omega) (slice_intTab hi) false]
    have : 2 ^ (63 - i) < 2 ^ (8 * 8) := Nat.pow_lt_pow_right (by decide) (by omega)
    exact congrArg some (by exact_mod_cast wrapInt_unsigned this)
  · have hx : XBlk (memG T c S) (S.blk u "leftbit") 8 leftBytes := xtabG T c S (tab_mem u hu).2.1
    refine ⟨?_, fun j hj => ?_⟩
    · obtain ⟨blk, hg, ha, ho, hs, hal, -⟩ := hx.ex
      exact ⟨blk, hg, ⟨ha, ho, Nat.zero_le _, NonVacuous.blkAligned_dvd hal (by decide)⟩,
        by rw [hs, len_left]; exact Nat.le_refl _⟩
    · rw [hx.cell (by decide) (by decide) ⟨j, rfl⟩ (by rw [len_left]; omega) (slice_intTab hj) true]
      exact congrArg some (wrap4 (lbN_le j hj))
  · have hx : XBlk (memG T c S) (S.blk u "bytecount") 8 countBytes := xtabG T c S (tab_mem u hu).2.2
    refine ⟨by obtain ⟨blk, hg, ha, ho, hs, -⟩ := hx.ex; exact ⟨blk, hg, ha, ho, by rw [hs, len_count]; decide⟩,
      fun j hj => ?_⟩
    rw [hx.cell (by decide) (by decide) ⟨j, rfl⟩ (by rw [len_count]; omega) (slice_intTab hj) true]
    exact congrArg some (wrap4 (popc8_le j))
  · exact Nat.lt_of_lt_of_le (const_lt S hb) (Nat.le_add_right _ _)
  · have hc : (∃ q ∈ tabPairs, b = S.blk q.1 q.2) ∨ b = S.blk 0 "nauty_kill_request" := by
      unfold constBlocks at hb
      rcases List.mem_append.1 hb with h | h
      · obtain ⟨u, hu, h⟩ := List.mem_flatMap.1 h
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
        exact .inl ⟨(u, x), List.mem_append_left _ (List.mem_flatMap.2 ⟨u, hu, List.mem_map.2 ⟨x, hx, rfl⟩⟩), rfl⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr rfl
        · rw [List.mem_singleton] at h; subst h
          exact .inl ⟨(uNauty, "stdout"), List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
    rcases hc with ⟨q, hq, rfl⟩ | rfl
    · exact ⟨_, blocksG_tab T c S hq, rfl, tabBytes_pos q.2⟩
    · exact ⟨_, blocksG_kill T c S, rfl, by decide⟩

/-! ## The heap apart, the scratch arrays unallocated -/

/-- The chain's blocks, as offsets past `base S`. -/
def chainIdx : List Nat := (List.range c).flatMap fun i => [16 + 2 * i, 17 + 2 * i]

theorem heapG_eq (d : Defined) : (HG c S d).g :: heapBlocks (HG c S d) = (heapIdx ++ chainIdx c).map (base S + ·) := by
  simp only [HG, H, heapBlocks, heapIdx, chainIdx, List.map_flatMap, List.flatMap_map, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, Nat.add_zero, Nat.add_assoc]

theorem chainIdx_mem {k : Nat} (h : k ∈ chainIdx c) : 16 ≤ k ∧ k < nH c := by
  simp only [chainIdx, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at h
  obtain ⟨i, hi, rfl | rfl⟩ := h <;> (unfold nH; omega)

theorem chainIdx_nodup : (chainIdx c).Nodup := by
  induction c with
  | zero => exact List.nodup_nil
  | succ c ih =>
    have e : chainIdx (c + 1) = chainIdx c ++ [16 + 2 * c, 17 + 2 * c] := by
      simp [chainIdx, List.range_succ, List.flatMap_append]
    rw [e, List.nodup_append]
    refine ⟨ih, by simp, fun a ha b hb => ?_⟩
    have := (chainIdx_mem c ha).2
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    unfold nH at this
    rcases hb with rfl | rfl <;> omega

theorem heapG_mem {d : Defined} {b : Nat} (hb : b ∈ (HG c S d).g :: heapBlocks (HG c S d)) :
    base S ≤ b ∧ b < base S + nH c := by
  rw [heapG_eq] at hb
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
  rcases List.mem_append.1 hk with hk | hk
  · have : k < 16 := (by decide : ∀ k ∈ heapIdx, k < 16) k hk
    unfold nH; omega
  · have := chainIdx_mem c hk
    omega

/-- **`HeapApart` holds.** -/
theorem heapApartG (d : Defined) : HeapApart S (HG c S d) := by
  refine ⟨?_, fun b hb => ⟨fun hs => ?_, fun hc => ?_⟩, staticBlocks_nodup S, staticBlocks_not_const S⟩
  · rw [heapG_eq]
    refine List.pairwise_map.2 ((List.nodup_append.2 ⟨by decide, chainIdx_nodup c, ?_⟩).imp
      fun h e => h (Nat.add_left_cancel e))
    intro a ha b hb
    have h1 : a < 16 := (by decide : ∀ k ∈ heapIdx, k < 16) a ha
    have := (chainIdx_mem c hb).1
    omega
  · exact absurd (static_lt S hs) (Nat.not_lt.2 (heapG_mem c S hb).1)
  · exact absurd (const_lt S hc) (Nat.not_lt.2 (heapG_mem c S hb).1)

/-- **`DynApart` holds**, the scratch arrays unallocated. -/
theorem dynApartG (d : Defined) : DynApart S nV Dyns.none (HG c S d) := fun b hb hd =>
  absurd (static_lt S (dyn_static S b hd)) (Nat.not_lt.2 (heapG_mem c S hb).1)

theorem not_specialG_dyn {b : Nat} (hb : b ∈ dynBlocks S nV Dyns.none) :
    ¬ ∃ q ∈ specialsG T c S, S.blk 0 q.1 = b := by
  rintro ⟨q, hq, he⟩
  have hs := specialsG_static T c S hq
  simp only [dynBlocks, dynTable, Dyns.none, Option.map_none, Option.toList_none, List.append_nil,
    List.flatMap_cons, List.flatMap_nil, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    or_assoc] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact absurd (blk_inj_static S hs (by decide) he).1 (by decide)

theorem xblkG_stBlk {b : BlockId} {bs : List AByte} (hb : blocksG T c S b = some (stBlk bs)) :
    XBlk (memG T c S) b 8 bs :=
  ⟨⟨_, hb, rfl, rfl, rfl, .inl (Nat.dvd_refl 8), .inl (Nat.dvd_refl 8), rfl, fun _ => rfl⟩⟩

theorem xblkG_static {b : BlockId} {bs : List AByte} (hb : blocksG T c S b = some (stBlk bs)) (_hc : bs.length = 64) :
    XBlk (memG T c S) b 8 bs :=
  xblkG_stBlk T c S hb

theorem zeroCellG {b : BlockId} (hb : blocksG T c S b = some (stBlk (pad 64 []))) (w : Nat) (hw : 0 < w) (h8 : w ∣ 8)
    (s : Bool) : CellsAt (memG T c S) b 0 w s [0] := by
  have hx := xblkG_static T c S hb (by decide)
  have hw8 : w ≤ 8 := Nat.le_of_dvd (by decide) h8
  refine ⟨hx.live (by simp [pad]; omega) h8, fun i hi => ?_⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton]
  have := hx.cell (v := 0) hw h8 (Nat.dvd_zero w) (by simp [pad]; omega)
    (by rw [show pad 64 [] = List.replicate 64 (.int 0) from rfl]; exact slice_zeros (by omega)) s
  rw [this]; simp [wrapInt]

/-- **The scratch arrays' state**: none allocated, each size 0. -/
theorem dynsAtG : DynsAt S (memG T c S) nV Dyns.none := by
  refine ⟨fun e he => ?_, dynBlocks_none_nodup S nV⟩
  have hb : S.blk e.1 e.2.2.1 ∈ dynBlocks S nV Dyns.none := by
    simp only [dynBlocks, List.mem_flatMap]
    exact ⟨e, he, by simp⟩
  have hp : S.blk e.1 e.2.1 ∈ dynBlocks S nV Dyns.none := by
    simp only [dynBlocks, List.mem_flatMap]
    exact ⟨e, he, by simp⟩
  have hn : e.2.2.2.2.2 = none := by
    simp only [dynTable, Dyns.none, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> rfl
  refine ⟨?_, fun b hb' blk hg => ?_, fun b cap h => by rw [hn] at h; cases h⟩
  · unfold DynAt; rw [hn]
    exact ⟨zeroCellG T c S (blocksG_other T c S (dyn_static S _ hb) (not_specialG_dyn T c S hb)) 8 (by decide)
      (Nat.dvd_refl 8) false,
      .inr (zeroCellG T c S (blocksG_other T c S (dyn_static S _ hp) (not_specialG_dyn T c S hp)) 8 (by decide)
      (Nat.dvd_refl 8) false)⟩
  · have hd : b ∈ dynBlocks S nV Dyns.none := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl
      · exact hp
      · exact hb
    rw [memG_blocks, blocksG_other T c S (dyn_static S _ hd) (not_specialG_dyn T c S hd)] at hg
    cases hg; rfl

theorem writableG_of {b : BlockId} (hf : b ∈ staticBlocks S ∨ base S ≤ b) {blk : Block}
    (hg : blocksG T c S b = some blk) :
    blk.kind = .object true ∧ blockConstFree blk = true ∧ blockVolFree blk = true := by
  have hn := not_fn S hf
  unfold blocksG at hg
  repeat' split at hg
  all_goals first
    | (rw [← Option.some.inj hg]; exact ⟨rfl, rfl, rfl⟩)
    | exact absurd hg (by simp)
    | exact absurd ‹∃ q ∈ fnPairs, S.blk q.1 q.2 = b› hn

theorem writes_dynG : Writes S (memG T c S) (dynBlocks S nV Dyns.none) := fun b hb =>
  ⟨fun _ hg => writableG_of T c S (.inl (dyn_static S b hb)) hg, staticBlocks_not_const S b (dyn_static S b hb)⟩

theorem zstatG {x : String} (hx : (0, x) ∈ staticPairs := by decide)
    (hn : x ∉ (specialsG T c S).map Prod.fst := by rw [specialsG_names]; decide) :
    IntAt (memG T c S) (S.blk 0 x) 0 0 := zeroCellG T c S (blocksG_zero T c S hx hn) 4 (by decide) (by decide) true

theorem needshortpruneG : IntAt (memG T c S) (S.blk uNauty "needshortprune") 0 0 := zstatG T c S

theorem heapG_lt (d : Defined) : ∀ b ∈ (HG c S d).g :: heapBlocks (HG c S d), b < (memG T c S).next :=
  fun _ hb => (heapG_mem c S hb).2

theorem static_lt_nextG : ∀ b ∈ staticBlocks S, b < (memG T c S).next := fun _ hb =>
  Nat.lt_of_lt_of_le (static_lt S hb) (Nat.le_add_right _ _)

/-! ## Reading the heap -/

theorem dvd_heapAddrG (k : Nat) : 16 ∣ heapAddrG k := by
  unfold heapAddrG; split
  · exact dvd_heapAddr _
  · exact Nat.dvd_mul_right_of_dvd (by decide) _

theorem xblkG_heap {k : Nat} (hk : k < nH c) : XBlk (memG T c S) (base S + k) 16 (heapBytesG T c S k) :=
  ⟨⟨_, blocksG_heap T c S hk, rfl, rfl, rfl, .inr ⟨heapAddrG k, rfl, dvd_heapAddrG k⟩,
    .inr ⟨heapAddrG k, rfl, dvd_heapAddrG k⟩, rfl, fun _ => rfl⟩⟩

/-- `k` cells of a table from cell `o`. -/
theorem _root_.LvccNautyProofs.Top.NonVacuous.XBlk.cells {m : Mem} {b : BlockId} {al w len : Nat} {f : Nat → Nat} (h : XBlk m b al (intTab w f len))
    (hw : 0 < w) (hwal : w ∣ al) (s : Bool) {o k : Nat} (hok : o + k ≤ len) {g : Nat → Int}
    (hg : ∀ j, j < k → wrapInt s w (f (o + j)) = g j) :
    CellsAt m b (w * o) w s ((List.range k).map g) := by
  refine ⟨h.live (by simp [length_intTab]; rw [← Nat.mul_add]; exact Nat.mul_le_mul_left w hok) hwal, fun i hi => ?_⟩
  simp only [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_range, ← hg i hi, ← Nat.mul_add]
  exact h.cell hw hwal (Nat.dvd_mul_right w _) (by rw [length_intTab, ← Nat.mul_succ]; exact Nat.mul_le_mul_left w (by omega))
    (slice_intTab (by omega)) s

/-- One cell of a table. -/
theorem _root_.LvccNautyProofs.Top.NonVacuous.XBlk.cell1 {m : Mem} {b : BlockId} {al w len : Nat} {f : Nat → Nat} (h : XBlk m b al (intTab w f len))
    (hw : 0 < w) (hwal : w ∣ al) (s : Bool) {i : Nat} (hi : i < len) {v : Int} (hv : wrapInt s w (f i) = v) :
    CellsAt m b (w * i) w s [v] := by
  have := h.cells hw hwal s (o := i) (k := 1) (by omega) (g := fun _ => v) (fun j hj => by
    rw [show j = 0 by omega, Nat.add_zero]; exact hv)
  simpa using this

theorem wrap4_nat {v : Nat} (h : v < 2 ^ 31) : wrapInt true 4 v = v := by
  simp only [wrapInt, ite_true, BitVec.toInt, BitVec.toNat_ofInt]
  have e : (((2 : Nat) ^ (8 * 4) : Nat) : Int) = 2 ^ 32 := rfl
  rw [e, Int.emod_eq_of_lt (by omega) (by omega)]
  simp only [Int.toNat_natCast]
  rw [ite_eq_left (by omega)]

theorem wrap2_nat {v : Nat} (h : v < 2 ^ 15) : wrapInt true 2 v = v := by
  simp only [wrapInt, ite_true, BitVec.toInt, BitVec.toNat_ofInt]
  have e : (((2 : Nat) ^ (8 * 2) : Nat) : Int) = 2 ^ 16 := rfl
  rw [e, Int.emod_eq_of_lt (by omega) (by omega)]
  simp only [Int.toNat_natCast]
  rw [ite_eq_left (by omega)]

theorem wrap4_i32 {v : Int} (h0 : -2 ^ 31 ≤ v) (h1 : v < 2 ^ 31) : wrapInt true 4 (i32 v) = v := by
  simp only [wrapInt, ite_true, BitVec.toInt, BitVec.toNat_ofInt, i32]
  have e : (((2 : Nat) ^ (8 * 4) : Nat) : Int) = 2 ^ 32 := rfl
  have hm : 0 ≤ v % 2 ^ 32 := Int.emod_nonneg _ (by decide)
  rw [e, Int.toNat_of_nonneg hm, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
  have hlt : v % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by decide)
  rcases Int.lt_or_le v 0 with hv | hv
  · have : v % 2 ^ 32 = v + 2 ^ 32 := by omega
    rw [this]
    have h2 : ((v + 2 ^ 32).toNat : Int) = v + 2 ^ 32 := Int.toNat_of_nonneg (by omega)
    rw [ite_eq_right (by omega)]; omega
  · have : v % 2 ^ 32 = v := Int.emod_eq_of_lt hv (by omega)
    rw [this, ite_eq_left (by omega), Int.toNat_of_nonneg hv]

theorem wrap4_ptn (v : Nat) : wrapInt true 4 (ptnEnc v) = if inf ≤ v then nautyInfinity else (v : Int) := by
  unfold ptnEnc
  split
  · rw [wrap4_nat (by decide)]; rfl
  · rename_i h; rw [wrap4_nat (by unfold inf nV at h; omega)]

/-- **An `int` array of a heap block** holding `a`. -/
theorem natsG {k : Nat} (hk : k < 15) {a : Array Nat} (he : heapBytesG T c S k = intTab 4 (fun j => a[j]!) nV)
    (hs : a.size = nV) (hv : ∀ i, i < nV → a[i]! < 2 ^ 31) : NatsAt (memG T c S) (base S + k) 0 a := by
  have hx : XBlk (memG T c S) (base S + k) 16 (intTab 4 (fun j => a[j]!) nV) :=
    he ▸ xblkG_heap T c S (by unfold nH; omega)
  have hc := hx.cells (by decide) (by decide) true (o := 0) (k := nV) (by omega)
    (g := fun i => (a[i]! : Int)) (fun j hj => by rw [Nat.zero_add]; exact wrap4_nat (hv j hj))
  rw [Nat.mul_zero] at hc
  refine ⟨_, hc, by simp [hs], fun i hi => ?_⟩
  simp only [List.getElem?_map, List.getElem?_range (hs ▸ hi), Option.map_some, getElem!_pos a i hi]

/-- **A set of a heap block**, its words from word `o`. -/
theorem setG {k : Nat} (hk : k < nH c) {f : Nat → Nat} {len : Nat} (he : heapBytesG T c S k = intTab 8 f len)
    {o : Nat} (ho : o + 2 ≤ len) {s : VSet nV} (hf : ∀ j, j < 2 → f (o + j) = (setWord s j).toNat) :
    SetAt (memG T c S) nV (base S + k) (8 * o) s := by
  have hx : XBlk (memG T c S) (base S + k) 16 (intTab 8 f len) := he ▸ xblkG_heap T c S hk
  refine ⟨wordsOf s, ?_, rep_wordsOf s⟩
  have := hx.cells (by decide) (by decide) false (o := o) (k := 2) ho (g := fun j => ((setWord s j).toNat : Int))
    (fun j hj => by rw [hf j hj]; exact wrapInt_unsigned (setWord s j).isLt)
  simp only [WordsAt, wordsOf, words_nV, List.map_map]
  exact this

/-! ## Reading the statics -/

theorem specialsG_mem {x : String} {bs : List AByte} (h : (x, bs) ∈ specialsG T c S := by simp [specialsG]) :
    (x, bs) ∈ specialsG T c S := h

theorem sintG {x : String} {v : Int} (hq : (x, pad 64 (ints4 [v])) ∈ specialsG T c S)
    (hw : wrapInt true 4 v = v) : IntAt (memG T c S) (S.blk 0 x) 0 v := by
  have hx := xblkG_static T c S (blocksG_special T c S hq) (by simp [pad, ints4, bytesOfInt])
  refine ⟨hx.live (by simp [pad, ints4, bytesOfInt]) (by decide), fun i hi => ?_⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton]
  rw [← hw]
  refine hx.cell (by decide) (by decide) (by decide) (by simp [pad, ints4, bytesOfInt]) ?_ true
  rw [show pad 64 (ints4 [v]) = (bytesOfInt 4 v).map AByte.int ++ List.replicate 60 (.int 0) by
    simp [pad, ints4, bytesOfInt]]
  rw [slice_append_left (by simp [bytesOfInt])]
  apply List.ext_getElem (by simp [slice, bytesOfInt])
  intro i h1 h2
  simp only [slice, List.length_map, List.length_range] at h1
  simp [slice, List.getD_eq_getElem?_getD, bytesOfInt, h1]

/-- A special `unsigned long` static (a `DYNALLSTAT` size, v18): its four
`int` bytes and four zero bytes are the eight of `v`. -/
theorem sulongG {x : String} {v : Int} (hq : (x, pad 64 (ints4 [v])) ∈ specialsG T c S)
    (hw : wrapInt false 8 v = v) (hs : slice (pad 64 (ints4 [v])) 0 8 = (bytesOfInt 8 v).map .int) :
    CellsAt (memG T c S) (S.blk 0 x) 0 8 false [v] := by
  have hx := xblkG_static T c S (blocksG_special T c S hq) (by simp [pad, ints4, bytesOfInt])
  refine ⟨hx.live (by simp [pad, ints4, bytesOfInt]) (by decide), fun i hi => ?_⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton]
  rw [← hw]
  exact hx.cell (by decide) (by decide) (by decide) (by simp [pad, ints4, bytesOfInt]) hs false

/-- A heap block past the first fifteen is `malloc`'s live block at a
non-null address (`NautyState.chainLive`). -/
theorem heapLiveG {k : Nat} (h15 : 15 ≤ k) (hk : k < nH c) :
    ∃ nb x, VCG.HeapLive (memG T c S) (base S + k) nb x ∧ x ≠ 0 :=
  ⟨_, _, ⟨_, by rw [memG_blocks]; exact blocksG_heap T c S hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by
    unfold heapAddrG; rw [if_neg (by omega)]; exact Nat.mul_ne_zero (by decide) (by omega)⟩

theorem ptrG_of {x : String} {bs : List AByte} {p : Ptr} (hq : (x, pad 64 (fr p ++ bs)) ∈ specialsG T c S)
    (hl : bs.length ≤ 56) : PtrAt (memG T c S) (S.blk 0 x) 0 p := by
  have hlen : (pad 64 (fr p ++ bs)).length = 64 := by simp [pad, fr]; omega
  refine (xblkG_static T c S (blocksG_special T c S hq) hlen).ptr (by decide) (by decide) (by rw [hlen]; decide) ?_
  apply List.ext_getElem (by simp [slice, fr])
  intro i h1 h2
  simp only [slice, List.length_map, List.length_range] at h1
  simp only [slice, List.getElem_map, List.getElem_range, Nat.zero_add, pad, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [fr]; omega), List.getElem?_append_left (by simp [fr]; omega)]
  simp [fr, h1]

theorem sptrG {x : String} {k off : Nat} (hq : (x, pad 64 (fr (hp S k off))) ∈ specialsG T c S) :
    PtrToAt (memG T c S) (S.blk 0 x) 0 (base S + k) off :=
  ⟨hp S k off, ptrG_of T c S (bs := []) (by simpa using hq) (by decide), .inl rfl⟩

/-- A special pointer static holding its literal pointer (`PtrAt`, `NautyState.stats`). -/
theorem sptrLitG {x : String} {k off : Nat} (hq : (x, pad 64 (fr (hp S k off))) ∈ specialsG T c S) :
    PtrAt (memG T c S) (S.blk 0 x) 0 (hp S k off) :=
  ptrG_of T c S (bs := []) (by simpa using hq) (by decide)

theorem snullG {x : String} (hq : (x, pad 64 (fr (.addr 0))) ∈ specialsG T c S) :
    PtrAt (memG T c S) (S.blk 0 x) 0 (.addr 0) :=
  ptrG_of T c S (bs := []) (by simpa using hq) (by decide)

/-! ## The bounds a state's memory needs -/

/-- **What `T` must meet** for `memG` to hold it (`nautyStateG`): the
arrays' sizes, every value an `int` (a code a `short`, where held, by `d`),
and the store within its room. -/
structure Fits (T : Search nV) (d : Defined) : Prop where
  lab : T.lab.size = nV ∧ ∀ i, i < nV → T.lab[i]! < 2 ^ 31
  ptn : T.ptn.size = nV
  orbits : T.orbits.size = nV ∧ ∀ i, i < nV → T.orbits[i]! < 2 ^ 31
  canong : T.canong.size = nV ∧ T.samerows ≤ nV
  firstcode : T.firstcode.size = nV + 2 ∧ d.firstcode ≤ nV + 2 ∧ ∀ i, i < d.firstcode → T.firstcode[i]! < 2 ^ 15
  canoncode : T.canoncode.size = nV + 2 ∧ d.canoncode ≤ nV + 2 ∧ ∀ i, i < d.canoncode → T.canoncode[i]! < 2 ^ 15
  firsttc : T.firsttc.size = nV + 2 ∧ d.firsttc ≤ nV + 2 ∧
    ∀ i, i < nV + 2 → -2 ^ 31 ≤ T.firsttc[i]! ∧ T.firsttc[i]! < 2 ^ 31
  firstlab : d.leaf = true → T.firstlab.size = nV ∧ ∀ i, i < nV → T.firstlab[i]! < 2 ^ 31
  canonlab : d.leaf = true → T.canonlab.size = nV ∧ ∀ i, i < nV → T.canonlab[i]! < 2 ^ 31
  store : T.wsCap = 500 ∧ T.autos.size ≤ 500
  scalars : T.samerows < 2 ^ 31 ∧ -2 ^ 31 ≤ T.compCanon ∧ T.compCanon < 2 ^ 31 ∧ T.eqlevFirst < 2 ^ 31 ∧
    -2 ^ 31 ≤ T.eqlevCanon ∧ T.eqlevCanon < 2 ^ 31 ∧ T.gcaFirst < 2 ^ 31 ∧ T.gcaCanon < 2 ^ 31 ∧
    T.canonlevel < 2 ^ 31 ∧ T.noncheaplevel < 2 ^ 31 ∧ T.allsamelevel < 2 ^ 31 ∧ T.cosetindex < 2 ^ 31 ∧
    T.stabvertex < 2 ^ 31
  stats : T.numorbits < 2 ^ 31 ∧ T.numgenerators < 2 ^ 31 ∧ T.maxlevel < 2 ^ 31

theorem wrap4_int {v : Int} (h0 : -2 ^ 31 ≤ v) (h1 : v < 2 ^ 31) : wrapInt true 4 v = v := by
  have := wrap4_i32 h0 h1
  simp only [wrapInt, ite_true, BitVec.toInt, BitVec.toNat_ofInt, i32] at this ⊢
  have e : (((2 : Nat) ^ (8 * 4) : Nat) : Int) = 2 ^ 32 := rfl
  rw [e] at this ⊢
  have hm : 0 ≤ v % 2 ^ 32 := Int.emod_nonneg _ (by decide)
  rw [Int.toNat_of_nonneg hm, Int.emod_emod_of_dvd _ (Int.dvd_refl _)] at this
  exact this

theorem wrap4_natI {v : Nat} (h : v < 2 ^ 31) : wrapInt true 4 (v : Int) = v := wrap4_nat h

/-! ## The `statsblk` -/

theorem statsCellG (d : Defined) {off w : Nat} {v : Int} (A B : List AByte)
    (he : statsBytesG T = A ++ (bytesOfInt w v).map AByte.int ++ B) (hA : A.length = off) (hw : 0 < w)
    (h16 : w ∣ 16) (hoff : w ∣ off) (s : Bool) : CellsAt (memG T c S) (HG c S d).stats off w s [wrapInt s w v] := by
  have hx := xblkG_heap T c S (k := 5) (by unfold nH; omega)
  have hl : (statsBytesG T).length = 88 := by simp [statsBytesG, u8s, len_ints4, bytesOfInt]
  have hn : off + w ≤ 88 := by
    rw [← hl, he]; simp [bytesOfInt, ← hA]
  refine ⟨hx.live (by simpa [heapBytesG, hl] using hn) (Nat.dvd_trans (Nat.dvd_refl w) h16), fun i hi => ?_⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton]
  refine hx.cell hw h16 hoff (by simpa [heapBytesG, hl] using hn) ?_ s
  show slice (statsBytesG T) off w = _
  rw [he, List.append_assoc, slice_append_right (by omega), hA, Nat.sub_self, slice_append_left (by simp [bytesOfInt])]
  apply List.ext_getElem (by simp [slice, bytesOfInt])
  intro i h1 h2
  simp only [slice, List.length_map, List.length_range] at h1
  simp [slice, List.getD_eq_getElem?_getD, bytesOfInt, h1]

theorem rowsAtG (d : Defined) : RowsAt (memG T c S) nV (HG c S d).g 0 ctx.g := by
  have hsz : ctx.g.size = nV := by
    simp only [ctx, rowsOf, List.size_toArray, List.length_map, List.length_range]
  refine ⟨hsz, fun i hi => ?_⟩
  have hi' : i < nV := hsz ▸ hi
  refine ⟨row G ⟨i, hi'⟩, ⟨?_, fun k hk => ?_⟩, ?_⟩
  · refine (xblkG_heap T c S (k := 3) (by unfold nH; omega)).live ?_ (by decide)
    rw [show heapBytesG T c S 3 = intTab 8 gw (nV * Graphs.words nV) from rfl, length_intTab, words_nV]; simp only [row, List.length_map, List.length_range, words_nV]
    omega
  · simp only [List.length_map, row, List.length_range, words_nV] at hk
    simp only [List.getElem_map, row, List.getElem_range]
    have hj : 2 * i + k < nV * Graphs.words nV := by rw [words_nV]; omega
    have hs := slice_intTab (w := 8) (f := gw) hj
    have hoff : 0 + 8 * Graphs.words nV * i + 8 * k = 8 * (2 * i + k) := by rw [words_nV]; omega
    rw [hoff]
    have hg : gw (2 * i + k) = (G.word ⟨i, hi'⟩ k).toNat := by
      have h1 : (2 * i + k) / 2 = i := by omega
      have h2 : (2 * i + k) % 2 = k := by omega
      simp only [gw, h1, h2, hi', ↓reduceDIte]
    rw [hg] at hs
    have hx : XBlk (memG T c S) (base S + 3) 16 (intTab 8 gw (nV * Graphs.words nV)) :=
      xblkG_heap T c S (k := 3) (by unfold nH; omega)
    have := hx.cell (v := ((G.word ⟨i, hi'⟩ k).toNat : Int)) (by decide)
      (by decide) (Nat.dvd_mul_right 8 _) (by rw [length_intTab, words_nV]; omega) hs false
    rw [wrapInt_unsigned (by simpa using (G.word ⟨i, hi'⟩ k).isLt)] at this
    exact this
  · have := rep_row G nV_pos ⟨i, hi'⟩
    rwa [getElem!_pos _ i hi] at this

/-! ## The state's arrays -/

theorem liveG {k : Nat} (hk : k < nH c) {sz w : Nat} (hsz : sz ≤ (heapBytesG T c S k).length) (hw : w ∣ 16) :
    LiveAt (memG T c S) (base S + k) sz w := (xblkG_heap T c S hk).live hsz hw

theorem codesG {k : Nat} (hk : k < 15) {a : Array Nat} (he : heapBytesG T c S k = intTab 2 (fun j => a[j]!) (nV + 2))
    (hs : a.size = nV + 2) {hi : Nat} (hhi : hi ≤ nV + 2) (hv : ∀ i, i < hi → a[i]! < 2 ^ 15) :
    CellsFrom (memG T c S) (base S + k) 2 (nV + 2) hi (a.map Int.ofNat) := by
  have hx : XBlk (memG T c S) (base S + k) 16 (intTab 2 (fun j => a[j]!) (nV + 2)) :=
    he ▸ xblkG_heap T c S (by unfold nH; omega)
  refine ⟨hx.live (by simp [length_intTab]) (by decide), by simp [hs], hhi, fun i _ h2 => ?_⟩
  have hia : i < a.size := by omega
  rw [getElem!_pos (a.map Int.ofNat) i (by simpa using hia), Array.getElem_map, ← getElem!_pos a i hia]
  exact hx.cell1 (by decide) (by decide) true (by omega) (wrap2_nat (hv i h2))

theorem natsIfG {k : Nat} (hk : k < 15) {a : Array Nat} (he : heapBytesG T c S k = intTab 4 (fun j => a[j]!) nV)
    (dl : Bool) (hv : dl = true → a.size = nV ∧ ∀ i, i < nV → a[i]! < 2 ^ 31) :
    NatsIf (memG T c S) (base S + k) nV dl a := by
  unfold NatsIf
  split
  · rename_i h; exact natsG T c S hk he (hv h).1 (hv h).2
  · exact liveG T c S (by unfold nH; omega) (by rw [he, length_intTab]; exact Nat.le_refl _) (by decide)

theorem tcellG (i : Nat) (hi : i < c) :
    LiveAt (memG T c S) (base S + 16 + 2 * i) 16 8 ∧
      LiveAt (memG T c S) (base S + 17 + 2 * i) (8 * Graphs.words nV) 8 := by
  have k1 : 2 * i + 16 < nH c := by unfold nH; omega
  have k2 : (2 * i + 1) + 16 < nH c := by unfold nH; omega
  have l1 := liveG T c S k1 (sz := 16) (w := 8) (by
    simp only [heapBytesG, show 2 * i % 2 = 0 by omega, ↓reduceIte]
    split <;> simp [fr, z8]) (by decide)
  have l2 := liveG T c S k2 (sz := 16) (w := 8) (by
    simp only [heapBytesG, show (2 * i + 1) % 2 = 1 by omega]
    simp) (by decide)
  rw [show base S + (2 * i + 16) = base S + 16 + 2 * i by omega] at l1
  rw [show base S + (2 * i + 1 + 16) = base S + 17 + 2 * i by omega] at l2
  exact ⟨l1, by rw [words_nV]; exact l2⟩

theorem tcellsG (d : Defined) : ∀ p ∈ (HG c S d).tcells,
    LiveAt (memG T c S) p.1 16 8 ∧ LiveAt (memG T c S) p.2 (8 * Graphs.words nV) 8 := by
  intro p hp
  simp only [HG, List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  exact tcellG T c S i hi

theorem slice_head8 (a bs : List AByte) (ha : a.length = 8) : slice (a ++ bs) 0 8 = a := by
  apply List.ext_getElem (by simp [slice, ha])
  intro i h1 h2
  simp only [slice, List.length_map, List.length_range] at h1
  simp only [slice, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, Nat.zero_add]
  rw [List.getElem?_append_left (by omega)]; simp [List.getElem?_eq_getElem (show i < a.length by omega)]

theorem slice_tail8 (a bs : List AByte) (ha : a.length = 8) (hb : 8 ≤ bs.length) :
    slice (a ++ bs) 8 8 = slice bs 0 8 := by
  apply List.ext_getElem (by simp [slice])
  intro i h1 h2
  simp only [slice, List.length_map, List.length_range] at h1
  simp only [slice, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, Nat.zero_add]
  rw [List.getElem?_append_right (by omega), ha, Nat.add_sub_cancel_left]

/-- A node's bytes: `next` then `tcellptr`. -/
theorem nodeBytes (i : Nat) : heapBytesG T c S (2 * i + 16) =
    (if i + 1 < c then fr (hp S (2 * i + 18) 0) else z8) ++ fr (hp S (2 * i + 17) 0) := by
  simp only [heapBytesG, show 2 * i % 2 = 0 by omega, ↓reduceIte, show 2 * i / 2 = i by omega]

theorem tcnode0G :
    NextAt (memG T c S) (S.blk 0 "tcnode0") 0 (((List.range c).map
      (fun i => (base S + 16 + 2 * i, base S + 17 + 2 * i))).head?.map (·.1)) := by
  have hq : ("tcnode0", pad 64 (if 0 < c then fr (hp S 16 0) else [])) ∈ specialsG T c S := by
    simp [specialsG]
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · subst h0
    simp only [Nat.lt_irrefl, ↓reduceIte] at hq
    exact .inr (zeroCellG T 0 S (blocksG_special T 0 S hq) 8 (by decide) (by decide) false)
  · simp only [h0, ↓reduceIte] at hq
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    simp only [List.range_succ_eq_map, List.map_cons, List.head?_cons, Option.map_some, Nat.mul_zero,
      Nat.add_zero]
    exact sptrG T (k + 1) S hq

theorem nodeG (i : Nat) (hi : i < c) :
    NextAt (memG T c S) (base S + 16 + 2 * i) 0
      (((List.range c).map (fun i => (base S + 16 + 2 * i, base S + 17 + 2 * i)))[i + 1]?.map (·.1)) ∧
    PtrToAt (memG T c S) (base S + 16 + 2 * i) 8 (base S + 17 + 2 * i) 0 := by
  have k1 : 2 * i + 16 < nH c := by unfold nH; omega
  have hx := xblkG_heap T c S k1
  rw [nodeBytes] at hx
  rw [show base S + (2 * i + 16) = base S + 16 + 2 * i by omega] at hx
  have tl : ∀ a : List AByte, a.length = 8 →
      XBlk (memG T c S) (base S + 16 + 2 * i) 16 (a ++ fr (hp S (2 * i + 17) 0)) →
      PtrToAt (memG T c S) (base S + 16 + 2 * i) 8 (base S + 17 + 2 * i) 0 := by
    intro a ha hx
    have h2 := slice_head8 (fr (hp S (2 * i + 17) 0)) [] (by simp [fr])
    rw [List.append_nil] at h2
    refine ⟨hp S (2 * i + 17) 0, hx.ptr (by decide) (by decide) (by simp [ha, fr])
      (by rw [slice_tail8 _ _ ha (by simp [fr]), h2]), .inl ?_⟩
    rw [show base S + 17 + 2 * i = base S + (2 * i + 17) by omega]; rfl
  by_cases h : i + 1 < c
  · rw [if_pos h] at hx
    refine ⟨?_, tl _ (by simp [fr]) hx⟩
    rw [List.getElem?_map, List.getElem?_range h]
    simp only [Option.map_some, NextAt]
    refine ⟨hp S (2 * i + 18) 0, hx.ptr (by decide) (by decide) (by simp [fr])
      (slice_head8 _ _ (by simp [fr])), .inl ?_⟩
    rw [show base S + 16 + 2 * (i + 1) = base S + (2 * i + 18) by omega]; rfl
  · rw [if_neg h] at hx
    refine ⟨?_, tl _ (by simp [z8]) hx⟩
    rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
    simp only [Option.map_none, NextAt]
    refine .inr ⟨hx.live (by simp [z8, fr]) (by decide), fun j hj => ?_⟩
    simp only [List.length_singleton, Nat.lt_one_iff] at hj; subst hj
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton]
    rw [hx.cell (v := 0) (by decide) (by decide) (Nat.dvd_zero 8) (by simp [z8, fr])
      (by rw [slice_head8 _ _ (by simp [z8]), show z8 = List.replicate 8 (.int 0) from rfl]
          exact slice_zeros (n := 8) (off := 0) (w := 8) (by decide)) false]
    simp [wrapInt]

theorem chainG (d : Defined) : ChainAt S (memG T c S) (HG c S d).tcells := by
  refine ⟨tcnode0G T c S, fun i h => ?_⟩
  have hi : i < c := by simpa [HG] using h
  simpa [HG] using nodeG T c S i hi

set_option maxHeartbeats 1000000 in
/-- **`NautyState` holds** of `memG`, given `Fits`. -/
theorem nautyStateG {d : Defined} (hF : Fits T d) : NautyState S (memG T c S) (HG c S d) inf ctx T := by
  have hw : Graphs.words nV = 2 := words_nV
  obtain ⟨⟨hls, hlv⟩, hps, ⟨hos, hov⟩, ⟨hcs, hsr⟩, ⟨hfs, hfd, hfv⟩, ⟨hccs, hccd, hccv⟩, ⟨hts, htd, htv⟩, hfl, hcl,
    ⟨hcap, hau⟩, ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩, ⟨t1, t2, t3⟩⟩ := hF
  refine {
    n_eq := sintG T c S (specialsG_mem T c S) (by decide)
    m_eq := by rw [hw]; exact sintG T c S (specialsG_mem T c S) (by decide)
    g := ⟨sptrG T c S (specialsG_mem T c S), rowsAtG T c S d⟩
    canong := ⟨sptrG T c S (specialsG_mem T c S), ?_, hcs, hsr, fun i hi _ => ?_⟩
    orbits := ⟨sptrG T c S (specialsG_mem T c S), natsG T c S (k := 2) (by decide) rfl hos hov⟩
    stats := sptrLitG T c S (k := 5) (off := 0) (specialsG_mem T c S)
    lab := natsG T c S (k := 0) (by decide) rfl hls hlv
    ptn := ?_
    active := ⟨sptrG T c S (specialsG_mem T c S), by
      show SetAt _ _ (base S + 6) _ _
      simpa using setG T c S (k := 6) (by unfold nH; omega) rfl (o := 0) (by simp [hw]) (s := T.active)
        (fun j _ => by rw [Nat.zero_add])⟩
    fixedpts := ⟨sptrG T c S (specialsG_mem T c S), by
      show SetAt _ _ (base S + 7) _ _
      simpa using setG T c S (k := 7) (by unfold nH; omega) rfl (o := 0) (by simp [hw]) (s := T.fixedpts)
        (fun j _ => by rw [Nat.zero_add])⟩
    firstcode := ⟨sptrG T c S (specialsG_mem T c S), codesG T c S (k := 8) (by decide) rfl hfs hfd hfv⟩
    canoncode := ⟨sptrG T c S (specialsG_mem T c S), codesG T c S (k := 9) (by decide) rfl hccs hccd hccv⟩
    firsttc := ⟨sptrG T c S (specialsG_mem T c S), ?_⟩
    firstlab := ⟨sptrG T c S (specialsG_mem T c S), natsIfG T c S (k := 11) (by decide) rfl d.leaf hfl⟩
    canonlab := ⟨sptrG T c S (specialsG_mem T c S), natsIfG T c S (k := 12) (by decide) rfl d.leaf hcl⟩
    workperm := ⟨sptrG T c S (specialsG_mem T c S),
      liveG T c S (k := 13) (by unfold nH; omega) (by simp [heapBytesG, length_intTab]) (by decide)⟩
    store := ?_
    samerows := sintG T c S (specialsG_mem T c S) (wrap4_natI s1)
    comp_canon := sintG T c S (specialsG_mem T c S) (wrap4_int s2 s3)
    eqlev_first := sintG T c S (specialsG_mem T c S) (wrap4_natI s4)
    eqlev_canon := sintG T c S (specialsG_mem T c S) (wrap4_int s5 s6)
    gca_first := sintG T c S (specialsG_mem T c S) (wrap4_natI s7)
    gca_canon := sintG T c S (specialsG_mem T c S) (wrap4_natI s8)
    canonlevel := sintG T c S (specialsG_mem T c S) (wrap4_natI s9)
    noncheaplevel := sintG T c S (specialsG_mem T c S) (wrap4_natI s10)
    allsamelevel := sintG T c S (specialsG_mem T c S) (wrap4_natI s11)
    cosetindex := sintG T c S (specialsG_mem T c S) (wrap4_natI s12)
    stabvertex := sintG T c S (specialsG_mem T c S) (wrap4_natI s13)
    invarsuclevel := ⟨0, zstatG T c S⟩
    invapplics := ⟨0, zeroCellG T c S (blocksG_zero T c S (by decide) (by rw [specialsG_names]; decide)) 8
      (by decide) (by decide) false⟩
    invsuccesses := ⟨0, zeroCellG T c S (blocksG_zero T c S (by decide) (by rw [specialsG_names]; decide)) 8
      (by decide) (by decide) false⟩
    errstatus := by
      have := statsCellG T c S d (off := 20) (w := 4) (v := 0)
        (List.replicate 12 (.int 0) ++ ints4 [(T.numorbits : Int), (T.numgenerators : Int)])
        (u8s (T.numnodes % 2 ^ 64) ++ u8s (T.numbadleaves % 2 ^ 64) ++ ints4 [(T.maxlevel : Int), 0] ++
          u8s (T.tctotal % 2 ^ 64) ++ u8s (T.canupdates % 2 ^ 64) ++ List.replicate 24 (.int 0))
        (by simp [statsBytesG, ints4]) (by simp [len_ints4]) (by decide) (by decide) (by decide) true
      rwa [show wrapInt true 4 0 = 0 by decide] at this
    numnodes := ?_
    tctotal := ?_
    canupdates := ?_
    numbadleaves := ?_
    numorbits := ?_
    numgenerators := ?_
    maxlevel := fun _ => ?_
    grpsize := ?_
    kill := ?_
    killAddr := fun blk hg => by
      rw [memG_blocks, blocksG_kill] at hg; cases hg; exact ⟨_, rfl⟩
    chain := ?_
    dispatch := ?_
    options := ?_
    defltwork := sptrG T c S (specialsG_mem T c S)
    tcells := ?_
    unshared := ?_
    chainLive := fun b hb => by
      simp only [chainBlocks, HG, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hb
      obtain ⟨_, ⟨i, hi, rfl⟩, hb⟩ := hb
      rcases hb with rfl | rfl
      · rw [show base S + 16 + 2 * i = base S + (16 + 2 * i) by omega]
        exact heapLiveG T c S (by omega) (by unfold nH; omega)
      · rw [show base S + 17 + 2 * i = base S + (17 + 2 * i) by omega]
        exact heapLiveG T c S (by omega) (by unfold nH; omega)
    dyns := by
      intro e he
      simp only [nautyDynTable, dynArrs, HG, H, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        List.not_mem_nil, or_false] at he
      have hh : ∀ k, k < nH c → ∃ b, (memG T c S).blocks (base S + k) = some b ∧ EnvHeapBlk b :=
        fun k hk => ⟨_, by rw [memG_blocks]; exact blocksG_heap T c S hk, rfl, rfl, rfl⟩
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨nV + 2, ?_⟩; unfold DynAt; dsimp only [HG, H]; exact ⟨by decide, sulongG T c S (specialsG_mem T c S) (by decide) (by decide),
          sptrG T c S (specialsG_mem T c S),
          liveG T c S (k := 10) (by unfold nH; omega) (by simp [heapBytesG, length_intTab]) (by decide),
          hh 10 (by unfold nH; omega)⟩
      · refine ⟨nV + 2, ?_⟩; unfold DynAt; dsimp only [HG, H]; exact ⟨by decide, sulongG T c S (specialsG_mem T c S) (by decide) (by decide),
          sptrG T c S (specialsG_mem T c S),
          liveG T c S (k := 9) (by unfold nH; omega) (by simp [heapBytesG, length_intTab]) (by decide),
          hh 9 (by unfold nH; omega)⟩
      · refine ⟨nV + 2, ?_⟩; unfold DynAt; dsimp only [HG, H]; exact ⟨by decide, sulongG T c S (specialsG_mem T c S) (by decide) (by decide),
          sptrG T c S (specialsG_mem T c S),
          liveG T c S (k := 8) (by unfold nH; omega) (by simp [heapBytesG, length_intTab]) (by decide),
          hh 8 (by unfold nH; omega)⟩
      · refine ⟨nV, ?_⟩; unfold DynAt; dsimp only [HG, H]; exact ⟨by decide, sulongG T c S (specialsG_mem T c S) (by decide) (by decide),
          sptrG T c S (specialsG_mem T c S),
          liveG T c S (k := 13) (by unfold nH; omega) (by simp [heapBytesG, length_intTab]) (by decide),
          hh 13 (by unfold nH; omega)⟩
      · refine ⟨nV, ?_⟩; unfold DynAt; dsimp only [HG, H]; exact ⟨by decide, sulongG T c S (specialsG_mem T c S) (by decide) (by decide),
          sptrG T c S (specialsG_mem T c S),
          liveG T c S (k := 12) (by unfold nH; omega) (by simp [heapBytesG, length_intTab]) (by decide),
          hh 12 (by unfold nH; omega)⟩
      · refine ⟨nV, ?_⟩; unfold DynAt; dsimp only [HG, H]; exact ⟨by decide, sulongG T c S (specialsG_mem T c S) (by decide) (by decide),
          sptrG T c S (specialsG_mem T c S),
          liveG T c S (k := 11) (by unfold nH; omega) (by simp [heapBytesG, length_intTab]) (by decide),
          hh 11 (by unfold nH; omega)⟩
      · refine ⟨4, ?_⟩; unfold DynAt; dsimp only [HG, H]; exact ⟨by decide, sulongG T c S (specialsG_mem T c S) (by decide) (by decide),
          sptrG T c S (specialsG_mem T c S),
          liveG T c S (k := 15) (by unfold nH; omega) (by simp [heapBytesG, length_intTab, hw]) (by decide),
          hh 15 (by unfold nH; omega)⟩
      · refine ⟨2, ?_⟩; unfold DynAt; dsimp only [HG, H]; exact ⟨by decide, sulongG T c S (specialsG_mem T c S) (by decide) (by decide),
          sptrG T c S (specialsG_mem T c S),
          liveG T c S (k := 7) (by unfold nH; omega) (by simp [heapBytesG, length_intTab, hw]) (by decide),
          hh 7 (by unfold nH; omega)⟩
      · refine ⟨2, ?_⟩; unfold DynAt; dsimp only [HG, H]; exact ⟨by decide, sulongG T c S (specialsG_mem T c S) (by decide) (by decide),
          sptrG T c S (specialsG_mem T c S),
          liveG T c S (k := 6) (by unfold nH; omega) (by simp [heapBytesG, length_intTab, hw]) (by decide),
          hh 6 (by unfold nH; omega)⟩
    allocM := ⟨2, sintG T c S (specialsG_mem T c S) (by decide), by decide⟩
    lt := fun b hb => by
      rcases List.mem_append.1 hb with hb | hb
      · exact Nat.lt_of_lt_of_le (kept_lt S hb) (Nat.le_add_right _ _)
      · exact (heapG_mem c S hb).2
    statsLive := show LiveAt _ (base S + 5) _ _ from liveG T c S (k := 5) (by unfold nH; omega)
      (by simp [heapBytesG, statsBytesG, u8s, len_ints4, bytesOfInt]) (by decide)
    writable := fun b hb blk hg => writableG_of T c S (by
      rcases List.mem_append.1 hb with h | h
      · exact .inl h
      · exact .inr (heapG_mem c S (List.mem_cons_of_mem _ h)).1) (by rw [memG_blocks] at hg; exact hg) }
  · show LiveAt _ (base S + 4) _ _
    exact liveG T c S (k := 4) (by unfold nH; omega) (by simp only [heapBytesG, length_intTab, hw]; omega) (by decide)
  · show SetAt _ _ (base S + 4) (8 * Graphs.words nV * i) _
    rw [hw, show 8 * 2 * i = 8 * (2 * i) by omega, ← getElem!_pos T.canong i hi]
    exact setG T c S (k := 4) (by unfold nH; omega) rfl (o := 2 * i) (by rw [hw]; omega)
      (fun j hj => by
        show (setWord T.canong[(2 * i + j) / 2]! ((2 * i + j) % 2)).toNat = _
        rw [show (2 * i + j) / 2 = i by omega, show (2 * i + j) % 2 = j by omega])
  · have hx : XBlk (memG T c S) (base S + 1) 16 (intTab 4 (fun j => ptnEnc T.ptn[j]!) nV) :=
      xblkG_heap T c S (k := 1) (by unfold nH; omega)
    have hc := hx.cells (by decide) (by decide) true (o := 0) (k := nV) (by omega)
      (g := fun i => if inf ≤ T.ptn[i]! then nautyInfinity else (T.ptn[i]! : Int))
      (fun j _ => by rw [Nat.zero_add]; exact wrap4_ptn _)
    rw [Nat.mul_zero] at hc
    refine ⟨_, hc, by simp [hps], fun i hi => ?_⟩
    simp only [List.getElem?_map, List.getElem?_range (hps ▸ hi), Option.map_some, getElem!_pos T.ptn i hi]
  · have hx : XBlk (memG T c S) (base S + 10) 16 (intTab 4 (fun j => i32 T.firsttc[j]!) (nV + 2)) :=
      xblkG_heap T c S (k := 10) (by unfold nH; omega)
    refine ⟨hx.live (by simp [length_intTab]) (by decide), hts, htd, fun i _ h2 => ?_⟩
    have hi2 : i < nV + 2 := Nat.lt_of_lt_of_le h2 htd
    exact hx.cell1 (by decide) (by decide) true hi2 (wrap4_i32 (htv i hi2).1 (htv i hi2).2)
  · refine ⟨sptrG T c S (specialsG_mem T c S), ?_, sptrG T c S (k := 14) (off := fmOff T) (x := "fmptr")
      (specialsG_mem T c S), hcap, hcap ▸ hau,
      ⟨fun i hi => ⟨?_, ?_⟩, show LiveAt _ (base S + 14) _ _ from liveG T c S (k := 14) (by unfold nH; omega)
        (by simp only [heapBytesG, length_intTab, workWords, hw, hcap]; omega) (by decide),
        fun b₁ _ i _ s _ h1 _ => absurd rfl (ptrCellG_not_amb T c S h1 b₁ _ i s)⟩⟩
    · have := sptrG T c S (k := 14) (off := 8 * workWords) (x := "worktop") (specialsG_mem T c S)
      rw [hcap, hw]; exact this
    · show SetAt _ _ (base S + 14) _ _
      rw [hw, show 8 * 2 * 2 * i = 8 * (4 * i) by omega]
      exact setG T c S (k := 14) (by unfold nH; omega) rfl (o := 4 * i) (by simp only [workWords, hw]; omega)
        (fun j hj => by
          simp only [autoWord, show (4 * i + j) / 4 = i by omega, hi, ↓reduceDIte, show (4 * i + j) % 4 = j by omega,
            hj, ↓reduceIte])
    · show SetAt _ _ (base S + 14) _ _
      rw [hw, show 8 * (2 * 2 * i + 2) = 8 * (4 * i + 2) by omega]
      exact setG T c S (k := 14) (by unfold nH; omega) rfl (o := 4 * i + 2) (by simp only [workWords, hw]; omega)
        (fun j hj => by
          simp only [autoWord, show (4 * i + 2 + j) / 4 = i by omega, hi, ↓reduceDIte,
            show (4 * i + 2 + j) % 4 = j + 2 by omega, show ¬ j + 2 < 2 by omega, ↓reduceIte, Nat.add_sub_cancel])
  · have := statsCellG T c S d (off := 24) (w := 8) (v := ((T.numnodes % 2 ^ 64 : Nat) : Int))
      (List.replicate 12 (.int 0) ++ ints4 [(T.numorbits : Int), (T.numgenerators : Int), 0])
      (u8s (T.numbadleaves % 2 ^ 64) ++ ints4 [(T.maxlevel : Int), 0] ++ u8s (T.tctotal % 2 ^ 64) ++
        u8s (T.canupdates % 2 ^ 64) ++ List.replicate 24 (.int 0))
      (by simp [statsBytesG, u8s]) (by simp [len_ints4]) (by decide) (by decide) (by decide) false
    rwa [wrapInt_unsigned (Nat.mod_lt _ (by decide))] at this
  · have := statsCellG T c S d (off := 48) (w := 8) (v := ((T.tctotal % 2 ^ 64 : Nat) : Int))
      (List.replicate 12 (.int 0) ++ ints4 [(T.numorbits : Int), (T.numgenerators : Int), 0] ++
        u8s (T.numnodes % 2 ^ 64) ++ u8s (T.numbadleaves % 2 ^ 64) ++ ints4 [(T.maxlevel : Int), 0])
      (u8s (T.canupdates % 2 ^ 64) ++ List.replicate 24 (.int 0))
      (by simp [statsBytesG, u8s]) (by simp [len_ints4, u8s, bytesOfInt]) (by decide) (by decide) (by decide) false
    rwa [wrapInt_unsigned (Nat.mod_lt _ (by decide))] at this
  · have := statsCellG T c S d (off := 56) (w := 8) (v := ((T.canupdates % 2 ^ 64 : Nat) : Int))
      (List.replicate 12 (.int 0) ++ ints4 [(T.numorbits : Int), (T.numgenerators : Int), 0] ++
        u8s (T.numnodes % 2 ^ 64) ++ u8s (T.numbadleaves % 2 ^ 64) ++ ints4 [(T.maxlevel : Int), 0] ++
        u8s (T.tctotal % 2 ^ 64))
      (List.replicate 24 (.int 0))
      (by simp [statsBytesG, u8s]) (by simp [len_ints4, u8s, bytesOfInt]) (by decide) (by decide) (by decide) false
    rwa [wrapInt_unsigned (Nat.mod_lt _ (by decide))] at this
  · have := statsCellG T c S d (off := 32) (w := 8) (v := ((T.numbadleaves % 2 ^ 64 : Nat) : Int))
      (List.replicate 12 (.int 0) ++ ints4 [(T.numorbits : Int), (T.numgenerators : Int), 0] ++
        u8s (T.numnodes % 2 ^ 64))
      (ints4 [(T.maxlevel : Int), 0] ++ u8s (T.tctotal % 2 ^ 64) ++
        u8s (T.canupdates % 2 ^ 64) ++ List.replicate 24 (.int 0))
      (by simp [statsBytesG, u8s]) (by simp [len_ints4, u8s, bytesOfInt]) (by decide) (by decide) (by decide) false
    rwa [wrapInt_unsigned (Nat.mod_lt _ (by decide))] at this
  · have := statsCellG T c S d (off := 12) (w := 4) (v := (T.numorbits : Int))
      (List.replicate 12 (.int 0))
      (ints4 [(T.numgenerators : Int), 0] ++ u8s (T.numnodes % 2 ^ 64) ++ u8s (T.numbadleaves % 2 ^ 64) ++
        ints4 [(T.maxlevel : Int), 0] ++ u8s (T.tctotal % 2 ^ 64) ++
        u8s (T.canupdates % 2 ^ 64) ++ List.replicate 24 (.int 0))
      (by simp [statsBytesG, ints4]) (by simp) (by decide) (by decide) (by decide) true
    rwa [wrap4_natI t1] at this
  · have := statsCellG T c S d (off := 16) (w := 4) (v := (T.numgenerators : Int))
      (List.replicate 12 (.int 0) ++ ints4 [(T.numorbits : Int)])
      (ints4 [0] ++ u8s (T.numnodes % 2 ^ 64) ++ u8s (T.numbadleaves % 2 ^ 64) ++
        ints4 [(T.maxlevel : Int), 0] ++ u8s (T.tctotal % 2 ^ 64) ++
        u8s (T.canupdates % 2 ^ 64) ++ List.replicate 24 (.int 0))
      (by simp [statsBytesG, ints4]) (by simp [len_ints4]) (by decide) (by decide) (by decide) true
    rwa [wrap4_natI t2] at this
  · have := statsCellG T c S d (off := 40) (w := 4) (v := (T.maxlevel : Int))
      (List.replicate 12 (.int 0) ++ ints4 [(T.numorbits : Int), (T.numgenerators : Int), 0] ++
        u8s (T.numnodes % 2 ^ 64) ++ u8s (T.numbadleaves % 2 ^ 64))
      (ints4 [0] ++ u8s (T.tctotal % 2 ^ 64) ++ u8s (T.canupdates % 2 ^ 64) ++ List.replicate 24 (.int 0))
      (by simp [statsBytesG, ints4]) (by simp [len_ints4, u8s, bytesOfInt]) (by decide) (by decide) (by decide) true
    rwa [wrap4_natI t3] at this
  · refine ⟨⟨0, ?_⟩, 0, Nat.zero_le _, ?_⟩
    · have := statsCellG T c S d (off := 0) (w := 8) (v := 0) []
        (List.replicate 4 (.int 0) ++ ints4 [(T.numorbits : Int), (T.numgenerators : Int), 0] ++
          u8s (T.numnodes % 2 ^ 64) ++ u8s (T.numbadleaves % 2 ^ 64) ++ ints4 [(T.maxlevel : Int), 0] ++
          u8s (T.tctotal % 2 ^ 64) ++ u8s (T.canupdates % 2 ^ 64) ++ List.replicate 24 (.int 0))
        (by simp only [statsBytesG]; rw [show List.replicate 12 (AByte.int 0) = List.replicate 8 (.int 0) ++
              List.replicate 4 (.int 0) from rfl]; simp [bytesOfInt_zero])
        rfl (by decide) (by decide) (by decide) false
      show CellsAt _ _ 0 8 false [((0 : BitVec 64).toNat : Int)]
      simpa [wrapInt] using this
    · have := statsCellG T c S d (off := 8) (w := 4) (v := 0) (List.replicate 8 (.int 0))
        (ints4 [(T.numorbits : Int), (T.numgenerators : Int), 0] ++
          u8s (T.numnodes % 2 ^ 64) ++ u8s (T.numbadleaves % 2 ^ 64) ++ ints4 [(T.maxlevel : Int), 0] ++
          u8s (T.tctotal % 2 ^ 64) ++ u8s (T.canupdates % 2 ^ 64) ++ List.replicate 24 (.int 0))
        (by simp only [statsBytesG]; rw [show List.replicate 12 (AByte.int 0) = List.replicate 8 (.int 0) ++
              List.replicate 4 (.int 0) from rfl]; simp [bytesOfInt_zero])
        (by simp) (by decide) (by decide) (by decide) true
      show CellsAt _ _ 8 4 true [((0 : Nat) : Int)]
      simpa [wrapInt] using this
  · have hb := blocksG_kill T c S
    have hx : XBlk (memG T c S) (S.blk 0 "nauty_kill_request") 8 (pad 64 []) :=
      ⟨⟨killBlk, hb, rfl, rfl, rfl, .inl (Nat.dvd_refl 8), .inl (Nat.dvd_refl 8), rfl, fun _ => rfl⟩⟩
    refine ⟨hx.live (by decide) (by decide), by decide, _, hb, ?_⟩
    decide
  · exact chainG T c S d
  · have hl : (dispatchBytes S).length = 96 := by
      rw [dispatchBytes, List.length_append, dispatchPtrs_bytes]; rfl
    have hx := xblkG_stBlk T c S (blocksG_special T c S (x := "dispatch") (bs := dispatchBytes S)
      (specialsG_mem T c S))
    have hj : ∀ j (hj : j < 8), ptrCellAt (memG T c S) (S.blk 0 "dispatch") (8 * j) 8 =
        some ((dispatchPtrs S)[j]'(by simp [dispatchPtrs]; omega)) := fun j hj =>
      hx.ptr (by decide) (Nat.dvd_mul_right 8 j) (by rw [hl]; omega) (slice_frs _ _ _)
    refine ⟨hj 0 (by decide), hj 1 (by decide), hj 2 (by decide), hj 3 (by decide), hj 5 (by decide),
      hj 6 (by decide), hj 7 (by decide), .inr ⟨hx.live (by rw [hl]; decide) (by decide), fun i hi => ?_⟩⟩
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton]
    exact (hx.cell (v := 0) (by decide) (by decide) (by decide) (by rw [hl]; decide) (dispatch_slice80 S) false).trans
      (by simp [wrapInt])
  · exact ⟨sintG T c S (specialsG_mem T c S) (by decide), zstatG T c S, zstatG T c S, zstatG T c S, zstatG T c S,
      sintG T c S (specialsG_mem T c S) (by decide), snullG T c S (specialsG_mem T c S),
      snullG T c S (specialsG_mem T c S), snullG T c S (specialsG_mem T c S), snullG T c S (specialsG_mem T c S),
      snullG T c S (specialsG_mem T c S), ⟨0, zstatG T c S⟩, ⟨0, zstatG T c S⟩, ⟨0, zstatG T c S⟩⟩
  · exact tcellsG T c S d
  · intro b hb blk hg
    rw [memG_blocks] at hg
    by_cases h : ∃ q ∈ specialsG T c S, S.blk 0 q.1 = b
    · obtain ⟨q, hq, rfl⟩ := h
      rw [blocksG_special T c S hq] at hg; cases hg; rfl
    · rw [blocksG_other T c S hb h] at hg; cases hg; rfl

/-- info: 'LvccNautyProofs.Top.NonVacuousGen.memOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memOK
/-- info: 'LvccNautyProofs.Top.NonVacuousGen.nautyStateG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nautyStateG

end LvccNautyProofs.Top.NonVacuousGen

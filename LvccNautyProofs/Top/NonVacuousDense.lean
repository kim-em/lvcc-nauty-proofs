/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.DenseTop
import LvccNautyProofs.Top.NonVacuous
import LvccNautyProofs.Top.NonVacuousFns

/-!
# densenauty's call of `nauty()` has a satisfiable precondition (non-vacuity)

A regression guard for `C/DenseTop.lean`: for any link meeting
`NautyLink`, the hypotheses under which densenauty's proof uses
`nauty()`'s statement `NautyCallSpec` hold at once (`callSite`), so
`NautyPre` holds at the call (`callSite_pre`, by `DenseTop.callPre`).

The graph is the empty graph on one vertex (`words 1 = 1`). The entry
memory `mem S` holds, over the link's own resolution `S.blk`:
* every static, constant and `dispatch_graph` block, and every defined
  function's block (`fnPairs`, v17 item 1), each at the block of its name. The names' blocks are
  distinct (`named_nodup`: the kernel checks that their symbols are);
* the statics and `stdout` as 128 zero bytes; the three units' tables
  `bit`, `leftbit`, `bytecount` with their values; `dispatch_graph` with
  its eleven pointers; `nauty_kill_request` zero, at a known address;
* past all of them (`base S`), the seven argument blocks: the graph's one
  zero word, canonio's options (`CanonOpts`), and zero blocks for `lab`,
  `ptn`, `orbits`, `stats` and `canong`.

No block is shared, exposed or dead and no placement constraint is
recorded, so `MemOK` reduces to a placement: block `b` at `4096 * key b`,
with `key` injective on the blocks and every block of at most 4096 bytes.
The call's memory `mem₂ S` is `mem S` with `dnwork` pointing to a fresh
`malloc` block `bw = (mem S).next` of `8000` bytes and `dnwork_sz` 1000.
-/

namespace LvccNautyProofs.Top.NonVacuousDense

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems TrackerTheorems.NautyCanonIO LvccNautyProofs LvccNautyProofs.Spec LvccNautyProofs.Top
  LvccNautyProofs.C.DenseTop LvccNautyProofs.C.NautyCall
open LvccNautyProofs.Top.NonVacuous (mkBlk heapBlk XBlk fr ints4 inj_of_nodup lt_sum_succ length_intTab NoAmbByte
  mkBlk_noAmb noAmb_append noAmb_replicate noAmb_fr blk_ne_amb intTab_noAmb ints4_noAmb flatMap_fr_noAmb amb_of)

/-! ## The names and their blocks -/

/-- The names whose blocks the entry memory holds. -/
def namedPairs : List (Nat × String) := keptPairs ++ fnPairs

/-- The kernel's check: every name resolves to a symbol, and the symbols are distinct. -/
def namedB : Bool :=
  (namedPairs.all fun q => (symOfB q.1 q.2).isSome) && (namedPairs.map fun q => symOfB q.1 q.2).Nodup

theorem namedB_ok : namedB = true := by decide +kernel

variable {L : Linked} (S : NautyLink L)

/-- The names' blocks. -/
def nb : List BlockId := namedPairs.map fun q => S.blk q.1 q.2

/-- **The names' blocks are distinct.** -/
theorem named_nodup : (nb S).Nodup := by
  have hc := namedB_ok
  simp only [namedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hs, hn⟩ := hc
  have hm := syms_map S hs
  rw [← hm] at hn
  exact (List.pairwise_map.1 hn).imp fun h e => h (congrArg _ e)

theorem blk_inj {q q' : Nat × String} (hq : q ∈ namedPairs) (hq' : q' ∈ namedPairs)
    (h : S.blk q.1 q.2 = S.blk q'.1 q'.2) : q = q' :=
  inj_of_nodup (f := fun q : Nat × String => S.blk q.1 q.2) (named_nodup S) q hq q' hq' h

/-- The name of block `b`, if it is a name's block. -/
def nameOf (b : Nat) : Option (Nat × String) := namedPairs.find? fun q => S.blk q.1 q.2 = b

theorem nameOf_blk {q : Nat × String} (hq : q ∈ namedPairs) : nameOf S (S.blk q.1 q.2) = some q := by
  cases h : nameOf S (S.blk q.1 q.2) with
  | none =>
    have := List.find?_eq_none.1 h q hq
    simp at this
  | some q' =>
    have hm := List.mem_of_find?_eq_some h
    have he := List.find?_some h
    simp only [decide_eq_true_eq] at he
    rw [blk_inj S hm hq he]

theorem nameOf_some {b : Nat} {q : Nat × String} (h : nameOf S b = some q) :
    q ∈ namedPairs ∧ S.blk q.1 q.2 = b := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

/-- The first block past every name's. -/
def base : Nat := (nb S).sum + 1

theorem named_lt {q : Nat × String} (hq : q ∈ namedPairs) : S.blk q.1 q.2 < base S :=
  lt_sum_succ (List.mem_map_of_mem (f := fun q : Nat × String => S.blk q.1 q.2) hq)

theorem nameOf_lt {b : Nat} {q : Nat × String} (h : nameOf S b = some q) : b < base S := by
  obtain ⟨hm, he⟩ := nameOf_some S h; rw [← he]; exact named_lt S hm

theorem nameOf_none {b : Nat} (h : base S ≤ b) : nameOf S b = none := by
  cases hq : nameOf S b with
  | none => rfl
  | some q => exact absurd (nameOf_lt S hq) (Nat.not_lt.2 h)

theorem static_named {b : Nat} (hb : b ∈ staticBlocks S) : ∃ q ∈ staticPairs, S.blk q.1 q.2 = b := by
  rw [staticBlocks_eq] at hb; exact List.mem_map.1 hb

theorem const_named {b : Nat} (hb : b ∈ constBlocks S) : ∃ q ∈ constPairs, S.blk q.1 q.2 = b := by
  rw [constBlocks_eq] at hb; exact List.mem_map.1 hb

theorem static_mem {q : Nat × String} (hq : q ∈ staticPairs) : q ∈ namedPairs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hq))

theorem const_mem {q : Nat × String} (hq : q ∈ constPairs) : q ∈ namedPairs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))

theorem dg_mem : (2, "dispatch_graph") ∈ namedPairs :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))

theorem fn_mem {q : Nat × String} (hq : q ∈ fnPairs) : q ∈ namedPairs := List.mem_append_right _ hq

/-- A function's pair is no kept name. -/
theorem fn_not_keptPair {L : Linked} (S : NautyLink L) {q : Nat × String} (hq : q ∈ fnPairs) : q ∉ keptPairs := fun hk => by
  apply fn_not_kept S hq
  unfold keptPairs at hk
  unfold keptBlocks
  rw [staticBlocks_eq, constBlocks_eq]
  rcases List.mem_append.1 hk with hk | hk
  · rcases List.mem_append.1 hk with hk | hk
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hk))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hk))
  · rw [List.mem_singleton] at hk; subst hk
    exact List.mem_append_right _ (List.mem_singleton_self _)

theorem static_lt {b : Nat} (hb : b ∈ staticBlocks S) : b < base S := by
  obtain ⟨q, hq, rfl⟩ := static_named S hb; exact named_lt S (static_mem hq)

theorem const_lt {b : Nat} (hb : b ∈ constBlocks S) : b < base S := by
  obtain ⟨q, hq, rfl⟩ := const_named S hb; exact named_lt S (const_mem hq)

theorem dg_lt : S.blk uNaugraph "dispatch_graph" < base S := named_lt S (q := (2, "dispatch_graph")) dg_mem

/-! ## The blocks -/

/-- What a name's block holds. -/
inductive Tag where
  | fn | bit | lb | cnt | dg | kill | zero
  deriving DecidableEq

def tag (q : Nat × String) : Tag :=
  if q ∉ keptPairs then .fn
  else if q.2 = "bit" then .bit
  else if q.2 = "leftbit" then .lb
  else if q.2 = "bytecount" then .cnt
  else if q = (2, "dispatch_graph") then .dg
  else if q = (0, "nauty_kill_request") then .kill
  else .zero

/-- 128 zero bytes. -/
def zeros : List AByte := List.replicate 128 (.int 0)

/-- A unit's object of `bs`, aligned to 8, not shared. -/
def oBlk (bs : List AByte) : Block := mkBlk bs.length 8 none false .unit bs

/-- `nauty`'s function block. -/
def fnBlk : Block := Top.fnBlock 0 "nauty"

/-- A block's place: `4096 * key`. -/
abbrev slot : Nat := 4096

/-- `nauty_kill_request`'s address: its place. -/
def killAd : Nat := slot * (namedPairs.idxOf (0, "nauty_kill_request") + 1)

theorem killAd_eq : killAd = slot * (namedPairs.idxOf (0, "nauty_kill_request") + 1) := rfl

/-- `nauty_kill_request`: zero, at `killAd`, not shared. -/
def killBlk : Block := mkBlk 128 8 (some killAd) false .unit zeros

/-- A pointer to naugraph's function `f`. -/
def fp (f : String) : Ptr := .blk (S.blk uNaugraph f) 0 .whole

/-- `dispatch_graph`'s pointers. -/
def dgPtrs : List Ptr :=
  ["isautom", "testcanlab", "updatecan", "refine", "refine1", "cheapautom", "targetcell", "naugraph_freedyn",
    "naugraph_check"].map (fp S)

def dgBytes : List AByte := (dgPtrs S).flatMap fr ++ List.replicate 56 (.int 0)

/-- A name's block. -/
def namedBlk (q : Nat × String) : Block :=
  match tag q with
  | .fn => Top.fnBlock q.1 q.2
  | .bit => oBlk bitBytes
  | .lb => oBlk leftBytes
  | .cnt => oBlk countBytes
  | .dg => oBlk (dgBytes S)
  | .kill => killBlk
  | .zero => oBlk zeros

/-- canonio's options (`CanonOpts`): 128 bytes. -/
def optsBytes : List AByte :=
  ints4 [1, 0, 0, 0, 1, 0, 78, 0] ++ List.replicate 56 (.int 0) ++ ints4 [100, 0, 1, 0] ++
    fr (.blk (S.blk uNaugraph "dispatch_graph") 0 .whole) ++ List.replicate 16 (.int 0)

/-- The argument blocks, `base S + k`: `g`, `lab`, `ptn`, `orbits`, `options`, `stats`, `canong`. -/
def argBlk (k : Nat) : Block := if k = 4 then oBlk (optsBytes S) else oBlk zeros

/-- **The blocks.** -/
def blocks (b : Nat) : Option Block :=
  match nameOf S b with
  | some q => some (namedBlk S q)
  | none => if base S ≤ b ∧ b < base S + 7 then some (argBlk S (b - base S)) else none

/-- **The entry memory.** -/
def mem : Mem := { Mem.empty with blocks := blocks S, next := base S + 7 }

theorem blocks_named {q : Nat × String} (hq : q ∈ namedPairs) : (mem S).blocks (S.blk q.1 q.2) = some (namedBlk S q) := by
  show blocks S _ = _
  simp only [blocks, nameOf_blk S hq]

theorem blocks_arg {k : Nat} (hk : k < 7) : (mem S).blocks (base S + k) = some (argBlk S k) := by
  show blocks S _ = _
  simp only [blocks, nameOf_none S (Nat.le_add_right _ _), Nat.le_add_right, true_and, Nat.add_lt_add_iff_left, hk,
    ↓reduceIte, Nat.add_sub_cancel_left]

theorem blocks_cases {b : Nat} {blk : Block} (h : (mem S).blocks b = some blk) :
    (∃ q, nameOf S b = some q ∧ blk = namedBlk S q) ∨ (base S ≤ b ∧ b < base S + 7 ∧ blk = argBlk S (b - base S)) := by
  change blocks S b = some blk at h
  unfold blocks at h
  split at h
  · next q hq => exact .inl ⟨q, hq, (Option.some.inj h).symm⟩
  · split at h
    · next hb => exact .inr ⟨hb.1, hb.2, (Option.some.inj h).symm⟩
    · cases h

theorem len_opts : (optsBytes S).length = 128 := by simp [optsBytes, ints4, bytesOfInt, fr]
theorem len_dg : (dgBytes S).length = 128 := by simp [dgBytes, dgPtrs, fr]
theorem len_zeros : zeros.length = 128 := List.length_replicate
theorem len_bit : bitBytes.length = 512 := by rw [bitBytes, length_intTab]
theorem len_left : leftBytes.length = 1024 := by rw [leftBytes, length_intTab]
theorem len_count : countBytes.length = 1024 := by rw [countBytes, length_intTab]

/-- The flags of an `oBlk`. -/
theorem oBlk_flags {bs : List AByte} (h : bs.length ≤ slot) :
    (oBlk bs).shared = false ∧ (oBlk bs).exposed = false ∧ (oBlk bs).died = none ∧ (oBlk bs).alive = true ∧
      (oBlk bs).size ≤ slot ∧ ((oBlk bs).align = 1 ∨ (oBlk bs).align = 8) ∧ (oBlk bs).addr = none :=
  ⟨rfl, rfl, rfl, rfl, h, .inr rfl, rfl⟩

/-- Every block's flags. -/
theorem blk_flags {b : Nat} {blk : Block} (h : (mem S).blocks b = some blk) :
    blk.shared = false ∧ blk.exposed = false ∧ blk.died = none ∧ blk.alive = true ∧ blk.size ≤ slot ∧
      (blk.align = 1 ∨ blk.align = 8) ∧ (blk.addr = none ∨ (blk.addr = some killAd ∧ ∃ q, nameOf S b = some q ∧ tag q = .kill)) := by
  have lift : ∀ (bs : List AByte), bs.length ≤ slot → (oBlk bs).shared = false ∧ (oBlk bs).exposed = false ∧
      (oBlk bs).died = none ∧ (oBlk bs).alive = true ∧ (oBlk bs).size ≤ slot ∧
      ((oBlk bs).align = 1 ∨ (oBlk bs).align = 8) ∧ ((oBlk bs).addr = none ∨ ((oBlk bs).addr = some killAd ∧
        ∃ q, nameOf S b = some q ∧ tag q = .kill)) := fun bs hl => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := oBlk_flags hl
    exact ⟨a1, a2, a3, a4, a5, a6, .inl a7⟩
  rcases blocks_cases S h with ⟨q, hq, he⟩ | ⟨-, -, he⟩
  · subst he
    unfold namedBlk
    split
    · exact ⟨rfl, rfl, rfl, rfl, show 1 ≤ 4096 by decide, .inr rfl, .inl rfl⟩
    · exact lift bitBytes (by rw [len_bit]; decide)
    · exact lift leftBytes (by rw [len_left]; decide)
    · exact lift countBytes (by rw [len_count]; decide)
    · exact lift (dgBytes S) (by rw [len_dg]; decide)
    · next ht => exact ⟨rfl, rfl, rfl, rfl, by decide, .inr rfl, .inr ⟨rfl, q, hq, ht⟩⟩
    · exact lift zeros (by rw [len_zeros]; decide)
  · by_cases hk : b - base S = 4
    · rw [he, argBlk, ite_eq_left hk]; exact lift (optsBytes S) (by rw [len_opts]; decide)
    · rw [he, argBlk, ite_eq_right hk]; exact lift zeros (by rw [len_zeros]; decide)

/-! ## `MemOK` -/

/-- A block's key: its name's index, or past all of them, its argument's. -/
def key (b : Nat) : Nat :=
  match nameOf S b with
  | some q => namedPairs.idxOf q + 1
  | none => namedPairs.length + 1 + (b - base S)

/-- The placement. -/
def pl (b : Nat) : Nat := slot * key S b

theorem tag_kill {q : Nat × String} (h : tag q = .kill) : q = (0, "nauty_kill_request") := by
  unfold tag at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · assumption
  · cases h

theorem key_none {b : Nat} (h : nameOf S b = none) : key S b = namedPairs.length + 1 + (b - base S) := by
  simp only [key, h]

theorem key_pos (b : Nat) : 0 < key S b := by
  unfold key; split <;> omega

theorem key_named {b : Nat} {q : Nat × String} (h : nameOf S b = some q) : key S b = namedPairs.idxOf q + 1 := by
  simp only [key, h]

theorem key_le {b : Nat} {q : Nat × String} (h : nameOf S b = some q) : key S b ≤ namedPairs.length := by
  rw [key_named S h]; exact List.idxOf_lt_length_of_mem (nameOf_some S h).1

theorem key_inj {b b' : Nat} {blk blk' : Block} (hb : (mem S).blocks b = some blk)
    (hb' : (mem S).blocks b' = some blk') (h : key S b = key S b') : b = b' := by
  cases hq : nameOf S b with
  | some q =>
    cases hq' : nameOf S b' with
    | some q' =>
      rw [key_named S hq, key_named S hq'] at h
      have hm := (nameOf_some S hq).1
      have hm' := (nameOf_some S hq').1
      have e : q = q' := by
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm')
        have : namedPairs.idxOf q = namedPairs.idxOf q' := by omega
        simp only [this] at h1
        exact h1.symm.trans h2
      rw [← (nameOf_some S hq).2, ← (nameOf_some S hq').2, e]
    | none =>
      have := key_le S hq
      rw [key_none S hq'] at h
      omega
  | none =>
    cases hq' : nameOf S b' with
    | some q' =>
      have := key_le S hq'
      rw [key_none S hq] at h
      omega
    | none =>
      rw [key_none S hq, key_none S hq'] at h
      rcases blocks_cases S hb with ⟨q, e, -⟩ | ⟨h1, -, -⟩
      · rw [hq] at e; cases e
      rcases blocks_cases S hb' with ⟨q, e, -⟩ | ⟨h2, -, -⟩
      · rw [hq'] at e; cases e
      omega

theorem key_lt (b : Nat) {blk : Block} (hb : (mem S).blocks b = some blk) : key S b ≤ namedPairs.length + 8 := by
  cases hq : nameOf S b with
  | some q => have := key_le S hq; omega
  | none =>
    rw [key_none S hq]
    rcases blocks_cases S hb with ⟨q, e, -⟩ | ⟨-, h2, -⟩
    · rw [hq] at e; cases e
    omega

theorem consistent : Consistent (mem S) (pl S) := by
  have hslot : slot = 4096 := rfl
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by cases hc⟩
  · obtain ⟨-, -, -, -, hsz, hal, had⟩ := blk_flags S hb
    have hk := key_pos S b
    have hkl := key_lt S b hb
    have hlen : namedPairs.length + 8 ≤ 200 := by decide +kernel
    have hka : killAd + slot ≤ addrBound := by decide +kernel
    have hpl : ∀ a, blk.addr = some a → pl S b = a := by
      intro a ha
      rcases had with h | ⟨h, q, hq, ht⟩
      · rw [h] at ha; cases ha
      · rw [h] at ha; have e := Option.some.inj ha; subst e
        rw [pl, key_named S hq, tag_kill ht, killAd_eq]
    refine ⟨?_, ?_, ?_, hpl⟩
    · rcases hal with h | h <;> rw [h, pl]
      · exact Nat.mod_one _
      · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide) (Nat.dvd_mul_right slot _))
    · unfold pl; have : 0 < slot := by decide
      exact Nat.mul_pos this hk
    · refine ⟨by rcases hal with h | h <;> omega, by unfold addrBound; rcases hal with h | h <;> omega,
        fun a ha => ?_⟩
      rcases had with h | ⟨h, -⟩
      · rw [h] at ha; cases ha
      · rw [h] at ha; have e := Option.some.inj ha; subst e; unfold addrBound at hka ⊢; omega
  · have hsz := (blk_flags S hb).2.2.2.2.1
    have hsz' := (blk_flags S hb').2.2.2.2.1
    have hk : key S b ≠ key S b' := fun e => hne (key_inj S hb hb' e)
    unfold pl
    rcases Nat.lt_or_gt_of_ne hk with h | h
    · left
      have := Nat.mul_le_mul_left slot (show key S b + 1 ≤ key S b' from h)
      rw [Nat.mul_add] at this; omega
    · right
      have := Nat.mul_le_mul_left slot (show key S b' + 1 ≤ key S b from h)
      rw [Nat.mul_add] at this; omega

theorem oBlk_noAmb {bs : List AByte} (h : ∀ x ∈ bs, NoAmbByte x) (i : Nat) : NoAmbByte ((oBlk bs).contents i) :=
  mkBlk_noAmb h i

theorem zeros_noAmb : ∀ x ∈ zeros, NoAmbByte x := noAmb_replicate _ 0

theorem dgBytes_noAmb : ∀ x ∈ dgBytes S, NoAmbByte x :=
  noAmb_append (flatMap_fr_noAmb fun p hp => by
    simp only [dgPtrs, List.mem_map] at hp
    obtain ⟨_, -, rfl⟩ := hp
    exact blk_ne_amb _ _ _) (noAmb_replicate _ 0)

theorem optsBytes_noAmb : ∀ x ∈ optsBytes S, NoAmbByte x :=
  noAmb_append (noAmb_append (noAmb_append (noAmb_append (ints4_noAmb _) (noAmb_replicate _ 0)) (ints4_noAmb _))
    (noAmb_fr (blk_ne_amb _ _ _))) (noAmb_replicate _ 0)

theorem namedBlk_noAmb (q : Nat × String) (i : Nat) : NoAmbByte ((namedBlk S q).contents i) := by
  unfold namedBlk
  split
  · exact fun _ _ _ _ _ h => by cases h
  · exact oBlk_noAmb (intTab_noAmb _ _ _) i
  · exact oBlk_noAmb (intTab_noAmb _ _ _) i
  · exact oBlk_noAmb (intTab_noAmb _ _ _) i
  · exact oBlk_noAmb (dgBytes_noAmb S) i
  · exact mkBlk_noAmb zeros_noAmb i
  · exact oBlk_noAmb zeros_noAmb i

theorem blocks_noAmb {b : BlockId} {blk : Block} (h : (mem S).blocks b = some blk) (i : Nat) :
    NoAmbByte (blk.contents i) := by
  change blocks S b = some blk at h
  unfold blocks at h
  split at h
  · rw [← Option.some.inj h]; exact namedBlk_noAmb S _ i
  · split at h
    · rw [← Option.some.inj h]
      unfold argBlk
      split
      · exact oBlk_noAmb (optsBytes_noAmb S) i
      · exact oBlk_noAmb zeros_noAmb i
    · cases h

theorem memOK : MemOK (mem S) where
  minv := ⟨fun (b : Nat) hb => by
      show blocks S b = none
      have hb' : base S + 7 ≤ b := hb
      have : ¬ (base S ≤ b ∧ b < base S + 7) := by omega
      simp only [blocks, nameOf_none S (show base S ≤ b by omega), this, ↓reduceIte],
    fun b blk hb _ => (blk_flags S hb).2.2.1, ⟨pl S, consistent S⟩⟩
  clocked := fun b blk d hb hd => by rw [(blk_flags S hb).2.2.1] at hd; cases hd
  cons := fun c hc => by cases hc
  exposed := fun b blk hb he => by rw [(blk_flags S hb).2.1] at he; cases he
  words := fun b blk _ _ hb hs => by rw [(blk_flags S hb).1] at hs; cases hs
  frags := fun b blk _ _ _ hb _ hs => by rw [(blk_flags S hb).1] at hs; cases hs
  ambFresh := (amb_of rfl (fun _ => rfl) rfl fun _ _ h => blocks_noAmb S h).1
  ambAdj := (amb_of rfl (fun _ => rfl) rfl fun _ _ h => blocks_noAmb S h).2

/-! ## The cells -/

theorem nb_zero {q : Nat × String} (h : tag q = .zero) : namedBlk S q = oBlk zeros := by simp only [namedBlk, h]
theorem nb_bit {q : Nat × String} (h : tag q = .bit) : namedBlk S q = oBlk bitBytes := by simp only [namedBlk, h]
theorem nb_lb {q : Nat × String} (h : tag q = .lb) : namedBlk S q = oBlk leftBytes := by simp only [namedBlk, h]
theorem nb_cnt {q : Nat × String} (h : tag q = .cnt) : namedBlk S q = oBlk countBytes := by simp only [namedBlk, h]
theorem nb_dg {q : Nat × String} (h : tag q = .dg) : namedBlk S q = oBlk (dgBytes S) := by simp only [namedBlk, h]
theorem nb_kill {q : Nat × String} (h : tag q = .kill) : namedBlk S q = killBlk := by simp only [namedBlk, h]
theorem nb_fn {q : Nat × String} (h : tag q = .fn) : namedBlk S q = Top.fnBlock q.1 q.2 := by simp only [namedBlk, h]

theorem static_tag : ∀ q ∈ staticPairs, tag q = .zero := by decide

/-- A static's block: 128 zero bytes. -/
theorem blocks_static {q : Nat × String} (hq : q ∈ staticPairs) :
    (mem S).blocks (S.blk q.1 q.2) = some (oBlk zeros) := by
  rw [blocks_named S (static_mem hq), nb_zero S (static_tag q hq)]

theorem xoM {M : Mem} {b : Nat} {bs : List AByte} (h : M.blocks b = some (oBlk bs)) : XBlk M b 8 bs :=
  ⟨⟨_, h, rfl, rfl, rfl, .inl (Nat.dvd_refl 8), .inl (Nat.dvd_refl 8), rfl, fun _ => rfl⟩⟩

theorem xo {b : Nat} {bs : List AByte} (h : (mem S).blocks b = some (oBlk bs)) : XBlk (mem S) b 8 bs := xoM h

theorem wrap0 (s : Bool) (w : Nat) : wrapInt s w 0 = 0 := by
  cases s <;> simp [wrapInt]

/-- **A zero cell** of an all-zero block. -/
theorem zcell {b : Nat} (h : (mem S).blocks b = some (oBlk zeros)) {off w : Nat} (hw : 0 < w) (h8 : w ∣ 8)
    (hoff : w ∣ off) (hn : off + w ≤ 128) (s : Bool) : CellsAt (mem S) b off w s [0] := by
  have hx := xo S h
  refine ⟨hx.live (by rw [len_zeros]; simpa using hn) h8, fun i hi => ?_⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton]
  rw [hx.cell (v := 0) hw h8 hoff (by rw [len_zeros]; exact hn) (slice_zeros hn) s, wrap0]

theorem szero {q : Nat × String} (hq : q ∈ staticPairs) (w : Nat) (hw : 0 < w) (h8 : w ∣ 8) (s : Bool) :
    CellsAt (mem S) (S.blk q.1 q.2) 0 w s [0] :=
  zcell S (blocks_static S hq) hw h8 (Nat.dvd_zero w) (by have := Nat.le_of_dvd (by decide) h8; omega) s

theorem sint {u : Nat} {x : String} (hq : (u, x) ∈ staticPairs) : IntAt (mem S) (S.blk u x) 0 0 :=
  szero S (q := (u, x)) hq 4 (by decide) (by decide) true

theorem sulong {u : Nat} {x : String} (hq : (u, x) ∈ staticPairs) : ULongAt (mem S) (S.blk u x) 0 0 :=
  szero S (q := (u, x)) hq 8 (by decide) (by decide) false

theorem snull {u : Nat} {x : String} (hq : (u, x) ∈ staticPairs) : NullAt (mem S) (S.blk u x) 0 :=
  .inr (szero S (q := (u, x)) hq 8 (by decide) (by decide) false)

theorem oBlk_writable {b : Nat} {bs : List AByte} (h : (mem S).blocks b = some (oBlk bs)) : WritableAt (mem S) b :=
  fun blk hb => by rw [h] at hb; cases hb; exact ⟨rfl, rfl, rfl⟩

/-- The tables' names. -/
theorem tables_named : ∀ u, u < 3 → ((u, "bit") ∈ namedPairs ∧ tag (u, "bit") = .bit) ∧
    ((u, "leftbit") ∈ namedPairs ∧ tag (u, "leftbit") = .lb) ∧
    ((u, "bytecount") ∈ namedPairs ∧ tag (u, "bytecount") = .cnt) := by decide

theorem namedBlk_pos (q : Nat × String) : 0 < (namedBlk S q).size := by
  unfold namedBlk
  split
  · exact Nat.one_pos
  · show 0 < bitBytes.length; rw [len_bit]; decide
  · show 0 < leftBytes.length; rw [len_left]; decide
  · show 0 < countBytes.length; rw [len_count]; decide
  · show 0 < (dgBytes S).length; rw [len_dg]; decide
  · decide
  · show 0 < zeros.length; rw [len_zeros]; decide

theorem allTables : AllTables S (mem S) := by
  refine ⟨fun u hu => ⟨?_, ?_, ?_⟩, fun b hb => Nat.lt_of_lt_of_le (const_lt S hb) (Nat.le_add_right _ _),
    fun b hb => ?_, fnBlocks_of S fun q hq => ?_⟩
  rotate_right 2
  · obtain ⟨q, hq, rfl⟩ := const_named S hb
    have hg := blocks_named S (const_mem hq)
    exact ⟨_, hg, (blk_flags S hg).2.2.2.1, namedBlk_pos S q⟩
  · rw [blocks_named S (fn_mem hq), nb_fn S (by unfold tag; exact if_pos (fn_not_keptPair S hq))]
  · obtain ⟨hm, ht⟩ := (tables_named u hu).1
    have hx := xo S ((blocks_named S hm).trans (by rw [nb_bit S ht]))
    refine ⟨by obtain ⟨blk, hg, ha, ho, hs, -⟩ := hx.ex; exact ⟨blk, hg, ha, ho, by rw [hs, len_bit]; decide⟩, fun i hi => ?_⟩
    rw [hx.cell (by decide) (Nat.dvd_refl _) ⟨i, rfl⟩ (by rw [len_bit]; omega) (slice_intTab hi) false]
    have : 2 ^ (63 - i) < 2 ^ (8 * 8) := Nat.pow_lt_pow_right (by decide) (by omega)
    exact congrArg some (by exact_mod_cast wrapInt_unsigned this)
  · obtain ⟨hm, ht⟩ := (tables_named u hu).2.1
    have hx := xo S ((blocks_named S hm).trans (by rw [nb_lb S ht]))
    refine ⟨?_, fun j hj => ?_⟩
    · obtain ⟨blk, hg, ha, ho, hs, hal, -⟩ := hx.ex
      exact ⟨blk, hg, ⟨ha, ho, Nat.zero_le _, NonVacuous.blkAligned_dvd hal (by decide)⟩,
        by rw [hs, len_left]; exact Nat.le_refl _⟩
    · rw [hx.cell (by decide) (by decide) ⟨j, rfl⟩ (by rw [len_left]; omega) (slice_intTab hj) true]
      exact congrArg some (wrap4 (lbN_le j hj))
  · obtain ⟨hm, ht⟩ := (tables_named u hu).2.2
    have hx := xo S ((blocks_named S hm).trans (by rw [nb_cnt S ht]))
    refine ⟨by obtain ⟨blk, hg, ha, ho, hs, -⟩ := hx.ex; exact ⟨blk, hg, ha, ho, by rw [hs, len_count]; decide⟩, fun j hj => ?_⟩
    rw [hx.cell (by decide) (by decide) ⟨j, rfl⟩ (by rw [len_count]; omega) (slice_intTab hj) true]
    exact congrArg some (wrap4 (popc8_le j))

/-! ## The statics -/

theorem kill_named : (0, "nauty_kill_request") ∈ namedPairs ∧ tag (0, "nauty_kill_request") = .kill :=
  ⟨const_mem (by decide), by decide⟩
theorem dg_named : (2, "dispatch_graph") ∈ namedPairs ∧ tag (2, "dispatch_graph") = .dg := ⟨dg_mem, by decide⟩
theorem fn_named : (0, "nauty") ∈ namedPairs ∧ tag (0, "nauty") = .fn := by decide +kernel

theorem blocks_kill : (mem S).blocks (S.blk uNauty "nauty_kill_request") = some killBlk :=
  (blocks_named S kill_named.1).trans (by rw [nb_kill S kill_named.2])

theorem blocks_dg : (mem S).blocks (S.blk uNaugraph "dispatch_graph") = some (oBlk (dgBytes S)) :=
  (blocks_named S dg_named.1).trans (by rw [nb_dg S dg_named.2])

theorem blocks_fn : (mem S).blocks (S.blk uNauty "nauty") = some fnBlk :=
  (blocks_named S fn_named.1).trans (by rw [nb_fn S fn_named.2]; rfl)

theorem dg_ptr {j : Nat} (hj : j < 9) {f : String} (hf : (dgPtrs S)[j]'(by simp [dgPtrs]; omega) = fp S f) :
    PtrAt (mem S) (S.blk uNaugraph "dispatch_graph") (8 * j) (fp S f) := by
  have hx := xo S (blocks_dg S)
  have hl : (dgPtrs S).length = 9 := by simp [dgPtrs]
  rw [← hf]
  exact hx.ptr (by decide) (Nat.dvd_mul_right 8 j) (by rw [len_dg]; omega) (NonVacuous.slice_frs _ _ (by omega))

theorem dg_null {off : Nat} (h1 : 72 ≤ off) (h8 : 8 ∣ off) (h2 : off + 8 ≤ 128) :
    NullAt (mem S) (S.blk uNaugraph "dispatch_graph") off := by
  have hx := xo S (blocks_dg S)
  refine .inr ⟨hx.live (by rw [len_dg]; simpa using h2) (Nat.dvd_refl _), fun i hi => ?_⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton]
  have hs : slice (dgBytes S) off 8 = (bytesOfInt 8 0).map .int := by
    rw [bytesOfInt_zero]
    apply List.ext_getElem (by simp [slice])
    intro i hi _
    simp only [slice, List.length_map, List.length_range] at hi
    have hl : ((dgPtrs S).flatMap fr).length = 72 := by simp [dgPtrs, fr]
    simp only [slice, List.getElem_map, List.getElem_range, List.getElem_replicate, dgBytes,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), hl, List.getElem?_replicate]
    simp only [show off + i - 72 < 56 by omega, ↓reduceIte, Option.getD_some]
  rw [hx.cell (v := 0) (by decide) (Nat.dvd_refl _) h8 (by rw [len_dg]; exact h2) hs false, wrap0]

theorem dispatchGraph : DispatchGraphAt S (mem S) (S.blk uNaugraph "dispatch_graph") :=
  ⟨dg_ptr S (j := 0) (by decide) rfl, dg_ptr S (j := 1) (by decide) rfl, dg_ptr S (j := 2) (by decide) rfl,
    dg_ptr S (j := 3) (by decide) rfl, dg_ptr S (j := 4) (by decide) rfl, dg_ptr S (j := 5) (by decide) rfl,
    dg_ptr S (j := 6) (by decide) rfl, dg_ptr S (j := 7) (by decide) rfl, dg_ptr S (j := 8) (by decide) rfl,
    dg_null S (by decide) (by decide) (by decide), dg_null S (by decide) (by decide) (by decide)⟩

theorem names_sz : ∀ a ∈ nautyDyns, (uNauty, a ++ "_sz") ∈ staticPairs := by decide
theorem names_search : ∀ v ∈ ["samerows", "comp_canon", "eqlev_first", "gca_first", "gca_canon", "canonlevel",
    "allsamelevel", "cosetindex", "stabvertex"], (uNauty, v) ∈ staticPairs := by decide
theorem names_ints : ∀ v ∈ entryInts, (uNauty, v) ∈ staticPairs := by decide
theorem names_ulongs : ∀ v ∈ entryULongs, (uNauty, v) ∈ staticPairs := by decide
theorem names_ptrs : ∀ v ∈ entryPtrs, (uNauty, v) ∈ staticPairs := by decide

theorem startStatics (n : Nat) : StartStatics S (mem S) n where
  nautySz a ha := sulong S (names_sz a ha)
  dyns := by
    refine ⟨fun e he => ?_, dynBlocks_none_nodup S n⟩
    simp only [dynTable, Dyns.none, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨⟨sulong S (u := 1) (x := "workperm_sz") (by decide), snull S (u := 1) (x := "workperm") (by decide)⟩,
        fun b _ blk hg => (blk_flags S hg).1, fun _ _ h => by cases h⟩
    · exact ⟨⟨sulong S (u := 2) (x := "workperm_sz") (by decide), snull S (u := 2) (x := "workperm") (by decide)⟩,
        fun b _ blk hg => (blk_flags S hg).1, fun _ _ h => by cases h⟩
    · exact ⟨⟨sulong S (u := 2) (x := "workset_sz") (by decide), snull S (u := 2) (x := "workset") (by decide)⟩,
        fun b _ blk hg => (blk_flags S hg).1, fun _ _ h => by cases h⟩
    · exact ⟨⟨sulong S (u := 2) (x := "bucket_sz") (by decide), snull S (u := 2) (x := "bucket") (by decide)⟩,
        fun b _ blk hg => (blk_flags S hg).1, fun _ _ h => by cases h⟩
  dnwork := sulong S (by decide)
  kill := by
    have hx : XBlk (mem S) (S.blk uNauty "nauty_kill_request") 8 zeros :=
      ⟨⟨_, blocks_kill S, rfl, rfl, rfl, .inl (Nat.dvd_refl 8), .inl (Nat.dvd_refl 8), rfl, fun _ => rfl⟩⟩
    exact ⟨hx.live (by rw [len_zeros]; decide) (by decide), Nat.dvd_zero 4, _, blocks_kill S, rfl⟩
  killAddr blk hb := by rw [blocks_kill] at hb; cases hb; exact ⟨_, rfl⟩
  tcnode0 := snull S (by decide)
  tcnode0Live := (xo S (blocks_static S (q := (uNauty, "tcnode0")) (by decide))).live
    (by rw [len_zeros]; decide) (by decide)
  allocM := sint S (by decide)
  dispatch := dispatchGraph S
  searchInts v hv := sint S (names_search v hv)
  entryInts v hv := sint S (names_ints v hv)
  entryULongs v hv := sulong S (names_ulongs v hv)
  entryPtrs v hv := snull S (names_ptrs v hv)
  dispatch88 := (xo S (blocks_static S (q := (uNauty, "dispatch")) (by decide))).live
    (by rw [len_zeros]; decide) (Nat.dvd_refl _)
  unshared b hb blk hg := (blk_flags S hg).1
  writable b hb := by
    obtain ⟨q, hq, rfl⟩ := static_named S hb
    exact oBlk_writable S (blocks_static S hq)

/-! ## The arguments -/

/-- **The graph**: one vertex, no edge. -/
def G1 : Graphs.Graph 1 := ⟨fun _ _ => false, fun _ _ => rfl, fun _ => rfl⟩

theorem words1 : Graphs.words 1 = 1 := rfl

theorem row_G1 : ∀ i : Fin 1, row G1 i = [0] := by decide

theorem blocks_opts : (mem S).blocks (base S + 4) = some (oBlk (optsBytes S)) := blocks_arg S (k := 4) (by decide)

theorem blocks_zarg {k : Nat} (hk : k < 7) (h4 : k ≠ 4) : (mem S).blocks (base S + k) = some (oBlk zeros) := by
  rw [blocks_arg S hk, argBlk, ite_eq_right h4]

theorem zlive {k : Nat} (hk : k < 7) (h4 : k ≠ 4) {sz al : Nat} (hsz : sz ≤ 128) (hal : al ∣ 8) :
    LiveAt (mem S) (base S + k) sz al :=
  (xo S (blocks_zarg S hk h4)).live (by rw [len_zeros]; exact hsz) hal

theorem oint {off : Nat} {v : Int} (h4 : 4 ∣ off) (hn : off + 4 ≤ 128)
    (hs : slice (optsBytes S) off 4 = (bytesOfInt 4 v).map .int) (hw : wrapInt true 4 v = v) :
    IntAt (mem S) (base S + 4) off v := by
  have hx := xo S (blocks_opts S)
  refine ⟨hx.live (by rw [len_opts]; simpa using hn) (by decide), fun i hi => ?_⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton]
  rw [hx.cell (by decide) (by decide) h4 (by rw [len_opts]; exact hn) hs true, hw]

theorem onull {off : Nat} (h8 : 8 ∣ off) (hn : off + 8 ≤ 128)
    (hs : slice (optsBytes S) off 8 = (bytesOfInt 8 0).map .int) : NullAt (mem S) (base S + 4) off := by
  have hx := xo S (blocks_opts S)
  refine .inr ⟨hx.live (by rw [len_opts]; simpa using hn) (by decide), fun i hi => ?_⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton]
  rw [hx.cell (by decide) (by decide) h8 (by rw [len_opts]; exact hn) hs false, wrap0]

/-- **canonio's options**, at `base S + 4`. -/
theorem canonOpts : CanonOpts S (mem S) (base S + 4) := by
  have hx := xo S (blocks_opts S)
  refine ⟨hx.live (by rw [len_opts]; exact Nat.le_refl _) (by decide), oint S (by decide) (by decide) rfl (by decide),
    oint S (by decide) (by decide) rfl (by decide), oint S (by decide) (by decide) rfl (by decide),
    oint S (by decide) (by decide) rfl (by decide), oint S (by decide) (by decide) rfl (by decide),
    oint S (by decide) (by decide) rfl (by decide), oint S (by decide) (by decide) rfl (by decide),
    onull S (by decide) (by decide) rfl, onull S (by decide) (by decide) rfl, onull S (by decide) (by decide) rfl,
    onull S (by decide) (by decide) rfl, onull S (by decide) (by decide) rfl, onull S (by decide) (by decide) rfl,
    onull S (by decide) (by decide) rfl, oint S (by decide) (by decide) rfl (by decide),
    oint S (by decide) (by decide) rfl (by decide), oint S (by decide) (by decide) rfl (by decide),
    oint S (by decide) (by decide) rfl (by decide),
    hx.ptr (by decide) (by decide) (by rw [len_opts]; decide) rfl, oint S (by decide) (by decide) rfl (by decide),
    onull S (by decide) (by decide) rfl⟩

theorem ne_of_lt_base {x : Nat} (hx : x < base S) (k : Nat) : base S + k ≠ x := by omega

theorem arg_apart {k : Nat} :
    base S + k ∉ staticBlocks S ∧ base S + k ∉ constBlocks S ∧ base S + k ≠ S.blk uNaugraph "dispatch_graph" ∧
      base S + k ∉ dynBlocks S 0 Dyns.none := by
  refine ⟨fun h => ne_of_lt_base S (static_lt S h) k rfl, fun h => ne_of_lt_base S (const_lt S h) k rfl,
    ne_of_lt_base S (dg_lt S) k, fun h => ne_of_lt_base S (static_lt S (dyn_static (NL := S) 0 _ h)) k rfl⟩

theorem arg_writable {k : Nat} (hk : k < 7) : WritableAt (mem S) (base S + k) := by
  by_cases h4 : k = 4
  · subst h4; exact oBlk_writable S (blocks_opts S)
  · exact oBlk_writable S (blocks_zarg S hk h4)

/-- **densenauty's precondition** at `mem S`, for the empty graph on one vertex. -/
theorem dPre : DPre S 1 G1 (base S) (base S + 1) (base S + 2) (base S + 3) (base S + 4) (base S + 5) (base S + 6)
    (mem S) where
  ok := memOK S
  tables := allTables S
  n1 := Nat.le_refl 1
  nMax := by decide
  rows i := by
    have hi : i.val = 0 := by omega
    rw [row_G1 i, hi, Nat.mul_zero]
    exact zcell S (by simpa using blocks_zarg S (k := 0) (by decide) (by decide)) (by decide) (Nat.dvd_refl 8)
      (Nat.dvd_zero 8) (by decide) false
  statics := startStatics S 1
  apart := by
    refine ⟨?_, fun b hb => ?_⟩
    · have : [base S, base S + 1, base S + 2, base S + 3, base S + 4, base S + 5, base S + 6].Nodup := by simp
      exact this
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using arg_apart S (k := 0)
      all_goals exact arg_apart S
  opts := canonOpts S
  lab := zlive S (k := 1) (by decide) (by decide) (by decide) (by decide)
  ptn := zlive S (k := 2) (by decide) (by decide) (by decide) (by decide)
  orbits := zlive S (k := 3) (by decide) (by decide) (by decide) (by decide)
  stats := zlive S (k := 5) (by decide) (by decide) (by decide) (by decide)
  canong := zlive S (k := 6) (by decide) (by decide) (by decide) (by decide)
  writes := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨arg_writable S (by decide), (arg_apart S).2.1⟩
  statsUnshared blk hb := (blk_flags S hb).1
  keptLt b hb := by
    have : b < base S := by
      simp only [keptB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with (h | h) | h
      · exact static_lt S h
      · exact const_lt S h
      · rw [h]; exact dg_lt S
    exact Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)

theorem fnBlock : VCG.FnBlock (mem S) (S.blk uNauty "nauty") uNauty "nauty" := ⟨fnBlk, blocks_fn S, rfl, rfl⟩

/-! ## The call's memory -/

/-- The workspace's block: the first past the entry memory's. -/
def bw : Nat := base S + 7

/-- `dnwork`, pointing to `bw`. -/
def dnwBlk : Block := oBlk (fr (.blk (bw S) 0 .whole) ++ List.replicate 120 (.int 0))

/-- `dnwork_sz`, 1000. -/
def dnwSzBlk : Block := oBlk ((bytesOfInt 8 1000).map .int ++ List.replicate 120 (.int 0))

/-- The workspace: `malloc`'s block of `1000` words, revealed at a 16-aligned address. -/
def bwBlk : Block := heapBlk 8000 (2 ^ 40) []

/-- **The call's memory**: `DYNALLOC1`'s. -/
def mem₂ : Mem :=
  { mem S with
    blocks := fun x => if x = dnwB S then some (dnwBlk S) else if x = dnwSzB S then some dnwSzBlk
      else if x = bw S then some bwBlk else (mem S).blocks x
    next := base S + 8 }

theorem dnw_ne : dnwB S ≠ dnwSzB S := fun e => by
  have := blk_inj S (q := (2, "dnwork")) (q' := (2, "dnwork_sz")) (by decide) (by decide) e
  cases this

theorem dnw_lt : dnwB S < base S := named_lt S (q := (2, "dnwork")) (by decide)
theorem dnwSz_lt : dnwSzB S < base S := named_lt S (q := (2, "dnwork_sz")) (by decide)

theorem m2_dnw : (mem₂ S).blocks (dnwB S) = some (dnwBlk S) := by simp [mem₂]

theorem m2_dnwSz : (mem₂ S).blocks (dnwSzB S) = some dnwSzBlk := by
  simp only [mem₂, (dnw_ne S).symm, ↓reduceIte]

theorem m2_bw : (mem₂ S).blocks (bw S) = some bwBlk := by
  have h1 : bw S ≠ dnwB S := ne_of_lt_base S (dnw_lt S) 7
  have h2 : bw S ≠ dnwSzB S := ne_of_lt_base S (dnwSz_lt S) 7
  simp only [mem₂, h1, h2, ↓reduceIte]

theorem m2_agree (x : Nat) (hx : x < (mem S).next) (h1 : x ≠ dnwB S) (h2 : x ≠ dnwSzB S) :
    (mem₂ S).blocks x = (mem S).blocks x := by
  have h3 : x ≠ bw S := fun e => by rw [e] at hx; exact absurd hx (Nat.lt_irrefl _)
  simp only [mem₂, h1, h2, h3, ↓reduceIte]

theorem dynAt₂ : DynAt (mem₂ S) (dnwB S) (dnwSzB S) 8 (some (bw S, 1000 * Graphs.words 1)) := by
  rw [words1, Nat.mul_one]
  have hl1 : (fr (.blk (bw S) 0 .whole) ++ List.replicate 120 (AByte.int 0)).length = 128 := by simp [fr]
  have hl2 : ((bytesOfInt 8 1000).map AByte.int ++ List.replicate 120 (AByte.int 0)).length = 128 := by
    simp [bytesOfInt]
  have hx1 := xoM (m2_dnw S)
  have hx2 := xoM (m2_dnwSz S)
  refine ⟨by decide, ⟨hx2.live (by rw [hl2]; decide) (Nat.dvd_refl _), fun i hi => ?_⟩,
    ⟨.blk (bw S) 0 .whole, hx1.ptr (by decide) (by decide) (by rw [hl1]; decide) rfl, .inl rfl⟩,
    ⟨bwBlk, m2_bw S, rfl, rfl, by decide, .inr ⟨2 ^ 40, rfl, by decide⟩⟩, bwBlk, m2_bw S, rfl, rfl, rfl⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton]
  rw [hx2.cell (v := 1000) (by decide) (Nat.dvd_refl _) (Nat.dvd_zero 8) (by rw [hl2]; decide) rfl false]
  exact congrArg some (wrapInt_unsigned (n := 8) (v := 1000) (by decide))

theorem writable₂ : WritableAt (mem₂ S) (bw S) := fun blk hb => by
  rw [m2_bw] at hb; cases hb; exact ⟨rfl, rfl, rfl⟩

theorem dnw₂ : ∀ b ∈ [dnwB S, dnwSzB S], WritableAt (mem₂ S) b ∧ ∀ blk, (mem₂ S).blocks b = some blk → blk.shared = false := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨fun blk hg => by rw [m2_dnw] at hg; cases hg; exact ⟨rfl, rfl, rfl⟩,
      fun blk hg => by rw [m2_dnw] at hg; cases hg; rfl⟩
  · exact ⟨fun blk hg => by rw [m2_dnwSz] at hg; cases hg; exact ⟨rfl, rfl, rfl⟩,
      fun blk hg => by rw [m2_dnwSz] at hg; cases hg; rfl⟩

/-! ## The call site -/

/-- **densenauty's hypotheses at its call of `nauty()` hold together**, for
any link: its precondition `DPre` at an entry memory `m`, `nauty`'s function
block, and a call memory `M₂` as `DYNALLOC1` leaves it (agreeing with `m`
below `m.next` but at `dnwork`'s two cells, `dnwork` pointing to a fresh
writable workspace `bw` of `1000 * words n` words). -/
theorem callSite {L : Linked} (NL : NautyLink L) :
    ∃ (n : Nat) (G : TrackerTheorems.Graphs.Graph n) (bg bl bpt bo bopt bst bh bw : BlockId) (m M₂ : Mem) (q : Ptr),
      DPre NL n G bg bl bpt bo bopt bst bh m ∧ VCG.FnBlock m (NL.blk uNauty "nauty") uNauty "nauty" ∧
      (∀ x, x < m.next → x ≠ dnwB NL → x ≠ dnwSzB NL → M₂.blocks x = m.blocks x) ∧ m.next ≤ M₂.next ∧
      m.next ≤ bw ∧ DynAt M₂ (dnwB NL) (dnwSzB NL) 8 (some (bw, 1000 * TrackerTheorems.Graphs.words n)) ∧
      PtrTo M₂ q bw 0 ∧ WritableAt M₂ bw ∧
      (∀ b ∈ [dnwB NL, dnwSzB NL], WritableAt M₂ b ∧ ∀ blk, M₂.blocks b = some blk → blk.shared = false) :=
  ⟨1, G1, base NL, base NL + 1, base NL + 2, base NL + 3, base NL + 4, base NL + 5, base NL + 6, bw NL,
    mem NL, mem₂ NL, .blk (bw NL) 0 .whole, dPre NL, fnBlock NL, m2_agree NL, Nat.le_succ _, Nat.le_refl _,
    dynAt₂ NL, .inl rfl, writable₂ NL, dnw₂ NL⟩

/-- **`nauty()`'s precondition `NautyPre` holds at the call**, with
densenauty's `DPre` at its entry: `callSite` through `DenseTop.callPre`. -/
theorem callSite_pre {L : Linked} (NL : NautyLink L) :
    ∃ (n : Nat) (G : TrackerTheorems.Graphs.Graph n) (bg bl bpt bo bopt bst bh bw : BlockId) (m M₂ : Mem) (q : Ptr),
      DPre NL n G bg bl bpt bo bopt bst bh m ∧
      NautyPre NL n G bg bl bpt bo bopt bst bh bw
        [pb bg, pb bl, pb bpt, .ptr (.addr 0), pb bo, pb bopt, pb bst, .ptr q, iv (1000 * mw n), iv (mw n), iv n,
          pb bh] M₂ := by
  obtain ⟨n, G, bg, bl, bpt, bo, bopt, bst, bh, bw, m, M₂, q, hD, -, hag, hn, hbw, hDA, hq, hW, hdw⟩ := callSite NL
  exact ⟨n, G, bg, bl, bpt, bo, bopt, bst, bh, bw, m, M₂, q, hD, (callPre hD hag hn hbw hDA hq hW hdw).2.1⟩

end LvccNautyProofs.Top.NonVacuousDense

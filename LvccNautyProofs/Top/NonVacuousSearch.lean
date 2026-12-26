/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Top.NonVacuous

/-!
# The search specifications' memory has a witness (non-vacuity)

A regression guard for the `NautyState`-level search specifications
(`Spec/Specs.lean`: `NodeSpec`, `ProcessnodeSpec`, `FirstterminalSpec`,
`RecoverSpec`): one memory, `NonVacuous.mem S`, satisfies at once
* `MemOK` (`memOK`), which `OpenSpec` assumes of an entry memory;
* `AllTables` (`allTables`): the three units' `bit`, `leftbit` and
  `bytecount` (`NonVacuous.tabBlk`);
* `NautyState` at the root state `st`, HexGraphIso's `initial` state of the
  65-vertex graph `G` (`NonVacuous.nautyState`);
* `HeapApart` and `DynApart` (`heapApart`, `dynApart`), with the scratch
  arrays unallocated (`Dyns.none`: `dynsAt`, `DynsReady`, `Writes`);
* `needshortprune` 0, the arguments' templates (`ArgsAre`), and
  `recover`'s interim premises (its literal `ptn` argument, the heap and
  the statics below `next`).

So `RecoverSpec`'s and `FirstterminalSpec`'s preconditions hold of it
(`recoverPre`, `firstterminalPre`), and `NodeSpec true`'s at level 1 given
its search-level part, which says nothing of memory (`nodePre_first`). That
part holds of the same `st` (`nodeHex_root`, from HexGraphIso's
`initial_firstPre` and `node_noFuel`), so `NodeSpec true`'s whole
precondition holds at the root, one cell, node fuel `nV + 2` (`nodePre_root`).
-/

namespace LvccNautyProofs.Top.NonVacuousSearch

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems TrackerTheorems.NautyCanonIO LvccNautyProofs LvccNautyProofs.Spec LvccNautyProofs.Top
  Hex.GraphIso.Nauty
open LvccNautyProofs.Top.NonVacuous

variable {L : Linked} (S : NautyLink L)

/-! ## The blocks, by kind -/

/-- The blocks below `base S` that are not `nauty_kill_request`: the statics
and the tables. -/
def lowBlocks : List Nat := staticBlocks S ++ tabPairs.map fun q => S.blk q.1 q.2

theorem lowBlocks_length : (lowBlocks S).length = 84 := by
  simp [lowBlocks, staticBlocks, tabPairs]; decide

/-- Every byte of a heap block and of `nauty_kill_request`'s is an integer
byte (or past the bytes, undefined): no pointer fragment. -/
theorem intTab_int {w len : Nat} {f : Nat → Nat} {x : AByte} (h : x ∈ intTab w f len) : ∃ v, x = .int v := by
  simp only [intTab, List.mem_flatMap, List.mem_map] at h
  obtain ⟨_, _, v, _, rfl⟩ := h
  exact ⟨v, rfl⟩

theorem heapBytes_int (k : Nat) {x : AByte} (h : x ∈ heapBytes k) : ∃ v, x = .int v := by
  unfold heapBytes at h
  split at h
  all_goals first
    | exact intTab_int h
    | (simp only [statsBytes, pad, ints4, List.mem_append, List.mem_replicate, List.mem_flatMap,
          List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at h
       rcases h with (⟨-, rfl⟩ | ⟨_, rfl, v, _, rfl⟩) | ⟨-, rfl⟩
       all_goals exact ⟨_, rfl⟩)

theorem heapBytes_len (k : Nat) : (heapBytes k).length ≤ 16000 := by
  unfold heapBytes
  split
  all_goals (simp [length_intTab, statsBytes, pad, ints4, bytesOfInt, words_nV]; try decide)

/-- **Every block**: a heap block past `base S`, `nauty_kill_request`'s, or a
low block (`lowBlocks`) of at most 4096 bytes, aligned to 8, not shared, at no
address. -/
theorem blocks_cases {b : Nat} {blk : Block} (h : (mem S).blocks b = some blk) :
    (base S ≤ b ∧ b - base S < 15 ∧ ∃ bs : List AByte, (∀ x ∈ bs, ∃ v, x = .int v) ∧ bs.length ≤ 16000 ∧
        blk = heapBlk bs.length (heapAddr (b - base S)) bs) ∨
      (b = S.blk 0 "nauty_kill_request" ∧ blk = killBlk) ∨
      (b < base S ∧ b ≠ S.blk 0 "nauty_kill_request" ∧ b ∈ lowBlocks S ∧
        ∃ sz bs, sz ≤ 4096 ∧ blk = mkBlk sz 8 none false .unit bs) := by
  rw [mem_blocks] at h
  unfold NonVacuous.blocks at h
  by_cases hb : base S ≤ b
  · simp only [hb, ↓reduceIte] at h
    by_cases hk : b - base S < 15
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      exact .inl ⟨hb, hk, _, fun x hx => heapBytes_int _ hx, heapBytes_len _, h.symm⟩
    · simp [hk] at h
  · simp only [hb, ↓reduceIte] at h
    have hlt : b < base S := Nat.lt_of_not_le hb
    by_cases hk : b = S.blk 0 "nauty_kill_request"
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      exact .inr (.inl ⟨hk, h.symm⟩)
    · simp only [hk, ↓reduceIte] at h
      refine .inr (.inr ⟨hlt, hk, ?_⟩)
      by_cases ht : ∃ q ∈ tabPairs, S.blk q.1 q.2 = b
      · simp only [ht, ↓reduceDIte, Option.some.injEq] at h
        obtain ⟨q, hq, he⟩ := ht
        refine ⟨List.mem_append_right _ (List.mem_map.2 ⟨q, hq, he⟩), _, _, ?_, h.symm⟩
        simp only [tabBytes]
        split
        · rw [bitBytes, length_intTab]; decide
        · split
          · rw [leftBytes, length_intTab]; decide
          · split
            · decide
            · rw [countBytes, length_intTab]; decide
      · simp only [ht, ↓reduceDIte] at h
        by_cases hs : ∃ q ∈ specials S, S.blk 0 q.1 = b
        · simp only [hs, ↓reduceDIte, Option.some.injEq] at h
          obtain ⟨q, hq, he⟩ := hs
          exact ⟨List.mem_append_left _ (he ▸ specials_blk_static S hq), 64, _, by decide, h.symm⟩
        · simp only [hs, ↓reduceDIte] at h
          by_cases hst : b ∈ staticBlocks S
          · simp only [hst, ↓reduceIte, Option.some.injEq] at h
            exact ⟨List.mem_append_left _ hst, 64, _, by decide, h.symm⟩
          · simp [hst] at h

theorem noFrag_getD {bs : List AByte} (hb : ∀ x ∈ bs, ∃ v, x = .int v) (i : Nat) (p : Ptr) (k : Nat) :
    bs.getD i .undef ≠ .frag p k := by
  intro he
  rw [List.getD_eq_getElem?_getD] at he
  by_cases hi : i < bs.length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some] at he
    obtain ⟨v, hv⟩ := hb _ (List.getElem_mem hi)
    rw [hv] at he; cases he
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none] at he; cases he

/-- A shared block holds no pointer fragment. -/
theorem shared_noFrag {b : Nat} {blk : Block} (h : (mem S).blocks b = some blk) (hs : blk.shared = true)
    (i : Nat) (p : Ptr) (k : Nat) : blk.contents i ≠ .frag p k := by
  rcases blocks_cases S h with ⟨-, -, bs, hbs, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, -, _, _, -, rfl⟩
  · exact noFrag_getD hbs i p k
  · exact noFrag_getD (fun x hx => by
      simp only [pad, List.length_nil, List.nil_append, List.mem_replicate] at hx
      exact ⟨0, hx.2⟩) i p k
  · cases hs

/-! ## `MemOK` -/

/-- The placement: heap block `k` at `heapAddr k`, `nauty_kill_request` at
`killAd`, the low blocks 4096 apart below `2 ^ 20`. -/
noncomputable def pl (b : Nat) : Nat :=
  if base S ≤ b then heapAddr (b - base S)
  else if b = S.blk 0 "nauty_kill_request" then killAd
  else 4096 * ((lowBlocks S).idxOf b + 1)

theorem pl_low {b : Nat} (hb : b < base S) (hk : b ≠ S.blk 0 "nauty_kill_request") :
    pl S b = 4096 * ((lowBlocks S).idxOf b + 1) := by
  simp [pl, Nat.not_le.2 hb, hk]

theorem idx_lt {b : Nat} (hb : b ∈ lowBlocks S) : (lowBlocks S).idxOf b < 84 :=
  lowBlocks_length S ▸ List.idxOf_lt_length_of_mem hb

theorem idx_inj {b b' : Nat} (hb : b ∈ lowBlocks S) (hb' : b' ∈ lowBlocks S)
    (h : (lowBlocks S).idxOf b = (lowBlocks S).idxOf b') : b = b' := by
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb')
  simp only [h] at h1
  exact h1.symm.trans h2

/-- Each block's place and extent: `[pl b, pl b + size)`. -/
theorem extent {b : Nat} {blk : Block} (h : (mem S).blocks b = some blk) :
    (base S ≤ b ∧ b - base S < 15 ∧ pl S b = heapAddr (b - base S) ∧ blk.size ≤ 16000) ∨
      (b = S.blk 0 "nauty_kill_request" ∧ pl S b = killAd ∧ blk.size = 64) ∨
      (b ∈ lowBlocks S ∧ pl S b = 4096 * ((lowBlocks S).idxOf b + 1) ∧ blk.size ≤ 4096) := by
  rcases blocks_cases S h with ⟨hb, hk, bs, -, hl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hb, hk, hl, sz, bs, hsz, rfl⟩
  · exact .inl ⟨hb, hk, by simp [pl, hb], hl⟩
  · exact .inr (.inl ⟨rfl, by simp [pl, Nat.not_le.2 (kill_lt S)], rfl⟩)
  · exact .inr (.inr ⟨hl, pl_low S hb hk, hsz⟩)

theorem consistent : Consistent (mem S) (pl S) := by
  have hha : ∀ k, heapAddr k = 2 ^ 20 * (k + 1) := fun _ => rfl
  have hka : killAd = 2 ^ 20 * 16 := rfl
  have hab : addrBound = 2 ^ 47 := rfl
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by cases hc⟩
  · rcases blocks_cases S hb with ⟨hb₁, hk, bs, -, hl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hb₁, hk, hl, sz, bs, hsz, rfl⟩
    · have hpl : pl S b = heapAddr (b - base S) := by simp [pl, hb₁]
      refine Block.placed_of_le (Nat.mod_one _) ?_ ?_ ?_
      · rw [hpl, hha]; omega
      · have h15 : b - base S < 15 := hk
        simp only [heapBlk, mkBlk]; rw [hpl, hha, hab]; omega
      · intro a ha; simp only [heapBlk, mkBlk, Option.some.injEq] at ha; rw [hpl, ha]
    · have hpl : pl S (S.blk 0 "nauty_kill_request") = killAd := by simp [pl, Nat.not_le.2 (kill_lt S)]
      refine Block.placed_of_le ?_ ?_ ?_ ?_
      · rw [hpl, hka]; rfl
      · rw [hpl, hka]; omega
      · simp only [killBlk, mkBlk]; rw [hpl, hka, hab]; omega
      · intro a ha; simp only [killBlk, mkBlk, Option.some.injEq] at ha; rw [hpl, ha]
    · have hi := idx_lt S hl
      rw [pl_low S hb₁ hk]
      refine Block.placed_of_le ?_ (by omega) ?_ (fun a ha => by simp [mkBlk] at ha)
      · show 4096 * ((lowBlocks S).idxOf b + 1) % 8 = 0; omega
      · show 4096 * ((lowBlocks S).idxOf b + 1) + sz ≤ addrBound; rw [hab]; omega
  · rcases extent S hb with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rcases extent S hb' with ⟨h1', h2', h3', h4'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
    all_goals (try simp only [hha, hka] at h2 h3 h2' h3')
    all_goals have hne' : @Ne Nat b b' := hne
    · rw [h3, h3']; omega
    · rw [h3, h2']; omega
    · rw [h3, h2']; have := idx_lt S h1'; omega
    · rw [h2, h3']; omega
    · exact absurd (h1.trans h1'.symm) hne
    · rw [h2, h2']; have := idx_lt S h1'; omega
    · rw [h2, h3']; have := idx_lt S h1; omega
    · rw [h2, h2']; have := idx_lt S h1; omega
    · rw [h2, h2']
      have : (lowBlocks S).idxOf b ≠ (lowBlocks S).idxOf b' := fun e => hne (idx_inj S h1 h1' e)
      omega

theorem blk_died {b : Nat} {blk : Block} (h : (mem S).blocks b = some blk) : blk.died = none := by
  rcases blocks_cases S h with ⟨-, -, _, -, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, -, _, _, -, rfl⟩ <;> rfl

theorem blk_exposed {b : Nat} {blk : Block} (h : (mem S).blocks b = some blk) : blk.exposed = blk.shared := by
  rcases blocks_cases S h with ⟨-, -, _, -, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, -, _, _, -, rfl⟩ <;> rfl

theorem blocks_none {b : Nat} (hb : base S + 15 ≤ b) : NonVacuous.blocks S b = none := by
  have h1 : base S ≤ b := by omega
  have h2 : ¬ b - base S < 15 := by omega
  simp only [NonVacuous.blocks, h1, h2, ↓reduceIte]

/-- **`MemOK` holds.** -/
theorem memOK : MemOK (mem S) where
  minv := ⟨fun b hb => by
      show NonVacuous.blocks S b = none
      exact blocks_none S hb,
    fun b blk hb _ => blk_died S hb, ⟨pl S, consistent S⟩⟩
  clocked := fun b blk d hb hd => by rw [blk_died S hb] at hd; cases hd
  cons := fun c hc => by cases hc
  exposed := fun b blk hb he => by rw [← blk_exposed S hb]; exact he
  words := fun b blk i p hb hs _ hw => by
    exfalso
    unfold Mem.wholePtr at hw
    split at hw
    · rename_i q _ he
      have h0 := congrArg (fun l => l[0]?) he
      simp [Mem.getBytes] at h0
      exact shared_noFrag S hb hs _ q 0 h0
    · cases hw
  frags := fun b blk i p k hb _ hs _ hc => absurd hc (shared_noFrag S hb hs i p k)

/-! ## The tables -/

theorem xtab {q : Nat × String} (hq : q ∈ tabPairs) : XBlk (mem S) (S.blk q.1 q.2) 8 (tabBytes q.2) :=
  ⟨⟨_, blocks_tab S hq, rfl, rfl, rfl, .inl (Nat.dvd_refl 8), .inl (Nat.dvd_refl 8), rfl, fun _ => rfl⟩⟩

theorem len_bit : bitBytes.length = 512 := by rw [bitBytes, length_intTab]
theorem len_left : leftBytes.length = 1024 := by rw [leftBytes, length_intTab]
theorem len_count : countBytes.length = 1024 := by rw [countBytes, length_intTab]

theorem tab_mem (u : Nat) (hu : u < 3) :
    (u, "bit") ∈ tabPairs ∧ (u, "leftbit") ∈ tabPairs ∧ (u, "bytecount") ∈ tabPairs := by
  revert u; decide

/-- **`AllTables` holds.** -/
theorem allTables : AllTables S (mem S) := by
  refine ⟨fun u hu => ⟨?_, ?_, ?_⟩, fun b hb => ?_⟩
  · have hx : XBlk (mem S) (S.blk u "bit") 8 bitBytes := xtab S (tab_mem u hu).1
    refine ⟨by obtain ⟨blk, hg, ha, ho, hs, -⟩ := hx.ex; exact ⟨blk, hg, ha, ho, by rw [hs, len_bit]; decide⟩,
      fun i hi => ?_⟩
    rw [hx.cell (by decide) (Nat.dvd_refl _) ⟨i, rfl⟩ (by rw [len_bit]; omega) (slice_intTab hi) false]
    have : 2 ^ (63 - i) < 2 ^ (8 * 8) := Nat.pow_lt_pow_right (by decide) (by omega)
    exact congrArg some (by exact_mod_cast wrapInt_unsigned this)
  · have hx : XBlk (mem S) (S.blk u "leftbit") 8 leftBytes := xtab S (tab_mem u hu).2.1
    refine ⟨?_, fun j hj => ?_⟩
    · obtain ⟨blk, hg, ha, ho, hs, hal, -⟩ := hx.ex
      exact ⟨blk, hg, ⟨ha, ho, Nat.zero_le _, NonVacuous.blkAligned_dvd hal (by decide)⟩,
        by rw [hs, len_left]; exact Nat.le_refl _⟩
    · rw [hx.cell (by decide) (by decide) ⟨j, rfl⟩ (by rw [len_left]; omega) (slice_intTab hj) true]
      exact congrArg some (wrap4 (lbN_le j hj))
  · have hx : XBlk (mem S) (S.blk u "bytecount") 8 countBytes := xtab S (tab_mem u hu).2.2
    refine ⟨by obtain ⟨blk, hg, ha, ho, hs, -⟩ := hx.ex; exact ⟨blk, hg, ha, ho, by rw [hs, len_count]; decide⟩,
      fun j hj => ?_⟩
    rw [hx.cell (by decide) (by decide) ⟨j, rfl⟩ (by rw [len_count]; omega) (slice_intTab hj) true]
    exact congrArg some (wrap4 (popc8_le j))
  · exact Nat.lt_of_lt_of_le (lt_sum_succ (List.mem_append_right _ hb)) (Nat.le_add_right _ 15)

/-! ## The heap apart, the scratch arrays unallocated -/

/-- The heap's blocks, `H.g` first: `base S` plus these. -/
def heapIdx : List Nat := [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

theorem heap_eq : (H S).g :: heapBlocks (H S) = heapIdx.map (base S + ·) := rfl

theorem heap_mem {b : Nat} (hb : b ∈ (H S).g :: heapBlocks (H S)) : base S ≤ b ∧ b < base S + 15 := by
  rw [heap_eq] at hb
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
  have : k < 15 := (by decide : ∀ k ∈ heapIdx, k < 15) k hk
  omega

/-- **`HeapApart` holds.** -/
theorem heapApart : HeapApart S (H S) := by
  refine ⟨?_, fun b hb => ⟨fun hs => ?_, fun hc => ?_⟩, staticBlocks_nodup S, staticBlocks_not_const S⟩
  · rw [heap_eq]
    exact List.pairwise_map.2 ((by decide : heapIdx.Nodup).imp fun h e => h (Nat.add_left_cancel e))
  · exact absurd (static_lt S hs) (Nat.not_lt.2 (heap_mem S hb).1)
  · exact absurd (lt_sum_succ (List.mem_append_right _ hc) : b < base S) (Nat.not_lt.2 (heap_mem S hb).1)

theorem mem_static {u : Nat} {x : String} (h : (u, x) ∈ staticPairs) :
    S.blk u x ∈ staticPairs.map fun q => S.blk q.1 q.2 := List.mem_map.2 ⟨(u, x), h, rfl⟩

theorem blk_inj_static {u u' : Nat} {x x' : String} (h : (u, x) ∈ staticPairs) (h' : (u', x') ∈ staticPairs)
    (he : S.blk u x = S.blk u' x') : u = u' ∧ x = x' := by
  have hnd := staticBlocks_nodup S
  rw [staticBlocks_eq] at hnd
  have := inj_of_nodup hnd (u, x) h (u', x') h' he
  simpa using this

theorem dyn_static : ∀ b ∈ dynBlocks S nV Dyns.none, b ∈ staticBlocks S := by
  intro b hb
  simp only [dynBlocks, dynTable, Dyns.none, Option.map_none, Option.toList_none, List.append_nil,
    List.flatMap_cons, List.flatMap_nil, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    or_assoc] at hb
  rw [staticBlocks_eq]
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact mem_static S (by decide)

/-- **`DynApart` holds**, the scratch arrays unallocated. -/
theorem dynApart : DynApart S nV Dyns.none (H S) := fun b hb hd =>
  absurd (static_lt S (dyn_static S b hd)) (Nat.not_lt.2 (heap_mem S hb).1)

/-- A static of any unit that is no special one holds zero bytes. -/
theorem zeroStatic {b : Nat} (hs : b ∈ staticBlocks S) (hn : ¬ ∃ q ∈ specials S, S.blk 0 q.1 = b)
    (w : Nat) (hw : 0 < w) (h8 : w ∣ 8) (sg : Bool) : CellsAt (mem S) b 0 w sg [0] :=
  zeroCell S (blocks_other S hs hn) w hw h8 sg

theorem not_special_dyn {b : Nat} (hb : b ∈ dynBlocks S nV Dyns.none) :
    ¬ ∃ q ∈ specials S, S.blk 0 q.1 = b := by
  rintro ⟨q, hq, he⟩
  have hs := specials_static S hq
  simp only [dynBlocks, dynTable, Dyns.none, Option.map_none, Option.toList_none, List.append_nil,
    List.flatMap_cons, List.flatMap_nil, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    or_assoc] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact absurd (blk_inj_static S hs (by decide) he).1 (by decide)

/-- **The scratch arrays' state**: none allocated, each size 0. -/
theorem dynsAt : DynsAt S (mem S) nV Dyns.none := by
  intro e he
  have hb : S.blk e.1 e.2.2.1 ∈ dynBlocks S nV Dyns.none := by
    simp only [dynBlocks, List.mem_flatMap]
    exact ⟨e, he, by simp⟩
  have hn : e.2.2.2.2.2 = none := by
    simp only [dynTable, Dyns.none, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> rfl
  unfold DynAt; rw [hn]
  exact zeroStatic S (dyn_static S _ hb) (not_special_dyn S hb) 8 (by decide) (Nat.dvd_refl 8) false

theorem dynsReady : DynsReady nV Dyns.none := by
  intro e he b cap hs
  simp only [dynTable, Dyns.none, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> cases hs

theorem writes_dyn : Writes S (mem S) (dynBlocks S nV Dyns.none) := fun b hb =>
  ⟨fun _ hg => writable_of S hg, staticBlocks_not_const S b (dyn_static S b hb)⟩

/-! ## The other premises -/

theorem needshortprune : IntAt (mem S) (S.blk uNauty "needshortprune") 0 0 := zstat S

theorem heap_lt : ∀ b ∈ (H S).g :: heapBlocks (H S), b < (mem S).next := fun _ hb => (heap_mem S hb).2

theorem static_lt_next : ∀ b ∈ staticBlocks S, b < (mem S).next := fun _ hb =>
  Nat.lt_of_lt_of_le (static_lt S hb) (Nat.le_add_right _ _)

/-- A literal pointer to the start of a block meets its template. -/
theorem argIs_pb (m : Mem) (b : Nat) : ArgIs m (pb b) (pb b) := ⟨_, rfl, .inl rfl⟩

/-! ## The preconditions -/

/-- **`RecoverSpec`'s precondition holds**, with `recover`'s interim
premises: the literal `ptn` argument and the blocks below `next`. -/
theorem recoverPre (level : Nat) (hl : level ≤ nV) :
    let args := [pb (H S).ptn, iv level]
    MemOK (mem S) ∧ args = [pb (H S).ptn, iv level] ∧ (∀ b ∈ (H S).g :: heapBlocks (H S), b < (mem S).next) ∧
      (∀ b ∈ staticBlocks S, b < (mem S).next) ∧
      (AllTables S (mem S) ∧ ArgsAre (mem S) args [pb (H S).ptn, iv level] ∧ nV ≤ nMax ∧ inf = nV + 2 ∧
        level ≤ nV ∧ st.ptn.size = nV ∧ NautyState S (mem S) (H S) inf ctx st ∧ HeapApart S (H S)) :=
  ⟨memOK S, rfl, heap_lt S, static_lt_next S, allTables S, ⟨argIs_pb _ _, rfl, trivial⟩, by decide, rfl, hl,
    by decide, nautyState S, heapApart S⟩

/-- **`FirstterminalSpec`'s precondition holds** at level 0 (the root's
`Defined`, `H.dfn = {}`, holds the codes from index 1 = `level + 1`), the
scratch arrays unallocated.

INTERIM: nauty never calls `firstterminal` at level 0. The witness at a
level `≥ 1` (with `firsttc` filled) comes from the off-path memory of row
search-state-witness-offpath, which replaces this one. -/
theorem firstterminalPre :
    let args := [pb (H S).lab, iv 0]
    MemOK (mem S) ∧
      (AllTables S (mem S) ∧
        (AllTables S (mem S) ∧ ArgsAre (mem S) args [pb (H S).lab, iv 0] ∧ nV ≤ nMax ∧ inf = nV + 2 ∧ 0 ≤ nV ∧
          st.lab.size = nV ∧ st.firstlab.size = nV ∧ st.canonlab.size = nV ∧ st.firstcode.size = nV + 2 ∧
          st.canoncode.size = nV + 2 ∧ nV < st.firsttc.size ∧
          (H S).dfn.leaf = false ∧ (H S).dfn.firstcode = 0 + 1 ∧ (H S).dfn.firsttc = 0 + 1 ∧ (H S).dfn.mults = 0 ∧
          NautyState S (mem S) (H S) inf ctx st ∧ HeapApart S (H S) ∧ DynApart S nV Dyns.none (H S)) ∧
        DynsAt S (mem S) nV Dyns.none ∧ DynsReady nV Dyns.none ∧ Writes S (mem S) (dynBlocks S nV Dyns.none)) :=
  ⟨memOK S, allTables S, ⟨allTables S, ⟨argIs_pb _ _, rfl, trivial⟩, by decide, rfl, Nat.zero_le _,
    by simp [st, initial], by simp [st, initial], by simp [st, initial], by simp [st, initial],
    by simp [st, initial], by simp [st, initial], rfl, rfl, rfl, rfl, nautyState S, heapApart S, dynApart S⟩,
    dynsAt S, dynsReady, writes_dyn S⟩

/-- **The memory half of `NodeSpec true`'s precondition at level 1**: what
it asks of the memory and the arguments, the scratch arrays unallocated. -/
def NodeMem (numcells : Nat) : Prop :=
  MemOK (mem S) ∧ AllTables S (mem S) ∧
    ArgsAre (mem S) [pb (H S).lab, pb (H S).ptn, iv 1, iv numcells, .ptr (.blk (parentNode S (H S) 1) 0 .whole)]
      [pb (H S).lab, pb (H S).ptn, iv 1, iv numcells, .ptr (.blk (parentNode S (H S) 1) 0 .whole)] ∧
    nV ≤ nMax ∧ inf = nV + 2 ∧ 1 ≤ 1 ∧ 1 ≤ nV ∧ 1 - 1 ≤ (H S).tcells.length ∧
    NautyState S (mem S) (H S) inf ctx st ∧ HeapApart S (H S) ∧ DynApart S nV Dyns.none (H S) ∧
    IntAt (mem S) (S.blk uNauty "needshortprune") 0 0 ∧ (H S).dfn.mults + 1 ≤ nV ∧
    DynsAt S (mem S) nV Dyns.none ∧ DynsReady nV Dyns.none ∧ Writes S (mem S) (dynBlocks S nV Dyns.none)

theorem nodeMem (numcells : Nat) : NodeMem S numcells :=
  ⟨memOK S, allTables S, ⟨argIs_pb _ _, argIs_pb _ _, rfl, rfl, argIs_pb _ _, trivial⟩, by decide, rfl,
    Nat.le_refl _, by decide, Nat.zero_le _, nautyState S, heapApart S, dynApart S, needshortprune S,
    show 0 + 1 ≤ 65 by decide,
    dynsAt S, dynsReady, writes_dyn S⟩

/-- **The search half of `NodeSpec true`'s precondition at level 1**: what
it asks of the Hex state alone (no memory). -/
def NodeHex (numcells fuel : Nat) : Prop :=
  SearchInv true ctx 1 numcells fuel st ∧ DefinedInv true ctx 1 (H S).dfn st ∧ ((H S).dfn.mults = 0) ∧
    (node true ctx inf 100 fuel 1 numcells st).1 ≠ .fuel

/-- **`NodeSpec true`'s precondition at level 1 holds given its search half**
(`NodeHex`): the two halves are its conjuncts, at the same graph, state and
heap. -/
theorem nodePre_first (numcells fuel : Nat) (hx : NodeHex S numcells fuel) :
    let args := [pb (H S).lab, pb (H S).ptn, iv 1, iv numcells, .ptr (.blk (parentNode S (H S) 1) 0 .whole)]
    MemOK (mem S) ∧ AllTables S (mem S) ∧
      (AllTables S (mem S) ∧
        ArgsAre (mem S) args [pb (H S).lab, pb (H S).ptn, iv 1, iv numcells, .ptr (.blk (parentNode S (H S) 1) 0 .whole)] ∧
        nV ≤ nMax ∧ inf = nV + 2 ∧ 1 ≤ 1 ∧ 1 ≤ nV ∧ 1 - 1 ≤ (H S).tcells.length ∧
        NautyState S (mem S) (H S) inf ctx st ∧
        HeapApart S (H S) ∧ DynApart S nV Dyns.none (H S) ∧ IntAt (mem S) (S.blk uNauty "needshortprune") 0 0 ∧
        SearchInv true ctx 1 numcells fuel st ∧ DefinedInv true ctx 1 (H S).dfn st ∧
        (H S).dfn.mults + 1 ≤ nV ∧ (true = true → (H S).dfn.mults = 0) ∧
        (node true ctx inf 100 fuel 1 numcells st).1 ≠ .fuel) ∧
      DynsAt S (mem S) nV Dyns.none ∧ DynsReady nV Dyns.none ∧ Writes S (mem S) (dynBlocks S nV Dyns.none) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := nodeMem S numcells
  obtain ⟨x1, x2, x3, x4⟩ := hx
  exact ⟨h1, h2, ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, x1, x2, h13, fun _ => x3, x4⟩, h14, h15, h16⟩

/-! ## The search half at the root -/

/-- The coloured graph behind `ctx`: `G` with one colour. -/
abbrev Gc := (toHex G).singleColor nV_pos

/-- HexGraphIso's initial partition of `Gc` is the one `st` starts from. -/
theorem initialPartition_Gc : initialPartition Gc = ((List.range nV).toArray, [nV - 1]) := by
  decide +kernel

theorem firstPre_root : FirstPre Gc ctx 1 1 st := by
  have h := initial_firstPre Gc nV_pos
  rw [initialPartition_Gc] at h
  exact h

theorem bounds_root : SearchBounds true st := by
  unfold SearchBounds; decide +kernel

theorem orbitCount_root : OrbitCount st := by
  unfold OrbitCount Orbit.Flat; decide +kernel

theorem orbits_root : ∀ v, v < nV → st.orbits[v]! = v := by decide +kernel

/-- **`NodeSpec true`'s search half holds at the root**: one cell, node fuel
`nV + 2` (`runState`'s). -/
theorem nodeHex_root : NodeHex S 1 (nV + 2) := by
  refine ⟨⟨by decide, by decide, ⟨1, Gc, rfl, firstPre_root, orbits_root⟩, by decide +kernel,
    bounds_root, orbitCount_root, fun h => nomatch h⟩,
    ⟨rfl, rfl, rfl, [], rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => nomatch h⟩, rfl, ?_⟩
  exact node_noFuel true nV_pos (Nat.le_refl _) firstPre_root.partition (by decide)

/-- **`NodeSpec true`'s whole precondition holds** at the root, level 1. -/
theorem nodePre_root :
    let args := [pb (H S).lab, pb (H S).ptn, iv 1, iv 1, .ptr (.blk (parentNode S (H S) 1) 0 .whole)]
    MemOK (mem S) ∧ AllTables S (mem S) ∧
      (AllTables S (mem S) ∧
        ArgsAre (mem S) args [pb (H S).lab, pb (H S).ptn, iv 1, iv 1, .ptr (.blk (parentNode S (H S) 1) 0 .whole)] ∧
        nV ≤ nMax ∧ inf = nV + 2 ∧ 1 ≤ 1 ∧ 1 ≤ nV ∧ 1 - 1 ≤ (H S).tcells.length ∧
        NautyState S (mem S) (H S) inf ctx st ∧
        HeapApart S (H S) ∧ DynApart S nV Dyns.none (H S) ∧ IntAt (mem S) (S.blk uNauty "needshortprune") 0 0 ∧
        SearchInv true ctx 1 1 (nV + 2) st ∧ DefinedInv true ctx 1 (H S).dfn st ∧
        (H S).dfn.mults + 1 ≤ nV ∧ (true = true → (H S).dfn.mults = 0) ∧
        (node true ctx inf 100 (nV + 2) 1 1 st).1 ≠ .fuel) ∧
      DynsAt S (mem S) nV Dyns.none ∧ DynsReady nV Dyns.none ∧ Writes S (mem S) (dynBlocks S nV Dyns.none) :=
  nodePre_first S 1 (nV + 2) (nodeHex_root S)

/-! The theorems use only the standard axioms. -/

/-- info: 'LvccNautyProofs.Top.NonVacuousSearch.memOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memOK
/-- info: 'LvccNautyProofs.Top.NonVacuousSearch.recoverPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recoverPre
/-- info: 'LvccNautyProofs.Top.NonVacuousSearch.firstterminalPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms firstterminalPre
/-- info: 'LvccNautyProofs.Top.NonVacuousSearch.nodePre_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nodePre_first
/-- info: 'LvccNautyProofs.Top.NonVacuousSearch.nodePre_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nodePre_root

end LvccNautyProofs.Top.NonVacuousSearch

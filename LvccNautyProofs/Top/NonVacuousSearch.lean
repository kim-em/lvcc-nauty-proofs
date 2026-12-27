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

So `RecoverSpec`'s precondition holds of it (`recoverPre`), and `NodeSpec true`'s at level 1 given
its search-level part, which says nothing of memory (`nodePre_first`). That
part holds of the same `st` (`nodeHex_root`, from HexGraphIso's
`initial_firstPre` and `node_noFuel`), so `NodeSpec true`'s whole
precondition holds at the root, one cell, node fuel `nV + 2` (`nodePre_root`).
`FirstterminalSpec`'s, at level 1, and the off-path ones are in
`NonVacuousOff`.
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
    (base S ≤ b ∧ b - base S < 16 ∧ ∃ bs : List AByte, (∀ x ∈ bs, ∃ v, x = .int v) ∧ bs.length ≤ 16000 ∧
        blk = heapBlk bs.length (heapAddr (b - base S)) bs) ∨
      (b = S.blk 0 "nauty_kill_request" ∧ blk = killBlk) ∨
      (b < base S ∧ b ≠ S.blk 0 "nauty_kill_request" ∧ b ∈ lowBlocks S ∧
        ∃ sz bs, sz ≤ 4096 ∧ blk = mkBlk sz 8 none false .unit bs) ∨
      (b ∈ fnBlocks S ∧ ∃ q : Nat × String, blk = fnBlock q.1 q.2) := by
  rw [mem_blocks] at h
  unfold NonVacuous.blocks at h
  by_cases hb : base S ≤ b
  · simp only [hb, ↓reduceIte] at h
    by_cases hk : b - base S < 16
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      exact .inl ⟨hb, hk, _, fun x hx => heapBytes_int _ hx, heapBytes_len _, h.symm⟩
    · simp [hk] at h
  · simp only [hb, ↓reduceIte] at h
    have hlt : b < base S := Nat.lt_of_not_le hb
    by_cases hk : b = S.blk 0 "nauty_kill_request"
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      exact .inr (.inl ⟨hk, h.symm⟩)
    · simp only [hk, ↓reduceIte] at h
      refine .inr (.inr ?_)
      by_cases ht : ∃ q ∈ tabPairs, S.blk q.1 q.2 = b
      · simp only [ht, ↓reduceDIte, Option.some.injEq] at h
        obtain ⟨q, hq, he⟩ := ht
        refine .inl ⟨hlt, hk, List.mem_append_right _ (List.mem_map.2 ⟨q, hq, he⟩), _, _, ?_, h.symm⟩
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
          have hlen := specials_len S _ (Classical.choose_spec hs).1
          obtain ⟨q, hq, he⟩ := hs
          exact .inl ⟨hlt, hk, List.mem_append_left _ (he ▸ specials_blk_static S hq), _, _, hlen, h.symm⟩
        · simp only [hs, ↓reduceDIte] at h
          by_cases hst : b ∈ staticBlocks S
          · simp only [hst, ↓reduceIte, Option.some.injEq] at h
            exact .inl ⟨hlt, hk, List.mem_append_left _ hst, 64, _, by decide, h.symm⟩
          · simp only [hst, ↓reduceIte] at h
            by_cases hf : ∃ q ∈ fnPairs, S.blk q.1 q.2 = b
            · simp only [hf, ↓reduceDIte, Option.some.injEq] at h
              exact .inr ⟨by obtain ⟨q, hq, rfl⟩ := hf; exact List.mem_map_of_mem hq, _, h.symm⟩
            · simp [hf] at h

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
  rcases blocks_cases S h with ⟨-, -, bs, hbs, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, -, _, _, -, rfl⟩ | ⟨-, _, rfl⟩
  · exact noFrag_getD hbs i p k
  · exact noFrag_getD (fun x hx => by
      simp only [pad, List.length_nil, List.nil_append, List.mem_replicate] at hx
      exact ⟨0, hx.2⟩) i p k
  · cases hs
  · cases hs

/-! ## `MemOK` -/

/-- The placement: heap block `k` at `heapAddr k`, `nauty_kill_request` at
`killAd`, the low blocks 4096 apart below `2 ^ 20`. -/
noncomputable def pl (b : Nat) : Nat :=
  if base S ≤ b then heapAddr (b - base S)
  else if b = S.blk 0 "nauty_kill_request" then killAd
  else if b ∈ fnBlocks S then fnAddr ((fnBlocks S).idxOf b)
  else 4096 * ((lowBlocks S).idxOf b + 1)

theorem low_not_fn {b : Nat} (hb : b ∈ lowBlocks S) : b ∉ fnBlocks S := fun hf => by
  apply fn_not_kept' S hf
  rcases List.mem_append.1 hb with h | h
  · exact List.mem_append_left _ (List.mem_append_left _ h)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    exact List.mem_append_left _ (List.mem_append_right _ (tab_const S hq))

theorem pl_low {b : Nat} (hb : b < base S) (hk : b ≠ S.blk 0 "nauty_kill_request") (hl : b ∈ lowBlocks S) :
    pl S b = 4096 * ((lowBlocks S).idxOf b + 1) := by
  simp [pl, Nat.not_le.2 hb, hk, low_not_fn S hl]

theorem fn_lt' {b : Nat} (hf : b ∈ fnBlocks S) : b < base S := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hf
  exact fn_lt S hq

theorem fn_ne_kill {b : Nat} (hf : b ∈ fnBlocks S) : b ≠ S.blk 0 "nauty_kill_request" := fun h =>
  fn_not_kept' S hf (h ▸ List.mem_append_left _ (List.mem_append_right _ (kill_mem S)))

theorem pl_fn {b : Nat} (hf : b ∈ fnBlocks S) : pl S b = fnAddr ((fnBlocks S).idxOf b) := by
  simp [pl, Nat.not_le.2 (fn_lt' S hf), fn_ne_kill S hf, hf]

theorem idx_lt {b : Nat} (hb : b ∈ lowBlocks S) : (lowBlocks S).idxOf b < 84 :=
  lowBlocks_length S ▸ List.idxOf_lt_length_of_mem hb

theorem idx_inj' {l : List Nat} {b b' : Nat} (hb : b ∈ l) (hb' : b' ∈ l) (h : l.idxOf b = l.idxOf b') :
    b = b' := by
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb')
  simp only [h] at h1
  exact h1.symm.trans h2

theorem idx_inj {b b' : Nat} (hb : b ∈ lowBlocks S) (hb' : b' ∈ lowBlocks S)
    (h : (lowBlocks S).idxOf b = (lowBlocks S).idxOf b') : b = b' := by
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb')
  simp only [h] at h1
  exact h1.symm.trans h2

/-- Each block's place and extent: `[pl b, pl b + size)`. -/
theorem extent {b : Nat} {blk : Block} (h : (mem S).blocks b = some blk) :
    (base S ≤ b ∧ b - base S < 16 ∧ pl S b = heapAddr (b - base S) ∧ blk.size ≤ 16000) ∨
      (b = S.blk 0 "nauty_kill_request" ∧ pl S b = killAd ∧ blk.size = 64) ∨
      (b ∈ lowBlocks S ∧ pl S b = 4096 * ((lowBlocks S).idxOf b + 1) ∧ blk.size ≤ 4096) ∨
      (b ∈ fnBlocks S ∧ pl S b = fnAddr ((fnBlocks S).idxOf b) ∧ blk.size = 1) := by
  rcases blocks_cases S h with ⟨hb, hk, bs, -, hl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hb, hk, hl, sz, bs, hsz, rfl⟩ |
    ⟨hf, q, rfl⟩
  · exact .inl ⟨hb, hk, by simp [pl, hb], hl⟩
  · exact .inr (.inl ⟨rfl, by simp [pl, Nat.not_le.2 (kill_lt S)], rfl⟩)
  · exact .inr (.inr (.inl ⟨hl, pl_low S hb hk hl, hsz⟩))
  · exact .inr (.inr (.inr ⟨hf, pl_fn S hf, rfl⟩))

theorem consistent : Consistent (mem S) (pl S) := by
  have hha : ∀ k, heapAddr k = 2 ^ 20 * (k + 1) + 2 ^ 20 * (k / 15) := fun _ => rfl
  have hka : killAd = 2 ^ 20 * 16 := rfl
  have hfa : ∀ i, fnAddr i = 2 ^ 19 + 8 * (i + 1) := fun _ => rfl
  have hab : addrBound = 2 ^ 47 := rfl
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by cases hc⟩
  · rcases blocks_cases S hb with ⟨hb₁, hk, bs, -, hl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hb₁, hk, hl, sz, bs, hsz, rfl⟩ |
      ⟨hf, q, rfl⟩
    · have hpl : pl S b = heapAddr (b - base S) := by simp [pl, hb₁]
      refine Block.placed_of_le (Nat.mod_one _) ?_ ?_ ?_
      · rw [hpl, hha]; omega
      · have h15 : b - base S < 16 := hk
        simp only [heapBlk, mkBlk]; rw [hpl, hha, hab]; omega
      · intro a ha; simp only [heapBlk, mkBlk, Option.some.injEq] at ha; rw [hpl, ha]
    · have hpl : pl S (S.blk 0 "nauty_kill_request") = killAd := by simp [pl, Nat.not_le.2 (kill_lt S)]
      refine Block.placed_of_le ?_ ?_ ?_ ?_
      · rw [hpl, hka]; rfl
      · rw [hpl, hka]; omega
      · simp only [killBlk, mkBlk]; rw [hpl, hka, hab]; omega
      · intro a ha; simp only [killBlk, mkBlk, Option.some.injEq] at ha; rw [hpl, ha]
    · have hi := idx_lt S hl
      rw [pl_low S hb₁ hk hl]
      refine Block.placed_of_le ?_ (by omega) ?_ (fun a ha => by simp [mkBlk] at ha)
      · show 4096 * ((lowBlocks S).idxOf b + 1) % 8 = 0; omega
      · show 4096 * ((lowBlocks S).idxOf b + 1) + sz ≤ addrBound; rw [hab]; omega
    · have hi := fn_idx_lt S hf
      rw [pl_fn S hf, hfa]
      refine Block.placed_of_le ?_ (by omega) ?_ (fun a ha => by simp [fnBlock] at ha)
      · show (2 ^ 19 + 8 * ((fnBlocks S).idxOf b + 1)) % 8 = 0; omega
      · show 2 ^ 19 + 8 * ((fnBlocks S).idxOf b + 1) + 1 ≤ addrBound; rw [hab]; omega
  · have hne' : @Ne Nat b b' := hne
    rcases extent S hb with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rcases extent S hb' with ⟨h1', h2', h3', h4'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
    all_goals (try simp only [hha, hka, hfa] at h2 h3 h2' h3')
    all_goals (try have := idx_lt S h1)
    all_goals (try have := idx_lt S h1')
    all_goals (try have := fn_idx_lt S h1)
    all_goals (try have := fn_idx_lt S h1')
    all_goals (try rw [h3]) <;> (try rw [h2]) <;> (try rw [h3']) <;> (try rw [h2'])
    all_goals first
      | omega
      | exact absurd (h1.trans h1'.symm) hne
      | (have : (lowBlocks S).idxOf b ≠ (lowBlocks S).idxOf b' := fun e => hne (idx_inj S h1 h1' e)
         omega)
      | (have : (fnBlocks S).idxOf b ≠ (fnBlocks S).idxOf b' := fun e => hne (idx_inj' h1 h1' e)
         omega)

theorem blk_died {b : Nat} {blk : Block} (h : (mem S).blocks b = some blk) : blk.died = none := by
  rcases blocks_cases S h with ⟨-, -, _, -, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, -, _, _, -, rfl⟩ | ⟨-, _, rfl⟩ <;> rfl

theorem blk_exposed {b : Nat} {blk : Block} (h : (mem S).blocks b = some blk) : blk.exposed = blk.shared := by
  rcases blocks_cases S h with ⟨-, -, _, -, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, -, _, _, -, rfl⟩ | ⟨-, _, rfl⟩ <;> rfl

theorem blocks_none {b : Nat} (hb : base S + 16 ≤ b) : NonVacuous.blocks S b = none := by
  have h1 : base S ≤ b := by omega
  have h2 : ¬ b - base S < 16 := by omega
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
  ambFresh := (mem_amb S).1
  ambAdj := (mem_amb S).2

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
theorem tabBytes_pos (x : String) : 0 < (tabBytes x).length := by
  unfold tabBytes
  split
  · rw [len_bit]; decide
  · split
    · rw [len_left]; decide
    · split
      · decide
      · rw [len_count]; decide

theorem allTables : AllTables S (mem S) := by
  refine ⟨fun u hu => ⟨?_, ?_, ?_⟩, fun b hb => ?_, fun b hb => ?_,
    fnBlocks_of S fun q hq => blocks_fn S hq⟩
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
  · exact Nat.lt_of_lt_of_le (const_lt S hb) (Nat.le_add_right _ 16)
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
    · exact ⟨_, blocks_tab S hq, rfl, tabBytes_pos q.2⟩
    · exact ⟨_, blocks_kill S, rfl, by decide⟩

/-! ## The heap apart, the scratch arrays unallocated -/

/-- The heap's blocks, `H.g` first: `base S` plus these. -/
def heapIdx : List Nat := [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem heap_eq : (H S).g :: heapBlocks (H S) = heapIdx.map (base S + ·) := rfl

theorem heap_mem {b : Nat} (hb : b ∈ (H S).g :: heapBlocks (H S)) : base S ≤ b ∧ b < base S + 16 := by
  rw [heap_eq] at hb
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
  have : k < 16 := (by decide : ∀ k ∈ heapIdx, k < 16) k hk
  omega

/-- **`HeapApart` holds.** -/
theorem heapApart : HeapApart S (H S) := by
  refine ⟨?_, fun b hb => ⟨fun hs => ?_, fun hc => ?_⟩, staticBlocks_nodup S, staticBlocks_not_const S⟩
  · rw [heap_eq]
    exact List.pairwise_map.2 ((by decide : heapIdx.Nodup).imp fun h e => h (Nat.add_left_cancel e))
  · exact absurd (static_lt S hs) (Nat.not_lt.2 (heap_mem S hb).1)
  · exact absurd (const_lt S hc) (Nat.not_lt.2 (heap_mem S hb).1)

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
    exact ⟨zeroStatic S (dyn_static S _ hb) (not_special_dyn S hb) 8 (by decide) (Nat.dvd_refl 8) false,
      .inr (zeroStatic S (dyn_static S _ hp) (not_special_dyn S hp) 8 (by decide) (Nat.dvd_refl 8) false)⟩
  · have hd : b ∈ dynBlocks S nV Dyns.none := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl
      · exact hp
      · exact hb
    obtain ⟨c, hc⟩ := blocks_low S (dyn_static S _ hd)
    rw [mem_blocks, hc] at hg; cases hg; rfl

theorem dynsReady : DynsReady nV Dyns.none := by
  intro e he b cap hs
  simp only [dynTable, Dyns.none, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> cases hs

theorem writes_dyn : Writes S (mem S) (dynBlocks S nV Dyns.none) := fun b hb =>
  ⟨fun _ hg => writable_of S (.inl (dyn_static S b hb)) hg, staticBlocks_not_const S b (dyn_static S b hb)⟩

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
/-! ## `fmperm`'s precondition -/

theorem isPerm_lab : IsPerm nV st.lab := by
  have hl : st.lab = (List.range nV).toArray := rfl
  have hi : ∀ i, i < nV → st.lab[i]! = i := fun i h => by
    rw [hl, getElem!_pos _ i (by simpa using h)]; simp
  exact ⟨by rw [hl]; simp, fun i h => by rw [hi i h]; exact h, fun i j h1 h2 e => by rwa [hi i h1, hi j h2] at e⟩

/-- **`FmpermSpec`'s precondition holds** (v17: `1 ≤ n`, `fix` and `mcr` at
word offsets of one block): `perm` is `lab`, the root's identity, and `fix`
and `mcr` are the workspace's first two sets, at offsets 0 and 16. The
precondition is `FmpermSpec`'s own, read off its unfolding to `OpenSpec`
(`rfl`), so an edit of the Spec's text breaks this proof, not a copy of it. -/
theorem fmpermPre (E : EnvSpec) (I W : State × List Event → Prop) :
    ∃ Pre Post, FmpermSpec S E I W nV st.lab (H S).lab (H S).work 0 16 Dyns.none =
        VerifiedCC.Logic.VCG.OpenSpec L E I W uNautil (fd uNautil "fmperm") (fb uNautil "fmperm") Pre Post ∧
      MemOK (mem S) ∧ ∀ log, Pre log [pb (H S).lab, .ptr (.blk (H S).work 0 .whole),
        .ptr (.blk (H S).work 16 .whole), iv (mw nV), iv nV] (mem S) := by
  have hw : Graphs.words nV = 2 := words_nV
  have hwork : (H S).work = base S + 14 := rfl
  refine ⟨?Pre, ?Post, ?eq, memOK S, fun _ => ?pre⟩
  case eq => unfold FmpermSpec ASpec ASpecD; rfl
  case pre =>
  refine ⟨allTables S, ⟨allTables S, ⟨argIs_pb _ _, ⟨_, rfl, .inl rfl⟩, ⟨_, rfl, .inl rfl⟩, rfl, rfl,
      trivial⟩, by decide, by decide, (nautyState S).lab, isPerm_lab, ?_, Nat.dvd_zero 8, by decide, ?_,
      by simp [H], by rw [hw]; exact .inl (by decide), ?_⟩, dynsAt S, dynsReady, writes_dyn S, fun b hb => ?_, fun b hb => ?_⟩
  · rw [hwork, hw]
    exact hlive S 14 (by decide) (by rw [zeroAt 14 rfl]; decide) (by decide)
  · intro b hb
    rw [List.mem_singleton] at hb; subst hb
    exact ⟨fun blk hg => writable_of S (b := (H S).work) (.inr (Nat.le_add_right _ _)) (by rw [mem_blocks] at hg; exact hg),
      fun hc => absurd (const_lt S hc) (Nat.not_lt.2 (Nat.le_add_right _ _))⟩
  · intro b' hb' hd
    have h1 := static_lt S (dyn_static S b' hd)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    have hl : (H S).lab = base S := rfl
    rcases hb' with e | e
    · rw [e, hl] at h1; generalize base S = B at h1; exact Nat.lt_irrefl B h1
    · rw [e, hwork] at h1; generalize base S = B at h1; exact absurd h1 (Nat.not_lt.2 (Nat.le_add_right B 14))
  · exact Nat.lt_of_lt_of_le (static_lt S (dyn_static S b hb)) (Nat.le_add_right _ _)
  · exact Nat.lt_of_lt_of_le (static_lt S hb) (Nat.le_add_right _ _)

/-- info: 'LvccNautyProofs.Top.NonVacuousSearch.fmpermPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fmpermPre

/-- info: 'LvccNautyProofs.Top.NonVacuousSearch.recoverPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recoverPre
/-- info: 'LvccNautyProofs.Top.NonVacuousSearch.nodePre_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nodePre_first
/-- info: 'LvccNautyProofs.Top.NonVacuousSearch.nodePre_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nodePre_root

end LvccNautyProofs.Top.NonVacuousSearch

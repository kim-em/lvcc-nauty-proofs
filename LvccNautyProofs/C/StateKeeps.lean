/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.StateFrame
import TrackerTheorems.Logic.Keeps

/-!
# The search state across a body's return (`Keeps`)

A body's return gives `Keeps m M` from its frame's entry memory `m`: every
block below `m.next` is kept, the blocks the call allocated are dead and
private, and the choices are as they were. A pointer's meaning
(`Mem.norm`) may still move: a dead block of the call has a size where
`m` had none. It moves only for a pointer to a block that is not one of
`m`'s, so `PtrTo` to a block below `m.next` is kept (`PtrTo.keeps`).

`NautyState.keeps`: the search state is kept, given that its heap blocks
and the statics are blocks of `m` (`hlt`, `hslt`; v17 item 15, interim
hypotheses).
-/

namespace LvccNautyProofs.C

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LvccNautyProofs.Spec

section
variable {m M : Mem} (hK : Keeps m M) (hfr : Mem.Fresh m)
include hK

theorem Keeps.choiceOf (i : Nat) : M.choiceOf i = m.choiceOf i := by
  have e := hK.rest
  have e1 : M.ambChoice = m.ambChoice := by have := congrArg Mem.ambChoice e; simpa using this
  have e2 : M.ambRep = m.ambRep := by have := congrArg Mem.ambRep e; simpa using this
  unfold Mem.choiceOf; rw [e1, e2]

include hfr in
theorem Keeps.aliveB (x : BlockId) : M.aliveB x = m.aliveB x := by
  by_cases hx : x < m.next
  · unfold Mem.aliveB; rw [hK.old x hx]
  · have hn : m.blocks x = none := hfr x (Nat.le_of_not_lt hx)
    unfold Mem.aliveB; rw [hn]
    cases hb : M.blocks x with
    | none => rfl
    | some blk => exact (hK.dead x blk (Nat.le_of_not_lt hx) hb).1

theorem Keeps.blockSize {x : BlockId} (hx : x < m.next) : M.blockSize x = m.blockSize x := by
  unfold Mem.blockSize; rw [hK.old x hx]

include hfr in
/-- **A pointer to a block of `m` points there after the return.** -/
theorem PtrTo.keeps {q : Ptr} {b : BlockId} {off : Nat} (hb : b < m.next) (h : PtrTo m q b off) :
    PtrTo M q b off := by
  have hc := Keeps.choiceOf hK
  have ha := Keeps.aliveB hK hfr
  rcases h with h | ⟨rfl, b₁, i, hne, rfl, hci⟩
  · left
    cases q with
    | blk => simpa [Mem.norm] using h
    | addr => simp [Mem.norm] at h
    | amb b₁ b₂ i s =>
      simp only [Mem.norm] at h ⊢
      rw [hc i, ha b₁, ha b₂]
      cases hci : m.choiceOf i with
      | some c =>
        rw [hci] at h
        cases c with
        | true => exact h
        | false =>
          have hb₁ : b₁ = b := by simp only [Ptr.blk.injEq] at h; exact h.1
          subst hb₁; rw [Keeps.blockSize hK hb]; exact h
      | none =>
        rw [hci] at h
        by_cases h2 : m.aliveB b₂ = true
        · simp only [h2, ↓reduceIte] at h ⊢; exact h
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
          have hb₁ : b₁ = b := by simp only [Ptr.blk.injEq] at h; exact h.1
          subst hb₁; rw [Keeps.blockSize hK hb]; exact h
  · exact .inr ⟨rfl, b₁, i, hne, rfl, by rw [hc i]; exact hci⟩

include hfr in
/-- **A pointer cell of `m` pointing to a block of `m`** still does. -/
theorem PtrToAt.keeps {slot : BlockId} {o : Nat} {b : BlockId} {off : Nat} (hs : slot < m.next) (hb : b < m.next)
    (h : PtrToAt m slot o b off) : PtrToAt M slot o b off := by
  obtain ⟨q, h1, h2⟩ := h
  exact ⟨q, by unfold ptrCellAt at h1 ⊢; rw [hK.old slot hs]; exact h1, PtrTo.keeps hK hfr hb h2⟩

/-- The blocks the call allocated. -/
abbrev newBlocks (m M : Mem) : List BlockId := List.range' m.next (M.next - m.next)

include hfr in
theorem Keeps.blocksFrame : BlocksFrame m M (newBlocks m M) := by
  intro b hb
  by_cases hx : b < m.next
  · exact hK.old b hx
  · have hle : M.next ≤ b := by
      refine Nat.le_of_not_lt fun hc => hb ?_
      exact List.mem_range'_1.mpr ⟨Nat.le_of_not_lt hx, by have := hK.next_le; omega⟩
    rw [hK.fresh b hle, hfr b (Nat.le_trans hK.next_le hle)]
end

theorem notin_new {m M : Mem} {b : BlockId} (hb : b < m.next) : b ∉ newBlocks m M := by
  intro h; exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (List.mem_range'_1.mp h).1 hb)

section
variable {L : Linked} {S : NautyLink L}

/-- **The search state after a return** (`Keeps`), its heap blocks and the
statics blocks of the entry memory (v17 item 15; `hlt`, `hslt` interim). -/
theorem NautyState.keeps {m M : Mem} {H : Heap} {inf n : Nat} {ctx : Hex.GraphIso.Nauty.Ctx n}
    {st : Hex.GraphIso.Nauty.Search n} (hs : NautyState S m H inf ctx st) (hK : Keeps m M) (hfr : Mem.Fresh m)
    (hlt : ∀ b ∈ H.g :: heapBlocks H, b < m.next) (hslt : ∀ b ∈ staticBlocks S, b < m.next) :
    NautyState S M H inf ctx st := by
  have hF := Keeps.blocksFrame hK hfr
  have hS : ∀ s, s ∈ statics0 → S.blk 0 s < m.next := fun s h => hslt _ (static_mem h)
  have hSn : ∀ s, s ∈ statics0 → S.blk 0 s ∉ newBlocks m M := fun s h => notin_new (hS s h)
  have hHl : ∀ b, b ∈ H.g :: heapBlocks H → b < m.next := hlt
  have hHn : ∀ b, b ∈ H.g :: heapBlocks H → b ∉ newBlocks m M := fun b h => notin_new (hlt b h)
  have hP : ∀ s b, s ∈ statics0 → b ∈ H.g :: heapBlocks H → ∀ {off}, PtrToAt m (S.blk 0 s) 0 b off →
      PtrToAt M (S.blk 0 s) 0 b off := fun s b h1 h2 _ h => PtrToAt.keeps hK hfr (hS s h1) (hlt b h2) h
  have hmem : ∀ q ∈ H.tcells, q.1 ∈ H.g :: heapBlocks H ∧ q.2 ∈ H.g :: heapBlocks H := fun q hq =>
    ⟨List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, by simp⟩)),
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, by simp⟩))⟩
  have hX := fun b (h1 : b ∈ [H.g, H.lab, H.ptn, H.orbits, H.canong, H.stats, H.active, H.fixedpts, H.firstcode,
      H.canoncode, H.firsttc, H.firstlab, H.canonlab, H.workperm, H.work, H.dw]) =>
    (show b ∈ H.g :: heapBlocks H by
      rcases List.mem_cons.mp h1 with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have hkb : S.blk 0 "nauty_kill_request" < m.next := by
    obtain ⟨blk, hb, -⟩ := hs.kill.1
    exact Nat.lt_of_not_le fun h' => by rw [hfr _ h'] at hb; cases hb
  have hNext : ∀ {b : BlockId} {off : Nat} {c : Option BlockId}, b ∈ H.g :: heapBlocks H ∨ b = S.blk 0 "tcnode0" →
      (∀ x, c = some x → x ∈ H.g :: heapBlocks H) → NextAt m b off c → NextAt M b off c := by
    intro b off c hb hc h
    have hbl : b < m.next := by
      rcases hb with hb | rfl
      · exact hlt b hb
      · exact hS "tcnode0" (by decide)
    cases c with
    | none => exact NullAt.frame hF (notin_new hbl) h
    | some x => exact PtrToAt.keeps hK hfr hbl (hlt x (hc x rfl)) h
  exact
    { n_eq := CellsAt.frame hF (hSn "n" (by decide)) hs.n_eq
      m_eq := CellsAt.frame hF (hSn "m" (by decide)) hs.m_eq
      g := ⟨hP "g" _ (by decide) (hX _ (by simp)) hs.g.1, RowsAt.frame hF (hHn _ (hX _ (by simp))) hs.g.2⟩
      canong := ⟨hP "canong" _ (by decide) (hX _ (by simp)) hs.canong.1,
        RowsBelow.frame hF (hHn _ (hX _ (by simp))) hs.canong.2⟩
      orbits := ⟨hP "orbits" _ (by decide) (hX _ (by simp)) hs.orbits.1,
        NatsAt.frame hF (hHn _ (hX _ (by simp))) hs.orbits.2⟩
      stats := PtrAt.frame hF (hSn "stats" (by decide)) hs.stats
      defltwork := hP "defltwork" _ (by decide) (hX _ (by simp)) hs.defltwork
      grpsize := ⟨let ⟨x, hx⟩ := hs.grpsize.1; ⟨x, CellsAt.frame hF (hHn _ (hX _ (by simp))) hx⟩,
        let ⟨k, hk, hi⟩ := hs.grpsize.2; ⟨k, hk, CellsAt.frame hF (hHn _ (hX _ (by simp))) hi⟩⟩
      lab := NatsAt.frame hF (hHn _ (hX _ (by simp))) hs.lab
      ptn := PtnAt.frame hF (hHn _ (hX _ (by simp))) hs.ptn
      active := ⟨hP "active" _ (by decide) (hX _ (by simp)) hs.active.1,
        SetAt.frame hF (hHn _ (hX _ (by simp))) hs.active.2⟩
      fixedpts := ⟨hP "fixedpts" _ (by decide) (hX _ (by simp)) hs.fixedpts.1,
        SetAt.frame hF (hHn _ (hX _ (by simp))) hs.fixedpts.2⟩
      firstcode := ⟨hP "firstcode" _ (by decide) (hX _ (by simp)) hs.firstcode.1,
        CellsFrom.frame hF (hHn _ (hX _ (by simp))) hs.firstcode.2⟩
      canoncode := ⟨hP "canoncode" _ (by decide) (hX _ (by simp)) hs.canoncode.1,
        CellsFrom.frame hF (hHn _ (hX _ (by simp))) hs.canoncode.2⟩
      firsttc := ⟨hP "firsttc" _ (by decide) (hX _ (by simp)) hs.firsttc.1,
        CellsFrom.frame hF (hHn _ (hX _ (by simp))) hs.firsttc.2⟩
      firstlab := ⟨hP "firstlab" _ (by decide) (hX _ (by simp)) hs.firstlab.1,
        NatsIf.frame hF (hHn _ (hX _ (by simp))) hs.firstlab.2⟩
      canonlab := ⟨hP "canonlab" _ (by decide) (hX _ (by simp)) hs.canonlab.1,
        NatsIf.frame hF (hHn _ (hX _ (by simp))) hs.canonlab.2⟩
      workperm := ⟨hP "workperm" _ (by decide) (hX _ (by simp)) hs.workperm.1,
        LiveAt.frame hF (hHn _ (hX _ (by simp))) hs.workperm.2⟩
      store := ⟨hP "workspace" _ (by decide) (hX _ (by simp)) hs.store.1,
        hP "worktop" _ (by decide) (hX _ (by simp)) hs.store.2.1,
        hP "fmptr" _ (by decide) (hX _ (by simp)) hs.store.2.2.1, hs.store.2.2.2.1,
        hs.store.2.2.2.2.1, StoreAt.frame hF (hHn _ (hX _ (by simp))) hs.store.2.2.2.2.2.1,
        LiveAt.frame hF (hHn _ (hX _ (by simp))) hs.store.2.2.2.2.2.2.1,
        fun b₁ b₁' i j s s' h1 h2 => by
          rw [keeps_ambRep hK]
          exact hs.store.2.2.2.2.2.2.2 b₁ b₁' i j s s'
            (by rwa [ptrCellAt_frame hF (hSn "workspace" (by decide))] at h1)
            (by rwa [ptrCellAt_frame hF (hSn "fmptr" (by decide))] at h2)⟩
      samerows := CellsAt.frame hF (hSn "samerows" (by decide)) hs.samerows
      comp_canon := CellsAt.frame hF (hSn "comp_canon" (by decide)) hs.comp_canon
      eqlev_first := CellsAt.frame hF (hSn "eqlev_first" (by decide)) hs.eqlev_first
      eqlev_canon := CellsAt.frame hF (hSn "eqlev_canon" (by decide)) hs.eqlev_canon
      gca_first := CellsAt.frame hF (hSn "gca_first" (by decide)) hs.gca_first
      gca_canon := CellsAt.frame hF (hSn "gca_canon" (by decide)) hs.gca_canon
      canonlevel := CellsAt.frame hF (hSn "canonlevel" (by decide)) hs.canonlevel
      noncheaplevel := CellsAt.frame hF (hSn "noncheaplevel" (by decide)) hs.noncheaplevel
      allsamelevel := CellsAt.frame hF (hSn "allsamelevel" (by decide)) hs.allsamelevel
      cosetindex := CellsAt.frame hF (hSn "cosetindex" (by decide)) hs.cosetindex
      stabvertex := CellsAt.frame hF (hSn "stabvertex" (by decide)) hs.stabvertex
      invarsuclevel := let ⟨v, hv⟩ := hs.invarsuclevel; ⟨v, CellsAt.frame hF (hSn "invarsuclevel" (by decide)) hv⟩
      invapplics := let ⟨v, hv⟩ := hs.invapplics; ⟨v, CellsAt.frame hF (hSn "invapplics" (by decide)) hv⟩
      invsuccesses := let ⟨v, hv⟩ := hs.invsuccesses; ⟨v, CellsAt.frame hF (hSn "invsuccesses" (by decide)) hv⟩
      numnodes := CellsAt.frame hF (hHn _ (hX _ (by simp))) hs.numnodes
      tctotal := CellsAt.frame hF (hHn _ (hX _ (by simp))) hs.tctotal
      canupdates := CellsAt.frame hF (hHn _ (hX _ (by simp))) hs.canupdates
      numbadleaves := CellsAt.frame hF (hHn _ (hX _ (by simp))) hs.numbadleaves
      numorbits := CellsAt.frame hF (hHn _ (hX _ (by simp))) hs.numorbits
      numgenerators := CellsAt.frame hF (hHn _ (hX _ (by simp))) hs.numgenerators
      errstatus := CellsAt.frame hF (hHn _ (hX _ (by simp))) hs.errstatus
      maxlevel := fun hl => CellsAt.frame hF (hHn _ (hX _ (by simp))) (hs.maxlevel hl)
      kill := VolIntAt.frame hF (notin_new hkb) hs.kill
      killAddr := fun blk h => hs.killAddr blk (by rw [hK.old _ hkb] at h; exact h)
      chain := ⟨hNext (.inr rfl) (fun x hx => by
          cases ht : H.tcells with
          | nil => rw [ht] at hx; cases hx
          | cons q t =>
            rw [ht] at hx; simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
            exact hx ▸ (hmem q (by rw [ht]; exact List.mem_cons_self)).1) hs.chain.1,
        fun i hi => ⟨hNext (.inl (hmem _ (List.getElem_mem hi)).1) (fun x hx => by
            cases hj : H.tcells[i + 1]? with
            | none => rw [hj] at hx; cases hx
            | some q =>
              rw [hj] at hx; simp only [Option.map_some, Option.some.injEq] at hx
              exact hx ▸ (hmem q (List.mem_of_getElem? hj)).1) (hs.chain.2 i hi).1,
          PtrToAt.keeps hK hfr (hlt _ (hmem _ (List.getElem_mem hi)).1) (hlt _ (hmem _ (List.getElem_mem hi)).2)
            (hs.chain.2 i hi).2⟩⟩
      dispatch := DispatchAt.frame S hF (hSn "dispatch" (by decide)) hs.dispatch
      options := OptionsAt.frame S hF (fun s hs' => hSn s (by revert s; decide)) hs.options
      tcells := fun q hq => ⟨LiveAt.frame hF (hHn _ (hmem q hq).1) (hs.tcells q hq).1,
        LiveAt.frame hF (hHn _ (hmem q hq).2) (hs.tcells q hq).2⟩
      unshared := fun b hb blk' h => by
        rw [hK.old b (hslt b hb)] at h; exact hs.unshared b hb blk' h
      writable := fun b hb blk' h => by
        have hl : b < m.next := by
          rcases List.mem_append.mp hb with h' | h'
          · exact hslt b h'
          · exact hlt b (List.mem_cons_of_mem _ h')
        rw [hK.old b hl] at h; exact hs.writable b hb blk' h
      lt := fun b hb => Nat.lt_of_lt_of_le (hs.lt b hb) hK.next_le
      statsLive := LiveAt.frame hF (hHn _ (hX _ (by simp))) hs.statsLive
      chainLive := fun b hb => let ⟨nb, x, hl, hx⟩ := hs.chainLive b hb
        ⟨nb, x, HeapLive.frame hF (hHn b (chain_heap hb)) hl, hx⟩
      dyns := fun e he => let ⟨cap, h⟩ := hs.dyns e he
        have d := dyn_mem he
        ⟨cap, DynAt.frameSome hF (hP _ _ d.1 d.2.2.2.2) (hSn _ d.2.1) (shape_of_frame hF (hHn _ d.2.2.2.2)) h⟩
      allocM := let ⟨v, hv, h1⟩ := hs.allocM; ⟨v, CellsAt.frame hF (hSn "alloc_m" (by decide)) hv, h1⟩ }

end

end LvccNautyProofs.C

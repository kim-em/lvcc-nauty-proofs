/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Specs
import TrackerTheorems.VCG.CallFrame
import TrackerTheorems.Logic.CallIn
import LvccNautyProofs.C.CallFrameSteps

/-!
# A callee's precondition at the call memory, and a caller's postcondition
at its return

A caller's body calls with its parameters pushed: the call memory has the
caller's entry memory's blocks below its `next` (`ChainB.blocks_lt`) and its
choices (`ChainB.choice`); its return frees its parameters' blocks. Every
predicate the specifications state of a block depends only on that block
(`_of_blocks`, following WP5's `DenseTop`), and `PtrTo` of a live block of
positive size at offset 0 (a `DYNALLOC1` array's pointer) also on the
choices (`SameChoice`). `dynsAt_of_blocks` and `writes_of_blocks` move the
scratch arrays' state given its blocks (`dynBlocks`) agree.

`CallFrame` (Spec v16) and lvcc's `KeepsOn` are the same fields
(`callFrame_of_keepsOn`, `keepsOn_of_callFrame`), with the ambiguity classes kept
(lvcc v17's `KeepsOn` lets them merge; `CallFrame` does not).
-/

namespace LvccNautyProofs.Spec

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic Hex.GraphIso.Nauty

/-- A call's frame keeps the ambiguity classes (`CallFrame.rest`). -/
theorem CallFrame.ambRep_eq {m M : Mem} {bs : List BlockId} {cs : List PlaceCon} (h : CallFrame m M bs cs) :
    M.ambRep = m.ambRep := by
  have e := congrArg Mem.ambRep h.rest; simpa only [callRest] using e

/-- `KeepsH` keeps the ambiguity classes (`keepRest`). -/
theorem keepsH_ambRep {m M : Mem} (h : KeepsH m M) : M.ambRep = m.ambRep := by
  have e := congrArg Mem.ambRep h.rest; simpa only [keepRest] using e

/-- lvcc's `KeepsOn` (v17: ambiguity classes may merge) is `CallFrame` when the classes
are kept. -/
theorem callFrame_of_keepsOn {m M : Mem} {bs : List BlockId} {cs : List PlaceCon}
    (h : VerifiedCC.Logic.KeepsOn m M bs cs) (hr : M.ambRep = m.ambRep) : CallFrame m M bs cs :=
  ⟨h.next_le, h.old, h.shape, h.dead, h.priv, h.fresh, h.clock_le, h.ambNext_le, h.choice, h.cons, by
    have e := h.rest; simp only [VerifiedCC.Logic.callRest] at e; rw [← hr] at e; exact e⟩

theorem keepsOn_of_callFrame {m M : Mem} {bs : List BlockId} {cs : List PlaceCon}
    (h : CallFrame m M bs cs) : VerifiedCC.Logic.KeepsOn m M bs cs :=
  have hr := h.ambRep_eq
  ⟨h.next_le, h.old, h.shape, h.dead, h.priv, h.fresh, h.clock_le, h.ambNext_le, h.choice,
    fun i j e => by rw [hr]; exact e,
    fun i c e => by simp only [Mem.choiceOf, hr] at e ⊢; exact h.choice _ _ e, h.cons, by
    have e := h.rest; simp only [VerifiedCC.Logic.callRest]; rw [← hr]; exact e⟩

/-- Two memories with the same choices. -/
structure SameChoice (m M : Mem) : Prop where
  choice : M.ambChoice = m.ambChoice
  rep : M.ambRep = m.ambRep

theorem lt_of_some {m : Mem} (hfr : Mem.Fresh m) {b : BlockId} {blk : Block} (h : m.blocks b = some blk) :
    b < m.next := Nat.lt_of_not_le fun hle => by rw [hfr b hle] at h; cases h

theorem LiveAt.lt {m : Mem} (hfr : Mem.Fresh m) {b : BlockId} {sz al : Nat} (h : LiveAt m b sz al) : b < m.next := by
  obtain ⟨blk, hb, -⟩ := h; exact lt_of_some hfr hb

theorem CellsAt.lt {m : Mem} (hfr : Mem.Fresh m) {b : BlockId} {off w : Nat} {sg : Bool} {cs : List Int}
    (h : CellsAt m b off w sg cs) : b < m.next := h.1.lt hfr

section
variable {m M : Mem} {b : BlockId} (he : M.blocks b = m.blocks b)
include he

theorem liveAt_of_blocks {sz al : Nat} (h : LiveAt m b sz al) : LiveAt M b sz al := by
  obtain ⟨blk, h1, h2⟩ := h; exact ⟨blk, he.trans h1, h2⟩

theorem liveObj_of_blocks {sz : Nat} (h : LiveObj m b sz) : LiveObj M b sz := by
  obtain ⟨blk, h1, h2⟩ := h; exact ⟨blk, he.trans h1, h2⟩

theorem cellValAt_of_blocks (off w : Nat) (sg : Bool) (al : Nat) : cellValAt M b off w sg al = cellValAt m b off w sg al := by
  unfold cellValAt; rw [he]

theorem ptrCellAt_of_blocks (off al : Nat) : ptrCellAt M b off al = ptrCellAt m b off al := by
  unfold ptrCellAt; rw [he]

theorem cellsAt_of_blocks {off w : Nat} {sg : Bool} {cs : List Int} (h : CellsAt m b off w sg cs) :
    CellsAt M b off w sg cs :=
  ⟨liveAt_of_blocks he h.1, fun i hi => by rw [cellValAt_of_blocks he]; exact h.2 i hi⟩

theorem natsAt_of_blocks {off : Nat} {a : Array Nat} (h : NatsAt m b off a) : NatsAt M b off a := by
  obtain ⟨cs, h1, h2⟩ := h; exact ⟨cs, cellsAt_of_blocks he h1, h2⟩

theorem ptnAt_of_blocks {inf off : Nat} {a : Array Nat} (h : PtnAt m inf b off a) : PtnAt M inf b off a := by
  obtain ⟨cs, h1, h2⟩ := h; exact ⟨cs, cellsAt_of_blocks he h1, h2⟩

theorem setAt_of_blocks {n off : Nat} {s : VSet n} (h : SetAt m n b off s) : SetAt M n b off s := by
  obtain ⟨ws, h1, h2⟩ := h; exact ⟨ws, cellsAt_of_blocks he h1, h2⟩

theorem rowsAt_of_blocks {n off : Nat} {g : Array (VSet n)} (h : RowsAt m n b off g) : RowsAt M n b off g :=
  ⟨h.1, fun i hi => setAt_of_blocks he (h.2 i hi)⟩

theorem bitTab_of_blocks (h : BitTab m b) : BitTab M b :=
  ⟨liveObj_of_blocks he h.1, fun i hi => by rw [cellValAt_of_blocks he]; exact h.2 i hi⟩

theorem countTab_of_blocks (h : CountTab m b) : CountTab M b :=
  ⟨liveObj_of_blocks he h.1, fun i hi => by rw [cellValAt_of_blocks he]; exact h.2 i hi⟩

theorem writableAt_of_blocks (h : WritableAt m b) : WritableAt M b := fun blk e => h blk (he ▸ e)

end

theorem allTables_of_blocks {L : Linked} {S : NautyLink L} {m M : Mem}
    (he : ∀ b ∈ constBlocks S, M.blocks b = m.blocks b) (hn : m.next ≤ M.next) (h : AllTables S m) :
    AllTables S M := by
  have hc : ∀ u, u < 3 → ∀ x ∈ ["bit", "leftbit", "bytecount"], S.blk u x ∈ constBlocks S := fun u hu x hx => by
    unfold constBlocks
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨u, List.mem_range.2 hu, List.mem_map.2 ⟨x, hx, rfl⟩⟩)
  refine ⟨fun u hu => ⟨bitTab_of_blocks (he _ (hc u hu _ (by simp))) (h.1 u hu).1,
    (h.1 u hu).2.1.of_blocks (he _ (hc u hu _ (by simp))),
    countTab_of_blocks (he _ (hc u hu _ (by simp))) (h.1 u hu).2.2⟩, fun b hb => Nat.lt_of_lt_of_le (h.2 b hb) hn⟩

theorem SameChoice.choiceOf {m M : Mem} (hA : SameChoice m M) (i : Nat) : M.choiceOf i = m.choiceOf i := by
  unfold Mem.choiceOf; rw [hA.choice, hA.rep]

/-- `PtrTo` of a live block of positive size, at offset 0, by the block and the choices. -/
theorem ptrTo_of_blocks {m M : Mem} (hA : SameChoice m M) {q : Ptr} {b : BlockId} {sz al : Nat} (hsz : 0 < sz)
    (hl : LiveAt m b sz al) (h : PtrTo m q b 0) : PtrTo M q b 0 := by
  have hco := hA.choiceOf
  obtain ⟨blk, hb, hal, -, hsz', -⟩ := hl
  have hbs : m.blockSize b ≠ 0 := by
    have e : m.blockSize b = blk.size := by unfold Mem.blockSize; rw [hb]
    omega
  have hab : m.aliveB b = true := by simp only [Mem.aliveB, hb, hal]
  rcases h with h | ⟨-, b₁, i, hne, rfl, hci⟩
  · cases q with
    | amb b₁ b₂ i s =>
      simp only [Mem.norm] at h
      cases hc : m.choiceOf i with
      | some c =>
        cases c with
        | false =>
          rw [hc] at h; simp only [Ptr.blk.injEq] at h
          obtain ⟨rfl, h, -⟩ := h; exact absurd h hbs
        | true => left; simp only [Mem.norm, hco, hc]; rw [hc] at h; exact h
      | none =>
        rw [hc] at h
        by_cases h2 : m.aliveB b₂ = true
        · by_cases h1 : m.aliveB b₁ = true
          · simp [h1, h2] at h
          · simp only [h2, h1, ite_true, Bool.false_eq_true, ite_false] at h
            simp only [Ptr.blk.injEq] at h
            obtain ⟨rfl, -, rfl⟩ := h
            refine .inr ⟨rfl, b₁, i, fun e => h1 (e ▸ hab), rfl, by rw [hco]; exact hc⟩
        · simp only [h2, Bool.false_eq_true, ite_false, Ptr.blk.injEq] at h
          obtain ⟨rfl, h, -⟩ := h; exact absurd h hbs
    | _ => left; simp only [Mem.norm] at h ⊢; exact h
  · exact .inr ⟨rfl, b₁, i, hne, rfl, by rw [hco]; exact hci⟩

theorem dynAt_of_blocks {m M : Mem} (hA : SameChoice m M) {bp bsz : BlockId} {w : Nat} {st : Option (BlockId × Nat)}
    (hw : 0 < w) (hbp : M.blocks bp = m.blocks bp) (hbs : M.blocks bsz = m.blocks bsz)
    (hst : ∀ x ∈ (st.map (·.1)).toList, M.blocks x = m.blocks x)
    (h : DynAt m bp bsz w st) : DynAt M bp bsz w st := by
  match st, h with
  | none, h => exact cellsAt_of_blocks hbs h
  | some (blk, cap), ⟨hc, hs, ⟨q, hq, hpq⟩, hl⟩ =>
    have he : M.blocks blk = m.blocks blk := hst blk (by simp)
    exact ⟨hc, cellsAt_of_blocks hbs hs, ⟨q, by rw [ptrCellAt_of_blocks hbp]; exact hq,
      ptrTo_of_blocks hA (Nat.mul_pos hw hc) hl hpq⟩, liveAt_of_blocks he hl⟩

theorem dynsAt_of_blocks {L : Linked} {S : NautyLink L} {m M : Mem} (hA : SameChoice m M) {n : Nat} {d : Dyns}
    (hbl : ∀ x ∈ dynBlocks S n d, M.blocks x = m.blocks x) (h : DynsAt S m n d) : DynsAt S M n d := by
  intro e he
  have hw : 0 < e.2.2.2.1 := by
    simp only [dynTable, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp
  have hin : ∀ x, x ∈ [S.blk e.1 e.2.1, S.blk e.1 e.2.2.1] ++ (e.2.2.2.2.2.map (·.1)).toList → x ∈ dynBlocks S n d :=
    fun x hx => List.mem_flatMap.2 ⟨e, he, hx⟩
  exact dynAt_of_blocks hA hw (hbl _ (hin _ (by simp))) (hbl _ (hin _ (by simp)))
    (fun x hx => hbl _ (hin _ (List.mem_append_right _ hx))) (h e he)

theorem writes_of_blocks {L : Linked} {S : NautyLink L} {m M : Mem} {bs : List BlockId}
    (hbl : ∀ x ∈ bs, M.blocks x = m.blocks x) (h : Writes S m bs) : Writes S M bs := fun b hb =>
  ⟨writableAt_of_blocks (hbl b hb) (h b hb).1, (h b hb).2⟩

/-! ### The return of a body that does not write its caller's blocks -/

/-- **The return's `KeepsH`** from the moved entry memory keeps `ChangesOnly`. -/
theorem sco_keepsH {m m₀ M : Mem} {bs : List BlockId} (h : ChangesOnly m m₀ bs) (hk : KeepsH m₀ M) :
    ChangesOnly m M bs := by
  obtain ⟨cs, hc⟩ := h
  have h2 := VerifiedCC.Logic.KeepsOn.trans (keepsOn_of_callFrame hc) (VerifiedCC.Logic.KeepsOn.of_keepsH hk)
  rw [List.nil_append, List.append_nil] at h2
  exact ⟨cs, callFrame_of_keepsOn h2 ((keepsH_ambRep hk).trans hc.ambRep_eq)⟩

/-- `KeepsH` from the entry memory with constraints added keeps the blocks below its `next` and the choices. -/
theorem keepsH_addCons_blocks {m M : Mem} {cs : List PlaceCon} (h : KeepsH (VerifiedCC.Logic.VCG.addCons m cs) M)
    {b : BlockId} (hb : b < m.next) : M.blocks b = m.blocks b :=
  h.old b hb

theorem keepsH_addCons_choice {m M : Mem} {cs : List PlaceCon} (h : KeepsH (VerifiedCC.Logic.VCG.addCons m cs) M) :
    SameChoice m M := by
  have e := h.rest
  have hc := congrArg Mem.ambChoice e
  have hr := congrArg Mem.ambRep e
  simp only [keepRest, VerifiedCC.Logic.VCG.addCons] at hc hr
  exact ⟨hc, hr⟩

/-- **An allocating specification's postcondition at a return that writes
nothing** (the scratch state unchanged): the frame's return from the entry
memory `m` with constraints added. `hDynLt` is the scratch blocks' bound
(Spec v17 item 7). -/
theorem aspecPost_keepsH {L : Linked} {S : NautyLink L} {n : Nat} {d : Dyns} {m M : Mem} {cs : List PlaceCon}
    (hfr : Mem.Fresh m) (hk : KeepsH (VerifiedCC.Logic.VCG.addCons m cs) M)
    (hDynLt : ∀ b ∈ dynBlocks S n d, b < m.next) (hDA : DynsAt S m n d) (hDR : DynsReady n d)
    (hWr : Writes S m (dynBlocks S n d)) (log : List Event) (bs : List BlockId) :
    (∃ evs, log = log ++ evs ∧ Quiet evs) ∧ DynsAt S M n d ∧ DynsNext n d d ∧ Writes S M (dynBlocks S n d) ∧
      ChangesOnly m M bs := by
  have hbl : ∀ x ∈ dynBlocks S n d, M.blocks x = m.blocks x := fun x hx => keepsH_addCons_blocks hk (hDynLt x hx)
  refine ⟨⟨[], by simp, .nil⟩, dynsAt_of_blocks (keepsH_addCons_choice hk) hbl hDA, ⟨hDR, fun _ _ _ _ h => h⟩,
    writes_of_blocks hbl hWr, ?_⟩
  have h0 := LvccNautyProofs.C.CallFrameSteps.sco_addCons (ChangesOnly.refl hfr bs) cs
  exact sco_keepsH h0 hk

/-! ### A callee's new scratch arrays -/

/-- **Each scratch array the callee allocated is fresh** (Spec v17 item 8, as
ruled): an entry of the next state `d'` not in `d` has its block at or above
`N`, the call memory's `next`. -/
def FreshDyns (n : Nat) (d d' : Dyns) (N : Nat) : Prop :=
  ∀ (i : Nat) (e e' : Nat × String × String × Nat × Nat × Option (BlockId × Nat)),
    (dynTable n d)[i]? = some e → (dynTable n d')[i]? = some e' →
    ∀ b cap, e'.2.2.2.2.2 = some (b, cap) → e.2.2.2.2.2 ≠ some (b, cap) → N ≤ b

theorem opt_fresh {o o' : Option (BlockId × Nat)} {x N : Nat} (h : x ∈ (o'.map (·.1)).toList)
    (hF : ∀ b cap, o' = some (b, cap) → o ≠ some (b, cap) → N ≤ b) : x ∈ (o.map (·.1)).toList ∨ N ≤ x := by
  cases ho' : o' with
  | none => simp [ho'] at h
  | some p =>
    obtain ⟨b, cap⟩ := p
    simp only [ho', Option.map_some, Option.toList_some, List.mem_singleton] at h
    subst h
    by_cases hd : o = some (x, cap)
    · left; simp [hd]
    · exact .inr (hF x cap ho' hd)

/-- A fresh next state's blocks: the old state's, or at or above `N`. -/
theorem dynBlocks_fresh {L : Linked} {S : NautyLink L} {n : Nat} {d d' : Dyns} {N : Nat} (hF : FreshDyns n d d' N) :
    ∀ x ∈ dynBlocks S n d', x ∈ dynBlocks S n d ∨ N ≤ x := by
  intro x hx
  have f0 := opt_fresh (o := d.nuWorkperm) (o' := d'.nuWorkperm) (x := x) (N := N)
  have f1 := opt_fresh (o := d.ngWorkperm) (o' := d'.ngWorkperm) (x := x) (N := N)
  have f2 := opt_fresh (o := d.ngWorkset) (o' := d'.ngWorkset) (x := x) (N := N)
  have f3 := opt_fresh (o := d.ngBucket) (o' := d'.ngBucket) (x := x) (N := N)
  have h0 := hF 0 _ _ rfl rfl
  have h1 := hF 1 _ _ rfl rfl
  have h2 := hF 2 _ _ rfl rfl
  have h3 := hF 3 _ _ rfl rfl
  simp only [dynBlocks, dynTable, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
    List.cons_append, List.mem_cons, List.nil_append] at hx ⊢ h0 h1 h2 h3
  rcases hx with h | h | h | h | h | h | h | h | h | h | h | h
  · left; simp only [h, true_or]
  · left; simp only [h, true_or, or_true]
  · rcases f0 h h0 with h' | h' <;> simp [h']
  · left; simp only [h, true_or, or_true]
  · left; simp only [h, true_or, or_true]
  · rcases f1 h h1 with h' | h' <;> simp [h']
  · left; simp only [h, true_or, or_true]
  · left; simp only [h, true_or, or_true]
  · rcases f2 h h2 with h' | h' <;> simp [h']
  · left; simp only [h, true_or, or_true]
  · left; simp only [h, true_or, or_true]
  · rcases f3 h h3 with h' | h' <;> simp [h']

/-- The scratch state at the return memory: the caller's frame freed (`ks`),
none of the state's blocks among them. -/
theorem dyns_freeAll {L : Linked} {S : NautyLink L} {n : Nat} {d : Dyns} {M : Mem} {ks : List BlockId}
    (hks : ∀ x ∈ dynBlocks S n d, x ∉ ks) (hD : DynsAt S M n d) (hW : Writes S M (dynBlocks S n d)) :
    DynsAt S (M.freeAll ks) n d ∧ Writes S (M.freeAll ks) (dynBlocks S n d) := by
  have hbl : ∀ x ∈ dynBlocks S n d, (M.freeAll ks).blocks x = M.blocks x := fun x hx =>
    VerifiedCC.Logic.CallIn.freeAll_blocks_not_mem M ks (hks x hx)
  have hc := VerifiedCC.Logic.CallIn.freeAll_fields M ks
  exact ⟨dynsAt_of_blocks ⟨hc.1, hc.2⟩ hbl hD, writes_of_blocks hbl hW⟩

/-- info: 'LvccNautyProofs.Spec.dynsAt_of_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dynsAt_of_blocks

end LvccNautyProofs.Spec

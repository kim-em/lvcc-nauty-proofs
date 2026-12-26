/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Specs
import TrackerTheorems.Logic.KeepsOn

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
(`callFrame_of_keepsOn`, `keepsOn_of_callFrame`).
-/

namespace LvccNautyProofs.Spec

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic Hex.GraphIso.Nauty

theorem callFrame_of_keepsOn {m M : Mem} {bs : List BlockId} {cs : List PlaceCon}
    (h : VerifiedCC.Logic.KeepsOn m M bs cs) : CallFrame m M bs cs :=
  ⟨h.next_le, h.old, h.shape, h.dead, h.priv, h.fresh, h.clock_le, h.ambNext_le, h.choice, h.cons, h.rest⟩

theorem keepsOn_of_callFrame {m M : Mem} {bs : List BlockId} {cs : List PlaceCon}
    (h : CallFrame m M bs cs) : VerifiedCC.Logic.KeepsOn m M bs cs :=
  ⟨h.next_le, h.old, h.shape, h.dead, h.priv, h.fresh, h.clock_le, h.ambNext_le, h.choice, h.cons, h.rest⟩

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

/-- info: 'LvccNautyProofs.Spec.dynsAt_of_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dynsAt_of_blocks

end LvccNautyProofs.Spec

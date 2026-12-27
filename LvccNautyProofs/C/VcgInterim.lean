/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import TrackerTheorems.VCG.PermsetRules
import TrackerTheorems.VCG.CallFrame

/-!
# Interim copies of lvcc VCG lemmas (pin `b10f769c`)

Each is a statement lvcc has, or will have, upstream. Delete each at the first
pin that has it (a077's follow-up PR).

* `FrB.pincH`: lvcc's `Fr.pinc` (`TrackerTheorems/VCG/PermsetRules.lean:57`) at
  `{heap : Bool} (hF : FrB heap …)`; upstream keeps the name `Fr.pinc`.
* `reach_vcg_asgPIncLtH`: lvcc's `reach_vcg_asgPIncLt` (`PermsetRules.lean:176`) at
  `FrB heap`; upstream keeps the name. Both proofs use only `FrB heap` pieces
  (`FrB.storePtr`, `ReachPtrCompound.lean:276`; `FrB.setMemS_lt`, `FrameStore.lean:82`).
  It asks that the stored pointer and bytes hold no ambiguous pointer (`hq`, `hbs`), which
  gives the `AmbJoin` premises of `FrB.storePtr` and `FrB.setMemS_lt` from the
  memok-amblow pins on (the last `first` branch is the older pins' proof: an
  auto-param's failure is logged, not thrown, so that branch must come last).
* `FrB.keepOn_overlay`: the first half of `FrB.overwrite_keepOn`
  (`TrackerTheorems/VCG/CallFrame.lean:364`), which needs no `MemOK M'`;
  `reach_vcg_asgCallGStmt` (`CallFrame.lean:513`) does not give one.
* `FrB.fnPtrVal`: `FrB.ptrVal` (`TrackerTheorems/VCG/Frame.lean:785`) for a
  function pointer variable, whose access is `.fnPtr` (so `LayOK … .ptr` fails):
  `ptrTy t = true` and `accessOf … t = some (.fnPtr, 8)` in place of `hlo`.

Used by `maketargetcell` (its frame is heap-mode for its call of `targetcell`,
through the parameter `targetcell`; its `EMPTYSET` stores through `*--es_`).
-/

namespace LvccNautyProofs.C.VcgInterim
open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run

section
variable {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- `Fr.pinc` at `FrB heap`. -/
theorem FrB.pincH (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) (hlay : s.lay = .ptr)
    {q : Ptr} (hv : s.v = .ptr q) {t : QualType} (hlo : LayOK L A t .ptr) (hvt : t.quals.volatile = false)
    {l : SrcPos} {inc : Bool} {sz : Nat} {q' : Ptr} (hadd : addPtr M q (incBy inc sz) = some q') :
    PInc ⟨L, A⟩ M (.mk (.var (.local x)) t .lvalue l) inc sz s.b 8 q q' := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  exact ⟨⟨.local s.x, t, l, rfl, hok.loc, hok.vol, hvt, hlo.2⟩, hva.1, hva.2, hadd⟩

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {k : Cont} {stk : List Frame} {heap : Bool}

/-- `reach_vcg_asgPIncLt` at `FrB heap`. -/
theorem reach_vcg_asgPIncLtH {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} (hIK : IKeep I K)
    (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) (hlay : s.lay = .ptr) {P : PAS}
    (hS : P.OK L A M) (hbx : P.bx = s.b) (hlt : P.bo < m₀.next)
    (hst : StoreOK (P.mS M) P.bo P.bs) (hK : ∀ b, K b → b < m₀.next) (ho : ¬ K P.bo)
    (hI : I (.stmt (.expr P.A) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ P.bo P.off P.bs) A (upd S x (.ptr P.q')) M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log))
    (_hq : ∀ b₁ b₂ j s, P.q' ≠ .amb b₁ b₂ j s) (_hbs : ∀ b₁ b₂ j s k, AByte.frag (.amb b₁ b₂ j s) k ∉ P.bs) :
    Reach (openLTS L E) I W Q (.stmt (.expr P.A) k A stk M, log) := by
  refine reach_asgPIncStmt hIK hS (hbx ▸ hF.notK hK hl) ho hI (h _ ?_)
  first
    | have h1 := (hF.storePtr hl hlay P.q' (AmbJoin.none (by
          intro b₁ b₂ j h; simp [BytesAmb, VerifiedCC.C.ptrFrags] at h
          obtain ⟨-, s, e⟩ := h; exact _hq b₁ b₂ j s e))).setMemS_lt hlt (by simpa only [PAS.mS, hbx] using hst) P.off
        (AmbJoin.none (by intro b₁ b₂ j h; obtain ⟨s, k, hm⟩ := h; exact _hbs b₁ b₂ j s k hm))
      simpa only [PAS.mS, hbx] using h1
    | have h1 := (hF.storePtr hl hlay P.q').setMemS_lt hlt (by simpa only [PAS.mS, hbx] using hst) P.off
      simpa only [PAS.mS, hbx] using h1

end

/-- `FrB.overwrite_keepOn`'s first half (`CallFrame.lean:364`). -/
theorem FrB.keepOn_overlay {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}
    (hF : FrB true L m₀ A S M) {M' : Mem} {bs : List BlockId} {cs : List PlaceCon}
    (hC : KeepsOn M M' bs cs) (hf₀ : Mem.Fresh m₀) : KeepsOn m₀ (overlay m₀ M' bs cs) bs cs := by
  have hch := hF.base.chain.choice
  have hlt : ∀ b, b < m₀.next → M.blocks b = m₀.blocks b := fun b h => hF.base.chain.blocks_lt h
  have hab : ∀ b, m₀.next ≤ b → (overlay m₀ M' bs cs).blocks b = none := hf₀.overlay bs cs
  exact {
    next_le := Nat.le_refl _
    old := fun b _ hn => overlay_blocks_of_not fun h => hn h.1
    shape := fun b hm hb' => by
      rw [overlay_blocks_of_mem hm hb', ← hlt b hb']
      exact hC.shape b hm (Nat.lt_of_lt_of_le hb' hF.base.chain.next_le)
    dead := fun b blk h e => by rw [hab b h] at e; cases e
    priv := fun b blk h e => by rw [hab b h] at e; cases e
    fresh := fun b h => hab b h
    clock_le := Nat.le_refl _
    ambNext_le := Nat.le_refl _
    choice := fun i v e => by
      show M'.ambChoice i = some v
      exact hC.choice i v (by rw [hch.1]; exact e)
    rep := fun i j e => by
      show M'.ambRep i = M'.ambRep j
      exact hC.rep i j (by rw [hch.2]; exact e)
    choiceKept := fun i c e => by
      show M'.ambChoice (M'.ambRep i) = some c
      exact hC.choiceKept i c (by simp only [Mem.choiceOf, hch.1, hch.2]; exact e)
    cons := rfl
    rest := by cases m₀; rfl }

/-- `FrB.ptrVal` (`Frame.lean:785`) for a function pointer variable. -/
theorem FrB.fnPtrVal {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}
    (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) (hlay : s.lay = .ptr)
    {q : Ptr} (hv : s.v = .ptr q) {t t' : QualType} (ht : ptrTy t = true)
    (hacc : accessOf L.target (L.enums A.unit) t = some (.fnPtr, 8)) {l₁ l₂ : SrcPos} {f₁ f₂ : Bool}
    {rp : List ConvKind} {c : ValueCat} :
    VerifiedCC.Logic.ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) f₁ f₂ rp) t' c l₂) =
      some q := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have h := hF.base.slots s hs
  have hva := h.val
  rw [hlay] at hva; rw [hv] at hva
  have hq : ptrCellAt M s.b 0 8 = some q := hva.1
  simp [VerifiedCC.Logic.ptrVal, readPtr, ht, h.vol, refBlock, h.loc, hacc, hq]

/-- info: 'LvccNautyProofs.C.VcgInterim.FrB.pincH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FrB.pincH

/-- info: 'LvccNautyProofs.C.VcgInterim.reach_vcg_asgPIncLtH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_vcg_asgPIncLtH

/-- info: 'LvccNautyProofs.C.VcgInterim.FrB.keepOn_overlay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FrB.keepOn_overlay

/-- info: 'LvccNautyProofs.C.VcgInterim.FrB.fnPtrVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FrB.fnPtrVal

end LvccNautyProofs.C.VcgInterim

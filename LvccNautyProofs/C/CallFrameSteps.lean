/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Specs
import TrackerTheorems.VCG.FrameObs
import TrackerTheorems.VCG.Changes

/-!
# The v16 `ChangesOnly` along a body's frame

A body's frame (`Fr`) moves its entry memory by byte writes into blocks
outside the frame (`setMem`) and by observations (`addCons`); its return
gives `Keeps` from the moved entry memory. Each step keeps the Spec's
`ChangesOnly` (`CallFrame`) from the call's memory:

* `sco_setMem`: a byte write into a block of the list;
* `sco_addCons`: observations;
* `sco_keeps`: the return's `Keeps`;
* `sco_vcg`: the VCG's `ChangesOnly` (its `next_le` and `old`).
-/

namespace LvccNautyProofs.C.CallFrameSteps

open VerifiedCC VerifiedCC.C VerifiedCC.Logic TrackerTheorems.Run

variable {m m₀ M : Mem} {bs : List BlockId}

/-- **A byte write into a block of the list** keeps `ChangesOnly`. -/
theorem sco_setMem (h : Spec.ChangesOnly m m₀ bs) {b : BlockId} (hb : b ∈ bs) (off : Nat) (v : List AByte) :
    Spec.ChangesOnly m (setMem m₀ b off v) bs := by
  obtain ⟨cs, hc⟩ := h
  have e : setMem m₀ b off v = { m₀ with blocks := (setMem m₀ b off v).blocks } := setMem_eq
  refine ⟨cs, ⟨by simpa using hc.next_le, fun b' hb' hn => ?_, fun b' hb' hlt => ?_, fun b' blk hb' hg => ?_,
    fun b' blk hb' hg => ?_, fun b' hb' => ?_, by simpa using hc.clock_le, ?_, ?_, ?_, ?_, by simpa using hc.cons, ?_⟩⟩
  · rw [setMem_blocks_ne (by rintro rfl; exact hn hb)]; exact hc.old b' hb' hn
  · have hs := hc.shape b' hb' hlt
    rw [setMem_blocks]
    split
    · subst b'
      revert hs
      cases m.blocks b with
      | none => intro hs; simp only [Spec.BlkShape] at hs ⊢; rw [hs]; rfl
      | some o =>
        intro hs
        obtain ⟨blk, h1, h2⟩ := hs
        exact ⟨Mem.setBytes blk off v, by rw [h1]; rfl, h2⟩
    · exact hs
  · rw [setMem_blocks] at hg
    split at hg
    · subst b'
      cases h0 : m₀.blocks b with
      | none => simp [h0] at hg
      | some blk₀ =>
        simp only [h0, Option.map_some, Option.some.injEq] at hg
        subst hg
        rw [setMem_clock]; exact hc.dead b blk₀ hb' h0
    · rw [setMem_clock]; exact hc.dead b' blk hb' hg
  · rw [setMem_blocks] at hg
    split at hg
    · subst b'
      cases h0 : m₀.blocks b with
      | none => simp [h0] at hg
      | some blk₀ =>
        simp only [h0, Option.map_some, Option.some.injEq] at hg
        subst hg
        exact hc.priv b blk₀ hb' h0
    · exact hc.priv b' blk hb' hg
  · exact setMem_none (hc.fresh b' (by simpa using hb'))
  · rw [e]; exact hc.ambNext_le
  · rw [e]; exact hc.choice
  · rw [e]; exact hc.rep
  · rw [e]; exact hc.choiceKept
  · rw [e]; exact hc.rest

/-- **Observations** keep `ChangesOnly`. -/
theorem sco_addCons (h : Spec.ChangesOnly m m₀ bs) (cs : List PlaceCon) :
    Spec.ChangesOnly m (VerifiedCC.Logic.VCG.addCons m₀ cs) bs := by
  obtain ⟨cs₀, hc⟩ := h
  exact ⟨cs ++ cs₀, hc.next_le, hc.old, hc.shape, hc.dead, hc.priv, hc.fresh, hc.clock_le, hc.ambNext_le,
    hc.choice, hc.rep, hc.choiceKept, by simp [VerifiedCC.Logic.VCG.addCons, hc.cons], hc.rest⟩

/-- **The return's `Keeps`** from the moved entry memory keeps `ChangesOnly`. -/
theorem sco_keeps (h : Spec.ChangesOnly m m₀ bs) (hk : Keeps m₀ M) : Spec.ChangesOnly m M bs := by
  obtain ⟨cs, hc⟩ := h
  have er := hk.rest
  have e1 : M.ambNext = m₀.ambNext := by have := congrArg Mem.ambNext er; simpa using this
  have e2 : M.ambChoice = m₀.ambChoice := by have := congrArg Mem.ambChoice er; simpa using this
  have e3 : M.constraints = m₀.constraints := by have := congrArg Mem.constraints er; simpa using this
  have e4 : M.ambRep = m₀.ambRep := by have := congrArg Mem.ambRep er; simpa using this
  refine ⟨cs, ⟨Nat.le_trans hc.next_le hk.next_le, fun b hb hn => ?_, fun b hb hlt => ?_, fun b blk hb hg => ?_,
    fun b blk hb hg => ?_, hk.fresh, Nat.le_trans hc.clock_le hk.clock_le, by rw [e1]; exact hc.ambNext_le,
    by rw [e2]; exact hc.choice, by rw [e4]; exact hc.rep,
    fun i c h => by unfold Mem.choiceOf; rw [e4, e2]; exact hc.choiceKept i c h, by rw [e3]; exact hc.cons, ?_⟩⟩
  · rw [hk.old b (Nat.lt_of_lt_of_le hb hc.next_le)]; exact hc.old b hb hn
  · rw [hk.old b (Nat.lt_of_lt_of_le hlt hc.next_le)]; exact hc.shape b hb hlt
  · by_cases hl : b < m₀.next
    · rw [hk.old b hl] at hg
      rcases hc.dead b blk hb hg with h' | ⟨ha, d, hd, hlt⟩
      · exact .inl h'
      · exact .inr ⟨ha, d, hd, Nat.lt_of_lt_of_le hlt hk.clock_le⟩
    · exact .inr (hk.dead b blk (Nat.le_of_not_lt hl) hg)
  · by_cases hl : b < m₀.next
    · rw [hk.old b hl] at hg; exact hc.priv b blk hb hg
    · exact .inr (hk.priv b blk (Nat.le_of_not_lt hl) hg)
  · have e := hc.rest
    cases m; cases m₀; cases M
    simp only [Spec.callRest, Mem.mk.injEq] at e er ⊢
    simp_all

/-- **More blocks**: a frame changing only `bs` changes only any `bs'`
containing them (a block of `bs'` not in `bs` keeps its block, so its shape). -/
theorem sco_mono (h : Spec.ChangesOnly m M bs) {bs' : List BlockId} (hs : ∀ b ∈ bs, b ∈ bs') :
    Spec.ChangesOnly m M bs' := by
  obtain ⟨cs, hc⟩ := h
  refine ⟨cs, { hc with old := fun b hb hn => hc.old b hb (fun h => hn (hs b h)), shape := fun b hb hl => ?_ }⟩
  by_cases hm : b ∈ bs
  · exact hc.shape b hm hl
  · rw [hc.old b hl hm]
    cases m.blocks b with
    | none => rfl
    | some o => exact ⟨o, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩

/-- The VCG's `ChangesOnly` (its first two parts). -/
theorem sco_vcg (h : Spec.ChangesOnly m M bs) : VerifiedCC.Logic.VCG.ChangesOnly m M bs := h.blocks

/-- info: 'LvccNautyProofs.C.CallFrameSteps.sco_setMem' depends on axioms: [propext] -/
#guard_msgs in #print axioms sco_setMem

/-- info: 'LvccNautyProofs.C.CallFrameSteps.sco_keeps' depends on axioms: [propext] -/
#guard_msgs in #print axioms sco_keeps

/-- info: 'LvccNautyProofs.C.CallFrameSteps.sco_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms sco_mono

end LvccNautyProofs.C.CallFrameSteps

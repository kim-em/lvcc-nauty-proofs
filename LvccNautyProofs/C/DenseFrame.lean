/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Specs
import TrackerTheorems.VCG.FrameObs

/-!
# The v16 `ChangesOnly` along densenauty's frame (WP5, untrusted; scratch pin 0f1fbdea)

`sco_setMem`, `sco_addCons`, `sco_keeps` and `sco_mono` are copies of WP1's
`C/CallFrameSteps.lean` (commit dab1e3b, branch wp1-nautil-rest), which is not on
this branch yet. Once both are on vcg-pinned, this file should import it instead.
`sco_keepsH` is new: the return of a frame that may call the environment's heap
(`KeepsH`). `Moves m₀ m₁` says that the frame's entry memory moved from `m₀`
to `m₁` keeping every `ChangesOnly` into it.

At the real pin, `cf_trans` and `blkShape_trans` should give way to lvcc's
`KeepsOn.trans` and `BlkShape.trans` (a538-callframe db37c597,
TrackerTheorems/VCG/CallFrame.lean:138 and :118). The `KeepsOn` → `Spec.CallFrame`
bridge then covers less.
-/

namespace LvccNautyProofs.C.DenseFrame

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
    by unfold Mem.choiceOf; rw [e4, e2]; exact hc.choiceKept, by rw [e3]; exact hc.cons, ?_⟩⟩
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

/-- **The return's `KeepsH`** (a frame that may call the heap) from the moved
entry memory keeps `ChangesOnly`. -/
theorem sco_keepsH (h : Spec.ChangesOnly m m₀ bs) (hk : KeepsH m₀ M) : Spec.ChangesOnly m M bs := by
  obtain ⟨cs, hc⟩ := h
  have er := hk.rest
  have e2 : M.ambChoice = m₀.ambChoice := by have := congrArg Mem.ambChoice er; simpa [keepRest] using this
  have e3 : M.constraints = m₀.constraints := by have := congrArg Mem.constraints er; simpa [keepRest] using this
  have e4 : M.ambRep = m₀.ambRep := by have := congrArg Mem.ambRep er; simpa [keepRest] using this
  refine ⟨cs, ⟨Nat.le_trans hc.next_le hk.next_le, fun b hb hn => ?_, fun b hb hlt => ?_, fun b blk hb hg => ?_,
    fun b blk hb hg => ?_, hk.fresh, Nat.le_trans hc.clock_le hk.clock_le,
    Nat.le_trans hc.ambNext_le hk.ambNext_le, by rw [e2]; exact hc.choice, by rw [e4]; exact hc.rep,
    by unfold Mem.choiceOf; rw [e4, e2]; exact hc.choiceKept, by rw [e3]; exact hc.cons, ?_⟩⟩
  · rw [hk.old b (Nat.lt_of_lt_of_le hb hc.next_le)]; exact hc.old b hb hn
  · rw [hk.old b (Nat.lt_of_lt_of_le hlt hc.next_le)]; exact hc.shape b hb hlt
  · by_cases hl : b < m₀.next
    · rw [hk.old b hl] at hg
      rcases hc.dead b blk hb hg with h' | ⟨ha, d, hd, hlt⟩
      · exact .inl h'
      · exact .inr ⟨ha, d, hd, Nat.lt_of_lt_of_le hlt hk.clock_le⟩
    · exact hk.dead b blk (Nat.le_of_not_lt hl) hg
  · by_cases hl : b < m₀.next
    · rw [hk.old b hl] at hg; exact hc.priv b blk hb hg
    · exact hk.priv b blk (Nat.le_of_not_lt hl) hg
  · have e := hc.rest
    cases m; cases m₀; cases M
    simp only [Spec.callRest, keepRest, Mem.mk.injEq] at e er ⊢
    simp_all

/-- **The frame's entry memory moved from `m₀` to `m₁`**, keeping every
call frame into it. -/
def Moves (m₀ m₁ : Mem) : Prop := ∀ (r : Mem) (bs : List BlockId), Spec.ChangesOnly r m₀ bs → Spec.ChangesOnly r m₁ bs

theorem Moves.refl (m₀ : Mem) : Moves m₀ m₀ := fun _ _ h => h

theorem Moves.trans {m₀ m₁ m₂ : Mem} (h₁ : Moves m₀ m₁) (h₂ : Moves m₁ m₂) : Moves m₀ m₂ :=
  fun r bs h => h₂ r bs (h₁ r bs h)

theorem Moves.addCons (m₀ : Mem) (cs : List PlaceCon) : Moves m₀ (VerifiedCC.Logic.VCG.addCons m₀ cs) :=
  fun _ _ h => sco_addCons h cs

/-- `BlkShape` composes. -/
theorem blkShape_trans {o n p : Option Block} (h₁ : Spec.BlkShape o n) (h₂ : Spec.BlkShape n p) :
    Spec.BlkShape o p := by
  cases o with
  | none => simp only [Spec.BlkShape] at h₁; subst h₁; simpa [Spec.BlkShape] using h₂
  | some o =>
    obtain ⟨b₁, rfl, s1, a1, sh1, e1, ad1, k1, ow1, bo1, t1, l1⟩ := h₁
    obtain ⟨b₂, rfl, s2, a2, sh2, e2, ad2, k2, ow2, bo2, t2, l2⟩ := h₂
    refine ⟨b₂, rfl, s2.trans s1, a2.trans a1, sh2.trans sh1, e2.trans e1, ad2.trans ad1, k2.trans k1,
      ow2.trans ow1, bo2.trans bo1, t2.trans t1, ?_⟩
    have hE : Spec.EnvHeapBlk b₁ → Spec.EnvHeapBlk o := fun ⟨x, y, z⟩ => ⟨ow1 ▸ x, sh1 ▸ y, e1 ▸ z⟩
    rcases l1 with ⟨al1, d1⟩ | ⟨eh1, al1⟩ <;> rcases l2 with ⟨al2, d2⟩ | ⟨eh2, al2⟩
    · exact .inl ⟨al2.trans al1, d2.trans d1⟩
    · exact .inr ⟨hE eh2, al2⟩
    · exact .inr ⟨eh1, al2.trans al1⟩
    · exact .inr ⟨eh1, al2⟩

/-- A block of the same shape as an environment heap block is one. -/
theorem envHeap_of_shape {o : Block} {n : Option Block} {blk : Block} (h : Spec.BlkShape (some o) n)
    (hn : n = some blk) : (Spec.EnvHeapBlk o → Spec.EnvHeapBlk blk) ∧
      (o.shared = false ∧ o.exposed = false → blk.shared = false ∧ blk.exposed = false) ∧
      ((blk.alive = o.alive ∧ blk.died = o.died) ∨ (Spec.EnvHeapBlk o ∧ blk.alive = false)) := by
  obtain ⟨b₁, e, s1, a1, sh1, e1, ad1, k1, ow1, bo1, t1, l1⟩ := h
  rw [hn] at e; cases e
  exact ⟨fun ⟨x, y, z⟩ => ⟨ow1.trans x, sh1.trans y, e1.trans z⟩,
    fun ⟨x, y⟩ => ⟨sh1.trans x, e1.trans y⟩, l1⟩

/-- **A call frame composes with the next step of the frame's entry
memory** (`cf_trans`): from `r` to `m₀` changing only `bs'`, then from
`m₀` to `m₁` changing only `bs` (below `m₀.next`, within `bs'`), is from
`r` to `m₁` changing only `bs'`. -/
theorem cf_trans {r m₀ m₁ : Mem} {bs bs' : List BlockId} {cs : List PlaceCon}
    (h : Spec.ChangesOnly r m₀ bs') (hk : Spec.CallFrame m₀ m₁ bs cs)
    (hs : ∀ b ∈ bs, b < m₀.next → b ∈ bs') : Spec.ChangesOnly r m₁ bs' := by
  obtain ⟨cs₀, hc⟩ := h
  have hnot : ∀ b, b < m₀.next → b ∉ bs' → b ∉ bs := fun b hb hn hm => hn (hs b hm hb)
  refine ⟨cs ++ cs₀, ⟨Nat.le_trans hc.next_le hk.next_le, fun b hb hn => ?_, fun b hb hlt => ?_,
    fun b blk hb hg => ?_, fun b blk hb hg => ?_, hk.fresh, Nat.le_trans hc.clock_le hk.clock_le,
    Nat.le_trans hc.ambNext_le hk.ambNext_le, fun i v h => hk.choice i v (hc.choice i v h),
    fun i j h => hk.rep i j (hc.rep i j h), fun i c h => hk.choiceKept i c (hc.choiceKept i c h),
    by rw [hk.cons, hc.cons, List.append_assoc], ?_⟩⟩
  · have hb' := Nat.lt_of_lt_of_le hb hc.next_le
    rw [hk.old b hb' (hnot b hb' hn)]; exact hc.old b hb hn
  · have hb' := Nat.lt_of_lt_of_le hlt hc.next_le
    by_cases hm : b ∈ bs
    · exact blkShape_trans (hc.shape b hb hlt) (hk.shape b hm hb')
    · rw [hk.old b hb' hm]; exact hc.shape b hb hlt
  · by_cases hl : b < m₀.next
    · cases h0 : m₀.blocks b with
      | none =>
        by_cases hm : b ∈ bs
        · have := hk.shape b hm hl; rw [h0] at this; simp only [Spec.BlkShape] at this; rw [this] at hg; cases hg
        · rw [hk.old b hl hm, h0] at hg; cases hg
      | some blk₀ =>
        have hd := hc.dead b blk₀ hb h0
        by_cases hm : b ∈ bs
        · have hsh := hk.shape b hm hl; rw [h0] at hsh
          obtain ⟨hE, -, hl'⟩ := envHeap_of_shape hsh hg
          rcases hd with he | ⟨ha, d, hdd, hlt⟩
          · exact .inl (hE he)
          · rcases hl' with ⟨a1, d1⟩ | ⟨eh, -⟩
            · exact .inr ⟨a1.trans ha, d, d1.trans hdd, Nat.lt_of_lt_of_le hlt hk.clock_le⟩
            · exact .inl (hE eh)
        · rw [hk.old b hl hm, h0] at hg; cases hg
          rcases hd with he | ⟨ha, d, hdd, hlt⟩
          · exact .inl he
          · exact .inr ⟨ha, d, hdd, Nat.lt_of_lt_of_le hlt hk.clock_le⟩
    · exact hk.dead b blk (Nat.le_of_not_lt hl) hg
  · by_cases hl : b < m₀.next
    · cases h0 : m₀.blocks b with
      | none =>
        by_cases hm : b ∈ bs
        · have := hk.shape b hm hl; rw [h0] at this; simp only [Spec.BlkShape] at this; rw [this] at hg; cases hg
        · rw [hk.old b hl hm, h0] at hg; cases hg
      | some blk₀ =>
        have hd := hc.priv b blk₀ hb h0
        by_cases hm : b ∈ bs
        · have hsh := hk.shape b hm hl; rw [h0] at hsh
          obtain ⟨hE, hP, -⟩ := envHeap_of_shape hsh hg
          rcases hd with he | hp
          · exact .inl (hE he)
          · exact .inr (hP hp)
        · rw [hk.old b hl hm, h0] at hg; cases hg; exact hd
    · exact hk.priv b blk (Nat.le_of_not_lt hl) hg
  · have e := hc.rest
    have er := hk.rest
    cases r; cases m₀; cases m₁
    simp only [Spec.callRest, Mem.mk.injEq] at e er ⊢
    simp_all

end LvccNautyProofs.C.DenseFrame

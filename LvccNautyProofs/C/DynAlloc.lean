/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.FreedynBody

/-!
# `DYNALLOC1`: the named premise and its use on `Ent`

`Dynalloc1At` is the named premise of each `DYNALLOC1(T, name, name_sz, need, msg)` site
(nauty.h:1291-1296) in nautil.c and naugraph.c (bestcell, fmperm, testcanlab, updatecan),
re-pointed to VCG PR B's `DYNALLOC1` composite. `dynalloc_site` applies it from a ready
state (`need ≤ cap` if allocated), on `Ent` (`FreedynBody.lean`), the twin of
`dynfree_site`. `dynAt_of_blocks_choices` is the re-point's step from block agreement and
the choices of the pointer's class to the premise's survival clause.
-/

namespace LvccNautyProofs.Spec
open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs TrackerTheorems.NautyCanonIO
open LvccNautyProofs.C.CallFrameSteps

section
variable {L : Linked} (NL : NautyLink L) (E : EnvSpec) (I W : State × List Event → Prop) (K : BlockId → Prop)

/-- **`st` is `DYNALLOC1(T, name, name_sz, need, msg)`** of unit `u`'s statics `name` (pointer)
and `name_sz` (size), elements of `w` bytes, in a frame with the `m` and `n` slots: the named
premise of each site, re-pointed to VCG PR B's `DYNALLOC1` composite. From a ready state `o`
(`need ≤ cap` if allocated, R1: no free), every execution reaches the continuation with the
state `o'`: `o` itself when it was big enough, else a fresh block of `need` elements of the
environment's heap (`HeapBlock`); every ambiguity identifier issued at `M` keeps its
choice (`M'.choiceOf k = M.choiceOf k` for `k < M.ambNext`, PR B's `DynPost.choice`); the other arrays' `DynAt` kept when their blocks are apart from these; the statics writable and unshared;
only `Quiet` events. The protected blocks are live and nonempty (R2, `grow_reach`'s `hKl`).
`alloc_error` is the composite's to discharge. The statics are unshared: callers supply
this from `DynsAt`'s entries, or for `dnwork` from `StartStatics.unshared`. -/
def Dynalloc1At (st : Stmt) (u : Nat) (name szname : String) (w n need : Nat) : Prop :=
  ∀ {Q : State × List Event → Prop} {log : List Event} {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem}
    {kk : Cont} {stk : List Frame} {bm bnn : BlockId} {o : Option (BlockId × Nat)},
    VCG.IKeep I K → FrB true L m₀ A Sc M → Internal stk → A.unit = u →
    look Sc "m" = some ⟨"m", bm, .int 4 true 4, .int (mw n)⟩ →
    look Sc "n" = some ⟨"n", bnn, .int 4 true 4, .int n⟩ → 1 ≤ n → n ≤ nMax → 0 < need →
    DynAt M (NL.blk u name) (NL.blk u szname) w o →
    (∀ bo cap, o = some (bo, cap) → need ≤ cap) →
    (∀ b ∈ [NL.blk u name, NL.blk u szname], b < m₀.next ∧ WritableAt M b ∧ ¬ K b ∧
      ∀ blk, M.blocks b = some blk → blk.shared = false) →
    (∀ b, K b → b < m₀.next) →
    (∀ b blk, K b → M.blocks b = some blk → blk.alive = true ∧ 0 < blk.size) →
    I (.stmt st kk A stk M, log) →
    (∀ (m₁ M' : Mem) (log' : List Event) (o' : Option (BlockId × Nat)),
      FrB true L m₁ A Sc M' → (∀ b, K b → b < m₁.next) → m₁.next = m₀.next →
      (∀ b, b ≠ NL.blk u name → b ≠ NL.blk u szname → b ∉ (o.map (·.1)).toList → m₁.blocks b = m₀.blocks b) →
      (∃ cs, LvccNautyProofs.Spec.CallFrame m₀ m₁ ([NL.blk u name, NL.blk u szname] ++ (o.map (·.1)).toList) cs) →
      M.next ≤ M'.next → (∀ k, k < M.ambNext → M'.choiceOf k = M.choiceOf k) →
      (∀ b, b < M.next → b ≠ NL.blk u name → b ≠ NL.blk u szname → (o' = o ∨ b ∉ (o.map (·.1)).toList) →
        M'.blocks b = M.blocks b) →
      DynAt M' (NL.blk u name) (NL.blk u szname) w o' →
      (∀ bp' bsz' w' o'', bp' ∉ [NL.blk u name, NL.blk u szname] → bsz' ∉ [NL.blk u name, NL.blk u szname] →
        bp' < M.next → bsz' < M.next → 0 < w' →
        (∀ x ∈ (o''.map (·.1)).toList, x < M.next ∧ (o' = o ∨ x ∉ (o.map (·.1)).toList)) →
        DynAt M bp' bsz' w' o'' → DynAt M' bp' bsz' w' o'') →
      (∀ bo cap, o = some (bo, cap) → need ≤ cap → o' = o) →
      (∀ bw cap, o' = some (bw, cap) → o' ≠ o → cap = need ∧ M.next ≤ bw ∧ VCG.HeapBlock M' bw ∧ WritableAt M' bw) →
      o'.isSome →
      (∀ b ∈ [NL.blk u name, NL.blk u szname], WritableAt M' b ∧ ∀ blk, M'.blocks b = some blk → blk.shared = false) →
      (∃ evs, log' = log ++ evs ∧ Quiet evs) →
      I (.stmt .null kk A stk M', log') → Reach (openLTS L E) I W Q (.stmt .null kk A stk M', log')) →
    Reach (openLTS L E) I W Q (.stmt st kk A stk M, log)
end

/-- From a ready state, the premise's "kept or apart" holds of every block. -/
theorem keep_or {o o' : Option (BlockId × Nat)} {need : Nat} (hR : ∀ b cap, o = some (b, cap) → need ≤ cap)
    (ha : ∀ bo cap, o = some (bo, cap) → need ≤ cap → o' = o) (x : BlockId) :
    o' = o ∨ x ∉ (o.map (·.1)).toList := by
  cases o with
  | none => right; simp
  | some v => left; exact ha v.1 v.2 rfl (hR v.1 v.2 rfl)


section
variable {L : Linked} {NL : NautyLink L} {E : EnvSpec} {I W : State × List Event → Prop} {K : BlockId → Prop}

/-- **One `DYNALLOC1` site, on `Ent`**, from a ready state (`need ≤ cap` if allocated, so no
free): the array allocated and ready after, every other array's `Ent` kept when its blocks
are below `next` and apart from the site's statics. -/
theorem dynalloc_site {st : Stmt} {u : Nat} {name szname : String} {w n need : Nat}
    (hD : Dynalloc1At NL E I W K st u name szname w n need)
    {Q : State × List Event → Prop} {log : List Event} {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem}
    {kk : Cont} {stk : List Frame} {bm bnn : BlockId} {o : Option (BlockId × Nat)}
    (hIK : VCG.IKeep I K) (hF : FrB true L m₀ A Sc M) (hstk : Internal stk) (hu : A.unit = u)
    (hlm : look Sc "m" = some ⟨"m", bm, .int 4 true 4, .int (mw n)⟩)
    (hln : look Sc "n" = some ⟨"n", bnn, .int 4 true 4, .int n⟩) (hn1 : 1 ≤ n) (hn : n ≤ nMax) (hneed : 0 < need)
    (hE : Ent M (NL.blk u name) (NL.blk u szname) w o) (hR : ∀ b cap, o = some (b, cap) → need ≤ cap)
    (hoa : ∀ x ∈ (o.map (·.1)).toList, x < M.next ∧ x ∉ [NL.blk u name, NL.blk u szname])
    (hlt : NL.blk u name < m₀.next ∧ NL.blk u szname < m₀.next) (hnK : ¬ K (NL.blk u name) ∧ ¬ K (NL.blk u szname))
    (hK : ∀ b, K b → b < m₀.next) (hKl : ∀ b blk, K b → M.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    (hI : I (.stmt st kk A stk M, log))
    (hk : ∀ (m₁ M' : Mem) (log' : List Event) (o' : Option (BlockId × Nat)),
      FrB true L m₁ A Sc M' → (∀ b, K b → b < m₁.next) → m₁.next = m₀.next →
      (∃ cs, LvccNautyProofs.Spec.CallFrame m₀ m₁ ([NL.blk u name, NL.blk u szname] ++ (o.map (·.1)).toList) cs) →
      M.next ≤ M'.next → (∀ k, k < M.ambNext → M'.choiceOf k = M.choiceOf k) →
      (∀ b, b < M.next → b ≠ NL.blk u name → b ≠ NL.blk u szname → M'.blocks b = M.blocks b) →
      Ent M' (NL.blk u name) (NL.blk u szname) w o' → o'.isSome →
      (∀ b cap, o' = some (b, cap) → need ≤ cap) →
      (∀ b cap, o' = some (b, cap) → o' ≠ o → M.next ≤ b ∧ VCG.HeapBlock M' b) →
      (∀ bp' bsz' w' o'', bp' ∉ [NL.blk u name, NL.blk u szname] → bsz' ∉ [NL.blk u name, NL.blk u szname] →
        bp' < M.next → bsz' < M.next → 0 < w' →
        (∀ x ∈ (o''.map (·.1)).toList, x < M.next ∧ x ∉ [NL.blk u name, NL.blk u szname]) →
        Ent M bp' bsz' w' o'' → Ent M' bp' bsz' w' o'') →
      (∃ evs, log' = log ++ evs ∧ Quiet evs) →
      I (.stmt .null kk A stk M', log') → Reach (openLTS L E) I W Q (.stmt .null kk A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt st kk A stk M, log) := by
  refine hD hIK hF hstk hu hlm hln hn1 hn hneed hE.dyn hR ?_ hK hKl hI ?_
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨hlt.1, hE.wp, hnK.1, hE.up⟩
    · exact ⟨hlt.2, hE.ws, hnK.2, hE.us⟩
  intro m₁ M' log' o' hF' hK' hm hmb hcf hn' hch hMb hdyn hsurv ha hb hs hst hq hI'
  have hko := keep_or hR ha
  have hMb' : ∀ b, b < M.next → b ≠ NL.blk u name → b ≠ NL.blk u szname → M'.blocks b = M.blocks b :=
    fun b h1 h2 h3 => hMb b h1 h2 h3 (hko b)
  have h1 := hst (NL.blk u name) (by simp); have h2 := hst (NL.blk u szname) (by simp)
  refine hk m₁ M' log' o' hF' hK' hm hcf hn' hch hMb' ⟨hdyn, h1.1, h2.1, h1.2, h2.2, ?_⟩ hs
    ?_ ?_ ?_ hq hI'
  · intro x hx
    by_cases e : o' = o
    · subst e
      have := hoa x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
      exact writableAt_of_blocks (hMb' x this.1 this.2.1 this.2.2) (hE.wa x hx)
    · cases o' with
      | none => simp at hx
      | some v =>
        simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hx
        subst hx
        exact (hb v.1 v.2 rfl e).2.2.2
  · intro b cap h
    by_cases e : o' = o
    · subst e; exact hR b cap h
    · exact ((hb b cap h e).1).symm ▸ Nat.le_refl _
  · intro b cap h e; exact ⟨(hb b cap h e).2.1, (hb b cap h e).2.2.1⟩
  · intro bp' bsz' w' o'' hp hs' hp' hs'' hw hx he
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hp hs'
    have ep := hMb' bp' hp' hp.1 hp.2
    have es := hMb' bsz' hs'' hs'.1 hs'.2
    refine ⟨hsurv bp' bsz' w' o'' (by simp [hp.1, hp.2]) (by simp [hs'.1, hs'.2]) hp' hs'' hw
      (fun x hx' => ⟨(hx x hx').1, hko x⟩) he.dyn, writableAt_of_blocks ep he.wp, writableAt_of_blocks es he.ws,
      fun blk h => he.up blk (ep ▸ h), fun blk h => he.us blk (es ▸ h),
      fun x hx' => ?_⟩
    have := hx x hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    exact writableAt_of_blocks (hMb' x this.1 this.2.1 this.2.2) (he.wa x hx')
end

section
open VerifiedCC.C.Mem

/-- **A `PtrTo` at offset 0 of a live block survives** a change keeping the
choice of the pointer's ambiguity class (if it is ambiguous), by the block.
Upstream candidate (lvcc, with `ptrTo_heapFrameFrom`; assigned at the pin bump). -/
theorem ptrTo_of_choice {m M : Mem} {q : Ptr} {b : BlockId} {sz al : Nat} (hsz : 0 < sz)
    (hl : LiveAt m b sz al) (hco : ∀ b₁ b₂ i s, q = .amb b₁ b₂ i s → M.choiceOf i = m.choiceOf i)
    (h : PtrTo m q b 0) : PtrTo M q b 0 := by
  obtain ⟨blk, hb, hal, -, hsz', -⟩ := hl
  have hbs : m.blockSize b ≠ 0 := by
    have e : m.blockSize b = blk.size := by unfold Mem.blockSize; rw [hb]
    omega
  have hab : m.aliveB b = true := by simp only [Mem.aliveB, hb, hal]
  rcases h with h | ⟨-, b₁, i, hne, rfl, hci⟩
  · cases q with
    | amb b₁ b₂ i s =>
      have hco1 := hco b₁ b₂ i s rfl
      simp only [Mem.norm] at h
      cases hc : m.choiceOf i with
      | some c =>
        cases c with
        | false =>
          rw [hc] at h; simp only [Ptr.blk.injEq] at h
          obtain ⟨rfl, h, -⟩ := h; exact absurd h hbs
        | true => left; simp only [Mem.norm, hco1, hc]; rw [hc] at h; exact h
      | none =>
        rw [hc] at h
        by_cases h2 : m.aliveB b₂ = true
        · by_cases h1 : m.aliveB b₁ = true
          · simp [h1, h2] at h
          · simp only [h2, h1, ite_true, Bool.false_eq_true, ite_false] at h
            simp only [Ptr.blk.injEq] at h
            obtain ⟨rfl, -, rfl⟩ := h
            refine .inr ⟨rfl, b₁, i, fun e => h1 (e ▸ hab), rfl, by rw [hco1]; exact hc⟩
        · simp only [h2, Bool.false_eq_true, ite_false, Ptr.blk.injEq] at h
          obtain ⟨rfl, h, -⟩ := h; exact absurd h hbs
    | _ => left; simp only [Mem.norm] at h ⊢; exact h
  · exact .inr ⟨rfl, b₁, i, hne, rfl, by rw [hco b₁ b i .whole rfl]; exact hci⟩

/-- **A scratch array's state survives** a change that keeps its two statics'
blocks, its array's block, and the choice of its pointer's ambiguity class
(`dynAt_of_blocks` with the choices kept only there). The re-point of
`Dynalloc1At`'s survival clause derives `hco` from the allocator's choice
fact. -/
theorem dynAt_of_blocks_choices {m M : Mem} {bp bsz : BlockId} {w : Nat} {st : Option (BlockId × Nat)}
    (hw : 0 < w) (hbp : M.blocks bp = m.blocks bp) (hbs : M.blocks bsz = m.blocks bsz)
    (hst : ∀ x ∈ (st.map (·.1)).toList, M.blocks x = m.blocks x)
    (hco : ∀ q, ptrCellAt m bp 0 8 = some q → ∀ b₁ b₂ i s, q = .amb b₁ b₂ i s → M.choiceOf i = m.choiceOf i)
    (h : DynAt m bp bsz w st) : DynAt M bp bsz w st := by
  match st, h with
  | none, h => exact ⟨cellsAt_of_blocks hbs h.1, nullAt_of_blocks hbp h.2⟩
  | some (blk, cap), ⟨hc, hs, ⟨q, hq, hpq⟩, hl, hh⟩ =>
    have he : M.blocks blk = m.blocks blk := hst blk (by simp)
    exact ⟨hc, cellsAt_of_blocks hbs hs, ⟨q, by rw [ptrCellAt_of_blocks hbp]; exact hq,
      ptrTo_of_choice (Nat.mul_pos hw hc) hl (hco q hq) hpq⟩, liveAt_of_blocks he hl, he ▸ hh⟩

end

/-- info: 'LvccNautyProofs.Spec.dynalloc_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dynalloc_site

/-- info: 'LvccNautyProofs.Spec.dynAt_of_blocks_choices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dynAt_of_blocks_choices

end LvccNautyProofs.Spec

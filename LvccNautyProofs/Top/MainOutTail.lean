/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Top.MainOutTrace
import TrackerTheorems.VCG.ReachMember
import TrackerTheorems.VCG.PtrEq
import TrackerTheorems.Top.Plan

/-!
# `main` from the `errstatus` test to the frees, canonio.c:81-87 (WP5, T4)

`err_val`: canonio.c:81's test `stats.errstatus != 0` is 0 when the cell at
offset 20 of `stats` (`stOff "errstatus"`) holds 0, as `densenauty`'s
statement gives it.

`outTail`: from `if (stats.errstatus != 0) return 1;` with `errstatus` 0,
every run either reaches one of the two `return 1;` of the output loops,
with the trace a `PutFail` against all of the output's bytes
`labPre fc n ++ wPre fw len` (`hret₁`, `hret₂`), or reaches the first
`free` (canonio.c:88, `hfree`), with the trace extended by `PutsOK` of
`lab`'s bytes then `h`'s, the frame, `R`, and the slots but `i` and `k`
as at the test (`Agree`). With `written_outC` and `written_fail` these are
the two cases of `SaysBody`.
-/

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs.Spec LvccNautyProofs.Top
namespace LvccNautyProofs.Top.MainOut

variable {L : Linked}

/-- **canonio.c:81's test**, `stats.errstatus != 0`: 0 when the cell holds 0. -/
theorem err_val (NL : NautyLink L) {m₀ M : Mem} {A : Act} {S : List Scope} (hAu : A.unit = uCanonio)
    (hF : FrB true L m₀ A S M) {bst : BlockId} {sz al : Nat}
    (hls : look S "stats" = some ⟨"stats", bst, .obj sz al, .undef⟩)
    (hlv : Spec.LiveAt M bst 88 8)
    (he : cellValAt M bst 20 4 true 4 = some 0) (p : Nat → SrcPos) :
    condVal ⟨L, A⟩ M (.mk
      (.cmp .ne (.signed 32)
        (.mk (.conv .lvalue (.mk (.member (.mk (.var (.local "stats")) mainB.ty17 .lvalue (p 217)) 39 4)
          mainB.ty1 .lvalue (p 218)) false false []) mainB.ty1 .rvalue (p 219))
        (.mk (.intConst 0) mainB.ty1 .rvalue (p 220)) false) mainB.ty1 .rvalue (p 221)) =
      some (if cmpNum .ne 0 0 then 1 else 0) := by
  have hb := hF.refBlock hls
  have h5 : L.units[uCanonio]? = some TrackerTheorems.NautyCanonIO.canonio := NL.units _ _ rfl
  have hmo : (memberOf (L.comps A.unit) 39 4).map Member.offset = some 20 := by
    unfold Linked.comps; rw [hAu, h5]; rfl
  have hsz : compSize (L.comps A.unit) 39 = some 88 := by unfold Linked.comps; rw [hAu, h5]; rfl
  obtain ⟨mb, hmb, hmo'⟩ : ∃ mb, memberOf (L.comps A.unit) 39 4 = some mb ∧ mb.offset = 20 := by
    cases h : memberOf (L.comps A.unit) 39 4 with
    | none => rw [h] at hmo; cases hmo
    | some mb => rw [h] at hmo; exact ⟨mb, rfl, Option.some.inj hmo⟩
  obtain ⟨blk, hblk, hal, hobj, hsz', -⟩ := hlv
  have hadd : (addPtr M (.blk bst 0 .whole) 88).isSome := by
    simp [addPtr, hblk, hal, hobj]; omega
  have hloc := locVal_memberV (t := mainB.ty1) (l := p 218) (locVal_var (t := mainB.ty17) (l := p 217) (m := M) hb)
    hmb hsz (by omega) hadd
  rw [hmo', Nat.zero_add] at hloc
  have hT := NL.target
  have hvol : declVol ⟨L, A⟩ (.local "stats") = false := by
    obtain ⟨hs, he'⟩ := lookL_mem hls
    exact (hF.base.slots _ (by simpa [flat] using hs)).vol
  have hvf : volFree ⟨L, A⟩ (.mk (.member (.mk (.var (.local "stats")) mainB.ty17 .lvalue (p 217)) 39 4)
      mainB.ty1 .lvalue (p 218)) = true := by
    simp only [declVol] at hvol
    have hc : (L.comps A.unit)[39]? = (TrackerTheorems.NautyCanonIO.canonio.composites)[39]? := by
      unfold Linked.comps; rw [hAu, h5]
    cases e : A.localVar "stats" with
    | none => simp [volFree, namedObj, e]
    | some lv =>
      rw [e] at hvol
      simp only [volFree, namedObj, e, Option.map_some, hc]
      have hv : lv.type.quals.volatile = false := by simpa using hvol
      have hmv : (TrackerTheorems.NautyCanonIO.canonio.composites[39]?.bind (·.members[4]?)).map
          (·.type.quals.volatile) = some false := by rfl
      rw [hv]
      cases hd : TrackerTheorems.NautyCanonIO.canonio.composites[39]? with
      | none => rfl
      | some d =>
        rw [hd] at hmv
        cases hm : d.members[4]? with
        | none => simp [hm]
        | some mb' =>
          simp only [Option.bind_some, hm, Option.map_some, Option.some.injEq] at hmv
          simp [hm, hmv]
  refine condVal_of_pureVal ?_
  refine ev_cmp rfl rfl rfl ?_ ?_
  · exact pv_memberInt hloc rfl hvf (by rw [hT]; rfl) he
  · c_val

theorem Agree.trans {S₀ S₁ S₂ : List Scope} (h₁ : Agree S₀ S₁) (h₂ : Agree S₁ S₂) : Agree S₀ S₂ :=
  fun x s a b hl => h₂ x s a b (h₁ x s a b hl)

section
variable (NL : NautyLink L) {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {stk : List Frame}

set_option maxHeartbeats 4000000 in
/-- **canonio.c:81-87**: the `errstatus` test, then `lab`'s and `h`'s bytes,
all written (`hfree`), or a `return 1;` after a failed `putbyte` (`hret₁`,
`hret₂`). -/
theorem outTail (so : Nat) (hPS : PutbyteSpec L E I W so) (hIK : VCG.IKeep I K) (hstk : Internal stk)
    (p : Nat → SrcPos) {R : Mem → Prop} {bk bi bL bl bH bh bn bm bst : BlockId} {n len mv sz al : Nat}
    {fc fw : Nat → Int} {A : Act} (hAu : A.unit = uCanonio) {rest : List Stmt} {k₀ : Cont}
    (hR : ∀ M M', R M → MemOK M' → (∀ b, b < M.next → b ∉ [bk, bi] → M'.blocks b = M.blocks b) → R M')
    (hn : n < 2 ^ 31) (hfc : ∀ x, x < n → 0 ≤ fc x ∧ fc x < 2 ^ 31)
    (hlen : len = n * mv) (hmv : mv < 2 ^ 31) (hfw : ∀ x, x < len → 0 ≤ fw x ∧ fw x < 2 ^ 64)
    (hbkl : bk ≠ bl) (hbil : bi ≠ bl) (hbkh : bk ≠ bh) (hbih : bi ≠ bh)
    (hbkP : NL.blk uCanonio "putbyte" ≠ bk) (hbiP : NL.blk uCanonio "putbyte" ≠ bi)
    {m₀ M : Mem} {S : List Scope} (hF : FrB true L m₀ A S M) (hK : ∀ b, K b → b < m₀.next)
    {kv iv : SV} (hlk : look S "k" = some ⟨"k", bk, .int 4 true 4, kv⟩)
    (hli : look S "i" = some ⟨"i", bi, .int 8 false 8, iv⟩)
    (hll : look S "lab" = some ⟨"lab", bL, .ptr, .ptr (.blk bl 0 .whole)⟩)
    (hlh : look S "h" = some ⟨"h", bH, .ptr, .ptr (.blk bh 0 .whole)⟩)
    (hln : look S "n" = some ⟨"n", bn, .int 8 true 8, .int n⟩)
    (hlm : look S "m" = some ⟨"m", bm, .int 8 false 8, .int mv⟩)
    (hls : look S "stats" = some ⟨"stats", bst, .obj sz al, .undef⟩)
    (hA : IntsAt M bl 0 4 true n fc) (hH : IntsAt M bh 0 8 false len fw)
    (hst : Spec.LiveAt M bst 88 8) (he : cellValAt M bst 20 4 true 4 = some 0)
    (hfn : FnBlock M (NL.blk uCanonio "putbyte") uCanonio "putbyte") (hRM : R M) {log : List Event}
    (hret₁ : ∀ k' M lg, (∃ m₀ S, FrB true L m₀ A S M ∧ ∀ b, K b → b < m₀.next) → R M →
      PutFail so log (labPre fc n ++ wPre fw len) lg →
      I (.stmt (mainB.L84 p) k' A stk M, lg) → Reach (openLTS L E) I W Q (.stmt (mainB.L84 p) k' A stk M, lg))
    (hret₂ : ∀ k' M lg, (∃ m₀ S, FrB true L m₀ A S M ∧ ∀ b, K b → b < m₀.next) → R M →
      PutFail so log (labPre fc n ++ wPre fw len) lg →
      I (.stmt (mainB.L87 p) k' A stk M, lg) → Reach (openLTS L E) I W Q (.stmt (mainB.L87 p) k' A stk M, lg))
    (hfree : ∀ M lg, (∃ m₀' S', FrB true L m₀' A S' M ∧ (∀ b, K b → b < m₀'.next) ∧ Agree S S') → R M →
      (∃ evs₁ evs₂, lg = log ++ evs₁ ++ evs₂ ∧ PutsOK so (labPre fc n) evs₁ ∧ PutsOK so (wPre fw len) evs₂) →
      I (.stmt (mainB.L88 p) (.seq rest k₀) A stk M, lg) →
      Reach (openLTS L E) I W Q (.stmt (mainB.L88 p) (.seq rest k₀) A stk M, lg))
    (hI : I (.stmt (mainB.L81_2 p) (.seq (mainB.L82_3 p :: mainB.L85_3 p :: mainB.L88 p :: rest) k₀) A stk M, log)) :
    Reach (openLTS L E) I W Q
      (.stmt (mainB.L81_2 p) (.seq (mainB.L82_3 p :: mainB.L85_3 p :: mainB.L88 p :: rest) k₀) A stk M, log) := by
  unfold mainB.L81_2 at hI ⊢
  refine reach_vcg_iteC hIK hF (err_val NL hAu hF hls hst he p) hK hI ?_ ?_
  · intro _ _ _ _ _ hx; simp [cmpNum] at hx
  intro cs M₁ hF₁ hob hK₁ _ hI₁
  obtain ⟨cs', rfl, -⟩ := hob
  refine reach_nullSeq hIK hI₁ fun hI₂ => ?_
  have hbh : bh ∉ [bk, bi] := by simp [Ne.symm hbkh, Ne.symm hbih]
  refine labLoop NL so hPS hIK hstk p (R := fun M => R M ∧ IntsAt M bh 0 8 false len fw) hAu
    (fun M M' h hok he => ⟨hR M M' h.1 hok he, intsAt_of_eq hok h.2 (he bh h.2.lt hbh)⟩)
    hn hfc hbkl hbil hbkP hbiP hF₁ hK₁ hlk hli hll hln (hA.of_blocks (Nat.le_refl _) rfl) hfn
    ⟨hR _ _ hRM hF₁.base.ok fun _ _ _ => rfl, hH.of_blocks (Nat.le_refl _) rfl⟩
    (fun k' M lg hF hR' hpf hI => hret₁ k' M lg hF hR'.1 (hpf.mono (List.prefix_append _ _)) hI) ?_ hI₂
  rintro M₂ lg₂ ⟨-, m₀₂, S₂, hF₂, hK₂, ⟨kv₂, hlk₂⟩, hli₂, -, -, -, hfn₂, ⟨hR₂, hH₂⟩, hAg₂, evs₁, rfl, hP₁⟩ hI₃
  refine reach_nullSeq hIK hI₃ fun hI₄ => ?_
  refine hLoop NL so hPS hIK hstk p (R := R) hAu hR hlen hn hmv hfw hbkh hbih hbkP hbiP hF₂ hK₂ hlk₂ hli₂
    (hAg₂ _ _ (by decide) (by decide) hlh) (hAg₂ _ _ (by decide) (by decide) hln)
    (hAg₂ _ _ (by decide) (by decide) hlm) hH₂ hfn₂ hR₂
    (fun k' M lg hF hR' hpf hI => hret₂ k' M lg hF hR' (hpf.lift hP₁) hI) ?_ hI₄
  rintro M₃ lg₃ ⟨-, m₀₃, S₃, hF₃, hK₃, -, -, -, -, -, -, -, hR₃, hAg₃, evs₂, rfl, hP₂⟩ hI₅
  refine reach_nullSeq hIK hI₅ fun hI₆ => ?_
  exact hfree M₃ _ ⟨m₀₃, S₃, hF₃, hK₃, hAg₂.trans hAg₃⟩ hR₃ ⟨evs₁, evs₂, rfl, hP₁, hP₂⟩ hI₆

end

/-- info: 'LvccNautyProofs.Top.MainOut.outTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms outTail

/-! ### The trace as `Plan.says` reads it -/

section
open TrackerTheorems.Common TrackerTheorems.Top TrackerTheorems.Text

theorem libCalls_append {W : World} {p t : List Event} (h₁ : LibCalls W p) (h₂ : LibCalls W t) :
    LibCalls W (p ++ t) := fun f args sp he => by
  rcases List.mem_append.1 he with he | he
  · exact h₁ f args sp he
  · exact h₂ f args sp he

theorem libCalls_putEvs {W : World} (hput : ∃ fn ∈ W.libc, fn.name = "putchar") (c : BitVec 32) (sp : Nat)
    (rv : BitVec 32) (ops : List EnvOp) : LibCalls W (putEvs c sp rv ops) := fun f args sp' he => by
  simp [putEvs] at he
  obtain ⟨rfl, -, -⟩ := he
  exact hput

/-- `putchar` is the only function `PutsOK`'s events call. -/
theorem PutsOK.libCalls {W : World} (hput : ∃ fn ∈ W.libc, fn.name = "putchar") {so : Nat} {bs : List Nat}
    {evs : List Event} (h : PutsOK so bs evs) : LibCalls W evs := by
  induction h with
  | nil => exact fun _ _ _ he => by cases he
  | snoc _ _ _ ih => exact libCalls_append ih (libCalls_putEvs hput _ _ _ _)

theorem PutFail.libCalls {W : World} (hput : ∃ fn ∈ W.libc, fn.name = "putchar") {so : Nat}
    {log₀ lg : List Event} {full : List Nat} (h₀ : LibCalls W log₀) (h : PutFail so log₀ full lg) : LibCalls W lg := by
  obtain ⟨bs, evs, b, sp, rv, ops, rfl, hP, -, -, -⟩ := h
  exact libCalls_append (libCalls_append h₀ (hP.libCalls hput)) (libCalls_putEvs hput _ _ _ _)

/-- Model's `outC` is a text of bytes. -/
theorem bytes_outC (cs : List Int) (ws : List (BitVec 64)) : Bytes ((outC cs ws).map Char.ofNat) := by
  intro ch hch
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hch
  have h := outC_lt cs ws x hx
  unfold Char.ofNat
  split
  · simp [Char.ofNatAux, Char.toNat]; omega
  · simp

/-- **`SaysBody` when the bytes are all written**: after a quiet `log₀`
calling only `W`'s functions, `lab`'s bytes then `h`'s, then any events
`t` that write nothing (the frees), the text is Model's `outC`. -/
theorem saysBody_out {W : World} {Pt : List Char → Prop} {cs : List Int} {ws : List (BitVec 64)}
    (hPt : Pt ((outC cs ws).map Char.ofNat)) (hput : ∃ fn ∈ W.libc, fn.name = "putchar")
    {so n : Nat} {fc fw : Nat → Int} {log₀ evs₁ evs₂ t : List Event}
    (h₀ : scan [] log₀ = ([], false)) (hc₀ : LibCalls W log₀)
    (hcs : (List.range n).map fc = cs) (hw : ∀ i (hi : i < ws.length), fw i = (ws[i]).toNat)
    (h₁ : PutsOK so (labPre fc n) evs₁) (h₂ : PutsOK so (wPre fw ws.length) evs₂)
    (ht : ∀ pend, scan pend t = ([], false)) (hct : LibCalls W t) :
    SaysBody W Pt (log₀ ++ evs₁ ++ evs₂ ++ t) := by
  obtain ⟨hnf, hwr⟩ := written_outC h₀ hcs hw h₁ h₂
  have hs := scan_append_skip ht (log₀ ++ evs₁ ++ evs₂)
  have hw' : written (log₀ ++ evs₁ ++ evs₂ ++ t) = (outC cs ws).map Char.ofNat := by
    unfold written; rw [hs]; exact hwr
  refine ⟨⟨⟨_, hPt, bytes_outC cs ws, hw' ▸ List.prefix_refl _⟩,
    libCalls_append (libCalls_append (libCalls_append hc₀ (h₁.libCalls hput)) (h₂.libCalls hput)) hct⟩,
    fun _ => hw' ▸ hPt⟩

/-- **`SaysBody` after a failed `putbyte`**: the failure is reported, and what
was written is a prefix of Model's `outC`. -/
theorem saysBody_fail {W : World} {Pt : List Char → Prop} {cs : List Int} {ws : List (BitVec 64)}
    (hPt : Pt ((outC cs ws).map Char.ofNat)) (hput : ∃ fn ∈ W.libc, fn.name = "putchar")
    {so : Nat} {log₀ lg : List Event} {full : List Nat}
    (h₀ : scan [] log₀ = ([], false)) (hc₀ : LibCalls W log₀) (hf : full <+: outC cs ws)
    (h : PutFail so log₀ full lg) : SaysBody W Pt lg := by
  obtain ⟨hof, hwr⟩ := written_fail h₀ hf h
  exact ⟨⟨⟨_, hPt, bytes_outC cs ws, hwr⟩, h.libCalls hput hc₀⟩, fun hn => absurd hof hn⟩

end

/-- info: 'LvccNautyProofs.Top.MainOut.saysBody_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms saysBody_out

/-- info: 'LvccNautyProofs.Top.MainOut.saysBody_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms saysBody_fail

end LvccNautyProofs.Top.MainOut

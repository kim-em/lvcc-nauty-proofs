/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Top.MainOutTail
import LvccNautyProofs.C.DenseFrame
import TrackerTheorems.VCG.LibcStmt

/-!
# `putbyte`'s body meets `PutbyteSpec`, canonio.c:34-37 (WP5, T1)

`putbyteSpec_of`: `return putchar((int)(b & 0xff)) != EOF;` meets `PutbyteSpec`,
by `reach_vcg_entryH` and the libc statement rule `reach_vcg_retPutcharCmp`
(#1804). The argument's value is `b & 255` (`pcArg_val`), its ABI value
`putArg b`, and the return keeps every block (`FrB.ret`, `sco_keepsH`).

Its premises, coordinator-approved 28 Dec, are the environment's `putchar`
contract (`hE`), the call's link and memory facts at putbyte's statement
(`hX`: `ExtOK`, and `ReadsSettled` of `stdout`), the invariant kept by the
call's two events for the byte the statement passes (`hIc`, `hIr`, the rule's
`EnvOps` antecedent kept), and the waits (`hW`). They are obligations on the
top-level invariant: `hX` waits on `StdoutAt`, and `hIc`/`hIr` on an invariant
that pins `pcArg`'s byte at canonio.c:36 as the next byte of the output.
-/

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs.Spec LvccNautyProofs.Top
namespace LvccNautyProofs.Top.MainOut
c_body putbyteB := (fb uCanonio "putbyte").body

/-- `(int)(b & 255)`, canonio.c:36. -/
noncomputable abbrev pcArg (p : Nat → SrcPos) : Ast.Expr :=
  .mk (.conv .cast (.mk (.arith .bitAnd (.unsigned 64)
      (.mk (.conv .lvalue (.mk (.var (.local "b")) putbyteB.ty2 .lvalue (p 2)) false false []) putbyteB.ty2 .rvalue (p 3))
      (.mk (.conv .usualArith (.mk (.intConst 255) putbyteB.ty3 .rvalue (p 4)) false false []) putbyteB.ty2 .rvalue (p 5))
      false) putbyteB.ty2 .rvalue (p 6)) true false []) putbyteB.ty3 .rvalue (p 7)
noncomputable abbrev putcharF (p : Nat → SrcPos) : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global "putchar")) putbyteB.ty0 .lvalue (p 0)) false false []) putbyteB.ty1
    .rvalue (p 1)
noncomputable abbrev putcharTy : FunType := .mk putbyteB.ty3 [putbyteB.ty3] false true
noncomputable abbrev eofE (p : Nat → SrcPos) : Ast.Expr :=
  .mk (.unary .neg (.signed 32) (.mk (.intConst 1) putbyteB.ty3 .rvalue (p 9))) putbyteB.ty3 .rvalue (p 10)
theorem L36_eq (p : Nat → SrcPos) :
    putbyteB.L36 p = .ret (some (.mk (.cmp .ne (.signed 32)
      (callGE (putcharF p) #[pcArg p] putcharTy false putbyteB.ty3 .rvalue (p 8)) (eofE p) false) putbyteB.ty3
      .rvalue (p 11))) := rfl

variable {L : Linked}

/-- `(int)(b & 255)`'s value. -/
theorem pcArg_val (hT : L.target = Target.x86_64_linux) {m₀ M : Mem} {A : Act} {S : List Scope}
    (hF : FrB true L m₀ A S M) {bb : BlockId} {b : Nat}
    (hl : look S "b" = some ⟨"b", bb, .int 8 false 8, .int b⟩) (hb : b < 2 ^ 64) (p : Nat → SrcPos) :
    pureVal ⟨L, A⟩ M (pcArg p) = some ((b &&& 255 : Nat) : Int) := by
  have h255 : b &&& 255 ≤ 255 := Nat.and_le_right
  c_val <;> omega

section
variable (NL : NautyLink L) {E : EnvSpec} {I W : State × List Event → Prop} {K : BlockId → Prop}

/-- **`putbyte`'s body meets `PutbyteSpec`** (module documentation). -/
theorem putbyteSpec_of (so : Nat) (hIK : VCG.IKeep I K) (hE : E.contract "putchar" = Libc.putcharS so)
    (hX : ∀ p k A stk M log, I (.stmt (putbyteB.L36 p) k A stk M, log) → A.unit = uCanonio → ∀ v : Nat, v < 256 →
      ExtOK L E A "putchar" putcharTy (NL.blk uCanonio "putchar") #[pcArg p] [.int v] M ∧
        ReadsSettled M (Libc.StdoutRange so))
    (hIc : ∀ p k A stk M log (v : Nat), I (.stmt (putbyteB.L36 p) k A stk M, log) → A.unit = uCanonio → v < 256 →
      pureVal ⟨L, A⟩ M (pcArg p) = some (v : Int) →
      ∀ s sp, I (s, log) → I (s, log ++ [.extCall "putchar" [.mk 32 (BitVec.ofNat 32 v)] sp]))
    (hIr : ∀ p k A stk M log (v : Nat), I (.stmt (putbyteB.L36 p) k A stk M, log) → A.unit = uCanonio → v < 256 →
      pureVal ⟨L, A⟩ M (pcArg p) = some (v : Int) →
      ∀ s sp hh r ops, (callMem L A M "putchar" hh putcharTy #[pcArg p] [.int v]).EnvOps
          (E.area (log ++ [.extCall "putchar" [.mk 32 (BitVec.ofNat 32 v)] sp])) ops
          (callMem L A M "putchar" hh putcharTy #[pcArg p] [.int v]) →
        VCG.PutcharSRes so (BitVec.ofNat 32 v) r ops → I (s, log) →
        I (s, log ++ [.extCall "putchar" [.mk 32 (BitVec.ofNat 32 v)] sp, .extRet (some (.mk 32 r)) ops]))
    (hW : ∀ c', PutWx c' → W c') : PutbyteSpec L E I W so := by
  intro log Q m stk args hstk hIe hok ⟨b, hb, hargs⟩ hk
  subst hargs
  have hT := NL.target
  obtain ⟨p, hp⟩ := putbyteB.eq
  unfold VCG.entryState at hIe ⊢
  have hps : (fb uCanonio "putbyte").params.size = 1 := by rfl
  have hnm : VCG.paramNames (fb uCanonio "putbyte") = ["b"] := by rfl
  rw [hps, hnm] at hIe ⊢
  rw [hp] at hIe ⊢
  refine reach_vcg_entryH (xs := ["b"]) (ls := [.int 8 false 8]) hok rfl rfl (by decide) ?hpo hIe ?hb
  case hpo =>
    refine ParamsOK.consInt (hT ▸ IntParam.x86' rfl rfl rfl rfl) ?_ ?_ ParamsOK.nil'
    · exact fits_unsigned hb
    · simp only [VerifiedCC.Logic.declVol, bindFrom_localVar]; rfl
  case hb =>
    intro M' _ hF hI'
    unfold putbyteB.body putbyteB.L36_2 at hI' ⊢
    refine reach_block_nil hIK hI' fun hI₂ => reach_nullSeq hIK hI₂ fun hI₃ => ?_
    have hl : look [⟨m.next, 1, namedSlots ["b"] [.int (b : Int)] [.int 8 false 8] m.next⟩] "b" =
        some ⟨"b", m.next, .int 8 false 8, .int b⟩ := by rfl
    have hv256 : b &&& 255 < 256 := by have := @Nat.and_le_right b 255; omega
    have hpv := pcArg_val hT hF hl hb p
    obtain ⟨hx, hset⟩ := hX p _ _ stk M' log hI₃ rfl (b &&& 255) hv256
    have hc := hIc p _ _ stk M' log (b &&& 255) hI₃ rfl hv256 hpv
    have hr := hIr p _ _ stk M' log (b &&& 255) hI₃ rfl hv256 hpv
    have hcv : BitVec.ofNat 32 (b &&& 255) = putArg b := by
      rw [Nat.and_two_pow_sub_one_eq_mod b 8]
    rw [hcv] at hc hr
    rw [L36_eq] at hI₃ ⊢
    have hav : argVals ⟨L, bindFrom (Act.start uCanonio (fd uCanonio "putbyte") (fb uCanonio "putbyte")) ["b"] m.next⟩ M' [pcArg p] = some [.int ((b &&& 255 : Nat) : Int)] := by
      simp only [argVals, argVal_of_pureVal hpv]
    have hrb : refBlock ⟨L, bindFrom (Act.start uCanonio (fd uCanonio "putbyte") (fb uCanonio "putbyte")) ["b"] m.next⟩ (.global "putchar" none) = some (NL.blk uCanonio "putchar") := by
      simp only [refBlock]; exact NL.resolves _ _ _ rfl (.inl (by decide +kernel))
    refine reach_vcg_retPutcharCmp (cv := putArg b) hF hE hx rfl (by rw [hT]; rfl) ?hab hset ⟨_, _, _, _, _, _, rfl, rfl⟩
      hIK hI₃ hc (fun s sp hh r ops he hres => hr s sp hh r ops he hres) hW
      (FnG.src_var hrb) hav ?_
    case hab =>
      intro abis h
      have e : (argTys #[pcArg p]).zip [Val.int ((b &&& 255 : Nat) : Int)] = [(.int .int, .int ((b &&& 255 : Nat) : Int))] := rfl
      rw [e] at h
      cases h with
      | cons ha hn =>
        cases hn
        cases ha with
        | int hs =>
          rw [hT] at hs
          cases hs
          have h255 : b &&& 255 = b % 256 := Nat.and_two_pow_sub_one_eq_mod b 8
          simp only [putArg, h255, List.cons.injEq, and_true]
          show AbiVal.mk 32 (BitVec.ofInt 32 ((b % 256 : Nat) : Int)) = _
          congr 1
    intro sp hh rv ops Mr _ hres _ hbl _ hokM _ hF₂ hI₄
    obtain ⟨hKp, hOKp⟩ := hF₂.ret (k := .seq [] (.endBlock [] (.endBlock (List.range' m.next 1) .stop)))
      (by simp [Cont.scopes, scopes])
    have he : (if cmpNum .ne rv.toInt (-1) then (1 : Int) else 0) = if rv.toInt = -1 then 0 else 1 := by
      by_cases h : rv.toInt = -1 <;> simp [cmpNum, h]
    exact hk _ _ _ _ _ hI₄ rfl rfl hOKp ⟨b, rfl, sp, rv, ops, rfl, hres, by rw [he],
      LvccNautyProofs.C.DenseFrame.sco_keepsH (changesOnly_self hok.fresh) hKp⟩
end

/-- info: 'LvccNautyProofs.Top.MainOut.putbyteSpec_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms putbyteSpec_of

end LvccNautyProofs.Top.MainOut

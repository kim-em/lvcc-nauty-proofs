/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import TrackerTheorems.VCG.ReachIncIdx

/-!
# The rule `fmptn`'s body needs that the pin does not have yet

`if (lab[++i] < lmin)` (nautil.c:442) has a side effect in its test, so
it needs ad4a's `reach_vcg_iteIdx` (PR3d-1b), which is not on the pin.
`IteIdxRule` is its statement, copied verbatim from lvcc
`ea7e4c15912c0f31da3aee7469a557a07b7dccd7` (pr3d-wt; the file last changed
in `da5b14967aebad72215af5facc68146028c0f56e`),
`TrackerTheorems/VCG/ReachIncIdx.lean:178`. `fmptnBody` takes it as a
hypothesis; when PR3d-1b lands it is that rule.
-/

namespace LvccNautyProofs.C.FmptnRules
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### The premise -/

/-- **`reach_vcg_iteIdx`** (lvcc `ea7e4c15912c0f31da3aee7469a557a07b7dccd7`,
`TrackerTheorems/VCG/ReachIncIdx.lean:178`): `if (O[I] op R) tb else eb`
for `I` a `++`/`--` of an integer slot `x`. -/
def IteIdxRule : Prop :=
  ∀ {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {kk : Cont} {stk : List Frame},
    VCG.IKeep I K → Fr L m₀ A Sc M → ∀ {x : String} {s : Slot}, look Sc x = some s → ∀ {n : Nat}
    {sg : Bool} {al : Nat}, s.lay = .int n sg al → ∀ {z : Int}, s.v = .int z → ∀ {t : QualType}
    {l : SrcPos}, LayOK L A t (.int n sg al) → ∀ {kl : IntKind}, t.ty = .int kl → ∀ {pre inc : Bool}
    {kd : ArithKind} {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int},
    ct.ty = .int kc → arithIntOf kd = some (sg', w) →
    intArith (if inc then .add else .sub) sg' w (convInt L.target kc z) 1 = some r →
    ∀ {O : Ast.Expr} {bo : BlockId} {off : Nat}, ptrVal ⟨L, A⟩ M O = some (.blk bo off .whole) →
    (∀ e₀, Sub e₀ O → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀) →
    LoadsAvoid ⟨L, A⟩ M s.b O →
    ∀ {ne : Nat} {sge : Bool} {len : Nat} {f : Nat → Int}, IntsAt M bo off ne sge len f → bo ≠ s.b →
    0 ≤ incVal L.target pre kl z r → incVal L.target pre kl z r < len →
    ∀ {tyI : QualType} {catI : ValueCat} {locI : SrcPos} {tP : QualType} {catP : ValueCat} {locP : SrcPos}
    {sb : Bool} {tL : QualType} {lL : SrcPos} {kC : IntKind}, tL.ty = .int kC →
    tL.quals.volatile = false → accessOf L.target (L.enums A.unit) tL = some (.int ne sge, ne) →
    volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd O (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l)
      kd ct fe) tyI catI locI) ne false) tP catP locP) sb) tL .lvalue lL) = true →
    ∀ {cL fL : Bool} {rL : List ConvKind} {tC : QualType} {catC : ValueCat} {lC : SrcPos}, tC.ty = .int kC →
    ∀ {o : CmpOp} {kcm : CmpKind} {R : Ast.Expr} {fe' : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {y : Int}, cmpIsInt kcm → pureVal ⟨L, A⟩ M R = some y →
    (∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀) →
    LoadsAvoid ⟨L, A⟩ M s.b R → ∀ {v' : Int}, wrapInt sg n (convInt L.target kl r) = v' →
    ∀ {tb eb : Stmt}, (∀ b, K b → b < m₀.next) →
    I (.stmt (.ite (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) tb eb) kk A stk M, log) →
    (∀ M', Fr L m₀ A (upd Sc x (.int v')) M' →
      I (.stmt (if cmpRes o (f (incVal L.target pre kl z r).toNat) y ≠ 0 then tb else eb) kk A stk M', log) →
      Reach (openLTS L E) I W Q
        (.stmt (if cmpRes o (f (incVal L.target pre kl z r).toNat) y ≠ 0 then tb else eb) kk A stk M', log)) →
    Reach (openLTS L E) I W Q (.stmt (.ite (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) tb eb) kk A stk M, log)

end LvccNautyProofs.C.FmptnRules

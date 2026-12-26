/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import TrackerTheorems.VCG.ReachIncIdx

/-!
# The rule `orbjoin`'s body needs that the pin does not have yet

`if ((orbits[i] = orbits[orbits[i]]) == i)` (nautil.c:284) assigns in its
test, into the caller's array, so it needs `reach_vcg_iteAsgLt` (PR3d),
which is not on the pin. `IteAsgLtRule` is its statement, copied verbatim
from lvcc `15c10829a460922628204ba336ba5c035d449c06` (branch `pr3d-asg`;
the file last changed in that commit), `TrackerTheorems/VCG/AsgCmpV.lean:706`,
its section variables (`AsgCmpV.lean:672`) bound first. `orbjoinBody` takes
it as a hypothesis; when the rule lands it is that rule.

Its hypotheses are met: `orbjoinBody` discharges every one of them at
nautil.c:284 (`Orbjoin.cmp_step`), from the body's own premises.
-/

namespace LvccNautyProofs.C.OrbjoinRules
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- **`reach_vcg_iteAsgLt`** (lvcc `15c10829a460922628204ba336ba5c035d449c06`,
`TrackerTheorems/VCG/AsgCmpV.lean:706`): `if ((lv = e) op R) tb else eb`
for `lv` an integer lvalue into a block below the frame's entry memory's
`next`, unshared and not protected. -/
def IteAsgLtRule : Prop :=
  ∀ {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame},
    IKeep I K → Fr L m₀ A S M → ∀ {lhs rhs : Ast.Expr} {b off : Nat}
    {c : Chunk} {al : Nat} {v : Int} {bs : List AByte}, AsgL ⟨L, A⟩ M lhs rhs b off c al (.int v) bs →
    b < m₀.next → (∀ blk, M.blocks b = some blk → blk.shared = false) →
    ∀ {tyA : QualType} {catA : ValueCat} {locA : SrcPos} {o : CmpOp} {kcm : CmpKind} {R : Ast.Expr} {fe' : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {y : Int}, cmpIsInt kcm → pureVal ⟨L, A⟩ M R = some y →
    (∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (VerifiedCC.Logic.setMem M b off bs) M e₀) →
    LoadsAvoid ⟨L, A⟩ M b R → ∀ {tS eS : Stmt}, ¬ K b → (∀ b, K b → b < m₀.next) →
    I (.stmt (.ite (.mk (.cmp o kcm (.mk (.assign lhs rhs) tyA catA locA) R fe') ty cat loc) tS eS) k A stk M,
      log) →
    (∀ M', Fr L (VerifiedCC.Logic.setMem m₀ b off bs) A S M' →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off bs).next) →
      I (.stmt (if cmpRes o v y ≠ 0 then tS else eS) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (if cmpRes o v y ≠ 0 then tS else eS) k A stk M', log)) →
    Reach (openLTS L E) I W Q
      (.stmt (.ite (.mk (.cmp o kcm (.mk (.assign lhs rhs) tyA catA locA) R fe') ty cat loc) tS eS) k A stk M, log)

end LvccNautyProofs.C.OrbjoinRules

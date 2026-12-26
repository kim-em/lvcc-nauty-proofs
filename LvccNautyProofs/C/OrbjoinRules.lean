/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import TrackerTheorems.VCG.ReachIncIdx
import TrackerTheorems.VCG.FrameStore

/-!
# The rule `orbjoin`'s body needs that the pin does not have yet

`if ((orbits[i] = orbits[orbits[i]]) == i)` (nautil.c:284) assigns in its
test, into the caller's array, so it needs `reach_vcg_iteAsgLtS` (PR3d),
which is not on the pin. `IteAsgLtRule` is its statement, copied verbatim
from lvcc `3a7aede0164995004a3c91585faf02e590e5c940` (branch `pr3d-asgS`;
the file last changed in that commit), `TrackerTheorems/VCG/AsgCmpS.lean:37`,
its section variables (`AsgCmpS.lean:26`) bound first. `orbjoinBody` takes
it as a hypothesis; when the rule lands it is that rule. It asks `StoreOK`
of the written block (an integer's bytes: `StoreOK.ints`), not that the
block is unshared.

Its hypotheses are met: `orbjoinBody` discharges every one of them at
nautil.c:284 (`Orbjoin.cmp_step`), from the body's own premises.
-/

namespace LvccNautyProofs.C.OrbjoinRules
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- **`reach_vcg_iteAsgLtS`** (lvcc `3a7aede0164995004a3c91585faf02e590e5c940`,
`TrackerTheorems/VCG/AsgCmpS.lean:37`): `if ((lv = e) op R) tb else eb`
for `lv` an integer lvalue into a block below the frame's entry memory's
`next`, the store `StoreOK`, the block not protected. -/
def IteAsgLtRule : Prop :=
  ∀ {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame},
    IKeep I K → FrB heap L m₀ A S M → ∀ {lhs rhs : Ast.Expr} {b off : Nat}
    {c : Chunk} {al : Nat} {v : Int} {bs : List AByte}, AsgL ⟨L, A⟩ M lhs rhs b off c al (.int v) bs →
    b < m₀.next → StoreOK M b bs →
    ∀ {tyA : QualType} {catA : ValueCat} {locA : SrcPos} {o : CmpOp} {kcm : CmpKind} {R : Ast.Expr} {fe' : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {y : Int}, cmpIsInt kcm → pureVal ⟨L, A⟩ M R = some y →
    (∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (VerifiedCC.Logic.setMem M b off bs) M e₀) →
    LoadsAvoid ⟨L, A⟩ M b R → ∀ {tS eS : Stmt}, ¬ K b → (∀ b, K b → b < m₀.next) →
    I (.stmt (.ite (.mk (.cmp o kcm (.mk (.assign lhs rhs) tyA catA locA) R fe') ty cat loc) tS eS) k A stk M,
      log) →
    (∀ M', FrB heap L (VerifiedCC.Logic.setMem m₀ b off bs) A S M' →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off bs).next) →
      I (.stmt (if cmpRes o v y ≠ 0 then tS else eS) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (if cmpRes o v y ≠ 0 then tS else eS) k A stk M', log)) →
    Reach (openLTS L E) I W Q
      (.stmt (.ite (.mk (.cmp o kcm (.mk (.assign lhs rhs) tyA catA locA) R fe') ty cat loc) tS eS) k A stk M, log)

end LvccNautyProofs.C.OrbjoinRules

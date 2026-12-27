/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Specs
import TrackerTheorems.Logic.MemOK

/-!
# `ASpecDJ`: `ASpecD` with the arguments' ambiguities joinable

AmbJoin ruling (c): a body whose pointer arguments may be ambiguous (`.amb`) is
proved against `ASpecD`'s `Pre` with `AmbJoin m (ValsAmb args)` added, which
`reach_vcg_entryH` asks of the arguments it stores. A caller discharges the
conjunct by `argVals_ambJoin` (VCG/CallLibc.lean). Not a Spec: `ASpecDJ.of_literal`
makes any `ASpecD` one, so the conjunct only strengthens `Pre`.
-/

namespace LvccNautyProofs.C
open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast LvccNautyProofs.Spec

/-- **`ASpecD` with the arguments' ambiguities joinable at the entry memory**
(AmbJoin ruling (c)): what a body with `.amb` arguments is proved against;
callers discharge the extra conjunct by `argVals_ambJoin`. -/
def ASpecDJ {L : Linked} (S : NautyLink L) (E : EnvSpec) (I W : State × List Event → Prop) (u : Nat)
    (fd₀ : FunctionDecl) (fb₀ : FunctionBody) (n : Nat) (d : Dyns) (Pre : List Val → Mem → Prop)
    (Post : Dyns → List Val → Mem → Val → Mem → Prop) : Prop :=
  ASpecD S E I W u fd₀ fb₀ n d (fun args m => Pre args m ∧ AmbJoin m (ValsAmb args)) Post

/-- **An `ASpecD` is an `ASpecDJ`**: the conjunct only strengthens `Pre` (the
satisfiability witness of `ASpecDJ`'s extra premise). -/
theorem ASpecDJ.of_literal {L : Linked} {S : NautyLink L} {E : EnvSpec} {I W : State × List Event → Prop}
    {u : Nat} {fd₀ : FunctionDecl} {fb₀ : FunctionBody} {n : Nat} {d : Dyns} {Pre : List Val → Mem → Prop}
    {Post : Dyns → List Val → Mem → Val → Mem → Prop} (h : ASpecD S E I W u fd₀ fb₀ n d Pre Post) :
    ASpecDJ S E I W u fd₀ fb₀ n d Pre Post := by
  unfold ASpecDJ ASpecD at *
  exact VCG.OpenSpec.mono h (fun _ _ _ hp => ⟨hp.1, hp.2.1.1, hp.2.2⟩) (fun _ _ _ _ _ _ _ hq => hq)

/-- info: 'LvccNautyProofs.C.ASpecDJ.of_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ASpecDJ.of_literal

end LvccNautyProofs.C

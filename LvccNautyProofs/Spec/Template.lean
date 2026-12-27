/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import TrackerTheorems.Logic.Open
import TrackerTheorems.Logic.Frame
import TrackerTheorems.Logic.Keeps
import TrackerTheorems.Logic.MemOK
import TrackerTheorems.VCG.Spec
import TrackerTheorems.VCG.Reach
import LvccNautyProofs.C.Nextelement

/-!
# The shape of every function specification (WP0, frozen)

Every C function of the nauty link gets its specification in one of two
shapes. Both depend only on lvcc's semantics (`Exec`, `Reach`, `openLTS`),
not on any tactic.

- `SilentSpec`: from the function's entry, with arguments `args` pushed
  in the caller's memory `m` (`entryState`), every execution takes silent
  steps only and returns some value `r`, in a memory whose frame-freed
  form `M` is sound and satisfies `Post args m r M`. It is for the
  functions that make no external call under their precondition: no
  `malloc` (their `DYNALLOC1` arrays already big enough) and no output.
- `OpenSpec`: the same in the open semantics with events (`Reach` on
  `openLTS`), with an invariant `P` of the trace and waiting states `W`. It
  is for the functions that may call `malloc` or `free` (the first call
  of a `DYNALLOC1`, the `*_freedyn` functions, `nauty`, `densenauty` and
  `main`).

`SilentSpec.open` turns the first into the second, so a caller in the open
semantics can use either.

v16: specs before v16 that quantified over all stacks were false for stacks with
a pending external frame, and none was proved. On this branch the shapes are
lvcc's own, whose `OpenSpec` asks `Internal stk` (main's copies follow it).

These are abbrevs of lvcc's untrusted VCG definitions; they are proof scaffolding, and
the trusted `CanonStatement` does not depend on them (statement-deps golden).
The golden is lvcc's `tests/statement-deps/TrackerTheorems.NautyCanonIO.CanonStatement.txt`.

The postcondition is continuation-passing, as in lvcc's tracker proofs
(`TrackerTheorems.Heapsort.SiftSpec`): the specification holds for every
continuation that accepts every return the postcondition allows.
-/

namespace LvccNautyProofs.Spec

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! On the `vcg-pinned` branch every shape is lvcc's own (`TrackerTheorems/VCG/Spec.lean`
and `Reach.lean`, at the pinned VCG commit), so the VCG rules apply to them as they stand. -/

abbrev paramNames := VerifiedCC.Logic.VCG.paramNames
abbrev entryState := VerifiedCC.Logic.VCG.entryState
abbrev SilentSpec := VerifiedCC.Logic.VCG.SilentSpec
abbrev memOf := VerifiedCC.Logic.VCG.memOf
abbrev Kept := VerifiedCC.Logic.VCG.Kept
abbrev IKeep := VerifiedCC.Logic.VCG.IKeep
abbrev OpenSpec := VerifiedCC.Logic.VCG.OpenSpec

/-- A silent specification is an open one, with the trace unchanged, for an
invariant of the trace alone. -/
theorem SilentSpec.open {L : Linked} {E : EnvSpec} {u : Nat} {d : FunctionDecl} {b : FunctionBody}
    {Pre : List Val → Mem → Prop} {Post : List Val → Mem → Val → Mem → Prop}
    (h : SilentSpec L E u d b Pre Post) (P : List Event → Prop) (W : State × List Event → Prop) :
    OpenSpec L E (fun c => P c.2) W u d b (fun _ => Pre) (fun log args m r log' M => log' = log ∧ Post args m r M) :=
  VerifiedCC.Logic.VCG.SilentSpec.open h P W

end LvccNautyProofs.Spec

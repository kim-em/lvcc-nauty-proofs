/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Link

/-!
# WP4: nauty's locals and parameters have positive size (untrusted)

The callers' locals part of `NoEmptyLive` along nauty's run (ALL.txt row
507): every automatic object of the search's units, `nauty.c`, `nautil.c`
and `naugraph.c` (units 0-2), each function's locals and parameters, has a
complete type of positive size, so a call's activation allocates no block of
size 0 (a9fd's `ActTy`). The check is WP5's `canonioLocalsB`
(Top/NoEmptyLive.lean) over any unit, checked by the kernel per unit.
-/

namespace LvccNautyProofs.C.NautyLocals

open VerifiedCC VerifiedCC.C LeanCFrontend LeanCFrontend.Ast TrackerTheorems.NautyCanonIO

/-- Every local and parameter of every function body of `p` has a complete
type of positive size (`objSize` on x86-64 Linux, `p`'s own composites and
enums). WP5's `canonioLocalsB` is this at `canonio`. -/
def localsPosB (p : Ast.Program) : Bool :=
  p.functions.toList.all fun f => match f.body with
    | some bd => (bd.locals.toList ++ bd.params.toList.map (·.var)).all fun lv =>
        match objSize .x86_64_linux p.composites p.enums lv.type.ty with
        | some n => decide (0 < n)
        | none => false
    | none => true

theorem nautil_locals_ok : localsPosB nautil = true := by decide +kernel

theorem naugraph_locals_ok : localsPosB naugraph = true := by decide +kernel

theorem nauty_locals_ok : localsPosB nauty = true := by decide +kernel

/-- The check is not vacuous: the units' automatic objects, counted. -/
def localsCount (p : Ast.Program) : Nat :=
  p.functions.toList.foldl (fun a f => a + match f.body with
    | some bd => bd.locals.size + bd.params.size | none => 0) 0

/-- info: (92, 168, 133) -/
#guard_msgs in #eval (localsCount nauty, localsCount nautil, localsCount naugraph)

/-- info: 'LvccNautyProofs.C.NautyLocals.nauty_locals_ok' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms nauty_locals_ok

/-- info: 'LvccNautyProofs.C.NautyLocals.nautil_locals_ok' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms nautil_locals_ok

/-- info: 'LvccNautyProofs.C.NautyLocals.naugraph_locals_ok' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms naugraph_locals_ok


end LvccNautyProofs.C.NautyLocals

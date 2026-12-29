/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import TrackerTheorems.NautyCanonIO.Canon
import VerifiedCC.Proof.Progress.Jumps
import VerifiedCC.Proof.Lower.SliceFacts
import VerifiedCC.Proof.Lower.SliceFactsCheck

/-!
# The six units' front-end checks (split from `Top.SimEntry`)

`unitOk_*`: each of nauty's six units is in the first slice, types at
`simFlags` and is scoped, checked by the kernel. Moved verbatim from
`Top/SimEntry.lean` so that these checks depend only on the units and the
frontend, not on `Spec.Link`/`Spec.Mem`: an edit to the Spec no longer
re-runs them.
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C VerifiedCC.Sem LeanCFrontend LeanCFrontend.Ast TrackerTheorems.NautyCanonIO
  VerifiedCC.Proof.Progress

/-- The simulation's flags for nauty's link: floats and volatile lvalues,
no variably modified types. -/
abbrev simFlags : Flags := { fl := true, vo := true }

/-- A unit's check: the first slice, the typing at `simFlags`, the scoping. -/
def unitOkB (P : Ast.Program) : Bool :=
  (Frontend.Slice.check P).isEmpty && Frontend.Typed.checkAt true P false true && Scoped.check P

set_option maxHeartbeats 0 in
theorem unitOk_nauty : unitOkB nauty = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem unitOk_nautil : unitOkB nautil = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem unitOk_naugraph : unitOkB naugraph = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem unitOk_schreier : unitOkB schreier = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem unitOk_rngstub : unitOkB rngstub = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem unitOk_canonio : unitOkB canonio = true := by decide +kernel

theorem units_ok : ∀ P ∈ General.units, unitOkB P = true := by
  unfold General.units
  exact List.forall_mem_cons.2 ⟨unitOk_nauty, List.forall_mem_cons.2 ⟨unitOk_nautil,
    List.forall_mem_cons.2 ⟨unitOk_naugraph, List.forall_mem_cons.2 ⟨unitOk_schreier,
      List.forall_mem_cons.2 ⟨unitOk_rngstub, List.forall_mem_cons.2 ⟨unitOk_canonio,
        fun _ h => by cases h⟩⟩⟩⟩⟩⟩

end LvccNautyProofs.Top

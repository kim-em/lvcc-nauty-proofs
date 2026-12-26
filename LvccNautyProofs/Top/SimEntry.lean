/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Link
import VerifiedCC.Proof.Progress.Jumps
import VerifiedCC.Proof.Lower.SliceFacts
import VerifiedCC.Proof.Lower.SliceFactsCheck

/-!
# The progress invariant at the simulation's entry (WP5)

The simulation's entry relation takes `UnitsAt F L` and `SInvAt F L s`
(VerifiedCC/Proof/Progress/Inv.lean). For nauty's link these hold at
`simFlags = ⟨true, true, false⟩`, the flags of the compiler's intake
(`Main.unitsAt_of_intake`): floats on (nauty uses `double`), volatile
lvalues on (unit 0 does not type at `vol := false`), and variably modified
types off (some body fails `bodyVaOk` or the typing at `vla := true`).

* `unitsAt_nauty`: `UnitsAt simFlags L` for a link whose units are
  `General.units`. Each of the six units is in the first slice
  (`Slice.check` is empty), types at `Typed.checkAt true P false true`
  and is `Scoped`, checked by the kernel per unit (`unitOk_*`). The
  incoming parameter types and the result-in-memory facts follow from the
  slice check (`SliceCheck.incomingOK_of_inSlice`,
  `SliceCheck.memRes_of_check`), as in `Lower.unitsAt_srcAt`.
* `sInv_run`: every state reached from the waiting state `.wait [] m₀` at
  a startup memory up to placement facts (`InitMemUpTo`), the state
  `main` is entered from, satisfies `SInvAt simFlags L`
  (`sInv_init`, `SInvAt.star`). It applies at `densenauty`'s call.
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C VerifiedCC.Sem LeanCFrontend LeanCFrontend.Ast TrackerTheorems.NautyCanonIO
  LvccNautyProofs.Spec VerifiedCC.Proof.Progress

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

/-- **`UnitsAt` for nauty's link**, at `simFlags`. -/
theorem unitsAt_nauty {L : Linked} (S : NautyLink L) (hU : L.units = General.units) : UnitsAt simFlags L := by
  have h : ∀ P ∈ L.units, Frontend.Slice.InSlice P ∧ Frontend.Typed.checkAt true P false true = true ∧
      Scoped P := by
    intro P hP
    rw [hU] at hP
    have := units_ok P hP
    unfold unitOkB at this
    rw [Bool.and_eq_true, Bool.and_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  refine ⟨S.target, fun P hP => ?_, fun P hP => (h P hP).2.2, fun P hP => ?_, fun P hP => ?_, fun P hP => ?_⟩
  · simp only [Bool.not_false, Bool.true_or, Bool.true_and]
    exact (h P hP).2.1
  · intro d hd b hb p hp
    have e := Proof.Lower.SliceCheck.incomingOK_of_inSlice (h P hP).1 d hd b hb p hp
    exact ⟨e.1, fun _ => e.2.1⟩
  · rw [S.target]
    exact Proof.Lower.SliceCheck.memRes_of_check (fl := true) (h P hP).1
  · intro d hd b hb p hp
    exact (Proof.Lower.SliceCheck.incomingOK_of_inSlice (h P hP).1 d hd b hb p hp).2.2

/-- **`SInvAt` along the run from startup**: every state reached from the
waiting state at a startup memory (up to placement facts), from which the
environment enters `main`, satisfies the invariant. -/
theorem sInv_run {L : Linked} (S : NautyLink L) (hU : L.units = General.units) {E : EnvSpec} {m₀ : Mem}
    (hm : InitMemUpTo L m₀) {log : List Event} {tr : List Event} {s : State × List Event}
    (h : Star (openLTS L E) (.wait [] m₀, log) tr s) : SInvAt simFlags L s.1 :=
  SInvAt.star (unitsAt_nauty S hU) h (sInv_init hm)

/-- `sInv_run` at a startup memory itself. -/
theorem sInv_run_init {L : Linked} (S : NautyLink L) (hU : L.units = General.units) {E : EnvSpec} {m₀ : Mem}
    (hm : InitMem L m₀) {log : List Event} {tr : List Event} {s : State × List Event}
    (h : Star (openLTS L E) (.wait [] m₀, log) tr s) : SInvAt simFlags L s.1 :=
  sInv_run S hU (InitMemUpTo.of_initMem hm) h

/-- info: 'LvccNautyProofs.Top.unitsAt_nauty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unitsAt_nauty

/-- info: 'LvccNautyProofs.Top.sInv_run_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sInv_run_init

end LvccNautyProofs.Top

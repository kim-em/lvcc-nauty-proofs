/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import TrackerTheorems.Common

/-!
# The events a call into nauty adds to the trace

A call into nauty writes nothing. It adds two kinds of events: the volatile
reads of `nauty_kill_request` (nauty.c:640, 751), and the `malloc` and `free`
calls together with their responses. `Quiet` is that shape. `scan_quiet` shows
that `Common.written` and `Common.OutFailed` skip such events.
-/

namespace LvccNautyProofs.Spec

open VerifiedCC.C TrackerTheorems.Common

/-- Volatile reads, and answered calls of `malloc` and `free`. -/
inductive Quiet : List Event → Prop
  | nil : Quiet []
  | vol {a v rest} : Quiet rest → Quiet (.vol false a v :: rest)
  | call {f args sp} {steps : List (List EnvOp)} {v ops rest} : (f = "malloc" ∨ f = "free") → Quiet rest →
      Quiet (.extCall f args sp :: steps.map .envStep ++ .extRet v ops :: rest)

theorem Quiet.append {a b : List Event} (ha : Quiet a) (hb : Quiet b) : Quiet (a ++ b) := by
  induction ha with
  | nil => simpa
  | vol _ ih => exact .vol ih
  | call hf _ ih => simpa using Quiet.call hf ih

private theorem isOutName_of_alloc {f : String} (h : f = "malloc" ∨ f = "free") : isOutName f = false := by
  rcases h with rfl | rfl <;> decide

private theorem scan_steps {f : String} {pend : List String} (hf : isOutName f = false)
    (steps : List (List EnvOp)) (tr : List Event) :
    scan (f :: pend) (steps.map .envStep ++ tr) = scan (f :: pend) tr := by
  induction steps with
  | nil => rfl
  | cons s ss ih => simp [scan, hf, ih]

/-- A quiet prefix leaves the scan alone, for any pending calls. -/
theorem scan_quiet {evs : List Event} (h : Quiet evs) (pend : List String) (tr : List Event) :
    scan pend (evs ++ tr) = scan pend tr := by
  induction h generalizing pend with
  | nil => rfl
  | vol _ ih =>
    simp only [List.cons_append]
    cases pend <;> simpa [scan] using ih _
  | @call f args sp steps v ops rest hf _ ih =>
    replace hf := isOutName_of_alloc hf
    simp only [List.cons_append, List.append_assoc]
    rw [scan, scan_steps hf]
    simp [scan, hf, ih]

end LvccNautyProofs.Spec

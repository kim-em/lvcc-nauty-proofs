/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Link

/-!
# The six units' names and linkages, decided by the kernel (WP5)

The two finite checks `LvccNautyProofs.Top.Link` needs (see there):
`unitOK` (distinct names, every used symbol declared) and `extOK` (a name
a unit declares without external linkage is an internal global of it or
no other unit's). Each is `decide +kernel` on the unit's AST term.
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C LeanCFrontend LeanCFrontend.Ast TrackerTheorems.NautyCanonIO LvccNautyProofs.Spec

/-- The names of a unit's globals, functions and string literals. -/
def gNames (p : Ast.Program) : List String := p.globals.toList.map (·.symbol)
def fNames (p : Ast.Program) : List String := p.functions.toList.map (·.symbol)
def sNames (p : Ast.Program) : List String := p.strings.toList.map (·.symbol)
def allNames (p : Ast.Program) : List String := gNames p ++ fNames p ++ sNames p

/-- **The names check** (module documentation). -/
def unitOK (p : Ast.Program) : Bool :=
  (gNames p).Nodup && (fNames p).Nodup && (gNames p).all (fun s => !(fNames p).contains s) &&
    (usedSyms p).all (fun s => (gNames p).contains s || (fNames p).contains s || (sNames p).contains s)

/-- **The linkage check** (module documentation). -/
def extOK (u : Nat) (p : Ast.Program) : Bool :=
  (allNames p).all fun s => declLinkage p s == some .external ||
    p.globals.toList.any (fun g => g.symbol == s && g.linkage == .internal) ||
    (List.range 6).all fun v => v == u || !(allNames ((unitProg v).getD nautil)).contains s

theorem unitOK_nauty : unitOK nauty = true := by decide +kernel
theorem unitOK_nautil : unitOK nautil = true := by decide +kernel
theorem unitOK_naugraph : unitOK naugraph = true := by decide +kernel
theorem unitOK_schreier : unitOK schreier = true := by decide +kernel
theorem unitOK_rngstub : unitOK rngstub = true := by decide +kernel
theorem unitOK_canonio : unitOK canonio = true := by decide +kernel

theorem extOK_nauty : extOK 0 nauty = true := by decide +kernel
theorem extOK_nautil : extOK 1 nautil = true := by decide +kernel
theorem extOK_naugraph : extOK 2 naugraph = true := by decide +kernel
theorem extOK_schreier : extOK 3 schreier = true := by decide +kernel
theorem extOK_rngstub : extOK 4 rngstub = true := by decide +kernel
theorem extOK_canonio : extOK 5 canonio = true := by decide +kernel

end LvccNautyProofs.Top

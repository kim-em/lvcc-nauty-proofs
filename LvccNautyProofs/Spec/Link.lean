/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Mem
import TrackerTheorems.NautyCanonIO.Canon

/-!
# The six-unit link (WP0, frozen)

`TrackerTheorems.NautyCanonIO.General.units` in link order: unit 0 `nauty`,
1 `nautil`, 2 `naugraph`, 3 `schreier`, 4 `rngstub`, 5 `canonio`. A
`NautyLink L` names the block every symbol resolves to (`blk u name`, from
unit `u`), with the function definitions each unit has. WP5 proves
`NautyLink (linkOf General.units os)` for every `os`, and every other
package takes a `NautyLink` as its only assumption about the link.
-/

namespace LvccNautyProofs.Spec

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.NautyCanonIO

/-- Unit indices. -/
def uNauty : Nat := 0
def uNautil : Nat := 1
def uNaugraph : Nat := 2
def uCanonio : Nat := 5

/-- A unit's program. -/
def unitProg : Nat → Option Ast.Program
  | 0 => some nauty | 1 => some nautil | 2 => some naugraph | 3 => some schreier
  | 4 => some rngstub | 5 => some canonio | _ => none

/-- A unit's function declaration by name (`get!`, as the pilot's `nextDecl`). -/
def declIn (p : Ast.Program) (f : String) : FunctionDecl := (p.functions.toList.find? (·.symbol == f)).get!

/-- Its body. -/
def bodyIn (p : Ast.Program) (f : String) : FunctionBody := (declIn p f).body.get!

/-- **What every package assumes of the link.** -/
structure NautyLink (L : Linked) where
  target : L.target = Target.x86_64_linux
  units : ∀ u p, unitProg u = some p → L.units[u]? = some p
  /-- The block of the symbol `name` as unit `u` resolves it. -/
  blk : Nat → String → BlockId
  resolve : ∀ u name b, L.resolve u name = some b → blk u name = b
  /-- Every symbol a unit defines or uses resolves (an unused declaration
  adds no symbol: `unitSyms`, `usedSyms`). -/
  resolves : ∀ u p name, unitProg u = some p →
      (name ∈ usedSyms p ∨ (∃ g ∈ p.globals.toList, g.symbol = name ∧ g.status ≠ .declaration) ∨
        (∃ f ∈ p.functions.toList, f.symbol = name ∧ f.body.isSome)) → L.resolve u name = some (blk u name)
  /-- Each defined function is its unit's. -/
  defn : ∀ u p f, unitProg u = some p → (declIn p f).body.isSome →
    L.funDefIn u f = some (declIn p f, bodyIn p f)
  /-- An external symbol resolves to the same block from every unit (C17 6.2.2p2). -/
  ext : ∀ u₁ u₂ name p₁ p₂, unitProg u₁ = some p₁ → unitProg u₂ = some p₂ →
    L.resolve u₁ name = some (blk u₁ name) → L.resolve u₂ name = some (blk u₂ name) →
    (∀ g ∈ p₁.globals.toList, g.symbol = name → g.linkage ≠ .internal) →
    (∀ g ∈ p₂.globals.toList, g.symbol = name → g.linkage ≠ .internal) → blk u₁ name = blk u₂ name
  /-- v17 item 2: the link has exactly the six units (with `units`, `L.units`
  is `General.units`). Discharged by `decide` on the real link. -/
  nunits : L.units.length = 6
  /-- v17 item 9: no defined function of the six units but `alloc_error` is
  declared `_Noreturn` (`L.NoreturnFn`), so a call to one returns to its
  caller (`reach_vcg_asgCallGStmt`'s `hnr`). `alloc_error` is nautil.c:732's
  `_Noreturn` function, reached only from `DYNALLOC1`'s malloc-failure branch
  as a statement call. Discharged by `decide` on the real link (`Top/Link.lean`). -/
  noreturn : ∀ u p f, unitProg u = some p → (declIn p f).body.isSome → f ≠ "alloc_error" →
    ¬ L.NoreturnFn (declIn p f)

end LvccNautyProofs.Spec

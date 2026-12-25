/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Start
import LvccNautyProofs.Model.Next

/-!
# The statics' startup bytes, unit by unit (WP5, the startup lemma's pure part)

`main`'s precondition at its entry (`GFacts.start`) asks for the statics
`StartStatics`, `CanonOpts` and `AllTables` name, as the startup memory
(`C.InitMem`) has them. `InitMem.blocks` gives each symbol's block by
`InitBlock`: for an object one unit defines, its size is `objSize` of the
definition's type and its contents are `initBytes` of its flattened
initialiser (zeros for a tentative definition).

This file decides, on the six AST terms (`decide +kernel`; `Linked.objDefs`
and `funDecls` read only the link's units, `General.units` for any options),
that each static the precondition names has exactly one definition, of the
expected unit, size and bytes, and names no function (`startObjB`), so its
startup block has that size and those contents (`startObj_block`):
- **the zero statics** (`zeroStatics_ok`): nauty.c's nine `*_sz`, `alloc_m`,
  `tcnode0` and the nine search `int`s (`StartStatics.searchInts`); nautil.c's
  `workperm_sz` and `nauty_kill_request`; naugraph.c's four `*_sz`;
- **the tables** `bit`, `bytecount`, `leftbit` of units 0-2, as bytes
  (`tableStatics_ok`);
- **`dispatch_graph`** (naugraph.c) and **canonio's `options`**, whose
  initialisers hold addresses: their flattened items (`flat_dispatch`,
  `flat_options`).

Reading the cells (`IntAt`, `ULongAt`, `NullAt`, `PtrAt`, `cellValAt`) off
the bytes is the memory half.
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C LeanCFrontend LeanCFrontend.Ast TrackerTheorems.NautyCanonIO

/-- Unit `p`'s global of symbol `x`. -/
def findG (p : Ast.Program) (x : String) : Option GlobalVar := p.globals.toList.find? (·.symbol == x)

/-- **A static's flattened initialiser** is `l`, and its size `n`. -/
def flatIs (p : Ast.Program) (x : String) (n : Nat) (l : List DataItem) : Bool :=
  match findG p x with
  | some g =>
    g.status != .declaration &&
      objSize Target.x86_64_linux p.composites p.enums g.type.ty == some n &&
      (g.init.map (·.flat.toList)) == some l
  | none => false

/-! ## `dispatch_graph` and canonio's options -/

/-- `dispatch_graph`'s initialiser: the nine functions, then `init` and
`cleanup` `NULL`. -/
def dispatchFlat : List DataItem :=
  (["isautom", "testcanlab", "updatecan", "refine", "refine1", "cheapautom", "targetcell", "naugraph_freedyn",
    "naugraph_check"].map fun f => .addr f 0) ++ [.zeros 16]

theorem flat_dispatch : flatIs naugraph "dispatch_graph" 88 dispatchFlat = true := by decide +kernel

/-- canonio's `static DEFAULTOPTIONS_GRAPH(options)` (the block-scope static
`options` of `main`, symbol `options.main.0`): `getcanon` 0 (`main` sets it
to 1 before the call), `defaultptn` 1 at 16, `linelength` 78 at 24,
`tc_level` 100 at 88, `maxinvarlevel` 1 at 96, `dispatch` at 104,
everything else zero. -/
def optionsFlat : List DataItem :=
  [.zeros 16, .int 4 1, .zeros 4, .int 4 78, .zeros 60, .int 4 100, .zeros 4, .int 4 1, .zeros 4,
    .addr "dispatch_graph" 0, .zeros 16]

theorem flat_options : flatIs canonio "options.main.0" 128 optionsFlat = true := by decide +kernel

/-! ## The tables, as bytes

The tables' initialisers have no addresses, so their bytes are fixed by
the unit alone (`plainInit`, as `initItemBytes` makes them; `initBytes_plain`). -/

/-- An address-free item's bytes, as `initItemBytes` makes them. -/
def plainBytes : DataItem → Option (List AByte)
  | .zeros k => some (List.replicate k (.int 0))
  | .int w v => some ((bytesOfInt w v).map .int)
  | _ => none

def plainInit (l : List DataItem) : Option (List AByte) := (l.mapM plainBytes).map List.flatten

theorem plainBytes_init (L : Linked) (u : Nat) {d : DataItem} {bs : List AByte} (h : plainBytes d = some bs) :
    initItemBytes L u d = some bs := by
  cases d <;> simp_all [plainBytes, initItemBytes]

theorem mapM_plain (L : Linked) (u : Nat) :
    ∀ (l : List DataItem) (r : List (List AByte)), l.mapM plainBytes = some r → l.mapM (initItemBytes L u) = some r
  | [], r, h => by simpa using h
  | d :: l, r, h => by
    cases hd : plainBytes d with
    | none => simp [List.mapM_cons, hd] at h
    | some x =>
      cases hl : l.mapM plainBytes with
      | none => simp [List.mapM_cons, hd, hl] at h
      | some rs =>
        simp [List.mapM_cons, hd, hl] at h
        subst h
        simp [List.mapM_cons, plainBytes_init L u hd, mapM_plain L u l rs hl]

/-- A table of `len` entries of `w` bytes, entry `j` being `f j`. -/
def intTab (w : Nat) (f : Nat → Nat) (len : Nat) : List AByte :=
  (List.range len).flatMap fun j => (bytesOfInt w (f j)).map .int

/-- `bit[]`: `2^(63-j)`, 8 bytes. -/
def bitBytes : List AByte := intTab 8 (fun j => 2 ^ (63 - j)) 64
/-- `bytecount[]`: the population count, 4 bytes (`int`). -/
def countBytes : List AByte := intTab 4 Spec.popc8 256
/-- `leftbit[]`: the top bit's position from the left, 4 bytes (`int`). -/
def leftBytes : List AByte := intTab 4 lbN 256

/-! ## The startup blocks, decided on the link's units

`Linked.objDefs` and `Linked.funDecls` read only the link's units, which
for `linkOf General.units os` are `General.units` whatever the options
(`Top.linkOf_units`): so the check is the kernel's on the six AST terms. -/

def unitsOfU (us : List Ast.Program) (s : Sym) : List (Nat × Ast.Program) :=
  match s.unit with
  | some u => match us[u]? with
    | some P => [(u, P)]
    | none => []
  | none => us.zipIdx.map fun (P, u) => (u, P)

def objDefsU (us : List Ast.Program) (s : Sym) : List (Nat × GlobalVar) :=
  keepFirstCommon ((((unitsOfU us s).flatMap fun (u, P) =>
    (P.globals.toList.filter fun g => decide (symOf u g.symbol g.linkage = s)).map (u, ·))).filter
      fun (_, g) => g.status != .declaration)

def funDeclsU (us : List Ast.Program) (s : Sym) : List (Nat × FunctionDecl) :=
  (unitsOfU us s).flatMap fun (u, P) =>
    (P.functions.toList.filter fun f => decide (symOf u f.symbol f.linkage = s)).map (u, ·)

theorem objDefs_eq (L : Linked) (s : Sym) : L.objDefs s = objDefsU L.units s := rfl
theorem funDecls_eq (L : Linked) (s : Sym) : L.funDecls s = funDeclsU L.units s := rfl

/-- The bytes `initBytes` makes of an address-free definition of `n` bytes. -/
def plainOf (g : GlobalVar) (n : Nat) : Option (List AByte) :=
  match g.init with
  | some i => plainInit i.flat.toList
  | none => some (List.replicate n (.int 0))

/-- **The startup block of `s`** is unit `u`'s object of `n` bytes holding
`bs`: `s` names no function, its one definition is unit `u`'s, of size `n`,
with an address-free initialiser of bytes `bs` (or none, and `bs` zeros). -/
def startObjB (us : List Ast.Program) (u : Nat) (s : Sym) (n : Nat) (bs : List AByte) : Bool :=
  (funDeclsU us s).isEmpty &&
    match objDefsU us s, us[u]? with
    | [(u', g)], some p =>
      u' == u && objSize Target.x86_64_linux p.composites p.enums g.type.ty == some n && plainOf g n == some bs
    | _, _ => false

theorem plainOf_initBytes (L : Linked) (u : Nat) {g : GlobalVar} {n : Nat} {bs : List AByte}
    (h : plainOf g n = some bs) : initBytes L u g n = some bs := by
  unfold plainOf at h
  unfold initBytes
  cases e : g.init with
  | none => rw [e] at h; exact h
  | some i =>
    rw [e] at h
    change Option.map List.flatten (List.mapM plainBytes i.flat.toList) = some bs at h
    change Option.map List.flatten (List.mapM (initItemBytes L u) i.flat.toList) = some bs
    cases hm : i.flat.toList.mapM plainBytes with
    | none => rw [hm] at h; cases h
    | some r =>
      rw [hm] at h
      rw [mapM_plain L u _ r hm]
      exact h

/-- **The check gives the block**: a startup block of a symbol `startObjB`
accepts has size `n` and holds `bs` (and the undefined byte past it). -/
theorem startObj_block {L : Linked} {u : Nat} {s : Sym} {n : Nat} {bs : List AByte}
    (ht : L.target = Target.x86_64_linux) (h : startObjB L.units u s n bs = true) {blk : Block}
    (hb : InitBlock L s blk) : blk.size = n ∧ (∀ i, blk.contents i = bs.getD i .undef) ∧
      ∃ g, objDefsU L.units s = [(u, g)] ∧ blk.align = g.align ∧ blk.kind = .object true ∧
        blk.ty = L.declTy u g.type := by
  unfold startObjB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hf, h⟩ := h
  have hf' : L.funDecls s = [] := by rw [funDecls_eq]; exact List.isEmpty_iff.1 hf
  cases hb with
  | fnUnit hd => rw [Linked.funDefs, hf'] at hd; cases hd
  | fnEnv hd => exact absurd hf' hd
  | objEnv _ hd => rw [objDefs_eq] at hd; rw [hd] at h; cases h
  | @objUnit u₀ g n₀ bs₀ _ hd hsz hib hsize halign hkind _ hc hty =>
    rw [objDefs_eq] at hd
    rw [hd] at h
    cases hu : L.units[u]? with
    | none => rw [hu] at h; cases h
    | some p =>
      rw [hu] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hn⟩, hp⟩ := h
      have hn₀ : n₀ = n := by
        rw [ht, Linked.comps, Linked.enums, hu] at hsz
        exact Option.some.inj (hsz.symm.trans hn)
      subst hn₀
      rw [plainOf_initBytes L u₀ hp] at hib
      cases hib
      exact ⟨hsize, hc, g, hd, halign, hkind, hty⟩

/-- nauty.c's internal symbol `x`. -/
abbrev sNauty (x : String) : Sym := ⟨some 0, x⟩

/-- **The zero statics** (as `StartStatics` names them), each with its
size: unit, symbol, bytes. -/
def zeroStatics : List (Nat × Sym × Nat) :=
  ((Spec.nautyDyns.map (· ++ "_sz")).map fun x => (0, ⟨some 0, x⟩, 8)) ++
    [(0, ⟨some 0, "alloc_m"⟩, 4), (0, ⟨some 0, "tcnode0"⟩, 16)] ++
    (["samerows", "comp_canon", "eqlev_first", "gca_first", "gca_canon", "canonlevel", "allsamelevel",
      "cosetindex", "stabvertex"].map fun x => (0, ⟨some 0, x⟩, 4)) ++
    [(1, ⟨some 1, "workperm_sz"⟩, 8), (1, ⟨none, "nauty_kill_request"⟩, 4)] ++
    (["workperm_sz", "workset_sz", "bucket_sz", "dnwork_sz"].map fun x => (2, ⟨some 2, x⟩, 8))

theorem zeroStatics_ok :
    zeroStatics.all (fun e => startObjB General.units e.1 e.2.1 e.2.2 (List.replicate e.2.2 (.int 0))) = true := by
  decide +kernel

/-- **The tables** of units 0-2 (each unit's own `static const` copy). -/
def tableStatics : List (Nat × Sym × Nat × List AByte) :=
  (List.range 3).flatMap fun u =>
    [(u, ⟨some u, "bit"⟩, 512, bitBytes), (u, ⟨some u, "bytecount"⟩, 1024, countBytes),
      (u, ⟨some u, "leftbit"⟩, 1024, leftBytes)]

theorem tableStatics_ok : tableStatics.all (fun e => startObjB General.units e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide +kernel

end LvccNautyProofs.Top

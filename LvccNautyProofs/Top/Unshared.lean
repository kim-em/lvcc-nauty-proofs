/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Top.StaticApart

/-!
# No static is shared at startup (WP0 v10, `NautyState.unshared`)

At startup a block is shared exactly when the environment reaches it
(`InitMem.sharedIff`, `ExportReach`). No static of nauty.c, nautil.c or
naugraph.c is reached, for any link meeting `NautyLink` whose units are
`General.units`:
* not as a symbol: each static's symbol is internal (`⟨some u, x⟩`);
* not as the environment's storage: each is defined by its unit, so its
  block is the unit's (`InitBlock.objUnit`);
* not through a pointer stored whole in a startup block: a function's
  block is one byte; a string literal's holds integers; the environment's
  objects hold pointers only to external symbols and its own blocks
  (`EnvBytes`); and a unit's object holds pointers only to the symbols its
  initialiser names, none of which is a static (`addrOkB`, the kernel's
  check over every initialiser of the six units: the only address
  constants are naugraph's `dispatch_graph` and canonio's `options`).

The argument is stated for any list of names whose symbols the two kernel
checks accept (`unshared_pairs`), and applied to the statics
(`unshared_start`) and to canonio's block-scope static `options`, which
holds `&dispatch_graph` (`options_unshared_start`). `dispatch_graph` itself
is external, so shared from the start; it is no static.
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem LeanCFrontend LeanCFrontend.Ast TrackerTheorems.NautyCanonIO
  LvccNautyProofs.Spec

/-- **The kernel's check of the pairs' symbols**: each resolves to an
internal symbol, which names no function and has a definition in the units. -/
def unitDefB (ps : List (Nat × String)) : Bool :=
  ps.all fun q => match symOfB q.1 q.2 with
    | some s => s.unit.isSome && (funDeclsU General.units s).isEmpty && !(objDefsU General.units s).isEmpty
    | none => false

/-- An initialiser item of unit `u` (program `P`) that is an address names
a symbol of known linkage that is none of the pairs'. -/
def addrItemOk (ps : List (Nat × String)) (u : Nat) (P : Ast.Program) : DataItem → Bool
  | .addr sym _ => match declLinkage P sym with
    | some l => !((ps.map fun q => symOfB q.1 q.2).contains (some (symOf u sym l)))
    | none => false
  | _ => true

/-- **The kernel's check of the initialisers**: no address constant of any
unit's object names one of the pairs' symbols. -/
def addrOkB (ps : List (Nat × String)) : Bool :=
  (List.range General.units.length).all fun u => match General.units[u]? with
    | some P => P.globals.toList.all fun g => match g.init with
      | some i => i.flat.toList.all (addrItemOk ps u P)
      | none => true
    | none => true

/-- canonio's block-scope static `options` (of `main`), which holds
`&dispatch_graph`. -/
def optionsPairs : List (Nat × String) := [(5, "options.main.0")]

theorem staticDef_ok : unitDefB staticPairs = true := by decide +kernel
theorem addrOk_ok : addrOkB staticPairs = true := by decide +kernel
theorem optionsDef_ok : unitDefB optionsPairs = true := by decide +kernel
theorem optionsAddr_ok : addrOkB optionsPairs = true := by decide +kernel

/-- The blocks of the pairs' names, as their units resolve them. -/
def pairBlocks {L : Linked} (S : NautyLink L) (ps : List (Nat × String)) : List BlockId :=
  ps.map fun q => S.blk q.1 q.2

theorem mem_flatten_mapM {α β : Type} {f : α → Option (List β)} :
    ∀ {l : List α} {r : List (List β)} {x : β}, l.mapM f = some r → x ∈ r.flatten →
      ∃ d ∈ l, ∃ bs, f d = some bs ∧ x ∈ bs
  | [], r, x, h, hx => by simp at h; subst h; simp at hx
  | d :: ds, r, x, h, hx => by
    cases hb : f d with
    | none => simp [hb] at h
    | some bs =>
    cases hrs : ds.mapM f with
    | none => simp [hb, hrs] at h
    | some rs =>
    have h : bs :: rs = r := by simpa [List.mapM_cons, hb, hrs] using h
    subst h
    rcases List.mem_append.1 (List.flatten_cons ▸ hx) with hx | hx
    · exact ⟨d, List.mem_cons_self, bs, hb, hx⟩
    · obtain ⟨d', hd', bs', hb', hx'⟩ := mem_flatten_mapM hrs hx
      exact ⟨d', List.mem_cons_of_mem _ hd', bs', hb', hx'⟩

variable {L : Linked} (S : NautyLink L) (hU : L.units = General.units) {m : Mem} (hm : InitMem L m)
  {ps : List (Nat × String)} (hpd : unitDefB ps = true) (hpa : addrOkB ps = true)

include hpd in
/-- A pair's block is its symbol's, an internal symbol of the units,
defined by them and no function. -/
theorem pair_sym {b : BlockId} (hb : b ∈ pairBlocks S ps) :
    ∃ s, L.syms[b]? = some s ∧ s.unit.isSome = true ∧ funDeclsU General.units s = [] ∧
      objDefsU General.units s ≠ [] := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
  have hd := hpd
  simp only [unitDefB, List.all_eq_true] at hd
  have hd := hd q hq
  cases e : symOfB q.1 q.2 with
  | none => rw [e] at hd; cases hd
  | some s =>
    have hs := syms_blk S (u := q.1) (x := q.2) (by rw [e]; rfl)
    rw [e] at hd hs
    simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hd
    exact ⟨s, hs, hd.1.1, hd.1.2, hd.2⟩

include hU hm hpd in
/-- **A pair's startup block is its unit's.** -/
theorem pair_owner {b : BlockId} (hb : b ∈ pairBlocks S ps) {blk : Block} (hg : m.blocks b = some blk) :
    blk.owner = .unit := by
  obtain ⟨s, hs, -, hf, ho⟩ := pair_sym S hpd hb
  obtain ⟨blk', hg', hib, -⟩ := hm.blocks b s hs
  rw [hg] at hg'; cases hg'
  rw [← hU, ← funDecls_eq] at hf
  rw [← hU, ← objDefs_eq] at ho
  cases hib with
  | fnUnit hd => rw [Linked.funDefs, hf] at hd; cases hd
  | fnEnv hd => exact absurd hf hd
  | objEnv _ hd => exact absurd hd ho
  | objUnit _ _ _ _ _ _ hown => exact hown

include hpd in
/-- A block whose symbol none of the pairs' is, is no pair's. -/
theorem not_pair_of_sym {b : BlockId} {s : Sym} (hs : L.syms[b]? = some s)
    (hn : (ps.map fun q => symOfB q.1 q.2).contains (some s) = false) : b ∉ pairBlocks S ps := by
  intro hb
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
  have hd := hpd
  simp only [unitDefB, List.all_eq_true] at hd
  have hd := hd q hq
  have h := syms_blk S (u := q.1) (x := q.2) (by revert hd; cases symOfB q.1 q.2 <;> simp)
  rw [hs] at h
  have : (ps.map fun q => symOfB q.1 q.2).contains (some s) = true :=
    List.contains_iff_mem.2 (List.mem_map.2 ⟨q, hq, h.symm⟩)
  rw [hn] at this; cases this

theorem mem_of_getD {l : List AByte} {i : Nat} {x : AByte} (h : l.getD i .undef = x) (hx : x ≠ .undef) :
    x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; cases h; exact List.mem_of_getElem? e

include hU hpd hpa in
/-- **A unit's object points to no pair**: every fragment in the bytes of
an object unit `u` defines is of a whole pointer to a block that is no
pair's. -/
theorem unit_frag {s : Sym} {u : Nat} {g : GlobalVar} {n : Nat} {bs : List AByte}
    (hd : L.objDefs s = [(u, g)]) (hib : initBytes L u g n = some bs) {p : Ptr} {k : Nat}
    (hx : AByte.frag p k ∈ bs) : ∃ b o, p = .blk b o .whole ∧ b ∉ pairBlocks S ps := by
  rw [objDefs_eq, hU] at hd
  obtain ⟨P, hP, hg⟩ := mem_objDefsU (hd ▸ List.mem_singleton_self _)
  have hc := hpa
  simp only [addrOkB, List.all_eq_true, List.mem_range] at hc
  have hu : u < General.units.length := (List.getElem?_eq_some_iff.1 hP).1
  have hc := hc u hu
  simp only [hP, List.all_eq_true] at hc
  have hc := hc g hg
  unfold initBytes at hib
  cases hi : g.init with
  | none =>
    simp only [hi, Option.some.injEq] at hib; subst hib
    simp at hx
  | some i =>
    rw [hi] at hib hc
    simp only [List.all_eq_true] at hc
    change Option.map List.flatten (List.mapM (initItemBytes L u) i.flat.toList) = some bs at hib
    cases hr : i.flat.toList.mapM (initItemBytes L u) with
    | none => rw [hr] at hib; cases hib
    | some r =>
      rw [hr] at hib; cases hib
      obtain ⟨d, hd, bs', hb', hx'⟩ := mem_flatten_mapM hr hx
      have hok := hc d hd
      cases d with
      | zeros => simp [initItemBytes] at hb'; subst hb'; simp at hx'
      | int w v => simp [initItemBytes] at hb'; subst hb'; simp at hx'
      | float32 _ => simp [initItemBytes] at hb'; subst hb'; simp at hx'
      | float64 _ => simp [initItemBytes] at hb'; subst hb'; simp at hx'
      | float80 _ => simp [initItemBytes] at hb'
      | float128 _ => simp [initItemBytes] at hb'
      | labelAddr => simp [initItemBytes] at hb'
      | addr sym off =>
        simp only [addrItemOk] at hok
        cases hl : declLinkage P sym with
        | none => rw [hl] at hok; cases hok
        | some l =>
          rw [hl, Bool.not_eq_true'] at hok
          simp only [initItemBytes] at hb'
          cases hres : L.resolve u sym with
          | none => rw [hres] at hb'; cases hb'
          | some b =>
            rw [hres] at hb'; cases hb'
            obtain ⟨j, -, hj⟩ := List.mem_map.1 hx'
            cases hj
            exact ⟨b, off.toNat, rfl, not_pair_of_sym S hpd (syms_of_resolve (hU ▸ hP) hl hres) hok⟩

omit hU in
/-- A fragment in an object of the environment is of a whole pointer to an
external symbol or a block of the environment. -/
theorem env_frag {blk : Block} (he : EnvBytes L m blk) {i : Nat} (hi : i < blk.size) {p : Ptr} {k : Nat}
    (hx : blk.contents i = .frag p k) : ∃ b o tb, p = .blk b o .whole ∧ m.blocks b = some tb ∧
      ((∃ s, L.syms[b]? = some s ∧ s.unit = none) ∨ tb.owner = .env) := by
  rcases he i hi with ⟨v, hv⟩ | ⟨j, b, off, tb, hj, hij, -, hg, htb, ho, -⟩
  · rw [hx] at hv; cases hv
  · have h := congrArg (·[i - j]?) hg
    simp only [getBytes, List.getElem?_map, List.getElem?_range (by omega : i - j < 8), Option.map_some,
      Nat.add_sub_cancel' hj, hx, Option.some.injEq, AByte.frag.injEq] at h
    exact ⟨b, off, tb, h.1, htb, ho⟩

include hU hm hpd hpa in
/-- **No startup word points to a pair**: a pointer stored whole in any
startup block designates no pair's block. -/
theorem no_pair_word {b' : BlockId} {blk' : Block} (hg : m.blocks b' = some blk') {i : Nat}
    (hi : i + 8 ≤ blk'.size) {b : BlockId} (hw : Mem.WordReach m (Mem.getBytes blk' i 8) b) :
    b ∉ pairBlocks S ps := by
  obtain ⟨p, hp, hpb⟩ := hw
  have hx : blk'.contents i = .frag p 0 := by
    unfold wholePtr at hp
    split at hp
    · rename_i p' _ heq
      simp only [getBytes, List.range_succ_eq_map, List.map_cons, List.cons.injEq] at heq
      split at hp
      · cases hp; simpa using heq.1
      · cases hp
    · cases hp
  -- The pointer's block.
  suffices h : ∃ b₀ o, p = .blk b₀ o .whole ∧ b₀ ∉ pairBlocks S ps by
    obtain ⟨b₀, o, rfl, hb₀⟩ := h
    rcases hpb with ⟨o', s', he⟩ | ⟨_, _, _, _, he, -⟩
    · simp only [Mem.norm, Ptr.blk.injEq] at he; rw [← he.1]; exact hb₀
    · simp [Mem.norm] at he
  have henv : ∀ (he : EnvBytes L m blk'), ∃ b₀ o, p = .blk b₀ o .whole ∧ b₀ ∉ pairBlocks S ps := by
    intro he
    obtain ⟨b₀, o, tb, rfl, htb, ho⟩ := env_frag he (by omega) hx
    refine ⟨b₀, o, rfl, fun hb₀ => ?_⟩
    rcases ho with ⟨s, hs, hu⟩ | ho
    · obtain ⟨s', hs', hu', -⟩ := pair_sym S hpd hb₀
      rw [hs] at hs'; cases hs'; rw [hu] at hu'; cases hu'
    · rw [pair_owner S hU hm hpd hb₀ htb] at ho; cases ho
  by_cases h1 : b' < L.syms.length
  · obtain ⟨blk, hgb, hib, -⟩ := hm.blocks b' _ (List.getElem?_eq_getElem h1)
    rw [hg] at hgb; cases hgb
    cases hib with
    | fnUnit _ _ _ hs => omega
    | fnEnv _ _ _ _ hs => omega
    | objEnv _ _ _ _ _ hk ho =>
      exact henv (hm.envBytes b' _ hg ho (by simp [Block.isObject, hk]))
    | @objUnit _ _ _ bs₀ _ hd _ hib _ _ _ _ hc =>
      rw [hc] at hx
      exact unit_frag S hU hpd hpa hd hib (mem_of_getD hx (by simp))
  · have h1 := Nat.le_of_not_lt h1
    by_cases h2 : b' < L.syms.length + L.strs.length
    · have hlt : b' - L.syms.length < L.strs.length := Nat.sub_lt_left_of_lt_add h1 h2
      obtain ⟨x, hxs⟩ : ∃ x, L.strs[b' - L.syms.length]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨blk, hgb, hsb, -⟩ := hm.strs _ x hxs
      rw [Nat.add_sub_cancel' (by omega), hg] at hgb; cases hgb
      rw [hsb.contents] at hx
      have hm' := mem_of_getD hx (by simp)
      simp [unitBytes] at hm'
    · have h2 := Nat.le_of_not_lt h2
      by_cases h3 : b' < m.next
      · obtain ⟨blk, hgb, hes⟩ := hm.envStatic b' (by omega) h3
        rw [hg] at hgb; cases hgb
        exact henv (hm.envBytes b' _ hg hes.2.1 hes.1)
      · rw [hm.noOther b' (Nat.le_of_not_lt h3)] at hg; cases hg

include hU hm hpd hpa in
/-- **No pair's block is shared at startup.** -/
theorem unshared_pairs : ∀ b ∈ pairBlocks S ps, ∀ blk, m.blocks b = some blk → blk.shared = false := by
  intro b hb blk hg
  cases hs : blk.shared with
  | false => rfl
  | true =>
    exfalso
    cases (hm.sharedIff b blk hg).1 hs with
    | sym hsy hu _ =>
      obtain ⟨s', hs', hu', -⟩ := pair_sym S hpd hb
      rw [hsy] at hs'; cases hs'; rw [hu] at hu'; cases hu'
    | env hgb ho =>
      rw [hg] at hgb; cases hgb
      rw [pair_owner S hU hm hpd hb hg] at ho; cases ho
    | word _ hgb hi hw => exact no_pair_word S hU hm hpd hpa hgb hi hw hb

include hU hm in
/-- **No static is shared at startup** (WP0 v10, `NautyState.unshared` at
the run's start). -/
theorem unshared_start : ∀ b ∈ staticBlocks S, ∀ blk, m.blocks b = some blk → blk.shared = false := by
  rw [staticBlocks_eq]
  exact unshared_pairs S hU hm staticDef_ok addrOk_ok

include hU hm in
/-- **canonio's `options` is not shared at startup**: the block-scope static
of `main` (internal, of static storage, holding `&dispatch_graph`), which no
address constant names. -/
theorem options_unshared_start {blk : Block} (hg : m.blocks (S.blk 5 "options.main.0") = some blk) :
    blk.shared = false :=
  unshared_pairs S hU hm optionsDef_ok optionsAddr_ok _ (List.mem_singleton_self _) blk hg

/-! ### v15: the statics are writable -/

omit hU hm hpd hpa in
/-- **The kernel's check of the pairs' definitions**: each definition of a
pair's symbol has a type with no `const` and no `volatile` part in its unit. -/
def writableB (ps : List (Nat × String)) : Bool :=
  ps.all fun q => match symOfB q.1 q.2 with
    | some s => (objDefsU General.units s).all fun d => match General.units[d.1]? with
      | some p => VerifiedCC.Logic.constFreeIn p.composites d.2.type && VerifiedCC.Logic.volFreeIn p.composites d.2.type
      | none => false
    | none => false

theorem writable_ok : writableB staticPairs = true := by decide +kernel

include hU hm hpd in
/-- **A pair's startup block is writable storage** with no `const` or
`volatile` part: a unit's object (`InitBlock.objUnit`: `.object true`) of a
type `writableB` checks. -/
theorem writable_pairs (hpw : writableB ps = true) : ∀ b ∈ pairBlocks S ps, WritableAt m b := by
  intro b hb blk hg
  obtain ⟨s, hs, -, hf, ho⟩ := pair_sym S hpd hb
  obtain ⟨blk', hg', hib, -⟩ := hm.blocks b s hs
  rw [hg] at hg'; cases hg'
  rw [← hU, ← funDecls_eq] at hf
  rw [← hU, ← objDefs_eq] at ho
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
  have hw := List.all_eq_true.1 hpw q hq
  have hsq : symOfB q.1 q.2 = some s := by
    have hd := List.all_eq_true.1 hpd q hq
    cases e : symOfB q.1 q.2 with
    | none => rw [e] at hd; cases hd
    | some s' =>
      have := syms_blk S (u := q.1) (x := q.2) (by rw [e]; rfl)
      rw [e, hs] at this
      exact this.symm
  rw [hsq] at hw
  dsimp only at hw
  cases hib with
  | fnUnit hd => rw [Linked.funDefs, hf] at hd; cases hd
  | fnEnv hd => exact absurd hf hd
  | objEnv _ hd => exact absurd hd ho
  | @objUnit u g _ _ _ hd _ _ _ _ hkind _ _ hty =>
    rw [objDefs_eq, hU] at hd
    rw [hd] at hw
    simp only [List.all_cons, List.all_nil, Bool.and_true] at hw
    cases hp : General.units[u]? with
    | none => rw [hp] at hw; cases hw
    | some P =>
      rw [hp, Bool.and_eq_true] at hw
      have hc : L.comps u = P.composites := by rw [Linked.comps, hU, hp]
      refine ⟨hkind, ?_, ?_⟩
      · rw [VerifiedCC.Logic.blockConstFree, hty, Linked.declTy, hc]; exact VerifiedCC.Logic.tyConstFree_of_constFreeIn hw.1
      · rw [VerifiedCC.Logic.blockVolFree, hty, Linked.declTy, hc]; exact VerifiedCC.Logic.tyVolFree_of_volFreeIn hw.2

include hU hm in
/-- **Every static is writable storage at startup** (v15's `writable`). -/
theorem writable_start : ∀ b ∈ staticBlocks S, WritableAt m b := by
  rw [staticBlocks_eq]
  exact writable_pairs S hU hm staticDef_ok writable_ok

omit hU hm in
theorem killSym_ok : symOfB 0 "nauty_kill_request" = some ⟨none, "nauty_kill_request"⟩ := by decide +kernel

include hm in
/-- **The kill request's address is known at startup** (v15's `killAddr`):
`nauty_kill_request` is an external symbol of nautil.c, so with no loader
data object listed (`linkOf`'s link lists none) the environment reaches it
(`ExportReach.sym`), so its block is shared (`InitMem.sharedIff`) and its
address revealed (`InitMem.revealed`). -/
theorem killAddr_start (hL : L.loaderObjs = []) :
    ∀ blk, m.blocks (S.blk uNauty "nauty_kill_request") = some blk → ∃ ad, blk.addr = some ad := by
  intro blk hg
  have hs : L.syms[S.blk uNauty "nauty_kill_request"]? = some ⟨none, "nauty_kill_request"⟩ := by
    have := syms_blk S (u := 0) (x := "nauty_kill_request") (by rw [killSym_ok]; rfl)
    rw [killSym_ok] at this
    exact this
  have hsh : blk.shared = true :=
    (hm.sharedIff _ blk hg).2 (.sym hs rfl (Linked.loaderDataOf_nil hL _))
  have hr := hm.revealed _ blk hg
  rw [hsh] at hr
  exact Option.isSome_iff_exists.1 hr

include hU hm in
/-- **`StartStatics` from the startup memory** (v15), for a link listing no
loader data object (`linkOf`'s). -/
theorem startStatics_start (hL : L.loaderObjs = []) (n : Nat) : StartStatics S m n :=
  startStatics S hU hm n (unshared_start S hU hm) (dynBlocks_none_nodup S n) (writable_start S hU hm)
    (killAddr_start S hm hL)

end LvccNautyProofs.Top

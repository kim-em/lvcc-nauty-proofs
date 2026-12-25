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
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem LeanCFrontend LeanCFrontend.Ast TrackerTheorems.NautyCanonIO
  LvccNautyProofs.Spec

/-- **The kernel's check of the statics' symbols**: each is internal, names
no function, and has a definition in the units. -/
def staticDefB : Bool :=
  staticPairs.all fun q => match symOfB q.1 q.2 with
    | some s => s.unit.isSome && (funDeclsU General.units s).isEmpty && !(objDefsU General.units s).isEmpty
    | none => false

theorem staticDef_ok : staticDefB = true := by decide +kernel

/-- An initialiser item of unit `u` (program `P`) that is an address names
a symbol of known linkage that is no static. -/
def addrItemOk (u : Nat) (P : Ast.Program) : DataItem → Bool
  | .addr sym _ => match declLinkage P sym with
    | some l => !((staticPairs.map fun q => symOfB q.1 q.2).contains (some (symOf u sym l)))
    | none => false
  | _ => true

/-- **The kernel's check of the initialisers**: no address constant of any
unit's object names a static. -/
def addrOkB : Bool :=
  (List.range General.units.length).all fun u => match General.units[u]? with
    | some P => P.globals.toList.all fun g => match g.init with
      | some i => i.flat.toList.all (addrItemOk u P)
      | none => true
    | none => true

theorem addrOk_ok : addrOkB = true := by decide +kernel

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

omit hU in
/-- A static's block is its symbol's, an internal symbol of the units,
defined by them and no function. -/
theorem static_sym {b : BlockId} (hb : b ∈ staticBlocks S) :
    ∃ s, L.syms[b]? = some s ∧ s.unit.isSome = true ∧ funDeclsU General.units s = [] ∧
      objDefsU General.units s ≠ [] := by
  rw [staticBlocks_eq] at hb
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
  have hc := staticSyms_ok
  simp only [staticSymsB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  have hs := syms_blk S (hc.1.1 q (List.mem_append_left _ hq))
  have hd := staticDef_ok
  simp only [staticDefB, List.all_eq_true] at hd
  have hd := hd q hq
  cases e : symOfB q.1 q.2 with
  | none => rw [e] at hd; cases hd
  | some s =>
    rw [e] at hd hs
    simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hd
    exact ⟨s, hs, hd.1.1, hd.1.2, hd.2⟩

include hU hm in
/-- **A static's startup block is its unit's.** -/
theorem static_owner {b : BlockId} (hb : b ∈ staticBlocks S) {blk : Block} (hg : m.blocks b = some blk) :
    blk.owner = .unit := by
  obtain ⟨s, hs, -, hf, ho⟩ := static_sym S hb
  obtain ⟨blk', hg', hib, -⟩ := hm.blocks b s hs
  rw [hg] at hg'; cases hg'
  rw [← hU, ← funDecls_eq] at hf
  rw [← hU, ← objDefs_eq] at ho
  cases hib with
  | fnUnit hd => rw [Linked.funDefs, hf] at hd; cases hd
  | fnEnv hd => exact absurd hf hd
  | objEnv _ hd => exact absurd hd ho
  | objUnit _ _ _ _ _ _ hown => exact hown

omit hU in
/-- A block whose symbol no static's is, is no static's. -/
theorem not_static_of_sym {b : BlockId} {s : Sym} (hs : L.syms[b]? = some s)
    (hn : (staticPairs.map fun q => symOfB q.1 q.2).contains (some s) = false) : b ∉ staticBlocks S := by
  intro hb
  rw [staticBlocks_eq] at hb
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
  have hc := staticSyms_ok
  simp only [staticSymsB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  have h := syms_blk S (hc.1.1 q (List.mem_append_left _ hq))
  rw [hs] at h
  have : (staticPairs.map fun q => symOfB q.1 q.2).contains (some s) = true :=
    List.contains_iff_mem.2 (List.mem_map.2 ⟨q, hq, h.symm⟩)
  rw [hn] at this; cases this

theorem mem_of_getD {l : List AByte} {i : Nat} {x : AByte} (h : l.getD i .undef = x) (hx : x ≠ .undef) :
    x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; cases h; exact List.mem_of_getElem? e

include hU in
/-- **A unit's object points to no static**: every fragment in the bytes of
an object unit `u` defines is of a whole pointer to a block that is no
static's. -/
theorem unit_frag {s : Sym} {u : Nat} {g : GlobalVar} {n : Nat} {bs : List AByte}
    (hd : L.objDefs s = [(u, g)]) (hib : initBytes L u g n = some bs) {p : Ptr} {k : Nat}
    (hx : AByte.frag p k ∈ bs) : ∃ b o, p = .blk b o .whole ∧ b ∉ staticBlocks S := by
  rw [objDefs_eq, hU] at hd
  obtain ⟨P, hP, hg⟩ := mem_objDefsU (hd ▸ List.mem_singleton_self _)
  have hc := addrOk_ok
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
            exact ⟨b, off.toNat, rfl, not_static_of_sym S (syms_of_resolve (hU ▸ hP) hl hres) hok⟩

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

include hU hm in
/-- **No startup word points to a static**: a pointer stored whole in any
startup block designates no static's block. -/
theorem no_static_word {b' : BlockId} {blk' : Block} (hg : m.blocks b' = some blk') {i : Nat}
    (hi : i + 8 ≤ blk'.size) {b : BlockId} (hw : Mem.WordReach m (Mem.getBytes blk' i 8) b) :
    b ∉ staticBlocks S := by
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
  suffices h : ∃ b₀ o, p = .blk b₀ o .whole ∧ b₀ ∉ staticBlocks S by
    obtain ⟨b₀, o, rfl, hb₀⟩ := h
    rcases hpb with ⟨o', s', he⟩ | ⟨_, _, _, _, he, -⟩
    · simp only [Mem.norm, Ptr.blk.injEq] at he; rw [← he.1]; exact hb₀
    · simp [Mem.norm] at he
  have henv : ∀ (he : EnvBytes L m blk'), ∃ b₀ o, p = .blk b₀ o .whole ∧ b₀ ∉ staticBlocks S := by
    intro he
    obtain ⟨b₀, o, tb, rfl, htb, ho⟩ := env_frag he (by omega) hx
    refine ⟨b₀, o, rfl, fun hb₀ => ?_⟩
    rcases ho with ⟨s, hs, hu⟩ | ho
    · obtain ⟨s', hs', hu', -⟩ := static_sym S hb₀
      rw [hs] at hs'; cases hs'; rw [hu] at hu'; cases hu'
    · rw [static_owner S hU hm hb₀ htb] at ho; cases ho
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
      exact unit_frag S hU hd hib (mem_of_getD hx (by simp))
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

include hU hm in
/-- **No static is shared at startup** (WP0 v10, `NautyState.unshared` at
the run's start). -/
theorem unshared_start : ∀ b ∈ staticBlocks S, ∀ blk, m.blocks b = some blk → blk.shared = false := by
  intro b hb blk hg
  cases hs : blk.shared with
  | false => rfl
  | true =>
    exfalso
    cases (hm.sharedIff b blk hg).1 hs with
    | sym hsy hu _ =>
      obtain ⟨s', hs', hu', -⟩ := static_sym S hb
      rw [hsy] at hs'; cases hs'; rw [hu] at hu'; cases hu'
    | env hgb ho =>
      rw [hg] at hgb; cases hgb
      rw [static_owner S hU hm hb hg] at ho; cases ho
    | word _ hgb hi hw => exact no_static_word S hU hm hgb hi hw hb

end LvccNautyProofs.Top

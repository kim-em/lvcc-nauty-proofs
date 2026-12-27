/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Top.LinkChecks
import VerifiedCC.Proof.Progress.Unit

/-!
# The six-unit link (WP5): `NautyLink (linkOf General.units os)`

For options `os` of the six units (`os.length = 6`, as `Common.UnitOpts`
gives), the linked source `linkOf General.units os` has the six programs as
its units, and it meets `NautyLink` (`nautyLink`). Everything except two
finite checks per unit is generic:
- `unitOK`: in each unit the names of the globals are distinct, the names
  of the functions are distinct, no name is both, and every symbol the unit
  uses (`usedSyms`) is a global, a function or a string literal of the
  unit. So every used or defined symbol resolves (`resolves`).
- `extOK`: every name a unit declares without external linkage is either an
  internal global of the unit (which `NautyLink.ext` excludes) or declared
  in no other unit. So two units that resolve the same name to blocks,
  neither with an internal global of that name, both give it external
  linkage, which is the one symbol `⟨none, name⟩` (`ext`).

Both checks are decided by the kernel (`decide +kernel`, about 3 minutes
for the six units), over the programs' AST terms.
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C LeanCFrontend LeanCFrontend.Ast TrackerTheorems.NautyCanonIO LvccNautyProofs.Spec

theorem unitProg_cases {u : Nat} {p : Ast.Program} (h : unitProg u = some p) :
    u < 6 ∧ General.units[u]? = some p :=
  match u, h with
  | 0, h => ⟨by omega, h⟩
  | 1, h => ⟨by omega, h⟩
  | 2, h => ⟨by omega, h⟩
  | 3, h => ⟨by omega, h⟩
  | 4, h => ⟨by omega, h⟩
  | 5, h => ⟨by omega, h⟩
  | _ + 6, h => nomatch h

theorem unitOK_of {u : Nat} {p : Ast.Program} (h : unitProg u = some p) : unitOK p = true :=
  match u, h with
  | 0, h => Option.some.inj h ▸ unitOK_nauty
  | 1, h => Option.some.inj h ▸ unitOK_nautil
  | 2, h => Option.some.inj h ▸ unitOK_naugraph
  | 3, h => Option.some.inj h ▸ unitOK_schreier
  | 4, h => Option.some.inj h ▸ unitOK_rngstub
  | 5, h => Option.some.inj h ▸ unitOK_canonio
  | _ + 6, h => nomatch h

theorem extOK_of {u : Nat} {p : Ast.Program} (h : unitProg u = some p) : extOK u p = true :=
  match u, h with
  | 0, h => Option.some.inj h ▸ extOK_nauty
  | 1, h => Option.some.inj h ▸ extOK_nautil
  | 2, h => Option.some.inj h ▸ extOK_naugraph
  | 3, h => Option.some.inj h ▸ extOK_schreier
  | 4, h => Option.some.inj h ▸ extOK_rngstub
  | 5, h => Option.some.inj h ▸ extOK_canonio
  | _ + 6, h => nomatch h

/-! ## Resolution, generically -/

section
variable {L : Linked} {u : Nat} {p : Ast.Program} (hP : L.units[u]? = some p)
include hP

theorem mem_syms {s : Sym} (hs : s ∈ unitSyms u p) : s ∈ L.syms := by
  unfold Linked.syms
  rw [Proof.Progress.mem_dedup]
  exact List.mem_flatMap.2 ⟨(p, u), List.mk_mem_zipIdx_iff_getElem?.2 hP, Proof.Progress.mem_unitSyms_keep _ hs⟩

theorem resolve_of_sym {name : String} {l : Linkage} (hl : declLinkage p name = some l)
    (hs : symOf u name l ∈ unitSyms u p) : L.resolve u name = some (L.syms.idxOf (symOf u name l)) := by
  simp [Linked.resolve, hP, hl, Linked.blockOf, mem_syms hP hs]

omit hP in
/-- A first entry found by name is the only one, when the names are distinct. -/
theorem find?_eq_of_nodup {α : Type} {l : List α} {f : α → String} (hn : (l.map f).Nodup) {a : α}
    (ha : a ∈ l) : l.find? (f · == f a) = some a := by
  obtain ⟨b, hb⟩ : ∃ b, l.find? (f · == f a) = some b := by
    cases h : l.find? (f · == f a) with
    | some b => exact ⟨b, rfl⟩
    | none => exact absurd (List.find?_eq_none.1 h a ha) (by simp)
  have hbm := List.mem_of_find?_eq_some hb
  have hbe : f b = f a := by simpa using List.find?_some hb
  rw [hb, Proof.Iface.eq_of_nodup_map hn hbm ha hbe]

theorem resolve_isSome_global (hok : unitOK p = true) {g : GlobalVar} (hg : g ∈ p.globals.toList)
    (hk : g.status ≠ .declaration ∨ g.symbol ∈ usedSyms p) : (L.resolve u g.symbol).isSome := by
  simp only [unitOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hf : p.globals.toList.find? (·.symbol == g.symbol) = some g :=
    find?_eq_of_nodup (f := GlobalVar.symbol) hok.1.1.1 hg
  have hl : declLinkage p g.symbol = some g.linkage := by simp [declLinkage, hf]
  have hs : symOf u g.symbol g.linkage ∈ unitSyms u p := by
    unfold unitSyms
    refine List.mem_append_left _ (List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, ?_⟩, rfl⟩)
    rw [Bool.or_eq_true, Bool.or_eq_true]
    rcases hk with hk | hk
    · exact .inl (.inl (by revert hk; generalize g.status = st; cases st <;> decide))
    · exact .inl (.inr (List.contains_iff_mem.2 hk))
  rw [resolve_of_sym hP hl hs]; rfl

omit hP in
theorem not_mem_gNames_of_fun (hok : unitOK p = true) {name : String} (hf : name ∈ fNames p) :
    p.globals.toList.find? (·.symbol == name) = none := by
  simp only [unitOK, Bool.and_eq_true, List.all_eq_true] at hok
  rw [List.find?_eq_none]
  intro g hg he
  have := hok.1.2 g.symbol (List.mem_map_of_mem hg)
  simp only [beq_iff_eq] at he
  rw [he] at this
  simp at this
  exact this hf

theorem resolve_isSome_fun (hok : unitOK p = true) {f : FunctionDecl} (hf : f ∈ p.functions.toList)
    (hk : f.body.isSome ∨ f.symbol ∈ usedSyms p) : (L.resolve u f.symbol).isSome := by
  have hok' := hok
  simp only [unitOK, Bool.and_eq_true, decide_eq_true_eq] at hok'
  have hff : p.functions.toList.find? (·.symbol == f.symbol) = some f :=
    find?_eq_of_nodup (f := FunctionDecl.symbol) hok'.1.1.2 hf
  have hg := not_mem_gNames_of_fun hok (List.mem_map_of_mem (f := FunctionDecl.symbol) hf)
  have hl : declLinkage p f.symbol = some f.linkage := by simp [declLinkage, hg, hff]
  have hs : symOf u f.symbol f.linkage ∈ unitSyms u p := by
    unfold unitSyms
    refine List.mem_append_right _ (List.mem_map.2 ⟨f, List.mem_filter.2 ⟨hf, ?_⟩, rfl⟩)
    rw [Bool.or_eq_true]
    rcases hk with hk | hk
    · exact .inl hk
    · exact .inr (List.contains_iff_mem.2 hk)
  rw [resolve_of_sym hP hl hs]; rfl

theorem mem_strs {sd : StringData} (hs : sd ∈ p.strings.toList) : (u, sd) ∈ L.strs := by
  unfold Linked.strs
  exact List.mem_flatMap.2 ⟨(p, u), List.mk_mem_zipIdx_iff_getElem?.2 hP, List.mem_map.2 ⟨sd, hs, rfl⟩⟩

theorem strBlock_isSome {name : String} (hs : name ∈ sNames p) : (L.strBlock u name).isSome := by
  obtain ⟨sd, hsd, rfl⟩ := List.mem_map.1 hs
  unfold Linked.strBlock
  rw [Option.isSome_map, List.findIdx?_isSome, List.any_eq_true]
  exact ⟨(u, sd), mem_strs hP hsd, by simp⟩

theorem resolve_isSome_used (hok : unitOK p = true) {name : String} (hu : name ∈ usedSyms p) :
    (L.resolve u name).isSome := by
  have hok' := hok
  simp only [unitOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hok'
  rcases hok'.2 name hu with (hg | hf) | hs
  · have hg' : name ∈ p.globals.toList.map (·.symbol) := List.contains_iff_mem.1 hg
    obtain ⟨g, hgm, hge⟩ := List.mem_map.1 hg'
    subst hge
    exact resolve_isSome_global hP hok hgm (.inr hu)
  · have hf' : name ∈ p.functions.toList.map (·.symbol) := List.contains_iff_mem.1 hf
    obtain ⟨f, hfm, hfe⟩ := List.mem_map.1 hf'
    subst hfe
    exact resolve_isSome_fun hP hok hfm (.inr hu)
  · have hs := List.contains_iff_mem.1 hs
    cases hd : declLinkage p name with
    | some l => exact Proof.Progress.resolve_of_used hP (by rw [hd]; rfl) hu
    | none =>
      have := strBlock_isSome hP (L := L) hs
      simpa [Linked.resolve, hP, hd] using this

omit hP in
theorem mem_names_of_declLinkage {name : String} {l : Linkage} (h : declLinkage p name = some l) :
    name ∈ gNames p ∨ name ∈ fNames p := by
  unfold declLinkage at h
  split at h
  · rename_i g hg
    left
    have := List.find?_some hg
    simp only [beq_iff_eq] at this
    exact this ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hg)
  · obtain ⟨f, hf, -⟩ := Option.map_eq_some_iff.1 h
    right
    have := List.find?_some hf
    simp only [beq_iff_eq] at this
    exact this ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hf)

/-- A name that resolves is one of the unit's. -/
theorem mem_allNames {name : String} {b : BlockId} (h : L.resolve u name = some b) : name ∈ allNames p := by
  unfold Linked.resolve at h
  rw [hP] at h
  simp only at h
  unfold allNames
  cases hd : declLinkage p name with
  | some l =>
    rcases mem_names_of_declLinkage hd with h' | h' <;> simp [h']
  | none =>
    rw [hd] at h
    simp only at h
    unfold Linked.strBlock at h
    obtain ⟨i, hi, -⟩ := Option.map_eq_some_iff.1 h
    have hx := List.findIdx?_eq_some_iff_getElem.1 hi
    obtain ⟨hlt, hpi, -⟩ := hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hm := List.getElem_mem hlt
    generalize L.strs[i] = x at hpi hm
    unfold Linked.strs at hm
    obtain ⟨⟨P', u'⟩, hU, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨sd, hsd, he⟩ := List.mem_map.1 hm
    have hU' := List.mk_mem_zipIdx_iff_getElem?.1 hU
    have hu' : u' = u := by rw [← hpi.1, ← he]
    subst hu'
    rw [hP] at hU'
    cases hU'
    have : sd.symbol = name := by rw [← hpi.2, ← he]
    simp [sNames, ← this, List.mem_map_of_mem hsd]

theorem resolve_external {name : String} (h : declLinkage p name = some .external) :
    L.resolve u name = L.blockOf ⟨none, name⟩ := by
  simp [Linked.resolve, hP, h, symOf]

end

/-! ## No defined function is `_Noreturn` (v17 item 9) -/

/-- No declaration, in any of the six units, of the name of a function some
unit defines, but nautil's `alloc_error`, is `_Noreturn` (checked by `decide`). -/
def noretB : Bool :=
  General.units.all fun P => P.functions.toList.all fun f => f.body.isNone || f.symbol == "alloc_error" ||
    General.units.all fun Q => Q.functions.toList.all fun g => g.symbol != f.symbol || !g.noreturn

theorem noretB_ok : noretB = true := by decide +kernel

theorem mem_units_of {u : Nat} {p : Ast.Program} (h : unitProg u = some p) : p ∈ General.units := by
  have := (unitProg_cases h).2
  exact List.mem_of_getElem? this

theorem declIn_mem {p : Ast.Program} {f : String} (hb : (declIn p f).body.isSome) :
    declIn p f ∈ p.functions.toList ∧ (declIn p f).symbol = f := by
  unfold declIn at hb ⊢
  cases hf : p.functions.toList.find? (·.symbol == f) with
  | none => rw [hf] at hb; exact absurd hb (by decide)
  | some d =>
    simp only [Option.get!_some]
    exact ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

/-- **No defined function of a link of the six units is `_Noreturn`**
(`NautyLink.noreturn`). -/
theorem noreturn_of {L : Linked} (hU : L.units = General.units) {u : Nat} {p : Ast.Program} {f : String}
    (hp : unitProg u = some p) (hb : (declIn p f).body.isSome) (hf : f ≠ "alloc_error") :
    ¬ L.NoreturnFn (declIn p f) := by
  obtain ⟨hm, hs⟩ := declIn_mem hb
  have hall : ∀ P ∈ General.units, ∀ d ∈ P.functions.toList, d.body.isSome → d.symbol ≠ "alloc_error" →
      ∀ Q ∈ General.units, ∀ g ∈ Q.functions.toList, g.symbol = d.symbol → g.noreturn = false := by
    intro P hP d hd hdb hda Q hQ g hg hgs
    have h := noretB_ok
    simp only [noretB, List.all_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none, bne_iff_ne, ne_eq,
      Bool.not_eq_true', beq_iff_eq] at h
    rcases h P hP d hd with (h1 | h1) | h1
    · rw [h1] at hdb; cases hdb
    · exact absurd h1 hda
    · rcases h1 Q hQ g hg with h2 | h2
      · exact absurd hgs h2
      · exact h2
  have hP := mem_units_of hp
  rintro (h | ⟨-, d, hd, hn⟩)
  · rw [hall p hP _ hm hb (by rw [hs]; exact hf) p hP _ hm rfl] at h; cases h
  · unfold Linked.funDecls Linked.unitsOf at hd
    simp only [hU] at hd
    obtain ⟨⟨v, Q⟩, hQ, hd⟩ := List.mem_flatMap.1 hd
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hd
    obtain ⟨hg, hgs⟩ := List.mem_filter.1 hg
    have hQm : Q ∈ General.units := by
      obtain ⟨⟨Q', v'⟩, hz, he⟩ := List.mem_map.1 hQ
      simp only [Prod.mk.injEq] at he
      rw [← he.2]; exact List.fst_mem_of_mem_zipIdx hz
    have hsym : g.symbol = (declIn p f).symbol := by
      simp only [decide_eq_true_eq, symOf] at hgs
      split at hgs <;> simp_all
    rw [hall p hP _ hm hb (by rw [hs]; exact hf) Q hQm g hg hsym] at hn
    cases hn

/-! ## The link -/

variable {os : List Compile.Opts} (hos : os.length = 6)
include hos

theorem linkOf_units : (TrackerTheorems.Common.linkOf General.units os).units = General.units := by
  show (os.zip General.units).map (·.2) = General.units
  exact List.map_snd_zip (by rw [hos]; exact Nat.le_refl _)

theorem units_of {u : Nat} {p : Ast.Program} (h : unitProg u = some p) :
    (TrackerTheorems.Common.linkOf General.units os).units[u]? = some p := by
  rw [linkOf_units hos]; exact (unitProg_cases h).2

/-- **The six-unit link** (WP5): `linkOf General.units os` for options of the
six units. -/
def nautyLink : NautyLink (TrackerTheorems.Common.linkOf General.units os) where
  target := rfl
  units _ _ h := units_of hos h
  blk u name := ((TrackerTheorems.Common.linkOf General.units os).resolve u name).getD 0
  resolve u name b h := by rw [h]; rfl
  resolves u p name hp hn := by
    have hP := units_of hos hp
    have hok := unitOK_of hp
    have hs : ((TrackerTheorems.Common.linkOf General.units os).resolve u name).isSome := by
      rcases hn with hu | ⟨g, hg, rfl, hd⟩ | ⟨f, hf, rfl, hb⟩
      · exact resolve_isSome_used hP hok hu
      · exact resolve_isSome_global hP hok hg (.inl hd)
      · exact resolve_isSome_fun hP hok hf (.inl hb)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs
    rw [hb]; rfl
  defn u p f hp hb := by
    have hP := units_of hos hp
    simp only [Linked.funDefIn, hP]
    unfold declIn at hb
    cases hf : p.functions.toList.find? (·.symbol == f) with
    | none => rw [hf] at hb; exact absurd hb (by decide)
    | some d =>
      rw [hf] at hb
      simp only [Option.get!_some] at hb
      obtain ⟨body, hbody⟩ := Option.isSome_iff_exists.1 hb
      simp [hbody, bodyIn, declIn, hf]
  ext u₁ u₂ name p₁ p₂ hp₁ hp₂ h₁ h₂ hi₁ hi₂ := by
    have hP₁ := units_of hos hp₁
    have hP₂ := units_of hos hp₂
    by_cases hu : u₁ = u₂
    · subst hu; rfl
    have hn₁ := mem_allNames hP₁ h₁
    have hn₂ := mem_allNames hP₂ h₂
    -- each side gives `name` external linkage
    have key : ∀ {v w : Nat} {pv pw : Ast.Program}, unitProg v = some pv → unitProg w = some pw → v ≠ w →
        name ∈ allNames pv → name ∈ allNames pw →
        (∀ g ∈ pv.globals.toList, g.symbol = name → g.linkage ≠ .internal) →
        declLinkage pv name = some .external := by
      intro v w pv pw hv hw hvw hnv hnw hiv
      have hx := extOK_of hv
      simp only [extOK, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
        Bool.and_eq_true, Bool.not_eq_true', List.mem_range] at hx
      rcases hx name hnv with (hx | ⟨g, hg, hgs, hgl⟩) | hx
      · revert hx; generalize declLinkage pv name = o
        rcases o with _ | l
        · decide
        · cases l <;> decide
      · exact absurd (by revert hgl; generalize g.linkage = l; cases l <;> decide) (hiv g hg hgs)
      · have hw6 := (unitProg_cases hw).1
        rcases hx w hw6 with hx | hx
        · exact absurd hx.symm hvw
        · have : (unitProg w).getD nautil = pw := by rw [hw]; rfl
          rw [this] at hx
          rw [List.contains_iff_mem.2 hnw] at hx
          cases hx
    have e₁ := key hp₁ hp₂ hu hn₁ hn₂ hi₁
    have e₂ := key hp₂ hp₁ (Ne.symm hu) hn₂ hn₁ hi₂
    show ((TrackerTheorems.Common.linkOf General.units os).resolve u₁ name).getD 0 =
      ((TrackerTheorems.Common.linkOf General.units os).resolve u₂ name).getD 0
    rw [resolve_external hP₁ e₁, resolve_external hP₂ e₂]
  nunits := by rw [linkOf_units hos]; rfl
  noreturn _ _ _ hp hb hf := noreturn_of (linkOf_units hos) hp hb hf

end LvccNautyProofs.Top

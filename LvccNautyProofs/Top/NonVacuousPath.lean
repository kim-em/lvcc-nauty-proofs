/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Search.Congr
import LvccNautyProofs.Top.NonVacuousSmall

/-!
# An off-path node call, reached along the first path

From a first-path node call (`SearchInv true`, `DefinedInv true`, `Small`)
whose partition is not discrete, follow the first path (`FirstPath`) down
to the level `L` whose first child is the first leaf. That child returns
`firstterminal`'s state; the sweep at `L` moves to the next vertex `tv₂` of
the target cell (the cell has two vertices); its child, at level `L + 1`, is
an off-path node call: `SearchInv false`, `DefinedInv false`, `Small`, no
`MULTIPLY` run, and a node that does not run out of fuel (`OffWit`).

The level `L` is existential: the lemmas do not compute it.
-/

namespace LvccNautyProofs.Top.NonVacuousPath

open Hex.GraphIso Hex.GraphIso.Nauty LvccNautyProofs.Spec LvccNautyProofs.Search
  LvccNautyProofs.Top.NonVacuousSmall

variable {n : Nat}

/-! ## Small along the first path -/

theorem _root_.LvccNautyProofs.Top.NonVacuousSmall.Small.prepareFirst {st : Search n} (h : Small st) (ctx : Ctx n) {level : Nat} (numcells : Nat)
    (hl : level ≤ n + 1) : Small (Generic.prepareFirst ctx 100 level numcells st).2.2.2.2 := by
  unfold Generic.prepareFirst
  have h1 := h.visit ctx level numcells
  have h2 := h1.recordFirst (level := level) (code := (visit ctx level numcells st).2.1)
    (Nat.le_of_lt (refine_longcode_lt ctx level st.lab st.ptn st.active numcells))
  exact h2.chooseTarget true ctx level _ hl

/-- A first-path preparation's target cell holds a vertex after its least. -/
theorem prepareFirst_second {k : Nat} {G : Colored n k} {ctx : Ctx n} {level numcells tv : Nat}
    {st : Search n} (hn0 : 0 < n) (hlevel : 1 ≤ level) (hok : SearchOk G level numcells st)
    (hopen : (Generic.prepareFirst ctx 100 level numcells st).1 ≠ n)
    (htv : (Generic.prepareFirst ctx 100 level numcells st).2.2.1.nextElem none = some tv) :
    ∃ tv₂, (Generic.prepareFirst ctx 100 level numcells st).2.2.1.nextElem (some tv) = some tv₂ := by
  let h := reachPolicy G ctx 100 hn0
  have hv := (h.visit level numcells st hlevel hok).1
  have hr := (h.record level (visit ctx level numcells st).2.1 _ _ hv).1
  change SearchOk G level (visit ctx level numcells st).1
    (recordFirst level (visit ctx level numcells st).2.1 (visit ctx level numcells st).2.2) at hr
  generalize hs : recordFirst level (visit ctx level numcells st).2.1 (visit ctx level numcells st).2.2 = s at hr
  have hprep : Generic.prepareFirst ctx 100 level numcells st =
      ((visit ctx level numcells st).1, chooseTarget true ctx 100 level (visit ctx level numcells st).1 s) := by
    rw [← hs]; rfl
  rw [hprep] at hopen htv ⊢
  dsimp only at hopen htv ⊢
  generalize (visit ctx level numcells st).1 = nc at hopen htv hr ⊢
  have hnc : nc < n := by
    have := hr.count; have := bcount_le s.ptn level n; omega
  have hlive : bcount s.ptn level n < n := by
    have hc := hr.count
    change nc = bcount s.ptn level n at hc
    omega
  obtain ⟨tc, len, hm, _, hlen, hrange⟩ := maketargetcell_open
    (ctx := ctx) (lab := s.lab) (ptn := s.ptn) (tcLevel := 100) (hint := (-1 : Int))
    hlevel hr.ptnSize (searchOk_end hn0 hr hlevel) hlive
  have hne : (nc != n) = true := bne_iff_ne.mpr (by omega)
  have hcell : (chooseTarget true ctx 100 level nc s).2.1 = worksetOf n s.lab tc (tc + len - 1) := by
    simp only [chooseTarget, hne, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ite_true, ite_false, hm, Id.run_pure]
  rw [hcell] at htv ⊢
  have hmemAt : ∀ o, o < len → (worksetOf n s.lab tc (tc + len - 1)).mem s.lab[tc + o]! = true := by
    intro o ho
    rw [mem_worksetOf, Bool.and_eq_true]
    refine ⟨decide_eq_true (cellsReach_lt hr.reach (tc + o) (by omega)), ?_⟩
    rw [show tc + len - 1 + 1 - tc = len by omega]
    exact List.any_eq_true.mpr ⟨s.lab[tc + o]!, mem_segN_iff.mpr ⟨o, ho, rfl⟩, by simp⟩
  have hinj := labInj_of_reach hr.labSize hn0 hr.reach
  -- two distinct vertices of the cell; one of them is not `tv`
  have hdist : s.lab[tc]! ≠ s.lab[tc + 1]! := by
    intro he
    have := hinj tc (tc + 1) (by omega) (by omega) he
    omega
  obtain ⟨w, hw, hwne⟩ : ∃ w, (worksetOf n s.lab tc (tc + len - 1)).mem w = true ∧ w ≠ tv := by
    by_cases h0 : s.lab[tc]! = tv
    · exact ⟨_, hmemAt 1 (by omega), fun h1 => hdist (h0.trans h1.symm)⟩
    · exact ⟨_, hmemAt 0 (by omega), by simpa using h0⟩
  have hle : tv ≤ w := nextElem_le htv hw trivial
  rcases hnext : (worksetOf n s.lab tc (tc + len - 1)).nextElem (some tv) with _ | tv₂
  · exact absurd hnext (fun h => no_child_after h w hw (show tv < w by omega))
  · exact ⟨tv₂, rfl⟩

theorem firstterminal_keeps (level : Nat) (st : Search n) :
    (firstterminal level st).orbits = st.orbits ∧ (firstterminal level st).numorbits = st.numorbits ∧
      (firstterminal level st).numgenerators = st.numgenerators := by
  rw [(firstterminal_fields level st).2.2.2.2.2]; exact ⟨rfl, rfl, rfl⟩

/-- The first path's child's `DefinedInv true` (as in `node_congr_first`). -/
theorem definedInv_firstChild {k : Nat} {G : Colored n k} {ctx : Ctx n} {level numcells tv : Nat}
    {st : Search n} {d : Defined} (hin : FirstPre G ctx level numcells st) (hd : DefinedInv true ctx level d st) :
    let r := Generic.prepareFirst ctx 100 level numcells st
    DefinedInv true ctx (level + 1) { d with firstcode := level + 1, firsttc := level + 1 }
      (child true level r.2.1.toNat tv (cheapCheck true level r.2.2.2.2)) := by
  intro r
  simp only [DefinedInv, ite_true] at hd ⊢
  obtain ⟨hl, -, -, cs, hlen, hstore, hlt⟩ := hd
  let codes := cs ++ [(st.refined ctx level numcells).longcode]
  have hstored : StoredCodes (child true level r.2.1.toNat tv (cheapCheck true level r.2.2.2.2)).firstcode 1
      codes := by
    change StoredCodes (cheapCheck true level r.2.2.2.2).firstcode 1 codes
    unfold cheapCheck
    split <;> exact hin.code_prefix hlen hstore
  refine ⟨hl, trivial, trivial, codes, by simp [codes]; omega, hstored, fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · exact hlt c hc
  · rw [List.mem_singleton.mp hc]
    exact refine_longcode_lt ctx level st.lab st.ptn st.active numcells

/-- **The off-path witness** at level `L + 1`: the precondition's search half
of `NodeSpec false`, with the bounds `Small`. -/
structure OffWit (ctx : Ctx n) (L numcells fuel : Nat) (st : Search n) (d : Defined) : Prop where
  inv : SearchInv false ctx (L + 1) numcells fuel st
  dinv : DefinedInv false ctx (L + 1) d st
  small : Small st
  dfn : d = Defined.leafAt (L + 1)
  level : 1 ≤ L ∧ L + 1 ≤ n
  noFuel : (node false ctx (n + 2) 100 fuel (L + 1) numcells st).1 ≠ .fuel

/-- **At the level whose first child is the first leaf**, the next vertex's
child is an off-path witness. -/
theorem offWit_at {ctx : Ctx n} {level numcells fuel tv : Nat} {st : Search n} {d : Defined}
    (h : SearchInv true ctx level numcells (fuel + 1 + 1) st) (hd : DefinedInv true ctx level d st)
    (hs : Small st)
    (hopen : (Generic.prepareFirst ctx 100 level numcells st).1 ≠ n)
    (htv : (Generic.prepareFirst ctx 100 level numcells st).2.2.1.nextElem none = some tv)
    (hleaf : (Generic.prepareFirst ctx 100 (level + 1) ((Generic.prepareFirst ctx 100 level numcells st).1 + 1)
      (child true level (Generic.prepareFirst ctx 100 level numcells st).2.1.toNat tv
        (cheapCheck true level (Generic.prepareFirst ctx 100 level numcells st).2.2.2.2))).1 = n) :
    ∃ nc st₀ d₀, OffWit ctx level nc (fuel + 1) st₀ d₀ := by
  let r := Generic.prepareFirst ctx 100 level numcells st
  let ch := child true level r.2.1.toNat tv (cheapCheck true level r.2.2.2.2)
  have hc := SearchInv.first_child h htv
  have h0 := h
  obtain ⟨hn0, -, ⟨k, G, hctx, hpre⟩, -, -, -, -⟩ := h0
  simp only [↓reduceIte] at hpre
  obtain ⟨hpre, horb0⟩ := hpre
  have hc0 := hc
  obtain ⟨-, -, ⟨k', G', hctx', hcpre⟩, hcgens, hcb, hcoc, -⟩ := hc0
  simp only [↓reduceIte] at hcpre
  obtain ⟨hcpre, -⟩ := hcpre
  -- the parent's prepared partition: `level < n`
  have hok := (prepareFirst_ok (ctx := ctx) (tcLevel := 100) hn0 hpre.positive hpre.partition).1
  have hlt : level < n := by
    have h1 := hok.bc; have h2 := hok.count
    have h3 := bcount_le (Generic.prepareFirst ctx 100 level numcells st).2.2.2.2.ptn level n
    omega
  have htvn : tv < n := VSet.mem_lt (VSet.nextElem_mem htv)
  -- the first child returns `firstterminal`'s state
  let out := (node true ctx (n + 2) 100 (fuel + 1) (level + 1) (r.1 + 1) ch).2
  have hout : out = firstterminal (level + 1) (Generic.prepareFirst ctx 100 (level + 1) (r.1 + 1) ch).2.2.2.2 := by
    change (node true ctx (n + 2) 100 (fuel + 1) (level + 1) (r.1 + 1) ch).2 = _
    rw [node_first]
    have hl' : (Generic.prepareFirst ctx 100 (level + 1) (r.1 + 1) ch).1 = n := hleaf
    simp only [hl', beq_self_eq_true, ite_true, Id.run_pure]
  have hkeep := firstterminal_keeps (level + 1) (Generic.prepareFirst ctx 100 (level + 1) (r.1 + 1) ch).2.2.2.2
  have hg := prepareFirst_gens ctx 100 (level + 1) (r.1 + 1) ch
  have hpo := prepareFirst_orbits ctx 100 (level + 1) (r.1 + 1) ch
  have houtOrb : out.orbits = ch.orbits := by rw [hout, hkeep.1, hpo]
  have hgens : out.numgenerators + out.numorbits ≤ n ∧ OrbitCount out := by
    rw [hout, hkeep.2.1, hkeep.2.2, hg.1, hg.2]
    refine ⟨hcgens, OrbitCount.of_eq hcoc ?_ ?_⟩
    · rw [hkeep.1, hpo]
    · rw [hkeep.2.1, hg.2]
  -- the sweep at `level` moves to the next vertex
  obtain ⟨tv₂, hnext⟩ := prepareFirst_second hn0 hpre.positive hpre.partition hopen htv
  have hsw := SearchInv.first_sibling h hopen htv hgens r.2.2.1 (fun _ hv => hv)
  have hco := SearchInv.first_co h htv
  simp only [] at hsw hco
  rw [hnext] at hsw
  let left : Search n := { afterChildFirst level tv out with fixedpts := out.fixedpts.erase tv }
  let sw := Hex.GraphIso.Nauty.recover (n + 2) level left
  have hswOrb : sw.orbits = st.orbits := by
    change (Hex.GraphIso.Nauty.recover (n + 2) level left).orbits = _
    rw [recover_frame]
    change out.orbits = _
    rw [houtOrb, child_orbits]
    change (cheapCheck true level r.2.2.2.2).orbits = _
    have : (cheapCheck true level r.2.2.2.2).orbits = r.2.2.2.2.orbits := by
      unfold cheapCheck; split <;> rfl
    rw [this]; exact prepareFirst_orbits _ _ _ _ _
  have htv₂n : tv₂ < n := VSet.mem_lt (VSet.nextElem_mem hnext)
  have horb : sw.orbits[tv₂]! = tv₂ := by rw [hswOrb]; exact horb0 tv₂ htv₂n
  have hcos := SweepCo.child_first hsw hco horb
  have hinv := SweepInv.child_inv hsw hcos
  -- what is written
  have hdch := definedInv_firstChild (tv := tv) hpre hd
  have hret := firstterminal_ret hcpre hcb.2.2.2.2.1 hdch
  rw [← hout] at hret
  have hdsw := inv_afterFirst (tv := tv) hret
  have hd₀ := inv_child (first := true) (tc := r.2.1.toNat) (tv := tv₂) hdsw
  -- the bounds
  have hsch : Small ch :=
    ((hs.prepareFirst ctx numcells (by omega)).cheapCheck true (by omega)).child true level _ htvn
  have hokc := (prepareFirst_ok (ctx := ctx) (tcLevel := 100) hn0 hcpre.positive hcpre.partition).1
  have hsout : Small out := by
    rw [hout]
    exact (hsch.prepareFirst ctx (r.1 + 1) (by omega)).firstterminal (by omega) hokc.labSize
      (fun i hi => cellsReach_lt hokc.reach i hi)
  have hssw : Small sw := ((hsout.afterChildFirst (by omega) htvn).erase tv).recover (n + 2) (by omega)
  refine ⟨r.1 + 1, child true level r.2.1.toNat tv₂ sw, Defined.leafAt (level + 1),
    ⟨hinv, hd₀, hssw.child true level _ htv₂n, rfl, ⟨hpre.positive, by omega⟩, ?_⟩⟩
  obtain ⟨-, hf, ⟨k₀, G₀, -, hnp⟩, -⟩ := hinv
  simp only [Bool.false_eq_true, ite_false] at hnp
  exact node_noFuel false hn0 (by omega) hnp.partition hf

/-- The first child of a small first-path node is small. -/
theorem small_firstChild {ctx : Ctx n} {level numcells fuel tv : Nat} {st : Search n}
    (h : SearchInv true ctx level numcells fuel st) (hs : Small st)
    (hopen : (Generic.prepareFirst ctx 100 level numcells st).1 ≠ n)
    (htv : (Generic.prepareFirst ctx 100 level numcells st).2.2.1.nextElem none = some tv) :
    Small (child true level (Generic.prepareFirst ctx 100 level numcells st).2.1.toNat tv
      (cheapCheck true level (Generic.prepareFirst ctx 100 level numcells st).2.2.2.2)) := by
  obtain ⟨hn0, -, ⟨k, G, -, hpre⟩, -⟩ := h
  simp only [↓reduceIte] at hpre
  have hok := (prepareFirst_ok (ctx := ctx) (tcLevel := 100) hn0 hpre.1.positive hpre.1.partition).1
  have hlt : level < n := by
    have h1 := hok.bc; have h2 := hok.count
    have h3 := bcount_le (Generic.prepareFirst ctx 100 level numcells st).2.2.2.2.ptn level n
    omega
  exact ((hs.prepareFirst ctx numcells (by omega)).cheapCheck true (by omega)).child true level _
    (VSet.mem_lt (VSet.nextElem_mem htv))

/-- **Along the first path**: from a small first-path node call whose
partition is not discrete, an off-path witness at some level. -/
theorem offWit_path {ctx : Ctx n} {fuel level numcells last : Nat} {st leaf : Search n}
    (hpath : Generic.FirstPath ctx 100 fuel level numcells st last leaf) :
    ∀ {d : Defined}, SearchInv true ctx level numcells fuel st → DefinedInv true ctx level d st → Small st →
      (Generic.prepareFirst ctx 100 level numcells st).1 ≠ n →
      ∃ L nc f st₀ d₀, OffWit ctx L nc f st₀ d₀ := by
  induction hpath with
  | leaf fuel level numcells st hdisc => intro _ _ _ _ hopen; exact absurd hdisc hopen
  | @step fuel level numcells last st leaf tv hopen' htv horbit tail ih =>
    intro d h hd hs _
    by_cases hl : (Generic.prepareFirst ctx 100 (level + 1) ((Generic.prepareFirst ctx 100 level numcells st).1 + 1)
      (child true level (Generic.prepareFirst ctx 100 level numcells st).2.1.toNat tv
        (cheapCheck true level (Generic.prepareFirst ctx 100 level numcells st).2.2.2.2))).1 = n
    · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := by cases tail <;> exact ⟨_, rfl⟩
      obtain ⟨nc, st₀, d₀, hw⟩ := offWit_at h hd hs hopen' htv hl
      exact ⟨level, nc, f + 1, st₀, d₀, hw⟩
    · have h0 := h
      obtain ⟨hn0, -, ⟨k, G, -, hpre⟩, -⟩ := h0
      simp only [↓reduceIte] at hpre
      exact ih (SearchInv.first_child h htv) (definedInv_firstChild hpre.1 hd)
        (small_firstChild h hs hopen' htv) hl

/-- info: 'LvccNautyProofs.Top.NonVacuousPath.offWit_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms offWit_path

end LvccNautyProofs.Top.NonVacuousPath

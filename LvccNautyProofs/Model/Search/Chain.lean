/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Search.Inv
import LvccNautyProofs.Model.Search.Bounds
import HexGraphIso.Nauty.Policy.Safety
import HexGraphIso.Nauty.Policy.First.Run
import HexGraphIso.Nauty.Policy.First.Bounds
import HexGraphIso.Nauty.Policy.First.State
import HexGraphIso.Nauty.Policy.EarlyReturn
import HexGraphIso.Nauty.Cert.Translator
import HexGraphIso.Nauty.Spec.SpecIso

/-!
# The search invariant along the recursion

`SearchInv` (Spec/Search) is the precondition of every node call. This file
proves that the search re-establishes it at each recursive call, so the C
proofs of `firstpathnode0` and `othernode0` can discharge their callees'
preconditions. The steps follow nauty.c's control flow, which is Hex's
`node` and `sweep`:

* `SweepInv`: the invariant of a sweep's loop over its target cell
  (`SweepPre` at `tcLevel` 100 plus the generator count and
  `SearchBounds false`).
* `SearchInv.sweep_start`: an off-path node whose leaf test returns
  `done` enters its sweep (`NodePre.prepare`).
* `SweepInv.child_inv`: each off-path child call gets `SearchInv false`
  (`SweepPre.child`).
* `SweepInv.restore`: after the child returns and the frame is recovered
  (`node_safe`, `SweepPre.restore`).
* `SweepInv.next`: advancing to the next vertex of the same or a pruned
  cell (`SweepPre.next`; `shortprune_subset`, `longprune_subset`).
* `SearchInv.first_child`: the first path's first child gets
  `SearchInv true` (`FirstPre.child`).
* `SearchInv.first_sibling`: after the first child, the first path's
  sweep continues off the path (`firstChild_ready`, `firstPath_safe`).

The generator count `numgenerators + numorbits ≤ n` and `OrbitCount` are
hypotheses on the child's result in the two return steps, and `CosetOk` is a
hypothesis on each off-path child; `Gens.lean` proves them.

The `SearchBounds` conjuncts that need reachability (item 1): every node
off the first path has `1 ≤ allsamelevel` (`firstPath_floor` installs it at
the first leaf, `node_same` and the frame steps keep it); every `firsttc`
entry is in `[-1, n)` (`chooseTarget_true_tc` at each first-path target,
`firstPath_tcRange` along the first path, `node_reference` off it).
-/

set_option linter.deprecated false

namespace LvccNautyProofs.Search

open Hex.GraphIso Hex.GraphIso.Nauty LvccNautyProofs.Spec

variable {n : Nat}

/-! ## The coloured graph's rows -/

theorem rows_size {k : Nat} (G : Colored n k) : ({ g := rowsOf G } : Ctx n).g.size = n :=
  size_rowsOf G

theorem rows_symm {k : Nat} (G : Colored n k) :
    ∀ u v, u < n → v < n →
      ((({ g := rowsOf G } : Ctx n)).g[u]!).mem v = ((({ g := rowsOf G } : Ctx n)).g[v]!).mem u :=
  rowsOf_symm G

theorem rows_loop {k : Nat} (G : Colored n k) :
    ∀ v, v < n → ((({ g := rowsOf G } : Ctx n)).g[v]!).mem v = false :=
  rowsOf_loopless G

/-! ## `firsttc` entries -/

/-- Every `firsttc` entry below `n + 2` is in `[-1, n)`. -/
def TcRange (a : Array Int) : Prop :=
  ∀ i, i < n + 2 → -1 ≤ a[i]! ∧ a[i]! < n

theorem TcRange.set {a : Array Int} (h : TcRange (n := n) a) {j : Nat} {v : Int}
    (hv : -1 ≤ v ∧ v < n) : TcRange (n := n) (a.set! j v) := by
  intro i hi
  rw [Array.set!_eq_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds]
  by_cases hji : j = i
  · subst hji
    by_cases hs : j < a.size
    · simp only [hs, ite_true]; exact hv
    · have hnone : a[j]? = none := Array.getElem?_eq_none (by omega)
      have := h j hi
      rw [getElem!_def, hnone] at this
      simpa [hs] using this
  · simp only [hji, ite_false]
    have := h i hi
    rw [getElem!_def] at this
    exact this

/-- A first-path target position is `-1` (discrete) or a position below `n`. -/
theorem chooseTarget_true_tc {k : Nat} {G : Colored n k} {ctx : Ctx n}
    {tcLevel level numcells : Nat} {st : Search n}
    (hn0 : 0 < n) (hlevel : 1 ≤ level) (hok : SearchOk G level numcells st) :
    -1 ≤ (chooseTarget true ctx tcLevel level numcells st).1 ∧
      (chooseTarget true ctx tcLevel level numcells st).1 < n := by
  by_cases hnc : numcells = n
  · subst hnc
    simp only [chooseTarget, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true,
      Id.run_pure]
    omega
  · have hlive : bcount st.ptn level n < n := by
      have hc := hok.count
      change numcells = bcount st.ptn level n at hc
      have hb := bcount_le st.ptn level n
      omega
    obtain ⟨tc, len, hm, _, hlen, hrange⟩ := maketargetcell_open
      (ctx := ctx) (lab := st.lab) (ptn := st.ptn) (tcLevel := tcLevel) (hint := (-1 : Int))
      hlevel hok.ptnSize (searchOk_end hn0 hok hlevel) hlive
    have hne : (numcells != n) = true := bne_iff_ne.mpr hnc
    simp only [chooseTarget, hne, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ite_true, ite_false, hm, Id.run_pure, Int.ofNat_eq_coe]
    omega

/-- The first-path preparation's target position is in `[-1, n)`. -/
theorem prepareFirst_tc {k : Nat} {G : Colored n k} {ctx : Ctx n}
    {tcLevel level numcells : Nat} {st : Search n}
    (hn0 : 0 < n) (hlevel : 1 ≤ level) (hok : SearchOk G level numcells st) :
    -1 ≤ (Generic.prepareFirst ctx tcLevel level numcells st).2.1 ∧
      (Generic.prepareFirst ctx tcLevel level numcells st).2.1 < n := by
  have hv := ((reachPolicy G ctx tcLevel hn0).visit level numcells st hlevel hok).1
  have hrec := ((reachPolicy G ctx tcLevel hn0).record level
    (visit ctx level numcells st).2.1 _ _ hv).1
  exact chooseTarget_true_tc hn0 hlevel hrec

/-- The first leaf's `firsttc` is in range: each first-path target writes a
position in range, and nothing else on the path writes `firsttc`. -/
theorem firstPath_tcRange {k : Nat} {G : Colored n k} {ctx : Ctx n}
    {tcLevel fuel level numcells last : Nat} {st leaf : Search n}
    (hp : Generic.FirstPath ctx tcLevel fuel level numcells st last leaf) (hn0 : 0 < n) :
    1 ≤ level → SearchOk G level numcells st → TcRange (n := n) st.firsttc →
      TcRange (n := n) leaf.firsttc := by
  induction hp with
  | leaf fuel level numcells st _ =>
    intro hlevel hok hr
    have hf := (prepareFirst_fields ctx tcLevel level numcells st).2.2
    change TcRange (Generic.prepareFirst ctx tcLevel level numcells st).2.2.2.2.firsttc
    rw [hf]
    exact hr.set (prepareFirst_tc hn0 hlevel hok)
  | @step fuel level numcells last st leaf tv hopen htv _ _ ih =>
    intro hlevel hok hr
    let r := Generic.prepareFirst ctx tcLevel level numcells st
    obtain ⟨hr1, ht⟩ := prepareFirst_ok (ctx := ctx) (tcLevel := tcLevel) hn0 hlevel hok
    have hmem : r.2.2.1.mem tv = true := VSet.nextElem_mem htv
    let ready := cheapCheck true level r.2.2.2.2
    have hc := (reachPolicy G ctx tcLevel hn0).cheap true level r.1 r.2.2.2.2 hr1
    have htarget : Generic.Target (fun st => st) level r.2.1.toNat r.2.2.1 ready :=
      ht.of_out hc.2
    have hchild := ((reachPolicy G ctx tcLevel hn0).child true level r.1 r.2.1.toNat tv
      r.2.2.1 ready hlevel hc.1 htarget hmem).1
    apply ih (by omega) hchild
    have hready : ready.firsttc = r.2.2.2.2.firsttc := by
      dsimp only [ready]; unfold cheapCheck; split <;> rfl
    change TcRange (child true level r.2.1.toNat tv ready).firsttc
    have hch : (child true level r.2.1.toNat tv ready).firsttc = ready.firsttc := rfl
    rw [hch, hready, (prepareFirst_fields ctx tcLevel level numcells st).2.2]
    exact hr.set (prepareFirst_tc hn0 hlevel hok)

/-! ## Fields the frame steps keep -/

/-- The fields of `SearchInv`'s count and bounds that the visit, target,
cheap-check, child and recover steps leave alone. -/
def Keeps (st out : Search n) : Prop :=
  out.numgenerators = st.numgenerators ∧ out.numorbits = st.numorbits ∧
    out.allsamelevel = st.allsamelevel ∧ out.firsttc = st.firsttc

theorem Keeps.refl (st : Search n) : Keeps st st := ⟨rfl, rfl, rfl, rfl⟩

theorem Keeps.trans {a b c : Search n} (h1 : Keeps a b) (h2 : Keeps b c) : Keeps a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem keeps_visit (ctx : Ctx n) (level numcells : Nat) (st : Search n) :
    Keeps st (visit ctx level numcells st).2.2 := ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_compare (level code : Nat) (st : Search n) :
    Keeps st (compareCodes level code st) := by
  unfold compareCodes
  simp only [Id.run]
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_target (ctx : Ctx n) (tcLevel level numcells : Nat) (st : Search n) :
    Keeps st (chooseTarget false ctx tcLevel level numcells st).2.2.2 := by
  unfold chooseTarget
  simp only [Id.run, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_cheap (first : Bool) (level : Nat) (st : Search n) :
    Keeps st (cheapCheck first level st) := by
  unfold cheapCheck; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_child (first : Bool) (level tc tv : Nat) (st : Search n) :
    Keeps st (child first level tc tv st) := by
  unfold child; dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_recover (inf level : Nat) (st : Search n) :
    Keeps st (Hex.GraphIso.Nauty.recover inf level st) := by
  rw [recover_frame]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_prepareOther (ctx : Ctx n) (tcLevel level numcells : Nat) (st : Search n) :
    Keeps st (prepareOther ctx tcLevel level numcells st).2.2.2.2.2 :=
  (keeps_visit ctx level numcells st).trans <|
    (keeps_compare level _ _).trans (keeps_target ctx tcLevel level _ _)

theorem child_orbits (first : Bool) (level tc tv : Nat) (st : Search n) :
    (child first level tc tv st).orbits = st.orbits := by
  unfold child; dsimp only; split <;> rfl

theorem orbits_compare (level code : Nat) (st : Search n) :
    (compareCodes level code st).orbits = st.orbits := by
  unfold compareCodes
  simp only [Id.run]
  repeat' split
  all_goals rfl

theorem orbits_target (ctx : Ctx n) (tcLevel level numcells : Nat) (st : Search n) :
    (chooseTarget false ctx tcLevel level numcells st).2.2.2.orbits = st.orbits := by
  unfold chooseTarget
  simp only [Id.run, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals rfl

theorem orbits_cheap (first : Bool) (level : Nat) (st : Search n) :
    (cheapCheck first level st).orbits = st.orbits := by
  unfold cheapCheck; split <;> rfl

theorem orbits_recover (inf level : Nat) (st : Search n) :
    (Hex.GraphIso.Nauty.recover inf level st).orbits = st.orbits := by
  rw [recover_frame]

theorem orbits_prepareOther (ctx : Ctx n) (tcLevel level numcells : Nat) (st : Search n) :
    (prepareOther ctx tcLevel level numcells st).2.2.2.2.2.orbits = st.orbits :=
  (orbits_target ctx tcLevel level _ _).trans (orbits_compare level _ _)

/-- `OrbitCount` depends only on `orbits` and `numorbits`. -/
theorem OrbitCount.of_eq {st out : Search n} (h : OrbitCount st) (ho : out.orbits = st.orbits)
    (hn : out.numorbits = st.numorbits) : OrbitCount out := by
  unfold OrbitCount at h ⊢
  rw [ho, hn]; exact h

theorem sized_of_bounds {first : Bool} {st : Search n} (h : SearchBounds first st) : Sized st :=
  ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- `SearchBounds false` from its parts. -/
theorem searchBounds_of {st : Search n} (hs : Sized st) (ha : 1 ≤ st.allsamelevel)
    (ho : st.orbits.size = n) (ht : TcRange (n := n) st.firsttc) : SearchBounds false st :=
  ⟨hs.1, fun _ => ha, ho, hs.2.1, hs.2.2.1, hs.2.2.2, ht⟩

/-- `SearchBounds false` carried across steps that keep the fields. -/
theorem SearchBounds.of_keeps {st out : Search n} (hb : SearchBounds false st)
    (hk : Keeps st out) (hs : Sized out) (ho : out.orbits.size = n) : SearchBounds false out :=
  searchBounds_of hs (hk.2.2.1 ▸ hb.2.1 rfl) ho (by rw [hk.2.2.2]; exact hb.2.2.2.2.2.2)

/-! ## The sweep invariant and the off-path steps -/

/-- **The invariant of a sweep's loop**, between children, at the sweep's
node level `level` with fuel `fuel` left for its children. The cursor is
the next vertex to try. -/
def SweepInv (first : Bool) (ctx : Ctx n) (level numcells fuel tc tv1 : Nat)
    (cursor : Option Nat) (cell : VSet n) (st : Search n) : Prop :=
  0 < n ∧ n + 1 ≤ level + 1 + fuel ∧
    (∃ (k : Nat) (G : Colored n k), ctx = { g := rowsOf G } ∧
      SweepPre G ctx 100 first level numcells tc tv1 cursor cell st) ∧
    st.numgenerators + st.numorbits ≤ n ∧ SearchBounds false st ∧ OrbitCount st

/-- **(S0)** An off-path node whose leaf test is `done` (`processnode`
returned no exit, nauty.c:816) enters its sweep with `SweepInv`. -/
theorem SearchInv.sweep_start {ctx : Ctx n} {level numcells fuel : Nat} {st : Search n}
    (h : SearchInv false ctx level numcells (fuel + 1) st) :
    let p := prepareOther ctx 100 level numcells st
    let c := classify ctx level p.1 p.2.2.2.2.2
    (leafExit c.1 level c.2).1 = .done →
    SweepInv false ctx level p.1 fuel p.2.2.1.toNat ((p.2.2.2.1.nextElem none).getD 0)
      (p.2.2.2.1.nextElem none) p.2.2.2.1 (cheapCheck false level (leafExit c.1 level c.2).2) := by
  intro p c hdone
  obtain ⟨hn0, hfuel, ⟨k, G, hctx, hpre⟩, hgens, hb, hoc, -⟩ := h
  simp only [Bool.false_eq_true, ite_false] at hpre
  subst hctx
  have hleaf : c.1 = .internal := (leafExit_done _ _ _).mp hdone
  have hc : c = (.internal, p.2.2.2.2.2) := classify_internal_state hleaf
  have hl : leafExit c.1 level c.2 = (.done, p.2.2.2.2.2) := by rw [hc]; rfl
  rw [hl]
  have hprep := hpre.prepare hn0 (rows_size G) (rows_symm G) (rows_loop G)
  have hsw := hprep.2.2.2.2 hleaf
  have hk : Keeps st (cheapCheck false level p.2.2.2.2.2) :=
    (keeps_prepareOther _ _ _ _ st).trans (keeps_cheap _ _ _)
  have hs : Sized (cheapCheck false level p.2.2.2.2.2) := by
    have h0 := sized_of_bounds hb
    have h1 := (sizedPreserve (n := n) { g := rowsOf G } (n + 2)).visit level numcells st h0
    have h2 := (sizedPreserve (n := n) { g := rowsOf G } (n + 2)).compare level
      (visit { g := rowsOf G } level numcells st).2.1 _ h1
    have h3 := (sizedPreserve (n := n) { g := rowsOf G } (n + 2)).target false level
      (visit { g := rowsOf G } level numcells st).1 _ h2
    exact (sizedPreserve (n := n) { g := rowsOf G } (n + 2)).cheap false level _ h3
  refine ⟨hn0, by omega, ⟨k, G, rfl, hsw⟩, ?_, SearchBounds.of_keeps hb hk hs hsw.stored.orbits.1,
    OrbitCount.of_eq hoc ((orbits_cheap _ _ _).trans (orbits_prepareOther _ _ _ _ _)) hk.2.1⟩
  rw [hk.1, hk.2.1]; exact hgens

/-- **(S1)** Each off-path child call (nauty.c:851, `othernode0`) gets
`SearchInv false`. The child's `CosetOk` is the hypothesis `hco`
(`Gens.lean`). -/
theorem SweepInv.child_inv {first : Bool} {ctx : Ctx n} {level numcells fuel tc tv1 tv : Nat}
    {cell : VSet n} {st : Search n}
    (h : SweepInv first ctx level numcells fuel tc tv1 (some tv) cell st)
    (hco : CosetOk (child first level tc tv st)) :
    SearchInv false ctx (level + 1) (numcells + 1) fuel (child first level tc tv st) := by
  obtain ⟨hn0, hfuel, ⟨k, G, hctx, hsw⟩, hgens, hb, hoc⟩ := h
  subst hctx
  have hk := keeps_child first level tc tv st
  refine ⟨hn0, by omega, ⟨k, G, rfl, ?_⟩, ?_, ?_, OrbitCount.of_eq hoc (child_orbits _ _ _ _ _) hk.2.1,
    fun _ => hco⟩
  · simp only [Bool.false_eq_true, ite_false]
    exact hsw.child hn0 (rows_size G) (rows_symm G)
  · rw [hk.1, hk.2.1]; exact hgens
  · exact SearchBounds.of_keeps hb hk ((sizedPreserve (n := n) { g := rowsOf G } (n + 2)).child first level tc tv st
      (sized_of_bounds hb)) (by rw [child_orbits]; exact hsw.stored.orbits.1)

/-- **(S2)** After an off-path child returns (nauty.c:851-870), the
recovered frame keeps `SweepInv` at the same cursor. The child result's
generator count is the hypothesis `hgens` (`Gens.lean`). -/
theorem SweepInv.restore {first : Bool} {ctx : Ctx n} {level numcells fuel tc tv1 tv : Nat}
    {cell : VSet n} {st : Search n}
    (h : SweepInv first ctx level numcells fuel tc tv1 (some tv) cell st)
    (hgens : let out := (node false ctx (n + 2) 100 fuel (level + 1) (numcells + 1)
        (child first level tc tv st)).2
      out.numgenerators + out.numorbits ≤ n ∧ OrbitCount out) :
    let out := (node false ctx (n + 2) 100 fuel (level + 1) (numcells + 1)
      (child first level tc tv st)).2
    SweepInv first ctx level numcells fuel tc tv1 (some tv) cell
      (Hex.GraphIso.Nauty.recover (n + 2) level { out with fixedpts := out.fixedpts.erase tv }) := by
  intro out
  obtain ⟨hn0, hfuel, ⟨k, G, hctx, hsw⟩, -, hb, -⟩ := h
  subst hctx
  have hnp : NodePre G { g := rowsOf G } 100 (level + 1) (numcells + 1) (child first level tc tv st) :=
    hsw.child hn0 (rows_size G) (rows_symm G)
  have hsafe := node_safe (fuel := fuel) hn0 (rows_size G) (rows_symm G) (rows_loop G) hnp
  have hres := hsw.restore hn0 (rows_size G) (rows_symm G) hsafe
  let left : Search n := { out with fixedpts := out.fixedpts.erase tv }
  have hk : Keeps left (Hex.GraphIso.Nauty.recover (n + 2) level left) := keeps_recover _ _ _
  have hsame : out.allsamelevel = (child first level tc tv st).allsamelevel := node_same ..
  have href : out.reference = (child first level tc tv st).reference := node_reference ..
  have htc : out.firsttc = (child first level tc tv st).firsttc := congrArg (·.2.1) href
  have hkc := keeps_child first level tc tv st
  have hsz : Sized out := node_sized false _ _ _ _ _ _
    ((sizedPreserve (n := n) { g := rowsOf G } (n + 2)).child first level tc tv st (sized_of_bounds hb))
  refine ⟨hn0, hfuel, ⟨k, G, rfl, hres⟩, ?_, ?_, OrbitCount.of_eq hgens.2 (orbits_recover _ _ _) hk.2.1⟩
  · rw [hk.1, hk.2.1]; exact hgens.1
  · refine searchBounds_of (recover_sized _ _ _ (hsz.of hsz.1 rfl rfl rfl)) ?_
      hres.stored.orbits.1 ?_
    · rw [hk.2.2.1]; change 1 ≤ out.allsamelevel; rw [hsame, hkc.2.2.1]; exact hb.2.1 rfl
    · rw [hk.2.2.2]; change TcRange out.firsttc; rw [htc, hkc.2.2.2]; exact hb.2.2.2.2.2.2

/-- **(S3)** Advancing the cursor, over the same cell or a pruned subset of
it (nauty.c's `nextelement` after `shortprune` / `longprune`). -/
theorem SweepInv.next {first : Bool} {ctx : Ctx n} {level numcells fuel tc tv1 tv : Nat}
    {cell smaller : VSet n} {st : Search n}
    (h : SweepInv first ctx level numcells fuel tc tv1 (some tv) cell st)
    (hsub : ∀ v, smaller.mem v = true → cell.mem v = true) :
    SweepInv first ctx level numcells fuel tc tv1 (smaller.nextElem (some tv)) smaller st := by
  obtain ⟨hn0, hfuel, ⟨k, G, hctx, hsw⟩, hgens, hb, hoc⟩ := h
  exact ⟨hn0, hfuel, ⟨k, G, hctx, hsw.next hsub⟩, hgens, hb, hoc⟩

theorem shortprune_sub (cell : VSet n) (st : Search n) :
    ∀ v, (shortprune cell st).mem v = true → cell.mem v = true :=
  fun _ hv => shortprune_subset hv

theorem longprune_sub (cell fixedpts : VSet n) (autos : Array (VSet n × VSet n)) :
    ∀ v, (longprune cell fixedpts autos).mem v = true → cell.mem v = true :=
  fun _ hv => longprune_subset hv

/-! ## The first path -/

/-- The first-path preparation keeps the generator count. -/
theorem prepareFirst_gens (ctx : Ctx n) (tcLevel level numcells : Nat) (st : Search n) :
    (Generic.prepareFirst ctx tcLevel level numcells st).2.2.2.2.numgenerators = st.numgenerators ∧
      (Generic.prepareFirst ctx tcLevel level numcells st).2.2.2.2.numorbits = st.numorbits := by
  unfold Generic.prepareFirst
  dsimp only [policy, Generic.Policy.visit, Generic.Policy.chooseTarget, Generic.Policy.recordFirst]
  rw [chooseFirst_fields]
  exact ⟨rfl, rfl⟩

theorem prepareFirst_sized (ctx : Ctx n) (level numcells : Nat) (st : Search n) (h : Sized st) :
    Sized (Generic.prepareFirst ctx 100 level numcells st).2.2.2.2 := by
  have h1 := (sizedPreserve (n := n) ctx (n + 2)).visit level numcells st h
  have h2 := (sizedPreserve (n := n) ctx (n + 2)).record level
    (visit ctx level numcells st).2.1 _ h1
  exact (sizedPreserve (n := n) ctx (n + 2)).target true level
    (visit ctx level numcells st).1 _ h2

/-- **(F1)** The first path's first child (nauty.c:732, `firstpathnode0`)
gets `SearchInv true`. -/
theorem SearchInv.first_child {ctx : Ctx n} {level numcells fuel tv : Nat} {st : Search n}
    (h : SearchInv true ctx level numcells (fuel + 1) st) :
    let r := Generic.prepareFirst ctx 100 level numcells st
    r.2.2.1.nextElem none = some tv →
    SearchInv true ctx (level + 1) (r.1 + 1) fuel
      (child true level r.2.1.toNat tv (cheapCheck true level r.2.2.2.2)) := by
  intro r htv
  obtain ⟨hn0, hfuel, ⟨k, G, hctx, hpre⟩, hgens, hb, hoc, -⟩ := h
  simp only [↓reduceIte] at hpre
  obtain ⟨hpre, horb⟩ := hpre
  subst hctx
  have hfp := hpre.child (tcLevel := 100) hn0 (rows_symm G) htv (rows_size G) (rows_loop G)
  let ready := cheapCheck true level r.2.2.2.2
  have hkc := keeps_cheap true level r.2.2.2.2
  have hkch := keeps_child true level r.2.1.toNat tv ready
  have hg := prepareFirst_gens { g := rowsOf G } 100 level numcells st
  have horbits : (child true level r.2.1.toNat tv ready).orbits = st.orbits := by
    rw [child_orbits]
    change (cheapCheck true level r.2.2.2.2).orbits = st.orbits
    have : (cheapCheck true level r.2.2.2.2).orbits = r.2.2.2.2.orbits := by
      unfold cheapCheck; split <;> rfl
    rw [this]; exact prepareFirst_orbits _ _ _ _ _
  have htc : (child true level r.2.1.toNat tv ready).firsttc = st.firsttc.set! level r.2.1 := by
    rw [hkch.2.2.2, hkc.2.2.2]
    exact (prepareFirst_fields _ _ _ _ _).2.2
  have hs : Sized (child true level r.2.1.toNat tv ready) :=
    (sizedPreserve (n := n) { g := rowsOf G } (n + 2)).child true level _ tv _
      ((sizedPreserve (n := n) { g := rowsOf G } (n + 2)).cheap true level _
        (prepareFirst_sized _ level numcells st (sized_of_bounds hb)))
  refine ⟨hn0, by omega, ⟨k, G, rfl, ?_⟩, ?_, ?_,
    OrbitCount.of_eq hoc horbits (by rw [hkch.2.1, hkc.2.1, hg.2]), fun hf => Bool.noConfusion hf⟩
  · simp only [↓reduceIte]
    refine ⟨hfp, fun v hv => ?_⟩
    rw [horbits]; exact horb v hv
  · rw [hkch.1, hkch.2.1, hkc.1, hkc.2.1, hg.1, hg.2]; exact hgens
  · unfold SearchBounds
    refine ⟨hs.1, fun hf => Bool.noConfusion hf, ?_, hs.2.1, hs.2.2.1, hs.2.2.2, ?_⟩
    · rw [horbits]; exact hb.2.2.1
    rw [htc]
    exact TcRange.set hb.2.2.2.2.2.2 (prepareFirst_tc hn0 hpre.positive hpre.partition)

theorem firstterminal_firsttc (level : Nat) (st : Search n) :
    (firstterminal level st).firsttc = st.firsttc.set! (level + 1) (-1) := rfl

/-- **(F2)** After the first path's first child returns (nauty.c:733-750),
its sweep continues off the path: `SweepInv true` at the next vertex of the
target cell or of its short-pruned subset. The first child's generator
count is the hypothesis `hgens` (`Gens.lean`). -/
theorem SearchInv.first_sibling {ctx : Ctx n} {level numcells fuel tv : Nat} {st : Search n}
    (h : SearchInv true ctx level numcells (fuel + 1) st) :
    let r := Generic.prepareFirst ctx 100 level numcells st
    let out := (node true ctx (n + 2) 100 fuel (level + 1) (r.1 + 1)
      (child true level r.2.1.toNat tv (cheapCheck true level r.2.2.2.2))).2
    let left : Search n := { afterChildFirst level tv out with fixedpts := out.fixedpts.erase tv }
    r.1 ≠ n → r.2.2.1.nextElem none = some tv →
    out.numgenerators + out.numorbits ≤ n ∧ OrbitCount out →
    ∀ smaller : VSet n, (∀ v, smaller.mem v = true → r.2.2.1.mem v = true) →
    SweepInv true ctx level r.1 fuel r.2.1.toNat tv (smaller.nextElem (some tv)) smaller
      (Hex.GraphIso.Nauty.recover (n + 2) level left) := by
  intro r out left hopen htv hgens smaller hsub
  have hc := SearchInv.first_child h htv
  obtain ⟨hn0, hfuel, ⟨k, G, hctx, hpre⟩, -, hb, -, -⟩ := h
  simp only [↓reduceIte] at hpre
  obtain ⟨hpre, horb⟩ := hpre
  subst hctx
  obtain ⟨-, hcfuel, ⟨k', G', hctx', hcpre⟩, -, hcb, -, -⟩ := hc
  simp only [↓reduceIte] at hcpre
  obtain ⟨-, hcorb⟩ := hcpre
  have hfp := hpre.child (tcLevel := 100) hn0 (rows_symm G) htv (rows_size G) (rows_loop G)
  obtain ⟨last, leaf, hpath⟩ := firstPath_exists (tcLevel := 100) hn0 (by omega) hfp.partition hcorb hcfuel
  have hchild := firstPath_safe hn0 (rows_size G) (rows_symm G) (rows_loop G) hpath hfp
  have hmem : r.2.2.1.mem tv = true := VSet.nextElem_mem htv
  have horbit : (cheapCheck true level r.2.2.2.2).orbits[tv]! = tv := by
    have := hcorb tv (VSet.mem_lt hmem)
    rw [child_orbits] at this; exact this
  have hready := firstChild_ready hpre hn0 (rows_symm G) hopen htv horbit hpath hchild
    (rows_size G) (rows_loop G)
  have hsw : SweepPre G { g := rowsOf G } 100 true level r.1 r.2.1.toNat tv
      (smaller.nextElem (some tv)) smaller (Hex.GraphIso.Nauty.recover (n + 2) level left) := by
    refine ⟨?_, hready.positive, hready.partition, hready.target.subset hsub,
      (fun _ hv => VSet.nextElem_mem hv), hready.stored, hready.ancestor, hready.canonAncestor,
      hready.history, hready.recorded, hready.equitable, hready.boundary, hready.cheapBound,
      hready.path, hready.small⟩
    intro _ v hv
    have hn := (VSet.nextElem_eq_some_iff.mp hv).2.1
    change tv + 1 ≤ v at hn
    omega
  have hk : Keeps left (Hex.GraphIso.Nauty.recover (n + 2) level left) := keeps_recover _ _ _
  have hsz : Sized out := node_sized true _ _ _ _ _ _ (sized_of_bounds hcb)
  have hfloor := (firstPath_floor (inf := n + 2) hpath).1
  have href := firstPath_reference (inf := n + 2) hpath
  have htc : out.firsttc = leaf.firsttc.set! (last + 1) (-1) := congrArg (·.2.1) href
  have hleaf := firstPath_tcRange hpath hn0 (by omega) hfp.partition hcb.2.2.2.2.2.2
  refine ⟨hn0, by omega, ⟨k, G, rfl, hsw⟩, ?_, ?_, OrbitCount.of_eq hgens.2 (orbits_recover _ _ _) hk.2.1⟩
  · rw [hk.1, hk.2.1]; exact hgens.1
  · refine searchBounds_of (recover_sized _ _ _ (hsz.of hsz.1 rfl rfl rfl)) ?_
      hsw.stored.orbits.1 ?_
    · rw [hk.2.2.1]; exact Nat.le_trans (Nat.le_add_left 1 level) hfloor
    · rw [hk.2.2.2]; change TcRange out.firsttc; rw [htc]
      exact TcRange.set hleaf (by omega)

end LvccNautyProofs.Search

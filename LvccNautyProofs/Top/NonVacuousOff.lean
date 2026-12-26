/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Top.NonVacuousPath
import LvccNautyProofs.Top.NonVacuousGen

/-!
# The off-path witnesses at `nV = 65`

The preconditions of `NodeSpec false` (`nodePre_off`) and of
`ProcessnodeSpec` (`processnodePre_off`) hold, in the memory `memG` of
`NonVacuousGen`, at an off-path node call of the 65-vertex path `G`: the
child at level `L + 1` (after the first leaf) of the level `L` whose first
child is the first leaf. The root's refinement is not discrete
(`root_open`, by the reversal automorphism), so `NonVacuousPath.offWit_path`
applies along the first path (`root_offWit`).

`L` is existential: the lemmas do not compute it. `#eval` gives `L = 1`
(the first leaf at level 2, as `NonVacuous.G`'s docstring says), but that
is not proved here.

`FirstterminalSpec`'s precondition holds at level 1 in `memG`, its ghost
`Defined` holding the codes and `firsttc` on `[1, 2)`
(`firstterminalPre_one`).
-/

namespace LvccNautyProofs.Top.NonVacuousOff

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems TrackerTheorems.NautyCanonIO
open Hex Hex.GraphIso Hex.GraphIso.Nauty LvccNautyProofs LvccNautyProofs.Spec LvccNautyProofs.Search
  LvccNautyProofs.Top LvccNautyProofs.Top.NonVacuous LvccNautyProofs.Top.NonVacuousGen LvccNautyProofs.Top.NonVacuousSearch LvccNautyProofs.Top.NonVacuousSmall
  LvccNautyProofs.Top.NonVacuousPath

/-! ## The root's refinement is not discrete -/

/-- The reversal `v ↦ 64 - v`. -/
def reflF (i : Fin nV) : Fin nV := ⟨nV - 1 - i.val, by omega⟩

/-- The reversal, a permutation. -/
def refl : Perm nV := Perm.ofFn reflF (fun i j h => by
    simp only [reflF, Fin.mk.injEq] at h; exact Fin.ext (by omega))
  (fun i => ⟨reflF i, by apply Fin.ext; simp only [reflF]; have := i.isLt; omega⟩)

/-- **The reversal is an automorphism** of the path. -/
theorem refl_iso : IsIso Gc Gc refl := by
  refine (Hex.Graph.isIso_singleColor_iff _ _ refl nV_pos).2 fun i j => ?_
  obtain ⟨i, hi⟩ := i; obtain ⟨j, hj⟩ := j
  simp only [refl, Perm.get_ofFn, reflF, adj_toHex, G]
  have hn : nV = 65 := rfl
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq]
  omega

/-- **The root's refinement is not discrete**: the reversal stabilizes the
refined cells (`cellStab_refine`), and on a discrete partition it would fix
every vertex, but it moves `0`. -/
theorem root_open : (Generic.prepareFirst ctx 100 1 1 st).1 ≠ nV := by
  intro hd
  have hfp := firstPre_root
  have hok := (prepareFirst_ok (ctx := ctx) (tcLevel := 100) nV_pos (Nat.le_refl 1) hfp.partition).1
  have hfl := prepareFirst_fields ctx 100 1 1 st
  let γ := renamingArray (renamingOf refl)
  have hstab0 := Generation.initial_stab refl_iso nV_pos
  rw [initialPartition_Gc] at hstab0
  have hstab : CellStab st.ptn 1 st.lab γ := hstab0
  have hR := cellStab_refine (ctx := ctx) (active := st.active) (numcells := 1) hstab (size_rowsOf _)
    (checkAutom_renaming (ctx := ctx) _ (rowsMap_of_isIso refl_iso)) hfp.partition.labSize
    (labOk_of_reach hfp.partition.labSize hfp.partition.reach) hfp.partition.ptnSize
    (searchOk_end nV_pos hfp.partition (Nat.le_refl 1)) (by
      intro v hv
      left
      have hvn : v < nV := VSet.mem_lt hv
      revert hv
      revert v
      decide +kernel)
  replace hR : CellStab (Generic.prepareFirst ctx 100 1 1 st).2.2.2.2.ptn 1
      (Generic.prepareFirst ctx 100 1 1 st).2.2.2.2.lab γ := by
    rw [hfl.1, hfl.2.1]; exact hR
  clear hfl
  generalize hR' : (Generic.prepareFirst ctx 100 1 1 st).2.2.2.2 = R at hR hok
  rw [hd] at hok
  have hall : ∀ q, q < nV → R.ptn[q]! ≤ 1 := by
    have hc := hok.count
    unfold bcount at hc
    have := List.countP_eq_length.1 hc.symm
    intro q hq
    simpa using this q (List.mem_range.2 hq)
  have hfix : ∀ a, a < nV → R.lab[a]! = γ[R.lab[a]!]! := by
    intro a ha
    have hc : IsCell R.ptn 1 a 1 := ⟨Nat.one_pos, by
        rcases Nat.eq_zero_or_pos a with h | h
        · exact .inl h
        · exact .inr (hall (a - 1) (by omega)), fun i h1 h2 => by omega, by simpa using hall a ha⟩
    have := cellsPerm_singleton hR hc
    refine this.trans ?_
    have has : a < R.lab.size := by rw [hok.labSize]; exact ha
    rw [getElem!_pos (R.lab.map fun w => γ[w]!) a (by simpa using has), Array.getElem_map,
      getElem!_pos R.lab a has]
  have hperm := isPerm_of_cellsReach hok.labSize nV_pos hok.reach
  have h0 : 0 ∈ R.lab.toList := hperm.symm.subset (List.mem_range.2 nV_pos)
  obtain ⟨a, ha, he⟩ := List.getElem_of_mem h0
  have ha' : a < nV := by simpa [hok.labSize] using ha
  have := hfix a ha'
  have he' : R.lab[a]! = 0 := by
    rw [getElem!_pos R.lab a (by simpa [hok.labSize] using ha')]; simpa using he
  rw [he', renamingArray_get _ nV_pos, renamingOf_lt refl nV_pos] at this
  simp [refl, reflF] at this

/-! ## The off-path witness -/

/-- **An off-path witness exists**, at some level `L + 1`: along the first
path from the root (`firstPath_exists`), whose refinement is not discrete
(`root_open`), to the level whose first child is the first leaf
(`offWit_path`). -/
theorem root_offWit : ∃ lv nc f st₀, OffWit ctx lv nc f st₀ (Defined.leafAt (lv + 1)) := by
  have hinv : SearchInv true ctx 1 1 (nV + 2) st :=
    ⟨by decide, by decide, ⟨1, Gc, rfl, firstPre_root, orbits_root⟩, by decide +kernel,
      bounds_root, orbitCount_root, fun h => nomatch h⟩
  have hdinv : DefinedInv true ctx 1 ({} : Defined) st :=
    ⟨rfl, rfl, rfl, [], rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => nomatch h⟩
  obtain ⟨last, leaf, hpath⟩ := firstPath_exists (ctx := ctx) (tcLevel := 100) nV_pos (Nat.le_refl 1)
    firstPre_root.partition orbits_root (fuel := nV + 2) (by decide)
  obtain ⟨lv, nc, f, st₀, d₀, hw⟩ := offWit_path hpath hinv hdinv (small_initial nV_pos _ _) root_open
  exact ⟨lv, nc, f, st₀, hw.dfn ▸ hw⟩

/-- **The bounds `memG` needs**, of an off-path node call's state. -/
theorem fits_of {k level numcells : Nat} {G' : Colored nV k} {T : Search nV} {d : Defined}
    (hb : SearchBounds false T) (hg : T.numgenerators + T.numorbits ≤ nV)
    (hok : SearchOk G' level numcells T) (hrun : RunInv G' ctx T) (hs : Small T)
    (hd : d.firstcode ≤ nV + 2 ∧ d.canoncode ≤ nV + 2 ∧ d.firsttc ≤ nV + 2) :
    NonVacuousGen.Fits T d := by
  have hdesc := Orbit.Descending.ofSound hrun.orbits
  have hsent : codeSentinel < 2 ^ 15 := by decide
  have h31 : nV + 2 < 2 ^ 31 := by decide
  obtain ⟨-, -, hos, hfs, hcs, hts, htv⟩ := hb
  refine ⟨⟨hok.labSize, fun i hi => Nat.lt_trans (cellsReach_lt hok.reach i hi) (by decide)⟩, hok.ptnSize,
    ⟨hos, fun i hi => Nat.lt_of_le_of_lt (hdesc.2 i hi) (by omega)⟩, ⟨hs.canong, hs.samerows⟩,
    ⟨hfs, hd.1, fun i _ => Nat.lt_of_le_of_lt (hs.firstcode i) hsent⟩,
    ⟨hcs, hd.2.1, fun i _ => Nat.lt_of_le_of_lt (hs.canoncode i) hsent⟩,
    ⟨hts, hd.2.2, fun i hi => ?_⟩,
    fun _ => ⟨hs.firstlabSize, fun i hi => Nat.lt_trans (hs.firstlab i hi) (by decide)⟩,
    fun _ => ⟨hs.canonlabSize, fun i hi => Nat.lt_trans (hs.canonlab i hi) (by decide)⟩,
    ⟨hs.wsCap, hs.autos⟩, ?_, ?_⟩
  · have := htv i hi; have hn : (nV : Int) = 65 := rfl; omega
  · have := hs.compLo; have := hs.compHi; have := hs.eqlevFirst; have := hs.eqlevLo; have := hs.eqlevHi
    have := hs.gcaFirst; have := hs.gcaCanon; have := hs.canonlevel; have := hs.noncheaplevel
    have := hs.allsamelevel; have := hs.cosetindex; have := hs.stabvertex; have := hs.samerows
    have hn : nV = 65 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have := hs.maxlevel; have hn : nV = 65 := rfl
    refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **The bounds `memG` needs**, at an off-path witness. -/
theorem fits_offWit {lv nc f : Nat} {T : Search nV} (hw : OffWit ctx lv nc f T (Defined.leafAt (lv + 1))) :
    Fits T (Defined.leafAt (lv + 1)) := by
  obtain ⟨-, -, ⟨k, G', -, hpre⟩, hg, hb, -, -⟩ := hw.inv
  have hl := hw.level
  have hn : nV = 65 := rfl
  exact fits_of (k := k) (G' := G') hb hg hpre.partition hpre.stored hw.small
    ⟨by simp only [Defined.leafAt]; omega, by simp only [Defined.leafAt]; omega,
      by simp only [Defined.leafAt]; omega⟩

/-- `offMid` is `prepareOther`'s count and state. -/
theorem offMid_eq (level numcells : Nat) (T : Search nV) :
    offMid ctx level numcells T = ((prepareOther ctx 100 level numcells T).1,
      (prepareOther ctx 100 level numcells T).2.2.2.2.2) := rfl

/-- **The state `processnode` is called in keeps the bounds `memG` needs**,
after an off-path witness's `visit`, comparison and target choice. -/
theorem fits_offMid {lv nc f : Nat} {T : Search nV} (hw : OffWit ctx lv nc f T (Defined.leafAt (lv + 1))) :
    Fits (offMid ctx (lv + 1) nc T).2 (Defined.leafAt (lv + 1)) := by
  obtain ⟨-, -, ⟨k, G', hctx, hpre⟩, hg, hb, -, -⟩ := hw.inv
  have hl := hw.level
  have hn : nV = 65 := rfl
  have hgsz : ctx.g.size = nV := by rw [hctx]; exact rows_size G'
  have hsymm : ∀ u v, u < nV → v < nV → (ctx.g[u]!).mem v = (ctx.g[v]!).mem u := by
    rw [hctx]; exact rows_symm G'
  have hloop : ∀ v, v < nV → (ctx.g[v]!).mem v = false := by rw [hctx]; exact rows_loop G'
  have hprep := hpre.prepare nV_pos hgsz hsymm hloop
  rw [offMid_eq]
  have hk := keeps_prepareOther ctx 100 (lv + 1) nc T
  have hs : Sized (prepareOther ctx 100 (lv + 1) nc T).2.2.2.2.2 := by
    have h1 := (sizedPreserve (n := nV) ctx (nV + 2)).visit (lv + 1) nc T (sized_of_bounds hb)
    have h2 := (sizedPreserve (n := nV) ctx (nV + 2)).compare (lv + 1)
      (visit ctx (lv + 1) nc T).2.1 _ h1
    exact (sizedPreserve (n := nV) ctx (nV + 2)).target false (lv + 1)
      (visit ctx (lv + 1) nc T).1 _ h2
  have hsm : Small (prepareOther ctx 100 (lv + 1) nc T).2.2.2.2.2 := by
    have h1 := hw.small.visit ctx (lv + 1) nc
    have h2 := h1.compareCodes (level := lv + 1) (code := (visit ctx (lv + 1) nc T).2.1) (by omega)
      (Nat.le_of_lt (refine_longcode_lt ctx (lv + 1) T.lab T.ptn T.active nc))
    exact h2.chooseTarget false ctx (lv + 1) _ (by omega)
  exact fits_of (G' := G') (SearchBounds.of_keeps hb hk hs hprep.2.1.orbits.1) (by rw [hk.1, hk.2.1]; exact hg)
    hprep.1 hprep.2.1 hsm
    ⟨by simp only [Defined.leafAt]; omega, by simp only [Defined.leafAt]; omega,
      by simp only [Defined.leafAt]; omega⟩

/-- `midDefined` leaves the first leaf's `Defined` alone: 787's window
starts at `canoncode = level + 2`, past `level`. -/
theorem midDefined_leafAt (level : Nat) (T : Search nV) :
    midDefined level (Defined.leafAt level) T = Defined.leafAt level := by
  unfold midDefined Defined.canonWrite
  have h : ¬ level = (Defined.leafAt level).canoncode := by simp only [Defined.leafAt]; omega
  simp only [h, ite_false, ite_self]

variable {L : Linked} (S : NautyLink L)

/-- **`NodeSpec false`'s whole precondition holds** at an off-path node: the
child at level `lv + 1` whose first-path sibling is the first leaf, in the
memory `memG` with the `tcnode` chain of `lv` nodes and the first leaf's
`Defined`. `lv` is existential (`root_offWit`): `#eval` gives `lv = 1`,
the first leaf at level 2, but that is not proved. -/
theorem nodePre_off : ∃ lv nc f : Nat, ∃ T : Search nV,
    let H := HG lv S (Defined.leafAt (lv + 1))
    let args := [pb H.lab, pb H.ptn, iv ((lv + 1 : Nat) : Int), iv (nc : Int),
      .ptr (.blk (parentNode S H (lv + 1)) 0 .whole)]
    MemOK (memG T lv S) ∧ AllTables S (memG T lv S) ∧
      (AllTables S (memG T lv S) ∧
        ArgsAre (memG T lv S) args [pb H.lab, pb H.ptn, iv ((lv + 1 : Nat) : Int), iv (nc : Int),
          .ptr (.blk (parentNode S H (lv + 1)) 0 .whole)] ∧
        nV ≤ nMax ∧ inf = nV + 2 ∧ 1 ≤ lv + 1 ∧ lv + 1 ≤ nV ∧ lv + 1 - 1 ≤ H.tcells.length ∧
        NautyState S (memG T lv S) H inf ctx T ∧
        HeapApart S H ∧ DynApart S nV Dyns.none H ∧ IntAt (memG T lv S) (S.blk uNauty "needshortprune") 0 0 ∧
        SearchInv false ctx (lv + 1) nc f T ∧ DefinedInv false ctx (lv + 1) H.dfn T ∧
        H.dfn.mults + (lv + 1) ≤ nV ∧ (false = true → H.dfn.mults = 0) ∧
        (node false ctx inf 100 f (lv + 1) nc T).1 ≠ .fuel) ∧
      DynsAt S (memG T lv S) nV Dyns.none ∧ DynsReady nV Dyns.none ∧
      Writes S (memG T lv S) (dynBlocks S nV Dyns.none) := by
  obtain ⟨lv, nc, f, T, hw⟩ := root_offWit
  have hl := hw.level
  have hn : nV = 65 := rfl
  refine ⟨lv, nc, f, T, NonVacuousGen.memOK T S (by omega), allTablesG T lv S,
    ⟨allTablesG T lv S, ⟨argIs_pb _ _, argIs_pb _ _, rfl, rfl, argIs_pb _ _, trivial⟩, by decide, rfl,
      by omega, hl.2, by simp [HG], nautyStateG T lv S (fits_offWit hw), heapApartG lv S _,
      dynApartG lv S _, needshortpruneG T lv S, hw.inv, hw.dinv,
      by simp only [HG, Defined.leafAt]; omega, (fun h => nomatch h), hw.noFuel⟩,
    dynsAtG T lv S, dynsReady, writes_dynG T lv S⟩

/-- **`ProcessnodeSpec`'s whole precondition holds**, in the state
`offMid` of the off-path witness of `nodePre_off` (the same level
`lv + 1`, `lv` existential: `#eval` gives `lv = 1`, not proved), in the
memory `memG` of that state with the first leaf's `Defined`. -/
theorem processnodePre_off : ∃ lv numcells : Nat, ∃ st' : Search nV,
    let H := HG lv S (Defined.leafAt (lv + 1))
    let args := [pb H.lab, pb H.ptn, iv ((lv + 1 : Nat) : Int), iv (numcells : Int)]
    MemOK (memG st' lv S) ∧
      (AllTables S (memG st' lv S) ∧
        (AllTables S (memG st' lv S) ∧
          ArgsAre (memG st' lv S) args [pb H.lab, pb H.ptn, iv ((lv + 1 : Nat) : Int), iv (numcells : Int)] ∧
          nV ≤ nMax ∧ inf = nV + 2 ∧
          NautyState S (memG st' lv S) H inf ctx st' ∧ HeapApart S H ∧ DynApart S nV Dyns.none H ∧
          IntAt (memG st' lv S) (S.blk uNauty "needshortprune") 0 0 ∧
          ∃ nc₀ fuel st₀, ∃ d₀ : Defined, SearchInv false ctx (lv + 1) nc₀ fuel st₀ ∧
            DefinedInv false ctx (lv + 1) d₀ st₀ ∧ offMid ctx (lv + 1) nc₀ st₀ = (numcells, st') ∧
            H.dfn = midDefined (lv + 1) d₀ st') ∧
        DynsAt S (memG st' lv S) nV Dyns.none ∧ DynsReady nV Dyns.none ∧
        Writes S (memG st' lv S) (dynBlocks S nV Dyns.none)) := by
  obtain ⟨lv, nc, f, T, hw⟩ := root_offWit
  have hl := hw.level
  have hn : nV = 65 := rfl
  refine ⟨lv, (offMid ctx (lv + 1) nc T).1, (offMid ctx (lv + 1) nc T).2,
    NonVacuousGen.memOK _ S (by omega), allTablesG _ lv S,
    ⟨allTablesG _ lv S, ⟨argIs_pb _ _, argIs_pb _ _, rfl, rfl, trivial⟩, by decide, rfl,
      nautyStateG _ lv S (fits_offMid hw), heapApartG lv S _, dynApartG lv S _, needshortpruneG _ lv S,
      nc, f, T, _, hw.inv, hw.dinv, rfl, (midDefined_leafAt _ _).symm⟩,
    dynsAtG _ lv S, dynsReady, writes_dynG _ lv S⟩

/-! ## `firstterminal` at level 1 -/

/-- The ghost `Defined` of a first-path call at level 1: codes and
`firsttc` written on `[1, 2)`, no leaf, no `MULTIPLY`. -/
def dOne : Defined := { firstcode := 2, firsttc := 2 }

theorem fits_one : Fits st dOne := by
  refine ⟨⟨by decide, by decide +kernel⟩, by decide, ⟨by decide, by decide +kernel⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide, by decide +kernel⟩, ⟨by decide, by decide, by decide +kernel⟩,
    ⟨by decide, by decide, by decide +kernel⟩, (fun h => nomatch h), (fun h => nomatch h), ⟨rfl, by decide⟩,
    by decide, by decide⟩

/-- **`FirstterminalSpec`'s precondition holds** at level 1, in the memory
`memG` (no `tcnode` chain at level 1) of the root state `st`, its ghost
`Defined` holding the codes and `firsttc` on `[1, 2)` (`dOne`); the
scratch arrays unallocated. It replaces `NonVacuousSearch`'s interim
level-0 witness. -/
theorem firstterminalPre_one :
    let H := HG 0 S dOne
    let args := [pb H.lab, iv 1]
    MemOK (memG st 0 S) ∧
      (AllTables S (memG st 0 S) ∧
        (AllTables S (memG st 0 S) ∧ ArgsAre (memG st 0 S) args [pb H.lab, iv 1] ∧ nV ≤ nMax ∧ inf = nV + 2 ∧
          1 ≤ nV ∧ st.lab.size = nV ∧ st.firstlab.size = nV ∧ st.canonlab.size = nV ∧
          st.firstcode.size = nV + 2 ∧ st.canoncode.size = nV + 2 ∧ nV < st.firsttc.size ∧
          H.dfn.leaf = false ∧ H.dfn.firstcode = 1 + 1 ∧ H.dfn.firsttc = 1 + 1 ∧ H.dfn.mults = 0 ∧
          NautyState S (memG st 0 S) H inf ctx st ∧ HeapApart S H ∧ DynApart S nV Dyns.none H) ∧
        DynsAt S (memG st 0 S) nV Dyns.none ∧ DynsReady nV Dyns.none ∧
        Writes S (memG st 0 S) (dynBlocks S nV Dyns.none)) :=
  ⟨NonVacuousGen.memOK st S (by decide), allTablesG st 0 S,
    ⟨allTablesG st 0 S, ⟨argIs_pb _ _, rfl, trivial⟩, by decide, rfl, by decide,
      by simp [st, initial], by simp [st, initial], by simp [st, initial], by simp [st, initial],
      by simp [st, initial], by simp [st, initial], rfl, rfl, rfl, rfl,
      nautyStateG st 0 S fits_one, heapApartG 0 S _, dynApartG 0 S _⟩,
    dynsAtG st 0 S, dynsReady, writes_dynG st 0 S⟩

/-! The theorems use only the standard axioms. -/

/-- info: 'LvccNautyProofs.Top.NonVacuousOff.root_offWit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms root_offWit
/-- info: 'LvccNautyProofs.Top.NonVacuousOff.nodePre_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nodePre_off
/-- info: 'LvccNautyProofs.Top.NonVacuousOff.processnodePre_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms processnodePre_off
/-- info: 'LvccNautyProofs.Top.NonVacuousOff.firstterminalPre_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms firstterminalPre_one

end LvccNautyProofs.Top.NonVacuousOff

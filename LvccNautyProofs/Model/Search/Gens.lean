/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Search.Chain
import HexGraphIso.Nauty.Invariant.OrbitComplete
import HexGraphIso.Nauty.Policy.Emission
import HexGraphIso.Nauty.Policy.Reference.Return
import HexGraphIso.Nauty.Policy.Canon.Scatter
import HexGraphIso.Nauty.Policy.Orbits
import HexGraphIso.Nauty.Policy.Coset
import HexGraphIso.Nauty.Policy.Scratch
import HexGraphIso.Nauty.Policy.Partition
import HexGraphIso.Nauty.Invariant.Singleton
import HexGraphIso.Nauty.Policy.Max.First

/-!
# The generator count: `numgenerators + numorbits ≤ n`

nauty's `stats->numgenerators` is an `int`, incremented at nauty.c:989
(code 1, `autoFirst`) and nauty.c:1008 (code 2, `autoCanon`, only when the
orbit count changed). Every generator merges at least two orbits, so
`numgenerators + numorbits` never exceeds `n`.

## The orbit count

`orbjoin` returns the number of roots of its flat result
(`Orbit.count_orbjoin`). Its roots are a subset of the input's roots
(`orbjoin_root`), so the count never rises (`orbjoin_count_le`). If the map
joins two distinct roots of a flat input, the count falls
(`orbjoin_count_lt`).

## The search

An `autoFirst` leaf joins `stabvertex` with `cosetindex`, two distinct roots,
so its increment is paid for (`leaf_gens`). `CosetOk` carries the position
argument: `firstlab[p] = stabvertex` and `lab[p] = cosetindex` at a singleton
of level `gcaFirst + 1`, and `cosetindex` stays a root until the search
returns to `gcaFirst` or above (`NPost`, `SPost`).

* `node_false_post`: an off-path node keeps the count, `OrbitCount`, the
  coset fields and, unless it returns to `gcaFirst` or above, the coset's root.
* `sweep_first_post`, `SearchInv.first_co`: the first-path sweep after its
  first child, whose siblings are all off the path.
* `node_true_post`, `node_gens`: every node call keeps the count.
* `SweepInv.child_search`, `SweepInv.restore_gens`,
  `SearchInv.first_sibling_gens`: the Chain step lemmas with the coset and
  count hypotheses discharged, for the C proofs.
-/

set_option linter.deprecated false

namespace LvccNautyProofs.Search

open Hex.GraphIso Hex.GraphIso.Nauty LvccNautyProofs.Spec

variable {n : Nat}

/-- The number of roots of an orbit array. -/
def roots (o : Array Nat) (n : Nat) : Nat := (List.range n).countP (fun i => o[i]! == i)

theorem countP_le_of_imp {α : Type} {p q : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) → l.countP p ≤ l.countP q
  | [], _ => by simp
  | x :: l, h => by
    have ih := countP_le_of_imp l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.countP_cons]
    have hx := h x List.mem_cons_self
    split <;> split <;> simp_all <;> omega

theorem countP_lt_of_imp {α : Type} {p q : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) →
      (∃ x ∈ l, q x = true ∧ p x = false) → l.countP p < l.countP q
  | [], _, ⟨_, hx, _⟩ => by simp at hx
  | x :: l, h, ⟨y, hy, hqy, hpy⟩ => by
    have hle := countP_le_of_imp l (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.countP_cons]
    have hx := h x List.mem_cons_self
    rcases List.mem_cons.mp hy with rfl | hy
    · simp only [hqy, hpy, Bool.false_eq_true, ↓reduceIte]; omega
    · have ih := countP_lt_of_imp l (fun z hz => h z (List.mem_cons_of_mem _ hz)) ⟨y, hy, hqy, hpy⟩
      split <;> split <;> simp_all <;> omega

/-- A root of the joined array was a root before. -/
theorem orbjoin_root {o map : Array Nat} (hd : Orbit.Descending o n)
    (hm : ∀ i, i < n → map[i]! < n) {v : Nat} (hv : v < n)
    (hr : (orbjoin o map n).1[v]! = v) : o[v]! = v := by
  have hs := (Orbit.stable_orbjoin hd hm (f := fun v => (orbjoin o map n).1[v]!)
    (Orbit.flat_orbjoin hd hm)).1 v hv
  have hout := (hd.orbjoin hm).2 (o[v]!) (Nat.lt_of_le_of_lt (hd.2 v hv) hv)
  have := hd.2 v hv
  dsimp only at hs
  omega

theorem orbjoin_count_le {o map : Array Nat} (hd : Orbit.Descending o n)
    (hm : ∀ i, i < n → map[i]! < n) : (orbjoin o map n).2 ≤ roots o n := by
  rw [Orbit.count_orbjoin hd hm]
  apply countP_le_of_imp
  intro v hv h
  simp only [beq_iff_eq] at h ⊢
  exact orbjoin_root hd hm (List.mem_range.mp hv) h

/-- Joining two distinct roots of a flat array lowers the count. -/
theorem orbjoin_count_lt {o map : Array Nat} (hd : Orbit.Descending o n) (hf : Orbit.Flat o n)
    (hm : ∀ i, i < n → map[i]! < n) {i : Nat} (hi : i < n) (hne : o[map[i]!]! ≠ o[i]!) :
    (orbjoin o map n).2 < roots o n := by
  rw [Orbit.count_orbjoin hd hm]
  let out := (orbjoin o map n).1
  have hst := Orbit.stable_orbjoin hd hm (f := fun v => out[v]!) (Orbit.flat_orbjoin hd hm)
  have hmi := hm i hi
  have ha : o[i]! < n := Nat.lt_of_le_of_lt (hd.2 i hi) hi
  have hb : o[map[i]!]! < n := Nat.lt_of_le_of_lt (hd.2 _ hmi) hmi
  have h1 : out[o[i]!]! = out[i]! := hst.1 i hi
  have h2 : out[o[map[i]!]!]! = out[map[i]!]! := hst.1 _ hmi
  have h3 : out[map[i]!]! = out[i]! := hst.2 i hi
  have hroot : ∀ v, v < n → o[v]! = v ∨ out[v]! = v → o[v]! = v :=
    fun v hv h => h.elim id (orbjoin_root hd hm hv)
  -- one of the two old roots is no longer a root
  have hnot : ∃ v, v < n ∧ o[v]! = v ∧ out[v]! ≠ v := by
    by_cases hA : out[o[i]!]! = o[i]!
    · refine ⟨o[map[i]!]!, hb, hf _ hmi, fun hB => hne ?_⟩
      rw [← hB, h2, h3, ← h1, hA]
    · exact ⟨o[i]!, ha, hf i hi, hA⟩
  obtain ⟨v, hv, hov, houtv⟩ := hnot
  apply countP_lt_of_imp
  · intro x hx h
    simp only [beq_iff_eq] at h ⊢
    exact orbjoin_root hd hm (List.mem_range.mp hx) h
  · exact ⟨v, List.mem_range.mpr hv, by simpa using hov, by simpa using houtv⟩

/-! ## One leaf action -/

/-- The count and `OrbitCount`, as a property of the emission log. -/
def GensL (l : Emission.Log) : Prop :=
  l.numgenerators + l.numorbits ≤ n ∧ Orbit.Flat l.orbits n ∧ l.numorbits = roots l.orbits n

theorem gensL_iff (st : Search n) :
    GensL (n := n) (Emission.log st) ↔ (st.numgenerators + st.numorbits ≤ n ∧ OrbitCount st) := by
  unfold GensL OrbitCount roots Emission.log
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

/-- **A leaf action keeps the count.** A code-1 leaf must join two distinct
roots (`hfirst`); a code-2 leaf counts only a changed orbit count. -/
theorem leaf_gens (leaf : Leaf) (level : Nat) (st : Search n)
    (hd : Orbit.Descending st.orbits n) (hg : st.numgenerators + st.numorbits ≤ n)
    (hoc : OrbitCount st)
    (hm : leaf = .autoFirst ∨ leaf = .autoCanon → ∀ i, i < n → st.workperm[i]! < n)
    (hfirst : leaf = .autoFirst → ∃ i, i < n ∧ st.orbits[st.workperm[i]!]! ≠ st.orbits[i]!) :
    (leafExit leaf level st).2.numgenerators + (leafExit leaf level st).2.numorbits ≤ n ∧
      OrbitCount (leafExit leaf level st).2 := by
  rw [← gensL_iff, Emission.leaf_log]
  have hl : GensL (n := n) (Emission.log st) := (gensL_iff st).mpr ⟨hg, hoc⟩
  obtain ⟨hg', hf, hc⟩ := hl
  have hjoin : ∀ (hmap : ∀ i, i < n → st.workperm[i]! < n),
      Orbit.Flat ((Emission.log st).join st.workperm n).orbits n ∧
      ((Emission.log st).join st.workperm n).numorbits =
        roots ((Emission.log st).join st.workperm n).orbits n ∧
      ((Emission.log st).join st.workperm n).numorbits ≤ st.numorbits := by
    intro hmap
    refine ⟨Orbit.flat_orbjoin hd hmap, Orbit.count_orbjoin hd hmap, ?_⟩
    have := orbjoin_count_le hd hmap
    change (orbjoin st.orbits st.workperm n).2 ≤ st.numorbits
    change st.numorbits = roots st.orbits n at hc
    omega
  cases leaf
  case autoFirst =>
    have hmap := hm (Or.inl rfl)
    obtain ⟨i, hi, hne⟩ := hfirst rfl
    obtain ⟨h1, h2, -⟩ := hjoin hmap
    have hlt := orbjoin_count_lt hd hf hmap hi hne
    change st.numorbits = roots st.orbits n at hc
    refine ⟨?_, h1, h2⟩
    change st.numgenerators + 1 + (orbjoin st.orbits st.workperm n).2 ≤ n
    change st.numgenerators + st.numorbits ≤ n at hg'
    omega
  case autoCanon =>
    have hmap := hm (Or.inr rfl)
    obtain ⟨h1, h2, h3⟩ := hjoin hmap
    dsimp only
    split
    · rename_i heq
      exact ⟨by
        change st.numgenerators + (orbjoin st.orbits st.workperm n).2 ≤ n
        change st.numgenerators + st.numorbits ≤ n at hg'
        change (orbjoin st.orbits st.workperm n).2 ≤ st.numorbits at h3
        omega, h1, h2⟩
    · rename_i hne
      have hne' : (orbjoin st.orbits st.workperm n).2 ≠ st.numorbits := by
        intro h; apply hne; exact beq_iff_eq.mpr h
      refine ⟨?_, h1, h2⟩
      change st.numgenerators + 1 + (orbjoin st.orbits st.workperm n).2 ≤ n
      change st.numgenerators + st.numorbits ≤ n at hg'
      change (orbjoin st.orbits st.workperm n).2 ≤ st.numorbits at h3
      omega
  all_goals exact ⟨hg', hf, hc⟩

/-! ## Fields the off-path steps keep -/

/-- The coset bookkeeping fields, the stored first leaf and the orbits. -/
def Same (st out : Search n) : Prop :=
  out.gcaFirst = st.gcaFirst ∧ out.cosetindex = st.cosetindex ∧ out.stabvertex = st.stabvertex ∧
    out.firstlab = st.firstlab ∧ out.orbits = st.orbits ∧ out.numgenerators = st.numgenerators ∧
    out.numorbits = st.numorbits

theorem Same.refl (st : Search n) : Same st st := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Same.trans {a b c : Search n} (h1 : Same a b) (h2 : Same b c) : Same a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7⟩

theorem same_visit (ctx : Ctx n) (level numcells : Nat) (st : Search n) :
    Same st (visit ctx level numcells st).2.2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem same_compare (level code : Nat) (st : Search n) : Same st (compareCodes level code st) := by
  unfold compareCodes
  simp only [Id.run]
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem same_target (ctx : Ctx n) (tcLevel level numcells : Nat) (st : Search n) :
    Same st (chooseTarget false ctx tcLevel level numcells st).2.2.2 := by
  unfold chooseTarget
  simp only [Id.run, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem same_classify (ctx : Ctx n) (level numcells : Nat) (st : Search n) :
    Same st (classify ctx level numcells st).2 := by
  unfold classify
  simp only [Id.run, scatter_eq]
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem same_cheap (first : Bool) (level : Nat) (st : Search n) : Same st (cheapCheck first level st) := by
  unfold cheapCheck; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem same_child (level tc tv : Nat) (st : Search n) : Same st (child false level tc tv st) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem same_recover (inf level : Nat) (st : Search n) :
    Same st (Hex.GraphIso.Nauty.recover inf level st) := by
  rw [recover_frame]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem same_prepareOther (ctx : Ctx n) (tcLevel level numcells : Nat) (st : Search n) :
    Same st (prepareOther ctx tcLevel level numcells st).2.2.2.2.2 :=
  (same_visit ctx level numcells st).trans <|
    (same_compare level _ _).trans (same_target ctx tcLevel level _ _)

/-- The leaf action keeps everything in `Same` but the orbits. -/
theorem leafExit_stab (leaf : Leaf) (level : Nat) (st : Search n) :
    (leafExit leaf level st).2.stabvertex = st.stabvertex := by
  cases leaf <;> unfold leafExit pruneReturn admit pushAuto install
  all_goals simp only [Id.run_pure, apply_ite Id.run, apply_ite Prod.snd]
  all_goals repeat' split
  all_goals rfl

theorem leafExit_orbits (leaf : Leaf) (level : Nat) (st : Search n)
    (h1 : leaf ≠ .autoFirst) (h2 : leaf ≠ .autoCanon) :
    (leafExit leaf level st).2.orbits = st.orbits := by
  cases leaf
  all_goals first | exact absurd rfl h1 | exact absurd rfl h2 | skip
  all_goals unfold leafExit pruneReturn pushAuto install
  all_goals simp only [Id.run_pure, apply_ite Id.run, apply_ite Prod.snd]
  all_goals repeat' split
  all_goals rfl

/-! ## Singleton positions -/

theorem IsCell.mono {ptn : Array Nat} {a lev lev' : Nat} (h : IsCell ptn lev a 1) (hl : lev ≤ lev') :
    IsCell ptn lev' a 1 := by
  obtain ⟨h0, h1, _, h3⟩ := h
  refine ⟨h0, ?_, fun i hi hlt => by omega, by omega⟩
  rcases h1 with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (by omega)

/-- Two partitions agreeing at every entry at most `lev'` have the same
singleton cells at levels up to `lev'`. -/
theorem IsCell.of_low {ptn ptn' : Array Nat} {a lev lev' : Nat} (h : IsCell ptn lev a 1)
    (hl : lev ≤ lev') (hlow : ∀ q : Nat, ptn[q]! ≤ lev' → ptn'[q]! = ptn[q]!) : IsCell ptn' lev a 1 := by
  obtain ⟨h0, h1, _, h3⟩ := h
  refine ⟨h0, ?_, fun i hi hlt => by omega, ?_⟩
  · rcases h1 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by rw [hlow _ (by omega)]; exact h1)
  · rw [hlow _ (by omega)]; exact h3

/-- The coset's position: `lab[p] = v` at a singleton cell of level `lev`. -/
def AtCell (lev p v : Nat) (st : Search n) : Prop :=
  p < n ∧ st.lab[p]! = v ∧ IsCell st.ptn lev p 1

/-- A search frame output keeps a singleton position of a level at most `B`. -/
theorem AtCell.of_out {k : Nat} {G : Colored n k} {B lev L p v : Nat} {st out : Search n}
    (h : AtCell L p v st) (ho : SearchOut G B lev st out) (hB : L ≤ B) (hl : L ≤ lev) :
    AtCell L p v out := by
  obtain ⟨hp, hv, hc⟩ := h
  refine ⟨hp, by rw [ho.atSingleton (IsCell.mono hc hl)]; exact hv, IsCell.of_low hc hB ?_⟩
  intro q hq
  exact ho.low q (Or.inl hq)

/-- Recovery at a level at least `L` keeps a singleton of level `L`. -/
theorem recover_low (inf level : Nat) (st : Search n) (hsz : st.ptn.size = n) {q : Nat}
    (hq : st.ptn[q]! ≤ level) : (Hex.GraphIso.Nauty.recover inf level st).ptn[q]! = st.ptn[q]! := by
  have hp : (Hex.GraphIso.Nauty.recover inf level st).ptn = (recoverPtn inf level st).ptn := by
    unfold Hex.GraphIso.Nauty.recover; rw [recoverLevels_ptn]
  rw [hp, recoverPtn_ptn inf level st hsz, getElem!_def, getElem!_def, Array.getElem?_map]
  rw [getElem!_def] at hq
  cases h : st.ptn[q]? with
  | none => rfl
  | some v =>
    simp only [h] at hq
    simp [Nat.not_lt.mpr hq]

theorem AtCell.recover {inf level L p v : Nat} {st : Search n} (h : AtCell L p v st)
    (hl : L ≤ level) (hsz : st.ptn.size = n) :
    AtCell L p v (Hex.GraphIso.Nauty.recover inf level st) := by
  obtain ⟨hp, hv, hc⟩ := h
  have hlab : (Hex.GraphIso.Nauty.recover inf level st).lab = st.lab := by rw [recover_frame]
  refine ⟨hp, by rw [hlab]; exact hv, IsCell.of_low hc hl ?_⟩
  intro q hq
  exact recover_low inf level st hsz hq

/-- Refinement (`visit`) at a level at least `L` keeps a singleton of level `L`. -/
theorem AtCell.visit {k : Nat} {G : Colored n k} {ctx : Ctx n} {level numcells L p v : Nat}
    {st : Search n} (h : AtCell L p v st) (hn0 : 0 < n) (hlevel : 1 ≤ level)
    (hok : SearchOk G level numcells st) (hl : L ≤ level) :
    AtCell L p v (visit ctx level numcells st).2.2 := by
  obtain ⟨hp, hv, hc⟩ := h
  have hnn : n = st.ptn.size := hok.ptnSize.symm
  have hs : st.lab.size = st.ptn.size := hok.labSize.trans hnn
  have hend := searchOk_end hn0 hok hlevel
  refine ⟨hp, ?_, IsCell.of_low hc hl ?_⟩
  · change (refine ctx level st.lab st.ptn st.active numcells).lab[p]! = v
    rw [refine_fixes_singleton (Nat.le_of_eq hnn) hs hend (IsCell.mono hc hl)]; exact hv
  · intro q hq
    exact refine_frozen hnn hs hend hq

/-- A child's individualization at another (non-singleton) target cell keeps
a singleton of level `L ≤ level`. -/
theorem AtCell.child {k : Nat} {G : Colored n k} {first : Bool} {level numcells tc tv L p v : Nat}
    {cell : VSet n} {st : Search n} (h : AtCell L p v st) (hn0 : 0 < n)
    (hok : SearchOk G level numcells st) (ht : Generic.Target (fun st => st) level tc cell st)
    (htv : cell.mem tv = true) (hl : L ≤ level) :
    AtCell L p v (Hex.GraphIso.Nauty.child first level tc tv st) := by
  obtain ⟨hp, hv, hc⟩ := h
  obtain ⟨len, hcell, hm⟩ := ht
  obtain ⟨hct, hlen, hr⟩ := hcell (mem_ne_empty htv)
  obtain ⟨o, ho, hov⟩ := mem_segN_iff.mp (hm tv htv)
  change st.lab[tc + o]! = tv at hov
  have hs := IsCell.mono hc hl
  have hne : p ≠ tc := by
    intro he
    rw [he] at hs
    rcases isCell_disjoint_or_eq hs hct with hleft | hright | heq <;> omega
  have hsz : st.lab.size = n := hok.labSize
  have hi : LabInj st.lab st.lab.size := by
    rw [hsz]; exact labInj_of_reach hok.labSize hn0 hok.reach
  have hh := breakout_misses_singleton (n := n) (ptn := st.ptn) (level := level)
    hi (by rw [hsz]; omega) (singleton_outside_cell hs hct hne ho)
  rw [hov] at hh
  have htcp : st.ptn[tc]! > level := hct.2.2.1 tc (Nat.le_refl _) (by omega)
  have hlab : (Hex.GraphIso.Nauty.child first level tc tv st).lab = (breakout n st.lab st.ptn (level + 1) tc tv).1 := by
    cases first <;> rfl
  have hptn : (Hex.GraphIso.Nauty.child first level tc tv st).ptn = st.ptn.set! tc (level + 1) := by
    cases first <;> rfl
  refine ⟨hp, by rw [hlab, hh]; exact hv, IsCell.of_low hc hl ?_⟩
  intro q hq
  rw [hptn]
  have hq' : q ≠ tc := by intro he; subst he; omega
  exact Array.getElem!_set!_ne _ _ _ _ (Ne.symm hq')

/-! ## The coset root after a leaf -/

theorem admit_numorbits (st : Search n) :
    (admit st).numorbits = (orbjoin st.orbits st.workperm n).2 := by
  unfold admit pushAuto; simp only [Id.run_pure]; split <;> rfl

theorem admit_coset (st : Search n) : (admit st).cosetindex = st.cosetindex := by
  unfold admit pushAuto; simp only [Id.run_pure]; split <;> rfl

/-- After a code-2 leaf that does not return to `gcaFirst`, the coset is
still a root: either no orbit changed, or the coset kept its own
representative (nauty.c:1012). -/
theorem canon_root (level : Nat) (s : Search n) (hd : Orbit.Descending s.orbits n)
    (hf : Orbit.Flat s.orbits n) (hcount : s.numorbits = roots s.orbits n)
    (hm : ∀ i, i < n → s.workperm[i]! < n)
    (hroot : s.orbits[s.cosetindex]! = s.cosetindex) (hc : s.cosetindex < n) :
    ∀ t sh, (leafExit .autoCanon level s).1 = .unwind t sh → s.gcaFirst < t →
      (leafExit .autoCanon level s).2.orbits[(leafExit .autoCanon level s).2.cosetindex]! =
        (leafExit .autoCanon level s).2.cosetindex := by
  intro t sh he hlt
  have hdesc := hd.orbjoin hm
  rw [leafExit_coset]
  -- the orbits after the leaf are the admitted orbits
  have ho : (leafExit .autoCanon level s).2.orbits = (orbjoin s.orbits s.workperm n).1 := by
    unfold leafExit
    simp only [Id.run_pure, apply_ite Id.run, apply_ite Prod.snd]
    repeat' split
    all_goals first | rfl | exact admit_orbits _
  rw [ho]
  by_cases heq : (orbjoin s.orbits s.workperm n).2 = s.numorbits
  · rw [Orbit.orbjoin_eq_of_count hd hf hm (by rw [heq, hcount]; rfl)]
    exact hroot
  · have hle := hdesc.2 s.cosetindex hc
    by_cases hlt' : (orbjoin s.orbits s.workperm n).1[s.cosetindex]! < s.cosetindex
    · exfalso
      unfold leafExit at he
      simp only [Id.run_pure, apply_ite Id.run, apply_ite Prod.fst] at he
      repeat' split at he
      all_goals simp_all [admit_numorbits, admit_orbits, admit_coset, admit_gca]
    · omega

/-! ## The leaf of an off-path node -/

/-- A scatter `wp[a[i]] = b[i]` of two permutations of `range n` maps into `range n`. -/
theorem map_bound {wp a b : Array Nat} (hab : ∀ i, i < n → wp[a[i]!]! = b[i]!)
    (ha : a.toList.Perm (List.range n)) (hb : b.toList.Perm (List.range n)) :
    ∀ j, j < n → wp[j]! < n := by
  intro j hj
  have hmem : j ∈ a.toList := ha.mem_iff.mpr (List.mem_range.mpr hj)
  obtain ⟨i, hi, hai⟩ := List.mem_iff_getElem.mp hmem
  have hsz : a.size = n := by simpa using ha.length_eq
  have hi' : i < n := by simpa [hsz] using hi
  have hai' : a[i]! = j := by
    rw [getElem!_pos _ _ (by simpa [hsz] using hi')]; simpa using hai
  rw [← hai', hab i hi']
  have hbs : b.size = n := by simpa using hb.length_eq
  have hbm : b[i]! ∈ b.toList := by
    rw [getElem!_pos _ _ (by omega)]; exact Array.getElem_mem_toList _
  exact List.mem_range.mp (hb.mem_iff.mp hbm)

theorem first_exit' (level : Nat) (st : Search n) :
    (leafExit .autoFirst level st).1 =
      .unwind (leafExit .autoFirst level st).2.gcaFirst false := by
  unfold leafExit
  simp only [Id.run_pure, apply_ite Id.run, apply_ite Prod.fst, apply_ite Prod.snd]
  split <;> rfl

/-- The coset bookkeeping fields and the stored first leaf. -/
def SameC (st out : Search n) : Prop :=
  out.gcaFirst = st.gcaFirst ∧ out.cosetindex = st.cosetindex ∧ out.stabvertex = st.stabvertex ∧
    out.firstlab = st.firstlab

theorem Same.c {st out : Search n} (h : Same st out) : SameC st out :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem SameC.trans {a b c : Search n} (h1 : SameC a b) (h2 : SameC b c) : SameC a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem sameC_leaf (leaf : Leaf) (level : Nat) (st : Search n) : SameC st (leafExit leaf level st).2 :=
  ⟨leafExit_gca .., leafExit_coset .., leafExit_stab .., (leafExit_frame ..).2.2.1⟩

/-- **The leaf of an off-path node keeps the count**, `OrbitCount`, the coset
fields, and the coset's root unless it returns to `gcaFirst` or above. -/
theorem SearchInv.leaf_post {ctx : Ctx n} {level numcells fuel : Nat} {st : Search n}
    (h : SearchInv false ctx level numcells fuel st) :
    let p := prepareOther ctx 100 level numcells st
    let c := classify ctx level p.1 p.2.2.2.2.2
    let lf := leafExit c.1 level c.2
    lf.2.numgenerators + lf.2.numorbits ≤ n ∧ OrbitCount lf.2 ∧ SameC st lf.2 ∧
      (∀ t sh, lf.1 = .unwind t sh → st.gcaFirst < t →
        lf.2.orbits[lf.2.cosetindex]! = lf.2.cosetindex) := by
  intro p c lf
  obtain ⟨hn0, -, ⟨k, G, hctx, hpre⟩, hg, -, hoc, hco⟩ := h
  have hco := hco rfl
  simp only [Bool.false_eq_true, ite_false] at hpre
  subst hctx
  have hprep := hpre.prepare hn0 (rows_size G) (rows_symm G) (rows_loop G)
  let state := p.2.2.2.2.2
  have hok : SearchOk G level p.1 state := hprep.1
  have hrun : RunInv G { g := rowsOf G } state := hprep.2.1
  have hS : Same st c.2 := (same_prepareOther _ _ _ _ st).trans (same_classify _ _ _ _)
  have hfr := classify_frame { g := rowsOf G } level p.1 state
  have hd : Orbit.Descending c.2.orbits n := by
    rw [hS.2.2.2.2.1]; exact Orbit.Descending.ofSound hpre.stored.orbits
  have hoc' : OrbitCount c.2 := OrbitCount.of_eq hoc hS.2.2.2.2.1 hS.2.2.2.2.2.2
  have hg' : c.2.numgenerators + c.2.numorbits ≤ n := by
    rw [hS.2.2.2.2.2.1, hS.2.2.2.2.2.2]; exact hg
  have hws : c.2.workperm.size = n := by rw [classify_workSize]; exact hrun.scratch
  have hlabp : c.2.lab.toList.Perm (List.range n) := by
    rw [hfr.1]; exact isPerm_of_cellsReach hok.labSize hn0 hok.reach
  have hfirstp : c.2.firstlab.toList.Perm (List.range n) := by rw [hfr.2.2.1]; exact hrun.first
  have hfs : c.2.firstlab.size = n := by simpa using hfirstp.length_eq
  have hcanp : c.2.canonlab.toList.Perm (List.range n) := by
    rw [hfr.2.2.2]; exact isPerm_of_cellsReach hrun.canonical.1 hn0 hrun.canonical.2
  have hcs : c.2.canonlab.size = n := by simpa using hcanp.length_eq
  obtain ⟨hsc, hcn, hroot, pp, hpp, hfp, hlp, hcell⟩ := hco
  -- the coset's position survives the visit
  have hat : AtCell (st.gcaFirst + 1) pp st.cosetindex c.2 := by
    have hv := AtCell.visit (ctx := { g := rowsOf G }) (numcells := numcells)
      ⟨hpp, hlp, hcell⟩ hn0 hpre.positive hpre.partition (by have := hpre.ancestor; omega)
    obtain ⟨h1, h2, h3⟩ := hv
    have hl : c.2.lab = (visit { g := rowsOf G } level numcells st).2.2.lab := by
      rw [hfr.1]
      exact (chooseTarget_frame false _ 100 level _ _).1.trans (compareCodes_frame level _ _).1
    have hp' : c.2.ptn = (visit { g := rowsOf G } level numcells st).2.2.ptn := by
      rw [hfr.2.1]
      exact (chooseTarget_frame false _ 100 level _ _).2.1.trans (compareCodes_frame level _ _).2.1
    exact ⟨h1, by rw [hl]; exact h2, by rw [hp']; exact h3⟩
  have hm : c.1 = .autoFirst ∨ c.1 = .autoCanon → ∀ i, i < n → c.2.workperm[i]! < n := by
    rintro (hcl | hcl)
    · exact map_bound (classify_first_map (Prod.ext hcl rfl) hws hfs hfirstp) hfirstp hlabp
    · exact map_bound (classify_canon_out hcl hws hcs hcanp) hcanp hlabp
  have hfirst : c.1 = .autoFirst → ∃ i, i < n ∧ c.2.orbits[c.2.workperm[i]!]! ≠ c.2.orbits[i]! := by
    intro hcl
    have hmap := classify_first_map (Prod.ext hcl rfl) hws hfs hfirstp pp hpp
    rw [hS.2.2.2.1, hfp, hat.2.1] at hmap
    refine ⟨st.stabvertex, by omega, ?_⟩
    rw [hS.2.2.2.2.1, hmap, hroot]
    have := (Orbit.Descending.ofSound hpre.stored.orbits).2 st.stabvertex (by omega)
    omega
  obtain ⟨hgl, hocl⟩ := leaf_gens c.1 level c.2 hd hg' hoc' hm hfirst
  refine ⟨hgl, hocl, hS.c.trans (sameC_leaf _ _ _), ?_⟩
  intro t sh he hlt
  change (leafExit c.1 level c.2).1 = _ at he
  change (leafExit c.1 level c.2).2.orbits[(leafExit c.1 level c.2).2.cosetindex]! =
    (leafExit c.1 level c.2).2.cosetindex
  have hsc' := sameC_leaf c.1 level c.2
  have hmc := hm
  rcases hleaf : c.1 with _ | _ | _ | sr | _
  · -- internal
    rw [hleaf] at he; cases he
  · -- autoFirst
    rw [hleaf] at he hsc'
    rw [first_exit'] at he
    cases he
    rw [hsc'.1, hS.1] at hlt; omega
  · -- autoCanon
    rw [hleaf] at he
    exact canon_root level c.2 hd hoc'.1 hoc'.2 (hmc (Or.inr hleaf))
      (by rw [hS.2.2.2.2.1, hS.2.1]; exact hroot) (by rw [hS.2.1]; exact hcn) t sh he
      (by rw [hS.1]; exact hlt)
  all_goals
    rw [hleaf] at hsc'
    rw [leafExit_orbits _ level c.2 (by intro h; cases h) (by intro h; cases h), hsc'.2.1,
      hS.2.2.2.2.1, hS.2.1]
    exact hroot

/-! ## The coset along a sweep -/

/-- The coset facts a sweep keeps between children. On the first path
(after its first child): `gcaFirst` is the sweep's level, `stabvertex` its
first vertex, stored at `firstlab[tc]`. Off the path: `CosetOk` and
`gcaFirst < level`. -/
def SweepCo (first : Bool) (level tc tv1 : Nat) (st : Search n) : Prop :=
  if first then st.gcaFirst = level ∧ st.stabvertex = tv1 ∧ tc < n ∧ st.firstlab[tc]! = tv1
  else CosetOk st ∧ st.gcaFirst < level

theorem cheap_lab_ptn (first : Bool) (level : Nat) (st : Search n) :
    (cheapCheck first level st).lab = st.lab ∧ (cheapCheck first level st).ptn = st.ptn := by
  unfold cheapCheck; split <;> exact ⟨rfl, rfl⟩

/-- `CosetOk` from `Same` (the fields) and `AtCell` (the position). -/
theorem cosetOk_of {st out : Search n} (h : CosetOk st) (hs : SameC st out)
    (ho : out.orbits = st.orbits) {p : Nat} (hp : st.firstlab[p]! = st.stabvertex)
    (hat : AtCell (st.gcaFirst + 1) p st.cosetindex out) : CosetOk out := by
  obtain ⟨h1, h2, h3, -⟩ := h
  obtain ⟨hg, hc, hsv, hf⟩ := hs
  obtain ⟨hpn, hl, hcell⟩ := hat
  refine ⟨by rw [hc, hsv]; exact h1, by rw [hc]; exact h2, by rw [ho, hc]; exact h3,
    p, hpn, by rw [hf, hsv]; exact hp, by rw [hc]; exact hl, by rw [hg]; exact hcell⟩

/-- **(GS)** An off-path node entering its sweep keeps the coset. -/
theorem SearchInv.sweep_co {ctx : Ctx n} {level numcells fuel : Nat} {st : Search n}
    (h : SearchInv false ctx level numcells fuel st) :
    let p := prepareOther ctx 100 level numcells st
    SweepCo false level p.2.2.1.toNat ((p.2.2.2.1.nextElem none).getD 0)
      (cheapCheck false level p.2.2.2.2.2) := by
  intro p
  obtain ⟨hn0, -, ⟨k, G, hctx, hpre⟩, -, -, -, hco⟩ := h
  have hco := hco rfl
  simp only [Bool.false_eq_true, ite_false] at hpre
  subst hctx
  have hS : Same st (cheapCheck false level p.2.2.2.2.2) :=
    (same_prepareOther _ _ _ _ st).trans (same_cheap _ _ _)
  simp only [SweepCo, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, by rw [hS.1]; exact hpre.ancestor⟩
  obtain ⟨-, -, -, pp, hpp, hfp, hlp, hcell⟩ := id hco
  refine cosetOk_of hco hS.c hS.2.2.2.2.1 hfp ?_
  have hv := AtCell.visit (ctx := { g := rowsOf G }) (numcells := numcells)
    ⟨hpp, hlp, hcell⟩ hn0 hpre.positive hpre.partition (by have := hpre.ancestor; omega)
  obtain ⟨h1, h2, h3⟩ := hv
  have hcl := cheap_lab_ptn false level p.2.2.2.2.2
  have hl : p.2.2.2.2.2.lab = (visit { g := rowsOf G } level numcells st).2.2.lab :=
    (chooseTarget_frame false _ 100 level _ _).1.trans (compareCodes_frame level _ _).1
  have hp' : p.2.2.2.2.2.ptn = (visit { g := rowsOf G } level numcells st).2.2.ptn :=
    (chooseTarget_frame false _ 100 level _ _).2.1.trans (compareCodes_frame level _ _).2.1
  exact ⟨h1, by rw [hcl.1, hl]; exact h2, by rw [hcl.2, hp']; exact h3⟩

/-- **(GC)** An off-path sweep's child gets `CosetOk`. -/
theorem SweepCo.child_off {ctx : Ctx n} {level numcells fuel tc tv1 tv : Nat} {cell : VSet n}
    {st : Search n} (h : SweepInv false ctx level numcells fuel tc tv1 (some tv) cell st)
    (hc : SweepCo false level tc tv1 st) : CosetOk (child false level tc tv st) := by
  simp only [SweepCo, Bool.false_eq_true, ↓reduceIte] at hc
  obtain ⟨hco, hlt⟩ := hc
  obtain ⟨hn0, -, ⟨k, G, -, hsw⟩, -⟩ := h
  obtain ⟨-, -, -, pp, hpp, hfp, hlp, hcell⟩ := id hco
  exact cosetOk_of hco (same_child level tc tv st).c rfl hfp
    (AtCell.child ⟨hpp, hlp, hcell⟩ hn0 hsw.partition hsw.target (hsw.cursor_mem tv rfl) (by omega))

/-- **(GC1)** A first-path sibling (`orbits[tv] = tv`, nauty.c:738) gets `CosetOk`:
its individualized position `tc` holds `tv` in a singleton of level
`level + 1`, and `firstlab[tc]` is the first vertex. -/
theorem SweepCo.child_first {ctx : Ctx n} {level numcells fuel tc tv1 tv : Nat} {cell : VSet n}
    {st : Search n} (h : SweepInv true ctx level numcells fuel tc tv1 (some tv) cell st)
    (hc : SweepCo true level tc tv1 st) (horb : st.orbits[tv]! = tv) :
    CosetOk (child true level tc tv st) := by
  simp only [SweepCo, ↓reduceIte] at hc
  obtain ⟨hg, hsv, htc, hft⟩ := hc
  obtain ⟨hn0, -, ⟨k, G, -, hsw⟩, -⟩ := h
  have htv := hsw.cursor_mem tv rfl
  have hpast : tv1 < tv := hsw.past rfl tv rfl
  obtain ⟨len, hcell, hm⟩ := hsw.target
  obtain ⟨hct, hlen, hr⟩ := hcell (mem_ne_empty htv)
  obtain ⟨o, ho, hov⟩ := mem_segN_iff.mp (hm tv htv)
  change st.lab[tc + o]! = tv at hov
  have hsz : st.lab.size = n := hsw.partition.labSize
  have hi : LabInj st.lab st.lab.size := by
    rw [hsz]; exact labInj_of_reach hsw.partition.labSize hn0 hsw.partition.reach
  have hat := breakout_at_target (n := n) (ptn := st.ptn) (level := level) (tc := tc) (o := o) hi (by rw [hsz]; omega)
  rw [hov] at hat
  have hcl := isCell_breakout_target (n := n) (lab := st.lab) (tv := tv)
    (by rw [hsw.partition.ptnSize]; omega) hct.2.1
  have hvn : tv < n := VSet.mem_lt htv
  refine ⟨?_, hvn, ?_, tc, htc, ?_, hat, ?_⟩
  · change st.stabvertex < tv; omega
  · change st.orbits[tv]! = tv; exact horb
  · change st.firstlab[tc]! = st.stabvertex; rw [hft, hsv]
  · change IsCell (breakout n st.lab st.ptn (level + 1) tc tv).2.1 (st.gcaFirst + 1) tc 1
    rw [hg]; exact hcl

/-- `CosetOk` from the fields, the coset's root and its position. -/
theorem cosetOk_of_root {st out : Search n} (h : CosetOk st) (hs : SameC st out)
    (hroot : out.orbits[out.cosetindex]! = out.cosetindex) {p : Nat}
    (hp : st.firstlab[p]! = st.stabvertex)
    (hat : AtCell (st.gcaFirst + 1) p st.cosetindex out) : CosetOk out := by
  obtain ⟨h1, h2, -, -⟩ := h
  obtain ⟨hg, hc, hsv, hf⟩ := hs
  obtain ⟨hpn, hl, hcell⟩ := hat
  exact ⟨by rw [hc, hsv]; exact h1, by rw [hc]; exact h2, hroot,
    p, hpn, by rw [hf, hsv]; exact hp, by rw [hc]; exact hl, by rw [hg]; exact hcell⟩

/-- The post of an off-path node call: the count, `OrbitCount`, the coset
fields, never `done`, and the coset's root unless it returns to `gcaFirst`
or above. -/
def NPost (st : Search n) (res : Exit × Search n) : Prop :=
  res.2.numgenerators + res.2.numorbits ≤ n ∧ OrbitCount res.2 ∧ SameC st res.2 ∧ res.1 ≠ .done ∧
    (∀ t sh, res.1 = .unwind t sh → st.gcaFirst < t → res.2.orbits[res.2.cosetindex]! = res.2.cosetindex)

/-- **(GR)** After a child returns and the frame is recovered, the sweep keeps
its coset facts. Off the path the caller supplies the coset's root, from
`NPost` when the sweep continues. -/
theorem SweepCo.restore {first : Bool} {ctx : Ctx n} {level numcells fuel tc tv1 tv : Nat}
    {cell : VSet n} {st : Search n}
    (h : SweepInv first ctx level numcells fuel tc tv1 (some tv) cell st)
    (hc : SweepCo first level tc tv1 st)
    (hcc : first = false → CosetOk (child first level tc tv st))
    (hpost : NPost (child first level tc tv st)
      (node false ctx (n + 2) 100 fuel (level + 1) (numcells + 1) (child first level tc tv st)))
    (hroot : first = false →
      let out := (node false ctx (n + 2) 100 fuel (level + 1) (numcells + 1)
        (child first level tc tv st)).2
      out.orbits[out.cosetindex]! = out.cosetindex) :
    let out := (node false ctx (n + 2) 100 fuel (level + 1) (numcells + 1)
      (child first level tc tv st)).2
    SweepCo first level tc tv1
      (Hex.GraphIso.Nauty.recover (n + 2) level { out with fixedpts := out.fixedpts.erase tv }) := by
  intro out
  let left : Search n := { out with fixedpts := out.fixedpts.erase tv }
  have hR : Same left (Hex.GraphIso.Nauty.recover (n + 2) level left) := same_recover _ _ _
  have hO : SameC (child first level tc tv st) left := hpost.2.2.1
  cases first with
  | true =>
    simp only [SweepCo, ↓reduceIte] at hc ⊢
    obtain ⟨hg, hsv, htc, hft⟩ := hc
    obtain ⟨r1, -, r3, r4, -⟩ := hR
    obtain ⟨o1, -, o3, o4⟩ := hO
    refine ⟨by rw [r1]; exact o1.trans hg, by rw [r3]; exact o3.trans hsv, htc, ?_⟩
    rw [r4]; change out.firstlab[tc]! = tv1; rw [o4]; exact hft
  | false =>
    simp only [SweepCo, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    obtain ⟨hco, hlt⟩ := hc
    have hcc := hcc rfl
    obtain ⟨hn0, -, ⟨k, G, hctx, hsw⟩, -⟩ := h
    subst hctx
    have hnp := hsw.child hn0 (rows_size G) (rows_symm G)
    have hout := node_out (ctx := { g := rowsOf G }) (tcLevel := 100) (fuel := fuel) false hn0
      (by omega) hnp.partition
    have hgc : (child false level tc tv st).gcaFirst = st.gcaFirst := rfl
    refine ⟨?_, by rw [hR.1]; exact hO.1.trans hgc ▸ hlt⟩
    obtain ⟨-, -, -, pp, hpp, hfp, hlp, hcell⟩ := id hcc
    have hat : AtCell ((child false level tc tv st).gcaFirst + 1) pp
        (child false level tc tv st).cosetindex out :=
      AtCell.of_out ⟨hpp, hlp, hcell⟩ hout (by rw [hgc]; omega) (by rw [hgc]; omega)
    have hat' := AtCell.recover (inf := n + 2) (level := level) (st := left) hat
      (by rw [hgc]; omega) (by change out.ptn.size = n; rw [hout.ptnSize]; exact hnp.partition.ptnSize)
    refine cosetOk_of_root hcc (hO.trans hR.c) ?_ hfp hat'
    rw [hR.2.2.2.2.1, hR.2.1]
    exact hroot rfl

/-! ## Off-path search -/

/-- The post of an off-path sweep call. -/
def SPost (st : Search n) (res : Exit × Nat × Search n) : Prop :=
  res.2.2.numgenerators + res.2.2.numorbits ≤ n ∧ OrbitCount res.2.2 ∧ SameC st res.2.2 ∧
    ((res.1 = .done ∨ ∃ t sh, res.1 = .unwind t sh ∧ st.gcaFirst < t) →
      res.2.2.orbits[res.2.2.cosetindex]! = res.2.2.cosetindex)

theorem sweep_off_post {ctx : Ctx n} {fuel level numcells tc tv1 : Nat}
    (hnode : ∀ lv nc (s : Search n), SearchInv false ctx lv nc fuel s →
      NPost s (node false ctx (n + 2) 100 fuel lv nc s)) :
    ∀ cfuel cursor cell index (st : Search n),
      SweepInv false ctx level numcells fuel tc tv1 cursor cell st → SweepCo false level tc tv1 st →
      SPost st (sweep false ctx (n + 2) 100 fuel cfuel level numcells tc tv1 cursor cell index st) := by
  have hstay : ∀ (st : Search n) (e : Exit) (index : Nat), SweepCo false level tc tv1 st →
      st.numgenerators + st.numorbits ≤ n → OrbitCount st →
      (e = .done → st.orbits[st.cosetindex]! = st.cosetindex) →
      SPost st (e, index, st) := by
    intro st e index hc hg hoc hd
    simp only [SweepCo, Bool.false_eq_true, ↓reduceIte] at hc
    refine ⟨hg, hoc, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    rintro (he | ⟨t, sh, he, -⟩)
    · exact hd he
    · exact hc.1.2.2.1
  intro cfuel
  induction cfuel with
  | zero =>
    intro cursor cell index st h hc
    cases cursor with
    | none =>
      rw [sweep]
      simp only [SweepCo, Bool.false_eq_true, ↓reduceIte] at hc
      exact hstay st .done index (by simpa [SweepCo] using hc) h.2.2.2.1 h.2.2.2.2.2
        (fun _ => hc.1.2.2.1)
    | some tv =>
      rw [sweep]
      exact hstay st .fuel index hc h.2.2.2.1 h.2.2.2.2.2 (fun he => by cases he)
  | succ cfuel ih =>
    intro cursor cell index st h hc
    cases cursor with
    | none =>
      rw [sweep]
      have hc' := hc
      simp only [SweepCo, Bool.false_eq_true, ↓reduceIte] at hc'
      exact hstay st .done index hc h.2.2.2.1 h.2.2.2.2.2 (fun _ => hc'.1.2.2.1)
    | some tv =>
      have hcc := SweepCo.child_off h hc
      have hlt0 : st.gcaFirst < level := by
        have hc' := hc
        simp only [SweepCo, Bool.false_eq_true, ↓reduceIte] at hc'
        exact hc'.2
      have hpost := hnode _ _ _ (SweepInv.child_inv h hcc)
      have hre := fun hg => SweepInv.restore h hg
      have hrc := SweepCo.restore h hc (fun _ => hcc) hpost
      have hgc : (child false level tc tv st).gcaFirst = st.gcaFirst := rfl
      have hSc : SameC st (child false level tc tv st) := (same_child level tc tv st).c
      rw [sweep]
      simp only [Bool.not_false, Bool.true_or, ↓reduceIte, Bool.false_and, Bool.false_eq_true]
      generalize hcall : node false ctx (n + 2) 100 fuel (level + 1) (numcells + 1)
        (child false level tc tv st) = result at hpost hre hrc
      obtain ⟨exit, out⟩ := result
      let left : Search n := { out with fixedpts := out.fixedpts.erase tv }
      obtain ⟨hg, hoc, hS, hnd, hcont⟩ := hpost
      have hSl : SameC st left := hSc.trans hS
      -- returning without recovery
      have hret : ∀ e, (∀ t sh, e = .unwind t sh → st.gcaFirst < t → exit = e) → e ≠ .done →
          SPost st (e, index, left) := by
        intro e hex hed
        refine ⟨hg, hoc, hSl, ?_⟩
        rintro (he | ⟨t, sh, he, hlt⟩)
        · exact absurd he hed
        · have := hcont t sh ((hex t sh he hlt).trans he) (by rw [hgc]; exact hlt)
          exact this
      -- continuing after recovery
      have hgo : ∀ (smaller : VSet n) index', (∀ v, smaller.mem v = true → cell.mem v = true) →
          out.orbits[out.cosetindex]! = out.cosetindex →
          SPost st (sweep false ctx (n + 2) 100 fuel cfuel level numcells tc tv1
            (smaller.nextElem (some tv)) smaller index'
            (Hex.GraphIso.Nauty.recover (n + 2) level left)) := by
        intro smaller index' hsub hroot
        have hsw := (hre ⟨hg, hoc⟩).next hsub
        have hco := hrc (fun _ => hroot)
        obtain ⟨g', o', s', c'⟩ := ih _ _ _ _ hsw hco
        exact ⟨g', o', hSl.trans ((same_recover _ _ _).c.trans s'), fun hx => c' (by
          rcases hx with hx | ⟨t, sh, hx, hlt⟩
          · exact Or.inl hx
          · refine Or.inr ⟨t, sh, hx, ?_⟩
            have := (same_recover (n + 2) level left).1
            rw [this]; change st.gcaFirst < t at hlt
            rw [hSl.1]; exact hlt)⟩
      cases exit with
      | fuel =>
        exact hret .fuel (fun _ _ he => by cases he) (fun he => by cases he)
      | done => exact absurd rfl hnd
      | unwind t sh =>
        simp only [Id.run_pure, apply_ite Id.run]
        split
        · exact hret _ (fun _ _ _ _ => rfl) (fun he => by cases he)
        · rename_i hge
          have hroot : out.orbits[out.cosetindex]! = out.cosetindex :=
            hcont t sh rfl (by rw [hgc]; omega)
          split
          · split
            · exact hgo _ _ (fun v hv => shortprune_subset (longprune_subset hv)) hroot
            · exact hgo _ _ (fun v hv => shortprune_subset hv) hroot
          · split
            · exact hgo _ _ (fun v hv => longprune_subset hv) hroot
            · exact hgo _ _ (fun v hv => hv) hroot

/-- An off-path node whose leaf test returns is that return. -/
theorem node_other_leaf (ctx : Ctx n) (inf tcLevel fuel level numcells : Nat) (st : Search n) :
    let p := prepareOther ctx tcLevel level numcells st
    let c := classify ctx level p.1 p.2.2.2.2.2
    (leafExit c.1 level c.2).1 ≠ .done →
    node false ctx inf tcLevel (fuel + 1) level numcells st = leafExit c.1 level c.2 := by
  intro p c hne
  rw [node]
  simp only [Bool.false_eq_true, ↓reduceIte]
  simp only [p, c, prepareOther] at hne ⊢
  split
  · rename_i hd; exact absurd hd hne
  · rfl

/-- An off-path internal node is its sweep, unwound one level on `done`. -/
theorem node_other_sweep (ctx : Ctx n) (inf tcLevel fuel level numcells : Nat) (st : Search n) :
    let p := prepareOther ctx tcLevel level numcells st
    let c := classify ctx level p.1 p.2.2.2.2.2
    let lf := leafExit c.1 level c.2
    lf.1 = .done →
    node false ctx inf tcLevel (fuel + 1) level numcells st =
      (let s := sweep false ctx inf tcLevel fuel (n + 1) level p.1 p.2.2.1.toNat
           ((p.2.2.2.1.nextElem none).getD 0) (p.2.2.2.1.nextElem none) p.2.2.2.1 0
           (cheapCheck false level lf.2)
       match s.1 with
       | .done => (.unwind (level - 1) false, afterSweep false level p.2.2.2.2.1 s.2.1 s.2.2)
       | e => (e, s.2.2)) := by
  intro p c lf hd
  rw [node]
  simp only [Bool.false_eq_true, ↓reduceIte]
  simp only [p, c, lf, prepareOther] at hd ⊢
  split
  · simp only [Id.run]
    split <;> split <;> first | rfl | (exfalso; simp_all)
  · rename_i h; exact absurd hd h

theorem node_false_post {ctx : Ctx n} :
    ∀ fuel level numcells (st : Search n), SearchInv false ctx level numcells fuel st →
      NPost st (node false ctx (n + 2) 100 fuel level numcells st) := by
  intro fuel
  induction fuel with
  | zero =>
    intro level numcells st h
    obtain ⟨-, -, -, hg, -, hoc, -⟩ := h
    rw [node]
    exact ⟨hg, hoc, ⟨rfl, rfl, rfl, rfl⟩, by simp, by simp⟩
  | succ fuel ih =>
    intro level numcells st h
    have hl := SearchInv.leaf_post h
    have hs := SearchInv.sweep_start h
    obtain ⟨hl1, hl2, hl3, hl4⟩ := hl
    by_cases hd : (leafExit (classify ctx level (prepareOther ctx 100 level numcells st).1
        (prepareOther ctx 100 level numcells st).2.2.2.2.2).1 level
        (classify ctx level (prepareOther ctx 100 level numcells st).1
        (prepareOther ctx 100 level numcells st).2.2.2.2.2).2).1 = .done
    · rw [node_other_sweep ctx (n + 2) 100 fuel level numcells st hd]
      have hsi := hs hd
      have hleaf := (leafExit_done _ _ _).mp hd
      have hc := classify_internal_state hleaf
      have hco := SearchInv.sweep_co h
      have heq : (leafExit (classify ctx level (prepareOther ctx 100 level numcells st).1
          (prepareOther ctx 100 level numcells st).2.2.2.2.2).1 level
          (classify ctx level (prepareOther ctx 100 level numcells st).1
          (prepareOther ctx 100 level numcells st).2.2.2.2.2).2).2 =
          (prepareOther ctx 100 level numcells st).2.2.2.2.2 := by rw [hc]; rfl
      simp only [] at hco
      rw [← heq] at hco
      have hsp := sweep_off_post (hnode := ih) (n + 1) _ _ 0 _ hsi hco
      have hS0 : SameC st (cheapCheck false level (leafExit (classify ctx level
          (prepareOther ctx 100 level numcells st).1
          (prepareOther ctx 100 level numcells st).2.2.2.2.2).1 level
          (classify ctx level (prepareOther ctx 100 level numcells st).1
          (prepareOther ctx 100 level numcells st).2.2.2.2.2).2).2) :=
        SameC.trans hl3 (same_cheap _ _ _).c
      obtain ⟨hs1, hs2, hs3, hs4⟩ := hsp
      simp only []
      split
      · rename_i hsd
        refine ⟨by simpa [afterSweep] using hs1, by simpa [afterSweep] using hs2,
          by simpa [afterSweep] using SameC.trans hS0 hs3, by simp, ?_⟩
        intro t sh he hlt
        simp only [Generic.Exit.unwind.injEq] at he
        simpa [afterSweep] using hs4 (Or.inl hsd)
      · rename_i e hne
        refine ⟨hs1, hs2, SameC.trans hS0 hs3, hne, ?_⟩
        intro t sh he hlt
        refine hs4 (Or.inr ⟨t, sh, he, ?_⟩)
        rw [hS0.1]; exact hlt
    · rw [node_other_leaf ctx (n + 2) 100 fuel level numcells st hd]
      exact ⟨hl1, hl2, hl3, hd, hl4⟩

/-- The count and `OrbitCount` of a state. -/
def GPost (st : Search n) : Prop := st.numgenerators + st.numorbits ≤ n ∧ OrbitCount st

/-- **(GS)** The first-path sweep after its first child: every sibling call
is off the path, so the count and `OrbitCount` survive each child. -/
theorem sweep_first_post {ctx : Ctx n} {fuel level numcells tc tv1 : Nat} :
    ∀ cfuel cursor cell index (st : Search n),
      SweepInv true ctx level numcells fuel tc tv1 cursor cell st → SweepCo true level tc tv1 st →
      GPost (sweep true ctx (n + 2) 100 fuel cfuel level numcells tc tv1 cursor cell index st).2.2 := by
  intro cfuel
  induction cfuel with
  | zero =>
    intro cursor cell index st h hc
    cases cursor with
    | none => rw [sweep]; exact ⟨h.2.2.2.1, h.2.2.2.2.2⟩
    | some tv => rw [sweep]; exact ⟨h.2.2.2.1, h.2.2.2.2.2⟩
  | succ cfuel ih =>
    intro cursor cell index st h hc
    cases cursor with
    | none => rw [sweep]; exact ⟨h.2.2.2.1, h.2.2.2.2.2⟩
    | some tv =>
      have hpast : tv1 < tv := by
        obtain ⟨-, -, ⟨k, G, -, hsw⟩, -⟩ := h
        exact hsw.past rfl tv rfl
      have hne : (tv == tv1) = false := by simp; omega
      rw [sweep]
      simp only [Bool.not_true, Bool.false_or, Bool.true_and, hne, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i horb
        have horb' : st.orbits[tv]! = tv := by simpa using horb
        have hcc := SweepCo.child_first h hc horb'
        have hpost := node_false_post fuel _ _ _ (SweepInv.child_inv h hcc)
        have hre := fun hg => SweepInv.restore h hg
        have hrc := SweepCo.restore h hc (fun he => by cases he) hpost (fun he => by cases he)
        generalize hcall : node false ctx (n + 2) 100 fuel (level + 1) (numcells + 1)
          (child true level tc tv st) = result at hpost hre hrc
        obtain ⟨exit, out⟩ := result
        obtain ⟨hg, hoc, -, hnd, -⟩ := hpost
        have hgo : ∀ (smaller : VSet n) index', (∀ v, smaller.mem v = true → cell.mem v = true) →
            GPost (sweep true ctx (n + 2) 100 fuel cfuel level numcells tc tv1
              (smaller.nextElem (some tv)) smaller index'
              (Hex.GraphIso.Nauty.recover (n + 2) level { out with fixedpts := out.fixedpts.erase tv })).2.2 :=
          fun smaller index' hsub => ih _ _ _ _ ((hre ⟨hg, hoc⟩).next hsub) hrc
        cases exit with
        | fuel => exact ⟨hg, hoc⟩
        | done => exact absurd rfl hnd
        | unwind t sh =>
          simp only [Id.run_pure, apply_ite Id.run]
          split
          · exact ⟨hg, hoc⟩
          · split
            · exact hgo _ _ (fun v hv => shortprune_subset hv)
            · exact hgo _ _ (fun v hv => hv)
      · exact ih _ _ _ _ (h.next (fun v hv => hv)) hc

/-- A child individualizes `tv` at the target's first position `tc`, a
singleton of level `level + 1`. -/
theorem child_at {k : Nat} {G : Colored n k} {first : Bool} {level numcells tc tv : Nat}
    {cell : VSet n} {st s : Search n} (hn0 : 0 < n) (hok : SearchOk G level numcells st)
    (ht : Generic.Target (fun st => st) level tc cell st) (htv : cell.mem tv = true)
    (hlab : s.lab = st.lab) (hptn : s.ptn = st.ptn) :
    tc < n ∧ AtCell (level + 1) tc tv (Hex.GraphIso.Nauty.child first level tc tv s) := by
  obtain ⟨len, hcell, hm⟩ := ht
  obtain ⟨hct, hlen, hr⟩ := hcell (mem_ne_empty htv)
  obtain ⟨o, ho, hov⟩ := mem_segN_iff.mp (hm tv htv)
  change st.lab[tc + o]! = tv at hov
  have hsz : st.lab.size = n := hok.labSize
  have hi : LabInj st.lab st.lab.size := by
    rw [hsz]; exact labInj_of_reach hok.labSize hn0 hok.reach
  have hat := breakout_at_target (n := n) (ptn := st.ptn) (level := level) (tc := tc) (o := o) hi
    (by rw [hsz]; omega)
  rw [hov] at hat
  have hcl := isCell_breakout_target (n := n) (lab := st.lab) (tv := tv)
    (by rw [hok.ptnSize]; omega) hct.2.1
  have hclab : (Hex.GraphIso.Nauty.child first level tc tv s).lab =
      (breakout n st.lab st.ptn (level + 1) tc tv).1 := by
    rw [← hlab, ← hptn]; cases first <;> rfl
  have hcptn : (Hex.GraphIso.Nauty.child first level tc tv s).ptn =
      (breakout n st.lab st.ptn (level + 1) tc tv).2.1 := by
    rw [← hlab, ← hptn]; cases first <;> rfl
  exact ⟨by omega, by omega, by rw [hclab]; exact hat, by rw [hcptn]; exact hcl⟩

/-- **(GC0)** After the first path's first child returns, its sweep has
`SweepCo true`: `gcaFirst = level` and `stabvertex = tv` (nauty.c:741-742),
and the first leaf holds `tv` at `tc`. -/
theorem SearchInv.first_co {ctx : Ctx n} {level numcells fuel tv : Nat} {st : Search n}
    (h : SearchInv true ctx level numcells (fuel + 1) st) :
    let r := Generic.prepareFirst ctx 100 level numcells st
    let out := (node true ctx (n + 2) 100 fuel (level + 1) (r.1 + 1)
      (child true level r.2.1.toNat tv (cheapCheck true level r.2.2.2.2))).2
    let left : Search n := { afterChildFirst level tv out with fixedpts := out.fixedpts.erase tv }
    r.2.2.1.nextElem none = some tv →
    SweepCo true level r.2.1.toNat tv (Hex.GraphIso.Nauty.recover (n + 2) level left) := by
  intro r out left htv
  have hc := SearchInv.first_child h htv
  obtain ⟨hn0, -, ⟨k, G, hctx, hpre⟩, -⟩ := h
  simp only [↓reduceIte] at hpre
  obtain ⟨hpre, -⟩ := hpre
  subst hctx
  obtain ⟨-, hcfuel, ⟨k', G', hctx', hcpre⟩, -, -, -, -⟩ := hc
  simp only [↓reduceIte] at hcpre
  obtain ⟨-, hcorb⟩ := hcpre
  have hfp := hpre.child (tcLevel := 100) hn0 (rows_symm G) htv (rows_size G) (rows_loop G)
  obtain ⟨last, leaf, hpath⟩ := firstPath_exists (tcLevel := 100) hn0 (by omega) hfp.partition hcorb hcfuel
  have hok := prepareFirst_ok (ctx := { g := rowsOf G }) (tcLevel := 100) hn0 hpre.positive hpre.partition
  have hcp := cheap_lab_ptn true level r.2.2.2.2
  have hat := child_at (first := true) hn0 hok.1 hok.2 (VSet.nextElem_mem htv) hcp.1 hcp.2
  have hfr := Hex.GraphIso.Nauty.Max.firstPath_frame hpath hn0 (by omega) hfp.partition
  have hlab : leaf.lab[r.2.1.toNat]! = tv := by
    rw [hfr.atSingleton hat.2.2.2]; exact hat.2.2.1
  have href : out.firstlab = leaf.lab := by
    have hr := congrArg (fun r => r.2.2) (firstPath_reference (inf := n + 2) hpath)
    exact hr
  have hR := same_recover (n + 2) level left
  simp only [SweepCo, ↓reduceIte]
  refine ⟨by rw [hR.1]; rfl, by rw [hR.2.2.1]; rfl, hat.1, ?_⟩
  rw [hR.2.2.2.1]
  change out.firstlab[r.2.1.toNat]! = tv
  rw [href]; exact hlab

theorem GPost.afterSweep {st : Search n} (h : GPost st) (first : Bool) (level size index : Nat) :
    GPost (afterSweep first level size index st) := by
  unfold Hex.GraphIso.Nauty.afterSweep; split
  · exact h
  · exact h

/-- **(G)** `numgenerators + numorbits ≤ n` and `OrbitCount` after every
first-path node call. -/
theorem node_true_post {ctx : Ctx n} :
    ∀ fuel level numcells (st : Search n), SearchInv true ctx level numcells fuel st →
      GPost (node true ctx (n + 2) 100 fuel level numcells st).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro level numcells st h
    rw [node]; exact ⟨h.2.2.2.1, h.2.2.2.2.2.1⟩
  | succ fuel ih =>
    intro level numcells st h
    have hG0 : GPost (Generic.prepareFirst ctx 100 level numcells st).2.2.2.2 := by
      have hpg := prepareFirst_gens ctx 100 level numcells st
      refine ⟨by rw [hpg.1, hpg.2]; exact h.2.2.2.1, ?_⟩
      exact OrbitCount.of_eq h.2.2.2.2.2.1 (prepareFirst_orbits ctx 100 level numcells st) hpg.2
    have hG : GPost (cheapCheck true level (Generic.prepareFirst ctx 100 level numcells st).2.2.2.2) := by
      have hk := keeps_cheap true level (Generic.prepareFirst ctx 100 level numcells st).2.2.2.2
      exact ⟨by rw [hk.1, hk.2.1]; exact hG0.1, OrbitCount.of_eq hG0.2 (orbits_cheap _ _ _) hk.2.1⟩
    have horb : ∀ v, v < n →
        (cheapCheck true level (Generic.prepareFirst ctx 100 level numcells st).2.2.2.2).orbits[v]! = v := by
      intro v hv
      obtain ⟨-, -, ⟨k, G, -, hpre⟩, -⟩ := h
      simp only [↓reduceIte] at hpre
      rw [orbits_cheap, prepareFirst_orbits]; exact hpre.2 v hv
    have hfc := fun tv (htv : (Generic.prepareFirst ctx 100 level numcells st).2.2.1.nextElem none = some tv) =>
      ih _ _ _ (SearchInv.first_child (tv := tv) h htv)
    have hfco := fun tv htv => SearchInv.first_co (tv := tv) h htv
    rw [node_first]
    by_cases hopen : (Generic.prepareFirst ctx 100 level numcells st).1 = n
    · simp only [hopen, beq_self_eq_true, ↓reduceIte, Id.run_pure]
      exact hG0
    · simp only [beq_eq_false_iff_ne.mpr hopen, Bool.false_eq_true, ↓reduceIte]
      have hfs := fun tv htv hg => SearchInv.first_sibling (tv := tv) h hopen htv hg
      generalize hr : Generic.prepareFirst ctx 100 level numcells st = r at *
      have hS : GPost (sweep true ctx (n + 2) 100 fuel (n + 1) level r.1 r.2.1.toNat
          ((r.2.2.1.nextElem none).getD 0) (r.2.2.1.nextElem none) r.2.2.1 0
          (cheapCheck true level r.2.2.2.2)).2.2 := by
        cases htv : r.2.2.1.nextElem none with
        | none => rw [sweep]; exact hG
        | some tv =>
          simp only [Option.getD_some]
          have hmem := VSet.nextElem_mem htv
          have ho : (cheapCheck true level r.2.2.2.2).orbits[tv]! = tv := horb tv (VSet.mem_lt hmem)
          have hc := hfc tv htv
          have hsb := hfs tv htv
          have hco := hfco tv htv
          rw [sweep]
          simp only [Bool.not_true, Bool.false_or, ho, beq_self_eq_true, Bool.true_and, Bool.and_self,
            ↓reduceIte, Bool.false_and, Bool.false_eq_true]
          generalize hcall : node true ctx (n + 2) 100 fuel (level + 1) (r.1 + 1)
            (child true level r.2.1.toNat tv (cheapCheck true level r.2.2.2.2)) = result at hc hsb hco
          obtain ⟨exit, out⟩ := result
          have hleft : GPost { afterChildFirst level tv out with fixedpts := out.fixedpts.erase tv } := hc
          have hgo : ∀ (smaller : VSet n) index', (∀ v, smaller.mem v = true → r.2.2.1.mem v = true) →
              GPost (sweep true ctx (n + 2) 100 fuel n level r.1 r.2.1.toNat tv
                (smaller.nextElem (some tv)) smaller index'
                (Hex.GraphIso.Nauty.recover (n + 2) level
                  { afterChildFirst level tv out with fixedpts := out.fixedpts.erase tv })).2.2 :=
            fun smaller index' hsub => sweep_first_post n _ _ _ _ (hsb hc smaller hsub) hco
          cases exit with
          | fuel => exact hleft
          | done => exact hgo _ _ (fun v hv => hv)
          | unwind t sh =>
            simp only [Id.run_pure, apply_ite Id.run]
            split
            · exact hleft
            · split
              · exact hgo _ _ (fun v hv => shortprune_subset hv)
              · exact hgo _ _ (fun v hv => hv)
      generalize sweep true ctx (n + 2) 100 fuel (n + 1) level r.1 r.2.1.toNat
          ((r.2.2.1.nextElem none).getD 0) (r.2.2.1.nextElem none) r.2.2.1 0
          (cheapCheck true level r.2.2.2.2) = res at hS ⊢
      obtain ⟨e, idx, out⟩ := res
      cases e with
      | done => exact GPost.afterSweep hS _ _ _ _
      | fuel => exact hS
      | unwind => exact hS

/-! ## The C-facing forms -/

/-- **(G)** Every node call keeps `numgenerators + numorbits ≤ n` and `OrbitCount`. -/
theorem node_gens {first : Bool} {ctx : Ctx n} {level numcells fuel : Nat} {st : Search n}
    (h : SearchInv first ctx level numcells fuel st) :
    GPost (node first ctx (n + 2) 100 fuel level numcells st).2 := by
  cases first with
  | false => exact ⟨(node_false_post _ _ _ _ h).1, (node_false_post _ _ _ _ h).2.1⟩
  | true => exact node_true_post _ _ _ _ h

/-- A sibling call's `CosetOk`, on the path under nauty.c:738's orbit guard. -/
theorem SweepInv.child_ok {first : Bool} {ctx : Ctx n} {level numcells fuel tc tv1 tv : Nat}
    {cell : VSet n} {st : Search n} (h : SweepInv first ctx level numcells fuel tc tv1 (some tv) cell st)
    (hc : SweepCo first level tc tv1 st) (horb : first = true → st.orbits[tv]! = tv) :
    CosetOk (child first level tc tv st) := by
  cases first with
  | false => exact SweepCo.child_off h hc
  | true => exact SweepCo.child_first h hc (horb rfl)

/-- A sibling call's entry: `SearchInv false` for the child. -/
theorem SweepInv.child_search {first : Bool} {ctx : Ctx n} {level numcells fuel tc tv1 tv : Nat}
    {cell : VSet n} {st : Search n} (h : SweepInv first ctx level numcells fuel tc tv1 (some tv) cell st)
    (hc : SweepCo first level tc tv1 st) (horb : first = true → st.orbits[tv]! = tv) :
    SearchInv false ctx (level + 1) (numcells + 1) fuel (child first level tc tv st) :=
  SweepInv.child_inv h (SweepInv.child_ok h hc horb)

/-- `SweepInv` after a sibling call returns and the frame is recovered
(nauty.c:752-776), with the generator count discharged. -/
theorem SweepInv.restore_gens {first : Bool} {ctx : Ctx n} {level numcells fuel tc tv1 tv : Nat}
    {cell : VSet n} {st : Search n} (h : SweepInv first ctx level numcells fuel tc tv1 (some tv) cell st)
    (hc : SweepCo first level tc tv1 st) (horb : first = true → st.orbits[tv]! = tv) :
    let out := (node false ctx (n + 2) 100 fuel (level + 1) (numcells + 1)
      (child first level tc tv st)).2
    SweepInv first ctx level numcells fuel tc tv1 (some tv) cell
      (Hex.GraphIso.Nauty.recover (n + 2) level { out with fixedpts := out.fixedpts.erase tv }) :=
  SweepInv.restore h (node_gens (SweepInv.child_search h hc horb))

/-- **(F2)** with the first child's generator count discharged. -/
theorem SearchInv.first_sibling_gens {ctx : Ctx n} {level numcells fuel tv : Nat} {st : Search n}
    (h : SearchInv true ctx level numcells (fuel + 1) st) :
    let r := Generic.prepareFirst ctx 100 level numcells st
    let out := (node true ctx (n + 2) 100 fuel (level + 1) (r.1 + 1)
      (child true level r.2.1.toNat tv (cheapCheck true level r.2.2.2.2))).2
    let left : Search n := { afterChildFirst level tv out with fixedpts := out.fixedpts.erase tv }
    r.1 ≠ n → r.2.2.1.nextElem none = some tv →
    ∀ smaller : VSet n, (∀ v, smaller.mem v = true → r.2.2.1.mem v = true) →
    SweepInv true ctx level r.1 fuel r.2.1.toNat tv (smaller.nextElem (some tv)) smaller
      (Hex.GraphIso.Nauty.recover (n + 2) level left) := by
  intro r out left hopen htv
  exact SearchInv.first_sibling h hopen htv (node_gens (SearchInv.first_child h htv))

end LvccNautyProofs.Search

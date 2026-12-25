/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.RefineCBasic

/-!
# `refineC`'s cell walk and trivial splitter pass

`Sim n inf level s st`: the C state `s` represents Hex's `RefineSt` `st`
(arrays by `encI`/`encP`, `active` by `Rep`, the scalars equal), `st`
satisfies HexGraphIso's refinement invariant `StOk`, `hint` is a position,
and the scratch arrays have their sizes.

* `scanEnd_eq`: the C cell-end scan is `cellEnd`.
* `walk_sim`: the C walk over the live `ptn` simulates Hex's walk over the
  pass's snapshot, for any pair of cell bodies that simulate each other and
  write `ptn` only inside the cell.
* `trivCellC_sim`: the trivial-splitter cell (naugraph.c 218-247) simulates
  `trivialCell`.
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

namespace RefineModel

/-- **The simulation relation.** -/
structure Sim (n inf level : Nat) (s : CSt) (st : RefineSt n) : Prop where
  lab : s.lab = encI st.lab
  ptn : s.ptn = encP inf st.ptn
  act : Rep n s.active st.active
  nc : s.numcells = st.numcells
  lc : s.longcode = st.longcode
  hint : s.hint = st.hint
  maxpos : s.maxpos = st.maxpos
  ok : StOk n level st
  hintLt : 0 < n → st.hint < n
  count : s.count.length = n
  wp : s.workperm.length = n
  bucket : s.bucket.length = n + 2
  ws : s.workset.length = Graphs.words n

/-- The bounds the encodings need: `level` is below `inf`, and `inf` below
`NAUTY_INFINITY`. -/
structure Bounds (inf level : Nat) : Prop where
  lev : level < inf
  inf : inf ≤ nautyInfinity.toNat

/-! ## The cell-end scan -/

theorem scanEnd_eq {inf level : Nat} (hb : Bounds inf level) (a : Array Nat) :
    ∀ f j, scanEnd (encP inf a) level f j = cellEnd.go a level f j
  | 0, j => by rw [scanEnd, cellEnd.go]
  | f + 1, j => by
    rw [scanEnd, cellEnd.go]
    have e := rd_encP_gt hb.lev hb.inf a j
    by_cases h : a[j]! > level
    · rw [ite_eq_left (by rw [e]; exact h), ite_eq_left h, scanEnd_eq hb a f (j + 1)]
    · rw [ite_eq_right (by rw [e]; exact h), ite_eq_right h]

theorem scanEnd_cellEnd {inf level : Nat} (hb : Bounds inf level) (a : Array Nat) (j : Nat) :
    scanEnd (encP inf a) level (a.size - j) j = cellEnd a level j := by
  rw [scanEnd_eq hb, cellEnd]

/-! ## The cell walk -/

variable {n : Nat}

/-- Hex's cell walk over the snapshot `ptn0`, as `refineTrivialFast.go` and
`refineNontrivialFast.go` run it. -/
def walkH (n level : Nat) (body : Nat → Nat → RefineSt n → RefineSt n) (ptn0 : Array Nat) :
    Nat → Nat → RefineSt n → RefineSt n
  | 0, _, st => st
  | f + 1, c1, st =>
    if c1 < n then walkH n level body ptn0 f (cellEnd ptn0 level c1 + 1) (body c1 (cellEnd ptn0 level c1) st)
    else st

theorem refineTrivialFast_go_walkH (level : Nat) (gRow : VSet n) (ptn0 : Array Nat) :
    ∀ f c1 st, refineTrivialFast.go level gRow ptn0 f c1 st = walkH n level (trivialCell level gRow) ptn0 f c1 st
  | 0, _, _ => by rw [refineTrivialFast.go, walkH]
  | f + 1, c1, st => by
    rw [refineTrivialFast.go, walkH]
    split
    · exact refineTrivialFast_go_walkH level gRow ptn0 f _ _
    · rfl

theorem refineNontrivialFast_go_walkH (ctx : Ctx n) (level : Nat) (ws : VSet n) (ptn0 : Array Nat) :
    ∀ f c1 st, refineNontrivialFast.go ctx level ws ptn0 f c1 st =
      walkH n level (nontrivialCell ctx level ws) ptn0 f c1 st
  | 0, _, _ => by rw [refineNontrivialFast.go, walkH]
  | f + 1, c1, st => by
    rw [refineNontrivialFast.go, walkH]
    split
    · exact refineNontrivialFast_go_walkH ctx level ws ptn0 f _ _
    · rfl

theorem cellEnd_agree {ptn ptn0 : Array Nat} {level c1 : Nat} (hsz : ptn.size = n) (hp0 : ptn0.size = n)
    (hend : ptn[ptn.size - 1]! ≤ level) (hc : c1 < n) (hag : ∀ q, c1 ≤ q → ptn[q]! = ptn0[q]!) :
    cellEnd ptn level c1 = cellEnd ptn0 level c1 := by
  have hend0 : ptn0[ptn0.size - 1]! ≤ level := by
    rw [hp0, ← hag (n - 1) (by omega)]; rw [hsz] at hend; exact hend
  apply cellEnd_congr_within (by rw [hsz, hp0]) hend0 n c1 (by omega) (by omega)
  intro q hq _; rw [hag q hq]

/-- **The walks agree**, for an invariant `P` (implying `Sim`) that each pair
of cell bodies keeps, when the bodies write `ptn` only up to the cell's end. -/
theorem walk_sim {inf level : Nat} (hb : Bounds inf level) (P : CSt → RefineSt n → Prop)
    (hPS : ∀ s st, P s st → Sim n inf level s st)
    (bodyC : Nat → Nat → CSt → CSt) (bodyH : Nat → Nat → RefineSt n → RefineSt n)
    (hsame : ∀ c st, bodyH c c st = st)
    (hbody : ∀ c1 c2 s st, P s st → c1 < c2 → c2 < n → c2 = cellEnd st.ptn level c1 →
      P (bodyC c1 c2 s) (bodyH c1 c2 st) ∧ ∀ q, c2 < q → (bodyH c1 c2 st).ptn[q]! = st.ptn[q]!)
    (ptn0 : Array Nat) (hp0 : ptn0.size = n) :
    ∀ f c1 s st, P s st → (∀ q, c1 ≤ q → st.ptn[q]! = ptn0[q]!) →
      P (walkC n level bodyC f c1 s) (walkH n level bodyH ptn0 f c1 st)
  | 0, _, s, st, h, _ => by rw [walkC, walkH]; exact h
  | f + 1, c1, s, st, h, hag => by
    rw [walkC, walkH]
    by_cases hc : c1 < n
    · rw [ite_eq_left hc, ite_eq_left hc]
      have hS := hPS s st h
      have hsz : st.ptn.size = n := hS.ok.ptnSize
      have hend : st.ptn[st.ptn.size - 1]! ≤ level := hS.ok.ptnEnd
      have he' : cellEnd st.ptn level c1 = cellEnd ptn0 level c1 :=
        cellEnd_agree hsz hp0 hend hc hag
      have he : scanEnd s.ptn level (n - c1) c1 = cellEnd ptn0 level c1 := by
        have e0 := scanEnd_cellEnd hb st.ptn c1
        rw [hsz] at e0
        rw [hS.ptn, e0, he']
      have hlt : cellEnd st.ptn level c1 < n := by
        have := cellEnd_lt (level := level) (show c1 < st.ptn.size by omega) hend
        omega
      have hge : c1 ≤ cellEnd st.ptn level c1 := cellEnd_ge
      rw [he'] at hlt hge
      replace he' := he'.symm
      dsimp only
      rw [he]
      by_cases h12 : c1 = cellEnd ptn0 level c1
      · rw [ite_eq_left h12]
        have e1 : bodyH c1 (cellEnd ptn0 level c1) st = st := by rw [← h12]; exact hsame c1 st
        rw [e1]
        exact walk_sim hb P hPS bodyC bodyH hsame hbody ptn0 hp0 f _ s st h
          (fun q hq => hag q (by omega))
      · rw [ite_eq_right h12]
        obtain ⟨h1, h2⟩ := hbody c1 (cellEnd ptn0 level c1) s st h (by omega) (by omega) he'
        exact walk_sim hb P hPS bodyC bodyH hsame hbody ptn0 hp0 f _ _ _ h1
          (fun q hq => by rw [h2 q (by omega), hag q (by omega)])
    · rw [ite_eq_right hc, ite_eq_right hc]; exact h

/-! ## Single updates keep `Sim` -/

section Updates
variable {inf level : Nat} {s : CSt} {st : RefineSt n}

theorem StOk.setPtn {st : RefineSt n} (h : StOk n level st) (i : Nat) :
    StOk n level { st with ptn := st.ptn.set! i level } :=
  ⟨h.labSize, h.labOk, by rw [Array.size_set!]; exact h.ptnSize, ptnEnd_set! h.ptnEnd⟩

theorem Sim.setPtn (h : Sim n inf level s st) (hb : Bounds inf level) (i : Nat) :
    Sim n inf level { s with ptn := s.ptn.set i level } { st with ptn := st.ptn.set! i level } :=
  { h with ptn := by rw [h.ptn]; exact encP_set _ _ _ hb.lev
           ok := StOk.setPtn h.ok i }

theorem Sim.mash (h : Sim n inf level s st) (x : Nat) :
    Sim n inf level { s with longcode := mash s.longcode x } { st with longcode := mash st.longcode x } :=
  { h with lc := by rw [h.lc]
           ok := ⟨h.ok.labSize, h.ok.labOk, h.ok.ptnSize, h.ok.ptnEnd⟩ }

theorem Sim.incr (h : Sim n inf level s st) :
    Sim n inf level { s with numcells := s.numcells + 1 } { st with numcells := st.numcells + 1 } :=
  { h with nc := by rw [h.nc]
           ok := ⟨h.ok.labSize, h.ok.labOk, h.ok.ptnSize, h.ok.ptnEnd⟩ }

theorem Sim.add (h : Sim n inf level s st) {v : Nat} (hv : v < n) :
    Sim n inf level { s with active := addElt s.active v } { st with active := st.active.insert v } :=
  { h with act := Rep.addElt h.act hv
           ok := ⟨h.ok.labSize, h.ok.labOk, h.ok.ptnSize, h.ok.ptnEnd⟩ }

theorem Sim.del (h : Sim n inf level s st) (v : Nat) :
    Sim n inf level { s with active := delElt s.active v } { st with active := st.active.erase v } :=
  { h with act := Rep.delElt h.act v
           ok := ⟨h.ok.labSize, h.ok.labOk, h.ok.ptnSize, h.ok.ptnEnd⟩ }

theorem Sim.setHint (h : Sim n inf level s st) {v : Nat} (hv : v < n) :
    Sim n inf level { s with hint := v } { st with hint := v } :=
  { h with hint := rfl
           ok := ⟨h.ok.labSize, h.ok.labOk, h.ok.ptnSize, h.ok.ptnEnd⟩
           hintLt := fun _ => hv }

theorem Sim.setMaxpos (h : Sim n inf level s st) (v : Nat) :
    Sim n inf level { s with maxpos := v } { st with maxpos := v } :=
  { h with maxpos := rfl
           ok := ⟨h.ok.labSize, h.ok.labOk, h.ok.ptnSize, h.ok.ptnEnd⟩ }

end Updates

/-! ## The trivial splitter -/

theorem swapC_enc {gp : List (BitVec 64)} {gRow : VSet n} (hg : ∀ v, wmem gp v = gRow.mem v) :
    ∀ f (L : Array Nat) (c1 c2 : Int), swapC gp f (encI L) c1 c2 =
      (encI (splitCellLoop gRow f L c1 c2).1, (splitCellLoop gRow f L c1 c2).2.1,
        (splitCellLoop gRow f L c1 c2).2.2)
  | 0, L, c1, c2 => by rw [swapC, splitCellLoop]
  | f + 1, L, c1, c2 => by
    rw [swapC, splitCellLoop]
    by_cases h : c1 ≤ c2
    · rw [ite_eq_left h, ite_eq_left h]
      dsimp only
      rw [rd_encI, Int.toNat_natCast, isElt_eq_wmem, hg]
      split
      · exact swapC_enc hg f L (c1 + 1) c2
      · rw [rd_encI, encI_set, encI_set]
        exact swapC_enc hg f _ c1 (c2 - 1)
    · rw [ite_eq_right h, ite_eq_right h]

theorem trivSplitC_sim {inf level : Nat} {s : CSt} {st : RefineSt n} (h : Sim n inf level s st)
    (hb : Bounds inf level) {cell1 cell2 : Nat} {c1 c2 : Int} (hc1 : 0 ≤ c1) (h12 : cell1 ≤ cell2)
    (h2n : cell2 < n) :
    Sim n inf level (trivSplitC level cell1 cell2 c1 c2 s) (trivialSplit level cell1 cell2 c1 c2 st) := by
  rw [trivSplitC, trivialSplit]
  simp only [Int.ofNat_eq_natCast]
  by_cases hA : c2 ≥ (cell1 : Int) ∧ c1 ≤ (cell2 : Int)
  · rw [ite_eq_left hA, ite_eq_left hA]
    have h1 := ((h.setPtn hb c2.toNat).mash c2.toNat).incr
    have hB : (isElt s.active cell1 = true ∨ c2 - cell1 ≥ cell2 - c1) ↔
        (st.active.mem cell1 = true ∨ c2.toNat - cell1 ≥ cell2 - c1.toNat) := by
      rw [isElt_rep h.act]; exact or_congr Iff.rfl (by omega)
    have hc1n : c1.toNat < n := by omega
    by_cases hB' : st.active.mem cell1 = true ∨ c2.toNat - cell1 ≥ cell2 - c1.toNat
    · rw [ite_eq_left (hB.mpr hB'), ite_eq_left hB']
      have h2 := h1.add hc1n
      by_cases hh : c1.toNat = cell2
      · rw [ite_eq_left (by omega), ite_eq_left (by simp [hh])]
        exact h2.setHint hc1n
      · rw [ite_eq_right (by omega), ite_eq_right (by simp [hh])]
        exact h2
    · rw [ite_eq_right (fun x => hB' (hB.mp x)), ite_eq_right hB']
      have hcn : cell1 < n := by omega
      have h2 := h1.add hcn
      by_cases hh : c2.toNat = cell1
      · rw [ite_eq_left (by omega), ite_eq_left (by simp [hh])]
        exact h2.setHint hcn
      · rw [ite_eq_right (by omega), ite_eq_right (by simp [hh])]
        exact h2
  · rw [ite_eq_right hA, ite_eq_right hA]; exact h

theorem trivCellC_sim {inf level : Nat} {s : CSt} {st : RefineSt n} (h : Sim n inf level s st)
    (hb : Bounds inf level) {gp : List (BitVec 64)} {gRow : VSet n} (hg : ∀ v, wmem gp v = gRow.mem v)
    {cell1 cell2 : Nat} (h12 : cell1 < cell2) (h2n : cell2 < n) :
    Sim n inf level (trivCellC level gp cell1 cell2 s) (trivialCell level gRow cell1 cell2 st) ∧
      ∀ q, cell2 < q → (trivialCell level gRow cell1 cell2 st).ptn[q]! = st.ptn[q]! := by
  refine ⟨?_, fun q hq => ?_⟩
  · rw [trivCellC, trivialCell, ite_eq_right (by simp; omega), h.lab, swapC_enc hg]
    dsimp only
    have hsz := h.ok.labSize
    obtain ⟨hs1, hs2⟩ := splitCellLoop_ok (gRow := gRow) (cell2 - cell1 + 2) st.lab (cell1 : Int) (cell2 : Int)
      h.ok.labOk (by omega) (by omega)
    obtain ⟨e1, -⟩ := splitCellLoop_spec (gRow := gRow) (cell2 + 1 - cell1) (cell2 - cell1 + 2) st.lab
      (cell1 : Int) (cell2 : Int) (by omega) (by omega) (by omega) (by omega)
    have h' : Sim n inf level { s with lab := encI (splitCellLoop gRow (cell2 - cell1 + 2) st.lab cell1 cell2).1 }
        { st with lab := (splitCellLoop gRow (cell2 - cell1 + 2) st.lab cell1 cell2).1 } :=
      { h with lab := rfl, ok := ⟨by rw [hs1, hsz], hs2, h.ok.ptnSize, h.ok.ptnEnd⟩ }
    exact trivSplitC_sim h' hb (by rw [e1]; omega) (by omega) h2n
  · have hsz := h.ok.labSize
    obtain ⟨-, -, hp⟩ := trivialCell_effect (level := level) (gRow := gRow) (st := st) (Nat.le_of_lt h12)
      (by omega)
    rcases hp with ⟨hp, -⟩ | ⟨j, -, hj, hp, -⟩
    · rw [hp]
    · rw [hp, Array.getElem!_set!_ne _ _ _ _ (by omega)]

/-- **The trivial-splitter pass** (naugraph.c 213-248). -/
theorem trivPass_sim {inf level : Nat} (hb : Bounds inf level) {s : CSt} {st : RefineSt n}
    (h : Sim n inf level s st) {gp : List (BitVec 64)} {gRow : VSet n} (hg : ∀ v, wmem gp v = gRow.mem v) :
    Sim n inf level (walkC n level (trivCellC level gp) n 0 s)
      (walkH n level (trivialCell level gRow) st.ptn n 0 st) :=
  walk_sim hb (Sim n inf level) (fun _ _ h => h) _ _
    (fun c st => by rw [trivialCell, ite_eq_left (by simp)])
    (fun _ _ _ _ h h12 h2n _ => trivCellC_sim h hb hg h12 h2n) st.ptn h.ok.ptnSize n 0 s st h
    (fun _ _ => rfl)

end RefineModel

end LvccNautyProofs

/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.RefineCCell

/-!
# `refineC` computes HexGraphIso's `refine`

`refineC_eq`: under the representation relations, the C transcription of
naugraph.c's `refine` writes HexGraphIso's `refine`'s `lab`, `ptn`,
`active`, `numcells` and code, whatever the scratch arrays held.
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

namespace RefineModel

variable {n : Nat}

/-- The C graph rows represent Hex's. -/
def RowsRep (n : Nat) (g : List (List (BitVec 64))) (ctx : Ctx n) : Prop :=
  ∀ v, v < n → Rep n (rowC g v) ctx.g[v]!

/-- **The nontrivial-splitter pass** (naugraph.c 256-317). -/
theorem ntPass_sim {inf level : Nat} (hb : Bounds inf level) {g : List (List (BitVec 64))} {ctx : Ctx n}
    (hg : RowsRep n g ctx) {W : VSet n} {s : CSt} {st : RefineSt n} (h : Sim n inf level s st)
    (hW : Rep n s.workset W) :
    Sim n inf level (walkC n level (ntCellC g (Graphs.words n) level) n 0 s)
      (walkH n level (nontrivialCell ctx level W) st.ptn n 0 st) := by
  have := walk_sim hb (fun s st => Sim n inf level s st ∧ Rep n s.workset W) (fun _ _ h => h.1) (ntCellC g (Graphs.words n) level) (nontrivialCell ctx level W)
    (fun c st => by unfold nontrivialCell; simp)
    (fun c1 c2 s st h h12 h2n hc => by
      have hc' := ntCellC_sim hb (⟨h.1, hg, h.2, h12, h2n⟩ : CellCtx n inf level g ctx W s st c1 c2)
      refine ⟨⟨hc'.1, by rw [hc'.2]; exact h.2⟩, fun q hq => ?_⟩
      have hsz := h.1.ok.labSize
      have hpz := h.1.ok.ptnSize
      obtain ⟨-, -, hp, -⟩ := nontrivialCell_effect (ctx := ctx) (level := level) (workset := W) (st := st)
        (Nat.le_of_lt h12) (by omega) (by omega)
        (fun p hp1 hp2 => cellEnd_interior hp1 (by rw [← hc]; exact hp2))
      exact hp q (Or.inr (by omega)))
    st.ptn h.ok.ptnSize n 0 s st ⟨h, hW⟩ (fun _ _ => rfl)
  exact this.1

theorem wsBuild_rep (L : Array Nat) (hL : ∀ i : Nat, L[i]! < n) :
    ∀ f i (w : List (BitVec 64)) (S : VSet n), Rep n w S →
      Rep n (wsBuild (encI L) f i w) ((List.range f).foldl (fun (w : VSet n) o => w.insert L[i + o]!) S)
  | 0, _, _, _, h => h
  | f + 1, i, w, S, h => by
    rw [wsBuild, List.range_succ_eq_map, List.foldl_cons, List.foldl_map, rd_encI, Int.toNat_natCast]
    have := wsBuild_rep L hL f (i + 1) _ _ (Rep.addElt h (hL i))
    simp only [Nat.add_zero, Nat.succ_eq_add_one]
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

/-- **One iteration** (naugraph.c 207-317). -/
theorem stepC_sim {inf level : Nat} (hb : Bounds inf level) {g : List (List (BitVec 64))} {ctx : Ctx n}
    (hg : RowsRep n g ctx) {s : CSt} {st : RefineSt n} (h : Sim n inf level s st) {split1 : Nat}
    (hs1 : split1 < n) :
    Sim n inf level (stepC g (Graphs.words n) n level split1 s) (refineStep ctx level split1 st) := by
  have hL : ∀ i, st.lab[i]! < n := fun i => by
    by_cases hi : i < st.lab.size
    · exact h.ok.labOk i hi
    · rw [getElem!_neg st.lab i hi]; show 0 < n; omega
  rw [stepC, refineStep]
  dsimp only
  have h1 := h.del split1
  have he : scanEnd s.ptn level (n - split1) split1 = cellEnd st.ptn level split1 := by
    have e0 := scanEnd_cellEnd hb st.ptn split1
    rw [h.ok.ptnSize] at e0
    rw [h.ptn, e0]
  rw [he]
  have h2 := h1.mash (split1 + cellEnd st.ptn level split1)
  by_cases hsp : split1 = cellEnd st.ptn level split1
  · rw [ite_eq_left hsp, ite_eq_left (by simp [← hsp]), refineTrivial_eq_fast, refineTrivialFast,
      refineTrivialFast_go_walkH]
    apply trivPass_sim hb h2
    intro v
    rw [h.lab, rd_encI, Int.toNat_natCast]
    exact (hg _ (hL _)).2 v
  · rw [ite_eq_right hsp, ite_eq_right (by simpa using hsp), refineNontrivial_eq_fast, refineNontrivialFast]
    dsimp only
    rw [refineNontrivialFast_go_walkH]
    have hW := wsBuild_rep st.lab hL (cellEnd st.ptn level split1 + 1 - split1) split1 _ _ (rep_empty n)
    rw [← h.lab] at hW
    have h3 : Sim n inf level
        { s with active := delElt s.active split1,
                 longcode := mash s.longcode (split1 + cellEnd st.ptn level split1),
                 workset := wsBuild s.lab (cellEnd st.ptn level split1 + 1 - split1) split1
                   (List.replicate (Graphs.words n) 0) }
        { st with active := st.active.erase split1,
                  longcode := mash st.longcode (split1 + cellEnd st.ptn level split1) } :=
      { h2 with ws := hW.1 }
    exact ntPass_sim hb hg (h3.mash _) hW

/-- **The `while` loop** (naugraph.c 203-318). -/
theorem loopC_sim {inf level : Nat} (hb : Bounds inf level) {g : List (List (BitVec 64))} {ctx : Ctx n}
    (hg : RowsRep n g ctx) :
    ∀ f (s : CSt) (st : RefineSt n), Sim n inf level s st →
      Sim n inf level (loopC g (Graphs.words n) n level f s) (refineLoop ctx level f st)
  | 0, s, st, h => by rw [loopC, refineLoop]; exact h
  | f + 1, s, st, h => by
    rw [loopC, refineLoop, h.nc]
    by_cases hc : st.numcells < n
    · rw [ite_eq_left hc, ite_eq_left hc, pickC_rep s h.act (by rw [h.hint]; exact h.hintLt (by omega)), h.hint]
      cases hp : pickSplit st.active st.hint with
      | none => exact h
      | some split1 => exact loopC_sim hb hg f _ _ (stepC_sim hb hg h (pickSplit_lt hp))
    · rw [ite_eq_right hc, ite_eq_right hc]; exact h

/-- **naugraph.c's `refine` computes HexGraphIso's `refine`.** For C data
representing Hex's (`RowsRep` for the graph, `IntArr` for `lab`, `PtnArr inf`
for `ptn`, `Rep` for `active`), with `lab` and `ptn` of size `n`, the entries
of `lab` below `n`, `ptn[n-1] ≤ level`, and `level < inf ≤ NAUTY_INFINITY`,
`refineC` writes HexGraphIso's `refine`'s `lab`, `ptn`, `active`, `numcells`
and code, for any contents of the scratch arrays `count`, `workperm`, `bucket`
and `workset` of sizes `n`, `n`, `n + 2` and `m`. -/
theorem refineC_eq {inf : Nat} (ctx : Ctx n) (level : Nat) (lab ptn : Array Nat) (active : VSet n)
    (numcells : Nat) (g : List (List (BitVec 64))) (labC ptnC : List Int) (actC : List (BitVec 64))
    (count workperm bucket : List Int) (workset : List (BitVec 64))
    (hg : RowsRep n g ctx) (hl : IntArr labC lab) (hp : PtnArr inf ptnC ptn) (ha : Rep n actC active)
    (hlsz : lab.size = n) (hpsz : ptn.size = n) (hlab : ∀ i, i < n → lab[i]! < n)
    (hlast : ptn[n - 1]! ≤ level) (hlev : level < inf) (hinf : inf ≤ nautyInfinity.toNat)
    (hc : count.length = n) (hw : workperm.length = n) (hbk : bucket.length = n + 2)
    (hws : workset.length = Graphs.words n) :
    let r := refineC g (Graphs.words n) n level labC ptnC numcells count actC workperm bucket workset
    let rs := refine ctx level lab ptn active numcells
    IntArr r.1.lab rs.lab ∧ PtnArr inf r.1.ptn rs.ptn ∧ Rep n r.1.active rs.active ∧
      r.1.numcells = rs.numcells ∧ r.2 = rs.longcode := by
  intro r rs
  have hb : Bounds inf level := ⟨hlev, hinf⟩
  have h0 : Sim n inf level
      { lab := labC, ptn := ptnC, active := actC, numcells, count, workperm, bucket, workset,
        longcode := numcells, hint := 0, maxpos := 0 }
      { lab, ptn, active, numcells, hint := 0, maxpos := 0, longcode := numcells } :=
    { lab := intArr_iff.mp hl, ptn := ptnArr_iff.mp hp, act := ha, nc := rfl, lc := rfl, hint := rfl,
      maxpos := rfl, ok := ⟨hlsz, fun i hi => hlab i (by simp only at hi; omega), hpsz, by rw [hpsz]; exact hlast⟩,
      hintLt := fun h => h, count := hc, wp := hw, bucket := hbk, ws := hws }
  have h1 := loopC_sim hb hg (4 * n + 8) _ _ h0
  refine ⟨intArr_iff.mpr h1.lab, ptnArr_iff.mpr h1.ptn, h1.act, h1.nc, ?_⟩
  show cleanup (mash _ _) = cleanup (mash _ _)
  rw [h1.lc, h1.nc]

end RefineModel

end LvccNautyProofs

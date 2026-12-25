/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.RefineCPlace

/-!
# The nontrivial cell (naugraph.c 259-316)

`ntCellC_sim`: the C cell, from any `count`, `bucket` and `workperm`
contents, simulates HexGraphIso's specification `nontrivialCell`.
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

namespace RefineModel

variable {n : Nat}

/-- The setting of one nontrivial cell: the rows represent the graph, the
C workset the splitter set, and the cell lies inside the vertex range. -/
structure CellCtx (n inf level : Nat) (g : List (List (BitVec 64))) (ctx : Ctx n) (W : VSet n) (s : CSt)
    (st : RefineSt n) (cell1 cell2 : Nat) : Prop where
  sim : Sim n inf level s st
  rows : ∀ v, v < n → Rep n (rowC g v) ctx.g[v]!
  ws : Rep n s.workset W
  lt : cell1 < cell2
  lt2 : cell2 < n

theorem CellCtx.labLt {inf level : Nat} {g ctx W s st cell1 cell2} (h : CellCtx n inf level g ctx W s st cell1 cell2)
    (i : Nat) : st.lab[i]! < n := by
  by_cases hi : i < st.lab.size
  · exact h.sim.ok.labOk i hi
  · rw [getElem!_neg st.lab i hi]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_trans h.lt h.lt2)

theorem CellCtx.cf {inf level : Nat} {g ctx W s st cell1 cell2} (h : CellCtx n inf level g ctx W s st cell1 cell2)
    (i : Nat) : cntC g (Graphs.words n) s.workset (rd s.lab i).toNat = W.cardInter ctx.g[st.lab[i]!]! := by
  rw [h.sim.lab, rd_encI, Int.toNat_natCast]; exact cntLoop_rep h.ws (h.rows _ (h.labLt i))

theorem cardInter_le (W t : VSet n) : W.cardInter t ≤ n := by
  rw [VSet.cardInter_eq]; exact VSet.card_le _

/-- **The counts pass.** -/
theorem countPassC_spec {inf level : Nat} {g ctx W s st cell1 cell2}
    (h : CellCtx n inf level g ctx W s st cell1 cell2) :
    let r := countPassC g (Graphs.words n) cell1 cell2 s
    let cs := countsOf ctx st.lab W cell1 cell2
    r.1 = { s with count := r.1.count, bucket := r.1.bucket } ∧
      r.1.count.length = n ∧ r.1.bucket.length = n + 2 ∧
      r.2.1 = cs.foldl Nat.min (cs.headD 0) ∧ r.2.2 = cs.foldl Nat.max (cs.headD 0) ∧
      (∀ o, o < cell2 + 1 - cell1 → rd r.1.count (cell1 + o) = (cs[o]! : Int)) ∧
      (∀ v, r.2.1 ≤ v → v ≤ r.2.2 → rd r.1.bucket v = (multOf cs v : Int)) := by
  intro r cs
  have hcf := h.cf
  have hinv := countLoop_spec (n := n) g (Graphs.words n) s.workset s.lab cell1
    (fun i => W.cardInter ctx.g[st.lab[i]!]!) hcf (fun o => cardInter_le _ _) (cell2 - cell1) 1 _ (Nat.le_refl _)
    (by have := h.lt2; have := h.lt; omega)
    (cinv_one (fun i => W.cardInter ctx.g[st.lab[i]!]!) cell1 s.count s.bucket h.sim.count h.sim.bucket
      (Nat.lt_trans h.lt h.lt2) (cardInter_le _ _))
  rw [show 1 + (cell2 - cell1) = cell2 + 1 - cell1 by have := h.lt; omega] at hinv
  have hvals : vals (fun i => W.cardInter ctx.g[st.lab[i]!]!) cell1 (cell2 + 1 - cell1) = cs := rfl
  have hcs0 : cs.headD 0 = W.cardInter ctx.g[st.lab[cell1]!]! := by
    rw [← hvals, vals, show cell2 + 1 - cell1 = (cell2 - cell1) + 1 by have := h.lt; omega,
      List.range_succ_eq_map]; rfl
  have hr : r = countPassC g (Graphs.words n) cell1 cell2 s := rfl
  rw [countPassC, hcf cell1] at hr
  simp only at hr
  rw [hr]
  obtain ⟨hclen, hccell, hblen, hbmin, hbmax, hbkt⟩ := hinv
  rw [hvals] at hbmin hbmax hbkt
  refine ⟨rfl, hclen, hblen, by rw [hbmin, hcs0], by rw [hbmax, hcs0], fun o ho => ?_, hbkt⟩
  rw [hccell o ho]
  have := countsOf_getElem! (ctx := ctx) (lab := st.lab) (workset := W) (cell1 := cell1) (cell2 := cell2) ho
  rw [this]

theorem Sim.delMax {inf level : Nat} {s : CSt} {st : RefineSt n} (h : Sim n inf level s st) :
    Sim n inf level { s with active := delElt s.active s.maxpos } { st with active := st.active.erase st.maxpos } :=
  { h with act := by rw [← h.maxpos]; exact Rep.delElt h.act _
           ok := ⟨h.ok.labSize, h.ok.labOk, h.ok.ptnSize, h.ok.ptnEnd⟩ }

/-- The active-set fix (naugraph.c 311-315) simulates `nontrivialFix`. -/
theorem fixC_sim {inf level cell1 : Nat} {s : CSt} {st : RefineSt n} (h : Sim n inf level s st) (hc : cell1 < n) :
    Sim n inf level (fixC cell1 s) (nontrivialFix cell1 st) := by
  rw [fixC, nontrivialFix, isElt_rep h.act]
  by_cases hm : st.active.mem cell1 = true
  · rw [ite_eq_right (by simp [hm]), ite_eq_right (by simp [hm])]; exact h
  · rw [ite_eq_left (by simpa using hm), ite_eq_left hm]
    exact (h.add hc).delMax

theorem stOk_of_fix {level cell1 : Nat} {st : RefineSt n} (h : StOk n level (nontrivialFix cell1 st)) :
    StOk n level st := by
  rw [nontrivialFix] at h
  split at h
  · exact ⟨h.labSize, h.labOk, h.ptnSize, h.ptnEnd⟩
  · exact h

theorem length_redistC (cell1 cell2 : Nat) (s : CSt) :
    (redistC cell1 cell2 s).workperm.length = s.workperm.length ∧
      (redistC cell1 cell2 s).bucket.length = s.bucket.length := by
  rw [redistC]; exact length_placeC _ _ _ _ _ _

/-- **The nontrivial cell.** -/
theorem ntCellC_sim {inf level : Nat} (hb : Bounds inf level) {g ctx W s st cell1 cell2}
    (h : CellCtx n inf level g ctx W s st cell1 cell2) :
    Sim n inf level (ntCellC g (Graphs.words n) level cell1 cell2 s) (nontrivialCell ctx level W cell1 cell2 st) ∧
      (ntCellC g (Graphs.words n) level cell1 cell2 s).workset = s.workset := by
  have hlt := h.lt
  have hlt2 := h.lt2
  have hok := nontrivialCell_stOk (ctx := ctx) (workset := W) (cell1 := cell1) h.sim.ok hlt2
  obtain ⟨hr1, hcl, hbl, hmin, hmax, hcount, hbkt⟩ := countPassC_spec h
  have hcsl : (countsOf ctx st.lab W cell1 cell2).length = cell2 + 1 - cell1 := by simp [countsOf]
  have hcsle : ∀ x ∈ countsOf ctx st.lab W cell1 cell2, x ≤ n := by
    intro x hx; simp only [countsOf, List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; exact cardInter_le _ _
  have hcsne : countsOf ctx st.lab W cell1 cell2 ≠ [] := by
    intro he; rw [he] at hcsl; simp at hcsl; omega
  rw [ntCellC, nontrivialCell, ite_eq_right (show ¬((cell1 == cell2) = true) by simp; omega)]
  rw [nontrivialCell, ite_eq_right (show ¬((cell1 == cell2) = true) by simp; omega)] at hok
  generalize countPassC g (Graphs.words n) cell1 cell2 s = r at *
  obtain ⟨s1, bmin, bmax⟩ := r
  simp only at hr1 hcl hbl hmin hmax hcount hbkt ⊢
  generalize countsOf ctx st.lab W cell1 cell2 = cs at *
  have hhead : cs.headD 0 ∈ cs := by
    cases cs with
    | nil => exact absurd rfl hcsne
    | cons x _ => simp
  have hmn : ∀ x ∈ cs, bmin ≤ x := fun x hx => by rw [hmin]; exact foldl_min_le_mem _ _ _ hx
  have hmx : ∀ x ∈ cs, x ≤ bmax := fun x hx => by rw [hmax]; exact foldl_max_ge_mem _ _ _ hx
  have hbmax : bmax ≤ n := by
    rw [hmax]; rcases foldl_max_choice cs (cs.headD 0) with he | he
    · rw [he]; exact hcsle _ hhead
    · exact hcsle _ he
  have hle : bmin ≤ bmax := Nat.le_trans (hmn _ hhead) (hmx _ hhead)
  have hcv : countValues cs = (List.range (bmax + 1 - bmin)).map (bmin + ·) := by
    rw [countValues, ← hmin, ← hmax]
  rw [← hmin, ← hmax] at hok ⊢
  have hS1 : Sim n inf level s1 st := by rw [hr1]; exact h.sim.scratch _ _ _ hcl h.sim.wp hbl
  by_cases he : bmin = bmax
  · rw [ite_eq_left he, ite_eq_left (by simp [he])]
    exact ⟨hS1.mash _, by rw [hr1]⟩
  · rw [ite_eq_right he, ite_eq_right (by simpa using he)]
    rw [ite_eq_right (by simpa using he)] at hok
    rw [hcv] at hok ⊢
    -- the window scan
    have hsc := bscanC_sim hb cs cell1 cell2 bmin hcsl hlt2 (bmax + 1 - bmin) 0 cell1 (-1) s1 st hS1
      (by omega) (fun i hi => by simp only [Nat.add_zero]; exact hbkt _ (by omega) (by omega))
      (by
        simp only [Nat.add_zero]
        have : cs.countP (fun x => decide (x < bmin)) = 0 := by
          rw [List.countP_eq_zero]; intro x hx; have := hmn x hx; simp; omega
        omega)
    simp only [Nat.add_zero] at hsc
    obtain ⟨r1, r2, r3, r4, r5, -, r7⟩ := hsc
    generalize bscanC level cell1 cell2 (bmax + 1 - bmin) bmin cell1 (-1) s1 = s2 at *
    have hwl := windowScan_lab level cell1 cell2 cs ((List.range (bmax + 1 - bmin)).map (bmin + ·)) cell1 (-1) st
    generalize windowScan level cell1 cell2 cs ((List.range (bmax + 1 - bmin)).map (bmin + ·)) cell1 (-1) st = st2
      at *
    -- the redistribution
    have hs1lab : s1.lab = encI st.lab := by rw [hr1]; exact h.sim.lab
    have hplace := placeC_eq_fold cs bmin cell1 s2.count s2.lab
      (fun o ho => by rw [r3]; exact hcount o (by omega)) hmn (cell2 + 1 - cell1) 0 s2.workperm s2.bucket
      (by omega) (fun x hx => by rw [r1.bucket]; have := hmx x hx; omega)
      (fun x hx => by
        have hm : multOf cs (bmin + (x - bmin)) > 0 := by
          rw [show bmin + (x - bmin) = x by have := hmn x hx; omega, multOf]
          exact List.countP_pos_iff.mpr ⟨x, hx, by simp⟩
        have := r7 (x - bmin) (by have := hmx x hx; have := hmn x hx; omega) hm
        have e1 : bmin + (x - bmin) = x := by have := hmn x hx; omega
        simp only [e1] at this
        rw [this, placed_zero, Nat.add_zero, baseOff_eq_countP, List.toList_toArray]
        congr 2
        apply List.countP_congr; intro c hc
        have := hmn c hc; have := hmn x hx
        simp only [decide_eq_true_eq]; omega)
    simp only [Nat.add_zero] at hplace
    have hred : (redistC cell1 cell2 s2).lab = encI (writeSegment st2.lab cell1 (segmentOf st2.lab cell1 cs
        ((List.range (bmax + 1 - bmin)).map (bmin + ·)))) := by
      rw [redistC]
      dsimp only
      rw [hplace, r2, hs1lab]
      have e := redistribute_eq st.lab h.sim.ok.labSize cs cell1 cell2 bmin bmax hcsl hmn hmx hcv s2.workperm
        r1.wp
      rw [hcv] at e
      rw [e, hwl]
    obtain ⟨hl1, hl2⟩ := length_redistC cell1 cell2 s2
    have hX : Sim n inf level (redistC cell1 cell2 s2)
        { lab := writeSegment st2.lab cell1
              (segmentOf st2.lab cell1 cs (List.map (fun x => bmin + x) (List.range (bmax + 1 - bmin)))),
          ptn := st2.ptn, active := st2.active, numcells := st2.numcells, hint := st2.hint, maxpos := st2.maxpos,
          longcode := st2.longcode } :=
      { r1 with lab := hred, ok := stOk_of_fix hok, wp := hl1.trans r1.wp, bucket := hl2.trans r1.bucket }
    refine ⟨fixC_sim hX (by omega), ?_⟩
    have : (fixC cell1 (redistC cell1 cell2 s2)).workset = s2.workset := by
      rw [fixC]; split <;> rfl
    rw [this, r5, hr1]


end RefineModel

end LvccNautyProofs

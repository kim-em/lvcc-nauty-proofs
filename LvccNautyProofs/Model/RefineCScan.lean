/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.RefineCCount

/-!
# The nontrivial cell's window scan (naugraph.c 288-307)

With `bucket[v]` the multiplicity of `v` across the window, the C scan
replays `windowScan` (`bscanC_sim`) and leaves in `bucket[v]`, for each
nonempty group `v`, the group's first position `cell1 + #{counts < v}`.
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

namespace RefineModel

variable {n : Nat}

/-- Changing only the scratch arrays keeps `Sim`. -/
theorem Sim.scratch {inf level : Nat} {s : CSt} {st : RefineSt n} (h : Sim n inf level s st)
    (count workperm bucket : List Int) (hc : count.length = n) (hw : workperm.length = n)
    (hb : bucket.length = n + 2) :
    Sim n inf level { s with count, workperm, bucket } st :=
  { h with count := hc, wp := hw, bucket := hb }

theorem bstepC_sim {inf level : Nat} (hb : Bounds inf level) {s : CSt} {st : RefineSt n}
    (h : Sim n inf level s st) {cell1 cell2 i c1 c2 : Nat} {maxcell : Int} (hc1 : c1 < n) :
    Sim n inf level (bstepC level cell1 cell2 i c1 c2 maxcell s) (windowStep level cell1 cell2 i c1 c2 maxcell st) ∧
      (bstepC level cell1 cell2 i c1 c2 maxcell s).bucket = s.bucket.set i c1 ∧
      (bstepC level cell1 cell2 i c1 c2 maxcell s).lab = s.lab ∧
      (bstepC level cell1 cell2 i c1 c2 maxcell s).count = s.count ∧
      (bstepC level cell1 cell2 i c1 c2 maxcell s).workperm = s.workperm ∧
      (bstepC level cell1 cell2 i c1 c2 maxcell s).workset = s.workset := by
  have h0 : Sim n inf level { s with bucket := s.bucket.set i c1 } st :=
    { h with bucket := by rw [List.length_set]; exact h.bucket }
  have h1 := h0.mash (i + c1)
  have hm : ∀ {s' : CSt} {st' : RefineSt n}, Sim n inf level s' st' →
      Sim n inf level (if ((c2 - c1 : Nat) : Int) > maxcell then { s' with maxpos := c1 } else s')
        (if Int.ofNat (c2 - c1) > maxcell then { st' with maxpos := c1 } else st') := by
    intro s' st' hs
    by_cases hc : ((c2 - c1 : Nat) : Int) > maxcell
    · rw [ite_eq_left hc, ite_eq_left (by simpa using hc)]; exact hs.setMaxpos c1
    · rw [ite_eq_right hc, ite_eq_right (by simpa using hc)]; exact hs
  have ha : ∀ {s' : CSt} {st' : RefineSt n}, Sim n inf level s' st' →
      Sim n inf level
        (if c1 ≠ cell1 then
          let s := { s' with active := addElt s'.active c1 }
          let s := if c2 - c1 = 1 then { s with hint := c1 } else s
          { s with numcells := s.numcells + 1 }
        else s')
        (if (c1 != cell1) = true then
          let st := { st' with active := st'.active.insert c1, numcells := st'.numcells + 1 }
          if (c2 - c1 == 1) = true then { st with hint := c1 } else st
        else st') := by
    intro s' st' hs
    by_cases hc : c1 ≠ cell1
    · rw [ite_eq_left hc, ite_eq_left (by simpa using hc)]
      dsimp only
      by_cases hd : c2 - c1 = 1
      · rw [ite_eq_left hd, ite_eq_left (by simpa using hd)]
        exact ((hs.add hc1).setHint hc1).incr
      · rw [ite_eq_right hd, ite_eq_right (by simpa using hd)]
        exact (hs.add hc1).incr
    · rw [ite_eq_right hc, ite_eq_right (by simpa using hc)]; exact hs
  have hp : ∀ {s' : CSt} {st' : RefineSt n}, Sim n inf level s' st' →
      Sim n inf level (if c2 ≤ cell2 then { s' with ptn := s'.ptn.set (c2 - 1) level } else s')
        (if c2 ≤ cell2 then { st' with ptn := st'.ptn.set! (c2 - 1) level } else st') := by
    intro s' st' hs
    by_cases hc : c2 ≤ cell2
    · rw [ite_eq_left hc, ite_eq_left hc]; exact hs.setPtn hb _
    · rw [ite_eq_right hc, ite_eq_right hc]; exact hs
  refine ⟨?_, ?_⟩
  · rw [bstepC, windowStep]
    exact hp (ha (hm h1))
  · rw [bstepC]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> rfl

theorem bscanC_sim {inf level : Nat} (hb : Bounds inf level) (cs : List Nat) (cell1 cell2 bmin : Nat)
    (hN : cs.length = cell2 + 1 - cell1) (h2n : cell2 < n) :
    ∀ f j c1 (maxcell : Int) (s : CSt) (st : RefineSt n), Sim n inf level s st →
      bmin + j + f ≤ n + 2 →
      (∀ i, i < f → rd s.bucket (bmin + j + i) = (multOf cs (bmin + j + i) : Int)) →
      c1 = cell1 + cs.countP (fun x => decide (x < bmin + j)) →
      Sim n inf level (bscanC level cell1 cell2 f (bmin + j) c1 maxcell s)
          (windowScan level cell1 cell2 cs ((List.range f).map (bmin + j + ·)) c1 maxcell st) ∧
        (bscanC level cell1 cell2 f (bmin + j) c1 maxcell s).lab = s.lab ∧
        (bscanC level cell1 cell2 f (bmin + j) c1 maxcell s).count = s.count ∧
        (bscanC level cell1 cell2 f (bmin + j) c1 maxcell s).workperm = s.workperm ∧
        (bscanC level cell1 cell2 f (bmin + j) c1 maxcell s).workset = s.workset ∧
        (∀ p, p < bmin + j → rd (bscanC level cell1 cell2 f (bmin + j) c1 maxcell s).bucket p = rd s.bucket p) ∧
        (∀ i, i < f → multOf cs (bmin + j + i) > 0 →
          rd (bscanC level cell1 cell2 f (bmin + j) c1 maxcell s).bucket (bmin + j + i) =
            ((cell1 + cs.countP (fun x => decide (x < bmin + j + i)) : Nat) : Int))
  | 0, j, c1, maxcell, s, st, h, _, _, _ => by
    rw [bscanC, show ((List.range 0).map (bmin + j + ·)) = [] from rfl, windowScan]
    exact ⟨h, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun i hi => absurd hi (by omega)⟩
  | f + 1, j, c1, maxcell, s, st, h, hW, hbk, hc1 => by
    rw [bscanC, List.range_succ_eq_map, List.map_cons, windowScan, List.map_map]
    have hmap : List.map ((fun x => bmin + j + x) ∘ Nat.succ) (List.range f) =
        (List.range f).map (bmin + (j + 1) + ·) :=
      List.map_congr_left fun i _ => by simp only [Function.comp, Nat.succ_eq_add_one]; omega
    rw [hmap]
    have hb0 := hbk 0 (by omega)
    simp only [Nat.add_zero] at hb0 ⊢
    rw [hb0]
    have hlt : cs.countP (fun x => decide (x < bmin + (j + 1))) =
        cs.countP (fun x => decide (x < bmin + j)) + multOf cs (bmin + j) := by
      rw [show bmin + (j + 1) = bmin + j + 1 by omega]; exact countP_lt_succ (fun x => x) (bmin + j) cs
    have hle : cs.countP (fun x => decide (x < bmin + (j + 1))) ≤ cs.length := List.countP_le_length
    have hbk' : ∀ i, i < f → rd s.bucket (bmin + (j + 1) + i) = (multOf cs (bmin + (j + 1) + i) : Int) := by
      intro i hi; have := hbk (i + 1) (by omega); rw [show bmin + j + (i + 1) = bmin + (j + 1) + i by omega] at this
      exact this
    by_cases hm : multOf cs (bmin + j) > 0
    · rw [ite_eq_left (by omega), ite_eq_left hm, Int.toNat_natCast]
      have hc1n : c1 < n := by
        rw [hc1]; omega
      obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩ := bstepC_sim hb h (cell1 := cell1) (cell2 := cell2) (i := bmin + j)
        (c2 := c1 + multOf cs (bmin + j)) (maxcell := maxcell) hc1n
      have hlen : (bstepC level cell1 cell2 (bmin + j) c1 (c1 + multOf cs (bmin + j)) maxcell s).bucket.length
          = n + 2 := hs1.bucket
      obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := bscanC_sim hb cs cell1 cell2 bmin hN h2n f (j + 1)
        (c1 + multOf cs (bmin + j)) _ _ _ hs1 (by omega)
        (fun i hi => by rw [hs2, rd_set_ne _ (by omega)]; exact hbk' i hi)
        (by rw [hc1]; omega)
      rw [show bmin + j + 1 = bmin + (j + 1) by omega]
      simp only [Int.ofNat_eq_natCast, Nat.add_sub_cancel_left] at r1 ⊢
      refine ⟨r1, by rw [r2, hs3], by rw [r3, hs4], by rw [r4, hs5], by rw [r5, hs6], fun p hp => ?_,
        fun i hi hmi => ?_⟩
      · rw [r6 p (by omega), hs2, rd_set_ne _ (by omega)]
      · by_cases hi0 : i = 0
        · subst hi0
          simp only [Nat.add_zero]
          rw [r6 _ (by omega), hs2, rd_set_self _ (by rw [h.bucket]; omega), hc1]
        · have := r7 (i - 1) (by omega) (by rw [show bmin + (j + 1) + (i - 1) = bmin + j + i by omega]; exact hmi)
          rw [show bmin + (j + 1) + (i - 1) = bmin + j + i by omega] at this
          exact this
    · rw [ite_eq_right (by omega), ite_eq_right hm]
      obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := bscanC_sim hb cs cell1 cell2 bmin hN h2n f (j + 1)
        c1 maxcell s st h (by omega) hbk' (by rw [hc1]; omega)
      rw [show bmin + j + 1 = bmin + (j + 1) by omega]
      refine ⟨r1, r2, r3, r4, r5, fun p hp => r6 p (by omega), fun i hi hmi => ?_⟩
      by_cases hi0 : i = 0
      · subst hi0; simp only [Nat.add_zero] at hmi; omega
      · have := r7 (i - 1) (by omega) (by rw [show bmin + (j + 1) + (i - 1) = bmin + j + i by omega]; exact hmi)
        rw [show bmin + (j + 1) + (i - 1) = bmin + j + i by omega] at this
        exact this

end RefineModel

end LvccNautyProofs

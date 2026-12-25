/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.RefineCScan

/-!
# The nontrivial cell's redistribution (naugraph.c 308-310)

With `bucket[v]` each group's first position, the C placement loop writes
member `o` into `workperm` at `cell1 + destOff o`, HexGraphIso's scatter
destination (`placeC_eq_fold`). The scatter is a bijection onto the cell, so
copying `workperm[cell1..cell2]` back gives the same `lab` as HexGraphIso's
in-place scatter, whatever `workperm` held (`copy_place_eq`).
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

namespace RefineModel

/-! ## Folds of writes -/

/-- `List.set` at `d k` of `v k` for each `k` of `ks`. -/
def foldSet (d : Nat → Nat) (v : Nat → Int) (ks : List Nat) (l : List Int) : List Int :=
  ks.foldl (fun a k => a.set (d k) (v k)) l

theorem foldSet_cons (d : Nat → Nat) (v : Nat → Int) (k : Nat) (ks : List Nat) (l : List Int) :
    foldSet d v (k :: ks) l = foldSet d v ks (l.set (d k) (v k)) := rfl

theorem length_foldSet (d : Nat → Nat) (v : Nat → Int) :
    ∀ (ks : List Nat) (l : List Int), (foldSet d v ks l).length = l.length
  | [], _ => rfl
  | k :: ks, l => by rw [foldSet, List.foldl_cons, ← foldSet, length_foldSet d v ks, List.length_set]

theorem rd_foldSet_miss (d : Nat → Nat) (v : Nat → Int) :
    ∀ (ks : List Nat) (l : List Int) (p : Nat), (∀ k ∈ ks, d k ≠ p) → rd (foldSet d v ks l) p = rd l p
  | [], _, _, _ => rfl
  | k :: ks, l, p, h => by
    rw [foldSet, List.foldl_cons, ← foldSet, rd_foldSet_miss d v ks _ p (fun k' hk' => h k' (by simp [hk'])),
      rd_set_ne _ (h k (by simp))]

theorem rd_foldSet_hit (d : Nat → Nat) (v : Nat → Int) :
    ∀ (ks : List Nat) (l : List Int) (k : Nat), k ∈ ks → (∀ k' ∈ ks, d k' = d k → k' = k) → ks.Nodup →
      d k < l.length → rd (foldSet d v ks l) (d k) = v k
  | [], _, _, hk, _, _, _ => absurd hk (by simp)
  | k0 :: ks, l, k, hk, hinj, hnd, hl => by
    rw [foldSet, List.foldl_cons, ← foldSet]
    rcases List.mem_cons.mp hk with rfl | hk'
    · rw [rd_foldSet_miss d v ks _ _ (fun k' hk' he => ?_), rd_set_self _ hl]
      have := hinj k' (by simp [hk']) he
      subst this
      exact (List.nodup_cons.mp hnd).1 hk'
    · exact rd_foldSet_hit d v ks _ k hk' (fun k' hk'' he => hinj k' (by simp [hk'']) he)
        (List.nodup_cons.mp hnd).2 (by rw [List.length_set]; exact hl)

/-- Hex's fold of `set!`s, encoded. -/
theorem encI_foldl_set! (D V : Nat → Nat) :
    ∀ (ks : List Nat) (A : Array Nat),
      encI (ks.foldl (fun a k => a.set! (D k) (V k)) A) = foldSet D (fun k => (V k : Int)) ks (encI A)
  | [], _ => rfl
  | k :: ks, A => by
    rw [List.foldl_cons, foldSet, List.foldl_cons, ← foldSet, encI_foldl_set! D V ks, encI_set]

theorem list_ext_rd {l1 l2 : List Int} (hl : l1.length = l2.length) (h : ∀ p, p < l1.length → rd l1 p = rd l2 p) :
    l1 = l2 := by
  apply List.ext_getElem hl
  intro p h1 h2
  have := h p h1
  rw [rd, rd, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] at this
  exact this

/-! ## The copy loop -/

theorem length_copyC (wp : List Int) : ∀ f i (lab : List Int), (copyC wp f i lab).length = lab.length
  | 0, _, _ => rfl
  | f + 1, i, lab => by rw [copyC, length_copyC wp f, List.length_set]

theorem rd_copyC (wp : List Int) :
    ∀ f i (lab : List Int) p, p < lab.length →
      rd (copyC wp f i lab) p = if i ≤ p ∧ p < i + f then rd wp p else rd lab p
  | 0, i, lab, p, _ => by rw [copyC, ite_eq_right (by omega)]
  | f + 1, i, lab, p, hp => by
    rw [copyC, rd_copyC wp f (i + 1) _ p (by rw [List.length_set]; exact hp), rd_set]
    by_cases h1 : i + 1 ≤ p ∧ p < i + 1 + f
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : i = p
      · subst h2; rw [ite_eq_left ⟨rfl, hp⟩, ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega)]
        by_cases h3 : i ≤ p ∧ p < i + (f + 1)
        · omega
        · rw [ite_eq_right h3]

/-! ## The placement loop -/

theorem length_placeC (count lab : List Int) :
    ∀ f i (wp b : List Int), (placeC count lab f i wp b).1.length = wp.length ∧
      (placeC count lab f i wp b).2.length = b.length
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | f + 1, i, wp, b => by
    rw [placeC]
    obtain ⟨h1, h2⟩ := length_placeC count lab f (i + 1) (wp.set _ _) (b.set _ _)
    rw [h1, h2, List.length_set, List.length_set]; exact ⟨rfl, rfl⟩

/-- **The placement** writes member `o` at `cell1 + destOff o`. -/
theorem placeC_eq_fold (cs : List Nat) (bmin cell1 : Nat) (count lab : List Int)
    (hcount : ∀ o, o < cs.length → rd count (cell1 + o) = (cs[o]! : Int))
    (hmin : ∀ x ∈ cs, bmin ≤ x) :
    ∀ f o0 (wp b : List Int), o0 + f ≤ cs.length → (∀ x ∈ cs, x < b.length) →
      (∀ x ∈ cs, rd b x = ((cell1 + baseOff cs.toArray bmin (x - bmin) + placed cs.toArray bmin o0 (x - bmin) : Nat)
        : Int)) →
      (placeC count lab f (cell1 + o0) wp b).1 =
        foldSet (fun k => cell1 + destOff cs.toArray bmin k) (fun k => rd lab (cell1 + k))
          ((List.range f).map (o0 + ·)) wp
  | 0, _, _, _, _, _, _ => by rw [placeC]; rfl
  | f + 1, o0, wp, b, hf, hbl, hb => by
    rw [placeC, List.range_succ_eq_map, List.map_cons, List.map_map]
    dsimp only
    have hx : cs[o0]! ∈ cs := by rw [getElem!_pos cs o0 (by omega)]; exact List.getElem_mem _
    rw [hcount o0 (by omega), Int.toNat_natCast, hb _ hx, Int.toNat_natCast]
    have hcA : cs.toArray[o0]! = cs[o0]! := List.getElem!_toArray
    have e := placeC_eq_fold cs bmin cell1 count lab hcount hmin f (o0 + 1)
    rw [show cell1 + o0 + 1 = cell1 + (o0 + 1) by omega]
    rw [e _ _ (by omega) (fun x hx' => by rw [List.length_set]; exact hbl x hx')]
    · rw [foldSet_cons]; simp only [Nat.add_zero]
      have hd : cell1 + baseOff cs.toArray bmin (cs[o0]! - bmin) + placed cs.toArray bmin o0 (cs[o0]! - bmin) =
          cell1 + destOff cs.toArray bmin o0 := by rw [destOff, hcA]; omega
      rw [hd]
      congr 1
      apply List.map_congr_left; intro k _; simp only [Function.comp, Nat.succ_eq_add_one]; omega
    · intro x hx'
      rw [rd_set, placed_succ, hcA]
      by_cases hxe : cs[o0]! = x
      · subst hxe
        rw [ite_eq_left ⟨rfl, hbl _ hx⟩, ite_eq_left (by simp)]
        push_cast; omega
      · rw [ite_eq_right (by omega), hb x hx', ite_eq_right (by
          have := hmin x hx'; have := hmin _ hx; simp only [beq_iff_eq]; omega)]
        simp

end RefineModel

end LvccNautyProofs

namespace LvccNautyProofs.RefineModel

open TrackerTheorems Hex.GraphIso.Nauty

/-- **The redistribution**: the C placement into `workperm` and the copy back
give HexGraphIso's stable counting sort of the cell, whatever `workperm`
held. -/
theorem redistribute_eq {n : Nat} (L : Array Nat) (hL : L.size = n) (cs : List Nat) (cell1 cell2 bmin bmax : Nat)
    (hN : cs.length = cell2 + 1 - cell1) (hmin : ∀ x ∈ cs, bmin ≤ x)
    (hmax : ∀ x ∈ cs, x ≤ bmax)
    (hcv : countValues cs = (List.range (bmax + 1 - bmin)).map (bmin + ·)) (wp : List Int) (hwp : wp.length = n) :
    copyC (foldSet (fun k => cell1 + destOff cs.toArray bmin k) (fun k => rd (encI L) (cell1 + k))
        ((List.range (cell2 + 1 - cell1)).map (0 + ·)) wp) (cell2 + 1 - cell1) cell1 (encI L) =
      encI (writeSegment L cell1 (segmentOf L cell1 cs (countValues cs))) := by
  have hmap : (List.range (cell2 + 1 - cell1)).map (0 + ·) = List.range (cell2 + 1 - cell1) := by
    simp only [Nat.zero_add, List.map_id']
  rw [hmap]
  have hsz : cs.toArray.size = (cell2 + 1 - cell1) := by rw [List.size_toArray, hN]
  have hget : ∀ q, cs.toArray[q]! = cs[q]! := fun q => List.getElem!_toArray
  have hmem : ∀ q, q < cs.length → cs[q]! ∈ cs := fun q hq => by
    rw [getElem!_pos cs q hq]; exact List.getElem_mem _
  have hbd : ∀ q, q < cs.toArray.size → cs.toArray[q]! - bmin < (bmax + 1 - bmin) := by
    intro q hq; rw [hget]; rw [hsz] at hq
    have := hmin _ (hmem q (by omega)); have := hmax _ (hmem q (by omega)); omega
  have hmn : ∀ q, q < cs.toArray.size → bmin ≤ cs.toArray[q]! := by
    intro q hq; rw [hget]; rw [hsz] at hq; exact hmin _ (hmem q (by omega))
  -- HexGraphIso's side as a fold of writes
  let members : Array Nat := ((List.range (cell2 + 1 - cell1)).map fun o => L[cell1 + o]!).toArray
  let starts : Array Nat := ((List.range (bmax + 1 - bmin)).map fun w => cell1 + baseOff cs.toArray bmin w).toArray
  have hmembers : ∀ o, o < cs.toArray.size → members[o]! = L[cell1 + o]! := by
    intro o ho; rw [hsz] at ho
    simp only [members, List.getElem!_toArray]
    rw [getElem!_pos _ o (by simp; omega), List.getElem_map, List.getElem_range]
  have hss : starts.size = (bmax + 1 - bmin) := by simp [starts]
  have hs0 : ∀ w, w < (bmax + 1 - bmin) → starts[w]! = cell1 + baseOff cs.toArray bmin w := by
    intro w hw
    simp only [starts, List.getElem!_toArray]
    rw [getElem!_pos _ w (by simp; omega), List.getElem_map, List.getElem_range]
  have hW := ntcPlace_eq_writeSegment L cs.toArray members cell1 bmin (bmax + 1 - bmin) hmn hbd (by rw [List.toList_toArray, hcv])
    hmembers starts hss hs0
  rw [List.toList_toArray] at hW
  rw [← hW, ntcPlace_eq_fold cs.toArray members bmin (fun w => cell1 + baseOff cs.toArray bmin w) _ 0 L starts
    (fun w hw => by rw [hs0 w (by omega), placed_zero, Nat.add_zero]) (fun o _ ho => by rw [hss]; exact hbd o (by omega)),
    encI_foldl_set!, hsz]
  have hdest : ∀ k, dest cs.toArray bmin (fun w => cell1 + baseOff cs.toArray bmin w) k =
      cell1 + destOff cs.toArray bmin k := by
    intro k; rw [dest, destOff]; omega
  simp only [Nat.zero_add, hdest]
  -- position by position
  apply list_ext_rd (by rw [length_copyC, length_foldSet])
  intro p hp
  rw [length_copyC, length_encI, hL] at hp
  rw [rd_copyC _ _ _ _ _ (by rw [length_encI, hL]; exact hp)]
  have hinj : ∀ k ∈ List.range (cell2 + 1 - cell1), ∀ k' ∈ List.range (cell2 + 1 - cell1), cell1 + destOff cs.toArray bmin k' =
      cell1 + destOff cs.toArray bmin k → k' = k := by
    intro k hk k' hk' he
    rw [List.mem_range] at hk hk'
    refine Classical.byContradiction fun hne => destOff_inj cs.toArray bmin (by omega) (by omega) hne (by omega)
  by_cases hin : cell1 ≤ p ∧ p < cell1 + (cell2 + 1 - cell1)
  · rw [ite_eq_left hin]
    obtain ⟨o, ho, hdo⟩ := destOff_surj cs.toArray bmin (bmax + 1 - bmin) hbd (p - cell1) (by omega)
    have hp' : p = cell1 + destOff cs.toArray bmin o := by omega
    rw [hp', rd_foldSet_hit _ _ _ _ o (List.mem_range.mpr (by omega)) (hinj o (List.mem_range.mpr (by omega)))
        List.nodup_range (by omega),
      rd_foldSet_hit _ _ _ _ o (List.mem_range.mpr (by omega)) (hinj o (List.mem_range.mpr (by omega)))
        List.nodup_range (by rw [length_encI]; omega),
      rd_encI, hmembers o ho]
  · rw [ite_eq_right hin, rd_foldSet_miss]
    intro k hk he
    rw [List.mem_range] at hk
    have := destOff_lt cs.toArray bmin (bmax + 1 - bmin) hbd k (by omega)
    omega

end LvccNautyProofs.RefineModel

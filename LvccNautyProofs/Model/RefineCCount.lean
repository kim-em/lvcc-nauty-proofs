/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.RefineCWalk

/-!
# The nontrivial cell's counts pass (naugraph.c 260-282)

The C pass computes each member's count into `count`, the extrema `bmin`
and `bmax`, and in `bucket[bmin..bmax]` the multiplicity of each value,
zeroing the window as it widens (`zeroDown`, `zeroUp`). Whatever `bucket`
held on entry, after the pass `bucket[v]` for `v` in the window is the
multiplicity of `v` (`countPass_spec`): the window initialisation HexGraphIso
replaces by a fresh zeroed array is unobservable.
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

namespace RefineModel

theorem length_zeroDown (cnt : Nat) : ∀ f b bm, (zeroDown cnt f b bm).1.length = b.length
  | 0, _, _ => rfl
  | f + 1, b, bm => by
    rw [zeroDown]; split
    · rw [length_zeroDown cnt f, List.length_set]
    · rfl

theorem zeroDown_spec (c : Nat) :
    ∀ f (b : List Int) bm, c < b.length → bm ≤ b.length → bm ≤ f →
      (zeroDown c f b bm).2 = min bm c ∧
      ∀ v, rd (zeroDown c f b bm).1 v = if c ≤ v ∧ v < bm then 0 else rd b v
  | 0, b, bm, _, _, hf => by
    rw [zeroDown]; obtain rfl : bm = 0 := by omega
    exact ⟨by rw [Nat.min_def]; split <;> omega, fun v => by rw [ite_eq_right (by omega)]⟩
  | f + 1, b, bm, hcb, hbm, hf => by
    rw [zeroDown]
    by_cases h : bm > c
    · rw [ite_eq_left h]
      obtain ⟨h1, h2⟩ := zeroDown_spec c f (b.set (bm - 1) 0) (bm - 1) (by rw [List.length_set]; exact hcb)
        (by rw [List.length_set]; omega) (by omega)
      refine ⟨by rw [h1, Nat.min_def, Nat.min_def]; split <;> split <;> omega, fun v => ?_⟩
      rw [h2, rd_set]
      by_cases hv : c ≤ v ∧ v < bm - 1
      · rw [ite_eq_left hv, ite_eq_left (by omega)]
      · rw [ite_eq_right hv]
        by_cases hv' : v = bm - 1
        · subst hv'; rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_left (by omega)]
        · rw [ite_eq_right (by omega)]
          by_cases hv2 : c ≤ v ∧ v < bm
          · omega
          · rw [ite_eq_right hv2]
    · rw [ite_eq_right h]
      exact ⟨by rw [Nat.min_def]; split <;> omega, fun v => by rw [ite_eq_right (by omega)]⟩

theorem length_zeroUp (cnt : Nat) : ∀ f b bm, (zeroUp cnt f b bm).1.length = b.length
  | 0, _, _ => rfl
  | f + 1, b, bm => by
    rw [zeroUp]; split
    · rw [length_zeroUp cnt f, List.length_set]
    · rfl

theorem zeroUp_spec (c : Nat) :
    ∀ f (b : List Int) bm, c < b.length → c ≤ f + bm →
      (zeroUp c f b bm).2 = max bm c ∧
      ∀ v, rd (zeroUp c f b bm).1 v = if bm < v ∧ v ≤ c then 0 else rd b v
  | 0, b, bm, _, hf => by
    rw [zeroUp]
    exact ⟨by rw [Nat.max_def]; split <;> omega, fun v => by rw [ite_eq_right (by omega)]⟩
  | f + 1, b, bm, hcb, hf => by
    rw [zeroUp]
    by_cases h : bm < c
    · rw [ite_eq_left h]
      obtain ⟨h1, h2⟩ := zeroUp_spec c f (b.set (bm + 1) 0) (bm + 1) (by rw [List.length_set]; exact hcb)
        (by omega)
      refine ⟨by rw [h1, Nat.max_def, Nat.max_def]; split <;> split <;> omega, fun v => ?_⟩
      rw [h2, rd_set]
      by_cases hv : bm + 1 < v ∧ v ≤ c
      · rw [ite_eq_left hv, ite_eq_left (by omega)]
      · rw [ite_eq_right hv]
        by_cases hv' : v = bm + 1
        · subst hv'; rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_left (by omega)]
        · rw [ite_eq_right (by omega)]
          by_cases hv2 : bm < v ∧ v ≤ c
          · omega
          · rw [ite_eq_right hv2]
    · rw [ite_eq_right h]
      exact ⟨by rw [Nat.max_def]; split <;> omega, fun v => by rw [ite_eq_right (by omega)]⟩

/-- The counts of the first `k` members of the cell at `cell1`, as `cf`
gives them. -/
def vals (cf : Nat → Nat) (cell1 k : Nat) : List Nat := (List.range k).map fun o => cf (cell1 + o)

theorem vals_succ (cf : Nat → Nat) (cell1 k : Nat) : vals cf cell1 (k + 1) = vals cf cell1 k ++ [cf (cell1 + k)] := by
  rw [vals, vals, List.range_succ, List.map_append]; rfl

theorem multOf_append (l : List Nat) (x v : Nat) : multOf (l ++ [x]) v = multOf l v + (if x = v then 1 else 0) := by
  rw [multOf, multOf, List.countP_append, List.countP_singleton]; simp

/-- The counts pass's invariant after `k ≥ 1` members. -/
structure CInv (n : Nat) (cf : Nat → Nat) (cell1 k : Nat) (acc : List Int × List Int × Nat × Nat) : Prop where
  clen : acc.1.length = n
  ccell : ∀ o, o < k → rd acc.1 (cell1 + o) = (cf (cell1 + o) : Int)
  blen : acc.2.1.length = n + 2
  bmin : acc.2.2.1 = (vals cf cell1 k).foldl Nat.min (cf cell1)
  bmax : acc.2.2.2 = (vals cf cell1 k).foldl Nat.max (cf cell1)
  bkt : ∀ v, acc.2.2.1 ≤ v → v ≤ acc.2.2.2 → rd acc.2.1 v = (multOf (vals cf cell1 k) v : Int)

theorem CInv.mem_window {n : Nat} {cf : Nat → Nat} {cell1 k : Nat} {acc} (h : CInv n cf cell1 k acc) {x : Nat}
    (hx : x ∈ vals cf cell1 k) : acc.2.2.1 ≤ x ∧ x ≤ acc.2.2.2 := by
  rw [h.bmin, h.bmax]
  exact ⟨foldl_min_le_mem _ _ _ hx, foldl_max_ge_mem _ _ _ hx⟩

theorem multOf_zero_of_out {l : List Nat} {v : Nat} (h : ∀ x ∈ l, x ≠ v) : multOf l v = 0 := by
  rw [multOf, List.countP_eq_zero]; intro x hx; simp [h x hx]

theorem countLoop_spec {n : Nat} (g : List (List (BitVec 64))) (m : Nat) (ws : List (BitVec 64)) (lab : List Int)
    (cell1 : Nat) (cf : Nat → Nat) (hcf : ∀ i, cntC g m ws (rd lab i).toNat = cf i)
    (hbd : ∀ o, cf (cell1 + o) ≤ n) :
    ∀ f k acc, 1 ≤ k → cell1 + k + f ≤ n → CInv n cf cell1 k acc →
      CInv n cf cell1 (k + f) (countLoop g m ws lab f (cell1 + k) acc)
  | 0, k, acc, _, _, h => by rw [countLoop]; exact h
  | f + 1, k, ⟨count, bucket, bmin, bmax⟩, hk, hN, h => by
    rw [countLoop]
    dsimp only
    rw [hcf]
    have e := countLoop_spec g m ws lab cell1 cf hcf hbd f (k + 1)
    rw [show cell1 + k + 1 = cell1 + (k + 1) by omega, show k + (f + 1) = k + 1 + f by omega]
    apply e _ (by omega) (by omega)
    have hc := hbd k
    generalize hcdef : cf (cell1 + k) = c at hc
    have hbl : c < bucket.length := by rw [h.blen]; omega
    have hbm : bmin ≤ bucket.length := by
      have h0 := h.mem_window (x := cf (cell1 + 0)) (by rw [vals]; exact List.mem_map.mpr ⟨0, by simp; omega, rfl⟩)
      have := hbd 0
      change bmin ≤ _ ∧ _ ≤ bmax at h0
      rw [h.blen]; omega
    obtain ⟨d1, d2⟩ := zeroDown_spec c bmin bucket bmin hbl hbm (Nat.le_refl _)
    have hbl1 : c < (zeroDown c bmin bucket bmin).1.length := by rw [length_zeroDown]; exact hbl
    obtain ⟨u1, u2⟩ := zeroUp_spec c c (zeroDown c bmin bucket bmin).1 bmax hbl1 (by omega)
    have hle : bmin ≤ bmax := by
      have := h.mem_window (x := cf (cell1 + 0)) (by rw [vals]; exact List.mem_map.mpr ⟨0, by simp; omega, rfl⟩)
      change bmin ≤ _ ∧ _ ≤ bmax at this
      exact Nat.le_trans this.1 this.2
    have hvs := vals_succ cf cell1 k
    rw [hcdef] at hvs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_set]; exact h.clen
    · intro o ho
      simp only
      rw [rd_set]
      by_cases hok : o = k
      · subst hok; rw [ite_eq_left ⟨rfl, by rw [h.clen]; omega⟩, hcdef]
      · rw [ite_eq_right (by omega)]; exact h.ccell o (by omega)
    · simp only [List.length_set, length_zeroUp, length_zeroDown]; exact h.blen
    · simp only; rw [d1, hvs, List.foldl_append, List.foldl_cons, List.foldl_nil, ← h.bmin]
    · simp only; rw [u1, hvs, List.foldl_append, List.foldl_cons, List.foldl_nil, ← h.bmax]
    · intro v hv1 hv2
      simp only at hv1 hv2
      rw [d1] at hv1; rw [u1] at hv2
      rw [hvs, multOf_append, rd_set]
      have hb2 : rd (zeroUp c c (zeroDown c bmin bucket bmin).1 bmax).1 v = (multOf (vals cf cell1 k) v : Int) := by
        rw [u2, d2]
        by_cases hin : bmin ≤ v ∧ v ≤ bmax
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact h.bkt v hin.1 hin.2
        · have hz : multOf (vals cf cell1 k) v = 0 := multOf_zero_of_out fun x hx hxv => by
            have := h.mem_window hx; change bmin ≤ x ∧ x ≤ bmax at this; subst hxv; omega
          rw [hz]
          by_cases hup : bmax < v ∧ v ≤ c
          · rw [ite_eq_left hup]; rfl
          · rw [ite_eq_right hup, ite_eq_left (by omega)]; rfl
      by_cases hcv : c = v
      · subst hcv
        rw [ite_eq_left ⟨rfl, by rw [length_zeroUp, length_zeroDown]; exact hbl⟩, hb2, ite_eq_left rfl]
        push_cast; rfl
      · rw [ite_eq_right (by omega), hb2, ite_eq_right hcv]; simp

/-- The first member's step (naugraph.c 260-268) starts the invariant. -/
theorem cinv_one {n : Nat} (cf : Nat → Nat) (cell1 : Nat) (count bucket : List Int) (hc : count.length = n)
    (hb : bucket.length = n + 2) (h1 : cell1 < n) (hbd : cf cell1 ≤ n) :
    CInv n cf cell1 1 (count.set cell1 (cf cell1 : Int), bucket.set (cf cell1) 1, cf cell1, cf cell1) := by
  have hv : vals cf cell1 1 = [cf cell1] := by simp [vals]
  refine ⟨by simp [hc], fun o ho => ?_, by simp [hb], by rw [hv]; simp, by rw [hv]; simp, fun v h1' h2' => ?_⟩
  · obtain rfl : o = 0 := by omega
    simp only [Nat.add_zero]; rw [rd_set_self _ (by rw [hc]; exact h1)]
  · obtain rfl : v = cf cell1 := by simp only at h1' h2'; omega
    simp only; rw [rd_set_self _ (by rw [hb]; omega), hv]; simp [multOf]

end RefineModel

end LvccNautyProofs

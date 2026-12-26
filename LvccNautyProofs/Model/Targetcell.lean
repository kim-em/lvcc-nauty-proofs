/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Cells
import LvccNautyProofs.Spec.Specs

/-!
# `targetcell`'s last branch, as the C scans it

Past `tc_level`, nauty's `targetcell` (naugraph.c:621-635) runs

```c
for (i = 0; i < n && ptn[i] <= level; ++i) {}
return (i == n ? 0 : i);
```

HexGraphIso's model takes the first nonsingleton cell of `cells ptn level n`.
The two agree (`targetcell_scan`): every cell before the first open entry
is a singleton, so the cells start at `0, 1, …` up to it.
-/

namespace LvccNautyProofs

open Hex.GraphIso.Nauty

theorem cellEnd_ne_of_open {ptn : Array Nat} {level i : Nat} (hi : i < ptn.size) (ho : ptn[i]! > level) :
    cellEnd ptn level i ≠ i := by
  rw [cellEnd_succ_of_open hi ho]
  have := le_cellEnd ptn level (i + 1); omega

theorem cells_go_find_scan {ptn : Array Nat} {level n i : Nat} (hs : ptn.size = n) (hin : i ≤ n)
    (hlo : ∀ j, j < i → ¬ ptn[j]! > level) (hst : i = n ∨ ptn[i]! > level) :
    ∀ fuel c, c ≤ i → n ≤ fuel + c →
      (cells.go ptn level n fuel c).find? (fun (p : Nat × Nat) => decide (p.1 ≠ p.2)) =
        if i = n then none else some (i, cellEnd ptn level i) := by
  intro fuel
  induction fuel with
  | zero =>
    intro c hc hf
    have : i = n := by omega
    simp [cells.go, this]
  | succ f ih =>
    intro c hc hf
    rw [cells.go]
    by_cases hcn : c < n
    · simp only [hcn, ↓reduceIte]
      by_cases hci : c < i
      · have hcl := hlo c hci
        have he : cellEnd ptn level c = c := cellEnd_of_closed (by omega) hcl
        rw [List.find?_cons_of_neg (by simp [he])]
        rw [he]; exact ih (c + 1) (by omega) (by omega)
      · have hce : c = i := by omega
        subst hce
        have ho : ptn[c]! > level := hst.resolve_left (by omega)
        rw [List.find?_cons_of_pos (by simpa using (cellEnd_ne_of_open (by omega) ho).symm)]
        simp; omega
    · simp only [hcn, ↓reduceIte]
      have : i = n := by omega
      simp [this]

/-- **`targetcell`'s scan**: for the scan's stop `i` (every entry before it
closed, and `i = n` or `ptn[i]` open), the model's first nonsingleton cell is
`i == n ? 0 : i`. -/
theorem targetcell_scan {ptn : Array Nat} {level n i : Nat} (hs : ptn.size = n) (hin : i ≤ n)
    (hlo : ∀ j, j < i → ¬ ptn[j]! > level) (hst : i = n ∨ ptn[i]! > level) :
    (match (cells ptn level n).find? (fun (c1, c2) => c1 ≠ c2) with
      | some (c1, _) => c1
      | none => 0) = if i = n then 0 else i := by
  have h := cells_go_find_scan hs hin hlo hst n 0 (by omega) (by omega)
  unfold cells
  have e : (fun (p : Nat × Nat) => decide (p.1 ≠ p.2)) = (fun (x : Nat × Nat) => match x with | (c1, c2) => decide (c1 ≠ c2)) := by
    funext p; rfl
  rw [← e, h]
  by_cases hi : i = n <;> simp [hi]

/-- `targetcell` past `tc_level`, with the hint not taken. -/
theorem targetcell_deep {n : Nat} (ctx : Ctx n) (lab ptn : Array Nat) (level tcLevel : Nat) (hint : Int) {i : Nat}
    (hh : ¬ (hint ≥ 0 ∧ ptn[hint.toNat]! > level ∧ (hint == 0 ∨ ptn[hint.toNat - 1]! ≤ level)))
    (hl : ¬ level ≤ tcLevel) (hs : ptn.size = n) (hin : i ≤ n)
    (hlo : ∀ j, j < i → ¬ ptn[j]! > level) (hst : i = n ∨ ptn[i]! > level) :
    targetcell ctx lab ptn level tcLevel hint = if i = n then 0 else i := by
  unfold targetcell
  simp only [hh, hl, ↓reduceIte]
  exact targetcell_scan hs hin hlo hst

/-- `targetcell` with the hint taken. -/
theorem targetcell_hint {n : Nat} (ctx : Ctx n) (lab ptn : Array Nat) (level tcLevel : Nat) (hint : Int)
    (hh : hint ≥ 0 ∧ ptn[hint.toNat]! > level ∧ (hint == 0 ∨ ptn[hint.toNat - 1]! ≤ level)) :
    targetcell ctx lab ptn level tcLevel hint = hint.toNat := by
  unfold targetcell; rw [if_pos hh]

/-- `targetcell` up to `tc_level`, with the hint not taken. -/
theorem targetcell_best {n : Nat} (ctx : Ctx n) (lab ptn : Array Nat) (level tcLevel : Nat) (hint : Int)
    (hh : ¬ (hint ≥ 0 ∧ ptn[hint.toNat]! > level ∧ (hint == 0 ∨ ptn[hint.toNat - 1]! ≤ level)))
    (hl : level ≤ tcLevel) : targetcell ctx lab ptn level tcLevel hint = bestcell ctx lab ptn level := by
  unfold targetcell; simp only [hh, hl, ↓reduceIte]

/-- **The hint test** as the C computes it on the cells `cp` representing `ptn`. -/
theorem hint_cond_iff {inf : Nat} {cp : List Int} {ptn : Array Nat} {level : Nat} {hint : Int}
    (hpa : PtnArr inf cp ptn) (hl : level < inf) (hli : (level : Int) < nautyInfinity) (h1 : -1 ≤ hint)
    (h2 : hint < ptn.size) :
    (0 ≤ hint ∧ (level : Int) < cp[hint.toNat]?.getD 0 ∧
        ¬ (if hint = 0 then (1 : Int) else if (level : Int) < cp[hint.toNat - 1]?.getD 0 then 0 else 1) = 0) ↔
      (hint ≥ 0 ∧ ptn[hint.toNat]! > level ∧ (hint == 0 ∨ ptn[hint.toNat - 1]! ≤ level)) := by
  by_cases h0 : 0 ≤ hint
  · have hi : hint.toNat < ptn.size := by omega
    have g1 := hpa.gt_iff hl hli hi
    rw [List.getD_eq_getElem?_getD] at g1
    rw [g1]
    by_cases hz : hint = 0
    · simp [hz]
    · have hi' : hint.toNat - 1 < ptn.size := by omega
      have g2 := hpa.gt_iff hl hli hi'
      rw [List.getD_eq_getElem?_getD] at g2
      simp only [hz, ↓reduceIte, g2, beq_iff_eq, false_or]
      constructor
      · rintro ⟨-, ha, hb⟩
        refine ⟨h0, ha, ?_⟩
        by_cases hc : level < ptn[hint.toNat - 1]!
        · simp [hc] at hb
        · omega
      · rintro ⟨-, ha, hb⟩
        refine ⟨h0, ha, ?_⟩
        have hc : ¬ level < ptn[hint.toNat - 1]! := by omega
        simp [hc]
  · simp [h0]

/-- info: 'LvccNautyProofs.targetcell_deep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms targetcell_deep


/-! ### `maketargetcell`: the cell `targetcell` picks -/

/-- The first open position below `n`, from any. -/
theorem exists_min_open {ptn : Array Nat} {level n : Nat} :
    ∀ i, i < n → ptn[i]! > level → ∃ i', i' < n ∧ ptn[i']! > level ∧ ∀ j, j < i' → ¬ ptn[j]! > level
  | i, hi, ho =>
    if hm : ∀ j, j < i → ¬ ptn[j]! > level then ⟨i, hi, ho, hm⟩
    else by
      have : ∃ j, j < i ∧ ptn[j]! > level :=
        Classical.byContradiction fun hc => hm fun j hj ho' => hc ⟨j, hj, ho'⟩
      obtain ⟨j, hj, hoj⟩ := this
      exact exists_min_open j (by omega) hoj
termination_by i => i

/-- A nonsingleton cell's start: open and below `n`. -/
theorem start_open {ptn : Array Nat} {level n : Nat} (hpc : Spec.PtnClosed n ptn level) {c e : Nat}
    (hm : (c, e) ∈ cells ptn level n) (hne : c ≠ e) : c < n ∧ ptn[c]! > level := by
  obtain ⟨hs, h1, hend⟩ := hpc
  have hend' : ptn[ptn.size - 1]! ≤ level := by rw [hs]; exact hend
  obtain ⟨hc, -, he⟩ := (mem_cells_iff (by omega) hend').1 hm
  refine ⟨hc, Classical.byContradiction fun ho => hne ?_⟩
  rw [he, cellEnd_of_closed (by omega) ho]

/-- Some cell is nonsingleton when some position below `n` is open. -/
theorem exists_open_cell {ptn : Array Nat} {level n : Nat} (hs : ptn.size = n)
    (hex : ∃ i, i < n ∧ ptn[i]! > level) :
    ∃ p ∈ cells ptn level n, p.1 ≠ p.2 := by
  obtain ⟨i, hi, ho⟩ := hex
  obtain ⟨i₀, hi₀, ho₀, hlo⟩ := exists_min_open i hi ho
  have h := cells_go_find_scan hs (Nat.le_of_lt hi₀) hlo (.inr ho₀) n 0 (by omega) (by omega)
  rw [ite_eq_right (by omega)] at h
  refine ⟨_, List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

theorem argmaxLoop_lt {N : Nat} (b : Array Nat) :
    ∀ (l : List Nat) (v1 v2 : Nat), v1 < N → (∀ i ∈ l, i < N) → argmaxLoop b l v1 v2 < N
  | [], v1, _, h, _ => by simpa [argmaxLoop] using h
  | i :: rest, v1, v2, h, hl => by
    unfold argmaxLoop
    split
    · exact argmaxLoop_lt b rest _ _ (hl i (by simp)) fun j hj => hl j (by simp [hj])
    · exact argmaxLoop_lt b rest _ _ h fun j hj => hl j (by simp [hj])

/-- **`bestcell` picks a nonsingleton cell's start**, when there is one. -/
theorem bestcell_open {n : Nat} (ctx : Ctx n) (lab ptn : Array Nat) (level : Nat)
    (hpc : Spec.PtnClosed n ptn level) (hex : ∃ i, i < n ∧ ptn[i]! > level) :
    bestcell ctx lab ptn level < n ∧ ptn[bestcell ctx lab ptn level]! > level := by
  obtain ⟨p, hp, hpne⟩ := exists_open_cell hpc.1 hex
  have hmem : p.1 ∈ ((cells ptn level n).filter fun (c1, c2) => c1 ≠ c2).map (·.1) :=
    List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simpa using hpne⟩, rfl⟩
  have hlen : (((cells ptn level n).filter fun (c1, c2) => c1 ≠ c2).map (·.1)).length ≠ 0 := by
    intro h0; rw [List.length_eq_zero_iff] at h0; rw [h0] at hmem; simp at hmem
  unfold bestcell
  simp only [beq_iff_eq, hlen, ↓reduceIte]
  generalize hst : ((cells ptn level n).filter fun (c1, c2) => c1 ≠ c2).map (·.1) = st at hlen ⊢
  have hk := argmaxLoop_lt (N := st.length)
    (bestcellRows ctx lab ptn level st.toArray (List.range' 1 (st.length - 1)) (Array.replicate st.length 0))
    (List.range' 1 (st.length - 1)) 0
    (bestcellRows ctx lab ptn level st.toArray (List.range' 1 (st.length - 1)) (Array.replicate st.length 0))[0]!
    (by omega) (fun i hi => by simp [List.mem_range'_1] at hi; omega)
  generalize argmaxLoop _ _ _ _ = k at hk ⊢
  have e : st.toArray[k]! = st[k] := by simp [hk]
  rw [e]
  have hm : st[k] ∈ st := List.getElem_mem hk
  generalize st[k] = x at hm ⊢
  subst hst
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
  obtain ⟨hq1, hq2⟩ := List.mem_filter.1 hq
  exact start_open hpc (c := q.1) (e := q.2) hq1 (by simpa using hq2)

/-- **`targetcell` picks a nonsingleton cell's start**, below `n`. -/
theorem targetcell_open {n : Nat} (ctx : Ctx n) (lab ptn : Array Nat) (level tcLevel : Nat) (hint : Int)
    (hpc : Spec.PtnClosed n ptn level) (hex : ∃ i, i < n ∧ ptn[i]! > level) (hh : hint < n) :
    targetcell ctx lab ptn level tcLevel hint < n ∧ ptn[targetcell ctx lab ptn level tcLevel hint]! > level := by
  by_cases hc : hint ≥ 0 ∧ ptn[hint.toNat]! > level ∧ (hint == 0 ∨ ptn[hint.toNat - 1]! ≤ level)
  · rw [targetcell_hint _ _ _ _ _ _ hc]; exact ⟨by omega, hc.2.1⟩
  · by_cases hl : level ≤ tcLevel
    · rw [targetcell_best _ _ _ _ _ _ hc hl]; exact bestcell_open ctx lab ptn level hpc hex
    · obtain ⟨i, hi, ho⟩ := hex
      obtain ⟨i₀, hi₀, ho₀, hlo⟩ := exists_min_open i hi ho
      rw [targetcell_deep ctx lab ptn level tcLevel hint hc hl hpc.1 (Nat.le_of_lt hi₀) hlo (.inr ho₀),
        ite_eq_right (by omega)]
      exact ⟨hi₀, ho₀⟩

/-- The cell's set grows by one entry. -/
theorem ofList_extract_succ {n : Nat} {lab : Array Nat} {i k : Nat} (hik : i ≤ k) (hk : k < lab.size) :
    (VSet.ofList (lab.extract i (k + 1)).toList : VSet n) = (VSet.ofList (lab.extract i k).toList).insert lab[k]! := by
  have e : (lab.extract i (k + 1)).toList = (lab.extract i k).toList ++ [lab[k]!] := by
    simp only [Array.toList_extract]; unfold List.extract
    rw [show k + 1 - i = (k - i) + 1 by omega, List.take_add_one]
    simp [List.getElem?_drop, show i + (k - i) = k by omega, hk]
  rw [VSet.ofList, VSet.ofList, e, List.foldl_append]
  simp

/-- info: 'LvccNautyProofs.targetcell_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms targetcell_open

end LvccNautyProofs

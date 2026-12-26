/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Cells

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

end LvccNautyProofs

/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.SetOps
import HexGraphIso.Nauty.Cert.Translator

/-!
# `isautom` (naugraph.c:68-87)

```c
for (pg = g, i = 0; i < n; pg += M, ++i)
{
    pgp = GRAPHROW(g,perm[i],M);
    pos = (digraph ? -1 : i);
    while ((pos = nextelement(pg,M,pos)) >= 0)
    {
        posp = perm[pos];
        if (!ISELEMENT(pgp,posp)) return FALSE;
    }
}
return TRUE;
```

With `digraph = FALSE`, row `i`'s scan starts at `pos = i`, and
`nextelement` (the pilot's spec) gives `VSet.nextElem` of the row, so the
scan visits row `i`'s members above `i` in order. HexGraphIso's
`isautom_iff` says `isautom` is "every such member maps into row
`perm[i]`". The invariants:

* `RowsOK ctx perm i`: rows below `i` pass (the outer loop's).
* `ScanOK ctx perm i pos`: row `i`'s members in `(i, pos]` pass (the
  `while` loop's); `ScanOK.start`, `ScanOK.next` (a member that passes),
  `ScanOK.fail` (a member that does not: Hex's `isautom` is false),
  `ScanOK.done` (`nextelement` returns `-1`: row `i` passes).
* `RowsOK.done`: all rows pass, Hex's `isautom` is true.
* `ISELEMENT(pgp, posp)` is `Rep.isEl`.
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

variable {n : Nat}

/-- Row `i`'s members in `(i, pos]` map into row `perm[i]`. -/
def ScanOK (ctx : Ctx n) (perm : Array Nat) (i pos : Nat) : Prop :=
  i ≤ pos ∧ ∀ p, ctx.g[i]!.mem p = true → i < p → p ≤ pos → ctx.g[perm[i]!]!.mem perm[p]! = true

/-- Rows below `i` pass. -/
def RowsOK (ctx : Ctx n) (perm : Array Nat) (i : Nat) : Prop :=
  ∀ i', i' < i → ∀ p, ctx.g[i']!.mem p = true → i' < p → ctx.g[perm[i']!]!.mem perm[p]! = true

theorem RowsOK.zero (ctx : Ctx n) (perm : Array Nat) : RowsOK ctx perm 0 := fun _ h => absurd h (by omega)

theorem ScanOK.start (ctx : Ctx n) (perm : Array Nat) (i : Nat) : ScanOK ctx perm i i :=
  ⟨Nat.le_refl _, fun p _ h1 h2 => absurd h2 (by omega)⟩

/-- `nextelement` returned `p` and `ISELEMENT(pgp, perm[p])` holds. -/
theorem ScanOK.next {ctx : Ctx n} {perm : Array Nat} {i pos p : Nat} (h : ScanOK ctx perm i pos)
    (hp : ctx.g[i]!.nextElem (some pos) = some p) (hm : ctx.g[perm[i]!]!.mem perm[p]! = true) :
    ScanOK ctx perm i p := by
  obtain ⟨hpm, hp1, hgap⟩ := VSet.nextElem_eq_some_iff.mp hp
  simp only [VSet.scanStart] at hp1 hgap
  refine ⟨by have := h.1; omega, fun q hq h1 h2 => ?_⟩
  by_cases hqp : q ≤ pos
  · exact h.2 q hq h1 hqp
  · by_cases hqe : q = p
    · subst hqe; exact hm
    · have := hgap q (by omega) (by omega); rw [this] at hq; cases hq

/-- `nextelement` returned `p` and `ISELEMENT` fails: Hex's `isautom` is false. -/
theorem ScanOK.fail {ctx : Ctx n} {perm : Array Nat} {i pos p : Nat} (hi : i < n) (h : ScanOK ctx perm i pos)
    (hp : ctx.g[i]!.nextElem (some pos) = some p) (hm : ¬ ctx.g[perm[i]!]!.mem perm[p]! = true) :
    isautom ctx perm = false := by
  obtain ⟨hpm, hp1, _⟩ := VSet.nextElem_eq_some_iff.mp hp
  simp only [VSet.scanStart] at hp1
  cases e : isautom ctx perm
  · rfl
  · exact absurd ((isautom_iff ctx perm).mp e i hi p (VSet.mem_toList.mpr hpm) (by have := h.1; omega)) hm

/-- `nextelement` returned `-1`: row `i` passes. -/
theorem ScanOK.done {ctx : Ctx n} {perm : Array Nat} {i pos : Nat} (hr : RowsOK ctx perm i) (h : ScanOK ctx perm i pos)
    (hp : ctx.g[i]!.nextElem (some pos) = none) : RowsOK ctx perm (i + 1) := by
  have hnone := VSet.nextElem_eq_none_iff.mp hp
  simp only [VSet.scanStart] at hnone
  intro i' hi' p hp' h1
  by_cases he : i' = i
  · subst he
    by_cases hpp : p ≤ pos
    · exact h.2 p hp' h1 hpp
    · rw [hnone p (by omega)] at hp'; cases hp'
  · exact hr i' (by omega) p hp' h1

/-- The outer loop ends: Hex's `isautom` is true. -/
theorem RowsOK.done {ctx : Ctx n} {perm : Array Nat} (h : RowsOK ctx perm n) : isautom ctx perm = true :=
  (isautom_iff ctx perm).mpr fun i hi p hp h1 => h i hi p (VSet.mem_toList.mp hp) h1

end LvccNautyProofs

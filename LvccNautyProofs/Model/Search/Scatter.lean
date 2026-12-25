/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Specs
import HexGraphIso.Nauty.Policy.Scatter
import HexGraphIso.Nauty.Equitable.Step

/-!
# processnode's scatter (nauty.c:935, 961) determines `workperm`

```c
for (i = 0; i < n; ++i) workperm[firstlab[i]] = lab[i];
```

`NautyState` holds `workperm`'s room, not its contents: `doref` lends it
to `refine` as scratch. When the reference labelling is a permutation,
the loop writes every one of the `n` cells, so its result does not depend
on what `workperm` held before. `scatter_unique` makes this precise: any
`n` cells with `a[ref[i]] = lab[i]` for every `i < n` are Hex's `scatter`
result, whatever Hex's own `workperm` was. The C loop's postcondition is
exactly that property.
-/

namespace LvccNautyProofs.Search

open Hex.GraphIso.Nauty LvccNautyProofs.Spec

variable {n : Nat} {κ : Type}

/-- **The scatter is determined by its defining equations.** -/
theorem scatter_unique (ref : Array Nat) (st : SearchState n κ) (hp : IsPerm n ref)
    (hw : st.workperm.size = n) (a : Array Nat) (ha : a.size = n)
    (hai : ∀ i, i < n → a[ref[i]!]! = st.lab[i]!) : (scatter ref st).workperm = a := by
  rw [scatter_eq]
  dsimp only
  have hsz := foldl_scatter_size ref st.lab (List.range n) st.workperm
  have hget := @foldl_scatter_getElem ref st.lab n (fun i j hi hj h => hp.2.2 i j hi hj h) st.workperm
    (fun i hi => by rw [hw]; exact hp.2.1 i hi) n (Nat.le_refl n)
  apply Array.ext (by rw [hsz, hw, ha])
  intro p h1 h2
  have hp' : p < n := by omega
  obtain ⟨i, hi, hei⟩ := labInj_surj (lab := ref) (n := n) (by rw [hp.1]; exact Nat.le_refl n)
    (fun j hj => hp.2.1 j (by rw [hp.1] at hj; exact hj)) (fun i j hi hj h => hp.2.2 i j hi hj h) p hp'
  have e1 := hget hi
  have e2 := hai i hi
  rw [hei] at e1 e2
  rw [getElem!_pos _ p h1] at e1
  rw [getElem!_pos a p h2] at e2
  rw [e1, e2]

/-- The scatter keeps `workperm`'s size. -/
theorem scatter_size (ref : Array Nat) (st : SearchState n κ) :
    (scatter ref st).workperm.size = st.workperm.size := by
  rw [scatter_eq]; exact foldl_scatter_size ref st.lab (List.range n) st.workperm

/-- The scatter changes only `workperm`. -/
theorem scatter_frame (ref : Array Nat) (st : SearchState n κ) :
    scatter ref st = { st with workperm := (scatter ref st).workperm } := by
  rw [scatter_eq]

/-! ### The C loop's invariant

After `i` passes of `for (j = 0; j < n; ++j) workperm[ref[j]] = lab[j];` the
cells of `workperm` are `cScatter rs ls cs i`, `rs` and `ls` the cells of the
reference labelling and of `lab` and `cs` the cells before the loop: a pass
is one `List.set` (`cScatter_succ`). With `rs` injective and in range below
`i`, every pass's cell holds its value (`cScatter_get`), which at `i = n` is
`scatter_unique`'s premise. -/

/-- `workperm`'s cells after `i` passes. -/
def cScatter (rs ls cs : List Int) (i : Nat) : List Int :=
  (List.range i).foldl (fun c j => c.set rs[j]!.toNat ls[j]!) cs

theorem cScatter_zero (rs ls cs : List Int) : cScatter rs ls cs 0 = cs := rfl

/-- **A pass** writes `ls[i]` at `rs[i]`. -/
theorem cScatter_succ (rs ls cs : List Int) (i : Nat) :
    cScatter rs ls cs (i + 1) = (cScatter rs ls cs i).set rs[i]!.toNat ls[i]! := by
  simp [cScatter, List.range_succ, List.foldl_append]

theorem cScatter_length (rs ls cs : List Int) (i : Nat) : (cScatter rs ls cs i).length = cs.length := by
  induction i with
  | zero => rfl
  | succ i ih => rw [cScatter_succ, List.length_set, ih]

/-- **Every pass's cell holds its value**, the reference labelling injective
below `i`. -/
theorem cScatter_get {rs ls cs : List Int} {i : Nat}
    (hinj : ∀ a b, a < i → b < i → rs[a]!.toNat = rs[b]!.toNat → a = b) :
    ∀ j, j < i → rs[j]!.toNat < cs.length → (cScatter rs ls cs i)[rs[j]!.toNat]? = some ls[j]! := by
  induction i with
  | zero => intro j hj; omega
  | succ i ih =>
    intro j hj hr
    rw [cScatter_succ, List.getElem?_set]
    by_cases hji : j = i
    · subst hji
      have hr' : rs[j]!.toNat < (cScatter rs ls cs j).length := by rw [cScatter_length]; exact hr
      simp only [↓reduceIte, hr']
    · have hne : rs[i]!.toNat ≠ rs[j]!.toNat := fun e => hji (hinj j i (by omega) (by omega) e.symm)
      simp only [hne, ↓reduceIte]
      exact ih (fun a b ha hb e => hinj a b (by omega) (by omega) e) j (by omega) hr

end LvccNautyProofs.Search

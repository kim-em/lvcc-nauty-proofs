/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Orbjoin

/-!
# `orbjoin`'s loops, on their ghost state

For the C-side proof, in the shape of `CheapLoop`. The ghost `orbits` is
the Hex array the C cells represent (`IntArr`).

* The join loop, ghost `(o, i)`: `JInv o₀ map n o i` says `o` is the fold
  of `joinStep` over `0 .. i-1`, and `Desc o n`; measure `n - i`.
  `JInv.start`, `JInv.step`, `JInv.exit`. A round is one of `joinStep`'s
  four cases (`joinStep_skip`, `joinStep_lt`, `joinStep_gt`, `joinStep_eq`).
* The two `while` walks, ghost `j`: `ChInv` of `Orbjoin`; measure `j`
  (`ChInv.step'`). The reads `orbits[i]`, `map[i]`, `orbits[map[i]]` and
  `orbits[j]` are below `n` (`JInv.reads`, `ChInv.j_lt`).
* The compress loop, ghost `(s, i)` with `s = (orbits, j1)`: `KInv` says
  `s` is the fold of `compressStep` over `0 .. i-1`, with `s.2 ≤ i` (so the
  `int` count does not overflow); measure `n - i`. `KInv.start`,
  `KInv.step`, `KInv.exit` (Hex's `orbjoin`).
-/

namespace LvccNautyProofs

open Hex.GraphIso.Nauty

theorem foldl_range_succ {β : Type} (f : β → Nat → β) (b : β) (i : Nat) :
    (List.range (i + 1)).foldl f b = f ((List.range i).foldl f b) i := by
  rw [List.range_succ, List.foldl_append]; rfl

/-! ### The join loop -/

/-- At the head of the join loop. -/
structure JInv (o₀ map : Array Nat) (n : Nat) (o : Array Nat) (i : Nat) : Prop where
  o_eq : o = (List.range i).foldl (joinStep map n) o₀
  i_le : i ≤ n
  desc : Desc o n

theorem JInv.start {o₀ map : Array Nat} {n : Nat} (hd : Desc o₀ n) : JInv o₀ map n o₀ 0 :=
  ⟨rfl, Nat.zero_le _, hd⟩

/-- Round `i`'s reads are below `n`. -/
theorem JInv.reads {o₀ map o : Array Nat} {n i : Nat} (h : JInv o₀ map n o i) (hm : ∀ i, i < n → map[i]! < n)
    (hi : i < n) : o[i]! < n ∧ map[i]! < n ∧ o[map[i]!]! < n :=
  ⟨h.desc.lt hi, hm i hi, h.desc.lt (hm i hi)⟩

/-- Round `i` (`o' = joinStep map n o i`), and `n - i` decreases. -/
theorem JInv.step {o₀ map o : Array Nat} {n i : Nat} (h : JInv o₀ map n o i) (hm : ∀ i, i < n → map[i]! < n)
    (hi : i < n) : JInv o₀ map n (joinStep map n o i) (i + 1) ∧ n - (i + 1) < n - i :=
  ⟨⟨by rw [foldl_range_succ, ← h.o_eq], hi, h.desc.join_step hi (hm i hi)⟩, by omega⟩

theorem JInv.exit {o₀ map o : Array Nat} {n i : Nat} (h : JInv o₀ map n o i) (hi : ¬ i < n) :
    o = (List.range n).foldl (joinStep map n) o₀ := by
  rw [h.o_eq, show i = n by have := h.i_le; omega]

/-- `map[i] == i`: the round does nothing. -/
theorem joinStep_skip {map o : Array Nat} {n i : Nat} (he : map[i]! = i) : joinStep map n o i = o := by
  simp [joinStep, he]

/-- The C's `j1 < j2`: `orbits[j2] = j1`. -/
theorem joinStep_lt {map o : Array Nat} {n i : Nat} (hne : map[i]! ≠ i)
    (h : chase o n o[i]! < chase o n o[map[i]!]!) :
    joinStep map n o i = o.set! (chase o n o[map[i]!]!) (chase o n o[i]!) := by
  simp [joinStep, hne, h]

/-- The C's `j1 > j2`: `orbits[j1] = j2`. -/
theorem joinStep_gt {map o : Array Nat} {n i : Nat} (hne : map[i]! ≠ i)
    (h : chase o n o[i]! > chase o n o[map[i]!]!) :
    joinStep map n o i = o.set! (chase o n o[i]!) (chase o n o[map[i]!]!) := by
  simp [joinStep, hne, h, show ¬ chase o n o[i]! < chase o n o[map[i]!]! by omega]

/-- The C's `j1 == j2`: nothing. -/
theorem joinStep_eq {map o : Array Nat} {n i : Nat} (h : chase o n o[i]! = chase o n o[map[i]!]!) :
    joinStep map n o i = o := by
  simp [joinStep, h]

/-- A walk step, with the measure `j` decreasing. -/
theorem ChInv.step' {o : Array Nat} {n R F j : Nat} (hd : Desc o n) (h : ChInv o n R F j) (hne : o[j]! ≠ j) :
    ChInv o n R (F - 1) o[j]! ∧ o[j]! < j :=
  ⟨h.step hd hne, Nat.lt_of_le_of_ne (hd.2 j h.j_lt) hne⟩

/-! ### The compress loop -/

/-- At the head of the compress loop, `s = (orbits, j1)`. -/
structure KInv (o₁ : Array Nat) (n : Nat) (s : Array Nat × Nat) (i : Nat) : Prop where
  s_eq : s = (List.range i).foldl compressStep (o₁, 0)
  i_le : i ≤ n
  desc : Desc s.1 n
  cnt : s.2 ≤ i

theorem KInv.start {o₁ : Array Nat} {n : Nat} (hd : Desc o₁ n) : KInv o₁ n (o₁, 0) 0 :=
  ⟨rfl, Nat.zero_le _, hd, Nat.le_refl _⟩

/-- Round `i`'s reads `orbits[i]` and `orbits[orbits[i]]` are below `n`. -/
theorem KInv.reads {o₁ : Array Nat} {n : Nat} {s : Array Nat × Nat} {i : Nat} (h : KInv o₁ n s i) (hi : i < n) :
    s.1[i]! < n ∧ s.1[s.1[i]!]! < n :=
  ⟨h.desc.lt hi, h.desc.lt (h.desc.lt hi)⟩

/-- Round `i`: `orbits[i] = orbits[orbits[i]]`, then `++j1` on a root; `n - i` decreases. -/
theorem KInv.step {o₁ : Array Nat} {n : Nat} {s : Array Nat × Nat} {i : Nat} (h : KInv o₁ n s i) (hi : i < n) :
    KInv o₁ n (compressStep s i) (i + 1) ∧ n - (i + 1) < n - i := by
  refine ⟨⟨by rw [foldl_range_succ, ← h.s_eq], hi, h.desc.compress_step hi, ?_⟩, by omega⟩
  have := h.cnt
  simp only [compressStep]
  split <;> omega

/-- The end: Hex's `orbjoin`. -/
theorem KInv.exit {o map : Array Nat} {n : Nat} {s : Array Nat × Nat} {i : Nat}
    (h : KInv ((List.range n).foldl (joinStep map n) o) n s i) (hi : ¬ i < n) : s = orbjoin o map n := by
  rw [orbjoin_fold, h.s_eq, show i = n by have := h.i_le; omega]

end LvccNautyProofs

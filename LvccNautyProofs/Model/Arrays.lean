/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Words

/-!
# nauty's `int` and `short` arrays as HexGraphIso's arrays

HexGraphIso's search keeps `lab`, `orbits`, `firstlab`, `canonlab` and
`workperm` as `Array Nat`, `ptn` as `Array Nat` with any value above every
level in use standing for `NAUTY_INFINITY`, and `firstcode`/`canoncode` as
`Array Nat`. nauty keeps them as `int` arrays (`short` for the codes). These
relations say a C array, as the list of its cells' values, represents a Hex
array.
-/

namespace LvccNautyProofs

open Hex.GraphIso.Nauty

/-- nauty's `NAUTY_INFINITY` for `WORDSIZE` 64 (nauty.h:1092). -/
def nautyInfinity : Int := 2000000002

/-- A C `int` array, as its cells' values, represents a Hex array of naturals. -/
def IntArr (cs : List Int) (a : Array Nat) : Prop :=
  cs.length = a.size ∧ ∀ i (h : i < a.size), cs[i]? = some (a[i] : Int)

/-- A C `ptn` represents a Hex `ptn` at the bound `inf` (HexGraphIso's
`runState` uses `n + 2`): a Hex entry of at least `inf` is
`NAUTY_INFINITY`, and any other is the same level. -/
def PtnArr (inf : Nat) (cs : List Int) (a : Array Nat) : Prop :=
  cs.length = a.size ∧ ∀ i (h : i < a.size),
    cs[i]? = some (if inf ≤ a[i] then nautyInfinity else (a[i] : Int))

/-- Representations are unique. -/
theorem IntArr.unique {cs : List Int} {a b : Array Nat} (ha : IntArr cs a) (hb : IntArr cs b) :
    a = b := by
  refine Array.ext (by rw [← ha.1, ← hb.1]) fun i hia hib => ?_
  have h1 := ha.2 i hia
  have h2 := hb.2 i hib
  rw [h1] at h2
  exact_mod_cast Option.some.inj h2

/-- `mash` keeps a code below `2^15`, and `cleanup` below `0o77777`, so the
codes fit nauty's `short` arrays (`firstcode`, `canoncode`). -/
theorem mash_lt (l i : Nat) : mash l i < 2 ^ 15 := by
  unfold mash
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem cleanup_lt (l : Nat) : cleanup l < 0o77777 := by
  unfold cleanup; exact Nat.mod_lt _ (by decide)

theorem cleanup_fits_short (l : Nat) : (cleanup l : Int) < 2 ^ 15 := by
  have := cleanup_lt l
  omega

end LvccNautyProofs

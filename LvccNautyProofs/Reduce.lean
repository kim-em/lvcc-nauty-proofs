/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Math.Canon
import TrackerTheorems.NautyCanonIO.Canon

/-!
# The statement, reduced to its C conjunct

With `canon` and `labOf` as witnesses, the two mathematical conjuncts of
`CanonStatement` are proved (`LvccNautyProofs.Math.Canon`). What is left is
the C conjunct: the program run on `stdinOf G` writes
`outOf (labOf n G) (canon n G)`, for every graph of 1 to `nMax` vertices.
-/

namespace LvccNautyProofs

open TrackerTheorems TrackerTheorems.Graphs TrackerTheorems.NautyCanonIO

/-- The C conjunct, for HexGraphIso's canonical form and label. -/
def IOConjunct : Prop :=
  ∀ (n : Nat), 1 ≤ n → n ≤ nMax → ∀ G : Graph n,
    Common.CSpecOf General.units (worldOf G)
      (Common.Says (worldOf G) (· = outOf (labOf n G) (canon n G)))

theorem canonStatement_of_io (h : IOConjunct) : CanonStatement :=
  ⟨canon, labOf, canon_eq_iff_iso, canon_eq_relabel, h⟩

end LvccNautyProofs

/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Isautom

/-!
# `isautom`'s loops: the measures

The invariants are `Isautom`'s (`RowsOK`, `ScanOK`). This adds what the
loop rule needs besides:

* The row loop: measure `n - i` (`rows_measure`); row `perm[i]`'s offset is
  inside the graph (`perm[i] < n`).
* The `nextelement` loop, ghost `pos`: measure `n - pos`. A returned `p`
  is a member of row `i`, so `p < n` and `pos < p` (`scan_next_bounds`):
  the read `perm[p]` is in the array, and `ISELEMENT(pgp, perm[p])`'s word
  is inside the row.
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

variable {n : Nat}

theorem rows_measure {i : Nat} (hi : i < n) : n - (i + 1) < n - i := by omega

/-- `nextelement` returned `p`: `pos < p < n`, so `n - pos` decreases. -/
theorem scan_next_bounds {s : VSet n} {pos p : Nat} (hp : s.nextElem (some pos) = some p) :
    pos < p ∧ p < n ∧ n - p < n - pos := by
  obtain ⟨hpm, hp1, _⟩ := VSet.nextElem_eq_some_iff.mp hp
  simp only [VSet.scanStart] at hp1
  have := VSet.mem_lt hpm
  exact ⟨by omega, this, by omega⟩

end LvccNautyProofs

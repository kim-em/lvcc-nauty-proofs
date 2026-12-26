/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Specs

/-!
# WP4: workspace facts at nauty.c's leaf calls (untrusted)

Discharges WP4 owes for Spec v17's leaf premises (ALL.txt rows 505, 506):

* `fmptn_align`: FmptnSpec v17's `8 ∣ ofix ∧ 8 ∣ omcr` at nauty.c:1045,
  whose `fmptr`, `fmptr + M` are the workspace pair `k` at bytes
  `8 * 2 * words n * k` and `8 * (2 * words n * k + words n)` (StoreAt's
  offsets), for any `k` (`autos.size`, or `wsCap - 1` after 1044's wrap).
* `liveObj_of_liveAt`, `liveObj_of_setAt`, `liveObj_of_storeAt`: LongpruneSpec v17's
  `LiveObj m bw 0` from any `LiveAt` of the block, from a set held in it,
  and from a nonempty store. With an empty store (`autos.size = 0`, the
  first `longprune` call at nauty.c:848) v16's `NautyState` gives no
  liveness of `H.work`; `longprune_live` takes the workspace's `LiveAt`
  (NautyPre.work's form) as its premise.
-/

namespace LvccNautyProofs.C.WorkspaceFacts

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem Hex.GraphIso.Nauty LvccNautyProofs.Spec

/-- **fmptn's offsets are 8-aligned** (FmptnSpec v17, nauty.c:1045): pair
`k` of the workspace, `fix` at word `2mk` and `mcr` at word `2mk + m`. -/
theorem fmptn_align (w k : Nat) :
    8 ∣ 8 * 2 * w * k ∧ 8 ∣ 8 * (2 * w * k + w) :=
  ⟨by rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.dvd_mul_right 8 _, Nat.dvd_mul_right 8 _⟩

/-- The same, with `fmptr + M`'s offset written as `fmptr`'s plus `8 * m`
(the form `reach` gives after the pointer addition). -/
theorem fmptn_align' (w k : Nat) :
    8 ∣ 8 * 2 * w * k ∧ 8 ∣ 8 * 2 * w * k + 8 * w :=
  ⟨(fmptn_align w k).1, Nat.dvd_add (fmptn_align w k).1 (Nat.dvd_mul_right 8 w)⟩

/-- A block with room for something is a live object. -/
theorem liveObj_of_liveAt {m : Mem} {b : BlockId} {sz al : Nat} (h : LiveAt m b sz al) : LiveObj m b 0 := by
  obtain ⟨blk, hb, ha, ho, -, -⟩ := h
  exact ⟨blk, hb, ha, ho, Nat.zero_le _⟩

/-- A block holding a set is a live object. -/
theorem liveObj_of_setAt {m : Mem} {n : Nat} {b : BlockId} {off : Nat} {s : VSet n} (h : SetAt m n b off s) :
    LiveObj m b 0 := by
  obtain ⟨ws, ⟨hL, -⟩, -⟩ := h
  exact liveObj_of_liveAt hL

/-- A nonempty automorphism store's block is a live object. -/
theorem liveObj_of_storeAt {m : Mem} {n : Nat} {b : BlockId} {autos : Array (VSet n × VSet n)}
    (h : StoreAt m n b autos) (hpos : 0 < autos.size) : LiveObj m b 0 :=
  liveObj_of_setAt (h 0 hpos).1

/-- **longprune's `LiveObj m bw 0` at nauty.c:848** (LongpruneSpec v17):
from the workspace's room (`NautyPre.work`'s `LiveAt`, carried to the
call), whatever the store's size. -/
theorem longprune_live {m : Mem} {bw : BlockId} {sz al : Nat} (hw : LiveAt m bw sz al) : LiveObj m bw 0 :=
  liveObj_of_liveAt hw

/-- info: 'LvccNautyProofs.C.WorkspaceFacts.fmptn_align' depends on axioms: [propext] -/
#guard_msgs in #print axioms fmptn_align

/-- info: 'LvccNautyProofs.C.WorkspaceFacts.fmptn_align'' depends on axioms: [propext] -/
#guard_msgs in #print axioms fmptn_align'

/-- info: 'LvccNautyProofs.C.WorkspaceFacts.liveObj_of_storeAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liveObj_of_storeAt

/-- info: 'LvccNautyProofs.C.WorkspaceFacts.longprune_live' does not depend on any axioms -/
#guard_msgs in #print axioms longprune_live

end LvccNautyProofs.C.WorkspaceFacts

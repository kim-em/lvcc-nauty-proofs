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
  (NautyPre.work's form), of at least one byte, for LongpruneSpec's `LiveObj m bw 1`.
* `longprune_rep_blk`, `longprune_rep_848`: LongpruneSpec's one-class conjunct for
  `bottom` and `top`, for literal arguments and at nauty.c:848 from
  `NautyState.store`'s `workspace`/`fmptr` conjunct.
-/

namespace LvccNautyProofs.C.WorkspaceFacts

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic Hex.GraphIso.Nauty LvccNautyProofs.Spec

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

/-- **longprune's `LiveObj m bw 1` at nauty.c:848** (LongpruneSpec, the
nonempty `bw`): from the workspace's room (`NautyPre.work`'s `LiveAt`,
carried to the call), of at least one byte, whatever the store's size. -/
theorem longprune_live {m : Mem} {bw : BlockId} {sz al : Nat} (hw : LiveAt m bw sz al) (hs : 1 ≤ sz) :
    LiveObj m bw 1 := by
  obtain ⟨blk, hb, ha, ho, hz, -⟩ := hw
  exact ⟨blk, hb, ha, ho, Nat.le_trans hs hz⟩

/-- **longprune's one-class conjunct for literal arguments**: a `bottom`
(`args[2]`) that is no ambiguity meets it (`longpruneOSpec_blk`'s
arguments). -/
theorem longprune_rep_blk {m : Mem} {bw : BlockId} {args : List Val} {b o : Nat} {s : PtrSub}
    (h : args[2]? = some (.ptr (.blk b o s))) :
    ∀ b₁ b₁' i j s s', args[2]? = some (.ptr (.amb b₁ bw i s)) →
      args[3]? = some (.ptr (.amb b₁' bw j s')) → m.ambRep i = m.ambRep j := by
  intro _ _ _ _ _ _ h2 _
  rw [h] at h2; cases h2

/-- **longprune's one-class conjunct at nauty.c:848**: `bottom` and `top`
loaded from the statics `workspace` (`ws`) and `fmptr` (`fm`), whose
ambiguities over `bw` are of one class (`NautyState.store`'s last conjunct). -/
theorem longprune_rep_848 {m : Mem} {ws fm bw : BlockId} {args : List Val} {q₂ q₃ : Ptr}
    (h2 : args[2]? = some (.ptr q₂)) (h3 : args[3]? = some (.ptr q₃))
    (hc2 : ptrCellAt m ws 0 8 = some q₂) (hc3 : ptrCellAt m fm 0 8 = some q₃)
    (h : ∀ b₁ b₁' i j s s', ptrCellAt m ws 0 8 = some (.amb b₁ bw i s) →
      ptrCellAt m fm 0 8 = some (.amb b₁' bw j s') → m.ambRep i = m.ambRep j) :
    ∀ b₁ b₁' i j s s', args[2]? = some (.ptr (.amb b₁ bw i s)) →
      args[3]? = some (.ptr (.amb b₁' bw j s')) → m.ambRep i = m.ambRep j := by
  intro b₁ b₁' i j s s' e2 e3
  rw [h2] at e2; rw [h3] at e3
  cases e2; cases e3
  exact h b₁ b₁' i j s s' hc2 hc3


/-! ## The workspace bound (v17 item 12)

v17 item 12 gives `LiveAt m H.work (8 * 2 * words n * st.wsCap) 8`. Every
use of the workspace stays below that byte end, from `k < wsCap` for the
pair it touches:

* 1045 `fmptn(…, fmptr, fmptr + M, …)`, and 984/997 `fmperm` the same: pair
  `k` is the one after the wrap at 1044 (983, 996). `fmptr` is pair
  `autos.size`, and `NautyState.store` gives `autos.size ≤ wsCap`. If
  `fmptr == worktop` (`autos.size = wsCap`) it steps back to `wsCap - 1`
  (`0 < wsCap`: `wsCap = 500`), so `k < wsCap` either way (`wrap_lt`).
* 686/820/844 `shortprune(tcell, fmptr - M, M)`: `mcr` of pair
  `autos.size - 1`, with `0 < autos.size` (the `SetAt` shortprune needs
  is `StoreAt`'s pair `autos.size - 1`) and `autos.size ≤ wsCap`
  (`shortprune_bound`).
* 848 `longprune`: only block liveness (`longprune_live`); its reads are
  `StoreAt`'s pairs `i < autos.size`.
-/

/-- **Pair `k`'s end** is within the workspace when `k < wsCap`. -/
theorem ws_bound {w k c : Nat} (hk : k < c) : 8 * (2 * w * k + w) + 8 * w ≤ 8 * 2 * w * c := by
  have h : 2 * w * (k + 1) ≤ 2 * w * c := Nat.mul_le_mul_left _ hk
  rw [Nat.mul_add, Nat.mul_one] at h
  rw [Nat.mul_assoc 8 2 w, Nat.mul_assoc 8 (2 * w) c]
  generalize 2 * w * k = A at h ⊢
  generalize 2 * w * c = B at h ⊢
  omega

/-- FmptnSpec's (and v17 FmpermSpec's) room: `max ofix omcr + 8 * words n`
at pair `k < wsCap`. -/
theorem ws_bound_max {w k c : Nat} (hk : k < c) :
    max (8 * 2 * w * k) (8 * (2 * w * k + w)) + 8 * w ≤ 8 * 2 * w * c := by
  have hle : 8 * 2 * w * k ≤ 8 * (2 * w * k + w) := by
    rw [Nat.mul_assoc 8 2 w, Nat.mul_assoc 8 (2 * w) k]; omega
  rw [Nat.max_eq_right hle]; exact ws_bound hk

/-- FmptnSpec's pair disjointness at pair `k`. -/
theorem ws_disjoint (w k : Nat) : 8 * 2 * w * k + 8 * w ≤ 8 * (2 * w * k + w) := by
  rw [Nat.mul_assoc 8 2 w, Nat.mul_assoc 8 (2 * w) k]; omega

/-- **The wrap at 983/996/1044** (`if (fmptr == worktop) fmptr -= 2 * M;`):
the pair written is below `wsCap`. -/
theorem wrap_lt {a c : Nat} (ha : a ≤ c) (hc : 0 < c) : (if a = c then c - 1 else a) < c := by
  split <;> omega

/-- **shortprune's `fmptr - M`** (686, 820, 844): `mcr` of the last pair
stored, within the workspace. -/
theorem shortprune_bound {w a c : Nat} (ha : a ≤ c) (hpos : 0 < a) :
    8 * (2 * w * (a - 1) + w) + 8 * w ≤ 8 * 2 * w * c :=
  ws_bound (by omega)

/-- `fmptr - M`'s byte offset is `mcr`'s of pair `a - 1`. -/
theorem shortprune_off {w a : Nat} (hpos : 0 < a) : 8 * 2 * w * a - 8 * w = 8 * (2 * w * (a - 1) + w) := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.mul_assoc 8 2 w, Nat.mul_assoc 8 (2 * w), Nat.mul_add (2 * w) j 1, Nat.mul_one]
  generalize 2 * w * j = A
  omega
/-- A block with room for `sz` has room for less. -/
theorem liveAt_mono {m : Mem} {b : BlockId} {sz sz' al : Nat} (h : LiveAt m b sz al) (hle : sz' ≤ sz) :
    LiveAt m b sz' al := by
  obtain ⟨blk, hb, ha, ho, hs, hal⟩ := h
  exact ⟨blk, hb, ha, ho, Nat.le_trans hle hs, hal⟩

/-- **The pair premises of fmptn (1045) and v17 FmpermSpec (984, 997)** at
pair `k < c` of a workspace with room for `c` pairs (v17 item 12's
`LiveAt`): room for both sets, both offsets 8-aligned, the two sets apart. -/
theorem pair_pre {m : Mem} {b : BlockId} {w k c : Nat} (hW : LiveAt m b (8 * 2 * w * c) 8) (hk : k < c) :
    LiveAt m b (max (8 * 2 * w * k) (8 * (2 * w * k + w)) + 8 * w) 8 ∧
      (8 ∣ 8 * 2 * w * k ∧ 8 ∣ 8 * (2 * w * k + w)) ∧
      (8 * 2 * w * k + 8 * w ≤ 8 * (2 * w * k + w) ∨ 8 * (2 * w * k + w) + 8 * w ≤ 8 * 2 * w * k) :=
  ⟨liveAt_mono hW (ws_bound_max hk), fmptn_align w k, .inl (ws_disjoint w k)⟩

/-- **At 983/996/1044, after the wrap**: the pair premises at the pair
`fmptr` then points to, from `NautyState.store`'s `autos.size ≤ wsCap`,
`wsCap = 500` and v17 item 12's `LiveAt` (`hWorkLive`, its text). -/
theorem pair_pre_wrap {m : Mem} {n : Nat} {H : Heap} {st : Search n}
    (hWorkLive : LiveAt m H.work (8 * 2 * TrackerTheorems.Graphs.words n * st.wsCap) 8)
    (hcap : st.wsCap = 500) (hle : st.autos.size ≤ st.wsCap) :
    let k := if st.autos.size = st.wsCap then st.wsCap - 1 else st.autos.size
    let w := TrackerTheorems.Graphs.words n
    LiveAt m H.work (max (8 * 2 * w * k) (8 * (2 * w * k + w)) + 8 * w) 8 ∧
      (8 ∣ 8 * 2 * w * k ∧ 8 ∣ 8 * (2 * w * k + w)) ∧
      (8 * 2 * w * k + 8 * w ≤ 8 * (2 * w * k + w) ∨ 8 * (2 * w * k + w) + 8 * w ≤ 8 * 2 * w * k) :=
  pair_pre hWorkLive (wrap_lt hle (by omega))

/-- **848 under v17 item 12** (`NautyState.store`'s workspace room and
`wsCap = 500`, here named hypotheses with v17's text): longprune's
`LiveObj m bw 1` at `bw = H.work`. -/
theorem longprune_live_848 {m : Mem} {n : Nat} {H : Heap} {st : Search n}
    (hWorkLive : LiveAt m H.work (8 * 2 * TrackerTheorems.Graphs.words n * st.wsCap) 8) (hcap : st.wsCap = 500) :
    LiveObj m H.work 1 := by
  refine longprune_live hWorkLive ?_
  have : 0 < TrackerTheorems.Graphs.words n := by unfold TrackerTheorems.Graphs.words; omega
  rw [hcap]
  exact Nat.le_trans (show 1 ≤ 8 * 2 * TrackerTheorems.Graphs.words n by omega) (Nat.le_mul_of_pos_right _ (by decide))

/-- info: 'LvccNautyProofs.C.WorkspaceFacts.fmptn_align' depends on axioms: [propext] -/
#guard_msgs in #print axioms fmptn_align

/-- info: 'LvccNautyProofs.C.WorkspaceFacts.fmptn_align'' depends on axioms: [propext] -/
#guard_msgs in #print axioms fmptn_align'

/-- info: 'LvccNautyProofs.C.WorkspaceFacts.liveObj_of_storeAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liveObj_of_storeAt

/-- info: 'LvccNautyProofs.C.WorkspaceFacts.longprune_live' does not depend on any axioms -/
#guard_msgs in #print axioms longprune_live

/-- info: 'LvccNautyProofs.C.WorkspaceFacts.longprune_rep_blk' does not depend on any axioms -/
#guard_msgs in #print axioms longprune_rep_blk

/-- info: 'LvccNautyProofs.C.WorkspaceFacts.longprune_rep_848' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms longprune_rep_848

/-- info: 'LvccNautyProofs.C.WorkspaceFacts.ws_bound_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ws_bound_max

/-- info: 'LvccNautyProofs.C.WorkspaceFacts.wrap_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wrap_lt

/-- info: 'LvccNautyProofs.C.WorkspaceFacts.shortprune_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shortprune_bound

/-- info: 'LvccNautyProofs.C.WorkspaceFacts.shortprune_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shortprune_off

/-- info: 'LvccNautyProofs.C.WorkspaceFacts.ws_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ws_disjoint

/-- info: 'LvccNautyProofs.C.WorkspaceFacts.longprune_live_848' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms longprune_live_848


/-- info: 'LvccNautyProofs.C.WorkspaceFacts.pair_pre_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pair_pre_wrap

end LvccNautyProofs.C.WorkspaceFacts


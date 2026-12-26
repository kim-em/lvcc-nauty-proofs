/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.NautyCallSpec

/-!
# WP4: v17 item 12 at `nauty()`'s entry (untrusted)

v17 item 12 adds to `NautyState.store` the workspace's room,
`LiveAt m H.work (8 * 2 * words n * st.wsCap) 8`. At `nauty()`'s entry
(naugraph.c:676) the workspace is densenauty's `dnwork`, block `bw`, of
`2 * 500 * m` setwords (`NautyPre.work`), and Hex's `wsCap` is 500: the
same room. Preservation through the search's frames waits for the call
machinery.
-/

namespace LvccNautyProofs.C.WorkEntry

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem LvccNautyProofs.Spec LvccNautyProofs.C.NautyCall Hex.GraphIso.Nauty

/-- **Item 12 at entry**: the workspace `bw` has room for `wsCap = 500`
pairs of `words n` setwords, from `NautyPre.work`. -/
theorem work_live_entry {L : Linked} {NL : NautyLink L} {n : Nat} {G : TrackerTheorems.Graphs.Graph n}
    {bg bl bpt bo bopt bst bh bw : BlockId} {args : List Val} {m : Mem}
    (h : NautyPre NL n G bg bl bpt bo bopt bst bh bw args m) {st : Search n} (hcap : st.wsCap = 500) :
    LiveAt m bw (8 * 2 * TrackerTheorems.Graphs.words n * st.wsCap) 8 := by
  have e : 8 * 2 * TrackerTheorems.Graphs.words n * st.wsCap = 8 * (1000 * TrackerTheorems.Graphs.words n) := by
    rw [hcap]; omega
  rw [e]; exact h.work

/-- info: 'LvccNautyProofs.C.WorkEntry.work_live_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms work_live_entry

end LvccNautyProofs.C.WorkEntry

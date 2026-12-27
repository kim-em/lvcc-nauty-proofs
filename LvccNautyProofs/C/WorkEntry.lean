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

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LvccNautyProofs.Spec LvccNautyProofs.C.NautyCall Hex.GraphIso.Nauty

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

/-! ## v17 item 15 at entry: the blocks below `next`

Item 15 asks every ghost heap block and every static to be a block of the
memory (`b < m.next`). At `nauty()`'s entry the heap blocks that exist are
the arguments; the search's own arrays are allocated later. `NautyPre` gives
each argument block's room (`LiveAt`), and `StartStatics` a cell of every
static but four: the pointer cells of units 1 and 2's scratch arrays
(`workperm` of nautil.c, `workperm`, `workset`, `bucket` of naugraph.c), of
which `DynsAt … Dyns.none` states only the size cells. -/

theorem lt_of_some {m : Mem} (hfr : Mem.Fresh m) {b : BlockId} {blk : Block} (h : m.blocks b = some blk) :
    b < m.next :=
  Nat.lt_of_not_le fun h' => by rw [hfr _ h'] at h; cases h

theorem ex_cells {m : Mem} {b : BlockId} {off w : Nat} {sg : Bool} {cs : List Int} (h : CellsAt m b off w sg cs) :
    ∃ blk, m.blocks b = some blk :=
  let ⟨blk, hb, _⟩ := h.1; ⟨blk, hb⟩

theorem ex_ptr {m : Mem} {b : BlockId} {off : Nat} {p : Ptr} (h : VerifiedCC.Logic.ptrCellAt m b off 8 = some p) :
    ∃ blk, m.blocks b = some blk :=
  let ⟨blk, hb, _⟩ := VerifiedCC.Logic.ptrCellAt_some h; ⟨blk, hb⟩

theorem ex_null {m : Mem} {b : BlockId} {off : Nat} (h : NullAt m b off) : ∃ blk, m.blocks b = some blk :=
  h.elim ex_ptr ex_cells

/-- **Item 15 at entry, the heap**: the argument blocks are below `next`. -/
theorem heap_lt_entry {L : Linked} {NL : NautyLink L} {n : Nat} {G : TrackerTheorems.Graphs.Graph n}
    {bg bl bpt bo bopt bst bh bw : BlockId} {args : List Val} {m : Mem}
    (h : NautyPre NL n G bg bl bpt bo bopt bst bh bw args m) (hfr : Mem.Fresh m) :
    ∀ b ∈ [bg, bl, bpt, bo, bst, bh, bw], b < m.next := by
  have hl : ∀ {b sz al}, LiveAt m b sz al → b < m.next := fun ⟨_, hb, _⟩ => lt_of_some hfr hb
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hl (h.rows ⟨0, h.n1⟩).1
  · exact hl h.lab
  · exact hl h.ptn
  · exact hl h.orbits
  · exact hl h.stats
  · exact hl h.canong
  · exact hl h.work

/-- Every name of unit 0's statics has a cell in `StartStatics`. -/
theorem statics0_cover : ∀ s ∈ ["outfile", "dispatch", "m", "n", "g", "canong", "orbits", "stats", "invapplics",
    "invsuccesses", "invarsuclevel", "gca_first", "gca_canon", "noncheaplevel", "allsamelevel", "eqlev_first",
    "eqlev_canon", "comp_canon", "samerows", "canonlevel", "stabvertex", "cosetindex", "needshortprune", "defltwork",
    "defltwork_sz", "workperm", "workperm_sz", "fixedpts", "fixedpts_sz", "firstlab", "firstlab_sz", "canonlab",
    "canonlab_sz", "firstcode", "firstcode_sz", "canoncode", "canoncode_sz", "firsttc", "firsttc_sz", "active",
    "active_sz", "tcnode0", "alloc_m", "workspace", "worktop", "fmptr", "gp", "gens", "getcanon", "digraph",
    "writeautoms", "domarkers", "cartesian", "doschreier", "linelength", "tc_level", "mininvarlevel",
    "maxinvarlevel", "invararg", "usernodeproc", "userautomproc", "userlevelproc", "usercanonproc",
    "invarproc"],
    s ∈ entryInts ∨ s ∈ entryULongs ∨ s ∈ entryPtrs ∨
      s ∈ ["samerows", "comp_canon", "eqlev_first", "gca_first", "gca_canon", "canonlevel", "allsamelevel",
        "cosetindex", "stabvertex"] ∨
      (∃ a ∈ nautyDyns, s = a ++ "_sz") ∨ s = "dispatch" ∨ s = "tcnode0" ∨ s = "alloc_m" := by
  decide

/-- **Item 15 at entry, the statics**: every static but the four pointer
cells of units 1 and 2's scratch arrays is below `next`. -/
theorem statics_lt_entry {L : Linked} {NL : NautyLink L} {n : Nat} {G : TrackerTheorems.Graphs.Graph n}
    {bg bl bpt bo bopt bst bh bw : BlockId} {args : List Val} {m : Mem}
    (h : NautyPre NL n G bg bl bpt bo bopt bst bh bw args m) (hfr : Mem.Fresh m) :
    ∀ b ∈ staticBlocks NL,
      b ∉ [NL.blk 1 "workperm", NL.blk 2 "workperm", NL.blk 2 "workset", NL.blk 2 "bucket"] → b < m.next := by
  intro b hb hx
  by_cases e1 : b = dnwB NL
  · obtain ⟨-, -, ⟨q, hq, -⟩, -⟩ := h.dnwork
    obtain ⟨blk, hblk⟩ := ex_ptr hq
    exact lt_of_some hfr (blk := blk) (e1 ▸ hblk)
  by_cases e2 : b = dnwSzB NL
  · obtain ⟨-, hz, -, -⟩ := h.dnwork
    obtain ⟨blk, hblk⟩ := ex_cells hz
    exact lt_of_some hfr (blk := blk) (e2 ▸ hblk)
  obtain ⟨m₀, hS, heq⟩ := h.statics
  suffices hex : ∃ blk, m₀.blocks b = some blk by
    obtain ⟨blk, hblk⟩ := hex
    exact lt_of_some hfr (blk := blk)
      (by rw [heq b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) e1 e2]; exact hblk)
  have hdyn : ∀ e ∈ dynTable n Dyns.none, ∃ blk, m₀.blocks (NL.blk e.1 e.2.2.1) = some blk := fun e he => by
    have := (hS.dyns.1 e he).1
    simp only [dynTable, Dyns.none, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact ex_cells this.1
  unfold staticBlocks at hb
  rcases List.mem_append.mp hb with hb | hb
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
    rcases statics0_cover s hs with h1 | h1 | h1 | h1 | ⟨a, ha, rfl⟩ | rfl | rfl | rfl
    · exact ex_cells (hS.entryInts s h1)
    · exact ex_cells (hS.entryULongs s h1)
    · exact ex_null (hS.entryPtrs s h1)
    · exact ex_cells (hS.searchInts s h1)
    · exact ex_cells (hS.nautySz a ha)
    · exact let ⟨blk, hb, _⟩ := hS.dispatch88; ⟨blk, hb⟩
    · exact ex_null hS.tcnode0
    · exact ex_cells hS.allocM
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact absurd (by simp) hx
    · exact hdyn (1, "workperm", "workperm_sz", 4, n, none) (by simp [dynTable, Dyns.none])
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) hx
    · exact hdyn (2, "workset", "workset_sz", 8, TrackerTheorems.Graphs.words n, none) (by simp [dynTable, Dyns.none])
    · exact absurd (by simp) hx
    · exact hdyn (2, "workperm", "workperm_sz", 4, n, none) (by simp [dynTable, Dyns.none])
    · exact absurd (by simp) hx
    · exact hdyn (2, "bucket", "bucket_sz", 4, n + 2, none) (by simp [dynTable, Dyns.none])
    · exact absurd rfl e1
    · exact absurd rfl e2

/-- info: 'LvccNautyProofs.C.WorkEntry.heap_lt_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms heap_lt_entry

/-- info: 'LvccNautyProofs.C.WorkEntry.statics_lt_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms statics_lt_entry

end LvccNautyProofs.C.WorkEntry

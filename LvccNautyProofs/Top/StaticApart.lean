/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Top.StartupMem

/-!
# The statics' blocks are distinct and not constant (WP0 v9, `HeapApart`)

For any link meeting `NautyLink`, the blocks of `staticBlocks S` are
pairwise distinct, and none is a block of `constBlocks S`. Each listed
name resolves in its unit (`resolvesFB`) to the symbol of its linkage
(`symOf`; `syms_of_resolve`), and the block is that symbol's index in the
link's symbols, so distinct symbols have distinct blocks. The symbols are
computed from the units' ASTs (`symOfB`) and checked distinct by the kernel
(`staticSyms_ok`): every static is internal (`⟨some u, x⟩`), the names in
a unit are distinct (so unit 0's `workperm` and unit 1's and unit 2's are
three symbols), and none is a table (`bit`, `leftbit`, `bytecount`) of its
unit or the external `nauty_kill_request` or `stdout`.
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C LeanCFrontend LeanCFrontend.Ast TrackerTheorems.NautyCanonIO LvccNautyProofs.Spec

/-- The symbol the name `x` of unit `u` resolves to, when the unit resolves it. -/
def symOfB (u : Nat) (x : String) : Option Sym :=
  match unitProg u with
  | some p => if resolvesFB p x then (declLinkage p x).map (symOf u x) else none
  | none => none

/-- `staticBlocks`' names, with their units. -/
def staticPairs : List (Nat × String) :=
  (["outfile", "dispatch", "m", "n", "g", "canong", "orbits", "stats", "invapplics", "invsuccesses",
    "invarsuclevel", "gca_first", "gca_canon", "noncheaplevel", "allsamelevel", "eqlev_first", "eqlev_canon",
    "comp_canon", "samerows", "canonlevel", "stabvertex", "cosetindex", "needshortprune", "defltwork",
    "defltwork_sz", "workperm", "workperm_sz", "fixedpts", "fixedpts_sz", "firstlab", "firstlab_sz", "canonlab",
    "canonlab_sz", "firstcode", "firstcode_sz", "canoncode", "canoncode_sz", "firsttc", "firsttc_sz", "active",
    "active_sz", "tcnode0", "alloc_m", "workspace", "worktop", "fmptr", "gp", "gens", "getcanon", "digraph",
    "writeautoms", "domarkers", "cartesian", "doschreier", "linelength", "tc_level", "mininvarlevel",
    "maxinvarlevel", "invararg", "usernodeproc", "userautomproc", "userlevelproc", "usercanonproc",
    "invarproc"].map ((0, ·))) ++
  (["workperm", "workperm_sz"].map ((1, ·))) ++
  (["workset", "workset_sz", "workperm", "workperm_sz", "bucket", "bucket_sz", "dnwork", "dnwork_sz"].map ((2, ·)))

/-- `constBlocks`' names, with their units. -/
def constPairs : List (Nat × String) :=
  ((List.range 3).flatMap fun u => ["bit", "leftbit", "bytecount"].map ((u, ·))) ++
    [(uNauty, "nauty_kill_request"), (uNauty, "stdout")]

/-- **The kernel's check**: every name resolves to a symbol; the statics'
symbols are distinct and none is a constant block's. -/
def staticSymsB : Bool :=
  ((staticPairs ++ constPairs).all fun q => (symOfB q.1 q.2).isSome) &&
  (staticPairs.map fun q => symOfB q.1 q.2).Nodup &&
  (staticPairs.all fun q => !(constPairs.map fun q' => symOfB q'.1 q'.2).contains (symOfB q.1 q.2))

theorem staticSyms_ok : staticSymsB = true := by decide +kernel

variable {L : Linked} (S : NautyLink L)

theorem staticBlocks_eq : staticBlocks S = staticPairs.map fun q => S.blk q.1 q.2 := by
  simp [staticBlocks, staticPairs]

theorem constBlocks_eq : constBlocks S = constPairs.map fun q => S.blk q.1 q.2 := by
  simp [constBlocks, constPairs, List.map_flatMap]

/-- A name `symOfB` resolves has its block at its symbol. -/
theorem syms_blk {u : Nat} {x : String} (h : (symOfB u x).isSome) : L.syms[S.blk u x]? = symOfB u x := by
  unfold symOfB at h ⊢
  cases hp : unitProg u with
  | none => simp [hp] at h
  | some p =>
    simp only [hp] at h ⊢
    split at h
    · rename_i hr
      simp only [hr, ↓reduceIte]
      cases hl : declLinkage p x with
      | none => simp [hl] at h
      | some l =>
        simp only [Option.map_some]
        exact syms_of_resolve (S.units u p hp) hl (S.resolves u p x hp (resolvesF_of hr))
    · simp at h

theorem syms_map {l : List (Nat × String)} (h : ∀ q ∈ l, (symOfB q.1 q.2).isSome) :
    ((l.map fun q => S.blk q.1 q.2).map fun b => L.syms[b]?) = l.map fun q => symOfB q.1 q.2 := by
  simp only [List.map_map]
  exact List.map_congr_left fun q hq => syms_blk S (h q hq)

/-- **The statics' blocks are pairwise distinct.** -/
theorem staticBlocks_nodup : (staticBlocks S).Nodup := by
  have hc := staticSyms_ok
  simp only [staticSymsB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hs, hn⟩, -⟩ := hc
  rw [staticBlocks_eq]
  have hm := syms_map S fun q hq => hs q (List.mem_append_left _ hq)
  rw [← hm] at hn
  exact (List.pairwise_map.1 hn).imp fun h e => h (congrArg _ e)

/-- **No static's block is a constant block.** -/
theorem staticBlocks_not_const : ∀ b ∈ staticBlocks S, b ∉ constBlocks S := by
  have hc := staticSyms_ok
  simp only [staticSymsB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hs, -⟩, hd⟩ := hc
  intro b hb hb'
  rw [staticBlocks_eq] at hb
  rw [constBlocks_eq] at hb'
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
  obtain ⟨q', hq', he⟩ := List.mem_map.1 hb'
  have h1 := syms_blk S (hs q (List.mem_append_left _ hq))
  have h2 := syms_blk S (hs q' (List.mem_append_right _ hq'))
  rw [he] at h2
  have := hd q hq
  simp only [Bool.not_eq_true'] at this
  have hmem : (constPairs.map fun q => symOfB q.1 q.2).contains (symOfB q.1 q.2) = true :=
    List.contains_iff_mem.2 (List.mem_map.2 ⟨q', hq', h2.symm.trans h1⟩)
  rw [hmem] at this; cases this

/-- The scratch arrays' pointer and size statics, in `dynTable`'s order. -/
def dynPairs : List (Nat × String) :=
  [(1, "workperm"), (1, "workperm_sz"), (2, "workperm"), (2, "workperm_sz"), (2, "workset"), (2, "workset_sz"),
    (2, "bucket"), (2, "bucket_sz")]

/-- The kernel's check of the scratch arrays' names: each resolves, and the
symbols are distinct. -/
def dynSymsB : Bool :=
  (dynPairs.all fun q => (symOfB q.1 q.2).isSome) && (dynPairs.map fun q => symOfB q.1 q.2).Nodup

theorem dynSyms_ok : dynSymsB = true := by decide +kernel

/-- **The unallocated scratch arrays' blocks are pairwise distinct** (v17
item 22 (i), at `Dyns.none`). -/
theorem dynBlocks_none_nodup (n : Nat) : (dynBlocks S n Dyns.none).Nodup := by
  have hc := dynSyms_ok
  rw [dynSymsB, Bool.and_eq_true] at hc
  obtain ⟨hs, hn⟩ := hc
  have hs := List.all_eq_true.1 hs
  have hn := of_decide_eq_true hn
  have he : dynBlocks S n Dyns.none = dynPairs.map fun q => S.blk q.1 q.2 := by
    simp [dynBlocks, dynTable, Dyns.none, dynPairs]
  rw [he]
  have hm := syms_map S hs
  rw [← hm] at hn
  exact (List.pairwise_map.1 hn).imp fun h e => h (congrArg _ e)

end LvccNautyProofs.Top

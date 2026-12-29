/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.State
import LvccNautyProofs.Top.StaticApart
import LvccNautyProofs.Top.NonVacuousFns
import LvccNautyProofs.Model.Words
import LvccNautyProofs.Bridge.Graph
import LvccNautyProofs.Model.RefineCBasic
import LvccNautyProofs.Model.NautyTop
import TrackerTheorems.Logic.InitStatic

/-!
# `NautyState` holds of a memory whose heap is `malloc`'s (non-vacuity)

A regression guard: for any link meeting `NautyLink` (with the units
`General.units`), some memory satisfies `NautyState` for a graph of 65
vertices (`m = words 65 = 2`, so every set is two words, the multi-word
path), with every heap block (`Heap`'s `lab`, `ptn`, `orbits`, `g`,
`canong`, `stats`, the search's arrays and the workspace) the block
`EnvOps.alloc` makes for `malloc`, revealed as it reveals it (`addr`,
`exposed`, `shared`) and then written (`heapBlk_alloc`): of alignment 1,
placed at a 16-aligned address. A pin or a `Spec/` change that made the
specifications unsatisfiable on real heaps breaks the build here.

It guards against the align-1 vacuity: at lvcc f3e560e (the pin of main
before heap-align, #1685), `ReadOK` asked `al ∣ blk.align`, and a
`malloc` block records alignment 1, so no `int`, `short`, `setword` or
`unsigned long` cell of a heap block was readable and `NautyState` held
of no memory whose heap was `malloc`'s. This file would fail at that pin:
no heap cell is readable there, and `XBlk.cell` builds `ReadOK` with the
`BlkAligned` conjunct, which that pin's `ReadOK` does not have. With
heap-align, `ReadOK` asks `BlkAligned blk al`, which a block's 16-aligned
address meets.

The state is small: the graph is the path on the 65 vertices (`G`), whose
edge `{63, 64}` crosses the two words of its rows, and the state is HexGraphIso's `initial` one of the
one-cell partition, the state `runState` gives `firstpathnode`'s call at
level 1: `lab` and `orbits` the identity, `ptn` the unit partition at the
bound `n + 2`, the active set `{0}`; nothing written of the arrays
`nauty()` leaves unwritten (`H.dfn` the default), no automorphism stored
and no `tcnode`. The callback copies hold stored null pointers (`.addr 0`,
v13).

The memory is built over the link's own resolution `S.blk`: the statics'
blocks are distinct (`staticBlocks_nodup`), `nauty_kill_request` is none
of them (`staticBlocks_not_const`), and the heap's blocks lie past all of
them. The three units' tables `bit`, `leftbit` and `bytecount` hold their
values (`tabBlk`; their blocks distinct from each other and from
`nauty_kill_request`'s, `tabSyms_ok`), and no other block is below the
heap, so `Top/NonVacuousSearch.lean` places every block (`MemOK`) and has
`AllTables` of the same memory.
-/

namespace LvccNautyProofs.Top.NonVacuous

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems TrackerTheorems.NautyCanonIO LvccNautyProofs LvccNautyProofs.Spec Hex.GraphIso.Nauty

/-! ## Blocks holding bytes -/

/-- A writable object block of `sz` bytes holding `bs` (past them, `.undef`),
of type `unknown` (no `const` or volatile bit). -/
def mkBlk (sz al : Nat) (addr : Option Nat) (sh : Bool) (ow : Owner) (bs : List AByte) : Block :=
  { size := sz, align := al, contents := fun i => bs.getD i .undef, alive := true, addr := addr,
    exposed := sh, born := 0, died := none, shared := sh, kind := .object true, owner := ow, ty := .unknown }

/-- **A heap block**: `malloc`'s block (`EnvOps.alloc`: alignment 1, type
`unknown`, owner `envHeap`), revealed at the address `a`, holding `bs`. -/
def heapBlk (sz a : Nat) (bs : List AByte) : Block := mkBlk sz 1 (some a) true .envHeap bs

/-- A block with its bytes replaced by `bs` (past them, `.undef`). -/
def _root_.VerifiedCC.C.Block.setContents (blk : Block) (bs : List AByte) : Block :=
  { blk with contents := fun i => bs.getD i .undef }

/-- `EnvOps.alloc`'s revelation of `blk` at `a`, then the store of `bs`. -/
def revealWrite (blk : Block) (a : Nat) (bs : List AByte) : Block :=
  { blk with addr := some a, exposed := true, shared := true }.setContents bs

/-- **`heapBlk` is `EnvOps.alloc`'s block**, revealed as `EnvOps.alloc`
reveals it, with contents written: the block `Mem.alloc` makes at
`m.next` for `malloc` (from a memory at clock 0), with `addr`, `exposed`
and `shared` set as `EnvOps.alloc` sets them, and then its bytes. -/
theorem heapBlk_alloc (m : Mem) (h0 : m.clock = 0) (sz a : Nat) (bs : List AByte) :
    ∃ blk, (m.alloc sz 1 .unknown (.object true) .envHeap false).1.blocks m.next = some blk ∧
      heapBlk sz a bs = revealWrite blk a bs := by
  refine ⟨{ size := sz, align := 1, contents := fun _ => .undef, alive := true, addr := none,
              exposed := false, born := m.clock, died := none, kind := .object true, owner := .envHeap,
              ty := .unknown },
    by simp [Mem.alloc, Mem.update], ?_⟩
  simp [heapBlk, mkBlk, h0, revealWrite, Block.setContents]

/-- A static block: its bytes (64, `dispatch`'s 96), aligned to 8, of the unit, not shared. -/
def stBlk (bs : List AByte) : Block := mkBlk bs.length 8 none false .unit bs

/-- `nauty_kill_request`'s address (past the heap's, 16-aligned). -/
def killAd : Nat := 2 ^ 20 * 16

/-- `bs` padded with zero bytes to `k`. -/
def pad (k : Nat) (bs : List AByte) : List AByte := bs ++ List.replicate (k - bs.length) (.int 0)

/-- `nauty_kill_request`'s block: 64 zero bytes, aligned to 8, an external
symbol's, so shared and revealed at `killAd` (v15's `killAddr`). -/
def killBlk : Block := mkBlk 64 8 (some killAd) true .unit (pad 64 [])

/-- **The units' tables** (`AllTables`): `bit`, `leftbit` and `bytecount`
of units 0, 1 and 2; and glibc's `stdout` object, a constant block kept
with them (64 zero bytes: live and nonempty, as `AllTables` asks of every
constant block). -/
def tabPairs : List (Nat × String) :=
  ((List.range 3).flatMap fun u => ["bit", "leftbit", "bytecount"].map ((u, ·))) ++ [(uNauty, "stdout")]

/-- A table's bytes, by its name. -/
def tabBytes (x : String) : List AByte :=
  if x = "bit" then bitBytes else if x = "leftbit" then leftBytes else if x = "stdout" then pad 64 []
  else countBytes

/-- A table's block: a unit's object, aligned to 8, not shared. -/
def tabBlk (x : String) : Block := mkBlk (tabBytes x).length 8 none false .unit (tabBytes x)

/-- The bytes of `int`s. -/
def ints4 (cs : List Int) : List AByte := cs.flatMap fun c => (bytesOfInt 4 c).map .int

/-- The eight fragments of a pointer. -/
def fr (p : Ptr) : List AByte := (List.range 8).map fun i => .frag p i

/-! ## Reading them -/

/-- Block `b` of `m` is `blk`, placed at a multiple of `al`, holding `bs`. -/
structure XBlk (m : Mem) (b : BlockId) (al : Nat) (bs : List AByte) : Prop where
  ex : ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ blk.size = bs.length ∧
    Logic.BlkAligned blk al ∧ Spec.BlkAligned blk al ∧ blockVolFree blk = true ∧ ∀ i, blk.contents i = bs.getD i .undef

theorem blkAligned_dvd {blk : Block} {al w : Nat} (h : Logic.BlkAligned blk al) (hw : w ∣ al) :
    Logic.BlkAligned blk w := by
  rcases h with h | ⟨a, ha, h⟩
  · exact .inl (Nat.dvd_trans hw h)
  · exact .inr ⟨a, ha, Nat.dvd_trans hw h⟩

theorem sblkAligned_dvd {blk : Block} {al w : Nat} (h : Spec.BlkAligned blk al) (hw : w ∣ al) :
    Spec.BlkAligned blk w := by
  rcases h with h | ⟨a, ha, h⟩
  · exact .inl (Nat.dvd_trans hw h)
  · exact .inr ⟨a, ha, Nat.dvd_trans hw h⟩

/-- **An integer cell** of `w` bytes at `off`. -/
theorem XBlk.cell {m : Mem} {b : BlockId} {al : Nat} {bs : List AByte} (h : XBlk m b al bs)
    {off w : Nat} {v : Int} (hw : 0 < w) (hwal : w ∣ al) (hoff : w ∣ off) (hn : off + w ≤ bs.length)
    (hb : slice bs off w = (bytesOfInt w v).map .int) (s : Bool) :
    cellValAt m b off w s w = some (wrapInt s w v) := by
  obtain ⟨blk, hget, hal, hobj, hsz, halign, -, hvol, hc⟩ := h.ex
  have hok : ReadOK blk off w w := ⟨hw, hal, hobj, hsz ▸ hn, blkAligned_dvd halign hwal, hoff, hw, hvol⟩
  simp only [cellValAt, hget, ite_eq_left hok, getBytes_of hc, hb, intsOf_map, Option.map_some,
    intOfBytes_bytesOfInt]

/-- **A pointer cell** at `off`. -/
theorem XBlk.ptr {m : Mem} {b : BlockId} {al : Nat} {bs : List AByte} (h : XBlk m b al bs)
    {off : Nat} {p : Ptr} (hal8 : 8 ∣ al) (hoff : 8 ∣ off) (hn : off + 8 ≤ bs.length)
    (hb : slice bs off 8 = fr p) : ptrCellAt m b off 8 = some p := by
  obtain ⟨blk, hget, hal, hobj, hsz, halign, -, hvol, hc⟩ := h.ex
  have hok : ReadOK blk off 8 8 := ⟨by decide, hal, hobj, hsz ▸ hn, blkAligned_dvd halign hal8, hoff, by decide, hvol⟩
  simp only [ptrCellAt, hget, ite_eq_left hok, getBytes_of hc, hb]
  rw [show fr p = [.frag p 0, .frag p 1, .frag p 2, .frag p 3, .frag p 4, .frag p 5, .frag p 6, .frag p 7] from rfl]
  simp only [Mem.wholePtr]
  exact ite_eq_left rfl

/-- **The room.** -/
theorem XBlk.live {m : Mem} {b : BlockId} {al : Nat} {bs : List AByte} (h : XBlk m b al bs)
    {sz w : Nat} (hsz : sz ≤ bs.length) (hw : w ∣ al) : LiveAt m b sz w := by
  obtain ⟨blk, hget, hal, hobj, hn, -, halign, -, -⟩ := h.ex
  exact ⟨blk, hget, hal, hobj, hn ▸ hsz, sblkAligned_dvd halign hw⟩

theorem length_intTab (w : Nat) (f : Nat → Nat) (len : Nat) : (intTab w f len).length = w * len := by
  rw [intTab, length_flatMap_uniform _ w _ (fun a _ => by simp [bytesOfInt]), List.length_range]

/-- **A table's cells**: `len` cells of `w` bytes from offset 0, the `i`-th
holding `f i` (wrapped). -/
theorem XBlk.tab {m : Mem} {b : BlockId} {al w len : Nat} {f : Nat → Nat} (h : XBlk m b al (intTab w f len))
    (hw : 0 < w) (hwal : w ∣ al) (s : Bool) {g : Nat → Int} (hg : ∀ i, i < len → wrapInt s w (f i) = g i) :
    CellsAt m b 0 w s ((List.range len).map g) := by
  refine ⟨h.live (by simp [length_intTab]) hwal, fun i hi => ?_⟩
  simp only [List.length_map, List.length_range] at hi
  rw [Nat.zero_add, List.getElem_map, List.getElem_range, ← hg i hi]
  exact h.cell hw hwal (Nat.dvd_mul_right w i) (by rw [length_intTab, ← Nat.mul_succ]; exact Nat.mul_le_mul_left w hi)
    (slice_intTab hi) s

/-! ## The graph and the state -/

/-- 65 vertices: two words a set. -/
abbrev nV : Nat := 65

theorem words_nV : Graphs.words nV = 2 := by decide

/-- **The graph**: the path `0 - 1 - … - 64`. Its edge `{63, 64}` crosses
the words of its rows. The search is shallow: refinement at the root splits
the vertices into the pairs `{i, 64 - i}` and the middle, and one
individualization makes the partition discrete, so the first leaf is at
level 2 and its sibling is the one off-path node (the reversal). -/
def G : Graphs.Graph nV where
  adj i j := i.val + 1 == j.val || j.val + 1 == i.val
  symm i j := Bool.or_comm _ _
  loopless i := by simp

theorem nV_pos : 0 < nV := by decide

/-- The search's graph: HexGraphIso's rows of `G`. -/
def ctx : Ctx nV := ⟨rowsOf ((toHex G).singleColor nV_pos)⟩

/-- `ptn`'s bound (`runState`'s `n + 2`). -/
abbrev inf : Nat := nV + 2

/-- **The root's search state**: HexGraphIso's `initial` state of the
one-cell partition, the state of `firstpathnode`'s call at level 1
(`runState`): `lab` and `orbits` the identity, `ptn` the unit partition, the
active set the cell's start. -/
def st : Search nV := initial nV (List.range nV).toArray [nV - 1]

/-! ## The memory -/

/-- Word `j` of the packed graph (row `j / 2`, word `j % 2`). -/
def gw (j : Nat) : Nat := if h : j / 2 < nV then (G.word ⟨j / 2, h⟩ (j % 2)).toNat else 0

/-- The `statsblk` bytes: `numorbits` (offset 12) `nV`, the rest 0. -/
def statsBytes : List AByte := pad 88 (List.replicate 12 (.int 0) ++ ints4 [(nV : Int)])

/-- The words of the workspace: room for 500 pairs of sets. -/
abbrev workWords : Nat := 2 * 500 * Graphs.words nV

/-- **The heap's bytes**, block by block (`H.lab`, …, `H.work`, in `heapId`'s order). -/
def heapBytes : Nat → List AByte
  | 0 => intTab 4 id nV                                       -- lab
  | 1 => intTab 4 (fun j => if j < nV - 1 then 2000000002 else 0) nV   -- ptn
  | 2 => intTab 4 id nV                                       -- orbits
  | 3 => intTab 8 gw (nV * Graphs.words nV)                   -- g
  | 4 => intTab 8 (fun _ => 0) (nV * Graphs.words nV)         -- canong
  | 5 => statsBytes                                           -- stats
  | 6 => intTab 8 (fun j => if j = 0 then 2 ^ 63 else 0) (Graphs.words nV)   -- active: {0}
  | 7 => intTab 8 (fun _ => 0) (Graphs.words nV)              -- fixedpts
  | 8 => intTab 2 (fun _ => 0) (nV + 2)                       -- firstcode
  | 9 => intTab 2 (fun _ => 0) (nV + 2)                       -- canoncode
  | 10 => intTab 4 (fun _ => 0) (nV + 2)                      -- firsttc
  | 11 => intTab 4 (fun _ => 0) nV                            -- firstlab
  | 12 => intTab 4 (fun _ => 0) nV                            -- canonlab
  | 13 => intTab 4 (fun _ => 0) nV                            -- workperm
  | 14 => intTab 8 (fun _ => 0) workWords                     -- work
  | _ => intTab 8 (fun _ => 0) (2 * Graphs.words nV)          -- defltwork

/-- Heap block `k`'s address: 16-aligned, the blocks apart, and past
`killAd` from block 15 (`defltwork`'s) on. -/
def heapAddr (k : Nat) : Nat := 2 ^ 20 * (k + 1) + 2 ^ 20 * (k / 15)

variable {L : Linked} (S : NautyLink L)

/-- The first block past every kept block (the statics, the constant blocks and
`dispatch_graph`, v17 item 15). -/
def base : Nat := (keptBlocks S ++ fnBlocks S).sum + 1

/-- **The ghost heap**: blocks `base S + k`. -/
def H : Heap :=
  { lab := base S, ptn := base S + 1, orbits := base S + 2, g := base S + 3, canong := base S + 4,
    stats := base S + 5, active := base S + 6, fixedpts := base S + 7, firstcode := base S + 8,
    canoncode := base S + 9, firsttc := base S + 10, firstlab := base S + 11, canonlab := base S + 12,
    workperm := base S + 13, work := base S + 14, dw := base S + 15, tcells := [] }

/-- A pointer to heap block `k`. -/
def hp (k off : Nat) : Ptr := .blk (base S + k) off .whole

/-- A pointer to naugraph's function `f`. -/
def fp (f : String) : Ptr := .blk (S.blk uNaugraph f) 0 .whole

/-- The dispatch copy's bytes (`DispatchAt`; `refine`, as `n > 64`), through
`freedyn` at 56; then zero bytes (`check`, `init`, the null `cleanup` at 80). -/
def dispatchPtrs : List Ptr :=
  ["isautom", "testcanlab", "updatecan", "refine", "refine1", "cheapautom", "targetcell",
    "naugraph_freedyn"].map (fp S)

def dispatchBytes : List AByte := (dispatchPtrs S).flatMap fr ++ List.replicate 32 (.int 0)

/-- **The statics nauty.c's search reads that hold something other than
zero bytes**, with their bytes (64, padded). -/
def specials : List (String × List AByte) :=
  [("n", pad 64 (ints4 [(nV : Int)])), ("m", pad 64 (ints4 [2])),
   ("g", pad 64 (fr (hp S 3 0))), ("canong", pad 64 (fr (hp S 4 0))), ("orbits", pad 64 (fr (hp S 2 0))),
   ("stats", pad 64 (fr (hp S 5 0))), ("active", pad 64 (fr (hp S 6 0))), ("fixedpts", pad 64 (fr (hp S 7 0))),
   ("firstcode", pad 64 (fr (hp S 8 0))), ("canoncode", pad 64 (fr (hp S 9 0))),
   ("firsttc", pad 64 (fr (hp S 10 0))), ("firstlab", pad 64 (fr (hp S 11 0))),
   ("canonlab", pad 64 (fr (hp S 12 0))), ("workperm", pad 64 (fr (hp S 13 0))),
   ("workspace", pad 64 (fr (hp S 14 0))), ("worktop", pad 64 (fr (hp S 14 (8 * workWords)))),
   ("fmptr", pad 64 (fr (hp S 14 0))), ("defltwork", pad 64 (fr (hp S 15 0))),
   ("getcanon", pad 64 (ints4 [1])), ("tc_level", pad 64 (ints4 [100])),
   ("eqlev_canon", pad 64 (ints4 [-1])), ("noncheaplevel", pad 64 (ints4 [1])),
   ("invarproc", pad 64 (fr (.addr 0))), ("usernodeproc", pad 64 (fr (.addr 0))),
   ("userautomproc", pad 64 (fr (.addr 0))), ("userlevelproc", pad 64 (fr (.addr 0))),
   ("usercanonproc", pad 64 (fr (.addr 0))),
   ("firsttc_sz", pad 64 (ints4 [((nV + 2 : Nat) : Int)])), ("canoncode_sz", pad 64 (ints4 [((nV + 2 : Nat) : Int)])),
   ("firstcode_sz", pad 64 (ints4 [((nV + 2 : Nat) : Int)])), ("workperm_sz", pad 64 (ints4 [(nV : Int)])),
   ("canonlab_sz", pad 64 (ints4 [(nV : Int)])), ("firstlab_sz", pad 64 (ints4 [(nV : Int)])),
   ("defltwork_sz", pad 64 (ints4 [4])), ("fixedpts_sz", pad 64 (ints4 [2])), ("active_sz", pad 64 (ints4 [2])),
   ("alloc_m", pad 64 (ints4 [2])),
   ("dispatch", dispatchBytes S)]

/-- **The blocks**: the heap's past `base S`; below it, `nauty_kill_request`'s
`killBlk`, a table's bytes (`tabBlk`), a special static's bytes, any other
static's 64 zero bytes, and no other block (so `MemOK`'s placement has
finitely many blocks to place). -/
noncomputable def blocks (b : BlockId) : Option Block :=
  if base S ≤ b then
    if b - base S < 16 then some (heapBlk (heapBytes (b - base S)).length (heapAddr (b - base S)) (heapBytes (b - base S)))
    else none
  else if b = S.blk 0 "nauty_kill_request" then some killBlk
  else if h : ∃ q ∈ tabPairs, S.blk q.1 q.2 = b then some (tabBlk (Classical.choose h).2)
  else if h : ∃ q ∈ specials S, S.blk 0 q.1 = b then some (stBlk (Classical.choose h).2)
  else if b ∈ staticBlocks S then some (stBlk (pad 64 []))
  else if h : ∃ q ∈ fnPairs, S.blk q.1 q.2 = b then some (fnBlock (Classical.choose h).1 (Classical.choose h).2)
  else none

/-- **The memory.** -/
noncomputable def mem : Mem := { Mem.empty with blocks := blocks S, next := base S + 16 }

/-! ## The blocks, looked up -/

theorem lt_sum_succ {l : List Nat} {x : Nat} (h : x ∈ l) : x < l.sum + 1 := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp; omega
    · have := ih h; simp; omega

theorem kept_lt {b : BlockId} (hb : b ∈ keptBlocks S) : b < base S := lt_sum_succ (List.mem_append_left _ hb)

theorem fn_lt {q : Nat × String} (hq : q ∈ fnPairs) : S.blk q.1 q.2 < base S :=
  lt_sum_succ (List.mem_append_right _ (List.mem_map_of_mem hq))

theorem static_lt {b : BlockId} (hb : b ∈ staticBlocks S) : b < base S :=
  kept_lt S (List.mem_append_left _ (List.mem_append_left _ hb))

theorem const_lt {b : BlockId} (hb : b ∈ constBlocks S) : b < base S :=
  kept_lt S (List.mem_append_left _ (List.mem_append_right _ hb))

theorem kill_mem : S.blk 0 "nauty_kill_request" ∈ constBlocks S := by
  rw [constBlocks_eq]; exact List.mem_map.2 ⟨(0, "nauty_kill_request"), by decide, rfl⟩

theorem kill_lt : S.blk 0 "nauty_kill_request" < base S :=
  const_lt S (kill_mem S)

theorem inj_of_nodup {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, _, hx, _, _, _ => by cases hx
  | a :: l, h, x, hx, y, hy, he => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · exact absurd (he ▸ List.mem_map_of_mem hy') h.1
    · exact absurd (he.symm ▸ List.mem_map_of_mem hx') h.1
    · exact inj_of_nodup h.2 x hx' y hy' he

/-- Unit 0's statics have distinct blocks. -/
theorem blk0_inj {x y : String} (hx : (0, x) ∈ staticPairs) (hy : (0, y) ∈ staticPairs)
    (h : S.blk 0 x = S.blk 0 y) : x = y := by
  have hn := staticBlocks_nodup S
  rw [staticBlocks_eq] at hn
  have := inj_of_nodup hn _ hx _ hy h
  simpa using this

theorem specials_names : (specials S).map Prod.fst =
    ["n", "m", "g", "canong", "orbits", "stats", "active", "fixedpts", "firstcode", "canoncode", "firsttc",
      "firstlab", "canonlab", "workperm", "workspace", "worktop", "fmptr", "defltwork", "getcanon", "tc_level",
      "eqlev_canon", "noncheaplevel", "invarproc", "usernodeproc", "userautomproc", "userlevelproc",
      "usercanonproc", "firsttc_sz", "canoncode_sz", "firstcode_sz", "workperm_sz", "canonlab_sz", "firstlab_sz",
      "defltwork_sz", "fixedpts_sz", "active_sz", "alloc_m", "dispatch"] := rfl

theorem specials_static {q : String × List AByte} (hq : q ∈ specials S) : (0, q.1) ∈ staticPairs := by
  have : q.1 ∈ (specials S).map Prod.fst := List.mem_map_of_mem hq
  rw [specials_names] at this
  revert this; generalize q.1 = x; intro hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

theorem specials_blk_static {q : String × List AByte} (hq : q ∈ specials S) : S.blk 0 q.1 ∈ staticBlocks S := by
  rw [staticBlocks_eq]; exact List.mem_map.2 ⟨_, specials_static S hq, rfl⟩

/-- No static is `nauty_kill_request` (a constant block). -/
theorem static_ne_kill {b : BlockId} (hb : b ∈ staticBlocks S) : b ≠ S.blk 0 "nauty_kill_request" :=
  fun he => staticBlocks_not_const S _ hb (by rw [he]; exact kill_mem S)

/-- The tables are constant blocks. -/
theorem tab_const {q : Nat × String} (hq : q ∈ tabPairs) : S.blk q.1 q.2 ∈ constBlocks S := by
  rw [constBlocks_eq]
  refine List.mem_map.2 ⟨q, ?_, rfl⟩
  simp only [tabPairs, constPairs, List.mem_append] at hq ⊢
  rcases hq with h | h
  · exact .inl h
  · exact .inr (by simp [h])

/-- No static is a table. -/
theorem static_not_tab {b : BlockId} (hb : b ∈ staticBlocks S) : ¬ ∃ q ∈ tabPairs, S.blk q.1 q.2 = b :=
  fun ⟨_, hq, he⟩ => staticBlocks_not_const S _ hb (he ▸ tab_const S hq)

/-- **The kernel's check**: every table's name and `nauty_kill_request`'s
resolve, to distinct symbols. -/
def tabSymsB : Bool :=
  ((tabPairs ++ [(0, "nauty_kill_request")]).all fun (q : Nat × String) => (symOfB q.1 q.2).isSome) &&
    ((tabPairs ++ [(0, "nauty_kill_request")]).map fun (q : Nat × String) => symOfB q.1 q.2).Nodup

theorem tabSyms_ok : tabSymsB = true := by decide +kernel

/-- The tables' blocks and `nauty_kill_request`'s are distinct. -/
theorem tab_nodup : ((tabPairs ++ [(0, "nauty_kill_request")]).map fun (q : Nat × String) => S.blk q.1 q.2).Nodup := by
  have hc := tabSyms_ok
  simp only [tabSymsB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hs, hn⟩ := hc
  have hm := syms_map S hs
  rw [← hm] at hn
  exact (List.pairwise_map.1 hn).imp fun h e => h (congrArg _ e)

theorem tab_inj {q q' : Nat × String} (hq : q ∈ tabPairs) (hq' : q' ∈ tabPairs)
    (h : S.blk q.1 q.2 = S.blk q'.1 q'.2) : q = q' :=
  inj_of_nodup (tab_nodup S) q (List.mem_append_left _ hq) q' (List.mem_append_left _ hq') h

theorem tab_ne_kill {q : Nat × String} (hq : q ∈ tabPairs) : S.blk q.1 q.2 ≠ S.blk 0 "nauty_kill_request" :=
  fun h => by
    have := inj_of_nodup (tab_nodup S) q (List.mem_append_left _ hq) (0, "nauty_kill_request")
      (List.mem_append_right _ (List.mem_singleton_self _)) h
    subst this; revert hq; decide

theorem tab_lt {q : Nat × String} (hq : q ∈ tabPairs) : S.blk q.1 q.2 < base S :=
  const_lt S (tab_const S hq)

/-- **A table's block.** -/
theorem blocks_tab {q : Nat × String} (hq : q ∈ tabPairs) : blocks S (S.blk q.1 q.2) = some (tabBlk q.2) := by
  have hex : ∃ q' ∈ tabPairs, S.blk q'.1 q'.2 = S.blk q.1 q.2 := ⟨q, hq, rfl⟩
  simp only [blocks, Nat.not_le.2 (tab_lt S hq), ↓reduceIte, tab_ne_kill S hq, hex, ↓reduceDIte]
  obtain ⟨hm, he⟩ := Classical.choose_spec hex
  rw [tab_inj S hm hq he]

/-- **A special static's block.** -/
theorem blocks_special {x : String} {c : List AByte} (hq : (x, c) ∈ specials S) :
    blocks S (S.blk 0 x) = some (stBlk c) := by
  have hlt := static_lt S (specials_blk_static S hq)
  have hex : ∃ q ∈ specials S, S.blk 0 q.1 = S.blk 0 x := ⟨_, hq, rfl⟩
  have hk := static_ne_kill S (specials_blk_static S hq)
  have ht := static_not_tab S (specials_blk_static S hq)
  simp only [blocks, Nat.not_le.2 hlt, ↓reduceIte, hk, ht, hex, ↓reduceDIte]
  obtain ⟨hm, he⟩ := Classical.choose_spec hex
  have h1 := blk0_inj S (specials_static S hm) (specials_static S hq) he
  have hnd : ((specials S).map Prod.fst).Nodup := by rw [specials_names]; decide
  have := inj_of_nodup (f := Prod.fst) hnd _ hm _ hq h1
  rw [this]

/-- **Any other block below `base S`**: 64 zero bytes. -/
theorem blocks_other {b : BlockId} (hs : b ∈ staticBlocks S) (hn : ¬ ∃ q ∈ specials S, S.blk 0 q.1 = b) :
    blocks S b = some (stBlk (pad 64 [])) := by
  simp only [blocks, Nat.not_le.2 (static_lt S hs), ↓reduceIte, static_ne_kill S hs, static_not_tab S hs, hn,
    ↓reduceDIte, hs]

/-- **Heap block `k`.** -/
theorem blocks_heap {k : Nat} (hk : k < 16) :
    blocks S (base S + k) = some (heapBlk (heapBytes k).length (heapAddr k) (heapBytes k)) := by
  simp only [blocks, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, hk]

/-- **A function's block.** -/
theorem blocks_fn {q : Nat × String} (hq : q ∈ fnPairs) : blocks S (S.blk q.1 q.2) = some (fnBlock q.1 q.2) := by
  have hnk := fn_not_kept S hq
  have hs : S.blk q.1 q.2 ∉ staticBlocks S := fun h => hnk (List.mem_append_left _ (List.mem_append_left _ h))
  have hc : S.blk q.1 q.2 ∉ constBlocks S := fun h => hnk (List.mem_append_left _ (List.mem_append_right _ h))
  have hk : S.blk q.1 q.2 ≠ S.blk 0 "nauty_kill_request" := fun h => hc (h ▸ kill_mem S)
  have ht : ¬ ∃ q' ∈ tabPairs, S.blk q'.1 q'.2 = S.blk q.1 q.2 := fun ⟨_, hq', he⟩ => hc (he ▸ tab_const S hq')
  have hsp : ¬ ∃ q' ∈ specials S, S.blk 0 q'.1 = S.blk q.1 q.2 :=
    fun ⟨_, hq', he⟩ => hs (he ▸ specials_blk_static S hq')
  have hex : ∃ q' ∈ fnPairs, S.blk q'.1 q'.2 = S.blk q.1 q.2 := ⟨q, hq, rfl⟩
  simp only [blocks, Nat.not_le.2 (fn_lt S hq), ↓reduceIte, hk, ht, hsp, hs, hex, ↓reduceDIte]
  obtain ⟨hm, he⟩ := Classical.choose_spec hex
  rw [fn_inj S hm hq he]

/-- A static's block or one at or past `base S` is no function's. -/
theorem not_fn {b : BlockId} (hb : b ∈ staticBlocks S ∨ base S ≤ b) : ¬ ∃ q ∈ fnPairs, S.blk q.1 q.2 = b := by
  rintro ⟨q, hq, rfl⟩
  rcases hb with h | h
  · exact fn_not_kept S hq (List.mem_append_left _ (List.mem_append_left _ h))
  · exact absurd (fn_lt S hq) (Nat.not_lt.2 h)

theorem blocks_shape {b : BlockId} (hf : ¬ ∃ q ∈ fnPairs, S.blk q.1 q.2 = b) {blk : Block}
    (h : blocks S b = some blk) : blk.kind = .object true ∧ blk.ty = .unknown := by
  unfold blocks at h
  split at h
  · split at h
    · rw [← Option.some.inj h]; exact ⟨rfl, rfl⟩
    · exact absurd h (by simp)
  · split at h
    · rw [← Option.some.inj h]; exact ⟨rfl, rfl⟩
    · split at h
      · rw [← Option.some.inj h]; exact ⟨rfl, rfl⟩
      · split at h
        · rw [← Option.some.inj h]; exact ⟨rfl, rfl⟩
        · split at h
          · rw [← Option.some.inj h]; exact ⟨rfl, rfl⟩
          · first
              | exact absurd h (by simp)
              | (split at h
                 · exact absurd ‹_› hf
                 · exact absurd h (by simp))

/-! ## The blocks hold their bytes -/

theorem xblk_stBlk {b : BlockId} {c : List AByte} (hb : blocks S b = some (stBlk c)) :
    XBlk (mem S) b 8 c :=
  ⟨⟨_, hb, rfl, rfl, rfl, .inl (Nat.dvd_refl 8), .inl (Nat.dvd_refl 8), rfl, fun _ => rfl⟩⟩

theorem xblk_static {b : BlockId} {c : List AByte} (hb : blocks S b = some (stBlk c)) (_hc : c.length = 64) :
    XBlk (mem S) b 8 c :=
  xblk_stBlk S hb

theorem dvd_heapAddr (k : Nat) : 16 ∣ heapAddr k := by
  unfold heapAddr; exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd (by decide) _) (Nat.dvd_mul_right_of_dvd (by decide) _)

theorem xblk_heap {k : Nat} (hk : k < 16) : XBlk (mem S) (base S + k) 16 (heapBytes k) := by
  refine ⟨⟨heapBlk (heapBytes k).length (heapAddr k) (heapBytes k), blocks_heap S hk, rfl, rfl, rfl,
    .inr ⟨heapAddr k, rfl, dvd_heapAddr k⟩, .inr ⟨heapAddr k, rfl, dvd_heapAddr k⟩, rfl, fun _ => rfl⟩⟩

/-! ## Cells of the statics -/

theorem mem_blocks : (mem S).blocks = blocks S := rfl

/-- A static `x` of unit 0 that is no special one holds zeros. -/
theorem blocks_zero {x : String} (hx : (0, x) ∈ staticPairs) (hn : x ∉ (specials S).map Prod.fst) :
    blocks S (S.blk 0 x) = some (stBlk (pad 64 [])) := by
  have hs : S.blk 0 x ∈ staticBlocks S := by rw [staticBlocks_eq]; exact List.mem_map.2 ⟨_, hx, rfl⟩
  refine blocks_other S hs ?_
  · rintro ⟨q, hq, he⟩
    exact hn (blk0_inj S (specials_static S hq) hx he ▸ List.mem_map_of_mem hq)

/-- `nauty_kill_request`'s block is `killBlk`. -/
theorem blocks_kill : blocks S (S.blk 0 "nauty_kill_request") = some killBlk := by
  simp only [blocks, Nat.not_le.2 (kill_lt S), ↓reduceIte]

/-- A static's block is a `stBlk`. -/
theorem blocks_low {b : BlockId} (hs : b ∈ staticBlocks S) : ∃ c, blocks S b = some (stBlk c) := by
  have hb := static_lt S hs
  have hk := static_ne_kill S hs
  have ht := static_not_tab S hs
  by_cases h : ∃ q ∈ specials S, S.blk 0 q.1 = b
  · exact ⟨_, by simp only [blocks, Nat.not_le.2 hb, ↓reduceIte, hk, ht, h, ↓reduceDIte]; rfl⟩
  · exact ⟨_, blocks_other S hs h⟩

theorem intAt_of {b : BlockId} {c : List AByte} {v : Int} (hb : blocks S b = some (stBlk c))
    (hc : c.length = 64) (hs : slice c 0 4 = (bytesOfInt 4 v).map .int) (hw : wrapInt true 4 v = v) :
    IntAt (mem S) b 0 v := by
  have hx := xblk_static S hb hc
  refine ⟨hx.live (by rw [hc]; simp) (by decide), fun i hi => ?_⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton]
  rw [← hw]; exact hx.cell (by decide) (by decide) (by decide) (by rw [hc]; decide) hs true

theorem zeroCell {b : BlockId} (hb : blocks S b = some (stBlk (pad 64 []))) (w : Nat) (hw : 0 < w) (h8 : w ∣ 8)
    (s : Bool) : CellsAt (mem S) b 0 w s [0] := by
  have hx := xblk_static S hb (by decide)
  have hw8 : w ≤ 8 := Nat.le_of_dvd (by decide) h8
  refine ⟨hx.live (by simp [pad]; omega) h8, fun i hi => ?_⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton]
  have := hx.cell (v := 0) hw h8 (Nat.dvd_zero w) (by simp [pad]; omega)
    (by rw [show pad 64 [] = List.replicate 64 (.int 0) from rfl]; exact slice_zeros (by omega)) s
  rw [this]; simp [wrapInt]

theorem ptrToAt_of {b : BlockId} {c : List AByte} {k off : Nat} (hb : blocks S b = some (stBlk c))
    (hc : c.length = 64) (hs : slice c 0 8 = fr (hp S k off)) : PtrToAt (mem S) b 0 (base S + k) off :=
  ⟨hp S k off, (xblk_static S hb hc).ptr (by decide) (by decide) (by rw [hc]; decide) hs, .inl rfl⟩

theorem pad_fr (p : Ptr) : (pad 64 (fr p)).length = 64 := by simp [pad, fr]
theorem slice_pad_fr (p : Ptr) : slice (pad 64 (fr p)) 0 8 = fr p := rfl

/-! ## Cells of the heap -/

theorem zstat {x : String} (hx : (0, x) ∈ staticPairs := by decide)
    (hn : x ∉ (specials S).map Prod.fst := by rw [specials_names]; decide) :
    IntAt (mem S) (S.blk 0 x) 0 0 := zeroCell S (blocks_zero S hx hn) 4 (by decide) (by decide) true

theorem sint {x : String} {v : Int} (hq : (x, pad 64 (ints4 [v])) ∈ specials S)
    (hw : wrapInt true 4 v = v) (hs : slice (pad 64 (ints4 [v])) 0 4 = (bytesOfInt 4 v).map .int) :
    IntAt (mem S) (S.blk 0 x) 0 v :=
  intAt_of S (blocks_special S hq) (by simp [pad, ints4, bytesOfInt]) hs hw

/-- A special `unsigned long` static (a `DYNALLSTAT` size, v18): its four
`int` bytes and four zero bytes are the eight of `v`. -/
theorem sulong {x : String} {v : Int} (hq : (x, pad 64 (ints4 [v])) ∈ specials S)
    (hw : wrapInt false 8 v = v) (hs : slice (pad 64 (ints4 [v])) 0 8 = (bytesOfInt 8 v).map .int) :
    CellsAt (mem S) (S.blk 0 x) 0 8 false [v] := by
  have hc : (pad 64 (ints4 [v])).length = 64 := by simp [pad, ints4, bytesOfInt]
  have hx := xblk_static S (blocks_special S hq) hc
  refine ⟨hx.live (by rw [hc]; simp) (by decide), fun i hi => ?_⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton]
  rw [← hw]; exact hx.cell (by decide) (by decide) (by decide) (by rw [hc]; decide) hs false

theorem sptr {x : String} {k off : Nat} (hq : (x, pad 64 (fr (hp S k off))) ∈ specials S) :
    PtrToAt (mem S) (S.blk 0 x) 0 (base S + k) off :=
  ptrToAt_of S (blocks_special S hq) (pad_fr _) (slice_pad_fr _)

/-- A special pointer static holding its literal pointer (`PtrAt`, `NautyState.stats`). -/
theorem sptrLit {x : String} {k off : Nat} (hq : (x, pad 64 (fr (hp S k off))) ∈ specials S) :
    PtrAt (mem S) (S.blk 0 x) 0 (hp S k off) :=
  (xblk_static S (blocks_special S hq) (pad_fr _)).ptr (by decide) (by decide) (by rw [pad_fr]; decide)
    (slice_pad_fr _)

theorem snull {x : String} (hq : (x, pad 64 (fr (.addr 0))) ∈ specials S) :
    PtrAt (mem S) (S.blk 0 x) 0 (.addr 0) :=
  (xblk_static S (blocks_special S hq) (pad_fr _)).ptr (by decide) (by decide) (by rw [pad_fr]; decide)
    (slice_pad_fr _)

theorem hlive (k : Nat) (hk : k < 16) {sz w : Nat} (hsz : sz ≤ (heapBytes k).length) (hw : w ∣ 16) :
    LiveAt (mem S) (base S + k) sz w := (xblk_heap S hk).live hsz hw

theorem hcell (k : Nat) (hk : k < 16) {off w : Nat} {v : Int} (hw : 0 < w) (hw16 : w ∣ 16) (hoff : w ∣ off)
    (hn : off + w ≤ (heapBytes k).length) (hb : slice (heapBytes k) off w = (bytesOfInt w v).map .int)
    (s : Bool) {v' : Int} (hv : wrapInt s w v = v') : CellsAt (mem S) (base S + k) off w s [v'] := by
  refine ⟨hlive S k hk (by simpa using hn) (Nat.dvd_trans (Nat.dvd_refl w) hw16), fun i hi => ?_⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton]
  rw [← hv]; exact (xblk_heap S hk).cell hw hw16 hoff hn hb s

theorem statsCell {off w : Nat} {v : Int} (hw : 0 < w) (hw16 : w ∣ 16) (hoff : w ∣ off) (hn : off + w ≤ 88)
    (hb : slice statsBytes off w = (bytesOfInt w v).map .int) (s : Bool) {v' : Int} (hv : wrapInt s w v = v') :
    CellsAt (mem S) (H S).stats off w s [v'] :=
  hcell S 5 (by decide) hw hw16 hoff hn hb s hv

theorem heap_tab {k w len : Nat} {f : Nat → Nat} (hk : k < 16) (he : heapBytes k = intTab w f len) (hw : 0 < w)
    (hw16 : w ∣ 16) (s : Bool) {g : Nat → Int} (hg : ∀ i, i < len → wrapInt s w (f i) = g i) :
    CellsAt (mem S) (base S + k) 0 w s ((List.range len).map g) :=
  XBlk.tab (he ▸ xblk_heap S hk) hw hw16 s hg

/-- An empty set at offset 0 of a heap block of two zero words. -/
theorem emptySet {k : Nat} (hk : k < 16) (he : heapBytes k = intTab 8 (fun _ => 0) (Graphs.words nV)) :
    SetAt (mem S) nV (base S + k) 0 VSet.empty := by
  refine ⟨List.replicate (Graphs.words nV) 0, ?_, RefineModel.rep_empty nV⟩
  have := heap_tab S hk he (by decide) (by decide) false (g := fun _ => 0) (fun i _ => by simp [wrapInt])
  have e : (List.range 2).map (fun _ => (0 : Int)) = [0, 0] := rfl
  simp only [words_nV, e] at this
  simpa [WordsAt, words_nV] using this

/-- `initial`'s active set, the cell's start 0: bit 63 of word 0. -/
theorem activeSet : SetAt (mem S) nV (base S + 6) 0 st.active := by
  have hws : addEl (zeroSuffix (Graphs.words nV) 0) 0 = [(2 ^ 63 : BitVec 64), 0] := by decide +kernel
  refine ⟨[(2 ^ 63 : BitVec 64), 0], ?_, hws ▸ active_init (n := nV) (by decide)⟩
  have := heap_tab S (k := 6) (by decide) rfl (by decide) (by decide) false
    (g := fun i => if i = 0 then ((2 ^ 63 : Nat) : Int) else 0) (fun i hi => by revert i; decide)
  have e : (List.range 2).map (fun i => if i = 0 then ((2 ^ 63 : Nat) : Int) else 0) = [2 ^ 63, 0] := by decide
  simp only [words_nV, e] at this
  simpa [WordsAt, words_nV] using this

theorem heapBytes_g : heapBytes 3 = intTab 8 gw (nV * Graphs.words nV) := rfl

/-- **The graph's rows**: row `i` at `16 i`, its two words `G`'s. -/
theorem rowsAt : RowsAt (mem S) nV (H S).g 0 ctx.g := by
  have hsz : ctx.g.size = nV := by
    simp only [ctx, rowsOf, List.size_toArray, List.length_map, List.length_range]
  refine ⟨hsz, fun i hi => ?_⟩
  have hi' : i < nV := hsz ▸ hi
  refine ⟨row G ⟨i, hi'⟩, ⟨?_, fun k hk => ?_⟩, ?_⟩
  · refine hlive S 3 (by decide) ?_ (by decide)
    rw [heapBytes_g, length_intTab, words_nV]; simp only [row, List.length_map, List.length_range, words_nV]
    omega
  · simp only [List.length_map, row, List.length_range, words_nV] at hk
    simp only [List.getElem_map, row, List.getElem_range]
    have hj : 2 * i + k < nV * Graphs.words nV := by rw [words_nV]; omega
    have hs := slice_intTab (w := 8) (f := gw) hj
    have hoff : 0 + 8 * Graphs.words nV * i + 8 * k = 8 * (2 * i + k) := by rw [words_nV]; omega
    rw [hoff]
    have hg : gw (2 * i + k) = (G.word ⟨i, hi'⟩ k).toNat := by
      have h1 : (2 * i + k) / 2 = i := by omega
      have h2 : (2 * i + k) % 2 = k := by omega
      simp only [gw, h1, h2, hi', ↓reduceDIte]
    rw [hg] at hs
    have hx : XBlk (mem S) (base S + 3) 16 (intTab 8 gw (nV * Graphs.words nV)) :=
      heapBytes_g ▸ xblk_heap S (k := 3) (by decide)
    have := hx.cell (v := ((G.word ⟨i, hi'⟩ k).toNat : Int)) (by decide)
      (by decide) (Nat.dvd_mul_right 8 _) (by rw [length_intTab, words_nV]; omega) hs false
    rw [wrapInt_unsigned (by simpa using (G.word ⟨i, hi'⟩ k).isLt)] at this
    exact this
  · have := rep_row G nV_pos ⟨i, hi'⟩
    rwa [getElem!_pos _ i hi] at this

theorem mem_specials {x : String} {c : List AByte} (h : (x, c) ∈ specials S := by simp [specials]) :
    (x, c) ∈ specials S := h

theorem zeroAt (k : Nat) {w len : Nat} (he : heapBytes k = intTab w (fun _ => 0) len) :
    (heapBytes k).length = w * len := by rw [he, length_intTab]

theorem writable_of {b : BlockId} (hf : b ∈ staticBlocks S ∨ base S ≤ b) {blk : Block}
    (hg : blocks S b = some blk) :
    blk.kind = .object true ∧ blockConstFree blk = true ∧ blockVolFree blk = true := by
  obtain ⟨hk, ht⟩ := blocks_shape S (not_fn S hf) hg
  exact ⟨hk, by rw [blockConstFree, ht]; rfl, by rw [blockVolFree, ht]; rfl⟩

theorem slice_frs (ps : List Ptr) (tl : List AByte) {j : Nat} (hj : j < ps.length) :
    slice (ps.flatMap fr ++ tl) (8 * j) 8 = fr ps[j] := by
  have hu : ∀ p ∈ ps, (fr p).length = 8 := fun _ _ => by simp [fr]
  apply List.ext_getElem (by simp [slice, fr])
  intro i h1 h2
  simp only [slice, List.length_map, List.length_range] at h1
  simp only [slice, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by rw [length_flatMap_uniform _ 8 _ hu]; omega),
    getElem?_flatMap_uniform fr 8 ps hu j i h1]
  simp [List.getElem?_eq_getElem hj, fr, h1]

/-- A slice past a prefix is the rest's. -/
theorem slice_append_right (a b : List AByte) {off w : Nat} (h : a.length ≤ off) :
    slice (a ++ b) off w = slice b (off - a.length) w := by
  simp only [slice]
  apply List.map_congr_left
  intro i _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  congr 2
  omega

/-- `dispatch`'s pointers' bytes: 64. -/
theorem dispatchPtrs_bytes : ((dispatchPtrs S).flatMap fr).length = 64 := by
  rw [length_flatMap_uniform _ 8 _ (fun _ _ => by simp [fr])]; rfl

/-- `dispatch`'s `cleanup` (80) is zero bytes. -/
theorem dispatch_slice80 : slice (dispatchBytes S) 80 8 = (bytesOfInt 8 0).map .int := by
  rw [dispatchBytes, slice_append_right _ _ (by rw [dispatchPtrs_bytes]; decide), dispatchPtrs_bytes]
  exact slice_zeros (by decide)

/-- `pad 64` of a short list has length at most 4096. -/
theorem pad64_len {bs : List AByte} (h : bs.length ≤ 64) : (pad 64 bs).length ≤ 4096 := by
  simp only [pad, List.length_append, List.length_replicate]; omega

theorem fr_len (p : Ptr) : (fr p).length = 8 := by simp [fr]

theorem ints4_len (v : Int) : (ints4 [v]).length = 4 := by simp [ints4, bytesOfInt]

/-- Every special static's bytes fit a `sz ≤ 4096` block. -/
theorem specials_len : ∀ q ∈ specials S, q.2.length ≤ 4096 := by
  intro q hq
  simp only [specials, List.mem_cons, List.mem_nil_iff, or_false] at hq
  repeat' rcases hq with rfl | hq
  all_goals first
    | exact pad64_len (by rw [ints4_len]; decide)
    | exact pad64_len (by rw [fr_len]; decide)
    | (rw [dispatchBytes, List.length_append, dispatchPtrs_bytes]; decide)

theorem intArr_id : IntArr ((List.range nV).map fun (i : Nat) => (i : Int)) (Array.range nV) :=
  ⟨by simp, fun i hi => by simp at hi; simp [hi]⟩

/-! ## No ambiguity (`MemOK.ambFresh`, `MemOK.ambAdj`) -/

/-- A byte that is no fragment of an ambiguous pointer. -/
def NoAmbByte (x : AByte) : Prop := ∀ b₁ b₂ j s k, x ≠ .frag (.amb b₁ b₂ j s) k

theorem noAmb_int (v : BitVec 8) : NoAmbByte (.int v) := fun _ _ _ _ _ h => by cases h

theorem noAmb_frag {p : Ptr} (hp : ∀ b₁ b₂ j s, p ≠ .amb b₁ b₂ j s) (k : Nat) : NoAmbByte (.frag p k) :=
  fun b₁ b₂ j s _ h => by cases h; exact hp b₁ b₂ j s rfl

theorem noAmb_ints {bs : List AByte} (h : ∀ x ∈ bs, ∃ v, x = .int v) : ∀ x ∈ bs, NoAmbByte x := fun x hx => by
  obtain ⟨v, rfl⟩ := h x hx; exact noAmb_int v

theorem noAmb_replicate (k : Nat) (v : BitVec 8) : ∀ x ∈ List.replicate k (AByte.int v), NoAmbByte x := fun x hx => by
  rw [(List.mem_replicate.1 hx).2]; exact noAmb_int v

theorem noAmb_fr {p : Ptr} (hp : ∀ b₁ b₂ j s, p ≠ .amb b₁ b₂ j s) : ∀ x ∈ fr p, NoAmbByte x := fun x hx => by
  simp only [fr, List.mem_map] at hx
  obtain ⟨i, -, rfl⟩ := hx
  exact noAmb_frag hp i

theorem noAmb_append {as bs : List AByte} (ha : ∀ x ∈ as, NoAmbByte x) (hb : ∀ x ∈ bs, NoAmbByte x) :
    ∀ x ∈ as ++ bs, NoAmbByte x := fun x hx => (List.mem_append.1 hx).elim (ha x) (hb x)

theorem noAmb_pad (k : Nat) {bs : List AByte} (h : ∀ x ∈ bs, NoAmbByte x) : ∀ x ∈ pad k bs, NoAmbByte x :=
  noAmb_append h (noAmb_replicate _ 0)

theorem blk_ne_amb (b o : Nat) (s : PtrSub) : ∀ b₁ b₂ j s', (Ptr.blk b o s) ≠ .amb b₁ b₂ j s' :=
  fun _ _ _ _ h => by cases h

theorem addr_ne_amb (a : BitVec 64) : ∀ b₁ b₂ j s', (Ptr.addr a) ≠ .amb b₁ b₂ j s' :=
  fun _ _ _ _ h => by cases h

theorem mkBlk_noAmb {sz al : Nat} {a : Option Nat} {sh : Bool} {ow : Owner} {bs : List AByte}
    (h : ∀ x ∈ bs, NoAmbByte x) (i : Nat) : NoAmbByte ((mkBlk sz al a sh ow bs).contents i) := by
  show NoAmbByte (bs.getD i .undef)
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < bs.length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]; exact h _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]; exact fun _ _ _ _ _ h => by cases h

/-- **A memory holding no ambiguity** (no ambiguous fragment, no recorded
comparison or external call), with every class a singleton, has fresh
identifiers and adjacent candidates. -/
theorem amb_of {m : Mem} (hc : m.constraints = []) (he : ∀ f, m.extCalls f = none) (hr : m.ambRep = id)
    (hb : ∀ b blk, m.blocks b = some blk → ∀ i, NoAmbByte (blk.contents i)) : AmbFresh m ∧ AmbAdj m := by
  have hno : ∀ b₁ b₂ j, ¬ m.AmbAt b₁ b₂ j := by
    rintro b₁ b₂ j (⟨b, blk, i, s, k, hbk, -, -, -, hx⟩ | ⟨c, hcm, -⟩ | ⟨f, h, cs, hf, -⟩)
    · exact hb b blk hbk i b₁ b₂ j s k hx
    · rw [hc] at hcm; cases hcm
    · rw [he f] at hf; cases hf
  exact ⟨⟨fun k _ j hj => by rw [hr]; exact hj, fun _ _ _ ha => (hno _ _ _ ha).elim,
    fun _ _ _ _ _ _ ha => (hno _ _ _ ha).elim⟩, fun _ _ _ ha => (hno _ _ _ ha).elim⟩

theorem intTab_noAmb (w f len) : ∀ x ∈ intTab w f len, NoAmbByte x := fun x h => by
  simp only [intTab, List.mem_flatMap, List.mem_map] at h
  obtain ⟨_, _, v, _, rfl⟩ := h
  exact noAmb_int v

theorem ints4_noAmb (cs : List Int) : ∀ x ∈ ints4 cs, NoAmbByte x := fun x h => by
  simp only [ints4, List.mem_flatMap, List.mem_map] at h
  obtain ⟨_, _, v, _, rfl⟩ := h
  exact noAmb_int v

theorem nil_noAmb : ∀ x ∈ ([] : List AByte), NoAmbByte x := fun _ h => nomatch h

theorem tabBytes_noAmb (x : String) : ∀ y ∈ tabBytes x, NoAmbByte y := by
  unfold tabBytes
  split
  · exact intTab_noAmb _ _ _
  · split
    · exact intTab_noAmb _ _ _
    · split
      · exact noAmb_pad _ nil_noAmb
      · exact intTab_noAmb _ _ _

theorem flatMap_fr_noAmb {ps : List Ptr} (h : ∀ p ∈ ps, ∀ b₁ b₂ j s, p ≠ .amb b₁ b₂ j s) :
    ∀ x ∈ ps.flatMap fr, NoAmbByte x := fun x hx => by
  obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
  exact noAmb_fr (h p hp) x hx

theorem dispatchBytes_noAmb : ∀ x ∈ dispatchBytes S, NoAmbByte x :=
  noAmb_append (flatMap_fr_noAmb fun p hp => by
    simp only [dispatchPtrs, List.mem_map] at hp
    obtain ⟨_, -, rfl⟩ := hp
    exact blk_ne_amb _ _ _) (noAmb_replicate _ 0)

theorem specials_noAmb : ∀ q ∈ specials S, ∀ x ∈ q.2, NoAmbByte x := by
  intro q hq
  simp only [specials, List.mem_cons, List.mem_nil_iff, or_false] at hq
  repeat' rcases hq with rfl | hq
  all_goals first
    | exact noAmb_pad _ (ints4_noAmb _)
    | exact noAmb_pad _ (noAmb_fr (blk_ne_amb _ _ _))
    | exact noAmb_pad _ (noAmb_fr (addr_ne_amb _))
    | exact dispatchBytes_noAmb S

theorem heapBytes_noAmb (k : Nat) : ∀ x ∈ heapBytes k, NoAmbByte x := by
  unfold heapBytes
  split
  all_goals first
    | exact intTab_noAmb _ _ _
    | exact noAmb_pad _ (noAmb_append (noAmb_replicate _ 0) (ints4_noAmb _))

theorem heapBlk_noAmb {sz a : Nat} {bs : List AByte} (h : ∀ x ∈ bs, NoAmbByte x) (i : Nat) :
    NoAmbByte ((heapBlk sz a bs).contents i) := mkBlk_noAmb h i

theorem stBlk_noAmb {bs : List AByte} (h : ∀ x ∈ bs, NoAmbByte x) (i : Nat) :
    NoAmbByte ((stBlk bs).contents i) := mkBlk_noAmb h i

theorem tabBlk_noAmb (x : String) (i : Nat) : NoAmbByte ((tabBlk x).contents i) :=
  mkBlk_noAmb (tabBytes_noAmb x) i

theorem killBlk_noAmb (i : Nat) : NoAmbByte (killBlk.contents i) := mkBlk_noAmb (noAmb_pad _ nil_noAmb) i

/-- **No byte of `mem S` is an ambiguous fragment.** -/
theorem blocks_noAmb {b : BlockId} {blk : Block} (h : (mem S).blocks b = some blk) (i : Nat) :
    NoAmbByte (blk.contents i) := by
  rw [mem_blocks] at h
  unfold blocks at h
  split at h
  · split at h
    · rw [← Option.some.inj h]; exact heapBlk_noAmb (heapBytes_noAmb _) i
    · cases h
  · split at h
    · rw [← Option.some.inj h]; exact killBlk_noAmb i
    · split at h
      · rw [← Option.some.inj h]; exact tabBlk_noAmb _ i
      · split at h
        · rename_i hs; rw [← Option.some.inj h]; exact stBlk_noAmb (specials_noAmb S _ (Classical.choose_spec hs).1) i
        · split at h
          · rw [← Option.some.inj h]; exact stBlk_noAmb (noAmb_pad _ nil_noAmb) i
          · split at h
            · rw [← Option.some.inj h]; exact fun _ _ _ _ _ e => by cases e
            · cases h

/-- **`mem S` holds no ambiguity.** -/
theorem mem_amb : AmbFresh (mem S) ∧ AmbAdj (mem S) :=
  amb_of rfl (fun _ => rfl) rfl fun _ _ h => blocks_noAmb S h

/-- **No pointer cell of `mem S` holds an ambiguous pointer** (v17 item 14):
its bytes are no ambiguous pointer's fragments. -/
theorem ptrCell_not_amb {b : BlockId} {off al : Nat} {q : Ptr} (h : ptrCellAt (mem S) b off al = some q) :
    ∀ b₁ b₂ i s, q ≠ .amb b₁ b₂ i s := by
  intro b₁ b₂ i s hq
  subst hq
  unfold ptrCellAt at h
  split at h
  · rename_i blk hb
    split at h
    · exact blocks_noAmb S hb off _ _ _ _ _ (wholePtr_head h)
    · cases h
  · cases h

/-! ## The state -/

/-- **`NautyState` holds**, of the memory `mem S`, the ghost heap `H S` (all
of it `malloc`'s blocks, `heapBlk_alloc`), the graph `G` of 65 vertices and
the root state `st`. -/
theorem nautyState : NautyState S (mem S) (H S) inf ctx st := by
  have hw : Graphs.words nV = 2 := words_nV
  refine {
    n_eq := sint S (mem_specials S) (by decide) (by decide)
    m_eq := by rw [hw]; exact sint S (mem_specials S) (by decide) (by decide)
    g := ⟨sptr S (mem_specials S), rowsAt S⟩
    canong := ⟨sptr S (mem_specials S), hlive S 4 (by decide) (by rw [zeroAt 4 rfl]; decide) (by decide),
      by simp [st, initial], by simp [st, initial], fun i _ h => absurd h (by simp [st, initial])⟩
    orbits := ⟨sptr S (mem_specials S), ⟨_, heap_tab S (k := 2) (by decide) rfl (by decide) (by decide) true
      (g := fun i => (i : Int)) (fun i hi => by revert i; decide), intArr_id⟩⟩
    stats := sptrLit S (k := 5) (off := 0) (mem_specials S)
    lab := ⟨_, heap_tab S (k := 0) (by decide) rfl (by decide) (by decide) true
      (g := fun i => (i : Int)) (fun i hi => by revert i; decide), intArr_id⟩
    ptn := ⟨_, heap_tab S (k := 1) (by decide) rfl (by decide) (by decide) true
      (g := fun i => if i < nV - 1 then (2000000002 : Int) else 0) (fun i hi => by revert i; decide),
      by refine ⟨by decide, ?_⟩; decide⟩
    active := ⟨sptr S (mem_specials S), activeSet S⟩
    fixedpts := ⟨sptr S (mem_specials S), emptySet S (k := 7) (by decide) rfl⟩
    firstcode := ⟨sptr S (mem_specials S), hlive S 8 (by decide) (by rw [zeroAt 8 rfl]; decide) (by decide),
      by simp [st, initial], show 1 ≤ nV + 2 by decide, fun i h1 h2 => absurd h2 (show ¬ i < 1 by omega)⟩
    canoncode := ⟨sptr S (mem_specials S), hlive S 9 (by decide) (by rw [zeroAt 9 rfl]; decide) (by decide),
      by simp [st, initial], show 1 ≤ nV + 2 by decide, fun i h1 h2 => absurd h2 (show ¬ i < 1 by omega)⟩
    firsttc := ⟨sptr S (mem_specials S), hlive S 10 (by decide) (by rw [zeroAt 10 rfl]; decide) (by decide),
      by simp [st, initial], show 1 ≤ nV + 2 by decide, fun i h1 h2 => absurd h2 (show ¬ i < 1 by omega)⟩
    firstlab := ⟨sptr S (mem_specials S), by
      simp only [NatsIf, H, Bool.false_eq_true, ↓reduceIte]
      exact hlive S 11 (by decide) (by rw [zeroAt 11 rfl]; decide) (by decide)⟩
    canonlab := ⟨sptr S (mem_specials S), by
      simp only [NatsIf, H, Bool.false_eq_true, ↓reduceIte]
      exact hlive S 12 (by decide) (by rw [zeroAt 12 rfl]; decide) (by decide)⟩
    workperm := ⟨sptr S (mem_specials S), hlive S 13 (by decide) (by rw [zeroAt 13 rfl]; decide) (by decide)⟩
    store := by
      refine ⟨sptr S (mem_specials S), ?_, ?_, rfl, by simp [st, initial],
        fun i h => absurd h (by simp [st, initial]),
        hlive S 14 (by decide) (by rw [zeroAt 14 rfl]; decide) (by decide),
        fun b₁ _ i _ s _ h1 _ => absurd rfl (ptrCell_not_amb S h1 b₁ _ i s)⟩
      · have := sptr S (k := 14) (off := 8 * workWords) (x := "worktop") (mem_specials S)
        rw [hw]; exact this
      · have := sptr S (k := 14) (off := 0) (x := "fmptr") (mem_specials S)
        show PtrToAt _ _ 0 (base S + 14) _
        simpa [st, initial] using this
    samerows := zstat S
    comp_canon := zstat S
    eqlev_first := zstat S
    eqlev_canon := show IntAt _ _ 0 (-1) from sint S (mem_specials S) (by decide) (by decide)
    gca_first := zstat S
    gca_canon := zstat S
    canonlevel := zstat S
    noncheaplevel := show IntAt _ _ 0 1 from sint S (mem_specials S) (by decide) (by decide)
    allsamelevel := zstat S
    cosetindex := zstat S
    stabvertex := zstat S
    invarsuclevel := ⟨0, zstat S⟩
    invapplics := ⟨0, zeroCell S (blocks_zero S (by decide) (by rw [specials_names]; decide)) 8 (by decide)
      (by decide) false⟩
    invsuccesses := ⟨0, zeroCell S (blocks_zero S (by decide) (by rw [specials_names]; decide)) 8 (by decide)
      (by decide) false⟩
    numnodes := statsCell S (by decide) (by decide) (by decide) (by decide) (v := 0) (by decide) false (by decide)
    tctotal := statsCell S (by decide) (by decide) (by decide) (by decide) (v := 0) (by decide) false (by decide)
    canupdates := statsCell S (by decide) (by decide) (by decide) (by decide) (v := 0) (by decide) false (by decide)
    numbadleaves := statsCell S (by decide) (by decide) (by decide) (by decide) (v := 0) (by decide) false (by decide)
    numorbits := statsCell S (by decide) (by decide) (by decide) (by decide) (v := 65) (by decide) true (by decide)
    numgenerators := statsCell S (by decide) (by decide) (by decide) (by decide) (v := 0) (by decide) true (by decide)
    errstatus := statsCell S (by decide) (by decide) (by decide) (by decide) (v := 0) (by decide) true (by decide)
    maxlevel := fun h => absurd h (by simp [H])
    lt := by
      intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact Nat.lt_of_lt_of_le (kept_lt S hb) (Nat.le_add_right _ _)
      · simp only [heapBlocks, H, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_nil_iff,
          or_false] at hb
        have e : (mem S).next = base S + 16 := rfl
        rw [e]
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp
    statsLive := hlive S 5 (by decide) (by decide) (by decide)
    grpsize := ⟨⟨0, statsCell S (by decide) (by decide) (by decide) (by decide) (v := 0) (by decide) false (by decide)⟩,
      0, by simp, statsCell S (by decide) (by decide) (by decide) (by decide) (v := 0) (by decide) true (by decide)⟩
    kill := by
      have hb := blocks_kill S
      have hx : XBlk (mem S) (S.blk 0 "nauty_kill_request") 8 (pad 64 []) :=
        ⟨⟨killBlk, hb, rfl, rfl, rfl, .inl (Nat.dvd_refl 8), .inl (Nat.dvd_refl 8), rfl, fun _ => rfl⟩⟩
      refine ⟨hx.live (by decide) (by decide), by decide, _, hb, ?_⟩
      decide
    killAddr := fun blk hg => by
      rw [mem_blocks, blocks_kill] at hg; cases hg; exact ⟨_, rfl⟩
    chain := ⟨.inr (zeroCell S (blocks_zero S (by decide) (by rw [specials_names]; decide)) 8 (by decide)
      (by decide) false), fun i h => absurd h (by simp [H])⟩
    dispatch := by
      have hl : (dispatchBytes S).length = 96 := by
        rw [dispatchBytes, List.length_append, dispatchPtrs_bytes]; rfl
      have hx := xblk_stBlk S (blocks_special S (x := "dispatch") (c := dispatchBytes S) (mem_specials S))
      have hj : ∀ j (hj : j < 8), ptrCellAt (mem S) (S.blk 0 "dispatch") (8 * j) 8 =
          some ((dispatchPtrs S)[j]'(by simp [dispatchPtrs]; omega)) := fun j hj =>
        hx.ptr (by decide) (Nat.dvd_mul_right 8 j) (by rw [hl]; omega) (slice_frs _ _ _)
      refine ⟨hj 0 (by decide), hj 1 (by decide), hj 2 (by decide), hj 3 (by decide), hj 5 (by decide),
        hj 6 (by decide), hj 7 (by decide), .inr ⟨hx.live (by rw [hl]; decide) (by decide), fun i hi => ?_⟩⟩
      simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
      simp only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton]
      exact (hx.cell (v := 0) (by decide) (by decide) (by decide) (by rw [hl]; decide) (dispatch_slice80 S) false).trans
        (by simp [wrapInt])
    options := ⟨sint S (mem_specials S) (by decide) (by decide), zstat S, zstat S, zstat S, zstat S,
      sint S (mem_specials S) (by decide) (by decide), snull S (mem_specials S), snull S (mem_specials S),
      snull S (mem_specials S), snull S (mem_specials S), snull S (mem_specials S),
      ⟨0, zstat S⟩, ⟨0, zstat S⟩, ⟨0, zstat S⟩⟩
    defltwork := sptr S (mem_specials S)
    tcells := fun p hp => absurd hp (by simp [H])
    chainLive := fun b hb => absurd hb (by simp [H, chainBlocks])
    dyns := by
      intro e he
      simp only [nautyDynTable, dynArrs, H, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        List.not_mem_nil, or_false] at he
      have hh : ∀ k, k < 16 → ∃ b, (mem S).blocks (base S + k) = some b ∧ EnvHeapBlk b :=
        fun k hk => ⟨_, by rw [mem_blocks]; exact blocks_heap S hk, rfl, rfl, rfl⟩
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨nV + 2, ?_⟩; unfold DynAt; dsimp only [H]; exact ⟨by decide, sulong S (mem_specials S) (by decide) (by decide), sptr S (mem_specials S),
          hlive S 10 (by decide) (by simp only [heapBytes, length_intTab]; omega) (by decide), hh 10 (by decide)⟩
      · refine ⟨nV + 2, ?_⟩; unfold DynAt; dsimp only [H]; exact ⟨by decide, sulong S (mem_specials S) (by decide) (by decide), sptr S (mem_specials S),
          hlive S 9 (by decide) (by simp only [heapBytes, length_intTab]; omega) (by decide), hh 9 (by decide)⟩
      · refine ⟨nV + 2, ?_⟩; unfold DynAt; dsimp only [H]; exact ⟨by decide, sulong S (mem_specials S) (by decide) (by decide), sptr S (mem_specials S),
          hlive S 8 (by decide) (by simp only [heapBytes, length_intTab]; omega) (by decide), hh 8 (by decide)⟩
      · refine ⟨nV, ?_⟩; unfold DynAt; dsimp only [H]; exact ⟨by decide, sulong S (mem_specials S) (by decide) (by decide), sptr S (mem_specials S),
          hlive S 13 (by decide) (by simp only [heapBytes, length_intTab]; omega) (by decide), hh 13 (by decide)⟩
      · refine ⟨nV, ?_⟩; unfold DynAt; dsimp only [H]; exact ⟨by decide, sulong S (mem_specials S) (by decide) (by decide), sptr S (mem_specials S),
          hlive S 12 (by decide) (by simp only [heapBytes, length_intTab]; omega) (by decide), hh 12 (by decide)⟩
      · refine ⟨nV, ?_⟩; unfold DynAt; dsimp only [H]; exact ⟨by decide, sulong S (mem_specials S) (by decide) (by decide), sptr S (mem_specials S),
          hlive S 11 (by decide) (by simp only [heapBytes, length_intTab]; omega) (by decide), hh 11 (by decide)⟩
      · refine ⟨4, ?_⟩; unfold DynAt; dsimp only [H]; exact ⟨by decide, sulong S (mem_specials S) (by decide) (by decide), sptr S (mem_specials S),
          hlive S 15 (by decide) (by decide) (by decide), hh 15 (by decide)⟩
      · refine ⟨2, ?_⟩; unfold DynAt; dsimp only [H]; exact ⟨by decide, sulong S (mem_specials S) (by decide) (by decide), sptr S (mem_specials S),
          hlive S 7 (by decide) (by decide) (by decide), hh 7 (by decide)⟩
      · refine ⟨2, ?_⟩; unfold DynAt; dsimp only [H]; exact ⟨by decide, sulong S (mem_specials S) (by decide) (by decide), sptr S (mem_specials S),
          hlive S 6 (by decide) (by decide) (by decide), hh 6 (by decide)⟩
    allocM := ⟨2, sint S (mem_specials S) (by decide) (by decide), by decide⟩
    unshared := fun b hb blk hg => by
      obtain ⟨c, hc⟩ := blocks_low S hb
      rw [mem_blocks, hc] at hg; cases hg; rfl
    writable := fun b hb blk hg => writable_of S (by
      rcases List.mem_append.1 hb with h | h
      · exact .inl h
      · right
        have hh : ∀ x ∈ heapBlocks (H S), base S ≤ x := by simp [heapBlocks, H]
        exact hh b h) (by rw [mem_blocks] at hg; exact hg) }

/-- **Every heap block is `malloc`'s**: `EnvOps.alloc`'s block (`Mem.alloc`
with alignment 1, type `unknown`, owner `envHeap`), revealed at a
16-aligned address as `EnvOps.alloc` reveals it, then written. -/
theorem heap_is_malloc : ∀ b ∈ heapBlocks (H S), ∃ sz a bs blk,
    (Mem.empty.alloc sz 1 .unknown (.object true) .envHeap false).1.blocks Mem.empty.next = some blk ∧
      16 ∣ a ∧ (mem S).blocks b = some (revealWrite blk a bs) := by
  have hk : ∀ k, k < 16 → ∃ sz a bs blk,
      (Mem.empty.alloc sz 1 .unknown (.object true) .envHeap false).1.blocks Mem.empty.next = some blk ∧
        16 ∣ a ∧ (mem S).blocks (base S + k) = some (revealWrite blk a bs) := by
    intro k hk
    obtain ⟨blk, hb, he⟩ := heapBlk_alloc Mem.empty rfl (heapBytes k).length (heapAddr k) (heapBytes k)
    exact ⟨_, _, _, blk, hb, dvd_heapAddr k, by rw [mem_blocks, blocks_heap S hk, he]⟩
  intro b hb
  simp only [heapBlocks, H, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using hk 0 (by decide)
  all_goals exact hk _ (by decide)

/-! The theorems use only the standard axioms. -/

/-- info: 'LvccNautyProofs.Top.NonVacuous.nautyState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nautyState

/-- info: 'LvccNautyProofs.Top.NonVacuous.heap_is_malloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms heap_is_malloc

end LvccNautyProofs.Top.NonVacuous

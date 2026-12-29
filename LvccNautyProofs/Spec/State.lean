/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Link
import TrackerTheorems.VCG.CallLibc

/-!
# nauty.c's search state as HexGraphIso's `Search` (WP0, frozen)

`NautyState L m H ctx st` says the memory `m` holds HexGraphIso's search state
`st` (`Hex.GraphIso.Nauty.Search n`), at the bound `inf`, for the graph
`ctx`: nauty.c's statics (resolved from unit 0) and the blocks they point
to (the ghost record `H`) hold each field of `st`.

| `Search` field | nauty.c |
|---|---|
| `lab`, `ptn` | the caller's `lab`, `ptn` (parameters of the search functions; `H.lab`, `H.ptn`) |
| `active`, `fixedpts` | `active`, `fixedpts` (`DYNALLSTAT` sets) |
| `orbits` | `*orbits` (the caller's array, `H.orbits`) |
| `autos`, `wsCap` | the workspace `workspace .. worktop`, `fmptr` (pair `i` at words `2mi`, `2mi+m`) |
| `firstcode`, `canoncode` | `firstcode`, `canoncode` (`short`), entries `1 ≤ i < H.dfn.firstcode` (`canoncode`) only |
| `firsttc` | `firsttc` (`int`), entries `1 ≤ i < H.dfn.firsttc` only |
| `firstlab`, `canonlab` | `firstlab`, `canonlab` (`int`), once `H.dfn.leaf` |
| `workperm` | none: `workperm` (`int`) is scratch, only its room is held |
| `canong` | the caller's `canong` rows (`H.canong`), rows `i < samerows` only |
| `samerows` … `stabvertex` | the `int` statics of the same names |
| `numnodes`, `tctotal`, `canupdates`, `numbadleaves` | `stats->`, `unsigned long`, mod `2^64` |
| `numorbits`, `numgenerators`, `maxlevel` | `stats->`, `int` (`maxlevel` once `H.dfn.leaf`) |
| none (v12) | `stats->grpsize1` (some `double`), `stats->grpsize2` (`int`, `0 ≤ · ≤ 10 * H.dfn.mults`) |
| none | `stats->errstatus` (`int`, 0); the statics `invarsuclevel` (some `int`), `invapplics`, `invsuccesses` (some `unsigned long`) |
| `order`, `genTrace`, `emitted` | none (HexGraphIso's own traces) |

`statsblk` on x86-64: `grpsize1` 0 (double), `grpsize2` 8, `numorbits` 12,
`numgenerators` 16, `errstatus` 20, `numnodes` 24, `numbadleaves` 32,
`maxlevel` 40, `tctotal` 48, `canupdates` 56, `invapplics` 64,
`invsuccesses` 72, `invarsuclevel` 80; size 88.

## What nauty() leaves unwritten (v7 draft)

`nauty()` allocates `firstlab`, `canonlab`, `firstcode`, `canoncode` and
`firsttc` (nauty.c:359-363, `DYNALLOC1`, uninitialised) and writes none of
them, nor `stats->maxlevel` (written at 327 only when `n == 0`), nor the
caller's `canong` rows. Hex's `initial` gives them values. So `NautyState`
holds them only where the C has written them, recorded in the ghost
`H.dfn : Defined`; elsewhere it holds the block's room.

* `firstcode[level]` is written at nauty.c:594 and `firsttc[level]` at 616 on
  each first-path level; `firstterminal` writes `firstcode[level+1]` and
  `firsttc[level+1]` (873-874). Index 0 is never written. `firstterminal`'s
  copy `canoncode[i] = firstcode[i]` for `i ≤ level` (884) reads index 0, an
  indeterminate `short` of an allocated block: C-SEMANTICS.md's
  uninitialised-read rule picks a value (`Mem.LoadV.wide`), no UB. So the
  codes and `firsttc` are held from index 1: `[1, H.dfn.firstcode)`.
* `canoncode[level]` is written at 787 (`comp_canon > 0`), 884-885 and 1023;
  `H.dfn.canoncode` grows with the writes that extend its prefix.
* `firstlab`, `canonlab` (876, 883) and `stats->maxlevel` (871) are written
  whole by `firstterminal`: `H.dfn.leaf`.
* `canong`: `updatecan(g,canong,canonlab,samerows)` writes rows
  `samerows .. n-1` (954, 511), and `samerows` is 0 until the first call
  (static 0, then 880). `testcanlab` (957) and canonio's output read the rows
  only after an `updatecan`. Rows `i < samerows` are held; no ghost is needed.

## The group size (v12)

`stats->grpsize1` (`double`) and `stats->grpsize2` (`int`) hold the group
order as `grpsize1 * 10^grpsize2`. Nothing the search returns or the
output reads depends on them, and Hex has no counterpart. They are held
only so that each `MULTIPLY(grpsize1, grpsize2, index)` (nauty.c:693,
nauty.h:1147: `if ((s1 *= i) >= 1e10) {s1 /= 1e10; s2 += 10;}`) is
defined: `grpsize1` holds some `double`, so its load is defined, and
`grpsize2` lies in `[0, 10 * H.dfn.mults]`, where `H.dfn.mults` counts the
`MULTIPLY`s run so far. A `MULTIPLY` runs once per first-path level, while
the first path unwinds, so `H.dfn.mults + level ≤ n` at a node call and at
its return (`NodeSpec`), and `grpsize2 += 10` stays below
`10 * n ≤ 10 * 2^23 < 2^31`. nauty() sets them to `1.0` and `0` (469-470)
before the search. The only other `MULTIPLY` in nauty.c is in
`extra_level` (1217), a user-hook API that the harness never calls on the
dense path. A `.flt .f64` store writes plain integer bytes
(`encode (.flt .f64)`, VerifiedCCSpec/C/Mem.lean:1119), so `DoubleAt`
survives the stores of `MULTIPLY`, and a `.flt .f64` load of such bytes is
defined (`Decode.flt`, Mem.lean:1083-1084).
-/

namespace LvccNautyProofs.Spec

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic Hex.GraphIso.Nauty

/-- **What the search has written** of the arrays `nauty()` leaves
unwritten (ghost; module documentation). The default is the root's. -/
structure Defined where
  /-- `firstterminal` has run (nauty.c:871-876, 883): `firstlab`, `canonlab`
  and `stats->maxlevel` hold values. -/
  leaf : Bool := false
  /-- `firstcode[i]` is held for `1 ≤ i < firstcode` (594, 873). -/
  firstcode : Nat := 1
  /-- `firsttc[i]` is held for `1 ≤ i < firsttc` (616, 874). -/
  firsttc : Nat := 1
  /-- `canoncode[i]` is held for `1 ≤ i < canoncode` (787, 884-885, 1023). -/
  canoncode : Nat := 1
  /-- How many `MULTIPLY`s (nauty.c:693) have run: `stats->grpsize2 ≤ 10 * mults`
  (v12; module documentation). `firstterminal` runs before the first one. -/
  mults : Nat := 0
deriving DecidableEq

/-- `firstterminal` at `level` (nauty.c:867-888): everything it writes. -/
def Defined.leafAt (level : Nat) : Defined :=
  { leaf := true, firstcode := level + 2, firsttc := level + 2, canoncode := level + 2 }

/-- A write of `canoncode[i]` (787, 1023): the held prefix grows when the
write is at its end. -/
def Defined.canonWrite (d : Defined) (i : Nat) : Defined :=
  if i = d.canoncode then { d with canoncode := i + 1 } else d

/-- The blocks nauty.c's pointers point to during a run (ghost). -/
structure Heap where
  lab : BlockId
  ptn : BlockId
  orbits : BlockId
  g : BlockId
  canong : BlockId
  stats : BlockId
  active : BlockId
  fixedpts : BlockId
  firstcode : BlockId
  canoncode : BlockId
  firsttc : BlockId
  firstlab : BlockId
  canonlab : BlockId
  workperm : BlockId
  work : BlockId
  /-- `defltwork`'s block (nauty.c's `DYNALLOC1` of `defltwork`, `defltwork_sz`):
  no search function writes it or its static; `nauty()`'s tail frees it
  (`nauty_freedyn`'s `DYNFREE(defltwork, defltwork_sz)`, on the path as
  `n ≥ 320` is). Not in `heapCore`, so never in a node call's frame. -/
  dw : BlockId
  /-- The `tcnode` chain: level `l`'s node and its `tcell` (nauty.c:559-587). -/
  tcells : List (BlockId × BlockId)
  /-- What the search has written of the unwritten arrays (v7). -/
  dfn : Defined := {}

/-- `statsblk` offsets. -/
def stOff : String → Nat
  | "grpsize1" => 0 | "grpsize2" => 8 | "numorbits" => 12 | "numgenerators" => 16 | "errstatus" => 20
  | "numnodes" => 24 | "numbadleaves" => 32 | "maxlevel" => 40 | "tctotal" => 48 | "canupdates" => 56
  | _ => 88

/-- The automorphism store: `fmptr` is `2 * m * autos.size` words into the
workspace, and pair `i` is the sets `fix` and `mcr` at words `2mi` and `2mi + m`. -/
def StoreAt (m : Mem) (n : Nat) (b : BlockId) (autos : Array (VSet n × VSet n)) : Prop :=
  ∀ i (h : i < autos.size),
    SetAt m n b (8 * 2 * TrackerTheorems.Graphs.words n * i) autos[i].1 ∧
    SetAt m n b (8 * (2 * TrackerTheorems.Graphs.words n * i + TrackerTheorems.Graphs.words n)) autos[i].2

/-- **Cells `1 ≤ i < hi`** of `w` bytes, signed, of a block of room for
`room` of them hold `a`'s entries; the rest is room. -/
def CellsFrom (m : Mem) (b : BlockId) (w room hi : Nat) (a : Array Int) : Prop :=
  LiveAt m b (w * room) w ∧ a.size = room ∧ hi ≤ room ∧
    ∀ i, 1 ≤ i → i < hi → CellsAt m b (w * i) w true [a[i]!]

/-- **An `int` array once written**: `a` when `def`, else the room for `a.size` cells. -/
def NatsIf (m : Mem) (b : BlockId) (room : Nat) («def» : Bool) (a : Array Nat) : Prop :=
  if «def» then NatsAt m b 0 a else LiveAt m b (4 * room) 4

/-- **`canong`'s rows `i < samerows`**, in a block of room for `n` rows. -/
def RowsBelow (m : Mem) (n : Nat) (b : BlockId) (sr : Nat) (g : Array (VSet n)) : Prop :=
  LiveAt m b (8 * TrackerTheorems.Graphs.words n * n) 8 ∧ g.size = n ∧ sr ≤ n ∧
    ∀ i (h : i < g.size), i < sr → SetAt m n b (8 * TrackerTheorems.Graphs.words n * i) g[i]

section
variable {L : Linked} (S : NautyLink L)

/-- A `next` field: the start of `c`'s node, or `NULL`. -/
def NextAt (m : Mem) (b : BlockId) (off : Nat) : Option BlockId → Prop
  | some c => PtrToAt m b off c 0
  | none => NullAt m b off

/-- **The `tcnode` chain** (`struct tcnode_struct { next; tcellptr; }`,
`next` at 0 and `tcellptr` at 8). `tcnode0.next` is the first node or
`NULL`. Node `i` (level `i + 1`'s node) links to node `i + 1` or `NULL`,
and its `tcellptr` is its `tcell`, `tcs[i].2`. -/
def ChainAt (m : Mem) (tcs : List (BlockId × BlockId)) : Prop :=
  NextAt m (S.blk 0 "tcnode0") 0 (tcs.head?.map (·.1)) ∧
  ∀ i (h : i < tcs.length), NextAt m tcs[i].1 0 (tcs[i + 1]?.map (·.1)) ∧
    PtrToAt m tcs[i].1 8 tcs[i].2 0

/-- The node block a level-`level` call receives as `tcnode_parent`:
`&tcnode0` at level 1 (nauty.c:500), else level `level - 1`'s node. -/
def parentNode (H : Heap) (level : Nat) : BlockId :=
  if level ≤ 1 then S.blk 0 "tcnode0" else (H.tcells.getD (level - 2) (0, 0)).1

/-- **The dispatch copy** (`dispatchvec`, 8 bytes a field): `isautom` 0,
`testcanlab` 8, `updatecan` 16, `refine` 24 (`refine1` when `m == 1`, that
is `n ≤ 64`; nauty.c:276-277), `cheapautom` 40, `targetcell` 48, and, for
`nauty()`'s tail after the search (`OPTCALL(dispatch.freedyn)`,
`OPTCALL(dispatch.cleanup)`), `freedyn` 56 and the null `cleanup` 80. The
functions are naugraph.c's (unit 2). `NautyLink.ext` makes each block the
one units 0 and 1 resolve. -/
def DispatchAt (m : Mem) (n : Nat) : Prop :=
  let fp := fun (f : String) => Ptr.blk (S.blk uNaugraph f) 0 .whole
  let d := S.blk uNauty "dispatch"
  PtrAt m d 0 (fp "isautom") ∧ PtrAt m d 8 (fp "testcanlab") ∧ PtrAt m d 16 (fp "updatecan") ∧
    PtrAt m d 24 (fp (if n ≤ 64 then "refine1" else "refine")) ∧ PtrAt m d 40 (fp "cheapautom") ∧
    PtrAt m d 48 (fp "targetcell") ∧ PtrAt m d 56 (fp "naugraph_freedyn") ∧ NullAt m d 80

/-- **The option copies the search reads** (nauty.c:99-110, set by `nauty()`
from canonio's options):
- `getcanon` 1, `digraph` 0, `writeautoms` 0, `domarkers` 0, `doschreier` 0;
- `tc_level` 100;
- every callback, and `invarproc`, `NULL`, held as a stored null pointer
  (`PtrAt _ _ 0 (.addr 0)`, v13), not `NullAt`'s zero bytes: `nauty()` copies
  each from canonio's options (394-399). That initialiser's `NULL` is zero
  bytes (`initItemBytes`), which a function-pointer load reads as `.addr 0`
  (`Decode.fnInts`, `IntToFunPtr.none`: no block is at address 0), and the
  store writes that pointer's fragments (`encode .fnPtr`), which read back
  whole (`wholePtr`). The search's tests `p != NULL` (619, 625-626, 700, 810,
  990, 1009, 1025) then read `.addr 0` (`ptrCellAt`), which zero bytes do not;
- `mininvarlevel`, `maxinvarlevel` and `invararg` are some `int`s: they go to
  `doref` as arguments, which it does not use when `invarproc` is `NULL`.
`boolean` is `int`. -/
def OptionsAt (m : Mem) : Prop :=
  let s := S.blk uNauty
  IntAt m (s "getcanon") 0 1 ∧ IntAt m (s "digraph") 0 0 ∧ IntAt m (s "writeautoms") 0 0 ∧
    IntAt m (s "domarkers") 0 0 ∧ IntAt m (s "doschreier") 0 0 ∧ IntAt m (s "tc_level") 0 100 ∧
    PtrAt m (s "invarproc") 0 (.addr 0) ∧ PtrAt m (s "usernodeproc") 0 (.addr 0) ∧
    PtrAt m (s "userautomproc") 0 (.addr 0) ∧ PtrAt m (s "userlevelproc") 0 (.addr 0) ∧
    PtrAt m (s "usercanonproc") 0 (.addr 0) ∧
    (∃ v, IntAt m (s "mininvarlevel") 0 v) ∧ (∃ v, IntAt m (s "maxinvarlevel") 0 v) ∧
    (∃ v, IntAt m (s "invararg") 0 v)

/-- The heap without the `tcnode` chain. The leaf functions and `recover`
write none of the chain's blocks. -/
def heapCore (H : Heap) : List BlockId :=
  [H.lab, H.ptn, H.orbits, H.canong, H.stats, H.active, H.fixedpts, H.firstcode, H.canoncode, H.firsttc,
    H.firstlab, H.canonlab, H.workperm, H.work]

/-- What a level-`level` node call may write besides the core heap: the
parent's node (its `next`, nauty.c:579) and every deeper node, its own
`tcell` and every deeper `tcell`. The ancestors' `tcell`s are kept: their
sweeps read them after the call returns. -/
def nodeFrame (H : Heap) (level : Nat) : List BlockId :=
  heapCore H ++ (H.tcells.drop (level - 2)).map (·.1) ++ (H.tcells.drop (level - 1)).map (·.2)

end

/-- The blocks of the ghost heap. -/
def heapBlocks (H : Heap) : List BlockId :=
  [H.lab, H.ptn, H.orbits, H.canong, H.stats, H.active, H.fixedpts, H.firstcode, H.canoncode, H.firsttc,
    H.firstlab, H.canonlab, H.workperm, H.work, H.dw] ++ H.tcells.flatMap fun p => [p.1, p.2]

/-- **`nauty.c`'s nine `DYNALLSTAT` arrays** in `nauty_freedyn`'s `DYNFREE` order
(nauty.c:1246-1254): the pointer static, the size static, the element's bytes
(`int` 4, `short` 2, `set` 8; nauty.c:163-171). v18: moved here from
`Specs.lean`, for `NautyState.dyns`. -/
def nautyDynTable : List (String × String × Nat) :=
  [("firsttc", "firsttc_sz", 4), ("canoncode", "canoncode_sz", 2), ("firstcode", "firstcode_sz", 2),
   ("workperm", "workperm_sz", 4), ("canonlab", "canonlab_sz", 4), ("firstlab", "firstlab_sz", 4),
   ("defltwork", "defltwork_sz", 8), ("fixedpts", "fixedpts_sz", 8), ("active", "active_sz", 8)]

/-- The ghost heap's blocks of `nautyDynTable`'s arrays, in its order. -/
def dynArrs (H : Heap) : List BlockId :=
  [H.firsttc, H.canoncode, H.firstcode, H.workperm, H.canonlab, H.firstlab, H.dw, H.fixedpts, H.active]

/-- The chain's blocks: each node, then its `tcell`. v18: moved here from
`Specs.lean`, for `NautyState.chainLive`. -/
def chainBlocks (tcs : List (BlockId × BlockId)) : List BlockId :=
  tcs.flatMap fun p => [p.1, p.2]

/-- The statics of nauty.c, nautil.c and naugraph.c (with `MAXN` 0), as their
units resolve them: what a call into nauty may change besides its arguments. -/
def staticBlocks {L : Linked} (S : NautyLink L) : List BlockId :=
  (["outfile", "dispatch", "m", "n", "g", "canong", "orbits", "stats", "invapplics", "invsuccesses",
    "invarsuclevel", "gca_first", "gca_canon", "noncheaplevel", "allsamelevel", "eqlev_first", "eqlev_canon",
    "comp_canon", "samerows", "canonlevel", "stabvertex", "cosetindex", "needshortprune", "defltwork",
    "defltwork_sz", "workperm", "workperm_sz", "fixedpts", "fixedpts_sz", "firstlab", "firstlab_sz", "canonlab",
    "canonlab_sz", "firstcode", "firstcode_sz", "canoncode", "canoncode_sz", "firsttc", "firsttc_sz", "active",
    "active_sz", "tcnode0", "alloc_m", "workspace", "worktop", "fmptr", "gp", "gens", "getcanon", "digraph",
    "writeautoms", "domarkers", "cartesian", "doschreier", "linelength", "tc_level", "mininvarlevel",
    "maxinvarlevel", "invararg", "usernodeproc", "userautomproc", "userlevelproc", "usercanonproc",
    "invarproc"].map (S.blk 0)) ++
  (["workperm", "workperm_sz"].map (S.blk 1)) ++
  (["workset", "workset_sz", "workperm", "workperm_sz", "bucket", "bucket_sz", "dnwork", "dnwork_sz"].map (S.blk 2))

/-- The blocks no call into nauty writes: each unit's tables,
`nauty_kill_request`, and glibc's `stdout` object (read at nauty.c:393; its
bytes are `I`'s state part, v6b). v17: moved here from `Specs.lean`. -/
def constBlocks {L : Linked} (S : NautyLink L) : List BlockId :=
  ((List.range 3).flatMap fun u => ["bit", "leftbit", "bytecount"].map (S.blk u)) ++
    [S.blk uNauty "nauty_kill_request", S.blk uNauty "stdout"]

/-- **The blocks `StartStatics` reads** (v17, moved here from
`Top/StartFrame.lean` for items 3 and 15): the statics, the constant blocks
(`nauty_kill_request` among them) and `dispatch_graph`. -/
def keptBlocks {L : Linked} (S : NautyLink L) : List BlockId :=
  staticBlocks S ++ constBlocks S ++ [S.blk uNaugraph "dispatch_graph"]

/-- **The search state** (module documentation). `S` is the link, `inf` the
`ptn` bound. Every static is read from unit 0's resolution. -/
structure NautyState {L : Linked} (S : NautyLink L) (m : Mem) (H : Heap) (inf : Nat) {n : Nat}
    (ctx : Ctx n) (st : Search n) : Prop where
  n_eq : IntAt m (S.blk 0 "n") 0 n
  m_eq : IntAt m (S.blk 0 "m") 0 (TrackerTheorems.Graphs.words n)
  g : PtrToAt m (S.blk 0 "g") 0 H.g 0 ∧ RowsAt m n H.g 0 ctx.g
  canong : PtrToAt m (S.blk 0 "canong") 0 H.canong 0 ∧ RowsBelow m n H.canong st.samerows st.canong
  orbits : PtrToAt m (S.blk 0 "orbits") 0 H.orbits 0 ∧ NatsAt m H.orbits 0 st.orbits
  /-- The static `stats` holds the literal `.blk H.stats 0 .whole` (`PtrAt`,
  not `PtrToAt`'s possibly ambiguous pointer). nauty() stores its own
  `stats_arg` there at entry (nauty.c:381, `stats = stats_arg;`), and that
  argument is literal (`NautyPre.statsArg`); nothing in the search writes
  the static. The `stats->` stores of nauty.c:514, 516 and 517 load the static
  (`statsLoc`, `pv_staticPtr`), which needs the literal. -/
  stats : PtrAt m (S.blk 0 "stats") 0 (.blk H.stats 0 .whole)
  lab : NatsAt m H.lab 0 st.lab
  ptn : PtnAt m inf H.ptn 0 st.ptn
  active : PtrToAt m (S.blk 0 "active") 0 H.active 0 ∧ SetAt m n H.active 0 st.active
  fixedpts : PtrToAt m (S.blk 0 "fixedpts") 0 H.fixedpts 0 ∧ SetAt m n H.fixedpts 0 st.fixedpts
  /-- `short`; held from index 1 (module documentation). -/
  firstcode : PtrToAt m (S.blk 0 "firstcode") 0 H.firstcode 0 ∧
    CellsFrom m H.firstcode 2 (n + 2) H.dfn.firstcode (st.firstcode.map Int.ofNat)
  canoncode : PtrToAt m (S.blk 0 "canoncode") 0 H.canoncode 0 ∧
    CellsFrom m H.canoncode 2 (n + 2) H.dfn.canoncode (st.canoncode.map Int.ofNat)
  firsttc : PtrToAt m (S.blk 0 "firsttc") 0 H.firsttc 0 ∧
    CellsFrom m H.firsttc 4 (n + 2) H.dfn.firsttc st.firsttc
  firstlab : PtrToAt m (S.blk 0 "firstlab") 0 H.firstlab 0 ∧
    NatsIf m H.firstlab n H.dfn.leaf st.firstlab
  canonlab : PtrToAt m (S.blk 0 "canonlab") 0 H.canonlab 0 ∧
    NatsIf m H.canonlab n H.dfn.leaf st.canonlab
  /-- `workperm`'s room only: `doref` hands it to `refine` as scratch, and
  processnode's scatter (nauty.c:935, 961) writes it whole before each read. -/
  workperm : PtrToAt m (S.blk 0 "workperm") 0 H.workperm 0 ∧ LiveAt m H.workperm (4 * n) 4
  store : PtrToAt m (S.blk 0 "workspace") 0 H.work 0 ∧
    PtrToAt m (S.blk 0 "worktop") 0 H.work (8 * 2 * TrackerTheorems.Graphs.words n * st.wsCap) ∧
    PtrToAt m (S.blk 0 "fmptr") 0 H.work (8 * 2 * TrackerTheorems.Graphs.words n * st.autos.size) ∧
    st.wsCap = 500 ∧ st.autos.size ≤ st.wsCap ∧ StoreAt m n H.work st.autos ∧
    LiveAt m H.work (8 * 2 * TrackerTheorems.Graphs.words n * st.wsCap) 8 ∧
    -- `workspace` and `fmptr`, when both hold uncommitted ambiguities over the store, are of one
    -- class (nauty.c:489 copies the one into the other; later `fmptr` moves are block pointers).
    ∀ b₁ b₁' i j s s', ptrCellAt m (S.blk 0 "workspace") 0 8 = some (.amb b₁ H.work i s) →
      ptrCellAt m (S.blk 0 "fmptr") 0 8 = some (.amb b₁' H.work j s') → m.ambRep i = m.ambRep j
  samerows : IntAt m (S.blk 0 "samerows") 0 st.samerows
  comp_canon : IntAt m (S.blk 0 "comp_canon") 0 st.compCanon
  eqlev_first : IntAt m (S.blk 0 "eqlev_first") 0 st.eqlevFirst
  eqlev_canon : IntAt m (S.blk 0 "eqlev_canon") 0 st.eqlevCanon
  gca_first : IntAt m (S.blk 0 "gca_first") 0 st.gcaFirst
  gca_canon : IntAt m (S.blk 0 "gca_canon") 0 st.gcaCanon
  canonlevel : IntAt m (S.blk 0 "canonlevel") 0 st.canonlevel
  noncheaplevel : IntAt m (S.blk 0 "noncheaplevel") 0 st.noncheaplevel
  allsamelevel : IntAt m (S.blk 0 "allsamelevel") 0 st.allsamelevel
  cosetindex : IntAt m (S.blk 0 "cosetindex") 0 st.cosetindex
  stabvertex : IntAt m (S.blk 0 "stabvertex") 0 st.stabvertex
  /-- The invariant counters, statics of nauty.c (134-135): `invarsuclevel`
  (`int`), `invapplics` and `invsuccesses` (`unsigned long`) hold some
  value. They are written only at `nauty()`'s entry (494-495) and in the
  search (597-603, 763-767: `++` and `invarsuclevel = level`), each an
  integer store, so the search keeps each an integer cell. -/
  invarsuclevel : ∃ v, IntAt m (S.blk 0 "invarsuclevel") 0 v
  invapplics : ∃ v, ULongAt m (S.blk 0 "invapplics") 0 v
  invsuccesses : ∃ v, ULongAt m (S.blk 0 "invsuccesses") 0 v
  numnodes : ULongAt m H.stats (stOff "numnodes") (st.numnodes % 2 ^ 64)
  tctotal : ULongAt m H.stats (stOff "tctotal") (st.tctotal % 2 ^ 64)
  canupdates : ULongAt m H.stats (stOff "canupdates") (st.canupdates % 2 ^ 64)
  numbadleaves : ULongAt m H.stats (stOff "numbadleaves") (st.numbadleaves % 2 ^ 64)
  numorbits : IntAt m H.stats (stOff "numorbits") st.numorbits
  numgenerators : IntAt m H.stats (stOff "numgenerators") st.numgenerators
  /-- `stats->errstatus` is 0: it is written only at nauty.c:291-338, 413,
  459, 492 (`= 0`) and 504/506, all outside the search. -/
  errstatus : IntAt m H.stats (stOff "errstatus") 0
  /-- Written first by `firstterminal` (871). -/
  maxlevel : H.dfn.leaf = true → IntAt m H.stats (stOff "maxlevel") st.maxlevel
  /-- The group size (v12; module documentation): `grpsize1` some `double`,
  `grpsize2` between 0 and `10 * H.dfn.mults`. -/
  grpsize : (∃ x, DoubleAt m H.stats (stOff "grpsize1") x) ∧
    ∃ k : Nat, k ≤ 10 * H.dfn.mults ∧ IntAt m H.stats (stOff "grpsize2") k
  /-- No one asks the search to stop (nautil.c:95; only dreadnaut writes it).
  The volatile reads at nauty.c:640 and 751 see the modelled memory. -/
  kill : VolIntAt m (S.blk 0 "nauty_kill_request") 0 0
  /-- v15: its address is known (`StartStatics.killAddr`): the volatile reads
  at 640 and 751 read it through `vcellVal` (`reach_iteVol`). -/
  killAddr : ∀ blk, m.blocks (S.blk 0 "nauty_kill_request") = some blk → ∃ ad, blk.addr = some ad
  /-- The `tcnode` chain's links (nauty.c:568-583). -/
  chain : ChainAt S m H.tcells
  /-- The dispatch copy the search calls through. -/
  dispatch : DispatchAt S m n
  /-- The option copies the search reads. -/
  options : OptionsAt S m
  /-- `defltwork`'s pointer (the `DYNALLOC1` in `nauty()`): the tail's
  `DYNFREE(defltwork, defltwork_sz)` reads it after the search. -/
  defltwork : PtrToAt m (S.blk 0 "defltwork") 0 H.dw 0
  /-- The `tcnode` chain: each level's node block and `tcell` block live, the
  cell of room for `words n` words (its contents are each level's own). -/
  tcells : ∀ p ∈ H.tcells, LiveAt m p.1 16 8 ∧ LiveAt m p.2 (8 * TrackerTheorems.Graphs.words n) 8
  /-- The statics are not shared with the environment (v10): a store to one
  is `reach_vcg_assignLt`'s. At startup `InitMem.sharedIff` makes a block
  shared exactly when it is export-reachable, and no static of the three
  units is; an external call shares only what its arguments reach
  (`ExposeClosure`), and nauty's (`malloc`, `free`, `putchar`, `getchar`)
  pass an `int` or a heap pointer, and no heap block holds a static's
  address. -/
  unshared : ∀ b ∈ staticBlocks S, ∀ blk, m.blocks b = some blk → blk.shared = false
  /-- The statics and the heap blocks are writable storage with no `const`
  part (v11): a read of a static through its name is `cellVal`'s (`CellOK`),
  and a store to any of them is `WritableBytes` (`writableBytes_of_blockConstFree`).
  The statics are non-`const` objects of the three units; the heap blocks
  are `malloc`'s (`EnvOps.alloc`: `.object true`, type `.unknown`). v14:
  and no `volatile` part (`blockVolFree`), so a non-volatile store to one
  is defined (C17 6.7.3p6) and its cells are `ReadOK`: no static in the
  list is `volatile` (`nauty_kill_request` is a constant block), and
  `.unknown` has no qualifier. -/
  writable : ∀ b ∈ staticBlocks S ++ heapBlocks H, ∀ blk, m.blocks b = some blk →
    blk.kind = .object true ∧ VerifiedCC.Logic.blockConstFree blk = true ∧
      VerifiedCC.Logic.blockVolFree blk = true
  /-- v17 item 15: the kept blocks and the ghost heap are blocks of the
  memory (below its `next`), so a return's frame keeps `PtrTo` of each (a
  normalised `.amb` pointer's block is one of the call memory's). At entry
  from `DensenautySpec`'s `keptLt` (item 3) and `Mem.Fresh` of the heap
  blocks; `next` only grows. -/
  lt : ∀ b ∈ keptBlocks S ++ H.g :: heapBlocks H, b < m.next
  /-- v17 item 19: `stats` is live for the whole `statsblk` (88 bytes,
  aligned 8), so `stats->` at every offset is a cell of it (nauty.c:871,
  886). At entry from `DensenautySpec`'s `LiveAt bst 88 8`. -/
  statsLive : LiveAt m H.stats 88 8
  /-- v18 item 1: each chain block (node and `tcell`) is a live block of the
  environment's heap at a non-null address (`VCG.HeapLive`): `malloc` made it
  (nauty.c:576-578, 736-738), and the search frees none. `nauty_freedyn`'s
  `FREES` of the chain (1240-1241) ask it (`free`'s precondition). -/
  chainLive : ∀ b ∈ chainBlocks H.tcells, ∃ nb x, VCG.HeapLive m b nb x ∧ x ≠ 0
  /-- v18 item 2: each of the nine `DYNALLSTAT` arrays is allocated
  (`DynAt`'s `some` case), its block the ghost heap's: nauty() runs each
  array's `DYNALLOC1` (nauty.c:355-363) before the search, with a need of at
  least 1 (`m`, `2*m`, `n`, `n+2`), and only `nauty_freedyn` (1246-1254, after
  the search) frees one. `nauty_freedyn`'s `DYNFREE`s read it. -/
  dyns : ∀ e ∈ nautyDynTable.zip (dynArrs H), ∃ cap, DynAt m (S.blk 0 e.1.1) (S.blk 0 e.1.2.1) e.1.2.2 (some (e.2, cap))
  /-- v18 item 4: `alloc_m` is at least 1: nauty.c:364-375 sets it to `m`
  when `m > alloc_m`, so after it `alloc_m ≥ m ≥ 1`; only nauty.c:374 and
  `nauty_freedyn` (1244) write it. So the `tcell` allocations
  `ALLOCS(alloc_m,sizeof(set))` (578, 738) ask a nonzero size. -/
  allocM : ∃ v, IntAt m (S.blk 0 "alloc_m") 0 v ∧ 1 ≤ v

end LvccNautyProofs.Spec

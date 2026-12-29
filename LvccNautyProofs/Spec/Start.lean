/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Specs

/-!
# The statics at `densenauty`'s entry (WP0 v6, frozen; drafted by WP5; v15)

canonio's `main` calls `densenauty` once, and nothing before that call
writes a static of units 0–2. So when `densenauty` is entered, the statics
still hold their startup values (the units' AST initialisers, `flat`):
- every `DYNALLSTAT` size is 0: nauty.c's nine `*_sz` (`size_t`, `= 0`),
  nautil.c's `workperm_sz`, and naugraph.c's four, `dnwork_sz` among them.
  For units 1 and 2 this is `DynsAt S m n` with every entry `none`;
- `nauty_kill_request` (nautil.c, `volatile int`, external) is 0 (`VolIntAt`);
- `tcnode0.next` (nauty.c, offset 0) is `NULL`, and `alloc_m` (`int`) is 0;
- `dispatch_graph` (naugraph.c, external, a `dispatchvec` of 11 pointers,
  8 bytes each) is `{isautom, testcanlab, updatecan, refine, refine1,
  cheapautom, targetcell, naugraph_freedyn, naugraph_check, NULL, NULL}`,
  each of unit 2's resolution;
- canonio's `options` (`OptsAt`) is `DEFAULTOPTIONS_GRAPH` with `getcanon`
  set to 1 (`optionblk`, 128 bytes): see `CanonOpts`;
- v15: nauty.c's other statics that `nauty()` stores to before it reads
  them hold their startup 0 (`entryInts`, `entryULongs`, `entryPtrs`; the
  `dispatchvec` `dispatch` is live room for its 88 bytes), and, as in
  `NautyState`, no static is shared with the environment (`unshared`) and
  every static is writable storage with no `const` or `volatile` part
  (`writable`, `WritableAt`); `nauty_kill_request`'s address is known
  (`killAddr`). The cells give each block its room and
  alignment; with `writable` and `unshared` they make a store to it
  `reach_vcg_assignLt`'s.

The argument blocks are apart from every static and constant block, so
`ChangesOnly` and `AllTables` carry across the call.
-/

namespace LvccNautyProofs.Spec

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  Hex.GraphIso.Nauty TrackerTheorems.NautyCanonIO

variable {L : Linked} (S : NautyLink L)

/-- nauty.c's `DYNALLSTAT` arrays (their `_sz` cells are `size_t`). -/
def nautyDyns : List String :=
  ["defltwork", "workperm", "fixedpts", "firstlab", "canonlab", "firstcode", "canoncode", "firsttc", "active"]

/-- v15: nauty.c's `int` statics (`boolean` is `int`) that `nauty()` sets
before it reads them: `m`, `n` (348-349), the option copies (383-411),
`noncheaplevel`, `eqlev_canon`, `needshortprune`, `invarsuclevel`
(478-494). -/
def entryInts : List String :=
  ["m", "n", "getcanon", "digraph", "writeautoms", "domarkers", "cartesian", "doschreier", "linelength", "tc_level",
    "mininvarlevel", "maxinvarlevel", "invararg", "noncheaplevel", "eqlev_canon", "needshortprune", "invarsuclevel"]

/-- v15: nauty.c's `unsigned long` statics that `nauty()` sets (495). -/
def entryULongs : List String := ["invapplics", "invsuccesses"]

/-- v15: nauty.c's pointer statics that `nauty()` sets before it reads them:
the data pointers (`outfile` 393, `orbits`, `stats` 380-381, `g`, `canong`
453, `workspace`, `worktop`, `fmptr` 482-489, `gp`, `gens`), the five
function pointers (394-399) and the nine `DYNALLSTAT` arrays (355-363). -/
def entryPtrs : List String :=
  ["outfile", "g", "canong", "orbits", "stats", "workspace", "worktop", "fmptr", "gp", "gens", "usernodeproc",
    "userautomproc", "userlevelproc", "usercanonproc", "invarproc"] ++ nautyDyns

/-- No scratch array of units 1 and 2 is allocated. -/
def Dyns.none : Dyns := ⟨Option.none, Option.none, Option.none, Option.none⟩

/-- **`dispatch_graph`** (naugraph.c), at block `b`. -/
def DispatchGraphAt (m : Mem) (b : BlockId) : Prop :=
  let fp := fun (f : String) => Ptr.blk (S.blk uNaugraph f) 0 .whole
  PtrAt m b 0 (fp "isautom") ∧ PtrAt m b 8 (fp "testcanlab") ∧ PtrAt m b 16 (fp "updatecan") ∧
    PtrAt m b 24 (fp "refine") ∧ PtrAt m b 32 (fp "refine1") ∧ PtrAt m b 40 (fp "cheapautom") ∧
    PtrAt m b 48 (fp "targetcell") ∧ PtrAt m b 56 (fp "naugraph_freedyn") ∧ PtrAt m b 64 (fp "naugraph_check") ∧
    NullAt m b 72 ∧ NullAt m b 80

/-- **canonio's options** (`static DEFAULTOPTIONS_GRAPH(options)`, then
`options.getcanon = TRUE`), at block `b`. `optionblk` on x86-64:
`getcanon` 0, `digraph` 4, `writeautoms` 8, `writemarkers` 12,
`defaultptn` 16, `cartesian` 20, `linelength` 24, then the pointers
`outfile` 32, `userrefproc` 40, `userautomproc` 48, `userlevelproc` 56,
`usernodeproc` 64, `usercanonproc` 72, `invarproc` 80; `tc_level` 88,
`mininvarlevel` 92, `maxinvarlevel` 96, `invararg` 100, `dispatch` 104,
`schreier` 112, `extra_options` 120; 128 bytes (the initialiser's `flat`). -/
def CanonOpts (m : Mem) (b : BlockId) : Prop :=
  LiveAt m b 128 8 ∧
  IntAt m b 0 1 ∧ IntAt m b 4 0 ∧ IntAt m b 8 0 ∧ IntAt m b 12 0 ∧ IntAt m b 16 1 ∧ IntAt m b 20 0 ∧
    IntAt m b 24 78 ∧
  NullAt m b 32 ∧ NullAt m b 40 ∧ NullAt m b 48 ∧ NullAt m b 56 ∧ NullAt m b 64 ∧ NullAt m b 72 ∧ NullAt m b 80 ∧
  IntAt m b 88 100 ∧ IntAt m b 92 0 ∧ IntAt m b 96 1 ∧ IntAt m b 100 0 ∧
  PtrAt m b 104 (.blk (S.blk uNaugraph "dispatch_graph") 0 .whole) ∧ IntAt m b 112 0 ∧ NullAt m b 120

/-- **The statics at `densenauty`'s entry**, for `n` vertices. -/
structure StartStatics (m : Mem) (n : Nat) : Prop where
  nautySz : ∀ a ∈ nautyDyns, ULongAt m (S.blk uNauty (a ++ "_sz")) 0 0
  dyns : DynsAt S m n Dyns.none
  dnwork : ULongAt m (S.blk uNaugraph "dnwork_sz") 0 0
  kill : VolIntAt m (S.blk uNauty "nauty_kill_request") 0 0
  /-- v15: the kill request's address is known (`blk.addr`): its block is an
  external symbol's, so shared from startup (`InitMem.sharedIff`) and so
  revealed (`InitMem.revealed`), and a revealed address stays. The volatile
  reads at nauty.c:640 and 751 need it (`reach_iteVol`, `vcellVal`). -/
  killAddr : ∀ blk, m.blocks (S.blk uNauty "nauty_kill_request") = some blk → ∃ ad, blk.addr = some ad
  tcnode0 : NullAt m (S.blk uNauty "tcnode0") 0
  /-- `tcnode0` is a whole `TCNODE` (16 bytes, aligned 8): nauty.c's
  `tcnode0.next = NULL` is a store to a member of it. -/
  tcnode0Live : LiveAt m (S.blk uNauty "tcnode0") 16 8
  allocM : IntAt m (S.blk uNauty "alloc_m") 0 0
  dispatch : DispatchGraphAt S m (S.blk uNaugraph "dispatch_graph")
  /-- nauty.c's search `int` statics that `nauty()` does not set before the
  search: 0 from startup, as in Hex's `initial` (v6h, WP5). -/
  searchInts : ∀ v ∈ ["samerows", "comp_canon", "eqlev_first", "gca_first", "gca_canon", "canonlevel",
    "allsamelevel", "cosetindex", "stabvertex"], IntAt m (S.blk uNauty v) 0 0
  /-- v15: the `int` statics `nauty()` sets first, 0 from startup. -/
  entryInts : ∀ v ∈ entryInts, IntAt m (S.blk uNauty v) 0 0
  /-- v15: the `unsigned long` statics `nauty()` sets first, 0 from startup. -/
  entryULongs : ∀ v ∈ entryULongs, ULongAt m (S.blk uNauty v) 0 0
  /-- v15: the pointer statics `nauty()` sets first, `NULL` from startup. -/
  entryPtrs : ∀ v ∈ entryPtrs, NullAt m (S.blk uNauty v) 0
  /-- v15: nauty.c's `dispatch` (a `dispatchvec`, 11 pointers): room for its
  88 bytes, aligned to 8 (nauty.c:272 copies `dispatch_graph` into it). -/
  dispatch88 : LiveAt m (S.blk uNauty "dispatch") 88 8
  /-- v15: no static is shared with the environment (`NautyState.unshared`):
  at startup a block is shared only when the environment reaches it
  (`InitMem.sharedIff`), and no static is reached. -/
  unshared : ∀ b ∈ staticBlocks S, ∀ blk, m.blocks b = some blk → blk.shared = false
  /-- v15: the statics are writable storage with no `const` or `volatile`
  part (`NautyState.writable`): non-`const` objects of the three units, none
  `volatile` (`nauty_kill_request` is a constant block). -/
  writable : ∀ b ∈ staticBlocks S, WritableAt m b

/-- The argument blocks of the call are distinct from each other and from every
static, constant and `dispatch_graph` block. -/
def ArgsApart (bs : List BlockId) : Prop :=
  bs.Nodup ∧ ∀ b ∈ bs, b ∉ staticBlocks S ∧ b ∉ constBlocks S ∧ b ≠ S.blk uNaugraph "dispatch_graph" ∧
    b ∉ dynBlocks S 0 Dyns.none

variable (E : EnvSpec)

/-! ## WP5: the top. `main`'s statement is `LvccNautyProofs.IOConjunct`. -/

/-- `densenauty(g, lab, ptn, orbits, &options, &stats, m, n, h)` with canonio's
options (`bopt`, `CanonOpts`), from the statics' startup values
(`StartStatics`): the canonical labelling into `lab`, the canonical graph into
`h`, `stats.errstatus = 0`. It stores `options->digraph` back (naugraph.c:678), so
`bopt` is in the frame. Open: it allocates. v17 item 3: the kept blocks are
blocks of the call memory (`keptLt`; at startup `Top.kept_lt_next`), and
(items 1, 2, 9) `nauty`'s function block comes from `AllTables`, the link's
units and `_Noreturn` facts from `NautyLink`. v18: `&options` and `&stats` are
the addresses of `main`'s static `options` and local `stats` (canonio.c:49-50, 80),
so their arguments are those literal pointers (`args[4]?`, `args[5]?`), not any
pointer `PtrTo` them. `stats` is a local of `main`, so not shared with the
environment (nauty.c's stores to `stats->` need an unshared block). The block
`stdout`'s pointer names is shared with an address (nauty.c:393 reads `stdout`;
at startup by `InitMem`'s `sharedIff`, `ExportReach.word` and `revealed`; the
form is `PtrArm.ofVar`'s `hsh` at the entry memory; vacuous when `stdout` holds
integer bytes). The cell itself is one of the two forms nauty.c:393's
read of `stdout` meets: one whole pointer (`ptrCellAt`) or eight integer
bytes, in both cases a block `ReadOK` reads at offset 0 with 8 bytes and
alignment 8. At startup (`InitMem`) `stdout` is an external object
(`InitBlock.objEnv`) of type `FILE *`, so of 8 bytes (`objSize` of a
pointer on x86-64), whose bytes `EnvBytes` makes integers or fragments of a
whole pointer stored at some `j` with `j + 8 ≤ 8`, so `j = 0`. -/
def DensenautySpec (I : State × List Event → Prop) (W : State × List Event → Prop)
    (n : Nat) (G : TrackerTheorems.Graphs.Graph n) (bg bl bpt bo bopt bst bh : BlockId) : Prop :=
  OpenSpec L E I W uNaugraph (fd uNaugraph "densenauty") (fb uNaugraph "densenauty")
    (fun _ args m => AllTables S m ∧ ArgsAre m args [pb bg, pb bl, pb bpt, pb bo, pb bopt, pb bst, iv (mw n), iv n, pb bh] ∧
      args[4]? = some (pb bopt) ∧ args[5]? = some (pb bst) ∧
      1 ≤ n ∧ n ≤ nMax ∧ (∀ i : Fin n, WordsAt m bg (8 * TrackerTheorems.Graphs.words n * i.val) (row G i)) ∧
      StartStatics S m n ∧ ArgsApart S [bg, bl, bpt, bo, bopt, bst, bh] ∧ CanonOpts S m bopt ∧
      LiveAt m bl (4 * n) 4 ∧ LiveAt m bpt (4 * n) 4 ∧ LiveAt m bo (4 * n) 4 ∧ LiveAt m bst 88 8 ∧
      LiveAt m bh (8 * TrackerTheorems.Graphs.words n * n) 8 ∧ Writes S m [bl, bpt, bo, bopt, bst, bh] ∧
      (∀ blk, m.blocks bst = some blk → blk.shared = false) ∧ (∀ b ∈ keptBlocks S, b < m.next) ∧
      (∀ v, ptrCellAt m (S.blk uNauty "stdout") 0 8 = some v →
        ∀ b₀, PtrBlock v b₀ → ∃ blk₀, m.blocks b₀ = some blk₀ ∧ blk₀.shared = true ∧ blk₀.addr.isSome = true) ∧
      ((∃ v, ptrCellAt m (S.blk uNauty "stdout") 0 8 = some v) ∨
        ∃ (blk : Block) (ns : List (BitVec 8)), m.blocks (S.blk uNauty "stdout") = some blk ∧ ReadOK blk 0 8 8 ∧
          Mem.getBytes blk 0 8 = ns.map AByte.int))
    (fun log _ m _ log' M => (∃ evs, log' = log ++ evs ∧ Quiet evs) ∧ ∃ (h : 0 < n),
      let res := run n (rowsOf ((toHex G).singleColor h)) (List.range n).toArray [n - 1]
      NatsAt M bl 0 res.canonlab ∧ RowsAt M n bh 0 res.canong ∧ IntAt M bst (stOff "errstatus") 0 ∧
      ChangesOnly m M ([bl, bpt, bo, bopt, bst, bh] ++ staticBlocks S))

end LvccNautyProofs.Spec

/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Start
import TrackerTheorems.Logic.KeepsH

/-!
# What `densenauty` needs of its call of `nauty()` (WP5, untrusted)

`NautyCallSpec` is an internal lemma statement. It is not a `Spec/`
definition and not part of v16. It says what densenauty's proof
(`C/DenseTop.lean`) needs of the call at naugraph.c:676,
`nauty(g, lab, ptn, NULL, orbits, options, stats, dnwork, 2*500*m, m, n, h)`.
It is an `ASpecD` of unit 0's `nauty`, from the scratch arrays' state
`Dyns.none` (nautil.c's and naugraph.c's arrays unallocated) to some `d'`.

**The precondition** (`NautyPre`) is what holds at the call:
* the twelve arguments, with `dnwork`'s block `bw` and `2*500*m = 1000 * words n`;
* `1 ≤ n ≤ nMax` and the graph's rows at `g`;
* the statics at their startup values (`StartStatics`, on every static
  block except `dnwork` and `dnwork_sz`);
* `dnwork` allocated: `DynAt` at `(bw, 1000 * words n)`, both cells
  unshared and writable;
* canonio's options (`CanonOpts`, `digraph` still 0);
* the argument blocks apart, with `bw` among them; the arrays' room;
* `Writes` of the blocks `nauty()` writes.

**The postcondition** (`NautyPost`) has one named conjunct for each use
densenauty's proof makes of it:
* `ret`: the value is `void`;
* `canonlab`, `canong`, `errstatus`: DensenautySpec's three results;
* `frame`: the call's frame, v16's `CallFrame` (`∃ cs, KeepsOn`, a538's
  form; `KeepsH` with the written blocks exempt). Only the blocks
  `nauty()` writes (`callBlocks`) change below the call's `next`, and each
  keeps its shape. Above it, every block is the environment's heap or
  dead and private.

**Derivability.** Can this be derived from `Search.lean` (the search's
specifications) plus `NautyState`? This was checked by reading
`Model/NautyTop.lean` and `Spec/State.lean`; no proof was attempted.
* `canonlab`, `canong`: `run_eq` (Model/NautyTop) makes `run`'s result
  `finish`'s. `updatecan` writes `canong` from `canonlab` (`UpdatecanSpec`).
  The copy `lab[i] = canonlab[i]` then gives `NatsAt` (`lab_copy`).
  Derivable from the search's result in `NautyState` (`H.canonlab`).
* `errstatus`: `nauty()`'s setup stores `stats->errstatus = 0`, and the
  size checks all pass (`args_ok`), so no error code is stored over it.
  Derivable.
* `ret`: `nauty()` is `void`. Immediate.
* `frame`: needs the frame across `nauty()`'s own calls (`Fr.overwrite` /
  `Written.keepsOn` in a538's layer 4), then `FrB.ret` at `FrB true`.
  **Not derivable at scratch pin 0f1fbdea**: layer 4 is not built.
  The heap blocks `nauty()` allocates and frees are above the call's
  `next`, and `KeepsH` exempts them. That is why the frame is `KeepsH`
  and not `Keeps`.
* The freeing of `dnwork` (`n ≥ 320`, `naugraph_freedyn`, `FreedynSpec`
  with `dw = some (bw, …)`) changes only `dnwork`, `dnwork_sz` (statics,
  in `callBlocks`) and `bw` (in `callBlocks`, an `EnvHeap` block, so
  `BlkShape`'s free case). Derivable from `FreedynSpec`'s `ChangesOnly`
  together with the frame above.
* `NautyPre.statics` is weaker than `StartStatics` only at `dnwork` and
  `dnwork_sz`. Nothing in nauty.c reads those; only naugraph.c's
  `naugraph_freedyn` does, through `FreedynSpec`'s `DynAt` premise, which
  `NautyPre.dnwork` gives. **Flag:** this is a new entry assumption for
  WP4/WP5's `nauty()` proof. Its setup lemmas are stated from
  `StartStatics` and would take this form instead.
-/

namespace LvccNautyProofs.C.NautyCall

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.NautyCanonIO LvccNautyProofs LvccNautyProofs.Spec Hex.GraphIso.Nauty

/-- Block `o` became `n` by byte writes, or (a heap block) by a `free`
(a538's `BlkShape`, copied). -/
def BlkShape : Option Block → Option Block → Prop
  | none, n => n = none
  | some o, n => ∃ blk, n = some blk ∧ blk.size = o.size ∧ blk.align = o.align ∧
      blk.shared = o.shared ∧ blk.exposed = o.exposed ∧ blk.addr = o.addr ∧ blk.kind = o.kind ∧
      blk.owner = o.owner ∧ blk.born = o.born ∧ blk.ty = o.ty ∧
      ((blk.alive = o.alive ∧ blk.died = o.died) ∨ (EnvHeap o ∧ blk.alive = false))

/-- `M` with the parts a call may change taken from `m` (a538's `callRest`). -/
def callRest (m M : Mem) : Mem :=
  { M with blocks := m.blocks, next := m.next, clock := m.clock, extCalls := m.extCalls,
           ambNext := m.ambNext, ambChoice := m.ambChoice, constraints := m.constraints }

/-- **What a call does to its caller's memory**: v16's `CallFrame`, a copy
of a538's `KeepsOn` (TrackerTheorems/Logic/KeepsOn.lean, branch
a538-callframe 2d2341991, not on scratch pin 0f1fbdea), field for field. -/
structure KeepsOn (m M : Mem) (bs : List BlockId) (cs : List PlaceCon) : Prop where
  next_le : m.next ≤ M.next
  old : ∀ b, b < m.next → b ∉ bs → M.blocks b = m.blocks b
  shape : ∀ b ∈ bs, b < m.next → BlkShape (m.blocks b) (M.blocks b)
  dead : ∀ b blk, m.next ≤ b → M.blocks b = some blk →
    EnvHeap blk ∨ (blk.alive = false ∧ ∃ d, blk.died = some d ∧ d < M.clock)
  priv : ∀ b blk, m.next ≤ b → M.blocks b = some blk →
    EnvHeap blk ∨ (blk.shared = false ∧ blk.exposed = false)
  fresh : Mem.Fresh M
  clock_le : m.clock ≤ M.clock
  ambNext_le : m.ambNext ≤ M.ambNext
  choice : ∀ i v, m.ambChoice i = some v → M.ambChoice i = some v
  cons : M.constraints = cs ++ m.constraints
  rest : callRest m M = m

variable {L : Linked} (NL : NautyLink L)

/-- `dnwork` and its size cell (naugraph.c). -/
abbrev dnwB : BlockId := NL.blk uNaugraph "dnwork"
abbrev dnwSzB : BlockId := NL.blk uNaugraph "dnwork_sz"

/-- The blocks below the call's `next` that `nauty()` writes: its array
arguments, the workspace and the statics. `options` is only read. -/
def callBlocks (bl bpt bo bst bh bw : BlockId) : List BlockId := [bl, bpt, bo, bst, bh, bw] ++ staticBlocks NL

/-- The blocks `StartStatics` reads. -/
def startBlocks : List BlockId :=
  NL.blk uNauty "nauty_kill_request" :: NL.blk uNaugraph "dispatch_graph" :: staticBlocks NL

/-- **`nauty()`'s precondition at naugraph.c:676** (module documentation). -/
structure NautyPre (n : Nat) (G : TrackerTheorems.Graphs.Graph n) (bg bl bpt bo bopt bst bh bw : BlockId)
    (args : List Val) (m : Mem) : Prop where
  args : ArgsAre m args [pb bg, pb bl, pb bpt, .ptr (.addr 0), pb bo, pb bopt, pb bst, pb bw,
    iv (1000 * mw n), iv (mw n), iv n, pb bh]
  n1 : 1 ≤ n
  nMax : n ≤ nMax
  rows : ∀ i : Fin n, WordsAt m bg (8 * TrackerTheorems.Graphs.words n * i.val) (row G i)
  statics : ∃ m₀, StartStatics NL m₀ n ∧
    ∀ b ∈ startBlocks NL, b ≠ dnwB NL → b ≠ dnwSzB NL → m.blocks b = m₀.blocks b
  dnwork : DynAt m (dnwB NL) (dnwSzB NL) 8 (some (bw, 1000 * TrackerTheorems.Graphs.words n))
  dnUnshared : ∀ b ∈ [dnwB NL, dnwSzB NL], ∀ blk, m.blocks b = some blk → blk.shared = false
  dnWritable : ∀ b ∈ [dnwB NL, dnwSzB NL], WritableAt m b
  apart : ArgsApart NL [bg, bl, bpt, bo, bopt, bst, bh, bw]
  opts : CanonOpts NL m bopt
  lab : LiveAt m bl (4 * n) 4
  ptn : LiveAt m bpt (4 * n) 4
  orbits : LiveAt m bo (4 * n) 4
  stats : LiveAt m bst 88 8
  canong : LiveAt m bh (8 * TrackerTheorems.Graphs.words n * n) 8
  work : LiveAt m bw (8 * (1000 * TrackerTheorems.Graphs.words n)) 8
  writes : Writes NL m [bl, bpt, bo, bst, bh, bw]

/-- **`nauty()`'s postcondition, as densenauty uses it** (module
documentation): one named conjunct per use. -/
structure NautyPost (n : Nat) (G : TrackerTheorems.Graphs.Graph n) (bl bpt bo bst bh bw : BlockId)
    (m : Mem) (r : Val) (M : Mem) : Prop where
  ret : r = .void
  pos : 0 < n
  canonlab : NatsAt M bl 0 (run n (rowsOf ((toHex G).singleColor pos)) (List.range n).toArray [n - 1]).canonlab
  canong : RowsAt M n bh 0 (run n (rowsOf ((toHex G).singleColor pos)) (List.range n).toArray [n - 1]).canong
  errstatus : IntAt M bst (stOff "errstatus") 0
  frame : ∃ cs, KeepsOn m M (callBlocks NL bl bpt bo bst bh bw) cs

variable (E : EnvSpec) (I W : State × List Event → Prop)

/-- **The statement densenauty needs of `nauty()`** (module documentation):
`ASpecD` of unit 0's `nauty`, from `Dyns.none`. -/
def NautyCallSpec (n : Nat) (G : TrackerTheorems.Graphs.Graph n) (bg bl bpt bo bopt bst bh bw : BlockId) : Prop :=
  ASpecD NL E I W uNauty (fd uNauty "nauty") (fb uNauty "nauty") n Dyns.none
    (fun args m => NautyPre NL n G bg bl bpt bo bopt bst bh bw args m)
    (fun _ _ m r M => NautyPost NL n G bl bpt bo bst bh bw m r M)

end LvccNautyProofs.C.NautyCall

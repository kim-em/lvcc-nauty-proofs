/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Template
import LvccNautyProofs.Model.Arrays

/-!
# What memory holds: the predicates the specifications use (WP0, frozen)

All reads are lvcc's `cellValAt`/`ptrCellAt` (VerifiedCCLogic/Cells.lean).
x86-64 sizes: `int` 4, `short` 2, `setword`/`unsigned long`/`size_t`/pointers
8, each aligned to its size.
-/

namespace LvccNautyProofs.Spec

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic Hex.GraphIso.Nauty

/-- The block is placed at a multiple of `al`: by its recorded alignment
(statics, locals) or its revealed address (`malloc`'s, 16-aligned). A copy of
VerifiedCCLogic's `BlkAligned` (branch heap-align), to become an abbrev of it. -/
def BlkAligned (blk : Block) (al : Nat) : Prop := al ∣ blk.align ∨ ∃ a, blk.addr = some a ∧ al ∣ a

/-- Block `b` is a live object block of at least `sz` bytes. -/
def LiveObj (m : Mem) (b : BlockId) (sz : Nat) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ sz ≤ blk.size

/-- A live object of at least `sz` bytes placed at a multiple of `al`: room
for `al`-byte cells (v6b; `malloc`'s blocks are 16-aligned). -/
def LiveAt (m : Mem) (b : BlockId) (sz al : Nat) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ sz ≤ blk.size ∧ BlkAligned blk al

/-- Block `b` is writable storage with no `const` and no `volatile` part
(v14): a store to it is `WritableBytes` (`writableBytes_of_blockConstFree`)
and its cells are `ReadOK` (`blockVolFree`). `NautyState.writable`'s
condition, for one block, plus the volatile check. -/
def WritableAt (m : Mem) (b : BlockId) : Prop :=
  ∀ blk, m.blocks b = some blk → blk.kind = .object true ∧ VerifiedCC.Logic.blockConstFree blk = true ∧
    VerifiedCC.Logic.blockVolFree blk = true

/-- Cells of `w` bytes, signed `sg`, aligned `w`, from offset `off` of `b`, hold `cs`. -/
def CellsAt (m : Mem) (b : BlockId) (off w : Nat) (sg : Bool) (cs : List Int) : Prop :=
  LiveAt m b (off + w * cs.length) w ∧ ∀ i (h : i < cs.length), cellValAt m b (off + w * i) w sg w = some cs[i]

/-- **The `int` of a volatile object** at offset `off` of `b` is `v` (v6i): the
bytes a volatile read decodes (`VolStep.load`'s `Mem.LoadV`), in a live
object with room for the cell, aligned to 4. Unlike `IntsAt` it does not
ask `ReadOK`'s `blockVolFree`, which a volatile object's block never meets
(`nauty_kill_request`, nautil.c:95, is `volatile int`). -/
def VolIntAt (m : Mem) (b : BlockId) (off : Nat) (v : Int) : Prop :=
  LiveAt m b (off + 4) 4 ∧ 4 ∣ off ∧
    ∃ blk, m.blocks b = some blk ∧ (intsOf (Mem.getBytes blk off 4)).map (intOfBytes true) = some v

/-- `int` cells. -/
abbrev IntsAt (m : Mem) (b : BlockId) (off : Nat) (cs : List Int) : Prop := CellsAt m b off 4 true cs
/-- `short` cells. -/
abbrev ShortsAt (m : Mem) (b : BlockId) (off : Nat) (cs : List Int) : Prop := CellsAt m b off 2 true cs
/-- `setword` cells: the same as the pilot's `C.SetBlk` (`WordsAt.setBlk`). -/
abbrev WordsAt (m : Mem) (b : BlockId) (off : Nat) (ws : List (BitVec 64)) : Prop :=
  CellsAt m b off 8 false (ws.map fun w => (w.toNat : Int))

/-- One `int` (`int` static or local). -/
abbrev IntAt (m : Mem) (b : BlockId) (off : Nat) (v : Int) : Prop := IntsAt m b off [v]
/-- One unsigned 8-byte cell (`unsigned long`, `size_t`). -/
abbrev ULongAt (m : Mem) (b : BlockId) (off : Nat) (v : Nat) : Prop := CellsAt m b off 8 false [(v : Int)]
/-- **A `double` cell holding the bits `x`** (v12): eight integer bytes,
aligned to 8, in a live, non-volatile object block. A `double` read of
them (`Decode.flt`, chunk `.flt .f64`) decodes any such bytes, to
`fltOfBytes .f64`, so the load is defined; a `double` store
(`encode (.flt .f64)`) leaves such bytes. The same bytes as `ULongAt m b
off x.toNat`. -/
abbrev DoubleAt (m : Mem) (b : BlockId) (off : Nat) (x : BitVec 64) : Prop :=
  CellsAt m b off 8 false [(x.toNat : Int)]
/-- A pointer cell. -/
def PtrAt (m : Mem) (b : BlockId) (off : Nat) (p : Ptr) : Prop := ptrCellAt m b off 8 = some p

/-- **`q` points to offset `off` of block `b`** (v8; PR3b's `HeapPtr`, with
an offset): as memory interprets it (`Mem.norm`), or, at offset 0, as a
`malloc` result still ambiguous with an exposed block `b₁` ending at its
address (`.amb b₁ b i`, no choice recorded for `i`). A use in `[0, size)`
resolves it to `b` (PR3b's access, arithmetic and comparison lemmas). A
literal `.blk b off .whole` satisfies it (`Mem.norm` keeps it). -/
def PtrTo (m : Mem) (q : Ptr) (b : BlockId) (off : Nat) : Prop :=
  m.norm q = .blk b off .whole ∨ (off = 0 ∧ ∃ b₁ i, b₁ ≠ b ∧ q = .amb b₁ b i .whole ∧ m.choiceOf i = none)

/-- **A pointer cell pointing to offset `off` of `b`** (v8): the cell holds
some `q` with `PtrTo`. Every pointer that may come from `malloc` is held so:
a store keeps an ambiguous result's own fragments. -/
def PtrToAt (m : Mem) (slot : BlockId) (o : Nat) (b : BlockId) (off : Nat) : Prop :=
  ∃ q, ptrCellAt m slot o 8 = some q ∧ PtrTo m q b off

/-- **An argument matching its template** (v8): a template pointer
`.blk b off .whole` admits any `q` with `PtrTo`; every other value itself. -/
def ArgIs (m : Mem) (v t : Val) : Prop :=
  match t with
  | .ptr (.blk b off .whole) => ∃ q, v = .ptr q ∧ PtrTo m q b off
  | t => v = t

/-- **The arguments match the templates**, one by one (v8). -/
def ArgsAre (m : Mem) : List Val → List Val → Prop
  | [], [] => True
  | a :: as, t :: ts => ArgIs m a t ∧ ArgsAre m as ts
  | _, _ => False

/-- A set of `words n` words at `b + off`, representing `s`. -/
def SetAt (m : Mem) (n : Nat) (b : BlockId) (off : Nat) (s : VSet n) : Prop :=
  ∃ ws, WordsAt m b off ws ∧ Rep n ws s

/-- A graph's `n` rows at `b + off`, row `i` at `off + 8 * words n * i`,
representing HexGraphIso's rows `g` (`Ctx.g`, or the canonical graph `canong`). -/
def RowsAt (m : Mem) (n : Nat) (b : BlockId) (off : Nat) (g : Array (VSet n)) : Prop :=
  g.size = n ∧ ∀ i (h : i < g.size), SetAt m n b (off + 8 * TrackerTheorems.Graphs.words n * i) g[i]

/-- An `int` array at `b + off` representing a Hex array of naturals. -/
def NatsAt (m : Mem) (b : BlockId) (off : Nat) (a : Array Nat) : Prop :=
  ∃ cs, IntsAt m b off cs ∧ IntArr cs a

/-- `ptn` at `b + off`, at the bound `inf`. -/
def PtnAt (m : Mem) (inf : Nat) (b : BlockId) (off : Nat) (a : Array Nat) : Prop :=
  ∃ cs, IntsAt m b off cs ∧ PtnArr inf cs a

/-- A `short` code array at `b + off` representing a Hex array of codes. -/
def CodesAt (m : Mem) (b : BlockId) (off : Nat) (a : Array Nat) : Prop :=
  ∃ cs, ShortsAt m b off cs ∧ IntArr cs a

/-- **A block of the environment's heap** (v16): as `EnvOps.alloc` makes it
(owner `.envHeap`, shared, exposed), alive or freed (v17: moved here from
`Specs.lean`). -/
def EnvHeapBlk (blk : Block) : Prop := blk.owner = .envHeap ∧ blk.shared = true ∧ blk.exposed = true

/-- An 8-byte pointer cell holding `NULL`: either stored as a pointer value,
or zero bytes from a static initialiser (v17: moved here from `State.lean`,
for `DynAt`). -/
def NullAt (m : Mem) (b : BlockId) (off : Nat) : Prop :=
  PtrAt m b off (.addr 0) ∨ CellsAt m b off 8 false [0]

/-- **Block `b` is unit `u`'s function `f`**, live (v17 item 1: the callee of
a call, direct or through a pointer to the block's start, `CallOK.fn`;
moved here from `Top/Dispatch.lean`). -/
def FnBlockAt (m : Mem) (b : BlockId) (u : Nat) (f : String) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) f

/-- **A `DYNALLSTAT` array** (nauty.h:1291-1296): the static pointer at `bp`
and the static size at `bsz`. Either nothing is allocated yet (size 0 and
the pointer `NULL`, v17 item 20: `DYNFREE`'s `if (name)` and `DYNALLOC1`'s
first test read it; `name_sz = 0 ↔ name = NULL` is kept by both), or
the pointer is to the start of the live block `blk` of room for `cap`
elements of `w` bytes, and the size is `cap`. `DYNALLOC1(…, need)` makes no
call when `need ≤ cap`. The block is the environment heap's (`EnvHeapBlk`, the body
of lvcc's `EnvHeap`, the predicate of `VCG.HeapBlock`): `malloc` made it (owner `.envHeap`, shared,
exposed: `HeapLive` at `DYNALLOC1`'s growth), and every step that keeps
`DynAt` keeps the block's attributes (the same block entry, `CallFrame.old`;
`BlkShape` across a call; a store changes only the contents), so a reused
block (`need ≤ cap`, no call) is still the heap's. -/
def DynAt (m : Mem) (bp bsz : BlockId) (w : Nat) (st : Option (BlockId × Nat)) : Prop :=
  match st with
  | none => ULongAt m bsz 0 0 ∧ NullAt m bp 0
  | some (blk, cap) => 0 < cap ∧ ULongAt m bsz 0 cap ∧ PtrToAt m bp 0 blk 0 ∧ LiveAt m blk (w * cap) w ∧
      ∃ b, m.blocks blk = some b ∧ EnvHeapBlk b

end LvccNautyProofs.Spec

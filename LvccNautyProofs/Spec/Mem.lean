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
/-- A pointer cell. -/
def PtrAt (m : Mem) (b : BlockId) (off : Nat) (p : Ptr) : Prop := ptrCellAt m b off 8 = some p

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

/-- **A `DYNALLSTAT` array** (nauty.h:1291-1296): the static pointer at `bp`
and the static size at `bsz`. Either nothing is allocated yet (size 0), or
the pointer is to the start of the live block `blk` of room for `cap`
elements of `w` bytes, and the size is `cap`. `DYNALLOC1(…, need)` makes no
call when `need ≤ cap`. -/
def DynAt (m : Mem) (bp bsz : BlockId) (w : Nat) (st : Option (BlockId × Nat)) : Prop :=
  match st with
  | none => ULongAt m bsz 0 0
  | some (blk, cap) => 0 < cap ∧ ULongAt m bsz 0 cap ∧ PtrAt m bp 0 (.blk blk 0 .whole) ∧ LiveAt m blk (w * cap) w

end LvccNautyProofs.Spec

/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.State
import LvccNautyProofs.Spec.Nautil
import LvccNautyProofs.Spec.Trace
import LvccNautyProofs.Spec.Search

/-!
# Every function's specification statement (WP0, frozen)

One definition per reachable C function, each a `SilentSpec` (no external
call) or an `ASpec` (an `OpenSpec` that may `malloc`: a `DYNALLOC1` scratch
array's first use, or the search's `tcnode`/`tcell` at a new level, with the
scratch arrays' ghost state `Dyns`) family over its logical data, with the Hex function it computes. These are
the interfaces between the work packages: a package proves its own
functions' statements (for every `NautyLink`) and uses the others'
statements as hypotheses. A statement changes only through the WP0 owner.

Conventions:
- `pb b` is a pointer to the start of block `b`; `iv v` an `int` argument.
- `ChangesOnly m M bs`: the return memory `M` differs from the call's `m`
  only in the bytes of the blocks `bs`, and the blocks allocated during the
  call are `malloc`'s or the callee's dead, private scopes (`CallFrame`, v16).
- Each `Pre` fixes the argument list. Sizes: `n ≤ nMax = 2^23`, so
  `m = words n` and every index fits an `int`.
- Every function is called with `digraph = FALSE` (densenauty's check on a
  loopless graph), `tc_level = 100`, no invariant procedure.
- For the search functions (WP4), `NautyState S m H inf ctx st` is the state.
-/

namespace LvccNautyProofs.Spec

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  Hex.GraphIso.Nauty TrackerTheorems.NautyCanonIO

/-- A pointer to the start of block `b`. -/
abbrev pb (b : BlockId) : Val := .ptr (.blk b 0 .whole)
/-- A pointer to offset `off` of block `b` (v16). -/
abbrev pbo (b : BlockId) (off : Nat) : Val := .ptr (.blk b off .whole)
/-- An `int` argument. -/
abbrev iv (v : Int) : Val := .int v
/-- The `int` of a `Bool` (nauty's `boolean`). -/
def ofBool (b : Bool) : Int := if b then 1 else 0
/-- `m` for `n` vertices. -/
abbrev mw (n : Nat) : Int := TrackerTheorems.Graphs.words n

/-- **A written block stays the same object** (v16): every attribute but its
bytes kept, and alive as it was, or a heap block freed (`FreedynSpec`, a
`DYNALLOC1`'s `free`). A block absent stays absent. -/
def BlkShape : Option Block → Option Block → Prop
  | none, n => n = none
  | some o, n => ∃ blk, n = some blk ∧ blk.size = o.size ∧ blk.align = o.align ∧
      blk.shared = o.shared ∧ blk.exposed = o.exposed ∧ blk.addr = o.addr ∧ blk.kind = o.kind ∧
      blk.owner = o.owner ∧ blk.born = o.born ∧ blk.ty = o.ty ∧
      ((blk.alive = o.alive ∧ blk.died = o.died) ∨ (EnvHeapBlk o ∧ blk.alive = false))

/-- `M` with the parts a call may change taken from `m` (v16, `CallFrame.rest`;
v17 item 10: `ambRep` too, which `SameObj.ambLink` rewrites, `Mem.link`). -/
def callRest (m M : Mem) : Mem :=
  { M with blocks := m.blocks, next := m.next, clock := m.clock, extCalls := m.extCalls,
           ambNext := m.ambNext, ambChoice := m.ambChoice, ambRep := m.ambRep,
           constraints := m.constraints }

/-- **The frame of a call** (v16; VCG PR3's `KeepsOn`, the caller's frame
rebuilt across a call needs it): the return memory `M` differs from the call's
`m` only in the bytes of the blocks `bs` (the same objects, `BlkShape`); every
block the call allocated is the environment's heap (`malloc`'s, live or freed)
or dead and private (the callee's scopes); the constraints grow by `cs`; the
choices made stay made (a choice may be made, none changed); the record of
external calls may change; every other part of the memory is as it was. -/
structure CallFrame (m M : Mem) (bs : List BlockId) (cs : List PlaceCon) : Prop where
  next_le : m.next ≤ M.next
  old : ∀ b, b < m.next → b ∉ bs → M.blocks b = m.blocks b
  shape : ∀ b ∈ bs, b < m.next → BlkShape (m.blocks b) (M.blocks b)
  dead : ∀ b blk, m.next ≤ b → M.blocks b = some blk →
    EnvHeapBlk blk ∨ (blk.alive = false ∧ ∃ d, blk.died = some d ∧ d < M.clock)
  priv : ∀ b blk, m.next ≤ b → M.blocks b = some blk →
    EnvHeapBlk blk ∨ (blk.shared = false ∧ blk.exposed = false)
  fresh : Mem.Fresh M
  clock_le : m.clock ≤ M.clock
  ambNext_le : m.ambNext ≤ M.ambNext
  choice : ∀ i v, m.ambChoice i = some v → M.ambChoice i = some v
  /-- v17 item 10: ambiguity classes only merge (`Mem.link`, `SameObj.ambLink`). -/
  rep : ∀ i j, m.ambRep i = m.ambRep j → M.ambRep i = M.ambRep j
  /-- v17 item 10: a choice made for an identifier's class stays made, through merges. -/
  choiceKept : ∀ i c, m.choiceOf i = some c → M.choiceOf i = some c
  cons : M.constraints = cs ++ m.constraints
  rest : callRest m M = m

/-- **The return memory changes only the blocks `bs` of the call's memory**
(v16: the call's frame, `CallFrame`, for some constraints added; until v15 only
its `next_le` and `old` parts). -/
def ChangesOnly (m M : Mem) (bs : List BlockId) : Prop :=
  ∃ cs, CallFrame m M bs cs

/-- **Block `b`'s bytes outside `[off, off + len)` are as they were** (v16): a
call that writes one row of a block keeps the others. -/
def KeptOutside (m M : Mem) (b : BlockId) (off len : Nat) : Prop :=
  ∀ blk blk', m.blocks b = some blk → M.blocks b = some blk' →
    ∀ i, (i < off ∨ off + len ≤ i) → blk'.contents i = blk.contents i

/-- A call that keeps every block, with its scopes dead and private
(`Keeps`, the frame a body's return gives), changes only any `bs`. -/
theorem ChangesOnly.of_keeps {m M : Mem} (h : Keeps m M) (bs : List BlockId) : ChangesOnly m M bs := by
  refine ⟨[], h.next_le, fun b hb _ => h.old b hb, ?_, fun b blk hb hg => .inr (h.dead b blk hb hg),
    fun b blk hb hg => .inr (h.priv b blk hb hg), h.fresh, h.clock_le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b _ hb
    rw [h.old b hb]
    cases m.blocks b with
    | none => rfl
    | some o => exact ⟨o, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  all_goals have e := h.rest
  · have := congrArg Mem.ambNext e; simp only at this; omega
  · intro i v hv; have := congrArg Mem.ambChoice e; simp only at this; rw [this]; exact hv
  · intro i j hij; have := congrArg Mem.ambRep e; simp only at this; rw [this]; exact hij
  · intro i c hc
    have e1 := congrArg Mem.ambRep e; have e2 := congrArg Mem.ambChoice e; simp only at e1 e2
    unfold Mem.choiceOf at hc ⊢; rw [e1, e2]; exact hc
  · have := congrArg Mem.constraints e; simp only at this; simp [this]
  · rw [← e]; rfl

/-- What `ChangesOnly` said until v15. -/
theorem ChangesOnly.blocks {m M : Mem} {bs : List BlockId} (h : ChangesOnly m M bs) :
    m.next ≤ M.next ∧ ∀ b, b < m.next → b ∉ bs → M.blocks b = m.blocks b :=
  let ⟨_, h⟩ := h; ⟨h.next_le, h.old⟩

/-- A call that changes nothing (non-vacuity of `ChangesOnly`). -/
theorem ChangesOnly.refl {m : Mem} (h : Mem.Fresh m) (bs : List BlockId) : ChangesOnly m m bs :=
  ⟨[], { next_le := Nat.le_refl _, old := fun _ _ _ => rfl,
         shape := fun b _ _ => by
           cases hb : m.blocks b with
           | none => rfl
           | some o => exact ⟨o, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
         dead := fun b blk hb hg => absurd hg (by rw [h b hb]; simp)
         priv := fun b blk hb hg => absurd hg (by rw [h b hb]; simp)
         fresh := h, clock_le := Nat.le_refl _, ambNext_le := Nat.le_refl _,
         choice := fun _ _ h => h, rep := fun _ _ h => h, choiceKept := fun _ _ h => h, cons := rfl, rest := rfl }⟩

/-- The image of a set under `perm` (nautil.c's `permset`): `perm[i]` for each `i`. -/
def permImage {n : Nat} (s : VSet n) (perm : Array Nat) : VSet n :=
  VSet.ofFn fun j => (List.range n).any fun i => s.mem i && perm[i]! == j

/-- The vertices of the cell starting at position `cp` of the partition at `level`. -/
def cellSet {n : Nat} (lab ptn : Array Nat) (level cp : Nat) : VSet n :=
  VSet.ofList ((lab.extract cp (cellEnd ptn level cp + 1)).toList)

/-- The level a search function returns for an exit (`.done` is processnode's
"carry on at this node", returned as `level`). -/
def exitLevel (level : Nat) : Exit → Int
  | .done => level
  | .unwind t _ => t
  | .fuel => 0

/-- **The scratch arrays of nautil.c and naugraph.c** (`DYNALLSTAT`, ghost):
each `none` until its first `DYNALLOC1`, then its block and capacity. nauty.c's
own arrays are allocated at `nauty`'s entry and are in `NautyState`. -/
structure Dyns where
  nuWorkperm : Option (BlockId × Nat)
  ngWorkperm : Option (BlockId × Nat)
  ngWorkset : Option (BlockId × Nat)
  ngBucket : Option (BlockId × Nat)

/-- What each holds and needs: (unit, pointer, size, element width, elements needed). -/
def dynTable (n : Nat) (d : Dyns) : List (Nat × String × String × Nat × Nat × Option (BlockId × Nat)) :=
  [(1, "workperm", "workperm_sz", 4, n, d.nuWorkperm), (2, "workperm", "workperm_sz", 4, n, d.ngWorkperm),
   (2, "workset", "workset_sz", 8, TrackerTheorems.Graphs.words n, d.ngWorkset),
   (2, "bucket", "bucket_sz", 4, n + 2, d.ngBucket)]

/-- Each is unallocated or big enough (so no `DYNALLOC1` frees; `n` and `m` are
fixed for a run). -/
def DynsReady (n : Nat) (d : Dyns) : Prop :=
  ∀ e ∈ dynTable n d, ∀ b cap, e.2.2.2.2.2 = some (b, cap) → e.2.2.2.2.1 ≤ cap

/-- After a call: what was allocated stays, and what was not may now be, big enough. -/
def DynsNext (n : Nat) (d d' : Dyns) : Prop :=
  DynsReady n d' ∧ ∀ i (h : i < 4) (h' : i < 4), ∀ x, ((dynTable n d)[i]'(by simp [dynTable]; omega)).2.2.2.2.2 = some x →
    ((dynTable n d')[i]'(by simp [dynTable]; omega)).2.2.2.2.2 = some x

/-- The blocks the scratch arrays' state `d` occupies, with their static cells. -/
def dynBlocks {L : Linked} (S : NautyLink L) (n : Nat) (d : Dyns) : List BlockId :=
  (dynTable n d).flatMap fun e => [S.blk e.1 e.2.1, S.blk e.1 e.2.2.1] ++ (e.2.2.2.2.2.map (·.1)).toList

/-- **An allocated array's block is no static and no constant block** (v17
item 22 (ii)): `malloc`'s block is at or above the memory's `next`, and the
statics and constant blocks are below it. -/
def DynBlkApart {L : Linked} (S : NautyLink L) (o : Option (BlockId × Nat)) : Prop :=
  ∀ b cap, o = some (b, cap) → b ∉ staticBlocks S ∧ b ∉ constBlocks S

/-- The memory holds the scratch arrays' state `d`. v17: each entry's pointer
and size statics are not shared with the environment (item 21: a store to
them is `reach_vcg_assignLt`'s), the blocks are distinct (item 22 (i): a
`DYNFREE` of one array keeps the others), and each allocated array's block
is no static and no constant block (item 22 (ii)). -/
def DynsAt {L : Linked} (S : NautyLink L) (m : Mem) (n : Nat) (d : Dyns) : Prop :=
  (∀ e ∈ dynTable n d, DynAt m (S.blk e.1 e.2.1) (S.blk e.1 e.2.2.1) e.2.2.2.1 e.2.2.2.2.2 ∧
    (∀ b ∈ [S.blk e.1 e.2.1, S.blk e.1 e.2.2.1], ∀ blk, m.blocks b = some blk → blk.shared = false) ∧
    DynBlkApart S e.2.2.2.2.2) ∧
  (dynBlocks S n d).Nodup

/-- **Each scratch array the callee allocated is fresh** (v17 item 8; moved
here from `C/CallPre.lean`): an entry of the next state `d'` not in `d` has
its block at or above `N`, the call memory's `next`, so it is no caller
parameter block, which the caller's return frees. -/
def FreshDyns (n : Nat) (d d' : Dyns) (N : Nat) : Prop :=
  ∀ (i : Nat) (e e' : Nat × String × String × Nat × Nat × Option (BlockId × Nat)),
    (dynTable n d)[i]? = some e → (dynTable n d')[i]? = some e' →
    ∀ b cap, e'.2.2.2.2.2 = some (b, cap) → e.2.2.2.2.2 ≠ some (b, cap) → N ≤ b

/-- The population count of a byte. -/
def popc8 (j : Nat) : Nat := (List.range 8).countP fun k => j.testBit k

/-- nauty.h's `bit` (`WORDSIZE` 64): `bit[i]` is `2^(63-i)`, 8-byte unsigned. -/
def BitTab (m : Mem) (b : BlockId) : Prop :=
  LiveObj m b (8 * 64) ∧ ∀ i, i < 64 → cellValAt m b (8 * i) 8 false 8 = some ((2 ^ (63 - i) : Nat) : Int)

/-- nauty.h's `bytecount`: `bytecount[j]` is the number of 1-bits of `j`. -/
def CountTab (m : Mem) (b : BlockId) : Prop :=
  LiveObj m b (4 * 256) ∧ ∀ j, j < 256 → cellValAt m b (4 * j) 4 true 4 = some (popc8 j : Int)

/-- **The blocks a call writes are writable** (v14): each is `WritableAt`
(an object with no `const` and no `volatile` part: a store to it is
`WritableBytes` and a non-volatile access is defined, C17 6.7.3p6) and not
a constant block (so not protected by `IFits`'s `K`). Every specification
asks it of the blocks its `ChangesOnly` names that the C writes. -/
def Writes {L : Linked} (S : NautyLink L) (m : Mem) (bs : List BlockId) : Prop :=
  ∀ b ∈ bs, WritableAt m b ∧ b ∉ constBlocks S

/-- **The tables**: with `OLDEXTDEFS` undefined, `EXTDEF_CLASS` is `static`
(nauty.h:1314-1325), so each unit has its own `static const` copy of `bit`,
`bytecount` and `leftbit`; they hold their values in units 0, 1 and 2. Every
constant block is below the caller's `next` (v6g), so no block the call
creates, its parameters included, is protected (`IFits`). -/
def AllTables {L : Linked} (S : NautyLink L) (m : Mem) : Prop :=
  (∀ u, u < 3 → BitTab m (S.blk u "bit") ∧ LvccNautyProofs.C.LbTab (S.blk u "leftbit") m ∧
    CountTab m (S.blk u "bytecount")) ∧
  (∀ b ∈ constBlocks S, b < m.next) ∧
  /- v17 item 23: every constant block is alive and non-empty (`nauty_kill_request`,
  a static `int`; `stdout`, the environment's `FILE`; never freed). -/
  (∀ b ∈ constBlocks S, ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ 0 < blk.size) ∧
  /- v17 item 1: every function a unit defines has its live function block
  (`CallOK.fn`), so every call, direct or through `dispatch`, finds its callee. -/
  ∀ u p f, unitProg u = some p → (declIn p f).body.isSome → FnBlockAt m (S.blk u f) u f

/-- `a` is a permutation of `0, …, n-1`. -/
def IsPerm (n : Nat) (a : Array Nat) : Prop :=
  a.size = n ∧ (∀ i, i < n → a[i]! < n) ∧ ∀ i j, i < n → j < n → a[i]! = a[j]! → i = j

/-- `ptn` is a partition nest whose last cell is closed at `level`: `n ≥ 1`
entries, the last at most `level` (nauty keeps `ptn[n-1] = 0`). -/
def PtnClosed (n : Nat) (ptn : Array Nat) (level : Nat) : Prop :=
  ptn.size = n ∧ 1 ≤ n ∧ ptn[n - 1]! ≤ level

/-- The function of unit `u` named `f`, from the link's unit. -/
abbrev fd (u : Nat) (f : String) : FunctionDecl := declIn ((unitProg u).getD nautil) f
abbrev fb (u : Nat) (f : String) : FunctionBody := bodyIn ((unitProg u).getD nautil) f

variable {L : Linked} (S : NautyLink L) (E : EnvSpec) (I : State × List Event → Prop) (W : State × List Event → Prop)

/-- **An allocating specification, with the next scratch state seen**:
`OpenSpec` (with any invariant `I` and waiting states `W`; the proof
takes what it needs of `malloc`'s rule for them as a hypothesis) whose
precondition adds the scratch arrays' state `d`, its blocks writable
(v14, `Writes`: a `DYNALLOC1` stores to the static pointer and size, and
the call to the array). v17 item 7: and its blocks below `next`, so the
callee's `Pre` carries to the call memory (`pushArgs`: no parameter block is
one of them). v18: and every static's block below `next`, so a block the
callee allocates (at or above `next`) is no static (`DynsAt`'s `DynBlkApart`).
Its postcondition gives the next state `d'`, its
blocks writable too, which `Post` sees; v17 item 8: each newly allocated
array's block is at or above the call memory's `next` (`FreshDyns`). The trace grows only by `Quiet` events:
the `malloc` and `free` calls and the volatile reads of `nauty_kill_request`.
`Post` states its frame with `dynBlocks S n d` included. -/
def ASpecD (u : Nat) (fd₀ : FunctionDecl) (fb₀ : FunctionBody) (n : Nat) (d : Dyns)
    (Pre : List Val → Mem → Prop) (Post : Dyns → List Val → Mem → Val → Mem → Prop) : Prop :=
  OpenSpec L E I W u fd₀ fb₀ (fun _ args m => AllTables S m ∧ Pre args m ∧ DynsAt S m n d ∧ DynsReady n d ∧
      Writes S m (dynBlocks S n d) ∧ (∀ b ∈ dynBlocks S n d, b < m.next) ∧ (∀ b ∈ staticBlocks S, b < m.next))
    (fun log args m r log' M => (∃ evs, log' = log ++ evs ∧ Quiet evs) ∧
      ∃ d', DynsAt S M n d' ∧ DynsNext n d d' ∧ Writes S M (dynBlocks S n d') ∧ FreshDyns n d d' m.next ∧
        Post d' args m r M)

/-- **An allocating specification** (`ASpecD`) whose `Post` does not need the
next scratch state. -/
def ASpec (u : Nat) (fd₀ : FunctionDecl) (fb₀ : FunctionBody) (n : Nat) (d : Dyns)
    (Pre : List Val → Mem → Prop) (Post : List Val → Mem → Val → Mem → Prop) : Prop :=
  ASpecD S E I W u fd₀ fb₀ n d Pre fun _ => Post

/-- **A specification with no external call** (v6b): an `OpenSpec` that leaves
the trace alone. Every function without an external call has one (an `Exec`
proof says nothing of the states a run passes, so a state-and-trace `I` needs
the Reach layer: VCG PR3's `IKeep`). -/
def OSpec (u : Nat) (fd₀ : FunctionDecl) (fb₀ : FunctionBody)
    (Pre : List Val → Mem → Prop) (Post : List Val → Mem → Val → Mem → Prop) : Prop :=
  OpenSpec L E I W u fd₀ fb₀ (fun _ args m => Pre args m) (fun log args m r log' M => log' = log ∧ Post args m r M)

/-- **The invariants every specification is proved for** (v6d): `I` is kept
by every change of memory that keeps some protected blocks `K` (`IKeep`), the
protected blocks are constant ones (so no nauty store reaches them: its targets
are apart from `constBlocks`), and they are below `next` wherever `I` holds.
Each package proves its statements as `IFits S I → Spec … I W`. -/
def IFits (I : State × List Event → Prop) : Prop :=
  ∃ K : BlockId → Prop, IKeep I K ∧ (∀ b, K b → b ∈ constBlocks S) ∧
    ∀ s log m, I (s, log) → memOf s = some m → ∀ b, K b → b < m.next

/-- The ghost heap's blocks (with the graph's) are distinct, and none is a
static or a constant block. The statics' blocks are distinct too, and none
is a constant block (v9): a store to one static (`recover`'s
`noncheaplevel`, …) keeps every other. -/
def HeapApart (H : Heap) : Prop :=
  (H.g :: heapBlocks H).Nodup ∧ (∀ b ∈ H.g :: heapBlocks H, b ∉ staticBlocks S ∧ b ∉ constBlocks S) ∧
    (staticBlocks S).Nodup ∧ ∀ b ∈ staticBlocks S, b ∉ constBlocks S

/-- No ghost heap block is a scratch array's. -/
def DynApart (n : Nat) (d : Dyns) (H : Heap) : Prop :=
  ∀ b ∈ H.g :: heapBlocks H, b ∉ dynBlocks S n d

/-- `nextelement` as an `OSpec` (v6b): `NextelementSpec`'s data and Post, in the
Reach layer. The pilot's silent proof (`nextelementSpec`) is to be redone here. -/
def NextelementOSpec (n : Nat) (ws : List (BitVec 64)) (s : VSet n) (pos : Int) (bs : BlockId) (off : Nat) :
    Prop :=
  OSpec (L := L) E I W uNautil (fd uNautil "nextelement") (fb uNautil "nextelement")
    (fun args m => AllTables S m ∧ ArgsAre m args [.ptr (.blk bs off .whole), .int (TrackerTheorems.Graphs.words n), .int pos] ∧
      Rep n ws s ∧ -1 ≤ pos ∧ pos < n ∧ n ≤ nMax ∧ LvccNautyProofs.C.SetBlk bs off ws m)
    (fun _ m r M => r = .int (LvccNautyProofs.nextResult s (if pos < 0 then none else some pos.toNat)) ∧ ChangesOnly m M [])

/-- **A callee's frame on the caller's ambiguities** (R2): no old class is
newly committed to its lower block, and every made class choice is kept (so a
caller-held `PtrTo`, an argument's or not, survives the call, even across class
merges). Only identifiers below `m.ambNext` are constrained: a callee's own
allocations make new ones. The statement is per class (`choiceOf`), not per raw
`ambChoice` index: a callee that reads through a pointer it loads from a static
commits that pointer's class, which need not be any argument's. -/
def ChoicesUp (m M : Mem) : Prop :=
  ∀ j, j < m.ambNext → M.choiceOf j = m.choiceOf j ∨ (m.choiceOf j = none ∧ M.choiceOf j = some true)

/-- `ChoicesUp` holds of no change. -/
theorem ChoicesUp.refl (m : Mem) : ChoicesUp m m :=
  fun _ _ => .inl rfl

/-- A call that keeps everything but blocks, `next`, the clock and the external
calls (`Keeps`) changes no choice: `ChoicesUp` holds of it. -/
theorem ChoicesUp.of_keeps {m M : Mem} (h : Keeps m M) : ChoicesUp m M := by
  have e := h.rest
  have hc : M.ambChoice = m.ambChoice := by rw [← e]
  have hr : M.ambRep = m.ambRep := by rw [← e]
  exact fun _ _ => .inl (by simp only [Mem.choiceOf, hc, hr])

/-! ## WP1: nautil.c -/

/-- `permset(set1, set2, m, perm)` (v16: `set1` at offset `o1` of `b1` and
`set2` at offset `o2` of `b2`, graph rows: naugraph.c:115, 154; only `set2`'s
`words n` words of `b2` written, `KeptOutside`). -/
def PermsetSpec (n : Nat) (s : VSet n) (perm : Array Nat) (b1 b2 bp : BlockId) (o1 o2 : Nat) : Prop :=
  OSpec (L := L) E I W uNautil (fd uNautil "permset") (fb uNautil "permset")
    (fun args m => AllTables S m ∧ ArgsAre m args [pbo b1 o1, pbo b2 o2, iv (mw n), pb bp] ∧ n ≤ nMax ∧
      SetAt m n b1 o1 s ∧ NatsAt m bp 0 perm ∧ perm.size = n ∧ (∀ i (_h : i < n), perm[i]! < n) ∧
      LiveAt m b2 (o2 + 8 * TrackerTheorems.Graphs.words n) 8 ∧ 8 ∣ o2 ∧ Writes S m [b2] ∧ b2 ≠ b1 ∧ b2 ≠ bp)
    (fun _ m r M => r = .void ∧ SetAt M n b2 o2 (permImage s perm) ∧
      KeptOutside m M b2 o2 (8 * TrackerTheorems.Graphs.words n) ∧ ChangesOnly m M [b2] ∧ ChoicesUp m M)

def OrbjoinSpec (n : Nat) (orbits map : Array Nat) (bo bm : BlockId) : Prop :=
  OSpec (L := L) E I W uNautil (fd uNautil "orbjoin") (fb uNautil "orbjoin")
    (fun args m => AllTables S m ∧ ArgsAre m args [pb bo, pb bm, iv n] ∧ n ≤ nMax ∧ NatsAt m bo 0 orbits ∧ NatsAt m bm 0 map ∧ Writes S m [bo] ∧
      orbits.size = n ∧ map.size = n ∧ (∀ i (_h : i < n), orbits[i]! ≤ i ∧ map[i]! < n) ∧ bo ≠ bm)
    (fun _ m r M => r = iv (orbjoin orbits map n).2 ∧ NatsAt M bo 0 (orbjoin orbits map n).1 ∧ ChangesOnly m M [bo])

/-- v17 item 13: `fix` and `mcr` are at word offsets `ofix`, `omcr` of one
block `bw` (nauty.c:984, 997: `fmperm(workperm, fmptr, fmptr+M, M, n)`), as
`FmptnSpec`'s; v17 item 24: `1 ≤ n` (`DYNALLOC1` of `n` makes its call). -/
def FmpermSpec (n : Nat) (perm : Array Nat) (bp bw : BlockId) (ofix omcr : Nat) (d : Dyns) : Prop :=
  ASpec S E I W uNautil (fd uNautil "fmperm") (fb uNautil "fmperm") n d
    (fun args m => AllTables S m ∧ ArgsAre m args [pb bp, .ptr (.blk bw ofix .whole), .ptr (.blk bw omcr .whole),
        iv (mw n), iv n] ∧ 1 ≤ n ∧ n ≤ nMax ∧ NatsAt m bp 0 perm ∧ IsPerm n perm ∧
      LiveAt m bw (max ofix omcr + 8 * TrackerTheorems.Graphs.words n) 8 ∧ 8 ∣ ofix ∧ 8 ∣ omcr ∧
      Writes S m [bw] ∧ bw ≠ bp ∧
      (ofix + 8 * TrackerTheorems.Graphs.words n ≤ omcr ∨ omcr + 8 * TrackerTheorems.Graphs.words n ≤ ofix) ∧
      ∀ b ∈ [bp, bw], b ∉ dynBlocks S n d)
    (fun _ m _ M => SetAt M n bw ofix (fmperm perm n).1 ∧ SetAt M n bw omcr (fmperm perm n).2 ∧
      ChangesOnly m M (dynBlocks S n d ++ [bw]))

/-- `fix` and `mcr` may be inside the workspace block, at word offsets
(v17 item 5: 8-aligned, as the `setword` cells are); `1 ≤ n`, as
`FmpermSpec`'s (nauty calls `fmptn` only for `n ≥ 1`; with `n = 0` an offset
may be one past the workspace's end, which no set cell occupies). -/
def FmptnSpec (n inf : Nat) (lab ptn : Array Nat) (level : Nat) (bl bpt bw : BlockId) (ofix omcr : Nat) : Prop :=
  OSpec (L := L) E I W uNautil (fd uNautil "fmptn") (fb uNautil "fmptn")
    (fun args m => AllTables S m ∧ ArgsAre m args [pb bl, pb bpt, iv level, .ptr (.blk bw ofix .whole), .ptr (.blk bw omcr .whole),
        iv (mw n), iv n] ∧ 1 ≤ n ∧ n ≤ nMax ∧ NatsAt m bl 0 lab ∧ PtnAt m inf bpt 0 ptn ∧ level < inf ∧ inf ≤ n + 2 ∧ IsPerm n lab ∧ PtnClosed n ptn level ∧
      LiveAt m bw (max ofix omcr + 8 * TrackerTheorems.Graphs.words n) 8 ∧ 8 ∣ ofix ∧ 8 ∣ omcr ∧ Writes S m [bw] ∧
      bw ≠ bl ∧ bw ≠ bpt ∧ (ofix + 8 * TrackerTheorems.Graphs.words n ≤ omcr ∨ omcr + 8 * TrackerTheorems.Graphs.words n ≤ ofix))
    (fun _ m _ M => SetAt M n bw ofix (fmptn lab ptn level n).1 ∧ SetAt M n bw omcr (fmptn lab ptn level n).2 ∧
      ChangesOnly m M [bw])

def BreakoutSpec (n inf : Nat) (lab ptn : Array Nat) (level tc tv : Nat) (bl bpt ba : BlockId) : Prop :=
  OSpec (L := L) E I W uNautil (fd uNautil "breakout") (fb uNautil "breakout")
    (fun args m => AllTables S m ∧ ArgsAre m args [pb bl, pb bpt, iv level, iv tc, iv tv, pb ba, iv (mw n)] ∧ n ≤ nMax ∧
      NatsAt m bl 0 lab ∧ PtnAt m inf bpt 0 ptn ∧ level < inf ∧ inf ≤ n + 2 ∧ tc < n ∧ tv < n ∧ IsPerm n lab ∧
      ptn.size = n ∧ (∃ j, tc ≤ j ∧ j < n ∧ lab[j]! = tv) ∧
      LiveAt m ba (8 * TrackerTheorems.Graphs.words n) 8 ∧ Writes S m [bl, bpt, ba] ∧ bl ≠ bpt ∧ ba ≠ bl ∧ ba ≠ bpt)
    (fun _ m _ M => NatsAt M bl 0 (breakout n lab ptn level tc tv).1 ∧
      PtnAt M inf bpt 0 (breakout n lab ptn level tc tv).2.1 ∧ SetAt M n ba 0 (breakout n lab ptn level tc tv).2.2 ∧
      ChangesOnly m M [bl, bpt, ba])

/-- `set2` may be inside the workspace block (the last pair's `mcr`). -/
def ShortpruneSpec (n : Nat) (s1 s2 : VSet n) (b1 b2 : BlockId) (o2 : Nat) : Prop :=
  OSpec (L := L) E I W uNautil (fd uNautil "shortprune") (fb uNautil "shortprune")
    (fun args m => AllTables S m ∧ ArgsAre m args [pb b1, .ptr (.blk b2 o2 .whole), iv (mw n)] ∧ n ≤ nMax ∧ SetAt m n b1 0 s1 ∧
      SetAt m n b2 o2 s2 ∧ Writes S m [b1] ∧ b1 ≠ b2)
    (fun _ m _ M => SetAt M n b1 0 (s1.inter s2) ∧ ChangesOnly m M [b1])

def LongpruneSpec (n : Nat) (tcell fixedpts : VSet n) (autos : Array (VSet n × VSet n)) (bt bf bw : BlockId) :
    Prop :=
  OSpec (L := L) E I W uNautil (fd uNautil "longprune") (fb uNautil "longprune")
    (fun args m => AllTables S m ∧ ArgsAre m args [pb bt, pb bf, pb bw, .ptr (.blk bw (8 * 2 * TrackerTheorems.Graphs.words n * autos.size) .whole),
        iv (mw n)] ∧ n ≤ nMax ∧ SetAt m n bt 0 tcell ∧ SetAt m n bf 0 fixedpts ∧ StoreAt m n bw autos ∧
      autos.size ≤ 500 ∧ Writes S m [bt, bf] ∧ bt ≠ bf ∧ bt ≠ bw ∧
      /- v17 item 4: `bw` is live (the pointer comparison `bottom < top`,
      nautil.c:651, `cv_ptrRel`, needs it when `autos` is empty), and nonempty, and
      `bottom` and `top`, when both are uncommitted ambiguities over `bw`, are of one class
      (their comparison links the classes; the heap view needs them already linked). -/
      LiveObj m bw 1 ∧
      (∀ b₁ b₁' i j s s', args[2]? = some (.ptr (.amb b₁ bw i s)) →
        args[3]? = some (.ptr (.amb b₁' bw j s')) → m.ambRep i = m.ambRep j))
    (fun _ m _ M => SetAt M n bt 0 (longprune tcell fixedpts autos) ∧ ChangesOnly m M [bt, bf])

/-! ## WP2: refinement -/

/-- `refine` (m > 1) and `refine1` (m = 1) have the one statement: Hex's
`refine`. `bc` is the `count` scratch, `bn` and `bcode` the result cells. The
code written is `CLEANUP` of the long code, as Hex's `RefineSt.longcode`
holds it after `refine`: Hex's `refine` ends `longcode := cleanup (mash
longcode numcells)`, naugraph.c:327-328 (`MASH` then `*code = CLEANUP(longcode)`)
and 478-479 (settled). -/
def RefineSpec (f : String) (n inf : Nat) (ctx : Ctx n) (lab ptn : Array Nat) (active : VSet n) (level numcells : Nat)
    (bg bl bpt bn bc ba bcode : BlockId) (d : Dyns) : Prop :=
  ASpec S E I W uNaugraph (fd uNaugraph f) (fb uNaugraph f) n d
    (fun args m => AllTables S m ∧ ArgsAre m args [pb bg, pb bl, pb bpt, iv level, pb bn, pb bc, pb ba, pb bcode, iv (mw n), iv n] ∧
      n ≤ nMax ∧ (f = "refine1" → n ≤ 64) ∧ RowsAt m n bg 0 ctx.g ∧ NatsAt m bl 0 lab ∧ PtnAt m inf bpt 0 ptn ∧
      SetAt m n ba 0 active ∧ IntAt m bn 0 numcells ∧ LiveAt m bc (4 * n) 4 ∧ LiveAt m bcode 4 4 ∧
      level < inf ∧ inf ≤ n + 2 ∧ IsPerm n lab ∧ PtnClosed n ptn level ∧ Writes S m [bl, bpt, bn, bc, ba, bcode] ∧ [bl, bpt, bn, bc, ba, bcode].Nodup ∧ bg ∉ [bl, bpt, bn, bc, ba, bcode] ∧
      ∀ b ∈ [bg, bl, bpt, bn, bc, ba, bcode], b ∉ dynBlocks S n d)
    (fun _ m _ M => let rs := refine ctx level lab ptn active numcells
      NatsAt M bl 0 rs.lab ∧ PtnAt M inf bpt 0 rs.ptn ∧ SetAt M n ba 0 rs.active ∧ IntAt M bn 0 rs.numcells ∧
      IntAt M bcode 0 rs.longcode ∧ ChangesOnly m M (dynBlocks S n d ++ [bl, bpt, bn, bc, ba, bcode]))

/-- `doref` with no invariant (`invarproc` `NULL`, nautil.c:504): `refproc`
(`dispatch.refine`, `refine` or `refine1` by `m`) then the code; `*qinvar`
is 0 (nautil.c:542-543). -/
def DorefSpec (n inf : Nat) (ctx : Ctx n) (lab ptn : Array Nat) (active : VSet n) (level numcells : Nat)
    (bg bl bpt bn bq binv ba bcode bref : BlockId) (d : Dyns) : Prop :=
  ASpec S E I W uNautil (fd uNautil "doref") (fb uNautil "doref") n d
    (fun args m => AllTables S m ∧ (∃ mi ma ia : Int, ArgsAre m args [pb bg, pb bl, pb bpt, iv level, pb bn, pb bq, pb binv, pb ba,
        pb bcode, pb bref, .ptr (.addr 0), iv mi, iv ma, iv ia, iv 0, iv (mw n), iv n]) ∧ n ≤ nMax ∧
      RowsAt m n bg 0 ctx.g ∧ NatsAt m bl 0 lab ∧ PtnAt m inf bpt 0 ptn ∧
      SetAt m n ba 0 active ∧ IntAt m bn 0 numcells ∧ LiveAt m bq 4 4 ∧ LiveAt m binv (4 * n) 4 ∧
      LiveAt m bcode 4 4 ∧ level < inf ∧ inf ≤ n + 2 ∧ IsPerm n lab ∧ PtnClosed n ptn level ∧
      Writes S m [bl, bpt, bn, bq, binv, ba, bcode] ∧ [bl, bpt, bn, bq, binv, ba, bcode].Nodup ∧
      bg ∉ [bl, bpt, bn, bq, binv, ba, bcode] ∧ bref = S.blk uNaugraph (if n ≤ 64 then "refine1" else "refine") ∧
      ∀ b ∈ [bg, bl, bpt, bn, bq, binv, ba, bcode], b ∉ dynBlocks S n d)
    (fun _ m _ M => let rs := refine ctx level lab ptn active numcells
      NatsAt M bl 0 rs.lab ∧ PtnAt M inf bpt 0 rs.ptn ∧ SetAt M n ba 0 rs.active ∧ IntAt M bn 0 rs.numcells ∧
      IntAt M bcode 0 rs.longcode ∧ IntAt M bq 0 0 ∧ ChangesOnly m M (dynBlocks S n d ++ [bl, bpt, bn, bq, binv, ba, bcode]))

/-! ## WP3: naugraph.c -/

def CheapautomSpec (n inf : Nat) (ptn : Array Nat) (level : Nat) (bpt : BlockId) : Prop :=
  OSpec (L := L) E I W uNaugraph (fd uNaugraph "cheapautom") (fb uNaugraph "cheapautom")
    (fun args m => AllTables S m ∧ ArgsAre m args [pb bpt, iv level, iv 0, iv n] ∧ n ≤ nMax ∧ PtnAt m inf bpt 0 ptn ∧ level < inf ∧ inf ≤ n + 2 ∧
      PtnClosed n ptn level)
    (fun _ m r M => r = iv (ofBool (cheapautom ptn level n)) ∧ ChangesOnly m M [])

def BestcellSpec (n inf : Nat) (ctx : Ctx n) (lab ptn : Array Nat) (level : Nat) (bg bl bpt : BlockId) (d : Dyns) : Prop :=
  ASpec S E I W uNaugraph (fd uNaugraph "bestcell") (fb uNaugraph "bestcell") n d
    (fun args m => AllTables S m ∧ ArgsAre m args [pb bg, pb bl, pb bpt, iv level, iv 100, iv (mw n), iv n] ∧ n ≤ nMax ∧
      RowsAt m n bg 0 ctx.g ∧ NatsAt m bl 0 lab ∧ PtnAt m inf bpt 0 ptn ∧ level < inf ∧ inf ≤ n + 2 ∧ IsPerm n lab ∧
      PtnClosed n ptn level ∧ ∀ b ∈ [bg, bl, bpt], b ∉ dynBlocks S n d)
    (fun _ m r M => r = iv (bestcell ctx lab ptn level) ∧ ChangesOnly m M (dynBlocks S n d ++ []) ∧
      ChoicesUp m M)

def TargetcellSpec (n inf : Nat) (ctx : Ctx n) (lab ptn : Array Nat) (level : Nat) (hint : Int) (bg bl bpt : BlockId) (d : Dyns) :
    Prop :=
  ASpec S E I W uNaugraph (fd uNaugraph "targetcell") (fb uNaugraph "targetcell") n d
    (fun args m => AllTables S m ∧ ArgsAre m args [pb bg, pb bl, pb bpt, iv level, iv 100, iv 0, iv hint, iv (mw n), iv n] ∧ n ≤ nMax ∧
      RowsAt m n bg 0 ctx.g ∧ NatsAt m bl 0 lab ∧ PtnAt m inf bpt 0 ptn ∧ level < inf ∧ inf ≤ n + 2 ∧ -1 ≤ hint ∧ hint < n ∧
      IsPerm n lab ∧ PtnClosed n ptn level ∧ (∃ i, i < n ∧ ptn[i]! > level) ∧ ∀ b ∈ [bg, bl, bpt], b ∉ dynBlocks S n d)
    (fun _ m r M => r = iv (targetcell ctx lab ptn level 100 hint) ∧ ChangesOnly m M (dynBlocks S n d ++ []) ∧
      ChoicesUp m M)

/-- `maketargetcell` (nautil.c, but WP3's): the cell `targetcell` picks, as a
set, its size and its position. v17: the callee is `dispatch_graph`'s
`targetcell`, naugraph.c's (item 16; nautil.c's `targetcell` is only the
parameter's name); `lab` is none of the cells written, which are stored before
it is read (item 18); and the arrays it reads or writes are no scratch
array's, which the callee may reallocate (item 17). -/
def MaketargetcellSpec (n inf : Nat) (ctx : Ctx n) (lab ptn : Array Nat) (level : Nat) (hint : Int)
    (bg bl bpt bt bsz bpos btc : BlockId) (d : Dyns) : Prop :=
  ASpec S E I W uNautil (fd uNautil "maketargetcell") (fb uNautil "maketargetcell") n d
    (fun args m => AllTables S m ∧ ArgsAre m args [pb bg, pb bl, pb bpt, iv level, pb bt, pb bsz, pb bpos, iv 100, iv 0, iv hint, pb btc,
        iv (mw n), iv n] ∧ n ≤ nMax ∧ RowsAt m n bg 0 ctx.g ∧ NatsAt m bl 0 lab ∧ PtnAt m inf bpt 0 ptn ∧
      level < inf ∧ inf ≤ n + 2 ∧ -1 ≤ hint ∧ hint < n ∧ IsPerm n lab ∧ PtnClosed n ptn level ∧
      (∃ i, i < n ∧ ptn[i]! > level) ∧ LiveAt m bt (8 * TrackerTheorems.Graphs.words n) 8 ∧
      LiveAt m bsz 4 4 ∧ LiveAt m bpos 4 4 ∧ btc = S.blk uNaugraph "targetcell" ∧ Writes S m [bt, bsz, bpos] ∧
      [bl, bt, bsz, bpos].Nodup ∧ ∀ b ∈ [bg, bl, bpt, bt, bsz, bpos], b ∉ dynBlocks S n d)
    (fun _ m _ M => let cp := targetcell ctx lab ptn level 100 hint
      IntAt M bpos 0 cp ∧ IntAt M bsz 0 (cellEnd ptn level cp + 1 - cp) ∧ SetAt M n bt 0 (cellSet lab ptn level cp) ∧
      ChangesOnly m M (dynBlocks S n d ++ [bt, bsz, bpos]))

def IsautomSpec (n : Nat) (ctx : Ctx n) (perm : Array Nat) (bg bp : BlockId) : Prop :=
  OSpec (L := L) E I W uNaugraph (fd uNaugraph "isautom") (fb uNaugraph "isautom")
    (fun args m => AllTables S m ∧ ArgsAre m args [pb bg, pb bp, iv 0, iv (mw n), iv n] ∧ n ≤ nMax ∧ RowsAt m n bg 0 ctx.g ∧
      NatsAt m bp 0 perm ∧ IsPerm n perm)
    (fun _ m r M => r = iv (ofBool (isautom ctx perm)) ∧ ChangesOnly m M [])

/-- `testcanlab` and `updatecan` allocate naugraph.c's `workperm` (and
`testcanlab` its `workset`) on first use (v17 item 24: `1 ≤ n`, so the
`DYNALLOC1` of `n` makes its call). -/
def TestcanlabSpec (n : Nat) (ctx : Ctx n) (canong : Array (VSet n)) (lab : Array Nat) (bg bc bl bsr : BlockId) (d : Dyns) :
    Prop :=
  ASpec S E I W uNaugraph (fd uNaugraph "testcanlab") (fb uNaugraph "testcanlab") n d
    (fun args m => AllTables S m ∧ ArgsAre m args [pb bg, pb bc, pb bl, pb bsr, iv (mw n), iv n] ∧ 1 ≤ n ∧ n ≤ nMax ∧
      RowsAt m n bg 0 ctx.g ∧
      RowsAt m n bc 0 canong ∧ NatsAt m bl 0 lab ∧ IsPerm n lab ∧ LiveAt m bsr 4 4 ∧ Writes S m [bsr] ∧
      ∀ b ∈ [bg, bc, bl, bsr], b ∉ dynBlocks S n d)
    (fun _ m r M => r = iv (testcanlab ctx canong lab).1 ∧ IntAt M bsr 0 (testcanlab ctx canong lab).2 ∧
      ChangesOnly m M (dynBlocks S n d ++ [bsr]))

def UpdatecanSpec (n : Nat) (ctx : Ctx n) (canong : Array (VSet n)) (lab : Array Nat) (samerows : Nat)
    (bg bc bl : BlockId) (d : Dyns) : Prop :=
  ASpec S E I W uNaugraph (fd uNaugraph "updatecan") (fb uNaugraph "updatecan") n d
    (fun args m => AllTables S m ∧ ArgsAre m args [pb bg, pb bc, pb bl, iv samerows, iv (mw n), iv n] ∧ 1 ≤ n ∧ n ≤ nMax ∧
      RowsAt m n bg 0 ctx.g ∧
      RowsAt m n bc 0 canong ∧ NatsAt m bl 0 lab ∧ IsPerm n lab ∧ samerows ≤ n ∧ Writes S m [bc] ∧ bc ≠ bg ∧ bc ≠ bl ∧
      ∀ b ∈ [bg, bc, bl], b ∉ dynBlocks S n d)
    (fun _ m _ M => RowsAt M n bc 0 (updatecan ctx canong lab samerows) ∧ ChangesOnly m M (dynBlocks S n d ++ [bc]))

/-! ## WP1/WP3: the checks and the frees -/

/-- `NAUTYVERSIONID` (nauty.h:606, `HAVE_TLS` 0). -/
def nautyVersionId : Int := 29300

/-- `nautil_check(WORDSIZE, m, n, NAUTYVERSIONID)` (`f = "nautil_check"`, unit 1) and
`naugraph_check` (unit 2): with the arguments nauty passes, it returns no value, changing nothing. -/
def CheckSpec (u : Nat) (f : String) (n : Nat) : Prop :=
  OSpec (L := L) E I W u (fd u f) (fb u f)
    (fun args m => AllTables S m ∧ ArgsAre m args [iv 64, iv (mw n), iv n, iv nautyVersionId] ∧ 1 ≤ n ∧ n ≤ nMax)
    (fun _ m r M => r = .void ∧ ChangesOnly m M [] ∧ ChoicesUp m M)

/-- The scratch state with unit `u`'s arrays freed (`Dyns` tracks units 1 and 2 only). -/
def Dyns.clear (u : Nat) (d : Dyns) : Dyns :=
  if u = 1 then { d with nuWorkperm := none }
  else if u = 2 then { d with ngWorkperm := none, ngWorkset := none, ngBucket := none } else d

/-- `naugraph.c`'s `dnwork` (densenauty's workspace, `set`, `2 * 500 * m`
words), which `naugraph_freedyn` frees too; `Dyns` does not track it. -/
def dnworkBlocks (dw : Option (BlockId × Nat)) : List BlockId :=
  [S.blk uNaugraph "dnwork", S.blk uNaugraph "dnwork_sz"] ++ (dw.map (·.1)).toList

/-- **What `nauty_freedyn()` frees** (unit 0, ghost): the `tcnode` chain's
(node, `tcell`) pairs from `tcnode0.next` on (`ChainAt`, `Heap.tcells`), and
the states of `nautyDynTable`'s nine arrays, in its order. -/
structure NautyFree where
  tcs : List (BlockId × BlockId)
  arrs : List (Option (BlockId × Nat))

/-- Each of the nine arrays with its state. -/
def NautyFree.entries (z : NautyFree) : List ((String × String × Nat) × Option (BlockId × Nat)) :=
  nautyDynTable.zip z.arrs

/-- The nine arrays' pointer and size statics. -/
def nautyDynStatics {L : Linked} (S : NautyLink L) : List BlockId :=
  nautyDynTable.flatMap fun e => [S.blk uNauty e.1, S.blk uNauty e.2.1]

/-- The blocks `nauty_freedyn()` writes or frees: `tcnode0` (its `next`,
nauty.c:1245), `alloc_m` (1244), the chain's blocks (1238-1253), and each
array's statics and block. -/
def nautyFreeBlocks {L : Linked} (S : NautyLink L) (z : NautyFree) : List BlockId :=
  [S.blk uNauty "tcnode0", S.blk uNauty "alloc_m"] ++ chainBlocks z.tcs ++
    z.entries.flatMap fun e => [S.blk uNauty e.1.1, S.blk uNauty e.1.2.1] ++ (e.2.map (·.1)).toList

/-- The blocks unit `u`'s `freedyn` writes or frees besides `Dyns`'s: unit
2's `dnwork` (state `dw`), unit 0's `nautyFreeBlocks` (state `z`). -/
def freedynExtra {L : Linked} (S : NautyLink L) (u : Nat) (dw : Option (BlockId × Nat)) (z : NautyFree) :
    List BlockId :=
  if u = uNaugraph then dnworkBlocks S dw else if u = uNauty then nautyFreeBlocks S z else []

/-- `nautil_freedyn()` (unit 1), `naugraph_freedyn()` (unit 2) and
`nauty_freedyn()` (unit 0): `DYNFREE` each of the unit's arrays (free it if
allocated, null the pointer, zero the size); unit 2's include `dnwork`, in
state `dw`. v17: `dnwork`'s statics unshared (item 21) and its block apart
(item 22), as `DynsAt`'s entries; all of the blocks below `next` (item 7).
Unit 0 (`z`, `Dyns.clear 0 d = d`): first the chain walk (nauty.c:1236-1243,
`FREES(tcp->tcellptr); FREES(tcp);` for each node), each chain block a live
block of a `malloc` response in the trace at a non-null address (the
precondition of `free`, nauty.c's `FREES`; its trace part, `mallocLive`, and
`HeapNonEmpty` are discharged by lvcc's reachable-state invariant `HeapInv`,
OPEN), the chain's blocks, the nine
arrays' and the statics distinct, and apart from `Dyns`'s; then `alloc_m = 0`
and `tcnode0.next = NULL` (`tcnode0` a whole 16-byte `TCNODE`, `alloc_m` an
`int`: `StartStatics`'s `tcnode0Live` and `allocM`); then its nine `DYNFREE`s. -/
def FreedynSpec (u : Nat) (f : String) (n : Nat) (d : Dyns) (dw : Option (BlockId × Nat)) (z : NautyFree) : Prop :=
  OpenSpec L E I W u (fd u f) (fb u f)
    (fun log args m => AllTables S m ∧ ArgsAre m args [] ∧ DynsAt S m n d ∧
      (u = uNaugraph → DynAt m (S.blk uNaugraph "dnwork") (S.blk uNaugraph "dnwork_sz") 8 dw ∧
        (∀ b ∈ [S.blk uNaugraph "dnwork", S.blk uNaugraph "dnwork_sz"], ∀ blk, m.blocks b = some blk →
          blk.shared = false) ∧
        DynBlkApart S dw ∧ (dynBlocks S n d ++ dnworkBlocks S dw).Nodup) ∧
      (u = uNauty → ChainAt S m z.tcs ∧ z.arrs.length = nautyDynTable.length ∧
        (∀ e ∈ z.entries, DynAt m (S.blk uNauty e.1.1) (S.blk uNauty e.1.2.1) e.1.2.2 e.2) ∧
        (∀ b ∈ chainBlocks z.tcs, ∃ nb x, VCG.HeapLive m b nb x ∧ Libc.mallocLive log x = true ∧ x ≠ 0) ∧
        VCG.HeapNonEmpty m ∧ LiveAt m (S.blk uNauty "tcnode0") 16 8 ∧ LiveAt m (S.blk uNauty "alloc_m") 4 4 ∧
        (∀ b ∈ [S.blk uNauty "tcnode0", S.blk uNauty "alloc_m"] ++ nautyDynStatics S, ∀ blk, m.blocks b = some blk →
          blk.shared = false) ∧
        (dynBlocks S n d ++ nautyFreeBlocks S z).Nodup) ∧
      Writes S m (dynBlocks S n d ++ freedynExtra S u dw z) ∧
      ∀ b ∈ (dynBlocks S n d ++ freedynExtra S u dw z), b < m.next)
    (fun log _ m _ log' M => (∃ evs, log' = log ++ evs ∧ Quiet evs) ∧ DynsAt S M n (d.clear u) ∧
      Writes S M (dynBlocks S n (d.clear u)) ∧
      (u = uNaugraph → DynAt M (S.blk uNaugraph "dnwork") (S.blk uNaugraph "dnwork_sz") 8 none) ∧
      (u = uNauty → ChainAt S M [] ∧ IntAt M (S.blk uNauty "alloc_m") 0 0 ∧
        ∀ e ∈ z.entries, DynAt M (S.blk uNauty e.1.1) (S.blk uNauty e.1.2.1) e.1.2.2 none) ∧
      ChangesOnly m M (dynBlocks S n d ++ freedynExtra S u dw z))

/-! ## WP4: the search (nauty.c), on `NautyState` -/

/-- `firstpathnode0`/`othernode0` (`first`): Hex's `node first` with fuel
`fuel`, which does not run out (`≠ .fuel`), from a state with `SearchInv`.
The recursion's measure is `fuel` (Hex's `node` gives each child `fuel - 1`).
`tcnode_parent` is `parentNode H level`. The return value is the exit's level,
`needshortprune` its flag; the `tcnode` chain may grow (`H'`), and so may
what is written (`H'.dfn`, v7: `DefinedRet` holds on return, on the path
too, the first leaf being installed). v12: `H.dfn.mults`, the
`MULTIPLY`s run (693), stays at most `n - level`, and is 0 on the first
path's way down (State, *The group size*). The frame is
`nodeFrame H level`: the ancestors' `tcell`s are kept. -/
def NodeSpec (first : Bool) (n inf : Nat) (ctx : Ctx n) (st : Search n) (H : Heap) (level numcells fuel : Nat)
    (d : Dyns) : Prop :=
  ASpecD S E I W uNauty (fd uNauty (if first then "firstpathnode0" else "othernode0"))
      (fb uNauty (if first then "firstpathnode0" else "othernode0")) n d
    (fun args m => AllTables S m ∧
      ArgsAre m args [pb H.lab, pb H.ptn, iv level, iv numcells, .ptr (.blk (parentNode S H level) 0 .whole)] ∧
      n ≤ nMax ∧ inf = n + 2 ∧ 1 ≤ level ∧ level ≤ n ∧ level - 1 ≤ H.tcells.length ∧
      NautyState S m H inf ctx st ∧
      HeapApart S H ∧ DynApart S n d H ∧ IntAt m (S.blk uNauty "needshortprune") 0 0 ∧
      SearchInv first ctx level numcells fuel st ∧ DefinedInv first ctx level H.dfn st ∧
      H.dfn.mults + level ≤ n ∧ (first = true → H.dfn.mults = 0) ∧
      (node first ctx inf 100 fuel level numcells st).1 ≠ .fuel)
    (fun d' _ m r M => let res := node first ctx inf 100 fuel level numcells st
      ∃ H' : Heap, { H' with tcells := H.tcells, dfn := H.dfn } = H ∧ H.tcells <+: H'.tcells ∧
        DefinedRet ctx level H'.dfn res.2 ∧ H'.dfn.mults + level ≤ n ∧ NautyState S M H' inf ctx res.2 ∧
        HeapApart S H' ∧ DynApart S n d' H' ∧
        r = iv (exitLevel level res.1) ∧
        IntAt M (S.blk uNauty "needshortprune") 0 (match res.1 with | .unwind _ true => 1 | _ => 0) ∧
        ChangesOnly m M (dynBlocks S n d ++ nodeFrame H level ++ staticBlocks S))

/-- What 787 has written by `processnode`'s call (v7): `canoncode[level]`
when `comp_canon > 0` after the comparison (`chooseTarget` keeps `compCanon`,
so `st`'s is the comparison's). -/
def midDefined {n : Nat} (level : Nat) (d₀ : Defined) (st : Search n) : Defined :=
  if 0 < st.compCanon then d₀.canonWrite level else d₀

/-- What `processnode` writes (v7): a better leaf's `canoncode[level+1]` (1023). -/
def leafDefined (level : Nat) (leaf : Leaf) (d : Defined) : Defined :=
  match leaf with
  | .better _ => d.canonWrite (level + 1)
  | _ => d

/-- `processnode`, v5. It is called in the state `offMid` of an
off-path node's entry state `st₀` satisfying `SearchInv false`, at that
node's level, and the frame excludes the `tcnode` chain. v7: with
`DefinedInv false` at the entry, and the ghost after 787's write. -/
def ProcessnodeSpec (n inf : Nat) (ctx : Ctx n) (st : Search n) (H : Heap) (level numcells : Nat) (d : Dyns) :
    Prop :=
  ASpecD S E I W uNauty (fd uNauty "processnode") (fb uNauty "processnode") n d
    (fun args m => AllTables S m ∧ ArgsAre m args [pb H.lab, pb H.ptn, iv level, iv numcells] ∧ n ≤ nMax ∧ inf = n + 2 ∧
      NautyState S m H inf ctx st ∧ HeapApart S H ∧ DynApart S n d H ∧
      IntAt m (S.blk uNauty "needshortprune") 0 0 ∧
      ∃ nc₀ fuel st₀, ∃ d₀ : Defined, SearchInv false ctx level nc₀ fuel st₀ ∧ DefinedInv false ctx level d₀ st₀ ∧
        offMid ctx level nc₀ st₀ = (numcells, st) ∧ H.dfn = midDefined level d₀ st)
    (fun d' _ m r M => let c := classify ctx level numcells st; let e := leafExit c.1 level c.2
      NautyState S M { H with dfn := leafDefined level c.1 H.dfn } inf ctx e.2 ∧ DynApart S n d' H ∧ r = iv (exitLevel level e.1) ∧
      IntAt M (S.blk uNauty "needshortprune") 0 (match e.1 with | .unwind _ true => 1 | _ => 0) ∧
      ChangesOnly m M (dynBlocks S n d ++ heapCore H ++ staticBlocks S))

/-- `firstterminal`, v5: the five array sizes it relies on (the
copies over `n` and `level + 1` entries), and the frame without the chain.
v7: called after 594 and 616 at `level` on the first path, it writes
`Defined.leafAt level`. v12: no `MULTIPLY` has run (`H.dfn.mults = 0`). -/
def FirstterminalSpec (n inf : Nat) (ctx : Ctx n) (st : Search n) (H : Heap) (level : Nat) (d : Dyns) : Prop :=
  ASpecD S E I W uNauty (fd uNauty "firstterminal") (fb uNauty "firstterminal") n d
    (fun args m => AllTables S m ∧ ArgsAre m args [pb H.lab, iv level] ∧ n ≤ nMax ∧ inf = n + 2 ∧ level ≤ n ∧
      st.lab.size = n ∧ st.firstlab.size = n ∧ st.canonlab.size = n ∧ st.firstcode.size = n + 2 ∧
      st.canoncode.size = n + 2 ∧ n < st.firsttc.size ∧
      H.dfn.leaf = false ∧ H.dfn.firstcode = level + 1 ∧ H.dfn.firsttc = level + 1 ∧ H.dfn.mults = 0 ∧
      NautyState S m H inf ctx st ∧ HeapApart S H ∧ DynApart S n d H)
    (fun d' _ m _ M => NautyState S M { H with dfn := Defined.leafAt level } inf ctx (firstterminal level st) ∧ DynApart S n d' H ∧
      ChangesOnly m M (dynBlocks S n d ++ heapCore H ++ staticBlocks S))

/-- `recover`, v5: `ptn` has `n` entries, and the frame is `ptn`
and the statics. -/
def RecoverSpec (n inf : Nat) (ctx : Ctx n) (st : Search n) (H : Heap) (level : Nat) : Prop :=
  OSpec (L := L) E I W uNauty (fd uNauty "recover") (fb uNauty "recover")
    (fun args m => AllTables S m ∧ ArgsAre m args [pb H.ptn, iv level] ∧ n ≤ nMax ∧ inf = n + 2 ∧ level ≤ n ∧
      st.ptn.size = n ∧ NautyState S m H inf ctx st ∧ HeapApart S H)
    (fun _ m _ M => NautyState S M H inf ctx (Hex.GraphIso.Nauty.recover inf level st) ∧
      ChangesOnly m M (H.ptn :: staticBlocks S))

/-! ## WP5: the top. `DensenautySpec` is in `Spec/Start.lean`. -/

end LvccNautyProofs.Spec

/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.DenseBody
import LvccNautyProofs.C.NautyCallSpec
import TrackerTheorems.VCG.CallStmt
import TrackerTheorems.VCG.ReachStore
import VerifiedCCSpec.C.Libc.Library
import LvccNautyProofs.Top.StaticApart
import LvccNautyProofs.Top.NonVacuousFns
import LvccNautyProofs.C.DenseFrame
import TrackerTheorems.VCG.CallFrame

/-!
# densenauty's body (WP5, untrusted; scratch pin 0f1fbdea)

`denseBody`: densenauty's body (naugraph.c:651-678) from the parameters'
frame, with literal pointer slots, in `cheapBody`'s style. The block and
its three declarations go by `c_rule`. naugraph.c:655-667 is
`DenseBody.reach_head`. 673-677 is `reach_tail`: `DYNALLOC1`, the call
of `nauty()` (`reach_callGStmt` on `NautyCallSpec`), the frame after it,
and the store `options->digraph = digraph` (`reach_vcg_assignAt`). Then
the two blocks end, and the body falls off its end (`only_nullStop`).
The return gives `DensenautySpec`'s post: the quiet trace, `canonlab`,
`canong` and `errstatus`, and `ChangesOnly` of the write set.

Premises beyond `DensenautySpec`'s pre (`DPre`):

* `hfn`: `nauty`'s function block (`FnBlock`), which `CallOK` needs.
  `DensenautySpec`'s pre does not give it.
* `hnr`: `nauty` is not declared `noreturn` in the link. `NautyLink`
  does not pin `L.units`, so another unit could declare it so.
* `DPre.keptLt`: the static and constant blocks and `dispatch_graph` are
  below `next`. This holds at startup (`Top.kept_lt_next`), but
  `DensenautySpec`'s pre does not state it. The frame after the call
  needs it, to keep the slots apart from the statics `nauty()` writes.
* `hKc`: the protected blocks are constant ones (`IFits`).

The two rules this part needs that the pin does not have are named
premises, stated against `FrB true`:

* `Dynalloc1Rule`: `DYNALLOC1(set, dnwork, dnwork_sz, 2*500*m, "densenauty")`
  (naugraph.c:673) from `dnwork_sz = 0`. This is the exact statement
  `dnB.L673_8`. a9fd's DYNALLOC1 rule (PR3c) is to prove it. The
  continuation is given the success path. The `alloc_error` path (malloc
  returns `NULL`) is the rule's to discharge (`W`'s stop at the exit).
  Its continuation also gets the frame's entry memory's step,
  `∃ cs, CallFrame m₀ m₁ (dnworkBlocks NL none) cs`. This is pending a9fd.

`CallFrameRule`, the frame after a call whose callee keeps `KeepsOn`
(`NautyCallSpec`'s `frame`), is lvcc's `FrB.overwrite_keepOn`
(TrackerTheorems/VCG/CallFrame.lean) with `Spec.CallFrame` for `KeepsOn`;
the two are equal field for field (`callFrame_of_keepsOn`,
`keepsOn_of_callFrame`), and `callFrameRule` proves it.

v16's `ChangesOnly` (a full `CallFrame`) is carried along the frame's entry
memories (`DenseFrame`):
* from `ChangesOnly.refl` at entry;
* through `reach_head`'s observations (`Moves`);
* through each rule's `CallFrame` step (`cf_trans`);
* through the store to `options` (`sco_setMem`);
* to the return's `KeepsH` (`sco_keepsH`).

`CallFrameRule`'s `Mem.Fresh` premise is that `ChangesOnly`'s `fresh`.
-/

namespace LvccNautyProofs.C.DenseTop
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run TrackerTheorems.NautyCanonIO LvccNautyProofs LvccNautyProofs.Spec
  LvccNautyProofs.C.DenseBody LvccNautyProofs.C.NautyCall
open Hex.GraphIso.Nauty (VSet run rowsOf)

variable {L : Linked} (NL : NautyLink L) (E : EnvSpec) (I W : State × List Event → Prop) (K : BlockId → Prop)

/-- **`DYNALLOC1(set, dnwork, dnwork_sz, 2*500*m, "densenauty")`**
(naugraph.c:673, `dnB.L673_8`), from `dnwork_sz = 0` and `dnwork`'s
cells unshared and writable, in a frame whose `m` slot holds
`words n`. Every execution reaches the continuation, which gets these:
* a frame over some `m₁` that agrees with `m₀` except at the two statics;
* the memory unchanged below `M.next` except at the two statics;
* `dnwork` pointing to a fresh heap block `bw` with room for
  `1000 * words n` words (`DynAt`), writable;
* the two statics still unshared and writable;
* the trace grown by `Quiet` events.

The constant blocks `K` are live and nonempty at the call memory (R2,
WP3's `Dynalloc1At`; lvcc's `grow_reach` (VCG/Examples/Dynalloc.lean) asks it, and `FrB` does not give it).

The case where `malloc` fails (`alloc_error`) is the rule's to discharge,
not the continuation's. -/
def Dynalloc1Rule : Prop :=
  ∀ {Q : State × List Event → Prop} {log : List Event} {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem}
    {kk : Cont} {stk : List Frame} (p : Nat → SrcPos) {n : Nat} {bm : BlockId},
    VCG.IKeep I K → FrB true L m₀ A Sc M → Internal stk → A.unit = uNaugraph →
    look Sc "m" = some ⟨"m", bm, .int 4 true 4, .int (mw n)⟩ → 1 ≤ n → n ≤ nMax →
    ULongAt M (dnwSzB NL) 0 0 →
    (∀ b ∈ [dnwB NL, dnwSzB NL], b < m₀.next ∧ WritableAt M b ∧ ∀ blk, M.blocks b = some blk → blk.shared = false) →
    (∀ b, K b → b < m₀.next) →
    (∀ b blk, K b → M.blocks b = some blk → blk.alive = true ∧ 0 < blk.size) →
    I (.stmt (dnB.L673_8 p) kk A stk M, log) →
    (∀ (m₁ M' : Mem) (log' : List Event) (bw : BlockId), FrB true L m₁ A Sc M' → (∀ b, K b → b < m₁.next) →
      m₁.next = m₀.next → (∀ b, b ≠ dnwB NL → b ≠ dnwSzB NL → m₁.blocks b = m₀.blocks b) →
      (∃ cs, LvccNautyProofs.Spec.CallFrame m₀ m₁ (dnworkBlocks NL none) cs) →
      M.next ≤ M'.next → (∀ b, b < M.next → b ≠ dnwB NL → b ≠ dnwSzB NL → M'.blocks b = M.blocks b) →
      M.next ≤ bw → VCG.HeapBlock M' bw → WritableAt M' bw →
      DynAt M' (dnwB NL) (dnwSzB NL) 8 (some (bw, 1000 * TrackerTheorems.Graphs.words n)) →
      (∀ b ∈ [dnwB NL, dnwSzB NL], WritableAt M' b ∧ ∀ blk, M'.blocks b = some blk → blk.shared = false) →
      (∃ evs, log' = log ++ evs ∧ Quiet evs) →
      I (.stmt .null kk A stk M', log') → Reach (openLTS L E) I W Q (.stmt .null kk A stk M', log')) →
    Reach (openLTS L E) I W Q (.stmt (dnB.L673_8 p) kk A stk M, log)

/-- **The frame after a call that keeps `KeepsOn`**: lvcc's
`FrB.overwrite_keepOn` (TrackerTheorems/VCG/CallFrame.lean), with
`KeepsOn` as `Spec.CallFrame` (`callFrameRule`). The frame's memory moves to the callee's
return memory `M'`. Its entry memory moves by the same `KeepsOn`. No slot of
the frame is among the written blocks. -/
def CallFrameRule : Prop :=
  ∀ {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}, FrB true L m₀ A S M →
    ∀ {M' : Mem} {bs : List BlockId} {cs : List PlaceCon},
    LvccNautyProofs.Spec.CallFrame M M' bs cs → (∀ s ∈ flat S, s.b ∉ bs) → MemOK M' → Mem.Fresh m₀ →
    ∃ m₁ : Mem, m₁.next = m₀.next ∧ (∀ b, b ∉ bs → m₁.blocks b = m₀.blocks b) ∧
      LvccNautyProofs.Spec.CallFrame m₀ m₁ bs cs ∧ FrB true L m₁ A S M'

/-- `Spec.CallFrame` is lvcc's `KeepsOn`, field for field. -/
theorem callFrame_of_keepsOn {m M : Mem} {bs : List BlockId} {cs : List PlaceCon} (h : KeepsOn m M bs cs) :
    LvccNautyProofs.Spec.CallFrame m M bs cs :=
  ⟨h.next_le, h.old, h.shape, h.dead, h.priv, h.fresh, h.clock_le, h.ambNext_le, h.choice, h.rep,
    h.choiceKept, h.cons, h.rest⟩

/-- lvcc's `KeepsOn` is `Spec.CallFrame`, field for field. -/
theorem keepsOn_of_callFrame {m M : Mem} {bs : List BlockId} {cs : List PlaceCon}
    (h : LvccNautyProofs.Spec.CallFrame m M bs cs) : KeepsOn m M bs cs :=
  ⟨h.next_le, h.old, h.shape, h.dead, h.priv, h.fresh, h.clock_le, h.ambNext_le, h.choice, h.rep,
    h.choiceKept, h.cons, h.rest⟩

/-- **`CallFrameRule` holds**: lvcc's `FrB.overwrite_keepOn` through the bridge. -/
theorem callFrameRule : CallFrameRule (L := L) := by
  intro m₀ A S M hF M' bs cs hC hd hok hf
  obtain ⟨m₁, h1, h2, h3, h4⟩ := hF.overwrite_keepOn (keepsOn_of_callFrame hC) hd hok hf
  exact ⟨m₁, h1, h2, callFrame_of_keepsOn h3, h4⟩

variable {NL E I W K}

variable (NL) in
/-- The static, constant and `dispatch_graph` blocks (`Top.keptBlocks`). -/
def keptB : List BlockId := staticBlocks NL ++ constBlocks NL ++ [NL.blk uNaugraph "dispatch_graph"]

variable (NL) in
/-- **densenauty's precondition at its entry memory**, as the tail uses it:
`DensenautySpec`'s conjuncts (but `ArgsAre`), with `MemOK` (`OpenSpec`'s)
and `keptLt`: every static, constant and `dispatch_graph` block is below
`next`. `keptLt` is not in `DensenautySpec`; at startup it is
`Top.kept_lt_next` (`InitMem`, for `Top.keptBlocks`, which is `keptB`), and the blocks are never freed. -/
structure DPre (n : Nat) (G : TrackerTheorems.Graphs.Graph n) (bg bl bpt bo bopt bst bh : BlockId) (m : Mem) :
    Prop where
  ok : MemOK m
  tables : AllTables NL m
  n1 : 1 ≤ n
  nMax : n ≤ nMax
  rows : ∀ i : Fin n, WordsAt m bg (8 * TrackerTheorems.Graphs.words n * i.val) (row G i)
  statics : StartStatics NL m n
  apart : ArgsApart NL [bg, bl, bpt, bo, bopt, bst, bh]
  opts : CanonOpts NL m bopt
  lab : LiveAt m bl (4 * n) 4
  ptn : LiveAt m bpt (4 * n) 4
  orbits : LiveAt m bo (4 * n) 4
  stats : LiveAt m bst 88 8
  canong : LiveAt m bh (8 * TrackerTheorems.Graphs.words n * n) 8
  writes : Writes NL m [bl, bpt, bo, bopt, bst, bh]
  statsUnshared : ∀ blk, m.blocks bst = some blk → blk.shared = false
  keptLt : ∀ b ∈ keptB NL, b < m.next

theorem lt_of_blocks {m : Mem} (hok : MemOK m) {b : BlockId} {blk : Block} (h : m.blocks b = some blk) :
    b < m.next := Nat.lt_of_not_le fun hle => by rw [hok.fresh b hle] at h; cases h

theorem LiveAt.lt {m : Mem} (hok : MemOK m) {b : BlockId} {sz al : Nat} (h : LiveAt m b sz al) : b < m.next := by
  obtain ⟨blk, hb, -⟩ := h; exact lt_of_blocks hok hb

theorem dnw_static : dnwB NL ∈ staticBlocks NL := by simp [staticBlocks, dnwB, uNaugraph]
theorem dnwSz_static : dnwSzB NL ∈ staticBlocks NL := by simp [staticBlocks, dnwSzB, uNaugraph]
theorem dyn_static (n : Nat) : ∀ b ∈ dynBlocks NL n Dyns.none, b ∈ staticBlocks NL := by
  intro b hb; simp [dynBlocks, dynTable, Dyns.none] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [staticBlocks]

/-- Unit `i` of nauty.c and of naugraph.c with unit `i` of the other (their
composite tables agree on the first 42 entries). -/
def pairsN : List (Nat × Nat) := (List.range 42).map fun i => (i, i)

theorem argsOK_of_compatB {T : Target} {exc var : Bool} {u₁ u₂ : Nat} {prs : List (Nat × Nat)} :
    ∀ {as ps : List LeanCFrontend.Ast.CType} {vs : List Val},
      (as.length == ps.length && (as.zip ps).all fun x => Libc.compatB L u₁ u₂ prs x.1 x.2) = true →
      ps.length = vs.length → ArgsOK T (L.CompatTy u₁ u₂) exc var as ps vs
  | [], [], [], _, _ => .nil
  | a :: as, p :: ps, v :: vs, h, hl => by
    simp only [List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h hl
    exact .cons (.inl (Libc.compatB_sound h.2.1))
      (argsOK_of_compatB (by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨by omega, h.2.2⟩) (by omega))
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _, [], _ :: _, _, hl => by simp at hl
  | _, _ :: _, [], _, hl => by simp at hl

theorem fits4 {x : Int} (h1 : -2147483648 ≤ x) (h2 : x < 2147483648) : Fits true 4 x := by
  simp only [Fits, ite_true]
  have h31 : (2 : Int) ^ (8 * 4 - 1) = 2147483648 := rfl
  rw [h31]; exact ⟨h1, h2⟩

/-- unit 2 resolves `nauty` to unit 0's block. -/
theorem resolve_nauty : L.resolve uNaugraph "nauty" = some (NL.blk uNauty "nauty") := by
  have h2 : L.resolve uNaugraph "nauty" = some (NL.blk uNaugraph "nauty") :=
    NL.resolves _ _ _ rfl (.inl (by decide +kernel))
  have h0 : L.resolve uNauty "nauty" = some (NL.blk uNauty "nauty") :=
    NL.resolves _ _ _ rfl (.inr (.inr (by decide +kernel)))
  rw [h2, NL.ext uNaugraph uNauty "nauty" _ _ rfl rfl h2 h0 (by decide +kernel) (by decide +kernel)]

theorem liveAt_of_blocks {m m' : Mem} {b : BlockId} (he : m'.blocks b = m.blocks b) {sz al : Nat}
    (h : LiveAt m b sz al) : LiveAt m' b sz al := by
  obtain ⟨blk, h1, h2⟩ := h; exact ⟨blk, he.trans h1, h2⟩

theorem cellsAt_of_blocks {m m' : Mem} {b : BlockId} (he : m'.blocks b = m.blocks b) {off w : Nat} {sg : Bool}
    {cs : List Int} (h : CellsAt m b off w sg cs) : CellsAt m' b off w sg cs := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨liveAt_of_blocks he h1, fun i hi => ?_⟩
  have := h2 i hi; unfold cellValAt at this ⊢; rw [he]; exact this

theorem writableAt_of_blocks {m m' : Mem} {b : BlockId} (he : m'.blocks b = m.blocks b)
    (h : WritableAt m b) : WritableAt m' b := fun blk hb => h blk (he ▸ hb)

section transfer
variable {m m' : Mem} {b : BlockId} (he : m'.blocks b = m.blocks b)
include he

theorem cellValAt_of_blocks (off w : Nat) (sg : Bool) (al : Nat) : cellValAt m' b off w sg al = cellValAt m b off w sg al := by
  unfold cellValAt; rw [he]

theorem ptrAt_of_blocks {off : Nat} {q : Ptr} (h : PtrAt m b off q) : PtrAt m' b off q := by
  unfold PtrAt ptrCellAt at *; rw [he]; exact h

theorem nullAt_of_blocks {off : Nat} (h : NullAt m b off) : NullAt m' b off :=
  h.elim (fun h => .inl (ptrAt_of_blocks he h)) (fun h => .inr (cellsAt_of_blocks he h))

theorem liveObj_of_blocks {sz : Nat} (h : LiveObj m b sz) : LiveObj m' b sz := by
  obtain ⟨blk, h1, h2⟩ := h; exact ⟨blk, he.trans h1, h2⟩

theorem canonOpts_of_blocks (h : CanonOpts NL m b) : CanonOpts NL m' b := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := h
  exact ⟨liveAt_of_blocks he h0, cellsAt_of_blocks he h1, cellsAt_of_blocks he h2, cellsAt_of_blocks he h3,
    cellsAt_of_blocks he h4, cellsAt_of_blocks he h5, cellsAt_of_blocks he h6, cellsAt_of_blocks he h7,
    nullAt_of_blocks he h8, nullAt_of_blocks he h9, nullAt_of_blocks he h10, nullAt_of_blocks he h11,
    nullAt_of_blocks he h12, nullAt_of_blocks he h13, nullAt_of_blocks he h14, cellsAt_of_blocks he h15,
    cellsAt_of_blocks he h16, cellsAt_of_blocks he h17, cellsAt_of_blocks he h18, ptrAt_of_blocks he h19,
    cellsAt_of_blocks he h20, nullAt_of_blocks he h21⟩

theorem bitTab_of_blocks (h : BitTab m b) : BitTab m' b :=
  ⟨liveObj_of_blocks he h.1, fun i hi => by rw [cellValAt_of_blocks he]; exact h.2 i hi⟩

theorem countTab_of_blocks (h : CountTab m b) : CountTab m' b :=
  ⟨liveObj_of_blocks he h.1, fun i hi => by rw [cellValAt_of_blocks he]; exact h.2 i hi⟩

theorem natsAt_of_blocks {off : Nat} {a : Array Nat} (h : NatsAt m b off a) : NatsAt m' b off a := by
  obtain ⟨cs, h1, h2⟩ := h; exact ⟨cs, cellsAt_of_blocks he h1, h2⟩

theorem rowsAt_of_blocks {n off : Nat} {g : Array (VSet n)} (h : RowsAt m n b off g) : RowsAt m' n b off g :=
  ⟨h.1, fun i hi => by obtain ⟨ws, h1, h2⟩ := h.2 i hi; exact ⟨ws, cellsAt_of_blocks he h1, h2⟩⟩

end transfer

/-- `AllTables` moves to a memory with the same blocks below `next` except
at statics (v17: the constant blocks' liveness, item 23, and the function
blocks, item 1, none a static). -/
theorem allTables_of_blocks {m m' : Mem} (hok : MemOK m)
    (hs : ∀ b, b < m.next → b ∉ staticBlocks NL → m'.blocks b = m.blocks b)
    (hn : m.next ≤ m'.next) (h : AllTables NL m) : AllTables NL m' := by
  have he : ∀ b ∈ constBlocks NL, m'.blocks b = m.blocks b := fun b hb =>
    hs b (h.2.1 b hb) fun h' => Top.staticBlocks_not_const NL b h' hb
  have hu : ∀ u, u < 3 → ∀ x ∈ ["bit", "leftbit", "bytecount"], NL.blk u x ∈ constBlocks NL := fun u hu x hx => by
    unfold constBlocks
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨u, List.mem_range.2 hu, List.mem_map.2 ⟨x, hx, rfl⟩⟩)
  refine ⟨fun u hu' => ⟨bitTab_of_blocks (he _ (hu u hu' _ (by simp))) (h.1 u hu').1,
    (h.1 u hu').2.1.of_blocks (he _ (hu u hu' _ (by simp))),
    countTab_of_blocks (he _ (hu u hu' _ (by simp))) (h.1 u hu').2.2⟩,
    fun b hb => Nat.lt_of_lt_of_le (h.2.1 b hb) hn, fun b hb => by rw [he b hb]; exact h.2.2.1 b hb,
    fun u p f hp hf => ?_⟩
  obtain ⟨blk, h1, h2, h3⟩ := h.2.2.2 u p f hp hf
  have hnk := Top.fn_not_kept NL (Top.mem_fnPairs hp hf)
  exact ⟨blk, by
    rw [hs _ (lt_of_blocks hok h1) fun h' => hnk (List.mem_append_left _ (List.mem_append_left _ h'))]
    exact h1, h2, h3⟩

theorem passable_of_ptrTo {m : Mem} {q : Ptr} {b : BlockId} {off : Nat} (h : Spec.PtrTo m q b off)
    (ha : m.isAlive b) : Passable m (.ptr q) := by
  obtain ⟨blk, hb, hal⟩ := ha
  rcases h with h | ⟨-, b₁, i, -, rfl, hc⟩
  · simp only [Passable, h, Mem.LivePtr]; exact ⟨blk, hb, hal⟩
  · simp only [Passable, Mem.norm, hc, Mem.aliveB, hb, hal, ite_true]
    by_cases h1 : (Mem.aliveB m b₁) = true
    · simp only [Mem.aliveB] at h1; simp only [h1, ite_true, Mem.LivePtr]; exact ⟨blk, hb, hal⟩
    · simp only [Mem.aliveB] at h1; simp only [h1, Mem.LivePtr]; exact ⟨blk, hb, hal⟩

theorem blk_ne {u x u' x' : _} (h1 : (Top.symOfB u x).isSome) (h2 : (Top.symOfB u' x').isSome)
    (hne : Top.symOfB u x ≠ Top.symOfB u' x') : NL.blk u x ≠ NL.blk u' x' := fun e =>
  hne (by rw [← Top.syms_blk NL h1, ← Top.syms_blk NL h2, e])

theorem dyn_ne (n : Nat) : ∀ x ∈ dynBlocks NL n Dyns.none, x ≠ dnwB NL ∧ x ≠ dnwSzB NL := by
  intro x hx; simp [dynBlocks, dynTable, Dyns.none] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨blk_ne (by decide +kernel) (by decide +kernel) (by decide +kernel),
      blk_ne (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- The blocks of the call's arguments are below the entry `next`, apart
from the statics (so from `dnwork`'s two cells). -/
theorem DPre.args_lt {n : Nat} {G : TrackerTheorems.Graphs.Graph n} {bg bl bpt bo bopt bst bh : BlockId} {m₀ : Mem}
    (hD : DPre NL n G bg bl bpt bo bopt bst bh m₀) :
    ∀ x ∈ [bg, bl, bpt, bo, bopt, bst, bh], x < m₀.next ∧ x ≠ dnwB NL ∧ x ≠ dnwSzB NL := by
  intro x hx
  have hns : x ∉ staticBlocks NL := (hD.apart.2 x hx).1
  refine ⟨?_, fun e => hns (e ▸ dnw_static), fun e => hns (e ▸ dnwSz_static)⟩
  have hok := hD.ok
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := (hD.rows ⟨0, by have := hD.n1; omega⟩).1; exact LiveAt.lt hok this
  · exact LiveAt.lt hok hD.lab
  · exact LiveAt.lt hok hD.ptn
  · exact LiveAt.lt hok hD.orbits
  · exact LiveAt.lt hok hD.opts.1
  · exact LiveAt.lt hok hD.stats
  · exact LiveAt.lt hok hD.canong

/-- **`nauty()`'s precondition at the call** (naugraph.c:676), from
densenauty's at its entry memory `m₀`: the call's memory agrees with `m₀`
below `m₀.next` except at `dnwork`'s two cells, and `dnwork` holds the
fresh workspace `bw`. -/
theorem callPre {n : Nat} {G : TrackerTheorems.Graphs.Graph n} {bg bl bpt bo bopt bst bh : BlockId} {m₀ M₂ : Mem}
    (hD : DPre NL n G bg bl bpt bo bopt bst bh m₀)
    (hagree : ∀ x, x < m₀.next → x ≠ dnwB NL → x ≠ dnwSzB NL → M₂.blocks x = m₀.blocks x)
    (hnext : m₀.next ≤ M₂.next) {bw : BlockId} {q : Ptr} (hbw : m₀.next ≤ bw)
    (hDA : DynAt M₂ (dnwB NL) (dnwSzB NL) 8 (some (bw, 1000 * TrackerTheorems.Graphs.words n)))
    (hq : Spec.PtrTo M₂ q bw 0) (hWB : WritableAt M₂ bw)
    (hdw : ∀ b ∈ [dnwB NL, dnwSzB NL], WritableAt M₂ b ∧ ∀ blk, M₂.blocks b = some blk → blk.shared = false) :
    AllTables NL M₂ ∧ NautyPre NL n G bg bl bpt bo bopt bst bh bw
      [pb bg, pb bl, pb bpt, .ptr (.addr 0), pb bo, pb bopt, pb bst, .ptr q, iv (1000 * mw n), iv (mw n), iv n, pb bh]
      M₂ ∧ DynsAt NL M₂ n Dyns.none ∧ DynsReady n Dyns.none ∧ Writes NL M₂ (dynBlocks NL n Dyns.none) ∧
      (∀ b ∈ dynBlocks NL n Dyns.none, b < M₂.next) ∧ (∀ b ∈ staticBlocks NL, b < M₂.next) := by
  have hA := hD.args_lt
  have hkept : ∀ x ∈ keptB NL, x ≠ dnwB NL → x ≠ dnwSzB NL → M₂.blocks x = m₀.blocks x := fun x hx h1 h2 =>
    hagree x (hD.keptLt x hx) h1 h2
  have hconst : ∀ x ∈ constBlocks NL, M₂.blocks x = m₀.blocks x := fun x hx => by
    have hnc : ∀ y ∈ staticBlocks NL, y ∉ constBlocks NL := Top.staticBlocks_not_const NL
    exact hkept x (List.mem_append_left _ (List.mem_append_right _ hx))
      (fun e => hnc _ dnw_static (e ▸ hx)) (fun e => hnc _ dnwSz_static (e ▸ hx))
  have hstat : ∀ x ∈ staticBlocks NL, x ≠ dnwB NL → x ≠ dnwSzB NL → M₂.blocks x = m₀.blocks x := fun x hx =>
    hkept x (List.mem_append_left _ (List.mem_append_left _ hx))
  have harg : ∀ x ∈ [bg, bl, bpt, bo, bopt, bst, bh], M₂.blocks x = m₀.blocks x := fun x hx =>
    hagree x (hA x hx).1 (hA x hx).2.1 (hA x hx).2.2
  have hbwk : ∀ x ∈ keptB NL, x ≠ bw := fun x hx e =>
    absurd (e ▸ hD.keptLt x hx) (Nat.not_lt.2 hbw)
  refine ⟨allTables_of_blocks hD.ok (fun x hx hns => hagree x hx (fun e => hns (e ▸ dnw_static))
    (fun e => hns (e ▸ dnwSz_static))) hnext hD.tables, ?_, ?_, ?_, ?_,
    fun x hx => Nat.lt_of_lt_of_le (hD.keptLt x (List.mem_append_left _ (List.mem_append_left _ (dyn_static n x hx))))
      hnext, fun x hx => Nat.lt_of_lt_of_le (hD.keptLt x (List.mem_append_left _ (List.mem_append_left _ hx))) hnext⟩
  · have hpt : ∀ x : BlockId, Spec.PtrTo M₂ (.blk x 0 .whole) x 0 := fun x => .inl rfl
    refine ⟨⟨⟨_, rfl, hpt _⟩, ⟨_, rfl, hpt _⟩, ⟨_, rfl, hpt _⟩, rfl, ⟨_, rfl, hpt _⟩, ⟨_, rfl, hpt _⟩,
      ⟨_, rfl, hpt _⟩, ⟨q, rfl, hq⟩, rfl, rfl, rfl, ⟨_, rfl, hpt _⟩, trivial⟩, rfl, rfl, hD.n1, hD.nMax,
      fun i => cellsAt_of_blocks (harg bg (by simp)) (hD.rows i), ⟨m₀, hD.statics, fun x hx h1 h2 => ?_⟩,
      hDA, fun x hx => (hdw x hx).2, fun x hx => (hdw x hx).1, ?_, canonOpts_of_blocks (harg bopt (by simp)) hD.opts,
      liveAt_of_blocks (harg bl (by simp)) hD.lab, liveAt_of_blocks (harg bpt (by simp)) hD.ptn,
      liveAt_of_blocks (harg bo (by simp)) hD.orbits, liveAt_of_blocks (harg bst (by simp)) hD.stats,
      liveAt_of_blocks (harg bh (by simp)) hD.canong, hDA.2.2.2.1, ?_,
      fun blk hb => hD.statsUnshared blk (by rw [← harg bst (by simp)]; exact hb)⟩
    · refine hagree x (hD.keptLt x ?_) h1 h2
      simp only [startBlocks, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact List.mem_append_left _ (List.mem_append_right _ (by simp [constBlocks]))
      · exact List.mem_append_right _ (by simp)
      · exact List.mem_append_left _ (List.mem_append_left _ hx)
    · have hbwA : ∀ x ∈ [bg, bl, bpt, bo, bopt, bst, bh], x ≠ bw := fun x hx e =>
        absurd (e ▸ (hA x hx).1) (Nat.not_lt.2 hbw)
      refine ⟨?_, fun x hx => ?_⟩
      · have h7 := hD.apart.1
        have : [bg, bl, bpt, bo, bopt, bst, bh, bw] = [bg, bl, bpt, bo, bopt, bst, bh] ++ [bw] := rfl
        rw [this, List.nodup_append]
        exact ⟨h7, by simp, fun a ha b hb => by
          simp only [List.mem_singleton] at hb; subst hb; exact hbwA a ha⟩
      · rcases List.mem_append.1 (show x ∈ [bg, bl, bpt, bo, bopt, bst, bh] ++ [bw] from hx) with hx | hx
        · exact hD.apart.2 x hx
        · simp only [List.mem_singleton] at hx; subst hx
          refine ⟨fun h => hbwk _ (List.mem_append_left _ (List.mem_append_left _ h)) rfl,
            fun h => hbwk _ (List.mem_append_left _ (List.mem_append_right _ h)) rfl,
            fun h => hbwk _ (List.mem_append_right _ (by simp)) h.symm,
            fun h => hbwk _ (List.mem_append_left _ (List.mem_append_left _ (dyn_static 0 _ h))) rfl⟩
    · intro x hx
      rcases List.mem_append.1 (show x ∈ [bl, bpt, bo, bst, bh] ++ [bw] from hx) with hx | hx
      · have hx' : x ∈ [bl, bpt, bo, bopt, bst, bh] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with h | h | h | h | h <;> simp [h]
        obtain ⟨h1, h2⟩ := hD.writes x hx'
        have hx'' : x ∈ [bg, bl, bpt, bo, bopt, bst, bh] := List.mem_cons_of_mem _ hx'
        exact ⟨writableAt_of_blocks (harg x hx'') h1, h2⟩
      · simp only [List.mem_singleton] at hx; subst hx
        exact ⟨hWB, fun h => hbwk _ (List.mem_append_left _ (List.mem_append_right _ h)) rfl⟩
  · refine ⟨fun e he => ?_, hD.statics.dyns.2⟩
    have hk : ∀ x ∈ dynBlocks NL n Dyns.none, M₂.blocks x = m₀.blocks x := fun x hx =>
      hstat x (dyn_static n x hx) (dyn_ne n x hx).1 (dyn_ne n x hx).2
    have h := hD.statics.dyns.1 e he
    have hp : NL.blk e.1 e.2.1 ∈ dynBlocks NL n Dyns.none := by
      simp only [dynBlocks, List.mem_flatMap]
      exact ⟨e, he, by simp⟩
    have hsz : NL.blk e.1 e.2.2.1 ∈ dynBlocks NL n Dyns.none := by
      simp only [dynBlocks, List.mem_flatMap]
      exact ⟨e, he, by simp⟩
    have hn : e.2.2.2.2.2 = none := by
      simp only [dynTable, Dyns.none, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> rfl
    obtain ⟨h1, h2, h3⟩ := h
    unfold DynAt at h1 ⊢; rw [hn] at h1 ⊢
    refine ⟨⟨cellsAt_of_blocks (hk _ hsz) h1.1, nullAt_of_blocks (hk _ hp) h1.2⟩, fun b hb blk hg => ?_, by rw [hn] at h3; exact h3⟩
    have hb' : b ∈ dynBlocks NL n Dyns.none := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hp
      · exact hsz
    exact h2 b hb blk (by rw [← hk b hb']; exact hg)
  · intro e he b' cap h; simp [dynTable, Dyns.none] at he; rcases he with rfl | rfl | rfl | rfl <;> simp at h
  · intro x hx
    have hs := dyn_static n x hx
    exact ⟨writableAt_of_blocks (hstat x hs (dyn_ne n x hx).1 (dyn_ne n x hx).2) (hD.statics.writable x hs),
      Top.staticBlocks_not_const NL x hs⟩

/-- A block a cell is read from is live and nonempty. -/
theorem live_of_cell {m : Mem} {b : BlockId} {off w al : Nat} {s : Bool} {v : Int}
    (h : cellValAt m b off w s al = some v) : ∀ blk, m.blocks b = some blk → blk.alive = true ∧ 0 < blk.size := by
  obtain ⟨blk', -, hb', hr, -⟩ := cellValAt_some h
  intro blk hb; rw [hb'] at hb; cases hb
  exact ⟨hr.2.1, by have := hr.2.2.2.1; have := hr.1; omega⟩

/-- **The constant blocks are live and nonempty** at densenauty's entry
(`AllTables`, v17 item 23). -/
theorem const_live {n : Nat} {G : TrackerTheorems.Graphs.Graph n} {bg bl bpt bo bopt bst bh : BlockId} {m : Mem}
    (hD : DPre NL n G bg bl bpt bo bopt bst bh m) :
    ∀ b ∈ constBlocks NL, ∀ blk, m.blocks b = some blk → blk.alive = true ∧ 0 < blk.size := by
  intro b hb blk hg
  obtain ⟨blk', hg', ha, hs⟩ := hD.tables.2.2.1 b hb
  rw [hg'] at hg; cases hg
  exact ⟨ha, hs⟩

theorem reach_tail {n : Nat} {bg bl bpt bo bopt bst bh : BlockId}
    (hIK : VCG.IKeep I K) (hDyn : Dynalloc1Rule NL E I W K) {G : TrackerTheorems.Graphs.Graph n}
    (hNS : ∀ bw, NautyCallSpec NL E I W n G bg bl bpt bo bopt bst bh bw)
    (hnr : ¬ L.NoreturnFn (fd uNauty "nauty"))
    {Q : State × List Event → Prop} {log : List Event} {stk : List Frame} (hstk : Internal stk)
    {m₀ m₁ M : Mem} {b c : BlockId} {kk : Cont} (p : Nat → SrcPos)
    (hD : DPre NL n G bg bl bpt bo bopt bst bh m₀) (hfn : FnBlock m₀ (NL.blk uNauty "nauty") uNauty "nauty")
    (hKo : ¬ K bopt)
    (hKl : ∀ b blk, K b → m₀.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    (hK : ∀ b, K b → b < m₁.next) (hn : m₁.next = m₀.next) (hb : m₁.blocks = m₀.blocks) {r : Mem}
    (hCO : LvccNautyProofs.Spec.ChangesOnly r m₁ ([bl, bpt, bo, bopt, bst, bh] ++ staticBlocks NL))
    (hF : FrB true L m₁ (dAl b c) (headS b c bg bl bpt bo bopt bst bh n) M)
    (hI : I (.stmt (dnB.L673_8 p) (.seq [.null, dnB.L676 p, dnB.L677 p] kk) (dAl b c) stk M, log))
    (hk : ∀ (m₄ M₄ : Mem) (log₄ : List Event), FrB true L m₄ (dAl b c) (headS b c bg bl bpt bo bopt bst bh n) M₄ →
      (∀ b, K b → b < m₄.next) → m₄.next = m₀.next →
      (∀ x, x < m₀.next → x ∉ [bl, bpt, bo, bopt, bst, bh] ++ staticBlocks NL → m₄.blocks x = m₀.blocks x) →
      LvccNautyProofs.Spec.ChangesOnly r m₄ ([bl, bpt, bo, bopt, bst, bh] ++ staticBlocks NL) →
      (∃ evs, log₄ = log ++ evs ∧ Quiet evs) → ∀ (h : 0 < n),
      NatsAt M₄ bl 0 (run n (rowsOf ((toHex G).singleColor h)) (List.range n).toArray [n - 1]).canonlab →
      RowsAt M₄ n bh 0 (run n (rowsOf ((toHex G).singleColor h)) (List.range n).toArray [n - 1]).canong →
      IntAt M₄ bst (stOff "errstatus") 0 →
      I (.stmt .null (.seq [] kk) (dAl b c) stk M₄, log₄) →
      Reach (openLTS L E) I W Q (.stmt .null (.seq [] kk) (dAl b c) stk M₄, log₄)) :
    Reach (openLTS L E) I W Q (.stmt (dnB.L673_8 p) (.seq [.null, dnB.L676 p, dnB.L677 p] kk) (dAl b c) stk M, log) := by
  have hbl : ∀ x, x < m₀.next → M.blocks x = m₀.blocks x := fun x hx => by
    rw [hF.base.chain.blocks_lt (by rw [hn]; exact hx), hb]
  have hn1 := hD.n1
  have hnM := hD.nMax
  have hdw : ULongAt m₀ (dnwSzB NL) 0 0 := hD.statics.dnwork
  have hdws : ∀ b ∈ [dnwB NL, dnwSzB NL], b < m₀.next ∧ WritableAt m₀ b ∧
      ∀ blk, m₀.blocks b = some blk → blk.shared = false := fun x hx => by
    have hs : x ∈ staticBlocks NL := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact dnw_static
      · exact dnwSz_static
    exact ⟨hD.keptLt x (List.mem_append_left _ (List.mem_append_left _ hs)), hD.statics.writable x hs,
      hD.statics.unshared x hs⟩
  have hm₀M : m₀.next ≤ M.next := hn ▸ hF.base.chain.next_le
  refine hDyn p hIK hF hstk rfl (bm := b + 6) rfl hn1 hnM ?_ ?_ hK
    (fun x blk hx hb' => hKl x blk hx (by rw [← hbl x (hn ▸ hK x hx)]; exact hb')) hI ?_
  · have h1 := (hdws (dnwSzB NL) (by simp)).1
    exact cellsAt_of_blocks (hbl _ h1) (show ULongAt m₀ (dnwSzB NL) 0 0 from hdw)
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := hdws x hx
    refine ⟨by rw [hn]; exact h1, writableAt_of_blocks (hbl x h1) h2, fun blk hb' => h3 blk ?_⟩
    rw [← hbl x h1]; exact hb'
  · intro m₂ M₂ log₂ bw hF₂ hK₂ hn₂ hb₂ ⟨cs₂, hcf₂⟩ hMn hMb hbw hHB hWB hDA hdw₂ hQ hI₂
    refine reach_nullSeq hIK hI₂ fun hI₃ => reach_nullSeq hIK hI₃ fun hI₄ => ?_
    unfold dnB.L676 at hI₄ ⊢
    have hS := hNS bw
    unfold NautyCallSpec ASpecD at hS
    have hKM : ∀ b, K b → b < M₂.next := fun x hx =>
      Nat.lt_of_lt_of_le (hK₂ x hx) hF₂.base.chain.next_le
    have hw : TrackerTheorems.Graphs.words n ≤ 131072 := by
      unfold TrackerTheorems.Graphs.words; unfold nMax at hnM; omega
    have ⟨q, hq, hpq⟩ := hDA.2.2.1
    have hagree : ∀ x, x < m₀.next → x ≠ dnwB NL → x ≠ dnwSzB NL → M₂.blocks x = m₀.blocks x :=
      fun x hx h1 h2 => (hMb x (Nat.lt_of_lt_of_le hx hm₀M) h1 h2).trans (hbl x hx)
    refine reach_callGStmt (sym := "nauty") (bg := NL.blk uNauty "nauty")
      (vs := [pb bg, pb bl, pb bpt, .ptr (.addr 0), pb bo, pb bopt, pb bst, .ptr q, iv (1000 * mw n), iv (mw n), iv n,
        pb bh]) hS hstk ?_ hIK hKM hI₄ ?_ ?_ ?_ ?_ ?_
    case refine_5 =>
      have hT := NL.target
      have hu2 : L.units[uNaugraph]? = some naugraph := NL.units _ _ rfl
      have hrdw : L.resolve uNaugraph "dnwork" = some (dnwB NL) :=
        NL.resolves _ _ _ rfl (.inl (by decide +kernel))
      have hpv : ∀ (x : String) (sb : BlockId) (q' : Ptr) (t t' : QualType) (l₁ l₂ : SrcPos),
          look (headS b c bg bl bpt bo bopt bst bh n) x = some ⟨x, sb, .ptr, .ptr q'⟩ → LayOK L (dAl b c) t .ptr →
          argVal ⟨L, dAl b c⟩ M₂ (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) false false []) t' .rvalue l₂) =
            some (.ptr q') := fun x sb q' t t' l₁ l₂ hl hlo => argVal_of_ptrVal (hF₂.ptrVal hl rfl rfl hlo)
      have hiv : ∀ (x : String) (sb : BlockId) (z : Int) (t t' : QualType) (l₁ l₂ : SrcPos),
          look (headS b c bg bl bpt bo bopt bst bh n) x = some ⟨x, sb, .int 4 true 4, .int z⟩ →
          LayOK L (dAl b c) t (.int 4 true 4) →
          pureVal ⟨L, dAl b c⟩ M₂ (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) false false []) t' .rvalue l₂) =
            some z := fun x sb z t t' l₁ l₂ hl hlo => hF₂.pureVal hl rfl rfl hlo
      have a1 := hpv "g" b _ dnB.ty15 dnB.ty15 (p 138) (p 139) rfl ⟨rfl, by rw [hT]; rfl⟩
      have a2 := hpv "lab" (b + 1) _ dnB.ty35 dnB.ty35 (p 140) (p 141) rfl ⟨rfl, by rw [hT]; rfl⟩
      have a3 := hpv "ptn" (b + 2) _ dnB.ty35 dnB.ty35 (p 142) (p 143) rfl ⟨rfl, by rw [hT]; rfl⟩
      have a5 := hpv "orbits" (b + 3) _ dnB.ty35 dnB.ty35 (p 147) (p 148) rfl ⟨rfl, by rw [hT]; rfl⟩
      have a6 := hpv "options" (b + 4) _ dnB.ty0 dnB.ty0 (p 149) (p 150) rfl ⟨rfl, by rw [hT]; rfl⟩
      have a7 := hpv "stats" (b + 5) _ dnB.ty36 dnB.ty36 (p 151) (p 152) rfl ⟨rfl, by rw [hT]; rfl⟩
      have a12 := hpv "h" (b + 8) _ dnB.ty15 dnB.ty15 (p 165) (p 166) rfl ⟨rfl, by rw [hT]; rfl⟩
      have pm := hiv "m" (b + 6) _ dnB.ty4 dnB.ty4 (p 158) (p 159) rfl ⟨rfl, by rw [hT]; rfl⟩
      have pm' := hiv "m" (b + 6) _ dnB.ty4 dnB.ty4 (p 161) (p 162) rfl ⟨rfl, by rw [hT]; rfl⟩
      have pn := hiv "n" (b + 7) _ dnB.ty4 dnB.ty4 (p 163) (p 164) rfl ⟨rfl, by rw [hT]; rfl⟩
      have p1 := LvccNautyProofs.C.DenseBody.pv_arith (X := ⟨L, dAl b c⟩) (m := M₂) (o := .mul) (kd := .signed 32)
        (t := dnB.ty4) (c := .rvalue) (l := p 157) (f := false)
        (a := .mk (.intConst 2) dnB.ty4 .rvalue (p 155)) (b' := .mk (.intConst 500) dnB.ty4 .rvalue (p 156))
        (x := 2) (y := 500) (by simp [pureVal]) (by simp [pureVal]) rfl rfl rfl
      have p1' : pureVal ⟨L, dAl b c⟩ M₂ (.mk (.arith .mul (.signed 32) (.mk (.intConst 2) dnB.ty4 .rvalue (p 155))
          (.mk (.intConst 500) dnB.ty4 .rvalue (p 156)) false) dnB.ty4 .rvalue (p 157)) = some 1000 :=
        p1.trans (by decide)
      have p1000 := LvccNautyProofs.C.DenseBody.pv_arith (o := .mul) (kd := .signed 32) (t := dnB.ty4) (c := .rvalue)
        (l := p 160) (f := false) p1' pm rfl rfl rfl
      have a8 : argVal ⟨L, dAl b c⟩ M₂ (.mk (.conv .lvalue (.mk (.var (.global "dnwork")) dnB.ty25 .lvalue (p 153))
          false false []) dnB.ty25 .rvalue (p 154)) = some (.ptr q) := by
        apply argVal_of_ptrVal
        have hu2' : L.units[(dAl b c).unit]? = some naugraph := hu2
        have hrdw' : L.resolve (dAl b c).unit "dnwork" = some (dnwB NL) := hrdw
        have hacc : accessOf L.target (L.enums (dAl b c).unit) dnB.ty25 = some (.ptr, 8) := by rw [hT]; rfl
        have hvol : (naugraph.globals.find? (fun x => x.symbol == "dnwork")).any (fun x => x.type.quals.volatile)
          = false := by decide +kernel
        simp only [VerifiedCC.Logic.ptrVal, readPtr, refBlock, declVol, hu2', hrdw', hacc, hvol]
        simp [show ptrTy dnB.ty25 = true from rfl, hq]
        decide +kernel
      have a4 : argVal ⟨L, dAl b c⟩ M₂ (.mk (.conv .nullToPointer (.mk (.conv .nullToPointer
          (.mk (.intConst 0) dnB.ty4 .rvalue (p 144)) true false []) dnB.ty26 .rvalue (p 145)) false false [])
          dnB.ty25 .rvalue (p 146)) = some (.ptr (.addr 0)) := by
        apply argVal_of_ptrVal
        have h0 : pureVal ⟨L, dAl b c⟩ M₂ (.mk (.intConst 0) dnB.ty4 .rvalue (p 144)) = some 0 := by simp [pureVal]
        simp only [VerifiedCC.Logic.ptrVal, show ptrDst dnB.ty26.ty = true from rfl,
          show ptrDst dnB.ty25.ty = true from rfl, ite_true, h0, true_and, and_true]
      have e1000 : intArith .mul true 32 1000 (mw n) = some (1000 * mw n) := by
        unfold intArith; simp only [ite_true]; unfold checkS
        have h31 : (2 : Int) ^ (32 - 1) = 2147483648 := rfl
        have hf : FitsSigned 32 (1000 * mw n) := by unfold FitsSigned mw; rw [h31]; omega
        rw [if_pos hf]
      have a9 := argVal_of_pureVal (p1000.trans e1000)
      have a10 := argVal_of_pureVal pm'
      have a11 := argVal_of_pureVal pn
      simp only [List.toList_toArray, Array.toList, argVals, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
    case refine_4 =>
      have hr : L.resolve (dAl b c).unit "nauty" = some (NL.blk uNauty "nauty") := resolve_nauty
      have hloc : VerifiedCC.Logic.locVal ⟨L, dAl b c⟩ M₂ (.mk (.var (.global "nauty")) dnB.ty33 .lvalue (p 136)) =
          some (.blk (NL.blk uNauty "nauty") 0 .whole) := by
        simp only [VerifiedCC.Logic.locVal, refBlock, hr, Option.map_some]
      exact .dsrc (.inl ⟨_, _, _, rfl⟩) hloc (.src (good_of_locVal hloc))
    case refine_3 =>
      rintro w log' M' ⟨-, d', -, -, -, -, hP⟩; rw [hP.ret]; exact ScalarVal.void
    case refine_1 =>
      have hT := NL.target
      have h0 : L.units[uNauty]? = some nauty := NL.units _ _ rfl
      have h2 : L.units[uNaugraph]? = some naugraph := NL.units _ _ rfl
      have h0n : L.units[0]? = some nauty := h0
      have h2n : L.units[2]? = some naugraph := h2
      have hdu : (dAl b c).unit = 2 := rfl
      have hu0 : uNauty = 0 := rfl
      refine ⟨⟨NL.defn _ _ _ rfl (by decide +kernel), by decide +kernel, ?_, by decide +kernel, ?_, hnr⟩,
        ?_, ?_, hF₂.base.ok, ?_, ?_⟩
      · refine Libc.compatB_sound (pairs := pairsN) ?_
        have e0 : L.enumInt 0 = enumKind nauty.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h0n]
        have e2 : L.enumInt 2 = enumKind naugraph.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h2n]
        rw [hdu, hu0]
        simp only [Libc.compatB, Libc.compRelB, Linked.comps, Linked.enumRel, Linked.enums, h0n, h2n, e0, e2]
        decide +kernel
      · rw [hu0]; simp only [Linked.comps, Linked.enums, hT, h0n]
        decide +kernel
      · rw [hT]
        refine .ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl)
          (.ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl)
          (.ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl) (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide))
          ?_ (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_ (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_
          (.ptr (PtrParam.x86 rfl rfl rfl) .nil)))))))))))
        · exact fits4 (by unfold mw; omega) (by unfold mw; omega)
        · exact fits4 (by unfold mw; omega) (by unfold mw; omega)
        · exact fits4 (by omega) (by unfold nMax at hnM; omega)
      · have e0 : L.enumInt 0 = enumKind nauty.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h0n]
        have e2 : L.enumInt 2 = enumKind naugraph.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h2n]
        refine argsOK_of_compatB (prs := pairsN) ?_ ?_
        · rw [hdu, hu0]
          simp only [Libc.compatB, Libc.compRelB, Linked.comps, Linked.enumRel, Linked.enums, h0n, h2n, e0, e2,
            List.toList_toArray, List.map_cons, List.map_nil, Ast.Expr.ty]
          decide +kernel
        · simp only [List.length_map, Array.length_toList, List.length_cons, List.length_nil]
          decide +kernel
      · obtain ⟨blk, hb', hal, hkd⟩ := hfn
        have hlt := lt_of_blocks hD.ok hb'
        have hne : ∀ x ∈ [dnwB NL, dnwSzB NL], NL.blk uNauty "nauty" ≠ x := fun x hx e => by
          have := (hdws x hx).2.1 blk (e ▸ hb'); rw [hkd] at this; cases this.1
        exact ⟨blk, (hagree _ hlt (hne _ (by simp)) (hne _ (by simp))).trans hb', hal, hkd⟩
      · have hlive : ∀ x ∈ [bg, bl, bpt, bo, bopt, bst, bh], M₂.isAlive x := fun x hx => by
          have hA := hD.args_lt x hx
          have hL : ∃ sz al, LiveAt m₀ x sz al := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨_, _, (hD.rows ⟨0, by omega⟩).1⟩
            · exact ⟨_, _, hD.lab⟩
            · exact ⟨_, _, hD.ptn⟩
            · exact ⟨_, _, hD.orbits⟩
            · exact ⟨_, _, hD.opts.1⟩
            · exact ⟨_, _, hD.stats⟩
            · exact ⟨_, _, hD.canong⟩
          obtain ⟨sz, al, hl⟩ := hL
          obtain ⟨blk, h1, h2, -⟩ := liveAt_of_blocks (hagree x hA.1 hA.2.1 hA.2.2) hl
          exact ⟨blk, h1, h2⟩
        have hbwA : M₂.isAlive bw := by
          obtain ⟨blk, h1, h2, -⟩ := hDA.2.2.2.1; exact ⟨blk, h1, h2⟩
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact hlive _ (by simp)
          | exact passable_of_ptrTo hpq hbwA
          | trivial
          | simp [Passable, Val.Indet]
    case refine_2 =>
      exact callPre hD hagree (Nat.le_trans hm₀M hMn) (Nat.le_trans hm₀M hbw) hDA hpq hWB hdw₂
    rintro w log' M₃ ⟨⟨evs₃, hlog₃, hq₃⟩, d', -, -, -, -, hP⟩ hok₃ hI₅
    obtain ⟨cs, hKO⟩ := hP.frame
    -- the frame's slots lie above `m₀.next` and below `M.next`
    have hsl : ∀ s ∈ flat (headS b c bg bl bpt bo bopt bst bh n), m₀.next ≤ s.b ∧ s.b < M.next := fun s hs => by
      obtain ⟨c', k', hck, h1, h2⟩ := hF.base.live s hs
      have := hF.base.chain.bounds c' k' hck
      exact ⟨hn ▸ Nat.le_trans this.1 h1, Nat.lt_of_lt_of_le h2 this.2⟩
    have hcb : ∀ x ∈ callBlocks NL bl bpt bo bst bh bw, x < m₀.next ∨ M.next ≤ x := fun x hx => by
      unfold callBlocks at hx
      rcases List.mem_append.1 hx with hx | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact .inr hbw | exact .inl (hD.args_lt _ (by simp)).1
      · exact .inl (hD.keptLt x (List.mem_append_left _ (List.mem_append_left _ hx)))
    have hslot : ∀ s ∈ flat (headS b c bg bl bpt bo bopt bst bh n), s.b ∉ callBlocks NL bl bpt bo bst bh bw :=
      fun s hs hm => by
        have := hsl s hs
        rcases hcb _ hm with h | h
        · exact Nat.not_le.2 h this.1
        · exact Nat.not_le.2 this.2 h
    have hCO₂ := LvccNautyProofs.C.DenseFrame.cf_trans hCO hcf₂ fun x hx _ => by
      refine List.mem_append_right _ ?_
      simp only [dnworkBlocks, Option.map_none, Option.toList_none, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact dnw_static
      · exact dnwSz_static
    obtain ⟨m₃, hn₃, hb₃, hcf₃, hF₃⟩ := callFrameRule hF₂ hKO hslot hok₃ (hCO₂.choose_spec.fresh)
    have hCO₃ := LvccNautyProofs.C.DenseFrame.cf_trans hCO₂ hcf₃ fun x hx hlt => by
      have hlt' : x < m₀.next := by rw [hn₂, hn] at hlt; exact hlt
      unfold callBlocks at hx
      rcases List.mem_append.1 hx with hx | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact absurd hlt' (Nat.not_lt.2 (Nat.le_trans hm₀M hbw))
          | simp
      · exact List.mem_append_right _ hx
    refine reach_nullSeq hIK hI₅ fun hI₆ => ?_
    unfold dnB.L677 at hI₆ ⊢
    have hT := NL.target
    have hu2 : L.units[(dAl b c).unit]? = some naugraph := NL.units _ _ rfl
    have hopt := hD.args_lt bopt (by simp)
    -- `bopt` is as at the start
    have hm₃o : ∀ x, x < m₀.next → x ∉ callBlocks NL bl bpt bo bst bh bw → x ≠ dnwB NL → x ≠ dnwSzB NL →
        m₃.blocks x = m₀.blocks x := fun x hx h1 h2 h3 => by
      rw [hb₃ x h1, hb₂ x h2 h3, hb]
    have hopt_cb : bopt ∉ callBlocks NL bl bpt bo bst bh bw := fun hm => by
      have hnd := hD.apart
      unfold callBlocks at hm
      rcases List.mem_append.1 hm with hm | hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        have hnd1 := hnd.1
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd1
        rcases hm with e | e | e | e | e | e
        · exact hnd1.2.1.2.2.1 e.symm
        · exact hnd1.2.2.1.2.1 e.symm
        · exact hnd1.2.2.2.1.1 e.symm
        · exact hnd1.2.2.2.2.1.1 e
        · exact hnd1.2.2.2.2.1.2 e
        · exact absurd (e ▸ hopt.1) (Nat.not_lt.2 (Nat.le_trans hm₀M hbw))
      · exact (hnd.2 bopt (by simp)).1 hm
    have hoe : M₃.blocks bopt = m₀.blocks bopt := by
      rw [hF₃.base.chain.blocks_lt (by rw [hn₃, hn₂, hn]; exact hopt.1)]
      exact hm₃o bopt hopt.1 hopt_cb hopt.2.1 hopt.2.2
    have hpe := hF₃.ptrVal (x := "options") (s := ⟨"options", b + 4, .ptr, .ptr (.blk bopt 0 .whole)⟩) rfl rfl rfl
      (⟨rfl, by rw [hT]; rfl⟩ : LayOK L (dAl b c) dnB.ty0 .ptr) (l₁ := p 168) (l₂ := p 169) (f₁ := false)
      (f₂ := false) (rp := []) (c := .rvalue) (t' := dnB.ty0)
    have hmo : (memberOf (L.comps (dAl b c).unit) 40 1).map Member.offset = some 4 := by
      unfold Linked.comps; rw [hu2]; rfl
    have hsz : compSize (L.comps (dAl b c).unit) 40 = some 128 := by unfold Linked.comps; rw [hu2]; rfl
    obtain ⟨mb, hmb, hmo'⟩ : ∃ mb, memberOf (L.comps (dAl b c).unit) 40 1 = some mb ∧ mb.offset = 4 := by
      cases h : memberOf (L.comps (dAl b c).unit) 40 1 with
      | none => rw [h] at hmo; cases hmo
      | some mb => rw [h] at hmo; exact ⟨mb, rfl, Option.some.inj hmo⟩
    obtain ⟨blk, hblk, hal, hobj, hsz', -⟩ := hD.opts.1
    have hadd : (addPtr M₃ (.blk bopt 0 .whole) 128).isSome := by
      simp [addPtr, hoe, hblk, hal, hobj]; omega
    have hloc := locVal_memberDeref (t := dnB.ty14) (l := p 171) (dt := dnB.ty1) (l₀ := p 170) (sb := false) hpe hmb hsz
      (by omega) hadd
    rw [hmo', Nat.zero_add] at hloc
    have hdig := hD.opts.2.2.1
    obtain ⟨blk', ints, hb', hrd, -⟩ := cellValAt_some (hdig.2 0 (by simp))
    rw [hblk] at hb'; cases hb'
    have hslotAt : SlotAt M₃ bopt 4 4 4 := by
      have hw := ((hD.writes bopt (by simp)).1 blk hblk)
      exact ⟨blk, hoe.trans hblk, hrd, writableBytes_of_blockConstFree (by simp [Block.isWritable, hw.1]) hw.2.1 _ _⟩
    have hrv := hF₃.pureVal (x := "digraph") (s := ⟨"digraph", c + 1, .int 4 true 4, .int 0⟩) rfl rfl rfl
      (⟨rfl, by rw [hT]; rfl⟩ : LayOK L (dAl b c) dnB.ty14 (.int 4 true 4)) (l₁ := p 172) (l₂ := p 173)
      (f₁ := false) (f₂ := false) (rp := []) (c := .rvalue) (t' := dnB.ty14)
    have ha := asgL_int (n := 4) (s := true) (al := 4) hloc
      (by simp [volFree, namedObj, ptrObj, pendAcc, Linked.comps, hu2]) rfl (by rw [hT]; rfl) hslotAt hrv
    have hK₃ : ∀ x, K x → x < m₃.next := fun x hx => by rw [hn₃]; exact hK₂ x hx
    refine reach_vcg_assignAt hIK hF₃ ha StoreOK.ints
      (fun s hs e => absurd (e ▸ (hsl s hs).1) (Nat.not_le.2 hopt.1)) hKo hK₃ hI₆ ?_
    intro hF₄ hK₄ hI₇
    have hne : ∀ x, x ≠ bopt → (setMem M₃ bopt 4 ((bytesOfInt 4 0).map AByte.int)).blocks x = M₃.blocks x :=
      fun x hx => setMem_blocks_ne hx
    have hnd1 := hD.apart.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd1
    refine hk _ _ _ hF₄ hK₄ (by rw [setMem_next, hn₃, hn₂, hn]) ?_
      (LvccNautyProofs.C.DenseFrame.sco_setMem hCO₃ (by simp) _ _) ?_ hP.pos
      (natsAt_of_blocks (hne bl hnd1.2.1.2.2.1) hP.canonlab)
      (rowsAt_of_blocks (hne bh fun e => hnd1.2.2.2.2.1.2 e.symm) hP.canong)
      (cellsAt_of_blocks (hne bst fun e => hnd1.2.2.2.2.1.1 e.symm) hP.errstatus) hI₇
    · intro x hx hm
      have hxo : x ≠ bopt := fun e => hm (List.mem_append_left _ (by simp [e]))
      have hxs : x ∉ staticBlocks NL := fun h => hm (List.mem_append_right _ h)
      rw [setMem_blocks_ne hxo]
      refine hm₃o x hx ?_ (fun e => hxs (e ▸ dnw_static)) (fun e => hxs (e ▸ dnwSz_static))
      intro hc
      unfold callBlocks at hc
      rcases List.mem_append.1 hc with hc | hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact absurd hx (Nat.not_lt.2 (Nat.le_trans hm₀M hbw))
          | exact hm (List.mem_append_left _ (by simp))
      · exact hxs hc
    · obtain ⟨evs₂, hlog₂, hq₂⟩ := hQ
      exact ⟨evs₂ ++ evs₃, by rw [hlog₃, hlog₂, List.append_assoc], hq₂.append hq₃⟩

/-! ## The graph's rows as one array, and the body -/

/-- The graph's words in row order: word `k % words n` of row `k / words n`. -/
def gwords {n : Nat} (G : TrackerTheorems.Graphs.Graph n) (k : Nat) : Int :=
  if h : k / TrackerTheorems.Graphs.words n < n then
    (((row G ⟨k / TrackerTheorems.Graphs.words n, h⟩).getD (k % TrackerTheorems.Graphs.words n) 0).toNat : Int)
  else 0

theorem words_pos (n : Nat) : 0 < TrackerTheorems.Graphs.words n := by
  unfold TrackerTheorems.Graphs.words; omega

theorem row_length {n : Nat} (G : TrackerTheorems.Graphs.Graph n) (i : Fin n) :
    (row G i).length = TrackerTheorems.Graphs.words n := by simp [row]

/-- **The rows of `DensenautySpec` are one array of `words n * n` words.** -/
theorem graph_ints {n : Nat} {G : TrackerTheorems.Graphs.Graph n} {m : Mem} {bg : BlockId} (hok : MemOK m)
    (hn : 1 ≤ n) (hr : ∀ i : Fin n, WordsAt m bg (8 * TrackerTheorems.Graphs.words n * i.val) (row G i)) :
    VCG.IntsAt m bg 0 8 false (TrackerTheorems.Graphs.words n * n) (gwords G) := by
  have hw := words_pos n
  refine ⟨LiveAt.lt hok (hr ⟨0, by omega⟩).1, ?_, ?_⟩
  · obtain ⟨blk, h1, h2, h3, h4, -⟩ := (hr ⟨n - 1, by omega⟩).1
    refine ⟨blk, h1, h2, h3, ?_⟩
    simp only [List.length_map, row_length] at h4
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h4
    have e : 8 * (TrackerTheorems.Graphs.words (k + 1) * (k + 1)) =
        8 * TrackerTheorems.Graphs.words (k + 1) * k + 8 * TrackerTheorems.Graphs.words (k + 1) := by
      rw [Nat.mul_succ, Nat.mul_add, Nat.mul_assoc]
    omega
  · intro k hk
    have hi : k / TrackerTheorems.Graphs.words n < n := Nat.div_lt_of_lt_mul hk
    have hr' : k % TrackerTheorems.Graphs.words n < TrackerTheorems.Graphs.words n := Nat.mod_lt _ hw
    have hc := (hr ⟨k / TrackerTheorems.Graphs.words n, hi⟩).2 (k % TrackerTheorems.Graphs.words n)
      (by simp [row_length, hr'])
    have e : 0 + 8 * k = 8 * TrackerTheorems.Graphs.words n * (k / TrackerTheorems.Graphs.words n) +
        8 * (k % TrackerTheorems.Graphs.words n) := by
      have := Nat.div_add_mod k (TrackerTheorems.Graphs.words n)
      rw [Nat.mul_assoc]; omega
    rw [e, hc]
    simp [gwords, hi, List.getD_eq_getElem?_getD, row_length, hr']

/-- **No row has its own bit** (`row_noLoop`), in `reach_head`'s form. -/
theorem graph_noLoop {n : Nat} (G : TrackerTheorems.Graphs.Graph n) : ∀ j, j < n → ∃ wd : BitVec 64,
    gwords G (j / 64 + TrackerTheorems.Graphs.words n * j) = (wd.toNat : Int) ∧ wd.getLsbD (63 - j % 64) = false := by
  intro j hj
  have hw := words_pos n
  have h64 : j / 64 < TrackerTheorems.Graphs.words n := by unfold TrackerTheorems.Graphs.words; omega
  have hd : (j / 64 + TrackerTheorems.Graphs.words n * j) / TrackerTheorems.Graphs.words n = j := by
    rw [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt h64, Nat.zero_add]
  have hm : (j / 64 + TrackerTheorems.Graphs.words n * j) % TrackerTheorems.Graphs.words n = j / 64 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h64]
  refine ⟨(row G ⟨j, hj⟩).getD (j / 64) 0, ?_, ?_⟩
  · unfold gwords; simp only [hd, hm, hj, dite_true]
  · have := row_noLoop G ⟨j, hj⟩
    unfold wmem at this; exact this

set_option maxHeartbeats 4000000 in
/-- **densenauty's body** (naugraph.c:651-678), from the parameters' frame
(literal pointer slots, `m` and `n` literal `int`s): every run under an
invariant kept by `IKeep` returns, the trace quiet, `lab` holding the
canonical labelling and `h` the canonical graph of `run`, `stats->errstatus`
0, and the memory changed only in the call's write set. The rule the pin
lacks (`Dynalloc1Rule`) and `nauty()`'s statement (`NautyCallSpec`) are
premises. -/
theorem denseBody (hIK : VCG.IKeep I K) (hDyn : Dynalloc1Rule NL E I W K)
    {n : Nat} {G : TrackerTheorems.Graphs.Graph n} {bg bl bpt bo bopt bst bh : BlockId}
    (hNS : ∀ bw, NautyCallSpec NL E I W n G bg bl bpt bo bopt bst bh bw)
    (hnr : ¬ L.NoreturnFn (fd uNauty "nauty")) (hKc : ∀ b, K b → b ∈ constBlocks NL)
    {Q : State × List Event → Prop} (m M : Mem)
    (log : List Event) {stk : List Frame} (hstk : Internal stk)
    (hD : DPre NL n G bg bl bpt bo bopt bst bh m) (hfn : FnBlock m (NL.blk uNauty "nauty") uNauty "nauty")
    (hF : FrB true L m (dA m.next) [dS m.next bg bl bpt bo bopt bst bh n] M)
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act) (log' : List Event), a'.fn = fd uNaugraph "densenauty" →
      a'.unit = uNaugraph → MemOK (m₂.freeAll k.scopes) → (∃ evs, log' = log ++ evs ∧ Quiet evs) → ∀ (h : 0 < n),
      NatsAt (m₂.freeAll k.scopes) bl 0 (run n (rowsOf ((toHex G).singleColor h)) (List.range n).toArray [n - 1]).canonlab →
      RowsAt (m₂.freeAll k.scopes) n bh 0 (run n (rowsOf ((toHex G).singleColor h)) (List.range n).toArray [n - 1]).canong →
      IntAt (m₂.freeAll k.scopes) bst (stOff "errstatus") 0 →
      LvccNautyProofs.Spec.ChangesOnly m (m₂.freeAll k.scopes) ([bl, bpt, bo, bopt, bst, bh] ++ staticBlocks NL) →
      I (.ret .void k a' stk m₂, log') → Reach (openLTS L E) I W Q (.ret .void k a' stk m₂, log'))
    (p : Nat → SrcPos)
    (hI : I (.stmt (dnB.body p) (.endBlock (List.range' m.next 9) .stop) (dA m.next) stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (dnB.body p) (.endBlock (List.range' m.next 9) .stop) (dA m.next) stk M, log) := by
  have hK : ∀ b, K b → b < m.next := fun b hb => hD.tables.2.1 b (hKc b hb)
  unfold dnB.body dnB.L655_2 at hI ⊢
  have hT := NL.target
  c_rule reach_vcg_block
  case hd =>
    refine DeclsOK.cons' rfl ?_ rfl rfl (DeclsOK.cons' rfl ?_ rfl rfl (DeclsOK.cons' rfl ?_ rfl rfl DeclsOK.nil'))
    all_goals exact ⟨fun _ => (by rw [hT]; rfl), fun _ _ => (by rw [hT]; rfl), rfl, rfl, rfl, rfl,
      (fun _ _ h => nomatch h), rfl, (by decide)⟩
  c_rule reach_nullSeq
  c_rule reach_vcg_initNone
  c_rule reach_nullSeq
  c_rule reach_vcg_initNone
  c_rule reach_nullSeq
  c_rule reach_vcg_initNone
  c_rule reach_nullSeq
  have hu : L.units[uNaugraph]? = some naugraph := NL.units _ _ rfl
  have hopt := hD.args_lt bopt (by simp)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdp, -, -⟩ := hD.opts
  have hrdg : L.resolve uNaugraph "dispatch_graph" = some (NL.blk uNaugraph "dispatch_graph") :=
    NL.resolves _ _ _ rfl (.inl (by decide +kernel))
  have hres : L.resolve uNaugraph "bit" = some (NL.blk uNaugraph "bit") :=
    NL.resolves _ _ _ rfl (.inl (by decide +kernel))
  obtain ⟨dblk, hdb, hdr, -⟩ := ptrCellAt_some hD.statics.dispatch.1
  have hbt := (hD.tables.1 uNaugraph (by decide)).1
  have hbtLt := hD.tables.2.1 (NL.blk uNaugraph "bit") (by
    unfold constBlocks
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨2, List.mem_range.2 (by decide), List.mem_map.2 ⟨"bit", by simp, rfl⟩⟩))
  have hBit : VCG.IntsAt m (NL.blk uNaugraph "bit") 0 8 false 64 (fun i => ((2 ^ (63 - i) : Nat) : Int)) := by
    obtain ⟨blk, h1, h2, h3, h4⟩ := hbt.1
    exact ⟨hbtLt, ⟨blk, h1, h2, h3, by omega⟩, fun i hi => by simpa using hbt.2 i hi⟩
  have hBal : ∀ blk, m.blocks (NL.blk uNaugraph "bit") = some blk → VerifiedCC.Logic.BlkAligned blk 8 := fun blk hb => by
    obtain ⟨blk', -, hb', hr, -⟩ := cellValAt_some (hbt.2 0 (by decide))
    rw [hb'] at hb; cases hb; exact hr.2.2.2.2.1
  have hLo : LiveObj m bopt 128 := by
    obtain ⟨blk, h1, h2, h3, h4, -⟩ := hD.opts.1; exact ⟨blk, h1, h2, h3, h4⟩
  refine reach_head (heap := true) hT hIK p hK hF hu hopt.1 hLo hdp hrdg ⟨dblk, hdb, hdr.2.1⟩
    (lt_of_blocks hD.ok hdb) hD.opts.2.2.1 hD.n1 hD.nMax (graph_ints hD.ok hD.n1 hD.rows) (graph_noLoop G) hres
    hBit hBal (by assumption) fun m₁ M₁ hK₁ hn₁ hb₁ hmv₁ hF₁ hI₁ => ?_
  refine reach_tail hIK hDyn hNS hnr hstk p hD hfn (fun h => (hD.writes bopt (by simp)).2 (hKc _ h))
    (fun x blk hx => const_live hD x (hKc x hx) blk) hK₁ hn₁ hb₁ (r := m) (hmv₁ m _ (LvccNautyProofs.Spec.ChangesOnly.refl hD.ok.fresh _)) hF₁ hI₁
    fun m₄ M₄ log₄ hF₄ hK₄ hn₄ hb₄ hco₄ hlog hpos hlab hcg herr hI₄ => ?_
  refine reach_nullSeqEnd hIK hI₄ fun hI₅ => ?_
  refine reach_vcg_end hIK hF₄ hI₅ fun M₅ hF₅ _ hI₆ => ?_
  refine reach_vcg_end hIK hF₅ hI₆ fun M₆ hF₆ _ hI₇ => ?_
  refine Only.reachSame hIK only_nullStop rfl rfl hI₇ fun hI₈ => ?_
  obtain ⟨hkp, hok⟩ := hF₆.ret (k := .stop) (by simp [Cont.scopes, scopes])
  have hKH : KeepsH m₄ (M₆.freeAll Cont.stop.scopes) := hkp
  have hto : ∀ x, x < m.next → (M₆.freeAll Cont.stop.scopes).blocks x = M₄.blocks x := fun x hx => by
    rw [hKH.old x (by rw [hn₄]; exact hx), hF₄.base.chain.blocks_lt (by rw [hn₄]; exact hx)]
  refine hk .stop M₆ _ log₄ rfl rfl hok hlog hpos
    (natsAt_of_blocks (hto bl (hD.args_lt bl (by simp)).1) hlab)
    (rowsAt_of_blocks (hto bh (hD.args_lt bh (by simp)).1) hcg)
    (cellsAt_of_blocks (hto bst (hD.args_lt bst (by simp)).1) herr)
    (LvccNautyProofs.C.DenseFrame.sco_keepsH hco₄ hKH) hI₈

end LvccNautyProofs.C.DenseTop

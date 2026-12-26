/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.NautyEntry
import LvccNautyProofs.C.PtrTests

/-!
# `nauty()`'s entry: the stores and tests the pinned rules cover

The runs of `nauty()` (nauty.c:265-494) between the gaps, each a Reach
lemma on the frame (`optCopiesA`'s style), in source order:

* `seg272`: `dispatch = *(options->dispatch);`, after 265's test
  (`PtrTests.reach_265`): the static `dispatch` then holds
  `dispatch_graph`'s 88 bytes;
* `seg289`: 289-349 after 279 (`PtrTests.reach_279`): the size checks
  and `n_arg == 0` are false, and `m = m_arg; n = n_arg;`;
* `seg374`: `alloc_m = m; tcnode0.next = NULL;` (after the `tcnode`
  walk, a gap);
* `seg380`: `orbits = orbits_arg; stats = stats_arg;` (then
  `optCopiesA`);
* `seg470`: the `stats` counters 470-476 (after 469's `double`, a gap);
* `seg478`: `noncheaplevel = 1; eqlev_canon = -1;` and 481's test, true
  with densenauty's `worksize = 2*500*m`, so `workspace = ws_arg;`;
* `seg489`: `fmptr = workspace;` and 492-494.

What a run writes is a `Wc`: cells of blocks, each with its value (an
integer of some width, or a pointer), every other block of the entry
memory kept, no block's attributes changed, and every block that could
take stores (`ObjB`) still can.
-/

namespace LvccNautyProofs.C.NautyEntry
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run TrackerTheorems.NautyCanonIO LvccNautyProofs LvccNautyProofs.Spec LvccNautyProofs.C.Statics
  LvccNautyProofs.C.PtrTests

/-! ### Cells written -/

/-- A cell of a block: an integer of `w` bytes, signed `sg`, at `off`
(`CellsAt`), a pointer at `off` (`PtrAt`), or the bytes `bs` from `off`
(a structure copy, `bytesAt`). -/
inductive Cell where
  | num (off w : Nat) (sg : Bool) (v : Int)
  | ptr (off : Nat) (q : Ptr)
  | bytes (off : Nat) (bs : List AByte)

/-- What a cell says of block `b` in `m`. -/
def Cell.Holds (m : Mem) (b : BlockId) : Cell → Prop
  | .num off w sg v => CellsAt m b off w sg [v]
  | .ptr off q => PtrAt m b off q
  | .bytes off bs => bytesAt m b off bs.length = some bs

def Cell.off : Cell → Nat
  | .num off .. => off
  | .ptr off _ => off
  | .bytes off _ => off

def Cell.size : Cell → Nat
  | .num _ w .. => w
  | .ptr .. => 8
  | .bytes _ bs => bs.length

/-- **A block that can take stores**: a live, writable, unshared object of
at least `sz` bytes, aligned to `al`, with no `volatile` or `const` part. -/
def ObjB (m : Mem) (b : BlockId) (sz al : Nat) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.kind = .object true ∧ sz ≤ blk.size ∧
    VerifiedCC.Logic.BlkAligned blk al ∧ blockVolFree blk = true ∧ blockConstFree blk = true ∧ blk.shared = false

theorem ObjB.blocks {m m' : Mem} {b : BlockId} {sz al : Nat} (he : m'.blocks b = m.blocks b) (h : ObjB m b sz al) :
    ObjB m' b sz al := by
  obtain ⟨blk, hb, h⟩ := h; exact ⟨blk, he.trans hb, h⟩

theorem ObjB.setMem {m : Mem} {b b' : BlockId} {sz al off : Nat} {bs : List AByte} (h : ObjB m b sz al) :
    ObjB (setMem m b' off bs) b sz al := by
  by_cases hb : b = b'
  · subst hb
    obtain ⟨blk, hb, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨_, setMem_blocks_self hb, h1, h2, h3, by simpa [Mem.setBytes, VerifiedCC.Logic.BlkAligned] using h4,
      by simpa [Mem.setBytes, blockVolFree] using h5, by simpa [Mem.setBytes, blockConstFree] using h6, h7⟩
  · exact h.blocks (setMem_blocks_ne hb)

theorem ObjB.readAt {m : Mem} {b : BlockId} {sz al : Nat} (h : ObjB m b sz al) {off w : Nat} (hw : w = 4 ∨ w = 8)
    (hwal : w ∣ al)
    (hoff : w ∣ off) (hle : off + w ≤ sz) : ReadAt m b off w w := by
  obtain ⟨blk, hb, h1, h2, h3, h4, h5, -, -⟩ := h
  have hal : VerifiedCC.Logic.BlkAligned blk w := by
    rcases h4 with h4 | ⟨a, ha, h4⟩
    · exact .inl (Nat.dvd_trans hwal h4)
    · exact .inr ⟨a, ha, Nat.dvd_trans hwal h4⟩
  exact ⟨blk, hb, by rcases hw with rfl | rfl <;> omega, h1, by simp [Block.isObject, h2], by omega, hal, hoff,
    by rcases hw with rfl | rfl <;> omega, h5⟩

theorem ObjB.slotAt {m : Mem} {b : BlockId} {sz al : Nat} (h : ObjB m b sz al) {off w : Nat} (hw : w = 4 ∨ w = 8)
    (hwal : w ∣ al)
    (hoff : w ∣ off) (hle : off + w ≤ sz) : SlotAt m b off w w := by
  obtain ⟨blk, hb, hok⟩ := h.readAt hw hwal hoff hle
  obtain ⟨blk', hb', -, h2, -, -, -, h6, -⟩ := h
  rw [hb] at hb'; cases hb'
  exact ⟨blk, hb, hok, writableBytes_of_blockConstFree (by simp [Block.isWritable, h2]) h6 _ _⟩

theorem ObjB.shared {m : Mem} {b : BlockId} {sz al : Nat} (h : ObjB m b sz al) :
    ∀ blk, m.blocks b = some blk → blk.shared = false := by
  obtain ⟨blk, hb, -, -, -, -, -, -, h⟩ := h
  intro blk' hb'; rw [hb] at hb'; cases hb'; exact h

/-- A store of `v` into a cell of an `ObjB` block reads back (`CellsAt`). -/
theorem ObjB.store_num {m : Mem} {b : BlockId} {sz al : Nat} (h : ObjB m b sz al) {off w : Nat} (hw : w = 4 ∨ w = 8)
    (hwal : w ∣ al)
    (hoff : w ∣ off) (hle : off + w ≤ sz) {sg : Bool} {v : Int} (hv : wrapInt sg w v = v) :
    (Cell.num off w sg v).Holds (VerifiedCC.Logic.setMem m b off ((bytesOfInt w v).map VerifiedCC.C.AByte.int)) b := by
  have hr := h.readAt hw hwal hoff hle
  obtain ⟨blk, hb, h1, h2, h3, h4, -⟩ := h
  have hal : Spec.BlkAligned blk w := by
    obtain ⟨blk', hb', hok⟩ := hr
    rw [hb] at hb'; cases hb'
    exact hok.2.2.2.2.1
  refine ⟨⟨_, setMem_blocks_self hb, h1, by simp [Block.isObject, Mem.setBytes, h2], by simp; omega,
    by simpa [Mem.setBytes, Spec.BlkAligned] using hal⟩, fun i hi => ?_⟩
  obtain rfl : i = 0 := by simpa using hi
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
  rw [cellValAt_setMem_self hr v, hv]

/-- **The cells written so far**: each holds, every other block is the
entry memory's, the same `next`, and no block changes its sharing, kind
or type. -/
structure Wc (m₀ m : Mem) (ws : List (BlockId × Cell)) : Prop where
  next : m.next = m₀.next
  attrs : AttrsFrame m₀ m
  keep : ∀ b, b ∉ ws.map Prod.fst → m.blocks b = m₀.blocks b
  vals : ∀ e ∈ ws, e.2.Holds m e.1
  objB : ∀ b sz al, ObjB m₀ b sz al → ObjB m b sz al

theorem Cell.Holds.blocks {m m' : Mem} {b : BlockId} (he : m'.blocks b = m.blocks b) {c : Cell}
    (h : c.Holds m b) : c.Holds m' b := by
  cases c with
  | num off w sg v =>
    obtain ⟨⟨blk, h1, h2⟩, h3⟩ := h
    refine ⟨⟨blk, he.trans h1, h2⟩, fun i hi => ?_⟩
    have := h3 i hi; unfold cellValAt at this ⊢; rw [he]; exact this
  | ptr off q => simp only [Cell.Holds, PtrAt] at h ⊢; rw [ptrCellAt_blocks he]; exact h
  | bytes off bs => simp only [Cell.Holds, bytesAt] at h ⊢; rw [he]; exact h

/-- A write into `b` outside a cell keeps it. -/
theorem Cell.Holds.setMem_disj {m : Mem} {b : BlockId} {off : Nat} {bs : List AByte} {c : Cell}
    (hd : c.off + c.size ≤ off ∨ off + bs.length ≤ c.off) (h : c.Holds m b) : c.Holds (setMem m b off bs) b := by
  cases c with
  | num o w sg v =>
    obtain ⟨⟨blk, h1, h2⟩, h3⟩ := h
    refine ⟨⟨_, setMem_blocks_self h1, by simpa [Mem.setBytes, Spec.BlkAligned, Block.isObject] using h2⟩, fun i hi => ?_⟩
    obtain rfl : i = 0 := by simpa using hi
    rw [cellValAt_setMem_disjoint (by simp only [Cell.off, Cell.size] at hd; omega)]
    exact h3 0 (by simp)
  | ptr o q =>
    simp only [Cell.Holds, PtrAt] at h ⊢
    rw [ptrCellAt_setMem_disjoint (by simpa [Cell.off, Cell.size] using hd)]; exact h
  | bytes o cs =>
    simp only [Cell.Holds] at h ⊢
    rw [bytesAt_setMem_disjoint (by simpa [Cell.off, Cell.size] using hd)]; exact h

theorem Wc.refl (m : Mem) : Wc m m [] :=
  ⟨rfl, fun _ blk h => ⟨blk, h, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ h => by simp at h, fun _ _ _ h => h⟩

/-- A `Wc` is kept by a condition's observations (same blocks). -/
theorem Wc.same {m₀ m m' : Mem} {ws : List (BlockId × Cell)} (h : Wc m₀ m ws) (hn : m'.next = m.next)
    (hb : m'.blocks = m.blocks) (hA : AttrsFrame m m') : Wc m₀ m' ws :=
  ⟨hn.trans h.next, AttrsFrame.trans h.attrs hA, fun b hb' => by rw [hb]; exact h.keep b hb',
    fun e he => (h.vals e he).blocks (by rw [hb]), fun b sz al h' => (h.objB b sz al h').blocks (by rw [hb])⟩

/-- **A write into block `b`**: its new cell holds, and so does every
cell of `b` written before. -/
theorem Wc.setMem {m₀ m : Mem} {ws : List (BlockId × Cell)} (h : Wc m₀ m ws) {b : BlockId} {off : Nat}
    {bs : List AByte} {c : Cell} (hnew : c.Holds (setMem m b off bs) b)
    (hold : ∀ e ∈ ws, e.1 = b → e.2.Holds (setMem m b off bs) b) : Wc m₀ (setMem m b off bs) ((b, c) :: ws) := by
  refine ⟨by simpa using h.next, AttrsFrame.trans h.attrs (attrsFrame_setMem _ _ _ _), fun b' hb' => ?_,
    fun e he => ?_, fun b' sz al h' => (h.objB b' sz al h').setMem⟩
  · simp only [List.map_cons, List.mem_cons, not_or] at hb'
    exact (setMem_blocks_ne hb'.1).trans (h.keep b' hb'.2)
  · simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact hnew
    · by_cases hb : e.1 = b
      · have := hold e he hb; rw [hb]; exact this
      · exact (h.vals e he).blocks (setMem_blocks_ne hb)

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **A store through an lvalue into a block below the frame's entry
memory** (`reach_vcg_assignLt`), recorded as the cell `c`. -/
theorem reach_wc (hIK : VCG.IKeep I K) {m : Mem} (hF : Fr L m A S M) {ws : List (BlockId × Cell)}
    (hW : Wc m₀ m ws) (hK : ∀ b, K b → b < m₀.next) {lhs rhs : Ast.Expr} {b off : Nat} {ch : Chunk} {al : Nat}
    {w : Val} {bs : List AByte} (ha : AsgL ⟨L, A⟩ M lhs rhs b off ch al w bs) (hb : b < m.next)
    (hsh : ∀ blk, m.blocks b = some blk → blk.shared = false) (hKb : ¬ K b) {c : Cell}
    (hnew : c.Holds (VerifiedCC.Logic.setMem m b off bs) b)
    (hold : ∀ e ∈ ws, e.1 = b → e.2.Holds (VerifiedCC.Logic.setMem m b off bs) b)
    {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log))
    (h : ∀ m' M', Fr L m' A S M' → Wc m₀ m' ((b, c) :: ws) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log) :=
  reach_vcg_assignLt hIK hF ha hb (fun blk h' => hsh blk (by rw [← blocks_lt hF hb]; exact h')) hKb
    (by rw [hW.next]; exact hK) hI (fun M' hF' _ _ hI' => h _ M' hF' (hW.setMem hnew hold) hI')

/-- **`s = rhs;` into an `int` static**, the static's block an `ObjB`. -/
theorem asgL_staticInt (hT : L.target = Target.x86_64_linux) {m : Mem} (hF : Fr L m A S M) {s : String}
    {b : BlockId} {P : Ast.Program} (hu : L.units[A.unit]? = some P) (hs : SOK L A P m s b) (hob : ObjB m b 4 4)
    {rhs : Ast.Expr} {v : Int} (hr : pureVal ⟨L, A⟩ M rhs = some v) {nm : Option String} {l : SrcPos} :
    AsgL ⟨L, A⟩ M (.mk (.var (.global s none)) (.mk (.int .int) {} nm) .lvalue l) rhs b 0 (.int 4 true) 4 (.int v)
      ((bytesOfInt 4 v).map VerifiedCC.C.AByte.int) :=
  asgL_int (locVal_var (show refBlock ⟨L, A⟩ (.global s none) = some b from hs.1)) (volFree_global hu hs.2.1) rfl
    (by rw [hT]; rfl) ((hob.blocks (blocks_lt hF hs.2.2.1)).slotAt (.inl rfl) (Nat.dvd_refl _) (Nat.dvd_zero _) (by omega)) hr

/-- **`s = rhs;` into a pointer static**, the static's block an `ObjB`. -/
theorem asgL_staticPtr {m : Mem} (hF : Fr L m A S M) {s : String}
    {b : BlockId} {P : Ast.Program} (hu : L.units[A.unit]? = some P) (hs : SOK L A P m s b) (hob : ObjB m b 8 8)
    {rhs : Ast.Expr} {q : Ptr} (hr : ptrVal ⟨L, A⟩ M rhs = some q) {t : QualType} (ht : ptrTy t = true)
    (hacc : accessOf L.target (L.enums A.unit) t = some (.ptr, 8)) {l : SrcPos} :
    AsgL ⟨L, A⟩ M (.mk (.var (.global s none)) t .lvalue l) rhs b 0 .ptr 8 (.ptr q) (ptrFrags q) :=
  asgL_ptr (locVal_var (show refBlock ⟨L, A⟩ (.global s none) = some b from hs.1)) (volFree_global hu hs.2.1) ht
    hacc ((hob.blocks (blocks_lt hF hs.2.2.1)).slotAt (.inr rfl) (Nat.dvd_refl _) (Nat.dvd_zero _) (by omega)) hr

/-- A store of `v` into an `int` static's cell reads back. -/
theorem storeInt_holds {m : Mem} {b : BlockId} (hob : ObjB m b 4 4) {v : Int} (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) :
    (Cell.num 0 4 true v).Holds (VerifiedCC.Logic.setMem m b 0 ((bytesOfInt 4 v).map VerifiedCC.C.AByte.int)) b :=
  hob.store_num (.inl rfl) (Nat.dvd_refl _) (Nat.dvd_zero _) (by omega) (wrapInt_signed (by simpa using h1) (by simpa using h2) (by decide))

theorem ObjB.mono {m : Mem} {b : BlockId} {sz sz' al : Nat} (h : ObjB m b sz al) (hle : sz' ≤ sz) : ObjB m b sz' al := by
  obtain ⟨blk, hb, h1, h2, h3, h4⟩ := h
  exact ⟨blk, hb, h1, h2, Nat.le_trans hle h3, h4⟩

/-- A store of `q` into a pointer static's cell reads back. -/
theorem storePtr_holds {m : Mem} {b : BlockId} (hob : ObjB m b 8 8) (q : Ptr) :
    (Cell.ptr 0 q).Holds (VerifiedCC.Logic.setMem m b 0 (ptrFrags q)) b :=
  ptrCellAt_storePtrMem (hob.readAt (.inr rfl) (Nat.dvd_refl _) (Nat.dvd_zero _) (by omega)) q

/-- `SOK` and `ObjB` of a static carried to the current entry memory. -/
theorem Wc.sok {m₀ m : Mem} {ws : List (BlockId × Cell)} (h : Wc m₀ m ws) {P : Ast.Program} {s : String}
    {b : BlockId} (hs : SOK L A P m₀ s b) : SOK L A P m s b := hs.of h.attrs h.next

/-! ### 380-381 -/

/-- **380-381**: `orbits = orbits_arg; stats = stats_arg;`, the two
pointer statics then holding the parameters' pointers. -/
theorem seg380 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (NL : NautyLink L)
    (hF : Fr L m₀ A S M) (hu : L.units[A.unit]? = some nauty) (hK : ∀ b, K b → b < m₀.next)
    {so : Slot} (hlo : look S "orbits_arg" = some so) (hlayo : so.lay = .ptr) {qo : Ptr} (hvo : so.v = .ptr qo)
    {ss : Slot} (hls : look S "stats_arg" = some ss) (hlays : ss.lay = .ptr) {qs : Ptr} (hvs : ss.v = .ptr qs)
    (hso : SOK L A nauty m₀ "orbits" (NL.blk uNauty "orbits")) (hoo : ObjB m₀ (NL.blk uNauty "orbits") 8 8)
    (hss : SOK L A nauty m₀ "stats" (NL.blk uNauty "stats")) (hos : ObjB m₀ (NL.blk uNauty "stats") 8 8)
    (hne : NL.blk uNauty "orbits" ≠ NL.blk uNauty "stats")
    (hKo : ¬ K (NL.blk uNauty "orbits")) (hKs : ¬ K (NL.blk uNauty "stats"))
    (p : Nat → SrcPos) {rest : List Stmt}
    (hI : I (.stmt (nau.L380 p) (.seq (nau.L381 p :: rest) k) A stk M, log))
    (h : ∀ m' M', Fr L m' A S M' →
      Wc m₀ m' [(NL.blk uNauty "stats", .ptr 0 qs), (NL.blk uNauty "orbits", .ptr 0 qo)] →
      I (.stmt .null (.seq rest k) A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null (.seq rest k) A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L380 p) (.seq (nau.L381 p :: rest) k) A stk M, log) := by
  unfold nau.L380 at hI ⊢
  refine reach_wc hIK hF (Wc.refl m₀) hK
    (asgL_staticPtr hF hu hso hoo (FrB.ptrVal hF hlo hlayo hvo ⟨rfl, by rw [hT]; rfl⟩) rfl (by rw [hT]; rfl))
    hso.2.2.1 hoo.shared hKo (storePtr_holds hoo qo) (by simp) hI ?_
  intro m₁ M₁ hF₁ hW₁ hI₁
  refine reach_nullSeq hIK hI₁ fun hI₁ => ?_
  unfold nau.L381 at hI₁ ⊢
  have hss₁ := hW₁.sok hss
  have hos₁ := hW₁.objB _ _ _ hos
  exact reach_wc hIK hF₁ hW₁ hK
    (asgL_staticPtr hF₁ hu hss₁ hos₁ (FrB.ptrVal hF₁ hls hlays hvs ⟨rfl, by rw [hT]; rfl⟩) rfl (by rw [hT]; rfl))
    hss₁.2.2.1 hos₁.shared hKs (storePtr_holds hos₁ qs)
    (fun e he hb => by simp only [List.mem_singleton] at he; subst he; exact absurd hb hne) hI₁ h

/-- An `int` cell of a block not written. -/
theorem Wc.intAt {m₀ m : Mem} {ws : List (BlockId × Cell)} (h : Wc m₀ m ws) {b : BlockId}
    (hb : b ∉ ws.map Prod.fst) {off : Nat} {v : Int} (hi : IntAt m₀ b off v) : IntAt m b off v :=
  Cell.Holds.blocks (c := .num off 4 true v) (h.keep b hb) hi

theorem Wc.ptrAt {m₀ m : Mem} {ws : List (BlockId × Cell)} (h : Wc m₀ m ws) {b : BlockId}
    (hb : b ∉ ws.map Prod.fst) {off : Nat} {q : Ptr} (hi : PtrAt m₀ b off q) : PtrAt m b off q :=
  Cell.Holds.blocks (c := .ptr off q) (h.keep b hb) hi

/-! ### Pure values of `int` nodes over values of their operands -/

theorem pv_cmpO {X : Ctx} {m : Mem} {o : CmpOp} {e₁ e₂ : Ast.Expr} {x y : Int} (h₁ : pureVal X m e₁ = some x)
    (h₂ : pureVal X m e₂ = some y) (ht₁ : e₁.ty = nau.ty3) (ht₂ : e₂.ty = nau.ty3) (l : SrcPos) :
    pureVal X m (.mk (.cmp o (.signed 32) e₁ e₂ false) nau.ty3 .rvalue l) = some (if cmpNum o x y then 1 else 0) := by
  simp only [pureVal, ht₁, ht₂, h₁, h₂]
  rfl

theorem pv_arithO {X : Ctx} {m : Mem} {o : ArithOp} {e₁ e₂ : Ast.Expr} {x y r : Int} (h₁ : pureVal X m e₁ = some x)
    (h₂ : pureVal X m e₂ = some y) (ht₁ : e₁.ty = nau.ty3) (ht₂ : e₂.ty = nau.ty3)
    (hr : intArith o true 32 x y = some r) (l : SrcPos) :
    pureVal X m (.mk (.arith o (.signed 32) e₁ e₂ false) nau.ty3 .rvalue l) = some r := by
  simp only [pureVal, ht₁, ht₂, h₁, h₂]
  exact hr

theorem pv_neg1 {X : Ctx} {m : Mem} {l l' : SrcPos} :
    pureVal X m (.mk (.unary .neg (.signed 32) (.mk (.intConst 1) nau.ty3 .rvalue l)) nau.ty3 .rvalue l') = some (-1) :=
  rfl

/-! ### 478-482 -/

/-- **478-482**: `noncheaplevel = 1; eqlev_canon = -1;`, then
`worksize >= 2 * m` (densenauty's `2*500*m`), so `workspace = ws_arg;`. -/
theorem seg478 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (NL : NautyLink L)
    (hF : Fr L m₀ A S M) (hu : L.units[A.unit]? = some nauty) (hK : ∀ b, K b → b < m₀.next)
    {sw : Slot} (hlw : look S "worksize" = some sw) (hlayw : sw.lay = .int 4 true 4) {ws : Int}
    (hvw : sw.v = .int ws)
    {sa : Slot} (hla : look S "ws_arg" = some sa) (hlaya : sa.lay = .ptr) {qa : Ptr} (hva : sa.v = .ptr qa)
    (hs1 : SOK L A nauty m₀ "noncheaplevel" (NL.blk uNauty "noncheaplevel"))
    (ho1 : ObjB m₀ (NL.blk uNauty "noncheaplevel") 4 4)
    (hs2 : SOK L A nauty m₀ "eqlev_canon" (NL.blk uNauty "eqlev_canon"))
    (ho2 : ObjB m₀ (NL.blk uNauty "eqlev_canon") 4 4)
    (hs3 : SOK L A nauty m₀ "workspace" (NL.blk uNauty "workspace"))
    (ho3 : ObjB m₀ (NL.blk uNauty "workspace") 8 8)
    (hsm : SOK L A nauty m₀ "m" (NL.blk uNauty "m")) {mv : Int} (him : IntAt m₀ (NL.blk uNauty "m") 0 mv)
    (h12 : NL.blk uNauty "noncheaplevel" ≠ NL.blk uNauty "eqlev_canon")
    (h13 : NL.blk uNauty "noncheaplevel" ≠ NL.blk uNauty "workspace")
    (h23 : NL.blk uNauty "eqlev_canon" ≠ NL.blk uNauty "workspace")
    (hm1 : NL.blk uNauty "m" ≠ NL.blk uNauty "noncheaplevel") (hm2 : NL.blk uNauty "m" ≠ NL.blk uNauty "eqlev_canon")
    (hK1 : ¬ K (NL.blk uNauty "noncheaplevel")) (hK2 : ¬ K (NL.blk uNauty "eqlev_canon"))
    (hK3 : ¬ K (NL.blk uNauty "workspace"))
    (hmv : 0 ≤ mv ∧ 2 * mv < 2 ^ 31) (hws : 2 * mv ≤ ws)
    (p : Nat → SrcPos) {rest : List Stmt}
    (hI : I (.stmt (nau.L478 p) (.seq (nau.L479 p :: nau.L481 p :: rest) k) A stk M, log))
    (h : ∀ m' M', Fr L m' A S M' →
      Wc m₀ m' [(NL.blk uNauty "workspace", .ptr 0 qa), (NL.blk uNauty "eqlev_canon", .num 0 4 true (-1)),
        (NL.blk uNauty "noncheaplevel", .num 0 4 true 1)] →
      I (.stmt .null (.seq rest k) A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null (.seq rest k) A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L478 p) (.seq (nau.L479 p :: nau.L481 p :: rest) k) A stk M, log) := by
  unfold nau.L478 at hI ⊢
  refine reach_wc hIK hF (Wc.refl m₀) hK (asgL_staticInt hT hF hu hs1 ho1 (v := 1) rfl) hs1.2.2.1 ho1.shared hK1
    (storeInt_holds ho1 (by omega) (by omega)) (by simp) hI ?_
  intro m₁ M₁ hF₁ hW₁ hI₁
  refine reach_nullSeq hIK hI₁ fun hI₁ => ?_
  unfold nau.L479 at hI₁ ⊢
  have hs2₁ := hW₁.sok hs2
  have ho2₁ := hW₁.objB _ _ _ ho2
  refine reach_wc hIK hF₁ hW₁ hK (asgL_staticInt hT hF₁ hu hs2₁ ho2₁ (v := -1) pv_neg1) hs2₁.2.2.1 ho2₁.shared hK2
    (storeInt_holds ho2₁ (by omega) (by omega))
    (fun e he hb => by simp only [List.mem_singleton] at he; subst he; exact absurd hb h12) hI₁ ?_
  intro m₂ M₂ hF₂ hW₂ hI₂
  refine reach_nullSeq hIK hI₂ fun hI₂ => ?_
  unfold nau.L481 at hI₂ ⊢
  have hsm₂ := hW₂.sok hsm
  have him₂ : IntAt m₂ (NL.blk uNauty "m") 0 mv := hW₂.intAt (by simp [hm1, hm2]) him
  refine reach_vcg_iteC hIK hF₂ (x := 1) ?_ (by rw [hW₂.next]; exact hK) hI₂ ?_ (fun _ _ _ _ _ hx _ => absurd hx (by decide))
  · refine condVal_of_pureVal ((pv_cmpO (x := ws) (y := 2 * mv) ?_ ?_ rfl rfl _).trans ?_)
    · exact FrB.pureVal hF₂ hlw hlayw hvw ⟨rfl, by rw [hT]; rfl⟩
    · refine pv_arithO rfl (pv_sok hT hF₂ hu hsm₂ him₂ rfl) rfl rfl ?_ _
      simp only [intArith, ↓reduceIte, checkS, FitsSigned]
      rw [ite_eq_left (by constructor <;> omega)]
    · simp [cmpNum]; omega
  intro cs M₃ hF₃ _ _ _ hI₃
  have hW₃ := hW₂.same (m' := addCons m₂ cs) rfl rfl (attrsFrame_addCons m₂ cs)
  unfold nau.L482 at hI₃ ⊢
  have hs3₃ := hW₃.sok hs3
  have ho3₃ := hW₃.objB _ _ _ ho3
  exact reach_wc hIK hF₃ hW₃ hK
    (asgL_staticPtr hF₃ hu hs3₃ ho3₃ (FrB.ptrVal hF₃ hla hlaya hva ⟨rfl, by rw [hT]; rfl⟩) rfl (by rw [hT]; rfl))
    hs3₃.2.2.1 ho3₃.shared hK3 (storePtr_holds ho3₃ qa)
    (fun e he hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact absurd hb h23
      · exact absurd hb h13) hI₃ h

/-! ### Stores into `stats`'s counters -/

theorem ObjB.lt_size {m : Mem} {b : BlockId} {sz al : Nat} (h : ObjB m b sz al) :
    ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ sz ≤ blk.size := by
  obtain ⟨blk, hb, h1, h2, h3, -⟩ := h
  exact ⟨blk, hb, h1, by simp [Block.isObject, h2], h3⟩

/-- `stats->f`, the `statsblk` member `i` of type `t`. -/
@[reducible] noncomputable def statsM (i : Nat) (t : QualType) (l₁ l₂ l₃ l₄ : SrcPos) : Ast.Expr :=
  .mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.global "stats")) nau.ty22 .lvalue l₁) false false [])
    nau.ty22 .rvalue l₂) false) nau.ty23 .lvalue l₃) 39 i) t .lvalue l₄

/-- **`stats->f = rhs;`**, an integer member at `o` of the `statsblk`
that the static `stats` points at, recorded as a cell. -/
theorem reach_statsNum (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) {m : Mem}
    (hF : Fr L m A S M) (hu : L.units[A.unit]? = some nauty) {ws : List (BlockId × Cell)} (hW : Wc m₀ m ws)
    (hK : ∀ b, K b → b < m₀.next) {sb bst : BlockId} (hs : SOK L A nauty m₀ "stats" sb)
    (hp : PtrAt m₀ sb 0 (.blk bst 0 .whole)) (hsb : sb ∉ ws.map Prod.fst) (hob : ObjB m₀ bst 88 8)
    (hbn : bst < m₀.next) (hKb : ¬ K bst) {i o : Nat}
    (hmo : (memberOf (L.comps A.unit) 39 i).map Member.offset = some o) {w : Nat} (hw : w = 4 ∨ w = 8)
    (hd : w ∣ o) (hle : o + w ≤ 88) {t : QualType} (ht : intTy t = true) {sg : Bool}
    (hacc : accessOf L.target (L.enums A.unit) t = some (.int w sg, w)) {rhs : Ast.Expr} {v : Int}
    (hr : pureVal ⟨L, A⟩ M rhs = some v) (hv : wrapInt sg w v = v)
    (hold : ∀ e ∈ ws, e.1 = bst → e.2.off + e.2.size ≤ o ∨ o + w ≤ e.2.off)
    {l₁ l₂ l₃ l₄ : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hI : I (.stmt (.expr (.mk (.assign (statsM i t l₁ l₂ l₃ l₄) rhs) ty cat loc)) k A stk M, log))
    (h : ∀ m' M', Fr L m' A S M' → Wc m₀ m' ((bst, .num o w sg v) :: ws) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign (statsM i t l₁ l₂ l₃ l₄) rhs) ty cat loc)) k A stk M, log) := by
  have hsz : compSize (L.comps A.unit) 39 = some 88 := by unfold Linked.comps; rw [hu]; rfl
  have hw8 : w ∣ 8 := by rcases hw with rfl | rfl <;> decide
  obtain ⟨mb, hmb, rfl⟩ : ∃ mb, memberOf (L.comps A.unit) 39 i = some mb ∧ mb.offset = o := by
    cases h' : memberOf (L.comps A.unit) 39 i with
    | none => rw [h'] at hmo; cases hmo
    | some mb => rw [h'] at hmo; exact ⟨mb, rfl, Option.some.inj hmo⟩
  have hs' := hW.sok hs
  have hp' := hW.ptrAt hsb hp
  have hob₁ := hW.objB _ _ _ hob
  have hbn₁ : bst < m.next := by rw [hW.next]; exact hbn
  have hobM := hob₁.blocks (blocks_lt hF hbn₁)
  have hpe := pv_staticPtr (t' := nau.ty22) (cat := .rvalue) (l := l₁) (l' := l₂) (f₁ := false) (f₂ := false)
    (rp := []) hF hu hs' hp' (t := nau.ty22) rfl (by rw [hT]; rfl) (.inl rfl)
  obtain ⟨blk, hb, h1, h2, h3⟩ := hobM.lt_size
  have hadd : (addPtr M (.blk bst 0 .whole) 88).isSome := by simp [addPtr, hb, h1, h2]; omega
  have hl := locVal_memberDeref (t := t) (l := l₄) (dt := nau.ty23) (l₀ := l₃) (sb := false) hpe hmb hsz
    (by omega) hadd
  simp only [Nat.zero_add] at hl
  have hvf : volFree ⟨L, A⟩ (statsM i t l₁ l₂ l₃ l₄) = true := by
    simp [volFree, namedObj, ptrObj, pendAcc, Linked.comps, hu]
  refine reach_wc hIK hF hW hK (asgL_int hl hvf ht hacc (hobM.slotAt hw hw8 hd hle) hr) hbn₁ hob₁.shared hKb
    (hob₁.store_num hw hw8 hd hle hv) (fun e he hb' => ?_) hI h
  have hv' := hW.vals e he
  rw [hb'] at hv'
  exact hv'.setMem_disj (by rw [VerifiedCC.Logic.bytesInt_length]; exact hold e he hb')

/-! ### 470-476 -/

/-- **470-476**: `stats`'s counters `grpsize2`, `numgenerators`,
`numnodes`, `numbadleaves`, `tctotal`, `canupdates` set to 0 and
`numorbits` to `n`. -/
theorem seg470 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (NL : NautyLink L)
    (hF : Fr L m₀ A S M) (hu : L.units[A.unit]? = some nauty) (hK : ∀ b, K b → b < m₀.next)
    {bst : BlockId} (hs : SOK L A nauty m₀ "stats" (NL.blk uNauty "stats"))
    (hp : PtrAt m₀ (NL.blk uNauty "stats") 0 (.blk bst 0 .whole)) (hsb : NL.blk uNauty "stats" ≠ bst)
    (hob : ObjB m₀ bst 88 8) (hbn : bst < m₀.next) (hKb : ¬ K bst)
    (hsn : SOK L A nauty m₀ "n" (NL.blk uNauty "n")) {nv : Int} (hin : IntAt m₀ (NL.blk uNauty "n") 0 nv)
    (hnb : NL.blk uNauty "n" ≠ bst) (hnv : -2 ^ 31 ≤ nv ∧ nv < 2 ^ 31)
    (p : Nat → SrcPos) {rest : List Stmt}
    (hI : I (.stmt (nau.L470 p) (.seq (nau.L471 p :: nau.L472 p :: nau.L473 p :: nau.L474 p :: nau.L475 p ::
      nau.L476 p :: rest) k) A stk M, log))
    (h : ∀ m' M', Fr L m' A S M' →
      Wc m₀ m' [(bst, .num 12 4 true nv), (bst, .num 56 8 false 0), (bst, .num 48 8 false 0),
        (bst, .num 32 8 false 0), (bst, .num 24 8 false 0), (bst, .num 16 4 true 0), (bst, .num 8 4 true 0)] →
      I (.stmt .null (.seq rest k) A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null (.seq rest k) A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L470 p) (.seq (nau.L471 p :: nau.L472 p :: nau.L473 p :: nau.L474 p ::
      nau.L475 p :: nau.L476 p :: rest) k) A stk M, log) := by
  unfold nau.L470 at hI ⊢
  refine reach_statsNum hIK hT hF hu (Wc.refl m₀) hK hs hp (by simp) hob hbn hKb (i := 1) (o := 8)
    (by unfold Linked.comps; rw [hu]; rfl) (.inl rfl) (by decide) (by omega) rfl (by rw [hT]; rfl) (v := 0) rfl (by decide)
    (by simp) hI ?_
  intro m₁ M₁ hF₁ hW₁ hI₁
  refine reach_nullSeq hIK hI₁ fun hI₁ => ?_
  unfold nau.L471 at hI₁ ⊢
  refine reach_statsNum hIK hT hF₁ hu hW₁ hK hs hp (by simp [hsb]) hob hbn hKb (i := 3) (o := 16)
    (by unfold Linked.comps; rw [hu]; rfl) (.inl rfl) (by decide) (by omega) rfl (by rw [hT]; rfl) (v := 0) rfl (by decide)
    (by simp [Cell.off, Cell.size]) hI₁ ?_
  intro m₂ M₂ hF₂ hW₂ hI₂
  refine reach_nullSeq hIK hI₂ fun hI₂ => ?_
  unfold nau.L472 at hI₂ ⊢
  refine reach_statsNum hIK hT hF₂ hu hW₂ hK hs hp (by simp [hsb]) hob hbn hKb (i := 5) (o := 24)
    (by unfold Linked.comps; rw [hu]; rfl) (.inr rfl) (by decide) (by omega) rfl (by rw [hT]; rfl) (v := 0) rfl (by decide)
    (by simp [Cell.off, Cell.size]) hI₂ ?_
  intro m₃ M₃ hF₃ hW₃ hI₃
  refine reach_nullSeq hIK hI₃ fun hI₃ => ?_
  unfold nau.L473 at hI₃ ⊢
  refine reach_statsNum hIK hT hF₃ hu hW₃ hK hs hp (by simp [hsb]) hob hbn hKb (i := 6) (o := 32)
    (by unfold Linked.comps; rw [hu]; rfl) (.inr rfl) (by decide) (by omega) rfl (by rw [hT]; rfl) (v := 0) rfl (by decide)
    (by simp [Cell.off, Cell.size]) hI₃ ?_
  intro m₄ M₄ hF₄ hW₄ hI₄
  refine reach_nullSeq hIK hI₄ fun hI₄ => ?_
  unfold nau.L474 at hI₄ ⊢
  refine reach_statsNum hIK hT hF₄ hu hW₄ hK hs hp (by simp [hsb]) hob hbn hKb (i := 8) (o := 48)
    (by unfold Linked.comps; rw [hu]; rfl) (.inr rfl) (by decide) (by omega) rfl (by rw [hT]; rfl) (v := 0) rfl (by decide)
    (by simp [Cell.off, Cell.size]) hI₄ ?_
  intro m₅ M₅ hF₅ hW₅ hI₅
  refine reach_nullSeq hIK hI₅ fun hI₅ => ?_
  unfold nau.L475 at hI₅ ⊢
  refine reach_statsNum hIK hT hF₅ hu hW₅ hK hs hp (by simp [hsb]) hob hbn hKb (i := 9) (o := 56)
    (by unfold Linked.comps; rw [hu]; rfl) (.inr rfl) (by decide) (by omega) rfl (by rw [hT]; rfl) (v := 0) rfl (by decide)
    (by simp [Cell.off, Cell.size]) hI₅ ?_
  intro m₆ M₆ hF₆ hW₆ hI₆
  refine reach_nullSeq hIK hI₆ fun hI₆ => ?_
  unfold nau.L476 at hI₆ ⊢
  have hn₆ : IntAt m₆ (NL.blk uNauty "n") 0 nv := hW₆.intAt (by simp [hnb]) hin
  exact reach_statsNum hIK hT hF₆ hu hW₆ hK hs hp (by simp [hsb]) hob hbn hKb (i := 2) (o := 12)
    (by unfold Linked.comps; rw [hu]; rfl) (.inl rfl) (by decide) (by omega) rfl (by rw [hT]; rfl)
    (pv_sok hT hF₆ hu (hW₆.sok hsn) hn₆ rfl) (wrapInt_signed (by simpa using hnv.1) (by simpa using hnv.2) (by decide))
    (by simp [Cell.off, Cell.size]) hI₆ h

/-! ### 489-494 -/

/-- **489-494**: `fmptr = workspace; stats->errstatus = 0;
needshortprune = FALSE; invarsuclevel = NAUTY_INFINITY;`. -/
theorem seg489 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (NL : NautyLink L)
    (hF : Fr L m₀ A S M) (hu : L.units[A.unit]? = some nauty) (hK : ∀ b, K b → b < m₀.next)
    (hsw : SOK L A nauty m₀ "workspace" (NL.blk uNauty "workspace")) {qw : Ptr}
    (hpw : PtrAt m₀ (NL.blk uNauty "workspace") 0 qw)
    (hsf : SOK L A nauty m₀ "fmptr" (NL.blk uNauty "fmptr")) (hof : ObjB m₀ (NL.blk uNauty "fmptr") 8 8)
    {bst : BlockId} (hs : SOK L A nauty m₀ "stats" (NL.blk uNauty "stats"))
    (hp : PtrAt m₀ (NL.blk uNauty "stats") 0 (.blk bst 0 .whole)) (hob : ObjB m₀ bst 88 8) (hbn : bst < m₀.next)
    (hsp : SOK L A nauty m₀ "needshortprune" (NL.blk uNauty "needshortprune"))
    (hop : ObjB m₀ (NL.blk uNauty "needshortprune") 4 4)
    (hsi : SOK L A nauty m₀ "invarsuclevel" (NL.blk uNauty "invarsuclevel"))
    (hoi : ObjB m₀ (NL.blk uNauty "invarsuclevel") 4 4)
    (hfs : NL.blk uNauty "fmptr" ≠ NL.blk uNauty "stats") (hfb : NL.blk uNauty "fmptr" ≠ bst)
    (hfp : NL.blk uNauty "fmptr" ≠ NL.blk uNauty "needshortprune")
    (hfi : NL.blk uNauty "fmptr" ≠ NL.blk uNauty "invarsuclevel")
    (hbp : bst ≠ NL.blk uNauty "needshortprune") (hbi : bst ≠ NL.blk uNauty "invarsuclevel")
    (hpi : NL.blk uNauty "needshortprune" ≠ NL.blk uNauty "invarsuclevel")
    (hKf : ¬ K (NL.blk uNauty "fmptr")) (hKb : ¬ K bst) (hKp : ¬ K (NL.blk uNauty "needshortprune"))
    (hKi : ¬ K (NL.blk uNauty "invarsuclevel"))
    (p : Nat → SrcPos) {rest : List Stmt}
    (hI : I (.stmt (nau.L489 p) (.seq (nau.L492 p :: nau.L493 p :: nau.L494 p :: rest) k) A stk M, log))
    (h : ∀ m' M', Fr L m' A S M' →
      Wc m₀ m' [(NL.blk uNauty "invarsuclevel", .num 0 4 true 2000000002),
        (NL.blk uNauty "needshortprune", .num 0 4 true 0), (bst, .num 20 4 true 0),
        (NL.blk uNauty "fmptr", .ptr 0 qw)] →
      I (.stmt .null (.seq rest k) A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null (.seq rest k) A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L489 p) (.seq (nau.L492 p :: nau.L493 p :: nau.L494 p :: rest) k) A stk M,
      log) := by
  unfold nau.L489 at hI ⊢
  refine reach_wc hIK hF (Wc.refl m₀) hK
    (asgL_staticPtr hF hu hsf hof (pv_staticPtr hF hu hsw hpw rfl (by rw [hT]; rfl) (.inl rfl)) rfl (by rw [hT]; rfl))
    hsf.2.2.1 hof.shared hKf (storePtr_holds hof qw) (by simp) hI ?_
  intro m₁ M₁ hF₁ hW₁ hI₁
  refine reach_nullSeq hIK hI₁ fun hI₁ => ?_
  unfold nau.L492 at hI₁ ⊢
  refine reach_statsNum hIK hT hF₁ hu hW₁ hK hs hp (by simp [Ne.symm hfs]) hob hbn hKb (i := 4) (o := 20)
    (by unfold Linked.comps; rw [hu]; rfl) (.inl rfl) (by decide) (by omega) rfl (by rw [hT]; rfl) (v := 0) rfl
    (by decide) (fun e he hb => by simp only [List.mem_singleton] at he; subst he; exact absurd hb hfb) hI₁ ?_
  intro m₂ M₂ hF₂ hW₂ hI₂
  refine reach_nullSeq hIK hI₂ fun hI₂ => ?_
  unfold nau.L493 at hI₂ ⊢
  have hsp₂ := hW₂.sok hsp
  have hop₂ := hW₂.objB _ _ _ hop
  refine reach_wc hIK hF₂ hW₂ hK (asgL_staticInt hT hF₂ hu hsp₂ hop₂ (v := 0) rfl) hsp₂.2.2.1 hop₂.shared hKp
    (storeInt_holds hop₂ (by omega) (by omega))
    (fun e he hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact absurd hb hbp
      · exact absurd hb hfp) hI₂ ?_
  intro m₃ M₃ hF₃ hW₃ hI₃
  refine reach_nullSeq hIK hI₃ fun hI₃ => ?_
  unfold nau.L494 at hI₃ ⊢
  have hsi₃ := hW₃.sok hsi
  have hoi₃ := hW₃.objB _ _ _ hoi
  exact reach_wc hIK hF₃ hW₃ hK (asgL_staticInt hT hF₃ hu hsi₃ hoi₃ (v := 2000000002) rfl) hsi₃.2.2.1 hoi₃.shared
    hKi (storeInt_holds hoi₃ (by omega) (by omega))
    (fun e he hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact absurd hb hpi
      · exact absurd hb hbi
      · exact absurd hb hfi) hI₃ h

/-! ### 289-349 -/

/-- **An `if` with no `else`, its test false**, the `Wc` kept. -/
theorem reach_ifNull (hIK : VCG.IKeep I K) {m : Mem} (hF : Fr L m A S M) {ws : List (BlockId × Cell)}
    (hW : Wc m₀ m ws) (hK : ∀ b, K b → b < m₀.next) {c : Ast.Expr} {t : Stmt}
    (hv : condVal ⟨L, A⟩ M c = some 0) (hI : I (.stmt (.ite c t .null) k A stk M, log))
    (h : ∀ m' M', Fr L m' A S M' → Wc m₀ m' ws → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite c t .null) k A stk M, log) :=
  reach_vcg_iteC hIK hF hv (by rw [hW.next]; exact hK) hI (fun _ _ _ _ _ hx _ => absurd rfl hx)
    (fun cs M' hF' _ _ _ hI' => h _ M' hF' (hW.same rfl rfl (attrsFrame_addCons m cs)) hI')

/-- **289-349**: with `0 < n_arg ≤ 64 * m_arg`, `n_arg ≤ NAUTY_INFINITY-2`, and `m_arg` at most
`NAUTY_INFINITY/WORDSIZE+1`, the size checks 289 and 296 and the test
`n_arg == 0` are false, then `m = m_arg; n = n_arg;`. -/
theorem seg289 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (NL : NautyLink L)
    (hF : Fr L m₀ A S M) (hu : L.units[A.unit]? = some nauty) (hK : ∀ b, K b → b < m₀.next)
    {sm : Slot} (hlm : look S "m_arg" = some sm) (hlaym : sm.lay = .int 4 true 4) {mv : Int} (hvm : sm.v = .int mv)
    {sn : Slot} (hln : look S "n_arg" = some sn) (hlayn : sn.lay = .int 4 true 4) {nv : Int} (hvn : sn.v = .int nv)
    (hn1 : 0 < nv) (hn2 : nv ≤ 64 * mv) (hn3 : nv ≤ 2000000000) (hm : mv ≤ 31250001)
    (hsm : SOK L A nauty m₀ "m" (NL.blk uNauty "m")) (hom : ObjB m₀ (NL.blk uNauty "m") 4 4)
    (hsn : SOK L A nauty m₀ "n" (NL.blk uNauty "n")) (hon : ObjB m₀ (NL.blk uNauty "n") 4 4)
    (hmn : NL.blk uNauty "m" ≠ NL.blk uNauty "n") (hKm : ¬ K (NL.blk uNauty "m")) (hKn : ¬ K (NL.blk uNauty "n"))
    (p : Nat → SrcPos) {rest : List Stmt}
    (hI : I (.stmt (nau.L289 p) (.seq (nau.L296 p :: nau.L318 p :: nau.L348 p :: nau.L349 p :: rest) k) A stk M,
      log))
    (h : ∀ m' M', Fr L m' A S M' →
      Wc m₀ m' [(NL.blk uNauty "n", .num 0 4 true nv), (NL.blk uNauty "m", .num 0 4 true mv)] →
      I (.stmt .null (.seq rest k) A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null (.seq rest k) A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L289 p) (.seq (nau.L296 p :: nau.L318 p :: nau.L348 p :: nau.L349 p :: rest)
      k) A stk M, log) := by
  unfold nau.L289 at hI ⊢
  refine reach_ifNull hIK hF (Wc.refl m₀) hK ?_ hI ?_
  · refine condVal_of_pureVal ((pv_cmpO (x := mv) (y := 31250001) ?_ (pv_arithO (x := 31250000) (y := 1)
      (pv_arithO (x := 2000000002) (y := 64) rfl rfl rfl rfl (by decide) _) rfl rfl rfl rfl _) rfl rfl _).trans ?_)
    · exact FrB.pureVal hF hlm hlaym hvm ⟨rfl, by rw [hT]; rfl⟩
    · simp [cmpNum]; omega
  intro m₁ M₁ hF₁ hW₁ hI₁
  refine reach_nullSeq hIK hI₁ fun hI₁ => ?_
  unfold nau.L296 at hI₁ ⊢
  have hn₁ : ∀ {l₁ l₂ : SrcPos}, pureVal ⟨L, A⟩ M₁ (.mk (.conv .lvalue (.mk (.var (.local "n_arg")) nau.ty3 .lvalue l₁)
      false false []) nau.ty3 .rvalue l₂) = some nv := FrB.pureVal hF₁ hln hlayn hvn ⟨rfl, by rw [hT]; rfl⟩
  have hm₁ : ∀ {l₁ l₂ : SrcPos}, pureVal ⟨L, A⟩ M₁ (.mk (.conv .lvalue (.mk (.var (.local "m_arg")) nau.ty3 .lvalue l₁)
      false false []) nau.ty3 .rvalue l₂) = some mv := FrB.pureVal hF₁ hlm hlaym hvm ⟨rfl, by rw [hT]; rfl⟩
  refine reach_ifNull hIK hF₁ hW₁ hK ?_ hI₁ ?_
  · refine (condVal_logOr (x := 0) (y := 0) (ov_cond (condVal_of_pureVal ((pv_cmpO (x := nv) (y := 2000000000) hn₁ rfl rfl
      rfl _).trans ?_))) (ov_cond (condVal_of_pureVal ((pv_cmpO (x := nv) (y := 64 * mv) hn₁
      (pv_arithO (x := 64) (y := mv) rfl hm₁ rfl rfl ?_ _) rfl rfl _).trans ?_)))).trans rfl
    · simp [cmpNum]; omega
    · simp only [intArith, ↓reduceIte, checkS, FitsSigned]
      rw [ite_eq_left (by constructor <;> omega)]
    · simp [cmpNum]; omega
  intro m₂ M₂ hF₂ hW₂ hI₂
  refine reach_nullSeq hIK hI₂ fun hI₂ => ?_
  unfold nau.L318 at hI₂ ⊢
  refine reach_ifNull hIK hF₂ hW₂ hK ?_ hI₂ ?_
  · refine condVal_of_pureVal ((pv_cmpO (x := nv) (y := 0)
      (FrB.pureVal hF₂ hln hlayn hvn ⟨rfl, by rw [hT]; rfl⟩) rfl rfl rfl _).trans ?_)
    simp [cmpNum]; omega
  intro m₃ M₃ hF₃ hW₃ hI₃
  refine reach_nullSeq hIK hI₃ fun hI₃ => ?_
  unfold nau.L348 at hI₃ ⊢
  have hsm₃ := hW₃.sok hsm
  have hom₃ := hW₃.objB _ _ _ hom
  refine reach_wc hIK hF₃ hW₃ hK (asgL_staticInt hT hF₃ hu hsm₃ hom₃
      (FrB.pureVal hF₃ hlm hlaym hvm ⟨rfl, by rw [hT]; rfl⟩)) hsm₃.2.2.1 hom₃.shared hKm
    (storeInt_holds hom₃ (by omega) (by omega)) (by simp) hI₃ ?_
  intro m₄ M₄ hF₄ hW₄ hI₄
  refine reach_nullSeq hIK hI₄ fun hI₄ => ?_
  unfold nau.L349 at hI₄ ⊢
  have hsn₄ := hW₄.sok hsn
  have hon₄ := hW₄.objB _ _ _ hon
  exact reach_wc hIK hF₄ hW₄ hK (asgL_staticInt hT hF₄ hu hsn₄ hon₄
      (FrB.pureVal hF₄ hln hlayn hvn ⟨rfl, by rw [hT]; rfl⟩)) hsn₄.2.2.1 hon₄.shared hKn
    (storeInt_holds hon₄ (by omega) (by omega))
    (fun e he hb => by simp only [List.mem_singleton] at he; subst he; exact absurd hb hmn) hI₄ h

/-! ### 374-375 -/

/-- **374-375**: `alloc_m = m; tcnode0.next = NULL;`. -/
theorem seg374 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (NL : NautyLink L)
    (hF : Fr L m₀ A S M) (hu : L.units[A.unit]? = some nauty) (hK : ∀ b, K b → b < m₀.next)
    (hsm : SOK L A nauty m₀ "m" (NL.blk uNauty "m")) {mv : Int} (him : IntAt m₀ (NL.blk uNauty "m") 0 mv)
    (hmv : -2 ^ 31 ≤ mv ∧ mv < 2 ^ 31)
    (hsa : SOK L A nauty m₀ "alloc_m" (NL.blk uNauty "alloc_m")) (hoa : ObjB m₀ (NL.blk uNauty "alloc_m") 4 4)
    (hst : SOK L A nauty m₀ "tcnode0" (NL.blk uNauty "tcnode0")) (hot : ObjB m₀ (NL.blk uNauty "tcnode0") 16 8)
    (hat : NL.blk uNauty "alloc_m" ≠ NL.blk uNauty "tcnode0")
    (hKa : ¬ K (NL.blk uNauty "alloc_m")) (hKt : ¬ K (NL.blk uNauty "tcnode0"))
    (p : Nat → SrcPos) {rest : List Stmt}
    (hI : I (.stmt (nau.L374 p) (.seq (nau.L375 p :: rest) k) A stk M, log))
    (h : ∀ m' M', Fr L m' A S M' →
      Wc m₀ m' [(NL.blk uNauty "tcnode0", .ptr 0 (.addr 0)), (NL.blk uNauty "alloc_m", .num 0 4 true mv)] →
      I (.stmt .null (.seq rest k) A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null (.seq rest k) A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L374 p) (.seq (nau.L375 p :: rest) k) A stk M, log) := by
  unfold nau.L374 at hI ⊢
  refine reach_wc hIK hF (Wc.refl m₀) hK (asgL_staticInt hT hF hu hsa hoa (pv_sok hT hF hu hsm him rfl))
    hsa.2.2.1 hoa.shared hKa (storeInt_holds hoa hmv.1 hmv.2) (by simp) hI ?_
  intro m₁ M₁ hF₁ hW₁ hI₁
  refine reach_nullSeq hIK hI₁ fun hI₁ => ?_
  unfold nau.L375 at hI₁ ⊢
  have hst₁ := hW₁.sok hst
  have hot₁ := hW₁.objB _ _ _ hot
  have hbn : NL.blk uNauty "tcnode0" < m₁.next := hst₁.2.2.1
  have hotM := hot₁.blocks (blocks_lt hF₁ hbn)
  obtain ⟨mb, hmb, hoff⟩ : ∃ mb, memberOf (L.comps A.unit) 50 0 = some mb ∧ mb.offset = 0 := by
    unfold Linked.comps; rw [hu]; exact ⟨_, rfl, rfl⟩
  have hsz : compSize (L.comps A.unit) 50 = some 16 := by unfold Linked.comps; rw [hu]; rfl
  obtain ⟨blk, hb, h1, h2, h3⟩ := hotM.lt_size
  have hadd : (addPtr M₁ (.blk (NL.blk uNauty "tcnode0") 0 .whole) 16).isSome := by
    simp [addPtr, hb, h1, h2]; omega
  have hl := locVal_memberV (X := ⟨L, A⟩) (m := M₁) (t := nau.ty51) (l := p 852)
    (locVal_var (r := .global "tcnode0" none) (t := nau.ty50) (l := p 851)
      (show refBlock ⟨L, A⟩ (.global "tcnode0" none) = some (NL.blk uNauty "tcnode0") from hst₁.1)) hmb hsz
    (by omega) hadd
  rw [hoff] at hl
  exact reach_wc hIK hF₁ hW₁ hK
    (asgL_ptr hl (by simp only [volFree, namedObj, Linked.comps, hu]; rfl) rfl (by rw [hT]; rfl)
      (hotM.slotAt (.inr rfl) (Nat.dvd_refl _) (Nat.dvd_zero _) (by omega)) (pv_NULL rfl rfl))
    hbn hot₁.shared hKt (storePtr_holds (hot₁.mono (by omega)) (.addr 0))
    (fun e he hb => by simp only [List.mem_singleton] at he; subst he; exact absurd hb hat) hI₁ h

/-! ### 272: the `dispatchvec` copy -/

/-- A member that is a pointer, not a bit-field nor `volatile`. -/
def ptrMember (mb : Member) : Bool :=
  mb.bitField.isNone && !mb.type.quals.volatile && match mb.type.ty with
    | .pointer _ => true
    | _ => false

theorem ptrMember_ty {mb : Member} (h : ptrMember mb = true) :
    mb.bitField = none ∧ mb.type.quals.volatile = false ∧ ∃ q, mb.type.ty = .pointer q := by
  simp only [ptrMember, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  split at h3
  · exact ⟨_, ‹_›⟩
  · cases h3

theorem noVolIn_ptrs {cs : Array Composite} {c : CompositeId} {d : Composite} (hd : cs[c]? = some d)
    (hm : d.members.toList.all ptrMember = true) {q : QualType} (hq : q.quals.volatile = false)
    (ht : q.ty = .composite c) : ¬ VolIn cs q := by
  intro h
  cases h with
  | here h => simp_all
  | elem h => rw [ht] at h; cases h
  | member h hmo hv _ =>
    rw [ht] at h; cases h
    simp only [memberOf, hd] at hmo
    have hmem := Array.mem_of_getElem? hmo
    obtain ⟨-, h2, q', h3⟩ := ptrMember_ty (List.all_eq_true.mp hm _ (Array.mem_toList_iff.mpr hmem))
    cases hv with
    | here h => simp_all
    | elem h => rw [h3] at h; cases h
    | member h => rw [h3] at h; cases h

theorem laidOut_ptrs {T : Target} {es : Array EnumInfo} {cs : Array Composite} {c : CompositeId} {d : Composite}
    (hd : cs[c]? = some d) (hm : d.members.toList.all ptrMember = true) : LaidOut T cs es (.composite c) := by
  have hm' : ∀ mb ∈ d.members, ∃ q, mb.type.ty = .pointer q := fun mb hmb =>
    (ptrMember_ty (List.all_eq_true.mp hm _ (Array.mem_toList_iff.mpr hmb))).2.2
  refine .comp hd (fun mb hmb _ _ => ?_) fun mb hmb _ => ?_
  · obtain ⟨q, hq⟩ := hm' mb hmb; simp [hq, layoutSize, scalarSize]
  · obtain ⟨q, hq⟩ := hm' mb hmb; exact .leaf (by simp [hq]) (by simp [hq])

/-- Byte `o` of the structure `d` is a byte of a pointer member. -/
def ptrCovered (T : Target) (cs : Array Composite) (es : Array EnumInfo) (d : Composite) (o : Nat) : Bool :=
  d.members.toList.any fun mb => ptrMember mb && match layoutSize T cs es mb.type.ty with
    | some s => decide (mb.offset ≤ o) && decide (o < mb.offset + s)
    | none => false

theorem noPad_ptrs {T : Target} {es : Array EnumInfo} {cs : Array Composite} {c : CompositeId} {d : Composite}
    (hd : cs[c]? = some d) (hc : (List.range d.size).all (ptrCovered T cs es d) = true) (o : Nat) :
    ¬ PadAt T cs es (.composite c) o := by
  intro h
  cases h with
  | comp hd' hlt _ hp =>
    rw [hd] at hd'; cases hd'
    have hco := List.all_eq_true.mp hc o (List.mem_range.mpr hlt)
    simp only [ptrCovered, List.any_eq_true] at hco
    obtain ⟨mb, hmb, hco⟩ := hco
    simp only [Bool.and_eq_true] at hco
    obtain ⟨him, hcov⟩ := hco
    obtain ⟨hbf, -, q, hq⟩ := ptrMember_ty him
    split at hcov
    · rename_i s hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcov
      have hcv : memberCovers T cs es mb o := by
        simp only [memberCovers, hbf]
        exact ⟨hcov.1, fun s' hs' => by rw [hs] at hs'; cases hs'; exact hcov.2⟩
      have := hp _ (Array.mem_toList_iff.mp hmb) hcv
      rw [hq] at this
      cases this
    · cases hcov

theorem ObjB.slotAt8 {m : Mem} {b : BlockId} {sz : Nat} (h : ObjB m b sz 8) {n : Nat} (hn : 0 < n) (hle : n ≤ sz) :
    SlotAt m b 0 n 8 := by
  obtain ⟨blk, hb, h1, h2, h3, h4, h5, h6, -⟩ := h
  exact ⟨blk, hb, ⟨hn, h1, by simp [Block.isObject, h2], by omega, h4, Nat.dvd_zero _, by decide, h5⟩,
    writableBytes_of_blockConstFree (by simp [Block.isWritable, h2]) h6 _ _⟩

/-- **272**: `dispatch = *(options->dispatch);` (after 265's test,
`PtrTests.reach_265`): `options` points at an `optionblk` whose
`dispatch` member points at a readable 88-byte `dispatchvec` with bytes
`bs`, which the static `dispatch` then holds. -/
theorem seg272 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (NL : NautyLink L)
    (hF : Fr L m₀ A S M) (hu : L.units[A.unit]? = some nauty) (hK : ∀ b, K b → b < m₀.next)
    {sl : Slot} (hl : look S "options" = some sl) (hlo : LayOK L A nau.ty0 .ptr) {ob : BlockId}
    (hc : ptrCellAt M sl.b 0 8 = some (.blk ob 0 .whole)) (hob : ob < m₀.next) (hL : LiveObj m₀ ob 128)
    {dg : BlockId} (hp : PtrAt m₀ ob 104 (.blk dg 0 .whole)) (hdb : dg < m₀.next) (hdr : ReadAt m₀ dg 0 88 8)
    {bs : List AByte} (hbs : bytesAt m₀ dg 0 88 = some bs)
    (hsd : SOK L A nauty m₀ "dispatch" (NL.blk uNauty "dispatch")) (hod : ObjB m₀ (NL.blk uNauty "dispatch") 88 8)
    (hne : NL.blk uNauty "dispatch" ≠ dg) (hKd : ¬ K (NL.blk uNauty "dispatch"))
    (p : Nat → SrcPos) (hI : I (.stmt (nau.L272 p) k A stk M, log))
    (h : ∀ m' M', Fr L m' A S M' → Wc m₀ m' [(NL.blk uNauty "dispatch", .bytes 0 bs)] →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L272 p) k A stk M, log) := by
  have he := blocks_lt hF hob
  have hed := blocks_lt hF hdb
  have hpo := FrB.ptrVal_at (l₁ := p 30) (l₂ := p 31) (f₁ := false) (f₂ := false) (rp := []) (c := .rvalue)
    (t' := nau.ty0) hF hl hlo hc
  have hL' : LiveObj M ob 128 := by
    obtain ⟨blk, hb, h1, h2, h3⟩ := hL; exact ⟨blk, he.trans hb, h1, h2, h3⟩
  have hp' : PtrAt M ob 104 (.blk dg 0 .whole) := by unfold PtrAt; rw [ptrCellAt_blocks he]; exact hp
  have hdp := pv_derefMember (l₀ := p 32) (l := p 33) (l' := p 34) (f₁ := false) (f₂ := false) (rp := [])
    (t' := nau.ty2) (cat := .rvalue) (dt := nau.ty1) (sb := false) (c := 40) (i := 18) (t := nau.ty2) hpo
    (by unfold Linked.comps; rw [hu]; rfl) (by unfold Linked.comps; rw [hu]; rfl)
    (by omega) hL' hp' rfl (by rw [hT]; rfl) (.inl rfl) (by simp [volFree, namedObj, ptrObj, pendAcc, Linked.comps, hu])
  have hbd := hsd.2.2.1
  have hodM := hod.blocks (blocks_lt hF hbd)
  have hlen : bs.length = 88 := by
    unfold bytesAt at hbs
    cases hb : m₀.blocks dg with
    | none => rw [hb] at hbs; cases hbs
    | some blk => rw [hb] at hbs; cases hbs; exact getBytes_length _ _ _
  have hcs : (L.comps A.unit)[41]? = nauty.composites[41]? := by unfold Linked.comps; rw [hu]
  have ha : AsgAgg ⟨L, A⟩ M (.mk (.var (.global "dispatch")) nau.ty15 .lvalue (p 29))
      (.mk (.deref (.mk (.conv .lvalue (.mk (.member (.mk (.deref (.mk (.conv .lvalue
        (.mk (.var (.local "options")) nau.ty0 .lvalue (p 30)) false false []) nau.ty0 .rvalue (p 31)) false) nau.ty1
        .lvalue (p 32)) 40 18) nau.ty2 .lvalue (p 33)) false false []) nau.ty2 .rvalue (p 34)) false) nau.ty15
        .lvalue (p 35))
      (NL.blk uNauty "dispatch") 0 dg 0 88 8 bs := {
      loc := locVal_var (show refBlock ⟨L, A⟩ (.global "dispatch" none) = some (NL.blk uNauty "dispatch") from hsd.1),
      srcLoc := by simp only [locVal]; exact hdp,
      vol := volFree_global hu hsd.2.1,
      srcVol := by simp [volFree, namedObj, ptrObj, pendAcc],
      arrVol := by simp only [arrNoVol, namedObj, Linked.comps, hu]; rfl,
      srcArrVol := by simp [arrNoVol, namedObj, ptrObj, pendAcc],
      nonvol := rfl,
      srcNonvol := rfl,
      sameTy := rfl,
      comp := ⟨41, rfl⟩,
      noVolIn := noVolIn_ptrs (hcs.trans rfl) (by decide) rfl rfl,
      size := by unfold Linked.comps Linked.enums; rw [hu, hT]; rfl,
      align := by unfold Linked.comps Linked.enums; rw [hu, hT]; rfl,
      laid := laidOut_ptrs (hcs.trans rfl) (by decide),
      noPad := fun o _ => by
        unfold Linked.comps Linked.enums; rw [hu, hT]
        exact noPad_ptrs rfl (by decide) o,
      read := by obtain ⟨blk, hb, hok⟩ := hdr; exact ⟨blk, hed.trans hb, hok⟩,
      bytes := by unfold bytesAt at hbs ⊢; rw [hed]; exact hbs,
      slot := hodM.slotAt8 (by decide) (Nat.le_refl _),
      overlap := .inr (.inl hne)
    }
  unfold nau.L272 at hI ⊢
  refine reach_vcg_assignAggLt hIK hF ha hbd (fun blk h' => hod.shared blk (by rw [← blocks_lt hF hbd]; exact h'))
    hKd hK hI fun M' hF' _ _ hI' => h _ M' hF' ((Wc.refl m₀).setMem ?_ (by simp)) hI'
  have := bytesAt_setMem_self (m := m₀) (b := NL.blk uNauty "dispatch") (off := 0) (bs := bs)
    (by obtain ⟨blk, hb, -⟩ := hod; simp [hb])
  exact this

/-! ### 364 and 421: tests that hold -/

/-- **`if (c) t else e`** with `c` nonzero: the then-branch runs, the
written cells kept. -/
theorem reach_ifTrue (hIK : VCG.IKeep I K) {m : Mem} (hF : Fr L m A S M) {ws : List (BlockId × Cell)}
    (hW : Wc m₀ m ws) (hK : ∀ b, K b → b < m₀.next) {c : Ast.Expr} {t e : Stmt} {x : Int}
    (hv : condVal ⟨L, A⟩ M c = some x) (hx : x ≠ 0) (hI : I (.stmt (.ite c t e) k A stk M, log))
    (h : ∀ m' M', Fr L m' A S M' → Wc m₀ m' ws → I (.stmt t k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt t k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite c t e) k A stk M, log) :=
  reach_vcg_iteC hIK hF hv (by rw [hW.next]; exact hK) hI
    (fun cs M' hF' _ _ _ hI' => h _ M' hF' (hW.same rfl rfl (attrsFrame_addCons m cs)) hI')
    (fun _ _ _ _ _ hx' _ => absurd hx' hx)

/-- **364**: `if (m > alloc_m)` with `alloc_m < m`: the then-block (366-372)
runs. -/
theorem seg364 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (NL : NautyLink L)
    {m : Mem} (hF : Fr L m A S M) {ws : List (BlockId × Cell)} (hW : Wc m₀ m ws)
    (hu : L.units[A.unit]? = some nauty) (hK : ∀ b, K b → b < m₀.next)
    (hsm : SOK L A nauty m₀ "m" (NL.blk uNauty "m")) {mv : Int} (him : IntAt m (NL.blk uNauty "m") 0 mv)
    (hsa : SOK L A nauty m₀ "alloc_m" (NL.blk uNauty "alloc_m")) {av : Int}
    (hia : IntAt m (NL.blk uNauty "alloc_m") 0 av) (hlt : av < mv)
    (p : Nat → SrcPos) (hI : I (.stmt (nau.L364 p) k A stk M, log))
    (h : ∀ m' M', Fr L m' A S M' → Wc m₀ m' ws → I (.stmt (nau.L366_2 p) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (nau.L366_2 p) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L364 p) k A stk M, log) := by
  unfold nau.L364 at hI ⊢
  refine reach_ifTrue hIK hF hW hK (x := 1) ?_ (by decide) hI h
  refine condVal_of_pureVal ((pv_cmpO (x := mv) (y := av) (pv_sok hT hF hu (hW.sok hsm) him rfl)
    (pv_sok hT hF hu (hW.sok hsa) hia rfl) rfl rfl _).trans ?_)
  rw [ite_eq_left (by simp only [cmpNum, decide_eq_true_eq]; omega)]

/-- **421**: `if (options->defaultptn)` with the option 1 (`CanonOpts`):
the then-block (423-433) runs. -/
theorem seg421 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux)
    {m : Mem} (hF : Fr L m A S M) {ws : List (BlockId × Cell)} (hW : Wc m₀ m ws)
    (hu : L.units[A.unit]? = some nauty) (hK : ∀ b, K b → b < m₀.next)
    {sl : Slot} (hl : look S "options" = some sl) (hlay : sl.lay = .ptr) {bo : BlockId}
    (hv : sl.v = .ptr (.blk bo 0 .whole)) (hbo : bo < m.next) (hlive : LiveAt m bo 128 8)
    (hdp : IntAt m bo 16 1)
    (p : Nat → SrcPos) (hI : I (.stmt (nau.L421 p) k A stk M, log))
    (h : ∀ m' M', Fr L m' A S M' → Wc m₀ m' ws → I (.stmt (nau.L423_4 p) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (nau.L423_4 p) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L421 p) k A stk M, log) := by
  unfold nau.L421 at hI ⊢
  exact reach_ifTrue hIK hF hW hK (x := 1)
    (condVal_of_pureVal (pv_optInt hF hT hu hl hlay hv hbo hlive optMem_defaultptn hdp (t := nau.ty52) rfl
      (by rw [hT]; rfl))) (by decide) hI h

end

/-- info: 'LvccNautyProofs.C.NautyEntry.seg364' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg364

/-- info: 'LvccNautyProofs.C.NautyEntry.seg421' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg421

/-- info: 'LvccNautyProofs.C.NautyEntry.seg272' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg272

/-- info: 'LvccNautyProofs.C.NautyEntry.seg289' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg289

/-- info: 'LvccNautyProofs.C.NautyEntry.seg374' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg374

/-- info: 'LvccNautyProofs.C.NautyEntry.seg380' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg380

/-- info: 'LvccNautyProofs.C.NautyEntry.seg470' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg470

/-- info: 'LvccNautyProofs.C.NautyEntry.seg478' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg478

/-- info: 'LvccNautyProofs.C.NautyEntry.seg489' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg489

/-- info: 'LvccNautyProofs.C.NautyEntry.reach_statsNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_statsNum

/-- info: 'LvccNautyProofs.C.NautyEntry.reach_wc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_wc

end LvccNautyProofs.C.NautyEntry

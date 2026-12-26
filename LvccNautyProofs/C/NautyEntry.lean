/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.FirstterminalStatics
import LvccNautyProofs.Spec.Start

/-!
# `nauty()`'s entry: the option copies the pinned rules cover

`nauty()` (nauty.c:251-538) copies canonio's options into nauty.c's
statics at 383-408. The pinned rules cover the `int` copies, the tests
on `int` statics, and the `canong_arg == NULL` test. They do not cover two
things: loading a pointer whose bytes are integers (canonio's `NULL`
initialisers are zero bytes), and storing a function pointer. So 393-399
are gaps, and so are 274-277, 351-376 and the heap writes after 421; the
coordinator's gap list has them. This file proves the two runs the rules
cover. Each is a Reach lemma on the frame in `recTail`'s style
(`LvccNautyProofs.C.RecoverTail`), so the other pieces can slot in between:

* `optCopiesA`: 383-392, from `getcanon = options->getcanon;` to
  `if (digraph) tc_level = 0; else tc_level = options->tc_level;`;
* `optCopiesB`: 400-411, from the `mininvarlevel` test to
  `if (getcanon) if (canong_arg == NULL) ...`.

What each writes is a `Wr`: the statics written, each with its value,
every other block of the entry memory kept, and the blocks' attributes kept.

The v13 obligation at 394-399 (the five callbacks stored as
`PtrAt _ _ 0 (.addr 0)`) needs a rule for each half: the load of
`options->usernodeproc` (zero bytes, `Mem.Decode.fnInts`) and the store
of a function pointer (`AsgVal` is `.ptr` only). The memory-level facts
under them are proved here (`decode_fnPtr_zeros`, `ptrAt_fnPtr_store`),
so a rule for each only has to supply its step.
-/

namespace LvccNautyProofs.C.NautyEntry
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run TrackerTheorems.NautyCanonIO LvccNautyProofs LvccNautyProofs.Spec LvccNautyProofs.C.Statics

c_body nauB := (fb uNauty "nauty").body

/-- **`options->f`** as nauty.c's AST has it: member `i` of `optionblk`
(composite 40) through the parameter `options`, of type `t`. -/
@[reducible] noncomputable def optM (i : Nat) (t : QualType) (l₀ l₁ l₂ l₃ l₄ : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.member (.mk (.deref (.mk (.conv .lvalue
    (.mk (.var (.local "options")) nauB.ty0 .lvalue l₀) false false []) nauB.ty0 .rvalue l₁) false) nauB.ty1 .lvalue l₂)
      40 i) t .lvalue l₃) false false []) t .rvalue l₄

/-- **The statics written so far**: each block of `ws` holds its value, every
other block is the entry memory's, the same `next`, and no block changes
its sharing, kind or type. -/
structure Wr (m₀ m : Mem) (ws : List (BlockId × Int)) : Prop where
  next : m.next = m₀.next
  attrs : AttrsFrame m₀ m
  keep : ∀ b, b ∉ ws.map Prod.fst → m.blocks b = m₀.blocks b
  vals : ∀ bv ∈ ws, IntAt m bv.1 0 bv.2

theorem Wr.refl (m : Mem) : Wr m m [] :=
  ⟨rfl, fun _ blk h => ⟨blk, h, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ h => by simp at h⟩

/-- A `Wr` is kept by the condition's observations (same blocks). -/
theorem Wr.same {m₀ m m' : Mem} {ws : List (BlockId × Int)} (h : Wr m₀ m ws) (hn : m'.next = m.next)
    (hb : m'.blocks = m.blocks) (hA : AttrsFrame m m') : Wr m₀ m' ws :=
  ⟨hn.trans h.next, AttrsFrame.trans h.attrs hA, fun b hb' => by rw [hb]; exact h.keep b hb',
    fun bv hbv => intAt_blocks (by rw [hb]) (h.vals bv hbv)⟩

/-- An `IntAt` of a block not written. -/
theorem Wr.intAt {m₀ m : Mem} {ws : List (BlockId × Int)} (h : Wr m₀ m ws) {b : BlockId}
    (hb : b ∉ ws.map Prod.fst) {off : Nat} {v : Int} (hi : IntAt m₀ b off v) : IntAt m b off v := by
  obtain ⟨⟨blk, h1, h2⟩, h3⟩ := hi
  have he := h.keep b hb
  refine ⟨⟨blk, he.trans h1, h2⟩, fun i hi => ?_⟩
  have := h3 i hi; unfold cellValAt at this ⊢; rw [he]; exact this

theorem Wr.liveAt {m₀ m : Mem} {ws : List (BlockId × Int)} (h : Wr m₀ m ws) {b : BlockId}
    (hb : b ∉ ws.map Prod.fst) {sz al : Nat} (hl : LiveAt m₀ b sz al) : LiveAt m b sz al := by
  obtain ⟨blk, h1, h2⟩ := hl
  exact ⟨blk, (h.keep b hb).trans h1, h2⟩

/-- Member `i` of `optionblk` (composite 40 of nauty.c's unit) is at
offset `off`, within the block's 128 bytes, and not `volatile`. -/
def optMem (i off : Nat) : Prop :=
  ∃ mb, memberOf nauty.composites 40 i = some mb ∧ mb.offset = off ∧ off + 4 ≤ 128 ∧ mb.type.quals.volatile = false

/-! ### 383-392 -/

/-- The `int` statics 383-392 write. -/
def statA : List String :=
  ["getcanon", "digraph", "writeautoms", "domarkers", "cartesian", "doschreier", "linelength", "tc_level"]

/-- What 383-392 leave in them, the last write first (`Wr`'s order), with
canonio's options (`CanonOpts`): `getcanon` 1, `digraph` 0 (so
`tc_level = options->tc_level`, 100), `linelength` 78, the rest 0. -/
def valsA {L : Linked} (NL : NautyLink L) : List (BlockId × Int) :=
  let s := NL.blk uNauty
  [(s "tc_level", 100), (s "linelength", 78), (s "doschreier", 0), (s "cartesian", 0), (s "domarkers", 0),
    (s "writeautoms", 0), (s "digraph", 0), (s "getcanon", 1)]

theorem optMem_getcanon : optMem 0 0 := ⟨_, rfl, rfl, by decide, rfl⟩
theorem optMem_digraph : optMem 1 4 := ⟨_, rfl, rfl, by decide, rfl⟩
theorem optMem_writeautoms : optMem 2 8 := ⟨_, rfl, rfl, by decide, rfl⟩
theorem optMem_writemarkers : optMem 3 12 := ⟨_, rfl, rfl, by decide, rfl⟩
theorem optMem_defaultptn : optMem 4 16 := ⟨_, rfl, rfl, by decide, rfl⟩
theorem optMem_cartesian : optMem 5 20 := ⟨_, rfl, rfl, by decide, rfl⟩
theorem optMem_linelength : optMem 6 24 := ⟨_, rfl, rfl, by decide, rfl⟩
theorem optMem_tc_level : optMem 14 88 := ⟨_, rfl, rfl, by decide, rfl⟩
theorem optMem_mininvarlevel : optMem 15 92 := ⟨_, rfl, rfl, by decide, rfl⟩
theorem optMem_maxinvarlevel : optMem 16 96 := ⟨_, rfl, rfl, by decide, rfl⟩
theorem optMem_invararg : optMem 17 100 := ⟨_, rfl, rfl, by decide, rfl⟩
theorem optMem_schreier : optMem 19 112 := ⟨_, rfl, rfl, by decide, rfl⟩

/-- The facts of the statics a run of copies writes: each an `int` static
of nauty.c (`SOK`) holding some `int` in the entry memory, not protected,
their blocks distinct from each other and from the options block. -/
structure StaticsOK {L : Linked} (NL : NautyLink L) (A : Act) (m₀ : Mem) (K : BlockId → Prop) (bo : BlockId)
    (xs : List String) : Prop where
  sok : ∀ x ∈ xs, SOK L A nauty m₀ x (NL.blk uNauty x)
  int : ∀ x ∈ xs, ∃ w, IntAt m₀ (NL.blk uNauty x) 0 w
  notK : ∀ x ∈ xs, ¬ K (NL.blk uNauty x)
  inj : ∀ x ∈ xs, ∀ y ∈ xs, NL.blk uNauty x = NL.blk uNauty y → x = y
  apart : ∀ x ∈ xs, bo ≠ NL.blk uNauty x

theorem StaticsOK.ne {L : Linked} {NL : NautyLink L} {A : Act} {m₀ : Mem} {K : BlockId → Prop} {bo : BlockId}
    {xs : List String} (h : StaticsOK NL A m₀ K bo xs) {x y : String} (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) :
    NL.blk uNauty x ≠ NL.blk uNauty y := fun e => hne (h.inj x hx y hy e)

/-- `b ∉ ws.map Prod.fst` for blocks of distinct statics. -/
macro "nmem" h:ident : tactic => `(tactic| (
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
  repeat' apply And.intro
  all_goals exact ($h).ne (by decide) (by decide) (by decide)))

/-- The options block apart from the statics written. -/
macro "bomem" h:ident : tactic => `(tactic| (
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
  repeat' apply And.intro
  all_goals exact ($h).apart _ (by decide)))

/-! ### 400-411 -/

/-- The `int` statics 400-408 write. -/
def statB : List String := ["mininvarlevel", "maxinvarlevel", "invararg"]

/-- What 400-408 leave in them, with canonio's options: `mininvarlevel` 0
and `maxinvarlevel` 1 are not negative, so both are copied unchanged,
and `invararg` 0. -/
def valsB {L : Linked} (NL : NautyLink L) : List (BlockId × Int) :=
  let s := NL.blk uNauty
  [(s "invararg", 0), (s "maxinvarlevel", 1), (s "mininvarlevel", 0)]

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

theorem comps_nauty (hu : L.units[A.unit]? = some nauty) : L.comps A.unit = nauty.composites := by
  simp [Linked.comps, hu]

/-- **`options->f`, an `int` member**, from its cell in the frame's entry
memory (`options` points to the start of a live 128-byte block below it). -/
theorem pv_optInt (hF : Fr L m₀ A S M) (hT : L.target = Target.x86_64_linux) (hu : L.units[A.unit]? = some nauty)
    {s : Slot} (hl : look S "options" = some s) (hlay : s.lay = .ptr) {bo : BlockId}
    (hv : s.v = .ptr (.blk bo 0 .whole)) (hbo : bo < m₀.next) (hlive : LiveAt m₀ bo 128 8)
    {i off : Nat} (hm : optMem i off) {v : Int}
    (hi : IntAt m₀ bo off v) {t : QualType} (hit : intTy t = true)
    (hacc : accessOf L.target (L.enums A.unit) t = some (.int 4 true, 4)) {l₀ l₁ l₂ l₃ l₄ : SrcPos} :
    pureVal ⟨L, A⟩ M (optM i t l₀ l₁ l₂ l₃ l₄) = some v := by
  obtain ⟨mb, hmb, rfl, hle, hmv⟩ := hm
  have he := blocks_lt hF hbo
  obtain ⟨blk, hb, ha, ho, hsz, -⟩ := hlive
  have hp := FrB.ptrVal hF hl hlay hv (t := nauB.ty0) (t' := nauB.ty0) (l₁ := l₀) (l₂ := l₁) (f₁ := false) (f₂ := false)
    (rp := []) (c := .rvalue) ⟨rfl, by rw [hT]; rfl⟩
  refine pv_memberInt (b := bo) (off := 0 + mb.offset) (s := .whole) (sg := true) (n := 4) (al := 4) ?_ hit ?_ hacc ?_
  · rw [locVal_memberDeref hp (mb := mb) (sz := 128) (by rw [comps_nauty hu]; exact hmb)
      (by rw [comps_nauty hu]; rfl) (by omega) (by simp [addPtr, he, hb, ha, ho]; omega)]
  · exact volFree_member (by simp [volFree, namedObj, ptrObj]) (fun mb' h => by
      rw [comps_nauty hu, hmb] at h; cases h; exact hmv)
  · have := hi.2 0 (by simp); simp at this
    rw [cellValAt_eqB he]; simpa using this

/-- **The store `s = rhs;` into an `int` static** (`reach_static_store`),
for an lvalue of `int` type under any typedef name (`boolean`) and an
assignment expression of any type. -/
theorem reach_sok_storeT (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : Fr L m₀ A S M)
    {s : String} {b : BlockId} {P : Ast.Program} (hu : L.units[A.unit]? = some P) (hs : SOK L A P m₀ s b)
    {w : Int} (hi : IntAt m₀ b 0 w)
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next) {rhs : Ast.Expr} {v : Int} (hr : pureVal ⟨L, A⟩ M rhs = some v)
    (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) {nm : Option String} {ty : QualType} {l l' : SrcPos}
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.global s none)) (.mk (.int .int) {} nm) .lvalue l) rhs) ty .rvalue l'))
      k A stk M, log))
    (h : ∀ m₁ M', Fr L m₁ A S M' → (∀ b', K b' → b' < m₁.next) → m₁.next = m₀.next → IntAt m₁ b 0 v →
      (∀ b', b' ≠ b → m₁.blocks b' = m₀.blocks b') → AttrsFrame m₀ m₁ → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var (.global s none)) (.mk (.int .int) {} nm) .lvalue l) rhs) ty .rvalue l'))
        k A stk M, log) := by
  obtain ⟨blk, hb, -⟩ := hi.1
  obtain ⟨hres, hvol, hlt, hsb⟩ := hs
  obtain ⟨hk, hc, hsh⟩ := hsb blk hb
  have he := blocks_lt hF hlt
  have hacc : accessOf L.target (L.enums A.unit) (.mk (.int .int) {} nm) = some (.int 4 true, 4) := by rw [hT]; rfl
  have hc' : cellVal M b 4 true 4 = some w :=
    cellVal_of_at (he.trans hb) hk hc (by have := (intAt_blocks he hi).2 0 (by simp); simpa using this)
  refine reach_vcg_assignLt hIK hF
    (asgL_int (locVal_var (show refBlock ⟨L, A⟩ (.global s none) = some b from hres)) (volFree_global hu hvol) rfl
      hacc (slotAt_of_cellAt (cellAt_of_cellVal hc')) hr)
    hlt (fun blk' h' => by rw [he, hb] at h'; cases h'; exact hsh) hKb hK hI
    (fun M' hF' _ hK' hI' => h _ M' hF' hK' (by simp) (intAt_setMem_self hi h1 h2)
      (fun b' hne => setMem_blocks_ne hne) (attrsFrame_setMem _ _ _ _) hI')

/-- **`s = options->f;`** for an `int` static `s` not yet written: the
static then holds the member's value. -/
theorem reach_optCopy (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) {m₁ : Mem} (hF : Fr L m₁ A S M)
    {ws : List (BlockId × Int)} (hW : Wr m₀ m₁ ws) (hu : L.units[A.unit]? = some nauty) (hK : ∀ b, K b → b < m₀.next)
    {sl : Slot} (hl : look S "options" = some sl) (hlay : sl.lay = .ptr) {bo : BlockId}
    (hv : sl.v = .ptr (.blk bo 0 .whole)) (hbo : bo < m₀.next) (hbow : bo ∉ ws.map Prod.fst)
    (hlive : LiveAt m₀ bo 128 8)
    {s : String} {b : BlockId} (hs : SOK L A nauty m₀ s b) {w : Int} (hi : IntAt m₀ b 0 w)
    (hbw : b ∉ ws.map Prod.fst) (hKb : ¬ K b)
    {i off : Nat} (hm : optMem i off) {v : Int}
    (hiv : IntAt m₀ bo off v) (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) {t : QualType} (hit : intTy t = true)
    (hacc : accessOf L.target (L.enums A.unit) t = some (.int 4 true, 4)) {l₀ l₁ l₂ l₃ l₄ : SrcPos}
    {nm : Option String} {ty : QualType} {l l' : SrcPos}
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.global s none)) (.mk (.int .int) {} nm) .lvalue l)
      (optM i t l₀ l₁ l₂ l₃ l₄)) ty .rvalue l')) k A stk M, log))
    (h : ∀ m₂ M', Fr L m₂ A S M' → Wr m₀ m₂ ((b, v) :: ws) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign (.mk (.var (.global s none)) (.mk (.int .int) {} nm) .lvalue l)
      (optM i t l₀ l₁ l₂ l₃ l₄)) ty .rvalue l')) k A stk M, log) := by
  have hn := hW.next
  refine reach_sok_storeT hIK hT hF hu (hs.of hW.attrs hn) (hW.intAt hbw hi) hKb (by rw [hn]; exact hK)
    (pv_optInt hF hT hu hl hlay hv (hn ▸ hbo) (hW.liveAt hbow hlive) hm (hW.intAt hbow hiv) hit hacc)
    h1 h2 hI ?_
  intro m₂ M' hF' _ hn₂ hv₂ hb₂ hA₂ hI'
  refine h m₂ M' hF' ⟨hn₂.trans hn, AttrsFrame.trans hW.attrs hA₂, fun b' hb' => ?_, fun bv hbv => ?_⟩ hI'
  · simp only [List.map_cons, List.mem_cons, not_or] at hb'
    exact (hb₂ b' hb'.1).trans (hW.keep b' hb'.2)
  · simp only [List.mem_cons] at hbv
    rcases hbv with rfl | hbv
    · exact hv₂
    · have hne : bv.1 ≠ b := fun e => hbw (e ▸ List.mem_map_of_mem hbv)
      exact intAt_blocks (hb₂ _ hne) (hW.vals bv hbv)

/-- **`if (s) t else e`** for an `int` static `s` holding 0: the
else-branch runs, on the entry memory with the condition's observations
added (same blocks). -/
theorem reach_ifStatic0 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) {m₁ : Mem} (hF : Fr L m₁ A S M)
    {ws : List (BlockId × Int)} (hW : Wr m₀ m₁ ws) (hK : ∀ b, K b → b < m₀.next)
    {s : String} {b : BlockId} {P : Ast.Program} (hu : L.units[A.unit]? = some P) (hs : SOK L A P m₀ s b)
    (hi : IntAt m₁ b 0 0) {t : QualType} {nm : Option String}
    (ht : t = .mk (.int .int) {} nm) {l₁ l₂ : SrcPos} {th el : Stmt}
    (hI : I (.stmt (.ite (.mk (.conv .lvalue (.mk (.var (.global s none)) t .lvalue l₁) false false []) t .rvalue l₂)
      th el) k A stk M, log))
    (h : ∀ m₂ M', Fr L m₂ A S M' → Wr m₀ m₂ ws → I (.stmt el k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt el k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (.mk (.conv .lvalue (.mk (.var (.global s none)) t .lvalue l₁) false false [])
      t .rvalue l₂) th el) k A stk M, log) := by
  have hn := hW.next
  refine reach_vcg_iteC hIK hF (x := 0) (condVal_of_pureVal (pv_sok hT hF hu (hs.of hW.attrs hn) hi ht))
    (by rw [hn]; exact hK) hI ?_ ?_
  · intro _ _ _ _ _ hx _
    exact absurd rfl hx
  · intro cs M' hF' _ _ _ hI'
    exact h _ M' hF' (hW.same rfl rfl (attrsFrame_addCons m₁ cs)) hI'

/-- **`if (s) t else e`** for an `int` static `s` holding 1: the
then-branch runs. -/
theorem reach_ifStatic1W (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) {m₁ : Mem} (hF : Fr L m₁ A S M)
    {ws : List (BlockId × Int)} (hW : Wr m₀ m₁ ws) (hK : ∀ b, K b → b < m₀.next)
    {s : String} {b : BlockId} {P : Ast.Program} (hu : L.units[A.unit]? = some P) (hs : SOK L A P m₀ s b)
    (hi : IntAt m₁ b 0 1) {t : QualType} {nm : Option String}
    (ht : t = .mk (.int .int) {} nm) {l₁ l₂ : SrcPos} {th el : Stmt}
    (hI : I (.stmt (.ite (.mk (.conv .lvalue (.mk (.var (.global s none)) t .lvalue l₁) false false []) t .rvalue l₂)
      th el) k A stk M, log))
    (h : ∀ m₂ M', Fr L m₂ A S M' → Wr m₀ m₂ ws → I (.stmt th k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt th k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (.mk (.conv .lvalue (.mk (.var (.global s none)) t .lvalue l₁) false false [])
      t .rvalue l₂) th el) k A stk M, log) := by
  have hn := hW.next
  refine reach_ifStatic1 hIK hT hF hu (hs.of hW.attrs hn) hi (by rw [hn]; exact hK) ht hI ?_
  intro m₂ M' hF' _ hn₂ hb₂ hA₂ hI'
  exact h _ M' hF' (hW.same hn₂ hb₂ hA₂) hI'

/-- **383-392**: `getcanon`, `digraph`, `writeautoms`, `domarkers`,
`cartesian`, `doschreier` copied from canonio's options; `doschreier` 0
skips `schreier_check`; `linelength` copied; `digraph` 0 takes the else
branch, `tc_level = options->tc_level` (100). -/
theorem optCopiesA (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (NL : NautyLink L)
    (hF : Fr L m₀ A S M) (hu : L.units[A.unit]? = some nauty) (hK : ∀ b, K b → b < m₀.next)
    {sl : Slot} (hl : look S "options" = some sl) (hlay : sl.lay = .ptr) {bo : BlockId}
    (hv : sl.v = .ptr (.blk bo 0 .whole)) (hbo : bo < m₀.next) (hopt : CanonOpts NL m₀ bo)
    (hst : StaticsOK NL A m₀ K bo statA) (p : Nat → SrcPos) {rest : List Stmt}
    (hI : I (.stmt (nauB.L383 p) (.seq (nauB.L384 p :: nauB.L385 p :: nauB.L386 p :: nauB.L387 p :: nauB.L388 p ::
      nauB.L389_2 p :: nauB.L390 p :: nauB.L391_2 p :: rest) k) A stk M, log))
    (h : ∀ m₁ M', Fr L m₁ A S M' → Wr m₀ m₁ (valsA NL) → I (.stmt .null (.seq rest k) A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null (.seq rest k) A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nauB.L383 p) (.seq (nauB.L384 p :: nauB.L385 p :: nauB.L386 p :: nauB.L387 p ::
      nauB.L388 p :: nauB.L389_2 p :: nauB.L390 p :: nauB.L391_2 p :: rest) k) A stk M, log) := by
  obtain ⟨hlive, h0, h4, h8, h12, -, h20, h24, -, -, -, -, -, -, -, h88, -, -, -, -, h112, -⟩ := hopt
  have hacc3 : accessOf L.target (L.enums A.unit) nauB.ty3 = some (.int 4 true, 4) := by rw [hT]; rfl
  have hacc52 : accessOf L.target (L.enums A.unit) nauB.ty52 = some (.int 4 true, 4) := by rw [hT]; rfl
  have fits : ∀ v : Int, 0 ≤ v → v ≤ 100 → -2 ^ 31 ≤ v ∧ v < 2 ^ 31 := fun v h1 h2 => ⟨by omega, by omega⟩
  obtain ⟨_, hw0⟩ := hst.int "getcanon" (by decide)
  obtain ⟨_, hw1⟩ := hst.int "digraph" (by decide)
  obtain ⟨_, hw2⟩ := hst.int "writeautoms" (by decide)
  obtain ⟨_, hw3⟩ := hst.int "domarkers" (by decide)
  obtain ⟨_, hw4⟩ := hst.int "cartesian" (by decide)
  obtain ⟨_, hw5⟩ := hst.int "doschreier" (by decide)
  obtain ⟨_, hw6⟩ := hst.int "linelength" (by decide)
  obtain ⟨_, hw7⟩ := hst.int "tc_level" (by decide)
  unfold nauB.L383 at hI ⊢
  refine reach_optCopy hIK hT hF (Wr.refl m₀) hu hK hl hlay hv hbo (by simp) hlive
    (hst.sok _ (by decide)) hw0 (by simp) (hst.notK _ (by decide)) optMem_getcanon h0 (fits _ (by omega) (by omega)).1
    (fits _ (by omega) (by omega)).2 rfl hacc3 hI ?_
  intro m₁ M₁ hF₁ hW₁ hI₁
  refine reach_nullSeq hIK hI₁ fun hI₁ => ?_
  unfold nauB.L384 at hI₁ ⊢
  refine reach_optCopy hIK hT hF₁ hW₁ hu hK hl hlay hv hbo (by bomem hst) hlive
    (hst.sok _ (by decide)) hw1 (by nmem hst) (hst.notK _ (by decide)) optMem_digraph h4 (fits _ (by omega) (by omega)).1
    (fits _ (by omega) (by omega)).2 rfl hacc52 hI₁ ?_
  intro m₂ M₂ hF₂ hW₂ hI₂
  refine reach_nullSeq hIK hI₂ fun hI₂ => ?_
  unfold nauB.L385 at hI₂ ⊢
  refine reach_optCopy hIK hT hF₂ hW₂ hu hK hl hlay hv hbo (by bomem hst) hlive
    (hst.sok _ (by decide)) hw2 (by nmem hst) (hst.notK _ (by decide)) optMem_writeautoms h8
    (fits _ (by omega) (by omega)).1 (fits _ (by omega) (by omega)).2 rfl hacc52 hI₂ ?_
  intro m₃ M₃ hF₃ hW₃ hI₃
  refine reach_nullSeq hIK hI₃ fun hI₃ => ?_
  unfold nauB.L386 at hI₃ ⊢
  refine reach_optCopy hIK hT hF₃ hW₃ hu hK hl hlay hv hbo (by bomem hst) hlive
    (hst.sok _ (by decide)) hw3 (by nmem hst) (hst.notK _ (by decide)) optMem_writemarkers h12
    (fits _ (by omega) (by omega)).1 (fits _ (by omega) (by omega)).2 rfl hacc52 hI₃ ?_
  intro m₄ M₄ hF₄ hW₄ hI₄
  refine reach_nullSeq hIK hI₄ fun hI₄ => ?_
  unfold nauB.L387 at hI₄ ⊢
  refine reach_optCopy hIK hT hF₄ hW₄ hu hK hl hlay hv hbo (by bomem hst) hlive
    (hst.sok _ (by decide)) hw4 (by nmem hst) (hst.notK _ (by decide)) optMem_cartesian h20
    (fits _ (by omega) (by omega)).1 (fits _ (by omega) (by omega)).2 rfl hacc52 hI₄ ?_
  intro m₅ M₅ hF₅ hW₅ hI₅
  refine reach_nullSeq hIK hI₅ fun hI₅ => ?_
  unfold nauB.L388 at hI₅ ⊢
  refine reach_optCopy hIK hT hF₅ hW₅ hu hK hl hlay hv hbo (by bomem hst) hlive
    (hst.sok _ (by decide)) hw5 (by nmem hst) (hst.notK _ (by decide)) optMem_schreier h112
    (fits _ (by omega) (by omega)).1 (fits _ (by omega) (by omega)).2 rfl hacc52 hI₅ ?_
  intro m₆ M₆ hF₆ hW₆ hI₆
  refine reach_nullSeq hIK hI₆ fun hI₆ => ?_
  unfold nauB.L389_2 at hI₆ ⊢
  refine reach_ifStatic0 hIK hT hF₆ hW₆ hK hu (hst.sok _ (by decide)) (hW₆.vals (NL.blk uNauty "doschreier", 0) (by simp)) rfl hI₆ ?_
  intro m₇ M₇ hF₇ hW₇ hI₇
  refine reach_nullSeq hIK hI₇ fun hI₇ => ?_
  unfold nauB.L390 at hI₇ ⊢
  refine reach_optCopy hIK hT hF₇ hW₇ hu hK hl hlay hv hbo (by bomem hst) hlive
    (hst.sok _ (by decide)) hw6 (by nmem hst) (hst.notK _ (by decide)) optMem_linelength h24
    (fits _ (by omega) (by omega)).1 (fits _ (by omega) (by omega)).2 rfl hacc3 hI₇ ?_
  intro m₈ M₈ hF₈ hW₈ hI₈
  refine reach_nullSeq hIK hI₈ fun hI₈ => ?_
  unfold nauB.L391_2 at hI₈ ⊢
  refine reach_ifStatic0 hIK hT hF₈ hW₈ hK hu (hst.sok _ (by decide)) (hW₈.vals (NL.blk uNauty "digraph", 0) (by simp)) rfl hI₈ ?_
  intro m₉ M₉ hF₉ hW₉ hI₉
  unfold nauB.L392 at hI₉ ⊢
  exact reach_optCopy hIK hT hF₉ hW₉ hu hK hl hlay hv hbo (by bomem hst) hlive
    (hst.sok _ (by decide)) hw7 (by nmem hst) (hst.notK _ (by decide)) optMem_tc_level h88
    (fits _ (by omega) (by omega)).1 (fits _ (by omega) (by omega)).2 rfl hacc3 hI₉ h

/-- `a < b` of two `int`s. -/
theorem pv_cmpLt {X : Ctx} {m : Mem} {e₁ e₂ : Ast.Expr} {x y : Int} (h₁ : pureVal X m e₁ = some x)
    (h₂ : pureVal X m e₂ = some y) (ht₁ : e₁.ty = nauB.ty3) (ht₂ : e₂.ty = nauB.ty3) (l : SrcPos) :
    pureVal X m (.mk (.cmp .lt (.signed 32) e₁ e₂ false) nauB.ty3 .rvalue l) = some (if cmpNum .lt x y then 1 else 0) := by
  simp only [pureVal, ht₁, ht₂, h₁, h₂]
  rfl

/-- **`options->f < 0 && options->getcanon`** with `options->f` not
negative: false, whatever `getcanon` is. -/
theorem cv_optNeg (hF : Fr L m₀ A S M) (hT : L.target = Target.x86_64_linux) (hu : L.units[A.unit]? = some nauty)
    {sl : Slot} (hl : look S "options" = some sl) (hlay : sl.lay = .ptr) {bo : BlockId}
    (hv : sl.v = .ptr (.blk bo 0 .whole)) (hbo : bo < m₀.next) (hlive : LiveAt m₀ bo 128 8)
    {i off : Nat} (hm : optMem i off) {v : Int} (hiv : IntAt m₀ bo off v) (h0 : 0 ≤ v)
    {l₀ l₁ l₂ l₃ l₄ l₅ l₆ : SrcPos} {b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} :
    condVal ⟨L, A⟩ M (.mk (.logAnd (.mk (.cmp .lt (.signed 32) (optM i nauB.ty3 l₀ l₁ l₂ l₃ l₄)
      (.mk (.intConst 0) nauB.ty3 .rvalue l₅) false) nauB.ty3 .rvalue l₆) b) ty cat loc) = some 0 := by
  have hacc3 : accessOf L.target (L.enums A.unit) nauB.ty3 = some (.int 4 true, 4) := by rw [hT]; rfl
  have hp := pv_optInt (l₀ := l₀) (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (l₄ := l₄) hF hT hu hl hlay hv hbo hlive hm hiv
    (t := nauB.ty3) rfl hacc3
  apply condVal_logAnd0
  apply ov_cond
  apply condVal_of_pureVal
  rw [pv_cmpLt hp (y := 0) rfl rfl rfl l₆]
  simp only [cmpNum, decide_eq_true_eq]
  simp only [show ¬ v < 0 by omega, ↓reduceIte]

/-- **400-411**: `mininvarlevel` and `maxinvarlevel` are not negative, so
both tests are false and both are copied; `invararg` copied; `getcanon` 1
and `canong_arg` a live block, so `canong_arg == NULL` is false. -/
theorem optCopiesB (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (NL : NautyLink L)
    (hF : Fr L m₀ A S M) (hu : L.units[A.unit]? = some nauty) (hK : ∀ b, K b → b < m₀.next)
    {sl : Slot} (hl : look S "options" = some sl) (hlay : sl.lay = .ptr) {bo : BlockId}
    (hv : sl.v = .ptr (.blk bo 0 .whole)) (hbo : bo < m₀.next) (hopt : CanonOpts NL m₀ bo)
    {sc : Slot} (hlc : look S "canong_arg" = some sc) (hlayc : sc.lay = .ptr) {bh : BlockId}
    (hvc : sc.v = .ptr (.blk bh 0 .whole)) (hbh : bh < m₀.next) {sz al : Nat} (hlh : LiveAt m₀ bh sz al)
    (hbhB : bh ∉ (valsB NL).map Prod.fst)
    (hst : StaticsOK NL A m₀ K bo statB) (hgc : SOK L A nauty m₀ "getcanon" (NL.blk uNauty "getcanon"))
    (hgc1 : IntAt m₀ (NL.blk uNauty "getcanon") 0 1) (hgcB : NL.blk uNauty "getcanon" ∉ (valsB NL).map Prod.fst)
    (p : Nat → SrcPos) {rest : List Stmt}
    (hI : I (.stmt (nauB.L400 p) (.seq (nauB.L404 p :: nauB.L408 p :: nauB.L410 p :: rest) k) A stk M, log))
    (h : ∀ m₁ M', Fr L m₁ A S M' → Wr m₀ m₁ (valsB NL) → I (.stmt .null (.seq rest k) A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null (.seq rest k) A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nauB.L400 p) (.seq (nauB.L404 p :: nauB.L408 p :: nauB.L410 p :: rest) k)
      A stk M, log) := by
  obtain ⟨hlive, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h92, h96, h100, -, -, -⟩ := hopt
  have hacc3 : accessOf L.target (L.enums A.unit) nauB.ty3 = some (.int 4 true, 4) := by rw [hT]; rfl
  have fits : ∀ v : Int, 0 ≤ v → v ≤ 100 → -2 ^ 31 ≤ v ∧ v < 2 ^ 31 := fun v h1 h2 => ⟨by omega, by omega⟩
  obtain ⟨_, hw0⟩ := hst.int "mininvarlevel" (by decide)
  obtain ⟨_, hw1⟩ := hst.int "maxinvarlevel" (by decide)
  obtain ⟨_, hw2⟩ := hst.int "invararg" (by decide)
  -- 400: the test is false; 403 copies `mininvarlevel`.
  unfold nauB.L400 at hI ⊢
  refine reach_vcg_iteC hIK hF (x := 0) (cv_optNeg hF hT hu hl hlay hv hbo hlive optMem_mininvarlevel h92 (by omega))
    hK hI (fun _ _ _ _ _ hx _ => absurd rfl hx) ?_
  intro cs M₀ hF₀ _ hK₀ _ hI₀
  have hW₀ : Wr m₀ (addCons m₀ cs) [] := (Wr.refl m₀).same rfl rfl (attrsFrame_addCons m₀ cs)
  unfold nauB.L403 at hI₀ ⊢
  refine reach_optCopy hIK hT hF₀ hW₀ hu hK hl hlay hv hbo (by simp) hlive
    (hst.sok _ (by decide)) hw0 (by simp) (hst.notK _ (by decide)) optMem_mininvarlevel h92
    (fits _ (by omega) (by omega)).1 (fits _ (by omega) (by omega)).2 rfl hacc3 hI₀ ?_
  intro m₁ M₁ hF₁ hW₁ hI₁
  refine reach_nullSeq hIK hI₁ fun hI₁ => ?_
  -- 404: the test is false; 407 copies `maxinvarlevel`.
  unfold nauB.L404 at hI₁ ⊢
  have hn₁ := hW₁.next
  refine reach_vcg_iteC hIK hF₁ (x := 0) (cv_optNeg hF₁ hT hu hl hlay hv (hn₁ ▸ hbo)
    (hW₁.liveAt (by bomem hst) hlive) optMem_maxinvarlevel (hW₁.intAt (by bomem hst) h96) (by omega))
    (by rw [hn₁]; exact hK) hI₁ (fun _ _ _ _ _ hx _ => absurd rfl hx) ?_
  intro cs₂ M₂ hF₂ _ _ _ hI₂
  have hW₂ : Wr m₀ (addCons m₁ cs₂) [(NL.blk uNauty "mininvarlevel", 0)] := hW₁.same rfl rfl (attrsFrame_addCons m₁ cs₂)
  unfold nauB.L407 at hI₂ ⊢
  refine reach_optCopy hIK hT hF₂ hW₂ hu hK hl hlay hv hbo (by bomem hst) hlive
    (hst.sok _ (by decide)) hw1 (by nmem hst) (hst.notK _ (by decide)) optMem_maxinvarlevel h96
    (fits _ (by omega) (by omega)).1 (fits _ (by omega) (by omega)).2 rfl hacc3 hI₂ ?_
  intro m₃ M₃ hF₃ hW₃ hI₃
  refine reach_nullSeq hIK hI₃ fun hI₃ => ?_
  -- 408 copies `invararg`.
  unfold nauB.L408 at hI₃ ⊢
  refine reach_optCopy hIK hT hF₃ hW₃ hu hK hl hlay hv hbo (by bomem hst) hlive
    (hst.sok _ (by decide)) hw2 (by nmem hst) (hst.notK _ (by decide)) optMem_invararg h100
    (fits _ (by omega) (by omega)).1 (fits _ (by omega) (by omega)).2 rfl hacc3 hI₃ ?_
  intro m₄ M₄ hF₄ hW₄ hI₄
  refine reach_nullSeq hIK hI₄ fun hI₄ => ?_
  -- 410: `getcanon` is 1; 411: `canong_arg` is not null.
  unfold nauB.L410 at hI₄ ⊢
  refine reach_ifStatic1W hIK hT hF₄ hW₄ hK hu hgc (hW₄.intAt hgcB hgc1) rfl hI₄ ?_
  intro m₅ M₅ hF₅ hW₅ hI₅
  unfold nauB.L411 at hI₅ ⊢
  have hn₅ := hW₅.next
  have hbh₅ : bh < m₅.next := hn₅ ▸ hbh
  obtain ⟨blk, hb, ha, -⟩ := hlh
  have hal : M₅.isAlive bh := ⟨blk, (blocks_lt hF₅ hbh₅).trans ((hW₅.keep bh hbhB).trans hb), ha⟩
  refine reach_vcg_iteC hIK hF₅ (x := 0)
    (cv_ptrEq (FrB.ptrVal hF₅ hlc hlayc hvc ⟨rfl, by rw [hT]; rfl⟩) (pv_nullPtr rfl (pv_null rfl rfl))
      (pe_nullR hal (FrB.nonNullB hF₅ _ _)))
    (by rw [hn₅]; exact hK) hI₅ (fun _ _ _ _ _ hx _ => absurd rfl hx) ?_
  intro cs₆ M₆ hF₆ _ _ _ hI₆
  exact h _ M₆ hF₆ (hW₅.same rfl rfl (attrsFrame_addCons m₅ cs₆)) hI₆

/-! ### The v13 obligation at 394-399: its memory-level halves

The copy `usernodeproc = options->usernodeproc;` (and the four like it)
loads canonio's `NULL`, zero integer bytes (`NullAt`'s `CellsAt` case),
through a function pointer type, and stores what it loaded. No VCG rule
covers either step at the pin; these are the facts each rule will need. -/

/-- Integer bytes have no pointer fragment to make whole. -/
theorem wholePtr_of_intsOf {bs : List AByte} {ints : List (BitVec 8)} (h : intsOf bs = some ints) :
    Mem.wholePtr bs = none := by
  cases bs with
  | nil => rfl
  | cons x bs => cases x <;> simp_all [intsOf, Mem.wholePtr]

/-- Revealing the fragments of integer bytes changes nothing. -/
theorem revealFrags_of_intsOf {m m' : Mem} : ∀ {bs : List AByte} {ints : List (BitVec 8)}, intsOf bs = some ints →
    Mem.RevealFrags m bs m' → m' = m
  | [], _, _, h => by cases h; rfl
  | x :: bs, ints, hi, h => by
    cases x with
    | undef => simp [intsOf] at hi
    | frag p i => simp [intsOf] at hi
    | int v =>
      cases h with
      | other _ h' =>
        simp only [intsOf] at hi
        cases e : intsOf bs with
        | none => rw [e] at hi; cases hi
        | some ints' => exact revealFrags_of_intsOf e h'

/-- Integer bytes read as integers are themselves. -/
theorem intBytes_of_intsOf {m : Mem} : ∀ {bs : List AByte} {ints : List (BitVec 8)}, intsOf bs = some ints →
    Mem.intBytes m bs = some ints
  | [], _, h => by simp [intsOf] at h; subst h; rfl
  | x :: bs, ints, hi => by
    cases x with
    | undef => simp [intsOf] at hi
    | frag p i => simp [intsOf] at hi
    | int v =>
      simp only [intsOf] at hi
      cases e : intsOf bs with
      | none => rw [e] at hi; cases hi
      | some ints' =>
        rw [e] at hi; simp only [Option.map_some, Option.some.injEq] at hi; subst hi
        simp only [Mem.intBytes, List.mapM_cons, Mem.intByte] at ⊢
        have := intBytes_of_intsOf (m := m) e
        simp only [Mem.intBytes] at this
        simp [this]

/-- **The read half**: under a consistent placement (`MemOK`: no block at
address 0), integer bytes of value 0 read through a function pointer type
(`Mem.Decode .fnPtr`) are the null pointer `.addr 0`, and the memory is
unchanged (`Decode.fnInts` with `IntToFunPtr.none`); no other decoding
applies. -/
theorem decode_fnPtr_zeros {m : Mem} (hok : MemOK m) {bs : List AByte} {ints : List (BitVec 8)}
    (hi : intsOf bs = some ints) (hz : natOfBytes ints = 0) {m' : Mem} {v : Val} :
    Mem.Decode m .fnPtr bs m' v ↔ m' = m ∧ v = .ptr (.addr 0) := by
  have hw := wholePtr_of_intsOf hi
  have hnf : ∀ b, ¬ Mem.FunCand m (BitVec.ofNat 64 0).toNat b := by
    rintro b ⟨blk, hb, -, -, -, ha⟩
    exact nonNullB_addr (hok.nonNullB b 0) hb ha rfl
  constructor
  · intro h
    cases h with
    | fnWhole h => rw [hw] at h; cases h
    | fnInts _ hr hib hp =>
      obtain rfl := revealFrags_of_intsOf hi hr
      rw [intBytes_of_intsOf hi] at hib; cases hib
      rw [hz] at hp
      cases hp with
      | none _ => exact ⟨rfl, rfl⟩
      | one hc _ => exact absurd hc (hnf _)
    | fnIndet _ hr hib =>
      obtain rfl := revealFrags_of_intsOf hi hr
      rw [intBytes_of_intsOf hi] at hib; cases hib
    | indet _ h2 _ _ => exact absurd rfl h2
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    have hr : Mem.RevealFrags m bs m := by
      clear hw hz
      induction bs generalizing ints with
      | nil => exact .nil
      | cons x bs ih =>
        cases x with
        | undef => simp [intsOf] at hi
        | frag p i => simp [intsOf] at hi
        | int v =>
          simp only [intsOf] at hi
          cases e : intsOf bs with
          | none => rw [e] at hi; cases hi
          | some ints' => exact .other (by intros; simp) (ih e)
    have := Mem.Decode.fnInts (p := .addr (BitVec.ofNat 64 0)) hw hr (intBytes_of_intsOf hi)
      (by rw [hz]; exact .none hnf)
    simpa using this

/-- **The write half**: a function pointer stored (`Mem.encode .fnPtr`) is
its eight fragments, the bytes a data pointer's store leaves, so a slot
it is stored into then holds it whole (`PtrAt`): for the null pointer,
`PtrAt _ _ 0 (.addr 0)`, as `OptionsAt` asks (v13). -/
theorem ptrAt_fnPtr_store {m : Mem} {b : BlockId} {off al : Nat} (h : ReadAt m b off 8 al) (q : Ptr) :
    Mem.encode .fnPtr (.ptr q) = some (ptrFrags q) ∧ ptrCellAt (storePtrMem m b off q) b off al = some q :=
  ⟨rfl, ptrCellAt_storePtrMem h q⟩

end

/-- info: 'LvccNautyProofs.C.NautyEntry.optCopiesA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms optCopiesA
/-- info: 'LvccNautyProofs.C.NautyEntry.optCopiesB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms optCopiesB
/-- info: 'LvccNautyProofs.C.NautyEntry.decode_fnPtr_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decode_fnPtr_zeros

end LvccNautyProofs.C.NautyEntry

/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.RecoverTail
import TrackerTheorems.VCG.PtrEq
import TrackerTheorems.VCG.ReachMember
import TrackerTheorems.VCG.HeapIte

/-!
# nauty.c's pointer tests that the current rules decide

The `if`s of nauty.c whose condition compares a pointer static (or a
function-pointer member of the `dispatch` copy) with `NULL`, each a Reach
lemma on the frame in `reach_ifStatic1`'s style: the condition's value is
`condVal`'s (`cv_ptrEq`, `cv_ptrNe`, PtrEq.lean), and the lemma hands the
caller the branch it picks.

* A static or member holding `NULL` as a stored pointer
  (`PtrAt _ _ _ (.addr 0)`, so `pe_addr`): the callback tests
  `OPTCALL(usernodeproc)` and its kin (619, 625, 700, 810, 990, 1009), the
  `getcanon && usercanonproc != NULL` tests (626, 1025), `dispatch.init`
  and `dispatch.cleanup` (455, 530), `g == NULL`, `canong == NULL` (463,
  464).
* One holding a function's block (`pe_nullR`, the block alive, not at
  address 0 by the frame's placement, `FrB.nonNullB`): `dispatch.check`,
  `dispatch.freedyn` (352, 526), the four `== NULL` tests of 279,
  `dispatch.refine1 && m_arg == 1` (276, a pointer's truth,
  `ptv_blk`), and `options->dispatch == NULL` (265, through `nauty()`'s
  parameter `options`).

The facts are those of the frame's entry memory `m₀` (statics are below
its `next`, so they read the same in `M`, `blocks_lt`). A member's place is
`locVal_memberV`/`locVal_memberDeref`'s, its offset the unit's composite
table's (`nauty` is unit 0 of the link, `NautyLink.units`).

`reach_<line>_of_state` (619, 625, 626, 700, 810, 990, 1009, 1025) take
the search state `NautyState` at `m₀` in place of the statics' facts
(`sok_of_state`, `options`).
-/

namespace LvccNautyProofs.C.PtrTests
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs LvccNautyProofs.Spec LvccNautyProofs.C.Statics

set_option maxRecDepth 100000

c_body nau := (fb uNauty "nauty").body
c_body fp0 := (fb uNauty "firstpathnode0").body
c_body on0 := (fb uNauty "othernode0").body
c_body pn := (fb uNauty "processnode").body

section
variable {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

theorem ptrCellAt_blocks {m m' : Mem} {b : BlockId} (he : m'.blocks b = m.blocks b) (o al : Nat) :
    ptrCellAt m' b o al = ptrCellAt m b o al := by
  unfold ptrCellAt; rw [he]

theorem isAlive_blocks {m m' : Mem} {b : BlockId} (he : m'.blocks b = m.blocks b) (h : m.isAlive b) :
    m'.isAlive b := by
  unfold Mem.isAlive at h ⊢; rw [he]; exact h

/-- **A pointer static's value**, read from its cell in the frame's entry
memory: a data or a function pointer (`readPtr`). -/
theorem pv_staticPtr (hF : FrB heap L m₀ A S M) {s : String} {b : BlockId} {P : Ast.Program}
    (hu : L.units[A.unit]? = some P) (hs : SOK L A P m₀ s b) {q : Ptr} (hp : PtrAt m₀ b 0 q) {t : QualType}
    (htp : ptrTy t = true) {ch : Chunk} (ha : accessOf L.target (L.enums A.unit) t = some (ch, 8))
    (hch : ch = .ptr ∨ ch = .fnPtr) {l l' : SrcPos} {f₁ f₂ : Bool} {rp : List ConvKind} {t' : QualType}
    {cat : ValueCat} :
    ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.global s none)) t .lvalue l) f₁ f₂ rp) t' cat l') = some q := by
  have he := blocks_lt hF hs.2.2.1
  have hd : declVol ⟨L, A⟩ (.global s none) = false := by simp only [declVol]; rw [hu]; exact hs.2.1
  have hr : refBlock ⟨L, A⟩ (.global s none) = some b := hs.1
  have hc : ptrCellAt M b 0 8 = some q := by rw [ptrCellAt_blocks he]; exact hp
  rcases hch with rfl | rfl <;>
  · simp only [ptrVal, readPtr, htp, hd, Bool.not_false, Bool.and_self, ↓reduceIte, hr, ha]
    exact hc

/-- `a && b` of two known operands. Derived here (not a copy) from the pin's
`cv_logAnd`, which takes `andRest`; the statement is the earlier two-operand form. -/
theorem cv_logAnd2 {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {x y : Int}
    (ha : opVal X m a = some x) (hb : opVal X m b = some y) :
    condVal X m (.mk (.logAnd a b) ty cat loc) = some (if x = 0 then 0 else if y = 0 then 0 else 1) :=
  cv_logAnd ha (by unfold andRest; by_cases hx : x = 0 <;> simp [hx, hb])

/-- `a || b` of two known operands. Derived here (not a copy) from the pin's
`cv_logOr`, which takes `orRest`; the statement is the earlier two-operand form. -/
theorem cv_logOr2 {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {x y : Int}
    (ha : opVal X m a = some x) (hb : opVal X m b = some y) :
    condVal X m (.mk (.logOr a b) ty cat loc) = some (if x = 0 then (if y = 0 then 0 else 1) else 1) :=
  cv_logOr ha (by unfold orRest; by_cases hx : x = 0 <;> simp [hx, hb])

/-- `NULL` (`((void *)0)` converted to the operand's pointer type). -/
theorem pv_NULL {X : Ctx} {m : Mem} {ti tv t : QualType} {l₁ l₂ l₃ : SrcPos}
    (hv : ptrDst tv.ty = true) (ht : ptrDst t.ty = true) :
    ptrVal X m (.mk (.conv .nullToPointer (.mk (.conv .nullToPointer (.mk (.intConst 0) ti .rvalue l₁) true false [])
      tv .rvalue l₂) false false []) t .rvalue l₃) = some (.addr 0) :=
  pv_nullPtr ht (pv_null hv rfl)

/-- **A pointer member of a static** (`s.f`), read from its cell in the
frame's entry memory, at the member's offset `o` in the unit's composite
`c` of size `sz`. -/
theorem pv_staticMember (hF : FrB heap L m₀ A S M) {s : String} {b : BlockId} {P : Ast.Program}
    (hs : SOK L A P m₀ s b) {c : CompositeId} {i o sz : Nat}
    (hmo : (memberOf (L.comps A.unit) c i).map Member.offset = some o)
    (hsz : compSize (L.comps A.unit) c = some sz) (hle : o ≤ sz) (hL : LiveObj m₀ b sz) {q : Ptr}
    (hp : PtrAt m₀ b o q) {t tv : QualType} (htp : ptrTy t = true) {ch : Chunk}
    (ha : accessOf L.target (L.enums A.unit) t = some (ch, 8)) (hch : ch = .ptr ∨ ch = .fnPtr)
    {lv l l' : SrcPos} {f₁ f₂ : Bool} {rp : List ConvKind} {t' : QualType} {cat : ValueCat}
    (hv : volFree ⟨L, A⟩ (.mk (.member (.mk (.var (.global s none)) tv .lvalue lv) c i) t .lvalue l) = true) :
    ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.member (.mk (.var (.global s none)) tv .lvalue lv) c i) t .lvalue l)
      f₁ f₂ rp) t' cat l') = some q := by
  have he := blocks_lt hF hs.2.2.1
  obtain ⟨mb, hmb, rfl⟩ : ∃ mb, memberOf (L.comps A.unit) c i = some mb ∧ mb.offset = o := by
    cases h : memberOf (L.comps A.unit) c i with
    | none => rw [h] at hmo; cases hmo
    | some mb => rw [h] at hmo; exact ⟨mb, rfl, Option.some.inj hmo⟩
  obtain ⟨blk, hb, h1, h2, h3⟩ := hL
  have hadd : (addPtr M (.blk b 0 .whole) sz).isSome := by
    simp [addPtr, he, hb, h1, h2, h3]
  have hl := locVal_memberV (X := ⟨L, A⟩) (m := M) (t := t) (l := l) (locVal_var (r := .global s none) (t := tv) (l := lv)
    (show refBlock ⟨L, A⟩ (.global s none) = some b from hs.1)) hmb hsz
    hle hadd
  simp only [Nat.zero_add] at hl
  refine pv_memberPtr hl htp hv ha hch ?_
  rw [ptrCellAt_blocks he]; exact hp

/-- **A pointer member through a pointer** (`p->f`), the pointer `p`
reading as the start of a live object of the composite's size. -/
theorem pv_derefMember {e : Ast.Expr} {ob : BlockId} (hpe : ptrVal ⟨L, A⟩ M e = some (.blk ob 0 .whole))
    {c : CompositeId} {i o sz : Nat}
    (hmo : (memberOf (L.comps A.unit) c i).map Member.offset = some o)
    (hsz : compSize (L.comps A.unit) c = some sz) (hle : o ≤ sz) (hL : LiveObj M ob sz) {q : Ptr}
    (hp : PtrAt M ob o q) {t dt : QualType} (htp : ptrTy t = true) {ch : Chunk}
    (ha : accessOf L.target (L.enums A.unit) t = some (ch, 8)) (hch : ch = .ptr ∨ ch = .fnPtr)
    {sb : Bool} {l₀ l l' : SrcPos} {f₁ f₂ : Bool} {rp : List ConvKind} {t' : QualType} {cat : ValueCat}
    (hv : volFree ⟨L, A⟩ (.mk (.member (.mk (.deref e sb) dt .lvalue l₀) c i) t .lvalue l) = true) :
    ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.member (.mk (.deref e sb) dt .lvalue l₀) c i) t .lvalue l)
      f₁ f₂ rp) t' cat l') = some q := by
  obtain ⟨mb, hmb, rfl⟩ : ∃ mb, memberOf (L.comps A.unit) c i = some mb ∧ mb.offset = o := by
    cases h : memberOf (L.comps A.unit) c i with
    | none => rw [h] at hmo; cases hmo
    | some mb => rw [h] at hmo; exact ⟨mb, rfl, Option.some.inj hmo⟩
  obtain ⟨blk, hb, h1, h2, h3⟩ := hL
  have hadd : (addPtr M (.blk ob 0 .whole) sz).isSome := by simp [addPtr, hb, h1, h2, h3]
  have hl := locVal_memberDeref (t := t) (l := l) (dt := dt) (l₀ := l₀) (sb := sb) hpe hmb hsz hle hadd
  simp only [Nat.zero_add] at hl
  exact pv_memberPtr hl htp hv ha hch hp

/-! ### The comparisons -/

theorem cv_nullNe {X : Ctx} {m : Mem} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (ha : ptrVal X m a = some (.addr 0)) (hb : ptrVal X m b = some (.addr 0)) :
    condVal X m (.mk (.cmp .ne .pointer a b fe) ty cat loc) = some 0 :=
  (cv_ptrNe ha hb pe_addr).trans rfl

theorem cv_nullEq {X : Ctx} {m : Mem} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (ha : ptrVal X m a = some (.addr 0)) (hb : ptrVal X m b = some (.addr 0)) :
    condVal X m (.mk (.cmp .eq .pointer a b fe) ty cat loc) = some 1 :=
  (cv_ptrEq ha hb pe_addr).trans rfl

theorem cv_blkNe {X : Ctx} {m : Mem} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {fb : BlockId} {o : Nat} {sb : PtrSub} (ha : ptrVal X m a = some (.blk fb o sb)) (hb : ptrVal X m b = some (.addr 0))
    (hl : m.isAlive fb) (hn : nonNullB m fb o = true) :
    condVal X m (.mk (.cmp .ne .pointer a b fe) ty cat loc) = some 1 :=
  (cv_ptrNe ha hb (pe_nullR hl hn)).trans rfl

theorem cv_blkEq {X : Ctx} {m : Mem} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {fb : BlockId} {o : Nat} {sb : PtrSub} (ha : ptrVal X m a = some (.blk fb o sb)) (hb : ptrVal X m b = some (.addr 0))
    (hl : m.isAlive fb) (hn : nonNullB m fb o = true) :
    condVal X m (.mk (.cmp .eq .pointer a b fe) ty cat loc) = some 0 :=
  (cv_ptrEq ha hb (pe_nullR hl hn)).trans rfl

end

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`if (c) t else e`** of a condition of known value: the branch it picks,
on the frame after the condition's observations (`reach_vcg_iteC`). -/
theorem reach_iteV (hIK : VCG.IKeep I K) (hF : FrB heap L m₀ A S M) {c : Ast.Expr} {t e : Stmt} {x : Int}
    (hv : condVal ⟨L, A⟩ M c = some x) (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt (.ite c t e) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt (if x ≠ 0 then t else e) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (if x ≠ 0 then t else e) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite c t e) k A stk M, log) :=
  reach_vcg_iteC hIK hF hv hK hI (fun cs M' hF' _ hK' hx hI' => by
      have := h cs M' hF' hK'; simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at this; exact this hI')
    (fun cs M' hF' _ hK' hx hI' => by
      have := h cs M' hF' hK'; simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte] at this; exact this hI')

/-- `OPTCALL(usernodeproc)` (nauty.c:619): `usernodeproc` holds `NULL`, so the call is skipped. -/
theorem reach_619 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    {P : Ast.Program} (hu : L.units[A.unit]? = some P) {b : BlockId} (hs : SOK L A P m₀ "usernodeproc" b)
    (hp : PtrAt m₀ b 0 (.addr 0)) (hK : ∀ b, K b → b < m₀.next) (p : Nat → SrcPos)
    (hI : I (.stmt (fp0.L619_2 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (fp0.L619_2 p) k A stk M, log) := by
  unfold fp0.L619_2 at hI ⊢
  refine reach_iteV hIK hF (x := 0) ?_ hK hI h
  exact cv_nullNe (pv_staticPtr hF hu hs hp rfl (by rw [hT]; rfl) (.inr rfl)) (pv_NULL rfl rfl)

/-- `OPTCALL(userlevelproc)` (nauty.c:625): `userlevelproc` holds `NULL`, so the call is skipped. -/
theorem reach_625 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    {P : Ast.Program} (hu : L.units[A.unit]? = some P) {b : BlockId} (hs : SOK L A P m₀ "userlevelproc" b)
    (hp : PtrAt m₀ b 0 (.addr 0)) (hK : ∀ b, K b → b < m₀.next) (p : Nat → SrcPos)
    (hI : I (.stmt (fp0.L625_2 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (fp0.L625_2 p) k A stk M, log) := by
  unfold fp0.L625_2 at hI ⊢
  refine reach_iteV hIK hF (x := 0) ?_ hK hI h
  exact cv_nullNe (pv_staticPtr hF hu hs hp rfl (by rw [hT]; rfl) (.inr rfl)) (pv_NULL rfl rfl)

/-- `if (getcanon && usercanonproc != NULL)` (nauty.c:626): `getcanon` is 1
and `usercanonproc` holds `NULL`, so the branch is skipped. -/
theorem reach_626 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    {P : Ast.Program} (hu : L.units[A.unit]? = some P) {bg b : BlockId} (hg : SOK L A P m₀ "getcanon" bg) (hgi : IntAt m₀ bg 0 1)
    (hs : SOK L A P m₀ "usercanonproc" b) (hp : PtrAt m₀ b 0 (.addr 0)) (hK : ∀ b, K b → b < m₀.next)
    (p : Nat → SrcPos) (hI : I (.stmt (fp0.L626 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (fp0.L626 p) k A stk M, log) := by
  unfold fp0.L626 at hI ⊢
  refine reach_iteV hIK hF (x := 0) ?_ hK hI h
  exact (cv_logAnd2 (ov_cond (condVal_of_pureVal (pv_sok hT hF hu hg hgi rfl)))
    (ov_cond (cv_nullNe (pv_staticPtr hF hu hs hp rfl (by rw [hT]; rfl) (.inr rfl)) (pv_NULL rfl rfl)))).trans rfl

/-- `OPTCALL(userlevelproc)` (nauty.c:700): `userlevelproc` holds `NULL`, so the call is skipped. -/
theorem reach_700 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    {P : Ast.Program} (hu : L.units[A.unit]? = some P) {b : BlockId} (hs : SOK L A P m₀ "userlevelproc" b)
    (hp : PtrAt m₀ b 0 (.addr 0)) (hK : ∀ b, K b → b < m₀.next) (p : Nat → SrcPos)
    (hI : I (.stmt (fp0.L700_2 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (fp0.L700_2 p) k A stk M, log) := by
  unfold fp0.L700_2 at hI ⊢
  refine reach_iteV hIK hF (x := 0) ?_ hK hI h
  exact cv_nullNe (pv_staticPtr hF hu hs hp rfl (by rw [hT]; rfl) (.inr rfl)) (pv_NULL rfl rfl)

/-- `OPTCALL(usernodeproc)` (nauty.c:810): `usernodeproc` holds `NULL`, so the call is skipped. -/
theorem reach_810 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    {P : Ast.Program} (hu : L.units[A.unit]? = some P) {b : BlockId} (hs : SOK L A P m₀ "usernodeproc" b)
    (hp : PtrAt m₀ b 0 (.addr 0)) (hK : ∀ b, K b → b < m₀.next) (p : Nat → SrcPos)
    (hI : I (.stmt (on0.L810_2 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (on0.L810_2 p) k A stk M, log) := by
  unfold on0.L810_2 at hI ⊢
  refine reach_iteV hIK hF (x := 0) ?_ hK hI h
  exact cv_nullNe (pv_staticPtr hF hu hs hp rfl (by rw [hT]; rfl) (.inr rfl)) (pv_NULL rfl rfl)

/-- `OPTCALL(userautomproc)` (nauty.c:990): `userautomproc` holds `NULL`, so the call is skipped. -/
theorem reach_990 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    {P : Ast.Program} (hu : L.units[A.unit]? = some P) {b : BlockId} (hs : SOK L A P m₀ "userautomproc" b)
    (hp : PtrAt m₀ b 0 (.addr 0)) (hK : ∀ b, K b → b < m₀.next) (p : Nat → SrcPos)
    (hI : I (.stmt (pn.L990_2 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (pn.L990_2 p) k A stk M, log) := by
  unfold pn.L990_2 at hI ⊢
  refine reach_iteV hIK hF (x := 0) ?_ hK hI h
  exact cv_nullNe (pv_staticPtr hF hu hs hp rfl (by rw [hT]; rfl) (.inr rfl)) (pv_NULL rfl rfl)

/-- `OPTCALL(userautomproc)` (nauty.c:1009): `userautomproc` holds `NULL`, so the call is skipped. -/
theorem reach_1009 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    {P : Ast.Program} (hu : L.units[A.unit]? = some P) {b : BlockId} (hs : SOK L A P m₀ "userautomproc" b)
    (hp : PtrAt m₀ b 0 (.addr 0)) (hK : ∀ b, K b → b < m₀.next) (p : Nat → SrcPos)
    (hI : I (.stmt (pn.L1009_2 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (pn.L1009_2 p) k A stk M, log) := by
  unfold pn.L1009_2 at hI ⊢
  refine reach_iteV hIK hF (x := 0) ?_ hK hI h
  exact cv_nullNe (pv_staticPtr hF hu hs hp rfl (by rw [hT]; rfl) (.inr rfl)) (pv_NULL rfl rfl)

/-- `if (getcanon && usercanonproc != NULL)` (nauty.c:1025): `getcanon` is 1
and `usercanonproc` holds `NULL`, so the branch is skipped. -/
theorem reach_1025 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    {P : Ast.Program} (hu : L.units[A.unit]? = some P) {bg b : BlockId} (hg : SOK L A P m₀ "getcanon" bg) (hgi : IntAt m₀ bg 0 1)
    (hs : SOK L A P m₀ "usercanonproc" b) (hp : PtrAt m₀ b 0 (.addr 0)) (hK : ∀ b, K b → b < m₀.next)
    (p : Nat → SrcPos) (hI : I (.stmt (pn.L1025 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (pn.L1025 p) k A stk M, log) := by
  unfold pn.L1025 at hI ⊢
  refine reach_iteV hIK hF (x := 0) ?_ hK hI h
  exact (cv_logAnd2 (ov_cond (condVal_of_pureVal (pv_sok hT hF hu hg hgi rfl)))
    (ov_cond (cv_nullNe (pv_staticPtr hF hu hs hp rfl (by rw [hT]; rfl) (.inr rfl)) (pv_NULL rfl rfl)))).trans rfl

/-- `if (g == NULL) g = g_arg;` (nauty.c:463): `g` holds `NULL`
(453 stored it), so the assignment runs. -/
theorem reach_463 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    {P : Ast.Program} (hu : L.units[A.unit]? = some P) {b : BlockId} (hs : SOK L A P m₀ "g" b)
    (hp : PtrAt m₀ b 0 (.addr 0)) (hK : ∀ b, K b → b < m₀.next) (p : Nat → SrcPos)
    (hI : I (.stmt (nau.L463_2 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt (nau.L463 p) k A stk M', log) → Reach (openLTS L E) I W Q (.stmt (nau.L463 p) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L463_2 p) k A stk M, log) := by
  unfold nau.L463_2 at hI ⊢
  refine reach_iteV hIK hF (x := 1) ?_ hK hI h
  exact cv_nullEq (pv_staticPtr hF hu hs hp rfl (by rw [hT]; rfl) (.inl rfl)) (pv_NULL rfl rfl)

/-- `if (canong == NULL) canong = canong_arg;` (nauty.c:464): `canong` holds `NULL`
(453 stored it), so the assignment runs. -/
theorem reach_464 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    {P : Ast.Program} (hu : L.units[A.unit]? = some P) {b : BlockId} (hs : SOK L A P m₀ "canong" b)
    (hp : PtrAt m₀ b 0 (.addr 0)) (hK : ∀ b, K b → b < m₀.next) (p : Nat → SrcPos)
    (hI : I (.stmt (nau.L464_2 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt (nau.L464 p) k A stk M', log) → Reach (openLTS L E) I W Q (.stmt (nau.L464 p) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L464_2 p) k A stk M, log) := by
  unfold nau.L464_2 at hI ⊢
  refine reach_iteV hIK hF (x := 1) ?_ hK hI h
  exact cv_nullEq (pv_staticPtr hF hu hs hp rfl (by rw [hT]; rfl) (.inl rfl)) (pv_NULL rfl rfl)

/-- `OPTCALL(dispatch.init)` (nauty.c:455): the field (offset 72) holds `NULL`. -/
theorem reach_455 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    (hu : L.units[A.unit]? = some TrackerTheorems.NautyCanonIO.nauty) {b : BlockId}
    (hs : SOK L A TrackerTheorems.NautyCanonIO.nauty m₀ "dispatch" b) (hL : LiveObj m₀ b 88) (hp : PtrAt m₀ b 72 (.addr 0)) (hK : ∀ b, K b → b < m₀.next)
    (p : Nat → SrcPos) (hI : I (.stmt (nau.L455_2 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L455_2 p) k A stk M, log) := by
  unfold nau.L455_2 at hI ⊢
  refine reach_iteV hIK hF (x := 0) ?_ hK hI h
  exact cv_nullNe (pv_staticMember hF hs (by unfold Linked.comps; rw [hu]; rfl) (by unfold Linked.comps; rw [hu]; rfl) (by omega) hL hp rfl (by rw [hT]; rfl) (.inr rfl) (by simp only [volFree, namedObj, Linked.comps, hu]; rfl)) (pv_NULL rfl rfl)

/-- `OPTCALL(dispatch.cleanup)` (nauty.c:530): the field (offset 80) holds `NULL`. -/
theorem reach_530 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    (hu : L.units[A.unit]? = some TrackerTheorems.NautyCanonIO.nauty) {b : BlockId}
    (hs : SOK L A TrackerTheorems.NautyCanonIO.nauty m₀ "dispatch" b) (hL : LiveObj m₀ b 88) (hp : PtrAt m₀ b 80 (.addr 0)) (hK : ∀ b, K b → b < m₀.next)
    (p : Nat → SrcPos) (hI : I (.stmt (nau.L530_2 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L530_2 p) k A stk M, log) := by
  unfold nau.L530_2 at hI ⊢
  refine reach_iteV hIK hF (x := 0) ?_ hK hI h
  exact cv_nullNe (pv_staticMember hF hs (by unfold Linked.comps; rw [hu]; rfl) (by unfold Linked.comps; rw [hu]; rfl) (by omega) hL hp rfl (by rw [hT]; rfl) (.inr rfl) (by simp only [volFree, namedObj, Linked.comps, hu]; rfl)) (pv_NULL rfl rfl)

/-- `OPTCALL(dispatch.check)` (nauty.c:352): the field (offset 64) holds a
function's block, alive, so the call runs. -/
theorem reach_352 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    (hu : L.units[A.unit]? = some TrackerTheorems.NautyCanonIO.nauty) {b : BlockId}
    (hs : SOK L A TrackerTheorems.NautyCanonIO.nauty m₀ "dispatch" b) (hL : LiveObj m₀ b 88) {fb : BlockId} (hp : PtrAt m₀ b 64 (.blk fb 0 .whole)) (hfa : m₀.isAlive fb)
    (hfb : fb < m₀.next) (hK : ∀ b, K b → b < m₀.next)
    (p : Nat → SrcPos) (hI : I (.stmt (nau.L352_2 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt (nau.L352 p) k A stk M', log) → Reach (openLTS L E) I W Q (.stmt (nau.L352 p) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L352_2 p) k A stk M, log) := by
  unfold nau.L352_2 at hI ⊢
  refine reach_iteV hIK hF (x := 1) ?_ hK hI h
  exact cv_blkNe (pv_staticMember hF hs (by unfold Linked.comps; rw [hu]; rfl) (by unfold Linked.comps; rw [hu]; rfl) (by omega) hL hp rfl (by rw [hT]; rfl) (.inr rfl) (by simp only [volFree, namedObj, Linked.comps, hu]; rfl)) (pv_NULL rfl rfl) (isAlive_blocks (blocks_lt hF hfb) hfa) (FrB.nonNullB hF _ _)

/-- `OPTCALL(dispatch.freedyn)` (nauty.c:526): the field (offset 56) holds a
function's block, alive, so the call runs. -/
theorem reach_526 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    (hu : L.units[A.unit]? = some TrackerTheorems.NautyCanonIO.nauty) {b : BlockId}
    (hs : SOK L A TrackerTheorems.NautyCanonIO.nauty m₀ "dispatch" b) (hL : LiveObj m₀ b 88) {fb : BlockId} (hp : PtrAt m₀ b 56 (.blk fb 0 .whole)) (hfa : m₀.isAlive fb)
    (hfb : fb < m₀.next) (hK : ∀ b, K b → b < m₀.next)
    (p : Nat → SrcPos) (hI : I (.stmt (nau.L526_2 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt (nau.L526 p) k A stk M', log) → Reach (openLTS L E) I W Q (.stmt (nau.L526 p) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L526_2 p) k A stk M, log) := by
  unfold nau.L526_2 at hI ⊢
  refine reach_iteV hIK hF (x := 1) ?_ hK hI h
  exact cv_blkNe (pv_staticMember hF hs (by unfold Linked.comps; rw [hu]; rfl) (by unfold Linked.comps; rw [hu]; rfl) (by omega) hL hp rfl (by rw [hT]; rfl) (.inr rfl) (by simp only [volFree, namedObj, Linked.comps, hu]; rfl)) (pv_NULL rfl rfl) (isAlive_blocks (blocks_lt hF hfb) hfa) (FrB.nonNullB hF _ _)

/-- `if (dispatch.refine == NULL || dispatch.updatecan == NULL ||
dispatch.targetcell == NULL || dispatch.cheapautom == NULL)` (nauty.c:279-280):
each field (offsets 24, 16, 48, 40) holds a live function's block, so the
error branch is skipped. -/
theorem reach_279 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    (hu : L.units[A.unit]? = some TrackerTheorems.NautyCanonIO.nauty) {b : BlockId}
    (hs : SOK L A TrackerTheorems.NautyCanonIO.nauty m₀ "dispatch" b) (hL : LiveObj m₀ b 88) {f₁ f₂ f₃ f₄ : BlockId}
    (hp₁ : PtrAt m₀ b 24 (.blk f₁ 0 .whole)) (ha₁ : m₀.isAlive f₁) (hb₁ : f₁ < m₀.next)
    (hp₂ : PtrAt m₀ b 16 (.blk f₂ 0 .whole)) (ha₂ : m₀.isAlive f₂) (hb₂ : f₂ < m₀.next)
    (hp₃ : PtrAt m₀ b 48 (.blk f₃ 0 .whole)) (ha₃ : m₀.isAlive f₃) (hb₃ : f₃ < m₀.next)
    (hp₄ : PtrAt m₀ b 40 (.blk f₄ 0 .whole)) (ha₄ : m₀.isAlive f₄) (hb₄ : f₄ < m₀.next)
    (hK : ∀ b, K b → b < m₀.next) (p : Nat → SrcPos) (hI : I (.stmt (nau.L279 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L279 p) k A stk M, log) := by
  unfold nau.L279 at hI ⊢
  refine reach_iteV hIK hF (x := 0) ?_ hK hI h
  exact (cv_logOr2 (ov_cond ((cv_logOr2 (ov_cond ((cv_logOr2 (ov_cond (cv_blkEq (pv_staticMember hF hs (by unfold Linked.comps; rw [hu]; rfl) (by unfold Linked.comps; rw [hu]; rfl) (by omega) hL hp₁ rfl (by rw [hT]; rfl) (.inr rfl) (by simp only [volFree, namedObj, Linked.comps, hu]; rfl)) (pv_NULL rfl rfl) (isAlive_blocks (blocks_lt hF hb₁) ha₁) (FrB.nonNullB hF _ _)))
    (ov_cond (cv_blkEq (pv_staticMember hF hs (by unfold Linked.comps; rw [hu]; rfl) (by unfold Linked.comps; rw [hu]; rfl) (by omega) hL hp₂ rfl (by rw [hT]; rfl) (.inr rfl) (by simp only [volFree, namedObj, Linked.comps, hu]; rfl)) (pv_NULL rfl rfl) (isAlive_blocks (blocks_lt hF hb₂) ha₂) (FrB.nonNullB hF _ _)))).trans rfl))
    (ov_cond (cv_blkEq (pv_staticMember hF hs (by unfold Linked.comps; rw [hu]; rfl) (by unfold Linked.comps; rw [hu]; rfl) (by omega) hL hp₃ rfl (by rw [hT]; rfl) (.inr rfl) (by simp only [volFree, namedObj, Linked.comps, hu]; rfl)) (pv_NULL rfl rfl) (isAlive_blocks (blocks_lt hF hb₃) ha₃) (FrB.nonNullB hF _ _)))).trans rfl))
    (ov_cond (cv_blkEq (pv_staticMember hF hs (by unfold Linked.comps; rw [hu]; rfl) (by unfold Linked.comps; rw [hu]; rfl) (by omega) hL hp₄ rfl (by rw [hT]; rfl) (.inr rfl) (by simp only [volFree, namedObj, Linked.comps, hu]; rfl)) (pv_NULL rfl rfl) (isAlive_blocks (blocks_lt hF hb₄) ha₄) (FrB.nonNullB hF _ _)))).trans rfl

/-- `else if (dispatch.refine1 && m_arg == 1)` (nauty.c:276): `refine1`'s
field (offset 32) holds a live function's block, so the test is `m_arg == 1`
for the `int` parameter `m_arg` holding `mv`. -/
theorem reach_276 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    (hu : L.units[A.unit]? = some TrackerTheorems.NautyCanonIO.nauty) {b : BlockId}
    (hs : SOK L A TrackerTheorems.NautyCanonIO.nauty m₀ "dispatch" b) (hL : LiveObj m₀ b 88) {f : BlockId} (hp : PtrAt m₀ b 32 (.blk f 0 .whole)) (hfa : m₀.isAlive f)
    (hfb : f < m₀.next) {sl : Slot} (hl : look S "m_arg" = some sl) (hlay : sl.lay = .int 4 true 4)
    {mv : Int} (hv : sl.v = .int mv) (hlo : LayOK L A nau.ty3 (.int 4 true 4))
    (hK : ∀ b, K b → b < m₀.next) (p : Nat → SrcPos) (hI : I (.stmt (nau.L276 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt (if mv = 1 then nau.L277 p else .null) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (if mv = 1 then nau.L277 p else .null) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L276 p) k A stk M, log) := by
  have h₁ := (pv_staticMember (c := 41) (i := 4) (t := nau.ty17) (tv := nau.ty15) (lv := p 51) (l := p 52)
    (l' := p 53) (f₁ := false) (f₂ := false) (rp := []) (t' := nau.ty17) (cat := .rvalue) (M := M) hF hs (by unfold Linked.comps; rw [hu]; rfl) (by unfold Linked.comps; rw [hu]; rfl) (by omega) hL hp rfl (by rw [hT]; rfl) (.inr rfl) (by simp only [volFree, namedObj, Linked.comps, hu]; rfl))
  have h₂ := hF.pureVal hl hlay hv hlo (l₁ := p 54) (l₂ := p 55) (f₁ := false) (f₂ := false) (rp := [])
    (c := .rvalue) (t' := nau.ty3)
  unfold nau.L276 at hI ⊢
  have hc : condVal ⟨L, A⟩ M (.mk (.cmp .eq (.signed 32)
      (.mk (.conv .lvalue (.mk (.var (.local "m_arg")) nau.ty3 .lvalue (p 54)) false false []) nau.ty3 .rvalue (p 55))
      (.mk (.intConst 1) nau.ty3 .rvalue (p 56)) false) nau.ty3 .rvalue (p 57)) = some (if mv = 1 then 1 else 0) := by
    apply condVal_of_pureVal
    have h₂' : readVal ⟨L, A⟩ M (.local "m_arg") nau.ty3 = some mv := h₂
    have hi : intTy nau.ty3 = true := by rfl
    have hk : cmpIsInt (.signed 32) = true := by rfl
    simp only [pureVal, h₂', hi, hk, Expr.ty]
    by_cases hm : mv = 1 <;> simp [hm, cmpNum]
  have hv' := cv_logAnd2 (ty := nau.ty3) (cat := .rvalue) (loc := p 58) (ov_ptr h₁ rfl (ptv_blk (isAlive_blocks (blocks_lt hF hfb) hfa))) (ov_cond hc)
  by_cases hm : mv = 1
  · simp only [hm, ↓reduceIte] at hv' h
    exact reach_iteV hIK hF (x := 1) (hv'.trans rfl) hK hI h
  · simp only [hm, ↓reduceIte] at hv' h
    exact reach_iteV hIK hF (x := 0) (hv'.trans rfl) hK hI h

/-- `if (options->dispatch == NULL)` (nauty.c:265): `nauty()`'s parameter
`options` holds the start of canonio's static `options` (an `optionblk`,
128 bytes), whose `dispatch` member (offset 104) holds a live
`dispatchvec`'s start (`&dispatch_graph`), so the error branch is skipped
and the copy (272) runs. -/
theorem reach_265 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    (hu : L.units[A.unit]? = some TrackerTheorems.NautyCanonIO.nauty) {sl : Slot} (hl : look S "options" = some sl)
    (hlo : LayOK L A nau.ty0 .ptr) {ob : BlockId} (hc : ptrCellAt M sl.b 0 8 = some (.blk ob 0 .whole))
    (hob : ob < m₀.next) (hL : LiveObj m₀ ob 128) {dg : BlockId} (hp : PtrAt m₀ ob 104 (.blk dg 0 .whole))
    (hda : m₀.isAlive dg) (hdb : dg < m₀.next)
    (hK : ∀ b, K b → b < m₀.next) (p : Nat → SrcPos) (hI : I (.stmt (nau.L265 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt (nau.L272 p) k A stk M', log) → Reach (openLTS L E) I W Q (.stmt (nau.L272 p) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L265 p) k A stk M, log) := by
  have he := blocks_lt hF hob
  have hpo := FrB.ptrVal_at (l₁ := p 0) (l₂ := p 1) (f₁ := false) (f₂ := false) (rp := []) (c := .rvalue)
    (t' := nau.ty0) hF hl hlo hc
  have hL' : LiveObj M ob 128 := by
    obtain ⟨blk, hb, h1, h2, h3⟩ := hL; exact ⟨blk, he.trans hb, h1, h2, h3⟩
  have hp' : PtrAt M ob 104 (.blk dg 0 .whole) := by unfold PtrAt; rw [ptrCellAt_blocks he]; exact hp
  unfold nau.L265 at hI ⊢
  refine reach_iteV hIK hF (x := 0) ?_ hK hI h
  exact cv_blkEq (pv_derefMember hpo (by unfold Linked.comps; rw [hu]; rfl) (by unfold Linked.comps; rw [hu]; rfl)
    (by omega) hL' hp' rfl (by rw [hT]; rfl) (.inl rfl) (by simp [volFree, namedObj, ptrObj, pendAcc, Linked.comps, hu]))
    (pv_NULL rfl rfl) (isAlive_blocks (blocks_lt hF hdb) hda) (FrB.nonNullB hF _ _)

end

/-! ### Axioms -/

/-! ### From the search state

The premises of the callback tests, from `NautyState` at the frame's entry
memory `m₀`: each static's `SOK` (its resolution and non-volatility are
the unit's, its block is below `m₀.next` since it has one and `m₀` is
fresh above `next`, and `writable`, `unshared` give the rest), its `NULL`
and `getcanon`'s 1 (`options`, v13). The function runs in unit 0
(`hA`). -/

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {NS : NautyLink L} {H : Heap} {inf n : Nat} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Hex.GraphIso.Nauty.Search n}

/-- **A static of nauty.c is `SOK`** under the search state. -/
theorem sok_of_state {m : Mem} (hst : NautyState NS m H inf ctx st) (hm : Mem.Fresh m) (hA : A.unit = uNauty)
    {name : String}
    (hr : name ∈ usedSyms TrackerTheorems.NautyCanonIO.nauty ∨
      (∃ g ∈ TrackerTheorems.NautyCanonIO.nauty.globals.toList, g.symbol = name ∧ g.status ≠ .declaration) ∨
      (∃ f ∈ TrackerTheorems.NautyCanonIO.nauty.functions.toList, f.symbol = name ∧ f.body.isSome))
    (hv : (TrackerTheorems.NautyCanonIO.nauty.globals.toList.find? (·.symbol == name)).any (·.type.quals.volatile) = false)
    (hmem : NS.blk 0 name ∈ staticBlocks NS) (hex : ∃ blk, m.blocks (NS.blk 0 name) = some blk) :
    SOK L A TrackerTheorems.NautyCanonIO.nauty m name (NS.blk 0 name) := by
  obtain ⟨blk, hb⟩ := hex
  refine ⟨by rw [hA]; exact NS.resolves 0 _ name rfl hr, hv,
    Nat.lt_of_not_le fun h' => by rw [hm _ h'] at hb; simp at hb, fun blk hb => ?_⟩
  obtain ⟨h1, h2, -⟩ := hst.writable _ (List.mem_append_left _ hmem) blk hb
  exact ⟨h1, h2, hst.unshared _ hmem blk hb⟩

theorem units_of_state (NS : NautyLink L) (hA : A.unit = uNauty) :
    L.units[A.unit]? = some TrackerTheorems.NautyCanonIO.nauty := by
  rw [hA]; exact NS.units 0 _ rfl

theorem sok_getcanon {m : Mem} (hst : NautyState NS m H inf ctx st) (hm : Mem.Fresh m) (hA : A.unit = uNauty) :
    SOK L A TrackerTheorems.NautyCanonIO.nauty m "getcanon" (NS.blk 0 "getcanon") :=
  sok_of_state hst hm hA (.inr (.inl (by decide))) (by decide) (by simp [staticBlocks])
    (let ⟨blk, h, _⟩ := hst.options.1.1; ⟨blk, h⟩)

theorem sok_usernodeproc {m : Mem} (hst : NautyState NS m H inf ctx st) (hm : Mem.Fresh m) (hA : A.unit = uNauty) :
    SOK L A TrackerTheorems.NautyCanonIO.nauty m "usernodeproc" (NS.blk 0 "usernodeproc") :=
  sok_of_state hst hm hA (.inr (.inl (by decide))) (by decide) (by simp [staticBlocks])
    (let ⟨blk, h, _⟩ := ptrCellAt_some hst.options.2.2.2.2.2.2.2.1; ⟨blk, h⟩)

theorem sok_userautomproc {m : Mem} (hst : NautyState NS m H inf ctx st) (hm : Mem.Fresh m) (hA : A.unit = uNauty) :
    SOK L A TrackerTheorems.NautyCanonIO.nauty m "userautomproc" (NS.blk 0 "userautomproc") :=
  sok_of_state hst hm hA (.inr (.inl (by decide))) (by decide) (by simp [staticBlocks])
    (let ⟨blk, h, _⟩ := ptrCellAt_some hst.options.2.2.2.2.2.2.2.2.1; ⟨blk, h⟩)

theorem sok_userlevelproc {m : Mem} (hst : NautyState NS m H inf ctx st) (hm : Mem.Fresh m) (hA : A.unit = uNauty) :
    SOK L A TrackerTheorems.NautyCanonIO.nauty m "userlevelproc" (NS.blk 0 "userlevelproc") :=
  sok_of_state hst hm hA (.inr (.inl (by decide))) (by decide) (by simp [staticBlocks])
    (let ⟨blk, h, _⟩ := ptrCellAt_some hst.options.2.2.2.2.2.2.2.2.2.1; ⟨blk, h⟩)

theorem sok_usercanonproc {m : Mem} (hst : NautyState NS m H inf ctx st) (hm : Mem.Fresh m) (hA : A.unit = uNauty) :
    SOK L A TrackerTheorems.NautyCanonIO.nauty m "usercanonproc" (NS.blk 0 "usercanonproc") :=
  sok_of_state hst hm hA (.inr (.inl (by decide))) (by decide) (by simp [staticBlocks])
    (let ⟨blk, h, _⟩ := ptrCellAt_some hst.options.2.2.2.2.2.2.2.2.2.2.1; ⟨blk, h⟩)

/-- `reach_619` from the search state at `m₀`. -/
theorem reach_619_of_state (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    (hst : NautyState NS m₀ H inf ctx st) (hm : Mem.Fresh m₀) (hA : A.unit = uNauty)
    (hK : ∀ b, K b → b < m₀.next) (p : Nat → SrcPos) (hI : I (.stmt (fp0.L619_2 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (fp0.L619_2 p) k A stk M, log) :=
  reach_619 hIK hT hF (units_of_state NS hA) (sok_usernodeproc hst hm hA) hst.options.2.2.2.2.2.2.2.1 hK p hI h

/-- `reach_625` from the search state at `m₀`. -/
theorem reach_625_of_state (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    (hst : NautyState NS m₀ H inf ctx st) (hm : Mem.Fresh m₀) (hA : A.unit = uNauty)
    (hK : ∀ b, K b → b < m₀.next) (p : Nat → SrcPos) (hI : I (.stmt (fp0.L625_2 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (fp0.L625_2 p) k A stk M, log) :=
  reach_625 hIK hT hF (units_of_state NS hA) (sok_userlevelproc hst hm hA) hst.options.2.2.2.2.2.2.2.2.2.1 hK p hI h

/-- `reach_626` from the search state at `m₀`. -/
theorem reach_626_of_state (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    (hst : NautyState NS m₀ H inf ctx st) (hm : Mem.Fresh m₀) (hA : A.unit = uNauty)
    (hK : ∀ b, K b → b < m₀.next) (p : Nat → SrcPos) (hI : I (.stmt (fp0.L626 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (fp0.L626 p) k A stk M, log) :=
  reach_626 hIK hT hF (units_of_state NS hA) (sok_getcanon hst hm hA) hst.options.1 (sok_usercanonproc hst hm hA) hst.options.2.2.2.2.2.2.2.2.2.2.1 hK p hI h

/-- `reach_700` from the search state at `m₀`. -/
theorem reach_700_of_state (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    (hst : NautyState NS m₀ H inf ctx st) (hm : Mem.Fresh m₀) (hA : A.unit = uNauty)
    (hK : ∀ b, K b → b < m₀.next) (p : Nat → SrcPos) (hI : I (.stmt (fp0.L700_2 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (fp0.L700_2 p) k A stk M, log) :=
  reach_700 hIK hT hF (units_of_state NS hA) (sok_userlevelproc hst hm hA) hst.options.2.2.2.2.2.2.2.2.2.1 hK p hI h

/-- `reach_810` from the search state at `m₀`. -/
theorem reach_810_of_state (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    (hst : NautyState NS m₀ H inf ctx st) (hm : Mem.Fresh m₀) (hA : A.unit = uNauty)
    (hK : ∀ b, K b → b < m₀.next) (p : Nat → SrcPos) (hI : I (.stmt (on0.L810_2 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (on0.L810_2 p) k A stk M, log) :=
  reach_810 hIK hT hF (units_of_state NS hA) (sok_usernodeproc hst hm hA) hst.options.2.2.2.2.2.2.2.1 hK p hI h

/-- `reach_990` from the search state at `m₀`. -/
theorem reach_990_of_state (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    (hst : NautyState NS m₀ H inf ctx st) (hm : Mem.Fresh m₀) (hA : A.unit = uNauty)
    (hK : ∀ b, K b → b < m₀.next) (p : Nat → SrcPos) (hI : I (.stmt (pn.L990_2 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (pn.L990_2 p) k A stk M, log) :=
  reach_990 hIK hT hF (units_of_state NS hA) (sok_userautomproc hst hm hA) hst.options.2.2.2.2.2.2.2.2.1 hK p hI h

/-- `reach_1009` from the search state at `m₀`. -/
theorem reach_1009_of_state (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    (hst : NautyState NS m₀ H inf ctx st) (hm : Mem.Fresh m₀) (hA : A.unit = uNauty)
    (hK : ∀ b, K b → b < m₀.next) (p : Nat → SrcPos) (hI : I (.stmt (pn.L1009_2 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (pn.L1009_2 p) k A stk M, log) :=
  reach_1009 hIK hT hF (units_of_state NS hA) (sok_userautomproc hst hm hA) hst.options.2.2.2.2.2.2.2.2.1 hK p hI h

/-- `reach_1025` from the search state at `m₀`. -/
theorem reach_1025_of_state (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : FrB heap L m₀ A S M)
    (hst : NautyState NS m₀ H inf ctx st) (hm : Mem.Fresh m₀) (hA : A.unit = uNauty)
    (hK : ∀ b, K b → b < m₀.next) (p : Nat → SrcPos) (hI : I (.stmt (pn.L1025 p) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (pn.L1025 p) k A stk M, log) :=
  reach_1025 hIK hT hF (units_of_state NS hA) (sok_getcanon hst hm hA) hst.options.1 (sok_usercanonproc hst hm hA) hst.options.2.2.2.2.2.2.2.2.2.2.1 hK p hI h

end

/-- info: 'LvccNautyProofs.C.PtrTests.reach_265' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_265

/-- info: 'LvccNautyProofs.C.PtrTests.reach_276' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_276

/-- info: 'LvccNautyProofs.C.PtrTests.reach_279' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_279

/-- info: 'LvccNautyProofs.C.PtrTests.reach_352' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_352

/-- info: 'LvccNautyProofs.C.PtrTests.reach_455' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_455

/-- info: 'LvccNautyProofs.C.PtrTests.reach_463' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_463

/-- info: 'LvccNautyProofs.C.PtrTests.reach_464' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_464

/-- info: 'LvccNautyProofs.C.PtrTests.reach_526' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_526

/-- info: 'LvccNautyProofs.C.PtrTests.reach_530' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_530

/-- info: 'LvccNautyProofs.C.PtrTests.reach_619' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_619

/-- info: 'LvccNautyProofs.C.PtrTests.reach_625' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_625

/-- info: 'LvccNautyProofs.C.PtrTests.reach_626' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_626

/-- info: 'LvccNautyProofs.C.PtrTests.reach_700' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_700

/-- info: 'LvccNautyProofs.C.PtrTests.reach_810' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_810

/-- info: 'LvccNautyProofs.C.PtrTests.reach_990' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_990

/-- info: 'LvccNautyProofs.C.PtrTests.reach_1009' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_1009

/-- info: 'LvccNautyProofs.C.PtrTests.reach_1025' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_1025

/-- info: 'LvccNautyProofs.C.PtrTests.sok_of_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sok_of_state

/-- info: 'LvccNautyProofs.C.PtrTests.units_of_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms units_of_state

/-- info: 'LvccNautyProofs.C.PtrTests.sok_getcanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sok_getcanon

/-- info: 'LvccNautyProofs.C.PtrTests.sok_usernodeproc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sok_usernodeproc

/-- info: 'LvccNautyProofs.C.PtrTests.sok_userautomproc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sok_userautomproc

/-- info: 'LvccNautyProofs.C.PtrTests.sok_userlevelproc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sok_userlevelproc

/-- info: 'LvccNautyProofs.C.PtrTests.sok_usercanonproc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sok_usercanonproc

/-- info: 'LvccNautyProofs.C.PtrTests.reach_619_of_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_619_of_state

/-- info: 'LvccNautyProofs.C.PtrTests.reach_625_of_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_625_of_state

/-- info: 'LvccNautyProofs.C.PtrTests.reach_626_of_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_626_of_state

/-- info: 'LvccNautyProofs.C.PtrTests.reach_700_of_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_700_of_state

/-- info: 'LvccNautyProofs.C.PtrTests.reach_810_of_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_810_of_state

/-- info: 'LvccNautyProofs.C.PtrTests.reach_990_of_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_990_of_state

/-- info: 'LvccNautyProofs.C.PtrTests.reach_1009_of_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_1009_of_state

/-- info: 'LvccNautyProofs.C.PtrTests.reach_1025_of_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_1025_of_state

end LvccNautyProofs.C.PtrTests

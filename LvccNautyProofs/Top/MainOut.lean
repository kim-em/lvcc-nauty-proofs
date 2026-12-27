/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Top.MainTail
import LvccNautyProofs.C.CallPre
import LvccNautyProofs.Model.MainLoops
import TrackerTheorems.VCG.CondOp
import TrackerTheorems.VCG.Tactic
import TrackerTheorems.VCG.ReachIncStmt
import TrackerTheorems.VCG.RdAsgCmp

/-!
# `main`'s output loops, canonio.c:82-87 (WP5, T2)

    for (i = 0; i < (size_t)n; ++i)
        for (k = 0; k < 4; ++k)
            if (!putbyte((unsigned long)((unsigned)lab[i] >> (8 * k)))) return 1;
    for (i = 0; i < (size_t)n * m; ++i)
        for (k = 0; k < 8; ++k)
            if (!putbyte(h[i] >> (8 * k))) return 1;

* `put_ite`: `if (!putbyte(arg)) t;` over the frame, from the pin's
  `OpReach.vcg_nest` and `reach_vcg_iteOp`, with `putbyte` of `PutbyteSpec`
  (MainTail's internal premise, until T1): the call appends one `putchar` call
  and return (`putEvs`) and keeps every block (`KeepsOn … []`); `t` runs exactly
  when `putchar` returned `EOF`.
* `callOK_put`: the checks of the call `putbyte(…)` from `main` (unit 5), from
  the link (`NautyLink`) and `putbyte`'s function block.
* `PutsOK so bs evs`: `evs` are the events of successful `putchar` calls
  writing the bytes `bs`, in order.
* `labInner`/`labOuter`/`labLoop` (canonio.c:82-84) and
  `hInner`/`hOuter`/`hLoop` (canonio.c:85-87): from the loop's entry, every
  run either reaches `return 1;` (`hret`, any continuation, with the frame, `R`,
  and the trace a `PutFail`: successful calls, then one returning `EOF`, the
  bytes a prefix of the loop's), or leaves the loop
  with the trace extended by `PutsOK so (labPre fc n)` (`lab`'s cells
  `fc`, four bytes each, `ubyte32`) or `PutsOK so (wPre fw len)` (`h`'s words
  `fw`, eight bytes each, little-endian), the frame and the cells kept, and
  any predicate `R` of the memory kept by changes outside `i`'s and `k`'s slots
  (to a `MemOK` memory).

The frame is `FrB true` with no tracked blocks: `putbyte` changes no block
(`ChangesOnly m M []`), so the cells read stay those of the memory at hand
(`intsAt_of_eq`). The slots `i`, `k`, `lab`/`h`, `n` (and `m`) are given by
their lookups; that `putbyte`'s function block is no slot's block (`hbkP`,
`hbiP`) and the cells' block is neither counter's (`hbk`, `hbi`) are the
caller's.
-/

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs.Spec LvccNautyProofs.Top
namespace LvccNautyProofs.Top.MainOut
c_body mainB := (fb uCanonio "main").body

noncomputable abbrev putFty : FunType := .mk mainB.ty1 [mainB.ty4] false true

theorem callOK_put {L : Linked} (NL : NautyLink L) {A : Act} (hAu : A.unit = uCanonio) {m : Mem} (hok : MemOK m)
    (hfn : FnBlock m (NL.blk uCanonio "putbyte") uCanonio "putbyte") {bv : Nat} (hbv : bv < 2 ^ 64)
    {es : Array Ast.Expr} (hes : es.toList.map (·.ty.ty) = [mainB.ty4.ty]) :
    CallOK L A uCanonio "putbyte" (fd uCanonio "putbyte") (fb uCanonio "putbyte") putFty (NL.blk uCanonio "putbyte") es
      [.int bv] m := by
  have hT := NL.target
  have h5 : L.units[uCanonio]? = some TrackerTheorems.NautyCanonIO.canonio := NL.units _ _ rfl
  have h5n : L.units[5]? = some TrackerTheorems.NautyCanonIO.canonio := h5
  have hu5 : uCanonio = 5 := rfl
  have e5 : L.enumInt 5 = enumKind TrackerTheorems.NautyCanonIO.canonio.enums :=
    funext fun e => by simp [Linked.enumInt, Linked.enums, h5n]
  refine ⟨⟨NL.defn _ _ _ rfl (by decide +kernel), by decide +kernel, ?_, by decide +kernel, ?_,
      NL.noreturn uCanonio _ "putbyte" rfl (by decide +kernel) (by decide)⟩, ?_, ?_, hok, hfn, ?_⟩
  · refine Linked.compatTy_none ?_
    rw [hAu, hu5]
    simp only [Linked.enumRel, Linked.enums, h5n, e5]
    decide +kernel
  · rw [hu5]; simp only [Linked.comps, Linked.enums, hT, h5n]
    decide +kernel
  · rw [hT]
    refine .int (IntParam.x86 (n := 8) (sg := false) rfl rfl rfl (by decide)) ?_ .nil
    simp only [Fits]; exact ⟨by omega, by omega⟩
  · show ArgsOK _ _ _ _ (es.toList.map (·.ty.ty)) _ _
    rw [hes]
    refine .cons (.inl (Linked.compatTy_none ?_)) ?_
    · rw [hAu, hu5]; simp only [Linked.enumRel, Linked.enums, h5n, e5]; decide +kernel
    · exact .nil
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv; simp [Passable, Val.Indet]


/-- `(unsigned long)((unsigned)lab[i] >> (8 * k))`, canonio.c:84. -/
noncomputable abbrev labArg (p : Nat → SrcPos) : Ast.Expr :=
  .mk (.conv .cast
    (.mk (.arith .shr (.unsigned 32)
      (.mk (.conv .cast
        (.mk (.conv .lvalue
          (.mk (.deref
            (.mk (.ptrAdd
              (.mk (.conv .lvalue (.mk (.var (.local "lab")) mainB.ty12 .lvalue (p 246)) false false []) mainB.ty12 .rvalue (p 247))
              (.mk (.conv .lvalue (.mk (.var (.local "i")) mainB.ty6 .lvalue (p 248)) false false []) mainB.ty6 .rvalue (p 249))
              4 false) mainB.ty12 .rvalue (p 250)) true) mainB.ty1 .lvalue (p 251))
          false false []) mainB.ty1 .rvalue (p 252))
        true false []) mainB.ty22 .rvalue (p 253))
      (.mk (.arith .mul (.signed 32) (.mk (.intConst 8) mainB.ty1 .rvalue (p 254))
        (.mk (.conv .lvalue (.mk (.var (.local "k")) mainB.ty1 .lvalue (p 255)) false false []) mainB.ty1 .rvalue (p 256))
        false) mainB.ty1 .rvalue (p 257))
      false) mainB.ty22 .rvalue (p 258))
    true false []) mainB.ty4 .rvalue (p 259)

/-- `putbyte`, decayed (canonio.c:84, :87). -/
noncomputable abbrev putFn (l₁ l₂ : SrcPos) : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global "putbyte" none)) mainB.ty20 .lvalue l₁) false false []) mainB.ty21 .rvalue l₂

theorem labArg_eq (p : Nat → SrcPos) :
    mainB.L84_2 p = .ite (.mk (.logNot (callGE (putFn (p 244) (p 245)) #[labArg p] putFty false mainB.ty1 .rvalue (p 260)))
      mainB.ty1 .rvalue (p 261)) (mainB.L84 p) .null := rfl


section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {m₀' M : Mem} {A : Act} {S : List Scope} {k : Cont} {stk : List Frame} {log : List Event}

/-- The two events of a `putchar(c)` call returning `rv` with `ops`. -/
abbrev putEvs (c : BitVec 32) (sp : Nat) (rv : BitVec 32) (ops : List EnvOp) : List Event :=
  [.extCall "putchar" [.mk 32 c] sp, .extRet (some (.mk 32 rv)) ops]

theorem put_ite (so : Nat) (hPS : PutbyteSpec L E I W so)
    {fe arg : Ast.Expr} {fty : FunType} {gen : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos}
    {ty : QualType} {cat : ValueCat} {l : SrcPos} {bg : BlockId} {t : Stmt}
    (hF : FrB true L m₀' A S M) (hfs : FnG ⟨L, A⟩ M bg fe (.src fe)) {bv : Nat}
    (hv : argVals ⟨L, A⟩ M [arg] = some [.int bv])
    (hk : CallOK L A uCanonio "putbyte" (fd uCanonio "putbyte") (fb uCanonio "putbyte") fty bg #[arg] [.int bv] M)
    (hbv : bv < 2 ^ 64) (hstk : Internal stk) (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀'.next)
    (hI : I (.stmt (.ite (.mk (.logNot (callGE fe #[arg] fty gen tyg catg lg)) ty cat l) t .null) k A stk M, log))
    (hok : ∀ sp rv ops M' cs, PutcharSRes so (putArg bv) rv ops → rv.toInt ≠ -1 → KeepsOn M M' [] cs →
      FrB true L (overlay m₀' M' [] cs) A (forget S []) M' →
      I (.stmt .null k A stk M', log ++ putEvs (putArg bv) sp rv ops) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log ++ putEvs (putArg bv) sp rv ops))
    (hbad : ∀ sp rv ops M' cs, PutcharSRes so (putArg bv) rv ops → rv.toInt = -1 → KeepsOn M M' [] cs →
      FrB true L (overlay m₀' M' [] cs) A (forget S []) M' →
      I (.stmt t k A stk M', log ++ putEvs (putArg bv) sp rv ops) →
      Reach (openLTS L E) I W Q (.stmt t k A stk M', log ++ putEvs (putArg bv) sp rv ops)) :
    Reach (openLTS L E) I W Q
      (.stmt (.ite (.mk (.logNot (callGE fe #[arg] fty gen tyg catg lg)) ty cat l) t .null) k A stk M, log) := by
  unfold PutbyteSpec at hPS
  have hO := OpReach.vcg_nest (Q := Q) (log₀ := log) hIK (e := .mk (.logNot (callGE fe #[arg] fty gen tyg catg lg)) ty cat l)
    (.logNot .here) (.logNot .here) rfl (CallRun.pure hfs hv)
    (fun M₁ h => h ▸ hF) hPS (fun M₁ h => h ▸ hk) hK (fun M₁ _ => ⟨bv, hbv, rfl⟩)
    (fun M₁ w log' M hr hpo => by
      obtain ⟨b, hb, sp, rv, ops, -, -, rfl, -⟩ := hpo; exact .int _)
    (fun _ _ => .logNot .here) (fun _ _ _ _ _ _ => .logNot .here)
    (fun M₁ w log' M hr hpo => by
      obtain ⟨b, hb, sp, rv, ops, -, -, rfl, -⟩ := hpo; exact ⟨_, _, .logNot .here⟩)
    (fun M₁ w log' M v M' hr hpo hv' => by
      cases hv' with
      | logNot _ => exact ⟨_, rfl⟩)
    [] (fun M₁ w log' M hr hpo => by
      cases hr
      obtain ⟨b, hb, sp, rv, ops, -, -, -, cs, hc⟩ := hpo
      exact ⟨cs, LvccNautyProofs.Spec.keepsOn_of_callFrame hc⟩)
  refine reach_vcg_iteOp hIK hstk hO ⟨rfl, rfl⟩ ?_ hI ?_ ?_
  · rintro z ps M' log' ⟨rfl, M₁, w, cs, hr, -, -, hF', -⟩
    exact PendsFr.nil hF' hK
  · rintro z ps M' log' M₁' ⟨rfl, M₁, w, cs, hr, hpo, hC, hF', hnv⟩ hpf hz hI'
    cases hr
    cases PendsFired.nil_eq hpf
    obtain ⟨b, hb, sp, rv, ops, hlog, hres, rfl, -⟩ := hpo
    cases hb
    subst hlog
    cases hnv with
    | logNot hv'' =>
      cases hv''
      have hrv : rv.toInt = -1 := by
        by_cases hne : rv.toInt = -1
        · exact hne
        · simp [hne] at hz
      exact hbad sp rv ops _ cs hres hrv hC hF' hI'
  · rintro z ps M' log' M₁' ⟨rfl, M₁, w, cs, hr, hpo, hC, hF', hnv⟩ hpf hz hI'
    cases hr
    cases PendsFired.nil_eq hpf
    obtain ⟨b, hb, sp, rv, ops, hlog, hres, rfl, -⟩ := hpo
    cases hb
    subst hlog
    cases hnv with
    | logNot hv'' =>
      cases hv''
      have hrv : rv.toInt ≠ -1 := by
        intro he; simp [he] at hz
      exact hok sp rv ops _ cs hres hrv hC hF' hI'

end

theorem forgetSlot_nil (s : Slot) : forgetSlot [] s = s := by
  simp [forgetSlot]

theorem forget_nil (S : List Scope) : forget S [] = S := by
  unfold forget
  have : (forgetSlot []) = id := funext forgetSlot_nil
  simp only [this, List.map_id]
  exact List.map_id'' (fun _ => rfl) S

/-- **The events of successful `putchar` calls** writing the bytes `bs`, in order. -/
inductive PutsOK (so : Nat) : List Nat → List Event → Prop
  | nil : PutsOK so [] []
  | snoc {bs evs b sp rv ops} : PutsOK so bs evs → PutcharSRes so (putArg b) rv ops → rv.toInt ≠ -1 →
      PutsOK so (bs ++ [b]) (evs ++ putEvs (putArg b) sp rv ops)


theorem PutsOK.app {so : Nat} {bs₁ evs₁ : _} (h₁ : PutsOK so bs₁ evs₁) :
    ∀ {bs₂ evs₂}, PutsOK so bs₂ evs₂ → PutsOK so (bs₁ ++ bs₂) (evs₁ ++ evs₂)
  | _, _, .nil => by simpa using h₁
  | _, _, .snoc h hr hn => by
    rw [← List.append_assoc, ← List.append_assoc]; exact .snoc (PutsOK.app h₁ h) hr hn

/-- **A failed `putchar`** after `log₀`: successful calls writing `bs`, then one
writing `b` that returned `EOF`, `bs ++ [b]` a prefix of the bytes `full`. -/
def PutFail (so : Nat) (log₀ : List Event) (full : List Nat) (lg : List Event) : Prop :=
  ∃ bs evs b sp rv ops, lg = log₀ ++ evs ++ putEvs (putArg b) sp rv ops ∧ PutsOK so bs evs ∧
    PutcharSRes so (putArg b) rv ops ∧ rv.toInt = -1 ∧ bs ++ [b] <+: full

theorem PutFail.lift {so : Nat} {log₀ evs lg : List Event} {pre full : List Nat} (hp : PutsOK so pre evs)
    (h : PutFail so (log₀ ++ evs) full lg) : PutFail so log₀ (pre ++ full) lg := by
  obtain ⟨bs, evs', b, sp, rv, ops, rfl, hP, hr, hn, hpre⟩ := h
  exact ⟨pre ++ bs, evs ++ evs', b, sp, rv, ops, by simp, hp.app hP, hr, hn, by
    rw [List.append_assoc]; exact (List.prefix_append_right_inj pre).2 hpre⟩

theorem PutFail.mono {so : Nat} {log₀ lg : List Event} {full full' : List Nat} (h : PutFail so log₀ full lg)
    (hf : full <+: full') : PutFail so log₀ full' lg := by
  obtain ⟨bs, evs, b, sp, rv, ops, h1, h2, h3, h4, h5⟩ := h
  exact ⟨bs, evs, b, sp, rv, ops, h1, h2, h3, h4, h5.trans hf⟩

/-- **The bytes of `lab[i]`, `k` of them** (canonio.c:83-84). -/
abbrev labBytes (v : Int) (j : Nat) : List Nat := (List.range j).map (ubyte32 v)

/-- The bytes of `lab[0..i)`. -/
abbrev labPre (fc : Nat → Int) (i : Nat) : List Nat := (List.range i).flatMap fun x => labBytes (fc x) 4

theorem rangeMap_prefix {α : Type} (f : Nat → α) {j w : Nat} (h : j < w) :
    (List.range j).map f ++ [f j] <+: (List.range w).map f := by
  have e : (List.range j).map f ++ [f j] = (List.range (j + 1)).map f := by simp [List.range_succ]
  rw [e]
  have : List.range (j + 1) = (List.range w).take (j + 1) := by rw [List.take_range]; congr 1; omega
  rw [this]
  exact (List.take_prefix _ _).map f

theorem flatMap_range_prefix {α : Type} (f : Nat → List α) {i n : Nat} (h : i < n) :
    (List.range i).flatMap f ++ f i <+: (List.range n).flatMap f := by
  have e : (List.range i).flatMap f ++ f i = (List.range (i + 1)).flatMap f := by
    simp [List.range_succ, List.flatMap_append]
  rw [e]
  have : List.range (i + 1) = (List.range n).take (i + 1) := by rw [List.take_range]; congr 1; omega
  rw [this]
  obtain ⟨t, ht⟩ := List.take_prefix (i + 1) (List.range n)
  have h2 := congrArg (List.flatMap f) ht
  rw [List.flatMap_append] at h2
  exact ⟨_, h2⟩

section
variable {L : Linked} (NL : NautyLink L) {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {stk : List Frame}


theorem intsAt_of_eq {m m' : Mem} (hok : MemOK m') {b : BlockId} {off n : Nat} {sg : Bool} {len : Nat}
    {f : Nat → Int} (h : IntsAt m b off n sg len f) (he : m'.blocks b = m.blocks b) : IntsAt m' b off n sg len f := by
  obtain ⟨hlt, ⟨blk, hb, hr⟩, hc⟩ := h
  refine ⟨Nat.lt_of_not_le fun hle => ?_, ⟨blk, he.trans hb, hr⟩, fun i hi => by rw [cellValAt_eqB he]; exact hc i hi⟩
  have := hok.fresh b hle
  rw [he, hb] at this; cases this

theorem fnBlock_of_eq {m m' : Mem} {b : BlockId} {u : Nat} {s : String} (h : FnBlock m b u s)
    (he : m'.blocks b = m.blocks b) : FnBlock m' b u s := by
  obtain ⟨blk, hb, h2⟩ := h; exact ⟨blk, he.trans hb, h2⟩

theorem labArg_val (hT : L.target = Target.x86_64_linux) {m₀ M : Mem} {A : Act} {S : List Scope}
    (hF : FrB true L m₀ A S M) {bl bi bk bL : BlockId} {i k n : Nat} {fc : Nat → Int}
    (hli : look S "i" = some ⟨"i", bi, .int 8 false 8, .int i⟩)
    (hlk : look S "k" = some ⟨"k", bk, .int 4 true 4, .int k⟩)
    (hll : look S "lab" = some ⟨"lab", bL, .ptr, .ptr (.blk bl 0 .whole)⟩)
    (hA : IntsAt M bl 0 4 true n fc) (hi : i < n) (hk : k < 4) (h0 : 0 ≤ fc i) (h1 : fc i < 2 ^ 31)
    (p : Nat → SrcPos) :
    pureVal ⟨L, A⟩ M (labArg p) = some ((((fc i).toNat >>> (8 * (k : Int)).toNat : Nat)) : Int) := by
  c_val <;> exact Int.ofNat_le.mpr (Nat.zero_le _)

/-- **The slots but `i`'s and `k`'s as at the loops' entry**: every lookup in `S₀`
of another name is one in `S`. -/
def Agree (S₀ S : List Scope) : Prop := ∀ x s, x ≠ "i" → x ≠ "k" → look S₀ x = some s → look S x = some s

theorem Agree.refl {S : List Scope} : Agree S S := fun _ _ _ _ h => h

theorem Agree.upd {S₀ S : List Scope} {y : String} {v : SV} (hy : y = "i" ∨ y = "k") (h : Agree S₀ S) :
    Agree S₀ (upd S y v) := fun x s h1 h2 hl =>
  look_upd_ne (by rcases hy with rfl | rfl <;> exact fun e => by simp_all) (h x s h1 h2 hl)

/-- The facts at pass `j` of canonio.c:83's loop. -/
def LabInv (so : Nat) (R : Mem → Prop) (S₀ : List Scope) (bk bi bL bl bn : BlockId) (i n : Nat) (fc : Nat → Int) (log₀ : List Event)
    (j : Nat) (A' : Act) (M : Mem) (lg : List Event) : Prop :=
  j ≤ 4 ∧ ∃ m₀' S, FrB true L m₀' A' S M ∧ (∀ b, K b → b < m₀'.next) ∧
    look S "k" = some ⟨"k", bk, .int 4 true 4, .int j⟩ ∧ look S "i" = some ⟨"i", bi, .int 8 false 8, .int i⟩ ∧
    look S "lab" = some ⟨"lab", bL, .ptr, .ptr (.blk bl 0 .whole)⟩ ∧
    look S "n" = some ⟨"n", bn, .int 8 true 8, .int n⟩ ∧ IntsAt M bl 0 4 true n fc ∧
    FnBlock M (NL.blk uCanonio "putbyte") uCanonio "putbyte" ∧ R M ∧ Agree S₀ S ∧
    ∃ evs, lg = log₀ ++ evs ∧ PutsOK so (labBytes (fc i) j) evs

theorem L83_2_eq (p : Nat → SrcPos) : ∃ c st, mainB.L83_2 p = .for (some c) (some st) (mainB.L84_2 p) .expr :=
  ⟨_, _, rfl⟩

set_option maxHeartbeats 4000000 in
/-- **canonio.c:83-84**, `for (k = 0; k < 4; ++k) if (!putbyte(…)) return 1;`, from pass `j`. -/
theorem labInner (so : Nat) (hPS : PutbyteSpec L E I W so) (hIK : VCG.IKeep I K) (hstk : Internal stk)
    (p : Nat → SrcPos) {R : Mem → Prop} {S₀ : List Scope} {bk bi bL bl bn : BlockId} {i n : Nat} {fc : Nat → Int} {log₀ : List Event}
    {A : Act} (hAu : A.unit = uCanonio) {kk : Cont}
    (hR : ∀ M M', R M → MemOK M' → (∀ b, b < M.next → b ∉ [bk] → M'.blocks b = M.blocks b) → R M')
    (hi : i < n) (h0 : 0 ≤ fc i) (h1 : fc i < 2 ^ 31) (hbk : bk ≠ bl) (hbkP : NL.blk uCanonio "putbyte" ≠ bk)
    (hret : ∀ k' M lg, (∃ m₀ S, FrB true L m₀ A S M ∧ ∀ b, K b → b < m₀.next) → R M → PutFail so log₀ (labBytes (fc i) 4) lg →
      I (.stmt (mainB.L84 p) k' A stk M, lg) → Reach (openLTS L E) I W Q (.stmt (mainB.L84 p) k' A stk M, lg))
    (hexit : ∀ M lg, LabInv NL (K := K) so R S₀ bk bi bL bl bn i n fc log₀ 4 A M lg → I (.stmt .null kk A stk M, lg) →
      Reach (openLTS L E) I W Q (.stmt .null kk A stk M, lg))
    (j : Nat) (M : Mem) (lg : List Event) (hInv : LabInv NL (K := K) so R S₀ bk bi bL bl bn i n fc log₀ j A M lg)
    (hI : I (.stmt (mainB.L83_2 p) kk A stk M, lg)) :
    Reach (openLTS L E) I W Q (.stmt (mainB.L83_2 p) kk A stk M, lg) := by
  refine reach_vcg_loopT (fun j A' M lg => A' = A ∧ LabInv NL (K := K) so R S₀ bk bi bL bl bn i n fc log₀ j A' M lg)
    (fun j => 4 - j) ?_ j A M ⟨rfl, hInv⟩ hI
  rintro j A' M lg ⟨hA', hj4, m₀', S, hF, hK, hlk, hli, hll, hln, hA, hfn, hRM, hAg, evs, rfl, hP⟩ hI ih
  subst A'
  have hT := NL.target
  unfold mainB.L83_2 at hI ⊢
  have hv : condVal ⟨L, A⟩ M (.mk
        (.cmp .lt (.signed 32)
          (.mk (.conv .lvalue (.mk (.var (.local "k")) mainB.ty1 .lvalue (p 238)) false false []) mainB.ty1 .rvalue (p 239))
          (.mk (.intConst 4) mainB.ty1 .rvalue (p 240)) false) mainB.ty1 .rvalue (p 241)) =
        some (if cmpNum .lt (j : Int) 4 then 1 else 0) := condVal_of_pureVal (by c_val)
  refine reach_forC hIK hv hI ?_ ?_
  · -- a pass: `j < 4`
    intro M₁ hob hx hI₁
    have hj : j < 4 := by
      by_cases h : (j : Int) < 4
      · omega
      · simp [cmpNum, h] at hx
    obtain ⟨cs, hF₁⟩ := hF.observed hob
    obtain ⟨cs', rfl, -⟩ := hob
    rw [labArg_eq] at hI₁ ⊢
    clear hF hI hv
    have hA₁ : IntsAt (addCons M cs') bl 0 4 true n fc := hA.of_blocks (Nat.le_refl _) rfl
    clear hA
    have hfn₁ : FnBlock (addCons M cs') (NL.blk uCanonio "putbyte") uCanonio "putbyte" := hfn
    have hpv : pureVal ⟨L, A⟩ (addCons M cs') (labArg p) =
        some ((((fc i).toNat >>> (8 * (j : Int)).toNat : Nat)) : Int) :=
      labArg_val hT hF₁ hli hlk hll hA₁ hi hj h0 h1 p
    have hav : argVals ⟨L, A⟩ (addCons M cs') [labArg p] = some [.int (((fc i).toNat >>> (8 * (j : Int)).toNat : Nat))] := by
      simp only [argVals, argVal_of_pureVal hpv]
    have hrb : refBlock ⟨L, A⟩ (.global "putbyte" none) = some (NL.blk uCanonio "putbyte") := by
      simp only [refBlock]; rw [hAu]; exact NL.resolves _ _ _ rfl (.inl (by decide +kernel))
    have hbv : ((fc i).toNat >>> (8 * (j : Int)).toNat) < 2 ^ 64 := by
      have : (fc i).toNat < 2 ^ 31 := by omega
      exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (by omega)
    refine put_ite so hPS hF₁ (FnG.src_var hrb) hav
      (callOK_put NL hAu hF₁.base.ok hfn₁ hbv rfl) hbv hstk hIK (by simpa using hK) hI₁ ?_ ?_
    · intro sp rv ops M' cs₂ hres hrv hC hF' hI₂
      rw [forget_nil] at hF'
      have hlo : LayOK L A mainB.ty1 (.int 4 true 4) := ⟨rfl, by rw [hT]; rfl⟩
      have hj31 : ((j + 1 : Nat) : Int) < 2 ^ 31 := by omega
      refine reach_vcg_nullForInc (pre := true) (inc := true) hIK hF' hlk rfl rfl hlo (kl := .int) rfl (kc := .int) rfl
        (sg' := true) (w := 32) rfl (by c_val) (by c_val) (by c_val) (v' := ((j + 1 : Nat) : Int)) (by c_val)
        (by simpa using hK) hI₂ ?_
      intro M₃ hF₃ hKO hI₃
      have hok' := hF'.base.ok
      have hok₃ := hF₃.base.ok
      have hbl : bl < (addCons M cs').next := hA₁.lt
      have hbP : NL.blk uCanonio "putbyte" < (addCons M cs').next := by
        obtain ⟨blk, hb, -⟩ := hfn₁
        exact Nat.lt_of_not_le fun hle => by have h2 := hF₁.base.ok.fresh _ hle; simp_all
      have e1 : ∀ b, b < (addCons M cs').next → M'.blocks b = (addCons M cs').blocks b := fun b hb =>
        hC.old b hb (by simp)
      have e2 : ∀ b, b < M'.next → b ∉ [bk] → M₃.blocks b = M'.blocks b := hKO.blocks
      have hnx : (addCons M cs').next ≤ M'.next := hC.next_le
      have ebl : M₃.blocks bl = (addCons M cs').blocks bl :=
        (e2 bl (Nat.lt_of_lt_of_le hbl hnx) (by simpa using hbk.symm)).trans (e1 bl hbl)
      have ebP : M₃.blocks (NL.blk uCanonio "putbyte") = (addCons M cs').blocks (NL.blk uCanonio "putbyte") :=
        (e2 _ (Nat.lt_of_lt_of_le hbP hnx) (by simpa using hbkP)).trans (e1 _ hbP)
      have hR₃ : R M₃ := by
        refine hR _ _ (hR _ _ (hR _ _ hRM hF₁.base.ok fun _ _ _ => rfl) hok' fun b hb _ => e1 b hb) hok₃ e2
      have hput : putArg ((fc i).toNat >>> (8 * (j : Int)).toNat) = putArg (ubyte32 (fc i) j) := by
        have e8 : (8 * (j : Int)).toNat = 8 * j := by omega
        have em : (fc i % 2 ^ 32).toNat = (fc i).toNat := by rw [Int.emod_eq_of_lt h0 (by omega)]
        simp only [putArg, ubyte32, e8, em, Nat.mod_mod]
      have hlab : labBytes (fc i) (j + 1) = labBytes (fc i) j ++ [ubyte32 (fc i) j] := by
        simp [labBytes, List.range_succ]
      rw [hput] at hres hI₃ ⊢
      exact ih (j + 1) A M₃ _ ⟨rfl, by omega, _, _, hF₃, by simpa using hK, look_upd_self hlk,
        look_upd_ne (by decide) hli, look_upd_ne (by decide) hll, look_upd_ne (by decide) hln, intsAt_of_eq hok₃ hA₁ ebl, fnBlock_of_eq hfn₁ ebP,
        hR₃, hAg.upd (.inr rfl), evs ++ putEvs (putArg (ubyte32 (fc i) j)) sp rv ops, List.append_assoc _ _ _,
        hlab ▸ PutsOK.snoc hP hres hrv⟩ (by omega) hI₃
    · intro sp rv ops M' cs₂ hres hrv hC hF' hI₂
      rw [forget_nil] at hF'
      have hR' : R M' := hR _ _ (hR _ _ hRM hF₁.base.ok fun _ _ _ => rfl) hF'.base.ok fun b hb _ => hC.old b hb (by simp)
      have hput : putArg ((fc i).toNat >>> (8 * (j : Int)).toNat) = putArg (ubyte32 (fc i) j) := by
        have e8 : (8 * (j : Int)).toNat = 8 * j := by omega
        have em : (fc i % 2 ^ 32).toNat = (fc i).toNat := by rw [Int.emod_eq_of_lt h0 (by omega)]
        simp only [putArg, ubyte32, e8, em, Nat.mod_mod]
      rw [hput] at hres hI₂ ⊢
      exact hret _ _ _ ⟨_, _, hF', by simpa using hK⟩ hR'
        ⟨labBytes (fc i) j, evs, ubyte32 (fc i) j, sp, rv, ops, rfl, hP, hres, hrv, rangeMap_prefix _ hj⟩ hI₂
  · -- the exit: `j = 4`
    intro M₁ hob hx hI₁
    have hj : j = 4 := by
      by_cases h : (j : Int) < 4
      · simp [cmpNum, h] at hx
      · omega
    subst hj
    obtain ⟨cs, hF₁⟩ := hF.observed hob
    obtain ⟨cs', rfl, -⟩ := hob
    exact hexit _ _ ⟨Nat.le_refl _, _, S, hF₁, by simpa using hK, hlk, hli, hll, hln, hA.of_blocks (Nat.le_refl _) rfl, hfn,
      hR _ _ hRM hF₁.base.ok (fun _ _ _ => rfl), hAg, evs, rfl, hP⟩ hI₁

end


section
variable {L : Linked} (NL : NautyLink L) {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {stk : List Frame}

/-- The facts at pass `i` of canonio.c:82's loop. -/
def LabOInv (so : Nat) (R : Mem → Prop) (S₀ : List Scope) (bk bi bL bl bn : BlockId) (n : Nat) (fc : Nat → Int) (log₀ : List Event)
    (i : Nat) (A' : Act) (M : Mem) (lg : List Event) : Prop :=
  i ≤ n ∧ ∃ m₀' S, FrB true L m₀' A' S M ∧ (∀ b, K b → b < m₀'.next) ∧
    (∃ v, look S "k" = some ⟨"k", bk, .int 4 true 4, v⟩) ∧ look S "i" = some ⟨"i", bi, .int 8 false 8, .int i⟩ ∧
    look S "lab" = some ⟨"lab", bL, .ptr, .ptr (.blk bl 0 .whole)⟩ ∧
    look S "n" = some ⟨"n", bn, .int 8 true 8, .int n⟩ ∧ IntsAt M bl 0 4 true n fc ∧
    FnBlock M (NL.blk uCanonio "putbyte") uCanonio "putbyte" ∧ R M ∧ Agree S₀ S ∧
    ∃ evs, lg = log₀ ++ evs ∧ PutsOK so (labPre fc i) evs

set_option maxHeartbeats 4000000 in
/-- **canonio.c:82-84**, the loop over `lab`, from pass `i`. -/
theorem labOuter (so : Nat) (hPS : PutbyteSpec L E I W so) (hIK : VCG.IKeep I K) (hstk : Internal stk)
    (p : Nat → SrcPos) {R : Mem → Prop} {S₀ : List Scope} {bk bi bL bl bn : BlockId} {n : Nat} {fc : Nat → Int} {log₀ : List Event}
    {A : Act} (hAu : A.unit = uCanonio) {kk : Cont}
    (hR : ∀ M M', R M → MemOK M' → (∀ b, b < M.next → b ∉ [bk, bi] → M'.blocks b = M.blocks b) → R M')
    (hn : n < 2 ^ 31) (hfc : ∀ x, x < n → 0 ≤ fc x ∧ fc x < 2 ^ 31) (hbk : bk ≠ bl) (hbi : bi ≠ bl)
    (hbkP : NL.blk uCanonio "putbyte" ≠ bk) (hbiP : NL.blk uCanonio "putbyte" ≠ bi)
    (hret : ∀ k' M lg, (∃ m₀ S, FrB true L m₀ A S M ∧ ∀ b, K b → b < m₀.next) → R M → PutFail so log₀ (labPre fc n) lg →
      I (.stmt (mainB.L84 p) k' A stk M, lg) → Reach (openLTS L E) I W Q (.stmt (mainB.L84 p) k' A stk M, lg))
    (hexit : ∀ M lg, LabOInv NL (K := K) so R S₀ bk bi bL bl bn n fc log₀ n A M lg → I (.stmt .null kk A stk M, lg) →
      Reach (openLTS L E) I W Q (.stmt .null kk A stk M, lg))
    (i : Nat) (M : Mem) (lg : List Event) (hInv : LabOInv NL (K := K) so R S₀ bk bi bL bl bn n fc log₀ i A M lg)
    (hI : I (.stmt (mainB.L82_2 p) kk A stk M, lg)) :
    Reach (openLTS L E) I W Q (.stmt (mainB.L82_2 p) kk A stk M, lg) := by
  refine reach_vcg_loopT (fun i A' M lg => A' = A ∧ LabOInv NL (K := K) so R S₀ bk bi bL bl bn n fc log₀ i A' M lg)
    (fun i => n - i) ?_ i A M ⟨rfl, hInv⟩ hI
  rintro i A' M lg ⟨hA', hin, m₀', S, hF, hK, ⟨kv, hlk⟩, hli, hll, hln, hA, hfn, hRM, hAg, evs, rfl, hP⟩ hI ih
  subst A'
  have hT := NL.target
  unfold mainB.L82_2 at hI ⊢
  have hv : condVal ⟨L, A⟩ M (.mk
        (.cmp .lt (.unsigned 64)
          (.mk (.conv .lvalue (.mk (.var (.local "i")) mainB.ty6 .lvalue (p 227)) false false []) mainB.ty6 .rvalue (p 228))
          (.mk (.conv .cast (.mk (.conv .lvalue (.mk (.var (.local "n")) mainB.ty0 .lvalue (p 229)) false false [])
            mainB.ty0 .rvalue (p 230)) true false []) mainB.ty6 .rvalue (p 231)) false) mainB.ty1 .rvalue (p 232)) =
        some (if cmpNum .lt (i : Int) n then 1 else 0) := condVal_of_pureVal (by c_val)
  refine reach_forC hIK hv hI ?_ ?_
  · intro M₁ hob hx hI₁
    have hi : i < n := by
      by_cases h : (i : Int) < n
      · omega
      · simp [cmpNum, h] at hx
    obtain ⟨h0, h1⟩ := hfc i hi
    obtain ⟨cs, hF₁⟩ := hF.observed hob
    obtain ⟨cs', rfl, -⟩ := hob
    have hA₁ : IntsAt (addCons M cs') bl 0 4 true n fc := hA.of_blocks (Nat.le_refl _) rfl
    have hK₁ : ∀ b, K b → b < (addCons m₀' cs).next := by simpa using hK
    clear hF hI hv
    unfold mainB.L83_3 at hI₁ ⊢
    refine reach_block_nil hIK hI₁ fun hI₂ => ?_
    refine reach_nullSeq hIK hI₂ fun hI₃ => ?_
    unfold mainB.L83 at hI₃ ⊢
    have hlo : LayOK L A mainB.ty1 (.int 4 true 4) := ⟨rfl, by rw [hT]; rfl⟩
    refine reach_vcg_assign hIK hF₁ hlk rfl hlo (v := 0) (by c_val) (v' := 0) (by c_val) hK₁ hI₃ ?_
    intro M₂ hF₂ hKO₂ hI₄
    refine reach_nullSeq hIK hI₄ fun hI₅ => ?_
    have ebl₂ : M₂.blocks bl = (addCons M cs').blocks bl := hKO₂.blocks bl hA₁.lt (by simpa using hbk.symm)
    have hbP : NL.blk uCanonio "putbyte" < (addCons M cs').next := by
      obtain ⟨blk, hb, -⟩ := hfn
      exact Nat.lt_of_not_le fun hle => by have h2 := hF₁.base.ok.fresh _ hle; simp_all
    have ebP₂ : M₂.blocks (NL.blk uCanonio "putbyte") = (addCons M cs').blocks (NL.blk uCanonio "putbyte") :=
      hKO₂.blocks _ hbP (by simpa using hbkP)
    refine labInner NL so hPS hIK hstk p (R := fun M => R M) (bk := bk) (bi := bi) (bL := bL) (bl := bl) (bn := bn)
      (i := i) (n := n) (fc := fc) (log₀ := log₀ ++ evs) hAu
      (fun M M' h hok he => hR M M' h hok fun b hb hn => he b hb (by simp_all)) hi h0 h1 hbk hbkP
      (fun k' M lg hF hR' hpf => hret k' M lg hF hR' ((hpf.lift hP).mono (flatMap_range_prefix _ hi))) ?_ 0 M₂ _
      ⟨Nat.zero_le _, _, _, hF₂, hK₁, look_upd_self hlk, look_upd_ne (by decide) hli, look_upd_ne (by decide) hll,
        look_upd_ne (by decide) hln, intsAt_of_eq hF₂.base.ok hA₁ ebl₂, fnBlock_of_eq hfn ebP₂,
        hR _ _ (hR _ _ hRM hF₁.base.ok fun _ _ _ => rfl) hF₂.base.ok fun b hb hn => hKO₂.blocks b hb (by simp_all), hAg.upd (.inr rfl), [], by simp, .nil⟩ hI₅
    rintro M₃ lg₃ ⟨-, m₀'', S', hF₃, hK₃, hlk₃, hli₃, hll₃, hln₃, hA₃, hfn₃, hR₃, hAg₃, evs₂, rfl, hP₂⟩ hI₆
    refine reach_nullSeqEnd hIK hI₆ fun hI₇ => reach_nullEnd hIK hI₇ fun hI₈ => ?_
    have hlo8 : LayOK L A mainB.ty6 (.int 8 false 8) := ⟨rfl, by rw [hT]; rfl⟩
    have hi64 : ((i + 1 : Nat) : Int) < 2 ^ 64 := by omega
    refine reach_vcg_nullForInc (pre := true) (inc := true) hIK hF₃ hli₃ rfl rfl hlo8 (kl := .ulong) rfl (kc := .ulong) rfl
      (sg' := false) (w := 64) rfl (by c_val) (by c_val) (by c_val) (v' := ((i + 1 : Nat) : Int)) (by c_val)
      hK₃ hI₈ ?_
    intro M₄ hF₄ hKO₄ hI₉
    have ebl₄ : M₄.blocks bl = M₃.blocks bl := hKO₄.blocks bl hA₃.lt (by simpa using hbi.symm)
    have hbP₃ : NL.blk uCanonio "putbyte" < M₃.next := by
      obtain ⟨blk, hb, -⟩ := hfn₃
      exact Nat.lt_of_not_le fun hle => by have h2 := hF₃.base.ok.fresh _ hle; simp_all
    have ebP₄ : M₄.blocks (NL.blk uCanonio "putbyte") = M₃.blocks (NL.blk uCanonio "putbyte") :=
      hKO₄.blocks _ hbP₃ (by simpa using hbiP)
    have hpre : labPre fc (i + 1) = labPre fc i ++ labBytes (fc i) 4 := by
      simp [labPre, List.range_succ, List.flatMap_append]
    exact ih (i + 1) A M₄ _ ⟨rfl, by omega, _, _, hF₄, hK₃, ⟨_, look_upd_ne (by decide) hlk₃⟩, look_upd_self hli₃,
      look_upd_ne (by decide) hll₃, look_upd_ne (by decide) hln₃, intsAt_of_eq hF₄.base.ok hA₃ ebl₄,
      fnBlock_of_eq hfn₃ ebP₄, hR _ _ hR₃ hF₄.base.ok fun b hb hn => hKO₄.blocks b hb (by simp_all), hAg₃.upd (.inl rfl), evs ++ evs₂,
      by simp, hpre ▸ hP.app hP₂⟩ (by omega) hI₉
  · intro M₁ hob hx hI₁
    have hi : i = n := by
      by_cases h : (i : Int) < n
      · simp [cmpNum, h] at hx
      · omega
    subst hi
    obtain ⟨cs, hF₁⟩ := hF.observed hob
    obtain ⟨cs', rfl, -⟩ := hob
    exact hexit _ _ ⟨Nat.le_refl _, _, S, hF₁, by simpa using hK, ⟨kv, hlk⟩, hli, hll, hln, hA.of_blocks (Nat.le_refl _) rfl,
      hfn, hR _ _ hRM hF₁.base.ok (fun _ _ _ => rfl), hAg, evs, rfl, hP⟩ hI₁

end

/-- `h[i] >> (8 * k)`, canonio.c:87. -/
noncomputable abbrev hArg (p : Nat → SrcPos) : Ast.Expr :=
  .mk (.arith .shr (.unsigned 64)
    (.mk (.conv .lvalue
      (.mk (.deref
        (.mk (.ptrAdd
          (.mk (.conv .lvalue (.mk (.var (.local "h")) mainB.ty7 .lvalue (p 289)) false false []) mainB.ty7 .rvalue (p 290))
          (.mk (.conv .lvalue (.mk (.var (.local "i")) mainB.ty6 .lvalue (p 291)) false false []) mainB.ty6 .rvalue (p 292))
          8 false) mainB.ty7 .rvalue (p 293)) true) mainB.ty10 .lvalue (p 294))
      false false []) mainB.ty10 .rvalue (p 295))
    (.mk (.arith .mul (.signed 32) (.mk (.intConst 8) mainB.ty1 .rvalue (p 296))
      (.mk (.conv .lvalue (.mk (.var (.local "k")) mainB.ty1 .lvalue (p 297)) false false []) mainB.ty1 .rvalue (p 298))
      false) mainB.ty1 .rvalue (p 299))
    false) mainB.ty10 .rvalue (p 300)

theorem hArg_eq (p : Nat → SrcPos) :
    mainB.L87_2 p = .ite (.mk (.logNot (callGE (putFn (p 287) (p 288)) #[hArg p] putFty false mainB.ty1 .rvalue (p 301)))
      mainB.ty1 .rvalue (p 302)) (mainB.L87 p) .null := rfl

/-- **The bytes of `h[i]`, `k` of them** (canonio.c:86-87), little-endian. -/
abbrev wBytes (v : Int) (j : Nat) : List Nat := (List.range j).map fun k => (v.toNat >>> (8 * k)) % 256

/-- The bytes of `h[0..i)`. -/
abbrev wPre (fw : Nat → Int) (i : Nat) : List Nat := (List.range i).flatMap fun x => wBytes (fw x) 8

section
variable {L : Linked} (NL : NautyLink L) {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {stk : List Frame}

theorem hArg_val (hT : L.target = Target.x86_64_linux) {m₀ M : Mem} {A : Act} {S : List Scope}
    (hF : FrB true L m₀ A S M) {bh bi bk bH : BlockId} {i k len : Nat} {fw : Nat → Int}
    (hli : look S "i" = some ⟨"i", bi, .int 8 false 8, .int i⟩)
    (hlk : look S "k" = some ⟨"k", bk, .int 4 true 4, .int k⟩)
    (hlh : look S "h" = some ⟨"h", bH, .ptr, .ptr (.blk bh 0 .whole)⟩)
    (hA : IntsAt M bh 0 8 false len fw) (hi : i < len) (hk : k < 8) (h0 : 0 ≤ fw i)
    (p : Nat → SrcPos) :
    pureVal ⟨L, A⟩ M (hArg p) = some ((((fw i).toNat >>> (8 * (k : Int)).toNat : Nat)) : Int) := by
  c_val <;> exact Int.ofNat_le.mpr (Nat.zero_le _)

/-- The facts at pass `j` of canonio.c:86's loop. -/
def HInv (so : Nat) (R : Mem → Prop) (S₀ : List Scope) (bk bi bH bh bn bm : BlockId) (i len nv mv : Nat) (fw : Nat → Int) (log₀ : List Event)
    (j : Nat) (A' : Act) (M : Mem) (lg : List Event) : Prop :=
  j ≤ 8 ∧ ∃ m₀' S, FrB true L m₀' A' S M ∧ (∀ b, K b → b < m₀'.next) ∧
    look S "k" = some ⟨"k", bk, .int 4 true 4, .int j⟩ ∧ look S "i" = some ⟨"i", bi, .int 8 false 8, .int i⟩ ∧
    look S "h" = some ⟨"h", bH, .ptr, .ptr (.blk bh 0 .whole)⟩ ∧
    look S "n" = some ⟨"n", bn, .int 8 true 8, .int nv⟩ ∧ look S "m" = some ⟨"m", bm, .int 8 false 8, .int mv⟩ ∧
    IntsAt M bh 0 8 false len fw ∧
    FnBlock M (NL.blk uCanonio "putbyte") uCanonio "putbyte" ∧ R M ∧ Agree S₀ S ∧
    ∃ evs, lg = log₀ ++ evs ∧ PutsOK so (wBytes (fw i) j) evs

set_option maxHeartbeats 4000000 in
/-- **canonio.c:86-87**, `for (k = 0; k < 8; ++k) if (!putbyte(…)) return 1;`, from pass `j`. -/
theorem hInner (so : Nat) (hPS : PutbyteSpec L E I W so) (hIK : VCG.IKeep I K) (hstk : Internal stk)
    (p : Nat → SrcPos) {R : Mem → Prop} {S₀ : List Scope} {bk bi bH bh bn bm : BlockId} {i len nv mv : Nat} {fw : Nat → Int} {log₀ : List Event}
    {A : Act} (hAu : A.unit = uCanonio) {kk : Cont}
    (hR : ∀ M M', R M → MemOK M' → (∀ b, b < M.next → b ∉ [bk] → M'.blocks b = M.blocks b) → R M')
    (hi : i < len) (h0 : 0 ≤ fw i) (h1 : fw i < 2 ^ 64) (hbk : bk ≠ bh) (hbkP : NL.blk uCanonio "putbyte" ≠ bk)
    (hret : ∀ k' M lg, (∃ m₀ S, FrB true L m₀ A S M ∧ ∀ b, K b → b < m₀.next) → R M → PutFail so log₀ (wBytes (fw i) 8) lg →
      I (.stmt (mainB.L87 p) k' A stk M, lg) → Reach (openLTS L E) I W Q (.stmt (mainB.L87 p) k' A stk M, lg))
    (hexit : ∀ M lg, HInv NL (K := K) so R S₀ bk bi bH bh bn bm i len nv mv fw log₀ 8 A M lg → I (.stmt .null kk A stk M, lg) →
      Reach (openLTS L E) I W Q (.stmt .null kk A stk M, lg))
    (j : Nat) (M : Mem) (lg : List Event) (hInv : HInv NL (K := K) so R S₀ bk bi bH bh bn bm i len nv mv fw log₀ j A M lg)
    (hI : I (.stmt (mainB.L86_2 p) kk A stk M, lg)) :
    Reach (openLTS L E) I W Q (.stmt (mainB.L86_2 p) kk A stk M, lg) := by
  refine reach_vcg_loopT (fun j A' M lg => A' = A ∧ HInv NL (K := K) so R S₀ bk bi bH bh bn bm i len nv mv fw log₀ j A' M lg)
    (fun j => 8 - j) ?_ j A M ⟨rfl, hInv⟩ hI
  rintro j A' M lg ⟨hA', hj4, m₀', S, hF, hK, hlk, hli, hll, hln, hlm, hA, hfn, hRM, hAg, evs, rfl, hP⟩ hI ih
  subst A'
  have hT := NL.target
  unfold mainB.L86_2 at hI ⊢
  have hv : condVal ⟨L, A⟩ M (.mk
        (.cmp .lt (.signed 32)
          (.mk (.conv .lvalue (.mk (.var (.local "k")) mainB.ty1 .lvalue (p 281)) false false []) mainB.ty1 .rvalue (p 282))
          (.mk (.intConst 8) mainB.ty1 .rvalue (p 283)) false) mainB.ty1 .rvalue (p 284)) =
        some (if cmpNum .lt (j : Int) 8 then 1 else 0) := condVal_of_pureVal (by c_val)
  refine reach_forC hIK hv hI ?_ ?_
  · -- a pass: `j < 8`
    intro M₁ hob hx hI₁
    have hj : j < 8 := by
      by_cases h : (j : Int) < 8
      · omega
      · simp [cmpNum, h] at hx
    obtain ⟨cs, hF₁⟩ := hF.observed hob
    obtain ⟨cs', rfl, -⟩ := hob
    rw [hArg_eq] at hI₁ ⊢
    clear hF hI hv
    have hA₁ : IntsAt (addCons M cs') bh 0 8 false len fw := hA.of_blocks (Nat.le_refl _) rfl
    clear hA
    have hfn₁ : FnBlock (addCons M cs') (NL.blk uCanonio "putbyte") uCanonio "putbyte" := hfn
    have hpv : pureVal ⟨L, A⟩ (addCons M cs') (hArg p) =
        some ((((fw i).toNat >>> (8 * (j : Int)).toNat : Nat)) : Int) :=
      hArg_val hT hF₁ hli hlk hll hA₁ hi hj h0 p
    have hav : argVals ⟨L, A⟩ (addCons M cs') [hArg p] = some [.int (((fw i).toNat >>> (8 * (j : Int)).toNat : Nat))] := by
      simp only [argVals, argVal_of_pureVal hpv]
    have hrb : refBlock ⟨L, A⟩ (.global "putbyte" none) = some (NL.blk uCanonio "putbyte") := by
      simp only [refBlock]; rw [hAu]; exact NL.resolves _ _ _ rfl (.inl (by decide +kernel))
    have hbv : ((fw i).toNat >>> (8 * (j : Int)).toNat) < 2 ^ 64 := by
      have : (fw i).toNat < 2 ^ 64 := by omega
      exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (by omega)
    refine put_ite so hPS hF₁ (FnG.src_var hrb) hav
      (callOK_put NL hAu hF₁.base.ok hfn₁ hbv rfl) hbv hstk hIK (by simpa using hK) hI₁ ?_ ?_
    · intro sp rv ops M' cs₂ hres hrv hC hF' hI₂
      rw [forget_nil] at hF'
      have hlo : LayOK L A mainB.ty1 (.int 4 true 4) := ⟨rfl, by rw [hT]; rfl⟩
      have hj31 : ((j + 1 : Nat) : Int) < 2 ^ 31 := by omega
      refine reach_vcg_nullForInc (pre := true) (inc := true) hIK hF' hlk rfl rfl hlo (kl := .int) rfl (kc := .int) rfl
        (sg' := true) (w := 32) rfl (by c_val) (by c_val) (by c_val) (v' := ((j + 1 : Nat) : Int)) (by c_val)
        (by simpa using hK) hI₂ ?_
      intro M₃ hF₃ hKO hI₃
      have hok' := hF'.base.ok
      have hok₃ := hF₃.base.ok
      have hbl : bh < (addCons M cs').next := hA₁.lt
      have hbP : NL.blk uCanonio "putbyte" < (addCons M cs').next := by
        obtain ⟨blk, hb, -⟩ := hfn₁
        exact Nat.lt_of_not_le fun hle => by have h2 := hF₁.base.ok.fresh _ hle; simp_all
      have e1 : ∀ b, b < (addCons M cs').next → M'.blocks b = (addCons M cs').blocks b := fun b hb =>
        hC.old b hb (by simp)
      have e2 : ∀ b, b < M'.next → b ∉ [bk] → M₃.blocks b = M'.blocks b := hKO.blocks
      have hnx : (addCons M cs').next ≤ M'.next := hC.next_le
      have ebl : M₃.blocks bh = (addCons M cs').blocks bh :=
        (e2 bh (Nat.lt_of_lt_of_le hbl hnx) (by simpa using hbk.symm)).trans (e1 bh hbl)
      have ebP : M₃.blocks (NL.blk uCanonio "putbyte") = (addCons M cs').blocks (NL.blk uCanonio "putbyte") :=
        (e2 _ (Nat.lt_of_lt_of_le hbP hnx) (by simpa using hbkP)).trans (e1 _ hbP)
      have hR₃ : R M₃ := by
        refine hR _ _ (hR _ _ (hR _ _ hRM hF₁.base.ok fun _ _ _ => rfl) hok' fun b hb _ => e1 b hb) hok₃ e2
      have hput : putArg ((fw i).toNat >>> (8 * (j : Int)).toNat) = putArg (((fw i).toNat >>> (8 * j)) % 256) := by
        have e8 : (8 * (j : Int)).toNat = 8 * j := by omega
        simp only [putArg, e8, Nat.mod_mod]
      have hlab : wBytes (fw i) (j + 1) = wBytes (fw i) j ++ [((fw i).toNat >>> (8 * j)) % 256] := by
        simp [wBytes, List.range_succ]
      rw [hput] at hres hI₃ ⊢
      exact ih (j + 1) A M₃ _ ⟨rfl, by omega, _, _, hF₃, by simpa using hK, look_upd_self hlk,
        look_upd_ne (by decide) hli, look_upd_ne (by decide) hll, look_upd_ne (by decide) hln, look_upd_ne (by decide) hlm,
        intsAt_of_eq hok₃ hA₁ ebl, fnBlock_of_eq hfn₁ ebP,
        hR₃, hAg.upd (.inr rfl), evs ++ putEvs (putArg (((fw i).toNat >>> (8 * j)) % 256)) sp rv ops, List.append_assoc _ _ _,
        hlab ▸ PutsOK.snoc hP hres hrv⟩ (by omega) hI₃
    · intro sp rv ops M' cs₂ hres hrv hC hF' hI₂
      rw [forget_nil] at hF'
      have hR' : R M' := hR _ _ (hR _ _ hRM hF₁.base.ok fun _ _ _ => rfl) hF'.base.ok fun b hb _ => hC.old b hb (by simp)
      have hput : putArg ((fw i).toNat >>> (8 * (j : Int)).toNat) = putArg (((fw i).toNat >>> (8 * j)) % 256) := by
        have e8 : (8 * (j : Int)).toNat = 8 * j := by omega
        simp only [putArg, e8, Nat.mod_mod]
      rw [hput] at hres hI₂ ⊢
      exact hret _ _ _ ⟨_, _, hF', by simpa using hK⟩ hR'
        ⟨wBytes (fw i) j, evs, ((fw i).toNat >>> (8 * j)) % 256, sp, rv, ops, rfl, hP, hres, hrv,
          rangeMap_prefix (fun k => ((fw i).toNat >>> (8 * k)) % 256) hj⟩ hI₂
  · -- the exit: `j = 8`
    intro M₁ hob hx hI₁
    have hj : j = 8 := by
      by_cases h : (j : Int) < 8
      · simp [cmpNum, h] at hx
      · omega
    subst hj
    obtain ⟨cs, hF₁⟩ := hF.observed hob
    obtain ⟨cs', rfl, -⟩ := hob
    exact hexit _ _ ⟨Nat.le_refl _, _, S, hF₁, by simpa using hK, hlk, hli, hll, hln, hlm, hA.of_blocks (Nat.le_refl _) rfl, hfn,
      hR _ _ hRM hF₁.base.ok (fun _ _ _ => rfl), hAg, evs, rfl, hP⟩ hI₁

end


section
variable {L : Linked} (NL : NautyLink L) {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {stk : List Frame}

/-- The facts at pass `i` of canonio.c:85's loop. -/
def HOInv (so : Nat) (R : Mem → Prop) (S₀ : List Scope) (bk bi bH bh bn bm : BlockId) (len nv mv : Nat) (fw : Nat → Int) (log₀ : List Event)
    (i : Nat) (A' : Act) (M : Mem) (lg : List Event) : Prop :=
  i ≤ len ∧ ∃ m₀' S, FrB true L m₀' A' S M ∧ (∀ b, K b → b < m₀'.next) ∧
    (∃ v, look S "k" = some ⟨"k", bk, .int 4 true 4, v⟩) ∧ look S "i" = some ⟨"i", bi, .int 8 false 8, .int i⟩ ∧
    look S "h" = some ⟨"h", bH, .ptr, .ptr (.blk bh 0 .whole)⟩ ∧
    look S "n" = some ⟨"n", bn, .int 8 true 8, .int nv⟩ ∧ look S "m" = some ⟨"m", bm, .int 8 false 8, .int mv⟩ ∧
    IntsAt M bh 0 8 false len fw ∧
    FnBlock M (NL.blk uCanonio "putbyte") uCanonio "putbyte" ∧ R M ∧ Agree S₀ S ∧
    ∃ evs, lg = log₀ ++ evs ∧ PutsOK so (wPre fw i) evs

set_option maxHeartbeats 4000000 in
/-- **canonio.c:85-87**, the loop over `h`, from pass `i`. -/
theorem hOuter (so : Nat) (hPS : PutbyteSpec L E I W so) (hIK : VCG.IKeep I K) (hstk : Internal stk)
    (p : Nat → SrcPos) {R : Mem → Prop} {S₀ : List Scope} {bk bi bH bh bn bm : BlockId} {len nv mv : Nat} {fw : Nat → Int} {log₀ : List Event}
    {A : Act} (hAu : A.unit = uCanonio) {kk : Cont}
    (hR : ∀ M M', R M → MemOK M' → (∀ b, b < M.next → b ∉ [bk, bi] → M'.blocks b = M.blocks b) → R M')
    (hlen : len = nv * mv) (hnv : nv < 2 ^ 31) (hmv : mv < 2 ^ 31) (hfw : ∀ x, x < len → 0 ≤ fw x ∧ fw x < 2 ^ 64)
    (hbk : bk ≠ bh) (hbi : bi ≠ bh)
    (hbkP : NL.blk uCanonio "putbyte" ≠ bk) (hbiP : NL.blk uCanonio "putbyte" ≠ bi)
    (hret : ∀ k' M lg, (∃ m₀ S, FrB true L m₀ A S M ∧ ∀ b, K b → b < m₀.next) → R M → PutFail so log₀ (wPre fw len) lg →
      I (.stmt (mainB.L87 p) k' A stk M, lg) → Reach (openLTS L E) I W Q (.stmt (mainB.L87 p) k' A stk M, lg))
    (hexit : ∀ M lg, HOInv NL (K := K) so R S₀ bk bi bH bh bn bm len nv mv fw log₀ len A M lg → I (.stmt .null kk A stk M, lg) →
      Reach (openLTS L E) I W Q (.stmt .null kk A stk M, lg))
    (i : Nat) (M : Mem) (lg : List Event) (hInv : HOInv NL (K := K) so R S₀ bk bi bH bh bn bm len nv mv fw log₀ i A M lg)
    (hI : I (.stmt (mainB.L85_2 p) kk A stk M, lg)) :
    Reach (openLTS L E) I W Q (.stmt (mainB.L85_2 p) kk A stk M, lg) := by
  refine reach_vcg_loopT (fun i A' M lg => A' = A ∧ HOInv NL (K := K) so R S₀ bk bi bH bh bn bm len nv mv fw log₀ i A' M lg)
    (fun i => len - i) ?_ i A M ⟨rfl, hInv⟩ hI
  rintro i A' M lg ⟨hA', hin, m₀', S, hF, hK, ⟨kv, hlk⟩, hli, hll, hln, hlm, hA, hfn, hRM, hAg, evs, rfl, hP⟩ hI ih
  subst A'
  have hT := NL.target
  unfold mainB.L85_2 at hI ⊢
  have hv : condVal ⟨L, A⟩ M (.mk
        (.cmp .lt (.unsigned 64)
          (.mk (.conv .lvalue (.mk (.var (.local "i")) mainB.ty6 .lvalue (p 267)) false false []) mainB.ty6 .rvalue (p 268))
          (.mk (.arith .mul (.unsigned 64)
            (.mk (.conv .cast (.mk (.conv .lvalue (.mk (.var (.local "n")) mainB.ty0 .lvalue (p 269)) false false [])
              mainB.ty0 .rvalue (p 270)) true false []) mainB.ty6 .rvalue (p 271))
            (.mk (.conv .lvalue (.mk (.var (.local "m")) mainB.ty6 .lvalue (p 272)) false false []) mainB.ty6 .rvalue (p 273))
            false) mainB.ty4 .rvalue (p 274)) false) mainB.ty1 .rvalue (p 275)) =
        some (if cmpNum .lt (i : Int) ((nv : Int) * mv) then 1 else 0) := by
    have hnm0 : (0 : Int) ≤ (nv : Int) * mv := Int.mul_nonneg (Int.ofNat_le.mpr (Nat.zero_le _)) (Int.ofNat_le.mpr (Nat.zero_le _))
    have hnm1 : (nv : Int) * mv < 2 ^ 64 := by
      have : nv * mv < 2 ^ 62 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hnv (Nat.le_of_lt hmv) (by omega)) (by decide)
      exact_mod_cast Nat.lt_trans this (by decide)
    exact condVal_of_pureVal (by c_val)
  refine reach_forC hIK hv hI ?_ ?_
  · intro M₁ hob hx hI₁
    have hi : i < len := by
      subst hlen
      by_cases h : (i : Int) < (nv : Int) * mv
      · exact_mod_cast h
      · simp [cmpNum, h] at hx
    obtain ⟨h0, h1⟩ := hfw i hi
    obtain ⟨cs, hF₁⟩ := hF.observed hob
    obtain ⟨cs', rfl, -⟩ := hob
    have hA₁ : IntsAt (addCons M cs') bh 0 8 false len fw := hA.of_blocks (Nat.le_refl _) rfl
    have hK₁ : ∀ b, K b → b < (addCons m₀' cs).next := by simpa using hK
    clear hF hI hv
    unfold mainB.L86_3 at hI₁ ⊢
    refine reach_block_nil hIK hI₁ fun hI₂ => ?_
    refine reach_nullSeq hIK hI₂ fun hI₃ => ?_
    unfold mainB.L86 at hI₃ ⊢
    have hlo : LayOK L A mainB.ty1 (.int 4 true 4) := ⟨rfl, by rw [hT]; rfl⟩
    refine reach_vcg_assign hIK hF₁ hlk rfl hlo (v := 0) (by c_val) (v' := 0) (by c_val) hK₁ hI₃ ?_
    intro M₂ hF₂ hKO₂ hI₄
    refine reach_nullSeq hIK hI₄ fun hI₅ => ?_
    have ebl₂ : M₂.blocks bh = (addCons M cs').blocks bh := hKO₂.blocks bh hA₁.lt (by simpa using hbk.symm)
    have hbP : NL.blk uCanonio "putbyte" < (addCons M cs').next := by
      obtain ⟨blk, hb, -⟩ := hfn
      exact Nat.lt_of_not_le fun hle => by have h2 := hF₁.base.ok.fresh _ hle; simp_all
    have ebP₂ : M₂.blocks (NL.blk uCanonio "putbyte") = (addCons M cs').blocks (NL.blk uCanonio "putbyte") :=
      hKO₂.blocks _ hbP (by simpa using hbkP)
    refine hInner NL so hPS hIK hstk p (R := fun M => R M) (bk := bk) (bi := bi) (bH := bH) (bh := bh) (bn := bn)
      (bm := bm) (i := i) (len := len) (nv := nv) (mv := mv) (fw := fw) (log₀ := log₀ ++ evs) hAu
      (fun M M' h hok he => hR M M' h hok fun b hb hn => he b hb (by simp_all)) hi h0 h1 hbk hbkP
      (fun k' M lg hF hR' hpf => hret k' M lg hF hR' ((hpf.lift hP).mono (flatMap_range_prefix _ hi))) ?_ 0 M₂ _
      ⟨Nat.zero_le _, _, _, hF₂, hK₁, look_upd_self hlk, look_upd_ne (by decide) hli, look_upd_ne (by decide) hll,
        look_upd_ne (by decide) hln, look_upd_ne (by decide) hlm, intsAt_of_eq hF₂.base.ok hA₁ ebl₂, fnBlock_of_eq hfn ebP₂,
        hR _ _ (hR _ _ hRM hF₁.base.ok fun _ _ _ => rfl) hF₂.base.ok fun b hb hn => hKO₂.blocks b hb (by simp_all), hAg.upd (.inr rfl), [], by simp, .nil⟩ hI₅
    rintro M₃ lg₃ ⟨-, m₀'', S', hF₃, hK₃, hlk₃, hli₃, hll₃, hln₃, hlm₃, hA₃, hfn₃, hR₃, hAg₃, evs₂, rfl, hP₂⟩ hI₆
    refine reach_nullSeqEnd hIK hI₆ fun hI₇ => reach_nullEnd hIK hI₇ fun hI₈ => ?_
    have hlo8 : LayOK L A mainB.ty6 (.int 8 false 8) := ⟨rfl, by rw [hT]; rfl⟩
    have hlen62 : len < 2 ^ 62 := by
      rw [hlen]; exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hnv (Nat.le_of_lt hmv) (by omega)) (by decide)
    have hi64 : ((i + 1 : Nat) : Int) < 2 ^ 64 := by omega
    refine reach_vcg_nullForInc (pre := true) (inc := true) hIK hF₃ hli₃ rfl rfl hlo8 (kl := .ulong) rfl (kc := .ulong) rfl
      (sg' := false) (w := 64) rfl (by c_val) (by c_val) (by c_val) (v' := ((i + 1 : Nat) : Int)) (by c_val)
      hK₃ hI₈ ?_
    intro M₄ hF₄ hKO₄ hI₉
    have ebl₄ : M₄.blocks bh = M₃.blocks bh := hKO₄.blocks bh hA₃.lt (by simpa using hbi.symm)
    have hbP₃ : NL.blk uCanonio "putbyte" < M₃.next := by
      obtain ⟨blk, hb, -⟩ := hfn₃
      exact Nat.lt_of_not_le fun hle => by have h2 := hF₃.base.ok.fresh _ hle; simp_all
    have ebP₄ : M₄.blocks (NL.blk uCanonio "putbyte") = M₃.blocks (NL.blk uCanonio "putbyte") :=
      hKO₄.blocks _ hbP₃ (by simpa using hbiP)
    have hpre : wPre fw (i + 1) = wPre fw i ++ wBytes (fw i) 8 := by
      simp [wPre, List.range_succ, List.flatMap_append]
    exact ih (i + 1) A M₄ _ ⟨rfl, by omega, _, _, hF₄, hK₃, ⟨_, look_upd_ne (by decide) hlk₃⟩, look_upd_self hli₃,
      look_upd_ne (by decide) hll₃, look_upd_ne (by decide) hln₃, look_upd_ne (by decide) hlm₃,
      intsAt_of_eq hF₄.base.ok hA₃ ebl₄,
      fnBlock_of_eq hfn₃ ebP₄, hR _ _ hR₃ hF₄.base.ok fun b hb hn => hKO₄.blocks b hb (by simp_all), hAg₃.upd (.inl rfl), evs ++ evs₂,
      by simp, hpre ▸ hP.app hP₂⟩ (by omega) hI₉
  · intro M₁ hob hx hI₁
    have hi : i = len := by
      subst hlen
      by_cases h : (i : Int) < (nv : Int) * mv
      · simp [cmpNum, h] at hx
      · have : ¬ i < nv * mv := fun h' => h (by exact_mod_cast h')
        omega
    subst hi
    obtain ⟨cs, hF₁⟩ := hF.observed hob
    obtain ⟨cs', rfl, -⟩ := hob
    exact hexit _ _ ⟨Nat.le_refl _, _, S, hF₁, by simpa using hK, ⟨kv, hlk⟩, hli, hll, hln, hlm, hA.of_blocks (Nat.le_refl _) rfl,
      hfn, hR _ _ hRM hF₁.base.ok (fun _ _ _ => rfl), hAg, evs, rfl, hP⟩ hI₁

end


section
variable {L : Linked} (NL : NautyLink L) {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {stk : List Frame}

set_option maxHeartbeats 4000000 in
/-- **canonio.c:82-84**, `for (i = 0; i < (size_t)n; ++i) …`: `lab`'s bytes, all written, or `return 1`. -/
theorem labLoop (so : Nat) (hPS : PutbyteSpec L E I W so) (hIK : VCG.IKeep I K) (hstk : Internal stk)
    (p : Nat → SrcPos) {R : Mem → Prop} {bk bi bL bl bn : BlockId} {n : Nat} {fc : Nat → Int}
    {A : Act} (hAu : A.unit = uCanonio) {kk : Cont}
    (hR : ∀ M M', R M → MemOK M' → (∀ b, b < M.next → b ∉ [bk, bi] → M'.blocks b = M.blocks b) → R M')
    (hn : n < 2 ^ 31) (hfc : ∀ x, x < n → 0 ≤ fc x ∧ fc x < 2 ^ 31) (hbk : bk ≠ bl) (hbi : bi ≠ bl)
    (hbkP : NL.blk uCanonio "putbyte" ≠ bk) (hbiP : NL.blk uCanonio "putbyte" ≠ bi)
    {m₀ M : Mem} {S : List Scope} (hF : FrB true L m₀ A S M) (hK : ∀ b, K b → b < m₀.next)
    {kv iv : SV} (hlk : look S "k" = some ⟨"k", bk, .int 4 true 4, kv⟩)
    (hli : look S "i" = some ⟨"i", bi, .int 8 false 8, iv⟩)
    (hll : look S "lab" = some ⟨"lab", bL, .ptr, .ptr (.blk bl 0 .whole)⟩)
    (hln : look S "n" = some ⟨"n", bn, .int 8 true 8, .int n⟩) (hA : IntsAt M bl 0 4 true n fc)
    (hfn : FnBlock M (NL.blk uCanonio "putbyte") uCanonio "putbyte") (hRM : R M) {log : List Event}
    (hret : ∀ k' M lg, (∃ m₀ S, FrB true L m₀ A S M ∧ ∀ b, K b → b < m₀.next) → R M → PutFail so log (labPre fc n) lg →
      I (.stmt (mainB.L84 p) k' A stk M, lg) → Reach (openLTS L E) I W Q (.stmt (mainB.L84 p) k' A stk M, lg))
    (hexit : ∀ M lg, LabOInv NL (K := K) so R S bk bi bL bl bn n fc log n A M lg → I (.stmt .null kk A stk M, lg) →
      Reach (openLTS L E) I W Q (.stmt .null kk A stk M, lg))
    (hI : I (.stmt (mainB.L82_3 p) kk A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (mainB.L82_3 p) kk A stk M, log) := by
  have hT := NL.target
  unfold mainB.L82_3 at hI ⊢
  refine reach_block_nil hIK hI fun hI₂ => ?_
  refine reach_nullSeq hIK hI₂ fun hI₃ => ?_
  unfold mainB.L82 at hI₃ ⊢
  have hlo8 : LayOK L A mainB.ty6 (.int 8 false 8) := ⟨rfl, by rw [hT]; rfl⟩
  refine reach_vcg_assign hIK hF hli rfl hlo8 (v := 0) (by c_val) (v' := 0) (by c_val) hK hI₃ ?_
  intro M₂ hF₂ hKO₂ hI₄
  refine reach_nullSeq hIK hI₄ fun hI₅ => ?_
  have ebl : M₂.blocks bl = M.blocks bl := hKO₂.blocks bl hA.lt (by simpa using hbi.symm)
  have hbP : NL.blk uCanonio "putbyte" < M.next := by
    obtain ⟨blk, hb, -⟩ := hfn
    exact Nat.lt_of_not_le fun hle => by have h2 := hF.base.ok.fresh _ hle; simp_all
  have ebP : M₂.blocks (NL.blk uCanonio "putbyte") = M.blocks (NL.blk uCanonio "putbyte") :=
    hKO₂.blocks _ hbP (by simpa using hbiP)
  refine labOuter NL so hPS hIK hstk p hAu hR hn hfc hbk hbi hbkP hbiP hret
    (fun M lg h hI => reach_nullSeqEnd hIK hI fun hI' => reach_nullEnd hIK hI' fun hI'' => hexit M lg h hI'')
    0 M₂ _ ⟨Nat.zero_le _, _, _, hF₂, hK, ⟨_, look_upd_ne (by decide) hlk⟩, look_upd_self hli,
      look_upd_ne (by decide) hll, look_upd_ne (by decide) hln, intsAt_of_eq hF₂.base.ok hA ebl, fnBlock_of_eq hfn ebP,
      hR _ _ hRM hF₂.base.ok fun b hb hn => hKO₂.blocks b hb (by simp_all), Agree.refl.upd (.inl rfl), [], by simp, .nil⟩ hI₅

end


section
variable {L : Linked} (NL : NautyLink L) {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {stk : List Frame}

set_option maxHeartbeats 4000000 in
/-- **canonio.c:85-87**, `for (i = 0; i < (size_t)n * m; ++i) …`: `h`'s bytes, all written, or `return 1`. -/
theorem hLoop (so : Nat) (hPS : PutbyteSpec L E I W so) (hIK : VCG.IKeep I K) (hstk : Internal stk)
    (p : Nat → SrcPos) {R : Mem → Prop} {bk bi bH bh bn bm : BlockId} {len nv mv : Nat} {fw : Nat → Int}
    {A : Act} (hAu : A.unit = uCanonio) {kk : Cont}
    (hR : ∀ M M', R M → MemOK M' → (∀ b, b < M.next → b ∉ [bk, bi] → M'.blocks b = M.blocks b) → R M')
    (hlen : len = nv * mv) (hnv : nv < 2 ^ 31) (hmv : mv < 2 ^ 31) (hfw : ∀ x, x < len → 0 ≤ fw x ∧ fw x < 2 ^ 64)
    (hbk : bk ≠ bh) (hbi : bi ≠ bh)
    (hbkP : NL.blk uCanonio "putbyte" ≠ bk) (hbiP : NL.blk uCanonio "putbyte" ≠ bi)
    {m₀ M : Mem} {S : List Scope} (hF : FrB true L m₀ A S M) (hK : ∀ b, K b → b < m₀.next)
    {kv iv : SV} (hlk : look S "k" = some ⟨"k", bk, .int 4 true 4, kv⟩)
    (hli : look S "i" = some ⟨"i", bi, .int 8 false 8, iv⟩)
    (hll : look S "h" = some ⟨"h", bH, .ptr, .ptr (.blk bh 0 .whole)⟩)
    (hln : look S "n" = some ⟨"n", bn, .int 8 true 8, .int nv⟩) (hlm : look S "m" = some ⟨"m", bm, .int 8 false 8, .int mv⟩)
    (hA : IntsAt M bh 0 8 false len fw)
    (hfn : FnBlock M (NL.blk uCanonio "putbyte") uCanonio "putbyte") (hRM : R M) {log : List Event}
    (hret : ∀ k' M lg, (∃ m₀ S, FrB true L m₀ A S M ∧ ∀ b, K b → b < m₀.next) → R M → PutFail so log (wPre fw len) lg →
      I (.stmt (mainB.L87 p) k' A stk M, lg) → Reach (openLTS L E) I W Q (.stmt (mainB.L87 p) k' A stk M, lg))
    (hexit : ∀ M lg, HOInv NL (K := K) so R S bk bi bH bh bn bm len nv mv fw log len A M lg → I (.stmt .null kk A stk M, lg) →
      Reach (openLTS L E) I W Q (.stmt .null kk A stk M, lg))
    (hI : I (.stmt (mainB.L85_3 p) kk A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (mainB.L85_3 p) kk A stk M, log) := by
  have hT := NL.target
  unfold mainB.L85_3 at hI ⊢
  refine reach_block_nil hIK hI fun hI₂ => ?_
  refine reach_nullSeq hIK hI₂ fun hI₃ => ?_
  unfold mainB.L85 at hI₃ ⊢
  have hlo8 : LayOK L A mainB.ty6 (.int 8 false 8) := ⟨rfl, by rw [hT]; rfl⟩
  refine reach_vcg_assign hIK hF hli rfl hlo8 (v := 0) (by c_val) (v' := 0) (by c_val) hK hI₃ ?_
  intro M₂ hF₂ hKO₂ hI₄
  refine reach_nullSeq hIK hI₄ fun hI₅ => ?_
  have ebl : M₂.blocks bh = M.blocks bh := hKO₂.blocks bh hA.lt (by simpa using hbi.symm)
  have hbP : NL.blk uCanonio "putbyte" < M.next := by
    obtain ⟨blk, hb, -⟩ := hfn
    exact Nat.lt_of_not_le fun hle => by have h2 := hF.base.ok.fresh _ hle; simp_all
  have ebP : M₂.blocks (NL.blk uCanonio "putbyte") = M.blocks (NL.blk uCanonio "putbyte") :=
    hKO₂.blocks _ hbP (by simpa using hbiP)
  refine hOuter NL so hPS hIK hstk p hAu hR hlen hnv hmv hfw hbk hbi hbkP hbiP hret
    (fun M lg h hI => reach_nullSeqEnd hIK hI fun hI' => reach_nullEnd hIK hI' fun hI'' => hexit M lg h hI'')
    0 M₂ _ ⟨Nat.zero_le _, _, _, hF₂, hK, ⟨_, look_upd_ne (by decide) hlk⟩, look_upd_self hli,
      look_upd_ne (by decide) hll, look_upd_ne (by decide) hln, look_upd_ne (by decide) hlm,
      intsAt_of_eq hF₂.base.ok hA ebl, fnBlock_of_eq hfn ebP,
      hR _ _ hRM hF₂.base.ok fun b hb hn => hKO₂.blocks b hb (by simp_all), Agree.refl.upd (.inl rfl), [], by simp, .nil⟩ hI₅

end

/-- info: 'LvccNautyProofs.Top.MainOut.labLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms labLoop

/-- info: 'LvccNautyProofs.Top.MainOut.hLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hLoop

end LvccNautyProofs.Top.MainOut

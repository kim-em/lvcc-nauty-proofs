/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.PtrTests
import LvccNautyProofs.C.TargetcellBody
import LvccNautyProofs.C.DenseBody
import TrackerTheorems.VCG.CallFrame
import TrackerTheorems.VCG.CallAsgL
import TrackerTheorems.Logic.Compat
import LvccNautyProofs.C.Firstterminal
import TrackerTheorems.VCG.RdAsgCmp
import TrackerTheorems.VCG.CallAsgCmp
import LvccNautyProofs.C.FmptnBody
import TrackerTheorems.VCG.MemberStatic
import TrackerTheorems.VCG.IncLt
import TrackerTheorems.VCG.CompoundLt

/-!
# nauty.c's internal calls in the search (WP4, untrusted)

The statement calls `f(…);` of `firstpathnode0`, `othernode0` and
`processnode` to another function of nauty.c (unit 0), each a Reach lemma
over the caller's heap-mode frame (`reach_vcg_callGStmt`): the callee's
specification is a premise (`hS`, any `OpenSpec` of it), and the lemma gives
the checks of the call (`CallOK`: the callee's definition, its parameters,
the arguments' types), the designator (`FnG`, the function's decay) and the
arguments' values from the frame's slots (`FrB.ptrVal`, `FrB.pureVal`). The
continuation gets the callee's postcondition and the caller's frame again,
the slots of the blocks the call may write (`bs`) forgotten.
-/

namespace LvccNautyProofs.C.SearchCalls
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run TrackerTheorems.NautyCanonIO LvccNautyProofs LvccNautyProofs.Spec LvccNautyProofs.C.PtrTests
  LvccNautyProofs.C.Statics

set_option maxRecDepth 100000

section
variable {L : Linked} (NL : NautyLink L)

/-- A function of nauty.c resolves, from nauty.c, to its own block. -/
theorem resolve_nauty_fn {f : String}
    (hf : f ∈ ["firstterminal", "recover", "firstpathnode0", "othernode0", "processnode"]) :
    L.resolve uNauty f = some (NL.blk uNauty f) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact NL.resolves _ _ _ rfl (.inl (by decide +kernel))
    | exact NL.resolves _ _ _ rfl (.inr (.inl (by decide +kernel)))
    | exact NL.resolves _ _ _ rfl (.inr (.inr (by decide +kernel)))

/-- nauty.c resolves a function of nautil.c to its block there. -/
theorem resolve_nautil_fn {f : String}
    (hf : f ∈ ["breakout", "maketargetcell", "doref", "longprune", "fmperm", "fmptn", "orbjoin"]) :
    L.resolve uNauty f = some (NL.blk uNautil f) := by
  have hg : ∀ g : String, g ∈ usedSyms nauty → (∃ x ∈ nautil.functions.toList, x.symbol = g ∧ x.body.isSome) →
      (∀ x ∈ nauty.globals.toList, x.symbol = g → x.linkage ≠ .internal) →
      (∀ x ∈ nautil.globals.toList, x.symbol = g → x.linkage ≠ .internal) →
      L.resolve uNauty g = some (NL.blk uNautil g) := fun g h0' h1' e0 e1 => by
    have h0 : L.resolve uNauty g = some (NL.blk uNauty g) := NL.resolves _ _ _ rfl (.inl h0')
    have h1 : L.resolve uNautil g = some (NL.blk uNautil g) := NL.resolves _ _ _ rfl (.inr (.inr h1'))
    rw [h0, NL.ext _ _ _ _ _ rfl rfl h0 h1 e0 e1]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hg _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)


/-- `tcnode` (entry 50 of nauty.c's composite table) matches itself. -/
theorem tcnode_match (NL : NautyLink L) : ∀ a ∈ [50], ∃ c, (L.comps 0)[a]? = some c ∧
    CompMatch (selfRel [50]) (L.enumRel 0 0) c c := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  have h0n : L.units[0]? = some nauty := NL.units _ _ rfl
  have e0 : L.enumInt 0 = enumKind nauty.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h0n]
  simp only [Linked.comps, Linked.enumRel, e0, h0n]
  refine ⟨_, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, ?_⟩⟩
  refine ⟨rfl, ?_⟩
  simp only [ite_true]
  decide +kernel

theorem argsOK_self {L : Linked} {T : Target} {exc var : Bool} {u : Nat} {S : List Nat}
    (hS : ∀ a ∈ S, ∃ c, (L.comps u)[a]? = some c ∧ CompMatch (selfRel S) (L.enumRel u u) c c) :
    ∀ {as ps : List LeanCFrontend.Ast.CType} {vs : List Val},
      (as.length == ps.length && (as.zip ps).all fun x => tyCompatIn (selfRel S) (L.enumRel u u) x.1 x.2) = true →
      ps.length = vs.length → ArgsOK T (L.CompatTy u u) exc var as ps vs
  | [], [], [], _, _ => .nil
  | a :: as, p :: ps, v :: vs, h, hl => by
    simp only [List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h hl
    exact .cons (.inl (Linked.compatTy_self S hS h.2.1))
      (argsOK_self hS (by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨by omega, h.2.2⟩) (by omega))
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _, [], _ :: _, _, hl => by simp at hl
  | _, _ :: _, [], _, hl => by simp at hl

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **A call `f(x, level);`** of nauty.c's `firstterminal` or `recover`
(`void f(int *, int)`), `x` a pointer slot and `level` an integer slot, at
`firstpathnode0`'s types. -/
noncomputable abbrev callPI (f x : String) (p : Nat → SrcPos) (i : Nat) : Stmt :=
  .expr (.mk (.call (.mk (.conv .functionDecay (.mk (.var (.global f)) fp0.ty34 .lvalue (p i)) false false [])
      fp0.ty35 .rvalue (p (i + 1)))
    #[.mk (.conv .lvalue (.mk (.var (.local x)) fp0.ty22 .lvalue (p (i + 2))) false false []) fp0.ty22 .rvalue (p (i + 3)),
      .mk (.conv .lvalue (.mk (.var (.local "level")) fp0.ty3 .lvalue (p (i + 4))) false false []) fp0.ty3 .rvalue
        (p (i + 5))]
    (.mk fp0.ty16 [fp0.ty22, fp0.ty3] false true) false) fp0.ty16 .rvalue (p (i + 6)))

theorem L624_eq (p : Nat → SrcPos) : fp0.L624 p = callPI "firstterminal" "lab" p 262 := rfl
theorem L688_eq (p : Nat → SrcPos) : fp0.L688 p = callPI "recover" "ptn" p 581 := rfl
theorem L852_eq (p : Nat → SrcPos) : on0.L852 p = callPI "recover" "ptn" p 607 := rfl

/-- **`f(x, level);`** (`callPI`), `f` one of `firstterminal`, `recover`,
over the caller's heap-mode frame (`reach_vcg_callGStmt`). -/
theorem reach_callPI (NL : NautyLink L) (hAu : A.unit = uNauty) (hF : FrB true L m₀ A S M)
    {f : String} (hf : f ∈ ["firstterminal", "recover"])
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : VCG.OpenSpec L E I W uNauty (fd uNauty f) (fb uNauty f) Pre Post)
    (hstk : Internal stk) (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hfn : FnBlock M (NL.blk uNauty f) uNauty f) (hnr : ¬ L.NoreturnFn (fd uNauty f))
    {x : String} {sb bx sv : BlockId} {level : Nat} (hx : look S x = some ⟨x, sb, .ptr, .ptr (.blk bx 0 .whole)⟩)
    (hbx : M.isAlive bx) (hlev : look S "level" = some ⟨"level", sv, .int 4 true 4, .int level⟩)
    (hlv : level < 2 ^ 31)
    (hpre : Pre log [pb bx, iv level] M) (hsc : ∀ w log' M', Post log [pb bx, iv level] M w log' M' → ScalarVal w)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log [pb bx, iv level] M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (p : Nat → SrcPos) (i : Nat) (hI : I (.stmt (callPI f x p i) k A stk M, log))
    (h : ∀ w log' M' cs, Post log [pb bx, iv level] M w log' M' → KeepsOn M M' bs cs →
      FrB true L (overlay m₀ M' bs cs) A (forget S bs) M' → I (.stmt .null k A stk M', log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (callPI f x p i) k A stk M, log) := by
  have hT := NL.target
  have h0n : L.units[0]? = some nauty := NL.units _ _ rfl
  have e0 : L.enumInt 0 = enumKind nauty.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h0n]
  have hr : L.resolve A.unit f = some (NL.blk uNauty f) := by
    rw [hAu]; refine resolve_nauty_fn NL ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl <;> simp
  have hdef : L.funDefIn uNauty f = some (fd uNauty f, fb uNauty f) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact NL.defn _ _ _ rfl (by decide +kernel)
  have hvar : (fd uNauty f).type.variadic = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide +kernel
  have hvol : hasVolParam (fb uNauty f) = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide +kernel
  refine reach_vcg_callGStmt (sym := f) (bg := NL.blk uNauty f)
    (vs := [pb bx, iv level]) hF hS hstk ?cok hIK hK hI hpre hsc ?cfn ?cargs bs hPK h
  case cargs =>
    show argVals _ _ [_, _] = _
    exact argVals_cons' (argVal_of_ptrVal (hF.ptrVal hx rfl rfl ⟨rfl, by rw [hT]; rfl⟩))
      (argVals_cons' (argVal_of_pureVal (hF.pureVal hlev rfl rfl ⟨rfl, by rw [hT]; rfl⟩)) rfl)
  case cfn =>
    have hloc : VerifiedCC.Logic.locVal ⟨L, A⟩ M (.mk (.var (.global f)) fp0.ty34 .lvalue (p i)) =
        some (.blk (NL.blk uNauty f) 0 .whole) := by
      simp only [VerifiedCC.Logic.locVal, refBlock, hr, Option.map_some]
    exact .dsrc (.inl ⟨_, _, _, rfl⟩) hloc (.src (good_of_locVal hloc))
  case cok =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    refine ⟨⟨hdef, hvar, ?_, hvol, ?_, hnr⟩, ?_, ?_, hF.base.ok, hfn, ?_⟩
    · rw [hAu]
      refine Linked.compatTy_none ?_
      show tyCompatIn _ (L.enumRel 0 0) _ _ = true
      simp only [Linked.enumRel, e0, ↓reduceIte]
      rcases hf with rfl | rfl <;> decide +kernel
    · simp only [Linked.comps, Linked.enums, hT, show uNauty = 0 from rfl, h0n]
      rcases hf with rfl | rfl <;> decide +kernel
    · rw [hT]
      rcases hf with rfl | rfl <;>
      · refine .ptr (PtrParam.x86 rfl rfl rfl) (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_ .nil)
        simp only [Fits, ↓reduceIte]; omega
    · rw [hAu]
      refine argsOK_none (u₁ := 0) (u₂ := 0) ?_ ?_
      · simp only [Linked.enumRel, e0, ↓reduceIte, List.map_cons, List.map_nil, Ast.Expr.ty]
        rcases hf with rfl | rfl <;> decide +kernel
      · rcases hf with rfl | rfl <;>
        · simp only [List.length_map, Array.length_toList, List.length_cons, List.length_nil]; decide +kernel
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hbx
      · simp [Passable, Val.Indet]

/-- `x + 1` of an `int` below `2^31 - 1`. -/
theorem add1 {x : Nat} (hx : x + 1 < 2 ^ 31) : intArith .add true 32 (x : Int) 1 = some ((x + 1 : Nat) : Int) := by
  unfold intArith; simp only [ite_true]; unfold checkS
  have h31 : (2 : Int) ^ (32 - 1) = 2147483648 := rfl
  have hf : FitsSigned 32 ((x : Int) + 1) := by unfold FitsSigned; rw [h31]; omega
  rw [ite_eq_left_iff.mpr (fun h => absurd hf h)]; push_cast; rfl

/-- **`breakout(lab,ptn,level+1,tc,tv,active,M);`** at `firstpathnode0`'s
types (nauty.c:655; othernode0's 830). -/
noncomputable abbrev callBreakout (p : Nat → SrcPos) (i : Nat) : Stmt :=
  .expr (.mk (.call (.mk (.conv .functionDecay (.mk (.var (.global "breakout")) fp0.ty48 .lvalue (p i)) false false [])
      fp0.ty49 .rvalue (p (i + 1)))
    #[.mk (.conv .lvalue (.mk (.var (.local "lab")) fp0.ty22 .lvalue (p (i + 2))) false false []) fp0.ty22 .rvalue
        (p (i + 3)),
      .mk (.conv .lvalue (.mk (.var (.local "ptn")) fp0.ty22 .lvalue (p (i + 4))) false false []) fp0.ty22 .rvalue
        (p (i + 5)),
      .mk (.arith .add (.signed 32)
          (.mk (.conv .lvalue (.mk (.var (.local "level")) fp0.ty3 .lvalue (p (i + 6))) false false []) fp0.ty3 .rvalue
            (p (i + 7)))
          (.mk (.intConst 1) fp0.ty3 .rvalue (p (i + 8))) false) fp0.ty3 .rvalue (p (i + 9)),
      .mk (.conv .lvalue (.mk (.var (.local "tc")) fp0.ty3 .lvalue (p (i + 10))) false false []) fp0.ty3 .rvalue
        (p (i + 11)),
      .mk (.conv .lvalue (.mk (.var (.local "tv")) fp0.ty3 .lvalue (p (i + 12))) false false []) fp0.ty3 .rvalue
        (p (i + 13)),
      .mk (.conv .lvalue (.mk (.var (.global "active")) fp0.ty9 .lvalue (p (i + 14))) false false []) fp0.ty9 .rvalue
        (p (i + 15)),
      .mk (.conv .lvalue (.mk (.var (.global "m")) fp0.ty3 .lvalue (p (i + 16))) false false []) fp0.ty3 .rvalue
        (p (i + 17))]
    (.mk fp0.ty16 [fp0.ty22, fp0.ty22, fp0.ty3, fp0.ty3, fp0.ty3, fp0.ty9, fp0.ty3] false true) false)
    fp0.ty16 .rvalue (p (i + 18)))

theorem L655_eq (p : Nat → SrcPos) : fp0.L655 p = callBreakout p 440 := rfl
theorem L830_eq (p : Nat → SrcPos) : on0.L830 p = callBreakout p 472 := rfl

/-- **`breakout(lab,ptn,level+1,tc,tv,active,M);`** (`callBreakout`) over the
caller's heap-mode frame: `lab`, `ptn` pointer slots, `level`, `tc`, `tv`
integer slots, and the statics `active` (a pointer) and `m` read from the
frame's entry memory (`pv_staticPtr`, `pv_sok`). -/
theorem reach_callBreakout (NL : NautyLink L) (hAu : A.unit = uNauty) (hF : FrB true L m₀ A S M)
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : VCG.OpenSpec L E I W uNautil (fd uNautil "breakout") (fb uNautil "breakout") Pre Post)
    (hstk : Internal stk) (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hfn : FnBlock M (NL.blk uNautil "breakout") uNautil "breakout")
    (hnr : ¬ L.NoreturnFn (fd uNautil "breakout"))
    {sl sp s1 s2 s3 bl bp : BlockId} {level tc tv : Nat}
    (hlab : look S "lab" = some ⟨"lab", sl, .ptr, .ptr (.blk bl 0 .whole)⟩)
    (hptn : look S "ptn" = some ⟨"ptn", sp, .ptr, .ptr (.blk bp 0 .whole)⟩)
    (hlev : look S "level" = some ⟨"level", s1, .int 4 true 4, .int level⟩)
    (htc : look S "tc" = some ⟨"tc", s2, .int 4 true 4, .int tc⟩)
    (htv : look S "tv" = some ⟨"tv", s3, .int 4 true 4, .int tv⟩)
    (hlv : level + 1 < 2 ^ 31) (htc' : tc < 2 ^ 31) (htv' : tv < 2 ^ 31)
    {ba bas bm : BlockId} {zm : Int} (hsa : SOK L A nauty m₀ "active" bas) (hpa : Spec.PtrAt m₀ bas 0 (.blk ba 0 .whole))
    (hsm : SOK L A nauty m₀ "m" bm) (hm : IntAt m₀ bm 0 zm) (hzm : Fits true 4 zm)
    (hbl : M.isAlive bl) (hbp : M.isAlive bp) (hba : M.isAlive ba)
    (hpre : Pre log [pb bl, pb bp, iv (level + 1 : Nat), iv tc, iv tv, pb ba, iv zm] M)
    (hsc : ∀ w log' M', Post log [pb bl, pb bp, iv (level + 1 : Nat), iv tc, iv tv, pb ba, iv zm] M w log' M' →
      ScalarVal w)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log [pb bl, pb bp, iv (level + 1 : Nat), iv tc, iv tv, pb ba, iv zm]
      M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (p : Nat → SrcPos) (i : Nat) (hI : I (.stmt (callBreakout p i) k A stk M, log))
    (h : ∀ w log' M' cs, Post log [pb bl, pb bp, iv (level + 1 : Nat), iv tc, iv tv, pb ba, iv zm] M w log' M' →
      KeepsOn M M' bs cs → FrB true L (overlay m₀ M' bs cs) A (forget S bs) M' → I (.stmt .null k A stk M', log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (callBreakout p i) k A stk M, log) := by
  have hT := NL.target
  have h0n : L.units[0]? = some nauty := NL.units _ _ rfl
  have h1n : L.units[1]? = some nautil := NL.units _ _ rfl
  have hu : L.units[A.unit]? = some nauty := by rw [hAu]; exact h0n
  have e0 : L.enumInt 0 = enumKind nauty.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h0n]
  have e1 : L.enumInt 1 = enumKind nautil.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h1n]
  have hr : L.resolve A.unit "breakout" = some (NL.blk uNautil "breakout") := by
    rw [hAu]; exact resolve_nautil_fn NL (by simp)
  refine reach_vcg_callGStmt (sym := "breakout") (bg := NL.blk uNautil "breakout")
    (vs := [pb bl, pb bp, iv (level + 1 : Nat), iv tc, iv tv, pb ba, iv zm]) hF hS hstk ?cok hIK hK hI hpre hsc
    ?cfn ?cargs bs hPK h
  case cargs =>
    show argVals _ _ [_, _, _, _, _, _, _] = _
    have hl1 := hF.pureVal hlev rfl rfl (t := fp0.ty3) (t' := fp0.ty3) (l₁ := p (i + 6)) (l₂ := p (i + 7))
      (f₁ := false) (f₂ := false) (rp := []) (c := .rvalue) ⟨rfl, by rw [hT]; rfl⟩
    have hadd := LvccNautyProofs.C.DenseBody.pv_arith (o := .add) (kd := .signed 32) (t := fp0.ty3) (c := .rvalue)
      (l := p (i + 9)) (f := false) hl1 (b' := .mk (.intConst 1) fp0.ty3 .rvalue (p (i + 8))) (y := 1)
      (by simp [pureVal]) rfl rfl rfl
    rw [add1 hlv] at hadd
    exact argVals_cons' (argVal_of_ptrVal (hF.ptrVal hlab rfl rfl ⟨rfl, by rw [hT]; rfl⟩))
      (argVals_cons' (argVal_of_ptrVal (hF.ptrVal hptn rfl rfl ⟨rfl, by rw [hT]; rfl⟩))
      (argVals_cons' (argVal_of_pureVal hadd)
      (argVals_cons' (argVal_of_pureVal (hF.pureVal htc rfl rfl ⟨rfl, by rw [hT]; rfl⟩))
      (argVals_cons' (argVal_of_pureVal (hF.pureVal htv rfl rfl ⟨rfl, by rw [hT]; rfl⟩))
      (argVals_cons' (argVal_of_ptrVal (pv_staticPtr hF hu hsa hpa rfl (by rw [hT]; rfl) (.inl rfl)))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsm hm rfl)) rfl))))))
  case cfn =>
    have hloc : VerifiedCC.Logic.locVal ⟨L, A⟩ M (.mk (.var (.global "breakout")) fp0.ty48 .lvalue (p i)) =
        some (.blk (NL.blk uNautil "breakout") 0 .whole) := by
      simp only [VerifiedCC.Logic.locVal, refBlock, hr, Option.map_some]
    exact .dsrc (.inl ⟨_, _, _, rfl⟩) hloc (.src (good_of_locVal hloc))
  case cok =>
    refine ⟨⟨NL.defn _ _ _ rfl (by decide +kernel), by decide +kernel, ?_, by decide +kernel, ?_, hnr⟩,
      ?_, ?_, hF.base.ok, hfn, ?_⟩
    · rw [hAu]
      refine Linked.compatTy_none ?_
      show tyCompatIn _ (L.enumRel 1 0) _ _ = true
      simp only [Linked.enumRel, Linked.enums, h0n, h1n, e0, e1]
      decide +kernel
    · simp only [Linked.comps, Linked.enums, hT, show uNautil = 1 from rfl, h1n]
      decide +kernel
    · rw [hT]
      refine .ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl)
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_
        (.ptr (PtrParam.x86 rfl rfl rfl)
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzm .nil))))))
      all_goals simp only [Fits, ↓reduceIte]; omega
    · rw [hAu]
      first
        | refine argsOK_none (u₁ := 0) (u₂ := 1) ?_ ?_
        | refine argsOK_none (u₁ := 1) (u₂ := 0) ?_ ?_
      · simp only [Linked.enumRel, Linked.enums, h0n, h1n, e0, e1, List.map_cons,
          List.map_nil, Ast.Expr.ty]
        decide +kernel
      · simp only [List.length_map, Array.length_toList, List.length_cons, List.length_nil]
        decide +kernel
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact hbl | exact hbp | exact hba | simp [Passable, Val.Indet]

/-- **`rtnlevel = f(lab,ptn,level+1,numcells+1,tcnode_this);`** of
`firstpathnode0` or `othernode0` (`int f(int *, int *, int, int, tcnode *)`),
at `firstpathnode0`'s types (nauty.c:661, 673; othernode0's 833). -/
noncomputable abbrev callNode (f : String) (p : Nat → SrcPos) (i : Nat) : Stmt :=
  .expr (.mk (.assign (.mk (.var (.local "rtnlevel")) fp0.ty3 .lvalue (p i))
    (.mk (.call (.mk (.conv .functionDecay (.mk (.var (.global f)) fp0.ty54 .lvalue (p (i + 1))) false false [])
        fp0.ty55 .rvalue (p (i + 2)))
      #[.mk (.conv .lvalue (.mk (.var (.local "lab")) fp0.ty22 .lvalue (p (i + 3))) false false []) fp0.ty22 .rvalue
          (p (i + 4)),
        .mk (.conv .lvalue (.mk (.var (.local "ptn")) fp0.ty22 .lvalue (p (i + 5))) false false []) fp0.ty22 .rvalue
          (p (i + 6)),
        .mk (.arith .add (.signed 32)
            (.mk (.conv .lvalue (.mk (.var (.local "level")) fp0.ty3 .lvalue (p (i + 7))) false false []) fp0.ty3
              .rvalue (p (i + 8)))
            (.mk (.intConst 1) fp0.ty3 .rvalue (p (i + 9))) false) fp0.ty3 .rvalue (p (i + 10)),
        .mk (.arith .add (.signed 32)
            (.mk (.conv .lvalue (.mk (.var (.local "numcells")) fp0.ty3 .lvalue (p (i + 11))) false false []) fp0.ty3
              .rvalue (p (i + 12)))
            (.mk (.intConst 1) fp0.ty3 .rvalue (p (i + 13))) false) fp0.ty3 .rvalue (p (i + 14)),
        .mk (.conv .lvalue (.mk (.var (.local "tcnode_this")) fp0.ty0 .lvalue (p (i + 15))) false false []) fp0.ty0
          .rvalue (p (i + 16))]
      (.mk fp0.ty3 [fp0.ty22, fp0.ty22, fp0.ty3, fp0.ty3, fp0.ty0] false true) false) fp0.ty3 .rvalue (p (i + 17))))
    fp0.ty3 .rvalue (p (i + 18)))

theorem L661_eq (p : Nat → SrcPos) : fp0.L661 p = callNode "firstpathnode0" p 486 := rfl
theorem L673_eq (p : Nat → SrcPos) : fp0.L673 p = callNode "othernode0" p 516 := rfl
theorem L833_eq (p : Nat → SrcPos) : on0.L833 p = callNode "othernode0" p 509 := rfl

/-- **`rtnlevel = f(lab,ptn,level+1,numcells+1,tcnode_this);`** (`callNode`),
`f` one of `firstpathnode0`, `othernode0`, over the caller's heap-mode frame
(`reach_vcg_asgCallGStmt`): the continuation gets `rtnlevel` holding the
callee's result, wrapped to its cell. -/
theorem reach_callNode (NL : NautyLink L) (hAu : A.unit = uNauty) (hF : FrB true L m₀ A S M)
    {f : String} (hf : f ∈ ["firstpathnode0", "othernode0"])
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : VCG.OpenSpec L E I W uNauty (fd uNauty f) (fb uNauty f) Pre Post)
    (hstk : Internal stk) (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hfn : FnBlock M (NL.blk uNauty f) uNauty f) (hnr : ¬ L.NoreturnFn (fd uNauty f))
    {sr sl sp s1 s2 st bl bp bt : BlockId} {vr : SV} {level numcells : Nat}
    (hrl : look S "rtnlevel" = some ⟨"rtnlevel", sr, .int 4 true 4, vr⟩)
    (hlab : look S "lab" = some ⟨"lab", sl, .ptr, .ptr (.blk bl 0 .whole)⟩)
    (hptn : look S "ptn" = some ⟨"ptn", sp, .ptr, .ptr (.blk bp 0 .whole)⟩)
    (hlev : look S "level" = some ⟨"level", s1, .int 4 true 4, .int level⟩)
    (hnc : look S "numcells" = some ⟨"numcells", s2, .int 4 true 4, .int numcells⟩)
    (htn : look S "tcnode_this" = some ⟨"tcnode_this", st, .ptr, .ptr (.blk bt 0 .whole)⟩)
    (hlv : level + 1 < 2 ^ 31) (hnv : numcells + 1 < 2 ^ 31)
    (hbl : M.isAlive bl) (hbp : M.isAlive bp) (hbt : M.isAlive bt)
    (hpre : Pre log [pb bl, pb bp, iv (level + 1 : Nat), iv (numcells + 1 : Nat), pb bt] M)
    (hint : ∀ w log' M', Post log [pb bl, pb bp, iv (level + 1 : Nat), iv (numcells + 1 : Nat), pb bt] M w log' M' →
      ∃ z : Int, w = .int z)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log [pb bl, pb bp, iv (level + 1 : Nat), iv (numcells + 1 : Nat),
      pb bt] M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (p : Nat → SrcPos) (i : Nat) (hI : I (.stmt (callNode f p i) k A stk M, log))
    (h : ∀ (z : Int) log' M' cs, Post log [pb bl, pb bp, iv (level + 1 : Nat), iv (numcells + 1 : Nat), pb bt] M
      (.int z) log' M' → KeepsOn M M' bs cs → MemOK M' →
      FrB true L (overlay m₀ M' bs cs) A (upd (forget S bs) "rtnlevel" (.int (wrapInt true 4 z)))
        (storeMem M' sr 4 z) →
      I (.stmt .null k A stk (storeMem M' sr 4 z), log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storeMem M' sr 4 z), log')) :
    Reach (openLTS L E) I W Q (.stmt (callNode f p i) k A stk M, log) := by
  have hT := NL.target
  have h0n : L.units[0]? = some nauty := NL.units _ _ rfl
  have e0 : L.enumInt 0 = enumKind nauty.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h0n]
  have hr : L.resolve A.unit f = some (NL.blk uNauty f) := by
    rw [hAu]; refine resolve_nauty_fn NL ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl <;> simp
  have hdef : L.funDefIn uNauty f = some (fd uNauty f, fb uNauty f) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact NL.defn _ _ _ rfl (by decide +kernel)
  have hvar : (fd uNauty f).type.variadic = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide +kernel
  have hvol : hasVolParam (fb uNauty f) = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide +kernel
  have hadd : ∀ (x : String) (sx : BlockId) (v : Nat), look S x = some ⟨x, sx, .int 4 true 4, .int v⟩ →
      v + 1 < 2 ^ 31 → ∀ j, pureVal ⟨L, A⟩ M (.mk (.arith .add (.signed 32)
        (.mk (.conv .lvalue (.mk (.var (.local x)) fp0.ty3 .lvalue (p j)) false false []) fp0.ty3 .rvalue (p (j + 1)))
        (.mk (.intConst 1) fp0.ty3 .rvalue (p (j + 2))) false) fp0.ty3 .rvalue (p (j + 3))) =
        some ((v + 1 : Nat) : Int) := fun x sx v hx hv j => by
    have h1 := hF.pureVal hx rfl rfl (t := fp0.ty3) (t' := fp0.ty3) (l₁ := p j) (l₂ := p (j + 1))
      (f₁ := false) (f₂ := false) (rp := []) (c := .rvalue) ⟨rfl, by rw [hT]; rfl⟩
    have h2 := LvccNautyProofs.C.DenseBody.pv_arith (o := .add) (kd := .signed 32) (t := fp0.ty3) (c := .rvalue)
      (l := p (j + 3)) (f := false) h1 (b' := .mk (.intConst 1) fp0.ty3 .rvalue (p (j + 2))) (y := 1)
      (by simp [pureVal]) rfl rfl rfl
    rw [add1 hv] at h2; exact h2
  refine reach_vcg_asgCallGStmt (hF := hF) (x := "rtnlevel") (hl := hrl) (hlay := rfl)
    (hlo := ⟨rfl, by rw [hT]; rfl⟩) (sym := f) (bg := NL.blk uNauty f)
    (vs := [pb bl, pb bp, iv (level + 1 : Nat), iv (numcells + 1 : Nat), pb bt])
    (hS := hS) (hstk := hstk) (hk := ?cok) (hIK := hIK) (hK := hK) (hI := hI) (hpre := hpre) (hint := hint)
    (hfs := ?cfn) (hv := ?cargs) (bs := bs) (hPK := hPK) (h := h)
  case cargs =>
    show argVals _ _ [_, _, _, _, _] = _
    exact argVals_cons' (argVal_of_ptrVal (hF.ptrVal hlab rfl rfl ⟨rfl, by rw [hT]; rfl⟩))
      (argVals_cons' (argVal_of_ptrVal (hF.ptrVal hptn rfl rfl ⟨rfl, by rw [hT]; rfl⟩))
      (argVals_cons' (argVal_of_pureVal (hadd _ _ _ hlev hlv (i + 7)))
      (argVals_cons' (argVal_of_pureVal (hadd _ _ _ hnc hnv (i + 11)))
      (argVals_cons' (argVal_of_ptrVal (hF.ptrVal htn rfl rfl ⟨rfl, by rw [hT]; rfl⟩)) rfl))))
  case cfn =>
    have hloc : VerifiedCC.Logic.locVal ⟨L, A⟩ M (.mk (.var (.global f)) fp0.ty54 .lvalue (p (i + 1))) =
        some (.blk (NL.blk uNauty f) 0 .whole) := by
      simp only [VerifiedCC.Logic.locVal, refBlock, hr, Option.map_some]
    exact .dsrc (.inl ⟨_, _, _, rfl⟩) hloc (.src (good_of_locVal hloc))
  case cok =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    refine ⟨⟨hdef, hvar, ?_, hvol, ?_, hnr⟩, ?_, ?_, hF.base.ok, hfn, ?_⟩
    · rw [hAu]
      refine Linked.compatTy_self [50] (tcnode_match NL) ?_
      simp only [Linked.enumRel, show uNauty = 0 from rfl, e0, ite_true]
      rcases hf with rfl | rfl <;> decide +kernel
    · simp only [Linked.comps, Linked.enums, hT, show uNauty = 0 from rfl, h0n]
      rcases hf with rfl | rfl <;> decide +kernel
    · rw [hT]
      rcases hf with rfl | rfl <;>
      · refine .ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl)
          (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_
          (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_
          (.ptr (PtrParam.x86 rfl rfl rfl) .nil))))
        all_goals simp only [Fits, ↓reduceIte]; omega
    · rw [hAu]
      refine argsOK_self (u := 0) (tcnode_match NL) ?_ ?_
      · simp only [Linked.enumRel, e0, ite_true, List.map_cons, List.map_nil, Ast.Expr.ty]
        rcases hf with rfl | rfl <;> decide +kernel
      · rcases hf with rfl | rfl <;>
        · simp only [List.length_map, Array.length_toList, List.length_cons, List.length_nil]; decide +kernel
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact hbl | exact hbp | exact hbt | simp [Passable, Val.Indet]

/-- The local `x`'s block is its slot's (`SlotOK.loc`). -/
theorem locals_of_look {heap : Bool} (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) :
    A.locals x = some s.b := by
  obtain ⟨hs, hx⟩ := lookL_mem hl
  have := (hF.base.slots s hs).loc
  rwa [hx] at this

theorem fitsI {x : Int} (h1 : -2147483648 ≤ x) (h2 : x < 2147483648) : Fits true 4 x := by
  simp only [Fits, ite_true]
  have h31 : (2 : Int) ^ (8 * 4 - 1) = 2147483648 := rfl
  rw [h31]; exact ⟨h1, h2⟩

/-- `-1`, the frontend's `- 1`. -/
theorem pv_negOne {X : Ctx} {m : Mem} {t : QualType} {l l' : SrcPos} (ht : t = fp0.ty3) :
    pureVal X m (.mk (.unary .neg (.signed 32) (.mk (.intConst 1) t .rvalue l)) t .rvalue l') = some (-1) := by
  subst ht; simp only [pureVal]; first | rfl | decide | exact ⟨rfl, by decide⟩

/-- **`maketargetcell(g,lab,ptn,level,tcell,&tcellsize,&tc,tc_level,digraph,hint,dispatch.targetcell,M,n);`**
at `firstpathnode0`'s types, the `hint` argument `a`, `d` positions longer
than `-1`'s (nauty.c:612 and othernode0's 804 with `-1`, 799 with
`firsttc[level]`). -/
noncomputable abbrev callMtcG (p : Nat → SrcPos) (i d : Nat) (an : Ast.ExprNode) : Stmt :=
  let rd (x : String) (t : QualType) (j : Nat) : Ast.Expr :=
    .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue (p j)) false false []) t .rvalue (p (j + 1))
  let rg (x : String) (t : QualType) (j : Nat) : Ast.Expr :=
    .mk (.conv .lvalue (.mk (.var (.global x)) t .lvalue (p j)) false false []) t .rvalue (p (j + 1))
  .expr (.mk (.call (.mk (.conv .functionDecay (.mk (.var (.global "maketargetcell")) fp0.ty29 .lvalue (p i))
      false false []) fp0.ty30 .rvalue (p (i + 1)))
    #[rg "g" fp0.ty21 (i + 2), rd "lab" fp0.ty22 (i + 4), rd "ptn" fp0.ty22 (i + 6), rd "level" fp0.ty3 (i + 8),
      rd "tcell" fp0.ty9 (i + 10),
      .mk (.addrOf (.mk (.var (.local "tcellsize")) fp0.ty3 .lvalue (p (i + 12)))) fp0.ty22 .rvalue (p (i + 13)),
      .mk (.addrOf (.mk (.var (.local "tc")) fp0.ty3 .lvalue (p (i + 14)))) fp0.ty22 .rvalue (p (i + 15)),
      rg "tc_level" fp0.ty3 (i + 16), rg "digraph" fp0.ty26 (i + 18), .mk an fp0.ty3 .rvalue (p (i + 21 + d)),
      .mk (.conv .lvalue (.mk (.member (.mk (.var (.global "dispatch")) fp0.ty23 .lvalue (p (i + 22 + d))) 41 6)
        fp0.ty31 .lvalue (p (i + 23 + d))) false false []) fp0.ty31 .rvalue (p (i + 24 + d)),
      rg "m" fp0.ty3 (i + 25 + d), rg "n" fp0.ty3 (i + 27 + d)]
    (.mk fp0.ty16 [fp0.ty21, fp0.ty22, fp0.ty22, fp0.ty3, fp0.ty9, fp0.ty22, fp0.ty22, fp0.ty3, fp0.ty26, fp0.ty3,
      fp0.ty31, fp0.ty3, fp0.ty3] false true) false) fp0.ty16 .rvalue (p (i + 29 + d)))

/-- `maketargetcell(…,-1,…);` (nauty.c:612, 804). -/
noncomputable abbrev callMtc (p : Nat → SrcPos) (i : Nat) : Stmt :=
  callMtcG p i 0 (.unary .neg (.signed 32) (.mk (.intConst 1) fp0.ty3 .rvalue (p (i + 20))))

/-- **`arr[x]`** for a static `int *arr` and an `int` slot `x`, the
frontend's `*(arr + x)`, at positions `j` to `j + 6`. -/
noncomputable abbrev elemNode (p : Nat → SrcPos) (arr x : String) (j : Nat) : Ast.ExprNode :=
  .conv .lvalue (.mk (.deref (.mk (.ptrAdd
      (.mk (.conv .lvalue (.mk (.var (.global arr)) fp0.ty22 .lvalue (p j)) false false []) fp0.ty22 .rvalue (p (j + 1)))
      (.mk (.conv .lvalue (.mk (.var (.local x)) fp0.ty3 .lvalue (p (j + 2))) false false []) fp0.ty3 .rvalue (p (j + 3)))
      4 false) fp0.ty22 .rvalue (p (j + 4))) true) fp0.ty3 .lvalue (p (j + 5))) false false []

/-- `arr[x]` as an expression, at positions `j` to `j + 6`. -/
noncomputable abbrev elemAt (p : Nat → SrcPos) (arr x : String) (j : Nat) : Ast.Expr :=
  .mk (elemNode p arr x j) fp0.ty3 .rvalue (p (j + 6))

/-- **`arr[x]` reads the heap**: `arr` a static holding the start of a
block live for at least `4 * x + 4`... bytes, `x` an `int` slot, the cell
at `4 * x` the integer `z` (in the frame's memory). -/
theorem pv_elemAt (hT : L.target = Target.x86_64_linux) {heap : Bool} (hF : FrB heap L m₀ A S M)
    (hu : L.units[A.unit]? = some nauty) {arr x : String} {bs ba : BlockId}
    (hs : SOK L A nauty m₀ arr bs) (hp : Spec.PtrAt m₀ bs 0 (.blk ba 0 .whole))
    {sx : BlockId} {v : Nat} (hx : look S x = some ⟨x, sx, .int 4 true 4, .int v⟩)
    {sz al : Nat} (hL : Spec.LiveAt M ba sz al) (hk : 4 * v ≤ sz) {z : Int}
    (hc : cellValAt M ba (4 * v) 4 true 4 = some z) (p : Nat → SrcPos) (j : Nat) :
    pureVal ⟨L, A⟩ M (elemAt p arr x j) = some z := by
  have h1 : ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.global arr)) fp0.ty22 .lvalue (p j)) false false [])
      fp0.ty22 .rvalue (p (j + 1))) = some (.blk ba 0 .whole) :=
    pv_staticPtr hF hu hs hp rfl (by rw [hT]; rfl) (.inl rfl)
  have h2 : pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local x)) fp0.ty3 .lvalue (p (j + 2))) false false [])
      fp0.ty3 .rvalue (p (j + 3))) = some (v : Int) :=
    hF.pureVal hx rfl rfl ⟨rfl, by rw [hT]; rfl⟩
  obtain ⟨blk, hb, ha, ho, hsz, -⟩ := hL
  have h3 := ptrVal_ptrAdd (sz := 4) (pt := fp0.ty22) (cat := .rvalue) (l := p (j + 4)) h1 h2 hb ha ho (by omega)
    (by omega) (by omega)
  unfold elemAt elemNode
  rw [pureVal_derefInt (ty := fp0.ty3) rfl (by first | rfl | decide | simp [volFree, namedObj, ptrObj, pendAcc]) h3
    (by rw [hT]; rfl)]
  have he : (((0 : Nat) : Int) + (v : Int) * ((4 : Nat) : Int)).toNat = 4 * v := by omega
  rw [he]; exact hc

theorem L612_eq (p : Nat → SrcPos) : fp0.L612 p = callMtc p 175 := rfl

/-- **`maketargetcell(…);`** (`callMtc`) over the caller's heap-mode frame:
the statics `g`, `tc_level`, `digraph`, `m`, `n` and `dispatch.targetcell`
(offset 48 of the 88-byte `dispatch`) read from the frame's entry memory,
`lab`, `ptn`, `tcell` pointer slots, `level` an integer slot, and the
addresses of the slots `tcellsize` and `tc`. -/
theorem reach_callMtcG (NL : NautyLink L) (hAu : A.unit = uNauty) (hF : FrB true L m₀ A S M)
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : VCG.OpenSpec L E I W uNautil (fd uNautil "maketargetcell") (fb uNautil "maketargetcell") Pre Post)
    (hstk : Internal stk) (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hfn : FnBlock M (NL.blk uNautil "maketargetcell") uNautil "maketargetcell")
    (hnr : ¬ L.NoreturnFn (fd uNautil "maketargetcell"))
    {sl sp s1 st bl bp bt : BlockId} {ssz stc : Slot} {level : Nat}
    (hlab : look S "lab" = some ⟨"lab", sl, .ptr, .ptr (.blk bl 0 .whole)⟩)
    (hptn : look S "ptn" = some ⟨"ptn", sp, .ptr, .ptr (.blk bp 0 .whole)⟩)
    (hlev : look S "level" = some ⟨"level", s1, .int 4 true 4, .int level⟩) (hlv : level < 2 ^ 31)
    (htcell : look S "tcell" = some ⟨"tcell", st, .ptr, .ptr (.blk bt 0 .whole)⟩)
    (hsz : look S "tcellsize" = some ssz) (htc : look S "tc" = some stc)
    {bgs bg btl bdg bm bn bd btc : BlockId} {ztl zdg zm zn : Int}
    (hsg : SOK L A nauty m₀ "g" bgs) (hpg : Spec.PtrAt m₀ bgs 0 (.blk bg 0 .whole))
    (hstl : SOK L A nauty m₀ "tc_level" btl) (htl : IntAt m₀ btl 0 ztl) (hztl : Fits true 4 ztl)
    (hsdg : SOK L A nauty m₀ "digraph" bdg) (hdg : IntAt m₀ bdg 0 zdg) (hzdg : Fits true 4 zdg)
    (hsm : SOK L A nauty m₀ "m" bm) (hm : IntAt m₀ bm 0 zm) (hzm : Fits true 4 zm)
    (hsn : SOK L A nauty m₀ "n" bn) (hn : IntAt m₀ bn 0 zn) (hzn : Fits true 4 zn)
    (hsd : SOK L A nauty m₀ "dispatch" bd) (hLd : Spec.LiveObj m₀ bd 88) (hpd : Spec.PtrAt m₀ bd 48 (.blk btc 0 .whole))
    (hbg : M.isAlive bg) (hbl : M.isAlive bl) (hbp : M.isAlive bp) (hbt : M.isAlive bt) (hbsz : M.isAlive ssz.b)
    (hbtc' : M.isAlive stc.b) (hbtc : M.isAlive btc)
    (p : Nat → SrcPos) (i d : Nat) {an : Ast.ExprNode} {zh : Int}
    (hza : pureVal ⟨L, A⟩ M (.mk an fp0.ty3 .rvalue (p (i + 21 + d))) = some zh) (hzh : Fits true 4 zh)
    (hpre : Pre log [pb bg, pb bl, pb bp, iv level, pb bt, pb ssz.b, pb stc.b, iv ztl, iv zdg, iv zh, pb btc, iv zm,
      iv zn] M)
    (hsc : ∀ w log' M', Post log [pb bg, pb bl, pb bp, iv level, pb bt, pb ssz.b, pb stc.b, iv ztl, iv zdg, iv zh,
      pb btc, iv zm, iv zn] M w log' M' → ScalarVal w)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log [pb bg, pb bl, pb bp, iv level, pb bt, pb ssz.b, pb stc.b, iv ztl,
      iv zdg, iv zh, pb btc, iv zm, iv zn] M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (hI : I (.stmt (callMtcG p i d an) k A stk M, log))
    (h : ∀ w log' M' cs, Post log [pb bg, pb bl, pb bp, iv level, pb bt, pb ssz.b, pb stc.b, iv ztl, iv zdg, iv zh,
      pb btc, iv zm, iv zn] M w log' M' →
      KeepsOn M M' bs cs → FrB true L (overlay m₀ M' bs cs) A (forget S bs) M' → I (.stmt .null k A stk M', log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (callMtcG p i d an) k A stk M, log) := by
  have hT := NL.target
  have h0n : L.units[0]? = some nauty := NL.units _ _ rfl
  have h1n : L.units[1]? = some nautil := NL.units _ _ rfl
  have hu : L.units[A.unit]? = some nauty := by rw [hAu]; exact h0n
  have e0 : L.enumInt 0 = enumKind nauty.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h0n]
  have e1 : L.enumInt 1 = enumKind nautil.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h1n]
  have hr : L.resolve A.unit "maketargetcell" = some (NL.blk uNautil "maketargetcell") := by
    rw [hAu]; exact resolve_nautil_fn NL (by simp)
  refine reach_vcg_callGStmt (sym := "maketargetcell") (bg := NL.blk uNautil "maketargetcell")
    (vs := [pb bg, pb bl, pb bp, iv level, pb bt, pb ssz.b, pb stc.b, iv ztl, iv zdg, iv zh, pb btc, iv zm, iv zn])
    hF hS hstk ?cok hIK hK hI hpre hsc ?cfn ?cargs bs hPK h
  case cargs =>
    show argVals _ _ [_, _, _, _, _, _, _, _, _, _, _, _, _] = _
    have hdm : ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.member (.mk (.var (.global "dispatch")) fp0.ty23 .lvalue
        (p (i + 22 + d))) 41 6) fp0.ty31 .lvalue (p (i + 23 + d))) false false []) fp0.ty31 .rvalue (p (i + 24 + d))) =
        some (.blk btc 0 .whole) :=
      pv_staticMember (o := 48) (sz := 88) hF hsd (by unfold Linked.comps; rw [hu]; rfl)
        (by unfold Linked.comps; rw [hu]; rfl) (by omega) hLd hpd rfl (by rw [hT]; rfl) (.inr rfl) (by simp only [volFree, namedObj, Linked.comps, hu]; rfl)
    exact argVals_cons' (argVal_of_ptrVal (pv_staticPtr hF hu hsg hpg rfl (by rw [hT]; rfl) (.inl rfl)))
      (argVals_cons' (argVal_of_ptrVal (hF.ptrVal hlab rfl rfl ⟨rfl, by rw [hT]; rfl⟩))
      (argVals_cons' (argVal_of_ptrVal (hF.ptrVal hptn rfl rfl ⟨rfl, by rw [hT]; rfl⟩))
      (argVals_cons' (argVal_of_pureVal (hF.pureVal hlev rfl rfl ⟨rfl, by rw [hT]; rfl⟩))
      (argVals_cons' (argVal_of_ptrVal (hF.ptrVal htcell rfl rfl ⟨rfl, by rw [hT]; rfl⟩))
      (argVals_cons' (argVal_addrLocal (locals_of_look hF hsz))
      (argVals_cons' (argVal_addrLocal (locals_of_look hF htc))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hstl htl rfl))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsdg hdg rfl))
      (argVals_cons' (argVal_of_pureVal hza)
      (argVals_cons' (argVal_of_ptrVal hdm)
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsm hm rfl))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsn hn rfl)) rfl))))))))))))
  case cfn =>
    have hloc : VerifiedCC.Logic.locVal ⟨L, A⟩ M (.mk (.var (.global "maketargetcell")) fp0.ty29 .lvalue (p i)) =
        some (.blk (NL.blk uNautil "maketargetcell") 0 .whole) := by
      simp only [VerifiedCC.Logic.locVal, refBlock, hr, Option.map_some]
    exact .dsrc (.inl ⟨_, _, _, rfl⟩) hloc (.src (good_of_locVal hloc))
  case cok =>
    refine ⟨⟨NL.defn _ _ _ rfl (by decide +kernel), by decide +kernel, ?_, by decide +kernel, ?_, hnr⟩,
      ?_, ?_, hF.base.ok, hfn, ?_⟩
    · rw [hAu]
      refine Linked.compatTy_none ?_
      show tyCompatIn _ (L.enumRel 1 0) _ _ = true
      simp only [Linked.enumRel, Linked.enums, h0n, h1n, e0, e1]
      decide +kernel
    · simp only [Linked.comps, Linked.enums, hT, show uNautil = 1 from rfl, h1n]
      decide +kernel
    · rw [hT]
      refine .ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl)
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_
        (.ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl)
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hztl
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzdg
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzh
        (.ptr (PtrParam.x86 rfl rfl rfl)
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzm
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzn .nil))))))))))))
      exact fitsI (by omega) (by omega)
    · rw [hAu]
      first
        | refine argsOK_none (u₁ := 0) (u₂ := 1) ?_ ?_
        | refine argsOK_none (u₁ := 1) (u₂ := 0) ?_ ?_
      · simp only [Linked.enumRel, Linked.enums, h0n, h1n, e0, e1, List.map_cons,
          List.map_nil, Ast.Expr.ty]
        decide +kernel
      · simp only [List.length_map, Array.length_toList, List.length_cons, List.length_nil]
        decide +kernel
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact hbg | exact hbl | exact hbp | exact hbt | exact hbsz | exact hbtc' | exact hbtc
        | simp [Passable, Val.Indet]

/-- **`maketargetcell(…,-1,…);`** (`callMtc`, nauty.c:612, 804): `reach_callMtcG` at `-1`. -/
theorem reach_callMtc (NL : NautyLink L) (hAu : A.unit = uNauty) (hF : FrB true L m₀ A S M)
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : VCG.OpenSpec L E I W uNautil (fd uNautil "maketargetcell") (fb uNautil "maketargetcell") Pre Post)
    (hstk : Internal stk) (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hfn : FnBlock M (NL.blk uNautil "maketargetcell") uNautil "maketargetcell")
    (hnr : ¬ L.NoreturnFn (fd uNautil "maketargetcell"))
    {sl sp s1 st bl bp bt : BlockId} {ssz stc : Slot} {level : Nat}
    (hlab : look S "lab" = some ⟨"lab", sl, .ptr, .ptr (.blk bl 0 .whole)⟩)
    (hptn : look S "ptn" = some ⟨"ptn", sp, .ptr, .ptr (.blk bp 0 .whole)⟩)
    (hlev : look S "level" = some ⟨"level", s1, .int 4 true 4, .int level⟩) (hlv : level < 2 ^ 31)
    (htcell : look S "tcell" = some ⟨"tcell", st, .ptr, .ptr (.blk bt 0 .whole)⟩)
    (hsz : look S "tcellsize" = some ssz) (htc : look S "tc" = some stc)
    {bgs bg btl bdg bm bn bd btc : BlockId} {ztl zdg zm zn : Int}
    (hsg : SOK L A nauty m₀ "g" bgs) (hpg : Spec.PtrAt m₀ bgs 0 (.blk bg 0 .whole))
    (hstl : SOK L A nauty m₀ "tc_level" btl) (htl : IntAt m₀ btl 0 ztl) (hztl : Fits true 4 ztl)
    (hsdg : SOK L A nauty m₀ "digraph" bdg) (hdg : IntAt m₀ bdg 0 zdg) (hzdg : Fits true 4 zdg)
    (hsm : SOK L A nauty m₀ "m" bm) (hm : IntAt m₀ bm 0 zm) (hzm : Fits true 4 zm)
    (hsn : SOK L A nauty m₀ "n" bn) (hn : IntAt m₀ bn 0 zn) (hzn : Fits true 4 zn)
    (hsd : SOK L A nauty m₀ "dispatch" bd) (hLd : Spec.LiveObj m₀ bd 88) (hpd : Spec.PtrAt m₀ bd 48 (.blk btc 0 .whole))
    (hbg : M.isAlive bg) (hbl : M.isAlive bl) (hbp : M.isAlive bp) (hbt : M.isAlive bt) (hbsz : M.isAlive ssz.b)
    (hbtc' : M.isAlive stc.b) (hbtc : M.isAlive btc)
    (hpre : Pre log [pb bg, pb bl, pb bp, iv level, pb bt, pb ssz.b, pb stc.b, iv ztl, iv zdg, iv (-1), pb btc, iv zm,
      iv zn] M)
    (hsc : ∀ w log' M', Post log [pb bg, pb bl, pb bp, iv level, pb bt, pb ssz.b, pb stc.b, iv ztl, iv zdg, iv (-1),
      pb btc, iv zm, iv zn] M w log' M' → ScalarVal w)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log [pb bg, pb bl, pb bp, iv level, pb bt, pb ssz.b, pb stc.b, iv ztl,
      iv zdg, iv (-1), pb btc, iv zm, iv zn] M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (p : Nat → SrcPos) (i : Nat) (hI : I (.stmt (callMtc p i) k A stk M, log))
    (h : ∀ w log' M' cs, Post log [pb bg, pb bl, pb bp, iv level, pb bt, pb ssz.b, pb stc.b, iv ztl, iv zdg, iv (-1),
      pb btc, iv zm, iv zn] M w log' M' →
      KeepsOn M M' bs cs → FrB true L (overlay m₀ M' bs cs) A (forget S bs) M' → I (.stmt .null k A stk M', log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (callMtc p i) k A stk M, log) :=
  reach_callMtcG NL hAu hF hS hstk hIK hK hfn hnr hlab hptn hlev hlv htcell hsz htc hsg hpg hstl htl hztl hsdg hdg
    hzdg hsm hm hzm hsn hn hzn hsd hLd hpd hbg hbl hbp hbt hbsz hbtc' hbtc p i 0 (pv_negOne rfl)
    (fitsI (by omega) (by omega)) hpre hsc bs hPK hI h

/-- **`doref(g,lab,ptn,level,&numcells,&qinvar,workperm,active,&refcode,dispatch.refine,invarproc,
mininvarlevel,maxinvarlevel,invararg,digraph,M,n);`** at `firstpathnode0`'s types (nauty.c:591). -/
noncomputable abbrev callDoref (p : Nat → SrcPos) (i : Nat) : Stmt :=
  let rd (x : String) (t : QualType) (j : Nat) : Ast.Expr :=
    .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue (p j)) false false []) t .rvalue (p (j + 1))
  let rg (x : String) (t : QualType) (j : Nat) : Ast.Expr :=
    .mk (.conv .lvalue (.mk (.var (.global x)) t .lvalue (p j)) false false []) t .rvalue (p (j + 1))
  let ad (x : String) (j : Nat) : Ast.Expr :=
    .mk (.addrOf (.mk (.var (.local x)) fp0.ty3 .lvalue (p j))) fp0.ty22 .rvalue (p (j + 1))
  .expr (.mk (.call (.mk (.conv .functionDecay (.mk (.var (.global "doref")) fp0.ty19 .lvalue (p i))
      false false []) fp0.ty20 .rvalue (p (i + 1)))
    #[rg "g" fp0.ty21 (i + 2), rd "lab" fp0.ty22 (i + 4), rd "ptn" fp0.ty22 (i + 6), rd "level" fp0.ty3 (i + 8),
      ad "numcells" (i + 10), ad "qinvar" (i + 12), rg "workperm" fp0.ty22 (i + 14), rg "active" fp0.ty9 (i + 16),
      ad "refcode" (i + 18),
      .mk (.conv .lvalue (.mk (.member (.mk (.var (.global "dispatch")) fp0.ty23 .lvalue (p (i + 20))) 41 3) fp0.ty24
        .lvalue (p (i + 21))) false false []) fp0.ty24 .rvalue (p (i + 22)),
      rg "invarproc" fp0.ty25 (i + 23), rg "mininvarlevel" fp0.ty3 (i + 25), rg "maxinvarlevel" fp0.ty3 (i + 27),
      rg "invararg" fp0.ty3 (i + 29), rg "digraph" fp0.ty26 (i + 31), rg "m" fp0.ty3 (i + 33),
      rg "n" fp0.ty3 (i + 35)]
    (.mk fp0.ty16 [fp0.ty21, fp0.ty22, fp0.ty22, fp0.ty3, fp0.ty22, fp0.ty22, fp0.ty22, fp0.ty9, fp0.ty22, fp0.ty24,
      fp0.ty25, fp0.ty3, fp0.ty3, fp0.ty3, fp0.ty26, fp0.ty3, fp0.ty3] false true) false) fp0.ty16 .rvalue (p (i + 37)))

theorem L591_eq (p : Nat → SrcPos) : fp0.L591 p = callDoref p 81 := rfl

/-- **`doref(…);`** (`callDoref`) over the caller's heap-mode frame: the
statics `g`, `workperm`, `active`, `invarproc`, `mininvarlevel`,
`maxinvarlevel`, `invararg`, `digraph`, `m`, `n` and `dispatch.refine`
(offset 24 of the 88-byte `dispatch`) read from the frame's entry memory,
`lab`, `ptn` pointer slots, `level` an integer slot, and the addresses of
the slots `numcells`, `qinvar` and `refcode`. -/
theorem reach_callDoref (NL : NautyLink L) (hAu : A.unit = uNauty) (hF : FrB true L m₀ A S M)
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : VCG.OpenSpec L E I W uNautil (fd uNautil "doref") (fb uNautil "doref") Pre Post)
    (hstk : Internal stk) (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hfn : FnBlock M (NL.blk uNautil "doref") uNautil "doref")
    (hnr : ¬ L.NoreturnFn (fd uNautil "doref"))
    {sl sp s1 bl bp : BlockId} {snc sqi src : Slot} {level : Nat}
    (hlab : look S "lab" = some ⟨"lab", sl, .ptr, .ptr (.blk bl 0 .whole)⟩)
    (hptn : look S "ptn" = some ⟨"ptn", sp, .ptr, .ptr (.blk bp 0 .whole)⟩)
    (hlev : look S "level" = some ⟨"level", s1, .int 4 true 4, .int level⟩) (hlv : level < 2 ^ 31)
    (hnc : look S "numcells" = some snc) (hqi : look S "qinvar" = some sqi) (hrc : look S "refcode" = some src)
    {bgs bg bws bw bas ba bip bmn bmx bia bdg bm bn bd brf : BlockId} {qip : Ptr} {zmn zmx zia zdg zm zn : Int}
    (hsg : SOK L A nauty m₀ "g" bgs) (hpg : Spec.PtrAt m₀ bgs 0 (.blk bg 0 .whole))
    (hsw : SOK L A nauty m₀ "workperm" bws) (hpw : Spec.PtrAt m₀ bws 0 (.blk bw 0 .whole))
    (hsa : SOK L A nauty m₀ "active" bas) (hpa : Spec.PtrAt m₀ bas 0 (.blk ba 0 .whole))
    (hsip : SOK L A nauty m₀ "invarproc" bip) (hpip : Spec.PtrAt m₀ bip 0 qip)
    (hsmn : SOK L A nauty m₀ "mininvarlevel" bmn) (hmn : IntAt m₀ bmn 0 zmn) (hzmn : Fits true 4 zmn)
    (hsmx : SOK L A nauty m₀ "maxinvarlevel" bmx) (hmx : IntAt m₀ bmx 0 zmx) (hzmx : Fits true 4 zmx)
    (hsia : SOK L A nauty m₀ "invararg" bia) (hia : IntAt m₀ bia 0 zia) (hzia : Fits true 4 zia)
    (hsdg : SOK L A nauty m₀ "digraph" bdg) (hdg : IntAt m₀ bdg 0 zdg) (hzdg : Fits true 4 zdg)
    (hsm : SOK L A nauty m₀ "m" bm) (hm : IntAt m₀ bm 0 zm) (hzm : Fits true 4 zm)
    (hsn : SOK L A nauty m₀ "n" bn) (hn : IntAt m₀ bn 0 zn) (hzn : Fits true 4 zn)
    (hsd : SOK L A nauty m₀ "dispatch" bd) (hLd : Spec.LiveObj m₀ bd 88) (hpd : Spec.PtrAt m₀ bd 24 (.blk brf 0 .whole))
    (hbg : M.isAlive bg) (hbl : M.isAlive bl) (hbp : M.isAlive bp) (hbnc : M.isAlive snc.b)
    (hbqi : M.isAlive sqi.b) (hbw : M.isAlive bw) (hba : M.isAlive ba) (hbrc : M.isAlive src.b)
    (hbrf : M.isAlive brf) (hqip : M.LivePtr (M.norm qip))
    (hpre : Pre log [pb bg, pb bl, pb bp, iv level, pb snc.b, pb sqi.b, pb bw, pb ba, pb src.b, pb brf, .ptr qip,
      iv zmn, iv zmx, iv zia, iv zdg, iv zm, iv zn] M)
    (hsc : ∀ w log' M', Post log [pb bg, pb bl, pb bp, iv level, pb snc.b, pb sqi.b, pb bw, pb ba, pb src.b, pb brf,
      .ptr qip, iv zmn, iv zmx, iv zia, iv zdg, iv zm, iv zn] M w log' M' → ScalarVal w)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log [pb bg, pb bl, pb bp, iv level, pb snc.b, pb sqi.b, pb bw, pb ba,
      pb src.b, pb brf, .ptr qip, iv zmn, iv zmx, iv zia, iv zdg, iv zm, iv zn] M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (p : Nat → SrcPos) (i : Nat) (hI : I (.stmt (callDoref p i) k A stk M, log))
    (h : ∀ w log' M' cs, Post log [pb bg, pb bl, pb bp, iv level, pb snc.b, pb sqi.b, pb bw, pb ba, pb src.b, pb brf,
      .ptr qip, iv zmn, iv zmx, iv zia, iv zdg, iv zm, iv zn] M w log' M' →
      KeepsOn M M' bs cs → FrB true L (overlay m₀ M' bs cs) A (forget S bs) M' → I (.stmt .null k A stk M', log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (callDoref p i) k A stk M, log) := by
  have hT := NL.target
  have h0n : L.units[0]? = some nauty := NL.units _ _ rfl
  have h1n : L.units[1]? = some nautil := NL.units _ _ rfl
  have hu : L.units[A.unit]? = some nauty := by rw [hAu]; exact h0n
  have e0 : L.enumInt 0 = enumKind nauty.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h0n]
  have e1 : L.enumInt 1 = enumKind nautil.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h1n]
  have hr : L.resolve A.unit "doref" = some (NL.blk uNautil "doref") := by
    rw [hAu]; exact resolve_nautil_fn NL (by simp)
  refine reach_vcg_callGStmt (sym := "doref") (bg := NL.blk uNautil "doref")
    (vs := [pb bg, pb bl, pb bp, iv level, pb snc.b, pb sqi.b, pb bw, pb ba, pb src.b, pb brf, .ptr qip,
      iv zmn, iv zmx, iv zia, iv zdg, iv zm, iv zn])
    hF hS hstk ?cok hIK hK hI hpre hsc ?cfn ?cargs bs hPK h
  case cargs =>
    show argVals _ _ [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] = _
    have hdm : ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.member (.mk (.var (.global "dispatch")) fp0.ty23 .lvalue
        (p (i + 20))) 41 3) fp0.ty24 .lvalue (p (i + 21))) false false []) fp0.ty24 .rvalue (p (i + 22))) =
        some (.blk brf 0 .whole) :=
      pv_staticMember (o := 24) (sz := 88) hF hsd (by unfold Linked.comps; rw [hu]; rfl)
        (by unfold Linked.comps; rw [hu]; rfl) (by omega) hLd hpd rfl (by rw [hT]; rfl) (.inr rfl)
        (by simp only [volFree, namedObj, Linked.comps, hu]; rfl)
    exact argVals_cons' (argVal_of_ptrVal (pv_staticPtr hF hu hsg hpg rfl (by rw [hT]; rfl) (.inl rfl)))
      (argVals_cons' (argVal_of_ptrVal (hF.ptrVal hlab rfl rfl ⟨rfl, by rw [hT]; rfl⟩))
      (argVals_cons' (argVal_of_ptrVal (hF.ptrVal hptn rfl rfl ⟨rfl, by rw [hT]; rfl⟩))
      (argVals_cons' (argVal_of_pureVal (hF.pureVal hlev rfl rfl ⟨rfl, by rw [hT]; rfl⟩))
      (argVals_cons' (argVal_addrLocal (locals_of_look hF hnc))
      (argVals_cons' (argVal_addrLocal (locals_of_look hF hqi))
      (argVals_cons' (argVal_of_ptrVal (pv_staticPtr hF hu hsw hpw rfl (by rw [hT]; rfl) (.inl rfl)))
      (argVals_cons' (argVal_of_ptrVal (pv_staticPtr hF hu hsa hpa rfl (by rw [hT]; rfl) (.inl rfl)))
      (argVals_cons' (argVal_addrLocal (locals_of_look hF hrc))
      (argVals_cons' (argVal_of_ptrVal hdm)
      (argVals_cons' (argVal_of_ptrVal (pv_staticPtr hF hu hsip hpip rfl (by rw [hT]; rfl) (.inr rfl)))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsmn hmn rfl))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsmx hmx rfl))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsia hia rfl))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsdg hdg rfl))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsm hm rfl))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsn hn rfl)) rfl))))))))))))))))
  case cfn =>
    have hloc : VerifiedCC.Logic.locVal ⟨L, A⟩ M (.mk (.var (.global "doref")) fp0.ty19 .lvalue (p i)) =
        some (.blk (NL.blk uNautil "doref") 0 .whole) := by
      simp only [VerifiedCC.Logic.locVal, refBlock, hr, Option.map_some]
    exact .dsrc (.inl ⟨_, _, _, rfl⟩) hloc (.src (good_of_locVal hloc))
  case cok =>
    refine ⟨⟨NL.defn _ _ _ rfl (by decide +kernel), by decide +kernel, ?_, by decide +kernel, ?_, hnr⟩,
      ?_, ?_, hF.base.ok, hfn, ?_⟩
    · rw [hAu]
      refine Linked.compatTy_none ?_
      show tyCompatIn _ (L.enumRel 1 0) _ _ = true
      simp only [Linked.enumRel, Linked.enums, h0n, h1n, e0, e1]
      decide +kernel
    · simp only [Linked.comps, Linked.enums, hT, show uNautil = 1 from rfl, h1n]
      decide +kernel
    · rw [hT]
      refine .ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl)
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_
        (.ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl)
        (.ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl)
        (.ptr (PtrParam.x86 rfl rfl rfl)
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzmn
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzmx
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzia
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzdg
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzm
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzn .nil))))))))))))))))
      exact fitsI (by omega) (by omega)
    · rw [hAu]
      first
        | refine argsOK_none (u₁ := 0) (u₂ := 1) ?_ ?_
        | refine argsOK_none (u₁ := 1) (u₂ := 0) ?_ ?_
      · simp only [Linked.enumRel, Linked.enums, h0n, h1n, e0, e1, List.map_cons,
          List.map_nil, Ast.Expr.ty]
        decide +kernel
      · simp only [List.length_map, Array.length_toList, List.length_cons, List.length_nil]
        decide +kernel
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact hbg | exact hbl | exact hbp | exact hbnc | exact hbqi | exact hbw | exact hba | exact hbrc
        | exact hbrf | exact hqip
        | simp [Passable, Val.Indet]

/-- **nauty.c:591, `doref(…);`** (`reach_callDoref`). -/
theorem reach_591 (NL : NautyLink L) (hAu : A.unit = uNauty) (hF : FrB true L m₀ A S M)
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : VCG.OpenSpec L E I W uNautil (fd uNautil "doref") (fb uNautil "doref") Pre Post)
    (hstk : Internal stk) (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hfn : FnBlock M (NL.blk uNautil "doref") uNautil "doref")
    (hnr : ¬ L.NoreturnFn (fd uNautil "doref"))
    {sl sp s1 bl bp : BlockId} {snc sqi src : Slot} {level : Nat}
    (hlab : look S "lab" = some ⟨"lab", sl, .ptr, .ptr (.blk bl 0 .whole)⟩)
    (hptn : look S "ptn" = some ⟨"ptn", sp, .ptr, .ptr (.blk bp 0 .whole)⟩)
    (hlev : look S "level" = some ⟨"level", s1, .int 4 true 4, .int level⟩) (hlv : level < 2 ^ 31)
    (hnc : look S "numcells" = some snc) (hqi : look S "qinvar" = some sqi) (hrc : look S "refcode" = some src)
    {bgs bg bws bw bas ba bip bmn bmx bia bdg bm bn bd brf : BlockId} {qip : Ptr} {zmn zmx zia zdg zm zn : Int}
    (hsg : SOK L A nauty m₀ "g" bgs) (hpg : Spec.PtrAt m₀ bgs 0 (.blk bg 0 .whole))
    (hsw : SOK L A nauty m₀ "workperm" bws) (hpw : Spec.PtrAt m₀ bws 0 (.blk bw 0 .whole))
    (hsa : SOK L A nauty m₀ "active" bas) (hpa : Spec.PtrAt m₀ bas 0 (.blk ba 0 .whole))
    (hsip : SOK L A nauty m₀ "invarproc" bip) (hpip : Spec.PtrAt m₀ bip 0 qip)
    (hsmn : SOK L A nauty m₀ "mininvarlevel" bmn) (hmn : IntAt m₀ bmn 0 zmn) (hzmn : Fits true 4 zmn)
    (hsmx : SOK L A nauty m₀ "maxinvarlevel" bmx) (hmx : IntAt m₀ bmx 0 zmx) (hzmx : Fits true 4 zmx)
    (hsia : SOK L A nauty m₀ "invararg" bia) (hia : IntAt m₀ bia 0 zia) (hzia : Fits true 4 zia)
    (hsdg : SOK L A nauty m₀ "digraph" bdg) (hdg : IntAt m₀ bdg 0 zdg) (hzdg : Fits true 4 zdg)
    (hsm : SOK L A nauty m₀ "m" bm) (hm : IntAt m₀ bm 0 zm) (hzm : Fits true 4 zm)
    (hsn : SOK L A nauty m₀ "n" bn) (hn : IntAt m₀ bn 0 zn) (hzn : Fits true 4 zn)
    (hsd : SOK L A nauty m₀ "dispatch" bd) (hLd : Spec.LiveObj m₀ bd 88) (hpd : Spec.PtrAt m₀ bd 24 (.blk brf 0 .whole))
    (hbg : M.isAlive bg) (hbl : M.isAlive bl) (hbp : M.isAlive bp) (hbnc : M.isAlive snc.b)
    (hbqi : M.isAlive sqi.b) (hbw : M.isAlive bw) (hba : M.isAlive ba) (hbrc : M.isAlive src.b)
    (hbrf : M.isAlive brf) (hqip : M.LivePtr (M.norm qip))
    (hpre : Pre log [pb bg, pb bl, pb bp, iv level, pb snc.b, pb sqi.b, pb bw, pb ba, pb src.b, pb brf, .ptr qip,
      iv zmn, iv zmx, iv zia, iv zdg, iv zm, iv zn] M)
    (hsc : ∀ w log' M', Post log [pb bg, pb bl, pb bp, iv level, pb snc.b, pb sqi.b, pb bw, pb ba, pb src.b, pb brf,
      .ptr qip, iv zmn, iv zmx, iv zia, iv zdg, iv zm, iv zn] M w log' M' → ScalarVal w)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log [pb bg, pb bl, pb bp, iv level, pb snc.b, pb sqi.b, pb bw, pb ba,
      pb src.b, pb brf, .ptr qip, iv zmn, iv zmx, iv zia, iv zdg, iv zm, iv zn] M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (p : Nat → SrcPos) (hI : I (.stmt (fp0.L591 p) k A stk M, log))
    (h : ∀ w log' M' cs, Post log [pb bg, pb bl, pb bp, iv level, pb snc.b, pb sqi.b, pb bw, pb ba, pb src.b, pb brf,
      .ptr qip, iv zmn, iv zmx, iv zia, iv zdg, iv zm, iv zn] M w log' M' →
      KeepsOn M M' bs cs → FrB true L (overlay m₀ M' bs cs) A (forget S bs) M' → I (.stmt .null k A stk M', log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (fp0.L591 p) k A stk M, log) := by
  rw [L591_eq] at hI ⊢
  exact reach_callDoref NL hAu hF hS hstk hIK hK hfn hnr hlab hptn hlev hlv hnc hqi hrc hsg hpg hsw hpw hsa hpa
    hsip hpip hsmn hmn hzmn hsmx hmx hzmx hsia hia hzia hsdg hdg hzdg hsm hm hzm hsn hn hzn hsd hLd hpd
    hbg hbl hbp hbnc hbqi hbw hba hbrc hbrf hqip hpre hsc bs hPK p 81 hI h

/-- othernode0's `doref(…);` (nauty.c:757), at `firstpathnode0`'s types. -/
theorem L757_eq (p : Nat → SrcPos) : on0.L757 p = callDoref p 85 := rfl

/-- othernode0's `maketargetcell(…,-1,…);` (nauty.c:804). -/
theorem L804_eq (p : Nat → SrcPos) : on0.L804 p = callMtc p 315 := rfl

/-- othernode0's `maketargetcell(…,firsttc[level],…);` (nauty.c:799): the hint
`firsttc[level]` read from the heap (`pv_elemAt`). -/
theorem L799_eq (p : Nat → SrcPos) : on0.L799 p = callMtcG p 264 5 (elemNode p "firsttc" "level" 284) := rfl

/-- **`rtnlevel = processnode(lab,ptn,level,numcells);`** at `othernode0`'s
types (nauty.c:814). -/
noncomputable abbrev callProc (p : Nat → SrcPos) (i : Nat) : Stmt :=
  let rd (x : String) (t : QualType) (j : Nat) : Ast.Expr :=
    .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue (p j)) false false []) t .rvalue (p (j + 1))
  .expr (.mk (.assign (.mk (.var (.local "rtnlevel")) on0.ty3 .lvalue (p i))
    (.mk (.call (.mk (.conv .functionDecay (.mk (.var (.global "processnode")) on0.ty35 .lvalue (p (i + 1)))
        false false []) on0.ty36 .rvalue (p (i + 2)))
      #[rd "lab" on0.ty23 (i + 3), rd "ptn" on0.ty23 (i + 5), rd "level" on0.ty3 (i + 7), rd "numcells" on0.ty3 (i + 9)]
      (.mk on0.ty3 [on0.ty23, on0.ty23, on0.ty3, on0.ty3] false true) false) on0.ty3 .rvalue (p (i + 11))))
    on0.ty3 .rvalue (p (i + 12)))

theorem L814_eq (p : Nat → SrcPos) : on0.L814 p = callProc p 383 := rfl

/-- **`rtnlevel = processnode(lab,ptn,level,numcells);`** (`callProc`) over
the caller's heap-mode frame (`reach_vcg_asgCallGStmt`): the continuation
gets `rtnlevel` holding the callee's result, wrapped to its cell. -/
theorem reach_callProc (NL : NautyLink L) (hAu : A.unit = uNauty) (hF : FrB true L m₀ A S M)
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : VCG.OpenSpec L E I W uNauty (fd uNauty "processnode") (fb uNauty "processnode") Pre Post)
    (hstk : Internal stk) (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hfn : FnBlock M (NL.blk uNauty "processnode") uNauty "processnode")
    (hnr : ¬ L.NoreturnFn (fd uNauty "processnode"))
    {sr sl sp s1 s2 bl bp : BlockId} {vr : SV} {level numcells : Nat}
    (hrl : look S "rtnlevel" = some ⟨"rtnlevel", sr, .int 4 true 4, vr⟩)
    (hlab : look S "lab" = some ⟨"lab", sl, .ptr, .ptr (.blk bl 0 .whole)⟩)
    (hptn : look S "ptn" = some ⟨"ptn", sp, .ptr, .ptr (.blk bp 0 .whole)⟩)
    (hlev : look S "level" = some ⟨"level", s1, .int 4 true 4, .int level⟩)
    (hnc : look S "numcells" = some ⟨"numcells", s2, .int 4 true 4, .int numcells⟩)
    (hlv : level < 2 ^ 31) (hnv : numcells < 2 ^ 31)
    (hbl : M.isAlive bl) (hbp : M.isAlive bp)
    (hpre : Pre log [pb bl, pb bp, iv level, iv numcells] M)
    (hint : ∀ w log' M', Post log [pb bl, pb bp, iv level, iv numcells] M w log' M' → ∃ z : Int, w = .int z)
    (bs : List BlockId)
    (hPK : ∀ w log' M', Post log [pb bl, pb bp, iv level, iv numcells] M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (p : Nat → SrcPos) (i : Nat) (hI : I (.stmt (callProc p i) k A stk M, log))
    (h : ∀ (z : Int) log' M' cs, Post log [pb bl, pb bp, iv level, iv numcells] M (.int z) log' M' →
      KeepsOn M M' bs cs → MemOK M' →
      FrB true L (overlay m₀ M' bs cs) A (upd (forget S bs) "rtnlevel" (.int (wrapInt true 4 z)))
        (storeMem M' sr 4 z) →
      I (.stmt .null k A stk (storeMem M' sr 4 z), log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storeMem M' sr 4 z), log')) :
    Reach (openLTS L E) I W Q (.stmt (callProc p i) k A stk M, log) := by
  have hT := NL.target
  have h0n : L.units[0]? = some nauty := NL.units _ _ rfl
  have e0 : L.enumInt 0 = enumKind nauty.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h0n]
  have hr : L.resolve A.unit "processnode" = some (NL.blk uNauty "processnode") := by
    rw [hAu]; exact resolve_nauty_fn NL (by simp)
  refine reach_vcg_asgCallGStmt (hF := hF) (x := "rtnlevel") (hl := hrl) (hlay := rfl)
    (hlo := ⟨rfl, by rw [hT]; rfl⟩) (sym := "processnode") (bg := NL.blk uNauty "processnode")
    (vs := [pb bl, pb bp, iv level, iv numcells])
    (hS := hS) (hstk := hstk) (hk := ?cok) (hIK := hIK) (hK := hK) (hI := hI) (hpre := hpre) (hint := hint)
    (hfs := ?cfn) (hv := ?cargs) (bs := bs) (hPK := hPK) (h := h)
  case cargs =>
    show argVals _ _ [_, _, _, _] = _
    exact argVals_cons' (argVal_of_ptrVal (hF.ptrVal hlab rfl rfl ⟨rfl, by rw [hT]; rfl⟩))
      (argVals_cons' (argVal_of_ptrVal (hF.ptrVal hptn rfl rfl ⟨rfl, by rw [hT]; rfl⟩))
      (argVals_cons' (argVal_of_pureVal (hF.pureVal hlev rfl rfl ⟨rfl, by rw [hT]; rfl⟩))
      (argVals_cons' (argVal_of_pureVal (hF.pureVal hnc rfl rfl ⟨rfl, by rw [hT]; rfl⟩)) rfl)))
  case cfn =>
    have hloc : VerifiedCC.Logic.locVal ⟨L, A⟩ M (.mk (.var (.global "processnode")) on0.ty35 .lvalue (p (i + 1))) =
        some (.blk (NL.blk uNauty "processnode") 0 .whole) := by
      simp only [VerifiedCC.Logic.locVal, refBlock, hr, Option.map_some]
    exact .dsrc (.inl ⟨_, _, _, rfl⟩) hloc (.src (good_of_locVal hloc))
  case cok =>
    refine ⟨⟨NL.defn _ _ _ rfl (by decide +kernel), by decide +kernel, ?_, by decide +kernel, ?_, hnr⟩,
      ?_, ?_, hF.base.ok, hfn, ?_⟩
    · rw [hAu]
      refine Linked.compatTy_none ?_
      show tyCompatIn _ (L.enumRel 0 0) _ _ = true
      simp only [Linked.enumRel, e0, ↓reduceIte]
      decide +kernel
    · simp only [Linked.comps, Linked.enums, hT, show uNauty = 0 from rfl, h0n]
      decide +kernel
    · rw [hT]
      refine .ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl)
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_ .nil)))
      all_goals exact fitsI (by omega) (by omega)
    · rw [hAu]
      refine argsOK_none (u₁ := 0) (u₂ := 0) ?_ ?_
      · simp only [Linked.enumRel, e0, ↓reduceIte, List.map_cons, List.map_nil, Ast.Expr.ty]
        decide +kernel
      · simp only [List.length_map, Array.length_toList, List.length_cons, List.length_nil]; decide +kernel
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      all_goals first | exact hbl | exact hbp | simp [Passable, Val.Indet]

/-- **`longprune(tcell,fixedpts,workspace,fmptr,M);`** at `othernode0`'s types
(nauty.c:848). -/
noncomputable abbrev callLongprune (p : Nat → SrcPos) (i : Nat) : Stmt :=
  let rg (x : String) (t : QualType) (j : Nat) : Ast.Expr :=
    .mk (.conv .lvalue (.mk (.var (.global x)) t .lvalue (p j)) false false []) t .rvalue (p (j + 1))
  .expr (.mk (.call (.mk (.conv .functionDecay (.mk (.var (.global "longprune")) on0.ty52 .lvalue (p i))
      false false []) on0.ty53 .rvalue (p (i + 1)))
    #[.mk (.conv .lvalue (.mk (.var (.local "tcell")) on0.ty9 .lvalue (p (i + 2))) false false []) on0.ty9 .rvalue
        (p (i + 3)),
      rg "fixedpts" on0.ty9 (i + 4), rg "workspace" on0.ty9 (i + 6), rg "fmptr" on0.ty9 (i + 8), rg "m" on0.ty3 (i + 10)]
    (.mk on0.ty16 [on0.ty9, on0.ty9, on0.ty9, on0.ty9, on0.ty3] false true) false) on0.ty16 .rvalue (p (i + 12)))

theorem L848_eq (p : Nat → SrcPos) : on0.L848 p = callLongprune p 577 := rfl

/-- **`longprune(tcell,fixedpts,workspace,fmptr,M);`** (`callLongprune`) over
the caller's heap-mode frame: `tcell` a pointer slot, the statics
`fixedpts`, `workspace`, `fmptr` (pointer cells, any pointers `qw`, `qf`
for the last two) and `m` read from the frame's entry memory. -/
theorem reach_callLongprune (NL : NautyLink L) (hAu : A.unit = uNauty) (hF : FrB true L m₀ A S M)
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : VCG.OpenSpec L E I W uNautil (fd uNautil "longprune") (fb uNautil "longprune") Pre Post)
    (hstk : Internal stk) (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hfn : FnBlock M (NL.blk uNautil "longprune") uNautil "longprune")
    (hnr : ¬ L.NoreturnFn (fd uNautil "longprune"))
    {st bt : BlockId} (htcell : look S "tcell" = some ⟨"tcell", st, .ptr, .ptr (.blk bt 0 .whole)⟩)
    {bfs bf bws bwt bm : BlockId} {qw qf : Ptr} {zm : Int}
    (hsf : SOK L A nauty m₀ "fixedpts" bfs) (hpf : Spec.PtrAt m₀ bfs 0 (.blk bf 0 .whole))
    (hsw : SOK L A nauty m₀ "workspace" bws) (hpw : Spec.PtrAt m₀ bws 0 qw)
    (hsft : SOK L A nauty m₀ "fmptr" bwt) (hpft : Spec.PtrAt m₀ bwt 0 qf)
    (hsm : SOK L A nauty m₀ "m" bm) (hm : IntAt m₀ bm 0 zm) (hzm : Fits true 4 zm)
    (hbt : M.isAlive bt) (hbf : M.isAlive bf) (hqw : M.LivePtr (M.norm qw)) (hqf : M.LivePtr (M.norm qf))
    (hpre : Pre log [pb bt, pb bf, .ptr qw, .ptr qf, iv zm] M)
    (hsc : ∀ w log' M', Post log [pb bt, pb bf, .ptr qw, .ptr qf, iv zm] M w log' M' → ScalarVal w)
    (bs : List BlockId)
    (hPK : ∀ w log' M', Post log [pb bt, pb bf, .ptr qw, .ptr qf, iv zm] M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (p : Nat → SrcPos) (i : Nat) (hI : I (.stmt (callLongprune p i) k A stk M, log))
    (h : ∀ w log' M' cs, Post log [pb bt, pb bf, .ptr qw, .ptr qf, iv zm] M w log' M' →
      KeepsOn M M' bs cs → FrB true L (overlay m₀ M' bs cs) A (forget S bs) M' → I (.stmt .null k A stk M', log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (callLongprune p i) k A stk M, log) := by
  have hT := NL.target
  have h0n : L.units[0]? = some nauty := NL.units _ _ rfl
  have h1n : L.units[1]? = some nautil := NL.units _ _ rfl
  have hu : L.units[A.unit]? = some nauty := by rw [hAu]; exact h0n
  have e0 : L.enumInt 0 = enumKind nauty.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h0n]
  have e1 : L.enumInt 1 = enumKind nautil.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h1n]
  have hr : L.resolve A.unit "longprune" = some (NL.blk uNautil "longprune") := by
    rw [hAu]; exact resolve_nautil_fn NL (by simp)
  refine reach_vcg_callGStmt (sym := "longprune") (bg := NL.blk uNautil "longprune")
    (vs := [pb bt, pb bf, .ptr qw, .ptr qf, iv zm]) hF hS hstk ?cok hIK hK hI hpre hsc ?cfn ?cargs bs hPK h
  case cargs =>
    show argVals _ _ [_, _, _, _, _] = _
    exact argVals_cons' (argVal_of_ptrVal (hF.ptrVal htcell rfl rfl ⟨rfl, by rw [hT]; rfl⟩))
      (argVals_cons' (argVal_of_ptrVal (pv_staticPtr hF hu hsf hpf rfl (by rw [hT]; rfl) (.inl rfl)))
      (argVals_cons' (argVal_of_ptrVal (pv_staticPtr hF hu hsw hpw rfl (by rw [hT]; rfl) (.inl rfl)))
      (argVals_cons' (argVal_of_ptrVal (pv_staticPtr hF hu hsft hpft rfl (by rw [hT]; rfl) (.inl rfl)))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsm hm rfl)) rfl))))
  case cfn =>
    have hloc : VerifiedCC.Logic.locVal ⟨L, A⟩ M (.mk (.var (.global "longprune")) on0.ty52 .lvalue (p i)) =
        some (.blk (NL.blk uNautil "longprune") 0 .whole) := by
      simp only [VerifiedCC.Logic.locVal, refBlock, hr, Option.map_some]
    exact .dsrc (.inl ⟨_, _, _, rfl⟩) hloc (.src (good_of_locVal hloc))
  case cok =>
    refine ⟨⟨NL.defn _ _ _ rfl (by decide +kernel), by decide +kernel, ?_, by decide +kernel, ?_, hnr⟩,
      ?_, ?_, hF.base.ok, hfn, ?_⟩
    · rw [hAu]
      refine Linked.compatTy_none ?_
      show tyCompatIn _ (L.enumRel 1 0) _ _ = true
      simp only [Linked.enumRel, Linked.enums, h0n, h1n, e0, e1]
      decide +kernel
    · simp only [Linked.comps, Linked.enums, hT, show uNautil = 1 from rfl, h1n]
      decide +kernel
    · rw [hT]
      exact .ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl)
        (.ptr (PtrParam.x86 rfl rfl rfl) (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzm .nil))))
    · rw [hAu]
      first
        | refine argsOK_none (u₁ := 0) (u₂ := 1) ?_ ?_
        | refine argsOK_none (u₁ := 1) (u₂ := 0) ?_ ?_
      · simp only [Linked.enumRel, Linked.enums, h0n, h1n, e0, e1, List.map_cons,
          List.map_nil, Ast.Expr.ty]
        decide +kernel
      · simp only [List.length_map, Array.length_toList, List.length_cons, List.length_nil]
        decide +kernel
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact hbt | exact hbf | exact hqw | exact hqf | simp [Passable, Val.Indet]

/-! ### processnode's calls -/

/-- A `T *` to `const T *` conversion (`pointerToPointer`) keeps the pointer. -/
theorem pv_p2p {X : Ctx} {m : Mem} {e : Ast.Expr} {q : Ptr} (hp : ptrVal X m e = some q) {cst fe : Bool}
    {rp : List ConvKind} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hc : castPtr X m e.ty.ty ty.ty q = some q) :
    ptrVal X m (.mk (.conv .pointerToPointer e cst fe rp) ty cat loc) = some q := by
  simp only [ptrVal, hp]; exact hc

/-- `x` read as a `const int *` (positions `j` to `j + 2`). -/
noncomputable abbrev cpArg (p : Nat → SrcPos) (x : String) (glob : Bool) (j : Nat) : Ast.Expr :=
  .mk (.conv .pointerToPointer (.mk (.conv .lvalue (.mk (.var (if glob then .global x else .local x)) pn.ty2 .lvalue
    (p j)) false false []) pn.ty2 .rvalue (p (j + 1))) false false []) pn.ty17 .rvalue (p (j + 2))

/-- A static read as an rvalue of type `t` (positions `j`, `j + 1`). -/
noncomputable abbrev gArg (p : Nat → SrcPos) (x : String) (t : QualType) (j : Nat) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.global x)) t .lvalue (p j)) false false []) t .rvalue (p (j + 1))

/-- `fmptr+M` (positions `j` to `j + 4`). -/
noncomputable abbrev fmM (p : Nat → SrcPos) (j : Nat) : Ast.Expr :=
  .mk (.ptrAdd (gArg p "fmptr" pn.ty14 j) (gArg p "m" pn.ty0 (j + 2)) 8 false) pn.ty14 .rvalue (p (j + 4))

/-- **`fmptr+M`** for `fmptr` holding `.blk bw o` and `M` the static `m`'s
`zm ≥ 0`, within a block live for `o + 8 * zm` bytes. -/
theorem pv_fmM (hT : L.target = Target.x86_64_linux) {heap : Bool} (hF : FrB heap L m₀ A S M)
    (hu : L.units[A.unit]? = some nauty) {bft bw bm : BlockId} {o : Nat} {zm : Int}
    (hsf : SOK L A nauty m₀ "fmptr" bft) (hpf : Spec.PtrAt m₀ bft 0 (.blk bw o .whole))
    (hsm : SOK L A nauty m₀ "m" bm) (hm : IntAt m₀ bm 0 zm) (hz : 0 ≤ zm)
    {sz al : Nat} (hL : Spec.LiveAt M bw sz al) (hle : o + 8 * zm.toNat ≤ sz) (p : Nat → SrcPos) (j : Nat) :
    ptrVal ⟨L, A⟩ M (fmM p j) = some (.blk bw (o + 8 * zm.toNat) .whole) := by
  have h1 : ptrVal ⟨L, A⟩ M (gArg p "fmptr" pn.ty14 j) = some (.blk bw o .whole) :=
    pv_staticPtr hF hu hsf hpf rfl (by rw [hT]; rfl) (.inl rfl)
  have h2 : pureVal ⟨L, A⟩ M (gArg p "m" pn.ty0 (j + 2)) = some zm := pv_sok hT hF hu hsm hm rfl
  obtain ⟨blk, hb, ha, ho, hsz, -⟩ := hL
  have h3 := ptrVal_ptrAdd (sz := 8) (pt := pn.ty14) (cat := .rvalue) (l := p (j + 4)) h1 h2 hb ha ho (by omega)
    hz (by omega)
  have he : ((o : Int) + zm * ((8 : Nat) : Int)).toNat = o + 8 * zm.toNat := by omega
  rw [he] at h3; exact h3

/-- **`fmperm(workperm,fmptr,fmptr+M,M,n);`** at `processnode`'s types
(nauty.c:997, 984). -/
noncomputable abbrev callFmperm (p : Nat → SrcPos) (i : Nat) : Stmt :=
  .expr (.mk (.call (.mk (.conv .functionDecay (.mk (.var (.global "fmperm")) pn.ty15 .lvalue (p i))
      false false []) pn.ty16 .rvalue (p (i + 1)))
    #[cpArg p "workperm" true (i + 2), gArg p "fmptr" pn.ty14 (i + 5), fmM p (i + 7), gArg p "m" pn.ty0 (i + 12),
      gArg p "n" pn.ty0 (i + 14)]
    (.mk pn.ty9 [pn.ty17, pn.ty14, pn.ty14, pn.ty0, pn.ty0] false true) false) pn.ty9 .rvalue (p (i + 16)))

theorem L997_eq (p : Nat → SrcPos) : pn.L997 p = callFmperm p 345 := rfl

/-- **`fmperm(…);`** (`callFmperm`) over the caller's heap-mode frame: the
statics `workperm`, `fmptr` (holding `.blk bw o`), `m` and `n` read from
the frame's entry memory, `fmptr+M` by `pv_fmM`. -/
theorem reach_callFmperm (NL : NautyLink L) (hAu : A.unit = uNauty) (hF : FrB true L m₀ A S M)
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : VCG.OpenSpec L E I W uNautil (fd uNautil "fmperm") (fb uNautil "fmperm") Pre Post)
    (hstk : Internal stk) (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hfn : FnBlock M (NL.blk uNautil "fmperm") uNautil "fmperm")
    (hnr : ¬ L.NoreturnFn (fd uNautil "fmperm"))
    {bws bwp bft bw bm bn : BlockId} {o : Nat} {zm zn : Int}
    (hsw : SOK L A nauty m₀ "workperm" bws) (hpw : Spec.PtrAt m₀ bws 0 (.blk bwp 0 .whole))
    (hsf : SOK L A nauty m₀ "fmptr" bft) (hpf : Spec.PtrAt m₀ bft 0 (.blk bw o .whole))
    (hsm : SOK L A nauty m₀ "m" bm) (hm : IntAt m₀ bm 0 zm) (hz : 0 ≤ zm) (hzm : Fits true 4 zm)
    (hsn : SOK L A nauty m₀ "n" bn) (hn : IntAt m₀ bn 0 zn) (hzn : Fits true 4 zn)
    {sz al : Nat} (hL : Spec.LiveAt M bw sz al) (hle : o + 8 * zm.toNat ≤ sz)
    (hbwp : M.isAlive bwp) (hbw : M.isAlive bw)
    (hpre : Pre log [pb bwp, pbo bw o, pbo bw (o + 8 * zm.toNat), iv zm, iv zn] M)
    (hsc : ∀ w log' M', Post log [pb bwp, pbo bw o, pbo bw (o + 8 * zm.toNat), iv zm, iv zn] M w log' M' →
      ScalarVal w)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log [pb bwp, pbo bw o, pbo bw (o + 8 * zm.toNat), iv zm, iv zn] M
      w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (p : Nat → SrcPos) (i : Nat) (hI : I (.stmt (callFmperm p i) k A stk M, log))
    (h : ∀ w log' M' cs, Post log [pb bwp, pbo bw o, pbo bw (o + 8 * zm.toNat), iv zm, iv zn] M w log' M' →
      KeepsOn M M' bs cs → FrB true L (overlay m₀ M' bs cs) A (forget S bs) M' → I (.stmt .null k A stk M', log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (callFmperm p i) k A stk M, log) := by
  have hT := NL.target
  have h0n : L.units[0]? = some nauty := NL.units _ _ rfl
  have h1n : L.units[1]? = some nautil := NL.units _ _ rfl
  have hu : L.units[A.unit]? = some nauty := by rw [hAu]; exact h0n
  have e0 : L.enumInt 0 = enumKind nauty.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h0n]
  have e1 : L.enumInt 1 = enumKind nautil.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h1n]
  have hr : L.resolve A.unit "fmperm" = some (NL.blk uNautil "fmperm") := by
    rw [hAu]; exact resolve_nautil_fn NL (by simp)
  refine reach_vcg_callGStmt (sym := "fmperm") (bg := NL.blk uNautil "fmperm")
    (vs := [pb bwp, pbo bw o, pbo bw (o + 8 * zm.toNat), iv zm, iv zn]) hF hS hstk ?cok hIK hK hI hpre hsc ?cfn
    ?cargs bs hPK h
  case cargs =>
    show argVals _ _ [_, _, _, _, _] = _
    exact argVals_cons' (argVal_of_ptrVal (pv_p2p (pv_staticPtr hF hu hsw hpw rfl (by rw [hT]; rfl) (.inl rfl))
        (by first | rfl | decide)))
      (argVals_cons' (argVal_of_ptrVal (pv_staticPtr hF hu hsf hpf rfl (by rw [hT]; rfl) (.inl rfl)))
      (argVals_cons' (argVal_of_ptrVal (pv_fmM hT hF hu hsf hpf hsm hm hz hL hle p (i + 7)))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsm hm rfl))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsn hn rfl)) rfl))))
  case cfn =>
    have hloc : VerifiedCC.Logic.locVal ⟨L, A⟩ M (.mk (.var (.global "fmperm")) pn.ty15 .lvalue (p i)) =
        some (.blk (NL.blk uNautil "fmperm") 0 .whole) := by
      simp only [VerifiedCC.Logic.locVal, refBlock, hr, Option.map_some]
    exact .dsrc (.inl ⟨_, _, _, rfl⟩) hloc (.src (good_of_locVal hloc))
  case cok =>
    refine ⟨⟨NL.defn _ _ _ rfl (by decide +kernel), by decide +kernel, ?_, by decide +kernel, ?_, hnr⟩,
      ?_, ?_, hF.base.ok, hfn, ?_⟩
    · rw [hAu]
      refine Linked.compatTy_none ?_
      show tyCompatIn _ (L.enumRel 1 0) _ _ = true
      simp only [Linked.enumRel, Linked.enums, h0n, h1n, e0, e1]
      decide +kernel
    · simp only [Linked.comps, Linked.enums, hT, show uNautil = 1 from rfl, h1n]
      decide +kernel
    · rw [hT]
      exact .ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl)
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzm
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzn .nil))))
    · rw [hAu]
      first
        | refine argsOK_none (u₁ := 0) (u₂ := 1) ?_ ?_
        | refine argsOK_none (u₁ := 1) (u₂ := 0) ?_ ?_
      · simp only [Linked.enumRel, Linked.enums, h0n, h1n, e0, e1, List.map_cons,
          List.map_nil, Ast.Expr.ty]
        decide +kernel
      · simp only [List.length_map, Array.length_toList, List.length_cons, List.length_nil]
        decide +kernel
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact hbwp | exact hbw | simp [Passable, Val.Indet]

/-- **`fmptn(lab,ptn,noncheaplevel,fmptr,fmptr+M,M,n);`** at `processnode`'s
types (nauty.c:1045). -/
noncomputable abbrev callFmptn (p : Nat → SrcPos) (i : Nat) : Stmt :=
  .expr (.mk (.call (.mk (.conv .functionDecay (.mk (.var (.global "fmptn")) pn.ty37 .lvalue (p i))
      false false []) pn.ty38 .rvalue (p (i + 1)))
    #[cpArg p "lab" false (i + 2), cpArg p "ptn" false (i + 5), gArg p "noncheaplevel" pn.ty0 (i + 8),
      gArg p "fmptr" pn.ty14 (i + 10), fmM p (i + 12), gArg p "m" pn.ty0 (i + 17), gArg p "n" pn.ty0 (i + 19)]
    (.mk pn.ty9 [pn.ty17, pn.ty17, pn.ty0, pn.ty14, pn.ty14, pn.ty0, pn.ty0] false true) false) pn.ty9 .rvalue
    (p (i + 21)))

theorem L1045_eq (p : Nat → SrcPos) : pn.L1045 p = callFmptn p 633 := rfl

/-- **`fmptn(…);`** (`callFmptn`) over the caller's heap-mode frame: `lab`,
`ptn` pointer slots, the statics `noncheaplevel`, `fmptr` (holding
`.blk bw o`), `m` and `n` read from the frame's entry memory, `fmptr+M` by
`pv_fmM`. -/
theorem reach_callFmptn (NL : NautyLink L) (hAu : A.unit = uNauty) (hF : FrB true L m₀ A S M)
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : VCG.OpenSpec L E I W uNautil (fd uNautil "fmptn") (fb uNautil "fmptn") Pre Post)
    (hstk : Internal stk) (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hfn : FnBlock M (NL.blk uNautil "fmptn") uNautil "fmptn")
    (hnr : ¬ L.NoreturnFn (fd uNautil "fmptn"))
    {sl sp bl bp : BlockId}
    (hlab : look S "lab" = some ⟨"lab", sl, .ptr, .ptr (.blk bl 0 .whole)⟩)
    (hptn : look S "ptn" = some ⟨"ptn", sp, .ptr, .ptr (.blk bp 0 .whole)⟩)
    {bnc bft bw bm bn : BlockId} {o : Nat} {znc zm zn : Int}
    (hsnc : SOK L A nauty m₀ "noncheaplevel" bnc) (hnc : IntAt m₀ bnc 0 znc) (hznc : Fits true 4 znc)
    (hsf : SOK L A nauty m₀ "fmptr" bft) (hpf : Spec.PtrAt m₀ bft 0 (.blk bw o .whole))
    (hsm : SOK L A nauty m₀ "m" bm) (hm : IntAt m₀ bm 0 zm) (hz : 0 ≤ zm) (hzm : Fits true 4 zm)
    (hsn : SOK L A nauty m₀ "n" bn) (hn : IntAt m₀ bn 0 zn) (hzn : Fits true 4 zn)
    {sz al : Nat} (hL : Spec.LiveAt M bw sz al) (hle : o + 8 * zm.toNat ≤ sz)
    (hbl : M.isAlive bl) (hbp : M.isAlive bp) (hbw : M.isAlive bw)
    (hpre : Pre log [pb bl, pb bp, iv znc, pbo bw o, pbo bw (o + 8 * zm.toNat), iv zm, iv zn] M)
    (hsc : ∀ w log' M', Post log [pb bl, pb bp, iv znc, pbo bw o, pbo bw (o + 8 * zm.toNat), iv zm, iv zn] M w log'
      M' → ScalarVal w)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log [pb bl, pb bp, iv znc, pbo bw o, pbo bw (o + 8 * zm.toNat),
      iv zm, iv zn] M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (p : Nat → SrcPos) (i : Nat) (hI : I (.stmt (callFmptn p i) k A stk M, log))
    (h : ∀ w log' M' cs, Post log [pb bl, pb bp, iv znc, pbo bw o, pbo bw (o + 8 * zm.toNat), iv zm, iv zn] M w log'
      M' → KeepsOn M M' bs cs → FrB true L (overlay m₀ M' bs cs) A (forget S bs) M' →
      I (.stmt .null k A stk M', log') → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (callFmptn p i) k A stk M, log) := by
  have hT := NL.target
  have h0n : L.units[0]? = some nauty := NL.units _ _ rfl
  have h1n : L.units[1]? = some nautil := NL.units _ _ rfl
  have hu : L.units[A.unit]? = some nauty := by rw [hAu]; exact h0n
  have e0 : L.enumInt 0 = enumKind nauty.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h0n]
  have e1 : L.enumInt 1 = enumKind nautil.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h1n]
  have hr : L.resolve A.unit "fmptn" = some (NL.blk uNautil "fmptn") := by
    rw [hAu]; exact resolve_nautil_fn NL (by simp)
  refine reach_vcg_callGStmt (sym := "fmptn") (bg := NL.blk uNautil "fmptn")
    (vs := [pb bl, pb bp, iv znc, pbo bw o, pbo bw (o + 8 * zm.toNat), iv zm, iv zn]) hF hS hstk ?cok hIK hK hI hpre
    hsc ?cfn ?cargs bs hPK h
  case cargs =>
    show argVals _ _ [_, _, _, _, _, _, _] = _
    exact argVals_cons' (argVal_of_ptrVal (pv_p2p (hF.ptrVal hlab rfl rfl ⟨rfl, by rw [hT]; rfl⟩)
        (by first | rfl | decide)))
      (argVals_cons' (argVal_of_ptrVal (pv_p2p (hF.ptrVal hptn rfl rfl ⟨rfl, by rw [hT]; rfl⟩)
        (by first | rfl | decide)))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsnc hnc rfl))
      (argVals_cons' (argVal_of_ptrVal (pv_staticPtr hF hu hsf hpf rfl (by rw [hT]; rfl) (.inl rfl)))
      (argVals_cons' (argVal_of_ptrVal (pv_fmM hT hF hu hsf hpf hsm hm hz hL hle p (i + 12)))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsm hm rfl))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsn hn rfl)) rfl))))))
  case cfn =>
    have hloc : VerifiedCC.Logic.locVal ⟨L, A⟩ M (.mk (.var (.global "fmptn")) pn.ty37 .lvalue (p i)) =
        some (.blk (NL.blk uNautil "fmptn") 0 .whole) := by
      simp only [VerifiedCC.Logic.locVal, refBlock, hr, Option.map_some]
    exact .dsrc (.inl ⟨_, _, _, rfl⟩) hloc (.src (good_of_locVal hloc))
  case cok =>
    refine ⟨⟨NL.defn _ _ _ rfl (by decide +kernel), by decide +kernel, ?_, by decide +kernel, ?_, hnr⟩,
      ?_, ?_, hF.base.ok, hfn, ?_⟩
    · rw [hAu]
      refine Linked.compatTy_none ?_
      show tyCompatIn _ (L.enumRel 1 0) _ _ = true
      simp only [Linked.enumRel, Linked.enums, h0n, h1n, e0, e1]
      decide +kernel
    · simp only [Linked.comps, Linked.enums, hT, show uNautil = 1 from rfl, h1n]
      decide +kernel
    · rw [hT]
      exact .ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl)
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hznc
        (.ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl)
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzm
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzn .nil))))))
    · rw [hAu]
      first
        | refine argsOK_none (u₁ := 0) (u₂ := 1) ?_ ?_
        | refine argsOK_none (u₁ := 1) (u₂ := 0) ?_ ?_
      · simp only [Linked.enumRel, Linked.enums, h0n, h1n, e0, e1, List.map_cons,
          List.map_nil, Ast.Expr.ty]
        decide +kernel
      · simp only [List.length_map, Array.length_toList, List.length_cons, List.length_nil]
        decide +kernel
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact hbl | exact hbp | exact hbw | simp [Passable, Val.Indet]

/-- `stats->numorbits` (positions `j` to `j + 3`). -/
noncomputable abbrev statsNumorbits (p : Nat → SrcPos) (j : Nat) : Ast.Expr :=
  .mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.global "stats")) pn.ty12 .lvalue (p j)) false false [])
    pn.ty12 .rvalue (p (j + 1))) false) pn.ty13 .lvalue (p (j + 2))) 39 2) pn.ty0 .lvalue (p (j + 3))

/-- **`stats->numorbits = orbjoin(orbits,workperm,n);`** at `processnode`'s
types (nauty.c:988, 1000). -/
noncomputable abbrev callOrbjoin (p : Nat → SrcPos) (i : Nat) : Stmt :=
  .expr (.mk (.assign (statsNumorbits p i)
    (.mk (.call (.mk (.conv .functionDecay (.mk (.var (.global "orbjoin")) pn.ty21 .lvalue (p (i + 4)))
        false false []) pn.ty22 .rvalue (p (i + 5)))
      #[gArg p "orbits" pn.ty2 (i + 6), cpArg p "workperm" true (i + 8), gArg p "n" pn.ty0 (i + 11)]
      (.mk pn.ty0 [pn.ty2, pn.ty17, pn.ty0] false true) false) pn.ty0 .rvalue (p (i + 13)))) pn.ty0 .rvalue (p (i + 14)))

theorem L988_eq (p : Nat → SrcPos) : pn.L988 p = callOrbjoin p 270 := rfl
theorem L1000_eq (p : Nat → SrcPos) : pn.L1000 p = callOrbjoin p 375 := rfl

/-- **`stats->numorbits = orbjoin(…);`** (`callOrbjoin`) over the caller's
heap-mode frame (`reach_vcg_asgCallGLStmt`): the statics `orbits`,
`workperm` and `n` read from the frame's entry memory. The place
`stats->numorbits` (`hlv`, `hlvR`, `hagR`: the member through the static
`stats`, a077's member-via-`PtrTo` reads) is the caller's, in an unshared
block `bx` below the entry memory's `next`, not protected. -/
theorem reach_callOrbjoin (NL : NautyLink L) (hAu : A.unit = uNauty) (hF : FrB true L m₀ A S M)
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : VCG.OpenSpec L E I W uNautil (fd uNautil "orbjoin") (fb uNautil "orbjoin") Pre Post)
    (hstk : Internal stk) (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hfn : FnBlock M (NL.blk uNautil "orbjoin") uNautil "orbjoin")
    (hnr : ¬ L.NoreturnFn (fd uNautil "orbjoin"))
    {bos bo bws bwp bn : BlockId} {zn : Int}
    (hso : SOK L A nauty m₀ "orbits" bos) (hpo : Spec.PtrAt m₀ bos 0 (.blk bo 0 .whole))
    (hsw : SOK L A nauty m₀ "workperm" bws) (hpw : Spec.PtrAt m₀ bws 0 (.blk bwp 0 .whole))
    (hsn : SOK L A nauty m₀ "n" bn) (hn : IntAt m₀ bn 0 zn) (hzn : Fits true 4 zn)
    (hbo : M.isAlive bo) (hbwp : M.isAlive bwp)
    (p : Nat → SrcPos) (i : Nat) {bx : BlockId} {off : Nat}
    (hbx : bx < m₀.next) (hsh : ∀ blk, M.blocks bx = some blk → blk.shared = false) (hkx : ¬ K bx)
    (hpre : Pre log [pb bo, pb bwp, iv zn] M)
    (hint : ∀ w log' M', Post log [pb bo, pb bwp, iv zn] M w log' M' → ∃ z : Int, w = .int z)
    (hlv : VCG.AsgPlace ⟨L, A⟩ M (statsNumorbits p i) bx off 4 true 4)
    (hlvR : ∀ w log' M', Post log [pb bo, pb bwp, iv zn] M w log' M' →
      VCG.AsgPlace ⟨L, A⟩ M' (statsNumorbits p i) bx off 4 true 4)
    (hagR : ∀ w log' M', Post log [pb bo, pb bwp, iv zn] M w log' M' →
      VerifiedCC.Logic.AllSub (VerifiedCC.Logic.ValsAgree ⟨L, A⟩ M' M) (statsNumorbits p i))
    (bs : List BlockId) (hPK : ∀ w log' M', Post log [pb bo, pb bwp, iv zn] M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (hI : I (.stmt (callOrbjoin p i) k A stk M, log))
    (h : ∀ (z : Int) log' M' cs, Post log [pb bo, pb bwp, iv zn] M (.int z) log' M' → KeepsOn M M' bs cs →
      FrB true L (setMem (overlay m₀ M' bs cs) bx off (VCG.asgBytes 4 z)) A (forget S bs)
        (setMem M' bx off (VCG.asgBytes 4 z)) →
      I (.stmt .null k A stk (setMem M' bx off (VCG.asgBytes 4 z)), log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (setMem M' bx off (VCG.asgBytes 4 z)), log')) :
    Reach (openLTS L E) I W Q (.stmt (callOrbjoin p i) k A stk M, log) := by
  have hT := NL.target
  have h0n : L.units[0]? = some nauty := NL.units _ _ rfl
  have h1n : L.units[1]? = some nautil := NL.units _ _ rfl
  have hu : L.units[A.unit]? = some nauty := by rw [hAu]; exact h0n
  have e0 : L.enumInt 0 = enumKind nauty.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h0n]
  have e1 : L.enumInt 1 = enumKind nautil.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h1n]
  have hr : L.resolve A.unit "orbjoin" = some (NL.blk uNautil "orbjoin") := by
    rw [hAu]; exact resolve_nautil_fn NL (by simp)
  refine reach_vcg_asgCallGLStmt (sym := "orbjoin") (bg := NL.blk uNautil "orbjoin") (vs := [pb bo, pb bwp, iv zn])
    hF hS hstk ?cok hIK hK hbx hsh hkx hI hpre hint ?cfn ?cargs hlv hlvR hagR bs hPK h
  case cargs =>
    show argVals _ _ [_, _, _] = _
    exact argVals_cons' (argVal_of_ptrVal (pv_staticPtr hF hu hso hpo rfl (by rw [hT]; rfl) (.inl rfl)))
      (argVals_cons' (argVal_of_ptrVal (pv_p2p (pv_staticPtr hF hu hsw hpw rfl (by rw [hT]; rfl) (.inl rfl))
        (by first | rfl | decide)))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsn hn rfl)) rfl))
  case cfn =>
    have hloc : VerifiedCC.Logic.locVal ⟨L, A⟩ M (.mk (.var (.global "orbjoin")) pn.ty21 .lvalue (p (i + 4))) =
        some (.blk (NL.blk uNautil "orbjoin") 0 .whole) := by
      simp only [VerifiedCC.Logic.locVal, refBlock, hr, Option.map_some]
    exact .dsrc (.inl ⟨_, _, _, rfl⟩) hloc (.src (good_of_locVal hloc))
  case cok =>
    refine ⟨⟨NL.defn _ _ _ rfl (by decide +kernel), by decide +kernel, ?_, by decide +kernel, ?_, hnr⟩,
      ?_, ?_, hF.base.ok, hfn, ?_⟩
    · rw [hAu]
      refine Linked.compatTy_none ?_
      show tyCompatIn _ (L.enumRel 1 0) _ _ = true
      simp only [Linked.enumRel, Linked.enums, h0n, h1n, e0, e1]
      decide +kernel
    · simp only [Linked.comps, Linked.enums, hT, show uNautil = 1 from rfl, h1n]
      decide +kernel
    · rw [hT]
      exact .ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl)
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzn .nil))
    · rw [hAu]
      first
        | refine argsOK_none (u₁ := 0) (u₂ := 1) ?_ ?_
        | refine argsOK_none (u₁ := 1) (u₂ := 0) ?_ ?_
      · simp only [Linked.enumRel, Linked.enums, h0n, h1n, e0, e1, List.map_cons,
          List.map_nil, Ast.Expr.ty]
        decide +kernel
      · simp only [List.length_map, Array.length_toList, List.length_cons, List.length_nil]
        decide +kernel
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      all_goals first | exact hbo | exact hbwp | simp [Passable, Val.Indet]

/-- **`(*dispatch.f)`**, the function designator of an indirect call through
the member `j` of the static `dispatch` (positions `i` to `i + 4`). -/
noncomputable abbrev dispFn (p : Nat → SrcPos) (j : Nat) (tp tf : QualType) (i : Nat) : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.deref (.mk (.conv .lvalue (.mk (.member (.mk (.var (.global "dispatch")) pn.ty3
    .lvalue (p i)) 41 j) tp .lvalue (p (i + 1))) false false []) tp .rvalue (p (i + 2))) false) tf .lvalue (p (i + 3)))
    false false []) tp .rvalue (p (i + 4))

/-- **`(*dispatch.f)` designates the function `bf`** when `dispatch`'s member
`j` (at offset `o` of its 88 bytes, a function pointer) holds `.blk bf 0`. -/
theorem fnG_disp {heap : Bool} (hF : FrB heap L m₀ A S M)
    (hu : L.units[A.unit]? = some nauty) {bd bf : BlockId} {j o : Nat} {tp tf : QualType}
    (hsd : SOK L A nauty m₀ "dispatch" bd) (hLd : Spec.LiveObj m₀ bd 88) (hpd : Spec.PtrAt m₀ bd o (.blk bf 0 .whole))
    (hmo : (memberOf (L.comps A.unit) 41 j).map Member.offset = some o) (hle : o ≤ 88) (p : Nat → SrcPos) (i : Nat)
    (htp : ptrTy tp = true) (ha : accessOf L.target (L.enums A.unit) tp = some (.fnPtr, 8))
    (hv : volFree ⟨L, A⟩ (.mk (.member (.mk (.var (.global "dispatch" none)) pn.ty3 .lvalue (p i)) 41 j) tp .lvalue
      (p (i + 1))) = true) :
    VCG.FnG ⟨L, A⟩ M bf (dispFn p j tp tf i) (.src (dispFn p j tp tf i)) := by
  have hm : ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.member (.mk (.var (.global "dispatch")) pn.ty3 .lvalue (p i))
      41 j) tp .lvalue (p (i + 1))) false false []) tp .rvalue (p (i + 2))) = some (.blk bf 0 .whole) :=
    pv_staticMember (sz := 88) hF hsd hmo (by unfold Linked.comps; rw [hu]; rfl) hle hLd hpd htp ha (.inr rfl) hv
  have hloc : VerifiedCC.Logic.locVal ⟨L, A⟩ M (.mk (.deref (.mk (.conv .lvalue (.mk (.member (.mk (.var
      (.global "dispatch")) pn.ty3 .lvalue (p i)) 41 j) tp .lvalue (p (i + 1))) false false []) tp .rvalue (p (i + 2)))
      false) tf .lvalue (p (i + 3))) = some (.blk bf 0 .whole) := by
    rw [locVal_deref]; exact hm
  exact .dsrc (.inr ⟨_, _, _, _, rfl⟩) hloc (.src (good_of_locVal hloc))

/-- **`(*dispatch.updatecan)(g,canong,canonlab,samerows,M,n);`** at
`processnode`'s types (nauty.c:953). -/
noncomputable abbrev callUpd (p : Nat → SrcPos) (i : Nat) : Stmt :=
  .expr (.mk (.call (dispFn p 2 pn.ty7 pn.ty8 i)
    #[gArg p "g" pn.ty6 (i + 5), gArg p "canong" pn.ty6 (i + 7), gArg p "canonlab" pn.ty2 (i + 9),
      gArg p "samerows" pn.ty0 (i + 11), gArg p "m" pn.ty0 (i + 13), gArg p "n" pn.ty0 (i + 15)]
    (.mk pn.ty9 [pn.ty6, pn.ty6, pn.ty2, pn.ty0, pn.ty0, pn.ty0] false true) false) pn.ty9 .rvalue (p (i + 17)))

theorem L953_eq (p : Nat → SrcPos) : pn.L953 p = callUpd p 105 := rfl

/-- **`(*dispatch.updatecan)(…);`** (`callUpd`) over the caller's heap-mode
frame: `dispatch.updatecan` (offset 16) holding naugraph.c's `updatecan`
(`DispatchAt`), the statics `g`, `canong`, `canonlab`, `samerows`, `m`, `n`
read from the frame's entry memory. -/
theorem reach_callUpd (NL : NautyLink L) (hAu : A.unit = uNauty) (hF : FrB true L m₀ A S M)
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : VCG.OpenSpec L E I W uNaugraph (fd uNaugraph "updatecan") (fb uNaugraph "updatecan") Pre Post)
    (hstk : Internal stk) (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hfn : FnBlock M (NL.blk uNaugraph "updatecan") uNaugraph "updatecan")
    (hnr : ¬ L.NoreturnFn (fd uNaugraph "updatecan"))
    {bd bgs bg bcs bc bls bl bsr bm bn : BlockId} {zsr zm zn : Int}
    (hsd : SOK L A nauty m₀ "dispatch" bd) (hLd : Spec.LiveObj m₀ bd 88)
    (hpd : Spec.PtrAt m₀ bd 16 (.blk (NL.blk uNaugraph "updatecan") 0 .whole))
    (hsg : SOK L A nauty m₀ "g" bgs) (hpg : Spec.PtrAt m₀ bgs 0 (.blk bg 0 .whole))
    (hsc' : SOK L A nauty m₀ "canong" bcs) (hpc : Spec.PtrAt m₀ bcs 0 (.blk bc 0 .whole))
    (hsl : SOK L A nauty m₀ "canonlab" bls) (hpl : Spec.PtrAt m₀ bls 0 (.blk bl 0 .whole))
    (hssr : SOK L A nauty m₀ "samerows" bsr) (hsr : IntAt m₀ bsr 0 zsr) (hzsr : Fits true 4 zsr)
    (hsm : SOK L A nauty m₀ "m" bm) (hm : IntAt m₀ bm 0 zm) (hzm : Fits true 4 zm)
    (hsn : SOK L A nauty m₀ "n" bn) (hn : IntAt m₀ bn 0 zn) (hzn : Fits true 4 zn)
    (hbg : M.isAlive bg) (hbc : M.isAlive bc) (hbl : M.isAlive bl)
    (hpre : Pre log [pb bg, pb bc, pb bl, iv zsr, iv zm, iv zn] M)
    (hsc : ∀ w log' M', Post log [pb bg, pb bc, pb bl, iv zsr, iv zm, iv zn] M w log' M' → ScalarVal w)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log [pb bg, pb bc, pb bl, iv zsr, iv zm, iv zn] M w log' M' →
      ∃ cs, KeepsOn M M' bs cs)
    (p : Nat → SrcPos) (i : Nat) (hI : I (.stmt (callUpd p i) k A stk M, log))
    (h : ∀ w log' M' cs, Post log [pb bg, pb bc, pb bl, iv zsr, iv zm, iv zn] M w log' M' →
      KeepsOn M M' bs cs → FrB true L (overlay m₀ M' bs cs) A (forget S bs) M' → I (.stmt .null k A stk M', log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (callUpd p i) k A stk M, log) := by
  have hT := NL.target
  have h0n : L.units[0]? = some nauty := NL.units _ _ rfl
  have h2n : L.units[2]? = some naugraph := NL.units _ _ rfl
  have hu : L.units[A.unit]? = some nauty := by rw [hAu]; exact h0n
  have e0 : L.enumInt 0 = enumKind nauty.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h0n]
  have e2 : L.enumInt 2 = enumKind naugraph.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h2n]
  refine reach_vcg_callGStmt (sym := "updatecan") (bg := NL.blk uNaugraph "updatecan")
    (vs := [pb bg, pb bc, pb bl, iv zsr, iv zm, iv zn]) hF hS hstk ?cok hIK hK hI hpre hsc ?cfn ?cargs bs hPK h
  case cargs =>
    show argVals _ _ [_, _, _, _, _, _] = _
    exact argVals_cons' (argVal_of_ptrVal (pv_staticPtr hF hu hsg hpg rfl (by rw [hT]; rfl) (.inl rfl)))
      (argVals_cons' (argVal_of_ptrVal (pv_staticPtr hF hu hsc' hpc rfl (by rw [hT]; rfl) (.inl rfl)))
      (argVals_cons' (argVal_of_ptrVal (pv_staticPtr hF hu hsl hpl rfl (by rw [hT]; rfl) (.inl rfl)))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hssr hsr rfl))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsm hm rfl))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsn hn rfl)) rfl)))))
  case cfn =>
    exact fnG_disp hF hu hsd hLd hpd (by unfold Linked.comps; rw [hu]; rfl) (by omega) p i rfl (by rw [hT]; rfl)
      (by simp only [volFree, namedObj, Linked.comps, hu]; rfl)
  case cok =>
    refine ⟨⟨NL.defn _ _ _ rfl (by decide +kernel), by decide +kernel, ?_, by decide +kernel, ?_, hnr⟩,
      ?_, ?_, hF.base.ok, hfn, ?_⟩
    · rw [hAu]
      refine Linked.compatTy_none ?_
      show tyCompatIn _ (L.enumRel 2 0) _ _ = true
      simp only [Linked.enumRel, Linked.enums, h0n, h2n, e0, e2]
      decide +kernel
    · simp only [Linked.comps, Linked.enums, hT, show uNaugraph = 2 from rfl, h2n]
      decide +kernel
    · rw [hT]
      exact .ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl)
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzsr
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzm
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzn .nil)))))
    · rw [hAu]
      first
        | refine argsOK_none (u₁ := 0) (u₂ := 2) ?_ ?_
        | refine argsOK_none (u₁ := 2) (u₂ := 0) ?_ ?_
      · simp only [Linked.enumRel, Linked.enums, h0n, h2n, e0, e2, List.map_cons,
          List.map_nil, Ast.Expr.ty]
        decide +kernel
      · simp only [List.length_map, Array.length_toList, List.length_cons, List.length_nil]
        decide +kernel
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact hbg | exact hbc | exact hbl | simp [Passable, Val.Indet]

/-- **`comp_canon = (*dispatch.testcanlab)(g,canong,lab,&sr,M,n);`** at
`processnode`'s types (nauty.c:956). -/
noncomputable abbrev callTcl (p : Nat → SrcPos) (i : Nat) : Stmt :=
  .expr (.mk (.assign (.mk (.var (.global "comp_canon")) pn.ty0 .lvalue (p i))
    (.mk (.call (dispFn p 1 pn.ty10 pn.ty11 (i + 1))
      #[gArg p "g" pn.ty6 (i + 6), gArg p "canong" pn.ty6 (i + 8),
        .mk (.conv .lvalue (.mk (.var (.local "lab")) pn.ty2 .lvalue (p (i + 10))) false false []) pn.ty2 .rvalue
          (p (i + 11)),
        .mk (.addrOf (.mk (.var (.local "sr")) pn.ty0 .lvalue (p (i + 12)))) pn.ty2 .rvalue (p (i + 13)),
        gArg p "m" pn.ty0 (i + 14), gArg p "n" pn.ty0 (i + 16)]
      (.mk pn.ty0 [pn.ty6, pn.ty6, pn.ty2, pn.ty2, pn.ty0, pn.ty0] false true) false) pn.ty0 .rvalue (p (i + 18))))
    pn.ty0 .rvalue (p (i + 19)))

theorem L956_eq (p : Nat → SrcPos) : pn.L956 p = callTcl p 127 := rfl

/-- **`comp_canon = (*dispatch.testcanlab)(…);`** (`callTcl`) over the
caller's heap-mode frame (`reach_vcg_asgCallGLStmt`): `dispatch.testcanlab`
(offset 8) holding naugraph.c's `testcanlab` (`DispatchAt`), the statics
`g`, `canong`, `m`, `n` read from the frame's entry memory, `lab` a pointer
slot and `&sr` a slot's address. The place `comp_canon` (`hlv`, `hlvR`,
`hagR`) in an unshared block `bx` below the entry memory's `next`. -/
theorem reach_callTcl (NL : NautyLink L) (hAu : A.unit = uNauty) (hF : FrB true L m₀ A S M)
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : VCG.OpenSpec L E I W uNaugraph (fd uNaugraph "testcanlab") (fb uNaugraph "testcanlab") Pre Post)
    (hstk : Internal stk) (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hfn : FnBlock M (NL.blk uNaugraph "testcanlab") uNaugraph "testcanlab")
    (hnr : ¬ L.NoreturnFn (fd uNaugraph "testcanlab"))
    {bd bgs bg bcs bc bm bn sl bl : BlockId} {ssr : Slot} {zm zn : Int}
    (hsd : SOK L A nauty m₀ "dispatch" bd) (hLd : Spec.LiveObj m₀ bd 88)
    (hpd : Spec.PtrAt m₀ bd 8 (.blk (NL.blk uNaugraph "testcanlab") 0 .whole))
    (hsg : SOK L A nauty m₀ "g" bgs) (hpg : Spec.PtrAt m₀ bgs 0 (.blk bg 0 .whole))
    (hsc' : SOK L A nauty m₀ "canong" bcs) (hpc : Spec.PtrAt m₀ bcs 0 (.blk bc 0 .whole))
    (hlab : look S "lab" = some ⟨"lab", sl, .ptr, .ptr (.blk bl 0 .whole)⟩) (hsr : look S "sr" = some ssr)
    (hsm : SOK L A nauty m₀ "m" bm) (hm : IntAt m₀ bm 0 zm) (hzm : Fits true 4 zm)
    (hsn : SOK L A nauty m₀ "n" bn) (hn : IntAt m₀ bn 0 zn) (hzn : Fits true 4 zn)
    (hbg : M.isAlive bg) (hbc : M.isAlive bc) (hbl : M.isAlive bl) (hbsr : M.isAlive ssr.b)
    (p : Nat → SrcPos) (i : Nat) {bx : BlockId} {off : Nat}
    (hbx : bx < m₀.next) (hsh : ∀ blk, M.blocks bx = some blk → blk.shared = false) (hkx : ¬ K bx)
    (hpre : Pre log [pb bg, pb bc, pb bl, pb ssr.b, iv zm, iv zn] M)
    (hint : ∀ w log' M', Post log [pb bg, pb bc, pb bl, pb ssr.b, iv zm, iv zn] M w log' M' → ∃ z : Int, w = .int z)
    (hlv : VCG.AsgPlace ⟨L, A⟩ M (.mk (.var (.global "comp_canon")) pn.ty0 .lvalue (p i)) bx off 4 true 4)
    (hlvR : ∀ w log' M', Post log [pb bg, pb bc, pb bl, pb ssr.b, iv zm, iv zn] M w log' M' →
      VCG.AsgPlace ⟨L, A⟩ M' (.mk (.var (.global "comp_canon")) pn.ty0 .lvalue (p i)) bx off 4 true 4)
    (hagR : ∀ w log' M', Post log [pb bg, pb bc, pb bl, pb ssr.b, iv zm, iv zn] M w log' M' →
      VerifiedCC.Logic.AllSub (VerifiedCC.Logic.ValsAgree ⟨L, A⟩ M' M)
        (.mk (.var (.global "comp_canon")) pn.ty0 .lvalue (p i)))
    (bs : List BlockId) (hPK : ∀ w log' M', Post log [pb bg, pb bc, pb bl, pb ssr.b, iv zm, iv zn] M w log' M' →
      ∃ cs, KeepsOn M M' bs cs)
    (hI : I (.stmt (callTcl p i) k A stk M, log))
    (h : ∀ (z : Int) log' M' cs, Post log [pb bg, pb bc, pb bl, pb ssr.b, iv zm, iv zn] M (.int z) log' M' →
      KeepsOn M M' bs cs →
      FrB true L (setMem (overlay m₀ M' bs cs) bx off (VCG.asgBytes 4 z)) A (forget S bs)
        (setMem M' bx off (VCG.asgBytes 4 z)) →
      I (.stmt .null k A stk (setMem M' bx off (VCG.asgBytes 4 z)), log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (setMem M' bx off (VCG.asgBytes 4 z)), log')) :
    Reach (openLTS L E) I W Q (.stmt (callTcl p i) k A stk M, log) := by
  have hT := NL.target
  have h0n : L.units[0]? = some nauty := NL.units _ _ rfl
  have h2n : L.units[2]? = some naugraph := NL.units _ _ rfl
  have hu : L.units[A.unit]? = some nauty := by rw [hAu]; exact h0n
  have e0 : L.enumInt 0 = enumKind nauty.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h0n]
  have e2 : L.enumInt 2 = enumKind naugraph.enums := funext fun e => by simp [Linked.enumInt, Linked.enums, h2n]
  refine reach_vcg_asgCallGLStmt (sym := "testcanlab") (bg := NL.blk uNaugraph "testcanlab")
    (vs := [pb bg, pb bc, pb bl, pb ssr.b, iv zm, iv zn])
    hF hS hstk ?cok hIK hK hbx hsh hkx hI hpre hint ?cfn ?cargs hlv hlvR hagR bs hPK h
  case cargs =>
    show argVals _ _ [_, _, _, _, _, _] = _
    exact argVals_cons' (argVal_of_ptrVal (pv_staticPtr hF hu hsg hpg rfl (by rw [hT]; rfl) (.inl rfl)))
      (argVals_cons' (argVal_of_ptrVal (pv_staticPtr hF hu hsc' hpc rfl (by rw [hT]; rfl) (.inl rfl)))
      (argVals_cons' (argVal_of_ptrVal (hF.ptrVal hlab rfl rfl ⟨rfl, by rw [hT]; rfl⟩))
      (argVals_cons' (argVal_addrLocal (locals_of_look hF hsr))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsm hm rfl))
      (argVals_cons' (argVal_of_pureVal (pv_sok hT hF hu hsn hn rfl)) rfl)))))
  case cfn =>
    exact fnG_disp hF hu hsd hLd hpd (by unfold Linked.comps; rw [hu]; rfl) (by omega) p (i + 1) rfl
      (by rw [hT]; rfl) (by simp only [volFree, namedObj, Linked.comps, hu]; rfl)
  case cok =>
    refine ⟨⟨NL.defn _ _ _ rfl (by decide +kernel), by decide +kernel, ?_, by decide +kernel, ?_, hnr⟩,
      ?_, ?_, hF.base.ok, hfn, ?_⟩
    · rw [hAu]
      refine Linked.compatTy_none ?_
      show tyCompatIn _ (L.enumRel 2 0) _ _ = true
      simp only [Linked.enumRel, Linked.enums, h0n, h2n, e0, e2]
      decide +kernel
    · simp only [Linked.comps, Linked.enums, hT, show uNaugraph = 2 from rfl, h2n]
      decide +kernel
    · rw [hT]
      exact .ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl)
        (.ptr (PtrParam.x86 rfl rfl rfl)
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzm
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) hzn .nil)))))
    · rw [hAu]
      first
        | refine argsOK_none (u₁ := 0) (u₂ := 2) ?_ ?_
        | refine argsOK_none (u₁ := 2) (u₂ := 0) ?_ ?_
      · simp only [Linked.enumRel, Linked.enums, h0n, h2n, e0, e2, List.map_cons,
          List.map_nil, Ast.Expr.ty]
        decide +kernel
      · simp only [List.length_map, Array.length_toList, List.length_cons, List.length_nil]
        decide +kernel
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact hbg | exact hbc | exact hbl | exact hbsr | simp [Passable, Val.Indet]

/-- **nauty.c:624, `firstterminal(lab,level);`** (`reach_callPI`). -/
theorem reach_624 (NL : NautyLink L) (hAu : A.unit = uNauty) (hF : FrB true L m₀ A S M)
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : VCG.OpenSpec L E I W uNauty (fd uNauty "firstterminal") (fb uNauty "firstterminal") Pre Post)
    (hstk : Internal stk) (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hfn : FnBlock M (NL.blk uNauty "firstterminal") uNauty "firstterminal")
    (hnr : ¬ L.NoreturnFn (fd uNauty "firstterminal"))
    {sb bl sv : BlockId} {level : Nat} (hlab : look S "lab" = some ⟨"lab", sb, .ptr, .ptr (.blk bl 0 .whole)⟩)
    (hbl : M.isAlive bl) (hlev : look S "level" = some ⟨"level", sv, .int 4 true 4, .int level⟩)
    (hlv : level < 2 ^ 31)
    (hpre : Pre log [pb bl, iv level] M) (hsc : ∀ w log' M', Post log [pb bl, iv level] M w log' M' → ScalarVal w)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log [pb bl, iv level] M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (p : Nat → SrcPos) (hI : I (.stmt (fp0.L624 p) k A stk M, log))
    (h : ∀ w log' M' cs, Post log [pb bl, iv level] M w log' M' → KeepsOn M M' bs cs →
      FrB true L (overlay m₀ M' bs cs) A (forget S bs) M' → I (.stmt .null k A stk M', log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (fp0.L624 p) k A stk M, log) := by
  rw [L624_eq] at hI ⊢
  exact reach_callPI NL hAu hF (by simp) hS hstk hIK hK hfn hnr hlab hbl hlev hlv hpre hsc bs hPK p 262 hI h

/-- **nauty.c:688, `recover(ptn,level);`** (`reach_callPI`). -/
theorem reach_688 (NL : NautyLink L) (hAu : A.unit = uNauty) (hF : FrB true L m₀ A S M)
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : VCG.OpenSpec L E I W uNauty (fd uNauty "recover") (fb uNauty "recover") Pre Post)
    (hstk : Internal stk) (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hfn : FnBlock M (NL.blk uNauty "recover") uNauty "recover")
    (hnr : ¬ L.NoreturnFn (fd uNauty "recover"))
    {sb bp sv : BlockId} {level : Nat} (hptn : look S "ptn" = some ⟨"ptn", sb, .ptr, .ptr (.blk bp 0 .whole)⟩)
    (hbp : M.isAlive bp) (hlev : look S "level" = some ⟨"level", sv, .int 4 true 4, .int level⟩)
    (hlv : level < 2 ^ 31)
    (hpre : Pre log [pb bp, iv level] M) (hsc : ∀ w log' M', Post log [pb bp, iv level] M w log' M' → ScalarVal w)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log [pb bp, iv level] M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (p : Nat → SrcPos) (hI : I (.stmt (fp0.L688 p) k A stk M, log))
    (h : ∀ w log' M' cs, Post log [pb bp, iv level] M w log' M' → KeepsOn M M' bs cs →
      FrB true L (overlay m₀ M' bs cs) A (forget S bs) M' → I (.stmt .null k A stk M', log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (fp0.L688 p) k A stk M, log) := by
  rw [L688_eq] at hI ⊢
  exact reach_callPI NL hAu hF (by simp) hS hstk hIK hK hfn hnr hptn hbp hlev hlv hpre hsc bs hPK p 581 hI h

/-- info: 'LvccNautyProofs.C.SearchCalls.reach_624' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_624
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_688' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_688
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_callBreakout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_callBreakout
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_callNode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_callNode
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_callMtc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_callMtc
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_591' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_591
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_callMtcG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_callMtcG
/-- info: 'LvccNautyProofs.C.SearchCalls.pv_elemAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pv_elemAt
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_callProc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_callProc
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_callLongprune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_callLongprune
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_callFmperm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_callFmperm
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_callFmptn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_callFmptn
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_callOrbjoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_callOrbjoin
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_callUpd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_callUpd
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_callTcl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_callTcl


/-! ### The heap stores `arr[x] = rhs;` (nauty.c:594, 616, 787) -/

/-- **`arr[x]` as a store's designator**: `arr` a static pointer of type `pt`,
`x` an `int` local of type `xt`, cells of `w` bytes of type `et`, the
frontend's `*(arr + x)` at positions `j` to `j + 5`. -/
noncomputable abbrev elemLhs (p : Nat → SrcPos) (arr x : String) (pt xt et : QualType) (w j : Nat) : Ast.Expr :=
  .mk (.deref (.mk (.ptrAdd
      (.mk (.conv .lvalue (.mk (.var (.global arr)) pt .lvalue (p j)) false false []) pt .rvalue (p (j + 1)))
      (.mk (.conv .lvalue (.mk (.var (.local x)) xt .lvalue (p (j + 2))) false false []) xt .rvalue (p (j + 3)))
      w false) pt .rvalue (p (j + 4))) true) et .lvalue (p (j + 5))

/-- `arr[x] = rhs;` at positions `j` to `j + 5` (the designator) and `l` (the assignment). -/
noncomputable abbrev elemStore (p : Nat → SrcPos) (arr x : String) (pt xt et : QualType) (w j : Nat)
    (rhs : Ast.Expr) (ty : QualType) (l : SrcPos) : Stmt :=
  .expr (.mk (.assign (elemLhs p arr x pt xt et w j) rhs) ty .rvalue l)

/-- **`arr[x] = rhs;`** (`FT.reach_idxStore`): `arr` a static holding the
start of a block `bd` below the frame's entry memory's `next`, live for `sz`
bytes at alignment `w`, writable and not kept, `x` an `int` slot holding `v`
with cell `v` in range, `rhs` reading `z`: the frame holds at the entry
memory with cell `v` of `bd` written. -/
theorem reach_elemStore {heap : Bool} (hF : FrB heap L m₀ A S M)
    (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next) {P : Ast.Program} (hu : L.units[A.unit]? = some P)
    {arr x : String} {bs bd : BlockId} (hs : SOK L A P m₀ arr bs) (hp : Spec.PtrAt m₀ bs 0 (.blk bd 0 .whole))
    {pt xt et : QualType} (htp : ptrTy pt = true) (hap : accessOf L.target (L.enums A.unit) pt = some (.ptr, 8))
    (hlo : LayOK L A xt (.int 4 true 4)) {w : Nat} (hw : 0 < w) (het : intTy et = true)
    (hae : accessOf L.target (L.enums A.unit) et = some (.int w true, w))
    {sx : BlockId} {v : Nat} (hx : look S x = some ⟨x, sx, .int 4 true 4, .int v⟩)
    (hbd : bd < m₀.next) (hKb : ¬ K bd) {sz : Nat} (hL : Spec.LiveAt m₀ bd sz w) (hWr : Writable m₀ bd sz)
    (hj : w * v + w ≤ sz) {rhs : Ast.Expr} {z : Int} (hr : pureVal ⟨L, A⟩ M rhs = some z)
    (p : Nat → SrcPos) (j : Nat) {ty : QualType} {l : SrcPos}
    (hI : I (.stmt (elemStore p arr x pt xt et w j rhs ty l) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bd (w * v) ((bytesOfInt w z).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (elemStore p arr x pt xt et w j rhs ty l) k A stk M, log) := by
  have h1 : ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.global arr)) pt .lvalue (p j)) false false [])
      pt .rvalue (p (j + 1))) = some (.blk bd 0 .whole) :=
    pv_staticPtr hF hu hs hp htp hap (.inl rfl)
  have h2 : pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local x)) xt .lvalue (p (j + 2))) false false [])
      xt .rvalue (p (j + 3))) = some (v : Int) :=
    hF.pureVal hx rfl rfl hlo
  exact FT.reach_idxStore hIK hF h1 hbd hKb hK hw hL hWr hj h2 hr het hae
    (by simp [volFree, namedObj, ptrObj, pendAcc]) hI h

/-- nauty.c:594, `firstcode[level] = (short)refcode;`. -/
theorem L594_eq (p : Nat → SrcPos) : fp0.L594 p = elemStore p "firstcode" "level" fp0.ty27 fp0.ty3 fp0.ty28 2 119
    (.mk (.conv .cast (.mk (.conv .lvalue (.mk (.var (.local "refcode")) fp0.ty3 .lvalue (p 125)) false false [])
      fp0.ty3 .rvalue (p 126)) true false []) fp0.ty28 .rvalue (p 127)) fp0.ty28 (p 128) := rfl

/-- nauty.c:616, `firsttc[level] = tc;`. -/
theorem L616_eq (p : Nat → SrcPos) : fp0.L616 p = elemStore p "firsttc" "level" fp0.ty22 fp0.ty3 fp0.ty3 4 213
    (.mk (.conv .lvalue (.mk (.var (.local "tc")) fp0.ty3 .lvalue (p 219)) false false []) fp0.ty3 .rvalue (p 220))
    fp0.ty3 (p 221) := rfl

/-- nauty.c:787, `canoncode[level] = code;` (the `if (comp_canon > 0)` body). -/
theorem L787_eq (p : Nat → SrcPos) : on0.L787 p = elemStore p "canoncode" "level" on0.ty29 on0.ty3 on0.ty28 2 224
    (.mk (.conv .lvalue (.mk (.var (.local "code")) on0.ty28 .lvalue (p 230)) false false []) on0.ty28 .rvalue (p 231))
    on0.ty28 (p 232) := rfl

/-- **nauty.c:594, `firstcode[level] = (short)refcode;`**: the static
`firstcode` holding the start of `bf` (live, writable, not kept, room for cell
`level`), `level` and `refcode` `int` slots: the frame holds at the entry
memory with cell `level` of `bf` the `short` conversion of `refcode`. -/
theorem reach_594 (hT : L.target = Target.x86_64_linux) {heap : Bool} (hF : FrB heap L m₀ A S M)
    (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {bs bf : BlockId} (hs : SOK L A nauty m₀ "firstcode" bs) (hp : Spec.PtrAt m₀ bs 0 (.blk bf 0 .whole))
    {sl sr : BlockId} {level : Nat} {rc : Int}
    (hlev : look S "level" = some ⟨"level", sl, .int 4 true 4, .int level⟩)
    (hrc : look S "refcode" = some ⟨"refcode", sr, .int 4 true 4, .int rc⟩)
    (hbd : bf < m₀.next) (hKb : ¬ K bf) {sz : Nat} (hL : Spec.LiveAt m₀ bf sz 2) (hWr : Writable m₀ bf sz)
    (hj : 2 * level + 2 ≤ sz) (p : Nat → SrcPos) (hI : I (.stmt (fp0.L594 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bf (2 * level) ((bytesOfInt 2 (convInt L.target .short rc)).map AByte.int))
      A S M' → (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (fp0.L594 p) k A stk M, log) := by
  rw [L594_eq] at hI ⊢
  have hr0 : pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local "refcode")) fp0.ty3 .lvalue (p 125))
      false false []) fp0.ty3 .rvalue (p 126)) = some rc := hF.pureVal hrc rfl rfl ⟨rfl, by rw [hT]; rfl⟩
  have hr : pureVal ⟨L, A⟩ M (.mk (.conv .cast (.mk (.conv .lvalue (.mk (.var (.local "refcode")) fp0.ty3 .lvalue
      (p 125)) false false []) fp0.ty3 .rvalue (p 126)) true false []) fp0.ty28 .rvalue (p 127)) =
      some (convInt L.target .short rc) := by
    simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals] at hr0 ⊢
    rw [hr0]
    simp (config := { decide := true }) only [↓reduceIte, Option.map_some]
  exact reach_elemStore hF hIK hK hu hs hp rfl (by rw [hT]; rfl) ⟨rfl, by rw [hT]; rfl⟩ (by omega) rfl
    (by rw [hT]; rfl) hlev hbd hKb hL hWr hj hr p 119 hI h

/-- **nauty.c:616, `firsttc[level] = tc;`**: the static `firsttc` holding the
start of `bt` (live, writable, not kept, room for cell `level`), `level` and
`tc` `int` slots: the frame holds at the entry memory with cell `level` of `bt`
the value of `tc`. -/
theorem reach_616 (hT : L.target = Target.x86_64_linux) {heap : Bool} (hF : FrB heap L m₀ A S M)
    (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {bs bt : BlockId} (hs : SOK L A nauty m₀ "firsttc" bs) (hp : Spec.PtrAt m₀ bs 0 (.blk bt 0 .whole))
    {sl st : BlockId} {level : Nat} {tc : Int}
    (hlev : look S "level" = some ⟨"level", sl, .int 4 true 4, .int level⟩)
    (htc : look S "tc" = some ⟨"tc", st, .int 4 true 4, .int tc⟩)
    (hbd : bt < m₀.next) (hKb : ¬ K bt) {sz : Nat} (hL : Spec.LiveAt m₀ bt sz 4) (hWr : Writable m₀ bt sz)
    (hj : 4 * level + 4 ≤ sz) (p : Nat → SrcPos) (hI : I (.stmt (fp0.L616 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bt (4 * level) ((bytesOfInt 4 tc).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (fp0.L616 p) k A stk M, log) := by
  rw [L616_eq] at hI ⊢
  exact reach_elemStore hF hIK hK hu hs hp rfl (by rw [hT]; rfl) ⟨rfl, by rw [hT]; rfl⟩ (by omega) rfl
    (by rw [hT]; rfl) hlev hbd hKb hL hWr hj (hF.pureVal htc rfl rfl ⟨rfl, by rw [hT]; rfl⟩) p 213 hI h

/-- **nauty.c:787, `canoncode[level] = code;`** (the body of
`if (comp_canon > 0)`): the static `canoncode` holding the start of `bc`
(live, writable, not kept, room for cell `level`), `level` an `int` slot and
`code` a `short` slot: the frame holds at the entry memory with cell `level`
of `bc` the value of `code`. -/
theorem reach_787 (hT : L.target = Target.x86_64_linux) {heap : Bool} (hF : FrB heap L m₀ A S M)
    (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {bs bc : BlockId} (hs : SOK L A nauty m₀ "canoncode" bs) (hp : Spec.PtrAt m₀ bs 0 (.blk bc 0 .whole))
    {sl sc : BlockId} {level : Nat} {code : Int}
    (hlev : look S "level" = some ⟨"level", sl, .int 4 true 4, .int level⟩)
    (hcode : look S "code" = some ⟨"code", sc, .int 2 true 2, .int code⟩)
    (hbd : bc < m₀.next) (hKb : ¬ K bc) {sz : Nat} (hL : Spec.LiveAt m₀ bc sz 2) (hWr : Writable m₀ bc sz)
    (hj : 2 * level + 2 ≤ sz) (p : Nat → SrcPos) (hI : I (.stmt (on0.L787 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bc (2 * level) ((bytesOfInt 2 code).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (on0.L787 p) k A stk M, log) := by
  rw [L787_eq] at hI ⊢
  exact reach_elemStore hF hIK hK hu hs hp rfl (by rw [hT]; rfl) ⟨rfl, by rw [hT]; rfl⟩ (by omega) rfl
    (by rw [hT]; rfl) hlev hbd hKb hL hWr hj (hF.pureVal hcode rfl rfl ⟨rfl, by rw [hT]; rfl⟩) p 224 hI h

/-- **`base[idx]` reads the heap**, any base pointer expression: `base`
reading the start of a block `b` live for `sz` bytes, `idx` reading `v` with
`4 * v ≤ sz`, the cell at `4 * v` the `int` `z`. -/
theorem pv_elemG {M : Mem} {base idx : Ast.Expr} {b : BlockId}
    (hp : ptrVal ⟨L, A⟩ M base = some (.blk b 0 .whole)) {v : Nat} (hi : pureVal ⟨L, A⟩ M idx = some (v : Int))
    {sz al : Nat} (hL : Spec.LiveAt M b sz al) (hk : 4 * v ≤ sz) {z : Int}
    (hc : cellValAt M b (4 * v) 4 true 4 = some z) {pt et ty : QualType} (het : intTy et = true)
    (hae : accessOf L.target (L.enums A.unit) et = some (.int 4 true, 4)) {sb f₁ f₂ : Bool} {rp : List ConvKind}
    {cat c' : ValueCat} {l₁ l₂ l₃ : SrcPos}
    (hv : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd base idx 4 false) pt cat l₁) sb) et .lvalue l₂) = true) :
    pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd base idx 4 false) pt cat l₁) sb) et .lvalue l₂)
      f₁ f₂ rp) ty c' l₃) = some z := by
  obtain ⟨blk, hb, ha, ho, hsz, -⟩ := hL
  have h3 := ptrVal_ptrAdd (sz := 4) (pt := pt) (cat := cat) (l := l₁) hp hi hb ha ho (by omega)
    (by omega) (by omega)
  rw [pureVal_derefInt het hv h3 hae]
  have he : (((0 : Nat) : Int) + (v : Int) * ((4 : Nat) : Int)).toNat = 4 * v := by omega
  rw [he]; exact hc

/-- **nauty.c:936's body, `workperm[firstlab[i]] = lab[i];`** (the index
read from the heap): the statics `workperm` and `firstlab` holding the starts
of `bw` and `bf`, the local `lab` the start of `bl`, `i` an `int` slot;
`firstlab[i]` reading `j` and `lab[i]` reading `z` in the frame's memory,
`bw` live, writable and not kept with room for cell `j`: the frame holds at
the entry memory with cell `j` of `bw` the value `z`. The `for` loop around it
(`pn.L936_3`) is the caller's. -/
theorem reach_936 (hT : L.target = Target.x86_64_linux) {heap : Bool} (hF : FrB heap L m₀ A S M)
    (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {bws bw bfs bf : BlockId} (hsw : SOK L A nauty m₀ "workperm" bws) (hpw : Spec.PtrAt m₀ bws 0 (.blk bw 0 .whole))
    (hsf : SOK L A nauty m₀ "firstlab" bfs) (hpf : Spec.PtrAt m₀ bfs 0 (.blk bf 0 .whole))
    {sl bl si : BlockId} {i : Nat} (hlab : look S "lab" = some ⟨"lab", sl, .ptr, .ptr (.blk bl 0 .whole)⟩)
    (hi : look S "i" = some ⟨"i", si, .int 4 true 4, .int i⟩)
    {szf alf : Nat} (hLf : Spec.LiveAt M bf szf alf) (hkf : 4 * i ≤ szf) {j : Nat}
    (hcf : cellValAt M bf (4 * i) 4 true 4 = some (j : Int))
    {szl all : Nat} (hLl : Spec.LiveAt M bl szl all) (hkl : 4 * i ≤ szl) {z : Int}
    (hcl : cellValAt M bl (4 * i) 4 true 4 = some z)
    (hbd : bw < m₀.next) (hKb : ¬ K bw) {sz : Nat} (hL : Spec.LiveAt m₀ bw sz 4) (hWr : Writable m₀ bw sz)
    (hj : 4 * j + 4 ≤ sz) (p : Nat → SrcPos) (hI : I (.stmt (pn.L936_2 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bw (4 * j) ((bytesOfInt 4 z).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (pn.L936_2 p) k A stk M, log) := by
  unfold pn.L936_2 at hI ⊢
  have hlo : LayOK L A pn.ty0 (.int 4 true 4) := ⟨rfl, by rw [hT]; rfl⟩
  have hiv : pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local "i")) pn.ty0 .lvalue (p 44)) false false [])
      pn.ty0 .rvalue (p 45)) = some (i : Int) := hF.pureVal hi rfl rfl hlo
  have hix : pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local "i")) pn.ty0 .lvalue (p 53)) false false [])
      pn.ty0 .rvalue (p 54)) = some (i : Int) := hF.pureVal hi rfl rfl hlo
  have hpf' := pv_staticPtr (t := pn.ty2) (t' := pn.ty2) (l := p 42) (l' := p 43) (f₁ := false) (f₂ := false)
    (rp := []) (cat := .rvalue) hF hu hsf hpf rfl (by rw [hT]; rfl) (.inl rfl)
  have hpl : ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local "lab")) pn.ty2 .lvalue (p 51)) false false [])
      pn.ty2 .rvalue (p 52)) = some (.blk bl 0 .whole) := hF.ptrVal hlab rfl rfl ⟨rfl, by rw [hT]; rfl⟩
  exact FT.reach_idxStore hIK hF
    (pv_staticPtr hF hu hsw hpw rfl (by rw [hT]; rfl) (.inl rfl)) hbd hKb hK (by omega) hL hWr hj
    (pv_elemG hpf' hiv hLf hkf hcf rfl (by rw [hT]; rfl) (by simp [volFree, namedObj, ptrObj, pendAcc]))
    (pv_elemG hpl hix hLl hkl hcl rfl (by rw [hT]; rfl) (by simp [volFree, namedObj, ptrObj, pendAcc]))
    rfl (by rw [hT]; rfl) (by simp [volFree, namedObj, ptrObj, pendAcc]) hI h

/-- **nauty.c:787, `if (comp_canon > 0) canoncode[level] = code;`**
(`reach_vcg_iteC`, then `reach_787`): the static `comp_canon` holding the
`int` `cc`; on `0 < cc` the frame holds, at the entry memory after the
test's observations, with cell `level` of `bc` the value of `code`; otherwise
at that memory unchanged. -/
theorem reach_787ite (hT : L.target = Target.x86_64_linux) {heap : Bool} (hF : FrB heap L m₀ A S M)
    (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {bcs : BlockId} {cc : Int} (hscc : SOK L A nauty m₀ "comp_canon" bcs) (hcc : IntAt m₀ bcs 0 cc)
    {bs bc : BlockId} (hs : SOK L A nauty m₀ "canoncode" bs) (hp : Spec.PtrAt m₀ bs 0 (.blk bc 0 .whole))
    {sl sc : BlockId} {level : Nat} {code : Int}
    (hlev : look S "level" = some ⟨"level", sl, .int 4 true 4, .int level⟩)
    (hcode : look S "code" = some ⟨"code", sc, .int 2 true 2, .int code⟩)
    (hbd : bc < m₀.next) (hKb : ¬ K bc) {sz : Nat} (hL : Spec.LiveAt m₀ bc sz 2) (hWr : Writable m₀ bc sz)
    (hj : 2 * level + 2 ≤ sz) (p : Nat → SrcPos) (hI : I (.stmt (on0.L787_2 p) k A stk M, log))
    (ht : ∀ cs M', FrB heap L (setMem (addCons m₀ cs) bc (2 * level) ((bytesOfInt 2 code).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → 0 < cc → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log))
    (hf : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < m₀.next) → ¬ 0 < cc →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (on0.L787_2 p) k A stk M, log) := by
  unfold on0.L787_2 at hI ⊢
  have ha := pv_sok hT hF hu hscc hcc (t := on0.ty3) rfl (l := p 220) (l' := p 221) (f₁ := false) (f₂ := false)
    (rp := []) (cat := .rvalue)
  have hv : pureVal ⟨L, A⟩ M (.mk (.cmp .gt (.signed 32) (.mk (.conv .lvalue (.mk (.var (.global "comp_canon"))
      on0.ty3 .lvalue (p 220)) false false []) on0.ty3 .rvalue (p 221)) (.mk (.intConst 0) on0.ty3 .rvalue (p 222))
      false) on0.ty3 .rvalue (p 223)) = some (if cmpNum .gt cc 0 then 1 else 0) := by
    simp only [pureVal, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty] at ha ⊢
    rw [ha]; rfl
  refine reach_vcg_iteC hIK hF (condVal_of_pureVal hv) hK hI ?_ ?_
  · intro cs M' hF' _ hK' hx hI'
    have hpos : 0 < cc := by
      by_cases hn : 0 < cc
      · exact hn
      · simp [cmpNum, hn] at hx
    exact reach_787 hT hF' hIK hK' hu hs hp hlev hcode hbd hKb hL hWr hj p hI'
      (fun M'' h1 h2 h3 => ht cs M'' h1 h2 hpos h3)
  · intro cs M' hF' _ hK' hx hI'
    have hn : ¬ 0 < cc := by
      intro hpos; simp [cmpNum, hpos] at hx
    exact hf cs M' hF' hK' hn hI'

/-- info: 'LvccNautyProofs.C.SearchCalls.reach_elemStore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_elemStore
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_594' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_594
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_616' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_616
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_787' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_787
/-- info: 'LvccNautyProofs.C.SearchCalls.pv_elemG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pv_elemG
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_936' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_936
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_787ite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_787ite

end

/-! ### nauty.c:936's loop -/

section
open LvccNautyProofs.C.FT

/-- `LiveAt` from equal blocks. -/
theorem liveB {m m' : Mem} {b : BlockId} (he : m'.blocks b = m.blocks b) {sz al : Nat} (h : Spec.LiveAt m b sz al) :
    Spec.LiveAt m' b sz al := by
  obtain ⟨blk, hb, r⟩ := h; exact ⟨blk, he ▸ hb, r⟩

/-- `cellValAt` from equal blocks. -/
theorem cvB {m m' : Mem} {b : BlockId} (he : m'.blocks b = m.blocks b) (off n : Nat) (sg : Bool) (al : Nat) :
    cellValAt m' b off n sg al = cellValAt m b off n sg al := by
  unfold cellValAt; rw [he]

/-- A second update of a slot overrides the first. -/
theorem upd_upd (S : List Scope) (x : String) (a b : SV) : upd (upd S x a) x b = upd S x b := by
  unfold upd updL; simp only [List.map_map]; congr 1; funext s; simp only [Function.comp]
  congr 1; rw [List.map_map]; congr 1; funext t; by_cases h : t.x = x <;> simp [h]

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **A `for` loop on a condition** over a frame of either mode
(`reach_forC`, `FrB.observed`), as `reach_vcg_iteC`. -/
theorem reach_forCB (hIK : VCG.IKeep I K) {heap : Bool} (hF : FrB heap L m₀ A S M) {c : Ast.Expr}
    {st : Option Ast.Expr} {body : Stmt} {i : ForInit} {x : Int} (hv : condVal ⟨L, A⟩ M c = some x)
    (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt (.for (some c) st body i) k A stk M, log))
    (ht : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < m₀.next) → x ≠ 0 →
      I (.stmt body (.loopFor (some c) st body i k) A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopFor (some c) st body i k) A stk M', log))
    (hf : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < m₀.next) → x = 0 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.for (some c) st body i) k A stk M, log) :=
  reach_forC hIK hv hI (fun _ ho hx hI' => let ⟨cs, h⟩ := hF.observed ho; ht cs _ h hK hx hI')
    (fun _ ho hx hI' => let ⟨cs, h⟩ := hF.observed ho; hf cs _ h hK hx hI')
end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {stk : List Frame}

/-- **936's loop invariant** at pass `j`: the frame's entry memory `m₂` is
`m₁` but for `bw`'s bytes, the cells `f t` (`t < j`) holding `g t`, every
other cell of `bw` `m₁`'s. -/
def WpInv (L : Linked) (K : BlockId → Prop) (heap : Bool) (m₁ : Mem) (A : Act) (S : List Scope) (bw : BlockId)
    (sz N : Nat) (f : Nat → Nat) (g : Nat → Int) (j : Nat) (A' : Act) (M : Mem) : Prop :=
  A' = A ∧ j ≤ N ∧ ∃ m₂, FrB heap L m₂ A (upd S "i" (.int (j : Int))) M ∧ (∀ b, K b → b < m₂.next) ∧
    m₂.next = m₁.next ∧ (∀ b, b ≠ bw → m₂.blocks b = m₁.blocks b) ∧ AttrsFrame m₁ m₂ ∧
    Spec.LiveAt m₂ bw sz 4 ∧ (∀ t, t < j → cellValAt m₂ bw (4 * f t) 4 true 4 = some (g t)) ∧
    (∀ o, (∀ t, t < j → f t ≠ o) → cellValAt m₂ bw (4 * o) 4 true 4 = cellValAt m₁ bw (4 * o) 4 true 4)

set_option maxHeartbeats 4000000 in
/-- **nauty.c:936, `for (i = 0; i < n; ++i) workperm[firstlab[i]] = lab[i];`**
from pass `j` (after `i = 0`): `firstlab`'s cells `f t` and `lab`'s `g t`
(`t < n`), `f` injective with every cell `f t` in `workperm`'s block `bw`: at
the exit cell `f t` of `bw` holds `g t`, every other cell of `bw` as on entry. -/
theorem reach_936loop (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) (p : Nat → SrcPos)
    {heap : Bool} {m₁ : Mem} {A : Act} {S : List Scope} {kl : Cont}
    (hu : L.units[A.unit]? = some nauty)
    {bn : BlockId} {N : Nat} (hsn : SOK L A nauty m₁ "n" bn) (hnv : IntAt m₁ bn 0 N) (hN : N < 2 ^ 31)
    {bws bw : BlockId} (hsw : SOK L A nauty m₁ "workperm" bws) (hpw : Spec.PtrAt m₁ bws 0 (.blk bw 0 .whole))
    {bfs bf : BlockId} (hsf : SOK L A nauty m₁ "firstlab" bfs) (hpf : Spec.PtrAt m₁ bfs 0 (.blk bf 0 .whole))
    (hbn : bn ≠ bw) (hbws : bws ≠ bw) (hbfs : bfs ≠ bw)
    {sl bl si : BlockId} {v₀ : SV} (hlab : look S "lab" = some ⟨"lab", sl, .ptr, .ptr (.blk bl 0 .whole)⟩)
    (hi : look S "i" = some ⟨"i", si, .int 4 true 4, v₀⟩)
    {f : Nat → Nat} {g : Nat → Int}
    (hbf : bf ≠ bw) (hbfl : bf < m₁.next) {szf alf : Nat} (hLf : Spec.LiveAt m₁ bf szf alf) (hkf : 4 * N ≤ szf)
    (hcf : ∀ t, t < N → cellValAt m₁ bf (4 * t) 4 true 4 = some (f t : Int))
    (hbl : bl ≠ bw) (hbll : bl < m₁.next) {szl all : Nat} (hLl : Spec.LiveAt m₁ bl szl all) (hkl : 4 * N ≤ szl)
    (hcl : ∀ t, t < N → cellValAt m₁ bl (4 * t) 4 true 4 = some (g t))
    (hbd : bw < m₁.next) (hKb : ¬ K bw) {sz : Nat} (hWr : Writable m₁ bw sz)
    (hfj : ∀ t, t < N → 4 * f t + 4 ≤ sz) (hinj : ∀ a b, a < N → b < N → f a = f b → a = b)
    (hk : ∀ m₂ M, FrB heap L m₂ A (upd S "i" (.int (N : Int))) M → (∀ b, K b → b < m₂.next) →
      m₂.next = m₁.next → (∀ b, b ≠ bw → m₂.blocks b = m₁.blocks b) → AttrsFrame m₁ m₂ →
      Spec.LiveAt m₂ bw sz 4 → (∀ t, t < N → cellValAt m₂ bw (4 * f t) 4 true 4 = some (g t)) →
      (∀ o, (∀ t, t < N → f t ≠ o) → cellValAt m₂ bw (4 * o) 4 true 4 = cellValAt m₁ bw (4 * o) 4 true 4) →
      I (.stmt .null kl A stk M, log) → Reach (openLTS L E) I W Q (.stmt .null kl A stk M, log))
    (j : Nat) (M : Mem) (hInv : WpInv L K heap m₁ A S bw sz N f g j A M)
    (hI : I (.stmt (pn.L936_3 p) kl A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (pn.L936_3 p) kl A stk M, log) := by
  refine reach_vcg_loop (WpInv L K heap m₁ A S bw sz N f g) (fun j => N - j) ?_ j A M hInv hI
  rintro j A' M' ⟨hA', hjN, m₂, hF₂, hK₂, hn₂, he₂, hA₂, hL₂, hW₂, hO₂⟩ hI₂ ih
  subst A'
  have hlo : LayOK L A pn.ty0 (.int 4 true 4) := ⟨rfl, by rw [hT]; rfl⟩
  have look_i : look (upd S "i" (.int (j : Int))) "i" = some ⟨"i", si, .int 4 true 4, .int (j : Int)⟩ :=
    look_upd_self hi
  have look_lab : look (upd S "i" (.int (j : Int))) "lab" = some ⟨"lab", sl, .ptr, .ptr (.blk bl 0 .whole)⟩ :=
    look_upd_ne (by decide) hlab
  have hsn₂ : SOK L A nauty m₂ "n" bn := hsn.of hA₂ hn₂
  have hnv₂ : IntAt m₂ bn 0 N := intAt_blocks (he₂ bn hbn) hnv
  unfold pn.L936_3 at hI₂ ⊢
  refine reach_forCB hIK hF₂ (cv_cmpStatic hT hF₂ hu hsn₂ hnv₂ look_i rfl rfl rfl hlo .lt) hK₂ hI₂ ?_ ?_
  · intro cs₁ M₃ hF₃ hK₃ hx hI₃
    have hj : j < N := by
      by_cases h : (j : Int) < N
      · omega
      · simp [cmpNum, h] at hx
    have hblk : ∀ b, b ≠ bw → (addCons m₂ cs₁).blocks b = m₁.blocks b := fun b hb => he₂ b hb
    have hA₃ : AttrsFrame m₁ (addCons m₂ cs₁) := AttrsFrame.trans hA₂ (attrsFrame_addCons m₂ cs₁)
    have hsw₃ : SOK L A nauty (addCons m₂ cs₁) "workperm" bws := hsw.of hA₃ hn₂
    have hsf₃ : SOK L A nauty (addCons m₂ cs₁) "firstlab" bfs := hsf.of hA₃ hn₂
    have hpw₃ : Spec.PtrAt (addCons m₂ cs₁) bws 0 (.blk bw 0 .whole) := by
      unfold Spec.PtrAt ptrCellAt at hpw ⊢; rw [hblk bws hbws]; exact hpw
    have hpf₃ : Spec.PtrAt (addCons m₂ cs₁) bfs 0 (.blk bf 0 .whole) := by
      unfold Spec.PtrAt ptrCellAt at hpf ⊢; rw [hblk bfs hbfs]; exact hpf
    have hMb : ∀ b, b < m₁.next → b ≠ bw → M₃.blocks b = m₁.blocks b := fun b hb hne =>
      (blocks_lt hF₃ (show b < (addCons m₂ cs₁).next by rw [addCons_next, hn₂]; exact hb)).trans (hblk b hne)
    have hLf₃ : Spec.LiveAt M₃ bf szf alf := liveB (hMb bf hbfl hbf) hLf
    have hcf₃ : cellValAt M₃ bf (4 * j) 4 true 4 = some (f j : Int) := by
      rw [cvB (hMb bf hbfl hbf)]; exact hcf j hj
    have hLl₃ : Spec.LiveAt M₃ bl szl all := liveB (hMb bl hbll hbl) hLl
    have hcl₃ : cellValAt M₃ bl (4 * j) 4 true 4 = some (g j) := by
      rw [cvB (hMb bl hbll hbl)]; exact hcl j hj
    have hL₃ : Spec.LiveAt (addCons m₂ cs₁) bw sz 4 := hL₂
    have hWr₃ : Writable (addCons m₂ cs₁) bw sz := writable_attrs hA₃ hWr
    have hbd₃ : bw < (addCons m₂ cs₁).next := by rw [addCons_next, hn₂]; exact hbd
    refine reach_936 hT hF₃ hIK hK₃ hu hsw₃ hpw₃ hsf₃ hpf₃ look_lab look_i hLf₃ (by omega) hcf₃ hLl₃ (by omega)
      hcl₃ hbd₃ hKb hL₃ hWr₃ (hfj j hj) p hI₃ ?_
    intro M₄ hF₄ hK₄ hI₄
    have hl : ((bytesOfInt 4 (g j)).map AByte.int).length = 4 := by simp [bytesOfInt]
    have hsl : SlotAt (addCons m₂ cs₁) bw (4 * f j) 4 4 :=
      slotAt_of_live (by decide) hL₃ hWr₃ (hfj j hj) (Nat.dvd_mul_right 4 _)
    refine VCG.reach_vcg_nullForInc (pre := true) (inc := true) hIK hF₄ look_i rfl rfl hlo (kl := .int) rfl
      (kc := .int) rfl (sg' := true) (w := 32) rfl
      (Cheap.cv_int hT (by omega) (by omega)) (intArith_add_signed ⟨by simp; omega, by simp; omega⟩)
      (Cheap.cv_int hT (by omega) (by omega)) (v' := ((j + 1 : Nat) : Int))
      (by rw [wrapInt_signed (by simp; omega) (by simp; omega) (by decide)]; push_cast; rfl)
      (fun b hb => by simpa using hK₄ b hb) hI₄ ?_
    intro M₅ hF₅ _ hI₅
    rw [upd_upd] at hF₅
    refine ih (j + 1) A M₅ ⟨rfl, by omega, _, hF₅, fun b hb => by simpa using hK₄ b hb,
      by rw [setMem_next]; exact hn₂, fun b hb => by rw [setMem_blocks_ne hb]; exact hblk b hb,
      AttrsFrame.trans hA₃ (attrsFrame_setMem _ _ _ _), VCG.LiveAt.setMem hL₃, ?_, ?_⟩ (by omega) hI₅
    · intro t ht
      by_cases htj : t = j
      · subst htj
        rw [cellValAt_setMem_self hsl.readAt, wrap_cellVal (hcl t hj)]
      · have hne : f t ≠ f j := fun h => htj (hinj t j (by omega) hj h)
        rw [cellValAt_setMem_disjoint (by rw [hl]; omega)]
        exact hW₂ t (by omega)
    · intro o ho
      have hne := ho j (by omega)
      rw [cellValAt_setMem_disjoint (by rw [hl]; omega)]
      exact hO₂ o (fun t ht => ho t (by omega))
  · intro cs₁ M₃ hF₃ hK₃ hx hI₃
    have hj : j = N := by
      by_cases h : (j : Int) < N
      · simp [cmpNum, h] at hx
      · omega
    subst hj
    exact hk _ M₃ hF₃ hK₃ hn₂ (fun b hb => he₂ b hb) (AttrsFrame.trans hA₂ (attrsFrame_addCons m₂ cs₁)) hL₂ hW₂
      hO₂ hI₃
end

/-- info: 'LvccNautyProofs.C.SearchCalls.reach_forCB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_forCB
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_936loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_936loop

/-! ### nauty's stores through its parameters and statics (425, 426, 428, 468, 512) -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {stk : List Frame}

set_option maxHeartbeats 4000000 in
/-- **A fill loop `for (; c; ++i) body`** from pass `j`, `body` storing the
`int` `g j` at cell `f j` of `bw` (`hbody`), `c` testing `i < N` (`hc`), `f`
injective with every cell in `bw`: at the exit cell `f t` of `bw` holds `g t`
(`t < N`), every other cell of `bw` as on entry (`WpInv`). -/
theorem reach_fillLoop (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K)
    {heap : Bool} {m₁ : Mem} {A : Act} {S : List Scope} {kl : Cont} {N : Nat} (hN : N < 2 ^ 31)
    {si : BlockId} {v₀ : SV} (hi : look S "i" = some ⟨"i", si, .int 4 true 4, v₀⟩)
    {t : QualType} (hlo : LayOK L A t (.int 4 true 4)) (htk : t.ty = .int .int) {l l' : SrcPos}
    {c : Ast.Expr} {body : Stmt} {i0 : ForInit}
    {bw : BlockId} {sz : Nat} (hWr : Writable m₁ bw sz)
    {f : Nat → Nat} {g : Nat → Int} (hfj : ∀ t, t < N → 4 * f t + 4 ≤ sz)
    (hinj : ∀ a b, a < N → b < N → f a = f b → a = b) (hg : ∀ t, t < N → wrapInt true 4 (g t) = g t)
    (hc : ∀ (j : Nat) m₂ M, FrB heap L m₂ A (upd S "i" (.int (j : Int))) M → m₂.next = m₁.next → AttrsFrame m₁ m₂ →
      (∀ b, b ≠ bw → m₂.blocks b = m₁.blocks b) → condVal ⟨L, A⟩ M c = some (if cmpNum .lt (j : Int) N then 1 else 0))
    (hbody : ∀ (j : Nat), j < N → ∀ m₂ M, FrB heap L m₂ A (upd S "i" (.int (j : Int))) M → (∀ b, K b → b < m₂.next) →
      m₂.next = m₁.next → (∀ b, b ≠ bw → m₂.blocks b = m₁.blocks b) → AttrsFrame m₁ m₂ →
      Spec.LiveAt m₂ bw sz 4 → Writable m₂ bw sz → I (.stmt body (.loopFor (some c) (some (.mk (.incDec true true (.mk (.var (.local "i")) t .lvalue l) (.signed 32)
        t false) t .rvalue l')) body i0 kl) A stk M, log) →
      (∀ M', FrB heap L (setMem m₂ bw (4 * f j) ((bytesOfInt 4 (g j)).map AByte.int)) A (upd S "i" (.int (j : Int))) M' →
        (∀ b, K b → b < m₂.next) →
        I (.stmt .null (.loopFor (some c) (some (.mk (.incDec true true (.mk (.var (.local "i")) t .lvalue l) (.signed 32)
          t false) t .rvalue l')) body i0 kl) A stk M', log) →
        Reach (openLTS L E) I W Q (.stmt .null (.loopFor (some c) (some (.mk (.incDec true true (.mk (.var (.local "i")) t
          .lvalue l) (.signed 32) t false) t .rvalue l')) body i0 kl) A stk M', log)) →
      Reach (openLTS L E) I W Q (.stmt body (.loopFor (some c) (some (.mk (.incDec true true (.mk (.var (.local "i")) t
        .lvalue l) (.signed 32) t false) t .rvalue l')) body i0 kl) A stk M, log))
    (hk : ∀ m₂ M, FrB heap L m₂ A (upd S "i" (.int (N : Int))) M → (∀ b, K b → b < m₂.next) →
      m₂.next = m₁.next → (∀ b, b ≠ bw → m₂.blocks b = m₁.blocks b) → AttrsFrame m₁ m₂ →
      Spec.LiveAt m₂ bw sz 4 → (∀ t, t < N → cellValAt m₂ bw (4 * f t) 4 true 4 = some (g t)) →
      (∀ o, (∀ t, t < N → f t ≠ o) → cellValAt m₂ bw (4 * o) 4 true 4 = cellValAt m₁ bw (4 * o) 4 true 4) →
      I (.stmt .null kl A stk M, log) → Reach (openLTS L E) I W Q (.stmt .null kl A stk M, log))
    (j : Nat) (M : Mem) (hInv : WpInv L K heap m₁ A S bw sz N f g j A M)
    (hI : I (.stmt (.for (some c) (some (.mk (.incDec true true (.mk (.var (.local "i")) t .lvalue l) (.signed 32)
      t false) t .rvalue l')) body i0) kl A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (.for (some c) (some (.mk (.incDec true true (.mk (.var (.local "i")) t .lvalue l)
      (.signed 32) t false) t .rvalue l')) body i0) kl A stk M, log) := by
  refine reach_vcg_loop (WpInv L K heap m₁ A S bw sz N f g) (fun j => N - j) ?_ j A M hInv hI
  rintro j A' M' ⟨hA', hjN, m₂, hF₂, hK₂, hn₂, he₂, hA₂, hL₂, hW₂, hO₂⟩ hI₂ ih
  subst A'
  have look_i : look (upd S "i" (.int (j : Int))) "i" = some ⟨"i", si, .int 4 true 4, .int (j : Int)⟩ :=
    look_upd_self hi
  refine reach_forCB hIK hF₂ (hc j m₂ M' hF₂ hn₂ hA₂ he₂) hK₂ hI₂ ?_ ?_
  · intro cs₁ M₃ hF₃ hK₃ hx hI₃
    have hj : j < N := by
      by_cases h : (j : Int) < N
      · omega
      · simp [cmpNum, h] at hx
    have hblk : ∀ b, b ≠ bw → (addCons m₂ cs₁).blocks b = m₁.blocks b := fun b hb => he₂ b hb
    have hA₃ : AttrsFrame m₁ (addCons m₂ cs₁) := AttrsFrame.trans hA₂ (attrsFrame_addCons m₂ cs₁)
    have hL₃ : Spec.LiveAt (addCons m₂ cs₁) bw sz 4 := hL₂
    have hWr₃ : Writable (addCons m₂ cs₁) bw sz := writable_attrs hA₃ hWr
    refine hbody j hj (addCons m₂ cs₁) M₃ hF₃ hK₃ hn₂ hblk hA₃ hL₃ hWr₃ hI₃ ?_
    intro M₄ hF₄ hK₄ hI₄
    have hl : ((bytesOfInt 4 (g j)).map AByte.int).length = 4 := by simp [bytesOfInt]
    have hsl : SlotAt (addCons m₂ cs₁) bw (4 * f j) 4 4 :=
      slotAt_of_live (by decide) hL₃ hWr₃ (hfj j hj) (Nat.dvd_mul_right 4 _)
    refine VCG.reach_vcg_nullForInc (pre := true) (inc := true) hIK hF₄ look_i rfl rfl hlo (kl := .int) htk
      (kc := .int) htk (sg' := true) (w := 32) rfl
      (Cheap.cv_int hT (by omega) (by omega)) (intArith_add_signed ⟨by simp; omega, by simp; omega⟩)
      (Cheap.cv_int hT (by omega) (by omega)) (v' := ((j + 1 : Nat) : Int))
      (by rw [wrapInt_signed (by simp; omega) (by simp; omega) (by decide)]; push_cast; rfl)
      (fun b hb => by simpa using hK₄ b hb) hI₄ ?_
    intro M₅ hF₅ _ hI₅
    rw [upd_upd] at hF₅
    refine ih (j + 1) A M₅ ⟨rfl, by omega, _, hF₅, fun b hb => by simpa using hK₄ b hb,
      by rw [setMem_next]; exact hn₂, fun b hb => by rw [setMem_blocks_ne hb]; exact hblk b hb,
      AttrsFrame.trans hA₃ (attrsFrame_setMem _ _ _ _), VCG.LiveAt.setMem hL₃, ?_, ?_⟩ (by omega) hI₅
    · intro t ht
      by_cases htj : t = j
      · subst htj
        rw [cellValAt_setMem_self hsl.readAt, hg t hj]
      · have hne : f t ≠ f j := fun h => htj (hinj t j (by omega) hj h)
        rw [cellValAt_setMem_disjoint (by rw [hl]; omega)]
        exact hW₂ t (by omega)
    · intro o ho
      have hne := ho j (by omega)
      rw [cellValAt_setMem_disjoint (by rw [hl]; omega)]
      exact hO₂ o (fun t ht => ho t (by omega))
  · intro cs₁ M₃ hF₃ hK₃ hx hI₃
    have hj : j = N := by
      by_cases h : (j : Int) < N
      · simp [cmpNum, h] at hx
      · omega
    subst hj
    exact hk _ M₃ hF₃ hK₃ hn₂ (fun b hb => he₂ b hb) (AttrsFrame.trans hA₂ (attrsFrame_addCons m₂ cs₁)) hL₂ hW₂
      hO₂ hI₃
end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **nauty.c:425, `lab[i] = i;`**: the parameter `lab` holding the start of
`bl` (live, writable, not kept, room for cell `i`), `i` an `int` slot: the
frame holds at the entry memory with cell `i` of `bl` the value `i`. -/
theorem reach_425 (hT : L.target = Target.x86_64_linux) {heap : Bool} (hF : FrB heap L m₀ A S M)
    (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    {sl bl si : BlockId} {i : Nat} (hlab : look S "lab" = some ⟨"lab", sl, .ptr, .ptr (.blk bl 0 .whole)⟩)
    (hi : look S "i" = some ⟨"i", si, .int 4 true 4, .int (i : Int)⟩)
    (hbd : bl < m₀.next) (hKb : ¬ K bl) {sz : Nat} (hL : Spec.LiveAt m₀ bl sz 4) (hWr : Writable m₀ bl sz)
    (hj : 4 * i + 4 ≤ sz) (p : Nat → SrcPos) (hI : I (.stmt (nau.L425 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bl (4 * i) ((bytesOfInt 4 (i : Int)).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L425 p) k A stk M, log) := by
  unfold nau.L425 at hI ⊢
  exact FT.reach_idxStore hIK hF (hF.ptrVal hlab rfl rfl ⟨rfl, by rw [hT]; rfl⟩) hbd hKb hK (by decide) hL hWr hj
    (hF.pureVal hi rfl rfl ⟨rfl, by rw [hT]; rfl⟩) (hF.pureVal hi rfl rfl ⟨rfl, by rw [hT]; rfl⟩) rfl
    (by rw [hT]; rfl) (by simp [volFree, namedObj, ptrObj, pendAcc]) hI h

/-- **nauty.c:426, `ptn[i] = NAUTY_INFINITY;`** (2000000002): as `reach_425`
for the parameter `ptn`. -/
theorem reach_426 (hT : L.target = Target.x86_64_linux) {heap : Bool} (hF : FrB heap L m₀ A S M)
    (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    {sp bp si : BlockId} {i : Nat} (hptn : look S "ptn" = some ⟨"ptn", sp, .ptr, .ptr (.blk bp 0 .whole)⟩)
    (hi : look S "i" = some ⟨"i", si, .int 4 true 4, .int (i : Int)⟩)
    (hbd : bp < m₀.next) (hKb : ¬ K bp) {sz : Nat} (hL : Spec.LiveAt m₀ bp sz 4) (hWr : Writable m₀ bp sz)
    (hj : 4 * i + 4 ≤ sz) (p : Nat → SrcPos) (hI : I (.stmt (nau.L426 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bp (4 * i) ((bytesOfInt 4 2000000002).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L426 p) k A stk M, log) := by
  unfold nau.L426 at hI ⊢
  exact FT.reach_idxStore hIK hF (hF.ptrVal hptn rfl rfl ⟨rfl, by rw [hT]; rfl⟩) hbd hKb hK (by decide) hL hWr hj
    (hF.pureVal hi rfl rfl ⟨rfl, by rw [hT]; rfl⟩) (by simp [pureVal]) rfl
    (by rw [hT]; rfl) (by simp [volFree, namedObj, ptrObj, pendAcc]) hI h

/-- **nauty.c:428, `ptn[n-1] = 0;`**: the parameter `ptn` holding the start
of `bp` (live, writable, not kept, room for cell `N - 1`), the static `n`
holding `N` with `1 ≤ N`: the frame holds at the entry memory with cell
`N - 1` of `bp` zero. -/
theorem reach_428 (hT : L.target = Target.x86_64_linux) {heap : Bool} (hF : FrB heap L m₀ A S M)
    (hIK : VCG.IKeep I K) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {bn : BlockId} {N : Nat} (hsn : SOK L A nauty m₀ "n" bn) (hnv : IntAt m₀ bn 0 N) (hN1 : 1 ≤ N)
    (hN : N < 2 ^ 31)
    {sp bp : BlockId} (hptn : look S "ptn" = some ⟨"ptn", sp, .ptr, .ptr (.blk bp 0 .whole)⟩)
    (hbd : bp < m₀.next) (hKb : ¬ K bp) {sz : Nat} (hL : Spec.LiveAt m₀ bp sz 4) (hWr : Writable m₀ bp sz)
    (hj : 4 * (N - 1) + 4 ≤ sz) (p : Nat → SrcPos) (hI : I (.stmt (nau.L428 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bp (4 * (N - 1)) ((bytesOfInt 4 0).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L428 p) k A stk M, log) := by
  unfold nau.L428 at hI ⊢
  have h₂ := pv_sok hT hF hu hsn hnv (t := nau.ty3) rfl (l := p 1112) (l' := p 1113) (f₁ := false) (f₂ := false)
    (rp := []) (cat := .rvalue)
  have hix : pureVal ⟨L, A⟩ M (.mk (.arith .sub (.signed 32) (.mk (.conv .lvalue (.mk (.var (.global "n")) nau.ty3
      .lvalue (p 1112)) false false []) nau.ty3 .rvalue (p 1113)) (.mk (.intConst 1) nau.ty3 .rvalue (p 1114)) false)
      nau.ty3 .rvalue (p 1115)) = some ((N - 1 : Nat) : Int) := by
    have hs : intArith .sub true 32 (N : Int) 1 = some ((N - 1 : Nat) : Int) := by
      rw [intArith_sub_signed (by unfold FitsSigned; have : (2 : Int) ^ (32 - 1) = 2147483648 := rfl; rw [this]; omega)]
      congr 1; omega
    rw [pureVal]
    simp only [intTy, Ast.Expr.ty, QualType.ty, arithIntOf] at h₂ ⊢
    rw [h₂]
    simp (config := { decide := true }) only [↓reduceIte, pureVal]
    exact hs
  exact FT.reach_idxStore hIK hF (hF.ptrVal hptn rfl rfl ⟨rfl, by rw [hT]; rfl⟩) hbd hKb hK (by decide) hL hWr hj
    hix (by simp [pureVal]) rfl (by rw [hT]; rfl) (by simp [volFree, namedObj, ptrObj, pendAcc]) hI h

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {stk : List Frame}

/-- `i < n` at the fill loops' entry memories: `n`'s block not `bw`. -/
theorem cv_iltn (hT : L.target = Target.x86_64_linux) {heap : Bool} {m₁ : Mem} {A : Act} {S : List Scope}
    (hu : L.units[A.unit]? = some nauty) {bn bw : BlockId} {N : Nat} (hsn : SOK L A nauty m₁ "n" bn)
    (hnv : IntAt m₁ bn 0 N) (hbn : bn ≠ bw) {si : BlockId} {v₀ : SV}
    (hi : look S "i" = some ⟨"i", si, .int 4 true 4, v₀⟩) {l₁ l₂ l₃ l₄ l₅ : SrcPos} :
    ∀ (j : Nat) m₂ M, FrB heap L m₂ A (upd S "i" (.int (j : Int))) M → m₂.next = m₁.next → AttrsFrame m₁ m₂ →
      (∀ b, b ≠ bw → m₂.blocks b = m₁.blocks b) →
      condVal ⟨L, A⟩ M (.mk (.cmp .lt (.signed 32)
        (.mk (.conv .lvalue (.mk (.var (.local "i")) nau.ty3 .lvalue l₁) false false []) nau.ty3 .rvalue l₂)
        (.mk (.conv .lvalue (.mk (.var (.global "n")) nau.ty3 .lvalue l₃) false false []) nau.ty3 .rvalue l₄) false)
        nau.ty3 .rvalue l₅) = some (if cmpNum .lt (j : Int) N then 1 else 0) := by
  intro j m₂ M hF hn hA he
  exact cv_cmpStatic hT hF hu (hsn.of hA hn) (intAt_blocks (he bn hbn) hnv) (look_upd_self hi) rfl rfl rfl
    ⟨rfl, by rw [hT]; rfl⟩ .lt

set_option maxHeartbeats 4000000 in
/-- **nauty.c:468, `for (i = 0; i < n; ++i) orbits[i] = i;`** from pass `j`
(`reach_fillLoop`): the static `orbits` holding the start of `bo`, room for
`N` cells: at the exit cell `t` of `bo` holds `t` (`t < N`). -/
theorem reach_468loop (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) (p : Nat → SrcPos)
    {heap : Bool} {m₁ : Mem} {A : Act} {S : List Scope} {kl : Cont} (hu : L.units[A.unit]? = some nauty)
    {bn : BlockId} {N : Nat} (hsn : SOK L A nauty m₁ "n" bn) (hnv : IntAt m₁ bn 0 N) (hN : N < 2 ^ 31)
    {bos bo : BlockId} (hso : SOK L A nauty m₁ "orbits" bos) (hpo : Spec.PtrAt m₁ bos 0 (.blk bo 0 .whole))
    (hbn : bn ≠ bo) (hbos : bos ≠ bo) {si : BlockId} {v₀ : SV}
    (hi : look S "i" = some ⟨"i", si, .int 4 true 4, v₀⟩)
    (hbd : bo < m₁.next) (hKb : ¬ K bo) {sz : Nat} (hWr : Writable m₁ bo sz) (hsz : 4 * N ≤ sz)
    (hk : ∀ m₂ M, FrB heap L m₂ A (upd S "i" (.int (N : Int))) M → (∀ b, K b → b < m₂.next) →
      m₂.next = m₁.next → (∀ b, b ≠ bo → m₂.blocks b = m₁.blocks b) → AttrsFrame m₁ m₂ →
      Spec.LiveAt m₂ bo sz 4 → (∀ t, t < N → cellValAt m₂ bo (4 * t) 4 true 4 = some (t : Int)) →
      (∀ o, (∀ t, t < N → t ≠ o) → cellValAt m₂ bo (4 * o) 4 true 4 = cellValAt m₁ bo (4 * o) 4 true 4) →
      I (.stmt .null kl A stk M, log) → Reach (openLTS L E) I W Q (.stmt .null kl A stk M, log))
    (j : Nat) (M : Mem) (hInv : WpInv L K heap m₁ A S bo sz N id (fun t => (t : Int)) j A M)
    (hI : I (.stmt (nau.L468_3 p) kl A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L468_3 p) kl A stk M, log) := by
  have hlo : LayOK L A nau.ty3 (.int 4 true 4) := ⟨rfl, by rw [hT]; rfl⟩
  unfold nau.L468_3 at hI ⊢
  refine reach_fillLoop hT hIK hN hi hlo rfl hWr (f := id) (g := fun t => (t : Int)) (fun t ht => by simp; omega)
    (fun a b _ _ h => h) (fun t ht => wrapInt_signed (by simp) (by simp; omega) (by decide))
    (cv_iltn hT hu hsn hnv hbn hi) ?_ hk j M hInv hI
  intro j hj m₂ M hF hK he hA hA' hL hW hI' hc
  unfold nau.L468_2 at hI' ⊢
  have hpo₂ : Spec.PtrAt m₂ bos 0 (.blk bo 0 .whole) := by
    unfold Spec.PtrAt ptrCellAt at hpo ⊢; rw [hA bos hbos]; exact hpo
  have hiv : pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local "i")) nau.ty3 .lvalue (p 1385)) false false [])
      nau.ty3 .rvalue (p 1386)) = some (j : Int) := hF.pureVal (look_upd_self hi) rfl rfl hlo
  exact FT.reach_idxStore hIK hF (pv_staticPtr hF hu (hso.of hA' he) hpo₂ rfl (by rw [hT]; rfl) (.inl rfl))
    (he ▸ hbd) hKb hK (by decide) hL hW (by omega) hiv (hF.pureVal (look_upd_self hi) rfl rfl hlo) rfl
    (by rw [hT]; rfl) (by simp [volFree, namedObj, ptrObj, pendAcc]) hI' hc

set_option maxHeartbeats 4000000 in
/-- **nauty.c:512, `for (i = 0; i < n; ++i) lab[i] = canonlab[i];`** from
pass `j` (`reach_fillLoop`): the parameter `lab` holding the start of `bl`,
room for `N` cells, the static `canonlab` the start of `bc` whose cells `t`
are `g t` (`t < N`): at the exit cell `t` of `bl` holds `g t`. -/
theorem reach_512loop (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) (p : Nat → SrcPos)
    {heap : Bool} {m₁ : Mem} {A : Act} {S : List Scope} {kl : Cont} (hu : L.units[A.unit]? = some nauty)
    {bn : BlockId} {N : Nat} (hsn : SOK L A nauty m₁ "n" bn) (hnv : IntAt m₁ bn 0 N) (hN : N < 2 ^ 31)
    {sl bl : BlockId} (hlab : look S "lab" = some ⟨"lab", sl, .ptr, .ptr (.blk bl 0 .whole)⟩)
    {bcs bc : BlockId} (hsc : SOK L A nauty m₁ "canonlab" bcs) (hpc : Spec.PtrAt m₁ bcs 0 (.blk bc 0 .whole))
    (hbn : bn ≠ bl) (hbcs : bcs ≠ bl) {si : BlockId} {v₀ : SV}
    (hi : look S "i" = some ⟨"i", si, .int 4 true 4, v₀⟩) {g : Nat → Int}
    (hbc : bc ≠ bl) (hbcl : bc < m₁.next) {szc alc : Nat} (hLc : Spec.LiveAt m₁ bc szc alc) (hkc : 4 * N ≤ szc)
    (hcc : ∀ t, t < N → cellValAt m₁ bc (4 * t) 4 true 4 = some (g t))
    (hbd : bl < m₁.next) (hKb : ¬ K bl) {sz : Nat} (hWr : Writable m₁ bl sz) (hsz : 4 * N ≤ sz)
    (hk : ∀ m₂ M, FrB heap L m₂ A (upd S "i" (.int (N : Int))) M → (∀ b, K b → b < m₂.next) →
      m₂.next = m₁.next → (∀ b, b ≠ bl → m₂.blocks b = m₁.blocks b) → AttrsFrame m₁ m₂ →
      Spec.LiveAt m₂ bl sz 4 → (∀ t, t < N → cellValAt m₂ bl (4 * t) 4 true 4 = some (g t)) →
      (∀ o, (∀ t, t < N → t ≠ o) → cellValAt m₂ bl (4 * o) 4 true 4 = cellValAt m₁ bl (4 * o) 4 true 4) →
      I (.stmt .null kl A stk M, log) → Reach (openLTS L E) I W Q (.stmt .null kl A stk M, log))
    (j : Nat) (M : Mem) (hInv : WpInv L K heap m₁ A S bl sz N id g j A M)
    (hI : I (.stmt (nau.L512_3 p) kl A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L512_3 p) kl A stk M, log) := by
  have hlo : LayOK L A nau.ty3 (.int 4 true 4) := ⟨rfl, by rw [hT]; rfl⟩
  unfold nau.L512_3 at hI ⊢
  refine reach_fillLoop hT hIK hN hi hlo rfl hWr (f := id) (g := g) (fun t ht => by simp; omega)
    (fun a b _ _ h => h) (fun t ht => wrap_cellVal (hcc t ht))
    (cv_iltn hT hu hsn hnv hbn hi) ?_ hk j M hInv hI
  intro j hj m₂ M hF hK he hA hA' hL hW hI' hc
  unfold nau.L512_2 at hI' ⊢
  have hpc₂ : Spec.PtrAt m₂ bcs 0 (.blk bc 0 .whole) := by
    unfold Spec.PtrAt ptrCellAt at hpc ⊢; rw [hA bcs hbcs]; exact hpc
  have hMb : M.blocks bc = m₁.blocks bc :=
    (blocks_lt hF (show bc < m₂.next by rw [he]; exact hbcl)).trans (hA bc hbc)
  have hiv : ∀ l₁ l₂ : SrcPos, pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local "i")) nau.ty3 .lvalue l₁)
      false false []) nau.ty3 .rvalue l₂) = some (j : Int) := fun _ _ => hF.pureVal (look_upd_self hi) rfl rfl hlo
  have hpcM := pv_staticPtr (t := nau.ty31) (t' := nau.ty31) (l := p 1602) (l' := p 1603) (f₁ := false) (f₂ := false)
    (rp := []) (cat := .rvalue) hF hu (hsc.of hA' he) hpc₂ rfl (by rw [hT]; rfl) (.inl rfl)
  have hcM : cellValAt M bc (4 * j) 4 true 4 = some (g j) := by rw [cvB hMb]; exact hcc j hj
  exact FT.reach_idxStore hIK hF (hF.ptrVal (look_upd_ne (by decide) hlab) rfl rfl ⟨rfl, by rw [hT]; rfl⟩)
    (he ▸ hbd) hKb hK (by decide) hL hW (by omega) (hiv _ _)
    (pv_elemG hpcM (hiv _ _) (liveB hMb hLc) (by omega) hcM rfl (by rw [hT]; rfl)
      (by simp [volFree, namedObj, ptrObj, pendAcc])) rfl
    (by rw [hT]; rfl) (by simp [volFree, namedObj, ptrObj, pendAcc]) hI' hc

end
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_fillLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_fillLoop
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_425' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_425
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_426' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_426
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_428' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_428
/-- info: 'LvccNautyProofs.C.SearchCalls.cv_iltn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cv_iltn
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_468loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_468loop
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_512loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_512loop
end

/-! ### ADDELEMENT / DELELEMENT into static heap sets (430, 656, 680, 831, 837) -/

section
variable {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}
open LvccNautyProofs.C.FT


/-- `x >> 6` of an `int` slot `x`, nonnegative: `x / 64`. -/
theorem pv_shr6 (hT : L.target = Target.x86_64_linux) {heap : Bool} (hF : FrB heap L m₀ A S M) {x : String}
    {sx : BlockId} {v : Nat} (hx : look S x = some ⟨x, sx, .int 4 true 4, .int (v : Int)⟩) (_hv : v < 2 ^ 31)
    {t : QualType} (ht : t = fp0.ty3) {l₁ l₂ l₃ l₄ : SrcPos} :
    pureVal ⟨L, A⟩ M (.mk (.arith .shr (.signed 32) (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) false false [])
      t .rvalue l₂) (.mk (.intConst 6) t .rvalue l₃) false) t .rvalue l₄) = some ((v / 64 : Nat) : Int) := by
  subst ht
  have h := hF.pureVal hx rfl rfl ⟨rfl, by rw [hT]; rfl⟩ (t := fp0.ty3) (t' := fp0.ty3) (l₁ := l₁) (l₂ := l₂)
    (f₁ := false) (f₂ := false) (rp := []) (c := .rvalue)
  rw [pureVal]
  simp only [intTy, Ast.Expr.ty, QualType.ty, arithIntOf] at h ⊢
  rw [h]
  simp (config := { decide := true }) only [↓reduceIte, pureVal]
  simp [intArith]

/-- `x & 63` of an `int` slot `x`, nonnegative: `x % 64`. -/
theorem pv_and63 (hT : L.target = Target.x86_64_linux) {heap : Bool} (hF : FrB heap L m₀ A S M) {x : String}
    {sx : BlockId} {v : Nat} (hx : look S x = some ⟨x, sx, .int 4 true 4, .int (v : Int)⟩) (hv : v < 2 ^ 31)
    {t : QualType} (ht : t = fp0.ty3) {l₁ l₂ l₃ l₄ : SrcPos} :
    pureVal ⟨L, A⟩ M (.mk (.arith .bitAnd (.signed 32) (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) false false [])
      t .rvalue l₂) (.mk (.intConst 63) t .rvalue l₃) false) t .rvalue l₄) = some ((v % 64 : Nat) : Int) := by
  subst ht
  have h := hF.pureVal hx rfl rfl ⟨rfl, by rw [hT]; rfl⟩ (t := fp0.ty3) (t' := fp0.ty3) (l₁ := l₁) (l₂ := l₂)
    (f₁ := false) (f₂ := false) (rp := []) (c := .rvalue)
  rw [pureVal]
  simp only [intTy, Ast.Expr.ty, QualType.ty, arithIntOf] at h ⊢
  rw [h]
  simp (config := { decide := true }) only [↓reduceIte, pureVal]
  rw [ia_and32_63 (by omega) (by omega)]; push_cast; rfl

section
variable {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {k : Cont} {stk : List Frame}

set_option maxHeartbeats 1000000 in
/-- **`ADDELEMENT(arr, x)`, `*(arr + (x >> 6)) |= bit[x & 63];`**, `arr` a
static holding the start of the set's block `bw` (words `cs`), the indices
reading `v / 64` and `v % 64` (`FmptnBody.addel_step`, `pv_globIdx`): word
`v / 64` of `bw` becomes `cs[v / 64] ||| VCG.Examples.bitN (v % 64)`. -/
theorem reach_addelS (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {arr : String} {bs bw : BlockId} (hs : SOK L A nauty m₀ arr bs) (hp : Spec.PtrAt m₀ bs 0 (.blk bw 0 .whole))
    {cs : List Nat} {sz : Nat} (hC : VCG.CellsAt m₀ bw 0 8 false (cs.map Int.ofNat)) (hW : Writable m₀ bw sz)
    (hsz : 8 * cs.length ≤ sz) (hwc : ∀ x ∈ cs, x < 2 ^ 64) (hb : bw < m₀.next) (hnK : ¬ K bw)
    {bb : BlockId} (hbt : L.resolve A.unit "bit" = some bb)
    (hbA : IntsAt m₀ bb 0 8 false 64 (fun j => (VCG.Examples.bitN j : Int))) (hbAl : ∀ blk, m₀.blocks bb = some blk → VerifiedCC.Logic.BlkAligned blk 8)
    (hbb : bb < m₀.next) {ie be : Ast.Expr} {v : Nat} (hie : pureVal ⟨L, A⟩ M ie = some ((v / 64 : Nat) : Int))
    (hbe : pureVal ⟨L, A⟩ M be = some ((v % 64 : Nat) : Int)) (hj : v / 64 < cs.length)
    {pt et bt bpt bet rt ct ty : QualType} {l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ loc : SrcPos} {cat : ValueCat}
    (htp : ptrTy pt = true) (hap : accessOf L.target (L.enums A.unit) pt = some (.ptr, 8))
    (hity : intTy et = true) (hkind : et.ty = .int .ulong)
    (hacc : accessOf L.target (L.enums A.unit) et = some (.int 8 false, 8))
    {g : GlobalVar} (hg : nauty.globals.toList.find? (·.symbol == "bit") = some g) {len : ArrayLen} {q : Quals}
    {an : Option String} (hgt : g.type = .mk (.array bet len) q an) (hq : q.volatile = false)
    (hel : bet.quals.volatile = false) (hrt : runtimeArray bt.ty = false)
    (hd : decayExtent L A M (.mk (.var (.global "bit" none)) bt .lvalue l₅) = (0, 8))
    (hbi : intTy bet = true) (hba : accessOf L.target (L.enums A.unit) bet = some (.int 8 false, 8))
    (hct : ct.ty = .int .ulong)
    (hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd (.mk (.conv .lvalue (.mk (.var (.global arr)) pt .lvalue l₁)
      false false []) pt .rvalue l₂) ie 8 false) pt .rvalue l₃) true) et .lvalue l₄) = true)
    (hI : I (.stmt (.expr (.mk (.compoundAssign .bitOr (.unsigned 64)
      (.mk (.deref (.mk (.ptrAdd (.mk (.conv .lvalue (.mk (.var (.global arr)) pt .lvalue l₁) false false []) pt .rvalue
        l₂) ie 8 false) pt .rvalue l₃) true) et .lvalue l₄)
      (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay (.mk (.var (.global "bit")) bt .lvalue l₅)
        false false []) bpt .rvalue l₆) be 8 false) bpt .rvalue l₇) true) bet .lvalue l₈) false false []) rt .rvalue l₉)
      ct .usualArith .assign false) ty cat loc)) k A stk M, log))
    (h : ∀ (bs' : List AByte) M', bs'.length = 8 → FrB heap L (VerifiedCC.Logic.setMem m₀ bw (8 * (v / 64)) bs') A S M' →
      (∀ b, K b → b < m₀.next) →
      VCG.CellsAt (VerifiedCC.Logic.setMem m₀ bw (8 * (v / 64)) bs') bw 0 8 false
        ((cs.set (v / 64) (cs.getD (v / 64) 0 ||| VCG.Examples.bitN (v % 64))).map Int.ofNat) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.compoundAssign .bitOr (.unsigned 64)
      (.mk (.deref (.mk (.ptrAdd (.mk (.conv .lvalue (.mk (.var (.global arr)) pt .lvalue l₁) false false []) pt .rvalue
        l₂) ie 8 false) pt .rvalue l₃) true) et .lvalue l₄)
      (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay (.mk (.var (.global "bit")) bt .lvalue l₅)
        false false []) bpt .rvalue l₆) be 8 false) bpt .rvalue l₇) true) bet .lvalue l₈) false false []) rt .rvalue l₉)
      ct .usualArith .assign false) ty cat loc)) k A stk M, log) := by
  have hbM : M.blocks bb = m₀.blocks bb := blocks_lt hF hbb
  have hbAM : IntsAt M bb 0 8 false 64 (fun j => (VCG.Examples.bitN j : Int)) := hbA.of_blocks hF.base.chain.next_le hbM
  have hbAlM : ∀ blk, M.blocks bb = some blk → VerifiedCC.Logic.BlkAligned blk 8 := fun blk h' => hbAl blk (hbM ▸ h')
  have hpe := pv_staticPtr (t := pt) (t' := pt) (l := l₁) (l' := l₂) (f₁ := false) (f₂ := false) (rp := [])
    (cat := .rvalue) hF hu hs hp htp hap (.inl rfl)
  obtain ⟨blk, hblk, hal, hobj, hbsz, -⟩ := (hC.1.of_blocks (blocks_lt hF hb))
  have hloc : locVal ⟨L, A⟩ M (.mk (.deref (.mk (.ptrAdd (.mk (.conv .lvalue (.mk (.var (.global arr)) pt .lvalue l₁)
      false false []) pt .rvalue l₂) ie 8 false) pt .rvalue l₃) true) et .lvalue l₄) =
      some (.blk bw (0 + 8 * (v / 64)) .whole) := by
    refine locVal_derefV ((ptrVal_ptrAdd (k := ((v / 64 : Nat) : Int)) hpe hie hblk hal hobj (by omega) (by omega)
      ?_).trans ?_)
    · simp at hbsz ⊢; push_cast; omega
    · congr 2; omega
  refine Fmptn.addel_step hIK hT hF hC hW (by omega) (by decide) hj hwc hb hnK hK hloc hvol hity hkind hacc
    (pv_globIdx (k := v % 64) (N := 64) (f := fun j => (VCG.Examples.bitN j : Int)) hu hbt hbAM hg hgt hq hel hrt hd
      hbAlM hbe (Nat.mod_lt _ (by decide)) hbi hba) hct ⟨rfl, rfl⟩ hI ?_
  intro bs' M' h1 h2 h3 h4 hI'
  simp only [Nat.zero_add] at h2 h3 h4
  exact h bs' M' h1 h2 (by simpa using h3) h4 hI'
end

/-- The extent of `bit`'s decay (`const setword[64]`), any unit. -/
theorem decay_bit {a : Act} {m : Mem} (hT : L.target = .x86_64_linux) (l : SrcPos) {t : QualType}
    (ht : t = .mk (.array (.mk (.int .ulong) { const := true } (some "setword")) (.fixed 64)) {} none) :
    decayExtent L a m (.mk (.var (.global "bit" none)) t .lvalue l) = (0, 8) := by
  subst ht
  rw [decayExtent_arrayVar rfl]
  have e := arrayExtent_int (T := L.target) (P := L.prog a.unit) (k := .ulong) (q := { const := true })
    (an := some "setword") (n := 64) (sz := 8) (al := 8) (by rw [hT]; rfl) (by rw [hT]; rfl)
  simp only [QualType.ty, QualType.quals] at e ⊢
  rw [e]; rfl

section
variable {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {k : Cont} {stk : List Frame}

/-- **nauty.c:656, `ADDELEMENT(fixedpts,tv);`** (`reach_addelS`): the static
`fixedpts` holding the start of `bw` (words `cs`), `tv` an `int` slot `v`
with word `v / 64` in the set: word `v / 64` becomes `cs[v/64] ||| bitN (v % 64)`. -/
theorem reach_656 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {bs bw : BlockId} (hs : SOK L A nauty m₀ "fixedpts" bs) (hp : Spec.PtrAt m₀ bs 0 (.blk bw 0 .whole))
    {cs : List Nat} {sz : Nat} (hC : VCG.CellsAt m₀ bw 0 8 false (cs.map Int.ofNat)) (hW : Writable m₀ bw sz)
    (hsz : 8 * cs.length ≤ sz) (hwc : ∀ x ∈ cs, x < 2 ^ 64) (hb : bw < m₀.next) (hnK : ¬ K bw)
    {bb : BlockId} (hbt : L.resolve A.unit "bit" = some bb)
    (hbA : IntsAt m₀ bb 0 8 false 64 (fun j => (VCG.Examples.bitN j : Int)))
    (hbAl : ∀ blk, m₀.blocks bb = some blk → VerifiedCC.Logic.BlkAligned blk 8) (hbb : bb < m₀.next)
    {st : BlockId} {v : Nat} (htv : look S "tv" = some ⟨"tv", st, .int 4 true 4, .int (v : Int)⟩) (hv : v < 2 ^ 31)
    (hj : v / 64 < cs.length) (p : Nat → SrcPos) (hI : I (.stmt (fp0.L656 p) k A stk M, log))
    (h : ∀ (bs' : List AByte) M', bs'.length = 8 → FrB heap L (VerifiedCC.Logic.setMem m₀ bw (8 * (v / 64)) bs') A S M' →
      (∀ b, K b → b < m₀.next) →
      VCG.CellsAt (VerifiedCC.Logic.setMem m₀ bw (8 * (v / 64)) bs') bw 0 8 false
        ((cs.set (v / 64) (cs.getD (v / 64) 0 ||| VCG.Examples.bitN (v % 64))).map Int.ofNat) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (fp0.L656 p) k A stk M, log) := by
  unfold fp0.L656 at hI ⊢
  exact reach_addelS hT hIK hF hK hu hs hp hC hW hsz hwc hb hnK hbt hbA hbAl hbb (pv_shr6 hT hF htv hv rfl)
    (pv_and63 hT hF htv hv rfl) hj rfl (by rw [hT]; rfl) rfl rfl (by rw [hT]; rfl) rfl rfl rfl rfl rfl
    (decay_bit hT _ rfl) rfl (by rw [hT]; rfl) rfl (by simp [volFree, namedObj, ptrObj, pendAcc]) hI h
/-- **othernode0's nauty.c:831, `ADDELEMENT(fixedpts,tv);`** (`reach_addelS`): the static
`fixedpts` holding the start of `bw` (words `cs`), `tv` an `int` slot `v`
with word `v / 64` in the set: word `v / 64` becomes `cs[v/64] ||| bitN (v % 64)`. -/
theorem reach_831 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {bs bw : BlockId} (hs : SOK L A nauty m₀ "fixedpts" bs) (hp : Spec.PtrAt m₀ bs 0 (.blk bw 0 .whole))
    {cs : List Nat} {sz : Nat} (hC : VCG.CellsAt m₀ bw 0 8 false (cs.map Int.ofNat)) (hW : Writable m₀ bw sz)
    (hsz : 8 * cs.length ≤ sz) (hwc : ∀ x ∈ cs, x < 2 ^ 64) (hb : bw < m₀.next) (hnK : ¬ K bw)
    {bb : BlockId} (hbt : L.resolve A.unit "bit" = some bb)
    (hbA : IntsAt m₀ bb 0 8 false 64 (fun j => (VCG.Examples.bitN j : Int)))
    (hbAl : ∀ blk, m₀.blocks bb = some blk → VerifiedCC.Logic.BlkAligned blk 8) (hbb : bb < m₀.next)
    {st : BlockId} {v : Nat} (htv : look S "tv" = some ⟨"tv", st, .int 4 true 4, .int (v : Int)⟩) (hv : v < 2 ^ 31)
    (hj : v / 64 < cs.length) (p : Nat → SrcPos) (hI : I (.stmt (on0.L831 p) k A stk M, log))
    (h : ∀ (bs' : List AByte) M', bs'.length = 8 → FrB heap L (VerifiedCC.Logic.setMem m₀ bw (8 * (v / 64)) bs') A S M' →
      (∀ b, K b → b < m₀.next) →
      VCG.CellsAt (VerifiedCC.Logic.setMem m₀ bw (8 * (v / 64)) bs') bw 0 8 false
        ((cs.set (v / 64) (cs.getD (v / 64) 0 ||| VCG.Examples.bitN (v % 64))).map Int.ofNat) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (on0.L831 p) k A stk M, log) := by
  unfold on0.L831 at hI ⊢
  exact reach_addelS hT hIK hF hK hu hs hp hC hW hsz hwc hb hnK hbt hbA hbAl hbb (pv_shr6 hT hF htv hv rfl)
    (pv_and63 hT hF htv hv rfl) hj rfl (by rw [hT]; rfl) rfl rfl (by rw [hT]; rfl) rfl rfl rfl rfl rfl
    (decay_bit hT _ rfl) rfl (by rw [hT]; rfl) rfl (by simp [volFree, namedObj, ptrObj, pendAcc]) hI h
/-- **nauty.c:430, `ADDELEMENT(active,0);`** (`reach_addelS`): the static
`active` holding the start of `bw` (words `cs`, at least one): word 0
becomes `cs[0] ||| bitN 0`. -/
theorem reach_430 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {bs bw : BlockId} (hs : SOK L A nauty m₀ "active" bs) (hp : Spec.PtrAt m₀ bs 0 (.blk bw 0 .whole))
    {cs : List Nat} {sz : Nat} (hC : VCG.CellsAt m₀ bw 0 8 false (cs.map Int.ofNat)) (hW : Writable m₀ bw sz)
    (hsz : 8 * cs.length ≤ sz) (hwc : ∀ x ∈ cs, x < 2 ^ 64) (hb : bw < m₀.next) (hnK : ¬ K bw)
    {bb : BlockId} (hbt : L.resolve A.unit "bit" = some bb)
    (hbA : IntsAt m₀ bb 0 8 false 64 (fun j => (VCG.Examples.bitN j : Int)))
    (hbAl : ∀ blk, m₀.blocks bb = some blk → VerifiedCC.Logic.BlkAligned blk 8) (hbb : bb < m₀.next)
    (hj : 0 < cs.length) (p : Nat → SrcPos) (hI : I (.stmt (nau.L430 p) k A stk M, log))
    (h : ∀ (bs' : List AByte) M', bs'.length = 8 → FrB heap L (VerifiedCC.Logic.setMem m₀ bw (8 * (0 / 64)) bs') A S M' →
      (∀ b, K b → b < m₀.next) →
      VCG.CellsAt (VerifiedCC.Logic.setMem m₀ bw (8 * (0 / 64)) bs') bw 0 8 false
        ((cs.set (0 / 64) (cs.getD (0 / 64) 0 ||| VCG.Examples.bitN (0 % 64))).map Int.ofNat) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L430 p) k A stk M, log) := by
  unfold nau.L430 at hI ⊢
  exact reach_addelS (v := 0) hT hIK hF hK hu hs hp hC hW hsz hwc hb hnK hbt hbA hbAl hbb
    (by simp [pureVal, intArith]; exact ⟨⟨rfl, rfl⟩, rfl⟩) (by simp [pureVal, intArith]; exact ⟨⟨rfl, rfl⟩, rfl⟩) hj rfl (by rw [hT]; rfl) rfl rfl (by rw [hT]; rfl)
    rfl rfl rfl rfl rfl (decay_bit hT _ rfl) rfl (by rw [hT]; rfl) rfl (by simp [volFree, namedObj, ptrObj, pendAcc])
    hI h

end

section
variable {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {k : Cont} {stk : List Frame}

/-- The complement of a 64-bit word, as `~` in `unsigned long` gives it. -/
def notW (x : Nat) : Nat := (~~~(BitVec.ofInt 64 (x : Int))).toNat

set_option maxHeartbeats 1000000 in
/-- **`DELELEMENT(arr, x)`, `*(arr + (x >> 6)) &= ~bit[x & 63];`**, `arr` a
static holding the start of the set's block `bw` (words `cs`), the indices
reading `v / 64` and `v % 64` (`reach_compoundLStmt` on `CpdL`, `pv_globIdx`):
word `v / 64` of `bw` becomes `cs[v / 64] &&& notW (bitN (v % 64))`. -/
theorem reach_delelS (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {arr : String} {bs bw : BlockId} (hs : SOK L A nauty m₀ arr bs) (hp : Spec.PtrAt m₀ bs 0 (.blk bw 0 .whole))
    {cs : List Nat} {sz : Nat} (hC : VCG.CellsAt m₀ bw 0 8 false (cs.map Int.ofNat)) (hW : Writable m₀ bw sz)
    (hsz : 8 * cs.length ≤ sz) (hwc : ∀ x ∈ cs, x < 2 ^ 64) (hb : bw < m₀.next) (hnK : ¬ K bw)
    {bb : BlockId} (hbt : L.resolve A.unit "bit" = some bb)
    (hbA : IntsAt m₀ bb 0 8 false 64 (fun j => (VCG.Examples.bitN j : Int)))
    (hbAl : ∀ blk, m₀.blocks bb = some blk → VerifiedCC.Logic.BlkAligned blk 8)
    (hbb : bb < m₀.next) {ie be : Ast.Expr} {v : Nat} (hie : pureVal ⟨L, A⟩ M ie = some ((v / 64 : Nat) : Int))
    (hbe : pureVal ⟨L, A⟩ M be = some ((v % 64 : Nat) : Int)) (hj : v / 64 < cs.length)
    {pt et bt bpt bet rt nt ct ty : QualType} {l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ loc : SrcPos} {cat : ValueCat}
    (htp : ptrTy pt = true) (hap : accessOf L.target (L.enums A.unit) pt = some (.ptr, 8))
    (hity : intTy et = true) (hkind : et.ty = .int .ulong)
    (hacc : accessOf L.target (L.enums A.unit) et = some (.int 8 false, 8))
    {g : GlobalVar} (hg : nauty.globals.toList.find? (·.symbol == "bit") = some g) {len : ArrayLen} {q : Quals}
    {an : Option String} (hgt : g.type = .mk (.array bet len) q an) (hq : q.volatile = false)
    (hel : bet.quals.volatile = false) (hrt : runtimeArray bt.ty = false)
    (hd : decayExtent L A M (.mk (.var (.global "bit" none)) bt .lvalue l₅) = (0, 8))
    (hbi : intTy bet = true) (hba : accessOf L.target (L.enums A.unit) bet = some (.int 8 false, 8))
    (hrti : intTy rt = true) (hct : ct.ty = .int .ulong)
    (hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd (.mk (.conv .lvalue (.mk (.var (.global arr)) pt .lvalue l₁)
      false false []) pt .rvalue l₂) ie 8 false) pt .rvalue l₃) true) et .lvalue l₄) = true)
    (hI : I (.stmt (.expr (.mk (.compoundAssign .bitAnd (.unsigned 64)
      (.mk (.deref (.mk (.ptrAdd (.mk (.conv .lvalue (.mk (.var (.global arr)) pt .lvalue l₁) false false []) pt .rvalue
        l₂) ie 8 false) pt .rvalue l₃) true) et .lvalue l₄)
      (.mk (.unary .bitNot (.unsigned 64) (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay
        (.mk (.var (.global "bit")) bt .lvalue l₅) false false []) bpt .rvalue l₆) be 8 false) bpt .rvalue l₇) true) bet
        .lvalue l₈) false false []) rt .rvalue l₉)) nt .rvalue l₁₀)
      ct .usualArith .assign false) ty cat loc)) k A stk M, log))
    (h : ∀ (bs' : List AByte) M', bs'.length = 8 → FrB heap L (VerifiedCC.Logic.setMem m₀ bw (8 * (v / 64)) bs') A S M' →
      (∀ b, K b → b < m₀.next) →
      VCG.CellsAt (VerifiedCC.Logic.setMem m₀ bw (8 * (v / 64)) bs') bw 0 8 false
        ((cs.set (v / 64) (cs.getD (v / 64) 0 &&& notW (VCG.Examples.bitN (v % 64)))).map Int.ofNat) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.compoundAssign .bitAnd (.unsigned 64)
      (.mk (.deref (.mk (.ptrAdd (.mk (.conv .lvalue (.mk (.var (.global arr)) pt .lvalue l₁) false false []) pt .rvalue
        l₂) ie 8 false) pt .rvalue l₃) true) et .lvalue l₄)
      (.mk (.unary .bitNot (.unsigned 64) (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay
        (.mk (.var (.global "bit")) bt .lvalue l₅) false false []) bpt .rvalue l₆) be 8 false) bpt .rvalue l₇) true) bet
        .lvalue l₈) false false []) rt .rvalue l₉)) nt .rvalue l₁₀)
      ct .usualArith .assign false) ty cat loc)) k A stk M, log) := by
  have hbM : M.blocks bb = m₀.blocks bb := blocks_lt hF hbb
  have hbAM : IntsAt M bb 0 8 false 64 (fun j => (VCG.Examples.bitN j : Int)) := hbA.of_blocks hF.base.chain.next_le hbM
  have hbAlM : ∀ blk, M.blocks bb = some blk → VerifiedCC.Logic.BlkAligned blk 8 := fun blk h' => hbAl blk (hbM ▸ h')
  have hpe := pv_staticPtr (t := pt) (t' := pt) (l := l₁) (l' := l₂) (f₁ := false) (f₂ := false) (rp := [])
    (cat := .rvalue) hF hu hs hp htp hap (.inl rfl)
  have he := blocks_lt hF hb
  obtain ⟨blk, hblk, hal, hobj, hbsz, -⟩ := (hC.1.of_blocks he)
  have hloc : locVal ⟨L, A⟩ M (.mk (.deref (.mk (.ptrAdd (.mk (.conv .lvalue (.mk (.var (.global arr)) pt .lvalue l₁)
      false false []) pt .rvalue l₂) ie 8 false) pt .rvalue l₃) true) et .lvalue l₄) =
      some (.blk bw (0 + 8 * (v / 64)) .whole) := by
    refine locVal_derefV ((ptrVal_ptrAdd (k := ((v / 64 : Nat) : Int)) hpe hie hblk hal hobj (by omega) (by omega)
      ?_).trans ?_)
    · simp at hbsz ⊢; push_cast; omega
    · congr 2; omega
  have hr := pv_globIdx (k := v % 64) (N := 64) (f := fun j => (VCG.Examples.bitN j : Int)) (X := ⟨L, A⟩) (m := M)
    (sb := true) (f₃ := false) (f₄ := false) (rp := []) (ty := rt) (cat := .rvalue) (l₄ := l₉) (pt := bpt) (pt' := bpt)
    (l₁ := l₆) (l₂ := l₇) (l₃ := l₈) (f₁ := false) (f₂ := false) (rp₂ := [])
    hu hbt hbAM hg hgt hq hel hrt hd hbAlM hbe (Nat.mod_lt _ (by decide)) hbi hba
  have hnot : pureVal ⟨L, A⟩ M (.mk (.unary .bitNot (.unsigned 64) (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd
      (.mk (.conv .arrayDecay (.mk (.var (.global "bit")) bt .lvalue l₅) false false []) bpt .rvalue l₆) be 8 false)
      bpt .rvalue l₇) true) bet .lvalue l₈) false false []) rt .rvalue l₉)) nt .rvalue l₁₀) =
      some ((notW (VCG.Examples.bitN (v % 64)) : Nat) : Int) := by
    rw [pureVal]; simp only [Ast.Expr.ty, hrti, ↓reduceIte, hr]; rfl
  have hC3 := hC.of_blocks he
  have hW3 : Writable M bw sz := fun blk' hb' => hW blk' (he ▸ hb')
  have hcj : cs.getD (v / 64) 0 < 2 ^ 64 := VCG.Examples.getD_lt hwc (by decide) _
  have hjm : v / 64 < (cs.map Int.ofNat).length := by simpa using hj
  have hnl : notW (VCG.Examples.bitN (v % 64)) < 2 ^ 64 := BitVec.isLt _
  have hand : cs.getD (v / 64) 0 &&& notW (VCG.Examples.bitN (v % 64)) < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left hcj
  refine reach_compoundLStmt (b := bw) (off := 0 + 8 * (v / 64)) (n := 8) (s := false) (al := 8)
    (x := ((cs.getD (v / 64) 0 : Nat) : Int)) (kl := .ulong) hIK
    ⟨hloc, hvol, hity, hkind, hacc,
      by simpa using hC3.slotAt hW3 (by simp; omega) (by decide) (by decide) (i := v / 64) hjm,
      by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        have hcv := hC3.2 (v / 64) hjm; rw [List.getElem_map] at hcv; simpa using hcv,
      hnot, ⟨rfl, rfl⟩, .ulong, false, 64, hct, rfl,
      by rw [VCG.Examples.convU64_nat hT hcj]; exact ia_and64 hcj hnl⟩
    hnK hI ?_
  intro hI₄
  rw [VCG.Examples.convU64_nat hT hand] at hI₄ ⊢
  have h1 := hC.set (i := v / 64) hjm (((cs.getD (v / 64) 0 &&& notW (VCG.Examples.bitN (v % 64)) : Nat) : Int))
  rw [VCG.Examples.wrapU8_nat hand] at h1
  simp only [Nat.zero_add] at hI₄ h1 ⊢
  refine h _ _ (cpdLBytes_length _ _) (hF.setMemS_lt hb StoreOK.ints _) (by simpa using hK) ?_ hI₄
  simpa [cpdLBytes, List.map_set] using h1

/-- **nauty.c:680, `DELELEMENT(fixedpts,tv);`** (`reach_delelS`). -/
theorem reach_680 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {bs bw : BlockId} (hs : SOK L A nauty m₀ "fixedpts" bs) (hp : Spec.PtrAt m₀ bs 0 (.blk bw 0 .whole))
    {cs : List Nat} {sz : Nat} (hC : VCG.CellsAt m₀ bw 0 8 false (cs.map Int.ofNat)) (hW : Writable m₀ bw sz)
    (hsz : 8 * cs.length ≤ sz) (hwc : ∀ x ∈ cs, x < 2 ^ 64) (hb : bw < m₀.next) (hnK : ¬ K bw)
    {bb : BlockId} (hbt : L.resolve A.unit "bit" = some bb)
    (hbA : IntsAt m₀ bb 0 8 false 64 (fun j => (VCG.Examples.bitN j : Int)))
    (hbAl : ∀ blk, m₀.blocks bb = some blk → VerifiedCC.Logic.BlkAligned blk 8) (hbb : bb < m₀.next)
    {st : BlockId} {v : Nat} (htv : look S "tv" = some ⟨"tv", st, .int 4 true 4, .int (v : Int)⟩) (hv : v < 2 ^ 31)
    (hj : v / 64 < cs.length) (p : Nat → SrcPos) (hI : I (.stmt (fp0.L680 p) k A stk M, log))
    (h : ∀ (bs' : List AByte) M', bs'.length = 8 → FrB heap L (VerifiedCC.Logic.setMem m₀ bw (8 * (v / 64)) bs') A S M' →
      (∀ b, K b → b < m₀.next) →
      VCG.CellsAt (VerifiedCC.Logic.setMem m₀ bw (8 * (v / 64)) bs') bw 0 8 false
        ((cs.set (v / 64) (cs.getD (v / 64) 0 &&& notW (VCG.Examples.bitN (v % 64)))).map Int.ofNat) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (fp0.L680 p) k A stk M, log) := by
  unfold fp0.L680 at hI ⊢
  exact reach_delelS hT hIK hF hK hu hs hp hC hW hsz hwc hb hnK hbt hbA hbAl hbb (pv_shr6 hT hF htv hv rfl)
    (pv_and63 hT hF htv hv rfl) hj rfl (by rw [hT]; rfl) rfl rfl (by rw [hT]; rfl) rfl rfl rfl rfl rfl
    (decay_bit hT _ rfl) rfl (by rw [hT]; rfl) rfl rfl (by simp [volFree, namedObj, ptrObj, pendAcc]) hI h

/-- **othernode0's nauty.c:837, `DELELEMENT(fixedpts,tv);`** (`reach_delelS`). -/
theorem reach_837 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {bs bw : BlockId} (hs : SOK L A nauty m₀ "fixedpts" bs) (hp : Spec.PtrAt m₀ bs 0 (.blk bw 0 .whole))
    {cs : List Nat} {sz : Nat} (hC : VCG.CellsAt m₀ bw 0 8 false (cs.map Int.ofNat)) (hW : Writable m₀ bw sz)
    (hsz : 8 * cs.length ≤ sz) (hwc : ∀ x ∈ cs, x < 2 ^ 64) (hb : bw < m₀.next) (hnK : ¬ K bw)
    {bb : BlockId} (hbt : L.resolve A.unit "bit" = some bb)
    (hbA : IntsAt m₀ bb 0 8 false 64 (fun j => (VCG.Examples.bitN j : Int)))
    (hbAl : ∀ blk, m₀.blocks bb = some blk → VerifiedCC.Logic.BlkAligned blk 8) (hbb : bb < m₀.next)
    {st : BlockId} {v : Nat} (htv : look S "tv" = some ⟨"tv", st, .int 4 true 4, .int (v : Int)⟩) (hv : v < 2 ^ 31)
    (hj : v / 64 < cs.length) (p : Nat → SrcPos) (hI : I (.stmt (on0.L837 p) k A stk M, log))
    (h : ∀ (bs' : List AByte) M', bs'.length = 8 → FrB heap L (VerifiedCC.Logic.setMem m₀ bw (8 * (v / 64)) bs') A S M' →
      (∀ b, K b → b < m₀.next) →
      VCG.CellsAt (VerifiedCC.Logic.setMem m₀ bw (8 * (v / 64)) bs') bw 0 8 false
        ((cs.set (v / 64) (cs.getD (v / 64) 0 &&& notW (VCG.Examples.bitN (v % 64)))).map Int.ofNat) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (on0.L837 p) k A stk M, log) := by
  unfold on0.L837 at hI ⊢
  exact reach_delelS hT hIK hF hK hu hs hp hC hW hsz hwc hb hnK hbt hbA hbAl hbb (pv_shr6 hT hF htv hv rfl)
    (pv_and63 hT hF htv hv rfl) hj rfl (by rw [hT]; rfl) rfl rfl (by rw [hT]; rfl) rfl rfl rfl rfl rfl
    (decay_bit hT _ rfl) rfl (by rw [hT]; rfl) rfl rfl (by simp [volFree, namedObj, ptrObj, pendAcc]) hI h

end
/-- info: 'LvccNautyProofs.C.SearchCalls.pv_shr6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pv_shr6
/-- info: 'LvccNautyProofs.C.SearchCalls.pv_and63' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pv_and63
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_addelS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_addelS
/-- info: 'LvccNautyProofs.C.SearchCalls.decay_bit' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms decay_bit
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_656' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_656
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_831' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_831
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_430' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_430
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_delelS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_delelS
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_680' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_680
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_837' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_837
end

/-! ### nauty.c:424-428 -/

section
open LvccNautyProofs.C.FT

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {stk : List Frame}

/-- **The 423 loop's invariant** at pass `j`: the frame's entry memory `m₂`
is `m₁` but for `lab`'s block `bl` and `ptn`'s `bp`, whose cells `t < j` hold
`t` and `2000000002`, the cells from `j` on as `m₁`'s. -/
def LpInv (L : Linked) (K : BlockId → Prop) (heap : Bool) (m₁ : Mem) (A : Act) (S : List Scope) (bl bp : BlockId)
    (szl szp N : Nat) (j : Nat) (A' : Act) (M : Mem) : Prop :=
  A' = A ∧ j ≤ N ∧ ∃ m₂, FrB heap L m₂ A (upd S "i" (.int (j : Int))) M ∧ (∀ b, K b → b < m₂.next) ∧
    m₂.next = m₁.next ∧ (∀ b, b ≠ bl → b ≠ bp → m₂.blocks b = m₁.blocks b) ∧ AttrsFrame m₁ m₂ ∧
    Spec.LiveAt m₂ bl szl 4 ∧ Spec.LiveAt m₂ bp szp 4 ∧
    (∀ t, t < j → cellValAt m₂ bl (4 * t) 4 true 4 = some (t : Int)) ∧
    (∀ t, t < j → cellValAt m₂ bp (4 * t) 4 true 4 = some 2000000002) ∧
    (∀ o, j ≤ o → cellValAt m₂ bl (4 * o) 4 true 4 = cellValAt m₁ bl (4 * o) 4 true 4) ∧
    (∀ o, j ≤ o → cellValAt m₂ bp (4 * o) 4 true 4 = cellValAt m₁ bp (4 * o) 4 true 4)

set_option maxHeartbeats 4000000 in
/-- **nauty.c:424-427, `for (i = 0; i < n; ++i) { lab[i] = i; ptn[i] = NAUTY_INFINITY; }`**
from pass `j` (`reach_vcg_loop`, `reach_vcg_block`, `reach_425`, `reach_426`): the parameters
`lab`, `ptn` holding the starts of the distinct blocks `bl`, `bp`, room for `N` cells each: at the
exit cell `t` of `bl` holds `t` and of `bp` 2000000002 (`t < N`), the cells from `N` on as on entry. -/
theorem reach_423loop (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) (p : Nat → SrcPos)
    {heap : Bool} {m₁ : Mem} {A : Act} {S : List Scope} {kl : Cont} (hu : L.units[A.unit]? = some nauty)
    {bn : BlockId} {N : Nat} (hsn : SOK L A nauty m₁ "n" bn) (hnv : IntAt m₁ bn 0 N) (hN : N < 2 ^ 31)
    {sl bl sp bp : BlockId} (hlab : look S "lab" = some ⟨"lab", sl, .ptr, .ptr (.blk bl 0 .whole)⟩)
    (hptn : look S "ptn" = some ⟨"ptn", sp, .ptr, .ptr (.blk bp 0 .whole)⟩) (hlp : bl ≠ bp)
    (hbnl : bn ≠ bl) (hbnp : bn ≠ bp) {si : BlockId} {v₀ : SV}
    (hi : look S "i" = some ⟨"i", si, .int 4 true 4, v₀⟩)
    (hbl : bl < m₁.next) (hbp : bp < m₁.next) (hKl : ¬ K bl) (hKp : ¬ K bp) {szl szp : Nat}
    (hWl : Writable m₁ bl szl) (hWp : Writable m₁ bp szp) (hszl : 4 * N ≤ szl) (hszp : 4 * N ≤ szp)
    (hk : ∀ m₂ M, FrB heap L m₂ A (upd S "i" (.int (N : Int))) M → (∀ b, K b → b < m₂.next) →
      m₂.next = m₁.next → (∀ b, b ≠ bl → b ≠ bp → m₂.blocks b = m₁.blocks b) → AttrsFrame m₁ m₂ →
      Spec.LiveAt m₂ bl szl 4 → Spec.LiveAt m₂ bp szp 4 →
      (∀ t, t < N → cellValAt m₂ bl (4 * t) 4 true 4 = some (t : Int)) →
      (∀ t, t < N → cellValAt m₂ bp (4 * t) 4 true 4 = some 2000000002) →
      (∀ o, N ≤ o → cellValAt m₂ bl (4 * o) 4 true 4 = cellValAt m₁ bl (4 * o) 4 true 4) →
      (∀ o, N ≤ o → cellValAt m₂ bp (4 * o) 4 true 4 = cellValAt m₁ bp (4 * o) 4 true 4) →
      I (.stmt .null kl A stk M, log) → Reach (openLTS L E) I W Q (.stmt .null kl A stk M, log))
    (j : Nat) (M : Mem) (hInv : LpInv L K heap m₁ A S bl bp szl szp N j A M)
    (hI : I (.stmt (nau.L423_2 p) kl A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L423_2 p) kl A stk M, log) := by
  have hlo : LayOK L A nau.ty3 (.int 4 true 4) := ⟨rfl, by rw [hT]; rfl⟩
  refine reach_vcg_loop (LpInv L K heap m₁ A S bl bp szl szp N) (fun j => N - j) ?_ j A M hInv hI
  rintro j A' M' ⟨hA', hjN, m₂, hF₂, hK₂, hn₂, he₂, hA₂, hLl₂, hLp₂, hCl₂, hCp₂, hOl₂, hOp₂⟩ hI₂ ih
  subst A'
  have look_i : look (upd S "i" (.int (j : Int))) "i" = some ⟨"i", si, .int 4 true 4, .int (j : Int)⟩ :=
    look_upd_self hi
  have look_lab : look (upd S "i" (.int (j : Int))) "lab" = some ⟨"lab", sl, .ptr, .ptr (.blk bl 0 .whole)⟩ :=
    look_upd_ne (by decide) hlab
  have look_ptn : look (upd S "i" (.int (j : Int))) "ptn" = some ⟨"ptn", sp, .ptr, .ptr (.blk bp 0 .whole)⟩ :=
    look_upd_ne (by decide) hptn
  unfold nau.L423_2 at hI₂ ⊢
  refine reach_forCB hIK hF₂ (cv_cmpStatic hT hF₂ hu (hsn.of hA₂ hn₂) (intAt_blocks (he₂ bn hbnl hbnp) hnv) look_i
    rfl rfl rfl hlo .lt) hK₂ hI₂ ?_ ?_
  · intro cs₁ M₃ hF₃ hK₃ hx hI₃
    have hj : j < N := by
      by_cases h : (j : Int) < N
      · omega
      · simp [cmpNum, h] at hx
    have hA₃ : AttrsFrame m₁ (addCons m₂ cs₁) := AttrsFrame.trans hA₂ (attrsFrame_addCons m₂ cs₁)
    have hLl₃ : Spec.LiveAt (addCons m₂ cs₁) bl szl 4 := hLl₂
    have hLp₃ : Spec.LiveAt (addCons m₂ cs₁) bp szp 4 := hLp₂
    have hWl₃ : Writable (addCons m₂ cs₁) bl szl := writable_attrs hA₃ hWl
    have hWp₃ : Writable (addCons m₂ cs₁) bp szp := writable_attrs hA₃ hWp
    have hbl₃ : bl < (addCons m₂ cs₁).next := by rw [addCons_next, hn₂]; exact hbl
    have hbp₃ : bp < (addCons m₂ cs₁).next := by rw [addCons_next, hn₂]; exact hbp
    unfold nau.L425_2 at hI₃ ⊢
    refine reach_vcg_block (xs := #[]) (ds := []) hIK hF₃ trivial List.nodup_nil (by simp) hK₃ hI₃ ?_
    intro M₄ hF₄ _ hI₄
    refine reach_nullSeq hIK hI₄ fun hI₅ => ?_
    refine reach_425 hT hF₄ hIK hK₃ look_lab look_i hbl₃ hKl hLl₃ hWl₃ (by omega) p hI₅ ?_
    intro M₅ hF₅ hK₅ hI₅'
    refine reach_nullSeq hIK hI₅' fun hI₆ => ?_
    refine reach_426 hT hF₅ hIK (by simpa using hK₅) look_ptn look_i (by simpa using hbp₃) hKp (VCG.LiveAt.setMem hLp₃)
      (hWp₃.setMem _ _) (by omega) p hI₆ ?_
    intro M₆ hF₆ hK₆ hI₆'
    refine reach_nullSeqEnd hIK hI₆' fun hI₇ => ?_
    refine reach_vcg_end hIK hF₆ hI₇ ?_
    intro M₇ hF₇ _ hI₈
    have hl : ∀ x : Int, ((bytesOfInt 4 x).map AByte.int).length = 4 := fun x => by simp [bytesOfInt]
    have hsl : SlotAt (addCons m₂ cs₁) bl (4 * j) 4 4 :=
      slotAt_of_live (by decide) hLl₃ hWl₃ (by omega) (Nat.dvd_mul_right 4 _)
    have hsp : SlotAt (setMem (addCons m₂ cs₁) bl (4 * j) ((bytesOfInt 4 (j : Int)).map AByte.int)) bp (4 * j) 4 4 :=
      slotAt_of_live (by decide) (VCG.LiveAt.setMem hLp₃) (hWp₃.setMem _ _) (by omega) (Nat.dvd_mul_right 4 _)
    refine VCG.reach_vcg_nullForInc (pre := true) (inc := true) hIK hF₇ look_i rfl rfl hlo (kl := .int) rfl
      (kc := .int) rfl (sg' := true) (w := 32) rfl
      (Cheap.cv_int hT (by omega) (by omega)) (intArith_add_signed ⟨by simp; omega, by simp; omega⟩)
      (Cheap.cv_int hT (by omega) (by omega)) (v' := ((j + 1 : Nat) : Int))
      (by rw [wrapInt_signed (by simp; omega) (by simp; omega) (by decide)]; push_cast; rfl)
      (fun b hb => by simpa using hK₆ b hb) hI₈ ?_
    intro M₈ hF₈ _ hI₉
    rw [upd_upd] at hF₈
    have hpl : bp ≠ bl := fun h => hlp h.symm
    refine ih (j + 1) A M₈ ⟨rfl, by omega, _, hF₈, fun b hb => by simpa using hK₆ b hb,
      by simp only [setMem_next]; exact hn₂,
      fun b hb1 hb2 => by rw [setMem_blocks_ne hb2, setMem_blocks_ne hb1]; exact he₂ b hb1 hb2,
      AttrsFrame.trans (AttrsFrame.trans hA₃ (attrsFrame_setMem _ _ _ _)) (attrsFrame_setMem _ _ _ _),
      VCG.LiveAt.setMem (VCG.LiveAt.setMem hLl₃), VCG.LiveAt.setMem (VCG.LiveAt.setMem hLp₃), ?_, ?_, ?_, ?_⟩
      (by omega) hI₉
    · intro t ht
      rw [cellValAt_setMem_ne hlp]
      by_cases htj : t = j
      · subst htj
        rw [cellValAt_setMem_self hsl.readAt, wrapInt_signed (by simp) (by simp; omega) (by decide)]
      · rw [cellValAt_setMem_disjoint (by rw [hl]; omega)]
        exact hCl₂ t (by omega)
    · intro t ht
      by_cases htj : t = j
      · subst htj
        rw [cellValAt_setMem_self hsp.readAt]; rfl
      · rw [cellValAt_setMem_disjoint (by rw [hl]; omega), cellValAt_setMem_ne hpl]
        exact hCp₂ t (by omega)
    · intro o ho
      rw [cellValAt_setMem_ne hlp, cellValAt_setMem_disjoint (by rw [hl]; omega)]
      exact hOl₂ o (by omega)
    · intro o ho
      rw [cellValAt_setMem_disjoint (by rw [hl]; omega), cellValAt_setMem_ne hpl]
      exact hOp₂ o (by omega)
  · intro cs₁ M₃ hF₃ hK₃ hx hI₃
    have hj : j = N := by
      by_cases h : (j : Int) < N
      · simp [cmpNum, h] at hx
      · omega
    subst hj
    exact hk _ M₃ hF₃ hK₃ hn₂ (fun b h1 h2 => he₂ b h1 h2) (AttrsFrame.trans hA₂ (attrsFrame_addCons m₂ cs₁))
      hLl₂ hLp₂ hCl₂ hCp₂ hOl₂ hOp₂ hI₃

set_option maxHeartbeats 4000000 in
/-- **nauty.c:424-428**, `{ i = 0; for (…) { lab[i] = i; ptn[i] = NAUTY_INFINITY; } } ptn[n-1] = 0;`
as the head of the block `nau.L423_4` (`reach_vcg_block`, `reach_vcg_assign`, `reach_423loop`,
`reach_vcg_end`, `reach_428`): with `1 ≤ N`, at the end cell `t` of `lab`'s block holds `t`
(`t < N`), of `ptn`'s 2000000002 (`t < N - 1`) and 0 (`N - 1`), the cells from `N` on and every
other block as on entry. -/
theorem reach_423seg (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) (p : Nat → SrcPos)
    {heap : Bool} {m₀ M : Mem} {A : Act} {S : List Scope} {rest : List Stmt} {k : Cont}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {bn : BlockId} {N : Nat} (hsn : SOK L A nauty m₀ "n" bn) (hnv : IntAt m₀ bn 0 N) (hN1 : 1 ≤ N)
    (hN : N < 2 ^ 31)
    {sl bl sp bp : BlockId} (hlab : look S "lab" = some ⟨"lab", sl, .ptr, .ptr (.blk bl 0 .whole)⟩)
    (hptn : look S "ptn" = some ⟨"ptn", sp, .ptr, .ptr (.blk bp 0 .whole)⟩) (hlp : bl ≠ bp)
    (hbnl : bn ≠ bl) (hbnp : bn ≠ bp) {si : BlockId} {v₀ : SV}
    (hi : look S "i" = some ⟨"i", si, .int 4 true 4, v₀⟩)
    (hbl : bl < m₀.next) (hbp : bp < m₀.next) (hKl : ¬ K bl) (hKp : ¬ K bp) {szl szp : Nat}
    (hLl : Spec.LiveAt m₀ bl szl 4) (hLp : Spec.LiveAt m₀ bp szp 4)
    (hWl : Writable m₀ bl szl) (hWp : Writable m₀ bp szp) (hszl : 4 * N ≤ szl) (hszp : 4 * N ≤ szp)
    (hI : I (.stmt (nau.L423_3 p) (.seq (nau.L428 p :: rest) k) A stk M, log))
    (h : ∀ m₂ M', FrB heap L m₂ A (upd S "i" (.int (N : Int))) M' → (∀ b, K b → b < m₂.next) →
      m₂.next = m₀.next → (∀ b, b ≠ bl → b ≠ bp → m₂.blocks b = m₀.blocks b) → AttrsFrame m₀ m₂ →
      Spec.LiveAt m₂ bl szl 4 → Spec.LiveAt m₂ bp szp 4 →
      (∀ t, t < N → cellValAt m₂ bl (4 * t) 4 true 4 = some (t : Int)) →
      (∀ t, t + 1 < N → cellValAt m₂ bp (4 * t) 4 true 4 = some 2000000002) →
      cellValAt m₂ bp (4 * (N - 1)) 4 true 4 = some 0 →
      (∀ o, N ≤ o → cellValAt m₂ bl (4 * o) 4 true 4 = cellValAt m₀ bl (4 * o) 4 true 4) →
      (∀ o, N ≤ o → cellValAt m₂ bp (4 * o) 4 true 4 = cellValAt m₀ bp (4 * o) 4 true 4) →
      I (.stmt .null (.seq rest k) A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null (.seq rest k) A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L423_3 p) (.seq (nau.L428 p :: rest) k) A stk M, log) := by
  have hlo : LayOK L A nau.ty3 (.int 4 true 4) := ⟨rfl, by rw [hT]; rfl⟩
  unfold nau.L423_3 at hI ⊢
  refine reach_vcg_block (xs := #[]) (ds := []) hIK hF trivial List.nodup_nil (by simp) hK hI ?_
  intro M₁ hF₁ _ hI₁
  refine reach_nullSeq hIK hI₁ fun hI₂ => ?_
  unfold nau.L423 at hI₂ ⊢
  refine reach_vcg_assign hIK hF₁ hi rfl hlo (v := 0) rfl (v' := 0) (by decide) hK hI₂ ?_
  intro M₂ hF₂ _ hI₃
  refine reach_nullSeq hIK hI₃ fun hI₄ => ?_
  refine reach_423loop (S := ⟨M.next, 0, newSlots [] [] M.next⟩ :: S) (A := A) hT hIK p hu hsn hnv hN hlab hptn hlp hbnl hbnp hi hbl hbp hKl hKp hWl hWp hszl hszp ?_ 0 M₂
    ⟨rfl, by omega, m₀, hF₂, hK, rfl, fun _ _ _ => rfl, attrsFrame_addCons m₀ [], hLl, hLp,
      fun t ht => absurd ht (by omega), fun t ht => absurd ht (by omega), fun _ _ => rfl, fun _ _ => rfl⟩ hI₄
  intro m₂ M₃ hF₃ hK₃ hn₃ he₃ hA₃ hLl₃ hLp₃ hCl₃ hCp₃ hOl₃ hOp₃ hI₅
  refine reach_nullSeqEnd hIK hI₅ fun hI₆ => ?_
  refine reach_vcg_end hIK hF₃ hI₆ ?_
  intro M₄ hF₄ _ hI₇
  refine reach_nullSeq hIK hI₇ fun hI₈ => ?_
  have hsn₃ : SOK L A nauty m₂ "n" bn := hsn.of hA₃ hn₃
  have hnv₃ : IntAt m₂ bn 0 N := intAt_blocks (he₃ bn hbnl hbnp) hnv
  refine reach_428 hT hF₄ hIK hK₃ hu hsn₃ hnv₃ hN1 hN (look_upd_ne (by decide) hptn) (hn₃ ▸ hbp) hKp hLp₃
    (writable_attrs hA₃ hWp) (by omega) p hI₈ ?_
  intro M₅ hF₅ hK₅ hI₉
  have hl : ((bytesOfInt 4 0).map AByte.int).length = 4 := by simp [bytesOfInt]
  have hsp : SlotAt m₂ bp (4 * (N - 1)) 4 4 :=
    slotAt_of_live (by decide) hLp₃ (writable_attrs hA₃ hWp) (by omega) (Nat.dvd_mul_right 4 _)
  have hpl : bp ≠ bl := fun h => hlp h.symm
  refine h _ M₅ hF₅ (by simpa using hK₅) (by simp only [setMem_next]; exact hn₃)
    (fun b h1 h2 => by rw [setMem_blocks_ne h2]; exact he₃ b h1 h2)
    (AttrsFrame.trans hA₃ (attrsFrame_setMem _ _ _ _)) (VCG.LiveAt.setMem hLl₃) (VCG.LiveAt.setMem hLp₃)
    (fun t ht => by rw [cellValAt_setMem_ne hlp]; exact hCl₃ t ht)
    (fun t ht => by rw [cellValAt_setMem_disjoint (by rw [hl]; omega)]; exact hCp₃ t (by omega))
    (by rw [cellValAt_setMem_self hsp.readAt]; rfl)
    (fun o ho => by rw [cellValAt_setMem_ne hlp]; exact hOl₃ o ho)
    (fun o ho => by rw [cellValAt_setMem_disjoint (by rw [hl]; omega)]; exact hOp₃ o ho) hI₉
end
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_423loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_423loop
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_423seg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_423seg
end

/-! ### The `stats->` and `tcnode->` member stores (#1808) -/

/-- `stats->f`, member `i` of the `statsblk` (composite 39) behind the static
`stats`, at the pointer type `t0`, the composite type `dt` and the member type `t`. -/
@[reducible] noncomputable def statsE (t0 dt t : QualType) (i : Nat) (l₁ l₂ l₃ l₄ : SrcPos) : Ast.Expr :=
  .mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.global "stats")) t0 .lvalue l₁) false false [])
    t0 .rvalue l₂) false) dt .lvalue l₃) 39 i) t .lvalue l₄

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`stats->f`'s designator and slot** (`pv_staticPtr`, `locVal_memberDeref`, as #1808's
`locVal_memberStatic`): `stats` holding the start of `bst`, live for the 88 bytes of a
`statsblk` and writable, member `i` at offset `o` of `w` bytes. -/
theorem statsLoc {heap : Bool} (hF : FrB heap L m₀ A S M)
    (hu : L.units[A.unit]? = some nauty) {sb bst : BlockId} (hs : SOK L A nauty m₀ "stats" sb)
    (hp : Spec.PtrAt m₀ sb 0 (.blk bst 0 .whole)) (hob : Spec.LiveAt m₀ bst 88 8) (hWr : Writable m₀ bst 88)
    (hbn : bst < m₀.next) {t0 dt t : QualType} (htp : ptrTy t0 = true)
    (hap : accessOf L.target (L.enums A.unit) t0 = some (.ptr, 8)) {i o : Nat}
    (hmo : (memberOf (L.comps A.unit) 39 i).map Member.offset = some o) {w : Nat} (hw : 0 < w) (hw8 : w ∣ 8)
    (hd : w ∣ o) (hle : o + w ≤ 88) (l₁ l₂ l₃ l₄ : SrcPos) :
    locVal ⟨L, A⟩ M (statsE t0 dt t i l₁ l₂ l₃ l₄) = some (.blk bst o .whole) ∧
      volFree ⟨L, A⟩ (statsE t0 dt t i l₁ l₂ l₃ l₄) = true ∧ SlotAt M bst o w w := by
  have hsz : compSize (L.comps A.unit) 39 = some 88 := by unfold Linked.comps; rw [hu]; rfl
  obtain ⟨mb, hmb, rfl⟩ : ∃ mb, memberOf (L.comps A.unit) 39 i = some mb ∧ mb.offset = o := by
    cases h' : memberOf (L.comps A.unit) 39 i with
    | none => rw [h'] at hmo; cases hmo
    | some mb => rw [h'] at hmo; exact ⟨mb, rfl, Option.some.inj hmo⟩
  have heM : M.blocks bst = m₀.blocks bst := blocks_lt hF hbn
  have hpe := pv_staticPtr (t' := t0) (cat := .rvalue) (l := l₁) (l' := l₂) (f₁ := false) (f₂ := false)
    (rp := []) hF hu hs hp (t := t0) htp hap (.inl rfl)
  have hobM : Spec.LiveAt M bst 88 8 := liveB heM hob
  obtain ⟨blk, hb, h1, h2, h3, -⟩ := hobM
  have hadd : (addPtr M (.blk bst 0 .whole) 88).isSome := by simp [addPtr, hb, h1, h2]; omega
  have hl := locVal_memberDeref (t := t) (l := l₄) (dt := dt) (l₀ := l₃) (sb := false) hpe hmb hsz (by omega) hadd
  simp only [Nat.zero_add] at hl
  refine ⟨hl, volFree_memberDerefVar _, ?_⟩
  exact slotAt_of_live hw (VCG.LiveAt.mono (liveB heM hob) (Nat.le_refl _) hw8)
    (fun blk hb => hWr blk (heM ▸ hb)) hle hd

/-- **`stats->f = rhs;`** for an integer member at offset `o` of `w` bytes (`statsLoc`,
`reach_vcg_assignLtS`): the frame holds at the entry memory with the member written. -/
theorem reach_statsAsg (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {sb bst : BlockId} (hs : SOK L A nauty m₀ "stats" sb) (hp : Spec.PtrAt m₀ sb 0 (.blk bst 0 .whole))
    (hob : Spec.LiveAt m₀ bst 88 8) (hWr : Writable m₀ bst 88) (hbn : bst < m₀.next) (hKb : ¬ K bst)
    {t0 dt t : QualType} (htp : ptrTy t0 = true) (hap : accessOf L.target (L.enums A.unit) t0 = some (.ptr, 8))
    {i o : Nat} (hmo : (memberOf (L.comps A.unit) 39 i).map Member.offset = some o) {w : Nat} (hw : 0 < w)
    (hw8 : w ∣ 8) (hd : w ∣ o) (hle : o + w ≤ 88) (ht : intTy t = true) {sg : Bool}
    (hacc : accessOf L.target (L.enums A.unit) t = some (.int w sg, w)) {rhs : Ast.Expr} {v : Int}
    (hr : pureVal ⟨L, A⟩ M rhs = some v) {l₁ l₂ l₃ l₄ : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hI : I (.stmt (.expr (.mk (.assign (statsE t0 dt t i l₁ l₂ l₃ l₄) rhs) ty cat loc)) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bst o ((bytesOfInt w v).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign (statsE t0 dt t i l₁ l₂ l₃ l₄) rhs) ty cat loc)) k A stk M, log) := by
  obtain ⟨hl, hvf, hslot⟩ := statsLoc hF hu hs hp hob hWr hbn htp hap hmo hw hw8 hd hle l₁ l₂ l₃ l₄ (t := t) (dt := dt)
  exact reach_vcg_assignLtS hIK hF (asgL_int hl hvf ht hacc hslot hr) hbn StoreOK.ints hKb hK hI
    (fun M' hF' hK' hI' => h M' hF' (fun b hb => by simpa using hK' b hb) hI')

/-- **`++stats->f;`** for an `unsigned long` member at offset `o` holding `x`
(`statsLoc`, `reach_vcg_incLt`): the member becomes `wrapU 64 (x + 1)`. -/
theorem reach_statsInc (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {sb bst : BlockId} (hs : SOK L A nauty m₀ "stats" sb) (hp : Spec.PtrAt m₀ sb 0 (.blk bst 0 .whole))
    (hob : Spec.LiveAt m₀ bst 88 8) (hWr : Writable m₀ bst 88) (hbn : bst < m₀.next) (hKb : ¬ K bst)
    {t0 dt t : QualType} (htp : ptrTy t0 = true) (hap : accessOf L.target (L.enums A.unit) t0 = some (.ptr, 8))
    {i o : Nat} (hmo : (memberOf (L.comps A.unit) 39 i).map Member.offset = some o) (hd : 8 ∣ o) (hle : o + 8 ≤ 88)
    (ht : intTy t = true) (hkind : t.ty = .int .ulong)
    (hacc : accessOf L.target (L.enums A.unit) t = some (.int 8 false, 8)) {x : Int}
    (hx : cellValAt m₀ bst o 8 false 8 = some x) {ct ty : QualType} (hct : ct.ty = .int .ulong) {fe : Bool}
    {l₁ l₂ l₃ l₄ : SrcPos} {cat : ValueCat} {loc : SrcPos}
    (hI : I (.stmt (.expr (.mk (.incDec true true (statsE t0 dt t i l₁ l₂ l₃ l₄) (.unsigned 64) ct fe) ty cat loc))
      k A stk M, log))
    (h : FrB heap L (setMem m₀ bst o (cpdLBytes 8 (convInt L.target .ulong (wrapU 64 (convInt L.target .ulong x + 1)))))
        A S (setMem M bst o (cpdLBytes 8 (convInt L.target .ulong (wrapU 64 (convInt L.target .ulong x + 1))))) →
      (∀ b, K b → b < m₀.next) →
      I (.stmt .null k A stk (setMem M bst o (cpdLBytes 8 (convInt L.target .ulong (wrapU 64 (convInt L.target .ulong x + 1))))), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k A stk (setMem M bst o (cpdLBytes 8 (convInt L.target .ulong (wrapU 64 (convInt L.target .ulong x + 1))))), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.incDec true true (statsE t0 dt t i l₁ l₂ l₃ l₄) (.unsigned 64) ct fe)
      ty cat loc)) k A stk M, log) := by
  obtain ⟨hl, hvf, hslot⟩ := statsLoc hF hu hs hp hob hWr hbn htp hap hmo (w := 8) (by decide) (by decide) hd hle
    l₁ l₂ l₃ l₄ (t := t) (dt := dt)
  have hxM : cellValAt M bst o 8 false 8 = some x := by rw [cvB (blocks_lt hF hbn)]; exact hx
  exact reach_vcg_incLt hIK hF ⟨hl, hvf, ht, hkind, hacc, hslot, hxM, .ulong, false, 64, hct, rfl, by simp [intArith]⟩
    hbn hKb hK hI (fun h1 h2 h3 => h h1 (by simpa using h2) h3)

/-- **`stats->f += rhs;`** for an `unsigned long` member at offset `o` holding `x`, `rhs`
reading `y` (`statsLoc`, `reach_vcg_compoundLt`): the member becomes `wrapU 64 (x + y)`. -/
theorem reach_statsAdd (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {sb bst : BlockId} (hs : SOK L A nauty m₀ "stats" sb) (hp : Spec.PtrAt m₀ sb 0 (.blk bst 0 .whole))
    (hob : Spec.LiveAt m₀ bst 88 8) (hWr : Writable m₀ bst 88) (hbn : bst < m₀.next) (hKb : ¬ K bst)
    {t0 dt t : QualType} (htp : ptrTy t0 = true) (hap : accessOf L.target (L.enums A.unit) t0 = some (.ptr, 8))
    {i o : Nat} (hmo : (memberOf (L.comps A.unit) 39 i).map Member.offset = some o) (hd : 8 ∣ o) (hle : o + 8 ≤ 88)
    (ht : intTy t = true) (hkind : t.ty = .int .ulong)
    (hacc : accessOf L.target (L.enums A.unit) t = some (.int 8 false, 8)) {x : Int}
    (hx : cellValAt m₀ bst o 8 false 8 = some x) {rhs : Ast.Expr} {y : Int} (hr : pureVal ⟨L, A⟩ M rhs = some y)
    {ct ty : QualType} (hct : ct.ty = .int .ulong)
    {l₁ l₂ l₃ l₄ : SrcPos} {cat : ValueCat} {loc : SrcPos}
    (hI : I (.stmt (.expr (.mk (.compoundAssign .add (.unsigned 64) (statsE t0 dt t i l₁ l₂ l₃ l₄) rhs ct .usualArith
      .assign false) ty cat loc)) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bst o (cpdLBytes 8 (convInt L.target .ulong (wrapU 64 (convInt L.target .ulong x + y)))))
        A S M' → (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.compoundAssign .add (.unsigned 64) (statsE t0 dt t i l₁ l₂ l₃ l₄) rhs
      ct .usualArith .assign false) ty cat loc)) k A stk M, log) := by
  obtain ⟨hl, hvf, hslot⟩ := statsLoc hF hu hs hp hob hWr hbn htp hap hmo (w := 8) (by decide) (by decide) hd hle
    l₁ l₂ l₃ l₄ (t := t) (dt := dt)
  have hxM : cellValAt M bst o 8 false 8 = some x := by rw [cvB (blocks_lt hF hbn)]; exact hx
  exact reach_vcg_compoundLt hIK hF ⟨hl, hvf, ht, hkind, hacc, hslot, hxM, hr, ⟨rfl, rfl⟩, .ulong, false, 64, hct, rfl,
    by simp [intArith]⟩ hbn hKb hK hI (fun M' h1 h2 h3 => h M' h1 (by simpa using h2) h3)

/-- **nauty.c:470, `stats->grpsize2 = 0;`** (`reach_statsAsg`). -/
theorem reach_470 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {sb bst : BlockId} (hs : SOK L A nauty m₀ "stats" sb) (hp : Spec.PtrAt m₀ sb 0 (.blk bst 0 .whole))
    (hob : Spec.LiveAt m₀ bst 88 8) (hWr : Writable m₀ bst 88) (hbn : bst < m₀.next) (hKb : ¬ K bst)
    (p : Nat → SrcPos) (hI : I (.stmt (nau.L470 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bst 8 ((bytesOfInt 4 0).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L470 p) k A stk M, log) := by
  unfold nau.L470 at hI ⊢
  exact reach_statsAsg hIK hF hK hu hs hp hob hWr hbn hKb rfl (by rw [hT]; rfl) (i := 1)
    (by unfold Linked.comps; rw [hu]; rfl) (by decide) (by decide) (by decide) (by decide) rfl (by rw [hT]; rfl)
    (by simp [pureVal]) hI h

/-- **nauty.c:471, `stats->numgenerators = 0;`** (`reach_statsAsg`). -/
theorem reach_471 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {sb bst : BlockId} (hs : SOK L A nauty m₀ "stats" sb) (hp : Spec.PtrAt m₀ sb 0 (.blk bst 0 .whole))
    (hob : Spec.LiveAt m₀ bst 88 8) (hWr : Writable m₀ bst 88) (hbn : bst < m₀.next) (hKb : ¬ K bst)
    (p : Nat → SrcPos) (hI : I (.stmt (nau.L471 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bst 16 ((bytesOfInt 4 0).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L471 p) k A stk M, log) := by
  unfold nau.L471 at hI ⊢
  exact reach_statsAsg hIK hF hK hu hs hp hob hWr hbn hKb rfl (by rw [hT]; rfl) (i := 3)
    (by unfold Linked.comps; rw [hu]; rfl) (by decide) (by decide) (by decide) (by decide) rfl (by rw [hT]; rfl)
    (by simp [pureVal]) hI h

/-- **nauty.c:492, `stats->errstatus = 0;`** (`reach_statsAsg`). -/
theorem reach_492 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {sb bst : BlockId} (hs : SOK L A nauty m₀ "stats" sb) (hp : Spec.PtrAt m₀ sb 0 (.blk bst 0 .whole))
    (hob : Spec.LiveAt m₀ bst 88 8) (hWr : Writable m₀ bst 88) (hbn : bst < m₀.next) (hKb : ¬ K bst)
    (p : Nat → SrcPos) (hI : I (.stmt (nau.L492 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bst 20 ((bytesOfInt 4 0).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L492 p) k A stk M, log) := by
  unfold nau.L492 at hI ⊢
  exact reach_statsAsg hIK hF hK hu hs hp hob hWr hbn hKb rfl (by rw [hT]; rfl) (i := 4)
    (by unfold Linked.comps; rw [hu]; rfl) (by decide) (by decide) (by decide) (by decide) rfl (by rw [hT]; rfl)
    (by simp [pureVal]) hI h

/-- **nauty.c:472, `stats->numnodes = 0;`** (`reach_statsAsg`). -/
theorem reach_472 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {sb bst : BlockId} (hs : SOK L A nauty m₀ "stats" sb) (hp : Spec.PtrAt m₀ sb 0 (.blk bst 0 .whole))
    (hob : Spec.LiveAt m₀ bst 88 8) (hWr : Writable m₀ bst 88) (hbn : bst < m₀.next) (hKb : ¬ K bst)
    (p : Nat → SrcPos) (hI : I (.stmt (nau.L472 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bst 24 ((bytesOfInt 8 0).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L472 p) k A stk M, log) := by
  unfold nau.L472 at hI ⊢
  exact reach_statsAsg hIK hF hK hu hs hp hob hWr hbn hKb rfl (by rw [hT]; rfl) (i := 5)
    (by unfold Linked.comps; rw [hu]; rfl) (by decide) (by decide) (by decide) (by decide) rfl (by rw [hT]; rfl)
    (by simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals]; simp (config := {decide := true}) only [↓reduceIte, Option.map_some]; rw [hT]; rfl) hI h

/-- **nauty.c:473, `stats->numbadleaves = 0;`** (`reach_statsAsg`). -/
theorem reach_473 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {sb bst : BlockId} (hs : SOK L A nauty m₀ "stats" sb) (hp : Spec.PtrAt m₀ sb 0 (.blk bst 0 .whole))
    (hob : Spec.LiveAt m₀ bst 88 8) (hWr : Writable m₀ bst 88) (hbn : bst < m₀.next) (hKb : ¬ K bst)
    (p : Nat → SrcPos) (hI : I (.stmt (nau.L473 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bst 32 ((bytesOfInt 8 0).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L473 p) k A stk M, log) := by
  unfold nau.L473 at hI ⊢
  exact reach_statsAsg hIK hF hK hu hs hp hob hWr hbn hKb rfl (by rw [hT]; rfl) (i := 6)
    (by unfold Linked.comps; rw [hu]; rfl) (by decide) (by decide) (by decide) (by decide) rfl (by rw [hT]; rfl)
    (by simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals]; simp (config := {decide := true}) only [↓reduceIte, Option.map_some]; rw [hT]; rfl) hI h

/-- **nauty.c:474, `stats->tctotal = 0;`** (`reach_statsAsg`). -/
theorem reach_474 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {sb bst : BlockId} (hs : SOK L A nauty m₀ "stats" sb) (hp : Spec.PtrAt m₀ sb 0 (.blk bst 0 .whole))
    (hob : Spec.LiveAt m₀ bst 88 8) (hWr : Writable m₀ bst 88) (hbn : bst < m₀.next) (hKb : ¬ K bst)
    (p : Nat → SrcPos) (hI : I (.stmt (nau.L474 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bst 48 ((bytesOfInt 8 0).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L474 p) k A stk M, log) := by
  unfold nau.L474 at hI ⊢
  exact reach_statsAsg hIK hF hK hu hs hp hob hWr hbn hKb rfl (by rw [hT]; rfl) (i := 8)
    (by unfold Linked.comps; rw [hu]; rfl) (by decide) (by decide) (by decide) (by decide) rfl (by rw [hT]; rfl)
    (by simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals]; simp (config := {decide := true}) only [↓reduceIte, Option.map_some]; rw [hT]; rfl) hI h

/-- **nauty.c:475, `stats->canupdates = 0;`** (`reach_statsAsg`). -/
theorem reach_475 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {sb bst : BlockId} (hs : SOK L A nauty m₀ "stats" sb) (hp : Spec.PtrAt m₀ sb 0 (.blk bst 0 .whole))
    (hob : Spec.LiveAt m₀ bst 88 8) (hWr : Writable m₀ bst 88) (hbn : bst < m₀.next) (hKb : ¬ K bst)
    (p : Nat → SrcPos) (hI : I (.stmt (nau.L475 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bst 56 ((bytesOfInt 8 0).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L475 p) k A stk M, log) := by
  unfold nau.L475 at hI ⊢
  exact reach_statsAsg hIK hF hK hu hs hp hob hWr hbn hKb rfl (by rw [hT]; rfl) (i := 9)
    (by unfold Linked.comps; rw [hu]; rfl) (by decide) (by decide) (by decide) (by decide) rfl (by rw [hT]; rfl)
    (by simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals]; simp (config := {decide := true}) only [↓reduceIte, Option.map_some]; rw [hT]; rfl) hI h

/-- **nauty.c:476, `stats->numorbits = n;`** (`reach_statsAsg`). -/
theorem reach_476 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {sb bst : BlockId} (hs : SOK L A nauty m₀ "stats" sb) (hp : Spec.PtrAt m₀ sb 0 (.blk bst 0 .whole))
    (hob : Spec.LiveAt m₀ bst 88 8) (hWr : Writable m₀ bst 88) (hbn : bst < m₀.next) (hKb : ¬ K bst)
    {bn : BlockId} {v : Int} (hn : SOK L A nauty m₀ "n" bn) (hv : IntAt m₀ bn 0 v)
    (p : Nat → SrcPos) (hI : I (.stmt (nau.L476 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bst 12 ((bytesOfInt 4 v).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L476 p) k A stk M, log) := by
  unfold nau.L476 at hI ⊢
  exact reach_statsAsg hIK hF hK hu hs hp hob hWr hbn hKb rfl (by rw [hT]; rfl) (i := 2)
    (by unfold Linked.comps; rw [hu]; rfl) (by decide) (by decide) (by decide) (by decide) rfl (by rw [hT]; rfl)
    (pv_sok hT hF hu hn hv rfl) hI h

/-- **nauty.c:516, `stats->invapplics = invapplics;`** (`reach_statsAsg`). -/
theorem reach_516 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {sb bst : BlockId} (hs : SOK L A nauty m₀ "stats" sb) (hp : Spec.PtrAt m₀ sb 0 (.blk bst 0 .whole))
    (hob : Spec.LiveAt m₀ bst 88 8) (hWr : Writable m₀ bst 88) (hbn : bst < m₀.next) (hKb : ¬ K bst)
    {bi : BlockId} {z : Int} (hi : SOK L A nauty m₀ "invapplics" bi) (hz : cellVal m₀ bi 8 false 8 = some z)
    (p : Nat → SrcPos) (hI : I (.stmt (nau.L516 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bst 64 ((bytesOfInt 8 z).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L516 p) k A stk M, log) := by
  unfold nau.L516 at hI ⊢
  exact reach_statsAsg hIK hF hK hu hs hp hob hWr hbn hKb rfl (by rw [hT]; rfl) (i := 10)
    (by unfold Linked.comps; rw [hu]; rfl) (by decide) (by decide) (by decide) (by decide) rfl (by rw [hT]; rfl)
    (VCG.pv_static hi.1 rfl (by simp only [declVol]; rw [hu]; exact hi.2.1) (by rw [hT]; rfl)
      (by unfold cellVal at hz ⊢; rw [blocks_lt hF hi.2.2.1]; exact hz)) hI h

/-- **nauty.c:517, `stats->invsuccesses = invsuccesses;`** (`reach_statsAsg`). -/
theorem reach_517 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {sb bst : BlockId} (hs : SOK L A nauty m₀ "stats" sb) (hp : Spec.PtrAt m₀ sb 0 (.blk bst 0 .whole))
    (hob : Spec.LiveAt m₀ bst 88 8) (hWr : Writable m₀ bst 88) (hbn : bst < m₀.next) (hKb : ¬ K bst)
    {bi : BlockId} {z : Int} (hi : SOK L A nauty m₀ "invsuccesses" bi) (hz : cellVal m₀ bi 8 false 8 = some z)
    (p : Nat → SrcPos) (hI : I (.stmt (nau.L517 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bst 72 ((bytesOfInt 8 z).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L517 p) k A stk M, log) := by
  unfold nau.L517 at hI ⊢
  exact reach_statsAsg hIK hF hK hu hs hp hob hWr hbn hKb rfl (by rw [hT]; rfl) (i := 11)
    (by unfold Linked.comps; rw [hu]; rfl) (by decide) (by decide) (by decide) (by decide) rfl (by rw [hT]; rfl)
    (VCG.pv_static hi.1 rfl (by simp only [declVol]; rw [hu]; exact hi.2.1) (by rw [hT]; rfl)
      (by unfold cellVal at hz ⊢; rw [blocks_lt hF hi.2.2.1]; exact hz)) hI h

/-- **nauty.c:588, `++stats->numnodes;`** in `firstpathnode0` (`reach_statsInc`): `numnodes`
holding `x` becomes `x + 1` modulo `2^64`. -/
theorem reach_588 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {sb bst : BlockId} (hs : SOK L A nauty m₀ "stats" sb) (hp : Spec.PtrAt m₀ sb 0 (.blk bst 0 .whole))
    (hob : Spec.LiveAt m₀ bst 88 8) (hWr : Writable m₀ bst 88) (hbn : bst < m₀.next) (hKb : ¬ K bst)
    {x : Int} (hx : cellValAt m₀ bst 24 8 false 8 = some x)
    (p : Nat → SrcPos) (hI : I (.stmt (fp0.L588 p) k A stk M, log))
    (h : FrB heap L (setMem m₀ bst 24 (cpdLBytes 8 (convInt L.target .ulong (wrapU 64 (convInt L.target .ulong x + 1))))) A S (setMem M bst 24 (cpdLBytes 8 (convInt L.target .ulong (wrapU 64 (convInt L.target .ulong x + 1))))) →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk (setMem M bst 24 (cpdLBytes 8 (convInt L.target .ulong (wrapU 64 (convInt L.target .ulong x + 1))))), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (setMem M bst 24 (cpdLBytes 8 (convInt L.target .ulong (wrapU 64 (convInt L.target .ulong x + 1))))), log)) :
    Reach (openLTS L E) I W Q (.stmt (fp0.L588 p) k A stk M, log) := by
  unfold fp0.L588 at hI ⊢
  exact reach_statsInc hIK hF hK hu hs hp hob hWr hbn hKb rfl (by rw [hT]; rfl) (i := 5)
    (by unfold Linked.comps; rw [hu]; rfl) (by decide) (by decide) rfl rfl (by rw [hT]; rfl) hx rfl hI h

/-- **nauty.c:754, `++stats->numnodes;`** in `othernode0` (`reach_statsInc`): `numnodes`
holding `x` becomes `x + 1` modulo `2^64`. -/
theorem reach_754 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {sb bst : BlockId} (hs : SOK L A nauty m₀ "stats" sb) (hp : Spec.PtrAt m₀ sb 0 (.blk bst 0 .whole))
    (hob : Spec.LiveAt m₀ bst 88 8) (hWr : Writable m₀ bst 88) (hbn : bst < m₀.next) (hKb : ¬ K bst)
    {x : Int} (hx : cellValAt m₀ bst 24 8 false 8 = some x)
    (p : Nat → SrcPos) (hI : I (.stmt (on0.L754 p) k A stk M, log))
    (h : FrB heap L (setMem m₀ bst 24 (cpdLBytes 8 (convInt L.target .ulong (wrapU 64 (convInt L.target .ulong x + 1))))) A S (setMem M bst 24 (cpdLBytes 8 (convInt L.target .ulong (wrapU 64 (convInt L.target .ulong x + 1))))) →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk (setMem M bst 24 (cpdLBytes 8 (convInt L.target .ulong (wrapU 64 (convInt L.target .ulong x + 1))))), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (setMem M bst 24 (cpdLBytes 8 (convInt L.target .ulong (wrapU 64 (convInt L.target .ulong x + 1))))), log)) :
    Reach (openLTS L E) I W Q (.stmt (on0.L754 p) k A stk M, log) := by
  unfold on0.L754 at hI ⊢
  exact reach_statsInc hIK hF hK hu hs hp hob hWr hbn hKb rfl (by rw [hT]; rfl) (i := 5)
    (by unfold Linked.comps; rw [hu]; rfl) (by decide) (by decide) rfl rfl (by rw [hT]; rfl) hx rfl hI h

/-- **nauty.c:614, `stats->tctotal += tcellsize;`** in `firstpathnode0` (`reach_statsAdd`):
`tctotal` holding `x` becomes `x + tcellsize` modulo `2^64`. -/
theorem reach_614 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {sb bst : BlockId} (hs : SOK L A nauty m₀ "stats" sb) (hp : Spec.PtrAt m₀ sb 0 (.blk bst 0 .whole))
    (hob : Spec.LiveAt m₀ bst 88 8) (hWr : Writable m₀ bst 88) (hbn : bst < m₀.next) (hKb : ¬ K bst)
    {x : Int} (hx : cellValAt m₀ bst 48 8 false 8 = some x)
    {st : BlockId} {tc : Int} (htc : look S "tcellsize" = some ⟨"tcellsize", st, .int 4 true 4, .int tc⟩)
    (p : Nat → SrcPos) (hI : I (.stmt (fp0.L614 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bst 48 (cpdLBytes 8 (convInt L.target .ulong (wrapU 64 (convInt L.target .ulong x + convInt L.target .ulong tc))))) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (fp0.L614 p) k A stk M, log) := by
  unfold fp0.L614 at hI ⊢
  have hv : pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local "tcellsize")) fp0.ty3 .lvalue (p 209)) false false [])
      fp0.ty3 .rvalue (p 210)) = some tc := hF.pureVal htc rfl rfl ⟨rfl, by rw [hT]; rfl⟩
  have hr : pureVal ⟨L, A⟩ M (.mk (.conv .usualArith (.mk (.conv .lvalue (.mk (.var (.local "tcellsize")) fp0.ty3
      .lvalue (p 209)) false false []) fp0.ty3 .rvalue (p 210)) false false []) fp0.ty8 .rvalue (p 211)) =
      some (convInt L.target .ulong tc) := by
    simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals] at hv ⊢; rw [hv]
    simp (config := {decide := true}) only [↓reduceIte, Option.map_some]
  exact reach_statsAdd hIK hF hK hu hs hp hob hWr hbn hKb rfl (by rw [hT]; rfl) (i := 8)
    (by unfold Linked.comps; rw [hu]; rfl) (by decide) (by decide) rfl rfl (by rw [hT]; rfl) hx hr rfl hI h

/-- **nauty.c:806, `stats->tctotal += tcellsize;`** in `othernode0` (`reach_statsAdd`):
`tctotal` holding `x` becomes `x + tcellsize` modulo `2^64`. -/
theorem reach_806 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {sb bst : BlockId} (hs : SOK L A nauty m₀ "stats" sb) (hp : Spec.PtrAt m₀ sb 0 (.blk bst 0 .whole))
    (hob : Spec.LiveAt m₀ bst 88 8) (hWr : Writable m₀ bst 88) (hbn : bst < m₀.next) (hKb : ¬ K bst)
    {x : Int} (hx : cellValAt m₀ bst 48 8 false 8 = some x)
    {st : BlockId} {tc : Int} (htc : look S "tcellsize" = some ⟨"tcellsize", st, .int 4 true 4, .int tc⟩)
    (p : Nat → SrcPos) (hI : I (.stmt (on0.L806 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bst 48 (cpdLBytes 8 (convInt L.target .ulong (wrapU 64 (convInt L.target .ulong x + convInt L.target .ulong tc))))) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (on0.L806 p) k A stk M, log) := by
  unfold on0.L806 at hI ⊢
  have hv : pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local "tcellsize")) on0.ty3 .lvalue (p 349)) false false [])
      on0.ty3 .rvalue (p 350)) = some tc := hF.pureVal htc rfl rfl ⟨rfl, by rw [hT]; rfl⟩
  have hr : pureVal ⟨L, A⟩ M (.mk (.conv .usualArith (.mk (.conv .lvalue (.mk (.var (.local "tcellsize")) on0.ty3
      .lvalue (p 349)) false false []) on0.ty3 .rvalue (p 350)) false false []) on0.ty8 .rvalue (p 351)) =
      some (convInt L.target .ulong tc) := by
    simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals] at hv ⊢; rw [hv]
    simp (config := {decide := true}) only [↓reduceIte, Option.map_some]
  exact reach_statsAdd hIK hF hK hu hs hp hob hWr hbn hKb rfl (by rw [hT]; rfl) (i := 8)
    (by unfold Linked.comps; rw [hu]; rfl) (by decide) (by decide) rfl rfl (by rw [hT]; rfl) hx hr rfl hI h

/-- `x->next`, member 0 of the `TCNODE` (composite 50) a local pointer `x` addresses. -/
@[reducible] noncomputable def tcnE (x : String) (t0 dt t : QualType) (l₁ l₂ l₃ l₄ : SrcPos) : Ast.Expr :=
  .mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.local x)) t0 .lvalue l₁) false false [])
    t0 .rvalue l₂) false) dt .lvalue l₃) 50 0) t .lvalue l₄

/-- **`x->next`'s designator and slot** for a local pointer `x` holding the
start of a live writable `TCNODE` block `b` (16 bytes, alignment 8). -/
theorem tcnLoc {heap : Bool} (hF : FrB heap L m₀ A S M)
    (hu : L.units[A.unit]? = some nauty) {x : String} {sx b : BlockId}
    (hx : look S x = some ⟨x, sx, .ptr, .ptr (.blk b 0 .whole)⟩) (hob : Spec.LiveAt M b 16 8) (hWr : Writable M b 16)
    {t0 dt t : QualType} (hlo : LayOK L A t0 .ptr) (l₁ l₂ l₃ l₄ : SrcPos) :
    locVal ⟨L, A⟩ M (tcnE x t0 dt t l₁ l₂ l₃ l₄) = some (.blk b 0 .whole) ∧
      volFree ⟨L, A⟩ (tcnE x t0 dt t l₁ l₂ l₃ l₄) = true ∧ SlotAt M b 0 8 8 := by
  have hsz : compSize (L.comps A.unit) 50 = some 16 := by unfold Linked.comps; rw [hu]; rfl
  have hmb : ∃ mb, memberOf (L.comps A.unit) 50 0 = some mb ∧ mb.offset = 0 := by
    unfold Linked.comps; rw [hu]; exact ⟨_, rfl, rfl⟩
  obtain ⟨mb, hmb, hmo⟩ := hmb
  have hpe := hF.ptrVal hx rfl rfl hlo (l₁ := l₁) (l₂ := l₂) (f₁ := false) (f₂ := false) (rp := []) (c := .rvalue)
    (t' := t0)
  obtain ⟨blk, hb, h1, h2, h3, -⟩ := id hob
  have hadd : (addPtr M (.blk b 0 .whole) 16).isSome := by simp [addPtr, hb, h1, h2]; omega
  have hl := locVal_memberDeref (t := t) (l := l₄) (dt := dt) (l₀ := l₃) (sb := false) hpe hmb hsz (by omega) hadd
  rw [hmo, Nat.zero_add] at hl
  refine ⟨hl, volFree_memberDerefVar _, ?_⟩
  exact slotAt_of_live (by decide) (VCG.LiveAt.mono hob (Nat.le_refl _) (by decide)) hWr (by decide)
    (by decide)

/-- **nauty.c:580, `tcnode_parent->next = tcnode_this;`** in `firstpathnode0`, into a `TCNODE`
block `bp` below the frame's entry memory's `next` (`tcnLoc`, `asgL_ptr`,
`reach_vcg_assignLtS`), given the pin's `StoreOK` for the pointer's fragments (`hst`). -/
theorem reach_580 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {sp st bp : BlockId} {q : Ptr}
    (hpar : look S "tcnode_parent" = some ⟨"tcnode_parent", sp, .ptr, .ptr (.blk bp 0 .whole)⟩)
    (hthis : look S "tcnode_this" = some ⟨"tcnode_this", st, .ptr, .ptr q⟩)
    (hob : Spec.LiveAt m₀ bp 16 8) (hWr : Writable m₀ bp 16) (hbn : bp < m₀.next) (hKb : ¬ K bp)
    (hst : StoreOK M bp (ptrFrags q))
    (p : Nat → SrcPos) (hI : I (.stmt (fp0.L580 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bp 0 (ptrFrags q)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (fp0.L580 p) k A stk M, log) := by
  unfold fp0.L580 at hI ⊢
  have heM : M.blocks bp = m₀.blocks bp := blocks_lt hF hbn
  obtain ⟨hl, hvf, hslot⟩ := tcnLoc hF hu hpar (liveB heM hob) (fun blk hb => hWr blk (heM ▸ hb))
    (t0 := fp0.ty0) (dt := fp0.ty1) (t := fp0.ty2) ⟨rfl, by rw [hT]; rfl⟩ (p 54) (p 55) (p 56) (p 57)
  exact reach_vcg_assignLtS hIK hF (asgL_ptr hl hvf rfl (by rw [hT]; rfl) hslot
    (hF.ptrVal hthis rfl rfl ⟨rfl, by rw [hT]; rfl⟩)) hbn hst hKb hK hI
    (fun M' hF' hK' hI' => h M' hF' (fun b hb => by simpa using hK' b hb) hI')

/-- **nauty.c:740, `tcnode_parent->next = tcnode_this;`** in `othernode0`, into a `TCNODE`
block `bp` below the frame's entry memory's `next` (`tcnLoc`, `asgL_ptr`,
`reach_vcg_assignLtS`), given the pin's `StoreOK` for the pointer's fragments (`hst`). -/
theorem reach_740 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {sp st bp : BlockId} {q : Ptr}
    (hpar : look S "tcnode_parent" = some ⟨"tcnode_parent", sp, .ptr, .ptr (.blk bp 0 .whole)⟩)
    (hthis : look S "tcnode_this" = some ⟨"tcnode_this", st, .ptr, .ptr q⟩)
    (hob : Spec.LiveAt m₀ bp 16 8) (hWr : Writable m₀ bp 16) (hbn : bp < m₀.next) (hKb : ¬ K bp)
    (hst : StoreOK M bp (ptrFrags q))
    (p : Nat → SrcPos) (hI : I (.stmt (on0.L740 p) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bp 0 (ptrFrags q)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (on0.L740 p) k A stk M, log) := by
  unfold on0.L740 at hI ⊢
  have heM : M.blocks bp = m₀.blocks bp := blocks_lt hF hbn
  obtain ⟨hl, hvf, hslot⟩ := tcnLoc hF hu hpar (liveB heM hob) (fun blk hb => hWr blk (heM ▸ hb))
    (t0 := on0.ty0) (dt := on0.ty1) (t := on0.ty2) ⟨rfl, by rw [hT]; rfl⟩ (p 54) (p 55) (p 56) (p 57)
  exact reach_vcg_assignLtS hIK hF (asgL_ptr hl hvf rfl (by rw [hT]; rfl) hslot
    (hF.ptrVal hthis rfl rfl ⟨rfl, by rw [hT]; rfl⟩)) hbn hst hKb hK hI
    (fun M' hF' hK' hI' => h M' hF' (fun b hb => by simpa using hK' b hb) hI')

/-- **nauty.c:581, `tcnode_this->next = NULL;`** in `firstpathnode0`, into a `TCNODE` block
`bt` of the environment's heap (`tcnLoc`, `asgL_ptr`, `pv_null`, `reach_vcg_assignHeap`):
a null pointer's fragments need no unshared block. -/
theorem reach_581 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {st bt : BlockId} (hthis : look S "tcnode_this" = some ⟨"tcnode_this", st, .ptr, .ptr (.blk bt 0 .whole)⟩)
    (hh : HeapBlock M bt) (hob : Spec.LiveAt M bt 16 8) (hWr : Writable M bt 16) (hKb : ¬ K bt)
    (p : Nat → SrcPos) (hI : I (.stmt (fp0.L581 p) k A stk M, log))
    (h : FrB heap L (setMem m₀ bt 0 (ptrFrags (.addr 0))) A S (setMem M bt 0 (ptrFrags (.addr 0))) →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk (setMem M bt 0 (ptrFrags (.addr 0))), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (setMem M bt 0 (ptrFrags (.addr 0))), log)) :
    Reach (openLTS L E) I W Q (.stmt (fp0.L581 p) k A stk M, log) := by
  unfold fp0.L581 at hI ⊢
  obtain ⟨hl, hvf, hslot⟩ := tcnLoc hF hu hthis hob hWr
    (t0 := fp0.ty0) (dt := fp0.ty1) (t := fp0.ty2) ⟨rfl, by rw [hT]; rfl⟩ (p 61) (p 62) (p 63) (p 64)
  have hr := VCG.pv_nullPtr (X := ⟨L, A⟩) (m := M) (ty := fp0.ty2) (cat := .rvalue) (loc := p 67) (cst := false)
    (fe := false) (rp := []) rfl (VCG.pv_null (ty := fp0.ty4) (cat := .rvalue) (loc := p 66) (cst := true) (fe := false)
      (rp := []) (e := .mk (.intConst 0) fp0.ty3 .rvalue (p 65)) rfl (by simp [pureVal]))
  exact reach_vcg_assignHeap hIK hF (asgL_ptr hl hvf rfl (by rw [hT]; rfl) hslot hr) hh
    (StoreOK.encode_ptr (encode_ptr _) (fun b₀ hb => by simp [Mem.PtrBlock] at hb)) hKb hK hI
    (fun h1 h2 h3 => h h1 (by simpa using h2) h3)

/-- **nauty.c:741, `tcnode_this->next = NULL;`** in `othernode0`, into a `TCNODE` block
`bt` of the environment's heap (`tcnLoc`, `asgL_ptr`, `pv_null`, `reach_vcg_assignHeap`):
a null pointer's fragments need no unshared block. -/
theorem reach_741 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {heap : Bool}
    (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hu : L.units[A.unit]? = some nauty)
    {st bt : BlockId} (hthis : look S "tcnode_this" = some ⟨"tcnode_this", st, .ptr, .ptr (.blk bt 0 .whole)⟩)
    (hh : HeapBlock M bt) (hob : Spec.LiveAt M bt 16 8) (hWr : Writable M bt 16) (hKb : ¬ K bt)
    (p : Nat → SrcPos) (hI : I (.stmt (on0.L741 p) k A stk M, log))
    (h : FrB heap L (setMem m₀ bt 0 (ptrFrags (.addr 0))) A S (setMem M bt 0 (ptrFrags (.addr 0))) →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk (setMem M bt 0 (ptrFrags (.addr 0))), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (setMem M bt 0 (ptrFrags (.addr 0))), log)) :
    Reach (openLTS L E) I W Q (.stmt (on0.L741 p) k A stk M, log) := by
  unfold on0.L741 at hI ⊢
  obtain ⟨hl, hvf, hslot⟩ := tcnLoc hF hu hthis hob hWr
    (t0 := on0.ty0) (dt := on0.ty1) (t := on0.ty2) ⟨rfl, by rw [hT]; rfl⟩ (p 61) (p 62) (p 63) (p 64)
  have hr := VCG.pv_nullPtr (X := ⟨L, A⟩) (m := M) (ty := on0.ty2) (cat := .rvalue) (loc := p 67) (cst := false)
    (fe := false) (rp := []) rfl (VCG.pv_null (ty := on0.ty4) (cat := .rvalue) (loc := p 66) (cst := true) (fe := false)
      (rp := []) (e := .mk (.intConst 0) on0.ty3 .rvalue (p 65)) rfl (by simp [pureVal]))
  exact reach_vcg_assignHeap hIK hF (asgL_ptr hl hvf rfl (by rw [hT]; rfl) hslot hr) hh
    (StoreOK.encode_ptr (encode_ptr _) (fun b₀ hb => by simp [Mem.PtrBlock] at hb)) hKb hK hI
    (fun h1 h2 h3 => h h1 (by simpa using h2) h3)

/-- info: 'LvccNautyProofs.C.SearchCalls.statsLoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms statsLoc
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_statsAsg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_statsAsg
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_statsInc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_statsInc
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_statsAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_statsAdd
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_470' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_470
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_471' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_471
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_492' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_492
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_472' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_472
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_473' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_473
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_474' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_474
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_475' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_475
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_476' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_476
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_516' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_516
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_517' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_517
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_588' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_588
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_754' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_754
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_614' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_614
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_806' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_806
/-- info: 'LvccNautyProofs.C.SearchCalls.tcnLoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tcnLoc
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_580' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_580
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_740' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_740
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_581' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_581
/-- info: 'LvccNautyProofs.C.SearchCalls.reach_741' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_741
end

end LvccNautyProofs.C.SearchCalls

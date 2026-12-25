/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.RecoverTail
import TrackerTheorems.VCG.Arrays

/-!
# `recover`'s `ptn` loop: the reads (nauty.c:1072-1073)

The loop's condition `i < n` is `cv_cmpStatic`'s. Its test `ptn[i] > level`
reads `ptn`'s cells through the pointer parameter, which may be ambiguous
(`PtrTo`); the VCG's heap rules evaluate such a condition in a view of the
memory where the pointer reads as the literal `.blk H.ptn 0 .whole`.
`pv_ptnGt` is the test's value in any memory where it does, so it serves
that view. The loop's cells are `cRecPrefix` (`Model/Search/Recover.lean`).
-/

namespace LvccNautyProofs.C.Recover
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs LvccNautyProofs.Spec LvccNautyProofs.C.Statics LvccNautyProofs.Search

theorem intsAt_of_cellsAt {m : Mem} {b : BlockId} {cs : List Int} (h : CellsAt m b 0 4 true cs) (hb : b < m.next) :
    VCG.IntsAt m b 0 4 true cs.length (fun j => cs[j]!) := by
  obtain ⟨⟨blk, h1, h2, h3, h4, -⟩, h5⟩ := h
  refine ⟨hb, ⟨blk, h1, h2, h3, by simpa using h4⟩, fun i hi => ?_⟩
  rw [getElem!_pos cs i hi]; simpa using h5 i hi

/-- A signed `int` comparison of two `int` operands of known values. -/
theorem pv_cmpInt {X : Ctx} {m : Mem} {o : CmpOp} {e₁ e₂ : Ast.Expr} {x y : Int} (h₁ : pureVal X m e₁ = some x)
    (h₂ : pureVal X m e₂ = some y) (ht₁ : e₁.ty = recB.ty0) (ht₂ : e₂.ty = recB.ty0) (l : SrcPos) :
    pureVal X m (.mk (.cmp o (.signed 32) e₁ e₂ false) recB.ty0 .rvalue l) = some (if cmpNum o x y then 1 else 0) := by
  simp only [pureVal, ht₁, ht₂, h₁, h₂]
  rfl

/-- The test of nauty.c:1073, `ptn[i] > level`. -/
noncomputable def ptnGt (p : Nat → SrcPos) : Ast.Expr :=
  match recB.L1073_2 p with | .ite c _ _ => c | _ => .mk (.intConst 0) recB.ty0 .rvalue (p 0)

theorem L1073_2_eq (p : Nat → SrcPos) : recB.L1073_2 p = .ite (ptnGt p) (recB.L1073 p) .null := rfl

/-- **`ptn[i] > level`** in any memory where `ptn` reads as a literal
pointer to the cells `cs` (memory-generic: the heap view of PR3d's rules
is one such memory). -/
theorem pv_ptnGt {L : Linked} (hT : L.target = Target.x86_64_linux) {A : Act} {m : Mem} {b : BlockId}
    {cs : List Int} {k : Nat} {level : Int} (p : Nat → SrcPos)
    (hp : ptrVal ⟨L, A⟩ m (.mk (.conv .lvalue (.mk (.var (.local "ptn")) recB.ty1 .lvalue (p 10)) false false [])
      recB.ty1 .rvalue (p 11)) = some (.blk b 0 .whole))
    (hA : CellsAt m b 0 4 true cs) (hb : b < m.next)
    (hi : pureVal ⟨L, A⟩ m (.mk (.conv .lvalue (.mk (.var (.local "i")) recB.ty0 .lvalue (p 12)) false false [])
      recB.ty0 .rvalue (p 13)) = some (k : Int)) (hk : k < cs.length)
    (hl : pureVal ⟨L, A⟩ m (.mk (.conv .lvalue (.mk (.var (.local "level")) recB.ty0 .lvalue (p 17)) false false [])
      recB.ty0 .rvalue (p 18)) = some level) :
    condVal ⟨L, A⟩ m (ptnGt p) =
      some (if cmpNum .gt cs[k]! level then 1 else 0) := by
  apply condVal_of_pureVal
  have h₁ := pv_ptrIdx (sb := true) (pt := recB.ty1) (cat := .rvalue) (l := p 14) (l' := p 15) (l'' := p 16)
    (f₁ := false) (f₂ := false) (rp := []) (ty := recB.ty0) (cat' := .rvalue) (t := recB.ty0)
    hp (intsAt_of_cellsAt hA hb) hi hk rfl (by rfl) (by rw [hT]; rfl)
  unfold ptnGt recB.L1073_2
  dsimp only
  exact pv_cmpInt h₁ hl rfl rfl _
end LvccNautyProofs.C.Recover

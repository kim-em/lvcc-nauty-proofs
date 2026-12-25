/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.RecoverTail
import TrackerTheorems.VCG.Arrays
import TrackerTheorems.VCG.HeapIte

/-!
# `recover`'s `ptn` loop: the reads (nauty.c:1072-1073)

The loop's condition `i < n` is `cv_cmpStatic`'s. Its test `ptn[i] > level`
reads `ptn`'s cells through the pointer parameter, which may be ambiguous
(`PtrTo`); the VCG's heap rules evaluate such a condition in a view of the
memory where the pointer reads as the literal `.blk H.ptn 0 .whole`.
`pv_ptnGt` is the test's value in any memory where it does, so it serves
that view; `reach_ptnTest` runs the test on the frame (`reach_vcg_iteTo`),
from the frame's own reads (`cellVal_to_hview`, `cellsAt_to_hview`,
`ptrCellAt_hview_lit`). The loop's cells are `cRecPrefix`
(`Model/Search/Recover.lean`).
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
is one such memory), as `pureVal`, which the heap tests take. -/
theorem pv_ptnGt {L : Linked} (hT : L.target = Target.x86_64_linux) {A : Act} {m : Mem} {b : BlockId}
    {cs : List Int} {k : Nat} {level : Int} (p : Nat → SrcPos)
    (hp : ptrVal ⟨L, A⟩ m (.mk (.conv .lvalue (.mk (.var (.local "ptn")) recB.ty1 .lvalue (p 10)) false false [])
      recB.ty1 .rvalue (p 11)) = some (.blk b 0 .whole))
    (hA : CellsAt m b 0 4 true cs) (hb : b < m.next)
    (hi : pureVal ⟨L, A⟩ m (.mk (.conv .lvalue (.mk (.var (.local "i")) recB.ty0 .lvalue (p 12)) false false [])
      recB.ty0 .rvalue (p 13)) = some (k : Int)) (hk : k < cs.length)
    (hl : pureVal ⟨L, A⟩ m (.mk (.conv .lvalue (.mk (.var (.local "level")) recB.ty0 .lvalue (p 17)) false false [])
      recB.ty0 .rvalue (p 18)) = some level) :
    pureVal ⟨L, A⟩ m (ptnGt p) = some (if cmpNum .gt cs[k]! level then 1 else 0) := by
  have h₁ := pv_ptrIdx (sb := true) (pt := recB.ty1) (cat := .rvalue) (l := p 14) (l' := p 15) (l'' := p 16)
    (f₁ := false) (f₂ := false) (rp := []) (ty := recB.ty0) (cat' := .rvalue) (t := recB.ty0)
    hp (intsAt_of_cellsAt hA hb) hi hk rfl (by rfl) (by rw [hT]; rfl)
  unfold ptnGt recB.L1073_2
  dsimp only
  exact pv_cmpInt h₁ hl rfl rfl _

/-- The test is in the heap rules' fragment (`HFrag`). -/
theorem hfrag_ptnGt (p : Nat → SrcPos) : HFrag (ptnGt p) := by
  unfold ptnGt recB.L1073_2
  repeat (first | constructor! | rfl | simp [HConv])

/-! ### The view of one pointer cell

The heap test reads `ptn` in the view `hview M [c]` of the frame's memory,
`c` being `ptn`'s slot holding the caller's pointer. The view changes only
that cell's bytes and the ambiguity choices, so the memory's integer reads
and the cells `ptn` points to read the same there. -/

theorem hview_next (m : Mem) (E : List HCell) : (hview m E).next = m.next := by
  unfold hview; rw [writeAll_eq]; obtain ⟨f, hf⟩ := commitAll_eq m E; rw [hf]

theorem cellOK_wblk {E : List HCell} {x : BlockId} {blk : Block} {n al : Nat} :
    CellOK (wblk E x blk) n al ↔ CellOK blk n al := by
  simp [CellOK, VerifiedCC.Logic.BlkAligned, wblk, blockVolFree, blockConstFree]

/-- **An offset-0 integer read is the same in the view.** -/
theorem cellVal_to_hview {m : Mem} {E : List HCell} (hE : ∀ c ∈ E, ptrCellAt m c.sb c.so 8 = some c.q)
    {x : BlockId} {n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : cellVal m x n s al = some v) : cellVal (hview m E) x n s al = some v := by
  have h' := cellValAt_to_hview hE (cellValAt_of_cellVal h)
  obtain ⟨blk, -, hb, hok, -⟩ := cellVal_some h
  unfold cellValAt at h'
  unfold cellVal
  rw [hview_blocks, hb] at h' ⊢
  dsimp only [Option.map] at h' ⊢
  have hr : ReadOK (wblk E x blk) 0 n al := by
    by_cases hr : ReadOK (wblk E x blk) 0 n al
    · exact hr
    · simp [hr] at h'
  have hok' : CellOK (wblk E x blk) n al := cellOK_wblk.mpr hok
  simp only [hr, hok', ↓reduceIte] at h' ⊢
  exact h'

theorem readVal_to_hview {m : Mem} {E : List HCell} (hE : ∀ c ∈ E, ptrCellAt m c.sb c.so 8 = some c.q)
    {X : Ctx} {r : VarRef} {t : QualType} {v : Int} (h : readVal X m r t = some v) :
    readVal X (hview m E) r t = some v := by
  unfold readVal at h ⊢
  split at h
  · rename_i hc
    simp only [hc, ↓reduceIte]
    split at h
    · exact cellVal_to_hview hE h
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem cellsAt_to_hview {m : Mem} {E : List HCell} (hE : ∀ c ∈ E, ptrCellAt m c.sb c.so 8 = some c.q)
    {b : BlockId} {off w : Nat} {sg : Bool} {cs : List Int} (h : CellsAt m b off w sg cs) :
    CellsAt (hview m E) b off w sg cs := by
  obtain ⟨⟨blk, h1, h2, h3, h4, h5⟩, h6⟩ := h
  refine ⟨⟨wblk E b blk, by rw [hview_blocks, h1]; rfl, h2, h3, h4, by simpa [Spec.BlkAligned, wblk] using h5⟩,
    fun i hi => cellValAt_to_hview hE (h6 i hi)⟩

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **The test `ptn[i] > level`** (nauty.c:1073) on the frame: `ptn`'s slot
`s` holds the caller's pointer `c.q` to `c.b` (`HCells`, possibly
ambiguous), whose cells are `cs`, and the `int` locals `i`, `level` read
`j < cs.length` and `level`. The heap test (`reach_vcg_iteTo`) runs the
branch the cell `cs[j]` picks, in a memory differing from `M` only in
ambiguity choices of `c.q`'s class. -/
theorem reach_ptnTest (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : Fr L m₀ A S M)
    (p : Nat → SrcPos) {s : Slot} (hl : look S "ptn" = some s) (hlo : LayOK L A recB.ty1 .ptr)
    {c : HCell} (hE : HCells M [c]) (hsb : c.sb = s.b) (hso : c.so = 0) (hoff : c.off = 0)
    {cs : List Int} (hA : CellsAt M c.b 0 4 true cs) (hb : c.b < M.next) {j : Nat} {level : Int}
    (hiv : pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local "i")) recB.ty0 .lvalue (p 12))
      false false []) recB.ty0 .rvalue (p 13)) = some (j : Int)) (hj : j < cs.length)
    (hlv : pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local "level")) recB.ty0 .lvalue (p 17))
      false false []) recB.ty0 .rvalue (p 18)) = some level)
    (hI : I (.stmt (recB.L1073_2 p) k A stk M, log))
    (h : ∀ m₀' M', Fr L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f }) → ChoicesFromL M M' [c] → HCells M' [c] →
      I (.stmt (if cs[j]! > level then recB.L1073 p else .null) k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt (if cs[j]! > level then recB.L1073 p else .null) k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (recB.L1073_2 p) k A stk M, log) := by
  have hq : ∀ d ∈ [c], ptrCellAt M d.sb d.so 8 = some d.q := fun d hd => (hE d hd).1
  have hD : HDisj [c] := by
    intro d hd e he _ _ _
    simp only [List.mem_singleton] at hd he; subst hd; subst he; exact ⟨rfl, rfl⟩
  have hlit := ptrCellAt_hview_lit hD (List.mem_singleton_self c) (hq c (List.mem_singleton_self c))
  rw [hsb, hso] at hlit
  have hpv := Fr.ptrVal_at (V := hview M [c]) (l₁ := p 10) (l₂ := p 11) (f₁ := false) (f₂ := false) (rp := [])
    (c := .rvalue) (t' := recB.ty1) hF hl hlo hlit
  simp only [HCell.lit, hoff] at hpv
  have hb' : c.b < (hview M [c]).next := by rw [hview_next]; exact hb
  have hv := pv_ptnGt hT p hpv (cellsAt_to_hview hq hA) hb' (readVal_to_hview hq hiv) hj
    (readVal_to_hview hq hlv)
  rw [L1073_2_eq] at hI ⊢
  refine reach_vcg_iteTo hIK hF hE (hfrag_ptnGt p) hv hI ?_
  intro m₀' M' hF' h1 h2 h3 h4 h5 h6 h7 hI'
  have he : ((if cmpNum .gt cs[j]! level = true then (1 : Int) else 0) ≠ 0) = (cs[j]! > level) := by
    simp [cmpNum]
  simp only [he] at hI' ⊢
  exact h m₀' M' hF' h1 h2 h3 h4 h5 h6 h7 hI'
end
end LvccNautyProofs.C.Recover

/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.RecoverTail

/-!
# `firstterminal`'s static-only segments

`firstterminal` (nauty.c:867-888) interleaves stores to `int` statics with
stores into the heap. The heap stores wait on the shared-heap store rule, and
the chained stores at 872 and 880 (`a = b = c = level;`) wait on a VCG rule
for nested assignment. This file has the segments the existing rules cover,
each a Reach lemma on the frame ending in `AttrsFrame`, in `recTail`'s style
(`LvccNautyProofs.C.RecoverTail`), so the other pieces can slot in between:

* `reach_ifStatic1`: `if (s) T` for an `int` static holding 1 (`getcanon`,
  878), its then-branch left to the caller;
* `ftZeros`: 881-882, `comp_canon = 0; samerows = 0;`.
-/

namespace LvccNautyProofs.C.Statics
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs LvccNautyProofs.Spec

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`if (s) t else e`** for an `int` static `s` (of any typedef name, as
`boolean`) holding 1: the then-branch runs, on the entry memory with the
condition's observations added (same blocks). -/
theorem reach_ifStatic1 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) {heap : Bool}
    (hF : FrB heap L m₀ A S M)
    {s : String} {b : BlockId} {P : Ast.Program} (hu : L.units[A.unit]? = some P) (hs : SOK L A P m₀ s b)
    (hi : IntAt m₀ b 0 1) (hK : ∀ b, K b → b < m₀.next) {t : QualType} {nm : Option String}
    (ht : t = .mk (.int .int) {} nm) {l₁ l₂ : SrcPos} {th el : Stmt}
    (hI : I (.stmt (.ite (.mk (.conv .lvalue (.mk (.var (.global s none)) t .lvalue l₁) false false []) t .rvalue l₂)
      th el) k A stk M, log))
    (h : ∀ m₁ M', FrB heap L m₁ A S M' → (∀ b', K b' → b' < m₁.next) → m₁.next = m₀.next → m₁.blocks = m₀.blocks →
      AttrsFrame m₀ m₁ → I (.stmt th k A stk M', log) → Reach (openLTS L E) I W Q (.stmt th k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (.mk (.conv .lvalue (.mk (.var (.global s none)) t .lvalue l₁) false false [])
      t .rvalue l₂) th el) k A stk M, log) := by
  refine reach_vcg_iteC hIK hF (x := 1) (condVal_of_pureVal (pv_sok hT hF hu hs hi ht)) hK hI ?_ ?_
  · intro cs M' hF' _ hK' _ hI'
    exact h _ M' hF' hK' rfl rfl (attrsFrame_addCons m₀ cs) hI'
  · intro _ _ _ _ _ hx _
    exact absurd hx (by decide)

/-- **Two stores of constants into two distinct `int` statics**, as
`s₁ = c₁; s₂ = c₂;` (881-882, `comp_canon = 0; samerows = 0;`). -/
theorem reach_twoConsts (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : Fr L m₀ A S M)
    {s₁ s₂ : String} {b₁ b₂ : BlockId} {P : Ast.Program} (hu : L.units[A.unit]? = some P)
    (hs₁ : SOK L A P m₀ s₁ b₁) (hs₂ : SOK L A P m₀ s₂ b₂) (hne : b₁ ≠ b₂) {w₁ w₂ : Int}
    (hi₁ : IntAt m₀ b₁ 0 w₁) (hi₂ : IntAt m₀ b₂ 0 w₂) (hK₁ : ¬ K b₁) (hK₂ : ¬ K b₂) (hK : ∀ b, K b → b < m₀.next)
    {c₁ c₂ : Int} (hc₁ : -2 ^ 31 ≤ c₁ ∧ c₁ < 2 ^ 31) (hc₂ : -2 ^ 31 ≤ c₂ ∧ c₂ < 2 ^ 31)
    {t : QualType} (ht : t = .mk (.int .int) {} none) {l₁ l₂ l₃ l₄ l₅ l₆ : SrcPos} {rest : List Stmt}
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.global s₁ none)) t .lvalue l₁) (.mk (.intConst c₁) t .rvalue l₂))
      t .rvalue l₃)) (.seq (.expr (.mk (.assign (.mk (.var (.global s₂ none)) t .lvalue l₄)
        (.mk (.intConst c₂) t .rvalue l₅)) t .rvalue l₆) :: rest) k) A stk M, log))
    (h : ∀ m₁ M', Fr L m₁ A S M' → (∀ b', K b' → b' < m₁.next) → m₁.next = m₀.next → IntAt m₁ b₁ 0 c₁ →
      IntAt m₁ b₂ 0 c₂ → (∀ b', b' ≠ b₁ → b' ≠ b₂ → m₁.blocks b' = m₀.blocks b') → AttrsFrame m₀ m₁ →
      I (.stmt .null (.seq rest k) A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null (.seq rest k) A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var (.global s₁ none)) t .lvalue l₁) (.mk (.intConst c₁) t .rvalue l₂))
        t .rvalue l₃)) (.seq (.expr (.mk (.assign (.mk (.var (.global s₂ none)) t .lvalue l₄)
          (.mk (.intConst c₂) t .rvalue l₅)) t .rvalue l₆) :: rest) k) A stk M, log) := by
  refine reach_sok_store hIK hT hF hu hs₁ hi₁ hK₁ hK (v := c₁) (by simp [pureVal]) hc₁.1 hc₁.2 ht hI ?_
  intro m₁ M₁ hF₁ hKm₁ hn₁ hw₁ hb₁ hA₁ _ hI₁
  refine reach_nullSeq hIK hI₁ fun hI₁ => ?_
  refine reach_sok_store hIK hT hF₁ hu (hs₂.of hA₁ hn₁) (intAt_blocks (hb₁ _ hne.symm) hi₂) hK₂ hKm₁ (v := c₂)
    (by simp [pureVal]) hc₂.1 hc₂.2 ht hI₁ ?_
  intro m₂ M₂ hF₂ hKm₂ hn₂ hw₂ hb₂ hA₂ _ hI₂
  exact h m₂ M₂ hF₂ hKm₂ (hn₂.trans hn₁) (intAt_blocks (m := m₁) (hb₂ _ hne) hw₁) hw₂
    (fun b' h1 h2 => (hb₂ b' h2).trans (hb₁ b' h1)) (AttrsFrame.trans hA₁ hA₂) hI₂
end

end LvccNautyProofs.C.Statics

namespace LvccNautyProofs.C.FT
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs LvccNautyProofs.Spec LvccNautyProofs.C.Statics

c_body ftB := (fb uNauty "firstterminal").body

set_option maxRecDepth 100000 in
/-- **nauty.c:881-882** in `firstterminal`'s `getcanon` block:
`comp_canon = 0; samerows = 0;`, then the block's heap part. -/
theorem ftZeros {L : Linked} {E : EnvSpec} (hT : L.target = Target.x86_64_linux)
    {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : VCG.IKeep I K)
    {m₀ M : Mem} {A : Act} {S : List Scope} {log : List Event} {stk : List Frame} {kk : Cont}
    (hK : ∀ b, K b → b < m₀.next) (hF : Fr L m₀ A S M) (p : Nat → SrcPos) {P : Ast.Program}
    (hu : L.units[A.unit]? = some P) {b₁ b₂ : BlockId} (hne : b₁ ≠ b₂)
    (hs₁ : SOK L A P m₀ "comp_canon" b₁) (hs₂ : SOK L A P m₀ "samerows" b₂) {w₁ w₂ : Int}
    (hi₁ : IntAt m₀ b₁ 0 w₁) (hi₂ : IntAt m₀ b₂ 0 w₂) (hK₁ : ¬ K b₁) (hK₂ : ¬ K b₂)
    (hI : I (.stmt (ftB.L881 p) (.seq [ftB.L882 p, ftB.L883_4 p, ftB.L884_4 p, ftB.L885 p, ftB.L886 p] kk) A stk M, log))
    (h : ∀ m₁ M', Fr L m₁ A S M' → (∀ b', K b' → b' < m₁.next) → m₁.next = m₀.next → IntAt m₁ b₁ 0 0 →
      IntAt m₁ b₂ 0 0 → (∀ b', b' ≠ b₁ → b' ≠ b₂ → m₁.blocks b' = m₀.blocks b') → AttrsFrame m₀ m₁ →
      I (.stmt .null (.seq [ftB.L883_4 p, ftB.L884_4 p, ftB.L885 p, ftB.L886 p] kk) A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null (.seq [ftB.L883_4 p, ftB.L884_4 p, ftB.L885 p, ftB.L886 p] kk) A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (ftB.L881 p) (.seq [ftB.L882 p, ftB.L883_4 p, ftB.L884_4 p, ftB.L885 p, ftB.L886 p] kk) A stk M, log) := by
  unfold ftB.L881 ftB.L882 at *
  exact reach_twoConsts hIK hT hF hu hs₁ hs₂ hne hi₁ hi₂ hK₁ hK₂ hK (by decide) (by decide) rfl hI h

end LvccNautyProofs.C.FT

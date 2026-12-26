/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Top.StartFrame
import TrackerTheorems.Logic.Putchar
import VerifiedCC.C.RevealSharedFacts

/-!
# A call of `getchar` or `malloc` keeps the startup blocks (WP5, O1's call half)

The VCG's call rules (`reach_initCallG`, `reach_asgCallGStmt`) take an
internal callee's `OpenSpec`; at this pin the only rule for a call of the
environment is `reach_putchar` (`TrackerTheorems/Logic/PutcharCall`), built
from `callStep_external` (the call), `step_putcharWait` (the wait) and
`ofAbiRet_int` (the result). A rule for `getchar` or `malloc` takes the
same three steps, and this module gives the memory across them:

* the call (`CallStep.external`, with integer arguments and `EnvClosed`,
  `callStep_external`): `m.RevealShared m₃`, then `recordExt` and
  `pushView`. `RevealShared` moves one attribute only: the address
  (`Block.addr`) of a block with none that a shared byte's pointer
  fragment points into (`Mem.Reveal.fresh`, `Mem.RevealDead.fresh`); no
  sharing and no exposure (`revealShared_addrOnly`). With
  `SharedResolved` nothing moves (`RevealShared.eq_of_resolved`);
* the environment's operations (`env_keeps`): every block below `next`;
* the result (`OfAbi`): no block (`ofAbi_blocks`), and `popView`.

`extCall_keeps`: from the memory before the call to the one after the
return, `next` does not go down and every block below `next` is kept, or
gains an address it lacked. `extCall_keeps_resolved`: kept, with
`SharedResolved`.
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **`m'` is `m` but for addresses revealed**: the same `next`, and each
block as in `m` or, where it had no address, with one. -/
def AddrOnly (m m' : Mem) : Prop :=
  m'.next = m.next ∧ ∀ b, m'.blocks b = m.blocks b ∨
    ∃ blk ad, m.blocks b = some blk ∧ blk.addr = none ∧ m'.blocks b = some { blk with addr := some ad }

theorem AddrOnly.refl (m : Mem) : AddrOnly m m := ⟨rfl, fun _ => .inl rfl⟩

theorem AddrOnly.trans {m m₁ m₂ : Mem} (h₁ : AddrOnly m m₁) (h₂ : AddrOnly m₁ m₂) : AddrOnly m m₂ := by
  refine ⟨h₂.1.trans h₁.1, fun b => ?_⟩
  rcases h₂.2 b with e₂ | ⟨blk₁, ad₁, hb₁, ha₁, e₂⟩
  · rw [e₂]; exact h₁.2 b
  · rcases h₁.2 b with e₁ | ⟨blk, ad, hb, -, e₁⟩
    · rw [e₁] at hb₁; exact .inr ⟨blk₁, ad₁, hb₁, ha₁, e₂⟩
    · rw [e₁] at hb₁; cases hb₁; simp at ha₁

theorem AddrOnly.update {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (ha : blk.addr = none)
    (ad : Nat) : AddrOnly m (m.update b { blk with addr := some ad }) := by
  refine ⟨rfl, fun b' => ?_⟩
  by_cases h : b' = b
  · subst h; exact .inr ⟨blk, ad, hb, ha, by simp [Mem.update]⟩
  · exact .inl (by simp [Mem.update, h])

/-- **The resolution of the shared bytes' fragments reveals addresses
only** (`Mem.Reveal`, `Mem.RevealDead`). -/
theorem revealShared_addrOnly {m m' : Mem} (h : m.RevealShared m') : AddrOnly m m' := by
  induction h with
  | done => exact AddrOnly.refl _
  | @step m₀ _ _ p _ hd _ ih =>
    refine AddrOnly.trans ?_ ih
    generalize m₀.norm p = q at hd
    cases hd with
    | known => exact AddrOnly.refl _
    | fresh hb _ ha _ => exact AddrOnly.update hb ha _
    | none => exact AddrOnly.refl _
    | other => exact AddrOnly.refl _
  | live _ _ hr _ ih =>
    refine AddrOnly.trans ?_ ih
    cases hr with
    | known => exact AddrOnly.refl _
    | fresh hb _ ha _ => exact AddrOnly.update hb ha _

/-- **A value from the environment changes no block** (`OfAbi`: the
memory, or it with the next ambiguity tag, `Mem.bumpAmb`). -/
theorem ofAbi_blocks {T : Target} {cs : Array Composite} {es : Array EnumInfo} {m m' : Mem} {t : CType}
    {a : AbiVal} {v : Val} (h : OfAbi T cs es m t a m' v) : m'.blocks = m.blocks ∧ m'.next = m.next := by
  induction h with
  | enum _ _ _ ih => exact ih
  | _ => exact ⟨rfl, rfl⟩

/-- **The result of an external call** returned in a register changes no
block (`ExtRetVal` outside `retInMem`: `OfAbiRet`). -/
theorem extRetVal_blocks {L : Linked} {m₁ m₂ : Mem} {a : Act} {rt : QualType} {r : Option AbiVal} {v : Val}
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = false)
    (hof : ExtRetVal L m₁ a rt r m₂ v) : m₂.blocks = m₁.blocks ∧ m₂.next = m₁.next := by
  unfold ExtRetVal at hof
  rw [hrm] at hof
  simp only [Bool.false_eq_true, ↓reduceIte] at hof
  generalize rt.ty.nonAtomic = t at hof
  cases hof with
  | void => exact ⟨rfl, rfl⟩
  | val h => exact ofAbi_blocks h

/-- **A call of `getchar` or `malloc`, from the call to the return**: the
call's memory `m`, after `CallStep.external` (`m.RevealShared m₃`, then the
record and `pushView`), an allowed return's operations (`EnvOps`) and its
result (`ExtRetVal`, not in memory), then `popView`. `next` does not go
down, and every block below `m.next` is kept or gains an address it
lacked. -/
theorem extCall_keeps {L : Linked} {c : Contract} (hc : c = Libc.malloc ∨ ∃ inp, c = Libc.getcharFrom inp)
    {m m₃ m₁ m₂ : Mem} (hrs : m.RevealShared m₃) {sym : String} {h : Nat} {x : ExtCall}
    {std : Std} {log : List Event} {args : List AbiVal} {hist : List Event} {V₀ V : SharedView}
    {r : Option AbiVal} {ops : List EnvOp} (hal : c.allowed std log args hist V₀ V (.extRet r ops))
    {A : Nat → Prop} (he : ((m₃.recordExt sym h x).pushView).EnvOps A ops m₁)
    {a : Act} {rt : QualType} {v : Val}
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = false)
    (hof : ExtRetVal L m₁ a rt r m₂ v) :
    m.next ≤ m₂.popView.next ∧ ∀ b, b < m.next → m₂.popView.blocks b = m.blocks b ∨
      ∃ blk ad, m.blocks b = some blk ∧ blk.addr = none ∧ m₂.popView.blocks b = some { blk with addr := some ad } := by
  obtain ⟨hn₃, hb₃⟩ := revealShared_addrOnly hrs
  obtain ⟨hn₁, hb₁⟩ := env_keeps hc hal he
  have h₂ := extRetVal_blocks hrm hof
  have hp : ((m₃.recordExt sym h x).pushView).next = m.next := hn₃
  have hpb : ∀ b, ((m₃.recordExt sym h x).pushView).blocks b = m₃.blocks b := fun _ => rfl
  refine ⟨?_, fun b hb => ?_⟩
  · show m.next ≤ m₂.next
    rw [h₂.2]; exact hp ▸ hn₁
  · show m₂.blocks b = _ ∨ ∃ blk ad, _ ∧ _ ∧ m₂.blocks b = _
    rw [h₂.1, hb₁ b (hp ▸ hb), hpb]
    exact hb₃ b

/-- **With the shared bytes' fragments resolved** (`SharedResolved`, as
`reach_putchar` asks), every block below `m.next` is kept. -/
theorem extCall_keeps_resolved {L : Linked} {c : Contract} (hc : c = Libc.malloc ∨ ∃ inp, c = Libc.getcharFrom inp)
    {m m₃ m₁ m₂ : Mem} (hrs : m.RevealShared m₃) (hres : m.SharedResolved) {sym : String} {h : Nat} {x : ExtCall}
    {std : Std} {log : List Event} {args : List AbiVal} {hist : List Event} {V₀ V : SharedView}
    {r : Option AbiVal} {ops : List EnvOp} (hal : c.allowed std log args hist V₀ V (.extRet r ops))
    {A : Nat → Prop} (he : ((m₃.recordExt sym h x).pushView).EnvOps A ops m₁)
    {a : Act} {rt : QualType} {v : Val}
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = false)
    (hof : ExtRetVal L m₁ a rt r m₂ v) :
    m.next ≤ m₂.popView.next ∧ ∀ b, b < m.next → m₂.popView.blocks b = m.blocks b := by
  have e := hrs.eq_of_resolved hres
  subst e
  obtain ⟨hn₁, hb₁⟩ := env_keeps hc hal he
  have h₂ := extRetVal_blocks hrm hof
  refine ⟨?_, fun b hb => ?_⟩
  · show m₃.next ≤ m₂.next
    rw [h₂.2]; exact hn₁
  · show m₂.blocks b = _
    rw [h₂.1, hb₁ b hb]; rfl

/-- info: 'LvccNautyProofs.Top.extCall_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms extCall_keeps

/-- info: 'LvccNautyProofs.Top.extCall_keeps_resolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms extCall_keeps_resolved

end LvccNautyProofs.Top

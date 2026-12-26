/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Top.MainPrefix

/-!
# No live block of size zero, at startup and along `main`'s prefix (WP5)

`NoEmptyLive M`: every live block of `M` has positive size (C17 6.2.6.1p2:
an object is one or more bytes). The form is the one proposed for
`densenauty`'s entry (pending the coordinator's confirmation). It does not
mention `Block.isObject`: a function's block has size 1, too.

* `noEmptyLive_init`: at a startup memory of nauty's link, from
  `startBlocks_pos` (every startup block has positive size: a function's
  block has size 1, `InitBlock.fnUnit` and `fnEnv`; no global of the six
  units has size 0 and every string literal has a code unit, `sizes_ok`,
  checked by the kernel on the units; an object of the environment has
  positive size, `InitBlock.objEnv` and `EnvStatic`).
* Along `main`'s prefix (`MainPrefix`): `NoEmptyLive.alloc` for a local of
  positive size (every local and parameter of canonio's functions has a
  complete type of positive size, `canonioLocals_ok`, checked by the kernel),
  `NoEmptyLive.setMem` and `NoEmptyLive.store` (a write keeps every size),
  `NoEmptyLive.observed` and `NoEmptyLive.of_blocks` (no block changes),
  `NoEmptyLive.free`, and `NoEmptyLive.extCall` for `getchar` and `malloc`
  (the resolution of shared fragments reveals addresses only,
  `revealShared_addrOnly`; the environment's operations are inputs and
  allocations, and `EnvOp.alloc` allocates a positive size; the return
  value changes no block, `extRetVal_blocks`).
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.NautyCanonIO LvccNautyProofs.Spec

/-- **No live block of size zero.** -/
def NoEmptyLive (M : Mem) : Prop := ∀ b blk, M.blocks b = some blk → blk.alive = true → 0 < blk.size

/-! ## At startup -/

/-- **At a startup memory of nauty's link**, no live block has size 0: every
startup block has positive size (`startBlocks_pos`). -/
theorem noEmptyLive_init {L : Linked} (S : NautyLink L) (hU : L.units = General.units) {m₀ : Mem}
    (hm : InitMem L m₀) : NoEmptyLive m₀ :=
  fun b blk hb _ => startBlocks_pos S hU hm b blk hb

/-! ## canonio's locals -/

/-- Every automatic object of canonio's functions (`main`'s and
`getbyte`'s locals and parameters) has a complete type of positive size. -/
def canonioLocalsB : Bool :=
  canonio.functions.toList.all fun f => match f.body with
    | some bd => (bd.locals.toList ++ bd.params.toList.map (·.var)).all fun lv =>
        match objSize .x86_64_linux canonio.composites canonio.enums lv.type.ty with
        | some n => decide (0 < n)
        | none => false
    | none => true

theorem canonioLocals_ok : canonioLocalsB = true := by decide +kernel

/-! ## Along `main`'s prefix -/

section
variable {M : Mem}

theorem NoEmptyLive.of_blocks {M' : Mem} (h : NoEmptyLive M) (e : M'.blocks = M.blocks) : NoEmptyLive M' :=
  fun b blk hb => h b blk (e ▸ hb)

theorem NoEmptyLive.update (h : NoEmptyLive M) {b : BlockId} {blk : Block}
    (hblk : blk.alive = true → 0 < blk.size) : NoEmptyLive (M.update b blk) := by
  intro b' blk' hb'
  by_cases e : b' = b
  · simp only [Mem.update, e, ite_true, Option.some.injEq] at hb'
    subst hb'
    exact hblk
  · simp only [Mem.update, e, ite_false] at hb'
    exact h b' blk' hb'

/-- **A local's block** of positive size (`Mem.alloc`). -/
theorem NoEmptyLive.alloc (h : NoEmptyLive M) {size align : Nat} {ty : DeclTy} {kd : BlockKind} {o : Owner}
    {rl : Bool} (hs : 0 < size) : NoEmptyLive (M.alloc size align ty kd o rl).1 :=
  NoEmptyLive.of_blocks (M := M.update M.next _) (h.update fun _ => hs) rfl

/-- **A write of bytes** (`setMem`) keeps every size. -/
theorem NoEmptyLive.setMem (h : NoEmptyLive M) (b : BlockId) (off : Nat) (bs : List AByte) :
    NoEmptyLive (VerifiedCC.Logic.setMem M b off bs) := by
  unfold VerifiedCC.Logic.setMem
  split
  · next blk hb => exact h.update fun ha => h b blk hb ha
  · exact h

/-- **An integer store** (`storeMem`). -/
theorem NoEmptyLive.store (h : NoEmptyLive M) (b : BlockId) (n : Nat) (z : Int) :
    NoEmptyLive (storeMem M b n z) := by
  rw [storeMem_eq_setMem]; exact h.setMem b 0 _

/-- **A test's observations** (`Observed`: constraints added). -/
theorem NoEmptyLive.observed {M' : Mem} (h : NoEmptyLive M) (ho : Observed M M') : NoEmptyLive M' := by
  obtain ⟨cs, rfl, -⟩ := ho
  exact h

/-- **The end of a block's lifetime** (`Mem.free`). -/
theorem NoEmptyLive.free (h : NoEmptyLive M) (b : BlockId) (blk : Block) : NoEmptyLive (M.free b blk) :=
  NoEmptyLive.of_blocks (M := M.update b _) (h.update fun ha => by cases ha) rfl

/-- **Addresses revealed** keep every size and liveness. -/
theorem NoEmptyLive.addrOnly {M' : Mem} (h : NoEmptyLive M) (ha : AddrOnly M M') : NoEmptyLive M' := by
  intro b blk hb
  rcases ha.2 b with e | ⟨blk₀, ad, hb₀, -, e⟩
  · exact h b blk (e ▸ hb)
  · rw [e] at hb
    cases hb
    exact h b blk₀ hb₀

/-- **The environment's inputs and allocations** (`EnvOp.alloc` allocates
a positive size). -/
theorem NoEmptyLive.envOps {A : Nat → Prop} {m m' : Mem} {ops : List EnvOp} (he : m.EnvOps A ops m')
    (hops : ∀ op ∈ ops, InputOrAlloc op) (h : NoEmptyLive m) : NoEmptyLive m' := by
  induction he with
  | nil => exact h
  | read => obtain ⟨_, _, h⟩ | ⟨_, _, h⟩ := hops _ List.mem_cons_self <;> cases h
  | write => obtain ⟨_, _, h⟩ | ⟨_, _, h⟩ := hops _ List.mem_cons_self <;> cases h
  | @alloc m₀ _ a n ops blk hn _ hb _ _ _ ih =>
    refine ih (fun op hop => hops op (List.mem_cons_of_mem _ hop)) (NoEmptyLive.update (h.alloc hn) fun _ => ?_)
    simp only [Mem.alloc, Mem.update, ite_true, Option.some.injEq] at hb
    subst hb
    exact hn
  | free => obtain ⟨_, _, h⟩ | ⟨_, _, h⟩ := hops _ List.mem_cons_self <;> cases h
  | output => obtain ⟨_, _, h⟩ | ⟨_, _, h⟩ := hops _ List.mem_cons_self <;> cases h
  | input _ ih => exact ih (fun op hop => hops op (List.mem_cons_of_mem _ hop)) h
  | loaderWrite => obtain ⟨_, _, h⟩ | ⟨_, _, h⟩ := hops _ List.mem_cons_self <;> cases h
  | handoff => obtain ⟨_, _, h⟩ | ⟨_, _, h⟩ := hops _ List.mem_cons_self <;> cases h

/-- **A call of `getchar` or `malloc`** (`CallStep.external`, the
environment's return, `popView`), as `PrefixOK.extCall`. -/
theorem NoEmptyLive.extCall {L : Linked} (h : NoEmptyLive M) {c : Contract}
    (hc : c = Libc.malloc ∨ ∃ inp, c = Libc.getcharFrom inp)
    {m₃ m₁ m₂ : Mem} (hrs : M.RevealShared m₃) {sym : String} {hh : Nat} {x : ExtCall}
    {std : Std} {log : List Event} {args : List AbiVal} {hist : List Event} {V₀ V : SharedView}
    {r : Option AbiVal} {ops : List EnvOp} (hal : c.allowed std log args hist V₀ V (.extRet r ops))
    {A : Nat → Prop} (he : ((m₃.recordExt sym hh x).pushView).EnvOps A ops m₁)
    {a : Act} {rt : QualType} {v : Val}
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = false)
    (hof : ExtRetVal L m₁ a rt r m₂ v) : NoEmptyLive m₂.popView := by
  have h₃ : NoEmptyLive ((m₃.recordExt sym hh x).pushView) :=
    NoEmptyLive.of_blocks (M := m₃) (h.addrOnly (revealShared_addrOnly hrs)) rfl
  have hx : ∃ r' ops', Event.extRet r ops = .extRet r' ops' ∧ ∀ op ∈ ops', InputOrAlloc op := by
    rcases hc with rfl | ⟨inp, rfl⟩
    · exact malloc_allowed hal
    · exact getchar_allowed hal
  obtain ⟨r', ops', hev, hops⟩ := hx
  cases hev
  have h₁ := h₃.envOps he hops
  exact NoEmptyLive.of_blocks (M := m₁) h₁ (extRetVal_blocks hrm hof).1

end

/-- info: 'LvccNautyProofs.Top.noEmptyLive_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms noEmptyLive_init

/-- info: 'LvccNautyProofs.Top.NoEmptyLive.extCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NoEmptyLive.extCall

end LvccNautyProofs.Top

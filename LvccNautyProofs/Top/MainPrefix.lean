/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Top.StartClosed

/-!
# `main`'s prefix, from startup to the `densenauty` call (WP5, O1)

`PrefixOK S m₀ M Bs`: the memory `M` reached from the startup memory
`m₀` by `main`'s prefix (canonio.c:58-79), as the facts the
`densenauty` call needs of it: `M` is `m₀` outside `Bs`, every block of
`Bs` is canonio's `options` or born after startup, `next` has not gone
down, `M` is `MemOK` (the VCG's invariant), and `options` is writable.

`PrefixOK.start` holds at the placed startup memory (`memOK_start`). Each
kind of step of the prefix keeps it, and each missing rule of `main`'s
body has to reduce its step to one of these:

* `PrefixOK.extCall`: a call of `getchar` or `malloc` (canonio.c:41, 65-69;
  the `Reach` rules for them, `getbyte`'s and `main`'s, are to be written:
  `extCall_keeps_resolved`, `memOK_extCall`).
* `PrefixOK.alloc`: a local's block (`main`'s `stats`, `b`, `v`, `n`, `m`,
  `i`, `k`, `g`, `h`, `lab`, `ptn`, `orbits`; `getbyte`'s `c`).
* `PrefixOK.store`: a store to an unshared block born after startup
  (`main`'s locals, `getbyte`'s `*b = c` into `main`'s `b`, `g[i] = v`
  into `malloc`'s block) or to `options` (`options.getcanon = TRUE`,
  canonio.c:79).
* `PrefixOK.same`: a step that changes no block (a test, as canonio.c:70's
  `if (!g || …)`, whose observations add constraints only, `addCons`).

`densenauty_startPre`: at the call, the `densenauty` precondition's
startup parts: `AllTables`, `StartStatics`, `MemOK`, `Writes` of
`options`, and `options` apart from every kept block.
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.NautyCanonIO LvccNautyProofs.Spec LvccNautyProofs.C

variable {L : Linked} (S : NautyLink L)

/-- canonio's `options` block. -/
abbrev optsBlk : BlockId := S.blk uCanonio optsSym

/-- **The memory of `main`'s prefix** (module documentation). -/
structure PrefixOK (m₀ M : Mem) (Bs : List BlockId) : Prop where
  frame : BlocksFrame m₀ M Bs
  fresh : ∀ b ∈ Bs, b = optsBlk S ∨ m₀.next ≤ b
  next : m₀.next ≤ M.next
  ok : MemOK M
  opts : WritableAt M (optsBlk S)

omit S in
theorem optionsWritable_ok : writableB optionsPairs = true := by decide +kernel

/-- canonio's `options` is writable at startup (`writable_pairs`). -/
theorem opts_writable_start (hU : L.units = General.units) {m : Mem} (hm : InitMem L m) :
    WritableAt m (optsBlk S) :=
  writable_pairs S hU hm optionsDef_ok optionsWritable_ok _ (List.mem_singleton_self _)

section
variable {S} {m₀ : Mem}

/-- **At the placed startup memory.** -/
theorem PrefixOK.start (hU : L.units = General.units) (hm : InitMem L m₀) (hL : L.loaderObjs = [])
    {cs : List PlaceCon}
    (hcs : ∀ c ∈ cs, PtrBelow (L.syms.length + L.strs.length) c.p ∧ PtrBelow (L.syms.length + L.strs.length) c.q)
    (hpl : ∃ pl, Consistent { m₀ with constraints := cs } pl) :
    PrefixOK S m₀ { m₀ with constraints := cs } [] :=
  ⟨fun _ _ => rfl, (fun _ h => by cases h), Nat.le_refl _, memOK_start hU hm hL hcs hpl,
    fun blk hg => opts_writable_start S hU hm blk hg⟩

/-- **A step of the prefix** that keeps every block below `M.next` but
those of `W`, each `options` or born after startup, keeps `MemOK` and
`options`'s writability, and does not lower `next`. The blocks it creates
join the frame. -/
theorem PrefixOK.step (hm : InitMem L m₀) {M M' : Mem} {Bs W : List BlockId} (h : PrefixOK S m₀ M Bs)
    (hok : MemOK M') (hn : M.next ≤ M'.next) (hk : ∀ b, b < M.next → b ∉ W → M'.blocks b = M.blocks b)
    (hW : ∀ b ∈ W, b = optsBlk S ∨ m₀.next ≤ b) (hopts : WritableAt M' (optsBlk S)) :
    PrefixOK S m₀ M' (Bs ++ W ++ List.range' M.next (M'.next - M.next)) := by
  refine ⟨fun b hb => ?_, fun b hb => ?_, Nat.le_trans h.next hn, hok, hopts⟩
  · have hbB : b ∉ Bs := fun h' => hb (by simp [h'])
    have hbW : b ∉ W := fun h' => hb (by simp [h'])
    have hr : ¬ (M.next ≤ b ∧ b < M.next + (M'.next - M.next)) := fun h' =>
      hb (List.mem_append_right _ (List.mem_range'_1.2 h'))
    by_cases hlt : b < M.next
    · rw [hk b hlt hbW]; exact h.frame b hbB
    · have hle : M'.next ≤ b := Nat.le_of_not_lt fun h' =>
        hr ⟨Nat.le_of_not_lt hlt, by rw [Nat.add_sub_cancel' hn]; exact h'⟩
      rw [hok.fresh b hle, hm.noOther b (Nat.le_trans h.next (Nat.le_trans hn hle))]
  · simp only [List.mem_append, List.mem_range'_1] at hb
    rcases hb with (hb | hb) | hb
    · exact h.fresh b hb
    · exact hW b hb
    · exact .inr (Nat.le_trans h.next hb.1)

/-- **A step that changes no block** (a test's observations, `addCons`;
a record of an external call), with `MemOK` kept. -/
theorem PrefixOK.same (hm : InitMem L m₀) {M M' : Mem} {Bs : List BlockId} (h : PrefixOK S m₀ M Bs)
    (hok : MemOK M') (hb : M'.blocks = M.blocks) (hn : M'.next = M.next) :
    PrefixOK S m₀ M' (Bs ++ [] ++ List.range' M.next (M'.next - M.next)) :=
  h.step hm hok (Nat.le_of_eq hn.symm) (fun b _ _ => by rw [hb]) (fun _ h => by cases h)
    (fun blk hg => h.opts blk (by rw [← hb]; exact hg))

theorem optsBlk_lt (hm : InitMem L m₀) {M : Mem} {Bs : List BlockId} (h : PrefixOK S m₀ M Bs) :
    optsBlk S < M.next :=
  Nat.lt_of_lt_of_le (kept_lt_next S hm _ List.mem_cons_self) h.next

/-- **A call of `getchar` or `malloc`** (`CallStep.external`, the
environment's return, `popView`), from a `PrefixOK` memory. -/
theorem PrefixOK.extCall (hm : InitMem L m₀) {M : Mem} {Bs : List BlockId} (h : PrefixOK S m₀ M Bs)
    {c : Contract} (hc : c = Libc.malloc ∨ ∃ inp, c = Libc.getcharFrom inp)
    {m₃ m₁ m₂ : Mem} (hrs : M.RevealShared m₃) {sym : String} {hh : Nat} {x : ExtCall}
    {std : Std} {log : List Event} {args : List AbiVal} {hist : List Event} {V₀ V : SharedView}
    {r : Option AbiVal} {ops : List EnvOp} (hal : c.allowed std log args hist V₀ V (.extRet r ops))
    {A : Nat → Prop} (he : ((m₃.recordExt sym hh x).pushView).EnvOps A ops m₁)
    {a : Act} {rt : QualType} {v : Val}
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = false)
    (hof : ExtRetVal L m₁ a rt r m₂ v) :
    PrefixOK S m₀ m₂.popView (Bs ++ [] ++ List.range' M.next (m₂.popView.next - M.next)) := by
  obtain ⟨hn, hk⟩ := extCall_keeps_resolved hc hrs h.ok.sharedResolved hal he hrm hof
  have hok := memOK_extCall hc h.ok hrs hal he hrm hof
  refine h.step hm hok hn (fun b hb _ => hk b hb) (fun _ h => by cases h) fun blk hg => ?_
  rw [hk _ (optsBlk_lt hm h)] at hg
  exact h.opts blk hg

/-- **A local's block** (`Mem.alloc`), as `MemOK.alloc` allows it. -/
theorem PrefixOK.alloc (hm : InitMem L m₀) {M : Mem} {Bs : List BlockId} (h : PrefixOK S m₀ M Bs)
    {size align : Nat} {ty : DeclTy} {kd : BlockKind} {o : Owner} {rl : Bool}
    (hal : 0 < align) (hfit : align + size ≤ addrBound) :
    PrefixOK S m₀ (M.alloc size align ty kd o rl).1
      (Bs ++ [] ++ List.range' M.next ((M.alloc size align ty kd o rl).1.next - M.next)) := by
  have hk : ∀ b, b < M.next → (M.alloc size align ty kd o rl).1.blocks b = M.blocks b := fun b hb => by
    simp [Mem.alloc, Mem.update, Nat.ne_of_lt hb]
  refine h.step hm (h.ok.alloc hal hfit) (by simp [Mem.alloc]) (fun b hb _ => hk b hb) (fun _ h => by cases h)
    fun blk hg => ?_
  rw [hk _ (optsBlk_lt hm h)] at hg
  exact h.opts blk hg

/-- **A store** (`storeMem`) to an unshared block that is canonio's
`options` or born after startup. -/
theorem PrefixOK.store (hm : InitMem L m₀) {M : Mem} {Bs : List BlockId} (h : PrefixOK S m₀ M Bs)
    {b : BlockId} (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false) (hb : b = optsBlk S ∨ m₀.next ≤ b)
    (n : Nat) (z : Int) :
    PrefixOK S m₀ (storeMem M b n z) (Bs ++ [b] ++ List.range' M.next ((storeMem M b n z).next - M.next)) := by
  have hk : ∀ b', b' ≠ b → (storeMem M b n z).blocks b' = M.blocks b' := fun b' hne => by
    unfold storeMem; split <;> simp [Mem.update, hne]
  have hnx : (storeMem M b n z).next = M.next := by unfold storeMem; split <;> rfl
  refine h.step hm (h.ok.storeMem hsh n z) (Nat.le_of_eq hnx.symm)
    (fun b' _ hb' => hk b' (fun e => hb' (by simp [e]))) (fun b' hb' => by
      simp only [List.mem_singleton] at hb'; subst hb'; exact hb) fun blk hg => ?_
  by_cases he : optsBlk S = b
  · subst he
    unfold storeMem at hg
    split at hg
    · next blk₀ hb₀ =>
      simp only [Mem.update, ite_true, Option.some.injEq] at hg
      subst hg
      exact h.opts blk₀ hb₀
    · exact h.opts blk hg
  · rw [hk _ he] at hg; exact h.opts blk hg

end

/-- **The `densenauty` call's startup parts** (canonio.c:80): from a
`PrefixOK` memory, the tables, the statics' startup values, the VCG's
invariant, `options` writable and no constant block, and `options` apart
from every static, constant block and `dispatch_graph`. -/
theorem densenauty_startPre (hU : L.units = General.units) {m₀ M : Mem} (hm : InitMem L m₀)
    (hL : L.loaderObjs = []) {Bs : List BlockId} (h : PrefixOK S m₀ M Bs) (n : Nat) :
    AllTables S M ∧ StartStatics S M n ∧ MemOK M ∧ Writes S M [optsBlk S] ∧ optsBlk S ∉ keptBlocks S :=
  ⟨allTables_kept S hU hm h.frame h.fresh h.next, startStatics_kept S hU hm hL h.frame h.fresh n, h.ok,
    fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb
      exact ⟨h.opts, fun hc => opts_apart S (List.mem_append_left _ (List.mem_append_right _ hc))⟩,
    opts_apart S⟩

/-- info: 'LvccNautyProofs.Top.densenauty_startPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms densenauty_startPre

/-- info: 'LvccNautyProofs.Top.PrefixOK.store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PrefixOK.store

/-- info: 'LvccNautyProofs.Top.PrefixOK.extCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PrefixOK.extCall

end LvccNautyProofs.Top

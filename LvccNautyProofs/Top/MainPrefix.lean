/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Top.StartClosed
import TrackerTheorems.Logic.Observed

/-!
# `main`'s prefix, from startup to the `densenauty` call (WP5, O1)

`PrefixOK S m₀ M Bs`: the memory `M` reached from the startup memory
`m₀` by `main`'s prefix (canonio.c:58-79), as the facts the
`densenauty` call needs of it: `M` is `m₀` outside `Bs`, every block of
`Bs` is canonio's `options` or born after startup, `next` has not gone
down, `M` is `MemOK` (the VCG's invariant), and `options` is writable.

`PrefixOK.init` holds at the startup memory itself (`memOK_init`: its
placement is `InitMem.placed` and it records no comparison, as `Top.Full`
discharges `memOK_start`'s `hcs` and `hpl`), and `PrefixOK.start` at a
placed one. Each
kind of step of the prefix keeps it, and each missing rule of `main`'s
body has to reduce its step to one of these:

* `PrefixOK.extCall`: a call of `getchar` or `malloc` (canonio.c:41, 65-69;
  the `Reach` rules for them, `getbyte`'s and `main`'s, are to be written:
  `extCall_keeps_resolved`, `memOK_extCall`).
* `PrefixOK.alloc`: a local's block (`main`'s `stats`, `b`, `v`, `n`, `m`,
  `i`, `k`, `g`, `h`, `lab`, `ptn`, `orbits`; `getbyte`'s `c`).
* `PrefixOK.store`, `PrefixOK.setMem`: a store of integer bytes to a
  block born after startup, shared or not (`main`'s locals, `getbyte`'s
  `*b = c` into `main`'s `b`, `g[i] = v` into `malloc`'s shared block, a
  struct local's bytes) or to `options` (`options.getcanon = TRUE`,
  canonio.c:79): `MemOK` by `memOK_setMem_ints`, since integer bytes store
  no pointer.
* `PrefixOK.observed`: a test's observations (canonio.c:70's
  `if (!g || …)`: `Observed`, constraints added, `MemOK.observed`);
  `PrefixOK.same`: any other step that changes no block.

`densenauty_startPre`: at the call, the `densenauty` precondition's
startup parts: `AllTables`, `StartStatics`, `MemOK`, `Writes` of
`options`, and `options` apart from every kept block.
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.NautyCanonIO LvccNautyProofs.Spec LvccNautyProofs.C

/-! ## Integer bytes into a shared block -/

/-- A fragment of a block after integer bytes are written was there before. -/
theorem frag_of_setBytes_ints {blk : Block} {off : Nat} {bs : List AByte} (hbs : ∀ x ∈ bs, ∃ v, x = .int v)
    {j : Nat} {p : Ptr} {k : Nat} (h : (Mem.setBytes blk off bs).contents j = .frag p k) :
    blk.contents j = .frag p k := by
  simp only [Mem.setBytes] at h
  split at h
  · rw [List.getD_eq_getElem?_getD] at h
    cases hx : bs[j - off]? with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      obtain ⟨v, rfl⟩ := hbs x (List.mem_of_getElem? hx)
      cases h
  · exact h

/-- A pointer stored whole after integer bytes are written was stored whole before. -/
theorem wholePtr_of_setBytes_ints {blk : Block} {off : Nat} {bs : List AByte} (hbs : ∀ x ∈ bs, ∃ v, x = .int v)
    {i : Nat} {p : Ptr} (hp : Mem.wholePtr (Mem.getBytes (Mem.setBytes blk off bs) i 8) = some p) :
    Mem.wholePtr (Mem.getBytes blk i 8) = some p := by
  have hg : Mem.getBytes (Mem.setBytes blk off bs) i 8 = (List.range 8).map (fun k => (.frag p k : AByte)) := by
    unfold Mem.wholePtr at hp
    split at hp
    · split at hp
      · next e => cases hp; exact e
      · cases hp
    · cases hp
  have hj : ∀ j, j < 8 → blk.contents (i + j) = .frag p j := fun j hj => by
    apply frag_of_setBytes_ints hbs
    have := congrArg (·[j]?) hg
    simpa [Mem.getBytes, hj] using this
  have hg' : Mem.getBytes blk i 8 = (List.range 8).map (fun k => (.frag p k : AByte)) := by
    apply List.ext_getElem (by simp [Mem.getBytes])
    intro j h1 _
    simp only [Mem.getBytes, List.getElem_map, List.getElem_range]
    exact hj j (by simpa [Mem.getBytes] using h1)
  rw [hg']
  simp [Mem.wholePtr, List.range_succ]

/-- **A write of integer bytes, to any block** (a shared one too: it stores
no pointer, so every pointer and fragment the environment reaches was there
before). -/
theorem memOK_setMem_ints {m : Mem} (h : MemOK m) (b : BlockId) (off : Nat) {bs : List AByte}
    (hbs : ∀ x ∈ bs, ∃ v, x = .int v) : MemOK (VerifiedCC.Logic.setMem m b off bs) := by
  unfold VerifiedCC.Logic.setMem
  split
  · next blk hblk =>
    have hrel : ∀ b' blk'', (m.update b (Mem.setBytes blk off bs)).blocks b' = some blk'' →
        ∃ blk₀, m.blocks b' = some blk₀ ∧ (blk'' = blk₀ ∨ blk'' = Mem.setBytes blk₀ off bs) := by
      intro b' blk'' hb'
      by_cases e : b' = b
      · subst e; simp [Mem.update] at hb'; exact ⟨blk, hblk, .inr hb'.symm⟩
      · simp [Mem.update, e] at hb'; exact ⟨blk'', hb', .inl rfl⟩
    have hback : ∀ b' blk₀, m.blocks b' = some blk₀ → ∃ blk'', (m.update b (Mem.setBytes blk off bs)).blocks b' =
        some blk'' ∧ blk''.shared = blk₀.shared ∧ blk''.addr = blk₀.addr := by
      intro b' blk₀ hb'
      by_cases e : b' = b
      · subst e; rw [hblk] at hb'; cases hb'; exact ⟨Mem.setBytes blk off bs, by simp [Mem.update], rfl, rfl⟩
      · exact ⟨blk₀, by simp [Mem.update, e, hb'], rfl, rfl⟩
    refine ⟨(VerifiedCC.Proof.CStep.pres_update (blk' := Mem.setBytes blk off bs) hblk
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl h.minv).1, ?_, fun c hc => h.cons c (by simpa [Mem.update] using hc),
      ?_, ?_, ?_⟩
    · have := clocked_setMem h.clocked b off bs
      simpa [VerifiedCC.Logic.setMem, hblk] using this
    · intro b' blk'' hb' he
      obtain ⟨blk₀, hb₀, rfl | rfl⟩ := hrel b' blk'' hb'
      · exact h.exposed b' _ hb₀ he
      · exact h.exposed b' blk₀ hb₀ he
    · intro b' blk'' i p hb' hs hi hp b₀ hpb
      obtain ⟨blk₀, hb₀, rfl | rfl⟩ := hrel b' blk'' hb'
      · obtain ⟨blk₁, hb₁, hs₁⟩ := h.words b' _ i p hb₀ hs hi hp b₀ hpb
        obtain ⟨blk₂, hb₂, hs₂, -⟩ := hback b₀ blk₁ hb₁
        exact ⟨blk₂, hb₂, hs₂ ▸ hs₁⟩
      · obtain ⟨blk₁, hb₁, hs₁⟩ := h.words b' _ i p hb₀ hs hi (wholePtr_of_setBytes_ints hbs hp) b₀ hpb
        obtain ⟨blk₂, hb₂, hs₂, -⟩ := hback b₀ blk₁ hb₁
        exact ⟨blk₂, hb₂, hs₂ ▸ hs₁⟩
    · intro b' blk'' i p k hb' hobj hs hi hc b₀ hpb
      obtain ⟨blk₀, hb₀, rfl | rfl⟩ := hrel b' blk'' hb'
      · obtain ⟨blk₁, hb₁, hs₁, ha₁⟩ := h.frags b' _ i p k hb₀ hobj hs hi hc b₀ hpb
        obtain ⟨blk₂, hb₂, hs₂, ha₂⟩ := hback b₀ blk₁ hb₁
        exact ⟨blk₂, hb₂, hs₂ ▸ hs₁, ha₂ ▸ ha₁⟩
      · obtain ⟨blk₁, hb₁, hs₁, ha₁⟩ := h.frags b' _ i p k hb₀ hobj hs hi (frag_of_setBytes_ints hbs hc) b₀ hpb
        obtain ⟨blk₂, hb₂, hs₂, ha₂⟩ := hback b₀ blk₁ hb₁
        exact ⟨blk₂, hb₂, hs₂ ▸ hs₁, ha₂ ▸ ha₁⟩
  · exact h

/-- **An integer store to any block** (`storeMem`: integer bytes). -/
theorem memOK_storeMem_any {m : Mem} (h : MemOK m) (b : BlockId) (n : Nat) (v : Int) :
    MemOK (VerifiedCC.Logic.storeMem m b n v) := by
  rw [storeMem_eq_setMem]
  exact memOK_setMem_ints h b 0 (fun x hx => by simp at hx; obtain ⟨y, -, rfl⟩ := hx; exact ⟨y, rfl⟩)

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

/-- **A test's observations** (`Observed`: constraints added, as the
condition rules leave, canonio.c:70), `MemOK` by `MemOK.observed`. -/
theorem PrefixOK.observed (hm : InitMem L m₀) {M M' : Mem} {Bs : List BlockId} (h : PrefixOK S m₀ M Bs)
    (ho : Observed M M') : PrefixOK S m₀ M' (Bs ++ [] ++ List.range' M.next (M'.next - M.next)) := by
  have hok := h.ok.observed ho
  obtain ⟨cs, rfl, -⟩ := ho
  exact h.same hm hok rfl rfl

/-- **`MemOK` at the startup memory itself**: its recorded comparisons are
none (`InitMem.constraints`) and it has a placement (`InitMem.placed`), as
`Top.Full`'s `c_run` gives `memOK_start`. -/
theorem memOK_init (hU : L.units = General.units) (hm : InitMem L m₀) (hL : L.loaderObjs = []) : MemOK m₀ :=
  memOK_start hU hm hL (cs := m₀.constraints) (fun c hc => by rw [hm.constraints] at hc; cases hc) hm.placed

/-- **At the startup memory**, with no placement premise. -/
theorem PrefixOK.init (hU : L.units = General.units) (hm : InitMem L m₀) (hL : L.loaderObjs = []) :
    PrefixOK S m₀ m₀ [] :=
  ⟨fun _ _ => rfl, (fun _ h => by cases h), Nat.le_refl _, memOK_init hU hm hL,
    fun blk hg => opts_writable_start S hU hm blk hg⟩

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

/-- **A write of integer bytes** (`setMem`), to a block that is canonio's
`options` or born after startup, shared or not (a local of `main`, a
`malloc` block: `g[i] = v`, canonio.c:77; a struct local's bytes). -/
theorem PrefixOK.setMem (hm : InitMem L m₀) {M : Mem} {Bs : List BlockId} (h : PrefixOK S m₀ M Bs)
    {b : BlockId} (hb : b = optsBlk S ∨ m₀.next ≤ b) (off : Nat) {bs : List AByte}
    (hbs : ∀ x ∈ bs, ∃ v, x = .int v) :
    PrefixOK S m₀ (VerifiedCC.Logic.setMem M b off bs)
      (Bs ++ [b] ++ List.range' M.next ((VerifiedCC.Logic.setMem M b off bs).next - M.next)) := by
  have hk : ∀ b', b' ≠ b → (VerifiedCC.Logic.setMem M b off bs).blocks b' = M.blocks b' := fun b' hne => by
    unfold VerifiedCC.Logic.setMem; split <;> simp [Mem.update, hne]
  have hnx : (VerifiedCC.Logic.setMem M b off bs).next = M.next := by
    unfold VerifiedCC.Logic.setMem; split <;> rfl
  refine h.step hm (memOK_setMem_ints h.ok b off hbs) (Nat.le_of_eq hnx.symm)
    (fun b' _ hb' => hk b' (fun e => hb' (by simp [e]))) (fun b' hb' => by
      simp only [List.mem_singleton] at hb'; subst hb'; exact hb) fun blk hg => ?_
  by_cases he : optsBlk S = b
  · subst he
    unfold VerifiedCC.Logic.setMem at hg
    split at hg
    · next blk₀ hb₀ =>
      simp only [Mem.update, ite_true, Option.some.injEq] at hg
      subst hg
      exact h.opts blk₀ hb₀
    · exact h.opts blk hg
  · rw [hk _ he] at hg; exact h.opts blk hg

/-- **An integer store** (`storeMem`) to a block that is canonio's
`options` or born after startup, shared or not. -/
theorem PrefixOK.store (hm : InitMem L m₀) {M : Mem} {Bs : List BlockId} (h : PrefixOK S m₀ M Bs)
    {b : BlockId} (hb : b = optsBlk S ∨ m₀.next ≤ b) (n : Nat) (z : Int) :
    PrefixOK S m₀ (storeMem M b n z) (Bs ++ [b] ++ List.range' M.next ((storeMem M b n z).next - M.next)) := by
  rw [storeMem_eq_setMem]
  exact h.setMem hm hb 0 (fun x hx => by simp at hx; obtain ⟨y, -, rfl⟩ := hx; exact ⟨y, rfl⟩)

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

/-- info: 'LvccNautyProofs.Top.PrefixOK.init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PrefixOK.init

/-- info: 'LvccNautyProofs.Top.PrefixOK.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PrefixOK.observed

/-- info: 'LvccNautyProofs.Top.memOK_setMem_ints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memOK_setMem_ints

/-- info: 'LvccNautyProofs.Top.PrefixOK.extCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PrefixOK.extCall

end LvccNautyProofs.Top

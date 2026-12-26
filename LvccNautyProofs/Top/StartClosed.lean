/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Top.ExtCallFrame
import TrackerTheorems.Logic.InitStatic

/-!
# `EnvClosed` and `SharedResolved` from startup to each call (WP5, O1)

The VCG's invariant between calls is `Logic.MemOK` (`CallOK.ok`); it gives
`EnvClosed` (`MemOK.envClosed`) and `SharedResolved`
(`MemOK.sharedResolved`). The generic startup lemma `Logic.memOK_initMem`
asks that no unit object's initialiser hold an address
(`noInitAddrs`), which nauty's link does not meet: naugraph.c's
`dispatch_graph` holds the addresses of nine functions, and canonio's
`options` that of `dispatch_graph`. Each of those ten names has external
linkage (`extAddr_ok`, the kernel's check), so every pointer fragment of
a startup block points to a block the environment reaches by its symbol
(`ExportReach.sym`) or owns (`startup_frag`), so shared, so with an
address (`InitMem.revealed`).

* `envClosed_start`, `sharedResolved_start`: at the startup memory.
* `memOK_start`: `MemOK` at the startup memory with the image's
  placement facts, as `memOK_initMem` but for `extAddrB`.
* Across `main`'s steps up to each call `MemOK` is kept by the VCG's
  rules and the generic `MemOK.alloc` (a local's block),
  `MemOK.storeMem` / `MemOK.setMem` (a store to an unshared block), and
  across a call of `getchar` or `malloc` by `memOK_extCall`. Open, for
  the rules `main`'s body still lacks: `getbyte`'s store through its
  pointer parameter into `main`'s local `b`, the struct local `stats`, the
  calls of `getchar` and `malloc` themselves (their `Reach` rules, which
  `memOK_extCall` serves), and the placement facts `cs` and `hpl` of
  `memOK_start`, as for every tracker program (`Main.pin`).
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.NautyCanonIO

/-- An item of a flattened initialiser whose address, if any, is of a
symbol with external linkage. -/
def extItemOk (P : Ast.Program) : DataItem → Bool
  | .addr sym _ => match declLinkage P sym with
    | some .external => true
    | _ => false
  | _ => true

/-- **The kernel's check of the initialisers**: every address constant of
every unit's object names a symbol with external linkage. -/
def extAddrB : Bool :=
  (List.range General.units.length).all fun u => match General.units[u]? with
    | some P => P.globals.toList.all fun g => match g.init with
      | some i => i.flat.toList.all (extItemOk P)
      | none => true
    | none => true

theorem extAddr_ok : extAddrB = true := by decide +kernel

section
variable {L : Linked} (hU : L.units = General.units) {m : Mem} (hm : InitMem L m)

include hU in
/-- **A unit's object points only to external symbols**: every fragment in
the bytes of an object unit `u` defines is of a whole pointer to the block
of a symbol with no unit. -/
theorem unit_frag_ext {s : Sym} {u : Nat} {g : GlobalVar} {n : Nat} {bs : List AByte}
    (hd : L.objDefs s = [(u, g)]) (hib : initBytes L u g n = some bs) {p : Ptr} {k : Nat}
    (hx : AByte.frag p k ∈ bs) : ∃ b o, p = .blk b o .whole ∧ ∃ s', L.syms[b]? = some s' ∧ s'.unit = none := by
  rw [objDefs_eq, hU] at hd
  obtain ⟨P, hP, hg⟩ := mem_objDefsU (hd ▸ List.mem_singleton_self _)
  have hc := extAddr_ok
  simp only [extAddrB, List.all_eq_true, List.mem_range] at hc
  have hu : u < General.units.length := (List.getElem?_eq_some_iff.1 hP).1
  have hc := hc u hu
  simp only [hP, List.all_eq_true] at hc
  have hc := hc g hg
  unfold initBytes at hib
  cases hi : g.init with
  | none =>
    simp only [hi, Option.some.injEq] at hib; subst hib
    simp at hx
  | some i =>
    rw [hi] at hib hc
    simp only [List.all_eq_true] at hc
    change Option.map List.flatten (List.mapM (initItemBytes L u) i.flat.toList) = some bs at hib
    cases hr : i.flat.toList.mapM (initItemBytes L u) with
    | none => rw [hr] at hib; cases hib
    | some r =>
      rw [hr] at hib; cases hib
      obtain ⟨d, hd, bs', hb', hx'⟩ := mem_flatten_mapM hr hx
      have hok := hc d hd
      cases d with
      | zeros => simp [initItemBytes] at hb'; subst hb'; simp at hx'
      | int w v => simp [initItemBytes] at hb'; subst hb'; simp at hx'
      | float32 _ => simp [initItemBytes] at hb'; subst hb'; simp at hx'
      | float64 _ => simp [initItemBytes] at hb'; subst hb'; simp at hx'
      | float80 _ => simp [initItemBytes] at hb'
      | float128 _ => simp [initItemBytes] at hb'
      | labelAddr => simp [initItemBytes] at hb'
      | addr sym off =>
        have hok : declLinkage P sym = some .external := by
          simp only [extItemOk] at hok
          split at hok
          · next h => exact h
          · cases hok
        simp only [initItemBytes] at hb'
        cases hres : L.resolve u sym with
        | none => rw [hres] at hb'; cases hb'
        | some b =>
          rw [hres] at hb'; cases hb'
          obtain ⟨j, -, hj⟩ := List.mem_map.1 hx'
          cases hj
          exact ⟨b, off.toNat, rfl, _, syms_of_resolve (hU ▸ hP) hok hres, by simp [symOf]⟩

include hU hm in
/-- **Every pointer fragment of a startup object** is of a whole pointer
to a block the environment reaches (`ExportReach`): an external symbol's
or one it owns. -/
theorem startup_frag (hL : L.loaderObjs = []) {b' : BlockId} {blk' : Block} (hg : m.blocks b' = some blk')
    {i : Nat} (hfit : blk'.isObject = true ∨ i + 8 ≤ blk'.size) (hi : i < blk'.size) {p : Ptr} {k : Nat}
    (hx : blk'.contents i = .frag p k) :
    ∃ b o tb, p = .blk b o .whole ∧ m.blocks b = some tb ∧ ExportReach L m b := by
  have henv : EnvBytes L m blk' → ∃ b o tb, p = .blk b o .whole ∧ m.blocks b = some tb ∧ ExportReach L m b := by
    intro he
    obtain ⟨b₀, o, tb, rfl, htb, ho⟩ := env_frag he hi hx
    refine ⟨b₀, o, tb, rfl, htb, ?_⟩
    rcases ho with ⟨s, hs, hu⟩ | ho
    · exact .sym hs hu (Linked.loaderDataOf_nil hL _)
    · exact .env htb ho
  by_cases h1 : b' < L.syms.length
  · obtain ⟨blk, hgb, hib, -⟩ := hm.blocks b' _ (List.getElem?_eq_getElem h1)
    rw [hg] at hgb; cases hgb
    cases hib with
    | fnUnit _ hk _ hs =>
      rcases hfit with h | h
      · simp [Block.isObject, hk] at h
      · omega
    | fnEnv _ _ hk _ hs =>
      rcases hfit with h | h
      · simp [Block.isObject, hk] at h
      · omega
    | objEnv _ _ _ _ _ hk ho =>
      exact henv (hm.envBytes b' _ hg ho (by simp [Block.isObject, hk]))
    | @objUnit _ _ _ bs₀ _ hd _ hib _ _ _ _ hc =>
      rw [hc] at hx
      obtain ⟨b, o, rfl, s, hs, hu⟩ := unit_frag_ext hU hd hib (mem_of_getD hx (by simp))
      obtain ⟨tb, htb, -⟩ := hm.blocks b _ hs
      exact ⟨b, o, tb, rfl, htb, .sym hs hu (Linked.loaderDataOf_nil hL _)⟩
  · have h1 := Nat.le_of_not_lt h1
    by_cases h2 : b' < L.syms.length + L.strs.length
    · have hlt : b' - L.syms.length < L.strs.length := Nat.sub_lt_left_of_lt_add h1 h2
      obtain ⟨x, hxs⟩ : ∃ x, L.strs[b' - L.syms.length]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨blk, hgb, hsb, -⟩ := hm.strs _ x hxs
      rw [Nat.add_sub_cancel' (by omega), hg] at hgb; cases hgb
      rw [hsb.contents] at hx
      have hm' := mem_of_getD hx (by simp)
      simp [unitBytes] at hm'
    · have h2 := Nat.le_of_not_lt h2
      by_cases h3 : b' < m.next
      · obtain ⟨blk, hgb, hes⟩ := hm.envStatic b' (by omega) h3
        rw [hg] at hgb; cases hgb
        exact henv (hm.envBytes b' _ hg hes.2.1 hes.1)
      · rw [hm.noOther b' (Nat.le_of_not_lt h3)] at hg; cases hg

include hm in
/-- **Everything the environment reaches at startup is shared**
(`InitMem.sharedIff`; as `startupEstablishes_envClosed`, which does not
use its `StartupOK`). -/
theorem envClosed_start : m.EnvClosed := by
  intro b blk hr hb
  rw [hm.sharedIff b blk hb]
  obtain ⟨_, ⟨y, hy, hye⟩ | ⟨_, hv, _⟩ | ⟨b', blk', i, hb', _, hs', hi, hw⟩⟩ := hr
  · rw [hb] at hy; cases hy; rw [← hm.sharedIff b blk hb, ← hm.exposedShared b blk hb]; exact hye
  · simp at hv
  · exact .word ((hm.sharedIff b' blk' hb').1 hs') hb' hi hw

include hU hm in
/-- **Every fragment of a startup object names a shared block with an
address** (`FragsShared`). -/
theorem fragsShared_start (hL : L.loaderObjs = []) : FragsShared m := by
  intro b blk i p k hb hobj _ hi hc b₀ hpb
  obtain ⟨b₁, o, tb, rfl, htb, hx⟩ := startup_frag hU hm hL hb (.inl hobj) hi hc
  rcases hpb with ⟨o', s', he⟩ | ⟨_, _, _, _, he, -⟩
  · cases he
    have hsh : tb.shared = true := (hm.sharedIff _ tb htb).2 hx
    exact ⟨tb, htb, hsh, by rw [hm.revealed _ tb htb]; exact hsh⟩
  · cases he

include hU hm in
/-- **The shared bytes' fragments are resolved at startup.** -/
theorem sharedResolved_start (hL : L.loaderObjs = []) : m.SharedResolved := by
  rintro p ⟨a, b, blk, base, i, ⟨hb, -, hobj, hsh, -, h1, h2⟩, hc⟩ b₀ off sb blk₀ hn hb₀
  obtain ⟨b₁, o, tb, rfl, htb, hx⟩ := startup_frag hU hm hL hb (.inl hobj) (by omega) hc
  simp only [Mem.norm, Ptr.blk.injEq] at hn
  obtain ⟨rfl, -, -⟩ := hn
  rw [hb₀] at htb; cases htb
  rw [hm.revealed _ _ hb₀]; exact (hm.sharedIff _ _ hb₀).2 hx

include hU hm in
/-- **Every pointer stored whole in a shared startup block names shared
blocks** (`WordsShared`): `ExportReach.word`. -/
theorem wordsShared_start (hL : L.loaderObjs = []) : WordsShared m := by
  intro b blk i p hb hsh hi hp b₀ hpb
  have h0 := wholePtr_head hp
  obtain ⟨b₁, o, tb, rfl, htb, hx⟩ := startup_frag hU hm hL hb (.inr hi) (by omega) h0
  rcases hpb with ⟨o', s', he⟩ | ⟨_, _, _, _, he, -⟩
  · cases he
    exact ⟨tb, htb, (hm.sharedIff _ tb htb).2
      (.word ((hm.sharedIff b blk hb).1 hsh) hb hi ⟨_, hp, .inl ⟨o, .whole, rfl⟩⟩)⟩
  · cases he


include hU hm in
/-- **The startup memory is one the proofs start from** (`MemOK`), with
the image's placement facts `cs`: as `Logic.memOK_initMem`, for a link
whose initialisers hold addresses of external symbols only (`extAddr_ok`). -/
theorem memOK_start (hL : L.loaderObjs = []) {cs : List PlaceCon}
    (hcs : ∀ c ∈ cs, PtrBelow (L.syms.length + L.strs.length) c.p ∧ PtrBelow (L.syms.length + L.strs.length) c.q)
    (hca : ConsNoAmb cs) (hpl : ∃ pl, Consistent { m with constraints := cs } pl) : MemOK { m with constraints := cs } :=
  ⟨⟨hm.noOther, fun _ _ hb _ => initMem_died hm hb, hpl⟩,
    fun _ _ _ hb hd => (by rw [initMem_died hm hb] at hd; cases hd),
    fun c hc => ⟨(hcs c hc).1.mono hm.next, (hcs c hc).2.mono hm.next⟩,
    fun b blk hb he => (by rw [← hm.exposedShared b blk hb]; exact he),
    fun b blk i p hb => wordsShared_start hU hm hL b blk i p hb,
    fun b blk i p k hb => fragsShared_start hU hm hL b blk i p k hb, initMem_ambFresh hm hca, initMem_ambAdj hm hca⟩

end

/-! ## Across a call of `getchar` or `malloc` -/

/-- A value from the environment leaves the memory, or bumps its
ambiguity tag (`OfAbi.ptr`). -/
theorem ofAbi_eq {T : Target} {cs : Array Composite} {es : Array EnumInfo} {m m' : Mem} {t : CType}
    {a : AbiVal} {v : Val} (h : OfAbi T cs es m t a m' v) : m' = m ∨ m' = m.bumpAmb := by
  induction h with
  | enum _ _ _ ih => exact ih
  | ptr => exact .inr rfl
  | _ => exact .inl rfl

theorem memOK_pushView {m : Mem} (h : MemOK m) : MemOK m.pushView :=
  ⟨(VerifiedCC.Proof.CStep.pushView_pres m h.minv).1, h.clocked, h.cons, h.exposed, h.words, h.frags,
    ⟨h.ambFresh.rep, h.ambFresh.below, h.ambFresh.pairs⟩, h.ambAdj⟩

theorem memOK_popView {m : Mem} (h : MemOK m) : MemOK m.popView :=
  ⟨(VerifiedCC.Proof.CStep.popView_pres m h.minv).1, h.clocked, h.cons, h.exposed, h.words, h.frags,
    ⟨h.ambFresh.rep, h.ambFresh.below, h.ambFresh.pairs⟩, h.ambAdj⟩

theorem memOK_bumpAmb {m : Mem} (h : MemOK m) : MemOK m.bumpAmb :=
  ⟨(VerifiedCC.Proof.CStep.bumpAmb_pres m h.minv).1, h.clocked, h.cons, h.exposed, h.words, h.frags,
    ⟨fun k hk j hj => h.ambFresh.rep k (Nat.le_of_succ_le hk) j hj,
      fun b₁ b₂ j ha => Nat.lt_succ_of_lt (h.ambFresh.below b₁ b₂ j ha), h.ambFresh.pairs⟩, h.ambAdj⟩

/-- **`MemOK` across a call of `getchar` or `malloc`**, from the call's
memory (`CallStep.external`'s `RevealShared`, `recordExt`, `pushView`)
through an allowed return (`EnvOps`, `ExtRetVal`, `popView`). -/
theorem memOK_extCall {L : Linked} {c : Contract} (hc : c = Libc.malloc ∨ ∃ inp, c = Libc.getcharFrom inp)
    {m m₃ m₁ m₂ : Mem} (hok : MemOK m) (hrs : m.RevealShared m₃) {sym : String} {h : Nat} {x : ExtCall}
    {std : Std} {log : List Event} {args : List AbiVal} {hist : List Event} {V₀ V : SharedView}
    {r : Option AbiVal} {ops : List EnvOp} (hal : c.allowed std log args hist V₀ V (.extRet r ops))
    (hv : AmbJoin m₃ (ValsAmb x.vals))
    {A : Nat → Prop} (he : ((m₃.recordExt sym h x).pushView).EnvOps A ops m₁)
    {a : Act} {rt : QualType} {v : Val}
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = false)
    (hof : ExtRetVal L m₁ a rt r m₂ v) : MemOK m₂.popView := by
  have e := hrs.eq_of_resolved hok.sharedResolved
  subst e
  have hx : ∃ r' ops', Event.extRet r ops = .extRet r' ops' ∧ ∀ op ∈ ops', InputOrAlloc op := by
    rcases hc with rfl | ⟨inp, rfl⟩
    · exact malloc_allowed hal
    · exact getchar_allowed hal
  obtain ⟨r', ops', hev, hops⟩ := hx
  cases hev
  have hnr : Libc.NoReads ops := fun op hop a' v' e => by
    obtain ⟨_, _, h'⟩ | ⟨_, _, h'⟩ := hops op hop <;> rw [h'] at e <;> cases e
  have h₁ : MemOK ((m₃.recordExt sym h x).pushView) := memOK_pushView (hok.recordExt sym h x hv)
  have h₂ := h₁.envOps he hnr
  unfold ExtRetVal at hof
  rw [hrm] at hof
  simp only [Bool.false_eq_true, ↓reduceIte] at hof
  generalize rt.ty.nonAtomic = t at hof
  cases hof with
  | void => exact memOK_popView h₂
  | val hv =>
    rcases ofAbi_eq hv with rfl | rfl
    · exact memOK_popView h₂
    · exact memOK_popView (memOK_bumpAmb h₂)

/-- info: 'LvccNautyProofs.Top.memOK_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memOK_start

/-- info: 'LvccNautyProofs.Top.sharedResolved_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sharedResolved_start

/-- info: 'LvccNautyProofs.Top.memOK_extCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memOK_extCall

end LvccNautyProofs.Top

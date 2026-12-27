/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.StateFrame
import LvccNautyProofs.Top.StaticApart
import LvccNautyProofs.Top.Unshared
import LvccNautyProofs.Top.Dispatch

/-!
# `main`'s prefix keeps `StartStatics` (WP5)

canonio's `main` runs from startup to its `densenauty` call (canonio.c:58-80)
writing only its locals, the blocks it allocates (`g`, `h`, `lab`, `ptn`,
`orbits`) and canonio's `options` (`options.getcanon = TRUE`, 79). Over a
frame hypothesis (`C.BlocksFrame`, the vocabulary of `C/StateFrame`):

* `StartStatics.frame`: a memory equal to `m` outside blocks `Bs` apart
  from the statics, the constant blocks and `dispatch_graph`
  (`keptBlocks`) has the statics `m` has. It needs neither `PtrsFrame` nor
  `AttrsFrame`: every block `StartStatics` reads is outside `Bs`, so it is
  the same block.
* `CanonOpts.frame` and `DispatchGraphAt.frame`, likewise.
* `kept_lt_next`: every kept block, and canonio's `options`, is a block of
  the startup memory (below its `next`).
* `opts_apart`: canonio's `options` is not a kept block (its symbol is no
  static's, constant's or `dispatch_graph`'s).
* `fresh_apart` and `startStatics_kept`: a write set of blocks allocated
  after startup and canonio's `options` is apart from `keptBlocks`, so
  `StartStatics` holds at `densenauty`'s call.
* `env_keeps` (O2): `getchar`'s and `malloc`'s allowed responses keep every
  block below `next` (shared ones included: `nauty_kill_request`, `stdout`
  and `dispatch_graph`, shared at startup, `dg_shared_start`) and do not
  lower `next`.
* `AllTables.frame` and `allTables_kept` (O3): the tables, with `next` not
  lowered.
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.NautyCanonIO LvccNautyProofs.Spec LvccNautyProofs.C

variable {L : Linked} (S : NautyLink L)

/-! ## The frame -/

section
variable {S} {m M : Mem} {Bs : List BlockId} (hF : BlocksFrame m M Bs)
include hF

theorem DispatchGraphAt.frame {b : BlockId} (hb : b ∉ Bs) (h : DispatchGraphAt S m b) : DispatchGraphAt S M b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨PtrAt.frame hF hb h1, PtrAt.frame hF hb h2, PtrAt.frame hF hb h3, PtrAt.frame hF hb h4,
    PtrAt.frame hF hb h5, PtrAt.frame hF hb h6, PtrAt.frame hF hb h7, PtrAt.frame hF hb h8,
    PtrAt.frame hF hb h9, NullAt.frame hF hb h10, NullAt.frame hF hb h11⟩

theorem CanonOpts.frame {b : BlockId} (hb : b ∉ Bs) (h : CanonOpts S m b) : CanonOpts S M b := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21⟩ := h
  exact ⟨LiveAt.frame hF hb h0, CellsAt.frame hF hb h1, CellsAt.frame hF hb h2, CellsAt.frame hF hb h3,
    CellsAt.frame hF hb h4, CellsAt.frame hF hb h5, CellsAt.frame hF hb h6, CellsAt.frame hF hb h7,
    NullAt.frame hF hb h8, NullAt.frame hF hb h9, NullAt.frame hF hb h10, NullAt.frame hF hb h11,
    NullAt.frame hF hb h12, NullAt.frame hF hb h13, NullAt.frame hF hb h14, CellsAt.frame hF hb h15,
    CellsAt.frame hF hb h16, CellsAt.frame hF hb h17, CellsAt.frame hF hb h18, PtrAt.frame hF hb h19,
    CellsAt.frame hF hb h20, NullAt.frame hF hb h21⟩

/-- **`StartStatics` across a frame** apart from the kept blocks. -/
theorem StartStatics.frame (hap : ∀ b ∈ Bs, b ∉ keptBlocks S) {n : Nat} (h : StartStatics S m n) :
    StartStatics S M n := by
  have hk : ∀ b ∈ keptBlocks S, b ∉ Bs := fun b hb h' => hap b h' hb
  have hsb : ∀ b ∈ staticBlocks S, b ∉ Bs := fun b hb => hk b (List.mem_append_left _ (List.mem_append_left _ hb))
  have hs : ∀ q ∈ staticPairs, S.blk q.1 q.2 ∉ Bs := fun q hq =>
    hsb _ (by rw [staticBlocks_eq]; exact List.mem_map_of_mem hq)
  have hkill : S.blk uNauty "nauty_kill_request" ∉ Bs :=
    hk _ (List.mem_append_left _ (List.mem_append_right _ (by simp [constBlocks])))
  have hdg : S.blk uNaugraph "dispatch_graph" ∉ Bs := hk _ (by simp [keptBlocks])
  exact
    { nautySz := fun a ha => CellsAt.frame hF (hs (0, a ++ "_sz") (by revert a; decide)) (h.nautySz a ha)
      dyns := ⟨fun e he => by
        have hd := h.dyns.1 e he
        simp only [dynTable, Dyns.none, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;>
          exact ⟨⟨CellsAt.frame hF (hs (_, _) (by decide)) hd.1.1, NullAt.frame hF (hs (_, _) (by decide)) hd.1.2⟩,
            fun b hb blk hg => hd.2.1 b hb blk (by
              rw [← hF b (by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with rfl | rfl <;> exact hs (_, _) (by decide))]
              exact hg), hd.2.2⟩, h.dyns.2⟩
      dnwork := CellsAt.frame hF (hs (2, "dnwork_sz") (by decide)) h.dnwork
      kill := VolIntAt.frame hF hkill h.kill
      killAddr := fun blk hb => h.killAddr blk (by rw [← hF _ hkill]; exact hb)
      tcnode0 := NullAt.frame hF (hs (0, "tcnode0") (by decide)) h.tcnode0
      tcnode0Live := LiveAt.frame hF (hs (0, "tcnode0") (by decide)) h.tcnode0Live
      allocM := CellsAt.frame hF (hs (0, "alloc_m") (by decide)) h.allocM
      dispatch := DispatchGraphAt.frame hF hdg h.dispatch
      searchInts := fun v hv => CellsAt.frame hF (hs (0, v) (by revert v; decide)) (h.searchInts v hv)
      entryInts := fun v hv => CellsAt.frame hF (hs (0, v) (by revert v; decide)) (h.entryInts v hv)
      entryULongs := fun v hv => CellsAt.frame hF (hs (0, v) (by revert v; decide)) (h.entryULongs v hv)
      entryPtrs := fun v hv => NullAt.frame hF (hs (0, v) (by revert v; decide)) (h.entryPtrs v hv)
      dispatch88 := LiveAt.frame hF (hs (0, "dispatch") (by decide)) h.dispatch88
      unshared := fun b hb blk hg => h.unshared b hb blk (by rw [← hF b (hsb b hb)]; exact hg)
      writable := fun b hb blk hg => h.writable b hb blk (by rw [← hF b (hsb b hb)]; exact hg) }

end

/-! ## The write set of `main`'s prefix is apart -/

/-- **The kernel's check**: every static, constant, `dispatch_graph` and
canonio's `options` name resolves in its unit (`symB`, so its block is a
startup block). -/
theorem keptSyms_ok : (staticPairs ++ constPairs ++ [(uNaugraph, "dispatch_graph"), (uCanonio, optsSym)]).all
    (fun q => symB q.1 q.2) = true := by decide +kernel

/-- **The kernel's check**: canonio's `options` has a symbol, and it is no
static's, constant's or `dispatch_graph`'s. -/
theorem optsSyms_ok : ((symOfB uCanonio optsSym).isSome &&
    (staticPairs ++ constPairs ++ [(uNaugraph, "dispatch_graph")]).all
      (fun q => (symOfB q.1 q.2).isSome && symOfB q.1 q.2 != symOfB uCanonio optsSym)) = true := by
  decide +kernel

theorem mem_kept {b : BlockId} (hb : b ∈ keptBlocks S) :
    ∃ q ∈ staticPairs ++ constPairs ++ [(uNaugraph, "dispatch_graph")], b = S.blk q.1 q.2 := by
  unfold keptBlocks at hb
  rw [staticBlocks_eq, constBlocks_eq] at hb
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hb
  rcases hb with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | rfl
  · exact ⟨q, by simp [hq], rfl⟩
  · exact ⟨q, by simp [hq], rfl⟩
  · exact ⟨(uNaugraph, "dispatch_graph"), by simp, rfl⟩

/-- **Every kept block, and canonio's `options`, is a startup block.** -/
theorem kept_lt_next {m : Mem} (hm : InitMem L m) :
    ∀ b ∈ S.blk uCanonio optsSym :: keptBlocks S, b < m.next := by
  have hc := List.all_eq_true.1 keptSyms_ok
  intro b hb
  rcases List.mem_cons.1 hb with rfl | hb
  · exact lt_next_of S hm (hc (uCanonio, optsSym) (by simp))
  · obtain ⟨q, hq, rfl⟩ := mem_kept S hb
    refine lt_next_of S hm (hc q ?_)
    rcases List.mem_append.1 hq with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton] at h; subst h; simp

/-- **canonio's `options` is not a kept block**, so the store
`options.getcanon = TRUE` (canonio.c:79) keeps `StartStatics`. -/
theorem opts_apart : S.blk uCanonio optsSym ∉ keptBlocks S := by
  have hc := optsSyms_ok
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hc
  obtain ⟨ho, hq⟩ := hc
  intro hb
  obtain ⟨q, hq', he⟩ := mem_kept S hb
  obtain ⟨hs, hne⟩ := hq q hq'
  apply hne
  rw [← syms_blk S hs, ← syms_blk S ho, he]

/-- **A write set apart from the kept blocks**: blocks allocated after
startup (`main`'s locals and `malloc`'s blocks) and canonio's `options`. -/
theorem fresh_apart {m₀ : Mem} (hm : InitMem L m₀) {Bs : List BlockId}
    (hfr : ∀ b ∈ Bs, b = S.blk uCanonio optsSym ∨ m₀.next ≤ b) : ∀ b ∈ Bs, b ∉ keptBlocks S := by
  intro b hb hk
  rcases hfr b hb with rfl | hle
  · exact opts_apart S hk
  · exact absurd (kept_lt_next S hm b (List.mem_cons_of_mem _ hk)) (Nat.not_lt.2 hle)

/-- **`StartStatics` at `densenauty`'s call**: from the startup memory,
across `main`'s prefix, whose writes are to blocks allocated after startup
and to canonio's `options`. -/
theorem startStatics_kept (hU : L.units = General.units) {m₀ M : Mem} (hm : InitMem L m₀)
    (hL : L.loaderObjs = []) {Bs : List BlockId} (hF : BlocksFrame m₀ M Bs)
    (hfr : ∀ b ∈ Bs, b = S.blk uCanonio optsSym ∨ m₀.next ≤ b) (n : Nat) : StartStatics S M n :=
  StartStatics.frame hF (fresh_apart S hm hfr) (startStatics_start S hU hm hL n)

/-! ## The environment's calls in `main`'s prefix (O2)

`main` calls only `getchar` and `malloc` before `densenauty`. Their
contracts (`Libc.getcharFrom`, `Libc.malloc`) allow one response, the
return, with the operations `[]` or `[.input 0 c]` and `[]` or
`[.alloc p n]`: no write, so no shared block (`nauty_kill_request`,
`stdout`, `dispatch_graph`) changes. An input changes no memory
(`Mem.EnvOps.input`), and an allocation adds the block `m.next` alone
(`Mem.EnvOps.alloc`). -/

/-- An operation of `getchar`'s or `malloc`'s responses. -/
def InputOrAlloc (op : EnvOp) : Prop := (∃ fd v, op = .input fd v) ∨ ∃ a n, op = .alloc a n

/-- **Inputs and allocations keep every block** below `next`, and do not
lower `next`. -/
theorem envOps_inputAlloc {A : Nat → Prop} {m m' : Mem} {ops : List EnvOp} (he : m.EnvOps A ops m')
    (hops : ∀ op ∈ ops, InputOrAlloc op) : m.next ≤ m'.next ∧ ∀ b, b < m.next → m'.blocks b = m.blocks b := by
  induction he with
  | nil => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | read => obtain ⟨_, _, h⟩ | ⟨_, _, h⟩ := hops _ List.mem_cons_self <;> cases h
  | write => obtain ⟨_, _, h⟩ | ⟨_, _, h⟩ := hops _ List.mem_cons_self <;> cases h
  | @alloc m₀ _ a n ops blk _ _ _ _ _ _ ih =>
    obtain ⟨hn, hb⟩ := ih fun op hop => hops op (List.mem_cons_of_mem _ hop)
    refine ⟨Nat.le_trans (Nat.le_succ m₀.next) hn, fun b hlt => ?_⟩
    rw [hb b (Nat.lt_succ_of_lt hlt)]
    simp [Mem.alloc, Mem.update, Nat.ne_of_lt hlt]
  | free => obtain ⟨_, _, h⟩ | ⟨_, _, h⟩ := hops _ List.mem_cons_self <;> cases h
  | output => obtain ⟨_, _, h⟩ | ⟨_, _, h⟩ := hops _ List.mem_cons_self <;> cases h
  | input _ ih => exact ih fun op hop => hops op (List.mem_cons_of_mem _ hop)
  | loaderWrite => obtain ⟨_, _, h⟩ | ⟨_, _, h⟩ := hops _ List.mem_cons_self <;> cases h
  | handoff => obtain ⟨_, _, h⟩ | ⟨_, _, h⟩ := hops _ List.mem_cons_self <;> cases h

/-- **`getchar`'s only response is its return**, with no operation or one
input. -/
theorem getchar_allowed {inp : List (BitVec 8)} {std : Std} {log : List Event} {args : List AbiVal}
    {hist : List Event} {V₀ V : SharedView} {ev : Event} (h : (Libc.getcharFrom inp).allowed std log args hist V₀ V ev) :
    ∃ r ops, ev = .extRet r ops ∧ ∀ op ∈ ops, InputOrAlloc op := by
  obtain ⟨-, rfl⟩ := h
  split
  · exact ⟨_, _, rfl, fun op hop => by simp at hop; subst hop; exact .inl ⟨_, _, rfl⟩⟩
  · exact ⟨_, _, rfl, fun op hop => by simp at hop⟩

/-- **`malloc`'s only response is its return**, with no operation or one
allocation. -/
theorem malloc_allowed {std : Std} {log : List Event} {args : List AbiVal}
    {hist : List Event} {V₀ V : SharedView} {ev : Event} (h : Libc.malloc.allowed std log args hist V₀ V ev) :
    ∃ r ops, ev = .extRet r ops ∧ ∀ op ∈ ops, InputOrAlloc op := by
  obtain ⟨n, -, p, ops, rfl, h⟩ := h
  refine ⟨_, ops, rfl, fun op hop => ?_⟩
  rcases h with ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩
  · simp at hop
  · simp at hop; subst hop; exact .inr ⟨_, _, rfl⟩

/-- **`getchar`'s and `malloc`'s responses keep the startup blocks**: an
allowed response's operations keep every block below `next` (every kept
block, `kept_lt_next`) and do not lower `next`. -/
theorem env_keeps {c : Contract} (hc : c = Libc.malloc ∨ ∃ inp, c = Libc.getcharFrom inp) {std : Std}
    {log : List Event} {args : List AbiVal} {hist : List Event} {V₀ V : SharedView} {r : Option AbiVal}
    {ops : List EnvOp} (h : c.allowed std log args hist V₀ V (.extRet r ops)) {A : Nat → Prop} {m m' : Mem}
    (he : m.EnvOps A ops m') : m.next ≤ m'.next ∧ ∀ b, b < m.next → m'.blocks b = m.blocks b := by
  have hx : ∃ r' ops', Event.extRet r ops = .extRet r' ops' ∧ ∀ op ∈ ops', InputOrAlloc op := by
    rcases hc with rfl | ⟨inp, rfl⟩
    · exact malloc_allowed h
    · exact getchar_allowed h
  obtain ⟨r', ops', hev, hops⟩ := hx
  cases hev
  exact envOps_inputAlloc he hops

omit S in
/-- **`dispatch_graph` is an external symbol** of naugraph.c, as
`nauty_kill_request` (`killSym_ok`) and `stdout` are: so shared at
startup. -/
theorem dgSym_ok : symOfB uNaugraph "dispatch_graph" = some ⟨none, "dispatch_graph"⟩ := by decide +kernel

/-- **`dispatch_graph` is shared at startup** (as `killAddr_start`). -/
theorem dg_shared_start {m : Mem} (hm : InitMem L m) (hL : L.loaderObjs = []) :
    ∀ blk, m.blocks (S.blk uNaugraph "dispatch_graph") = some blk → blk.shared = true := by
  intro blk hg
  have hs : L.syms[S.blk uNaugraph "dispatch_graph"]? = some ⟨none, "dispatch_graph"⟩ := by
    have := syms_blk S (u := uNaugraph) (x := "dispatch_graph") (by rw [dgSym_ok]; rfl)
    rw [dgSym_ok] at this
    exact this
  exact (hm.sharedIff _ blk hg).2 (.sym hs rfl (Linked.loaderDataOf_nil hL _))

/-! ## The tables across the frame (O3) -/

section
variable {S} {m M : Mem} {Bs : List BlockId} (hF : BlocksFrame m M Bs)
include hF

theorem LiveObj.frame {b : BlockId} (hb : b ∉ Bs) {sz : Nat} (h : LiveObj m b sz) : LiveObj M b sz := by
  unfold LiveObj at h ⊢; rw [hF b hb]; exact h

theorem BitTab.frame {b : BlockId} (hb : b ∉ Bs) (h : BitTab m b) : BitTab M b :=
  ⟨LiveObj.frame hF hb h.1, fun i hi => by rw [cellValAt_frame hF hb]; exact h.2 i hi⟩

theorem CountTab.frame {b : BlockId} (hb : b ∉ Bs) (h : CountTab m b) : CountTab M b :=
  ⟨LiveObj.frame hF hb h.1, fun j hj => by rw [cellValAt_frame hF hb]; exact h.2 j hj⟩

/-- **The tables across a frame** apart from the kept blocks, with `next`
not lowered. -/
theorem AllTables.frame (hap : ∀ b ∈ Bs, b ∉ keptBlocks S)
    (hfn : ∀ b ∈ Bs, ∀ blk, m.blocks b = some blk → ∀ u f, blk.kind ≠ .function (some u) f)
    (hn : m.next ≤ M.next) (h : AllTables S m) : AllTables S M := by
  have hc : ∀ b ∈ constBlocks S, b ∉ Bs := fun b hb h' =>
    hap b h' (List.mem_append_left _ (List.mem_append_right _ hb))
  have hu : ∀ u, u < 3 → ∀ x ∈ ["bit", "leftbit", "bytecount"], S.blk u x ∈ constBlocks S := fun u hu x hx => by
    unfold constBlocks
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨u, List.mem_range.2 hu, List.mem_map.2 ⟨x, hx, rfl⟩⟩)
  refine ⟨fun u hu' => ⟨BitTab.frame hF (hc _ (hu u hu' _ (by simp))) (h.1 u hu').1,
    (h.1 u hu').2.1.of_blocks (hF _ (hc _ (hu u hu' _ (by simp)))),
    CountTab.frame hF (hc _ (hu u hu' _ (by simp))) (h.1 u hu').2.2⟩, fun b hb => ?_, fun b hb => ?_,
    fun u p f hp hb => ?_⟩
  · exact Nat.lt_of_lt_of_le (h.2.1 b hb) hn
  · rw [hF b (hc b hb)]; exact h.2.2.1 b hb
  · obtain ⟨blk, hg, ha, hk⟩ := h.2.2.2 u p f hp hb
    have hnb : S.blk u f ∉ Bs := fun h' => hfn _ h' blk hg u f hk
    exact ⟨blk, by rw [hF _ hnb]; exact hg, ha, hk⟩

end

omit S in
theorem optionsWritable_ok : writableB optionsPairs = true := by decide +kernel

/-- canonio's `options` is writable at startup (`writable_pairs`). -/
theorem opts_writable_start (hU : L.units = General.units) {m : Mem} (hm : InitMem L m) :
    WritableAt m (S.blk uCanonio optsSym) :=
  writable_pairs S hU hm optionsDef_ok optionsWritable_ok _ (List.mem_singleton_self _)

/-- **`AllTables` at `densenauty`'s call**: from the startup memory, across
`main`'s prefix (`startStatics_kept`'s write set), `next` not lowered. -/
theorem allTables_kept (hU : L.units = General.units) {m₀ M : Mem} (hm : InitMem L m₀) {Bs : List BlockId}
    (hF : BlocksFrame m₀ M Bs) (hfr : ∀ b ∈ Bs, b = S.blk uCanonio optsSym ∨ m₀.next ≤ b)
    (hn : m₀.next ≤ M.next) : AllTables S M :=
  AllTables.frame hF (fresh_apart S hm hfr) (fun b hb blk hg u f hk => by
    rcases hfr b hb with rfl | hle
    · have := (opts_writable_start S hU hm blk hg).1; rw [hk] at this; cases this
    · rw [hm.noOther b hle] at hg; cases hg) hn (allTables S hU hm)

/-- info: 'LvccNautyProofs.Top.StartStatics.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms StartStatics.frame

/-- info: 'LvccNautyProofs.Top.CanonOpts.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CanonOpts.frame

/-- info: 'LvccNautyProofs.Top.startStatics_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms startStatics_kept

/-- info: 'LvccNautyProofs.Top.env_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms env_keeps

/-- info: 'LvccNautyProofs.Top.allTables_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms allTables_kept

end LvccNautyProofs.Top

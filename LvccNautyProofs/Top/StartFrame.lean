/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.StateFrame
import LvccNautyProofs.Top.StaticApart
import LvccNautyProofs.Top.Unshared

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
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.NautyCanonIO LvccNautyProofs.Spec LvccNautyProofs.C

variable {L : Linked} (S : NautyLink L)

/-- The blocks `StartStatics` reads: the statics, the constant blocks
(`nauty_kill_request` among them) and `dispatch_graph`. -/
def keptBlocks : List BlockId := staticBlocks S ++ constBlocks S ++ [S.blk uNaugraph "dispatch_graph"]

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
      dyns := fun e he => by
        have hd := h.dyns e he
        simp only [dynTable, Dyns.none, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> exact CellsAt.frame hF (hs (_, _) (by decide)) hd
      dnwork := CellsAt.frame hF (hs (2, "dnwork_sz") (by decide)) h.dnwork
      kill := VolIntAt.frame hF hkill h.kill
      killAddr := fun blk hb => h.killAddr blk (by rw [← hF _ hkill]; exact hb)
      tcnode0 := NullAt.frame hF (hs (0, "tcnode0") (by decide)) h.tcnode0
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

/-- info: 'LvccNautyProofs.Top.StartStatics.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms StartStatics.frame

/-- info: 'LvccNautyProofs.Top.CanonOpts.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CanonOpts.frame

/-- info: 'LvccNautyProofs.Top.startStatics_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms startStatics_kept

end LvccNautyProofs.Top

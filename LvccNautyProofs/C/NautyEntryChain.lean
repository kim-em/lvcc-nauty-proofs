/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.NautyEntryStores
import LvccNautyProofs.Top.StaticApart

/-!
# `nauty()`'s entry: the proved stretches between the open lines

The entry segments (`NautyEntry`, `NautyEntryStores`, `PtrTests`) chained
into one Reach lemma per stretch the pinned rules cover, each ending at
the first open line (a hole between stretches):

* `stretch265`: 265-272 (`reach_265`, `seg272`), then 274;
* `stretch279`: 279-349 (`reach_279`, `seg289`), then 351;
* `stretch374`: 374-392 (`seg374`, the end of 364's block, `seg380`,
  `optCopiesA`), then 393; the statics' blocks apart by `staticBlocks_nodup`
  (`blkS_ne`) and the options block apart from them by `ArgsApart`
  (`blkS_apart`).

The other stretches are single segments already: 400-411 (`optCopiesB`,
then 421), 470-476 (`seg470`, then 477), 478-482 (`seg478`, then 488),
489-494 (`seg489`, then 495).

`seg289_premises`: DensenautySpec's `1 ≤ n ≤ nMax`, with `m_arg = mw n`
and `n_arg = n`, give `seg289`'s numeric premises.
-/

namespace LvccNautyProofs.C.NautyEntry
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run TrackerTheorems.NautyCanonIO LvccNautyProofs LvccNautyProofs.Spec LvccNautyProofs.C.Statics
  LvccNautyProofs.C.PtrTests

/-! ### Transfers -/

theorem liveAt_blocks {m m' : Mem} {b : BlockId} (he : m'.blocks b = m.blocks b) {sz al : Nat}
    (h : LiveAt m b sz al) : LiveAt m' b sz al := by
  obtain ⟨blk, h1, h2⟩ := h; exact ⟨blk, he.trans h1, h2⟩

theorem cellsAt_blocks {m m' : Mem} {b : BlockId} (he : m'.blocks b = m.blocks b) {off w : Nat} {sg : Bool}
    {cs : List Int} (h : CellsAt m b off w sg cs) : CellsAt m' b off w sg cs := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨liveAt_blocks he h1, fun i hi => ?_⟩
  have := h2 i hi; unfold cellValAt at this ⊢; rw [he]; exact this

theorem ptrAt_blocks {m m' : Mem} {b : BlockId} (he : m'.blocks b = m.blocks b) {off : Nat} {q : Ptr}
    (h : PtrAt m b off q) : PtrAt m' b off q := by
  unfold PtrAt at h ⊢; rw [ptrCellAt_blocks he]; exact h

theorem nullAt_blocks {m m' : Mem} {b : BlockId} (he : m'.blocks b = m.blocks b) {off : Nat}
    (h : NullAt m b off) : NullAt m' b off :=
  h.elim (fun h => .inl (ptrAt_blocks he h)) (fun h => .inr (cellsAt_blocks he h))

/-- canonio's options, read only through their block. -/
theorem CanonOpts.blocks {L : Linked} {NL : NautyLink L} {m m' : Mem} {b : BlockId}
    (he : m'.blocks b = m.blocks b) (h : CanonOpts NL m b) : CanonOpts NL m' b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
    h22⟩ := h
  exact ⟨liveAt_blocks he h1, cellsAt_blocks he h2, cellsAt_blocks he h3, cellsAt_blocks he h4,
    cellsAt_blocks he h5, cellsAt_blocks he h6, cellsAt_blocks he h7, cellsAt_blocks he h8, nullAt_blocks he h9,
    nullAt_blocks he h10, nullAt_blocks he h11, nullAt_blocks he h12, nullAt_blocks he h13, nullAt_blocks he h14,
    nullAt_blocks he h15, cellsAt_blocks he h16, cellsAt_blocks he h17, cellsAt_blocks he h18,
    cellsAt_blocks he h19, ptrAt_blocks he h20, cellsAt_blocks he h21, nullAt_blocks he h22⟩

/-- A `Wc` from a condition's observed memory is one from its base. -/
theorem Wc.ofAddCons {m₀ m : Mem} {cs : List PlaceCon} {ws : List (BlockId × Cell)} (h : Wc (addCons m₀ cs) m ws) :
    Wc m₀ m ws :=
  ⟨h.next, AttrsFrame.trans (attrsFrame_addCons m₀ cs) h.attrs, h.keep, h.vals, fun b sz al hb => h.objB b sz al hb⟩

/-- **Two runs of writes**, the second's blocks apart from the first's. -/
theorem Wc.trans {m₀ m₁ m₂ : Mem} {ws₁ ws₂ : List (BlockId × Cell)} (h₁ : Wc m₀ m₁ ws₁) (h₂ : Wc m₁ m₂ ws₂)
    (hd : ∀ e ∈ ws₁, e.1 ∉ ws₂.map Prod.fst) : Wc m₀ m₂ (ws₂ ++ ws₁) := by
  refine ⟨h₂.next.trans h₁.next, AttrsFrame.trans h₁.attrs h₂.attrs, fun b hb => ?_, fun e he => ?_,
    fun b sz al hb => h₂.objB b sz al (h₁.objB b sz al hb)⟩
  · simp only [List.map_append, List.mem_append, not_or] at hb
    exact (h₂.keep b hb.1).trans (h₁.keep b hb.2)
  · rcases List.mem_append.mp he with he | he
    · exact h₂.vals e he
    · exact (h₁.vals e he).blocks (h₂.keep _ (hd e he))

theorem StaticsOK.wc {L : Linked} {NL : NautyLink L} {A : Act} {m₀ m : Mem} {K : BlockId → Prop} {bo : BlockId}
    {xs : List String} {ws : List (BlockId × Cell)} (hW : Wc m₀ m ws)
    (hd : ∀ x ∈ xs, NL.blk uNauty x ∉ ws.map Prod.fst) (h : StaticsOK NL A m₀ K bo xs) :
    StaticsOK NL A m K bo xs where
  sok x hx := hW.sok (h.sok x hx)
  int x hx := let ⟨w, hw⟩ := h.int x hx; ⟨w, hW.intAt (hd x hx) hw⟩
  notK := h.notK
  inj := h.inj
  apart := h.apart

/-- A pointer local's cell, from its slot's value. -/
theorem Fr.ptrCell {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} (hF : Fr L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) (hlay : s.lay = .ptr) {q : Ptr} (hv : s.v = .ptr q) {t : QualType}
    (hlo : LayOK L A t .ptr) : ptrCellAt M s.b 0 8 = some q := by
  have h1 := FrB.ptrVal (t := t) (t' := t) (l₁ := default) (l₂ := default) (f₁ := false) (f₂ := false) (rp := [])
    (c := .rvalue) hF hl hlay hv hlo
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have h := hF.base.slots s hs
  simpa [VerifiedCC.Logic.ptrVal, readPtr, hlo.1, h.vol, refBlock, h.loc, hlo.2] using h1

/-! ### The statics' blocks apart (`Top.StaticApart`) -/

theorem inj_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, x, hx, _, _, _ => absurd hx (List.not_mem_nil)
  | a :: l, h, x, hx, y, hy, he => by
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 hx with ex | hx' <;> rcases List.mem_cons.1 hy with ey | hy'
    · rw [ex, ey]
    · subst ex; exact absurd (he ▸ List.mem_map_of_mem hy') h1
    · subst ey; exact absurd (he.symm ▸ List.mem_map_of_mem hx') h1
    · exact inj_of_nodup_map h2 x hx' y hy' he

/-- **Two of `nauty.c`'s statics have distinct blocks** (`staticBlocks_nodup`). -/
theorem blkS_ne {L : Linked} (NL : NautyLink L) {x y : String} (hx : (0, x) ∈ Top.staticPairs)
    (hy : (0, y) ∈ Top.staticPairs) (hxy : x ≠ y) : NL.blk uNauty x ≠ NL.blk uNauty y := by
  intro he
  have hn := Top.staticBlocks_nodup NL
  rw [Top.staticBlocks_eq] at hn
  exact hxy (Prod.mk.inj (inj_of_nodup_map (f := fun q => NL.blk q.1 q.2) hn _ hx _ hy he)).2

/-- A block not among the statics' is apart from each. -/
theorem blkS_apart {L : Linked} (NL : NautyLink L) {bo : BlockId} (hbo : bo ∉ staticBlocks NL) {x : String}
    (hx : (0, x) ∈ Top.staticPairs) : bo ≠ NL.blk uNauty x := fun e =>
  hbo (by rw [Top.staticBlocks_eq]; exact List.mem_map.2 ⟨_, hx, e.symm⟩)

/-! ### seg289's premises from `DensenautySpec` -/

/-- **seg289's numbers**: DensenautySpec's `1 ≤ n ≤ nMax` (`nMax = 2^23`),
with `m_arg = mw n` and `n_arg = n` (densenauty passes its `m` and `n`). -/
theorem seg289_premises {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ nMax) :
    0 < (n : Int) ∧ (n : Int) ≤ 64 * mw n ∧ (n : Int) ≤ 2000000000 ∧ mw n ≤ 31250001 := by
  simp only [mw, TrackerTheorems.Graphs.words, nMax] at h2 ⊢
  omega

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-! ### 265-272 -/

/-- **265-272**: `options->dispatch` is `dg`, not `NULL`, then
`dispatch = *(options->dispatch);` copies `dg`'s 88 bytes `bs`. Then 274. -/
theorem stretch265 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (NL : NautyLink L)
    (hF : Fr L m₀ A S M) (hu : L.units[A.unit]? = some nauty) (hK : ∀ b, K b → b < m₀.next)
    {sl : Slot} (hl : look S "options" = some sl) (hlay : sl.lay = .ptr) (hlo : LayOK L A nau.ty0 .ptr)
    {ob : BlockId} (hv : sl.v = .ptr (.blk ob 0 .whole)) (hob : ob < m₀.next) (hL : LiveObj m₀ ob 128)
    {dg : BlockId} (hp : PtrAt m₀ ob 104 (.blk dg 0 .whole)) (hda : m₀.isAlive dg) (hdb : dg < m₀.next)
    (hdr : ReadAt m₀ dg 0 88 8) {bs : List AByte} (hbs : bytesAt m₀ dg 0 88 = some bs)
    (hsd : SOK L A nauty m₀ "dispatch" (NL.blk uNauty "dispatch")) (hod : ObjB m₀ (NL.blk uNauty "dispatch") 88 8)
    (hne : NL.blk uNauty "dispatch" ≠ dg) (hKd : ¬ K (NL.blk uNauty "dispatch"))
    (p : Nat → SrcPos) (hI : I (.stmt (nau.L265 p) k A stk M, log))
    (h : ∀ m' M', Fr L m' A S M' → Wc m₀ m' [(NL.blk uNauty "dispatch", .bytes 0 bs)] →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L265 p) k A stk M, log) := by
  refine reach_265 hIK hT hF hu hl hlo (Fr.ptrCell hF hl hlay hv hlo) hob hL hp hda hdb hK p hI ?_
  intro cs M' hF' hK' hI'
  exact seg272 hIK hT NL hF' hu hK' hl hlo (Fr.ptrCell hF' hl hlay hv hlo) hob hL hp hdb hdr hbs
    (hsd.of (attrsFrame_addCons m₀ cs) rfl) hod hne hKd p hI' fun m' M'' hF'' hW hI'' => h m' M'' hF'' hW.ofAddCons hI''

/-! ### 279-349 -/

/-- **279-349**: the four `dispatch` fields are live functions (279),
then `seg289`: the size checks and `n_arg == 0` false, `m = m_arg;
n = n_arg;`. Then 351. -/
theorem stretch279 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (NL : NautyLink L)
    (hF : Fr L m₀ A S M) (hu : L.units[A.unit]? = some nauty) (hK : ∀ b, K b → b < m₀.next)
    {bd : BlockId} (hsd : SOK L A nauty m₀ "dispatch" bd) (hLd : LiveObj m₀ bd 88) {f₁ f₂ f₃ f₄ : BlockId}
    (hp₁ : PtrAt m₀ bd 24 (.blk f₁ 0 .whole)) (ha₁ : m₀.isAlive f₁) (hb₁ : f₁ < m₀.next)
    (hp₂ : PtrAt m₀ bd 16 (.blk f₂ 0 .whole)) (ha₂ : m₀.isAlive f₂) (hb₂ : f₂ < m₀.next)
    (hp₃ : PtrAt m₀ bd 48 (.blk f₃ 0 .whole)) (ha₃ : m₀.isAlive f₃) (hb₃ : f₃ < m₀.next)
    (hp₄ : PtrAt m₀ bd 40 (.blk f₄ 0 .whole)) (ha₄ : m₀.isAlive f₄) (hb₄ : f₄ < m₀.next)
    {sm : Slot} (hlm : look S "m_arg" = some sm) (hlaym : sm.lay = .int 4 true 4) {mv : Int} (hvm : sm.v = .int mv)
    {sn : Slot} (hln : look S "n_arg" = some sn) (hlayn : sn.lay = .int 4 true 4) {nv : Int} (hvn : sn.v = .int nv)
    (hn1 : 0 < nv) (hn2 : nv ≤ 64 * mv) (hn3 : nv ≤ 2000000000) (hm : mv ≤ 31250001)
    (hsm : SOK L A nauty m₀ "m" (NL.blk uNauty "m")) (hom : ObjB m₀ (NL.blk uNauty "m") 4 4)
    (hsn : SOK L A nauty m₀ "n" (NL.blk uNauty "n")) (hon : ObjB m₀ (NL.blk uNauty "n") 4 4)
    (hKm : ¬ K (NL.blk uNauty "m")) (hKn : ¬ K (NL.blk uNauty "n"))
    (p : Nat → SrcPos) {rest : List Stmt}
    (hI : I (.stmt (nau.L279 p) (.seq (nau.L289 p :: nau.L296 p :: nau.L318 p :: nau.L348 p :: nau.L349 p :: rest)
      k) A stk M, log))
    (h : ∀ m' M', Fr L m' A S M' →
      Wc m₀ m' [(NL.blk uNauty "n", .num 0 4 true nv), (NL.blk uNauty "m", .num 0 4 true mv)] →
      I (.stmt .null (.seq rest k) A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null (.seq rest k) A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L279 p) (.seq (nau.L289 p :: nau.L296 p :: nau.L318 p :: nau.L348 p ::
      nau.L349 p :: rest) k) A stk M, log) := by
  refine reach_279 hIK hT hF hu hsd hLd hp₁ ha₁ hb₁ hp₂ ha₂ hb₂ hp₃ ha₃ hb₃ hp₄ ha₄ hb₄ hK p hI ?_
  intro cs M' hF' hK' hI'
  refine reach_nullSeq hIK hI' fun hI' => ?_
  have ha := attrsFrame_addCons m₀ cs
  exact seg289 hIK hT NL hF' hu hK' hlm hlaym hvm hln hlayn hvn hn1 hn2 hn3 hm (hsm.of ha rfl) hom
    (hsn.of ha rfl) hon (blkS_ne NL (by decide) (by decide) (by decide)) hKm hKn p hI' fun m' M'' hF'' hW hI'' => h m' M'' hF'' hW.ofAddCons hI''

/-! ### 374-392 -/

/-- **374-392**, the blocks' distinctness given (`stretch374` derives it): `alloc_m = m; tcnode0.next = NULL;` (`seg374`, the end
of 364's block), `orbits = orbits_arg; stats = stats_arg;` (`seg380`),
then the option copies 383-392 (`optCopiesA`). Then 393. -/
theorem stretch374_of (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (NL : NautyLink L)
    (hF : Fr L m₀ A S M) (hu : L.units[A.unit]? = some nauty) (hK : ∀ b, K b → b < m₀.next)
    (hsm : SOK L A nauty m₀ "m" (NL.blk uNauty "m")) {mv : Int} (him : IntAt m₀ (NL.blk uNauty "m") 0 mv)
    (hmv : -2 ^ 31 ≤ mv ∧ mv < 2 ^ 31)
    (hsa : SOK L A nauty m₀ "alloc_m" (NL.blk uNauty "alloc_m")) (hoa : ObjB m₀ (NL.blk uNauty "alloc_m") 4 4)
    (hst : SOK L A nauty m₀ "tcnode0" (NL.blk uNauty "tcnode0")) (hot : ObjB m₀ (NL.blk uNauty "tcnode0") 16 8)
    (hat : NL.blk uNauty "alloc_m" ≠ NL.blk uNauty "tcnode0")
    (hKa : ¬ K (NL.blk uNauty "alloc_m")) (hKt : ¬ K (NL.blk uNauty "tcnode0"))
    {so : Slot} (hlo : look S "orbits_arg" = some so) (hlayo : so.lay = .ptr) {qo : Ptr} (hvo : so.v = .ptr qo)
    {ss : Slot} (hls : look S "stats_arg" = some ss) (hlays : ss.lay = .ptr) {qs : Ptr} (hvs : ss.v = .ptr qs)
    (hso : SOK L A nauty m₀ "orbits" (NL.blk uNauty "orbits")) (hoo : ObjB m₀ (NL.blk uNauty "orbits") 8 8)
    (hss : SOK L A nauty m₀ "stats" (NL.blk uNauty "stats")) (hos : ObjB m₀ (NL.blk uNauty "stats") 8 8)
    (hne : NL.blk uNauty "orbits" ≠ NL.blk uNauty "stats")
    (hKo : ¬ K (NL.blk uNauty "orbits")) (hKs : ¬ K (NL.blk uNauty "stats"))
    (hd₁ : ∀ x ∈ ["alloc_m", "tcnode0"], ∀ y ∈ ["orbits", "stats"], NL.blk uNauty x ≠ NL.blk uNauty y)
    {sl : Slot} (hl : look S "options" = some sl) (hlay : sl.lay = .ptr) {bo : BlockId}
    (hv : sl.v = .ptr (.blk bo 0 .whole)) (hbo : bo < m₀.next) (hopt : CanonOpts NL m₀ bo)
    (hboW : ∀ x ∈ ["alloc_m", "tcnode0", "orbits", "stats"], bo ≠ NL.blk uNauty x)
    (hsA : StaticsOK NL A m₀ K bo statA)
    (hdA : ∀ x ∈ statA, ∀ y ∈ ["alloc_m", "tcnode0", "orbits", "stats"], NL.blk uNauty x ≠ NL.blk uNauty y)
    (p : Nat → SrcPos) {rest : List Stmt}
    (hI : I (.stmt (nau.L374 p) (.seq [nau.L375 p] (.endBlock [] (.seq (nau.L380 p :: nau.L381 p :: nauB.L383 p ::
      nauB.L384 p :: nauB.L385 p :: nauB.L386 p :: nauB.L387 p :: nauB.L388 p :: nauB.L389_2 p :: nauB.L390 p ::
      nauB.L391_2 p :: rest) k))) A stk M, log))
    (h : ∀ m₂ m₃ M', Fr L m₃ A S M' →
      Wc m₀ m₂ [(NL.blk uNauty "stats", .ptr 0 qs), (NL.blk uNauty "orbits", .ptr 0 qo),
        (NL.blk uNauty "tcnode0", .ptr 0 (.addr 0)), (NL.blk uNauty "alloc_m", .num 0 4 true mv)] →
      Wr m₂ m₃ (valsA NL) →
      I (.stmt .null (.seq rest k) A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null (.seq rest k) A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L374 p) (.seq [nau.L375 p] (.endBlock [] (.seq (nau.L380 p :: nau.L381 p ::
      nauB.L383 p :: nauB.L384 p :: nauB.L385 p :: nauB.L386 p :: nauB.L387 p :: nauB.L388 p :: nauB.L389_2 p ::
      nauB.L390 p :: nauB.L391_2 p :: rest) k))) A stk M, log) := by
  refine seg374 hIK hT NL hF hu hK hsm him hmv hsa hoa hst hot hat hKa hKt p hI ?_
  intro m₁ M₁ hF₁ hW₁ hI₁
  refine reach_nullSeqEnd hIK hI₁ fun hI₁ => ?_
  refine reach_vcg_endNil hIK hI₁ fun hI₁ => ?_
  refine reach_nullSeq hIK hI₁ fun hI₁ => ?_
  have hK₁ : ∀ b, K b → b < m₁.next := by rw [hW₁.next]; exact hK
  have hn₁ : ∀ x ∈ ["orbits", "stats"], NL.blk uNauty x ∉ [(NL.blk uNauty "tcnode0", Cell.ptr 0 (.addr 0)),
      (NL.blk uNauty "alloc_m", Cell.num 0 4 true mv)].map Prod.fst := by
    intro x hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun e => hd₁ "tcnode0" (by simp) x hx e.symm, fun e => hd₁ "alloc_m" (by simp) x hx e.symm⟩
  refine seg380 hIK hT NL hF₁ hu hK₁ hlo hlayo hvo hls hlays hvs (hW₁.sok hso) (hW₁.objB _ _ _ hoo) (hW₁.sok hss)
    (hW₁.objB _ _ _ hos) hne hKo hKs p hI₁ ?_
  intro m₂ M₂ hF₂ hW₂ hI₂
  have hW := hW₁.trans hW₂ (by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
    rcases he with rfl | rfl
    · exact ⟨hd₁ "tcnode0" (by simp) "stats" (by simp), hd₁ "tcnode0" (by simp) "orbits" (by simp)⟩
    · exact ⟨hd₁ "alloc_m" (by simp) "stats" (by simp), hd₁ "alloc_m" (by simp) "orbits" (by simp)⟩)
  simp only [List.cons_append, List.nil_append] at hW
  have hkeys : ∀ x ∈ statA, NL.blk uNauty x ∉ [(NL.blk uNauty "stats", Cell.ptr 0 qs),
      (NL.blk uNauty "orbits", Cell.ptr 0 qo), (NL.blk uNauty "tcnode0", Cell.ptr 0 (.addr 0)),
      (NL.blk uNauty "alloc_m", Cell.num 0 4 true mv)].map Prod.fst := by
    intro x hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hdA x hx "stats" (by simp), hdA x hx "orbits" (by simp), hdA x hx "tcnode0" (by simp),
      hdA x hx "alloc_m" (by simp)⟩
  have hbo₂ : bo ∉ [(NL.blk uNauty "stats", Cell.ptr 0 qs),
      (NL.blk uNauty "orbits", Cell.ptr 0 qo), (NL.blk uNauty "tcnode0", Cell.ptr 0 (.addr 0)),
      (NL.blk uNauty "alloc_m", Cell.num 0 4 true mv)].map Prod.fst := by
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hboW "stats" (by simp), hboW "orbits" (by simp), hboW "tcnode0" (by simp), hboW "alloc_m" (by simp)⟩
  refine reach_nullSeq hIK hI₂ fun hI₂ => ?_
  exact optCopiesA hIK hT NL hF₂ hu (by rw [hW.next]; exact hK) hl hlay hv (by rw [hW.next]; exact hbo)
    (CanonOpts.blocks (hW.keep bo hbo₂) hopt) (hsA.wc hW hkeys) p hI₂ fun m₃ M₃ hF₃ hWr hI₃ => h m₂ m₃ M₃ hF₃ hW hWr hI₃

/-- **374-392**: `stretch374_of`, the statics' distinctness from
`staticBlocks_nodup` and the options block `bo` apart from them
(`ArgsApart`). -/
theorem stretch374 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (NL : NautyLink L)
    (hF : Fr L m₀ A S M) (hu : L.units[A.unit]? = some nauty) (hK : ∀ b, K b → b < m₀.next)
    (hsm : SOK L A nauty m₀ "m" (NL.blk uNauty "m")) {mv : Int} (him : IntAt m₀ (NL.blk uNauty "m") 0 mv)
    (hmv : -2 ^ 31 ≤ mv ∧ mv < 2 ^ 31)
    (hsa : SOK L A nauty m₀ "alloc_m" (NL.blk uNauty "alloc_m")) (hoa : ObjB m₀ (NL.blk uNauty "alloc_m") 4 4)
    (hst : SOK L A nauty m₀ "tcnode0" (NL.blk uNauty "tcnode0")) (hot : ObjB m₀ (NL.blk uNauty "tcnode0") 16 8)
    (hKa : ¬ K (NL.blk uNauty "alloc_m")) (hKt : ¬ K (NL.blk uNauty "tcnode0"))
    {so : Slot} (hlo : look S "orbits_arg" = some so) (hlayo : so.lay = .ptr) {qo : Ptr} (hvo : so.v = .ptr qo)
    {ss : Slot} (hls : look S "stats_arg" = some ss) (hlays : ss.lay = .ptr) {qs : Ptr} (hvs : ss.v = .ptr qs)
    (hso : SOK L A nauty m₀ "orbits" (NL.blk uNauty "orbits")) (hoo : ObjB m₀ (NL.blk uNauty "orbits") 8 8)
    (hss : SOK L A nauty m₀ "stats" (NL.blk uNauty "stats")) (hos : ObjB m₀ (NL.blk uNauty "stats") 8 8)
    (hKo : ¬ K (NL.blk uNauty "orbits")) (hKs : ¬ K (NL.blk uNauty "stats"))
    {sl : Slot} (hl : look S "options" = some sl) (hlay : sl.lay = .ptr) {bo : BlockId}
    (hv : sl.v = .ptr (.blk bo 0 .whole)) (hbo : bo < m₀.next) (hopt : CanonOpts NL m₀ bo)
    (hboS : bo ∉ staticBlocks NL) (hsA : StaticsOK NL A m₀ K bo statA)
    (p : Nat → SrcPos) {rest : List Stmt}
    (hI : I (.stmt (nau.L374 p) (.seq [nau.L375 p] (.endBlock [] (.seq (nau.L380 p :: nau.L381 p :: nauB.L383 p ::
      nauB.L384 p :: nauB.L385 p :: nauB.L386 p :: nauB.L387 p :: nauB.L388 p :: nauB.L389_2 p :: nauB.L390 p ::
      nauB.L391_2 p :: rest) k))) A stk M, log))
    (h : ∀ m₂ m₃ M', Fr L m₃ A S M' →
      Wc m₀ m₂ [(NL.blk uNauty "stats", .ptr 0 qs), (NL.blk uNauty "orbits", .ptr 0 qo),
        (NL.blk uNauty "tcnode0", .ptr 0 (.addr 0)), (NL.blk uNauty "alloc_m", .num 0 4 true mv)] →
      Wr m₂ m₃ (valsA NL) →
      I (.stmt .null (.seq rest k) A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null (.seq rest k) A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (nau.L374 p) (.seq [nau.L375 p] (.endBlock [] (.seq (nau.L380 p :: nau.L381 p ::
      nauB.L383 p :: nauB.L384 p :: nauB.L385 p :: nauB.L386 p :: nauB.L387 p :: nauB.L388 p :: nauB.L389_2 p ::
      nauB.L390 p :: nauB.L391_2 p :: rest) k))) A stk M, log) := by
  have hW : ∀ x ∈ ["alloc_m", "tcnode0", "orbits", "stats"], (0, x) ∈ Top.staticPairs := by decide
  have hA : ∀ x ∈ statA, (0, x) ∈ Top.staticPairs := by decide
  have hW₁ : ∀ x ∈ ["alloc_m", "tcnode0"], (0, x) ∈ Top.staticPairs := by decide
  have hW₂ : ∀ x ∈ ["orbits", "stats"], (0, x) ∈ Top.staticPairs := by decide
  refine stretch374_of hIK hT NL hF hu hK hsm him hmv hsa hoa hst hot (blkS_ne NL (by decide) (by decide) (by decide))
    hKa hKt hlo hlayo hvo hls hlays hvs hso hoo hss hos (blkS_ne NL (by decide) (by decide) (by decide)) hKo hKs
    (fun x hx y hy => blkS_ne NL (hW₁ x hx) (hW₂ y hy) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide))
    hl hlay hv hbo hopt (fun x hx => blkS_apart NL hboS (hW x hx)) hsA
    (fun x hx y hy => blkS_ne NL (hA x hx) (hW y hy) (by
      simp only [statA, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        decide)) p hI h

end

/-- info: 'LvccNautyProofs.C.NautyEntry.stretch265' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stretch265
/-- info: 'LvccNautyProofs.C.NautyEntry.stretch279' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stretch279
/-- info: 'LvccNautyProofs.C.NautyEntry.stretch374' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stretch374
/-- info: 'LvccNautyProofs.C.NautyEntry.stretch374_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stretch374_of
/-- info: 'LvccNautyProofs.C.NautyEntry.seg289_premises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg289_premises

end LvccNautyProofs.C.NautyEntry

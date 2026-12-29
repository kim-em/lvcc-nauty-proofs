/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Specs

/-!
# The search state across a store elsewhere

`BlocksFrame m M X`: `M` is `m` on every block outside `X`. Every
predicate of Spec/Mem and Spec/State reading only blocks outside `X`, and
no pointer's meaning, then holds of `M` when it holds of `m` (`*.frame`).
A pointer cell's `PtrToAt` also depends on what memory makes of an
ambiguous pointer (`Mem.norm`), which a heap access may commit; it is
carried by `PtrsFrame`, which the callers discharge with PR3d's
`HeapFrame` lemmas.

`NautyState.frameRecover` puts it together for `recover`: `ptn` and five
level statics are written, and everything else of the search state is
kept.
-/

namespace LvccNautyProofs.C

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LvccNautyProofs.Spec

/-- **`M` is `m` on every block outside `X`**: what a store elsewhere keeps,
and a commit of an ambiguous pointer too (it changes no block). -/
def BlocksFrame (m M : Mem) (X : List BlockId) : Prop := ∀ b, b ∉ X → M.blocks b = m.blocks b

/-- **The pointer cells kept**: every `PtrToAt` of a cell outside `X` holds
again. A store or a `true` commit keeps it under conditions PR3d's
`PtrTo.heapFrame` states, so the callers discharge it there. -/
def PtrsFrame (m M : Mem) (X : List BlockId) : Prop :=
  ∀ slot o b off, slot ∉ X → PtrToAt m slot o b off → PtrToAt M slot o b off

/-- **Every block of `M` was a block of `m` with the same sharing, kind and
type**: what a store (`setMem`) and a commit keep, on every block. -/
def AttrsFrame (m M : Mem) : Prop :=
  ∀ b blk', M.blocks b = some blk' →
    ∃ blk, m.blocks b = some blk ∧ blk'.shared = blk.shared ∧ blk'.kind = blk.kind ∧ blk'.ty = blk.ty

/-- **Every whole pointer cell of `M` was one of `m`'s**: what stores of
integer bytes keep, since a pointer cell's eight bytes are all fragments of
it. -/
def CellsKept (m M : Mem) : Prop :=
  ∀ b off q, ptrCellAt M b off 8 = some q → ptrCellAt m b off 8 = some q

/-- **Every block of `m` is a block of `M` with the same owner, sharing,
exposure, liveness, size, alignment and address**: what a store and a
commit keep (`SFrame.shapeKept`). -/
def ShapeKept (m M : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → ∃ blk', M.blocks b = some blk' ∧ blk'.owner = blk.owner ∧
    blk'.shared = blk.shared ∧ blk'.exposed = blk.exposed ∧ blk'.alive = blk.alive ∧ blk'.size = blk.size ∧
    blk'.align = blk.align ∧ blk'.addr = blk.addr

/-- **A cell holding the literal `.blk b off .whole` points to offset `off`
of `b`** (`PtrTo`'s first disjunct: `Mem.norm` keeps a block pointer). -/
theorem PtrAt.ptrToAt {m : Mem} {slot : BlockId} {o : Nat} {b : BlockId} {off : Nat}
    (h : PtrAt m slot o (.blk b off .whole)) : PtrToAt m slot o b off :=
  ⟨_, h, .inl rfl⟩

section
variable {m M : Mem} {X : List BlockId} (hF : BlocksFrame m M X)
include hF

variable {b : BlockId} (hb : b ∉ X)
include hb

theorem cellValAt_frame (off n : Nat) (s : Bool) (al : Nat) : cellValAt M b off n s al = cellValAt m b off n s al := by
  unfold cellValAt; rw [hF b hb]

theorem ptrCellAt_frame (off al : Nat) : ptrCellAt M b off al = ptrCellAt m b off al := by
  unfold ptrCellAt; rw [hF b hb]

theorem LiveAt.frame {sz al : Nat} (h : LiveAt m b sz al) : LiveAt M b sz al := by
  unfold LiveAt at h ⊢; rw [hF b hb]; exact h

theorem CellsAt.frame {off w : Nat} {sg : Bool} {cs : List Int} (h : CellsAt m b off w sg cs) :
    CellsAt M b off w sg cs :=
  ⟨LiveAt.frame hF hb h.1, fun i hi => by rw [cellValAt_frame hF hb]; exact h.2 i hi⟩

theorem VolIntAt.frame {off : Nat} {v : Int} (h : VolIntAt m b off v) : VolIntAt M b off v := by
  obtain ⟨h1, h2, blk, h3, h4⟩ := h
  exact ⟨LiveAt.frame hF hb h1, h2, blk, by rw [hF b hb]; exact h3, h4⟩

theorem PtrAt.frame {off : Nat} {p : Ptr} (h : PtrAt m b off p) : PtrAt M b off p := by
  unfold PtrAt at h ⊢; rw [ptrCellAt_frame hF hb]; exact h

theorem SetAt.frame {n off : Nat} {s : Hex.GraphIso.Nauty.VSet n} (h : SetAt m n b off s) : SetAt M n b off s := by
  obtain ⟨ws, h1, h2⟩ := h; exact ⟨ws, CellsAt.frame hF hb h1, h2⟩

theorem RowsAt.frame {n off : Nat} {g : Array (Hex.GraphIso.Nauty.VSet n)} (h : RowsAt m n b off g) :
    RowsAt M n b off g :=
  ⟨h.1, fun i hi => SetAt.frame hF hb (h.2 i hi)⟩

theorem NatsAt.frame {off : Nat} {a : Array Nat} (h : NatsAt m b off a) : NatsAt M b off a := by
  obtain ⟨cs, h1, h2⟩ := h; exact ⟨cs, CellsAt.frame hF hb h1, h2⟩

theorem PtnAt.frame {inf off : Nat} {a : Array Nat} (h : PtnAt m inf b off a) : PtnAt M inf b off a := by
  obtain ⟨cs, h1, h2⟩ := h; exact ⟨cs, CellsAt.frame hF hb h1, h2⟩

theorem CellsFrom.frame {w room hi : Nat} {a : Array Int} (h : CellsFrom m b w room hi a) :
    CellsFrom M b w room hi a :=
  ⟨LiveAt.frame hF hb h.1, h.2.1, h.2.2.1, fun i h1 h2 => CellsAt.frame hF hb (h.2.2.2 i h1 h2)⟩

theorem NatsIf.frame {room : Nat} {d : Bool} {a : Array Nat} (h : NatsIf m b room d a) : NatsIf M b room d a := by
  unfold NatsIf at h ⊢
  cases d
  · exact LiveAt.frame hF hb h
  · exact NatsAt.frame hF hb h

theorem RowsBelow.frame {n sr : Nat} {g : Array (Hex.GraphIso.Nauty.VSet n)} (h : RowsBelow m n b sr g) :
    RowsBelow M n b sr g :=
  ⟨LiveAt.frame hF hb h.1, h.2.1, h.2.2.1, fun i hi hs => SetAt.frame hF hb (h.2.2.2 i hi hs)⟩

theorem StoreAt.frame {n : Nat} {autos : Array (Hex.GraphIso.Nauty.VSet n × Hex.GraphIso.Nauty.VSet n)}
    (h : StoreAt m n b autos) : StoreAt M n b autos :=
  fun i hi => ⟨SetAt.frame hF hb (h i hi).1, SetAt.frame hF hb (h i hi).2⟩

theorem NullAt.frame {off : Nat} (h : NullAt m b off) : NullAt M b off := by
  rcases h with h | h
  · exact Or.inl (PtrAt.frame hF hb h)
  · exact Or.inr (CellsAt.frame hF hb h)

theorem HeapLive.frame {nb x : Nat} (h : VCG.HeapLive m b nb x) : VCG.HeapLive M b nb x := by
  unfold VCG.HeapLive at h ⊢; rw [hF b hb]; exact h

theorem NextAt.frame (hP : PtrsFrame m M X) {off : Nat} {c : Option BlockId} (h : NextAt m b off c) :
    NextAt M b off c := by
  cases c with
  | none => exact NullAt.frame hF hb h
  | some c => exact hP _ _ _ _ hb h
end

/-- **An allocated `DYNALLSTAT` array** whose block keeps its attributes
(`hsh`): its statics outside `X`, its pointer still pointing there (`hp`). -/
theorem DynAt.frameSome {m M : Mem} {X : List BlockId} (hF : BlocksFrame m M X) {bp bsz blk : BlockId}
    {w cap : Nat} (hp : PtrToAt m bp 0 blk 0 → PtrToAt M bp 0 blk 0) (hsz : bsz ∉ X)
    (hsh : ∀ b, m.blocks blk = some b → ∃ b', M.blocks blk = some b' ∧ b'.owner = b.owner ∧
      b'.shared = b.shared ∧ b'.exposed = b.exposed ∧ b'.alive = b.alive ∧ b'.size = b.size ∧
      b'.align = b.align ∧ b'.addr = b.addr ∧ b'.kind = b.kind)
    (h : DynAt m bp bsz w (some (blk, cap))) : DynAt M bp bsz w (some (blk, cap)) := by
  obtain ⟨h0, h1, h2, ⟨b, hb, hal, hob, hsz', hag⟩, b₀, hb₀, he⟩ := h
  obtain ⟨b', hb', e1, e2, e3, e4, e5, e6, e7, e8⟩ := hsh b hb
  have hbb : b₀ = b := by rw [hb] at hb₀; cases hb₀; rfl
  subst hbb
  refine ⟨h0, CellsAt.frame hF hsz h1, hp h2, ⟨b', hb', by rw [e4]; exact hal, ?_, by rw [e5]; exact hsz', ?_⟩,
    b', hb', ?_⟩
  · unfold Block.isObject at hob ⊢; rw [e8]; exact hob
  · unfold Spec.BlkAligned at hag ⊢; rw [e6, e7]; exact hag
  · exact ⟨e1 ▸ he.1, e2 ▸ he.2.1, e3 ▸ he.2.2⟩

/-- `DynAt.frameSome`'s attributes, for a block outside the frame's `X`. -/
theorem shape_of_frame {m M : Mem} {X : List BlockId} (hF : BlocksFrame m M X) {blk : BlockId} (hb : blk ∉ X) :
    ∀ b, m.blocks blk = some b → ∃ b', M.blocks blk = some b' ∧ b'.owner = b.owner ∧
      b'.shared = b.shared ∧ b'.exposed = b.exposed ∧ b'.alive = b.alive ∧ b'.size = b.size ∧
      b'.align = b.align ∧ b'.addr = b.addr ∧ b'.kind = b.kind :=
  fun b h => ⟨b, by rw [hF blk hb]; exact h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `DynAt.frameSome`'s attributes, from `ShapeKept` and `AttrsFrame`. -/
theorem shape_of_kept {m M : Mem} (hK : ShapeKept m M) (hA : AttrsFrame m M) {blk : BlockId} :
    ∀ b, m.blocks blk = some b → ∃ b', M.blocks blk = some b' ∧ b'.owner = b.owner ∧
      b'.shared = b.shared ∧ b'.exposed = b.exposed ∧ b'.alive = b.alive ∧ b'.size = b.size ∧
      b'.align = b.align ∧ b'.addr = b.addr ∧ b'.kind = b.kind := by
  intro b h
  obtain ⟨b', h', e1, e2, e3, e4, e5, e6, e7⟩ := hK blk b h
  obtain ⟨b'', h'', -, e8, -⟩ := hA blk b' h'
  rw [h] at h''; cases h''
  exact ⟨b', h', e1, e2, e3, e4, e5, e6, e7, e8⟩

section
variable {L : Linked} (S : NautyLink L) {m M : Mem} {X : List BlockId} (hF : BlocksFrame m M X)
  (hP : PtrsFrame m M X)
include hF hP

theorem ChainAt.frame {tcs : List (BlockId × BlockId)} (h0 : S.blk 0 "tcnode0" ∉ X)
    (hs : ∀ p ∈ tcs, p.1 ∉ X) (h : ChainAt S m tcs) : ChainAt S M tcs := by
  refine ⟨NextAt.frame hF h0 hP h.1, fun i hi => ⟨NextAt.frame hF (hs _ (List.getElem_mem hi)) hP (h.2 i hi).1,
    hP _ _ _ _ (hs _ (List.getElem_mem hi)) (h.2 i hi).2⟩⟩

omit hP in
theorem DispatchAt.frame {n : Nat} (hd : S.blk uNauty "dispatch" ∉ X) (h : DispatchAt S m n) : DispatchAt S M n := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨PtrAt.frame hF hd h1, PtrAt.frame hF hd h2, PtrAt.frame hF hd h3, PtrAt.frame hF hd h4,
    PtrAt.frame hF hd h5, PtrAt.frame hF hd h6, PtrAt.frame hF hd h7, NullAt.frame hF hd h8⟩

/-- The statics `OptionsAt` reads. -/
def optionNames : List String :=
  ["getcanon", "digraph", "writeautoms", "domarkers", "doschreier", "tc_level", "invarproc", "usernodeproc",
    "userautomproc", "userlevelproc", "usercanonproc", "mininvarlevel", "maxinvarlevel", "invararg"]

omit hP in
theorem OptionsAt.frame (ho : ∀ s ∈ optionNames, S.blk uNauty s ∉ X) (h : OptionsAt S m) : OptionsAt S M := by
  have hx : ∀ s, s ∈ optionNames → S.blk uNauty s ∉ X := ho
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ⟨v1, h12⟩, ⟨v2, h13⟩, ⟨v3, h14⟩⟩ := h
  exact ⟨CellsAt.frame hF (hx _ (by decide)) h1, CellsAt.frame hF (hx _ (by decide)) h2,
    CellsAt.frame hF (hx _ (by decide)) h3, CellsAt.frame hF (hx _ (by decide)) h4,
    CellsAt.frame hF (hx _ (by decide)) h5, CellsAt.frame hF (hx _ (by decide)) h6,
    PtrAt.frame hF (hx _ (by decide)) h7, PtrAt.frame hF (hx _ (by decide)) h8,
    PtrAt.frame hF (hx _ (by decide)) h9, PtrAt.frame hF (hx _ (by decide)) h10,
    PtrAt.frame hF (hx _ (by decide)) h11, ⟨v1, CellsAt.frame hF (hx _ (by decide)) h12⟩,
    ⟨v2, CellsAt.frame hF (hx _ (by decide)) h13⟩, ⟨v3, CellsAt.frame hF (hx _ (by decide)) h14⟩⟩
end

/-! ## Separation, from `HeapApart` -/

section
variable {L : Linked} {S : NautyLink L}

theorem inj_of_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l →
    f x = f y → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | a :: l, hnd, x, y, hx, hy, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hx with h1 | hx' <;> rcases List.mem_cons.mp hy with h2 | hy'
    · rw [h1, h2]
    · subst h1; exact absurd ⟨y, hy', he.symm⟩ hnd.1
    · subst h2; exact absurd ⟨x, hx', he⟩ hnd.1
    · exact inj_of_nodup_map hnd.2 hx' hy' he

/-- Unit 0's statics, in `staticBlocks`' order. -/
def statics0 : List String :=
  ["outfile", "dispatch", "m", "n", "g", "canong", "orbits", "stats", "invapplics", "invsuccesses",
    "invarsuclevel", "gca_first", "gca_canon", "noncheaplevel", "allsamelevel", "eqlev_first", "eqlev_canon",
    "comp_canon", "samerows", "canonlevel", "stabvertex", "cosetindex", "needshortprune", "defltwork",
    "defltwork_sz", "workperm", "workperm_sz", "fixedpts", "fixedpts_sz", "firstlab", "firstlab_sz", "canonlab",
    "canonlab_sz", "firstcode", "firstcode_sz", "canoncode", "canoncode_sz", "firsttc", "firsttc_sz", "active",
    "active_sz", "tcnode0", "alloc_m", "workspace", "worktop", "fmptr", "gp", "gens", "getcanon", "digraph",
    "writeautoms", "domarkers", "cartesian", "doschreier", "linelength", "tc_level", "mininvarlevel",
    "maxinvarlevel", "invararg", "usernodeproc", "userautomproc", "userlevelproc", "usercanonproc",
    "invarproc"]

theorem static_mem {s : String} (hs : s ∈ statics0) : S.blk 0 s ∈ staticBlocks S := by
  unfold staticBlocks
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩)))

/-- Two of unit 0's statics of different names are different blocks. -/
theorem static_ne {H : Heap} (hap : HeapApart S H) {s t : String} (hs : s ∈ statics0) (ht : t ∈ statics0)
    (hne : s ≠ t) : S.blk 0 s ≠ S.blk 0 t := by
  have hnd : (statics0.map (S.blk 0)).Nodup := by
    have := hap.2.2.1
    unfold staticBlocks at this
    exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp this).1).1).1
  exact fun h => hne (inj_of_nodup_map hnd hs ht h)

/-- The blocks `recover` writes besides `ptn`. -/
def recNames : List String := ["noncheaplevel", "eqlev_first", "gca_canon", "eqlev_canon", "comp_canon"]

theorem recNames_sub : ∀ s ∈ recNames, s ∈ statics0 := by decide

/-- An entry of `NautyState.dyns`: its statics are unit 0's, not `recover`'s,
and its block is the ghost heap's. -/
theorem dyn_mem {H : Heap} {e : (String × String × Nat) × BlockId} (he : e ∈ nautyDynTable.zip (dynArrs H)) :
    e.1.1 ∈ statics0 ∧ e.1.2.1 ∈ statics0 ∧ e.1.1 ∉ recNames ∧ e.1.2.1 ∉ recNames ∧ e.2 ∈ H.g :: heapBlocks H := by
  simp only [nautyDynTable, dynArrs, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [statics0, recNames, heapBlocks]

/-- A chain block is a block of the ghost heap. -/
theorem chain_heap {H : Heap} {b : BlockId} (hb : b ∈ chainBlocks H.tcells) : b ∈ H.g :: heapBlocks H :=
  List.mem_cons_of_mem _ (List.mem_append_right _ hb)

/-- `HeapLive` from `ShapeKept` and `AttrsFrame`. -/
theorem HeapLive.kept {m M : Mem} (hK : ShapeKept m M) (hA : AttrsFrame m M) {b : BlockId} {nb x : Nat}
    (h : VCG.HeapLive m b nb x) : VCG.HeapLive M b nb x := by
  obtain ⟨blk, hb, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨b', hb', e1, e2, e3, e4, e5, -, e7⟩ := hK b blk hb
  obtain ⟨b'', hb'', -, e8, e9⟩ := hA b b' hb'
  rw [hb] at hb''; cases hb''
  exact ⟨b', hb', by rw [e4]; exact h1, by rw [e5]; exact h2, by rw [e8]; exact h3, by rw [e1]; exact h4,
    by rw [e7]; exact h5, by rw [e3]; exact h6, by rw [e2]; exact h7, by rw [e9]; exact h8⟩

/-- A static not among `recover`'s is not written. -/
theorem static_notin {H : Heap} (hap : HeapApart S H) {s : String} (hs : s ∈ statics0) (hn : s ∉ recNames) :
    S.blk 0 s ∉ H.ptn :: recNames.map (S.blk 0) := by
  intro h
  rcases List.mem_cons.mp h with h | h
  · exact (hap.2.1 H.ptn (by simp [heapBlocks])).1 (h ▸ static_mem hs)
  · obtain ⟨t, ht, he⟩ := List.mem_map.mp h
    exact static_ne hap (recNames_sub t ht) hs (fun e => hn (e ▸ ht)) he

/-- A heap block other than `ptn` is not written. -/
theorem heap_notin {H : Heap} (hap : HeapApart S H) {b : BlockId} (hb : b ∈ H.g :: heapBlocks H) (hne : b ≠ H.ptn) :
    b ∉ H.ptn :: recNames.map (S.blk 0) := by
  intro h
  rcases List.mem_cons.mp h with h | h
  · exact hne h
  · obtain ⟨t, ht, he⟩ := List.mem_map.mp h
    exact (hap.2.1 b hb).1 (he ▸ static_mem (recNames_sub t ht))

/-- A constant block is not written. -/
theorem const_notin {H : Heap} (hap : HeapApart S H) {b : BlockId} (hb : b ∈ constBlocks S) :
    b ∉ H.ptn :: recNames.map (S.blk 0) := by
  intro h
  rcases List.mem_cons.mp h with h | h
  · exact (hap.2.1 H.ptn (by simp [heapBlocks])).2 (h ▸ hb)
  · obtain ⟨t, ht, he⟩ := List.mem_map.mp h
    exact hap.2.2.2 _ (he ▸ static_mem (recNames_sub t ht)) hb

/-- `ptn` is none of the other heap blocks. -/
theorem heap_ne_ptn {H : Heap} (hap : HeapApart S H) :
    H.g ≠ H.ptn ∧ H.lab ≠ H.ptn ∧ H.orbits ≠ H.ptn ∧ H.canong ≠ H.ptn ∧ H.stats ≠ H.ptn ∧ H.active ≠ H.ptn ∧
      H.fixedpts ≠ H.ptn ∧ H.firstcode ≠ H.ptn ∧ H.canoncode ≠ H.ptn ∧ H.firsttc ≠ H.ptn ∧
      H.firstlab ≠ H.ptn ∧ H.canonlab ≠ H.ptn ∧ H.workperm ≠ H.ptn ∧ H.work ≠ H.ptn ∧
      ∀ p ∈ H.tcells, p.1 ≠ H.ptn ∧ p.2 ≠ H.ptn := by
  have h := hap.1
  simp only [heapBlocks, List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append, List.mem_flatMap,
    not_or] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_15 =>
    intro p hp
    obtain ⟨a, c⟩ := p
    exact ⟨fun e => h.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨(a, c), hp, Or.inl e.symm⟩,
      fun e => h.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨(a, c), hp, Or.inr (Or.inl e.symm)⟩⟩
  all_goals (intro e; simp_all)
end

/-! ## `recover`'s frame -/

section
variable {L : Linked} {S : NautyLink L}

/-- **The search state after `recover`'s stores**: `ptn` and the five
level statics hold new values, every other block is as it was, and every
pointer cell outside them still points where it did (`hP`). The stores
allocate nothing (`hn`), which keeps v17's `lt`, and keep the classes (`hR`, for the
store's `workspace`/`fmptr` conjunct). -/
theorem NautyState.frameRecover {m M : Mem} {H : Heap} {inf n : Nat} {ctx : Hex.GraphIso.Nauty.Ctx n}
    {st : Hex.GraphIso.Nauty.Search n} (hs : NautyState S m H inf ctx st) (hap : HeapApart S H)
    (hF : BlocksFrame m M (H.ptn :: recNames.map (S.blk 0)))
    (hP : PtrsFrame m M (H.ptn :: recNames.map (S.blk 0))) (hA : AttrsFrame m M) (hK : ShapeKept m M)
    (hn : m.next ≤ M.next) (hR : M.ambRep = m.ambRep) {p : Array Nat} {nc ef gc : Nat} {ec cc : Int}
    (hp : PtnAt M inf H.ptn 0 p) (hnc : IntAt M (S.blk 0 "noncheaplevel") 0 nc)
    (hef : IntAt M (S.blk 0 "eqlev_first") 0 ef) (hgc : IntAt M (S.blk 0 "gca_canon") 0 gc)
    (hec : IntAt M (S.blk 0 "eqlev_canon") 0 ec) (hcc : IntAt M (S.blk 0 "comp_canon") 0 cc) :
    NautyState S M H inf ctx
      { st with ptn := p, noncheaplevel := nc, eqlevFirst := ef, gcaCanon := gc
                eqlevCanon := ec, compCanon := cc } := by
  have hS : ∀ s, s ∈ statics0 → s ∉ recNames → S.blk 0 s ∉ H.ptn :: recNames.map (S.blk 0) :=
    fun s h1 h2 => static_notin hap h1 h2
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := heap_ne_ptn hap
  have hH : ∀ b, b ∈ H.g :: heapBlocks H → b ≠ H.ptn → b ∉ H.ptn :: recNames.map (S.blk 0) :=
    fun b h1 h2 => heap_notin hap h1 h2
  have hmem : ∀ q ∈ H.tcells, q.1 ∈ H.g :: heapBlocks H ∧ q.2 ∈ H.g :: heapBlocks H := fun q hq =>
    ⟨List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, by simp⟩)),
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, by simp⟩))⟩
  have hcore : ∀ b, b ∈ [H.g, H.lab, H.ptn, H.orbits, H.canong, H.stats, H.active, H.fixedpts, H.firstcode,
      H.canoncode, H.firsttc, H.firstlab, H.canonlab, H.workperm, H.work] → b ∈ H.g :: heapBlocks H := by
    intro b hb
    rcases List.mem_cons.mp hb with h | h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left [H.dw] h))
  have hX := fun b (h1 : b ∈ [H.g, H.lab, H.ptn, H.orbits, H.canong, H.stats, H.active, H.fixedpts, H.firstcode,
      H.canoncode, H.firsttc, H.firstlab, H.canonlab, H.workperm, H.work]) h2 => hH b (hcore b h1) h2
  exact
    { n_eq := CellsAt.frame hF (hS "n" (by decide) (by decide)) hs.n_eq
      m_eq := CellsAt.frame hF (hS "m" (by decide) (by decide)) hs.m_eq
      g := ⟨hP _ _ _ _ (hS "g" (by decide) (by decide)) hs.g.1, RowsAt.frame hF (hX _ (by simp) n1) hs.g.2⟩
      canong := ⟨hP _ _ _ _ (hS "canong" (by decide) (by decide)) hs.canong.1,
        RowsBelow.frame hF (hX _ (by simp) n4) hs.canong.2⟩
      orbits := ⟨hP _ _ _ _ (hS "orbits" (by decide) (by decide)) hs.orbits.1,
        NatsAt.frame hF (hX _ (by simp) n3) hs.orbits.2⟩
      stats := PtrAt.frame hF (hS "stats" (by decide) (by decide)) hs.stats
      defltwork := hP _ _ _ _ (hS "defltwork" (by decide) (by decide)) hs.defltwork
      grpsize := ⟨let ⟨x, hx⟩ := hs.grpsize.1; ⟨x, CellsAt.frame hF (hX _ (by simp) n5) hx⟩,
        let ⟨k, hk, hi⟩ := hs.grpsize.2; ⟨k, hk, CellsAt.frame hF (hX _ (by simp) n5) hi⟩⟩
      lab := NatsAt.frame hF (hX _ (by simp) n2) hs.lab
      ptn := hp
      active := ⟨hP _ _ _ _ (hS "active" (by decide) (by decide)) hs.active.1,
        SetAt.frame hF (hX _ (by simp) n6) hs.active.2⟩
      fixedpts := ⟨hP _ _ _ _ (hS "fixedpts" (by decide) (by decide)) hs.fixedpts.1,
        SetAt.frame hF (hX _ (by simp) n7) hs.fixedpts.2⟩
      firstcode := ⟨hP _ _ _ _ (hS "firstcode" (by decide) (by decide)) hs.firstcode.1,
        CellsFrom.frame hF (hX _ (by simp) n8) hs.firstcode.2⟩
      canoncode := ⟨hP _ _ _ _ (hS "canoncode" (by decide) (by decide)) hs.canoncode.1,
        CellsFrom.frame hF (hX _ (by simp) n9) hs.canoncode.2⟩
      firsttc := ⟨hP _ _ _ _ (hS "firsttc" (by decide) (by decide)) hs.firsttc.1,
        CellsFrom.frame hF (hX _ (by simp) n10) hs.firsttc.2⟩
      firstlab := ⟨hP _ _ _ _ (hS "firstlab" (by decide) (by decide)) hs.firstlab.1,
        NatsIf.frame hF (hX _ (by simp) n11) hs.firstlab.2⟩
      canonlab := ⟨hP _ _ _ _ (hS "canonlab" (by decide) (by decide)) hs.canonlab.1,
        NatsIf.frame hF (hX _ (by simp) n12) hs.canonlab.2⟩
      workperm := ⟨hP _ _ _ _ (hS "workperm" (by decide) (by decide)) hs.workperm.1,
        LiveAt.frame hF (hX _ (by simp) n13) hs.workperm.2⟩
      store := ⟨hP _ _ _ _ (hS "workspace" (by decide) (by decide)) hs.store.1,
        hP _ _ _ _ (hS "worktop" (by decide) (by decide)) hs.store.2.1,
        hP _ _ _ _ (hS "fmptr" (by decide) (by decide)) hs.store.2.2.1, hs.store.2.2.2.1,
        hs.store.2.2.2.2.1, StoreAt.frame hF (hX _ (by simp) n14) hs.store.2.2.2.2.2.1,
        LiveAt.frame hF (hX _ (by simp) n14) hs.store.2.2.2.2.2.2.1,
        fun b₁ b₁' i j s s' h1 h2 => by
          rw [hR]
          exact hs.store.2.2.2.2.2.2.2 b₁ b₁' i j s s'
            (by rwa [ptrCellAt_frame hF (hS "workspace" (by decide) (by decide))] at h1)
            (by rwa [ptrCellAt_frame hF (hS "fmptr" (by decide) (by decide))] at h2)⟩
      samerows := CellsAt.frame hF (hS "samerows" (by decide) (by decide)) hs.samerows
      comp_canon := hcc
      eqlev_first := hef
      eqlev_canon := hec
      gca_first := CellsAt.frame hF (hS "gca_first" (by decide) (by decide)) hs.gca_first
      gca_canon := hgc
      canonlevel := CellsAt.frame hF (hS "canonlevel" (by decide) (by decide)) hs.canonlevel
      noncheaplevel := hnc
      allsamelevel := CellsAt.frame hF (hS "allsamelevel" (by decide) (by decide)) hs.allsamelevel
      cosetindex := CellsAt.frame hF (hS "cosetindex" (by decide) (by decide)) hs.cosetindex
      stabvertex := CellsAt.frame hF (hS "stabvertex" (by decide) (by decide)) hs.stabvertex
      invarsuclevel := let ⟨v, hv⟩ := hs.invarsuclevel
        ⟨v, CellsAt.frame hF (hS "invarsuclevel" (by decide) (by decide)) hv⟩
      invapplics := let ⟨v, hv⟩ := hs.invapplics
        ⟨v, CellsAt.frame hF (hS "invapplics" (by decide) (by decide)) hv⟩
      invsuccesses := let ⟨v, hv⟩ := hs.invsuccesses
        ⟨v, CellsAt.frame hF (hS "invsuccesses" (by decide) (by decide)) hv⟩
      numnodes := CellsAt.frame hF (hX _ (by simp) n5) hs.numnodes
      tctotal := CellsAt.frame hF (hX _ (by simp) n5) hs.tctotal
      canupdates := CellsAt.frame hF (hX _ (by simp) n5) hs.canupdates
      numbadleaves := CellsAt.frame hF (hX _ (by simp) n5) hs.numbadleaves
      numorbits := CellsAt.frame hF (hX _ (by simp) n5) hs.numorbits
      numgenerators := CellsAt.frame hF (hX _ (by simp) n5) hs.numgenerators
      errstatus := CellsAt.frame hF (hX _ (by simp) n5) hs.errstatus
      maxlevel := fun hl => CellsAt.frame hF (hX _ (by simp) n5) (hs.maxlevel hl)
      kill := VolIntAt.frame hF (const_notin hap (by unfold constBlocks; exact List.mem_append_right _ List.mem_cons_self)) hs.kill
      killAddr := fun blk h => hs.killAddr blk (by
        rw [hF _ (const_notin hap (by unfold constBlocks; exact List.mem_append_right _ List.mem_cons_self))] at h
        exact h)
      chain := ChainAt.frame S hF hP (hS "tcnode0" (by decide) (by decide))
        (fun q hq => hH _ (hmem q hq).1 (n15 q hq).1) hs.chain
      dispatch := DispatchAt.frame S hF (hS "dispatch" (by decide) (by decide)) hs.dispatch
      options := OptionsAt.frame S hF (fun s hs' => hS s (by revert s; decide) (by revert s; decide)) hs.options
      tcells := fun q hq => ⟨LiveAt.frame hF (hH _ (hmem q hq).1 (n15 q hq).1) (hs.tcells q hq).1,
        LiveAt.frame hF (hH _ (hmem q hq).2 (n15 q hq).2) (hs.tcells q hq).2⟩
      unshared := fun b hb blk' h => by
        obtain ⟨blk, h1, h2, -, -⟩ := hA b blk' h
        rw [h2]; exact hs.unshared b hb blk h1
      writable := fun b hb blk' h => by
        obtain ⟨blk, h1, -, h3, h4⟩ := hA b blk' h
        have := hs.writable b hb blk h1
        simp only [blockConstFree, blockVolFree] at this ⊢
        rw [h3, h4]; exact this
      lt := fun b hb => Nat.lt_of_lt_of_le (hs.lt b hb) hn
      statsLive := LiveAt.frame hF (hX _ (by simp) n5) hs.statsLive
      chainLive := fun b hb => let ⟨nb, x, hl, hx⟩ := hs.chainLive b hb; ⟨nb, x, HeapLive.kept hK hA hl, hx⟩
      dyns := fun e he => let ⟨cap, h⟩ := hs.dyns e he
        have d := dyn_mem he
        ⟨cap, DynAt.frameSome hF (hP _ _ _ _ (hS _ d.1 d.2.2.1)) (hS _ d.2.1 d.2.2.2.1) (shape_of_kept hK hA) h⟩
      allocM := let ⟨v, hv, h1⟩ := hs.allocM
        ⟨v, CellsAt.frame hF (hS "alloc_m" (by decide) (by decide)) hv, h1⟩ }
end

end LvccNautyProofs.C

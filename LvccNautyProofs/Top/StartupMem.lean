/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Top.StartupFacts
import LvccNautyProofs.Model.MainLoops

/-!
# The statics in a startup memory (WP5, the startup lemma's memory half)

From a startup memory (`C.InitMem`) of a link with `NautyLink` and the six
units, the cells `main`'s precondition names, read off the startup bytes
`Top.StartupFacts` decides:

* `SBlk m b n al bs`: block `b` is a live, volatile-free object of `n` bytes,
  aligned to `al`, holding `bs`. `SBlk.cell` reads an integer cell,
  `SBlk.ptr` a pointer cell, `SBlk.live` the room.
* `static_sblk`: a static `staticOK` accepts has its block `SBlk` (from
  `InitMem.blocks`, `InitBlock` and `Top.startObj_block`).
* `startStatics` (`StartStatics`), `allTables` (`AllTables`), `optionsStart`
  (canonio's options, `CanonOpts` but for `getcanon`, which `main` sets).
* `startBlocks_pos`: every startup block has positive size.
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.NautyCanonIO LvccNautyProofs.Spec

/-! ## A startup block and its cells -/

/-- Block `b` is a live object of `n` bytes, aligned to `al`, with no
volatile bit, holding `bs`. -/
def SBlk (m : Mem) (b : BlockId) (n al : Nat) (bs : List AByte) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ blk.size = n ∧ al ∣ blk.align ∧
    blockVolFree blk = true ∧ ∀ i, blk.contents i = bs.getD i .undef

/-- The `w` bytes of `bs` from `off`. -/
def slice (bs : List AByte) (off w : Nat) : List AByte := (List.range w).map fun i => bs.getD (off + i) .undef

theorem getBytes_of {blk : Block} {bs : List AByte} (hc : ∀ i, blk.contents i = bs.getD i .undef) (off w : Nat) :
    Mem.getBytes blk off w = slice bs off w := by
  simp [Mem.getBytes, slice, hc]

/-- **An integer cell** of `w` bytes at `off`, holding the bytes of `v`. -/
theorem SBlk.cell {m : Mem} {b : BlockId} {n al : Nat} {bs : List AByte} (h : SBlk m b n al bs)
    {off w : Nat} {v : Int} (hw : 0 < w) (hwal : w ∣ al) (hoff : w ∣ off) (hn : off + w ≤ n)
    (hb : slice bs off w = (bytesOfInt w v).map .int) (s : Bool) :
    cellValAt m b off w s w = some (wrapInt s w v) := by
  obtain ⟨blk, hget, hal, hobj, hsz, halign, hvol, hc⟩ := h
  have hok : ReadOK blk off w w := ⟨hw, hal, hobj, hsz ▸ hn, .inl (Nat.dvd_trans hwal halign), hoff, hw, hvol⟩
  simp only [cellValAt, hget, ite_eq_left hok, getBytes_of hc, hb, intsOf_map, Option.map_some,
    intOfBytes_bytesOfInt]

/-- **A pointer cell** at `off`, holding the eight fragments of `p`. -/
theorem SBlk.ptr {m : Mem} {b : BlockId} {n al : Nat} {bs : List AByte} (h : SBlk m b n al bs)
    {off : Nat} {p : Ptr} (hal8 : 8 ∣ al) (hoff : 8 ∣ off) (hn : off + 8 ≤ n)
    (hb : slice bs off 8 = (List.range 8).map fun i => (.frag p i : AByte)) :
    ptrCellAt m b off 8 = some p := by
  obtain ⟨blk, hget, hal, hobj, hsz, halign, hvol, hc⟩ := h
  have hok : ReadOK blk off 8 8 := ⟨by decide, hal, hobj, hsz ▸ hn, .inl (Nat.dvd_trans hal8 halign), hoff, by decide, hvol⟩
  simp only [ptrCellAt, hget, ite_eq_left hok, getBytes_of hc, hb]
  rw [show (List.range 8).map (fun i => (AByte.frag p i)) =
    [.frag p 0, .frag p 1, .frag p 2, .frag p 3, .frag p 4, .frag p 5, .frag p 6, .frag p 7] from rfl]
  simp only [Mem.wholePtr]
  exact ite_eq_left rfl

/-- **The room**: a live object of at least `sz` bytes at alignment `al'`. -/
theorem SBlk.live {m : Mem} {b : BlockId} {n al : Nat} {bs : List AByte} (h : SBlk m b n al bs)
    {sz al' : Nat} (hsz : sz ≤ n) (hal : al' ∣ al) : LiveAt m b sz al' := by
  obtain ⟨blk, hget, hal', hobj, hn, halign, -, -⟩ := h
  exact ⟨blk, hget, hal', hobj, hn ▸ hsz, .inl (Nat.dvd_trans hal halign)⟩

theorem SBlk.liveObj {m : Mem} {b : BlockId} {n al : Nat} {bs : List AByte} (h : SBlk m b n al bs)
    {sz : Nat} (hsz : sz ≤ n) : LiveObj m b sz := by
  obtain ⟨blk, hget, hal', hobj, hn, -, -, -⟩ := h
  exact ⟨blk, hget, hal', hobj, hn ▸ hsz⟩

/-- An unsigned value in range is its own wrap. -/
theorem wrapInt_unsigned {n : Nat} {v : Nat} (h : v < 2 ^ (8 * n)) : wrapInt false n v = v := by
  unfold wrapInt
  simp only [Bool.false_eq_true, ite_false]
  rw [BitVec.toNat_ofInt]
  have : ((v : Int) % ((2 ^ (8 * n) : Nat) : Int)) = v := Int.emod_eq_of_lt (by omega) (by exact_mod_cast h)
  push_cast at this ⊢
  rw [this]; rfl

theorem bytesOfInt_zero (w : Nat) : bytesOfInt w 0 = List.replicate w 0 := by
  simp [bytesOfInt, List.map_const']

/-- A run of zeros reads as 0. -/
theorem slice_zeros {n off w : Nat} (h : off + w ≤ n) :
    slice (List.replicate n (.int 0)) off w = (bytesOfInt w 0).map .int := by
  rw [bytesOfInt_zero]
  apply List.ext_getElem (by simp [slice])
  intro i h1 h2
  simp only [slice, List.length_map, List.length_range] at h1
  simp [slice, List.getD_eq_getElem?_getD, List.getElem?_replicate, show off + i < n by omega]

/-- Entry `j` of a table, as bytes. -/
theorem slice_intTab {w : Nat} {f : Nat → Nat} {len j : Nat} (hj : j < len) :
    slice (intTab w f len) (w * j) w = (bytesOfInt w (f j)).map .int := by
  have hu : ∀ a ∈ List.range len, ((bytesOfInt w (f a)).map AByte.int).length = w := by
    intro a _; simp [bytesOfInt]
  apply List.ext_getElem (by simp [slice, bytesOfInt])
  intro i h1 h2
  simp only [slice, List.length_map, List.length_range] at h1
  have := getElem?_flatMap_uniform (fun a => (bytesOfInt w (f a)).map AByte.int) w (List.range len) hu j i h1
  simp only [slice, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
  rw [intTab, this, List.getElem?_range hj]
  have hi : i < (bytesOfInt w (f j)).length := by simp [bytesOfInt]; omega
  simp [List.getElem?_eq_getElem hi]

/-! ## A static's block -/

/-- The static's alignment and volatile freedom, from its definition. -/
def alignVolB (us : List Ast.Program) (u : Nat) (s : Sym) (al : Nat) : Bool :=
  match objDefsU us s, us[u]? with
  | [(_, g)], some p => g.align % al == 0 && volFreeIn p.composites g.type
  | _, _ => false

/-- Unit `p` resolves `x`: it uses it, or defines it. -/
def resolvesB (p : Ast.Program) (x : String) : Bool :=
  (usedSyms p).contains x || p.globals.toList.any fun g => g.symbol == x && g.status != .declaration

theorem resolves_of {p : Ast.Program} {x : String} (h : resolvesB p x = true) :
    x ∈ usedSyms p ∨ (∃ g ∈ p.globals.toList, g.symbol = x ∧ g.status ≠ .declaration) ∨
      (∃ f ∈ p.functions.toList, f.symbol = x ∧ f.body.isSome) := by
  unfold resolvesB at h
  rw [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at h
  rcases h with h | ⟨g, hg, h⟩
  · exact .inl h
  · rw [Bool.and_eq_true, beq_iff_eq] at h
    refine .inr (.inl ⟨g, hg, h.1, ?_⟩)
    have := h.2; revert this; generalize g.status = st; cases st <;> decide

/-- **A static of the run**: unit `u` resolves `x`, of linkage `l`, to a
symbol unit `ud` defines, whose block `startObjB` and `alignVolB` accept. -/
def staticB (u : Nat) (x : String) (ud n al : Nat) (bs : List AByte) : Bool :=
  match unitProg u with
  | some p => match declLinkage p x with
    | some l => resolvesB p x && startObjB General.units ud (symOf u x l) n bs &&
        alignVolB General.units ud (symOf u x l) al
    | none => false
  | none => false

theorem syms_of_resolve {L : Linked} {u : Nat} {p : Ast.Program} {x : String} {l : Linkage} {b : BlockId}
    (hP : L.units[u]? = some p) (hl : declLinkage p x = some l) (h : L.resolve u x = some b) :
    L.syms[b]? = some (symOf u x l) := by
  simp only [Linked.resolve, hP, hl, Linked.blockOf] at h
  split at h
  · rename_i hs
    cases h
    have hlt := List.idxOf_lt_length_of_mem hs
    rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
  · cases h

variable {L : Linked} (S : NautyLink L) (hU : L.units = General.units) {m : Mem} (hm : InitMem L m)
include hU hm

/-- **A static's block in the startup memory.** -/
theorem static_sblk {u : Nat} {x : String} {ud n al : Nat} {bs : List AByte} (h : staticB u x ud n al bs = true) :
    SBlk m (S.blk u x) n al bs := by
  unfold staticB at h
  cases hp : unitProg u with
  | none => rw [hp] at h; cases h
  | some p =>
    simp only [hp] at h
    cases hl : declLinkage p x with
    | none => simp only [hl] at h; cases h
    | some l =>
      simp only [hl, Bool.and_eq_true] at h
      obtain ⟨⟨hr, hs⟩, hav⟩ := h
      have hP := S.units u p hp
      have hres := S.resolves u p x hp (resolves_of hr)
      have hsym := syms_of_resolve hP hl hres
      obtain ⟨blk, hget, hib, halive, -, -⟩ := hm.blocks _ _ hsym
      rw [← hU] at hs hav
      obtain ⟨hsize, hc, g, hd, halign, hkind, hty⟩ := startObj_block S.target hs hib
      unfold alignVolB at hav
      rw [hd] at hav
      cases hq : L.units[ud]? with
      | none => rw [hq] at hav; cases hav
      | some q =>
        rw [hq] at hav
        simp only [Bool.and_eq_true, beq_iff_eq] at hav
        obtain ⟨ha, hv⟩ := hav
        refine ⟨blk, hget, halive, by simp [Block.isObject, hkind], hsize, ?_, ?_, hc⟩
        · rw [halign]; exact Nat.dvd_of_mod_eq_zero ha
        · rw [blockVolFree, hty, Linked.declTy, Linked.comps, hq]
          exact tyVolFree_of_volFreeIn hv

omit hU in
/-- **The block is below the startup memory's `next`.** -/
theorem static_lt_next {u : Nat} {x : String} {p : Ast.Program} (hp : unitProg u = some p) {l : Linkage}
    (hl : declLinkage p x = some l) (hr : resolvesB p x = true) : S.blk u x < m.next := by
  have hres := S.resolves u p x hp (resolves_of hr)
  have hsym := syms_of_resolve (S.units u p hp) hl hres
  have := (List.getElem?_eq_some_iff.1 hsym).1
  exact Nat.lt_of_lt_of_le this (Nat.le_trans (Nat.le_add_right _ _) hm.next)

omit hU hm in
/-- A zero cell of `w` bytes at the start of a zero static. -/
theorem SBlk.zeroCell {b : BlockId} {n al : Nat} (h : SBlk m b n al (List.replicate n (.int 0)))
    {w : Nat} (hw : 0 < w) (hwal : w ∣ al) (hn : w ≤ n) (s : Bool) : CellsAt m b 0 w s [0] := by
  refine ⟨h.live (by simpa using hn) hwal, fun i hi => ?_⟩
  have hi0 : i = 0 := by simpa using hi
  subst hi0
  have := h.cell hw hwal (Nat.dvd_zero w) (by omega) (slice_zeros (by omega)) s
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
  rw [this]
  cases s
  · exact congrArg some (by exact_mod_cast wrapInt_unsigned (v := 0) (Nat.two_pow_pos _))
  · have hp : (0 : Int) < 2 ^ (8 * w - 1) := Int.pow_pos (by decide)
    exact congrArg some (wrapInt_signed (by omega) hp hw)

/-! ## The zero statics and the tables, decided -/

/-- nauty.c's search `int`s (`StartStatics.searchInts`). -/
def searchNames : List String :=
  ["samerows", "comp_canon", "eqlev_first", "gca_first", "gca_canon", "canonlevel", "allsamelevel", "cosetindex",
    "stabvertex"]

/-- **The zero statics**: referencing unit, name, defining unit, bytes, alignment. -/
def zeroList : List (Nat × String × Nat × Nat × Nat) :=
  (nautyDyns.map fun a => (0, a ++ "_sz", 0, 8, 8)) ++ [(0, "alloc_m", 0, 4, 4), (0, "tcnode0", 0, 16, 8)] ++
    (searchNames.map fun x => (0, x, 0, 4, 4)) ++
    [(1, "workperm_sz", 1, 8, 8), (2, "workperm_sz", 2, 8, 8), (2, "workset_sz", 2, 8, 8),
      (2, "bucket_sz", 2, 8, 8), (2, "dnwork_sz", 2, 8, 8), (1, "workperm", 1, 8, 8), (2, "workperm", 2, 8, 8),
      (2, "workset", 2, 8, 8), (2, "bucket", 2, 8, 8)]

omit hU hm in
theorem zeroList_ok : zeroList.all (fun e => staticB e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2
    (List.replicate e.2.2.2.1 (.int 0))) = true := by decide +kernel

/-- **The tables** of units 0-2: unit, name, bytes, alignment, contents. -/
def tabList : List (Nat × String × Nat × Nat × List AByte) :=
  (List.range 3).flatMap fun u => [(u, "bit", 512, 8, bitBytes), (u, "bytecount", 1024, 4, countBytes),
    (u, "leftbit", 1024, 4, leftBytes)]

omit hU hm in
theorem tabList_ok : tabList.all (fun e => staticB e.1 e.2.1 e.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide +kernel

theorem zero_sblk {u : Nat} {x : String} {ud n al : Nat} (he : (u, x, ud, n, al) ∈ zeroList) :
    SBlk m (S.blk u x) n al (List.replicate n (.int 0)) :=
  static_sblk S hU hm (List.all_eq_true.1 zeroList_ok _ he)

theorem tab_sblk {u : Nat} {x : String} {n al : Nat} {bs : List AByte} (he : (u, x, n, al, bs) ∈ tabList) :
    SBlk m (S.blk u x) n al bs :=
  static_sblk S hU hm (List.all_eq_true.1 tabList_ok _ he)

/-- A zero `size_t` static. -/
theorem zero_ulong {u : Nat} {x : String} {ud : Nat} (he : (u, x, ud, 8, 8) ∈ zeroList) :
    ULongAt m (S.blk u x) 0 0 := by
  exact (zero_sblk S hU hm he).zeroCell (w := 8) (by decide) (Nat.dvd_refl _) (Nat.le_refl _) false

/-- A zero pointer static: `NULL` (v17 item 20). -/
theorem zero_null {u : Nat} {x : String} {ud : Nat} (he : (u, x, ud, 8, 8) ∈ zeroList) :
    NullAt m (S.blk u x) 0 :=
  .inr ((zero_sblk S hU hm he).zeroCell (w := 8) (by decide) (Nat.dvd_refl _) (Nat.le_refl _) false)

/-- A zero `int` static. -/
theorem zero_int {u : Nat} {x : String} {ud : Nat} (he : (u, x, ud, 4, 4) ∈ zeroList) :
    IntAt m (S.blk u x) 0 0 := by
  exact (zero_sblk S hU hm he).zeroCell (w := 4) (by decide) (Nat.dvd_refl _) (Nat.le_refl _) true

/-! ## `nauty_kill_request`: a volatile `int`

nautil.c:95 defines `volatile int nauty_kill_request = 0;`, so its block is
not volatile-free and no `cellValAt` reads it (`ReadOK`): its startup state
is stated on its bytes (`KillBytes`). -/

/-- The static's alignment, from its definition (no volatile check). -/
def alignB (us : List Ast.Program) (s : Sym) (al : Nat) : Bool :=
  match objDefsU us s with
  | [(_, g)] => g.align % al == 0
  | _ => false

/-- `staticB` without the volatile check. -/
def staticRawB (u : Nat) (x : String) (ud n al : Nat) (bs : List AByte) : Bool :=
  match unitProg u with
  | some p => match declLinkage p x with
    | some l => resolvesB p x && startObjB General.units ud (symOf u x l) n bs && alignB General.units (symOf u x l) al
    | none => false
  | none => false

/-- **The kill request's startup bytes**: a live object of 4 bytes,
4-aligned, all zero. -/
def KillBytes (m : Mem) (b : BlockId) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ blk.size = 4 ∧ 4 ∣ blk.align ∧
    ∀ i, i < 4 → blk.contents i = .int 0

omit hU hm in
theorem kill_ok : staticRawB 0 "nauty_kill_request" 1 4 4 (List.replicate 4 (.int 0)) = true := by decide +kernel

theorem killBytes : KillBytes m (S.blk uNauty "nauty_kill_request") := by
  have h := kill_ok
  unfold staticRawB at h
  simp only [show unitProg 0 = some nauty from rfl] at h
  cases hl : declLinkage nauty "nauty_kill_request" with
  | none => simp only [hl] at h; cases h
  | some l =>
    simp only [hl, Bool.and_eq_true] at h
    obtain ⟨⟨hr, hs⟩, ha⟩ := h
    have hres := S.resolves 0 nauty _ rfl (resolves_of hr)
    have hsym := syms_of_resolve (S.units 0 nauty rfl) hl hres
    obtain ⟨blk, hget, hib, halive, -, -⟩ := hm.blocks _ _ hsym
    rw [← hU] at hs ha
    obtain ⟨hsize, hc, g, hd, halign, hkind, -⟩ := startObj_block S.target hs hib
    unfold alignB at ha
    rw [hd] at ha
    simp only [beq_iff_eq] at ha
    refine ⟨blk, hget, halive, by simp [Block.isObject, hkind], hsize, by rw [halign]; exact Nat.dvd_of_mod_eq_zero ha,
      fun i hi => ?_⟩
    rw [hc]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl

/-! ## The statics of `StartStatics` but `dispatch_graph` -/

theorem tcnode0_null : NullAt m (S.blk uNauty "tcnode0") 0 :=
  .inr ((zero_sblk S hU hm (u := 0) (x := "tcnode0") (ud := 0) (n := 16) (al := 8)
    (by simp [zeroList])).zeroCell (w := 8) (by decide) (Nat.dvd_refl _) (by decide) false)

theorem tcnode0_live : LiveAt m (S.blk uNauty "tcnode0") 16 8 :=
  (zero_sblk S hU hm (u := 0) (x := "tcnode0") (ud := 0) (n := 16) (al := 8) (by simp [zeroList])).live
    (Nat.le_refl _) (Nat.dvd_refl _)

theorem nautySz : ∀ a ∈ nautyDyns, ULongAt m (S.blk uNauty (a ++ "_sz")) 0 0 := by
  intro a ha
  exact zero_ulong S hU hm (ud := 0) (by simp only [zeroList, List.mem_append, List.mem_map]; exact .inl (.inl (.inl ⟨a, ha, rfl⟩)))

/-- **The scratch arrays unallocated at startup** (`Dyns.none`, v17 items 20-22):
each size static 0 and pointer static `NULL` (zero statics), both unshared
(`hun`, the statics'), and the blocks distinct (`hnd`). -/
theorem dynsNone (n : Nat) (hun : ∀ b ∈ staticBlocks S, ∀ blk, m.blocks b = some blk → blk.shared = false)
    (hnd : (dynBlocks S n Dyns.none).Nodup) : DynsAt S m n Dyns.none := by
  refine ⟨fun e he => ?_, hnd⟩
  have hst : ∀ x ∈ ["workperm", "workperm_sz"], S.blk 1 x ∈ staticBlocks S := by
    intro x hx; simp only [staticBlocks, List.mem_append, List.mem_map]; exact .inl (.inr ⟨x, hx, rfl⟩)
  have hst2 : ∀ x ∈ ["workset", "workset_sz", "workperm", "workperm_sz", "bucket", "bucket_sz", "dnwork",
      "dnwork_sz"], S.blk 2 x ∈ staticBlocks S := by
    intro x hx; simp only [staticBlocks, List.mem_append, List.mem_map]; exact .inr ⟨x, hx, rfl⟩
  simp only [dynTable, Dyns.none, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · refine ⟨⟨zero_ulong S hU hm (ud := 1) (by simp [zeroList]), zero_null S hU hm (ud := 1) (by simp [zeroList])⟩,
      fun b hb => hun b ?_, fun _ _ h => nomatch h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact hst _ (by simp)
  all_goals refine ⟨⟨zero_ulong S hU hm (ud := 2) (by simp [zeroList]), zero_null S hU hm (ud := 2) (by simp [zeroList])⟩,
      fun b hb => hun b ?_, fun _ _ h => nomatch h⟩
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  all_goals rcases hb with rfl | rfl <;> exact hst2 _ (by simp)

theorem searchInts : ∀ v ∈ searchNames, IntAt m (S.blk uNauty v) 0 0 := by
  intro v hv
  exact zero_int S hU hm (ud := 0) (by simp only [zeroList, List.mem_append, List.mem_map]; exact .inl (.inr ⟨v, hv, rfl⟩))

/-! ## The tables (`AllTables`) -/

omit hU hm in
theorem popc8_le (j : Nat) : popc8 j ≤ 8 := by
  unfold popc8; exact Nat.le_trans (List.countP_le_length) (by simp)

omit hU hm in
theorem lbN_le : ∀ j, j < 256 → lbN j ≤ 8 := by
  have h : (List.range 256).all (fun j => decide (lbN j ≤ 8)) = true := by decide +kernel
  intro j hj
  simpa using List.all_eq_true.1 h j (List.mem_range.2 hj)

omit hU hm in
theorem wrap4 {v : Nat} (h : v ≤ 8) : wrapInt true 4 v = v :=
  wrapInt_signed (by omega) (by simp; omega) (by decide)

theorem bitTab {u : Nat} (hu : u < 3) : BitTab m (S.blk u "bit") := by
  have hb := tab_sblk S hU hm (u := u) (x := "bit") (n := 512) (al := 8) (bs := bitBytes)
    (by simp only [tabList, List.mem_flatMap, List.mem_range]; exact ⟨u, hu, by simp⟩)
  refine ⟨hb.liveObj (Nat.le_refl _), fun i hi => ?_⟩
  rw [hb.cell (by decide) (Nat.dvd_refl _) ⟨i, rfl⟩ (by omega) (slice_intTab hi) false]
  have : 2 ^ (63 - i) < 2 ^ (8 * 8) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact congrArg some (by exact_mod_cast wrapInt_unsigned this)

theorem countTab {u : Nat} (hu : u < 3) : CountTab m (S.blk u "bytecount") := by
  have hb := tab_sblk S hU hm (u := u) (x := "bytecount") (n := 1024) (al := 4) (bs := countBytes)
    (by simp only [tabList, List.mem_flatMap, List.mem_range]; exact ⟨u, hu, by simp⟩)
  refine ⟨hb.liveObj (Nat.le_refl _), fun j hj => ?_⟩
  rw [hb.cell (by decide) (Nat.dvd_refl _) ⟨j, rfl⟩ (by omega) (slice_intTab hj) true]
  exact congrArg some (wrap4 (popc8_le j))

theorem lbTab {u : Nat} (hu : u < 3) : LvccNautyProofs.C.LbTab (S.blk u "leftbit") m := by
  have hb := tab_sblk S hU hm (u := u) (x := "leftbit") (n := 1024) (al := 4) (bs := leftBytes)
    (by simp only [tabList, List.mem_flatMap, List.mem_range]; exact ⟨u, hu, by simp⟩)
  refine ⟨?_, fun j hj => ?_⟩
  · obtain ⟨blk, hget, hal, hobj, hsz, halign, -, -⟩ := hb
    exact ⟨blk, hget, ⟨hal, hobj, by omega, .inl halign⟩, by omega⟩
  · rw [hb.cell (by decide) (Nat.dvd_refl _) ⟨j, rfl⟩ (by omega) (slice_intTab hj) true]
    exact congrArg some (wrap4 (lbN_le j hj))

/-- Unit `u` resolves `x` to a symbol of the link. -/
def symB (u : Nat) (x : String) : Bool :=
  match unitProg u with
  | some p => (declLinkage p x).isSome && resolvesB p x
  | none => false

omit hU in
theorem lt_next_of {u : Nat} {x : String} (h : symB u x = true) : S.blk u x < m.next := by
  unfold symB at h
  cases hp : unitProg u with
  | none => rw [hp] at h; cases h
  | some p =>
    simp only [hp, Bool.and_eq_true] at h
    obtain ⟨hl, hr⟩ := h
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hl
    exact static_lt_next S hm hp hl hr

omit hU in
/-- A name the unit resolves has its live block in the startup memory. -/
theorem blk_of_symB {u : Nat} {x : String} (h : symB u x = true) :
    ∃ blk, m.blocks (S.blk u x) = some blk ∧ blk.alive = true := by
  unfold symB at h
  cases hp : unitProg u with
  | none => rw [hp] at h; cases h
  | some p =>
    simp only [hp, Bool.and_eq_true] at h
    obtain ⟨hl, hr⟩ := h
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hl
    have hres := S.resolves u p x hp (resolves_of hr)
    have hsym := syms_of_resolve (S.units u p hp) hl hres
    obtain ⟨blk, hget, -, halive, -, -⟩ := hm.blocks _ _ hsym
    exact ⟨blk, hget, halive⟩

omit hU hm in
theorem consts_ok : (((List.range 3).flatMap fun u => ["bit", "leftbit", "bytecount"].map (u, ·)) ++
    [(0, "nauty_kill_request"), (0, "stdout")]).all (fun e => symB e.1 e.2) = true := by decide +kernel

/-! ## Statics whose initialisers hold addresses -/

/-- The one definition of `s` is unit `ud`'s, of `n` bytes, with the flattened
initialiser `l`, and `s` names no function. -/
def startFlatB (us : List Ast.Program) (ud : Nat) (s : Sym) (n : Nat) (l : List DataItem) : Bool :=
  (funDeclsU us s).isEmpty &&
    match objDefsU us s, us[ud]? with
    | [(u', g)], some p =>
      u' == ud && objSize Target.x86_64_linux p.composites p.enums g.type.ty == some n &&
        decide (g.init.map (·.flat.toList) = some l)
    | _, _ => false

omit hU hm in
theorem startFlat_block {s : Sym} {ud n : Nat} {l : List DataItem} {bs : List AByte}
    (ht : L.target = Target.x86_64_linux) (h : startFlatB L.units ud s n l = true) (hl : (l.mapM (initItemBytes L ud)).map List.flatten = some bs)
    {blk : Block} (hb : InitBlock L s blk) : blk.size = n ∧ (∀ i, blk.contents i = bs.getD i .undef) ∧
      ∃ g, objDefsU L.units s = [(ud, g)] ∧ blk.align = g.align ∧ blk.kind = .object true ∧
        blk.ty = L.declTy ud g.type := by
  unfold startFlatB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hf, h⟩ := h
  have hf' : L.funDecls s = [] := by rw [funDecls_eq]; exact List.isEmpty_iff.1 hf
  cases hb with
  | fnUnit hd => rw [Linked.funDefs, hf'] at hd; cases hd
  | fnEnv hd => exact absurd hf' hd
  | objEnv _ hd => rw [objDefs_eq] at hd; rw [hd] at h; cases h
  | @objUnit u₀ g n₀ bs₀ _ hd hsz hib hsize halign hkind _ hc hty =>
    rw [objDefs_eq] at hd
    rw [hd] at h
    cases hu : L.units[ud]? with
    | none => rw [hu] at h; cases h
    | some p =>
      rw [hu] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hn⟩, hi⟩ := h
      have hn₀ : n₀ = n := by
        rw [ht, Linked.comps, Linked.enums, hu] at hsz
        exact Option.some.inj (hsz.symm.trans hn)
      subst hn₀
      unfold initBytes at hib
      cases e : g.init with
      | none => rw [e] at hi; cases hi
      | some i =>
        rw [e] at hi hib
        have hi : i.flat.toList = l := by simpa using hi
        change Option.map List.flatten (List.mapM (initItemBytes L u₀) i.flat.toList) = some bs₀ at hib
        rw [hi, hl] at hib
        cases hib
        exact ⟨hsize, hc, g, hd, halign, hkind, hty⟩

/-- Unit `p` resolves `x`, a used symbol, a defined object or a defined function. -/
def resolvesFB (p : Ast.Program) (x : String) : Bool :=
  resolvesB p x || p.functions.toList.any fun f => f.symbol == x && f.body.isSome

omit hU hm in
theorem resolvesF_of {p : Ast.Program} {x : String} (h : resolvesFB p x = true) :
    x ∈ usedSyms p ∨ (∃ g ∈ p.globals.toList, g.symbol = x ∧ g.status ≠ .declaration) ∨
      (∃ f ∈ p.functions.toList, f.symbol = x ∧ f.body.isSome) := by
  unfold resolvesFB at h
  rw [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨f, hf, h⟩
  · exact resolves_of h
  · rw [Bool.and_eq_true, beq_iff_eq] at h
    exact .inr (.inr ⟨f, hf, h.1, h.2⟩)

/-- **A static with addresses**: `staticB`, for the flattened initialiser `l`. -/
def staticFlatB (u : Nat) (x : String) (ud n al : Nat) (l : List DataItem) : Bool :=
  match unitProg u with
  | some p => match declLinkage p x with
    | some l' => resolvesB p x && startFlatB General.units ud (symOf u x l') n l &&
        alignVolB General.units ud (symOf u x l') al
    | none => false
  | none => false

theorem static_flat_sblk {u : Nat} {x : String} {ud n al : Nat} {l : List DataItem} {bs : List AByte}
    (h : staticFlatB u x ud n al l = true) (hl : (l.mapM (initItemBytes L ud)).map List.flatten = some bs) :
    SBlk m (S.blk u x) n al bs := by
  unfold staticFlatB at h
  cases hp : unitProg u with
  | none => rw [hp] at h; cases h
  | some p =>
    simp only [hp] at h
    cases hl' : declLinkage p x with
    | none => simp only [hl'] at h; cases h
    | some l' =>
      simp only [hl', Bool.and_eq_true] at h
      obtain ⟨⟨hr, hs⟩, hav⟩ := h
      have hP := S.units u p hp
      have hres := S.resolves u p x hp (resolves_of hr)
      have hsym := syms_of_resolve hP hl' hres
      obtain ⟨blk, hget, hib, halive, -, -⟩ := hm.blocks _ _ hsym
      rw [← hU] at hs hav
      obtain ⟨hsize, hc, g, hd, halign, hkind, hty⟩ := startFlat_block S.target hs hl hib
      unfold alignVolB at hav
      rw [hd] at hav
      cases hq : L.units[ud]? with
      | none => rw [hq] at hav; cases hav
      | some q =>
        rw [hq] at hav
        simp only [Bool.and_eq_true, beq_iff_eq] at hav
        obtain ⟨ha, hv⟩ := hav
        refine ⟨blk, hget, halive, by simp [Block.isObject, hkind], hsize, ?_, ?_, hc⟩
        · rw [halign]; exact Nat.dvd_of_mod_eq_zero ha
        · rw [blockVolFree, hty, Linked.declTy, Linked.comps, hq]
          exact tyVolFree_of_volFreeIn hv

/-- A pointer's eight fragments. -/
def frag8 (b : BlockId) : List AByte := (List.range 8).map fun i => .frag (.blk b 0 .whole) i

omit hU hm in
/-- The bytes of a uniform-width table of entries. -/
theorem slice_flatMap {α : Type} {w : Nat} (f : α → List AByte) (l : List α) (hu : ∀ a ∈ l, (f a).length = w)
    {k : Nat} (hk : k < l.length) : slice (l.flatMap f) (w * k) w = f l[k] := by
  apply List.ext_getElem (by simp [slice, hu _ (List.getElem_mem hk)])
  intro i h1 h2
  simp only [slice, List.length_map, List.length_range] at h1
  have := getElem?_flatMap_uniform f w l hu k i h1
  simp only [slice, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
  rw [this, List.getElem?_eq_getElem hk]
  simp [List.getElem?_eq_getElem h2]

omit hU hm in
theorem slice_append_left {a b : List AByte} {off w : Nat} (h : off + w ≤ a.length) :
    slice (a ++ b) off w = slice a off w := by
  apply List.ext_getElem (by simp [slice])
  intro i h1 _
  simp only [slice, List.length_map, List.length_range] at h1
  simp [slice, List.getD_eq_getElem?_getD, List.getElem?_append_left (show off + i < a.length by omega)]

omit hU hm in
theorem slice_append_right {a b : List AByte} {off w : Nat} (h : a.length ≤ off) :
    slice (a ++ b) off w = slice b (off - a.length) w := by
  apply List.ext_getElem (by simp [slice])
  intro i h1 _
  simp only [slice, List.length_map, List.length_range] at h1
  simp [slice, List.getD_eq_getElem?_getD, List.getElem?_append_right (show a.length ≤ off + i by omega),
    show off + i - a.length = off - a.length + i by omega]

omit hU hm in
/-- An integer cell of `w` bytes, as `CellsAt` states one. -/
theorem SBlk.cells1 {b : BlockId} {n al : Nat} {bs : List AByte} (h : SBlk m b n al bs)
    {off w : Nat} {v : Int} (hw : 0 < w) (hwal : w ∣ al) (hoff : w ∣ off) (hn : off + w ≤ n)
    (hb : slice bs off w = (bytesOfInt w v).map .int) (s : Bool) : CellsAt m b off w s [wrapInt s w v] := by
  refine ⟨h.live (by simpa using hn) hwal, fun i hi => ?_⟩
  have hi0 : i = 0 := by simpa using hi
  subst hi0
  simpa using h.cell hw hwal hoff hn hb s

omit hU hm in
/-- A zero 8-byte cell is a `NULL`. -/
theorem SBlk.null {b : BlockId} {n al : Nat} {bs : List AByte} (h : SBlk m b n al bs) {off : Nat}
    (hal : 8 ∣ al) (hoff : 8 ∣ off) (hn : off + 8 ≤ n) (hb : slice bs off 8 = (bytesOfInt 8 0).map .int) :
    NullAt m b off := by
  have := h.cells1 (by decide) hal hoff hn hb false
  have e : wrapInt false 8 0 = 0 := by exact_mod_cast wrapInt_unsigned (n := 8) (v := 0) (by decide)
  rw [e] at this
  exact .inr this

omit hU hm in
/-- A zero `int` cell. -/
theorem SBlk.int0 {b : BlockId} {n al : Nat} {bs : List AByte} (h : SBlk m b n al bs) {off : Nat}
    (hal : 4 ∣ al) (hoff : 4 ∣ off) (hn : off + 4 ≤ n) (hb : slice bs off 4 = (bytesOfInt 4 0).map .int) :
    IntAt m b off 0 := by
  have := h.cells1 (by decide) hal hoff hn hb true
  rwa [show wrapInt true 4 0 = 0 from wrap4 (v := 0) (by decide)] at this

omit hU hm in
/-- A small `int` cell. -/
theorem SBlk.intv {b : BlockId} {n al : Nat} {bs : List AByte} (h : SBlk m b n al bs) {off v : Nat} (hv : v ≤ 8 ∨ v = 78 ∨ v = 100)
    (hal : 4 ∣ al) (hoff : 4 ∣ off) (hn : off + 4 ≤ n) (hb : slice bs off 4 = (bytesOfInt 4 v).map .int) :
    IntAt m b off v := by
  have := h.cells1 (by decide) hal hoff hn hb true
  have e : wrapInt true 4 v = v := wrapInt_signed (by omega) (by simp; omega) (by decide)
  rwa [e] at this

/-! ### `dispatch_graph` -/

/-- `dispatch_graph`'s nine functions, in order. -/
def dispNames : List String :=
  ["isautom", "testcanlab", "updatecan", "refine", "refine1", "cheapautom", "targetcell", "naugraph_freedyn",
    "naugraph_check"]

omit hU hm in
theorem dispatch_ok : staticFlatB 2 "dispatch_graph" 2 88 8 dispatchFlat = true ∧
    dispNames.all (resolvesFB naugraph) = true := by decide +kernel

/-- Its startup bytes, the functions' blocks `f`. -/
def dispBytes (f : String → BlockId) : List AByte :=
  dispNames.flatMap (fun x => frag8 (f x)) ++ List.replicate 16 (.int 0)

theorem dispatch_sblk : SBlk m (S.blk uNaugraph "dispatch_graph") 88 8 (dispBytes (S.blk 2)) := by
  have hr : ∀ f ∈ dispNames, L.resolve 2 f = some (S.blk 2 f) := fun f hf =>
    S.resolves 2 naugraph f rfl (resolvesF_of (List.all_eq_true.1 dispatch_ok.2 f hf))
  refine static_flat_sblk S hU hm dispatch_ok.1 ?_
  simp only [dispatchFlat, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mapM_cons, List.mapM_nil, initItemBytes,
    hr "isautom" (by decide), hr "testcanlab" (by decide), hr "updatecan" (by decide), hr "refine" (by decide),
    hr "refine1" (by decide), hr "cheapautom" (by decide), hr "targetcell" (by decide),
    hr "naugraph_freedyn" (by decide), hr "naugraph_check" (by decide)]
  simp [dispBytes, dispNames, frag8]

omit hU hm in
theorem dispBytes_ptr (f : String → BlockId) {k : Nat} (hk : k < 9) :
    slice (dispBytes f) (8 * k) 8 = (List.range 8).map fun i => (.frag (.blk (f dispNames[k]!) 0 .whole) i : AByte) := by
  rw [dispBytes, slice_append_left (by simp [dispNames, frag8]; omega),
    slice_flatMap (fun x => frag8 (f x)) dispNames (fun _ _ => by simp [frag8]) (by simpa [dispNames] using hk)]
  simp [frag8, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show k < dispNames.length by simpa [dispNames] using hk)]

omit hU hm in
theorem dispBytes_null (f : String → BlockId) {off : Nat} (h1 : 72 ≤ off) (h2 : off + 8 ≤ 88) :
    slice (dispBytes f) off 8 = (bytesOfInt 8 0).map .int := by
  rw [dispBytes, slice_append_right (by simp [dispNames, frag8]; omega)]
  exact slice_zeros (by simp [dispNames, frag8]; omega)

/-- **`dispatch_graph` at startup** (`DispatchGraphAt`). -/
theorem dispatchGraphAt : DispatchGraphAt S m (S.blk uNaugraph "dispatch_graph") := by
  have h := dispatch_sblk S hU hm
  have p : ∀ k, k < 9 → ptrCellAt m (S.blk uNaugraph "dispatch_graph") (8 * k) 8 =
      some (.blk (S.blk 2 dispNames[k]!) 0 .whole) := fun k hk =>
    h.ptr (Nat.dvd_refl _) ⟨k, rfl⟩ (by omega) (dispBytes_ptr _ hk)
  exact ⟨p 0 (by decide), p 1 (by decide), p 2 (by decide), p 3 (by decide), p 4 (by decide), p 5 (by decide),
    p 6 (by decide), p 7 (by decide), p 8 (by decide),
    h.null (Nat.dvd_refl _) ⟨9, rfl⟩ (by decide) (dispBytes_null _ (by decide) (by decide)),
    h.null (Nat.dvd_refl _) ⟨10, rfl⟩ (by decide) (dispBytes_null _ (by decide) (by decide))⟩

/-- **The kill request is 0** (`VolIntAt`, the bytes a volatile load decodes). -/
theorem killVol : VolIntAt m (S.blk uNauty "nauty_kill_request") 0 0 := by
  obtain ⟨blk, hget, hal, hobj, hsz, halign, hc⟩ := killBytes S hU hm
  refine ⟨⟨blk, hget, hal, hobj, by omega, .inl halign⟩, Nat.dvd_zero _, blk, hget, ?_⟩
  have hb : Mem.getBytes blk 0 4 = (bytesOfInt 4 0).map .int := by
    rw [bytesOfInt_zero]
    apply List.ext_getElem (by simp [Mem.getBytes])
    intro i h1 _
    simp only [Mem.getBytes, List.length_map, List.length_range] at h1
    simp only [Mem.getBytes, List.getElem_map, List.getElem_range, Nat.zero_add, hc i h1]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  rw [hb, intsOf_map, Option.map_some, intOfBytes_bytesOfInt]
  exact congrArg some (wrap4 (v := 0) (by decide))

/-! ### v15: the statics `nauty()` sets first -/

/-- nauty.c's statics `nauty()` stores to before it reads them (v15's
`entryInts`, `entryULongs`, `entryPtrs`, `dispatch88`): name, bytes, alignment. -/
def entryList : List (String × Nat × Nat) :=
  (entryInts.map fun x => (x, 4, 4)) ++ ((entryULongs ++ entryPtrs).map fun x => (x, 8, 8)) ++ [("dispatch", 88, 8)]

omit hU hm in
theorem entryList_ok : entryList.all (fun e => staticB 0 e.1 0 e.2.1 e.2.2 (List.replicate e.2.1 (.int 0))) = true := by
  decide +kernel

theorem entry_sblk {x : String} {n al : Nat} (he : (x, n, al) ∈ entryList) :
    SBlk m (S.blk uNauty x) n al (List.replicate n (.int 0)) :=
  static_sblk S hU hm (List.all_eq_true.1 entryList_ok _ he)

theorem entryInts_start : ∀ v ∈ entryInts, IntAt m (S.blk uNauty v) 0 0 := by
  intro v hv
  exact (entry_sblk S hU hm (x := v) (n := 4) (al := 4) (by
    simp only [entryList, List.mem_append, List.mem_map]; exact .inl (.inl ⟨v, hv, rfl⟩))).zeroCell (w := 4)
    (by decide) (Nat.dvd_refl _) (Nat.le_refl _) true

theorem entryULongs_start : ∀ v ∈ entryULongs, ULongAt m (S.blk uNauty v) 0 0 := by
  intro v hv
  exact (entry_sblk S hU hm (x := v) (n := 8) (al := 8) (by
    simp only [entryList, List.mem_append, List.mem_map]; exact .inl (.inr ⟨v, .inl hv, rfl⟩))).zeroCell (w := 8)
    (by decide) (Nat.dvd_refl _) (Nat.le_refl _) false

theorem entryPtrs_start : ∀ v ∈ entryPtrs, NullAt m (S.blk uNauty v) 0 := by
  intro v hv
  exact .inr ((entry_sblk S hU hm (x := v) (n := 8) (al := 8) (by
    simp only [entryList, List.mem_append, List.mem_map]; exact .inl (.inr ⟨v, .inr hv, rfl⟩))).zeroCell (w := 8)
    (by decide) (Nat.dvd_refl _) (Nat.le_refl _) false)

theorem dispatch88_start : LiveAt m (S.blk uNauty "dispatch") 88 8 :=
  (entry_sblk S hU hm (x := "dispatch") (n := 88) (al := 8) (by simp [entryList])).live (Nat.le_refl _)
    (Nat.dvd_refl _)

/-- **The statics at `densenauty`'s entry, from the startup memory** (`StartStatics`),
given v15's `unshared`, `killAddr` (`Top.startStatics_start`) and `writable`. -/
theorem startStatics (n : Nat) (hun : ∀ b ∈ staticBlocks S, ∀ blk, m.blocks b = some blk → blk.shared = false)
    (hnd : (dynBlocks S n Dyns.none).Nodup)
    (hwr : ∀ b ∈ staticBlocks S, WritableAt m b)
    (hka : ∀ blk, m.blocks (S.blk uNauty "nauty_kill_request") = some blk → ∃ ad, blk.addr = some ad) :
    StartStatics S m n where
  nautySz := nautySz S hU hm
  dyns := dynsNone S hU hm n hun hnd
  dnwork := zero_ulong S hU hm (ud := 2) (by simp [zeroList, uNaugraph])
  kill := killVol S hU hm
  killAddr := hka
  tcnode0 := tcnode0_null S hU hm
  tcnode0Live := tcnode0_live S hU hm
  allocM := zero_int S hU hm (ud := 0) (by simp [zeroList, uNauty])
  dispatch := dispatchGraphAt S hU hm
  searchInts := searchInts S hU hm
  entryInts := entryInts_start S hU hm
  entryULongs := entryULongs_start S hU hm
  entryPtrs := entryPtrs_start S hU hm
  dispatch88 := dispatch88_start S hU hm
  unshared := hun
  writable := hwr

/-! ### canonio's options -/

/-- canonio's `options` (the block-scope static of `main`). -/
abbrev optsSym : String := "options.main.0"

omit hU hm in
theorem options_ok : staticFlatB 5 optsSym 5 128 8 optionsFlat = true ∧ resolvesFB canonio "dispatch_graph" = true ∧
    canonio.globals.toList.all (fun g => g.symbol != "dispatch_graph" || decide (g.linkage ≠ .internal)) = true ∧
    naugraph.globals.toList.all (fun g => g.symbol != "dispatch_graph" || decide (g.linkage ≠ .internal)) = true ∧
    resolvesFB naugraph "dispatch_graph" = true := by decide +kernel

/-- Four bytes of `v`; `k` zero bytes. -/
abbrev b4 (v : Nat) : List AByte := (bytesOfInt 4 v).map .int
abbrev zs (k : Nat) : List AByte := List.replicate k (.int 0)

/-- The options' startup bytes, `dispatch` pointing to block `bD`. -/
def optBytes (bD : BlockId) : List AByte :=
  zs 16 ++ b4 1 ++ zs 4 ++ b4 78 ++ zs 60 ++ b4 100 ++ zs 4 ++ b4 1 ++ zs 4 ++ frag8 bD ++ zs 16

omit hU hm in
theorem dispatch_blk_eq : S.blk uCanonio "dispatch_graph" = S.blk uNaugraph "dispatch_graph" := by
  obtain ⟨-, h1, h2, h3, h4⟩ := options_ok
  refine S.ext 5 2 _ canonio naugraph rfl rfl (S.resolves 5 canonio _ rfl (resolvesF_of h1))
    (S.resolves 2 naugraph _ rfl (resolvesF_of h4)) (fun g hg he => ?_) (fun g hg he => ?_)
  · have := List.all_eq_true.1 h2 g hg
    simp [he] at this; exact this
  · have := List.all_eq_true.1 h3 g hg
    simp [he] at this; exact this

theorem options_sblk : SBlk m (S.blk uCanonio optsSym) 128 8 (optBytes (S.blk uNaugraph "dispatch_graph")) := by
  have hr := S.resolves 5 canonio "dispatch_graph" rfl (resolvesF_of options_ok.2.1)
  refine static_flat_sblk S hU hm options_ok.1 ?_
  rw [← dispatch_blk_eq S]
  simp only [optionsFlat, List.mapM_cons, List.mapM_nil, initItemBytes, hr]
  rfl

/-- **canonio's options at startup**: `CanonOpts` but for `getcanon`, which
the initialiser leaves 0 and `main` sets to 1 before the call. -/
def OptsStart (m : Mem) (b : BlockId) : Prop :=
  LiveAt m b 128 8 ∧
  IntAt m b 0 0 ∧ IntAt m b 4 0 ∧ IntAt m b 8 0 ∧ IntAt m b 12 0 ∧ IntAt m b 16 1 ∧ IntAt m b 20 0 ∧
    IntAt m b 24 78 ∧
  NullAt m b 32 ∧ NullAt m b 40 ∧ NullAt m b 48 ∧ NullAt m b 56 ∧ NullAt m b 64 ∧ NullAt m b 72 ∧ NullAt m b 80 ∧
  IntAt m b 88 100 ∧ IntAt m b 92 0 ∧ IntAt m b 96 1 ∧ IntAt m b 100 0 ∧
  PtrAt m b 104 (.blk (S.blk uNaugraph "dispatch_graph") 0 .whole) ∧ IntAt m b 112 0 ∧ NullAt m b 120

theorem optionsStart : OptsStart S m (S.blk uCanonio optsSym) := by
  have h := options_sblk S hU hm
  have i0 : ∀ off, 4 ∣ off → off + 4 ≤ 128 → slice (optBytes (S.blk uNaugraph "dispatch_graph")) off 4 =
      (bytesOfInt 4 0).map .int → IntAt m (S.blk uCanonio optsSym) off 0 :=
    fun off h1 h2 h3 => h.int0 ⟨2, rfl⟩ h1 h2 h3
  have nl : ∀ off, 8 ∣ off → off + 8 ≤ 128 → slice (optBytes (S.blk uNaugraph "dispatch_graph")) off 8 =
      (bytesOfInt 8 0).map .int → NullAt m (S.blk uCanonio optsSym) off :=
    fun off h1 h2 h3 => h.null (Nat.dvd_refl _) h1 h2 h3
  refine ⟨h.live (Nat.le_refl _) (Nat.dvd_refl _), i0 0 ⟨0, rfl⟩ (by decide) rfl, i0 4 ⟨1, rfl⟩ (by decide) rfl,
    i0 8 ⟨2, rfl⟩ (by decide) rfl, i0 12 ⟨3, rfl⟩ (by decide) rfl,
    h.intv (.inl (by decide)) ⟨2, rfl⟩ ⟨4, rfl⟩ (by decide) rfl, i0 20 ⟨5, rfl⟩ (by decide) rfl,
    h.intv (.inr (.inl rfl)) ⟨2, rfl⟩ ⟨6, rfl⟩ (by decide) rfl,
    nl 32 ⟨4, rfl⟩ (by decide) rfl, nl 40 ⟨5, rfl⟩ (by decide) rfl, nl 48 ⟨6, rfl⟩ (by decide) rfl,
    nl 56 ⟨7, rfl⟩ (by decide) rfl, nl 64 ⟨8, rfl⟩ (by decide) rfl, nl 72 ⟨9, rfl⟩ (by decide) rfl,
    nl 80 ⟨10, rfl⟩ (by decide) rfl,
    h.intv (.inr (.inr rfl)) ⟨2, rfl⟩ ⟨22, rfl⟩ (by decide) rfl, i0 92 ⟨23, rfl⟩ (by decide) rfl,
    h.intv (.inl (by decide)) ⟨2, rfl⟩ ⟨24, rfl⟩ (by decide) rfl, i0 100 ⟨25, rfl⟩ (by decide) rfl,
    h.ptr (Nat.dvd_refl _) ⟨13, rfl⟩ (by decide) rfl, i0 112 ⟨28, rfl⟩ (by decide) rfl,
    nl 120 ⟨15, rfl⟩ (by decide) rfl⟩

/-! ## Every startup block has positive size -/

omit hU hm in
/-- Every global of the six units has no size 0 (C17 6.2.6.1p2: an object
is one or more bytes), and every string literal at least one byte. -/
theorem sizes_ok : General.units.all (fun p => p.globals.toList.all fun g =>
      objSize Target.x86_64_linux p.composites p.enums g.type.ty != some 0) = true ∧
    (General.units.zipIdx.flatMap fun (P, u) => P.strings.toList.map (u, ·)).all
      (fun x => x.2.units.size * unitSize Target.x86_64_linux x.2.elem != 0) = true := by decide +kernel

omit hU hm in
theorem mem_keepFirstCommon : ∀ {l : List (Nat × GlobalVar)} {x : Nat × GlobalVar}, x ∈ keepFirstCommon l → x ∈ l
  | [], _, h => by simp [keepFirstCommon] at h
  | d :: ds, x, h => by
    unfold keepFirstCommon at h
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self ..
    · split at h
      · exact List.mem_cons_of_mem _ (List.mem_filter.1 h).1
      · exact List.mem_cons_of_mem _ (mem_keepFirstCommon h)

omit hU hm in
theorem mem_objDefsU {us : List Ast.Program} {s : Sym} {u : Nat} {g : GlobalVar} (h : (u, g) ∈ objDefsU us s) :
    ∃ P, us[u]? = some P ∧ g ∈ P.globals.toList := by
  unfold objDefsU at h
  have h := (List.mem_filter.1 (mem_keepFirstCommon h)).1
  obtain ⟨⟨u', P⟩, hP, hg⟩ := List.mem_flatMap.1 h
  obtain ⟨g', hg', he⟩ := List.mem_map.1 hg
  cases he
  refine ⟨P, ?_, (List.mem_filter.1 hg').1⟩
  unfold unitsOfU at hP
  split at hP
  · split at hP
    · rename_i hq; rcases List.mem_singleton.1 hP with ⟨⟩; exact hq
    · cases hP
  · obtain ⟨⟨P', u''⟩, hz, he⟩ := List.mem_map.1 hP
    cases he
    exact List.mem_zipIdx_iff_getElem?.1 hz

include S in
/-- **No startup block is empty**: the symbols', the string literals' and
the environment's own. -/
theorem startBlocks_pos : ∀ b blk, m.blocks b = some blk → 0 < blk.size := by
  intro b blk hb
  by_cases h1 : b < L.syms.length
  · obtain ⟨blk', hget, hib, -⟩ := hm.blocks b _ (List.getElem?_eq_getElem h1)
    rw [hget] at hb; cases hb
    cases hib with
    | fnUnit _ _ _ hs _ _ => rw [hs]; decide
    | fnEnv _ _ _ _ hs _ _ => rw [hs]; decide
    | objEnv _ _ _ _ _ _ _ hpos _ => exact hpos
    | @objUnit u g n _ _ hd hsz _ hsize =>
      rw [hsize]
      rw [objDefs_eq, hU] at hd
      obtain ⟨P, hP, hg⟩ := mem_objDefsU (hd ▸ List.mem_singleton_self _)
      have hPm := List.mem_of_getElem? hP
      have := List.all_eq_true.1 (List.all_eq_true.1 sizes_ok.1 P hPm) g hg
      rw [S.target, Linked.comps, Linked.enums, hU, hP] at hsz
      rw [hsz] at this
      cases n with
      | zero => simp at this
      | succ n => omega
  · by_cases h2 : b < L.syms.length + L.strs.length
    · have hi : b - L.syms.length < L.strs.length := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2
      obtain ⟨blk', hget, hsb, -⟩ := hm.strs (b - L.syms.length) _ (List.getElem?_eq_getElem hi)
      rw [show L.syms.length + (b - L.syms.length) = b from Nat.add_sub_cancel' (Nat.le_of_not_lt h1), hb] at hget
      cases hget
      rw [hsb.size, S.target]
      have hx := List.getElem_mem hi
      generalize L.strs[b - L.syms.length] = x at hx ⊢
      simp only [Linked.strs, hU] at hx
      have := List.all_eq_true.1 sizes_ok.2 _ hx
      simp only [bne_iff_ne, ne_eq] at this
      exact Nat.pos_of_ne_zero this
    · by_cases h3 : b < m.next
      · obtain ⟨blk', hget, hs⟩ := hm.envStatic b (Nat.le_of_not_lt h2) h3
        rw [hget] at hb; cases hb
        exact hs.2.2.2.2.2.1
      · rw [hm.noOther b (Nat.le_of_not_lt h3)] at hb; cases hb

end LvccNautyProofs.Top

import LvccNautyProofs.Spec.State
import LvccNautyProofs.Spec.Start
import LvccNautyProofs.Top.StartupMem

/-!
# `dispatch`'s contents after nauty()'s copy (WP5)

nauty.c:268 copies canonio's dispatch vector into the static `dispatch`,
`dispatch = *(options->dispatch)`: the 88 bytes of `dispatch_graph`
(`options->dispatch` is `&dispatch_graph`, `CanonOpts`) are written over
`dispatch`'s (`setMem` with the source's bytes, as a structure assignment
stores them, `AsgAgg`). Then 274-277: `options->userrefproc` is `NULL`,
so when `dispatch.refine1` is not `NULL` and `m_arg == 1` (`n ≤ 64`),
`dispatch.refine = dispatch.refine1` writes `refine1`'s pointer at
offset 24.

* `ptrCellAt_copy`: a pointer cell of the source reads back in the copy;
* `dispatch_copied`: after the copy, every field of `dispatch` holds
  `dispatch_graph`'s function (`DispatchGraphAt` at the static);
* `dispatchAt_big`, `dispatchAt_small`: after 274-277, `DispatchAt S m n`
  (the fields the search calls through), for `m_arg > 1` (no write) and
  for `m_arg == 1` (the write of `refine1` at 24).

Each field is the pointer to the start of naugraph.c's function's block
(`S.blk uNaugraph f`), the callee the function-pointer call rules
consume: `dispatchFns_start` gives each its function block at startup
(`FnBlockAt`: live, of kind `.function (some 2) f`, the block a call
through the pointer runs, `Linked.funDefIn 2 f`).
-/

namespace LvccNautyProofs.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.NautyCanonIO LvccNautyProofs.Spec

section
variable {m : Mem} {b b' : BlockId} {n : Nat} {bs : List AByte}

/-- The copy's bytes within the source's range are the source's. -/
theorem getBytes_copy (blk sblk : Block) {off k : Nat} (h : off + k ≤ n) :
    Mem.getBytes (Mem.setBytes blk 0 (Mem.getBytes sblk 0 n)) off k = Mem.getBytes sblk off k := by
  simp only [Mem.getBytes]
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.1 hi
  simp only [Mem.setBytes, List.length_map, List.length_range, Nat.zero_add, Nat.zero_le, true_and, Nat.sub_zero]
  split
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp
  · omega

/-- The copy's readable cells: as the destination's (`ReadOK` reads only
the block's metadata, which `setBytes` keeps). -/
theorem readOK_copy {blk : Block} {off w al : Nat} (hok : ReadOK blk 0 n 8) (h : off + w ≤ n) (hw : 0 < w)
    (hal : al ∣ off) (ha8 : al ∣ 8) (hal0 : 0 < al) : ReadOK (Mem.setBytes blk 0 bs) off w al := by
  obtain ⟨-, h2, h3, h4, h5, -, -, h8'⟩ := hok
  refine ⟨hw, h2, h3, ?_, Nat.dvd_trans ha8 h5, hal, hal0, h8'⟩
  simp only [Mem.setBytes]; omega

/-- **A pointer cell of the source reads back in the copy**: `n` bytes of
block `b'` from offset 0 written over block `b` from offset 0 (`b`'s first `n` bytes a slot of alignment 8), the cell at `off` (8 bytes,
8-aligned, within `n`). -/
theorem ptrCellAt_copy (hs : SlotAt m b 0 n 8) (hbs : bytesAt m b' 0 n = some bs) {off : Nat}
    (h8 : off + 8 ≤ n) (hal : 8 ∣ off) {p : Ptr} (hp : ptrCellAt m b' off 8 = some p) :
    ptrCellAt (setMem m b 0 bs) b off 8 = some p := by
  obtain ⟨blk, hblk, hok, -⟩ := hs
  obtain ⟨sblk, hsb, rfl⟩ : ∃ sblk, m.blocks b' = some sblk ∧ Mem.getBytes sblk 0 n = bs := by
    simp only [bytesAt, Option.map_eq_some_iff] at hbs; exact hbs
  have hok' := readOK_copy (bs := Mem.getBytes sblk 0 n) hok h8 (by decide) hal (Nat.dvd_refl 8) (by decide)
  simp only [ptrCellAt, hsb] at hp
  split at hp
  · simp only [ptrCellAt, setMem_blocks_self hblk, hok', ↓reduceIte, getBytes_copy blk sblk h8]; exact hp
  · cases hp

/-- **An integer cell of the source reads back in the copy** (`w` bytes,
aligned `w ∣ 8`). -/
theorem cellValAt_copy (hs : SlotAt m b 0 n 8) (hbs : bytesAt m b' 0 n = some bs) {off w : Nat} {sg : Bool}
    (h : off + w ≤ n) (hw : 0 < w) (hal : w ∣ off) (hw8 : w ∣ 8) {v : Int} (hv : cellValAt m b' off w sg w = some v) :
    cellValAt (setMem m b 0 bs) b off w sg w = some v := by
  obtain ⟨blk, hblk, hok, -⟩ := hs
  obtain ⟨sblk, hsb, rfl⟩ : ∃ sblk, m.blocks b' = some sblk ∧ Mem.getBytes sblk 0 n = bs := by
    simp only [bytesAt, Option.map_eq_some_iff] at hbs; exact hbs
  have hok' := readOK_copy (bs := Mem.getBytes sblk 0 n) hok h hw hal hw8 hw
  simp only [cellValAt, hsb] at hv
  split at hv
  · simp only [cellValAt, setMem_blocks_self hblk, hok', ↓reduceIte, getBytes_copy blk sblk h]; exact hv
  · cases hv

/-- The copy is live over its slot. -/
theorem liveAt_copy (hs : SlotAt m b 0 n 8) {sz al : Nat} (hsz : sz ≤ n) (hal : al ∣ 8) :
    LiveAt (setMem m b 0 bs) b sz al := by
  obtain ⟨blk, hblk, hok, -⟩ := hs
  obtain ⟨-, h2, h3, h4, h5, -⟩ := hok
  exact ⟨_, setMem_blocks_self hblk, h2, h3, by simp only [Mem.setBytes]; omega, .inl (Nat.dvd_trans hal h5)⟩

/-- A `NULL` cell of the source is one in the copy. -/
theorem nullAt_copy (hs : SlotAt m b 0 n 8) (hbs : bytesAt m b' 0 n = some bs) {off : Nat}
    (h8 : off + 8 ≤ n) (hal : 8 ∣ off) (h : NullAt m b' off) : NullAt (setMem m b 0 bs) b off := by
  rcases h with h | ⟨-, hc⟩
  · exact .inl (ptrCellAt_copy hs hbs h8 hal h)
  · refine .inr ⟨liveAt_copy hs (by simpa using h8) (Nat.dvd_refl 8), fun i hi => ?_⟩
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    exact cellValAt_copy hs hbs (by simpa using h8) (by decide) (by simpa using hal) (Nat.dvd_refl 8) (hc 0 hi)

/-- A pointer cell of another block is kept by the copy. -/
theorem ptrCellAt_copy_ne {c : BlockId} (hc : c ≠ b) (off al : Nat) :
    ptrCellAt (setMem m b 0 bs) c off al = ptrCellAt m c off al := by
  simp only [ptrCellAt, setMem_blocks_ne hc]
end

variable {L : Linked} (S : NautyLink L)

/-- **After the copy, `dispatch` holds `dispatch_graph`'s eleven fields**
(nauty.c:268): `DispatchGraphAt` at the static `dispatch`, whose first 88
bytes are a slot of alignment 8, `dispatch_graph`'s 88 bytes written over
them. -/
theorem dispatch_copied {m : Mem} {bs : List AByte}
    (hs : SlotAt m (S.blk uNauty "dispatch") 0 88 8)
    (hbs : bytesAt m (S.blk uNaugraph "dispatch_graph") 0 88 = some bs)
    (hg : DispatchGraphAt S m (S.blk uNaugraph "dispatch_graph")) :
    DispatchGraphAt S (setMem m (S.blk uNauty "dispatch") 0 bs) (S.blk uNauty "dispatch") := by
  obtain ⟨h0, h8, h16, h24, h32, h40, h48, h56, h64, h72, h80⟩ := hg
  have c := fun {off : Nat} (h8' : off + 8 ≤ 88) (hal : 8 ∣ off) {p : Ptr}
      (hp : ptrCellAt m (S.blk uNaugraph "dispatch_graph") off 8 = some p) =>
    ptrCellAt_copy hs hbs h8' hal hp
  exact ⟨c (off := 0) (by decide) (by decide) h0, c (off := 8) (by decide) (by decide) h8,
    c (off := 16) (by decide) (by decide) h16, c (off := 24) (by decide) (by decide) h24,
    c (off := 32) (by decide) (by decide) h32, c (off := 40) (by decide) (by decide) h40,
    c (off := 48) (by decide) (by decide) h48, c (off := 56) (by decide) (by decide) h56,
    c (off := 64) (by decide) (by decide) h64,
    nullAt_copy hs hbs (off := 72) (by decide) (by decide) h72, nullAt_copy hs hbs (off := 80) (by decide) (by decide) h80⟩

/-- **The search's dispatch for `m_arg > 1`** (`n > 64`): 274-277 write
nothing, `refine` stays at 24. -/
theorem dispatchAt_big {m : Mem} {n : Nat} (hn : 64 < n) (h : DispatchGraphAt S m (S.blk uNauty "dispatch")) :
    DispatchAt S m n := by
  obtain ⟨h0, h8, h16, h24, -, h40, h48, -⟩ := h
  refine ⟨h0, h8, h16, ?_, h40, h48⟩
  simpa [show ¬ n ≤ 64 by omega] using h24

/-- **The search's dispatch for `m_arg == 1`** (`n ≤ 64`): 277 writes
`refine1`'s pointer (`ptrFrags`, the bytes a pointer assignment stores)
at offset 24, which reads back there (`ptrCellAt_storePtrMem`, the cell
readable at alignment 8), and leaves the other fields. -/
theorem dispatchAt_small {m : Mem} {n : Nat} (hn : n ≤ 64) (h : DispatchGraphAt S m (S.blk uNauty "dispatch"))
    (hr : ReadAt m (S.blk uNauty "dispatch") 24 8 8) :
    DispatchAt S (setMem m (S.blk uNauty "dispatch") 24 (ptrFrags (.blk (S.blk uNaugraph "refine1") 0 .whole))) n := by
  have h24 := ptrCellAt_storePtrMem hr (.blk (S.blk uNaugraph "refine1") 0 .whole)
  obtain ⟨h0, h8, h16, -, -, h40, h48, -⟩ := h
  have hl : (ptrFrags (.blk (S.blk uNaugraph "refine1") 0 .whole)).length = 8 := by simp [ptrFrags]
  have k := fun (off : Nat) (hd : off + 8 ≤ 24 ∨ 24 + 8 ≤ off) =>
    ptrCellAt_setMem_disjoint (m := m) (b := S.blk uNauty "dispatch") (off := 24)
      (bs := ptrFrags (.blk (S.blk uNaugraph "refine1") 0 .whole)) (off' := off) (al' := 8) (by rw [hl]; exact hd)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold PtrAt; rw [k 0 (by decide)]; exact h0
  · unfold PtrAt; rw [k 8 (by decide)]; exact h8
  · unfold PtrAt; rw [k 16 (by decide)]; exact h16
  · simpa [hn, PtrAt] using h24
  · unfold PtrAt; rw [k 40 (by decide)]; exact h40
  · unfold PtrAt; rw [k 48 (by decide)]; exact h48

/-! ### The dispatch functions' blocks at startup -/

/-- **Block `b` is unit `u`'s function `f`**, live (the callee of a call
through a pointer to the block's start). -/
def FnBlockAt (m : Mem) (b : BlockId) (u : Nat) (f : String) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) f

/-- The object declarations of a symbol, from the units. -/
def objDeclsU (us : List Ast.Program) (s : Sym) : List (Nat × GlobalVar) :=
  (unitsOfU us s).flatMap fun (u, P) =>
    (P.globals.toList.filter fun g => decide (symOf u g.symbol g.linkage = s)).map (u, ·)

theorem objDecls_eq (L : Linked) (s : Sym) : L.objDecls s = objDeclsU L.units s := rfl

/-- **Unit `u` defines the function `f`**, the only definition of its
symbol, which no object shares (checked on the units). -/
def fnStartB (u : Nat) (f : String) : Bool :=
  match unitProg u with
  | some p => match declLinkage p f with
    | some l => resolvesB p f && (symOf u f l).name == f && (objDeclsU General.units (symOf u f l)).isEmpty &&
        ((funDeclsU General.units (symOf u f l)).filterMap fun (x : Nat × FunctionDecl) => x.2.body.map fun _ => x.1) == [u]
    | none => false
  | none => false

/-- The functions of `dispatch_graph`, all naugraph.c's. -/
def dispatchFns : List String :=
  ["isautom", "testcanlab", "updatecan", "refine", "refine1", "cheapautom", "targetcell", "naugraph_freedyn",
    "naugraph_check"]

theorem dispatchFns_ok : dispatchFns.all (fnStartB uNaugraph) = true := by decide +kernel

section
variable {L : Linked} (S : NautyLink L) (hU : L.units = General.units) {m : Mem} (hm : InitMem L m)
include hU hm

/-- **A function a unit defines has its block at startup**, of kind
`.function (some u) f`. -/
theorem fn_start {u : Nat} {f : String} (h : fnStartB u f = true) : FnBlockAt m (S.blk u f) u f := by
  unfold fnStartB at h
  cases hp : unitProg u with
  | none => rw [hp] at h; cases h
  | some p =>
    simp only [hp] at h
    cases hl : declLinkage p f with
    | none => simp only [hl] at h; cases h
    | some l =>
      simp only [hl, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
      obtain ⟨⟨⟨hr, hn⟩, ho⟩, hd⟩ := h
      have hres := S.resolves u p f hp (resolves_of hr)
      have hsym := syms_of_resolve (S.units u p hp) hl hres
      obtain ⟨blk, hget, hib, halive, -, -⟩ := hm.blocks _ _ hsym
      have ho' : L.objDecls (symOf u f l) = [] := by rw [objDecls_eq, hU]; exact ho
      have hdefs : (L.funDefs (symOf u f l)).map (·.1) = [u] := by
        rw [← hd, Linked.funDefs, funDecls_eq, hU, List.map_filterMap]
        congr 1; funext x; rcases x with ⟨u', d⟩; cases hb : d.body <;> simp [hb]
      refine ⟨blk, hget, halive, ?_⟩
      cases hib with
      | fnUnit hf hk =>
        rw [hf] at hdefs
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hdefs
        rw [hk, hdefs, hn]
      | fnEnv _ hf => rw [hf] at hdefs; cases hdefs
      | objUnit hd' =>
        rw [Linked.objDefs, ho'] at hd'; cases hd'
      | objEnv hmem => rw [ho'] at hmem; cases hmem

/-- **Each of `dispatch_graph`'s functions has its block at startup.** -/
theorem dispatchFns_start : ∀ f ∈ dispatchFns, FnBlockAt m (S.blk uNaugraph f) uNaugraph f := fun f hf =>
  fn_start S hU hm (List.all_eq_true.1 dispatchFns_ok f hf)
end

end LvccNautyProofs.Top

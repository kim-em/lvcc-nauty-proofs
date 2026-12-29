/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Top.Dispatch

/-!
# `stdout`'s cell at startup (the witness of `DensenautySpec`'s cell form)

nauty.c:393 reads `stdout` (`outfile = (options->outfile == NULL ? stdout :
options->outfile);`). `DensenautySpec`'s pre says its 8-byte cell is one whole
pointer (`ptrCellAt`) or eight integer bytes in a block `ReadOK` reads at
offset 0 with 8 bytes and alignment 8. Here:

* `stdout_block`: at a startup memory (`InitMem`), `stdout`'s block is an
  external object (`InitBlock.objEnv`: every unit only declares it) of type
  `FILE *`, so of 8 bytes on x86-64 (`NautyLink.target`), aligned to 8 and with
  no volatile bit (`ReadOK blk 0 8 8`), holding `EnvBytes`;
* `stdout_cell_of_initMem`: so the cell form holds there. A byte of a whole
  pointer group at `j` has `j + 8 ≤ 8`, so `j = 0`, and the cell is that
  pointer; otherwise every byte is an integer;
* `stdout_cell_frame`: the form is kept by any memory change that leaves
  `stdout`'s block as it is, as `main`'s prefix does up to the call.
-/

namespace LvccNautyProofs.C.StdoutCell

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.NautyCanonIO LvccNautyProofs.Spec LvccNautyProofs.Top

/-- The symbol `stdout` (external linkage). -/
def stdoutSym : Sym := symOf uNauty "stdout" .external

/-- A declaration of `stdout`: 8 bytes, alignment a multiple of 8, no
volatile bit, in its unit's tables. -/
def stdoutDeclB (d : Nat × GlobalVar) : Bool :=
  match General.units[d.1]? with
  | some p => objSize Target.x86_64_linux p.composites p.enums d.2.type.ty == some 8 && d.2.align % 8 == 0 &&
      volFreeIn p.composites d.2.type
  | none => false

/-- **`stdout` on the six units**: nauty.c gives it external linkage and
uses it; no unit declares a function or defines an object of that symbol;
and every declaration of it passes `stdoutDeclB`. -/
def stdoutB : Bool :=
  decide (declLinkage nauty "stdout" = some .external) && resolvesB nauty "stdout" &&
    (funDeclsU General.units stdoutSym).isEmpty && (objDefsU General.units stdoutSym).isEmpty &&
    (objDeclsU General.units stdoutSym).all stdoutDeclB

theorem stdoutB_ok : stdoutB = true := by decide +kernel

variable {L : Linked} (S : NautyLink L) (hU : L.units = General.units)

include S hU in
/-- Every declaration of `stdout` in the link passes `stdoutDeclB`, read in
the link's tables. -/
theorem stdout_decl {d : Nat × GlobalVar} (hd : d ∈ L.objDecls stdoutSym) :
    objSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty = some 8 ∧ d.2.align % 8 = 0 ∧
      volFreeIn (L.comps d.1) d.2.type = true := by
  have h := stdoutB_ok
  simp only [stdoutB, Bool.and_eq_true, List.all_eq_true] at h
  have hb := h.2 d (by rw [objDecls_eq, hU] at hd; exact hd)
  unfold stdoutDeclB at hb
  cases hq : General.units[d.1]? with
  | none => rw [hq] at hb; cases hb
  | some p =>
    rw [hq] at hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨⟨hsz, hal⟩, hv⟩ := hb
    have hc : L.comps d.1 = p.composites := by simp only [Linked.comps, hU, hq]
    have he : L.enums d.1 = p.enums := by simp only [Linked.enums, hU, hq]
    rw [hc, he, S.target]
    exact ⟨hsz, hal, hv⟩

variable {m : Mem} (hm : InitMem L m)
include hU hm

/-- **`stdout`'s block at startup**: 8 bytes, read whole at offset 0 with
alignment 8 (`ReadOK`), holding the environment's bytes (`EnvBytes`). -/
theorem stdout_block : ∃ blk, m.blocks (S.blk uNauty "stdout") = some blk ∧ blk.size = 8 ∧
    ReadOK blk 0 8 8 ∧ EnvBytes L m blk := by
  have h := stdoutB_ok
  simp only [stdoutB, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨hl, hr⟩, hf⟩, ho⟩, -⟩ := h
  have hres := S.resolves uNauty nauty "stdout" rfl (resolves_of hr)
  have hsym := syms_of_resolve (S.units uNauty nauty rfl) hl hres
  obtain ⟨blk, hget, hib, halive, -, -⟩ := hm.blocks _ _ hsym
  have hf' : L.funDecls stdoutSym = [] := by rw [funDecls_eq, hU]; exact hf
  have ho' : L.objDefs stdoutSym = [] := by rw [objDefs_eq, hU]; exact ho
  change InitBlock L stdoutSym blk at hib
  cases hib with
  | fnUnit hd => rw [Linked.funDefs, hf'] at hd; cases hd
  | fnEnv hd => exact absurd hf' hd
  | objUnit hd => rw [ho'] at hd; cases hd
  | @objEnv u g _ hmem _ hsz halign _ hkind howner _ hty =>
    obtain ⟨hs8, hal8, -⟩ := stdout_decl S hU hmem
    have hsize : blk.size = 8 := hsz (u, g) hmem 8 hs8
    have hobj : blk.isObject = true := by simp [Block.isObject, hkind]
    have hvol : blockVolFree blk = true := by
      obtain ⟨d, hd, hdt, -⟩ := hty
      rw [blockVolFree, hdt, Linked.declTy]
      exact tyVolFree_of_volFreeIn (stdout_decl S hU hd).2.2
    refine ⟨blk, hget, hsize, ⟨by decide, halive, hobj, by omega, ?_, Nat.dvd_zero _, by decide, hvol⟩,
      hm.envBytes _ blk hget howner hobj⟩
    exact .inl (by rw [halign]; exact Nat.dvd_of_mod_eq_zero hal8)

/-- **The cell form at startup** (`DensenautySpec`'s cell conjunct for
`stdout`, nauty.c:393): one whole pointer, or eight integer bytes in a block
`ReadOK` reads. -/
theorem stdout_cell_of_initMem :
    (∃ v, ptrCellAt m (S.blk uNauty "stdout") 0 8 = some v) ∨
      ∃ (blk : Block) (ns : List (BitVec 8)), m.blocks (S.blk uNauty "stdout") = some blk ∧ ReadOK blk 0 8 8 ∧
        Mem.getBytes blk 0 8 = ns.map AByte.int := by
  obtain ⟨blk, hget, hsz, hok, he⟩ := stdout_block S hU hm
  by_cases hp : ∃ i, i < 8 ∧ ¬ ∃ v, blk.contents i = .int v
  · left
    obtain ⟨i, hi, hni⟩ := hp
    rcases he i (by omega) with hint | ⟨j, b, off, tb, hj, hij, hj8, hbytes, -⟩
    · exact absurd hint hni
    · have hj0 : j = 0 := by omega
      subst hj0
      refine ⟨.blk b off .whole, ?_⟩
      simp only [ptrCellAt, hget, ite_eq_left hok, hbytes]
      rw [show (List.range 8).map (fun k => (AByte.frag (.blk b off .whole) k)) =
        [.frag (.blk b off .whole) 0, .frag (.blk b off .whole) 1, .frag (.blk b off .whole) 2,
          .frag (.blk b off .whole) 3, .frag (.blk b off .whole) 4, .frag (.blk b off .whole) 5,
          .frag (.blk b off .whole) 6, .frag (.blk b off .whole) 7] from rfl]
      simp only [Mem.wholePtr]
      exact ite_eq_left rfl
  · right
    refine ⟨blk, (List.range 8).map fun i => match blk.contents i with | .int v => v | _ => 0, hget, hok, ?_⟩
    simp only [Mem.getBytes, List.map_map, Nat.zero_add]
    apply List.map_congr_left
    intro i hi
    have hv : ∃ v, blk.contents i = .int v :=
      Classical.byContradiction fun hn => hp ⟨i, List.mem_range.1 hi, hn⟩
    obtain ⟨v, hv⟩ := hv
    simp [hv]

omit hU hm in
/-- **The cell form is kept** from `m` to `M` when `stdout`'s block is the
same in both (`main`'s prefix up to the `densenauty` call changes no block
of a symbol but canonio's `options`). -/
theorem stdout_cell_frame {M : Mem} (hb : M.blocks (S.blk uNauty "stdout") = m.blocks (S.blk uNauty "stdout"))
    (h : (∃ v, ptrCellAt m (S.blk uNauty "stdout") 0 8 = some v) ∨
      ∃ (blk : Block) (ns : List (BitVec 8)), m.blocks (S.blk uNauty "stdout") = some blk ∧ ReadOK blk 0 8 8 ∧
        Mem.getBytes blk 0 8 = ns.map AByte.int) :
    (∃ v, ptrCellAt M (S.blk uNauty "stdout") 0 8 = some v) ∨
      ∃ (blk : Block) (ns : List (BitVec 8)), M.blocks (S.blk uNauty "stdout") = some blk ∧ ReadOK blk 0 8 8 ∧
        Mem.getBytes blk 0 8 = ns.map AByte.int := by
  rcases h with ⟨v, hv⟩ | ⟨blk, ns, hg, hok, hbs⟩
  · exact .inl ⟨v, by simp only [ptrCellAt, hb] at hv ⊢; exact hv⟩
  · exact .inr ⟨blk, ns, by rw [hb]; exact hg, hok, hbs⟩

/-- info: 'LvccNautyProofs.C.StdoutCell.stdout_cell_of_initMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stdout_cell_of_initMem

/-- info: 'LvccNautyProofs.C.StdoutCell.stdout_cell_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stdout_cell_frame

end LvccNautyProofs.C.StdoutCell

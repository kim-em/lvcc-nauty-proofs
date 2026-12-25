/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.NextBody
import LvccNautyProofs.C.CondEval
import LvccNautyProofs.C.IncCmpV
import LvccNautyProofs.Model.Next
import TrackerTheorems.Logic.Frame
import TrackerTheorems.Logic.CastCall
import TrackerTheorems.Logic.MemOK
import TrackerTheorems.Logic.PushedE
import TrackerTheorems.Logic.Bits
import VerifiedCCLogic.SubVals
import VerifiedCCLogic.Arrays

/-!
# `nextelement`'s activation, entry and values

The activation of `nextelement` (`nPA`: `set1`, `m`, `pos` at blocks `b`,
`b + 1`, `b + 2`; `nA`: `setwd`, `w` at `b + 3`, `b + 4`), its entry memory
(`nEntry`), and the values of its expressions: the reads of its locals,
`set1[i]` (`pv_setAt`, from `SetBlk`), `leftbit[i]` (`pv_lbAt`, from
`LbTab`), the masks and shifts on `setword`s, and `FIRSTBITNZ(setwd)` as a
`?:` evaluation (`cs_fb`: `CS`, `CondEval.lean`).
-/

namespace LvccNautyProofs.C

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.NautyCanonIO
  LvccNautyProofs

/-! ### The activation -/

/-- `nextelement`'s activation at entry. -/
abbrev nPA (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u nextDecl nextBody) ["set1", "m", "pos"] b

/-- The activation of its block. -/
abbrev nA (u : Nat) (b : BlockId) : Act := bindFrom (nPA u b) ["setwd", "w"] (b + 3)

/-- `nextelement`'s local `x`. -/
def nLV (x : String) : LocalVar := ((Act.start 0 nextDecl nextBody).localVar x).get!

/-- The memory at entry from the caller's `m`. -/
abbrev nEntry (L : Linked) (u : Nat) (m : Mem) (p : Ptr) (mv pos : Int) : Mem :=
  pushArgs (L.declTy u) m nextBody.params.toList [.ptr p, .int mv, .int pos]

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem nA_lv {x : String} (hx : x = "setwd" ∨ x = "w") : (nA u b).localVar x = some (nLV x) := by
  rcases hx with rfl | rfl <;> rfl
theorem nPA_lv {x : String} (hx : x = "setwd" ∨ x = "w") : (nPA u b).localVar x = some (nLV x) := by
  rcases hx with rfl | rfl <;> rfl

theorem nA_set1 : (nA u b).locals "set1" = some b := by simp [Act.bind, bindFrom]
theorem nA_m : (nA u b).locals "m" = some (b + 1) := by simp [Act.bind, bindFrom]
theorem nA_pos : (nA u b).locals "pos" = some (b + 2) := by simp [Act.bind, bindFrom]
theorem nA_setwd : (nA u b).locals "setwd" = some (b + 3) := by simp [Act.bind, bindFrom]
theorem nA_w : (nA u b).locals "w" = some (b + 4) := by simp [Act.bind, bindFrom]
theorem nA_fn : (nA u b).fn = nextDecl := by rfl

theorem nA_declVol {x : String} (hx : x = "set1" ∨ x = "m" ∨ x = "pos" ∨ x = "setwd" ∨ x = "w") :
    declVol ⟨L, nA u b⟩ (.local x) = false := by
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem nLV_w (hT : L.target = Target.x86_64_linux) : IntVar L.target (nLV "w") 4 true := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem nLV_setwd (hT : L.target = Target.x86_64_linux) : ObjVar L.target (nLV "setwd") 8 := by
  rw [hT]
  exact ⟨fun _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, (fun e l h => by cases h), rfl, by decide⟩

theorem nextBody_params : ∃ p₁ p₂ p₃, nextBody.params.toList = [p₁, p₂, p₃] ∧ PtrParam Target.x86_64_linux p₁ ∧
    IntParam Target.x86_64_linux p₂ 4 true ∧ IntParam Target.x86_64_linux p₃ 4 true :=
  ⟨_, _, _, rfl, PtrParam.x86 rfl rfl (by intro _ _ _ h; cases h) rfl, IntParam.x86 rfl rfl rfl (by simp [x86Ints]),
    IntParam.x86 rfl rfl rfl (by simp [x86Ints])⟩

theorem nextBody_names : nextBody.params.toList.map (·.var.name) = ["set1", "m", "pos"] := by rfl

variable (hT : L.target = Target.x86_64_linux)
include hT

omit hT in
theorem fits_int {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) : Fits true 4 x := by
  simp only [Fits, ↓reduceIte]; omega

theorem nArgs_fit (p : Ptr) {mv pos : Int} (hm0 : -2 ^ 31 ≤ mv) (hm1 : mv < 2 ^ 31) (hp0 : -2 ^ 31 ≤ pos)
    (hp1 : pos < 2 ^ 31) : ArgsFit L.target nextBody.params.toList [.ptr p, .int mv, .int pos] := by
  obtain ⟨p₁, p₂, p₃, he, h₁, h₂, h₃⟩ := nextBody_params
  rw [he, hT]; exact .ptr h₁ (.int h₂ (fits_int hm0 hm1) (.int h₃ (fits_int hp0 hp1) .nil))

/-- The facts of the entry memory the proof uses. -/
theorem nEntry_facts (m : Mem) (p : Ptr) {mv pos : Int} (hm0 : -2 ^ 31 ≤ mv) (hm1 : mv < 2 ^ 31)
    (hp0 : -2 ^ 31 ≤ pos) (hp1 : pos < 2 ^ 31) :
    Pushed m (nEntry L u m p mv pos) 3 ∧ (nEntry L u m p mv pos).next = m.next + 3 ∧
      ptrCellAt (nEntry L u m p mv pos) m.next 0 8 = some p ∧
      cellVal (nEntry L u m p mv pos) (m.next + 1) 4 true 4 = some mv ∧
      cellVal (nEntry L u m p mv pos) (m.next + 2) 4 true 4 = some pos := by
  have hf := nArgs_fit hT p hm0 hm1 hp0 hp1
  obtain ⟨p₁, p₂, p₃, he, h₁, h₂, h₃⟩ := nextBody_params
  have hf' : ArgsFit L.target [p₁, p₂, p₃] [.ptr p, .int mv, .int pos] := he ▸ hf
  have h₂' : IntParam L.target p₂ 4 true := hT ▸ h₂
  have h₃' : IntParam L.target p₃ 4 true := hT ▸ h₃
  refine ⟨pushArgs_pushed hf m, pushArgs_next hf m, ?_, ?_, ?_⟩
  · simpa using (pushArgs_ptr (dt := L.declTy u) hf m 0 (by simp) rfl).1
  · have := pushArgs_cell (dt := L.declTy u) hf' m 1 (by simp) (x := mv) rfl (n := 4) (sg := true) h₂'
    simp only [nEntry, he]; simpa using this
  · have := pushArgs_cell (dt := L.declTy u) hf' m 2 (by simp) (x := pos) rfl (n := 4) (sg := true) h₃'
    simp only [nEntry, he]; simpa using this

end

/-! ### Accesses and conversions -/

section
variable {L : Linked} (hT : L.target = Target.x86_64_linux)
include hT

theorem acc_tI {es : Array EnumInfo} : accessOf L.target es tI = some (.int 4 true, 4) := by rw [hT]; rfl
theorem acc_tCI {es : Array EnumInfo} : accessOf L.target es tCI = some (.int 4 true, 4) := by rw [hT]; rfl
theorem acc_tSW {es : Array EnumInfo} : accessOf L.target es tSW = some (.int 8 false, 8) := by rw [hT]; rfl
theorem acc_tSETC {es : Array EnumInfo} : accessOf L.target es tSETC = some (.int 8 false, 8) := by rw [hT]; rfl
theorem acc_tPSET {es : Array EnumInfo} : accessOf L.target es tPSET = some (.ptr, 8) := by rw [hT]; rfl

theorem convInt_ulong' {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) : convInt L.target .ulong x = x :=
  convInt_unsigned (by decide) (by rw [hT]; rfl) h0 (by rw [hT]; exact h1)

theorem convInt_int' {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) : convInt L.target .int x = x := by
  have hw : L.target.intWidth .int = 32 := by rw [hT]; rfl
  exact convInt_signed (by decide) (by rw [hT]; rfl) (by rw [hw]; decide) (by rw [hw]; simpa using h0)
    (by rw [hw]; simpa using h1)
end

/-! ### Integer arithmetic -/

theorem ia_and64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    intArith .bitAnd false 64 (a : Int) (b : Int) = some ((a &&& b : Nat) : Int) := by
  have e1 : BitVec.ofInt 64 (a : Int) = BitVec.ofNat 64 a := by simp
  have e2 : BitVec.ofInt 64 (b : Int) = BitVec.ofNat 64 b := by simp
  simp only [intArith]
  rw [e1, e2, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  rfl

theorem ia_shr64 (s : Nat) {r : Nat} (hr : r < 64) :
    intArith .shr false 64 (s : Int) (r : Int) = some ((s >>> r : Nat) : Int) := by
  simp only [intArith]
  split
  · omega
  rw [Int.toNat_natCast, Nat.shiftRight_eq_div_pow]
  push_cast
  rfl

theorem ia_shr32 (x : Int) : intArith .shr true 32 x 6 = some (x / 64) := by
  simp [intArith]

theorem ia_and32_63 {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) : intArith .bitAnd true 32 x 63 = some (x % 64) := by
  simp only [intArith, ↓reduceIte]
  have e1 : BitVec.ofInt 32 x = BitVec.ofNat 32 x.toNat := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega
  rw [e1, show BitVec.ofInt 32 63 = BitVec.ofNat 32 63 by rfl, BitVec.toInt_eq_toNat_cond]
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32),
    show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have : x.toNat % 2 ^ 6 < 64 := Nat.mod_lt _ (by decide)
  simp only [show 2 * (x.toNat % 2 ^ 6) < 2 ^ 32 by omega, ↓reduceIte, Option.some.injEq]
  have h2 : ((x.toNat % 2 ^ 6 : Nat) : Int) = x % 64 := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg h0]; rfl
  simpa using h2

theorem ia_shl32_6 {x : Int} (h0 : 0 ≤ x) (h1 : x * 64 < 2 ^ 31) : intArith .shl true 32 x 6 = some (x * 64) := by
  simp only [intArith, ↓reduceIte]
  simp only [show ¬ ((6 : Int) < 0 ∨ ((32 : Nat) : Int) ≤ 6) by omega, ↓reduceIte, Option.some.injEq]
  show wrapInt true 4 (x * 2 ^ (6 : Int).toNat) = _
  rw [show (2 : Int) ^ (6 : Int).toNat = 64 by rfl]
  exact wrapInt_signed (by simp; omega) (by simp; omega) (by decide)

theorem ia_add32 {x y : Int} (h0 : -2 ^ 31 ≤ x + y) (h1 : x + y < 2 ^ 31) : intArith .add true 32 x y = some (x + y) :=
  intArith_add_signed ⟨by simp; omega, by simp; omega⟩

theorem wrapInt_unsigned' {n : Nat} {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ (8 * n)) : wrapInt false n x = x := by
  simp only [wrapInt, Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.toNat_ofInt]
  have : (2 : Int) ^ (8 * n) = ((2 ^ (8 * n) : Nat) : Int) := by push_cast; rfl
  rw [← this, Int.emod_eq_of_lt h0 h1]
  exact Int.toNat_of_nonneg h0

/-! ### Values of nodes -/

section
variable {X : Ctx} {M : Mem}

theorem pv_arith {o : ArithOp} {k : ArithKind} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat}
    {l : SrcPos} {sg : Bool} {w : Nat} {x y : Int} (hta : intTy a.ty = true) (htb : intTy b.ty = true)
    (hk : arithIntOf k = some (sg, w)) (ha : pureVal X M a = some x) (hb : pureVal X M b = some y) :
    pureVal X M (.mk (.arith o k a b fe) ty cat l) = intArith o sg w x y := by
  rw [pureVal]; simp [hta, htb, hk, ha, hb]

theorem pv_cmp {o : CmpOp} {k : CmpKind} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat}
    {l : SrcPos} {x y : Int} (hk : cmpIsInt k = true) (hta : intTy a.ty = true) (htb : intTy b.ty = true)
    (ha : pureVal X M a = some x) (hb : pureVal X M b = some y) :
    pureVal X M (.mk (.cmp o k a b fe) ty cat l) = some (if cmpNum o x y then 1 else 0) := by
  rw [pureVal]; simp [hk, hta, htb, ha, hb]

theorem pv_cst {v : Int} {t : QualType} {l : SrcPos} : pureVal X M (cst v t l) = some v := rfl

theorem pv_rdL {x : String} {t : QualType} {l₁ l₂ : SrcPos} {bx : BlockId} {n : Nat} {s : Bool} {al : Nat} {v : Int}
    (ht : intTy t = true) (hd : declVol X (.local x) = false) (hb : X.act.locals x = some bx)
    (ha : accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al)) (hc : cellVal M bx n s al = some v) :
    pureVal X M (rdL x t l₁ l₂) = some v := by
  simp only [pureVal]; rw [readVal_eq ht hd hb ha, hc]

/-- `(unsigned long) 0`, by the usual arithmetic conversions. -/
theorem pv_zeroUL (hT : X.L.target = Target.x86_64_linux) {l₁ l₂ : SrcPos} :
    pureVal X M (.mk (.conv .usualArith (cst 0 tI l₁) false false []) tUL .rvalue l₂) = some 0 := by
  rw [pureVal]
  · simp [intConvKind, pv_cst, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, hT]
    rfl
  · intro _ _ _ h; cases h
  · intro _ _ _ _ h; cases h
  · intro _ _ _ _ _ h; cases h

/-- `-1`. -/
theorem pv_neg1 {l₁ l₂ : SrcPos} :
    pureVal X M (.mk (.unary .neg (.signed 32) (cst 1 tI l₁)) tI .rvalue l₂) = some (-1) := by
  rw [pureVal]; simp [pv_cst, arithIntOf, intUnary, checkS, FitsSigned, intTy, Ast.Expr.ty, QualType.ty, QualType.quals]
end

/-! ### The set and the table -/

/-- **The block `bs` holds the words `ws` from offset `off`**: a live
object block with room for them, word `i` at `off + 8 i`. -/
structure SetBlk (bs : BlockId) (off : Nat) (ws : List (BitVec 64)) (m : Mem) : Prop where
  blk : ∃ blk, m.blocks bs = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ off + 8 * ws.length ≤ blk.size
  val : ∀ i, i < ws.length → cellValAt m bs (off + 8 * i) 8 false 8 = some (wordN ws i : Int)

/-- **The block `bl` holds `leftbit`**: a live object block of at least
1024 bytes, aligned to 4, entry `j` at `4 j`. -/
structure LbTab (bl : BlockId) (m : Mem) : Prop where
  blk : ∃ blk, m.blocks bl = some blk ∧ DecayOK blk 0 4 ∧ 1024 ≤ blk.size
  val : ∀ j, j < 256 → cellValAt m bl (4 * j) 4 true 4 = some (lbN j : Int)

theorem SetBlk.of_blocks {bs : BlockId} {off : Nat} {ws : List (BitVec 64)} {m m' : Mem} (h : SetBlk bs off ws m)
    (he : m'.blocks bs = m.blocks bs) : SetBlk bs off ws m' := by
  obtain ⟨⟨blk, hb, hr⟩, hc⟩ := h
  exact ⟨⟨blk, he.trans hb, hr⟩, fun i hi => by rw [cellValAt_eqB he]; exact hc i hi⟩

theorem LbTab.of_blocks {bl : BlockId} {m m' : Mem} (h : LbTab bl m) (he : m'.blocks bl = m.blocks bl) :
    LbTab bl m' := by
  obtain ⟨⟨blk, hb, hr⟩, hc⟩ := h
  exact ⟨⟨blk, he.trans hb, hr⟩, fun j hj => by rw [cellValAt_eqB he]; exact hc j hj⟩

/-- `leftbit`'s global. -/
def lbG : GlobalVar := (nautil.globals.toList.find? (·.symbol == "leftbit")).get!

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

/-- **`set1[i]`**, for `set1` holding the pointer `off` bytes into `bs` and
`i` of value `k` below the words' count. -/
theorem pv_setAt {bs : BlockId} {off : Nat} {ws : List (BitVec 64)} (hS : SetBlk bs off ws M)
    (hp : ptrCellAt M b 0 8 = some (.blk bs off .whole)) {i : Ast.Expr} {k : Nat}
    (hi : pureVal ⟨L, nA u b⟩ M i = some (k : Int)) (hk : k < ws.length) (a₁ a₂ p₃ p₄ p₅ : SrcPos) :
    pureVal ⟨L, nA u b⟩ M (setAt i a₁ a₂ p₃ p₄ p₅) = some (wordN ws k : Int) := by
  obtain ⟨⟨blk, hb, hal, hobj, hsz⟩, hc⟩ := hS
  have hpp : ptrVal ⟨L, nA u b⟩ M (rdL "set1" tPSET a₁ a₂) = some (.blk bs off .whole) :=
    ptrVal_rdLocal rfl (nA_declVol (.inl rfl)) nA_set1 (acc_tPSET hT) hp
  have hpa := ptrVal_ptrAdd (sz := 8) (pt := tPSET) (cat := .rvalue) (l := p₃) hpp hi hb hal hobj (by omega)
    (by omega) (by push_cast; omega)
  rw [setAt, pureVal_derefInt rfl (by simp [volFree, namedObj, ptrObj]) hpa (acc_tSETC hT)]
  rw [show ((off : Int) + (k : Int) * (8 : Nat)).toNat = off + 8 * k by omega]; exact hc k hk

theorem decay_lb (a : Act) (l : SrcPos) :
    decayExtent L a M (.mk (.var (.global "leftbit" none)) tLBT .lvalue l) = (0, 4) := by
  rw [decayExtent_arrayVar rfl]
  have e := arrayExtent_int (T := L.target) (P := L.prog a.unit) (k := .int) (q := qC) (an := none)
    (n := 256) (sz := 4) (al := 4) (by rw [hT]; rfl) (by rw [hT]; rfl)
  simp only [QualType.ty, QualType.quals] at e ⊢
  rw [e]; rfl

/-- **`leftbit[i]`**, for `i` of value `k < 256`. -/
theorem pv_lbAt (hu : L.units[u]? = some nautil) {bl : BlockId} (hres : L.resolve u "leftbit" = some bl)
    (hLB : LbTab bl M) {i : Ast.Expr} {k : Nat} (hi : pureVal ⟨L, nA u b⟩ M i = some (k : Int)) (hk : k < 256)
    (p₁ p₂ p₃ p₄ p₅ : SrcPos) : pureVal ⟨L, nA u b⟩ M (lbAt i p₁ p₂ p₃ p₄ p₅) = some (lbN k : Int) := by
  obtain ⟨⟨blk, hbk, hok, hsz⟩, hv⟩ := hLB
  have ht := pureVal_globalElem (X := ⟨L, nA u b⟩) (m := M) (g := lbG) (s := "leftbit") (t := tLBT)
    (el := tCI) (len := .fixed 256) (q := q0) (an := none) (pt := tPCI) (pt' := tPCI) (ty := tI) (cat := .rvalue)
    (l := p₁) (l₁ := p₂) (l₂ := p₃) (l₃ := p₄) (l₄ := p₅) (f₁ := false) (f₂ := false)
    (f₃ := false) (f₄ := false) (rp := []) (rp₂ := []) (sb := true) (sz := 4) hu rfl rfl rfl rfl rfl hres hbk
    (by rw [decay_lb hT]; exact hok) hi (by omega) (by push_cast; omega) rfl (acc_tCI hT)
  rw [show (((k : Int) * ((4 : Nat) : Int))).toNat = 4 * k by omega, hv k hk] at ht
  exact ht
end

/-! ### `FIRSTBITNZ(setwd)` -/

theorem shr_lt {x k : Nat} (h : x < 2 ^ (k + 8)) : x >>> k < 256 := by
  rw [Nat.shiftRight_eq_div_pow]
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (by rw [Nat.pow_add] at h; omega)

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
  {x : Nat} (hx : cellVal M (b + 3) 8 false 8 = some (x : Int)) (hx64 : x < 2 ^ 64)
include hT hx

theorem pv_sw (l₁ l₂ : SrcPos) : pureVal ⟨L, nA u b⟩ M (rdL "setwd" tSW l₁ l₂) = some (x : Int) :=
  pv_rdL rfl (nA_declVol (.inr (.inr (.inr (.inl rfl))))) nA_setwd (acc_tSW hT) hx

include hx64 in
theorem pv_mask {Mk : Int} {Mn : Nat} (hM : Mk = (Mn : Int)) (h1 : Mn < 2 ^ 64) (l₁ l₂ l₃ l₄ : SrcPos) :
    pureVal ⟨L, nA u b⟩ M (.mk (.arith .bitAnd (.unsigned 64) (rdL "setwd" tSW l₁ l₂) (cst Mk tUL l₃) false) tUL
      .rvalue l₄) = some ((x &&& Mn : Nat) : Int) := by
  rw [pv_arith rfl rfl rfl (pv_sw hT hx l₁ l₂) pv_cst, hM, ia_and64 hx64 h1]

theorem pv_shr {r : Int} {rn : Nat} (hr : r = (rn : Int)) (h1 : rn < 64) (l₁ l₂ l₃ l₄ : SrcPos) :
    pureVal ⟨L, nA u b⟩ M (.mk (.arith .shr (.unsigned 64) (rdL "setwd" tSW l₁ l₂) (cst r tI l₃) false) tSW
      .rvalue l₄) = some ((x >>> rn : Nat) : Int) := by
  rw [pv_arith rfl rfl rfl (pv_sw hT hx l₁ l₂) pv_cst, hr, ia_shr64 x h1]

omit hx in
theorem pv_leaf (hu : L.units[u]? = some nautil) {bl : BlockId} (hres : L.resolve u "leftbit" = some bl)
    (hLB : LbTab bl M) {c' : Int} {c : Nat} (hc : c' = (c : Int)) (hc1 : c ≤ 56) {i : Ast.Expr} {k : Nat}
    (hi : pureVal ⟨L, nA u b⟩ M i = some (k : Int)) (hk : k < 256) (l₀ p₁ p₂ p₃ p₄ p₅ l₆ : SrcPos) :
    pureVal ⟨L, nA u b⟩ M (.mk (.arith .add (.signed 32) (cst c' tI l₀) (lbAt i p₁ p₂ p₃ p₄ p₅) false) tI .rvalue l₆) =
      some ((c + lbN k : Nat) : Int) := by
  rw [pv_arith rfl rfl rfl pv_cst (pv_lbAt hT hu hres hLB hi hk p₁ p₂ p₃ p₄ p₅), hc]
  have : lbN k ≤ 8 := by
    have h := List.all_eq_true.mp (show (List.range 256).all (fun y => decide (lbN y ≤ 8)) = true by decide +kernel) k
      (List.mem_range.mpr hk)
    simpa using h
  rw [ia_add32 (by omega) (by omega)]; push_cast; rfl

include hx64 in
/-- **`FIRSTBITNZ(setwd)`** evaluates to `fbN x`, for `setwd` holding
`x ≠ 0`, with `leftbit` in `bl`. -/
theorem cs_fb (hu : L.units[u]? = some nautil) {bl : BlockId} (hres : L.resolve u "leftbit" = some bl)
    (hLB : LbTab bl M) (l : List SrcPos) : CS ⟨L, nA u b⟩ M (fbN x : Int) (.src (fbE l)) := by
  have m1 := mask_ne_zero (x := x) (k := 32) (hi := 64) hx64 (by decide)
  have m2 := mask_ne_zero (x := x) (k := 48) (hi := 64) hx64 (by decide)
  have m3 := mask_ne_zero (x := x) (k := 56) (hi := 64) hx64 (by decide)
  simp only [show (2 ^ (64 - 32) - 1) <<< 32 = 0xFFFFFFFF00000000 by decide,
    show (2 ^ (64 - 48) - 1) <<< 48 = 0xFFFF000000000000 by decide,
    show (2 ^ (64 - 56) - 1) <<< 56 = 0xFF00000000000000 by decide] at m1 m2 m3
  have leaf := fun (c' : Int) (c : Nat) (hc : c' = (c : Int)) (hc1 : c ≤ 56) {i : Ast.Expr} {k : Nat}
    (hi : pureVal ⟨L, nA u b⟩ M i = some (k : Int)) (hk : k < 256) (l₀ p₁ p₂ p₃ p₄ p₅ l₆ : SrcPos) =>
    pv_leaf (u := u) (b := b) (M := M) hT hu hres hLB hc hc1 hi hk l₀ p₁ p₂ p₃ p₄ p₅ l₆
  have shr := fun (r : Int) (rn : Nat) (hr : r = (rn : Int)) (h1 : rn < 64) (l₁ l₂ l₃ l₄ : SrcPos) =>
    pv_shr (u := u) hT hx hr h1 l₁ l₂ l₃ l₄
  have mask := fun (Mk : Int) (Mn : Nat) (hM : Mk = (Mn : Int)) (h1 : Mn < 2 ^ 64) (l₁ l₂ l₃ l₄ : SrcPos) =>
    pv_mask (u := u) hT hx hx64 hM h1 l₁ l₂ l₃ l₄
  have nz : ∀ {y : Nat}, ((y : Int) ≠ 0) → y ≠ 0 := fun h => by exact_mod_cast h
  have zz : ∀ {y : Nat}, ((y : Int) = 0) → y = 0 := fun h => by exact_mod_cast h
  refine CS.cond (mask 18446744069414584320 0xFFFFFFFF00000000 rfl (by decide) _ _ _ _) ⟨_, rfl⟩ (fun h1 => ?_) (fun h1 => ?_)
  · replace h1 := nz h1
    refine CS.cond (mask 18446462598732840960 0xFFFF000000000000 rfl (by decide) _ _ _ _) ⟨_, rfl⟩ (fun h2 => ?_) (fun h2 => ?_)
    · replace h2 := nz h2
      refine CS.cond (mask 18374686479671623680 0xFF00000000000000 rfl (by decide) _ _ _ _) ⟨_, rfl⟩ (fun h3 => ?_) (fun h3 => ?_)
      · replace h3 := nz h3
        have e : fbN x = 0 + lbN ((x >>> 56) &&& 255) := by unfold fbN; rw [ite_t h1, ite_t h2, ite_t h3]
        have hi : pureVal ⟨L, nA u b⟩ M (.mk (.arith .bitAnd (.unsigned 64) (.mk (.arith .shr (.unsigned 64)
            (rdL "setwd" tSW l[15]! l[16]!) (cst 56 tI l[17]!) false) tSW .rvalue l[18]!) (cst 255 tUL l[19]!) false)
            tUL .rvalue l[20]!) = some (((x >>> 56) &&& 255 : Nat) : Int) := by
          rw [pv_arith rfl rfl rfl (shr 56 56 rfl (by decide) _ _ _ _) pv_cst,
            show (255 : Int) = ((255 : Nat) : Int) by rfl,
            ia_and64 (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx64)
              (by decide)]
        have hk : (x >>> 56) &&& 255 < 256 := Nat.lt_succ_of_le Nat.and_le_right
        rw [e]
        exact CS.pure (leaf 0 0 rfl (by decide) hi hk _ _ _ _ _ _ _)
      · replace h3 := zz h3
        have e : fbN x = 8 + lbN (x >>> 48) := by unfold fbN; rw [ite_t h1, ite_t h2, ite_f (by omega)]
        have hk : x >>> 48 < 256 := shr_lt (by have := Nat.lt_of_not_le (fun h => m3.mpr h h3); omega)
        rw [e]
        exact CS.pure (leaf 8 8 rfl (by decide) (shr 48 48 rfl (by decide) _ _ _ _) hk _ _ _ _ _ _ _)
    · replace h2 := zz h2
      have hlt : x < 2 ^ 48 := by have := Nat.lt_of_not_le (fun h => m2.mpr h h2); omega
      have m4 := mask_ne_zero (x := x) (k := 40) (hi := 48) hlt (by decide)
      simp only [show (2 ^ (48 - 40) - 1) <<< 40 = 0x0000FF0000000000 by decide] at m4
      refine CS.cond (mask 280375465082880 0x0000FF0000000000 rfl (by decide) _ _ _ _) ⟨_, rfl⟩ (fun h4 => ?_) (fun h4 => ?_)
      · replace h4 := nz h4
        have e : fbN x = 16 + lbN (x >>> 40) := by unfold fbN; rw [ite_t h1, ite_f (by omega), ite_t h4]
        rw [e]
        exact CS.pure (leaf 16 16 rfl (by decide) (shr 40 40 rfl (by decide) _ _ _ _) (shr_lt hlt) _ _ _ _ _ _ _)
      · replace h4 := zz h4
        have e : fbN x = 24 + lbN (x >>> 32) := by unfold fbN; rw [ite_t h1, ite_f (by omega), ite_f (by omega)]
        have hk : x >>> 32 < 256 := shr_lt (by have := Nat.lt_of_not_le (fun h => m4.mpr h h4); omega)
        rw [e]
        exact CS.pure (leaf 24 24 rfl (by decide) (shr 32 32 rfl (by decide) _ _ _ _) hk _ _ _ _ _ _ _)
  · replace h1 := zz h1
    have hlt : x < 2 ^ 32 := by have := Nat.lt_of_not_le (fun h => m1.mpr h h1); omega
    have m5 := mask_ne_zero (x := x) (k := 16) (hi := 32) hlt (by decide)
    have m6 := mask_ne_zero (x := x) (k := 24) (hi := 32) hlt (by decide)
    simp only [show (2 ^ (32 - 16) - 1) <<< 16 = 0xFFFF0000 by decide,
      show (2 ^ (32 - 24) - 1) <<< 24 = 0xFF000000 by decide] at m5 m6
    refine CS.cond (mask 4294901760 0xFFFF0000 rfl (by decide) _ _ _ _) ⟨_, rfl⟩ (fun h5 => ?_) (fun h5 => ?_)
    · replace h5 := nz h5
      refine CS.cond (mask 4278190080 0xFF000000 rfl (by decide) _ _ _ _) ⟨_, rfl⟩ (fun h6 => ?_) (fun h6 => ?_)
      · replace h6 := nz h6
        have e : fbN x = 32 + lbN (x >>> 24) := by unfold fbN; rw [ite_f (by omega), ite_t h5, ite_t h6]
        rw [e]
        exact CS.pure (leaf 32 32 rfl (by decide) (shr 24 24 rfl (by decide) _ _ _ _) (shr_lt hlt) _ _ _ _ _ _ _)
      · replace h6 := zz h6
        have e : fbN x = 40 + lbN (x >>> 16) := by unfold fbN; rw [ite_f (by omega), ite_t h5, ite_f (by omega)]
        have hk : x >>> 16 < 256 := shr_lt (by have := Nat.lt_of_not_le (fun h => m6.mpr h h6); omega)
        rw [e]
        exact CS.pure (leaf 40 40 rfl (by decide) (shr 16 16 rfl (by decide) _ _ _ _) hk _ _ _ _ _ _ _)
    · replace h5 := zz h5
      have hlt' : x < 2 ^ 16 := by have := Nat.lt_of_not_le (fun h => m5.mpr h h5); omega
      have m7 := mask_ne_zero (x := x) (k := 8) (hi := 16) hlt' (by decide)
      simp only [show (2 ^ (16 - 8) - 1) <<< 8 = 0xFF00 by decide] at m7
      refine CS.cond (mask 65280 0xFF00 rfl (by decide) _ _ _ _) ⟨_, rfl⟩ (fun h7 => ?_) (fun h7 => ?_)
      · replace h7 := nz h7
        have e : fbN x = 48 + lbN (x >>> 8) := by unfold fbN; rw [ite_f (by omega), ite_f (by omega), ite_t h7]
        rw [e]
        exact CS.pure (leaf 48 48 rfl (by decide) (shr 8 8 rfl (by decide) _ _ _ _) (shr_lt hlt') _ _ _ _ _ _ _)
      · replace h7 := zz h7
        have e : fbN x = 56 + lbN x := by unfold fbN; rw [ite_f (by omega), ite_f (by omega), ite_f (by omega)]
        have hk : x < 256 := by have := Nat.lt_of_not_le (fun h => m7.mpr h h7); omega
        rw [e]
        exact CS.pure (leaf 56 56 rfl (by decide) (pv_sw hT hx _ _) hk _ _ _ _ _ _ _)
end

end LvccNautyProofs.C

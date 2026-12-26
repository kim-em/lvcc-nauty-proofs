/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Start
import LvccNautyProofs.Model.Words
import TrackerTheorems.VCG.Arrays
import TrackerTheorems.VCG.Frame
import TrackerTheorems.VCG.Body

/-!
# naugraph.c:206's `B1`, `ISELEMENT(active,split1)`, as a pure value (WP4, untrusted)

naugraph.c:206 is `*numcells < n && ((split1 = hint, B1) || D2 || D3)`. The
frontend gives `B1`, after `split1 = hint`, as
`(active[split1 >> 6] & bit[split1 & 63]) != 0`, the `!=` at `unsigned long`
against `(unsigned long)0`:
* `active`'s word through the parameter `active` (`set *`, `ptrAdd` of 8 bytes);
* `bit[..]` through the decay of naugraph.c's own `static const setword bit[64]`
  (nauty.h:1314-1325 with `OLDEXTDEFS` undefined), `ArrayLen.fixed 64`.

`pv_b1` gives its value in a frame where `split1` holds `h` and `active`
points to the set `s` (`WordsAt`, `Rep`): `1` when `h ∈ s`, else `0`. The
masks come from `BitTab` (Spec, `AllTables` at unit 2). `h < n` is the caller's
fact (`hh`), to be discharged at refine's call site: `hint` is a vertex. The
term `b1E p` is the program's (`rfB.L206`, checked by `b1E_eq`).

`pv_arith'`, `shr6'`, `and63'` restate `DenseBody`'s `pv_arith`, `shr6` and
`and63`, since that module does not build at this pin.
-/

namespace LvccNautyProofs.C.Refine206B1

open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs LvccNautyProofs.Spec Hex.GraphIso.Nauty

c_body rfB := (fb uNaugraph "refine").body

/-! ## Integer facts -/

theorem pv_arith' {X : Ctx} {m : Mem} {o : ArithOp} {kd : ArithKind} {a b' : Ast.Expr} {t : QualType} {c : ValueCat}
    {l : SrcPos} {f : Bool} {x y : Int} {sg : Bool} {w : Nat}
    (ha : pureVal X m a = some x) (hb : pureVal X m b' = some y) (hA : intTy a.ty = true) (hB : intTy b'.ty = true)
    (hk : arithIntOf kd = some (sg, w)) :
    pureVal X m (.mk (.arith o kd a b' f) t c l) = intArith o sg w x y := by
  rcases a with ⟨_, ta, _, _⟩; rcases b' with ⟨_, tb, _, _⟩
  simp only [Ast.Expr.ty] at hA hB
  simp [pureVal, Ast.Expr.ty, hA, hB, ha, hb, hk]

theorem shr6' (j : Nat) : intArith .shr true 32 (j : Int) 6 = some ((j / 64 : Nat) : Int) := by
  simp [intArith]

theorem and63' (j : Nat) : intArith .bitAnd true 32 (j : Int) 63 = some ((j % 64 : Nat) : Int) := by
  simp only [intArith]
  congr 1
  have e1 : BitVec.ofInt 32 (j : Int) = BitVec.ofNat 32 j := by simp [BitVec.ofInt_natCast]
  have e2 : BitVec.ofInt 32 63 = BitVec.ofNat 32 63 := rfl
  rw [e1, e2, ite_true]
  have hn : (BitVec.ofNat 32 j &&& 63#32).toNat = j % 64 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)]
  rw [BitVec.toInt_eq_toNat_cond, hn]
  have : 2 * (j % 64) < 2 ^ 32 := by omega
  simp [this]

/-- **A word and a mask**: `w & bit[v]` is nonzero exactly when `w` has bit `63 - v`. -/
theorem isel_val (w : BitVec 64) (v : Nat) :
    ∃ r, intArith .bitAnd false 64 (w.toNat : Int) ((2 ^ (63 - v) : Nat) : Int) = some r ∧
      (r ≠ 0 ↔ w.getLsbD (63 - v) = true) := by
  simp only [intArith, Bool.false_eq_true, ite_false]
  refine ⟨_, rfl, ?_⟩
  have e1 : BitVec.ofInt 64 (w.toNat : Int) = w := by simp [BitVec.ofInt_natCast]
  have e2 : BitVec.ofInt 64 (((2 ^ (63 - v) : Nat)) : Int) = BitVec.twoPow 64 (63 - v) := by
    rw [BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_twoPow]
  rw [e1, e2, BitVec.and_twoPow]
  cases hb : w.getLsbD (63 - v)
  · simp
  · have hlt : 63 - v < 64 := by omega
    simp only [ite_true, Int.natCast_eq_zero, ne_eq, iff_true]
    rw [BitVec.toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hlt)]
    exact Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)

/-- **The `!=` of a `&` against `(unsigned long)0`**, as a pure value. -/
theorem pv_isel {X : Ctx} {m : Mem} {A B : Ast.Expr} {t₁ t₀ t₂ ty : QualType} {c₁ c₀ c₂ cat : ValueCat}
    {l₁ l₀ l₂ loc : SrcPos} {f f' g₁ g₂ : Bool} {rp : List ConvKind} {x y r : Int} {k₂ : IntKind}
    (ha : pureVal X m A = some x) (hb : pureVal X m B = some y)
    (hA : intTy A.ty = true) (hB : intTy B.ty = true) (h1 : intTy t₁ = true) (h0 : intTy t₀ = true)
    (h2 : intTy t₂ = true) (hk : t₂.ty = .int k₂) (hr : intArith .bitAnd false 64 x y = some r) :
    pureVal X m (.mk (.cmp .ne (.unsigned 64) (.mk (.arith .bitAnd (.unsigned 64) A B f) t₁ c₁ l₁)
      (.mk (.conv .usualArith (.mk (.intConst 0) t₀ c₀ l₀) g₁ g₂ rp) t₂ c₂ l₂) f') ty cat loc) =
      some (if r ≠ 0 then 1 else 0) := by
  rcases A with ⟨_, ta, _, _⟩; rcases B with ⟨_, tb, _, _⟩
  simp only [Ast.Expr.ty] at hA hB
  simp [pureVal, cmpIsInt, arithIntOf, intConvKind, ha, hb, hA, hB, h1, h0, h2, hk, hr, Ast.Expr.ty, cmpNum, convInt,
    wrapU, wrapS]

/-- The extent of `bit`'s decay (`const setword bit[64]`). -/
theorem decay_bit_rf {L : Linked} {a : Act} {m : Mem} (hT : L.target = .x86_64_linux) (l : SrcPos) :
    decayExtent L a m (.mk (.var (.global "bit" none)) rfB.ty18 .lvalue l) = (0, 8) := by
  rw [decayExtent_arrayVar rfl]
  have e := arrayExtent_int (T := L.target) (P := L.prog a.unit) (k := .ulong) (q := { const := true })
    (an := some "setword") (n := 64) (sz := 8) (al := 8) (by rw [hT]; rfl) (by rw [hT]; rfl)
  simp only [QualType.ty, QualType.quals] at e ⊢
  rw [e]; rfl

/-! ## The term -/

/-- **`B1`**, `(active[split1 >> 6] & bit[split1 & 63]) != 0`, as the frontend gives it
(`rfB.L206`'s comma, its right operand). -/
noncomputable def b1E (p : Nat → SrcPos) : Ast.Expr :=
  .mk (.cmp .ne (.unsigned 64)
    (.mk (.arith .bitAnd (.unsigned 64)
      (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd
          (.mk (.conv .lvalue (.mk (.var (.local "active")) rfB.ty15 .lvalue (p 157)) false false []) rfB.ty15 .rvalue (p 158))
          (.mk (.arith .shr (.signed 32)
            (.mk (.conv .lvalue (.mk (.var (.local "split1")) rfB.ty0 .lvalue (p 159)) false false []) rfB.ty0 .rvalue (p 160))
            (.mk (.intConst 6) rfB.ty0 .rvalue (p 161)) false) rfB.ty0 .rvalue (p 162))
          8 false) rfB.ty15 .rvalue (p 163)) true) rfB.ty16 .lvalue (p 164)) false false []) rfB.ty16 .rvalue (p 165))
      (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd
          (.mk (.conv .arrayDecay (.mk (.var (.global "bit" none)) rfB.ty18 .lvalue (p 166)) false false []) rfB.ty19 .rvalue (p 167))
          (.mk (.arith .bitAnd (.signed 32)
            (.mk (.conv .lvalue (.mk (.var (.local "split1")) rfB.ty0 .lvalue (p 168)) false false []) rfB.ty0 .rvalue (p 169))
            (.mk (.intConst 63) rfB.ty0 .rvalue (p 170)) false) rfB.ty0 .rvalue (p 171))
          8 false) rfB.ty19 .rvalue (p 172)) true) rfB.ty20 .lvalue (p 173)) false false []) rfB.ty21 .rvalue (p 174))
      false) rfB.ty7 .rvalue (p 175))
    (.mk (.conv .usualArith (.mk (.intConst 0) rfB.ty0 .rvalue (p 176)) false false []) rfB.ty7 .rvalue (p 177))
    false) rfB.ty0 .rvalue (p 178)

/-- `D1`'s comma, `(split1 = hint, B1)`, of a `while` condition `*numcells < n && ((D1 || D2) || D3)`. -/
def d1Of : Stmt → Option Ast.Expr
  | .while (.mk (.logAnd _ (.mk (.logOr (.mk (.logOr d1 _) _ _ _) _) _ _ _)) _ _ _) _ => some d1
  | _ => none

/-- **`b1E` is the program's `B1`**: `rfB.L206`'s `D1` is `(split1 = hint, b1E p)`. -/
theorem b1E_eq (p : Nat → SrcPos) :
    d1Of (rfB.L206 p) = some (.mk (.comma
      (.mk (.assign (.mk (.var (.local "split1")) rfB.ty0 .lvalue (p 153))
        (.mk (.conv .lvalue (.mk (.var (.local "hint")) rfB.ty0 .lvalue (p 154)) false false []) rfB.ty0 .rvalue (p 155)))
        rfB.ty0 .rvalue (p 156))
      (b1E p)) rfB.ty0 .rvalue (p 179)) := by
  unfold rfB.L206; rfl

/-! ## The value -/

theorem intsAt_of_words {m : Mem} {b : BlockId} {ws : List (BitVec 64)} (hlt : b < m.next) (h : WordsAt m b 0 ws) :
    VCG.IntsAt m b 0 8 false ws.length (fun k => ((ws.getD k 0).toNat : Int)) := by
  obtain ⟨⟨blk, hb, ha, ho, hs, -⟩, hc⟩ := h
  refine ⟨hlt, ⟨blk, hb, ha, ho, by simpa using hs⟩, fun i hi => ?_⟩
  have := hc i (by simpa using hi)
  simpa [List.getD, List.getElem?_eq_getElem hi] using this

theorem intsAt_of_bitTab {m : Mem} {b : BlockId} (hlt : b < m.next) (h : BitTab m b) :
    VCG.IntsAt m b 0 8 false 64 (fun i => ((2 ^ (63 - i) : Nat) : Int)) := by
  obtain ⟨⟨blk, h1, h2, h3, h4⟩, hv⟩ := h
  exact ⟨hlt, ⟨blk, h1, h2, h3, by omega⟩, fun i hi => by simpa using hv i hi⟩

theorem bitTab_aligned {m : Mem} {b : BlockId} (h : BitTab m b) :
    ∀ blk, m.blocks b = some blk → VerifiedCC.Logic.BlkAligned blk 8 := fun blk hb => by
  obtain ⟨blk', -, hb', hr, -⟩ := cellValAt_some (h.2 0 (by decide))
  rw [hb'] at hb; cases hb; exact hr.2.2.2.2.1

/-- **`B1`'s value** (module documentation): in a frame where `split1` holds
the vertex `h` and `active` points to block `ba` holding the set `s`, `B1`
is `1` when `h ∈ s` and `0` otherwise. `hh : h < n` is the caller's fact. -/
theorem pv_b1 {heap : Bool} {L : Linked} {m₀ M : Mem} {A : Act} {S : List Scope} (hT : L.target = .x86_64_linux)
    (hF : FrB heap L m₀ A S M) (hu : L.units[A.unit]? = some TrackerTheorems.NautyCanonIO.naugraph)
    {ss : Slot} (hls : look S "split1" = some ss) (hlays : ss.lay = .int 4 true 4) {h : Nat} (hvs : ss.v = .int h)
    {sa : Slot} (hla : look S "active" = some sa) (hlaya : sa.lay = .ptr) {ba : BlockId}
    (hva : sa.v = .ptr (.blk ba 0 .whole))
    {n : Nat} {s : VSet n} (hS : SetAt M n ba 0 s) (hba : ba < M.next)
    (hh : h < n)
    {bitb : BlockId} (hres : L.resolve A.unit "bit" = some bitb) (hBit : BitTab M bitb) (hbl : bitb < M.next)
    (p : Nat → SrcPos) :
    pureVal ⟨L, A⟩ M (b1E p) = some (if s.mem h then 1 else 0) := by
  obtain ⟨ws, hW, hR⟩ := hS
  have hlo4 : LayOK L A rfB.ty0 (.int 4 true 4) := ⟨rfl, by rw [hT]; rfl⟩
  have hlop : LayOK L A rfB.ty15 .ptr := ⟨rfl, by rw [hT]; rfl⟩
  have hi : ∀ l₁ l₂, pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local "split1")) rfB.ty0 .lvalue l₁)
      false false []) rfB.ty0 .rvalue l₂) = some (h : Int) := fun l₁ l₂ =>
    hF.pureVal hls hlays hvs hlo4
  have hpa := hF.ptrVal hla hlaya hva hlop (l₁ := p 157) (l₂ := p 158) (f₁ := false) (f₂ := false)
    (rp := []) (c := .rvalue) (t' := rfB.ty15)
  have hsh := pv_arith' (o := .shr) (kd := .signed 32) (t := rfB.ty0) (c := .rvalue) (l := p 162) (f := false)
    (hi (p 159) (p 160)) (show pureVal ⟨L, A⟩ M (.mk (.intConst 6) rfB.ty0 .rvalue (p 161)) = some 6 from rfl)
    rfl rfl rfl
  rw [shr6'] at hsh
  have hand := pv_arith' (o := .bitAnd) (kd := .signed 32) (t := rfB.ty0) (c := .rvalue) (l := p 171) (f := false)
    (hi (p 168) (p 169)) (show pureVal ⟨L, A⟩ M (.mk (.intConst 63) rfB.ty0 .rvalue (p 170)) = some 63 from rfl)
    rfl rfl rfl
  rw [and63'] at hand
  have hw : h / 64 < ws.length := by rw [hR.1]; exact div_lt_words hh
  have hX := pv_ptrIdx (sb := true) (t := rfB.ty16) (ty := rfB.ty16) (cat' := .rvalue) (l' := p 164) (l'' := p 165)
    (f₁ := false) (f₂ := false) (rp := []) (pt := rfB.ty15) (cat := .rvalue) (l := p 163) hpa
    (intsAt_of_words hba hW) hsh hw rfl (by simp [volFree, namedObj, ptrObj, pendAcc]) (by rw [hT]; rfl)
  have hY := pv_globIdx (X := ⟨L, A⟩) (m := M) (s := "bit") (t := rfB.ty18) (pt := rfB.ty19) (pt' := rfB.ty19)
    (el := rfB.ty20) (ty := rfB.ty21) (cat := .rvalue) (l := p 166) (l₁ := p 167) (l₂ := p 172) (l₃ := p 173)
    (l₄ := p 174) (f₁ := false) (f₂ := false) (f₃ := false) (f₄ := false) (rp₂ := []) (rp := []) (sb := true)
    (len := .fixed 64) (q := {}) (an := none) (k := h % 64)
    hu hres (intsAt_of_bitTab hbl hBit) rfl rfl rfl rfl rfl (decay_bit_rf hT _) (bitTab_aligned hBit) hand
    (Nat.mod_lt _ (by decide)) rfl (by rw [hT]; rfl)
  obtain ⟨r, hr, hiff⟩ := isel_val (ws.getD (h / 64) 0) (h % 64)
  unfold b1E
  rw [pv_isel hX hY rfl rfl rfl rfl rfl rfl hr]
  have hm : s.mem h = wmem ws h := (hR.2 h).symm
  rw [hm]
  unfold wmem
  by_cases hb : (ws.getD (h / 64) 0).getLsbD (63 - h % 64) = true
  · have hr0 : r ≠ 0 := hiff.mpr hb
    simp only [ne_eq, hr0, hb, not_false_eq_true, ↓reduceIte]
  · have hr0 : r = 0 := Classical.byContradiction fun h' => hb (hiff.mp h')
    simp only [Bool.not_eq_true] at hb
    simp only [ne_eq, hr0, hb, not_true_eq_false, Bool.false_eq_true, ↓reduceIte]

/-- info: 'LvccNautyProofs.C.Refine206B1.pv_b1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pv_b1

/-- info: 'LvccNautyProofs.C.Refine206B1.b1E_eq' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms b1E_eq

end LvccNautyProofs.C.Refine206B1

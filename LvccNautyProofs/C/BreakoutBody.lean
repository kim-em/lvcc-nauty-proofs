/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.FmptnBody
import LvccNautyProofs.C.OrbjoinBody
import LvccNautyProofs.C.IncAsgStep
import LvccNautyProofs.Model.BreakoutLoop

/-!
# `breakout`'s body on `Reach` (nautil.c:613-633)

`breakoutBody`: from the parameters' frame (`lab`, `ptn` literal pointers
to the `int` cells at `bl`, `bpt`; `active` one to the `m` words at `ba`),
every run of the body under an invariant `I` kept by `IKeep` ends with
`lab` holding Hex's walk `breakout.go`, `ptn[tc] = level`, `active` the set
`{tc}` (`Spec.SetAt`), the memory changed only in `bl`, `bpt`, `ba` (the
Spec's v16 `ChangesOnly`, by `CallFrameSteps`, `sco_mono` widening the
`[ba]` of the set's writes).

* `empty_act`: `EMPTYSET(active, m)` (`reach_vcg_asgPIncLt`), as
  `Fmptn.empty_fix`; `ADDELEMENT(active, tc)` by `Fmptn.addel_step`.
* The `do` loop on `BInv` (`Model.Breakout`), `reach_doWhile`/`reach_nullDo`;
  `lab[i++] = prev` by `IncAsgStep.reach_vcg_asgIncLt` (proved, on lvcc's
  `reach_asgIncStmt`).
* `ptn[tc] = level` by `store_gen` (`reach_vcg_assignLtS`).

No named premise. Built on scratch pin lvcc `0f1fbdea`.
-/

namespace LvccNautyProofs.C.Breakout
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs LvccNautyProofs.C.Cheap LvccNautyProofs.C.CallFrameSteps
  LvccNautyProofs.C.Fmptn LvccNautyProofs.C.Orbjoin LvccNautyProofs.C.IncAsgStep
open LvccNautyProofs.Spec (uNautil fd fb)
open Hex.GraphIso.Nauty
open VerifiedCC.Logic.VCG.Examples (sMem bitN wBit ints_in al_in wrapS4_nat)

c_body boB := (fb uNautil "breakout").body

theorem bo_names : VCG.paramNames (fb uNautil "breakout") = ["lab", "ptn", "level", "tc", "tv", "active", "m"] := by
  rfl

/-- The parameters' scope. -/
abbrev pS (b bl bpt : BlockId) (level tc tv : Nat) (ba : BlockId) (mw : Nat) : List Scope :=
  [⟨b, 7, [⟨"lab", b, .ptr, .ptr (.blk bl 0 .whole)⟩, ⟨"ptn", b + 1, .ptr, .ptr (.blk bpt 0 .whole)⟩,
    ⟨"level", b + 2, .int 4 true 4, .int level⟩, ⟨"tc", b + 3, .int 4 true 4, .int tc⟩,
    ⟨"tv", b + 4, .int 4 true 4, .int tv⟩, ⟨"active", b + 5, .ptr, .ptr (.blk ba 0 .whole)⟩,
    ⟨"m", b + 6, .int 4 true 4, .int mw⟩]⟩]

/-- The activation at entry. -/
abbrev pA (b : BlockId) : Act :=
  bindFrom (Act.start uNautil (fd uNautil "breakout") (fb uNautil "breakout"))
    ["lab", "ptn", "level", "tc", "tv", "active", "m"] b

/-- The locals' scope. -/
abbrev bS (c : BlockId) (vi vp vn : SV) : Scope :=
  ⟨c, 3, [⟨"i", c, .int 4 true 4, vi⟩, ⟨"prev", c + 1, .int 4 true 4, vp⟩, ⟨"next", c + 2, .int 4 true 4, vn⟩]⟩

/-- The activation in the locals' block. -/
abbrev bA (mn Mi : BlockId) : Act := bindFrom (pA mn) ["i", "prev", "next"] Mi

/-- The activation in `EMPTYSET`'s block. -/
abbrev bEA (mn Mi Me : BlockId) : Act := bindFrom (bA mn Mi) ["es_"] Me

/-- A set's words read only the block's bytes. -/
theorem setAt_of_blocks {m M : Mem} {n : Nat} {b : BlockId} {off : Nat} {s : VSet n} (h : Spec.SetAt m n b off s)
    (he : M.blocks b = m.blocks b) : Spec.SetAt M n b off s := by
  obtain ⟨ws, h1, h2⟩ := h
  exact ⟨ws, (show CellsAt m b off 8 false _ from h1).of_blocks he, h2⟩

/-- The empty set's words. -/
theorem sMem_zero (mw : Nat) {n : Nat} (v : Nat) : sMem (List.replicate mw 0) v = (VSet.empty : VSet n).mem v := by
  simp [sMem, wBit, List.getD_eq_getElem?_getD, List.getElem?_replicate, VSet.mem_empty]; split <;> simp

/-- **`a[q] = v;`** for `a` the `int` cells `cs` at offset 0 of `b`, `q`
below their number, `v` an `int`: the cells become `cs.set q v`, by a
write of 4 bytes at `4 * q`. -/
theorem store_gen {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
    (hIK : VCG.IKeep I K) {log : List Event} {stk : List Frame}
    {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k' : Cont} {bo : BlockId} {sz : Nat} {cs : List Int}
    (hF : Fr L m₀ A S M) (hC : CellsAt m₀ bo 0 4 true cs) (hW : Writable m₀ bo sz)
    (hb : bo < m₀.next) (hnK : ¬ K bo) (hK : ∀ b, K b → b < m₀.next)
    {P X rhs : Ast.Expr} {pt : QualType} {cp : ValueCat} {lp : SrcPos} {sb : Bool} {t : QualType} {l : SrcPos}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {q v : Nat} (hq : q < cs.length)
    (hP : ptrVal ⟨L, A⟩ M P = some (.blk bo 0 .whole)) (hX : pureVal ⟨L, A⟩ M X = some (q : Int))
    (hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd P X 4 false) pt cp lp) sb) t .lvalue l) = true)
    (hity : intTy t = true) (hacc : accessOf L.target (L.enums A.unit) t = some (.int 4 true, 4))
    (hrhs : pureVal ⟨L, A⟩ M rhs = some (v : Int)) (hv : v < 2 ^ 31)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.deref (.mk (.ptrAdd P X 4 false) pt cp lp) sb) t .lvalue l) rhs)
      ty cat loc)) k' A stk M, log))
    (h : ∀ (bs : List AByte) M', Fr L (VerifiedCC.Logic.setMem m₀ bo (4 * q) bs) A S M' →
      (∀ b, K b → b < (VerifiedCC.Logic.setMem m₀ bo (4 * q) bs).next) →
      CellsAt (VerifiedCC.Logic.setMem m₀ bo (4 * q) bs) bo 0 4 true (cs.set q (v : Int)) →
      I (.stmt .null k' A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k' A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.deref (.mk (.ptrAdd P X 4 false) pt cp lp) sb) t .lvalue l) rhs)
        ty cat loc)) k' A stk M, log) := by
  have he := hF.base.chain.blocks_lt hb
  have hC3 := hC.of_blocks he
  have hW3 : Writable M bo (0 + 4 * cs.length) := hW.of_blocks he
  have hs := hC3.slotAt hW3 (Nat.le_refl _) (by decide) (Nat.dvd_zero 4) hq
  obtain ⟨blk, hblk, hal, hobj, hsz, -⟩ := hC3.1
  have hloc : locVal ⟨L, A⟩ M (.mk (.deref (.mk (.ptrAdd P X 4 false) pt cp lp) sb) t .lvalue l) =
      some (.blk bo (4 * q) .whole) := by
    refine locVal_derefV ((ptrVal_ptrAdd hP hX hblk hal hobj (by omega) (by omega) (by omega)).trans ?_)
    congr 2; omega
  refine reach_vcg_assignLtS hIK hF (asgL_int hloc hvol hity hacc (by simpa using hs) hrhs) hb StoreOK.ints hnK hK
    hI ?_
  intro M' hF' hK' hI'
  refine h _ M' hF' hK' ?_ hI'
  have h1 := hC.set (i := q) hq (v : Int)
  rw [wrapS4_nat hv] at h1
  simpa using h1

set_option maxHeartbeats 4000000 in
/-- **`EMPTYSET(active, m)`'s loop** (nautil.c:618), as `Fmptn.empty_fix`:
`for (; es_ > (setword*)active;) *--es_ = 0;` from `es_ = active + m`
zeroes `active`'s `m` words. -/
theorem empty_act {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
    (hIK : VCG.IKeep I K) {log : List Event} {stk : List Frame} (hT : L.target = Target.x86_64_linux)
    {m m₀ M : Mem} {k : Cont} {mn Mi Me : BlockId} {bl bpt ba : BlockId} {level tc tv mw sz : Nat}
    {vi vp vn : SV} (p : Nat → SrcPos)
    (hF : Fr L m₀ (bEA mn Mi Me)
      (eS "es_" Me (.blk ba (8 * mw) .whole) :: bS Mi vi vp vn :: pS mn bl bpt level tc tv ba mw) M)
    (hK : ∀ b, K b → b < m₀.next) (hc : Spec.ChangesOnly m m₀ [ba]) (hba : ba < m.next) (hnK : ¬ K ba)
    (hL : LiveAt m₀ ba sz 8) (hW : Writable m₀ ba sz) (hsz : 8 * mw ≤ sz)
    (hI : I (.stmt (boB.L618_3 p) k (bEA mn Mi Me) stk M, log))
    (hk : ∀ m₁ M₁, Fr L m₁ (bEA mn Mi Me)
        (eS "es_" Me (.blk ba 0 .whole) :: bS Mi vi vp vn :: pS mn bl bpt level tc tv ba mw) M₁ →
      (∀ b, K b → b < m₁.next) → Spec.ChangesOnly m m₁ [ba] → CellsAt m₁ ba 0 8 false (List.replicate mw 0) →
      LiveAt m₁ ba sz 8 → Writable m₁ ba sz →
      I (.stmt .null k (bEA mn Mi Me) stk M₁, log) →
      Reach (openLTS L E) I W Q (.stmt .null k (bEA mn Mi Me) stk M₁, log)) :
    Reach (openLTS L E) I W Q (.stmt (boB.L618_3 p) k (bEA mn Mi Me) stk M, log) := by
  have hb0 : ba < m₀.next := Nat.lt_of_lt_of_le hba hc.blocks.1
  c_loop (fun (e : Nat) A₁ M₁ => A₁ = bEA mn Mi Me ∧
      ∃ m₀, Fr L m₀ (bEA mn Mi Me)
        (eS "es_" Me (.blk ba (8 * e) .whole) :: bS Mi vi vp vn :: pS mn bl bpt level tc tv ba mw) M₁ ∧
        (∀ b, K b → b < m₀.next) ∧ Spec.ChangesOnly m m₀ [ba] ∧
        CellsAt m₀ ba (8 * e) 8 false (List.replicate (mw - e) 0) ∧
        LiveAt m₀ ba sz 8 ∧ Writable m₀ ba sz ∧ e ≤ mw) (fun e => e) mw
  case start =>
    exact ⟨rfl, m₀, hF, hK, hc, by simpa using CellsAt.nil (hL.mono (by omega) (Nat.dvd_refl 8)), hL, hW,
      Nat.le_refl _⟩
  case pass =>
    clear hF hK hc hL hW hb0
    rintro e A₁ M₁ ⟨rfl, m₀, hF₁, hK₁, hc, hC, hL, hW, hle⟩ hI ih
    have hb2' : ba < m₀.next := Nat.lt_of_lt_of_le hba hc.blocks.1
    have he₁ := hF₁.base.chain.blocks_lt hb2'
    have hL₁ : LiveAt M₁ ba sz 8 := hL.of_blocks he₁
    have hlo : M₁.isLiveObject ba := by
      obtain ⟨blk, h1, h2, h3, -⟩ := hL₁; exact ⟨blk, h1, h2, h3⟩
    c_enter
    · have hF₂ := hF
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      have hc' := sco_addCons hc h
      have he₂ := hF₂.base.chain.blocks_lt (show ba < (addCons m₀ h).next from hb2')
      have hW₂ : Writable M_1 ba sz := (hW.of_blocks (M := addCons m₀ h) rfl).of_blocks he₂
      have hL₂ : LiveAt M_1 ba sz 8 := (hL.of_blocks (M := addCons m₀ h) rfl).of_blocks he₂
      obtain ⟨blk, hblk, hal', hobj, hsz', -⟩ := id hL₂
      have hge := FrB.slot_ge hF₂ (s := ⟨"es_", Me, .ptr, .ptr (.blk ba (8 * (e' + 1)) .whole)⟩)
        (by simp [flat])
      have hlo0 : LayOK L (bEA mn Mi Me) boB.ty0 .ptr := by c_side
      unfold boB.L618_2
      refine reach_vcg_asgPIncLt (P := ⟨_, _, true, false, 8, _, _, _, false, _, _, _, _, _, Me, 8,
          .blk ba (8 * (e' + 1)) .whole, .blk ba (8 * e') .whole, ba, 8 * e', .int 8 false, 8,
          .int 0, (bytesOfInt 8 0).map AByte.int⟩)
        (x := "es_") (s := ⟨"es_", Me, .ptr, .ptr (.blk ba (8 * (e' + 1)) .whole)⟩) hIK hF₂ rfl rfl ?ok rfl
        hb2' StoreOK.ints hI_1 hnK (by assumption) ?cont
      case ok =>
        exact ⟨Fr.pinc hF₂ (x := "es_") (s := ⟨"es_", Me, .ptr, .ptr (.blk ba (8 * (e' + 1)) .whole)⟩)
            (l := p 14) (q := .blk ba (8 * (e' + 1)) .whole) rfl rfl rfl hlo0 rfl
            (by rw [show 8 * (e' + 1) = 8 * e' + 8 by omega]; exact addPtr_dec hblk hal' hobj (by omega)),
          rfl, Nat.ne_of_lt (Nat.lt_of_lt_of_le hb2' hge), by c_side, by c_side,
          slotAt_of_live (by decide) hL₂ hW₂ (by show 8 * e' + 8 ≤ sz; omega) (Nat.dvd_mul_right 8 e'), rfl,
          .inl ⟨8, false, 0, rfl, rfl, rfl, by c_val⟩,
          allSub_conv (by simp [ValsAgree, VerifiedCC.Logic.pureVal, VerifiedCC.Logic.ptrVal, locVal])
            (allSub_const va_const),
          loadsAvoid_of (allSub_conv (fun _ _ _ _ _ _ _ h => by cases h)
            (allSub_const (fun _ _ _ _ _ _ _ h => by cases h)))⟩
      case cont =>
        intro M₃ hF₃ hI₃
        c_vcg
        have hC1 : CellsAt (addCons m₀ h) ba (8 * e' + 8) 8 false (List.replicate (mw - (e' + 1)) 0) := by
          rw [show 8 * e' + 8 = 8 * (e' + 1) by omega]; exact hC.of_blocks (M := addCons m₀ h) rfl
        have hC' : CellsAt (setMem (addCons m₀ h) ba (8 * e') ((bytesOfInt 8 0).map AByte.int)) ba
            (8 * e') 8 false (List.replicate (mw - e') 0) := by
          have h0 := CellsAt.cons (cs := List.replicate (mw - (e' + 1)) 0) (o := 8 * e') (sg := false)
            (by decide) hC1 ((hW.of_blocks (M := addCons m₀ h) rfl).mono (by simp; omega))
            (Nat.dvd_mul_right 8 e') 0
          rw [show mw - e' = (mw - (e' + 1)) + 1 by omega, List.replicate_succ]
          rw [show wrapInt false 8 0 = 0 by decide] at h0
          exact h0
        exact ih e' _ _ ⟨rfl, _, hF₃, by simpa using hI_1, sco_setMem hc' (by simp) _ _, hC',
          (hL.of_blocks (M := addCons m₀ h) rfl).setMem, (hW.of_blocks (M := addCons m₀ h) rfl).setMem _ _,
          by omega⟩ (by omega) (by assumption)
    · have he0 : e = 0 := by omega
      subst he0
      exact hk _ _ (by simpa using hF) hI_1 (sco_addCons hc h) (by simpa using hC.of_blocks (M := addCons m₀ h) rfl)
        (hL.of_blocks (M := addCons m₀ h) rfl) (hW.of_blocks (M := addCons m₀ h) rfl) hI_2

set_option maxHeartbeats 4000000 in
/-- **`breakout`'s body on `Reach`** (nautil.c:613-633): `lab` the cells of
`lab` (entries below `n`, `tv` at some `j ≥ tc`), `ptn` cells `cp`, `active`
`m` words; at the end `lab` holds `breakout.go tv (lab.size + 1) lab tc tv`
(Hex's `breakout`'s first part, `breakout_eq`), `ptn` the cells
`cp.set tc level`, `active` the set `{tc}`. -/
theorem breakoutBody {L : Linked} {E : EnvSpec} (hT : L.target = Target.x86_64_linux)
    {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : VCG.IKeep I K)
    {n mw level tc tv : Nat} {bl bpt ba bb : BlockId} {lab : Array Nat} {cp : List Int}
    (m M : Mem) (log : List Event) (stk : List Frame) (hK : ∀ b, K b → b < m.next)
    (hu : L.units[uNautil]? = some TrackerTheorems.NautyCanonIO.nautil) (hbt : L.resolve uNautil "bit" = some bb)
    (hbA : IntsAt m bb 0 8 false 64 (fun j => (bitN j : Int))) (hbAl : ∀ blk, m.blocks bb = some blk → BlkAligned blk 8)
    (hlC : CellsAt m bl 0 4 true (cl lab)) (hpC : CellsAt m bpt 0 4 true cp)
    (hWl : Writable m bl (4 * n)) (hWp : Writable m bpt (4 * n))
    (hbl : bl < m.next) (hbp : bpt < m.next) (hba : ba < m.next)
    (hnl : ¬ K bl) (hnp : ¬ K bpt) (hna : ¬ K ba)
    (hbb : bb ≠ ba) (hlp : bl ≠ bpt) (hal : ba ≠ bl) (hap : ba ≠ bpt) (hfr : Mem.Fresh m)
    (hs : lab.size = n) (hlab : ∀ j, j < n → lab[j]! < n) (hpl : cp.length = n) (htc : tc < n) (htv : tv < n) (hj : ∃ j, tc ≤ j ∧ j < n ∧ lab[j]! = tv)
    (hlev : level < 2 ^ 31) (hn : n < 2 ^ 31) (hmwE : mw = TrackerTheorems.Graphs.words n) (hmw : 64 * mw < 2 ^ 31)
    (hF : Fr L m (pA m.next) (pS m.next bl bpt level tc tv ba mw) M)
    {sz : Nat} (hL : LiveAt m ba sz 8) (hW : Writable m ba sz) (hsz : 8 * mw ≤ sz)
    (hk : ∀ (a' : Act) M', a'.fn = fd uNautil "breakout" → a'.unit = uNautil → Spec.ChangesOnly m M' [bl, bpt, ba] →
      CellsAt M' bl 0 4 true (cl (breakout.go tv (lab.size + 1) lab tc tv)) → CellsAt M' bpt 0 4 true (cp.set tc level) →
      Spec.SetAt M' n ba 0 (VSet.empty.insert tc) →
      MemOK M' → I (.stmt .null .stop a' stk M', log) → Reach (openLTS L E) I W Q (.stmt .null .stop a' stk M', log))
    (hMn : m.next + 7 ≤ M.next) (p : Nat → SrcPos)
    (hI : I (.stmt (boB.body p) (.endBlock (List.range' m.next 7) .stop) (pA m.next) stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (boB.body p) (.endBlock (List.range' m.next 7) .stop) (pA m.next) stk M, log) := by
  have hn64 : n ≤ 64 * mw := hmwE ▸ words_mul_le (by omega)
  c_vcg
  unfold boB.L618
  have hF₀ := ‹FrB _ _ _ _ _ _›
  obtain ⟨blk, hblk, hal₀, hobj, hsz₀, -⟩ := hL.of_blocks (hF₀.base.chain.blocks_lt hba)
  have hlo0 : LayOK L (bEA m.next M.next M_4.next) boB.ty0 .ptr := by c_side
  refine reach_vcg_assignPtr hIK hF₀ rfl rfl hlo0 (q := .blk ba (8 * mw) .whole) ?hv hK (by assumption) ?cont
  case hv =>
    rw [show 8 * mw = (((0 : Nat) : Int) + (mw : Int) * ((8 : Nat) : Int)).toNat by omega]
    exact ptrVal_ptrAdd (ptv_cast (by c_val) (by rfl)) (by c_val) hblk hal₀ hobj (by omega) (by omega) (by omega)
  case cont =>
    intro M' hF' hI'
    c_vcg
    refine empty_act hIK hT p hF' hK (Spec.ChangesOnly.refl hfr _) hba hna hL hW hsz ‹_› ?k1
    intro m₁ M₁ hF₁ hK₁ hc₁ hC₁ hL₁ hW₁ hI₁
    c_vcg
    have hb1 : ba < m₁.next := Nat.lt_of_lt_of_le hba hc₁.blocks.1
    have hbA₁ := ints_in hF_1 (sco_vcg hc₁) hbA hbb
    have hbAl₁ := al_in hF_1 (sco_vcg hc₁) hbA hbAl hbb
    obtain ⟨blk, hblk, hal₁, hobj, hsz₁, -⟩ := hL₁.of_blocks (hF_1.base.chain.blocks_lt hb1)
    have hsh : ((tc / 64 : Nat) : Int) = (tc : Int) / 2 ^ Int.toNat 6 := by
      simp only [show Int.toNat 6 = 6 from rfl]; omega
    have hC0 : CellsAt m₁ ba 0 8 false ((List.replicate mw 0).map Int.ofNat) := by simpa using hC₁
    unfold boB.L619
    refine addel_step hIK hT hF_1 hC0 hW₁ (by simp; omega) (Nat.dvd_zero 8) (j := tc / 64)
      (kb := tc &&& 63) (by simp; omega) (by simp) hb1 hna hK₁ ?adL (by c_side) (by c_side) rfl (by c_side) ?adR rfl
      ⟨rfl, rfl⟩ (by assumption) ?adK
    case adL =>
      refine locVal_derefV ((ptrVal_ptrAdd (k := ((tc / 64 : Nat) : Int)) (by c_val) ?_ hblk hal₁ hobj
        (by omega) (by omega) (by omega)).trans ?_)
      · rw [hsh]; c_val
      · congr 2; omega
    case adR =>
      exact pv_globIdx (k := tc &&& 63) (N := 64) (f := fun j => (bitN j : Int)) hu hbt hbA₁ rfl rfl rfl rfl rfl
        (decay_bit_fm hT _) hbAl₁ (by c_val) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) rfl (by c_side)
    case adK =>
      intro bs M₂ hbs hF₂ hK₂ hC₂ hI₂
      c_vcg
      have hc₂ := sco_setMem hc₁ (b := ba) (by simp) (0 + 8 * (tc / 64)) bs
      have hc₃ := sco_mono hc₂ (bs' := [bl, bpt, ba]) (by simp)
      have hnl' : bl ∉ [ba] := by simpa using hal.symm
      have hnp' : bpt ∉ [ba] := by simpa using hap.symm
      have hlC₂ := hlC.changesOnly (sco_vcg hc₂) hbl hnl'
      have hpC₂ := hpC.changesOnly (sco_vcg hc₂) hbp hnp'
      have hWl₂ := hWl.of_blocks ((sco_vcg hc₂).blocks hbl hnl')
      have hWp₂ := hWp.of_blocks ((sco_vcg hc₂).blocks hbp hnp')
      have hSA : Spec.SetAt (setMem m₁ ba (0 + 8 * (tc / 64)) bs) n ba 0 (VSet.empty.insert tc) :=
        setAt_of_cells hC₂ (by simp [hmwE]) (words_addel (by simp) _ _)
          (sMem_addel (sMem_zero mw) htc (by simp; omega))
      obtain ⟨j, hj1, hj2, hj3⟩ := hj
      have hB := BInv.start (tv := tv) hj1 (hs ▸ hj2) hj3
      c_loop (fun (a : Array Nat × Nat × Nat × Nat) A₂ M₂ => A₂ = bEA m.next M.next M_4.next ∧
          ∃ (m₀ : Mem) (vn : SV), Fr L m₀ A₂ (bS M.next (.int a.2.1) (.int a.2.2.1) vn ::
            pS m.next bl bpt level tc tv ba mw) M₂ ∧ (∀ b, K b → b < m₀.next) ∧
          Spec.ChangesOnly m m₀ [bl, bpt, ba] ∧ CellsAt m₀ bl 0 4 true (cl a.1) ∧ CellsAt m₀ bpt 0 4 true cp ∧
          Spec.SetAt m₀ n ba 0 (VSet.empty.insert tc) ∧ Writable m₀ bl (4 * n) ∧ Writable m₀ bpt (4 * n) ∧ a.1.size = n ∧
          (∀ j, j < n → a.1[j]! < n) ∧ a.2.2.1 < n ∧
          BInv tv (breakout.go tv (lab.size + 1) lab tc tv) a.1 a.2.1 a.2.2.1 a.2.2.2 j)
        (fun a => a.2.2.2) (lab, tc, tv, lab.size + 1)
      case start => exact ⟨rfl, _, _, hF_1, hK₂, hc₃, hlC₂, hpC₂, hSA, hWl₂, hWp₂, hs, hlab, htv, hB⟩
      case pass =>
        rintro ⟨lb, i, prev, F⟩ A₂ M₃ ⟨rfl, m₀, vn, hF₃, hK₃, hc₀, hlC₀, hpC₀, hSA₀, hWl₀, hWp₀, hsz₀, hlb₀, hpr₀, hB₀⟩ hI₃ ih
        simp only at hF₃ hB₀ hlC₀ hsz₀ hlb₀ hpr₀
        have hbl₀ : bl < m₀.next := Nat.lt_of_lt_of_le hbl hc₀.blocks.1
        have hlA := cl_ints hF₃ hlC₀ hbl₀ hsz₀
        have hil : i < n := hsz₀ ▸ hB₀.i_lt
        refine reach_doWhile hIK hI₃ ?_
        intro hI₄
        unfold boB.L626_2
        c_vcg
        unfold boB.L627
        obtain ⟨blk, hblk, hal₀, hobj, hsz₁, -⟩ := (hlC₀.of_blocks (hF.base.chain.blocks_lt hbl₀)).1
        rw [cl_length] at hsz₁
        have hsl := (hlC₀.of_blocks (hF.base.chain.blocks_lt hbl₀)).slotAt
          ((hWl₀.of_blocks (hF.base.chain.blocks_lt hbl₀)).mono (by rw [cl_length]; omega))
          (Nat.le_refl _) (by decide) (Nat.dvd_zero 4) (i := i) (by rw [cl_length]; omega)
        c_rule (reach_vcg_asgIncLt (k := i) (blk := blk) (x := "i") (s := ⟨"i", M.next, .int 4 true 4, .int i⟩) hIK)
        all_goals try (
          have hli := hlb₀ i hil
          have hlC₁ := hlC₀.set (i := i) (by rw [cl_length]; omega) (prev : Int)
          rw [wrapS4_nat (by omega), cl_set] at hlC₁
          have hbl₁ : bl < (setMem m₀ bl (0 + 4 * i) ((bytesOfInt 4 (prev : Int)).map AByte.int)).next := by
            simpa using hbl₀
          have e1 : convInt L.target .int (i : Int) = i := cv_int hT (by omega) (by omega)
          have e2 : convInt L.target .int ((i : Int) + 1) = ((i + 1 : Nat) : Int) := by
            rw [cv_int hT (by omega) (by omega)]; omega
          rw [e1, e2] at hF
          simp only [wrapS4_nat (show i + 1 < 2 ^ 31 by omega), wrapS4_nat (show lb[i]! < 2 ^ 31 by omega)] at hF)
        case ht =>
          have hne : lb[i]! ≠ tv := fun e => ‹¬ _ = _› (by
            simp only [wrapS4_nat (show lb[i]! < 2 ^ 31 by omega)]; exact_mod_cast e)
          obtain ⟨hB', hμ⟩ := hB₀.round hne
          refine ih (lb.set! i prev, i + 1, lb[i]!, F - 1) _ _ ⟨rfl, _, _, hF, by simpa using hK₃,
            sco_setMem hc₀ (by simp) _ _, hlC₁, hpC₀.setMem_ne hlp.symm, setAt_of_blocks hSA₀ (setMem_blocks_ne hal),
            hWl₀.setMem _ _, hWp₀.of_blocks (setMem_blocks_ne hlp.symm), by simp [hsz₀], ?_, hli, hB'⟩ hμ ‹_›
          intro j' hj'
          by_cases e : i = j'
          · subst e; rw [getElem!_set!_self _ _ (by omega)]; exact hpr₀
          · rw [getElem!_set!_ne _ _ e]; exact hlb₀ j' hj'
        case hf.h =>
          have he : lb[i]! = tv := by
            have h := ‹wrapInt true 4 _ = _›
            simp only [wrapS4_nat (show lb[i]! < 2 ^ 31 by omega)] at h; exact_mod_cast h
          have hR := hB₀.stop he
          have hbp₁ : bpt < m₀.next := Nat.lt_of_lt_of_le hbp hc₀.blocks.1
          unfold boB.L632
          refine store_gen hIK hF (hpC₀.setMem_ne hlp.symm) (hWp₀.of_blocks (setMem_blocks_ne hlp.symm))
            (by simpa using hbp₁) hnp ‹_› (q := tc) (v := level) (by omega) (by c_val) (by c_val) (by c_side)
            (by c_side) (by c_side) (by c_val) hlev ‹_› ?_
          intro bs₂ M₅ hF₅ hK₅ hCp hI₆
          c_vcg
          obtain ⟨hkp, hok'⟩ := FrB.ret hF (k := .stop) rfl
          have hc₄ := sco_setMem (sco_setMem hc₀ (b := bl) (by simp) (0 + 4 * i)
            ((bytesOfInt 4 (prev : Int)).map AByte.int)) (b := bpt) (by simp) (4 * tc) bs₂
          refine hk _ _ rfl rfl (sco_keeps hc₄ hkp) ?_ ?_ ?_ hok' ‹_›
          · rw [hR]; exact (hlC₁.setMem_ne hlp).of_blocks (hkp.old bl (by simpa using hbl₀))
          · exact hCp.of_blocks (hkp.old bpt (by simpa using hbp₁))
          · have hba₀ : ba < m₀.next := Nat.lt_of_lt_of_le hba hc₀.blocks.1
            exact setAt_of_blocks hSA₀ ((hkp.old ba (by simpa using hba₀)).trans
              (by rw [setMem_blocks_ne hap, setMem_blocks_ne hal]))
        all_goals (rw [cv_int hT (x := (i : Int)) (by omega) (by omega)]; simp only [Nat.reduceSub, Int.reducePow]; omega)

/-- info: 'LvccNautyProofs.C.Breakout.breakoutBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms breakoutBody

end LvccNautyProofs.C.Breakout

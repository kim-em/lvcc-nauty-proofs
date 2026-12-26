/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.FmptnRules
import LvccNautyProofs.Model.FmptnLoop
import TrackerTheorems.VCG.PermsetRules
import TrackerTheorems.VCG.CompoundLt
import TrackerTheorems.VCG.PermsetFacts
import TrackerTheorems.VCG.ReachCond
import LvccNautyProofs.C.CheapBody
import TrackerTheorems.VCG.Examples.Permset
import LvccNautyProofs.C.CallFrameSteps

/-!
# `fmptn`'s body on `Reach` (nautil.c:425-446)

`fmptnBody`: from the parameters' frame (`lab` and `ptn` literal pointers
to the `int` arrays at `bl` and `bpt`, `fix` and `mcr` literal pointers to
disjoint `m`-word stretches of the block `bw`), every run of the body
under an invariant `I` kept by `IKeep` ends with `fix` and `mcr` holding
Hex's `fmptn lab ptn level n` (`Spec.SetAt`), the memory changed only in
`bw` (the Spec's v16 `ChangesOnly … [bw]`, a call frame, along the
frame's steps by `CallFrameSteps`).

* `empty_fix`, `empty_mcr`: the two `EMPTYSET` loops
  `for (; es_ > (setword*)set;) *--es_ = 0;` (`reach_vcg_asgPIncLt`).
* `addel_step`: one `ADDELEMENT`, `set[v >> 6] |= bit[v & 63]`
  (`reach_vcg_compoundLt`), with `sMem_addel` and `words_addel` for the
  words.
* The cell loop by `c_loop` on `MI` (`Model.FmptnLoop`'s `FInv`), the
  `lmin` loop on `LInv` by `reach_doWhile`/`reach_nullDo`; the test
  `lab[++i] < lmin` by the named premise `IteIdxRule` (`FmptnRules`).
* `setAt_of_cells`: the words at the exit are `Spec.SetAt`s.

Built on scratch pin lvcc `0f1fbdea` (PR2b-3's `PermsetRules`,
`CompoundLt`, `PermsetFacts`, `Examples.Permset`).
-/

namespace LvccNautyProofs.C.Fmptn
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs LvccNautyProofs.C.Cheap LvccNautyProofs.C.FmptnRules
  LvccNautyProofs.C.CallFrameSteps
open LvccNautyProofs.Spec (uNautil fd fb IsPerm PtnClosed)
open Hex.GraphIso.Nauty
open VerifiedCC.Logic.VCG.Examples (sMem bitN bitN_lt wBit sMem_or getD_lt ints_in al_in wrapU8_nat convU64_nat
  wrapS4_nat)

/-- `c_rule t`: apply the rule `t` (a lemma or a hypothesis) at the main
goal, its premises by `c_enter`'s discharge (`premises`) and its
continuations by `c_vcg`. -/
elab "c_rule " t:term : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some g ← VerifiedCC.Logic.VCG.enter g | Lean.Elab.Tactic.replaceMainGoal []; return
  let gs ← g.withContext do
    let e ← Lean.Elab.Tactic.elabTerm t none
    g.apply e
  let (left, conts) ← VerifiedCC.Logic.VCG.premises gs
  let mut out := []
  for c in conts do out := out ++ (← VerifiedCC.Logic.VCG.vcg c)
  Lean.Elab.Tactic.replaceMainGoal (out ++ left)

c_body fmB := (fb uNautil "fmptn").body

theorem fm_names : VCG.paramNames (fb uNautil "fmptn") = ["lab", "ptn", "level", "fix", "mcr", "m", "n"] := by rfl

/-- The parameters' scope. -/
abbrev fS (b bl bpt : BlockId) (level : Nat) (bw : BlockId) (ofix omcr mw n : Nat) : List Scope :=
  [⟨b, 7, [⟨"lab", b, .ptr, .ptr (.blk bl 0 .whole)⟩, ⟨"ptn", b + 1, .ptr, .ptr (.blk bpt 0 .whole)⟩,
    ⟨"level", b + 2, .int 4 true 4, .int level⟩, ⟨"fix", b + 3, .ptr, .ptr (.blk bw ofix .whole)⟩,
    ⟨"mcr", b + 4, .ptr, .ptr (.blk bw omcr .whole)⟩, ⟨"m", b + 5, .int 4 true 4, .int mw⟩,
    ⟨"n", b + 6, .int 4 true 4, .int n⟩]⟩]

/-- The activation at entry. -/
abbrev fA (b : BlockId) : Act :=
  bindFrom (Act.start uNautil (fd uNautil "fmptn") (fb uNautil "fmptn")) ["lab", "ptn", "level", "fix", "mcr", "m", "n"] b

/-- The locals' scope. -/
abbrev iS (c : BlockId) (vi vl : SV) : Scope :=
  ⟨c, 2, [⟨"i", c, .int 4 true 4, vi⟩, ⟨"lmin", c + 1, .int 4 true 4, vl⟩]⟩

/-- `EMPTYSET`'s block: its pointer `x`. -/
abbrev eS (x : String) (c : BlockId) (q : Ptr) : Scope := ⟨c, 1, [⟨x, c, .ptr, .ptr q⟩]⟩

/-- The activation in `EMPTYSET`'s block. -/
abbrev eA (x : String) (mn Mi Me : BlockId) : Act := bindFrom (bindFrom (fA mn) ["i", "lmin"] Mi) [x] Me

/-- `ADDELEMENT(set, x)` on the words representing `s`: they represent `s.insert x`. -/
theorem sMem_addel {n : Nat} {cs : List Nat} {s : VSet n} (hs : ∀ v, sMem cs v = s.mem v) {x : Nat} (hx : x < n)
    (hj : x / 64 < cs.length) (v : Nat) :
    sMem (cs.set (x / 64) (cs.getD (x / 64) 0 ||| bitN (x &&& 63))) v = (s.insert x).mem v := by
  rw [Nat.and_two_pow_sub_one_eq_mod x 6, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
    sMem_or hj (Nat.mod_lt _ (by decide)) v, hs v, VSet.mem_insert']
  have e : 64 * (x / 64) + x % 64 = x := Nat.div_add_mod x 64
  rw [e]
  by_cases h : v = x
  · subst h; simp [hx]
  · have : (v == x) = false := by simp [h]
    simp [this, Ne.symm h]

/-- The words stay below `2 ^ 64` after `ADDELEMENT`. -/
theorem words_addel {cs : List Nat} (hw : ∀ y ∈ cs, y < 2 ^ 64) (j k : Nat) :
    ∀ y ∈ cs.set j (cs.getD j 0 ||| bitN k), y < 2 ^ 64 := by
  intro y hy
  rcases List.mem_or_eq_of_mem_set hy with h | h
  · exact hw y h
  · rw [h]; exact Nat.or_lt_two_pow (getD_lt hw (by decide) j) (bitN_lt k)

set_option maxHeartbeats 1000000 in
/-- **`ADDELEMENT`**: `*lhs |= rhs;` with `lhs` the word `j` of a set of
words `cs` at offset `o` of the block `bw`, and `rhs` the value `bit[k]`:
the word becomes `cs[j] | bitN k`, by a write of 8 bytes there. -/
theorem addel_stepK {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
    (hIK : VCG.IKeep I K) {log : List Event} {stk : List Frame} (hT : L.target = Target.x86_64_linux)
    {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k' : Cont} {bw : BlockId} {o j kb sz : Nat} {cs : List Nat}
    {heap : Bool} (hF : FrB heap L m₀ A S M) (hC : CellsAt m₀ bw o 8 false (cs.map Int.ofNat)) (hW : Writable m₀ bw sz)
    (hsz : o + 8 * cs.length ≤ sz) (ha : 8 ∣ o) (hj : j < cs.length) (hwc : ∀ x ∈ cs, x < 2 ^ 64)
    (hb : bw < m₀.next) (hnK : ¬ K bw) (hK : ∀ b, K b → b < m₀.next)
    {lhs rhs : Ast.Expr} {ct : QualType} {tc fc : ConvKind} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hloc : locVal ⟨L, A⟩ M lhs = some (.blk bw (o + 8 * j) .whole)) (hvol : volFree ⟨L, A⟩ lhs = true)
    (hity : intTy lhs.ty = true) (hkind : lhs.ty.ty = .int .ulong)
    (hacc : accessOf L.target (L.enums A.unit) lhs.ty = some (.int 8 false, 8))
    (hrhs : pureVal ⟨L, A⟩ M rhs = some (bitN kb : Int)) (hct : ct.ty = .int .ulong)
    (hconv : intConvKind tc = true ∧ intConvKind fc = true)
    (hI : I (.stmt (.expr (.mk (.compoundAssign .bitOr (.unsigned 64) lhs rhs ct tc fc fe) ty cat loc)) k' A stk M, log))
    (h : ∀ (bs : List AByte) M', bs.length = 8 → FrB heap L (VerifiedCC.Logic.setMem m₀ bw (o + 8 * j) bs) A S M' →
      KeptOut [bw] M M' → M'.next = M.next →
      (∀ b, K b → b < (VerifiedCC.Logic.setMem m₀ bw (o + 8 * j) bs).next) →
      CellsAt (VerifiedCC.Logic.setMem m₀ bw (o + 8 * j) bs) bw o 8 false
        ((cs.set j (cs.getD j 0 ||| bitN kb)).map Int.ofNat) →
      I (.stmt .null k' A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k' A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.compoundAssign .bitOr (.unsigned 64) lhs rhs ct tc fc fe) ty cat loc)) k' A stk M, log) := by
  have he := hF.base.chain.blocks_lt hb
  have hC3 := hC.of_blocks he
  have hW3 := hW.of_blocks he
  have hcj : cs.getD j 0 < 2 ^ 64 := getD_lt hwc (by decide) _
  have hjm : j < (cs.map Int.ofNat).length := by simpa using hj
  have hor : cs.getD j 0 ||| bitN kb < 2 ^ 64 := Nat.or_lt_two_pow hcj (bitN_lt _)
  refine reach_compoundLStmt (b := bw) (off := o + 8 * j) (n := 8) (s := false) (al := 8)
    (x := ((cs.getD j 0 : Nat) : Int)) (kl := .ulong) hIK
    ⟨hloc, hvol, hity, hkind, hacc,
      by simpa using hC3.slotAt hW3 (by simp; omega) (by decide) ha (i := j) hjm,
      by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        have hcv := hC3.2 j hjm; rw [List.getElem_map] at hcv; simpa using hcv,
      hrhs, hconv, .ulong, false, 64, hct, rfl,
      by rw [convU64_nat hT hcj]; exact ia_or_u hcj (bitN_lt _)⟩
    hnK hI ?_
  intro hI₄
  rw [convU64_nat hT hor] at hI₄ ⊢
  refine h _ _ (cpdLBytes_length _ _) (hF.setMemS_lt hb StoreOK.ints _) (keptOut_setMem _ _ _ _)
    setMem_next (by simpa using hK) ?_ hI₄
  have h1 := hC.set (i := j) hjm (((cs.getD j 0 ||| bitN kb : Nat) : Int))
  rw [wrapU8_nat hor] at h1
  simpa [cpdLBytes, List.map_set] using h1

/-- `addel_stepK` without the continuation's memory facts. -/
theorem addel_step {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
    (hIK : VCG.IKeep I K) {log : List Event} {stk : List Frame} (hT : L.target = Target.x86_64_linux)
    {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k' : Cont} {bw : BlockId} {o j kb sz : Nat} {cs : List Nat}
    {heap : Bool} (hF : FrB heap L m₀ A S M) (hC : CellsAt m₀ bw o 8 false (cs.map Int.ofNat)) (hW : Writable m₀ bw sz)
    (hsz : o + 8 * cs.length ≤ sz) (ha : 8 ∣ o) (hj : j < cs.length) (hwc : ∀ x ∈ cs, x < 2 ^ 64)
    (hb : bw < m₀.next) (hnK : ¬ K bw) (hK : ∀ b, K b → b < m₀.next)
    {lhs rhs : Ast.Expr} {ct : QualType} {tc fc : ConvKind} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hloc : locVal ⟨L, A⟩ M lhs = some (.blk bw (o + 8 * j) .whole)) (hvol : volFree ⟨L, A⟩ lhs = true)
    (hity : intTy lhs.ty = true) (hkind : lhs.ty.ty = .int .ulong)
    (hacc : accessOf L.target (L.enums A.unit) lhs.ty = some (.int 8 false, 8))
    (hrhs : pureVal ⟨L, A⟩ M rhs = some (bitN kb : Int)) (hct : ct.ty = .int .ulong)
    (hconv : intConvKind tc = true ∧ intConvKind fc = true)
    (hI : I (.stmt (.expr (.mk (.compoundAssign .bitOr (.unsigned 64) lhs rhs ct tc fc fe) ty cat loc)) k' A stk M, log))
    (h : ∀ (bs : List AByte) M', bs.length = 8 → FrB heap L (VerifiedCC.Logic.setMem m₀ bw (o + 8 * j) bs) A S M' →
      (∀ b, K b → b < (VerifiedCC.Logic.setMem m₀ bw (o + 8 * j) bs).next) →
      CellsAt (VerifiedCC.Logic.setMem m₀ bw (o + 8 * j) bs) bw o 8 false
        ((cs.set j (cs.getD j 0 ||| bitN kb)).map Int.ofNat) →
      I (.stmt .null k' A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k' A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.compoundAssign .bitOr (.unsigned 64) lhs rhs ct tc fc fe) ty cat loc)) k' A stk M, log) :=
  addel_stepK hIK hT hF hC hW hsz ha hj hwc hb hnK hK hloc hvol hity hkind hacc hrhs hct hconv hI
    fun bs M' hl hF' _ _ hK' hC' hI' => h bs M' hl hF' hK' hC' hI'

/-- The activation in `EMPTYSET(mcr, m)`'s block, after `EMPTYSET(fix, m)`'s. -/
abbrev eA2 (mn Mi Me₀ Me : BlockId) : Act := bindFrom (eA "es_" mn Mi Me₀) ["es_.0"] Me

set_option maxHeartbeats 4000000 in
/-- **`EMPTYSET(fix, m)`'s loop** (nautil.c:429):
`for (; es_ > (setword*)fix;) *--es_ = 0;` from `es_ = fix + m` zeroes
`fix`'s `m` words, `mcr`'s cells (`wm`, disjoint) kept. -/
theorem empty_fix {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
    (hIK : VCG.IKeep I K) {log : List Event} {stk : List Frame} (hT : L.target = Target.x86_64_linux)
    {m m₀ M : Mem} {k : Cont} {mn Mi Me : BlockId} {bl bpt bw : BlockId} {level ofix omcr mw n sz : Nat}
    {vi vl : SV} {wm : List Int} (p : Nat → SrcPos)
    (hF : Fr L m₀ (eA "es_" mn Mi Me)
      (eS "es_" Me (.blk bw (ofix + 8 * mw) .whole) :: iS Mi vi vl :: fS mn bl bpt level bw ofix omcr mw n) M)
    (hK : ∀ b, K b → b < m₀.next) (hc : Spec.ChangesOnly m m₀ [bw]) (hbw : bw < m.next) (hnK : ¬ K bw)
    (hL : LiveAt m₀ bw sz 8) (hW : Writable m₀ bw sz) (hsz : ofix + 8 * mw ≤ sz) (hal : 8 ∣ ofix)
    (hO : CellsAt m₀ bw omcr 8 false wm) (hd : omcr + 8 * wm.length ≤ ofix ∨ ofix + 8 * mw ≤ omcr)
    (hI : I (.stmt (fmB.L429_3 p) k (eA "es_" mn Mi Me) stk M, log))
    (hk : ∀ m₁ M₁, Fr L m₁ (eA "es_" mn Mi Me)
        (eS "es_" Me (.blk bw ofix .whole) :: iS Mi vi vl :: fS mn bl bpt level bw ofix omcr mw n) M₁ →
      (∀ b, K b → b < m₁.next) → Spec.ChangesOnly m m₁ [bw] → CellsAt m₁ bw ofix 8 false (List.replicate mw 0) →
      CellsAt m₁ bw omcr 8 false wm → LiveAt m₁ bw sz 8 → Writable m₁ bw sz →
      I (.stmt .null k (eA "es_" mn Mi Me) stk M₁, log) →
      Reach (openLTS L E) I W Q (.stmt .null k (eA "es_" mn Mi Me) stk M₁, log)) :
    Reach (openLTS L E) I W Q (.stmt (fmB.L429_3 p) k (eA "es_" mn Mi Me) stk M, log) := by
  have hb0 : bw < m₀.next := Nat.lt_of_lt_of_le hbw hc.blocks.1
  c_loop (fun (e : Nat) A₁ M₁ => A₁ = eA "es_" mn Mi Me ∧
      ∃ m₀, Fr L m₀ (eA "es_" mn Mi Me)
        (eS "es_" Me (.blk bw (ofix + 8 * e) .whole) :: iS Mi vi vl :: fS mn bl bpt level bw ofix omcr mw n) M₁ ∧
        (∀ b, K b → b < m₀.next) ∧ Spec.ChangesOnly m m₀ [bw] ∧
        CellsAt m₀ bw (ofix + 8 * e) 8 false (List.replicate (mw - e) 0) ∧ CellsAt m₀ bw omcr 8 false wm ∧
        LiveAt m₀ bw sz 8 ∧ Writable m₀ bw sz ∧ e ≤ mw) (fun e => e) mw
  case start =>
    exact ⟨rfl, m₀, hF, hK, hc, by simpa using CellsAt.nil (hL.mono (by omega) (Nat.dvd_refl 8)), hO, hL, hW,
      Nat.le_refl _⟩
  case pass =>
    clear hF hK hc hO hL hW hb0
    rintro e A₁ M₁ ⟨rfl, m₀, hF₁, hK₁, hc, hC, hO, hL, hW, hle⟩ hI ih
    have hb2' : bw < m₀.next := Nat.lt_of_lt_of_le hbw hc.blocks.1
    have he₁ := hF₁.base.chain.blocks_lt hb2'
    have hL₁ : LiveAt M₁ bw sz 8 := hL.of_blocks he₁
    have hlo : M₁.isLiveObject bw := by
      obtain ⟨blk, h1, h2, h3, -⟩ := hL₁; exact ⟨blk, h1, h2, h3⟩
    c_enter
    · have hF₂ := hF
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      have hc' := sco_addCons hc h
      have he₂ := hF₂.base.chain.blocks_lt (show bw < (addCons m₀ h).next from hb2')
      have hW₂ : Writable M_1 bw sz := (hW.of_blocks (M := addCons m₀ h) rfl).of_blocks he₂
      have hL₂ : LiveAt M_1 bw sz 8 := (hL.of_blocks (M := addCons m₀ h) rfl).of_blocks he₂
      obtain ⟨blk, hblk, hal', hobj, hsz', -⟩ := id hL₂
      have hge := FrB.slot_ge hF₂ (s := ⟨"es_", Me, .ptr, .ptr (.blk bw (ofix + 8 * (e' + 1)) .whole)⟩)
        (by simp [flat])
      have hlo0 : LayOK L (eA "es_" mn Mi Me) fmB.ty0 .ptr := by c_side
      unfold fmB.L429_2
      refine reach_vcg_asgPIncLt (P := ⟨_, _, true, false, 8, _, _, _, false, _, _, _, _, _, Me, 8,
          .blk bw (ofix + 8 * (e' + 1)) .whole, .blk bw (ofix + 8 * e') .whole, bw, ofix + 8 * e', .int 8 false, 8,
          .int 0, (bytesOfInt 8 0).map AByte.int⟩)
        (x := "es_") (s := ⟨"es_", Me, .ptr, .ptr (.blk bw (ofix + 8 * (e' + 1)) .whole)⟩) hIK hF₂ rfl rfl ?ok rfl
        hb2' StoreOK.ints hI_1 hnK (by assumption) ?cont
      case ok =>
        exact ⟨Fr.pinc hF₂ (x := "es_") (s := ⟨"es_", Me, .ptr, .ptr (.blk bw (ofix + 8 * (e' + 1)) .whole)⟩)
            (l := p 14) (q := .blk bw (ofix + 8 * (e' + 1)) .whole) rfl rfl rfl hlo0 rfl
            (by rw [show ofix + 8 * (e' + 1) = ofix + 8 * e' + 8 by omega]; exact addPtr_dec hblk hal' hobj (by omega)),
          rfl, Nat.ne_of_lt (Nat.lt_of_lt_of_le hb2' hge), by c_side, by c_side,
          slotAt_of_live (by decide) hL₂ hW₂ (by show ofix + 8 * e' + 8 ≤ sz; omega) (Nat.dvd_add hal (Nat.dvd_mul_right 8 e')), rfl,
          .inl ⟨8, false, 0, rfl, rfl, rfl, by c_val⟩,
          allSub_conv (by simp [ValsAgree, VerifiedCC.Logic.pureVal, VerifiedCC.Logic.ptrVal, locVal])
            (allSub_const va_const),
          loadsAvoid_of (allSub_conv (fun _ _ _ _ _ _ _ h => by cases h)
            (allSub_const (fun _ _ _ _ _ _ _ h => by cases h)))⟩
      case cont =>
        intro M₃ hF₃ hI₃
        c_vcg
        have hC1 : CellsAt (addCons m₀ h) bw (ofix + 8 * e' + 8) 8 false (List.replicate (mw - (e' + 1)) 0) := by
          rw [show ofix + 8 * e' + 8 = ofix + 8 * (e' + 1) by omega]; exact hC.of_blocks (M := addCons m₀ h) rfl
        have hC' : CellsAt (setMem (addCons m₀ h) bw (ofix + 8 * e') ((bytesOfInt 8 0).map AByte.int)) bw
            (ofix + 8 * e') 8 false (List.replicate (mw - e') 0) := by
          have h0 := CellsAt.cons (cs := List.replicate (mw - (e' + 1)) 0) (o := ofix + 8 * e') (sg := false)
            (by decide) hC1 ((hW.of_blocks (M := addCons m₀ h) rfl).mono (by simp; omega))
            (Nat.dvd_add hal (Nat.dvd_mul_right 8 e')) 0
          rw [show mw - e' = (mw - (e' + 1)) + 1 by omega, List.replicate_succ]
          rw [show wrapInt false 8 0 = 0 by decide] at h0
          exact h0
        exact ih e' _ _ ⟨rfl, _, hF₃, by simpa using hI_1, sco_setMem hc' (by simp) _ _, hC',
          (hO.of_blocks (M := addCons m₀ h) rfl).setMem_disjoint (by simp [bytesOfInt]; omega),
          (hL.of_blocks (M := addCons m₀ h) rfl).setMem, (hW.of_blocks (M := addCons m₀ h) rfl).setMem _ _,
          by omega⟩ (by omega) (by assumption)
    · have he0 : e = 0 := by omega
      subst he0
      exact hk _ _ (by simpa using hF) hI_1 (sco_addCons hc h) (by simpa using hC.of_blocks (M := addCons m₀ h) rfl)
        (hO.of_blocks (M := addCons m₀ h) rfl) (hL.of_blocks (M := addCons m₀ h) rfl)
        (hW.of_blocks (M := addCons m₀ h) rfl) hI_2

set_option maxHeartbeats 4000000 in
/-- **`EMPTYSET(mcr, m)`'s loop** (nautil.c:430), as `empty_fix`: it zeroes
`mcr`'s `m` words, `fix`'s cells (`wm`, disjoint) kept. -/
theorem empty_mcr {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
    (hIK : VCG.IKeep I K) {log : List Event} {stk : List Frame} (hT : L.target = Target.x86_64_linux)
    {m m₀ M : Mem} {k : Cont} {mn Mi Me₀ Me : BlockId} {bl bpt bw : BlockId} {level omcr ofix mw n sz : Nat}
    {vi vl : SV} {wm : List Int} (p : Nat → SrcPos)
    (hF : Fr L m₀ (eA2 mn Mi Me₀ Me)
      (eS "es_.0" Me (.blk bw (omcr + 8 * mw) .whole) :: iS Mi vi vl :: fS mn bl bpt level bw ofix omcr mw n) M)
    (hK : ∀ b, K b → b < m₀.next) (hc : Spec.ChangesOnly m m₀ [bw]) (hbw : bw < m.next) (hnK : ¬ K bw)
    (hL : LiveAt m₀ bw sz 8) (hW : Writable m₀ bw sz) (hsz : omcr + 8 * mw ≤ sz) (hal : 8 ∣ omcr)
    (hO : CellsAt m₀ bw ofix 8 false wm) (hd : ofix + 8 * wm.length ≤ omcr ∨ omcr + 8 * mw ≤ ofix)
    (hI : I (.stmt (fmB.L430_3 p) k (eA2 mn Mi Me₀ Me) stk M, log))
    (hk : ∀ m₁ M₁, Fr L m₁ (eA2 mn Mi Me₀ Me)
        (eS "es_.0" Me (.blk bw omcr .whole) :: iS Mi vi vl :: fS mn bl bpt level bw ofix omcr mw n) M₁ →
      (∀ b, K b → b < m₁.next) → Spec.ChangesOnly m m₁ [bw] → CellsAt m₁ bw omcr 8 false (List.replicate mw 0) →
      CellsAt m₁ bw ofix 8 false wm → LiveAt m₁ bw sz 8 → Writable m₁ bw sz →
      I (.stmt .null k (eA2 mn Mi Me₀ Me) stk M₁, log) →
      Reach (openLTS L E) I W Q (.stmt .null k (eA2 mn Mi Me₀ Me) stk M₁, log)) :
    Reach (openLTS L E) I W Q (.stmt (fmB.L430_3 p) k (eA2 mn Mi Me₀ Me) stk M, log) := by
  have hb0 : bw < m₀.next := Nat.lt_of_lt_of_le hbw hc.blocks.1
  c_loop (fun (e : Nat) A₁ M₁ => A₁ = eA2 mn Mi Me₀ Me ∧
      ∃ m₀, Fr L m₀ (eA2 mn Mi Me₀ Me)
        (eS "es_.0" Me (.blk bw (omcr + 8 * e) .whole) :: iS Mi vi vl :: fS mn bl bpt level bw ofix omcr mw n) M₁ ∧
        (∀ b, K b → b < m₀.next) ∧ Spec.ChangesOnly m m₀ [bw] ∧
        CellsAt m₀ bw (omcr + 8 * e) 8 false (List.replicate (mw - e) 0) ∧ CellsAt m₀ bw ofix 8 false wm ∧
        LiveAt m₀ bw sz 8 ∧ Writable m₀ bw sz ∧ e ≤ mw) (fun e => e) mw
  case start =>
    exact ⟨rfl, m₀, hF, hK, hc, by simpa using CellsAt.nil (hL.mono (by omega) (Nat.dvd_refl 8)), hO, hL, hW,
      Nat.le_refl _⟩
  case pass =>
    clear hF hK hc hO hL hW hb0
    rintro e A₁ M₁ ⟨rfl, m₀, hF₁, hK₁, hc, hC, hO, hL, hW, hle⟩ hI ih
    have hb2' : bw < m₀.next := Nat.lt_of_lt_of_le hbw hc.blocks.1
    have he₁ := hF₁.base.chain.blocks_lt hb2'
    have hL₁ : LiveAt M₁ bw sz 8 := hL.of_blocks he₁
    have hlo : M₁.isLiveObject bw := by
      obtain ⟨blk, h1, h2, h3, -⟩ := hL₁; exact ⟨blk, h1, h2, h3⟩
    c_enter
    · have hF₂ := hF
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      have hc' := sco_addCons hc h
      have he₂ := hF₂.base.chain.blocks_lt (show bw < (addCons m₀ h).next from hb2')
      have hW₂ : Writable M_1 bw sz := (hW.of_blocks (M := addCons m₀ h) rfl).of_blocks he₂
      have hL₂ : LiveAt M_1 bw sz 8 := (hL.of_blocks (M := addCons m₀ h) rfl).of_blocks he₂
      obtain ⟨blk, hblk, hal', hobj, hsz', -⟩ := id hL₂
      have hge := FrB.slot_ge hF₂ (s := ⟨"es_.0", Me, .ptr, .ptr (.blk bw (omcr + 8 * (e' + 1)) .whole)⟩)
        (by simp [flat])
      have hlo0 : LayOK L (eA2 mn Mi Me₀ Me) fmB.ty0 .ptr := by c_side
      unfold fmB.L430_2
      refine reach_vcg_asgPIncLt (P := ⟨_, _, true, false, 8, _, _, _, false, _, _, _, _, _, Me, 8,
          .blk bw (omcr + 8 * (e' + 1)) .whole, .blk bw (omcr + 8 * e') .whole, bw, omcr + 8 * e', .int 8 false, 8,
          .int 0, (bytesOfInt 8 0).map AByte.int⟩)
        (x := "es_.0") (s := ⟨"es_.0", Me, .ptr, .ptr (.blk bw (omcr + 8 * (e' + 1)) .whole)⟩) hIK hF₂ rfl rfl ?ok rfl
        hb2' StoreOK.ints hI_1 hnK (by assumption) ?cont
      case ok =>
        exact ⟨Fr.pinc hF₂ (x := "es_.0") (s := ⟨"es_.0", Me, .ptr, .ptr (.blk bw (omcr + 8 * (e' + 1)) .whole)⟩)
            (l := p 34) (q := .blk bw (omcr + 8 * (e' + 1)) .whole) rfl rfl rfl hlo0 rfl
            (by rw [show omcr + 8 * (e' + 1) = omcr + 8 * e' + 8 by omega]; exact addPtr_dec hblk hal' hobj (by omega)),
          rfl, Nat.ne_of_lt (Nat.lt_of_lt_of_le hb2' hge), by c_side, by c_side,
          slotAt_of_live (by decide) hL₂ hW₂ (by show omcr + 8 * e' + 8 ≤ sz; omega) (Nat.dvd_add hal (Nat.dvd_mul_right 8 e')), rfl,
          .inl ⟨8, false, 0, rfl, rfl, rfl, by c_val⟩,
          allSub_conv (by simp [ValsAgree, VerifiedCC.Logic.pureVal, VerifiedCC.Logic.ptrVal, locVal])
            (allSub_const va_const),
          loadsAvoid_of (allSub_conv (fun _ _ _ _ _ _ _ h => by cases h)
            (allSub_const (fun _ _ _ _ _ _ _ h => by cases h)))⟩
      case cont =>
        intro M₃ hF₃ hI₃
        c_vcg
        have hC1 : CellsAt (addCons m₀ h) bw (omcr + 8 * e' + 8) 8 false (List.replicate (mw - (e' + 1)) 0) := by
          rw [show omcr + 8 * e' + 8 = omcr + 8 * (e' + 1) by omega]; exact hC.of_blocks (M := addCons m₀ h) rfl
        have hC' : CellsAt (setMem (addCons m₀ h) bw (omcr + 8 * e') ((bytesOfInt 8 0).map AByte.int)) bw
            (omcr + 8 * e') 8 false (List.replicate (mw - e') 0) := by
          have h0 := CellsAt.cons (cs := List.replicate (mw - (e' + 1)) 0) (o := omcr + 8 * e') (sg := false)
            (by decide) hC1 ((hW.of_blocks (M := addCons m₀ h) rfl).mono (by simp; omega))
            (Nat.dvd_add hal (Nat.dvd_mul_right 8 e')) 0
          rw [show mw - e' = (mw - (e' + 1)) + 1 by omega, List.replicate_succ]
          rw [show wrapInt false 8 0 = 0 by decide] at h0
          exact h0
        exact ih e' _ _ ⟨rfl, _, hF₃, by simpa using hI_1, sco_setMem hc' (by simp) _ _, hC',
          (hO.of_blocks (M := addCons m₀ h) rfl).setMem_disjoint (by simp [bytesOfInt]; omega),
          (hL.of_blocks (M := addCons m₀ h) rfl).setMem, (hW.of_blocks (M := addCons m₀ h) rfl).setMem _ _,
          by omega⟩ (by omega) (by assumption)
    · have he0 : e = 0 := by omega
      subst he0
      exact hk _ _ (by simpa using hF) hI_1 (sco_addCons hc h) (by simpa using hC.of_blocks (M := addCons m₀ h) rfl)
        (hO.of_blocks (M := addCons m₀ h) rfl) (hL.of_blocks (M := addCons m₀ h) rfl)
        (hW.of_blocks (M := addCons m₀ h) rfl) hI_2

/-- A set's words as Nat words. -/
theorem sMem_map (ws : List (BitVec 64)) (v : Nat) : sMem (ws.map BitVec.toNat) v = wmem ws v := by
  simp only [sMem, wmem, VerifiedCC.Logic.VCG.Examples.wBit, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ws[v / 64]? with
  | none => simp
  | some w => simp [BitVec.getLsbD]

/-- Words of `fix`'s or `mcr`'s cells representing `s` are a `SetAt`. -/
theorem setAt_of_cells {M : Mem} {n : Nat} {b : BlockId} {o : Nat} {cs : List Nat} {s : VSet n}
    (hC : CellsAt M b o 8 false (cs.map Int.ofNat)) (hl : cs.length = TrackerTheorems.Graphs.words n)
    (hw : ∀ x ∈ cs, x < 2 ^ 64) (hs : ∀ v, sMem cs v = s.mem v) : Spec.SetAt M n b o s := by
  have hid : (cs.map (BitVec.ofNat 64)).map BitVec.toNat = cs := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id cs]
    exact List.map_congr_left fun c hc => by simp [Nat.mod_eq_of_lt (hw c hc)]
  refine ⟨cs.map (BitVec.ofNat 64), ?_, by simp [hl], fun v => ?_⟩
  · have e : (cs.map (BitVec.ofNat 64)).map (fun w => (w.toNat : Int)) = cs.map Int.ofNat := by
      rw [List.map_map]
      exact List.map_congr_left fun c hc => by simp [Nat.mod_eq_of_lt (hw c hc)]
    show CellsAt M b o 8 false _
    rw [e]; exact hC
  · rw [← hs v, ← sMem_map, hid]

/-- The extent of `bit`'s decay. -/
theorem decay_bit_fm {L : Linked} {a : Act} {m : Mem} (hT : L.target = .x86_64_linux) (l : SrcPos) :
    decayExtent L a m (.mk (.var (.global "bit" none)) fmB.ty8 .lvalue l) = (0, 8) := by
  rw [decayExtent_arrayVar rfl]
  have e := arrayExtent_int (T := L.target) (P := L.prog a.unit) (k := .ulong) (q := { const := true })
    (an := some "setword") (n := 64) (sz := 8) (al := 8) (by rw [hT]; rfl) (by rw [hT]; rfl)
  simp only [QualType.ty, QualType.quals] at e ⊢
  rw [e]; rfl

macro_rules | `(tactic| c_side_pre) => `(tactic| rw [decay_bit_fm ‹_›])

/-- The main loop's invariant at `i`, a cell start: the frame from the
memory `m₀` (`fix`'s and `mcr`'s words `cf`, `cm` written), the words
representing the ghost sets `s`, and `FInv` for the cells done. -/
def MI (L : Linked) (K : BlockId → Prop) (m : Mem) (lab ptn : Array Nat) (bl bpt bw : BlockId)
    (level ofix omcr mw n sz : Nat) (Mi Me₀ Me : BlockId) (i : Nat) (A' : Act) (M' : Mem) : Prop :=
  A' = eA2 m.next Mi Me₀ Me ∧ ∃ (m₀ : Mem) (done rest : List (Nat × Nat)) (F : Nat) (s : VSet n × VSet n)
    (cf cm : List Nat) (vl : SV),
    Fr L m₀ A' (iS Mi (.int i) vl :: fS m.next bl bpt level bw ofix omcr mw n) M' ∧ (∀ b, K b → b < m₀.next) ∧
    Spec.ChangesOnly m m₀ [bw] ∧ CellsAt m₀ bw ofix 8 false (cf.map Int.ofNat) ∧
    CellsAt m₀ bw omcr 8 false (cm.map Int.ofNat) ∧ cf.length = mw ∧ cm.length = mw ∧
    (∀ x ∈ cf, x < 2 ^ 64) ∧ (∀ x ∈ cm, x < 2 ^ 64) ∧ (∀ v, sMem cf v = s.1.mem v) ∧ (∀ v, sMem cm v = s.2.mem v) ∧
    LiveAt m₀ bw sz 8 ∧ Writable m₀ bw sz ∧ FInv lab ptn level n done rest F i s
set_option maxHeartbeats 4000000 in
/-- **`fmptn`'s body on `Reach`** (nautil.c:425-446): from the parameters'
frame (`lab`, `ptn` literal pointers to `int` arrays, `fix` and `mcr`
literal pointers into the block `bw`, disjoint), every run of the body
under an invariant `I` kept by `IKeep` returns with `fix` and `mcr`
holding Hex's `fmptn lab ptn level n`, the memory changed only in `bw`.
`EMPTYSET` by `empty_fix`, `empty_mcr`; the cell loop by `c_loop` on
`FInv`, the `lmin` loop on `LInv` (`reach_doWhile`, `reach_nullDo`); the
test `lab[++i] < lmin` by the named premise `IteIdxRule`; each
`ADDELEMENT` by `addel_step`. -/
theorem fmptnBody {L : Linked} {E : EnvSpec} (hT : L.target = Target.x86_64_linux)
    {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : VCG.IKeep I K)
    {n mw level : Nat} {bl bpt bw bb : BlockId} {ofix omcr : Nat} {lab ptn : Array Nat} {fp : Nat → Int}
    (m M : Mem) (log : List Event) (stk : List Frame) (hK : ∀ b, K b → b < m.next)
    (hu : L.units[uNautil]? = some TrackerTheorems.NautyCanonIO.nautil) (hbt : L.resolve uNautil "bit" = some bb)
    (hbA : IntsAt m bb 0 8 false 64 (fun j => (bitN j : Int))) (hbAl : ∀ blk, m.blocks bb = some blk → BlkAligned blk 8)
    (hlA : IntsAt m bl 0 4 true n (fun j => (lab[j]! : Int))) (hpA : IntsAt m bpt 0 4 true n fp)
    (hcmp : ∀ j, j < n → ((level : Int) < fp j ↔ level < ptn[j]!))
    (hbb : bb ≠ bw) (hbl : bl ≠ bw) (hbp : bpt ≠ bw) (hfr : Mem.Fresh m)
    (hlab : ∀ j, j < n → lab[j]! < n) (hPC : PtnClosed n ptn level) (hmwE : mw = TrackerTheorems.Graphs.words n)
    (hF : Fr L m (fA m.next) (fS m.next bl bpt level bw ofix omcr mw n) M)
    {sz : Nat} (hL : LiveAt m bw sz 8) (hW : Writable m bw sz) (hsz1 : ofix + 8 * mw ≤ sz)
    (hsz2 : omcr + 8 * mw ≤ sz) (ha1 : 8 ∣ ofix) (ha2 : 8 ∣ omcr)
    (hd : ofix + 8 * mw ≤ omcr ∨ omcr + 8 * mw ≤ ofix) (hnK : ¬ K bw) (hbw : bw < m.next)
    (hmw : 64 * mw < 2 ^ 31)
    (hk : ∀ (a' : Act) M', a'.fn = fd uNautil "fmptn" → a'.unit = uNautil → Spec.ChangesOnly m M' [bw] →
      Spec.SetAt M' n bw ofix (fmptn lab ptn level n).1 → Spec.SetAt M' n bw omcr (fmptn lab ptn level n).2 →
      MemOK M' → I (.stmt .null .stop a' stk M', log) → Reach (openLTS L E) I W Q (.stmt .null .stop a' stk M', log))
    (hIdx : IteIdxRule) (hMn : m.next + 7 ≤ M.next) (p : Nat → SrcPos)
    (hI : I (.stmt (fmB.body p) (.endBlock (List.range' m.next 7) .stop) (fA m.next) stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (fmB.body p) (.endBlock (List.range' m.next 7) .stop) (fA m.next) stk M, log) := by
  have hn64 : n ≤ 64 * mw := hmwE ▸ words_mul_le hPC.2.1
  c_vcg
  unfold fmB.L429
  have hF₀ := ‹FrB _ _ _ _ _ _›
  obtain ⟨blk, hblk, hal, hobj, hsz, -⟩ := hL.of_blocks (hF₀.base.chain.blocks_lt hbw)
  have hlo0 : LayOK L (bindFrom (bindFrom (fA m.next) ["i", "lmin"] M.next) ["es_"] M_3.next) fmB.ty0 .ptr := by c_side
  refine reach_vcg_assignPtr hIK hF₀ rfl rfl hlo0 (q := .blk bw (ofix + 8 * mw) .whole) ?hv hK (by assumption) ?cont
  case hv =>
    rw [show ofix + 8 * mw = (((ofix : Nat) : Int) + (mw : Int) * ((8 : Nat) : Int)).toNat by omega]
    exact ptrVal_ptrAdd (ptv_cast (by c_val) (by rfl)) (by c_val) hblk hal hobj (by omega) (by omega) (by omega)
  case cont =>
    intro M' hF' hI'
    c_vcg
    refine empty_fix (wm := []) hIK hT p hF' hK (Spec.ChangesOnly.refl hfr _) hbw hnK hL hW hsz1 ha1
      (CellsAt.nil (hL.mono (by omega) (Nat.dvd_refl 8))) (by simp; omega) ‹_› ?k1
    intro m₁ M₁ hF₁ hK₁ hc₁ hCf _ hL₁ hW₁ hI₁
    c_vcg
    unfold fmB.L430
    have hF₀ := ‹FrB _ _ _ _ _ _›
    have hbw₁ : bw < m₁.next := Nat.lt_of_lt_of_le hbw hc₁.blocks.1
    obtain ⟨blk, hblk, hal, hobj, hsz, -⟩ := hL₁.of_blocks (hF₀.base.chain.blocks_lt hbw₁)
    have hlo0 : LayOK L (eA2 m.next M.next M_3.next M_6.next) fmB.ty0 .ptr := by c_side
    refine reach_vcg_assignPtr hIK hF₀ rfl rfl hlo0 (q := .blk bw (omcr + 8 * mw) .whole) ?hv hK₁ (by assumption) ?cont
    case hv =>
      rw [show omcr + 8 * mw = (((omcr : Nat) : Int) + (mw : Int) * ((8 : Nat) : Int)).toNat by omega]
      exact ptrVal_ptrAdd (ptv_cast (by c_val) (by rfl)) (by c_val) hblk hal hobj (by omega) (by omega) (by omega)
    case cont =>
      intro M' hF' hI'
      c_vcg
      refine empty_mcr hIK hT p hF' hK₁ hc₁ hbw hnK hL₁ hW₁ hsz2 ha2 hCf (by simp; omega) ‹_› ?k2
      intro m₂ M₂ hF₂ hK₂ hc₂ hCm hCf₂ hL₂ hW₂ hI₂
      c_vcg
      c_loop (MI L K m lab ptn bl bpt bw level ofix omcr mw n sz M.next M_3.next M_6.next) (fun i => n - i) 0
      case start =>
        refine ⟨rfl, m₂, [], cells ptn level n, n, (VSet.empty, VSet.empty), List.replicate mw 0, List.replicate mw 0,
          _, ‹_›, hK₂, hc₂, by simpa using hCf₂, by simpa using hCm, by simp, by simp, by simp, by simp, ?_, ?_, hL₂, hW₂,
          FInv.start lab ptn level n⟩
        all_goals intro v; simp [sMem, wBit, List.getD_eq_getElem?_getD, List.getElem?_replicate, VSet.mem_empty]; split <;> simp
      case pass =>
        rintro i A' M' ⟨rfl, m₀, done, rest, F, s, cf, cm, vl, hF₀, hK₀, hc₀, hCf₀, hCm₀, hlf, hlm, hwf, hwm, hsf, hsm,
          hL₀, hW₀, hFI⟩ hI₀ ih
        have hlA₀ := ints_in hF₀ (sco_vcg hc₀) hlA hbl
        have hpA₀ := ints_in hF₀ (sco_vcg hc₀) hpA hbp
        have hbA₀ := ints_in hF₀ (sco_vcg hc₀) hbA hbb
        c_enter
        · have hv : lab[i]! < n := hlab i h
          have hb0 : bw < m₀.next := Nat.lt_of_lt_of_le hbw hc₀.blocks.1
          have hbAl₀ := al_in hF₀ (sco_vcg hc₀) hbA hbAl hbb
          obtain ⟨blk, hblk, hal, hobj, hsz, -⟩ := hL₀.of_blocks (hF₀.base.chain.blocks_lt hb0)
          have hsh : ((lab[i]! / 64 : Nat) : Int) = (lab[i]! : Int) / 2 ^ Int.toNat 6 := by
            simp only [show Int.toNat 6 = 6 from rfl]; omega
          unfold fmB.L435
          refine addel_step hIK hT hF₀ hCf₀ hW₀ (by simp [hlf]; omega) ha1 (j := lab[i]! / 64)
            (kb := lab[i]! &&& 63) (by omega) hwf hb0 hnK hK₀ ?hl (by c_side) (by c_side) rfl (by c_side) ?hr rfl
            ⟨rfl, rfl⟩ (by assumption) ?cont
          case hl =>
            refine locVal_derefV ((ptrVal_ptrAdd (k := ((lab[i]! / 64 : Nat) : Int)) (by c_val) ?_ hblk hal hobj
              (by omega) (by omega) (by omega)).trans ?_)
            · rw [hsh]; c_val
            · congr 2; omega
          case hr =>
            exact pv_globIdx (k := lab[i]! &&& 63) (N := 64) (f := fun j => (bitN j : Int)) hu hbt hbA₀ rfl rfl rfl rfl rfl
              (decay_bit_fm hT _) hbAl₀ (by c_val) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) rfl (by c_side)
          case cont =>
            intro bs M₄ hbs hF₄ hK₄ hC₄ hI₄
            c_vcg
            have hc₁ := sco_setMem hc₀ (b := bw) (by simp) (ofix + 8 * (lab[i]! / 64)) bs
            have hCm₁ := hCm₀.setMem_disjoint (off := ofix + 8 * (lab[i]! / 64)) (v := bs) (by simp [hlm, hbs]; omega)
            have hW₁ := hW₀.setMem (b' := bw) (ofix + 8 * (lab[i]! / 64)) bs
            have hL₁ := hL₀.setMem (b := bw) (off := ofix + 8 * (lab[i]! / 64)) (v := bs)
            have hb1 : bw < (VerifiedCC.Logic.setMem m₀ bw (ofix + 8 * (lab[i]! / 64)) bs).next := by simpa using hb0
            have hlA₁ := ints_in hF₄ (sco_vcg hc₁) hlA hbl
            have hbA₁ := ints_in hF₄ (sco_vcg hc₁) hbA hbb
            have hbAl₁ := al_in hF₄ (sco_vcg hc₁) hbA hbAl hbb
            obtain ⟨blk', hblk', hal', hobj', hsz', -⟩ := hL₁.of_blocks (hF₄.base.chain.blocks_lt hb1)
            unfold fmB.L436
            refine addel_step hIK hT hF₄ hCm₁ hW₁ (by simp [hlm]; omega) ha2 (j := lab[i]! / 64)
              (kb := lab[i]! &&& 63) (by omega) hwm hb1 hnK hK₄ ?hl2 (by c_side) (by c_side) rfl (by c_side) ?hr2 rfl
              ⟨rfl, rfl⟩ (by assumption) ?cont2
            case hl2 =>
              refine locVal_derefV ((ptrVal_ptrAdd (k := ((lab[i]! / 64 : Nat) : Int)) (by c_val) ?_ hblk' hal' hobj'
                (by omega) (by omega) (by omega)).trans ?_)
              · rw [hsh]; c_val
              · congr 2; omega
            case hr2 =>
              exact pv_globIdx (k := lab[i]! &&& 63) (N := 64) (f := fun j => (bitN j : Int)) hu hbt hbA₁ rfl rfl rfl rfl
                rfl (decay_bit_fm hT _) hbAl₁ (by c_val) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) rfl (by c_side)
            case cont2 =>
              intro bs' M₅ hbs' hF₅ hK₅ hC₅ hI₅
              c_vcg
              have hc' : ¬ ptn[i]! > level := fun hgt => by have := (hcmp i h).2 hgt; omega
              obtain ⟨⟨rest', hFI'⟩, hμ⟩ := FInv.closed hFI hPC.1 hPC.2.2 h hc'
              exact ih (i + 1) _ _ ⟨rfl, _, _, rest', F - 1, _, _, _, vl, hF_1, hK₅, sco_setMem hc₁ (by simp) _ _,
                hC₄.setMem_disjoint (by simp [hlf, hbs']; omega), hC₅, by simp [hlf], by simp [hlm],
                words_addel hwf _ _, words_addel hwm _ _, sMem_addel hsf hv (by omega), sMem_addel hsm hv (by omega),
                hL₁.setMem, hW₁.setMem _ _, hFI'⟩ hμ ‹_›
        · have ho : ptn[i]! > level := (hcmp i h).1 h_1
          have hv : lab[i]! < n := hlab i h
          rw [wrapS4_nat (by omega)] at hF_1
          have hb0 : bw < m₀.next := Nat.lt_of_lt_of_le hbw hc₀.blocks.1
          c_loop (fun (a : Nat × Nat) A₂ M₂ => A₂ = eA2 m.next M.next M_3.next M_6.next ∧
              Fr L m₀ A₂ (iS M.next (.int a.1) (.int a.2) :: fS m.next bl bpt level bw ofix omcr mw n) M₂ ∧
              LInv lab ptn level n i a.1 a.2) (fun a => cellEnd ptn level i - a.1) (i, lab[i]!)
          case start => exact ⟨rfl, hF_1, LInv.start hPC.1 hlab h ho⟩
          case pass =>
            rintro ⟨j, lmin⟩ A₂ M₂ ⟨rfl, hF₂, hLI⟩ hI₂ ih₂
            simp only at hF₂ hLI
            obtain ⟨hj1, hm, hml, htest⟩ := hLI.round hPC.1 hPC.2.2 hlab h ho
            have hlA₂ := ints_in hF₂ (sco_vcg hc₀) hlA hbl
            have hpA₂ := ints_in hF₂ (sco_vcg hc₀) hpA hbp
            unfold fmB.L442_3
            refine reach_doWhile hIK hI₂ ?_
            intro hI₃
            unfold fmB.L442_2
            c_rule hIdx
            rotate_left
            · have := hlA.lt; show bl ≠ M.next; bomega
            · simp only [incVal, ite_true]; simp (disch := omega) only [cv_int hT]; omega
            · simp only [incVal, ite_true]; simp (disch := omega) only [cv_int hT]; omega
            simp only [incVal, ite_true] at *
            simp (disch := omega) only [cv_int hT, toNat_succ] at *
            have hlA₃ := ints_in hF (sco_vcg hc₀) hlA hbl
            have hpA₃ := ints_in hF (sco_vcg hc₀) hpA hbp
            by_cases hlt : lab[j + 1]! < lmin
            case' pos =>
              have e : minStep lab lmin (j + 1) = lab[j + 1]! := by simp [minStep, hlt]
              have hc : cmpRes CmpOp.lt (lab[j + 1]! : Int) (lmin : Int) ≠ 0 := by simp [cmpRes, cmpNum, hlt]
              rw [ite_eq_left hc] at *
              c_vcg
              rw [← e] at hF_1
              have hF₃ := hF_1
            case' neg =>
              have e : minStep lab lmin (j + 1) = lmin := by simp [minStep, hlt]
              have hc : ¬ cmpRes CmpOp.lt (lab[j + 1]! : Int) (lmin : Int) ≠ 0 := by simp [cmpRes, cmpNum, hlt]
              rw [ite_eq_right hc] at *
              rw [← e] at hF
              have hF₃ := hF
            all_goals
              have hpA₄ := ints_in hF₃ (sco_vcg hc₀) hpA hbp
              refine reach_nullDo hIK (by c_val) ‹_› ?dT ?dF
              case dT =>
                intro hx hI₄
                have hgt : ptn[j + 1]! > level := (hcmp (j + 1) hj1).1 (by simp [cmpNum] at hx; omega)
                obtain ⟨hLI', hμ⟩ := hLI.cont hm hml (htest.1 hgt)
                exact ih₂ (j + 1, minStep lab lmin (j + 1)) _ _ ⟨rfl, hF₃, hLI'⟩ hμ hI₄
              case dF =>
                intro hx hI₄
                c_vcg
                have hng : ¬ ptn[j + 1]! > level := fun hgt => by
                  have := (hcmp (j + 1) hj1).2 hgt; simp [cmpNum] at hx; omega
                obtain ⟨he, hmin⟩ := hLI.stop hm (fun hlt' => hng (htest.2 hlt'))
                obtain ⟨⟨rest', hFI'⟩, hμ⟩ := FInv.open hFI hPC.1 hPC.2.2 h ho hmin
                rw [← he] at hFI' hμ
                generalize hlm' : minStep lab lmin (j + 1) = lm at hF₃ hml hFI'
                have hbAl₄ := al_in hF₃ (sco_vcg hc₀) hbA hbAl hbb
                have hbA₄ := ints_in hF₃ (sco_vcg hc₀) hbA hbb
                obtain ⟨blk, hblk, hal, hobj, hsz, -⟩ := hL₀.of_blocks (hF₃.base.chain.blocks_lt hb0)
                have hsh : ((lm / 64 : Nat) : Int) = (lm : Int) / 2 ^ Int.toNat 6 := by
                  simp only [show Int.toNat 6 = 6 from rfl]; omega
                unfold fmB.L444
                refine addel_step hIK hT hF₃ hCm₀ hW₀ (by simp [hlm]; omega) ha2 (j := lm / 64)
                  (kb := lm &&& 63) (by omega) hwm hb0 hnK hK₀ ?hl3 (by c_side) (by c_side) rfl (by c_side) ?hr3 rfl
                  ⟨rfl, rfl⟩ (by assumption) ?cont3
                case hl3 =>
                  refine locVal_derefV ((ptrVal_ptrAdd (k := ((lm / 64 : Nat) : Int)) (by c_val) ?_ hblk hal hobj
                    (by omega) (by omega) (by omega)).trans ?_)
                  · rw [hsh]; c_val
                  · congr 2; omega
                case hr3 =>
                  exact pv_globIdx (k := lm &&& 63) (N := 64) (f := fun j => (bitN j : Int)) hu hbt hbA₄ rfl rfl rfl rfl
                    rfl (decay_bit_fm hT _) hbAl₄ (by c_val) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) rfl
                    (by c_side)
                case cont3 =>
                  intro bs M₄ hbs hF₄ hK₄ hC₄ hI₅
                  c_vcg
                  exact ih (j + 1 + 1) _ _ ⟨rfl, _, _, rest', F - 1, (s.1, s.2.insert lm), cf, _, _, by assumption, hK₄, sco_setMem hc₀ (by simp) _ _,
                    hCf₀.setMem_disjoint (by simp [hlf, hbs]; omega), hC₄, hlf, by simp [hlm],
                    hwf, words_addel hwm _ _, hsf, sMem_addel hsm hml (by omega),
                    hL₀.setMem, hW₀.setMem _ _, hFI'⟩ hμ ‹_›
        · obtain ⟨hkp, hok'⟩ := FrB.ret hF (k := .stop) rfl
          have hb0 : bw < m₀.next := Nat.lt_of_lt_of_le hbw hc₀.blocks.1
          have e := hFI.exit (by omega)
          subst e
          exact hk _ _ rfl rfl (sco_keeps hc₀ hkp) (setAt_of_cells (hCf₀.of_blocks (hkp.old bw hb0)) (hmwE ▸ hlf) hwf hsf)
            (setAt_of_cells (hCm₀.of_blocks (hkp.old bw hb0)) (hmwE ▸ hlm) hwm hsm) hok' ‹_›

/-- info: 'LvccNautyProofs.C.Fmptn.fmptnBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fmptnBody

end LvccNautyProofs.C.Fmptn

/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.ShortpruneBody

/-!
# `longprune`'s body on `Reach` (nautil.c:647-662)

`longpruneBody`: from the parameters' frame (`tcell`, `fix` literal pointers
to `m` words at `bt`, `bf`; `bottom`, `top` to offsets `0` and `16 M K` of
the store `bw`, pair `k`'s words at `16 M k` and `8 (2 M k + M)`), every run
of the body under an invariant `I` kept by `IKeep` ends with `tcell`
representing Hex's `longprune tcell fixedpts autos` (`Spec.SetAt`), the
memory changed only in `bt` (the Spec's v16 `ChangesOnly`).

* `nsLoop`: the `NOTSUBSET` loop with its `break` (`reach_break`, the
  `for`'s `breakOut` is `([], k)`), for any continuation: `i` ends at
  `nsScan` (`NsInv`).
* `andLoop`: the `INTERSECT` loop through `bottom`, for any continuation
  (`AndInv`, `and_step`).
* The pair loop by `c_loop` on `PairInv`; `bottom < top` by `cv_ptrRel`,
  `bottom += M` by `c_vcg` with its move `addPtr_fr`.
* `iu_not_bv`: the value of `~x` on a 64-bit word.

`bottom < top` compares pointers into `bw`, so `bw` must be a live object
even when the store is empty (`hlv : Spec.LiveObj m bw 0`, block liveness
only: the moves and reads of `bottom` take their room from the pairs'
cells); `StoreAt` gives that only for a non-empty store.

No named premise. Built on scratch pin lvcc `0f1fbdea`.
-/

namespace LvccNautyProofs.C.Longprune
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs LvccNautyProofs.C.Cheap LvccNautyProofs.C.CallFrameSteps
  LvccNautyProofs.C.Fmptn LvccNautyProofs.C.Shortprune
open LvccNautyProofs.Spec (uNautil fd fb)
open Hex.GraphIso.Nauty
open VerifiedCC.Logic.VCG.Examples (wrapU8_nat convU64_nat)

c_body lpB := (fb uNautil "longprune").body

theorem lp_names : VCG.paramNames (fb uNautil "longprune") = ["tcell", "fix", "bottom", "top", "m"] := by rfl

/-- `~x` of a 64-bit word, unsigned. -/
@[c_val] theorem iu_not_bv {y : BitVec 64} :
    intUnary .bitNot false 64 (y.toNat : Int) = some ((~~~ y).toNat : Int) := by
  simp [intUnary, BitVec.ofInt_natCast]

/-- The parameters' scope: `bottom` at `ob`, `top` at `ot` of `bw`. -/
abbrev pS (b bt bf bw : BlockId) (ob ot mw : Nat) : List Scope :=
  [⟨b, 5, [⟨"tcell", b, .ptr, .ptr (.blk bt 0 .whole)⟩, ⟨"fix", b + 1, .ptr, .ptr (.blk bf 0 .whole)⟩,
    ⟨"bottom", b + 2, .ptr, .ptr (.blk bw ob .whole)⟩, ⟨"top", b + 3, .ptr, .ptr (.blk bw ot .whole)⟩,
    ⟨"m", b + 4, .int 4 true 4, .int mw⟩]⟩]

/-- The activation at entry. -/
abbrev pA (b : BlockId) : Act :=
  bindFrom (Act.start uNautil (fd uNautil "longprune") (fb uNautil "longprune")) ["tcell", "fix", "bottom", "top", "m"] b

/-- The activation inside the body's block (`i`). -/
abbrev lA (b c : BlockId) : Act := bindFrom (pA b) ["i"] c

set_option maxHeartbeats 4000000 in
/-- **The `NOTSUBSET` loop** (nautil.c:653-654), for any continuation `k`:
`i` ends at `nsScan fx bo mw 0`, by the loop's exit or its `break`. -/
theorem nsLoop {L : Linked} {E : EnvSpec} (hT : L.target = Target.x86_64_linux)
    {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : VCG.IKeep I K) {log : List Event}
    {stk : List Frame} {k : Cont} {m₀ M : Mem} {b c bt bf bw : BlockId} {ob ot mw : Nat}
    {fx bo : List (BitVec 64)} (hF : Fr L m₀ (lA b c) (iS c (.int 0) :: pS b bt bf bw ob ot mw) M)
    (hCf : CellsAt m₀ bf 0 8 false (wc fx)) (hCb : CellsAt m₀ bw ob 8 false (wc bo))
    (hlf : fx.length = mw) (hlb : bo.length = mw) (hmw : mw < 2 ^ 31) (hK : ∀ b, K b → b < m₀.next)
    (hbf : bf < m₀.next) (hbw : bw < m₀.next) (p : Nat → SrcPos)
    (hR : ∀ cs M', Fr L (addCons m₀ cs) (lA b c) (iS c (.int (nsScan fx bo mw 0 : Nat)) :: pS b bt bf bw ob ot mw) M' →
      I (.stmt .null k (lA b c) stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k (lA b c) stk M', log))
    (hI : I (.stmt (lpB.L653_2 p) k (lA b c) stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (lpB.L653_2 p) k (lA b c) stk M, log) := by
  c_loop (fun (i : Nat) A' M' => A' = lA b c ∧
      ∃ cs, Fr L (addCons m₀ cs) A' (iS c (.int i) :: pS b bt bf bw ob ot mw) M' ∧ NsInv fx bo mw i)
    (fun i => mw - i) 0
  case start => exact ⟨rfl, [], hF, NsInv.start fx bo mw⟩
  case pass =>
    rintro i A' M' ⟨rfl, cs, hF₀, hN⟩ hI₀ ih
    c_enter
    · have hbf' : bf < (addCons m₀ cs).next := hbf
      have hbw' : bw < (addCons m₀ cs).next := hbw
      have hIf := ((hCf.of_blocks (M := addCons m₀ cs) rfl).chain hF₀.base.chain hbf').intsAt
        (Nat.lt_of_lt_of_le hbf' hF₀.base.chain.next_le)
      have hIb := ((hCb.of_blocks (M := addCons m₀ cs) rfl).chain hF₀.base.chain hbw').intsAt
        (Nat.lt_of_lt_of_le hbw' hF₀.base.chain.next_le)
      simp only [wc, List.length_map] at hIf hIb
      unfold lpB.L654
      refine reach_vcg_iteC hIK hF₀ (x := ((((fx.getD i 0).toNat &&& (~~~ (bo.getD i 0)).toNat : Nat)) : Int))
        ?hv (by simpa using hK) hI_1 ?hbrk ?hnul
      case hv =>
        show pureVal _ _ _ = _
        refine ev_arith rfl rfl rfl ?vx (ev_unary rfl rfl ?vy iu_not_bv) (ia_and_u (BitVec.isLt _) (BitVec.isLt _))
        case vx =>
          refine (pv_ptrIdx (f := fun j => (wc fx).getD j 0) (k := i) (by c_val) hIf (by c_val) (by omega) (by c_side)
            (by c_side) (by c_side)).trans ?_
          simp only [wc_getD]
        case vy =>
          refine (pv_ptrIdx (f := fun j => (wc bo).getD j 0) (k := i) (by c_val) hIb (by c_val) (by omega) (by c_side)
            (by c_side) (by c_side)).trans ?_
          simp only [wc_getD]
      case hbrk =>
        intro cs' M₂ hF₂ _ hK₂ hx hI₂
        refine reach_break hIK rfl hI₂ (fun hI₃ => ?_)
        have hz : wd fx i &&& ~~~ wd bo i ≠ 0 := fun h0 => hx (by
          have := congrArg BitVec.toNat h0
          simp only [wd, BitVec.toNat_and] at this
          rw [this]; rfl)
        have e := hN.brk h hz
        exact hR (cs' ++ cs) _ (by rw [e, show M₂.freeAll [] = M₂ from rfl]; simpa using hF₂) hI₃
      case hnul =>
        intro cs' M₂ hF₂ _ hK₂ hx hI₂
        c_vcg
        have hz : ¬ wd fx i &&& ~~~ wd bo i ≠ 0 := fun h0 => h0 (by
          apply BitVec.eq_of_toNat_eq
          simp only [wd, BitVec.toNat_and]; exact_mod_cast hx)
        obtain ⟨hN', hμ⟩ := hN.step h hz
        exact ih (i + 1) _ _ ⟨rfl, cs' ++ cs,
          by rw [show ((i + 1 : Nat) : Int) = (i : Int) + 1 by omega]; simpa using hF_1, hN'⟩ hμ ‹_›
    · exact hR cs M' (by rw [hN.exit (by omega)]; rwa [show i = mw by have := hN.i_le; omega] at hF₀) ‹_›

set_option maxHeartbeats 4000000 in
/-- **The `INTERSECT` loop** (nautil.c:658), for any continuation `k`:
`tcell`'s words `cur` become `andUpTo cur bo mw`, `bo` the words at
`bottom`, the memory changed only in `bt` since `m`. -/
theorem andLoop {L : Linked} {E : EnvSpec} (hT : L.target = Target.x86_64_linux)
    {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : VCG.IKeep I K) {log : List Event}
    {stk : List Frame} {k : Cont} {m m₀ M : Mem} {b c bt bf bw : BlockId} {ob ot mw sz : Nat}
    {cur bo : List (BitVec 64)} (hF : Fr L m₀ (lA b c) (iS c (.int 0) :: pS b bt bf bw ob ot mw) M)
    (hK : ∀ b, K b → b < m₀.next) (hc : Spec.ChangesOnly m m₀ [bt]) (hCt : CellsAt m₀ bt 0 8 false (wc cur))
    (hW : Writable m₀ bt sz) (hsz : 8 * mw ≤ sz) (hCb : CellsAt m bw ob 8 false (wc bo))
    (hlc : cur.length = mw) (hlb : bo.length = mw) (hmw : mw < 2 ^ 31)
    (hbt : bt < m.next) (hbw : bw < m.next) (hne : bw ≠ bt) (hnK : ¬ K bt) (p : Nat → SrcPos)
    (hR : ∀ m₁ M', Fr L m₁ (lA b c) (iS c (.int mw) :: pS b bt bf bw ob ot mw) M' → (∀ b, K b → b < m₁.next) →
      Spec.ChangesOnly m m₁ [bt] → CellsAt m₁ bt 0 8 false (wc (andUpTo cur bo mw)) → Writable m₁ bt sz →
      I (.stmt .null k (lA b c) stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k (lA b c) stk M', log))
    (hI : I (.stmt (lpB.L658_3 p) k (lA b c) stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (lpB.L658_3 p) k (lA b c) stk M, log) := by
  c_loop (fun (a : List (BitVec 64) × Nat) A' M' => A' = lA b c ∧
      ∃ m₁, Fr L m₁ A' (iS c (.int a.2) :: pS b bt bf bw ob ot mw) M' ∧ (∀ b, K b → b < m₁.next) ∧
        Spec.ChangesOnly m m₁ [bt] ∧ CellsAt m₁ bt 0 8 false (wc a.1) ∧ Writable m₁ bt sz ∧ AndInv cur bo a.1 a.2)
    (fun a => mw - a.2) (cur, 0)
  case start => exact ⟨rfl, m₀, hF, hK, hc, hCt, hW, AndInv.start cur bo⟩
  case pass =>
    rintro ⟨cur', i⟩ A' M' ⟨rfl, m₁, hF₀, hK₀, hc₀, hC₀, hW₀, hA⟩ hI₀ ih
    simp only at hF₀ hA hC₀
    have hb₀ : bt < m₁.next := Nat.lt_of_lt_of_le hbt hc₀.blocks.1
    have hlc' : cur'.length = mw := by rw [hA.length, hlc]
    have hIA := ((hCb.changesOnly (sco_vcg hc₀) hbw (by simpa using hne)).chain hF₀.base.chain
      (Nat.lt_of_lt_of_le hbw hc₀.blocks.1)).intsAt
      (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hbw hc₀.blocks.1) hF₀.base.chain.next_le)
    simp only [wc, List.length_map] at hIA
    c_enter
    · obtain ⟨blk, hblk, hal, hobj, hsz₀, -⟩ := (hC₀.of_blocks (hF₀.base.chain.blocks_lt hb₀)).1
      simp only [wc, List.length_map] at hsz₀
      unfold lpB.L658_2
      refine and_step hIK hT hF₀ hC₀ hW₀ (by omega) (Nat.dvd_zero 8) (j := i) (y := wd bo i) (by omega) hb₀ hnK hK₀
        ?asL (by c_side) (by c_side) rfl (by c_side) ?asR rfl ⟨rfl, rfl⟩ ‹_› ?asK
      case asL =>
        refine locVal_derefV ((ptrVal_ptrAdd (k := (i : Int)) (by c_val) (by c_val) hblk hal hobj
          (by omega) (by omega) (by omega)).trans ?_)
        congr 2; omega
      case asR =>
        refine (pv_ptrIdx (f := fun j => (wc bo).getD j 0) (k := i) (by c_val) hIA (by c_val) (by omega) (by c_side)
          (by c_side) (by c_side)).trans ?_
        simp only [wc_getD]; rfl
      case asK =>
        intro bs M₄ hF₄ hK₄ hC₄ hI₄
        c_vcg
        obtain ⟨hA', hμ⟩ := hA.step (by omega)
        exact ih (cur'.set i (wd cur' i &&& wd bo i), i + 1) _ _ ⟨rfl, _,
          by rw [show ((i + 1 : Nat) : Int) = (i : Int) + 1 by omega]; assumption, hK₄,
          sco_setMem hc₀ (by simp) _ _, hC₄, hW₀.setMem _ _, hA'⟩ (by rw [hlc] at hμ; omega) ‹_›
    · have e := hA.exit (by omega)
      rw [hlc] at e
      exact hR _ _ (by rwa [show i = mw by have := hA.i_le; omega] at hF₀) hK₀ hc₀ (e ▸ hC₀) hW₀ ‹_›

/-- **`p += y`** for a pointer at `off` of `b`, `y` words of cells there:
the move stays inside the block (`addPtr`, C17 6.5.6p8). -/
theorem addPtr_fr {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {b : BlockId} {off : Nat}
    {cs : List Int} (hF : Fr L m₀ A S M) (h : CellsAt m₀ b off 8 false cs) (hb : b < m₀.next) {y : Nat}
    (hy : y ≤ cs.length) :
    addPtr M (.blk b off .whole) (cpdBy false (y : Int) 8) =
      some (.blk b (((off : Int) + cpdBy false (y : Int) 8).toNat) .whole) := by
  obtain ⟨⟨blk, hbk, ha, ho, hs, -⟩, -⟩ := h.chain hF.base.chain hb
  simp only [VerifiedCC.Logic.addPtr, hbk, cpdBy, Bool.false_eq_true, ↓reduceIte]
  exact ite_eq_left ⟨ha, ho, by omega, by omega, by omega⟩

theorem off_mul (mw kk : Nat) : 8 * (2 * mw * kk + mw) = 8 * 2 * mw * kk + 8 * mw := by
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]

/-- The first `bottom += M`: pair `kk`'s second half. -/
theorem off_step1 (mw kk : Nat) :
    ((((8 * 2 * mw * kk : Nat) : Int) + cpdBy false (mw : Int) 8).toNat) = 8 * (2 * mw * kk + mw) := by
  simp only [cpdBy, Bool.false_eq_true, ↓reduceIte]
  rw [off_mul]; generalize 8 * 2 * mw * kk = X; omega

/-- The second `bottom += M`: the next pair. -/
theorem off_step2 (mw kk : Nat) :
    ((((8 * (2 * mw * kk + mw) : Nat) : Int) + cpdBy false (mw : Int) 8).toNat) = 8 * 2 * mw * (kk + 1) := by
  simp only [cpdBy, Bool.false_eq_true, ↓reduceIte]
  rw [← pair_off_succ, off_mul]; generalize 8 * 2 * mw * kk = X; omega

theorem lpC_length (m : Nat) (fx : List (BitVec 64)) :
    ∀ (ps : List Pair) (tw : List (BitVec 64)), (lpC m fx tw ps).length = tw.length
  | [], _ => rfl
  | _ :: ps, tw => by
    simp only [lpC]; rw [lpC_length m fx ps]; split <;> simp [andUpTo_length]

set_option maxHeartbeats 8000000 in
/-- **`longprune`'s body on `Reach`** (nautil.c:647-662): `tcell` the words
`tw` at `bt` representing `tcell`, `fix` the words `fx` at `bf`
representing `fixedpts`, the store at `bw` the pairs `ps` representing
`autos`; at the end `tcell` represents `longprune tcell fixedpts autos`,
the memory changed only in `bt`. -/
theorem longpruneBody {L : Linked} {E : EnvSpec} (hT : L.target = Target.x86_64_linux)
    {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : VCG.IKeep I K)
    {n mw : Nat} {bt bf bw : BlockId} {tw fx : List (BitVec 64)} {tcell fixedpts : VSet n}
    {autos : Array (VSet n × VSet n)} {ps : List Pair}
    (m M : Mem) (log : List Event) (stk : List Frame) (hK : ∀ b, K b → b < m.next)
    (hF : Fr L m (pA m.next) (pS m.next bt bf bw 0 (8 * 2 * mw * ps.length) mw) M)
    (hCt : CellsAt m bt 0 8 false (wc tw)) (hCf : CellsAt m bf 0 8 false (wc fx))
    (hrt : Rep n tw tcell) (hrf : Rep n fx fixedpts) (hp : PairsRep n ps autos.toList)
    (hps : ∀ j (hj : j < ps.length), CellsAt m bw (8 * 2 * mw * j) 8 false (wc ps[j].1) ∧
      CellsAt m bw (8 * (2 * mw * j + mw)) 8 false (wc ps[j].2))
    (hlv : Spec.LiveObj m bw 0) (hmwE : mw = TrackerTheorems.Graphs.words n) (hmw : mw < 2 ^ 31)
    {sz : Nat} (hW : Writable m bt sz) (hsz : 8 * mw ≤ sz)
    (hbt : bt < m.next) (hbf : bf < m.next) (hbw : bw < m.next) (hft : bf ≠ bt) (hwt : bw ≠ bt)
    (hnK : ¬ K bt) (hfr : Mem.Fresh m)
    (hk : ∀ (a' : Act) M', a'.fn = fd uNautil "longprune" → a'.unit = uNautil → Spec.ChangesOnly m M' [bt] →
      Spec.SetAt M' n bt 0 (longprune tcell fixedpts autos) →
      MemOK M' → I (.stmt .null .stop a' stk M', log) → Reach (openLTS L E) I W Q (.stmt .null .stop a' stk M', log))
    (p : Nat → SrcPos)
    (hI : I (.stmt (lpB.body p) (.endBlock (List.range' m.next 5) .stop) (pA m.next) stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (lpB.body p) (.endBlock (List.range' m.next 5) .stop) (pA m.next) stk M, log) := by
  have hmw0 : 0 < mw := by rw [hmwE]; unfold TrackerTheorems.Graphs.words; omega
  have hlf : fx.length = mw := by rw [hrf.1, hmwE]
  have hlt : tw.length = mw := by rw [hrt.1, hmwE]
  obtain ⟨hpl, hpr⟩ := (pairsRep_iff ps autos.toList).mp hp
  have hl1 : ∀ j (hj : j < ps.length), ps[j].1.length = mw := fun j hj => by
    rw [(hpr j hj (by rw [← hpl]; exact hj)).1.1, hmwE]
  have hl2 : ∀ j (hj : j < ps.length), ps[j].2.length = mw := fun j hj => by
    rw [(hpr j hj (by rw [← hpl]; exact hj)).2.1, hmwE]
  c_vcg
  c_loop (fun (a : List (BitVec 64) × Nat) A' M' => A' = lA m.next M.next ∧
      ∃ m₀ vi, Fr L m₀ A' (iS M.next vi :: pS m.next bt bf bw (8 * 2 * mw * a.2) (8 * 2 * mw * ps.length) mw) M' ∧
        (∀ b, K b → b < m₀.next) ∧ Spec.ChangesOnly m m₀ [bt] ∧ CellsAt m₀ bt 0 8 false (wc a.1) ∧
        Writable m₀ bt sz ∧ PairInv mw fx tw ps a.1 a.2)
    (fun a => ps.length - a.2) (tw, 0)
  case start => exact ⟨rfl, m, _, by rw [Nat.mul_zero]; exact hF, hK, Spec.ChangesOnly.refl hfr _, hCt, hW,
    PairInv.start _ _ _ _⟩
  case pass =>
    rintro ⟨cur, kk⟩ A' M' ⟨rfl, m₀, vi, hF₀, hK₀, hc₀, hC₀, hW₀, hP⟩ hI₀ ih
    simp only at hF₀ hC₀ hP
    have hbw₀ : bw < m₀.next := Nat.lt_of_lt_of_le hbw hc₀.blocks.1
    have hlo : M'.isLiveObject bw := by
      obtain ⟨blk, h1, h2, h3, -⟩ := hlv
      exact ⟨blk, ((hF₀.base.chain.blocks_lt hbw₀).trans ((sco_vcg hc₀).blocks hbw (by simpa using hwt))).trans h1,
        h2, h3⟩
    c_enter
    · have hkk : kk < ps.length := by
        have h2 : 16 * mw * kk < 16 * mw * ps.length := by exact_mod_cast h_1
        exact Nat.lt_of_mul_lt_mul_left h2
      obtain ⟨hP1, hP2⟩ := hps kk hkk
      have hbf₀ : bf < m₀.next := Nat.lt_of_lt_of_le hbf hc₀.blocks.1
      have hCf₀ : CellsAt (addCons m₀ h) bf 0 8 false (wc fx) :=
        (hCf.changesOnly (sco_vcg hc₀) hbf (by simpa using hft)).of_blocks rfl
      have hC1₀ : CellsAt (addCons m₀ h) bw (8 * 2 * mw * kk) 8 false (wc ps[kk].1) :=
        (hP1.changesOnly (sco_vcg hc₀) hbw (by simpa using hwt)).of_blocks rfl
      refine nsLoop hT hIK hF hCf₀ hC1₀ hlf (hl1 kk hkk) hmw (by simpa using hK₀) hbf₀ hbw₀ p ?R ‹I (.stmt (lpB.L653_2 p) _ _ _ _, _)›
      intro cs M₅ hF₅ hI₅
      have hKc : ∀ b, K b → b < (addCons (addCons m₀ h) cs).next := by simpa using hK₀
      have hP2₀ : CellsAt (addCons (addCons m₀ h) cs) bw (8 * (2 * mw * kk + mw)) 8 false (wc ps[kk].2) :=
        (hP2.changesOnly (sco_vcg hc₀) hbw (by simpa using hwt)).of_blocks rfl
      have eo := off_step1 mw kk
      have hlc : cur.length = mw := by rw [hP.cur_eq, lpC_length, hlt]
      c_vcg
      · have he : nsScan fx ps[kk].1 mw 0 = mw := by exact_mod_cast h_2
        rw [eo] at hF
        refine andLoop hT hIK hF hKc (sco_addCons (sco_addCons hc₀ h) cs) (hC₀.of_blocks rfl)
          (hW₀.of_blocks rfl) hsz hP2 hlc (hl2 kk hkk) hmw hbt hbw hwt hnK p ?R2 ‹_›
        intro m₁ M₆ hF₆ hK₆ hc₆ hC₆ hW₆ hI₆
        have hbw₁ : bw < m₁.next := Nat.lt_of_lt_of_le hbw hc₆.blocks.1
        have hP2₁ := hP2.changesOnly (sco_vcg hc₆) hbw (by simpa using hwt)
        c_vcg
        · rw [off_step2] at hF_1
          obtain ⟨hP', hμ⟩ := hP.step hkk
          rw [lpStep_hit he] at hP'
          exact ih (andUpTo cur ps[kk].2 mw, kk + 1) _ _ ⟨rfl, m₁, _, hF_1, hK₆, hc₆, hC₆, hW₆, hP'⟩ hμ ‹_›
        · exact addPtr_fr hF₆ hP2₁ hbw₁ (by simp [hl2 kk hkk])
      · have hne : ¬ nsScan fx ps[kk].1 mw 0 = mw := fun e => h_2 (by rw [e])
        rw [off_step1, off_step2] at hF
        obtain ⟨hP', hμ⟩ := hP.step hkk
        rw [lpStep_miss hne] at hP'
        exact ih (cur, kk + 1) _ _ ⟨rfl, _, _, hF, hKc, sco_addCons (sco_addCons hc₀ h) cs, hC₀.of_blocks rfl,
          hW₀.of_blocks rfl, hP'⟩ hμ ‹_›
      · refine addPtr_fr hF_1 (by rw [eo]; exact hP2₀) hbw₀ (by simp [hl2 kk hkk])
      · exact addPtr_fr hF₅ (hC1₀.of_blocks rfl) hbw₀ (by simp [hl1 kk hkk])
    · obtain ⟨hkp, hok⟩ := FrB.ret hF_1 (k := .stop) rfl
      have hbt₀ : bt < m₀.next := Nat.lt_of_lt_of_le hbt hc₀.blocks.1
      have hkn : ¬ kk < ps.length := fun hlt => by
        have h3 : 16 * mw * kk < 16 * mw * ps.length := Nat.mul_lt_mul_of_pos_left hlt (by omega)
        have h4 : (16 * mw * kk : Int) < 16 * mw * ps.length := by exact_mod_cast h3
        exact absurd h_1 (Int.not_le.mpr h4)
      have e := hP.exit hkn
      refine hk _ _ rfl rfl (sco_keeps (sco_addCons hc₀ h) hkp) ⟨cur, ?_, ?_⟩ hok ‹_›
      · exact (show CellsAt _ bt 0 8 false (wc cur) from
          (hC₀.of_blocks (M := addCons m₀ h) rfl).of_blocks (hkp.old bt hbt₀))
      · rw [e, hmwE]; exact longprune_value hrf hrt hp

/-- info: 'LvccNautyProofs.C.Longprune.longpruneBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms longpruneBody

end LvccNautyProofs.C.Longprune

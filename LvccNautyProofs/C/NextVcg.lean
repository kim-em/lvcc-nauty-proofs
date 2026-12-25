/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import TrackerTheorems.VCG.AllImports
import LvccNautyProofs.Model.Next
import LvccNautyProofs.Spec.Specs

/-!
# `nextelement` by `c_vcg`, in the Reach layer

PR1's `nextSpecV` (`TrackerTheorems/VCG/Examples/Next.lean`, an `Exec`
proof) restated for `Reach (openLTS L E) I W Q` under an invariant `I`
kept by the changes of memory that keep the protected blocks `K`
(`IKeep`), every protected block below the caller's `next`: the same
`c_vcg`, `c_loop`, `c_enter` run, the returns by `reach_retSpec` (the
Reach twin of `vcg_retSpec`). Then `nextelementOSpec`, with the
library's model (`Examples.nextC`) shown equal to the pilot's.
-/

namespace LvccNautyProofs.C.Vcg

open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.NautyCanonIO TrackerTheorems.Run



section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {log : List Event} {stk : List Frame}

/-- **A `return` to the specification's continuation** (`vcg_retSpec`, Reach). -/
theorem reach_retSpec {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {fn₀ : FunctionDecl} {u₀ : Nat}
    {v R : Int} (hF : Fr L m₀ A S M) (hsc : k.scopes = scopes S)
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), a'.fn = fn₀ → a'.unit = u₀ → Keeps m₀ (m₂.freeAll k.scopes) →
      MemOK (m₂.freeAll k.scopes) → I (.ret (.int R) k a' stk m₂, log) →
      Reach (openLTS L E) I W Q (.ret (.int R) k a' stk m₂, log))
    (hfn : A.fn = fn₀) (hun : A.unit = u₀) (hv : v = R) (hI : I (.ret (.int v) k A stk M, log)) :
    Reach (openLTS L E) I W Q (.ret (.int v) k A stk M, log) :=
  hv ▸ hk k M A hfn hun (hF.ret hsc).1 (hF.ret hsc).2 (hv ▸ hI)
end

/-- `r_ret hk`: `c_ret` for `Reach`; the goal left is the value's equation. -/
macro "r_ret " hk:term : tactic => `(tactic| (
  refine reach_retSpec ‹Fr _ _ _ _ _› (by simp [Cont.scopes, scopes]) $hk ?_ ?_ ?_ ‹_›
  · first
    | (simp only [bindFrom_fn, VerifiedCC.C.Act.start]; done)
    | (simp only [bindFrom_fn, ‹SameFn _ _›.fn]; done)
    | (rw [‹SameFn _ _›.fn]; simp only [bindFrom_fn, VerifiedCC.C.Act.start]; done)
  · first
    | (simp only [bindFrom_unit, VerifiedCC.C.Act.start]; done)
    | (simp only [bindFrom_unit, ‹SameFn _ _›.unit]; done)
    | (rw [‹SameFn _ _›.unit]; simp only [bindFrom_unit, VerifiedCC.C.Act.start]; done)))

set_option maxHeartbeats 4000000 in
/-- **`nextelement` returns `nextC`** (`nextSpecV`, Reach): every run from the
entry under `I` reaches the return of `nextC ws mN pos`, the caller's memory kept. -/
theorem nextR {L : Linked} {E : EnvSpec} {u bl : Nat} (hT : L.target = Target.x86_64_linux)
    (hu : L.units[u]? = some nautil) (hres : L.resolve u "leftbit" = some bl)
    {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : IKeep I K) (log : List Event)
    (ws : List (BitVec 64)) (mN : Nat) (pos : Int) (bs : BlockId) (off : Nat) (m : Mem) (stk : List Frame)
    (hlen : ws.length = mN) (hm1 : 1 ≤ mN) (hm : 64 * mN < 2 ^ 31) (hp0 : -1 ≤ pos) (hp1 : pos < 64 * mN)
    (hok : MemOK m) (hK : ∀ b, K b → b < m.next) (hS : IntsAt m bs off 8 false mN (fun i => (Examples.wordN ws i : Int)))
    (hLB : IntsAt m bl 0 4 true 256 (fun j => (VCG.lbN j : Int))) (hLBa : ∀ blk, m.blocks bl = some blk → VerifiedCC.Logic.BlkAligned blk 4)
    (hk : ∀ (k : Cont) m₂ (a' : Act), a'.fn = Examples.nextDecl → a'.unit = u → Keeps m (m₂.freeAll k.scopes) →
      MemOK (m₂.freeAll k.scopes) → I (.ret (.int (Examples.nextC ws mN pos)) k a' stk m₂, log) →
      Reach (openLTS L E) I W Q (.ret (.int (Examples.nextC ws mN pos)) k a' stk m₂, log))
    (hI : I (.stmt Examples.nextBody.body (.endBlock (List.range' m.next 3) .stop) (Examples.nPA u m.next) stk
      (pushArgs (L.declTy u) m Examples.nextBody.params.toList [.ptr (.blk bs off .whole), .int (mN : Int), .int pos]), log)) :
    Reach (openLTS L E) I W Q (.stmt Examples.nextBody.body (.endBlock (List.range' m.next 3) .stop) (Examples.nPA u m.next) stk
      (pushArgs (L.declTy u) m Examples.nextBody.params.toList [.ptr (.blk bs off .whole), .int (mN : Int), .int pos]), log) := by
  obtain ⟨p, hp⟩ := Examples.nxB.eq
  rw [hp] at hI ⊢
  c_vcg
  -- `m == 1`: the four returns.
  all_goals try (r_ret hk; obtain rfl : mN = 1 := by omega)
  all_goals try first
    | (c_arith_prep; simp_all [Examples.nextC, Examples.scanC, Examples.wordN]; done)
    | (have : pos.toNat < 64 := by omega
       c_arith_prep; simp_all [Examples.nextC, Examples.scanC, Examples.wordN, Nat.mod_eq_of_lt this,
         Nat.div_eq_of_lt this]
       intro; omega)
  -- The loop, from `w` and `setwd`, on both entry paths.
  c_loop (Examples.nI L u m M bs off ws mN pos) (fun a => mN - a.1) (0, (ws.getD 0 0).toNat)
  case start => exact ⟨SameFn.refl _, ‹_›, by omega, BitVec.isLt _, by simp [Examples.nextC, Examples.wordN, *]⟩
  rotate_left
  c_loop (Examples.nI L u m M bs off ws mN pos) (fun a => mN - a.1) (pos.toNat >>> Int.toNat 6,
    (ws.getD (pos.toNat >>> Int.toNat 6) 0).toNat &&& Int.toNat 9223372036854775807 >>> (pos.toNat &&& Int.toNat 63))
  case start =>
    refine ⟨SameFn.refl _, ‹_›, ?_, Nat.lt_of_le_of_lt Nat.and_le_left (BitVec.isLt _), ?_⟩
    · simp only [Int.reduceToNat, Nat.shiftRight_eq_div_pow]; omega
    · simp only [Examples.nextC, Examples.wordN, Int.reduceToNat, Nat.shiftRight_eq_div_pow,
        Nat.and_two_pow_sub_one_eq_mod _ 6]
      simp only [show ¬pos < 0 by omega, ite_false]
  -- A pass, from `(w, setwd)`.
  all_goals
    clear ‹Fr _ _ _ _ _›
    rintro ⟨w, x⟩ A M' ⟨hA, hF, hw, hx, hn⟩ hI ih
    c_enter
  all_goals
    simp only at hw hx hn
    rw [show mN - w = (mN - (w + 1)) + 1 by omega] at hn
    first
    | (refine ih (w + 1, (ws.getD (w + 1) 0).toNat) A _ ⟨hA, ‹_›, by omega, BitVec.isLt _, ?_⟩ (by simp; omega) ‹_›
       rw [hn]
       simp [Examples.scanC, *, show w + 1 ≠ mN by omega, Examples.wordN])
    | (r_ret hk
       rw [hn]
       c_arith_prep
       simp_all [Examples.scanC, Int.natCast_add, Int.natCast_mul]
       try omega)


/-! ### The library's model is the pilot's -/

theorem lbN_eq (j : Nat) : VerifiedCC.Logic.VCG.lbN j = LvccNautyProofs.lbN j := by
  unfold VerifiedCC.Logic.VCG.lbN LvccNautyProofs.lbN
  rw [show VerifiedCC.Logic.VCG.leftbitTab = LvccNautyProofs.leftbitTab by rfl]

theorem fbN_eq (x : Nat) : VerifiedCC.Logic.VCG.fbN x = LvccNautyProofs.fbN x := by
  unfold VerifiedCC.Logic.VCG.fbN LvccNautyProofs.fbN; simp only [lbN_eq]

theorem scanCv_eq (ws : List (BitVec 64)) (mN : Nat) :
    ∀ f w x, Examples.scanC ws mN f w x = LvccNautyProofs.scanC ws mN f w x
  | 0, _, _ => rfl
  | f + 1, w, x => by
    simp only [Examples.scanC, LvccNautyProofs.scanC, fbN_eq, scanCv_eq ws mN f]; rfl

theorem bm_div : ∀ p, p < 64 → (2 ^ 63 - 1) / 2 ^ p = 2 ^ (63 - p) - 1 := by decide

theorem nextC_eq (ws : List (BitVec 64)) (mN : Nat) (pos : Int) :
    Examples.nextC ws mN pos = if pos < 0 then LvccNautyProofs.scanC ws mN mN 0 (LvccNautyProofs.wordN ws 0)
      else LvccNautyProofs.scanC ws mN (mN - pos.toNat / 64) (pos.toNat / 64)
        (LvccNautyProofs.wordN ws (pos.toNat / 64) % 2 ^ (63 - pos.toNat % 64)) := by
  unfold Examples.nextC
  rw [scanCv_eq, scanCv_eq]
  have h : 0x7FFFFFFFFFFFFFFF >>> (pos.toNat % 64) = 2 ^ (63 - pos.toNat % 64) - 1 := by
    rw [Nat.shiftRight_eq_div_pow]; exact bm_div _ (Nat.mod_lt _ (by decide))
  rw [h, Nat.and_two_pow_sub_one_eq_mod]; rfl

end LvccNautyProofs.C.Vcg

namespace LvccNautyProofs.Spec

open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.NautyCanonIO Hex.GraphIso.Nauty

theorem fd_next : fd uNautil "nextelement" = Examples.nextDecl := rfl
theorem fb_next : fb uNautil "nextelement" = Examples.nextBody := rfl
theorem next_size : Examples.nextBody.params.size = 3 := by decide
theorem next_names : VerifiedCC.Logic.VCG.paramNames Examples.nextBody = ["set1", "m", "pos"] := by decide

/-- **`nextelement` meets its `OSpec` when `set1` is the block pointer
itself** (Reach layer, by `c_vcg`): `NextelementOSpec`'s Pre, and the first
argument exactly `.ptr (.blk bs off .whole)`. The v8 Pre also admits any `q`
with `PtrTo m q bs off` (an ambiguous `.amb` pointer, or one `norm`-equal to
the block pointer); the pinned VCG has no rule for loads through such a `q`. -/
theorem nextelementOSpec_blk {L : Linked} (S : NautyLink L) {E : EnvSpec} {I W : State × List Event → Prop}
    (hI : IFits S I) (n : Nat) (ws : List (BitVec 64)) (s : VSet n) (pos : Int) (bs : BlockId) (off : Nat) :
    OSpec (L := L) E I W uNautil (fd uNautil "nextelement") (fb uNautil "nextelement")
      (fun args m => args.head? = some (.ptr (.blk bs off .whole)) ∧ AllTables S m ∧
        ArgsAre m args [.ptr (.blk bs off .whole), .int (TrackerTheorems.Graphs.words n), .int pos] ∧
        Rep n ws s ∧ -1 ≤ pos ∧ pos < n ∧ n ≤ nMax ∧ LvccNautyProofs.C.SetBlk bs off ws m)
      (fun _ m r M => r = .int (LvccNautyProofs.nextResult s (if pos < 0 then none else some pos.toNat)) ∧
        ChangesOnly m M []) := by
  obtain ⟨Kp, hIK, hKc, -⟩ := hI
  rintro log Q m stk args - hIe hok ⟨hq, hAT, hA, hr, hp0, hp1, hn, hS⟩ hk
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, args = [a, b, c] := by
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, args⟩⟩⟩⟩ <;> simp_all [ArgsAre]
  simp only [ArgsAre, and_true] at hA
  simp only [List.head?_cons, Option.some.injEq] at hq
  subst hq
  obtain ⟨-, rfl, rfl⟩ : _ ∧ b = .int (TrackerTheorems.Graphs.words n) ∧ c = .int pos := hA
  have hLB := (hAT.1 1 (by decide)).2.1
  have hlen : ws.length = TrackerTheorems.Graphs.words n := hr.1
  have hfr : ∀ {c blk}, m.blocks c = some blk → c < m.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hok.fresh _ h'] at h; cases h
  obtain ⟨⟨blk, hbk, hal, hobj, hsz⟩, hv⟩ := hS
  obtain ⟨⟨lblk, hlb, hd, hlsz⟩, hlv⟩ := hLB
  unfold nMax at hn
  have hR := nextelement_value hr pos hp1
  rw [← C.Vcg.nextC_eq] at hR
  have hw1 : 1 ≤ TrackerTheorems.Graphs.words n := by
    unfold TrackerTheorems.Graphs.words; omega
  have hw2 : n ≤ 64 * TrackerTheorems.Graphs.words n := by
    unfold TrackerTheorems.Graphs.words; omega
  have hw3 : 64 * TrackerTheorems.Graphs.words n < 2 ^ 31 := by
    unfold TrackerTheorems.Graphs.words; omega
  rw [fd_next, fb_next]
  unfold VerifiedCC.Logic.VCG.entryState
  rw [next_size, next_names]
  refine C.Vcg.nextR S.target (S.units 1 nautil rfl)
    (S.resolves 1 nautil "leftbit" rfl (.inr (.inl (by decide)))) hIK log ws _ pos bs off m stk hlen hw1 hw3 hp0
    (by omega) hok (fun b hb => hAT.2 b (hKc b hb))
    ⟨hfr hbk, ⟨blk, hbk, hal, hobj, by rw [hlen] at hsz; exact hsz⟩, fun i hi => hv i (by rw [hlen]; exact hi)⟩
    ⟨hfr hlb, ⟨lblk, hlb, hd.1, hd.2.1, by omega⟩, fun j hj => by
      rw [C.Vcg.lbN_eq, Nat.zero_add]; exact hlv j hj⟩
    (fun b h => by rw [hlb] at h; cases h; exact hd.2.2.2) ?_ hIe
  intro k m₂ a' hfn hun hKeeps hok₂ hI'
  rw [hR] at hI' ⊢
  exact hk k m₂ a' _ log hI' hfn hun hok₂ ⟨rfl, rfl, hKeeps.next_le, fun b hb _ => hKeeps.old b hb⟩

end LvccNautyProofs.Spec

/-- info: 'LvccNautyProofs.Spec.nextelementOSpec_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LvccNautyProofs.Spec.nextelementOSpec_blk

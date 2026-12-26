/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.FmptnBody
import LvccNautyProofs.Model.PruneLoop

/-!
# `shortprune`'s body on `Reach` (nautil.c:593-598)

`shortprune`: from the parameters' frame (`set1` a literal pointer to the
`m` words at `b1`, `set2` one to the `m` words at `b2 + o2`, another block),
every run of the body under an invariant `I` kept by `IKeep` ends with
`set1` representing `s1 ∩ s2` (`Spec.SetAt`), the memory changed only in
`b1` (the Spec's v16 `ChangesOnly`, by `CallFrameSteps`).

* `and_step`: one `INTERSECT`, `set1[i] &= set2[i]` (`reach_vcg_compoundLt`),
  on the words as `BitVec 64`s.
* The loop by `c_loop` on `AndInv` (`Model.PruneLoop`); its exit by
  `AndInv.exit_rep`.

No named premise. Built on scratch pin lvcc `0f1fbdea`.
-/

namespace LvccNautyProofs.C.Shortprune
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs LvccNautyProofs.C.Cheap LvccNautyProofs.C.CallFrameSteps
  LvccNautyProofs.C.Fmptn
open LvccNautyProofs.Spec (uNautil fd fb)
open Hex.GraphIso.Nauty
open VerifiedCC.Logic.VCG.Examples (wrapU8_nat convU64_nat)

c_body spB := (fb uNautil "shortprune").body

theorem sp_names : VCG.paramNames (fb uNautil "shortprune") = ["set1", "set2", "m"] := by rfl

/-- The words' cells. -/
abbrev wc (ws : List (BitVec 64)) : List Int := ws.map fun w => (w.toNat : Int)

/-- **`INTERSECT`**: `*lhs &= rhs;` with `lhs` the word `j` of the words
`cur` at offset `o` of the block `b`, and `rhs` of value the word `y`: the
word becomes `cur[j] &&& y`, by a write of 8 bytes there. -/
theorem and_step {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
    (hIK : VCG.IKeep I K) {log : List Event} {stk : List Frame} (hT : L.target = Target.x86_64_linux)
    {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k' : Cont} {b : BlockId} {o j sz : Nat}
    {cur : List (BitVec 64)} {y : BitVec 64}
    (hF : Fr L m₀ A S M) (hC : CellsAt m₀ b o 8 false (wc cur)) (hW : Writable m₀ b sz)
    (hsz : o + 8 * cur.length ≤ sz) (ha : 8 ∣ o) (hj : j < cur.length)
    (hb : b < m₀.next) (hnK : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    {lhs rhs : Ast.Expr} {ct : QualType} {tc fc : ConvKind} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hloc : locVal ⟨L, A⟩ M lhs = some (.blk b (o + 8 * j) .whole)) (hvol : volFree ⟨L, A⟩ lhs = true)
    (hity : intTy lhs.ty = true) (hkind : lhs.ty.ty = .int .ulong)
    (hacc : accessOf L.target (L.enums A.unit) lhs.ty = some (.int 8 false, 8))
    (hrhs : pureVal ⟨L, A⟩ M rhs = some (y.toNat : Int)) (hct : ct.ty = .int .ulong)
    (hconv : intConvKind tc = true ∧ intConvKind fc = true)
    (hI : I (.stmt (.expr (.mk (.compoundAssign .bitAnd (.unsigned 64) lhs rhs ct tc fc fe) ty cat loc)) k' A stk M, log))
    (h : ∀ (bs : List AByte) M', Fr L (VerifiedCC.Logic.setMem m₀ b (o + 8 * j) bs) A S M' →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b (o + 8 * j) bs).next) →
      CellsAt (VerifiedCC.Logic.setMem m₀ b (o + 8 * j) bs) b o 8 false (wc (cur.set j (cur.getD j 0 &&& y))) →
      I (.stmt .null k' A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k' A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.compoundAssign .bitAnd (.unsigned 64) lhs rhs ct tc fc fe) ty cat loc)) k' A stk M, log) := by
  have he := hF.base.chain.blocks_lt hb
  have hC3 := hC.of_blocks he
  have hW3 := hW.of_blocks he
  have hcj : (cur.getD j 0).toNat < 2 ^ 64 := BitVec.isLt _
  have hjm : j < (wc cur).length := by simpa using hj
  have hgj : cur.getD j 0 = cur[j] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  refine reach_vcg_compoundLt (b := b) (off := o + 8 * j) (n := 8) (s := false) (al := 8)
    (x := (((cur.getD j 0).toNat : Nat) : Int)) (kl := .ulong) hIK hF
    ⟨hloc, hvol, hity, hkind, hacc,
      by simpa using hC3.slotAt hW3 (by simp; omega) (by decide) ha (i := j) hjm,
      by
        have hcv := hC3.2 j hjm; simp only [wc, List.getElem_map] at hcv; rw [hgj]; exact hcv,
      hrhs, hconv, .ulong, false, 64, hct, rfl,
      by rw [convU64_nat hT hcj]; exact ia_and_u hcj (BitVec.isLt _)⟩
    hb hnK hK hI ?_
  intro M₄ hF₄ hK₄ hI₄
  have hand : (cur.getD j 0).toNat &&& y.toNat < 2 ^ 64 := Nat.and_lt_two_pow _ (BitVec.isLt _)
  rw [convU64_nat hT hand] at hF₄ hK₄
  refine h _ M₄ hF₄ hK₄ ?_ hI₄
  have h1 := hC.set (i := j) hjm ((((cur.getD j 0).toNat &&& y.toNat : Nat)) : Int)
  rw [wrapU8_nat hand] at h1
  have e : wc (cur.set j (cur.getD j 0 &&& y)) = (wc cur).set j (((cur.getD j 0).toNat &&& y.toNat : Nat) : Int) := by
    simp [wc, List.map_set, BitVec.toNat_and]
  rw [e]; simpa [cpdLBytes] using h1

theorem wc_getD (ws : List (BitVec 64)) (i : Nat) : (wc ws).getD i 0 = ((ws.getD i 0).toNat : Int) := by
  simp only [wc, List.getD_eq_getElem?_getD, List.getElem?_map]; cases ws[i]? <;> rfl

/-- The parameters' scope. -/
abbrev pS (b b1 b2 : BlockId) (o2 mw : Nat) : List Scope :=
  [⟨b, 3, [⟨"set1", b, .ptr, .ptr (.blk b1 0 .whole)⟩, ⟨"set2", b + 1, .ptr, .ptr (.blk b2 o2 .whole)⟩,
    ⟨"m", b + 2, .int 4 true 4, .int mw⟩]⟩]

/-- The activation at entry. -/
abbrev pA (b : BlockId) : Act :=
  bindFrom (Act.start uNautil (fd uNautil "shortprune") (fb uNautil "shortprune")) ["set1", "set2", "m"] b

/-- The local's scope. -/
abbrev iS (c : BlockId) (vi : SV) : Scope := ⟨c, 1, [⟨"i", c, .int 4 true 4, vi⟩]⟩

set_option maxHeartbeats 4000000 in
/-- **`shortprune`'s body on `Reach`** (nautil.c:593-598): `set1` the words
`a` at `b1` representing `s1`, `set2` the words `bw` at `b2 + o2`
representing `s2`; at the end `set1` represents `s1 ∩ s2`, the memory
changed only in `b1`. -/
theorem shortpruneBody {L : Linked} {E : EnvSpec} (hT : L.target = Target.x86_64_linux)
    {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : VCG.IKeep I K)
    {n mw o2 : Nat} {b1 b2 : BlockId} {a bw : List (BitVec 64)} {s1 s2 : VSet n}
    (m M : Mem) (log : List Event) (stk : List Frame) (hK : ∀ b, K b → b < m.next)
    (hF : Fr L m (pA m.next) (pS m.next b1 b2 o2 mw) M)
    (hC1 : CellsAt m b1 0 8 false (wc a)) (hC2 : CellsAt m b2 o2 8 false (wc bw))
    (hr1 : Rep n a s1) (hr2 : Rep n bw s2) (hmwE : mw = TrackerTheorems.Graphs.words n) (hmw : mw < 2 ^ 31)
    {sz : Nat} (hW : Writable m b1 sz) (hsz : 8 * mw ≤ sz)
    (hb1 : b1 < m.next) (hb2 : b2 < m.next) (h12 : b2 ≠ b1) (hnK : ¬ K b1) (hfr : Mem.Fresh m)
    (hk : ∀ (a' : Act) M', a'.fn = fd uNautil "shortprune" → a'.unit = uNautil → Spec.ChangesOnly m M' [b1] →
      Spec.SetAt M' n b1 0 (s1.inter s2) →
      MemOK M' → I (.stmt .null .stop a' stk M', log) → Reach (openLTS L E) I W Q (.stmt .null .stop a' stk M', log))
    (p : Nat → SrcPos)
    (hI : I (.stmt (spB.body p) (.endBlock (List.range' m.next 3) .stop) (pA m.next) stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (spB.body p) (.endBlock (List.range' m.next 3) .stop) (pA m.next) stk M, log) := by
  have hla : a.length = mw := by rw [hr1.1, hmwE]
  have hlb : bw.length = mw := by rw [hr2.1, hmwE]
  c_vcg
  c_loop (fun (c : List (BitVec 64) × Nat) A' M' => A' = bindFrom (pA m.next) ["i"] M.next ∧
      ∃ m₀, Fr L m₀ A' (iS M.next (.int c.2) :: pS m.next b1 b2 o2 mw) M' ∧ (∀ b, K b → b < m₀.next) ∧
        Spec.ChangesOnly m m₀ [b1] ∧ CellsAt m₀ b1 0 8 false (wc c.1) ∧ Writable m₀ b1 sz ∧ AndInv a bw c.1 c.2)
    (fun c => mw - c.2) (a, 0)
  case start => exact ⟨rfl, m, ‹_›, hK, Spec.ChangesOnly.refl hfr _, hC1, hW, AndInv.start a bw⟩
  case pass =>
    rintro ⟨cur, i⟩ A' M' ⟨rfl, m₀, hF₀, hK₀, hc₀, hC₀, hW₀, hA⟩ hI₀ ih
    simp only at hF₀ hA hC₀
    have hb₀ : b1 < m₀.next := Nat.lt_of_lt_of_le hb1 hc₀.blocks.1
    have hlc : cur.length = mw := by rw [hA.length, hla]
    have hIA := ((hC2.changesOnly (sco_vcg hc₀) hb2 (by simpa using h12)).chain hF₀.base.chain
      (Nat.lt_of_lt_of_le hb2 hc₀.blocks.1)).intsAt
      (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hb2 hc₀.blocks.1) hF₀.base.chain.next_le)
    simp only [wc, List.length_map] at hIA
    c_enter
    · obtain ⟨blk, hblk, hal, hobj, hsz₀, -⟩ := (hC₀.of_blocks (hF₀.base.chain.blocks_lt hb₀)).1
      simp only [wc, List.length_map] at hsz₀
      unfold spB.L597_2
      refine and_step hIK hT hF₀ hC₀ hW₀ (by omega) (Nat.dvd_zero 8) (j := i) (y := wd bw i) (by omega) hb₀ hnK hK₀
        ?asL (by c_side) (by c_side) rfl (by c_side) ?asR rfl ⟨rfl, rfl⟩ ‹_› ?asK
      case asL =>
        refine locVal_derefV ((ptrVal_ptrAdd (k := (i : Int)) (by c_val) (by c_val) hblk hal hobj
          (by omega) (by omega) (by omega)).trans ?_)
        congr 2; omega
      case asR =>
        refine (pv_ptrIdx (f := fun j => (wc bw).getD j 0) (k := i) (by c_val) hIA (by c_val) (by omega) (by c_side)
          (by c_side) (by c_side)).trans ?_
        simp only [wc_getD]; rfl
      case asK =>
        intro bs M₄ hF₄ hK₄ hC₄ hI₄
        c_vcg
        obtain ⟨hA', hμ⟩ := hA.step (by omega)
        exact ih (cur.set i (wd cur i &&& wd bw i), i + 1) _ _ ⟨rfl, _,
          by rw [show ((i + 1 : Nat) : Int) = (i : Int) + 1 by omega]; assumption, hK₄,
          sco_setMem hc₀ (by simp) _ _, hC₄, hW₀.setMem _ _, hA'⟩ (by rw [hla] at hμ; omega) ‹_›
    · obtain ⟨hkp, hok⟩ := FrB.ret ‹FrB _ _ _ _ _ _› (k := .stop) rfl
      refine hk _ _ rfl rfl (sco_keeps hc₀ hkp) ⟨cur, ?_, hA.exit_rep hr1 hr2 (by omega)⟩ hok ‹_›
      exact (show CellsAt _ b1 0 8 false (wc cur) from hC₀.of_blocks (hkp.old b1 hb₀))

/-- info: 'LvccNautyProofs.C.Shortprune.shortpruneBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shortpruneBody

end LvccNautyProofs.C.Shortprune

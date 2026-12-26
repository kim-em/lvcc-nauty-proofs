/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import TrackerTheorems.VCG.ReachIncAsg
import TrackerTheorems.VCG.ReachIncIdx
import TrackerTheorems.VCG.FrameStore

/-!
# `O[x++] = R;` on the frame

`reach_vcg_asgIncLt`: the frame rule for `*(O + I) = R;`, `I` a `++`/`--`
of an integer slot `x` and `O` a pointer into a block below the frame's
entry memory's `next` (a caller's array, nautil.c:627's `lab[i++] = prev`),
`R` a pure integer. It is lvcc's `reach_asgIncStmt` (`ReachIncAsg`, on
`IAS.OK`) with the frame carried by `FrB.store` (the slot) and
`FrB.setMemS_lt` (the cell, `StoreOK.ints`), in the shape of lvcc's
`reach_vcg_whileIdx`: no unshared block is needed.
-/

namespace LvccNautyProofs.C.IncAsgStep
open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {kk : Cont} {stk : List Frame}

/-- **`*(O + I) = R;`** for `I` a `++`/`--` of an integer slot `x` of value
`z`, `O` of value `bo + off`, the element `k = I`'s value an `ne`-byte
integer slot of the block `bo` below `m₀.next`, not protected, and `R` pure
of value `v`, the reads of `O` and `R` avoiding `x`'s block: the frame from
the memory with the element written (`v`'s bytes), `x` updated. -/
theorem reach_vcg_asgIncLt (hIK : IKeep I K) (hF : FrB heap L m₀ A Sc M) {x : String} {s : Slot}
    (hl : look Sc x = some s) {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {z : Int}
    (hv : s.v = .int z) {t : QualType} {l : SrcPos} (hlo : LayOK L A t (.int n sg al)) {kl : IntKind}
    (hkl : t.ty = .int kl) {pre inc : Bool} {kd : ArithKind} {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool}
    {w : Nat} {r : Int} (hct : ct.ty = .int kc) (hkd : arithIntOf kd = some (sg', w))
    (har : intArith (if inc then .add else .sub) sg' w (convInt L.target kc z) 1 = some r)
    {O : Ast.Expr} {bo : BlockId} {off : Nat} (hO : ptrVal ⟨L, A⟩ M O = some (.blk bo off .whole))
    (hagO : ∀ e₀, Sub e₀ O → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀)
    (havO : LoadsAvoid ⟨L, A⟩ M s.b O) (hne : bo ≠ s.b) {ne : Nat} {sge : Bool} {k : Nat}
    (hk : incVal L.target pre kl z r = k) {blk : Block} (hb : M.blocks bo = some blk) (hal : blk.alive = true)
    (hobj : blk.isObject = true) (hsz : off + ne * k ≤ blk.size) (hsl : SlotAt M bo (off + ne * k) ne ne)
    {tyI : QualType} {catI : ValueCat} {locI : SrcPos} {tP : QualType} {catP : ValueCat} {locP : SrcPos}
    {sb : Bool} {tL : QualType} {lL : SrcPos} (hity : intTy tL = true)
    (hacc : accessOf L.target (L.enums A.unit) tL = some (.int ne sge, ne))
    (hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd O (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l)
      kd ct fe) tyI catI locI) ne false) tP catP locP) sb) tL .lvalue lL) = true)
    {R : Ast.Expr} {v : Int} (hR : pureVal ⟨L, A⟩ M R = some v)
    (hag : ∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M s.b R) {v' : Int} (hw : wrapInt sg n (convInt L.target kl r) = v')
    (hbo : bo < m₀.next) (hKo : ¬ K bo) (hK : ∀ b, K b → b < m₀.next) {ty : QualType} {cat : ValueCat}
    {loc : SrcPos}
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.deref (.mk (.ptrAdd O (.mk (.incDec pre inc
      (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP) sb) tL .lvalue lL) R)
      ty cat loc)) kk A stk M, log))
    (h : ∀ M', FrB heap L (VerifiedCC.Logic.setMem m₀ bo (off + ne * k) ((bytesOfInt ne v).map AByte.int)) A
        (upd Sc x (.int v')) M' →
      (∀ b, K b → b < (VerifiedCC.Logic.setMem m₀ bo (off + ne * k) ((bytesOfInt ne v).map AByte.int)).next) →
      I (.stmt .null kk A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null kk A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign (.mk (.deref (.mk (.ptrAdd O (.mk (.incDec pre inc
      (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP) sb) tL .lvalue lL) R)
      ty cat loc)) kk A stk M, log) := by
  have hnk := hF.notK hK hl
  have hF' := hw ▸ hF.store hl hlay (convInt L.target kl r)
  have hF'' := hF'.setMemS_lt hbo (StoreOK.ints (xs := bytesOfInt ne v)) (off + ne * k)
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  let S : IAS :=
    { O := O, R := R, lv := .mk (.var (.local s.x)) t .lvalue l, pre := pre, inc := inc, k := kd, ct := ct,
      fe := fe, tyI := tyI, catI := catI, locI := locI, sz := ne, sub := false, tP := tP, catP := catP,
      locP := locP, sb := sb, tL := tL, lL := lL, ty := ty, cat := cat, loc := loc, bx := s.b, n := n, s := sg,
      al := al, x := z, r := r, kl := kl, bo := bo, o0 := off, off := off + ne * k, c := .int ne sge, alA := ne,
      w := .int v, bs := (bytesOfInt ne v).map AByte.int }
  have hS : S.OK L A M :=
    { inc := ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩
      ptr := hO
      add := by
        show addPtr M _ ((if false then -incVal L.target pre kl z r else incVal L.target pre kl z r) * ne) = _
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hk, show ((k : Int) * (ne : Int)) = ((ne * k : Nat) : Int) by
          push_cast; rw [Int.mul_comm]]
        exact addPtr_of_le (off := off) hb hal hobj hsz
      ne := hne
      vol := hvol
      acc := hacc
      slot := by simpa [Chunk.size] using hsl
      enc := encode_int ne sge v
      val := .inl ⟨ne, sge, v, rfl, rfl, hity, hR⟩
      agO := hagO
      agR := hag
      avO := havO
      avR := hav }
  exact reach_asgIncStmt (S := S) hIK hS hnk hKo hI (h _ hF'' (by simpa using hK))

end

/-- info: 'LvccNautyProofs.C.IncAsgStep.reach_vcg_asgIncLt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_vcg_asgIncLt

end LvccNautyProofs.C.IncAsgStep

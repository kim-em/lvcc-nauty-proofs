/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.TargetcellBody
import LvccNautyProofs.C.BreakoutBody
import LvccNautyProofs.C.CallFrameSteps
import LvccNautyProofs.C.LeafSpecs

/-!
# nautil.c's `maketargetcell` meets its specification

`maketargetcellASpec_blk` (nautil.c:565-582; its Post adds `r = .void`, which a caller's
`reach_vcg_callGStmt` asks): the entry by `reach_vcg_entryH`.
Then `i = targetcell(…)` is a heap-mode call through the function-pointer
parameter (`reach_vcg_asgCallGStmt`, `FrB.fnPtrVal`, `FrB.keepOn_overlay`). The
scan for the cell's end (`j`) and `*tcellsize = j - i + 1` (`storeDeref_mt`)
follow, then `EMPTYSET(tcell, m)` (`empty_mt`), the `ADDELEMENT` loop over the
cell (`addel_stepK`), and `*cellpos = i`. The callee's new scratch blocks are
carried to the return by `TnKept` (the theorem's documentation).
-/

namespace LvccNautyProofs.Spec
open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs Hex.GraphIso.Nauty TrackerTheorems.NautyCanonIO
open LvccNautyProofs.C.CallFrameSteps LvccNautyProofs.C.Fmptn
open VerifiedCC.Logic.VCG.Examples (sMem bitN wBit ints_in al_in wrapS4_nat)

c_body mtB := (fb uNautil "maketargetcell").body
theorem mt_names : VCG.paramNames (fb uNautil "maketargetcell") =
    ["g", "lab", "ptn", "level", "tcell", "tcellsize", "cellpos", "tc_level", "digraph", "hint", "targetcell", "m", "n"] := by rfl
theorem mt_size : (fb uNautil "maketargetcell").params.size = 13 := by decide

abbrev mtP (b bg bl bpt : BlockId) (level : Nat) (bt bsz bpos : BlockId) (hint : Int) (btc : BlockId) (n : Nat) :
    Scope :=
  ⟨b, 13, [⟨"g", b, .ptr, .ptr (.blk bg 0 .whole)⟩, ⟨"lab", b + 1, .ptr, .ptr (.blk bl 0 .whole)⟩,
    ⟨"ptn", b + 2, .ptr, .ptr (.blk bpt 0 .whole)⟩, ⟨"level", b + 3, .int 4 true 4, .int level⟩,
    ⟨"tcell", b + 4, .ptr, .ptr (.blk bt 0 .whole)⟩, ⟨"tcellsize", b + 5, .ptr, .ptr (.blk bsz 0 .whole)⟩,
    ⟨"cellpos", b + 6, .ptr, .ptr (.blk bpos 0 .whole)⟩, ⟨"tc_level", b + 7, .int 4 true 4, .int 100⟩,
    ⟨"digraph", b + 8, .int 4 true 4, .int 0⟩, ⟨"hint", b + 9, .int 4 true 4, .int hint⟩,
    ⟨"targetcell", b + 10, .ptr, .ptr (.blk btc 0 .whole)⟩, ⟨"m", b + 11, .int 4 true 4, .int (mw n)⟩,
    ⟨"n", b + 12, .int 4 true 4, .int n⟩]⟩

abbrev mtL (c : BlockId) (vi vj vk : VerifiedCC.Logic.VCG.SV) : Scope :=
  ⟨c, 3, [⟨"i", c, .int 4 true 4, vi⟩, ⟨"j", c + 1, .int 4 true 4, vj⟩, ⟨"k", c + 2, .int 4 true 4, vk⟩]⟩

abbrev mtA (b c : BlockId) : Act :=
  bindFrom (bindFrom (Act.start uNautil (fd uNautil "maketargetcell") (fb uNautil "maketargetcell"))
    ["g", "lab", "ptn", "level", "tcell", "tcellsize", "cellpos", "tc_level", "digraph", "hint", "targetcell", "m", "n"]
    b) ["i", "j", "k"] c

abbrev mtE (b c e : BlockId) : Act := bindFrom (mtA b c) ["es_"] e

/-- `*p = rhs;` for `p` a pointer to the 4-byte `int` cell at offset 0 of `bo`. -/
theorem storeDeref_mt {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
    (hIK : VCG.IKeep I K) {log : List Event} {stk : List Frame} {heap : Bool}
    {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k' : Cont} {bo : BlockId}
    (hF : FrB heap L m₀ A S M) (hL : VerifiedCC.Logic.VCG.LiveAt m₀ bo 4 4) (hW : VerifiedCC.Logic.VCG.Writable m₀ bo 4)
    (hb : bo < m₀.next) (hnK : ¬ K bo) (hK : ∀ b, K b → b < m₀.next)
    {P rhs : Ast.Expr} {sb : Bool} {t : QualType} {l : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {v : Int}
    (hP : VerifiedCC.Logic.ptrVal ⟨L, A⟩ M P = some (.blk bo 0 .whole))
    (hvol : volFree ⟨L, A⟩ (.mk (.deref P sb) t .lvalue l) = true)
    (hity : intTy t = true) (hacc : accessOf L.target (L.enums A.unit) t = some (.int 4 true, 4))
    (hrhs : VerifiedCC.Logic.pureVal ⟨L, A⟩ M rhs = some v)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.deref P sb) t .lvalue l) rhs) ty cat loc)) k' A stk M, log))
    (h : ∀ M', FrB heap L (VerifiedCC.Logic.setMem m₀ bo 0 ((bytesOfInt 4 v).map AByte.int)) A S M' →
      KeptOut [bo] M M' → M'.next = M.next →
      (∀ b, K b → b < (VerifiedCC.Logic.setMem m₀ bo 0 ((bytesOfInt 4 v).map AByte.int)).next) →
      IntAt (VerifiedCC.Logic.setMem m₀ bo 0 ((bytesOfInt 4 v).map AByte.int)) bo 0 (wrapInt true 4 v) →
      I (.stmt .null k' A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k' A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.deref P sb) t .lvalue l) rhs) ty cat loc)) k' A stk M, log) := by
  have he := hF.base.chain.blocks_lt hb
  have hs : SlotAt M bo 0 4 4 :=
    slotAt_of_live (by decide) (hL.of_blocks he) (hW.of_blocks he) (by omega) (Nat.dvd_zero 4)
  refine reach_assignLStmt hIK (asgL_int (locVal_derefV hP) hvol hity hacc hs hrhs) hnK hI ?_
  intro hI'
  refine h _ (hF.setMemS_lt hb StoreOK.ints 0) (keptOut_setMem _ _ _ _) setMem_next (by simpa using hK) ?_ hI'
  exact CellsAt.cons (cs := []) (o := 0) (by decide) (CellsAt.nil (by simpa using hL)) (by simpa using hW)
    (Nat.dvd_zero 4) v

set_option maxHeartbeats 4000000 in
/-- `EMPTYSET(tcell, m)`'s loop (nautil.c:578), as `Breakout.empty_act` at `FrB true`. -/
theorem empty_mt {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
    (hIK : VCG.IKeep I K) {log : List Event} {stk : List Frame} (hT : L.target = Target.x86_64_linux)
    {m m₀ M : Mem} {k : Cont} {mn Mi Me : BlockId} {bg bl bpt bt bsz bpos btc : BlockId} {level n sz : Nat}
    {hint : Int} {vi vj vk : VerifiedCC.Logic.VCG.SV} {bs : List BlockId} (p : Nat → SrcPos)
    (hF : FrB true L m₀ (mtE mn Mi Me)
      (eS "es_" Me (.blk bt (8 * TrackerTheorems.Graphs.words n) .whole) :: mtL Mi vi vj vk ::
        [mtP mn bg bl bpt level bt bsz bpos hint btc n]) M)
    (hK : ∀ b, K b → b < m₀.next) (hc : ChangesOnly m m₀ bs) (hbs : bt ∈ bs) (hba : bt < m.next) (hnK : ¬ K bt)
    (hL : VerifiedCC.Logic.VCG.LiveAt m₀ bt sz 8) (hW : VerifiedCC.Logic.VCG.Writable m₀ bt sz)
    (hsz : 8 * TrackerTheorems.Graphs.words n ≤ sz)
    {P : Mem → Prop} (hP : P M) (hPo : ∀ M M', P M → Observed M M' → P M')
    (hPk : ∀ M M' (X : List BlockId), P M → KeptOut X M M' → (∀ x ∈ X, x = Me ∨ x = bt) → M'.next = M.next → P M')
    (hI : I (.stmt (mtB.L578_3 p) k (mtE mn Mi Me) stk M, log))
    (hk : ∀ m₁ M₁, FrB true L m₁ (mtE mn Mi Me)
        (eS "es_" Me (.blk bt 0 .whole) :: mtL Mi vi vj vk :: [mtP mn bg bl bpt level bt bsz bpos hint btc n]) M₁ →
      (∀ b, K b → b < m₁.next) → ChangesOnly m m₁ bs →
      VerifiedCC.Logic.VCG.CellsAt m₁ bt 0 8 false (List.replicate (TrackerTheorems.Graphs.words n) 0) →
      VerifiedCC.Logic.VCG.LiveAt m₁ bt sz 8 → VerifiedCC.Logic.VCG.Writable m₁ bt sz →
      (∀ b, b ≠ bt → m₁.blocks b = m₀.blocks b) → P M₁ →
      I (.stmt .null k (mtE mn Mi Me) stk M₁, log) →
      Reach (openLTS L E) I W Q (.stmt .null k (mtE mn Mi Me) stk M₁, log)) :
    Reach (openLTS L E) I W Q (.stmt (mtB.L578_3 p) k (mtE mn Mi Me) stk M, log) := by
  have hb0 : bt < m₀.next := Nat.lt_of_lt_of_le hba (hc.blocks.1)
  c_loop (fun (e : Nat) A₁ M₁ => A₁ = mtE mn Mi Me ∧
      ∃ m₂, FrB true L m₂ (mtE mn Mi Me)
        (eS "es_" Me (.blk bt (8 * e) .whole) :: mtL Mi vi vj vk :: [mtP mn bg bl bpt level bt bsz bpos hint btc n]) M₁ ∧
        (∀ b, K b → b < m₂.next) ∧ ChangesOnly m m₂ bs ∧
        VerifiedCC.Logic.VCG.CellsAt m₂ bt (8 * e) 8 false (List.replicate (TrackerTheorems.Graphs.words n - e) 0) ∧
        VerifiedCC.Logic.VCG.LiveAt m₂ bt sz 8 ∧ VerifiedCC.Logic.VCG.Writable m₂ bt sz ∧ e ≤ TrackerTheorems.Graphs.words n ∧
        (∀ b, b ≠ bt → m₂.blocks b = m₀.blocks b) ∧ P M₁) (fun e => e) (TrackerTheorems.Graphs.words n)
  case start =>
    exact ⟨rfl, m₀, hF, hK, hc, by simpa using VerifiedCC.Logic.VCG.CellsAt.nil (hL.mono (by omega) (Nat.dvd_refl 8)), hL, hW,
      Nat.le_refl _, fun _ _ => rfl, hP⟩
  case pass =>
    clear hF hK hL hW hb0 hP
    rintro e A₁ M₁ ⟨rfl, m₂, hF₁, hK₁, hc, hC, hL, hW, hle, hbk, hP₁⟩ hI ih
    have hb2' : bt < m₂.next := Nat.lt_of_lt_of_le hba hc.blocks.1
    have he₁ := hF₁.base.chain.blocks_lt hb2'
    have hL₁ : VerifiedCC.Logic.VCG.LiveAt M₁ bt sz 8 := hL.of_blocks he₁
    have hlo : M₁.isLiveObject bt := by
      obtain ⟨blk, h1, h2, h3, -⟩ := hL₁; exact ⟨blk, h1, h2, h3⟩
    have t1 : VerifiedCC.Logic.ptrVal ⟨L, mtE mn Mi Me⟩ M₁ (.mk (.conv .lvalue (.mk (.var (.local "es_")) mtB.ty6
        .lvalue (p 62)) false false []) mtB.ty6 .rvalue (p 63)) = some (.blk bt (8 * e) .whole) := by c_val
    have t2 : VerifiedCC.Logic.ptrVal ⟨L, mtE mn Mi Me⟩ M₁ (.mk (.conv .cast (.mk (.conv .lvalue (.mk (.var (.local "tcell"))
        mtB.ty7 .lvalue (p 64)) false false []) mtB.ty7 .rvalue (p 65)) true false []) mtB.ty6 .rvalue (p 66)) =
        some (.blk bt 0 .whole) := by c_val
    unfold mtB.L578_3 at hI ⊢
    apply reach_forC hIK (cv_ptrRel (.inr (.inl rfl)) t1 t2 hlo) hI ?ht ?hf
    case ht =>
      intro M₂ ho hx hI₂
      obtain ⟨h, hF₂⟩ := hF₁.observed ho
      have hP₂ := hPo _ _ hP₁ ho
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by
        have : e ≠ 0 := fun h0 => by subst h0; simp [cmpNum] at hx
        omega⟩
      have hc' := sco_addCons hc h
      have he₂ := hF₂.base.chain.blocks_lt (show bt < (addCons m₂ h).next from hb2')
      have hW₂ : VerifiedCC.Logic.VCG.Writable M₂ bt sz := (hW.of_blocks (M := addCons m₂ h) rfl).of_blocks he₂
      have hL₂ : VerifiedCC.Logic.VCG.LiveAt M₂ bt sz 8 := (hL.of_blocks (M := addCons m₂ h) rfl).of_blocks he₂
      obtain ⟨blk, hblk, hal', hobj, hsz', -⟩ := id hL₂
      have hge := FrB.slot_ge hF₂ (s := ⟨"es_", Me, .ptr, .ptr (.blk bt (8 * (e' + 1)) .whole)⟩)
        (by simp [flat])
      have hlo0 : LayOK L (mtE mn Mi Me) mtB.ty6 .ptr := by c_side
      unfold mtB.L578_2
      refine reach_asgPIncStmt (S := ⟨_, _, true, false, 8, _, _, _, false, _, _, _, _, _, Me, 8,
          .blk bt (8 * (e' + 1)) .whole, .blk bt (8 * e') .whole, bt, 8 * e', .int 8 false, 8,
          .int 0, (bytesOfInt 8 0).map AByte.int⟩) hIK ?ok
        (hF₂.notK (x := "es_") (s := ⟨"es_", Me, .ptr, .ptr (.blk bt (8 * (e' + 1)) .whole)⟩)
          (fun b hb => by simpa using hK₁ b hb) rfl) hnK hI₂ ?cont
      case ok =>
        exact ⟨Fr.pinc hF₂ (x := "es_") (s := ⟨"es_", Me, .ptr, .ptr (.blk bt (8 * (e' + 1)) .whole)⟩)
            (l := p 68) (q := .blk bt (8 * (e' + 1)) .whole) rfl rfl rfl hlo0 rfl
            (by rw [show 8 * (e' + 1) = 8 * e' + 8 by omega]; exact addPtr_dec hblk hal' hobj (by omega)),
          rfl, Nat.ne_of_lt (Nat.lt_of_lt_of_le hb2' hge), by c_side, by c_side,
          slotAt_of_live (by decide) hL₂ hW₂ (by show 8 * e' + 8 ≤ sz; omega) (Nat.dvd_mul_right 8 e'), rfl,
          .inl ⟨8, false, 0, rfl, rfl, rfl, by c_val⟩,
          allSub_conv (by simp [ValsAgree, VerifiedCC.Logic.pureVal, VerifiedCC.Logic.ptrVal, locVal])
            (allSub_const va_const),
          loadsAvoid_of (allSub_conv (fun _ _ _ _ _ _ _ h => by cases h)
            (allSub_const (fun _ _ _ _ _ _ _ h => by cases h)))⟩
      case cont =>
        intro hI₃
        have hF₃ := (hF₂.storePtr (x := "es_") (s := ⟨"es_", Me, .ptr, .ptr (.blk bt (8 * (e' + 1)) .whole)⟩) rfl rfl
          (.blk bt (8 * e') .whole)).setMemS_lt (b := bt) hb2' StoreOK.ints (8 * e') (bs := (bytesOfInt 8 0).map AByte.int)
        have hko : KeptOut [Me, bt] M₂ (setMem (storePtrMem M₂ Me 0 (.blk bt (8 * e') .whole)) bt (8 * e')
            ((bytesOfInt 8 0).map AByte.int)) :=
          (keptOut_setMem _ _ _ _).trans (keptOut_setMem _ _ _ _) (by simp [storePtrMem])
        have hP₃ := hPk _ _ _ hP₂ hko (by simp) (by simp [storePtrMem])
        dsimp only at hI₃ hP₃ ⊢
        generalize setMem (setMem M₂ Me 0 (ptrFrags (.blk bt (8 * e') .whole))) bt (8 * e')
          ((bytesOfInt 8 0).map AByte.int) = M₃ at hF₃ hI₃ hP₃ ⊢
        c_vcg
        have hC1 : VerifiedCC.Logic.VCG.CellsAt (addCons m₂ h) bt (8 * e' + 8) 8 false
            (List.replicate (TrackerTheorems.Graphs.words n - (e' + 1)) 0) := by
          rw [show 8 * e' + 8 = 8 * (e' + 1) by omega]; exact hC.of_blocks (M := addCons m₂ h) rfl
        have hC' : VerifiedCC.Logic.VCG.CellsAt (setMem (addCons m₂ h) bt (8 * e') ((bytesOfInt 8 0).map AByte.int)) bt
            (8 * e') 8 false (List.replicate (TrackerTheorems.Graphs.words n - e') 0) := by
          have h0 := CellsAt.cons (cs := List.replicate (TrackerTheorems.Graphs.words n - (e' + 1)) 0)
            (o := 8 * e') (sg := false)
            (by decide) hC1 ((hW.of_blocks (M := addCons m₂ h) rfl).mono (by simp; omega))
            (Nat.dvd_mul_right 8 e') 0
          rw [show TrackerTheorems.Graphs.words n - e' = (TrackerTheorems.Graphs.words n - (e' + 1)) + 1 by omega,
            List.replicate_succ]
          rw [show wrapInt false 8 0 = 0 by decide] at h0
          exact h0
        exact ih e' _ _ ⟨rfl, _, hF₃, fun b hb => by simpa using hK₁ b hb, sco_setMem hc' hbs _ _, hC',
          (hL.of_blocks (M := addCons m₂ h) rfl).setMem, (hW.of_blocks (M := addCons m₂ h) rfl).setMem _ _,
          by omega, fun b hb => by rw [setMem_blocks_ne hb]; exact hbk b hb, hP₃⟩ (by omega) ‹_›
    case hf =>
      intro M₂ ho hx hI₂
      obtain ⟨h, hF₂⟩ := hF₁.observed ho
      have hP₂ := hPo _ _ hP₁ ho
      have he0 : e = 0 := by
        rcases Nat.eq_zero_or_pos e with h0 | h0
        · exact h0
        · exfalso; simp [cmpNum] at hx; omega
      subst he0
      exact hk _ _ (by simpa using hF₂) (fun b hb => by simpa using hK₁ b hb) (sco_addCons hc h)
        (by simpa using hC.of_blocks (M := addCons m₂ h) rfl)
        (hL.of_blocks (M := addCons m₂ h) rfl) (hW.of_blocks (M := addCons m₂ h) rfl) (fun b hb => hbk b hb) hP₂ hI₂

/-- The fact threaded from a call's return to a function's: the blocks of
the scratch state `d'` are as in the callee's return memory `Mc`, below
`M.next`, with `Mc`'s ambiguity choices. -/
def TnKept {L : Linked} (S : NautyLink L) (n : Nat) (d' : Dyns) (Mc M : Mem) : Prop :=
  (∀ b ∈ dynBlocks S n d', M.blocks b = Mc.blocks b ∧ b < M.next) ∧
    M.ambChoice = Mc.ambChoice ∧ M.ambRep = Mc.ambRep

namespace TnKept
variable {L : Linked} {S : NautyLink L} {n : Nat} {d' : Dyns} {Mc M M' : Mem}

theorem keptOut (h : TnKept S n d' Mc M) {X : List BlockId} (hk : KeptOut X M M')
    (hX : ∀ b ∈ dynBlocks S n d', b < M.next → b ∉ X)
    (hnx : ∀ b ∈ dynBlocks S n d', M'.blocks b = Mc.blocks b → b < M.next → b < M'.next) : TnKept S n d' Mc M' :=
  ⟨fun b hb =>
    have e := (hk.blocks b (h.1 b hb).2 (hX b hb (h.1 b hb).2)).trans (h.1 b hb).1
    ⟨e, hnx b hb e (h.1 b hb).2⟩, hk.ambChoice.trans h.2.1, hk.ambRep.trans h.2.2⟩

theorem observed (h : TnKept S n d' Mc M) (ho : Observed M M') : TnKept S n d' Mc M' := by
  obtain ⟨cs, rfl, -⟩ := ho; exact h

/-- `b < M'.next` for a memory `M'` with no block at or above its `next`. -/
theorem lt_of_fresh {Nb : Nat} (hcl : ∀ b ∈ dynBlocks S n d', b < Nb ∨ (Mc.blocks b).isSome)
    (hf : Mem.Fresh M') (hle : Nb ≤ M'.next) :
    ∀ b ∈ dynBlocks S n d', M'.blocks b = Mc.blocks b → b < M.next → b < M'.next := by
  intro b hb e _
  rcases hcl b hb with h | h
  · exact Nat.lt_of_lt_of_le h hle
  · refine Nat.lt_of_not_le fun h' => ?_
    rw [← e, hf _ h'] at h; cases h

end TnKept

/-- A scratch block of the next state `d'` at or above `N` is allocated in `Mc`. -/
theorem dynBlocks_fresh_some {L : Linked} {S : NautyLink L} {n : Nat} {d d' : Dyns} {Mc : Mem} {N : Nat}
    (hD : DynsAt S Mc n d') (hlt : ∀ b ∈ dynBlocks S n d, b < N) :
    ∀ b ∈ dynBlocks S n d', N ≤ b → (Mc.blocks b).isSome := by
  intro x hx hN
  have hs : x ∈ dynBlocks S n d → False := fun hy => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hlt x hy) hN)
  have hopt : ∀ (o : Option (BlockId × Nat)) (bp bsz : BlockId) (w : Nat), DynAt Mc bp bsz w o →
      x ∈ (o.map (·.1)).toList → (Mc.blocks x).isSome := by
    intro o bp bsz w hd h
    cases o with
    | none => simp at h
    | some p =>
      obtain ⟨b, cap⟩ := p
      simp only [Option.map_some, Option.toList_some, List.mem_singleton] at h
      subst h
      obtain ⟨-, -, -, ⟨blk, hb, -⟩, -⟩ := hd
      simp [hb]
  have hD := fun e he => (hD.1 e he).1
  have h0 := hD _ (by simp [dynTable] : (1, "workperm", "workperm_sz", 4, n, d'.nuWorkperm) ∈ dynTable n d')
  have h1 := hD _ (by simp [dynTable] : (2, "workperm", "workperm_sz", 4, n, d'.ngWorkperm) ∈ dynTable n d')
  have h2 := hD _ (by simp [dynTable] :
    (2, "workset", "workset_sz", 8, TrackerTheorems.Graphs.words n, d'.ngWorkset) ∈ dynTable n d')
  have h3 := hD _ (by simp [dynTable] : (2, "bucket", "bucket_sz", 4, n + 2, d'.ngBucket) ∈ dynTable n d')
  simp only [dynBlocks, dynTable, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
    List.cons_append, List.mem_cons, List.nil_append] at hx hs
  rcases hx with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first
    | exact (hs (by simp only [h, true_or, or_true])).elim
    | exact hopt _ _ _ _ h0 h
    | exact hopt _ _ _ _ h1 h
    | exact hopt _ _ _ _ h2 h
    | exact hopt _ _ _ _ h3 h


set_option hygiene false in
/-- `b ∉ X` for a block `b` of `d'` and the blocks `X` a step writes or frees. -/
local macro "tn_x" : tactic => `(tactic| (
  intro b hb hlt hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.mem_range'_1, ↓reduceIte] at hm
  all_goals (
    have hc := hclx b hb
    have hf := And.intro hbd2 (And.intro hbd3 (And.intro hbtl (And.intro hbszl (And.intro hbposl hnx))))
    try unfold BlockId at hc
    try unfold BlockId at hm
    try unfold BlockId at hlt
    try unfold BlockId at hf
    first
      | (have he := hMe b hb
         try unfold BlockId at he
         (try split at hm) <;> (try dsimp only at hm) <;> omega)
      | ((try split at hm) <;> (try dsimp only at hm) <;> omega))))

/-- `TnKept.keptOut` at a frame's memory, its entry memory's `next` at least `Nb`. -/
theorem TnKept.step {L : Linked} {S : NautyLink L} {n : Nat} {d' : Dyns} {Mc M M' : Mem} {X : List BlockId}
    {Nb : Nat} (h : TnKept S n d' Mc M) (hk : KeptOut X M M') (hX : ∀ b ∈ dynBlocks S n d', b < M.next → b ∉ X)
    (hcl : ∀ b ∈ dynBlocks S n d', b < Nb ∨ (Mc.blocks b).isSome) {heap : Bool} {L' : Linked} {m₀ : Mem} {A : Act}
    {Sc : List Scope} (hF : FrB heap L' m₀ A Sc M') (hle : Nb ≤ m₀.next) : TnKept S n d' Mc M' :=
  h.keptOut hk hX (TnKept.lt_of_fresh hcl hF.base.ok.fresh (Nat.le_trans hle hF.base.chain.next_le))

set_option hygiene false in
/-- The threaded fact (`TnKept`) past the newest `KeptOut`, at the newest frame's memory. -/
local macro "tn_fold" : tactic => `(tactic| first
  | have hTn := TnKept.step ‹TnKept S n d' Mc _› ‹KeptOut _ _ _› (by tn_x) hcl' (by assumption) (by (try simp) <;> assumption)
  | have hTn := TnKept.step ‹TnKept S n d' Mc _› (ResetOf.keptOut ‹ResetOf _ _ _ _›) (by tn_x) hcl'
      (by assumption) (by (try simp) <;> assumption))

set_option maxHeartbeats 8000000 in
/-- **`maketargetcell` meets its specification** (`tc_level` 100, `digraph` 0),
on literal arguments, `targetcell`'s specification `hTc` a hypothesis (an
`ASpecD`, whose Post carries `FreshDyns`, v17 item 8; its Pre the scratch blocks
below `next`, `hDynLt`, item 7). The extra premises are the lead's
approved interim texts: the `FnBlock`s
of `targetcell` and `bestcell`, `hDynOut6` (its `bg` item (f), pending batch, for
`targetcell`'s Pre), `bl ∉ [bt, bsz]` (item 18, with
`[bt, bsz, bpos].Nodup`), `btc = S.blk uNaugraph "targetcell"` (item 16), and
`hnr`.

**The bridge from the callee's `d'` to the Post's `DynsAt`/`Writes` at `d'`.**
`Tn`, the callee's new scratch blocks, is the blocks of `dynBlocks S n d'` at or
above the call memory's `next` (`FreshDyns n d d' M_3.next`, so by
`dynBlocks_fresh` each other block of `d'` is one of `d`'s, below `m.next`). The
frame after the call (`overlay`) tracks only blocks below `m.next`, so the proof
threads, from the callee's return memory `Mc` to the return, the fact
`TnKept S n d' Mc M`:
`(∀ b ∈ dynBlocks S n d', M.blocks b = Mc.blocks b ∧ b < M.next) ∧
M.ambChoice = Mc.ambChoice ∧ M.ambRep = Mc.ambRep`.
On `Tn` this is `∀ b ∈ Tn, M.blocks b = Mc.blocks b`, with `b < M.next` so
each statement's `KeptOut` applies. It is kept by each test (`Observed`) and by
each step's `KeptOut X` (`c_vcg`'s, `ResetOf.keptOut`, and `KeptOut [b]` from
`keptOut_setMem` in `storeDeref_mt`, `empty_mt` and `addel_stepK`), where no
block of `d'` is in `X`. The old blocks are below `m.next` and are not
`tcell`, `tcellsize` or `cellpos`; the fresh ones are at or above
`M_3.next`, past every parameter and local, and below the `EMPTYSET` block
(`hMe`). At the return, `dynsAt_of_blocks` and `writes_of_blocks` take
`DynsAt S Mc n d'` and `Writes S Mc (dynBlocks S n d')` to the final memory. -/
theorem maketargetcellASpec_blk {L : Linked} (S : NautyLink L) {E : EnvSpec} {I W : State × List Event → Prop}
    (hI : IFits S I) (n inf : Nat) (ctx : Ctx n) (lab ptn : Array Nat) (level : Nat) (hint : Int)
    (bg bl bpt bt bsz bpos btc : BlockId) (d : Dyns)
    (hnr : ¬ L.NoreturnFn (fd uNaugraph "targetcell"))
    (hTc : ASpecD S E I W uNaugraph (fd uNaugraph "targetcell") (fb uNaugraph "targetcell") n d
      (fun args m => args = [pb bg, pb bl, pb bpt, iv level, iv 100, iv 0, iv hint, iv (mw n), iv n] ∧
        FnBlock m (S.blk uNaugraph "bestcell") uNaugraph "bestcell" ∧
        AllTables S m ∧ ArgsAre m args [pb bg, pb bl, pb bpt, iv level, iv 100, iv 0, iv hint, iv (mw n), iv n] ∧ n ≤ nMax ∧
        RowsAt m n bg 0 ctx.g ∧ NatsAt m bl 0 lab ∧ PtnAt m inf bpt 0 ptn ∧ level < inf ∧ inf ≤ n + 2 ∧ -1 ≤ hint ∧ hint < n ∧
        IsPerm n lab ∧ PtnClosed n ptn level ∧ (∃ i, i < n ∧ ptn[i]! > level) ∧
        ∀ b ∈ [bg, bl, bpt], b ∉ dynBlocks S n d)
      (fun d' _ m r M => r = iv (targetcell ctx lab ptn level 100 hint) ∧ ChangesOnly m M (dynBlocks S n d ++ []))) :
    ASpec S E I W uNautil (fd uNautil "maketargetcell") (fb uNautil "maketargetcell") n d
      (fun args m => args = [pb bg, pb bl, pb bpt, iv level, pb bt, pb bsz, pb bpos, iv 100, iv 0, iv hint, pb btc,
          iv (mw n), iv n] ∧
        FnBlock m (S.blk uNaugraph "targetcell") uNaugraph "targetcell" ∧
        FnBlock m (S.blk uNaugraph "bestcell") uNaugraph "bestcell" ∧
        (∀ b ∈ [bg, bl, bpt, bt, bsz, bpos], b ∉ dynBlocks S n d) ∧ bl ∉ [bt, bsz] ∧
        AllTables S m ∧ ArgsAre m args [pb bg, pb bl, pb bpt, iv level, pb bt, pb bsz, pb bpos, iv 100, iv 0, iv hint, pb btc,
        iv (mw n), iv n] ∧ n ≤ nMax ∧ RowsAt m n bg 0 ctx.g ∧ NatsAt m bl 0 lab ∧ PtnAt m inf bpt 0 ptn ∧
      level < inf ∧ inf ≤ n + 2 ∧ -1 ≤ hint ∧ hint < n ∧ IsPerm n lab ∧ PtnClosed n ptn level ∧
      (∃ i, i < n ∧ ptn[i]! > level) ∧ LiveAt m bt (8 * TrackerTheorems.Graphs.words n) 8 ∧
      LiveAt m bsz 4 4 ∧ LiveAt m bpos 4 4 ∧ btc = S.blk uNaugraph "targetcell" ∧ Writes S m [bt, bsz, bpos] ∧ [bt, bsz, bpos].Nodup)
    (fun _ m r M => let cp := targetcell ctx lab ptn level 100 hint
      IntAt M bpos 0 cp ∧ IntAt M bsz 0 (cellEnd ptn level cp + 1 - cp) ∧ SetAt M n bt 0 (cellSet lab ptn level cp) ∧
      ChangesOnly m M (dynBlocks S n d ++ [bt, bsz, bpos]) ∧ r = .void) := by
  obtain ⟨Kp, hIK, hKc, -⟩ := hI
  rintro log Q m stk args hstk hIe hok ⟨hAT, ⟨rfl, hfnT, hfnB, hDynOut6, hLabOut, -, -, hn, hRows, hLab, ⟨cp, hpC, hpa⟩,
    hlev, hinf, hh1, hh2, hPerm, hPC, hex, hLt, hLsz, hLpos, hbtc, hWr3, hnd⟩, hDA, hDR, hWr, hDynLt, hSLt⟩ hk
  have hDynOut : ∀ b ∈ [bl, bpt, bt, bsz, bpos], b ∉ dynBlocks S n d :=
    fun b hb => hDynOut6 b (List.mem_cons_of_mem _ hb)
  have hfr : Mem.Fresh m := hok.fresh
  unfold nMax at hn
  unfold VerifiedCC.Logic.VCG.entryState at hIe ⊢
  rw [mt_size, mt_names] at hIe ⊢
  refine reach_vcg_entryH
    (xs := ["g", "lab", "ptn", "level", "tcell", "tcellsize", "cellpos", "tc_level", "digraph", "hint", "targetcell", "m", "n"])
    (ls := [.ptr, .ptr, .ptr, .int 4 true 4, .ptr, .ptr, .ptr, .int 4 true 4, .int 4 true 4, .int 4 true 4, .ptr,
      .int 4 true 4, .int 4 true 4])
    hok rfl rfl (by decide) ?hp hIe (fun M' hAt hF hI' => ?_)
  case hp =>
    have hT : L.target = .x86_64_linux := S.target
    refine ParamsOK.consPtr ?p1 ?v1 (ParamsOK.consPtr ?p2 ?v2 (ParamsOK.consPtr ?p3 ?v3 (ParamsOK.consInt ?p4 ?x4 ?v4
      (ParamsOK.consPtr ?p5 ?v5 (ParamsOK.consPtr ?p6 ?v6 (ParamsOK.consPtr ?p7 ?v7
      (ParamsOK.consInt ?p8 ?x8 ?v8 (ParamsOK.consInt ?p9 ?x9 ?v9 (ParamsOK.consInt ?p10 ?x10 ?v10
      (ParamsOK.consPtr ?p11 ?v11 (ParamsOK.consInt ?p12 ?x12 ?v12 (ParamsOK.consInt ?p13 ?x13 ?v13 ParamsOK.nil'))))))))))))
    case x4 => show Fits true 4 ((level : Nat) : Int); simp only [Fits, ↓reduceIte]; omega
    case x8 => show Fits true 4 (100 : Int); simp only [Fits, ↓reduceIte]; omega
    case x9 => show Fits true 4 (0 : Int); simp only [Fits, ↓reduceIte]; omega
    case x10 => show Fits true 4 hint; simp only [Fits, ↓reduceIte]; omega
    case x12 => show Fits true 4 (mw n); simp only [Fits, ↓reduceIte, mw, TrackerTheorems.Graphs.words]; omega
    case x13 => show Fits true 4 ((n : Nat) : Int); simp only [Fits, ↓reduceIte]; omega
    all_goals c_side
  obtain ⟨p, hp⟩ := mtB.eq
  rw [hp] at hI' ⊢
  have hT : L.target = .x86_64_linux := S.target
  subst hbtc
  have hK : ∀ b, Kp b → b < m.next := fun b hb => hAT.2.1 b (hKc b hb)
  have hnew : ∀ s ∈ flat [⟨m.next, 13, namedSlots ["g", "lab", "ptn", "level", "tcell", "tcellsize", "cellpos",
      "tc_level", "digraph", "hint", "targetcell", "m", "n"]
      [pb bg, pb bl, pb bpt, iv level, pb bt, pb bsz, pb bpos, iv 100, iv 0, iv hint, pb (S.blk uNaugraph "targetcell"),
        iv (mw n), iv n]
      [.ptr, .ptr, .ptr, .int 4 true 4, .ptr, .ptr, .ptr, .int 4 true 4, .int 4 true 4, .int 4 true 4, .ptr,
        .int 4 true 4, .int 4 true 4] m.next⟩], s.x ∉ #["i", "j", "k"].toList := by
    intro s hs; simp [flat, namedSlots] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  c_vcg
  all_goals first | exact fun b hb => by simpa using hK b hb | skip
  unfold mtB.L573 at *
  have hS := hTc
  unfold ASpecD at hS
  have hbl : ∀ b, b < m.next → M_3.blocks b = m.blocks b := fun b hb => hF.base.chain.blocks_lt hb
  have hch : SameChoice m M_3 := ⟨hF.base.chain.choice.1, hF.base.chain.choice.2⟩
  have hnx : m.next ≤ M_3.next := hF.base.chain.next_le
  have hg0 : 0 < n := by obtain ⟨i, hi, -⟩ := hex; omega
  obtain ⟨wsg, hwsg, -⟩ := hRows.2 0 (by rw [hRows.1]; exact hg0)
  have hLg := hwsg.1
  obtain ⟨csl, hcsl, -⟩ := id hLab
  have hLl := hcsl.1
  have hLp := hpC.1
  have hbg := LiveAt.lt hfr hLg
  have hblb := LiveAt.lt hfr hLl
  have hbpt := LiveAt.lt hfr hLp
  obtain ⟨blkt, ht1, ht2, ht3⟩ := id hfnT
  have hbT := lt_of_some hfr ht1
  refine reach_vcg_asgCallGStmt (hF := hF) (x := "i") (hl := rfl) (hlay := rfl) (hlo := by c_side)
    (sym := "targetcell") (bg := S.blk uNaugraph "targetcell")
    (vs := [pb bg, pb bl, pb bpt, iv level, iv 100, iv 0, iv hint, iv (mw n), iv n])
    (hS := hS) (hstk := hstk) (hk := ?cok)
    (hIK := hIK) (hK := ?cK) (hI := by assumption) (hpre := ?cpre) (hint := ?cint) (hfs := ?cfn) (hv := ?cargs)
    (bs := dynBlocks S n d ++ []) (hPK := ?cPK) (h := ?cnext)
  case cargs =>
    show argVals _ _ [_, _, _, _, _, _, _, _, _] = _
    refine argVals_cons' (argVal_of_ptrVal (by c_val)) (argVals_cons' (argVal_of_ptrVal (by c_val))
      (argVals_cons' (argVal_of_ptrVal (by c_val)) (argVals_cons' (argVal_of_pureVal (by c_val))
      (argVals_cons' (argVal_of_pureVal (by c_val)) (argVals_cons' (argVal_of_pureVal (by c_val))
      (argVals_cons' (argVal_of_pureVal (by c_val)) (argVals_cons' (argVal_of_pureVal (by c_val))
      (argVals_cons' (argVal_of_pureVal (by c_val)) rfl))))))))
  case cfn =>
    have hloc := locVal_derefV (X := ⟨L, _⟩) (m := M_3) (sb := false) (t := mtB.ty2) (l := p 3)
      (p := .mk (.conv .lvalue (.mk (.var (.local "targetcell")) mtB.ty1 .lvalue (p 1)) false false []) mtB.ty1 .rvalue (p 2))
      (q := .blk (S.blk uNaugraph "targetcell") 0 .whole) (FrB.fnPtrVal hF (x := "targetcell") rfl rfl rfl rfl
        (by rw [hT]; rfl))
    exact .dsrc (.inr ⟨_, _, _, _, rfl⟩) hloc (.src (good_of_locVal hloc))
  case cK => exact fun b hb => by simpa using hK b hb
  case cint => rintro w log' M' ⟨-, d', -, -, -, -, hr, -⟩; exact ⟨_, hr⟩
  case cPK => rintro w log' M' ⟨-, d', -, -, -, -, -, ⟨cs, hcf⟩⟩; exact ⟨cs, keepsOn_of_callFrame hcf⟩
  case cok =>
    have h1n : L.units[1]? = some nautil := S.units _ _ rfl
    have h2n : L.units[2]? = some naugraph := S.units _ _ rfl
    have e1 : L.enumInt 1 = enumKind nautil.enums := funext fun e => by
      simp [Linked.enumInt, Linked.enums, h1n]
    have e2 : L.enumInt 2 = enumKind naugraph.enums := funext fun e => by
      simp [Linked.enumInt, Linked.enums, h2n]
    refine ⟨⟨S.defn _ _ _ rfl (by decide +kernel), by decide +kernel, ?_, by decide +kernel, ?_, hnr⟩,
      ?_, ?_, hF.base.ok, ⟨blkt, (hbl _ hbT).trans ht1, ht2, ht3⟩, ?_⟩
    · refine Linked.compatTy_none ?_
      show tyCompatIn _ (L.enumRel 2 1) _ _ = true
      simp only [Linked.enumRel, Linked.enums, h1n, h2n, e1, e2, ↓reduceIte]
      decide +kernel
    · show retInMem L.target (L.comps 2) (L.enums 2) _ = false
      simp only [Linked.comps, Linked.enums, hT, h2n]
      decide +kernel
    · rw [hT]
      refine .ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl)
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_
        (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_ .nil))))))))
      all_goals simp only [Fits, ↓reduceIte, mw, TrackerTheorems.Graphs.words]; omega
    · first
        | refine argsOK_none (u₁ := 2) (u₂ := 1) ?_ ?_
        | refine argsOK_none (u₁ := 1) (u₂ := 2) ?_ ?_
      · simp only [Linked.enumRel, Linked.enums, h1n, h2n, e1, e2, ↓reduceIte, List.toList_toArray, List.map_cons,
          List.map_nil, Ast.Expr.ty]
        decide +kernel
      · simp only [List.length_map, Array.length_toList, List.length_cons, List.length_nil]
        decide +kernel
    · have hal : ∀ x sz al, LiveAt m x sz al → M_3.isAlive x := fun x sz al hl => by
        obtain ⟨blk, h1, h2, -⟩ := liveAt_of_blocks (hbl x (LiveAt.lt hfr hl)) hl; exact ⟨blk, h1, h2⟩
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hal _ _ _ hLg
      · exact hal _ _ _ hLl
      · exact hal _ _ _ hLp
      all_goals simp [Passable, Val.Indet, iv]
  case cpre =>
    have hbs : ∀ b ∈ constBlocks S, M_3.blocks b = m.blocks b := fun b hb => hbl b (hAT.2.1 b hb)
    have hAT2 := allTables_of_blocks hfr hbl hnx hAT
    have hdb : ∀ x ∈ dynBlocks S n d, M_3.blocks x = m.blocks x := fun x hx => hbl x (hDynLt x hx)
    obtain ⟨blkb, hb1, hb2, hb3⟩ := id hfnB
    have hbB := lt_of_some hfr hb1
    exact ⟨hAT2, ⟨rfl, ⟨blkb, (hbl _ hbB).trans hb1, hb2, hb3⟩,
      hAT2, ⟨⟨_, rfl, .inl rfl⟩, ⟨_, rfl, .inl rfl⟩, ⟨_, rfl, .inl rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩,
      by unfold nMax; exact hn, rowsAt_of_blocks (hbl _ hbg) hRows, natsAt_of_blocks (hbl _ hblb) hLab,
      ⟨cp, cellsAt_of_blocks (hbl _ hbpt) hpC, hpa⟩, hlev, hinf, hh1, hh2, hPerm, hPC, hex,
      fun b hb => hDynOut6 b (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; rcases hb with h | h | h <;> simp [h])⟩,
      dynsAt_of_blocks hch hdb hDA, hDR, writes_of_blocks hdb hWr,
      fun b hb => Nat.lt_of_lt_of_le (hDynLt b hb) hnx, fun b hb => Nat.lt_of_lt_of_le (hSLt b hb) hnx⟩
  case cnext =>
    intro z log' Mc cs hpo hC _hMc hF' hI'
    obtain ⟨⟨evs, hlog, hq⟩, d', hD', hN', hW', hFr', hr, hCO1⟩ := hpo
    have hz : z = (targetcell ctx lab ptn level 100 hint : Nat) := by simpa [iv] using hr
    subst hz
    obtain ⟨hcpn, hcpo⟩ := targetcell_open ctx lab ptn level 100 hint hPC hex hh2
    generalize hcpv : targetcell ctx lab ptn level 100 hint = cpos at hcpn hcpo hF' hI' ⊢
    have hdS : ∀ s ∈ flat _, s.b ∉ dynBlocks S n d ++ [] := fun s hs hm => by
      obtain ⟨c', k', hck, h1, -⟩ := hF.base.live s hs
      have h2 : m.next ≤ c' := (hF.base.chain.bounds c' k' hck).1
      have h3 : s.b < m.next := hDynLt _ (by simpa using hm)
      exact absurd (Nat.le_trans h2 h1) (Nat.not_le.2 h3)
    have hKO := FrB.keepOn_overlay hF hC hfr
    simp only [List.append_nil] at hKO
    rw [forget_of_disjoint hdS] at hF'
    have hw : wrapInt true 4 ((cpos : Nat) : Int) = ((cpos : Nat) : Int) :=
      VerifiedCC.Logic.VCG.Examples.wrapS4_nat (by omega)
    rw [hw] at hF'
    -- the scratch blocks of `d'`, old (below `m.next`) or the callee's (fresh, at or above `M_3.next`)
    have hMcn : M_3.next ≤ Mc.next := hC.next_le
    have hbtl : bt < m.next := LiveAt.lt hfr hLt
    have hbszl : bsz < m.next := LiveAt.lt hfr hLsz
    have hbposl : bpos < m.next := LiveAt.lt hfr hLpos
    have hbd2 := hF.base.chain.bounds M'.next 3 (by simp)
    have hbd3 := hF.base.chain.bounds m.next 13 (by simp)
    have hcl : ∀ b ∈ dynBlocks S n d', (b < m.next ∧ b ∉ [bl, bpt, bt, bsz, bpos]) ∨
        (M_3.next ≤ b ∧ (Mc.blocks b).isSome) := fun b hb => by
      rcases dynBlocks_fresh hFr' b hb with h | h
      · exact .inl ⟨hDynLt b h, fun hm => hDynOut b hm h⟩
      · exact .inr ⟨h, dynBlocks_fresh_some hD' (fun b hb => Nat.lt_of_lt_of_le (hDynLt b hb) hnx) b hb h⟩
    have hcl' : ∀ b ∈ dynBlocks S n d', b < m.next ∨ (Mc.blocks b).isSome := fun b hb =>
      (hcl b hb).imp (·.1) (·.2)
    have hclx : ∀ b ∈ dynBlocks S n d', (b < m.next ∧ b ≠ bt ∧ b ≠ bsz ∧ b ≠ bpos) ∨ M_3.next ≤ b := fun b hb =>
      (hcl b hb).imp (fun h => ⟨h.1, fun e => h.2 (by simp [e]), fun e => h.2 (by simp [e]),
        fun e => h.2 (by simp [e])⟩) (·.1)
    have hT0 : TnKept S n d' Mc Mc := ⟨fun b hb => ⟨rfl, by
      rcases hcl' b hb with h | h
      · exact Nat.lt_of_lt_of_le h (Nat.le_trans hnx hMcn)
      · exact Nat.lt_of_not_le fun h' => by rw [hC.fresh _ h'] at h; cases h⟩, rfl, rfl⟩
    have hTn := hT0.keptOut (keptOut_storeMem _ _ _ _) (by tn_x)
      (TnKept.lt_of_fresh hcl' hF'.base.ok.fresh (by simpa using hF'.base.chain.next_le))
    have hnd' : ∀ b ∈ [bl, bpt, bt, bsz, bpos], (overlay m Mc (dynBlocks S n d ++ []) cs).blocks b = m.blocks b :=
      fun b hb => overlay_blocks_of_not fun h => hDynOut b hb (by simpa using h.1)
    have hlt : ∀ {c blk}, m.blocks c = some blk → c < m.next := fun h =>
      Nat.lt_of_not_le fun h' => by rw [hfr _ h'] at h; cases h
    obtain ⟨blkp, hbkp, -⟩ := hpC.1
    have hlen : cp.length = n := by rw [hpa.1, hPC.1]
    have hAr0 := VerifiedCC.Logic.VCG.CellsAt.intsAt hpC (hlt hbkp)
    rw [hlen] at hAr0
    have hAr := hAr0.of_blocks (m' := overlay m Mc (dynBlocks S n d ++ []) cs) (Nat.le_refl _) (hnd' bpt (by simp))
    c_vcg
    all_goals first | exact fun b hb => by simpa using hK b hb | skip
    tn_fold
    have hli : (level : Int) < nautyInfinity := by simp only [nautyInfinity]; omega
    have hend : ptn[ptn.size - 1]! ≤ level := by rw [hPC.1]; exact hPC.2.2
    have hcs : cpos < ptn.size := by rw [hPC.1]; exact hcpn
    have he1 : cellEnd ptn level cpos = cellEnd ptn level (cpos + 1) := cellEnd_succ_of_open hcs hcpo
    have hen : cellEnd ptn level cpos < n := by rw [← hPC.1]; exact cellEnd_lt hend hcs
    have hce1 : cpos + 1 ≤ cellEnd ptn level cpos := he1 ▸ le_cellEnd _ _ _
    have hAr' : VerifiedCC.Logic.VCG.IntsAt (overlay m Mc (dynBlocks S n d) cs) bpt 0 4 true n
        (fun i => cp.getD i 0) := by simpa using hAr
    c_loop (fun (j : Nat) A₁ M₁ => A₁ = mtA m.next M'.next ∧
        (∃ cs₁, FrB true L (VerifiedCC.Logic.VCG.addCons (overlay m Mc (dynBlocks S n d) cs) cs₁) A₁
          [mtL M'.next (.int cpos) (.int j) .undef,
            mtP m.next bg bl bpt level bt bsz bpos hint (S.blk uNaugraph "targetcell") n] M₁) ∧
        cpos < j ∧ j ≤ cellEnd ptn level cpos ∧ cellEnd ptn level j = cellEnd ptn level cpos ∧ TnKept S n d' Mc M₁)
      (fun j => n - j) (cpos + 1)
    case start =>
      refine ⟨rfl, ⟨[], ?_⟩, Nat.lt_succ_self _, hce1, he1.symm, ‹TnKept S n d' Mc _›⟩
      simpa using ‹FrB true L (overlay m Mc (dynBlocks S n d) cs) _ _ _›
    case pass =>
      rintro j A₁ M₁ ⟨rfl, ⟨cs₁, hF₁⟩, hj1, hj2, hj3, hT₁⟩ hI ih
      have hAr₁ := (hAr'.of_blocks (m' := VerifiedCC.Logic.VCG.addCons (overlay m Mc (dynBlocks S n d) cs) cs₁)
        (by simp) (by simp)).ofFr hF₁
      have hjn : j < n := Nat.lt_of_le_of_lt hj2 hen
      have hjs : j < ptn.size := by rw [hPC.1]; exact hjn
      unfold mtB.L574_2 at hI ⊢
      apply reach_forC hIK ?hv hI ?ht ?hf
      case hv => c_val
      case ht =>
        intro M₂ ho hx hI₂
        obtain ⟨cs', hF₂⟩ := hF₁.observed ho
        rw [VerifiedCC.Logic.VCG.addCons_addCons] at hF₂
        have hT₂ := hT₁.observed ho
        have hgt : ptn[j]! > level := (hpa.gt_iff hlev hli hjs).1 (by simpa [cmpNum] using hx)
        have hjj : cellEnd ptn level j = cellEnd ptn level (j + 1) := cellEnd_succ_of_open hjs hgt
        have hj4 : j + 1 ≤ cellEnd ptn level cpos := by
          have := le_cellEnd ptn level (j + 1); omega
        c_vcg
        all_goals first | exact fun b hb => by simpa using hK b hb | skip
        tn_fold
        refine ih (j + 1) _ _ ⟨rfl, ⟨_, by simpa using ‹FrB true L (VerifiedCC.Logic.VCG.addCons _ _) _ _ _›⟩,
          by omega, hj4, by omega, hTn⟩ (by omega) ‹_›
      case hf =>
        intro M₂ ho hx hI₂
        obtain ⟨cs', hF₂⟩ := hF₁.observed ho
        rw [VerifiedCC.Logic.VCG.addCons_addCons] at hF₂
        have hT₂ := hT₁.observed ho
        have hng : ¬ ptn[j]! > level := fun h => by
          have h' := (hpa.gt_iff hlev hli hjs).2 h
          rw [List.getD_eq_getElem?_getD] at h'
          simp [cmpNum] at hx; omega
        have hje : j = cellEnd ptn level cpos := by rw [← hj3, cellEnd_of_closed hjs hng]
        subst hje
        c_vcg
        all_goals first | exact fun b hb => by simpa using hK b hb | skip
        try tn_fold
        have hnd2 : ∀ b ∈ [bl, bpt, bt, bsz, bpos],
            (VerifiedCC.Logic.VCG.addCons (overlay m Mc (dynBlocks S n d) cs) (cs' ++ cs₁)).blocks b = m.blocks b :=
          fun b hb => overlay_blocks_of_not (cs := cs) fun h => hDynOut b hb h.1
        have hnK : ∀ b ∈ [bt, bsz, bpos], ¬ Kp b := fun b hb hk => (hWr3 b hb).2 (hKc b hk)
        have hK₂ : ∀ b, Kp b → b < (VerifiedCC.Logic.VCG.addCons (overlay m Mc (dynBlocks S n d) cs) (cs' ++ cs₁)).next :=
          fun b hb => by simpa using hK b hb
        unfold mtB.L576
        refine storeDeref_mt hIK hF₂ (bo := bsz)
          (by exact liveAt_of_blocks (hnd2 bsz (by simp)) hLsz)
          (by exact writableAt_of_blocks (hnd2 bsz (by simp)) (hWr3 bsz (by simp)).1)
          (by simpa using LiveAt.lt hfr hLsz) (hnK bsz (by simp)) hK₂ (by c_val) (by c_side) (by c_side) (by c_side)
          (by c_val) ‹_› ?_
        intro M₃ hF₃ hko₃ hnx₃ hK₃ hIsz hI₃
        have hT₃ := TnKept.keptOut ‹TnKept S n d' Mc _› hko₃ (by tn_x) (fun b _ _ hlt => hnx₃ ▸ hlt)
        have hMe : ∀ b ∈ dynBlocks S n d', b < M₃.next := fun b hb => (hT₃.1 b hb).2
        have hc0 : ChangesOnly m (overlay m Mc (dynBlocks S n d) cs) (dynBlocks S n d) := ⟨cs, callFrame_of_keepsOn hKO⟩
        have hc3 := sco_setMem (sco_addCons (sco_mono hc0 (bs' := dynBlocks S n d ++ [bt, bsz, bpos])
          (fun b hb => List.mem_append_left _ hb)) (cs' ++ cs₁)) (b := bsz) (by simp) 0
          (List.map AByte.int (bytesOfInt 4 (↑(cellEnd ptn level cpos) - ↑cpos + 1)))
        iterate 16 (c_vcg 1; (all_goals first | exact fun b hb => by simpa using hK b hb | skip); (try tn_fold))
        unfold mtB.L578
        have hF₀ := ‹FrB true L (setMem _ bsz 0 _) (bindFrom _ ["es_"] _) _ _›
        have hbt : bt < m.next := LiveAt.lt hfr hLt
        have hbtm : (setMem (VerifiedCC.Logic.VCG.addCons (overlay m Mc (dynBlocks S n d) cs) (cs' ++ cs₁)) bsz 0
            (List.map AByte.int (bytesOfInt 4 (↑(cellEnd ptn level cpos) - ↑cpos + 1)))).blocks bt = m.blocks bt := by
          rw [setMem_blocks_ne (by intro h; exact (List.nodup_cons.1 hnd).1 (by simp [h]))]
          exact hnd2 bt (by simp)
        have hLt3 : VerifiedCC.Logic.VCG.LiveAt (setMem (VerifiedCC.Logic.VCG.addCons (overlay m Mc (dynBlocks S n d) cs)
            (cs' ++ cs₁)) bsz 0 (List.map AByte.int (bytesOfInt 4 (↑(cellEnd ptn level cpos) - ↑cpos + 1)))) bt
            (8 * TrackerTheorems.Graphs.words n) 8 := by exact liveAt_of_blocks hbtm hLt
        have hWt3 : VerifiedCC.Logic.VCG.Writable (setMem (VerifiedCC.Logic.VCG.addCons (overlay m Mc (dynBlocks S n d) cs)
            (cs' ++ cs₁)) bsz 0 (List.map AByte.int (bytesOfInt 4 (↑(cellEnd ptn level cpos) - ↑cpos + 1)))) bt
            (8 * TrackerTheorems.Graphs.words n) := by exact writableAt_of_blocks hbtm (hWr3 bt (by simp)).1
        obtain ⟨blk, hblk, hal₀, hobj, hsz₀, -⟩ := hLt3.of_blocks (hF₀.base.chain.blocks_lt (by simpa using hbt))
        have hlo0 : LayOK L (mtE m.next M'.next M₃.next) mtB.ty6 .ptr := by c_side
        refine reach_vcg_assignPtr hIK hF₀ rfl rfl hlo0 (q := .blk bt (8 * TrackerTheorems.Graphs.words n) .whole) ?hv
          (fun b hb => by simpa using hK b hb) ‹_› ?cont
        case hv =>
          rw [show 8 * TrackerTheorems.Graphs.words n = (((0 : Nat) : Int) +
            (TrackerTheorems.Graphs.words n : Int) * ((8 : Nat) : Int)).toNat by omega]
          exact ptrVal_ptrAdd (ptv_cast (by c_val) (by rfl)) (by c_val) hblk hal₀ hobj (by omega) (by omega) (by omega)
        case cont =>
          intro M₄ hF₄ hKO₄ hI₄
          tn_fold
          iterate 16 (c_vcg 1; (all_goals first | exact fun b hb => by simpa using hK b hb | skip); (try tn_fold))
          refine empty_mt hIK hT p hF₄ (fun b hb => by simpa using hK b hb) hc3 (by simp) hbt (hnK bt (by simp))
            hLt3 hWt3 (Nat.le_refl _) (P := TnKept S n d' Mc) ‹_› (fun _ _ h ho => h.observed ho)
            (fun _ _ _ h hk hX he => h.keptOut hk (fun b hb hlt hm => by
                rcases hX _ hm with e | e
                · exact Nat.lt_irrefl _ (e ▸ hMe b hb)
                · rcases hclx b hb with h | h
                  · exact h.2.1 e
                  · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hbtl hnx) (e ▸ h)))
              (fun b _ _ hlt => he ▸ hlt)) ‹_› ?_
          intro m₄ M₅ hF₅ hK₅ hc₅ hC₅ hL₅ hW₅ hbk₅ hT₅ hI₅
          have hm4n : m.next ≤ m₄.next := hc₅.blocks.1
          iterate 16 (c_vcg 1; (all_goals first | exact fun b hb => by simpa using hK₅ b hb | skip); (try tn_fold))
          -- the blocks read: `lab` and unit 1's `bit`, as at entry
          have hmB : ∀ b, b ≠ bt → b ≠ bsz → b ∉ dynBlocks S n d → m₄.blocks b = m.blocks b := fun b h1 h2 h3 => by
            rw [hbk₅ b h1, setMem_blocks_ne h2]
            exact overlay_blocks_of_not (cs := cs) fun h => h3 h.1
          obtain ⟨cl₀, hlC, hla⟩ := id hLab
          rw [IntArr.eq_cl hla] at hlC
          have hls : lab.size = n := hPerm.1
          have hlA0 : VerifiedCC.Logic.VCG.IntsAt m bl 0 4 true n (fun j => (lab[j]! : Int)) := by
            have h := (show VerifiedCC.Logic.VCG.CellsAt m bl 0 4 true (C.Orbjoin.cl lab) from hlC).intsAt
              (LiveAt.lt hfr hLl)
            rw [C.Orbjoin.cl_length, hls] at h
            simpa only [C.Orbjoin.cl_getD] using h
          have hbl_ne : bl ≠ bt ∧ bl ≠ bsz := by simpa using hLabOut
          have hlA4 := hlA0.of_blocks hm4n (hmB bl hbl_ne.1 hbl_ne.2 (by simpa using hDynOut bl (by simp)))
          obtain ⟨⟨bbk, hbb, hba, hbo, hbsz⟩, hbv⟩ := (hAT.1 1 (by decide)).1
          have hbA0 : VerifiedCC.Logic.VCG.IntsAt m (S.blk 1 "bit") 0 8 false 64 (fun j => (bitN j : Int)) :=
            ⟨hlt hbb, ⟨bbk, hbb, hba, hbo, by omega⟩, fun j hj => by simpa [bitN] using hbv j hj⟩
          have hbC : S.blk 1 "bit" ∈ constBlocks S := by
            simp only [constBlocks]; simp; exact .inl ⟨1, by decide, .inl rfl⟩
          have hbit_ne : S.blk 1 "bit" ≠ bt ∧ S.blk 1 "bit" ≠ bsz := ⟨fun e => (hWr3 bt (by simp)).2 (e ▸ hbC),
            fun e => (hWr3 bsz (by simp)).2 (e ▸ hbC)⟩
          have hbitD : S.blk 1 "bit" ∉ dynBlocks S n d := fun h => (hWr _ h).2 hbC
          have hbe4 := hmB _ hbit_ne.1 hbit_ne.2 hbitD
          have hbA4 := hbA0.of_blocks hm4n hbe4
          have hbAl0 : ∀ blk, m.blocks (S.blk 1 "bit") = some blk → BlkAligned blk 8 := fun blk hb => by
            obtain ⟨blk', -, hb', hr, -⟩ := cellValAt_some (hbv 0 (by decide))
            rw [hb'] at hb; cases hb; exact hr.2.2.2.2.1
          have hu : L.units[uNautil]? = some TrackerTheorems.NautyCanonIO.nautil := S.units _ _ rfl
          have hbt1 : L.resolve uNautil "bit" = some (S.blk 1 "bit") := S.resolves _ _ _ rfl (.inl (by decide +kernel))
          have hw64 : 64 * TrackerTheorems.Graphs.words n < 2 ^ 31 := by unfold TrackerTheorems.Graphs.words; omega
          have hnw : n ≤ 64 * TrackerTheorems.Graphs.words n := by unfold TrackerTheorems.Graphs.words; omega
          c_loop (fun (k : Nat) A₁ M₁ => A₁ = mtE m.next M'.next M₃.next ∧
              ∃ (m₅ : Mem) (ws : List Nat), FrB true L m₅ A₁
                [mtL M'.next (.int cpos) (.int (cellEnd ptn level cpos)) (.int k),
                  mtP m.next bg bl bpt level bt bsz bpos hint (S.blk uNaugraph "targetcell") n] M₁ ∧
              (∀ b, Kp b → b < m₅.next) ∧ ChangesOnly m m₅ (dynBlocks S n d ++ [bt, bsz, bpos]) ∧
              VerifiedCC.Logic.VCG.CellsAt m₅ bt 0 8 false (ws.map Int.ofNat) ∧
              ws.length = TrackerTheorems.Graphs.words n ∧ (∀ x ∈ ws, x < 2 ^ 64) ∧
              (∀ v, sMem ws v = (VSet.ofList (lab.extract cpos k).toList : VSet n).mem v) ∧
              VerifiedCC.Logic.VCG.LiveAt m₅ bt (8 * TrackerTheorems.Graphs.words n) 8 ∧
              VerifiedCC.Logic.VCG.Writable m₅ bt (8 * TrackerTheorems.Graphs.words n) ∧
              (∀ b, b ≠ bt → m₅.blocks b = m₄.blocks b) ∧ m₄.next ≤ m₅.next ∧ cpos ≤ k ∧
              k ≤ cellEnd ptn level cpos + 1 ∧ TnKept S n d' Mc M₁)
            (fun k => cellEnd ptn level cpos + 1 - k) cpos
          case start =>
            refine ⟨rfl, m₄, List.replicate (TrackerTheorems.Graphs.words n) 0, by simpa using ‹FrB true L m₄ _ _ _›, hK₅, hc₅,
              by simpa using hC₅, by simp, by simp, fun v => ?_, hL₅, hW₅, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _,
              by omega, ‹TnKept S n d' Mc _›⟩
            rw [C.Breakout.sMem_zero (TrackerTheorems.Graphs.words n) (n := n)]
            simp [VSet.ofList]
          case pass =>
            rintro k A₁ M₁ ⟨rfl, m₅, ws, hF₆, hK₆, hc₆, hC₆, hwl, hwb, hws, hL₆, hW₆, hbk₆, hm45, hk1, hk2, hT₆⟩ hI ih
            have hm5n : m.next ≤ m₅.next := hc₆.blocks.1
            have hbt5 : bt < m₅.next := Nat.lt_of_lt_of_le hbt hm5n
            unfold mtB.L579_3 at hI ⊢
            apply reach_forC hIK ?hv hI ?ht ?hf
            case hv => c_val
            case ht =>
              intro M₂ ho hx hI₂
              obtain ⟨h, hF₇⟩ := hF₆.observed ho
              have hT₇ := hT₆.observed ho
              have hke : k ≤ cellEnd ptn level cpos := by
                by_cases hc : (k : Int) ≤ (cellEnd ptn level cpos : Int)
                · omega
                · simp [cmpNum, hc] at hx
              have hkn : k < n := Nat.lt_of_le_of_lt hke hen
              have hv : lab[k]! < n := hPerm.2.1 k hkn
              have hlA₇ := (hlA4.of_blocks (m' := addCons m₅ h) (by simpa using hm45)
                (by simp only [addCons_blocks]; exact hbk₆ bl hbl_ne.1)).ofFr hF₇
              have hbA₇ := (hbA4.of_blocks (m' := addCons m₅ h) (by simpa using hm45)
                (by simp only [addCons_blocks]; exact hbk₆ _ hbit_ne.1)).ofFr hF₇
              have hbAl₇ : ∀ blk, M₂.blocks (S.blk 1 "bit") = some blk → BlkAligned blk 8 := fun blk hb => by
                rw [hF₇.base.chain.blocks_lt (by simpa using Nat.lt_of_lt_of_le (hlt hbb) hm5n), addCons_blocks, hbk₆ _ hbit_ne.1, hbe4] at hb
                exact hbAl0 blk hb
              obtain ⟨blk, hblk, hal, hobj, hsz, -⟩ := hL₆.of_blocks (M := M₂)
                ((hF₇.base.chain.blocks_lt (by simpa using hbt5)).trans (by simp))
              have hsh : ((lab[k]! / 64 : Nat) : Int) = (lab[k]! : Int) / 2 ^ Int.toNat 6 := by
                simp only [show Int.toNat 6 = 6 from rfl]; omega
              unfold mtB.L579_2
              refine addel_stepK hIK hT hF₇ (hC₆.of_blocks (M := addCons m₅ h) rfl) (hW₆.of_blocks (M := addCons m₅ h) rfl)
                (by simp [hwl]) (Nat.dvd_zero 8) (j := lab[k]! / 64)
                (kb := lab[k]! &&& 63) (by rw [hwl]; omega) hwb (by simpa using hbt5) (hnK bt (by simp))
                (fun b hb => by simpa using hK₆ b hb) ?hl (by c_side) (by c_side) rfl (by c_side) ?hr rfl
                ⟨rfl, rfl⟩ (by assumption) ?cont
              case hl =>
                refine locVal_derefV ((ptrVal_ptrAdd (k := ((lab[k]! / 64 : Nat) : Int)) (by c_val) ?_ hblk hal hobj
                  (by omega) (by omega) (by omega)).trans ?_)
                · rw [hsh]; c_val
                · congr 2; omega
              case hr =>
                exact pv_globIdx (k := lab[k]! &&& 63) (N := 64) (f := fun j => (bitN j : Int)) hu hbt1 hbA₇ rfl rfl
                  rfl rfl rfl (decay_bit_fm hT _) hbAl₇ (by c_val) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
                  rfl (by c_side)
              case cont =>
                intro bs M₄' hbs hF₄' hko₄' hnx₄' hK₄' hC₄' hI₄'
                have hT₈ := hT₇.keptOut hko₄' (by tn_x) (fun b _ _ hlt => hnx₄' ▸ hlt)
                c_vcg
                all_goals first | exact fun b hb => by simpa using hK₄' b hb | skip
                tn_fold
                refine ih (k + 1) _ _ ⟨rfl, setMem (addCons m₅ h) bt (0 + 8 * (lab[k]! / 64)) bs, _,
                  by rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega]
                     exact ‹FrB true L (setMem (addCons m₅ h) bt (0 + 8 * (lab[k]! / 64)) bs) _ _ _›, hK₄',
                  sco_setMem (sco_addCons hc₆ h) (by simp) _ _, by simpa using hC₄', by simp [hwl],
                  words_addel hwb _ _, fun v => ?_, ?_, ?_, ?_, ?_, Nat.le_trans hk1 (Nat.le_succ _), by omega, hTn⟩ (by omega) ‹_›
                · rw [sMem_addel hws hv (by rw [hwl]; omega) v, ofList_extract_succ hk1 (by omega)]
                · exact (hL₆.of_blocks (M := addCons m₅ h) rfl).setMem
                · exact (hW₆.of_blocks (M := addCons m₅ h) rfl).setMem _ _
                · intro b hb; rw [setMem_blocks_ne hb]; exact hbk₆ b hb
                · simpa using hm45
            case hf =>
              intro M₂ ho hx hI₂
              obtain ⟨h, hF₇⟩ := hF₆.observed ho
              have hT₇ := hT₆.observed ho
              have hke : k = cellEnd ptn level cpos + 1 := by
                by_cases hc : (k : Int) ≤ (cellEnd ptn level cpos : Int)
                · simp [cmpNum, hc] at hx
                · omega
              subst hke
              iterate 16 (c_vcg 1; (all_goals first | exact fun b hb => by simpa using hK₆ b hb | skip); (try tn_fold))
              have hpos_ne : bpos ≠ bt ∧ bpos ≠ bsz := by
                have := hnd; simp at this; exact ⟨fun e => this.1.2 e.symm, fun e => this.2 e.symm⟩
              have hbpos5 : (addCons m₅ h).blocks bpos = m.blocks bpos := by
                rw [addCons_blocks, hbk₆ bpos hpos_ne.1]
                exact hmB bpos hpos_ne.1 hpos_ne.2 (hDynOut bpos (by simp))
              unfold mtB.L581
              refine storeDeref_mt hIK hF₇ (bo := bpos) (by exact liveAt_of_blocks hbpos5 hLpos)
                (by exact writableAt_of_blocks hbpos5 (hWr3 bpos (by simp)).1)
                (by simpa using Nat.lt_of_lt_of_le (LiveAt.lt hfr hLpos) hm5n) (hnK bpos (by simp))
                (fun b hb => by simpa using hK₆ b hb) (by c_val) (by c_side) (by c_side) (by c_side) (by c_val) ‹_› ?_
              intro M₈ hF₈ hko₈ hnx₈ hK₈ hIpos hI₈
              have hT₉ := TnKept.keptOut ‹TnKept S n d' Mc _› hko₈ (by tn_x) (fun b _ _ hlt => hnx₈ ▸ hlt)
              iterate 16 (c_vcg 1; (try tn_fold))
              have hFe := ‹FrB true L (setMem (addCons m₅ h) bpos 0 _) _ [] _›
              refine Only.reachSame hIK only_nullStop rfl rfl ‹I (.stmt .null .stop _ _ _, _)› fun hI₃ => ?_
              obtain ⟨hkp, hok'⟩ := hFe.ret (k := .stop) rfl
              have hKH := KeepsB.true_iff.mp hkp
              simp only [Cont.scopes, Mem.freeAll] at hKH hok'
              have hbe := fun b (hb : b < m.next) => hFe.base.chain.blocks_lt (b := b)
                (by simpa using Nat.lt_of_lt_of_le hb hm5n)
              have hpos_bt : bpos ≠ bt := hpos_ne.1
              refine hk .stop _ _ .void log' hI₃ rfl rfl (by simpa [Cont.scopes, Mem.freeAll] using hok')
                ⟨⟨evs, hlog, hq⟩, d', ?dA, hN', ?dW, hFr'.mono hnx, ?post⟩
              case dA =>
                try simp only [Cont.scopes, Mem.freeAll]
                have hTf := ‹TnKept S n d' Mc _›
                exact dynsAt_of_blocks ⟨hTf.2.1, hTf.2.2⟩ (fun x hx => (hTf.1 x hx).1) hD'
              case dW =>
                try simp only [Cont.scopes, Mem.freeAll]
                have hTf := ‹TnKept S n d' Mc _›
                exact writes_of_blocks (fun x hx => (hTf.1 x hx).1) hW'
              simp only [Cont.scopes, Mem.freeAll]
              rw [hcpv]
              refine ⟨?pos, ?sz, ?set, ?chg, trivial⟩
              case pos =>
                have h1 := cellsAt_of_blocks (hbe bpos (LiveAt.lt hfr hLpos)) hIpos
                rwa [VerifiedCC.Logic.VCG.Examples.wrapS4_nat (by omega)] at h1
              case sz =>
                have e1 : (↑(cellEnd ptn level cpos) - ↑cpos + 1 : Int) = ((cellEnd ptn level cpos + 1 - cpos : Nat) : Int) := by
                  omega
                rw [e1, VerifiedCC.Logic.VCG.Examples.wrapS4_nat (by omega)] at hIsz
                rw [show (↑(cellEnd ptn level cpos) + 1 - ↑cpos : Int) = ((cellEnd ptn level cpos + 1 - cpos : Nat) : Int) by
                  omega]
                refine cellsAt_of_blocks ((hbe bsz (LiveAt.lt hfr hLsz)).trans ?_) hIsz
                rw [setMem_blocks_ne (fun e => hpos_ne.2 e.symm), addCons_blocks, hbk₆ bsz ?_, hbk₅ bsz ?_]
                all_goals (have := hnd; simp at this; first | (rw [e1]; done) | exact fun e => this.1.1 e.symm | exact this.2)
              case set =>
                refine C.Fmptn.setAt_of_cells ?_ hwl hwb (fun v => ?_)
                · refine (hC₆.of_blocks (M := addCons m₅ h) rfl).of_blocks ((hbe bt hbt).trans ?_)
                  rw [setMem_blocks_ne hpos_bt.symm]
                · rw [hws v]; rfl
              case chg =>
                exact sco_keepsH (sco_setMem (sco_addCons hc₆ h) (by simp) 0 _) hKH

/-- info: 'LvccNautyProofs.Spec.maketargetcellASpec_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms maketargetcellASpec_blk

end LvccNautyProofs.Spec

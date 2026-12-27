/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.CheapBody
import LvccNautyProofs.C.CallPre
import LvccNautyProofs.Model.Targetcell
import TrackerTheorems.VCG.CallFrame
import TrackerTheorems.VCG.PermsetFacts
import TrackerTheorems.VCG.PtrEq
import TrackerTheorems.VCG.ReachIncStmt

/-!
# naugraph.c's `targetcell` meets its specification

`targetcellASpec_blk`: the entry by `reach_vcg_entryH`, then `c_vcg` over the
body in three cases of `hint` (`-1`, `0`, positive), so the C literals compute.

* The hint branch returns `hint` (`tc_hint`, `targetcell_hint`, the C test by
  `hint_cond_iff`).
* Past `tc_level`, the scan for the first nonsingleton cell (`tc_deep`,
  `targetcell_deep`).
* At or below `tc_level`, `return bestcell(…)` (`tc_best`) by
  `reach_vcg_retCallG`. The callee's precondition holds at the call memory
  through the per-block transfers of `CallPre`. Its scratch state stays below
  the entry memory (`hDynLt`) or is fresh above the call memory (`FreshDyns`),
  so the return's freeing of the frame keeps it (`dyns_freeAll`).
-/

namespace LvccNautyProofs.Spec
open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs Hex.GraphIso.Nauty TrackerTheorems.NautyCanonIO

theorem cv_logAnd0' {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {x : Int}
    (h : opVal X m a = some x) (hx : x = 0) : condVal X m (.mk (.logAnd a b) ty cat loc) = some 0 :=
  condVal_logAnd0 (hx ▸ h)

attribute [local c_val] cv_logAnd0'

c_body tcB := (fb uNaugraph "targetcell").body
theorem tc_names : VCG.paramNames (fb uNaugraph "targetcell") = ["g", "lab", "ptn", "level", "tc_level", "digraph", "hint", "m", "n"] := by rfl
theorem tc_size : (fb uNaugraph "targetcell").params.size = 9 := by decide

theorem argVals_cons' {X : Ctx} {m : Mem} {e : Ast.Expr} {es : List Ast.Expr} {v : Val} {vs : List Val}
    (h1 : argVal X m e = some v) (h2 : argVals X m es = some vs) : argVals X m (e :: es) = some (v :: vs) := by
  simp [argVals, h1, h2]

theorem argsOK_none {L : Linked} {T : Target} {exc var : Bool} {u₁ u₂ : Nat} :
    ∀ {as ps : List LeanCFrontend.Ast.CType} {vs : List Val},
      (as.length == ps.length && (as.zip ps).all fun x => tyCompatIn (fun _ _ => false) (L.enumRel u₁ u₂) x.1 x.2) = true →
      ps.length = vs.length → ArgsOK T (L.CompatTy u₁ u₂) exc var as ps vs
  | [], [], [], _, _ => .nil
  | a :: as, p :: ps, v :: vs, h, hl => by
    simp only [List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h hl
    exact .cons (.inl (Linked.compatTy_none h.2.1))
      (argsOK_none (by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨by omega, h.2.2⟩) (by omega))
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _, [], _ :: _, _, hl => by simp at hl
  | _, _ :: _, [], _, hl => by simp at hl

theorem freshDyns_refl {n : Nat} {d : Dyns} {N : Nat} : FreshDyns n d d N :=
  fun _ _ _ h1 h2 _ _ h3 h4 => by rw [h1] at h2; cases h2; exact absurd h3 h4

theorem FreshDyns.mono {n : Nat} {d d' : Dyns} {N N' : Nat} (h : FreshDyns n d d' N) (hle : N' ≤ N) :
    FreshDyns n d d' N' :=
  fun i e e' h1 h2 b cap h3 h4 => Nat.le_trans hle (h i e e' h1 h2 b cap h3 h4)

abbrev tcP (b bg bl bpt : BlockId) (level : Nat) (hint : Int) (n : Nat) : Scope :=
  ⟨b, 9, [⟨"g", b, .ptr, .ptr (.blk bg 0 .whole)⟩, ⟨"lab", b + 1, .ptr, .ptr (.blk bl 0 .whole)⟩,
    ⟨"ptn", b + 2, .ptr, .ptr (.blk bpt 0 .whole)⟩, ⟨"level", b + 3, .int 4 true 4, .int level⟩,
    ⟨"tc_level", b + 4, .int 4 true 4, .int 100⟩, ⟨"digraph", b + 5, .int 4 true 4, .int 0⟩,
    ⟨"hint", b + 6, .int 4 true 4, .int hint⟩, ⟨"m", b + 7, .int 4 true 4, .int (mw n)⟩,
    ⟨"n", b + 8, .int 4 true 4, .int n⟩]⟩

abbrev tcI (c : BlockId) (v : VerifiedCC.Logic.VCG.SV) : Scope := ⟨c, 1, [⟨"i", c, .int 4 true 4, v⟩]⟩


set_option hygiene false in
/-- The hint branch's return. -/
macro "tc_hint" : tactic => `(tactic| (
    obtain ⟨hkp, hok'⟩ := (‹FrB true L (VerifiedCC.Logic.VCG.addCons m _) _ _ _›).ret
      (k := Cont.seq [] (Cont.endBlock (List.range' M'.next 1) (Cont.endBlock (List.range' m.next 9) Cont.stop)))
      (by simp [Cont.scopes, scopes])
    obtain ⟨hq, hD, hN, hW, hC⟩ := aspecPost_keepsH hfr (KeepsB.true_iff.mp hkp) hDynLt hDA hDR hWr log
      (dynBlocks S n d ++ [])
    refine hk _ _ _ _ _ ‹I (.ret _ _ _ _ _, _)› rfl rfl hok' ⟨hq, d, hD, hN, hW, freshDyns_refl, ?_, hC⟩
    have hc := (hint_cond_iff hpa hlev hli hh1 hsz).1 (by
      rw [hgv]; first | assumption | (simp; assumption))
    rw [targetcell_hint _ _ _ _ _ _ hc, Int.toNat_of_nonneg hc.1, hgv]))

set_option hygiene false in
/-- The scan's exit at `i`, `hc` its stop. -/
macro "tc_scanExit" : tactic => `(tactic| (
    obtain ⟨hkp, hok'⟩ := hF₂.ret (k := Cont.seq [] (Cont.endBlock [] (Cont.seq []
      (Cont.endBlock (List.range' M'.next 1) (Cont.endBlock (List.range' m.next 9) Cont.stop)))))
      (by simp [Cont.scopes, scopes])
    obtain ⟨hq, hD, hN, hW, hC⟩ := aspecPost_keepsH hfr (KeepsB.true_iff.mp hkp) hDynLt hDA hDR hWr log
      (dynBlocks S n d ++ [])
    refine hk _ _ _ _ _ ‹I (.ret _ _ _ _ _, _)› (hA.fn.trans rfl) (hA.unit.trans rfl) hok'
      ⟨hq, d, hD, hN, hW, freshDyns_refl, ?_, hC⟩))

set_option hygiene false in
/-- Past `tc_level`: the scan. -/
macro "tc_deep" v:term : tactic => `(tactic| (
    have hnh : ¬ (hint ≥ 0 ∧ ptn[hint.toNat]! > level ∧ (hint == 0 ∨ ptn[hint.toNat - 1]! ≤ level)) := fun hc => by
      have h := (hint_cond_iff hpa hlev hli hh1 hsz).2 hc
      rw [hgv] at h
      first | omega | exact h.2.2 (‹0 ≤ _ → _› h.1 h.2.1) | (simp at h; exact (Int.not_lt.2 ‹_›) h)
    have hnl : ¬ level ≤ 100 := by omega
    c_loop (fun (i : Nat) A₁ M₁ => SameFn (bindFrom (bindFrom (Act.start uNaugraph (fd uNaugraph "targetcell")
        (fb uNaugraph "targetcell")) ["g", "lab", "ptn", "level", "tc_level", "digraph", "hint", "m", "n"] m.next)
        ["i"] M'.next) A₁ ∧
      (∃ cs, FrB true L (VerifiedCC.Logic.VCG.addCons m cs) A₁
        [tcI M'.next (.int i), tcP m.next bg bl bpt level $v n] M₁) ∧
      i ≤ n ∧ ∀ j, j < i → ¬ ptn[j]! > level) (fun i => n - i) 0
    case start => exact ⟨SameFn.refl _, ⟨_, ‹_›⟩, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    case pass =>
      rintro i A₁ M₁ ⟨hA, ⟨cs, hF₁⟩, hin, hlo⟩ hI ih
      have hAr₁ := (hAr.of_blocks (m' := VerifiedCC.Logic.VCG.addCons m cs) (by simp) (by simp)).ofFr hF₁
      obtain hi | hi : i < n ∨ i = n := by omega
      · unfold tcB.L633_2 at hI ⊢
        apply reach_forC hIK ?hv hI ?ht ?hf
        case hv => c_val
        case ht =>
          intro M₂ ho hx hI₂
          obtain ⟨cs', hF₂⟩ := hF₁.observed ho
          rw [VerifiedCC.Logic.VCG.addCons_addCons] at hF₂
          have hin' : (i : Int) < n := by omega
          simp [cmpNum, hin'] at hx
          have hc : ¬ ptn[i]! > level := fun h =>
            absurd ((hpa.gt_iff hlev hli (by rw [hPC.1]; exact hi)).2 h) (by rw [List.getD_eq_getElem?_getD]; omega)
          c_vcg
          all_goals first | exact fun b hb => by simpa using hK b hb | skip
          refine ih (i + 1) _ _ ⟨hA, ⟨_, by simpa using ‹FrB true L (VerifiedCC.Logic.VCG.addCons m (cs' ++ cs)) _ _ _›⟩,
            by omega, fun j hj => ?_⟩ (by omega) ‹_›
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hlo j hj
          · exact hc
        case hf =>
          intro M₂ ho hx hI₂
          obtain ⟨cs', hF₂⟩ := hF₁.observed ho
          rw [VerifiedCC.Logic.VCG.addCons_addCons] at hF₂
          have hin' : (i : Int) < n := by omega
          simp [cmpNum, hin'] at hx
          have hc : ptn[i]! > level :=
            (hpa.gt_iff hlev hli (by rw [hPC.1]; exact hi)).1 (by rw [List.getD_eq_getElem?_getD]; omega)
          c_vcg
          all_goals first | exact fun b hb => by simpa using hK b hb | skip
          tc_scanExit
          rw [targetcell_deep ctx lab ptn level 100 hint hnh hnl hPC.1 hin hlo (.inr hc)]
          have hne : (i : Int) ≠ n := by omega
          simp [cmpNum, hne, Nat.ne_of_lt hi]
      · have hi' := hi.symm
        subst hi'
        unfold tcB.L633_2 at hI ⊢
        apply reach_forC hIK ?hv hI ?ht ?hf
        case hv =>
          apply cv_logAnd0'
          · c_val
          · simp [cmpNum]
        case ht =>
          intro M₂ ho hx hI₂
          exfalso; simp [cmpNum] at hx
        case hf =>
          intro M₂ ho hx hI₂
          obtain ⟨cs', hF₂⟩ := hF₁.observed ho
          rw [VerifiedCC.Logic.VCG.addCons_addCons] at hF₂
          c_vcg
          all_goals first | exact fun b hb => by simpa using hK b hb | skip
          tc_scanExit
          rw [targetcell_deep ctx lab ptn level 100 hint hnh hnl hPC.1 (Nat.le_refl _) hlo (.inl rfl)]
          simp [cmpNum]))

set_option hygiene false in
/-- At or below `tc_level`: `return bestcell(…)`. -/
macro "tc_best" : tactic => `(tactic| (
    unfold tcB.L630 at *
    have hS := hFresh
    unfold ASpecD at hS
    have hnh : ¬ (hint ≥ 0 ∧ ptn[hint.toNat]! > level ∧ (hint == 0 ∨ ptn[hint.toNat - 1]! ≤ level)) := fun hc => by
      have h := (hint_cond_iff hpa hlev hli hh1 hsz).2 hc
      rw [hgv] at h
      first | omega | exact h.2.2 (‹0 ≤ _ → _› h.1 h.2.1) | (simp at h; exact (Int.not_lt.2 ‹_›) h)
    have hl100 : level ≤ 100 := by omega
    have hbl : ∀ b, b < m.next → M_2.blocks b = m.blocks b := fun b hb => hF_1.base.chain.blocks_lt hb
    have hch : SameChoice m M_2 := ⟨hF_1.base.chain.choice.1, hF_1.base.chain.choice.2⟩
    have hnx : m.next ≤ M_2.next := hF_1.base.chain.next_le
    have hg0 : 0 < n := by obtain ⟨i, hi, -⟩ := hex; omega
    obtain ⟨wsg, hwsg, -⟩ := hRows.2 0 (by rw [hRows.1]; exact hg0)
    have hLg := hwsg.1
    obtain ⟨csl, hcsl, -⟩ := id hLab
    have hLl := hcsl.1
    have hLp := hpC.1
    have hbg := LiveAt.lt hfr hLg
    have hblb := LiveAt.lt hfr hLl
    have hbpt := LiveAt.lt hfr hLp
    obtain ⟨blkb, hb1, hb2, hb3⟩ := id hfnB
    have hbB := lt_of_some hfr hb1
    refine reach_vcg_retCallG (sym := "bestcell") (bg := S.blk uNaugraph "bestcell")
      (vs := [pb bg, pb bl, pb bpt, iv level, iv 100, iv (mw n), iv n])
      (hF := hF_1) (hS := hS) (hstk := hstk) (hk := ?cok)
      (hIK := hIK) (hK := ?cK) (hI := by assumption) (hpre := ?cpre) (hint := ?cint) (hfs := ?cfn) (hv := ?cargs)
      (bs := dynBlocks S n d ++ []) (hPK := ?cPK) (h := ?cnext)
    case cargs =>
      show argVals _ _ [_, _, _, _, _, _, _] = _
      refine argVals_cons' (argVal_of_ptrVal ((ptrVal_pconv (by c_val)).trans (castPtr_addsQuals (by decide +kernel))))
        (argVals_cons' (argVal_of_ptrVal ((ptrVal_pconv (by c_val)).trans (castPtr_addsQuals (by decide +kernel))))
        (argVals_cons' (argVal_of_ptrVal ((ptrVal_pconv (by c_val)).trans (castPtr_addsQuals (by decide +kernel))))
        (argVals_cons' (argVal_of_pureVal (by c_val))
        (argVals_cons' (argVal_of_pureVal (by c_val)) (argVals_cons' (argVal_of_pureVal (by c_val))
        (argVals_cons' (argVal_of_pureVal (by c_val)) rfl))))))
    case cfn =>
      have hr : L.resolve uNaugraph "bestcell" = some (S.blk uNaugraph "bestcell") :=
        S.resolves _ _ _ rfl (.inl (by decide +kernel))
      have hloc : VerifiedCC.Logic.locVal ⟨L, bindFrom (bindFrom (Act.start uNaugraph (fd uNaugraph "targetcell")
          (fb uNaugraph "targetcell")) ["g", "lab", "ptn", "level", "tc_level", "digraph", "hint", "m", "n"] m.next)
          ["i"] M'.next⟩ M_2 (.mk (.var (.global "bestcell")) tcB.ty2 .lvalue (p 40)) =
          some (.blk (S.blk uNaugraph "bestcell") 0 .whole) := by
        simp only [VerifiedCC.Logic.locVal, refBlock]; rw [show (bindFrom (bindFrom (Act.start uNaugraph
          (fd uNaugraph "targetcell") (fb uNaugraph "targetcell")) ["g", "lab", "ptn", "level", "tc_level", "digraph",
          "hint", "m", "n"] m.next) ["i"] M'.next).unit = uNaugraph from rfl]; simp [hr]
      exact .dsrc (.inl ⟨_, _, _, rfl⟩) hloc (.src (good_of_locVal hloc))
    case cK => exact fun b hb => by simpa using hK b hb
    case cint => rintro w log' M' ⟨-, d', -, -, -, -, hr, -⟩; exact ⟨_, hr⟩
    case cPK => rintro w log' M' ⟨-, d', -, -, -, -, -, ⟨cs, hcf⟩⟩; exact ⟨cs, keepsOn_of_callFrame hcf⟩
    case cok =>
      have h2n : L.units[2]? = some naugraph := S.units _ _ rfl
      have e2 : L.enumInt 2 = enumKind naugraph.enums := funext fun e => by
        simp [Linked.enumInt, Linked.enums, h2n]
      refine ⟨⟨S.defn _ _ _ rfl (by decide +kernel), by decide +kernel, ?_, by decide +kernel, ?_, hnr⟩,
        ?_, ?_, hF_1.base.ok, ⟨blkb, (hbl _ hbB).trans hb1, hb2, hb3⟩, ?_⟩
      · refine Linked.compatTy_none ?_
        show tyCompatIn _ (L.enumRel 2 2) _ _ = true
        simp only [Linked.enumRel, Linked.enums, h2n, e2, ↓reduceIte]
        decide +kernel
      · show retInMem L.target (L.comps 2) (L.enums 2) _ = false
        simp only [Linked.comps, Linked.enums, hT, h2n]
        decide +kernel
      · rw [hT]
        refine .ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl) (.ptr (PtrParam.x86 rfl rfl rfl)
          (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_
          (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_
          (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_
          (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_ .nil))))))
        all_goals simp only [Fits, ↓reduceIte, mw, TrackerTheorems.Graphs.words]; omega
      · refine argsOK_none (u₁ := 2) (u₂ := 2) ?_ ?_
        · simp only [Linked.enumRel, Linked.enums, h2n, e2, ↓reduceIte, List.toList_toArray, List.map_cons, List.map_nil,
            Ast.Expr.ty]
          decide +kernel
        · simp only [List.length_map, Array.length_toList, List.length_cons, List.length_nil]
          decide +kernel
      · have hal : ∀ x sz al, LiveAt m x sz al → M_2.isAlive x := fun x sz al hl => by
          obtain ⟨blk, h1, h2, -⟩ := liveAt_of_blocks (hbl x (LiveAt.lt hfr hl)) hl; exact ⟨blk, h1, h2⟩
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hal _ _ _ hLg
        · exact hal _ _ _ hLl
        · exact hal _ _ _ hLp
        all_goals simp [Passable, Val.Indet, iv]
    case cpre =>
      have hbs : ∀ b ∈ constBlocks S, M_2.blocks b = m.blocks b := fun b hb => hbl b (hAT.2.1 b hb)
      have hAT2 := allTables_of_blocks hfr hbl hnx hAT
      have hdb : ∀ x ∈ dynBlocks S n d, M_2.blocks x = m.blocks x := fun x hx => hbl x (hDynLt x hx)
      exact ⟨hAT2, ⟨hAT2, ⟨⟨_, rfl, .inl rfl⟩, ⟨_, rfl, .inl rfl⟩, ⟨_, rfl, .inl rfl⟩, rfl, rfl, rfl, rfl, trivial⟩,
        by unfold nMax; exact hn, rowsAt_of_blocks (hbl _ hbg) hRows, natsAt_of_blocks (hbl _ hblb) hLab,
        ⟨cp, cellsAt_of_blocks (hbl _ hbpt) hpC, hpa⟩, hlev, hinf, hPerm, hPC, hOut⟩,
        dynsAt_of_blocks hch hdb hDA, hDR, writes_of_blocks hdb hWr,
        fun b hb => Nat.lt_of_lt_of_le (hDynLt b hb) hnx, fun b hb => Nat.lt_of_lt_of_le (hSLt b hb) hnx⟩
    case cnext =>
      intro z log' Mc cs hpo hC hF' hI'
      obtain ⟨⟨evs, hlog, hq⟩, d', hD', hN', hW', hFr', hr, -⟩ := hpo
      obtain ⟨m₁, -, -, hKO, hF₂⟩ := hF_1.overwrite_keepOn hC (fun s hs hm => by
        obtain ⟨c', k', hck, h1, -⟩ := hF_1.base.live s hs
        have h2 : m.next ≤ c' := (hF_1.base.chain.bounds c' k' hck).1
        have h3 : s.b < m.next := hDynLt _ (by simpa using hm)
        exact absurd (Nat.le_trans h2 h1) (Nat.not_le.2 h3)) hF'.base.ok hfr
      obtain ⟨hkp, hok'⟩ := hF₂.ret (k := Cont.seq [] (Cont.endBlock (List.range' M'.next 1)
        (Cont.endBlock (List.range' m.next 9) Cont.stop))) (by simp [Cont.scopes, scopes])
      have hKH := KeepsB.true_iff.mp hkp
      obtain ⟨cs0, hc0⟩ := LvccNautyProofs.C.CallFrameSteps.sco_addCons
        (ChangesOnly.refl hfr (dynBlocks S n d ++ [])) h
      have ktr := VerifiedCC.Logic.KeepsOn.trans (keepsOn_of_callFrame hc0) hKO
      have hCO := sco_keepsH (LvccNautyProofs.C.CallFrameSteps.sco_mono (bs' := dynBlocks S n d ++ [])
        ⟨_, callFrame_of_keepsOn ktr⟩ fun b hb => (List.mem_append.1 hb).elim id id) hKH
      have hb1 : m.next ≤ M'.next ∧ M'.next + 1 ≤ M_2.next := hF_1.base.chain.bounds M'.next 1 (by simp [bounds])
      have hb2 : m.next ≤ m.next ∧ m.next + 9 ≤ M_2.next := hF_1.base.chain.bounds m.next 9 (by simp [bounds])
      have hks : ∀ x ∈ dynBlocks S n d', x ∉ Cont.scopes (Cont.seq [] (Cont.endBlock (List.range' M'.next 1)
          (Cont.endBlock (List.range' m.next 9) Cont.stop))) := fun x hx hm => by
        simp only [Cont.scopes, List.mem_append, List.mem_range'_1, List.append_nil, List.not_mem_nil,
          or_false] at hm
        rcases dynBlocks_fresh hFr' x hx with h' | h'
        · have h4 : x < m.next := hDynLt x h'
          rcases hm with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · exact Nat.lt_irrefl x (Nat.lt_of_lt_of_le h4 (Nat.le_trans hb1.1 a1))
          · exact Nat.lt_irrefl x (Nat.lt_of_lt_of_le h4 a1)
        · rcases hm with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · exact Nat.lt_irrefl x (Nat.lt_of_lt_of_le a2 (Nat.le_trans hb1.2 h'))
          · exact Nat.lt_irrefl x (Nat.lt_of_lt_of_le a2 (Nat.le_trans hb2.2 h'))
      obtain ⟨hD2, hW2⟩ := dyns_freeAll hks hD' hW'
      refine hk _ _ _ _ _ hI' rfl rfl hok' ⟨⟨evs, hlog, hq⟩, d', hD2, hN', hW2, hFr'.mono hnx, ?_, hCO⟩
      rw [hr, targetcell_best ctx lab ptn level 100 hint hnh hl100]))

set_option maxHeartbeats 2000000 in
/-- **`targetcell` meets `TargetcellSpec`** (tcLevel 100, `digraph` 0), on literal
arguments, `bestcell`'s specification a hypothesis (`hFresh`). The scratch
blocks below `next` (`hDynLt`, v17 item 7) and `FreshDyns` (item 8) are
`ASpecD`'s; the extra premises are the Pre conjunct `FnBlock` of `bestcell`
(item 1) and `hnr` (item 9). The Pre's last conjunct, the pointer arguments
apart from the dyn blocks, is item (f) (pending batch); it passes to `bestcell`. -/
theorem targetcellASpec_blk {L : Linked} (S : NautyLink L) {E : EnvSpec} {I W : State × List Event → Prop}
    (hI : IFits S I) (n inf : Nat) (ctx : Ctx n) (lab ptn : Array Nat) (level : Nat) (hint : Int)
    (bg bl bpt : BlockId) (d : Dyns)
    (hnr : ¬ L.NoreturnFn (fd uNaugraph "bestcell"))
    (hFresh : ASpecD S E I W uNaugraph (fd uNaugraph "bestcell") (fb uNaugraph "bestcell") n d
      (fun args m => AllTables S m ∧ ArgsAre m args [pb bg, pb bl, pb bpt, iv level, iv 100, iv (mw n), iv n] ∧
        n ≤ nMax ∧ RowsAt m n bg 0 ctx.g ∧ NatsAt m bl 0 lab ∧ PtnAt m inf bpt 0 ptn ∧ level < inf ∧ inf ≤ n + 2 ∧
        IsPerm n lab ∧ PtnClosed n ptn level ∧ ∀ b ∈ [bg, bl, bpt], b ∉ dynBlocks S n d)
      (fun d' _ m r M => r = iv (bestcell ctx lab ptn level) ∧ ChangesOnly m M (dynBlocks S n d ++ []))) :
    ASpecD S E I W uNaugraph (fd uNaugraph "targetcell") (fb uNaugraph "targetcell") n d
      (fun args m => args = [pb bg, pb bl, pb bpt, iv level, iv 100, iv 0, iv hint, iv (mw n), iv n] ∧
        FnBlock m (S.blk uNaugraph "bestcell") uNaugraph "bestcell" ∧
        AllTables S m ∧ ArgsAre m args [pb bg, pb bl, pb bpt, iv level, iv 100, iv 0, iv hint, iv (mw n), iv n] ∧ n ≤ nMax ∧
        RowsAt m n bg 0 ctx.g ∧ NatsAt m bl 0 lab ∧ PtnAt m inf bpt 0 ptn ∧ level < inf ∧ inf ≤ n + 2 ∧ -1 ≤ hint ∧ hint < n ∧
        IsPerm n lab ∧ PtnClosed n ptn level ∧ (∃ i, i < n ∧ ptn[i]! > level) ∧
        ∀ b ∈ [bg, bl, bpt], b ∉ dynBlocks S n d)
      (fun d' _ m r M => r = iv (targetcell ctx lab ptn level 100 hint) ∧ ChangesOnly m M (dynBlocks S n d ++ [])) := by
  obtain ⟨Kp, hIK, hKc, -⟩ := hI
  rintro log Q m stk args hstk hIe hok ⟨hAT, ⟨rfl, hfnB, -, -, hn, hRows, hLab, ⟨cp, hpC, hpa⟩, hlev, hinf, hh1, hh2, hPerm, hPC, hex, hOut⟩,
    hDA, hDR, hWr, hDynLt, hSLt⟩ hk
  have hfr : Mem.Fresh m := hok.fresh
  unfold nMax at hn
  unfold VerifiedCC.Logic.VCG.entryState at hIe ⊢
  rw [tc_size, tc_names] at hIe ⊢
  refine reach_vcg_entryH (xs := ["g", "lab", "ptn", "level", "tc_level", "digraph", "hint", "m", "n"])
    (ls := [.ptr, .ptr, .ptr, .int 4 true 4, .int 4 true 4, .int 4 true 4, .int 4 true 4, .int 4 true 4, .int 4 true 4])
    hok rfl rfl (by decide) ?hp hIe (fun M' hAt hF hI' => ?_)
  case hp =>
    have hT : L.target = .x86_64_linux := S.target
    refine ParamsOK.consPtr ?p1 ?v1 (ParamsOK.consPtr ?p2 ?v2 (ParamsOK.consPtr ?p3 ?v3 (ParamsOK.consInt ?p4 ?x4 ?v4
      (ParamsOK.consInt ?p5 ?x5 ?v5 (ParamsOK.consInt ?p6 ?x6 ?v6 (ParamsOK.consInt ?p7 ?x7 ?v7
      (ParamsOK.consInt ?p8 ?x8 ?v8 (ParamsOK.consInt ?p9 ?x9 ?v9 ParamsOK.nil'))))))))
    case x4 => show Fits true 4 ((level : Nat) : Int); simp only [Fits, ↓reduceIte]; omega
    case x5 => show Fits true 4 (100 : Int); simp only [Fits, ↓reduceIte]; omega
    case x6 => show Fits true 4 (0 : Int); simp only [Fits, ↓reduceIte]; omega
    case x7 => show Fits true 4 hint; simp only [Fits, ↓reduceIte]; omega
    case x8 => show Fits true 4 (mw n); simp only [Fits, ↓reduceIte, mw, TrackerTheorems.Graphs.words]; omega
    case x9 => show Fits true 4 ((n : Nat) : Int); simp only [Fits, ↓reduceIte]; omega
    all_goals c_side
  obtain ⟨p, hp⟩ := tcB.eq
  rw [hp] at hI' ⊢
  have hT : L.target = .x86_64_linux := S.target
  have hK : ∀ b, Kp b → b < m.next := fun b hb => hAT.2.1 b (hKc b hb)
  have hlt : ∀ {c blk}, m.blocks c = some blk → c < m.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hfr _ h'] at h; cases h
  obtain ⟨blkp, hbkp, -⟩ := hpC.1
  have hlen : cp.length = n := by rw [hpa.1, hPC.1]
  have hAr := VerifiedCC.Logic.VCG.CellsAt.intsAt hpC (hlt hbkp)
  rw [hlen] at hAr
  have hli : (level : Int) < nautyInfinity := by simp only [nautyInfinity]; omega
  have hsz : hint < (ptn.size : Int) := by rw [hPC.1]; exact hh2
  generalize hgv : hint = hv at hF
  have hnew : ∀ s ∈ flat [⟨m.next, 9, namedSlots ["g", "lab", "ptn", "level", "tc_level", "digraph", "hint", "m", "n"]
      [pb bg, pb bl, pb bpt, iv level, iv 100, iv 0, iv hv, iv (mw n), iv n]
      [.ptr, .ptr, .ptr, .int 4 true 4, .int 4 true 4, .int 4 true 4, .int 4 true 4, .int 4 true 4, .int 4 true 4]
      m.next⟩], s.x ∉ #["i"].toList := by
    intro s hs; simp [flat, namedSlots] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain rfl | rfl | hpos : hv = -1 ∨ hv = 0 ∨ 0 < hv := by omega
  all_goals c_vcg
  case inr.inr.h.h.h.h.ht.h => tc_hint
  case inr.inl.h.h.h.h.ht.h => tc_hint
  case inr.inr.h.h.h.h.hf.hf.h.h.h.h.h.h => tc_deep hv
  case inr.inl.h.h.h.h.hf.hf.h.h.h.h.h.h => tc_deep 0
  case inl.h.h.h.h.hf.hf.h.h.h.h.h.h => tc_deep (-1)
  case inr.inr.h.h.h.h.hf.ht => tc_best
  case inr.inl.h.h.h.h.hf.ht => tc_best
  case inl.h.h.h.h.hf.ht => tc_best

/-- info: 'LvccNautyProofs.Spec.targetcellASpec_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms targetcellASpec_blk

end LvccNautyProofs.Spec

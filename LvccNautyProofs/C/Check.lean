/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Specs
import TrackerTheorems.VCG.ReachEngines

/-!
# `nautil_check` and `naugraph_check` on `Reach` (nautil.c:696-723, naugraph.c:688-715)

`CheckSpec` for both units. With the arguments nauty passes (`WORDSIZE`
64 and `NAUTYVERSIONID`), every test is false, so the `fprintf`/`exit`
branches are never entered: `c_vcg` drops them from the pure tests' values.
The parameters' frame comes from `reach_vcg_entry`, applied by hand with
the parameters' `ParamsOK`. The body then falls off its end, which is
`return;` (`only_nullStop`), and its frame's `Fr.ret` gives the post.
-/

namespace LvccNautyProofs.C.Check
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs LvccNautyProofs.Spec

c_body nuChk := (fb uNautil "nautil_check").body
c_body ngChk := (fb uNaugraph "naugraph_check").body

/-- Integer templates are the arguments themselves (v8's `ArgsAre`). -/
theorem argsAre_ints {m : Mem} : ∀ {args : List Val} {xs : List Int}, ArgsAre m args (xs.map .int) → args = xs.map .int
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [ArgsAre] at h
  | _ :: _, [], h => by simp [ArgsAre] at h
  | a :: as, x :: xs, h => by
    simp only [List.map_cons, ArgsAre] at h
    obtain ⟨h1, h2⟩ := h
    simp only [ArgIs] at h1
    rw [h1, argsAre_ints h2]; rfl

/-- **`nautil_check` meets `CheckSpec`.** -/
theorem nautilCheck {L : Linked} (S : NautyLink L) (E : EnvSpec) (I W : State × List Event → Prop) (n : Nat)
    (hIF : IFits S I) : CheckSpec S E I W uNautil "nautil_check" n := by
  obtain ⟨K, hIK, -, -⟩ := hIF
  intro log Q m stk args hInt hI hok hPre hk
  obtain ⟨-, hArgs, -, hnM⟩ := hPre
  have e := argsAre_ints (m := m) (args := args) (xs := [64, mw n, n, nautyVersionId]) hArgs
  subst e
  obtain ⟨p, hp⟩ := nuChk.eq
  unfold VCG.entryState at hI ⊢
  have hps : (fb uNautil "nautil_check").params.size = 4 := by rfl
  have hnm : VCG.paramNames (fb uNautil "nautil_check") = ["wordsize", "m", "n", "version"] := by rfl
  rw [hps, hnm] at hI ⊢
  rw [hp] at hI ⊢
  have hT : L.target = .x86_64_linux := S.target
  refine reach_vcg_entry (xs := ["wordsize", "m", "n", "version"]) (ls := [.int 4 true 4, .int 4 true 4, .int 4 true 4, .int 4 true 4]) hok rfl rfl (by decide) ?hpo hI ?hb
  case hpo =>
    refine ParamsOK.consInt (hT ▸ IntParam.x86' rfl rfl rfl rfl) ?_ ?_
      (ParamsOK.consInt (hT ▸ IntParam.x86' rfl rfl rfl rfl) ?_ ?_
      (ParamsOK.consInt (hT ▸ IntParam.x86' rfl rfl rfl rfl) ?_ ?_
      (ParamsOK.consInt (hT ▸ IntParam.x86' rfl rfl rfl rfl) ?_ ?_ ParamsOK.nil')))
    all_goals first
      | (simp only [VerifiedCC.Logic.declVol, bindFrom_localVar]; rfl)
      | (have := hnM; unfold TrackerTheorems.NautyCanonIO.nMax at this
         simp only [Fits, mw, TrackerTheorems.Graphs.words, nautyVersionId, ite_true]; omega)
  case hb =>
    intro M _ hF hI'
    c_vcg
    refine reach_nullEnd hIK (by assumption) fun hI₂ => Only.reachSame hIK only_nullStop rfl rfl hI₂ fun hI₃ => ?_
    obtain ⟨hKp, hOKp⟩ := hF.ret (k := .endBlock (List.range' m.next 4) .stop) (by simp [Cont.scopes, scopes])
    exact hk .stop _ _ .void log hI₃ rfl rfl (by simpa [Mem.freeAll, Cont.scopes] using hOKp)
      ⟨rfl, rfl, ChangesOnly.of_keeps (by simpa [Mem.freeAll, Cont.scopes] using hKp) _,
        ChoicesUp.of_keeps (by simpa [Mem.freeAll, Cont.scopes] using hKp)⟩

/-- **`naugraph_check` meets `CheckSpec`.** -/
theorem naugraphCheck {L : Linked} (S : NautyLink L) (E : EnvSpec) (I W : State × List Event → Prop) (n : Nat)
    (hIF : IFits S I) : CheckSpec S E I W uNaugraph "naugraph_check" n := by
  obtain ⟨K, hIK, -, -⟩ := hIF
  intro log Q m stk args hInt hI hok hPre hk
  obtain ⟨-, hArgs, -, hnM⟩ := hPre
  have e := argsAre_ints (m := m) (args := args) (xs := [64, mw n, n, nautyVersionId]) hArgs
  subst e
  obtain ⟨p, hp⟩ := ngChk.eq
  unfold VCG.entryState at hI ⊢
  have hps : (fb uNaugraph "naugraph_check").params.size = 4 := by rfl
  have hnm : VCG.paramNames (fb uNaugraph "naugraph_check") = ["wordsize", "m", "n", "version"] := by rfl
  rw [hps, hnm] at hI ⊢
  rw [hp] at hI ⊢
  have hT : L.target = .x86_64_linux := S.target
  refine reach_vcg_entry (xs := ["wordsize", "m", "n", "version"]) (ls := [.int 4 true 4, .int 4 true 4, .int 4 true 4, .int 4 true 4]) hok rfl rfl (by decide) ?hpo hI ?hb
  case hpo =>
    refine ParamsOK.consInt (hT ▸ IntParam.x86' rfl rfl rfl rfl) ?_ ?_
      (ParamsOK.consInt (hT ▸ IntParam.x86' rfl rfl rfl rfl) ?_ ?_
      (ParamsOK.consInt (hT ▸ IntParam.x86' rfl rfl rfl rfl) ?_ ?_
      (ParamsOK.consInt (hT ▸ IntParam.x86' rfl rfl rfl rfl) ?_ ?_ ParamsOK.nil')))
    all_goals first
      | (simp only [VerifiedCC.Logic.declVol, bindFrom_localVar]; rfl)
      | (have := hnM; unfold TrackerTheorems.NautyCanonIO.nMax at this
         simp only [Fits, mw, TrackerTheorems.Graphs.words, nautyVersionId, ite_true]; omega)
  case hb =>
    intro M _ hF hI'
    c_vcg
    refine reach_nullEnd hIK (by assumption) fun hI₂ => Only.reachSame hIK only_nullStop rfl rfl hI₂ fun hI₃ => ?_
    obtain ⟨hKp, hOKp⟩ := hF.ret (k := .endBlock (List.range' m.next 4) .stop) (by simp [Cont.scopes, scopes])
    exact hk .stop _ _ .void log hI₃ rfl rfl (by simpa [Mem.freeAll, Cont.scopes] using hOKp)
      ⟨rfl, rfl, ChangesOnly.of_keeps (by simpa [Mem.freeAll, Cont.scopes] using hKp) _,
        ChoicesUp.of_keeps (by simpa [Mem.freeAll, Cont.scopes] using hKp)⟩

end LvccNautyProofs.C.Check

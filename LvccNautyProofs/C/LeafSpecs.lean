/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.BreakoutBody
import LvccNautyProofs.C.LongpruneBody
import LvccNautyProofs.C.CheapBody
import LvccNautyProofs.C.OrbjoinBody
import LvccNautyProofs.C.FmptnBody

/-!
# nautil.c's and naugraph.c's leaves meet their `OSpec`s, on literal arguments

Each wrapper is the Spec's Pre and Post with one more Pre conjunct, the
arguments exactly the templates (`args = [pb b, …]`), as
`nextelementOSpec_blk`: the entry by `reach_vcg_entry` (the parameters'
frame, `ParamsOK` by `c_side`, the `int`s' `Fits` by `omega`), the body
proof, and the fall off the end by `only_nullStop`. The Spec's `PtrTo`
arguments (an `.amb` pointer, one `norm`-equal to the template) are a later
step, through `reach_ofView`.

* `shortpruneOSpec_blk`: `ShortpruneSpec`.
* `longpruneOSpec_blk`: `LongpruneSpec` with `LiveObj m bw 0` (the v17
  conjunct proposed for an empty store, a premise here until v17).
* `breakoutOSpec_blk`: `BreakoutSpec`; `lab` by `IntArr.eq_cl`, `ptn` by
  `PtnArr.set`, the result by `breakout_eq`.
* `cheapautomOSpec_blk`: `CheapautomSpec`; the C test on `ptn` by `PtnArr.cmp`.
* `orbjoinOSpec_blk`: `OrbjoinSpec`, under the body's named premise
  `IteAsgLtRule`.
* `fmptnOSpec_blk`: `FmptnSpec` with `8 ∣ ofix ∧ 8 ∣ omcr` (the v17 conjunct
  proposed), under the body's named premise `IteIdxRule`.

The `void` leaves' Posts (shortprune, longprune, breakout, fmptn) add that the
function returns no value (`r = .void`), which a caller's `reach_vcg_callGStmt` asks.

`cheapBody` and `orbjoinBody` return a value: their continuations now carry
the activation's unit (`a'.unit = u`), as `OpenSpec`'s does.

Built on scratch pin lvcc `0f1fbdea`.
-/

namespace LvccNautyProofs.Spec
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs.C.CallFrameSteps
open Hex.GraphIso.Nauty TrackerTheorems.NautyCanonIO
open VerifiedCC.Logic.VCG.Examples (bitN)

theorem sp_size : (fb uNautil "shortprune").params.size = 3 := by decide

/-- **`shortprune` meets its `OSpec` on literal arguments**: `ShortpruneSpec`'s
Pre and Post, the arguments exactly the templates. -/
theorem shortpruneOSpec_blk {L : Linked} (S : NautyLink L) {E : EnvSpec} {I W : State × List Event → Prop}
    (hI : IFits S I) (n : Nat) (s1 s2 : VSet n) (b1 b2 : BlockId) (o2 : Nat) :
    OSpec (L := L) E I W uNautil (fd uNautil "shortprune") (fb uNautil "shortprune")
      (fun args m => args = [pb b1, .ptr (.blk b2 o2 .whole), iv (mw n)] ∧ AllTables S m ∧
        ArgsAre m args [pb b1, .ptr (.blk b2 o2 .whole), iv (mw n)] ∧ n ≤ nMax ∧ SetAt m n b1 0 s1 ∧
        SetAt m n b2 o2 s2 ∧ Writes S m [b1] ∧ b1 ≠ b2)
      (fun _ m r M => SetAt M n b1 0 (s1.inter s2) ∧ ChangesOnly m M [b1] ∧ r = .void) := by
  obtain ⟨Kp, hIK, hKc, -⟩ := hI
  rintro log Q m stk args - hIe hok ⟨rfl, hAT, -, hn, ⟨a, hC1, hr1⟩, ⟨bw, hC2, hr2⟩, hWr, h12⟩ hk
  have hfr : Mem.Fresh m := hok.fresh
  have hlt : ∀ {c blk}, m.blocks c = some blk → c < m.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hfr _ h'] at h; cases h
  obtain ⟨blk1, hbk1, -⟩ := hC1.1
  obtain ⟨blk2, hbk2, -⟩ := hC2.1
  have hw1 : 1 ≤ TrackerTheorems.Graphs.words n := by unfold TrackerTheorems.Graphs.words; omega
  have hw3 : TrackerTheorems.Graphs.words n < 2 ^ 31 := by unfold nMax at hn; unfold TrackerTheorems.Graphs.words; omega
  unfold VerifiedCC.Logic.VCG.entryState at hIe ⊢
  rw [sp_size, C.Shortprune.sp_names] at hIe ⊢
  refine reach_vcg_entry (xs := ["set1", "set2", "m"]) (ls := [.ptr, .ptr, .int 4 true 4]) hok rfl rfl (by decide)
    ?hp hIe (fun M' _ hF hI' => ?_)
  case hp =>
    have hT : L.target = .x86_64_linux := S.target
    have hw4 : ((TrackerTheorems.Graphs.words n : Nat) : Int) < 2 ^ 31 := by exact_mod_cast hw3
    refine ParamsOK.consPtr ?p1 ?v1 (ParamsOK.consPtr ?p2 ?v2 (ParamsOK.consInt ?p3 ?x3 ?v3 ParamsOK.nil'))
    case x3 => show Fits true 4 ((TrackerTheorems.Graphs.words n : Nat) : Int); simp only [Fits, ↓reduceIte]; omega
    all_goals c_side
  obtain ⟨p, hp⟩ := C.Shortprune.spB.eq
  rw [hp] at hI' ⊢
  have hnK : ¬ Kp b1 := fun h => (hWr b1 (by simp)).2 (hKc b1 h)
  refine C.Shortprune.shortpruneBody S.target hIK m M' log stk (fun b hb => hAT.2.1 b (hKc b hb)) hF hC1 hC2 hr1 hr2
    rfl hw3 (hWr b1 (by simp)).1 (Nat.le_refl _) (hlt hbk1) (hlt hbk2) (Ne.symm h12) hnK hfr ?_ p hI'
  intro a' M₂ hfn hu hc hSet hok₂ hI₂
  refine Only.reachSame hIK only_nullStop rfl rfl hI₂ fun hI₃ => ?_
  exact hk .stop M₂ a' .void log hI₃ hfn hu (by simpa [Cont.scopes, Mem.freeAll] using hok₂)
    (by simp only [Cont.scopes, Mem.freeAll]; exact ⟨trivial, hSet, hc, trivial⟩)

/-- info: 'LvccNautyProofs.Spec.shortpruneOSpec_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shortpruneOSpec_blk

theorem lp_size : (fb uNautil "longprune").params.size = 5 := by decide

/-- **`longprune` meets its `OSpec` on literal arguments**: `LongpruneSpec`'s
Pre and Post, the arguments exactly the templates, and `bw` a live object
(`LiveObj m bw 0`, the v17 conjunct proposed for an empty store: `bottom <
top` compares pointers into `bw`). -/
theorem longpruneOSpec_blk {L : Linked} (S : NautyLink L) {E : EnvSpec} {I W : State × List Event → Prop}
    (hI : IFits S I) (n : Nat) (tcell fixedpts : VSet n) (autos : Array (VSet n × VSet n)) (bt bf bw : BlockId) :
    OSpec (L := L) E I W uNautil (fd uNautil "longprune") (fb uNautil "longprune")
      (fun args m => args = [pb bt, pb bf, pb bw,
          .ptr (.blk bw (8 * 2 * TrackerTheorems.Graphs.words n * autos.size) .whole), iv (mw n)] ∧
        LiveObj m bw 0 ∧ AllTables S m ∧
        ArgsAre m args [pb bt, pb bf, pb bw, .ptr (.blk bw (8 * 2 * TrackerTheorems.Graphs.words n * autos.size) .whole),
          iv (mw n)] ∧ n ≤ nMax ∧ SetAt m n bt 0 tcell ∧ SetAt m n bf 0 fixedpts ∧ StoreAt m n bw autos ∧
        autos.size ≤ 500 ∧ Writes S m [bt, bf] ∧ bt ≠ bf ∧ bt ≠ bw)
      (fun _ m r M => SetAt M n bt 0 (longprune tcell fixedpts autos) ∧ ChangesOnly m M [bt, bf] ∧ r = .void) := by
  obtain ⟨Kp, hIK, hKc, -⟩ := hI
  rintro log Q m stk args - hIe hok ⟨rfl, hlv, hAT, -, hn, ⟨tw, hCt, hrt⟩, ⟨fx, hCf, hrf⟩, hSt, -, hWr, htf, htw⟩ hk
  have hfr : Mem.Fresh m := hok.fresh
  have hlt : ∀ {c blk}, m.blocks c = some blk → c < m.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hfr _ h'] at h; cases h
  obtain ⟨blkt, hbkt, -⟩ := hCt.1
  obtain ⟨blkf, hbkf, -⟩ := hCf.1
  obtain ⟨blkw, hbkw, -⟩ := id hlv
  have hw1 : 1 ≤ TrackerTheorems.Graphs.words n := by unfold TrackerTheorems.Graphs.words; omega
  have hw3 : TrackerTheorems.Graphs.words n < 2 ^ 31 := by unfold nMax at hn; unfold TrackerTheorems.Graphs.words; omega
  obtain ⟨ps, hpl, hpr, hpw⟩ := LvccNautyProofs.StoreAt.pairs hSt
  unfold VerifiedCC.Logic.VCG.entryState at hIe ⊢
  rw [lp_size, C.Longprune.lp_names] at hIe ⊢
  refine reach_vcg_entry (xs := ["tcell", "fix", "bottom", "top", "m"]) (ls := [.ptr, .ptr, .ptr, .ptr, .int 4 true 4])
    hok rfl rfl (by decide) ?hp hIe (fun M' _ hF hI' => ?_)
  case hp =>
    have hT : L.target = .x86_64_linux := S.target
    refine ParamsOK.consPtr ?p1 ?v1 (ParamsOK.consPtr ?p2 ?v2 (ParamsOK.consPtr ?p3 ?v3 (ParamsOK.consPtr ?p4 ?v4
      (ParamsOK.consInt ?p5 ?x5 ?v5 ParamsOK.nil'))))
    case x5 => show Fits true 4 ((TrackerTheorems.Graphs.words n : Nat) : Int); simp only [Fits, ↓reduceIte]; omega
    all_goals c_side
  obtain ⟨p, hp⟩ := C.Longprune.lpB.eq
  rw [hp] at hI' ⊢
  rw [← hpl] at hF
  have hnK : ¬ Kp bt := fun h => (hWr bt (by simp)).2 (hKc bt h)
  refine C.Longprune.longpruneBody S.target hIK m M' log stk (fun b hb => hAT.2.1 b (hKc b hb)) hF hCt hCf hrt hrf hpr
    (fun j hj => hpw j hj) hlv rfl hw3 (hWr bt (by simp)).1 (Nat.le_refl _) (hlt hbkt) (hlt hbkf)
    (hlt hbkw) (Ne.symm htf) (Ne.symm htw) hnK hfr ?_ p hI'
  intro a' M₂ hfn hu hc hSet hok₂ hI₂
  refine Only.reachSame hIK only_nullStop rfl rfl hI₂ fun hI₃ => ?_
  exact hk .stop M₂ a' .void log hI₃ hfn hu (by simpa [Cont.scopes, Mem.freeAll] using hok₂)
    (by simp only [Cont.scopes, Mem.freeAll]; exact ⟨trivial, hSet, sco_mono hc (by simp), trivial⟩)

/-- info: 'LvccNautyProofs.Spec.longpruneOSpec_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms longpruneOSpec_blk

/-- A C array representing `a` is `a`'s cells. -/
theorem IntArr.eq_cl {cs : List Int} {a : Array Nat} (h : IntArr cs a) : cs = C.Orbjoin.cl a := by
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < a.size
  · rw [h.2 i hi]; simp [C.Orbjoin.cl, hi]
  · rw [List.getElem?_eq_none (by rw [h.1]; omega), List.getElem?_eq_none (by simp; omega)]

theorem IntArr.of_cl (a : Array Nat) : IntArr (C.Orbjoin.cl a) a := ⟨by simp [C.Orbjoin.cl], fun i h => by
  simp [C.Orbjoin.cl, h]⟩

/-- `ptn[tc] = level`, a level below `inf`. -/
theorem PtnArr.set {inf : Nat} {cs : List Int} {a : Array Nat} (h : PtnArr inf cs a) {tc level : Nat}
    (htc : tc < a.size) (hl : level < inf) : PtnArr inf (cs.set tc (level : Int)) (a.set! tc level) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  simp only [Array.size_set!] at hi
  by_cases e : tc = i
  · subst e; simp [h.1, htc, Nat.not_le.mpr hl]
  · have := h.2 i hi
    simp only [List.getElem?_set, e, ↓reduceIte]
    simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_ne hi e, this]

theorem bo_size : (fb uNautil "breakout").params.size = 7 := by decide

/-- **`breakout` meets its `OSpec` on literal arguments**: `BreakoutSpec`'s
Pre and Post, the arguments exactly the templates. -/
theorem breakoutOSpec_blk {L : Linked} (S : NautyLink L) {E : EnvSpec} {I W : State × List Event → Prop}
    (hI : IFits S I) (n inf : Nat) (lab ptn : Array Nat) (level tc tv : Nat) (bl bpt ba : BlockId) :
    OSpec (L := L) E I W uNautil (fd uNautil "breakout") (fb uNautil "breakout")
      (fun args m => args = [pb bl, pb bpt, iv level, iv tc, iv tv, pb ba, iv (mw n)] ∧ AllTables S m ∧
        ArgsAre m args [pb bl, pb bpt, iv level, iv tc, iv tv, pb ba, iv (mw n)] ∧ n ≤ nMax ∧
        NatsAt m bl 0 lab ∧ PtnAt m inf bpt 0 ptn ∧ level < inf ∧ inf ≤ n + 2 ∧ tc < n ∧ tv < n ∧ IsPerm n lab ∧
        ptn.size = n ∧ (∃ j, tc ≤ j ∧ j < n ∧ lab[j]! = tv) ∧
        LiveAt m ba (8 * TrackerTheorems.Graphs.words n) 8 ∧ Writes S m [bl, bpt, ba] ∧ bl ≠ bpt ∧ ba ≠ bl ∧ ba ≠ bpt)
      (fun _ m r M => NatsAt M bl 0 (breakout n lab ptn level tc tv).1 ∧
        PtnAt M inf bpt 0 (breakout n lab ptn level tc tv).2.1 ∧ SetAt M n ba 0 (breakout n lab ptn level tc tv).2.2 ∧
        ChangesOnly m M [bl, bpt, ba] ∧ r = .void) := by
  obtain ⟨Kp, hIK, hKc, -⟩ := hI
  rintro log Q m stk args - hIe hok ⟨rfl, hAT, -, hn, ⟨cl₀, hlC, hla⟩, ⟨cp, hpC, hpa⟩, hlev, hinf, htc, htv, hperm,
    hps, hj, hL, hWr, hlp, hal, hap⟩ hk
  have hfr : Mem.Fresh m := hok.fresh
  have hlt : ∀ {c blk}, m.blocks c = some blk → c < m.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hfr _ h'] at h; cases h
  obtain ⟨blkl, hbkl, -⟩ := hlC.1
  obtain ⟨blkp, hbkp, -⟩ := hpC.1
  obtain ⟨blka, hbka, -⟩ := id hL
  unfold nMax at hn
  have hw1 : 1 ≤ TrackerTheorems.Graphs.words n := by unfold TrackerTheorems.Graphs.words; omega
  have hw3 : 64 * TrackerTheorems.Graphs.words n < 2 ^ 31 := by unfold TrackerTheorems.Graphs.words; omega
  rw [IntArr.eq_cl hla] at hlC
  -- `bit`, unit 1's.
  obtain ⟨⟨bbk, hbb, hba, hbo, hbsz⟩, hbv⟩ := (hAT.1 1 (by decide)).1
  have hbA : VerifiedCC.Logic.VCG.IntsAt m (S.blk 1 "bit") 0 8 false 64 (fun j => (bitN j : Int)) :=
    ⟨hlt hbb, ⟨bbk, hbb, hba, hbo, by omega⟩, fun j hj => by simpa [bitN] using hbv j hj⟩
  have hbAl : ∀ blk, m.blocks (S.blk 1 "bit") = some blk → BlkAligned blk 8 := fun blk hb => by
    obtain ⟨blk', -, hb', hr, -⟩ := cellValAt_some (hbv 0 (by decide))
    rw [hb'] at hb; cases hb; exact hr.2.2.2.2.1
  have hbC : S.blk 1 "bit" ∈ constBlocks S := by simp only [constBlocks]; simp; exact .inl ⟨1, by decide, .inl rfl⟩
  have hbna : S.blk 1 "bit" ≠ ba := fun e => (hWr ba (by simp)).2 (e ▸ hbC)
  unfold VerifiedCC.Logic.VCG.entryState at hIe ⊢
  rw [bo_size, C.Breakout.bo_names] at hIe ⊢
  refine reach_vcg_entry (xs := ["lab", "ptn", "level", "tc", "tv", "active", "m"])
    (ls := [.ptr, .ptr, .int 4 true 4, .int 4 true 4, .int 4 true 4, .ptr, .int 4 true 4])
    hok rfl rfl (by decide) ?hp hIe (fun M' _ hF hI' => ?_)
  case hp =>
    have hT : L.target = .x86_64_linux := S.target
    refine ParamsOK.consPtr ?p1 ?v1 (ParamsOK.consPtr ?p2 ?v2 (ParamsOK.consInt ?p3 ?x3 ?v3
      (ParamsOK.consInt ?p4 ?x4 ?v4 (ParamsOK.consInt ?p5 ?x5 ?v5 (ParamsOK.consPtr ?p6 ?v6
      (ParamsOK.consInt ?p7 ?x7 ?v7 ParamsOK.nil'))))))
    case x3 => show Fits true 4 ((level : Nat) : Int); simp only [Fits, ↓reduceIte]; omega
    case x4 => show Fits true 4 ((tc : Nat) : Int); simp only [Fits, ↓reduceIte]; omega
    case x5 => show Fits true 4 ((tv : Nat) : Int); simp only [Fits, ↓reduceIte]; omega
    case x7 => show Fits true 4 ((TrackerTheorems.Graphs.words n : Nat) : Int); simp only [Fits, ↓reduceIte]; omega
    all_goals c_side
  obtain ⟨p, hp⟩ := C.Breakout.boB.eq
  rw [hp] at hI' ⊢
  have hMn : m.next + 7 ≤ M'.next := by
    have := hF.base.slot_lt (s := ⟨"m", m.next + 6, .int 4 true 4, .int (mw n)⟩) (by simp [flat, namedSlots, svOf])
    exact this
  have hnK : ∀ b ∈ [bl, bpt, ba], ¬ Kp b := fun b hb h => (hWr b hb).2 (hKc b h)
  refine C.Breakout.breakoutBody S.target hIK m M' log stk (fun b hb => hAT.2.1 b (hKc b hb)) (S.units 1 nautil rfl)
    (S.resolves 1 nautil "bit" rfl (.inr (.inl (by decide)))) hbA hbAl hlC hpC (hWr bl (by simp)).1
    (hWr bpt (by simp)).1 (hlt hbkl) (hlt hbkp) (hlt hbka) (hnK bl (by simp)) (hnK bpt (by simp)) (hnK ba (by simp))
    hbna hlp hal hap hfr hperm.1 hperm.2.1 (by rw [hpa.1, hps]) htc htv hj (by omega) (by omega) rfl hw3 hF hL
    (hWr ba (by simp)).1 (Nat.le_refl _) ?_ hMn p hI'
  intro a' M₂ hfn hu hc hCl hCp hSa hok₂ hI₂
  refine Only.reachSame hIK only_nullStop rfl rfl hI₂ fun hI₃ => ?_
  refine hk .stop M₂ a' .void log hI₃ hfn hu (by simpa [Cont.scopes, Mem.freeAll] using hok₂) ?_
  simp only [Cont.scopes, Mem.freeAll, breakout_eq]
  exact ⟨trivial, ⟨_, hCl, IntArr.of_cl _⟩, ⟨_, hCp, PtnArr.set hpa (by rw [hps]; exact htc) hlev⟩, hSa, hc, trivial⟩

/-- info: 'LvccNautyProofs.Spec.breakoutOSpec_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms breakoutOSpec_blk

/-- A C `ptn`'s cell against a level below `inf`: the C test `level < ptn[j]`
is Hex's (an entry at least `inf` is `NAUTY_INFINITY`, above every level). -/
theorem PtnArr.cmp {inf : Nat} {cs : List Int} {a : Array Nat} (h : PtnArr inf cs a) {level : Nat}
    (hl : level < inf) (hl2 : (level : Int) < nautyInfinity) {j : Nat} (hj : j < a.size) :
    ((level : Int) < cs.getD j 0 ↔ level < a[j]!) := by
  have e : a[j]! = a[j] := by simp [hj]
  rw [List.getD_eq_getElem?_getD, h.2 j hj, Option.getD_some, e]
  simp only [nautyInfinity] at hl2 ⊢
  split <;> omega

theorem cheap_size : (fb uNaugraph "cheapautom").params.size = 4 := by decide

/-- **`cheapautom` meets its `OSpec` on literal arguments**: `CheapautomSpec`'s
Pre and Post, the arguments exactly the templates. -/
theorem cheapautomOSpec_blk {L : Linked} (S : NautyLink L) {E : EnvSpec} {I W : State × List Event → Prop}
    (hI : IFits S I) (n inf : Nat) (ptn : Array Nat) (level : Nat) (bpt : BlockId) :
    OSpec (L := L) E I W uNaugraph (fd uNaugraph "cheapautom") (fb uNaugraph "cheapautom")
      (fun args m => args = [pb bpt, iv level, iv 0, iv n] ∧ AllTables S m ∧
        ArgsAre m args [pb bpt, iv level, iv 0, iv n] ∧ n ≤ nMax ∧ PtnAt m inf bpt 0 ptn ∧ level < inf ∧
        inf ≤ n + 2 ∧ PtnClosed n ptn level)
      (fun _ m r M => r = iv (ofBool (cheapautom ptn level n)) ∧ ChangesOnly m M []) := by
  obtain ⟨Kp, hIK, hKc, -⟩ := hI
  rintro log Q m stk args - hIe hok ⟨rfl, hAT, -, hn, ⟨cp, hpC, hpa⟩, hlev, hinf, hPC⟩ hk
  have hfr : Mem.Fresh m := hok.fresh
  have hlt : ∀ {c blk}, m.blocks c = some blk → c < m.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hfr _ h'] at h; cases h
  obtain ⟨blkp, hbkp, -⟩ := hpC.1
  unfold nMax at hn
  have hlen : cp.length = n := by rw [hpa.1, hPC.1]
  have hAr := VerifiedCC.Logic.VCG.CellsAt.intsAt hpC (hlt hbkp)
  rw [hlen] at hAr
  unfold VerifiedCC.Logic.VCG.entryState at hIe ⊢
  rw [cheap_size, C.Cheap.cheap_names] at hIe ⊢
  refine reach_vcg_entry (xs := ["ptn", "level", "digraph", "n"]) (ls := [.ptr, .int 4 true 4, .int 4 true 4, .int 4 true 4])
    hok rfl rfl (by decide) ?hp hIe (fun M' _ hF hI' => ?_)
  case hp =>
    have hT : L.target = .x86_64_linux := S.target
    refine ParamsOK.consPtr ?p1 ?v1 (ParamsOK.consInt ?p2 ?x2 ?v2 (ParamsOK.consInt ?p3 ?x3 ?v3
      (ParamsOK.consInt ?p4 ?x4 ?v4 ParamsOK.nil')))
    case x2 => show Fits true 4 ((level : Nat) : Int); simp only [Fits, ↓reduceIte]; omega
    case x3 => show Fits true 4 (0 : Int); simp only [Fits, ↓reduceIte]; omega
    case x4 => show Fits true 4 ((n : Nat) : Int); simp only [Fits, ↓reduceIte]; omega
    all_goals c_side
  obtain ⟨p, hp⟩ := C.Cheap.cheapB.eq
  rw [hp] at hI' ⊢
  have hMn : m.next + 4 ≤ M'.next := by
    have := hF.base.slot_lt (s := ⟨"n", m.next + 3, .int 4 true 4, .int (n : Int)⟩) (by simp [flat, namedSlots, svOf])
    exact this
  refine C.Cheap.cheapBody S.target hIK m M' log stk (fun b hb => hAT.2.1 b (hKc b hb)) hF ?_ hAr
    (fun j hj => PtnArr.cmp hpa hlev (by simp only [nautyInfinity]; omega) (by rw [hPC.1]; exact hj))
    (by omega) hPC hMn p hI'
  intro k m₂ a' r hfn hu hc hok₂ hr hI₂
  exact hk k m₂ a' _ log hI₂ hfn hu hok₂ ⟨rfl, by rw [hr], hc⟩

/-- info: 'LvccNautyProofs.Spec.cheapautomOSpec_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cheapautomOSpec_blk

theorem oj_size : (fb uNautil "orbjoin").params.size = 3 := by decide

/-- **`orbjoin` meets its `OSpec` on literal arguments**: `OrbjoinSpec`'s
Pre and Post, the arguments exactly the templates; `hAsg` the body's one
named premise, `IteAsgLtRule` (a verbatim copy of lvcc's `reach_vcg_iteAsgLtS`). -/
theorem orbjoinOSpec_blk {L : Linked} (S : NautyLink L) {E : EnvSpec} {I W : State × List Event → Prop}
    (hI : IFits S I) (hAsg : C.OrbjoinRules.IteAsgLtRule) (n : Nat) (orbits map : Array Nat) (bo bm : BlockId) :
    OSpec (L := L) E I W uNautil (fd uNautil "orbjoin") (fb uNautil "orbjoin")
      (fun args m => args = [pb bo, pb bm, iv n] ∧ AllTables S m ∧ ArgsAre m args [pb bo, pb bm, iv n] ∧
        n ≤ nMax ∧ NatsAt m bo 0 orbits ∧ NatsAt m bm 0 map ∧ Writes S m [bo] ∧
        orbits.size = n ∧ map.size = n ∧ (∀ i (_h : i < n), orbits[i]! ≤ i ∧ map[i]! < n) ∧ bo ≠ bm)
      (fun _ m r M => r = iv (orbjoin orbits map n).2 ∧ NatsAt M bo 0 (orbjoin orbits map n).1 ∧
        ChangesOnly m M [bo]) := by
  obtain ⟨Kp, hIK, hKc, -⟩ := hI
  rintro log Q m stk args - hIe hok ⟨rfl, hAT, -, hn, ⟨co, hCo, hco⟩, ⟨cm, hCm, hcm⟩, hWr, hos, hms, hom, hbm⟩ hk
  have hfr : Mem.Fresh m := hok.fresh
  have hlt : ∀ {c blk}, m.blocks c = some blk → c < m.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hfr _ h'] at h; cases h
  unfold nMax at hn
  rw [IntArr.eq_cl hco] at hCo
  rw [IntArr.eq_cl hcm] at hCm
  obtain ⟨blko, hbko, -⟩ := hCo.1
  obtain ⟨⟨blkm, hbkm, hma, hmo, hmsz, -⟩, hmv⟩ := hCm
  have hmA : VerifiedCC.Logic.VCG.IntsAt m bm 0 4 true n (fun j => (map[j]! : Int)) :=
    ⟨hlt hbkm, ⟨blkm, hbkm, hma, hmo, by simpa [C.Orbjoin.cl, hms] using hmsz⟩, fun i hi => by
      have := hmv i (by simp [C.Orbjoin.cl, hms, hi])
      simpa [C.Orbjoin.cl, hms, hi] using this⟩
  have hnK : ¬ Kp bo := fun h => (hWr bo (by simp)).2 (hKc bo h)
  unfold VerifiedCC.Logic.VCG.entryState at hIe ⊢
  rw [oj_size, C.Orbjoin.oj_names] at hIe ⊢
  refine reach_vcg_entry (xs := ["orbits", "map", "n"]) (ls := [.ptr, .ptr, .int 4 true 4])
    hok rfl rfl (by decide) ?hp hIe (fun M' _ hF hI' => ?_)
  case hp =>
    have hT : L.target = .x86_64_linux := S.target
    refine ParamsOK.consPtr ?p1 ?v1 (ParamsOK.consPtr ?p2 ?v2 (ParamsOK.consInt ?p3 ?x3 ?v3 ParamsOK.nil'))
    case x3 => show Fits true 4 ((n : Nat) : Int); simp only [Fits, ↓reduceIte]; omega
    all_goals c_side
  obtain ⟨p, hp⟩ := C.Orbjoin.ojB.eq
  rw [hp] at hI' ⊢
  have hMn : m.next + 3 ≤ M'.next := by
    have := hF.base.slot_lt (s := ⟨"n", m.next + 2, .int 4 true 4, .int (n : Int)⟩) (by simp [flat, namedSlots, svOf])
    exact this
  refine C.Orbjoin.orbjoinBody S.target hIK m M' log stk (fun b hb => hAT.2.1 b (hKc b hb)) hF hCo (hlt hbko)
    (hWr bo (by simp)).1 hnK hmA (Ne.symm hbm) hfr ⟨hos, fun v hv => (hom v hv).1⟩ (fun i hi => (hom i hi).2)
    (by omega) ?_ hAsg hMn p hI'
  intro k m₂ a' r hfn hu hc hok₂ hr hC hI₂
  exact hk k m₂ a' _ log hI₂ hfn hu hok₂ ⟨rfl, by rw [hr], ⟨_, hC, IntArr.of_cl _⟩, hc⟩

/-- info: 'LvccNautyProofs.Spec.orbjoinOSpec_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms orbjoinOSpec_blk

theorem fm_size : (fb uNautil "fmptn").params.size = 7 := by decide

/-- **`fmptn` meets its `OSpec` on literal arguments**: `FmptnSpec`'s Pre and
Post, the arguments exactly the templates, and the two sets' offsets
word-aligned (`8 ∣ ofix ∧ 8 ∣ omcr`, the v17 conjunct proposed: the
`setword` accesses at `bw + ofix`, `bw + omcr`); `hIdx` the body's one named
premise, `IteIdxRule`. -/
theorem fmptnOSpec_blk {L : Linked} (S : NautyLink L) {E : EnvSpec} {I W : State × List Event → Prop}
    (hI : IFits S I) (hIdx : C.FmptnRules.IteIdxRule) (n inf : Nat) (lab ptn : Array Nat) (level : Nat)
    (bl bpt bw : BlockId) (ofix omcr : Nat) :
    OSpec (L := L) E I W uNautil (fd uNautil "fmptn") (fb uNautil "fmptn")
      (fun args m => args = [pb bl, pb bpt, iv level, .ptr (.blk bw ofix .whole), .ptr (.blk bw omcr .whole),
          iv (mw n), iv n] ∧ (8 ∣ ofix ∧ 8 ∣ omcr) ∧ AllTables S m ∧
        ArgsAre m args [pb bl, pb bpt, iv level, .ptr (.blk bw ofix .whole), .ptr (.blk bw omcr .whole),
          iv (mw n), iv n] ∧ n ≤ nMax ∧ NatsAt m bl 0 lab ∧ PtnAt m inf bpt 0 ptn ∧ level < inf ∧ inf ≤ n + 2 ∧
        IsPerm n lab ∧ PtnClosed n ptn level ∧
        LiveAt m bw (max ofix omcr + 8 * TrackerTheorems.Graphs.words n) 8 ∧ Writes S m [bw] ∧ bw ≠ bl ∧ bw ≠ bpt ∧
        (ofix + 8 * TrackerTheorems.Graphs.words n ≤ omcr ∨ omcr + 8 * TrackerTheorems.Graphs.words n ≤ ofix))
      (fun _ m r M => SetAt M n bw ofix (fmptn lab ptn level n).1 ∧ SetAt M n bw omcr (fmptn lab ptn level n).2 ∧
        ChangesOnly m M [bw] ∧ r = .void) := by
  obtain ⟨Kp, hIK, hKc, -⟩ := hI
  rintro log Q m stk args - hIe hok ⟨rfl, ⟨ha1, ha2⟩, hAT, -, hn, ⟨cl₀, hlC, hla⟩, ⟨cp, hpC, hpa⟩, hlev, hinf,
    hperm, hPC, hL, hWr, hwl, hwp, hd⟩ hk
  have hfr : Mem.Fresh m := hok.fresh
  have hlt : ∀ {c blk}, m.blocks c = some blk → c < m.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hfr _ h'] at h; cases h
  unfold nMax at hn
  have hw3 : 64 * TrackerTheorems.Graphs.words n < 2 ^ 31 := by unfold TrackerTheorems.Graphs.words; omega
  rw [IntArr.eq_cl hla] at hlC
  obtain ⟨⟨blkl, hbkl, hla', hlo, hlsz, -⟩, hlv⟩ := hlC
  have hlA : VerifiedCC.Logic.VCG.IntsAt m bl 0 4 true n (fun j => (lab[j]! : Int)) :=
    ⟨hlt hbkl, ⟨blkl, hbkl, hla', hlo, by simpa [C.Orbjoin.cl, hperm.1] using hlsz⟩, fun i hi => by
      have := hlv i (by simp [C.Orbjoin.cl, hperm.1, hi])
      simpa [C.Orbjoin.cl, hperm.1, hi] using this⟩
  obtain ⟨blkp, hbkp, -⟩ := hpC.1
  have hlen : cp.length = n := by rw [hpa.1, hPC.1]
  have hpA := VerifiedCC.Logic.VCG.CellsAt.intsAt hpC (hlt hbkp)
  rw [hlen] at hpA
  obtain ⟨blkw, hbkw, -⟩ := id hL
  obtain ⟨⟨bbk, hbb, hba, hbo, hbsz⟩, hbv⟩ := (hAT.1 1 (by decide)).1
  have hbA : VerifiedCC.Logic.VCG.IntsAt m (S.blk 1 "bit") 0 8 false 64 (fun j => (bitN j : Int)) :=
    ⟨hlt hbb, ⟨bbk, hbb, hba, hbo, by omega⟩, fun j hj => by simpa [bitN] using hbv j hj⟩
  have hbAl : ∀ blk, m.blocks (S.blk 1 "bit") = some blk → BlkAligned blk 8 := fun blk hb => by
    obtain ⟨blk', -, hb', hr, -⟩ := cellValAt_some (hbv 0 (by decide))
    rw [hb'] at hb; cases hb; exact hr.2.2.2.2.1
  have hbC : S.blk 1 "bit" ∈ constBlocks S := by simp only [constBlocks]; simp; exact .inl ⟨1, by decide, .inl rfl⟩
  have hbnw : S.blk 1 "bit" ≠ bw := fun e => (hWr bw (by simp)).2 (e ▸ hbC)
  have hnK : ¬ Kp bw := fun h => (hWr bw (by simp)).2 (hKc bw h)
  unfold VerifiedCC.Logic.VCG.entryState at hIe ⊢
  rw [fm_size, C.Fmptn.fm_names] at hIe ⊢
  refine reach_vcg_entry (xs := ["lab", "ptn", "level", "fix", "mcr", "m", "n"])
    (ls := [.ptr, .ptr, .int 4 true 4, .ptr, .ptr, .int 4 true 4, .int 4 true 4])
    hok rfl rfl (by decide) ?hp hIe (fun M' _ hF hI' => ?_)
  case hp =>
    have hT : L.target = .x86_64_linux := S.target
    refine ParamsOK.consPtr ?p1 ?v1 (ParamsOK.consPtr ?p2 ?v2 (ParamsOK.consInt ?p3 ?x3 ?v3
      (ParamsOK.consPtr ?p4 ?v4 (ParamsOK.consPtr ?p5 ?v5 (ParamsOK.consInt ?p6 ?x6 ?v6
      (ParamsOK.consInt ?p7 ?x7 ?v7 ParamsOK.nil'))))))
    case x3 => show Fits true 4 ((level : Nat) : Int); simp only [Fits, ↓reduceIte]; omega
    case x6 => show Fits true 4 ((TrackerTheorems.Graphs.words n : Nat) : Int); simp only [Fits, ↓reduceIte]; omega
    case x7 => show Fits true 4 ((n : Nat) : Int); simp only [Fits, ↓reduceIte]; omega
    all_goals c_side
  obtain ⟨p, hp⟩ := C.Fmptn.fmB.eq
  rw [hp] at hI' ⊢
  have hMn : m.next + 7 ≤ M'.next := by
    have := hF.base.slot_lt (s := ⟨"n", m.next + 6, .int 4 true 4, .int (n : Int)⟩) (by simp [flat, namedSlots, svOf])
    exact this
  refine C.Fmptn.fmptnBody S.target hIK m M' log stk (fun b hb => hAT.2.1 b (hKc b hb)) (S.units 1 nautil rfl)
    (S.resolves 1 nautil "bit" rfl (.inr (.inl (by decide)))) hbA hbAl hlA hpA
    (fun j hj => PtnArr.cmp hpa hlev (by simp only [nautyInfinity]; omega) (by rw [hPC.1]; exact hj))
    hbnw (Ne.symm hwl) (Ne.symm hwp) hfr hperm.2.1 hPC rfl hF hL (hWr bw (by simp)).1 (by omega) (by omega) ha1 ha2
    hd hnK (hlt hbkw) hw3 ?_ hIdx hMn p hI'
  intro a' M₂ hfn hu hc hS1 hS2 hok₂ hI₂
  refine Only.reachSame hIK only_nullStop rfl rfl hI₂ fun hI₃ => ?_
  exact hk .stop M₂ a' .void log hI₃ hfn hu (by simpa [Cont.scopes, Mem.freeAll] using hok₂)
    (by simp only [Cont.scopes, Mem.freeAll]; exact ⟨trivial, hS1, hS2, hc, trivial⟩)

/-- info: 'LvccNautyProofs.Spec.fmptnOSpec_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fmptnOSpec_blk

end LvccNautyProofs.Spec

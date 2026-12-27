/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LvccNautyProofs.Top.MainOut
import TrackerTheorems.Says

/-!
# The bytes canonio.c's `main` writes

The trace facts behind `MainOut`'s loops: `PutsOK`'s events write their bytes and
report no failure (`PutsOK.trace`), and a `PutFail` trace reports the failure,
having written a prefix of the bytes (`PutFail.trace`). With `labPre_eq` and
`wPre_eq` they give the text as Model's `outC` (`written_outC`, `written_fail`).
-/

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Logic.VCG LvccNautyProofs.Spec LvccNautyProofs.Top
  TrackerTheorems TrackerTheorems.Common
namespace LvccNautyProofs.Top.MainOut

theorem isOutName_putchar : isOutName "putchar" = true := by decide

/-- The byte `putbyte(b)` writes. -/
abbrev chOf (b : Nat) : Char := Char.ofNat (b % 256)

theorem outBytes_eq (ops : List EnvOp) : outBytes ops = (Libc.outs ops).map fun v => Char.ofNat v.toNat := by
  unfold outBytes Libc.outs
  rw [List.map_filterMap]
  congr 1; funext o
  cases o <;> (try rfl) <;> (try split) <;> (try simp_all) <;> (try split) <;> simp_all

theorem putArg_trunc (b : Nat) : ((putArg b).truncate 8).toNat = b % 256 := by
  simp [putArg]

/-- One successful `putchar(putArg b)`: the byte, no failure, the pending calls as they were. -/
theorem scan_putEvs {so b sp : Nat} {rv : BitVec 32} {ops : List EnvOp} (h : PutcharSRes so (putArg b) rv ops)
    (hn : rv.toInt ≠ -1) (pend : List String) :
    scan pend (putEvs (putArg b) sp rv ops) = ([chOf b], false) ∧ stk pend (putEvs (putArg b) sp rv ops) = pend := by
  obtain ⟨-, ⟨hr, ho⟩ | ⟨hr, -⟩⟩ := h
  · refine ⟨?_, rfl⟩
    have hm : reportsError (some (.mk 32 rv)) = false := by
      subst hr; simp [reportsError, BitVec.msb_eq_getLsbD_last]
    simp [scan, isOutName_putchar, hm, outBytes_eq, ho]
  · subst hr; exact absurd (by decide) hn

theorem stk_append (pend : List String) (p t : List Event) : stk pend (p ++ t) = stk (stk pend p) t := by
  induction p generalizing pend with
  | nil => rfl
  | cons e p ih =>
    cases e <;> cases pend <;> simp only [List.cons_append, stk, ih]

/-- **The events of `PutsOK`**: the bytes, no failure, the pending calls as they were. -/
theorem PutsOK.trace {so : Nat} {bs : List Nat} {evs : List Event} (h : PutsOK so bs evs) (pend : List String) :
    scan pend evs = (bs.map chOf, false) ∧ stk pend evs = pend := by
  induction h generalizing pend with
  | nil => exact ⟨rfl, rfl⟩
  | snoc _ hr hn ih =>
    obtain ⟨h1, h2⟩ := ih pend
    obtain ⟨h3, h4⟩ := scan_putEvs hr hn pend
    refine ⟨?_, ?_⟩
    · rw [scan_append, h1, h2, h3]; simp
    · rw [stk_append, h2, h4]

/-- **A trace extended by `PutsOK`'s events**: the bytes appended to what it wrote, unless it had failed. -/
theorem scan_append_puts {so : Nat} {bs : List Nat} {evs : List Event} (h : PutsOK so bs evs) (log : List Event) :
    scan [] (log ++ evs) = if (scan [] log).2 then scan [] log else ((scan [] log).1 ++ bs.map chOf, false) := by
  rw [scan_append, (h.trace _).1]

theorem flatMap_eq_range {α β : Type} (l : List α) (f : α → List β) (g : Nat → List β)
    (h : ∀ i (hi : i < l.length), g i = f l[i]) : l.flatMap f = (List.range l.length).flatMap g := by
  simp only [List.flatMap]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [h i (by simpa using h1)]

/-- `lab`'s bytes are Model's `labOut` of its cells. -/
theorem labPre_eq (fc : Nat → Int) (n : Nat) : labPre fc n = labOut ((List.range n).map fc) := by
  simp [labPre, labOut, labBytes, List.flatMap_map]

/-- `h`'s bytes are Model's `wordsOut` of its words. -/
theorem wPre_eq (fw : Nat → Int) (ws : List (BitVec 64)) (hw : ∀ i (hi : i < ws.length), fw i = (ws[i]).toNat) :
    wPre fw ws.length = wordsOut ws := by
  unfold wordsOut wPre
  rw [flatMap_eq_range ws _ (fun x => wBytes (fw x) 8) fun i hi => by simp [wBytes, encodeLE, hw i hi]]


/-- One failed `putchar(putArg b)`: at most the byte, and the failure. -/
theorem scan_putEvs_fail {so b sp : Nat} {rv : BitVec 32} {ops : List EnvOp} (h : PutcharSRes so (putArg b) rv ops)
    (hn : rv.toInt = -1) (pend : List String) :
    (scan pend (putEvs (putArg b) sp rv ops)).2 = true ∧ (scan pend (putEvs (putArg b) sp rv ops)).1 <+: [chOf b] := by
  obtain ⟨-, ⟨hr, -⟩ | ⟨hr, ho⟩⟩ := h
  · subst hr
    exfalso; revert hn
    have : (putArg b).truncate 8 = BitVec.ofNat 8 (b % 256) := by
      apply BitVec.eq_of_toNat_eq; simp [putArg]
    rw [this]
    have hb : b % 256 < 256 := Nat.mod_lt _ (by decide)
    generalize b % 256 = c at hb
    rw [BitVec.toInt_eq_toNat_of_msb]
    · simp <;> omega
    · simp [BitVec.msb_eq_getLsbD_last]
  · subst hr
    have hm : reportsError (some (.mk 32 Libc.eof)) = true := by decide
    rcases ho with ho | ho <;> simp [scan, isOutName_putchar, hm, outBytes_eq, ho]

/-- **A trace with a failed `putchar` after `log₀`**: it reports the failure, and
what it wrote is a prefix of what `log₀` wrote followed by the bytes `full`. -/
theorem PutFail.trace {so : Nat} {log₀ lg : List Event} {full : List Nat} {w₀ : List Char}
    (h₀ : scan [] log₀ = (w₀, false)) (h : PutFail so log₀ full lg) :
    OutFailed lg ∧ written lg <+: w₀ ++ full.map chOf := by
  obtain ⟨bs, evs, b, sp, rv, ops, rfl, hP, hr, hn, hpre⟩ := h
  obtain ⟨h1, h2⟩ := hP.trace (stk [] log₀)
  obtain ⟨h3, h4⟩ := scan_putEvs_fail (sp := sp) hr hn (stk (stk [] log₀) evs)
  have e : scan [] (log₀ ++ evs) = (w₀ ++ bs.map chOf, false) := by
    rw [scan_append, h₀, h1]; rfl
  have es : stk [] (log₀ ++ evs) = stk (stk [] log₀) evs := stk_append _ _ _
  unfold OutFailed written
  rw [scan_append, e, es]
  simp only [Bool.false_eq_true, ite_false]
  refine ⟨h3, ?_⟩
  rw [List.append_assoc]
  refine (List.prefix_append_right_inj w₀).2 ?_
  have hp2 : bs.map chOf ++ [chOf b] <+: full.map chOf := by
    have := hpre.map chOf; simpa using this
  exact ((List.prefix_append_right_inj _).2 h4).trans hp2

/-- **A trace extended by successful `putchar`s**: no failure, the bytes appended. -/
theorem PutsOK.trace_ext {so : Nat} {bs : List Nat} {evs log₀ : List Event} {w₀ : List Char}
    (h₀ : scan [] log₀ = (w₀, false)) (h : PutsOK so bs evs) : scan [] (log₀ ++ evs) = (w₀ ++ bs.map chOf, false) := by
  rw [scan_append, h₀, (h.trace _).1]; rfl

theorem map_chOf_mod {l : List Nat} (h : ∀ x ∈ l, x < 256) : l.map chOf = l.map Char.ofNat :=
  List.map_congr_left fun x hx => by simp [chOf, Nat.mod_eq_of_lt (h x hx)]

theorem outC_lt (cs : List Int) (ws : List (BitVec 64)) : ∀ x ∈ outC cs ws, x < 256 := by
  intro x hx
  simp only [outC, labOut, wordsOut, encodeLE, ubyte32, List.mem_append, List.mem_flatMap, List.mem_map] at hx
  rcases hx with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact Nat.mod_lt _ (by decide)

/-- **The whole output after `log₀`**: `lab`'s bytes then `h`'s, written as Model's `outC`. -/
theorem written_outC {so : Nat} {log₀ evs₁ evs₂ : List Event} {fc fw : Nat → Int} {n : Nat}
    {cs : List Int} {ws : List (BitVec 64)} (h₀ : scan [] log₀ = ([], false))
    (hcs : (List.range n).map fc = cs) (hw : ∀ i (hi : i < ws.length), fw i = (ws[i]).toNat)
    (h₁ : PutsOK so (labPre fc n) evs₁) (h₂ : PutsOK so (wPre fw ws.length) evs₂) :
    ¬ OutFailed (log₀ ++ evs₁ ++ evs₂) ∧ written (log₀ ++ evs₁ ++ evs₂) = (outC cs ws).map Char.ofNat := by
  have e := h₂.trace_ext (h₁.trace_ext h₀)
  unfold OutFailed written
  rw [e]
  refine ⟨by simp, ?_⟩
  rw [← map_chOf_mod (outC_lt cs ws), outC, ← hcs, ← labPre_eq, ← wPre_eq fw ws hw]
  simp

/-- **The failure path's output**: a prefix of Model's `outC`, and the failure reported. -/
theorem written_fail {so : Nat} {log₀ lg : List Event} {full : List Nat} {cs : List Int} {ws : List (BitVec 64)}
    (h₀ : scan [] log₀ = ([], false)) (hf : full <+: outC cs ws) (h : PutFail so log₀ full lg) :
    OutFailed lg ∧ written lg <+: (outC cs ws).map Char.ofNat := by
  obtain ⟨h1, h2⟩ := h.trace h₀
  refine ⟨h1, ?_⟩
  rw [← map_chOf_mod (outC_lt cs ws)]
  simpa using h2.trans (hf.map chOf)

/-- info: 'LvccNautyProofs.Top.MainOut.written_outC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms written_outC

/-- info: 'LvccNautyProofs.Top.MainOut.written_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms written_fail

end LvccNautyProofs.Top.MainOut

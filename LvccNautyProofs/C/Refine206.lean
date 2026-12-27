/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.Refine206B1
import LvccNautyProofs.C.NextVcg
import LvccNautyProofs.Spec.Specs
import LvccNautyProofs.C.CallPre
import TrackerTheorems.VCG.Examples.CallNest
import VerifiedCCSpec.C.Libc.Library

/-!
# naugraph.c:206-208, refine's first `while` condition (WP4, untrusted)

    while (*numcells < n && ((split1 = hint, ISELEMENT(active,split1))
                         || (split1 = nextelement(active,M,split1)) >= 0
                         || (split1 = nextelement(active,M,-1)) >= 0))

`reach_206` instantiates lvcc's `fix206Next` (Examples/CallNest.lean) at the
frontend's tree of this condition (`cond_eq`: `rfB.L206`'s condition is
`c206 p`):
* `B1` is `b1E p` (`Refine206B1.pv_b1`), after the store `split1 = hint`;
* the callee is `nextelement` (unit 1), for every `pos` (`nextOpen`), from
  WP1's Reach rule of its body, `Vcg.nextR`, with no protected block: the
  invariant is one of the trace only, `fun c => P c.2`. Its precondition splits
  into `PA`, the
  arguments with `-1 ≤ pos < n`, and `PM`, `SetBlk ∧ LbTab` (`MemBelow` by
  `memBelow_of_blocks`, `SetBlk.of_blocks`, `LbTab.of_blocks`). Its post
  (`KPost`) keeps the caller's memory (`KeepsOn.of_keeps`) and returns
  `nextResult`, whose range is the next argument's, `-1 ≤ pos < n`. WP1's
  `nextelementOSpec_blk` asks `AllTables` of the call's memory, whose
  `b < next` for `nauty_kill_request` and `stdout` is not a fact of the
  blocks below `m₀'.next` (`MemBelow`); once `AllTables` says the constant
  blocks are alive (v17 item 23), `MemOK.fresh` gives it and `nextOpen` can
  be that specification;
* the calls' checks (`CallOK`) come from the link (`NautyLink`), the frame and
  two premises DenseTop also takes: `nextelement`'s function block (`hfn`) and
  that no unit declares it `noreturn` (`hnr`).

**STAGING.** `active`'s slot holds the literal pointer `.blk ba 0 .whole`
(`hva`), as recover's `ptn` does: a9fd's `reach_ofView` argument lift is to
lift it to the caller's `PtrTo`.

The caller's fact `hh : h < n` (`hint` is a vertex) is to be discharged at
refine's call site (WP4 list).
-/

namespace LvccNautyProofs.C.Refine206

open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs LvccNautyProofs.Spec Hex.GraphIso.Nauty LvccNautyProofs.C.Refine206B1

open VerifiedCC.Logic.VCG.Examples.CallEx (cond206 nextD actA negOne nextFty tPS tPCS tI KPost Inv206 P206 IntSlot fix206Next)

/-- `hint`, read. -/
noncomputable abbrev hintE (p : Nat → SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "hint")) rfB.ty0 .lvalue (p 154)) false false []) rfB.ty0 .rvalue (p 155)

/-- **naugraph.c:206-208's condition**, at the frontend's positions. -/
noncomputable abbrev c206 (p : Nat → SrcPos) : Ast.Expr :=
  cond206 false (p 146) (p 147) (p 148) (p 149) (p 150) (p 151) (p 152) (p 194) (p 209) (p 210) (p 153) (p 156)
    (p 179) (p 180) (p 191) (p 192) (p 193) (p 195) (p 206) (p 207) (p 208) (p 190) (p 205) (hintE p) (b1E p)
    (nextD (p 181) (p 182)) (nextD (p 196) (p 197))
    #[actA (p 183) (p 184) (p 185), VerifiedCC.Logic.VCG.Examples.CallEx.rdI "m" (p 186) (p 187),
      VerifiedCC.Logic.VCG.Examples.CallEx.rdI "split1" (p 188) (p 189)]
    #[actA (p 198) (p 199) (p 200), VerifiedCC.Logic.VCG.Examples.CallEx.rdI "m" (p 201) (p 202), negOne (p 203) (p 204)]
    nextFty false

/-- A `while`'s condition. -/
def condOf : Stmt → Option Ast.Expr
  | .while c _ => some c
  | _ => none

/-- **`c206 p` is the program's condition** (`rfB.L206`). -/
theorem cond_eq (p : Nat → SrcPos) : condOf (rfB.L206 p) = some (c206 p) := by
  unfold rfB.L206; rfl

/-! ## The callee: `nextelement` for every `pos` -/

section
variable {L : Linked} (NL : NautyLink L) {E : EnvSpec}

/-- The arguments' part of the precondition: `(active, words n, pos)`, `-1 ≤ pos < n`. -/
def PA (n : Nat) (ba : BlockId) (vs : List Val) : Prop :=
  ∃ pos : Int, vs = [.ptr (.blk ba 0 .whole), .int (TrackerTheorems.Graphs.words n), .int pos] ∧ -1 ≤ pos ∧ pos < n

/-- The memory's part: the set's words and `leftbit`. -/
def PM (ws : List (BitVec 64)) (ba bl : BlockId) (M : Mem) : Prop := SetBlk ba 0 ws M ∧ LbTab bl M

/-- What the callee returns: `nextResult` at the argument `pos`, silently. -/
def RN {n : Nat} (s : VSet n) (ba : BlockId) : List Event → List Val → Mem → Val → List Event → Mem → Prop :=
  fun log vs _ w log' _ => log' = log ∧ ∃ pos : Int,
    vs = [.ptr (.blk ba 0 .whole), .int (TrackerTheorems.Graphs.words n), .int pos] ∧
    w = .int (nextResult s (if pos < 0 then none else some pos.toNat))

/-- **The open specification `fix206Next` takes**, for every `pos`: WP1's
`Vcg.nextR` for a trace invariant, with no protected block. -/
theorem nextOpen {n : Nat} (hnM : n ≤ TrackerTheorems.NautyCanonIO.nMax) {ws : List (BitVec 64)} {s : VSet n}
    (hR : Rep n ws s) (ba : BlockId) (P : List Event → Prop) (W : State × List Event → Prop) :
    VCG.OpenSpec L E (fun c => P c.2) W uNautil C.nextDecl C.nextBody
      (fun _ vs M => PA n ba vs ∧ PM ws ba (NL.blk uNautil "leftbit") M) (KPost (RN s ba)) := by
  rintro log Q m stk args - hIe hok ⟨⟨pos, rfl, hp0, hp1⟩, hS, hLB⟩ hk
  have hlen : ws.length = TrackerTheorems.Graphs.words n := hR.1
  have hfr : ∀ {c blk}, m.blocks c = some blk → c < m.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hok.fresh _ h'] at h; cases h
  obtain ⟨⟨blk, hbk, hal, hobj, hsz⟩, hv⟩ := hS
  obtain ⟨⟨lblk, hlb, hd, hlsz⟩, hlv⟩ := hLB
  unfold TrackerTheorems.NautyCanonIO.nMax at hnM
  have hRv := nextelement_value hR pos hp1
  rw [← C.Vcg.nextC_eq] at hRv
  have hw1 : 1 ≤ TrackerTheorems.Graphs.words n := by
    unfold TrackerTheorems.Graphs.words; omega
  have hw2 : n ≤ 64 * TrackerTheorems.Graphs.words n := by
    unfold TrackerTheorems.Graphs.words; omega
  have hw3 : 64 * TrackerTheorems.Graphs.words n < 2 ^ 31 := by
    unfold TrackerTheorems.Graphs.words; omega
  change Reach _ _ _ _ (VerifiedCC.Logic.VCG.entryState L uNautil Examples.nextDecl Examples.nextBody m _ stk, log)
  unfold VerifiedCC.Logic.VCG.entryState
  rw [next_size, next_names]
  refine C.Vcg.nextR NL.target (NL.units 1 TrackerTheorems.NautyCanonIO.nautil rfl)
    (NL.resolves 1 TrackerTheorems.NautyCanonIO.nautil "leftbit" rfl (.inr (.inl (by decide)))) (K := fun _ => False)
    (fun _ _ _ _ _ _ _ _ h => h) log ws _ pos ba 0 m stk hlen hw1 hw3 hp0
    (by omega) hok (fun _ h => h.elim)
    ⟨hfr hbk, ⟨blk, hbk, hal, hobj, by rw [hlen] at hsz; exact hsz⟩, fun i hi => hv i (by rw [hlen]; exact hi)⟩
    ⟨hfr hlb, ⟨lblk, hlb, hd.1, hd.2.1, by omega⟩, fun j hj => by
      rw [C.Vcg.lbN_eq, Nat.zero_add]; exact hlv j hj⟩
    (fun b h => by
      have h1 : m.blocks (NL.blk 1 "leftbit") = some lblk := hlb
      rw [h1] at h; cases h; exact hd.2.2.2) ?_ hIe
  intro k m₂ a' hI' hfn hun hKeeps hok₂
  rw [hRv] at hI' ⊢
  exact hk k m₂ a' _ log hI' hfn hun hok₂ ⟨KeepsOn.of_keeps hKeeps, ⟨_, rfl⟩, rfl, pos, rfl, rfl⟩

end

/-! ## The link's checks of the two calls -/

theorem argsOK_of_compatB' {L : Linked} {T : Target} {exc var : Bool} {u₁ u₂ : Nat} {prs : List (Nat × Nat)} :
    ∀ {as ps : List LeanCFrontend.Ast.CType} {vs : List Val},
      (as.length == ps.length && (as.zip ps).all fun x => Libc.compatB L u₁ u₂ prs x.1 x.2) = true →
      ps.length = vs.length → ArgsOK T (L.CompatTy u₁ u₂) exc var as ps vs
  | [], [], [], _, _ => .nil
  | a :: as, p :: ps, v :: vs, h, hl => by
    simp only [List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h hl
    exact .cons (.inl (Libc.compatB_sound h.2.1))
      (argsOK_of_compatB' (by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨by omega, h.2.2⟩) (by omega))
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _, [], _ :: _, _, hl => by simp at hl
  | _, _ :: _, [], _, hl => by simp at hl

theorem fits4' {x : Int} (h1 : -2147483648 ≤ x) (h2 : x < 2147483648) : Fits true 4 x := by
  simp only [Fits, ite_true]
  have h31 : (2 : Int) ^ (8 * 4 - 1) = 2147483648 := rfl
  rw [h31]; exact ⟨h1, h2⟩

section
variable {L : Linked} (NL : NautyLink L)

/-- Unit 2 resolves `nextelement` to unit 1's block. -/
theorem resolve_next : L.resolve uNaugraph "nextelement" = some (NL.blk uNautil "nextelement") := by
  have h2 : L.resolve uNaugraph "nextelement" = some (NL.blk uNaugraph "nextelement") :=
    NL.resolves _ _ _ rfl (.inl (by decide +kernel))
  have h1 : L.resolve uNautil "nextelement" = some (NL.blk uNautil "nextelement") :=
    NL.resolves _ _ _ rfl (.inr (.inr (by decide +kernel)))
  rw [h2, NL.ext uNaugraph uNautil "nextelement" _ _ rfl rfl h2 h1 (by decide +kernel) (by decide +kernel)]

/-- **The checks of a call `nextelement(active, words n, z)` from unit 2.** -/
theorem callOK_next {A : Act} (hAu : A.unit = uNaugraph) {m : Mem} (hok : MemOK m)
    (hfn : FnBlock m (NL.blk uNautil "nextelement") uNautil "nextelement")
    (hnr : ¬ L.NoreturnFn C.nextDecl) {ba : BlockId} (hal : m.isAlive ba) {n : Nat}
    (hnM : n ≤ TrackerTheorems.NautyCanonIO.nMax) {z : Int} (hz0 : -1 ≤ z) (hz1 : z < n)
    {es : Array Ast.Expr} (hes : es.toList.map (·.ty.ty) = [tPCS.ty, tI.ty, tI.ty]) :
    CallOK L A uNautil "nextelement" C.nextDecl C.nextBody nextFty (NL.blk uNautil "nextelement") es
      [.ptr (.blk ba 0 .whole), .int (TrackerTheorems.Graphs.words n), .int z] m := by
  have hT := NL.target
  have h1 : L.units[uNautil]? = some TrackerTheorems.NautyCanonIO.nautil := NL.units _ _ rfl
  have h2 : L.units[uNaugraph]? = some TrackerTheorems.NautyCanonIO.naugraph := NL.units _ _ rfl
  have h1n : L.units[1]? = some TrackerTheorems.NautyCanonIO.nautil := h1
  have h2n : L.units[2]? = some TrackerTheorems.NautyCanonIO.naugraph := h2
  have hu1 : uNautil = 1 := rfl
  have hu2 : uNaugraph = 2 := rfl
  have hw : TrackerTheorems.Graphs.words n ≤ 131072 := by
    unfold TrackerTheorems.Graphs.words; unfold TrackerTheorems.NautyCanonIO.nMax at hnM; omega
  have e1 : L.enumInt 1 = enumKind TrackerTheorems.NautyCanonIO.nautil.enums :=
    funext fun e => by simp [Linked.enumInt, Linked.enums, h1n]
  have e2 : L.enumInt 2 = enumKind TrackerTheorems.NautyCanonIO.naugraph.enums :=
    funext fun e => by simp [Linked.enumInt, Linked.enums, h2n]
  refine ⟨⟨NL.defn _ _ _ rfl (by decide +kernel), by decide +kernel, ?_, by decide +kernel, ?_, hnr⟩,
    ?_, ?_, hok, hfn, ?_⟩
  · refine Libc.compatB_sound (pairs := []) ?_
    rw [hAu, hu1, hu2]
    simp only [Libc.compatB, Libc.compRelB, Linked.comps, Linked.enumRel, Linked.enums, h1n, h2n, e1, e2]
    decide +kernel
  · rw [hu1]; simp only [Linked.comps, Linked.enums, hT, h1n]
    decide +kernel
  · rw [hT]
    refine .ptr (PtrParam.x86 rfl rfl rfl) (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_
      (.int (IntParam.x86 (n := 4) (sg := true) rfl rfl rfl (by decide)) ?_ .nil))
    · exact fits4' (by omega) (by omega)
    · exact fits4' (by omega) (by unfold TrackerTheorems.NautyCanonIO.nMax at hnM; omega)
  · refine argsOK_of_compatB' (prs := []) ?_ ?_
    · rw [hAu, hu1, hu2, hes]
      simp only [Libc.compatB, Libc.compRelB, Linked.comps, Linked.enumRel, Linked.enums, h1n, h2n, e1, e2]
      decide +kernel
    · simp only [List.length_map, Array.length_toList, List.length_cons, List.length_nil]
      decide +kernel
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact hal
    · simp [Passable, Val.Indet]
    · simp [Passable, Val.Indet]

end

/-! ## The condition -/

section
variable {L : Linked} (NL : NautyLink L) {E : EnvSpec} {P : List Event → Prop} {W Q : State × List Event → Prop}
  {K : BlockId → Prop} {A : Act} {m₀' m₀ : Mem} {S : List Scope} {c : ExprCont} {k : Cont} {stk : List Frame}
  {log : List Event}

theorem wrap4' {h : Nat} (hh : h < 2 ^ 31) : wrapInt true 4 (h : Int) = h :=
  wrapInt_signed (by simp only [show 8 * 4 - 1 = 31 from rfl]; omega)
    (by simp only [show 8 * 4 - 1 = 31 from rfl]; omega) (by decide)

/-- **naugraph.c:206-208** (module documentation): `fix206Next` at refine's
condition `c206 p` (`cond_eq`), `B1` by `pv_b1`, the callee `nextelement` by
`nextOpen` and the calls' checks by `callOK_next`. `split1` holds `h` after
`split1 = hint` (`hint`'s slot, `hh : h < n` the caller's), `active` is the
set `s` (STAGING: the literal `.blk ba 0 .whole`), `m` is `words n`. The
continuation sees `fix206Next`'s outcome with the callee's `RN`. -/
theorem reach_206 (hAu : A.unit = uNaugraph)
    (hfn : FnBlock m₀ (NL.blk uNautil "nextelement") uNautil "nextelement")
    (hbg : NL.blk uNautil "nextelement" < m₀'.next) (hnr : ¬ L.NoreturnFn C.nextDecl)
    (hstk : Internal stk) (hc : NotAsm c) (hIK : VCG.IKeep (fun c => P c.2) K) (hK : ∀ b, K b → b < m₀'.next)
    (hF : FrB true L m₀' A S m₀) (hTab : AllTables NL m₀) (hcl : ∀ b ∈ constBlocks NL, b < m₀'.next)
    {n : Nat} (hnM : n ≤ TrackerTheorems.NautyCanonIO.nMax)
    {sl : Slot} (hl : look S "split1" = some sl) (hlay : sl.lay = .int 4 true 4)
    {sa : Slot} {ba : BlockId} (hla : look S "active" = some sa) (hlaya : sa.lay = .ptr)
    (hva : sa.v = .ptr (.blk ba 0 .whole)) (hba : ba < m₀'.next)
    {s : VSet n} (hS : SetAt m₀ n ba 0 s)
    (hm : IntSlot L A S "m" (TrackerTheorems.Graphs.words n))
    {h : Nat} (hhint : IntSlot L A S "hint" h) (hh : h < n)
    {bc : BlockId} {off len : Nat} {fc : Nat → Int}
    (hp : ∃ s, look S "numcells" = some s ∧ s.lay = .ptr ∧ s.v = .ptr (.blk bc off .whole) ∧
      LayOK L A VerifiedCC.Logic.VCG.Examples.CallEx.tPI .ptr)
    (hA : IntsAt m₀ bc off 4 true len fc) (hlen : 0 < len) (hn : IntSlot L A S "n" n)
    (p : Nat → SrcPos)
    (hI : P log)
    (hk : ∀ r ps w' fp M' log', Wrap.PendIn [] ps w' →
      ((¬ fc 0 < n ∧ r = 0 ∧ ps = [] ∧ M' = m₀ ∧ log' = log) ∨
        (fc 0 < n ∧ ∃ y psB MB psf, OrCR K (Inv206 (RN s ba) m₀ (storeMem m₀ sl.b 4 h) log
          (if s.mem h then 1 else 0)
          [.ptr (.blk ba 0 .whole), .int (TrackerTheorems.Graphs.words n), .int h]
          [.ptr (.blk ba 0 .whole), .int (TrackerTheorems.Graphs.words n), .int (-1)] sl.b)
          (P206 (RN s ba) (storeMem m₀ sl.b 4 h) (if s.mem h then 1 else 0)
            [.ptr (.blk ba 0 .whole), .int (TrackerTheorems.Graphs.words n), .int h]
            [.ptr (.blk ba 0 .whole), .int (TrackerTheorems.Graphs.words n), .int (-1)] sl.b) 3 y psB MB log' ∧
          psB.Perm (psf ++ ps) ∧ PendsFired psf MB M' ∧ r = if y ≠ 0 then 1 else 0)) →
      P log' →
      Reach (openLTS L E) (fun c => P c.2) W Q (.expr (w'.plug (.val (.int r) fp)) c k A stk M', log')) :
    Reach (openLTS L E) (fun c => P c.2) W Q (.expr (.src (c206 p)) c k A stk m₀, log) := by
  have hT := NL.target
  have hok := hF.base.ok
  have hle : m₀'.next ≤ m₀.next := hF.base.chain.next_le
  obtain ⟨ws, hW, hR⟩ := hS
  have hh31 : h < 2 ^ 31 := by unfold TrackerTheorems.NautyCanonIO.nMax at hnM; omega
  have hw := wrap4' hh31
  have hlo : LayOK L A tI (.int 4 true 4) := ⟨rfl, by rw [hT]; rfl⟩
  have hloa : LayOK L A tPS .ptr := ⟨rfl, by rw [hT]; rfl⟩
  have hrb : refBlock ⟨L, A⟩ (.global "nextelement" none) = some (NL.blk uNautil "nextelement") := by
    simp only [refBlock]; rw [hAu]; exact resolve_next NL
  -- The tables.
  have hlb : NL.blk uNautil "leftbit" ∈ constBlocks NL := by
    unfold constBlocks
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨1, List.mem_range.2 (by decide), List.mem_map.2 ⟨"leftbit", by simp, rfl⟩⟩)
  have hbb : NL.blk uNaugraph "bit" ∈ constBlocks NL := by
    unfold constBlocks
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨2, List.mem_range.2 (by decide), List.mem_map.2 ⟨"bit", by simp, rfl⟩⟩)
  have hLB : LbTab (NL.blk uNautil "leftbit") m₀ := (hTab.1 uNautil (by decide)).2.1
  have hBT : BitTab m₀ (NL.blk uNaugraph "bit") := (hTab.1 uNaugraph (by decide)).1
  -- `active`'s words.
  have hSB : SetBlk ba 0 ws m₀ := by
    obtain ⟨⟨blk, hb, ha, ho, hs, -⟩, hc'⟩ := hW
    refine ⟨⟨blk, hb, ha, ho, by simpa using hs⟩, fun i hi => ?_⟩
    have := hc' i (by simpa using hi)
    simpa [wordN, List.getD, List.getElem?_eq_getElem hi] using this
  have hal : m₀.isAlive ba := by
    obtain ⟨⟨blk, hb, ha, -⟩, -⟩ := hSB; exact ⟨blk, hb, ha⟩
  have hPM : MemBelow (PM ws ba (NL.blk uNautil "leftbit")) m₀' :=
    MemBelow.and (memBelow_of_blocks hba fun M M' h he => h.of_blocks he)
      (memBelow_of_blocks (hcl _ hlb) fun M M' h he => h.of_blocks he)
  -- `B1` after `split1 = hint`.
  have hge : m₀'.next ≤ sl.b := hF.slot_ge (lookL_mem hl).1
  have hF₁ := hF.store hl hlay h
  have hl₁ := look_upd_self (v := .int (wrapInt true 4 h)) hl
  have hkeep : ∀ b, b < m₀'.next → (storeMem m₀ sl.b 4 h).blocks b = m₀.blocks b := fun b hb =>
    storeMem_blocks_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hge))
  have hB1 := pv_b1 hT hF₁ (by rw [hAu]; exact NL.units _ _ rfl) hl₁ hlay (by simp [hw])
    ((VerifiedCC.Logic.VCG.Examples.CallEx.look_upd_ne (by decide)).trans hla) hlaya hva (setAt_of_blocks (hkeep ba hba) ⟨ws, hW, hR⟩)
    (by rw [storeMem_next]; exact Nat.lt_of_lt_of_le hba hle) hh
    (by rw [hAu]; exact NL.resolves _ _ _ rfl (.inl (by decide +kernel)))
    (bitTab_of_blocks (hkeep _ (hcl _ hbb)) hBT) (by rw [storeMem_next]; exact Nat.lt_of_lt_of_le (hcl _ hbb) hle) p
  have hH : pureVal ⟨L, A⟩ m₀ (hintE p) = some (h : Int) := hhint.pv hF _ _
  have hes : ∀ (e₁ e₂ e₃ : Ast.Expr), e₁.ty = tPCS → e₂.ty = tI → e₃.ty = tI →
      (#[e₁, e₂, e₃] : Array Ast.Expr).toList.map (·.ty.ty) = [tPCS.ty, tI.ty, tI.ty] := by
    intro e₁ e₂ e₃ h1 h2 h3; simp [h1, h2, h3]
  have hk₂ := callOK_next NL hAu hok hfn hnr hal hnM (z := wrapInt true 4 h) (by rw [hw]; omega) (by rw [hw]; omega)
    (hes _ _ _ rfl rfl rfl) (es := #[actA (p 183) (p 184) (p 185),
      VerifiedCC.Logic.VCG.Examples.CallEx.rdI "m" (p 186) (p 187),
      VerifiedCC.Logic.VCG.Examples.CallEx.rdI "split1" (p 188) (p 189)])
  have hk₃ := callOK_next NL hAu hok hfn hnr hal hnM (z := -1) (by omega) (by omega)
    (hes _ _ _ rfl rfl rfl) (es := #[actA (p 198) (p 199) (p 200),
      VerifiedCC.Logic.VCG.Examples.CallEx.rdI "m" (p 201) (p 202), negOne (p 203) (p 204)])
  have hS' := nextOpen NL (E := E) hnM hR ba P W
  refine fix206Next hT hstk hc hIK hF (fun _ => hH) (fun _ => hB1) (fun _ => ⟨hK, hl, hlay, hlo⟩)
    (fun _ _ => ⟨hrb, hbg, hla, hlaya, hva, hloa, hba, hm⟩) (fun _ _ => hS') (fun _ _ => hk₂) (fun _ _ _ => hk₃)
    (fun _ _ => hPM) (fun _ _ => ⟨hSB, hLB⟩) (fun _ _ => ⟨_, rfl, by rw [hw]; omega, by rw [hw]; exact_mod_cast hh⟩)
    (fun _ _ _ => ⟨-1, rfl, by omega, by omega⟩) hp hA hlen hn hI ?_
  · intro r ps w' fp M' log' hw' hP hI'
    rw [hw] at hP
    exact hk r ps w' fp M' log' hw' hP hI'

end

/-- info: 'LvccNautyProofs.C.Refine206.reach_206' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_206

/-- info: 'LvccNautyProofs.C.Refine206.cond_eq' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms cond_eq

end LvccNautyProofs.C.Refine206

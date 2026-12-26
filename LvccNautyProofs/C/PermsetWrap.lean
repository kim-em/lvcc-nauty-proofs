/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Specs
import TrackerTheorems.VCG.Examples.PermsetOpen

/-!
# `PermsetSpec` against lvcc's `permset_open`: the non-pointer parts

lvcc's `permset_open` (TrackerTheorems/VCG/Examples/PermsetOpen.lean) is an
`OpenSpec` on the literal arguments with precondition `PsPre` and
postcondition the model `permsetModel` in `set2`'s block. This file gives
the two translations `PermsetSpec` needs, apart from the arguments (`ArgsAre`
over `PtrTo`, which waits for `permset_open` over `PtrTo`):

* `psPre_of_spec`: `PermsetSpec`'s precondition, the link `S` and `IFits`'s
  bound of the protected blocks give `PsPre`, with `set1`'s words `ws`
  representing `s` and `perm`'s entries `perm.toList`; v16's offsets
  `o1`, `o2` at 0, as `permset_open` takes them until its offset form.
* `setAt_of_model_at` (any offset `o2`, v16), `setAt_of_model` (offset 0):
  the model's words in `set2`'s block are a `SetAt` of
  `permImage s perm`.
* `iv_mw`: the argument `iv (mw n)` is `permset_open`'s `.int (words n)`.

Each of lvcc's `LiveAt`, `CellsAt`, `Writable` and `BlkAligned` has the same
body as the Spec's `LiveAt`, `CellsAt`, `WritableAt` and `BlkAligned`; the
conversions below are by unfolding.
-/

namespace LvccNautyProofs.C.PermsetWrap

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast Hex.GraphIso.Nauty
  LvccNautyProofs LvccNautyProofs.Spec
open VerifiedCC.Logic.VCG.Examples (PsPre sMem permsetModel model_mem model_length model_lt)

section conv
variable {m : Mem} {b : BlockId}

theorem liveAt_conv {sz al : Nat} (h : Spec.LiveAt m b sz al) : VerifiedCC.Logic.VCG.LiveAt m b sz al := h

theorem liveAt_conv' {sz al : Nat} (h : VerifiedCC.Logic.VCG.LiveAt m b sz al) : Spec.LiveAt m b sz al := h

theorem cellsAt_conv {off w : Nat} {sg : Bool} {cs : List Int} (h : Spec.CellsAt m b off w sg cs) :
    VerifiedCC.Logic.VCG.CellsAt m b off w sg cs := h

theorem cellsAt_conv' {off w : Nat} {sg : Bool} {cs : List Int} (h : VerifiedCC.Logic.VCG.CellsAt m b off w sg cs) :
    Spec.CellsAt m b off w sg cs := h

theorem writable_of_writableAt {sz : Nat} (h : WritableAt m b) : VerifiedCC.Logic.VCG.Writable m b sz := h

end conv

/-- The two `leftbit` tables are the same. -/
theorem lbN_eq (j : Nat) : LvccNautyProofs.lbN j = VerifiedCC.Logic.VCG.lbN j := rfl

/-- A set's words as `permset_open` reads them. -/
theorem sMem_map (ws : List (BitVec 64)) (v : Nat) : sMem (ws.map BitVec.toNat) v = wmem ws v := by
  simp only [sMem, wmem, VerifiedCC.Logic.VCG.Examples.wBit, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ws[v / 64]? with
  | none => simp
  | some w => simp [BitVec.getLsbD]

/-- An `int` array representing `perm` holds `perm.toList`. -/
theorem intArr_eq {cs : List Int} {a : Array Nat} (h : IntArr cs a) : cs = a.toList.map Int.ofNat := by
  obtain ⟨hl, hv⟩ := h
  refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
  have hi : i < a.size := hl ▸ h₁
  have := hv i hi
  rw [List.getElem?_eq_getElem h₁] at this
  simp only [Option.some.injEq] at this
  simp [this]

/-- The block of `leftbit` is a constant block. -/
theorem lb_mem {L : Linked} (S : NautyLink L) : S.blk 1 "leftbit" ∈ constBlocks S := by
  simp only [constBlocks, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons]
  exact .inl ⟨1, by decide, _, .inr (.inl rfl), rfl⟩

/-- The block of `bit` is a constant block. -/
theorem bt_mem {L : Linked} (S : NautyLink L) : S.blk 1 "bit" ∈ constBlocks S := by
  simp only [constBlocks, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons]
  exact .inl ⟨1, by decide, _, .inl rfl, rfl⟩

/-- **`PermsetSpec`'s precondition gives `permset_open`'s** (but for the
arguments), at the offsets `o1 = o2 = 0` that `permset_open` takes until
its offset form lands: `set1`'s words `ws` represent `s`, `perm`'s entries
are `perm.toList`. -/
theorem psPre_of_spec {L : Linked} (S : NautyLink L) {K : BlockId → Prop} (hKc : ∀ b, K b → b ∈ constBlocks S)
    {m : Mem} {n : Nat} {s : VSet n} {perm : Array Nat} {b1 b2 bp : BlockId}
    {o1 o2 : Nat} (ho1 : o1 = 0) (ho2 : o2 = 0)
    (hT : AllTables S m) (hn : n ≤ TrackerTheorems.NautyCanonIO.nMax) (hs : SetAt m n b1 o1 s)
    (hp : NatsAt m bp 0 perm) (hsz : perm.size = n) (hlt : ∀ i (_h : i < n), perm[i]! < n)
    (hl2 : Spec.LiveAt m b2 (o2 + 8 * TrackerTheorems.Graphs.words n) 8) (hW : Writes S m [b2])
    (h1 : b2 ≠ b1) (hbp : b2 ≠ bp) :
    ∃ ws, Rep n ws s ∧
      PsPre L 1 K m n ws perm.toList b1 b2 bp (S.blk 1 "leftbit") (S.blk 1 "bit") (constBlocks S) := by
  subst ho1 ho2
  rw [Nat.zero_add] at hl2
  obtain ⟨ws, hws, hrep⟩ := hs
  obtain ⟨cs, hcs, harr⟩ := hp
  obtain ⟨hbt, hlb, -⟩ := hT.1 1 (by decide)
  obtain ⟨hwa, hnc⟩ := hW b2 (by simp)
  refine ⟨ws, hrep, ?_⟩
  exact
    { target := S.target
      unit := S.units 1 _ rfl
      lb := S.resolves 1 _ "leftbit" rfl (.inr (.inl (by decide)))
      bt := S.resolves 1 _ "bit" rfl (.inr (.inl (by decide)))
      bitLive := hbt.1
      bitV := hbt.2
      lbBlk := hlb.blk
      lbV := fun j hj => by rw [← lbN_eq]; exact hlb.val j hj
      lbC := lb_mem S
      btC := bt_mem S
      cbLt := hT.2
      hKc := hKc
      nMax := by simpa [TrackerTheorems.NautyCanonIO.nMax] using hn
      set1 := cellsAt_conv hws
      set1len := hrep.1
      set1lt := fun v hv => by
        rw [sMem_map, hrep.2 v] at hv
        exact VSet.mem_lt hv
      perm := by rw [← intArr_eq harr]; exact cellsAt_conv hcs
      permlen := by simp [hsz]
      permlt := fun i h => by
        have hi : i < n := by simpa [hsz] using h
        have := hlt i hi
        simpa [Array.getElem!_eq_getD, Array.getD, hsz, hi] using this
      live2 := liveAt_conv hl2
      wr2 := writable_of_writableAt hwa
      notC := hnc
      ne1 := h1
      nep := hbp }

/-- **The model's words are the image's `SetAt`**: in `set2`'s block,
`permsetModel` of `set1`'s words `ws` (representing `s`) and `perm`'s
entries is a set of `words n` words representing `permImage s perm`. -/
theorem setAt_of_model_at {M : Mem} {n : Nat} {b2 : BlockId} {o2 : Nat} {ws : List (BitVec 64)} {s : VSet n}
    {perm : Array Nat}
    (hrep : Rep n ws s) (hsz : perm.size = n) (hlt : ∀ i (_h : i < n), perm[i]! < n)
    (hC : VerifiedCC.Logic.VCG.CellsAt M b2 o2 8 false
      ((permsetModel n (TrackerTheorems.Graphs.words n) (ws.map BitVec.toNat) perm.toList).map Int.ofNat)) :
    SetAt M n b2 o2 (permImage s perm) := by
  obtain ⟨cs, hcs⟩ : ∃ cs, cs = permsetModel n (TrackerTheorems.Graphs.words n) (ws.map BitVec.toNat) perm.toList :=
    ⟨_, rfl⟩
  rw [← hcs] at hC
  have hclt : ∀ c ∈ cs, c < 2 ^ 64 := hcs ▸ model_lt n (TrackerTheorems.Graphs.words n) (ws.map BitVec.toNat) perm.toList
  refine ⟨cs.map (BitVec.ofNat 64), ?_, ?_, fun v => ?_⟩
  · have e : (cs.map (BitVec.ofNat 64)).map (fun w => (w.toNat : Int)) = cs.map Int.ofNat := by
      simp only [List.map_map]
      refine List.map_congr_left fun c hc => ?_
      simp [Nat.mod_eq_of_lt (hclt c hc)]
    show Spec.CellsAt M b2 o2 8 false _
    rw [e]; exact cellsAt_conv' hC
  · simp [hcs, model_length]
  · have hw : wmem (cs.map (BitVec.ofNat 64)) v = sMem cs v := by
      rw [← sMem_map, List.map_map]
      congr 1
      conv => rhs; rw [← List.map_id cs]
      refine List.map_congr_left fun c hc => ?_
      simp [Nat.mod_eq_of_lt (hclt c hc)]
    rw [hw, permImage, VSet.mem_ofFn]
    by_cases hv : v < 64 * TrackerTheorems.Graphs.words n
    · have hm := model_mem (n := n) (ws := ws.map BitVec.toNat) (ps := perm.toList) hv
      rw [← hcs] at hm
      apply Bool.eq_iff_iff.2
      rw [hm]
      constructor
      · rintro ⟨i, hi, hsi, hpi⟩
        have hpi' : perm[i]! = v := by
          simpa [Array.getElem!_eq_getD, Array.getD, List.getD_eq_getElem?_getD, hsz, hi] using hpi
        have hvn : v < n := hpi' ▸ hlt i hi
        rw [sMem_map, hrep.2 i] at hsi
        simp only [hvn, decide_true, Bool.true_and, List.any_eq_true, List.mem_range, Bool.and_eq_true,
          beq_iff_eq]
        exact ⟨i, hi, hsi, hpi'⟩
      · intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, beq_iff_eq] at h
        obtain ⟨-, i, hi, hsi, hpi⟩ := h
        refine ⟨i, hi, by rw [sMem_map, hrep.2 i]; exact hsi, ?_⟩
        simpa [Array.getElem!_eq_getD, Array.getD, List.getD_eq_getElem?_getD, hsz, hi] using hpi
    · have hvn : ¬ v < n := by unfold TrackerTheorems.Graphs.words at hv; omega
      have hl : cs.length = TrackerTheorems.Graphs.words n := by simp [hcs, model_length]
      have hge : cs.length ≤ v / 64 := by rw [hl]; omega
      simp [sMem, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, VerifiedCC.Logic.VCG.Examples.wBit, hvn]

/-- `setAt_of_model_at` at offset 0 (`permset_open`'s `set2`). -/
theorem setAt_of_model {M : Mem} {n : Nat} {b2 : BlockId} {ws : List (BitVec 64)} {s : VSet n} {perm : Array Nat}
    (hrep : Rep n ws s) (hsz : perm.size = n) (hlt : ∀ i (_h : i < n), perm[i]! < n)
    (hC : VerifiedCC.Logic.VCG.CellsAt M b2 0 8 false
      ((permsetModel n (TrackerTheorems.Graphs.words n) (ws.map BitVec.toNat) perm.toList).map Int.ofNat)) :
    SetAt M n b2 0 (permImage s perm) :=
  setAt_of_model_at hrep hsz hlt hC

/-- `PermsetSpec`'s `m` argument is `permset_open`'s. -/
theorem iv_mw (n : Nat) : iv (mw n) = .int (TrackerTheorems.Graphs.words n) := rfl

/-- info: 'LvccNautyProofs.C.PermsetWrap.psPre_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms psPre_of_spec

/-- info: 'LvccNautyProofs.C.PermsetWrap.setAt_of_model_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms setAt_of_model_at

/-- info: 'LvccNautyProofs.C.PermsetWrap.setAt_of_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms setAt_of_model

/-- info: 'LvccNautyProofs.C.PermsetWrap.iv_mw' does not depend on any axioms -/
#guard_msgs in #print axioms iv_mw

end LvccNautyProofs.C.PermsetWrap

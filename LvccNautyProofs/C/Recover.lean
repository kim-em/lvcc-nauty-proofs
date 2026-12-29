/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.RecoverLoop
import LvccNautyProofs.C.PtrTests
import LvccNautyProofs.C.StateKeeps
import LvccNautyProofs.C.CallPre
import LvccNautyProofs.C.CallFrameSteps
import TrackerTheorems.VCG.PermsetFacts
import TrackerTheorems.VCG.PermsetRules

/-!
# `recover` (nauty.c:1068-1086) meets `RecoverSpec`

* `recLoop`: the `ptn` loop (nauty.c:1072-1074) on the frame, `ptn` a
  literal pointer to the cells `cs` of a block `bpt` below the entry
  memory's `next`: at its exit the cells are `cRecoverPtn level cs`. The
  test `ptn[i] > level` is a plain condition on the frame's memory
  (`pv_ptnGt`, `reach_vcg_iteC`), and the store `ptn[i] = NAUTY_INFINITY`
  an integer store into a block that may be shared (`reach_vcg_assignLtS`,
  `StoreOK.ints`: `ptn` is a `malloc` block). Nothing is committed: the
  entry memory moves by byte writes into `bpt` and observations only
  (`SFrame`), so every pointer cell keeps its meaning.
* `recBody`: the body, the loop then `recTail`'s statics.
* `recoverOSpec_blk`: `RecoverSpec`'s Pre and Post, under
  - STAGING (literal ptn argument; lift owner per ALL.txt
    staging-literal-heapptr): the arguments are exactly the templates,
    `args = [pb H.ptn, iv level]`;
  - `hlt : ∀ b ∈ H.g :: heapBlocks H, b < m.next` and
    `hslt : ∀ b ∈ staticBlocks S, b < m.next` (v17 item 15, interim:
    every ghost heap block and every static is a block of the call
    memory, which `NautyState.keeps` needs across the return).
-/

namespace LvccNautyProofs.C.Recover
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs LvccNautyProofs.Spec LvccNautyProofs.C.Statics LvccNautyProofs.Search
  LvccNautyProofs.C.Cheap LvccNautyProofs.C.CallFrameSteps

set_option maxRecDepth 100000 in
theorem rec_names : VCG.paramNames (fb uNauty "recover") = ["ptn", "level"] := by rfl

/-- The parameters' scope. -/
abbrev rS (b bpt : BlockId) (level : Nat) : List Scope :=
  [⟨b, 2, [⟨"ptn", b, .ptr, .ptr (.blk bpt 0 .whole)⟩, ⟨"level", b + 1, .int 4 true 4, .int level⟩]⟩]

/-- The activation at entry. -/
abbrev rA (b : BlockId) : Act :=
  bindFrom (Act.start uNauty (fd uNauty "recover") (fb uNauty "recover")) ["ptn", "level"] b

/-- The local's scope. -/
abbrev iS (c : BlockId) (vi : SV) : Scope := ⟨c, 1, [⟨"i", c, .int 4 true 4, vi⟩]⟩

theorem wrap_inf : wrapInt true 4 2000000002 = nautyInfinity := by
  rw [wrapInt_signed (by decide) (by decide) (by decide)]; rfl

theorem lo0 {L : Linked} (hT : L.target = Target.x86_64_linux) (A : Act) : LayOK L A recB.ty0 (.int 4 true 4) :=
  ⟨rfl, by rw [hT]; rfl⟩

theorem lo1 {L : Linked} (hT : L.target = Target.x86_64_linux) (A : Act) : LayOK L A recB.ty1 .ptr :=
  ⟨rfl, by rw [hT]; rfl⟩

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {stk : List Frame}

/-- **The loop's invariant** at pass `j`: the frame's entry memory `m₁` is
the call's `m` but for `bpt`'s bytes, whose cells are `cRecPrefix level j cs`. -/
def LoopInv (L : Linked) (K : BlockId → Prop) (m : Mem) (A : Act) (b c bpt : BlockId) (level n : Nat) (cs : List Int)
    (j : Nat) (A' : Act) (M : Mem) : Prop :=
  A' = A ∧ j ≤ n ∧ ∃ m₁, Fr L m₁ A (iS c (.int j) :: rS b bpt level) M ∧ (∀ b, K b → b < m₁.next) ∧
    m₁.next = m.next ∧ SFrame m m₁ [bpt] ∧ AttrsFrame m m₁ ∧ Spec.ChangesOnly m m₁ [bpt] ∧
    Spec.CellsAt m₁ bpt 0 4 true (cRecPrefix level j cs) ∧ Writable m₁ bpt 0

theorem look_i {c b bpt : BlockId} {level : Nat} {v : SV} :
    look (iS c v :: rS b bpt level) "i" = some ⟨"i", c, .int 4 true 4, v⟩ := by
  simp only [look, lookL, flat, iS, rS]; rfl

theorem look_ptn {c b bpt : BlockId} {level : Nat} {v : SV} :
    look (iS c v :: rS b bpt level) "ptn" = some ⟨"ptn", b, .ptr, .ptr (.blk bpt 0 .whole)⟩ := by
  simp only [look, lookL, flat, iS, rS]; rfl

theorem look_level {c b bpt : BlockId} {level : Nat} {v : SV} :
    look (iS c v :: rS b bpt level) "level" = some ⟨"level", b + 1, .int 4 true 4, .int level⟩ := by
  simp only [look, lookL, flat, iS, rS]; rfl

theorem L1072_2_eq (p : Nat → SrcPos) : ∃ c st, recB.L1072_2 p = .for (some c) (some st) (recB.L1073_2 p) .expr :=
  ⟨_, _, rfl⟩

set_option maxHeartbeats 4000000 in
/-- **The `ptn` loop** (nauty.c:1072-1074) from pass `j`: at its exit the
frame's entry memory is the call's but for `bpt`'s bytes, its cells
`cRecoverPtn level cs`. -/
theorem recLoop (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) (p : Nat → SrcPos)
    {m : Mem} {A : Act} {b c bpt bn : BlockId} {level n : Nat} {cs : List Int} {P : Ast.Program} {kl : Cont}
    (hu : L.units[A.unit]? = some P) (hsn : SOK L A P m "n" bn) (hnv : IntAt m bn 0 n) (hbn : bn ≠ bpt)
    (hbpt : bpt < m.next) (hcs : cs.length = n) (hn31 : n < 2 ^ 31)
    (hnK : ¬ K bpt)
    (hk : ∀ m₁ M, Fr L m₁ A (iS c (.int n) :: rS b bpt level) M → (∀ b, K b → b < m₁.next) → m₁.next = m.next →
      SFrame m m₁ [bpt] → AttrsFrame m m₁ → Spec.ChangesOnly m m₁ [bpt] →
      Spec.CellsAt m₁ bpt 0 4 true (cRecoverPtn level cs) → Writable m₁ bpt 0 → I (.stmt .null kl A stk M, log) →
      Reach (openLTS L E) I W Q (.stmt .null kl A stk M, log))
    (j : Nat) (M : Mem) (hInv : LoopInv L K m A b c bpt level n cs j A M)
    (hI : I (.stmt (recB.L1072_2 p) kl A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (recB.L1072_2 p) kl A stk M, log) := by
  refine reach_vcg_loop (LoopInv L K m A b c bpt level n cs) (fun j => n - j) ?_ j A M hInv hI
  rintro j A' M' ⟨hA', hjn, m₁, hF₁, hK₁, hn₁, hS₁, hA₁, hc₁, hC₁, hW₁⟩ hI₁ ih
  subst A'
  have hlo := lo0 hT A
  have hsn₁ : SOK L A P m₁ "n" bn := hsn.of hA₁ hn₁
  have hnv₁ : IntAt m₁ bn 0 n := intAt_blocks (hS₁.blocks bn (by simpa using hbn)) hnv
  have hb₁ : bpt < m₁.next := hn₁ ▸ hbpt
  unfold recB.L1072_2 at hI₁ ⊢
  refine reach_vcg_forC hIK hF₁ (cv_cmpStatic hT hF₁ hu hsn₁ hnv₁ look_i rfl rfl rfl hlo .lt) hK₁ hI₁ ?_ ?_
  · -- a pass: `j < n`
    intro cs₁ M₂ hF₂ hK₂ hx hI₂
    have hj : j < n := by
      by_cases h : (j : Int) < n
      · omega
      · simp [cmpNum, h] at hx
    have hjl : j < cs.length := by omega
    have hlenj : j < (cRecPrefix level j cs).length := by rw [cRecPrefix_length]; exact hjl
    have heM : M₂.blocks bpt = m₁.blocks bpt := blocks_lt hF₂ hb₁
    have hb₂ : bpt < M₂.next := Nat.lt_of_lt_of_le hb₁ hF₂.base.chain.next_le
    have hpv := pv_ptnGt hT p (hF₂.ptrVal look_ptn rfl rfl (lo1 hT A)) (cellsAt_of_blocks heM hC₁) hb₂
      (hF₂.pureVal look_i rfl rfl hlo) hlenj (hF₂.pureVal look_level rfl rfl hlo)
    rw [cRecPrefix_get level hjl] at hpv
    rw [L1073_2_eq] at hI₂ ⊢
    refine reach_vcg_iteC hIK hF₂ (condVal_of_pureVal hpv) hK₂ hI₂ ?_ ?_
    · -- `ptn[j] > level`: `ptn[j] = NAUTY_INFINITY`
      intro cs₂ M₃ hF₃ _ hK₃ hx₃ hI₃
      have hgt : cs[j]! > (level : Int) := by
        have : cmpNum .gt cs[j]! level = true := by
          generalize hg : cmpNum .gt cs[j]! (level : Int) = t at hx₃
          cases t
          · simp at hx₃
          · rfl
        simpa [cmpNum] using this
      unfold recB.L1073 at hI₃ ⊢
      have heM3 : M₃.blocks bpt = m₁.blocks bpt := blocks_lt hF₃ hb₁
      have hC₃ : Spec.CellsAt M₃ bpt 0 4 true (cRecPrefix level j cs) := cellsAt_of_blocks heM3 hC₁
      obtain ⟨blk, hblk, hal, hobj, hsz, -⟩ := hC₃.1
      rw [cRecPrefix_length, hcs] at hsz
      have hW3 : Writable M₃ bpt (4 * n) := hW₁.of_blocks heM3
      have hslot : SlotAt M₃ bpt (4 * j) 4 4 := by
        have := CellsAt.slotAt hC₃ hW3 (by rw [cRecPrefix_length, hcs]; omega) (by decide) (Nat.dvd_zero 4) hlenj
        simpa using this
      refine reach_vcg_assignLtS hIK hF₃ (asgL_int (v := 2000000002) ?loc ?vol rfl (by rw [hT]; rfl) hslot
        (by simp [pureVal])) hb₁ StoreOK.ints hnK hK₃ hI₃ ?_
      case loc =>
        refine locVal_derefV ((ptrVal_ptrAdd (k := (j : Int)) (hF₃.ptrVal look_ptn rfl rfl (lo1 hT A))
          (hF₃.pureVal look_i rfl rfl hlo) hblk hal hobj (by omega) (by omega) (by omega)).trans ?_)
        congr 2; omega
      case vol => rfl
      intro M₄ hF₄ hK₄ hI₄
      have hC₄ := CellsAt.set (cellsAt_of_blocks (M := addCons (addCons m₁ cs₁) cs₂) rfl hC₁) hlenj 2000000002
      rw [Nat.zero_add, wrap_inf] at hC₄
      have hstep : cRecPrefix level (j + 1) cs = (cRecPrefix level j cs).set j nautyInfinity := by
        rw [cRecPrefix_succ level hjl]; unfold cRecStep; rw [cRecPrefix_get level hjl]
        split
        · rfl
        · contradiction
      refine Cheap.reach_vcg_nullForInc (pre := true) (inc := true) hIK hF₄ look_i rfl rfl hlo (kl := .int) rfl (kc := .int) rfl (sg' := true) (w := 32) rfl
        (cv_int hT (by omega) (by omega)) (intArith_add_signed ⟨by simp; omega, by simp; omega⟩)
        (cv_int hT (by omega) (by omega)) (v' := ((j + 1 : Nat) : Int))
        (by rw [wrapInt_signed (by simp; omega) (by simp; omega) (by decide)]; push_cast; rfl) hK₄ hI₄ ?_
      intro M₅ hF₅ hI₅
      exact ih (j + 1) A M₅ ⟨rfl, by omega, _, by simpa [upd, updL] using hF₅, hK₄, by rw [setMem_next]; exact hn₁, (((hS₁.trans (SFrame.addCons m₁ cs₁) (Z := [bpt]) (by simp)).trans (SFrame.addCons _ cs₂) (Z := [bpt]) (by simp)).trans (SFrame.setMem _ _ _ _) (Z := [bpt]) (by simp)), AttrsFrame.trans (AttrsFrame.trans (AttrsFrame.trans hA₁ (attrsFrame_addCons m₁ cs₁)) (attrsFrame_addCons _ cs₂)) (attrsFrame_setMem _ _ _ _), sco_setMem (sco_addCons (sco_addCons hc₁ cs₁) cs₂) (by simp) _ _, by rw [hstep]; exact hC₄, (hW₁.of_blocks (M := addCons (addCons m₁ cs₁) cs₂) rfl).setMem _ _⟩
        (by omega) hI₅
    · -- `ptn[j] ≤ level`: nothing
      intro cs₂ M₃ hF₃ _ hK₃ hx₃ hI₃
      have hgt : ¬ cs[j]! > (level : Int) := by
        have : cmpNum .gt cs[j]! level = false := by
          generalize hg : cmpNum .gt cs[j]! (level : Int) = t at hx₃
          cases t
          · rfl
          · simp at hx₃
        simpa [cmpNum] using this
      have hstep : cRecPrefix level (j + 1) cs = cRecPrefix level j cs := by
        rw [cRecPrefix_succ level hjl]; unfold cRecStep; rw [cRecPrefix_get level hjl]
        split
        · contradiction
        · rfl
      refine Cheap.reach_vcg_nullForInc (pre := true) (inc := true) hIK hF₃ look_i rfl rfl hlo (kl := .int) rfl (kc := .int) rfl (sg' := true) (w := 32) rfl
        (cv_int hT (by omega) (by omega)) (intArith_add_signed ⟨by simp; omega, by simp; omega⟩)
        (cv_int hT (by omega) (by omega)) (v' := ((j + 1 : Nat) : Int))
        (by rw [wrapInt_signed (by simp; omega) (by simp; omega) (by decide)]; push_cast; rfl) hK₃ hI₃ ?_
      intro M₅ hF₅ hI₅
      exact ih (j + 1) A M₅ ⟨rfl, by omega, _, by simpa [upd, updL] using hF₅, hK₃, hn₁, ((hS₁.trans (SFrame.addCons m₁ cs₁) (Z := [bpt]) (by simp)).trans (SFrame.addCons _ cs₂) (Z := [bpt]) (by simp)), AttrsFrame.trans (AttrsFrame.trans hA₁ (attrsFrame_addCons m₁ cs₁)) (attrsFrame_addCons _ cs₂), sco_addCons (sco_addCons hc₁ cs₁) cs₂, by rw [hstep]; exact cellsAt_of_blocks rfl hC₁, hW₁.of_blocks rfl⟩
        (by omega) hI₅
  · -- the exit: `j = n`
    intro cs₁ M₂ hF₂ hK₂ hx hI₂
    have hj : j = n := by
      by_cases h : (j : Int) < n
      · simp [cmpNum, h] at hx
      · omega
    subst hj
    have hC₂ := cellsAt_of_blocks (M := addCons m₁ cs₁) rfl hC₁
    rw [cRecPrefix_full level (by omega)] at hC₂
    exact hk _ M₂ hF₂ hK₂ hn₁ (hS₁.trans (SFrame.addCons m₁ cs₁) (Z := [bpt]) (by simp))
      (AttrsFrame.trans hA₁ (attrsFrame_addCons m₁ cs₁)) (sco_addCons hc₁ cs₁) hC₂ (hW₁.of_blocks rfl) hI₂

end

theorem sframe_fresh {m M : Mem} {X : List BlockId} (h : SFrame m M X) (hfr : Mem.Fresh m) : Mem.Fresh M :=
  fun b hb => by
    have := h.shape b
    rw [hfr b (by rw [← h.next]; exact hb)] at this
    cases hM : M.blocks b with
    | none => rfl
    | some _ => rw [hM] at this; cases this

theorem nodup_map_on {α β : Type} {f : α → β} : ∀ {l : List α}, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) →
    l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: t, hinj, hl => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on (fun x hx y hy h => hinj x (.tail _ hx) y (.tail _ hy) h) hl.2⟩
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
    exact hl.1 (hinj a (.head _) x (.tail _ hx) he.symm ▸ hx)

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {stk : List Frame}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **`recover`'s body** (nauty.c:1071-1085) from the search state at the
call memory `m`: at its end the memory holds the search state `recover`
gives, changed only in `ptn` and the statics. -/
theorem recBody {NS : NautyLink L} (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K)
    {n inf : Nat} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Hex.GraphIso.Nauty.Search n} {H : Heap} {level : Nat}
    (m M : Mem) (hK : ∀ b, K b → b < m.next) (hKc : ∀ b, K b → b ∈ constBlocks NS)
    (hs : NautyState NS m H inf ctx st) (hap : HeapApart NS H) (hfr : Mem.Fresh m)
    (hsz : st.ptn.size = n) (hn : n ≤ TrackerTheorems.NautyCanonIO.nMax) (hl : level ≤ n)
    (hlt : ∀ b ∈ H.g :: heapBlocks H, b < m.next) (hslt : ∀ b ∈ staticBlocks NS, b < m.next)
    (hF : Fr L m (rA m.next) (rS m.next H.ptn level) M) (p : Nat → SrcPos)
    (hk : ∀ (a' : Act) M', a'.fn = fd uNauty "recover" → a'.unit = uNauty →
      NautyState NS M' H inf ctx (Hex.GraphIso.Nauty.recover inf level st) →
      Spec.ChangesOnly m M' (H.ptn :: staticBlocks NS) → MemOK M' →
      I (.stmt .null .stop a' stk M', log) → Reach (openLTS L E) I W Q (.stmt .null .stop a' stk M', log))
    (hI : I (.stmt (recB.body p) (.endBlock (List.range' m.next 2) .stop) (rA m.next) stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (recB.body p) (.endBlock (List.range' m.next 2) .stop) (rA m.next) stk M, log) := by
  have hu : L.units[(bindFrom (rA m.next) ["i"] M.next).unit]? = some TrackerTheorems.NautyCanonIO.nauty :=
    PtrTests.units_of_state NS rfl
  have hpt : H.ptn ∈ H.g :: heapBlocks H := List.mem_cons_of_mem _ (by simp [heapBlocks])
  have hbpt : H.ptn < m.next := hlt _ hpt
  have hpS : H.ptn ∉ staticBlocks NS := (hap.2.1 H.ptn hpt).1
  have hpC : H.ptn ∉ constBlocks NS := (hap.2.1 H.ptn hpt).2
  have hnK : ¬ K H.ptn := fun h => hpC (hKc _ h)
  have hsK : ∀ b ∈ staticBlocks NS, ¬ K b := fun b hb h => hap.2.2.2 b hb (hKc _ h)
  have hsP : ∀ b ∈ staticBlocks NS, b ∉ [H.ptn] := fun b hb h => hpS (List.mem_singleton.mp h ▸ hb)
  obtain ⟨cs, hC, hpa⟩ := hs.ptn
  have hcs : cs.length = n := by rw [hpa.1, hsz]
  have hW : Writable m H.ptn 0 := fun blk h => hs.writable H.ptn (List.mem_append_right _ (by simp [heapBlocks])) blk h
  have hex : ∀ {b v}, IntAt m b 0 v → ∃ blk, m.blocks b = some blk := fun h =>
    let ⟨blk, hb, _⟩ := h.1; ⟨blk, hb⟩
  have hn' : n ≤ 2 ^ 23 := by unfold TrackerTheorems.NautyCanonIO.nMax at hn; omega
  unfold recB.body recB.L1072_4 recB.L1072_3 at hI ⊢
  c_rule reach_vcg_block
  c_rule reach_nullSeq
  c_rule reach_vcg_initNone
  c_rule reach_nullSeq
  c_rule reach_block_nil
  c_rule reach_nullSeq
  unfold recB.L1072
  c_rule reach_vcg_assign
  c_rule reach_nullSeq
  have hsn := PtrTests.sok_of_state (A := bindFrom (rA m.next) ["i"] M.next) (name := "n") hs hfr rfl
    (.inr (.inl (by decide))) (by decide) (by simp [staticBlocks]) (hex hs.n_eq)
  refine recLoop hT hIK p hu hsn hs.n_eq (fun h => hpS (by rw [← h]; simp [staticBlocks]))
    hbpt hcs (by omega) hnK ?_ 0 _
    ⟨rfl, Nat.zero_le _, m, hF_1, hK, rfl, (SFrame.refl m).mono (by simp), fun b blk h => ⟨blk, h, rfl, rfl, rfl⟩,
      Spec.ChangesOnly.refl hfr _, by rw [cRecPrefix_zero]; exact hC, hW⟩ hI_11
  intro m₁ M₁ hF₁ hK₁ hn₁ hS₁ hA₁ _ hC₁ _ hI₁
  refine reach_nullSeqEnd hIK hI₁ fun hI₁ => ?_
  refine reach_vcg_endNil hIK hI₁ fun hI₁ => ?_
  refine reach_nullSeq hIK hI₁ fun hI₁ => ?_
  have hsub : ∀ x ∈ ["noncheaplevel", "eqlev_first", "gca_canon", "eqlev_canon", "comp_canon", "getcanon"],
      x ∈ statics0 := by decide
  have h0 : (statics0.map (NS.blk 0)).Nodup := by
    have := hap.2.2.1
    unfold staticBlocks at this
    exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp this).1).1).1
  have hnd : ([NS.blk 0 "noncheaplevel", NS.blk 0 "eqlev_first", NS.blk 0 "gca_canon", NS.blk 0 "eqlev_canon",
      NS.blk 0 "comp_canon", NS.blk 0 "getcanon"]).Nodup :=
    nodup_map_on (f := NS.blk 0) (fun x hx y hy h => inj_of_nodup_map h0 (hsub x hx) (hsub y hy) h)
      (by decide)
  have hm1 : NS.blk 0 "noncheaplevel" ∈ staticBlocks NS := by simp [staticBlocks]
  have hm2 : NS.blk 0 "eqlev_first" ∈ staticBlocks NS := by simp [staticBlocks]
  have hm3 : NS.blk 0 "gca_canon" ∈ staticBlocks NS := by simp [staticBlocks]
  have hm4 : NS.blk 0 "eqlev_canon" ∈ staticBlocks NS := by simp [staticBlocks]
  have hm5 : NS.blk 0 "comp_canon" ∈ staticBlocks NS := by simp [staticBlocks]
  have hm6 : NS.blk 0 "getcanon" ∈ staticBlocks NS := by simp [staticBlocks]
  have sok : ∀ {s : String}, (∃ g ∈ TrackerTheorems.NautyCanonIO.nauty.globals.toList, g.symbol = s ∧
      g.status ≠ .declaration) →
      (TrackerTheorems.NautyCanonIO.nauty.globals.toList.find? (·.symbol == s)).any (·.type.quals.volatile) = false →
      NS.blk 0 s ∈ staticBlocks NS → ∀ {v}, IntAt m (NS.blk 0 s) 0 v →
      SOK L (bindFrom (rA m.next) ["i"] M.next) TrackerTheorems.NautyCanonIO.nauty m₁ s (NS.blk 0 s) :=
    fun hg hv hmem _ hi => (PtrTests.sok_of_state (A := bindFrom (rA m.next) ["i"] M.next) hs hfr rfl (.inr (.inl hg)) hv hmem (hex hi)).of hA₁ hn₁
  have ib : ∀ {b v}, b ∈ staticBlocks NS → IntAt m b 0 v → IntAt m₁ b 0 v :=
    fun hb hi => intAt_blocks (hS₁.blocks _ (hsP _ hb)) hi
  refine recTail hT hIK hK₁ hF₁ p hu look_level rfl rfl (lo0 hT _) (by omega) (by omega) hnd
    (sok (by decide) (by decide) hm1 hs.noncheaplevel) (sok (by decide) (by decide) hm2 hs.eqlev_first)
    (sok (by decide) (by decide) hm3 hs.gca_canon) (sok (by decide) (by decide) hm4 hs.eqlev_canon)
    (sok (by decide) (by decide) hm5 hs.comp_canon) (sok (by decide) (by decide) hm6 hs.options.1)
    ⟨hsK _ hm1, hsK _ hm2, hsK _ hm3, hsK _ hm4, hsK _ hm5⟩ (lv := levelsOf st)
    ⟨ib hm1 hs.noncheaplevel, ib hm2 hs.eqlev_first, ib hm3 hs.gca_canon, ib hm4 hs.eqlev_canon,
      ib hm5 hs.comp_canon⟩ (ib hm6 hs.options.1) hI₁ ?_
  intro m₇ M₇ hF₇ hK₇ hn₇ hlv₇ hbl₇ hA₇ hS₇ hI₇
  refine reach_nullSeqEnd hIK hI₇ fun hI₇ => ?_
  refine reach_vcg_end hIK hF₇ hI₇ fun M₈ hF₈ _ hI₈ => ?_
  refine reach_vcg_end hIK hF₈ hI₈ fun M₉ hF₉ _ hI₉ => ?_
  obtain ⟨hkp, hok⟩ := FrB.ret hF₉ (k := .stop) rfl
  have hkp' : Keeps m₇ M₉ := by simpa [Cont.scopes, Mem.freeAll] using hkp
  have hSF : SFrame m m₇ (H.ptn :: recNames.map (NS.blk 0)) :=
    hS₁.trans hS₇ (fun b h => h.elim (fun h => List.mem_cons.mpr (.inl (List.mem_singleton.mp h)))
      (fun h => List.mem_cons_of_mem _ h))
  have hnn : m₇.next = m.next := hn₇.trans hn₁
  have hfr₇ : Mem.Fresh m₇ := sframe_fresh hSF hfr
  have hm := recover_model inf level st hsz hpa
  rw [← hm.2] at hlv₇
  obtain ⟨v1, v2, v3, v4, v5⟩ := hlv₇
  have hC₇ : Spec.CellsAt m₇ H.ptn 0 4 true (cRecoverPtn level cs) :=
    cellsAt_of_blocks (hbl₇ H.ptn (by
      intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h <;> exact hpS (h ▸ by simp [staticBlocks]))) hC₁
  have hst := NautyState.frameRecover hs hap hSF.blocksFrame hSF.ptrsFrame (AttrsFrame.trans hA₁ hA₇)
    hSF.shapeKept (Nat.le_of_eq hnn.symm) (by obtain ⟨_, e⟩ := hSF.rest; rw [e]) ⟨_, hC₇, hm.1⟩
    v1 v2 v3 v4 v5
  have hst' : NautyState NS m₇ H inf ctx (Hex.GraphIso.Nauty.recover inf level st) := by
    rw [recover_frame inf level st]; exact hst
  refine hk _ M₉ rfl rfl (LvccNautyProofs.C.NautyState.keeps hst' hkp' hfr₇ (fun b h => hnn ▸ hlt b h) (fun b h => hnn ▸ hslt b h)) ?_
    (by simpa [Cont.scopes, Mem.freeAll] using hok) hI₉
  refine sco_keeps (hSF.changesOnly hfr fun b hb => ?_) hkp'
  rcases List.mem_cons.mp hb with h | h
  · exact h ▸ List.mem_cons_self
  · refine List.mem_cons_of_mem _ ?_
    simp only [recNames, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h <;> exact h ▸ by simp [staticBlocks]

/-- info: 'LvccNautyProofs.C.Recover.recBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recBody

end

set_option maxRecDepth 100000 in
theorem rec_size : (fb uNauty "recover").params.size = 2 := by decide

end LvccNautyProofs.C.Recover

namespace LvccNautyProofs.Spec
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
open Hex.GraphIso.Nauty TrackerTheorems.NautyCanonIO

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`recover` meets its `OSpec`**: `RecoverSpec`'s Pre and Post, under
STAGING (literal ptn argument; lift owner per ALL.txt staging-literal-heapptr):
the arguments are exactly the templates, `args = [pb H.ptn, iv level]`; and
the interim `hlt`/`hslt` (v17 item 15): every ghost heap block and every
static is below the call memory's `next`. The Post adds that `recover`
returns no value (`r = .void`), which a caller's `reach_vcg_callGStmt` asks. -/
theorem recoverOSpec_blk {L : Linked} (S : NautyLink L) {E : EnvSpec} {I W : State × List Event → Prop}
    (hI : IFits S I) (n inf : Nat) (ctx : Ctx n) (st : Search n) (H : Heap) (level : Nat) :
    OSpec (L := L) E I W uNauty (fd uNauty "recover") (fb uNauty "recover")
      (fun args m => args = [pb H.ptn, iv level] ∧ (∀ b ∈ H.g :: heapBlocks H, b < m.next) ∧
        (∀ b ∈ staticBlocks S, b < m.next) ∧
        AllTables S m ∧ ArgsAre m args [pb H.ptn, iv level] ∧ n ≤ nMax ∧ inf = n + 2 ∧ level ≤ n ∧
        st.ptn.size = n ∧ NautyState S m H inf ctx st ∧ HeapApart S H)
      (fun _ m r M => NautyState S M H inf ctx (Hex.GraphIso.Nauty.recover inf level st) ∧
        ChangesOnly m M (H.ptn :: staticBlocks S) ∧ r = .void) := by
  obtain ⟨Kp, hIK, hKc, -⟩ := hI
  rintro log Q m stk args - hIe hok ⟨rfl, hlt, hslt, hAT, -, hn, -, hl, hsz, hs, hap⟩ hk
  have hfr : Mem.Fresh m := hok.fresh
  unfold VerifiedCC.Logic.VCG.entryState at hIe ⊢
  rw [C.Recover.rec_size, C.Recover.rec_names] at hIe ⊢
  refine reach_vcg_entry (xs := ["ptn", "level"]) (ls := [.ptr, .int 4 true 4]) hok rfl rfl (by decide)
    ?hp hIe (fun M' _ hF hI' => ?_)
  case hp =>
    have hT : L.target = .x86_64_linux := S.target
    have hn' : level < 2 ^ 31 := by unfold nMax at hn; omega
    refine ParamsOK.consPtr ?p1 ?v1 (ParamsOK.consInt ?p2 ?x2 ?v2 ParamsOK.nil')
    case x2 => show Fits true 4 ((level : Nat) : Int); simp only [Fits, ↓reduceIte]; omega
    all_goals c_side
  obtain ⟨p, hp⟩ := C.Recover.recB.eq
  rw [hp] at hI' ⊢
  refine C.Recover.recBody S.target hIK m M' (fun b hb => hAT.2.1 b (hKc b hb)) hKc hs hap hfr hsz hn hl hlt hslt hF p
    ?_ hI'
  intro a' M₂ hfn hu hNS hCO hok₂ hI₂
  refine Only.reachSame hIK only_nullStop rfl rfl hI₂ fun hI₃ => ?_
  exact hk .stop M₂ a' .void log hI₃ hfn hu (by simpa [Cont.scopes, Mem.freeAll] using hok₂)
    (by simp only [Cont.scopes, Mem.freeAll]; exact ⟨trivial, hNS, hCO, trivial⟩)

/-- info: 'LvccNautyProofs.Spec.recoverOSpec_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recoverOSpec_blk

end LvccNautyProofs.Spec

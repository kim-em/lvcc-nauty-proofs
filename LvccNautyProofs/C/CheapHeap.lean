/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.CheapBody
import TrackerTheorems.VCG.HeapIte

/-!
# `cheapautom`'s body through a heap `ptn` (naugraph.c:496-515), prepared

`CheapBody.lean` proves the body with `ptn` a literal pointer. Here `ptn`'s
slot holds any `q` with `VCG.PtrTo m q bpt 0` (a `malloc` result, still
ambiguous), as `ArgsAre` passes it. The reads through `q` are:

* naugraph.c:507 `if (ptn[i] > level)`: `reach_vcg_iteTo` on the cell of
  `ptn`'s slot (`pv507`, the test's value in the view);
* naugraph.c:510 `while (ptn[++i] > level) {}`: the premise
  `WhileIdxToRule`, the shape expected of ad4a's generalisation of
  `reach_vcg_whileIdxF` to `PtrTo` (positive index). It is a hypothesis of
  `cheapBodyH`, to be discharged by the rule when it lands.

Each heap test may make `q`'s choice, so the frame's base moves: the loops'
invariants hold of some base `m₀` with `Base m m₀ q bpt` (the entry memory
`m` with only choices made, the same `next`, `q` still `PtrTo` its block).
At the return, `ChangesOnly m₀ …` is `ChangesOnly m …` (`ChangesOnly.of_heapFrame`),
and `ptn`'s integers are read from any base (`IntsAt.of_heapFrame`).
-/

namespace LvccNautyProofs.C.CheapHeap
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs LvccNautyProofs.Spec LvccNautyProofs.C.Cheap

/-! ### Across a change of choices -/

/-- **`PtrTo` survives choices made** (`HeapFrame`: blocks, lifetimes and
sizes kept, a choice only made, as `true`), for a pointer into its block. -/
theorem ptrTo_heapFrame {m M : Mem} {X : List BlockId} {q : Ptr} {b : BlockId} {off : Nat}
    (hH : HeapFrame m M X) (h : VCG.PtrTo m q b off) (hlt : off < m.blockSize b) : VCG.PtrTo M q b off := by
  have hc : ∀ i, M.choiceOf i = m.choiceOf i ∨ (m.choiceOf i = none ∧ M.choiceOf i = some true) := hH.choice
  rcases h with h | ⟨rfl, b₁, i, hne, rfl, hci⟩
  · cases q with
    | blk => left; simpa [Mem.norm] using h
    | addr => simp [Mem.norm] at h
    | amb b₁ b₂ i s =>
      left
      rcases hc i with e | ⟨hn, ht⟩
      · simp only [Mem.norm, e, hH.alive, hH.size] at h ⊢; exact h
      · simp only [Mem.norm, hn] at h
        simp only [Mem.norm, ht]
        split at h
        · split at h
          · cases h
          · exact h
        · cases h; omega
  · rcases hc i with e | ⟨-, ht⟩
    · exact .inr ⟨rfl, b₁, i, hne, rfl, e.trans hci⟩
    · left; simp [Mem.norm, ht]

/-- **`PtrTo` in a frame's memory** from its base, for a pointer whose
blocks are the caller's. -/
theorem ptrTo_ofFr {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} (hF : Fr L m₀ A S M)
    {q : Ptr} {b : BlockId} {off : Nat} (h : VCG.PtrTo m₀ q b off) (hb : b < m₀.next)
    (hq : ∀ b₁ b₂ i s, q = .amb b₁ b₂ i s → b₁ < m₀.next ∧ b₂ < m₀.next) : VCG.PtrTo M q b off := by
  obtain ⟨hch, hrep⟩ := hF.choice
  have hbl := fun {x : BlockId} (hx : x < m₀.next) => hF.base.chain.blocks_lt hx
  refine h.mono (fun _ _ i _ _ => by simp only [Mem.choiceOf, hch, hrep])
    (fun ha => by simpa [Mem.aliveB, hbl hb] using ha) (by simp [Mem.blockSize, hbl hb]) ?_
  intro b₁ b₂ i s e
  obtain ⟨h1, h2⟩ := hq b₁ b₂ i s e
  exact ⟨fun ha => by simpa [Mem.aliveB, hbl h1] using ha, fun ha => by simpa [Mem.aliveB, hbl h2] using ha⟩

/-- **The call changed only `bs`, from a base with choices made.** -/
theorem ChangesOnly.of_heapFrame {m m₀ M : Mem} {X : List BlockId} {bs : List BlockId} (hH : HeapFrame m m₀ X)
    (hX : X = []) (hn : m₀.next = m.next) (h : ChangesOnly m₀ M bs) : ChangesOnly m M bs := by
  subst hX
  refine ⟨hn ▸ h.1, fun b hb hbs => ?_⟩
  rw [h.2 b (hn ▸ hb) hbs, hH.blocks b (by simp)]

/-- **The caller's integers at a base with choices made.** -/
theorem IntsAt.of_heapFrame {m m₀ : Mem} {b : BlockId} {off n : Nat} {sg : Bool} {len : Nat} {f : Nat → Int}
    (h : IntsAt m b off n sg len f) (hH : HeapFrame m m₀ []) (hn : m₀.next = m.next) : IntsAt m₀ b off n sg len f :=
  h.of_blocks (by rw [hn]; exact Nat.le_refl _) (hH.blocks b (by simp))

/-- **A base of the frame**: the entry memory `m` with only choices made,
the same `next`, `q` still pointing to the start of `bpt`. -/
structure Base (m m₀ : Mem) (q : Ptr) (bpt : BlockId) : Prop where
  hf : HeapFrame m m₀ []
  next : m₀.next = m.next
  ptr : VCG.PtrTo m₀ q bpt 0

theorem Base.refl {m : Mem} {q : Ptr} {bpt : BlockId} (h : VCG.PtrTo m q bpt 0) : Base m m q bpt :=
  ⟨HeapFrame.refl m, rfl, h⟩

/-- A base moved by a heap test is a base. -/
theorem Base.step {m m₀ m₀' : Mem} {q : Ptr} {bpt : BlockId} (hB : Base m m₀ q bpt) (hH : HeapFrame m₀ m₀' [])
    (hn : m₀'.next = m₀.next) (hsz : 0 < m₀.blockSize bpt) : Base m m₀' q bpt :=
  ⟨by simpa using hB.hf.trans hH, hn.trans hB.next, ptrTo_heapFrame hH hB.ptr hsz⟩

/-! ### The frame with `ptn` holding `q` -/

/-- The parameters' scope, `ptn` holding `q`. -/
abbrev cSq (b : BlockId) (q : Ptr) (level n : Nat) : List Scope :=
  [⟨b, 4, [⟨"ptn", b, .ptr, .ptr q⟩, ⟨"level", b + 1, .int 4 true 4, .int level⟩,
    ⟨"digraph", b + 2, .int 4 true 4, .int 0⟩, ⟨"n", b + 3, .int 4 true 4, .int n⟩]⟩]

/-- `ptn`'s slot as a heap cell. -/
abbrev ptnCell (b : BlockId) (q : Ptr) (bpt : BlockId) : HCell := ⟨b, 0, q, bpt, 0⟩

theorem hdisj_one (c : HCell) : HDisj [c] := by
  intro c₁ h₁ c₂ h₂ _ _ _
  simp only [List.mem_singleton] at h₁ h₂; subst h₁ h₂; exact ⟨rfl, rfl⟩

/-! ### The test at naugraph.c:507 in the view -/

/-- The caller's integers in the view. -/
theorem IntsAt.to_hview {M : Mem} {E : List HCell} (hE : ∀ c ∈ E, ptrCellAt M c.sb c.so 8 = some c.q)
    {b : BlockId} {off n : Nat} {sg : Bool} {len : Nat} {f : Nat → Int} (h : IntsAt M b off n sg len f) :
    IntsAt (hview M E) b off n sg len f := by
  obtain ⟨hlt, ⟨blk, hb, ha, ho, hs⟩, hc⟩ := h
  refine ⟨by rw [hview_next]; exact hlt, ⟨wblk E b blk, by rw [hview_blocks, hb]; rfl, ha, ho, hs⟩,
    fun i hi => cellValAt_to_hview hE (hc i hi)⟩

theorem pv_cmp {X : Ctx} {m : Mem} {o : CmpOp} {k : CmpKind} {a b : Ast.Expr} {fe : Bool} {ty : QualType}
    {cat : ValueCat} {l : SrcPos} {x y : Int} (hk : cmpIsInt k = true) (ha : intTy a.ty = true)
    (hb : intTy b.ty = true) (hx : pureVal X m a = some x) (hy : pureVal X m b = some y) :
    pureVal X m (.mk (.cmp o k a b fe) ty cat l) = some (if cmpNum o x y then 1 else 0) := by
  simp [pureVal, hk, ha, hb, hx, hy]

/-- An integer local's read in the view. -/
theorem pv_local_hview {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} (hF : Fr L m₀ A S M)
    {E : List HCell} (hE : ∀ c ∈ E, ptrCellAt M c.sb c.so 8 = some c.q) {x : String} {s : Slot}
    (hl : look S x = some s) {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {z : Int}
    (hv : s.v = .int z) {t t' : QualType} (hlo : LayOK L A t (.int n sg al)) {l₁ l₂ : SrcPos} {f₁ f₂ : Bool}
    {rp : List ConvKind} {c : ValueCat} :
    VerifiedCC.Logic.pureVal ⟨L, A⟩ (hview M E)
      (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) f₁ f₂ rp) t' c l₂) = some z := by
  have h := readVal_to_hview hE (hF.readVal hl hlay hv hlo)
  simpa [VerifiedCC.Logic.pureVal] using h

/-! ### The premise for naugraph.c:510 -/

/-- **The expected rule for `while (O[++x] op R) body` through a `PtrTo`
pointer** (ad4a's generalisation of `reach_vcg_whileIdxF`, pending):
`reach_vcg_whileIdx` with `O`'s value any `p` with `PtrTo M p bo off` and a
positive index, the test possibly making `p`'s choice, so the branches see
a frame over a moved base (`HeapFrame m₀ m₀' []`, the same `next`), as
`reach_vcg_iteTo`'s. `cheapBodyH` takes it as a hypothesis. -/
def WhileIdxToRule : Prop :=
  ∀ {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {kk : Cont} {stk : List Frame},
    VCG.IKeep I K → Fr L m₀ A Sc M → ∀ {x : String} {s : Slot}, look Sc x = some s → ∀ {n : Nat}
    {sg : Bool} {al : Nat}, s.lay = .int n sg al → ∀ {z : Int}, s.v = .int z → ∀ {t : QualType}
    {l : SrcPos}, LayOK L A t (.int n sg al) → ∀ {kl : IntKind}, t.ty = .int kl → ∀ {pre inc : Bool}
    {kd : ArithKind} {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int},
    ct.ty = .int kc → arithIntOf kd = some (sg', w) →
    intArith (if inc then .add else .sub) sg' w (convInt L.target kc z) 1 = some r →
    ∀ {O : Ast.Expr} {bo : BlockId} {off : Nat} {p : Ptr}, ptrVal ⟨L, A⟩ M O = some p → VCG.PtrTo M p bo off →
    (∀ e₀, Sub e₀ O → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀) →
    LoadsAvoid ⟨L, A⟩ M s.b O →
    ∀ {ne : Nat} {sge : Bool} {len : Nat} {f : Nat → Int}, IntsAt M bo off ne sge len f → bo ≠ s.b →
    0 < incVal L.target pre kl z r → incVal L.target pre kl z r < len →
    ∀ {tyI : QualType} {catI : ValueCat} {locI : SrcPos} {tP : QualType} {catP : ValueCat} {locP : SrcPos}
    {sb : Bool} {tL : QualType} {lL : SrcPos} {kC : IntKind}, tL.ty = .int kC →
    tL.quals.volatile = false → accessOf L.target (L.enums A.unit) tL = some (.int ne sge, ne) →
    volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd O (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l)
      kd ct fe) tyI catI locI) ne false) tP catP locP) sb) tL .lvalue lL) = true →
    ∀ {cL fL : Bool} {rL : List ConvKind} {tC : QualType} {catC : ValueCat} {lC : SrcPos}, tC.ty = .int kC →
    ∀ {o : CmpOp} {kcm : CmpKind} {R : Ast.Expr} {fe' : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {y : Int}, cmpIsInt kcm → pureVal ⟨L, A⟩ M R = some y →
    (∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀) →
    LoadsAvoid ⟨L, A⟩ M s.b R → ∀ {v' : Int}, wrapInt sg n (convInt L.target kl r) = v' →
    ∀ {body : Stmt}, (∀ b, K b → b < m₀.next) →
    let C : Ast.Expr := .mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc
    I (.stmt (.while C body) kk A stk M, log) →
    (cmpRes o (f (incVal L.target pre kl z r).toNat) y ≠ 0 → ∀ m₀' M', Fr L m₀' A (upd Sc x (.int v')) M' →
      HeapFrame m₀ m₀' [] → m₀'.next = m₀.next →
      I (.stmt body (.loopWhile C body kk) A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopWhile C body kk) A stk M', log)) →
    (cmpRes o (f (incVal L.target pre kl z r).toNat) y = 0 → ∀ m₀' M', Fr L m₀' A (upd Sc x (.int v')) M' →
      HeapFrame m₀ m₀' [] → m₀'.next = m₀.next →
      I (.stmt .null kk A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null kk A stk M', log)) →
    Reach (openLTS L E) I W Q (.stmt (.while C body) kk A stk M, log)

/-! ### naugraph.c:507 through the cell of `ptn` -/

/-- The test of naugraph.c:507. -/
noncomputable def c507 (p : Nat → SrcPos) : Ast.Expr :=
  match cheapB.L507 p with
  | .ite c _ _ => c
  | _ => .mk (.intConst 0) cheapB.ty1 .rvalue (p 0)

theorem L507_eq (p : Nat → SrcPos) : cheapB.L507 p = .ite (c507 p) (cheapB.L509_2 p) .null := rfl

theorem layOK_int {L : Linked} (hT : L.target = Target.x86_64_linux) (A : Act) :
    LayOK L A cheapB.ty1 (.int 4 true 4) := by
  refine ⟨rfl, ?_⟩; rw [hT]; rfl

theorem layOK_ptr {L : Linked} (hT : L.target = Target.x86_64_linux) (A : Act) : LayOK L A cheapB.ty2 .ptr := by
  refine ⟨rfl, ?_⟩; rw [hT]; rfl

theorem hfrag507 (p : Nat → SrcPos) : HFrag (c507 p) := by
  unfold c507 cheapB.L507
  exact .cmp (.conv (.inl rfl) (.deref (.ptrAdd (.conv (.inl rfl) .var) (.conv (.inl rfl) .var)))) (.conv (.inl rfl) .var)

/-- **The cell of `ptn`'s slot**, from the frame's base. -/
theorem hcells_ptn {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} (hF : Fr L m₀ A S M) {b : BlockId}
    {q : Ptr} {bpt : BlockId} (hl : look S "ptn" = some ⟨"ptn", b, .ptr, .ptr q⟩) (hp : VCG.PtrTo m₀ q bpt 0)
    (hqb : ∀ b₁ b₂ i s, q = .amb b₁ b₂ i s → b₁ < m₀.next ∧ b₂ < m₀.next) {n : Nat} {f : Nat → Int}
    (hA : IntsAt m₀ bpt 0 4 true n f) (hn : 0 < n) : HCells M [ptnCell b q bpt] := by
  intro c hc
  simp only [List.mem_singleton] at hc; subst hc
  obtain ⟨hs, -⟩ := lookL_mem hl
  have hok := hF.base.slots _ hs
  have hA' := hA.ofFr hF
  obtain ⟨-, ⟨blk, hb, ha, -, hsz⟩, -⟩ := hA'
  refine ⟨hok.val.1, ptrTo_ofFr hF hp hA.lt hqb, by simp [Mem.aliveB, hb, ha], ?_⟩
  simp only [Mem.blockSize, hb]; omega

/-- **The test's value in the view**: `ptn[i] > level`. -/
theorem pv507 {L : Linked} (hT : L.target = Target.x86_64_linux) {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}
    (hF : Fr L m₀ A S M) {b : BlockId} {q : Ptr} {bpt : BlockId}
    (hl : look S "ptn" = some ⟨"ptn", b, .ptr, .ptr q⟩) {bi bl : BlockId} {i level : Nat}
    (hli : look S "i" = some ⟨"i", bi, .int 4 true 4, .int i⟩)
    (hll : look S "level" = some ⟨"level", bl, .int 4 true 4, .int level⟩)
    {n : Nat} {f : Nat → Int} (hA : IntsAt M bpt 0 4 true n f) (hi : i < n)
    (hE : HCells M [ptnCell b q bpt]) (p : Nat → SrcPos) :
    pureVal ⟨L, A⟩ (hview M [ptnCell b q bpt]) (c507 p) = some (if cmpNum .gt (f i) level then 1 else 0) := by
  have hE' : ∀ c ∈ [ptnCell b q bpt], ptrCellAt M c.sb c.so 8 = some c.q := fun c hc => (hE c hc).1
  have hlit : ptrCellAt (hview M [ptnCell b q bpt]) b 0 8 = some (.blk bpt 0 .whole) :=
    ptrCellAt_hview_lit (hdisj_one _) (List.mem_singleton_self _) (hE _ (List.mem_singleton_self _)).1
  unfold c507 cheapB.L507
  refine pv_cmp rfl rfl rfl ?_ (pv_local_hview hF hE' hll rfl rfl (layOK_int hT A))
  refine pv_ptrIdx (Fr.ptrVal_at hF hl (layOK_ptr hT A) hlit) (IntsAt.to_hview hE' hA)
    (pv_local_hview hF hE' hli rfl rfl (layOK_int hT A)) hi rfl ?_ (by rw [hT]; rfl)
  rfl

/-! ### The body -/

/-- `c_enter_by h`: `c_enter` with the loop rule `h` (a hypothesis, here
the pending `WhileIdxToRule`), its premises by `c_enter`'s own
discharge (`premises`) and its continuations by `c_vcg`. -/
elab "c_enter_by " t:term : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some g ← VerifiedCC.Logic.VCG.enter g | Lean.Elab.Tactic.replaceMainGoal []; return
  let gs ← g.withContext do
    let e ← Lean.Elab.Tactic.elabTerm t none
    g.apply e
  let (left, conts) ← VerifiedCC.Logic.VCG.premises gs
  let mut out := []
  for c in conts do out := out ++ (← VerifiedCC.Logic.VCG.vcg c)
  Lean.Elab.Tactic.replaceMainGoal (out ++ left)

/-- The outer loop's invariant, over a moving base. -/
def OutIH {L : Linked} (m : Mem) (c : BlockId) (bpt : BlockId) (q : Ptr) (level n : Nat) (ptn : Array Nat)
    (a : Nat × Nat × Int × Nat) (A : Act) (M : Mem) : Prop :=
  SameFn (bindFrom (cA m.next) ["i", "k", "nnt"] c) A ∧
    (∃ m₀, Base m m₀ q bpt ∧ Fr L m₀ A (lS c a.2.1 a.2.2.1 (a.2.2.2 : Int) :: cSq m.next q level n) M) ∧
    OutInv ptn level n (cheapC ptn level n n 0 n 0) a.1 a.2.1 a.2.2.1 a.2.2.2 ∧
    (a.2.2.2 : Int) ≤ n - a.2.2.1 ∧ n - a.2.2.1 ≤ a.2.1

set_option maxHeartbeats 4000000 in
theorem cheapBodyH (hWI : WhileIdxToRule) {L : Linked} {E : EnvSpec} (hT : L.target = Target.x86_64_linux)
    {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : VCG.IKeep I K)
    {n : Nat} {ptn : Array Nat} {level : Nat} {bpt : BlockId} {q : Ptr}
    (m M : Mem) (log : List Event) (stk : List Frame) (hK : ∀ b, K b → b < m.next)
    (hF : Fr L m (cA m.next) (cSq m.next q level n) M)
    (hk : ∀ (k : Cont) m₂ (a' : Act) (r : Int), a'.fn = fd uNaugraph "cheapautom" → ChangesOnly m (m₂.freeAll k.scopes) [] →
      MemOK (m₂.freeAll k.scopes) → r = ofBool (Hex.GraphIso.Nauty.cheapautom ptn level n) →
      I (.ret (.int r) k a' stk m₂, log) → Reach (openLTS L E) I W Q (.ret (.int r) k a' stk m₂, log))
    (hq : VCG.PtrTo m q bpt 0) (hqb : ∀ b₁ b₂ i s, q = .amb b₁ b₂ i s → b₁ < m.next ∧ b₂ < m.next)
    {f : Nat → Int} (hAr : VCG.IntsAt m bpt 0 4 true n f) (hcmp : ∀ j, j < n → ((level : Int) < f j ↔ level < ptn[j]!))
    (hn31 : n + 1 < 2 ^ 31) (hPC : PtnClosed n ptn level)
    (hMn : m.next + 4 ≤ M.next) (p : Nat → SrcPos)
    (hI : I (.stmt (cheapB.body p) (.endBlock (List.range' m.next 4) .stop) (cA m.next) stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (cheapB.body p) (.endBlock (List.range' m.next 4) .stop) (cA m.next) stk M, log) := by
  c_vcg
  c_loop (OutIH (L := L) m M.next bpt q level n ptn) (fun a => n + 1 - a.2.1) (n, 0, (n : Int), 0)
  case start =>
    exact ⟨SameFn.refl _, ⟨m, Base.refl hq, by simpa [lS, cSq] using ‹Fr _ _ _ _ _›⟩, OutInv.start ptn level n,
      by simp, by simp⟩
  case pass =>
    rintro ⟨F, i, k, nnt⟩ A M' ⟨hA, ⟨m₀, hB, hF⟩, hO, h1, h2⟩ hI ih
    simp only at hO h1 h2
    have hK₀ : ∀ b, K b → b < m₀.next := fun b hb => hB.next ▸ hK b hb
    c_enter
    · -- naugraph.c:507, `if (ptn[i] > level)`, through `ptn`'s cell
      have hF₂ := ‹Fr _ _ _ _ _›
      have hA₀ : IntsAt m₀ bpt 0 4 true n f := IntsAt.of_heapFrame hAr hB.hf hB.next
      have hqb₀ : ∀ b₁ b₂ i s, q = .amb b₁ b₂ i s → b₁ < m₀.next ∧ b₂ < m₀.next := by rw [hB.next]; exact hqb
      have hn0 : 0 < n := hPC.2.1
      rw [L507_eq] at *
      have hE := hcells_ptn hF₂ (b := m.next) (by simp only [look, lookL, flat]; rfl) hB.ptr hqb₀ hA₀ hn0
      refine reach_vcg_iteTo hIK hF₂ hE (hfrag507 p)
        (pv507 hT hF₂ (by simp only [look, lookL, flat]; rfl) (by simp only [look, lookL, flat]; rfl)
          (by simp only [look, lookL, flat]; rfl) (hA₀.ofFr hF₂) ‹_› hE p) ‹_› ?_
      intro m₀' M₉ hF₉ hH hn _ _ _ _ _ hI₉
      have hB' := hB.step hH hn (by obtain ⟨-, ⟨blk, hb, -, -, hsz⟩, -⟩ := hA₀; simp only [Mem.blockSize, hb]; omega)
      have hK₉ : ∀ b, K b → b < m₀'.next := fun b hb => hB'.next ▸ hK b hb
      clear hF₂ hE
      by_cases hc : cmpNum .gt (f i) level
      · simp only [hc, ite_true, ne_eq] at hI₉ ⊢
        c_vcg
        · clear hH hB
          have hio : ptn[i]! > level := (hcmp i h_1).1 (by simpa [cmpNum] using hc)
          have hend : ptn[ptn.size - 1]! ≤ level := by rw [hPC.1]; exact hPC.2.2
          c_loop (fun (j : Nat) A' M'' => SameFn A A' ∧
            (∃ m₁, Base m m₁ q bpt ∧ Fr L m₁ A' (lS M.next j (k - 1) ((nnt : Int) + 1) :: cSq m.next q level n) M'') ∧
            InInv ptn level i j ∧ i ≤ j) (fun j => Hex.GraphIso.Nauty.cellEnd ptn level (i + 1) - j) i
          case start => exact ⟨SameFn.refl _, ⟨m₀', hB', by simpa [lS, cSq] using ‹Fr _ _ _ _ _›⟩, InInv.start hend (by rw [hPC.1]; exact h_1) hio, Nat.le_refl _⟩
          case pass =>
            rintro j A' M'' ⟨hA', ⟨m₁, hB₁, hF'⟩, hII, hij⟩ hI' ih'
            have hA₁ : IntsAt m₁ bpt 0 4 true n f := IntsAt.of_heapFrame hAr hB₁.hf hB₁.next
            have hAr'' := hA₁.ofFr hF'
            have hPt : VCG.PtrTo M'' q bpt 0 := ptrTo_ofFr hF' hB₁.ptr hA₁.lt (by rw [hB₁.next]; exact hqb)
            have hK₁ : ∀ b, K b → b < m₁.next := fun b hb => hB₁.next ▸ hK b hb
            have hsz₁ : 0 < m₁.blockSize bpt := by
              obtain ⟨-, ⟨blk, hb, -, -, hsz⟩, -⟩ := hA₁; simp only [Mem.blockSize, hb]; omega
            have hrl := hII.read_lt
            have hps := hPC.1
            have hbl := hAr.lt
            have hn0 : m.next ≠ M.next := by bomega
            have hn1 : m.next + 1 ≠ M.next := by bomega
            have hl0 : look (lS M.next j (k - 1) ((nnt : Int) + 1) :: cSq m.next q level n) "ptn" =
                some ⟨"ptn", m.next, .ptr, .ptr q⟩ := by
              simp only [look, lookL, flat, lS, cSq]; rfl
            have hl1 : look (lS M.next j (k - 1) ((nnt : Int) + 1) :: cSq m.next q level n) "level" =
                some ⟨"level", m.next + 1, .int 4 true 4, .int level⟩ := by
              simp only [look, lookL, flat, lS, cSq]; rfl
            clear hB'
            c_enter_by hWI
            all_goals first
              | exact (rd_va_la hF' hl0 hn0).1
              | exact (rd_va_la (n := 0) (v := 0) hF' hl0 hn0).2
              | exact (rd_va_la hF' hl1 hn1).1
              | exact (rd_va_la (n := 0) (v := 0) hF' hl1 hn1).2
              | (simp only; omega)
              | (simp only [incVal, ite_true]; simp (disch := omega) only [cv_int hT]; omega)
              | skip
            · -- `ptn[j + 1] > level`: on to `ih'`
              have hB₂ := hB₁.step ‹HeapFrame m₁ _ []› ‹Mem.next _ = m₁.next› hsz₁
              have hFz := ‹Fr L _ A' _ _›
              have hc₁ : (level : Int) < f (j + 1) := by
                simpa (disch := omega) only [cv_int hT, toNat_succ] using h_2
              have ho : ptn[j + 1]! > level := (hcmp (j + 1) (by omega)).1 hc₁
              obtain ⟨hII', hμ⟩ := hII.cont ho
              refine ih' (j + 1) _ _ ⟨hA', ⟨_, hB₂, ?_⟩, hII', by omega⟩ hμ ‹_›
              simpa (disch := omega) [lS, cSq, cv_int hT, toNat_succ] using hFz
            · -- the cell's end: on to `ih`
              have hB₂ := hB₁.step ‹HeapFrame m₁ _ []› ‹Mem.next _ = m₁.next› hsz₁
              have hFz := ‹Fr L _ A' _ _›
              have hc₁ : f (j + 1) ≤ (level : Int) := by
                simpa (disch := omega) only [cv_int hT, toNat_succ] using h_2
              have hc : ¬ ptn[j + 1]! > level := fun h => by have := (hcmp (j + 1) (by omega)).2 h; omega
              have hst := hII.stop hc
              have hOo := hO.open hPC.1 hend h_1 hio
              rw [← hst] at hOo
              have hμ := out_measure_open (ptn := ptn) (level := level) i h_1
              rw [← hst] at hμ
              refine ih (F - 1, j + 1 + 1, k - 1, nnt + 1) _ _ ⟨sameFn_trans hA hA', ⟨_, hB₂, ?_⟩, hOo,
                by simp only; omega, by simp only; omega⟩ hμ ‹_›
              simpa (disch := omega) [lS, cSq, cv_int hT, toNat_succ] using hFz
            all_goals (intro b hb; rw [‹Mem.next _ = m₁.next›]; exact hK₁ b hb)
      · simp only [hc, ne_eq] at hI₉ ⊢
        c_vcg
        all_goals first
          | (rw [show (2:Int) ^ (32 - 1) = 2147483648 from rfl]; omega)
          | (intro b hb; rw [‹Mem.next _ = m₀'.next›]; exact hK₉ b hb)
          | (have hc' : ¬ ptn[i]! > level := fun h => by
               have := (hcmp i h_1).2 h; simp [cmpNum] at hc; omega
             exact ih (F - 1, i + 1, k - 1, nnt) _ _ ⟨hA, ⟨m₀', hB', by simpa [lS, cSq] using ‹Fr L _ _ _ _›⟩,
               hO.closed h_1 hc', by simp only; omega, by simp only; omega⟩ (out_measure_closed h_1) ‹_›)
    · unfold cheapB.L514
      apply reach_retC hIK
      case hI => unfold cheapB.L514 at *; assumption
      case hv =>
        apply condVal_logOr_pure
        all_goals first | rfl | c_val
        all_goals (have := hO.i_le; have h31 : (2:Int) ^ (32 - 1) = 2147483648 := rfl; omega)
      case h =>
        intro m' ho hI'
        obtain ⟨cs, hF'⟩ := hF.observed ho
        obtain ⟨hKp, hOKp⟩ := hF'.ret (k := Cont.seq [] (Cont.endBlock (List.range' M.next 3)
          (Cont.endBlock (List.range' m.next 4) Cont.stop))) (by simp [Cont.scopes, scopes, lS, cSq])
        refine hk _ m' A _ (hA.fn.trans rfl)
          (ChangesOnly.of_heapFrame hB.hf rfl hB.next ⟨hKp.next_le, fun b hb _ => hKp.old b hb⟩) hOKp ?_ hI'
        have e := hO.exit (by omega)
        rw [← cheapC_value hPC.1]
        unfold cheapResult ofBool
        rw [e]
        simp only [cmpNum]
        by_cases h₁ : k ≤ (nnt : Int) + 1 <;> by_cases h₂ : k ≤ 4 <;> simp [h₁, h₂]

end LvccNautyProofs.C.CheapHeap

/-- info: 'LvccNautyProofs.C.CheapHeap.cheapBodyH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LvccNautyProofs.C.CheapHeap.cheapBodyH

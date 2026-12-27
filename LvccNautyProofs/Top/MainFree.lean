import LvccNautyProofs.Top.MainOutTail
import TrackerTheorems.VCG.FreeFrame
open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs.Spec LvccNautyProofs.Top

/-! # canonio.c:88-92, main's five `free`s

`freeOne` is one `free(x);` by `reach_vcg_freeStmt`, its premises per call:
the invariant's state at that call, with the actual pointer argument.
`freesRun` chains them, and `freeTail` is the five of main. -/

namespace LvccNautyProofs.Top.MainOut

noncomputable abbrev freeF (j : Nat) (p : Nat → SrcPos) : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global "free")) mainB.ty23 .lvalue (p j)) false false []) mainB.ty24
    .rvalue (p (j + 1))
noncomputable abbrev freeArg (x : String) (t : QualType) (j : Nat) (p : Nat → SrcPos) : Ast.Expr :=
  .mk (.conv .pointerToPointer (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue (p (j + 2))) false false [])
    t .rvalue (p (j + 3))) false false []) mainB.ty11 .rvalue (p (j + 4))
noncomputable abbrev freeTy : FunType := .mk mainB.ty19 [mainB.ty11] false true
noncomputable abbrev freeS (x : String) (t : QualType) (j : Nat) (p : Nat → SrcPos) : Stmt :=
  .expr (callGE (freeF j p) #[freeArg x t j p] freeTy false mainB.ty19 .rvalue (p (j + 5)))

theorem L88_eq (p : Nat → SrcPos) : mainB.L88 p = freeS "orbits" mainB.ty12 304 p := rfl
theorem L89_eq (p : Nat → SrcPos) : mainB.L89 p = freeS "ptn" mainB.ty12 310 p := rfl
theorem L90_eq (p : Nat → SrcPos) : mainB.L90 p = freeS "lab" mainB.ty12 316 p := rfl
theorem L91_eq (p : Nat → SrcPos) : mainB.L91 p = freeS "h" mainB.ty7 322 p := rfl
theorem L92_eq (p : Nat → SrcPos) : mainB.L92 p = freeS "g" mainB.ty7 328 p := rfl

variable {L : Linked}

theorem ptrAlign_voidQ (P : Ast.Program) : ptrAlign L.target P (.mk .void {} none) = 1 := by
  simp [ptrAlign, rowAlign, objAlign, QualType.ty, QualType.quals, scalarAlign, Check.alignOfTy]

theorem argVals_freeArg {m₀ M : Mem} {A : Act} {S : List Scope} (hT : L.target = Target.x86_64_linux)
    (hF : FrB true L m₀ A S M) {x : String} {t : QualType} {bx b : BlockId}
    {q : Ptr} (hl : look S x = some ⟨x, bx, .ptr, .ptr q⟩) (hlo : LayOK L A t .ptr)
    (hpt : ∃ q, t = .mk (.pointer q) {} none ∧ addsQuals (.pointer q) (.mk .void {} none) = false)
    (hq : HeapPtr M q b) {n a : Nat} (hlv : HeapLive M b n a) (j : Nat) (p : Nat → SrcPos) :
    argVals ⟨L, A⟩ M #[freeArg x t j p].toList = some [.ptr q] := by
  have hpv : ptrVal ⟨L, A⟩ M (freeArg x t j p) = some q := by
    have h₁ := hF.ptrVal (x := x) hl rfl rfl hlo (l₁ := p (j + 2)) (l₂ := p (j + 3)) (f₁ := false) (f₂ := false)
      (rp := []) (c := .rvalue) (t' := t)
    obtain ⟨q', rfl, hadd⟩ := hpt
    simp only [ptrVal] at h₁ ⊢
    erw [h₁]
    simp only [castPtr, Ast.Expr.ty, QualType.ty]
    simp only [hadd, fromVoidPtr, Bool.false_eq_true, or_self, ite_false, ptrAlign_voidQ]
    cases q with
    | amb => simp
    | blk b' off s =>
      have hq' : b' = b ∧ off = 0 := by
        rcases hq with h | ⟨-, _, _, _, h, -⟩
        · simp only [Mem.norm] at h; cases h; exact ⟨rfl, rfl⟩
        · cases h
      obtain ⟨rfl, rfl⟩ := hq'
      obtain ⟨blk, hb, hal, -⟩ := hlv
      simp only [hb, hal]
      simp [ptrAlign_voidQ, Logic.BlkAligned]
    | _ =>
      exfalso
      rcases hq with h | ⟨-, _, _, _, h, -⟩ <;> simp [Mem.norm] at h
  have hpu : pureVal ⟨L, A⟩ M (freeArg x t j p) = none := by simp [pureVal, intConvKind]
  simp [argVals, argVal, hpu, hpv]

theorem expose_addr_eq {m m' : Mem} {b : BlockId} {a a₀ : Nat} {blk : Block} (h : Mem.Expose m b m' a)
    (hb : m.blocks b = some blk) (ha : blk.addr = some a₀) : a = a₀ := by
  cases h with
  | mk hr _ =>
    cases hr with
    | known hb' _ ha' => rw [hb] at hb'; cases hb'; rw [ha] at ha'; cases ha'; rfl
    | fresh hb' _ ha' _ => rw [hb] at hb'; cases hb'; rw [ha] at ha'; cases ha'

/-- **`free`'s argument as an ABI value**: the heap block's address. -/
theorem abi_freeArg {cs : Array Composite} {es : Array EnumInfo} {M : Mem} {x : String} {t : QualType} {j : Nat}
    {p : Nat → SrcPos} {q : Ptr} {b : BlockId} {n : Nat} {a : BitVec 64} (hq : HeapPtr M q b)
    (hl : HeapLive M b n a.toNat) :
    ∀ abis, ToAbiList L.target cs es M ((argTys #[freeArg x t j p]).zip [.ptr q]) M abis →
      abis = [.mk 64 a] := by
  obtain ⟨blk, hb, hal, -, -, -, ha, -, -, -⟩ := hl
  intro abis h
  rcases h with _ | ⟨ha', hr⟩
  rcases hr with _ | ⟨_, _⟩
  cases ha' with
  | ptr _ hp =>
  have hn : M.norm q = .blk b 0 .whole ∨ ∃ b₁ i, M.norm q = .amb b₁ b i .whole := by
    rcases hq with h | ⟨-, b₁, i, -, rfl, hch⟩
    · exact .inl h
    · have hb2 : M.aliveB b = true := by simp [Mem.aliveB, hb, hal]
      simp only [Mem.norm, hch, hb2, ite_true]
      split
      · exact .inr ⟨b₁, i, rfl⟩
      · exact .inl rfl
  rcases hn with hn | ⟨b₁, i, hn⟩ <;> rw [hn] at hp
  · cases hp with
    | blk hb' _ hex' =>
      rw [hb] at hb'; cases hb'
      rw [expose_addr_eq hex' hb ha]; simp
  · cases hp with
    | amb hex' => rw [expose_addr_eq hex' hb ha]; simp

theorem mallocLive_freeEvs_ne (log : List Event) {x : BitVec 64} (sp : Nat) {y : Nat} (hy : x.toNat ≠ y) :
    Libc.mallocLive (log ++ freeEvs x sp) y = Libc.mallocLive log y := by
  refine mallocLive_append (by intro r ops t' h; simp [freeEvs] at h) ?_
  intro z hz
  by_cases hx : x = 0
  · simp [freeEvs, hx, Libc.heapOps, Libc.evOps] at hz
  · simp [freeEvs, hx, Libc.heapOps, Libc.evOps] at hz
    obtain ⟨_, ⟨-, rfl⟩, rfl⟩ := hz; simp [Libc.atBase, hy]

theorem freeRet_blocks_ne {M M' : Mem} {hh : Nat} {c : ExtCall} {x : BitVec 64} {b b' : BlockId}
    (h : FreeRet M hh c x b M') (hx : x ≠ 0) (hb : b' ≠ b) : M'.blocks b' = M.blocks b' := by
  rcases h with ⟨hx0, -⟩ | ⟨-, blk, -, -, hold, -⟩
  · exact absurd hx0 hx
  · exact hold b' hb

theorem HeapNonEmpty.of_freeRet {M M' : Mem} {hh : Nat} {c : ExtCall} {x : BitVec 64} {b : BlockId}
    (hne : HeapNonEmpty M) (h : FreeRet M hh c x b M') (hx : x ≠ 0) : HeapNonEmpty M' := by
  rcases h with ⟨hx0, -⟩ | ⟨-, blk, hbM, hbM', hold, -⟩
  · exact absurd hx0 hx
  intro b' blk' hb' hal hown
  by_cases e : b' = b
  · subst e; rw [hbM'] at hb'; cases hb'; simp at hal
  · rw [hold b' e] at hb'; exact hne b' blk' hb' hal hown

section
variable {b₁ b : BlockId} {i : Nat}

/-- What the handoff keeps for an ambiguity `.amb b₁ b i .whole` at `b`'s start:
`b₁` exposed (or gone), `b` live, the class not resolved to `b₁`. -/
def AmbGood (b₁ b : BlockId) (i : Nat) (m : Mem) : Prop :=
  (∀ blk₁, m.blocks b₁ = some blk₁ → blk₁.exposed = true) ∧ m.aliveB b = true ∧ m.choiceOf i ≠ some false

theorem AmbGood.norm {m : Mem} (h : AmbGood b₁ b i m) :
    m.norm (.amb b₁ b i .whole) = .amb b₁ b i .whole ∨ m.norm (.amb b₁ b i .whole) = .blk b 0 .whole := by
  obtain ⟨-, hb, hc⟩ := h
  simp only [Mem.norm]
  cases e : m.choiceOf i with
  | some v => cases v <;> simp_all
  | none => simp only [hb, ite_true]; split <;> simp

theorem AmbGood.update {m : Mem} (h : AmbGood b₁ b i m) {x : BlockId} {blk blk' : Block}
    (hx : m.blocks x = some blk) (hal : blk'.alive = blk.alive) (hex : blk.exposed = true → blk'.exposed = true) :
    AmbGood b₁ b i (m.update x blk') := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun blk₁ hb => ?_, ?_, by simpa [Mem.update, Mem.choiceOf] using h3⟩
  · by_cases e : b₁ = x
    · subst e; simp [Mem.update] at hb; subst hb; exact hex (h1 _ hx)
    · simp [Mem.update, e] at hb; exact h1 _ hb
  · by_cases e : b = x
    · subst e; simp [Mem.aliveB, Mem.update, hal]; simpa [Mem.aliveB, hx] using h2
    · simpa [Mem.aliveB, Mem.update, e] using h2

theorem AmbGood.reveal {m m' : Mem} (h : AmbGood b₁ b i m) {x : BlockId} {a : Nat} (hr : Mem.Reveal m x m' a) :
    AmbGood b₁ b i m' := by
  cases hr with
  | known => exact h
  | fresh hx _ _ _ => exact h.update hx rfl id

theorem AmbGood.share {m m' : Mem} (h : AmbGood b₁ b i m) {x : BlockId} {a : Nat} (hs : Mem.Share m x m' a) :
    AmbGood b₁ b i m' := by
  cases hs with
  | mk hr hx =>
    have h' := h.reveal hr
    exact h'.update hx rfl (fun _ => rfl)

theorem AmbGood.expose {m m' : Mem} (h : AmbGood b₁ b i m) {x : BlockId} {a : Nat} (hs : Mem.Expose m x m' a) :
    AmbGood b₁ b i m' := by
  cases hs with
  | mk hr hx =>
    have h' := h.reveal hr
    exact h'.update hx rfl (fun _ => rfl)

/-- With `b₁` exposed, the ambiguity reaches what `b`'s literal pointer reaches. -/
theorem AmbGood.reachable {m : Mem} (h : AmbGood b₁ b i m) (x : BlockId) :
    Mem.Reachable m [.ptr (.amb b₁ b i .whole)] x ↔ Mem.Reachable m [.ptr (.blk b 0 .whole)] x := by
  have hx1 := h.1
  unfold Mem.Reachable
  simp only [List.mem_singleton, exists_eq_left, Mem.ValReach, Mem.PtrBlock]
  have hlit : (m.norm (.blk b 0 .whole)) = .blk b 0 .whole := rfl
  rw [hlit]
  constructor
  · rintro ⟨hal, hr⟩
    refine ⟨hal, ?_⟩
    rcases hr with hr | hr | hr
    · exact .inl hr
    · rcases h.norm with hn | hn <;> rw [hn] at hr
      · rcases hr with ⟨o, s, hp⟩ | ⟨c₁, c₂, j, s, hp, hb⟩
        · cases hp
        · cases hp
          rcases hb with rfl | rfl
          · obtain ⟨blk, hb, -⟩ := hal; exact .inl ⟨blk, hb, hx1 _ hb⟩
          · exact .inr (.inl (.inl ⟨0, .whole, rfl⟩))
      · exact .inr (.inl hr)
    · exact .inr (.inr hr)
  · rintro ⟨hal, hr⟩
    refine ⟨hal, ?_⟩
    rcases hr with hr | hr | hr
    · exact .inl hr
    · rcases hr with ⟨o, s, hp⟩ | ⟨c₁, c₂, j, s, hp, -⟩
      · cases hp
        rcases h.norm with hn | hn <;> rw [hn]
        · exact .inr (.inl (.inr ⟨_, _, _, _, rfl, .inr rfl⟩))
        · exact .inr (.inl (.inl ⟨0, .whole, rfl⟩))
      · cases hp
    · exact .inr (.inr hr)

theorem AmbGood.exposeClosure {r r' : List Val} (hr : ∀ m, AmbGood b₁ b i m → ∀ x, Mem.Reachable m r x ↔ Mem.Reachable m r' x)
    {m m' : Mem} (h : Mem.ExposeClosure r m m') (hg : AmbGood b₁ b i m) : Mem.ExposeClosure r' m m' := by
  induction h with
  | done hd => exact .done fun x blk hx hb => hd x blk ((hr _ hg x).2 hx) hb
  | step hs _ ih =>
    cases hs with
    | mk hx hb hsh hsr =>
      exact .step (.mk ((hr _ hg _).1 hx) hb hsh hsr) (ih (hg.share hsr))

end

/-- **`HandoffSame` of an ambiguity at a heap block's start**, from the literal
pointer's: the lower candidate `b₁` exposed, `b` live, the class not resolved
to `b₁`. -/
theorem handoffSame_amb_of_blk {L : Linked} {A : Act} {M : Mem} {es : Array Ast.Expr} {b₁ b : BlockId} {i : Nat}
    (h : HandoffSame L A M es [.ptr (.blk b 0 .whole)])
    (hx : ∀ blk₁, M.blocks b₁ = some blk₁ → blk₁.exposed = true) (hb : M.aliveB b = true)
    (hc : M.choiceOf i ≠ some false) :
    HandoffSame L A M es [.ptr (.amb b₁ b i .whole)] := by
  have hg : AmbGood b₁ b i M := ⟨hx, hb, hc⟩
  have hR := fun m (g : AmbGood b₁ b i m) x => (g.reachable x)
  have hR' := fun m (g : AmbGood b₁ b i m) x => (g.reachable x).symm
  obtain ⟨blk, hbk, hal⟩ : ∃ blk, M.blocks b = some blk ∧ blk.alive = true := by
    unfold Mem.aliveB at hb; split at hb <;> simp_all
  have hlive : M.isAlive b := ⟨blk, hbk, hal⟩
  obtain ⟨⟨abis, hab, hlen⟩, hec, hrs, hall⟩ := h
  -- the argument's type
  cases ht : argTys es with
  | nil => rw [ht] at hab; cases hab; simp at hlen
  | cons t ts =>
  unfold HandoffSame
  rw [ht] at hab hall ⊢
  simp only [List.zip_cons_cons, List.zip_nil_right] at hab hall ⊢
  refine ⟨?_, AmbGood.exposeClosure hR' hec hg, hrs, ?_⟩
  · rcases hab with _ | ⟨ha, hr⟩
    rcases hr with _ | ⟨_, _⟩
    · cases ha with
      | ptr _ hp =>
        simp only [Mem.norm] at hp
        cases hp with
        | blk hb' _ hex =>
          rcases hg.norm with hn | hn
          · exact ⟨_, .cons (.ptr (by rw [hn]; exact hlive) (by rw [hn]; exact .amb hex)) .nil, rfl⟩
          · exact ⟨_, .cons (.ptr (by rw [hn]; exact hlive) (by rw [hn]; exact .blk hb' (Nat.zero_le _) hex)) .nil, rfl⟩
      | enum _ _ hi => cases hi
  · intro m₁ abis' m₂ m₃ hab' hec' hrs'
    rcases hab' with _ | ⟨ha, hr⟩
    rcases hr with _ | ⟨_, _⟩
    · cases ha with
      | ptr hl hp =>
        have hex : ∃ a, Mem.Expose M b m₁ a := by
          rcases hg.norm with hn | hn <;> rw [hn] at hp
          · cases hp with | amb hex => exact ⟨_, hex⟩
          · cases hp with | blk _ _ hex => exact ⟨_, hex⟩
        obtain ⟨a, hex⟩ := hex
        exact hall m₁ _ m₂ m₃ (.cons (.ptr hlive (.blk hbk (Nat.zero_le _) hex)) .nil) (AmbGood.exposeClosure hR hec' (hg.expose hex)) hrs'
      | enum _ _ hi => cases hi

/-- info: 'LvccNautyProofs.Top.MainOut.handoffSame_amb_of_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handoffSame_amb_of_blk

/-- `free` changes no choice of an ambiguity. -/
theorem choiceOf_freeRet {M M' : Mem} {hh : Nat} {c : ExtCall} {x : BitVec 64} {b : BlockId}
    (h : FreeRet M hh c x b M') (i : Nat) : M'.choiceOf i = M.choiceOf i := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, blk, -, -, -, rfl⟩
  · rfl
  · rfl

/-- **A heap pointer to a block `free` leaves alone stays one.** -/
theorem HeapPtr.of_freeRet {M M' : Mem} {hh : Nat} {c : ExtCall} {x : BitVec 64} {b b' : BlockId} {q : Ptr}
    (h : FreeRet M hh c x b M') (hx : x ≠ 0) (hb : b' ≠ b) (hq : HeapPtr M q b') : HeapPtr M' q b' := by
  have hch := choiceOf_freeRet h
  rcases h with ⟨hx0, -⟩ | ⟨-, blk, hbM, hbM', hold, -⟩
  · exact absurd hx0 hx
  have hal : ∀ y, M'.aliveB y = true → M.aliveB y = true := fun y hy => by
    by_cases e : y = b
    · subst e; simp [Mem.aliveB, hbM'] at hy
    · simpa [Mem.aliveB, hold y e] using hy
  have hsz : ∀ y, M'.blockSize y = M.blockSize y := fun y => by
    by_cases e : y = b
    · subst e; simp [Mem.blockSize, hbM, hbM']
    · simp [Mem.blockSize, hold y e]
  have hab' : M'.aliveB b' = M.aliveB b' := by simp [Mem.aliveB, hold b' hb]
  rcases hq with hn | ⟨-, b₁, i, hne, rfl, hc⟩
  · left
    cases q with
    | amb b₁ b₂ i s =>
      simp only [Mem.norm, hch, hsz] at hn ⊢
      cases hci : M.choiceOf i with
      | some v => rw [hci] at hn; cases v <;> exact hn
      | none =>
        rw [hci] at hn
        by_cases h2 : M.aliveB b₂ = true
        · by_cases h1 : M.aliveB b₁ = true
          · simp [h1, h2] at hn
          · simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true] at hn
            cases hn
            have h1' : M'.aliveB b₁ = false := by
              cases e : M'.aliveB b₁
              · rfl
              · exact absurd (hal _ e) h1
            simp [hab', h2, h1']
        · simp only [h2, ite_false, Bool.false_eq_true] at hn
          have h2' : M'.aliveB b₂ = false := by
            cases e : M'.aliveB b₂
            · rfl
            · exact absurd (hal _ e) h2
          simp [h2', hn]
    | _ => simpa [Mem.norm] using hn
  · exact .inr ⟨rfl, b₁, i, hne, rfl, by rw [hch]; exact hc⟩

section
variable (NL : NautyLink L) {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}

/-- **One `free(x);`** of canonio.c:88-92. -/
theorem freeOne (hIK : VCG.IKeep I K) (hEf : E.contract "free" = Libc.free)
    (hXf : ∀ x t j p k A stk M log q b n (a : BitVec 64), I (.stmt (freeS x t j p) k A stk M, log) →
      A.unit = uCanonio → argVals ⟨L, A⟩ M #[freeArg x t j p].toList = some [.ptr q] → HeapPtr M q b →
      HeapLive M b n a.toNat →
      ExtOK L E A "free" freeTy (NL.blk uCanonio "free") #[freeArg x t j p] [.ptr q] M)
    (hIcf : ∀ x t j p k A stk M log q b n (a : BitVec 64), I (.stmt (freeS x t j p) k A stk M, log) →
      A.unit = uCanonio → argVals ⟨L, A⟩ M #[freeArg x t j p].toList = some [.ptr q] → HeapPtr M q b →
      HeapLive M b n a.toNat → ∀ s sp, I (s, log) → I (s, log ++ [.extCall "free" [.mk 64 a] sp]))
    (hIrf : ∀ x t j p k A stk M log q b n (a : BitVec 64), I (.stmt (freeS x t j p) k A stk M, log) →
      A.unit = uCanonio → argVals ⟨L, A⟩ M #[freeArg x t j p].toList = some [.ptr q] → HeapPtr M q b →
      HeapLive M b n a.toNat → ∀ s sp, I (s, log) → I (s, log ++ freeEvs a sp))
    (hWf : ∀ c', FreeW c' → W c')
    {A : Act} (hAu : A.unit = uCanonio) {x : String} {t : QualType} (j : Nat) (p : Nat → SrcPos)
    (hlo : LayOK L A t .ptr) (hpt : ∃ q, t = .mk (.pointer q) {} none ∧ addsQuals (.pointer q) (.mk .void {} none) = false)
    {k : Cont} {stk : List Frame} {log : List Event} {m₀ M : Mem} {S : List Scope} (hF : FrB true L m₀ A S M)
    (hK : ∀ b, K b → b < m₀.next) {bx b : BlockId} {q : Ptr} (hl : look S x = some ⟨x, bx, .ptr, .ptr q⟩)
    (hq : HeapPtr M q b) {n : Nat} {a : BitVec 64} (hlv : HeapLive M b n a.toNat) (hml : Libc.mallocLive log a.toNat = true)
    (ha : a ≠ 0) (hbm : b < m₀.next) (hne : HeapNonEmpty M)
    (hI : I (.stmt (freeS x t j p) k A stk M, log))
    (h : ∀ sp hh M', FreeRet M hh ⟨A.unit, freeTy, argTys #[freeArg x t j p], [.ptr q]⟩ a b M' →
      MemOK M' → FrB true L (freeEntry m₀ M b) A S M' →
      I (.stmt .null k A stk M', log ++ freeEvs a sp) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log ++ freeEvs a sp)) :
    Reach (openLTS L E) I W Q (.stmt (freeS x t j p) k A stk M, log) := by
  have hT := NL.target
  have hav := argVals_freeArg hT hF hl hlo hpt hq hlv j p
  have hrb : refBlock ⟨L, A⟩ (.global "free" none) = some (NL.blk uCanonio "free") := by
    simp only [refBlock]; rw [hAu]; exact NL.resolves _ _ _ rfl (.inl (by decide +kernel))
  exact reach_vcg_freeStmt hF hEf (hXf x t j p k A stk M log q b n a hI hAu hav hq hlv) rfl rfl
    (abi_freeArg hq hlv) hq hlv hml ha hbm hne hIK hI (hIcf x t j p k A stk M log q b n a hI hAu hav hq hlv)
    (hIrf x t j p k A stk M log q b n a hI hAu hav hq hlv) hWf (FnG.src_var hrb) hav h


end

/-- A `free` of canonio.c:88-92: the variable, its type and slot, the statement's
first source position, and the heap block it holds, with its size and address. -/
structure FreeItem where
  x : String
  t : QualType
  j : Nat
  bx : BlockId
  q : Ptr
  b : BlockId
  n : Nat
  a : BitVec 64

/-- The events of the frees `fs`, in order. -/
inductive FreesEvs : List FreeItem → List Event → Prop
  | nil : FreesEvs [] []
  | cons {f fs evs} (sp : Nat) : FreesEvs fs evs → FreesEvs (f :: fs) (freeEvs f.a sp ++ evs)

/-- What a free needs of its block and slot. -/
def FreeOK (L : Linked) (A : Act) (m₀ M : Mem) (S : List Scope) (log : List Event) (f : FreeItem) : Prop :=
  look S f.x = some ⟨f.x, f.bx, .ptr, .ptr f.q⟩ ∧ HeapPtr M f.q f.b ∧ LayOK L A f.t .ptr ∧
    (∃ q, f.t = .mk (.pointer q) {} none ∧ addsQuals (.pointer q) (.mk .void {} none) = false) ∧
    HeapLive M f.b f.n f.a.toNat ∧ Libc.mallocLive log f.a.toNat = true ∧ f.a ≠ 0 ∧ f.b < m₀.next

section
variable (NL : NautyLink L) {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}

set_option maxHeartbeats 1000000 in
/-- **A run of frees**, each by `freeOne`, the blocks and addresses distinct. -/
theorem freesRun (hIK : VCG.IKeep I K) (hEf : E.contract "free" = Libc.free)
    (hXf : ∀ x t j p k A stk M log q b n (a : BitVec 64), I (.stmt (freeS x t j p) k A stk M, log) →
      A.unit = uCanonio → argVals ⟨L, A⟩ M #[freeArg x t j p].toList = some [.ptr q] → HeapPtr M q b →
      HeapLive M b n a.toNat →
      ExtOK L E A "free" freeTy (NL.blk uCanonio "free") #[freeArg x t j p] [.ptr q] M)
    (hIcf : ∀ x t j p k A stk M log q b n (a : BitVec 64), I (.stmt (freeS x t j p) k A stk M, log) →
      A.unit = uCanonio → argVals ⟨L, A⟩ M #[freeArg x t j p].toList = some [.ptr q] → HeapPtr M q b →
      HeapLive M b n a.toNat → ∀ s sp, I (s, log) → I (s, log ++ [.extCall "free" [.mk 64 a] sp]))
    (hIrf : ∀ x t j p k A stk M log q b n (a : BitVec 64), I (.stmt (freeS x t j p) k A stk M, log) →
      A.unit = uCanonio → argVals ⟨L, A⟩ M #[freeArg x t j p].toList = some [.ptr q] → HeapPtr M q b →
      HeapLive M b n a.toNat → ∀ s sp, I (s, log) → I (s, log ++ freeEvs a sp))
    (hWf : ∀ c', FreeW c' → W c')
    {A : Act} (hAu : A.unit = uCanonio) (p : Nat → SrcPos) {stk : List Frame} {rest : List Stmt} {k₀ : Cont}
    {S : List Scope} (f : FreeItem) :
    ∀ (fs : List FreeItem) (m₀ M : Mem) (log : List Event), FrB true L m₀ A S M → (∀ b, K b → b < m₀.next) →
      HeapNonEmpty M → (∀ g ∈ f :: fs, FreeOK L A m₀ M S log g) → ((f :: fs).map (·.b)).Nodup →
      ((f :: fs).map (·.a.toNat)).Nodup →
      (∀ m₀' M' evs, FrB true L m₀' A S M' → (∀ b, K b → b < m₀'.next) → FreesEvs (f :: fs) evs →
        I (.stmt .null (.seq rest k₀) A stk M', log ++ evs) →
        Reach (openLTS L E) I W Q (.stmt .null (.seq rest k₀) A stk M', log ++ evs)) →
      I (.stmt (freeS f.x f.t f.j p) (.seq (fs.map (fun g => freeS g.x g.t g.j p) ++ rest) k₀) A stk M, log) →
      Reach (openLTS L E) I W Q
        (.stmt (freeS f.x f.t f.j p) (.seq (fs.map (fun g => freeS g.x g.t g.j p) ++ rest) k₀) A stk M, log)
  | fs, m₀, M, log, hF, hK, hne, hok, hnb, hna, hk, hI => by
    obtain ⟨hl, hq, hlo, hpt, hlv, hml, ha, hbm⟩ := hok f (by simp)
    refine freeOne NL hIK hEf hXf hIcf hIrf hWf hAu f.j p hlo hpt hF hK hl hq hlv hml ha hbm hne hI
      fun sp hh M' hret hokM hF' hI₂ => ?_
    have hK' : ∀ b, K b → b < (freeEntry m₀ M f.b).next := by simpa using hK
    match fs, hok, hnb, hna, hk with
    | [], _, _, _, hk =>
      simpa using hk _ M' (freeEvs f.a sp) hF' hK' (.cons sp .nil) (by simpa using hI₂)
    | g :: fs, hok, hnb, hna, hk =>
      simp only [List.map_cons, List.cons_append] at hI₂ ⊢
      refine reach_nullSeq hIK hI₂ fun hI₃ => ?_
      rw [List.map_cons, List.nodup_cons] at hnb hna
      refine freesRun hIK hEf hXf hIcf hIrf hWf hAu p g fs _ M' _ hF' hK' (HeapNonEmpty.of_freeRet hne hret ha)
        (fun g' hg' => ?_) hnb.2 hna.2
        (fun m₀' M'' evs hF'' hK'' hfe hI₄ => ?_) hI₃
      · obtain ⟨gl, gq, glo, gpt, glv, gml, ga, gbm⟩ := hok g' (List.mem_cons_of_mem _ hg')
        have hgb : g'.b ≠ f.b := fun e => hnb.1 (List.mem_map.2 ⟨g', hg', e⟩)
        have hga : f.a.toNat ≠ g'.a.toNat := fun e => hna.1 (List.mem_map.2 ⟨g', hg', e.symm⟩)
        refine ⟨gl, HeapPtr.of_freeRet hret ha hgb gq, glo, gpt, ?_, by rw [mallocLive_freeEvs_ne _ _ hga]; exact gml, ga, by simpa using gbm⟩
        obtain ⟨blk, hb, hrest⟩ := glv
        exact ⟨blk, (freeRet_blocks_ne hret ha hgb).trans hb, hrest⟩
      · have := hk m₀' M'' (freeEvs f.a sp ++ evs) hF'' hK'' (.cons sp hfe) (by simpa using hI₄)
        simpa using this

/-- info: 'LvccNautyProofs.Top.MainOut.freesRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freesRun

/-- The variables, types and slots of the frees of canonio.c:88-92. -/
noncomputable def frees88 : List (String × QualType × Nat) :=
  [("orbits", mainB.ty12, 304), ("ptn", mainB.ty12, 310), ("lab", mainB.ty12, 316), ("h", mainB.ty7, 322),
    ("g", mainB.ty7, 328)]

set_option maxHeartbeats 1000000 in
/-- **canonio.c:88-92**, `free(orbits); free(ptn); free(lab); free(h); free(g);`. -/
theorem freeTail (hIK : VCG.IKeep I K) (hEf : E.contract "free" = Libc.free)
    (hXf : ∀ x t j p k A stk M log q b n (a : BitVec 64), I (.stmt (freeS x t j p) k A stk M, log) →
      A.unit = uCanonio → argVals ⟨L, A⟩ M #[freeArg x t j p].toList = some [.ptr q] → HeapPtr M q b →
      HeapLive M b n a.toNat →
      ExtOK L E A "free" freeTy (NL.blk uCanonio "free") #[freeArg x t j p] [.ptr q] M)
    (hIcf : ∀ x t j p k A stk M log q b n (a : BitVec 64), I (.stmt (freeS x t j p) k A stk M, log) →
      A.unit = uCanonio → argVals ⟨L, A⟩ M #[freeArg x t j p].toList = some [.ptr q] → HeapPtr M q b →
      HeapLive M b n a.toNat → ∀ s sp, I (s, log) → I (s, log ++ [.extCall "free" [.mk 64 a] sp]))
    (hIrf : ∀ x t j p k A stk M log q b n (a : BitVec 64), I (.stmt (freeS x t j p) k A stk M, log) →
      A.unit = uCanonio → argVals ⟨L, A⟩ M #[freeArg x t j p].toList = some [.ptr q] → HeapPtr M q b →
      HeapLive M b n a.toNat → ∀ s sp, I (s, log) → I (s, log ++ freeEvs a sp))
    (hWf : ∀ c', FreeW c' → W c')
    {A : Act} (hAu : A.unit = uCanonio) (p : Nat → SrcPos) {stk : List Frame} {rest : List Stmt} {k₀ : Cont}
    {S : List Scope} {m₀ M : Mem} {log : List Event} (hF : FrB true L m₀ A S M) (hK : ∀ b, K b → b < m₀.next)
    (hne : HeapNonEmpty M) (fs : List FreeItem) (hfs : fs.map (fun f => (f.x, f.t, f.j)) = frees88)
    (hok : ∀ g ∈ fs, FreeOK L A m₀ M S log g) (hnb : (fs.map (·.b)).Nodup) (hna : (fs.map (·.a.toNat)).Nodup)
    (hk : ∀ m₀' M' evs, FrB true L m₀' A S M' → (∀ b, K b → b < m₀'.next) → FreesEvs fs evs →
      I (.stmt .null (.seq rest k₀) A stk M', log ++ evs) →
      Reach (openLTS L E) I W Q (.stmt .null (.seq rest k₀) A stk M', log ++ evs))
    (hI : I (.stmt (mainB.L88 p) (.seq (mainB.L89 p :: mainB.L90 p :: mainB.L91 p :: mainB.L92 p :: rest) k₀)
      A stk M, log)) :
    Reach (openLTS L E) I W Q
      (.stmt (mainB.L88 p) (.seq (mainB.L89 p :: mainB.L90 p :: mainB.L91 p :: mainB.L92 p :: rest) k₀) A stk M,
        log) := by
  have hlen := congrArg List.length hfs
  simp only [List.length_map, frees88, List.length_cons, List.length_nil] at hlen
  match fs, hlen, hfs, hok, hnb, hna, hk with
  | [fo, fp, fl, fh, fg], _, hfs, hok, hnb, hna, hk =>
    simp only [frees88, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hfs
    obtain ⟨⟨ho₁, ho₂, ho₃⟩, ⟨hp₁, hp₂, hp₃⟩, ⟨hl₁, hl₂, hl₃⟩, ⟨hh₁, hh₂, hh₃⟩, hg₁, hg₂, hg₃⟩ := hfs
    have e : ∀ q : Nat → SrcPos, mainB.L88 q :: mainB.L89 q :: mainB.L90 q :: mainB.L91 q :: mainB.L92 q :: rest =
        freeS fo.x fo.t fo.j q :: ([fp, fl, fh, fg].map (fun g => freeS g.x g.t g.j q) ++ rest) := by
      intro q
      simp only [L88_eq, L89_eq, L90_eq, L91_eq, L92_eq, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, ho₁, ho₂, ho₃, hp₁, hp₂, hp₃, hl₁, hl₂, hl₃, hh₁, hh₂, hh₃, hg₁, hg₂, hg₃]
    have e' := List.cons.inj (e p)
    rw [e'.1, e'.2] at hI ⊢
    exact freesRun NL hIK hEf hXf hIcf hIrf hWf hAu p fo [fp, fl, fh, fg] m₀ M log hF hK hne hok hnb hna hk hI

/-- info: 'LvccNautyProofs.Top.MainOut.freeTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freeTail

end

/-! ### The frees as `Plan.says` reads them -/

section
open TrackerTheorems.Common TrackerTheorems.Top TrackerTheorems.Text

/-- A `free` writes nothing, whatever calls are pending. -/
theorem scan_freeEvs (pend : List String) (a : BitVec 64) (sp : Nat) : scan pend (freeEvs a sp) = ([], false) := by
  have h : isOutName "free" = false := by decide
  simp [freeEvs, scan, h]

theorem stk_freeEvs (pend : List String) (a : BitVec 64) (sp : Nat) : stk pend (freeEvs a sp) = pend := by
  simp [freeEvs, stk]

theorem FreesEvs.scan {fs : List FreeItem} {evs : List Event} (h : FreesEvs fs evs) :
    ∀ pend, scan pend evs = ([], false) := by
  induction h with
  | nil => intro pend; rfl
  | cons sp _ ih => intro pend; rw [scan_append, scan_freeEvs, stk_freeEvs, ih]; rfl

/-- `free` is the only function `FreesEvs`'s events call. -/
theorem FreesEvs.libCalls {W : World} (hfree : ∃ fn ∈ W.libc, fn.name = "free") {fs : List FreeItem}
    {evs : List Event} (h : FreesEvs fs evs) : LibCalls W evs := by
  induction h with
  | nil => exact fun _ _ _ he => by cases he
  | cons sp _ ih =>
    refine libCalls_append (fun f args sp' he => ?_) ih
    simp [freeEvs] at he
    obtain ⟨rfl, -, -⟩ := he
    exact hfree

end

/-- info: 'LvccNautyProofs.Top.MainOut.FreesEvs.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FreesEvs.scan

/-- info: 'LvccNautyProofs.Top.MainOut.FreesEvs.libCalls' depends on axioms: [propext] -/
#guard_msgs in #print axioms FreesEvs.libCalls

end LvccNautyProofs.Top.MainOut

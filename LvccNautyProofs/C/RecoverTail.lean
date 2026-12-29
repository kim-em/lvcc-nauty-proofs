/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.CheapBody
import LvccNautyProofs.C.StateFrame
import LvccNautyProofs.Model.Search.Recover
import TrackerTheorems.VCG.ReachMember
import TrackerTheorems.VCG.PtrEq
import TrackerTheorems.VCG.AmbLoad
import TrackerTheorems.Digits.Facts

/-!
# `recover`'s statics (nauty.c:1075-1083)

After the `ptn` loop, `recover` lowers five `int` statics of nauty.c
against its `level`: `noncheaplevel`, `eqlev_first`, `gca_canon`,
`eqlev_canon` and `comp_canon`, the last three under `getcanon` (1 in
every search, `OptionsAt`). `recTail` runs those lines on the frame: the
five statics then hold `cRecoverLevels level` of their values, every other
block is kept, and no block changes its sharing, kind or type
(`AttrsFrame`), which `NautyState.frameRecover` asks.

A static is described in the frame's entry memory (`SOK`, `IntAt`): it is
below the entry memory's `next`, so the frame's memory agrees with the entry
memory on it (`Chain.blocks_lt`), and a store to it writes both
(`reach_vcg_assignLt`). Its block is a writable non-`const` object, so a
read of it by name is `cellVal`'s (`cellVal_of_at`), and unshared
(NautyState's `unshared`, `writable`).
-/

namespace LvccNautyProofs.C.Statics
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs LvccNautyProofs.Spec LvccNautyProofs.Search

theorem cellVal_of_at {m : Mem} {b : BlockId} {blk : Block} {v : Int} (hb : m.blocks b = some blk)
    (hk : blk.kind = .object true) (hc : blockConstFree blk = true) (h : cellValAt m b 0 4 true 4 = some v) :
    cellVal m b 4 true 4 = some v := by
  unfold cellValAt at h; unfold cellVal
  rw [hb] at h ⊢
  by_cases hr : ReadOK blk 0 4 4
  · obtain ⟨h1, h2, -, h4, h5, -, h7, h8⟩ := hr
    have hok : CellOK blk 4 4 := ⟨h1, h2, hk, by simpa using h4, h5, h7, h8, hc⟩
    simp only [hok, ↓reduceIte]
    simpa [ReadOK, h1, h2, h4, h5, h7, h8, Block.isObject, hk] using h
  · simp only [hr, ↓reduceIte, reduceCtorEq] at h

theorem intAt_blocks {m m' : Mem} {b : BlockId} (he : m'.blocks b = m.blocks b) {v : Int} (hi : IntAt m b 0 v) :
    IntAt m' b 0 v := by
  obtain ⟨⟨blk, h1, h2⟩, h3⟩ := hi
  refine ⟨⟨blk, he.trans h1, h2⟩, fun i hi => ?_⟩
  have := h3 i hi; unfold cellValAt at this ⊢; rw [he]; exact this

theorem attrsFrame_setMem (m : Mem) (b off : Nat) (bs : List AByte) : AttrsFrame m (setMem m b off bs) := by
  intro b' blk' h
  rw [setMem_blocks] at h
  split at h
  · subst_vars
    cases hb : m.blocks b' with
    | none => rw [hb] at h; cases h
    | some blk => rw [hb] at h; cases h; exact ⟨blk, rfl, rfl, rfl, rfl⟩
  · exact ⟨blk', h, rfl, rfl, rfl⟩

theorem attrsFrame_addCons (m : Mem) (cs : List PlaceCon) : AttrsFrame m (addCons m cs) :=
  fun _ blk' h => ⟨blk', h, rfl, rfl, rfl⟩

theorem AttrsFrame.trans {m₁ m₂ m₃ : Mem} (h₁ : AttrsFrame m₁ m₂) (h₂ : AttrsFrame m₂ m₃) : AttrsFrame m₁ m₃ := by
  intro b blk₃ h
  obtain ⟨blk₂, h2, e1, e2, e3⟩ := h₂ b blk₃ h
  obtain ⟨blk₁, h1, f1, f2, f3⟩ := h₁ b blk₂ h2
  exact ⟨blk₁, h1, e1.trans f1, e2.trans f2, e3.trans f3⟩

theorem intAt_setMem_self {m : Mem} {b : BlockId} {w v : Int} (hi : IntAt m b 0 w)
    (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) :
    IntAt (setMem m b 0 ((bytesOfInt 4 v).map VerifiedCC.C.AByte.int)) b 0 v := by
  obtain ⟨⟨blk, hb, ha, ho, hs, hal⟩, h3⟩ := hi
  have hr := h3 0 (by simp)
  have hra : ReadAt m b 0 4 4 := by
    unfold cellValAt at hr; rw [hb] at hr
    by_cases hok : ReadOK blk 0 4 4
    · exact ⟨blk, hb, hok⟩
    · simp [hok] at hr
  refine ⟨⟨_, setMem_blocks_self hb, ha, ho, hs, hal⟩, fun i hi => ?_⟩
  obtain rfl : i = 0 := by simpa using hi
  have := cellValAt_setMem_self (s := true) hra v
  rw [wrapInt_signed (by simpa using h1) (by simpa using h2) (by decide)] at this
  simpa using this

/-! ### Byte writes and observations: no pointer moves

`SFrame m M X`: `M` is `m` but for the bytes of the blocks `X`, with the
same liveness, sizes, choices and classes (what a byte write and a
condition's observations keep, unlike a commit). Every pointer means in
`M` what it meant in `m`, so every pointer cell outside `X` points where
it did (`SFrame.ptrsFrame`). -/

/-- A block with its bytes forgotten. -/
def eraseC (blk : Block) : Block := { blk with contents := fun _ => .undef }

/-- **`M` is `m` but for the bytes of the blocks `X`** and some
constraints added. -/
structure SFrame (m M : Mem) (X : List BlockId) : Prop where
  blocks : ∀ b, b ∉ X → M.blocks b = m.blocks b
  shape : ∀ b, (M.blocks b).map eraseC = (m.blocks b).map eraseC
  rest : ∃ cs, M = { m with blocks := M.blocks, constraints := cs ++ m.constraints }
  /-- Every byte written is an integer's (`CellsKept`). -/
  ints : ∀ b blk', M.blocks b = some blk' → ∃ blk, m.blocks b = some blk ∧
    ∀ j, blk'.contents j = blk.contents j ∨ ∃ x, blk'.contents j = .int x

namespace SFrame
variable {m m₁ m₂ m₃ M : Mem} {X Y : List BlockId}

theorem refl (m : Mem) : SFrame m m [] :=
  ⟨fun _ _ => rfl, fun _ => rfl, ⟨[], by cases m; rfl⟩, fun _ blk h => ⟨blk, h, fun _ => .inl rfl⟩⟩

theorem mono (h : SFrame m M X) (hXY : ∀ b, b ∈ X → b ∈ Y) : SFrame m M Y :=
  { h with blocks := fun b hb => h.blocks b fun hx => hb (hXY b hx) }

theorem trans (h₁ : SFrame m₁ m₂ X) (h₂ : SFrame m₂ m₃ Y) {Z : List BlockId} (hZ : ∀ b, b ∈ X ∨ b ∈ Y → b ∈ Z) :
    SFrame m₁ m₃ Z where
  blocks b hb := by
    rw [h₂.blocks b fun h => hb (hZ b (.inr h)), h₁.blocks b fun h => hb (hZ b (.inl h))]
  shape b := by rw [h₂.shape, h₁.shape]
  rest := by
    obtain ⟨c₁, e₁⟩ := h₁.rest
    obtain ⟨c₂, e₂⟩ := h₂.rest
    refine ⟨c₂ ++ c₁, ?_⟩
    cases m₁; cases m₂; cases m₃
    simp only [Mem.mk.injEq] at e₁ e₂ ⊢
    simp_all
  ints b blk₃ h₃ := by
    obtain ⟨blk₂, h₂', c₂⟩ := h₂.ints b blk₃ h₃
    obtain ⟨blk₁, h₁', c₁⟩ := h₁.ints b blk₂ h₂'
    refine ⟨blk₁, h₁', fun j => ?_⟩
    rcases c₂ j with e | e
    · rw [e]; exact c₁ j
    · exact .inr e

theorem setMem (m : Mem) (b off : Nat) (bs : List AByte)
    (hbs : ∀ a ∈ bs, ∃ x, a = AByte.int x := by simp) : SFrame m (VerifiedCC.Logic.setMem m b off bs) [b] where
  blocks x hx := setMem_blocks_ne (by simpa using hx)
  shape x := by
    rw [setMem_blocks]; split
    · subst x; cases m.blocks b <;> rfl
    · rfl
  rest := ⟨[], by rw [List.nil_append]; exact setMem_eq⟩
  ints x blk' hx := by
    rw [setMem_blocks] at hx
    split at hx
    · subst x
      cases hb : m.blocks b with
      | none => rw [hb] at hx; cases hx
      | some blk =>
        rw [hb] at hx
        cases hx
        refine ⟨blk, rfl, fun j => ?_⟩
        simp only [Mem.setBytes]
        split
        · rename_i hj
          right
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j - off < bs.length), Option.getD_some]
          exact hbs _ (List.getElem_mem _)
        · left; rfl
    · exact ⟨blk', hx, fun _ => .inl rfl⟩

theorem addCons (m : Mem) (cs : List PlaceCon) : SFrame m (VerifiedCC.Logic.VCG.addCons m cs) [] :=
  ⟨fun _ _ => rfl, fun _ => rfl, ⟨cs, rfl⟩, fun _ blk h => ⟨blk, h, fun _ => .inl rfl⟩⟩

theorem aliveB (h : SFrame m M X) (b : BlockId) : M.aliveB b = m.aliveB b := by
  have e := h.shape b
  unfold Mem.aliveB
  cases h₁ : M.blocks b <;> cases h₂ : m.blocks b <;> rw [h₁, h₂] at e <;> simp [eraseC] at e ⊢
  · rename_i b₁ b₂; cases b₁; cases b₂; simp only [Block.mk.injEq] at e; exact e.2.2.1

theorem blockSize (h : SFrame m M X) (b : BlockId) : M.blockSize b = m.blockSize b := by
  have e := h.shape b
  unfold Mem.blockSize
  cases h₁ : M.blocks b <;> cases h₂ : m.blocks b <;> rw [h₁, h₂] at e <;> simp [eraseC] at e ⊢
  · rename_i b₁ b₂; cases b₁; cases b₂; simp only [Block.mk.injEq] at e; exact e.1

theorem choice (h : SFrame m M X) : M.ambChoice = m.ambChoice := by
  obtain ⟨cs, e⟩ := h.rest; rw [e]

theorem rep (h : SFrame m M X) : M.ambRep = m.ambRep := by
  obtain ⟨cs, e⟩ := h.rest; rw [e]

theorem next (h : SFrame m M X) : M.next = m.next := by
  obtain ⟨cs, e⟩ := h.rest; rw [e]

theorem norm (h : SFrame m M X) (q : Ptr) : M.norm q = m.norm q := by
  cases q with
  | amb b₁ b₂ i s => simp only [Mem.norm, Mem.choiceOf, h.choice, h.rep, h.aliveB, h.blockSize]
  | _ => rfl

theorem choiceOf (h : SFrame m M X) (i : Nat) : M.choiceOf i = m.choiceOf i := by
  simp only [Mem.choiceOf, h.choice, h.rep]

theorem ptrTo (h : SFrame m M X) {q : Ptr} {b : BlockId} {off : Nat} (hp : Spec.PtrTo m q b off) :
    Spec.PtrTo M q b off := by
  unfold Spec.PtrTo at hp ⊢
  rw [h.norm]
  rcases hp with hp | ⟨h1, b₁, i, h2, h3, h4⟩
  · exact .inl hp
  · exact .inr ⟨h1, b₁, i, h2, h3, by rw [h.choiceOf]; exact h4⟩

theorem blocksFrame (h : SFrame m M X) : BlocksFrame m M X := h.blocks

theorem shapeKept (h : SFrame m M X) : ShapeKept m M := by
  intro b blk hb
  have es := h.shape b
  rw [hb] at es
  cases hM : M.blocks b with
  | none => rw [hM] at es; cases es
  | some blk' =>
    rw [hM] at es
    simp only [Option.map_some, Option.some.injEq] at es
    have e1 := congrArg Block.owner es
    have e2 := congrArg Block.shared es
    have e3 := congrArg Block.exposed es
    have e4 := congrArg Block.alive es
    have e5 := congrArg Block.size es
    have e6 := congrArg Block.align es
    have e7 := congrArg Block.addr es
    exact ⟨blk', rfl, e1, e2, e3, e4, e5, e6, e7⟩

theorem cellsKept (h : SFrame m M X) : CellsKept m M := by
  intro b off q hq
  unfold ptrCellAt at hq ⊢
  cases hM : M.blocks b with
  | none => simp only [hM, reduceCtorEq] at hq
  | some blk' =>
    simp only [hM] at hq
    obtain ⟨blk, hm, hc⟩ := h.ints b blk' hM
    have es := h.shape b
    rw [hM, hm] at es
    simp only [Option.map_some, Option.some.injEq] at es
    simp only [hm]
    by_cases hr : ReadOK blk' off 8 8
    · simp only [hr, ↓reduceIte] at hq
      have hbytes : Mem.getBytes blk off 8 = Mem.getBytes blk' off 8 := by
        unfold Mem.getBytes
        refine List.map_congr_left fun k hk => ?_
        have hf := wholePtr_getBytes hq (List.mem_range.mp hk)
        rcases hc (off + k) with e | ⟨x, e⟩
        · exact e.symm
        · rw [hf] at e; cases e
      have hr' : ReadOK (eraseC blk') off 8 8 := hr
      rw [es] at hr'
      have hr'' : ReadOK blk off 8 8 := hr'
      simp only [hr'', ↓reduceIte, hbytes]; exact hq
    · simp only [hr, ↓reduceIte, reduceCtorEq] at hq

theorem ptrsFrame (h : SFrame m M X) : PtrsFrame m M X := by
  intro slot o b off hs ⟨q, h1, h2⟩
  exact ⟨q, by unfold ptrCellAt at h1 ⊢; rw [h.blocks slot hs]; exact h1, h.ptrTo h2⟩

/-- **The Spec's frame of a call** (`ChangesOnly`) from an `SFrame`. -/
theorem changesOnly (h : SFrame m M X) (hfr : Mem.Fresh m) {bs : List BlockId} (hX : ∀ b, b ∈ X → b ∈ bs) :
    Spec.ChangesOnly m M bs := by
  obtain ⟨cs, e⟩ := h.rest
  have hn : M.next = m.next := h.next
  have hnone : ∀ b, m.next ≤ b → M.blocks b = none := fun b hb => by
    have := h.shape b; rw [hfr b hb] at this
    cases hM : M.blocks b with
    | none => rfl
    | some _ => rw [hM] at this; cases this
  refine ⟨cs, ⟨Nat.le_of_eq hn.symm, fun b _ hb => h.blocks b fun hx => hb (hX b hx), fun b _ _ => ?_,
    fun b blk hb hg => (by rw [hnone b hb] at hg; cases hg), fun b blk hb hg => (by rw [hnone b hb] at hg; cases hg),
    fun b hb => hnone b (by rw [hn] at hb; exact hb), (by rw [e]; exact Nat.le_refl _), (by rw [e]; exact Nat.le_refl _),
    fun i v hv => (by rw [h.choice]; exact hv), fun i j hij => (by rw [h.rep]; exact hij),
    fun i c hc => (by rw [h.choiceOf]; exact hc), (by rw [e]), ?_⟩⟩
  · have es := h.shape b
    cases h₂ : m.blocks b with
    | none =>
      rw [h₂] at es
      cases h₁ : M.blocks b with
      | none => rfl
      | some _ => rw [h₁] at es; cases es
    | some o =>
      rw [h₂] at es
      cases h₁ : M.blocks b with
      | none => rw [h₁] at es; cases es
      | some blk =>
        rw [h₁] at es
        cases blk; cases o
        simp only [Option.map_some, Option.some.injEq, eraseC, Block.mk.injEq] at es
        refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, .inl ⟨?_, ?_⟩⟩ <;> simp only [es]
  · unfold Spec.callRest; rw [e]

end SFrame

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

theorem blocks_lt {heap : Bool} (hF : FrB heap L m₀ A S M) {b : BlockId} (hb : b < m₀.next) : M.blocks b = m₀.blocks b :=
  hF.base.chain.blocks_lt hb

/-- **A static `int` of the unit, as an rvalue**, from its value in the
frame's entry memory. -/
theorem pv_static (hT : L.target = Target.x86_64_linux) {heap : Bool} (hF : FrB heap L m₀ A S M) {s : String} {b : BlockId}
    {P : Ast.Program} {v : Int} (hres : L.resolve A.unit s = some b) (hu : L.units[A.unit]? = some P)
    (hvol : (P.globals.toList.find? (·.symbol == s)).any (·.type.quals.volatile) = false)
    (hb : b < m₀.next) {blk : Block} (hblk : m₀.blocks b = some blk) (hk : blk.kind = .object true)
    (hc : blockConstFree blk = true) (hi : IntAt m₀ b 0 v) {t : QualType} {nm : Option String}
    (ht : t = .mk (.int .int) {} nm) {l l' : SrcPos} {f₁ f₂ : Bool} {rp : List ConvKind} {cat : ValueCat} :
    pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.global s none)) t .lvalue l) f₁ f₂ rp) t cat l') = some v := by
  subst ht
  have he := blocks_lt hF hb
  have hc' : cellVal M b 4 true 4 = some v :=
    cellVal_of_at (he.trans hblk) hk hc (by have := (intAt_blocks he hi).2 0 (by simp); simpa using this)
  simp only [pureVal]
  rw [readVal_eq rfl (by simp only [declVol]; rw [hu]; exact hvol)
    (show refBlock ⟨L, A⟩ (.global s none) = some b from hres)
    (show accessOf L.target (L.enums A.unit) _ = some (.int 4 true, 4) by rw [hT]; rfl), hc']
theorem volFree_global {s : String} {P : Ast.Program} (hu : L.units[A.unit]? = some P)
    (hvol : (P.globals.toList.find? (·.symbol == s)).any (·.type.quals.volatile) = false) {t : QualType} {l : SrcPos} :
    volFree ⟨L, A⟩ (.mk (.var (.global s none)) t .lvalue l) = true := by
  unfold volFree namedObj
  simp only [hu]
  cases hf : P.globals.toList.find? (·.symbol == s) with
  | none => rfl
  | some g => rw [hf] at hvol; simpa using hvol

/-- **The store `s = rhs;` into an `int` static** of the unit, unshared
and writable, below the frame's entry memory's `next`: the frame holds on
the entry memory written, which holds `v` there and is the old one on every
other block. -/
theorem reach_static_store (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : Fr L m₀ A S M)
    {s : String} {b : BlockId} {P : Ast.Program} (hres : L.resolve A.unit s = some b) (hu : L.units[A.unit]? = some P)
    (hvol : (P.globals.toList.find? (·.symbol == s)).any (·.type.quals.volatile) = false)
    (hb : b < m₀.next) {blk : Block} (hblk : m₀.blocks b = some blk) (hk : blk.kind = .object true)
    (hc : blockConstFree blk = true) (hsh : blk.shared = false) {w : Int} (hi : IntAt m₀ b 0 w)
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next) {rhs : Ast.Expr} {v : Int} (hr : pureVal ⟨L, A⟩ M rhs = some v)
    (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) {t : QualType} (ht : t = .mk (.int .int) {} none) {l l' : SrcPos}
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.global s none)) t .lvalue l) rhs) t .rvalue l')) k A stk M, log))
    (h : ∀ m₁ M', Fr L m₁ A S M' → (∀ b', K b' → b' < m₁.next) → m₁.next = m₀.next → IntAt m₁ b 0 v →
      (∀ b', b' ≠ b → m₁.blocks b' = m₀.blocks b') → AttrsFrame m₀ m₁ → SFrame m₀ m₁ [b] →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var (.global s none)) t .lvalue l) rhs) t .rvalue l')) k A stk M, log) := by
  subst ht
  have he := blocks_lt hF hb
  have hc' : cellVal M b 4 true 4 = some w :=
    cellVal_of_at (he.trans hblk) hk hc (by have := (intAt_blocks he hi).2 0 (by simp); simpa using this)
  refine reach_vcg_assignLt hIK hF
    (asgL_int (locVal_var (show refBlock ⟨L, A⟩ (.global s none) = some b from hres)) (volFree_global hu hvol) rfl
      (TrackerTheorems.Digits.access_int hT) (slotAt_of_cellAt (cellAt_of_cellVal hc')) hr)
    hb (fun blk' h' => by rw [he, hblk] at h'; cases h'; exact hsh) hKb hK hI
    (fun M' hF' _ hK' hI' => h _ M' hF' hK' (by simp) (intAt_setMem_self hi h1 h2)
      (fun b' hne => setMem_blocks_ne hne) (attrsFrame_setMem _ _ _ _) (SFrame.setMem _ _ _ _) hI')
end



/-! ### Statics as `recover` uses them -/

/-- **An `int` static `s` of the unit at block `b`**: resolved, not
`volatile`, below `m`'s `next`, and its block a writable non-`const`
unshared object. -/
def SOK (L : Linked) (A : Act) (P : Ast.Program) (m : Mem) (s : String) (b : BlockId) : Prop :=
  L.resolve A.unit s = some b ∧ (P.globals.toList.find? (·.symbol == s)).any (·.type.quals.volatile) = false ∧
    b < m.next ∧ ∀ blk, m.blocks b = some blk → blk.kind = .object true ∧ blockConstFree blk = true ∧ blk.shared = false

theorem SOK.of {L : Linked} {A : Act} {P : Ast.Program} {m m' : Mem} {s : String} {b : BlockId} (h : SOK L A P m s b)
    (hA : AttrsFrame m m') (hn : m'.next = m.next) : SOK L A P m' s b := by
  refine ⟨h.1, h.2.1, hn ▸ h.2.2.1, fun blk' hb => ?_⟩
  obtain ⟨blk, h1, e1, e2, e3⟩ := hA b blk' hb
  obtain ⟨k1, k2, k3⟩ := h.2.2.2 blk h1
  exact ⟨e2.trans k1, by simp only [blockConstFree] at k2 ⊢; rw [e3]; exact k2, e1.trans k3⟩

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

theorem pv_sok (hT : L.target = Target.x86_64_linux) {heap : Bool} (hF : FrB heap L m₀ A S M) {s : String} {b : BlockId}
    {P : Ast.Program} {v : Int} (hu : L.units[A.unit]? = some P) (hs : SOK L A P m₀ s b) (hi : IntAt m₀ b 0 v)
    {t : QualType} {nm : Option String} (ht : t = .mk (.int .int) {} nm) {l l' : SrcPos} {f₁ f₂ : Bool}
    {rp : List ConvKind} {cat : ValueCat} :
    pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.global s none)) t .lvalue l) f₁ f₂ rp) t cat l') = some v := by
  obtain ⟨blk, hb, -⟩ := hi.1
  obtain ⟨k1, k2, -⟩ := hs.2.2.2 blk hb
  exact pv_static hT hF hs.1 hu hs.2.1 hs.2.2.1 hb k1 k2 hi ht

/-- **`x o s`** for an `int` local `x` and the static `s`, as a
condition. -/
theorem cv_cmpStatic (hT : L.target = Target.x86_64_linux) {heap : Bool} (hF : FrB heap L m₀ A S M) {s : String} {b : BlockId}
    {P : Ast.Program} {w : Int} (hu : L.units[A.unit]? = some P) (hs : SOK L A P m₀ s b) (hi : IntAt m₀ b 0 w)
    {x : String} {sl : Slot} {level : Int} (hl : look S x = some sl) (hlay : sl.lay = .int 4 true 4) (hv : sl.v = .int level)
    {t : QualType} (ht : t = .mk (.int .int) {} none) (hlo : LayOK L A t (.int 4 true 4)) (o : CmpOp)
    {l₁ l₂ l₃ l₄ l₅ : SrcPos} :
    condVal ⟨L, A⟩ M (.mk (.cmp o (.signed 32)
        (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) false false []) t .rvalue l₂)
        (.mk (.conv .lvalue (.mk (.var (.global s none)) t .lvalue l₃) false false []) t .rvalue l₄) false) t .rvalue l₅) =
      some (if cmpNum o level w then 1 else 0) := by
  apply condVal_of_pureVal
  have h₁ := hF.pureVal hl hlay hv hlo (l₁ := l₁) (l₂ := l₂) (f₁ := false) (f₂ := false) (rp := []) (c := .rvalue) (t' := t)
  have h₂ := pv_sok hT hF hu hs hi ht (l := l₃) (l' := l₄) (f₁ := false) (f₂ := false) (rp := []) (cat := .rvalue)
  subst ht
  simp only [pureVal] at h₁ h₂ ⊢
  simp (config := { decide := true }) only [intTy, cmpIsInt, Ast.Expr.ty, QualType.ty, QualType.quals, ↓reduceIte,
    h₁, h₂]

/-- The store lemma on `SOK`. -/
theorem reach_sok_store (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : Fr L m₀ A S M)
    {s : String} {b : BlockId} {P : Ast.Program} (hu : L.units[A.unit]? = some P) (hs : SOK L A P m₀ s b)
    {w : Int} (hi : IntAt m₀ b 0 w)
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next) {rhs : Ast.Expr} {v : Int} (hr : pureVal ⟨L, A⟩ M rhs = some v)
    (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) {t : QualType} (ht : t = .mk (.int .int) {} none) {l l' : SrcPos}
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.global s none)) t .lvalue l) rhs) t .rvalue l')) k A stk M, log))
    (h : ∀ m₁ M', Fr L m₁ A S M' → (∀ b', K b' → b' < m₁.next) → m₁.next = m₀.next → IntAt m₁ b 0 v →
      (∀ b', b' ≠ b → m₁.blocks b' = m₀.blocks b') → AttrsFrame m₀ m₁ → SFrame m₀ m₁ [b] →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var (.global s none)) t .lvalue l) rhs) t .rvalue l')) k A stk M, log) := by
  obtain ⟨blk, hb, -⟩ := hi.1
  obtain ⟨k1, k2, k3⟩ := hs.2.2.2 blk hb
  exact reach_static_store hIK hT hF hs.1 hu hs.2.1 hs.2.2.1 hb k1 k2 k3 hi hKb hK hr h1 h2 ht hI h

/-- **`if (level o s) s = rhs;`**: the static holds `rhs`'s value when the
comparison holds, else its old value. -/
theorem reach_ifStore (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : Fr L m₀ A S M)
    {s : String} {b : BlockId} {P : Ast.Program} (hu : L.units[A.unit]? = some P) (hs : SOK L A P m₀ s b)
    {w : Int} (hi : IntAt m₀ b 0 w) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    {x : String} {sl : Slot} {level : Int} (hl : look S x = some sl) (hlay : sl.lay = .int 4 true 4) (hv : sl.v = .int level)
    {t : QualType} (ht : t = .mk (.int .int) {} none) (hlo : LayOK L A t (.int 4 true 4)) (o : CmpOp)
    {rhs : Ast.Expr} {v : Int} (hr : ∀ m M', Fr L m A S M' → pureVal ⟨L, A⟩ M' rhs = some v)
    (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) {l₁ l₂ l₃ l₄ l₅ l₆ l₇ : SrcPos}
    (hI : I (.stmt (.ite (.mk (.cmp o (.signed 32)
        (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) false false []) t .rvalue l₂)
        (.mk (.conv .lvalue (.mk (.var (.global s none)) t .lvalue l₃) false false []) t .rvalue l₄) false) t .rvalue l₅)
      (.expr (.mk (.assign (.mk (.var (.global s none)) t .lvalue l₆) rhs) t .rvalue l₇)) .null) k A stk M, log))
    (h : ∀ m₁ M', Fr L m₁ A S M' → (∀ b', K b' → b' < m₁.next) → m₁.next = m₀.next →
      IntAt m₁ b 0 (if cmpNum o level w then v else w) →
      (∀ b', b' ≠ b → m₁.blocks b' = m₀.blocks b') → AttrsFrame m₀ m₁ → SFrame m₀ m₁ [b] →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (.mk (.cmp o (.signed 32)
        (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) false false []) t .rvalue l₂)
        (.mk (.conv .lvalue (.mk (.var (.global s none)) t .lvalue l₃) false false []) t .rvalue l₄) false) t .rvalue l₅)
      (.expr (.mk (.assign (.mk (.var (.global s none)) t .lvalue l₆) rhs) t .rvalue l₇)) .null) k A stk M, log) := by
  refine reach_vcg_iteC hIK hF (cv_cmpStatic hT hF hu hs hi hl hlay hv ht hlo o) hK hI ?_ ?_
  · intro cs M' hF' _ hK' hx hI'
    have hc : cmpNum o level w = true := by cases hc : cmpNum o level w <;> simp_all
    have hA0 := attrsFrame_addCons m₀ cs
    refine reach_sok_store hIK hT hF' hu (hs.of hA0 rfl) (intAt_blocks rfl hi) hKb hK' (hr _ _ hF') h1 h2 ht hI' ?_
    intro m₁ M'' hF'' hK'' hn hi' hb' hA' hS' hI''
    exact h m₁ M'' hF'' hK'' hn (by simpa [hc] using hi') (fun b' hne => hb' b' hne) (AttrsFrame.trans hA0 hA')
      ((SFrame.addCons m₀ cs).trans hS' (by simp)) hI''
  · intro cs M' hF' _ hK' hx hI'
    have hc : cmpNum o level w = false := by cases hc : cmpNum o level w <;> simp_all
    exact h _ M' hF' hK' rfl (by simpa [hc] using intAt_blocks (m' := addCons m₀ cs) rfl hi) (fun _ _ => rfl)
      (attrsFrame_addCons m₀ cs) ((SFrame.addCons m₀ cs).mono (by simp)) hI'
end

/-- The five statics `recover` writes hold `s`. -/
def LevelsAt (m : Mem) (b₁ b₂ b₃ b₄ b₅ : BlockId) (s : Levels) : Prop :=
  IntAt m b₁ 0 s.noncheaplevel ∧ IntAt m b₂ 0 s.eqlevFirst ∧ IntAt m b₃ 0 s.gcaCanon ∧ IntAt m b₄ 0 s.eqlevCanon ∧
    IntAt m b₅ 0 s.compCanon

end LvccNautyProofs.C.Statics

namespace LvccNautyProofs.C.Recover
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs LvccNautyProofs.Spec LvccNautyProofs.C.Statics LvccNautyProofs.Search

c_body recB := (fb uNauty "recover").body

theorem pv_level {L : Linked} {m₀ M : Mem} {A : Act} {S : List Scope} (hF : Fr L m₀ A S M)
    {sl : Slot} {level : Int} (hl : look S "level" = some sl) (hlay : sl.lay = .int 4 true 4) (hv : sl.v = .int level)
    (hlo : LayOK L A recB.ty0 (.int 4 true 4)) {l₁ l₂ : SrcPos} :
    pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local "level")) recB.ty0 .lvalue l₁) false false [])
      recB.ty0 .rvalue l₂) = some level :=
  hF.pureVal hl hlay hv hlo

theorem pv_level1 {L : Linked} {m₀ M : Mem} {A : Act} {S : List Scope} (hF : Fr L m₀ A S M)
    {sl : Slot} {level : Int} (hl : look S "level" = some sl) (hlay : sl.lay = .int 4 true 4) (hv : sl.v = .int level)
    (hlo : LayOK L A recB.ty0 (.int 4 true 4)) (h1 : -2 ^ 31 ≤ level) (h2 : level + 1 < 2 ^ 31) {l₁ l₂ l₃ l₄ : SrcPos} :
    pureVal ⟨L, A⟩ M (.mk (.arith .add (.signed 32)
      (.mk (.conv .lvalue (.mk (.var (.local "level")) recB.ty0 .lvalue l₁) false false []) recB.ty0 .rvalue l₂)
      (.mk (.intConst 1) recB.ty0 .rvalue l₃) false) recB.ty0 .rvalue l₄) = some (level + 1) := by
  have h := pv_level hF hl hlay hv hlo (l₁ := l₁) (l₂ := l₂)
  simp only [pureVal] at h ⊢
  simp (config := { decide := true }) only [intTy, Ast.Expr.ty, QualType.ty, QualType.quals, ↓reduceIte, h,
    arithIntOf]
  exact intArith_add_signed ⟨by simp; omega, by simp; omega⟩

theorem cRecoverLevels_eq (level : Int) (lv : Levels) :
    cRecoverLevels level lv =
      ⟨if level < lv.noncheaplevel then level + 1 else lv.noncheaplevel,
        if level < lv.eqlevFirst then level else lv.eqlevFirst, if level < lv.gcaCanon then level else lv.gcaCanon,
        if level ≤ lv.eqlevCanon then level else lv.eqlevCanon, if level ≤ lv.eqlevCanon then 0 else lv.compCanon⟩ := by
  obtain ⟨a, b, c, d, e⟩ := lv
  unfold cRecoverLevels
  by_cases h1 : level < a <;> by_cases h2 : level < b <;> by_cases h3 : level < c <;> by_cases h4 : level ≤ d <;>
    simp [h1, h2, h3, h4]

theorem mem_or_mem {Z : List BlockId} {x : BlockId} (hx : x ∈ Z) : ∀ b, b ∈ Z ∨ b ∈ [x] → b ∈ Z :=
  fun b h => h.elim id fun h => (List.mem_singleton.mp h) ▸ hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **nauty.c:1075-1083**, the statics' part of `recover`, from the end of
the `ptn` loop: the five statics `recover` writes hold `cRecoverLevels`'s
values, every other block is kept. -/
theorem recTail {L : Linked} {E : EnvSpec} (hT : L.target = Target.x86_64_linux)
    {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : VCG.IKeep I K)
    {m₀ M : Mem} {A : Act} {S : List Scope} {log : List Event} {stk : List Frame} {kk : Cont}
    (hK : ∀ b, K b → b < m₀.next) (hF : Fr L m₀ A S M) (p : Nat → SrcPos) {P : Ast.Program}
    (hu : L.units[A.unit]? = some P)
    {sl : Slot} {level : Int} (hl : look S "level" = some sl) (hlay : sl.lay = .int 4 true 4) (hv : sl.v = .int level)
    (hlo : LayOK L A recB.ty0 (.int 4 true 4)) (hl0 : 0 ≤ level) (hl1 : level + 1 < 2 ^ 31)
    {b₁ b₂ b₃ b₄ b₅ b₆ : BlockId} (hnd : [b₁, b₂, b₃, b₄, b₅, b₆].Nodup)
    (hs₁ : SOK L A P m₀ "noncheaplevel" b₁) (hs₂ : SOK L A P m₀ "eqlev_first" b₂) (hs₃ : SOK L A P m₀ "gca_canon" b₃)
    (hs₄ : SOK L A P m₀ "eqlev_canon" b₄) (hs₅ : SOK L A P m₀ "comp_canon" b₅) (hs₆ : SOK L A P m₀ "getcanon" b₆)
    (hK₀ : ¬ K b₁ ∧ ¬ K b₂ ∧ ¬ K b₃ ∧ ¬ K b₄ ∧ ¬ K b₅)
    {lv : Levels} (hlv : LevelsAt m₀ b₁ b₂ b₃ b₄ b₅ lv) (hg : IntAt m₀ b₆ 0 1)
    (hI : I (.stmt (recB.L1075_2 p) (Cont.seq [recB.L1076_2 p, recB.L1077 p] kk) A stk M, log))
    (h : ∀ m₁ M', Fr L m₁ A S M' → (∀ b, K b → b < m₁.next) → m₁.next = m₀.next →
      LevelsAt m₁ b₁ b₂ b₃ b₄ b₅ (cRecoverLevels level lv) →
      (∀ b, b ∉ [b₁, b₂, b₃, b₄, b₅] → m₁.blocks b = m₀.blocks b) → AttrsFrame m₀ m₁ → SFrame m₀ m₁ [b₁, b₂, b₃, b₄, b₅] →
      I (.stmt .null (Cont.seq [] kk) A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null (Cont.seq [] kk) A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (recB.L1075_2 p) (Cont.seq [recB.L1076_2 p, recB.L1077 p] kk) A stk M, log) := by
  obtain ⟨hK₁, hK₂, hK₃, hK₄, hK₅⟩ := hK₀
  obtain ⟨hv₁, hv₂, hv₃, hv₄, hv₅⟩ := hlv
  have hlm : -2 ^ 31 ≤ level := by omega
  -- noncheaplevel
  unfold recB.L1075_2 recB.L1075
  refine reach_ifStore hIK hT hF hu hs₁ hv₁ hK₁ hK hl hlay hv rfl hlo .lt
    (fun _ _ hF' => pv_level1 hF' hl hlay hv hlo hlm hl1) (by omega) hl1 hI ?_
  intro m₁ M₁ hF₁ hKm₁ hn₁ hw₁ hb₁ hA₁ hS₁ hI₁
  refine reach_nullSeq hIK hI₁ fun hI₁ => ?_
  -- eqlev_first
  unfold recB.L1076_2 recB.L1076
  refine reach_ifStore hIK hT hF₁ hu (hs₂.of hA₁ hn₁) (intAt_blocks (hb₁ _ (by rintro rfl; simp at hnd)) hv₂) hK₂ hKm₁ hl hlay hv rfl
    hlo .lt (fun _ _ hF' => pv_level hF' hl hlay hv hlo) hlm (by omega) hI₁ ?_
  intro m₂ M₂ hF₂ hKm₂ hn₂ hw₂ hb₂ hA₂ hS₂ hI₂
  refine reach_nullSeq hIK hI₂ fun hI₂ => ?_
  have n12 : b₁ ≠ b₂ := by rintro rfl; simp at hnd
  have n13 : b₁ ≠ b₃ := by rintro rfl; simp at hnd
  have n14 : b₁ ≠ b₄ := by rintro rfl; simp at hnd
  have n15 : b₁ ≠ b₅ := by rintro rfl; simp at hnd
  have n16 : b₁ ≠ b₆ := by rintro rfl; simp at hnd
  have n23 : b₂ ≠ b₃ := by rintro rfl; simp at hnd
  have n24 : b₂ ≠ b₄ := by rintro rfl; simp at hnd
  have n25 : b₂ ≠ b₅ := by rintro rfl; simp at hnd
  have n26 : b₂ ≠ b₆ := by rintro rfl; simp at hnd
  have n34 : b₃ ≠ b₄ := by rintro rfl; simp at hnd
  have n35 : b₃ ≠ b₅ := by rintro rfl; simp at hnd
  have n36 : b₃ ≠ b₆ := by rintro rfl; simp at hnd
  have n45 : b₄ ≠ b₅ := by rintro rfl; simp at hnd
  have n46 : b₄ ≠ b₆ := by rintro rfl; simp at hnd
  have n56 : b₅ ≠ b₆ := by rintro rfl; simp at hnd
  have hA₀₂ := AttrsFrame.trans hA₁ hA₂
  have hS₀₂ := hS₁.trans hS₂ (Z := [b₁, b₂, b₃, b₄, b₅]) (by simp)
  have hn₀₂ := hn₂.trans hn₁
  have he₂ : ∀ b, b ≠ b₁ → b ≠ b₂ → m₂.blocks b = m₀.blocks b := fun b h1 h2 => (hb₂ b h2).trans (hb₁ b h1)
  -- getcanon
  unfold recB.L1077
  refine reach_vcg_iteC hIK hF₂ (x := 1) (condVal_of_pureVal (pv_sok hT hF₂ hu (hs₆.of hA₀₂ hn₀₂)
    (intAt_blocks (he₂ _ n16.symm n26.symm) hg) rfl)) hKm₂ hI₂ ?_ ?_
  · intro cs M₃ hF₃ _ hKm₃ _ hI₃
    unfold recB.L1079_3
    refine reach_block_nil hIK hI₃ fun hI₃ => ?_
    refine reach_nullSeq hIK hI₃ fun hI₃ => ?_
    have hA₀₃ := AttrsFrame.trans hA₀₂ (attrsFrame_addCons m₂ cs)
    have he₃ : ∀ b, b ≠ b₁ → b ≠ b₂ → (addCons m₂ cs).blocks b = m₀.blocks b := he₂
    -- gca_canon
    unfold recB.L1079_2 recB.L1079
    refine reach_ifStore hIK hT hF₃ hu (hs₃.of hA₀₃ hn₀₂) (intAt_blocks (he₃ _ n13.symm n23.symm) hv₃) hK₃ hKm₃ hl hlay
      hv rfl hlo .lt (fun _ _ hF' => pv_level hF' hl hlay hv hlo) hlm (by omega) hI₃ ?_
    intro m₄ M₄ hF₄ hKm₄ hn₄ hw₄ hb₄ hA₄ hS₄ hI₄
    refine reach_nullSeq hIK hI₄ fun hI₄ => ?_
    have hA₀₄ := AttrsFrame.trans hA₀₃ hA₄
    have hn₀₄ : m₄.next = m₀.next := hn₄.trans hn₀₂
    have he₄ : ∀ b, b ≠ b₁ → b ≠ b₂ → b ≠ b₃ → m₄.blocks b = m₀.blocks b :=
      fun b h1 h2 h3 => (hb₄ b h3).trans (he₃ b h1 h2)
    -- eqlev_canon
    unfold recB.L1080
    refine reach_vcg_iteC hIK hF₄ (cv_cmpStatic hT hF₄ hu (hs₄.of hA₀₄ hn₀₄)
      (intAt_blocks (he₄ _ n14.symm n24.symm n34.symm) hv₄) hl hlay hv rfl hlo .le) hKm₄ hI₄ ?_ ?_
    · intro cs' M₅ hF₅ _ hKm₅ hx hI₅
      have hc : level ≤ lv.eqlevCanon := by
        by_cases h' : level ≤ lv.eqlevCanon
        · exact h'
        · simp [cmpNum, h'] at hx
      unfold recB.L1082_2
      refine reach_block_nil hIK hI₅ fun hI₅ => ?_
      refine reach_nullSeq hIK hI₅ fun hI₅ => ?_
      have hA₀₅ := AttrsFrame.trans hA₀₄ (attrsFrame_addCons m₄ cs')
      have he₅ : ∀ b, b ≠ b₁ → b ≠ b₂ → b ≠ b₃ → (addCons m₄ cs').blocks b = m₀.blocks b := he₄
      unfold recB.L1082
      refine reach_sok_store hIK hT hF₅ hu (hs₄.of hA₀₅ hn₀₄) (intAt_blocks (he₅ _ n14.symm n24.symm n34.symm) hv₄)
        hK₄ hKm₅ (pv_level hF₅ hl hlay hv hlo) hlm (by omega) rfl hI₅ ?_
      intro m₆ M₆ hF₆ hKm₆ hn₆ hw₆ hb₆ hA₆ hS₆ hI₆
      refine reach_nullSeq hIK hI₆ fun hI₆ => ?_
      have hA₀₆ := AttrsFrame.trans hA₀₅ hA₆
      have hn₀₆ : m₆.next = m₀.next := hn₆.trans hn₀₄
      unfold recB.L1083
      refine reach_sok_store hIK hT hF₆ hu (hs₅.of hA₀₆ hn₀₆)
        (intAt_blocks ((hb₆ _ n45.symm).trans (he₅ _ n15.symm n25.symm n35.symm)) hv₅)
        hK₅ hKm₆ (v := 0) (by simp [pureVal]) (by decide) (by decide) rfl hI₆ ?_
      intro m₇ M₇ hF₇ hKm₇ hn₇ hw₇ hb₇ hA₇ hS₇ hI₇
      refine reach_nullSeqEnd hIK hI₇ fun hI₇ => ?_
      refine reach_vcg_endNil hIK hI₇ fun hI₇ => ?_
      refine reach_nullSeqEnd hIK hI₇ fun hI₇ => ?_
      refine reach_vcg_endNil hIK hI₇ fun hI₇ => ?_
      refine h m₇ M₇ hF₇ hKm₇ (hn₇.trans hn₀₆) ?_ ?_ (AttrsFrame.trans hA₀₆ hA₇)
        ((((((hS₀₂.trans (SFrame.addCons m₂ cs) (Z := [b₁, b₂, b₃, b₄, b₅]) (by simp)).trans hS₄ (Z := [b₁, b₂, b₃, b₄, b₅]) (mem_or_mem (by simp))).trans
          (SFrame.addCons m₄ cs') (Z := [b₁, b₂, b₃, b₄, b₅]) (by simp)).trans hS₆ (Z := [b₁, b₂, b₃, b₄, b₅]) (mem_or_mem (by simp))).trans hS₇ (Z := [b₁, b₂, b₃, b₄, b₅]) (mem_or_mem (by simp)))) hI₇
      · rw [cRecoverLevels_eq]
        simp only [hc, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_, hw₇⟩
        · exact intAt_blocks (m := m₁) ((hb₇ _ n15).trans ((hb₆ _ n14).trans ((hb₄ _ n13).trans (hb₂ _ n12)))) (by simpa [cmpNum] using hw₁)
        · exact intAt_blocks (m := m₂) ((hb₇ _ n25).trans ((hb₆ _ n24).trans (hb₄ _ n23))) (by simpa [cmpNum] using hw₂)
        · exact intAt_blocks (m := m₄) ((hb₇ _ n35).trans (hb₆ _ n34)) (by simpa [cmpNum] using hw₄)
        · exact intAt_blocks (hb₇ _ n45) hw₆
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
        exact (hb₇ _ hb.2.2.2.2).trans ((hb₆ _ hb.2.2.2.1).trans (he₅ _ hb.1 hb.2.1 hb.2.2.1))
    · intro cs' M₅ hF₅ _ hKm₅ hx hI₅
      have hc : ¬ level ≤ lv.eqlevCanon := fun h' => by simp [cmpNum, h'] at hx
      refine reach_nullSeqEnd hIK hI₅ fun hI₅ => ?_
      refine reach_vcg_endNil hIK hI₅ fun hI₅ => ?_
      refine h (addCons m₄ cs') M₅ hF₅ hKm₅ hn₀₄ ?_ ?_ (AttrsFrame.trans hA₀₄ (attrsFrame_addCons m₄ cs'))
        (((hS₀₂.trans (SFrame.addCons m₂ cs) (Z := [b₁, b₂, b₃, b₄, b₅]) (by simp)).trans hS₄ (Z := [b₁, b₂, b₃, b₄, b₅]) (mem_or_mem (by simp))).trans
          (SFrame.addCons m₄ cs') (Z := [b₁, b₂, b₃, b₄, b₅]) (by simp)) hI₅
      · rw [cRecoverLevels_eq]
        simp only [hc, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact intAt_blocks (m := m₁) (m' := addCons m₄ cs') ((hb₄ _ n13).trans (hb₂ _ n12)) (by simpa [cmpNum] using hw₁)
        · exact intAt_blocks (m := m₂) (m' := addCons m₄ cs') (hb₄ _ n23) (by simpa [cmpNum] using hw₂)
        · exact intAt_blocks (m := m₄) (m' := addCons m₄ cs') rfl (by simpa [cmpNum] using hw₄)
        · exact intAt_blocks (m' := addCons m₄ cs') (he₄ _ n14.symm n24.symm n34.symm) hv₄
        · exact intAt_blocks (m' := addCons m₄ cs') (he₄ _ n15.symm n25.symm n35.symm) hv₅
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
        exact he₄ _ hb.1 hb.2.1 hb.2.2.1
  · intro cs M₃ hF₃ _ hKm₃ hx hI₃
    exact absurd hx (by decide)

/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.FirstterminalStatics
import LvccNautyProofs.C.Recover
import TrackerTheorems.VCG.AssignChainLt
import LvccNautyProofs.Model.Search.Firstterminal

/-!
# `firstterminal` (nauty.c:867-888) meets `FirstterminalSpec`

Statement by statement (frontend AST: `ftB`, dumped in the WP4c survey):

* 871 `stats->maxlevel = level;` and 886 `stats->canupdates = 1;`: a member
  store through the static pointer `stats` (`reach_statsStore`:
  `locVal_memberDeref` over `pv_staticPtr`, `reach_vcg_assignLtS`);
* 872 and 880, the chained stores into three `int` statics
  (`reach_vcg_assignChain`, the chain built link by link: the frontend gives
  every node its own position, so `asgChain_three` does not apply);
* 873, 874, 885, a store at index `level + 1` through a static pointer, and
  the copy loops 876, 883 (`lab[i]`, through the parameter) and 884
  (`firstcode[i]`, through a static pointer), each store `reach_idxStore`;
* 878 `if (getcanon)`, `getcanon` 1 (`reach_ifStatic1`); 881-882 `ftZeros`.

No store commits a pointer: the frame's entry memory moves by byte writes and
observations only (`SFrame`), so every pointer cell keeps its meaning.

`firstterminalASpec_blk` proves `FirstterminalSpec` under
* STAGING (lift owner afc3, an `.amb`-aware load rule; ALL.txt
  staging-literal-heapptr): the `lab` argument is the literal template,
  `args = [pb H.lab, iv level]`, and each of the six static heap pointer cells
  `stats`, `firstcode`, `firsttc`, `firstlab`, `canonlab`, `canoncode` holds the
  literal pointer, `ptrCellAt m (S.blk 0 "<x>") 0 8 = some (.blk H.<x> 0 .whole)`.
  FALSE in general: `malloc`'s results go through `IntToPtr` and may be
  ambiguous (`.amb`), which `NautyState`'s `PtrToAt` allows and the pin's
  member and pointer-arithmetic reads do not;
* STAGING (rule owner a12f, a read with a pick, `Mem.LoadV.wide`): the
  never-written `firstcode[0]`, read at 884 when `i = 0`, is determinate,
  `∃ x : Int, CellsAt m H.firstcode 0 2 true [x]`. FALSE in general
  (`DYNALLOC1`, uninitialised). Nothing depends on the value copied into
  `canoncode[0]` (`CellsFrom` holds codes from index 1; `cellsFrom_set_zero`);
* interim `hstats : LiveAt m H.stats 88 8` (v17 item 19: `stats->f` needs the
  whole `statsblk`, 88 bytes, `memberPtr`'s `addPtr` check);
* interim `hlt`, `hslt` (v17 item 15), as for `recover`.
-/

namespace LvccNautyProofs.C.FT
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs LvccNautyProofs.Spec LvccNautyProofs.C.Statics LvccNautyProofs.Search
  LvccNautyProofs.C.Cheap LvccNautyProofs.C.CallFrameSteps

set_option maxRecDepth 100000 in
theorem ft_names : VCG.paramNames (fb uNauty "firstterminal") = ["lab", "level"] := by rfl

set_option maxRecDepth 100000 in
theorem ft_size : (fb uNauty "firstterminal").params.size = 2 := by decide

/-- The parameters' scope. -/
abbrev fS (b bl : BlockId) (level : Nat) : List Scope :=
  [⟨b, 2, [⟨"lab", b, .ptr, .ptr (.blk bl 0 .whole)⟩, ⟨"level", b + 1, .int 4 true 4, .int level⟩]⟩]

/-- The activation at entry. -/
abbrev fA (b : BlockId) : Act :=
  bindFrom (Act.start uNauty (fd uNauty "firstterminal") (fb uNauty "firstterminal")) ["lab", "level"] b

/-- The local's scope. -/
abbrev iS (c : BlockId) (vi : SV) : Scope := ⟨c, 1, [⟨"i", c, .int 4 true 4, vi⟩]⟩

theorem look_i {c b bl : BlockId} {level : Nat} {v : SV} :
    look (iS c v :: fS b bl level) "i" = some ⟨"i", c, .int 4 true 4, v⟩ := by
  simp only [look, lookL, flat, iS, fS]; rfl

theorem look_lab {c b bl : BlockId} {level : Nat} {v : SV} :
    look (iS c v :: fS b bl level) "lab" = some ⟨"lab", b, .ptr, .ptr (.blk bl 0 .whole)⟩ := by
  simp only [look, lookL, flat, iS, fS]; rfl

theorem look_level {c b bl : BlockId} {level : Nat} {v : SV} :
    look (iS c v :: fS b bl level) "level" = some ⟨"level", b + 1, .int 4 true 4, .int level⟩ := by
  simp only [look, lookL, flat, iS, fS]; rfl

theorem lo2 {L : Linked} (hT : L.target = Target.x86_64_linux) (A : Act) : LayOK L A ftB.ty2 (.int 4 true 4) :=
  ⟨rfl, by rw [hT]; rfl⟩

theorem lo5 {L : Linked} (hT : L.target = Target.x86_64_linux) (A : Act) : LayOK L A ftB.ty5 .ptr :=
  ⟨rfl, by rw [hT]; rfl⟩

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`*(p + i) = rhs;`** for a pointer expression `p` reading as the start
of a block `bd` below the frame's entry memory's `next`, writable, with room
for cell `j` of `w` bytes, `i` reading `j` and `rhs` an integer `v`: the
frame holds at the entry memory with cell `j` written. -/
theorem reach_idxStore (hIK : VCG.IKeep I K) {heap : Bool} (hF : FrB heap L m₀ A S M) {pe ie rhs : Ast.Expr}
    {bd : BlockId}
    (hp : ptrVal ⟨L, A⟩ M pe = some (.blk bd 0 .whole)) (hbd : bd < m₀.next) (hKb : ¬ K bd)
    (hK : ∀ b, K b → b < m₀.next) {w sz : Nat} (hw : 0 < w) (hL : Spec.LiveAt m₀ bd sz w) (hWr : Writable m₀ bd sz)
    {j : Nat} (hj : w * j + w ≤ sz) (hi : pureVal ⟨L, A⟩ M ie = some (j : Int)) {v : Int}
    (hr : pureVal ⟨L, A⟩ M rhs = some v) {pt et ty : QualType} {cat : ValueCat} {l₁ l₂ l₃ : SrcPos}
    (ht : intTy et = true) (hacc : accessOf L.target (L.enums A.unit) et = some (.int w true, w))
    (hv : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd pe ie w false) pt .rvalue l₁) true) et .lvalue l₂) = true)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.deref (.mk (.ptrAdd pe ie w false) pt .rvalue l₁) true) et .lvalue l₂)
      rhs) ty cat l₃)) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ bd (w * j) ((bytesOfInt w v).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign (.mk (.deref (.mk (.ptrAdd pe ie w false) pt .rvalue l₁) true)
      et .lvalue l₂) rhs) ty cat l₃)) k A stk M, log) := by
  have heM : M.blocks bd = m₀.blocks bd := blocks_lt hF hbd
  have hLM : Spec.LiveAt M bd sz w := liveAt_of_blocks heM hL
  have hWM : Writable M bd sz := fun blk hb => hWr blk (heM ▸ hb)
  obtain ⟨blk, hblk, hal, hobj, hsz, -⟩ := hLM
  have hslot : SlotAt M bd (w * j) w w := slotAt_of_live hw ⟨blk, hblk, hal, hobj, hsz, by
    obtain ⟨_, hb', -, -, -, ha⟩ := liveAt_of_blocks heM hL; rw [hblk] at hb'; cases hb'; exact ha⟩ hWM hj
    (Nat.dvd_mul_right w j)
  refine reach_vcg_assignLtS hIK hF
    (asgL_int (lhs := .mk (.deref (.mk (.ptrAdd pe ie w false) pt .rvalue l₁) true) et .lvalue l₂) (v := v)
      ?loc hv ht hacc hslot hr) hbd StoreOK.ints hKb hK hI
    (fun M' hF' hK' hI' => h M' hF' (fun b hb => by simpa using hK' b hb) hI')
  case loc =>
    refine locVal_derefV ((ptrVal_ptrAdd (k := (j : Int)) hp hi hblk hal hobj (by omega) (by omega)
      (by push_cast; have : (w : Int) * j + w ≤ blk.size := by exact_mod_cast (by omega : w * j + w ≤ blk.size)
          rw [Int.mul_comm]; omega)).trans ?_)
    congr 2; push_cast; rw [Int.mul_comm]; omega
/-- `stats->f`, the `statsblk` member `i` of type `t`, as `firstterminal`'s AST has it. -/
@[reducible] noncomputable def statsF (i : Nat) (t : QualType) (l₁ l₂ l₃ l₄ : SrcPos) : Ast.Expr :=
  .mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.global "stats")) ftB.ty0 .lvalue l₁) false false [])
    ftB.ty0 .rvalue l₂) false) ftB.ty1 .lvalue l₃) 39 i) t .lvalue l₄

/-- **`stats->f = rhs;`** (871, 886), an integer member at offset `o` of
the `statsblk` the static `stats` points at (the cell's literal pointer, the
G1 STAGING): the frame holds at the entry memory with the member written. -/
theorem reach_statsStore (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : Fr L m₀ A S M)
    (hu : L.units[A.unit]? = some TrackerTheorems.NautyCanonIO.nauty) (hK : ∀ b, K b → b < m₀.next)
    {sb bst : BlockId} (hs : SOK L A TrackerTheorems.NautyCanonIO.nauty m₀ "stats" sb)
    (hp : Spec.PtrAt m₀ sb 0 (.blk bst 0 .whole)) (hob : Spec.LiveAt m₀ bst 88 8) (hWr : Writable m₀ bst 88)
    (hbn : bst < m₀.next) (hKb : ¬ K bst) {i o : Nat}
    (hmo : (memberOf (L.comps A.unit) 39 i).map Member.offset = some o) {w : Nat} (hw : 0 < w) (hw8 : w ∣ 8)
    (hd : w ∣ o) (hle : o + w ≤ 88) {t : QualType} (ht : intTy t = true) {sg : Bool}
    (hacc : accessOf L.target (L.enums A.unit) t = some (.int w sg, w)) {rhs : Ast.Expr} {v : Int}
    (hr : pureVal ⟨L, A⟩ M rhs = some v) {l₁ l₂ l₃ l₄ : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hI : I (.stmt (.expr (.mk (.assign (statsF i t l₁ l₂ l₃ l₄) rhs) ty cat loc)) k A stk M, log))
    (h : ∀ M', Fr L (setMem m₀ bst o ((bytesOfInt w v).map AByte.int)) A S M' →
      (∀ b, K b → b < m₀.next) → I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign (statsF i t l₁ l₂ l₃ l₄) rhs) ty cat loc)) k A stk M, log) := by
  have hsz : compSize (L.comps A.unit) 39 = some 88 := by unfold Linked.comps; rw [hu]; rfl
  obtain ⟨mb, hmb, rfl⟩ : ∃ mb, memberOf (L.comps A.unit) 39 i = some mb ∧ mb.offset = o := by
    cases h' : memberOf (L.comps A.unit) 39 i with
    | none => rw [h'] at hmo; cases hmo
    | some mb => rw [h'] at hmo; exact ⟨mb, rfl, Option.some.inj hmo⟩
  have heM : M.blocks bst = m₀.blocks bst := blocks_lt hF hbn
  have hpe := PtrTests.pv_staticPtr (t' := ftB.ty0) (cat := .rvalue) (l := l₁) (l' := l₂) (f₁ := false) (f₂ := false)
    (rp := []) hF hu hs hp (t := ftB.ty0) rfl (by rw [hT]; rfl) (.inl rfl)
  have hobM : Spec.LiveAt M bst 88 8 := liveAt_of_blocks heM hob
  obtain ⟨blk, hb, h1, h2, h3, -⟩ := hobM
  have hadd : (addPtr M (.blk bst 0 .whole) 88).isSome := by simp [addPtr, hb, h1, h2]; omega
  have hl := locVal_memberDeref (t := t) (l := l₄) (dt := ftB.ty1) (l₀ := l₃) (sb := false) hpe hmb hsz
    (by omega) hadd
  simp only [Nat.zero_add] at hl
  have hvf : volFree ⟨L, A⟩ (statsF i t l₁ l₂ l₃ l₄) = true := by
    simp [volFree, namedObj, ptrObj, pendAcc, Linked.comps, hu]
  have hslot : SlotAt M bst mb.offset w w :=
    slotAt_of_live hw (VCG.LiveAt.mono (liveAt_of_blocks heM hob) (Nat.le_refl _) hw8)
      (fun blk hb => hWr blk (heM ▸ hb)) hle hd
  refine reach_vcg_assignLtS hIK hF (asgL_int hl hvf ht hacc hslot hr) hbn StoreOK.ints hKb hK hI
    (fun M' hF' hK' hI' => h M' hF' (fun b hb => by simpa using hK' b hb) hI')
end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- A link of a chain: an `int` static of the unit. -/
theorem linkV_sok (hT : L.target = Target.x86_64_linux) {s : String} {b : BlockId} {P : Ast.Program}
    (hu : L.units[A.unit]? = some P) (hs : SOK L A P m₀ s b) {v : Int} {l : SrcPos} :
    LinkV ⟨L, A⟩ (.mk (.var (.global s none)) ftB.ty2 .lvalue l) b (.int 4 true) 4 (.int v)
      ((bytesOfInt 4 v).map AByte.int) :=
  ⟨⟨_, _, _, rfl, hs.1⟩, volFree_global hu hs.2.1, by rw [hT]; rfl, encode_int 4 true v, by simp [bytesOfInt, Chunk.size],
    ⟨rfl, .inl ⟨.int, rfl, by decide⟩⟩⟩

/-- An `int` static's slot in the frame's memory. -/
theorem slot_sok (hF : Fr L m₀ A S M) {s : String} {b : BlockId} {P : Ast.Program} (hs : SOK L A P m₀ s b)
    {w : Int} (hi : IntAt m₀ b 0 w) : SlotAt M b 0 4 4 := by
  obtain ⟨blk, hb, -⟩ := hi.1
  obtain ⟨k1, k2, -⟩ := hs.2.2.2 blk hb
  have he := blocks_lt hF hs.2.2.1
  have hc' : cellVal M b 4 true 4 = some w :=
    cellVal_of_at (he.trans hb) k1 k2 (by have := (intAt_blocks he hi).2 0 (by simp); simpa using this)
  exact slotAt_of_cellAt (cellAt_of_cellVal hc')

/-- **`s₁ = s₂ = s₃ = e;`** (872, 880) for three distinct `int` statics and
an innermost operand of value `v`, an `int`: each static then holds `v`. -/
theorem reach_chain3 (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : Fr L m₀ A S M)
    {s₁ s₂ s₃ : String} {b₁ b₂ b₃ : BlockId} {P : Ast.Program} (hu : L.units[A.unit]? = some P)
    (hs₁ : SOK L A P m₀ s₁ b₁) (hs₂ : SOK L A P m₀ s₂ b₂) (hs₃ : SOK L A P m₀ s₃ b₃)
    (h₁₂ : b₁ ≠ b₂) (h₁₃ : b₁ ≠ b₃) (h₂₃ : b₂ ≠ b₃) {w₁ w₂ w₃ : Int}
    (hi₁ : IntAt m₀ b₁ 0 w₁) (hi₂ : IntAt m₀ b₂ 0 w₂) (hi₃ : IntAt m₀ b₃ 0 w₃)
    (hK₁ : ¬ K b₁) (hK₂ : ¬ K b₂) (hK₃ : ¬ K b₃) (hK : ∀ b, K b → b < m₀.next)
    {e : Ast.Expr} {v : Int} (hv : pureVal ⟨L, A⟩ M e = some v) (hv1 : -2 ^ 31 ≤ v) (hv2 : v < 2 ^ 31)
    {l₁ l₂ l₃ l₄ l₅ l₆ : SrcPos}
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.global s₁ none)) ftB.ty2 .lvalue l₁)
      (.mk (.assign (.mk (.var (.global s₂ none)) ftB.ty2 .lvalue l₂)
        (.mk (.assign (.mk (.var (.global s₃ none)) ftB.ty2 .lvalue l₃) e) ftB.ty2 .rvalue l₄)) ftB.ty2 .rvalue l₅))
        ftB.ty2 .rvalue l₆)) k A stk M, log))
    (h : ∀ m₁ M', Fr L m₁ A S M' → (∀ b, K b → b < m₁.next) → m₁.next = m₀.next →
      IntAt m₁ b₁ 0 v → IntAt m₁ b₂ 0 v → IntAt m₁ b₃ 0 v → AttrsFrame m₀ m₁ → SFrame m₀ m₁ [b₁, b₂, b₃] →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign (.mk (.var (.global s₁ none)) ftB.ty2 .lvalue l₁)
      (.mk (.assign (.mk (.var (.global s₂ none)) ftB.ty2 .lvalue l₂)
        (.mk (.assign (.mk (.var (.global s₃ none)) ftB.ty2 .lvalue l₃) e) ftB.ty2 .rvalue l₄)) ftB.ty2 .rvalue l₅))
        ftB.ty2 .rvalue l₆)) k A stk M, log) := by
  have ha : AsgChain ⟨L, A⟩ M (.int 4 true) (.int v) ((bytesOfInt 4 v).map AByte.int)
      (.mk (.assign (.mk (.var (.global s₁ none)) ftB.ty2 .lvalue l₁)
        (.mk (.assign (.mk (.var (.global s₂ none)) ftB.ty2 .lvalue l₂)
          (.mk (.assign (.mk (.var (.global s₃ none)) ftB.ty2 .lvalue l₃) e) ftB.ty2 .rvalue l₄)) ftB.ty2 .rvalue l₅))
          ftB.ty2 .rvalue l₆) [b₁, b₂, b₃] :=
    .link (linkV_sok hT hu hs₁) (by simp [h₁₂, h₁₃]) (slot_sok hF hs₁ hi₁)
      (.link (linkV_sok hT hu hs₂) (by simp [h₂₃]) (slot_sok hF hs₂ hi₂)
        (.link (linkV_sok hT hu hs₃) (by simp) (slot_sok hF hs₃ hi₃) (.pureInt (good_of_pureVal hv) hv)))
  refine reach_vcg_assignChain hIK hF ha ?_ (fun _ _ => StoreOK.ints) ?_ hK hI ?_
  · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact hs₁.2.2.1
    · exact hs₂.2.2.1
    · exact hs₃.2.2.1
  · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact hK₁
    · exact hK₂
    · exact hK₃
  intro M' hF' hK' hI'
  have e3 : ∀ x, x ≠ b₃ → (setMem m₀ b₃ 0 ((bytesOfInt 4 v).map AByte.int)).blocks x = m₀.blocks x :=
    fun x hx => setMem_blocks_ne hx
  have i3 := intAt_setMem_self hi₃ hv1 hv2
  have i2 := intAt_setMem_self (intAt_blocks (e3 _ h₂₃) hi₂) hv1 hv2
  have i1 := intAt_setMem_self (m := setMem (setMem m₀ b₃ 0 ((bytesOfInt 4 v).map AByte.int)) b₂ 0
    ((bytesOfInt 4 v).map AByte.int)) (intAt_blocks ((setMem_blocks_ne h₁₂).trans (e3 _ h₁₃)) hi₁) hv1 hv2
  refine h _ M' hF' hK' (by simp) ?_ ?_ ?_ ?_ ?_ hI'
  · simpa using i1
  · simpa using intAt_blocks (setMem_blocks_ne h₁₂.symm) i2
  · simpa using intAt_blocks ((setMem_blocks_ne h₁₃.symm).trans (setMem_blocks_ne h₂₃.symm)) i3
  · simp only [setMems_cons, setMems_nil]
    exact AttrsFrame.trans (AttrsFrame.trans (attrsFrame_setMem _ _ _ _) (attrsFrame_setMem _ _ _ _))
      (attrsFrame_setMem _ _ _ _)
  · simp only [setMems_cons, setMems_nil]
    refine ((SFrame.setMem _ _ _ _).trans (SFrame.setMem _ _ _ _) (Z := [b₂, b₃]) ?_).trans (SFrame.setMem _ _ _ _) ?_
    · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; rcases hb with h | h <;> simp [h]
    · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      rcases hb with (h | h) | h <;> simp [h]
end

/-- The copy `dst[i] = lab[i]` of 876 and 883 (`dst` the static `s`). -/
noncomputable def cpBody (s : String) (p : Nat → SrcPos) : Stmt :=
  .expr (.mk (.assign
    (.mk (.deref (.mk (.ptrAdd
        (.mk (.conv .lvalue (.mk (.var (.global s)) ftB.ty5 .lvalue (p 47)) false false []) ftB.ty5 .rvalue (p 48))
        (.mk (.conv .lvalue (.mk (.var (.local "i")) ftB.ty2 .lvalue (p 49)) false false []) ftB.ty2 .rvalue (p 50))
        4 false) ftB.ty5 .rvalue (p 51)) true) ftB.ty2 .lvalue (p 52))
    (.mk (.conv .lvalue
      (.mk (.deref (.mk (.ptrAdd
          (.mk (.conv .lvalue (.mk (.var (.local "lab")) ftB.ty5 .lvalue (p 53)) false false []) ftB.ty5 .rvalue (p 54))
          (.mk (.conv .lvalue (.mk (.var (.local "i")) ftB.ty2 .lvalue (p 55)) false false []) ftB.ty2 .rvalue (p 56))
          4 false) ftB.ty5 .rvalue (p 57)) true) ftB.ty2 .lvalue (p 58))
      false false []) ftB.ty2 .rvalue (p 59))) ftB.ty2 .rvalue (p 60))

/-- The test `i < n` of 876 and 883. -/
noncomputable def cpCond (p : Nat → SrcPos) : Ast.Expr :=
  .mk (.cmp .lt (.signed 32)
    (.mk (.conv .lvalue (.mk (.var (.local "i")) ftB.ty2 .lvalue (p 40)) false false []) ftB.ty2 .rvalue (p 41))
    (.mk (.conv .lvalue (.mk (.var (.global "n")) ftB.ty2 .lvalue (p 42)) false false []) ftB.ty2 .rvalue (p 43))
    false) ftB.ty2 .rvalue (p 44)

/-- The step `++i` of 876, 883 and 884 (positions from 45). -/
noncomputable def cpStep (p : Nat → SrcPos) : Ast.Expr :=
  .mk (.incDec true true (.mk (.var (.local "i")) ftB.ty2 .lvalue (p 45)) (.signed 32) ftB.ty2 false) ftB.ty2 .rvalue (p 46)

/-- The loop of 876 and 883. -/
noncomputable def cpLoop (s : String) (p : Nat → SrcPos) : Stmt :=
  .for (some (cpCond p)) (some (cpStep p)) (cpBody s p) .expr

theorem L876_3_eq (p : Nat → SrcPos) : ftB.L876_3 p = cpLoop "firstlab" p := rfl
theorem L883_3_eq (p : Nat → SrcPos) : ftB.L883_3 p = cpLoop "canonlab" (fun j => p (j + 40)) := rfl

/-- A block's room is kept by byte writes and observations. -/
theorem liveAt_sframe {m M : Mem} {X : List BlockId} (hS : SFrame m M X) {b : BlockId} {sz al : Nat}
    (h : Spec.LiveAt m b sz al) : Spec.LiveAt M b sz al := by
  obtain ⟨blk, hb, h1, h2, h3, h4⟩ := h
  have e := hS.shape b
  rw [hb] at e
  cases hM : M.blocks b with
  | none => rw [hM] at e; cases e
  | some blk' =>
    rw [hM] at e
    simp only [Option.map_some, Option.some.injEq, eraseC] at e
    refine ⟨blk', hM, ?_, ?_, ?_, ?_⟩ <;> cases blk <;> cases blk' <;> simp only [Block.mk.injEq] at e <;>
      simp_all [Block.isObject, Spec.BlkAligned]

/-- A heap block (`DynAt`'s last conjunct) stays one across a frame that keeps blocks' shapes. -/
theorem envHeap_sframe {m M : Mem} {X : List BlockId} (hS : SFrame m M X) {b : BlockId}
    (h : ∃ blk, m.blocks b = some blk ∧ Spec.EnvHeapBlk blk) : ∃ blk, M.blocks b = some blk ∧ Spec.EnvHeapBlk blk := by
  obtain ⟨blk, hb, h1, h2, h3⟩ := h
  have e := hS.shape b
  rw [hb] at e
  cases hM : M.blocks b with
  | none => rw [hM] at e; cases e
  | some blk' =>
    rw [hM] at e
    simp only [Option.map_some, Option.some.injEq, eraseC] at e
    refine ⟨blk', rfl, ?_, ?_, ?_⟩ <;> cases blk <;> cases blk' <;> simp only [Block.mk.injEq] at e <;> simp_all

/-- Writability is kept by every change that keeps blocks' kinds and types. -/
theorem writable_attrs {m M : Mem} (hA : AttrsFrame m M) {b : BlockId} {sz : Nat} (h : Writable m b sz) :
    Writable M b sz := fun blk' hb => by
  obtain ⟨blk, h1, -, h3, h4⟩ := hA b blk' hb
  have := h blk h1
  simp only [blockConstFree, blockVolFree] at this ⊢
  rw [h3, h4]; exact this

/-- A value read from a cell is its own wrap. -/
theorem wrap_cellVal {m : Mem} {b : BlockId} {off n : Nat} {sg : Bool} {al : Nat} {v : Int}
    (h : cellValAt m b off n sg al = some v) : wrapInt sg n v = v := by
  obtain ⟨blk, ints, -, -, hi, rfl⟩ := cellValAt_some h
  have hl : ints.length = n := by rw [intsOf_length hi]; simp [Mem.getBytes]
  rw [← hl, ← intOfBytes_bytesOfInt, TrackerTheorems.Digits.bytesOfInt_intOfBytes]

/-- **One more cell**: the cells `cs` from 0, then a store of `v` at the next
cell, in a block with room for it. -/
theorem cellsAt_snoc {m : Mem} {b : BlockId} {w : Nat} {sg : Bool} {cs : List Int} {v : Int}
    (h : Spec.CellsAt m b 0 w sg cs) (hsl : SlotAt m b (w * cs.length) w w) (hwv : wrapInt sg w v = v)
    (hroom : Spec.LiveAt m b (w * (cs.length + 1)) w) :
    Spec.CellsAt (setMem m b (w * cs.length) ((bytesOfInt w v).map AByte.int)) b 0 w sg (cs ++ [v]) := by
  have hl : ((bytesOfInt w v).map AByte.int).length = w := by simp [bytesOfInt]
  have hL' := VCG.LiveAt.setMem (b := b) (off := w * cs.length) (v := (bytesOfInt w v).map AByte.int) hroom
  have hL'' : Spec.LiveAt (setMem m b (w * cs.length) ((bytesOfInt w v).map AByte.int)) b (w * (cs.length + 1)) w :=
    hL'
  refine ⟨by simpa using hL'', fun i hi => ?_⟩
  rw [List.length_append, List.length_singleton] at hi
  by_cases hic : i < cs.length
  · rw [List.getElem_append_left hic, Nat.zero_add]
    have hle : w * i + w ≤ w * cs.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hic
    rw [cellValAt_setMem_disjoint (by rw [hl]; omega)]
    simpa using h.2 i hic
  · have hi' : i = cs.length := by omega
    subst hi'
    rw [List.getElem_append_right (Nat.le_refl _), Nat.zero_add]
    simp only [Nat.sub_self, List.getElem_singleton]
    rw [cellValAt_setMem_self hsl.readAt v, hwv]

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {stk : List Frame}

/-- **The copy loop's invariant** at pass `j`: the frame's entry memory `m₂`
is `m₁` but for `bd`'s bytes, whose first `j` cells are `cs`'s. -/
def CpInv (L : Linked) (K : BlockId → Prop) (m₁ : Mem) (A : Act) (b c bl bd : BlockId) (level n w : Nat)
    (cs : List Int) (j : Nat) (A' : Act) (M : Mem) : Prop :=
  A' = A ∧ j ≤ n ∧ ∃ m₂, Fr L m₂ A (iS c (.int j) :: fS b bl level) M ∧ (∀ b, K b → b < m₂.next) ∧
    m₂.next = m₁.next ∧ SFrame m₁ m₂ [bd] ∧ AttrsFrame m₁ m₂ ∧ Spec.CellsAt m₂ bd 0 w true (cs.take j)

set_option maxHeartbeats 4000000 in
/-- **876 and 883**, `for (i = 0; i < n; ++i) dst[i] = lab[i];` from pass
`j`, `dst` the static pointer `s` holding the literal `.blk bd 0 .whole`
(G1 STAGING) and `lab` the literal parameter: at its exit `bd`'s first `n`
cells are `lab`'s. -/
theorem cpLoopR (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) (p : Nat → SrcPos) {s : String}
    {m₁ : Mem} {A : Act} {b c bl bd sb bn : BlockId} {level n : Nat} {cs : List Int} {kl : Cont}
    (hu : L.units[A.unit]? = some TrackerTheorems.NautyCanonIO.nauty)
    (hsn : SOK L A TrackerTheorems.NautyCanonIO.nauty m₁ "n" bn) (hnv : IntAt m₁ bn 0 n) (hbn : bn ≠ bd)
    (hss : SOK L A TrackerTheorems.NautyCanonIO.nauty m₁ s sb) (hp : Spec.PtrAt m₁ sb 0 (.blk bd 0 .whole))
    (hsbd : sb ≠ bd) (hbd : bd < m₁.next) (hKb : ¬ K bd) (hL : Spec.LiveAt m₁ bd (4 * n) 4)
    (hWr : Writable m₁ bd (4 * n)) (hlab : Spec.CellsAt m₁ bl 0 4 true cs) (hbl : bl ≠ bd) (hblt : bl < m₁.next)
    (hcs : cs.length = n) (hn31 : n < 2 ^ 31)
    (hk : ∀ m₂ M, Fr L m₂ A (iS c (.int n) :: fS b bl level) M → (∀ b, K b → b < m₂.next) → m₂.next = m₁.next →
      SFrame m₁ m₂ [bd] → AttrsFrame m₁ m₂ → Spec.CellsAt m₂ bd 0 4 true cs → I (.stmt .null kl A stk M, log) →
      Reach (openLTS L E) I W Q (.stmt .null kl A stk M, log))
    (j : Nat) (M : Mem) (hInv : CpInv L K m₁ A b c bl bd level n 4 cs j A M)
    (hI : I (.stmt (cpLoop s p) kl A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (cpLoop s p) kl A stk M, log) := by
  refine reach_vcg_loop (CpInv L K m₁ A b c bl bd level n 4 cs) (fun j => n - j) ?_ j A M hInv hI
  rintro j A' M' ⟨hA', hjn, m₂, hF₂, hK₂, hn₂, hS₂, hA₂, hC₂⟩ hI₂ ih
  subst A'
  have hlo := lo2 hT A
  have hsn₂ : SOK L A _ m₂ "n" bn := hsn.of hA₂ hn₂
  have hnv₂ : IntAt m₂ bn 0 n := intAt_blocks (hS₂.blocks bn (by simpa using hbn)) hnv
  have hb₂ : bd < m₂.next := hn₂ ▸ hbd
  unfold cpLoop at hI₂ ⊢
  refine reach_vcg_forC hIK hF₂ (cv_cmpStatic hT hF₂ hu hsn₂ hnv₂ look_i rfl rfl rfl hlo .lt) hK₂ hI₂ ?_ ?_
  · -- a pass: `j < n`
    intro cs₁ M₃ hF₃ hK₃ hx hI₃
    have hj : j < n := by
      by_cases h : (j : Int) < n
      · omega
      · simp [cmpNum, h] at hx
    have hjl : j < cs.length := by omega
    have e₃ : ∀ x, x ≠ bd → (addCons m₂ cs₁).blocks x = m₁.blocks x := fun x hx => hS₂.blocks x (by simpa using hx)
    have hA₃ : AttrsFrame m₁ (addCons m₂ cs₁) := AttrsFrame.trans hA₂ (attrsFrame_addCons m₂ cs₁)
    have hss₃ : SOK L A _ (addCons m₂ cs₁) s sb := hss.of hA₃ hn₂
    have hp₃ : Spec.PtrAt (addCons m₂ cs₁) sb 0 (.blk bd 0 .whole) := by
      unfold Spec.PtrAt at hp ⊢; rw [ptrCellAt_of_blocks (e₃ sb hsbd)]; exact hp
    have hpe := PtrTests.pv_staticPtr (t' := ftB.ty5) (cat := .rvalue) (l := p 47) (l' := p 48) (f₁ := false)
      (f₂ := false) (rp := []) hF₃ hu hss₃ hp₃ (t := ftB.ty5) rfl (by rw [hT]; rfl) (.inl rfl)
    have hlabM : Spec.CellsAt M₃ bl 0 4 true cs :=
      cellsAt_of_blocks ((blocks_lt hF₃ (hn₂ ▸ hblt)).trans (e₃ bl hbl)) hlab
    have hrv := pv_ptrIdx (sb := true) (pt := ftB.ty5) (cat := .rvalue) (l := p 57) (l' := p 58) (l'' := p 59)
      (f₁ := false) (f₂ := false) (rp := []) (ty := ftB.ty2) (cat' := .rvalue) (t := ftB.ty2)
      (hF₃.ptrVal (l₁ := p 53) (l₂ := p 54) (f₁ := false) (f₂ := false) (rp := []) (c := .rvalue) (t' := ftB.ty5)
        look_lab rfl rfl (lo5 hT A)) (Recover.intsAt_of_cellsAt hlabM (Nat.lt_of_lt_of_le
        (hn₂ ▸ hblt) hF₃.base.chain.next_le))
      (hF₃.pureVal (l₁ := p 55) (l₂ := p 56) (f₁ := false) (f₂ := false) (rp := []) (c := .rvalue) (t' := ftB.ty2)
        look_i rfl rfl hlo) hjl rfl (by rfl) (by rw [hT]; rfl)
    have hL₃ : Spec.LiveAt (addCons m₂ cs₁) bd (4 * n) 4 := liveAt_sframe (hS₂.trans (SFrame.addCons m₂ cs₁)
      (Z := [bd]) (by simp)) hL
    have hWr₃ : Writable (addCons m₂ cs₁) bd (4 * n) := writable_attrs hA₃ hWr
    have hb₃ : bd < (addCons m₂ cs₁).next := hb₂
    have hC₃ : Spec.CellsAt (addCons m₂ cs₁) bd 0 4 true (cs.take j) := cellsAt_of_blocks rfl hC₂
    have htl : (cs.take j).length = j := by rw [List.length_take]; omega
    have hgj : cs[j]! = cs[j] := getElem!_pos cs j hjl
    have hwv : wrapInt true 4 cs[j]! = cs[j]! := by
      rw [hgj]; exact wrap_cellVal (by simpa using hlab.2 j hjl)
    unfold cpBody at hI₃ ⊢
    refine reach_idxStore hIK hF₃ hpe hb₃ hKb hK₃ (by decide) hL₃ hWr₃ (j := j) (by omega)
      (hF₃.pureVal (l₁ := p 49) (l₂ := p 50) (f₁ := false) (f₂ := false) (rp := []) (c := .rvalue) (t' := ftB.ty2)
        look_i rfl rfl hlo) hrv rfl (by rw [hT]; rfl) (by rfl) hI₃ ?_
    intro M₄ hF₄ hK₄ hI₄
    have hroom : Spec.LiveAt (addCons m₂ cs₁) bd (4 * ((cs.take j).length + 1)) 4 := by
      have := VCG.LiveAt.mono (sz' := 4 * ((cs.take j).length + 1)) (al' := 4) hL₃ (by rw [htl]; omega)
        (Nat.dvd_refl 4)
      exact this
    have hsl : SlotAt (addCons m₂ cs₁) bd (4 * (cs.take j).length) 4 4 :=
      slotAt_of_live (by decide) hL₃ hWr₃ (by rw [htl]; omega) (Nat.dvd_mul_right 4 _)
    have hC₄ := cellsAt_snoc hC₃ hsl hwv hroom
    rw [htl] at hC₄
    have htake : cs.take j ++ [cs[j]!] = cs.take (j + 1) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hjl, hgj]; rfl
    rw [htake] at hC₄
    refine Cheap.reach_vcg_nullForInc (pre := true) (inc := true) hIK hF₄ look_i rfl rfl hlo (kl := .int) rfl
      (kc := .int) rfl (sg' := true) (w := 32) rfl
      (cv_int hT (by omega) (by omega)) (intArith_add_signed ⟨by simp; omega, by simp; omega⟩)
      (cv_int hT (by omega) (by omega)) (v' := ((j + 1 : Nat) : Int))
      (by rw [wrapInt_signed (by simp; omega) (by simp; omega) (by decide)]; push_cast; rfl)
      (fun b hb => by simpa using hK₄ b hb) hI₄ ?_
    intro M₅ hF₅ hI₅
    refine ih (j + 1) A M₅ ⟨rfl, by omega, setMem (addCons m₂ cs₁) bd (4 * j) ((bytesOfInt 4 cs[j]!).map AByte.int),
      by simpa [upd, updL] using hF₅, fun b hb => by simpa using hK₄ b hb, by rw [setMem_next]; exact hn₂,
      ((hS₂.trans (SFrame.addCons m₂ cs₁) (Z := [bd]) (by simp)).trans (SFrame.setMem _ _ _ _) (Z := [bd]) (by simp)),
      AttrsFrame.trans hA₃ (attrsFrame_setMem _ _ _ _), hC₄⟩ (by omega) hI₅
  · -- the exit: `j = n`
    intro cs₁ M₃ hF₃ hK₃ hx hI₃
    have hj : j = n := by
      by_cases h : (j : Int) < n
      · simp [cmpNum, h] at hx
      · omega
    subst hj
    have hC₃ := cellsAt_of_blocks (M := addCons m₂ cs₁) rfl hC₂
    rw [← hcs, List.take_length] at hC₃
    exact hk _ M₃ hF₃ hK₃ hn₂ (hS₂.trans (SFrame.addCons m₂ cs₁) (Z := [bd]) (by simp))
      (AttrsFrame.trans hA₂ (attrsFrame_addCons m₂ cs₁)) hC₃ hI₃
end

/-- The copy `canoncode[i] = firstcode[i]` of 884. -/
noncomputable def cdBody (p : Nat → SrcPos) : Stmt :=
  .expr (.mk (.assign
    (.mk (.deref (.mk (.ptrAdd
        (.mk (.conv .lvalue (.mk (.var (.global "canoncode")) ftB.ty3 .lvalue (p 111)) false false []) ftB.ty3 .rvalue (p 112))
        (.mk (.conv .lvalue (.mk (.var (.local "i")) ftB.ty2 .lvalue (p 113)) false false []) ftB.ty2 .rvalue (p 114))
        2 false) ftB.ty3 .rvalue (p 115)) true) ftB.ty4 .lvalue (p 116))
    (.mk (.conv .lvalue
      (.mk (.deref (.mk (.ptrAdd
          (.mk (.conv .lvalue (.mk (.var (.global "firstcode")) ftB.ty3 .lvalue (p 117)) false false []) ftB.ty3 .rvalue (p 118))
          (.mk (.conv .lvalue (.mk (.var (.local "i")) ftB.ty2 .lvalue (p 119)) false false []) ftB.ty2 .rvalue (p 120))
          2 false) ftB.ty3 .rvalue (p 121)) true) ftB.ty4 .lvalue (p 122))
      false false []) ftB.ty4 .rvalue (p 123))) ftB.ty4 .rvalue (p 124))

/-- The test `i <= level` of 884. -/
noncomputable def cdCond (p : Nat → SrcPos) : Ast.Expr :=
  .mk (.cmp .le (.signed 32)
    (.mk (.conv .lvalue (.mk (.var (.local "i")) ftB.ty2 .lvalue (p 104)) false false []) ftB.ty2 .rvalue (p 105))
    (.mk (.conv .lvalue (.mk (.var (.local "level")) ftB.ty2 .lvalue (p 106)) false false []) ftB.ty2 .rvalue (p 107))
    false) ftB.ty2 .rvalue (p 108)

/-- The loop of 884. -/
noncomputable def cdLoop (p : Nat → SrcPos) : Stmt :=
  .for (some (cdCond p)) (some (cpStep (fun j => p (j + 64)))) (cdBody p) .expr

theorem L884_3_eq (p : Nat → SrcPos) : ftB.L884_3 p = cdLoop p := rfl

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {stk : List Frame}

set_option maxHeartbeats 4000000 in
/-- **884**, `for (i = 0; i <= level; ++i) canoncode[i] = firstcode[i];` from
pass `j`, both static pointers holding literal pointers (G1 STAGING), the
first `level + 1` `short` cells of `firstcode` being `cs` (cell 0 by the G3
STAGING): at its exit `canoncode`'s first `level + 1` cells are `cs`. -/
theorem cdLoopR (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) (p : Nat → SrcPos)
    {m₁ : Mem} {A : Act} {b c bl bd bf sb sf : BlockId} {level : Nat} {cs : List Int} {kl : Cont}
    (hu : L.units[A.unit]? = some TrackerTheorems.NautyCanonIO.nauty)
    (hss : SOK L A TrackerTheorems.NautyCanonIO.nauty m₁ "canoncode" sb) (hp : Spec.PtrAt m₁ sb 0 (.blk bd 0 .whole))
    (hsbd : sb ≠ bd)
    (hsf : SOK L A TrackerTheorems.NautyCanonIO.nauty m₁ "firstcode" sf) (hpf : Spec.PtrAt m₁ sf 0 (.blk bf 0 .whole))
    (hsfd : sf ≠ bd)
    (hbd : bd < m₁.next) (hKb : ¬ K bd) (hL : Spec.LiveAt m₁ bd (2 * (level + 1)) 2)
    (hWr : Writable m₁ bd (2 * (level + 1))) (hfc : Spec.CellsAt m₁ bf 0 2 true cs) (hbf : bf ≠ bd)
    (hbft : bf < m₁.next) (hcs : cs.length = level + 1) (hl31 : level + 1 < 2 ^ 31)
    (hk : ∀ m₂ M, Fr L m₂ A (iS c (.int (level + 1)) :: fS b bl level) M → (∀ b, K b → b < m₂.next) →
      m₂.next = m₁.next → SFrame m₁ m₂ [bd] → AttrsFrame m₁ m₂ → Spec.CellsAt m₂ bd 0 2 true cs →
      I (.stmt .null kl A stk M, log) → Reach (openLTS L E) I W Q (.stmt .null kl A stk M, log))
    (j : Nat) (M : Mem) (hInv : CpInv L K m₁ A b c bl bd level (level + 1) 2 cs j A M)
    (hI : I (.stmt (cdLoop p) kl A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (cdLoop p) kl A stk M, log) := by
  refine reach_vcg_loop (CpInv L K m₁ A b c bl bd level (level + 1) 2 cs) (fun j => level + 1 - j) ?_ j A M hInv hI
  rintro j A' M' ⟨hA', hjn, m₂, hF₂, hK₂, hn₂, hS₂, hA₂, hC₂⟩ hI₂ ih
  subst A'
  have hlo := lo2 hT A
  have hb₂ : bd < m₂.next := hn₂ ▸ hbd
  unfold cdLoop at hI₂ ⊢
  have hcv : condVal ⟨L, A⟩ M' (cdCond p) = some (if cmpNum .le (j : Int) (level : Int) then 1 else 0) :=
    condVal_of_pureVal (Recover.pv_cmpInt (hF₂.pureVal look_i rfl rfl hlo) (hF₂.pureVal look_level rfl rfl hlo)
      rfl rfl _)
  refine reach_vcg_forC hIK hF₂ hcv hK₂ hI₂ ?_ ?_
  · -- a pass: `j ≤ level`
    intro cs₁ M₃ hF₃ hK₃ hx hI₃
    have hj : j ≤ level := by
      by_cases h : (j : Int) ≤ level
      · omega
      · simp [cmpNum, h] at hx
    have hjl : j < cs.length := by omega
    have e₃ : ∀ x, x ≠ bd → (addCons m₂ cs₁).blocks x = m₁.blocks x := fun x hx => hS₂.blocks x (by simpa using hx)
    have hA₃ : AttrsFrame m₁ (addCons m₂ cs₁) := AttrsFrame.trans hA₂ (attrsFrame_addCons m₂ cs₁)
    have hss₃ : SOK L A _ (addCons m₂ cs₁) "canoncode" sb := hss.of hA₃ hn₂
    have hp₃ : Spec.PtrAt (addCons m₂ cs₁) sb 0 (.blk bd 0 .whole) := by
      unfold Spec.PtrAt at hp ⊢; rw [ptrCellAt_of_blocks (e₃ sb hsbd)]; exact hp
    have hsf₃ : SOK L A _ (addCons m₂ cs₁) "firstcode" sf := hsf.of hA₃ hn₂
    have hpf₃ : Spec.PtrAt (addCons m₂ cs₁) sf 0 (.blk bf 0 .whole) := by
      unfold Spec.PtrAt at hpf ⊢; rw [ptrCellAt_of_blocks (e₃ sf hsfd)]; exact hpf
    have hpe := PtrTests.pv_staticPtr (t' := ftB.ty3) (cat := .rvalue) (l := p 111) (l' := p 112) (f₁ := false)
      (f₂ := false) (rp := []) hF₃ hu hss₃ hp₃ (t := ftB.ty3) rfl (by rw [hT]; rfl) (.inl rfl)
    have hpf' := PtrTests.pv_staticPtr (t' := ftB.ty3) (cat := .rvalue) (l := p 117) (l' := p 118) (f₁ := false)
      (f₂ := false) (rp := []) hF₃ hu hsf₃ hpf₃ (t := ftB.ty3) rfl (by rw [hT]; rfl) (.inl rfl)
    have hfcM : Spec.CellsAt M₃ bf 0 2 true cs :=
      cellsAt_of_blocks ((blocks_lt hF₃ (hn₂ ▸ hbft)).trans (e₃ bf hbf)) hfc
    have hrv := pv_ptrIdx (sb := true) (pt := ftB.ty3) (cat := .rvalue) (l := p 121) (l' := p 122) (l'' := p 123)
      (f₁ := false) (f₂ := false) (rp := []) (ty := ftB.ty4) (cat' := .rvalue) (t := ftB.ty4) hpf'
      (CellsAt.intsAt hfcM (Nat.lt_of_lt_of_le (hn₂ ▸ hbft) hF₃.base.chain.next_le))
      (hF₃.pureVal (l₁ := p 119) (l₂ := p 120) (f₁ := false) (f₂ := false) (rp := []) (c := .rvalue) (t' := ftB.ty2)
        look_i rfl rfl hlo) hjl rfl (by rfl) (by rw [hT]; rfl)
    have hL₃ : Spec.LiveAt (addCons m₂ cs₁) bd (2 * (level + 1)) 2 := liveAt_sframe (hS₂.trans (SFrame.addCons m₂ cs₁)
      (Z := [bd]) (by simp)) hL
    have hWr₃ : Writable (addCons m₂ cs₁) bd (2 * (level + 1)) := writable_attrs hA₃ hWr
    have hb₃ : bd < (addCons m₂ cs₁).next := hb₂
    have hC₃ : Spec.CellsAt (addCons m₂ cs₁) bd 0 2 true (cs.take j) := cellsAt_of_blocks rfl hC₂
    have htl : (cs.take j).length = j := by rw [List.length_take]; omega
    have hgj : cs.getD j 0 = cs[j] := by simp [List.getD, List.getElem?_eq_getElem hjl]
    have hwv : wrapInt true 2 (cs.getD j 0) = cs.getD j 0 := by
      rw [hgj]; exact wrap_cellVal (by simpa using hfc.2 j hjl)
    unfold cdBody at hI₃ ⊢
    refine reach_idxStore hIK hF₃ hpe hb₃ hKb hK₃ (by decide) hL₃ hWr₃ (j := j) (by omega)
      (hF₃.pureVal (l₁ := p 113) (l₂ := p 114) (f₁ := false) (f₂ := false) (rp := []) (c := .rvalue) (t' := ftB.ty2)
        look_i rfl rfl hlo) hrv rfl (by rw [hT]; rfl) (by rfl) hI₃ ?_
    intro M₄ hF₄ hK₄ hI₄
    have hroom : Spec.LiveAt (addCons m₂ cs₁) bd (2 * ((cs.take j).length + 1)) 2 := by
      have := VCG.LiveAt.mono (sz' := 2 * ((cs.take j).length + 1)) (al' := 2) hL₃ (by rw [htl]; omega)
        (Nat.dvd_refl 2)
      exact this
    have hsl : SlotAt (addCons m₂ cs₁) bd (2 * (cs.take j).length) 2 2 :=
      slotAt_of_live (by decide) hL₃ hWr₃ (by rw [htl]; omega) (Nat.dvd_mul_right 2 _)
    have hC₄ := cellsAt_snoc hC₃ hsl hwv hroom
    rw [htl] at hC₄
    have htake : cs.take j ++ [cs.getD j 0] = cs.take (j + 1) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hjl, hgj]; rfl
    rw [htake] at hC₄
    refine Cheap.reach_vcg_nullForInc (pre := true) (inc := true) hIK hF₄ look_i rfl rfl hlo (kl := .int) rfl
      (kc := .int) rfl (sg' := true) (w := 32) rfl
      (cv_int hT (by omega) (by omega)) (intArith_add_signed ⟨by simp; omega, by simp; omega⟩)
      (cv_int hT (by omega) (by omega)) (v' := ((j + 1 : Nat) : Int))
      (by rw [wrapInt_signed (by simp; omega) (by simp; omega) (by decide)]; push_cast; rfl)
      (fun b hb => by simpa using hK₄ b hb) hI₄ ?_
    intro M₅ hF₅ hI₅
    refine ih (j + 1) A M₅ ⟨rfl, by omega, setMem (addCons m₂ cs₁) bd (2 * j) ((bytesOfInt 2 (cs.getD j 0)).map AByte.int),
      by simpa [upd, updL] using hF₅, fun b hb => by simpa using hK₄ b hb, by rw [setMem_next]; exact hn₂,
      ((hS₂.trans (SFrame.addCons m₂ cs₁) (Z := [bd]) (by simp)).trans (SFrame.setMem _ _ _ _) (Z := [bd]) (by simp)),
      AttrsFrame.trans hA₃ (attrsFrame_setMem _ _ _ _), hC₄⟩ (by omega) hI₅
  · -- the exit: `j = level + 1`
    intro cs₁ M₃ hF₃ hK₃ hx hI₃
    have hj : j = level + 1 := by
      by_cases h : (j : Int) ≤ level
      · simp [cmpNum, h] at hx
      · omega
    subst hj
    have hC₃ := cellsAt_of_blocks (M := addCons m₂ cs₁) rfl hC₂
    rw [← hcs, List.take_length] at hC₃
    exact hk _ M₃ hF₃ hK₃ hn₂ (hS₂.trans (SFrame.addCons m₂ cs₁) (Z := [bd]) (by simp))
      (AttrsFrame.trans hA₂ (attrsFrame_addCons m₂ cs₁)) hC₃ hI₃
end

/-! ### `firstterminal`'s frame -/

/-- The statics `firstterminal` writes. -/
def ftNames : List String :=
  ["gca_first", "allsamelevel", "eqlev_first", "canonlevel", "eqlev_canon", "gca_canon", "comp_canon", "samerows"]

theorem ftNames_sub : ∀ s ∈ ftNames, s ∈ statics0 := by decide

/-- The blocks `firstterminal` writes. -/
def ftW {L : Linked} (S : NautyLink L) (H : Heap) : List BlockId :=
  [H.stats, H.firstcode, H.firsttc, H.firstlab, H.canonlab, H.canoncode] ++ ftNames.map (S.blk 0)

section
variable {L : Linked} {S : NautyLink L}

theorem heap_mem {H : Heap} {b : BlockId} (hb : b ∈ [H.g, H.lab, H.ptn, H.orbits, H.canong, H.stats, H.active,
    H.fixedpts, H.firstcode, H.canoncode, H.firsttc, H.firstlab, H.canonlab, H.workperm, H.work, H.dw]) :
    b ∈ H.g :: heapBlocks H := by
  rcases List.mem_cons.mp hb with h | h
  · exact h ▸ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)

theorem tcell_mem {H : Heap} {q : BlockId × BlockId} (hq : q ∈ H.tcells) :
    q.1 ∈ H.g :: heapBlocks H ∧ q.2 ∈ H.g :: heapBlocks H :=
  ⟨List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, by simp⟩)),
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, by simp⟩))⟩

/-- The heap's fixed blocks are distinct. -/
theorem heap_fixed_nodup {H : Heap} (hap : HeapApart S H) :
    [H.g, H.lab, H.ptn, H.orbits, H.canong, H.stats, H.active, H.fixedpts, H.firstcode, H.canoncode, H.firsttc,
      H.firstlab, H.canonlab, H.workperm, H.work, H.dw].Nodup :=
  hap.1.sublist ((List.sublist_append_left _ _).cons_cons _)

/-- No tcell block is a fixed heap block. -/
theorem heap_tcell_ne {H : Heap} (hap : HeapApart S H) {b : BlockId}
    (hb : b ∈ [H.lab, H.ptn, H.orbits, H.canong, H.stats, H.active, H.fixedpts, H.firstcode, H.canoncode,
      H.firsttc, H.firstlab, H.canonlab, H.workperm, H.work, H.dw]) {q : BlockId × BlockId} (hq : q ∈ H.tcells) :
    b ≠ q.1 ∧ b ≠ q.2 := by
  have h := (List.nodup_append.mp (List.nodup_cons.mp hap.1).2).2.2 b hb
  exact ⟨h _ (List.mem_flatMap.mpr ⟨q, hq, by simp⟩), h _ (List.mem_flatMap.mpr ⟨q, hq, by simp⟩)⟩

/-- The heap blocks `firstterminal` does not write are none of those it writes. -/
theorem heap_ne_ft {H : Heap} (hap : HeapApart S H) :
    (∀ b ∈ [H.g, H.lab, H.ptn, H.orbits, H.canong, H.active, H.fixedpts, H.workperm, H.work],
      b ∉ [H.stats, H.firstcode, H.firsttc, H.firstlab, H.canonlab, H.canoncode]) ∧
    ∀ q ∈ H.tcells, q.1 ∉ [H.stats, H.firstcode, H.firsttc, H.firstlab, H.canonlab, H.canoncode] ∧
      q.2 ∉ [H.stats, H.firstcode, H.firsttc, H.firstlab, H.canonlab, H.canoncode] := by
  refine ⟨fun b hb => ?_, fun q hq => ?_⟩
  · have h := heap_fixed_nodup hap
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro e; rcases e with e | e | e | e | e | e <;>
        (rw [e] at h; simp only [not_true_eq_false, false_and, and_false] at h))
  · constructor <;> intro e
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with e | e | e | e | e | e <;> exact (heap_tcell_ne hap (by simp) hq).1 e.symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with e | e | e | e | e | e <;> exact (heap_tcell_ne hap (by simp) hq).2 e.symm

/-- The six heap blocks `firstterminal` writes are distinct. -/
theorem heap_six_nodup {H : Heap} (hap : HeapApart S H) :
    [H.stats, H.firstcode, H.firsttc, H.firstlab, H.canonlab, H.canoncode].Nodup := by
  have h := heap_fixed_nodup hap
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    (intro e; rw [e] at h; simp only [not_true_eq_false, false_and, and_false] at h)

theorem static_notin_ft {H : Heap} (hap : HeapApart S H) {s : String} (hs : s ∈ statics0) (hn : s ∉ ftNames) :
    S.blk 0 s ∉ ftW S H := by
  intro h
  rcases List.mem_append.mp h with h | h
  · have hm := static_mem (S := S) hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h <;> rw [h] at hm <;> exact (hap.2.1 _ (heap_mem (by simp))).1 hm
  · obtain ⟨t, ht, he⟩ := List.mem_map.mp h
    exact static_ne hap (ftNames_sub t ht) hs (fun e => hn (e ▸ ht)) he

theorem heap_notin_ft {H : Heap} (hap : HeapApart S H) {b : BlockId} (hb : b ∈ H.g :: heapBlocks H)
    (hn : b ∉ [H.stats, H.firstcode, H.firsttc, H.firstlab, H.canonlab, H.canoncode]) : b ∉ ftW S H := by
  intro h
  rcases List.mem_append.mp h with h | h
  · exact hn h
  · obtain ⟨t, ht, he⟩ := List.mem_map.mp h
    exact (hap.2.1 b hb).1 (he ▸ static_mem (ftNames_sub t ht))

theorem const_notin_ft {H : Heap} (hap : HeapApart S H) {b : BlockId} (hb : b ∈ constBlocks S) : b ∉ ftW S H := by
  intro h
  rcases List.mem_append.mp h with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (hap.2.1 _ (heap_mem (by simp))).2 hb
  · obtain ⟨t, ht, he⟩ := List.mem_map.mp h
    exact hap.2.2.2 _ (he ▸ static_mem (ftNames_sub t ht)) hb
/-- The heap blocks `firstterminal` keeps are not in its frame. -/
theorem heap_kept_ft {H : Heap} (hap : HeapApart S H) {b : BlockId}
    (hb : b ∈ [H.g, H.lab, H.ptn, H.orbits, H.canong, H.active, H.fixedpts, H.workperm, H.work]) : b ∉ ftW S H := by
  refine heap_notin_ft hap (heap_mem ?_) ((heap_ne_ft hap).1 b hb)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem tcell_kept_ft {H : Heap} (hap : HeapApart S H) {q : BlockId × BlockId} (hq : q ∈ H.tcells) :
    q.1 ∉ ftW S H ∧ q.2 ∉ ftW S H :=
  ⟨heap_notin_ft hap (tcell_mem hq).1 ((heap_ne_ft hap).2 q hq).1,
    heap_notin_ft hap (tcell_mem hq).2 ((heap_ne_ft hap).2 q hq).2⟩

/-- An entry of `NautyState.dyns`: its statics are not `firstterminal`'s. -/
theorem dynTab_notin_ft {H : Heap} {e : (String × String × Nat) × BlockId} (he : e ∈ nautyDynTable.zip (dynArrs H)) :
    e.1.1 ∉ ftNames ∧ e.1.2.1 ∉ ftNames := by
  simp only [nautyDynTable, dynArrs, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ftNames]

theorem ftW_nodup {H : Heap} (hap : HeapApart S H) : (ftW S H).Nodup := by
  have h0 : (statics0.map (S.blk 0)).Nodup := by
    have := hap.2.2.1
    unfold staticBlocks at this
    exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp this).1).1).1
  refine List.nodup_append.mpr ⟨heap_six_nodup hap,
    C.Recover.nodup_map_on (fun x hx y hy h => inj_of_nodup_map h0 (ftNames_sub x hx) (ftNames_sub y hy) h)
      (by decide), fun a ha b hb e => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
  have hm : a ∈ H.g :: heapBlocks H := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> exact heap_mem (by simp)
  exact (hap.2.1 a hm).1 (e ▸ static_mem (ftNames_sub t ht))

theorem ftW_nodup_rev {H : Heap} (hap : HeapApart S H) : (ftW S H).reverse.Nodup :=
  (List.reverse_perm _).nodup_iff.mpr (ftW_nodup hap)
end

set_option hygiene false in
/-- Two blocks of `ftW` of different names differ (`hnd`, `hnd'`: `ftW_nodup`
and `ftW_nodup_rev` unfolded). -/
local macro "ne_tac" : tactic => `(tactic| simp only [List.mem_cons, List.not_mem_nil, or_false, not_or,
  List.mem_append, ne_eq, hnd, hnd', not_false_eq_true, and_self, and_true, true_and])

/-! ## `firstterminal`'s frame -/

section
variable {L : Linked} {S : NautyLink L}

/-- **The search state after `firstterminal`'s stores**: the six heap
arrays it writes and the eight level statics hold new values, every other
block is as it was, and every pointer cell outside them still points where
it did (`hP`); the classes are kept (`hR`, for the store's `workspace`/`fmptr`
conjunct). -/
theorem NautyState.frameFT {m M : Mem} {H : Heap} {inf n : Nat} {ctx : Hex.GraphIso.Nauty.Ctx n}
    {st : Hex.GraphIso.Nauty.Search n} (hs : NautyState S m H inf ctx st) (hap : HeapApart S H) {level : Nat}
    (hF : BlocksFrame m M (ftW S H)) (hP : PtrsFrame m M (ftW S H)) (hA : AttrsFrame m M) (hK : ShapeKept m M)
    (hn : m.next ≤ M.next) (hR : M.ambRep = m.ambRep) (hsl : Spec.LiveAt M H.stats 88 8)
    {fc cc : Array Nat} {ftc : Array Int}
    (hfc : CellsFrom M H.firstcode 2 (n + 2) (level + 2) (fc.map Int.ofNat))
    (hcc : CellsFrom M H.canoncode 2 (n + 2) (level + 2) (cc.map Int.ofNat))
    (htc : CellsFrom M H.firsttc 4 (n + 2) (level + 2) ftc)
    (hfl : NatsAt M H.firstlab 0 st.lab) (hcl : NatsAt M H.canonlab 0 st.lab)
    (hnn : ULongAt M H.stats (stOff "numnodes") (st.numnodes % 2 ^ 64))
    (htt : ULongAt M H.stats (stOff "tctotal") (st.tctotal % 2 ^ 64))
    (hcu : ULongAt M H.stats (stOff "canupdates") (1 % 2 ^ 64))
    (hnb : ULongAt M H.stats (stOff "numbadleaves") (st.numbadleaves % 2 ^ 64))
    (hno : IntAt M H.stats (stOff "numorbits") st.numorbits)
    (hng : IntAt M H.stats (stOff "numgenerators") st.numgenerators)
    (hes : IntAt M H.stats (stOff "errstatus") 0)
    (hml : IntAt M H.stats (stOff "maxlevel") level)
    (hg1 : ∃ x, DoubleAt M H.stats (stOff "grpsize1") x)
    (hg2 : ∃ k : Nat, k ≤ 0 ∧ IntAt M H.stats (stOff "grpsize2") k)
    (h1 : IntAt M (S.blk 0 "gca_first") 0 level) (h2 : IntAt M (S.blk 0 "allsamelevel") 0 level)
    (h3 : IntAt M (S.blk 0 "eqlev_first") 0 level) (h4 : IntAt M (S.blk 0 "canonlevel") 0 level)
    (h5 : IntAt M (S.blk 0 "eqlev_canon") 0 level) (h6 : IntAt M (S.blk 0 "gca_canon") 0 level)
    (h7 : IntAt M (S.blk 0 "comp_canon") 0 0) (h8 : IntAt M (S.blk 0 "samerows") 0 0) :
    NautyState S M { H with dfn := Defined.leafAt level } inf ctx
      { st with
        maxlevel := level, gcaFirst := level, allsamelevel := level, eqlevFirst := level,
        firstcode := fc, firsttc := ftc, firstlab := st.lab,
        canonlevel := level, eqlevCanon := Int.ofNat level, gcaCanon := level, compCanon := 0, samerows := 0,
        canonlab := st.lab, canupdates := 1, canoncode := cc } := by
  have hS : ∀ s, s ∈ statics0 → s ∉ ftNames → S.blk 0 s ∉ ftW S H :=
    fun s h1 h2 => static_notin_ft hap h1 h2
  have hX : ∀ b, b ∈ [H.g, H.lab, H.ptn, H.orbits, H.canong, H.active, H.fixedpts, H.workperm, H.work] →
      b ∉ ftW S H := fun b hb => heap_kept_ft hap hb
  exact
    { n_eq := CellsAt.frame hF (hS "n" (by decide) (by decide)) hs.n_eq
      m_eq := CellsAt.frame hF (hS "m" (by decide) (by decide)) hs.m_eq
      g := ⟨hP _ _ _ _ (hS "g" (by decide) (by decide)) hs.g.1, RowsAt.frame hF (hX _ (by simp)) hs.g.2⟩
      canong := ⟨hP _ _ _ _ (hS "canong" (by decide) (by decide)) hs.canong.1,
        let h := RowsBelow.frame hF (hX _ (by simp)) hs.canong.2
        ⟨h.1, h.2.1, Nat.zero_le _, fun _ _ h' => absurd h' (Nat.not_lt_zero _)⟩⟩
      orbits := ⟨hP _ _ _ _ (hS "orbits" (by decide) (by decide)) hs.orbits.1,
        NatsAt.frame hF (hX _ (by simp)) hs.orbits.2⟩
      stats := PtrAt.frame hF (hS "stats" (by decide) (by decide)) hs.stats
      defltwork := hP _ _ _ _ (hS "defltwork" (by decide) (by decide)) hs.defltwork
      grpsize := ⟨hg1, hg2⟩
      lab := NatsAt.frame hF (hX _ (by simp)) hs.lab
      ptn := PtnAt.frame hF (hX _ (by simp)) hs.ptn
      active := ⟨hP _ _ _ _ (hS "active" (by decide) (by decide)) hs.active.1,
        SetAt.frame hF (hX _ (by simp)) hs.active.2⟩
      fixedpts := ⟨hP _ _ _ _ (hS "fixedpts" (by decide) (by decide)) hs.fixedpts.1,
        SetAt.frame hF (hX _ (by simp)) hs.fixedpts.2⟩
      firstcode := ⟨hP _ _ _ _ (hS "firstcode" (by decide) (by decide)) hs.firstcode.1, hfc⟩
      canoncode := ⟨hP _ _ _ _ (hS "canoncode" (by decide) (by decide)) hs.canoncode.1, hcc⟩
      firsttc := ⟨hP _ _ _ _ (hS "firsttc" (by decide) (by decide)) hs.firsttc.1, htc⟩
      firstlab := ⟨hP _ _ _ _ (hS "firstlab" (by decide) (by decide)) hs.firstlab.1, hfl⟩
      canonlab := ⟨hP _ _ _ _ (hS "canonlab" (by decide) (by decide)) hs.canonlab.1, hcl⟩
      workperm := ⟨hP _ _ _ _ (hS "workperm" (by decide) (by decide)) hs.workperm.1,
        LiveAt.frame hF (hX _ (by simp)) hs.workperm.2⟩
      store := ⟨hP _ _ _ _ (hS "workspace" (by decide) (by decide)) hs.store.1,
        hP _ _ _ _ (hS "worktop" (by decide) (by decide)) hs.store.2.1,
        hP _ _ _ _ (hS "fmptr" (by decide) (by decide)) hs.store.2.2.1, hs.store.2.2.2.1,
        hs.store.2.2.2.2.1, StoreAt.frame hF (hX _ (by simp)) hs.store.2.2.2.2.2.1,
        LiveAt.frame hF (hX _ (by simp)) hs.store.2.2.2.2.2.2.1,
        fun b₁ b₁' i j s s' h1 h2 => by
          rw [hR]
          exact hs.store.2.2.2.2.2.2.2 b₁ b₁' i j s s'
            (by rwa [ptrCellAt_frame hF (hS "workspace" (by decide) (by decide))] at h1)
            (by rwa [ptrCellAt_frame hF (hS "fmptr" (by decide) (by decide))] at h2)⟩
      samerows := h8
      comp_canon := h7
      eqlev_first := h3
      eqlev_canon := h5
      gca_first := h1
      gca_canon := h6
      canonlevel := h4
      noncheaplevel := CellsAt.frame hF (hS "noncheaplevel" (by decide) (by decide)) hs.noncheaplevel
      allsamelevel := h2
      cosetindex := CellsAt.frame hF (hS "cosetindex" (by decide) (by decide)) hs.cosetindex
      stabvertex := CellsAt.frame hF (hS "stabvertex" (by decide) (by decide)) hs.stabvertex
      invarsuclevel := let ⟨v, hv⟩ := hs.invarsuclevel
        ⟨v, CellsAt.frame hF (hS "invarsuclevel" (by decide) (by decide)) hv⟩
      invapplics := let ⟨v, hv⟩ := hs.invapplics
        ⟨v, CellsAt.frame hF (hS "invapplics" (by decide) (by decide)) hv⟩
      invsuccesses := let ⟨v, hv⟩ := hs.invsuccesses
        ⟨v, CellsAt.frame hF (hS "invsuccesses" (by decide) (by decide)) hv⟩
      numnodes := hnn
      tctotal := htt
      canupdates := hcu
      numbadleaves := hnb
      numorbits := hno
      numgenerators := hng
      errstatus := hes
      maxlevel := fun _ => hml
      kill := VolIntAt.frame hF (const_notin_ft hap (by unfold constBlocks; exact List.mem_append_right _ List.mem_cons_self)) hs.kill
      killAddr := fun blk h => hs.killAddr blk (by
        rw [hF _ (const_notin_ft hap (by unfold constBlocks; exact List.mem_append_right _ List.mem_cons_self))] at h
        exact h)
      chain := ChainAt.frame S hF hP (hS "tcnode0" (by decide) (by decide))
        (fun q hq => (tcell_kept_ft hap hq).1) hs.chain
      dispatch := DispatchAt.frame S hF (hS "dispatch" (by decide) (by decide)) hs.dispatch
      options := OptionsAt.frame S hF (fun s hs' => hS s (by revert s; decide) (by revert s; decide)) hs.options
      tcells := fun q hq => ⟨LiveAt.frame hF (tcell_kept_ft hap hq).1 (hs.tcells q hq).1,
        LiveAt.frame hF (tcell_kept_ft hap hq).2 (hs.tcells q hq).2⟩
      unshared := fun b hb blk' h => by
        obtain ⟨blk, h1, h2, -, -⟩ := hA b blk' h
        rw [h2]; exact hs.unshared b hb blk h1
      writable := fun b hb blk' h => by
        obtain ⟨blk, h1, -, h3, h4⟩ := hA b blk' h
        have := hs.writable b hb blk h1
        simp only [blockConstFree, blockVolFree] at this ⊢
        rw [h3, h4]; exact this
      lt := fun b hb => Nat.lt_of_lt_of_le (hs.lt b hb) hn
      statsLive := hsl
      chainLive := fun b hb => let ⟨nb, x, hl, hx⟩ := hs.chainLive b hb; ⟨nb, x, HeapLive.kept hK hA hl, hx⟩
      dyns := fun e he => let ⟨cap, h⟩ := hs.dyns e he
        have d := dyn_mem he
        have d' := dynTab_notin_ft he
        ⟨cap, DynAt.frameSome hF (hP _ _ _ _ (hS _ d.1 d'.1)) (hS _ d.2.1 d'.2) (shape_of_kept hK hA) h⟩
      allocM := let ⟨v, hv, h1⟩ := hs.allocM
        ⟨v, CellsAt.frame hF (hS "alloc_m" (by decide) (by decide)) hv, h1⟩ }
end

theorem sframe_ft {L : Linked} {S : NautyLink L} {H : Heap} {m m₁ m₂ : Mem} {X : List BlockId}
    (h₁ : SFrame m m₁ (ftW S H)) (h₂ : SFrame m₁ m₂ X) (hX : ∀ b ∈ X, b ∈ ftW S H) : SFrame m m₂ (ftW S H) :=
  h₁.trans h₂ (fun b h => h.elim id (hX b))

theorem sapp {m₁ m₂ m₃ : Mem} {X Y : List BlockId} (h₁ : SFrame m₁ m₂ X) (h₂ : SFrame m₂ m₃ Y) :
    SFrame m₁ m₃ (X ++ Y) :=
  h₁.trans h₂ (fun _ h => h.elim (List.mem_append_left _) (List.mem_append_right _))

/-- Cells from 0, cell by cell. -/
theorem cellsAt_of_cells {m : Mem} {b : BlockId} {w : Nat} {sg : Bool} {cs : List Int}
    (hL : Spec.LiveAt m b (w * cs.length) w) (h : ∀ i (hi : i < cs.length), Spec.CellsAt m b (w * i) w sg [cs[i]]) :
    Spec.CellsAt m b 0 w sg cs :=
  ⟨by simpa using hL, fun i hi => by have := (h i hi).2 0 (by simp); simpa using this⟩

/-- One cell of cells from 0. -/
theorem cellsAt_cell {m : Mem} {b : BlockId} {w : Nat} {sg : Bool} {cs : List Int}
    (h : Spec.CellsAt m b 0 w sg cs) {i : Nat} (hi : i < cs.length) : Spec.CellsAt m b (w * i) w sg [cs[i]] := by
  refine ⟨VCG.LiveAt.mono h.1 ?_ (Nat.dvd_refl w), fun j hj => ?_⟩
  · have := Nat.mul_le_mul_left w (show i + 1 ≤ cs.length by omega); rw [Nat.mul_add, Nat.mul_one] at this; simpa
  · have : j = 0 := by simpa using hj
    subst this; have := h.2 i hi; simpa using this

theorem map_set_ofNat (a : Array Nat) (j v : Nat) :
    (a.set! j v).map Int.ofNat = (a.map Int.ofNat).set! j (Int.ofNat v) := by
  simp [Array.set!, Array.map_setIfInBounds]

theorem get_map_ofNat (a : Array Nat) {i : Nat} (h : i < a.size) : (a.map Int.ofNat)[i]! = Int.ofNat a[i]! := by
  simp [getElem!_pos, h]

/-- **One more held cell**, `j`, of a `CellsFrom`, its cells below kept. -/
theorem cellsFrom_store {m m' : Mem} {b : BlockId} {w room j : Nat} {a : Array Int} {v : Int}
    (h : CellsFrom m b w room j a) (hj : j < room) (hc : Spec.CellsAt m' b (w * j) w true [v])
    (hk : ∀ i, 1 ≤ i → i < j → Spec.CellsAt m b (w * i) w true [a[i]!] → Spec.CellsAt m' b (w * i) w true [a[i]!])
    (hL : Spec.LiveAt m' b (w * room) w) : CellsFrom m' b w room (j + 1) (a.set! j v) := by
  refine ⟨hL, by simp [h.2.1], by omega, fun i h1 h2 => ?_⟩
  by_cases e : i = j
  · subst e; rw [getElem!_set!_self _ _ (by rw [h.2.1]; exact hj)]; exact hc
  · rw [getElem!_set!_ne _ _ (Ne.symm e)]; exact hk i h1 (by omega) (h.2.2.2 i h1 (by omega))

/-! ## The scratch arrays across the body -/

section
variable {L : Linked} {S : NautyLink L}

theorem dyn_static_mem {n : Nat} {d : Dyns} {e : Nat × String × String × Nat × Nat × Option (BlockId × Nat)}
    (he : e ∈ dynTable n d) : S.blk e.1 e.2.1 ∈ staticBlocks S ∧ S.blk e.1 e.2.2.1 ∈ staticBlocks S := by
  simp only [dynTable, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [staticBlocks]

/-- The scratch arrays' pointer and size cells are not `firstterminal`'s. -/
theorem dyn_notin_ft {H : Heap} (hap : HeapApart S H) {n : Nat} {d : Dyns}
    {e : Nat × String × String × Nat × Nat × Option (BlockId × Nat)} (he : e ∈ dynTable n d) :
    S.blk e.1 e.2.1 ∉ ftW S H ∧ S.blk e.1 e.2.2.1 ∉ ftW S H := by
  have key : ∀ x, x ∈ staticBlocks S → (∀ t ∈ ftNames, S.blk 0 t ≠ x) → x ∉ ftW S H := by
    intro x hx hne hW
    rcases List.mem_append.mp hW with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (hap.2.1 _ (heap_mem (by simp))).1 hx
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h; exact hne t ht rfl
  have hnd := hap.2.2.1
  unfold staticBlocks at hnd
  obtain ⟨h01, -, d012⟩ := List.nodup_append.mp hnd
  obtain ⟨-, -, d01⟩ := List.nodup_append.mp h01
  have n1 : ∀ s ∈ ["workperm", "workperm_sz"], ∀ t ∈ ftNames, S.blk 0 t ≠ S.blk 1 s := fun s hs t ht =>
    d01 _ (List.mem_map.mpr ⟨t, ftNames_sub t ht, rfl⟩) _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
  have n2 : ∀ s ∈ ["workset", "workset_sz", "workperm", "workperm_sz", "bucket", "bucket_sz", "dnwork",
      "dnwork_sz"], ∀ t ∈ ftNames, S.blk 0 t ≠ S.blk 2 s := fun s hs t ht =>
    d012 _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ftNames_sub t ht, rfl⟩)) _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
  simp only [dynTable, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨key _ (by simp [staticBlocks]) (n1 _ (by simp)), key _ (by simp [staticBlocks]) (n1 _ (by simp))⟩
  all_goals exact ⟨key _ (by simp [staticBlocks]) (n2 _ (by simp)), key _ (by simp [staticBlocks]) (n2 _ (by simp))⟩

theorem dynsAt_sframe {m M : Mem} {X : List BlockId} (hS : SFrame m M X) {n : Nat} {d : Dyns}
    (hX : ∀ e ∈ dynTable n d, S.blk e.1 e.2.1 ∉ X ∧ S.blk e.1 e.2.2.1 ∉ X) (h : DynsAt S m n d) :
    DynsAt S M n d := by
  refine ⟨fun e he => ?_, h.2⟩
  obtain ⟨h1, hsh, hda⟩ := h.1 e he
  obtain ⟨x1, x2⟩ := hX e he
  refine ⟨?_, fun b hb blk hM => ?_, hda⟩
  · revert h1
    generalize e.2.2.2.2.2 = o
    cases o with
    | none => exact fun ⟨a, b⟩ => ⟨cellsAt_of_blocks (hS.blocks _ x2) a, NullAt.frame hS.blocks x1 b⟩
    | some q =>
      obtain ⟨blk, cap⟩ := q
      exact fun ⟨a, b, c, dd, hh⟩ => ⟨a, cellsAt_of_blocks (hS.blocks _ x2) b, hS.ptrsFrame _ _ _ _ x1 c, liveAt_sframe hS dd,
        envHeap_sframe hS hh⟩
  · have hx : b ∉ X := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact x1
      · exact x2
    rw [hS.blocks b hx] at hM
    exact hsh b hb blk hM

theorem dynBlocks_lt {m : Mem} (hfr : Mem.Fresh m) (hslt : ∀ b ∈ staticBlocks S, b < m.next) {n : Nat} {d : Dyns}
    (hd : DynsAt S m n d) : ∀ x ∈ dynBlocks S n d, x < m.next := by
  intro x hx
  obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
  have hst := dyn_static_mem (S := S) he
  rcases List.mem_append.mp hx with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact hslt _ hst.1
    · exact hslt _ hst.2
  · have h1 := hd.1 e he
    revert h1 h
    generalize e.2.2.2.2.2 = o
    cases o with
    | none => intro h; simp at h
    | some q =>
      obtain ⟨blk, cap⟩ := q
      rintro h ⟨⟨-, -, -, hl, -⟩, -⟩
      simp only [Option.map_some, Option.toList_some, List.mem_cons, List.not_mem_nil, or_false] at h
      subst h; exact Spec.LiveAt.lt hfr hl

theorem writes_attrs {m M : Mem} (hA : AttrsFrame m M) {bs : List BlockId} (h : Writes S m bs) : Writes S M bs :=
  fun b hb => ⟨writable_attrs (sz := 0) hA (h b hb).1, (h b hb).2⟩

theorem ftW_sub {H : Heap} : ∀ b ∈ ftW S H, b ∈ heapCore H ++ staticBlocks S := by
  intro b hb
  rcases List.mem_append.mp hb with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [heapCore]
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
    exact List.mem_append_right _ (static_mem (ftNames_sub t ht))
end

/-! ## Pure values of `firstterminal`'s operands -/

theorem pv_succ {X : Ctx} {m : Mem} {e : Ast.Expr} {x : Int} (h : pureVal X m e = some x) (ht : e.ty = ftB.ty2)
    (h1 : -2 ^ 31 ≤ x + 1) (h2 : x + 1 < 2 ^ 31) {l l' : SrcPos} :
    pureVal X m (.mk (.arith .add (.signed 32) e (.mk (.intConst 1) ftB.ty2 .rvalue l) false) ftB.ty2 .rvalue l') =
      some (x + 1) := by
  simp only [pureVal, ht, h]
  exact intArith_add_signed ⟨by simp; omega, by simp; omega⟩

theorem pv_succN {X : Ctx} {m : Mem} {e : Ast.Expr} {k : Nat} (h : pureVal X m e = some (k : Int))
    (ht : e.ty = ftB.ty2) (h2 : k + 1 < 2 ^ 31) {l l' : SrcPos} :
    pureVal X m (.mk (.arith .add (.signed 32) e (.mk (.intConst 1) ftB.ty2 .rvalue l) false) ftB.ty2 .rvalue l') =
      some ((k + 1 : Nat) : Int) := by
  rw [pv_succ h ht (by omega) (by omega)]; push_cast; rfl

theorem pv_sentinel {X : Ctx} (hT : X.L.target = .x86_64_linux) {m : Mem} {l l' : SrcPos} :
    pureVal X m (.mk (.conv .assign (.mk (.intConst 32767) ftB.ty2 .rvalue l) false false []) ftB.ty4 .rvalue l') =
      some 32767 := by
  simp only [pureVal, hT]; rfl

theorem pv_minus1 {X : Ctx} {m : Mem} {l l' : SrcPos} :
    pureVal X m (.mk (.unary .neg (.signed 32) (.mk (.intConst 1) ftB.ty2 .rvalue l)) ftB.ty2 .rvalue l') =
      some (-1) := rfl

theorem pv_one8 {X : Ctx} (hT : X.L.target = .x86_64_linux) {m : Mem} {l l' : SrcPos} :
    pureVal X m (.mk (.conv .assign (.mk (.intConst 1) ftB.ty2 .rvalue l) false false []) ftB.ty7 .rvalue l') =
      some 1 := by
  simp only [pureVal, hT]; rfl

/-! ## Single stores, the `getcanon` test and the zeros, with their `SFrame`s -/

/-- **A store of one cell** into a writable slot of a live block. -/
theorem cellsAt_store1 {m : Mem} {b : BlockId} {off w : Nat} {sg : Bool} {v : Int}
    (hsl : SlotAt m b off w w) (hwv : wrapInt sg w v = v) (hroom : Spec.LiveAt m b (off + w) w) :
    Spec.CellsAt (setMem m b off ((bytesOfInt w v).map AByte.int)) b off w sg [v] := by
  have hL' : Spec.LiveAt (setMem m b off ((bytesOfInt w v).map AByte.int)) b (off + w) w :=
    VCG.LiveAt.setMem hroom
  refine ⟨by simpa using hL', fun i hi => ?_⟩
  have : i = 0 := by simpa using hi
  subst this
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton]
  rw [cellValAt_setMem_self hsl.readAt v, hwv]

/-- **`statsblk`'s fields `firstterminal` keeps**, at the values `st` gives
them (`grpsize2` at most `10 * 0`: no `MULTIPLY` has run), and `errstatus` 0. -/
def StatsK (m : Mem) (b : BlockId) {n : Nat} (st : Hex.GraphIso.Nauty.Search n) : Prop :=
  ULongAt m b (stOff "numnodes") (st.numnodes % 2 ^ 64) ∧ ULongAt m b (stOff "tctotal") (st.tctotal % 2 ^ 64) ∧
    ULongAt m b (stOff "numbadleaves") (st.numbadleaves % 2 ^ 64) ∧
    IntAt m b (stOff "numorbits") st.numorbits ∧ IntAt m b (stOff "numgenerators") st.numgenerators ∧
    (∃ x, DoubleAt m b (stOff "grpsize1") x) ∧ (∃ k : Nat, k ≤ 10 * 0 ∧ IntAt m b (stOff "grpsize2") k) ∧
    IntAt m b (stOff "errstatus") 0

theorem StatsK.blocks {m M : Mem} {b : BlockId} {n : Nat} {st : Hex.GraphIso.Nauty.Search n}
    (he : M.blocks b = m.blocks b) (h : StatsK m b st) : StatsK M b st := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨x, h6⟩, ⟨k, hk, h7⟩, h8⟩ := h
  exact ⟨cellsAt_of_blocks he h1, cellsAt_of_blocks he h2, cellsAt_of_blocks he h3, cellsAt_of_blocks he h4,
    cellsAt_of_blocks he h5, ⟨x, cellsAt_of_blocks he h6⟩, ⟨k, hk, cellsAt_of_blocks he h7⟩,
    cellsAt_of_blocks he h8⟩

/-- A write into `maxlevel` (40, 4 bytes) or from `canupdates` (56) keeps them. -/
theorem StatsK.setMem {m : Mem} {b : BlockId} {n : Nat} {st : Hex.GraphIso.Nauty.Search n} {off : Nat}
    {bs : List AByte} (hd : (40 ≤ off ∧ off + bs.length ≤ 48) ∨ 56 ≤ off) (h : StatsK m b st) :
    StatsK (setMem m b off bs) b st := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨x, h6⟩, ⟨k, hk, h7⟩, h8⟩ := h
  refine ⟨CellsAt.setMem_disjoint h1 ?_, CellsAt.setMem_disjoint h2 ?_, CellsAt.setMem_disjoint h3 ?_,
    CellsAt.setMem_disjoint h4 ?_, CellsAt.setMem_disjoint h5 ?_, ⟨x, CellsAt.setMem_disjoint h6 ?_⟩,
    ⟨k, hk, CellsAt.setMem_disjoint h7 ?_⟩, CellsAt.setMem_disjoint h8 ?_⟩ <;> simp only [stOff, List.length_singleton] <;> omega

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- `reach_ifStatic1` with the entry memory's `SFrame`. -/
theorem reach_ifStatic1S (hIK : VCG.IKeep I K) (hT : L.target = Target.x86_64_linux) (hF : Fr L m₀ A S M)
    {s : String} {b : BlockId} {P : Ast.Program} (hu : L.units[A.unit]? = some P) (hs : SOK L A P m₀ s b)
    (hi : IntAt m₀ b 0 1) (hK : ∀ b, K b → b < m₀.next) {t : QualType} {nm : Option String}
    (ht : t = .mk (.int .int) {} nm) {l₁ l₂ : SrcPos} {th el : Stmt}
    (hI : I (.stmt (.ite (.mk (.conv .lvalue (.mk (.var (.global s none)) t .lvalue l₁) false false []) t .rvalue l₂)
      th el) k A stk M, log))
    (h : ∀ m₁ M', Fr L m₁ A S M' → (∀ b', K b' → b' < m₁.next) → m₁.next = m₀.next → SFrame m₀ m₁ [] →
      AttrsFrame m₀ m₁ → I (.stmt th k A stk M', log) → Reach (openLTS L E) I W Q (.stmt th k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (.mk (.conv .lvalue (.mk (.var (.global s none)) t .lvalue l₁) false false [])
      t .rvalue l₂) th el) k A stk M, log) := by
  refine reach_vcg_iteC hIK hF (x := 1) (condVal_of_pureVal (pv_sok hT hF hu hs hi ht)) hK hI ?_ ?_
  · intro cs M' hF' _ hK' _ hI'
    exact h _ M' hF' hK' rfl (SFrame.addCons m₀ cs) (attrsFrame_addCons m₀ cs) hI'
  · intro _ _ _ _ _ hx _
    exact absurd hx (by decide)

set_option maxRecDepth 100000 in
/-- **nauty.c:881-882** with the entry memory's `SFrame`. -/
theorem ftZerosS (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {kk : Cont}
    (hK : ∀ b, K b → b < m₀.next) (hF : Fr L m₀ A S M) (p : Nat → SrcPos) {P : Ast.Program}
    (hu : L.units[A.unit]? = some P) {b₁ b₂ : BlockId} (hne : b₁ ≠ b₂)
    (hs₁ : SOK L A P m₀ "comp_canon" b₁) (hs₂ : SOK L A P m₀ "samerows" b₂) {w₁ w₂ : Int}
    (hi₁ : IntAt m₀ b₁ 0 w₁) (hi₂ : IntAt m₀ b₂ 0 w₂) (hK₁ : ¬ K b₁) (hK₂ : ¬ K b₂)
    (hI : I (.stmt (ftB.L881 p) (.seq [ftB.L882 p, ftB.L883_4 p, ftB.L884_4 p, ftB.L885 p, ftB.L886 p] kk) A stk M, log))
    (h : ∀ m₁ M', Fr L m₁ A S M' → (∀ b', K b' → b' < m₁.next) → m₁.next = m₀.next → IntAt m₁ b₁ 0 0 →
      IntAt m₁ b₂ 0 0 → SFrame m₀ m₁ [b₁, b₂] → AttrsFrame m₀ m₁ →
      I (.stmt .null (.seq [ftB.L883_4 p, ftB.L884_4 p, ftB.L885 p, ftB.L886 p] kk) A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null (.seq [ftB.L883_4 p, ftB.L884_4 p, ftB.L885 p, ftB.L886 p] kk) A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (ftB.L881 p) (.seq [ftB.L882 p, ftB.L883_4 p, ftB.L884_4 p, ftB.L885 p, ftB.L886 p] kk) A stk M, log) := by
  unfold ftB.L881 ftB.L882 at *
  refine reach_sok_store hIK hT hF hu hs₁ hi₁ hK₁ hK (v := 0) (by simp [pureVal]) (by decide) (by decide) rfl hI ?_
  intro m₁ M₁ hF₁ hKm₁ hn₁ hw₁ hb₁ hA₁ hS₁ hI₁
  refine reach_nullSeq hIK hI₁ fun hI₁ => ?_
  refine reach_sok_store hIK hT hF₁ hu (hs₂.of hA₁ hn₁) (intAt_blocks (hb₁ _ hne.symm) hi₂) hK₂ hKm₁ (v := 0)
    (by simp [pureVal]) (by decide) (by decide) rfl hI₁ ?_
  intro m₂ M₂ hF₂ hKm₂ hn₂ hw₂ hb₂ hA₂ hS₂ hI₂
  exact h m₂ M₂ hF₂ hKm₂ (hn₂.trans hn₁) (intAt_blocks (m := m₁) (hb₂ _ hne) hw₁) hw₂
    (hS₁.trans hS₂ (by simp)) (AttrsFrame.trans hA₁ hA₂) hI₂
end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {stk : List Frame}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem ftBody {NS : NautyLink L} (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K)
    {n inf : Nat} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Hex.GraphIso.Nauty.Search n} {H : Heap} {level : Nat}
    (m M : Mem) (hK : ∀ b, K b → b < m.next) (hKc : ∀ b, K b → b ∈ constBlocks NS)
    (hs : NautyState NS m H inf ctx st) (hap : HeapApart NS H) (hfr : Mem.Fresh m)
    (hn : n ≤ TrackerTheorems.NautyCanonIO.nMax) (hl : level ≤ n)
    (hlab : st.lab.size = n) (hfcs : st.firstcode.size = n + 2) (hccs : st.canoncode.size = n + 2)
    (hdl : H.dfn.leaf = false) (hdf : H.dfn.firstcode = level + 1) (hdt : H.dfn.firsttc = level + 1)
    (hdm : H.dfn.mults = 0)
    (hlt : ∀ b ∈ H.g :: heapBlocks H, b < m.next) (hslt : ∀ b ∈ staticBlocks NS, b < m.next)
    (g1 : ptrCellAt m (NS.blk 0 "stats") 0 8 = some (.blk H.stats 0 .whole))
    (g2 : ptrCellAt m (NS.blk 0 "firstcode") 0 8 = some (.blk H.firstcode 0 .whole))
    (g3 : ptrCellAt m (NS.blk 0 "firsttc") 0 8 = some (.blk H.firsttc 0 .whole))
    (g4 : ptrCellAt m (NS.blk 0 "firstlab") 0 8 = some (.blk H.firstlab 0 .whole))
    (g5 : ptrCellAt m (NS.blk 0 "canonlab") 0 8 = some (.blk H.canonlab 0 .whole))
    (g6 : ptrCellAt m (NS.blk 0 "canoncode") 0 8 = some (.blk H.canoncode 0 .whole))
    (hstats : Spec.LiveAt m H.stats 88 8) (hfc0 : ∃ x : Int, Spec.CellsAt m H.firstcode 0 2 true [x])
    {d : Dyns} (hd : DynsAt NS m n d) (hw : Writes NS m (dynBlocks NS n d))
    (hF : Fr L m (fA m.next) (fS m.next H.lab level) M) (p : Nat → SrcPos)
    (hk : ∀ (a' : Act) M', a'.fn = fd uNauty "firstterminal" → a'.unit = uNauty →
      NautyState NS M' { H with dfn := Defined.leafAt level } inf ctx (Hex.GraphIso.Nauty.firstterminal level st) →
      DynsAt NS M' n d → Writes NS M' (dynBlocks NS n d) →
      Spec.ChangesOnly m M' (dynBlocks NS n d ++ heapCore H ++ staticBlocks NS) → MemOK M' →
      I (.stmt .null .stop a' stk M', log) → Reach (openLTS L E) I W Q (.stmt .null .stop a' stk M', log))
    (hI : I (.stmt (ftB.body p) (.endBlock (List.range' m.next 2) .stop) (fA m.next) stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (ftB.body p) (.endBlock (List.range' m.next 2) .stop) (fA m.next) stk M, log) := by
  have hu : L.units[(bindFrom (fA m.next) ["i"] M.next).unit]? = some TrackerTheorems.NautyCanonIO.nauty :=
    PtrTests.units_of_state NS rfl
  unfold ftB.body ftB.L871_2 at hI ⊢
  c_rule reach_vcg_block
  c_rule reach_nullSeq
  c_rule reach_vcg_initNone
  c_rule reach_nullSeq
  have hexp : ∀ {b : BlockId} {q : Ptr}, ptrCellAt m b 0 8 = some q → ∃ blk, m.blocks b = some blk :=
    fun h => let ⟨blk, h, _⟩ := ptrCellAt_some h; ⟨blk, h⟩
  have hexi : ∀ {b : BlockId} {v : Int}, IntAt m b 0 v → ∃ blk, m.blocks b = some blk :=
    fun h => let ⟨blk, hb, _⟩ := h.1; ⟨blk, hb⟩
  have sok : ∀ {s : String}, (∃ g ∈ TrackerTheorems.NautyCanonIO.nauty.globals.toList, g.symbol = s ∧
      g.status ≠ .declaration) →
      (TrackerTheorems.NautyCanonIO.nauty.globals.toList.find? (·.symbol == s)).any (·.type.quals.volatile) = false →
      NS.blk 0 s ∈ staticBlocks NS → (∃ blk, m.blocks (NS.blk 0 s) = some blk) →
      SOK L (bindFrom (fA m.next) ["i"] M.next) TrackerTheorems.NautyCanonIO.nauty m s (NS.blk 0 s) :=
    fun hg hv hmem hx => PtrTests.sok_of_state hs hfr rfl (.inr (.inl hg)) hv hmem hx
  have hnd := ftW_nodup hap
  have hnd' := ftW_nodup_rev hap
  simp only [ftW, ftNames, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, List.reverse_cons,
    List.reverse_nil] at hnd hnd'
  have hsh : ∀ s ∈ statics0, ∀ b ∈ H.g :: heapBlocks H, NS.blk 0 s ≠ b := fun s hs b hb e =>
    (hap.2.1 b hb).1 (e ▸ static_mem hs)
  have hKh : ∀ b ∈ H.g :: heapBlocks H, ¬ K b := fun b hb h => (hap.2.1 b hb).2 (hKc _ h)
  have hKs : ∀ b ∈ staticBlocks NS, ¬ K b := fun b hb h => hap.2.2.2 b hb (hKc _ h)
  have hWh : ∀ b ∈ heapBlocks H, ∀ sz, Writable m b sz := fun b hb _ blk h =>
    hs.writable b (List.mem_append_right _ hb) blk h
  -- 871 `stats->maxlevel = level;`
  unfold ftB.L871 at hI_6 ⊢
  refine reach_statsStore hIK hT hF hu hK (sok (by decide) (by decide) (by simp [staticBlocks]) (hexp g1)) g1 hstats
    (hWh _ (by simp [heapBlocks]) _) (hlt _ (heap_mem (by simp))) (hKh _ (heap_mem (by simp)))
    (i := 7) (o := 40) (by unfold Linked.comps; rw [hu]; rfl) (w := 4) (by decide) (by decide) (by decide)
    (by decide) (t := ftB.ty2) rfl (by rw [hT]; rfl) (hF.pureVal look_level rfl rfl (lo2 hT _)) hI_6 ?_
  intro M₁ hF₁ hK₁ hI₁
  have pAt : ∀ {m' : Mem}, SFrame m m' (ftW NS H) → ∀ {s : String} {q : Ptr}, s ∈ statics0 → s ∉ ftNames →
      ptrCellAt m (NS.blk 0 s) 0 8 = some q → Spec.PtrAt m' (NS.blk 0 s) 0 q := fun hS _ _ h1 h2 hq => by
    unfold Spec.PtrAt; rw [ptrCellAt_of_blocks (hS.blocks _ (static_notin_ft hap h1 h2))]; exact hq
  have iAt : ∀ {m' : Mem}, SFrame m m' (ftW NS H) → ∀ {s : String} {v : Int}, s ∈ statics0 → s ∉ ftNames →
      IntAt m (NS.blk 0 s) 0 v → IntAt m' (NS.blk 0 s) 0 v := fun hS _ _ h1 h2 hv =>
    intAt_blocks (hS.blocks _ (static_notin_ft hap h1 h2)) hv
  have hl31 : level + 1 < 2 ^ 31 := by unfold TrackerTheorems.NautyCanonIO.nMax at hn; omega
  -- 872 `gca_first = allsamelevel = eqlev_first = level;`
  refine reach_nullSeq hIK hI₁ fun hI₁ => ?_
  unfold ftB.L872 at hI₁ ⊢
  have hA₁ := attrsFrame_setMem m H.stats 40 ((bytesOfInt 4 (level : Int)).map AByte.int)
  refine reach_chain3 hIK hT hF₁ hu
    ((sok (by decide) (by decide) (by simp [staticBlocks]) (hexi hs.gca_first)).of hA₁ (by simp))
    ((sok (by decide) (by decide) (by simp [staticBlocks]) (hexi hs.allsamelevel)).of hA₁ (by simp))
    ((sok (by decide) (by decide) (by simp [staticBlocks]) (hexi hs.eqlev_first)).of hA₁ (by simp))
    (by ne_tac) (by ne_tac) (by ne_tac)
    (intAt_blocks (setMem_blocks_ne (by ne_tac)) hs.gca_first)
    (intAt_blocks (setMem_blocks_ne (by ne_tac)) hs.allsamelevel)
    (intAt_blocks (setMem_blocks_ne (by ne_tac)) hs.eqlev_first)
    (hKs _ (static_mem (by decide))) (hKs _ (static_mem (by decide))) (hKs _ (static_mem (by decide)))
    (fun b hb => by rw [setMem_next]; exact hK₁ b hb) (hF₁.pureVal look_level rfl rfl (lo2 hT _))
    (by omega) (by omega) hI₁ ?_
  intro m₂ M₂ hF₂ hK₂ hn₂ i1 i2 i3 hA₂ hS₂ hI₂
  have hS02 : SFrame m m₂ (ftW NS H) :=
    sframe_ft ((SFrame.setMem _ _ _ _).mono (by simp [ftW])) hS₂ (by simp [ftW, ftNames])
  have hA02 : AttrsFrame m m₂ := AttrsFrame.trans hA₁ hA₂
  have hn02 : m₂.next = m.next := by rw [hn₂, setMem_next]
  -- 873 `firstcode[level+1] = 077777;`
  refine reach_nullSeq hIK hI₂ fun hI₂ => ?_
  unfold ftB.L873 at hI₂ ⊢
  have hfcl : H.firstcode ∈ H.g :: heapBlocks H := heap_mem (by simp)
  refine reach_idxStore hIK hF₂ (bd := H.firstcode)
    (PtrTests.pv_staticPtr (t' := ftB.ty3) (cat := .rvalue) (f₁ := false) (f₂ := false) (rp := []) hF₂ hu
      ((sok (by decide) (by decide) (by simp [staticBlocks]) (hexp g2)).of hA02 hn02)
      (pAt hS02 (by decide) (by decide) g2) (t := ftB.ty3) rfl (by rw [hT]; rfl) (.inl rfl))
    (by rw [hn02]; exact hlt _ hfcl) (hKh _ hfcl) hK₂ (w := 2) (by decide)
    (liveAt_sframe hS02 hs.firstcode.2.1) (writable_attrs hA02 (hWh _ (by simp [heapBlocks]) _))
    (j := level + 1) (by omega)
    (pv_succN (hF₂.pureVal look_level rfl rfl (lo2 hT _)) rfl hl31)
    (pv_sentinel hT) (et := ftB.ty4) rfl (by rw [hT]; rfl) (by rfl) hI₂ ?_
  intro M₃ hF₃ hK₃ hI₃
  have hS03 : SFrame m (setMem m₂ H.firstcode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int)) (ftW NS H) :=
    sframe_ft hS02 (SFrame.setMem _ _ _ _) (by simp [ftW])
  have hA03 := AttrsFrame.trans hA02 (attrsFrame_setMem m₂ H.firstcode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int))
  have hn03 : (setMem m₂ H.firstcode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int)).next = m.next := by
    rw [setMem_next, hn02]
  -- 874 `firsttc[level+1] = -1;`
  refine reach_nullSeq hIK hI₃ fun hI₃ => ?_
  unfold ftB.L874 at hI₃ ⊢
  have htcl : H.firsttc ∈ H.g :: heapBlocks H := heap_mem (by simp)
  refine reach_idxStore hIK hF₃ (bd := H.firsttc)
    (PtrTests.pv_staticPtr (t' := ftB.ty5) (cat := .rvalue) (f₁ := false) (f₂ := false) (rp := []) hF₃ hu
      ((sok (by decide) (by decide) (by simp [staticBlocks]) (hexp g3)).of hA03 hn03)
      (pAt hS03 (by decide) (by decide) g3) (t := ftB.ty5) rfl (by rw [hT]; rfl) (.inl rfl))
    (by rw [hn03]; exact hlt _ htcl) (hKh _ htcl) (fun b hb => by simp only [setMem_next, hn02]; exact hK b hb) (w := 4)
    (by decide) (liveAt_sframe hS03 hs.firsttc.2.1) (writable_attrs hA03 (hWh _ (by simp [heapBlocks]) _))
    (j := level + 1) (by omega) (pv_succN (hF₃.pureVal look_level rfl rfl (lo2 hT _)) rfl hl31)
    pv_minus1 (et := ftB.ty2) rfl (by rw [hT]; rfl) (by rfl) hI₃ ?_
  intro M₄ hF₄ _ hI₄
  have hK₄ : ∀ b, K b → b < (setMem (setMem m₂ H.firstcode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int))
      H.firsttc (4 * (level + 1)) ((bytesOfInt 4 (-1)).map AByte.int)).next := fun b hb => by
    simp only [setMem_next, hn02]; exact hK b hb
  -- 876 `for (i = 0; i < n; ++i) firstlab[i] = lab[i];`
  refine reach_nullSeq hIK hI₄ fun hI₄ => ?_
  unfold ftB.L876_4 at hI₄ ⊢
  c_rule reach_block_nil
  c_rule reach_nullSeq
  unfold ftB.L876
  c_rule reach_vcg_assign
  c_rule reach_nullSeq
  have hS04 : SFrame m (setMem (setMem m₂ H.firstcode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int))
      H.firsttc (4 * (level + 1)) ((bytesOfInt 4 (-1)).map AByte.int)) (ftW NS H) :=
    sframe_ft hS03 (SFrame.setMem _ _ _ _) (by simp [ftW])
  have hA04 := AttrsFrame.trans hA03 (attrsFrame_setMem (setMem m₂ H.firstcode (2 * (level + 1))
    ((bytesOfInt 2 32767).map AByte.int)) H.firsttc (4 * (level + 1)) ((bytesOfInt 4 (-1)).map AByte.int))
  have hn04 : (setMem (setMem m₂ H.firstcode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int))
      H.firsttc (4 * (level + 1)) ((bytesOfInt 4 (-1)).map AByte.int)).next = m.next := by
    simp only [setMem_next, hn02]
  obtain ⟨labcs, hlc, hla⟩ := hs.lab
  have hlen : labcs.length = n := by rw [hla.1, hlab]
  have hn31 : n < 2 ^ 31 := by unfold TrackerTheorems.NautyCanonIO.nMax at hn; omega
  have hlabl : H.lab ∈ H.g :: heapBlocks H := heap_mem (by simp)
  have hfll : H.firstlab ∈ H.g :: heapBlocks H := heap_mem (by simp)
  have hlabW : H.lab ∉ ftW NS H := heap_kept_ft hap (by simp)
  have hflL : Spec.LiveAt m H.firstlab (4 * n) 4 := by
    have := hs.firstlab.2; simp only [NatsIf, hdl] at this; exact this
  rw [L876_3_eq] at hI_11 ⊢
  refine cpLoopR hT hIK p hu ((sok (by decide) (by decide) (by simp [staticBlocks]) (hexi hs.n_eq)).of hA04 hn04)
    (iAt hS04 (by decide) (by decide) hs.n_eq) (hsh _ (by decide) _ hfll)
    ((sok (by decide) (by decide) (by simp [staticBlocks]) (hexp g4)).of hA04 hn04)
    (pAt hS04 (by decide) (by decide) g4) (hsh _ (by decide) _ hfll) (by rw [hn04]; exact hlt _ hfll)
    (hKh _ hfll) (liveAt_sframe hS04 hflL) (writable_attrs hA04 (hWh _ (by simp [heapBlocks]) _))
    (cellsAt_of_blocks (hS04.blocks _ hlabW) hlc) (fun e => hlabW (e ▸ by simp [ftW]))
    (by rw [hn04]; exact hlt _ hlabl) hlen hn31 ?_ 0 _
    ⟨rfl, Nat.zero_le _, _, hF_1, hK₄, rfl, (SFrame.refl _).mono (by simp), fun b blk h => ⟨blk, h, rfl, rfl, rfl⟩,
      CellsAt.nil (VCG.LiveAt.mono (liveAt_sframe hS04 hflL) (Nat.zero_le _) (Nat.dvd_refl 4))⟩ hI_11
  intro m₅ M₅ hF₅ hK₅ hn₅ hS₅ hA₅ hC₅ hI₅
  have hS05 : SFrame m m₅ (ftW NS H) := sframe_ft hS04 hS₅ (by simp [ftW])
  have hA05 := AttrsFrame.trans hA04 hA₅
  have hn05 : m₅.next = m.next := hn₅.trans hn04
  refine reach_nullSeqEnd hIK hI₅ fun hI₅ => ?_
  refine reach_vcg_endNil hIK hI₅ fun hI₅ => ?_
  refine reach_nullSeq hIK hI₅ fun hI₅ => ?_
  -- 878 `if (getcanon)`
  unfold ftB.L878 at hI₅ ⊢
  refine reach_ifStatic1S hIK hT hF₅ hu ((PtrTests.sok_getcanon hs hfr rfl).of hA05 hn05)
    (iAt hS05 (by decide) (by decide) hs.options.1) hK₅ rfl hI₅ ?_
  intro m₆ M₆ hF₆ hK₆ hn₆ hS₆ hA₆ hI₆
  have hS06 : SFrame m m₆ (ftW NS H) := sframe_ft hS05 hS₆ (by simp)
  have hA06 := AttrsFrame.trans hA05 hA₆
  have hn06 : m₆.next = m.next := hn₆.trans hn05
  unfold ftB.L880_2 at hI₆ ⊢
  c_rule reach_block_nil
  c_rule reach_nullSeq
  have hP6 := sapp (sapp (sapp (sapp (sapp (SFrame.setMem m H.stats 40 ((bytesOfInt 4 (level : Int)).map AByte.int))
    hS₂) (SFrame.setMem m₂ H.firstcode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int)))
    (SFrame.setMem _ H.firsttc (4 * (level + 1)) ((bytesOfInt 4 (-1)).map AByte.int))) hS₅) hS₆
  -- 880 `canonlevel = eqlev_canon = gca_canon = level;`
  unfold ftB.L880 at hI_13 ⊢
  refine reach_chain3 hIK hT hF₆ hu
    ((sok (by decide) (by decide) (by simp [staticBlocks]) (hexi hs.canonlevel)).of hA06 hn06)
    ((sok (by decide) (by decide) (by simp [staticBlocks]) (hexi hs.eqlev_canon)).of hA06 hn06)
    ((sok (by decide) (by decide) (by simp [staticBlocks]) (hexi hs.gca_canon)).of hA06 hn06)
    (by ne_tac) (by ne_tac) (by ne_tac)
    (intAt_blocks (hP6.blocks _ (by ne_tac)) hs.canonlevel)
    (intAt_blocks (hP6.blocks _ (by ne_tac)) hs.eqlev_canon)
    (intAt_blocks (hP6.blocks _ (by ne_tac)) hs.gca_canon)
    (hKs _ (static_mem (by decide))) (hKs _ (static_mem (by decide))) (hKs _ (static_mem (by decide)))
    hK₆ (hF₆.pureVal look_level rfl rfl (lo2 hT _)) (by omega) (by omega) hI_13 ?_
  intro m₇ M₇ hF₇ hK₇ hn₇ i4 i5 i6 hA₇ hS₇ hI₇
  have hS07 : SFrame m m₇ (ftW NS H) := sframe_ft hS06 hS₇ (by simp [ftW, ftNames])
  have hA07 := AttrsFrame.trans hA06 hA₇
  have hn07 : m₇.next = m.next := hn₇.trans hn06
  have hP7 := sapp hP6 hS₇
  -- 881-882 `comp_canon = 0; samerows = 0;`
  refine reach_nullSeq hIK hI₇ fun hI₇ => ?_
  refine ftZerosS hT hIK hK₇ hF₇ p hu (by ne_tac)
    ((sok (by decide) (by decide) (by simp [staticBlocks]) (hexi hs.comp_canon)).of hA07 hn07)
    ((sok (by decide) (by decide) (by simp [staticBlocks]) (hexi hs.samerows)).of hA07 hn07)
    (intAt_blocks (hP7.blocks _ (by ne_tac)) hs.comp_canon)
    (intAt_blocks (hP7.blocks _ (by ne_tac)) hs.samerows)
    (hKs _ (static_mem (by decide))) (hKs _ (static_mem (by decide))) hI₇ ?_
  intro m₈ M₈ hF₈ hK₈ hn₈ i7 i8 hS₈ hA₈ hI₈
  have hS08 : SFrame m m₈ (ftW NS H) := sframe_ft hS07 hS₈ (by simp [ftW, ftNames])
  have hA08 := AttrsFrame.trans hA07 hA₈
  have hn08 : m₈.next = m.next := hn₈.trans hn07
  -- 883 `for (i = 0; i < n; ++i) canonlab[i] = lab[i];`
  refine reach_nullSeq hIK hI₈ fun hI₈ => ?_
  unfold ftB.L883_4 at hI₈ ⊢
  c_rule reach_block_nil
  c_rule reach_nullSeq
  unfold ftB.L883
  c_rule reach_vcg_assign
  c_rule reach_nullSeq
  have hcll : H.canonlab ∈ H.g :: heapBlocks H := heap_mem (by simp)
  have hclL : Spec.LiveAt m H.canonlab (4 * n) 4 := by
    have := hs.canonlab.2; simp only [NatsIf, hdl] at this; exact this
  rw [L883_3_eq] at hI_18 ⊢
  refine cpLoopR hT hIK (fun j => p (j + 40)) hu
    ((sok (by decide) (by decide) (by simp [staticBlocks]) (hexi hs.n_eq)).of hA08 hn08)
    (iAt hS08 (by decide) (by decide) hs.n_eq) (hsh _ (by decide) _ hcll)
    ((sok (by decide) (by decide) (by simp [staticBlocks]) (hexp g5)).of hA08 hn08)
    (pAt hS08 (by decide) (by decide) g5) (hsh _ (by decide) _ hcll) (by rw [hn08]; exact hlt _ hcll)
    (hKh _ hcll) (liveAt_sframe hS08 hclL) (writable_attrs hA08 (hWh _ (by simp [heapBlocks]) _))
    (cellsAt_of_blocks (hS08.blocks _ hlabW) hlc) (fun e => hlabW (e ▸ by simp [ftW]))
    (by rw [hn08]; exact hlt _ hlabl) hlen hn31 ?_ 0 _
    ⟨rfl, Nat.zero_le _, _, hF, hK₈, rfl, (SFrame.refl _).mono (by simp), fun b blk h => ⟨blk, h, rfl, rfl, rfl⟩,
      CellsAt.nil (VCG.LiveAt.mono (liveAt_sframe hS08 hclL) (Nat.zero_le _) (Nat.dvd_refl 4))⟩ hI_18
  intro m₉ M₉ hF₉ hK₉ hn₉ hS₉ hA₉ hC₉ hI₉
  have hS09 : SFrame m m₉ (ftW NS H) := sframe_ft hS08 hS₉ (by simp [ftW])
  have hA09 := AttrsFrame.trans hA08 hA₉
  have hn09 : m₉.next = m.next := hn₉.trans hn08
  refine reach_nullSeqEnd hIK hI₉ fun hI₉ => ?_
  refine reach_vcg_endNil hIK hI₉ fun hI₉ => ?_
  refine reach_nullSeq hIK hI₉ fun hI₉ => ?_
  -- 884 `for (i = 0; i <= level; ++i) canoncode[i] = firstcode[i];`
  unfold ftB.L884_4 at hI₉ ⊢
  c_rule reach_block_nil
  c_rule reach_nullSeq
  unfold ftB.L884
  c_rule reach_vcg_assign
  c_rule reach_nullSeq
  obtain ⟨x0, hx0⟩ := hfc0
  have hfcF := hs.firstcode.2
  rw [hdf] at hfcF
  have hfcsz : (st.firstcode.map Int.ofNat).size = n + 2 := by simp [hfcs]
  -- `firstcode`'s first `level + 1` cells at the call
  have hfc0' : Spec.CellsAt m H.firstcode 0 2 true
      (x0 :: (List.range level).map fun i => (st.firstcode.map Int.ofNat)[i + 1]!) := by
    refine cellsAt_of_cells (VCG.LiveAt.mono hfcF.1 (by simp; omega) (Nat.dvd_refl 2)) fun i hi => ?_
    cases i with
    | zero => simpa using hx0
    | succ i =>
      simp only [List.length_cons, List.length_map, List.length_range] at hi
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      exact hfcF.2.2.2 (i + 1) (by omega) (by omega)
  have hP3 := sapp (SFrame.setMem m H.stats 40 ((bytesOfInt 4 (level : Int)).map AByte.int)) hS₂
  have hQ39 := sapp (sapp (sapp (sapp (sapp (SFrame.setMem _ H.firsttc (4 * (level + 1))
    ((bytesOfInt 4 (-1)).map AByte.int)) hS₅) hS₆) hS₇) hS₈) hS₉
  have hfc9 : Spec.CellsAt m₉ H.firstcode 0 2 true
      (x0 :: (List.range level).map fun i => (st.firstcode.map Int.ofNat)[i + 1]!) :=
    cellsAt_of_blocks (hQ39.blocks _ (by ne_tac))
      (CellsAt.setMem_disjoint (cellsAt_of_blocks (hP3.blocks _ (by ne_tac)) hfc0') (by simp))
  have hccl : H.canoncode ∈ H.g :: heapBlocks H := heap_mem (by simp)
  rw [L884_3_eq] at hI_23 ⊢
  refine cdLoopR hT hIK p hu
    ((sok (by decide) (by decide) (by simp [staticBlocks]) (hexp g6)).of hA09 hn09)
    (pAt hS09 (by decide) (by decide) g6) (hsh _ (by decide) _ hccl)
    ((sok (by decide) (by decide) (by simp [staticBlocks]) (hexp g2)).of hA09 hn09)
    (pAt hS09 (by decide) (by decide) g2) (hsh _ (by decide) _ hccl)
    (by rw [hn09]; exact hlt _ hccl) (hKh _ hccl)
    (VCG.LiveAt.mono (liveAt_sframe hS09 hs.canoncode.2.1) (by omega) (Nat.dvd_refl 2))
    (writable_attrs hA09 (hWh _ (by simp [heapBlocks]) _)) hfc9 (by ne_tac)
    (by rw [hn09]; exact hlt _ hfcl) (by simp) hl31 ?_ 0 _
    ⟨rfl, Nat.zero_le _, _, hF_1, hK₉, rfl, (SFrame.refl _).mono (by simp), fun b blk h => ⟨blk, h, rfl, rfl, rfl⟩,
      CellsAt.nil (VCG.LiveAt.mono (liveAt_sframe hS09 hs.canoncode.2.1) (Nat.zero_le _) (Nat.dvd_refl 2))⟩ hI_23
  intro m₁₀ M₁₀ hF₁₀ hK₁₀ hn₁₀ hS₁₀ hA₁₀ hC₁₀ hI₁₀
  have hS010 : SFrame m m₁₀ (ftW NS H) := sframe_ft hS09 hS₁₀ (by simp [ftW])
  have hA010 := AttrsFrame.trans hA09 hA₁₀
  have hn010 : m₁₀.next = m.next := hn₁₀.trans hn09
  refine reach_nullSeqEnd hIK hI₁₀ fun hI₁₀ => ?_
  refine reach_vcg_endNil hIK hI₁₀ fun hI₁₀ => ?_
  refine reach_nullSeq hIK hI₁₀ fun hI₁₀ => ?_
  -- 885 `canoncode[level+1] = 077777;`
  unfold ftB.L885 at hI₁₀ ⊢
  refine reach_idxStore hIK hF₁₀ (bd := H.canoncode)
    (PtrTests.pv_staticPtr (t' := ftB.ty3) (cat := .rvalue) (f₁ := false) (f₂ := false) (rp := []) hF₁₀ hu
      ((sok (by decide) (by decide) (by simp [staticBlocks]) (hexp g6)).of hA010 hn010)
      (pAt hS010 (by decide) (by decide) g6) (t := ftB.ty3) rfl (by rw [hT]; rfl) (.inl rfl))
    (by rw [hn010]; exact hlt _ hccl) (hKh _ hccl) hK₁₀ (w := 2) (by decide)
    (liveAt_sframe hS010 hs.canoncode.2.1) (writable_attrs hA010 (hWh _ (by simp [heapBlocks]) _))
    (j := level + 1) (by omega) (pv_succN (hF₁₀.pureVal look_level rfl rfl (lo2 hT _)) rfl hl31)
    (pv_sentinel hT) (et := ftB.ty4) rfl (by rw [hT]; rfl) (by rfl) hI₁₀ ?_
  intro M₁₁ hF₁₁ hK₁₁ hI₁₁
  have hS011 : SFrame m (setMem m₁₀ H.canoncode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int)) (ftW NS H) :=
    sframe_ft hS010 (SFrame.setMem _ _ _ _) (by simp [ftW])
  have hA011 := AttrsFrame.trans hA010
    (attrsFrame_setMem m₁₀ H.canoncode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int))
  have hn011 : (setMem m₁₀ H.canoncode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int)).next = m.next := by
    rw [setMem_next, hn010]
  have hstl : H.stats ∈ H.g :: heapBlocks H := heap_mem (by simp)
  -- 886 `stats->canupdates = 1;`
  refine reach_nullSeq hIK hI₁₁ fun hI₁₁ => ?_
  unfold ftB.L886 at hI₁₁ ⊢
  refine reach_statsStore hIK hT hF₁₁ hu (fun b hb => by rw [hn011]; exact hK b hb)
    ((sok (by decide) (by decide) (by simp [staticBlocks]) (hexp g1)).of hA011 hn011)
    (pAt hS011 (by decide) (by decide) g1) (liveAt_sframe hS011 hstats)
    (writable_attrs hA011 (hWh _ (by simp [heapBlocks]) _)) (by rw [hn011]; exact hlt _ hstl) (hKh _ hstl)
    (i := 9) (o := 56) (by unfold Linked.comps; rw [hu]; rfl) (w := 8) (by decide) (by decide) (by decide)
    (by decide) (t := ftB.ty7) rfl (sg := false) (by rw [hT]; rfl) (pv_one8 hT) hI₁₁ ?_
  intro M₁₂ hF₁₂ hK₁₂ hI₁₂
  refine reach_nullSeqEnd hIK hI₁₂ fun hI₁₂ => ?_
  refine reach_vcg_endNil hIK hI₁₂ fun hI₁₂ => ?_
  refine reach_nullSeqEnd hIK hI₁₂ fun hI₁₂ => ?_
  refine reach_vcg_end hIK hF₁₂ hI₁₂ fun M₁₃ hF₁₃ _ hI₁₃ => ?_
  refine reach_vcg_end hIK hF₁₃ hI₁₃ fun M₁₄ hF₁₄ _ hI₁₄ => ?_
  obtain ⟨hkp, hok⟩ := FrB.ret hF₁₄ (k := .stop) rfl
  have hkp' : Keeps (setMem (setMem m₁₀ H.canoncode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int))
      H.stats 56 ((bytesOfInt 8 1).map AByte.int)) M₁₄ := by simpa [Cont.scopes, Mem.freeAll] using hkp
  -- the frames, from each write to the end
  have V11 := SFrame.setMem m₁₀ H.canoncode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int)
  have T12 := SFrame.setMem (setMem m₁₀ H.canoncode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int))
    H.stats 56 ((bytesOfInt 8 1).map AByte.int)
  have V10 := sapp hS₁₀ V11
  have V9 := sapp hS₉ V10
  have V8 := sapp hS₈ V9
  have V7 := sapp hS₇ V8
  have V6 := sapp hS₆ V7
  have V5 := sapp hS₅ V6
  have V4 := sapp (SFrame.setMem _ H.firsttc (4 * (level + 1)) ((bytesOfInt 4 (-1)).map AByte.int)) V5
  have V3 := sapp (SFrame.setMem m₂ H.firstcode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int)) V4
  have V2 := sapp hS₂ V3
  have hS012 := sframe_ft hS011 T12 (by simp [ftW])
  have hA012 := AttrsFrame.trans hA011 (attrsFrame_setMem (setMem m₁₀ H.canoncode (2 * (level + 1))
    ((bytesOfInt 2 32767).map AByte.int)) H.stats 56 ((bytesOfInt 8 1).map AByte.int))
  have hnF : (setMem (setMem m₁₀ H.canoncode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int))
      H.stats 56 ((bytesOfInt 8 1).map AByte.int)).next = m.next := by rw [setMem_next, hn011]
  -- `stats`
  have hK0 : StatsK m H.stats st :=
    ⟨hs.numnodes, hs.tctotal, hs.numbadleaves, hs.numorbits, hs.numgenerators, hs.grpsize.1,
      by have := hs.grpsize.2; rw [hdm] at this; exact this, hs.errstatus⟩
  have hK1 := StatsK.setMem (off := 40) (bs := (bytesOfInt 4 (level : Int)).map AByte.int)
    (Or.inl ⟨Nat.le_refl _, by simp [bytesOfInt]⟩) hK0
  have hml1 : Spec.CellsAt (setMem m H.stats 40 ((bytesOfInt 4 (level : Int)).map AByte.int)) H.stats 40 4 true
      [(level : Int)] :=
    cellsAt_store1 (slotAt_of_live (by decide) (VCG.LiveAt.mono hstats (Nat.le_refl _) (by decide))
        (hWh _ (by simp [heapBlocks]) _) (by omega) (by decide))
      (wrapInt_signed (by show (-2147483648 : Int) ≤ level; omega)
        (by show (level : Int) < 2147483648; omega) (by decide))
      (VCG.LiveAt.mono hstats (by omega) (by decide))
  have hK11 := StatsK.blocks (V2.blocks _ (by ne_tac)) hK1
  have hml11 := cellsAt_of_blocks (V2.blocks _ (by ne_tac)) hml1
  have hKF := StatsK.setMem (off := 56) (bs := (bytesOfInt 8 1).map AByte.int) (Or.inr (Nat.le_refl _)) hK11
  have hmlF := CellsAt.setMem_disjoint (off := 56) (v := (bytesOfInt 8 1).map AByte.int) hml11 (Or.inl (by simp))
  have hcuF : Spec.CellsAt (setMem (setMem m₁₀ H.canoncode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int))
      H.stats 56 ((bytesOfInt 8 1).map AByte.int)) H.stats 56 8 false [1] :=
    cellsAt_store1 (slotAt_of_live (by decide) (VCG.LiveAt.mono (liveAt_sframe hS011 hstats) (Nat.le_refl _)
        (Nat.dvd_refl 8)) (writable_attrs hA011 (hWh _ (by simp [heapBlocks]) _)) (by omega) (by decide))
      (by decide) (VCG.LiveAt.mono (liveAt_sframe hS011 hstats) (by omega) (Nat.dvd_refl 8))
  -- `firstcode`
  have hfc3 : CellsFrom (setMem m₂ H.firstcode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int)) H.firstcode
      2 (n + 2) (level + 1 + 1) ((st.firstcode.map Int.ofNat).set! (level + 1) 32767) :=
    cellsFrom_store hfcF (by omega)
      (cellsAt_store1 (slotAt_of_live (by decide) (liveAt_sframe hS02 hs.firstcode.2.1)
          (writable_attrs hA02 (hWh _ (by simp [heapBlocks]) _)) (by omega) (Nat.dvd_mul_right 2 _))
        (by decide) (VCG.LiveAt.mono (liveAt_sframe hS02 hs.firstcode.2.1) (by omega) (Nat.dvd_refl 2)))
      (fun i _ h2 hc => CellsAt.setMem_disjoint (cellsAt_of_blocks (hP3.blocks _ (by ne_tac)) hc)
        (Or.inl (by simp; omega)))
      (liveAt_sframe hS03 hs.firstcode.2.1)
  have hfcF' : CellsFrom (setMem (setMem m₁₀ H.canoncode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int))
      H.stats 56 ((bytesOfInt 8 1).map AByte.int)) H.firstcode 2 (n + 2) (level + 2)
      ((st.firstcode.set! (level + 1) Hex.GraphIso.Nauty.codeSentinel).map Int.ofNat) := by
    rw [map_set_ofNat]
    exact CellsFrom.frame (sapp V4 T12).blocksFrame (by ne_tac) hfc3
  -- `firsttc`
  have htcF := hs.firsttc.2
  rw [hdt] at htcF
  have htc4 : CellsFrom (setMem (setMem m₂ H.firstcode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int))
      H.firsttc (4 * (level + 1)) ((bytesOfInt 4 (-1)).map AByte.int)) H.firsttc
      4 (n + 2) (level + 1 + 1) (st.firsttc.set! (level + 1) (-1)) :=
    cellsFrom_store htcF (by omega)
      (cellsAt_store1 (slotAt_of_live (by decide) (liveAt_sframe hS03 hs.firsttc.2.1)
          (writable_attrs hA03 (hWh _ (by simp [heapBlocks]) _)) (by omega) (Nat.dvd_mul_right 4 _))
        (by decide) (VCG.LiveAt.mono (liveAt_sframe hS03 hs.firsttc.2.1) (by omega) (Nat.dvd_refl 4)))
      (fun i _ h2 hc => CellsAt.setMem_disjoint
        (cellsAt_of_blocks ((sapp hP3 (SFrame.setMem m₂ H.firstcode (2 * (level + 1))
          ((bytesOfInt 2 32767).map AByte.int))).blocks _ (by ne_tac)) hc)
        (Or.inl (by simp; omega)))
      (liveAt_sframe hS04 hs.firsttc.2.1)
  have htcF' := CellsFrom.frame (sapp V5 T12).blocksFrame (by ne_tac) htc4
  -- `firstlab`, `canonlab`
  have hflF : NatsAt (setMem (setMem m₁₀ H.canoncode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int))
      H.stats 56 ((bytesOfInt 8 1).map AByte.int)) H.firstlab 0 st.lab :=
    ⟨labcs, cellsAt_of_blocks ((sapp V6 T12).blocks _ (by ne_tac)) hC₅, hla⟩
  have hclF : NatsAt (setMem (setMem m₁₀ H.canoncode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int))
      H.stats 56 ((bytesOfInt 8 1).map AByte.int)) H.canonlab 0 st.lab :=
    ⟨labcs, cellsAt_of_blocks ((sapp V10 T12).blocks _ (by ne_tac)) hC₉, hla⟩
  -- `canoncode`
  have hcc10 : CellsFrom m₁₀ H.canoncode 2 (n + 2) (level + 1)
      (((List.range (level + 1)).foldl (copyAt (st.firstcode.set! (level + 1) Hex.GraphIso.Nauty.codeSentinel))
        st.canoncode).map Int.ofNat) := by
    refine ⟨liveAt_sframe hS010 hs.canoncode.2.1, by simp [foldl_copyAt_size, hccs], by omega, fun i h1 h2 => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hcell := cellsAt_cell hC₁₀ (i := j + 1) (by simp; omega)
    simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range] at hcell
    rw [get_map_ofNat _ (by simp [foldl_copyAt_size]; omega), foldl_copyAt_get, ite_eq_left ⟨by omega, by omega⟩,
      getElem!_set!_ne _ _ (show level + 1 ≠ j + 1 by omega), ← get_map_ofNat _ (by omega)]
    exact hcell
  have hcc11 := cellsFrom_store hcc10 (by omega)
    (cellsAt_store1 (v := 32767) (sg := true) (slotAt_of_live (by decide) (liveAt_sframe hS010 hs.canoncode.2.1)
        (writable_attrs hA010 (hWh _ (by simp [heapBlocks]) _)) (by omega) (Nat.dvd_mul_right 2 _))
      (by decide) (VCG.LiveAt.mono (liveAt_sframe hS010 hs.canoncode.2.1) (by omega) (Nat.dvd_refl 2)))
    (fun i _ h2 hc => CellsAt.setMem_disjoint hc (Or.inl (by simp; omega)))
    (liveAt_sframe hS011 hs.canoncode.2.1)
  have hccF : CellsFrom (setMem (setMem m₁₀ H.canoncode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int))
      H.stats 56 ((bytesOfInt 8 1).map AByte.int)) H.canoncode 2 (n + 2) (level + 2)
      ((((List.range (level + 1)).foldl (copyAt (st.firstcode.set! (level + 1) Hex.GraphIso.Nauty.codeSentinel))
        st.canoncode).set! (level + 1) Hex.GraphIso.Nauty.codeSentinel).map Int.ofNat) := by
    rw [map_set_ofNat]
    exact CellsFrom.frame T12.blocksFrame (by ne_tac) hcc11
  -- the statics
  have j1 := intAt_blocks ((sapp V3 T12).blocks _ (by ne_tac)) i1
  have j2 := intAt_blocks ((sapp V3 T12).blocks _ (by ne_tac)) i2
  have j3 := intAt_blocks ((sapp V3 T12).blocks _ (by ne_tac)) i3
  have j4 := intAt_blocks ((sapp V8 T12).blocks _ (by ne_tac)) i4
  have j5 := intAt_blocks ((sapp V8 T12).blocks _ (by ne_tac)) i5
  have j6 := intAt_blocks ((sapp V8 T12).blocks _ (by ne_tac)) i6
  have j7 := intAt_blocks ((sapp V9 T12).blocks _ (by ne_tac)) i7
  have j8 := intAt_blocks ((sapp V9 T12).blocks _ (by ne_tac)) i8
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hKF
  have hst := NautyState.frameFT (level := level) hs hap hS012.blocksFrame hS012.ptrsFrame (AttrsFrame.trans hA011
    (attrsFrame_setMem _ _ _ _)) hS012.shapeKept (Nat.le_of_eq hS012.next.symm) (by obtain ⟨_, e⟩ := hS012.rest; rw [e])
    (liveAt_sframe hS012 hs.statsLive) hfcF' hccF htcF' hflF hclF k1 k2 (by simp only [stOff]; exact hcuF) k3 k4 k5
    k8 (by simp only [stOff]; exact hmlF) k6 k7 j1 j2 j3 j4 j5 j6 j7 j8
  have hst' : NautyState NS (setMem (setMem m₁₀ H.canoncode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int))
      H.stats 56 ((bytesOfInt 8 1).map AByte.int)) { H with dfn := Defined.leafAt level } inf ctx
      (Hex.GraphIso.Nauty.firstterminal level st) := by
    obtain ⟨e1, e2, -, -, e5, e6⟩ := firstterminal_fields level st
    rw [e6, e1, e2, e5]; exact hst
  have hfrF := C.Recover.sframe_fresh hS012 hfr
  have hsc : SameChoice (setMem (setMem m₁₀ H.canoncode (2 * (level + 1)) ((bytesOfInt 2 32767).map AByte.int))
      H.stats 56 ((bytesOfInt 8 1).map AByte.int)) M₁₄ :=
    ⟨by have := congrArg Mem.ambChoice hkp'.rest; simpa using this,
      by have := congrArg Mem.ambRep hkp'.rest; simpa using this⟩
  have hdb : ∀ x ∈ dynBlocks NS n d, M₁₄.blocks x = (setMem (setMem m₁₀ H.canoncode (2 * (level + 1))
      ((bytesOfInt 2 32767).map AByte.int)) H.stats 56 ((bytesOfInt 8 1).map AByte.int)).blocks x :=
    fun x hx => hkp'.old x (by rw [hnF]; exact dynBlocks_lt hfr hslt hd x hx)
  refine hk _ M₁₄ rfl rfl (C.NautyState.keeps hst' hkp' hfrF (fun b h => hnF ▸ hlt b h) (fun b h => hnF ▸ hslt b h))
    (dynsAt_of_blocks hsc hdb (dynsAt_sframe hS012 (fun e he => dyn_notin_ft hap he) hd))
    (writes_of_blocks hdb (writes_attrs hA012 hw)) ?_ (by simpa [Cont.scopes, Mem.freeAll] using hok) hI₁₄
  refine sco_keeps (hS012.changesOnly hfr fun b hb => ?_) hkp'
  rcases List.mem_append.mp (ftW_sub b hb) with h | h
  · exact List.mem_append_left _ (List.mem_append_right _ h)
  · exact List.mem_append_right _ h
end

end LvccNautyProofs.C.FT

namespace LvccNautyProofs.Spec
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
open Hex.GraphIso.Nauty TrackerTheorems.NautyCanonIO

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`firstterminal` meets its `ASpecD`**: `FirstterminalSpec`'s Pre and
Post, the Pre extended (module documentation) by
* STAGING (lift owner afc3; FALSE in general): the literal `lab` argument,
  `args = [pb H.lab, iv level]`, and the six static heap pointer cells
  holding literal pointers, `ptrCellAt m (S.blk 0 "<x>") 0 8 = some (.blk H.<x> 0 .whole)`;
* STAGING (rule owner a12f; FALSE in general): the never-written
  `firstcode[0]` is determinate, `∃ x : Int, CellsAt m H.firstcode 0 2 true [x]`;
* interim `hstats : LiveAt m H.stats 88 8` (v17 item 19);
* interim `hlt`, `hslt` (v17 item 15).

The Post adds that `firstterminal` returns no value (`w = .void`), which a
caller's `reach_vcg_callGStmt` asks. -/
theorem firstterminalASpec_blk {L : Linked} (S : NautyLink L) {E : EnvSpec} {I W : State × List Event → Prop}
    (hI : IFits S I) (n inf : Nat) (ctx : Ctx n) (st : Search n) (H : Heap) (level : Nat) (d : Dyns) :
    ASpecD S E I W uNauty (fd uNauty "firstterminal") (fb uNauty "firstterminal") n d
      (fun args m => args = [pb H.lab, iv level] ∧ (∀ b ∈ H.g :: heapBlocks H, b < m.next) ∧
        (∀ b ∈ staticBlocks S, b < m.next) ∧
        ptrCellAt m (S.blk 0 "stats") 0 8 = some (.blk H.stats 0 .whole) ∧
        ptrCellAt m (S.blk 0 "firstcode") 0 8 = some (.blk H.firstcode 0 .whole) ∧
        ptrCellAt m (S.blk 0 "firsttc") 0 8 = some (.blk H.firsttc 0 .whole) ∧
        ptrCellAt m (S.blk 0 "firstlab") 0 8 = some (.blk H.firstlab 0 .whole) ∧
        ptrCellAt m (S.blk 0 "canonlab") 0 8 = some (.blk H.canonlab 0 .whole) ∧
        ptrCellAt m (S.blk 0 "canoncode") 0 8 = some (.blk H.canoncode 0 .whole) ∧
        Spec.LiveAt m H.stats 88 8 ∧ (∃ x : Int, Spec.CellsAt m H.firstcode 0 2 true [x]) ∧
        AllTables S m ∧ ArgsAre m args [pb H.lab, iv level] ∧ n ≤ nMax ∧ inf = n + 2 ∧ level ≤ n ∧
        st.lab.size = n ∧ st.firstlab.size = n ∧ st.canonlab.size = n ∧ st.firstcode.size = n + 2 ∧
        st.canoncode.size = n + 2 ∧ n < st.firsttc.size ∧
        H.dfn.leaf = false ∧ H.dfn.firstcode = level + 1 ∧ H.dfn.firsttc = level + 1 ∧ H.dfn.mults = 0 ∧
        NautyState S m H inf ctx st ∧ HeapApart S H ∧ DynApart S n d H)
      (fun d' _ m w M => NautyState S M { H with dfn := Defined.leafAt level } inf ctx (firstterminal level st) ∧
        DynApart S n d' H ∧ ChangesOnly m M (dynBlocks S n d ++ heapCore H ++ staticBlocks S) ∧ w = .void) := by
  obtain ⟨Kp, hIK, hKc, -⟩ := hI
  rintro log Q m stk args - hIe hok ⟨hAT, ⟨rfl, hlt, hslt, g1, g2, g3, g4, g5, g6, hstats, hfc0, -, -, hn, -, hl,
    hlab, -, -, hfcs, hccs, -, hdl, hdf, hdt, hdm, hs, hap, hda⟩, hd, hdr, hw, -⟩ hk
  have hfr : Mem.Fresh m := hok.fresh
  unfold VerifiedCC.Logic.VCG.entryState at hIe ⊢
  rw [C.FT.ft_size, C.FT.ft_names] at hIe ⊢
  refine reach_vcg_entry (xs := ["lab", "level"]) (ls := [.ptr, .int 4 true 4]) hok rfl rfl (by decide)
    ?hp hIe (fun M' _ hF hI' => ?_)
  case hp =>
    have hT : L.target = .x86_64_linux := S.target
    have hn' : level < 2 ^ 31 := by unfold nMax at hn; omega
    refine ParamsOK.consPtr ?p1 ?v1 (ParamsOK.consInt ?p2 ?x2 ?v2 ParamsOK.nil')
    case x2 => show Fits true 4 ((level : Nat) : Int); simp only [Fits, ↓reduceIte]; omega
    all_goals c_side
  obtain ⟨p, hp⟩ := C.FT.ftB.eq
  rw [hp] at hI' ⊢
  refine C.FT.ftBody S.target hIK m M' (fun b hb => hAT.2.1 b (hKc b hb)) hKc hs hap hfr hn hl hlab hfcs hccs
    hdl hdf hdt hdm hlt hslt g1 g2 g3 g4 g5 g6 hstats hfc0 hd hw hF p ?_ hI'
  intro a' M₂ hfn hu hNS hdM hwM hCO hok₂ hI₂
  refine Only.reachSame hIK only_nullStop rfl rfl hI₂ fun hI₃ => ?_
  exact hk .stop M₂ a' .void log hI₃ hfn hu (by simpa [Cont.scopes, Mem.freeAll] using hok₂)
    (by simp only [Cont.scopes, Mem.freeAll]
        exact ⟨⟨[], (List.append_nil _).symm, .nil⟩, d, hdM, ⟨hdr, fun _ _ _ _ hx => hx⟩, hwM,
          fun i e e' h1 h2 b cap h3 h4 => absurd (by rw [h1] at h2; cases h2; exact h3) h4, hNS, hda, hCO, trivial⟩)

/-- info: 'LvccNautyProofs.Spec.firstterminalASpec_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms firstterminalASpec_blk

end LvccNautyProofs.Spec

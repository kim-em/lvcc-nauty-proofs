/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.FmptnBody
import LvccNautyProofs.Model.OrbjoinLoop
import LvccNautyProofs.C.OrbjoinRules

/-!
# `orbjoin`'s body on `Reach` (nautil.c:266-286)

`orbjoinBody`: from the parameters' frame (`orbits` and `map` literal
pointers to the `int` arrays at `bo` and `bm`), every run of the body under
an invariant `I` kept by `IKeep` returns `(orbjoin o map n).2`, with the
cells of `orbits` representing `(orbjoin o map n).1`, the memory changed
only in `bo` (the Spec's v16 `ChangesOnly … [bo]`, a call frame, along the
frame's steps by `CallFrameSteps`).

* The join loop by `c_loop` on `JI` (`Model.OrbjoinLoop`'s `JInv`), its two
  `while` walks on `ChInv`; the stores `orbits[j2] = j1`, `orbits[j1] = j2`
  by `store_step` (`reach_vcg_assignLtS`).
* The compress loop on `KI` (`KInv`); its test
  `(orbits[i] = orbits[orbits[i]]) == i` by `cmp_step`, from the named
  premise `IteAsgLtRule` (`OrbjoinRules`), which needs `orbits`' block
  unshared (`hsh`).
* The return `return j1` by `FrB.ret`, `KInv.exit` giving Hex's `orbjoin`.

Built on scratch pin lvcc `0f1fbdea`.
-/

namespace LvccNautyProofs.C.Orbjoin
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs LvccNautyProofs.C.Cheap LvccNautyProofs.C.CallFrameSteps
  LvccNautyProofs.C.OrbjoinRules
open LvccNautyProofs.Spec (uNautil fd fb)
open Hex.GraphIso.Nauty
open VerifiedCC.Logic.VCG.Examples (ints_in wrapS4_nat)

c_body ojB := (fb uNautil "orbjoin").body

theorem oj_names : VCG.paramNames (fb uNautil "orbjoin") = ["orbits", "map", "n"] := by rfl

/-- The parameters' scope. -/
abbrev oS (b bo bm : BlockId) (n : Nat) : List Scope :=
  [⟨b, 3, [⟨"orbits", b, .ptr, .ptr (.blk bo 0 .whole)⟩, ⟨"map", b + 1, .ptr, .ptr (.blk bm 0 .whole)⟩,
    ⟨"n", b + 2, .int 4 true 4, .int n⟩]⟩]

/-- The activation at entry. -/
abbrev oA (b : BlockId) : Act :=
  bindFrom (Act.start uNautil (fd uNautil "orbjoin") (fb uNautil "orbjoin")) ["orbits", "map", "n"] b

/-- The cells of a Hex array of naturals. -/
abbrev cl (o : Array Nat) : List Int := o.toList.map Int.ofNat

/-- The locals' scope. -/
abbrev jS (c : BlockId) (vi v1 v2 : SV) : Scope :=
  ⟨c, 3, [⟨"i", c, .int 4 true 4, vi⟩, ⟨"j1", c + 1, .int 4 true 4, v1⟩, ⟨"j2", c + 2, .int 4 true 4, v2⟩]⟩

/-- The activation in the locals' block. -/
abbrev jA (mn Mi : BlockId) : Act := bindFrom (oA mn) ["i", "j1", "j2"] Mi

/-- The block's state at the frame's entry memory `m₀`: changed only in
`bo`, its cells representing `o`, writable and unshared. -/
def OK (m m₀ : Mem) (bo : BlockId) (n : Nat) (o : Array Nat) : Prop :=
  Spec.ChangesOnly m m₀ [bo] ∧ CellsAt m₀ bo 0 4 true (cl o) ∧ Writable m₀ bo (4 * n) ∧
    (∀ blk, m₀.blocks bo = some blk → blk.shared = false)

theorem cl_length (o : Array Nat) : (cl o).length = o.size := by simp [cl]

theorem cl_getD (o : Array Nat) (j : Nat) : (cl o).getD j 0 = (o[j]! : Int) := by
  simp only [cl, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  cases h : o.toList[j]? <;> simp_all

/-- The cells read in the frame's memory. -/
theorem cl_ints {L : Linked} {m₀ M : Mem} {A : Act} {S : List Scope} {bo : BlockId} {n : Nat} {o : Array Nat}
    (hF : Fr L m₀ A S M) (hC : CellsAt m₀ bo 0 4 true (cl o)) (hb : bo < m₀.next) (hs : o.size = n) :
    IntsAt M bo 0 4 true n (fun j => (o[j]! : Int)) := by
  have h := (hC.chain hF.base.chain hb).intsAt (Nat.lt_of_lt_of_le hb hF.base.chain.next_le)
  rw [cl_length, hs] at h
  simpa only [cl_getD] using h

theorem cl_set (o : Array Nat) (q v : Nat) : (cl o).set q (v : Int) = cl (o.set! q v) := by
  simp [cl, List.map_set]

/-- A write keeps the block unshared. -/
theorem sh_setMem {m : Mem} {b : BlockId} (h : ∀ blk, m.blocks b = some blk → blk.shared = false) (off : Nat)
    (bs : List AByte) : ∀ blk, (VerifiedCC.Logic.setMem m b off bs).blocks b = some blk → blk.shared = false := by
  intro blk hb
  rw [setMem_blocks] at hb
  simp only [ite_true, Option.map_eq_some_iff] at hb
  obtain ⟨blk', hb', rfl⟩ := hb
  simpa [Mem.setBytes] using h blk' hb'

/-- **`orbits[q] = v;`** with the cells of `orbits` at offset 0 of `bo`
representing `o`, `q` below their number, `v` an `int`: the cells
represent `o.set! q v`, by a write of 4 bytes at `4 * q`. -/
theorem store_step {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
    (hIK : VCG.IKeep I K) {log : List Event} {stk : List Frame}
    {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k' : Cont} {bo : BlockId} {sz : Nat} {o : Array Nat}
    (hF : Fr L m₀ A S M) (hC : CellsAt m₀ bo 0 4 true (cl o)) (hW : Writable m₀ bo sz)
    (hb : bo < m₀.next) (hnK : ¬ K bo) (hK : ∀ b, K b → b < m₀.next)
    {P X rhs : Ast.Expr} {pt : QualType} {cp : ValueCat} {lp : SrcPos} {sb : Bool} {t : QualType} {l : SrcPos}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {q v : Nat} (hq : q < o.size)
    (hP : ptrVal ⟨L, A⟩ M P = some (.blk bo 0 .whole)) (hX : pureVal ⟨L, A⟩ M X = some (q : Int))
    (hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd P X 4 false) pt cp lp) sb) t .lvalue l) = true)
    (hity : intTy t = true) (hacc : accessOf L.target (L.enums A.unit) t = some (.int 4 true, 4))
    (hrhs : pureVal ⟨L, A⟩ M rhs = some (v : Int)) (hv : v < 2 ^ 31)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.deref (.mk (.ptrAdd P X 4 false) pt cp lp) sb) t .lvalue l) rhs)
      ty cat loc)) k' A stk M, log))
    (h : ∀ (bs : List AByte) M', Fr L (VerifiedCC.Logic.setMem m₀ bo (4 * q) bs) A S M' →
      (∀ b, K b → b < (VerifiedCC.Logic.setMem m₀ bo (4 * q) bs).next) →
      CellsAt (VerifiedCC.Logic.setMem m₀ bo (4 * q) bs) bo 0 4 true (cl (o.set! q v)) →
      I (.stmt .null k' A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k' A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.deref (.mk (.ptrAdd P X 4 false) pt cp lp) sb) t .lvalue l) rhs)
        ty cat loc)) k' A stk M, log) := by
  have he := hF.base.chain.blocks_lt hb
  have hC3 := hC.of_blocks he
  have hW3 : Writable M bo (0 + 4 * (cl o).length) := hW.of_blocks he
  have hqm : q < (cl o).length := by rw [cl_length]; exact hq
  have hs := hC3.slotAt hW3 (Nat.le_refl _) (by decide) (Nat.dvd_zero 4) hqm
  obtain ⟨blk, hblk, hal, hobj, hsz, -⟩ := hC3.1
  rw [cl_length] at hsz
  have hloc : locVal ⟨L, A⟩ M (.mk (.deref (.mk (.ptrAdd P X 4 false) pt cp lp) sb) t .lvalue l) =
      some (.blk bo (4 * q) .whole) := by
    refine locVal_derefV ((ptrVal_ptrAdd hP hX hblk hal hobj (by omega) (by omega) (by omega)).trans ?_)
    congr 2; omega
  refine reach_vcg_assignLtS hIK hF (asgL_int hloc hvol hity hacc (by simpa using hs) hrhs) hb StoreOK.ints hnK hK
    hI ?_
  intro M' hF' hK' hI'
  refine h _ M' hF' hK' ?_ hI'
  have h1 := hC.set (i := q) hqm (v : Int)
  rw [wrapS4_nat hv, cl_set] at h1
  simpa using h1

/-- A local's read: its values agree across a write into another block,
and it reads no object of that block. -/
theorem rd_va_la_set {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} (hF : Fr L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) {bx : BlockId} (hne : s.b ≠ bx) {off : Nat} {bs : List AByte}
    {t ty : QualType} {l l' : SrcPos} {f₁ f₂ : Bool} {cat : ValueCat} :
    (∀ e₀, Sub e₀ (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l) f₁ f₂ []) ty cat l') →
      ValsAgree ⟨L, A⟩ (VerifiedCC.Logic.setMem M bx off bs) M e₀) ∧
    LoadsAvoid ⟨L, A⟩ M bx (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l) f₁ f₂ []) ty cat l') := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  exact ⟨allSub_conv (va_rdVar hok.loc (setMem_blocks_ne hne)) (allSub_var va_var),
    loadsAvoid_of (allSub_conv (la_rdVar hok.loc hne) (allSub_var (la_other (by intros; simp))))⟩

/-- **`if ((orbits[q] = e) op R) tS else eS`** (nautil.c:284) by the named
premise `IteAsgLtRule`: `e` of value `v`, an `int`, `R` pure of value `y`
reading no cell of `orbits`; the cells represent `o.set! q v`, and the
branch is the comparison's. -/
theorem cmp_step (hAsg : IteAsgLtRule) {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop}
    {K : BlockId → Prop} (hIK : VCG.IKeep I K) {log : List Event} {stk : List Frame}
    {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k' : Cont} {bo : BlockId} {sz : Nat} {o : Array Nat}
    (hF : Fr L m₀ A S M) (hC : CellsAt m₀ bo 0 4 true (cl o)) (hW : Writable m₀ bo sz)
    (hsh : ∀ blk, m₀.blocks bo = some blk → blk.shared = false)
    (hb : bo < m₀.next) (hnK : ¬ K bo) (hK : ∀ b, K b → b < m₀.next)
    {P X rhs R : Ast.Expr} {pt : QualType} {cp : ValueCat} {lp : SrcPos} {sb : Bool} {t : QualType} {l : SrcPos}
    {tyA : QualType} {catA : ValueCat} {locA : SrcPos} {op : CmpOp} {kcm : CmpKind} {fe' : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {tS eS : Stmt} {q v : Nat} {y : Int} (hq : q < o.size)
    (hP : ptrVal ⟨L, A⟩ M P = some (.blk bo 0 .whole)) (hX : pureVal ⟨L, A⟩ M X = some (q : Int))
    (hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd P X 4 false) pt cp lp) sb) t .lvalue l) = true)
    (hity : intTy t = true) (hacc : accessOf L.target (L.enums A.unit) t = some (.int 4 true, 4))
    (hrhs : pureVal ⟨L, A⟩ M rhs = some (v : Int)) (hv : v < 2 ^ 31) (hkc : cmpIsInt kcm)
    (hR : pureVal ⟨L, A⟩ M R = some y)
    (hag : ∀ bs, ∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (VerifiedCC.Logic.setMem M bo (4 * q) bs) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M bo R)
    (hI : I (.stmt (.ite (.mk (.cmp op kcm (.mk (.assign (.mk (.deref (.mk (.ptrAdd P X 4 false) pt cp lp) sb) t
      .lvalue l) rhs) tyA catA locA) R fe') ty cat loc) tS eS) k' A stk M, log))
    (h : ∀ (bs : List AByte) M', Fr L (VerifiedCC.Logic.setMem m₀ bo (4 * q) bs) A S M' →
      (∀ b, K b → b < (VerifiedCC.Logic.setMem m₀ bo (4 * q) bs).next) →
      CellsAt (VerifiedCC.Logic.setMem m₀ bo (4 * q) bs) bo 0 4 true (cl (o.set! q v)) →
      I (.stmt (if cmpRes op v y ≠ 0 then tS else eS) k' A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (if cmpRes op v y ≠ 0 then tS else eS) k' A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.ite (.mk (.cmp op kcm (.mk (.assign (.mk (.deref (.mk (.ptrAdd P X 4 false) pt cp lp) sb) t
        .lvalue l) rhs) tyA catA locA) R fe') ty cat loc) tS eS) k' A stk M, log) := by
  have he := hF.base.chain.blocks_lt hb
  have hC3 := hC.of_blocks he
  have hW3 : Writable M bo (0 + 4 * (cl o).length) := hW.of_blocks he
  have hqm : q < (cl o).length := by rw [cl_length]; exact hq
  have hs := hC3.slotAt hW3 (Nat.le_refl _) (by decide) (Nat.dvd_zero 4) hqm
  obtain ⟨blk, hblk, hal, hobj, hsz, -⟩ := hC3.1
  rw [cl_length] at hsz
  have hloc : locVal ⟨L, A⟩ M (.mk (.deref (.mk (.ptrAdd P X 4 false) pt cp lp) sb) t .lvalue l) =
      some (.blk bo (4 * q) .whole) := by
    refine locVal_derefV ((ptrVal_ptrAdd hP hX hblk hal hobj (by omega) (by omega) (by omega)).trans ?_)
    congr 2; omega
  refine hAsg hIK hF (asgL_int hloc hvol hity hacc (by simpa using hs) hrhs) hb
    (fun blk hb' => hsh blk (he ▸ hb')) hkc hR (hag _) hav hnK hK hI ?_
  intro M' hF' hK' hI'
  refine h _ M' hF' hK' ?_ hI'
  have h1 := hC.set (i := q) hqm (v : Int)
  rw [wrapS4_nat hv, cl_set] at h1
  simpa using h1

/-- The compress loop's invariant at `i`, ghost `a = ((o', j1), i)`. -/
def KI (L : Linked) (K : BlockId → Prop) (m : Mem) (bo bm : BlockId) (n : Nat) (o₁ : Array Nat) (Mi : BlockId)
    (a : (Array Nat × Nat) × Nat) (A' : Act) (M' : Mem) : Prop :=
  A' = jA m.next Mi ∧ ∃ (m₀ : Mem) (v2 : SV),
    Fr L m₀ A' (jS Mi (.int a.2) (.int a.1.2) v2 :: oS m.next bo bm n) M' ∧ (∀ b, K b → b < m₀.next) ∧
    OK m m₀ bo n a.1.1 ∧ KInv o₁ n a.1 a.2

/-- The join loop's invariant at `i`, ghost `a = (o', i)`. -/
def JI (L : Linked) (K : BlockId → Prop) (m : Mem) (bo bm : BlockId) (n : Nat) (o map : Array Nat) (Mi : BlockId)
    (a : Array Nat × Nat) (A' : Act) (M' : Mem) : Prop :=
  A' = jA m.next Mi ∧ ∃ (m₀ : Mem) (v1 v2 : SV),
    Fr L m₀ A' (jS Mi (.int a.2) v1 v2 :: oS m.next bo bm n) M' ∧ (∀ b, K b → b < m₀.next) ∧
    OK m m₀ bo n a.1 ∧ JInv o map n a.1 a.2

set_option maxHeartbeats 4000000 in
/-- **`orbjoin`'s body on `Reach`** (nautil.c:266-286): from the parameters'
frame (`orbits` a literal pointer to the cells at `bo` representing `o`,
`Desc o n`; `map` one to the `int` array at `bm`, entries below `n`), every
run of the body under an invariant `I` kept by `IKeep` returns
`(orbjoin o map n).2`, the cells at `bo` representing `(orbjoin o map n).1`,
the memory changed only in `bo`. The test at nautil.c:284 by the named
premise `IteAsgLtRule`. -/
theorem orbjoinBody {L : Linked} {E : EnvSpec} (hT : L.target = Target.x86_64_linux)
    {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : VCG.IKeep I K)
    {n : Nat} {bo bm : BlockId} {o map : Array Nat}
    (m M : Mem) (log : List Event) (stk : List Frame) (hK : ∀ b, K b → b < m.next)
    (hF : Fr L m (oA m.next) (oS m.next bo bm n) M)
    (hC : CellsAt m bo 0 4 true (cl o)) (hbo : bo < m.next) (hW : Writable m bo (4 * n))
    (hsh : ∀ blk, m.blocks bo = some blk → blk.shared = false) (hnK : ¬ K bo)
    (hmA : IntsAt m bm 0 4 true n (fun j => (map[j]! : Int))) (hbm : bm ≠ bo) (hfr : Mem.Fresh m)
    (hd : Desc o n) (hm : ∀ i, i < n → map[i]! < n) (hn : n < 2 ^ 31)
    (hk : ∀ (k : Cont) m₂ (a' : Act) (r : Int), a'.fn = fd uNautil "orbjoin" →
      Spec.ChangesOnly m (m₂.freeAll k.scopes) [bo] → MemOK (m₂.freeAll k.scopes) →
      r = ((orbjoin o map n).2 : Int) → CellsAt (m₂.freeAll k.scopes) bo 0 4 true (cl (orbjoin o map n).1) →
      I (.ret (.int r) k a' stk m₂, log) → Reach (openLTS L E) I W Q (.ret (.int r) k a' stk m₂, log))
    (hAsg : IteAsgLtRule) (hMn : m.next + 3 ≤ M.next) (p : Nat → SrcPos)
    (hI : I (.stmt (ojB.body p) (.endBlock (List.range' m.next 3) .stop) (oA m.next) stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (ojB.body p) (.endBlock (List.range' m.next 3) .stop) (oA m.next) stk M, log) := by
  c_vcg
  c_loop (JI L K m bo bm n o map M.next) (fun a => n - a.2) (o, 0)
  case start => exact ⟨rfl, m, _, _, ‹_›, hK, ⟨Spec.ChangesOnly.refl hfr _, hC, hW, hsh⟩, JInv.start hd⟩
  case pass =>
    rintro ⟨o', i⟩ A' M' ⟨rfl, m₀, v1, v2, hF₀, hK₀, ⟨hc₀, hC₀, hW₀, hsh₀⟩, hJ⟩ hI₀ ih
    simp only at hF₀ hJ
    have hb₀ : bo < m₀.next := Nat.lt_of_lt_of_le hbo hc₀.blocks.1
    have hmA₀ := ints_in hF₀ (sco_vcg hc₀) hmA hbm
    have hoA₀ := cl_ints hF₀ hC₀ hb₀ hJ.desc.1
    c_enter
    · have hrd := hJ.reads hm h
      have hne : map[i]! ≠ i := fun e => h_1 (by rw [e])
      try rw [wrapS4_nat (by omega)] at hF
      c_loop (fun (a : Nat × Nat) A₂ M₂ => A₂ = jA m.next M.next ∧
          Fr L m₀ A₂ (jS M.next (.int i) (.int a.2) v2 :: oS m.next bo bm n) M₂ ∧
          ChInv o' n (chase o' n o'[i]!) a.1 a.2) (fun a => a.2) (n, o'[i]!)
      case start => exact ⟨rfl, hF, ChInv.start hJ.desc hrd.1⟩
      case pass =>
        rintro ⟨F, j⟩ A₂ M₂ ⟨rfl, hF₂, hCh⟩ hI₂ ih₂
        simp only at hF₂ hCh
        have hoA₂ := cl_ints hF₂ hC₀ hb₀ hJ.desc.1
        have hjl := hJ.desc.lt hCh.j_lt
        have hmA₂ := ints_in hF₂ (sco_vcg hc₀) hmA hbm
        have hjn := hCh.j_lt
        c_enter
        all_goals try exact hjn
        · have hne' : o'[j]! ≠ j := fun e => h_2 (by rw [e])
          obtain ⟨hCh', hμ⟩ := hCh.step' hJ.desc hne'
          try rw [wrapS4_nat (by omega)] at hF_1
          exact ih₂ (F - 1, o'[j]!) _ _ ⟨rfl, hF_1, hCh'⟩ hμ ‹_›
        · have he' : o'[j]! = j := by exact_mod_cast h_2
          have hR := hCh.stop he'
          try rw [wrapS4_nat (by omega)] at hF_1
          c_loop (fun (a : Nat × Nat) A₂ M₂ => A₂ = jA m.next M.next ∧
            Fr L m₀ A₂ (jS M.next (.int i) (.int j) (.int a.2) :: oS m.next bo bm n) M₂ ∧
            ChInv o' n (chase o' n o'[map[i]!]!) a.1 a.2) (fun a => a.2) (n, o'[map[i]!]!)
          case start => exact ⟨rfl, hF_1, ChInv.start hJ.desc hrd.2.2⟩
          case pass =>
            rintro ⟨F₂, j₂⟩ A₃ M₃ ⟨rfl, hF₃, hCh₂⟩ hI₃ ih₃
            simp only at hF₃ hCh₂
            have hoA₃ := cl_ints hF₃ hC₀ hb₀ hJ.desc.1
            have hmA₃ := ints_in hF₃ (sco_vcg hc₀) hmA hbm
            have hjn₂ := hCh₂.j_lt
            have hjl₂ := hJ.desc.lt hCh₂.j_lt
            c_enter
            all_goals try exact hjn₂
            · have hne' : o'[j₂]! ≠ j₂ := fun e => h_3 (by rw [e])
              obtain ⟨hCh', hμ⟩ := hCh₂.step' hJ.desc hne'
              try rw [wrapS4_nat (by omega)] at hF
              exact ih₃ (F₂ - 1, o'[j₂]!) _ _ ⟨rfl, hF, hCh'⟩ hμ ‹_›
            all_goals
              have he₂ : o'[j₂]! = j₂ := by exact_mod_cast h_3
              have hR₂ := hCh₂.stop he₂
              obtain ⟨hJ', hμ⟩ := hJ.step hm h
              have hj₂ : j₂ < n := hCh₂.j_lt
              have hj₁ : j < n := hCh.j_lt
              have hi1 : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
            · unfold ojB.L278
              refine store_step hIK hF₃ hC₀ hW₀ hb₀ hnK hK₀ (q := j₂) (v := j) (by rw [hJ.desc.1]; exact hj₂)
                (by c_val) (by c_val) (by c_side) (by c_side) (by c_side) (by c_val) (by omega) ‹_› ?_
              intro bs M₄ hF₄ hK₄ hC₄ hI₄
              c_vcg
              have e : joinStep map n o' i = o'.set! j₂ j := by
                rw [joinStep_lt hne (by rw [hR, hR₂]; exact h_4), hR, hR₂]
              rw [e] at hJ'
              exact ih (o'.set! j₂ j, i + 1) _ _ ⟨rfl, _, _, _, by rw [hi1]; exact hF, hK₄,
                ⟨sco_setMem hc₀ (by simp) _ _, hC₄, hW₀.setMem _ _, sh_setMem hsh₀ _ _⟩, hJ'⟩ hμ ‹_›
            · unfold ojB.L279
              refine store_step hIK hF₃ hC₀ hW₀ hb₀ hnK hK₀ (q := j) (v := j₂) (by rw [hJ.desc.1]; exact hj₁)
                (by c_val) (by c_val) (by c_side) (by c_side) (by c_side) (by c_val) (by omega) ‹_› ?_
              intro bs M₄ hF₄ hK₄ hC₄ hI₄
              c_vcg
              have e : joinStep map n o' i = o'.set! j j₂ := by
                rw [joinStep_gt hne (by rw [hR, hR₂]; exact h_5), hR, hR₂]
              rw [e] at hJ'
              exact ih (o'.set! j j₂, i + 1) _ _ ⟨rfl, _, _, _, by rw [hi1]; exact hF, hK₄,
                ⟨sco_setMem hc₀ (by simp) _ _, hC₄, hW₀.setMem _ _, sh_setMem hsh₀ _ _⟩, hJ'⟩ hμ ‹_›
            · have e : joinStep map n o' i = o' := joinStep_eq (by rw [hR, hR₂]; omega)
              rw [e] at hJ'
              exact ih (o', i + 1) _ _ ⟨rfl, m₀, _, _, by rw [hi1]; exact hF, hK₀, ⟨hc₀, hC₀, hW₀, hsh₀⟩, hJ'⟩ hμ ‹_›
    · have he : map[i]! = i := by exact_mod_cast h_1
      obtain ⟨hJ', hμ⟩ := hJ.step hm h
      rw [joinStep_skip he] at hJ'
      exact ih (o', i + 1) _ _ ⟨rfl, m₀, v1, v2, by rw [show ((i + 1 : Nat) : Int) = (i : Int) + 1 by omega]; exact hF, hK₀,
        ⟨hc₀, hC₀, hW₀, hsh₀⟩, hJ'⟩ hμ ‹_›
    have e₁ := hJ.exit (by omega)
    simp only at e₁ hC₀
    subst e₁
    c_loop (KI L K m bo bm n ((List.range n).foldl (joinStep map n) o) M.next) (fun a => n - a.2) (((List.range n).foldl (joinStep map n) o, 0), 0)
    case start => exact ⟨rfl, m₀, _, ‹_›, hK₀, ⟨hc₀, hC₀, hW₀, hsh₀⟩, KInv.start hJ.desc⟩
    case pass =>
      rintro ⟨⟨o₂, c⟩, i⟩ A₂ M₂ ⟨rfl, m₂, v2, hF₂, hK₂, ⟨hc₂, hC₂, hW₂, hsh₂⟩, hKI⟩ hI₂ ih₂
      simp only at hF₂ hKI hC₂
      have hb₂ : bo < m₂.next := Nat.lt_of_lt_of_le hbo hc₂.blocks.1
      have hoA₂ := cl_ints hF₂ hC₂ hb₂ hKI.desc.1
      c_enter
      · obtain ⟨hr1, hr2⟩ := hKI.reads h_1
        simp only at hr1 hr2
        have hiM : M.next ≠ bo := by bomega
        have hli : look (jS M.next (.int i) (.int c) v2 :: oS m.next bo bm n) "i" =
            some ⟨"i", M.next, .int 4 true 4, .int i⟩ := by
          simp only [look, lookL, flat, jS, oS]; rfl
        unfold ojB.L284_2
        refine cmp_step hAsg hIK hF₂ hC₂ hW₂ hsh₂ hb₂ hnK hK₂ (q := i) (v := o₂[o₂[i]!]!)
          (by rw [hKI.desc.1]; exact h_1) (by c_val) (by c_val) (by c_side) (by c_side) (by c_side) ?hv (by omega)
          (by first | rfl | decide | c_side) (by c_val) (fun bs => (rd_va_la_set (off := 4 * i) (bs := bs) hF₂ hli hiM).1)
          (rd_va_la_set (off := 0) (bs := []) hF₂ hli hiM).2 ‹_› ?_
        case hv =>
          exact pv_ptrIdx (f := fun j => (o₂[j]! : Int)) (k := o₂[i]!) (by c_val) hoA₂
            (pv_ptrIdx (f := fun j => (o₂[j]! : Int)) (k := i) (by c_val) hoA₂ (by c_val) h_1 (by c_side) (by c_side)
              (by c_side)) hr1 (by c_side) (by c_side) (by c_side)
        intro bs M₄ hF₄ hK₄ hC₄ hI₄
        obtain ⟨hKI', hμ⟩ := hKI.step h_1
        have hset : (o₂.set! i o₂[o₂[i]!]!)[i]! = o₂[o₂[i]!]! :=
          getElem!_set!_self _ _ (by rw [hKI.desc.1]; exact h_1)
        have hi1 : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
        have hc1 : ((c + 1 : Nat) : Int) = (c : Int) + 1 := by omega
        have hcn := hKI.cnt
        simp only at hcn
        by_cases hv : o₂[o₂[i]!]! = i
        · have e : compressStep (o₂, c) i = (o₂.set! i o₂[o₂[i]!]!, c + 1) := by
            simp only [compressStep, hset]; simp [hv]
          have hc : cmpRes CmpOp.eq (o₂[o₂[i]!]! : Int) (i : Int) ≠ 0 := by simp [cmpRes, cmpNum, hv]
          rw [ite_eq_left hc] at *
          rw [e] at hKI'
          c_vcg
          exact ih₂ ((o₂.set! i o₂[o₂[i]!]!, c + 1), i + 1) _ _ ⟨rfl, _, v2, by rw [hi1, hc1]; exact hF_1, hK₄,
            ⟨sco_setMem hc₂ (by simp) _ _, hC₄, hW₂.setMem _ _, sh_setMem hsh₂ _ _⟩, hKI'⟩ hμ ‹_›
        · have e : compressStep (o₂, c) i = (o₂.set! i o₂[o₂[i]!]!, c) := by
            simp only [compressStep, hset]; simp [hv]
          have hc : ¬ cmpRes CmpOp.eq (o₂[o₂[i]!]! : Int) (i : Int) ≠ 0 := by simp [cmpRes, cmpNum]; omega
          rw [ite_eq_right hc] at *
          rw [e] at hKI'
          c_vcg
          exact ih₂ ((o₂.set! i o₂[o₂[i]!]!, c), i + 1) _ _ ⟨rfl, _, v2, by rw [hi1]; exact hF, hK₄,
            ⟨sco_setMem hc₂ (by simp) _ _, hC₄, hW₂.setMem _ _, sh_setMem hsh₂ _ _⟩, hKI'⟩ hμ ‹_›
      · obtain ⟨hkp, hok⟩ := FrB.ret hF₂ (k := Cont.seq [] (Cont.endBlock (List.range' M.next 3)
          (Cont.endBlock (List.range' m.next 3) Cont.stop))) (by simp [Cont.scopes, scopes, jS, oS])
        have e := hKI.exit (by omega)
        refine hk _ M₂ _ _ rfl (sco_keeps hc₂ hkp) hok (by rw [← e]) ?_ ‹_›
        rw [← e]
        exact hC₂.of_blocks (hkp.old bo hb₂)

/-- info: 'LvccNautyProofs.C.Orbjoin.orbjoinBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms orbjoinBody

end LvccNautyProofs.C.Orbjoin

import LvccNautyProofs.Spec.Start
import LvccNautyProofs.Model.NautyTop
import TrackerTheorems.VCG.ReachPtrCompound
import TrackerTheorems.VCG.Arrays
import TrackerTheorems.VCG.ReachMember
import TrackerTheorems.VCG.PtrEq
import LvccNautyProofs.C.DenseFrame

namespace LvccNautyProofs.C.DenseBody
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs LvccNautyProofs.Spec

c_body dnB := (fb uNaugraph "densenauty").body

/-- The parameters' scope, every pointer literal. -/
abbrev dS (b bg bl bpt bo bopt bst bh : BlockId) (n : Nat) : Scope :=
  ⟨b, 9, [⟨"g", b, .ptr, .ptr (.blk bg 0 .whole)⟩, ⟨"lab", b + 1, .ptr, .ptr (.blk bl 0 .whole)⟩,
    ⟨"ptn", b + 2, .ptr, .ptr (.blk bpt 0 .whole)⟩, ⟨"orbits", b + 3, .ptr, .ptr (.blk bo 0 .whole)⟩,
    ⟨"options", b + 4, .ptr, .ptr (.blk bopt 0 .whole)⟩, ⟨"stats", b + 5, .ptr, .ptr (.blk bst 0 .whole)⟩,
    ⟨"m", b + 6, .int 4 true 4, .int (mw n)⟩, ⟨"n", b + 7, .int 4 true 4, .int n⟩,
    ⟨"h", b + 8, .ptr, .ptr (.blk bh 0 .whole)⟩]⟩

/-- The locals' scope. -/
abbrev lS (c : BlockId) (i dg gi : SV) : Scope :=
  ⟨c, 3, [⟨"i", c, .int 4 true 4, i⟩, ⟨"digraph", c + 1, .int 4 true 4, dg⟩, ⟨"gi", c + 2, .ptr, gi⟩]⟩

abbrev dA (b : BlockId) : Act :=
  bindFrom (Act.start uNaugraph (fd uNaugraph "densenauty") (fb uNaugraph "densenauty"))
    ["g", "lab", "ptn", "orbits", "options", "stats", "m", "n", "h"] b

abbrev dAl (b c : BlockId) : Act := bindFrom (dA b) ["i", "digraph", "gi"] c


theorem cv_isel {X : Ctx} {m : Mem} {A B : Ast.Expr} {t₁ t₀ t₂ ty : QualType} {c₁ c₀ c₂ cat : ValueCat}
    {l₁ l₀ l₂ loc : SrcPos} {f f' g₁ g₂ : Bool} {rp : List ConvKind} {x y r : Int} {k₂ : IntKind}
    (ha : pureVal X m A = some x) (hb : pureVal X m B = some y)
    (hA : intTy A.ty = true) (hB : intTy B.ty = true) (h1 : intTy t₁ = true) (h0 : intTy t₀ = true)
    (h2 : intTy t₂ = true) (hk : t₂.ty = .int k₂) (hr : intArith .bitAnd false 64 x y = some r) :
    condVal X m (.mk (.cmp .ne (.unsigned 64) (.mk (.arith .bitAnd (.unsigned 64) A B f) t₁ c₁ l₁)
      (.mk (.conv .usualArith (.mk (.intConst 0) t₀ c₀ l₀) g₁ g₂ rp) t₂ c₂ l₂) f') ty cat loc) =
      some (if r ≠ 0 then 1 else 0) := by
  apply condVal_of_pureVal
  rcases A with ⟨_, ta, _, _⟩; rcases B with ⟨_, tb, _, _⟩
  simp only [Ast.Expr.ty] at hA hB
  simp [pureVal, cmpIsInt, arithIntOf, intConvKind, ha, hb, hA, hB, h1, h0, h2, hk, hr, Ast.Expr.ty, cmpNum, convInt,
    wrapU, wrapS]

theorem shr6 (j : Nat) : intArith .shr true 32 (j : Int) 6 = some ((j / 64 : Nat) : Int) := by
  simp [intArith]

theorem and63 (j : Nat) : intArith .bitAnd true 32 (j : Int) 63 = some ((j % 64 : Nat) : Int) := by
  simp only [intArith]
  congr 1
  have e1 : BitVec.ofInt 32 (j : Int) = BitVec.ofNat 32 j := by simp [BitVec.ofInt_natCast]
  have e2 : BitVec.ofInt 32 63 = BitVec.ofNat 32 63 := rfl
  rw [e1, e2, ite_true]
  have hn : (BitVec.ofNat 32 j &&& 63#32).toNat = j % 64 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)]
  rw [BitVec.toInt_eq_toNat_cond, hn]
  have : 2 * (j % 64) < 2 ^ 32 := by omega
  simp [this]

theorem isel_zero (w : BitVec 64) {v : Nat} (h : w.getLsbD (63 - v) = false) :
    intArith .bitAnd false 64 (w.toNat : Int) ((2 ^ (63 - v) : Nat) : Int) = some 0 := by
  simp only [intArith, Bool.false_eq_true, ite_false]
  congr 1
  have e1 : BitVec.ofInt 64 (w.toNat : Int) = w := by simp [BitVec.ofInt_natCast]
  have e2 : BitVec.ofInt 64 (((2 ^ (63 - v) : Nat)) : Int) = BitVec.twoPow 64 (63 - v) := by
    rw [BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_twoPow]
  rw [e1, e2, BitVec.and_twoPow, h]
  simp

theorem pv_arith {X : Ctx} {m : Mem} {o : ArithOp} {kd : ArithKind} {a b' : Ast.Expr} {t : QualType} {c : ValueCat}
    {l : SrcPos} {f : Bool} {x y : Int} {sg : Bool} {w : Nat}
    (ha : pureVal X m a = some x) (hb : pureVal X m b' = some y) (hA : intTy a.ty = true) (hB : intTy b'.ty = true)
    (hk : arithIntOf kd = some (sg, w)) :
    pureVal X m (.mk (.arith o kd a b' f) t c l) = intArith o sg w x y := by
  rcases a with ⟨_, ta, _, _⟩; rcases b' with ⟨_, tb, _, _⟩
  simp only [Ast.Expr.ty] at hA hB
  simp [pureVal, Ast.Expr.ty, hA, hB, ha, hb, hk]

/-- The extent of `bit`'s decay (`const setword bit[64]`). -/
theorem decay_bit {L : Linked} {a : Act} {m : Mem} (hT : L.target = .x86_64_linux) (l : SrcPos) :
    decayExtent L a m (.mk (.var (.global "bit")) dnB.ty17 .lvalue l) = (0, 8) := by
  rw [decayExtent_arrayVar rfl]
  have e := arrayExtent_int (T := L.target) (P := L.prog a.unit) (k := .ulong) (q := { const := true })
    (an := some "setword") (n := 64) (sz := 8) (al := 8) (by rw [hT]; rfl) (by rw [hT]; rfl)
  simp only [QualType.ty, QualType.quals] at e ⊢
  rw [e]; rfl

theorem IntsAt.take {m : Mem} {b : BlockId} {off n : Nat} {sg : Bool} {len len' : Nat} {f : Nat → Int}
    (h : VCG.IntsAt m b off n sg len f) (hl : len' ≤ len) : VCG.IntsAt m b off n sg len' f := by
  obtain ⟨hlt, ⟨blk, hb, ha, ho, hs⟩, hc⟩ := h
  refine ⟨hlt, ⟨blk, hb, ha, ho, ?_⟩, fun i hi => hc i (by omega)⟩
  have := Nat.mul_le_mul_left n hl; omega

/-- **`options->f`, an `int` member through the parameter `options`**,
read in the frame from the caller's block `ob` (below the frame's entry
memory's `next`, so the frame's memory agrees on it). -/
theorem pv_optInt {heap : Bool} {L : Linked} {m₀ M : Mem} {A : Act} {S : List Scope}
    (hF : FrB heap L m₀ A S M)
    (hu : L.units[A.unit]? = some TrackerTheorems.NautyCanonIO.naugraph) {sl : Slot} (hl : look S "options" = some sl)
    (hlay : sl.lay = .ptr) {ob : BlockId} (hv : sl.v = .ptr (.blk ob 0 .whole)) {tp : QualType}
    (hlo : LayOK L A tp .ptr) (hob : ob < m₀.next) (hL : LiveObj m₀ ob 128) {i o : Nat}
    (hmo : (memberOf (L.comps A.unit) 40 i).map Member.offset = some o) (ho : o ≤ 128) {w : Int}
    (hc : IntAt m₀ ob o w) {t dt t' : QualType} (ht : intTy t = true)
    (hacc : accessOf L.target (L.enums A.unit) t = some (.int 4 true, 4))
    {sb f₁ f₂ : Bool} {rp : List ConvKind} {cat c' : ValueCat} {l₀ l₁ l₂ l l' : SrcPos}
    (hvf : volFree ⟨L, A⟩ (.mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.local "options")) tp .lvalue l₀)
      false false []) tp c' l₁) sb) dt .lvalue l₂) 40 i) t .lvalue l) = true) :
    pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.member (.mk (.deref (.mk (.conv .lvalue
      (.mk (.var (.local "options")) tp .lvalue l₀) false false []) tp c' l₁) sb) dt .lvalue l₂) 40 i) t .lvalue l)
      f₁ f₂ rp) t' cat l') = some w := by
  have he := hF.base.chain.blocks_lt hob
  obtain ⟨mb, hmb, rfl⟩ : ∃ mb, memberOf (L.comps A.unit) 40 i = some mb ∧ mb.offset = o := by
    cases h : memberOf (L.comps A.unit) 40 i with
    | none => rw [h] at hmo; cases hmo
    | some mb => rw [h] at hmo; exact ⟨mb, rfl, Option.some.inj hmo⟩
  obtain ⟨blk, hb, h1, h2, h3⟩ := hL
  have hpe := hF.ptrVal hl hlay hv hlo (l₁ := l₀) (l₂ := l₁) (f₁ := false) (f₂ := false) (rp := []) (c := c') (t' := tp)
  have hadd : (addPtr M (.blk ob 0 .whole) 128).isSome := by simp [addPtr, he, hb, h1, h2]; omega
  have hsz : compSize (L.comps A.unit) 40 = some 128 := by unfold Linked.comps; rw [hu]; rfl
  have hlv := locVal_memberDeref (t := t) (l := l) (dt := dt) (l₀ := l₂) (sb := sb) hpe hmb hsz ho hadd
  simp only [Nat.zero_add] at hlv
  refine pv_memberInt hlv ht hvf hacc ?_
  have := hc.2 0 (by simp)
  simpa [cellValAt_eqB he] using this

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {stk : List Frame}


/-- The locals in the self-loop scan at row `j`. -/
abbrev scanS (b c bg bl bpt bo bopt bst bh : BlockId) (n j : Nat) : List Scope :=
  [lS c (.int j) (.int 0) (.ptr (.blk bg (8 * (TrackerTheorems.Graphs.words n * j)) .whole)),
    dS b bg bl bpt bo bopt bst bh n]

set_option maxHeartbeats 4000000 in
/-- **`if (ISELEMENT(gi,i)) break;`** (naugraph.c:665) at row `j`: the word
`j / 64` of row `j` (at `gi`, `IntsAt`) has bit `63 - j % 64` clear, so the
test is false and the pass goes on. -/
theorem reach_665 (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K) {n j : Nat}
    {bg bl bpt bo bopt bst bh : BlockId} {m₁ M : Mem} {b c : BlockId} {kk : Cont} (p : Nat → SrcPos)
    (hK : ∀ b, K b → b < m₁.next) (hF : FrB heap L m₁ (dAl b c) (scanS b c bg bl bpt bo bopt bst bh n j) M)
    (hu : L.units[uNaugraph]? = some TrackerTheorems.NautyCanonIO.naugraph) (hj : j < n)
    (hnM : n ≤ TrackerTheorems.NautyCanonIO.nMax) {gf : Nat → Int}
    (hGj : VCG.IntsAt M bg (8 * (TrackerTheorems.Graphs.words n * j)) 8 false (TrackerTheorems.Graphs.words n)
      (fun k => gf (k + TrackerTheorems.Graphs.words n * j)))
    {bitb : BlockId} (hres : L.resolve uNaugraph "bit" = some bitb)
    (hBit : VCG.IntsAt M bitb 0 8 false 64 (fun i => ((2 ^ (63 - i) : Nat) : Int)))
    (hBal : ∀ blk, M.blocks bitb = some blk → VerifiedCC.Logic.BlkAligned blk 8)
    {wd : BitVec 64} (hwd : gf (j / 64 + TrackerTheorems.Graphs.words n * j) = (wd.toNat : Int))
    (hnl : wd.getLsbD (63 - j % 64) = false)
    (hI : I (.stmt (dnB.L665 p) kk (dAl b c) stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₁ cs) (dAl b c) (scanS b c bg bl bpt bo bopt bst bh n j) M' →
      (∀ b, K b → b < (addCons m₁ cs).next) → I (.stmt .null kk (dAl b c) stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null kk (dAl b c) stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (dnB.L665 p) kk (dAl b c) stk M, log) := by
  have hnM' := hnM; unfold TrackerTheorems.NautyCanonIO.nMax at hnM'
  have hw : j / 64 < TrackerTheorems.Graphs.words n := by
    unfold TrackerTheorems.Graphs.words; omega
  have hlo4 : LayOK L (dAl b c) dnB.ty4 (.int 4 true 4) := ⟨rfl, by rw [hT]; rfl⟩
  have hlop : LayOK L (dAl b c) dnB.ty15 .ptr := ⟨rfl, by rw [hT]; rfl⟩
  have hi : ∀ l₁ l₂, pureVal ⟨L, dAl b c⟩ M (.mk (.conv .lvalue (.mk (.var (.local "i")) dnB.ty4 .lvalue l₁)
      false false []) dnB.ty4 .rvalue l₂) = some (j : Int) := fun l₁ l₂ =>
    hF.pureVal (x := "i") (by rfl) rfl rfl hlo4
  have hgi := hF.ptrVal (x := "gi") (by rfl) rfl rfl hlop (l₁ := p 50) (l₂ := p 51) (f₁ := false) (f₂ := false)
    (rp := []) (c := .rvalue) (t' := dnB.ty15)
  have hsh := pv_arith (o := .shr) (kd := .signed 32) (t := dnB.ty4) (c := .rvalue) (l := p 55) (f := false)
    (hi (p 52) (p 53)) (show pureVal ⟨L, dAl b c⟩ M (.mk (.intConst 6) dnB.ty4 .rvalue (p 54)) = some 6 from rfl)
    rfl rfl rfl
  rw [shr6] at hsh
  have hand := pv_arith (o := .bitAnd) (kd := .signed 32) (t := dnB.ty4) (c := .rvalue) (l := p 64) (f := false)
    (hi (p 61) (p 62)) (show pureVal ⟨L, dAl b c⟩ M (.mk (.intConst 63) dnB.ty4 .rvalue (p 63)) = some 63 from rfl)
    rfl rfl rfl
  rw [and63] at hand
  have hX := pv_ptrIdx (sb := true) (t := dnB.ty16) (ty := dnB.ty16) (cat' := .rvalue) (l' := p 57) (l'' := p 58)
    (f₁ := false) (f₂ := false) (rp := []) (pt := dnB.ty15) (cat := .rvalue) (l := p 56) hgi hGj hsh hw rfl
    (by simp [volFree, namedObj, ptrObj, pendAcc]) (by rw [hT]; rfl)
  have hY := pv_globIdx (X := ⟨L, dAl b c⟩) (m := M) (s := "bit") (t := dnB.ty17) (pt := dnB.ty18) (pt' := dnB.ty18)
    (el := dnB.ty19) (ty := dnB.ty20) (cat := .rvalue) (l := p 59) (l₁ := p 60) (l₂ := p 65) (l₃ := p 66) (l₄ := p 67)
    (f₁ := false) (f₂ := false) (f₃ := false) (f₄ := false) (rp₂ := []) (rp := []) (sb := true)
    (len := .fixed 64) (q := {}) (an := none) (k := j % 64)
    hu hres hBit rfl rfl rfl rfl rfl (decay_bit hT _) hBal hand (Nat.mod_lt _ (by decide)) rfl (by rw [hT]; rfl)
  rw [hwd] at hX
  unfold dnB.L665 at hI ⊢
  refine reach_vcg_iteC hIK hF (x := 0) ?_ hK hI (fun _ _ _ _ h0 => absurd rfl h0) (fun cs M' hF' hK' _ hI' => h cs M' hF' hK' hI')
  rw [cv_isel hX hY rfl rfl rfl rfl rfl rfl (isel_zero wd hnl)]
  rfl

theorem convInt_int' {L : Linked} (hT : L.target = Target.x86_64_linux) {x : Int} (h0 : -2 ^ 31 ≤ x)
    (h1 : x < 2 ^ 31) : convInt L.target .int x = x := by
  have hw : L.target.intWidth .int = 32 := by rw [hT]; rfl
  exact convInt_signed (by decide) (by rw [hT]; rfl) (by rw [hw]; decide) (by rw [hw]; simpa using h0)
    (by rw [hw]; simpa using h1)

theorem isAlive_blocks {m m' : Mem} {b : BlockId} (he : m'.blocks b = m.blocks b) (h : m.isAlive b) :
    m'.isAlive b := by
  unfold Mem.isAlive at h ⊢; rw [he]; exact h

/-- **A pointer member through a pointer** (`p->f`), the pointer `p`
reading as the start of a live object of the composite's size
(`LvccNautyProofs.C.PtrTests.pv_derefMember`, for any frame). -/
theorem pv_derefMember {A : Act} {M : Mem} {e : Ast.Expr} {ob : BlockId}
    (hpe : VerifiedCC.Logic.ptrVal ⟨L, A⟩ M e = some (.blk ob 0 .whole))
    {c : CompositeId} {i o sz : Nat}
    (hmo : (memberOf (L.comps A.unit) c i).map Member.offset = some o)
    (hsz : compSize (L.comps A.unit) c = some sz) (hle : o ≤ sz) (hL : LiveObj M ob sz) {q : Ptr}
    (hp : PtrAt M ob o q) {t dt : QualType} (htp : ptrTy t = true) {ch : Chunk}
    (ha : accessOf L.target (L.enums A.unit) t = some (ch, 8)) (hch : ch = .ptr ∨ ch = .fnPtr)
    {sb : Bool} {l₀ l l' : SrcPos} {f₁ f₂ : Bool} {rp : List ConvKind} {t' : QualType} {cat : ValueCat}
    (hv : volFree ⟨L, A⟩ (.mk (.member (.mk (.deref e sb) dt .lvalue l₀) c i) t .lvalue l) = true) :
    VerifiedCC.Logic.ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.member (.mk (.deref e sb) dt .lvalue l₀) c i) t .lvalue l)
      f₁ f₂ rp) t' cat l') = some q := by
  obtain ⟨mb, hmb, rfl⟩ : ∃ mb, memberOf (L.comps A.unit) c i = some mb ∧ mb.offset = o := by
    cases h : memberOf (L.comps A.unit) c i with
    | none => rw [h] at hmo; cases hmo
    | some mb => rw [h] at hmo; exact ⟨mb, rfl, Option.some.inj hmo⟩
  obtain ⟨blk, hb, h1, h2, h3⟩ := hL
  have hadd : (addPtr M (.blk ob 0 .whole) sz).isSome := by simp [addPtr, hb, h1, h2]; omega
  have hl := locVal_memberDeref (t := t) (l := l) (dt := dt) (l₀ := l₀) (sb := sb) hpe hmb hsz hle hadd
  simp only [Nat.zero_add] at hl
  exact pv_memberPtr hl htp hv ha hch hp

/-- The locals at the end of the scan. -/
abbrev headS (b c bg bl bpt bo bopt bst bh : BlockId) (n : Nat) : List Scope := scanS b c bg bl bpt bo bopt bst bh n n

set_option maxHeartbeats 8000000 in
/-- **naugraph.c:655-667**, from the test of `options->dispatch` to
`DYNALLOC1`: the test is false (`CanonOpts`' `&dispatch_graph`),
`digraph = options->digraph` reads 0, and the self-loop scan runs to
`i = n` (no row has its own bit, `hrow`), so `options->digraph` is not
set. The frame's entry memory gains only observations (`addCons`). -/
theorem reach_head (hT : L.target = Target.x86_64_linux) (hIK : VCG.IKeep I K)
    {n : Nat} {bg bl bpt bo bopt bst bh : BlockId} {m₀ M : Mem} {b c : BlockId} {kk : Cont} (p : Nat → SrcPos)
    (hK : ∀ b, K b → b < m₀.next)
    (hF : FrB heap L m₀ (dAl b c) [lS c .undef .undef .undef, dS b bg bl bpt bo bopt bst bh n] M)
    (hu : L.units[uNaugraph]? = some TrackerTheorems.NautyCanonIO.naugraph)
    (hob : bopt < m₀.next) (hL : LiveObj m₀ bopt 128) {dg : BlockId} (hdp : PtrAt m₀ bopt 104 (.blk dg 0 .whole))
    (hrdg : L.resolve uNaugraph "dispatch_graph" = some dg) (hda : m₀.isAlive dg) (hdb : dg < m₀.next)
    (hdig : IntAt m₀ bopt 4 0)
    (hn1 : 1 ≤ n) (hnM : n ≤ TrackerTheorems.NautyCanonIO.nMax) {gf : Nat → Int}
    (hG : VCG.IntsAt m₀ bg 0 8 false (TrackerTheorems.Graphs.words n * n) gf)
    (hrow : ∀ j, j < n → ∃ wd : BitVec 64, gf (j / 64 + TrackerTheorems.Graphs.words n * j) = (wd.toNat : Int) ∧
      wd.getLsbD (63 - j % 64) = false)
    {bitb : BlockId} (hres : L.resolve uNaugraph "bit" = some bitb)
    (hBit : VCG.IntsAt m₀ bitb 0 8 false 64 (fun i => ((2 ^ (63 - i) : Nat) : Int)))
    (hBal : ∀ blk, m₀.blocks bitb = some blk → VerifiedCC.Logic.BlkAligned blk 8)
    (hI : I (.stmt (dnB.L655 p) (.seq [dnB.L661 p, dnB.L662 p, dnB.L673_8 p, .null, dnB.L676 p, dnB.L677 p] kk)
      (dAl b c) stk M, log))
    (h : ∀ m₁ M', (∀ b, K b → b < m₁.next) → m₁.next = m₀.next → m₁.blocks = m₀.blocks →
      LvccNautyProofs.C.DenseFrame.Moves m₀ m₁ →
      FrB heap L m₁ (dAl b c) (headS b c bg bl bpt bo bopt bst bh n) M' →
      I (.stmt (dnB.L673_8 p) (.seq [.null, dnB.L676 p, dnB.L677 p] kk) (dAl b c) stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (dnB.L673_8 p) (.seq [.null, dnB.L676 p, dnB.L677 p] kk) (dAl b c) stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (dnB.L655 p) (.seq [dnB.L661 p, dnB.L662 p, dnB.L673_8 p, .null, dnB.L676 p, dnB.L677 p] kk)
        (dAl b c) stk M, log) := by
  have hlop : LayOK L (dAl b c) dnB.ty0 .ptr := ⟨rfl, by rw [hT]; rfl⟩
  have hu' : L.units[(dAl b c).unit]? = some TrackerTheorems.NautyCanonIO.naugraph := hu
  have hrdg' : L.resolve (dAl b c).unit "dispatch_graph" = some dg := hrdg
  have hres' : L.resolve (dAl b c).unit "bit" = some bitb := hres
  -- 655
  have he := hF.base.chain.blocks_lt hob
  have hL' : LiveObj M bopt 128 := by
    obtain ⟨blk, hb, h1, h2, h3⟩ := hL; exact ⟨blk, he.trans hb, h1, h2, h3⟩
  have hp' : PtrAt M bopt 104 (.blk dg 0 .whole) := by
    unfold PtrAt at hdp ⊢; unfold ptrCellAt at hdp ⊢; rw [he]; exact hdp
  unfold dnB.L655 at hI ⊢
  have hpo := hF.ptrVal (x := "options") (by rfl) rfl rfl hlop (l₁ := p 0) (l₂ := p 1) (f₁ := false) (f₂ := false)
    (rp := []) (c := .rvalue) (t' := dnB.ty0)
  refine reach_vcg_iteC hIK hF (x := 0) ?_ hK hI (fun _ _ _ _ h0 => absurd rfl h0) ?_
  · refine (cv_ptrNe (pv_derefMember hpo (by unfold Linked.comps; rw [hu']; rfl) (by unfold Linked.comps; rw [hu']; rfl)
      (by omega) hL' hp' rfl (by rw [hT]; rfl) (.inl rfl) (by simp [volFree, namedObj, ptrObj, pendAcc, Linked.comps, hu']))
      (show VerifiedCC.Logic.ptrVal _ _ _ = _ by simp only [VerifiedCC.Logic.ptrVal, locVal, refBlock, hrdg']; rfl)
      (pe_same (isAlive_blocks (hF.base.chain.blocks_lt hdb) hda))).trans ?_
    simp
  intro cs M₁ hF₁ hK₁ _ hI₁
  refine reach_nullSeq hIK hI₁ fun hI₁ => ?_
  -- 661
  have hob₁ : bopt < (addCons m₀ cs).next := hob
  unfold dnB.L661 at hI₁ ⊢
  refine reach_vcg_assign hIK hF₁ (x := "digraph") (by rfl) rfl ⟨rfl, by rw [hT]; rfl⟩
    (pv_optInt hF₁ hu' (by rfl) rfl rfl hlop hob₁ hL (i := 1) (o := 4)
      (by unfold Linked.comps; rw [hu']; rfl) (by omega) hdig rfl (by rw [hT]; rfl)
      (by simp [volFree, namedObj, ptrObj, pendAcc, Linked.comps, hu'])) rfl hK₁ hI₁ ?_
  intro M₂ hF₂ hI₂
  c_vcg
  case h.ht.h.h.h.h.h.h =>
    c_loop (fun (j : Nat) A' M'' => A' = dAl b c ∧ j ≤ n ∧ ∃ m₁ : Mem, (∀ b, K b → b < m₁.next) ∧
      m₁.next = m₀.next ∧ m₁.blocks = m₀.blocks ∧ LvccNautyProofs.C.DenseFrame.Moves m₀ m₁ ∧
      FrB heap L m₁ A' (scanS b c bg bl bpt bo bopt bst bh n j) M'') (fun j => n - j) 0
    case start => exact ⟨rfl, Nat.zero_le _, _, hK₁, rfl, rfl, LvccNautyProofs.C.DenseFrame.Moves.addCons m₀ cs,
      by simpa using ‹FrB heap L (addCons m₀ cs) _ _ _›⟩
    case pass =>
      rintro j A' M'' ⟨rfl, hj, m₁, hK₂, hn₂, hb₂, hmv₂, hF₃⟩ hI₃ ih
      c_enter
      case ht =>
        have hjn : j < n := by assumption
        have hG₁ : VCG.IntsAt m₁ bg 0 8 false (TrackerTheorems.Graphs.words n * n) gf :=
          hG.of_blocks (by rw [hn₂]; exact Nat.le_refl _) (by rw [hb₂])
        have hGj := (IntsAt.ofFr hF₃ hG₁).shift (j := TrackerTheorems.Graphs.words n * j)
          (Nat.mul_le_mul_left _ hj)
        simp only [Nat.zero_add] at hGj
        have hGj' := IntsAt.take hGj (len' := TrackerTheorems.Graphs.words n)
          (by rw [← Nat.mul_sub]; exact Nat.le_mul_of_pos_right _ (by omega))
        have hBit₁ : VCG.IntsAt m₁ bitb 0 8 false 64 (fun i => ((2 ^ (63 - i) : Nat) : Int)) :=
          hBit.of_blocks (by rw [hn₂]; exact Nat.le_refl _) (by rw [hb₂])
        have hBal₁ : ∀ blk, M''.blocks bitb = some blk → VerifiedCC.Logic.BlkAligned blk 8 := by
          intro blk hb; rw [hF₃.base.chain.blocks_lt hBit₁.lt, hb₂] at hb; exact hBal blk hb
        obtain ⟨wd, hwd, hnl⟩ := hrow j hjn
        refine reach_665 hT hIK p hK₂ hF₃ hu hjn hnM hGj' hres (IntsAt.ofFr hF₃ hBit₁) hBal₁ hwd hnl ‹_› ?_
        intro cs' M₃ hF₄ hK₄ hI₄
        have hnM' := hnM; unfold TrackerTheorems.NautyCanonIO.nMax at hnM'
        have hcj : convInt L.target IntKind.int (j : Int) = j := convInt_int' hT (by omega) (by omega)
        have hGj₄ := IntsAt.ofFr hF₄ ((hG₁.shift (j := TrackerTheorems.Graphs.words n * j)
          (Nat.mul_le_mul_left _ hj)).of_blocks (Nat.le_refl _) rfl)
        simp only [Nat.zero_add] at hGj₄
        have hwle : TrackerTheorems.Graphs.words n ≤ TrackerTheorems.Graphs.words n * n -
            TrackerTheorems.Graphs.words n * j := by
          rw [← Nat.mul_sub]; exact Nat.le_mul_of_pos_right _ (by omega)
        have hadd := hGj₄.addPtr (y := mw n) (by unfold mw; omega) (by unfold mw; omega) .whole
        c_vcg
        all_goals first
          | exact ⟨rfl, by rw [hT]; rfl⟩
          | (rw [hcj]; omega)
          | exact hadd
          | skip
        have hF₅ : FrB heap L (addCons m₁ cs') (dAl b c) _ _ := hF
        have hI₅ : I _ := hI_10
        have e2 : (((8 * (TrackerTheorems.Graphs.words n * j) : Nat) : Int) + cpdBy false (mw n) 8).toNat =
            8 * (TrackerTheorems.Graphs.words n * (j + 1)) := by
          unfold cpdBy mw; simp only [Bool.false_eq_true, ite_false]; rw [Nat.mul_succ]; push_cast; omega
        rw [e2] at hF₅
        refine ih (j + 1) _ _ ⟨rfl, hjn, addCons m₁ cs', hK₄, hn₂, hb₂,
          hmv₂.trans (LvccNautyProofs.C.DenseFrame.Moves.addCons m₁ cs'), ?_⟩ (by omega) hI₅
        simpa [scanS, lS, dS] using hF₅
      all_goals first
        | exact ⟨rfl, by rw [hT]; rfl⟩
        | omega
        | skip
      obtain rfl : j = n := by omega
      exact h m₁ M'' hK₂ hn₂ hb₂ hmv₂ hF₃ (by assumption)
  all_goals first
    | exact ⟨rfl, by rw [hT]; rfl⟩
    | exact absurd (by decide) ‹¬wrapInt true 4 0 = 0›
end
end LvccNautyProofs.C.DenseBody

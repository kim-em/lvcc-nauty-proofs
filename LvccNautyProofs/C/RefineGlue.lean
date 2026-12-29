/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.Refine206B1
import TrackerTheorems.VCG.ReachEngines
import TrackerTheorems.VCG.ReachIncCmp
import TrackerTheorems.VCG.CallLibc

/-!
# refine's loop heads (naugraph.c:268, 274, 279; inventory item 6, untrusted)

    268, 279:  for (c1 = m; --c1 >= 0;)
    274:       while (++i <= cell2)

Nauty-side compositions of the pinned rules, after `reach_whileInc`
(ReachIncCmp.lean:69) and `reach_vcg_iteInc` (ReachEngines.lean:115):

* `reach_forInc`: a `for` whose condition is `I op c`, `I` a `++`/`--`,
  `c` a constant: `only_forS`, `reach_cmpInc`, `only_forV`;
* `reach_vcg_forInc`: the same over the frame `FrB heap`, `I` on an integer
  slot (`FrB.store`);
* `reach_vcg_whileIncV`: a `while` whose condition is `I op R`, `R` pure,
  over the frame: `only_whileS`, `reach_cmpIncV`, `only_whileV`, `FrB.store`;
* `reach_L268_2`, `reach_L279_2`, `reach_L274`: the three heads of refine's
  body (`rfB`, the frontend's tree), the slot a 32-bit `int`, the
  arithmetic computed: the loop goes on iff `1 ≤ c1` (with `c1 - 1`
  stored), resp. `i + 1 ≤ cell2` (with `i + 1` stored).

No seam: every rule used is on the pin.
-/

namespace LvccNautyProofs.C.RefineGlue

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run LvccNautyProofs.C.Refine206B1

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}

/-- **A `for` loop's test on `I op c`**, split on its value; the loop goes on
with the new value of `I`'s variable stored, its block not protected
(`reach_whileInc`'s twin for `for`). -/
theorem reach_forInc (hIK : IKeep I K) {a : Act} {m : Mem} {lhs : Ast.Expr} {inc pre fe fe' : Bool}
    {k : ArithKind} {ct : QualType} {b n : Nat} {s : Bool} {al : Nat} {x r : Int} {kl : IntKind} {o : CmpOp}
    {kc : CmpKind} {c : Int} {tyI tyC ty : QualType} {catI catC cat : ValueCat} {locI locC loc : SrcPos}
    (ha : Inc ⟨L, a⟩ m lhs inc k ct b n s al x r kl) (hk : cmpIsInt kc) {st : Option Ast.Expr} {body : Stmt}
    {i : ForInit} {kc' : Cont} {stk : List Frame} (hK : ¬ K b)
    (hI : I (.stmt (.for (some (.mk (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI)
      (.mk (.intConst c) tyC catC locC) fe') ty cat loc)) st body i) kc' a stk m, log))
    (ht : cmpRes o (incVal L.target pre kl x r) c ≠ 0 →
      I (.stmt body (.loopFor (some (.mk (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI)
        (.mk (.intConst c) tyC catC locC) fe') ty cat loc)) st body i kc') a stk
        (storeMem m b n (convInt L.target kl r)), log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopFor (some (.mk (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI
        catI locI) (.mk (.intConst c) tyC catC locC) fe') ty cat loc)) st body i kc') a stk
        (storeMem m b n (convInt L.target kl r)), log))
    (hf : cmpRes o (incVal L.target pre kl x r) c = 0 →
      I (.stmt .null kc' a stk (storeMem m b n (convInt L.target kl r)), log) →
      Reach (openLTS L E) I W Q (.stmt .null kc' a stk (storeMem m b n (convInt L.target kl r)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.for (some (.mk (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI)
      (.mk (.intConst c) tyC catC locC) fe') ty cat loc)) st body i) kc' a stk m, log) := by
  refine Only.reachSame hIK only_forS rfl rfl hI fun hI₀ =>
    reach_cmpInc hIK ha hk notAsm_forCond hK hI₀ fun fp hI₁ => ?_
  by_cases hx : cmpRes o (incVal L.target pre kl x r) c = 0
  · have ho := only_forV (L := L) (E := E) (log := log) (x := cmpRes o (incVal L.target pre kl x r) c) (fp := fp)
      (c := some (.mk (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI) (.mk (.intConst c) tyC catC locC)
        fe') ty cat loc)) (st := st) (body := body) (i := i) (k := kc') (a := a) (stk := stk)
      (m := storeMem m b n (convInt L.target kl r))
    rw [ite_eq_right (fun h => h hx)] at ho
    exact Only.reachSame hIK ho rfl rfl hI₁ (hf hx)
  · have ho := only_forV (L := L) (E := E) (log := log) (x := cmpRes o (incVal L.target pre kl x r) c) (fp := fp)
      (c := some (.mk (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI) (.mk (.intConst c) tyC catC locC)
        fe') ty cat loc)) (st := st) (body := body) (i := i) (k := kc') (a := a) (stk := stk)
      (m := storeMem m b n (convInt L.target kl r))
    rw [ite_eq_left hx] at ho
    exact Only.reachSame hIK ho rfl rfl hI₁ (ht hx)

end

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`for (…; x' op c; st) body`** for an integer slot `x`, `x'` one of
`++x`, `--x`, `x++`, `x--`, `c` a constant (`reach_vcg_iteInc`'s premises,
`R` the constant): the body, or the loop's end, from the memory with the
updated `x`. -/
theorem reach_vcg_forInc (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType} {l : SrcPos}
    (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool} {kd : ArithKind}
    {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int} (hct : ct.ty = .int kc)
    (hkd : arithIntOf kd = some (sg', w)) {z' : Int} (hzc : convInt L.target kc z = z')
    (har : intArith (if inc then .add else .sub) sg' w z' 1 = some r) {r' : Int} (hrc : convInt L.target kl r = r')
    {tyI : QualType} {catI : ValueCat} {locI : SrcPos} {o : CmpOp} {kcm : CmpKind} {c : Int} {tyC : QualType}
    {catC : ValueCat} {locC : SrcPos} {fe' : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hkc : cmpIsInt kcm) {v' : Int} (hw : wrapInt sg n r' = v') {st : Option Ast.Expr} {body : Stmt} {i : ForInit}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.for (some (.mk (.cmp o kcm (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe)
      tyI catI locI) (.mk (.intConst c) tyC catC locC) fe') ty cat loc)) st body i) k A stk M, log))
    (ht : cmpRes o (if pre then r' else z) c ≠ 0 → ∀ M', FrB heap L m₀ A (upd S x (.int v')) M' → KeptOut [s.b] M M' →
      I (.stmt body (.loopFor (some (.mk (.cmp o kcm (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe)
        tyI catI locI) (.mk (.intConst c) tyC catC locC) fe') ty cat loc)) st body i k) A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopFor (some (.mk (.cmp o kcm (.mk (.incDec pre inc
        (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) (.mk (.intConst c) tyC catC locC) fe') ty cat loc))
        st body i k) A stk M', log))
    (hf : cmpRes o (if pre then r' else z) c = 0 → ∀ M', FrB heap L m₀ A (upd S x (.int v')) M' → KeptOut [s.b] M M' →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.for (some (.mk (.cmp o kcm (.mk (.incDec pre inc (.mk (.var (.local x)) t
      .lvalue l) kd ct fe) tyI catI locI) (.mk (.intConst c) tyC catC locC) fe') ty cat loc)) st body i) k A stk M,
      log) := by
  subst hzc hrc
  have hnk := hF.notK hK hl
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  have hF' := hw ▸ hF.store hl hlay (convInt L.target kl r)
  exact reach_forInc hIK ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩
    hkc hnk hI (fun hz => ht hz _ hF' (keptOut_storeMem _ _ _ _)) (fun hz => hf hz _ hF' (keptOut_storeMem _ _ _ _))

/-- **`while (x' op R) body`** for an integer slot `x`, `x'` one of `++x`,
`--x`, `x++`, `x--`, and a pure `R` whose reads avoid `x`'s block, of the
same values once `x` is stored (`reach_vcg_iteInc`'s premises): the body,
or the loop's end, from the memory with the updated `x`. -/
theorem reach_vcg_whileIncV (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType} {l : SrcPos}
    (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool} {kd : ArithKind}
    {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int} (hct : ct.ty = .int kc)
    (hkd : arithIntOf kd = some (sg', w)) {z' : Int} (hzc : convInt L.target kc z = z')
    (har : intArith (if inc then .add else .sub) sg' w z' 1 = some r) {r' : Int} (hrc : convInt L.target kl r = r')
    {tyI : QualType} {catI : ValueCat} {locI : SrcPos} {o : CmpOp} {kcm : CmpKind} {R : Ast.Expr} {fe' : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {y : Int} (hkc : cmpIsInt kcm) (hR : pureVal ⟨L, A⟩ M R = some y)
    (hag : ∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (storeMem M s.b n r') M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M s.b R) {v' : Int} (hw : wrapInt sg n r' = v') {body : Stmt}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.while (.mk (.cmp o kcm (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe)
      tyI catI locI) R fe') ty cat loc) body) k A stk M, log))
    (ht : cmpRes o (if pre then r' else z) y ≠ 0 → ∀ M', FrB heap L m₀ A (upd S x (.int v')) M' → KeptOut [s.b] M M' →
      I (.stmt body (.loopWhile (.mk (.cmp o kcm (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe)
        tyI catI locI) R fe') ty cat loc) body k) A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopWhile (.mk (.cmp o kcm (.mk (.incDec pre inc
        (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) R fe') ty cat loc) body k) A stk M', log))
    (hf : cmpRes o (if pre then r' else z) y = 0 → ∀ M', FrB heap L m₀ A (upd S x (.int v')) M' → KeptOut [s.b] M M' →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.while (.mk (.cmp o kcm (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l)
      kd ct fe) tyI catI locI) R fe') ty cat loc) body) k A stk M, log) := by
  subst hzc hrc
  have hnk := hF.notK hK hl
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  let J : VCG.ICS := VCG.ICS.mk (.mk (.var (.local s.x)) t .lvalue l) pre inc kd ct fe tyI catI locI o kcm R fe' ty cat loc
    s.b n sg al z r kl y
  have hS : J.OK L A M :=
    { inc := ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩
      kc := hkc, rv := hR, agR := hag, avR := hav }
  have hF' := hw ▸ hF.store hl hlay (convInt L.target kl r)
  refine Only.reachSame hIK only_whileS rfl rfl hI fun hI₀ =>
    reach_cmpIncV (S := J) hIK hS notAsm_whileCond hnk hI₀ fun fp hI₁ => ?_
  by_cases hx : J.z L.target = 0
  · have ho := only_whileV (L := L) (E := E) (log := log) (x := J.z L.target) (fp := fp) (c := J.E) (body := body)
      (k := k) (a := A) (stk := stk) (m := J.mS L.target M)
    rw [ite_eq_right (fun h => h hx)] at ho
    exact Only.reachSame hIK ho rfl rfl hI₁ (hf hx _ hF' (keptOut_storeMem _ _ _ _))
  · have ho := only_whileV (L := L) (E := E) (log := log) (x := J.z L.target) (fp := fp) (c := J.E) (body := body)
      (k := k) (a := A) (stk := stk) (m := J.mS L.target M)
    rw [ite_eq_left hx] at ho
    exact Only.reachSame hIK ho rfl rfl hI₁ (ht hx _ hF' (keptOut_storeMem _ _ _ _))

end

/-! ## refine's three heads -/

theorem lo0 {L : Linked} (hT : L.target = Target.x86_64_linux) (A : Act) : LayOK L A rfB.ty0 (.int 4 true 4) :=
  ⟨rfl, by rw [hT]; rfl⟩

theorem cv_int {L : Linked} (hT : L.target = Target.x86_64_linux) {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    convInt L.target .int x = x := by
  rw [hT]; exact convInt_signed (by decide) rfl (by decide) h0 h1

theorem ge0_ne {x : Int} : cmpRes .ge x 0 ≠ 0 ↔ 0 ≤ x := by
  simp only [cmpRes, cmpNum]; by_cases h : 0 ≤ x <;> simp [h]

theorem le_ne {x y : Int} : cmpRes .le x y ≠ 0 ↔ x ≤ y := by
  simp only [cmpRes, cmpNum]; by_cases h : x ≤ y <;> simp [h]

/-- A `for`'s condition. -/
def forC : Stmt → Option Ast.Expr
  | .for c _ _ _ => c
  | _ => none

/-- A `while`'s condition. -/
def whileC : Stmt → Option Ast.Expr
  | .while c _ => some c
  | _ => none

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **The head of `for (c1 = m; --c1 >= 0;)`**, of either site (`st` is
`rfB.L268_2 p` or `rfB.L279_2 p`, `hst`), `c1` a 32-bit `int` slot holding
`z > -2^31`: the body runs iff `1 ≤ z`, the loop ends iff `z ≤ 0`, either
from the memory with `c1 = z - 1`. -/
theorem reach_c1Head (hT : L.target = Target.x86_64_linux) {st body : Stmt} {c : Ast.Expr}
    (hst : ∃ l₀ l₁ l₂ l₃, st = .for (some (.mk (.cmp .ge (.signed 32) (.mk (.incDec true false
      (.mk (.var (.local "c1")) rfB.ty0 .lvalue l₀) (.signed 32) rfB.ty0 false) rfB.ty0 .rvalue l₁)
      (.mk (.intConst 0) rfB.ty0 .rvalue l₂) false) rfB.ty0 .rvalue l₃)) none body .expr ∧ forC st = some c)
    (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {s : Slot} (hl : look S "c1" = some s)
    (hlay : s.lay = .int 4 true 4) {z : Int} (hv : s.v = .int z) (h0 : -2 ^ 31 < z) (h1 : z < 2 ^ 31)
    (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt st k A stk M, log))
    (ht : 1 ≤ z → ∀ M', FrB heap L m₀ A (upd S "c1" (.int (z - 1))) M' → KeptOut [s.b] M M' →
      I (.stmt body (.loopFor (some c) none body .expr k) A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopFor (some c) none body .expr k) A stk M', log))
    (hf : z ≤ 0 → ∀ M', FrB heap L m₀ A (upd S "c1" (.int (z - 1))) M' → KeptOut [s.b] M M' →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt st k A stk M, log) := by
  obtain ⟨l₀, l₁, l₂, l₃, rfl, hc⟩ := hst
  simp only [forC, Option.some.injEq] at hc
  subst hc
  refine reach_vcg_forInc (pre := true) (inc := false) hIK hF hl hlay hv (lo0 hT A) (kl := .int) rfl (kc := .int) rfl
    (sg' := true) (w := 32) rfl (cv_int hT (by omega) (by omega)) (intArith_sub_signed ⟨by simp; omega, by simp; omega⟩)
    (cv_int hT (by omega) (by omega)) rfl (v' := z - 1)
    (by rw [wrapInt_signed (by simp; omega) (by simp; omega) (by decide)]) hK hI
    (fun hz M' hF' hk hI' => ht ?_ M' hF' hk hI') (fun hz M' hF' hk hI' => hf ?_ M' hF' hk hI')
  · have := ge0_ne.mp hz; simp only [ite_true] at this; omega
  · have : ¬ (0 ≤ z - 1) := fun h => (ge0_ne.mpr (by simpa using h)) hz
    omega

/-- **naugraph.c:268's head** (`rfB.L268_2`), `reach_c1Head`. -/
theorem reach_L268_2 (hT : L.target = Target.x86_64_linux) (p : Nat → SrcPos) (hIK : IKeep I K)
    (hF : FrB heap L m₀ A S M) {s : Slot} (hl : look S "c1" = some s) (hlay : s.lay = .int 4 true 4) {z : Int}
    (hv : s.v = .int z) (h0 : -2 ^ 31 < z) (h1 : z < 2 ^ 31) {c : Ast.Expr} (hc : forC (rfB.L268_2 p) = some c)
    (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt (rfB.L268_2 p) k A stk M, log))
    (ht : 1 ≤ z → ∀ M', FrB heap L m₀ A (upd S "c1" (.int (z - 1))) M' → KeptOut [s.b] M M' →
      I (.stmt (rfB.L269 p) (.loopFor (some c) none (rfB.L269 p) .expr k) A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (rfB.L269 p) (.loopFor (some c) none (rfB.L269 p) .expr k) A stk M', log))
    (hf : z ≤ 0 → ∀ M', FrB heap L m₀ A (upd S "c1" (.int (z - 1))) M' → KeptOut [s.b] M M' →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (rfB.L268_2 p) k A stk M, log) :=
  reach_c1Head hT ⟨p 664, p 665, p 666, p 667, rfl, hc⟩ hIK hF hl hlay hv h0 h1 hK hI ht hf

/-- **naugraph.c:279's head** (`rfB.L279_2`), `reach_c1Head`. -/
theorem reach_L279_2 (hT : L.target = Target.x86_64_linux) (p : Nat → SrcPos) (hIK : IKeep I K)
    (hF : FrB heap L m₀ A S M) {s : Slot} (hl : look S "c1" = some s) (hlay : s.lay = .int 4 true 4) {z : Int}
    (hv : s.v = .int z) (h0 : -2 ^ 31 < z) (h1 : z < 2 ^ 31) {c : Ast.Expr} (hc : forC (rfB.L279_2 p) = some c)
    (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt (rfB.L279_2 p) k A stk M, log))
    (ht : 1 ≤ z → ∀ M', FrB heap L m₀ A (upd S "c1" (.int (z - 1))) M' → KeptOut [s.b] M M' →
      I (.stmt (rfB.L280 p) (.loopFor (some c) none (rfB.L280 p) .expr k) A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (rfB.L280 p) (.loopFor (some c) none (rfB.L280 p) .expr k) A stk M', log))
    (hf : z ≤ 0 → ∀ M', FrB heap L m₀ A (upd S "c1" (.int (z - 1))) M' → KeptOut [s.b] M M' →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (rfB.L279_2 p) k A stk M, log) :=
  reach_c1Head hT ⟨p 840, p 841, p 842, p 843, rfl, hc⟩ hIK hF hl hlay hv h0 h1 hK hI ht hf

/-- **naugraph.c:274's head** (`rfB.L274`, `while (++i <= cell2)`), `i` and
`cell2` 32-bit `int` slots holding `z < 2^31 - 1` and `y`: the body runs iff
`z + 1 ≤ y`, the loop ends iff `y < z + 1`, either from the memory with
`i = z + 1`. -/
theorem reach_L274 (hT : L.target = Target.x86_64_linux) (p : Nat → SrcPos) (hIK : IKeep I K)
    (hF : FrB heap L m₀ A S M) {s : Slot} (hl : look S "i" = some s) (hlay : s.lay = .int 4 true 4) {z : Int}
    (hv : s.v = .int z) (h0 : -2 ^ 31 ≤ z) (h1 : z + 1 < 2 ^ 31) {s₂ : Slot} (hl₂ : look S "cell2" = some s₂)
    (hlay₂ : s₂.lay = .int 4 true 4) {y : Int} (hv₂ : s₂.v = .int y) {c : Ast.Expr} (hc : whileC (rfB.L274 p) = some c)
    (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt (rfB.L274 p) k A stk M, log))
    (ht : z + 1 ≤ y → ∀ M', FrB heap L m₀ A (upd S "i" (.int (z + 1))) M' → KeptOut [s.b] M M' →
      I (.stmt (rfB.L276_2 p) (.loopWhile c (rfB.L276_2 p) k) A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (rfB.L276_2 p) (.loopWhile c (rfB.L276_2 p) k) A stk M', log))
    (hf : y < z + 1 → ∀ M', FrB heap L m₀ A (upd S "i" (.int (z + 1))) M' → KeptOut [s.b] M M' →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (rfB.L274 p) k A stk M, log) := by
  unfold rfB.L274 at hI hc ⊢
  simp only [whileC, Option.some.injEq] at hc
  subst hc
  refine reach_vcg_whileIncV (pre := true) (inc := true) hIK hF hl hlay hv (lo0 hT A) (kl := .int) rfl (kc := .int) rfl
    (sg' := true) (w := 32) rfl (cv_int hT (by omega) (by omega)) (intArith_add_signed ⟨by simp; omega, by simp; omega⟩)
    (cv_int hT (by omega) (by omega)) rfl (hF.pureVal hl₂ hlay₂ hv₂ (lo0 hT A))
    (hF.agreeRd' hl hl₂ (by decide)) (hF.avoidRd' hl hl₂ (by decide)) (v' := z + 1)
    (by rw [wrapInt_signed (by simp; omega) (by simp; omega) (by decide)]) hK hI
    (fun hz M' hF' hk hI' => ht ?_ M' hF' hk hI') (fun hz M' hF' hk hI' => hf ?_ M' hF' hk hI')
  · simpa using le_ne.mp hz
  · have : ¬ (z + 1 ≤ y) := fun h => (le_ne.mpr (by simpa using h)) hz
    omega
end

/-- info: 'LvccNautyProofs.C.RefineGlue.reach_forInc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_forInc

/-- info: 'LvccNautyProofs.C.RefineGlue.reach_vcg_forInc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_vcg_forInc

/-- info: 'LvccNautyProofs.C.RefineGlue.reach_vcg_whileIncV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_vcg_whileIncV

/-- info: 'LvccNautyProofs.C.RefineGlue.reach_c1Head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_c1Head

/-- info: 'LvccNautyProofs.C.RefineGlue.reach_L268_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_L268_2

/-- info: 'LvccNautyProofs.C.RefineGlue.reach_L279_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_L279_2

/-- info: 'LvccNautyProofs.C.RefineGlue.reach_L274' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_L274

end LvccNautyProofs.C.RefineGlue

/-! ## Gap 7: the heap block of a reused scratch array -/

namespace LvccNautyProofs.C.RefineGlue
open VerifiedCC VerifiedCC.C VerifiedCC.Logic LvccNautyProofs LvccNautyProofs.Spec

/-- **An allocated scratch array's block is the environment heap's**
(`DynAt`'s last conjunct), whether `DYNALLOC1` just allocated it or reused it. -/
theorem heapBlock_of_dynAt {m : Mem} {bp bsz : BlockId} {w : Nat} {bq : BlockId} {cap : Nat}
    (h : DynAt m bp bsz w (some (bq, cap))) : VCG.HeapBlock m bq := h.2.2.2.2

/-- The same, at an entry of `DynsAt`. -/
theorem heapBlock_of_dynsAt {L : Linked} {S : NautyLink L} {m : Mem} {n : Nat} {d : Dyns}
    (hD : DynsAt S m n d) {e : Nat × String × String × Nat × Nat × Option (BlockId × Nat)} (he : e ∈ dynTable n d)
    {bq : BlockId} {cap : Nat} (hs : e.2.2.2.2.2 = some (bq, cap)) : VCG.HeapBlock m bq := by
  have h := (hD.1 e he).1
  rw [hs] at h
  exact heapBlock_of_dynAt h

/-- **naugraph.c:285, `++bucket[cnt]`**: `bucket`'s block, reused, is the heap's. -/
theorem heapBlock_bucket {L : Linked} {S : NautyLink L} {m : Mem} {n : Nat} {d : Dyns} (hD : DynsAt S m n d)
    {bq : BlockId} {cap : Nat} (hs : d.ngBucket = some (bq, cap)) : VCG.HeapBlock m bq :=
  heapBlock_of_dynsAt hD (e := (2, "bucket", "bucket_sz", 4, n + 2, d.ngBucket)) (by simp [dynTable]) hs

/-- **naugraph.c:255, `EMPTYSET(workset, m)`**: `workset`'s block, reused, is the heap's. -/
theorem heapBlock_workset {L : Linked} {S : NautyLink L} {m : Mem} {n : Nat} {d : Dyns} (hD : DynsAt S m n d)
    {bq : BlockId} {cap : Nat} (hs : d.ngWorkset = some (bq, cap)) : VCG.HeapBlock m bq :=
  heapBlock_of_dynsAt hD (e := (2, "workset", "workset_sz", 8, TrackerTheorems.Graphs.words n, d.ngWorkset))
    (by simp [dynTable]) hs

/-- info: 'LvccNautyProofs.C.RefineGlue.heapBlock_of_dynAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms heapBlock_of_dynAt

/-- info: 'LvccNautyProofs.C.RefineGlue.heapBlock_bucket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms heapBlock_bucket

/-- info: 'LvccNautyProofs.C.RefineGlue.heapBlock_workset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms heapBlock_workset

end LvccNautyProofs.C.RefineGlue

/-! ## The conjunct's witnesses at `DYNALLOC1` (the re-point to #1793's `DynPost`) -/

namespace LvccNautyProofs.C.RefineGlue
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LvccNautyProofs LvccNautyProofs.Spec

/-- **Growth** (`DynPost.grown`'s `HeapLive M' b …`): `malloc`'s block is the heap's. -/
theorem envHeap_of_heapLive {M : Mem} {b : BlockId} {n p : Nat} (h : HeapLive M b n p) :
    ∃ blk, M.blocks b = some blk ∧ EnvHeapBlk blk := by
  obtain ⟨blk, hb, -, -, -, ho, -, he, hs, -⟩ := h
  exact ⟨blk, hb, ho, hs, he⟩

/-- **Reuse** (`DynPost.same`: `M' = M`): the incoming `DynAt`'s conjunct. -/
theorem envHeap_of_same {M M' : Mem} (e : M' = M) {bp bsz : BlockId} {w : Nat} {bq : BlockId} {cap : Nat}
    (h : DynAt M bp bsz w (some (bq, cap))) : ∃ blk, M'.blocks bq = some blk ∧ EnvHeapBlk blk :=
  e ▸ h.2.2.2.2

/-- **Across a call** (`CallFrame.shape`, `BlkShape`): the block's owner, sharing and exposure kept. -/
theorem envHeap_of_blkShape {o : Block} {n : Option Block} (hs : BlkShape (some o) n) (h : EnvHeapBlk o) :
    ∃ blk, n = some blk ∧ EnvHeapBlk blk := by
  obtain ⟨blk, rfl, -, -, hsh, hex, -, -, how, -⟩ := hs
  exact ⟨blk, rfl, how ▸ h.1, hsh ▸ h.2.1, hex ▸ h.2.2⟩

/-- info: 'LvccNautyProofs.C.RefineGlue.envHeap_of_heapLive' does not depend on any axioms -/
#guard_msgs in #print axioms envHeap_of_heapLive

/-- info: 'LvccNautyProofs.C.RefineGlue.envHeap_of_blkShape' does not depend on any axioms -/
#guard_msgs in #print axioms envHeap_of_blkShape

end LvccNautyProofs.C.RefineGlue

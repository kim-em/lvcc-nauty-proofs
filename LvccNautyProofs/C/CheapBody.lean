/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Specs
import LvccNautyProofs.Model.CheapLoop
import TrackerTheorems.VCG.ReachIncIdx
import TrackerTheorems.VCG.ReachEngines

/-!
# `cheapautom`'s body on `Reach` (naugraph.c:490-515)

`cheapBody`: from the parameters' frame (`ptn` a literal pointer to the
`int` array at `bpt`, `digraph = 0`), every run of the body under an
invariant `I` kept by `IKeep` returns `ofBool (cheapautom ptn level n)`, the
memory changed only in the call's own blocks (`ChangesOnly … []`). The loops
go by `c_loop` on the ghost state of `Model.CheapLoop` (`OutInv`, `InInv`);
the return `k <= nnt + 1 || k <= 4` by `reach_retC`, whose observed memory
`freeAll_observed` carries to the caller.

`reach_vcg_incStmt` and `reach_vcg_nullForInc` are local copies, in the
split-conversion shape, of the rules lvcc's `ReachIncStmt` now has; moving
to lvcc's is a follow-up.
-/

namespace LvccNautyProofs.C.Cheap
open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs LvccNautyProofs.Spec


section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`x++;`, `--x;`** for an integer slot `x`: the conversions of the
operand (`hzc`) and of the result (`hrc`) are premises of their own, so
`c_val` computes them before `intArith` and `wrapInt`. -/
theorem reach_vcg_incStmt (hIK : VCG.IKeep I K) (hF : Fr L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType} {l : SrcPos}
    (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool} {kd : ArithKind}
    {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int} (hct : ct.ty = .int kc)
    (hkd : arithIntOf kd = some (sg', w)) {z' : Int} (hzc : convInt L.target kc z = z')
    (har : intArith (if inc then .add else .sub) sg' w z' 1 = some r) {r' : Int} (hrc : convInt L.target kl r = r')
    {v' : Int} (hw : wrapInt sg n r' = v') {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty cat loc)) k A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd S x (.int v')) M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty cat loc)) k A stk M, log) := by
  subst hzc hrc
  have hnk := hF.notK hK hl
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  have hF' := hw ▸ hF.store hl hlay (convInt L.target kl r)
  exact reach_incDecStmt hIK ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩
    hnk hI (h _ hF')

/-- **The end of a pass through a `for` body whose step is `++x`, `x--`,
…** for an integer slot `x`: the step, back to the loop head. -/
theorem reach_vcg_nullForInc (hIK : VCG.IKeep I K) (hF : Fr L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType} {l : SrcPos}
    (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool} {kd : ArithKind}
    {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int} (hct : ct.ty = .int kc)
    (hkd : arithIntOf kd = some (sg', w)) {z' : Int} (hzc : convInt L.target kc z = z')
    (har : intArith (if inc then .add else .sub) sg' w z' 1 = some r) {r' : Int} (hrc : convInt L.target kl r = r')
    {v' : Int} (hw : wrapInt sg n r' = v') {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {c : Option Ast.Expr} {body : Stmt} {i : ForInit}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt .null (.loopFor c (some (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty cat loc))
      body i k) A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd S x (.int v')) M' →
      I (.stmt (.for c (some (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty cat loc)) body i) k A
        stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (.for c (some (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe)
        ty cat loc)) body i) k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt .null (.loopFor c (some (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty cat loc))
        body i k) A stk M, log) := by
  subst hzc hrc
  have hnk := hF.notK hK hl
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  have hF' := hw ▸ hF.store hl hlay (convInt L.target kl r)
  exact reach_nullForIncDec hIK
    ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩ hnk hI (h _ hF')
end

attribute [c_stmt] reach_vcg_incStmt reach_vcg_nullForInc

theorem cv_int {L : Linked} (hT : L.target = Target.x86_64_linux) {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    convInt L.target .int x = x := by
  rw [hT]; exact convInt_signed (by decide) rfl (by decide) h0 h1

/-- A local's read: its values agree across a store into another block,
and it reads no object of that block. -/
theorem rd_va_la {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} (hF : Fr L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) {bx : BlockId} (hne : s.b ≠ bx) {n : Nat} {v : Int} {t ty : QualType}
    {l l' : SrcPos} {f₁ f₂ : Bool} {cat : ValueCat} :
    (∀ e₀, Sub e₀ (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l) f₁ f₂ []) ty cat l') →
      ValsAgree ⟨L, A⟩ (storeMem M bx n v) M e₀) ∧
    LoadsAvoid ⟨L, A⟩ M bx (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l) f₁ f₂ []) ty cat l') := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  exact ⟨allSub_conv (va_rdVar hok.loc (storeMem_blocks_ne hne)) (allSub_var va_var),
    loadsAvoid_of (allSub_conv (la_rdVar hok.loc hne) (allSub_var (la_other (by intros; simp))))⟩

theorem sameFn_trans {A₀ A A' : Act} (h : SameFn A₀ A) (h' : SameFn A A') : SameFn A₀ A' :=
  ⟨h'.unit.trans h.unit, h'.fn.trans h.fn, h'.body.trans h.body⟩

theorem toNat_succ (j : Nat) : ((j : Int) + 1).toNat = j + 1 := by omega

/-- `a || b` of two pure operands: its condition value. -/
theorem condVal_logOr_pure {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {x y : Int} (hca : condPure a = true) (hcb : condPure b = true) (ha : pureVal X m a = some x)
    (hb : pureVal X m b = some y) :
    condVal X m (.mk (.logOr a b) ty cat loc) = some (if x = 0 then (if y = 0 then 0 else 1) else 1) := by
  simp only [condVal, condVal_eq_pureVal hca, condVal_eq_pureVal hcb, ha, hb, opTruth_some]
  split <;> simp

theorem freeAll_cons_next : ∀ (m : Mem) (bs : List BlockId),
    (m.freeAll bs).constraints = m.constraints ∧ (m.freeAll bs).next = m.next
  | m, [] => ⟨rfl, rfl⟩
  | m, b :: bs => by
    simp only [Mem.freeAll]
    split
    · next blk _ =>
      have := freeAll_cons_next (m.free b blk) bs
      exact ⟨this.1.trans rfl, this.2.trans rfl⟩
    · exact freeAll_cons_next m bs

/-- **The frees of a return after an observation**: the freed memory of an
observed memory keeps the invariants, and its blocks are those of the
freed original. -/
theorem freeAll_observed {M m' : Mem} {ks : List BlockId} (hok : MemOK M) (hokf : MemOK (M.freeAll ks))
    (ho : Observed M m') :
    MemOK (m'.freeAll ks) ∧ (m'.freeAll ks).blocks = (M.freeAll ks).blocks ∧
      (m'.freeAll ks).next = (M.freeAll ks).next := by
  obtain ⟨cs, rfl, hcs⟩ := ho
  rw [freeAll_setCons]
  obtain ⟨hc, hn⟩ := freeAll_cons_next M ks
  refine ⟨?_, rfl, rfl⟩
  refine
    { minv := ⟨hokf.minv.bounded, hokf.minv.died, ?_⟩
      clocked := hokf.clocked
      cons := ?_
      exposed := hokf.exposed
      words := hokf.words
      frags := hokf.frags }
  · obtain ⟨pl, h₁, h₂, h₃⟩ := hokf.minv.consistent
    refine ⟨pl, h₁, h₂, fun c hc' => ?_⟩
    rcases List.mem_append.mp hc' with hc' | hc'
    · exact Observed.sameBlockCon_holds (hcs c hc') pl
    · exact h₃ c (hc ▸ hc')
  · intro c hcm
    rcases List.mem_append.mp hcm with hcm | hcm
    · obtain ⟨b, o₁, o₂, hal, rfl⟩ := hcs c hcm
      have := Observed.lt_next hok.fresh hal
      have : b < (M.freeAll ks).next := hn ▸ this
      exact ⟨this, this⟩
    · exact hokf.cons c (hc ▸ hcm)

macro_rules
  | `(tactic| c_side_ext) =>
    `(tactic| first
      | (simp (disch := omega) only [cv_int ‹Linked.target _ = _›, Nat.reduceSub, Int.reducePow]; omega)
      | omega
      | (simp only [Nat.reduceSub, Int.reducePow]; omega))

c_body cheapB := (fb uNaugraph "cheapautom").body

theorem cheap_names : VCG.paramNames (fb uNaugraph "cheapautom") = ["ptn", "level", "digraph", "n"] := by rfl

/-- The parameters' scope. -/
abbrev cS (b bpt : BlockId) (level n : Nat) : List Scope :=
  [⟨b, 4, [⟨"ptn", b, .ptr, .ptr (.blk bpt 0 .whole)⟩, ⟨"level", b + 1, .int 4 true 4, .int level⟩,
    ⟨"digraph", b + 2, .int 4 true 4, .int 0⟩, ⟨"n", b + 3, .int 4 true 4, .int n⟩]⟩]

/-- The activation at entry. -/
abbrev cA (b : BlockId) : Act :=
  bindFrom (Act.start uNaugraph (fd uNaugraph "cheapautom") (fb uNaugraph "cheapautom")) ["ptn", "level", "digraph", "n"] b

/-- The locals' scope. -/
abbrev lS (c : BlockId) (i : Nat) (k : Int) (nnt : Int) : Scope :=
  ⟨c, 3, [⟨"i", c, .int 4 true 4, .int i⟩, ⟨"k", c + 1, .int 4 true 4, .int k⟩, ⟨"nnt", c + 2, .int 4 true 4, .int nnt⟩]⟩

/-- The outer loop's invariant. -/
def OutI {L : Linked} (m : Mem) (c : BlockId) (bpt : BlockId) (level n : Nat) (ptn : Array Nat) (a : Nat × Nat × Int × Nat)
    (A : Act) (M : Mem) : Prop :=
  SameFn (bindFrom (cA m.next) ["i", "k", "nnt"] c) A ∧ Fr L m A (lS c a.2.1 a.2.2.1 (a.2.2.2 : Int) :: cS m.next bpt level n) M ∧
    OutInv ptn level n (cheapC ptn level n n 0 n 0) a.1 a.2.1 a.2.2.1 a.2.2.2 ∧
    (a.2.2.2 : Int) ≤ n - a.2.2.1 ∧ n - a.2.2.1 ≤ a.2.1

set_option maxHeartbeats 4000000 in
theorem cheapBody {L : Linked} {E : EnvSpec} (hT : L.target = Target.x86_64_linux)
    {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : VCG.IKeep I K)
    {n : Nat} {ptn : Array Nat} {level : Nat} {bpt : BlockId}
    (m M : Mem) (log : List Event) (stk : List Frame) (hK : ∀ b, K b → b < m.next)
    (hF : Fr L m (cA m.next) (cS m.next bpt level n) M)
    (hk : ∀ (k : Cont) m₂ (a' : Act) (r : Int), a'.fn = fd uNaugraph "cheapautom" → ChangesOnly m (m₂.freeAll k.scopes) [] →
      MemOK (m₂.freeAll k.scopes) → r = ofBool (Hex.GraphIso.Nauty.cheapautom ptn level n) →
      I (.ret (.int r) k a' stk m₂, log) → Reach (openLTS L E) I W Q (.ret (.int r) k a' stk m₂, log))
    {f : Nat → Int} (hAr : VCG.IntsAt m bpt 0 4 true n f) (hcmp : ∀ j, j < n → ((level : Int) < f j ↔ level < ptn[j]!))
    (hn31 : n + 1 < 2 ^ 31) (hPC : PtnClosed n ptn level)
    (hMn : m.next + 4 ≤ M.next) (p : Nat → SrcPos)
    (hI : I (.stmt (cheapB.body p) (.endBlock (List.range' m.next 4) .stop) (cA m.next) stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (cheapB.body p) (.endBlock (List.range' m.next 4) .stop) (cA m.next) stk M, log) := by
  c_vcg
  c_loop (OutI (L := L) m M.next bpt level n ptn) (fun a => n + 1 - a.2.1) (n, 0, (n : Int), 0)
  case start =>
    exact ⟨SameFn.refl _, by simpa [lS, cS] using ‹Fr _ _ _ _ _›, OutInv.start ptn level n, by simp, by simp⟩
  case pass =>
    rintro ⟨F, i, k, nnt⟩ A M' ⟨hA, hF, hO, h1, h2⟩ hI ih
    simp only at hO h1 h2
    c_enter
    · have hAr' := hAr.ofFr hF
      c_vcg
      · have hio : ptn[i]! > level := (hcmp i h_1).1 h_2
        have hend : ptn[ptn.size - 1]! ≤ level := by rw [hPC.1]; exact hPC.2.2
        c_loop (fun (j : Nat) A' M'' => SameFn A A' ∧
          Fr L m A' (lS M.next j (k - 1) ((nnt : Int) + 1) :: cS m.next bpt level n) M'' ∧ InInv ptn level i j ∧
          i ≤ j ∧ VCG.IntsAt M'' bpt 0 4 true n f) (fun j => Hex.GraphIso.Nauty.cellEnd ptn level (i + 1) - j) i
        case start => exact ⟨SameFn.refl _, hF, InInv.start hend (by rw [hPC.1]; exact h_1) hio, Nat.le_refl _, hAr'⟩
        case pass =>
          rintro j A' M'' ⟨hA', hF', hII, hij, hAr''⟩ hI' ih'
          have hrl := hII.read_lt
          have hps := hPC.1
          have hbl := hAr.lt
          have hn0 : m.next ≠ M.next := by bomega
          have hn1 : m.next + 1 ≠ M.next := by bomega
          have hl0 : look (lS M.next j (k - 1) ((nnt : Int) + 1) :: cS m.next bpt level n) "ptn" =
              some ⟨"ptn", m.next, .ptr, .ptr (.blk bpt 0 .whole)⟩ := by
            simp only [look, lookL, flat, lS, cS]; rfl
          have hl1 : look (lS M.next j (k - 1) ((nnt : Int) + 1) :: cS m.next bpt level n) "level" =
              some ⟨"level", m.next + 1, .int 4 true 4, .int level⟩ := by
            simp only [look, lookL, flat, lS, cS]; rfl
          c_enter
          all_goals first
            | exact (rd_va_la hF' hl0 hn0).1
            | exact (rd_va_la (n := 0) (v := 0) hF' hl0 hn0).2
            | exact (rd_va_la hF' hl1 hn1).1
            | exact (rd_va_la (n := 0) (v := 0) hF' hl1 hn1).2
            | (simp only; omega)
            | (simp only [incVal, ite_true]; simp (disch := omega) only [cv_int hT]; omega)
            | (simp (disch := omega) only [cv_int hT, toNat_succ] at hF_1 h_3
               have ho : ptn[j + 1]! > level := (hcmp (j + 1) (by omega)).1 h_3
               obtain ⟨hII', hμ⟩ := hII.cont ho
               exact ih' (j + 1) _ _ ⟨hA', by simpa [lS, cS] using hF_1, hII', by omega, hAr.ofFr hF_1⟩ hμ ‹_›)
            | (simp (disch := omega) only [cv_int hT, toNat_succ] at hF h_3
               have hc : ¬ ptn[j + 1]! > level := fun h => by have := (hcmp (j + 1) (by omega)).2 h; omega
               have hst := hII.stop hc
               have hOo := hO.open hPC.1 hend h_1 hio
               rw [← hst] at hOo
               have hμ := out_measure_open (ptn := ptn) (level := level) i h_1
               rw [← hst] at hμ
               exact ih (F - 1, j + 1 + 1, k - 1, nnt + 1) _ _
                 ⟨sameFn_trans hA hA', by simpa [lS, cS] using hF, hOo, by simp only; omega, by simp only; omega⟩ hμ ‹_›)
    c_vcg
    -- `c_vcg` leaves these after the bullets: the closed cell and its step's bound.
    all_goals first
      | (rw [show (2:Int) ^ (32 - 1) = 2147483648 from rfl]; omega)
      | (have hc : ¬ ptn[i]! > level := fun h => by have := (hcmp i h_1).2 h; omega
         exact ih (F - 1, i + 1, k - 1, nnt) _ _ ⟨hA, ‹_›, hO.closed h_1 hc, by simp only; omega, by simp only; omega⟩
           (out_measure_closed h_1) ‹_›)
      | (unfold cheapB.L514
         apply reach_retC hIK
         case hI => unfold cheapB.L514 at *; assumption
         case hv =>
           apply condVal_logOr_pure
           all_goals first | rfl | c_val
           all_goals (have := hO.i_le; have h31 : (2:Int) ^ (32 - 1) = 2147483648 := rfl; omega)
         case h =>
           intro m' ho hI'
           obtain ⟨hKp, hOKp⟩ := hF.ret (k := Cont.seq [] (Cont.endBlock (List.range' M.next 3)
             (Cont.endBlock (List.range' m.next 4) Cont.stop))) (by simp [Cont.scopes, scopes, lS, cS])
           obtain ⟨hOK', hbl, hnx⟩ := freeAll_observed hF.base.ok hOKp ho
           refine hk _ m' A _ (hA.fn.trans rfl) ⟨by rw [hnx]; exact hKp.next_le, fun b hb _ => by rw [hbl]; exact hKp.old b hb⟩
             hOK' ?_ hI'
           have e := hO.exit (by omega)
           rw [← cheapC_value hPC.1]
           unfold cheapResult ofBool
           rw [e]
           simp only [cmpNum]
           by_cases h₁ : k ≤ (nnt : Int) + 1 <;> by_cases h₂ : k ≤ 4 <;> simp [h₁, h₂])

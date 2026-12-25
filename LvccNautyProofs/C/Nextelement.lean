/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.NextFacts

/-!
# nauty's `nextelement` returns `nextElem`

    int nextelement(set *set1, int m, int pos) {
      setword setwd; int w;
      if (m == 1) {
        if (pos < 0) setwd = set1[0];
        else         setwd = set1[0] & BITMASK(pos);
        if (setwd == 0) return -1;
        else            return FIRSTBITNZ(setwd);
      }
      if (pos < 0) { w = 0; setwd = set1[0]; }
      else { w = SETWD(pos); setwd = set1[w] & BITMASK(SETBT(pos)); }
      for (;;) {
        if (setwd != 0) return TIMESWORDSIZE(w) + FIRSTBITNZ(setwd);
        if (++w == m) return -1;
        setwd = set1[w];
      }
    }

(nautil.c:110-145, nauty 2.9.3, `WORDSIZE` 64, `HAVE_HWLZCNT` 0.)

**The specification** (`NextSpec`): from `nextelement`'s entry, with
`set1` pointing at words `ws` representing the vertex set `s` (`Rep`),
`m = words n`, `-1 ≤ pos < n`, every execution returns
`nextResult s pos?` (`-1` for `s.nextElem pos? = none`, `v` for `some v`;
`pos? = none` for `pos < 0`), silently, the caller's memory kept.

**The proof** (`nextSpec`): the C code computes `scanC ws m fuel w x`
(`Model/Next.lean`), the scan over the words from word `w` with `setwd = x`
(`n_loop`, by induction on the words left), from the start `stStart` or
`stM1` sets up, and `nextelement_value` says that is `nextResult`.
`FIRSTBITNZ`'s nested `?:` is evaluated by `cs_fb` (`CS`), `++w == m` by
`exec_iteIncV` (`IncCmpV.lean`).
-/

namespace LvccNautyProofs.C

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.NautyCanonIO
  LvccNautyProofs Hex.GraphIso.Nauty

/-- **What the proof assumes of the link**: the x86-64 target, unit `u`
is `nautil`, its `leftbit` at block `bl`. -/
structure NextLink (L : Linked) (u bl : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  unit : L.units[u]? = some nautil
  resolve : L.resolve u "leftbit" = some bl

/-- The frame from the entry memory `En`: the two locals pushed, the
memory sound. -/
structure RF (En M : Mem) : Prop where
  pushed : Pushed En M 2
  ok : MemOK M

/-- **The frame at the loop's head**: `w` holds `wv`, `setwd` holds `x`. -/
structure NF (En : Mem) (b : BlockId) (wv x : Nat) (M : Mem) : Prop extends RF En M where
  cw : cellVal M (b + 4) 4 true 4 = some (wv : Int)
  cs : cellVal M (b + 3) 8 false 8 = some (x : Int)
  xlt : x < 2 ^ 64

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u bl : Nat}

theorem exec_nullEnd0 {k : Cont} {a : Act} {stk : List Frame} {m : Mem} (h : Exec L E log Q (.stmt .null k a stk m)) :
    Exec L E log Q (.stmt .null (.endBlock [] k) a stk m) := exec_nullEnd h

/-- The two local blocks are private. -/
theorem priv {m En X : Mem} (hEn : En.next = m.next + 3) (hX : Pushed En X 2) :
    ∀ c' : Nat, m.next + 3 ≤ c' → c' < m.next + 5 → ∀ blk, X.blocks c' = some blk → blk.shared = false := by
  intro c' h1 h2 blk hb
  obtain ⟨blk', hb', hs, -⟩ := hX.new c' (by rw [hEn]; exact h1) (by rw [hEn]; omega)
  rw [hb] at hb'; cases hb'; exact hs

/-- A store to a local keeps the frame. -/
theorem RF.store {m En M : Mem} (hEn : En.next = m.next + 3) (h : RF En M) {c : Nat} (h1 : m.next + 3 ≤ c)
    (h2 : c < m.next + 5) (n : Nat) (v : Int) : RF En (storeMem M c n v) :=
  ⟨h.pushed.store (by rw [hEn]; exact h1) n v, h.ok.storeMem (priv hEn h.pushed c h1 h2) n v⟩

/-- **The loop** (module documentation): from its head with `w` at word
`wv` and `setwd = x`, the loop returns `scanC ws mN fuel wv x`, for
`fuel` the words left. -/
theorem n_loop (hL : NextLink L u bl) {m : Mem} (hok : MemOK m) {bs off : Nat} {ws : List (BitVec 64)}
    (hS : SetBlk bs off ws m) (hLB : LbTab bl m) {mN : Nat} (hlen : ws.length = mN) (hmN : 64 * mN < 2 ^ 31)
    {pos : Int} (hp0 : -1 ≤ pos) (hp1 : pos < 2 ^ 31) {stk : List Frame} {K : Cont} {R : Int}
    (hret : ∀ (k' : Cont) M, k'.scopes = K.scopes →
      RF (nEntry L u m (.blk bs off .whole) mN pos) M → Exec L E log Q (.ret (.int R) k' (nA u m.next) stk M)) :
    ∀ fuel wv x M, wv + fuel = mN → wv < mN → NF (nEntry L u m (.blk bs off .whole) mN pos) m.next wv x M →
      scanC ws mN fuel wv x = R → Exec L E log Q (.stmt stLoop K (nA u m.next) stk M) := by
  have hT := hL.target
  obtain ⟨hE, hEn, hEp, hEm, -⟩ := nEntry_facts (u := u) hT m (.blk bs off .whole) (mv := mN) (pos := pos)
    (by omega) (by omega) (by omega) hp1
  have hfr : ∀ {c' blk}, m.blocks c' = some blk → c' < m.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hok.fresh _ h'] at h; cases h
  have hbs : bs < m.next := by obtain ⟨⟨blk, hb, -⟩, -⟩ := hS; exact hfr hb
  have hbl : bl < m.next := by obtain ⟨⟨blk, hb, -⟩, -⟩ := hLB; exact hfr hb
  have hold : ∀ {M}, Pushed (nEntry L u m (.blk bs off .whole) mN pos) M 2 → ∀ c' : Nat, c' < m.next →
      M.blocks c' = m.blocks c' :=
    fun hp c' hc' => by rw [hp.old c' (by rw [hEn]; exact Nat.lt_of_lt_of_le hc' (Nat.le_add_right _ _)), hE.old c' hc']
  have holdE : ∀ {M}, Pushed (nEntry L u m (.blk bs off .whole) mN pos) M 2 → ∀ c' : Nat, c' < m.next + 3 →
      M.blocks c' = (nEntry L u m (.blk bs off .whole) mN pos).blocks c' :=
    fun hp c' hc' => hp.old c' (by rw [hEn]; exact hc')
  intro fuel
  induction fuel with
  | zero => intro wv x M h1 h2; omega
  | succ f ih =>
    intro wv x M hw hlt hF hR
    have hSM : SetBlk bs off ws M := hS.of_blocks (hold hF.pushed _ hbs)
    have hLBM : LbTab bl M := hLB.of_blocks (hold hF.pushed _ hbl)
    have hpM : ptrCellAt M m.next 0 8 = some (.blk bs off .whole) := by
      rw [ptrCellAt_eqB (holdE hF.pushed m.next (by omega)), hEp]
    have hmM : cellVal M (m.next + 1) 4 true 4 = some (mN : Int) := by
      rw [cellVal_eqB (holdE hF.pushed (m.next + 1) (by omega)), hEm]
    have pv_m : ∀ {M'} (l₁ l₂ : SrcPos), cellVal M' (m.next + 1) 4 true 4 = some (mN : Int) →
        pureVal ⟨L, nA u m.next⟩ M' (rdL "m" tI l₁ l₂) = some (mN : Int) := fun l₁ l₂ h =>
      pv_rdL rfl (nA_declVol (.inr (.inl rfl))) nA_m (acc_tI hT) h
    have pv_w : ∀ {M'} {v : Int} (l₁ l₂ : SrcPos), cellVal M' (m.next + 4) 4 true 4 = some v →
        pureVal ⟨L, nA u m.next⟩ M' (rdL "w" tI l₁ l₂) = some v := fun l₁ l₂ h =>
      pv_rdL rfl (nA_declVol (.inr (.inr (.inr (.inr rfl))))) nA_w (acc_tI hT) h
    unfold stLoop
    refine exec_forNone (exec_block_nil (exec_nullSeq ?_))
    unfold stFound
    -- `if (setwd != 0)`
    refine exec_ite (pv_cmp rfl rfl rfl (pv_sw hT hF.cs _ _) (pv_zeroUL hT)) (fun hne => ?_) (fun heq => ?_)
    · -- `return TIMESWORDSIZE(w) + FIRSTBITNZ(setwd);`
      have hx0 : x ≠ 0 := by intro h; subst h; simp [cmpNum] at hne
      have hfb := cs_fb hT hF.cs hF.xlt hL.unit hL.resolve hLBM
      obtain ⟨hle, -⟩ := fbN_bits (Nat.pos_of_ne_zero hx0) hF.xlt
      have hsh := pv_arith (o := .shl) (k := .signed 32) (fe := false) (ty := tI) (cat := .rvalue)
        (a := rdL "w" tI (spc 138 34 1035) (spc 138 34 1035)) (b := cst 6 tI (spc 138 38 1039))
        (l := spc 138 36 1037) rfl rfl rfl (pv_w (spc 138 34 1035) (spc 138 34 1035) hF.cw) pv_cst
      rw [ia_shl32_6 (by omega) (by omega)] at hsh
      refine exec_retCS (.asrc rfl (CS.pure hsh) (hfb _) (ia_add32 (by omega) (by omega))) ?_
      have e : (wv : Int) * 64 + (fbN x : Int) = R := by
        rw [← hR, scanC.eq_2]; simp only [hx0, ne_eq, not_false_eq_true, ↓reduceIte]; push_cast; omega
      rw [e]
      exact hret _ M rfl hF.toRF
    · have hx0 : x = 0 := by
        refine Classical.byContradiction fun h => ?_; simp [cmpNum, h] at heq
      subst hx0
      refine exec_nullSeq ?_
      unfold stInc
      -- `if (++w == m)`
      have hS' : ICS.OK L (nA u m.next) M
          { lv := .mk (.var (.local "w")) tI .lvalue (spc 139 15 1477), pre := true, inc := true, k := .signed 32,
            ct := tI, fe := false, tyI := tI, catI := .rvalue, locI := spc 139 13 1475, o := .eq, kc := .signed 32,
            R := rdL "m" tI (spc 139 20 1482) (spc 139 20 1482), fe' := false, ty := tI, cat := .rvalue,
            loc := spc 139 17 1479, bx := m.next + 4, n := 4, s := true, al := 4, x := wv, r := wv + 1, kl := .int,
            y := mN } :=
        { inc := ⟨⟨.local "w", tI, spc 139 15 1477, rfl, nA_w, rfl, nA_declVol (.inr (.inr (.inr (.inr rfl)))),
            acc_tI hT, rfl⟩, hF.cw, .int, true, 32, rfl, rfl, by
              simp only [↓reduceIte]
              rw [convInt_int' hT (by omega) (by omega)]; exact ia_add32 (by omega) (by omega)⟩
          kc := rfl
          rv := pv_m _ _ hmM
          agR := allSub_conv (va_rdVar (b := m.next + 1) nA_m (storeMem_blocks_ne (b := m.next + 4) (by bomega))) (allSub_var va_var)
          avR := loadsAvoid_of (allSub_conv (la_rdVar nA_m (show m.next + 1 ≠ m.next + 4 by bomega))
            (allSub_var (la_other fun _ _ _ _ _ _ _ h => by cases h))) }
      refine exec_iteIncV hS' (fun hz => ?_) (fun hz => ?_)
      · -- `return -1;`
        simp only [ICS.z, ICS.vI, cmpRes, incVal, ↓reduceIte] at hz
        rw [convInt_int' hT (by omega) (by omega)] at hz
        have he : wv + 1 = mN := by
          refine Classical.byContradiction fun h => ?_; simp [cmpNum] at hz; omega
        refine exec_ret pv_neg1 ?_
        have e : (-1 : Int) = R := by
          rw [← hR, scanC.eq_2]; simp [he]
        rw [e]
        exact hret _ _ rfl (RF.store (c := m.next + 4) hEn hF.toRF (by bomega) (by bomega) 4 _)
      · simp only [ICS.z, ICS.vI, cmpRes, incVal, ↓reduceIte] at hz
        rw [convInt_int' hT (by omega) (by omega)] at hz
        have hne : wv + 1 ≠ mN := by
          intro h; simp [cmpNum] at hz; exact hz (by omega)
        refine exec_nullSeq ?_
        unfold stNext
        -- `setwd = set1[w];`
        simp only [ICS.mS, ICS.wI]
        rw [convInt_int' hT (by omega) (by omega)]
        generalize hM₁ : storeMem M (m.next + 4) 4 ((wv : Int) + 1) = M₁
        have hF₁ : RF (nEntry L u m (.blk bs off .whole) mN pos) M₁ :=
          hM₁ ▸ RF.store (c := m.next + 4) hEn hF.toRF (by bomega) (by bomega) 4 _
        have hw₁ : cellVal M₁ (m.next + 4) 4 true 4 = some ((wv + 1 : Nat) : Int) := by
          rw [← hM₁, cellVal_storeMem' (cellAt_of_cellVal hF.cw), wrapInt_signed (by simp; omega) (by simp; omega)
            (by decide)]
          push_cast; rfl
        have hSM₁ : SetBlk bs off ws M₁ := hS.of_blocks (hold hF₁.pushed _ hbs)
        have hpM₁ : ptrCellAt M₁ m.next 0 8 = some (.blk bs off .whole) := by
          rw [ptrCellAt_eqB (holdE hF₁.pushed m.next (by omega)), hEp]
        have hcs₁ : CellAt M₁ (m.next + 3) 8 8 := by
          rw [← hM₁]; exact cellAt_storeMem_ne (by bomega) (cellAt_of_cellVal hF.cs)
        have hv := pv_setAt (u := u) hT hSM₁ hpM₁ (pv_w (spc 140 22 1517) (spc 140 22 1517) hw₁) (by omega)
          (spc 140 17 1512) (spc 140 17 1512) (spc 140 21 1516) (spc 140 21 1516) (spc 140 21 1516)
        refine exec_assignStmt ⟨⟨.local "setwd", tSW, spc 140 9 1504, rfl, nA_setwd, rfl,
          nA_declVol (.inr (.inr (.inr (.inl rfl)))), acc_tSW hT⟩, hcs₁, hv⟩ ?_
        refine exec_nullSeqEnd (exec_nullEnd0 (exec_nullFor ?_))
        have hwl := wordN_lt ws (wv + 1)
        refine ih (wv + 1) (wordN ws (wv + 1)) _ (by omega) (by omega) ⟨RF.store (c := m.next + 3) hEn hF₁ (by bomega) (by bomega) 8 _,
          ?_, ?_, hwl⟩ ?_
        · rw [cellVal_storeMem_ne (by bomega)]; exact hw₁
        · rw [cellVal_storeMem' hcs₁, wrapInt_unsigned' (by omega) (by have := hwl; omega)]
        · rw [← hR, scanC.eq_2]; simp [hne]


/-- `x & BITMASK(p)`, `BITMASK(p)` being `0x7FFFFFFFFFFFFFFF >> p`, for `p ≤ 63`. -/
theorem pv_bm {X : Ctx} {M : Mem} {a b : Ast.Expr} {x p : Nat} (hp : p ≤ 63) (hx : x < 2 ^ 64)
    (ha : pureVal X M a = some (x : Int)) (hb : pureVal X M b = some (p : Int)) (hta : intTy a.ty = true)
    (htb : intTy b.ty = true) {l₁ l₂ l₃ : SrcPos} {fe fe' : Bool} :
    pureVal X M (.mk (.arith .bitAnd (.unsigned 64) a (.mk (.arith .shr (.unsigned 64)
      (cst 9223372036854775807 tUL l₁) b fe) tUL .rvalue l₂) fe') tUL .rvalue l₃) =
      some ((x % 2 ^ (63 - p) : Nat) : Int) := by
  have hi := pv_arith (o := .shr) (k := .unsigned 64) (fe := fe) (ty := tUL) (cat := .rvalue) (l := l₂)
    (a := cst 9223372036854775807 tUL l₁) rfl htb rfl pv_cst hb
  have e : intArith .shr false 64 9223372036854775807 (p : Int) =
      some ((9223372036854775807 >>> p : Nat) : Int) := ia_shr64 9223372036854775807 (by omega)
  rw [e] at hi
  have hlt : 9223372036854775807 >>> p < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  rw [pv_arith hta rfl rfl ha hi, ia_and64 hx hlt, and_bitmask hp]

/-! ### The specification -/

/-- **`nextelement`'s specification** (module documentation): from the
entry of `nextelement(set1, m, pos)`, `set1` pointing `off` bytes into
block `bs` holding the words `ws` that represent `s`, `m = words n`,
`-1 ≤ pos < n`, and `leftbit` at block `bl`, every execution returns
`nextResult s pos?` to the caller, with the caller's memory kept
(`Keeps`). -/
def NextSpec (L : Linked) (E : EnvSpec) (u bl : Nat) : Prop :=
  ∀ (log : List Event) (Q : State → Prop) (n : Nat) (ws : List (BitVec 64)) (s : VSet n) (pos : Int)
    (bs : BlockId) (off : Nat) (m : Mem) (stk : List Frame),
    Rep n ws s → -1 ≤ pos → pos < n → n + 64 < 2 ^ 31 → MemOK m → SetBlk bs off ws m → LbTab bl m →
    (∀ (k : Cont) m₂ (a' : Act), a'.fn = nextDecl → a'.unit = u → Keeps m (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Exec L E log Q (.ret (.int (nextResult s (if pos < 0 then none else some pos.toNat))) k a' stk m₂)) →
    Exec L E log Q (.stmt nextBody.body (.endBlock (List.range' m.next 3) .stop) (nPA u m.next) stk
      (nEntry L u m (.blk bs off .whole) (TrackerTheorems.Graphs.words n) pos))

/-- **`nextelement` meets its specification.** -/
theorem nextSpec (hL : NextLink L u bl) : NextSpec L E u bl := by
  intro log Q n ws s pos bs off m stk hr hp0 hp1 hn hok hS hLB hk
  have hT := hL.target
  have hR := nextelement_value hr pos hp1
  generalize hRv : nextResult s (if pos < 0 then none else some pos.toNat) = R at hk hR
  have hlen : ws.length = TrackerTheorems.Graphs.words n := hr.1
  generalize hmNd : TrackerTheorems.Graphs.words n = mN at hlen hR ⊢
  have hwd : (n - 1) / 64 + 1 = mN := by rw [← hmNd]; rfl
  have hmN : 64 * mN < 2 ^ 31 := by omega
  have hp1' : pos < 2 ^ 31 := by omega
  obtain ⟨hE, hEn, hEp, hEm, hEpos⟩ := nEntry_facts (u := u) hT m (.blk bs off .whole) (mv := mN) (pos := pos)
    (by omega) (by omega) (by omega) hp1'
  have hokE : MemOK (nEntry L u m (.blk bs off .whole) mN pos) :=
    MemOK.pushArgs (nArgs_fit hT _ (by omega) (by omega) (by omega) hp1') hok
  have hfr : ∀ {c' blk}, m.blocks c' = some blk → c' < m.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hok.fresh _ h'] at h; cases h
  have hbs : bs < m.next := by obtain ⟨⟨blk, hb, -⟩, -⟩ := hS; exact hfr hb
  have hbl : bl < m.next := by obtain ⟨⟨blk, hb, -⟩, -⟩ := hLB; exact hfr hb
  have holdE : ∀ {M}, Pushed (nEntry L u m (.blk bs off .whole) mN pos) M 2 → ∀ c' : Nat, c' < m.next + 3 →
      M.blocks c' = (nEntry L u m (.blk bs off .whole) mN pos).blocks c' :=
    fun hp c' hc' => hp.old c' (by rw [hEn]; exact hc')
  have hold : ∀ {M}, Pushed (nEntry L u m (.blk bs off .whole) mN pos) M 2 → ∀ c' : Nat, c' < m.next →
      M.blocks c' = m.blocks c' :=
    fun hp c' hc' => by rw [holdE hp c' (by omega), hE.old c' hc']
  have hSM : ∀ {M}, RF (nEntry L u m (.blk bs off .whole) mN pos) M → SetBlk bs off ws M := fun hF =>
    hS.of_blocks (hold hF.pushed _ hbs)
  have hLBM : ∀ {M}, RF (nEntry L u m (.blk bs off .whole) mN pos) M → LbTab bl M := fun hF =>
    hLB.of_blocks (hold hF.pushed _ hbl)
  have hpM : ∀ {M}, RF (nEntry L u m (.blk bs off .whole) mN pos) M →
      ptrCellAt M m.next 0 8 = some (.blk bs off .whole) := fun hF => by
    rw [ptrCellAt_eqB (holdE hF.pushed m.next (by omega)), hEp]
  have hmM : ∀ {M}, RF (nEntry L u m (.blk bs off .whole) mN pos) M →
      cellVal M (m.next + 1) 4 true 4 = some (mN : Int) := fun hF => by
    rw [cellVal_eqB (holdE hF.pushed (m.next + 1) (by omega)), hEm]
  have hposM : ∀ {M}, RF (nEntry L u m (.blk bs off .whole) mN pos) M →
      cellVal M (m.next + 2) 4 true 4 = some pos := fun hF => by
    rw [cellVal_eqB (holdE hF.pushed (m.next + 2) (by omega)), hEpos]
  have pv_m : ∀ {M'} (l₁ l₂ : SrcPos), cellVal M' (m.next + 1) 4 true 4 = some (mN : Int) →
      pureVal ⟨L, nA u m.next⟩ M' (rdL "m" tI l₁ l₂) = some (mN : Int) := fun l₁ l₂ h =>
    pv_rdL rfl (nA_declVol (.inr (.inl rfl))) nA_m (acc_tI hT) h
  have pv_pos : ∀ {M'} (l₁ l₂ : SrcPos), cellVal M' (m.next + 2) 4 true 4 = some pos →
      pureVal ⟨L, nA u m.next⟩ M' (rdL "pos" tI l₁ l₂) = some pos := fun l₁ l₂ h =>
    pv_rdL rfl (nA_declVol (.inr (.inr (.inl rfl)))) nA_pos (acc_tI hT) h
  have pv_w : ∀ {M'} {v : Int} (l₁ l₂ : SrcPos), cellVal M' (m.next + 4) 4 true 4 = some v →
      pureVal ⟨L, nA u m.next⟩ M' (rdL "w" tI l₁ l₂) = some v := fun l₁ l₂ h =>
    pv_rdL rfl (nA_declVol (.inr (.inr (.inr (.inr rfl))))) nA_w (acc_tI hT) h
  -- The frame dies on return.
  have hret0 : ∀ (k' : Cont) M, k'.scopes = List.range' (m.next + 3) 2 ++ List.range' m.next 3 →
      RF (nEntry L u m (.blk bs off .whole) mN pos) M → Exec L E log Q (.ret (.int R) k' (nA u m.next) stk M) := by
    intro k' M hsc hF
    have e : M.freeAll k'.scopes = (M.freeAll (List.range' (nEntry L u m (.blk bs off .whole) mN pos).next 2)).freeAll
        (List.range' m.next 3) := by
      rw [hsc, freeAll_append, hEn]
    have hK := Keeps.frame hok.fresh hokE.fresh hE hF.pushed (Keeps.refl hF.ok.fresh)
    obtain ⟨pl, hpl⟩ := hF.ok.minv.consistent
    have hC := Keeps.frame_consistent hokE.fresh hE hF.pushed (Keeps.refl hF.ok.fresh) hpl
    refine hk k' M _ rfl rfl ?_ ?_
    · rw [e]; exact hK
    · rw [e]; exact hok.keeps hK ⟨_, hC⟩
  -- The locals.
  rw [nextBody_body]; unfold nextBodyC
  have hloc : ∀ x ∈ ["setwd", "w"], ∃ lv n al, (nPA u m.next).localVar x = some lv ∧
      LocalObj L.target (L.comps (nPA u m.next).unit) (L.enums (nPA u m.next).unit) lv n al := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨_, 8, 8, nPA_lv (.inl rfl), (nLV_setwd hT).local _ _⟩
    · exact ⟨_, 4, 4, nPA_lv (.inr rfl), (nLV_w hT).obj.local _ _⟩
  obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK hloc hokE
  rw [hEn] at hal hc₁
  refine exec_block hal ?_
  have hcs₁ : CellAt M₁ (m.next + 3) 8 8 := by
    simpa using hc₁ 0 (by decide) (nPA_lv (.inl rfl)) ((nLV_setwd hT).local _ _)
  have hcw₁ : CellAt M₁ (m.next + 4) 4 4 := by
    have := hc₁ 1 (by decide) (nPA_lv (.inr rfl)) ((nLV_w hT).obj.local _ _)
    simpa [Nat.add_assoc] using this
  refine exec_nullSeq (exec_initNone (n := 8) nA_setwd (nA_lv (.inl rfl)) rfl (by rw [hT]; rfl) fun R₁ hR₁ => ?_)
  refine exec_nullSeq (exec_initNone (n := 4) nA_w (nA_lv (.inr rfl)) rfl (by rw [hT]; rfl) fun R₂ hR₂ => ?_)
  have hpR₁ := hp₁.resetOf (b := m.next + 3) (by rw [hEn]; bomega) hR₁
  have hokR₁ := hok₁.resetOf (priv hEn hp₁ (m.next + 3) (by bomega) (by bomega)) hR₁
  have hpR₂ := hpR₁.resetOf (b := m.next + 4) (by rw [hEn]; bomega) hR₂
  have hokR₂ := hokR₁.resetOf (priv hEn hpR₁ (m.next + 4) (by bomega) (by bomega)) hR₂
  have hcsR : CellAt R₂ (m.next + 3) 8 8 := resetOf_cellAt hR₂ (resetOf_cellAt hR₁ hcs₁)
  have hcwR : CellAt R₂ (m.next + 4) 4 4 := resetOf_cellAt hR₂ (resetOf_cellAt hR₁ hcw₁)
  have hF₀ : RF (nEntry L u m (.blk bs off .whole) mN pos) R₂ := ⟨hpR₂, hokR₂⟩
  -- `if (m == 1)`
  refine exec_nullSeq ?_
  unfold stM1
  refine exec_ite (pv_cmp rfl rfl rfl (pv_m _ _ (hmM hF₀)) pv_cst) (fun h1 => ?_) (fun h1 => ?_)
  · have hm1 : mN = 1 := by
      refine Classical.byContradiction fun h => ?_; simp [cmpNum] at h1; omega
    subst hm1
    -- `if (setwd == 0) return -1; else return FIRSTBITNZ(setwd);`
    have tail : ∀ (x : Nat) M, RF (nEntry L u m (.blk bs off .whole) 1 pos) M →
        cellVal M (m.next + 3) 8 false 8 = some (x : Int) → x < 2 ^ 64 → scanC ws 1 1 0 x = R →
        ∀ K' : Cont, K'.scopes = List.range' (m.next + 3) 2 ++ List.range' m.next 3 →
        Exec L E log Q (.stmt stM1Ret K' (nA u m.next) stk M) := by
      intro x M hF hx hx64 hsc K' hK'
      unfold stM1Ret
      refine exec_ite (pv_cmp rfl rfl rfl (pv_sw hT hx _ _) (pv_zeroUL hT)) (fun h => ?_) (fun h => ?_)
      · have hx0 : x = 0 := by
          refine Classical.byContradiction fun h' => ?_; simp [cmpNum, h'] at h
        subst hx0
        refine exec_ret pv_neg1 ?_
        have e : (-1 : Int) = R := by rw [← hsc]; simp [scanC]
        rw [e]; exact hret0 _ _ hK' hF
      · have hx0 : x ≠ 0 := by intro h'; subst h'; simp [cmpNum] at h
        refine exec_retCS (cs_fb hT hx hx64 hL.unit hL.resolve (hLBM hF) _) ?_
        have e : (fbN x : Int) = R := by rw [← hsc]; simp [scanC, hx0]
        rw [e]; exact hret0 _ _ hK' hF
    refine exec_block_nil (exec_nullSeq ?_)
    unfold stM1Pos
    refine exec_ite (pv_cmp rfl rfl rfl (pv_pos _ _ (hposM hF₀)) pv_cst) (fun h2 => ?_) (fun h2 => ?_)
    · have hneg : pos < 0 := by
        refine Classical.byContradiction fun h => ?_; simp [cmpNum] at h2; omega
      simp only [hneg, ↓reduceIte] at hR
      refine exec_assignStmt ⟨⟨.local "setwd", tSW, _, rfl, nA_setwd, rfl,
        nA_declVol (.inr (.inr (.inr (.inl rfl)))), acc_tSW hT⟩, hcsR,
        pv_setAt (k := 0) hT (hSM hF₀) (hpM hF₀) pv_cst (by omega) _ _ _ _ _⟩ (exec_nullSeq ?_)
      have hwl := wordN_lt ws 0
      refine tail (wordN ws 0) _ (RF.store (c := m.next + 3) hEn hF₀ (by bomega) (by bomega) 8 _) ?_ hwl hR _
        (by simp [Cont.scopes])
      rw [cellVal_storeMem' hcsR, wrapInt_unsigned' (by omega) (by have := hwl; omega)]
    · have hnn : 0 ≤ pos := by
        refine Classical.byContradiction fun h => ?_; simp [cmpNum] at h2; omega
      have hp64 : pos.toNat < 64 := by omega
      simp only [show ¬ pos < 0 by omega, ↓reduceIte, show pos.toNat / 64 = 0 by omega,
        show pos.toNat % 64 = pos.toNat by omega] at hR
      have hwl := wordN_lt ws 0
      have hpe : pos = ((pos.toNat : Nat) : Int) := by omega
      refine exec_assignStmt (v := ((wordN ws 0 % 2 ^ (63 - pos.toNat) : Nat) : Int))
        ⟨⟨.local "setwd", tSW, _, rfl, nA_setwd, rfl, nA_declVol (.inr (.inr (.inr (.inl rfl)))), acc_tSW hT⟩,
          hcsR, pv_bm (by omega) hwl (pv_setAt (k := 0) hT (hSM hF₀) (hpM hF₀) pv_cst (by omega) _ _ _ _ _)
            (hpe ▸ pv_pos _ _ (hposM hF₀)) rfl rfl⟩ (exec_nullSeq ?_)
      have hlt : wordN ws 0 % 2 ^ (63 - pos.toNat) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hwl
      refine tail _ _ (RF.store (c := m.next + 3) hEn hF₀ (by bomega) (by bomega) 8 _) ?_ hlt hR _
        (by simp [Cont.scopes])
      rw [cellVal_storeMem' hcsR, wrapInt_unsigned' (by omega) (by have := hlt; omega)]
  · -- the scan's start
    have hm1 : mN ≠ 1 := by intro h; simp [cmpNum, h] at h1
    refine exec_nullSeq ?_
    unfold stStart
    have hloop : ∀ (w0 x0 : Nat) M, w0 < mN → NF (nEntry L u m (.blk bs off .whole) mN pos) m.next w0 x0 M →
        scanC ws mN (mN - w0) w0 x0 = R →
        Exec L E log Q (.stmt .null (.seq [] (.endBlock [] (.seq [stLoop] (.endBlock (List.range' (m.next + 3) 2)
          (.endBlock (List.range' m.next 3) .stop))))) (nA u m.next) stk M) := by
      intro w0 x0 M hw0 hF hsc
      refine exec_nullSeqEnd (exec_nullEnd0 (exec_nullSeq ?_))
      exact n_loop hL hok hS hLB hlen hmN hp0 hp1' (fun k' M' hk' hF' => hret0 k' M' (by rw [hk']; simp [Cont.scopes]) hF')
        (mN - w0) w0 x0 M (by omega) hw0 hF hsc
    refine exec_ite (pv_cmp rfl rfl rfl (pv_pos _ _ (hposM hF₀)) pv_cst) (fun h2 => ?_) (fun h2 => ?_)
    · have hneg : pos < 0 := by
        refine Classical.byContradiction fun h => ?_; simp [cmpNum] at h2; omega
      simp only [hneg, ↓reduceIte] at hR
      refine exec_block_nil (exec_nullSeq ?_)
      -- `w = 0;`
      refine exec_assignStmt (v := ((0 : Nat) : Int)) ⟨⟨.local "w", tI, _, rfl, nA_w, rfl,
        nA_declVol (.inr (.inr (.inr (.inr rfl)))), acc_tI hT⟩, hcwR, pv_cst⟩ (exec_nullSeq ?_)
      have hF₁ := RF.store (c := m.next + 4) hEn hF₀ (by bomega) (by bomega) 4 ((0 : Nat) : Int)
      have hcs₁ : CellAt (storeMem R₂ (m.next + 4) 4 ((0 : Nat) : Int)) (m.next + 3) 8 8 :=
        cellAt_storeMem_ne (by bomega) hcsR
      have hw₁ : cellVal (storeMem R₂ (m.next + 4) 4 ((0 : Nat) : Int)) (m.next + 4) 4 true 4 = some ((0 : Nat) : Int) := by
        rw [cellVal_storeMem' hcwR]; rfl
      -- `setwd = set1[0];`
      refine exec_assignStmt ⟨⟨.local "setwd", tSW, _, rfl, nA_setwd, rfl,
        nA_declVol (.inr (.inr (.inr (.inl rfl)))), acc_tSW hT⟩, hcs₁,
        pv_setAt (k := 0) hT (hSM hF₁) (hpM hF₁) pv_cst (by omega) _ _ _ _ _⟩ ?_
      have hwl := wordN_lt ws 0
      refine hloop 0 (wordN ws 0) _ (by omega) ⟨RF.store (c := m.next + 3) hEn hF₁ (by bomega) (by bomega) 8 _,
        ?_, ?_, hwl⟩ (by simpa using hR)
      · rw [cellVal_storeMem_ne (by bomega)]; exact hw₁
      · rw [cellVal_storeMem' hcs₁, wrapInt_unsigned' (by omega) (by have := hwl; omega)]
    · have hnn : 0 ≤ pos := by
        refine Classical.byContradiction fun h => ?_; simp [cmpNum] at h2; omega
      simp only [show ¬ pos < 0 by omega, ↓reduceIte] at hR
      have hw0 : pos.toNat / 64 < mN := by omega
      refine exec_block_nil (exec_nullSeq ?_)
      -- `w = SETWD(pos);`
      refine exec_assignStmt (v := ((pos.toNat / 64 : Nat) : Int)) ⟨⟨.local "w", tI, _, rfl, nA_w, rfl,
        nA_declVol (.inr (.inr (.inr (.inr rfl)))), acc_tI hT⟩, hcwR,
        (pv_arith rfl rfl rfl (pv_pos _ _ (hposM hF₀)) pv_cst).trans (by rw [ia_shr32]; congr 1; omega)⟩
        (exec_nullSeq ?_)
      have hF₁ := RF.store (c := m.next + 4) hEn hF₀ (by bomega) (by bomega) 4 ((pos.toNat / 64 : Nat) : Int)
      have hcs₁ : CellAt (storeMem R₂ (m.next + 4) 4 ((pos.toNat / 64 : Nat) : Int)) (m.next + 3) 8 8 :=
        cellAt_storeMem_ne (by bomega) hcsR
      have hw₁ : cellVal (storeMem R₂ (m.next + 4) 4 ((pos.toNat / 64 : Nat) : Int)) (m.next + 4) 4 true 4 =
          some ((pos.toNat / 64 : Nat) : Int) := by
        rw [cellVal_storeMem' hcwR, wrapInt_signed (by simp; omega) (by simp; omega) (by decide)]
      have hwl := wordN_lt ws (pos.toNat / 64)
      -- `setwd = set1[w] & BITMASK(SETBT(pos));`
      refine exec_assignStmt (v := ((wordN ws (pos.toNat / 64) % 2 ^ (63 - pos.toNat % 64) : Nat) : Int))
        ⟨⟨.local "setwd", tSW, _, rfl, nA_setwd, rfl, nA_declVol (.inr (.inr (.inr (.inl rfl)))), acc_tSW hT⟩,
          hcs₁, pv_bm (by omega) hwl (pv_setAt hT (hSM hF₁) (hpM hF₁) (pv_w _ _ hw₁) (by omega) _ _ _ _ _)
            ((pv_arith rfl rfl rfl (pv_pos _ _ (hposM hF₁)) pv_cst).trans
              (by rw [ia_and32_63 hnn hp1']; congr 1; omega)) rfl rfl⟩ ?_
      have hlt : wordN ws (pos.toNat / 64) % 2 ^ (63 - pos.toNat % 64) < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.mod_le _ _) hwl
      refine hloop _ _ _ hw0 ⟨RF.store (c := m.next + 3) hEn hF₁ (by bomega) (by bomega) 8 _, ?_, ?_, hlt⟩ hR
      · rw [cellVal_storeMem_ne (by bomega)]; exact hw₁
      · rw [cellVal_storeMem' hcs₁, wrapInt_unsigned' (by omega) (by have := hlt; omega)]

end

end LvccNautyProofs.C

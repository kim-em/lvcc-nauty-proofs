/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.C.MaketargetcellBody

/-!
# nautil.c's and naugraph.c's `freedyn` meet `FreedynSpec`, modulo `DynfreeAt`

`nautilFreedyn_blk` (nautil.c:742-748) and `naugraphFreedyn_blk` (naugraph.c:722-730):
the entry by `reach_vcg_entryH` (the Posts add `r = .void`, which a caller's
`reach_vcg_callGStmt` asks), then each `DYNFREE(name, name_sz)` by its named
premise `DynfreeAt` (one per site; it re-points to VCG PR B's `DYNFREE` composite),
through `dynfree_site`. Each site takes its array to `none`; every other array's
state (`Ent`) is carried across it by the premise's survival clause (`ent_carry`),
its blocks apart from the site's by the scratch blocks' distinctness
(`flatten_apart`). The return gives `FreedynSpec`'s `Post`.

INTERIM (until Spec v17): each theorem's precondition adds, to `FreedynSpec`'s,
* the scratch blocks below the entry memory's `next` (v17 item 7);
* the statics of each array unshared (v17 item 21);
* the pointer of each unallocated array null, `NullAt` (v17 item 20, `DynAt none`);
* the scratch blocks pairwise distinct, `Nodup` (v17 item 22 (i)).
`DynfreeAt` takes and gives `NullAt` of the pointer for the same item 20.
-/
namespace LvccNautyProofs.Spec
open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run LvccNautyProofs
open LvccNautyProofs.C.CallFrameSteps

/-- Two members of different lists of a list whose flattening has no duplicates differ. -/
theorem flatten_ne : ∀ {L : List (List BlockId)}, L.flatten.Nodup → ∀ {i j : Nat}, i < j → ∀ (hi : i < L.length)
    (hj : j < L.length) {x y : BlockId}, x ∈ L[i] → y ∈ L[j] → x ≠ y
  | [], _, _, _, _, _, hj, _, _, _, _ => absurd hj (by simp)
  | a :: L, h, i, j, hij, hi, hj, x, y, hx, hy => by
    rw [List.flatten_cons, List.nodup_append] at h
    obtain ⟨-, h2, h3⟩ := h
    match i, j, hij, hi, hj, hx, hy with
    | 0, j + 1, _, _, hj, hx, hy =>
      exact h3 x hx y (List.mem_flatten.2 ⟨_, List.getElem_mem (by simp at hj; omega), hy⟩)
    | i + 1, j + 1, hij, hi, hj, hx, hy =>
      exact flatten_ne h2 (by omega) (by simp at hi; omega) (by simp at hj; omega) hx hy

/-- A scratch array's state with its statics writable and unshared, its pointer null when
unallocated (INTERIM, v17 item 20), and its block writable. -/
structure Ent (M : Mem) (bp bsz : BlockId) (w : Nat) (o : Option (BlockId × Nat)) : Prop where
  dyn : DynAt M bp bsz w o
  wp : WritableAt M bp
  ws : WritableAt M bsz
  up : ∀ blk, M.blocks bp = some blk → blk.shared = false
  us : ∀ blk, M.blocks bsz = some blk → blk.shared = false
  null : o = none → NullAt M bp 0
  wa : ∀ x ∈ (o.map (·.1)).toList, WritableAt M x

section
variable {L : Linked} (NL : NautyLink L) (E : EnvSpec) (I W : State × List Event → Prop) (K : BlockId → Prop)

/-- **`st` is `DYNFREE(name, name_sz)`** (nauty.h:1306, `{ if (name) FREES(name); name = NULL;
name_sz = 0; }`) of unit `u`'s statics `name` (pointer) and `name_sz` (size), elements of
`w` bytes: the named premise of each site, re-pointed to VCG PR B's `DYNFREE` composite.
From the state `o` (any), every execution reaches the continuation with the state
`none`, the old block (if any) freed: the frame over the call (`CallFrame` naming the
statics and the old block), the blocks below `next` kept but those, the other arrays'
`DynAt` kept when their blocks are apart from these, the statics writable and unshared,
and only `Quiet` events. INTERIM (v17 item 20): `NullAt` of the pointer, taken when `o`
is `none` and given after, until `DynAt none` holds it. -/
def DynfreeAt (st : Stmt) (u : Nat) (name szname : String) (w : Nat) : Prop :=
  ∀ {Q : State × List Event → Prop} {log : List Event} {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem}
    {kk : Cont} {stk : List Frame} {o : Option (BlockId × Nat)},
    VCG.IKeep I K → FrB true L m₀ A Sc M → Internal stk → A.unit = u →
    DynAt M (NL.blk u name) (NL.blk u szname) w o →
    (o = none → NullAt M (NL.blk u name) 0) →
    (∀ b ∈ [NL.blk u name, NL.blk u szname], b < m₀.next ∧ WritableAt M b ∧ ¬ K b ∧
      ∀ blk, M.blocks b = some blk → blk.shared = false) →
    (∀ b, K b → b < m₀.next) →
    I (.stmt st kk A stk M, log) →
    (∀ (m₁ M' : Mem) (log' : List Event),
      FrB true L m₁ A Sc M' → (∀ b, K b → b < m₁.next) → m₁.next = m₀.next →
      (∀ b, b ≠ NL.blk u name → b ≠ NL.blk u szname → b ∉ (o.map (·.1)).toList → m₁.blocks b = m₀.blocks b) →
      (∃ cs, LvccNautyProofs.Spec.CallFrame m₀ m₁ ([NL.blk u name, NL.blk u szname] ++ (o.map (·.1)).toList) cs) →
      M.next ≤ M'.next →
      (∀ b, b < M.next → b ≠ NL.blk u name → b ≠ NL.blk u szname → b ∉ (o.map (·.1)).toList →
        M'.blocks b = M.blocks b) →
      DynAt M' (NL.blk u name) (NL.blk u szname) w none → NullAt M' (NL.blk u name) 0 →
      (∀ bp' bsz' w' o'', bp' ∉ [NL.blk u name, NL.blk u szname] → bsz' ∉ [NL.blk u name, NL.blk u szname] →
        bp' < M.next → bsz' < M.next → 0 < w' →
        (∀ x ∈ (o''.map (·.1)).toList, x < M.next ∧ x ∉ (o.map (·.1)).toList) →
        DynAt M bp' bsz' w' o'' → DynAt M' bp' bsz' w' o'') →
      (∀ b ∈ [NL.blk u name, NL.blk u szname], WritableAt M' b ∧ ∀ blk, M'.blocks b = some blk → blk.shared = false) →
      (∃ evs, log' = log ++ evs ∧ Quiet evs) →
      I (.stmt .null kk A stk M', log') → Reach (openLTS L E) I W Q (.stmt .null kk A stk M', log')) →
    Reach (openLTS L E) I W Q (.stmt st kk A stk M, log)

variable {NL E I W K}

/-- **One `DYNFREE` site, on `Ent`**: the site's array to `none`, every other array's
`Ent` kept when its blocks are below `next` and apart from the site's. -/
theorem dynfree_site {st : Stmt} {u : Nat} {name szname : String} {w : Nat} (hD : DynfreeAt NL E I W K st u name szname w)
    {Q : State × List Event → Prop} {log : List Event} {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem}
    {kk : Cont} {stk : List Frame} {o : Option (BlockId × Nat)}
    (hIK : VCG.IKeep I K) (hF : FrB true L m₀ A Sc M) (hstk : Internal stk) (hu : A.unit = u)
    (hE : Ent M (NL.blk u name) (NL.blk u szname) w o)
    (hlt : NL.blk u name < m₀.next ∧ NL.blk u szname < m₀.next) (hnK : ¬ K (NL.blk u name) ∧ ¬ K (NL.blk u szname))
    (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt st kk A stk M, log))
    (hk : ∀ (m₁ M' : Mem) (log' : List Event),
      FrB true L m₁ A Sc M' → (∀ b, K b → b < m₁.next) → m₁.next = m₀.next →
      (∃ cs, LvccNautyProofs.Spec.CallFrame m₀ m₁ ([NL.blk u name, NL.blk u szname] ++ (o.map (·.1)).toList) cs) →
      M.next ≤ M'.next →
      (∀ b, b < M.next → b ≠ NL.blk u name → b ≠ NL.blk u szname → b ∉ (o.map (·.1)).toList →
        M'.blocks b = M.blocks b) →
      Ent M' (NL.blk u name) (NL.blk u szname) w none →
      (∀ bp' bsz' w' o'', bp' ∉ [NL.blk u name, NL.blk u szname] → bsz' ∉ [NL.blk u name, NL.blk u szname] →
        bp' ∉ (o.map (·.1)).toList → bsz' ∉ (o.map (·.1)).toList →
        bp' < M.next → bsz' < M.next → 0 < w' →
        (∀ x ∈ (o''.map (·.1)).toList, x < M.next ∧ x ∉ (o.map (·.1)).toList ∧ x ∉ [NL.blk u name, NL.blk u szname]) →
        Ent M bp' bsz' w' o'' → Ent M' bp' bsz' w' o'') →
      (∃ evs, log' = log ++ evs ∧ Quiet evs) →
      I (.stmt .null kk A stk M', log') → Reach (openLTS L E) I W Q (.stmt .null kk A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt st kk A stk M, log) := by
  refine hD hIK hF hstk hu hE.dyn hE.null ?_ hK hI ?_
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨hlt.1, hE.wp, hnK.1, hE.up⟩
    · exact ⟨hlt.2, hE.ws, hnK.2, hE.us⟩
  intro m₁ M' log' hF' hK' hm hmb hcf hn hMb hdyn hnull hsurv hst hq hI'
  refine hk m₁ M' log' hF' hK' hm hcf hn hMb ?_ ?_ hq hI'
  · have h1 := hst (NL.blk u name) (by simp); have h2 := hst (NL.blk u szname) (by simp)
    exact ⟨hdyn, h1.1, h2.1, h1.2, h2.2, fun _ => hnull, by simp⟩
  · intro bp' bsz' w' o'' h1 h2 h3 h4 h5 h6 hw h7 he
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 h2
    have ep := hMb bp' h5 h1.1 h1.2 h3
    have es := hMb bsz' h6 h2.1 h2.2 h4
    refine ⟨hsurv bp' bsz' w' o'' (by simp [h1.1, h1.2]) (by simp [h2.1, h2.2]) h5 h6 hw
      (fun x hx => ⟨(h7 x hx).1, (h7 x hx).2.1⟩) he.dyn, writableAt_of_blocks ep he.wp, writableAt_of_blocks es he.ws,
      fun blk hb => he.up blk (ep ▸ hb), fun blk hb => he.us blk (es ▸ hb),
      fun h0 => nullAt_of_blocks ep (he.null h0), fun x hx => ?_⟩
    have := h7 x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    exact writableAt_of_blocks (hMb x this.1 this.2.2.1 this.2.2.2 this.2.1) (he.wa x hx)
end

/-- `flatten_ne`, either order: a member of the `i`th list is not in the `j`th. -/
theorem flatten_apart {L : List (List BlockId)} (h : L.flatten.Nodup) {i j : Nat} (hij : i ≠ j) (hi : i < L.length)
    (hj : j < L.length) : ∀ x ∈ L[i], x ∉ L[j] := by
  intro x hx hy
  rcases Nat.lt_or_gt_of_ne hij with h' | h'
  · exact flatten_ne h h' hi hj hx hy rfl
  · exact flatten_ne h h' hj hi hy hx rfl

/-- `Ent` carried across a `DYNFREE` site by its survival clause. -/
theorem ent_carry {M M' : Mem} {bp bsz : BlockId} {o : Option (BlockId × Nat)}
    {bp' bsz' : BlockId} {w' : Nat} {o'' : Option (BlockId × Nat)}
    (hsurv : ∀ bp' bsz' w' o'', bp' ∉ [bp, bsz] → bsz' ∉ [bp, bsz] →
        bp' ∉ (o.map (·.1)).toList → bsz' ∉ (o.map (·.1)).toList →
        bp' < M.next → bsz' < M.next → 0 < w' →
        (∀ x ∈ (o''.map (·.1)).toList, x < M.next ∧ x ∉ (o.map (·.1)).toList ∧ x ∉ [bp, bsz]) →
        Ent M bp' bsz' w' o'' → Ent M' bp' bsz' w' o'')
    (hA : ∀ x ∈ [bp', bsz'] ++ (o''.map (·.1)).toList, x ∉ [bp, bsz] ++ (o.map (·.1)).toList)
    (hlt : ∀ x ∈ [bp', bsz'] ++ (o''.map (·.1)).toList, x < M.next) (hw : 0 < w') (he : Ent M bp' bsz' w' o'') :
    Ent M' bp' bsz' w' o'' := by
  have hA' : ∀ x ∈ [bp', bsz'] ++ (o''.map (·.1)).toList, x ∉ [bp, bsz] ∧ x ∉ (o.map (·.1)).toList :=
    fun x hx => ⟨fun h => hA x hx (List.mem_append_left _ h), fun h => hA x hx (List.mem_append_right _ h)⟩
  exact hsurv bp' bsz' w' o'' (hA' _ (by simp)).1 (hA' _ (by simp)).1 (hA' _ (by simp)).2 (hA' _ (by simp)).2
    (hlt _ (by simp)) (hlt _ (by simp)) hw
    (fun x hx => ⟨hlt x (List.mem_append_right _ hx), (hA' x (List.mem_append_right _ hx)).2,
      (hA' x (List.mem_append_right _ hx)).1⟩) he

/-- `Ent` at a memory agreeing with the entry memory on the array's blocks, with the same choices. -/
theorem ent_of {m M : Mem} (hch : SameChoice m M) {bp bsz : BlockId} {w : Nat} {o : Option (BlockId × Nat)} (hw : 0 < w)
    (hbl : ∀ x ∈ [bp, bsz] ++ (o.map (·.1)).toList, M.blocks x = m.blocks x)
    (hD : DynAt m bp bsz w o) (hW : ∀ x ∈ [bp, bsz] ++ (o.map (·.1)).toList, WritableAt m x)
    (hUp : ∀ blk, m.blocks bp = some blk → blk.shared = false) (hUs : ∀ blk, m.blocks bsz = some blk → blk.shared = false)
    (hN : o = none → NullAt m bp 0) : Ent M bp bsz w o := by
  have ep := hbl bp (by simp); have es := hbl bsz (by simp)
  exact ⟨dynAt_of_blocks hch hw ep es (fun x hx => hbl x (List.mem_append_right _ hx)) hD,
    writableAt_of_blocks ep (hW bp (by simp)), writableAt_of_blocks es (hW bsz (by simp)),
    fun blk hb => hUp blk (ep ▸ hb), fun blk hb => hUs blk (es ▸ hb), fun h0 => nullAt_of_blocks ep (hN h0),
    fun x hx => writableAt_of_blocks (hbl x (List.mem_append_right _ hx)) (hW x (List.mem_append_right _ hx))⟩

/-- `ChangesOnly` followed by a call's frame. -/
theorem sco_cf {m M₁ M₂ : Mem} {bs₁ bs₂ : List BlockId} (h₁ : ChangesOnly m M₁ bs₁)
    (h₂ : ∃ cs, CallFrame M₁ M₂ bs₂ cs) : ChangesOnly m M₂ (bs₁ ++ bs₂) := by
  obtain ⟨cs₁, h₁⟩ := h₁; obtain ⟨cs₂, h₂⟩ := h₂
  exact ⟨_, callFrame_of_keepsOn (VerifiedCC.Logic.KeepsOn.trans (keepsOn_of_callFrame h₁) (keepsOn_of_callFrame h₂))⟩

c_body fdB := (fb uNaugraph "naugraph_freedyn").body

/-- The five scratch arrays `naugraph_freedyn` sees: `nautil`'s `workperm`, `naugraph`'s
`workperm`, `workset`, `bucket`, and `dnwork`. -/
def fdSegs {L : Linked} (S : NautyLink L) (d : Dyns) (dw : Option (BlockId × Nat)) : List (List BlockId) :=
  [[S.blk 1 "workperm", S.blk 1 "workperm_sz"] ++ (d.nuWorkperm.map (·.1)).toList,
   [S.blk 2 "workperm", S.blk 2 "workperm_sz"] ++ (d.ngWorkperm.map (·.1)).toList,
   [S.blk 2 "workset", S.blk 2 "workset_sz"] ++ (d.ngWorkset.map (·.1)).toList,
   [S.blk 2 "bucket", S.blk 2 "bucket_sz"] ++ (d.ngBucket.map (·.1)).toList,
   [S.blk 2 "dnwork", S.blk 2 "dnwork_sz"] ++ (dw.map (·.1)).toList]

theorem fdSegs_flatten {L : Linked} (S : NautyLink L) (n : Nat) (d : Dyns) (dw : Option (BlockId × Nat)) :
    (fdSegs S d dw).flatten = dynBlocks S n d ++ dnworkBlocks S dw := by
  simp [fdSegs, dynBlocks, dynTable, dnworkBlocks, uNaugraph]

theorem seg_sub (xs : List BlockId) {o o' : Option (BlockId × Nat)} (h : o' = o ∨ o' = none) :
    (xs ++ (o'.map (·.1)).toList).Sublist (xs ++ (o.map (·.1)).toList) := by
  rcases h with rfl | rfl
  · exact List.Sublist.refl _
  · simp

/-- Clearing a unit's arrays keeps a sublist of the scratch blocks. -/
theorem dynBlocks_clear_sublist {L : Linked} (S : NautyLink L) (n : Nat) (d : Dyns) (u : Nat) :
    (dynBlocks S n (d.clear u)).Sublist (dynBlocks S n d) := by
  have k : ∀ o : Option (BlockId × Nat), o = o ∨ o = none := fun _ => .inl rfl
  have z : ∀ o : Option (BlockId × Nat), (none : Option (BlockId × Nat)) = o ∨ (none : Option (BlockId × Nat)) = none :=
    fun _ => .inr rfl
  unfold dynBlocks dynTable Dyns.clear
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  split
  · exact ((seg_sub _ (z _)).append ((seg_sub _ (k _)).append ((seg_sub _ (k _)).append (seg_sub _ (k _)))))
  · split
    · exact ((seg_sub _ (k _)).append ((seg_sub _ (z _)).append ((seg_sub _ (z _)).append (seg_sub _ (z _)))))
    · exact List.Sublist.refl _

theorem dynsNodup_clear {L : Linked} {S : NautyLink L} {n : Nat} {d : Dyns} (u : Nat)
    (h : (dynBlocks S n d).Nodup) : (dynBlocks S n (d.clear u)).Nodup :=
  h.sublist (dynBlocks_clear_sublist S n d u)

set_option maxHeartbeats 4000000 in
/-- **`naugraph_freedyn` meets `FreedynSpec` (unit 2)**, modulo each site's `DynfreeAt`:
`FreedynSpec`'s Pre (v17: the statics unshared, the blocks apart and distinct, below `next`),
and its Post with `r = .void`. -/
theorem naugraphFreedyn_blk {L : Linked} (S : NautyLink L) {E : EnvSpec} {I W : State × List Event → Prop}
    (hI : IFits S I) (n : Nat) (d : Dyns) (dw : Option (BlockId × Nat))
    (hD1 : ∀ p K, DynfreeAt S E I W K (fdB.L727_5 p) uNaugraph "workset" "workset_sz" 8)
    (hD2 : ∀ p K, DynfreeAt S E I W K (fdB.L728_5 p) uNaugraph "workperm" "workperm_sz" 4)
    (hD3 : ∀ p K, DynfreeAt S E I W K (fdB.L729_5 p) uNaugraph "bucket" "bucket_sz" 4)
    (hD4 : ∀ p K, DynfreeAt S E I W K (fdB.L730_5 p) uNaugraph "dnwork" "dnwork_sz" 8) :
    OpenSpec L E I W uNaugraph (fd uNaugraph "naugraph_freedyn") (fb uNaugraph "naugraph_freedyn")
      (fun _ args m => AllTables S m ∧ ArgsAre m args [] ∧ DynsAt S m n d ∧
        (uNaugraph = uNaugraph → DynAt m (S.blk uNaugraph "dnwork") (S.blk uNaugraph "dnwork_sz") 8 dw ∧
          (∀ b ∈ [S.blk uNaugraph "dnwork", S.blk uNaugraph "dnwork_sz"], ∀ blk, m.blocks b = some blk →
            blk.shared = false) ∧
          DynBlkApart S dw ∧ (dynBlocks S n d ++ dnworkBlocks S dw).Nodup) ∧
        Writes S m (dynBlocks S n d ++ if uNaugraph = uNaugraph then dnworkBlocks S dw else []) ∧
        ∀ b ∈ (dynBlocks S n d ++ if uNaugraph = uNaugraph then dnworkBlocks S dw else []), b < m.next)
      (fun log _ m r log' M => (∃ evs, log' = log ++ evs ∧ Quiet evs) ∧ DynsAt S M n (d.clear uNaugraph) ∧
        Writes S M (dynBlocks S n (d.clear uNaugraph)) ∧
        (uNaugraph = uNaugraph → DynAt M (S.blk uNaugraph "dnwork") (S.blk uNaugraph "dnwork_sz") 8 none) ∧
        ChangesOnly m M (dynBlocks S n d ++ if uNaugraph = uNaugraph then dnworkBlocks S dw else []) ∧ r = .void) := by
  obtain ⟨Kp, hIK, hKc, -⟩ := hI
  rintro log Q m stk args hstk hIe hok ⟨hAT, hArgs, hDA0, hDw0, hWr, hlt⟩ hk
  have hargs : args = [] := by cases args <;> simp_all [ArgsAre]
  subst hargs
  simp only [↓reduceIte, forall_const] at hDw0 hWr hlt ⊢
  obtain ⟨hDw, hUd, -, hnd⟩ := hDw0
  have hDA : ∀ e ∈ dynTable n d, DynAt m (S.blk e.1 e.2.1) (S.blk e.1 e.2.2.1) e.2.2.2.1 e.2.2.2.2.2 :=
    fun e he => (hDA0.1 e he).1
  have hNul : ∀ e ∈ dynTable n d, e.2.2.2.2.2 = none → NullAt m (S.blk e.1 e.2.1) 0 := fun e he h0 => by
    have h := hDA e he; rw [h0] at h; exact h.2
  have hNulD : dw = none → NullAt m (S.blk uNaugraph "dnwork") 0 := fun h0 => by subst h0; exact hDw.2
  have hUns : ∀ s ∈ fdSegs S d dw, ∀ b ∈ s.take 2, ∀ blk, m.blocks b = some blk → blk.shared = false := by
    intro s hs b hb
    simp only [fdSegs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact (hDA0.1 (1, "workperm", "workperm_sz", 4, n, d.nuWorkperm) (by simp [dynTable])).2.1 b (by simpa using hb)
    · exact (hDA0.1 (2, "workperm", "workperm_sz", 4, n, d.ngWorkperm) (by simp [dynTable])).2.1 b (by simpa using hb)
    · exact (hDA0.1 (2, "workset", "workset_sz", 8, TrackerTheorems.Graphs.words n, d.ngWorkset)
        (by simp [dynTable])).2.1 b (by simpa using hb)
    · exact (hDA0.1 (2, "bucket", "bucket_sz", 4, n + 2, d.ngBucket) (by simp [dynTable])).2.1 b (by simpa using hb)
    · exact hUd b (by simpa [uNaugraph] using hb)
  have hfr : Mem.Fresh m := hok.fresh
  unfold VerifiedCC.Logic.VCG.entryState at hIe ⊢
  refine reach_vcg_entryH (xs := []) (ls := []) hok rfl rfl (by decide) ParamsOK.nil' hIe (fun M' hAt hF hI' => ?_)
  obtain ⟨p, hp⟩ := fdB.eq
  rw [hp] at hI' ⊢
  have hK : ∀ b, Kp b → b < m.next := fun b hb => hAT.2.1 b (hKc b hb)
  iterate 2 c_vcg 1
  have hnd' : (fdSegs S d dw).flatten.Nodup := by rw [fdSegs_flatten S n]; exact hnd
  have hin : ∀ s ∈ fdSegs S d dw, ∀ x ∈ s, x ∈ dynBlocks S n d ++ dnworkBlocks S dw := fun s hs x hx => by
    rw [← fdSegs_flatten S n]; exact List.mem_flatten.2 ⟨s, hs, hx⟩
  have hm'n : m.next ≤ M'.next := hF.base.chain.next_le
  have hbl : ∀ b, b < m.next → M'.blocks b = m.blocks b := fun b hb => hF.base.chain.blocks_lt hb
  have hch : SameChoice m M' := ⟨hF.base.chain.choice.1, hF.base.chain.choice.2⟩
  have hs0 : [S.blk 1 "workperm", S.blk 1 "workperm_sz"] ++ (d.nuWorkperm.map (·.1)).toList ∈ fdSegs S d dw := by
    simp [fdSegs]
  have hs1 : [S.blk 2 "workperm", S.blk 2 "workperm_sz"] ++ (d.ngWorkperm.map (·.1)).toList ∈ fdSegs S d dw := by
    simp [fdSegs]
  have hs2 : [S.blk 2 "workset", S.blk 2 "workset_sz"] ++ (d.ngWorkset.map (·.1)).toList ∈ fdSegs S d dw := by
    simp [fdSegs]
  have hs3 : [S.blk 2 "bucket", S.blk 2 "bucket_sz"] ++ (d.ngBucket.map (·.1)).toList ∈ fdSegs S d dw := by
    simp [fdSegs]
  have hs4 : [S.blk 2 "dnwork", S.blk 2 "dnwork_sz"] ++ (dw.map (·.1)).toList ∈ fdSegs S d dw := by
    simp [fdSegs]
  have hE : ∀ {bp bsz : BlockId} {w : Nat} {o : Option (BlockId × Nat)}, 0 < w →
      [bp, bsz] ++ (o.map (·.1)).toList ∈ fdSegs S d dw → DynAt m bp bsz w o → (o = none → NullAt m bp 0) →
      Ent M' bp bsz w o := by
    intro bp bsz w o hw hs hD hN
    have hU := hUns _ hs
    simp only [List.take_append_of_le_length (by simp : 2 ≤ [bp, bsz].length), List.take_succ_cons,
      List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hU
    exact ent_of hch hw (fun x hx => hbl x (hlt x (hin _ hs x hx))) hD (fun x hx => (hWr x (hin _ hs x hx)).1)
      (hU bp (.inl rfl)) (hU bsz (.inr rfl)) hN
  have E0 := hE (by simp) hs0 (hDA (1, "workperm", "workperm_sz", 4, n, d.nuWorkperm) (by simp [dynTable]))
    (hNul (1, "workperm", "workperm_sz", 4, n, d.nuWorkperm) (by simp [dynTable]))
  have E1 := hE (by simp) hs1 (hDA (2, "workperm", "workperm_sz", 4, n, d.ngWorkperm) (by simp [dynTable]))
    (hNul (2, "workperm", "workperm_sz", 4, n, d.ngWorkperm) (by simp [dynTable]))
  have E2 := hE (by simp) hs2 (hDA (2, "workset", "workset_sz", 8, TrackerTheorems.Graphs.words n, d.ngWorkset)
    (by simp [dynTable])) (hNul (2, "workset", "workset_sz", 8, TrackerTheorems.Graphs.words n, d.ngWorkset)
    (by simp [dynTable]))
  have E3 := hE (by simp) hs3 (hDA (2, "bucket", "bucket_sz", 4, n + 2, d.ngBucket) (by simp [dynTable]))
    (hNul (2, "bucket", "bucket_sz", 4, n + 2, d.ngBucket) (by simp [dynTable]))
  have E4 := hE (by simp) hs4 hDw hNulD
  have hlt' : ∀ s ∈ fdSegs S d dw, ∀ x ∈ s, x < m.next := fun s hs x hx => hlt x (hin s hs x hx)
  have hnK : ∀ s ∈ fdSegs S d dw, ∀ x ∈ s, ¬ Kp x := fun s hs x hx hk => (hWr x (hin s hs x hx)).2 (hKc x hk)
  have Ap : ∀ i j, i ≠ j → (hi : i < 5) → (hj : j < 5) →
      ∀ x ∈ (fdSegs S d dw)[i]'(by simp [fdSegs]; omega), x ∉ (fdSegs S d dw)[j]'(by simp [fdSegs]; omega) :=
    fun i j hij hi hj => flatten_apart hnd' hij _ _
  -- site 1: workset
  refine dynfree_site (hD1 p Kp) hIK hF hstk rfl E2 ⟨hlt' _ hs2 _ (by simp [uNaugraph]), hlt' _ hs2 _ (by simp [uNaugraph])⟩
    ⟨hnK _ hs2 _ (by simp [uNaugraph]), hnK _ hs2 _ (by simp [uNaugraph])⟩ (fun b hb => by simpa using hK b hb) (by assumption) ?_
  intro m₁ M₁ log₁ hF₁ hK₁ hm₁ hcf₁ hn₁ hMb₁ E2' hsv₁ hq₁ hI₁
  have lt1 : ∀ s ∈ fdSegs S d dw, ∀ x ∈ s, x < M'.next := fun s hs x hx => Nat.lt_of_lt_of_le (hlt' s hs x hx) hm'n
  have E0₁ := ent_carry hsv₁ (Ap 0 2 (by decide) (by decide) (by decide)) (lt1 _ hs0) (by simp) E0
  have E1₁ := ent_carry hsv₁ (Ap 1 2 (by decide) (by decide) (by decide)) (lt1 _ hs1) (by simp) E1
  have E3₁ := ent_carry hsv₁ (Ap 3 2 (by decide) (by decide) (by decide)) (lt1 _ hs3) (by simp) E3
  have E4₁ := ent_carry hsv₁ (Ap 4 2 (by decide) (by decide) (by decide)) (lt1 _ hs4) (by simp) E4
  iterate 2 c_vcg 1
  -- site 2: workperm
  refine dynfree_site (hD2 p Kp) hIK hF₁ hstk rfl E1₁ ⟨hm₁ ▸ hlt' _ hs1 _ (by simp [uNaugraph]), hm₁ ▸ hlt' _ hs1 _ (by simp [uNaugraph])⟩
    ⟨hnK _ hs1 _ (by simp [uNaugraph]), hnK _ hs1 _ (by simp [uNaugraph])⟩ (fun b hb => by simpa using hK₁ b hb) (by assumption) ?_
  intro m₂ M₂ log₂ hF₂ hK₂ hm₂ hcf₂ hn₂ hMb₂ E1' hsv₂ hq₂ hI₂
  have lt2 : ∀ s ∈ fdSegs S d dw, ∀ x ∈ s, x < M₁.next := fun s hs x hx => Nat.lt_of_lt_of_le (lt1 s hs x hx) hn₁
  have E0₂ := ent_carry hsv₂ (Ap 0 1 (by decide) (by decide) (by decide)) (lt2 _ hs0) (by simp) E0₁
  have E2₂ := ent_carry hsv₂ (fun x hx => Ap 2 1 (by decide) (by decide) (by decide) x (List.mem_append_left _ (by simpa [uNaugraph] using hx)))
    (fun x hx => lt2 _ hs2 x (List.mem_append_left _ (by simpa [uNaugraph] using hx))) (by simp) E2'
  have E3₂ := ent_carry hsv₂ (Ap 3 1 (by decide) (by decide) (by decide)) (lt2 _ hs3) (by simp) E3₁
  have E4₂ := ent_carry hsv₂ (Ap 4 1 (by decide) (by decide) (by decide)) (lt2 _ hs4) (by simp) E4₁
  iterate 2 c_vcg 1
  -- site 3: bucket
  refine dynfree_site (hD3 p Kp) hIK hF₂ hstk rfl E3₂
    ⟨hm₂ ▸ hm₁ ▸ hlt' _ hs3 _ (by simp [uNaugraph]), hm₂ ▸ hm₁ ▸ hlt' _ hs3 _ (by simp [uNaugraph])⟩
    ⟨hnK _ hs3 _ (by simp [uNaugraph]), hnK _ hs3 _ (by simp [uNaugraph])⟩ (fun b hb => by simpa using hK₂ b hb) (by assumption) ?_
  intro m₃ M₃ log₃ hF₃ hK₃ hm₃ hcf₃ hn₃ hMb₃ E3' hsv₃ hq₃ hI₃
  have lt3 : ∀ s ∈ fdSegs S d dw, ∀ x ∈ s, x < M₂.next := fun s hs x hx => Nat.lt_of_lt_of_le (lt2 s hs x hx) hn₂
  have E0₃ := ent_carry hsv₃ (Ap 0 3 (by decide) (by decide) (by decide)) (lt3 _ hs0) (by simp) E0₂
  have E1₃ := ent_carry hsv₃ (fun x hx => Ap 1 3 (by decide) (by decide) (by decide) x (List.mem_append_left _ (by simpa [uNaugraph] using hx)))
    (fun x hx => lt3 _ hs1 x (List.mem_append_left _ (by simpa [uNaugraph] using hx))) (by simp) E1'
  have E2₃ := ent_carry hsv₃ (fun x hx => Ap 2 3 (by decide) (by decide) (by decide) x (List.mem_append_left _ (by simpa [uNaugraph] using hx)))
    (fun x hx => lt3 _ hs2 x (List.mem_append_left _ (by simpa [uNaugraph] using hx))) (by simp) E2₂
  have E4₃ := ent_carry hsv₃ (Ap 4 3 (by decide) (by decide) (by decide)) (lt3 _ hs4) (by simp) E4₂
  iterate 2 c_vcg 1
  -- site 4: dnwork
  refine dynfree_site (hD4 p Kp) hIK hF₃ hstk rfl E4₃
    ⟨hm₃ ▸ hm₂ ▸ hm₁ ▸ hlt' _ hs4 _ (by simp [uNaugraph]), hm₃ ▸ hm₂ ▸ hm₁ ▸ hlt' _ hs4 _ (by simp [uNaugraph])⟩
    ⟨hnK _ hs4 _ (by simp [uNaugraph]), hnK _ hs4 _ (by simp [uNaugraph])⟩ (fun b hb => by simpa using hK₃ b hb) (by assumption) ?_
  intro m₄ M₄ log₄ hF₄ hK₄ hm₄ hcf₄ hn₄ hMb₄ E4' hsv₄ hq₄ hI₄
  have lt4 : ∀ s ∈ fdSegs S d dw, ∀ x ∈ s, x < M₃.next := fun s hs x hx => Nat.lt_of_lt_of_le (lt3 s hs x hx) hn₃
  have E0₄ := ent_carry hsv₄ (Ap 0 4 (by decide) (by decide) (by decide)) (lt4 _ hs0) (by simp) E0₃
  have E1₄ := ent_carry hsv₄ (fun x hx => Ap 1 4 (by decide) (by decide) (by decide) x (List.mem_append_left _ (by simpa [uNaugraph] using hx)))
    (fun x hx => lt4 _ hs1 x (List.mem_append_left _ (by simpa [uNaugraph] using hx))) (by simp) E1₃
  have E2₄ := ent_carry hsv₄ (fun x hx => Ap 2 4 (by decide) (by decide) (by decide) x (List.mem_append_left _ (by simpa [uNaugraph] using hx)))
    (fun x hx => lt4 _ hs2 x (List.mem_append_left _ (by simpa [uNaugraph] using hx))) (by simp) E2₃
  have E3₄ := ent_carry hsv₄ (fun x hx => Ap 3 4 (by decide) (by decide) (by decide) x (List.mem_append_left _ (by simpa [uNaugraph] using hx)))
    (fun x hx => lt4 _ hs3 x (List.mem_append_left _ (by simpa [uNaugraph] using hx))) (by simp) E3'
  iterate 16 c_vcg 1
  have hFe := hF₄
  refine Only.reachSame hIK only_nullStop rfl rfl ‹I (.stmt .null .stop _ _ _, _)› fun hI₅ => ?_
  obtain ⟨hkp, hok'⟩ := hFe.ret (k := .stop) (by simp [scopes, Cont.scopes])
  have hKH := KeepsB.true_iff.mp hkp
  simp only [Cont.scopes, Mem.freeAll] at hKH hok'
  obtain ⟨e1, rfl, q1⟩ := hq₁; obtain ⟨e2, rfl, q2⟩ := hq₂; obtain ⟨e3, rfl, q3⟩ := hq₃; obtain ⟨e4, rfl, q4⟩ := hq₄
  refine hk .stop _ _ .void _ hI₅ rfl rfl (by simpa [Cont.scopes, Mem.freeAll] using hok')
    ⟨⟨e1 ++ e2 ++ e3 ++ e4, by simp, ((q1.append q2).append q3).append q4⟩, ?dA, ?dW, fun _ => ?dn, ?chg, rfl⟩
  case dA =>
    simp only [Cont.scopes, Mem.freeAll]
    refine ⟨fun e he => ?_, dynsNodup_clear _ (List.nodup_append.1 hnd).1⟩
    simp only [dynTable, Dyns.clear, show uNaugraph = 2 from rfl, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, fun b hb blk h => ?_, ?_⟩
    all_goals first
      | exact E0₄.dyn | exact E1₄.dyn | exact E2₄.dyn | exact E3₄.dyn
      | (intro _ _ h; cases h; done)
      | exact (hDA0.1 (1, "workperm", "workperm_sz", 4, n, d.nuWorkperm) (by simp [dynTable])).2.2
      | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
         rcases hb with rfl | rfl
         all_goals first | exact E0₄.up blk h | exact E0₄.us blk h | exact E1₄.up blk h | exact E1₄.us blk h | exact E2₄.up blk h | exact E2₄.us blk h | exact E3₄.up blk h | exact E3₄.us blk h)
  case dn => simp only [Cont.scopes, Mem.freeAll]; exact E4'.dyn
  case dW =>
    simp only [Cont.scopes, Mem.freeAll]
    intro b hb
    have hsub : b ∈ dynBlocks S n d := by
      have hb2 := hb
      simp [dynBlocks, dynTable, Dyns.clear, uNaugraph] at hb2
      rcases hb2 with h | h | h | h | h | h | h | h | h
      all_goals first
        | (subst h; simp [dynBlocks, dynTable])
        | (obtain ⟨x, hx⟩ := h; simp [dynBlocks, dynTable, hx])
    refine ⟨?_, (hWr b (List.mem_append_left _ hsub)).2⟩
    simp [dynBlocks, dynTable, Dyns.clear, uNaugraph] at hb
    rcases hb with h | h | h | h | h | h | h | h | h
    all_goals first
      | (subst h; first | exact E0₄.wp | exact E0₄.ws | exact E1₄.wp | exact E1₄.ws | exact E2₄.wp | exact E2₄.ws | exact E3₄.wp | exact E3₄.ws)
      | (obtain ⟨x, hx⟩ := h; exact E0₄.wa b (by simp [hx]))
  case chg =>
    simp only [Cont.scopes, Mem.freeAll, ↓reduceIte]
    refine sco_keepsH (sco_mono (sco_cf (sco_cf (sco_cf hcf₁ hcf₂) hcf₃) hcf₄) ?_) hKH
    intro b hb
    have hb' : b ∈ [[S.blk 2 "workset", S.blk 2 "workset_sz"] ++ (d.ngWorkset.map (·.1)).toList,
        [S.blk 2 "workperm", S.blk 2 "workperm_sz"] ++ (d.ngWorkperm.map (·.1)).toList,
        [S.blk 2 "bucket", S.blk 2 "bucket_sz"] ++ (d.ngBucket.map (·.1)).toList,
        [S.blk 2 "dnwork", S.blk 2 "dnwork_sz"] ++ (dw.map (·.1)).toList].flatten := by
      simpa [uNaugraph] using hb
    obtain ⟨s, hs, hbs⟩ := List.mem_flatten.1 hb'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    all_goals first | exact hin _ hs2 b hbs | exact hin _ hs1 b hbs | exact hin _ hs3 b hbs | exact hin _ hs4 b hbs

/-- info: 'LvccNautyProofs.Spec.naugraphFreedyn_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms naugraphFreedyn_blk

c_body fuB := (fb uNautil "nautil_freedyn").body

/-- The four scratch arrays of `Dyns`. -/
def dynSegs {L : Linked} (S : NautyLink L) (d : Dyns) : List (List BlockId) :=
  [[S.blk 1 "workperm", S.blk 1 "workperm_sz"] ++ (d.nuWorkperm.map (·.1)).toList,
   [S.blk 2 "workperm", S.blk 2 "workperm_sz"] ++ (d.ngWorkperm.map (·.1)).toList,
   [S.blk 2 "workset", S.blk 2 "workset_sz"] ++ (d.ngWorkset.map (·.1)).toList,
   [S.blk 2 "bucket", S.blk 2 "bucket_sz"] ++ (d.ngBucket.map (·.1)).toList]

theorem dynSegs_flatten {L : Linked} (S : NautyLink L) (n : Nat) (d : Dyns) :
    (dynSegs S d).flatten = dynBlocks S n d := by
  simp [dynSegs, dynBlocks, dynTable]

set_option maxHeartbeats 4000000 in
/-- **`nautil_freedyn` meets `FreedynSpec` (unit 1)**, modulo its site's `DynfreeAt`:
`FreedynSpec`'s Pre, and its Post with `r = .void`. -/
theorem nautilFreedyn_blk {L : Linked} (S : NautyLink L) {E : EnvSpec} {I W : State × List Event → Prop}
    (hI : IFits S I) (n : Nat) (d : Dyns) (dw : Option (BlockId × Nat))
    (hD : ∀ p K, DynfreeAt S E I W K (fuB.L748_5 p) uNautil "workperm" "workperm_sz" 4) :
    OpenSpec L E I W uNautil (fd uNautil "nautil_freedyn") (fb uNautil "nautil_freedyn")
      (fun _ args m => AllTables S m ∧ ArgsAre m args [] ∧ DynsAt S m n d ∧
        (uNautil = uNaugraph → DynAt m (S.blk uNaugraph "dnwork") (S.blk uNaugraph "dnwork_sz") 8 dw ∧
          (∀ b ∈ [S.blk uNaugraph "dnwork", S.blk uNaugraph "dnwork_sz"], ∀ blk, m.blocks b = some blk →
            blk.shared = false) ∧
          DynBlkApart S dw ∧ (dynBlocks S n d ++ dnworkBlocks S dw).Nodup) ∧
        Writes S m (dynBlocks S n d ++ if uNautil = uNaugraph then dnworkBlocks S dw else []) ∧
        ∀ b ∈ (dynBlocks S n d ++ if uNautil = uNaugraph then dnworkBlocks S dw else []), b < m.next)
      (fun log _ m r log' M => (∃ evs, log' = log ++ evs ∧ Quiet evs) ∧ DynsAt S M n (d.clear uNautil) ∧
        Writes S M (dynBlocks S n (d.clear uNautil)) ∧
        (uNautil = uNaugraph → DynAt M (S.blk uNaugraph "dnwork") (S.blk uNaugraph "dnwork_sz") 8 none) ∧
        ChangesOnly m M (dynBlocks S n d ++ if uNautil = uNaugraph then dnworkBlocks S dw else []) ∧ r = .void) := by
  obtain ⟨Kp, hIK, hKc, -⟩ := hI
  rintro log Q m stk args hstk hIe hok ⟨hAT, hArgs, hDA0, -, hWr, hlt⟩ hk
  have hargs : args = [] := by cases args <;> simp_all [ArgsAre]
  subst hargs
  have h12 : uNautil ≠ uNaugraph := by decide
  simp only [h12, ↓reduceIte, List.append_nil] at hWr hlt
  have hnd : (dynBlocks S n d).Nodup := hDA0.2
  have hDA : ∀ e ∈ dynTable n d, DynAt m (S.blk e.1 e.2.1) (S.blk e.1 e.2.2.1) e.2.2.2.1 e.2.2.2.2.2 :=
    fun e he => (hDA0.1 e he).1
  have hNul : ∀ e ∈ dynTable n d, e.2.2.2.2.2 = none → NullAt m (S.blk e.1 e.2.1) 0 := fun e he h0 => by
    have h := hDA e he; rw [h0] at h; exact h.2
  have hUns : ∀ s ∈ dynSegs S d, ∀ b ∈ s.take 2, ∀ blk, m.blocks b = some blk → blk.shared = false := by
    intro s hs b hb
    simp only [dynSegs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact (hDA0.1 (1, "workperm", "workperm_sz", 4, n, d.nuWorkperm) (by simp [dynTable])).2.1 b (by simpa using hb)
    · exact (hDA0.1 (2, "workperm", "workperm_sz", 4, n, d.ngWorkperm) (by simp [dynTable])).2.1 b (by simpa using hb)
    · exact (hDA0.1 (2, "workset", "workset_sz", 8, TrackerTheorems.Graphs.words n, d.ngWorkset)
        (by simp [dynTable])).2.1 b (by simpa using hb)
    · exact (hDA0.1 (2, "bucket", "bucket_sz", 4, n + 2, d.ngBucket) (by simp [dynTable])).2.1 b (by simpa using hb)
  unfold VerifiedCC.Logic.VCG.entryState at hIe ⊢
  refine reach_vcg_entryH (xs := []) (ls := []) hok rfl rfl (by decide) ParamsOK.nil' hIe (fun M' hAt hF hI' => ?_)
  obtain ⟨p, hp⟩ := fuB.eq
  rw [hp] at hI' ⊢
  have hK : ∀ b, Kp b → b < m.next := fun b hb => hAT.2.1 b (hKc b hb)
  iterate 2 c_vcg 1
  have hnd' : (dynSegs S d).flatten.Nodup := by rw [dynSegs_flatten S n]; exact hnd
  have hin : ∀ s ∈ dynSegs S d, ∀ x ∈ s, x ∈ dynBlocks S n d := fun s hs x hx => by
    rw [← dynSegs_flatten S n]; exact List.mem_flatten.2 ⟨s, hs, hx⟩
  have hm'n : m.next ≤ M'.next := hF.base.chain.next_le
  have hbl : ∀ b, b < m.next → M'.blocks b = m.blocks b := fun b hb => hF.base.chain.blocks_lt hb
  have hch : SameChoice m M' := ⟨hF.base.chain.choice.1, hF.base.chain.choice.2⟩
  have hs0 : [S.blk 1 "workperm", S.blk 1 "workperm_sz"] ++ (d.nuWorkperm.map (·.1)).toList ∈ dynSegs S d := by
    simp [dynSegs]
  have hs1 : [S.blk 2 "workperm", S.blk 2 "workperm_sz"] ++ (d.ngWorkperm.map (·.1)).toList ∈ dynSegs S d := by
    simp [dynSegs]
  have hs2 : [S.blk 2 "workset", S.blk 2 "workset_sz"] ++ (d.ngWorkset.map (·.1)).toList ∈ dynSegs S d := by
    simp [dynSegs]
  have hs3 : [S.blk 2 "bucket", S.blk 2 "bucket_sz"] ++ (d.ngBucket.map (·.1)).toList ∈ dynSegs S d := by
    simp [dynSegs]
  have hE : ∀ {bp bsz : BlockId} {w : Nat} {o : Option (BlockId × Nat)}, 0 < w →
      [bp, bsz] ++ (o.map (·.1)).toList ∈ dynSegs S d → DynAt m bp bsz w o → (o = none → NullAt m bp 0) →
      Ent M' bp bsz w o := by
    intro bp bsz w o hw hs hD hN
    have hU := hUns _ hs
    simp only [List.take_append_of_le_length (by simp : 2 ≤ [bp, bsz].length), List.take_succ_cons,
      List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hU
    exact ent_of hch hw (fun x hx => hbl x (hlt x (hin _ hs x hx))) hD (fun x hx => (hWr x (hin _ hs x hx)).1)
      (hU bp (.inl rfl)) (hU bsz (.inr rfl)) hN
  have E0 := hE (by simp) hs0 (hDA (1, "workperm", "workperm_sz", 4, n, d.nuWorkperm) (by simp [dynTable]))
    (hNul (1, "workperm", "workperm_sz", 4, n, d.nuWorkperm) (by simp [dynTable]))
  have E1 := hE (by simp) hs1 (hDA (2, "workperm", "workperm_sz", 4, n, d.ngWorkperm) (by simp [dynTable]))
    (hNul (2, "workperm", "workperm_sz", 4, n, d.ngWorkperm) (by simp [dynTable]))
  have E2 := hE (by simp) hs2 (hDA (2, "workset", "workset_sz", 8, TrackerTheorems.Graphs.words n, d.ngWorkset)
    (by simp [dynTable])) (hNul (2, "workset", "workset_sz", 8, TrackerTheorems.Graphs.words n, d.ngWorkset)
    (by simp [dynTable]))
  have E3 := hE (by simp) hs3 (hDA (2, "bucket", "bucket_sz", 4, n + 2, d.ngBucket) (by simp [dynTable]))
    (hNul (2, "bucket", "bucket_sz", 4, n + 2, d.ngBucket) (by simp [dynTable]))
  have hlt' : ∀ s ∈ dynSegs S d, ∀ x ∈ s, x < m.next := fun s hs x hx => hlt x (hin s hs x hx)
  have hnK : ∀ s ∈ dynSegs S d, ∀ x ∈ s, ¬ Kp x := fun s hs x hx hk => (hWr x (hin s hs x hx)).2 (hKc x hk)
  have Ap : ∀ i j, i ≠ j → (hi : i < 4) → (hj : j < 4) →
      ∀ x ∈ (dynSegs S d)[i]'(by simp [dynSegs]; omega), x ∉ (dynSegs S d)[j]'(by simp [dynSegs]; omega) :=
    fun i j hij hi hj => flatten_apart hnd' hij _ _
  refine dynfree_site (hD p Kp) hIK hF hstk rfl E0 ⟨hlt' _ hs0 _ (by simp [uNautil]), hlt' _ hs0 _ (by simp [uNautil])⟩
    ⟨hnK _ hs0 _ (by simp [uNautil]), hnK _ hs0 _ (by simp [uNautil])⟩ (fun b hb => by simpa using hK b hb)
    (by assumption) ?_
  intro m₁ M₁ log₁ hF₁ hK₁ hm₁ hcf₁ hn₁ hMb₁ E0' hsv₁ hq₁ hI₁
  have lt1 : ∀ s ∈ dynSegs S d, ∀ x ∈ s, x < M'.next := fun s hs x hx => Nat.lt_of_lt_of_le (hlt' s hs x hx) hm'n
  have E1₁ := ent_carry hsv₁ (Ap 1 0 (by decide) (by decide) (by decide)) (lt1 _ hs1) (by simp) E1
  have E2₁ := ent_carry hsv₁ (Ap 2 0 (by decide) (by decide) (by decide)) (lt1 _ hs2) (by simp) E2
  have E3₁ := ent_carry hsv₁ (Ap 3 0 (by decide) (by decide) (by decide)) (lt1 _ hs3) (by simp) E3
  iterate 16 c_vcg 1
  have hFe := hF₁
  refine Only.reachSame hIK only_nullStop rfl rfl ‹I (.stmt .null .stop _ _ _, _)› fun hI₅ => ?_
  obtain ⟨hkp, hok'⟩ := hFe.ret (k := .stop) (by simp [scopes, Cont.scopes])
  have hKH := KeepsB.true_iff.mp hkp
  simp only [Cont.scopes, Mem.freeAll] at hKH hok'
  obtain ⟨e1, rfl, q1⟩ := hq₁
  refine hk .stop _ _ .void _ hI₅ rfl rfl (by simpa [Cont.scopes, Mem.freeAll] using hok')
    ⟨⟨e1, rfl, q1⟩, ?dA, ?dW, fun h => absurd h h12, ?chg, rfl⟩
  case dA =>
    simp only [Cont.scopes, Mem.freeAll]
    refine ⟨fun e he => ?_, dynsNodup_clear _ hnd⟩
    simp only [dynTable, Dyns.clear, show uNautil = 1 from rfl, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, fun b hb blk h => ?_, ?_⟩
    all_goals first
      | exact E0'.dyn | exact E1₁.dyn | exact E2₁.dyn | exact E3₁.dyn
      | (intro _ _ h; cases h; done)
      | exact (hDA0.1 (2, "workperm", "workperm_sz", 4, n, d.ngWorkperm) (by simp [dynTable])).2.2
      | exact (hDA0.1 (2, "workset", "workset_sz", 8, TrackerTheorems.Graphs.words n, d.ngWorkset)
          (by simp [dynTable])).2.2
      | exact (hDA0.1 (2, "bucket", "bucket_sz", 4, n + 2, d.ngBucket) (by simp [dynTable])).2.2
      | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
         rcases hb with rfl | rfl
         all_goals first | exact E0'.up blk h | exact E0'.us blk h | exact E1₁.up blk h | exact E1₁.us blk h | exact E2₁.up blk h | exact E2₁.us blk h | exact E3₁.up blk h | exact E3₁.us blk h)
  case dW =>
    simp only [Cont.scopes, Mem.freeAll]
    intro b hb
    have hsub : b ∈ dynBlocks S n d := by
      have hb2 := hb
      simp [dynBlocks, dynTable, Dyns.clear, uNautil] at hb2
      rcases hb2 with h | h | h | h | h | h | h | h | h | h | h
      all_goals first
        | (subst h; simp [dynBlocks, dynTable])
        | (obtain ⟨x, hx⟩ := h; simp [dynBlocks, dynTable, hx])
    refine ⟨?_, (hWr b hsub).2⟩
    simp [dynBlocks, dynTable, Dyns.clear, uNautil] at hb
    rcases hb with h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (subst h; first | exact E0'.wp | exact E0'.ws | exact E1₁.wp | exact E1₁.ws | exact E2₁.wp | exact E2₁.ws | exact E3₁.wp | exact E3₁.ws)
      | (obtain ⟨x, hx⟩ := h; first | (have h' := E1₁.wa b; rw [hx] at h'; exact h' (by simp)) | (have h' := E2₁.wa b; rw [hx] at h'; exact h' (by simp)) | (have h' := E3₁.wa b; rw [hx] at h'; exact h' (by simp)))
  case chg =>
    simp only [Cont.scopes, Mem.freeAll, h12, ↓reduceIte, List.append_nil]
    refine sco_keepsH (sco_mono hcf₁ ?_) hKH
    intro b hb
    exact hin _ hs0 b (by simpa [uNautil] using hb)

/-- info: 'LvccNautyProofs.Spec.nautilFreedyn_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nautilFreedyn_blk
end LvccNautyProofs.Spec

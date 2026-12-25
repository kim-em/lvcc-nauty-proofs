/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Search.Defined
import LvccNautyProofs.Model.Search.Gens

/-!
# The congruence: Hex's search reads only what the C has written

`NodeCongr` (Model/Search/Defined): from a reachable node call, a state
that agrees with `st` on the held parts (`Agree`) runs to the same exit and
to a state agreeing on the held parts after, which are `DefinedRet`'s.

Most of the search's steps never touch the unwritten arrays (`JBlind`);
the rest read them only at held indices (`readsCovered`).
-/

namespace LvccNautyProofs.Search

open Hex.GraphIso Hex.GraphIso.Nauty LvccNautyProofs.Spec

variable {n : Nat}

theorem put_put (a b c : Search n) : put (put a b) c = put a c := rfl
theorem put_self (a : Search n) : put a a = a := rfl

theorem put_back {st st' : Search n} (h : put st' st = st) : put st st' = st' := by
  have : put st st' = put (put st' st) st' := by rw [h]
  rw [this, put_put, put_self]

theorem Agree.refl (d : Defined) (st : Search n) : Agree d st st :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- A step that neither reads nor writes the unwritten arrays, nor `samerows`. -/
def JBlind (f : Search n → Search n) : Prop :=
  ∀ st j, f (put st j) = put (f st) j ∧ put (f st) st = f st ∧ (f st).samerows = st.samerows

theorem Agree.blind {f : Search n → Search n} {d : Defined} {st st' : Search n} (hf : JBlind f)
    (h : Agree d st st') : Agree d (f st) (f st') := by
  have hb := put_back h.1
  have e1 := (hf st st').1
  rw [hb] at e1
  have e0 := (hf st st).2.1
  have hs := (hf st st).2.2
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have j1 : (f st).firstcode = st.firstcode := (congrArg SearchState.firstcode e0).symm
  have j2 : (f st).canoncode = st.canoncode := (congrArg SearchState.canoncode e0).symm
  have j3 : (f st).firsttc = st.firsttc := (congrArg SearchState.firsttc e0).symm
  have j4 : (f st).firstlab = st.firstlab := (congrArg SearchState.firstlab e0).symm
  have j5 : (f st).canonlab = st.canonlab := (congrArg SearchState.canonlab e0).symm
  have j6 : (f st).canong = st.canong := (congrArg SearchState.canong e0).symm
  have j7 : (f st).maxlevel = st.maxlevel := (congrArg SearchState.maxlevel e0).symm
  have k1 : (f st').firstcode = st'.firstcode := by rw [e1]; rfl
  have k2 : (f st').canoncode = st'.canoncode := by rw [e1]; rfl
  have k3 : (f st').firsttc = st'.firsttc := by rw [e1]; rfl
  have k4 : (f st').firstlab = st'.firstlab := by rw [e1]; rfl
  have k5 : (f st').canonlab = st'.canonlab := by rw [e1]; rfl
  have k6 : (f st').canong = st'.canong := by rw [e1]; rfl
  have k7 : (f st').maxlevel = st'.maxlevel := by rw [e1]; rfl
  refine ⟨by rw [e1, put_put, put_self], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [j1, k1]; exact h2
  · rw [j2, k2]; exact h3
  · rw [j3, k3]; exact h4
  · rw [j6, k6]; exact h5
  · rw [j1, k1]; exact h6
  · rw [j2, k2]; exact h7
  · rw [j3, k3]; exact h8
  · rw [j6, k6, hs]; exact h9
  · rw [j4, k4, j5, k5, j7, k7]; exact h10

theorem blind_cheap (first : Bool) (level : Nat) : JBlind (n := n) (cheapCheck first level) := by
  intro st j
  refine ⟨?_, ?_, ?_⟩ <;> (unfold cheapCheck; repeat' split) <;> first | rfl | (exfalso; simp_all [put] <;> omega)

theorem blind_child (first : Bool) (level tc tv : Nat) : JBlind (n := n) (child first level tc tv) := by
  intro st j
  refine ⟨?_, ?_, ?_⟩ <;> (unfold child; cases first <;> rfl)

theorem blind_recover (inf level : Nat) : JBlind (n := n) (Hex.GraphIso.Nauty.recover inf level) := by
  intro st j
  refine ⟨?_, ?_, ?_⟩
  · unfold Hex.GraphIso.Nauty.recover recoverLevels recoverPtn
    simp only [Id.run_bind, Id.run_pure, apply_ite Id.run]
    repeat' split
    all_goals first | rfl | (exfalso; simp_all [put] <;> omega)
  · rw [recover_frame]; try rfl
  · rw [recover_frame]; try rfl

theorem blind_erase (tv : Nat) : JBlind (n := n) (fun s => { s with fixedpts := s.fixedpts.erase tv }) :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

theorem blind_afterChildFirst (level tv : Nat) : JBlind (n := n) (afterChildFirst level tv) :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

theorem blind_afterSweep (first : Bool) (level size index : Nat) :
    JBlind (n := n) (afterSweep first level size index) := by
  intro st j
  refine ⟨?_, ?_, ?_⟩ <;> (unfold afterSweep; repeat' split) <;> first | rfl | (exfalso; simp_all [put] <;> omega)

/-- `Agree` against `put a j`: the conditions on `j`'s unwritten arrays. -/
theorem Agree.of_put {d : Defined} {a j : Search n}
    (h2 : j.firstcode.size = a.firstcode.size) (h3 : j.canoncode.size = a.canoncode.size)
    (h4 : j.firsttc.size = a.firsttc.size) (h5 : j.canong.size = a.canong.size)
    (h6 : ∀ i, 1 ≤ i → i < d.firstcode → j.firstcode[i]! = a.firstcode[i]!)
    (h7 : ∀ i, 1 ≤ i → i < d.canoncode → j.canoncode[i]! = a.canoncode[i]!)
    (h8 : ∀ i, 1 ≤ i → i < d.firsttc → j.firsttc[i]! = a.firsttc[i]!)
    (h9 : ∀ i, i < a.samerows → j.canong[i]! = a.canong[i]!)
    (h10 : d.leaf = true → j.firstlab = a.firstlab ∧ j.canonlab = a.canonlab ∧ j.maxlevel = a.maxlevel) :
    Agree d a (put a j) :=
  ⟨rfl, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- The other run is `put st st'`. -/
theorem Agree.eq_put {d : Defined} {st st' : Search n} (h : Agree d st st') : st' = put st st' :=
  (put_back h.1).symm

/-- **Refinement** (`visit`) reads and writes no unwritten array. -/
theorem visit_put (ctx : Ctx n) (level numcells : Nat) (st j : Search n) :
    visit ctx level numcells (put st j) =
      ((visit ctx level numcells st).1, (visit ctx level numcells st).2.1,
        put (visit ctx level numcells st).2.2 j) := rfl

theorem agree_visit {d : Defined} {st st' : Search n} (h : Agree d st st') (ctx : Ctx n)
    (level numcells : Nat) :
    (visit ctx level numcells st').1 = (visit ctx level numcells st).1 ∧
      (visit ctx level numcells st').2.1 = (visit ctx level numcells st).2.1 ∧
      Agree d (visit ctx level numcells st).2.2 (visit ctx level numcells st').2.2 := by
  have hb : JBlind (n := n) (fun s => (visit ctx level numcells s).2.2) := fun _ _ => ⟨rfl, rfl, rfl⟩
  rw [h.eq_put, visit_put]
  refine ⟨rfl, rfl, ?_⟩
  have := Agree.blind hb h
  rwa [h.eq_put] at this

/-- The ghost after the comparison's write (nauty.c:787). -/
def cmpD (level code : Nat) (st : Search n) (d : Defined) : Defined :=
  if 0 < (compareCodes level code st).compCanon then d.canonWrite level else d

/-- `compareCodes`'s first-path agreement (nauty.c:771-772). -/
def cmpE (level code : Nat) (X : Search n) : Nat :=
  if X.eqlevFirst = level - 1 ∧ code = X.firstcode[level]! then level else X.eqlevFirst

/-- `compareCodes`'s canonical comparison (774-783): `compCanon`, `eqlevCanon`. -/
def cmpCQ (level code : Nat) (X : Search n) : Int × Int :=
  if X.eqlevCanon = Int.ofNat level - 1 then
    if code < X.canoncode[level]! then (-1, X.eqlevCanon)
    else if code > X.canoncode[level]! then (1, X.eqlevCanon)
    else (0, Int.ofNat level)
  else (X.compCanon, X.eqlevCanon)

theorem compareCodes_eq (level code : Nat) (X : Search n) :
    compareCodes level code X =
      { X with
        eqlevFirst := cmpE level code X
        compCanon := (cmpCQ level code X).1
        eqlevCanon := (cmpCQ level code X).2
        canoncode := if 0 < (cmpCQ level code X).1 then X.canoncode.set! level code else X.canoncode } := by
  unfold compareCodes cmpE cmpCQ
  simp only [Id.run, beq_iff_eq, gt_iff_lt]
  by_cases h1 : X.eqlevFirst = level - 1 ∧ code = X.firstcode[level]! <;>
    by_cases h2 : X.eqlevCanon = Int.ofNat level - 1 <;>
    simp only [h1, h2, ite_true, ite_false, and_self, pure] <;>
    (try by_cases h3 : code < X.canoncode[level]!) <;>
    (try by_cases h4 : X.canoncode[level]! < code) <;>
    (try simp only [h3, h4, ite_true, ite_false]) <;>
    (repeat' split) <;> first | rfl | (exfalso; omega) | simp_all <;> omega

/-! ## Arrays agreeing on some entries -/

theorem set_agree {α : Type} [Inhabited α] {a a' : Array α} (hs : a'.size = a.size) (p : Nat) (v : α)
    (i : Nat) (h : i ≠ p → a'[i]! = a[i]!) : (a'.set! p v)[i]! = (a.set! p v)[i]! := by
  by_cases hi : i = p
  · subst hi
    simp only [getElem!_def, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hs, ite_true]
  · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hi), Array.getElem!_set!_ne _ _ _ _ (Ne.symm hi)]
    exact h hi

theorem foldl_set_agree {α : Type} [Inhabited α] (v : Nat → α) : ∀ (l : List Nat) (a a' : Array α),
    a'.size = a.size →
    (l.foldl (fun r i => r.set! i (v i)) a').size = (l.foldl (fun r i => r.set! i (v i)) a).size ∧
    ∀ i, (i ∈ l ∨ a'[i]! = a[i]!) →
      (l.foldl (fun r i => r.set! i (v i)) a')[i]! = (l.foldl (fun r i => r.set! i (v i)) a)[i]!
  | [], a, a', hs => ⟨hs, fun i h => by simpa using h⟩
  | p :: l, a, a', hs => by
    simp only [List.foldl_cons]
    have hs' : (a'.set! p (v p)).size = (a.set! p (v p)).size := by simp [hs]
    obtain ⟨h1, h2⟩ := foldl_set_agree v l _ _ hs'
    refine ⟨h1, fun i hi => h2 i ?_⟩
    by_cases hil : i ∈ l
    · exact Or.inl hil
    · right
      apply set_agree hs
      intro hne
      rcases hi with hi | hi
      · rcases List.mem_cons.mp hi with rfl | h
        · exact absurd rfl hne
        · exact absurd h hil
      · exact hi

theorem forIn_set_eq {α : Type} [Inhabited α] (v : Nat → α) : ∀ (l : List Nat) (a : Array α),
    (forIn l a (fun i r => pure (ForInStep.yield (r.set! i (v i)))) : Id (Array α)) =
      l.foldl (fun r i => r.set! i (v i)) a
  | [], _ => rfl
  | i :: l, a => by rw [List.forIn_cons, List.foldl_cons]; exact forIn_set_eq v l _

theorem updatecan_agree (ctx : Ctx n) {g g' : Array (VSet n)} (lab : Array Nat) (sr : Nat)
    (hs : g'.size = g.size) (h : ∀ i, i < sr → g'[i]! = g[i]!) :
    (updatecan ctx g' lab sr).size = (updatecan ctx g lab sr).size ∧
    ∀ i, i < n → (updatecan ctx g' lab sr)[i]! = (updatecan ctx g lab sr)[i]! := by
  unfold updatecan
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  rw [forIn_set_eq (fun i => ctx.g[lab[i]!]!.permset (invPerm lab)),
    forIn_set_eq (fun i => ctx.g[lab[i]!]!.permset (invPerm lab))]
  obtain ⟨h1, h2⟩ := foldl_set_agree (fun i => ctx.g[lab[i]!]!.permset (invPerm lab)) _ _ _ hs
  refine ⟨h1, fun i hi => h2 i ?_⟩
  by_cases hl : i < sr
  · exact Or.inr (h i hl)
  · left; simp only [List.mem_range'_1]; simp; omega

theorem updatecan_size (ctx : Ctx n) (g : Array (VSet n)) (lab : Array Nat) (sr : Nat) :
    (updatecan ctx g lab sr).size = g.size := by
  unfold updatecan
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_set_eq]
  generalize List.range' _ _ _ = l
  induction l generalizing g with
  | nil => rfl
  | cons p l ih => simp only [List.foldl_cons]; rw [ih]; simp

theorem forIn_list_congr {β : Type} : ∀ (l : List Nat) (b : β) (f g : Nat → β → Id (ForInStep β)),
    (∀ i ∈ l, ∀ b, f i b = g i b) → (forIn l b f : Id β) = forIn l b g
  | [], _, _, _, _ => rfl
  | i :: l, b, f, g, h => by
    rw [List.forIn_cons, List.forIn_cons, h i (by simp) b]
    congr 1; funext r
    cases r with
    | done => rfl
    | yield b' => exact forIn_list_congr l b' f g (fun j hj => h j (by simp [hj]))

theorem testcanlab_congr (ctx : Ctx n) {g g' : Array (VSet n)} (lab : Array Nat)
    (h : ∀ i, i < n → g'[i]! = g[i]!) : testcanlab ctx g' lab = testcanlab ctx g lab := by
  unfold testcanlab
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  congr 1
  apply forIn_list_congr
  intro i hi b
  have : i < n := by simp at hi; omega
  rw [h i this]

theorem rowLoop_le (r : Nat → Ordering) : ∀ l : List Nat, (∀ i ∈ l, i < n) →
    ∀ c i, (forIn l ((none : Option (Int × Nat)), ()) (fun i _ =>
      match r i with
      | Ordering.lt => pure (ForInStep.done (some (-1, i), ()))
      | Ordering.gt => pure (ForInStep.done (some (1, i), ()))
      | Ordering.eq => pure (ForInStep.yield (none, ()))) : Id _).1 = some (c, i) → i < n
  | [], _, c, i, h => by simp at h
  | j :: l, hl, c, i, h => by
    rw [List.forIn_cons] at h
    have hj := hl j (by simp)
    revert h
    cases r j with
    | lt => intro h; have h' : some ((-1 : Int), j) = some (c, i) := h; simp at h'; omega
    | gt => intro h; have h' : some ((1 : Int), j) = some (c, i) := h; simp at h'; omega
    | eq => intro h; exact rowLoop_le r l (fun k hk => hl k (by simp [hk])) c i h

theorem testcanlab_le (ctx : Ctx n) (g : Array (VSet n)) (lab : Array Nat) :
    (testcanlab ctx g lab).2 ≤ n := by
  unfold testcanlab
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hl : ∀ i ∈ List.range' [:n].start [:n].size [:n].step, i < n := by
    intro i hi; simp [List.mem_range'_1] at hi; omega
  have := rowLoop_le (fun i => (ctx.g[lab[i]!]!.permset (invPerm lab)).rowCmp g[i]!) _ hl
  revert this
  generalize (forIn (List.range' [:n].start [:n].size [:n].step) ((none : Option (Int × Nat)), ()) _ : Id _) = s
  intro this
  rcases s with ⟨_ | ⟨c, i⟩, u⟩
  · exact Nat.le_refl n
  · exact Nat.le_of_lt (this c i rfl)

/-! ## Off the first path: the codes, `firsttc` and `canong` from the other run

Once the first leaf is in, `Agree` holds `firstlab`, `canonlab` and
`maxlevel` equal, so the other run is `putKG st j`. -/

/-- `st` with the codes, `firsttc` and `canong` of `j`. -/
def putKG (st j : Search n) : Search n :=
  { st with
    firstcode := j.firstcode
    canoncode := j.canoncode
    firsttc := j.firsttc
    canong := j.canong }

/-- `st` with the codes and `firsttc` of `k`. -/
def putK (st k : Search n) : Search n :=
  { st with
    firstcode := k.firstcode
    canoncode := k.canoncode
    firsttc := k.firsttc }

theorem Agree.eq_putKG {d : Defined} {st st' : Search n} (h : Agree d st st') (hl : d.leaf = true) :
    st' = putKG st st' := by
  obtain ⟨h1, h2, h3⟩ := h.2.2.2.2.2.2.2.2.2 hl
  have e := h.eq_put
  rw [put, h1, h2, h3] at e
  exact e

theorem Agree.of_putKG {d : Defined} {a j : Search n}
    (h2 : j.firstcode.size = a.firstcode.size) (h3 : j.canoncode.size = a.canoncode.size)
    (h4 : j.firsttc.size = a.firsttc.size) (h5 : j.canong.size = a.canong.size)
    (h6 : ∀ i, 1 ≤ i → i < d.firstcode → j.firstcode[i]! = a.firstcode[i]!)
    (h7 : ∀ i, 1 ≤ i → i < d.canoncode → j.canoncode[i]! = a.canoncode[i]!)
    (h8 : ∀ i, 1 ≤ i → i < d.firsttc → j.firsttc[i]! = a.firsttc[i]!)
    (h9 : ∀ i, i < a.samerows → j.canong[i]! = a.canong[i]!) :
    Agree d a (putKG a j) :=
  ⟨rfl, h2, h3, h4, h5, h6, h7, h8, h9, fun _ => ⟨rfl, rfl, rfl⟩⟩

set_option maxHeartbeats 1000000 in
theorem classify_putK (ctx : Ctx n) (level nc : Nat) (st k : Search n) :
    classify ctx level nc (putK st k) =
      ((classify ctx level nc st).1, putK (classify ctx level nc st).2 k) := by
  unfold classify putK
  simp only [Id.run_pure, apply_ite Id.run, scatter_eq]
  repeat' split
  all_goals first | rfl | (exfalso; simp_all [putK] <;> omega) | skip

set_option maxHeartbeats 1000000 in
theorem classify_canong (ctx : Ctx n) (level nc : Nat) (st : Search n) (g : Array (VSet n))
    (hs : g.size = st.canong.size) (hrow : ∀ i, i < st.samerows → g[i]! = st.canong[i]!)
    (hT : testcanlab ctx (updatecan ctx g st.canonlab st.samerows) st.lab =
      testcanlab ctx (updatecan ctx st.canong st.canonlab st.samerows) st.lab)
    (hU1 : (updatecan ctx g st.canonlab st.samerows).size = (updatecan ctx st.canong st.canonlab st.samerows).size)
    (hU2 : ∀ i, i < n → (updatecan ctx g st.canonlab st.samerows)[i]! = (updatecan ctx st.canong st.canonlab st.samerows)[i]!) :
    (classify ctx level nc { st with canong := g }).1 = (classify ctx level nc st).1 ∧
    ∃ g' : Array (VSet n), (classify ctx level nc { st with canong := g }).2 =
        { (classify ctx level nc st).2 with canong := g' } ∧
      g'.size = (classify ctx level nc st).2.canong.size ∧
      ∀ i, i < (classify ctx level nc st).2.samerows → g'[i]! = (classify ctx level nc st).2.canong[i]! := by
  unfold classify
  simp only [Id.run_pure, apply_ite Id.run, scatter_eq]
  simp only [hT]
  repeat' split
  all_goals first
    | exact ⟨rfl, g, rfl, hs, hrow⟩
    | exact ⟨rfl, _, rfl, hU1, hU2⟩
    | (exfalso; simp_all <;> omega)
    | skip

theorem classify_canoncode (ctx : Ctx n) (level nc : Nat) (st : Search n) :
    (classify ctx level nc st).2.canoncode = st.canoncode := by
  unfold classify
  simp only [Id.run_pure, apply_ite Id.run, scatter_eq]
  repeat' split
  all_goals rfl

theorem classify_firstcode (ctx : Ctx n) (level nc : Nat) (st : Search n) :
    (classify ctx level nc st).2.firstcode = st.firstcode :=
  congrArg Prod.fst (classify_reference ctx level nc st)

theorem classify_firsttc (ctx : Ctx n) (level nc : Nat) (st : Search n) :
    (classify ctx level nc st).2.firsttc = st.firsttc :=
  congrArg (fun r => r.2.1) (classify_reference ctx level nc st)

/-- **Classification** (nauty.c:929-973) off the path: the leaf type
agrees. It reads `firstlab` and `canonlab` (held once the first leaf is
in) and `canong` only after `updatecan` has rewritten rows `samerows..n-1`. -/
theorem agree_classify {d : Defined} {st st' : Search n} (h : Agree d st st') (hl : d.leaf = true)
    (ctx : Ctx n) (level nc : Nat) :
    (classify ctx level nc st').1 = (classify ctx level nc st).1 ∧
      Agree d (classify ctx level nc st).2 (classify ctx level nc st').2 := by
  obtain ⟨j, rfl⟩ : ∃ j, st' = putKG st j := ⟨st', h.eq_putKG hl⟩
  obtain ⟨-, s2, s3, s4, s5, h6, h7, h8, h9, -⟩ := h
  have e : putKG st j = putK { st with canong := j.canong } j := rfl
  have hU := updatecan_agree ctx st.canonlab st.samerows s5 h9
  have hT := testcanlab_congr ctx st.lab hU.2
  rw [e, classify_putK]
  obtain ⟨h1, g', h2, h3, h4⟩ := classify_canong ctx level nc st j.canong s5 h9 hT hU.1 hU.2
  refine ⟨h1, ?_⟩
  rw [h2]
  have := Agree.of_putKG (d := d) (a := (classify ctx level nc st).2) (j := { j with canong := g' })
    (by rw [classify_firstcode]; exact s2) (by rw [classify_canoncode]; exact s3)
    (by rw [classify_firsttc]; exact s4) h3
    (by rw [classify_firstcode]; exact h6) (by rw [classify_canoncode]; exact h7)
    (by rw [classify_firsttc]; exact h8) h4
  exact this

theorem canonWrite_canoncode (d : Defined) (p : Nat) :
    (d.canonWrite p).canoncode = if p = d.canoncode then p + 1 else d.canoncode := by
  unfold Defined.canonWrite; split <;> rfl

/-- A write at `p ≤ d.canoncode` extends the held prefix contiguously. -/
theorem canonWrite_held {α : Type} [Inhabited α] {d : Defined} {a a' : Array α}
    (hs : a'.size = a.size) (h : ∀ i, 1 ≤ i → i < d.canoncode → a'[i]! = a[i]!) {p : Nat}
    (_hp : p ≤ d.canoncode) (v : α) :
    ∀ i, 1 ≤ i → i < (d.canonWrite p).canoncode → (a'.set! p v)[i]! = (a.set! p v)[i]! := by
  intro i h1 h2
  apply set_agree hs
  intro hne
  apply h i h1
  rw [canonWrite_canoncode] at h2
  split at h2 <;> omega

theorem canonWrite_ge (d : Defined) (p : Nat) : d.canoncode ≤ (d.canonWrite p).canoncode := by
  rw [canonWrite_canoncode]; split <;> omega

theorem canonWrite_le {d : Defined} {p : Nat} (hp : p ≤ d.canoncode) :
    (d.canonWrite p).canoncode ≤ max d.canoncode (p + 1) := by
  rw [canonWrite_canoncode]; split <;> omega

theorem canonWrite_gt {d : Defined} {p : Nat} (hp : p ≤ d.canoncode) :
    p < (d.canonWrite p).canoncode := by
  rw [canonWrite_canoncode]; split <;> omega

theorem canonWrite_fields (d : Defined) (p : Nat) :
    (d.canonWrite p).leaf = d.leaf ∧ (d.canonWrite p).firstcode = d.firstcode ∧
      (d.canonWrite p).firsttc = d.firsttc := by
  unfold Defined.canonWrite; split <;> exact ⟨rfl, rfl, rfl⟩

/-- **The code comparison** (nauty.c:771-788): it reads `firstcode[level]`
and `canoncode[level]` only at held indices, and 787's write extends the
held prefix of `canoncode` (`ReadsCovered`). -/
theorem agree_compare {d : Defined} {st st' : Search n} (h : Agree d st st') (level code : Nat)
    (hl1 : 1 ≤ level)
    (hf : st.eqlevFirst = level - 1 → level < d.firstcode)
    (hc : st.eqlevCanon = Int.ofNat level - 1 → level < d.canoncode)
    (hw : 0 < (compareCodes level code st).compCanon → level ≤ d.canoncode) :
    Agree (cmpD level code st d) (compareCodes level code st) (compareCodes level code st') := by
  obtain ⟨j, rfl⟩ : ∃ j, st' = put st j := ⟨st', h.eq_put⟩
  obtain ⟨-, s2, s3, s4, s5, h6, h7, h8, h9, h10⟩ := h
  have hE : cmpE level code (put st j) = cmpE level code st := by
    unfold cmpE
    by_cases he : st.eqlevFirst = level - 1
    · have : j.firstcode[level]! = st.firstcode[level]! := h6 level hl1 (hf he)
      simp only [put, this]
    · simp only [put, he, false_and, ite_false]
  have hQ : cmpCQ level code (put st j) = cmpCQ level code st := by
    unfold cmpCQ
    by_cases he : st.eqlevCanon = Int.ofNat level - 1
    · have : j.canoncode[level]! = st.canoncode[level]! := h7 level hl1 (hc he)
      simp only [put, this]
    · simp only [put, he, ite_false]
  have hcc : (compareCodes level code st).compCanon = (cmpCQ level code st).1 := by
    rw [compareCodes_eq]
  unfold cmpD
  rw [hcc] at hw ⊢
  rw [compareCodes_eq, compareCodes_eq, hE, hQ]
  by_cases hp : 0 < (cmpCQ level code st).1
  · simp only [hp, ite_true]
    have hcw := canonWrite_fields d level
    exact ⟨rfl, s2, by simp only [Array.size_setIfInBounds, Array.set!_eq_setIfInBounds]; exact s3, s4, s5, by rw [hcw.2.1]; exact h6,
      canonWrite_held s3 h7 (hw hp) code, by rw [hcw.2.2]; exact h8, h9,
      by rw [hcw.1]; exact h10⟩
  · simp only [hp, ite_false]
    exact ⟨rfl, s2, s3, s4, s5, h6, h7, h8, h9, h10⟩

set_option maxHeartbeats 1000000 in
theorem chooseTarget_put (ctx : Ctx n) (tcL level nc : Nat) (st j : Search n)
    (hj : st.compCanon < 0 → st.eqlevFirst = level → j.firsttc[level]! = st.firsttc[level]!) :
    chooseTarget false ctx tcL level nc (put st j) =
      ((chooseTarget false ctx tcL level nc st).1, (chooseTarget false ctx tcL level nc st).2.1,
        (chooseTarget false ctx tcL level nc st).2.2.1, put (chooseTarget false ctx tcL level nc st).2.2.2 j) := by
  by_cases hc : st.compCanon < 0 ∧ st.eqlevFirst = level
  · have e : j.firsttc[level]! = st.firsttc[level]! := hj hc.1 hc.2
    unfold chooseTarget
    simp only [put, e, Bool.false_eq_true, ite_false, Id.run_pure, apply_ite Id.run]
    repeat' split
    all_goals first | rfl | contradiction | (exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, Bool.not_false, Bool.true_and, ge_iff_le] at *; omega) | (exfalso; simp_all) | skip
  · unfold chooseTarget
    simp only [put, Bool.false_eq_true, ite_false, Id.run_pure, apply_ite Id.run]
    repeat' split
    all_goals first | rfl | contradiction | (exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, Bool.not_false, Bool.true_and, ge_iff_le] at *; omega) | (exfalso; simp_all) | skip

/-- **Target choice** off the path (nauty.c:789-807): the hint
`firsttc[level]` is read only when `compCanon < 0` and the node still
agrees with the first path (`ReadsCovered`). -/
theorem agree_target {d : Defined} {st st' : Search n} (h : Agree d st st') (ctx : Ctx n)
    (tcL level nc : Nat) (hl1 : 1 ≤ level)
    (ht : st.compCanon < 0 → st.eqlevFirst = level → level < d.firsttc) :
    (chooseTarget false ctx tcL level nc st').1 = (chooseTarget false ctx tcL level nc st).1 ∧
    (chooseTarget false ctx tcL level nc st').2.1 = (chooseTarget false ctx tcL level nc st).2.1 ∧
    (chooseTarget false ctx tcL level nc st').2.2.1 = (chooseTarget false ctx tcL level nc st).2.2.1 ∧
    Agree d (chooseTarget false ctx tcL level nc st).2.2.2 (chooseTarget false ctx tcL level nc st').2.2.2 := by
  obtain ⟨j, rfl⟩ : ∃ j, st' = put st j := ⟨st', h.eq_put⟩
  obtain ⟨-, s2, s3, s4, s5, h6, h7, h8, h9, h10⟩ := h
  rw [chooseTarget_put ctx tcL level nc st j (fun h1 h2 => h8 level hl1 (ht h1 h2))]
  have hT : (chooseTarget false ctx tcL level nc st).2.2.2 =
      { st with
        eqlevFirst := (chooseTarget false ctx tcL level nc st).2.2.2.eqlevFirst
        tctotal := (chooseTarget false ctx tcL level nc st).2.2.2.tctotal } :=
    chooseTarget_fields ctx tcL level nc st
  have e1 : (chooseTarget false ctx tcL level nc st).2.2.2.firstcode = st.firstcode :=
    (congrArg SearchState.firstcode hT).trans rfl
  have e2 : (chooseTarget false ctx tcL level nc st).2.2.2.canoncode = st.canoncode :=
    (congrArg SearchState.canoncode hT).trans rfl
  have e3 : (chooseTarget false ctx tcL level nc st).2.2.2.firsttc = st.firsttc :=
    (congrArg SearchState.firsttc hT).trans rfl
  have e4 : (chooseTarget false ctx tcL level nc st).2.2.2.canong = st.canong :=
    (congrArg SearchState.canong hT).trans rfl
  have e5 : (chooseTarget false ctx tcL level nc st).2.2.2.samerows = st.samerows :=
    (congrArg SearchState.samerows hT).trans rfl
  have e6 : (chooseTarget false ctx tcL level nc st).2.2.2.firstlab = st.firstlab :=
    (congrArg SearchState.firstlab hT).trans rfl
  have e7 : (chooseTarget false ctx tcL level nc st).2.2.2.canonlab = st.canonlab :=
    (congrArg SearchState.canonlab hT).trans rfl
  have e8 : (chooseTarget false ctx tcL level nc st).2.2.2.maxlevel = st.maxlevel :=
    (congrArg SearchState.maxlevel hT).trans rfl
  refine ⟨rfl, rfl, rfl, Agree.of_put ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [e1]; exact s2
  · rw [e2]; exact s3
  · rw [e3]; exact s4
  · rw [e4]; exact s5
  · rw [e1]; exact h6
  · rw [e2]; exact h7
  · rw [e3]; exact h8
  · rw [e4, e5]; exact h9
  · rw [e6, e7, e8]; exact h10

/-- `canoncode` after a leaf action (1023). -/
def leafCode (leaf : Leaf) (level : Nat) (a : Array Nat) : Array Nat :=
  match leaf with
  | .better _ => a.set! (level + 1) codeSentinel
  | _ => a

def autosAfter {κ : Type} (s : SearchState n κ) (p : VSet n × VSet n) : Array (VSet n × VSet n) :=
  if s.autos.size == s.wsCap then s.autos.set! (s.wsCap - 1) p else s.autos.push p

theorem pushAuto_eq' {κ : Type} (s : SearchState n κ) (p : VSet n × VSet n) :
    pushAuto s p = { s with autos := autosAfter s p } := by
  unfold pushAuto autosAfter; split <;> rfl

set_option maxHeartbeats 1000000 in
theorem leafExit_put (leaf : Leaf) (level : Nat) (st j : Search n) (hm : j.maxlevel = st.maxlevel)
    (hcl : j.canonlab = st.canonlab) :
    leafExit leaf level (put st j) =
      ((leafExit leaf level st).1, put (leafExit leaf level st).2
        { j with
          maxlevel := (leafExit leaf level st).2.maxlevel
          canonlab := (leafExit leaf level st).2.canonlab
          canoncode := leafCode leaf level j.canoncode }) := by
  cases leaf <;> unfold leafExit <;>
    simp only [put, hm, hcl, Id.run_pure, Id.run_bind, pruneReturn, admit, install, pushAuto_eq', leafCode]
  all_goals repeat' split
  all_goals (try simp only [Id.run_pure, Id.run_bind])
  all_goals (repeat' split)
  all_goals first | rfl | contradiction | (exfalso; simp_all; done) | (exfalso; omega) | (simp only [*, ite_true, ite_false]; done) | skip

/-- `samerows` after a leaf action (1022). -/
def leafSR (leaf : Leaf) (sr : Nat) : Nat :=
  match leaf with
  | .better s => s
  | _ => sr

set_option maxHeartbeats 1000000 in
theorem leafExit_frame (leaf : Leaf) (level : Nat) (st : Search n) :
    (leafExit leaf level st).2.firstcode = st.firstcode ∧
    (leafExit leaf level st).2.firsttc = st.firsttc ∧
    (leafExit leaf level st).2.canong = st.canong ∧
    (leafExit leaf level st).2.firstlab = st.firstlab ∧
    (leafExit leaf level st).2.canoncode = leafCode leaf level st.canoncode ∧
    (leafExit leaf level st).2.samerows = leafSR leaf st.samerows := by
  cases leaf <;> unfold leafExit <;>
    simp only [Id.run_pure, Id.run_bind, pruneReturn, admit, install, pushAuto_eq', leafCode, leafSR]
  all_goals repeat' split
  all_goals (try simp only [Id.run_pure, Id.run_bind])
  all_goals (repeat' split)
  all_goals first | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | simp

/-- The ghost after a leaf action (`leafDefined`, Spec/Specs): a better
leaf writes `canoncode[level + 1]` (nauty.c:1023). -/
def leafD (level : Nat) (leaf : Leaf) (d : Defined) : Defined :=
  match leaf with
  | .better _ => d.canonWrite (level + 1)
  | _ => d

/-- **The leaf action** off the path (nauty.c:974-1056): the exit agrees.
It reads `maxlevel` (held once the first leaf is in) and writes
`canoncode[level + 1]` for a better leaf, contiguously when
`level + 1 ≤ d.canoncode`. -/
theorem agree_leafExit {d : Defined} {st st' : Search n} (h : Agree d st st') (hl : d.leaf = true)
    (leaf : Leaf) (level : Nat)
    (hb : ∀ sr, leaf = .better sr → level + 1 ≤ d.canoncode ∧ sr ≤ st.samerows) :
    (leafExit leaf level st').1 = (leafExit leaf level st).1 ∧
      Agree (leafD level leaf d) (leafExit leaf level st).2 (leafExit leaf level st').2 := by
  obtain ⟨j, rfl⟩ : ∃ j, st' = put st j := ⟨st', h.eq_put⟩
  obtain ⟨-, s2, s3, s4, s5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨hfl, hcl, hml⟩ := h10 hl
  rw [leafExit_put leaf level st j hml hcl]
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := leafExit_frame leaf level st
  refine ⟨rfl, Agree.of_put ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [f1]; exact s2
  · rw [f5]; cases leaf <;> simp only [leafCode, Array.size_setIfInBounds, Array.set!_eq_setIfInBounds] <;>
      exact s3
  · rw [f2]; exact s4
  · rw [f3]; exact s5
  · rw [f1]; cases leaf <;> first | exact h6 | (rw [leafD, (canonWrite_fields _ _).2.1]; exact h6)
  · rw [f5]
    cases leaf with
    | better sr => exact canonWrite_held s3 h7 (hb sr rfl).1 codeSentinel
    | _ => exact h7
  · rw [f2]; cases leaf <;> first | exact h8 | (rw [leafD, (canonWrite_fields _ _).2.2]; exact h8)
  · rw [f3, f6]
    cases leaf with
    | better sr => exact fun i hi => h9 i (by have := (hb sr rfl).2; simp only [leafSR] at hi; omega)
    | _ => exact h9
  · intro _
    exact ⟨by rw [f4]; exact hfl, rfl, rfl⟩

/-! ## Frames of the steps for `canonlevel`, and the better leaf -/

theorem classify_canonlevel (ctx : Ctx n) (level nc : Nat) (st : Search n) :
    (classify ctx level nc st).2.canonlevel = st.canonlevel := by
  unfold classify
  simp only [Id.run_pure, apply_ite Id.run, scatter_eq]
  repeat' split
  all_goals rfl

theorem classify_better {ctx : Ctx n} {level nc sr : Nat} {st : Search n}
    (h : (classify ctx level nc st).1 = .better sr) :
    0 ≤ st.compCanon ∧ sr ≤ (classify ctx level nc st).2.samerows := by
  revert h
  unfold classify
  simp only [Id.run_pure, apply_ite Id.run, scatter_eq]
  repeat' split
  all_goals intro h
  all_goals first
    | (exfalso; simp_all; done)
    | (have := testcanlab_le ctx (updatecan ctx st.canong st.canonlab st.samerows) st.lab
       simp_all <;> omega)
    | (simp_all <;> omega)

def leafLevel (leaf : Leaf) (level cl : Nat) : Nat :=
  match leaf with
  | .better _ => level
  | _ => cl

set_option maxHeartbeats 1000000 in
theorem leafExit_canonlevel (leaf : Leaf) (level : Nat) (st : Search n) :
    (leafExit leaf level st).2.canonlevel = leafLevel leaf level st.canonlevel := by
  cases leaf <;> unfold leafExit <;>
    simp only [Id.run_pure, Id.run_bind, pruneReturn, admit, install, pushAuto_eq', leafLevel]
  all_goals repeat' split
  all_goals (try simp only [Id.run_pure, Id.run_bind])
  all_goals (repeat' split)
  all_goals first | rfl | simp

/-! ## The ghost off the path -/

/-- What an off-path call returns about the ghost: the first leaf is in,
`firstcode` and `firsttc` are as at the entry, and the held `canoncode`
prefix covers the incumbent and its sentinel. -/
def GhostRet (d d' : Defined) (res : Search n) : Prop :=
  d'.leaf = true ∧ d'.firsttc = d'.firstcode ∧ d'.firstcode = d.firstcode ∧ d'.canoncode ≤ n + 2 ∧
    res.canonlevel + 2 ≤ d'.canoncode

theorem GhostRet.of_fc {d₁ d d' : Defined} {res : Search n} (h : GhostRet d₁ d' res)
    (he : d₁.firstcode = d.firstcode) : GhostRet d d' res :=
  ⟨h.1, h.2.1, h.2.2.1.trans he, h.2.2.2⟩

theorem GhostRet.of_cl {d d' : Defined} {res out : Search n} (h : GhostRet d d' res)
    (he : out.canonlevel = res.canonlevel) : GhostRet d d' out :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [he]; exact h.2.2.2.2⟩

theorem settled_blen {cs bs : List Nat} {st : Search n} (h : Settled cs bs st) :
    st.canonlevel = bs.length := by
  cases h with
  | codes hm _ => exact hm.blen
  | rows hm _ => exact hm.blen

theorem definedInv_false {ctx : Ctx n} {level : Nat} {d : Defined} {st : Search n} :
    DefinedInv false ctx level d st ↔
      d.leaf = true ∧ d.firsttc = d.firstcode ∧ d.canoncode ≤ n + 2 ∧
        ∃ cs bs fs : List Nat, cs.length + 1 = level ∧ Comparison ctx cs bs fs st ∧
          d.firstcode = fs.length + 2 ∧ bs.length + 2 ≤ d.canoncode ∧
          (0 < st.compCanon → level ≤ d.canoncode) := by
  simp only [DefinedInv, Bool.false_eq_true, ↓reduceIte]

theorem ghost_of_inv {ctx : Ctx n} {level : Nat} {d : Defined} {st : Search n}
    (hd : DefinedInv false ctx level d st) : GhostRet d d st := by
  obtain ⟨hl, htc, hle, cs, bs, fs, -, hc, -, hbc, -⟩ := definedInv_false.mp hd
  exact ⟨hl, htc, rfl, hle, by rw [hc.canonical.blen]; exact hbc⟩

theorem ret_of {ctx : Ctx n} {level : Nat} {stem bs fs : List Nat} {d d' : Defined} {res : Search n}
    (hr : ReturnCodes ctx stem bs fs res) (hg : GhostRet d d' res) (hfc : d.firstcode = fs.length + 2)
    (hlen : stem.length + 1 = level) : DefinedRet ctx level d' res := by
  obtain ⟨cs, -, hm, -⟩ := hr.machine
  refine ⟨hg.1, hg.2.1, hg.2.2.2.1, stem, bs, fs, hlen, hr, by rw [hg.2.2.1, hfc], ?_⟩
  have := hg.2.2.2.2
  rw [settled_blen hm] at this
  exact this

/-- The next sibling's entry, after a child's return and the recovery
(nauty.c:850-853). -/
theorem inv_after {ctx : Ctx n} {level tv : Nat} {d' : Defined} {out : Search n}
    (hr : DefinedRet ctx (level + 1) d' out) :
    DefinedInv false ctx (level + 1) d'
      (Hex.GraphIso.Nauty.recover (n + 2) level { out with fixedpts := out.fixedpts.erase tv }) := by
  obtain ⟨hl, htc, hle, stem, bs, fs, hlen, hrc, hfc, hbc⟩ := hr
  have hst : stem.length = level := by omega
  have hrc' := hrc.leave tv
  have hcmp := hrc'.recover (n + 2)
  have hnp := recover_nonpos hrc'.nonpos (n + 2) stem.length
  rw [hst] at hcmp hnp
  exact definedInv_false.mpr ⟨hl, htc, hle, stem, bs, fs, by omega, hcmp, hfc, hbc, fun h => by omega⟩

/-- A child's entry (nauty.c:830-831). -/
theorem inv_child {first : Bool} {ctx : Ctx n} {level tc tv : Nat} {d : Defined} {st : Search n}
    (hd : DefinedInv false ctx (level + 1) d st) :
    DefinedInv false ctx (level + 1) d (child first level tc tv st) := by
  obtain ⟨hl, htc, hle, cs, bs, fs, hlen, hc, hfc, hbc, hw⟩ := definedInv_false.mp hd
  exact definedInv_false.mpr ⟨hl, htc, hle, cs, bs, fs, hlen, hc.child first level tc tv, hfc, hbc,
    fun h => hw (by cases first <;> exact h)⟩

theorem cmpD_fields (level code : Nat) (st : Search n) (d : Defined) :
    (cmpD level code st d).leaf = d.leaf ∧ (cmpD level code st d).firstcode = d.firstcode ∧
      (cmpD level code st d).firsttc = d.firsttc ∧ d.canoncode ≤ (cmpD level code st d).canoncode := by
  unfold cmpD; split
  · exact ⟨(canonWrite_fields _ _).1, (canonWrite_fields _ _).2.1, (canonWrite_fields _ _).2.2,
      canonWrite_ge _ _⟩
  · exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩

/-- **Node preparation** off the path (nauty.c:754-807). -/
theorem agree_prepare {ctx : Ctx n} {level numcells : Nat} {d : Defined} {st st' : Search n}
    (h : Agree d st st') (hd : DefinedInv false ctx level d st) (hl1 : 1 ≤ level) :
    (prepareOther ctx 100 level numcells st').1 = (prepareOther ctx 100 level numcells st).1 ∧
    (prepareOther ctx 100 level numcells st').2.1 = (prepareOther ctx 100 level numcells st).2.1 ∧
    (prepareOther ctx 100 level numcells st').2.2.1 = (prepareOther ctx 100 level numcells st).2.2.1 ∧
    (prepareOther ctx 100 level numcells st').2.2.2.1 = (prepareOther ctx 100 level numcells st).2.2.2.1 ∧
    (prepareOther ctx 100 level numcells st').2.2.2.2.1 =
      (prepareOther ctx 100 level numcells st).2.2.2.2.1 ∧
    Agree (cmpD level (visit ctx level numcells st).2.1 (visit ctx level numcells st).2.2 d)
      (prepareOther ctx 100 level numcells st).2.2.2.2.2
      (prepareOther ctx 100 level numcells st').2.2.2.2.2 := by
  obtain ⟨v1, v2, hv⟩ := agree_visit h ctx level numcells
  have hr := reads_of (numcells := numcells) hd
  have hc := agree_compare hv level (visit ctx level numcells st).2.1 hl1 hr.1 hr.2.1 hr.2.2.1
  have hf := cmpD_fields level (visit ctx level numcells st).2.1 (visit ctx level numcells st).2.2 d
  have ht := agree_target hc ctx 100 level (visit ctx level numcells st).1 hl1
    (fun h1 h2 => by rw [hf.2.2.1]; exact hr.2.2.2 h1 h2)
  unfold prepareOther
  simp only []
  rw [v1, v2]
  exact ⟨rfl, rfl, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩

/-! ## The off-path search -/

/-- The congruence's post for a node call. -/
def CPost (r r' : Generic.Exit × Search n) (d : Defined) : Prop :=
  r'.1 = r.1 ∧ ∃ d', GhostRet d d' r.2 ∧ Agree d' r.2 r'.2

/-- The congruence's post for a sweep call. -/
def SPostC (r r' : Generic.Exit × Nat × Search n) (d : Defined) : Prop :=
  r'.1 = r.1 ∧ r'.2.1 = r.2.1 ∧ ∃ d', GhostRet d d' r.2.2 ∧ Agree d' r.2.2 r'.2.2

theorem Agree.autos {d : Defined} {st st' : Search n} (h : Agree d st st') : st'.autos = st.autos :=
  (congrArg SearchState.autos h.1).trans rfl

theorem Agree.fixedpts {d : Defined} {st st' : Search n} (h : Agree d st st') :
    st'.fixedpts = st.fixedpts :=
  (congrArg SearchState.fixedpts h.1).trans rfl

theorem shortprune_congr {s s' : Search n} (h : s'.autos = s.autos) (c : VSet n) :
    shortprune c s' = shortprune c s := by
  unfold shortprune; rw [h]

theorem SPostC.of_fc {r r' : Generic.Exit × Nat × Search n} {d₁ d : Defined} (h : SPostC r r' d₁)
    (he : d₁.firstcode = d.firstcode) : SPostC r r' d := by
  obtain ⟨h1, h2, d', hg, ha⟩ := h
  exact ⟨h1, h2, d', hg.of_fc he, ha⟩

theorem sweep_congr {k : Nat} {G : Colored n k} {ctx : Ctx n} (hn0 : 0 < n) (hgsz : ctx.g.size = n)
    (hsymm : ∀ u v, u < n → v < n → (ctx.g[u]!).mem v = (ctx.g[v]!).mem u)
    (hloop : ∀ v, v < n → (ctx.g[v]!).mem v = false)
    {fuel level numcells tc tv1 : Nat}
    (hnode : ∀ lv nc (s s' : Search n) (d : Defined), NodePre G ctx 100 lv nc s → n + 1 ≤ lv + fuel →
      DefinedInv false ctx lv d s → Agree d s s' →
      CPost (node false ctx (n + 2) 100 fuel lv nc s) (node false ctx (n + 2) 100 fuel lv nc s') d) :
    ∀ cfuel cursor cell index (st st' : Search n) (d : Defined),
      SweepPre G ctx 100 false level numcells tc tv1 cursor cell st → n ≤ level + fuel →
      DefinedInv false ctx (level + 1) d st → Agree d st st' →
      SPostC (sweep false ctx (n + 2) 100 fuel cfuel level numcells tc tv1 cursor cell index st)
        (sweep false ctx (n + 2) 100 fuel cfuel level numcells tc tv1 cursor cell index st') d := by
  intro cfuel
  induction cfuel with
  | zero =>
    intro cursor cell index st st' d _ _ hd h
    cases cursor <;> (rw [sweep, sweep]; exact ⟨rfl, rfl, d, ghost_of_inv hd, h⟩)
  | succ cfuel ih =>
    intro cursor cell index st st' d hin hfuel hd h
    cases cursor with
    | none => rw [sweep, sweep]; exact ⟨rfl, rfl, d, ghost_of_inv hd, h⟩
    | some tv =>
      have hcin := hin.child hn0 hgsz hsymm (tv := tv)
      have hcd := inv_child (first := false) (tc := tc) (tv := tv) hd
      have hca := Agree.blind (blind_child false level tc tv) h
      have hpost := hnode _ _ _ _ _ hcin (by omega) hcd hca
      have hsafe := node_safe (fuel := fuel) hn0 hgsz hsymm hloop hcin
      have hre := hin.restore (fuel := fuel) hn0 hgsz hsymm hsafe
      obtain ⟨cs, bs, fs, hlen, hcmp, hfc⟩ : ∃ cs bs fs, cs.length + 1 = level + 1 ∧
          Comparison ctx cs bs fs (child false level tc tv st) ∧ d.firstcode = fs.length + 2 := by
        obtain ⟨-, -, -, cs, bs, fs, hlen, hc, hfc, -, -⟩ := definedInv_false.mp hcd
        exact ⟨cs, bs, fs, hlen, hc, hfc⟩
      obtain ⟨bs', hrc, -⟩ := node_codes (fuel := fuel) hn0 hgsz hsymm hloop hcin (by omega) hlen hcmp
      rw [sweep, sweep]
      simp only [Bool.not_false, Bool.true_or, ↓reduceIte, Bool.false_and, Bool.false_eq_true]
      generalize hcall : node false ctx (n + 2) 100 fuel (level + 1) (numcells + 1)
        (child false level tc tv st) = result at hpost hre hrc hsafe
      generalize hcall' : node false ctx (n + 2) 100 fuel (level + 1) (numcells + 1)
        (child false level tc tv st') = result' at hpost
      obtain ⟨exit, out⟩ := result
      obtain ⟨exit', out'⟩ := result'
      obtain ⟨hex, d', hg, ha⟩ := hpost
      simp only at hex hg ha hrc hre
      subst hex
      have hret := ret_of hrc hg hfc hlen
      have hle := Agree.blind (blind_erase tv) ha
      have hinv := inv_after (tv := tv) hret
      have hgl : GhostRet d d' { out with fixedpts := out.fixedpts.erase tv } := hg.of_cl rfl
      generalize hL : ({ out with fixedpts := out.fixedpts.erase tv } : Search n) = L at hle hre hinv hgl ⊢
      generalize hL' : ({ out' with fixedpts := out'.fixedpts.erase tv } : Search n) = L' at hle ⊢
      have hLA := Agree.autos hle
      have hLF := Agree.fixedpts hle
      have hgo : ∀ smaller : VSet n, (∀ v, smaller.mem v = true → cell.mem v = true) →
          SPostC (sweep false ctx (n + 2) 100 fuel cfuel level numcells tc tv1 (smaller.nextElem (some tv))
              smaller index (Hex.GraphIso.Nauty.recover (n + 2) level L))
            (sweep false ctx (n + 2) 100 fuel cfuel level numcells tc tv1 (smaller.nextElem (some tv))
              smaller index (Hex.GraphIso.Nauty.recover (n + 2) level L')) d := fun smaller hsub =>
        (ih _ _ _ _ _ _ (hre.next hsub) hfuel hinv (Agree.blind (blind_recover _ _) hle)).of_fc hg.2.2.1
      cases exit' with
      | fuel => exact ⟨rfl, rfl, d', hgl, hle⟩
      | done =>
        simp only [Id.run_pure, apply_ite Id.run, Bool.true_and]
        rw [Agree.autos ha, Agree.fixedpts ha]
        split
        · exact hgo _ (fun v hv => longprune_subset hv)
        · exact hgo _ (fun v hv => hv)
      | unwind t sh =>
        simp only [Id.run_pure, apply_ite Id.run, Bool.true_and]
        rw [shortprune_congr hLA, Agree.autos ha, Agree.fixedpts ha]
        split
        · exact ⟨rfl, rfl, d', hgl, hle⟩
        · split
          · split
            · exact hgo _ (fun v hv => shortprune_subset (longprune_subset hv))
            · exact hgo _ (fun v hv => shortprune_subset hv)
          · split
            · exact hgo _ (fun v hv => longprune_subset hv)
            · exact hgo _ (fun v hv => hv)

theorem leafExit_internal (level : Nat) (st : Search n) :
    leafExit .internal level st = (.done, st) := rfl

theorem cheap_compCanon (first : Bool) (level : Nat) (st : Search n) :
    (cheapCheck first level st).compCanon = st.compCanon := by
  unfold cheapCheck; split <;> rfl

theorem afterSweep_canonlevel (first : Bool) (level size index : Nat) (st : Search n) :
    (afterSweep first level size index st).canonlevel = st.canonlevel := by
  unfold Hex.GraphIso.Nauty.afterSweep; split <;> rfl

theorem leafD_fields (level : Nat) (leaf : Leaf) (d : Defined) :
    (leafD level leaf d).leaf = d.leaf ∧ (leafD level leaf d).firstcode = d.firstcode ∧
      (leafD level leaf d).firsttc = d.firsttc ∧ d.canoncode ≤ (leafD level leaf d).canoncode := by
  cases leaf <;> first
    | exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
    | exact ⟨(canonWrite_fields _ _).1, (canonWrite_fields _ _).2.1, (canonWrite_fields _ _).2.2,
        canonWrite_ge _ _⟩

/-- An off-path node after its preparation (nauty.c:808-856). -/
def offBody (ctx : Ctx n) (fuel level : Nat) (P : Nat × Nat × (Int × VSet n × Nat × Search n)) :
    Generic.Exit × Search n :=
  let c := classify ctx level P.1 P.2.2.2.2.2
  let lf := leafExit c.1 level c.2
  match lf.1 with
  | .done =>
    let s := sweep false ctx (n + 2) 100 fuel (n + 1) level P.1 P.2.2.1.toNat
      ((P.2.2.2.1.nextElem none).getD 0) (P.2.2.2.1.nextElem none) P.2.2.2.1 0 (cheapCheck false level lf.2)
    match s.1 with
    | .done => (.unwind (level - 1) false, afterSweep false level P.2.2.2.2.1 s.2.1 s.2.2)
    | e => (e, s.2.2)
  | _ => lf

theorem node_off_eq (ctx : Ctx n) (fuel level numcells : Nat) (st : Search n) :
    node false ctx (n + 2) 100 (fuel + 1) level numcells st =
      offBody ctx fuel level (prepareOther ctx 100 level numcells st) := by
  by_cases hd : (leafExit (classify ctx level (prepareOther ctx 100 level numcells st).1
      (prepareOther ctx 100 level numcells st).2.2.2.2.2).1 level
      (classify ctx level (prepareOther ctx 100 level numcells st).1
      (prepareOther ctx 100 level numcells st).2.2.2.2.2).2).1 = .done
  · rw [node_other_sweep ctx (n + 2) 100 fuel level numcells st hd]
    unfold offBody
    simp only [hd]
    split <;> rename_i heq <;> simp only [heq]
  · rw [node_other_leaf ctx (n + 2) 100 fuel level numcells st hd]
    unfold offBody
    simp only []

/-- **The congruence off the first path.** -/
theorem node_congr_off {k : Nat} {G : Colored n k} {ctx : Ctx n} (hn0 : 0 < n) (hgsz : ctx.g.size = n)
    (hsymm : ∀ u v, u < n → v < n → (ctx.g[u]!).mem v = (ctx.g[v]!).mem u)
    (hloop : ∀ v, v < n → (ctx.g[v]!).mem v = false) :
    ∀ fuel level numcells (st st' : Search n) (d : Defined),
      NodePre G ctx 100 level numcells st → n + 1 ≤ level + fuel →
      DefinedInv false ctx level d st → Agree d st st' →
      CPost (node false ctx (n + 2) 100 fuel level numcells st)
        (node false ctx (n + 2) 100 fuel level numcells st') d := by
  intro fuel
  induction fuel with
  | zero =>
    intro level numcells st st' d _ _ hd h
    rw [node, node]; exact ⟨rfl, d, ghost_of_inv hd, h⟩
  | succ fuel ih =>
    intro level numcells st st' d hin hfuel hd h
    have hl1 := hin.positive
    have hlevn : level ≤ n := by
      have hbc := hin.partition.bc
      change level ≤ bcount st.ptn level n at hbc
      have := bcount_le st.ptn level n
      omega
    obtain ⟨hdl, hdtc, hdle, cs, bs, fs, hlen, hc, hfc, hbc, -⟩ := definedInv_false.mp hd
    have hr := reads_of (numcells := numcells) hd
    obtain ⟨p1, p2, p3, p4, p5, hT⟩ := agree_prepare (numcells := numcells) h hd hl1
    have hm := (hc.prepare (tcLevel := 100) (numcells := numcells) (by omega)).1
    rw [hlen] at hm
    generalize hd1 : cmpD level (visit ctx level numcells st).2.1 (visit ctx level numcells st).2.2 d = d1
      at hT
    have hf1 := cmpD_fields level (visit ctx level numcells st).2.1 (visit ctx level numcells st).2.2 d
    rw [hd1] at hf1
    have hTc : (prepareOther ctx 100 level numcells st).2.2.2.2.2.compCanon =
        (compareCodes level (visit ctx level numcells st).2.1 (visit ctx level numcells st).2.2).compCanon :=
      (congrArg SearchState.compCanon (chooseTarget_fields ctx 100 level
        (visit ctx level numcells st).1
        (compareCodes level (visit ctx level numcells st).2.1 (visit ctx level numcells st).2.2))).trans rfl
    have hTl0 : (prepareOther ctx 100 level numcells st).2.2.2.2.2.canonlevel =
        (compareCodes level (visit ctx level numcells st).2.1 (visit ctx level numcells st).2.2).canonlevel :=
      (congrArg SearchState.canonlevel (chooseTarget_fields ctx 100 level
        (visit ctx level numcells st).1
        (compareCodes level (visit ctx level numcells st).2.1 (visit ctx level numcells st).2.2))).trans rfl
    have hTl : (prepareOther ctx 100 level numcells st).2.2.2.2.2.canonlevel = st.canonlevel := by
      rw [hTl0, compareCodes_eq]; rfl
    have hpos : 0 < (prepareOther ctx 100 level numcells st).2.2.2.2.2.compCanon → level < d1.canoncode := by
      intro hp
      rw [hTc] at hp
      rw [← hd1]; unfold cmpD; simp only [hp, ↓reduceIte]
      exact canonWrite_gt (hr.2.2.1 hp)
    have hd1le : d1.canoncode ≤ n + 2 := by
      rw [← hd1]; unfold cmpD; split
      · rename_i hp
        have := canonWrite_le (hr.2.2.1 hp) (d := d)
        omega
      · exact hdle
    have hzero : (prepareOther ctx 100 level numcells st).2.2.2.2.2.compCanon = 0 → level ≤ bs.length := by
      intro h0
      rcases hm.canonical.tri with ⟨-, -, hle, -⟩ | ⟨j, -, -, -, -, -, hj⟩
      · simp only [List.length_append, List.length_singleton] at hle; omega
      · rcases hj with ⟨hj, -⟩ | ⟨hj, -⟩ <;> rw [h0] at hj <;> omega
    have hsw := (hin.prepare hn0 hgsz hsymm hloop).2.2.2.2
    have hdl1 : d1.leaf = true := by rw [hf1.1]; exact hdl
    have hbl : st.canonlevel = bs.length := hc.canonical.blen
    rw [node_off_eq, node_off_eq]
    generalize hpT : prepareOther ctx 100 level numcells st = P at p1 p2 p3 p4 p5 hT hm hTc hTl hpos hzero hsw
    generalize hpT' : prepareOther ctx 100 level numcells st' = P' at p1 p2 p3 p4 p5 hT
    unfold offBody
    simp only []
    rw [p1, p3, p4, p5]
    have hcl := agree_classify hT hdl1 ctx level P.1
    have hb : ∀ sr, (classify ctx level P.1 P.2.2.2.2.2).1 = .better sr →
        level + 1 ≤ d1.canoncode ∧ sr ≤ (classify ctx level P.1 P.2.2.2.2.2).2.samerows := by
      intro sr hsr
      obtain ⟨h0, hsr'⟩ := classify_better hsr
      refine ⟨?_, hsr'⟩
      rcases Int.lt_or_eq_of_le h0 with hlt | heq
      · exact hpos hlt
      · have := hzero heq.symm
        omega
    have hlf := agree_leafExit hcl.2 hdl1 (classify ctx level P.1 P.2.2.2.2.2).1 level hb
    rw [hcl.1, hlf.1]
    split
    · rename_i heq
      have hI := (leafExit_done _ _ _).mp heq
      have hI' : (classify ctx level P.1 P'.2.2.2.2.2).1 = .internal := hcl.1.trans hI
      rw [classify_internal_state hI, classify_internal_state hI']
      simp only [leafExit_internal]
      have hpre := hsw hI
      have hinv : DefinedInv false ctx (level + 1) d1 (cheapCheck false level P.2.2.2.2.2) :=
        definedInv_false.mpr ⟨hdl1, by rw [hf1.2.2.1, hf1.2.1]; exact hdtc, hd1le,
          cs ++ [P.2.1], bs, fs, by simp only [List.length_append, List.length_singleton]; omega,
          hm.cheap false level, by rw [hf1.2.1]; exact hfc, by have := hf1.2.2.2; omega,
          fun hp => by rw [cheap_compCanon] at hp; have := hpos hp; omega⟩
      have hs := sweep_congr hn0 hgsz hsymm hloop (fuel := fuel) (level := level) (numcells := P.1)
        (tc := P.2.2.1.toNat) (tv1 := (P.2.2.2.1.nextElem none).getD 0)
        (fun lv nc s s' d hin hf hd h => ih lv nc s s' d hin hf hd h) (n + 1) _ _ 0 _ _ d1 hpre (by omega)
        hinv (Agree.blind (blind_cheap false level) hT)
      generalize sweep false ctx (n + 2) 100 fuel (n + 1) level P.1 P.2.2.1.toNat
          ((P.2.2.2.1.nextElem none).getD 0) (P.2.2.2.1.nextElem none) P.2.2.2.1 0
          (cheapCheck false level P.2.2.2.2.2) = r at hs ⊢
      generalize sweep false ctx (n + 2) 100 fuel (n + 1) level P.1 P.2.2.1.toNat
          ((P.2.2.2.1.nextElem none).getD 0) (P.2.2.2.1.nextElem none) P.2.2.2.1 0
          (cheapCheck false level P'.2.2.2.2.2) = r' at hs ⊢
      obtain ⟨e, idx, out⟩ := r
      obtain ⟨e', idx', out'⟩ := r'
      obtain ⟨hse, hsi, d', hg, ha⟩ := hs
      simp only at hse hsi hg ha
      subst hse hsi
      cases e' with
      | done =>
        exact ⟨rfl, d', (hg.of_fc hf1.2.1).of_cl (afterSweep_canonlevel _ _ _ _ _),
          Agree.blind (blind_afterSweep _ _ _ _) ha⟩
      | fuel => exact ⟨rfl, d', hg.of_fc hf1.2.1, ha⟩
      | unwind t sh => exact ⟨rfl, d', hg.of_fc hf1.2.1, ha⟩
    · rename_i hne
      · refine ⟨hlf.1, _, ?_, hlf.2⟩
        have hlc := leafExit_canonlevel (classify ctx level P.1 P.2.2.2.2.2).1 level
          (classify ctx level P.1 P.2.2.2.2.2).2
        rw [classify_canonlevel, hTl] at hlc
        have hlf2 := leafD_fields level (classify ctx level P.1 P.2.2.2.2.2).1 d1
        refine ⟨by rw [hlf2.1]; exact hdl1, by rw [hlf2.2.2.1, hlf2.2.1, hf1.2.2.1, hf1.2.1]; exact hdtc,
          by rw [hlf2.2.1, hf1.2.1], ?_, ?_⟩
        · cases hcc : (classify ctx level P.1 P.2.2.2.2.2).1 with
          | better sr =>
            have := (hb sr hcc).1
            have := canonWrite_le (d := d1) (p := level + 1) this
            simp only [leafD]
            omega
          | _ => simp only [leafD]; exact hd1le
        · rw [hlc]
          cases hcc : (classify ctx level P.1 P.2.2.2.2.2).1 with
          | better sr =>
            have := canonWrite_gt (d := d1) (p := level + 1) (hb sr hcc).1
            simp only [leafD, leafLevel]
            omega
          | _ =>
            have := hf1.2.2.2
            simp only [leafD, leafLevel]
            omega


/-! ## The first path -/


theorem Agree.orbits {d : Defined} {st st' : Search n} (h : Agree d st st') : st'.orbits = st.orbits :=
  (congrArg SearchState.orbits h.1).trans rfl

/-- The first path's sweep after its first child (nauty.c:650-692): every
later child is off the path. -/
theorem sweep_congr_first {k : Nat} {G : Colored n k} {ctx : Ctx n} (hn0 : 0 < n) (hgsz : ctx.g.size = n)
    (hsymm : ∀ u v, u < n → v < n → (ctx.g[u]!).mem v = (ctx.g[v]!).mem u)
    (hloop : ∀ v, v < n → (ctx.g[v]!).mem v = false)
    {fuel level numcells tc tv1 : Nat} :
    ∀ cfuel cursor cell index (st st' : Search n) (d : Defined),
      SweepPre G ctx 100 true level numcells tc tv1 cursor cell st → n ≤ level + fuel →
      DefinedInv false ctx (level + 1) d st → Agree d st st' →
      SPostC (sweep true ctx (n + 2) 100 fuel cfuel level numcells tc tv1 cursor cell index st)
        (sweep true ctx (n + 2) 100 fuel cfuel level numcells tc tv1 cursor cell index st') d := by
  intro cfuel
  induction cfuel with
  | zero =>
    intro cursor cell index st st' d _ _ hd h
    cases cursor <;> (rw [sweep, sweep]; exact ⟨rfl, rfl, d, ghost_of_inv hd, h⟩)
  | succ cfuel ih =>
    intro cursor cell index st st' d hin hfuel hd h
    cases cursor with
    | none => rw [sweep, sweep]; exact ⟨rfl, rfl, d, ghost_of_inv hd, h⟩
    | some tv =>
      have hpast : tv1 < tv := hin.past rfl tv rfl
      have hne : (tv == tv1) = false := by simp; omega
      rw [sweep, sweep]
      simp only [Bool.not_true, Bool.false_or, Bool.true_and, hne, Bool.false_eq_true, ↓reduceIte,
        Agree.orbits h]
      by_cases horb : (st.orbits[tv]! == tv) = true
      · simp only [horb, ↓reduceIte]
        have hcin := hin.child hn0 hgsz hsymm (tv := tv)
        have hcd := inv_child (first := true) (tc := tc) (tv := tv) hd
        have hca := Agree.blind (blind_child true level tc tv) h
        have hpost := node_congr_off hn0 hgsz hsymm hloop fuel _ _ _ _ _ hcin (by omega) hcd hca
        have hsafe := node_safe (fuel := fuel) hn0 hgsz hsymm hloop hcin
        have hre := hin.restore (fuel := fuel) hn0 hgsz hsymm hsafe
        obtain ⟨cs, bs, fs, hlen, hcmp, hfc⟩ : ∃ cs bs fs, cs.length + 1 = level + 1 ∧
            Comparison ctx cs bs fs (child true level tc tv st) ∧ d.firstcode = fs.length + 2 := by
          obtain ⟨-, -, -, cs, bs, fs, hlen, hc, hfc, -, -⟩ := definedInv_false.mp hcd
          exact ⟨cs, bs, fs, hlen, hc, hfc⟩
        obtain ⟨bs', hrc, -⟩ := node_codes (fuel := fuel) hn0 hgsz hsymm hloop hcin (by omega) hlen hcmp
        generalize hcall : node false ctx (n + 2) 100 fuel (level + 1) (numcells + 1)
          (child true level tc tv st) = result at hpost hre hrc hsafe
        generalize hcall' : node false ctx (n + 2) 100 fuel (level + 1) (numcells + 1)
          (child true level tc tv st') = result' at hpost
        obtain ⟨exit, out⟩ := result
        obtain ⟨exit', out'⟩ := result'
        obtain ⟨hex, d', hg, ha⟩ := hpost
        simp only at hex hg ha hrc hre
        subst hex
        have hret := ret_of hrc hg hfc hlen
        have hle := Agree.blind (blind_erase tv) ha
        have hinv := inv_after (tv := tv) hret
        have hgl : GhostRet d d' { out with fixedpts := out.fixedpts.erase tv } := hg.of_cl rfl
        generalize hL : ({ out with fixedpts := out.fixedpts.erase tv } : Search n) = L at hle hre hinv hgl ⊢
        generalize hL' : ({ out' with fixedpts := out'.fixedpts.erase tv } : Search n) = L' at hle ⊢
        have hLA := Agree.autos hle
        have hR := Agree.blind (blind_recover (n + 2) level) hle
        have hRo := Agree.orbits hR
        have hgo : ∀ smaller : VSet n, (∀ v, smaller.mem v = true → cell.mem v = true) → ∀ index',
            SPostC (sweep true ctx (n + 2) 100 fuel cfuel level numcells tc tv1 (smaller.nextElem (some tv))
                smaller index' (Hex.GraphIso.Nauty.recover (n + 2) level L))
              (sweep true ctx (n + 2) 100 fuel cfuel level numcells tc tv1 (smaller.nextElem (some tv))
                smaller index' (Hex.GraphIso.Nauty.recover (n + 2) level L')) d := fun smaller hsub _ =>
          (ih _ _ _ _ _ _ (hre.next hsub) hfuel hinv hR).of_fc hg.2.2.1
        cases exit' with
        | fuel => exact ⟨rfl, rfl, d', hgl, hle⟩
        | done =>
          simp only [Id.run_pure, apply_ite Id.run, hRo]
          exact hgo _ (fun v hv => hv) _
        | unwind t sh =>
          simp only [Id.run_pure, apply_ite Id.run, hRo]
          rw [shortprune_congr hLA]
          split
          · exact ⟨rfl, rfl, d', hgl, hle⟩
          · split
            · exact hgo _ (fun v hv => shortprune_subset hv) _
            · exact hgo _ (fun v hv => hv) _
      · simp only [horb, Bool.false_eq_true, ↓reduceIte]
        exact ih _ _ _ _ _ _ (hin.next (fun v hv => hv)) hfuel hd h


theorem chooseFirst_put (ctx : Ctx n) (tcL level nc : Nat) (st j : Search n) :
    chooseTarget true ctx tcL level nc (put st j) =
      ((chooseTarget true ctx tcL level nc st).1, (chooseTarget true ctx tcL level nc st).2.1,
        (chooseTarget true ctx tcL level nc st).2.2.1,
        put (chooseTarget true ctx tcL level nc st).2.2.2
          { j with firsttc := j.firsttc.set! level (chooseTarget true ctx tcL level nc st).1 }) := by
  unfold chooseTarget
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true,
    Id.run_pure, apply_ite Id.run]
  split <;> rfl

theorem prepareFirst_put (ctx : Ctx n) (level nc : Nat) (st j : Search n) :
    Generic.prepareFirst ctx 100 level nc (put st j) =
      ((Generic.prepareFirst ctx 100 level nc st).1, (Generic.prepareFirst ctx 100 level nc st).2.1,
        (Generic.prepareFirst ctx 100 level nc st).2.2.1, (Generic.prepareFirst ctx 100 level nc st).2.2.2.1,
        put (Generic.prepareFirst ctx 100 level nc st).2.2.2.2
          { j with
            firstcode := j.firstcode.set! level (visit ctx level nc st).2.1
            firsttc := j.firsttc.set! level (Generic.prepareFirst ctx 100 level nc st).2.1 }) := by
  unfold Generic.prepareFirst
  dsimp only [policy, Generic.Policy.visit, Generic.Policy.chooseTarget, Generic.Policy.recordFirst]
  rw [visit_put]
  show ((visit ctx level nc st).1, chooseTarget true ctx 100 level (visit ctx level nc st).1
    (put (recordFirst level (visit ctx level nc st).2.1 (visit ctx level nc st).2.2)
      { j with firstcode := j.firstcode.set! level (visit ctx level nc st).2.1 })) = _
  rw [chooseFirst_put]

theorem firstterminal_canonlevel (level : Nat) (st : Search n) :
    (firstterminal level st).canonlevel = level := by
  unfold firstterminal; simp only [Id.run_bind, Id.run_pure]

theorem foldl_set_agree2 {α : Type} [Inhabited α] (v v' : Nat → α) : ∀ (l : List Nat) (a a' : Array α),
    a'.size = a.size → ∀ i, (i ∈ l → v' i = v i) → (i ∉ l → a'[i]! = a[i]!) →
      (l.foldl (fun r i => r.set! i (v' i)) a')[i]! = (l.foldl (fun r i => r.set! i (v i)) a)[i]!
  | [], a, a', _, i, _, h2 => h2 (by simp)
  | p :: l, a, a', hs, i, h1, h2 => by
    simp only [List.foldl_cons]
    by_cases hil : i ∈ l
    · exact foldl_set_agree2 v v' l _ _ (by simp [hs]) i (fun _ => h1 (by simp [hil]))
        (fun h => absurd hil h)
    · refine foldl_set_agree2 v v' l _ _ (by simp [hs]) i (fun h => absurd h hil) (fun _ => ?_)
      by_cases hip : i = p
      · subst hip
        rw [h1 (by simp)]
        exact set_agree hs i (v i) i (fun h => absurd rfl h)
      · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hip), Array.getElem!_set!_ne _ _ _ _ (Ne.symm hip)]
        exact h2 (by simp [hip, hil])

theorem firstterminal_eq (level : Nat) (st : Search n) :
    firstterminal level st =
      { st with
        maxlevel := level
        gcaFirst := level, allsamelevel := level, eqlevFirst := level
        firstcode := st.firstcode.set! (level + 1) codeSentinel
        firsttc := st.firsttc.set! (level + 1) (-1)
        firstlab := st.lab
        canonlevel := level, eqlevCanon := Int.ofNat level, gcaCanon := level
        compCanon := 0
        samerows := 0
        canonlab := st.lab
        canupdates := 1
        canoncode := ((List.range (level + 1)).foldl
          (fun r i => r.set! i ((st.firstcode.set! (level + 1) codeSentinel)[i]!))
          st.canoncode).set! (level + 1) codeSentinel } := by
  rw [firstterminal]
  simp only [Id.run_bind, Id.run_pure]
  rw [forIn_range_list, forIn_copy]
  rfl

/-- **The first leaf** (nauty.c:871-888): it copies `firstcode[1..level]`
(held) into `canoncode`, and `canoncode[0]`, the copy of the unwritten
`firstcode[0]`, is outside every held prefix. -/
theorem agree_firstterminal {d : Defined} {R R' : Search n} (h : Agree d R R') (level : Nat)
    (hfc : level + 1 ≤ d.firstcode) (htc : level + 1 ≤ d.firsttc) :
    Agree (Defined.leafAt level) (firstterminal level R) (firstterminal level R') := by
  obtain ⟨j, rfl⟩ : ∃ j, R' = put R j := ⟨R', h.eq_put⟩
  obtain ⟨-, s2, s3, s4, s5, h6, h7, h8, -, -⟩ := h
  rw [firstterminal_eq, firstterminal_eq]
  have hs2 : (j.firstcode.set! (level + 1) codeSentinel).size =
      (R.firstcode.set! (level + 1) codeSentinel).size := by
    simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact s2
  have hf2 : ∀ i, i < level + 2 → (j.firstcode.set! (level + 1) codeSentinel)[i]! =
      (R.firstcode.set! (level + 1) codeSentinel)[i]! ∨ i = 0 := by
    intro i hi
    by_cases h0 : i = 0
    · exact Or.inr h0
    · left
      exact set_agree s2 _ _ i (fun hne => h6 i (by omega) (by omega))
  refine ⟨rfl, hs2, ?_, ?_, s5, ?_, ?_, ?_, fun _ h => absurd h (Nat.not_lt_zero _), fun _ => ⟨rfl, rfl, rfl⟩⟩
  · have e1 := foldl_copy_size (src := (put R j).firstcode.set! (level + 1) codeSentinel)
      (List.range (level + 1)) (put R j).canoncode
    have e2 := foldl_copy_size (src := R.firstcode.set! (level + 1) codeSentinel)
      (List.range (level + 1)) R.canoncode
    simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at e1 e2 ⊢
    rw [e1, e2]; exact s3
  · simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact s4
  · intro i h1 h2
    simp only [Defined.leafAt] at h2
    exact set_agree s2 _ _ i (fun hne => h6 i h1 (by omega))
  · intro i h1 h2
    simp only [Defined.leafAt] at h2
    have hsz : ((List.range (level + 1)).foldl
        (fun r i => r.set! i ((j.firstcode.set! (level + 1) codeSentinel)[i]!)) j.canoncode).size =
        ((List.range (level + 1)).foldl
        (fun r i => r.set! i ((R.firstcode.set! (level + 1) codeSentinel)[i]!)) R.canoncode).size := by
      rw [foldl_copy_size, foldl_copy_size]; exact s3
    apply set_agree hsz
    intro hne
    apply foldl_set_agree2 _ _ _ _ _ s3 i
    · intro _
      rcases hf2 i (by omega) with e | e
      · exact e
      · omega
    · intro hi; simp at hi; omega
  · intro i h1 h2
    simp only [Defined.leafAt] at h2
    exact set_agree s4 _ _ i (fun hne => h8 i h1 (by omega))

theorem prepareFirst_fields (ctx : Ctx n) (level nc : Nat) (st : Search n) :
    let P := Generic.prepareFirst ctx 100 level nc st
    P.2.2.2.2.firstcode = st.firstcode.set! level (visit ctx level nc st).2.1 ∧
    P.2.2.2.2.firsttc = st.firsttc.set! level P.2.1 ∧
    P.2.2.2.2.canoncode = st.canoncode ∧ P.2.2.2.2.canong = st.canong ∧
    P.2.2.2.2.samerows = st.samerows ∧ P.2.2.2.2.firstlab = st.firstlab ∧
    P.2.2.2.2.canonlab = st.canonlab ∧ P.2.2.2.2.maxlevel = st.maxlevel := by
  intro P
  have e : P.2.2.2.2 = _ := chooseFirst_fields ctx 100 level (visit ctx level nc st).1
    (recordFirst level (visit ctx level nc st).2.1 (visit ctx level nc st).2.2)
  simp only [P] at e ⊢
  unfold Generic.prepareFirst at e ⊢
  dsimp only [policy, Generic.Policy.visit, Generic.Policy.chooseTarget, Generic.Policy.recordFirst] at e ⊢
  rw [e]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **First-path preparation** (nauty.c:588-617): it writes
`firstcode[level]` and `firsttc[level]`, extending both held prefixes. -/
theorem agree_prepareFirst {d : Defined} {st st' : Search n} (h : Agree d st st') (ctx : Ctx n)
    (level nc : Nat) (hfc : d.firstcode = level) (htc : d.firsttc = level) :
    let P := Generic.prepareFirst ctx 100 level nc st
    let P' := Generic.prepareFirst ctx 100 level nc st'
    P'.1 = P.1 ∧ P'.2.1 = P.2.1 ∧ P'.2.2.1 = P.2.2.1 ∧ P'.2.2.2.1 = P.2.2.2.1 ∧
      Agree { d with firstcode := level + 1, firsttc := level + 1 } P.2.2.2.2 P'.2.2.2.2 := by
  intro P P'
  obtain ⟨j, rfl⟩ : ∃ j, st' = put st j := ⟨st', h.eq_put⟩
  obtain ⟨-, s2, s3, s4, s5, h6, h7, h8, h9, h10⟩ := h
  simp only [P']
  rw [prepareFirst_put]
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := prepareFirst_fields ctx level nc st
  refine ⟨rfl, rfl, rfl, rfl, Agree.of_put ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [f1]; simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact s2
  · rw [f3]; exact s3
  · rw [f2]; simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact s4
  · rw [f4]; exact s5
  · intro i h1 h2
    rw [f1]
    exact set_agree s2 _ _ i (fun hne => h6 i h1 (by simp only at h2; omega))
  · rw [f3]; exact h7
  · intro i h1 h2
    rw [f2]
    exact set_agree s4 _ _ i (fun hne => h8 i h1 (by simp only at h2; omega))
  · rw [f4, f5]; exact h9
  · intro hl; rw [f6, f7, f8]; exact h10 hl


/-- The first sweep's next sibling's entry, after the first child's
return (nauty.c:666-676). -/
theorem inv_afterFirst {ctx : Ctx n} {level tv : Nat} {d' : Defined} {out : Search n}
    (hr : DefinedRet ctx (level + 1) d' out) :
    DefinedInv false ctx (level + 1) d'
      (Hex.GraphIso.Nauty.recover (n + 2) level
        { afterChildFirst level tv out with fixedpts := out.fixedpts.erase tv }) := by
  obtain ⟨hl, htc, hle, stem, bs, fs, hlen, hrc, hfc, hbc⟩ := hr
  have hst : stem.length = level := by omega
  have hrc' : ReturnCodes ctx stem bs fs
      { afterChildFirst level tv out with fixedpts := out.fixedpts.erase tv } := hrc.fields rfl rfl rfl
  have hcmp := hrc'.recover (n + 2)
  have hnp := recover_nonpos hrc'.nonpos (n + 2) stem.length
  rw [hst] at hcmp hnp
  exact definedInv_false.mpr ⟨hl, htc, hle, stem, bs, fs, by omega, hcmp, hfc, hbc, fun h => by omega⟩

/-- The first path's sweep, from its first child (nauty.c:650-692). -/
theorem sweep_congr_firstStep {k : Nat} {G : Colored n k} {ctx : Ctx n} (hn0 : 0 < n)
    (hgsz : ctx.g.size = n)
    (hsymm : ∀ u v, u < n → v < n → (ctx.g[u]!).mem v = (ctx.g[v]!).mem u)
    (hloop : ∀ v, v < n → (ctx.g[v]!).mem v = false)
    {fuel cfuel level numcells tc tv index : Nat} {cell : VSet n} {R R' : Search n} {L : Defined}
    (horbit : R.orbits[tv]! = tv) (horbit' : R'.orbits[tv]! = tv) (hfuel : n ≤ level + fuel)
    (hpost : CPost (node true ctx (n + 2) 100 fuel (level + 1) (numcells + 1) (child true level tc tv R))
      (node true ctx (n + 2) 100 fuel (level + 1) (numcells + 1) (child true level tc tv R')) L)
    {codes bs fs : List Nat} (hlen : codes.length = level)
    (hchild : ReturnCodes ctx codes bs fs
      (node true ctx (n + 2) 100 fuel (level + 1) (numcells + 1) (child true level tc tv R)).2)
    (hfc : L.firstcode = fs.length + 2)
    (hready : let out := (node true ctx (n + 2) 100 fuel (level + 1) (numcells + 1)
        (child true level tc tv R)).2
      let left := { afterChildFirst level tv out with fixedpts := out.fixedpts.erase tv }
      SweepPre G ctx 100 true level numcells tc tv none cell
        (Hex.GraphIso.Nauty.recover (n + 2) level left)) :
    SPostC (sweep true ctx (n + 2) 100 fuel (cfuel + 1) level numcells tc tv (some tv) cell index R)
      (sweep true ctx (n + 2) 100 fuel (cfuel + 1) level numcells tc tv (some tv) cell index R') L := by
  dsimp only at hready
  rw [sweep, sweep]
  simp only [Bool.not_true, horbit, horbit', beq_self_eq_true, Bool.or_true,
    Bool.and_self, Bool.false_and, ite_true]
  generalize hcall : node true ctx (n + 2) 100 fuel (level + 1) (numcells + 1)
    (child true level tc tv R) = result at hchild hready hpost
  generalize hcall' : node true ctx (n + 2) 100 fuel (level + 1) (numcells + 1)
    (child true level tc tv R') = result' at hpost
  obtain ⟨exit, out⟩ := result
  obtain ⟨exit', out'⟩ := result'
  obtain ⟨hex, d', hg, ha⟩ := hpost
  simp only at hex hg ha hchild hready
  subst hex
  dsimp only
  have hret := ret_of (level := level + 1) hchild hg hfc (by omega)
  have hinv : DefinedInv false ctx (level + 1) d' (Hex.GraphIso.Nauty.recover (n + 2) level
      { afterChildFirst level tv out with fixedpts := (afterChildFirst level tv out).fixedpts.erase tv }) :=
    inv_afterFirst hret
  have hready2 : SweepPre G ctx 100 true level numcells tc tv none cell (Hex.GraphIso.Nauty.recover (n + 2) level
      { afterChildFirst level tv out with fixedpts := (afterChildFirst level tv out).fixedpts.erase tv }) :=
    hready
  have hA : Agree d' (afterChildFirst level tv out) (afterChildFirst level tv out') :=
    Agree.blind (blind_afterChildFirst level tv) ha
  have hgA : GhostRet L d' (afterChildFirst level tv out) := hg.of_cl rfl
  clear hready hret hchild hcall hcall' ha hg
  generalize afterChildFirst level tv out = A at hinv hready2 hA hgA ⊢
  generalize afterChildFirst level tv out' = A' at hA ⊢
  have hle : Agree d' { A with fixedpts := A.fixedpts.erase tv } { A' with fixedpts := A'.fixedpts.erase tv } :=
    Agree.blind (blind_erase tv) hA
  have hgl : GhostRet L d' { A with fixedpts := A.fixedpts.erase tv } := hgA.of_cl rfl
  have hLA := Agree.autos hle
  have hR := Agree.blind (blind_recover (n + 2) level) hle
  have hRo := Agree.orbits hR
  have hgo : ∀ smaller : VSet n, (∀ v, smaller.mem v = true → cell.mem v = true) → ∀ index',
      SPostC (sweep true ctx (n + 2) 100 fuel cfuel level numcells tc tv (smaller.nextElem (some tv))
          smaller index' (Hex.GraphIso.Nauty.recover (n + 2) level { A with fixedpts := A.fixedpts.erase tv }))
        (sweep true ctx (n + 2) 100 fuel cfuel level numcells tc tv (smaller.nextElem (some tv))
          smaller index' (Hex.GraphIso.Nauty.recover (n + 2) level { A' with fixedpts := A'.fixedpts.erase tv }))
        L := by
    intro smaller hsub index'
    have hp : SweepPre G ctx 100 true level numcells tc tv (smaller.nextElem (some tv)) smaller
        (Hex.GraphIso.Nauty.recover (n + 2) level { A with fixedpts := A.fixedpts.erase tv }) := by
      refine ⟨?_, hready2.positive, hready2.partition, hready2.target.subset hsub,
        (fun _ hv => VSet.nextElem_mem hv), hready2.stored, hready2.ancestor, hready2.canonAncestor,
        hready2.history, hready2.recorded, hready2.equitable, hready2.boundary, hready2.cheapBound,
        hready2.path, hready2.small⟩
      intro _ v hv
      have hn := (VSet.nextElem_eq_some_iff.mp hv).2.1
      change tv + 1 ≤ v at hn
      omega
    exact (sweep_congr_first hn0 hgsz hsymm hloop _ _ _ _ _ _ _ hp hfuel hinv hR).of_fc hgA.2.2.1
  cases exit' with
  | fuel => exact ⟨rfl, rfl, d', hgl, hle⟩
  | done =>
    simp only [Id.run_pure, Bool.false_eq_true, ite_false, hRo]
    exact hgo _ (fun v hv => hv) _
  | unwind t sh =>
    simp only [Id.run_pure, apply_ite Id.run, Bool.false_eq_true, ite_false, hRo]
    rw [shortprune_congr hLA]
    split
    · exact ⟨rfl, rfl, d', hgl, hle⟩
    · split
      · exact hgo _ (fun v hv => shortprune_subset hv) _
      · exact hgo _ (fun v hv => hv) _

theorem node_congr_first {k : Nat} {G : Colored n k} {ctx : Ctx n} (hn0 : 0 < n) (hgsz : ctx.g.size = n)
    (hsymm : ∀ u v, u < n → v < n → (ctx.g[u]!).mem v = (ctx.g[v]!).mem u)
    (hloop : ∀ v, v < n → (ctx.g[v]!).mem v = false)
    {fuel level numcells last : Nat} {st leaf : Search n}
    (hpath : Generic.FirstPath ctx 100 fuel level numcells st last leaf)
    (hin : FirstPre G ctx level numcells st) (hcanon : st.canoncode.size = n + 2)
    (hfuel : n + 1 ≤ level + fuel) {d : Defined} (hd : DefinedInv true ctx level d st)
    {st' : Search n} (h : Agree d st st') :
    CPost (node true ctx (n + 2) 100 fuel level numcells st)
      (node true ctx (n + 2) 100 fuel level numcells st') (Defined.leafAt last) := by
  induction hpath generalizing d st' with
  | leaf fuel level numcells st hdisc =>
    simp only [DefinedInv, ite_true] at hd
    obtain ⟨hl, hfc, htc, -⟩ := hd
    obtain ⟨e1, -, -, -, ha⟩ := agree_prepareFirst h ctx level numcells hfc htc
    have hbc := hin.partition.bc
    have hb := bcount_le st.ptn level n
    rw [node_first, node_first]
    simp only [e1, hdisc, beq_self_eq_true, ite_true, Id.run_pure]
    refine ⟨rfl, Defined.leafAt level, ⟨rfl, rfl, rfl, ?_, ?_⟩, agree_firstterminal ha level (Nat.le_refl _)
      (Nat.le_refl _)⟩
    · simp only [Defined.leafAt]; omega
    · rw [firstterminal_canonlevel]; simp only [Defined.leafAt]; omega
  | @step fuel level numcells last st leaf tv hopen htv horbit tail ih =>
    have hd0 := hd
    simp only [DefinedInv, ite_true] at hd
    obtain ⟨hl, hfc, htc, cs, hlen, hstore, hlt⟩ := hd
    obtain ⟨e1, e2, e3, e4, ha⟩ := agree_prepareFirst h ctx level numcells hfc htc
    let r := Generic.prepareFirst ctx 100 level numcells st
    let ready := cheapCheck true level r.2.2.2.2
    let ch := child true level r.2.1.toNat tv ready
    let codes := cs ++ [(st.refined ctx level numcells).longcode]
    have hlength : codes.length = level := by
      simp only [codes, List.length_append, List.length_singleton]; omega
    have hentry := hin.child hn0 hsymm htv hgsz hloop
    have hcanonChild : ch.canoncode.size = n + 2 := by
      change ready.canoncode.size = n + 2
      unfold ready cheapCheck
      split <;> change r.2.2.2.2.canoncode.size = n + 2
      all_goals rw [prepareFirst_canoncode, hcanon]
    have hstored : StoredCodes ch.firstcode 1 codes := by
      change StoredCodes ready.firstcode 1 codes
      unfold ready cheapCheck
      split <;> exact hin.code_prefix hlen hstore
    have hcodeslt : ∀ c ∈ codes, c < codeSentinel := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hlt c hc
      · have he := List.mem_singleton.mp hc
        subst c
        exact refine_longcode_lt ctx level st.lab st.ptn st.active numcells
    have hrd := Agree.blind (blind_cheap true level) ha
    have hca := Agree.blind (blind_child true level r.2.1.toNat tv) hrd
    have hcd : DefinedInv true ctx (level + 1) { d with firstcode := level + 1, firsttc := level + 1 } ch := by
      simp only [DefinedInv, ite_true]
      exact ⟨hl, by first | rfl | trivial, by first | rfl | trivial, codes, by omega, hstored, hcodeslt⟩
    have hpost := ih hentry hcanonChild (by omega) hcd hca
    obtain ⟨fs, bs, -, hlast, hchild⟩ := firstPath_codes hn0 hgsz hsymm hloop tail hentry hcanonChild
      (by omega) (show codes.length + 1 = level + 1 by omega) hstored hcodeslt
    have hsafe := firstPath_safe hn0 hgsz hsymm hloop tail hentry
    have hready := firstChild_ready hin hn0 hsymm hopen htv horbit tail hsafe hgsz hloop
    have horbit' : (cheapCheck true level (Generic.prepareFirst ctx 100 level numcells st').2.2.2.2).orbits[tv]!
        = tv := by rw [Agree.orbits hrd]; exact horbit
    rw [node_first, node_first]
    simp only [e1, e2, e3, e4, beq_eq_false_iff_ne.mpr hopen, Bool.false_eq_true, ite_false, htv,
      Option.getD_some]
    have hs := sweep_congr_firstStep (G := G) (cfuel := n) (index := 0) (cell := r.2.2.1) hn0 hgsz hsymm
      hloop horbit horbit' (by omega) hpost (codes := codes) hlength hchild
      (by simp only [Defined.leafAt, hlast]) hready
    generalize sweep true ctx (n + 2) 100 fuel (n + 1) level (Generic.prepareFirst ctx 100 level numcells st).1
      (Generic.prepareFirst ctx 100 level numcells st).2.1.toNat tv (some tv)
      (Generic.prepareFirst ctx 100 level numcells st).2.2.1 0
      (cheapCheck true level (Generic.prepareFirst ctx 100 level numcells st).2.2.2.2) = S at hs ⊢
    generalize sweep true ctx (n + 2) 100 fuel (n + 1) level (Generic.prepareFirst ctx 100 level numcells st).1
      (Generic.prepareFirst ctx 100 level numcells st).2.1.toNat tv (some tv)
      (Generic.prepareFirst ctx 100 level numcells st).2.2.1 0
      (cheapCheck true level (Generic.prepareFirst ctx 100 level numcells st').2.2.2.2) = S' at hs ⊢
    obtain ⟨ex, idx, out⟩ := S
    obtain ⟨ex', idx', out'⟩ := S'
    obtain ⟨h1, h2, d2, hg2, ha2⟩ := hs
    simp only at h1 h2 hg2 ha2
    subst h1 h2
    cases ex' with
    | done =>
      exact ⟨rfl, d2, hg2.of_cl (afterSweep_canonlevel _ _ _ _ _),
        Agree.blind (blind_afterSweep true level _ _) ha2⟩
    | fuel => exact ⟨rfl, d2, hg2, ha2⟩
    | unwind t sh => exact ⟨rfl, d2, hg2, ha2⟩

/-- **`NodeCongr`**: Hex's search reads only what the C has written. -/
theorem nodeCongr : NodeCongr (n := n) := by
  intro first ctx level numcells fuel d st st' hs hd h
  obtain ⟨hn0, hfuel, ⟨k, G, rfl, hpre⟩, -, hb, -, -⟩ := hs
  cases first with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpre
    obtain ⟨hex, d', hg, ha⟩ := node_congr_off hn0 (rows_size G) (rows_symm G) (rows_loop G)
      fuel level numcells st st' d hpre hfuel hd h
    obtain ⟨-, -, -, cs, bs, fs, hlen, hcmp, hfc, -, -⟩ := definedInv_false.mp hd
    obtain ⟨bs', hrc, -⟩ := node_codes (fuel := fuel) hn0 (rows_size G) (rows_symm G) (rows_loop G) hpre
      hfuel hlen hcmp
    exact ⟨d', ret_of hrc hg hfc hlen, hex, ha⟩
  | true =>
    simp only [↓reduceIte] at hpre
    obtain ⟨hin, horb⟩ := hpre
    obtain ⟨-, -, -, -, hcanon, -⟩ := hb
    obtain ⟨last, leaf, hpath⟩ := firstPath_exists (tcLevel := 100) hn0 hin.positive hin.partition horb hfuel
    obtain ⟨hex, d', hg, ha⟩ := node_congr_first hn0 (rows_size G) (rows_symm G) (rows_loop G) hpath hin
      hcanon hfuel hd h
    have hd' := hd
    simp only [DefinedInv, ↓reduceIte] at hd'
    obtain ⟨-, -, -, cs, hlen, hstore, hlt⟩ := hd'
    obtain ⟨fs, bs, -, hlast, hrc⟩ := firstPath_codes hn0 (rows_size G) (rows_symm G) (rows_loop G) hpath hin
      hcanon hfuel hlen hstore hlt
    exact ⟨d', ret_of hrc hg (by simp only [Defined.leafAt, hlast]) hlen, hex, ha⟩

end LvccNautyProofs.Search

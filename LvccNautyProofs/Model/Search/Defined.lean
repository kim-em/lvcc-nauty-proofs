/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Search

/-!
# What the search has written (v7 draft)

`DefinedInv` (Spec/Search) ties the ghost `Defined` record to Hex's state.
This file holds its Hex side: the first leaf establishes it
(`firstterminal_defined`), and the two statements WP4 proves next:

* `ReadsCovered`: every read of the codes, `firsttc`, `firstlab`,
  `canonlab`, `maxlevel` and `canong` that `node` makes is at a held index.
  This is what each C read needs.
* `NodeCongr`: the congruence form. A state that agrees with `st` on the
  held parts gives the same exit and agrees with the result on the held
  parts after. So Hex's search reads only the held parts, and the C's
  indeterminate cells cannot change its course.
-/

namespace LvccNautyProofs.Search

open Hex.GraphIso Hex.GraphIso.Nauty LvccNautyProofs.Spec

variable {n : Nat}

/-- `st` with the unwritten arrays (and `maxlevel`) of `j`. -/
def put (st j : Search n) : Search n :=
  { st with
    firstcode := j.firstcode
    canoncode := j.canoncode
    firsttc := j.firsttc
    firstlab := j.firstlab
    canonlab := j.canonlab
    canong := j.canong
    maxlevel := j.maxlevel }

/-- **`st'` agrees with `st` on what `d` holds**: every other field is
equal, and the unwritten arrays agree on their held entries. -/
def Agree (d : Defined) (st st' : Search n) : Prop :=
  put st' st = st ∧
  st'.firstcode.size = st.firstcode.size ∧ st'.canoncode.size = st.canoncode.size ∧
  st'.firsttc.size = st.firsttc.size ∧ st'.canong.size = st.canong.size ∧
  (∀ i, 1 ≤ i → i < d.firstcode → st'.firstcode[i]! = st.firstcode[i]!) ∧
  (∀ i, 1 ≤ i → i < d.canoncode → st'.canoncode[i]! = st.canoncode[i]!) ∧
  (∀ i, 1 ≤ i → i < d.firsttc → st'.firsttc[i]! = st.firsttc[i]!) ∧
  (∀ i, i < st.samerows → st'.canong[i]! = st.canong[i]!) ∧
  (d.leaf = true → st'.firstlab = st.firstlab ∧ st'.canonlab = st.canonlab ∧ st'.maxlevel = st.maxlevel)

/-- **The congruence** (WP4 to prove): from a reachable node call, a state
agreeing on the held parts runs to the same exit and to a state agreeing
on the held parts after, which are `DefinedRet`'s. -/
def NodeCongr : Prop :=
  ∀ (first : Bool) (ctx : Ctx n) (level numcells fuel : Nat) (d : Defined) (st st' : Search n),
    SearchInv first ctx level numcells fuel st → DefinedInv first ctx level d st → Agree d st st' →
    ∃ d' : Defined, DefinedRet ctx level d' (node first ctx (n + 2) 100 fuel level numcells st).2 ∧
      (node first ctx (n + 2) 100 fuel level numcells st').1 =
        (node first ctx (n + 2) 100 fuel level numcells st).1 ∧
      Agree d' (node first ctx (n + 2) 100 fuel level numcells st).2
        (node first ctx (n + 2) 100 fuel level numcells st').2

/-- **The reads `othernode0` makes before `processnode`** (nauty.c:771-801;
WP4 to prove), at held indices, and 787's write extends the prefix. -/
def ReadsCovered : Prop :=
  ∀ (ctx : Ctx n) (level numcells fuel : Nat) (d : Defined) (st : Search n),
    SearchInv false ctx level numcells fuel st → DefinedInv false ctx level d st →
    let r := visit ctx level numcells st
    let s := compareCodes level r.2.1 r.2.2
    (r.2.2.eqlevFirst = level - 1 → level < d.firstcode) ∧
    (r.2.2.eqlevCanon = Int.ofNat level - 1 → level < d.canoncode) ∧
    (0 < s.compCanon → level ≤ d.canoncode) ∧
    (s.compCanon < 0 → s.eqlevFirst = level → level < d.firsttc)

theorem forIn_range_list {β : Type} (n : Nat) (init : β) (f : Nat → β → Id (ForInStep β)) :
    (forIn [0:n] init f : Id β) = forIn (List.range n) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrange : List.range' [0:n].start [0:n].size [0:n].step = List.range n := by
    simp [List.range_eq_range']
  rw [hrange]

theorem forIn_copy {src : Array Nat} :
    ∀ (l : List Nat) (dst : Array Nat),
      (forIn l dst (fun i r => pure (ForInStep.yield (r.set! i (src[i]!)))) : Id (Array Nat)) =
        l.foldl (fun r i => r.set! i (src[i]!)) dst
  | [], _ => rfl
  | i :: l, dst => by
    rw [List.forIn_cons, List.foldl_cons]
    exact forIn_copy l _

theorem foldl_copy_size {src : Array Nat} :
    ∀ (l : List Nat) (dst : Array Nat), (l.foldl (fun r i => r.set! i (src[i]!)) dst).size = dst.size
  | [], _ => rfl
  | i :: l, dst => by rw [List.foldl_cons, foldl_copy_size l]; simp

theorem firstterminal_canoncode (level : Nat) (st : Search n) :
    (firstterminal level st).canoncode =
      ((List.range (level + 1)).foldl
        (fun r i => r.set! i ((st.firstcode.set! (level + 1) codeSentinel)[i]!))
        st.canoncode).set! (level + 1) codeSentinel := by
  rw [firstterminal]
  simp only [Id.run_bind, Id.run_pure]
  rw [forIn_range_list, forIn_copy]
  rfl

/-- **The first leaf's return** (nauty.c:633-646, 867-888): what
`firstterminal` writes, `Defined.leafAt level`, holds HexGraphIso's settled
comparison on the incoming path (the leaf case of `firstPath_codes`). -/
theorem firstterminal_ret {k : Nat} {G : Colored n k} {ctx : Ctx n} {level numcells : Nat}
    {d : Defined} {st : Search n} (hin : FirstPre G ctx level numcells st)
    (hcanon : st.canoncode.size = n + 2) (hd : DefinedInv true ctx level d st) :
    DefinedRet ctx level (Defined.leafAt level)
      (firstterminal level (Generic.prepareFirst ctx 100 level numcells st).2.2.2.2) := by
  simp only [DefinedInv, ↓reduceIte] at hd
  obtain ⟨-, -, -, cs, hlen, hstore, hlt⟩ := hd
  let codes := cs ++ [(st.refined ctx level numcells).longcode]
  have hlength : codes.length = level := by
    simp only [codes, List.length_append, List.length_singleton]; omega
  have hbound : codes.length ≤ n := by
    have := hin.partition.bc
    have := bcount_le st.ptn level n
    omega
  have hnonempty : codes ≠ [] := by simp [codes]
  have hstored := hin.code_prefix (tcLevel := 100) hlen hstore
  have hvalues : ∀ i, 1 ≤ i → i ≤ codes.length →
      (Generic.prepareFirst ctx 100 level numcells st).2.2.2.2.firstcode[i]! = codes[i - 1]! := by
    intro i hi hb
    have hs := hstored (i - 1) (by change i - 1 < codes.length; omega)
    simpa only [show 1 + (i - 1) = i by omega] using hs
  have hcsize : (Generic.prepareFirst ctx 100 level numcells st).2.2.2.2.canoncode.size = n + 2 := by
    rw [prepareFirst_canoncode, hcanon]
  have hfsize := (prepareFirst_stores ctx 100 level numcells st).1.trans hin.codes
  have hcodeslt : ∀ c ∈ codes, c < codeSentinel := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hlt c hc
    · have he := List.mem_singleton.mp hc
      subst c
      exact refine_longcode_lt ctx level st.lab st.ptn st.active numcells
  have hm := comparison_firstterminal (ctx := ctx) hnonempty hcsize hfsize hbound hvalues hcodeslt
  have hr := hm.returned (by change (0 : Int) ≤ 0; omega)
  refine ⟨rfl, rfl, by simp only [Defined.leafAt]; omega, cs, codes, codes, hlen, ?_, ?_, ?_⟩
  · simpa only [hlength] using hr.prefix (show cs <+: codes from ⟨[_], rfl⟩)
  · simp only [Defined.leafAt, hlength]
  · simp only [Defined.leafAt, hlength]; omega

/-- `compareCodes` turns the comparison positive only at a comparison
(`eqlev_canon == level - 1`, nauty.c:775) or keeps an already positive one. -/
theorem compareCodes_pos (level code : Nat) (st : Search n) :
    0 < (compareCodes level code st).compCanon →
      st.eqlevCanon = Int.ofNat level - 1 ∨ 0 < st.compCanon := by
  unfold compareCodes
  simp only [Id.run]
  intro h
  by_cases he : st.eqlevCanon = Int.ofNat level - 1
  · exact Or.inl he
  · right
    revert h
    split <;> split <;> simp_all <;> split <;> simp_all
    all_goals intro h; exact h

/-- `ReadsCovered`'s content, from `DefinedInv` alone. -/
theorem reads_of {ctx : Ctx n} {level numcells : Nat} {d : Defined} {st : Search n}
    (hd : DefinedInv false ctx level d st) :
    let r := visit ctx level numcells st
    let s := compareCodes level r.2.1 r.2.2
    (r.2.2.eqlevFirst = level - 1 → level < d.firstcode) ∧
    (r.2.2.eqlevCanon = Int.ofNat level - 1 → level < d.canoncode) ∧
    (0 < s.compCanon → level ≤ d.canoncode) ∧
    (s.compCanon < 0 → s.eqlevFirst = level → level < d.firsttc) := by
  intro r s
  simp only [DefinedInv, Bool.false_eq_true, ↓reduceIte] at hd
  obtain ⟨-, htc, -, cs, bs, fs, hlen, hc, hfc, hbc, hwin⟩ := hd
  have hcv := hc.visit level numcells
  have hcode : r.2.1 < codeSentinel := refine_longcode_lt ctx level st.lab st.ptn st.active numcells
  have hfs : (visit ctx level numcells st).2.2.eqlevFirst ≤ fs.length := hcv.first.elev_fs
  have hcanon : r.2.2.eqlevCanon = Int.ofNat level - 1 → level < d.canoncode := by
    intro he
    rcases hcv.canonical.tri with ⟨-, hel, hle, -⟩ | ⟨j, hj1, hj, -, hej, -⟩
    · omega
    · rw [hej] at he; simp only [Int.ofNat_eq_natCast] at he; omega
  refine ⟨fun he => by
    have he' : (visit ctx level numcells st).2.2.eqlevFirst = level - 1 := he
    omega, hcanon, fun hp => ?_, fun _ he => ?_⟩
  · rcases compareCodes_pos level r.2.1 r.2.2 hp with he | he
    · exact Nat.le_of_lt (hcanon he)
    · exact hwin he
  · have hf : (compareCodes level r.2.1 r.2.2).eqlevFirst ≤ fs.length := by
      have h0 := (hcv.first.compare hcode).elev_fs
      rw [hlen] at h0
      exact h0
    have he' : (compareCodes level r.2.1 r.2.2).eqlevFirst = level := he
    omega

/-- **`ReadsCovered` holds.** -/
theorem readsCovered : ReadsCovered (n := n) :=
  fun _ _ _ _ _ _ _ hd => reads_of hd

/-! ## Index 0 of the codes

`firstterminal`'s copy `canoncode[i] = firstcode[i]` for `i ≤ level`
(nauty.c:884) reads the never-written `firstcode[0]`: an unspecified value.
Nothing downstream depends on it. `NautyState` holds the codes from index 1
(`CellsFrom` is blind to index 0, `cellsFrom_set_zero`), `DefinedInv` reads
them only at `d.firstcode - 1` and `canonlevel + 1`, both at least 1, and
every Hex read (`compareCodes` at nauty.c:771-787, `install` at 1023) is at
a node's `level ≥ 1` (`NodePre.positive`) or above. -/

/-- `CellsFrom` says nothing about index 0: any value there gives the same
predicate. -/
theorem cellsFrom_set_zero {m : VerifiedCC.C.Mem} {b : VerifiedCC.C.BlockId} {w room hi : Nat}
    {a : Array Int} (v : Int) :
    CellsFrom m b w room hi (a.set! 0 v) ↔ CellsFrom m b w room hi a := by
  unfold CellsFrom
  have hsz : (a.set! 0 v).size = a.size := by simp
  have hget : ∀ i, 1 ≤ i → (a.set! 0 v)[i]! = a[i]! := by
    intro i hi
    exact Array.getElem!_set!_ne _ _ _ _ (by omega)
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, hsz ▸ h2, h3, fun i hi hlt => hget i hi ▸ h4 i hi hlt⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, hsz ▸ h2, h3, fun i hi hlt => (hget i hi).symm ▸ h4 i hi hlt⟩

end LvccNautyProofs.Search

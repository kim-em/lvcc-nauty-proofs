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

/-- **`st'` agrees with `st` on what `d` holds**: every other field is
equal, and the unwritten arrays agree on their held entries. -/
def Agree (d : Defined) (st st' : Search n) : Prop :=
  { st' with
      firstcode := st.firstcode
      canoncode := st.canoncode
      firsttc := st.firsttc
      firstlab := st.firstlab
      canonlab := st.canonlab
      canong := st.canong
      maxlevel := st.maxlevel } = st ∧
  st'.firstcode.size = st.firstcode.size ∧ st'.canoncode.size = st.canoncode.size ∧
  st'.firsttc.size = st.firsttc.size ∧ st'.canong.size = st.canong.size ∧
  (∀ i, 1 ≤ i → i < d.firstcode → st'.firstcode[i]! = st.firstcode[i]!) ∧
  (∀ i, 1 ≤ i → i < d.canoncode → st'.canoncode[i]! = st.canoncode[i]!) ∧
  (∀ i, 1 ≤ i → i < d.firsttc → st'.firsttc[i]! = st.firsttc[i]!) ∧
  (∀ i, i < st.samerows → st'.canong[i]! = st.canong[i]!) ∧
  (d.leaf = true → st'.firstlab = st.firstlab ∧ st'.canonlab = st.canonlab ∧ st'.maxlevel = st.maxlevel)

/-- **The congruence** (WP4 to prove): from a reachable node call, a state
agreeing on the held parts runs to the same exit and to a state agreeing
on the held parts after, which are again `DefinedInv`'s. -/
def NodeCongr : Prop :=
  ∀ (first : Bool) (ctx : Ctx n) (level numcells fuel : Nat) (d : Defined) (st st' : Search n),
    SearchInv first ctx level numcells fuel st → DefinedInv first level d st → Agree d st st' →
    ∃ d' : Defined, DefinedInv false level d' (node first ctx (n + 2) 100 fuel level numcells st).2 ∧
      (node first ctx (n + 2) 100 fuel level numcells st').1 =
        (node first ctx (n + 2) 100 fuel level numcells st).1 ∧
      Agree d' (node first ctx (n + 2) 100 fuel level numcells st).2
        (node first ctx (n + 2) 100 fuel level numcells st').2

/-- **The reads `othernode0` makes before `processnode`** (nauty.c:771-801;
WP4 to prove), at held indices, and 787's write extends the prefix. -/
def ReadsCovered : Prop :=
  ∀ (ctx : Ctx n) (level numcells fuel : Nat) (d : Defined) (st : Search n),
    SearchInv false ctx level numcells fuel st → DefinedInv false level d st →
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

/-- **The first leaf establishes `DefinedInv`** (nauty.c:867-888): what
`firstterminal` writes, `Defined.leafAt level`, holds what it installed. -/
theorem firstterminal_defined {level : Nat} {st : Search n} (hl : level ≤ n)
    (hf : st.firstcode.size = n + 2) (hc : st.canoncode.size = n + 2) :
    DefinedInv false level (Defined.leafAt level) (firstterminal level st) := by
  have hfc : (firstterminal level st).firstcode = st.firstcode.set! (level + 1) codeSentinel := by
    rw [firstterminal]; simp only [Id.run_bind, Id.run_pure]
  have hcan : (firstterminal level st).canoncode[level + 1]! = codeSentinel := by
    rw [firstterminal_canoncode]
    apply Array.getElem!_set!_self
    rw [foldl_copy_size]; omega
  have hev : (firstterminal level st).eqlevFirst = level := by
    rw [firstterminal]; simp only [Id.run_bind, Id.run_pure]
  have hec : (firstterminal level st).eqlevCanon = Int.ofNat level := by
    rw [firstterminal]; simp only [Id.run_bind, Id.run_pure]
  have hcl : (firstterminal level st).canonlevel = level := by
    rw [firstterminal]; simp only [Id.run_bind, Id.run_pure]
  have hcc : (firstterminal level st).compCanon = 0 := by
    rw [firstterminal]; simp only [Id.run_bind, Id.run_pure]
  simp only [DefinedInv, Bool.false_eq_true, ↓reduceIte, Defined.leafAt]
  refine ⟨trivial, trivial, by omega, by omega, ?_, by omega, ?_, by omega, ?_, ?_⟩
  · rw [hfc, show level + 2 - 1 = level + 1 by omega]
    exact Array.getElem!_set!_self _ _ _ (by omega)
  · rw [hec, hcl]; simp
  · intro _; rw [hcl]; exact hcan
  · intro h; rw [hcc] at h; exact absurd h (by decide)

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

/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Search.Loops

/-!
# `recover` (nauty.c:1068-1086) as HexGraphIso's `recover`

```c
for (i = 0; i < n; ++i)
    if (ptn[i] > level) ptn[i] = NAUTY_INFINITY;
if (level < noncheaplevel) noncheaplevel = level + 1;
if (level < eqlev_first) eqlev_first = level;
if (getcanon)
{
    if (level < gca_canon) gca_canon = level;
    if (level <= eqlev_canon) { eqlev_canon = level; comp_canon = 0; }
}
```

The C computation, on `ptn`'s cells and the five `int` statics, is
`cRecoverPtn` and `cRecoverLevels` (`getcanon` is 1). On the represented
state it is Hex's `recover`: `recoverPtn` reopens the same entries (a Hex
entry at or above `inf` is `NAUTY_INFINITY` in C both before and after,
whatever `level` is), and `recoverLevels` makes the same four clamps.
-/

namespace LvccNautyProofs.Search

open Hex.GraphIso.Nauty

variable {n : Nat}

/-- nauty.c:1072-1074 on `ptn`'s cells. -/
def cRecoverPtn (level : Int) (cs : List Int) : List Int :=
  cs.map fun c => if c > level then nautyInfinity else c

/-- The five `int` statics `recover` reads and writes. -/
structure Levels where
  noncheaplevel : Int
  eqlevFirst : Int
  gcaCanon : Int
  eqlevCanon : Int
  compCanon : Int
deriving DecidableEq

/-- nauty.c:1075-1085 (`getcanon` 1). -/
def cRecoverLevels (level : Int) (s : Levels) : Levels :=
  let s := if level < s.noncheaplevel then { s with noncheaplevel := level + 1 } else s
  let s := if level < s.eqlevFirst then { s with eqlevFirst := level } else s
  let s := if level < s.gcaCanon then { s with gcaCanon := level } else s
  if level ≤ s.eqlevCanon then { s with eqlevCanon := level, compCanon := 0 } else s

/-- The statics' values in a Hex state. -/
def levelsOf {κ : Type} (st : SearchState n κ) : Levels :=
  ⟨st.noncheaplevel, st.eqlevFirst, st.gcaCanon, st.eqlevCanon, st.compCanon⟩

/-- Hex's `recoverPtn` on a `ptn` of size `n` is a `map`. -/
theorem recoverPtn_ptn {κ : Type} (inf level : Nat) (st : SearchState n κ) (h : st.ptn.size = n) :
    (recoverPtn inf level st).ptn = st.ptn.map (fun v => if decide (v > level) then inf else v) := by
  unfold recoverPtn
  simp only [Id.run_bind, Id.run_pure]
  rw [forIn_range_eq]
  have hbody : (fun (i : Nat) (r : Array Nat) =>
      (if r[i]! > level then pure (ForInStep.yield (r.set! i inf)) else pure (ForInStep.yield r) :
        Id (ForInStep (Array Nat)))) =
      fun i r => pure (ForInStep.yield (condSet (fun v => decide (v > level)) inf r i)) := by
    funext i r; unfold condSet; split <;> rename_i hh <;> simp [hh]
  rw [hbody, forIn_yield_eq_foldl]
  have := foldl_condSet_eq_map (fun v => decide (v > level)) inf st.ptn
  rw [h] at this
  exact this

/-- `recoverPtn` changes only `ptn`. -/
theorem recoverPtn_eq {κ : Type} (inf level : Nat) (st : SearchState n κ) :
    recoverPtn inf level st = { st with ptn := (recoverPtn inf level st).ptn } := by
  unfold recoverPtn; simp only [Id.run_bind, Id.run_pure]

/-- **`ptn`**: the C loop's cells represent Hex's reopened `ptn`. -/
theorem cRecoverPtn_rep {inf : Nat} {cs : List Int} {a : Array Nat} (h : PtnArr inf cs a) (level : Nat) :
    PtnArr inf (cRecoverPtn level cs) (a.map fun v => if decide (v > level) then inf else v) := by
  refine ⟨by simp [cRecoverPtn, h.1], fun i hi => ?_⟩
  have hi' : i < a.size := by simpa using hi
  have hc := h.2 i hi'
  simp only [cRecoverPtn, List.getElem?_map, hc, Option.map_some, Array.getElem_map]
  congr 1
  by_cases hinf : inf ≤ a[i]
  · -- C holds `NAUTY_INFINITY` before and after.
    by_cases hv : a[i] > level <;> simp [hinf, hv, nautyInfinity]
  · by_cases hv : a[i] > level
    · simp [hinf, hv]
    · simp [hinf, hv]

/-- Hex's `recoverLevels` on the statics' values. -/
theorem recoverLevels_levels {κ : Type} (level : Nat) (st : SearchState n κ) :
    levelsOf (recoverLevels level st) = cRecoverLevels level (levelsOf st) := by
  unfold recoverLevels cRecoverLevels levelsOf
  by_cases h1 : level < st.noncheaplevel <;> by_cases h2 : level < st.eqlevFirst <;>
    by_cases h3 : level < st.gcaCanon <;> by_cases h4 : (level : Int) ≤ st.eqlevCanon <;>
    simp [h1, h2, h3, h4] <;> omega

/-- `recoverLevels` changes only the five statics. -/
theorem recoverLevels_eq {κ : Type} (level : Nat) (st : SearchState n κ) :
    recoverLevels level st =
      { st with noncheaplevel := (recoverLevels level st).noncheaplevel,
                eqlevFirst := (recoverLevels level st).eqlevFirst,
                gcaCanon := (recoverLevels level st).gcaCanon,
                eqlevCanon := (recoverLevels level st).eqlevCanon,
                compCanon := (recoverLevels level st).compCanon } := by
  unfold recoverLevels
  by_cases h1 : level < st.noncheaplevel <;> by_cases h2 : level < st.eqlevFirst <;>
    by_cases h3 : level < st.gcaCanon <;> by_cases h4 : (level : Int) ≤ st.eqlevCanon <;>
    simp [h1, h2, h3, h4]

theorem recoverLevels_ptn {κ : Type} (level : Nat) (st : SearchState n κ) :
    (recoverLevels level st).ptn = st.ptn := by
  rw [recoverLevels_eq]

/-- **`recover`, the C computation on the represented state**: the C loop's
`ptn` cells represent Hex's `ptn`, the C clamps give Hex's five statics, and
nothing else changes (`recover_frame`). No premise on `level` is needed. -/
theorem recover_model {κ : Type} (inf level : Nat) (st : SearchState n κ) (hsz : st.ptn.size = n)
    {cs : List Int} (h : PtnArr inf cs st.ptn) :
    PtnArr inf (cRecoverPtn level cs) (Hex.GraphIso.Nauty.recover inf level st).ptn ∧
      levelsOf (Hex.GraphIso.Nauty.recover inf level st) = cRecoverLevels level (levelsOf st) := by
  unfold Hex.GraphIso.Nauty.recover
  refine ⟨?_, ?_⟩
  · rw [recoverLevels_ptn, recoverPtn_ptn inf level st hsz]
    exact cRecoverPtn_rep h level
  · rw [recoverLevels_levels, recoverPtn_eq]
    rfl

/-- `recover` changes only `ptn` and the five statics. -/
theorem recover_frame {κ : Type} (inf level : Nat) (st : SearchState n κ) :
    Hex.GraphIso.Nauty.recover inf level st =
      { st with ptn := (Hex.GraphIso.Nauty.recover inf level st).ptn,
                noncheaplevel := (Hex.GraphIso.Nauty.recover inf level st).noncheaplevel,
                eqlevFirst := (Hex.GraphIso.Nauty.recover inf level st).eqlevFirst,
                gcaCanon := (Hex.GraphIso.Nauty.recover inf level st).gcaCanon,
                eqlevCanon := (Hex.GraphIso.Nauty.recover inf level st).eqlevCanon,
                compCanon := (Hex.GraphIso.Nauty.recover inf level st).compCanon } := by
  unfold Hex.GraphIso.Nauty.recover
  rw [recoverLevels_eq, recoverPtn_eq]

/-! ## The C loop, one cell at a time -/

/-- One pass of nauty.c:1073 at `i`. -/
def cRecStep (level : Int) (cs : List Int) (i : Nat) : List Int :=
  if cs[i]! > level then cs.set i nautyInfinity else cs

/-- **The loop's invariant**: after `i` passes, the first `i` cells are
reopened and the rest are as at entry. -/
def cRecPrefix (level : Int) (i : Nat) (cs : List Int) : List Int :=
  (cs.take i).map (fun c => if c > level then nautyInfinity else c) ++ cs.drop i

theorem cRecPrefix_zero (level : Int) (cs : List Int) : cRecPrefix level 0 cs = cs := by
  simp [cRecPrefix]

theorem cRecPrefix_length (level : Int) (i : Nat) (cs : List Int) :
    (cRecPrefix level i cs).length = cs.length := by
  simp only [cRecPrefix, List.length_append, List.length_map, List.length_take, List.length_drop]; omega

theorem cRecPrefix_full (level : Int) {i : Nat} {cs : List Int} (h : cs.length ≤ i) :
    cRecPrefix level i cs = cRecoverPtn level cs := by
  simp [cRecPrefix, cRecoverPtn, List.take_of_length_le h, List.drop_of_length_le h]

/-- The cell a pass reads is still the entry's. -/
theorem cRecPrefix_split (level : Int) {i : Nat} {cs : List Int} (hi : i < cs.length) :
    cRecPrefix level i cs = (cs.take i).map (fun c => if c > level then nautyInfinity else c) ++
      cs[i] :: cs.drop (i + 1) := by
  unfold cRecPrefix; rw [List.drop_eq_getElem_cons hi]

theorem cRecPrefix_get (level : Int) {i : Nat} {cs : List Int} (hi : i < cs.length) :
    (cRecPrefix level i cs)[i]! = cs[i]! := by
  rw [cRecPrefix_split level hi]
  have hl : ((cs.take i).map (fun c => if c > level then nautyInfinity else c)).length = i := by
    simp; omega
  rw [getElem!_def, getElem!_def, List.getElem?_append_right (by omega), hl, Nat.sub_self]
  simp [hi]

theorem cRecPrefix_succ (level : Int) {i : Nat} {cs : List Int} (hi : i < cs.length) :
    cRecPrefix level (i + 1) cs = cRecStep level (cRecPrefix level i cs) i := by
  unfold cRecStep
  rw [cRecPrefix_get level hi]
  have hl : ((cs.take i).map (fun c => if c > level then nautyInfinity else c)).length = i := by
    simp; omega
  have hcs : cs[i]! = cs[i] := by simp [hi]
  rw [hcs, cRecPrefix_split level hi]
  unfold cRecPrefix
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.append_assoc]
  split <;> rename_i hc
  · rw [List.set_append_right _ _ (by omega), hl, Nat.sub_self]
    simp only [List.map_cons, List.map_nil, List.set_cons_zero, hc, ite_true, List.cons_append, List.nil_append]
  · simp only [List.map_cons, List.map_nil, hc, ite_false, List.cons_append, List.nil_append]

end LvccNautyProofs.Search

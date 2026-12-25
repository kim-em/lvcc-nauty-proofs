/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Words

/-!
# Where the search starts: the partition and the automorphism store

- The one-colour graph's initial partition, as HexGraphIso's search starts
  from it, is `lab = 0, …, n-1` with one cell ending at `n - 1`. That is what
  nauty sets up with `defaultptn` (nauty.c: `lab[i] = i`, `ptn[i] =
  NAUTY_INFINITY` for `i < n - 1`, `ptn[n-1] = 0`), which canonio's
  `DEFAULTOPTIONS_GRAPH` selects.
- The automorphism store. `densenauty` (naugraph.c:673-675) passes nauty a
  workspace of `2*500*m` setwords. nauty (nauty.c:481-488) keeps its pairs of
  `m`-word sets up to `worktop = workspace + (worksize - worksize % (2*m))`,
  so it holds `500` pairs, the capacity HexGraphIso's search state pins
  (`SearchState.wsCap`, default `500`).
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

theorem colorClass_singleColor {n : Nat} (G : Hex.Graph n) (h : 0 < n) :
    colorClass (G.singleColor h) 0 = List.range n := by
  unfold colorClass
  rw [List.filter_eq_self]
  intro v hv
  have hv : v < n := List.mem_range.mp hv
  simp only [hv, Nat.lt_one_iff, and_self, ↓reduceDIte, beq_iff_eq]
  exact Fin.ext (Nat.lt_one_iff.mp (Fin.isLt _))

/-- The one-colour graph's initial partition is nauty's default one. -/
theorem initialPartition_singleColor {n : Nat} (G : Hex.Graph n) (h : 0 < n) :
    initialPartition (G.singleColor h) = ((List.range n).toArray, [n - 1]) := by
  unfold initialPartition
  simp only [List.range_one, List.map_cons, List.map_nil, colorClass_singleColor,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_cons, List.foldl_nil]
  have hn : n ≠ 0 := by omega
  simp [hn]

/-- The number of automorphism pairs nauty's workspace holds: the pairs of
`m`-word sets below `worktop` (nauty.c:481-488; a workspace below `2*m` words
is replaced by nauty's own of one pair). -/
def storePairs (worksize m : Nat) : Nat :=
  if 2 * m ≤ worksize then (worksize - worksize % (2 * m)) / (2 * m) else 1

/-- `densenauty`'s workspace of `2*500*m` setwords. -/
def densenautyWorksize (m : Nat) : Nat := 2 * 500 * m

/-- **The store.** With `densenauty`'s workspace, nauty's store holds exactly
HexGraphIso's pinned capacity of pairs, for every `m ≥ 1`. -/
theorem storePairs_densenauty {m : Nat} (hm : 0 < m) {n : Nat} (st : Search n)
    (hst : st.wsCap = 500) : storePairs (densenautyWorksize m) m = st.wsCap := by
  have hle : 2 * m ≤ 2 * 500 * m := by omega
  rw [hst, storePairs, densenautyWorksize]
  simp only [hle, ↓reduceIte]
  have : 2 * 500 * m % (2 * m) = 0 := by
    rw [show 2 * 500 * m = 2 * m * 500 by omega]
    exact Nat.mul_mod_right _ _
  rw [this, Nat.sub_zero, show 2 * 500 * m = 2 * m * 500 by omega,
    Nat.mul_div_cancel_left _ (by omega)]

/-- And `worktop` is the end of the workspace: nauty wraps at exactly the
workspace's last pair. -/
theorem worktop_densenauty (m : Nat) :
    densenautyWorksize m - densenautyWorksize m % (2 * m) = densenautyWorksize m := by
  unfold densenautyWorksize
  rw [show 2 * 500 * m = 2 * m * 500 by omega, Nat.mul_mod_right, Nat.sub_zero]

/-- The search state HexGraphIso starts from has that capacity. -/
theorem initial_wsCap (n : Nat) (lab0 : Array Nat) (ends : List Nat) :
    (initial n lab0 ends).wsCap = 500 := rfl

end LvccNautyProofs

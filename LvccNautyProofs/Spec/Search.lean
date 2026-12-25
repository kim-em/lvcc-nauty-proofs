/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.State
import HexGraphIso.Nauty.Policy.CallState
import HexGraphIso.Nauty.Policy.First.Entry
import HexGraphIso.Nauty.Invariant.OrbitComplete
import HexGraphIso.Nauty.Spec.CellPerm

/-!
# The search invariant (WP0 v5, frozen; drafted by WP4)

`SearchInv` is HexGraphIso's reachable-state invariant at a node call, with
the generator bound; `offMid` is the state `processnode` is called in.
-/

namespace LvccNautyProofs.Spec

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  Hex.GraphIso Hex.GraphIso.Nauty TrackerTheorems.NautyCanonIO

/-- The state `processnode` is called in (nauty.c:815): an off-path node's
entry state after `visit` (754-760), `compareCodes` (771-788) and
`chooseTarget false` (789-807), with the refined cell count. -/
def offMid {n : Nat} (ctx : Ctx n) (level numcells : Nat) (st : Search n) : Nat × Search n :=
  let (nc, code, s) := visit ctx level numcells st
  (nc, (chooseTarget false ctx 100 level nc (compareCodes level code s)).2.2.2)

/-- Simple bounds every reachable node call keeps (WP4 proves preservation):
`newlevel ≥ 0` at nauty.c:1051-1052, `maketargetcell`'s hint, and the sizes
the C indexes at `level`, `level + 1` and `tv`. -/
def SearchBounds {n : Nat} (first : Bool) (st : Search n) : Prop :=
  1 ≤ st.noncheaplevel ∧ (first = false → 1 ≤ st.allsamelevel) ∧ st.orbits.size = n ∧
  st.firstcode.size = n + 2 ∧ st.canoncode.size = n + 2 ∧ st.firsttc.size = n + 2 ∧
  ∀ i, i < n + 2 → -1 ≤ st.firsttc[i]! ∧ st.firsttc[i]! < n

/-- The orbits are a flat forest and `numorbits` counts its roots (v6e, WP4:
every generator admitted lowers the count). -/
def OrbitCount {n : Nat} (st : Search n) : Prop :=
  Orbit.Flat st.orbits n ∧ st.numorbits = (List.range n).countP (fun i => st.orbits[i]! == i)

/-- Off the first path, the coset being explored (v6e, WP4): `stabvertex`
(first path's vertex) below `cosetindex`, which is still an orbit root, both at
the singleton cell at position `p` of level `gcaFirst + 1`. -/
def CosetOk {n : Nat} (st : Search n) : Prop :=
  st.stabvertex < st.cosetindex ∧ st.cosetindex < n ∧ st.orbits[st.cosetindex]! = st.cosetindex ∧
  ∃ p, p < n ∧ st.firstlab[p]! = st.stabvertex ∧ st.lab[p]! = st.cosetindex ∧
    IsCell st.ptn (st.gcaFirst + 1) p 1

/-- **The search invariant at a node call**, for `firstpathnode0`
(`first`) or `othernode0`, at fuel `fuel`:

- `0 < n`, and `n + 1 ≤ level + fuel`. This is the fuel bound of
  `firstPath_exists` and of `CodeCalls`. `runState` starts at level 1 with
  fuel `n + 2`, and each child gets `level + 1` and `fuel - 1`.
- `ctx` is a coloured graph's rows. Its `Colored` structure supplies the
  symmetry and looplessness the Hex lemmas need.
- On the first path: `FirstPre`, with identity orbits. No automorphism is
  known before the first leaf, and `firstPath_exists` needs this.
  Established by `initial_firstPre` at the root and by `FirstPre.child` at
  each first child.
- Off the path: `NodePre` at `tcLevel` 100. Established by `SweepPre.child`
  (Policy/Prepared) at each sweep's child. `firstChild_ready`
  (Policy/First/Return) gives the first path's later siblings their
  `SweepPre`, and `NodePre.prepare` gives the off-path sweep's.
- `numgenerators + numorbits ≤ n`. Every generator merges two orbits, so
  `++stats->numgenerators` (nauty.c:989, 1008) never overflows. This is a
  WP4 theorem; HexGraphIso has no counterpart.

Where C and Hex differ off reachable states, which conjunct gives the fact.
The `from` column is the expected source. Phase 1 confirms each entry, and
any that is not derivable comes back as a request for one more conjunct.

| C (nauty.c) | fact | from |
|---|---|---|
| 816 `if (rtnlevel < level)` after a leaf | leaf exit target `< level` | `NodePre.ancestor`, `canonAncestor`, `leafExit_floor` |
| 1051-1052 `newlevel` | `0 ≤ newlevel` (Hex's `toNat`) | after the first leaf `eqlevCanon ≥ 1` (install, recover at `level ≥ 1`), so `save ≥ 1` |
| 935, 961 `workperm[firstlab[i]]` | `IsPerm n firstlab`, `canonlab` | `RunInv.first`, `canonical` |
| 594, 616, 787, 873-884 code and target arrays | sizes `n + 2`, `level + 1 < n + 2` | `FirstPre.codes`, `targets`; `SearchOk` |
| 655, 830 children at `level + 1 ≤ n` | `numcells ≥ level`, `numcells < n` | `SearchOk.bc` |
| 798 hint `firsttc[level]` | in `[-1, n)` | `Recorded` (`SweepPre.recorded`), `History` |
| callee premises (IsPerm, PtnClosed, orbit forest, breakout's `j`, nonsingleton) | | `SearchOk`, `OrbitsOk`, `Generic.Target` |
| 989, 1008 `++numgenerators` | `< 2^31 - 1` | the last conjunct, `n ≤ nMax` |
-/
def SearchInv {n : Nat} (first : Bool) (ctx : Ctx n) (level numcells fuel : Nat) (st : Search n) : Prop :=
  0 < n ∧ n + 1 ≤ level + fuel ∧
  (∃ (k : Nat) (G : Colored n k), ctx = { g := rowsOf G } ∧
    if first then FirstPre G ctx level numcells st ∧ ∀ v, v < n → st.orbits[v]! = v
    else NodePre G ctx 100 level numcells st) ∧
  st.numgenerators + st.numorbits ≤ n ∧ SearchBounds first st ∧ OrbitCount st ∧
  (first = false → CosetOk st)

end LvccNautyProofs.Spec

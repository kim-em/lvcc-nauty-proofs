/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.State
import HexGraphIso.Nauty.Policy.CallState
import HexGraphIso.Nauty.Policy.First.Entry
import HexGraphIso.Nauty.Invariant.OrbitComplete
import HexGraphIso.Nauty.Spec.CellPerm
import HexGraphIso.Nauty.Policy.ReturnCodes
import HexGraphIso.Nauty.Policy.First.Compare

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

/-- **What the search has written, at a node call** (v7 draft; WP4 proves
preservation). `d` is the heap's ghost `H.dfn` (`Defined`).

- On the first path at `level`: no leaf yet, and the codes and `firsttc`
  are written on `[1, level)` (nauty.c:594, 616 at each ancestor), holding
  the path's codes `cs` (HexGraphIso's `StoredCodes`, as `firstPath_codes`
  takes them).
- Off the path: the first leaf is installed, and HexGraphIso's comparison
  machines hold (`Comparison ctx cs bs fs`: `cs` the path's codes, `bs` the
  incumbent's, `fs` the first leaf's). `firstcode`, `firsttc` are written on
  `[1, fs.length + 2)` (873-874: the sentinel at `fs.length + 1`);
  `canoncode` on `[1, d.canoncode)`, which covers the incumbent and its
  sentinel (884-885, 1023) and, while `compCanon > 0`, 787's window up to
  the parent.

The reads this covers (`ReadsCovered`, Model/Search/Defined), with the
fact that bounds each index:

| C (nauty.c) | read | bound |
|---|---|---|
| 771 `code == firstcode[level]` when `eqlev_first == level - 1` | `level < d.firstcode` | `FirstCodeInv.elev_fs` |
| 777-779 `canoncode[level]` when `eqlev_canon == level - 1` | `level < d.canoncode` | `CodeCmpInv.tri`: only at full agreement, `cs.length ≤ bs.length` |
| 787 `canoncode[level] = code` | `level ≤ d.canoncode` (prefix stays contiguous) | the window clause, or 777's bound |
| 798-801 `firsttc[level]` (`comp_canon < 0`, so `eqlev_first == level`) | `level < d.firsttc` | `elev_fs` after the comparison |
| 884 `canoncode[i] = firstcode[i]`, `i ≤ level` | `[1, level + 1)`; index 0 is picked | first path, after 594 |
| 936, 962, 1020 `firstlab`, `canonlab`; 975 `maxlevel` | written | `d.leaf` |
| 1023 `canoncode[level+1]` | `level + 1 ≤ d.canoncode` | 787's window, or `tri` at full agreement |
-/
def DefinedInv {n : Nat} (first : Bool) (ctx : Ctx n) (level : Nat) (d : Defined) (st : Search n) : Prop :=
  if first then d.leaf = false ∧ d.firstcode = level ∧ d.firsttc = level ∧
    ∃ cs : List Nat, cs.length + 1 = level ∧ StoredCodes st.firstcode 1 cs ∧ ∀ c ∈ cs, c < codeSentinel
  else d.leaf = true ∧ d.firsttc = d.firstcode ∧ d.canoncode ≤ n + 2 ∧
    ∃ cs bs fs : List Nat, cs.length + 1 = level ∧ Comparison ctx cs bs fs st ∧
      d.firstcode = fs.length + 2 ∧ bs.length + 2 ≤ d.canoncode ∧ (0 < st.compCanon → level ≤ d.canoncode)

/-- **What the search has written, at a node call's return** to level
`level - 1` or above (v7 draft): HexGraphIso's settled receipt
(`ReturnCodes`, from `node_codes` and `firstPath_codes`) on the incoming
path `stem`, with the same held prefixes. A receiving sweep's `recover`
turns it into `DefinedInv false` for the next sibling (`ReturnCodes.recover`). -/
def DefinedRet {n : Nat} (ctx : Ctx n) (level : Nat) (d : Defined) (st : Search n) : Prop :=
  d.leaf = true ∧ d.firsttc = d.firstcode ∧ d.canoncode ≤ n + 2 ∧
    ∃ stem bs fs : List Nat, stem.length + 1 = level ∧ ReturnCodes ctx stem bs fs st ∧
      d.firstcode = fs.length + 2 ∧ bs.length + 2 ≤ d.canoncode

end LvccNautyProofs.Spec

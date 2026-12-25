/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.SetOps
import LvccNautyProofs.Model.Start
import LvccNautyProofs.Spec.Start

/-!
# `densenauty` and `nauty()` around the search, on their ghost state (WP5, phase 2)

For the C-side proofs of `densenauty` (naugraph.c:648-679) and `nauty()`
(nauty.c:251-538) in canonio's run (`DEFAULTOPTIONS_GRAPH`, `getcanon` 1,
`m = words n`, `1 ≤ n ≤ nMax`), the pure facts each straight-line step and each
loop needs, with the loops' invariants and measures.

**densenauty.**
* `options->dispatch != &dispatch_graph` is false (`CanonOpts`' pointer).
* The self-loop scan `for (i = 0, gi = g; i < n; ++i, gi += m) if (ISELEMENT(gi,i)) break;`:
  ghost `i`, row `i` at byte `8 m i` (`row_off`); `ISELEMENT` is clear on every
  row (`row_noLoop`), so the loop runs to `i = n` and `digraph` stays 0.
  Measure `n - i`.
* `DYNALLOC1(set,dnwork,dnwork_sz,2*500*m)`: `dnwork_sz` is 0, the size is
  positive and fits (`dnwork_fits`), so it allocates.
* The final `options->digraph = digraph` stores 0.

**nauty(), setup** (in source order).
1. `dispatch = *(options->dispatch)`; `refine := refine1` iff `m == 1`, iff
   `n ≤ 64` (`words_eq_one_iff`), as `DispatchAt` has it.
2. The size checks all pass (`args_ok`), and `n != 0`.
3. The nine `DYNALLOC1`s (`nautyAllocs`, in order): each size is 0 at entry
   (`StartStatics.nautySz`), each request positive and in range
   (`allocs_fit`), so each allocates. The names are `nautyDyns` reordered
   (`allocs_perm`).
4. `m > alloc_m` (`alloc_m` is 0, `m ≥ 1`): the chain walk from
   `tcnode0.next = NULL` (`StartStatics.tcnode0`) runs no round; then
   `alloc_m = m`, `tcnode0.next = NULL`, so the chain is `[]`.
5. The option copies: the values `OptionsAt` needs from `CanonOpts`
   (`tc_level` 100 as `digraph` is 0; `outfile` is `stdout`).
6. `defaultptn`: ghost `i`, `lab`/`ptn` written on `[0, i)` (`fill`):
   `lab[j] = j`, `ptn[j] = NAUTY_INFINITY`; measure `n - i`. Then
   `ptn[n-1] = 0` gives `initPtn n (n+2) [n-1]` (`ptn_init`) and `lab` gives
   `(List.range n).toArray` (`lab_init`), the one-colour partition
   (`initialPartition_singleColor`).
7. `EMPTYSET(active,m)`: ghost `j` from `m` down, words `[j, m)` zero
   (`zeroSuffix`); measure `j`. Then `ADDELEMENT(active,0)` gives
   `initActive n [n-1]` (`active_init`).
8. `orbits[i] = i` (`fill` again, `orbits_init`); the `stats` counters;
   `EMPTYSET(fixedpts,m)` (`fixedpts_init`); `noncheaplevel = 1`,
   `eqlev_canon = -1`.
9. `worksize = 2*500*m ≥ 2*m`: `workspace = ws_arg`, `worktop` its end
   (`worktop_densenauty`), `fmptr = workspace`: the empty store at capacity
   500 (`store_init`).
10. All of it is `initial n (List.range n).toArray [n-1]`'s fields
    (`initial_fields`).

**nauty(), after the search.**
* `retval` is the root's `exitLevel`, at least 0, so neither
  `NAUTY_ABORTED` (-11) nor `NAUTY_KILLED` (-12) (`retval_ok`).
* `updatecan(g, canong, canonlab, samerows, M, n)` and the copy
  `lab[i] = canonlab[i]` (ghost `i`, `fill`; `lab_copy`): `run`'s result is
  `finish`'s (`run_eq`).
* `n >= 320`: `nautil_freedyn` (`Dyns.clear 1`), `dispatch.freedyn`
  (`naugraph_freedyn`, `Dyns.clear 2` and `dnwork`), then `nauty_freedyn`:
  afterwards no scratch array is allocated (`freedyn_none`). The search
  state is dropped before the first of these (they free its blocks).
* `nauty_freedyn`: the chain walk, ghost `k`, `tcp` is `walkAt tcs k`
  (node `k` or `NULL`), `tcq = tcp->next` is `walkAt tcs (k + 1)` (what
  `ChainAt` says node `k`'s `next` holds); measure `tcs.length - k`. Then
  the nine `DYNFREE`s (`nautyFrees`, `frees_perm`), each of an allocated
  array.
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

variable {n : Nat}

/-! ## The size checks -/

/-- `NAUTY_INFINITY` as a natural. -/
theorem nautyInfinity_eq : nautyInfinity = (2000000002 : Nat) := rfl

/-- **nauty.c:290-302 pass**: `m > NAUTY_INFINITY/WORDSIZE+1` and
`n > NAUTY_INFINITY-2 || n > WORDSIZE * m` are false, and `n != 0`. -/
theorem args_ok (h1 : 1 ≤ n) (hn : n ≤ NautyCanonIO.nMax) :
    ¬ Graphs.words n > 2000000002 / 64 + 1 ∧ ¬ n > 2000000002 - 2 ∧ ¬ n > 64 * Graphs.words n ∧ n ≠ 0 := by
  unfold Graphs.words NautyCanonIO.nMax at *; omega

/-- The `int` arithmetic of the setup does not overflow: `WORDSIZE * m`,
`2 * m`, `n + 2` and `2 * 500 * m` are below `2^31`. (`n * m` is only ever
`size_t`, and pointer steps are by `m` words.) -/
theorem int_fits (hn : n ≤ NautyCanonIO.nMax) :
    64 * Graphs.words n < 2 ^ 31 ∧ 2 * Graphs.words n < 2 ^ 31 ∧ n + 2 < 2 ^ 31 ∧
      2 * 500 * Graphs.words n < 2 ^ 31 := by
  unfold Graphs.words NautyCanonIO.nMax at *; omega

/-- `dispatch.refine1 && m_arg == 1`: `m` is 1 exactly when `n ≤ 64`. -/
theorem words_eq_one_iff (h : 0 < n) : Graphs.words n = 1 ↔ n ≤ 64 := by
  unfold Graphs.words; omega

/-! ## The `DYNALLOC1`s and `DYNFREE`s -/

/-- nauty()'s `DYNALLOC1`s in source order (nauty.c:337-345): the array, its
element's bytes, the elements requested. -/
def nautyAllocs (n : Nat) : List (String × Nat × Nat) :=
  [("defltwork", 8, 2 * Graphs.words n), ("fixedpts", 8, Graphs.words n), ("active", 8, Graphs.words n),
    ("workperm", 4, n), ("firstlab", 4, n), ("canonlab", 4, n), ("firstcode", 2, n + 2),
    ("canoncode", 2, n + 2), ("firsttc", 4, n + 2)]

/-- `nauty_freedyn`'s `DYNFREE`s in source order (nauty.c:1246-1254). -/
def nautyFrees : List String :=
  ["firsttc", "canoncode", "firstcode", "workperm", "canonlab", "firstlab", "defltwork", "fixedpts", "active"]

theorem allocs_names (n : Nat) : (nautyAllocs n).map (·.1) =
    ["defltwork", "fixedpts", "active", "workperm", "firstlab", "canonlab", "firstcode", "canoncode", "firsttc"] :=
  rfl

/-- The allocations are of exactly nauty.c's `DYNALLSTAT` arrays, once each. -/
theorem allocs_perm (n : Nat) : ((nautyAllocs n).map (·.1)).Perm Spec.nautyDyns := by
  rw [allocs_names]; decide

/-- So are the frees. -/
theorem frees_perm : nautyFrees.Perm Spec.nautyDyns := by decide

/-- **Each `DYNALLOC1` allocates**: its request is positive (so above the
size 0, and `if (name_sz) FREES(name)` is skipped), and its byte count fits
`size_t` and the heap's blocks. -/
theorem allocs_fit (h1 : 1 ≤ n) (hn : n ≤ NautyCanonIO.nMax) :
    ∀ e ∈ nautyAllocs n, 0 < e.2.2 ∧ e.2.1 * e.2.2 < 2 ^ 63 := by
  have hw : Graphs.words n ≤ 2 ^ 17 := by unfold Graphs.words NautyCanonIO.nMax at *; omega
  have hw0 : 0 < Graphs.words n := words_pos
  unfold NautyCanonIO.nMax at hn
  simp only [nautyAllocs, List.mem_cons, List.not_mem_nil, or_false]
  rintro e (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only <;> omega

/-- densenauty's `DYNALLOC1(set,dnwork,dnwork_sz,2*500*m)` allocates too. -/
theorem dnwork_fits (hn : n ≤ NautyCanonIO.nMax) :
    0 < densenautyWorksize (Graphs.words n) ∧ 8 * densenautyWorksize (Graphs.words n) < 2 ^ 63 := by
  have hw0 : 0 < Graphs.words n := words_pos
  unfold densenautyWorksize Graphs.words NautyCanonIO.nMax at *; omega

/-- The room `NautyState` asks of each array is what was allocated:
`workperm` `4 n` bytes, the store `8 · 2m · 500` (the workspace's
`2*500*m` setwords). -/
theorem store_room (n : Nat) :
    8 * 2 * Graphs.words n * 500 = 8 * densenautyWorksize (Graphs.words n) := by
  unfold densenautyWorksize; omega

/-- `if (m > alloc_m)`: taken, `alloc_m` being 0 and `m ≥ 1`. -/
theorem m_gt_allocM : (0 : Int) < Graphs.words n := by have := @words_pos n; omega

/-! ## Writing an array's prefix

The setup's `int` arrays (`lab`, `ptn`, `orbits`, and the final `lab` copy)
are written one cell a round, `a[i] = f i`, into memory that may hold no
value yet. The invariant holds the written prefix `fill f i`; the rest is
the block's room. -/

/-- The first `i` cells written by `a[j] = f j`. -/
def fill (f : Nat → Int) (i : Nat) : List Int := (List.range i).map f

theorem fill_zero (f : Nat → Int) : fill f 0 = [] := rfl

/-- **The step** `a[i] = f i`. -/
theorem fill_succ (f : Nat → Int) (i : Nat) : fill f (i + 1) = fill f i ++ [f i] := by
  simp [fill, List.range_succ]

theorem length_fill (f : Nat → Int) (i : Nat) : (fill f i).length = i := by simp [fill]

theorem getElem?_fill (f : Nat → Int) {i j : Nat} (hj : j < i) : (fill f i)[j]? = some (f j) := by
  simp [fill, hj]

/-- `fill`'s cell `i` is at byte `4 i`: the next round's store goes right after
the prefix. -/
theorem fill_off (f : Nat → Int) (i : Nat) : 4 * (fill f i).length = 4 * i := by rw [length_fill]

/-- The loop's measure. -/
theorem fill_measure {i : Nat} (hi : i < n) : n - (i + 1) < n - i := by omega

/-- **defaultptn's `lab`** (`lab[i] = i`): the one-colour partition's `lab`. -/
theorem lab_init (n : Nat) : IntArr (fill (fun j => (j : Int)) n) (List.range n).toArray := by
  refine ⟨by simp [length_fill], fun i hi => ?_⟩
  simp only [List.size_toArray, List.length_range] at hi
  rw [getElem?_fill _ hi]; simp

/-- defaultptn's `ptn` before `ptn[n-1] = 0`. -/
theorem fill_inf (n : Nat) : fill (fun _ => nautyInfinity) n = List.replicate n nautyInfinity := by
  simp [fill, List.map_const']

/-- **defaultptn's `ptn`** (`ptn[i] = NAUTY_INFINITY`, then `ptn[n-1] = 0`):
the one-cell `initPtn` at HexGraphIso's bound `n + 2`. -/
theorem ptn_init (n : Nat) :
    PtnArr (n + 2) ((fill (fun _ => nautyInfinity) n).set (n - 1) 0) (initPtn n (n + 2) [n - 1]) := by
  rw [fill_inf]
  have hp : initPtn n (n + 2) [n - 1] = (Array.replicate n (n + 2)).set! (n - 1) 0 := rfl
  refine ⟨by simp [hp], fun i hi => ?_⟩
  have hi' : i < n := by simpa [hp] using hi
  simp only [hp, Array.set!_eq_setIfInBounds, List.getElem?_set, List.length_replicate]
  by_cases he : n - 1 = i
  · subst he; simp [hi']
  · simp [he, hi']

/-- **`orbits[i] = i`**: the identity orbits, as `initial` has them. -/
theorem orbits_init (n : Nat) :
    IntArr (fill (fun j => (j : Int)) n) (Array.ofFn (n := n) fun i => i.val) := by
  refine ⟨by simp [length_fill], fun i hi => ?_⟩
  simp only [Array.size_ofFn] at hi
  rw [getElem?_fill _ hi]; simp

/-- **The final copy** `lab[i] = canonlab[i]`: `lab` represents `canonlab`. -/
theorem lab_copy {a : Array Nat} (ha : a.size = n) : IntArr (fill (fun j => (a[j]! : Int)) n) a := by
  refine ⟨by simp [length_fill, ha], fun i hi => ?_⟩
  rw [getElem?_fill _ (ha ▸ hi), getElem!_pos a i hi]

/-! ## `EMPTYSET` on a fresh set

`EMPTYSET0(set, m)` (nauty.h:683) clears the words from the top down,
`*--es = 0`, into memory that may hold no value yet: ghost `j`, the words
`[j, m)` written, `zeroSuffix m j` at byte `8 j`. -/

/-- The words `[j, m)` once cleared. -/
def zeroSuffix (m j : Nat) : List (BitVec 64) := List.replicate (m - j) 0

theorem zeroSuffix_start (m : Nat) : zeroSuffix m m = [] := by simp [zeroSuffix]

/-- **The step**: word `j - 1` cleared, the suffix starts a word lower. -/
theorem zeroSuffix_step {m j : Nat} (hj : 0 < j) (hjm : j ≤ m) : zeroSuffix m (j - 1) = 0 :: zeroSuffix m j := by
  unfold zeroSuffix
  rw [show m - (j - 1) = (m - j) + 1 by omega, List.replicate_succ]

/-- **The exit** `es == set`: the empty set. -/
theorem zeroSuffix_exit (n : Nat) : zeroSuffix (Graphs.words n) 0 = emptyWs n := by
  simp [zeroSuffix, emptyWs]

theorem zeroSuffix_measure {j : Nat} (hj : 0 < j) : j - 1 < j := by omega

/-- **`EMPTYSET(fixedpts,m)`**: `initial`'s `fixedpts`. -/
theorem fixedpts_init (n : Nat) : Rep n (zeroSuffix (Graphs.words n) 0) VSet.empty := by
  rw [zeroSuffix_exit]; exact rep_empty n

/-- **`EMPTYSET(active,m); ADDELEMENT(active,0)`**: the one cell's start,
`initActive n [n-1]`. -/
theorem active_init (h : 0 < n) : Rep n (addEl (zeroSuffix (Graphs.words n) 0) 0) (initActive n [n - 1]) := by
  rw [zeroSuffix_exit]
  exact (rep_empty n).addEl h

/-! ## The search's root state -/

/-- **What the setup leaves is `initial`'s state**, field by field: the ones
the C writes (`lab`, `ptn`, `active`, `orbits`, `fixedpts`, the empty store
at capacity 500, the `stats` counters, `noncheaplevel`, `eqlev_canon`), and
the `int` statics it does not (`samerows` … `stabvertex`, 0 from startup).
The rest (`firstlab`, `canonlab`, the codes, `firsttc`, `canong`,
`maxlevel`, `workperm`) the C has not written: room only. -/
theorem initial_fields (n : Nat) :
    let st := initial n (List.range n).toArray [n - 1]
    st.lab = (List.range n).toArray ∧ st.ptn = initPtn n (n + 2) [n - 1] ∧ st.active = initActive n [n - 1] ∧
    st.orbits = (Array.ofFn (n := n) fun i => i.val) ∧ st.fixedpts = VSet.empty ∧ st.autos = #[] ∧
    st.wsCap = 500 ∧ st.numorbits = n ∧ st.numgenerators = 0 ∧ st.numnodes = 0 ∧ st.numbadleaves = 0 ∧
    st.tctotal = 0 ∧ st.canupdates = 0 ∧ st.noncheaplevel = 1 ∧ st.eqlevCanon = -1 ∧
    st.samerows = 0 ∧ st.compCanon = 0 ∧ st.eqlevFirst = 0 ∧ st.gcaFirst = 0 ∧ st.gcaCanon = 0 ∧
    st.canonlevel = 0 ∧ st.allsamelevel = 0 ∧ st.cosetindex = 0 ∧ st.stabvertex = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

/-- The store at the root: `fmptr = workspace`, no pairs. -/
theorem store_init (n : Nat) :
    8 * 2 * Graphs.words n * (initial n (List.range n).toArray [n - 1]).autos.size = 0 := by
  simp [initial]

/-! ## After the search -/

/-- **The search's return is no error code**: a level is at least 0, while
`NAUTY_ABORTED` is -11 and `NAUTY_KILLED` -12 (nauty.c:80-81). -/
theorem retval_ok {r : Int} (hr : 0 ≤ r) : r ≠ -11 ∧ r ≠ -12 := by omega

/-- `run` is `finish` of the search's final state: `updatecan` of the
canonical rows by `canonlab` from `samerows` on, and `canonlab` itself. -/
theorem run_eq (n : Nat) (g : Array (VSet n)) (lab0 : Array Nat) (ends : List Nat) :
    run n g lab0 ends = (finish { g } (runState n g lab0 ends).2).result := rfl

theorem run_canonlab (n : Nat) (g : Array (VSet n)) (lab0 : Array Nat) (ends : List Nat) :
    (run n g lab0 ends).canonlab = (runState n g lab0 ends).2.canonlab := rfl

theorem run_canong (n : Nat) (g : Array (VSet n)) (lab0 : Array Nat) (ends : List Nat) :
    (run n g lab0 ends).canong =
      updatecan { g } (runState n g lab0 ends).2.canong (runState n g lab0 ends).2.canonlab
        (runState n g lab0 ends).2.samerows := rfl

/-- **The freedyn order** (`n >= 320`, nauty.c:519-521): `nautil_freedyn`
clears unit 1's array, `naugraph_freedyn` unit 2's (and `dnwork`), so no
scratch array of units 1 and 2 is allocated afterwards. -/
theorem freedyn_none (d : Spec.Dyns) : Spec.Dyns.clear 2 (Spec.Dyns.clear 1 d) = Spec.Dyns.none := by
  simp [Spec.Dyns.clear, Spec.Dyns.none]

/-! ## `nauty_freedyn`'s chain walk

```c
tcp = tcnode0.next;
while (tcp != NULL) { tcq = tcp->next; FREES(tcp->tcellptr); FREES(tcp); tcp = tcq; }
```

Ghost `k`, the rounds done: `tcp` is node `k`, or `NULL` past the chain
(`walkAt`). `tcnode0.next` is `walkAt tcs 0` and node `k`'s `next` is
`walkAt tcs (k + 1)` (both `ChainAt`), and nodes `≥ k` and their `tcell`s are
still live (each round frees node `k` and its `tcell` only, the chain's
blocks being distinct). -/

section
open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem

/-- What `tcp` holds after `k` rounds. -/
def walkAt (tcs : List (BlockId × BlockId)) (k : Nat) : Option BlockId := tcs[k]?.map (·.1)

theorem walkAt_zero (tcs : List (BlockId × BlockId)) : walkAt tcs 0 = tcs.head?.map (·.1) := by
  cases tcs <;> rfl

/-- `tcp != NULL`: a node of the chain. -/
theorem walkAt_some {tcs : List (BlockId × BlockId)} {k : Nat} {b : BlockId} (h : walkAt tcs k = some b) :
    ∃ hk : k < tcs.length, tcs[k].1 = b := by
  unfold walkAt at h
  cases e : tcs[k]? with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 e
    exact ⟨hk, Option.some.inj h⟩

/-- `tcp == NULL`: every node done. -/
theorem walkAt_none {tcs : List (BlockId × BlockId)} {k : Nat} (h : walkAt tcs k = none) : tcs.length ≤ k := by
  unfold walkAt at h
  rw [Option.map_eq_none_iff, List.getElem?_eq_none_iff] at h
  exact h

/-- The walk starts at the chain's first node and visits every node once. -/
theorem walkAt_lt {tcs : List (BlockId × BlockId)} {k : Nat} (hk : k < tcs.length) :
    walkAt tcs k = some tcs[k].1 := by
  simp [walkAt, hk]

theorem walk_measure {tcs : List (BlockId × BlockId)} {k : Nat} (hk : k < tcs.length) :
    tcs.length - (k + 1) < tcs.length - k := by omega

end

/-! ## densenauty's self-loop scan -/

/-- Row `i` is at byte `8 m i` of `g` (`gi += m` each round). -/
theorem row_off (i : Nat) : 8 * (Graphs.words n * i) = 8 * Graphs.words n * i := by
  rw [Nat.mul_assoc]

/-- **`ISELEMENT(gi, i)` is clear on every row**: the graph has no loops. -/
theorem row_noLoop (G : Graphs.Graph n) (i : Fin n) : wmem (row G i) i.val = false := by
  simp [wmem_row, G.loopless]

/-- The scan's invariant: no row before `i` has its own bit. The exit is `i = n`,
so `if (i < n) options->digraph = TRUE` is skipped. -/
theorem scan_inv (G : Graphs.Graph n) (i : Nat) : ∀ j, j < i → ∀ hjn : j < n, wmem (row G ⟨j, hjn⟩) j = false :=
  fun j _ hjn => row_noLoop G ⟨j, hjn⟩

end LvccNautyProofs

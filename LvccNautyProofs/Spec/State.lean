/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Spec.Link

/-!
# nauty.c's search state as HexGraphIso's `Search` (WP0, frozen)

`NautyState L m H ctx st` says the memory `m` holds HexGraphIso's search state
`st` (`Hex.GraphIso.Nauty.Search n`), at the bound `inf`, for the graph
`ctx`: nauty.c's statics (resolved from unit 0) and the blocks they point
to (the ghost record `H`) hold each field of `st`.

| `Search` field | nauty.c |
|---|---|
| `lab`, `ptn` | the caller's `lab`, `ptn` (parameters of the search functions; `H.lab`, `H.ptn`) |
| `active`, `fixedpts` | `active`, `fixedpts` (`DYNALLSTAT` sets) |
| `orbits` | `*orbits` (the caller's array, `H.orbits`) |
| `autos`, `wsCap` | the workspace `workspace .. worktop`, `fmptr` (pair `i` at words `2mi`, `2mi+m`) |
| `firstcode`, `canoncode` | `firstcode`, `canoncode` (`short`) |
| `firsttc` | `firsttc` (`int`) |
| `firstlab`, `canonlab` | `firstlab`, `canonlab` (`int`) |
| `workperm` | none: `workperm` (`int`) is scratch, only its room is held |
| `canong` | the caller's `canong` rows (`H.canong`) |
| `samerows` … `stabvertex` | the `int` statics of the same names |
| `numnodes`, `tctotal`, `canupdates`, `numbadleaves` | `stats->`, `unsigned long`, mod `2^64` |
| `numorbits`, `numgenerators`, `maxlevel` | `stats->`, `int` |
| `order`, `genTrace`, `emitted` | none (HexGraphIso's own traces) |

`statsblk` on x86-64: `grpsize1` 0 (double), `grpsize2` 8, `numorbits` 12,
`numgenerators` 16, `errstatus` 20, `numnodes` 24, `numbadleaves` 32,
`maxlevel` 40, `tctotal` 48, `canupdates` 56, `invapplics` 64,
`invsuccesses` 72, `invarsuclevel` 80; size 88.
-/

namespace LvccNautyProofs.Spec

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic Hex.GraphIso.Nauty

/-- The blocks nauty.c's pointers point to during a run (ghost). -/
structure Heap where
  lab : BlockId
  ptn : BlockId
  orbits : BlockId
  g : BlockId
  canong : BlockId
  stats : BlockId
  active : BlockId
  fixedpts : BlockId
  firstcode : BlockId
  canoncode : BlockId
  firsttc : BlockId
  firstlab : BlockId
  canonlab : BlockId
  workperm : BlockId
  work : BlockId
  /-- The `tcnode` chain: level `l`'s node and its `tcell` (nauty.c:559-587). -/
  tcells : List (BlockId × BlockId)

/-- `statsblk` offsets. -/
def stOff : String → Nat
  | "grpsize1" => 0 | "grpsize2" => 8 | "numorbits" => 12 | "numgenerators" => 16 | "errstatus" => 20
  | "numnodes" => 24 | "numbadleaves" => 32 | "maxlevel" => 40 | "tctotal" => 48 | "canupdates" => 56
  | _ => 88

/-- The automorphism store: `fmptr` is `2 * m * autos.size` words into the
workspace, and pair `i` is the sets `fix` and `mcr` at words `2mi` and `2mi + m`. -/
def StoreAt (m : Mem) (n : Nat) (b : BlockId) (autos : Array (VSet n × VSet n)) : Prop :=
  ∀ i (h : i < autos.size),
    SetAt m n b (8 * 2 * TrackerTheorems.Graphs.words n * i) autos[i].1 ∧
    SetAt m n b (8 * (2 * TrackerTheorems.Graphs.words n * i + TrackerTheorems.Graphs.words n)) autos[i].2

/-- **The search state** (module documentation). `S` is the link, `inf` the
`ptn` bound. Every static is read from unit 0's resolution. -/
structure NautyState {L : Linked} (S : NautyLink L) (m : Mem) (H : Heap) (inf : Nat) {n : Nat}
    (ctx : Ctx n) (st : Search n) : Prop where
  n_eq : IntAt m (S.blk 0 "n") 0 n
  m_eq : IntAt m (S.blk 0 "m") 0 (TrackerTheorems.Graphs.words n)
  g : PtrAt m (S.blk 0 "g") 0 (.blk H.g 0 .whole) ∧ RowsAt m n H.g 0 ctx.g
  canong : PtrAt m (S.blk 0 "canong") 0 (.blk H.canong 0 .whole) ∧ RowsAt m n H.canong 0 st.canong
  orbits : PtrAt m (S.blk 0 "orbits") 0 (.blk H.orbits 0 .whole) ∧ NatsAt m H.orbits 0 st.orbits
  stats : PtrAt m (S.blk 0 "stats") 0 (.blk H.stats 0 .whole)
  lab : NatsAt m H.lab 0 st.lab
  ptn : PtnAt m inf H.ptn 0 st.ptn
  active : PtrAt m (S.blk 0 "active") 0 (.blk H.active 0 .whole) ∧ SetAt m n H.active 0 st.active
  fixedpts : PtrAt m (S.blk 0 "fixedpts") 0 (.blk H.fixedpts 0 .whole) ∧ SetAt m n H.fixedpts 0 st.fixedpts
  firstcode : PtrAt m (S.blk 0 "firstcode") 0 (.blk H.firstcode 0 .whole) ∧ CodesAt m H.firstcode 0 st.firstcode
  canoncode : PtrAt m (S.blk 0 "canoncode") 0 (.blk H.canoncode 0 .whole) ∧ CodesAt m H.canoncode 0 st.canoncode
  firsttc : PtrAt m (S.blk 0 "firsttc") 0 (.blk H.firsttc 0 .whole) ∧ IntsAt m H.firsttc 0 st.firsttc.toList
  firstlab : PtrAt m (S.blk 0 "firstlab") 0 (.blk H.firstlab 0 .whole) ∧ NatsAt m H.firstlab 0 st.firstlab
  canonlab : PtrAt m (S.blk 0 "canonlab") 0 (.blk H.canonlab 0 .whole) ∧ NatsAt m H.canonlab 0 st.canonlab
  /-- `workperm`'s room only: `doref` hands it to `refine` as scratch, and
  processnode's scatter (nauty.c:935, 961) writes it whole before each read. -/
  workperm : PtrAt m (S.blk 0 "workperm") 0 (.blk H.workperm 0 .whole) ∧ LiveObj m H.workperm (4 * n)
  store : PtrAt m (S.blk 0 "workspace") 0 (.blk H.work 0 .whole) ∧
    PtrAt m (S.blk 0 "worktop") 0 (.blk H.work (8 * 2 * TrackerTheorems.Graphs.words n * st.wsCap) .whole) ∧
    PtrAt m (S.blk 0 "fmptr") 0 (.blk H.work (8 * 2 * TrackerTheorems.Graphs.words n * st.autos.size) .whole) ∧
    st.wsCap = 500 ∧ st.autos.size ≤ st.wsCap ∧ StoreAt m n H.work st.autos
  samerows : IntAt m (S.blk 0 "samerows") 0 st.samerows
  comp_canon : IntAt m (S.blk 0 "comp_canon") 0 st.compCanon
  eqlev_first : IntAt m (S.blk 0 "eqlev_first") 0 st.eqlevFirst
  eqlev_canon : IntAt m (S.blk 0 "eqlev_canon") 0 st.eqlevCanon
  gca_first : IntAt m (S.blk 0 "gca_first") 0 st.gcaFirst
  gca_canon : IntAt m (S.blk 0 "gca_canon") 0 st.gcaCanon
  canonlevel : IntAt m (S.blk 0 "canonlevel") 0 st.canonlevel
  noncheaplevel : IntAt m (S.blk 0 "noncheaplevel") 0 st.noncheaplevel
  allsamelevel : IntAt m (S.blk 0 "allsamelevel") 0 st.allsamelevel
  cosetindex : IntAt m (S.blk 0 "cosetindex") 0 st.cosetindex
  stabvertex : IntAt m (S.blk 0 "stabvertex") 0 st.stabvertex
  numnodes : ULongAt m H.stats (stOff "numnodes") (st.numnodes % 2 ^ 64)
  tctotal : ULongAt m H.stats (stOff "tctotal") (st.tctotal % 2 ^ 64)
  canupdates : ULongAt m H.stats (stOff "canupdates") (st.canupdates % 2 ^ 64)
  numbadleaves : ULongAt m H.stats (stOff "numbadleaves") (st.numbadleaves % 2 ^ 64)
  numorbits : IntAt m H.stats (stOff "numorbits") st.numorbits
  numgenerators : IntAt m H.stats (stOff "numgenerators") st.numgenerators
  maxlevel : IntAt m H.stats (stOff "maxlevel") st.maxlevel
  /-- No one asks the search to stop (nautil.c:95; only dreadnaut writes it).
  The volatile reads at nauty.c:640 and 751 see the modelled memory. -/
  kill : IntAt m (S.blk 0 "nauty_kill_request") 0 0
  /-- The `tcnode` chain: each level's node block and `tcell` block live, the
  cell of room for `words n` words (its contents are each level's own). -/
  tcells : ∀ p ∈ H.tcells, LiveObj m p.1 16 ∧ LiveObj m p.2 (8 * TrackerTheorems.Graphs.words n)

end LvccNautyProofs.Spec

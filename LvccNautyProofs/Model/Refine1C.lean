/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.RefineC

/-!
# naugraph.c's `refine1`, as a pure function on the C data

`refine1C` transcribes `refine1` (naugraph.c 342-480), the `m = 1` version
of `refine`, loop for loop, under the configuration of `Model/RefineC.lean`.
Its C representation differs from `refineC`'s in the sets:

* the graph is its `n` setwords (`GRAPHROW(g,v,1)` is the word `g[v]`);
* `active` is its single setword `active[0]`, read and written by the
  `m = 1` macros `ISELEMENT1`, `ADDELEMENT1`, `DELELEMENT1`;
* the splitter set is the local setword `workset0` (369, 412-414), not the
  static `workset`, which `refine1` leaves alone.

`bit[i]` is read as a table of 64 words, out of range reading as 0 (as `rd`
does; `refine1` reads in range).

The loops and their fuels are `refineC`'s (the table in `Model/RefineC.lean`,
with naugraph.c 364-468 for 203-317); the loops that touch no set are
`refineC`'s own (`scanEnd`, `zeroDown`, `zeroUp`, `placeC`, `copyC`).
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

namespace RefineModel

/-! ## The `m = 1` macros -/

/-- The table `bit[]` (nauty.h:1340-1370), read with out of range as 0. -/
def bitTab : List (BitVec 64) := (List.range 64).map bitC

/-- `bit[i]`. -/
def bit1C (i : Nat) : BitVec 64 := bitTab.getD i 0

/-- `ISELEMENT1(&w, v)` (nauty.h:670): `(w & bit[v]) != 0`. -/
def isElt1 (w : BitVec 64) (v : Nat) : Bool := (w &&& bit1C v) != 0

/-- `ADDELEMENT1(&w, v)` (nauty.h:667): `w |= bit[v]`. -/
def addElt1 (w : BitVec 64) (v : Nat) : BitVec 64 := w ||| bit1C v

/-- `DELELEMENT1(&w, v)` (nauty.h:668): `w &= ~bit[v]`. -/
def delElt1 (w : BitVec 64) (v : Nat) : BitVec 64 := w &&& ~~~bit1C v

/-- `g[v]`: the row of `v` (out of range reads as 0). -/
def row1 (g : List (BitVec 64)) (v : Nat) : BitVec 64 := g.getD v 0

/-! ## The state -/

/-- `refine1`'s C state: `refineC`'s, with `active` its one word and the
local `workset0` in place of `workset`. -/
structure CSt1 where
  lab : List Int
  ptn : List Int
  active : BitVec 64
  numcells : Nat
  count : List Int
  workperm : List Int
  bucket : List Int
  workset0 : BitVec 64
  longcode : Nat
  hint : Nat
  maxpos : Nat

/-! ## The loops -/

/-- `while (c1 <= c2)` (naugraph.c 380-391). -/
def swap1C (gp : BitVec 64) : Nat → List Int → Int → Int → List Int × Int × Int
  | 0, lab, c1, c2 => (lab, c1, c2)
  | f + 1, lab, c1, c2 =>
    if c1 ≤ c2 then
      let labc1 := rd lab c1.toNat
      if isElt1 gp labc1.toNat then swap1C gp f lab (c1 + 1) c2
      else swap1C gp f ((lab.set c1.toNat (rd lab c2.toNat)).set c2.toNat labc1) c1 (c2 - 1)
    else (lab, c1, c2)

/-- naugraph.c 392-406. -/
def trivSplit1C (level cell1 cell2 : Nat) (c1 c2 : Int) (s : CSt1) : CSt1 :=
  if c2 ≥ cell1 ∧ c1 ≤ cell2 then
    let s := { s with ptn := s.ptn.set c2.toNat level }
    let s := { s with longcode := mash s.longcode c2.toNat }
    let s := { s with numcells := s.numcells + 1 }
    if isElt1 s.active cell1 = true ∨ c2 - cell1 ≥ cell2 - c1 then
      let s := { s with active := addElt1 s.active c1.toNat }
      if c1 = cell2 then { s with hint := c1.toNat } else s
    else
      let s := { s with active := addElt1 s.active cell1 }
      if c2 = cell1 then { s with hint := cell1 } else s
  else s

/-- One cell of the trivial-splitter pass (naugraph.c 377-406). -/
def trivCell1C (level : Nat) (gp : BitVec 64) (cell1 cell2 : Nat) (s : CSt1) : CSt1 :=
  let r := swap1C gp (cell2 - cell1 + 2) s.lab cell1 cell2
  trivSplit1C level cell1 cell2 r.2.1 r.2.2 { s with lab := r.1 }

/-- `for (i = split1; i <= split2; ++i) ADDELEMENT1(&workset0,lab[i])`
(naugraph.c 413-414). -/
def ws1Build (lab : List Int) : Nat → Nat → BitVec 64 → BitVec 64
  | 0, _, w => w
  | f + 1, i, w => ws1Build lab f (i + 1) (addElt1 w (rd lab i).toNat)

/-- `if ((x = workset0 & g[v]) != 0) cnt = POPCOUNT(x); else cnt = 0;`
(naugraph.c 422-425, 429-432). -/
def cnt1C (g : List (BitVec 64)) (w : BitVec 64) (v : Nat) : Nat :=
  let x := w &&& row1 g v
  if x ≠ 0 then popcountC x else 0

/-- `while (++i <= cell2)` (naugraph.c 428-437), on `(count, bucket, bmin, bmax)`. -/
def countLoop1 (g : List (BitVec 64)) (w : BitVec 64) (lab : List Int) :
    Nat → Nat → List Int × List Int × Nat × Nat → List Int × List Int × Nat × Nat
  | 0, _, acc => acc
  | f + 1, i, (count, bucket, bmin, bmax) =>
    let cnt := cnt1C g w (rd lab i).toNat
    let r1 := zeroDown cnt bmin bucket bmin
    let r2 := zeroUp cnt cnt r1.1 bmax
    let bucket := r2.1.set cnt (rd r2.1 cnt + 1)
    let count := count.set i cnt
    countLoop1 g w lab f (i + 1) (count, bucket, r1.2, r2.2)

/-- naugraph.c 447-460. -/
def bstep1C (level cell1 cell2 i c1 c2 : Nat) (maxcell : Int) (s : CSt1) : CSt1 :=
  let s := { s with bucket := s.bucket.set i c1 }
  let s := { s with longcode := mash s.longcode (i + c1) }
  let s := if ((c2 - c1 : Nat) : Int) > maxcell then { s with maxpos := c1 } else s
  let s :=
    if c1 ≠ cell1 then
      let s := { s with active := addElt1 s.active c1 }
      let s := if c2 - c1 = 1 then { s with hint := c1 } else s
      { s with numcells := s.numcells + 1 }
    else s
  if c2 ≤ cell2 then { s with ptn := s.ptn.set (c2 - 1) level } else s

/-- `for (i = bmin; i <= bmax; ++i) if (bucket[i]) {…}` (naugraph.c 445-462). -/
def bscan1C (level cell1 cell2 : Nat) : Nat → Nat → Nat → Int → CSt1 → CSt1
  | 0, _, _, _, s => s
  | f + 1, i, c1, maxcell, s =>
    if rd s.bucket i ≠ 0 then
      let c2 := c1 + (rd s.bucket i).toNat
      bscan1C level cell1 cell2 f (i + 1) c2
        (if ((c2 - c1 : Nat) : Int) > maxcell then ((c2 - c1 : Nat) : Int) else maxcell)
        (bstep1C level cell1 cell2 i c1 c2 maxcell s)
    else bscan1C level cell1 cell2 f (i + 1) c1 maxcell s

/-- The counts pass (naugraph.c 421-437). -/
def countPass1C (g : List (BitVec 64)) (cell1 cell2 : Nat) (s : CSt1) : CSt1 × Nat × Nat :=
  let cnt := cnt1C g s.workset0 (rd s.lab cell1).toNat
  let count := s.count.set cell1 cnt
  let bucket := s.bucket.set cnt 1
  let r := countLoop1 g s.workset0 s.lab (cell2 - cell1) (cell1 + 1) (count, bucket, cnt, cnt)
  ({ s with count := r.1, bucket := r.2.1 }, r.2.2.1, r.2.2.2)

/-- The redistribution (naugraph.c 463-465). -/
def redist1C (cell1 cell2 : Nat) (s : CSt1) : CSt1 :=
  let p := placeC s.count s.lab (cell2 + 1 - cell1) cell1 s.workperm s.bucket
  let s := { s with workperm := p.1, bucket := p.2 }
  { s with lab := copyC s.workperm (cell2 + 1 - cell1) cell1 s.lab }

/-- The active-set fix (naugraph.c 466-470). -/
def fix1C (cell1 : Nat) (s : CSt1) : CSt1 :=
  if isElt1 s.active cell1 = false then { s with active := delElt1 (addElt1 s.active cell1) s.maxpos }
  else s

/-- One cell of the nontrivial-splitter pass (naugraph.c 420-470). -/
def ntCell1C (g : List (BitVec 64)) (level cell1 cell2 : Nat) (s : CSt1) : CSt1 :=
  let r := countPass1C g cell1 cell2 s
  let bmin := r.2.1
  let bmax := r.2.2
  -- 438-442
  if bmin = bmax then { r.1 with longcode := mash r.1.longcode (bmin + cell1) }
  else fix1C cell1 (redist1C cell1 cell2 (bscan1C level cell1 cell2 (bmax + 1 - bmin) bmin cell1 (-1) r.1))

/-- The cell walk (naugraph.c 374-407, 417-471). -/
def walk1C (n level : Nat) (body : Nat → Nat → CSt1 → CSt1) : Nat → Nat → CSt1 → CSt1
  | 0, _, s => s
  | f + 1, cell1, s =>
    if cell1 < n then
      let cell2 := scanEnd s.ptn level (n - cell1) cell1
      if cell1 = cell2 then walk1C n level body f (cell2 + 1) s
      else walk1C n level body f (cell2 + 1) (body cell1 cell2 s)
    else s

/-- The loop condition's choice of `split1` (naugraph.c 364-366), with
`nextelement(active,1,·)`. -/
def pick1C (s : CSt1) : Option Nat :=
  if isElt1 s.active s.hint then some s.hint
  else
    let r := nextelC [s.active] 1 s.hint
    if r ≥ 0 then some r.toNat
    else
      let r := nextelC [s.active] 1 (-1)
      if r ≥ 0 then some r.toNat else none

/-- The loop body (naugraph.c 368-472). -/
def step1C (g : List (BitVec 64)) (n level split1 : Nat) (s : CSt1) : CSt1 :=
  let s := { s with active := delElt1 s.active split1 }
  let split2 := scanEnd s.ptn level (n - split1) split1
  let s := { s with longcode := mash s.longcode (split1 + split2) }
  if split1 = split2 then
    -- 373-407
    let gp := row1 g (rd s.lab split1).toNat
    walk1C n level (trivCell1C level gp) n 0 s
  else
    -- 411-471
    let s := { s with workset0 := ws1Build s.lab (split2 + 1 - split1) split1 0 }
    let s := { s with longcode := mash s.longcode (split2 - split1 + 1) }
    walk1C n level (ntCell1C g level) n 0 s

/-- The `while` loop (naugraph.c 364-473). -/
def loop1C (g : List (BitVec 64)) (n level : Nat) : Nat → CSt1 → CSt1
  | 0, s => s
  | f + 1, s =>
    if s.numcells < n then
      match pick1C s with
      | some split1 => loop1C g n level f (step1C g n level split1 s)
      | none => s
    else s

/-- **naugraph.c's `refine1`** (342-480): the final state and `*code`.
`workset0` starts at 0 here; `refine1` assigns it before reading it. -/
def refine1C (g : List (BitVec 64)) (n level : Nat) (lab ptn : List Int) (numcells : Nat)
    (count : List Int) (active : BitVec 64) (workperm bucket : List Int) : CSt1 × Nat :=
  -- 358-363
  let s : CSt1 := { lab, ptn, active, numcells, count, workperm, bucket, workset0 := 0,
                    longcode := numcells, hint := 0, maxpos := 0 }
  let s := loop1C g n level (4 * n + 8) s
  let s := { s with longcode := mash s.longcode s.numcells }
  (s, cleanup s.longcode)

end RefineModel

end LvccNautyProofs

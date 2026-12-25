/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Next
import LvccNautyProofs.Model.Arrays

/-!
# naugraph.c's `refine`, as a pure function on the C data

`refineC` transcribes the general `refine` of naugraph.c (lines 178-330,
the `#else` branch of `#if MAXM==1`, with `MAXN = 0`, `WORDSIZE = 64`,
`HAVE_HWLZCNT = 0`, `HAVE_HWPOPCNT = 0`) loop for loop. It works on the
C representation:

* the graph as its `n` rows of `m = words n` setwords (`GRAPHROW(g,v,m)` is
  row `v`);
* `lab`, `ptn`, `count`, `workperm`, `bucket` as the values of their `int`
  cells (`ptn` with `NAUTY_INFINITY`);
* `active` and `workset` as their `m` setwords;
* `*numcells`, `longcode`, `hint` and `maxpos` as values.

The `DYNALLOC1` scratch arrays (`workperm`, `workset`, `bucket`, naugraph.c
195-199) are modelled by the prefix `refine` uses (`n`, `m` and `n + 2`
cells). Their contents on entry are arbitrary.

Every C loop is a function on a fuel argument. The fuel is the C loop's
trip bound, so the C loop stops before the fuel does:

| C loop (naugraph.c)                                      | here         | fuel            |
|----------------------------------------------------------|--------------|-----------------|
| `while (*numcells < n && …)`, 203-318                    | `loopC`      | `4 * n + 8`     |
| `for (split2 = split1; ptn[split2] > level; ++split2)`, 210 | `scanEnd` | `n - split1`    |
| `for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)`, 215, 256 | `walkC`     | `n`             |
| `for (cell2 = cell1; ptn[cell2] > level; ++cell2)`, 217, 258 | `scanEnd` | `n - cell1`     |
| `while (c1 <= c2)`, 221-232                              | `swapC`      | `cell2-cell1+2` |
| `for (i = split1; i <= split2; ++i)`, 252-253            | `wsBuild`    | `split2-split1+1` |
| `for (c1 = m; --c1 >= 0;)`, 264-266, 272-274             | `cntLoop`    | `m`             |
| `while (++i <= cell2)`, 269-282                          | `countLoop`  | `cell2 - cell1` |
| `while (bmin > cnt) bucket[--bmin] = 0`, 276             | `zeroDown`   | `bmin`          |
| `while (bmax < cnt) bucket[++bmax] = 0`, 277             | `zeroUp`     | `cnt`           |
| `for (i = bmin; i <= bmax; ++i)`, 290-307                | `bscanC`, `bstepC` | `bmax+1-bmin` |
| `for (i = cell1; i <= cell2; ++i) workperm[…] = lab[i]`, 308-309 | `placeC` | `cell2+1-cell1` |
| `for (i = cell1; i <= cell2; ++i) lab[i] = workperm[i]`, 310 | `copyC`  | `cell2+1-cell1` |

Values that C keeps in `int` variables and that are never negative are
`Nat`s here; `c1`, `c2` of the trivial split (which reach `cell1 - 1`) and
`maxcell` (which starts at `-1`) are `Int`s. `longcode` (a C `long`) is a
`Nat`: `MASH` keeps it in `[0, 2^15)`, where C's `^`, `+` and `&` on `long`
agree with `mash` on `Nat`.
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

namespace RefineModel

/-! ## The macros -/

/-- The C array read `a[i]` (out of range reads as 0; `refine` reads in range). -/
def rd (a : List Int) (i : Nat) : Int := a.getD i 0

/-- `bit[i]` (nauty.h:1340-1370): the word with only bit `63 - i` set. -/
def bitC (i : Nat) : BitVec 64 := BitVec.twoPow 64 (63 - i)

/-- `ISELEMENT(s, v)` (nauty.h:682): `(s[SETWD(v)] & bit[SETBT(v)]) != 0`. -/
def isElt (s : List (BitVec 64)) (v : Nat) : Bool := (s.getD (v / 64) 0 &&& bitC (v % 64)) != 0

/-- `ADDELEMENT(s, v)` (nauty.h:679): `s[SETWD(v)] |= bit[SETBT(v)]`. -/
def addElt (s : List (BitVec 64)) (v : Nat) : List (BitVec 64) :=
  s.set (v / 64) (s.getD (v / 64) 0 ||| bitC (v % 64))

/-- `DELELEMENT(s, v)` (nauty.h:680): `s[SETWD(v)] &= ~bit[SETBT(v)]`. -/
def delElt (s : List (BitVec 64)) (v : Nat) : List (BitVec 64) :=
  s.set (v / 64) (s.getD (v / 64) 0 &&& ~~~bitC (v % 64))

/-- nauty's `bytecount` table (nauty.h:1424-1440): `bytecount[b]` is the
number of set bits of the byte `b`. -/
def bytecountTab : List Nat := (List.range 256).map fun b => (List.range 8).countP fun j => b.testBit j

/-- `POPCOUNT(x)` = `POPCOUNTMAC(x)` (nauty.h:866-869, `HAVE_HWPOPCNT = 0`):
the `bytecount` of the eight bytes, high byte first. -/
def popcountC (x : BitVec 64) : Nat :=
  ([56, 48, 40, 32, 24, 16, 8, 0].map fun s => bytecountTab.getD ((x >>> s).toNat &&& 0xFF) 0).sum

/-- `GRAPHROW(g, v, m)` (nauty.h:686): row `v`. -/
def rowC (g : List (List (BitVec 64))) (v : Nat) : List (BitVec 64) := g.getD v []

/-- `nextelement(s, m, pos)` (nautil.c:110-145), as the value its word scan
computes (`Model/Next.lean`, `nextelement_value`). -/
def nextelC (s : List (BitVec 64)) (m : Nat) (pos : Int) : Int :=
  if pos < 0 then scanC s m m 0 (wordN s 0)
  else scanC s m (m - pos.toNat / 64) (pos.toNat / 64) (wordN s (pos.toNat / 64) % 2 ^ (63 - pos.toNat % 64))

/-! ## The state -/

/-- `refine`'s C state: the arrays it writes, and its scalars. -/
structure CSt where
  lab : List Int
  ptn : List Int
  active : List (BitVec 64)
  numcells : Nat
  count : List Int
  workperm : List Int
  bucket : List Int
  workset : List (BitVec 64)
  longcode : Nat
  hint : Nat
  maxpos : Nat

/-! ## The loops -/

/-- `for (j = i; ptn[j] > level; ++j) {}` (naugraph.c 210, 217, 258): the
end of the cell starting at `i`. -/
def scanEnd (ptn : List Int) (level : Nat) : Nat → Nat → Nat
  | 0, j => j
  | f + 1, j => if rd ptn j > level then scanEnd ptn level f (j + 1) else j

/-- The two-pointer loop `while (c1 <= c2)` (naugraph.c 221-232). -/
def swapC (gp : List (BitVec 64)) : Nat → List Int → Int → Int → List Int × Int × Int
  | 0, lab, c1, c2 => (lab, c1, c2)
  | f + 1, lab, c1, c2 =>
    if c1 ≤ c2 then
      let labc1 := rd lab c1.toNat
      if isElt gp labc1.toNat then swapC gp f lab (c1 + 1) c2
      else swapC gp f ((lab.set c1.toNat (rd lab c2.toNat)).set c2.toNat labc1) c1 (c2 - 1)
    else (lab, c1, c2)

/-- The split bookkeeping after the two-pointer loop (naugraph.c 233-247). -/
def trivSplitC (level cell1 cell2 : Nat) (c1 c2 : Int) (s : CSt) : CSt :=
  if c2 ≥ cell1 ∧ c1 ≤ cell2 then
    let s := { s with ptn := s.ptn.set c2.toNat level }
    let s := { s with longcode := mash s.longcode c2.toNat }
    let s := { s with numcells := s.numcells + 1 }
    if isElt s.active cell1 = true ∨ c2 - cell1 ≥ cell2 - c1 then
      let s := { s with active := addElt s.active c1.toNat }
      if c1 = cell2 then { s with hint := c1.toNat } else s
    else
      let s := { s with active := addElt s.active cell1 }
      if c2 = cell1 then { s with hint := cell1 } else s
  else s

/-- One cell of the trivial-splitter pass (naugraph.c 218-247), after the
`continue` for a singleton. -/
def trivCellC (level : Nat) (gp : List (BitVec 64)) (cell1 cell2 : Nat) (s : CSt) : CSt :=
  let r := swapC gp (cell2 - cell1 + 2) s.lab cell1 cell2
  trivSplitC level cell1 cell2 r.2.1 r.2.2 { s with lab := r.1 }

/-- `for (i = split1; i <= split2; ++i) ADDELEMENT(workset, lab[i])`
(naugraph.c 252-253). -/
def wsBuild (lab : List Int) : Nat → Nat → List (BitVec 64) → List (BitVec 64)
  | 0, _, w => w
  | f + 1, i, w => wsBuild lab f (i + 1) (addElt w (rd lab i).toNat)

/-- The count `cnt` of `set1 & set2` over `m` words (naugraph.c 263-266,
271-274): `for (c1 = m; --c1 >= 0;) if ((x = *set1++ & *set2++) != 0) cnt
+= POPCOUNT(x)`. -/
def cntLoop (s1 s2 : List (BitVec 64)) : Nat → Nat → Nat → Nat
  | 0, _, cnt => cnt
  | f + 1, k, cnt =>
    let x := s1.getD k 0 &&& s2.getD k 0
    cntLoop s1 s2 f (k + 1) (if x ≠ 0 then cnt + popcountC x else cnt)

/-- `cnt` for the vertex `v`: `|workset ∩ g[v]|` as the C loop counts it. -/
def cntC (g : List (List (BitVec 64))) (m : Nat) (ws : List (BitVec 64)) (v : Nat) : Nat :=
  cntLoop ws (rowC g v) m 0 0

/-- `while (bmin > cnt) bucket[--bmin] = 0;` (naugraph.c 276). -/
def zeroDown (cnt : Nat) : Nat → List Int → Nat → List Int × Nat
  | 0, b, bmin => (b, bmin)
  | f + 1, b, bmin => if bmin > cnt then zeroDown cnt f (b.set (bmin - 1) 0) (bmin - 1) else (b, bmin)

/-- `while (bmax < cnt) bucket[++bmax] = 0;` (naugraph.c 277). -/
def zeroUp (cnt : Nat) : Nat → List Int → Nat → List Int × Nat
  | 0, b, bmax => (b, bmax)
  | f + 1, b, bmax => if bmax < cnt then zeroUp cnt f (b.set (bmax + 1) 0) (bmax + 1) else (b, bmax)

/-- The rest of the counts pass, `while (++i <= cell2) {…}` (naugraph.c
269-282), on `(count, bucket, bmin, bmax)`. -/
def countLoop (g : List (List (BitVec 64))) (m : Nat) (ws : List (BitVec 64)) (lab : List Int) :
    Nat → Nat → List Int × List Int × Nat × Nat → List Int × List Int × Nat × Nat
  | 0, _, acc => acc
  | f + 1, i, (count, bucket, bmin, bmax) =>
    let cnt := cntC g m ws (rd lab i).toNat
    let r1 := zeroDown cnt bmin bucket bmin
    let r2 := zeroUp cnt cnt r1.1 bmax
    let bucket := r2.1.set cnt (rd r2.1 cnt + 1)
    let count := count.set i cnt
    countLoop g m ws lab f (i + 1) (count, bucket, r1.2, r2.2)

/-- The body of the window scan for a nonempty `bucket[i]`, with `c2 = c1 +
bucket[i]` (naugraph.c 292-305). -/
def bstepC (level cell1 cell2 i c1 c2 : Nat) (maxcell : Int) (s : CSt) : CSt :=
  let s := { s with bucket := s.bucket.set i c1 }
  let s := { s with longcode := mash s.longcode (i + c1) }
  let s := if ((c2 - c1 : Nat) : Int) > maxcell then { s with maxpos := c1 } else s
  let s :=
    if c1 ≠ cell1 then
      let s := { s with active := addElt s.active c1 }
      let s := if c2 - c1 = 1 then { s with hint := c1 } else s
      { s with numcells := s.numcells + 1 }
    else s
  if c2 ≤ cell2 then { s with ptn := s.ptn.set (c2 - 1) level } else s

/-- The window scan `for (i = bmin; i <= bmax; ++i) if (bucket[i]) {…}`
(naugraph.c 290-307), with `c1` and `maxcell`. -/
def bscanC (level cell1 cell2 : Nat) : Nat → Nat → Nat → Int → CSt → CSt
  | 0, _, _, _, s => s
  | f + 1, i, c1, maxcell, s =>
    if rd s.bucket i ≠ 0 then
      let c2 := c1 + (rd s.bucket i).toNat
      bscanC level cell1 cell2 f (i + 1) c2
        (if ((c2 - c1 : Nat) : Int) > maxcell then ((c2 - c1 : Nat) : Int) else maxcell)
        (bstepC level cell1 cell2 i c1 c2 maxcell s)
    else bscanC level cell1 cell2 f (i + 1) c1 maxcell s

/-- `for (i = cell1; i <= cell2; ++i) workperm[bucket[count[i]]++] = lab[i];`
(naugraph.c 308-309), on `(workperm, bucket)`. -/
def placeC (count lab : List Int) : Nat → Nat → List Int → List Int → List Int × List Int
  | 0, _, wp, b => (wp, b)
  | f + 1, i, wp, b =>
    let v := (rd count i).toNat
    let pos := rd b v
    placeC count lab f (i + 1) (wp.set pos.toNat (rd lab i)) (b.set v (pos + 1))

/-- `for (i = cell1; i <= cell2; ++i) lab[i] = workperm[i];` (naugraph.c 310). -/
def copyC (wp : List Int) : Nat → Nat → List Int → List Int
  | 0, _, lab => lab
  | f + 1, i, lab => copyC wp f (i + 1) (lab.set i (rd wp i))

/-- The counts pass (naugraph.c 260-282): the first member (260-268), then
the rest (269-282). Returns the state with `count` and `bucket` written, and
`bmin`, `bmax`. -/
def countPassC (g : List (List (BitVec 64))) (m cell1 cell2 : Nat) (s : CSt) : CSt × Nat × Nat :=
  let cnt := cntC g m s.workset (rd s.lab cell1).toNat
  let count := s.count.set cell1 cnt
  let bucket := s.bucket.set cnt 1
  let r := countLoop g m s.workset s.lab (cell2 - cell1) (cell1 + 1) (count, bucket, cnt, cnt)
  ({ s with count := r.1, bucket := r.2.1 }, r.2.2.1, r.2.2.2)

/-- The redistribution (naugraph.c 308-310): the placement into `workperm`,
then the copy back into `lab`. -/
def redistC (cell1 cell2 : Nat) (s : CSt) : CSt :=
  let p := placeC s.count s.lab (cell2 + 1 - cell1) cell1 s.workperm s.bucket
  let s := { s with workperm := p.1, bucket := p.2 }
  { s with lab := copyC s.workperm (cell2 + 1 - cell1) cell1 s.lab }

/-- The active-set fix (naugraph.c 311-315). -/
def fixC (cell1 : Nat) (s : CSt) : CSt :=
  if isElt s.active cell1 = false then { s with active := delElt (addElt s.active cell1) s.maxpos } else s

/-- One cell of the nontrivial-splitter pass (naugraph.c 259-316), after the
`continue` for a singleton. -/
def ntCellC (g : List (List (BitVec 64))) (m level cell1 cell2 : Nat) (s : CSt) : CSt :=
  let r := countPassC g m cell1 cell2 s
  let bmin := r.2.1
  let bmax := r.2.2
  -- 283-287
  if bmin = bmax then { r.1 with longcode := mash r.1.longcode (bmin + cell1) }
  else fixC cell1 (redistC cell1 cell2 (bscanC level cell1 cell2 (bmax + 1 - bmin) bmin cell1 (-1) r.1))

/-- The cell walk `for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)` (naugraph.c
215-248, 256-317), the cell's end read from the live `ptn`. -/
def walkC (n level : Nat) (body : Nat → Nat → CSt → CSt) : Nat → Nat → CSt → CSt
  | 0, _, s => s
  | f + 1, cell1, s =>
    if cell1 < n then
      let cell2 := scanEnd s.ptn level (n - cell1) cell1
      if cell1 = cell2 then walkC n level body f (cell2 + 1) s
      else walkC n level body f (cell2 + 1) (body cell1 cell2 s)
    else s

/-- The loop condition's choice of `split1` (naugraph.c 203-205): `hint` if
active, else the next active cell after `hint`, else the first. -/
def pickC (m : Nat) (s : CSt) : Option Nat :=
  if isElt s.active s.hint then some s.hint
  else
    let r := nextelC s.active m s.hint
    if r ≥ 0 then some r.toNat
    else
      let r := nextelC s.active m (-1)
      if r ≥ 0 then some r.toNat else none

/-- The loop body (naugraph.c 207-317). -/
def stepC (g : List (List (BitVec 64))) (m n level split1 : Nat) (s : CSt) : CSt :=
  let s := { s with active := delElt s.active split1 }
  let split2 := scanEnd s.ptn level (n - split1) split1
  let s := { s with longcode := mash s.longcode (split1 + split2) }
  if split1 = split2 then
    -- 212-248
    let gp := rowC g (rd s.lab split1).toNat
    walkC n level (trivCellC level gp) n 0 s
  else
    -- 250-317
    let s := { s with workset := wsBuild s.lab (split2 + 1 - split1) split1 (List.replicate m 0) }
    let s := { s with longcode := mash s.longcode (split2 - split1 + 1) }
    walkC n level (ntCellC g m level) n 0 s

/-- The `while` loop (naugraph.c 203-318). -/
def loopC (g : List (List (BitVec 64))) (m n level : Nat) : Nat → CSt → CSt
  | 0, s => s
  | f + 1, s =>
    if s.numcells < n then
      match pickC m s with
      | some split1 => loopC g m n level f (stepC g m n level split1 s)
      | none => s
    else s

/-- **naugraph.c's `refine`** (178-330): the final state and `*code`. The
state's `longcode` is `MASH(longcode, *numcells)` (326); the code is its
`CLEANUP` (327). -/
def refineC (g : List (List (BitVec 64))) (m n level : Nat) (lab ptn : List Int) (numcells : Nat)
    (count : List Int) (active : List (BitVec 64)) (workperm bucket : List Int) (workset : List (BitVec 64)) :
    CSt × Nat :=
  -- 201-204
  let s : CSt := { lab, ptn, active, numcells, count, workperm, bucket, workset,
                   longcode := numcells, hint := 0, maxpos := 0 }
  let s := loopC g m n level (4 * n + 8) s
  let s := { s with longcode := mash s.longcode s.numcells }
  (s, cleanup s.longcode)

end RefineModel

end LvccNautyProofs

/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Refine1CEq

/-!
# nautil.c's `doref` with no vertex invariant, as a pure function

With `invarproc = NULL` (the pinned options), `doref` (nautil.c 481-545)
computes `tvpos` (497, unused on this path), calls `(*refproc)` once (499),
with `invar` as its `count` array, skips the invariant block (503-541) and
sets `*qinvar = 0` (543). `refproc` is `refine1` when `m == 1` (nauty.c
276-277, here `n ≤ 64`) and `refine` otherwise.

`dorefC` returns the state, `*code` and `*qinvar`. `dorefC_eq`: under
`refineC_eq`'s preconditions it computes HexGraphIso's `refine`, which is
HexGraphIso's whole `doref` (Refine.lean, `refine`'s docstring).
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

namespace RefineModel

/-- `(*refproc)(g,lab,ptn,level,numcells,count,active,code,M,n)` on the
general representation: `refine1` on the first words when `n ≤ 64` (it
leaves the static `workset` alone), `refine` otherwise. -/
def refprocC (g : List (List (BitVec 64))) (m n level : Nat) (lab ptn : List Int) (numcells : Nat)
    (count : List Int) (active : List (BitVec 64)) (workperm bucket : List Int) (workset : List (BitVec 64)) :
    CSt × Nat :=
  if n ≤ 64 then
    let r := refine1C (g.map fun row => row.getD 0 0) n level lab ptn numcells count (active.getD 0 0)
      workperm bucket
    ({ emb r.1 with workset := workset }, r.2)
  else refineC g m n level lab ptn numcells count active workperm bucket workset

/-- **nautil.c's `doref` with `invarproc = NULL`** (481-545): the state,
`*code` and `*qinvar`. -/
def dorefC (g : List (List (BitVec 64))) (m n level : Nat) (lab ptn : List Int) (numcells : Nat)
    (invar : List Int) (active : List (BitVec 64)) (workperm bucket : List Int) (workset : List (BitVec 64)) :
    CSt × Nat × Nat :=
  -- 497: `tvpos`, unused when `invarproc == NULL`
  let _tvpos := nextelC active m (-1)
  -- 499
  let r := refprocC g m n level lab ptn numcells invar active workperm bucket workset
  -- 543
  (r.1, r.2, 0)

/-- `doref` is one `refproc` call and `*qinvar = 0`. -/
theorem dorefC_eq_refproc (g : List (List (BitVec 64))) (m n level : Nat) (lab ptn : List Int) (numcells : Nat)
    (invar : List Int) (active : List (BitVec 64)) (workperm bucket : List Int) (workset : List (BitVec 64)) :
    dorefC g m n level lab ptn numcells invar active workperm bucket workset =
      let r := refprocC g m n level lab ptn numcells invar active workperm bucket workset
      (r.1, r.2, 0) := rfl

theorem eq_single_of_length {l : List (BitVec 64)} (h : l.length = 1) : l = [l.getD 0 0] := by
  match l, h with
  | [_], _ => rfl

/-- `refproc` (`refine1` for `n ≤ 64`, else `refine`) computes HexGraphIso's
`refine`, under `refineC_eq`'s preconditions with `m = words n`. -/
theorem refprocC_eq {n inf : Nat} (ctx : Ctx n) (level : Nat) (lab ptn : Array Nat) (active : VSet n)
    (numcells : Nat) (g : List (List (BitVec 64))) (labC ptnC : List Int) (actC : List (BitVec 64))
    (invar workperm bucket : List Int) (workset : List (BitVec 64))
    (hg : RowsRep n g ctx) (hl : IntArr labC lab) (hp : PtnArr inf ptnC ptn) (ha : Rep n actC active)
    (hlsz : lab.size = n) (hpsz : ptn.size = n) (hlab : ∀ i, i < n → lab[i]! < n)
    (hlast : ptn[n - 1]! ≤ level) (hlev : level < inf) (hinf : inf ≤ nautyInfinity.toNat)
    (hc : invar.length = n) (hw : workperm.length = n) (hbk : bucket.length = n + 2)
    (hws : workset.length = Graphs.words n) :
    let r := refprocC g (Graphs.words n) n level labC ptnC numcells invar actC workperm bucket workset
    let rs := refine ctx level lab ptn active numcells
    IntArr r.1.lab rs.lab ∧ PtnArr inf r.1.ptn rs.ptn ∧ Rep n r.1.active rs.active ∧
      r.1.numcells = rs.numcells ∧ r.2 = rs.longcode := by
  intro r rs
  simp only [r]
  unfold refprocC
  by_cases hn : n ≤ 64
  · rw [ite_eq_left hn]
    have hw1 := words_of_le hn
    have hrow : ∀ v, v < n → rowC g v = [(rowC g v).getD 0 0] := fun v hv =>
      eq_single_of_length (by rw [(hg v hv).1, hw1])
    have hgl : n ≤ g.length := by
      refine Nat.le_of_not_lt fun hlt => ?_
      have hn0 : 0 < n := by omega
      have := (hg (n - 1) (by omega)).1
      rw [rowC, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), hw1] at this
      simp at this
    have h1 := refine1C_eq hn ctx level lab ptn active numcells (g.map fun row => row.getD 0 0) labC ptnC
      (actC.getD 0 0) invar workperm bucket (by simpa using hgl)
      (fun v hv => by
        have e : row1 (g.map fun row => row.getD 0 0) v = (rowC g v).getD 0 0 := by
          rw [row1, rowC, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD (l := g),
            List.getElem?_eq_getElem (by omega)]; rfl
        rw [e, ← hrow v hv]; exact hg v hv)
      hl hp (by rw [← eq_single_of_length (by rw [ha.1, hw1])]; exact ha)
      hlsz hpsz hlab hlast hlev hinf hc hw hbk
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
  · rw [ite_eq_right hn]
    have h1 := refineC_eq ctx level lab ptn active numcells g labC ptnC actC invar workperm bucket workset
      hg hl hp ha hlsz hpsz hlab hlast hlev hinf hc hw hbk hws
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩


/-- **`doref` with no invariant computes HexGraphIso's `refine`**, under
`refineC_eq`'s preconditions with `m = words n`, and sets `*qinvar = 0`. -/
theorem dorefC_eq {n inf : Nat} (ctx : Ctx n) (level : Nat) (lab ptn : Array Nat) (active : VSet n)
    (numcells : Nat) (g : List (List (BitVec 64))) (labC ptnC : List Int) (actC : List (BitVec 64))
    (invar workperm bucket : List Int) (workset : List (BitVec 64))
    (hg : RowsRep n g ctx) (hl : IntArr labC lab) (hp : PtnArr inf ptnC ptn) (ha : Rep n actC active)
    (hlsz : lab.size = n) (hpsz : ptn.size = n) (hlab : ∀ i, i < n → lab[i]! < n)
    (hlast : ptn[n - 1]! ≤ level) (hlev : level < inf) (hinf : inf ≤ nautyInfinity.toNat)
    (hc : invar.length = n) (hw : workperm.length = n) (hbk : bucket.length = n + 2)
    (hws : workset.length = Graphs.words n) :
    let r := dorefC g (Graphs.words n) n level labC ptnC numcells invar actC workperm bucket workset
    let rs := refine ctx level lab ptn active numcells
    IntArr r.1.lab rs.lab ∧ PtnArr inf r.1.ptn rs.ptn ∧ Rep n r.1.active rs.active ∧
      r.1.numcells = rs.numcells ∧ r.2.1 = rs.longcode ∧ r.2.2 = 0 :=
  have h := refprocC_eq ctx level lab ptn active numcells g labC ptnC actC invar workperm bucket workset
    hg hl hp ha hlsz hpsz hlab hlast hlev hinf hc hw hbk hws
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, rfl⟩

end RefineModel

end LvccNautyProofs

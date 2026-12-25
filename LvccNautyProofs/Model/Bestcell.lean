/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Fmptn
import LvccNautyProofs.Model.Prune

/-!
# `bestcell`, `targetcell` and `maketargetcell`

naugraph.c:530-608 (`bestcell`), 621-636 (`targetcell`), nautil.c:565-582
(`maketargetcell`). `bestcell`'s loops, with the Hex counterpart of each:

1. `while (i < n) { if (ptn[i] > level) { workperm[nnt++] = i; while (ptn[i] > level) ++i; } ++i; }`:
   the cell walk (`CellLoop`), recording the nonsingleton starts
   (`starts`, `StartsInv`).
2. `for (i = nnt; --i >= 0;) bucket[i] = 0`: `Array.replicate nnt 0`
   (Fmperm's `ZeroFrom`).
3. For each `v2 ∈ [1, nnt)`: `workset` gets the cell's vertices
   (`wsUpTo`, the `do` loop; `wsUpTo_cell` is Hex's `worksetOf`), then for
   each `v1 < v2` the two `setword` accumulators (`orAcc`, from the top
   word down) are nonzero iff the cell meets row `lab[start v1]` and is not
   inside it (`orAcc_inter`, `orAcc_notsub`), and the counts bump
   (`bumpStep`). Hex's `bestcellRows` and `bestcellRow` are these folds
   (`bestcellRows_eq_foldl`, `bestcellRow_eq_foldl`).
4. The first-maximum scan: Hex's `argmaxLoop` is the fold `amStep`
   (`argmaxLoop_eq_foldl`).

`targetcell` at `tc_level = 100` with `level ≤ 100` is Hex's (the same
three branches, with `ptn[hint-1]` read only when `hint > 0`), and its first
branch's walk `for (i = 0; i < n && ptn[i] <= level; ++i)` is unused
there. `maketargetcell`'s walk `for (j = i + 1; ptn[j] > level; ++j)` is
`cellEnd ptn level (i + 1)`, which is `cellEnd ptn level i` at a
nonsingleton start (`targetcell_open'`), and its `tcell` loop is `wsUpTo`.
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

variable {n : Nat}

/-! ### 1. The nonsingleton starts -/

/-- The starts of the nonsingleton cells among `cs`. -/
def starts (cs : List (Nat × Nat)) : List Nat := (cs.filter fun (c1, c2) => c1 ≠ c2).map (·.1)

theorem starts_nil : starts [] = [] := rfl

theorem starts_cons (c : Nat × Nat) (cs : List (Nat × Nat)) :
    starts (c :: cs) = if c.1 ≠ c.2 then c.1 :: starts cs else starts cs := by
  obtain ⟨c1, c2⟩ := c
  unfold starts
  by_cases h : c1 = c2 <;> simp [h, List.filter_cons]

theorem starts_append (a b : List (Nat × Nat)) : starts (a ++ b) = starts a ++ starts b := by
  simp [starts, List.filter_append]

/-- The first loop's invariant at a cell start `i`: `workperm[0 .. nnt-1]` holds
the starts recorded, those of the cells before `i`; the cells to come are
`rest`. -/
structure StartsInv (ptn : Array Nat) (level n : Nat) (done rest : List (Nat × Nat)) (F i : Nat) : Prop where
  split : done ++ rest = cells ptn level n
  loop : CellLoop ptn level n rest F i

theorem StartsInv.start (ptn : Array Nat) (level n : Nat) : StartsInv ptn level n [] (cells ptn level n) n 0 :=
  ⟨rfl, CellLoop.start ptn level n⟩

/-- A round at `i < n`: the cell `(i, cellEnd i)` is done; it is recorded iff `ptn[i] > level`. -/
theorem StartsInv.step {ptn : Array Nat} {level n : Nat} {done rest : List (Nat × Nat)} {F i : Nat}
    (h : StartsInv ptn level n done rest F i) (hi : i < n) (hs : ptn.size = n) :
    ∃ rest', StartsInv ptn level n (done ++ [(i, cellEnd ptn level i)]) rest' (F - 1) (cellEnd ptn level i + 1) ∧
      starts (done ++ [(i, cellEnd ptn level i)]) =
        starts done ++ (if ptn[i]! > level then [i] else []) := by
  obtain ⟨rest', hr, hl⟩ := h.loop.step hi
  refine ⟨rest', ⟨by rw [← h.split, hr]; simp, hl⟩, ?_⟩
  rw [starts_append, starts_cons, starts_nil]
  have := cellEnd_eq_self_iff (ptn := ptn) (level := level) (i := i) (by omega)
  by_cases ho : ptn[i]! > level
  · simp only [ho, if_true, ne_eq]
    rw [if_pos (fun e => (this.mp e.symm) ho)]
  · simp only [ho, if_false, ne_eq]
    rw [if_neg (fun e => e (this.mpr ho).symm)]

theorem StartsInv.done {ptn : Array Nat} {level n : Nat} {done rest : List (Nat × Nat)} {F i : Nat}
    (h : StartsInv ptn level n done rest F i) (hi : ¬ i < n) : done = cells ptn level n := by
  rw [← h.split, h.loop.done hi, List.append_nil]

/-- The starts Hex's `bestcell` uses. -/
theorem bestcell_starts (ptn : Array Nat) (level n : Nat) :
    starts (cells ptn level n) = ((cells ptn level n).filter fun (c1, c2) => c1 ≠ c2).map (·.1) := rfl

/-! ### 3a. The cell's vertex set -/

/-- `workset` after adding `lab[lo .. lo+k-1]`. -/
def wsUpTo (n : Nat) (lab : Array Nat) (lo k : Nat) : VSet n :=
  (List.range k).foldl (fun w o => w.insert lab[lo + o]!) .empty

theorem wsUpTo_zero (n : Nat) (lab : Array Nat) (lo : Nat) : wsUpTo n lab lo 0 = .empty := rfl

/-- `++i; ADDELEMENT(workset, lab[i])`. -/
theorem wsUpTo_succ (n : Nat) (lab : Array Nat) (lo k : Nat) :
    wsUpTo n lab lo (k + 1) = (wsUpTo n lab lo k).insert lab[lo + k]! := by
  unfold wsUpTo; rw [List.range_succ, List.foldl_append]; rfl

/-- The whole cell: Hex's `worksetOf`. -/
theorem wsUpTo_cell (n : Nat) (lab : Array Nat) (lo hi : Nat) :
    wsUpTo n lab lo (hi + 1 - lo) = worksetOf n lab lo hi := rfl

/-! ### 3b. The two `setword` accumulators -/

/-- `for (i = m; --i >= 0;) acc |= f i`, from word `k` down: the words `k .. m-1` or-ed. -/
def orAcc (f : Nat → BitVec 64) (k m : Nat) : BitVec 64 :=
  (List.range' k (m - k)).foldl (fun acc i => acc ||| f i) 0

theorem orAcc_top (f : Nat → BitVec 64) (m : Nat) : orAcc f m m = 0 := by simp [orAcc]

/-- One round, word `k - 1`. -/
theorem orAcc_step (f : Nat → BitVec 64) {k m : Nat} (hk : 0 < k) (hkm : k ≤ m) :
    orAcc f (k - 1) m = orAcc f k m ||| f (k - 1) := by
  unfold orAcc
  rw [show m - (k - 1) = (m - k) + 1 by omega, List.range'_succ, List.foldl_cons, show k - 1 + 1 = k by omega]
  generalize List.range' k (m - k) = L
  suffices ∀ a b : BitVec 64, L.foldl (fun acc i => acc ||| f i) (a ||| b) = L.foldl (fun acc i => acc ||| f i) a ||| b by
    have := this 0 (f (k - 1)); simpa using this
  intro a b
  induction L generalizing a with
  | nil => rfl
  | cons x L ih =>
    simp only [List.foldl_cons]
    rw [show a ||| b ||| f x = (a ||| f x) ||| b by
      apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_or]; cases a.getLsbD i <;> cases b.getLsbD i <;>
        cases (f x).getLsbD i <;> rfl]
    exact ih _

theorem orAcc_ne_zero (f : Nat → BitVec 64) (m : Nat) : orAcc f 0 m ≠ 0 ↔ ∃ k, k < m ∧ f k ≠ 0 := by
  unfold orAcc
  rw [Nat.sub_zero]
  suffices ∀ (L : List Nat) (a : BitVec 64), L.foldl (fun acc i => acc ||| f i) a ≠ 0 ↔ a ≠ 0 ∨ ∃ k ∈ L, f k ≠ 0 by
    rw [this]; simp [List.mem_range']
  intro L
  induction L with
  | nil => intro a; simp
  | cons x L ih =>
    intro a
    rw [List.foldl_cons, ih]
    have : a ||| f x ≠ 0 ↔ a ≠ 0 ∨ f x ≠ 0 := by
      constructor
      · intro h; refine Classical.byContradiction fun h' => h ?_
        simp only [not_or, ne_eq, Classical.not_not] at h'; rw [h'.1, h'.2]; rfl
      · rintro (h | h) e
        · apply h; apply BitVec.eq_of_getLsbD_eq; intro i _
          have := congrArg (fun z : BitVec 64 => z.getLsbD i) e
          simp only [BitVec.getLsbD_or, getLsbD_zero64, Bool.or_eq_false_iff] at this; simp [this.1]
        · apply h; apply BitVec.eq_of_getLsbD_eq; intro i _
          have := congrArg (fun z : BitVec 64 => z.getLsbD i) e
          simp only [BitVec.getLsbD_or, getLsbD_zero64, Bool.or_eq_false_iff] at this; simp [this.2]
    rw [this]
    simp only [List.mem_cons, exists_eq_or_imp]
    exact or_assoc

/-- **`setword1 != 0`**: the cell meets the row. -/
theorem orAcc_inter {ws gs : List (BitVec 64)} {s t : VSet n} (hs : Rep n ws s) (ht : Rep n gs t) :
    orAcc (fun i => wd ws i &&& wd gs i) 0 (Graphs.words n) ≠ 0 ↔ ¬ s.interIsEmpty t = true := by
  rw [orAcc_ne_zero, VSet.interIsEmpty_eq, VSet.isEmpty_iff, VSet.eq_empty_iff]
  have hi := hs.interWs ht
  constructor
  · rintro ⟨k, hk, hne⟩ hall
    apply hne
    have := (hi.wd_eq_iff (rep_empty n) k).mpr fun b _ => by rw [hall, VSet.mem_empty]
    rw [wd_emptyWs, interWs, wd_zipWith _ (by decide) (by rw [hs.1, ht.1])] at this
    exact this
  · intro h
    refine Classical.byContradiction fun hno => h fun v => ?_
    simp only [not_exists, not_and, Classical.not_not] at hno
    cases hv : (s.inter t).mem v
    · rfl
    · have hvn := VSet.mem_lt hv
      have := hi.bit (v / 64) (v % 64) (Nat.mod_lt _ (by decide))
      rw [Nat.div_add_mod, hv, interWs, wd_zipWith _ (by decide) (by rw [hs.1, ht.1]), hno _ (div_lt_words hvn)] at this
      simp at this

/-- **`setword2 != 0`**: the cell is not inside the row. -/
theorem orAcc_notsub {ws gs : List (BitVec 64)} {s t : VSet n} (hs : Rep n ws s) (ht : Rep n gs t) :
    orAcc (fun i => wd ws i &&& ~~~ wd gs i) 0 (Graphs.words n) ≠ 0 ↔ ¬ s.subset t = true := by
  rw [orAcc_ne_zero, ← hs.subset_iff ht]
  constructor
  · rintro ⟨k, hk, hne⟩ hall; exact hne (hall k hk)
  · intro h; refine Classical.byContradiction fun hno => h fun k hk => ?_
    simp only [not_exists, not_and, Classical.not_not] at hno
    exact hno k hk

/-! ### 3c. The count loops -/

/-- One `v1` round. -/
def bumpStep (ctx : Ctx n) (lab startArr : Array Nat) (workset : VSet n) (v2 : Nat) (bucket : Array Nat) (v1 : Nat) :
    Array Nat :=
  if ¬ workset.interIsEmpty ctx.g[lab[startArr[v1]!]!]! ∧ ¬ workset.subset ctx.g[lab[startArr[v1]!]!]! then
    (bucket.set! v1 (bucket[v1]! + 1)).set! v2 (bucket[v2]! + 1)
  else bucket

theorem bestcellRow_eq_foldl (ctx : Ctx n) (lab startArr : Array Nat) (workset : VSet n) (v2 : Nat) :
    ∀ (L : List Nat) (bucket : Array Nat),
      bestcellRow ctx lab startArr workset v2 L bucket = L.foldl (bumpStep ctx lab startArr workset v2) bucket
  | [], _ => rfl
  | v1 :: L, bucket => by
    rw [bestcellRow, List.foldl_cons, bumpStep]
    split <;> exact bestcellRow_eq_foldl ctx lab startArr workset v2 L _

/-- One `v2` round. -/
def rowStep (ctx : Ctx n) (lab ptn : Array Nat) (level : Nat) (startArr : Array Nat) (bucket : Array Nat) (v2 : Nat) :
    Array Nat :=
  (List.range v2).foldl
    (bumpStep ctx lab startArr (worksetOf n lab startArr[v2]! (cellEnd ptn level startArr[v2]!)) v2) bucket

theorem bestcellRows_eq_foldl (ctx : Ctx n) (lab ptn : Array Nat) (level : Nat) (startArr : Array Nat) :
    ∀ (L : List Nat) (bucket : Array Nat),
      bestcellRows ctx lab ptn level startArr L bucket = L.foldl (rowStep ctx lab ptn level startArr) bucket
  | [], _ => rfl
  | v2 :: L, bucket => by
    rw [bestcellRows, List.foldl_cons, rowStep, bestcellRow_eq_foldl]
    exact bestcellRows_eq_foldl ctx lab ptn level startArr L _

/-- `range' 1 k` grows by one at the end: the C's `++v2`, `++v1`, `++i`. -/
theorem range'_one_succ (k : Nat) : List.range' 1 (k + 1) = List.range' 1 k ++ [k + 1] := by
  rw [List.range'_1_concat]; rw [Nat.add_comm 1 k]

/-! ### 4. The first-maximum scan -/

/-- One round of `if (bucket[i] > v2) { v1 = i; v2 = bucket[i]; }`. -/
def amStep (bucket : Array Nat) (s : Nat × Nat) (i : Nat) : Nat × Nat :=
  if bucket[i]! > s.2 then (i, bucket[i]!) else s

theorem argmaxLoop_eq_foldl (bucket : Array Nat) :
    ∀ (L : List Nat) (v1 v2 : Nat), argmaxLoop bucket L v1 v2 = (L.foldl (amStep bucket) (v1, v2)).1
  | [], _, _ => rfl
  | i :: L, v1, v2 => by
    rw [argmaxLoop, List.foldl_cons, amStep]
    split <;> exact argmaxLoop_eq_foldl bucket L _ _

/-- **Hex's `bestcell` as the C's loops.** -/
theorem bestcell_eq (ctx : Ctx n) (lab ptn : Array Nat) (level : Nat) :
    bestcell ctx lab ptn level =
      let st := starts (cells ptn level n)
      if st.length = 0 then n
      else
        let startArr := st.toArray
        let bucket := (List.range' 1 (st.length - 1)).foldl (rowStep ctx lab ptn level startArr)
          (Array.replicate st.length 0)
        startArr[((List.range' 1 (st.length - 1)).foldl (amStep bucket) (0, bucket[0]!)).1]! := by
  unfold bestcell starts
  generalize ((cells ptn level n).filter fun (c1, c2) => c1 ≠ c2).map (·.1) = st
  by_cases h : st.length = 0
  · simp [h]
  · simp only [h, beq_iff_eq, if_false]
    rw [bestcellRows_eq_foldl, argmaxLoop_eq_foldl]

/-! ### `targetcell` and `maketargetcell` -/

/-- `targetcell`'s last branch, `for (i = 0; i < n && ptn[i] <= level; ++i) {}`, from `i` with `fuel`. -/
def scanOpen (ptn : Array Nat) (level n : Nat) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i => if i < n ∧ ¬ ptn[i]! > level then scanOpen ptn level n f (i + 1) else i

/-- The C's return `i == n ? 0 : i`. -/
def openResult (ptn : Array Nat) (level n : Nat) : Nat :=
  let i := scanOpen ptn level n n 0
  if i = n then 0 else i

theorem scanOpen_find {ptn : Array Nat} {level n : Nat} (hs : ptn.size = n) :
    ∀ F c, c ≤ n → n ≤ F + c →
      (match (cells.go ptn level n F c).find? (fun (c1, c2) => c1 ≠ c2) with
        | some (c1, _) => c1 | none => 0) =
      (let i := scanOpen ptn level n F c; if i = n then 0 else i)
  | 0, c, h1, h2 => by
    have : c = n := by omega
    subst this; simp [cells_go_nil (Nat.lt_irrefl _), scanOpen]
  | F + 1, c, h1, h2 => by
    by_cases hc : c < n
    · rw [cells_go_cons hc, scanOpen]
      have hiff := cellEnd_eq_self_iff (ptn := ptn) (level := level) (i := c) (by omega)
      by_cases ho : ptn[c]! > level
      · have hne : c ≠ cellEnd ptn level c := fun e => (hiff.mp e.symm) ho
        simp [hne, ho, show c ≠ n by omega]
      · have he := hiff.mpr ho
        simp only [List.find?_cons, he, ne_eq, not_true_eq_false, decide_false, hc, ho, not_false_eq_true,
          and_self, if_true]
        rw [he] at *
        exact scanOpen_find hs F (c + 1) (by omega) (by omega)
    · have : c = n := by omega
      subst this; simp [cells_go_nil (Nat.lt_irrefl _), scanOpen]

/-- **`targetcell`'s last branch** is Hex's. -/
theorem openResult_eq {ptn : Array Nat} {level n : Nat} (hs : ptn.size = n) :
    openResult ptn level n =
      match (cells ptn level n).find? (fun (c1, c2) => c1 ≠ c2) with
      | some (c1, _) => c1 | none => 0 :=
  (scanOpen_find hs n 0 (Nat.zero_le _) (by omega)).symm

/-- With a nonsingleton cell, Hex's `targetcell` (at `level ≤ tcLevel`) starts a nonsingleton cell. -/
theorem targetcell_open' {ctx : Ctx n} {lab ptn : Array Nat} {level tcLevel : Nat} {hint : Int}
    (h : ptn[targetcell ctx lab ptn level tcLevel hint]! > level) (hs : targetcell ctx lab ptn level tcLevel hint < ptn.size) :
    cellEnd ptn level (targetcell ctx lab ptn level tcLevel hint + 1) =
      cellEnd ptn level (targetcell ctx lab ptn level tcLevel hint) :=
  (cellEnd_succ_of_open hs h).symm

/-- `maketargetcell`'s `tcell` loop `for (k = i; k <= j; ++k) ADDELEMENT(tcell, lab[k])` is Hex's `worksetOf`. -/
theorem tcell_eq (n : Nat) (lab : Array Nat) (i j : Nat) : wsUpTo n lab i (j + 1 - i) = worksetOf n lab i j := rfl

end LvccNautyProofs

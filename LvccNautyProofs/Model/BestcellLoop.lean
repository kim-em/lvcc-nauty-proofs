/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Bestcell
import LvccNautyProofs.Model.Fmperm
import LvccNautyProofs.Model.SetLoop
import LvccNautyProofs.Model.OrbjoinLoop

/-!
# `bestcell`'s, `targetcell`'s and `maketargetcell`'s loops, on their ghost state

For the C-side proofs, in the shape of `CheapLoop`. Premises: `ptn.size = n`
and `ptn[n-1] <= level` (`PtnClosed`). Bestcell's loops, numbered as in
`Bestcell`:

1. The cell walk, ghost `(done, rest, F, i)` and `workperm`'s cells `wp`:
   `BsInv` (`StartsInv`, with `workperm[0 .. nnt-1]` the starts recorded,
   each an open entry, and `nnt ≤ i`); measure `n - i`. `BsInv.closed`,
   `BsInv.open`, `BsInv.exit`. Its inner `while (ptn[i] > level) ++i`,
   ghost `i`: `RunInv`; measure `cellEnd i₀ - i`.
2. `for (i = nnt; --i >= 0;) bucket[i] = 0`: `ZeroFrom.round` (`Fmperm`),
   then `ZeroFrom.intArr`.
3. The row loop, ghost `(bucket, v2)`: `RowInv`; measure `nnt - v2`. Its
   `do` loop adding the cell's vertices, ghost `i` (after `++i`): `WsInv`;
   measure `cellEnd lo - i`. The `v1` loop, ghost `(bucket, v1)`: `ColInv`;
   measure `v2 - v1`. The two accumulators, ghost `i` (before `--i`):
   `AccInv`; measure `i`. `bump_test` is the `if`. `Bnd` bounds every count
   by `v2 ≤ nnt ≤ n`, so `++bucket[v]` stays in `int`.
4. The first-maximum scan, ghost `((v1, v2), i)`: `AmInv`; measure `nnt - i`.

`targetcell`'s last branch, ghost `i`: `ScInv'`; `maketargetcell`'s `j`
walk: `JRun`; its `tcell` loop, ghost `k`: `TcInv`.
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

variable {n : Nat}

/-! ### 1. The cell walk -/

/-- The inner `while (ptn[i] > level) ++i` from the open entry `i₀`. -/
structure RunInv (ptn : Array Nat) (level i₀ i : Nat) : Prop where
  ge : i₀ ≤ i
  le : i ≤ cellEnd ptn level i₀
  ends : cellEnd ptn level i = cellEnd ptn level i₀

theorem RunInv.start (ptn : Array Nat) (level i₀ : Nat) : RunInv ptn level i₀ i₀ :=
  ⟨Nat.le_refl _, le_cellEnd ptn level i₀, rfl⟩

/-- The read `ptn[i]` is in the array. -/
theorem RunInv.read_lt {ptn : Array Nat} {level i₀ i : Nat} (hend : ptn[ptn.size - 1]! ≤ level)
    (hi₀ : i₀ < ptn.size) (h : RunInv ptn level i₀ i) : i < ptn.size :=
  Nat.lt_of_le_of_lt h.le (cellEnd_lt hend hi₀)

/-- `ptn[i] > level`: `++i`, and `cellEnd i₀ - i` decreases. -/
theorem RunInv.cont {ptn : Array Nat} {level i₀ i : Nat} (hs : i < ptn.size) (h : RunInv ptn level i₀ i)
    (ho : ptn[i]! > level) : RunInv ptn level i₀ (i + 1) ∧ cellEnd ptn level i₀ - (i + 1) < cellEnd ptn level i₀ - i := by
  have e := cellEnd_succ_of_open hs ho
  have := le_cellEnd ptn level (i + 1)
  have h2 := h.ends
  rw [e] at h2
  exact ⟨⟨by have := h.ge; omega, by omega, h2⟩, by omega⟩

/-- `ptn[i] <= level`: `i` is the cell's end. -/
theorem RunInv.stop {ptn : Array Nat} {level i₀ i : Nat} (hs : i < ptn.size) (h : RunInv ptn level i₀ i)
    (hc : ¬ ptn[i]! > level) : i = cellEnd ptn level i₀ := by
  rw [← h.ends, cellEnd_of_closed hs hc]

/-- The cell walk's invariant, with `workperm`'s cells `wp`. -/
structure BsInv (ptn : Array Nat) (level n : Nat) (done rest : List (Nat × Nat)) (F i : Nat) (wp : List Int) :
    Prop where
  inv : StartsInv ptn level n done rest F i
  cnt : (starts done).length ≤ i
  i_le : i ≤ n
  len : n ≤ wp.length
  wcells : ∀ k, k < (starts done).length → wp.getD k 0 = ((starts done).getD k 0 : Int)
  opens : ∀ c ∈ starts done, c < n ∧ ptn[c]! > level

theorem BsInv.start (ptn : Array Nat) (level : Nat) {wp : List Int} (hl : n ≤ wp.length) :
    BsInv ptn level n [] (cells ptn level n) n 0 wp :=
  ⟨StartsInv.start ptn level n, by simp [starts_nil], Nat.zero_le _, hl, fun k hk => by simp [starts_nil] at hk,
    fun c hc => by simp [starts_nil] at hc⟩

theorem BsInv.next_le {ptn : Array Nat} {level : Nat} (hs : ptn.size = n) (hend : ptn[n - 1]! ≤ level) {i : Nat}
    (hi : i < n) : cellEnd ptn level i + 1 ≤ n := by
  have := cellEnd_lt (level := level) (i := i) (by rw [hs]; exact hend) (by omega); omega

/-- A singleton cell: nothing recorded, `++i`; `n - i` decreases. -/
theorem BsInv.closed {ptn : Array Nat} {level : Nat} {done rest : List (Nat × Nat)} {F i : Nat} {wp : List Int}
    (h : BsInv ptn level n done rest F i wp) (hs : ptn.size = n) (hend : ptn[n - 1]! ≤ level) (hi : i < n)
    (hc : ¬ ptn[i]! > level) :
    (∃ rest', BsInv ptn level n (done ++ [(i, i)]) rest' (F - 1) (i + 1) wp) ∧ n - (i + 1) < n - i := by
  obtain ⟨rest', hinv, hst⟩ := h.inv.step hi hs
  have he := (cellEnd_eq_self_iff (by omega)).mpr hc
  rw [he] at hinv hst
  rw [if_neg hc, List.append_nil] at hst
  refine ⟨⟨rest', hinv, by rw [hst]; have := h.cnt; omega, by omega, h.len, ?_, ?_⟩, by omega⟩
  · rw [hst]; exact h.wcells
  · rw [hst]; exact h.opens

/-- An open cell: `workperm[nnt++] = i` (the write is below `n`), the inner
walk to `cellEnd i`, `++i`; `n - i` decreases. -/
theorem BsInv.open {ptn : Array Nat} {level : Nat} {done rest : List (Nat × Nat)} {F i : Nat} {wp : List Int}
    (h : BsInv ptn level n done rest F i wp) (hs : ptn.size = n) (hend : ptn[n - 1]! ≤ level) (hi : i < n)
    (ho : ptn[i]! > level) :
    (starts done).length < n ∧
      (∃ rest', BsInv ptn level n (done ++ [(i, cellEnd ptn level i)]) rest' (F - 1) (cellEnd ptn level i + 1)
        (wp.set (starts done).length (i : Int))) ∧ n - (cellEnd ptn level i + 1) < n - i := by
  obtain ⟨rest', hinv, hst⟩ := h.inv.step hi hs
  rw [if_pos ho] at hst
  have hle := le_cellEnd ptn level i
  have hnx := BsInv.next_le hs hend hi
  have hc := h.cnt
  refine ⟨by omega, ⟨rest', hinv, by rw [hst]; simp; omega, hnx, by simp [h.len], fun k hk => ?_, ?_⟩, by omega⟩
  · rw [hst] at hk ⊢
    simp only [List.length_append, List.length_singleton] at hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases hk' : k = (starts done).length
    · subst hk'
      simp [show (starts done).length < wp.length by have := h.len; omega]
    · rw [if_neg (Ne.symm hk'), ← List.getD_eq_getElem?_getD, h.wcells k (by omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show k < (starts done).length by omega)]
  · rw [hst]
    intro c hcm
    rcases List.mem_append.mp hcm with hcm | hcm
    · exact h.opens c hcm
    · simp at hcm; subst hcm; exact ⟨hi, ho⟩

theorem BsInv.exit {ptn : Array Nat} {level : Nat} {done rest : List (Nat × Nat)} {F i : Nat} {wp : List Int}
    (h : BsInv ptn level n done rest F i wp) (hi : ¬ i < n) : done = cells ptn level n :=
  h.inv.done hi

/-! ### 2. Clearing `bucket` -/

/-- After the clearing loop: the first `k` cells represent `k` zeros. -/
theorem ZeroFrom.intArr {k : Nat} {cs : List Int} (h : ZeroFrom k cs 0) : IntArr (cs.take k) (Array.replicate k 0) := by
  refine ⟨by simp; have := h.1; omega, fun i hi => ?_⟩
  simp only [Array.size_replicate] at hi
  have := h.2 i (Nat.zero_le _) hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by have := h.1; omega)] at this
  simp only [Option.getD_some] at this
  rw [List.getElem?_take, if_pos hi, List.getElem?_eq_getElem (by have := h.1; omega), this]
  simp

/-! ### 3. The rows: counts -/

/-- The counts' bound in row `V` before column `v1`: rows above `V` untouched,
`bucket[V] ≤ v1`, and the rows below `V` at most `V` (columns done this row)
or `V - 1`. -/
def Bnd (bucket : Array Nat) (V v1 : Nat) : Prop :=
  (∀ v, V < v → bucket[v]! = 0) ∧ bucket[V]! ≤ v1 ∧ ∀ v, v < V → bucket[v]! ≤ if v < v1 then V else V - 1

theorem Bnd.le {bucket : Array Nat} {V v1 : Nat} (h : Bnd bucket V v1) (hv1 : v1 ≤ V) (v : Nat) : bucket[v]! ≤ V := by
  by_cases h1 : V < v
  · rw [h.1 v h1]; omega
  · by_cases h2 : v = V
    · subst h2; have := h.2.1; omega
    · have := h.2.2 v (by omega); split at this <;> omega

theorem replicate_zero_get (k v : Nat) : (Array.replicate k (0 : Nat))[v]! = 0 := by
  rw [getElem!_def, Array.getElem?_replicate]; by_cases h : v < k <;> simp [h]

theorem Bnd.start (k : Nat) : Bnd (Array.replicate k 0) 1 0 :=
  ⟨fun v _ => replicate_zero_get k v, Nat.le_of_eq (replicate_zero_get k 1), fun v _ => by rw [replicate_zero_get]; omega⟩

/-- The end of row `V` is the start of row `V + 1`. -/
theorem Bnd.next {bucket : Array Nat} {V : Nat} (h : Bnd bucket V V) : Bnd bucket (V + 1) 0 := by
  refine ⟨fun v hv => h.1 v (by omega), Nat.le_of_eq (h.1 _ (by omega)), fun v hv => ?_⟩
  simp only [Nat.not_lt_zero, if_false, Nat.add_sub_cancel]
  by_cases hv' : v = V
  · subst hv'; exact h.2.1
  · have := h.2.2 v (by omega); simp only [show v < V by omega, if_true] at this; exact this

/-- The C's `++bucket[v1]; ++bucket[v2]` is `bumpStep`'s update. -/
theorem bump_c (bucket : Array Nat) {v1 v2 : Nat} (hne : v1 ≠ v2) :
    let b1 := bucket.set! v1 (bucket[v1]! + 1)
    b1.set! v2 (b1[v2]! + 1) = (bucket.set! v1 (bucket[v1]! + 1)).set! v2 (bucket[v2]! + 1) := by
  simp only [getElem!_set!_ne _ _ hne]

/-- The bump keeps the bound, and each count stays at most `V` after its `++`. -/
theorem Bnd.bump {bucket : Array Nat} {V v1 : Nat} (h : Bnd bucket V v1) (hv1 : v1 < V) (hs : V < bucket.size) :
    bucket[v1]! + 1 ≤ V ∧ bucket[V]! + 1 ≤ V ∧
      Bnd ((bucket.set! v1 (bucket[v1]! + 1)).set! V (bucket[V]! + 1)) V (v1 + 1) := by
  have hb1 : bucket[v1]! ≤ V - 1 := by have := h.2.2 v1 hv1; simpa using this
  have hbV := h.2.1
  have hne : v1 ≠ V := by omega
  refine ⟨by omega, by omega, fun v hv => ?_, ?_, fun v hv => ?_⟩
  · rw [getElem!_set!_ne _ _ (by omega), getElem!_set!_ne _ _ (by omega)]; exact h.1 v hv
  · rw [getElem!_set!_self _ _ (by simp; omega)]; omega
  · rw [getElem!_set!_ne _ _ (by omega)]
    by_cases hvv : v = v1
    · subst hvv; rw [getElem!_set!_self _ _ (by omega)]; simp only [show v < v + 1 by omega, if_true]; omega
    · rw [getElem!_set!_ne _ _ (Ne.symm hvv)]
      have := h.2.2 v hv
      by_cases hl : v < v1
      · simp only [hl, if_true] at this; simp only [show v < v1 + 1 by omega, if_true]; exact this
      · simp only [hl, if_false] at this; split <;> omega

/-- No bump: the bound at the next column. -/
theorem Bnd.skip {bucket : Array Nat} {V v1 : Nat} (h : Bnd bucket V v1) : Bnd bucket V (v1 + 1) := by
  refine ⟨h.1, by have := h.2.1; omega, fun v hv => ?_⟩
  have := h.2.2 v hv
  split at this
  · simp only [show v < v1 + 1 by omega, if_true]; exact this
  · split <;> omega

/-! ### 3. The rows: the column loop -/

theorem bumpStep_size (ctx : Ctx n) (lab startArr : Array Nat) (ws : VSet n) (v2 : Nat) (bucket : Array Nat) (v1 : Nat) :
    (bumpStep ctx lab startArr ws v2 bucket v1).size = bucket.size := by
  unfold bumpStep; split <;> simp

/-- At the head of `for (v1 = 0; v1 < v2; ++v1)`, from `bucket₀`. -/
structure ColInv (ctx : Ctx n) (lab startArr : Array Nat) (ws : VSet n) (v2 nnt : Nat) (bucket₀ bucket : Array Nat)
    (v1 : Nat) : Prop where
  b_eq : bucket = (List.range v1).foldl (bumpStep ctx lab startArr ws v2) bucket₀
  v1_le : v1 ≤ v2
  size : bucket.size = nnt
  bnd : Bnd bucket v2 v1

/-- The `if (setword1 != 0 && setword2 != 0)` test, on represented sets. -/
theorem bump_test {ws gs : List (BitVec 64)} {s t : VSet n} (hs : Rep n ws s) (ht : Rep n gs t) :
    (orAcc (fun i => wd ws i &&& wd gs i) 0 (Graphs.words n) ≠ 0 ∧
      orAcc (fun i => wd ws i &&& ~~~ wd gs i) 0 (Graphs.words n) ≠ 0) ↔
      (¬ s.interIsEmpty t = true ∧ ¬ s.subset t = true) := by
  rw [orAcc_inter hs ht, orAcc_notsub hs ht]

/-- A column that bumps (the test holds), with each `++` bounded; `v2 - v1` decreases. -/
theorem ColInv.bump {ctx : Ctx n} {lab startArr : Array Nat} {ws : VSet n} {v2 nnt : Nat} {bucket₀ bucket : Array Nat}
    {v1 : Nat} (h : ColInv ctx lab startArr ws v2 nnt bucket₀ bucket v1) (hv1 : v1 < v2) (hv2 : v2 < nnt)
    (ht : ¬ ws.interIsEmpty ctx.g[lab[startArr[v1]!]!]! = true ∧ ¬ ws.subset ctx.g[lab[startArr[v1]!]!]! = true) :
    bucket[v1]! + 1 ≤ v2 ∧ bucket[v2]! + 1 ≤ v2 ∧
      ColInv ctx lab startArr ws v2 nnt bucket₀ ((bucket.set! v1 (bucket[v1]! + 1)).set! v2 (bucket[v2]! + 1)) (v1 + 1) ∧
      v2 - (v1 + 1) < v2 - v1 := by
  obtain ⟨h1, h2, h3⟩ := h.bnd.bump hv1 (by rw [h.size]; exact hv2)
  refine ⟨h1, h2, ⟨?_, hv1, by simp [h.size], h3⟩, by omega⟩
  rw [List.range_succ, List.foldl_append, ← h.b_eq]
  simp [bumpStep, ht]

/-- A column that does not bump; `v2 - v1` decreases. -/
theorem ColInv.skip {ctx : Ctx n} {lab startArr : Array Nat} {ws : VSet n} {v2 nnt : Nat} {bucket₀ bucket : Array Nat}
    {v1 : Nat} (h : ColInv ctx lab startArr ws v2 nnt bucket₀ bucket v1) (hv1 : v1 < v2)
    (ht : ¬ (¬ ws.interIsEmpty ctx.g[lab[startArr[v1]!]!]! = true ∧ ¬ ws.subset ctx.g[lab[startArr[v1]!]!]! = true)) :
    ColInv ctx lab startArr ws v2 nnt bucket₀ bucket (v1 + 1) ∧ v2 - (v1 + 1) < v2 - v1 := by
  refine ⟨⟨?_, hv1, h.size, h.bnd.skip⟩, by omega⟩
  rw [List.range_succ, List.foldl_append, ← h.b_eq]
  simp only [List.foldl_cons, List.foldl_nil, bumpStep]
  rw [if_neg ht]

/-! ### 3. The rows: the two accumulators -/

/-- Before `--i` in `for (i = m; --i >= 0;)`: the accumulators over words `i ..< M`. -/
structure AccInv (f1 f2 : Nat → BitVec 64) (M i : Nat) (a1 a2 : BitVec 64) : Prop where
  a1_eq : a1 = orAcc f1 i M
  a2_eq : a2 = orAcc f2 i M
  i_le : i ≤ M

theorem AccInv.start (f1 f2 : Nat → BitVec 64) (M : Nat) : AccInv f1 f2 M M 0 0 :=
  ⟨(orAcc_top f1 M).symm, (orAcc_top f2 M).symm, Nat.le_refl _⟩

/-- `--i >= 0`: word `i - 1` or-ed in; `i` decreases. -/
theorem AccInv.step {f1 f2 : Nat → BitVec 64} {M i : Nat} {a1 a2 : BitVec 64} (h : AccInv f1 f2 M i a1 a2) (hi : 0 < i) :
    i - 1 < M ∧ AccInv f1 f2 M (i - 1) (a1 ||| f1 (i - 1)) (a2 ||| f2 (i - 1)) ∧ i - 1 < i := by
  have := h.i_le
  refine ⟨by omega, ⟨?_, ?_, by omega⟩, by omega⟩
  · rw [orAcc_step f1 hi this, h.a1_eq]
  · rw [orAcc_step f2 hi this, h.a2_eq]

theorem AccInv.exit {f1 f2 : Nat → BitVec 64} {M i : Nat} {a1 a2 : BitVec 64} (h : AccInv f1 f2 M i a1 a2)
    (hi : ¬ 0 < i) : a1 = orAcc f1 0 M ∧ a2 = orAcc f2 0 M := by
  rw [show i = 0 by omega] at h; exact ⟨h.a1_eq, h.a2_eq⟩

/-! ### 3. The rows: the cell's vertices -/

/-- Before `++i` in the `do` loop from `i = lo - 1`, `k` vertices added. -/
structure WsInv (ptn lab : Array Nat) (level lo k : Nat) (ws : VSet n) : Prop where
  ws_eq : ws = wsUpTo n lab lo k
  room : lo + k ≤ cellEnd ptn level lo

theorem WsInv.start (ptn lab : Array Nat) (level lo : Nat) : WsInv (n := n) ptn lab level lo 0 VSet.empty :=
  ⟨rfl, by have := le_cellEnd ptn level lo; omega⟩

/-- The body `++i; ADDELEMENT(workset, lab[i])` at `i = lo + k` (below `n`), then the test
`ptn[i] > level`, which holds iff `lo + k` is inside the cell. -/
theorem WsInv.body {ptn lab : Array Nat} {level lo k : Nat} {ws : VSet n} (hs : ptn.size = n)
    (hend : ptn[n - 1]! ≤ level) (hlo : lo < n) (ho : ptn[lo]! > level) (h : WsInv ptn lab level lo k ws) :
    lo + k < n ∧ ws.insert lab[lo + k]! = wsUpTo n lab lo (k + 1) ∧
      (ptn[lo + k]! > level ↔ lo + k < cellEnd ptn level lo) := by
  have hend' : ptn[ptn.size - 1]! ≤ level := by rw [hs]; exact hend
  have hE := cellEnd_lt hend' (show lo < ptn.size by omega)
  have hr := h.room
  refine ⟨by omega, by rw [wsUpTo_succ, h.ws_eq], ?_⟩
  by_cases hk : k = 0
  · subst hk
    have hne : cellEnd ptn level lo ≠ lo := fun e => ((cellEnd_eq_self_iff (by omega)).mp e) ho
    have := le_cellEnd ptn level lo
    simp only [Nat.add_zero]
    exact ⟨fun _ => by omega, fun _ => ho⟩
  · exact min_loop_test hend' (by omega) ho (by omega) hr

/-- The test holds: `k + 1` added, room left; the measure `cellEnd lo + 1 - (lo + k)` decreases. -/
theorem WsInv.cont {ptn lab : Array Nat} {level lo k : Nat} {ws : VSet n} (h : WsInv ptn lab level lo k ws)
    (hlt : lo + k < cellEnd ptn level lo) :
    WsInv ptn lab level lo (k + 1) (ws.insert lab[lo + k]!) ∧
      cellEnd ptn level lo + 1 - (lo + (k + 1)) < cellEnd ptn level lo + 1 - (lo + k) :=
  ⟨⟨by rw [wsUpTo_succ, h.ws_eq], by omega⟩, by omega⟩

/-- The test fails: the set is Hex's `worksetOf`. -/
theorem WsInv.stop {ptn lab : Array Nat} {level lo k : Nat} {ws : VSet n} (h : WsInv ptn lab level lo k ws)
    (hge : ¬ lo + k < cellEnd ptn level lo) :
    ws.insert lab[lo + k]! = worksetOf n lab lo (cellEnd ptn level lo) := by
  have hr := h.room
  rw [h.ws_eq, ← wsUpTo_succ, ← wsUpTo_cell, show k + 1 = cellEnd ptn level lo + 1 - lo by omega]

/-! ### 3. The row loop -/

/-- At the head of `for (v2 = 1; v2 < nnt; ++v2)`. -/
structure RowInv (ctx : Ctx n) (lab ptn : Array Nat) (level : Nat) (startArr : Array Nat) (nnt : Nat)
    (bucket : Array Nat) (v2 : Nat) : Prop where
  b_eq : bucket = (List.range' 1 (v2 - 1)).foldl (rowStep ctx lab ptn level startArr) (Array.replicate nnt 0)
  v2_ge : 1 ≤ v2
  v2_le : v2 ≤ nnt
  size : bucket.size = nnt
  bnd : Bnd bucket v2 0

theorem RowInv.start (ctx : Ctx n) (lab ptn : Array Nat) (level : Nat) (startArr : Array Nat) {nnt : Nat}
    (hn : 0 < nnt) : RowInv ctx lab ptn level startArr nnt (Array.replicate nnt 0) 1 :=
  ⟨rfl, Nat.le_refl _, hn, by simp, Bnd.start nnt⟩

/-- Row `v2`'s column loop starts. -/
theorem RowInv.cols {ctx : Ctx n} {lab ptn : Array Nat} {level : Nat} {startArr : Array Nat} {nnt : Nat}
    {bucket : Array Nat} {v2 : Nat} (h : RowInv ctx lab ptn level startArr nnt bucket v2) (ws : VSet n) :
    ColInv ctx lab startArr ws v2 nnt bucket bucket 0 :=
  ⟨rfl, Nat.zero_le _, h.size, h.bnd⟩

/-- The column loop ends (`v1 == v2`) on row `v2`'s workset: the row invariant at
`v2 + 1`, and `nnt - v2` decreases. -/
theorem RowInv.step {ctx : Ctx n} {lab ptn : Array Nat} {level : Nat} {startArr : Array Nat} {nnt : Nat}
    {bucket bucket' : Array Nat} {v2 v1 : Nat} (h : RowInv ctx lab ptn level startArr nnt bucket v2) (hv2 : v2 < nnt)
    (hc : ColInv ctx lab startArr (worksetOf n lab startArr[v2]! (cellEnd ptn level startArr[v2]!)) v2 nnt bucket
      bucket' v1) (hv1 : ¬ v1 < v2) :
    RowInv ctx lab ptn level startArr nnt bucket' (v2 + 1) ∧ nnt - (v2 + 1) < nnt - v2 := by
  have he : v1 = v2 := by have := hc.v1_le; omega
  subst he
  refine ⟨⟨?_, by omega, hv2, hc.size, hc.bnd.next⟩, by omega⟩
  rw [hc.b_eq, show v1 + 1 - 1 = (v1 - 1) + 1 by have := h.v2_ge; omega, range'_one_succ,
    List.foldl_append, ← h.b_eq, show v1 - 1 + 1 = v1 by have := h.v2_ge; omega]
  rfl

theorem RowInv.exit {ctx : Ctx n} {lab ptn : Array Nat} {level : Nat} {startArr : Array Nat} {nnt : Nat}
    {bucket : Array Nat} {v2 : Nat} (h : RowInv ctx lab ptn level startArr nnt bucket v2) (hv2 : ¬ v2 < nnt) :
    bucket = (List.range' 1 (nnt - 1)).foldl (rowStep ctx lab ptn level startArr) (Array.replicate nnt 0) := by
  rw [h.b_eq, show v2 = nnt by have := h.v2_le; omega]

/-! ### 4. The first-maximum scan -/

/-- At the head of `for (i = 1; i < nnt; ++i)`, `s = (v1, v2)`. -/
structure AmInv (bucket : Array Nat) (nnt : Nat) (s : Nat × Nat) (i : Nat) : Prop where
  s_eq : s = (List.range' 1 (i - 1)).foldl (amStep bucket) (0, bucket[0]!)
  i_ge : 1 ≤ i
  i_le : i ≤ nnt

theorem AmInv.start (bucket : Array Nat) {nnt : Nat} (hn : 0 < nnt) : AmInv bucket nnt (0, bucket[0]!) 1 :=
  ⟨rfl, Nat.le_refl _, hn⟩

theorem AmInv.step {bucket : Array Nat} {nnt : Nat} {s : Nat × Nat} {i : Nat} (h : AmInv bucket nnt s i) (hi : i < nnt) :
    AmInv bucket nnt (amStep bucket s i) (i + 1) ∧ nnt - (i + 1) < nnt - i := by
  refine ⟨⟨?_, by omega, hi⟩, by omega⟩
  rw [show i + 1 - 1 = (i - 1) + 1 by have := h.i_ge; omega, range'_one_succ, List.foldl_append, ← h.s_eq,
    show i - 1 + 1 = i by have := h.i_ge; omega]
  rfl

theorem AmInv.exit {bucket : Array Nat} {nnt : Nat} {s : Nat × Nat} {i : Nat} (h : AmInv bucket nnt s i)
    (hi : ¬ i < nnt) : s = (List.range' 1 (nnt - 1)).foldl (amStep bucket) (0, bucket[0]!) := by
  rw [h.s_eq, show i = nnt by have := h.i_le; omega]

/-- The scan's index stays below `nnt` (the read `workperm[v1]`). -/
theorem amStep_fst_lt (bucket : Array Nat) {nnt : Nat} :
    ∀ (L : List Nat) (s : Nat × Nat), s.1 < nnt → (∀ i ∈ L, i < nnt) → (L.foldl (amStep bucket) s).1 < nnt
  | [], _, h, _ => h
  | i :: L, s, h, hL => by
    rw [List.foldl_cons]
    apply amStep_fst_lt bucket L _ _ fun j hj => hL j (List.mem_cons_of_mem _ hj)
    unfold amStep; split
    · exact hL i (List.mem_cons_self ..)
    · exact h

/-! ### `targetcell`'s last branch and `maketargetcell` -/

/-- At the head of `for (i = 0; i < n && ptn[i] <= level; ++i)`. -/
structure OpInv (ptn : Array Nat) (level n : Nat) (F i : Nat) : Prop where
  rest : scanOpen ptn level n F i = scanOpen ptn level n n 0
  fuel : n ≤ F + i
  i_le : i ≤ n

theorem OpInv.start (ptn : Array Nat) (level n : Nat) : OpInv ptn level n n 0 := ⟨rfl, by omega, Nat.zero_le _⟩

theorem OpInv.step {ptn : Array Nat} {level n F i : Nat} (h : OpInv ptn level n F i) (hi : i < n)
    (hc : ¬ ptn[i]! > level) : OpInv ptn level n (F - 1) (i + 1) ∧ n - (i + 1) < n - i := by
  have := h.fuel
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by omega⟩
  refine ⟨⟨?_, by omega, hi⟩, by omega⟩
  rw [← h.rest, scanOpen, if_pos ⟨hi, hc⟩, Nat.add_sub_cancel]

/-- The test fails: the C's `i` is the scan's value. -/
theorem OpInv.exit {ptn : Array Nat} {level n F i : Nat} (h : OpInv ptn level n F i)
    (hx : ¬ (i < n ∧ ¬ ptn[i]! > level)) : scanOpen ptn level n n 0 = i := by
  rw [← h.rest]
  cases F with
  | zero => rfl
  | succ F => rw [scanOpen, if_neg hx]

/-- `maketargetcell`'s `for (j = i + 1; ptn[j] > level; ++j)` from the open start `i`. -/
theorem jrun_start {ptn : Array Nat} {level i : Nat} : RunInv ptn level (i + 1) (i + 1) := RunInv.start ptn level (i + 1)

/-- At the head of `for (k = i; k <= j; ++k) ADDELEMENT(tcell, lab[k])`. -/
structure TcInv (lab : Array Nat) (i j k : Nat) (ws : VSet n) : Prop where
  ws_eq : ws = wsUpTo n lab i (k - i)
  ge : i ≤ k
  le : k ≤ j + 1

theorem TcInv.start (lab : Array Nat) {i j : Nat} (hij : i ≤ j) : TcInv (n := n) lab i j i VSet.empty :=
  ⟨by simp [wsUpTo_zero], Nat.le_refl _, by omega⟩

theorem TcInv.step {lab : Array Nat} {i j k : Nat} {ws : VSet n} (h : TcInv lab i j k ws) (hk : k ≤ j) :
    TcInv lab i j (k + 1) (ws.insert lab[k]!) ∧ j + 1 - (k + 1) < j + 1 - k := by
  refine ⟨⟨?_, by have := h.ge; omega, by omega⟩, by omega⟩
  rw [show k + 1 - i = (k - i) + 1 by have := h.ge; omega, wsUpTo_succ, h.ws_eq,
    show i + (k - i) = k by have := h.ge; omega]

theorem TcInv.exit {lab : Array Nat} {i j k : Nat} {ws : VSet n} (h : TcInv lab i j k ws) (hk : ¬ k ≤ j) :
    ws = worksetOf n lab i j := by
  rw [h.ws_eq, show k = j + 1 by have := h.le; omega, tcell_eq]

end LvccNautyProofs

/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.SetOps

/-!
# `EMPTYSET0`'s loop and `ADDELEMENT0`'s cell, on their ghost state

```c
for (es_ = (setword*)(setadd)+(m); es_ > (setword*)(setadd);) *--es_=0;
```

Ghost `j` (`es_ = setadd + j`): `EmptyInv ws cur j` says the words are
`zeroFrom ws j`; measure `j`. `EmptyInv.start` (`j = M`), `EmptyInv.step`
(`*--es_ = 0` writes word `j - 1`), `EmptyInv.exit` (`j = 0`: the empty set).

`ADDELEMENT0(set, pos)` reads and writes word `pos / 64`, inside the set
(`addEl_word_lt`).
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

/-- At the head of `EMPTYSET0`'s loop. -/
structure EmptyInv (ws cur : List (BitVec 64)) (j : Nat) : Prop where
  cur_eq : cur = zeroFrom ws j
  j_le : j ≤ ws.length

theorem EmptyInv.start (ws : List (BitVec 64)) : EmptyInv ws ws ws.length :=
  ⟨(zeroFrom_length_eq ws).symm, Nat.le_refl _⟩

theorem EmptyInv.length {ws cur : List (BitVec 64)} {j : Nat} (h : EmptyInv ws cur j) : cur.length = ws.length := by
  rw [h.cur_eq, zeroFrom_length]

/-- `es_ > setadd`: `*--es_ = 0` writes word `j - 1` (inside the set), and `j` decreases. -/
theorem EmptyInv.step {ws cur : List (BitVec 64)} {j : Nat} (h : EmptyInv ws cur j) (hj : 0 < j) :
    j - 1 < cur.length ∧ EmptyInv ws (cur.set (j - 1) 0) (j - 1) ∧ j - 1 < j := by
  have := h.j_le
  refine ⟨by rw [h.length]; omega, ⟨?_, by omega⟩, by omega⟩
  rw [zeroFrom_step ws (by omega) hj, h.cur_eq]

/-- `es_ == setadd`: the empty set. -/
theorem EmptyInv.exit {n : Nat} {ws cur : List (BitVec 64)} {j : Nat} (hl : ws.length = Graphs.words n)
    (h : EmptyInv ws cur j) (hj : ¬ 0 < j) : Rep n cur VSet.empty := by
  rw [h.cur_eq, show j = 0 by omega, zeroFrom_zero hl]
  exact rep_empty n

/-- `ADDELEMENT0(set, pos)` for `pos < n`: word `pos / 64` is inside the set. -/
theorem addEl_word_lt {n : Nat} {ws : List (BitVec 64)} {s : VSet n} (h : Rep n ws s) {v : Nat} (hv : v < n) :
    v / 64 < ws.length := by
  rw [h.1]; unfold Graphs.words; omega

theorem addEl_length (ws : List (BitVec 64)) (v : Nat) : (addEl ws v).length = ws.length := by
  simp [addEl]

end LvccNautyProofs

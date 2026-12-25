/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Bridge.Graph

/-!
# nauty's packed sets as HexGraphIso's vertex sets

nauty keeps a set of vertices of an `n`-vertex graph as `m = ⌈n/64⌉`
`setword`s (`unsigned long`, 64 bits), with vertex `v` at word `v / 64` and at
bit `63 - v % 64` counting from the least significant bit (`bit[v % 64]`,
MSB first). HexGraphIso's `VSet n` keeps one in 63-bit limbs, LSB first, but
its interface is membership only (`VSet.mem`, `VSet.ext`). So a C set
represents a `VSet` when the two have the same members.

The second half shows that the rows of the input graph, as the driver reads
them (`Graphs.Graph.word`), represent the rows HexGraphIso's search starts
from (`rowsOf`, of the one-colour graph).
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

/-- Membership of vertex `v` in a C set given as its words. Words past the end
read as empty. -/
def wmem (ws : List (BitVec 64)) (v : Nat) : Bool :=
  (ws.getD (v / 64) 0).getLsbD (63 - v % 64)

/-- The C set `ws` (of `words n` words) represents the vertex set `s`. -/
def Rep (n : Nat) (ws : List (BitVec 64)) (s : VSet n) : Prop :=
  ws.length = Graphs.words n ∧ ∀ v, wmem ws v = s.mem v

/-- A C set represents at most one vertex set. -/
theorem Rep.unique {n : Nat} {ws : List (BitVec 64)} {s t : VSet n}
    (hs : Rep n ws s) (ht : Rep n ws t) : s = t :=
  VSet.ext fun v => by rw [← hs.2 v, ← ht.2 v]

/-- No vertex at or above `n` is in a represented set: the C invariant that
the bits past `n` in the last word are clear. -/
theorem Rep.wmem_ge {n : Nat} {ws : List (BitVec 64)} {s : VSet n}
    (h : Rep n ws s) {v : Nat} (hv : n ≤ v) : wmem ws v = false := by
  rw [h.2 v]
  cases hm : s.mem v
  · rfl
  · exact absurd (VSet.mem_lt hm) (by omega)

/-! ## The bits of a word built by `Graphs.Graph.word` -/

/-- The bits of a fold that ORs in single bits. -/
theorem getLsbD_foldl_or {α : Type} (l : List α) (P : α → Bool) (e : α → Nat)
    (w : BitVec 64) (b : Nat) :
    (l.foldl (fun w j => if P j then w ||| BitVec.twoPow 64 (e j) else w) w).getLsbD b =
      (w.getLsbD b || l.any fun j => P j && decide (e j < 64) && decide (e j = b)) := by
  induction l generalizing w with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    by_cases hP : P j
    · simp only [hP, ite_true, BitVec.getLsbD_or, BitVec.getLsbD_twoPow, Bool.true_and]
      cases w.getLsbD b <;> cases l.any (fun j => P j && decide (e j < 64) && decide (e j = b)) <;>
        simp [Bool.or_comm]
    · simp [hP]

theorem words_pos {n : Nat} : 0 < Graphs.words n := by
  unfold Graphs.words; omega

theorem div_lt_words {n v : Nat} (hv : v < n) : v / 64 < Graphs.words n := by
  unfold Graphs.words; omega

/-- Row `i` of `G` as the driver's `words n` setwords. -/
def row {n : Nat} (G : Graphs.Graph n) (i : Fin n) : List (BitVec 64) :=
  (List.range (Graphs.words n)).map (G.word i)

theorem wmem_row {n : Nat} (G : Graphs.Graph n) (i : Fin n) (v : Nat) :
    wmem (row G i) v = if h : v < n then G.adj i ⟨v, h⟩ else false := by
  unfold wmem row
  by_cases hk : v / 64 < Graphs.words n
  · have hk' : v / 64 < (row G i).length := by simpa [row] using hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk),
      Option.getD_some, List.getElem_map, List.getElem_range]
    unfold Graphs.Graph.word
    have h0 : (0 : BitVec 64).getLsbD (63 - v % 64) = false := by simp
    rw [getLsbD_foldl_or, h0, Bool.false_or]
    by_cases hv : v < n
    · simp only [hv, ↓reduceDIte]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq]
      constructor
      · rintro ⟨j, ⟨⟨hadj, hk'⟩, _⟩, he⟩
        have hj : j.val = v := by omega
        have : j = ⟨v, hv⟩ := Fin.ext hj
        subst this; exact hadj
      · intro hadj
        exact ⟨⟨v, hv⟩, ⟨⟨hadj, rfl⟩, by omega⟩, rfl⟩
    · simp only [hv, ↓reduceDIte]
      apply Bool.eq_false_iff.mpr
      simp only [ne_eq, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq, not_exists, not_and]
      rintro j ⟨⟨_, hk'⟩, _⟩ he
      have : j.val = v := by have := j.isLt; omega
      exact hv (this ▸ j.isLt)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hk),
      Option.getD_none]
    have h0 : (0 : BitVec 64).getLsbD (63 - v % 64) = false := by simp
    rw [h0]
    have hv : ¬ v < n := fun hv => hk (div_lt_words hv)
    simp only [hv, ↓reduceDIte]

/-- **The input rows.** Row `i` of `G`, as the driver reads it, represents row
`i` of the graph HexGraphIso's search runs on. -/
theorem rep_row {n : Nat} (G : Graphs.Graph n) (h : 0 < n) (i : Fin n) :
    Rep n (row G i) ((rowsOf ((toHex G).singleColor h))[i.val]!) := by
  refine ⟨by simp [row], fun v => ?_⟩
  rw [wmem_row]
  have hi : i.val < (rowsOf ((toHex G).singleColor h)).size := by simp [rowsOf]
  rw [getElem!_pos (rowsOf ((toHex G).singleColor h)) i.val hi]
  simp only [rowsOf, List.getElem_toArray, List.getElem_map, List.getElem_range]
  rw [mem_rowOf]
  by_cases hv : v < n
  · simp only [hv, i.isLt, and_self, ↓reduceDIte]
    simp [Hex.Graph.singleColor]
  · simp only [hv, and_false, ↓reduceDIte]

end LvccNautyProofs

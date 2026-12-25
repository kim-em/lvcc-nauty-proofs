/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Search.Loops

/-!
# `firstterminal` (nauty.c:867-888) as HexGraphIso's `firstterminal`

```c
stats->maxlevel = level;
gca_first = allsamelevel = eqlev_first = level;
firstcode[level+1] = 077777;
firsttc[level+1] = -1;
for (i = 0; i < n; ++i) firstlab[i] = lab[i];
if (getcanon)
{
    canonlevel = eqlev_canon = gca_canon = level;
    comp_canon = 0;
    samerows = 0;
    for (i = 0; i < n; ++i) canonlab[i] = lab[i];
    for (i = 0; i <= level; ++i) canoncode[i] = firstcode[i];
    canoncode[level+1] = 077777;
    stats->canupdates = 1;
}
```

The arrays it writes, as C cell lists: `firstcode` and `firsttc` get one
cell each (`List.set`); `firstlab` and `canonlab` become `lab`'s `n` cells;
`canoncode` becomes `firstcode`'s first `level + 1` cells, the sentinel,
then its own cells from `level + 2` (`cCanoncode`). On the represented
state these are Hex's `firstterminal`'s fields (`firstterminal_model`); the
scalars are the same assignments (`firstterminal_scalars`).
-/

set_option linter.deprecated false

namespace LvccNautyProofs.Search

open Hex.GraphIso.Nauty

variable {n : Nat} {κ : Type}

/-- nauty's `077777` as a cell. -/
def sentinelC : Int := 0o77777

theorem codeSentinel_cast : ((codeSentinel : Nat) : Int) = sentinelC := rfl

/-- `canoncode`'s cells after nauty.c:883-884, from the cells of `firstcode`
(`fcs`, before or after line 873: they agree below `level + 1`) and of
`canoncode` (`ccs`). -/
def cCanoncode (level : Nat) (fcs ccs : List Int) : List Int :=
  fcs.take (level + 1) ++ sentinelC :: ccs.drop (level + 2)

/-- Hex's `firstterminal`, field by field. -/
theorem firstterminal_fields (level : Nat) (st : SearchState n κ) :
    let ft := firstterminal level st
    ft.firstcode = st.firstcode.set! (level + 1) codeSentinel ∧
    ft.firsttc = st.firsttc.set! (level + 1) (-1) ∧
    ft.firstlab = st.lab ∧ ft.canonlab = st.lab ∧
    ft.canoncode = ((List.range (level + 1)).foldl (copyAt (st.firstcode.set! (level + 1) codeSentinel))
        st.canoncode).set! (level + 1) codeSentinel ∧
    ft = { st with
      maxlevel := level, gcaFirst := level, allsamelevel := level, eqlevFirst := level,
      firstcode := ft.firstcode, firsttc := ft.firsttc, firstlab := st.lab,
      canonlevel := level, eqlevCanon := Int.ofNat level, gcaCanon := level, compCanon := 0, samerows := 0,
      canonlab := st.lab, canupdates := 1, canoncode := ft.canoncode } := by
  unfold firstterminal
  simp only [Id.run_bind, Id.run_pure]
  rw [forIn_range_eq]
  refine ⟨trivial, trivial, trivial, trivial, ?_, trivial⟩
  exact congrArg (·.set! (level + 1) codeSentinel)
    (forIn_yield_eq_foldl (List.range (level + 1)) st.canoncode
      (fun i r => r.set! i ((st.firstcode.set! (level + 1) codeSentinel)[i]!)))

/-- Setting one cell keeps the representation. -/
theorem IntArr.set {cs : List Int} {a : Array Nat} (h : IntArr cs a) (i v : Nat) (hi : i < a.size) :
    IntArr (cs.set i v) (a.set! i v) := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  have hj' : j < a.size := by simpa using hj
  rw [List.getElem?_set]
  by_cases hij : i = j
  · subst hij
    simp [h.1, hi]
  · rw [if_neg hij, h.2 j hj']
    simp [Array.set!, Array.setIfInBounds, hi, Array.getElem_set, hij]

/-- **`firstterminal`'s arrays**: the C cell lists represent Hex's fields. -/
theorem firstterminal_model (level : Nat) (st : SearchState n κ) {fcs ccs labcs : List Int}
    (hf : IntArr fcs st.firstcode) (hc : IntArr ccs st.canoncode) (hl : IntArr labcs st.lab)
    (hlev : level + 2 ≤ st.firstcode.size) (hcsz : st.canoncode.size = st.firstcode.size) :
    let ft := firstterminal level st
    IntArr (fcs.set (level + 1) sentinelC) ft.firstcode ∧
    IntArr (cCanoncode level fcs ccs) ft.canoncode ∧
    IntArr labcs ft.firstlab ∧ IntArr labcs ft.canonlab := by
  obtain ⟨h1, -, h3, h4, h5, -⟩ := firstterminal_fields level st
  refine ⟨?_, ?_, by rw [h3]; exact hl, by rw [h4]; exact hl⟩
  · rw [h1]; exact IntArr.set hf (level + 1) codeSentinel (by omega)
  · rw [h5]
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [cCanoncode, List.length_append, List.length_take, List.length_cons, List.length_drop,
        Array.size_set!, foldl_copyAt_size, hf.1, hc.1]
      omega
    · have hj' : j < st.canoncode.size := by simpa [foldl_copyAt_size] using hj
      have hget := foldl_copyAt_get (st.firstcode.set! (level + 1) codeSentinel) (level + 1) st.canoncode j
      rw [← getElem!_pos _ j hj]
      simp only [cCanoncode]
      rcases Nat.lt_trichotomy j (level + 1) with hlt | heq | hgt
      · rw [List.getElem?_append_left (by simp [hf.1]; omega), List.getElem?_take, if_pos hlt,
          hf.2 j (by omega), Array.getElem!_set!_ne _ _ _ _ (by omega), hget, if_pos ⟨hlt, hj'⟩,
          Array.getElem!_set!_ne _ _ _ _ (by omega), getElem!_pos _ j (by omega)]
      · subst heq
        rw [List.getElem?_append_right (by simp [hf.1]; omega),
          Array.getElem!_set!_self _ _ _ (by rw [foldl_copyAt_size]; omega)]
        simp [hf.1, show min (level + 1) st.firstcode.size = level + 1 by omega, codeSentinel_cast]
      · rw [List.getElem?_append_right (by simp [hf.1]; omega), Array.getElem!_set!_ne _ _ _ _ (by omega),
          hget, if_neg (by omega), getElem!_pos _ j hj']
        have hlen : (fcs.take (level + 1)).length = level + 1 := by simp [hf.1]; omega
        rw [hlen, show j - (level + 1) = (j - (level + 2)) + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_drop, show level + 2 + (j - (level + 2)) = j by omega, hc.2 j hj']

/-! ### The C copy loops' invariants

nauty.c:876 and 883 copy `lab` into `firstlab` and `canonlab`, and 884 copies
`firstcode` into `canoncode`, one cell per pass. After `i` passes the target
holds the source's first `i` cells and its own from `i` (`cCopyPrefix`); a
pass is one `List.set` (`cCopyPrefix_succ`); the source is a separate block,
so it reads as before. -/

/-- The target's cells after `i` passes of `for (j = 0; j < ..; ++j) dst[j] = src[j];`. -/
def cCopyPrefix (src dst : List Int) (i : Nat) : List Int := src.take i ++ dst.drop i

theorem cCopyPrefix_zero (src dst : List Int) : cCopyPrefix src dst 0 = dst := by simp [cCopyPrefix]

theorem cCopyPrefix_length {src dst : List Int} {i : Nat} (hi : i ≤ src.length) :
    (cCopyPrefix src dst i).length = max i dst.length := by
  simp only [cCopyPrefix, List.length_append, List.length_take, List.length_drop]
  omega

/-- The full copy is the source. -/
theorem cCopyPrefix_full {src dst : List Int} (h : dst.length = src.length) :
    cCopyPrefix src dst src.length = src := by
  simp [cCopyPrefix, ← h, List.take_of_length_le (Nat.le_of_eq h.symm)]

/-- **A pass**: the next cell set to the source's. -/
theorem cCopyPrefix_succ {src dst : List Int} {i : Nat} (hs : i < src.length) (hd : i < dst.length) :
    cCopyPrefix src dst (i + 1) = (cCopyPrefix src dst i).set i src[i] := by
  unfold cCopyPrefix
  apply List.ext_getElem
  · simp only [List.length_append, List.length_take, List.length_drop, List.length_set]
    omega
  · intro j h1 h2
    simp only [List.length_append, List.length_take, List.length_drop, List.length_set] at h1 h2
    rw [List.getElem_set]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, List.getElem_append_left (by simp; omega), List.getElem_take]
    · rw [if_neg hij]
      by_cases hj : j < i
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_take, List.getElem_take]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega),
          List.getElem_drop, List.getElem_drop]
        congr 1
        simp only [List.length_take]
        omega

/-- The cell at the pass's index is still the target's own. -/
theorem cCopyPrefix_get {src dst : List Int} {i : Nat} (hs : i ≤ src.length) (hd : i < dst.length) :
    (cCopyPrefix src dst i)[i]'(by rw [cCopyPrefix_length hs]; omega) = dst[i] := by
  rw [show (cCopyPrefix src dst i)[i]'(by rw [cCopyPrefix_length hs]; omega) =
      (dst.drop i)[0]'(by simp; omega) from by
    simp only [cCopyPrefix]
    rw [List.getElem_append_right (by simp; omega)]
    congr 1; simp; omega]
  simp

/-- **`canoncode` after 884-885**: `level + 1` passes copying `firstcode`,
then the sentinel at `level + 1`. -/
theorem cCopyPrefix_canoncode {level : Nat} {fcs ccs : List Int} (hf : level + 1 ≤ fcs.length)
    (hc : level + 1 < ccs.length) :
    (cCopyPrefix fcs ccs (level + 1)).set (level + 1) sentinelC = cCanoncode level fcs ccs := by
  unfold cCopyPrefix cCanoncode
  apply List.ext_getElem
  · simp only [List.length_set, List.length_append, List.length_take, List.length_drop,
      List.length_cons]
    omega
  · intro j h1 h2
    simp only [List.length_set, List.length_append, List.length_take, List.length_drop] at h1
    rw [List.getElem_set]
    by_cases hij : level + 1 = j
    · subst hij
      rw [if_pos rfl, List.getElem_append_right (by simp; omega)]
      simp only [List.length_take, show min (level + 1) fcs.length = level + 1 by omega, Nat.sub_self,
        List.getElem_cons_zero]
    · rw [if_neg hij]
      by_cases hj : j < level + 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega),
          List.getElem_drop]
        simp only [List.length_take, show min (level + 1) fcs.length = level + 1 by omega]
        rw [List.getElem_cons, dif_neg (by omega), List.getElem_drop]
        congr 1; omega

/-- `cCanoncode` reads `firstcode` only below `level + 1`, so line 873's store
does not change it. -/
theorem cCanoncode_set (level : Nat) (fcs ccs : List Int) (v : Int) :
    cCanoncode level (fcs.set (level + 1) v) ccs = cCanoncode level fcs ccs := by
  simp only [cCanoncode]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.length_take, List.length_set] at h1
    rw [List.getElem_take, List.getElem_take, List.getElem_set, if_neg (by omega)]

end LvccNautyProofs.Search

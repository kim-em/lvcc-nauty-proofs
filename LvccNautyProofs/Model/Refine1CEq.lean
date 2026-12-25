/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Model.Refine1C
import LvccNautyProofs.Model.RefineCEq

/-!
# `refine1C` is `refineC` with `m = 1`

`refine1C_eq_refineC`: on any data, `refine1C` computes what `refineC` with
`m = 1` computes, the one-word sets read as one-word lists (`emb`, `gEmb`).
With `refineC_eq` this gives `refine1C_eq`: for `n ≤ 64`, naugraph.c's
`refine1` computes HexGraphIso's `refine`.
-/

namespace LvccNautyProofs

open TrackerTheorems Hex.GraphIso.Nauty

namespace RefineModel
theorem bit1C_eq (v : Nat) : bit1C v = if v < 64 then bitC v else 0 := by
  rw [bit1C, bitTab, List.getD_eq_getElem?_getD]
  by_cases h : v < 64 <;> simp [h]

theorem getD_single_div (a : BitVec 64) (v : Nat) :
    [a].getD (v / 64) 0 = if v < 64 then a else 0 := by
  split
  · rw [Nat.div_eq_of_lt (by omega)]; rfl
  · have : 1 ≤ v / 64 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

theorem isElt_single (a : BitVec 64) (v : Nat) : isElt [a] v = isElt1 a v := by
  rw [isElt, isElt1, getD_single_div, bit1C_eq]
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
  · simp

theorem addElt_single (a : BitVec 64) (v : Nat) : addElt [a] v = [addElt1 a v] := by
  rw [addElt, addElt1, getD_single_div, bit1C_eq]
  split
  · rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; rfl
  · have : 1 ≤ v / 64 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    rw [List.set_eq_of_length_le (by simp; omega)]; simp

theorem delElt_single (a : BitVec 64) (v : Nat) : delElt [a] v = [delElt1 a v] := by
  rw [delElt, delElt1, getD_single_div, bit1C_eq]
  split
  · rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; rfl
  · have : 1 ≤ v / 64 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    rw [List.set_eq_of_length_le (by simp; omega)]
    have : ~~~(0 : BitVec 64) = BitVec.allOnes 64 := by simp
    rw [this, BitVec.and_allOnes]

/-- The `refine` state of a `refine1` state: `active` and `workset0` as one-word sets. -/
def emb (s : CSt1) : CSt :=
  { lab := s.lab, ptn := s.ptn, active := [s.active], numcells := s.numcells, count := s.count,
    workperm := s.workperm, bucket := s.bucket, workset := [s.workset0], longcode := s.longcode,
    hint := s.hint, maxpos := s.maxpos }

/-- The `m = 1` graph as `refine` sees it: each row its one word. -/
def gEmb (g : List (BitVec 64)) : List (List (BitVec 64)) := g.map fun w => [w]

theorem rowC_gEmb_getD (g : List (BitVec 64)) (v k : Nat) :
    (rowC (gEmb g) v).getD k 0 = [row1 g v].getD k 0 := by
  rw [rowC, row1, gEmb]
  by_cases hv : v < g.length
  · rw [List.getD_eq_getElem?_getD (l := g.map _), List.getElem?_map, List.getElem?_eq_getElem hv,
      List.getD_eq_getElem?_getD (l := g), List.getElem?_eq_getElem hv]; rfl
  · rw [List.getD_eq_getElem?_getD (l := g.map _), List.getElem?_map, List.getElem?_eq_none (by omega),
      List.getD_eq_getElem?_getD (l := g), List.getElem?_eq_none (by omega)]
    cases k <;> rfl

theorem isElt_congr {a b : List (BitVec 64)} (h : ∀ k, a.getD k 0 = b.getD k 0) (v : Nat) :
    isElt a v = isElt b v := by rw [isElt, isElt, h]

theorem isElt_rowC_gEmb (g : List (BitVec 64)) (v u : Nat) :
    isElt (rowC (gEmb g) v) u = isElt1 (row1 g v) u := by
  rw [isElt_congr (rowC_gEmb_getD g v), isElt_single]

theorem swapC_eq {gp : List (BitVec 64)} {w : BitVec 64} (hgp : ∀ u, isElt gp u = isElt1 w u) :
    ∀ f lab c1 c2, swapC gp f lab c1 c2 = swap1C w f lab c1 c2
  | 0, _, _, _ => rfl
  | f + 1, lab, c1, c2 => by
    rw [swapC, swap1C]
    simp only [hgp]
    split
    · split
      · exact swapC_eq hgp f _ _ _
      · exact swapC_eq hgp f _ _ _
    · rfl

theorem trivSplitC_emb (level cell1 cell2 : Nat) (c1 c2 : Int) (s : CSt1) :
    trivSplitC level cell1 cell2 c1 c2 (emb s) = emb (trivSplit1C level cell1 cell2 c1 c2 s) := by
  unfold trivSplitC trivSplit1C
  by_cases h1 : c2 ≥ cell1 ∧ c1 ≤ cell2
  · rw [ite_eq_left h1, ite_eq_left h1]
    dsimp only [emb]
    rw [isElt_single]
    by_cases h2 : isElt1 s.active cell1 = true ∨ c2 - cell1 ≥ cell2 - c1
    · rw [ite_eq_left h2, ite_eq_left h2, addElt_single]
      by_cases h3 : c1 = cell2 <;> simp [h3]
    · rw [ite_eq_right h2, ite_eq_right h2, addElt_single]
      by_cases h3 : c2 = cell1 <;> simp [h3]
  · rw [ite_eq_right h1, ite_eq_right h1]

theorem trivCellC_emb (level : Nat) {gp : List (BitVec 64)} {w : BitVec 64}
    (hgp : ∀ u, isElt gp u = isElt1 w u) (cell1 cell2 : Nat) (s : CSt1) :
    trivCellC level gp cell1 cell2 (emb s) = emb (trivCell1C level w cell1 cell2 s) := by
  rw [trivCellC, trivCell1C, swapC_eq hgp]
  exact trivSplitC_emb level cell1 cell2 _ _ { s with lab := (swap1C w (cell2 - cell1 + 2) s.lab cell1 cell2).1 }

theorem wsBuild_single (lab : List Int) : ∀ f i (w : BitVec 64), wsBuild lab f i [w] = [ws1Build lab f i w]
  | 0, _, _ => rfl
  | f + 1, i, w => by rw [wsBuild, ws1Build, addElt_single]; exact wsBuild_single lab f _ _

theorem cntC_gEmb (g : List (BitVec 64)) (w : BitVec 64) (v : Nat) :
    cntC (gEmb g) 1 [w] v = cnt1C g w v := by
  rw [cntC, cntLoop, cntLoop, cnt1C, rowC_gEmb_getD]
  simp only [List.getD_cons_zero, Nat.zero_add]

theorem countLoop_gEmb (g : List (BitVec 64)) (w : BitVec 64) (lab : List Int) :
    ∀ f i acc, countLoop (gEmb g) 1 [w] lab f i acc = countLoop1 g w lab f i acc
  | 0, _, _ => rfl
  | f + 1, i, (count, bucket, bmin, bmax) => by
    rw [countLoop, countLoop1, cntC_gEmb]; exact countLoop_gEmb g w lab f _ _

theorem bstepC_emb (level cell1 cell2 i c1 c2 : Nat) (maxcell : Int) (s : CSt1) :
    bstepC level cell1 cell2 i c1 c2 maxcell (emb s) = emb (bstep1C level cell1 cell2 i c1 c2 maxcell s) := by
  unfold bstepC bstep1C
  dsimp only [emb]
  by_cases h1 : ((c2 - c1 : Nat) : Int) > maxcell <;> simp only [h1, ↓reduceIte] <;>
  by_cases h2 : c1 = cell1 <;> simp only [h2, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true] <;>
  by_cases h3 : c2 - c1 = 1 <;> (try simp only [h3, ↓reduceIte]) <;>
  by_cases h4 : c2 ≤ cell2 <;> simp only [h4, ↓reduceIte, addElt_single]

theorem bscanC_emb (level cell1 cell2 : Nat) :
    ∀ f i c1 maxcell (s : CSt1), bscanC level cell1 cell2 f i c1 maxcell (emb s) =
      emb (bscan1C level cell1 cell2 f i c1 maxcell s)
  | 0, _, _, _, _ => rfl
  | f + 1, i, c1, maxcell, s => by
    rw [bscanC, bscan1C]
    show (if rd s.bucket i ≠ 0 then _ else _) = _
    split
    · simp only [bstepC_emb]; exact bscanC_emb level cell1 cell2 f _ _ _ _
    · exact bscanC_emb level cell1 cell2 f _ _ _ _

theorem fixC_emb (cell1 : Nat) (s : CSt1) : fixC cell1 (emb s) = emb (fix1C cell1 s) := by
  unfold fixC fix1C
  dsimp only [emb]
  simp only [isElt_single, addElt_single, delElt_single]
  by_cases h : isElt1 s.active cell1 = false <;> simp only [h, ↓reduceIte] <;> rfl

theorem countPassC_emb (g : List (BitVec 64)) (cell1 cell2 : Nat) (s : CSt1) :
    countPassC (gEmb g) 1 cell1 cell2 (emb s) =
      (emb (countPass1C g cell1 cell2 s).1, (countPass1C g cell1 cell2 s).2) := by
  unfold countPassC countPass1C
  dsimp only [emb]
  rw [cntC_gEmb, countLoop_gEmb]

theorem redistC_emb (cell1 cell2 : Nat) (s : CSt1) : redistC cell1 cell2 (emb s) = emb (redist1C cell1 cell2 s) :=
  rfl

theorem ntCellC_emb (g : List (BitVec 64)) (level cell1 cell2 : Nat) (s : CSt1) :
    ntCellC (gEmb g) 1 level cell1 cell2 (emb s) = emb (ntCell1C g level cell1 cell2 s) := by
  unfold ntCellC ntCell1C
  simp only [countPassC_emb]
  split
  · rfl
  · rw [bscanC_emb, redistC_emb, fixC_emb]

theorem walkC_emb (n level : Nat) {body : Nat → Nat → CSt → CSt} {body1 : Nat → Nat → CSt1 → CSt1}
    (hb : ∀ c1 c2 s, body c1 c2 (emb s) = emb (body1 c1 c2 s)) :
    ∀ f c (s : CSt1), walkC n level body f c (emb s) = emb (walk1C n level body1 f c s)
  | 0, _, _ => rfl
  | f + 1, c, s => by
    rw [walkC, walk1C]
    show (if c < n then _ else _) = _
    split
    · show (if c = scanEnd s.ptn level (n - c) c then _ else _) =
        emb (if c = scanEnd s.ptn level (n - c) c then _ else _)
      by_cases h : c = scanEnd s.ptn level (n - c) c
      · rw [ite_eq_left h, ite_eq_left h]; exact walkC_emb n level hb f _ _
      · rw [ite_eq_right h, ite_eq_right h, hb]; exact walkC_emb n level hb f _ _
    · rfl

theorem pickC_emb (s : CSt1) : pickC 1 (emb s) = pick1C s := by
  unfold pickC pick1C
  dsimp only [emb]
  simp only [isElt_single]

theorem stepC_emb (g : List (BitVec 64)) (n level split1 : Nat) (s : CSt1) :
    stepC (gEmb g) 1 n level split1 (emb s) = emb (step1C g n level split1 s) := by
  unfold stepC step1C
  dsimp only [emb]
  rw [delElt_single]
  split
  · exact walkC_emb n level (fun c1 c2 s' => trivCellC_emb level (isElt_rowC_gEmb g (rd s.lab split1).toNat) c1 c2 s')
      n 0 { s with active := delElt1 s.active split1,
                   longcode := mash s.longcode (split1 + scanEnd s.ptn level (n - split1) split1) }
  · rw [List.replicate_one, wsBuild_single]
    exact walkC_emb n level (fun c1 c2 s' => ntCellC_emb g level c1 c2 s') n 0
      { s with active := delElt1 s.active split1,
               workset0 := ws1Build s.lab (scanEnd s.ptn level (n - split1) split1 + 1 - split1) split1 0,
               longcode := mash (mash s.longcode (split1 + scanEnd s.ptn level (n - split1) split1))
                 (scanEnd s.ptn level (n - split1) split1 - split1 + 1) }

theorem loopC_emb (g : List (BitVec 64)) (n level : Nat) :
    ∀ f (s : CSt1), loopC (gEmb g) 1 n level f (emb s) = emb (loop1C g n level f s)
  | 0, _ => rfl
  | f + 1, s => by
    rw [loopC, loop1C, pickC_emb]
    show (if s.numcells < n then _ else _) = _
    split
    · cases pick1C s with
      | none => rfl
      | some split1 =>
        show loopC (gEmb g) 1 n level f (stepC (gEmb g) 1 n level split1 (emb s)) = _
        rw [stepC_emb]; exact loopC_emb g n level f _
    · rfl

/-- **`refine1` is `refine` with `m = 1`**, on any data: the one-word sets
as one-word lists, and `refine`'s static `workset` (which `refine1` does not
use) holding `refine1`'s `workset0`. -/
theorem refine1C_eq_refineC (g : List (BitVec 64)) (n level : Nat) (lab ptn : List Int) (numcells : Nat)
    (count : List Int) (active : BitVec 64) (workperm bucket : List Int) :
    refineC (gEmb g) 1 n level lab ptn numcells count [active] workperm bucket [0] =
      ((emb (refine1C g n level lab ptn numcells count active workperm bucket).1),
        (refine1C g n level lab ptn numcells count active workperm bucket).2) := by
  unfold refineC refine1C
  dsimp only
  have := loopC_emb g n level (4 * n + 8)
    { lab, ptn, active, numcells, count, workperm, bucket, workset0 := 0, longcode := numcells,
      hint := 0, maxpos := 0 }
  rw [emb] at this
  dsimp only at this
  rw [this]
  rfl

theorem words_of_le {n : Nat} (h : n ≤ 64) : Graphs.words n = 1 := by
  rw [Graphs.words]; have : (n - 1) / 64 = 0 := Nat.div_eq_of_lt (by omega); omega

theorem rowC_gEmb {g : List (BitVec 64)} {v : Nat} (hv : v < g.length) : rowC (gEmb g) v = [row1 g v] := by
  rw [rowC, row1, gEmb, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hv,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]; rfl

/-- **naugraph.c's `refine1` computes HexGraphIso's `refine`** for
`n ≤ 64`, under `refineC_eq`'s preconditions with the graph as `n` words
representing Hex's rows and `active` one word. -/
theorem refine1C_eq {n inf : Nat} (hn : n ≤ 64) (ctx : Ctx n) (level : Nat) (lab ptn : Array Nat)
    (active : VSet n) (numcells : Nat) (g : List (BitVec 64)) (labC ptnC : List Int) (actC : BitVec 64)
    (count workperm bucket : List Int)
    (hgl : n ≤ g.length) (hg : ∀ v, v < n → Rep n [row1 g v] ctx.g[v]!)
    (hl : IntArr labC lab) (hp : PtnArr inf ptnC ptn) (ha : Rep n [actC] active)
    (hlsz : lab.size = n) (hpsz : ptn.size = n) (hlab : ∀ i, i < n → lab[i]! < n)
    (hlast : ptn[n - 1]! ≤ level) (hlev : level < inf) (hinf : inf ≤ nautyInfinity.toNat)
    (hc : count.length = n) (hw : workperm.length = n) (hbk : bucket.length = n + 2) :
    let r := refine1C g n level labC ptnC numcells count actC workperm bucket
    let rs := refine ctx level lab ptn active numcells
    IntArr r.1.lab rs.lab ∧ PtnArr inf r.1.ptn rs.ptn ∧ Rep n [r.1.active] rs.active ∧
      r.1.numcells = rs.numcells ∧ r.2 = rs.longcode := by
  intro r rs
  have hw1 := words_of_le hn
  have h := refineC_eq ctx level lab ptn active numcells (gEmb g) labC ptnC [actC] count workperm bucket [0]
    (fun v hv => by rw [rowC_gEmb (by omega)]; exact hg v hv) hl hp ha hlsz hpsz hlab hlast hlev hinf hc hw hbk
    (by rw [hw1]; rfl)
  rw [hw1, refine1C_eq_refineC] at h
  exact h

end RefineModel

end LvccNautyProofs

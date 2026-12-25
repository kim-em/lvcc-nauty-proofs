/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import LvccNautyProofs.Bridge.Graph

/-!
# The canonical form and labelling, and the two mathematical conjuncts

`canon n G` and `labOf n G` are HexGraphIso's uncoloured canonical form and
label, carried across the bridge. These are the witnesses for the first two
conjuncts of `TrackerTheorems.NautyCanonIO.CanonStatement`:
- isomorphic exactly when the canonical forms are equal;
- the canonical form is the graph relabelled by its label.

The third conjunct, that the C program writes these, is the model's work:
it shows that the C search computes this label, so that its output is
`outOf (labOf n G) (canon n G)`.

For `n = 0`, HexGraphIso needs `0 < n`, and every graph on no vertices is
the empty one, so the form is the graph itself and the label the identity.
-/

namespace LvccNautyProofs

open TrackerTheorems

/-- The identity permutation. -/
def Graphs.Perm.id (n : Nat) : Graphs.Perm n where
  fn i := i
  inv i := i
  inv_fn _ := rfl
  fn_inv _ := rfl

/-- The canonical form of `G`. -/
def canon (n : Nat) (G : Graphs.Graph n) : Graphs.Graph n :=
  if h : 0 < n then ofHex (Hex.Graph.canon (toHex G) h) else G

/-- The canonical label of `G`: `(labOf n G).fn i` is the vertex of `G` at
position `i` of the canonical form. -/
def labOf (n : Nat) (G : Graphs.Graph n) : Graphs.Perm n :=
  if h : 0 < n then ofLabel (Hex.Graph.label (toHex G) h) else Graphs.Perm.id n

theorem graph_zero_eq (G H : Graphs.Graph 0) : G = H :=
  Graphs.Graph.ext fun i => i.elim0

/-- Conjunct 1: isomorphic exactly when the canonical forms are equal. -/
theorem canon_eq_iff_iso (n : Nat) (G H : Graphs.Graph n) :
    canon n G = canon n H ↔ Graphs.Iso G H := by
  by_cases h : 0 < n
  · simp only [canon, h, dite_true]
    rw [iso_iff_isomorphic, Hex.Graph.iso_iff_canon_eq _ _ h]
    exact ⟨ofHex_injective, congrArg ofHex⟩
  · have : n = 0 := by omega
    subst this
    exact ⟨fun _ => ⟨Graphs.Perm.id 0, graph_zero_eq _ _⟩, fun _ => graph_zero_eq _ _⟩

/-- Conjunct 2: the canonical form is the graph relabelled by its label. -/
theorem canon_eq_relabel (n : Nat) (G : Graphs.Graph n) :
    canon n G = G.relabel (labOf n G) := by
  by_cases h : 0 < n
  · simp only [canon, labOf, h, ↓reduceDIte]
    rw [← Hex.Graph.relabel_label (toHex G) h,
      ofHex_relabel _ (Hex.Graph.label (toHex G) h).get
        (ofLabel (Hex.Graph.label (toHex G) h)) (fun _ => rfl), ofHex_toHex]
  · simp only [canon, labOf, h, dite_false]
    exact Graphs.Graph.ext fun _ _ => rfl

end LvccNautyProofs

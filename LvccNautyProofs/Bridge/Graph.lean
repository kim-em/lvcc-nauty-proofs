/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0.
-/
import TrackerTheorems.Graphs
import HexGraphIso

/-!
# The bridge between lvcc's graph vocabulary and HexGraphIso's

lvcc's statement (`TrackerTheorems.Graphs`) has its own `Graph`, `Perm`,
`Graph.relabel` and `Iso`. HexGraphIso has `Hex.Graph`, `Hex.Perm`,
`Hex.GraphIso.Label` and `Hex.Graph.Isomorphic`. This file converts between
them and proves that the conversions preserve adjacency, relabelling and
isomorphism.

The conventions agree. Both `relabel`s read the adjacency of the result at
`(i, j)` from `(f i, f j)`. HexGraphIso's `Label.get i` is the old vertex at
new position `i`, nauty's `lab[i]`, and so is lvcc's `Perm.fn i`.
-/

namespace LvccNautyProofs

open TrackerTheorems

/-- Two lvcc graphs with the same adjacency are equal. -/
theorem Graphs.Graph.ext {n : Nat} {G H : Graphs.Graph n}
    (h : ∀ i j, G.adj i j = H.adj i j) : G = H := by
  cases G; cases H
  simp only [Graphs.Graph.mk.injEq]
  funext i j
  exact h i j

/-- An lvcc graph as a HexGraphIso graph. -/
def toHex {n : Nat} (G : Graphs.Graph n) : Hex.Graph n :=
  Hex.Graph.ofAdj G.adj G.symm G.loopless

/-- A HexGraphIso graph as an lvcc graph. -/
def ofHex {n : Nat} (G : Hex.Graph n) : Graphs.Graph n where
  adj := G.adj
  symm := G.adj_symm
  loopless := G.adj_self

@[simp] theorem adj_toHex {n : Nat} (G : Graphs.Graph n) (i j : Fin n) :
    (toHex G).adj i j = G.adj i j :=
  Hex.Graph.adj_ofAdj ..

@[simp] theorem adj_ofHex {n : Nat} (G : Hex.Graph n) (i j : Fin n) :
    (ofHex G).adj i j = G.adj i j :=
  rfl

@[simp] theorem ofHex_toHex {n : Nat} (G : Graphs.Graph n) : ofHex (toHex G) = G :=
  Graphs.Graph.ext fun i j => by simp

@[simp] theorem toHex_ofHex {n : Nat} (G : Hex.Graph n) : toHex (ofHex G) = G :=
  Hex.Graph.ext fun i j => by simp

theorem toHex_injective {n : Nat} {G H : Graphs.Graph n} (h : toHex G = toHex H) : G = H := by
  rw [← ofHex_toHex G, ← ofHex_toHex H, h]

theorem ofHex_injective {n : Nat} {G H : Hex.Graph n} (h : ofHex G = ofHex H) : G = H := by
  rw [← toHex_ofHex G, ← toHex_ofHex H, h]

/-- An lvcc permutation as a HexGraphIso permutation, with the same forward map. -/
def permToHex {n : Nat} (σ : Graphs.Perm n) : Hex.Perm n :=
  Hex.Perm.ofFn σ.fn
    (fun i j h => by rw [← σ.inv_fn i, ← σ.inv_fn j, h])
    (fun i => ⟨σ.inv i, σ.fn_inv i⟩)

@[simp] theorem get_permToHex {n : Nat} (σ : Graphs.Perm n) (i : Fin n) :
    (permToHex σ).get i = σ.fn i :=
  Hex.Perm.get_ofFn ..

/-- A HexGraphIso permutation as an lvcc permutation, with the same forward map. -/
def ofHexPerm {n : Nat} (p : Hex.Perm n) : Graphs.Perm n where
  fn := p.get
  inv := p.inv.get
  inv_fn := Hex.Perm.inv_get_get p
  fn_inv := Hex.Perm.get_inv_get p

/-- A canonical label as an lvcc permutation: `fn i` is the old vertex at new
position `i`, nauty's `lab[i]`. -/
def ofLabel {n : Nat} (l : Hex.GraphIso.Label n) : Graphs.Perm n :=
  ofHexPerm l.perm

@[simp] theorem fn_ofLabel {n : Nat} (l : Hex.GraphIso.Label n) (i : Fin n) :
    (ofLabel l).fn i = l.get i :=
  rfl

/-- Relabelling commutes with the conversion. -/
theorem ofHex_relabel {n : Nat} (G : Hex.Graph n) (f : Fin n → Fin n) (σ : Graphs.Perm n)
    (h : ∀ i, σ.fn i = f i) : ofHex (G.relabel f) = (ofHex G).relabel σ :=
  Graphs.Graph.ext fun i j => by simp [Graphs.Graph.relabel, h]

/-- lvcc's isomorphism is HexGraphIso's uncoloured isomorphism. lvcc's witness
`σ` (with `G.relabel σ = H`) is the inverse of HexGraphIso's forward
permutation `p`. -/
theorem iso_iff_isomorphic {n : Nat} (G H : Graphs.Graph n) :
    Graphs.Iso G H ↔ Hex.Graph.Isomorphic (toHex G) (toHex H) := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨(permToHex σ).inv, fun i j => ?_⟩
    subst hσ
    simp only [adj_toHex, Graphs.Graph.relabel]
    rw [← get_permToHex σ, ← get_permToHex σ,
      Hex.Perm.get_inv_get, Hex.Perm.get_inv_get]
  · rintro ⟨p, hp⟩
    refine ⟨ofHexPerm p.inv, Graphs.Graph.ext fun i j => ?_⟩
    have := hp (p.inv.get i) (p.inv.get j)
    simp only [Hex.Perm.get_inv_get, adj_toHex] at this
    simp only [Graphs.Graph.relabel, ofHexPerm]
    exact this.symm

end LvccNautyProofs

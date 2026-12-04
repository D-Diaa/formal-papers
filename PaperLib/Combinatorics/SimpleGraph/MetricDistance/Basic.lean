module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Metric Distance Graphs, Realized Distances, Walk Counts, and Component Isomorphisms

This module develops foundational metric-graph and simple-graph isomorphism infrastructure under
standard Lean axioms:

1. **Metric distance graphs and realized distances**: `PaperLib.SimpleGraph.metricDistGraph S d`
   on a subset `S` of a pseudometric space `E` (joining distinct points `u ≠ v` at distance `d`)
   and the realized-distance predicate `PaperLib.Set.IsRealizedDist S d`, with adjacency
   characterizations, positivity/nonpositivity simplifications, and emptiness/bot equivalences.
2. **Isometric graph isomorphisms and Euclidean scaling**:
   `PaperLib.SimpleGraph.metricDistGraphIsoOfEquiv`, `PaperLib.Isometry.metricDistGraphIso`,
   `PaperLib.IsometryEquiv.metricDistGraphIso`, and the positive-dilation automorphism
   `PaperLib.EuclideanSpace.metricDistGraphUnivIso` identifying distance-`d` and unit-distance
   graphs on `EuclideanSpace ℝ (Fin n)` for `0 < d`.
3. **Walk counts and connected-component subgraph restrictions**: `PaperLib.SimpleGraph.walkCount`,
   invariance of walk counts under graph isomorphisms (`PaperLib.SimpleGraph.Iso.walkCount_eq`),
   and restriction of graph isomorphisms to induced subgraphs on connected components
   (`PaperLib.SimpleGraph.Iso.connectedComponentSubgraphIso`).

## Main definitions

- `PaperLib.SimpleGraph.metricDistGraph`: the distance-`d` simple graph on a subset `S` of a
  pseudometric space.
- `PaperLib.Set.IsRealizedDist`: predicate asserting that `d` is realized as the distance between
  two distinct points of `S`.
- `PaperLib.SimpleGraph.metricDistGraphIsoOfEquiv`, `PaperLib.Isometry.metricDistGraphIso`,
  `PaperLib.IsometryEquiv.metricDistGraphIso`: graph isomorphisms induced by distance-preserving
  bijections and isometries.
- `PaperLib.EuclideanSpace.metricDistGraphUnivIso`: positive-dilation isomorphism between the
  distance-`d` graph and unit-distance graph on `EuclideanSpace ℝ (Fin n)`.
- `PaperLib.SimpleGraph.walkCount`: number of walks of length `l` between two vertices in a simple
  graph.
- `PaperLib.SimpleGraph.Iso.connectedComponentSubgraphIso`: restriction of a graph isomorphism to
  induced subgraphs on connected components.

## Main results

- `PaperLib.SimpleGraph.metricDistGraph_def`, `PaperLib.SimpleGraph.metricDistGraph_adj`,
  `PaperLib.SimpleGraph.metricDistGraph_adj_of_pos`,
  `PaperLib.SimpleGraph.metricDistGraph_eq_bot_of_neg`,
  `PaperLib.SimpleGraph.metricDistGraph_eq_bot_of_nonpos`,
  `PaperLib.SimpleGraph.metricDistGraph_eq_bot_of_not_isRealizedDist`,
  `PaperLib.SimpleGraph.metricDistGraph_ne_bot_iff_isRealizedDist`
- `PaperLib.Set.isRealizedDist_def`, `PaperLib.Set.isRealizedDist_iff`,
  `PaperLib.Set.isRealizedDist_mem_iff`
- `PaperLib.SimpleGraph.metricDistGraphIsoOfEquiv_apply`,
  `PaperLib.SimpleGraph.metricDistGraphIsoOfEquiv_symm_apply`,
  `PaperLib.Isometry.coe_metricDistGraphIso_apply`,
  `PaperLib.IsometryEquiv.coe_metricDistGraphIso_apply`,
  `PaperLib.EuclideanSpace.coe_metricDistGraphUnivIso_apply`,
  `PaperLib.EuclideanSpace.coe_metricDistGraphUnivIso_symm_apply`
- `PaperLib.SimpleGraph.walkCount_def`, `PaperLib.SimpleGraph.Iso.walkCount_eq`,
  `PaperLib.SimpleGraph.Iso.coe_connectedComponentSubgraphIso_apply`,
  `PaperLib.SimpleGraph.Iso.coe_connectedComponentSubgraphIso_symm_apply`

## References

- J. Matoušek, *Lectures on Discrete Geometry*, Springer, 2002,
  DOI: `10.1007/978-1-4613-0039-7`.
- P. Brass, W. O. J. Moser, and J. Pach, *Research Problems in Discrete Geometry*, Springer, 2005,
  DOI: `10.1007/0-387-29929-7`.
- P. Erdős, *On Sets of Distances of n Points*, Amer. Math. Monthly **53**(5) (1946), 248–250,
  DOI: `10.2307/2305092`.
- P. Erdős, F. Harary, and W. T. Tutte, *On the dimension of a graph*, Mathematika **12** (1965),
  118–122, DOI: `10.1112/s0025579300005222`.
-/

public section

namespace PaperLib

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### Metric distance graphs -/

section MetricDistGraph

variable {E : Type*} [PseudoMetricSpace E]

/-- The distance-`d` graph on a subset `S` of a pseudometric space `E`, joining distinct points
`u ≠ v` in `S` whose metric distance equals `d`. -/
def metricDistGraph (S : _root_.Set E) (d : ℝ) : _root_.SimpleGraph S where
  Adj u v := u ≠ v ∧ dist u.1 v.1 = d
  symm.symm _ _ h := ⟨h.1.symm, (_root_.dist_comm _ _).trans h.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `PaperLib.SimpleGraph.metricDistGraph`. -/
theorem metricDistGraph_def (S : _root_.Set E) (d : ℝ) :
    metricDistGraph S d =
      _root_.SimpleGraph.mk (fun u v : S ↦ u ≠ v ∧ dist u.1 v.1 = d)
        ⟨fun _ _ h ↦ ⟨h.1.symm, (_root_.dist_comm _ _).trans h.2⟩⟩ ⟨fun _ h ↦ h.1 rfl⟩ := by
  rfl

/-- Two points of `S` are adjacent in `PaperLib.SimpleGraph.metricDistGraph S d` iff they are
distinct and have distance `d`. -/
@[simp, grind =]
theorem metricDistGraph_adj {S : _root_.Set E} {d : ℝ} {u v : S} :
    (metricDistGraph S d).Adj u v ↔ u ≠ v ∧ dist u.1 v.1 = d :=
  Iff.rfl

/-- For positive `d`, distinctness in `PaperLib.SimpleGraph.metricDistGraph S d` is automatic from
`dist u.1 v.1 = d`. -/
theorem metricDistGraph_adj_of_pos {S : _root_.Set E} {d : ℝ} (hd : 0 < d) {u v : S} :
    (metricDistGraph S d).Adj u v ↔ dist u.1 v.1 = d := by
  rw [metricDistGraph_adj, and_iff_right_iff_imp]
  intro hdist huv
  subst huv
  rw [dist_self] at hdist
  exact hd.ne hdist

/-- In any pseudometric space, `PaperLib.SimpleGraph.metricDistGraph S d` has no edges when
`d < 0`. -/
@[simp]
theorem metricDistGraph_eq_bot_of_neg {S : _root_.Set E} {d : ℝ} (hd : d < 0) :
    metricDistGraph S d = ⊥ := by
  rw [eq_bot_iff_forall_not_adj]
  intro u v ⟨_, hdist⟩
  exact not_le_of_gt hd (hdist ▸ dist_nonneg)

end MetricDistGraph

section MetricSpace

/-- In a metric space, `PaperLib.SimpleGraph.metricDistGraph S d` has no edges when `d ≤ 0`. -/
@[simp]
theorem metricDistGraph_eq_bot_of_nonpos {E : Type*} [MetricSpace E] {S : _root_.Set E} {d : ℝ}
    (hd : d ≤ 0) : metricDistGraph S d = ⊥ := by
  rw [eq_bot_iff_forall_not_adj]
  intro u v ⟨hne, hdist⟩
  have h0 : dist u.1 v.1 = 0 := le_antisymm (hdist ▸ hd) dist_nonneg
  exact hne (Subtype.ext (dist_eq_zero.mp h0))

end MetricSpace

end SimpleGraph

namespace Set

section RealizedDist

variable {E : Type*} [PseudoMetricSpace E]

/-- A real number `d` is a realized distance of a subset `S` of a pseudometric space `E` if there
exist two distinct points in `S` at distance `d`. -/
def IsRealizedDist (S : _root_.Set E) (d : ℝ) : Prop :=
  ∃ u v : S, u ≠ v ∧ dist u.1 v.1 = d

/-- Definitional expansion of `PaperLib.Set.IsRealizedDist`. -/
theorem isRealizedDist_def (S : _root_.Set E) (d : ℝ) :
    IsRealizedDist S d = (∃ u v : S, u ≠ v ∧ dist u.1 v.1 = d) := by
  rfl

/-- Unfolding equivalence for `PaperLib.Set.IsRealizedDist`. -/
@[grind =]
theorem isRealizedDist_iff {S : _root_.Set E} {d : ℝ} :
    IsRealizedDist S d ↔ ∃ u v : S, u ≠ v ∧ dist u.1 v.1 = d :=
  Iff.rfl

/-- Ambient-element characterization of `PaperLib.Set.IsRealizedDist`. -/
theorem isRealizedDist_mem_iff {S : _root_.Set E} {d : ℝ} :
    IsRealizedDist S d ↔ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ dist x y = d := by
  rw [isRealizedDist_iff]
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, hne, hdist⟩
    exact ⟨x, hx, y, hy, fun h ↦ hne (Subtype.ext h), hdist⟩
  · rintro ⟨x, hx, y, hy, hne, hdist⟩
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h ↦ hne (congrArg Subtype.val h), hdist⟩

end RealizedDist

end Set

namespace SimpleGraph

open _root_.SimpleGraph

section RealizedDistGraph

variable {E : Type*} [PseudoMetricSpace E]

/-- If `d` is not realized by distinct points of `S`, then
`PaperLib.SimpleGraph.metricDistGraph S d` is the edgeless graph `⊥`. -/
theorem metricDistGraph_eq_bot_of_not_isRealizedDist {S : _root_.Set E} {d : ℝ}
    (h : ¬ PaperLib.Set.IsRealizedDist S d) : metricDistGraph S d = ⊥ := by
  rw [eq_bot_iff_forall_not_adj]
  intro u v hadj
  exact h ⟨u, v, hadj⟩

/-- `PaperLib.SimpleGraph.metricDistGraph S d` has an edge iff `d` is a realized distance of
`S`. -/
@[simp, grind =]
theorem metricDistGraph_ne_bot_iff_isRealizedDist {S : _root_.Set E} {d : ℝ} :
    metricDistGraph S d ≠ ⊥ ↔ PaperLib.Set.IsRealizedDist S d := by
  simp only [ne_bot_iff_exists_adj, metricDistGraph_adj, PaperLib.Set.isRealizedDist_iff]

end RealizedDistGraph

section EquivIso

/-- A bijection `e : S ≃ T` between subsets of pseudometric spaces that preserves distances induces
a graph isomorphism `metricDistGraph S d ≃g metricDistGraph T d`. -/
def metricDistGraphIsoOfEquiv {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {S : _root_.Set E} {T : _root_.Set F} (e : S ≃ T)
    (he : ∀ u v : S, dist (e u).1 (e v).1 = dist u.1 v.1) (d : ℝ) :
    metricDistGraph S d ≃g metricDistGraph T d where
  toEquiv := e
  map_rel_iff' {u v} := by
    simp only [metricDistGraph_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq, he u v]

@[simp]
theorem metricDistGraphIsoOfEquiv_apply {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {S : _root_.Set E} {T : _root_.Set F} (e : S ≃ T)
    (he : ∀ u v : S, dist (e u).1 (e v).1 = dist u.1 v.1) (d : ℝ) (u : S) :
    metricDistGraphIsoOfEquiv e he d u = e u := by
  rfl

@[simp]
theorem metricDistGraphIsoOfEquiv_symm_apply {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {S : _root_.Set E} {T : _root_.Set F} (e : S ≃ T)
    (he : ∀ u v : S, dist (e u).1 (e v).1 = dist u.1 v.1) (d : ℝ) (v : T) :
    (metricDistGraphIsoOfEquiv e he d).symm v = e.symm v := by
  rfl

end EquivIso

end SimpleGraph

/-! ### Isometric graph isomorphisms and Euclidean dilation -/

namespace Isometry

/-- Any metric isometry `f : E → F` mapping `S` onto `T` induces a graph isomorphism between
`PaperLib.SimpleGraph.metricDistGraph S d` and `PaperLib.SimpleGraph.metricDistGraph T d`. -/
noncomputable def metricDistGraphIso {E F : Type*} [MetricSpace E] [PseudoMetricSpace F]
    {f : E → F} (hf : _root_.Isometry f) {S : _root_.Set E} {T : _root_.Set F} (hST : f '' S = T)
    (d : ℝ) :
    PaperLib.SimpleGraph.metricDistGraph S d ≃g PaperLib.SimpleGraph.metricDistGraph T d :=
  PaperLib.SimpleGraph.metricDistGraphIsoOfEquiv
    ((Equiv.Set.image f S hf.injective).trans
      (Equiv.cast (congrArg (fun X : _root_.Set F ↦ ↥X) hST)))
    (fun u v ↦ by
      cases hST
      exact hf.dist_eq u.1 v.1)
    d

@[simp]
theorem coe_metricDistGraphIso_apply {E F : Type*} [MetricSpace E] [PseudoMetricSpace F]
    {f : E → F} (hf : _root_.Isometry f) {S : _root_.Set E} {T : _root_.Set F} (hST : f '' S = T)
    (d : ℝ) (u : S) :
    (metricDistGraphIso hf hST d u : F) = f u.1 := by
  cases hST
  rfl

end Isometry

namespace IsometryEquiv

/-- Any isometric equivalence `e : E ≃ᵢ F` mapping `S` onto `T` induces a graph isomorphism
between `PaperLib.SimpleGraph.metricDistGraph S d` and
`PaperLib.SimpleGraph.metricDistGraph T d`. -/
noncomputable def metricDistGraphIso {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] (e : E ≃ᵢ F) {S : _root_.Set E} {T : _root_.Set F} (hST : e '' S = T)
    (d : ℝ) :
    PaperLib.SimpleGraph.metricDistGraph S d ≃g PaperLib.SimpleGraph.metricDistGraph T d :=
  PaperLib.SimpleGraph.metricDistGraphIsoOfEquiv
    ((Equiv.Set.image e S e.injective).trans
      (Equiv.cast (congrArg (fun X : _root_.Set F ↦ ↥X) hST)))
    (fun u v ↦ by
      cases hST
      exact e.dist_eq u.1 v.1)
    d

@[simp]
theorem coe_metricDistGraphIso_apply {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] (e : E ≃ᵢ F) {S : _root_.Set E} {T : _root_.Set F} (hST : e '' S = T)
    (d : ℝ) (u : S) :
    (metricDistGraphIso e hST d u : F) = e u.1 := by
  cases hST
  rfl

end IsometryEquiv

namespace EuclideanSpace

/-- For any positive distance `0 < d`, scaling by `d⁻¹` gives a graph isomorphism between the
distance-`d` graph and the unit-distance graph on all of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def metricDistGraphUnivIso {n : ℕ} {d : ℝ} (hd : 0 < d) :
    PaperLib.SimpleGraph.metricDistGraph
        (_root_.Set.univ : _root_.Set (_root_.EuclideanSpace ℝ (Fin n))) d ≃g
      PaperLib.SimpleGraph.metricDistGraph
        (_root_.Set.univ : _root_.Set (_root_.EuclideanSpace ℝ (Fin n))) 1 where
  toFun u := ⟨d⁻¹ • u.1, _root_.Set.mem_univ _⟩
  invFun v := ⟨d • v.1, _root_.Set.mem_univ _⟩
  left_inv u := Subtype.ext (smul_inv_smul₀ hd.ne' u.1)
  right_inv v := Subtype.ext (inv_smul_smul₀ hd.ne' v.1)
  map_rel_iff' {u v} := by
    rw [PaperLib.SimpleGraph.metricDistGraph_adj_of_pos zero_lt_one,
      PaperLib.SimpleGraph.metricDistGraph_adj_of_pos hd]
    change dist (d⁻¹ • u.1) (d⁻¹ • v.1) = 1 ↔ dist u.1 v.1 = d
    rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_eq_one₀ hd.ne', eq_comm]

@[simp]
theorem coe_metricDistGraphUnivIso_apply {n : ℕ} {d : ℝ} (hd : 0 < d)
    (u : (_root_.Set.univ : _root_.Set (_root_.EuclideanSpace ℝ (Fin n)))) :
    (metricDistGraphUnivIso hd u : _root_.EuclideanSpace ℝ (Fin n)) = d⁻¹ • u.1 := by
  rfl

@[simp]
theorem coe_metricDistGraphUnivIso_symm_apply {n : ℕ} {d : ℝ} (hd : 0 < d)
    (v : (_root_.Set.univ : _root_.Set (_root_.EuclideanSpace ℝ (Fin n)))) :
    ((metricDistGraphUnivIso hd).symm v : _root_.EuclideanSpace ℝ (Fin n)) = d • v.1 := by
  rfl

end EuclideanSpace

/-! ### Walk counts and connected-component subgraph restrictions -/

namespace SimpleGraph

open _root_.SimpleGraph

section WalkCountAndComponents

/-- The number of walks of length `l` from `u` to `v` in `G`. -/
noncomputable def walkCount {V : Type*} (G : _root_.SimpleGraph V) (l : ℕ) (u v : V) : ℕ :=
  Nat.card {w : G.Walk u v // w.length = l}

/-- Definitional expansion of `PaperLib.SimpleGraph.walkCount`. -/
theorem walkCount_def {V : Type*} (G : _root_.SimpleGraph V) (l : ℕ) (u v : V) :
    walkCount G l u v = Nat.card {w : G.Walk u v // w.length = l} := by
  rfl

namespace Iso

/-- Graph isomorphisms preserve the number of walks of any fixed length between corresponding
vertices. -/
@[simp]
theorem walkCount_eq {V W : Type*} {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    (φ : G ≃g H) (l : ℕ) (u v : V) :
    walkCount H l (φ u) (φ v) = walkCount G l u v := by
  rw [walkCount_def, walkCount_def]
  refine Nat.card_congr ?_
  have hu : φ.symm.toHom (φ u) = u := φ.symm_apply_apply u
  have hv : φ.symm.toHom (φ v) = v := φ.symm_apply_apply v
  have hmap : ∀ {a b : W} (w : H.Walk a b),
      (w.map φ.symm.toHom).map φ.toHom =
        w.copy (φ.apply_symm_apply a).symm (φ.apply_symm_apply b).symm := by
    intro a b w
    induction w with
    | nil =>
      rw [Walk.map_nil, Walk.map_nil, Walk.copy_nil]
    | @cons x y z h p ih =>
      rw [Walk.map_cons, Walk.map_cons, ih, Walk.cons_copy, Walk.copy_cons, Walk.copy_cons]
  have hright : ∀ w : H.Walk (φ u) (φ v),
      ((w.map φ.symm.toHom).copy hu hv).map φ.toHom = w := by
    intro w
    rw [Walk.map_copy, hmap, Walk.copy_copy]
    exact Walk.copy_rfl_rfl w
  refine
    { toFun := fun w ↦
        ⟨(w.1.map φ.symm.toHom).copy hu hv,
          by simp only [Walk.length_copy, Walk.length_map, w.2]⟩
      invFun := fun w ↦ ⟨w.1.map φ.toHom, by simp [w.2]⟩
      left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (hright w)
      right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext <|
        Walk.map_injective_of_injective φ.injective u v (hright (w.map φ.toHom)) }

/-- An isomorphism `φ : G ≃g H` restricts to an isomorphism between the induced subgraphs on any
connected component `c` of `G` and its image `φ.connectedComponentEquiv c`. -/
def connectedComponentSubgraphIso {V W : Type*} {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (φ : G ≃g H) (c : G.ConnectedComponent) :
    G.induce {v | G.connectedComponentMk v = c} ≃g
      H.induce {w | H.connectedComponentMk w = φ.connectedComponentEquiv c} where
  toEquiv := ConnectedComponent.isoEquivSupp φ c
  map_rel_iff' {u v} := by
    dsimp [ConnectedComponent.isoEquivSupp]
    exact φ.map_adj_iff

@[simp]
theorem coe_connectedComponentSubgraphIso_apply {V W : Type*} {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (φ : G ≃g H) (c : G.ConnectedComponent)
    (v : {v | G.connectedComponentMk v = c}) :
    ((connectedComponentSubgraphIso φ c) v : W) = φ v.1 := by
  rfl

@[simp]
theorem coe_connectedComponentSubgraphIso_symm_apply {V W : Type*} {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (φ : G ≃g H) (c : G.ConnectedComponent)
    (w : {w | H.connectedComponentMk w = φ.connectedComponentEquiv c}) :
    ((connectedComponentSubgraphIso φ c).symm w : V) = φ.symm w.1 := by
  rfl

end Iso

end WalkCountAndComponents

end SimpleGraph

end PaperLib

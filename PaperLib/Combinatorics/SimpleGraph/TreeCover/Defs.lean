/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Edge-Weighted Trees, Dominating Trees, and Metric Tree Covers

This module introduces finite-weight (nonnegative symmetric) edge-weighted trees on arbitrary
vertex types, their intrinsic tree walk metrics and unique geodesic paths, dominating trees,
$(\alpha, k)$-tree covers, Ramsey $(\alpha, k)$-tree covers, star weighted trees, and basic
monotonicity, nondegeneracy, and finite-metric existence results under standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.WeightedTree`: nonnegative symmetric edge-weighted trees on a vertex
  type `V`.
- `PaperLib.SimpleGraph.WeightedTree.dist`, `PaperLib.SimpleGraph.WeightedTree.path`: intrinsic
  weighted tree distance and unique simple paths.
- `PaperLib.SimpleGraph.WeightedTree.comapEquiv`: pullback of a weighted tree along a vertex
  bijection.
- `PaperLib.SimpleGraph.WeightedTree.Dominates`, `PaperLib.SimpleGraph.starWeightedTree`,
  `PaperLib.SimpleGraph.unitStarWeightedTree`: dominating weighted trees and star tree
  constructions.
- `PaperLib.Metric.IsTreeCover`, `PaperLib.Metric.IsRamseyTreeCover`: metric tree covers and
  Ramsey tree covers.

## Main results

- `PaperLib.SimpleGraph.WeightedTree.ext`,
  `PaperLib.SimpleGraph.WeightedTree.dist_eq_path_weight`,
  `PaperLib.SimpleGraph.WeightedTree.dist_self`,
  `PaperLib.SimpleGraph.WeightedTree.dist_nonneg`,
  `PaperLib.SimpleGraph.WeightedTree.dist_symm`,
  `PaperLib.SimpleGraph.WeightedTree.dist_triangle`,
  `PaperLib.SimpleGraph.WeightedTree.dist_adj_eq`,
  `PaperLib.SimpleGraph.WeightedTree.dist_eq_add_of_mem_path`,
  `PaperLib.SimpleGraph.WeightedTree.comapEquiv_dist`: pseudometric axioms, path-splitting
  additivity, and bijection invariance.
- `PaperLib.SimpleGraph.dominates_starWeightedTree`,
  `PaperLib.SimpleGraph.starWeightedTree_dist_of_ne`,
  `PaperLib.SimpleGraph.unitStarWeightedTree_dist_of_ne_center`: star tree domination and
  distance formulas.
- `PaperLib.Metric.IsRamseyTreeCover.isTreeCover`, `PaperLib.Metric.IsTreeCover.mono`,
  `PaperLib.Metric.IsRamseyTreeCover.mono`,
  `PaperLib.Metric.IsTreeCover.one_le_of_nontrivial`,
  `PaperLib.Metric.exists_isRamseyTreeCover_of_finite`: tree cover parameter bounds and
  finite-metric existence.

## References

- Y. Bartal, *On approximating arbitrary metrices by tree metrics*, STOC 1998.
  DOI: `10.1145/276698.276725`.
- R. Krauthgamer, J. R. Lee, M. Mendel, and A. Naor, *Measured descent: a new embedding method
  for finite metrics*, Geom. Funct. Anal. 15 (2005), 839–858.
  DOI: `10.1007/s00039-005-0527-6`.
- M. Mendel and A. Naor, *Ramsey partitions and proximity data structures*, J. Eur. Math. Soc.
  9 (2007), 253–275. DOI: `10.4171/jems/79`.
- R. Diestel, *Graph Theory*, 5th ed., Springer, 2017. DOI: `10.1007/978-3-662-53622-3`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988.
  DOI: `10.1002/9781118627372`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section WeightedTreeDefs

/-- An edge-weighted tree on vertex type `V`: a tree `tree : SimpleGraph V` equipped with a
symmetric edge weight `weight : V → V → ℝ` that is nonnegative on every edge of `tree`. -/
structure WeightedTree (V : Type*) where
  /-- The underlying simple graph on `V`. -/
  tree : SimpleGraph V
  /-- The symmetric edge-weight function on pairs of vertices. -/
  weight : V → V → ℝ
  /-- Certification that `tree` is a tree (connected and acyclic). -/
  isTree : tree.IsTree
  /-- Nonnegativity of `weight` on every edge of `tree`. -/
  weight_nonneg : ∀ ⦃x y : V⦄, tree.Adj x y → 0 ≤ weight x y
  /-- Symmetry of `weight`. -/
  weight_symm : ∀ x y : V, weight x y = weight y x

namespace WeightedTree

variable {V : Type*}

/-- Extensionality for `PaperLib.SimpleGraph.WeightedTree`: two weighted trees are equal when
their underlying graphs and weight functions coincide. -/
@[ext]
theorem ext {T₁ T₂ : WeightedTree V} (ht : T₁.tree = T₂.tree) (hw : T₁.weight = T₂.weight) :
    T₁ = T₂ := by
  cases T₁; cases T₂
  simp only at ht hw
  subst ht hw
  rfl

/-- Intrinsic weighted walk distance between vertices `u` and `v` in a weighted tree `T`. -/
noncomputable def dist (T : WeightedTree V) (u v : V) : ℝ :=
  T.tree.weightedDist T.weight u v

lemma dist_def (T : WeightedTree V) (u v : V) :
    T.dist u v = T.tree.weightedDist T.weight u v := by rfl

/-- The unique simple path between `u` and `v` in `T.tree`. -/
noncomputable def path (T : WeightedTree V) (u v : V) : T.tree.Walk u v :=
  Classical.choose (T.isTree.existsUnique_path u v)

/-- `T.path u v` is a simple path. -/
theorem isPath_path (T : WeightedTree V) (u v : V) : (T.path u v).IsPath :=
  (Classical.choose_spec (T.isTree.existsUnique_path u v)).1

/-- Any simple path between `u` and `v` in `T.tree` equals `T.path u v`. -/
theorem eq_path_of_isPath (T : WeightedTree V) {u v : V} {p : T.tree.Walk u v}
    (hp : p.IsPath) : p = T.path u v :=
  (Classical.choose_spec (T.isTree.existsUnique_path u v)).2 p hp

@[simp]
theorem path_self (T : WeightedTree V) (u : V) : T.path u u = Walk.nil :=
  (T.eq_path_of_isPath Walk.IsPath.nil).symm

/-- Reversing `T.path u v` yields `T.path v u`. -/
theorem path_reverse (T : WeightedTree V) (u v : V) : (T.path u v).reverse = T.path v u :=
  T.eq_path_of_isPath (T.isPath_path u v).reverse

/-- Splitting `T.path u v` at any vertex `w` on its support recovers the concatenation of
`T.path u w` and `T.path w v`. -/
theorem path_append_of_mem_support (T : WeightedTree V) {u w v : V}
    (hw : w ∈ (T.path u v).support) :
    (T.path u w).append (T.path w v) = T.path u v := by
  classical
  have htake : (T.path u v).takeUntil w hw = T.path u w :=
    T.eq_path_of_isPath ((T.isPath_path u v).takeUntil hw)
  have hdrop : (T.path u v).dropUntil w hw = T.path w v :=
    T.eq_path_of_isPath ((T.isPath_path u v).dropUntil hw)
  rw [← htake, ← hdrop, Walk.take_spec]

/-- On a weighted tree `T`, the infimal walk distance `T.dist u v` is attained by the unique
simple path `T.path u v`. -/
theorem dist_eq_path_weight (T : WeightedTree V) (u v : V) :
    T.dist u v = (T.path u v).weight T.weight := by
  classical
  refine le_antisymm (weightedDist_le_weight T.weight_nonneg (T.path u v)) ?_
  rw [dist_def, weightedDist_def]
  refine le_csInf ⟨(T.path u v).weight T.weight, T.path u v, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩
  have hbyp : p.bypass = T.path u v := T.eq_path_of_isPath p.bypass_isPath
  simpa [hbyp] using p.weight_bypass_le T.weight_nonneg

@[simp, grind =]
theorem dist_self (T : WeightedTree V) (u : V) : T.dist u u = 0 :=
  weightedDist_self T.weight_nonneg u

/-- Tree walk distance is nonnegative. -/
theorem dist_nonneg (T : WeightedTree V) (u v : V) : 0 ≤ T.dist u v :=
  weightedDist_nonneg T.weight_nonneg u v

/-- Tree walk distance is symmetric. -/
theorem dist_symm (T : WeightedTree V) (u v : V) : T.dist u v = T.dist v u :=
  weightedDist_symm T.weight_symm u v

/-- Tree walk distance satisfies the triangle inequality. -/
theorem dist_triangle (T : WeightedTree V) (u v w : V) :
    T.dist u w ≤ T.dist u v + T.dist v w :=
  weightedDist_triangle T.isTree.connected T.weight_nonneg u v w

@[simp, grind =]
theorem dist_adj_eq (T : WeightedTree V) {u v : V} (h : T.tree.Adj u v) :
    T.dist u v = T.weight u v := by
  have hp : h.toWalk = T.path u v := T.eq_path_of_isPath (Walk.IsPath.of_adj h)
  rw [T.dist_eq_path_weight u v, ← hp]
  simp [Adj.toWalk]

/-- Path-splitting additivity: if `w` lies on the unique path between `u` and `v`, then
`T.dist u v = T.dist u w + T.dist w v`. -/
theorem dist_eq_add_of_mem_path (T : WeightedTree V) {u v w : V}
    (hw : w ∈ (T.path u v).support) :
    T.dist u v = T.dist u w + T.dist w v := by
  rw [T.dist_eq_path_weight u v, T.dist_eq_path_weight u w, T.dist_eq_path_weight w v,
    ← T.path_append_of_mem_support hw, Walk.weight_append]

/-- Pullback of a weighted tree `T : WeightedTree V` along a vertex bijection `e : X ≃ V`. -/
def comapEquiv {X V : Type*} (e : X ≃ V) (T : WeightedTree V) : WeightedTree X where
  tree := T.tree.comap e
  weight x y := T.weight (e x) (e y)
  isTree := by
    have iso : T.tree.comap e ≃g T.tree := ⟨e, Iff.rfl⟩
    exact iso.isTree_iff.mpr T.isTree
  weight_nonneg _ _ h := T.weight_nonneg h
  weight_symm x y := T.weight_symm (e x) (e y)

@[simp, grind =]
lemma comapEquiv_adj {X V : Type*} (e : X ≃ V) (T : WeightedTree V) (x y : X) :
    (T.comapEquiv e).tree.Adj x y ↔ T.tree.Adj (e x) (e y) := by rfl

@[simp, grind =]
lemma comapEquiv_weight {X V : Type*} (e : X ≃ V) (T : WeightedTree V) (x y : X) :
    (T.comapEquiv e).weight x y = T.weight (e x) (e y) := by rfl

private lemma walk_weight_map_comapEquiv {X V : Type*} (e : X ≃ V) (T : WeightedTree V) :
    ∀ {x y : X} (p : (T.comapEquiv e).tree.Walk x y),
      (p.map ⟨e, fun h ↦ h⟩).weight T.weight = p.weight (T.comapEquiv e).weight
  | _, _, .nil => rfl
  | _, _, .cons _ q => by
    rw [Walk.map_cons, Walk.weight_cons, Walk.weight_cons, walk_weight_map_comapEquiv e T q]
    rfl

@[simp, grind =]
theorem comapEquiv_dist {X V : Type*} (e : X ≃ V) (T : WeightedTree V) (x y : X) :
    (T.comapEquiv e).dist x y = T.dist (e x) (e y) := by
  let φ : (T.comapEquiv e).tree ≃g T.tree := ⟨e, Iff.rfl⟩
  have hpath : ((T.comapEquiv e).path x y).map φ.toHom = T.path (e x) (e y) :=
    T.eq_path_of_isPath (((T.comapEquiv e).isPath_path x y).map φ.injective)
  rw [(T.comapEquiv e).dist_eq_path_weight x y, T.dist_eq_path_weight (e x) (e y), ← hpath]
  exact (walk_weight_map_comapEquiv e T ((T.comapEquiv e).path x y)).symm

/-- A weighted tree `T` on `X` dominates the pseudometric `dist` on `X` if `Dist.dist x y ≤
T.dist x y` for all `x, y : X`. -/
def Dominates {X : Type*} [PseudoMetricSpace X] (T : WeightedTree X) : Prop :=
  ∀ x y : X, Dist.dist x y ≤ T.dist x y

lemma dominates_def {X : Type*} [PseudoMetricSpace X] (T : WeightedTree X) :
    T.Dominates = (∀ x y : X, Dist.dist x y ≤ T.dist x y) := by rfl

lemma dominates_iff {X : Type*} [PseudoMetricSpace X] {T : WeightedTree X} :
    T.Dominates ↔ ∀ x y : X, Dist.dist x y ≤ T.dist x y := by rfl

end WeightedTree

section StarTrees

/-- The star weighted tree on a pseudometric space `X` centered at `x₀`, with edge weights given
by `Dist.dist`. -/
def starWeightedTree {X : Type*} [PseudoMetricSpace X] (x₀ : X) :
    WeightedTree X where
  tree := starGraph x₀
  weight u v := Dist.dist u v
  isTree := isTree_starGraph x₀
  weight_nonneg _ _ _ := _root_.dist_nonneg
  weight_symm := _root_.dist_comm

@[simp, grind =]
lemma starWeightedTree_adj {X : Type*} [PseudoMetricSpace X] (x₀ u v : X) :
    (starWeightedTree x₀).tree.Adj u v ↔
      (u = x₀ ∧ v ≠ x₀) ∨ (v = x₀ ∧ u ≠ x₀) := by
  change (starGraph x₀).Adj u v ↔ _
  rw [starGraph_adj]
  constructor
  · rintro ⟨huv, rfl | rfl⟩
    · exact Or.inl ⟨rfl, huv.symm⟩
    · exact Or.inr ⟨rfl, huv⟩
  · rintro (⟨rfl, huv⟩ | ⟨rfl, huv⟩)
    · exact ⟨huv.symm, Or.inl rfl⟩
    · exact ⟨huv, Or.inr rfl⟩

@[simp, grind =]
lemma starWeightedTree_weight {X : Type*} [PseudoMetricSpace X] (x₀ u v : X) :
    (starWeightedTree x₀).weight u v = Dist.dist u v := by rfl

/-- Off-diagonal tree walk distance in `PaperLib.SimpleGraph.starWeightedTree x₀`. -/
theorem starWeightedTree_dist_of_ne {X : Type*} [PseudoMetricSpace X] (x₀ : X)
    {u v : X} (huv : u ≠ v) :
    (starWeightedTree x₀).dist u v = Dist.dist u x₀ + Dist.dist x₀ v := by
  by_cases hu : u = x₀
  · subst hu
    have hadj : (starWeightedTree u).tree.Adj u v :=
      (starWeightedTree_adj u u v).mpr (Or.inl ⟨rfl, huv.symm⟩)
    rw [(starWeightedTree u).dist_adj_eq hadj, starWeightedTree_weight,
      _root_.dist_self, zero_add]
  · by_cases hv : v = x₀
    · subst hv
      have hadj : (starWeightedTree v).tree.Adj u v :=
        (starWeightedTree_adj v u v).mpr (Or.inr ⟨rfl, huv⟩)
      rw [(starWeightedTree v).dist_adj_eq hadj, starWeightedTree_weight,
        _root_.dist_self, add_zero]
    · have h1 : (starWeightedTree x₀).tree.Adj u x₀ :=
        (starWeightedTree_adj x₀ u x₀).mpr (Or.inr ⟨rfl, hu⟩)
      have h2 : (starWeightedTree x₀).tree.Adj x₀ v :=
        (starWeightedTree_adj x₀ x₀ v).mpr (Or.inl ⟨rfl, hv⟩)
      let p : (starWeightedTree x₀).tree.Walk u v :=
        Walk.cons h1 (Walk.cons h2 Walk.nil)
      have hp : p.IsPath := by
        rw [Walk.isPath_def]
        simp [p, hu, huv, ne_comm.mp hv]
      have hpath : p = (starWeightedTree x₀).path u v :=
        (starWeightedTree x₀).eq_path_of_isPath hp
      rw [(starWeightedTree x₀).dist_eq_path_weight, ← hpath]
      simp [p]

/-- Every star weighted tree `PaperLib.SimpleGraph.starWeightedTree x₀` dominates `(X, dist)`. -/
theorem dominates_starWeightedTree {X : Type*} [PseudoMetricSpace X] (x₀ : X) :
    (starWeightedTree x₀).Dominates := by
  intro u v
  by_cases huv : u = v
  · subst huv; simp
  · rw [starWeightedTree_dist_of_ne x₀ huv]
    exact _root_.dist_triangle u x₀ v

/-- The unit-weight star weighted tree on `V` centered at `r : V` (edge weight `1` on every star
edge). -/
def unitStarWeightedTree {V : Type*} (r : V) : WeightedTree V where
  tree := starGraph r
  weight _ _ := 1
  isTree := isTree_starGraph r
  weight_nonneg _ _ _ := zero_le_one
  weight_symm _ _ := rfl

@[simp, grind =]
lemma unitStarWeightedTree_adj {V : Type*} (r u v : V) :
    (unitStarWeightedTree r).tree.Adj u v ↔
      (u = r ∧ v ≠ r) ∨ (v = r ∧ u ≠ r) := by
  change (starGraph r).Adj u v ↔ _
  rw [starGraph_adj]
  constructor
  · rintro ⟨huv, rfl | rfl⟩
    · exact Or.inl ⟨rfl, huv.symm⟩
    · exact Or.inr ⟨rfl, huv⟩
  · rintro (⟨rfl, huv⟩ | ⟨rfl, huv⟩)
    · exact ⟨huv.symm, Or.inl rfl⟩
    · exact ⟨huv, Or.inr rfl⟩

@[simp, grind =]
lemma unitStarWeightedTree_weight {V : Type*} (r u v : V) :
    (unitStarWeightedTree r).weight u v = 1 := by rfl

/-- Distance between two distinct non-center leaves in `PaperLib.SimpleGraph.unitStarWeightedTree r`
equals `2`. -/
theorem unitStarWeightedTree_dist_of_ne_center {V : Type*} (r : V) {u v : V}
    (huv : u ≠ v) (hu : u ≠ r) (hv : v ≠ r) :
    (unitStarWeightedTree r).dist u v = 2 := by
  have h1 : (unitStarWeightedTree r).tree.Adj u r :=
    (unitStarWeightedTree_adj r u r).mpr (Or.inr ⟨rfl, hu⟩)
  have h2 : (unitStarWeightedTree r).tree.Adj r v :=
    (unitStarWeightedTree_adj r r v).mpr (Or.inl ⟨rfl, hv⟩)
  let p : (unitStarWeightedTree r).tree.Walk u v :=
    Walk.cons h1 (Walk.cons h2 Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hu, huv, ne_comm.mp hv]
  have hpath : p = (unitStarWeightedTree r).path u v :=
    (unitStarWeightedTree r).eq_path_of_isPath hp
  rw [(unitStarWeightedTree r).dist_eq_path_weight, ← hpath]
  simp [p]
  norm_num

end StarTrees

end WeightedTreeDefs

end PaperLib.SimpleGraph

namespace PaperLib.Metric

open _root_.Metric

section TreeCovers

/-- A family `T : Fin k → PaperLib.SimpleGraph.WeightedTree X` is an `(α, k)`-tree cover of a
pseudometric space `X` if each tree `T i` dominates `X` and every pair `x, y : X` has stretch at
most `α` in some tree `T i`. -/
def IsTreeCover {X : Type*} [PseudoMetricSpace X] (α : ℝ) (k : ℕ)
    (T : Fin k → SimpleGraph.WeightedTree X) : Prop :=
  (∀ i : Fin k, (T i).Dominates) ∧ ∀ x y : X, ∃ i : Fin k, (T i).dist x y ≤ α * dist x y

lemma isTreeCover_def {X : Type*} [PseudoMetricSpace X] (α : ℝ) (k : ℕ)
    (T : Fin k → SimpleGraph.WeightedTree X) :
    IsTreeCover α k T =
      ((∀ i : Fin k, (T i).Dominates) ∧ ∀ x y : X, ∃ i : Fin k, (T i).dist x y ≤ α * dist x y) :=
  by rfl

lemma isTreeCover_iff {X : Type*} [PseudoMetricSpace X] {α : ℝ} {k : ℕ}
    {T : Fin k → SimpleGraph.WeightedTree X} :
    IsTreeCover α k T ↔
      (∀ i : Fin k, (T i).Dominates) ∧ ∀ x y : X, ∃ i : Fin k, (T i).dist x y ≤ α * dist x y :=
  by rfl

/-- Every tree in an `(α, k)`-tree cover dominates `X`. -/
theorem IsTreeCover.dominates {X : Type*} [PseudoMetricSpace X] {α : ℝ} {k : ℕ}
    {T : Fin k → SimpleGraph.WeightedTree X} (h : IsTreeCover α k T) (i : Fin k) :
    (T i).Dominates :=
  h.1 i

/-- For any pair `x, y : X`, an `(α, k)`-tree cover provides a tree achieving stretch `α`. -/
theorem IsTreeCover.exists_dist_le {X : Type*} [PseudoMetricSpace X] {α : ℝ} {k : ℕ}
    {T : Fin k → SimpleGraph.WeightedTree X} (h : IsTreeCover α k T) (x y : X) :
    ∃ i : Fin k, (T i).dist x y ≤ α * dist x y :=
  h.2 x y

/-- A family `T : Fin k → PaperLib.SimpleGraph.WeightedTree X` is a Ramsey `(α, k)`-tree cover of
a pseudometric space `X` if each tree `T i` dominates `X` and every point `x : X` has a home tree
`T i` achieving stretch at most `α` simultaneously to all `y : X`. -/
def IsRamseyTreeCover {X : Type*} [PseudoMetricSpace X] (α : ℝ) (k : ℕ)
    (T : Fin k → SimpleGraph.WeightedTree X) : Prop :=
  (∀ i : Fin k, (T i).Dominates) ∧ ∀ x : X, ∃ i : Fin k, ∀ y : X, (T i).dist x y ≤ α * dist x y

lemma isRamseyTreeCover_def {X : Type*} [PseudoMetricSpace X] (α : ℝ) (k : ℕ)
    (T : Fin k → SimpleGraph.WeightedTree X) :
    IsRamseyTreeCover α k T =
      ((∀ i : Fin k, (T i).Dominates) ∧
        ∀ x : X, ∃ i : Fin k, ∀ y : X, (T i).dist x y ≤ α * dist x y) := by rfl

lemma isRamseyTreeCover_iff {X : Type*} [PseudoMetricSpace X] {α : ℝ} {k : ℕ}
    {T : Fin k → SimpleGraph.WeightedTree X} :
    IsRamseyTreeCover α k T ↔
      (∀ i : Fin k, (T i).Dominates) ∧
        ∀ x : X, ∃ i : Fin k, ∀ y : X, (T i).dist x y ≤ α * dist x y :=
  by rfl

/-- Every tree in a Ramsey `(α, k)`-tree cover dominates `X`. -/
theorem IsRamseyTreeCover.dominates {X : Type*} [PseudoMetricSpace X] {α : ℝ} {k : ℕ}
    {T : Fin k → SimpleGraph.WeightedTree X} (h : IsRamseyTreeCover α k T) (i : Fin k) :
    (T i).Dominates :=
  h.1 i

/-- Every point `x : X` has a home tree in a Ramsey `(α, k)`-tree cover. -/
theorem IsRamseyTreeCover.exists_forall_dist_le {X : Type*} [PseudoMetricSpace X] {α : ℝ} {k : ℕ}
    {T : Fin k → SimpleGraph.WeightedTree X} (h : IsRamseyTreeCover α k T) (x : X) :
    ∃ i : Fin k, ∀ y : X, (T i).dist x y ≤ α * dist x y :=
  h.2 x

/-- Every Ramsey `(α, k)`-tree cover is an `(α, k)`-tree cover. -/
theorem IsRamseyTreeCover.isTreeCover {X : Type*} [PseudoMetricSpace X] {α : ℝ} {k : ℕ}
    {T : Fin k → SimpleGraph.WeightedTree X} (h : IsRamseyTreeCover α k T) :
    IsTreeCover α k T :=
  ⟨h.1, fun x y ↦ let ⟨i, hi⟩ := h.2 x; ⟨i, hi y⟩⟩

/-- Monotonicity of `IsTreeCover` in the stretch parameter `α`. -/
theorem IsTreeCover.mono {X : Type*} [PseudoMetricSpace X] {α β : ℝ} {k : ℕ}
    {T : Fin k → SimpleGraph.WeightedTree X} (h : IsTreeCover α k T) (hαβ : α ≤ β) :
    IsTreeCover β k T :=
  ⟨h.1, fun x y ↦
    let ⟨i, hi⟩ := h.2 x y
    ⟨i, hi.trans (mul_le_mul_of_nonneg_right hαβ dist_nonneg)⟩⟩

/-- Monotonicity of `IsRamseyTreeCover` in the stretch parameter `α`. -/
theorem IsRamseyTreeCover.mono {X : Type*} [PseudoMetricSpace X] {α β : ℝ} {k : ℕ}
    {T : Fin k → SimpleGraph.WeightedTree X} (h : IsRamseyTreeCover α k T) (hαβ : α ≤ β) :
    IsRamseyTreeCover β k T :=
  ⟨h.1, fun x ↦
    let ⟨i, hi⟩ := h.2 x
    ⟨i, fun y ↦ (hi y).trans (mul_le_mul_of_nonneg_right hαβ dist_nonneg)⟩⟩

/-- On a nontrivial metric space, any `(α, k)`-tree cover satisfies `1 ≤ α` and `1 ≤ k`. -/
theorem IsTreeCover.one_le_of_nontrivial {X : Type*} [MetricSpace X] [Nontrivial X]
    {α : ℝ} {k : ℕ} {T : Fin k → SimpleGraph.WeightedTree X} (h : IsTreeCover α k T) :
    1 ≤ α ∧ 1 ≤ k := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨i, hi⟩ := h.exists_dist_le x y
  have hk : 1 ≤ k := i.pos
  have hdom : dist x y ≤ (T i).dist x y := h.dominates i x y
  have hpos : 0 < dist x y := dist_pos.mpr hxy
  have hα : 1 ≤ α := by nlinarith
  exact ⟨hα, hk⟩

/-- On a nontrivial metric space, any Ramsey `(α, k)`-tree cover satisfies `1 ≤ α` and `1 ≤ k`. -/
theorem IsRamseyTreeCover.one_le_of_nontrivial {X : Type*} [MetricSpace X] [Nontrivial X]
    {α : ℝ} {k : ℕ} {T : Fin k → SimpleGraph.WeightedTree X} (h : IsRamseyTreeCover α k T) :
    1 ≤ α ∧ 1 ≤ k :=
  h.isTreeCover.one_le_of_nontrivial

/-- Every finite nonempty metric space admits a Ramsey `(α, k)`-tree cover for some `α ≥ 1`
whenever `1 ≤ k`, realized by copies of `PaperLib.SimpleGraph.starWeightedTree`. -/
theorem exists_isRamseyTreeCover_of_finite {X : Type*} [MetricSpace X] [Finite X] [Nonempty X]
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ α ≥ 1, ∃ T : Fin k → SimpleGraph.WeightedTree X, IsRamseyTreeCover α k T := by
  classical
  have := Fintype.ofFinite X
  let x₀ : X := Classical.arbitrary X
  let P : Finset (X × X) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let α : ℝ := 1 + ∑ p ∈ P, (SimpleGraph.starWeightedTree x₀).dist p.1 p.2 / dist p.1 p.2
  have hterm_nonneg : ∀ p ∈ P,
      0 ≤ (SimpleGraph.starWeightedTree x₀).dist p.1 p.2 / dist p.1 p.2 := fun p hp ↦ by
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    exact div_nonneg ((SimpleGraph.starWeightedTree x₀).dist_nonneg p.1 p.2) (dist_pos.mpr hne).le
  have hsum_nonneg :
      0 ≤ ∑ p ∈ P, (SimpleGraph.starWeightedTree x₀).dist p.1 p.2 / dist p.1 p.2 :=
    Finset.sum_nonneg hterm_nonneg
  have hα : 1 ≤ α := le_add_of_nonneg_right hsum_nonneg
  let T : Fin k → SimpleGraph.WeightedTree X := fun _ ↦ SimpleGraph.starWeightedTree x₀
  refine ⟨α, hα, T, ?_⟩
  refine ⟨fun _ ↦ SimpleGraph.dominates_starWeightedTree x₀, fun x ↦ ⟨⟨0, hk⟩, fun y ↦ ?_⟩⟩
  by_cases hxy : x = y
  · subst hxy
    simp [T]
  · have hp : (x, y) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
    have hle : (SimpleGraph.starWeightedTree x₀).dist x y / dist x y ≤ α := by
      have hsingle := Finset.single_le_sum hterm_nonneg hp
      linarith
    have hpos : 0 < dist x y := dist_pos.mpr hxy
    exact (div_le_iff₀ hpos).mp hle

end TreeCovers

end PaperLib.Metric

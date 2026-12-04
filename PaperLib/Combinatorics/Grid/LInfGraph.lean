/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Grid.BoundaryConnectivity
public import PaperLib.Combinatorics.Grid.TriangularLattice
public import PaperLib.Combinatorics.Grid.UnitCube
public import PaperLib.Combinatorics.SimpleGraph.MaximalCliqueGraph
public import PaperLib.Probability.Independence.DependencyGraph

import PaperLib.Combinatorics.Grid.ComponentGap

/-!
# The $\ell_\infty$ Integer Lattice Graph: Symmetries, Metric, Cliques, and Triangular Slice

This module develops the structural, metric, clique-theoretic, and symmetry theory of the
$d$-dimensional $\ell_\infty$-adjacency ($*$-connectivity) graph `Combinatorics.Grid.intStarGraph`
on $\mathbb{Z}^d$ (`Fin d → ℤ`):

1. **Regularity, symmetries, and $d = 1$ identification**: $(3^d - 1)$-regularity, translation,
   central-inversion, coordinate-permutation, and coordinate-reflection automorphisms of
   `intStarGraph d`, together with the isomorphism `intStarGraph 1 ≃g SimpleGraph.intLineGraph`.
2. **Exact $\ell_\infty$ extended graph distance**: building on `Combinatorics.Grid.ComponentGap`
   (which proves connectedness and `intStarGraph_dist_eq_intLInfDist`), exact identification of
   `edist` with `intLInfDist`.
3. **Full unit cubes, maximal cliques, clique number, and clique convergence**: exact
   characterization of inclusion-maximal cliques of `intStarGraph d` as vertex sets of full unit
   $d$-cubes `fullUnitCube d u`, self-isomorphism of `(intStarGraph d).maximalCliqueGraph` with
   `intStarGraph d`, $(2^d + 1)$-clique-freeness, exact clique number `2 ^ d`, and clique
   convergence.
4. **Zero-sum $\mathbb{Z}^3$ slice and low-dimensional evaluations**: isometric graph isomorphism
   between `SimpleGraph.triangularLatticeGraph` and the zero-sum hyperplane slice
   $\{x \in \mathbb{Z}^3 \mid x_0 + x_1 + x_2 = 0\}$ induced in `intStarGraph 3`, together with
   explicit evaluations for $d = 0, 1, 2, 3$ and the $4$-clique unit square in `intStarGraph 2`.

## Main definitions

- `Combinatorics.Grid.intStarTranslateIso`, `Combinatorics.Grid.intStarNegIso`,
  `Combinatorics.Grid.intStarPermCoordIso`, `Combinatorics.Grid.intStarFlipCoordIso`:
  translation, central-inversion, coordinate-permutation, and coordinate-reflection automorphisms
  of `intStarGraph d`.
- `Combinatorics.Grid.intStarGraphOneIsoIntLineGraph`: graph isomorphism
  `intStarGraph 1 ≃g SimpleGraph.intLineGraph`.
- `Combinatorics.Grid.maximalCliqueGraphIntStarGraphIso`: canonical graph isomorphism
  `(intStarGraph d).maximalCliqueGraph ≃g intStarGraph d`.
- `Combinatorics.Grid.triangularLatticeGraphIsoZeroSumSlice`: isometric graph isomorphism between
  `SimpleGraph.triangularLatticeGraph` and the zero-sum slice of `intStarGraph 3`.

## Main results

- `Combinatorics.Grid.intStarGraph_degree`, `Combinatorics.Grid.isRegularOfDegree_intStarGraph`:
  vertex degree $3^d - 1$ and $(3^d - 1)$-regularity of `intStarGraph d`.
- `Combinatorics.Grid.intStarGraph_edist_eq_intLInfDist`: exact $\ell_\infty$ extended graph
  distance.
- `Combinatorics.Grid.mem_fullUnitCube_vertices`, `Combinatorics.Grid.fullUnitCube_vertices_inj`,
  `Combinatorics.Grid.card_fullUnitCube_vertices`,
  `Combinatorics.Grid.isClique_fullUnitCube_vertices`,
  `Combinatorics.Grid.maximal_isClique_fullUnitCube_vertices`,
  `Combinatorics.Grid.maximal_isClique_intStarGraph_iff`,
  `Combinatorics.Grid.fullUnitCube_vertices_inter_nonempty_iff`: maximal-clique classification via
  full unit cubes.
- `Combinatorics.Grid.intStarGraph_cliqueFree_two_pow_add_one`,
  `Combinatorics.Grid.intStarGraph_cliqueNum`,
  `Combinatorics.Grid.isCliqueConvergent_intStarGraph`,
  `Combinatorics.Grid.not_isCliqueDivergent_intStarGraph`: $(2^d + 1)$-clique-freeness, exact
  clique number $2^d$, and clique convergence of `intStarGraph d`.
- `Combinatorics.Grid.intStarGraph_zero_degree_and_cliqueNum`,
  `Combinatorics.Grid.intStarGraph_one_two_three_degree_and_cliqueNum`,
  `Combinatorics.Grid.isNClique_four_unitSquare_intStarGraph_two`: concrete low-dimensional
  evaluations.

## References

* G. Grimmett, *Percolation*, 2nd ed., Springer, Berlin–Heidelberg, 1999,
  `doi:10.1007/978-3-662-03981-6`.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  New York, 1999, `doi:10.1007/978-1-4757-6568-7`.
* J.-D. Deuschel and A. Pisztora, *Surface order large deviations for high-density percolation*,
  Probab. Theory Related Fields **104** (1996), 467–482, `doi:10.1007/bf01198162`.
* Á. Timár, *Boundary-connectivity via graph theory*, Proc. Amer. Math. Soc. **141** (2013),
  475–480, `doi:10.1090/s0002-9939-2012-11333-4`.

## Tags

integer lattice, l-infinity metric, graph automorphism, maximal clique graph, triangular lattice
-/

public section

open SimpleGraph

namespace Combinatorics.Grid

/-! ### 1. Regularity, Automorphisms, and One-Dimensional Identification -/

section RegularityAndSymmetries

/-- Every lattice point $x \in \mathbb{Z}^d$ has degree $3^d - 1$ in
`Combinatorics.Grid.intStarGraph`. -/
@[simp]
theorem intStarGraph_degree (d : ℕ) (x : Fin d → ℤ) :
    (intStarGraph d).degree x = 3 ^ d - 1 := by
  rw [← card_neighborFinset_eq_degree, intStarGraph_neighborFinset, card_intStarNeighbors]

/-- The $\ell_\infty$-adjacency graph `Combinatorics.Grid.intStarGraph` $d$ is regular of degree
$3^d - 1$. -/
theorem isRegularOfDegree_intStarGraph (d : ℕ) :
    (intStarGraph d).IsRegularOfDegree (3 ^ d - 1) :=
  intStarGraph_degree d

private lemma natAbs_sub_le_intLInfDist {d : ℕ} (x y : Fin d → ℤ) (i : Fin d) :
    (x i - y i).natAbs ≤ intLInfDist x y :=
  intLInfDist_le_iff.mp le_rfl i

private lemma intLInfDist_eq_of_forall_natAbs {d : ℕ} (x y x' y' : Fin d → ℤ)
    (h : ∀ i : Fin d, (x i - y i).natAbs = (x' i - y' i).natAbs) :
    intLInfDist x y = intLInfDist x' y' := by
  refine le_antisymm ?_ ?_ <;> rw [intLInfDist_le_iff] <;> intro i
  · rw [h i]
    exact natAbs_sub_le_intLInfDist x' y' i
  · rw [← h i]
    exact natAbs_sub_le_intLInfDist x y i

private lemma intLInfDist_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (x y : Fin d → ℤ) :
    intLInfDist (fun i ↦ x (σ.symm i)) (fun i ↦ y (σ.symm i)) = intLInfDist x y := by
  apply le_antisymm
  · rw [intLInfDist_le_iff]
    intro i
    exact natAbs_sub_le_intLInfDist x y (σ.symm i)
  · rw [intLInfDist_le_iff]
    intro j
    simpa only [Equiv.symm_apply_apply] using
      natAbs_sub_le_intLInfDist (fun i ↦ x (σ.symm i)) (fun i ↦ y (σ.symm i)) (σ j)

private lemma intLInfDist_update_neg {d : ℕ} (i : Fin d) (x y : Fin d → ℤ) :
    intLInfDist (Function.update x i (-x i)) (Function.update y i (-y i)) = intLInfDist x y := by
  refine intLInfDist_eq_of_forall_natAbs _ _ x y fun j ↦ ?_
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    omega
  · simp only [Function.update_of_ne hj]

/-- Translation by $t \in \mathbb{Z}^d$ as a graph automorphism of
`Combinatorics.Grid.intStarGraph`. -/
@[expose]
def intStarTranslateIso {d : ℕ} (t : Fin d → ℤ) : intStarGraph d ≃g intStarGraph d where
  toFun x := x + t
  invFun x := x - t
  left_inv x := add_sub_cancel_right x t
  right_inv x := sub_add_cancel x t
  map_rel_iff' := by
    simp only [Equiv.coe_fn_mk, intStarGraph_adj_iff, intLInfDist_add_right, implies_true]

/-- Definitional unfolding of the underlying map of `Combinatorics.Grid.intStarTranslateIso`. -/
lemma intStarTranslateIso_def {d : ℕ} (t : Fin d → ℤ) :
    (intStarTranslateIso t : (Fin d → ℤ) → Fin d → ℤ) = fun x ↦ x + t := rfl

/-- Forward action of `Combinatorics.Grid.intStarTranslateIso`: translation $x \mapsto x + t$. -/
@[simp, grind =]
lemma intStarTranslateIso_apply {d : ℕ} (t x : Fin d → ℤ) :
    intStarTranslateIso t x = x + t := rfl

/-- Inverse action of `Combinatorics.Grid.intStarTranslateIso`: subtraction $x \mapsto x - t$. -/
@[simp, grind =]
lemma intStarTranslateIso_symm_apply {d : ℕ} (t x : Fin d → ℤ) :
    (intStarTranslateIso t).symm x = x - t := rfl

/-- Translation by $0$ is the identity automorphism of `Combinatorics.Grid.intStarGraph`. -/
lemma intStarTranslateIso_zero {d : ℕ} :
    intStarTranslateIso (0 : Fin d → ℤ) = Iso.refl := by
  ext x j
  simp

/-- Composing translations by $s$ and $t$ yields translation by $s + t$. -/
lemma intStarTranslateIso_add {d : ℕ} (s t : Fin d → ℤ) :
    (intStarTranslateIso s).trans (intStarTranslateIso t) = intStarTranslateIso (s + t) := by
  ext x j
  simp [add_assoc]

/-- The inverse of translation by $t$ is translation by $-t$. -/
lemma intStarTranslateIso_symm {d : ℕ} (t : Fin d → ℤ) :
    (intStarTranslateIso t).symm = intStarTranslateIso (-t) := by
  ext x j
  simp [sub_eq_add_neg]

/-- Central inversion $x \mapsto -x$ as a graph automorphism of
`Combinatorics.Grid.intStarGraph`. -/
@[expose]
def intStarNegIso (d : ℕ) : intStarGraph d ≃g intStarGraph d where
  toEquiv := Equiv.neg (Fin d → ℤ)
  map_rel_iff' := by
    simp only [Equiv.neg_apply, intStarGraph_adj_iff, intLInfDist_neg, implies_true]

/-- Definitional unfolding of the underlying map of `Combinatorics.Grid.intStarNegIso`. -/
lemma intStarNegIso_def (d : ℕ) :
    (intStarNegIso d : (Fin d → ℤ) → Fin d → ℤ) = fun x ↦ -x := rfl

/-- Forward action of `Combinatorics.Grid.intStarNegIso`: central inversion $x \mapsto -x$. -/
@[simp, grind =]
lemma intStarNegIso_apply (d : ℕ) (x : Fin d → ℤ) :
    intStarNegIso d x = -x := rfl

/-- Inverse action of `Combinatorics.Grid.intStarNegIso`: central inversion $x \mapsto -x$. -/
@[simp, grind =]
lemma intStarNegIso_symm_apply (d : ℕ) (x : Fin d → ℤ) :
    (intStarNegIso d).symm x = -x := rfl

/-- Central inversion is its own inverse automorphism on `Combinatorics.Grid.intStarGraph`. -/
lemma intStarNegIso_symm (d : ℕ) : (intStarNegIso d).symm = intStarNegIso d := by
  ext x j
  simp

/-- Central inversion on `Combinatorics.Grid.intStarGraph` is involutive. -/
lemma intStarNegIso_trans_self (d : ℕ) :
    (intStarNegIso d).trans (intStarNegIso d) = Iso.refl := by
  ext x j
  simp

/-- Permuting coordinates by a bijection $\sigma : \mathrm{Fin}\,d \simeq \mathrm{Fin}\,d$ as a
graph automorphism of `Combinatorics.Grid.intStarGraph`. -/
@[expose]
def intStarPermCoordIso {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    intStarGraph d ≃g intStarGraph d where
  toEquiv := Equiv.piCongrLeft' (fun _ ↦ ℤ) σ
  map_rel_iff' {x y} := by
    simp only [intStarGraph_adj_iff]
    change intLInfDist (fun i ↦ x (σ.symm i)) (fun i ↦ y (σ.symm i)) = 1 ↔ intLInfDist x y = 1
    rw [intLInfDist_perm σ x y]

/-- Definitional unfolding of the underlying map of `Combinatorics.Grid.intStarPermCoordIso`. -/
lemma intStarPermCoordIso_def {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (intStarPermCoordIso σ : (Fin d → ℤ) → Fin d → ℤ) = fun x i ↦ x (σ.symm i) := rfl

/-- Forward coordinate evaluation of `Combinatorics.Grid.intStarPermCoordIso`. -/
@[simp, grind =]
lemma intStarPermCoordIso_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℤ) (i : Fin d) :
    intStarPermCoordIso σ x i = x (σ.symm i) := rfl

/-- Inverse coordinate evaluation of `Combinatorics.Grid.intStarPermCoordIso`. -/
@[simp, grind =]
lemma intStarPermCoordIso_symm_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℤ)
    (i : Fin d) :
    (intStarPermCoordIso σ).symm x i = x (σ i) := by
  change (Equiv.piCongrLeft' (fun _ ↦ ℤ) σ).symm x i = x (σ i)
  simp

/-- Reflecting coordinate $i$ ($x_i \mapsto -x_i$) while fixing all other coordinates as a
self-inverse graph automorphism of `Combinatorics.Grid.intStarGraph`. -/
@[expose]
def intStarFlipCoordIso {d : ℕ} (i : Fin d) : intStarGraph d ≃g intStarGraph d where
  toFun x := Function.update x i (-x i)
  invFun x := Function.update x i (-x i)
  left_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  right_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, intStarGraph_adj_iff]
    rw [intLInfDist_update_neg i x y]

/-- Definitional unfolding of the underlying map of `Combinatorics.Grid.intStarFlipCoordIso`. -/
lemma intStarFlipCoordIso_def {d : ℕ} (i : Fin d) :
    (intStarFlipCoordIso i : (Fin d → ℤ) → Fin d → ℤ) =
      fun x ↦ Function.update x i (-x i) := rfl

/-- Forward coordinate evaluation of `Combinatorics.Grid.intStarFlipCoordIso`. -/
@[simp, grind =]
lemma intStarFlipCoordIso_apply {d : ℕ} (i : Fin d) (x : Fin d → ℤ) (j : Fin d) :
    intStarFlipCoordIso i x j = if j = i then -x i else x j :=
  Function.update_apply x i (-x i) j

/-- Inverse coordinate evaluation of `Combinatorics.Grid.intStarFlipCoordIso`. -/
@[simp, grind =]
lemma intStarFlipCoordIso_symm_apply {d : ℕ} (i : Fin d) (x : Fin d → ℤ) (j : Fin d) :
    (intStarFlipCoordIso i).symm x j = if j = i then -x i else x j :=
  Function.update_apply x i (-x i) j

/-- Coordinate reflection is its own inverse automorphism on `Combinatorics.Grid.intStarGraph`. -/
lemma intStarFlipCoordIso_symm {d : ℕ} (i : Fin d) :
    (intStarFlipCoordIso i).symm = intStarFlipCoordIso i := by
  ext x j
  simp

/-- Coordinate reflection on `Combinatorics.Grid.intStarGraph` is involutive. -/
lemma intStarFlipCoordIso_trans_self {d : ℕ} (i : Fin d) :
    (intStarFlipCoordIso i).trans (intStarFlipCoordIso i) = Iso.refl := by
  ext x j
  by_cases hj : j = i <;> simp [hj]

/-- Canonical graph isomorphism between the $1$-dimensional $\ell_\infty$-adjacency graph
`Combinatorics.Grid.intStarGraph` $1$ and `SimpleGraph.intLineGraph`. -/
@[expose]
def intStarGraphOneIsoIntLineGraph : intStarGraph 1 ≃g SimpleGraph.intLineGraph where
  toFun x := x 0
  invFun a _ := a
  left_inv x := funext fun i ↦ by fin_cases i; rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, intLineGraph_adj, intStarGraph_adj_iff]
    have hdist : intLInfDist x y = (x 0 - y 0).natAbs := by
      apply le_antisymm
      · rw [intLInfDist_le_iff]
        intro i
        rw [Fin.eq_zero i]
      · exact intLInfDist_le_iff.mp le_rfl 0
    rw [hdist, ← Int.natCast_natAbs]
    omega

/-- Definitional unfolding of `Combinatorics.Grid.intStarGraphOneIsoIntLineGraph`. -/
lemma intStarGraphOneIsoIntLineGraph_def :
    (intStarGraphOneIsoIntLineGraph : (Fin 1 → ℤ) → ℤ) = fun x ↦ x 0 := rfl

/-- Forward action of `Combinatorics.Grid.intStarGraphOneIsoIntLineGraph`. -/
@[simp, grind =]
lemma intStarGraphOneIsoIntLineGraph_apply (x : Fin 1 → ℤ) :
    intStarGraphOneIsoIntLineGraph x = x 0 := rfl

/-- Inverse action of `Combinatorics.Grid.intStarGraphOneIsoIntLineGraph`. -/
@[simp, grind =]
lemma intStarGraphOneIsoIntLineGraph_symm_apply (a : ℤ) :
    intStarGraphOneIsoIntLineGraph.symm a = fun _ ↦ a := rfl

end RegularityAndSymmetries

/-! ### 2. Exact $\ell_\infty$ Extended Graph Distance -/

section ExtendedMetric

/-- Extended graph distance on `Combinatorics.Grid.intStarGraph` $d$ coincides with
`Combinatorics.Grid.intLInfDist` cast to $\mathbb{N}\infty$. -/
@[simp, grind =]
theorem intStarGraph_edist_eq_intLInfDist (d : ℕ) (x y : Fin d → ℤ) :
    (intStarGraph d).edist x y = intLInfDist x y := by
  rw [← (connected_intStarGraph d x y).coe_dist_eq_edist, intStarGraph_dist_eq_intLInfDist]

end ExtendedMetric

/-! ### 3. Full Unit Cubes, Maximal Cliques, Clique Number, and Clique Convergence -/

section CliquesAndMaximalCliqueGraph

/-- Coordinate characterization of membership in the vertex set of `fullUnitCube d u`:
$x$ belongs to `(fullUnitCube d u).vertices` if and only if $x_i \in \{u_i, u_i + 1\}$ for every
$i : \mathrm{Fin}\,d$. -/
theorem mem_fullUnitCube_vertices {d : ℕ} {u x : Fin d → ℤ} :
    x ∈ (fullUnitCube d u).vertices ↔ ∀ i : Fin d, x i = u i ∨ x i = u i + 1 := by
  simp only [UnitCube.mem_vertices, fullUnitCube_dirs, fullUnitCube_base, Finset.mem_univ,
    ↓reduceIte]

/-- Distinct base corners $u \ne v$ yield distinct vertex sets `(fullUnitCube d u).vertices` in
$\mathbb{Z}^d$. -/
theorem fullUnitCube_vertices_inj (d : ℕ) :
    Function.Injective (fun u : Fin d → ℤ ↦ ((fullUnitCube d u).vertices : Set (Fin d → ℤ))) := by
  intro u v hEq
  dsimp only at hEq
  funext i
  have hu_mem : u ∈ (fullUnitCube d v).vertices := by
    rw [← Finset.mem_coe, ← hEq, Finset.mem_coe]
    exact UnitCube.base_mem_vertices (fullUnitCube d u)
  have hv_mem : v ∈ (fullUnitCube d u).vertices := by
    rw [← Finset.mem_coe, hEq, Finset.mem_coe]
    exact UnitCube.base_mem_vertices (fullUnitCube d v)
  have h1 := mem_fullUnitCube_vertices.mp hu_mem i
  have h2 := mem_fullUnitCube_vertices.mp hv_mem i
  omega

/-- Every full unit $d$-cube `fullUnitCube d u` has precisely $2^d$ vertices. -/
@[simp, grind =]
theorem card_fullUnitCube_vertices (d : ℕ) (u : Fin d → ℤ) :
    (fullUnitCube d u).vertices.card = 2 ^ d := by
  have hpi : (fullUnitCube d u).vertices =
      Fintype.piFinset (fun i : Fin d ↦ ({u i, u i + 1} : Finset ℤ)) := by
    ext x
    rw [mem_fullUnitCube_vertices, Fintype.mem_piFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [hpi, Fintype.card_piFinset]
  calc
    ∏ i : Fin d, ({u i, u i + 1} : Finset ℤ).card
      = ∏ _i : Fin d, 2 := Finset.prod_congr rfl fun _ _hi ↦ Finset.card_pair (by omega)
    _ = 2 ^ d := by simp

private lemma natAbs_sub_le_one_of_isClique {d : ℕ} {Q : Set (Fin d → ℤ)}
    (hQ : (intStarGraph d).IsClique Q) {a b : Fin d → ℤ} (ha : a ∈ Q) (hb : b ∈ Q)
    (i : Fin d) : (a i - b i).natAbs ≤ 1 := by
  by_cases hab : a = b
  · subst hab; simp
  · have hadj := hQ ha hb hab
    rw [intStarGraph_adj_iff] at hadj
    exact intLInfDist_le_iff.mp hadj.le i

/-- The vertex set of every full unit $d$-cube `fullUnitCube d u` is a clique in
`Combinatorics.Grid.intStarGraph` $d$. -/
theorem isClique_fullUnitCube_vertices (d : ℕ) (u : Fin d → ℤ) :
    (intStarGraph d).IsClique ((fullUnitCube d u).vertices : Set (Fin d → ℤ)) := by
  intro x hx y hy hxy
  rw [intStarGraph_adj_iff]
  have hx' := mem_fullUnitCube_vertices.mp hx
  have hy' := mem_fullUnitCube_vertices.mp hy
  have hle : intLInfDist x y ≤ 1 := by
    rw [intLInfDist_le_iff]
    intro i
    rcases hx' i with hxi | hxi <;> rcases hy' i with hyi | hyi <;> omega
  have hne0 : intLInfDist x y ≠ 0 := fun h ↦ hxy (intLInfDist_eq_zero_iff.mp h)
  omega

/-- The vertex set of every full unit $d$-cube `fullUnitCube d u` is an inclusion-maximal clique
in `Combinatorics.Grid.intStarGraph` $d$. -/
theorem maximal_isClique_fullUnitCube_vertices (d : ℕ) (u : Fin d → ℤ) :
    Maximal (intStarGraph d).IsClique ((fullUnitCube d u).vertices : Set (Fin d → ℤ)) := by
  refine ⟨isClique_fullUnitCube_vertices d u, fun Q hQ hsub z hzQ ↦ ?_⟩
  rw [Finset.mem_coe, mem_fullUnitCube_vertices]
  intro i
  let u' : Fin d → ℤ := Function.update u i (u i + 1)
  have hu_mem : u ∈ (fullUnitCube d u).vertices :=
    mem_fullUnitCube_vertices.mpr fun _ ↦ Or.inl rfl
  have hu'_mem : u' ∈ (fullUnitCube d u).vertices := by
    rw [mem_fullUnitCube_vertices]
    intro j
    by_cases hj : j = i
    · subst hj; simp [u']
    · simp [u', hj]
  have hle_u := natAbs_sub_le_one_of_isClique hQ hzQ (hsub hu_mem) i
  have hle_u' : (z i - (u i + 1)).natAbs ≤ 1 := by
    simpa only [u', Function.update_self] using
      natAbs_sub_le_one_of_isClique hQ hzQ (hsub hu'_mem) i
  omega

/-- Classification of maximal cliques of `Combinatorics.Grid.intStarGraph` $d$: a vertex set $Q$
is an inclusion-maximal clique if and only if $Q = (C_d(u)).\mathrm{vertices}$ for some
$u \in \mathbb{Z}^d$. -/
theorem maximal_isClique_intStarGraph_iff {d : ℕ} {Q : Set (Fin d → ℤ)} :
    Maximal (intStarGraph d).IsClique Q ↔
      ∃ u : Fin d → ℤ, Q = ((fullUnitCube d u).vertices : Set (Fin d → ℤ)) := by
  classical
  constructor
  · intro hQ
    obtain ⟨x₀, hx₀⟩ := maximal_isClique_nonempty hQ
    let u : Fin d → ℤ := fun i ↦ if ∃ y ∈ Q, y i = x₀ i - 1 then x₀ i - 1 else x₀ i
    have hsub : Q ⊆ ((fullUnitCube d u).vertices : Set (Fin d → ℤ)) := by
      intro z hz
      rw [Finset.mem_coe, mem_fullUnitCube_vertices]
      intro i
      have hzx₀ := natAbs_sub_le_one_of_isClique hQ.prop hz hx₀ i
      dsimp only [u]
      split_ifs with hex
      · obtain ⟨y, hyQ, hyi⟩ := hex
        have hzy := natAbs_sub_le_one_of_isClique hQ.prop hz hyQ i
        omega
      · push Not at hex
        have hnot := hex z hz
        omega
    exact ⟨u, (hQ.eq_of_ge (isClique_fullUnitCube_vertices d u) hsub).symm⟩
  · rintro ⟨u, rfl⟩
    exact maximal_isClique_fullUnitCube_vertices d u

/-- Two full unit $d$-cubes at base corners $u, v \in \mathbb{Z}^d$ share a vertex if and only if
$\|u - v\|_\infty \le 1$. -/
theorem fullUnitCube_vertices_inter_nonempty_iff {d : ℕ} {u v : Fin d → ℤ} :
    (((fullUnitCube d u).vertices : Set (Fin d → ℤ)) ∩
        ((fullUnitCube d v).vertices : Set (Fin d → ℤ))).Nonempty ↔
      intLInfDist u v ≤ 1 := by
  constructor
  · rintro ⟨x, hxu, hxv⟩
    rw [Finset.mem_coe, mem_fullUnitCube_vertices] at hxu hxv
    rw [intLInfDist_le_iff]
    intro i
    rcases hxu i with h1 | h1 <;> rcases hxv i with h2 | h2 <;> omega
  · intro hle
    rw [intLInfDist_le_iff] at hle
    refine ⟨fun i ↦ max (u i) (v i), ?_, ?_⟩
    · rw [Finset.mem_coe, mem_fullUnitCube_vertices]
      intro i
      have hi := hle i
      omega
    · rw [Finset.mem_coe, mem_fullUnitCube_vertices]
      intro i
      have hi := hle i
      omega

/-- Canonical graph isomorphism between the maximal clique graph of
`Combinatorics.Grid.intStarGraph` $d$ and `Combinatorics.Grid.intStarGraph` $d$ itself. -/
@[expose]
noncomputable def maximalCliqueGraphIntStarGraphIso (d : ℕ) :
    (intStarGraph d).maximalCliqueGraph ≃g intStarGraph d where
  toFun Q := (maximal_isClique_intStarGraph_iff.mp Q.2.2).choose
  invFun u :=
    ⟨((fullUnitCube d u).vertices : Set (Fin d → ℤ)),
      ⟨u, Finset.mem_coe.mpr (UnitCube.base_mem_vertices _)⟩,
      maximal_isClique_fullUnitCube_vertices d u⟩
  left_inv Q := Subtype.ext ((maximal_isClique_intStarGraph_iff.mp Q.2.2).choose_spec.symm)
  right_inv u :=
    fullUnitCube_vertices_inj d
      ((maximal_isClique_intStarGraph_iff.mp
        (maximal_isClique_fullUnitCube_vertices d u)).choose_spec.symm)
  map_rel_iff' {Q₁ Q₂} := by
    let u₁ := (maximal_isClique_intStarGraph_iff.mp Q₁.2.2).choose
    let u₂ := (maximal_isClique_intStarGraph_iff.mp Q₂.2.2).choose
    have hQ₁ : Q₁.1 = ((fullUnitCube d u₁).vertices : Set (Fin d → ℤ)) :=
      (maximal_isClique_intStarGraph_iff.mp Q₁.2.2).choose_spec
    have hQ₂ : Q₂.1 = ((fullUnitCube d u₂).vertices : Set (Fin d → ℤ)) :=
      (maximal_isClique_intStarGraph_iff.mp Q₂.2.2).choose_spec
    have hne : Q₁ ≠ Q₂ ↔ u₁ ≠ u₂ := by
      rw [ne_eq, ne_eq, not_iff_not, Subtype.ext_iff, hQ₁, hQ₂]
      exact (fullUnitCube_vertices_inj d).eq_iff
    change (intStarGraph d).Adj u₁ u₂ ↔ (intStarGraph d).maximalCliqueGraph.Adj Q₁ Q₂
    rw [maximalCliqueGraph_adj, hne, hQ₁, hQ₂, fullUnitCube_vertices_inter_nonempty_iff,
      intStarGraph_adj_iff]
    constructor
    · intro h1
      exact ⟨fun heq ↦ by rw [heq] at h1; simp at h1, h1.le⟩
    · rintro ⟨hne', hle⟩
      have hne0 : intLInfDist u₁ u₂ ≠ 0 := fun h0 ↦ hne' (intLInfDist_eq_zero_iff.mp h0)
      omega

/-- Forward evaluation of `Combinatorics.Grid.maximalCliqueGraphIntStarGraphIso`. -/
theorem maximalCliqueGraphIntStarGraphIso_apply (d : ℕ)
    (Q : {Q : Set (Fin d → ℤ) // Q.Nonempty ∧ Maximal (intStarGraph d).IsClique Q}) :
    maximalCliqueGraphIntStarGraphIso d Q =
      (maximal_isClique_intStarGraph_iff.mp Q.2.2).choose := rfl

/-- Inverse evaluation of `Combinatorics.Grid.maximalCliqueGraphIntStarGraphIso`. -/
@[simp]
theorem maximalCliqueGraphIntStarGraphIso_symm_apply (d : ℕ) (u : Fin d → ℤ) :
    (maximalCliqueGraphIntStarGraphIso d).symm u =
      ⟨((fullUnitCube d u).vertices : Set (Fin d → ℤ)),
        ⟨u, Finset.mem_coe.mpr (UnitCube.base_mem_vertices _)⟩,
        maximal_isClique_fullUnitCube_vertices d u⟩ := rfl

/-- The full unit cube at `maximalCliqueGraphIntStarGraphIso d Q` has vertex set equal to `Q.1`. -/
theorem fullUnitCube_vertices_maximalCliqueGraphIntStarGraphIso (d : ℕ)
    (Q : {Q : Set (Fin d → ℤ) // Q.Nonempty ∧ Maximal (intStarGraph d).IsClique Q}) :
    ((fullUnitCube d (maximalCliqueGraphIntStarGraphIso d Q)).vertices : Set (Fin d → ℤ)) = Q.1 :=
  (maximal_isClique_intStarGraph_iff.mp Q.2.2).choose_spec.symm

/-- Equality characterization for `Combinatorics.Grid.maximalCliqueGraphIntStarGraphIso`. -/
@[simp]
theorem maximalCliqueGraphIntStarGraphIso_eq_iff (d : ℕ)
    (Q : {Q : Set (Fin d → ℤ) // Q.Nonempty ∧ Maximal (intStarGraph d).IsClique Q})
    (u : Fin d → ℤ) :
    maximalCliqueGraphIntStarGraphIso d Q = u ↔
      Q.1 = ((fullUnitCube d u).vertices : Set (Fin d → ℤ)) := by
  rw [← (maximalCliqueGraphIntStarGraphIso d).eq_symm_apply, Subtype.ext_iff,
    maximalCliqueGraphIntStarGraphIso_symm_apply]

/-- Evaluation of `Combinatorics.Grid.maximalCliqueGraphIntStarGraphIso` on the maximal clique
generated by `fullUnitCube d u`. -/
@[simp]
theorem maximalCliqueGraphIntStarGraphIso_apply_fullUnitCube (d : ℕ) (u : Fin d → ℤ)
    (hne : ((fullUnitCube d u).vertices : Set (Fin d → ℤ)).Nonempty)
    (hmax : Maximal (intStarGraph d).IsClique ((fullUnitCube d u).vertices : Set (Fin d → ℤ))) :
    maximalCliqueGraphIntStarGraphIso d
        ⟨((fullUnitCube d u).vertices : Set (Fin d → ℤ)), hne, hmax⟩ = u := by
  simp

/-- The graph `Combinatorics.Grid.intStarGraph` $d$ contains no $(2^d + 1)$-cliques. -/
theorem intStarGraph_cliqueFree_two_pow_add_one (d : ℕ) :
    (intStarGraph d).CliqueFree (2 ^ d + 1) := by
  intro t ht
  obtain ⟨Q, hQ, htQ⟩ := exists_maximal_isClique_of_isClique ht.isClique
  obtain ⟨u, rfl⟩ := maximal_isClique_intStarGraph_iff.mp hQ
  have ht_sub : t ⊆ (fullUnitCube d u).vertices := Finset.coe_subset.mp htQ
  have hcard : t.card ≤ 2 ^ d :=
    (Finset.card_le_card ht_sub).trans_eq (card_fullUnitCube_vertices d u)
  have htcard : t.card = 2 ^ d + 1 := ht.card_eq
  omega

/-- The clique number of `Combinatorics.Grid.intStarGraph` $d$ is $2^d$ for every $d \in \mathbb{N}$
(including $d = 0$, where $\omega = 1$). -/
@[simp]
theorem intStarGraph_cliqueNum (d : ℕ) : (intStarGraph d).cliqueNum = 2 ^ d := by
  have hbdd : BddAbove {n : ℕ | ∃ s : Finset (Fin d → ℤ), (intStarGraph d).IsNClique n s} := by
    refine ⟨2 ^ d, fun n ⟨s, hs⟩ ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    exact ((intStarGraph_cliqueFree_two_pow_add_one d).mono hlt) s hs
  refine le_antisymm (csSup_le ⟨0, ∅, isNClique_empty.mpr rfl⟩ fun n ⟨s, hs⟩ ↦ ?_) ?_
  · by_contra hlt
    push Not at hlt
    exact ((intStarGraph_cliqueFree_two_pow_add_one d).mono hlt) s hs
  · exact le_csSup hbdd ⟨(fullUnitCube d 0).vertices,
      ⟨isClique_fullUnitCube_vertices d 0, card_fullUnitCube_vertices d 0⟩⟩

/-- For every dimension $d \in \mathbb{N}$, `Combinatorics.Grid.intStarGraph` $d$ is
clique-convergent. -/
theorem isCliqueConvergent_intStarGraph (d : ℕ) : (intStarGraph d).IsCliqueConvergent :=
  isCliqueConvergent_of_iterCliqueGraph_iso_self (p := 1) le_rfl
    ⟨(iterCliqueGraphOneIso _).trans (maximalCliqueGraphIntStarGraphIso d)⟩

/-- For every dimension $d \in \mathbb{N}$, `Combinatorics.Grid.intStarGraph` $d$ is not
clique-divergent. -/
theorem not_isCliqueDivergent_intStarGraph (d : ℕ) : ¬ (intStarGraph d).IsCliqueDivergent :=
  (isCliqueConvergent_def (intStarGraph d)) ▸ isCliqueConvergent_intStarGraph d

end CliquesAndMaximalCliqueGraph

/-! ### 4. Zero-Sum $\mathbb{Z}^3$ Slice Isomorphism and Low-Dimensional Evaluations -/

section ZeroSumSlice

private lemma intLInfDist_fin3_eq (u v : Fin 3 → ℤ) :
    intLInfDist u v =
      max (max (u 0 - v 0).natAbs (u 1 - v 1).natAbs) (u 2 - v 2).natAbs := by
  apply le_antisymm
  · rw [intLInfDist_le_iff]
    intro i
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _
  · exact max_le
      (max_le (natAbs_sub_le_intLInfDist u v 0) (natAbs_sub_le_intLInfDist u v 1))
      (natAbs_sub_le_intLInfDist u v 2)

/-- Isometric graph isomorphism from `SimpleGraph.triangularLatticeGraph` onto the induced subgraph
of `Combinatorics.Grid.intStarGraph` $3$ on the zero-sum hyperplane slice
$\{x \in \mathbb{Z}^3 \mid x_0 + x_1 + x_2 = 0\}$, sending $(a, b) \mapsto (a, -b, b - a)$. -/
@[expose]
def triangularLatticeGraphIsoZeroSumSlice :
    SimpleGraph.triangularLatticeGraph ≃g
      (intStarGraph 3).induce {x : Fin 3 → ℤ | ∑ i : Fin 3, x i = 0} where
  toFun p := ⟨![p.1, -p.2, p.2 - p.1], by
    rw [Set.mem_ofPred_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega⟩
  invFun x := (x.1 0, -x.1 1)
  left_inv p := by simp
  right_inv x := by
    apply Subtype.ext
    have hsum : x.1 0 + x.1 1 + x.1 2 = 0 := by
      have hx := x.2
      rw [Set.mem_ofPred_eq, Fin.sum_univ_three] at hx
      exact hx
    ext i
    fin_cases i
    · rfl
    · simp
    · simp; omega
  map_rel_iff' {p q} := by
    change (intStarGraph 3).Adj ![p.1, -p.2, p.2 - p.1] ![q.1, -q.2, q.2 - q.1] ↔
      triangularLatticeGraph.Adj p q
    rw [intStarGraph_adj_iff, intLInfDist_fin3_eq, triangularLatticeGraph_adj, triangularDist_def,
      Prod.mk_sub_mk, triangularNorm_mk]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : (-p.2 - -q.2).natAbs = (p.2 - q.2).natAbs := by omega
    have h2 : (p.2 - p.1 - (q.2 - q.1)).natAbs = (p.1 - q.1 - (p.2 - q.2)).natAbs := by omega
    rw [h1, h2]

/-- Definitional unfolding of `Combinatorics.Grid.triangularLatticeGraphIsoZeroSumSlice`. -/
lemma triangularLatticeGraphIsoZeroSumSlice_def :
    (triangularLatticeGraphIsoZeroSumSlice :
      ℤ × ℤ → {x : Fin 3 → ℤ | ∑ i : Fin 3, x i = 0}) =
      fun p ↦ ⟨![p.1, -p.2, p.2 - p.1], by
        rw [Set.mem_ofPred_eq, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega⟩ := rfl

/-- Forward action of `Combinatorics.Grid.triangularLatticeGraphIsoZeroSumSlice`. -/
@[simp, grind =]
lemma triangularLatticeGraphIsoZeroSumSlice_apply (p : ℤ × ℤ) :
    triangularLatticeGraphIsoZeroSumSlice p =
      ⟨![p.1, -p.2, p.2 - p.1], by
        rw [Set.mem_ofPred_eq, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega⟩ := rfl

/-- Inverse action of `Combinatorics.Grid.triangularLatticeGraphIsoZeroSumSlice`. -/
@[simp, grind =]
lemma triangularLatticeGraphIsoZeroSumSlice_symm_apply
    (x : {x : Fin 3 → ℤ | ∑ i : Fin 3, x i = 0}) :
    triangularLatticeGraphIsoZeroSumSlice.symm x = (x.1 0, -x.1 1) := rfl

/-- Dimension-$0$ check: `Combinatorics.Grid.intStarGraph` $0$ is $0$-regular and has clique
number $1$. -/
theorem intStarGraph_zero_degree_and_cliqueNum :
    (intStarGraph 0).IsRegularOfDegree 0 ∧ (intStarGraph 0).cliqueNum = 1 :=
  ⟨isRegularOfDegree_intStarGraph 0, intStarGraph_cliqueNum 0⟩

/-- Concrete degree and clique-number evaluations in dimensions $d = 1, 2, 3$:
degrees are $2, 8, 26$ and clique numbers are $2, 4, 8$. -/
theorem intStarGraph_one_two_three_degree_and_cliqueNum :
    ((intStarGraph 1).IsRegularOfDegree 2 ∧ (intStarGraph 1).cliqueNum = 2) ∧
    ((intStarGraph 2).IsRegularOfDegree 8 ∧ (intStarGraph 2).cliqueNum = 4) ∧
    ((intStarGraph 3).IsRegularOfDegree 26 ∧ (intStarGraph 3).cliqueNum = 8) :=
  ⟨⟨isRegularOfDegree_intStarGraph 1, intStarGraph_cliqueNum 1⟩,
   ⟨isRegularOfDegree_intStarGraph 2, intStarGraph_cliqueNum 2⟩,
   ⟨isRegularOfDegree_intStarGraph 3, intStarGraph_cliqueNum 3⟩⟩

/-- Concrete $4$-clique example in `Combinatorics.Grid.intStarGraph` $2$: the unit square
$\{(0,0), (1,0), (0,1), (1,1)\}$ equals `(fullUnitCube 2 0).vertices` and forms an
inclusion-maximal $4$-clique. -/
theorem isNClique_four_unitSquare_intStarGraph_two :
    let Q : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1], ![1, 1]}
    Q = (fullUnitCube 2 0).vertices ∧
      (intStarGraph 2).IsNClique 4 Q ∧
      Maximal (intStarGraph 2).IsClique (Q : Set (Fin 2 → ℤ)) := by
  intro Q
  have hQ : Q = (fullUnitCube 2 0).vertices := by
    ext x
    rw [mem_fullUnitCube_vertices]
    simp only [Q, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> intro i <;> fin_cases i <;> simp
    · intro hx
      have h0 := hx 0
      have h1 := hx 1
      simp only [Pi.zero_apply, zero_add] at h0 h1
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  refine ⟨hQ, ?_, ?_⟩
  · rw [hQ]
    exact ⟨isClique_fullUnitCube_vertices 2 0, card_fullUnitCube_vertices 2 0⟩
  · rw [hQ]
    exact maximal_isClique_fullUnitCube_vertices 2 0

end ZeroSumSlice

end Combinatorics.Grid

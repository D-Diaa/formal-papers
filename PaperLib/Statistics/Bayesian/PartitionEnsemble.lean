module

public import PaperLib.Statistics.Bayesian.RegressionTree
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Partition Ensemble Models, Weighted Projection, Dimension, and BIC

This module develops the functional-analytic and statistical structure of partition ensemble
models (PEMs) built from finite axis-aligned binary regression trees on the finite product grid
$\mathcal{X} = \mathrm{Fin}\, d \to \mathrm{Fin}\, B$.

## Main declarations

- `RegressionTree.weightedInner`, `RegressionTree.weightedNormSq`,
  `RegressionTree.weightedSqrtMap`, `RegressionTree.weightedInvSqrtMap`: weighted $L^2(\nu)$
  inner product, squared norm, and isometry to `EuclideanSpace ℝ (Fin d → Fin B)`.
- `RegressionTree.leafIndicator`, `RegressionTree.treeSubspace`, `RegressionTree.pemSubspace`:
  leaf indicator functions, single-tree and ensemble linear subspaces, characterization via
  evaluation maps (`mem_treeSubspace_iff_exists_eval`, `mem_pemSubspace_iff_exists_eval`),
  linear independence for proper trees (`linearIndependent_leafIndicator_of_proper`), and
  subspace dimension (`finrank_treeSubspace_of_proper`).
- `RegressionTree.pemProj`, `RegressionTree.pemBiasSq`, `RegressionTree.pemDf`: weighted
  $L^2(\nu)$ orthogonal projection onto a PEM subspace, squared approximation bias, degrees of
  freedom, Pythagorean decomposition (`pemBiasSq_pythagoras`), best-approximation and
  antitonicity properties, total-leaf upper bound (`pemDf_le_totalLeaves`), and variance
  formula for the trivial ensemble (`pemBiasSq_trivial_eq_var`).
- `RegressionTree.ensembleDim`, `RegressionTree.optTSE`, `RegressionTree.optTSEInf`: the
  $m$-ensemble dimension, $k$-suboptimal and all-exact TSE collections, nonemptiness via
  singleton-leaf realization (`exists_mem_pemSubspace`, `optTSE_zero_nonempty`), and
  antitonicity in the ensemble size $m$ (`ensembleDim_antitone_m`).
- `RegressionTree.empiricalColSpace`, `RegressionTree.empiricalProj`, `RegressionTree.bic`,
  `RegressionTree.bicDiff`: empirical design column space, orthogonal sample projection,
  Bayesian Information Criterion (BIC), difference decomposition (`bicDiff_eq`), and invariance
  under subspace equality (`bic_eq_of_pemSubspace_eq`).
- `RegressionTree.IsKnot`, `RegressionTree.IsJumpLocation`: discrete one-dimensional knots and
  coordinatewise jump locations on the grid.
- `RegressionTree.exampleEnsembleTwoTwo`, `RegressionTree.exampleFuncTwoTwo`,
  `RegressionTree.uniformWeightTwoTwo`: concrete example on `Fin 2 → Fin 2`.
-/

public section

namespace RegressionTree

open scoped RealInnerProductSpace Matrix

/-! ### Weighted $L^2(\nu)$ geometry on `Fin d → Fin B` -/

/-- Weighted $L^2(\nu)$ inner product of two functions on the finite grid `Fin d → Fin B`. -/
def weightedInner {d B : ℕ} (ν f g : (Fin d → Fin B) → ℝ) : ℝ :=
  ∑ x, ν x * f x * g x

/-- Definitional unfolding lemma for `weightedInner`. -/
theorem weightedInner_def {d B : ℕ} (ν f g : (Fin d → Fin B) → ℝ) :
    weightedInner ν f g = ∑ x, ν x * f x * g x := by rfl

/-- Weighted $L^2(\nu)$ squared norm of a function on the finite grid `Fin d → Fin B`. -/
def weightedNormSq {d B : ℕ} (ν f : (Fin d → Fin B) → ℝ) : ℝ :=
  ∑ x, ν x * (f x) ^ 2

/-- Definitional unfolding lemma for `weightedNormSq`. -/
theorem weightedNormSq_def {d B : ℕ} (ν f : (Fin d → Fin B) → ℝ) :
    weightedNormSq ν f = ∑ x, ν x * (f x) ^ 2 := by rfl

/-- The weighted inner product of a function with itself equals its weighted squared norm. -/
theorem weightedInner_self {d B : ℕ} (ν f : (Fin d → Fin B) → ℝ) :
    weightedInner ν f f = weightedNormSq ν f := by
  rw [weightedInner_def, weightedNormSq_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Symmetry of the weighted $L^2(\nu)$ inner product. -/
theorem weightedInner_comm {d B : ℕ} (ν f g : (Fin d → Fin B) → ℝ) :
    weightedInner ν f g = weightedInner ν g f := by
  rw [weightedInner_def, weightedInner_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Left additivity of the weighted $L^2(\nu)$ inner product. -/
theorem weightedInner_add_left {d B : ℕ} (ν f₁ f₂ g : (Fin d → Fin B) → ℝ) :
    weightedInner ν (f₁ + f₂) g = weightedInner ν f₁ g + weightedInner ν f₂ g := by
  simp only [weightedInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Right additivity of the weighted $L^2(\nu)$ inner product. -/
theorem weightedInner_add_right {d B : ℕ} (ν f g₁ g₂ : (Fin d → Fin B) → ℝ) :
    weightedInner ν f (g₁ + g₂) = weightedInner ν f g₁ + weightedInner ν f g₂ := by
  rw [weightedInner_comm, weightedInner_add_left, weightedInner_comm ν g₁, weightedInner_comm ν g₂]

/-- Left subtraction linearity of the weighted $L^2(\nu)$ inner product. -/
theorem weightedInner_sub_left {d B : ℕ} (ν f₁ f₂ g : (Fin d → Fin B) → ℝ) :
    weightedInner ν (f₁ - f₂) g = weightedInner ν f₁ g - weightedInner ν f₂ g := by
  simp only [weightedInner_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Right subtraction linearity of the weighted $L^2(\nu)$ inner product. -/
theorem weightedInner_sub_right {d B : ℕ} (ν f g₁ g₂ : (Fin d → Fin B) → ℝ) :
    weightedInner ν f (g₁ - g₂) = weightedInner ν f g₁ - weightedInner ν f g₂ := by
  rw [weightedInner_comm, weightedInner_sub_left, weightedInner_comm ν g₁, weightedInner_comm ν g₂]

/-- Left scalar linearity of the weighted $L^2(\nu)$ inner product. -/
theorem weightedInner_smul_left {d B : ℕ} (ν : (Fin d → Fin B) → ℝ) (c : ℝ)
    (f g : (Fin d → Fin B) → ℝ) :
    weightedInner ν (c • f) g = c * weightedInner ν f g := by
  simp only [weightedInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Right scalar linearity of the weighted $L^2(\nu)$ inner product. -/
theorem weightedInner_smul_right {d B : ℕ} (ν : (Fin d → Fin B) → ℝ) (c : ℝ)
    (f g : (Fin d → Fin B) → ℝ) :
    weightedInner ν f (c • g) = c * weightedInner ν f g := by
  rw [weightedInner_comm, weightedInner_smul_left, weightedInner_comm]

/-- Nonnegativity of the weighted squared norm for nonnegative weights. -/
theorem weightedNormSq_nonneg {d B : ℕ} {ν : (Fin d → Fin B) → ℝ} (hν : ∀ x, 0 ≤ ν x)
    (f : (Fin d → Fin B) → ℝ) : 0 ≤ weightedNormSq ν f := by
  rw [weightedNormSq_def]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hν x) (sq_nonneg (f x))

/-- For strictly positive weights, the weighted squared norm vanishes if and only if `f = 0`. -/
theorem weightedNormSq_eq_zero_iff {d B : ℕ} {ν : (Fin d → Fin B) → ℝ} (hν : ∀ x, 0 < ν x)
    (f : (Fin d → Fin B) → ℝ) : weightedNormSq ν f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [weightedNormSq_def] at h
    have hterm : ∀ x ∈ (Finset.univ : Finset (Fin d → Fin B)), ν x * (f x) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        mul_nonneg (le_of_lt (hν x)) (sq_nonneg (f x))).mp h
    ext x
    have hx := hterm x (Finset.mem_univ x)
    have hsq : (f x) ^ 2 = 0 := (mul_eq_zero.mp hx).resolve_left (ne_of_gt (hν x))
    exact sq_eq_zero_iff.mp hsq
  · rintro rfl
    simp [weightedNormSq_def]

/-- Expansion of the weighted squared norm of a sum. -/
theorem weightedNormSq_add {d B : ℕ} (ν f g : (Fin d → Fin B) → ℝ) :
    weightedNormSq ν (f + g) =
      weightedNormSq ν f + 2 * weightedInner ν f g + weightedNormSq ν g := by
  rw [← weightedInner_self, weightedInner_add_left, weightedInner_add_right,
    weightedInner_add_right, weightedInner_self, weightedInner_self, weightedInner_comm ν g f]
  ring

/-- Expansion of the weighted squared norm of a difference. -/
theorem weightedNormSq_sub {d B : ℕ} (ν f g : (Fin d → Fin B) → ℝ) :
    weightedNormSq ν (f - g) =
      weightedNormSq ν f - 2 * weightedInner ν f g + weightedNormSq ν g := by
  rw [← weightedInner_self, weightedInner_sub_left, weightedInner_sub_right,
    weightedInner_sub_right, weightedInner_self, weightedInner_self, weightedInner_comm ν g f]
  ring

/-- The square-root weighting linear map sending `f` to `x ↦ √(ν x) * f x` in
`EuclideanSpace ℝ (Fin d → Fin B)`. -/
noncomputable def weightedSqrtMap {d B : ℕ} (ν : (Fin d → Fin B) → ℝ) :
    ((Fin d → Fin B) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d → Fin B) where
  toFun f := WithLp.toLp 2 (fun x ↦ Real.sqrt (ν x) * f x)
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]

/-- Definitional unfolding lemma for `weightedSqrtMap`. -/
theorem weightedSqrtMap_def {d B : ℕ} (ν : (Fin d → Fin B) → ℝ) (f : (Fin d → Fin B) → ℝ) :
    weightedSqrtMap ν f = WithLp.toLp 2 (fun x ↦ Real.sqrt (ν x) * f x) := by rfl

/-- Coordinatewise evaluation of `weightedSqrtMap`. -/
@[simp] theorem weightedSqrtMap_apply {d B : ℕ} (ν : (Fin d → Fin B) → ℝ)
    (f : (Fin d → Fin B) → ℝ) (x : Fin d → Fin B) :
    weightedSqrtMap ν f x = Real.sqrt (ν x) * f x := by rfl

/-- The inverse square-root weighting linear map sending `v` to `x ↦ (√(ν x))⁻¹ * v x`. -/
noncomputable def weightedInvSqrtMap {d B : ℕ} (ν : (Fin d → Fin B) → ℝ) :
    EuclideanSpace ℝ (Fin d → Fin B) →ₗ[ℝ] ((Fin d → Fin B) → ℝ) where
  toFun v := fun x ↦ (Real.sqrt (ν x))⁻¹ * v x
  map_add' u v := by ext x; simp [mul_add]
  map_smul' c v := by ext x; simp [mul_left_comm]

/-- Definitional unfolding lemma for `weightedInvSqrtMap`. -/
theorem weightedInvSqrtMap_def {d B : ℕ} (ν : (Fin d → Fin B) → ℝ)
    (v : EuclideanSpace ℝ (Fin d → Fin B)) :
    weightedInvSqrtMap ν v = fun x ↦ (Real.sqrt (ν x))⁻¹ * v x := by rfl

/-- Coordinatewise evaluation of `weightedInvSqrtMap`. -/
@[simp] theorem weightedInvSqrtMap_apply {d B : ℕ} (ν : (Fin d → Fin B) → ℝ)
    (v : EuclideanSpace ℝ (Fin d → Fin B)) (x : Fin d → Fin B) :
    weightedInvSqrtMap ν v x = (Real.sqrt (ν x))⁻¹ * v x := by rfl

/-- For nonnegative weights, `weightedSqrtMap` maps the weighted inner product to the Euclidean
inner product on `EuclideanSpace ℝ (Fin d → Fin B)`. -/
theorem inner_weightedSqrtMap {d B : ℕ} {ν : (Fin d → Fin B) → ℝ} (hν : ∀ x, 0 ≤ ν x)
    (f g : (Fin d → Fin B) → ℝ) :
    ⟪weightedSqrtMap ν f, weightedSqrtMap ν g⟫ = weightedInner ν f g := by
  rw [PiLp.inner_apply, weightedInner_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial,
    weightedSqrtMap_apply, weightedSqrtMap_apply]
  calc
    Real.sqrt (ν x) * g x * (Real.sqrt (ν x) * f x)
        = (Real.sqrt (ν x) * Real.sqrt (ν x)) * f x * g x := by ring
    _ = ν x * f x * g x := by rw [Real.mul_self_sqrt (hν x)]

/-- For nonnegative weights, the squared Euclidean norm of `weightedSqrtMap ν f` equals
`weightedNormSq ν f`. -/
theorem norm_sq_weightedSqrtMap {d B : ℕ} {ν : (Fin d → Fin B) → ℝ} (hν : ∀ x, 0 ≤ ν x)
    (f : (Fin d → Fin B) → ℝ) :
    ‖weightedSqrtMap ν f‖ ^ 2 = weightedNormSq ν f := by
  rw [← real_inner_self_eq_norm_sq, inner_weightedSqrtMap hν, weightedInner_self]

/-- Left inverse identity `weightedInvSqrtMap ν (weightedSqrtMap ν f) = f` for positive weights. -/
theorem weightedInvSqrtMap_weightedSqrtMap {d B : ℕ} {ν : (Fin d → Fin B) → ℝ}
    (hν : ∀ x, 0 < ν x) (f : (Fin d → Fin B) → ℝ) :
    weightedInvSqrtMap ν (weightedSqrtMap ν f) = f := by
  ext x
  rw [weightedInvSqrtMap_apply, weightedSqrtMap_apply, ← mul_assoc,
    inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hν x))), one_mul]

/-- Right inverse identity `weightedSqrtMap ν (weightedInvSqrtMap ν v) = v` for positive weights. -/
theorem weightedSqrtMap_weightedInvSqrtMap {d B : ℕ} {ν : (Fin d → Fin B) → ℝ}
    (hν : ∀ x, 0 < ν x) (v : EuclideanSpace ℝ (Fin d → Fin B)) :
    weightedSqrtMap ν (weightedInvSqrtMap ν v) = v := by
  ext x
  rw [weightedSqrtMap_apply, weightedInvSqrtMap_apply, ← mul_assoc,
    mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hν x))), one_mul]

/-- For strictly positive weights, `weightedSqrtMap ν` is bijective. -/
theorem weightedSqrtMap_bijective {d B : ℕ} {ν : (Fin d → Fin B) → ℝ} (hν : ∀ x, 0 < ν x) :
    Function.Bijective (weightedSqrtMap ν) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨weightedInvSqrtMap ν, weightedInvSqrtMap_weightedSqrtMap hν,
      weightedSqrtMap_weightedInvSqrtMap hν⟩

/-! ### Leaf indicators and partition ensemble model (PEM) subspaces -/

/-- The indicator function of leaf cell `l` of regression tree `T`. -/
noncomputable def leafIndicator {d B : ℕ} (T : TreeStructure d B) (l : Fin T.numLeaves) :
    (Fin d → Fin B) → ℝ :=
  Set.indicator (T.leafCell l) (fun _ ↦ 1)

/-- Definitional unfolding lemma for `leafIndicator`. -/
theorem leafIndicator_def {d B : ℕ} (T : TreeStructure d B) (l : Fin T.numLeaves) :
    leafIndicator T l = Set.indicator (T.leafCell l) (fun _ ↦ 1) := by rfl

/-- Pointwise formula for `leafIndicator`. -/
@[simp] theorem leafIndicator_apply {d B : ℕ} (T : TreeStructure d B) (l : Fin T.numLeaves)
    (x : Fin d → Fin B) :
    leafIndicator T l x = if T.leafIndex x = l then 1 else 0 := by
  rw [leafIndicator_def, Set.indicator]
  by_cases hx : T.leafIndex x = l
  · have hmem : x ∈ T.leafCell l := (T.mem_leafCell_iff l x).mpr hx
    simp [hx, hmem]
  · have hnot : x ∉ T.leafCell l := by rwa [T.mem_leafCell_iff]
    simp [hx, hnot]

/-- At every grid point `x`, the leaf indicator functions of `T` sum to `1`. -/
theorem sum_leafIndicator_eq_one {d B : ℕ} (T : TreeStructure d B) (x : Fin d → Fin B) :
    ∑ l : Fin T.numLeaves, leafIndicator T l x = 1 := by
  simp

/-- Linear combination of leaf indicators with coefficients `μ` equals `T.eval μ`. -/
theorem sum_smul_leafIndicator_eq_eval {d B : ℕ} (T : TreeStructure d B)
    (μ : Fin T.numLeaves → ℝ) :
    ∑ l : Fin T.numLeaves, μ l • leafIndicator T l = T.eval μ := by
  ext x
  simp [Finset.sum_apply]

/-- The linear subspace of functions on `Fin d → Fin B` spanned by the leaf indicators of `T`. -/
noncomputable def treeSubspace {d B : ℕ} (T : TreeStructure d B) :
    Submodule ℝ ((Fin d → Fin B) → ℝ) :=
  Submodule.span ℝ (Set.range (leafIndicator T))

/-- Definitional unfolding lemma for `treeSubspace`. -/
theorem treeSubspace_def {d B : ℕ} (T : TreeStructure d B) :
    treeSubspace T = Submodule.span ℝ (Set.range (leafIndicator T)) := by rfl

/-- Every leaf indicator of `T` belongs to `treeSubspace T`. -/
theorem leafIndicator_mem_treeSubspace {d B : ℕ} (T : TreeStructure d B) (l : Fin T.numLeaves) :
    leafIndicator T l ∈ treeSubspace T :=
  Submodule.subset_span ⟨l, rfl⟩

private def treeEvalLin {d B : ℕ} (T : TreeStructure d B) :
    (Fin T.numLeaves → ℝ) →ₗ[ℝ] ((Fin d → Fin B) → ℝ) where
  toFun μ := T.eval μ
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

private theorem treeSubspace_eq_range_treeEvalLin {d B : ℕ} (T : TreeStructure d B) :
    treeSubspace T = LinearMap.range (treeEvalLin T) := by
  apply le_antisymm
  · rw [treeSubspace_def, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    refine ⟨fun l' ↦ if l' = l then 1 else 0, ?_⟩
    ext x
    simp [treeEvalLin]
  · rintro _ ⟨μ, rfl⟩
    change T.eval μ ∈ treeSubspace T
    rw [← sum_smul_leafIndicator_eq_eval T μ]
    exact Submodule.sum_mem _ fun l _ ↦
      Submodule.smul_mem _ (μ l) (leafIndicator_mem_treeSubspace T l)

/-- A function belongs to `treeSubspace T` if and only if it equals `T.eval μ` for some leaf
parameter vector `μ`. -/
theorem mem_treeSubspace_iff_exists_eval {d B : ℕ} (T : TreeStructure d B)
    (f : (Fin d → Fin B) → ℝ) :
    f ∈ treeSubspace T ↔ ∃ μ : Fin T.numLeaves → ℝ, f = T.eval μ := by
  rw [treeSubspace_eq_range_treeEvalLin]
  constructor
  · rintro ⟨μ, rfl⟩
    exact ⟨μ, rfl⟩
  · rintro ⟨μ, rfl⟩
    exact ⟨μ, rfl⟩

/-- Every constant function belongs to `treeSubspace T`. -/
theorem const_mem_treeSubspace {d B : ℕ} (T : TreeStructure d B) (c : ℝ) :
    (fun _ ↦ c) ∈ treeSubspace T := by
  rw [mem_treeSubspace_iff_exists_eval]
  exact ⟨fun _ ↦ c, by ext x; simp⟩

/-- The partition ensemble model (PEM) subspace associated with a tree structure ensemble `E`,
defined as the join of the constituent tree subspaces. -/
noncomputable def pemSubspace {d B m : ℕ} (E : TreeStructureEnsemble d B m) :
    Submodule ℝ ((Fin d → Fin B) → ℝ) :=
  ⨆ j : Fin m, treeSubspace (E j).val

/-- Definitional unfolding lemma for `pemSubspace`. -/
theorem pemSubspace_def {d B m : ℕ} (E : TreeStructureEnsemble d B m) :
    pemSubspace E = ⨆ j : Fin m, treeSubspace (E j).val := by rfl

/-- Each constituent tree subspace is contained in the PEM subspace. -/
theorem treeSubspace_le_pemSubspace {d B m : ℕ} (E : TreeStructureEnsemble d B m) (j : Fin m) :
    treeSubspace (E j).val ≤ pemSubspace E := by
  rw [pemSubspace_def]
  exact le_iSup (fun j : Fin m ↦ treeSubspace (E j).val) j

private def pemEvalLin {d B m : ℕ} (E : TreeStructureEnsemble d B m) :
    (E.LeafIdx → ℝ) →ₗ[ℝ] ((Fin d → Fin B) → ℝ) where
  toFun μ := E.eval μ
  map_add' _ _ := by ext x; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext x; simp [Finset.mul_sum]

private theorem pemSubspace_eq_range_pemEvalLin {d B m : ℕ} (E : TreeStructureEnsemble d B m) :
    pemSubspace E = LinearMap.range (pemEvalLin E) := by
  apply le_antisymm
  · rw [pemSubspace_def]
    refine iSup_le fun j ↦ ?_
    rw [treeSubspace_def, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    refine ⟨fun p ↦ if p = ⟨j, l⟩ then 1 else 0, ?_⟩
    ext x
    simp only [pemEvalLin, LinearMap.coe_mk, AddHom.coe_mk, TreeStructureEnsemble.eval_apply,
      leafIndicator_apply]
    have hterm : ∀ j' : Fin m,
        (if (⟨j', (E j').val.leafIndex x⟩ : E.LeafIdx) = ⟨j, l⟩ then (1 : ℝ) else 0) =
          if j' = j then (if (E j).val.leafIndex x = l then 1 else 0) else 0 := by
      intro j'
      by_cases hj : j' = j
      · subst hj; simp
      · simp [hj]
    simp [hterm]
  · rintro _ ⟨μ, rfl⟩
    have heq : pemEvalLin E μ = ∑ j : Fin m, (E j).val.eval (fun l ↦ μ ⟨j, l⟩) := by
      ext x
      simp [pemEvalLin, Finset.sum_apply]
    rw [heq]
    refine Submodule.sum_mem _ fun j _ ↦ treeSubspace_le_pemSubspace E j ?_
    exact (mem_treeSubspace_iff_exists_eval (E j).val _).mpr ⟨fun l ↦ μ ⟨j, l⟩, rfl⟩

/-- A function belongs to `pemSubspace E` if and only if it equals `E.eval μ` for some ensemble
leaf parameter vector `μ`. -/
theorem mem_pemSubspace_iff_exists_eval {d B m : ℕ} (E : TreeStructureEnsemble d B m)
    (f : (Fin d → Fin B) → ℝ) :
    f ∈ pemSubspace E ↔ ∃ μ : E.LeafIdx → ℝ, f = E.eval μ := by
  rw [pemSubspace_eq_range_pemEvalLin]
  constructor
  · rintro ⟨μ, rfl⟩
    exact ⟨μ, rfl⟩
  · rintro ⟨μ, rfl⟩
    exact ⟨μ, rfl⟩

/-- Every constant function belongs to `pemSubspace E` whenever the ensemble is nonempty. -/
theorem const_mem_pemSubspace {d B m : ℕ} (hm : 0 < m) (E : TreeStructureEnsemble d B m)
    (c : ℝ) : (fun _ ↦ c) ∈ pemSubspace E :=
  treeSubspace_le_pemSubspace E ⟨0, hm⟩ (const_mem_treeSubspace (E ⟨0, hm⟩).val c)

/-- The leaf indicators of a proper regression tree are linearly independent over `ℝ`. -/
theorem linearIndependent_leafIndicator_of_proper {d B : ℕ} {T : TreeStructure d B}
    (hT : T.Proper) : LinearIndependent ℝ (leafIndicator T) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg l
  obtain ⟨x, hx⟩ := T.leafCell_nonempty_of_proper hT l
  have hidx : T.leafIndex x = l := (T.mem_leafCell_iff l x).mp hx
  have hval := congrFun hg x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, leafIndicator_apply, hidx,
    Pi.zero_apply] at hval
  simpa using hval

/-- The dimension of `treeSubspace T` for a proper regression tree equals its number of leaves. -/
theorem finrank_treeSubspace_of_proper {d B : ℕ} {T : TreeStructure d B} (hT : T.Proper) :
    Module.finrank ℝ (treeSubspace T) = T.numLeaves := by
  rw [treeSubspace_def, finrank_span_eq_card (linearIndependent_leafIndicator_of_proper hT),
    Fintype.card_fin]

/-! ### Orthogonal projection, squared bias, and degrees of freedom -/

/-- The weighted $L^2(\nu)$ orthogonal projection of `f` onto `pemSubspace E`. -/
noncomputable def pemProj {d B m : ℕ} (ν : (Fin d → Fin B) → ℝ)
    (E : TreeStructureEnsemble d B m) (f : (Fin d → Fin B) → ℝ) : (Fin d → Fin B) → ℝ :=
  weightedInvSqrtMap ν
    ((Submodule.orthogonalProjectionOnto
      ((pemSubspace E).map (weightedSqrtMap ν)) (weightedSqrtMap ν f)).val)

/-- Definitional unfolding lemma for `pemProj`. -/
theorem pemProj_def {d B m : ℕ} (ν : (Fin d → Fin B) → ℝ)
    (E : TreeStructureEnsemble d B m) (f : (Fin d → Fin B) → ℝ) :
    pemProj ν E f = weightedInvSqrtMap ν
      ((Submodule.orthogonalProjectionOnto
        ((pemSubspace E).map (weightedSqrtMap ν)) (weightedSqrtMap ν f)).val) := by rfl

/-- The weighted $L^2(\nu)$ squared approximation bias of ensemble `E` for target `f`. -/
noncomputable def pemBiasSq {d B m : ℕ} (ν : (Fin d → Fin B) → ℝ)
    (E : TreeStructureEnsemble d B m) (f : (Fin d → Fin B) → ℝ) : ℝ :=
  weightedNormSq ν (f - pemProj ν E f)

/-- Definitional unfolding lemma for `pemBiasSq`. -/
theorem pemBiasSq_def {d B m : ℕ} (ν : (Fin d → Fin B) → ℝ)
    (E : TreeStructureEnsemble d B m) (f : (Fin d → Fin B) → ℝ) :
    pemBiasSq ν E f = weightedNormSq ν (f - pemProj ν E f) := by rfl

/-- The degrees of freedom of ensemble `E`, defined as the real dimension of `pemSubspace E`. -/
noncomputable def pemDf {d B m : ℕ} (E : TreeStructureEnsemble d B m) : ℕ :=
  Module.finrank ℝ (pemSubspace E)

/-- Definitional unfolding lemma for `pemDf`. -/
theorem pemDf_def {d B m : ℕ} (E : TreeStructureEnsemble d B m) :
    pemDf E = Module.finrank ℝ (pemSubspace E) := by rfl

/-- For strictly positive weights, `pemProj ν E f` lies in `pemSubspace E`. -/
theorem pemProj_mem {d B m : ℕ} {ν : (Fin d → Fin B) → ℝ} (hν : ∀ x, 0 < ν x)
    (E : TreeStructureEnsemble d B m) (f : (Fin d → Fin B) → ℝ) :
    pemProj ν E f ∈ pemSubspace E := by
  rw [pemProj_def]
  have hmem := (Submodule.orthogonalProjectionOnto
    ((pemSubspace E).map (weightedSqrtMap ν)) (weightedSqrtMap ν f)).property
  obtain ⟨g, hg, hgv⟩ := Submodule.mem_map.mp hmem
  rw [← hgv, weightedInvSqrtMap_weightedSqrtMap hν g]
  exact hg

/-- For strictly positive weights, the residual `f - pemProj ν E f` is weighted-orthogonal to
every element of `pemSubspace E`. -/
theorem weightedInner_sub_pemProj_eq_zero {d B m : ℕ} {ν : (Fin d → Fin B) → ℝ}
    (hν : ∀ x, 0 < ν x) (E : TreeStructureEnsemble d B m) (f : (Fin d → Fin B) → ℝ)
    {g : (Fin d → Fin B) → ℝ} (hg : g ∈ pemSubspace E) :
    weightedInner ν (f - pemProj ν E f) g = 0 := by
  have hν₀ : ∀ x, 0 ≤ ν x := fun x ↦ le_of_lt (hν x)
  rw [← inner_weightedSqrtMap hν₀, map_sub, pemProj_def, weightedSqrtMap_weightedInvSqrtMap hν]
  set K := (pemSubspace E).map (weightedSqrtMap ν)
  have hgK : weightedSqrtMap ν g ∈ K := Submodule.mem_map_of_mem hg
  have hortho : weightedSqrtMap ν f - K.starProjection (weightedSqrtMap ν f) ∈ Kᗮ :=
    Submodule.sub_starProjection_mem_orthogonal (weightedSqrtMap ν f)
  rw [Submodule.starProjection_apply] at hortho
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal K _).mp hortho (weightedSqrtMap ν g) hgK

/-- Uniqueness of the weighted $L^2(\nu)$ orthogonal projection onto `pemSubspace E`. -/
theorem pemProj_eq_of_mem_of_ortho {d B m : ℕ} {ν : (Fin d → Fin B) → ℝ}
    (hν : ∀ x, 0 < ν x) (E : TreeStructureEnsemble d B m) (f : (Fin d → Fin B) → ℝ)
    {p : (Fin d → Fin B) → ℝ} (hp : p ∈ pemSubspace E)
    (hortho : ∀ g ∈ pemSubspace E, weightedInner ν (f - p) g = 0) :
    pemProj ν E f = p := by
  have hdiff : pemProj ν E f - p ∈ pemSubspace E :=
    Submodule.sub_mem _ (pemProj_mem hν E f) hp
  have h1 : weightedInner ν (f - pemProj ν E f) (pemProj ν E f - p) = 0 :=
    weightedInner_sub_pemProj_eq_zero hν E f hdiff
  have h2 : weightedInner ν (f - p) (pemProj ν E f - p) = 0 :=
    hortho (pemProj ν E f - p) hdiff
  have hsub : (f - p) - (f - pemProj ν E f) = pemProj ν E f - p := by abel
  have h0 : weightedInner ν ((f - p) - (f - pemProj ν E f)) (pemProj ν E f - p) = 0 := by
    rw [weightedInner_sub_left, h2, h1, sub_self]
  rw [hsub, weightedInner_self] at h0
  exact sub_eq_zero.mp ((weightedNormSq_eq_zero_iff hν _).mp h0)

/-- The weighted projection leaves every element of `pemSubspace E` fixed. -/
theorem pemProj_eq_self_of_mem {d B m : ℕ} {ν : (Fin d → Fin B) → ℝ}
    (hν : ∀ x, 0 < ν x) (E : TreeStructureEnsemble d B m) {f : (Fin d → Fin B) → ℝ}
    (hf : f ∈ pemSubspace E) : pemProj ν E f = f := by
  refine pemProj_eq_of_mem_of_ortho hν E f hf fun g _ ↦ ?_
  simp [weightedInner_def]

/-- Squared approximation bias is nonnegative for nonnegative weights. -/
theorem pemBiasSq_nonneg {d B m : ℕ} {ν : (Fin d → Fin B) → ℝ} (hν : ∀ x, 0 ≤ ν x)
    (E : TreeStructureEnsemble d B m) (f : (Fin d → Fin B) → ℝ) :
    0 ≤ pemBiasSq ν E f := by
  rw [pemBiasSq_def]
  exact weightedNormSq_nonneg hν _

/-- For strictly positive weights, squared approximation bias vanishes if and only if `f` lies in
`pemSubspace E`. -/
theorem pemBiasSq_eq_zero_iff {d B m : ℕ} {ν : (Fin d → Fin B) → ℝ} (hν : ∀ x, 0 < ν x)
    (E : TreeStructureEnsemble d B m) (f : (Fin d → Fin B) → ℝ) :
    pemBiasSq ν E f = 0 ↔ f ∈ pemSubspace E := by
  rw [pemBiasSq_def, weightedNormSq_eq_zero_iff hν, sub_eq_zero]
  constructor
  · intro h
    rw [h]
    exact pemProj_mem hν E f
  · intro hf
    exact (pemProj_eq_self_of_mem hν E hf).symm

/-- Pythagorean decomposition of the weighted squared norm with respect to `pemProj`. -/
theorem pemBiasSq_pythagoras {d B m : ℕ} {ν : (Fin d → Fin B) → ℝ} (hν : ∀ x, 0 < ν x)
    (E : TreeStructureEnsemble d B m) (f : (Fin d → Fin B) → ℝ) :
    weightedNormSq ν f = weightedNormSq ν (pemProj ν E f) + pemBiasSq ν E f := by
  have hsplit : f = pemProj ν E f + (f - pemProj ν E f) := by abel
  have hortho : weightedInner ν (pemProj ν E f) (f - pemProj ν E f) = 0 := by
    rw [weightedInner_comm]
    exact weightedInner_sub_pemProj_eq_zero hν E f (pemProj_mem hν E f)
  rw [pemBiasSq_def]
  conv_lhs => rw [hsplit]
  rw [weightedNormSq_add, hortho]
  ring

/-- `pemProj ν E f` minimizes the weighted squared distance to `f` over `pemSubspace E`. -/
theorem pemBiasSq_le_weightedNormSq_sub {d B m : ℕ} {ν : (Fin d → Fin B) → ℝ}
    (hν : ∀ x, 0 < ν x) (E : TreeStructureEnsemble d B m) (f : (Fin d → Fin B) → ℝ)
    {g : (Fin d → Fin B) → ℝ} (hg : g ∈ pemSubspace E) :
    pemBiasSq ν E f ≤ weightedNormSq ν (f - g) := by
  have hsplit : f - g = (f - pemProj ν E f) + (pemProj ν E f - g) := by abel
  have hmem : pemProj ν E f - g ∈ pemSubspace E :=
    Submodule.sub_mem _ (pemProj_mem hν E f) hg
  have hortho : weightedInner ν (f - pemProj ν E f) (pemProj ν E f - g) = 0 :=
    weightedInner_sub_pemProj_eq_zero hν E f hmem
  have hnonneg : 0 ≤ weightedNormSq ν (pemProj ν E f - g) :=
    weightedNormSq_nonneg (fun x ↦ le_of_lt (hν x)) _
  rw [pemBiasSq_def, hsplit, weightedNormSq_add, hortho]
  linarith

/-- Enlarging the PEM subspace cannot increase the squared approximation bias. -/
theorem pemBiasSq_antitone {d B m₁ m₂ : ℕ} {ν : (Fin d → Fin B) → ℝ} (hν : ∀ x, 0 < ν x)
    {E₁ : TreeStructureEnsemble d B m₁} {E₂ : TreeStructureEnsemble d B m₂}
    (hle : pemSubspace E₁ ≤ pemSubspace E₂) (f : (Fin d → Fin B) → ℝ) :
    pemBiasSq ν E₂ f ≤ pemBiasSq ν E₁ f := by
  rw [pemBiasSq_def ν E₁ f]
  exact pemBiasSq_le_weightedNormSq_sub hν E₂ f (hle (pemProj_mem hν E₁ f))

/-- For a single-tree ensemble, the degrees of freedom equal the tree's number of leaves. -/
theorem pemDf_single_eq_numLeaves {d B : ℕ} (T : ProperTreeStructure d B) :
    pemDf (fun _ : Fin 1 ↦ T) = T.val.numLeaves := by
  rw [pemDf_def, pemSubspace_def, iSup_const]
  exact finrank_treeSubspace_of_proper T.property

/-- The degrees of freedom of an ensemble never exceed its total number of leaves. -/
theorem pemDf_le_totalLeaves {d B m : ℕ} (E : TreeStructureEnsemble d B m) :
    pemDf E ≤ E.totalLeaves := by
  rw [pemDf_def, pemSubspace_eq_range_pemEvalLin]
  have hle : Module.finrank ℝ (LinearMap.range (pemEvalLin E)) ≤
      Module.finrank ℝ (E.LeafIdx → ℝ) :=
    LinearMap.finrank_range_le (pemEvalLin E)
  rw [Module.finrank_fintype_fun_eq_card, TreeStructureEnsemble.card_leafIdx] at hle
  exact hle

/-- For a probability weight `ν`, the weighted projection onto the trivial ensemble is the
constant function equal to the `ν`-mean `∑ x, ν x * f x`. -/
theorem pemProj_trivial {d B m : ℕ} [NeZero B] (hm : 0 < m)
    {ν : (Fin d → Fin B) → ℝ} (hν : ∀ x, 0 < ν x) (hsum : ∑ x, ν x = 1)
    (f : (Fin d → Fin B) → ℝ) :
    pemProj ν (TreeStructureEnsemble.trivial (d := d) (B := B) (m := m)) f =
      fun _ ↦ ∑ x, ν x * f x := by
  set E := TreeStructureEnsemble.trivial (d := d) (B := B) (m := m)
  set μbar : ℝ := ∑ x, ν x * f x
  let p : (Fin d → Fin B) → ℝ := fun _ ↦ μbar
  refine pemProj_eq_of_mem_of_ortho hν E f (const_mem_pemSubspace hm E μbar) fun g hg ↦ ?_
  obtain ⟨μ, rfl⟩ := (mem_pemSubspace_iff_exists_eval E g).mp hg
  let x₀ : Fin d → Fin B := fun _ ↦ 0
  have hidx : ∀ (j : Fin m) (x : Fin d → Fin B),
      (E j).val.leafIndex x = (E j).val.leafIndex x₀ := by
    intro j x
    have hnum : (E j).val.numLeaves = 1 := by
      rw [show E j = ProperTreeStructure.trivial from TreeStructureEnsemble.trivial_apply j,
        ProperTreeStructure.trivial_val, TreeStructure.numLeaves_leaf]
    exact Fin.ext (by omega)
  have hgconst : ∀ x, E.eval μ x = E.eval μ x₀ := fun x ↦ by
    simp only [TreeStructureEnsemble.eval_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hidx j x]
  set c : ℝ := E.eval μ x₀
  rw [weightedInner_def]
  calc
    ∑ x, ν x * (f - p) x * E.eval μ x
        = ∑ x, c * (ν x * f x - μbar * ν x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hgconst x, Pi.sub_apply]
          dsimp only [p]
          ring
    _ = c * ((∑ x, ν x * f x) - μbar * (∑ x, ν x)) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = 0 := by
          rw [hsum]
          ring

/-- For a probability weight `ν`, the squared bias of the trivial ensemble equals the
`ν`-variance `weightedNormSq ν f - (∑ x, ν x * f x) ^ 2`. -/
theorem pemBiasSq_trivial_eq_var {d B m : ℕ} [NeZero B] (hm : 0 < m)
    {ν : (Fin d → Fin B) → ℝ} (hν : ∀ x, 0 < ν x) (hsum : ∑ x, ν x = 1)
    (f : (Fin d → Fin B) → ℝ) :
    pemBiasSq ν (TreeStructureEnsemble.trivial (d := d) (B := B) (m := m)) f =
      weightedNormSq ν f - (∑ x, ν x * f x) ^ 2 := by
  have hpyth := pemBiasSq_pythagoras hν
    (TreeStructureEnsemble.trivial (d := d) (B := B) (m := m)) f
  rw [pemProj_trivial hm hν hsum f] at hpyth
  have hnorm : weightedNormSq ν (fun _ ↦ ∑ x, ν x * f x) = (∑ x, ν x * f x) ^ 2 := by
    rw [weightedNormSq_def, ← Finset.sum_mul, hsum, one_mul]
  linarith

/-! ### Ensemble dimension and optimal TSE collections -/

/-- The `m`-ensemble dimension of `f`: the minimum degrees of freedom among all `m`-tree
ensembles whose PEM subspace contains `f`. -/
noncomputable def ensembleDim {d B : ℕ} (m : ℕ) (f : (Fin d → Fin B) → ℝ) : ℕ :=
  sInf {k : ℕ | ∃ E : TreeStructureEnsemble d B m, f ∈ pemSubspace E ∧ pemDf E = k}

/-- Definitional unfolding lemma for `ensembleDim`. -/
theorem ensembleDim_def {d B : ℕ} (m : ℕ) (f : (Fin d → Fin B) → ℝ) :
    ensembleDim m f =
      sInf {k : ℕ | ∃ E : TreeStructureEnsemble d B m, f ∈ pemSubspace E ∧ pemDf E = k} := by rfl

/-- The set of `k`-suboptimal `m`-tree ensembles representing `f` with degrees of freedom at
most `ensembleDim m f + k`. -/
def optTSE {d B : ℕ} (m : ℕ) (f : (Fin d → Fin B) → ℝ) (k : ℕ) :
    Set (TreeStructureEnsemble d B m) :=
  {E | f ∈ pemSubspace E ∧ pemDf E ≤ ensembleDim m f + k}

/-- Definitional unfolding lemma for `optTSE`. -/
theorem optTSE_def {d B : ℕ} (m : ℕ) (f : (Fin d → Fin B) → ℝ) (k : ℕ) :
    optTSE m f k = {E | f ∈ pemSubspace E ∧ pemDf E ≤ ensembleDim m f + k} := by rfl

/-- Membership characterization for `optTSE`. -/
@[simp] theorem mem_optTSE_iff {d B : ℕ} (m : ℕ) (f : (Fin d → Fin B) → ℝ) (k : ℕ)
    (E : TreeStructureEnsemble d B m) :
    E ∈ optTSE m f k ↔ f ∈ pemSubspace E ∧ pemDf E ≤ ensembleDim m f + k := by rfl

/-- The set of all `m`-tree ensembles whose PEM subspace contains `f`. -/
def optTSEInf {d B : ℕ} (m : ℕ) (f : (Fin d → Fin B) → ℝ) :
    Set (TreeStructureEnsemble d B m) :=
  {E | f ∈ pemSubspace E}

/-- Definitional unfolding lemma for `optTSEInf`. -/
theorem optTSEInf_def {d B : ℕ} (m : ℕ) (f : (Fin d → Fin B) → ℝ) :
    optTSEInf m f = {E | f ∈ pemSubspace E} := by rfl

/-- Membership characterization for `optTSEInf`. -/
@[simp] theorem mem_optTSEInf_iff {d B : ℕ} (m : ℕ) (f : (Fin d → Fin B) → ℝ)
    (E : TreeStructureEnsemble d B m) :
    E ∈ optTSEInf m f ↔ f ∈ pemSubspace E := by rfl

/-- Every function on a nonempty finite grid lies in the PEM subspace of some `m`-tree ensemble
whenever `m > 0`. -/
theorem exists_mem_pemSubspace {d B m : ℕ} [NeZero B] (hm : 0 < m)
    (f : (Fin d → Fin B) → ℝ) :
    ∃ E : TreeStructureEnsemble d B m, f ∈ pemSubspace E := by
  obtain ⟨T, hsing⟩ := exists_proper_singleton_leaves d B
  have hbij := (leafIndex_bijective_of_singleton_leaves hsing).1
  let e := Equiv.ofBijective T.val.leafIndex hbij
  refine ⟨fun _ ↦ T, treeSubspace_le_pemSubspace (fun _ ↦ T) ⟨0, hm⟩ ?_⟩
  rw [mem_treeSubspace_iff_exists_eval]
  refine ⟨fun l ↦ f (e.symm l), ?_⟩
  ext x
  simp [e]

/-- The `m`-ensemble dimension of `f` is bounded above by the degrees of freedom of any `m`-tree
ensemble representing `f`. -/
theorem ensembleDim_le_pemDf {d B m : ℕ} {f : (Fin d → Fin B) → ℝ}
    {E : TreeStructureEnsemble d B m} (hf : f ∈ pemSubspace E) :
    ensembleDim m f ≤ pemDf E := by
  rw [ensembleDim_def]
  exact Nat.sInf_le ⟨E, hf, rfl⟩

/-- Whenever `B ≠ 0` and `m > 0`, there exists an optimal `m`-tree ensemble achieving the
`m`-ensemble dimension of `f`. -/
theorem optTSE_zero_nonempty {d B m : ℕ} [NeZero B] (hm : 0 < m)
    (f : (Fin d → Fin B) → ℝ) : (optTSE m f 0).Nonempty := by
  obtain ⟨E₀, hE₀⟩ := exists_mem_pemSubspace hm f
  have hne :
      {k : ℕ | ∃ E : TreeStructureEnsemble d B m, f ∈ pemSubspace E ∧ pemDf E = k}.Nonempty :=
    ⟨pemDf E₀, E₀, hE₀, rfl⟩
  obtain ⟨E, hEf, hEdf⟩ := Nat.sInf_mem hne
  exact ⟨E, hEf, by rw [ensembleDim_def, add_zero]; exact le_of_eq hEdf⟩

/-- The `k`-suboptimal TSE sets are monotone in `k`. -/
theorem optTSE_mono {d B m : ℕ} (f : (Fin d → Fin B) → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    optTSE m f k₁ ⊆ optTSE m f k₂ := by
  intro E hE
  exact ⟨hE.1, le_trans hE.2 (Nat.add_le_add_left hk _)⟩

/-- The union of `optTSE m f k` over all `k : ℕ` equals `optTSEInf m f`. -/
theorem iUnion_optTSE_eq_optTSEInf {d B m : ℕ} (f : (Fin d → Fin B) → ℝ) :
    ⋃ k : ℕ, optTSE m f k = optTSEInf m f := by
  ext E
  simp only [Set.mem_iUnion, mem_optTSE_iff, mem_optTSEInf_iff]
  constructor
  · rintro ⟨_, hf, _⟩
    exact hf
  · intro hf
    exact ⟨pemDf E, hf, Nat.le_add_left (pemDf E) (ensembleDim m f)⟩

/-- Increasing the ensemble size `m` cannot increase the `m`-ensemble dimension of `f`. -/
theorem ensembleDim_antitone_m {d B m₁ m₂ : ℕ} [NeZero B] (hle : m₁ ≤ m₂) (hm₁ : 0 < m₁)
    (f : (Fin d → Fin B) → ℝ) :
    ensembleDim m₂ f ≤ ensembleDim m₁ f := by
  obtain ⟨E₁, hE₁f, hE₁df⟩ := optTSE_zero_nonempty hm₁ f
  let E₂ : TreeStructureEnsemble d B m₂ :=
    fun j ↦ if h : j.val < m₁ then E₁ ⟨j.val, h⟩ else E₁ ⟨0, hm₁⟩
  have hsub : pemSubspace E₂ = pemSubspace E₁ := by
    apply le_antisymm
    · rw [pemSubspace_def]
      refine iSup_le fun j ↦ ?_
      dsimp only [E₂]
      split_ifs with hj
      · exact treeSubspace_le_pemSubspace E₁ ⟨j.val, hj⟩
      · exact treeSubspace_le_pemSubspace E₁ ⟨0, hm₁⟩
    · rw [pemSubspace_def]
      refine iSup_le fun j ↦ ?_
      have hj : j.val < m₂ := lt_of_lt_of_le j.isLt hle
      have heq : E₂ ⟨j.val, hj⟩ = E₁ j := by
        dsimp only [E₂]
        simp [j.isLt]
      rw [← heq]
      exact treeSubspace_le_pemSubspace E₂ ⟨j.val, hj⟩
  have hE₂f : f ∈ pemSubspace E₂ := hsub.symm ▸ hE₁f
  have hE₂df : pemDf E₂ = pemDf E₁ := by rw [pemDf_def, pemDf_def, hsub]
  calc
    ensembleDim m₂ f ≤ pemDf E₂ := ensembleDim_le_pemDf hE₂f
    _ = pemDf E₁ := hE₂df
    _ ≤ ensembleDim m₁ f := by simpa using hE₁df

/-! ### Empirical projection and Bayesian Information Criterion (BIC) -/

/-- The column space of the ensemble design matrix `E.designMatrix X` inside
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def empiricalColSpace {d B m n : ℕ} (E : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range (E.designMatrix X).toEuclideanLin

/-- Definitional unfolding lemma for `empiricalColSpace`. -/
theorem empiricalColSpace_def {d B m n : ℕ} (E : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) :
    empiricalColSpace E X = LinearMap.range (E.designMatrix X).toEuclideanLin := by rfl

/-- A vector lies in `empiricalColSpace E X` if and only if it is the restriction of some
function in `pemSubspace E` to the design points `X`. -/
theorem mem_empiricalColSpace_iff_exists_eval {d B m n : ℕ} (E : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ empiricalColSpace E X ↔
      ∃ f ∈ pemSubspace E, v = WithLp.toLp 2 (fun i ↦ f (X i)) := by
  rw [empiricalColSpace_def, LinearMap.mem_range]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨E.eval (WithLp.ofLp u), (mem_pemSubspace_iff_exists_eval E _).mpr ⟨_, rfl⟩, ?_⟩
    ext i
    exact TreeStructureEnsemble.designMatrix_mulVec_eq_eval E X (WithLp.ofLp u) i
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨μ, rfl⟩ := (mem_pemSubspace_iff_exists_eval E f).mp hf
    refine ⟨WithLp.toLp 2 μ, ?_⟩
    ext i
    exact TreeStructureEnsemble.designMatrix_mulVec_eq_eval E X μ i

/-- The orthogonal projection onto the empirical design column space `empiricalColSpace E X`. -/
noncomputable def empiricalProj {d B m n : ℕ} (E : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (empiricalColSpace E X).starProjection

/-- Definitional unfolding lemma for `empiricalProj`. -/
theorem empiricalProj_def {d B m n : ℕ} (E : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) :
    empiricalProj E X = (empiricalColSpace E X).starProjection := by rfl

/-- The Bayesian Information Criterion (BIC) of ensemble `E` for design `X`, response vector `y`,
and noise variance `σsq`. -/
noncomputable def bic {d B m n : ℕ} (E : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n)) (σsq : ℝ) : ℝ :=
  ‖y - empiricalProj E X y‖ ^ 2 / σsq +
    (pemDf E : ℝ) * Real.log (n : ℝ) +
    Real.log (2 * Real.pi * σsq) * (n : ℝ)

/-- Definitional unfolding lemma for `bic`. -/
theorem bic_def {d B m n : ℕ} (E : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n)) (σsq : ℝ) :
    bic E X y σsq =
      ‖y - empiricalProj E X y‖ ^ 2 / σsq +
        (pemDf E : ℝ) * Real.log (n : ℝ) +
        Real.log (2 * Real.pi * σsq) * (n : ℝ) := by rfl

/-- The BIC difference `bic E X y σsq - bic E' X y σsq` between two ensembles. -/
noncomputable def bicDiff {d B m n : ℕ} (E E' : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n)) (σsq : ℝ) : ℝ :=
  bic E X y σsq - bic E' X y σsq

/-- Definitional unfolding lemma for `bicDiff`. -/
theorem bicDiff_def {d B m n : ℕ} (E E' : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n)) (σsq : ℝ) :
    bicDiff E E' X y σsq = bic E X y σsq - bic E' X y σsq := by rfl

/-- Pythagorean identity for the empirical residual squared norm. -/
theorem norm_sq_sub_empiricalProj {d B m n : ℕ} (E : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n)) :
    ‖y - empiricalProj E X y‖ ^ 2 = ‖y‖ ^ 2 - ‖empiricalProj E X y‖ ^ 2 := by
  set K := empiricalColSpace E X
  have hmem : empiricalProj E X y ∈ K := by
    rw [empiricalProj_def, Submodule.starProjection_apply]
    exact (K.orthogonalProjectionOnto y).property
  have hortho : ⟪empiricalProj E X y, y - empiricalProj E X y⟫ = 0 := by
    have hsub : y - empiricalProj E X y ∈ Kᗮ := by
      rw [empiricalProj_def]
      exact Submodule.sub_starProjection_mem_orthogonal y
    exact (Submodule.mem_orthogonal K _).mp hsub (empiricalProj E X y) hmem
  have hpyth : ‖y‖ ^ 2 = ‖empiricalProj E X y‖ ^ 2 + ‖y - empiricalProj E X y‖ ^ 2 := by
    have hsplit : y = empiricalProj E X y + (y - empiricalProj E X y) := by abel
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, hortho]
    ring
  linarith

/-- Simplified formula for the BIC difference between two ensembles, cancelling the constant
log-likelihood term and rewriting the residual difference via Pythagoras. -/
theorem bicDiff_eq {d B m n : ℕ} (E E' : TreeStructureEnsemble d B m)
    (X : Fin n → Fin d → Fin B) (y : EuclideanSpace ℝ (Fin n)) (σsq : ℝ) :
    bicDiff E E' X y σsq =
      (‖empiricalProj E' X y‖ ^ 2 - ‖empiricalProj E X y‖ ^ 2) / σsq +
        ((pemDf E : ℝ) - (pemDf E' : ℝ)) * Real.log (n : ℝ) := by
  rw [bicDiff_def, bic_def, bic_def, norm_sq_sub_empiricalProj E X y,
    norm_sq_sub_empiricalProj E' X y]
  ring

/-- Two ensembles with identical PEM subspaces induce identical empirical column spaces. -/
theorem empiricalColSpace_eq_of_pemSubspace_eq {d B m₁ m₂ n : ℕ}
    {E₁ : TreeStructureEnsemble d B m₁} {E₂ : TreeStructureEnsemble d B m₂}
    (h : pemSubspace E₁ = pemSubspace E₂) (X : Fin n → Fin d → Fin B) :
    empiricalColSpace E₁ X = empiricalColSpace E₂ X := by
  ext v
  rw [mem_empiricalColSpace_iff_exists_eval, mem_empiricalColSpace_iff_exists_eval, h]

/-- Two ensembles with identical PEM subspaces have identical BIC values on every dataset. -/
theorem bic_eq_of_pemSubspace_eq {d B m₁ m₂ n : ℕ}
    {E₁ : TreeStructureEnsemble d B m₁} {E₂ : TreeStructureEnsemble d B m₂}
    (h : pemSubspace E₁ = pemSubspace E₂) (X : Fin n → Fin d → Fin B)
    (y : EuclideanSpace ℝ (Fin n)) (σsq : ℝ) :
    bic E₁ X y σsq = bic E₂ X y σsq := by
  have hcol : empiricalColSpace E₁ X = empiricalColSpace E₂ X :=
    empiricalColSpace_eq_of_pemSubspace_eq h X
  have hdf : pemDf E₁ = pemDf E₂ := by rw [pemDf_def, pemDf_def, h]
  have hproj : empiricalProj E₁ X = empiricalProj E₂ X := by
    rw [empiricalProj_def, empiricalProj_def, hcol]
  rw [bic_def, bic_def, hproj, hdf]

/-! ### Discrete knots and coordinatewise jump locations -/

/-- A grid index `t : Fin B` is a knot of a one-dimensional function `g : Fin B → ℝ` if `t + 1`
lies in `Fin B` and `g` changes value between `t` and `t + 1`. -/
def IsKnot {B : ℕ} (g : Fin B → ℝ) (t : Fin B) : Prop :=
  ∃ h : t.val + 1 < B, g t ≠ g ⟨t.val + 1, h⟩

/-- Unapplied definitional unfolding lemma for `IsKnot`. -/
theorem isKnot_def {B : ℕ} (g : Fin B → ℝ) :
    IsKnot g = fun t ↦ ∃ h : t.val + 1 < B, g t ≠ g ⟨t.val + 1, h⟩ := by rfl

/-- Pointwise characterization of `IsKnot`. -/
theorem isKnot_iff {B : ℕ} (g : Fin B → ℝ) (t : Fin B) :
    IsKnot g t ↔ ∃ h : t.val + 1 < B, g t ≠ g ⟨t.val + 1, h⟩ := by rfl

/-- A grid point `x` is a jump location of `f` along coordinate `i` if incrementing `x i` by `1`
stays in `Fin B` and changes the value of `f`. -/
def IsJumpLocation {d B : ℕ} (f : (Fin d → Fin B) → ℝ) (i : Fin d)
    (x : Fin d → Fin B) : Prop :=
  ∃ h : (x i).val + 1 < B, f x ≠ f (Function.update x i ⟨(x i).val + 1, h⟩)

/-- Unapplied definitional unfolding lemma for `IsJumpLocation`. -/
theorem isJumpLocation_def {d B : ℕ} (f : (Fin d → Fin B) → ℝ) (i : Fin d) :
    IsJumpLocation f i =
      fun x ↦ ∃ h : (x i).val + 1 < B, f x ≠ f (Function.update x i ⟨(x i).val + 1, h⟩) := by
  rfl

/-- Pointwise characterization of `IsJumpLocation`. -/
theorem isJumpLocation_iff {d B : ℕ} (f : (Fin d → Fin B) → ℝ) (i : Fin d)
    (x : Fin d → Fin B) :
    IsJumpLocation f i x ↔
      ∃ h : (x i).val + 1 < B, f x ≠ f (Function.update x i ⟨(x i).val + 1, h⟩) := by rfl

/-- A jump location of `f` along coordinate `i` at `x` is equivalently a knot of the coordinate
slice `s ↦ f (Function.update x i s)` at `x i`. -/
theorem isJumpLocation_iff_isKnot_slice {d B : ℕ} (f : (Fin d → Fin B) → ℝ) (i : Fin d)
    (x : Fin d → Fin B) :
    IsJumpLocation f i x ↔ IsKnot (fun s ↦ f (Function.update x i s)) (x i) := by
  simp [isJumpLocation_iff, isKnot_iff]

/-! ### Concrete example on `Fin 2 → Fin 2` -/

/-- A single-tree ensemble built from `exampleTreeTwoTwo` on `Fin 2 → Fin 2`. -/
def exampleEnsembleTwoTwo : TreeStructureEnsemble 2 2 1 :=
  fun _ ↦ exampleTreeTwoTwo

/-- Unapplied definitional unfolding lemma for `exampleEnsembleTwoTwo`. -/
theorem exampleEnsembleTwoTwo_def :
    exampleEnsembleTwoTwo = fun _ : Fin 1 ↦ exampleTreeTwoTwo := by rfl

/-- Evaluation of `exampleEnsembleTwoTwo` at its unique index. -/
@[simp] theorem exampleEnsembleTwoTwo_apply (j : Fin 1) :
    exampleEnsembleTwoTwo j = exampleTreeTwoTwo := by rfl

/-- A non-constant target function on `Fin 2 → Fin 2` depending on coordinate `0`. -/
def exampleFuncTwoTwo : (Fin 2 → Fin 2) → ℝ :=
  fun x ↦ ((x 0).val : ℝ)

/-- Unapplied definitional unfolding lemma for `exampleFuncTwoTwo`. -/
theorem exampleFuncTwoTwo_def :
    exampleFuncTwoTwo = fun x : Fin 2 → Fin 2 ↦ ((x 0).val : ℝ) := by rfl

/-- Pointwise evaluation of `exampleFuncTwoTwo`. -/
@[simp] theorem exampleFuncTwoTwo_apply (x : Fin 2 → Fin 2) :
    exampleFuncTwoTwo x = ((x 0).val : ℝ) := by rfl

/-- Uniform probability weight on the 4-point binary grid `Fin 2 → Fin 2`. -/
noncomputable def uniformWeightTwoTwo : (Fin 2 → Fin 2) → ℝ :=
  fun _ ↦ (1 : ℝ) / 4

/-- Unapplied definitional unfolding lemma for `uniformWeightTwoTwo`. -/
theorem uniformWeightTwoTwo_def :
    uniformWeightTwoTwo = fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ) / 4 := by rfl

/-- Pointwise evaluation of `uniformWeightTwoTwo`. -/
@[simp] theorem uniformWeightTwoTwo_apply (x : Fin 2 → Fin 2) :
    uniformWeightTwoTwo x = (1 : ℝ) / 4 := by rfl

private theorem uniformWeightTwoTwo_pos (x : Fin 2 → Fin 2) :
    0 < uniformWeightTwoTwo x := by
  rw [uniformWeightTwoTwo_apply]
  norm_num

/-- The single-tree ensemble `exampleEnsembleTwoTwo` has `2` degrees of freedom. -/
theorem exampleEnsembleTwoTwo_pemDf : pemDf exampleEnsembleTwoTwo = 2 := by
  rw [exampleEnsembleTwoTwo_def, pemDf_single_eq_numLeaves, exampleTreeTwoTwo_numLeaves]

/-- `exampleFuncTwoTwo` lies in `pemSubspace exampleEnsembleTwoTwo`. -/
theorem exampleFuncTwoTwo_mem_pemSubspace :
    exampleFuncTwoTwo ∈ pemSubspace exampleEnsembleTwoTwo := by
  refine treeSubspace_le_pemSubspace exampleEnsembleTwoTwo 0 ?_
  rw [exampleEnsembleTwoTwo_apply, exampleTreeTwoTwo_val, mem_treeSubspace_iff_exists_eval]
  refine ⟨fun l ↦ (l.val : ℝ), ?_⟩
  ext x
  rw [exampleFuncTwoTwo_apply, TreeStructure.eval_apply, TreeStructure.leafIndex_node]
  split_ifs with h
  · have hx0 : (x 0).val = 0 := Nat.eq_zero_of_le_zero h
    simp [hx0]
  · have hx1 : (x 0).val = 1 := by
      have hlt := (x 0).isLt
      have hgt : 0 < (x 0).val := Nat.lt_of_not_ge h
      omega
    rw [hx1, Fin.val_natAdd]
    simp

/-- `exampleEnsembleTwoTwo` achieves zero squared bias on `exampleFuncTwoTwo`. -/
theorem exampleEnsembleTwoTwo_pemBiasSq_eq_zero :
    pemBiasSq uniformWeightTwoTwo exampleEnsembleTwoTwo exampleFuncTwoTwo = 0 :=
  (pemBiasSq_eq_zero_iff uniformWeightTwoTwo_pos _ _).mpr exampleFuncTwoTwo_mem_pemSubspace

/-- By contrast, the trivial single-tree ensemble has strictly positive squared bias on
`exampleFuncTwoTwo`. -/
theorem trivial_pemBiasSq_exampleFuncTwoTwo_pos :
    0 < pemBiasSq uniformWeightTwoTwo
      (TreeStructureEnsemble.trivial (d := 2) (B := 2) (m := 1)) exampleFuncTwoTwo := by
  set E := TreeStructureEnsemble.trivial (d := 2) (B := 2) (m := 1)
  have hnn : 0 ≤ pemBiasSq uniformWeightTwoTwo E exampleFuncTwoTwo :=
    pemBiasSq_nonneg (fun x ↦ le_of_lt (uniformWeightTwoTwo_pos x)) E exampleFuncTwoTwo
  refine lt_of_le_of_ne hnn (Ne.symm ?_)
  rw [ne_eq, pemBiasSq_eq_zero_iff uniformWeightTwoTwo_pos]
  intro hmem
  obtain ⟨μ, hμ⟩ := (mem_pemSubspace_iff_exists_eval E exampleFuncTwoTwo).mp hmem
  have h0 := congrFun hμ (fun _ ↦ 0)
  have h1 := congrFun hμ (fun _ ↦ 1)
  have heq : E.eval μ (fun _ ↦ 0) = E.eval μ (fun _ ↦ 1) := by
    simp only [TreeStructureEnsemble.eval_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnum : (E j).val.numLeaves = 1 := by
      rw [show E j = ProperTreeStructure.trivial from TreeStructureEnsemble.trivial_apply j,
        ProperTreeStructure.trivial_val, TreeStructure.numLeaves_leaf]
    have hidx : (E j).val.leafIndex (fun _ ↦ 0) = (E j).val.leafIndex (fun _ ↦ 1) :=
      Fin.ext (by omega)
    rw [hidx]
  rw [exampleFuncTwoTwo_apply] at h0 h1
  have h01 : ((0 : Fin 2).val : ℝ) = ((1 : Fin 2).val : ℝ) := h0.trans (heq.trans h1.symm)
  norm_num at h01

/-- The origin is a jump location of `exampleFuncTwoTwo` along coordinate `0`. -/
theorem exampleFuncTwoTwo_isJumpLocation :
    IsJumpLocation exampleFuncTwoTwo 0 (fun _ ↦ 0) := by
  rw [isJumpLocation_iff]
  exact ⟨Nat.one_lt_two, by simp⟩

end RegressionTree

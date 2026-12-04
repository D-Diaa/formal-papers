module

public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.Jacobian
public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Basic
public import Mathlib.Algebra.Ring.Invertible
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetric-Conservative Discrete Metric Determinants and Geometric Conservation Law

This module develops the symmetric-conservative metric determinant `symmMetricDet` for commuting
linear differentiation operators, its continuous equivalence to the curvilinear Jacobian determinant
for $C^2$ coordinate maps on `EuclideanSpace ℝ (Fin D)`, the universal discrete time-volume and
spatial Geometric Conservation Law (GCL) identities, and explicit centered finite-difference
instantiations demonstrating why the naive non-symmetric product `naiveMetricDet` violates the
discrete GCL.

1. **Symmetric-conservative and naive metric determinants**: `symmMetricDet` and `naiveMetricDet`
   on `(G → R) →ₗ[R] (G → R)` over any `[CommRing R] [Invertible (2 : R)]`, with antisymmetry,
   bilinearity, and Leibniz-derivation reduction `symmMetricDet_eq_of_leibniz`.
2. **Continuous curvilinear equivalence**: `partialDerivLinearOp` and
   `symmMetricDet_partialDeriv_eq_jacobianDet` (plus the $D = 2$ Jacobian determinant identity
   `symmMetricDet_partialDeriv_fin2_eq_jacobianDet`) for $C^2$ maps on
   `EuclideanSpace ℝ (Fin D)`, reusing `Curvilinear.partialDeriv` and `Curvilinear.jacobianDet`.
3. **Universal Discrete GCL Theorems**: `discrete_gcl_time_volume`
   ($D_\tau J - D_\xi J_1 - D_\eta J_2 = 0$), `discrete_gcl_spatial`
   ($D_\xi(D_\eta y) + D_\eta(-D_\xi y) = 0$ and $D_\xi(-D_\eta x) + D_\eta(D_\xi x) = 0$), and
   `discrete_gcl_spatial_3d` for arbitrary pairwise-commuting linear operators.
4. **Centered finite-difference instantiations and counterexample witness**: 2D and 3D centered
   grid operators (`grid2DCenteredDiffX`, `grid2DCenteredDiffY`, `grid3DCenteredDiffX`,
   `grid3DCenteredDiffY`, `grid3DCenteredDiffT`) built from `oddAvgDiff`, `gridAvgDiffX`, and
   `gridAvgDiffY`, satisfying the discrete GCL identically, contrasted with the explicit witness
   `naiveMetricDet_not_discrete_gcl` showing `naiveMetricDet` fails
   $D_\tau J - D_\xi J_1 - D_\eta J_2 = 0$ on $(i, j, k) \mapsto (i k^2, j k)$.

## Main declarations

* `NumericalAnalysis.symmMetricDet`, `NumericalAnalysis.naiveMetricDet`.
* `NumericalAnalysis.partialDerivLinearOp`,
  `NumericalAnalysis.symmMetricDet_partialDeriv_eq_jacobianDet`,
  `NumericalAnalysis.symmMetricDet_partialDeriv_fin2_eq_jacobianDet`.
* `NumericalAnalysis.discrete_gcl_time_volume`, `NumericalAnalysis.discrete_gcl_spatial`,
  `NumericalAnalysis.discrete_gcl_spatial_3d`.
* `NumericalAnalysis.oddAvgDiffLinear`, `NumericalAnalysis.grid2DCenteredDiffX`,
  `NumericalAnalysis.grid2DCenteredDiffY`, `NumericalAnalysis.grid3DCenteredDiffX`,
  `NumericalAnalysis.grid3DCenteredDiffY`, `NumericalAnalysis.grid3DCenteredDiffT`,
  `NumericalAnalysis.grid3D_discrete_gcl_time_volume`,
  `NumericalAnalysis.grid3D_discrete_gcl_spatial`,
  `NumericalAnalysis.naiveMetricDet_not_discrete_gcl`.
-/

@[expose] public section

open PaperLib

namespace NumericalAnalysis

/-! ### 1. Symmetric-Conservative and Naive Metric Determinants -/

section MetricDeterminant

/-- Symmetric-conservative metric determinant
`⅟(2 : R) • (D₂ (D₁ x * y) - D₁ (D₂ x * y) + D₁ (x * D₂ y) - D₂ (x * D₁ y))`
for two `R`-linear operators `D₁, D₂ : (G → R) →ₗ[R] (G → R)`. -/
def symmMetricDet {G R : Type*} [CommRing R] [Invertible (2 : R)]
    (D₁ D₂ : (G → R) →ₗ[R] (G → R)) (x y : G → R) : G → R :=
  ⅟(2 : R) • (D₂ (D₁ x * y) - D₁ (D₂ x * y) + D₁ (x * D₂ y) - D₂ (x * D₁ y))

theorem symmMetricDet_def {G R : Type*} [CommRing R] [Invertible (2 : R)]
    (D₁ D₂ : (G → R) →ₗ[R] (G → R)) (x y : G → R) :
    symmMetricDet D₁ D₂ x y =
      ⅟(2 : R) • (D₂ (D₁ x * y) - D₁ (D₂ x * y) + D₁ (x * D₂ y) - D₂ (x * D₁ y)) := rfl

@[simp, grind =]
theorem symmMetricDet_apply {G R : Type*} [CommRing R] [Invertible (2 : R)]
    (D₁ D₂ : (G → R) →ₗ[R] (G → R)) (x y : G → R) (p : G) :
    symmMetricDet D₁ D₂ x y p =
      ⅟(2 : R) * (D₂ (D₁ x * y) p - D₁ (D₂ x * y) p + D₁ (x * D₂ y) p - D₂ (x * D₁ y) p) := rfl

/-- Antisymmetry of `symmMetricDet` under swapping the differentiation operators `D₁` and `D₂`. -/
theorem symmMetricDet_swap_ops {G R : Type*} [CommRing R] [Invertible (2 : R)]
    (D₁ D₂ : (G → R) →ₗ[R] (G → R)) (x y : G → R) :
    symmMetricDet D₂ D₁ x y = -symmMetricDet D₁ D₂ x y := by
  ext p
  simp only [symmMetricDet_apply, Pi.neg_apply]
  ring

/-- Antisymmetry of `symmMetricDet` under swapping the coordinate fields `x` and `y`. -/
theorem symmMetricDet_swap_args {G R : Type*} [CommRing R] [Invertible (2 : R)]
    (D₁ D₂ : (G → R) →ₗ[R] (G → R)) (x y : G → R) :
    symmMetricDet D₁ D₂ y x = -symmMetricDet D₁ D₂ x y := by
  ext p
  simp only [symmMetricDet_apply, Pi.neg_apply, mul_comm y, mul_comm (D₁ y), mul_comm (D₂ y)]
  ring

/-- Vanishing of `symmMetricDet` on identical differentiation operators. -/
theorem symmMetricDet_self_op {G R : Type*} [CommRing R] [Invertible (2 : R)]
    (D : (G → R) →ₗ[R] (G → R)) (x y : G → R) :
    symmMetricDet D D x y = 0 := by
  ext p
  simp only [symmMetricDet_apply, Pi.zero_apply]
  ring

/-- Vanishing of `symmMetricDet` on identical coordinate fields. -/
theorem symmMetricDet_self_arg {G R : Type*} [CommRing R] [Invertible (2 : R)]
    (D₁ D₂ : (G → R) →ₗ[R] (G → R)) (x : G → R) :
    symmMetricDet D₁ D₂ x x = 0 := by
  ext p
  simp only [symmMetricDet_apply, Pi.zero_apply, mul_comm x (D₁ x), mul_comm x (D₂ x)]
  ring

/-- Left additivity of `symmMetricDet`. -/
theorem symmMetricDet_add_left {G R : Type*} [CommRing R] [Invertible (2 : R)]
    (D₁ D₂ : (G → R) →ₗ[R] (G → R)) (x₁ x₂ y : G → R) :
    symmMetricDet D₁ D₂ (x₁ + x₂) y = symmMetricDet D₁ D₂ x₁ y + symmMetricDet D₁ D₂ x₂ y := by
  ext p
  simp only [symmMetricDet_apply, map_add, add_mul, Pi.add_apply]
  ring

/-- Right additivity of `symmMetricDet`. -/
theorem symmMetricDet_add_right {G R : Type*} [CommRing R] [Invertible (2 : R)]
    (D₁ D₂ : (G → R) →ₗ[R] (G → R)) (x y₁ y₂ : G → R) :
    symmMetricDet D₁ D₂ x (y₁ + y₂) = symmMetricDet D₁ D₂ x y₁ + symmMetricDet D₁ D₂ x y₂ := by
  ext p
  simp only [symmMetricDet_apply, map_add, mul_add, Pi.add_apply]
  ring

/-- Left `R`-scalar homogeneity of `symmMetricDet`. -/
theorem symmMetricDet_smul_left {G R : Type*} [CommRing R] [Invertible (2 : R)]
    (D₁ D₂ : (G → R) →ₗ[R] (G → R)) (c : R) (x y : G → R) :
    symmMetricDet D₁ D₂ (c • x) y = c • symmMetricDet D₁ D₂ x y := by
  ext p
  simp only [symmMetricDet_apply, map_smul, smul_mul_assoc, Pi.smul_apply, smul_eq_mul]
  ring

/-- Right `R`-scalar homogeneity of `symmMetricDet`. -/
theorem symmMetricDet_smul_right {G R : Type*} [CommRing R] [Invertible (2 : R)]
    (D₁ D₂ : (G → R) →ₗ[R] (G → R)) (c : R) (x y : G → R) :
    symmMetricDet D₁ D₂ x (c • y) = c • symmMetricDet D₁ D₂ x y := by
  ext p
  simp only [symmMetricDet_apply, map_smul, mul_smul_comm, Pi.smul_apply, smul_eq_mul]
  ring

/-- Algebraic Leibniz identity: whenever `D₁` and `D₂` satisfy the product rule and commute on `x`
and `y`, `symmMetricDet D₁ D₂ x y` reduces to `D₁ x * D₂ y - D₂ x * D₁ y`. -/
theorem symmMetricDet_eq_of_leibniz {G R : Type*} [CommRing R] [Invertible (2 : R)]
    (D₁ D₂ : (G → R) →ₗ[R] (G → R))
    (hL₁ : ∀ f g, D₁ (f * g) = D₁ f * g + f * D₁ g)
    (hL₂ : ∀ f g, D₂ (f * g) = D₂ f * g + f * D₂ g)
    {x y : G → R} (hcomm_x : D₁ (D₂ x) = D₂ (D₁ x)) (hcomm_y : D₁ (D₂ y) = D₂ (D₁ y)) :
    symmMetricDet D₁ D₂ x y = D₁ x * D₂ y - D₂ x * D₁ y := by
  ext p
  have h1 : D₂ (D₁ x * y) p = D₂ (D₁ x) p * y p + D₁ x p * D₂ y p := by
    rw [hL₂, Pi.add_apply, Pi.mul_apply, Pi.mul_apply]
  have h2 : D₁ (D₂ x * y) p = D₁ (D₂ x) p * y p + D₂ x p * D₁ y p := by
    rw [hL₁, Pi.add_apply, Pi.mul_apply, Pi.mul_apply]
  have h3 : D₁ (x * D₂ y) p = D₁ x p * D₂ y p + x p * D₁ (D₂ y) p := by
    rw [hL₁, Pi.add_apply, Pi.mul_apply, Pi.mul_apply]
  have h4 : D₂ (x * D₁ y) p = D₂ x p * D₁ y p + x p * D₂ (D₁ y) p := by
    rw [hL₂, Pi.add_apply, Pi.mul_apply, Pi.mul_apply]
  have hcx : D₁ (D₂ x) p = D₂ (D₁ x) p := congrFun hcomm_x p
  have hcy : D₁ (D₂ y) p = D₂ (D₁ y) p := congrFun hcomm_y p
  simp only [symmMetricDet_apply, Pi.sub_apply, Pi.mul_apply]
  rw [h1, h2, h3, h4, hcx, hcy]
  have hcomb :
      (D₂ (D₁ x) p * y p + D₁ x p * D₂ y p) - (D₂ (D₁ x) p * y p + D₂ x p * D₁ y p) +
        (D₁ x p * D₂ y p + x p * D₂ (D₁ y) p) - (D₂ x p * D₁ y p + x p * D₂ (D₁ y) p) =
      2 * (D₁ x p * D₂ y p - D₂ x p * D₁ y p) := by ring
  rw [hcomb, ← mul_assoc, invOf_mul_self, one_mul]

/-- Non-symmetric naive metric determinant `D₁ x * D₂ y - D₂ x * D₁ y`. -/
def naiveMetricDet {G R : Type*} [CommRing R]
    (D₁ D₂ : (G → R) →ₗ[R] (G → R)) (x y : G → R) : G → R :=
  D₁ x * D₂ y - D₂ x * D₁ y

theorem naiveMetricDet_def {G R : Type*} [CommRing R]
    (D₁ D₂ : (G → R) →ₗ[R] (G → R)) (x y : G → R) :
    naiveMetricDet D₁ D₂ x y = D₁ x * D₂ y - D₂ x * D₁ y := rfl

@[simp, grind =]
theorem naiveMetricDet_apply {G R : Type*} [CommRing R]
    (D₁ D₂ : (G → R) →ₗ[R] (G → R)) (x y : G → R) (p : G) :
    naiveMetricDet D₁ D₂ x y p = D₁ x p * D₂ y p - D₂ x p * D₁ y p := rfl

/-- Antisymmetry of `naiveMetricDet` under swapping `D₁` and `D₂`. -/
theorem naiveMetricDet_swap_ops {G R : Type*} [CommRing R]
    (D₁ D₂ : (G → R) →ₗ[R] (G → R)) (x y : G → R) :
    naiveMetricDet D₂ D₁ x y = -naiveMetricDet D₁ D₂ x y := by
  ext p
  simp only [naiveMetricDet_apply, Pi.neg_apply]
  ring

/-- Antisymmetry of `naiveMetricDet` under swapping `x` and `y`. -/
theorem naiveMetricDet_swap_args {G R : Type*} [CommRing R]
    (D₁ D₂ : (G → R) →ₗ[R] (G → R)) (x y : G → R) :
    naiveMetricDet D₁ D₂ y x = -naiveMetricDet D₁ D₂ x y := by
  ext p
  simp only [naiveMetricDet_apply, Pi.neg_apply]
  ring

end MetricDeterminant

/-! ### 2. Continuous Equivalence to Curvilinear Jacobian Determinants -/

section ContinuousEquivalence

/-- `ℝ`-linear partial differentiation operator on `EuclideanSpace ℝ (Fin D) → ℝ` agreeing with
`Curvilinear.partialDeriv i` on all globally differentiable functions. -/
noncomputable def partialDerivLinearOp {D : ℕ} (i : Fin D) :
    (EuclideanSpace ℝ (Fin D) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin D) → ℝ) :=
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin D) → ℝ) :=
    { carrier := { f | Differentiable ℝ f }
      add_mem' := fun hf hg ↦ hf.add hg
      zero_mem' := differentiable_const 0
      smul_mem' := fun c _ hf ↦ hf.const_smul c }
  let h := Submodule.exists_isCompl S
  let P := Submodule.projectionOnto S h.choose h.choose_spec
  { toFun := fun f ↦ Curvilinear.partialDeriv i (P f).1
    map_add' := fun f g ↦ by
      ext ξ
      rw [map_add]
      exact Curvilinear.partialDeriv_add ((P f).2 ξ) ((P g).2 ξ) i
    map_smul' c f := by
      ext ξ
      rw [map_smul]
      exact Curvilinear.partialDeriv_const_mul i c (P f).1 ξ }

/-- Agreement of `partialDerivLinearOp i` with `Curvilinear.partialDeriv i` on every globally
differentiable function. -/
theorem partialDerivLinearOp_apply_of_differentiable {D : ℕ} (i : Fin D)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Differentiable ℝ f) :
    partialDerivLinearOp i f = Curvilinear.partialDeriv i f := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin D) → ℝ) :=
    { carrier := { f | Differentiable ℝ f }
      add_mem' := fun hf hg ↦ hf.add hg
      zero_mem' := differentiable_const 0
      smul_mem' := fun c _ hf ↦ hf.const_smul c }
  change Curvilinear.partialDeriv i
    (Submodule.projectionOnto S _ _ (⟨f, hf⟩ : S)).1 = Curvilinear.partialDeriv i f
  rw [Submodule.projectionOnto_apply_left]

private lemma differentiable_partialDeriv_of_contDiff2 {D : ℕ} (i : Fin D)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (Curvilinear.partialDeriv i f) := fun ξ ↦
  Curvilinear.differentiableAt_partialDeriv (hf.contDiffAt.of_le (by norm_num)) i

/-- Direct continuous equivalence of the symmetric-conservative formula with
`Curvilinear.partialDeriv` for `C²` coordinate maps on `EuclideanSpace ℝ (Fin D)`. -/
theorem partialDeriv_symmMetricDet_eq {D : ℕ} (i j : Fin D)
    {x y : EuclideanSpace ℝ (Fin D) → ℝ} (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (ξ : EuclideanSpace ℝ (Fin D)) :
    (1 / 2 : ℝ) *
        (Curvilinear.partialDeriv j (fun z ↦ Curvilinear.partialDeriv i x z * y z) ξ -
          Curvilinear.partialDeriv i (fun z ↦ Curvilinear.partialDeriv j x z * y z) ξ +
          Curvilinear.partialDeriv i (fun z ↦ x z * Curvilinear.partialDeriv j y z) ξ -
          Curvilinear.partialDeriv j (fun z ↦ x z * Curvilinear.partialDeriv i y z) ξ) =
      Curvilinear.partialDeriv i x ξ * Curvilinear.partialDeriv j y ξ -
        Curvilinear.partialDeriv j x ξ * Curvilinear.partialDeriv i y ξ := by
  have hdx : Differentiable ℝ x := hx.differentiable (by norm_num)
  have hdy : Differentiable ℝ y := hy.differentiable (by norm_num)
  have hdxi : Differentiable ℝ (Curvilinear.partialDeriv i x) :=
    differentiable_partialDeriv_of_contDiff2 i hx
  have hdxj : Differentiable ℝ (Curvilinear.partialDeriv j x) :=
    differentiable_partialDeriv_of_contDiff2 j hx
  have hdyi : Differentiable ℝ (Curvilinear.partialDeriv i y) :=
    differentiable_partialDeriv_of_contDiff2 i hy
  have hdyj : Differentiable ℝ (Curvilinear.partialDeriv j y) :=
    differentiable_partialDeriv_of_contDiff2 j hy
  have h1 := Curvilinear.partialDeriv_mul (hdxi ξ) (hdy ξ) j
  have h2 := Curvilinear.partialDeriv_mul (hdxj ξ) (hdy ξ) i
  have h3 := Curvilinear.partialDeriv_mul (hdx ξ) (hdyj ξ) i
  have h4 := Curvilinear.partialDeriv_mul (hdx ξ) (hdyi ξ) j
  have hcomm_x : Curvilinear.partialDeriv j (Curvilinear.partialDeriv i x) ξ =
      Curvilinear.partialDeriv i (Curvilinear.partialDeriv j x) ξ :=
    Curvilinear.partialDeriv_comm (hx.contDiffAt.of_le (by norm_num)) j i
  have hcomm_y : Curvilinear.partialDeriv i (Curvilinear.partialDeriv j y) ξ =
      Curvilinear.partialDeriv j (Curvilinear.partialDeriv i y) ξ :=
    Curvilinear.partialDeriv_comm (hy.contDiffAt.of_le (by norm_num)) i j
  rw [h1, h2, h3, h4, hcomm_x, hcomm_y]
  ring

/-- Continuous equivalence (`symmMetricDet_partialDeriv_eq_jacobianDet`):
for `C²` maps `x, y : EuclideanSpace ℝ (Fin D) → ℝ`, `symmMetricDet` built from
`partialDerivLinearOp i` and `partialDerivLinearOp j` equals
`∂_i x(ξ) ∂_j y(ξ) - ∂_j x(ξ) ∂_i y(ξ)`. -/
theorem symmMetricDet_partialDeriv_eq_jacobianDet {D : ℕ} (i j : Fin D)
    {x y : EuclideanSpace ℝ (Fin D) → ℝ} (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (ξ : EuclideanSpace ℝ (Fin D)) :
    symmMetricDet (partialDerivLinearOp i) (partialDerivLinearOp j) x y ξ =
      Curvilinear.partialDeriv i x ξ * Curvilinear.partialDeriv j y ξ -
        Curvilinear.partialDeriv j x ξ * Curvilinear.partialDeriv i y ξ := by
  have hdx : Differentiable ℝ x := hx.differentiable (by norm_num)
  have hdy : Differentiable ℝ y := hy.differentiable (by norm_num)
  have hdxi : Differentiable ℝ (Curvilinear.partialDeriv i x) :=
    differentiable_partialDeriv_of_contDiff2 i hx
  have hdxj : Differentiable ℝ (Curvilinear.partialDeriv j x) :=
    differentiable_partialDeriv_of_contDiff2 j hx
  have hdyi : Differentiable ℝ (Curvilinear.partialDeriv i y) :=
    differentiable_partialDeriv_of_contDiff2 i hy
  have hdyj : Differentiable ℝ (Curvilinear.partialDeriv j y) :=
    differentiable_partialDeriv_of_contDiff2 j hy
  simp only [symmMetricDet_apply]
  rw [partialDerivLinearOp_apply_of_differentiable i hdx,
    partialDerivLinearOp_apply_of_differentiable j hdx,
    partialDerivLinearOp_apply_of_differentiable j hdy,
    partialDerivLinearOp_apply_of_differentiable i hdy,
    partialDerivLinearOp_apply_of_differentiable j (hdxi.mul hdy),
    partialDerivLinearOp_apply_of_differentiable i (hdxj.mul hdy),
    partialDerivLinearOp_apply_of_differentiable i (hdx.mul hdyj),
    partialDerivLinearOp_apply_of_differentiable j (hdx.mul hdyi)]
  have hinv : (⅟(2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
  rw [hinv]
  exact partialDeriv_symmMetricDet_eq i j hx hy ξ

/-- Two-dimensional Jacobian determinant equivalence: for any `C²` coordinate transformation
`Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)`, `symmMetricDet` of the coordinate
components `(fun z ↦ Φ z 0)` and `(fun z ↦ Φ z 1)` equals `Curvilinear.jacobianDet Φ ξ`. -/
theorem symmMetricDet_partialDeriv_fin2_eq_jacobianDet
    {Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hΦ : ContDiff ℝ 2 Φ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    symmMetricDet (partialDerivLinearOp 0) (partialDerivLinearOp 1)
        (fun z ↦ Φ z 0) (fun z ↦ Φ z 1) ξ =
      Curvilinear.jacobianDet Φ ξ := by
  have hx : ContDiff ℝ 2 (fun z ↦ Φ z 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp hΦ
  have hy : ContDiff ℝ 2 (fun z ↦ Φ z 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp hΦ
  rw [symmMetricDet_partialDeriv_eq_jacobianDet 0 1 hx hy ξ,
    Curvilinear.jacobianDet_eq_det, Matrix.det_fin_two]
  simp only [Curvilinear.jacobianMatrix_apply]

end ContinuousEquivalence

/-! ### 3. Universal Discrete Geometric Conservation Law Theorems -/

section UniversalDiscreteGCL

/-- **Universal Discrete Time-Volume Geometric Conservation Law (GCL)**:
for ANY three pairwise-commuting `R`-linear operators `Dξ, Dη, Dτ : (G → R) →ₗ[R] (G → R)` over a
commutative ring `R` with `Invertible (2 : R)`, setting
`J = symmMetricDet Dξ Dη x y`, `J₁ = symmMetricDet Dτ Dη x y`, and `J₂ = symmMetricDet Dξ Dτ x y`,
the discrete time-volume GCL residual vanishes identically:
`Dτ J - Dξ J₁ - Dη J₂ = 0` for all `x, y : G → R`. -/
theorem discrete_gcl_time_volume {G R : Type*} [CommRing R] [Invertible (2 : R)]
    (Dξ Dη Dτ : (G → R) →ₗ[R] (G → R))
    (hξη : Dξ.comp Dη = Dη.comp Dξ)
    (hξτ : Dξ.comp Dτ = Dτ.comp Dξ)
    (hητ : Dη.comp Dτ = Dτ.comp Dη)
    (x y : G → R) :
    let J := symmMetricDet Dξ Dη x y
    let J₁ := symmMetricDet Dτ Dη x y
    let J₂ := symmMetricDet Dξ Dτ x y
    Dτ J - Dξ J₁ - Dη J₂ = 0 := by
  intro J J₁ J₂
  have cξη : ∀ f, Dξ (Dη f) = Dη (Dξ f) := fun f ↦ LinearMap.congr_fun hξη f
  have cξτ : ∀ f, Dξ (Dτ f) = Dτ (Dξ f) := fun f ↦ LinearMap.congr_fun hξτ f
  have cητ : ∀ f, Dη (Dτ f) = Dτ (Dη f) := fun f ↦ LinearMap.congr_fun hητ f
  have hJ : Dτ J = ⅟(2 : R) • (Dτ (Dη (Dξ x * y)) - Dτ (Dξ (Dη x * y)) +
      Dτ (Dξ (x * Dη y)) - Dτ (Dη (x * Dξ y))) := by
    dsimp [J, symmMetricDet]
    simp only [map_smul, map_add, map_sub]
  have hJ₁ : Dξ J₁ = ⅟(2 : R) • (Dξ (Dη (Dτ x * y)) - Dξ (Dτ (Dη x * y)) +
      Dξ (Dτ (x * Dη y)) - Dξ (Dη (x * Dτ y))) := by
    dsimp [J₁, symmMetricDet]
    simp only [map_smul, map_add, map_sub]
  have hJ₂ : Dη J₂ = ⅟(2 : R) • (Dη (Dτ (Dξ x * y)) - Dη (Dξ (Dτ x * y)) +
      Dη (Dξ (x * Dτ y)) - Dη (Dτ (x * Dξ y))) := by
    dsimp [J₂, symmMetricDet]
    simp only [map_smul, map_add, map_sub]
  rw [hJ, hJ₁, hJ₂, ← smul_sub, ← smul_sub]
  have hzero :
      (Dτ (Dη (Dξ x * y)) - Dτ (Dξ (Dη x * y)) + Dτ (Dξ (x * Dη y)) - Dτ (Dη (x * Dξ y))) -
        (Dξ (Dη (Dτ x * y)) - Dξ (Dτ (Dη x * y)) + Dξ (Dτ (x * Dη y)) - Dξ (Dη (x * Dτ y))) -
        (Dη (Dτ (Dξ x * y)) - Dη (Dξ (Dτ x * y)) + Dη (Dξ (x * Dτ y)) - Dη (Dτ (x * Dξ y))) =
      0 := by
    rw [cητ (Dξ x * y), cξτ (Dη x * y), cξτ (x * Dη y), cητ (x * Dξ y),
      cξη (Dτ x * y), cξη (x * Dτ y)]
    ext p
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
    ring
  rw [hzero, smul_zero]

/-- **Universal Discrete Spatial Geometric Conservation Law (GCL)** in 2D:
for any two commuting `R`-linear operators `Dξ, Dη : (G → R) →ₗ[R] (G → R)` and any `x, y : G → R`,
`Dξ (Dη y) + Dη (-Dξ y) = 0` and `Dξ (-Dη x) + Dη (Dξ x) = 0`. -/
theorem discrete_gcl_spatial {G R : Type*} [CommRing R]
    (Dξ Dη : (G → R) →ₗ[R] (G → R))
    (hξη : Dξ.comp Dη = Dη.comp Dξ)
    (x y : G → R) :
    Dξ (Dη y) + Dη (-Dξ y) = 0 ∧ Dξ (-Dη x) + Dη (Dξ x) = 0 := by
  have cξη : ∀ f, Dξ (Dη f) = Dη (Dξ f) := fun f ↦ LinearMap.congr_fun hξη f
  refine ⟨?_, ?_⟩
  · rw [map_neg, cξη y, add_neg_cancel]
  · rw [map_neg, cξη x, neg_add_cancel]

/-- **Universal Three-Dimensional Discrete Spatial GCL**:
for any three pairwise-commuting `R`-linear operators `Dξ, Dη, Dζ` and coordinate fields `y, z`,
`Dξ (symmMetricDet Dη Dζ y z) + Dη (symmMetricDet Dζ Dξ y z) + Dζ (symmMetricDet Dξ Dη y z) = 0`. -/
theorem discrete_gcl_spatial_3d {G R : Type*} [CommRing R] [Invertible (2 : R)]
    (Dξ Dη Dζ : (G → R) →ₗ[R] (G → R))
    (hξη : Dξ.comp Dη = Dη.comp Dξ)
    (hξζ : Dξ.comp Dζ = Dζ.comp Dξ)
    (hηζ : Dη.comp Dζ = Dζ.comp Dη)
    (y z : G → R) :
    Dξ (symmMetricDet Dη Dζ y z) + Dη (symmMetricDet Dζ Dξ y z) +
      Dζ (symmMetricDet Dξ Dη y z) = 0 := by
  have hvol := discrete_gcl_time_volume Dη Dζ Dξ hηζ hξη.symm hξζ.symm y z
  dsimp at hvol
  rw [symmMetricDet_swap_ops Dζ Dξ y z, symmMetricDet_swap_ops Dξ Dη y z] at hvol
  simp only [map_neg, sub_neg_eq_add] at hvol
  exact hvol

end UniversalDiscreteGCL

/-! ### 4. Centered Finite-Difference Instantiations and Counterexample Witness -/

section GridInstantiation

/-- `ℝ`-linear centered finite-difference operator `oddAvgDiff h` on any additive commutative group
`M`. -/
noncomputable def oddAvgDiffLinear {M : Type*} [AddCommGroup M] (h : M) :
    (M → ℝ) →ₗ[ℝ] (M → ℝ) where
  toFun u := oddAvgDiff h u
  map_add' u v := by
    ext p
    exact oddAvgDiff_add h u v p
  map_smul' c u := by
    ext p
    exact oddAvgDiff_smul h c u p

theorem oddAvgDiffLinear_def {M : Type*} [AddCommGroup M] (h : M) :
    (oddAvgDiffLinear h : (M → ℝ) → (M → ℝ)) = oddAvgDiff h := rfl

@[simp, grind =]
theorem oddAvgDiffLinear_apply {M : Type*} [AddCommGroup M] (h : M) (u : M → ℝ) (p : M) :
    oddAvgDiffLinear h u p = oddAvgDiff h u p := rfl

/-- Any two directional centered difference operators `oddAvgDiffLinear h₁` and
`oddAvgDiffLinear h₂` commute on `M → ℝ`. -/
theorem oddAvgDiffLinear_comm {M : Type*} [AddCommGroup M] (h₁ h₂ : M) :
    (oddAvgDiffLinear h₁).comp (oddAvgDiffLinear h₂) =
      (oddAvgDiffLinear h₂).comp (oddAvgDiffLinear h₁) := by
  ext u p
  simp only [LinearMap.comp_apply, oddAvgDiffLinear_apply, oddAvgDiff_def, smul_eq_mul]
  have hpp : p + h₁ + h₂ = p + h₂ + h₁ := add_right_comm p h₁ h₂
  have hpm : p + h₁ - h₂ = p - h₂ + h₁ := by rw [sub_eq_add_neg, sub_eq_add_neg, add_right_comm]
  have hmp : p - h₁ + h₂ = p + h₂ - h₁ := by rw [sub_eq_add_neg, sub_eq_add_neg, add_right_comm]
  have hmm : p - h₁ - h₂ = p - h₂ - h₁ := sub_right_comm p h₁ h₂
  rw [hpp, hpm, hmp, hmm]
  ring

/-- 2D centered `x`-difference linear operator on `ℤ × ℤ → ℝ` coinciding with `gridAvgDiffX`. -/
noncomputable def grid2DCenteredDiffX : (ℤ × ℤ → ℝ) →ₗ[ℝ] (ℤ × ℤ → ℝ) :=
  oddAvgDiffLinear (1, 0)

@[simp, grind =]
theorem grid2DCenteredDiffX_apply (u : ℤ × ℤ → ℝ) (i j : ℤ) :
    grid2DCenteredDiffX u (i, j) = gridAvgDiffX u (i, j) := by
  rw [gridAvgDiffX_apply]
  simp [grid2DCenteredDiffX, oddAvgDiff_def, smul_eq_mul, Prod.mk_add_mk, Prod.mk_sub_mk]

/-- 2D centered `y`-difference linear operator on `ℤ × ℤ → ℝ` coinciding with `gridAvgDiffY`. -/
noncomputable def grid2DCenteredDiffY : (ℤ × ℤ → ℝ) →ₗ[ℝ] (ℤ × ℤ → ℝ) :=
  oddAvgDiffLinear (0, 1)

@[simp, grind =]
theorem grid2DCenteredDiffY_apply (u : ℤ × ℤ → ℝ) (i j : ℤ) :
    grid2DCenteredDiffY u (i, j) = gridAvgDiffY u (i, j) := by
  rw [gridAvgDiffY_apply]
  simp [grid2DCenteredDiffY, oddAvgDiff_def, smul_eq_mul, Prod.mk_add_mk, Prod.mk_sub_mk]

/-- 2D discrete spatial GCL for `grid2DCenteredDiffX` and `grid2DCenteredDiffY`. -/
theorem grid2D_discrete_gcl_spatial (x y : ℤ × ℤ → ℝ) :
    grid2DCenteredDiffX (grid2DCenteredDiffY y) +
        grid2DCenteredDiffY (-grid2DCenteredDiffX y) = 0 ∧
      grid2DCenteredDiffX (-grid2DCenteredDiffY x) +
        grid2DCenteredDiffY (grid2DCenteredDiffX x) = 0 :=
  discrete_gcl_spatial grid2DCenteredDiffX grid2DCenteredDiffY
    (oddAvgDiffLinear_comm (1, 0) (0, 1)) x y

/-- 3D centered `ξ`-difference linear operator on `ℤ × ℤ × ℤ → ℝ`. -/
noncomputable def grid3DCenteredDiffX : (ℤ × ℤ × ℤ → ℝ) →ₗ[ℝ] (ℤ × ℤ × ℤ → ℝ) :=
  oddAvgDiffLinear (1, 0, 0)

@[simp, grind =]
theorem grid3DCenteredDiffX_apply (u : ℤ × ℤ × ℤ → ℝ) (i j k : ℤ) :
    grid3DCenteredDiffX u (i, j, k) =
      (1 / 2 : ℝ) * (u (i + 1, j, k) - u (i - 1, j, k)) := by
  simp [grid3DCenteredDiffX, oddAvgDiff_def, smul_eq_mul, Prod.mk_add_mk, Prod.mk_sub_mk]

/-- 3D centered `η`-difference linear operator on `ℤ × ℤ × ℤ → ℝ`. -/
noncomputable def grid3DCenteredDiffY : (ℤ × ℤ × ℤ → ℝ) →ₗ[ℝ] (ℤ × ℤ × ℤ → ℝ) :=
  oddAvgDiffLinear (0, 1, 0)

@[simp, grind =]
theorem grid3DCenteredDiffY_apply (u : ℤ × ℤ × ℤ → ℝ) (i j k : ℤ) :
    grid3DCenteredDiffY u (i, j, k) =
      (1 / 2 : ℝ) * (u (i, j + 1, k) - u (i, j - 1, k)) := by
  simp [grid3DCenteredDiffY, oddAvgDiff_def, smul_eq_mul, Prod.mk_add_mk, Prod.mk_sub_mk]

/-- 3D centered `τ`-difference linear operator on `ℤ × ℤ × ℤ → ℝ`. -/
noncomputable def grid3DCenteredDiffT : (ℤ × ℤ × ℤ → ℝ) →ₗ[ℝ] (ℤ × ℤ × ℤ → ℝ) :=
  oddAvgDiffLinear (0, 0, 1)

@[simp, grind =]
theorem grid3DCenteredDiffT_apply (u : ℤ × ℤ × ℤ → ℝ) (i j k : ℤ) :
    grid3DCenteredDiffT u (i, j, k) =
      (1 / 2 : ℝ) * (u (i, j, k + 1) - u (i, j, k - 1)) := by
  simp [grid3DCenteredDiffT, oddAvgDiff_def, smul_eq_mul, Prod.mk_add_mk, Prod.mk_sub_mk]

/-- 3D centered finite-difference discrete time-volume GCL on `ℤ × ℤ × ℤ → ℝ`. -/
theorem grid3D_discrete_gcl_time_volume (x y : ℤ × ℤ × ℤ → ℝ) :
    let J := symmMetricDet grid3DCenteredDiffX grid3DCenteredDiffY x y
    let J₁ := symmMetricDet grid3DCenteredDiffT grid3DCenteredDiffY x y
    let J₂ := symmMetricDet grid3DCenteredDiffX grid3DCenteredDiffT x y
    grid3DCenteredDiffT J - grid3DCenteredDiffX J₁ - grid3DCenteredDiffY J₂ = 0 :=
  discrete_gcl_time_volume grid3DCenteredDiffX grid3DCenteredDiffY grid3DCenteredDiffT
    (oddAvgDiffLinear_comm (1, 0, 0) (0, 1, 0))
    (oddAvgDiffLinear_comm (1, 0, 0) (0, 0, 1))
    (oddAvgDiffLinear_comm (0, 1, 0) (0, 0, 1)) x y

/-- 3D centered finite-difference discrete spatial GCL on `ℤ × ℤ × ℤ → ℝ`. -/
theorem grid3D_discrete_gcl_spatial (x y : ℤ × ℤ × ℤ → ℝ) :
    grid3DCenteredDiffX (grid3DCenteredDiffY y) +
        grid3DCenteredDiffY (-grid3DCenteredDiffX y) = 0 ∧
      grid3DCenteredDiffX (-grid3DCenteredDiffY x) +
        grid3DCenteredDiffY (grid3DCenteredDiffX x) = 0 :=
  discrete_gcl_spatial grid3DCenteredDiffX grid3DCenteredDiffY
    (oddAvgDiffLinear_comm (1, 0, 0) (0, 1, 0)) x y

/-- **Counterexample witness (`naiveMetricDet_not_discrete_gcl`)**:
for the moving sheared grid `x (i, j, k) = i * k^2`, `y (i, j, k) = j * k` on `ℤ × ℤ × ℤ → ℝ`
and centered finite-difference operators `Dξ, Dη, Dτ`, the naive metric determinant
`naiveMetricDet` fails `Dτ J - Dξ J₁ - Dη J₂ = 0` at `(0, 0, 0)` with residual `1 ≠ 0`, whereas
`symmMetricDet` satisfies the discrete GCL identically. -/
theorem naiveMetricDet_not_discrete_gcl :
    let Dξ := grid3DCenteredDiffX
    let Dη := grid3DCenteredDiffY
    let Dτ := grid3DCenteredDiffT
    let x : ℤ × ℤ × ℤ → ℝ := fun (i, _, k) ↦ (i : ℝ) * (k : ℝ) ^ 2
    let y : ℤ × ℤ × ℤ → ℝ := fun (_, j, k) ↦ (j : ℝ) * (k : ℝ)
    let J_naive := naiveMetricDet Dξ Dη x y
    let J₁_naive := naiveMetricDet Dτ Dη x y
    let J₂_naive := naiveMetricDet Dξ Dτ x y
    let J_symm := symmMetricDet Dξ Dη x y
    let J₁_symm := symmMetricDet Dτ Dη x y
    let J₂_symm := symmMetricDet Dξ Dτ x y
    (Dτ J_naive - Dξ J₁_naive - Dη J₂_naive) (0, 0, 0) = 1 ∧
      (Dτ J_naive - Dξ J₁_naive - Dη J₂_naive) (0, 0, 0) ≠ 0 ∧
      Dτ J_symm - Dξ J₁_symm - Dη J₂_symm = 0 := by
  intro Dξ Dη Dτ x y J_naive J₁_naive J₂_naive J_symm J₁_symm J₂_symm
  have hnaive : (Dτ J_naive - Dξ J₁_naive - Dη J₂_naive) (0, 0, 0) = 1 := by
    simp only [Dξ, Dη, Dτ, J_naive, J₁_naive, J₂_naive, x, y, Pi.sub_apply,
      grid3DCenteredDiffT_apply, grid3DCenteredDiffX_apply, grid3DCenteredDiffY_apply,
      naiveMetricDet_apply]
    norm_num
  exact ⟨hnaive, by rw [hnaive]; exact one_ne_zero,
    grid3D_discrete_gcl_time_volume x y⟩

end GridInstantiation

end NumericalAnalysis

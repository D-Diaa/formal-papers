module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-!
# Projected and Isotropic Multivariate Gaussian Distributions

This module develops rank-one outer product matrices, orthogonal-complement projection matrices
onto the orthogonal complement of two orthogonal nonzero vectors in `EuclideanSpace ℝ ι`,
linear functionals of multivariate Gaussian distributions, and centered projected and isotropic
Gaussian measures on `EuclideanSpace ℝ ι`.

All results are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.outerProdMatrix`: rank-one outer product matrix `v vᵀ` for
  `v : EuclideanSpace ℝ ι`, with `outerProdMatrix_def`, `outerProdMatrix_apply`,
  `outerProdMatrix_isHermitian`, `outerProdMatrix_toEuclideanLin`, `outerProdMatrix_mulVec`,
  `dotProduct_outerProdMatrix_mulVec`, `outerProdMatrix_posSemidef`, `outerProdMatrix_trace`,
  `outerProdMatrix_mul_self`, and `outerProdMatrix_mul_of_inner_eq_zero`.
* `ProbabilityTheory.orthComplProjMatrix`: orthogonal-complement projection matrix
  `I - ‖u‖⁻² u uᵀ - ‖v‖⁻² v vᵀ`, with `orthComplProjMatrix_def`,
  `orthComplProjMatrix_isHermitian`, `orthComplProjMatrix_toEuclideanLin`,
  `orthComplProjMatrix_toEuclideanLin_left`, `orthComplProjMatrix_toEuclideanLin_right`,
  `orthComplProjMatrix_toEuclideanLin_of_orth`, `orthComplProjMatrix_mul_self`,
  `orthComplProjMatrix_posSemidef`, `orthComplProjMatrix_smul_posSemidef`,
  `orthComplProjMatrix_trace`, `orthComplProjMatrix_mul_self_trace`,
  `norm_orthComplProjMatrix_toEuclideanLin_le`, and `dotProduct_orthComplProjMatrix_le`.
* `ProbabilityTheory.map_inner_multivariateGaussian`,
  `ProbabilityTheory.hasLaw_inner_multivariateGaussian`,
  `ProbabilityTheory.ae_inner_eq_zero_of_quadForm_eq_zero`: exact univariate Gaussian law and
  almost-sure vanishing of linear functionals `x ↦ ⟪x, a⟫` under `multivariateGaussian`.
* `ProbabilityTheory.projectedGaussian`, `ProbabilityTheory.isotropicGaussian`: centered
  projected and isotropic multivariate Gaussian measures on `EuclideanSpace ℝ ι`, with
  `projectedGaussian_def`, `isotropicGaussian_def`,
  `isProbabilityMeasure_projectedGaussian`, `isProbabilityMeasure_isotropicGaussian`,
  `ae_inner_eq_zero_projectedGaussian_left`, `ae_inner_eq_zero_projectedGaussian_right`,
  `hasLaw_inner_projectedGaussian`, and `hasLaw_inner_isotropicGaussian`.
* `ProbabilityTheory.exists_projectedGaussian_orth_witness`: concrete non-vacuity witness on
  `EuclideanSpace ℝ (Fin 3)`.
-/

public section

open MeasureTheory Matrix Real Complex
open scoped BigOperators NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Rank-One Outer Product Matrices -/

section OuterProd

variable {ι : Type*}

/-- The rank-one outer product matrix `v vᵀ` of a vector `v : EuclideanSpace ℝ ι`. -/
def outerProdMatrix (v : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ v i * v j

/-- Definitional unfolding of `outerProdMatrix`. -/
theorem outerProdMatrix_def (v : EuclideanSpace ℝ ι) :
    outerProdMatrix v = Matrix.of fun i j ↦ v i * v j := by
  rfl

/-- Entrywise evaluation of `outerProdMatrix`. -/
@[simp]
theorem outerProdMatrix_apply (v : EuclideanSpace ℝ ι) (i j : ι) :
    outerProdMatrix v i j = v i * v j := by
  rfl

/-- Every rank-one outer product matrix `outerProdMatrix v` is Hermitian (symmetric). -/
theorem outerProdMatrix_isHermitian (v : EuclideanSpace ℝ ι) :
    (outerProdMatrix v).IsHermitian := by
  ext i j
  simp [mul_comm]

/-- Every rank-one outer product matrix `outerProdMatrix v` is positive semidefinite. -/
theorem outerProdMatrix_posSemidef (v : EuclideanSpace ℝ ι) :
    (outerProdMatrix v).PosSemidef := by
  refine ⟨outerProdMatrix_isHermitian v, fun x ↦ ?_⟩
  have h : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * outerProdMatrix v i j * xj) =
      (x.sum fun i xi ↦ xi * v i) ^ 2 := by
    simp only [Finsupp.sum, star_trivial, outerProdMatrix_apply, sq, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h]
  exact sq_nonneg _

variable [Fintype ι]

/-- Matrix-vector multiplication of `outerProdMatrix v` against `x.ofLp` equals
`(inner ℝ v x • v).ofLp`. -/
theorem outerProdMatrix_mulVec (v x : EuclideanSpace ℝ ι) :
    outerProdMatrix v *ᵥ x.ofLp = (inner ℝ v x • v).ofLp := by
  ext i
  simp only [mulVec, dotProduct, outerProdMatrix_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The Euclidean linear map induced by `outerProdMatrix v` sends `x` to `inner ℝ v x • v`. -/
theorem outerProdMatrix_toEuclideanLin [DecidableEq ι] (v x : EuclideanSpace ℝ ι) :
    (outerProdMatrix v).toEuclideanLin x = inner ℝ v x • v := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, outerProdMatrix_mulVec]

/-- The quadratic form of `outerProdMatrix v` at `x` equals `(inner ℝ v x) ^ 2`. -/
theorem dotProduct_outerProdMatrix_mulVec (v x : EuclideanSpace ℝ ι) :
    x.ofLp ⬝ᵥ outerProdMatrix v *ᵥ x.ofLp = (inner ℝ v x) ^ 2 := by
  rw [outerProdMatrix_mulVec]
  simp only [dotProduct, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, sq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The trace of `outerProdMatrix v` equals `‖v‖ ^ 2`. -/
theorem outerProdMatrix_trace (v : EuclideanSpace ℝ ι) :
    (outerProdMatrix v).trace = ‖v‖ ^ 2 := by
  rw [Matrix.trace, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq]

/-- Squaring `outerProdMatrix v` multiplies it by `‖v‖ ^ 2`. -/
theorem outerProdMatrix_mul_self (v : EuclideanSpace ℝ ι) :
    outerProdMatrix v * outerProdMatrix v = ‖v‖ ^ 2 • outerProdMatrix v := by
  ext i j
  simp only [Matrix.mul_apply, outerProdMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The product of outer product matrices of orthogonal vectors vanishes. -/
theorem outerProdMatrix_mul_of_inner_eq_zero {u v : EuclideanSpace ℝ ι}
    (huv : inner ℝ u v = 0) :
    outerProdMatrix u * outerProdMatrix v = 0 := by
  ext i j
  simp only [Matrix.mul_apply, outerProdMatrix_apply, Matrix.zero_apply]
  have hinner : ∑ k : ι, u k * v k = 0 := by
    simpa [PiLp.inner_apply, mul_comm] using huv
  calc
    ∑ k : ι, u i * u k * (v k * v j)
        = u i * (∑ k : ι, u k * v k) * v j := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 0 := by rw [hinner]; ring

end OuterProd

/-! ### Orthogonal-Complement Projection Matrices -/

section OrthComplProj

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix of orthogonal projection onto the orthogonal complement of `span {u, v}` when
`u` and `v` are nonzero and orthogonal. -/
noncomputable def orthComplProjMatrix (u v : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (1 : Matrix ι ι ℝ) - (‖u‖ ^ 2)⁻¹ • outerProdMatrix u - (‖v‖ ^ 2)⁻¹ • outerProdMatrix v

/-- Definitional unfolding of `orthComplProjMatrix`. -/
theorem orthComplProjMatrix_def (u v : EuclideanSpace ℝ ι) :
    orthComplProjMatrix u v =
      (1 : Matrix ι ι ℝ) - (‖u‖ ^ 2)⁻¹ • outerProdMatrix u -
        (‖v‖ ^ 2)⁻¹ • outerProdMatrix v := by
  rfl

/-- Every `orthComplProjMatrix u v` is Hermitian (symmetric). -/
theorem orthComplProjMatrix_isHermitian (u v : EuclideanSpace ℝ ι) :
    (orthComplProjMatrix u v).IsHermitian := by
  ext i j
  simp only [orthComplProjMatrix_def, Matrix.conjTranspose_apply, star_trivial,
    Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    outerProdMatrix_apply, eq_comm, mul_comm]

/-- Action of `orthComplProjMatrix u v` as a linear map on `EuclideanSpace ℝ ι`. -/
theorem orthComplProjMatrix_toEuclideanLin (u v x : EuclideanSpace ℝ ι) :
    (orthComplProjMatrix u v).toEuclideanLin x =
      x - (inner ℝ u x / ‖u‖ ^ 2) • u - (inner ℝ v x / ‖v‖ ^ 2) • v := by
  rw [orthComplProjMatrix_def, map_sub, map_sub, map_smul, map_smul,
    LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    outerProdMatrix_toEuclideanLin, outerProdMatrix_toEuclideanLin,
    smul_smul, smul_smul, ← div_eq_inv_mul, ← div_eq_inv_mul]
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

/-- The projection matrix `orthComplProjMatrix u v` annihilates `u` when `u ≠ 0` and
`inner ℝ u v = 0`. -/
theorem orthComplProjMatrix_toEuclideanLin_left {u v : EuclideanSpace ℝ ι}
    (hu : u ≠ 0) (huv : inner ℝ u v = 0) :
    (orthComplProjMatrix u v).toEuclideanLin u = 0 := by
  rw [orthComplProjMatrix_toEuclideanLin, real_inner_self_eq_norm_sq,
    div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)), one_smul, sub_self,
    real_inner_comm, huv, zero_div, zero_smul, sub_zero]

/-- The projection matrix `orthComplProjMatrix u v` annihilates `v` when `v ≠ 0` and
`inner ℝ u v = 0`. -/
theorem orthComplProjMatrix_toEuclideanLin_right {u v : EuclideanSpace ℝ ι}
    (hv : v ≠ 0) (huv : inner ℝ u v = 0) :
    (orthComplProjMatrix u v).toEuclideanLin v = 0 := by
  rw [orthComplProjMatrix_toEuclideanLin, huv, zero_div, zero_smul, sub_zero,
    real_inner_self_eq_norm_sq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)),
    one_smul, sub_self]

/-- The projection matrix `orthComplProjMatrix u v` fixes every vector orthogonal to both
`u` and `v`. -/
theorem orthComplProjMatrix_toEuclideanLin_of_orth {u v x : EuclideanSpace ℝ ι}
    (hux : inner ℝ u x = 0) (hvx : inner ℝ v x = 0) :
    (orthComplProjMatrix u v).toEuclideanLin x = x := by
  rw [orthComplProjMatrix_toEuclideanLin, hux, hvx]
  simp

/-- For nonzero orthogonal vectors `u` and `v`, `orthComplProjMatrix u v` is idempotent. -/
theorem orthComplProjMatrix_mul_self {u v : EuclideanSpace ℝ ι}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : inner ℝ u v = 0) :
    orthComplProjMatrix u v * orthComplProjMatrix u v = orthComplProjMatrix u v := by
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm, huv]
  have hUV : outerProdMatrix u * outerProdMatrix v = 0 :=
    outerProdMatrix_mul_of_inner_eq_zero huv
  have hVU : outerProdMatrix v * outerProdMatrix u = 0 :=
    outerProdMatrix_mul_of_inner_eq_zero hvu
  have hUU : outerProdMatrix u * outerProdMatrix u = ‖u‖ ^ 2 • outerProdMatrix u :=
    outerProdMatrix_mul_self u
  have hVV : outerProdMatrix v * outerProdMatrix v = ‖v‖ ^ 2 • outerProdMatrix v :=
    outerProdMatrix_mul_self v
  rw [orthComplProjMatrix_def]
  simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    hUU, hVV, hUV, hVU, smul_zero, smul_smul]
  have hcoeffU : (‖u‖ ^ 2)⁻¹ * ((‖u‖ ^ 2)⁻¹ * ‖u‖ ^ 2) = (‖u‖ ^ 2)⁻¹ := by
    field_simp [hu2]
  have hcoeffV : (‖v‖ ^ 2)⁻¹ * ((‖v‖ ^ 2)⁻¹ * ‖v‖ ^ 2) = (‖v‖ ^ 2)⁻¹ := by
    field_simp [hv2]
  rw [hcoeffU, hcoeffV]
  abel

private lemma dotProduct_orthComplProjMatrix_eq_norm_sq {u v : EuclideanSpace ℝ ι}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : inner ℝ u v = 0) (x : EuclideanSpace ℝ ι) :
    x.ofLp ⬝ᵥ orthComplProjMatrix u v *ᵥ x.ofLp =
      ‖(orthComplProjMatrix u v).toEuclideanLin x‖ ^ 2 := by
  have hidem := orthComplProjMatrix_mul_self hu hv huv
  have hherm := orthComplProjMatrix_isHermitian u v
  have hP : orthComplProjMatrix u v =
      (orthComplProjMatrix u v)ᵀ * orthComplProjMatrix u v := by
    have ht : (orthComplProjMatrix u v)ᵀ = orthComplProjMatrix u v := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hherm
    rw [ht, hidem]
  calc
    x.ofLp ⬝ᵥ orthComplProjMatrix u v *ᵥ x.ofLp
        = x.ofLp ⬝ᵥ ((orthComplProjMatrix u v)ᵀ * orthComplProjMatrix u v) *ᵥ x.ofLp := by
          conv_lhs => rw [hP]
    _ = (orthComplProjMatrix u v *ᵥ x.ofLp) ⬝ᵥ (orthComplProjMatrix u v *ᵥ x.ofLp) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = ‖(orthComplProjMatrix u v).toEuclideanLin x‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, sq]

/-- For nonzero orthogonal vectors `u` and `v`, `orthComplProjMatrix u v` is positive
semidefinite. -/
theorem orthComplProjMatrix_posSemidef {u v : EuclideanSpace ℝ ι}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : inner ℝ u v = 0) :
    (orthComplProjMatrix u v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨orthComplProjMatrix_isHermitian u v, fun x ↦ ?_⟩
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have h : star x ⬝ᵥ orthComplProjMatrix u v *ᵥ x =
      ‖(orthComplProjMatrix u v).toEuclideanLin y‖ ^ 2 := by
    simpa [y] using dotProduct_orthComplProjMatrix_eq_norm_sq hu hv huv y
  rw [h]
  exact sq_nonneg _

/-- Scaling `orthComplProjMatrix u v` by `σ ^ 2` preserves positive semidefiniteness for
nonzero orthogonal `u` and `v`. -/
theorem orthComplProjMatrix_smul_posSemidef {u v : EuclideanSpace ℝ ι}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : inner ℝ u v = 0) (σ : ℝ) :
    (σ ^ 2 • orthComplProjMatrix u v).PosSemidef :=
  (orthComplProjMatrix_posSemidef hu hv huv).smul (sq_nonneg σ)

/-- For nonzero vectors `u` and `v`, the trace of `orthComplProjMatrix u v` equals
`(Fintype.card ι : ℝ) - 2`. -/
theorem orthComplProjMatrix_trace {u v : EuclideanSpace ℝ ι}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (orthComplProjMatrix u v).trace = (Fintype.card ι : ℝ) - 2 := by
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  rw [orthComplProjMatrix_def, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    outerProdMatrix_trace, outerProdMatrix_trace, inv_mul_cancel₀ hu2, inv_mul_cancel₀ hv2]
  ring

/-- For nonzero orthogonal vectors `u` and `v`, the trace of the square of
`orthComplProjMatrix u v` equals `(Fintype.card ι : ℝ) - 2`. -/
theorem orthComplProjMatrix_mul_self_trace {u v : EuclideanSpace ℝ ι}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : inner ℝ u v = 0) :
    (orthComplProjMatrix u v * orthComplProjMatrix u v).trace = (Fintype.card ι : ℝ) - 2 := by
  rw [orthComplProjMatrix_mul_self hu hv huv, orthComplProjMatrix_trace hu hv]

private lemma dotProduct_orthComplProjMatrix_le_norm_sq (u v x : EuclideanSpace ℝ ι) :
    x.ofLp ⬝ᵥ orthComplProjMatrix u v *ᵥ x.ofLp ≤ ‖x‖ ^ 2 := by
  rw [orthComplProjMatrix_def, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_outerProdMatrix_mulVec, dotProduct_outerProdMatrix_mulVec]
  have hx : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [sq]
  rw [hx]
  have h1 : 0 ≤ (‖u‖ ^ 2)⁻¹ * inner ℝ u x ^ 2 := by positivity
  have h2 : 0 ≤ (‖v‖ ^ 2)⁻¹ * inner ℝ v x ^ 2 := by positivity
  linarith

/-- For nonzero orthogonal vectors `u` and `v`, the orthogonal projection
`orthComplProjMatrix u v` is non-expansive on `EuclideanSpace ℝ ι`. -/
theorem norm_orthComplProjMatrix_toEuclideanLin_le {u v : EuclideanSpace ℝ ι}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : inner ℝ u v = 0) (x : EuclideanSpace ℝ ι) :
    ‖(orthComplProjMatrix u v).toEuclideanLin x‖ ≤ ‖x‖ := by
  have hsq : ‖(orthComplProjMatrix u v).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← dotProduct_orthComplProjMatrix_eq_norm_sq hu hv huv x]
    exact dotProduct_orthComplProjMatrix_le_norm_sq u v x
  nlinarith [norm_nonneg ((orthComplProjMatrix u v).toEuclideanLin x), norm_nonneg x]

/-- For nonzero orthogonal vectors `u` and `v`, the quadratic form of
`orthComplProjMatrix u v` is bounded above by `‖x‖ ^ 2`. -/
theorem dotProduct_orthComplProjMatrix_le {u v : EuclideanSpace ℝ ι}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : inner ℝ u v = 0) (x : EuclideanSpace ℝ ι) :
    x.ofLp ⬝ᵥ orthComplProjMatrix u v *ᵥ x.ofLp ≤ ‖x‖ ^ 2 := by
  rw [dotProduct_orthComplProjMatrix_eq_norm_sq hu hv huv x]
  have h := norm_orthComplProjMatrix_toEuclideanLin_le hu hv huv x
  nlinarith [norm_nonneg ((orthComplProjMatrix u v).toEuclideanLin x), norm_nonneg x]

end OrthComplProj

/-! ### Linear Functionals of Multivariate Gaussian Distributions -/

section LinearFunctionals

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The pushforward of a multivariate Gaussian distribution `multivariateGaussian μ S` along the
linear functional `x ↦ inner ℝ x a` is the univariate Gaussian distribution with mean
`inner ℝ μ a` and variance `a.ofLp ⬝ᵥ S *ᵥ a.ofLp`. -/
theorem map_inner_multivariateGaussian {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (a : EuclideanSpace ℝ ι) :
    (multivariateGaussian μ S).map (fun x : EuclideanSpace ℝ ι ↦ inner ℝ x a) =
      gaussianReal (inner ℝ μ a) (Real.toNNReal (a.ofLp ⬝ᵥ S *ᵥ a.ofLp)) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ inner ℝ x a) := by fun_prop
  have : IsFiniteMeasure
      ((multivariateGaussian μ S).map (fun x : EuclideanSpace ℝ ι ↦ inner ℝ x a)) :=
    Measure.isFiniteMeasure_map _ _
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply_real, integral_map hmeas.aemeasurable (by fun_prop)]
  have hint :
      ∫ x : EuclideanSpace ℝ ι, Complex.exp ((t : ℂ) * (inner ℝ x a : ℂ) * Complex.I)
          ∂multivariateGaussian μ S =
        charFun (multivariateGaussian μ S) (t • a) := by
    rw [charFun_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hmul : t * inner ℝ x a = inner ℝ x (t • a) := by
      rw [real_inner_smul_right]
    dsimp only
    rw [← ofReal_mul, hmul]
  rw [hint, charFun_multivariateGaussian hS (t • a), charFun_gaussianReal]
  have hquad_nonneg : 0 ≤ a.ofLp ⬝ᵥ S *ᵥ a.ofLp := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 a.ofLp
    simpa using h
  have hmean : inner ℝ (t • a) μ = t * inner ℝ μ a := by
    rw [real_inner_smul_left, real_inner_comm]
  have hquad : (t • a).ofLp ⬝ᵥ S *ᵥ (t • a).ofLp = t ^ 2 * (a.ofLp ⬝ᵥ S *ᵥ a.ofLp) := by
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [hmean, hquad]
  congr 1
  simp only [Real.coe_toNNReal _ hquad_nonneg, ofReal_mul, ofReal_pow]
  ring

/-- If `X` has law `multivariateGaussian μ S` with `S.PosSemidef`, then `fun ω ↦ inner ℝ (X ω) a`
has univariate Gaussian law `gaussianReal (inner ℝ μ a) (Real.toNNReal (a.ofLp ⬝ᵥ S *ᵥ a.ofLp))`. -/
theorem hasLaw_inner_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian μ S) P) (hS : S.PosSemidef)
    (a : EuclideanSpace ℝ ι) :
    HasLaw (fun ω ↦ inner ℝ (X ω) a)
      (gaussianReal (inner ℝ μ a) (Real.toNNReal (a.ofLp ⬝ᵥ S *ᵥ a.ofLp))) P := by
  have hmp :
      MeasurePreserving (fun x : EuclideanSpace ℝ ι ↦ inner ℝ x a)
        (multivariateGaussian μ S)
        (gaussianReal (inner ℝ μ a) (Real.toNNReal (a.ofLp ⬝ᵥ S *ᵥ a.ofLp))) :=
    ⟨by fun_prop, map_inner_multivariateGaussian hS a⟩
  exact hmp.fun_comp_hasLaw hX

/-- If `S` is positive semidefinite and `a.ofLp ⬝ᵥ S *ᵥ a.ofLp = 0`, then `inner ℝ x a = 0`
almost surely under the centered multivariate Gaussian measure `multivariateGaussian 0 S`. -/
theorem ae_inner_eq_zero_of_quadForm_eq_zero {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {a : EuclideanSpace ℝ ι} (ha : a.ofLp ⬝ᵥ S *ᵥ a.ofLp = 0) :
    ∀ᵐ x ∂(multivariateGaussian 0 S), inner ℝ x a = 0 := by
  have hmap :
      (multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ ι ↦ inner ℝ x a) =
        Measure.dirac 0 := by
    rw [map_inner_multivariateGaussian hS a, inner_zero_left, ha, Real.toNNReal_zero,
      gaussianReal_zero_var]
  have hlaw :
      HasLaw (fun x : EuclideanSpace ℝ ι ↦ inner ℝ x a) (Measure.dirac 0)
        (multivariateGaussian 0 S) :=
    ⟨by fun_prop, hmap⟩
  exact hlaw.ae_eq_of_dirac

end LinearFunctionals

/-! ### Projected and Isotropic Gaussian Measures -/

section ProjectedAndIsotropic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Centered multivariate Gaussian distribution on `EuclideanSpace ℝ ι` with covariance matrix
`σ ^ 2 • orthComplProjMatrix u v`, supported on the orthogonal complement of `span {u, v}` when
`u` and `v` are nonzero and orthogonal. -/
noncomputable def projectedGaussian (σ : ℝ) (u v : EuclideanSpace ℝ ι) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian 0 (σ ^ 2 • orthComplProjMatrix u v)

/-- Centered isotropic multivariate Gaussian distribution on `EuclideanSpace ℝ ι` with covariance
matrix `σ ^ 2 • 1`. -/
noncomputable def isotropicGaussian (σ : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))

/-- Definitional unfolding of `projectedGaussian`. -/
theorem projectedGaussian_def (σ : ℝ) (u v : EuclideanSpace ℝ ι) :
    projectedGaussian σ u v = multivariateGaussian 0 (σ ^ 2 • orthComplProjMatrix u v) := by
  rfl

/-- Definitional unfolding of `isotropicGaussian`. -/
theorem isotropicGaussian_def (σ : ℝ) :
    isotropicGaussian (ι := ι) σ = multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ)) := by
  rfl

/-- Every `projectedGaussian σ u v` is a probability measure. -/
instance isProbabilityMeasure_projectedGaussian (σ : ℝ) (u v : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (projectedGaussian σ u v) := by
  rw [projectedGaussian_def]
  infer_instance

/-- Every `isotropicGaussian σ` is a probability measure. -/
instance isProbabilityMeasure_isotropicGaussian (σ : ℝ) :
    IsProbabilityMeasure (isotropicGaussian (ι := ι) σ) := by
  rw [isotropicGaussian_def]
  infer_instance

/-- Under `projectedGaussian σ u v` with nonzero orthogonal `u` and `v`, the inner product
`inner ℝ ξ u` vanishes almost surely. -/
theorem ae_inner_eq_zero_projectedGaussian_left {u v : EuclideanSpace ℝ ι}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : inner ℝ u v = 0) (σ : ℝ) :
    ∀ᵐ ξ ∂(projectedGaussian σ u v), inner ℝ ξ u = 0 := by
  rw [projectedGaussian_def]
  refine ae_inner_eq_zero_of_quadForm_eq_zero
    (orthComplProjMatrix_smul_posSemidef hu hv huv σ) ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_orthComplProjMatrix_eq_norm_sq hu hv huv u,
    orthComplProjMatrix_toEuclideanLin_left hu huv]
  simp

/-- Under `projectedGaussian σ u v` with nonzero orthogonal `u` and `v`, the inner product
`inner ℝ ξ v` vanishes almost surely. -/
theorem ae_inner_eq_zero_projectedGaussian_right {u v : EuclideanSpace ℝ ι}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : inner ℝ u v = 0) (σ : ℝ) :
    ∀ᵐ ξ ∂(projectedGaussian σ u v), inner ℝ ξ v = 0 := by
  rw [projectedGaussian_def]
  refine ae_inner_eq_zero_of_quadForm_eq_zero
    (orthComplProjMatrix_smul_posSemidef hu hv huv σ) ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_orthComplProjMatrix_eq_norm_sq hu hv huv v,
    orthComplProjMatrix_toEuclideanLin_right hv huv]
  simp

/-- If `X` has law `projectedGaussian σ u v` with nonzero orthogonal `u` and `v`, then
`fun ω ↦ inner ℝ (X ω) a` has centered Gaussian law with variance
`σ ^ 2 * ‖(orthComplProjMatrix u v).toEuclideanLin a‖ ^ 2`. -/
theorem hasLaw_inner_projectedGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {σ : ℝ} {u v : EuclideanSpace ℝ ι}
    (hX : HasLaw X (projectedGaussian σ u v) P)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : inner ℝ u v = 0) (a : EuclideanSpace ℝ ι) :
    HasLaw (fun ω ↦ inner ℝ (X ω) a)
      (gaussianReal 0
        (Real.toNNReal (σ ^ 2 * ‖(orthComplProjMatrix u v).toEuclideanLin a‖ ^ 2))) P := by
  rw [projectedGaussian_def] at hX
  have h := hasLaw_inner_multivariateGaussian hX
    (orthComplProjMatrix_smul_posSemidef hu hv huv σ) a
  rw [inner_zero_left, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_orthComplProjMatrix_eq_norm_sq hu hv huv a] at h
  exact h

/-- If `X` has law `isotropicGaussian σ`, then `fun ω ↦ inner ℝ (X ω) a` has centered Gaussian
law with variance `σ ^ 2 * ‖a‖ ^ 2`. -/
theorem hasLaw_inner_isotropicGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {σ : ℝ}
    (hX : HasLaw X (isotropicGaussian σ) P) (a : EuclideanSpace ℝ ι) :
    HasLaw (fun ω ↦ inner ℝ (X ω) a)
      (gaussianReal 0 (Real.toNNReal (σ ^ 2 * ‖a‖ ^ 2))) P := by
  rw [isotropicGaussian_def] at hX
  have hS : (σ ^ 2 • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have h := hasLaw_inner_multivariateGaussian hX hS a
  have hquad : a.ofLp ⬝ᵥ (σ ^ 2 • (1 : Matrix ι ι ℝ)) *ᵥ a.ofLp = σ ^ 2 * ‖a‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.real_norm_sq_eq, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by simp [sq]
  rw [inner_zero_left, hquad] at h
  exact h

end ProjectedAndIsotropic

/-! ### Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` using the first two standard
basis vectors `e₀` and `e₁`. -/
theorem exists_projectedGaussian_orth_witness :
    ∃ u v : EuclideanSpace ℝ (Fin 3),
      u ≠ 0 ∧ v ≠ 0 ∧ inner ℝ u v = 0 ∧
        (orthComplProjMatrix u v).trace = 1 ∧
        (orthComplProjMatrix u v).PosSemidef ∧
        IsProbabilityMeasure (projectedGaussian 1 u v) ∧
        ∀ᵐ ξ ∂(projectedGaussian 1 u v), inner ℝ ξ u = 0 ∧ inner ℝ ξ v = 0 := by
  let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have hu : u ≠ 0 := by
    intro h
    have h0 : u 0 = 0 := by rw [h]; rfl
    simp [u] at h0
  have hv : v ≠ 0 := by
    intro h
    have h1 : v 1 = 0 := by rw [h]; rfl
    simp [v] at h1
  have huv : inner ℝ u v = 0 := by
    simp [u, v, PiLp.inner_apply]
  refine ⟨u, v, hu, hv, huv, ?_, orthComplProjMatrix_posSemidef hu hv huv, inferInstance, ?_⟩
  · rw [orthComplProjMatrix_trace hu hv]
    norm_num
  · exact (ae_inner_eq_zero_projectedGaussian_left hu hv huv 1).and
      (ae_inner_eq_zero_projectedGaussian_right hu hv huv 1)

end Witness

end ProbabilityTheory

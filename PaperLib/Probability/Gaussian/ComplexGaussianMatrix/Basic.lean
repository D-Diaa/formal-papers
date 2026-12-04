module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Isotropic Proper Complex Gaussian Laws, Bilinear Forms, and MMSE Decomposition

This module develops isotropic proper complex Gaussian probability measures on finite complex
coordinate spaces `ι → ℂ`, coordinate independence, Euclidean norm moments, second moments of
independent Hermitian inner products and complex bilinear matrix forms, and the linear-Gaussian
minimum mean-square error (MMSE) estimation decomposition:

1. **Isotropic proper complex Gaussian law**: `PaperLib.ProbabilityTheory.isotropicComplexGaussian`
   with mean `0` and scalar covariance `(v : ℂ) • (1 : Matrix ι ι ℂ)`, positive (semi)definiteness
   criteria `PaperLib.ProbabilityTheory.posSemidef_smul_one_complex` and
   `PaperLib.ProbabilityTheory.posDef_smul_one_complex`, and exact first, second, and fourth
   coordinate moments.
2. **Coordinate independence and Euclidean norm moments**: mutual independence of coordinates
   `PaperLib.ProbabilityTheory.iIndepFun_eval_isotropicComplexGaussian`, first and second moments of
   `∑ i : ι, ‖z i‖ ^ 2`, and `ProbabilityTheory.HasLaw` transfer lemmas.
3. **Independent Hermitian inner products and bilinear matrix forms**: vanishing mean and exact
   second moment `Fintype.card ι * vx * vy` for independent inner products
   `∑ i : ι, star (X ω i) * Y ω i`, and exact second moment
   `Fintype.card κ * Fintype.card ι * vf * vx * vy` for independent bilinear matrix forms
   `∑ a : κ, ∑ b : ι, star (X ω a) * F ω (a, b) * Y ω b`.
4. **Complex linear-Gaussian MMSE estimation decomposition**: posterior variance
   `PaperLib.ProbabilityTheory.mmseVariance`, MMSE estimator
   `PaperLib.ProbabilityTheory.mmseEstimate`, marginal laws of the MMSE estimate and estimation
   error, independence of the estimate and error
   `PaperLib.ProbabilityTheory.indepFun_mmseEstimate_sub`, and the cross-inner-product second moment
   `PaperLib.ProbabilityTheory.integral_norm_sq_inner_mmseEstimate_self`.

## Main declarations

- `PaperLib.ProbabilityTheory.isotropicComplexGaussian`,
  `PaperLib.ProbabilityTheory.isotropicComplexGaussian_def`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_isotropicComplexGaussian`,
  `PaperLib.ProbabilityTheory.posSemidef_smul_one_complex`,
  `PaperLib.ProbabilityTheory.posDef_smul_one_complex`,
  `PaperLib.ProbabilityTheory.integral_eval_isotropicComplexGaussian`,
  `PaperLib.ProbabilityTheory.integral_star_eval_isotropicComplexGaussian`,
  `PaperLib.ProbabilityTheory.integral_mul_conj_eval_isotropicComplexGaussian`,
  `PaperLib.ProbabilityTheory.integral_norm_sq_eval_isotropicComplexGaussian`,
  `PaperLib.ProbabilityTheory.integral_norm_pow_four_eval_isotropicComplexGaussian`,
  `PaperLib.ProbabilityTheory.integral_norm_sq_mul_norm_sq_eval_isotropicComplexGaussian`.
- `PaperLib.ProbabilityTheory.iIndepFun_eval_isotropicComplexGaussian`,
  `PaperLib.ProbabilityTheory.HasLaw.iIndepFun_eval_isotropicComplexGaussian`,
  `PaperLib.ProbabilityTheory.integrable_sum_norm_sq_isotropicComplexGaussian`,
  `PaperLib.ProbabilityTheory.integral_sum_norm_sq_isotropicComplexGaussian`,
  `PaperLib.ProbabilityTheory.HasLaw.integral_sum_norm_sq_isotropicComplexGaussian`,
  `PaperLib.ProbabilityTheory.integrable_sum_norm_sq_sq_isotropicComplexGaussian`,
  `PaperLib.ProbabilityTheory.integral_sum_norm_sq_sq_isotropicComplexGaussian`,
  `PaperLib.ProbabilityTheory.HasLaw.integral_sum_norm_sq_sq_isotropicComplexGaussian`.
- `PaperLib.ProbabilityTheory.integral_inner_of_indepFun_isotropicComplexGaussian`,
  `PaperLib.ProbabilityTheory.integrable_norm_sq_inner_of_indepFun_isotropicComplexGaussian`,
  `PaperLib.ProbabilityTheory.integral_norm_sq_inner_of_indepFun_isotropicComplexGaussian`,
  `PaperLib.ProbabilityTheory.integrable_norm_sq_bilinear_of_indepFun_isotropicComplexGaussian`,
  `PaperLib.ProbabilityTheory.integral_norm_sq_bilinear_of_indepFun_isotropicComplexGaussian`.
- `PaperLib.ProbabilityTheory.mmseVariance`, `PaperLib.ProbabilityTheory.mmseEstimate`,
  `PaperLib.ProbabilityTheory.mmseVariance_nonneg`, `PaperLib.ProbabilityTheory.mmseVariance_le`,
  `PaperLib.ProbabilityTheory.hasLaw_mmseEstimate`,
  `PaperLib.ProbabilityTheory.hasLaw_sub_mmseEstimate`,
  `PaperLib.ProbabilityTheory.indepFun_mmseEstimate_sub`,
  `PaperLib.ProbabilityTheory.integral_norm_sq_inner_mmseEstimate_self`.
-/

public section

noncomputable section

open MeasureTheory TauCeti.Probability
open scoped BigOperators ComplexOrder Matrix RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### 1. Isotropic proper complex Gaussian law and coordinate moments -/

/-- A nonnegative real scalar multiple of the complex identity matrix is Hermitian positive
semidefinite. -/
theorem posSemidef_smul_one_complex {ι : Type*} [DecidableEq ι] {v : ℝ} (hv : 0 ≤ v) :
    ((v : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  have h : (v : ℂ) • (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ : ι ↦ (v : ℂ)) := by
    ext i j
    simp [Matrix.diagonal, Matrix.one_apply]
  rw [h]
  exact Matrix.PosSemidef.diagonal (fun _ ↦ RCLike.ofReal_nonneg.2 hv)

/-- A positive real scalar multiple of the complex identity matrix is Hermitian positive
definite. -/
theorem posDef_smul_one_complex {ι : Type*} [DecidableEq ι] {v : ℝ} (hv : 0 < v) :
    ((v : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
  have h : (v : ℂ) • (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ : ι ↦ (v : ℂ)) := by
    ext i j
    simp [Matrix.diagonal, Matrix.one_apply]
  rw [h]
  exact Matrix.PosDef.diagonal (fun _ ↦ RCLike.ofReal_pos.2 hv)

/-- The centered isotropic proper complex Gaussian law on `ι → ℂ` with coordinate variance `v`.
When `v < 0` on a nonempty index type, the underlying `properComplexGaussianMeasure` defaults to
the Dirac mass at `0`. -/
def isotropicComplexGaussian (ι : Type*) [Fintype ι] [DecidableEq ι] (v : ℝ) :
    Measure (ι → ℂ) :=
  properComplexGaussianMeasure 0 ((v : ℂ) • (1 : Matrix ι ι ℂ))

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.isotropicComplexGaussian`. -/
theorem isotropicComplexGaussian_def (ι : Type*) [Fintype ι] [DecidableEq ι] (v : ℝ) :
    isotropicComplexGaussian ι v =
      properComplexGaussianMeasure 0 ((v : ℂ) • (1 : Matrix ι ι ℂ)) := by
  rfl

instance isProbabilityMeasure_isotropicComplexGaussian (ι : Type*) [Fintype ι] [DecidableEq ι]
    (v : ℝ) : IsProbabilityMeasure (isotropicComplexGaussian ι v) := by
  rw [isotropicComplexGaussian_def]
  infer_instance

instance isGaussian_isotropicComplexGaussian (ι : Type*) [Fintype ι] [DecidableEq ι] (v : ℝ) :
    IsGaussian (isotropicComplexGaussian ι v) := by
  rw [isotropicComplexGaussian_def]
  infer_instance

/-- Zero coordinate variance gives the point mass at zero. -/
@[simp]
theorem isotropicComplexGaussian_zero (ι : Type*) [Fintype ι] [DecidableEq ι] :
    isotropicComplexGaussian ι 0 = Measure.dirac 0 := by
  simp [isotropicComplexGaussian_def]

section CoordinateMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every coordinate of an isotropic proper complex Gaussian has mean zero. -/
@[simp]
theorem integral_eval_isotropicComplexGaussian (v : ℝ) (i : ι) :
    ∫ z, z i ∂isotropicComplexGaussian ι v = 0 := by
  rw [isotropicComplexGaussian_def]
  have hint : Integrable (id : (ι → ℂ) → (ι → ℂ))
      (properComplexGaussianMeasure 0 ((v : ℂ) • (1 : Matrix ι ι ℂ))) :=
    (IsGaussian.memLp_id _ 1 (by simp)).integrable le_rfl
  have h := (ContinuousLinearMap.proj (R := ℝ) i : (ι → ℂ) →L[ℝ] ℂ).integral_comp_id_comm hint
  simpa using h

/-- Every conjugated coordinate of an isotropic proper complex Gaussian has mean zero. -/
theorem integral_star_eval_isotropicComplexGaussian (v : ℝ) (i : ι) :
    ∫ z, star (z i) ∂isotropicComplexGaussian ι v = 0 := by
  simp_rw [Complex.star_def]
  rw [integral_conj, integral_eval_isotropicComplexGaussian, map_zero]

/-- Coordinate products `z i * star (z j)` are integrable under `isotropicComplexGaussian`. -/
theorem integrable_mul_conj_eval_isotropicComplexGaussian (v : ℝ) (i j : ι) :
    Integrable (fun z ↦ z i * star (z j)) (isotropicComplexGaussian ι v) := by
  simpa [isotropicComplexGaussian_def] using
    integrable_mul_conj_sub_properComplexGaussianMeasure 0 ((v : ℂ) • (1 : Matrix ι ι ℂ)) i j

/-- For `0 ≤ v`, the complex covariance between coordinates `i` and `j` is `v` on the diagonal
and `0` off the diagonal. -/
theorem integral_mul_conj_eval_isotropicComplexGaussian {v : ℝ} (hv : 0 ≤ v) (i j : ι) :
    ∫ z, z i * star (z j) ∂isotropicComplexGaussian ι v = if i = j then (v : ℂ) else 0 := by
  have h := integral_mul_conj_sub_properComplexGaussianMeasure (0 : ι → ℂ)
    (posSemidef_smul_one_complex hv) i j
  simpa [isotropicComplexGaussian_def, Matrix.smul_apply, Matrix.one_apply] using h

/-- For `0 ≤ v`, the diagonal covariance `∫ z, z i * star (z i)` equals `(v : ℂ)`. -/
theorem integral_mul_conj_eval_isotropicComplexGaussian_self {v : ℝ} (hv : 0 ≤ v) (i : ι) :
    ∫ z, z i * star (z i) ∂isotropicComplexGaussian ι v = (v : ℂ) := by
  rw [integral_mul_conj_eval_isotropicComplexGaussian hv]
  simp

/-- For `0 ≤ v` and distinct indices `i ≠ j`, `∫ z, z i * star (z j)` vanishes. -/
theorem integral_mul_conj_eval_isotropicComplexGaussian_of_ne {v : ℝ} (hv : 0 ≤ v) {i j : ι}
    (hij : i ≠ j) :
    ∫ z, z i * star (z j) ∂isotropicComplexGaussian ι v = 0 := by
  rw [integral_mul_conj_eval_isotropicComplexGaussian hv]
  simp [hij]

/-- Unconjugated coordinate products `z i * z j` are integrable under
`isotropicComplexGaussian`. -/
theorem integrable_mul_eval_isotropicComplexGaussian (v : ℝ) (i j : ι) :
    Integrable (fun z ↦ z i * z j) (isotropicComplexGaussian ι v) := by
  simpa [isotropicComplexGaussian_def] using
    integrable_mul_sub_properComplexGaussianMeasure 0 ((v : ℂ) • (1 : Matrix ι ι ℂ)) i j

/-- For `0 ≤ v`, the complex pseudocovariance `∫ z, z i * z j` vanishes. -/
@[simp]
theorem integral_mul_eval_isotropicComplexGaussian {v : ℝ} (hv : 0 ≤ v) (i j : ι) :
    ∫ z, z i * z j ∂isotropicComplexGaussian ι v = 0 := by
  have h := integral_mul_sub_properComplexGaussianMeasure (0 : ι → ℂ)
    (posSemidef_smul_one_complex hv) i j
  simpa [isotropicComplexGaussian_def] using h

/-- Squared coordinate moduli `‖z i‖ ^ 2` are integrable under `isotropicComplexGaussian`. -/
theorem integrable_norm_sq_eval_isotropicComplexGaussian (v : ℝ) (i : ι) :
    Integrable (fun z ↦ ‖z i‖ ^ 2) (isotropicComplexGaussian ι v) := by
  simpa [isotropicComplexGaussian_def] using
    integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 ((v : ℂ) • (1 : Matrix ι ι ℂ)) i

/-- For `0 ≤ v`, the mean squared modulus `∫ z, ‖z i‖ ^ 2` equals `v`. -/
@[simp]
theorem integral_norm_sq_eval_isotropicComplexGaussian {v : ℝ} (hv : 0 ≤ v) (i : ι) :
    ∫ z, ‖z i‖ ^ 2 ∂isotropicComplexGaussian ι v = v := by
  have h := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : ι → ℂ)
    (posSemidef_smul_one_complex hv) i
  simpa [isotropicComplexGaussian_def] using h

private theorem norm_sq_eq_mul_conj (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]

private theorem norm_sq_mul_norm_sq_eq_complex (w₁ w₂ : ℂ) :
    ((‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 : ℝ) : ℂ) = w₁ * star w₁ * w₂ * star w₂ := by
  rw [Complex.ofReal_mul, norm_sq_eq_mul_conj w₁, norm_sq_eq_mul_conj w₂]
  ring

/-- Products of squared coordinate moduli `‖z i‖ ^ 2 * ‖z j‖ ^ 2` are integrable under
`isotropicComplexGaussian`. -/
theorem integrable_norm_sq_mul_norm_sq_eval_isotropicComplexGaussian (v : ℝ) (i j : ι) :
    Integrable (fun z ↦ ‖z i‖ ^ 2 * ‖z j‖ ^ 2) (isotropicComplexGaussian ι v) := by
  let f : Fin 2 → ι := fun k ↦ if k = 0 then i else j
  have h := integrable_prod_mul_prod_conj_sub_properComplexGaussianMeasure (0 : ι → ℂ)
    ((v : ℂ) • (1 : Matrix ι ι ℂ)) Finset.univ Finset.univ f f 0 0
  have hre : Integrable
      (fun z ↦ ((z i * z j) * (star (z i) * star (z j))).re) (isotropicComplexGaussian ι v) := by
    simpa [isotropicComplexGaussian_def, Fin.prod_univ_two, f] using h.re
  refine hre.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [show (z i * z j) * (star (z i) * star (z j)) = z i * star (z i) * z j * star (z j) by ring,
    ← norm_sq_mul_norm_sq_eq_complex, Complex.ofReal_re]

/-- Fourth moments `‖z i‖ ^ 4` of coordinate moduli are integrable under
`isotropicComplexGaussian`. -/
theorem integrable_norm_pow_four_eval_isotropicComplexGaussian (v : ℝ) (i : ι) :
    Integrable (fun z ↦ ‖z i‖ ^ 4) (isotropicComplexGaussian ι v) := by
  refine (integrable_norm_sq_mul_norm_sq_eval_isotropicComplexGaussian v i i).congr
    (Filter.Eventually.of_forall fun z ↦ ?_)
  ring

private theorem integral_norm_sq_mul_norm_sq_eval_isotropicComplexGaussian_general
    {v : ℝ} (hv : 0 ≤ v) (i j : ι) :
    ∫ z, ‖z i‖ ^ 2 * ‖z j‖ ^ 2 ∂isotropicComplexGaussian ι v =
      v ^ 2 + if i = j then v ^ 2 else 0 := by
  let f : Fin 2 → ι := fun k ↦ if k = 0 then i else j
  have hf0 : f 0 = i := rfl
  have hf1 : f 1 = j := rfl
  have hs0 : (0 : Fin 2).succAbove default = 1 := rfl
  have hs1 : (1 : Fin 2).succAbove default = 0 := rfl
  have h := integral_prod_norm_sq_sub_properComplexGaussianMeasure (0 : ι → ℂ)
    (posSemidef_smul_one_complex hv) f
  rw [Matrix.permanent_succ_column _ 0, Fin.sum_univ_two, Matrix.permanent_unique,
    Matrix.permanent_unique] at h
  simp only [Fin.prod_univ_two, Matrix.submatrix_apply, hs0, hs1, hf0, hf1,
    Pi.zero_apply, sub_zero, ← isotropicComplexGaussian_def, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Matrix.smul_apply, Matrix.one_apply, ite_true, smul_eq_mul,
    mul_one] at h
  have hint := integrable_norm_sq_mul_norm_sq_eval_isotropicComplexGaussian v i j
  have hcast :
      ((∫ z, ‖z i‖ ^ 2 * ‖z j‖ ^ 2 ∂isotropicComplexGaussian ι v : ℝ) : ℂ) =
        ∫ z, ((‖z i‖ ^ 2 * ‖z j‖ ^ 2 : ℝ) : ℂ) ∂isotropicComplexGaussian ι v := by
    simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hint).symm
  rw [← hcast] at h
  have hre := congrArg Complex.re h
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.ofReal_re] at hre ⊢
    linear_combination hre
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ite_false, mul_zero, add_zero, Complex.ofReal_re] at hre ⊢
    linear_combination hre

/-- For `0 ≤ v`, the fourth moment `∫ z, ‖z i‖ ^ 4` of a coordinate modulus equals `2 * v ^ 2`. -/
@[simp]
theorem integral_norm_pow_four_eval_isotropicComplexGaussian {v : ℝ} (hv : 0 ≤ v) (i : ι) :
    ∫ z, ‖z i‖ ^ 4 ∂isotropicComplexGaussian ι v = 2 * v ^ 2 := by
  have h := integral_norm_sq_mul_norm_sq_eval_isotropicComplexGaussian_general hv i i
  simp only [ite_true] at h
  have hpow : (fun z : ι → ℂ ↦ ‖z i‖ ^ 4) = fun z ↦ ‖z i‖ ^ 2 * ‖z i‖ ^ 2 := by
    funext z
    ring
  rw [hpow, h]
  ring

/-- For `0 ≤ v` and distinct indices `i ≠ j`, `∫ z, ‖z i‖ ^ 2 * ‖z j‖ ^ 2` equals `v ^ 2`. -/
theorem integral_norm_sq_mul_norm_sq_eval_isotropicComplexGaussian {v : ℝ} (hv : 0 ≤ v) {i j : ι}
    (hij : i ≠ j) :
    ∫ z, ‖z i‖ ^ 2 * ‖z j‖ ^ 2 ∂isotropicComplexGaussian ι v = v ^ 2 := by
  simpa [hij] using integral_norm_sq_mul_norm_sq_eval_isotropicComplexGaussian_general hv i j

end CoordinateMoments

/-! ### 2. Coordinate independence and Euclidean norm moments -/

section CoordinateIndependenceAndNorms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem ofReal_real_inner_mul_real_inner (x y z₁ z₂ : ℂ) :
    ((⟪x, z₁⟫ * ⟪y, z₂⟫ : ℝ) : ℂ) =
      (1 / 4 : ℂ) * (star x * star y * (z₁ * z₂) + star x * y * (z₁ * star z₂) +
        x * star y * (z₂ * star z₁) + x * y * star (z₁ * z₂)) := by
  apply Complex.ext
  · simp
    ring
  · simp
    ring

/-- For `0 ≤ v`, the coordinates `fun i (z : ι → ℂ) ↦ z i` are mutually independent under
`isotropicComplexGaussian ι v`. -/
theorem iIndepFun_eval_isotropicComplexGaussian {v : ℝ} (hv : 0 ≤ v) :
    iIndepFun (fun i (z : ι → ℂ) ↦ z i) (isotropicComplexGaussian ι v) := by
  refine HasGaussianLaw.iIndepFun_of_covariance_inner
    (IsGaussian.hasGaussianLaw_id (μ := isotropicComplexGaussian ι v)) fun i j hij x y ↦ ?_
  let μ := isotropicComplexGaussian ι v
  have hint_coord (k : ι) : Integrable (fun z : ι → ℂ ↦ z k) μ :=
    (memLp_apply_properComplexGaussianMeasure 0 ((v : ℂ) • 1) k 1 (by simp)).integrable le_rfl
  have hmean (w : ℂ) (k : ι) : ∫ z : ι → ℂ, ⟪w, z k⟫ ∂μ = 0 := by
    have h := (innerSL ℝ w).integral_comp_comm (hint_coord k)
    simpa [μ, integral_eval_isotropicComplexGaussian] using h
  rw [covariance, hmean x i, hmean y j]
  simp only [sub_zero]
  have h1 : Integrable (fun z : ι → ℂ ↦ star x * star y * (z i * z j)) μ :=
    (integrable_mul_eval_isotropicComplexGaussian v i j).const_mul _
  have h2 : Integrable (fun z : ι → ℂ ↦ star x * y * (z i * star (z j))) μ :=
    (integrable_mul_conj_eval_isotropicComplexGaussian v i j).const_mul _
  have h3 : Integrable (fun z : ι → ℂ ↦ x * star y * (z j * star (z i))) μ :=
    (integrable_mul_conj_eval_isotropicComplexGaussian v j i).const_mul _
  have h4 : Integrable (fun z : ι → ℂ ↦ x * y * star (z i * z j)) μ :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp
      (integrable_mul_eval_isotropicComplexGaussian v i j)).const_mul _
  have h12 : Integrable
      (fun z : ι → ℂ ↦ star x * star y * (z i * z j) + star x * y * (z i * star (z j))) μ :=
    h1.add h2
  have h123 : Integrable
      (fun z : ι → ℂ ↦ star x * star y * (z i * z j) + star x * y * (z i * star (z j)) +
        x * star y * (z j * star (z i))) μ :=
    h12.add h3
  have hi2 : MemLp (fun z : ι → ℂ ↦ ⟪x, z i⟫) 2 μ :=
    (IsGaussian.memLp_id _ 2 (by simp)).continuousLinearMap_comp
      ((innerSL ℝ x).comp (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ))
  have hj2 : MemLp (fun z : ι → ℂ ↦ ⟪y, z j⟫) 2 μ :=
    (IsGaussian.memLp_id _ 2 (by simp)).continuousLinearMap_comp
      ((innerSL ℝ y).comp (ContinuousLinearMap.proj j : (ι → ℂ) →L[ℝ] ℂ))
  have hint_prod : Integrable (fun z : ι → ℂ ↦ ⟪x, z i⟫ * ⟪y, z j⟫) μ :=
    hi2.integrable_mul hj2
  have hcast :
      ((∫ z : ι → ℂ, ⟪x, z i⟫ * ⟪y, z j⟫ ∂μ : ℝ) : ℂ) =
        ∫ z : ι → ℂ, ((⟪x, z i⟫ * ⟪y, z j⟫ : ℝ) : ℂ) ∂μ := by
    simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hint_prod).symm
  have hcomplex : ((∫ z : ι → ℂ, ⟪x, z i⟫ * ⟪y, z j⟫ ∂μ : ℝ) : ℂ) = 0 := by
    rw [hcast]
    simp_rw [ofReal_real_inner_mul_real_inner]
    rw [integral_const_mul, integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    have hconj : ∫ z : ι → ℂ, star (z i * z j) ∂μ = 0 := by
      simp_rw [Complex.star_def]
      rw [integral_conj, integral_mul_eval_isotropicComplexGaussian hv, map_zero]
    rw [hconj, integral_mul_eval_isotropicComplexGaussian hv,
      integral_mul_conj_eval_isotropicComplexGaussian_of_ne hv hij,
      integral_mul_conj_eval_isotropicComplexGaussian_of_ne hv hij.symm]
    ring
  exact Complex.ofReal_eq_zero.mp hcomplex

/-- The squared Euclidean norm `∑ i : ι, ‖z i‖ ^ 2` is integrable under
`isotropicComplexGaussian ι v`. -/
theorem integrable_sum_norm_sq_isotropicComplexGaussian (v : ℝ) :
    Integrable (fun z : ι → ℂ ↦ ∑ i : ι, ‖z i‖ ^ 2) (isotropicComplexGaussian ι v) :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrable_norm_sq_eval_isotropicComplexGaussian v i

/-- For `0 ≤ v`, the expected squared Euclidean norm under `isotropicComplexGaussian ι v` is
`Fintype.card ι * v`. -/
@[simp]
theorem integral_sum_norm_sq_isotropicComplexGaussian {v : ℝ} (hv : 0 ≤ v) :
    ∫ z : ι → ℂ, ∑ i : ι, ‖z i‖ ^ 2 ∂isotropicComplexGaussian ι v = Fintype.card ι * v := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_norm_sq_eval_isotropicComplexGaussian v i]
  simp [integral_norm_sq_eval_isotropicComplexGaussian hv]

/-- The fourth Euclidean norm `(∑ i : ι, ‖z i‖ ^ 2) ^ 2` is integrable under
`isotropicComplexGaussian ι v`. -/
theorem integrable_sum_norm_sq_sq_isotropicComplexGaussian (v : ℝ) :
    Integrable (fun z : ι → ℂ ↦ (∑ i : ι, ‖z i‖ ^ 2) ^ 2) (isotropicComplexGaussian ι v) := by
  have hsum : (fun z : ι → ℂ ↦ (∑ i : ι, ‖z i‖ ^ 2) ^ 2) =
      fun z ↦ ∑ i : ι, ∑ j : ι, ‖z i‖ ^ 2 * ‖z j‖ ^ 2 := by
    funext z
    rw [sq, Finset.sum_mul_sum]
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_norm_sq_mul_norm_sq_eval_isotropicComplexGaussian v i j

/-- For `0 ≤ v`, the expected fourth Euclidean norm `(∑ i : ι, ‖z i‖ ^ 2) ^ 2` under
`isotropicComplexGaussian ι v` is `Fintype.card ι * (Fintype.card ι + 1) * v ^ 2`. -/
@[simp]
theorem integral_sum_norm_sq_sq_isotropicComplexGaussian {v : ℝ} (hv : 0 ≤ v) :
    ∫ z : ι → ℂ, (∑ i : ι, ‖z i‖ ^ 2) ^ 2 ∂isotropicComplexGaussian ι v =
      Fintype.card ι * (Fintype.card ι + 1) * v ^ 2 := by
  have hsum : (fun z : ι → ℂ ↦ (∑ i : ι, ‖z i‖ ^ 2) ^ 2) =
      fun z ↦ ∑ i : ι, ∑ j : ι, ‖z i‖ ^ 2 * ‖z j‖ ^ 2 := by
    funext z
    rw [sq, Finset.sum_mul_sum]
  rw [hsum, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_norm_sq_mul_norm_sq_eval_isotropicComplexGaussian v i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_norm_sq_mul_norm_sq_eval_isotropicComplexGaussian v _ j,
    integral_norm_sq_mul_norm_sq_eval_isotropicComplexGaussian_general hv]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

end CoordinateIndependenceAndNorms

section HasLawTransfer

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  {P : Measure Ω} {X : Ω → ι → ℂ} {v : ℝ}

/-- If `X` has law `isotropicComplexGaussian ι v` with `0 ≤ v`, its coordinates `X · i` are
mutually independent under `P`. -/
theorem HasLaw.iIndepFun_eval_isotropicComplexGaussian
    (hX : HasLaw X (isotropicComplexGaussian ι v) P) (hv : 0 ≤ v) :
    iIndepFun (fun i ω ↦ X ω i) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hmeas : ∀ i : ι, AEMeasurable (fun ω ↦ X ω i) P :=
    fun i ↦ (measurable_pi_apply i).comp_aemeasurable hX.aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hmeas]
  have hind : iIndepFun (fun i (z : ι → ℂ) ↦ z i) (isotropicComplexGaussian ι v) :=
    PaperLib.ProbabilityTheory.iIndepFun_eval_isotropicComplexGaussian hv
  have hpi := hind.map_fun_eq_pi_map (fun i ↦ (measurable_pi_apply i).aemeasurable)
  have hid : (fun z : ι → ℂ ↦ fun i ↦ z i) = id := rfl
  rw [hid, Measure.map_id] at hpi
  have hmap_eq : (fun ω i ↦ X ω i) = X := rfl
  rw [hmap_eq, hX.map_eq, hpi]
  congr 1
  ext i : 1
  have hcomp : (fun ω ↦ X ω i) = (fun z : ι → ℂ ↦ z i) ∘ X := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
    hX.aemeasurable, hX.map_eq]

/-- Integrability of the squared Euclidean norm `∑ i : ι, ‖X ω i‖ ^ 2` for an isotropic complex
Gaussian random vector. -/
theorem HasLaw.integrable_sum_norm_sq_isotropicComplexGaussian
    (hX : HasLaw X (isotropicComplexGaussian ι v) P) :
    Integrable (fun ω ↦ ∑ i : ι, ‖X ω i‖ ^ 2) P := by
  have hint : Integrable (fun z : ι → ℂ ↦ ∑ i : ι, ‖z i‖ ^ 2)
      (isotropicComplexGaussian ι v) :=
    PaperLib.ProbabilityTheory.integrable_sum_norm_sq_isotropicComplexGaussian v
  exact hX.integrable_fun_comp hint

/-- Expected squared Euclidean norm of an isotropic complex Gaussian random vector. -/
theorem HasLaw.integral_sum_norm_sq_isotropicComplexGaussian
    (hX : HasLaw X (isotropicComplexGaussian ι v) P) (hv : 0 ≤ v) :
    ∫ ω, ∑ i : ι, ‖X ω i‖ ^ 2 ∂P = Fintype.card ι * v := by
  have hint : Integrable (fun z : ι → ℂ ↦ ∑ i : ι, ‖z i‖ ^ 2)
      (isotropicComplexGaussian ι v) :=
    PaperLib.ProbabilityTheory.integrable_sum_norm_sq_isotropicComplexGaussian v
  have h := hX.integral_comp hint.aestronglyMeasurable
  simpa [Function.comp_def,
    PaperLib.ProbabilityTheory.integral_sum_norm_sq_isotropicComplexGaussian hv] using h

/-- Integrability of the fourth Euclidean norm `(∑ i : ι, ‖X ω i‖ ^ 2) ^ 2` for an isotropic
complex Gaussian random vector. -/
theorem HasLaw.integrable_sum_norm_sq_sq_isotropicComplexGaussian
    (hX : HasLaw X (isotropicComplexGaussian ι v) P) :
    Integrable (fun ω ↦ (∑ i : ι, ‖X ω i‖ ^ 2) ^ 2) P := by
  have hint : Integrable (fun z : ι → ℂ ↦ (∑ i : ι, ‖z i‖ ^ 2) ^ 2)
      (isotropicComplexGaussian ι v) :=
    PaperLib.ProbabilityTheory.integrable_sum_norm_sq_sq_isotropicComplexGaussian v
  exact hX.integrable_fun_comp hint

/-- Expected fourth Euclidean norm `(∑ i : ι, ‖X ω i‖ ^ 2) ^ 2` of an isotropic complex Gaussian
random vector. -/
theorem HasLaw.integral_sum_norm_sq_sq_isotropicComplexGaussian
    (hX : HasLaw X (isotropicComplexGaussian ι v) P) (hv : 0 ≤ v) :
    ∫ ω, (∑ i : ι, ‖X ω i‖ ^ 2) ^ 2 ∂P = Fintype.card ι * (Fintype.card ι + 1) * v ^ 2 := by
  have hint : Integrable (fun z : ι → ℂ ↦ (∑ i : ι, ‖z i‖ ^ 2) ^ 2)
      (isotropicComplexGaussian ι v) :=
    PaperLib.ProbabilityTheory.integrable_sum_norm_sq_sq_isotropicComplexGaussian v
  have h := hX.integral_comp hint.aestronglyMeasurable
  simpa [Function.comp_def,
    PaperLib.ProbabilityTheory.integral_sum_norm_sq_sq_isotropicComplexGaussian hv] using h

end HasLawTransfer

/-! ### 3. Independent Hermitian inner products and bilinear matrix forms -/

section InnerAndBilinearMoments

private theorem complex_norm_sq_eq_mul_conj (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]

/-- The Hermitian inner product `∑ i : ι, star (X ω i) * Y ω i` of two independent isotropic
proper complex Gaussian vectors has mean zero. -/
theorem integral_inner_of_indepFun_isotropicComplexGaussian
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {X Y : Ω → ι → ℂ} {vx vy : ℝ}
    (hX : HasLaw X (isotropicComplexGaussian ι vx) P)
    (hY : HasLaw Y (isotropicComplexGaussian ι vy) P)
    (hXY : IndepFun X Y P) :
    ∫ ω, ∑ i : ι, star (X ω i) * Y ω i ∂P = 0 := by
  have hXint0 (i : ι) : Integrable (fun ω ↦ X ω i) P :=
    hX.integrable_fun_comp
      ((memLp_apply_properComplexGaussianMeasure 0 ((vx : ℂ) • 1) i 1 (by simp)).integrable
        le_rfl)
  have hXint (i : ι) : Integrable (fun ω ↦ star (X ω i)) P :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (hXint0 i)
  have hYint (i : ι) : Integrable (fun ω ↦ Y ω i) P :=
    hY.integrable_fun_comp
      ((memLp_apply_properComplexGaussianMeasure 0 ((vy : ℂ) • 1) i 1 (by simp)).integrable
        le_rfl)
  have hind (i : ι) : IndepFun (fun ω ↦ star (X ω i)) (fun ω ↦ Y ω i) P :=
    hXY.comp (by fun_prop : Continuous fun z : ι → ℂ ↦ star (z i)).measurable
      (measurable_pi_apply i)
  have hterm (i : ι) : Integrable (fun ω ↦ star (X ω i) * Y ω i) P :=
    (hind i).integrable_mul (hXint i) (hYint i)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hterm i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [(hind i).integral_fun_mul_eq_mul_integral (hXint i).aestronglyMeasurable
    (hYint i).aestronglyMeasurable]
  have hmeanY : ∫ ω, Y ω i ∂P = 0 := by
    have h := hY.integral_comp
      (f := fun z : ι → ℂ ↦ z i) (measurable_pi_apply i).aestronglyMeasurable
    simpa [Function.comp_def, integral_eval_isotropicComplexGaussian] using h
  simp [hmeanY]

private theorem inner_norm_sq_eq_sum {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    ((‖∑ i : ι, star (x i) * y i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : ι, ∑ j : ι, (star (x i) * x j) * (y i * star (y j)) := by
  rw [complex_norm_sq_eq_mul_conj, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [star_mul, star_star]
  ring

/-- The squared modulus `‖∑ i : ι, star (X ω i) * Y ω i‖ ^ 2` of the Hermitian inner product of two
independent isotropic proper complex Gaussian vectors is integrable. -/
theorem integrable_norm_sq_inner_of_indepFun_isotropicComplexGaussian
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {X Y : Ω → ι → ℂ} {vx vy : ℝ}
    (hX : HasLaw X (isotropicComplexGaussian ι vx) P)
    (hY : HasLaw Y (isotropicComplexGaussian ι vy) P)
    (hXY : IndepFun X Y P) :
    Integrable (fun ω ↦ ‖∑ i : ι, star (X ω i) * Y ω i‖ ^ 2) P := by
  have hterm (i j : ι) :
      Integrable (fun ω ↦ (star (X ω i) * X ω j) * (Y ω i * star (Y ω j))) P := by
    have h1 : Integrable (fun ω ↦ star (X ω i) * X ω j) P := by
      have h := hX.integrable_fun_comp
        (integrable_mul_conj_eval_isotropicComplexGaussian (ι := ι) vx j i)
      simpa [mul_comm] using h
    have h2 : Integrable (fun ω ↦ Y ω i * star (Y ω j)) P :=
      hY.integrable_fun_comp (integrable_mul_conj_eval_isotropicComplexGaussian (ι := ι) vy i j)
    have hind : IndepFun (fun ω ↦ star (X ω i) * X ω j) (fun ω ↦ Y ω i * star (Y ω j)) P :=
      hXY.comp
        (by fun_prop : Continuous fun z : ι → ℂ ↦ star (z i) * z j).measurable
        (by fun_prop : Continuous fun z : ι → ℂ ↦ z i * star (z j)).measurable
    exact hind.integrable_mul h1 h2
  have hsum : Integrable
      (fun ω ↦ ((‖∑ i : ι, star (X ω i) * Y ω i‖ ^ 2 : ℝ) : ℂ)) P := by
    simp_rw [inner_norm_sq_eq_sum]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm i j
  simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hsum.re

/-- For `0 ≤ vx` and `0 ≤ vy`, the expected squared modulus of the Hermitian inner product of two
independent isotropic proper complex Gaussian vectors `X ~ CN(0, vx I)` and `Y ~ CN(0, vy I)` is
`Fintype.card ι * vx * vy`. -/
theorem integral_norm_sq_inner_of_indepFun_isotropicComplexGaussian
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {X Y : Ω → ι → ℂ} {vx vy : ℝ}
    (hX : HasLaw X (isotropicComplexGaussian ι vx) P)
    (hY : HasLaw Y (isotropicComplexGaussian ι vy) P)
    (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (hXY : IndepFun X Y P) :
    ∫ ω, ‖∑ i : ι, star (X ω i) * Y ω i‖ ^ 2 ∂P = Fintype.card ι * vx * vy := by
  have h1 (i j : ι) : Integrable (fun ω ↦ star (X ω i) * X ω j) P := by
    have h := hX.integrable_fun_comp
      (integrable_mul_conj_eval_isotropicComplexGaussian (ι := ι) vx j i)
    simpa [mul_comm] using h
  have h2 (i j : ι) : Integrable (fun ω ↦ Y ω i * star (Y ω j)) P :=
    hY.integrable_fun_comp (integrable_mul_conj_eval_isotropicComplexGaussian (ι := ι) vy i j)
  have hind (i j : ι) :
      IndepFun (fun ω ↦ star (X ω i) * X ω j) (fun ω ↦ Y ω i * star (Y ω j)) P :=
    hXY.comp
      (by fun_prop : Continuous fun z : ι → ℂ ↦ star (z i) * z j).measurable
      (by fun_prop : Continuous fun z : ι → ℂ ↦ z i * star (z j)).measurable
  have hterm (i j : ι) :
      Integrable (fun ω ↦ (star (X ω i) * X ω j) * (Y ω i * star (Y ω j))) P :=
    (hind i j).integrable_mul (h1 i j) (h2 i j)
  have hint_norm := integrable_norm_sq_inner_of_indepFun_isotropicComplexGaussian hX hY hXY
  have hcast :
      ((∫ ω, ‖∑ i : ι, star (X ω i) * Y ω i‖ ^ 2 ∂P : ℝ) : ℂ) =
        ∫ ω, ((‖∑ i : ι, star (X ω i) * Y ω i‖ ^ 2 : ℝ) : ℂ) ∂P := by
    simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hint_norm).symm
  have hcomplex :
      ((∫ ω, ‖∑ i : ι, star (X ω i) * Y ω i‖ ^ 2 ∂P : ℝ) : ℂ) =
        ((Fintype.card ι * vx * vy : ℝ) : ℂ) := by
    rw [hcast]
    simp_rw [inner_norm_sq_eq_sum]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm i j]
    have hterm_int (i j : ι) :
        ∫ ω, (star (X ω i) * X ω j) * (Y ω i * star (Y ω j)) ∂P =
          if i = j then ((vx * vy : ℝ) : ℂ) else 0 := by
      rw [(hind i j).integral_fun_mul_eq_mul_integral (h1 i j).aestronglyMeasurable
        (h2 i j).aestronglyMeasurable]
      have hEX : ∫ ω, star (X ω i) * X ω j ∂P = if j = i then (vx : ℂ) else 0 := by
        have h := hX.integral_comp
          (by fun_prop : Continuous fun z : ι → ℂ ↦ z j * star (z i)).aestronglyMeasurable
        simp only [Function.comp_def] at h
        simp_rw [mul_comm (star (X _ i)) (X _ j)]
        rw [h]
        exact integral_mul_conj_eval_isotropicComplexGaussian hvx j i
      have hEY : ∫ ω, Y ω i * star (Y ω j) ∂P = if i = j then (vy : ℂ) else 0 := by
        have h := hY.integral_comp
          (by fun_prop : Continuous fun z : ι → ℂ ↦ z i * star (z j)).aestronglyMeasurable
        simp only [Function.comp_def] at h
        rw [h]
        exact integral_mul_conj_eval_isotropicComplexGaussian hvy i j
      rw [hEX, hEY]
      by_cases hij : i = j
      · subst hij
        simp [Complex.ofReal_mul]
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hterm _ j, hterm_int]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    push_cast
    ring
  exact Complex.ofReal_inj.mp hcomplex

private theorem bilinear_norm_sq_eq_sum {κ ι : Type*} [Fintype κ] [Fintype ι]
    (x : κ → ℂ) (y : ι → ℂ) (f : κ × ι → ℂ) :
    ((‖∑ a : κ, ∑ b : ι, star (x a) * f (a, b) * y b‖ ^ 2 : ℝ) : ℂ) =
      ∑ a : κ, ∑ b : ι, ∑ a' : κ, ∑ b' : ι,
        ((star (x a) * x a') * (y b * star (y b'))) * (f (a, b) * star (f (a', b'))) := by
  rw [complex_norm_sq_eq_mul_conj]
  simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum, star_mul, star_star]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
  ring

/-- The squared modulus `‖∑ a : κ, ∑ b : ι, star (X ω a) * F ω (a, b) * Y ω b‖ ^ 2` of a
bilinear form in mutually independent isotropic proper complex Gaussian vectors `X`, `Y`, and matrix
`F` is integrable. -/
theorem integrable_norm_sq_bilinear_of_indepFun_isotropicComplexGaussian
    {Ω κ ι : Type*} [MeasurableSpace Ω] [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    {P : Measure Ω} {X : Ω → κ → ℂ} {Y : Ω → ι → ℂ} {F : Ω → κ × ι → ℂ}
    {vx vy vf : ℝ}
    (hX : HasLaw X (isotropicComplexGaussian κ vx) P)
    (hY : HasLaw Y (isotropicComplexGaussian ι vy) P)
    (hF : HasLaw F (isotropicComplexGaussian (κ × ι) vf) P)
    (hXY : IndepFun X Y P) (hXYF : IndepFun (fun ω ↦ (X ω, Y ω)) F P) :
    Integrable (fun ω ↦ ‖∑ a : κ, ∑ b : ι, star (X ω a) * F ω (a, b) * Y ω b‖ ^ 2) P := by
  have hterm (a a' : κ) (b b' : ι) : Integrable
      (fun ω ↦ ((star (X ω a) * X ω a') * (Y ω b * star (Y ω b'))) *
        (F ω (a, b) * star (F ω (a', b')))) P := by
    have hX1 : Integrable (fun ω ↦ star (X ω a) * X ω a') P := by
      have h := hX.integrable_fun_comp
        (integrable_mul_conj_eval_isotropicComplexGaussian (ι := κ) vx a' a)
      simpa [mul_comm] using h
    have hY1 : Integrable (fun ω ↦ Y ω b * star (Y ω b')) P :=
      hY.integrable_fun_comp (integrable_mul_conj_eval_isotropicComplexGaussian (ι := ι) vy b b')
    have hindXY : IndepFun (fun ω ↦ star (X ω a) * X ω a') (fun ω ↦ Y ω b * star (Y ω b')) P :=
      hXY.comp
        (by fun_prop : Continuous fun z : κ → ℂ ↦ star (z a) * z a').measurable
        (by fun_prop : Continuous fun z : ι → ℂ ↦ z b * star (z b')).measurable
    have hU : Integrable (fun ω ↦ (star (X ω a) * X ω a') * (Y ω b * star (Y ω b'))) P :=
      hindXY.integrable_mul hX1 hY1
    have hV : Integrable (fun ω ↦ F ω (a, b) * star (F ω (a', b'))) P :=
      hF.integrable_fun_comp
        (integrable_mul_conj_eval_isotropicComplexGaussian (ι := κ × ι) vf (a, b) (a', b'))
    have hφ : Measurable
        (fun p : (κ → ℂ) × (ι → ℂ) ↦ (star (p.1 a) * p.1 a') * (p.2 b * star (p.2 b'))) :=
      (by fun_prop : Continuous
        fun p : (κ → ℂ) × (ι → ℂ) ↦ (star (p.1 a) * p.1 a') * (p.2 b * star (p.2 b'))).measurable
    have hψ : Measurable (fun f : κ × ι → ℂ ↦ f (a, b) * star (f (a', b'))) :=
      (by fun_prop : Continuous fun f : κ × ι → ℂ ↦ f (a, b) * star (f (a', b'))).measurable
    exact (hXYF.comp hφ hψ).integrable_mul hU hV
  have hsum : Integrable
      (fun ω ↦ ((‖∑ a : κ, ∑ b : ι, star (X ω a) * F ω (a, b) * Y ω b‖ ^ 2 : ℝ) : ℂ)) P := by
    simp_rw [bilinear_norm_sq_eq_sum]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦
        integrable_finsetSum Finset.univ fun a' _ ↦
          integrable_finsetSum Finset.univ fun b' _ ↦ hterm a a' b b'
  simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hsum.re

/-- For `0 ≤ vx, vy, vf`, the expected squared modulus of the complex bilinear form
`∑ a : κ, ∑ b : ι, star (X ω a) * F ω (a, b) * Y ω b` in mutually independent isotropic proper
complex Gaussian vectors `X ~ CN(0, vx I)`, `Y ~ CN(0, vy I)`, and matrix `F ~ CN(0, vf I)` is
`Fintype.card κ * Fintype.card ι * vf * vx * vy`. -/
theorem integral_norm_sq_bilinear_of_indepFun_isotropicComplexGaussian
    {Ω κ ι : Type*} [MeasurableSpace Ω] [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    {P : Measure Ω} {X : Ω → κ → ℂ} {Y : Ω → ι → ℂ} {F : Ω → κ × ι → ℂ}
    {vx vy vf : ℝ}
    (hX : HasLaw X (isotropicComplexGaussian κ vx) P)
    (hY : HasLaw Y (isotropicComplexGaussian ι vy) P)
    (hF : HasLaw F (isotropicComplexGaussian (κ × ι) vf) P)
    (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) (hvf : 0 ≤ vf)
    (hXY : IndepFun X Y P) (hXYF : IndepFun (fun ω ↦ (X ω, Y ω)) F P) :
    ∫ ω, ‖∑ a : κ, ∑ b : ι, star (X ω a) * F ω (a, b) * Y ω b‖ ^ 2 ∂P =
      Fintype.card κ * Fintype.card ι * vf * vx * vy := by
  let U : κ → κ → ι → ι → Ω → ℂ := fun a a' b b' ω ↦
    (star (X ω a) * X ω a') * (Y ω b * star (Y ω b'))
  let V : κ → κ → ι → ι → Ω → ℂ := fun a a' b b' ω ↦
    F ω (a, b) * star (F ω (a', b'))
  have hX1 (a a' : κ) : Integrable (fun ω ↦ star (X ω a) * X ω a') P := by
    have h := hX.integrable_fun_comp
      (integrable_mul_conj_eval_isotropicComplexGaussian (ι := κ) vx a' a)
    simpa [mul_comm] using h
  have hY1 (b b' : ι) : Integrable (fun ω ↦ Y ω b * star (Y ω b')) P :=
    hY.integrable_fun_comp (integrable_mul_conj_eval_isotropicComplexGaussian (ι := ι) vy b b')
  have hindXY (a a' : κ) (b b' : ι) :
      IndepFun (fun ω ↦ star (X ω a) * X ω a') (fun ω ↦ Y ω b * star (Y ω b')) P :=
    hXY.comp
      (by fun_prop : Continuous fun z : κ → ℂ ↦ star (z a) * z a').measurable
      (by fun_prop : Continuous fun z : ι → ℂ ↦ z b * star (z b')).measurable
  have hU (a a' : κ) (b b' : ι) : Integrable (U a a' b b') P :=
    (hindXY a a' b b').integrable_mul (hX1 a a') (hY1 b b')
  have hV (a a' : κ) (b b' : ι) : Integrable (V a a' b b') P :=
    hF.integrable_fun_comp
      (integrable_mul_conj_eval_isotropicComplexGaussian (ι := κ × ι) vf (a, b) (a', b'))
  have hindUV (a a' : κ) (b b' : ι) : IndepFun (U a a' b b') (V a a' b b') P :=
    hXYF.comp
      (by fun_prop : Continuous
        fun p : (κ → ℂ) × (ι → ℂ) ↦ (star (p.1 a) * p.1 a') * (p.2 b * star (p.2 b'))).measurable
      (by fun_prop : Continuous fun f : κ × ι → ℂ ↦ f (a, b) * star (f (a', b'))).measurable
  have hUV (a a' : κ) (b b' : ι) : Integrable (fun ω ↦ U a a' b b' ω * V a a' b b' ω) P :=
    (hindUV a a' b b').integrable_mul (hU a a' b b') (hV a a' b b')
  have hterm (a a' : κ) (b b' : ι) :
      ∫ ω, U a a' b b' ω * V a a' b b' ω ∂P =
        if a' = a ∧ b' = b then ((vf * vx * vy : ℝ) : ℂ) else 0 := by
    rw [(hindUV a a' b b').integral_fun_mul_eq_mul_integral
      (hU a a' b b').aestronglyMeasurable (hV a a' b b').aestronglyMeasurable]
    have hEU : ∫ ω, U a a' b b' ω ∂P =
        (if a' = a then (vx : ℂ) else 0) * (if b = b' then (vy : ℂ) else 0) := by
      rw [(hindXY a a' b b').integral_fun_mul_eq_mul_integral
        (hX1 a a').aestronglyMeasurable (hY1 b b').aestronglyMeasurable]
      have hEX : ∫ ω, star (X ω a) * X ω a' ∂P = if a' = a then (vx : ℂ) else 0 := by
        have h := hX.integral_comp
          (by fun_prop : Continuous fun z : κ → ℂ ↦ z a' * star (z a)).aestronglyMeasurable
        simp only [Function.comp_def] at h
        simp_rw [mul_comm (star (X _ a)) (X _ a')]
        rw [h]
        exact integral_mul_conj_eval_isotropicComplexGaussian hvx a' a
      have hEY : ∫ ω, Y ω b * star (Y ω b') ∂P = if b = b' then (vy : ℂ) else 0 := by
        have h := hY.integral_comp
          (by fun_prop : Continuous fun z : ι → ℂ ↦ z b * star (z b')).aestronglyMeasurable
        simp only [Function.comp_def] at h
        rw [h]
        exact integral_mul_conj_eval_isotropicComplexGaussian hvy b b'
      rw [hEX, hEY]
    have hEV : ∫ ω, V a a' b b' ω ∂P = if (a, b) = (a', b') then (vf : ℂ) else 0 := by
      have h := hF.integral_comp
        (by fun_prop : Continuous
          fun f : κ × ι → ℂ ↦ f (a, b) * star (f (a', b'))).aestronglyMeasurable
      simp only [Function.comp_def] at h
      change ∫ ω, F ω (a, b) * star (F ω (a', b')) ∂P = _
      rw [h]
      exact integral_mul_conj_eval_isotropicComplexGaussian hvf (a, b) (a', b')
    rw [hEU, hEV]
    by_cases ha : a' = a
    · subst ha
      by_cases hb : b' = b
      · subst hb
        simp only [ite_true, and_self, Complex.ofReal_mul]
        ring
      · have hb' : b ≠ b' := Ne.symm hb
        simp [hb, hb']
    · have ha' : a ≠ a' := Ne.symm ha
      simp [ha, ha']
  have hint_bilin :=
    integrable_norm_sq_bilinear_of_indepFun_isotropicComplexGaussian hX hY hF hXY hXYF
  have hcast :
      ((∫ ω, ‖∑ a : κ, ∑ b : ι, star (X ω a) * F ω (a, b) * Y ω b‖ ^ 2 ∂P : ℝ) : ℂ) =
        ∫ ω, ((‖∑ a : κ, ∑ b : ι, star (X ω a) * F ω (a, b) * Y ω b‖ ^ 2 : ℝ) : ℂ) ∂P := by
    simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hint_bilin).symm
  have hcomplex :
      ((∫ ω, ‖∑ a : κ, ∑ b : ι, star (X ω a) * F ω (a, b) * Y ω b‖ ^ 2 ∂P : ℝ) : ℂ) =
        ((Fintype.card κ * Fintype.card ι * vf * vx * vy : ℝ) : ℂ) := by
    rw [hcast]
    simp_rw [bilinear_norm_sq_eq_sum]
    change ∫ ω, ∑ a : κ, ∑ b : ι, ∑ a' : κ, ∑ b' : ι,
        U a a' b b' ω * V a a' b b' ω ∂P = _
    rw [integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦
        integrable_finsetSum Finset.univ fun a' _ ↦
          integrable_finsetSum Finset.univ fun b' _ ↦ hUV a a' b b']
    simp_rw [integral_finsetSum Finset.univ fun b _ ↦
      integrable_finsetSum Finset.univ fun a' _ ↦
        integrable_finsetSum Finset.univ fun b' _ ↦ hUV _ a' b b',
      integral_finsetSum Finset.univ fun a' _ ↦
        integrable_finsetSum Finset.univ fun b' _ ↦ hUV _ a' _ b',
      integral_finsetSum Finset.univ fun b' _ ↦ hUV _ _ _ b',
      hterm]
    simp only [ite_and]
    have hsum_inner (a : κ) (b : ι) :
        (∑ a' : κ, ∑ b' : ι, if a' = a then if b' = b then ((vf * vx * vy : ℝ) : ℂ) else 0
          else 0) = ((vf * vx * vy : ℝ) : ℂ) := by
      simp
    simp_rw [hsum_inner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    ring
  exact Complex.ofReal_inj.mp hcomplex

end InnerAndBilinearMoments

/-! ### 4. Block-diagonal proper complex Gaussians and MMSE decomposition -/

section BlockProperComplexGaussian

private theorem posSemidef_fromBlocks_diag
    {ι κ : Type*} [Finite ι] [Finite κ]
    {C₁ : Matrix ι ι ℂ} {C₂ : Matrix κ κ ℂ}
    (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef) :
    (Matrix.fromBlocks C₁ (0 : Matrix ι κ ℂ) 0 C₂).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    cases i <;> cases j <;> simp [hC₁.isHermitian.apply, hC₂.isHermitian.apply]
  · have hquad : star x ⬝ᵥ (Matrix.fromBlocks C₁ (0 : Matrix ι κ ℂ) 0 C₂ *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (C₁ *ᵥ (x ∘ Sum.inl)) +
          star (x ∘ Sum.inr) ⬝ᵥ (C₂ *ᵥ (x ∘ Sum.inr)) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Function.comp_apply,
        Pi.star_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add]
    rw [hquad]
    exact add_nonneg (hC₁.dotProduct_mulVec_nonneg _) (hC₂.dotProduct_mulVec_nonneg _)

private theorem indepFun_sumElim_properComplexGaussianMeasure
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {C₁ : Matrix ι ι ℂ} {C₂ : Matrix κ κ ℂ}
    (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef) :
    IndepFun (fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inl) (fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inr)
      (properComplexGaussianMeasure (0 : ι ⊕ κ → ℂ)
        (Matrix.fromBlocks C₁ (0 : Matrix ι κ ℂ) 0 C₂)) := by
  let C : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks C₁ (0 : Matrix ι κ ℂ) 0 C₂
  have hC : C.PosSemidef := posSemidef_fromBlocks_diag hC₁ hC₂
  have hS : (complexGaussianRealCovariance C).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff C).2 hC
  let μ := properComplexGaussianMeasure (0 : ι ⊕ κ → ℂ) C
  have hν : HasLaw (TauCeti.complexToRealEuclidean (ι ⊕ κ))
      (multivariateGaussian (TauCeti.complexToRealEuclidean (ι ⊕ κ) 0)
        (complexGaussianRealCovariance C)) μ :=
    ⟨(TauCeti.complexToRealEuclidean (ι ⊕ κ)).continuous.measurable.aemeasurable,
      map_complexToRealEuclidean_properComplexGaussianMeasure 0 C⟩
  let inlReal : ι ⊕ ι → (ι ⊕ κ) ⊕ (ι ⊕ κ) := Sum.map Sum.inl Sum.inl
  let inrReal : κ ⊕ κ → (ι ⊕ κ) ⊕ (ι ⊕ κ) := Sum.map Sum.inr Sum.inr
  let A : Matrix (ι ⊕ ι) ((ι ⊕ κ) ⊕ (ι ⊕ κ)) ℝ :=
    Matrix.of fun a b ↦ if b = inlReal a then 1 else 0
  let B : Matrix (κ ⊕ κ) ((ι ⊕ κ) ⊕ (ι ⊕ κ)) ℝ :=
    Matrix.of fun a b ↦ if b = inrReal a then 1 else 0
  have hAB : A * complexGaussianRealCovariance C * Bᵀ = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, A, B,
      Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.mem_univ, ite_true,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    cases a <;> cases b <;> simp [inlReal, inrReal, C]
  have hindReal := (indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS hν A B).2 hAB
  have hindComplex := hindReal.comp
    (TauCeti.complexToRealEuclidean ι).symm.continuous.measurable
    (TauCeti.complexToRealEuclidean κ).symm.continuous.measurable
  have hleft :
      (TauCeti.complexToRealEuclidean ι).symm ∘
          (fun z ↦ A.toEuclideanLin (TauCeti.complexToRealEuclidean (ι ⊕ κ) z)) =
        fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inl := by
    funext z i
    simp only [Function.comp_apply, TauCeti.complexToRealEuclidean_symm_apply]
    have h1 : A.toEuclideanLin (TauCeti.complexToRealEuclidean (ι ⊕ κ) z) (Sum.inl i) =
        (z (Sum.inl i)).re := by
      change (A *ᵥ (TauCeti.complexToRealEuclidean (ι ⊕ κ) z).ofLp) (Sum.inl i) = _
      simp [Matrix.mulVec, dotProduct, A, inlReal]
    have h2 : A.toEuclideanLin (TauCeti.complexToRealEuclidean (ι ⊕ κ) z) (Sum.inr i) =
        (z (Sum.inl i)).im := by
      change (A *ᵥ (TauCeti.complexToRealEuclidean (ι ⊕ κ) z).ofLp) (Sum.inr i) = _
      simp [Matrix.mulVec, dotProduct, A, inlReal]
    rw [h1, h2, Complex.re_add_im]
  have hright :
      (TauCeti.complexToRealEuclidean κ).symm ∘
          (fun z ↦ B.toEuclideanLin (TauCeti.complexToRealEuclidean (ι ⊕ κ) z)) =
        fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inr := by
    funext z j
    simp only [Function.comp_apply, TauCeti.complexToRealEuclidean_symm_apply]
    have h1 : B.toEuclideanLin (TauCeti.complexToRealEuclidean (ι ⊕ κ) z) (Sum.inl j) =
        (z (Sum.inr j)).re := by
      change (B *ᵥ (TauCeti.complexToRealEuclidean (ι ⊕ κ) z).ofLp) (Sum.inl j) = _
      simp [Matrix.mulVec, dotProduct, B, inrReal]
    have h2 : B.toEuclideanLin (TauCeti.complexToRealEuclidean (ι ⊕ κ) z) (Sum.inr j) =
        (z (Sum.inr j)).im := by
      change (B *ᵥ (TauCeti.complexToRealEuclidean (ι ⊕ κ) z).ofLp) (Sum.inr j) = _
      simp [Matrix.mulVec, dotProduct, B, inrReal]
    rw [h1, h2, Complex.re_add_im]
  rwa [hleft, hright] at hindComplex

private theorem hasLaw_sumElim_properComplexGaussianMeasure
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {P : Measure Ω} {X : Ω → ι → ℂ} {Y : Ω → κ → ℂ}
    {C₁ : Matrix ι ι ℂ} {C₂ : Matrix κ κ ℂ}
    (hX : HasLaw X (properComplexGaussianMeasure 0 C₁) P) (hC₁ : C₁.PosSemidef)
    (hY : HasLaw Y (properComplexGaussianMeasure 0 C₂) P) (hC₂ : C₂.PosSemidef)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ Sum.elim (X ω) (Y ω))
      (properComplexGaussianMeasure 0 (Matrix.fromBlocks C₁ (0 : Matrix ι κ ℂ) 0 C₂)) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let C : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks C₁ (0 : Matrix ι κ ℂ) 0 C₂
  have hC : C.PosSemidef := posSemidef_fromBlocks_diag hC₁ hC₂
  let μ := properComplexGaussianMeasure (0 : ι ⊕ κ → ℂ) C
  let proj : (ι ⊕ κ → ℂ) → (ι → ℂ) × (κ → ℂ) := fun z ↦ (z ∘ Sum.inl, z ∘ Sum.inr)
  let elim : (ι → ℂ) × (κ → ℂ) → (ι ⊕ κ → ℂ) := fun p ↦ Sum.elim p.1 p.2
  have helim_meas : Measurable elim := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    cases k with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  have hproj_meas : Measurable proj :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inl i)).prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Sum.inr j))
  have hae : AEMeasurable (fun ω ↦ Sum.elim (X ω) (Y ω)) P :=
    helim_meas.comp_aemeasurable (hX.aemeasurable.prodMk hY.aemeasurable)
  refine ⟨hae, ?_⟩
  have hμ1 : μ.map (fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inl) = properComplexGaussianMeasure 0 C₁ := by
    have h := map_comp_properComplexGaussianMeasure (0 : ι ⊕ κ → ℂ) hC Sum.inl
    have hsub : C.submatrix Sum.inl Sum.inl = C₁ := by
      ext i j
      simp [C]
    simpa [μ, hsub] using h
  have hμ2 : μ.map (fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inr) = properComplexGaussianMeasure 0 C₂ := by
    have h := map_comp_properComplexGaussianMeasure (0 : ι ⊕ κ → ℂ) hC Sum.inr
    have hsub : C.submatrix Sum.inr Sum.inr = C₂ := by
      ext i j
      simp [C]
    simpa [μ, hsub] using h
  have hμprod : μ.map proj =
      (properComplexGaussianMeasure 0 C₁).prod (properComplexGaussianMeasure 0 C₂) := by
    have hμind : IndepFun (fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inl)
        (fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inr) μ :=
      indepFun_sumElim_properComplexGaussianMeasure hC₁ hC₂
    have hmp := hμind.map_prod_eq_prod_map_map
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inl i)).aemeasurable
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Sum.inr j)).aemeasurable
    change μ.map proj = (μ.map (fun z ↦ z ∘ Sum.inl)).prod (μ.map (fun z ↦ z ∘ Sum.inr)) at hmp
    rw [hmp, hμ1, hμ2]
  have hPprod : P.map (fun ω ↦ (X ω, Y ω)) = μ.map proj := by
    rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hX.map_eq, hY.map_eq,
      hμprod]
  have hmap_elim : (P.map (fun ω ↦ (X ω, Y ω))).map elim = P.map (fun ω ↦ Sum.elim (X ω) (Y ω)) :=
    (helim_meas.aemeasurable.map_map_of_aemeasurable (hX.aemeasurable.prodMk hY.aemeasurable))
  have hμ_elim : (μ.map proj).map elim = μ := by
    rw [Measure.map_map helim_meas hproj_meas]
    have hid : elim ∘ proj = id := by
      funext z k
      cases k <;> rfl
    rw [hid, Measure.map_id]
  rw [← hmap_elim, hPprod, hμ_elim]

end BlockProperComplexGaussian

section MMSEDecomposition

/-- The posterior error variance `c * β ^ 2 / (c * β + 1)` in complex linear-Gaussian MMSE
estimation for signal variance `β` and effective signal-to-noise ratio `c`. -/
def mmseVariance (c β : ℝ) : ℝ :=
  c * β ^ 2 / (c * β + 1)

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.mmseVariance`. -/
theorem mmseVariance_def (c β : ℝ) :
    mmseVariance c β = c * β ^ 2 / (c * β + 1) := by
  rfl

/-- The linear MMSE estimator of `G ~ CN(0, β I)` given the noisy observation
`Real.sqrt c • G + W` with `W ~ CN(0, I)` independent of `G`. -/
def mmseEstimate {Ω ι : Type*} (c β : ℝ) (G W : Ω → ι → ℂ) (ω : Ω) : ι → ℂ :=
  ((Real.sqrt c * β / (c * β + 1) : ℝ) : ℂ) • ((Real.sqrt c : ℂ) • G ω + W ω)

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.mmseEstimate`. -/
theorem mmseEstimate_def {Ω ι : Type*} (c β : ℝ) (G W : Ω → ι → ℂ) (ω : Ω) :
    mmseEstimate c β G W ω =
      ((Real.sqrt c * β / (c * β + 1) : ℝ) : ℂ) • ((Real.sqrt c : ℂ) • G ω + W ω) := by
  rfl

/-- For `0 ≤ c` and `0 ≤ β`, `mmseVariance c β` is nonnegative. -/
theorem mmseVariance_nonneg {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) :
    0 ≤ mmseVariance c β := by
  rw [mmseVariance_def]
  positivity

/-- For `0 ≤ c` and `0 ≤ β`, `mmseVariance c β ≤ β`. -/
theorem mmseVariance_le {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) :
    mmseVariance c β ≤ β := by
  rw [mmseVariance_def, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hc hβ]

/-- For `0 ≤ c` and `0 ≤ β`, the residual MMSE variance `β - mmseVariance c β` equals
`β / (c * β + 1)`. -/
theorem sub_mmseVariance_eq {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) :
    β - mmseVariance c β = β / (c * β + 1) := by
  have hden : c * β + 1 ≠ 0 := by positivity
  rw [mmseVariance_def]
  field_simp [hden]
  ring

private def twoBlockRow {ι : Type*} [DecidableEq ι] (a₁ a₂ : ℂ) : Matrix ι (ι ⊕ ι) ℂ :=
  Matrix.of fun i ↦
    Sum.elim (fun k ↦ if i = k then a₁ else 0) (fun k ↦ if i = k then a₂ else 0)

private theorem twoBlockRow_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a₁ a₂ : ℂ) (x y : ι → ℂ) :
    twoBlockRow a₁ a₂ *ᵥ Sum.elim x y = a₁ • x + a₂ • y := by
  ext i
  simp [twoBlockRow, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private theorem twoBlockRow_mul_diag_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a₁ a₂ v₁ v₂ : ℂ) :
    twoBlockRow a₁ a₂ * Matrix.fromBlocks (v₁ • (1 : Matrix ι ι ℂ)) 0 0
        (v₂ • (1 : Matrix ι ι ℂ)) * (twoBlockRow a₁ a₂)ᴴ =
      (a₁ * v₁ * star a₁ + a₂ * v₂ * star a₂) • (1 : Matrix ι ι ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [twoBlockRow, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, mul_assoc]
  · have hji : j ≠ i := Ne.symm hij
    simp [twoBlockRow, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hij, hji]

private theorem fromBlocks_smul_one_mulVec_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a₁ a₂ b₁ b₂ : ℂ) (x y : ι → ℂ) (i : ι) :
    (Matrix.fromBlocks (a₁ • (1 : Matrix ι ι ℂ)) (a₂ • (1 : Matrix ι ι ℂ))
        (b₁ • (1 : Matrix ι ι ℂ)) (b₂ • (1 : Matrix ι ι ℂ)) *ᵥ Sum.elim x y) (Sum.inl i) =
      a₁ * x i + a₂ * y i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

private theorem fromBlocks_smul_one_mulVec_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a₁ a₂ b₁ b₂ : ℂ) (x y : ι → ℂ) (i : ι) :
    (Matrix.fromBlocks (a₁ • (1 : Matrix ι ι ℂ)) (a₂ • (1 : Matrix ι ι ℂ))
        (b₁ • (1 : Matrix ι ι ℂ)) (b₂ • (1 : Matrix ι ι ℂ)) *ᵥ Sum.elim x y) (Sum.inr i) =
      b₁ * x i + b₂ * y i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

private theorem indepFun_comp_of_hasLaw {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} {μ : Measure α} [IsProbabilityMeasure μ] {U : Ω → α}
    {f₁ : α → β} {f₂ : α → γ}
    (hU : HasLaw U μ P) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hind : IndepFun f₁ f₂ μ) :
    IndepFun (f₁ ∘ U) (f₂ ∘ U) P := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  rw [indepFun_iff_map_prod_eq_prod_map_map
    (hf₁.comp_aemeasurable hU.aemeasurable) (hf₂.comp_aemeasurable hU.aemeasurable)]
  have hmapL :
      P.map (fun ω ↦ ((f₁ ∘ U) ω, (f₂ ∘ U) ω)) = (P.map U).map (fun z ↦ (f₁ z, f₂ z)) :=
    ((hf₁.prodMk hf₂).aemeasurable.map_map_of_aemeasurable hU.aemeasurable).symm
  rw [hmapL, ← hf₁.aemeasurable.map_map_of_aemeasurable hU.aemeasurable,
    ← hf₂.aemeasurable.map_map_of_aemeasurable hU.aemeasurable, hU.map_eq]
  exact hind.map_prod_eq_prod_map_map hf₁.aemeasurable hf₂.aemeasurable

private theorem fromBlocks_smul_one_mul_diag_mul_conjTranspose
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a₁ a₂ b₁ b₂ v₁ v₂ : ℂ) :
    Matrix.fromBlocks (a₁ • (1 : Matrix ι ι ℂ)) (a₂ • (1 : Matrix ι ι ℂ))
        (b₁ • (1 : Matrix ι ι ℂ)) (b₂ • (1 : Matrix ι ι ℂ)) *
      Matrix.fromBlocks (v₁ • (1 : Matrix ι ι ℂ)) 0 0
        (v₂ • (1 : Matrix ι ι ℂ)) *
      (Matrix.fromBlocks (a₁ • (1 : Matrix ι ι ℂ)) (a₂ • (1 : Matrix ι ι ℂ))
        (b₁ • (1 : Matrix ι ι ℂ)) (b₂ • (1 : Matrix ι ι ℂ)))ᴴ =
      Matrix.fromBlocks
        ((a₁ * v₁ * star a₁ + a₂ * v₂ * star a₂) • (1 : Matrix ι ι ℂ))
        ((a₁ * v₁ * star b₁ + a₂ * v₂ * star b₂) • (1 : Matrix ι ι ℂ))
        ((b₁ * v₁ * star a₁ + b₂ * v₂ * star a₂) • (1 : Matrix ι ι ℂ))
        ((b₁ * v₁ * star b₁ + b₂ * v₂ * star b₂) • (1 : Matrix ι ι ℂ)) := by
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_zero, add_zero,
    zero_add, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← add_smul]
  congr 2 <;> ring

private theorem mmseEstimate_eq_twoBlockRow {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (c β : ℝ) (G W : Ω → ι → ℂ) (ω : Ω) :
    mmseEstimate c β G W ω =
      twoBlockRow (((Real.sqrt c * Real.sqrt c * β / (c * β + 1) : ℝ) : ℂ))
        (((Real.sqrt c * β / (c * β + 1) : ℝ) : ℂ)) *ᵥ Sum.elim (G ω) (W ω) := by
  rw [twoBlockRow_mulVec]
  ext i
  simp only [mmseEstimate_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

private theorem sub_mmseEstimate_eq_twoBlockRow {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (G W : Ω → ι → ℂ) (ω : Ω) :
    G ω - mmseEstimate c β G W ω =
      twoBlockRow (((1 / (c * β + 1) : ℝ) : ℂ))
        (-((Real.sqrt c * β / (c * β + 1) : ℝ) : ℂ)) *ᵥ Sum.elim (G ω) (W ω) := by
  have hden : c * β + 1 ≠ 0 := by positivity
  rw [twoBlockRow_mulVec]
  ext i
  simp only [Pi.sub_apply, mmseEstimate_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hid : (1 : ℂ) - ((Real.sqrt c * β / (c * β + 1) : ℝ) : ℂ) * (Real.sqrt c : ℂ) =
      ((1 / (c * β + 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    congr 1
    field_simp [hden]
    rw [Real.sq_sqrt hc]
    ring
  calc
    G ω i - ((Real.sqrt c * β / (c * β + 1) : ℝ) : ℂ) * ((Real.sqrt c : ℂ) * G ω i + W ω i) =
        ((1 : ℂ) - ((Real.sqrt c * β / (c * β + 1) : ℝ) : ℂ) * (Real.sqrt c : ℂ)) * G ω i +
          (-((Real.sqrt c * β / (c * β + 1) : ℝ) : ℂ)) * W ω i := by
      ring
    _ = ((1 / (c * β + 1) : ℝ) : ℂ) * G ω i +
          (-((Real.sqrt c * β / (c * β + 1) : ℝ) : ℂ)) * W ω i := by
      rw [hid]

/-- The linear MMSE estimator `mmseEstimate c β G W` has law
`isotropicComplexGaussian ι (mmseVariance c β)`. -/
theorem hasLaw_mmseEstimate
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {G W : Ω → ι → ℂ} {c β : ℝ}
    (hG : HasLaw G (isotropicComplexGaussian ι β) P)
    (hW : HasLaw W (isotropicComplexGaussian ι 1) P)
    (hc : 0 ≤ c) (hβ : 0 ≤ β) (hGW : IndepFun G W P) :
    HasLaw (mmseEstimate c β G W) (isotropicComplexGaussian ι (mmseVariance c β)) P := by
  have hC₁ : ((β : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := posSemidef_smul_one_complex hβ
  have hC₂ : (((1 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef :=
    posSemidef_smul_one_complex zero_le_one
  have hZ := hasLaw_sumElim_properComplexGaussianMeasure hG hC₁ hW hC₂ hGW
  let a₁ : ℂ := ((Real.sqrt c * Real.sqrt c * β / (c * β + 1) : ℝ) : ℂ)
  let a₂ : ℂ := ((Real.sqrt c * β / (c * β + 1) : ℝ) : ℂ)
  let L : Matrix ι (ι ⊕ ι) ℂ := twoBlockRow a₁ a₂
  have haff := hZ.affine_properComplexGaussianMeasure (posSemidef_fromBlocks_diag hC₁ hC₂) L 0
  have hfun : (fun ω ↦ L *ᵥ Sum.elim (G ω) (W ω) + 0) = mmseEstimate c β G W := by
    funext ω
    rw [add_zero]
    exact (mmseEstimate_eq_twoBlockRow c β G W ω).symm
  have hden : c * β + 1 ≠ 0 := by positivity
  have hvar : a₁ * (β : ℂ) * star a₁ + a₂ * ((1 : ℝ) : ℂ) * star a₂ =
      (mmseVariance c β : ℂ) := by
    simp only [a₁, a₂, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, mmseVariance_def]
    congr 1
    field_simp [hden]
    rw [Real.sq_sqrt hc]
    ring
  have hcov : L * Matrix.fromBlocks ((β : ℂ) • (1 : Matrix ι ι ℂ)) 0 0
      (((1 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) * Lᴴ =
      ((mmseVariance c β : ℂ) • (1 : Matrix ι ι ℂ)) := by
    rw [twoBlockRow_mul_diag_mul_conjTranspose, hvar]
  rw [hfun, Matrix.mulVec_zero, zero_add, hcov] at haff
  exact haff

/-- The MMSE estimation error `G - mmseEstimate c β G W` has law
`isotropicComplexGaussian ι (β - mmseVariance c β)`. -/
theorem hasLaw_sub_mmseEstimate
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {G W : Ω → ι → ℂ} {c β : ℝ}
    (hG : HasLaw G (isotropicComplexGaussian ι β) P)
    (hW : HasLaw W (isotropicComplexGaussian ι 1) P)
    (hc : 0 ≤ c) (hβ : 0 ≤ β) (hGW : IndepFun G W P) :
    HasLaw (fun ω ↦ G ω - mmseEstimate c β G W ω)
      (isotropicComplexGaussian ι (β - mmseVariance c β)) P := by
  have hC₁ : ((β : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := posSemidef_smul_one_complex hβ
  have hC₂ : (((1 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef :=
    posSemidef_smul_one_complex zero_le_one
  have hZ := hasLaw_sumElim_properComplexGaussianMeasure hG hC₁ hW hC₂ hGW
  let b₁ : ℂ := ((1 / (c * β + 1) : ℝ) : ℂ)
  let b₂ : ℂ := -((Real.sqrt c * β / (c * β + 1) : ℝ) : ℂ)
  let L : Matrix ι (ι ⊕ ι) ℂ := twoBlockRow b₁ b₂
  have haff := hZ.affine_properComplexGaussianMeasure (posSemidef_fromBlocks_diag hC₁ hC₂) L 0
  have hfun : (fun ω ↦ L *ᵥ Sum.elim (G ω) (W ω) + 0) =
      fun ω ↦ G ω - mmseEstimate c β G W ω := by
    funext ω
    rw [add_zero]
    exact (sub_mmseEstimate_eq_twoBlockRow hc hβ G W ω).symm
  have hden : c * β + 1 ≠ 0 := by positivity
  have hvar : b₁ * (β : ℂ) * star b₁ + b₂ * ((1 : ℝ) : ℂ) * star b₂ =
      ((β - mmseVariance c β : ℝ) : ℂ) := by
    simp only [b₁, b₂, star_neg, Complex.star_def, Complex.conj_ofReal, neg_mul, mul_neg, neg_neg]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, sub_mmseVariance_eq hc hβ]
    congr 1
    field_simp [hden]
    rw [Real.sq_sqrt hc]
    ring
  have hcov : L * Matrix.fromBlocks ((β : ℂ) • (1 : Matrix ι ι ℂ)) 0 0
      (((1 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) * Lᴴ =
      (((β - mmseVariance c β : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
    rw [twoBlockRow_mul_diag_mul_conjTranspose, hvar]
  rw [hfun, Matrix.mulVec_zero, zero_add, hcov] at haff
  exact haff

/-- The linear MMSE estimator `mmseEstimate c β G W` and the estimation error
`G - mmseEstimate c β G W` are independent. -/
theorem indepFun_mmseEstimate_sub
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {G W : Ω → ι → ℂ} {c β : ℝ}
    (hG : HasLaw G (isotropicComplexGaussian ι β) P)
    (hW : HasLaw W (isotropicComplexGaussian ι 1) P)
    (hc : 0 ≤ c) (hβ : 0 ≤ β) (hGW : IndepFun G W P) :
    IndepFun (mmseEstimate c β G W) (fun ω ↦ G ω - mmseEstimate c β G W ω) P := by
  have hC₁ : ((β : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := posSemidef_smul_one_complex hβ
  have hC₂ : (((1 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef :=
    posSemidef_smul_one_complex zero_le_one
  have hZ := hasLaw_sumElim_properComplexGaussianMeasure hG hC₁ hW hC₂ hGW
  let a₁ : ℂ := ((Real.sqrt c * Real.sqrt c * β / (c * β + 1) : ℝ) : ℂ)
  let a₂ : ℂ := ((Real.sqrt c * β / (c * β + 1) : ℝ) : ℂ)
  let b₁ : ℂ := ((1 / (c * β + 1) : ℝ) : ℂ)
  let b₂ : ℂ := -((Real.sqrt c * β / (c * β + 1) : ℝ) : ℂ)
  let L : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
    Matrix.fromBlocks (a₁ • (1 : Matrix ι ι ℂ)) (a₂ • (1 : Matrix ι ι ℂ))
      (b₁ • (1 : Matrix ι ι ℂ)) (b₂ • (1 : Matrix ι ι ℂ))
  have haff := hZ.affine_properComplexGaussianMeasure (posSemidef_fromBlocks_diag hC₁ hC₂) L 0
  have hden : c * β + 1 ≠ 0 := by positivity
  have ha_var : a₁ * (β : ℂ) * star a₁ + a₂ * ((1 : ℝ) : ℂ) * star a₂ =
      (mmseVariance c β : ℂ) := by
    simp only [a₁, a₂, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, mmseVariance_def]
    congr 1
    field_simp [hden]
    rw [Real.sq_sqrt hc]
    ring
  have hb_var : b₁ * (β : ℂ) * star b₁ + b₂ * ((1 : ℝ) : ℂ) * star b₂ =
      ((β - mmseVariance c β : ℝ) : ℂ) := by
    simp only [b₁, b₂, star_neg, Complex.star_def, Complex.conj_ofReal, neg_mul, mul_neg, neg_neg]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, sub_mmseVariance_eq hc hβ]
    congr 1
    field_simp [hden]
    rw [Real.sq_sqrt hc]
    ring
  have hab_cov : a₁ * (β : ℂ) * star b₁ + a₂ * ((1 : ℝ) : ℂ) * star b₂ = 0 := by
    simp only [a₁, a₂, b₁, b₂, star_neg, Complex.star_def, Complex.conj_ofReal, mul_neg]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_add, ← Complex.ofReal_zero]
    congr 1
    field_simp [hden]
    rw [Real.sq_sqrt hc]
    ring
  have hba_cov : b₁ * (β : ℂ) * star a₁ + b₂ * ((1 : ℝ) : ℂ) * star a₂ = 0 := by
    have h := congrArg star hab_cov
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hcov : L * Matrix.fromBlocks ((β : ℂ) • (1 : Matrix ι ι ℂ)) 0 0
      (((1 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) * Lᴴ =
      Matrix.fromBlocks ((mmseVariance c β : ℂ) • (1 : Matrix ι ι ℂ)) 0 0
        (((β - mmseVariance c β : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
    rw [fromBlocks_smul_one_mul_diag_mul_conjTranspose, ha_var, hb_var, hab_cov, hba_cov,
      zero_smul]
  rw [Matrix.mulVec_zero, zero_add, hcov] at haff
  simp only [add_zero] at haff
  have hind_block := indepFun_sumElim_properComplexGaussianMeasure
    (posSemidef_smul_one_complex (ι := ι) (mmseVariance_nonneg hc hβ))
    (posSemidef_smul_one_complex (ι := ι) (sub_nonneg.mpr (mmseVariance_le hc hβ)))
  have hind_pair := indepFun_comp_of_hasLaw haff
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inl i))
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Sum.inr j))
    hind_block
  change IndepFun
      ((fun z : ι ⊕ ι → ℂ ↦ z ∘ Sum.inl) ∘ fun ω ↦ L *ᵥ Sum.elim (G ω) (W ω))
      ((fun z : ι ⊕ ι → ℂ ↦ z ∘ Sum.inr) ∘ fun ω ↦ L *ᵥ Sum.elim (G ω) (W ω)) P at hind_pair
  have hleft :
      ((fun z : ι ⊕ ι → ℂ ↦ z ∘ Sum.inl) ∘ fun ω ↦ L *ᵥ Sum.elim (G ω) (W ω)) =
        mmseEstimate c β G W := by
    funext ω i
    simp only [Function.comp_apply, L, fromBlocks_smul_one_mulVec_inl, mmseEstimate_def,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, a₁, a₂]
    push_cast
    ring
  have hright :
      ((fun z : ι ⊕ ι → ℂ ↦ z ∘ Sum.inr) ∘ fun ω ↦ L *ᵥ Sum.elim (G ω) (W ω)) =
        fun ω ↦ G ω - mmseEstimate c β G W ω := by
    funext ω i
    simp only [Function.comp_apply, L, fromBlocks_smul_one_mulVec_inr]
    have hsub := congrFun (sub_mmseEstimate_eq_twoBlockRow hc hβ G W ω) i
    rw [twoBlockRow_mulVec] at hsub
    simpa [b₁, b₂] using hsub.symm
  rwa [hleft, hright] at hind_pair

private theorem integrable_sum_norm_sq_mul_conj_isotropicComplexGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ℝ) (j : ι) :
    Integrable (fun z : ι → ℂ ↦ ((∑ i : ι, ‖z i‖ ^ 2 : ℝ) : ℂ) * star (z j))
      (isotropicComplexGaussian ι v) := by
  let μ := isotropicComplexGaussian ι v
  have hterm (i : ι) : Integrable (fun z : ι → ℂ ↦ ((‖z i‖ ^ 2 : ℝ) : ℂ) * star (z j)) μ := by
    have hdom : Integrable (fun z : ι → ℂ ↦ ‖z i‖ ^ 2 + ‖z i‖ ^ 2 * ‖z j‖ ^ 2) μ :=
      (integrable_norm_sq_eval_isotropicComplexGaussian v i).add
        (integrable_norm_sq_mul_norm_sq_eval_isotropicComplexGaussian v i j)
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · exact ((Complex.continuous_ofReal.comp
        ((continuous_norm.comp (continuous_apply i)).pow 2)).mul
        (continuous_star.comp (continuous_apply j))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_star]
      have hj : ‖z j‖ ≤ 1 + ‖z j‖ ^ 2 := by nlinarith [sq_nonneg (‖z j‖ - 1)]
      nlinarith [sq_nonneg ‖z i‖]
  have hsum : (fun z : ι → ℂ ↦ ((∑ i : ι, ‖z i‖ ^ 2 : ℝ) : ℂ) * star (z j)) =
      fun z ↦ ∑ i : ι, ((‖z i‖ ^ 2 : ℝ) : ℂ) * star (z j) := by
    funext z
    simp [Finset.sum_mul]
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun i _ ↦ hterm i

/-- For `0 ≤ c` and `0 ≤ β`, the expected squared modulus of the Hermitian inner product between
the MMSE estimate `mmseEstimate c β G W` and the signal `G` equals
`Fintype.card ι * β * mmseVariance c β + (Fintype.card ι : ℝ) ^ 2 * mmseVariance c β ^ 2`. -/
theorem integral_norm_sq_inner_mmseEstimate_self
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {G W : Ω → ι → ℂ} {c β : ℝ}
    (hG : HasLaw G (isotropicComplexGaussian ι β) P)
    (hW : HasLaw W (isotropicComplexGaussian ι 1) P)
    (hc : 0 ≤ c) (hβ : 0 ≤ β) (hGW : IndepFun G W P) :
    ∫ ω, ‖∑ i : ι, star (mmseEstimate c β G W ω i) * G ω i‖ ^ 2 ∂P =
      Fintype.card ι * β * mmseVariance c β +
        (Fintype.card ι : ℝ) ^ 2 * mmseVariance c β ^ 2 := by
  let Ghat : Ω → ι → ℂ := mmseEstimate c β G W
  let E : Ω → ι → ℂ := fun ω ↦ G ω - Ghat ω
  have hGhat : HasLaw Ghat (isotropicComplexGaussian ι (mmseVariance c β)) P :=
    hasLaw_mmseEstimate hG hW hc hβ hGW
  have hE : HasLaw E (isotropicComplexGaussian ι (β - mmseVariance c β)) P :=
    hasLaw_sub_mmseEstimate hG hW hc hβ hGW
  have hInd : IndepFun Ghat E P := indepFun_mmseEstimate_sub hG hW hc hβ hGW
  have hv : 0 ≤ mmseVariance c β := mmseVariance_nonneg hc hβ
  have hv' : 0 ≤ β - mmseVariance c β := sub_nonneg.mpr (mmseVariance_le hc hβ)
  let A : Ω → ℝ := fun ω ↦ ∑ i : ι, ‖Ghat ω i‖ ^ 2
  let B : Ω → ℂ := fun ω ↦ ∑ i : ι, star (Ghat ω i) * E ω i
  have hdecomp (ω : Ω) :
      ‖∑ i : ι, star (Ghat ω i) * G ω i‖ ^ 2 =
        A ω ^ 2 + 2 * (A ω * (B ω).re) + ‖B ω‖ ^ 2 := by
    have hsum : ∑ i : ι, star (Ghat ω i) * G ω i = (A ω : ℂ) + B ω := by
      have hGeq (i : ι) : G ω i = Ghat ω i + E ω i := (add_sub_cancel (Ghat ω i) (G ω i)).symm
      simp_rw [hGeq, mul_add, Finset.sum_add_distrib]
      congr 1
      simp only [A, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, complex_norm_sq_eq_mul_conj]
    rw [hsum]
    have hnorm : ((‖(A ω : ℂ) + B ω‖ ^ 2 : ℝ) : ℂ) =
        ((A ω ^ 2 + 2 * (A ω * (B ω).re) + ‖B ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [complex_norm_sq_eq_mul_conj, star_add, Complex.star_def, Complex.conj_ofReal,
        add_mul, mul_add, mul_add, ← sq, ← Complex.star_def, ← complex_norm_sq_eq_mul_conj]
      have hre : B ω + star (B ω) = ((2 * (B ω).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
        ring
      calc
        (A ω : ℂ) ^ 2 + (A ω : ℂ) * star (B ω) + (B ω * (A ω : ℂ) + ((‖B ω‖ ^ 2 : ℝ) : ℂ)) =
            (A ω : ℂ) ^ 2 + (A ω : ℂ) * (B ω + star (B ω)) + ((‖B ω‖ ^ 2 : ℝ) : ℂ) := by ring
        _ = (A ω : ℂ) ^ 2 + (A ω : ℂ) * ((2 * (B ω).re : ℝ) : ℂ) + ((‖B ω‖ ^ 2 : ℝ) : ℂ) := by
          rw [hre]
        _ = ((A ω ^ 2 + 2 * (A ω * (B ω).re) + ‖B ω‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
    exact Complex.ofReal_inj.mp hnorm
  have hcross_term (j : ι) :
      Integrable (fun ω ↦ (((A ω : ℂ) * star (Ghat ω j)) * E ω j).re) P ∧
        ∫ ω, (((A ω : ℂ) * star (Ghat ω j)) * E ω j).re ∂P = 0 := by
    have hU : Integrable (fun ω ↦ (A ω : ℂ) * star (Ghat ω j)) P := by
      simpa [A] using hGhat.integrable_fun_comp
        (integrable_sum_norm_sq_mul_conj_isotropicComplexGaussian (mmseVariance c β) j)
    have hV : Integrable (fun ω ↦ E ω j) P :=
      hE.integrable_fun_comp
        ((memLp_apply_properComplexGaussianMeasure 0
          (((β - mmseVariance c β : ℝ) : ℂ) • 1) j 1 (by simp)).integrable le_rfl)
    have hφ : Measurable (fun z : ι → ℂ ↦ ((∑ i : ι, ‖z i‖ ^ 2 : ℝ) : ℂ) * star (z j)) :=
      (by fun_prop : Continuous
        fun z : ι → ℂ ↦ ((∑ i : ι, ‖z i‖ ^ 2 : ℝ) : ℂ) * star (z j)).measurable
    have hindUV : IndepFun (fun ω ↦ (A ω : ℂ) * star (Ghat ω j)) (fun ω ↦ E ω j) P :=
      hInd.comp hφ (measurable_pi_apply j)
    have hint_prod : Integrable (fun ω ↦ ((A ω : ℂ) * star (Ghat ω j)) * E ω j) P :=
      hindUV.integrable_mul hU hV
    have hint_re : Integrable (fun ω ↦ (((A ω : ℂ) * star (Ghat ω j)) * E ω j).re) P := by
      simpa only [RCLike.re_eq_complex_re] using hint_prod.re
    refine ⟨hint_re, ?_⟩
    have hre_int :
        ∫ ω, (((A ω : ℂ) * star (Ghat ω j)) * E ω j).re ∂P =
          (∫ ω, ((A ω : ℂ) * star (Ghat ω j)) * E ω j ∂P).re := by
      simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_prod
    rw [hre_int,
      hindUV.integral_fun_mul_eq_mul_integral hU.aestronglyMeasurable hV.aestronglyMeasurable]
    have hmeanE : ∫ ω, E ω j ∂P = 0 := by
      have h := hE.integral_comp
        (f := fun z : ι → ℂ ↦ z j) (measurable_pi_apply j).aestronglyMeasurable
      simpa [Function.comp_def, integral_eval_isotropicComplexGaussian] using h
    simp [hmeanE]
  have hcross_eq (ω : Ω) :
      A ω * (B ω).re = ∑ j : ι, (((A ω : ℂ) * star (Ghat ω j)) * E ω j).re := by
    have h1 : (A ω : ℂ) * B ω = ∑ j : ι, ((A ω : ℂ) * star (Ghat ω j)) * E ω j := by
      simp only [B, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hre := congrArg Complex.re h1
    have hmul_re (z : ℂ) : ((A ω : ℂ) * z).re = A ω * z.re := by simp
    simp only [Complex.re_sum] at hre
    rw [hmul_re] at hre
    exact hre
  have hA2_int : Integrable (fun ω ↦ A ω ^ 2) P :=
    HasLaw.integrable_sum_norm_sq_sq_isotropicComplexGaussian hGhat
  have hmid_int : Integrable (fun ω ↦ 2 * (A ω * (B ω).re)) P := by
    simp_rw [hcross_eq]
    exact (integrable_finsetSum Finset.univ fun j _ ↦ (hcross_term j).1).const_mul 2
  have hA2_mid : Integrable (fun ω ↦ A ω ^ 2 + 2 * (A ω * (B ω).re)) P :=
    hA2_int.add hmid_int
  have hB2_int : Integrable (fun ω ↦ ‖B ω‖ ^ 2) P :=
    integrable_norm_sq_inner_of_indepFun_isotropicComplexGaussian hGhat hE hInd
  have hmid_zero : ∫ ω, 2 * (A ω * (B ω).re) ∂P = 0 := by
    simp_rw [hcross_eq]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ (hcross_term j).1]
    rw [Finset.sum_eq_zero fun j _ ↦ (hcross_term j).2, mul_zero]
  change ∫ ω, ‖∑ i : ι, star (Ghat ω i) * G ω i‖ ^ 2 ∂P = _
  simp_rw [hdecomp]
  rw [integral_add hA2_mid hB2_int, integral_add hA2_int hmid_int,
    HasLaw.integral_sum_norm_sq_sq_isotropicComplexGaussian hGhat hv, hmid_zero,
    integral_norm_sq_inner_of_indepFun_isotropicComplexGaussian hGhat hE hv hv' hInd]
  ring

/-- Positive non-vacuity witness on `Fin 2`: independent isotropic proper complex Gaussian vectors
`G` (variance `3`) and `W` (variance `1`) with `c = 2` satisfy the linear-Gaussian MMSE
decomposition with posterior variance `18 / 7` and exact cross-inner-product second moment. -/
private theorem exists_fin_two_mmse_decomposition_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (G W : Ω → Fin 2 → ℂ),
      IsProbabilityMeasure P ∧
      HasLaw G (isotropicComplexGaussian (Fin 2) 3) P ∧
      HasLaw W (isotropicComplexGaussian (Fin 2) 1) P ∧
      IndepFun G W P ∧
      mmseVariance 2 3 = 18 / 7 ∧
      HasLaw (mmseEstimate 2 3 G W) (isotropicComplexGaussian (Fin 2) (18 / 7)) P ∧
      IndepFun (mmseEstimate 2 3 G W) (fun ω ↦ G ω - mmseEstimate 2 3 G W ω) P ∧
      ∫ ω, ‖∑ i : Fin 2, star (mmseEstimate 2 3 G W ω i) * G ω i‖ ^ 2 ∂P =
        2 * 3 * (18 / 7) + 2 ^ 2 * (18 / 7) ^ 2 := by
  let Ω := (Fin 2 → ℂ) × (Fin 2 → ℂ)
  let P : Measure Ω :=
    (isotropicComplexGaussian (Fin 2) 3).prod (isotropicComplexGaussian (Fin 2) 1)
  have hG : HasLaw Prod.fst (isotropicComplexGaussian (Fin 2) 3) P :=
    measurePreserving_fst.hasLaw
  have hW : HasLaw Prod.snd (isotropicComplexGaussian (Fin 2) 1) P :=
    measurePreserving_snd.hasLaw
  have hGW : IndepFun (Prod.fst : Ω → Fin 2 → ℂ) Prod.snd P :=
    indepFun_prod measurable_id measurable_id
  have hvar : mmseVariance 2 3 = 18 / 7 := by norm_num [mmseVariance_def]
  have hEst := hasLaw_mmseEstimate (c := 2) hG hW (by norm_num) (by norm_num) hGW
  have hInd := indepFun_mmseEstimate_sub (c := 2) hG hW (by norm_num) (by norm_num) hGW
  have hMom :=
    integral_norm_sq_inner_mmseEstimate_self (c := 2) hG hW (by norm_num) (by norm_num) hGW
  rw [hvar] at hEst hMom
  refine ⟨Ω, inferInstance, P, Prod.fst, Prod.snd, inferInstance, hG, hW, hGW, hvar, hEst, hInd, ?_⟩
  simpa using hMom

end MMSEDecomposition

end PaperLib.ProbabilityTheory

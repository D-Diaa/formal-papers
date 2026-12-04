module

public import PaperLib.Analysis.Matrix.WeightedNorm
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

/-!
# Self-Normalized Vector Martingale and Independent-Sample Concentration

This module establishes the Laplace method of mixtures and Abbasi–Yadkori–Pál–Szepesvári
self-normalized vector concentration inequalities in `EuclideanSpace ℝ ι`, together with
conditional Hoeffding exponential moment bounds and the elliptical determinant-trace inequality:

1. **Multivariate Gaussian Laplace mixture identity**:
   `ProbabilityTheory.integral_exp_inner_sub_half_quadForm_multivariateGaussian` evaluates
   `∫ x, exp (⟪x, s⟫ - 1 / 2 * ⟪x, H x⟫) ∂(multivariateGaussian 0 V₀⁻¹)` for positive definite
   `V₀` and positive semidefinite `H` as
   `(V₀.det / (V₀ + H).det) ^ (1 / 2) * exp (1 / 2 * weightedNorm (V₀ + H)⁻¹ s ^ 2)`.
2. **Conditional Hoeffding MGF bound**:
   `ProbabilityTheory.condExp_exp_mul_le_of_condExp_eq_zero_of_mem_Icc` establishes
   `μ[fun ω ↦ exp (t * X ω) | m] ≤ᵐ[μ] fun _ ↦ exp (((b - a) / 2) ^ 2 * t ^ 2 / 2)` on any
   measurable space without `StandardBorelSpace` assumptions.
3. **Self-normalized vector concentration (Abbasi–Yadkori Theorem 1)**:
   - Sequential adapted-process form
     `ProbabilityTheory.measureReal_weightedNorm_inv_selfNormalized_le_of_martingale`,
   - Independent-pair form
     `ProbabilityTheory.measureReal_weightedNorm_inv_selfNormalized_le_of_iIndepFun`.
4. **Elliptical determinant-trace bound (Abbasi–Yadkori Lemma 10)**:
   `ProbabilityTheory.log_det_one_add_sum_outer_le_card_mul_log` and
   `ProbabilityTheory.log_det_div_smul_one_add_sum_outer_le_card_mul_log`.

## Main declarations

* `ProbabilityTheory.integral_exp_inner_sub_half_quadForm_multivariateGaussian`
* `ProbabilityTheory.condExp_exp_mul_le_of_condExp_eq_zero_of_mem_Icc`
* `ProbabilityTheory.measureReal_weightedNorm_inv_selfNormalized_le_of_martingale`
* `ProbabilityTheory.measureReal_weightedNorm_inv_selfNormalized_le_of_iIndepFun`
* `ProbabilityTheory.log_det_one_add_sum_outer_le_card_mul_log`
* `ProbabilityTheory.log_det_div_smul_one_add_sum_outer_le_card_mul_log`
* `ProbabilityTheory.selfNormalizedVector_gaussian_mixture_fin2_witness`
* `ProbabilityTheory.selfNormalizedVector_bool_concentration_witness`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace ProbabilityTheory

private lemma measurable_euclideanSpace_apply {α ι : Type*} {m : MeasurableSpace α}
    [Finite ι] {f : α → EuclideanSpace ℝ ι} (hf : @Measurable α _ m _ f) (i : ι) :
    @Measurable α ℝ m _ (fun a ↦ (f a).ofLp i) :=
  (measurable_pi_apply i).comp
    ((by fun_prop : Continuous (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ)).measurable.comp hf)

private lemma measurable_toLp_euclideanSpace {α ι : Type*} {m : MeasurableSpace α}
    [Finite ι] {f : α → ι → ℝ} (hf : ∀ i, @Measurable α ℝ m _ (fun a ↦ f a i)) :
    @Measurable α (EuclideanSpace ℝ ι) m _ (fun a ↦ WithLp.toLp 2 (f a)) :=
  (by fun_prop : Continuous (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)).measurable.comp
    (measurable_pi_iff.mpr hf)

private lemma measurable_inner_euclideanSpace {α ι : Type*} {m : MeasurableSpace α}
    [Fintype ι] {f g : α → EuclideanSpace ℝ ι}
    (hf : @Measurable α _ m _ f) (hg : @Measurable α _ m _ g) :
    @Measurable α ℝ m _ (fun a ↦ ⟪f a, g a⟫_ℝ) := by
  have heq : (fun a ↦ ⟪f a, g a⟫_ℝ) = fun a ↦ ∑ i : ι, (f a).ofLp i * (g a).ofLp i := by
    ext a
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [heq]
  exact Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_euclideanSpace_apply hf i).mul (measurable_euclideanSpace_apply hg i)

private lemma measurable_matrix_det {α κ : Type*} {m : MeasurableSpace α}
    [Fintype κ] [DecidableEq κ] {M : α → Matrix κ κ ℝ}
    (hM : ∀ i j, @Measurable α ℝ m _ (fun a ↦ M a i j)) :
    @Measurable α ℝ m _ (fun a ↦ (M a).det) := by
  simp_rw [Matrix.det_apply]
  refine Finset.measurable_fun_sum _ fun σ _ ↦ ?_
  exact (Finset.measurable_fun_prod _ fun i _ ↦ hM (σ i) i).const_smul (Equiv.Perm.sign σ)

private lemma measurable_matrix_inv {α κ : Type*} {m : MeasurableSpace α}
    [Fintype κ] [DecidableEq κ] {M : α → Matrix κ κ ℝ}
    (hM : ∀ i j, @Measurable α ℝ m _ (fun a ↦ M a i j)) :
    ∀ i j, @Measurable α ℝ m _ (fun a ↦ (M a)⁻¹ i j) := by
  intro i j
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  have hdet_inv : @Measurable α ℝ m _ (fun a ↦ (M a).det⁻¹) :=
    measurable_inv.comp (measurable_matrix_det hM)
  have hsum : @Measurable α ℝ m _ (fun a ↦
      ∑ σ : Equiv.Perm κ,
        Equiv.Perm.sign σ • ∏ k : κ, (M a).updateRow j (Pi.single i 1) (σ k) k) := by
    refine Finset.measurable_fun_sum _ fun σ _ ↦ ?_
    refine (Finset.measurable_fun_prod _ fun k _ ↦ ?_).const_smul (Equiv.Perm.sign σ)
    by_cases hσ : σ k = j
    · simp [hσ, Matrix.updateRow, Function.update, measurable_const]
    · simp only [Matrix.updateRow_ne hσ]
      exact hM (σ k) k
  have hdet_upd : @Measurable α ℝ m _ (fun a ↦ ((M a).updateRow j (Pi.single i 1)).det) := by
    simpa only [Matrix.det_apply] using hsum
  exact hdet_inv.mul hdet_upd

private lemma probReal_compl_of_measurableSet {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  rw [measureReal_def, measureReal_def, measure_compl hs (measure_ne_top μ s), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

/-! ### 1. Multivariate Gaussian Laplace Mixture Identity -/

section GaussianLaplaceMixture

private lemma integrable_exp_linear_sub_half_sq_gaussianReal (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun z : ℝ ↦ Real.exp (a * z - b / 2 * z ^ 2)) (gaussianReal 0 1) := by
  have hint : Integrable (fun z : ℝ ↦ Real.exp (a * z)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal a
  refine hint.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hsq : 0 ≤ b / 2 * z ^ 2 := by positivity
  linarith

private lemma integral_exp_linear_sub_half_sq_gaussianReal (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∫ z : ℝ, Real.exp (a * z - b / 2 * z ^ 2) ∂(gaussianReal 0 1) =
      (1 + b) ^ (-1 / 2 : ℝ) * Real.exp (a ^ 2 / (2 * (1 + b))) := by
  have h1b : 0 < 1 + b := by linarith
  have hcomplete (z : ℝ) :
      -z ^ 2 / 2 + (a * z - b / 2 * z ^ 2) =
        -((1 + b) / 2) * (z - a / (1 + b)) ^ 2 + a ^ 2 / (2 * (1 + b)) := by
    field_simp
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, smul_eq_mul]
  simp_rw [mul_assoc, ← Real.exp_add, hcomplete, Real.exp_add]
  rw [integral_const_mul, integral_mul_const]
  have hshift :
      (∫ z : ℝ, Real.exp (-((1 + b) / 2) * (z - a / (1 + b)) ^ 2)) =
        Real.sqrt (Real.pi / ((1 + b) / 2)) := by
    simpa only [sub_eq_add_neg] using
      (integral_add_right_eq_self
        (fun z : ℝ ↦ Real.exp (-((1 + b) / 2) * z ^ 2))
        (-(a / (1 + b)))).trans (integral_gaussian _)
  rw [hshift]
  have hfactor :
      (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Real.pi / ((1 + b) / 2)) =
        (1 + b) ^ (-1 / 2 : ℝ) := by
    have hdiv : Real.pi / ((1 + b) / 2) = (2 * Real.pi) / (1 + b) := by field_simp
    have hneg : (-1 / 2 : ℝ) = -(1 / 2) := by norm_num
    rw [hdiv, Real.sqrt_div (mul_nonneg (by positivity) Real.pi_pos.le),
      hneg, Real.rpow_neg h1b.le, ← Real.sqrt_eq_rpow]
    have hp : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
    field_simp
  simpa only [one_div, mul_assoc] using
    congrArg (fun c ↦ c * Real.exp (a ^ 2 / (2 * (1 + b)))) hfactor

private lemma integral_exp_inner_sub_half_quadForm_stdGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : EuclideanSpace ℝ ι) {B : Matrix ι ι ℝ} (hB : B.PosSemidef) :
    ∫ z : EuclideanSpace ℝ ι,
        Real.exp (⟪z, u⟫_ℝ - (1 / 2 : ℝ) * ⟪z, B.toEuclideanLin z⟫_ℝ)
          ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      (1 + B).det ^ (-1 / 2 : ℝ) *
        Real.exp ((1 / 2 : ℝ) * ⟪u, (1 + B)⁻¹.toEuclideanLin u⟫_ℝ) := by
  let b := hB.isHermitian.eigenvectorBasis
  let ev := hB.isHermitian.eigenvalues
  have hev : ∀ j, 0 ≤ ev j := hB.eigenvalues_nonneg
  have h1ev : ∀ j, 0 < 1 + ev j := fun j ↦ by linarith [hev j]
  rw [stdGaussian_eq_map_pi_orthonormalBasis b,
    integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]
  have hexpand (c : ι → ℝ) :
      Real.exp (⟪∑ j, c j • b j, u⟫_ℝ -
        (1 / 2 : ℝ) * ⟪∑ j, c j • b j, B.toEuclideanLin (∑ j, c j • b j)⟫_ℝ) =
      ∏ j : ι, Real.exp (⟪b j, u⟫_ℝ * c j - ev j / 2 * c j ^ 2) := by
    rw [hB.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis, sum_inner]
    simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs, inner_smul_left,
      conj_trivial]
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change c j * ⟪b j, u⟫_ℝ - (1 / 2 : ℝ) * (ev j * c j ^ 2) =
      ⟪b j, u⟫_ℝ * c j - ev j / 2 * c j ^ 2
    ring
  simp_rw [hexpand]
  rw [integral_fintype_prod_eq_prod (fun j (t : ℝ) ↦
    Real.exp (⟪b j, u⟫_ℝ * t - ev j / 2 * t ^ 2))]
  simp_rw [integral_exp_linear_sub_half_sq_gaussianReal _ (hev _)]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum,
    Real.finsetProd_rpow _ _ (fun j _ ↦ (h1ev j).le)]
  have hdet : ∏ j : ι, (1 + ev j) = (1 + B).det := by
    have hpencil : 1 + B = 1 - (-1 : ℝ) • B := by simp
    have hd := hB.isHermitian.det_one_sub_smul (-1 : ℝ)
    simp only [RCLike.ofReal_real_eq_id, id_eq, ← hpencil] at hd
    rw [hd]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  have h1B : (1 + B).PosDef := Matrix.PosDef.one.add_posSemidef hB
  have hquad : ∑ j : ι, ⟪b j, u⟫_ℝ ^ 2 / (2 * (1 + ev j)) =
      (1 / 2 : ℝ) * ⟪u, (1 + B)⁻¹.toEuclideanLin u⟫_ℝ := by
    let v : EuclideanSpace ℝ ι := ∑ j : ι, (⟪b j, u⟫_ℝ / (1 + ev j)) • b j
    have hv_eq : (1 + B).toEuclideanLin v = u := by
      have hlin : (1 + B).toEuclideanLin v =
          ∑ j : ι, (⟪b j, u⟫_ℝ / (1 + ev j)) • (1 + B).toEuclideanLin (b j) := by
        simp only [v, map_sum, map_smul]
      have heig : ∀ j, (1 + B).toEuclideanLin (b j) = (1 + ev j) • b j := fun j ↦ by
        have hadd : (1 + B).toEuclideanLin =
            (1 : Matrix ι ι ℝ).toEuclideanLin + B.toEuclideanLin :=
          map_add (Matrix.toLpLin 2 2) 1 B
        rw [hadd, LinearMap.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
          LinearMap.id_apply, hB.isHermitian.toEuclideanLin_eigenvectorBasis,
          RCLike.ofReal_real_eq_id, id_eq, add_smul, one_smul]
      rw [hlin]
      have hterm : ∀ j, (⟪b j, u⟫_ℝ / (1 + ev j)) • (1 + B).toEuclideanLin (b j) =
          (b.repr u).ofLp j • b j := fun j ↦ by
        rw [heig j, smul_smul, div_mul_cancel₀ _ (h1ev j).ne', b.repr_apply_apply]
      simp_rw [hterm]
      exact b.sum_repr u
    have hinv_u : (1 + B)⁻¹.toEuclideanLin u = v := by
      have h1B_det : IsUnit (1 + B).det := (Matrix.isUnit_iff_isUnit_det _).mp h1B.isUnit
      rw [← hv_eq, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        Matrix.nonsing_inv_mul _ h1B_det, Matrix.toLpLin_one, LinearMap.id_apply]
    rw [hinv_u, inner_sum]
    simp only [inner_smul_right]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm]
    field_simp [(h1ev j).ne']
  rw [hdet, hquad]

/-- **Multivariate Gaussian Laplace mixture identity**: for positive definite `V₀` and positive
semidefinite `H` on `EuclideanSpace ℝ ι`,
`∫ x, exp (⟪x, s⟫ - 1 / 2 * ⟪x, H x⟫) ∂(multivariateGaussian 0 V₀⁻¹) =
  (V₀.det / (V₀ + H).det) ^ (1 / 2) * exp (1 / 2 * weightedNorm (V₀ + H)⁻¹ s ^ 2)`. -/
theorem integral_exp_inner_sub_half_quadForm_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V₀ H : Matrix ι ι ℝ} (hV₀ : V₀.PosDef) (hH : H.PosSemidef)
    (s : EuclideanSpace ℝ ι) :
    ∫ x : EuclideanSpace ℝ ι,
        Real.exp (⟪x, s⟫_ℝ - (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ)
          ∂(multivariateGaussian 0 V₀⁻¹) =
      (V₀.det / (V₀ + H).det) ^ (1 / 2 : ℝ) *
        Real.exp ((1 / 2 : ℝ) * Matrix.weightedNorm (V₀ + H)⁻¹ s ^ 2) := by
  let R : Matrix ι ι ℝ := CFC.sqrt V₀⁻¹
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V₀⁻¹)).isHermitian
  have hR_sq : R * R = V₀⁻¹ := CFC.sqrt_mul_sqrt_self V₀⁻¹ hV₀.inv.posSemidef.nonneg
  have hB : (R * H * R).PosSemidef := by
    simpa only [hR_herm.eq] using hH.mul_mul_conjTranspose_same R
  let u : EuclideanSpace ℝ ι := R.toEuclideanLin s
  rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
    integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]
  have hadj : R.toEuclideanLin = LinearMap.adjoint R.toEuclideanLin := by
    have h1 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint R
    rwa [hR_herm.eq] at h1
  have hinner_s (z : EuclideanSpace ℝ ι) :
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) R z, s⟫_ℝ = ⟪z, u⟫_ℝ := by
    rw [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    calc ⟪R.toEuclideanLin z, s⟫_ℝ
        = ⟪z, (LinearMap.adjoint R.toEuclideanLin) s⟫_ℝ :=
          (LinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪z, R.toEuclideanLin s⟫_ℝ := by rw [← hadj]
  have hquad_z (z : EuclideanSpace ℝ ι) :
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) R z,
        H.toEuclideanLin (Matrix.toEuclideanCLM (𝕜 := ℝ) R z)⟫_ℝ =
      ⟪z, (R * H * R).toEuclideanLin z⟫_ℝ :=
    Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin V₀⁻¹ H z
  change ∫ z : EuclideanSpace ℝ ι,
      Real.exp (⟪Matrix.toEuclideanCLM (𝕜 := ℝ) R z, s⟫_ℝ -
        (1 / 2 : ℝ) *
          ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) R z,
            H.toEuclideanLin (Matrix.toEuclideanCLM (𝕜 := ℝ) R z)⟫_ℝ)
        ∂(stdGaussian (EuclideanSpace ℝ ι)) = _
  simp_rw [hinner_s, hquad_z]
  rw [integral_exp_inner_sub_half_quadForm_stdGaussian u hB]
  have hVH : (V₀ + H).PosDef := hV₀.add_posSemidef hH
  have hRu : IsUnit R := isUnit_mul_self_iff.mp (hR_sq ▸ hV₀.inv.isUnit)
  have hRu_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hRu
  have hV₀_det : IsUnit V₀.det := (Matrix.isUnit_iff_isUnit_det V₀).mp hV₀.isUnit
  have hdet_factor : 1 + R * H * R = R * (V₀ + H) * R := by
    have hRVR : R * V₀ * R = 1 := by
      calc R * V₀ * R = R * (V₀⁻¹)⁻¹ * R := by rw [Matrix.nonsing_inv_nonsing_inv V₀ hV₀_det]
        _ = R * (R * R)⁻¹ * R := by rw [← hR_sq]
        _ = R * (R⁻¹ * R⁻¹) * R := by rw [Matrix.mul_inv_rev]
        _ = (R * R⁻¹) * (R⁻¹ * R) := by simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.mul_nonsing_inv R hRu_det, Matrix.nonsing_inv_mul R hRu_det, Matrix.one_mul]
    calc 1 + R * H * R = R * V₀ * R + R * H * R := by rw [hRVR]
      _ = R * (V₀ + H) * R := by rw [Matrix.mul_add, Matrix.add_mul]
  have hdet_eq : (1 + R * H * R).det ^ (-1 / 2 : ℝ) = (V₀.det / (V₀ + H).det) ^ (1 / 2 : ℝ) := by
    have hdet_prod : (1 + R * H * R).det = V₀.det⁻¹ * (V₀ + H).det := by
      rw [hdet_factor, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
        hR_sq, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    rw [hdet_prod, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (mul_nonneg (inv_nonneg.mpr hV₀.det_pos.le) hVH.det_pos.le),
      ← Real.inv_rpow (mul_nonneg (inv_nonneg.mpr hV₀.det_pos.le) hVH.det_pos.le),
      mul_inv, inv_inv, ← div_eq_mul_inv]
  have hinv_conj : R * (1 + R * H * R)⁻¹ * R = (V₀ + H)⁻¹ := by
    calc R * (1 + R * H * R)⁻¹ * R
        = R * (R * (V₀ + H) * R)⁻¹ * R := by rw [hdet_factor]
      _ = R * (R⁻¹ * ((V₀ + H)⁻¹ * R⁻¹)) * R := by
          rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
      _ = (R * R⁻¹) * (V₀ + H)⁻¹ * (R⁻¹ * R) := by simp only [Matrix.mul_assoc]
      _ = (V₀ + H)⁻¹ := by
          rw [Matrix.mul_nonsing_inv R hRu_det, Matrix.nonsing_inv_mul R hRu_det,
            Matrix.one_mul, Matrix.mul_one]
  have hquad_eq : ⟪u, (1 + R * H * R)⁻¹.toEuclideanLin u⟫_ℝ =
      Matrix.weightedNorm (V₀ + H)⁻¹ s ^ 2 := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hVH.inv.posSemidef]
    calc ⟪R.toEuclideanLin s, (1 + R * H * R)⁻¹.toEuclideanLin (R.toEuclideanLin s)⟫_ℝ
        = ⟪s, (LinearMap.adjoint R.toEuclideanLin)
            ((1 + R * H * R)⁻¹.toEuclideanLin (R.toEuclideanLin s))⟫_ℝ :=
          (LinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪s, R.toEuclideanLin ((1 + R * H * R)⁻¹.toEuclideanLin (R.toEuclideanLin s))⟫_ℝ := by
          rw [← hadj]
      _ = ⟪s, (R * (1 + R * H * R)⁻¹ * R).toEuclideanLin s⟫_ℝ := by
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      _ = ⟪s, (V₀ + H)⁻¹.toEuclideanLin s⟫_ℝ := by rw [hinv_conj]
  rw [hdet_eq, hquad_eq]

private lemma integrable_exp_inner_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (v : EuclideanSpace ℝ ι) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ Real.exp ⟪z, v⟫_ℝ) (multivariateGaussian 0 S) := by
  let R : Matrix ι ι ℝ := CFC.sqrt S
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
    integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
      (Measurable.aemeasurable (by fun_prop))]
  have hadj : R.toEuclideanLin = LinearMap.adjoint R.toEuclideanLin := by
    have h1 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint R
    rwa [hR_herm.eq] at h1
  have hinner (z : EuclideanSpace ℝ ι) :
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) R z, v⟫_ℝ = ⟪z, R.toEuclideanLin v⟫_ℝ := by
    rw [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    calc ⟪R.toEuclideanLin z, v⟫_ℝ
        = ⟪z, (LinearMap.adjoint R.toEuclideanLin) v⟫_ℝ :=
          (LinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪z, R.toEuclideanLin v⟫_ℝ := by rw [← hadj]
  change Integrable (fun z : EuclideanSpace ℝ ι ↦
    Real.exp ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) R z, v⟫_ℝ) (stdGaussian (EuclideanSpace ℝ ι))
  simp_rw [hinner]
  let b := hS.isHermitian.eigenvectorBasis
  rw [stdGaussian_eq_map_pi_orthonormalBasis b,
    integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
      (Measurable.aemeasurable (by fun_prop))]
  have hexp (c : ι → ℝ) :
      Real.exp ⟪∑ j : ι, c j • b j, R.toEuclideanLin v⟫_ℝ =
        ∏ j : ι, Real.exp (⟪b j, R.toEuclideanLin v⟫_ℝ * c j) := by
    rw [sum_inner, ← Real.exp_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, starRingEnd_apply, star_trivial, mul_comm]
  convert Integrable.fintype_prod fun j ↦
      integrable_exp_mul_gaussianReal (⟪b j, R.toEuclideanLin v⟫_ℝ) using 1
  ext c
  exact hexp c

end GaussianLaplaceMixture

/-! ### 2. Conditional Hoeffding Moment-Generating Inequality -/

section ConditionalHoeffding

private lemma exp_mul_le_linear_interp_of_mem_Icc {a b : ℝ} (hab : a < b) (t : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    Real.exp (t * x) ≤
      ((b - x) / (b - a)) * Real.exp (t * a) + ((x - a) / (b - a)) * Real.exp (t * b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hw1 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) hba.le
  have hw2 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have hwsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self hba.ne']
  have hxcomb : ((b - x) / (b - a)) * (t * a) + ((x - a) / (b - a)) * (t * b) = t * x := by
    field_simp [hba.ne']; ring
  simpa only [smul_eq_mul, hxcomb] using
    (convexOn_exp.2 (Set.mem_univ (t * a)) (Set.mem_univ (t * b)) hw1 hw2 hwsum)

private lemma twoPoint_mgf_le_hoeffding {a b : ℝ} (hab : a < b) (ha : a ≤ 0) (hb : 0 ≤ b) (t : ℝ) :
    (b / (b - a)) * Real.exp (t * a) + (-a / (b - a)) * Real.exp (t * b) ≤
      Real.exp (((b - a) / 2) ^ 2 * t ^ 2 / 2) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set p : ℝ := b / (b - a)
  set q : ℝ := -a / (b - a)
  have hp0 : 0 ≤ p := div_nonneg hb hba.le
  have hq0 : 0 ≤ q := div_nonneg (neg_nonneg.mpr ha) hba.le
  have hpq : p + q = 1 := by
    dsimp [p, q]
    rw [← add_div, ← sub_eq_add_neg, div_self hba.ne']
  let ν : Measure ℝ := ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal q • Measure.dirac b
  have hν_univ : ν Set.univ = 1 := by
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.ofReal_add hp0 hq0, hpq,
      ENNReal.ofReal_one]
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hν_icc : ∀ᵐ x ∂ν, x ∈ Set.Icc a b := by
    rw [ae_iff]
    have hsub : {x : ℝ | ¬ x ∈ Set.Icc a b} ⊆ ({a, b} : Set ℝ)ᶜ := fun x hx hmem ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl
      · exact hx ⟨le_rfl, hab.le⟩
      · exact hx ⟨hab.le, le_rfl⟩
    refine measure_mono_null hsub ?_
    simp [ν]
  have hν_mean : ∫ x : ℝ, x ∂ν = 0 := by
    have hint1 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal p • Measure.dirac a) :=
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    have hint2 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal q • Measure.dirac b) :=
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    simp only [ν, integral_add_measure hint1 hint2, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hq0, smul_eq_mul]
    dsimp [p, q]; field_simp [hba.ne']; ring
  have hsubG :=
    ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      measurable_id.aemeasurable hν_icc hν_mean
  have hmgf : mgf id ν t = p * Real.exp (t * a) + q * Real.exp (t * b) := by
    have hint_a : Integrable (fun x : ℝ ↦ Real.exp (t * x))
        (ENNReal.ofReal p • Measure.dirac a) :=
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    have hint_b : Integrable (fun x : ℝ ↦ Real.exp (t * x))
        (ENNReal.ofReal q • Measure.dirac b) :=
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    simp only [mgf, id_eq, ν, integral_add_measure hint_a hint_b,
      integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hq0,
      smul_eq_mul]
  have hle := hsubG.mgf_le t
  rw [hmgf] at hle
  simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
    Real.norm_of_nonneg hba.le] at hle
  exact hle

/-- **Conditional Hoeffding exponential-moment inequality**: on any probability space `(Ω, m0, μ)`
and sub-`σ`-algebra `m ≤ m0`, if `X : Ω → ℝ` is `m0`-measurable, `a ≤ X ≤ b` `μ`-a.e., and
`μ[X | m] =ᵐ[μ] 0`, then
`μ[fun ω ↦ Real.exp (t * X ω) | m] ≤ᵐ[μ] fun _ ↦ Real.exp (((b - a) / 2) ^ 2 * t ^ 2 / 2)`
for every `t : ℝ`. -/
theorem condExp_exp_mul_le_of_condExp_eq_zero_of_mem_Icc
    {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ m0) {X : Ω → ℝ} (hXm : Measurable X) {a b : ℝ}
    (hX_icc : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (hX_zero : μ[X | m] =ᵐ[μ] 0) (t : ℝ) :
    μ[fun ω ↦ Real.exp (t * X ω) | m] ≤ᵐ[μ]
      fun _ ↦ Real.exp (((b - a) / 2) ^ 2 * t ^ 2 / 2) := by
  have hX_int : Integrable X μ := Integrable.of_mem_Icc a b hXm.aemeasurable hX_icc
  have ha_le : a ≤ 0 := by
    have ha_ce : (fun _ : Ω ↦ a) ≤ᵐ[μ] μ[X | m] := by
      have h1 := condExp_mono (m := m) (integrable_const a) hX_int
        (by filter_upwards [hX_icc] with ω h; exact h.1)
      rwa [condExp_const hm a] at h1
    obtain ⟨ω, h1, h2⟩ := (ha_ce.and hX_zero).exists
    calc a = (fun _ : Ω ↦ a) ω := rfl
      _ ≤ μ[X | m] ω := h1
      _ = (0 : Ω → ℝ) ω := h2
      _ = 0 := rfl
  have hb_ge : 0 ≤ b := by
    have hb_ce : μ[X | m] ≤ᵐ[μ] (fun _ : Ω ↦ b) := by
      have h1 := condExp_mono (m := m) hX_int (integrable_const b)
        (by filter_upwards [hX_icc] with ω h; exact h.2)
      rwa [condExp_const hm b] at h1
    obtain ⟨ω, h1, h2⟩ := (hb_ce.and hX_zero).exists
    calc (0 : ℝ) = (0 : Ω → ℝ) ω := rfl
      _ = μ[X | m] ω := h2.symm
      _ ≤ (fun _ : Ω ↦ b) ω := h1
      _ = b := rfl
  rcases eq_or_lt_of_le (ha_le.trans hb_ge) with hab_eq | hab_lt
  · have ha0 : a = 0 := le_antisymm ha_le (hab_eq ▸ hb_ge)
    have hb0 : b = 0 := hab_eq.symm.trans ha0
    have hX0 : (fun ω ↦ Real.exp (t * X ω)) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hX_icc] with ω h
      have hx0 : X ω = 0 := le_antisymm (hb0 ▸ h.2) (ha0 ▸ h.1)
      simp [hx0]
    filter_upwards [condExp_congr_ae hX0] with ω h
    rw [h, condExp_const hm (1 : ℝ), ha0, hb0]
    norm_num
  · have hba : 0 < b - a := sub_pos.mpr hab_lt
    set c₁ : ℝ := Real.exp (t * a) / (b - a)
    set c₂ : ℝ := Real.exp (t * b) / (b - a)
    have hexp_int : Integrable (fun ω ↦ Real.exp (t * X ω)) μ :=
      integrable_exp_mul_of_mem_Icc hXm.aemeasurable hX_icc
    have hrhs_int : Integrable
        (fun ω ↦ c₁ * (b - X ω) + c₂ * (X ω - a)) μ :=
      ((integrable_const b).sub hX_int).const_mul c₁ |>.add
        ((hX_int.sub (integrable_const a)).const_mul c₂)
    have hpt : (fun ω ↦ Real.exp (t * X ω)) ≤ᵐ[μ]
        fun ω ↦ c₁ * (b - X ω) + c₂ * (X ω - a) := by
      filter_upwards [hX_icc] with ω h
      refine (exp_mul_le_linear_interp_of_mem_Icc hab_lt t h).trans_eq ?_
      dsimp [c₁, c₂]; ring
    have hce_mono := condExp_mono (m := m) hexp_int hrhs_int hpt
    have hce_add := condExp_add (((integrable_const b).sub hX_int).const_mul c₁)
      ((hX_int.sub (integrable_const a)).const_mul c₂) m
    have hce_smul1 := condExp_smul (μ := μ) (m₀ := m0) c₁ (fun ω ↦ b - X ω) m
    have hce_smul2 := condExp_smul (μ := μ) (m₀ := m0) c₂ (fun ω ↦ X ω - a) m
    have hce_sub1 := condExp_sub (integrable_const b) hX_int m
    have hce_sub2 := condExp_sub hX_int (integrable_const a) m
    have hbound := twoPoint_mgf_le_hoeffding hab_lt ha_le hb_ge t
    filter_upwards [hce_mono, hce_add, hce_smul1, hce_smul2, hce_sub1, hce_sub2, hX_zero] with
      ω h1 h2 h3 h4 h5 h6 h7
    change μ[fun x ↦ c₁ * (b - X x) + c₂ * (X x - a) | m] ω =
      μ[fun x ↦ c₁ * (b - X x) | m] ω + μ[fun x ↦ c₂ * (X x - a) | m] ω at h2
    change μ[fun x ↦ b - X x | m] ω = μ[fun _ : Ω ↦ b | m] ω - μ[X | m] ω at h5
    change μ[fun x ↦ X x - a | m] ω = μ[X | m] ω - μ[fun _ : Ω ↦ a | m] ω at h6
    change μ[fun ω ↦ c₁ * (b - X ω) | m] ω = c₁ * μ[fun ω ↦ b - X ω | m] ω at h3
    change μ[fun ω ↦ c₂ * (X ω - a) | m] ω = c₂ * μ[fun ω ↦ X ω - a | m] ω at h4
    rw [h2, h3, h4, h5, h6, condExp_const hm b, condExp_const hm a] at h1
    change μ[X | m] ω = 0 at h7
    rw [h7] at h1
    have halg : c₁ * (b - 0) + c₂ * (0 - a) =
        (b / (b - a)) * Real.exp (t * a) + (-a / (b - a)) * Real.exp (t * b) := by
      dsimp [c₁, c₂]; ring
    linarith

end ConditionalHoeffding

/-! ### 3. Self-Normalized Vector Martingale and Independent-Sample Concentration -/

section SelfNormalizedConcentration

private def dyadicRatApprox (N : ℕ) (r : ℝ) : ℚ :=
  (⌊r * (2 : ℝ) ^ N⌋ : ℚ) / (2 : ℚ) ^ N

private lemma measurable_dyadicRatApprox (N : ℕ) : Measurable (dyadicRatApprox N) := by
  have h1 : Measurable (fun r : ℝ ↦ ⌊r * (2 : ℝ) ^ N⌋) :=
    Int.measurable_floor.comp (measurable_id.mul measurable_const)
  exact @Measurable.comp ℝ ℤ ℚ _ _ _ (fun n : ℤ ↦ (n : ℚ) / (2 : ℚ) ^ N) _
    Measurable.of_discrete h1

private lemma tendsto_dyadicRatApprox (r : ℝ) :
    Tendsto (fun N : ℕ ↦ (dyadicRatApprox N r : ℝ)) atTop (𝓝 r) := by
  have hbound (N : ℕ) :
      r - ((1 / 2 : ℝ) ^ N) ≤ (dyadicRatApprox N r : ℝ) ∧ (dyadicRatApprox N r : ℝ) ≤ r := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hcast : (dyadicRatApprox N r : ℝ) = (⌊r * (2 : ℝ) ^ N⌋ : ℝ) / (2 : ℝ) ^ N := by
      simp [dyadicRatApprox]
    rw [hcast]
    constructor
    · have h1 : r * (2 : ℝ) ^ N - 1 < (⌊r * (2 : ℝ) ^ N⌋ : ℝ) := Int.sub_one_lt_floor _
      have h2 : (1 / 2 : ℝ) ^ N * (2 : ℝ) ^ N = 1 := by
        rw [← mul_pow]; norm_num
      have h3 : (r - (1 / 2 : ℝ) ^ N) * (2 : ℝ) ^ N ≤ (⌊r * (2 : ℝ) ^ N⌋ : ℝ) := by linarith
      exact (le_div_iff₀ h2pos).mpr h3
    · rw [div_le_iff₀ h2pos]
      exact Int.floor_le _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun N : ℕ ↦ r - (1 / 2 : ℝ) ^ N) (h := fun _ : ℕ ↦ r) ?_ tendsto_const_nhds
    (fun N ↦ (hbound N).1) (fun N ↦ (hbound N).2)
  simpa using tendsto_const_nhds.sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1))

private lemma setLIntegral_exp_mul_sub_half_sq_le_of_condExp_le
    {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ m0) {u η : Ω → ℝ} (hum : Measurable[m] u) (hηm : Measurable η)
    {R : ℝ}
    (hsub : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * η ω)) μ ∧
      μ[fun ω ↦ Real.exp (t * η ω) | m] ≤ᵐ[μ] fun _ ↦ Real.exp (R ^ 2 * t ^ 2 / 2))
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp (u ω * η ω - R ^ 2 * u ω ^ 2 / 2)) ∂μ ≤ μ A := by
  have hrat_set (q : ℚ) {B : Set Ω} (hB : MeasurableSet[m] B) :
      ∫⁻ ω in B, ENNReal.ofReal
        (Real.exp ((q : ℝ) * η ω - R ^ 2 * (q : ℝ) ^ 2 / 2)) ∂μ ≤ μ B := by
    have hint := (hsub (q : ℝ)).1
    have hce := (hsub (q : ℝ)).2
    have hset_int : ∫ ω in B, Real.exp ((q : ℝ) * η ω) ∂μ ≤
        μ.real B * Real.exp (R ^ 2 * (q : ℝ) ^ 2 / 2) := by
      rw [← setIntegral_condExp hm hint hB]
      calc ∫ ω in B, (μ[fun ω ↦ Real.exp ((q : ℝ) * η ω) | m]) ω ∂μ
          ≤ ∫ _ in B, Real.exp (R ^ 2 * (q : ℝ) ^ 2 / 2) ∂μ :=
            setIntegral_mono_ae (integrable_condExp.integrableOn)
              ((integrable_const _).integrableOn) hce
        _ = μ.real B * Real.exp (R ^ 2 * (q : ℝ) ^ 2 / 2) := by
            simp [smul_eq_mul]
    have hscale : ∫ ω in B, Real.exp ((q : ℝ) * η ω - R ^ 2 * (q : ℝ) ^ 2 / 2) ∂μ ≤ μ.real B := by
      have hfactor : (fun ω ↦ Real.exp ((q : ℝ) * η ω - R ^ 2 * (q : ℝ) ^ 2 / 2)) =
          fun ω ↦ Real.exp (-(R ^ 2 * (q : ℝ) ^ 2 / 2)) * Real.exp ((q : ℝ) * η ω) := by
        ext ω; rw [sub_eq_add_neg, add_comm, Real.exp_add]
      rw [hfactor, integral_const_mul]
      calc Real.exp (-(R ^ 2 * (q : ℝ) ^ 2 / 2)) * ∫ ω in B, Real.exp ((q : ℝ) * η ω) ∂μ
          ≤ Real.exp (-(R ^ 2 * (q : ℝ) ^ 2 / 2)) *
              (μ.real B * Real.exp (R ^ 2 * (q : ℝ) ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hset_int (Real.exp_pos _).le
        _ = μ.real B * (Real.exp (-(R ^ 2 * (q : ℝ) ^ 2 / 2)) *
              Real.exp (R ^ 2 * (q : ℝ) ^ 2 / 2)) := by ring
        _ = μ.real B := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hint_on : IntegrableOn
        (fun ω ↦ Real.exp ((q : ℝ) * η ω - R ^ 2 * (q : ℝ) ^ 2 / 2)) B μ := by
      have hfactor : (fun ω ↦ Real.exp ((q : ℝ) * η ω - R ^ 2 * (q : ℝ) ^ 2 / 2)) =
          fun ω ↦ Real.exp (-(R ^ 2 * (q : ℝ) ^ 2 / 2)) * Real.exp ((q : ℝ) * η ω) := by
        ext ω; rw [sub_eq_add_neg, add_comm, Real.exp_add]
      rw [hfactor]
      exact (hint.const_mul _).integrableOn
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ← MeasureTheory.ofReal_measureReal (measure_ne_top μ B)]
    exact ENNReal.ofReal_le_ofReal hscale
  have happrox_le (N : ℕ) :
      ∫⁻ ω in A, ENNReal.ofReal
        (Real.exp ((dyadicRatApprox N (u ω) : ℝ) * η ω -
          R ^ 2 * (dyadicRatApprox N (u ω) : ℝ) ^ 2 / 2)) ∂μ ≤ μ A := by
    let φ : Ω → ℚ := fun ω ↦ dyadicRatApprox N (u ω)
    have hφm : Measurable[m] φ := (measurable_dyadicRatApprox N).comp hum
    let B : ℚ → Set Ω := fun q ↦ A ∩ φ ⁻¹' {q}
    have hBm : ∀ q, MeasurableSet[m] (B q) := fun q ↦
      hA.inter (hφm (MeasurableSet.of_discrete))
    have hBm0 : ∀ q, MeasurableSet (B q) := fun q ↦ hm _ (hBm q)
    have hdisj : Pairwise (fun q₁ q₂ ↦ Disjoint (B q₁) (B q₂)) := fun q₁ q₂ hne ↦ by
      dsimp only
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hunion : (⋃ q : ℚ, B q) = A := by
      ext ω
      simp only [B, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hAω, _⟩ ↦ hAω, fun hAω ↦ ⟨φ ω, hAω, rfl⟩⟩
    nth_rw 1 [← hunion]
    rw [lintegral_iUnion hBm0 hdisj]
    calc ∑' q : ℚ, ∫⁻ ω in B q, ENNReal.ofReal
          (Real.exp ((dyadicRatApprox N (u ω) : ℝ) * η ω -
            R ^ 2 * (dyadicRatApprox N (u ω) : ℝ) ^ 2 / 2)) ∂μ
        = ∑' q : ℚ, ∫⁻ ω in B q, ENNReal.ofReal
            (Real.exp ((q : ℝ) * η ω - R ^ 2 * (q : ℝ) ^ 2 / 2)) ∂μ := by
          refine tsum_congr fun q ↦ setLIntegral_congr_fun (hBm0 q) fun ω hω ↦ ?_
          have hq : dyadicRatApprox N (u ω) = q := hω.2
          simp [hq]
      _ ≤ ∑' q : ℚ, μ (B q) := tsum_le_tsum fun q ↦ hrat_set q (hBm q)
      _ = μ (⋃ q : ℚ, B q) := (measure_iUnion hdisj hBm0).symm
      _ = μ A := by rw [hunion]
  have hmeas_approx (N : ℕ) :
      Measurable (fun ω ↦ ENNReal.ofReal
        (Real.exp ((dyadicRatApprox N (u ω) : ℝ) * η ω -
          R ^ 2 * (dyadicRatApprox N (u ω) : ℝ) ^ 2 / 2))) := by
    have hφ : Measurable (fun ω ↦ (dyadicRatApprox N (u ω) : ℝ)) :=
      Measurable.of_discrete.comp ((measurable_dyadicRatApprox N).comp (hum.mono hm le_rfl))
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp
        ((hφ.mul hηm).sub ((measurable_const.mul (hφ.pow_const 2)).div_const 2)))
  have hlim (ω : Ω) :
      Tendsto (fun N : ℕ ↦ ENNReal.ofReal
        (Real.exp ((dyadicRatApprox N (u ω) : ℝ) * η ω -
          R ^ 2 * (dyadicRatApprox N (u ω) : ℝ) ^ 2 / 2))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (u ω * η ω - R ^ 2 * u ω ^ 2 / 2)))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp ?_)
    have ht := tendsto_dyadicRatApprox (u ω)
    exact (ht.mul_const (η ω)).sub ((tendsto_const_nhds.mul (ht.pow 2)).div_const 2)
  have hfatou :
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (u ω * η ω - R ^ 2 * u ω ^ 2 / 2)) ∂μ ≤
        liminf (fun N : ℕ ↦ ∫⁻ ω in A, ENNReal.ofReal
          (Real.exp ((dyadicRatApprox N (u ω) : ℝ) * η ω -
            R ^ 2 * (dyadicRatApprox N (u ω) : ℝ) ^ 2 / 2)) ∂μ) atTop := by
    have heq : (fun ω ↦ ENNReal.ofReal (Real.exp (u ω * η ω - R ^ 2 * u ω ^ 2 / 2))) =
        fun ω ↦ liminf (fun N : ℕ ↦ ENNReal.ofReal
          (Real.exp ((dyadicRatApprox N (u ω) : ℝ) * η ω -
            R ^ 2 * (dyadicRatApprox N (u ω) : ℝ) ^ 2 / 2))) atTop :=
      funext fun ω ↦ (hlim ω).liminf_eq.symm
    rw [heq]
    exact lintegral_liminf_le hmeas_approx
  refine hfatou.trans (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
  obtain ⟨N, hN⟩ := (hb.and (Eventually.of_forall happrox_le)).exists
  exact hN.1.trans hN.2

private lemma lintegral_mul_exp_sub_half_sq_le_of_condExp_le
    {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ m0) {M u η : Ω → ℝ}
    (hMm : Measurable[m] M) (hM0 : ∀ ω, 0 ≤ M ω)
    (hum : Measurable[m] u) (hηm : Measurable η)
    {R : ℝ}
    (hsub : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * η ω)) μ ∧
      μ[fun ω ↦ Real.exp (t * η ω) | m] ≤ᵐ[μ] fun _ ↦ Real.exp (R ^ 2 * t ^ 2 / 2)) :
    ∫⁻ ω, ENNReal.ofReal (M ω * Real.exp (u ω * η ω - R ^ 2 * u ω ^ 2 / 2)) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal (M ω) ∂μ := by
  let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (M ω)
  let g : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (u ω * η ω - R ^ 2 * u ω ^ 2 / 2))
  have hfm : Measurable[m] f := ENNReal.measurable_ofReal.comp hMm
  have hgm : Measurable g :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((hum.mono hm le_rfl).mul hηm).sub
        ((measurable_const.mul ((hum.mono hm le_rfl).pow_const 2)).div_const 2)))
  have hprod : (fun ω ↦ ENNReal.ofReal (M ω * Real.exp (u ω * η ω - R ^ 2 * u ω ^ 2 / 2))) =
      fun ω ↦ f ω * g ω := by
    ext ω; exact ENNReal.ofReal_mul (hM0 ω)
  rw [hprod]
  let m_inst : MeasurableSpace Ω := m
  let s : ℕ → @SimpleFunc Ω m_inst ℝ≥0∞ := @SimpleFunc.eapprox Ω m_inst f
  have hsup : (⨆ k, (s k : Ω → ℝ≥0∞)) = f := by
    ext ω
    rw [iSup_apply]
    exact SimpleFunc.iSup_eapprox_apply hfm ω
  have hsup_mul : (fun ω ↦ f ω * g ω) = fun ω ↦ ⨆ k, (s k ω) * g ω := by
    ext ω
    rw [← hsup]
    simp only [iSup_apply, ENNReal.iSup_mul]
  rw [hsup_mul, lintegral_iSup]
  · refine iSup_le fun k ↦ ?_
    have hsk : ∫⁻ ω, (s k ω) * g ω ∂μ ≤ ∫⁻ ω, s k ω ∂μ := by
      refine SimpleFunc.induction ?_ ?_ (s k)
      · intro c A hA
        have hA0 : MeasurableSet[m0] A := hm A hA
        have h1 : (fun ω ↦ (SimpleFunc.piecewise A hA (SimpleFunc.const Ω c)
            (SimpleFunc.const Ω 0)) ω * g ω) = A.indicator (fun ω ↦ c * g ω) := by
          ext ω; by_cases hω : ω ∈ A <;> simp [hω]
        have h2 : (fun ω ↦ (SimpleFunc.piecewise A hA (SimpleFunc.const Ω c)
            (SimpleFunc.const Ω 0)) ω) = A.indicator (fun _ ↦ c) := by
          ext ω; by_cases hω : ω ∈ A <;> simp [hω]
        rw [h1, h2, lintegral_indicator hA0, lintegral_indicator hA0,
          lintegral_const_mul _ hgm, lintegral_const, Measure.restrict_apply_univ]
        exact mul_le_mul_of_nonneg_left
          (setLIntegral_exp_mul_sub_half_sq_le_of_condExp_le hm hum hηm hsub hA) bot_le
      · intro φ₁ φ₂ _ h1 h2
        have hadd : (fun ω ↦ (φ₁ + φ₂) ω * g ω) =
            fun ω ↦ φ₁ ω * g ω + φ₂ ω * g ω := by
          ext ω; simp [add_mul]
        have hφ1m : Measurable[m0] (φ₁ : Ω → ℝ≥0∞) := φ₁.measurable.mono hm le_rfl
        have hφ1g : Measurable[m0] (fun ω ↦ φ₁ ω * g ω) := hφ1m.mul hgm
        rw [hadd, lintegral_add_left hφ1g (fun ω ↦ φ₂ ω * g ω)]
        simp only [FunLike.coe_add, Pi.add_apply]
        rw [lintegral_add_left hφ1m (φ₂ : Ω → ℝ≥0∞)]
        exact add_le_add h1 h2
    exact hsk.trans (lintegral_mono fun ω ↦ by
      change (s k) ω ≤ f ω
      rw [← hsup, iSup_apply]; exact le_iSup (fun j ↦ s j ω) k)
  · intro k
    exact ((s k).measurable.mono hm le_rfl).mul hgm
  · intro k₁ k₂ hle ω
    exact mul_le_mul_of_nonneg_right (SimpleFunc.monotone_eapprox f hle ω) bot_le

private lemma lintegral_selfNormalized_martingale_le_one
    {Ω ι : Type*} {m0 : MeasurableSpace Ω} [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0}
    {x : ℕ → Ω → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → ℝ}
    (hx_adap : StronglyAdapted ℱ x) (hξ_adap : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    {R : ℝ}
    (hsub : ∀ k : ℕ, ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * ξ k ω)) μ ∧
      μ[fun ω ↦ Real.exp (t * ξ k ω) | ℱ k] ≤ᵐ[μ] fun _ ↦ Real.exp (R ^ 2 * t ^ 2 / 2))
    (z : EuclideanSpace ℝ ι) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
      (⟪z, ∑ k ∈ Finset.range n, ξ k ω • x k ω⟫_ℝ -
        (R ^ 2 / 2) * ∑ k ∈ Finset.range n, ⟪z, x k ω⟫_ℝ ^ 2)) ∂μ ≤ 1 := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let M : Ω → ℝ := fun ω ↦ Real.exp
      (⟪z, ∑ k ∈ Finset.range n, ξ k ω • x k ω⟫_ℝ -
        (R ^ 2 / 2) * ∑ k ∈ Finset.range n, ⟪z, x k ω⟫_ℝ ^ 2)
    let u : Ω → ℝ := fun ω ↦ ⟪z, x n ω⟫_ℝ
    have hMm : Measurable[ℱ n] M := by
      have hsmul : ∀ {f : Ω → ℝ} {g : Ω → EuclideanSpace ℝ ι},
          @Measurable _ _ (ℱ n) _ f → @Measurable _ _ (ℱ n) _ g →
          @Measurable _ _ (ℱ n) _ (fun ω ↦ f ω • g ω) := fun hf hg ↦ hf.smul hg
      have hsum1 : Measurable[ℱ n]
          (fun ω ↦ ∑ k ∈ Finset.range n, ξ k ω • x k ω) := by
        refine Finset.measurable_fun_sum (m := ℱ n) _ fun k hk ↦ ?_
        have hkn : k < n := Finset.mem_range.mp hk
        have hξk : Measurable[ℱ n] (ξ k) := (hξ_adap k).measurable.mono (ℱ.mono hkn) le_rfl
        have hxk : Measurable[ℱ n] (x k) := (hx_adap k).measurable.mono (ℱ.mono hkn.le) le_rfl
        exact hsmul hξk hxk
      have hsum2 : Measurable[ℱ n] (fun ω ↦ ∑ k ∈ Finset.range n, ⟪z, x k ω⟫_ℝ ^ 2) := by
        refine Finset.measurable_fun_sum (m := ℱ n) _ fun k hk ↦ ?_
        have hkn : k ≤ n := (Finset.mem_range.mp hk).le
        have hxk : Measurable[ℱ n] (x k) := (hx_adap k).measurable.mono (ℱ.mono hkn) le_rfl
        exact (measurable_inner_euclideanSpace measurable_const hxk).pow_const 2
      exact Real.measurable_exp.comp
        ((measurable_inner_euclideanSpace measurable_const hsum1).sub
          (measurable_const.mul hsum2))
    have hum : Measurable[ℱ n] u :=
      measurable_inner_euclideanSpace measurable_const (hx_adap n).measurable
    have hξm : Measurable (ξ n) := ((hξ_adap n).mono (ℱ.le (n + 1))).measurable
    have hsplit : (fun ω ↦ ENNReal.ofReal (Real.exp
        (⟪z, ∑ k ∈ Finset.range (n + 1), ξ k ω • x k ω⟫_ℝ -
          (R ^ 2 / 2) * ∑ k ∈ Finset.range (n + 1), ⟪z, x k ω⟫_ℝ ^ 2))) =
        fun ω ↦ ENNReal.ofReal (M ω * Real.exp (u ω * ξ n ω - R ^ 2 * u ω ^ 2 / 2)) := by
      ext ω
      congr 1
      dsimp only [M, u]
      rw [← Real.exp_add]
      congr 1
      rw [Finset.sum_range_succ, Finset.sum_range_succ, inner_add_right, inner_smul_right]
      ring
    rw [hsplit]
    exact (lintegral_mul_exp_sub_half_sq_le_of_condExp_le (ℱ.le n) hMm
      (fun ω ↦ (Real.exp_pos _).le) hum hξm (hsub n)).trans ih

private lemma measureReal_selfNormalized_le_of_lintegral_le_one
    {Ω ι : Type*} {m0 : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V₀ : Matrix ι ι ℝ} (hV₀ : V₀.PosDef)
    {R : ℝ} (hR : 0 < R)
    {S : Ω → EuclideanSpace ℝ ι} {H : Ω → Matrix ι ι ℝ}
    (hSm : Measurable S) (hHm : ∀ i j, Measurable (fun ω ↦ H ω i j))
    (hH_psd : ∀ ω, (H ω).PosSemidef)
    (hmix : ∀ z : EuclideanSpace ℝ ι,
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (⟪z, S ω⟫_ℝ - (R ^ 2 / 2) * ⟪z, (H ω).toEuclideanLin z⟫_ℝ)) ∂μ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | Real.sqrt (2 * Real.log
        ((((V₀ + H ω).det / V₀.det) ^ (1 / 2 : ℝ)) / δ)) <
      (1 / R) * Matrix.weightedNorm (V₀ + H ω)⁻¹ (S ω)} ≤ δ := by
  let ν : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 V₀⁻¹
  let Φ : Ω → EuclideanSpace ℝ ι → ℝ := fun ω z ↦
    Real.exp (⟪z, (1 / R) • S ω⟫_ℝ - (1 / 2 : ℝ) * ⟪z, (H ω).toEuclideanLin z⟫_ℝ)
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    have h1 : Measurable (fun p : Ω × EuclideanSpace ℝ ι ↦
        ⟪p.2, (1 / R) • S p.1⟫_ℝ) :=
      measurable_inner_euclideanSpace measurable_snd
        (Measurable.const_smul (hSm.comp measurable_fst) (1 / R))
    have h2 : Measurable (fun p : Ω × EuclideanSpace ℝ ι ↦
        (1 / 2 : ℝ) * ⟪p.2, (H p.1).toEuclideanLin p.2⟫_ℝ) := by
      have hlin : Measurable (fun p : Ω × EuclideanSpace ℝ ι ↦
          (H p.1).toEuclideanLin p.2) := by
        have happly (p : Ω × EuclideanSpace ℝ ι) :
            (H p.1).toEuclideanLin p.2 =
              WithLp.toLp 2 (fun i ↦ ∑ j, H p.1 i j * p.2.ofLp j) := by
          ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        simp_rw [happly]
        refine measurable_toLp_euclideanSpace fun i ↦ Finset.measurable_fun_sum _ fun j _ ↦ ?_
        exact ((hHm i j).comp measurable_fst).mul
          ((measurable_euclideanSpace_apply measurable_snd j))
      exact measurable_const.mul (measurable_inner_euclideanSpace measurable_snd hlin)
    exact Real.measurable_exp.comp (h1.sub h2)
  have hinner_ν (ω : Ω) :
      ∫⁻ z, ENNReal.ofReal (Φ ω z) ∂ν =
        ENNReal.ofReal ((V₀.det / (V₀ + H ω).det) ^ (1 / 2 : ℝ) *
          Real.exp ((1 / 2 : ℝ) *
            Matrix.weightedNorm (V₀ + H ω)⁻¹ ((1 / R) • S ω) ^ 2)) := by
    have hint_z : Integrable (Φ ω) ν := by
      have hint0 : Integrable (fun z : EuclideanSpace ℝ ι ↦
          Real.exp (⟪z, (1 / R) • S ω⟫_ℝ)) ν :=
        integrable_exp_inner_multivariateGaussian hV₀.inv.posSemidef ((1 / R) • S ω)
      refine hint0.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      have hpsd : 0 ≤ ⟪z, (H ω).toEuclideanLin z⟫_ℝ := by
        have hdot : ⟪z, (H ω).toEuclideanLin z⟫_ℝ = z.ofLp ⬝ᵥ (H ω) *ᵥ z.ofLp := by
          simpa using Matrix.inner_toEuclideanCLM (H ω) z z
        rw [hdot]
        simpa using (hH_psd ω).dotProduct_mulVec_nonneg z.ofLp
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint_z (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      integral_exp_inner_sub_half_quadForm_multivariateGaussian hV₀ (hH_psd ω) ((1 / R) • S ω)]
  have houter_le_one : ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (Φ ω z) ∂ν ∂μ ≤ 1 := by
    rw [lintegral_lintegral_swap (f := fun ω z ↦ ENNReal.ofReal (Φ ω z))
      (ENNReal.measurable_ofReal.comp hΦ_meas).aemeasurable]
    calc ∫⁻ z, ∫⁻ ω, ENNReal.ofReal (Φ ω z) ∂μ ∂ν
        ≤ ∫⁻ _ : EuclideanSpace ℝ ι, (1 : ℝ≥0∞) ∂ν := by
          refine lintegral_mono fun z ↦ ?_
          have heq : (fun ω ↦ ENNReal.ofReal (Φ ω z)) =
              fun ω ↦ ENNReal.ofReal (Real.exp
                (⟪(1 / R) • z, S ω⟫_ℝ -
                  (R ^ 2 / 2) * ⟪(1 / R) • z, (H ω).toEuclideanLin ((1 / R) • z)⟫_ℝ)) := by
            ext ω
            congr 1
            dsimp only [Φ]
            congr 1
            rw [inner_smul_right, inner_smul_left, map_smul, inner_smul_left, inner_smul_right,
              conj_trivial]
            field_simp [hR.ne']
          rw [heq]
          exact hmix ((1 / R) • z)
      _ = 1 := by simp [ν]
  let bad : Set Ω := {ω | Real.sqrt (2 * Real.log
      ((((V₀ + H ω).det / V₀.det) ^ (1 / 2 : ℝ)) / δ)) <
    (1 / R) * Matrix.weightedNorm (V₀ + H ω)⁻¹ (S ω)}
  have hsub_set : bad ⊆
      {ω | ENNReal.ofReal (1 / δ) ≤ ∫⁻ z, ENNReal.ofReal (Φ ω z) ∂ν} := by
    intro ω hω
    simp only [bad, Set.mem_ofPred_eq] at hω
    simp only [Set.mem_ofPred_eq]
    rw [hinner_ν ω]
    have hVH : (V₀ + H ω).PosDef := hV₀.add_posSemidef (hH_psd ω)
    have hdet_le : V₀.det ≤ (V₀ + H ω).det :=
      hV₀.posSemidef.det_le_det_add (hH_psd ω)
    have hratio_ge : 1 ≤ ((V₀ + H ω).det / V₀.det) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow ((one_le_div hV₀.det_pos).mpr hdet_le) (by norm_num)
    have hratio_pos : 0 < ((V₀ + H ω).det / V₀.det) ^ (1 / 2 : ℝ) :=
      zero_lt_one.trans_le hratio_ge
    have hlog_pos : 0 < 2 * Real.log ((((V₀ + H ω).det / V₀.det) ^ (1 / 2 : ℝ)) / δ) := by
      have harg_gt : 1 < (((V₀ + H ω).det / V₀.det) ^ (1 / 2 : ℝ)) / δ :=
        (one_lt_div hδ).mpr (hδ1.trans_le hratio_ge)
      exact mul_pos zero_lt_two (Real.log_pos harg_gt)
    have hnorm_nonneg : 0 ≤ (1 / R) * Matrix.weightedNorm (V₀ + H ω)⁻¹ (S ω) :=
      mul_nonneg (by positivity) (Matrix.weightedNorm_nonneg _ _)
    have hsq : 2 * Real.log ((((V₀ + H ω).det / V₀.det) ^ (1 / 2 : ℝ)) / δ) <
        ((1 / R) * Matrix.weightedNorm (V₀ + H ω)⁻¹ (S ω)) ^ 2 := by
      rw [← Real.sq_sqrt hlog_pos.le]
      exact pow_lt_pow_left₀ hω (Real.sqrt_nonneg _) (by norm_num)
    have hwnorm_smul : Matrix.weightedNorm (V₀ + H ω)⁻¹ ((1 / R) • S ω) =
        (1 / R) * Matrix.weightedNorm (V₀ + H ω)⁻¹ (S ω) := by
      rw [Matrix.weightedNorm_smul, abs_of_pos (one_div_pos.mpr hR)]
    have hexp_ge : 1 / δ ≤
        (V₀.det / (V₀ + H ω).det) ^ (1 / 2 : ℝ) *
          Real.exp ((1 / 2 : ℝ) *
            Matrix.weightedNorm (V₀ + H ω)⁻¹ ((1 / R) • S ω) ^ 2) := by
      rw [hwnorm_smul]
      have hexp_gt : (((V₀ + H ω).det / V₀.det) ^ (1 / 2 : ℝ)) / δ <
          Real.exp ((1 / 2 : ℝ) *
            ((1 / R) * Matrix.weightedNorm (V₀ + H ω)⁻¹ (S ω)) ^ 2) := by
        rw [← Real.exp_log (div_pos hratio_pos hδ), Real.exp_lt_exp]
        linarith
      have hinv_rpow : (V₀.det / (V₀ + H ω).det) ^ (1 / 2 : ℝ) *
          ((V₀ + H ω).det / V₀.det) ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.mul_rpow (div_nonneg hV₀.det_pos.le hVH.det_pos.le)
          (div_nonneg hVH.det_pos.le hV₀.det_pos.le),
          div_mul_div_cancel₀ hVH.det_pos.ne', div_self hV₀.det_pos.ne', Real.one_rpow]
      calc 1 / δ
          = (V₀.det / (V₀ + H ω).det) ^ (1 / 2 : ℝ) *
              ((((V₀ + H ω).det / V₀.det) ^ (1 / 2 : ℝ)) / δ) := by
            rw [← mul_div_assoc, hinv_rpow]
        _ ≤ (V₀.det / (V₀ + H ω).det) ^ (1 / 2 : ℝ) *
              Real.exp ((1 / 2 : ℝ) *
                ((1 / R) * Matrix.weightedNorm (V₀ + H ω)⁻¹ (S ω)) ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_gt.le
              (Real.rpow_nonneg (div_nonneg hV₀.det_pos.le hVH.det_pos.le) _)
    exact ENNReal.ofReal_le_ofReal hexp_ge
  have hmeas_g : Measurable (fun ω ↦ ∫⁻ z, ENNReal.ofReal (Φ ω z) ∂ν) :=
    (ENNReal.measurable_ofReal.comp hΦ_meas).lintegral_prod_right'
  have hmarkov := mul_meas_ge_le_lintegral (μ := μ) hmeas_g (ENNReal.ofReal (1 / δ))
  have hμ_bad : ENNReal.ofReal (1 / δ) * μ bad ≤ 1 :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub_set) bot_le).trans
      (hmarkov.trans houter_le_one)
  have hδ_pos_enn : ENNReal.ofReal (1 / δ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hδ)).ne'
  have hδ_ne_top : ENNReal.ofReal (1 / δ) ≠ ∞ := ENNReal.ofReal_ne_top
  have hμ_le : μ bad ≤ ENNReal.ofReal δ := by
    have hmul := (ENNReal.mul_le_iff_le_inv hδ_pos_enn hδ_ne_top).mp hμ_bad
    rwa [mul_one, ← ENNReal.ofReal_inv_of_pos (one_div_pos.mpr hδ), inv_div, div_one] at hmul
  exact ENNReal.toReal_le_of_le_ofReal hδ.le hμ_le

/-- **Abbasi–Yadkori self-normalized vector martingale concentration (Theorem 1)**: for an
adapted `EuclideanSpace ℝ ι`-valued sequence `x` and conditionally `R`-sub-Gaussian scalar noise
sequence `ξ` (`R > 0`, `ξ_k` measurable w.r.t. `ℱ_{k+1}`), with probability at least `1 - δ`,
the self-normalized sum `S_n = ∑_{k < n} ξ_k x_k` and Gram matrix
`V_n = V_0 + ∑_{k < n} x_k x_kᵀ` satisfy
`weightedNorm V_n⁻¹ S_n ≤ R * √(2 * log (√(det V_n / det V_0) / δ))`. -/
theorem measureReal_weightedNorm_inv_selfNormalized_le_of_martingale
    {Ω ι : Type*} {m0 : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0}
    {x : ℕ → Ω → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → ℝ}
    (hx_adap : StronglyAdapted ℱ x) (hξ_adap : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    {R : ℝ} (hR : 0 < R)
    (hsub : ∀ k : ℕ, ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * ξ k ω)) μ ∧
      μ[fun ω ↦ Real.exp (t * ξ k ω) | ℱ k] ≤ᵐ[μ] fun _ ↦ Real.exp (R ^ 2 * t ^ 2 / 2))
    {V₀ : Matrix ι ι ℝ} (hV₀ : V₀.PosDef)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω |
      let S := ∑ k ∈ Finset.range n, ξ k ω • x k ω
      let V := V₀ + ∑ k ∈ Finset.range n, Matrix.vecMulVec (x k ω).ofLp (x k ω).ofLp
      Matrix.weightedNorm V⁻¹ S ≤
        R * Real.sqrt (2 * Real.log (((V.det / V₀.det) ^ (1 / 2 : ℝ)) / δ))} := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact (sub_nonpos.mpr hδ1).trans measureReal_nonneg
  let S : Ω → EuclideanSpace ℝ ι := fun ω ↦ ∑ k ∈ Finset.range n, ξ k ω • x k ω
  let H : Ω → Matrix ι ι ℝ := fun ω ↦
    ∑ k ∈ Finset.range n, Matrix.vecMulVec (x k ω).ofLp (x k ω).ofLp
  have hSm : Measurable S := Finset.measurable_fun_sum _ fun k _ ↦
    ((hξ_adap k).mono (ℱ.le (k + 1))).measurable.smul
      ((hx_adap k).mono (ℱ.le k)).measurable
  have hHm : ∀ i j, Measurable (fun ω ↦ H ω i j) := fun i j ↦ by
    simp only [H, Matrix.sum_apply, Matrix.vecMulVec_apply]
    refine Finset.measurable_fun_sum _ fun k _ ↦ ?_
    exact (measurable_euclideanSpace_apply ((hx_adap k).mono (ℱ.le k)).measurable i).mul
      (measurable_euclideanSpace_apply ((hx_adap k).mono (ℱ.le k)).measurable j)
  have hH_psd : ∀ ω, (H ω).PosSemidef := fun ω ↦
    Matrix.posSemidef_sum _ fun k _ ↦ Matrix.posSemidef_vecMulVec_self_star _
  have hquad_H (z : EuclideanSpace ℝ ι) (ω : Ω) :
      ⟪z, (H ω).toEuclideanLin z⟫_ℝ = ∑ k ∈ Finset.range n, ⟪z, x k ω⟫_ℝ ^ 2 := by
    have hdot : ⟪z, (H ω).toEuclideanLin z⟫_ℝ = z.ofLp ⬝ᵥ (H ω) *ᵥ z.ofLp := by
      simpa using Matrix.inner_toEuclideanCLM (H ω) z z
    rw [hdot]
    simp only [H, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hzk : ⟪z, x k ω⟫_ℝ = z.ofLp ⬝ᵥ (x k ω).ofLp := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hzk, sq]
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hmix (z : EuclideanSpace ℝ ι) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (⟪z, S ω⟫_ℝ - (R ^ 2 / 2) * ⟪z, (H ω).toEuclideanLin z⟫_ℝ)) ∂μ ≤ 1 := by
    simp_rw [hquad_H z]
    exact lintegral_selfNormalized_martingale_le_one hx_adap hξ_adap hsub z n
  have hbad := measureReal_selfNormalized_le_of_lintegral_le_one hV₀ hR hSm hHm hH_psd hmix hδ hδ1
  have hcompl :
      {ω | Matrix.weightedNorm (V₀ + H ω)⁻¹ (S ω) ≤
          R * Real.sqrt (2 * Real.log ((((V₀ + H ω).det / V₀.det) ^ (1 / 2 : ℝ)) / δ))} =
        {ω | Real.sqrt (2 * Real.log ((((V₀ + H ω).det / V₀.det) ^ (1 / 2 : ℝ)) / δ)) <
          (1 / R) * Matrix.weightedNorm (V₀ + H ω)⁻¹ (S ω)}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt, one_div, inv_mul_le_iff₀ hR]
  have hmeas_bad : MeasurableSet
      {ω | Real.sqrt (2 * Real.log ((((V₀ + H ω).det / V₀.det) ^ (1 / 2 : ℝ)) / δ)) <
        (1 / R) * Matrix.weightedNorm (V₀ + H ω)⁻¹ (S ω)} := by
    have hVHm : ∀ i j, Measurable (fun ω ↦ (V₀ + H ω) i j) := fun i j ↦
      measurable_const.add (hHm i j)
    refine measurableSet_lt
      (Measurable.sqrt (measurable_const.mul (Real.measurable_log.comp ?_)))
      (measurable_const.mul ?_)
    · exact (((measurable_matrix_det hVHm).div_const _).pow_const _).div_const _
    · have hlin : Measurable (fun ω ↦ (V₀ + H ω)⁻¹.toEuclideanLin (S ω)) := by
        have happly (ω : Ω) : (V₀ + H ω)⁻¹.toEuclideanLin (S ω) =
            WithLp.toLp 2 (fun i ↦ ∑ j, (V₀ + H ω)⁻¹ i j * (S ω).ofLp j) := by
          ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        simp_rw [happly]
        refine measurable_toLp_euclideanSpace fun i ↦ Finset.measurable_fun_sum _ fun j _ ↦ ?_
        exact (measurable_matrix_inv hVHm i j).mul (measurable_euclideanSpace_apply hSm j)
      simp_rw [Matrix.weightedNorm_def]
      exact Measurable.sqrt (measurable_inner_euclideanSpace hSm hlin)
  rw [hcompl, probReal_compl_of_measurableSet hmeas_bad]
  linarith

/-- **Self-normalized vector concentration for independent feature–noise pairs**: for independent
pairs `(x_i, ξ_i)` (`i ∈ s`) with `ξ_i` conditionally `R`-sub-Gaussian given `x_i` (`R > 0`), with
probability at least `1 - δ`, `S = ∑_{i ∈ s} ξ_i x_i` and `V = V_0 + ∑_{i ∈ s} x_i x_iᵀ` satisfy
`weightedNorm V⁻¹ S ≤ R * √(2 * log (√(det V / det V_0) / δ))`. -/
theorem measureReal_weightedNorm_inv_selfNormalized_le_of_iIndepFun
    {Ω ι κ : Type*} {m0 : MeasurableSpace Ω} [Fintype κ] [DecidableEq κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (s : Finset ι)
    {x : ι → Ω → EuclideanSpace ℝ κ} {ξ : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (x i ω, ξ i ω)) μ)
    (hx_meas : ∀ i ∈ s, Measurable (x i)) (hξ_meas : ∀ i ∈ s, Measurable (ξ i))
    {R : ℝ} (hR : 0 < R)
    (hsub : ∀ i ∈ s, ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * ξ i ω)) μ ∧
      μ[fun ω ↦ Real.exp (t * ξ i ω) | MeasurableSpace.comap (x i) inferInstance] ≤ᵐ[μ]
        fun _ ↦ Real.exp (R ^ 2 * t ^ 2 / 2))
    {V₀ : Matrix κ κ ℝ} (hV₀ : V₀.PosDef)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω |
      let S := ∑ i ∈ s, ξ i ω • x i ω
      let V := V₀ + ∑ i ∈ s, Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp
      Matrix.weightedNorm V⁻¹ S ≤
        R * Real.sqrt (2 * Real.log (((V.det / V₀.det) ^ (1 / 2 : ℝ)) / δ))} := by
  classical
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact (sub_nonpos.mpr hδ1).trans measureReal_nonneg
  let S : Ω → EuclideanSpace ℝ κ := fun ω ↦ ∑ i ∈ s, ξ i ω • x i ω
  let H : Ω → Matrix κ κ ℝ := fun ω ↦
    ∑ i ∈ s, Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp
  have hSm : Measurable S := Finset.measurable_fun_sum _ fun i hi ↦
    (hξ_meas i hi).smul (hx_meas i hi)
  have hHm : ∀ a b, Measurable (fun ω ↦ H ω a b) := fun a b ↦ by
    simp only [H, Matrix.sum_apply, Matrix.vecMulVec_apply]
    refine Finset.measurable_fun_sum _ fun i hi ↦ ?_
    exact (measurable_euclideanSpace_apply (hx_meas i hi) a).mul
      (measurable_euclideanSpace_apply (hx_meas i hi) b)
  have hH_psd : ∀ ω, (H ω).PosSemidef := fun ω ↦
    Matrix.posSemidef_sum _ fun i _ ↦ Matrix.posSemidef_vecMulVec_self_star _
  have hquad_H (z : EuclideanSpace ℝ κ) (ω : Ω) :
      ⟪z, (H ω).toEuclideanLin z⟫_ℝ = ∑ i ∈ s, ⟪z, x i ω⟫_ℝ ^ 2 := by
    have hdot : ⟪z, (H ω).toEuclideanLin z⟫_ℝ = z.ofLp ⬝ᵥ (H ω) *ᵥ z.ofLp := by
      simpa using Matrix.inner_toEuclideanCLM (H ω) z z
    rw [hdot]
    simp only [H, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hzi : ⟪z, x i ω⟫_ℝ = z.ofLp ⬝ᵥ (x i ω).ofLp := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hzi, sq]
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hmix (z : EuclideanSpace ℝ κ) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (⟪z, S ω⟫_ℝ - (R ^ 2 / 2) * ⟪z, (H ω).toEuclideanLin z⟫_ℝ)) ∂μ ≤ 1 := by
    let F : s → Ω → ℝ := fun i ω ↦
      Real.exp (⟪z, x i.1 ω⟫_ℝ * ξ i.1 ω - R ^ 2 * ⟪z, x i.1 ω⟫_ℝ ^ 2 / 2)
    have hFm : ∀ i : s, Measurable (F i) := fun i ↦
      Real.measurable_exp.comp
        (((measurable_inner_euclideanSpace measurable_const (hx_meas i.1 i.2)).mul
          (hξ_meas i.1 i.2)).sub
          ((measurable_const.mul
            ((measurable_inner_euclideanSpace measurable_const
              (hx_meas i.1 i.2)).pow_const 2)).div_const 2))
    have hF_indep : iIndepFun F μ := by
      have hcomp := hindep.comp
        (fun (_ : ι) (p : EuclideanSpace ℝ κ × ℝ) ↦
          Real.exp (⟪z, p.1⟫_ℝ * p.2 - R ^ 2 * ⟪z, p.1⟫_ℝ ^ 2 / 2))
        (fun _ ↦ by fun_prop)
      exact hcomp.precomp Subtype.val_injective
    have hF_lint (i : s) : ∫⁻ ω, ENNReal.ofReal (F i ω) ∂μ ≤ 1 := by
      have hm_le : MeasurableSpace.comap (x i.1) inferInstance ≤ m0 :=
        (hx_meas i.1 i.2).comap_le
      have hum : Measurable[MeasurableSpace.comap (x i.1) inferInstance]
          (fun ω ↦ ⟪z, x i.1 ω⟫_ℝ) :=
        (measurable_inner_euclideanSpace measurable_const measurable_id).comp
          (Measurable.of_comap_le le_rfl)
      have h1 := setLIntegral_exp_mul_sub_half_sq_le_of_condExp_le hm_le hum (hξ_meas i.1 i.2)
        (hsub i.1 i.2) MeasurableSet.univ
      simpa [F] using h1
    have hF_int (i : s) : Integrable (F i) μ := by
      refine ⟨(hFm i).aestronglyMeasurable, ?_⟩
      have hnorm : ∀ ω, ‖F i ω‖ₑ = ENNReal.ofReal (F i ω) := fun ω ↦ by
        dsimp [F]
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
      simp_rw [HasFiniteIntegral, hnorm]
      exact (hF_lint i).trans_lt ENNReal.one_lt_top
    have hF_exp_le (i : s) : ∫ ω, F i ω ∂μ ≤ 1 := by
      have h1 : ENNReal.ofReal (∫ ω, F i ω ∂μ) = ∫⁻ ω, ENNReal.ofReal (F i ω) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal (hF_int i) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
        (by rw [h1, ENNReal.ofReal_one]; exact hF_lint i)
    have hprod_eq (ω : Ω) : Real.exp
        (⟪z, S ω⟫_ℝ - (R ^ 2 / 2) * ⟪z, (H ω).toEuclideanLin z⟫_ℝ) =
        ∏ i : s, F i ω := by
      rw [hquad_H z,
        Finset.prod_coe_sort s
          (fun i ↦ Real.exp (⟪z, x i ω⟫_ℝ * ξ i ω - R ^ 2 * ⟪z, x i ω⟫_ℝ ^ 2 / 2)),
        ← Real.exp_sum]
      congr 1
      dsimp only [S]
      rw [inner_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right]; ring
    have hprod_int : Integrable (fun ω ↦ ∏ i : s, F i ω) μ := by
      have hpi : Integrable (fun y : s → ℝ ↦ ∏ i : s, y i) (Measure.pi fun i : s ↦ μ.map (F i)) :=
        Integrable.fintype_prod fun i ↦
          (integrable_map_measure aestronglyMeasurable_id (hFm i).aemeasurable).mpr (hF_int i)
      rw [← hF_indep.map_fun_eq_pi_map (fun i ↦ (hFm i).aemeasurable)] at hpi
      have hmeas_prod : Measurable (fun y : s → ℝ ↦ ∏ i : s, y i) :=
        Finset.measurable_fun_prod _ fun i _ ↦ measurable_pi_apply i
      exact (integrable_map_measure hmeas_prod.aestronglyMeasurable
        (AEMeasurable.of_eval fun i ↦ (hFm i).aemeasurable)).mp hpi
    simp_rw [hprod_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal hprod_int
        (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le),
      hF_indep.integral_fun_prod_eq_prod_integral (fun i ↦ (hF_int i).aestronglyMeasurable)]
    refine ENNReal.ofReal_le_one.mpr ?_
    have hprod_le : ∀ t : Finset s,
        0 ≤ ∏ i ∈ t, ∫ ω, F i ω ∂μ ∧ ∏ i ∈ t, ∫ ω, F i ω ∂μ ≤ 1 := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha]
        have ha0 : 0 ≤ ∫ ω, F a ω ∂μ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
        exact ⟨mul_nonneg ha0 ih.1,
          (mul_le_mul_of_nonneg_left ih.2 ha0).trans (by simpa using hF_exp_le a)⟩
    exact (hprod_le Finset.univ).2
  have hbad := measureReal_selfNormalized_le_of_lintegral_le_one hV₀ hR hSm hHm hH_psd hmix hδ hδ1
  have hcompl :
      {ω | Matrix.weightedNorm (V₀ + H ω)⁻¹ (S ω) ≤
          R * Real.sqrt (2 * Real.log ((((V₀ + H ω).det / V₀.det) ^ (1 / 2 : ℝ)) / δ))} =
        {ω | Real.sqrt (2 * Real.log ((((V₀ + H ω).det / V₀.det) ^ (1 / 2 : ℝ)) / δ)) <
          (1 / R) * Matrix.weightedNorm (V₀ + H ω)⁻¹ (S ω)}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt, one_div, inv_mul_le_iff₀ hR]
  have hmeas_bad : MeasurableSet
      {ω | Real.sqrt (2 * Real.log ((((V₀ + H ω).det / V₀.det) ^ (1 / 2 : ℝ)) / δ)) <
        (1 / R) * Matrix.weightedNorm (V₀ + H ω)⁻¹ (S ω)} := by
    have hVHm : ∀ i j, Measurable (fun ω ↦ (V₀ + H ω) i j) := fun i j ↦
      measurable_const.add (hHm i j)
    refine measurableSet_lt
      (Measurable.sqrt (measurable_const.mul (Real.measurable_log.comp ?_)))
      (measurable_const.mul ?_)
    · exact (((measurable_matrix_det hVHm).div_const _).pow_const _).div_const _
    · have hlin : Measurable (fun ω ↦ (V₀ + H ω)⁻¹.toEuclideanLin (S ω)) := by
        have happly (ω : Ω) : (V₀ + H ω)⁻¹.toEuclideanLin (S ω) =
            WithLp.toLp 2 (fun i ↦ ∑ j, (V₀ + H ω)⁻¹ i j * (S ω).ofLp j) := by
          ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        simp_rw [happly]
        refine measurable_toLp_euclideanSpace fun i ↦ Finset.measurable_fun_sum _ fun j _ ↦ ?_
        exact (measurable_matrix_inv hVHm i j).mul (measurable_euclideanSpace_apply hSm j)
      simp_rw [Matrix.weightedNorm_def]
      exact Measurable.sqrt (measurable_inner_euclideanSpace hSm hlin)
  rw [hcompl, probReal_compl_of_measurableSet hmeas_bad]
  linarith

end SelfNormalizedConcentration

/-! ### 4. Elliptical Determinant-Trace Inequality (Abbasi–Yadkori Lemma 10) -/

section DeterminantTrace

/-- **Elliptical determinant–trace inequality (Abbasi–Yadkori Lemma 10)**: for any finite family of
vectors `x_i ∈ EuclideanSpace ℝ κ` (`i ∈ s`) with `‖x_i‖ ≤ B` and any `a > 0`,
`log (det (1 + a⁻¹ • ∑_{i ∈ s} x_i x_iᵀ)) ≤ card κ * log (1 + s.card * B ^ 2 / (a * card κ))`. -/
theorem log_det_one_add_sum_outer_le_card_mul_log
    {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (s : Finset ι) (x : ι → EuclideanSpace ℝ κ) {B a : ℝ}
    (hB : ∀ i ∈ s, ‖x i‖ ≤ B) (ha : 0 < a) :
    Real.log ((1 : Matrix κ κ ℝ) +
      a⁻¹ • ∑ i ∈ s, Matrix.vecMulVec (x i).ofLp (x i).ofLp).det ≤
      (Fintype.card κ : ℝ) * Real.log (1 + (s.card : ℝ) * B ^ 2 / (a * Fintype.card κ)) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  let H : Matrix κ κ ℝ := ∑ i ∈ s, Matrix.vecMulVec (x i).ofLp (x i).ofLp
  let M : Matrix κ κ ℝ := (1 : Matrix κ κ ℝ) + a⁻¹ • H
  have hH_psd : H.PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ ↦ Matrix.posSemidef_vecMulVec_self_star _
  have hM_psd : M.PosSemidef :=
    Matrix.PosDef.one.posSemidef.add (hH_psd.smul (inv_nonneg.mpr ha.le))
  have hM_det_ge_one : 1 ≤ M.det := (hH_psd.smul (inv_nonneg.mpr ha.le)).one_le_det_one_add
  have hH_trace : H.trace ≤ (s.card : ℝ) * B ^ 2 := by
    have htr_term (i : ι) (hi : i ∈ s) :
        (Matrix.vecMulVec (x i).ofLp (x i).ofLp).trace ≤ B ^ 2 := by
      have hsq : (Matrix.vecMulVec (x i).ofLp (x i).ofLp).trace = ‖x i‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
        simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct]
      rw [hsq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB i hi) 2
    calc H.trace = ∑ i ∈ s, (Matrix.vecMulVec (x i).ofLp (x i).ofLp).trace := Matrix.trace_sum _ _
      _ ≤ ∑ _ ∈ s, B ^ 2 := Finset.sum_le_sum htr_term
      _ = (s.card : ℝ) * B ^ 2 := by simp
  have hM_trace : M.trace ≤ (Fintype.card κ : ℝ) + a⁻¹ * ((s.card : ℝ) * B ^ 2) := by
    dsimp only [M]
    rw [Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hH_trace (inv_nonneg.mpr ha.le)) _
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hmean_le : M.trace / (Fintype.card κ : ℝ) ≤
      1 + (s.card : ℝ) * B ^ 2 / (a * Fintype.card κ) := by
    rw [div_le_iff₀ hcard_pos]
    calc M.trace
        ≤ (Fintype.card κ : ℝ) + a⁻¹ * ((s.card : ℝ) * B ^ 2) := hM_trace
      _ = (1 + (s.card : ℝ) * B ^ 2 / (a * Fintype.card κ)) * (Fintype.card κ : ℝ) := by
          field_simp [ha.ne', hcard_pos.ne']
  have hmean_pos : 0 < M.trace / (Fintype.card κ : ℝ) := by
    have htr_pos : 0 < M.trace := by
      have : 0 ≤ a⁻¹ * H.trace := mul_nonneg (inv_nonneg.mpr ha.le) hH_psd.trace_nonneg
      dsimp only [M]; rw [Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul]
      linarith
    exact div_pos htr_pos hcard_pos
  have hdet_le : M.det ≤
      (1 + (s.card : ℝ) * B ^ 2 / (a * Fintype.card κ)) ^ Fintype.card κ :=
    hM_psd.det_le_trace_div_card_pow.trans
      (pow_le_pow_left₀ hmean_pos.le hmean_le _)
  calc Real.log M.det
      ≤ Real.log ((1 + (s.card : ℝ) * B ^ 2 / (a * Fintype.card κ)) ^ Fintype.card κ) :=
        Real.log_le_log (zero_lt_one.trans_le hM_det_ge_one) hdet_le
    _ = (Fintype.card κ : ℝ) * Real.log (1 + (s.card : ℝ) * B ^ 2 / (a * Fintype.card κ)) :=
        Real.log_pow _ _

/-- **Scalar-regularized determinant ratio form of Lemma 10**: for `a > 0` and `‖x_i‖ ≤ B`,
`log ((a • 1 + ∑_{i ∈ s} x_i x_iᵀ).det / (a • 1).det) ≤
  card κ * log (1 + s.card * B ^ 2 / (a * card κ))`. -/
theorem log_det_div_smul_one_add_sum_outer_le_card_mul_log
    {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (s : Finset ι) (x : ι → EuclideanSpace ℝ κ) {B a : ℝ}
    (hB : ∀ i ∈ s, ‖x i‖ ≤ B) (ha : 0 < a) :
    Real.log (((a • (1 : Matrix κ κ ℝ) +
      ∑ i ∈ s, Matrix.vecMulVec (x i).ofLp (x i).ofLp).det) /
      (a • (1 : Matrix κ κ ℝ)).det) ≤
      (Fintype.card κ : ℝ) * Real.log (1 + (s.card : ℝ) * B ^ 2 / (a * Fintype.card κ)) := by
  let H : Matrix κ κ ℝ := ∑ i ∈ s, Matrix.vecMulVec (x i).ofLp (x i).ofLp
  have hfactor : a • (1 : Matrix κ κ ℝ) + H =
      (a • (1 : Matrix κ κ ℝ)) * ((1 : Matrix κ κ ℝ) + a⁻¹ • H) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ ha.ne', one_smul]
  have hdet_base : (a • (1 : Matrix κ κ ℝ)).det = a ^ Fintype.card κ := by
    simp [Matrix.det_one]
  have hdet_ne : (a • (1 : Matrix κ κ ℝ)).det ≠ 0 := by
    rw [hdet_base]; exact pow_ne_zero _ ha.ne'
  have hratio : (a • (1 : Matrix κ κ ℝ) + H).det / (a • (1 : Matrix κ κ ℝ)).det =
      ((1 : Matrix κ κ ℝ) + a⁻¹ • H).det := by
    rw [hfactor, Matrix.det_mul, mul_div_cancel_left₀ _ hdet_ne]
  rw [hratio]
  exact log_det_one_add_sum_outer_le_card_mul_log s x hB ha

end DeterminantTrace

/-! ### 5. Non-Vacuity and Concrete Witnesses -/

section Witnesses

/-- **Non-vacuity witness for the multivariate Gaussian Laplace mixture**: on
`EuclideanSpace ℝ (Fin 2)` with `V₀ = diagonal ![1, 4]`, `H = diagonal ![3, 0]`, and `s = (2, 0)`,
the Gaussian integral equals `(1 / 2) * exp (1 / 2)`. -/
theorem selfNormalizedVector_gaussian_mixture_fin2_witness :
    let V₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 0]
    let s : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
    V₀.PosDef ∧ H.PosSemidef ∧
      ∫ x : EuclideanSpace ℝ (Fin 2),
          Real.exp (⟪x, s⟫_ℝ - (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ)
            ∂(multivariateGaussian 0 V₀⁻¹) =
        (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
  dsimp only
  set V₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  set H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 0]
  set s : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  have hV₀ : V₀.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hH : H.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  refine ⟨hV₀, hH, ?_⟩
  rw [integral_exp_inner_sub_half_quadForm_multivariateGaussian hV₀ hH s]
  have hVH : V₀ + H = Matrix.diagonal ![4, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V₀, H]; norm_num
  have hdet0 : V₀.det = 4 := by simp [V₀, Matrix.det_diagonal]
  have hdet1 : (V₀ + H).det = 16 := by rw [hVH, Matrix.det_diagonal]; norm_num
  have hinv : (V₀ + H)⁻¹ = Matrix.diagonal ![(4 : ℝ)⁻¹, (4 : ℝ)⁻¹] :=
    Matrix.inv_eq_right_inv <| by
      rw [hVH]; ext i j
      match i, j with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hwnorm : Matrix.weightedNorm (V₀ + H)⁻¹ s ^ 2 = 1 := by
    rw [Matrix.weightedNorm_sq_of_posSemidef (hV₀.add_posSemidef hH).inv.posSemidef, hinv]
    have hdot :
        ⟪s, (Matrix.diagonal ![(4 : ℝ)⁻¹, (4 : ℝ)⁻¹]).toEuclideanLin s⟫_ℝ =
          s.ofLp ⬝ᵥ (Matrix.diagonal ![(4 : ℝ)⁻¹, (4 : ℝ)⁻¹]) *ᵥ s.ofLp := by
      simpa using Matrix.inner_toEuclideanCLM _ s s
    rw [hdot]
    simp [s, dotProduct, Matrix.mulVec_diagonal]
    norm_num
  rw [hdet0, hdet1, hwnorm]
  have h4 : ((4 : ℝ) / 16) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [show (4 : ℝ) / 16 = (1 / 2 : ℝ) ^ 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by norm_num)]
  rw [h4]; norm_num

/-- **Non-vacuity witness for self-normalized vector concentration**: on `(Bool, fair Bernoulli)`
with `x 0 b = (1, 0)` and Rademacher `ξ 0 = ±1`, `V₀ = 1`, `R = 1`, and `δ = 1 / 2`, the
self-normalized vector bound holds with probability `1 ≥ 1 / 2` while `S ≠ 0`. -/
theorem selfNormalizedVector_bool_concentration_witness :
    let μ : Measure Bool := ((1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false)
    let x : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ EuclideanSpace.single 0 1
    let ξ : ℕ → Bool → ℝ := fun k b ↦ if k = 0 then (if b then 1 else -1) else 0
    IsProbabilityMeasure μ ∧ ξ 0 true ≠ ξ 0 false ∧
      (1 / 2 : ℝ) ≤ μ.real {b : Bool |
        let S := ∑ k ∈ Finset.range 1, ξ k b • x k b
        let V := (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          ∑ k ∈ Finset.range 1, Matrix.vecMulVec (x k b).ofLp (x k b).ofLp
        Matrix.weightedNorm V⁻¹ S ≤
          1 * Real.sqrt (2 * Real.log (((V.det / (1 : Matrix (Fin 2) (Fin 2) ℝ).det) ^
            (1 / 2 : ℝ)) / (1 / 2 : ℝ)))} := by
  dsimp only
  set μ : Measure Bool := ((1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false)
  set x : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ EuclideanSpace.single 0 1
  set ξ : ℕ → Bool → ℝ := fun k b ↦ if k = 0 then (if b then 1 else -1) else 0
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hξ_ne : ξ 0 true ≠ ξ 0 false := by dsimp [ξ]; norm_num
  have hsub0 : ∀ t : ℝ, Integrable (fun b ↦ Real.exp (t * ξ 0 b)) μ ∧
      μ[fun b ↦ Real.exp (t * ξ 0 b) | ⊥] ≤ᵐ[μ] fun _ ↦ Real.exp (1 ^ 2 * t ^ 2 / 2) := by
    intro t
    have hce0 : μ[ξ 0 | ⊥] =ᵐ[μ] 0 := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq bot_le Integrable.of_finite
        (fun _ _ _ ↦ integrable_zero _ _ _) ?_ stronglyMeasurable_const.aestronglyMeasurable).symm
      intro s hs _
      rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
      · simp
      · have hint1 : Integrable (ξ 0) ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
          (integrable_dirac (by norm_num)).smul_measure (by norm_num)
        have hint2 : Integrable (ξ 0) ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
          (integrable_dirac (by norm_num)).smul_measure (by norm_num)
        simp only [Measure.restrict_univ, μ, integral_add_measure hint1 hint2,
          integral_smul_measure, integral_dirac, smul_eq_mul]
        dsimp only [ξ]
        norm_num
    have hce_exp := @condExp_exp_mul_le_of_condExp_eq_zero_of_mem_Icc Bool ⊥ inferInstance μ _
      bot_le (ξ 0) (measurable_of_countable (ξ 0)) (-1) 1
      (ae_of_all _ fun b ↦ by cases b <;> dsimp [ξ] <;> norm_num) hce0 t
    have h1_eq : ((1 - -1 : ℝ) / 2) ^ 2 * t ^ 2 / 2 = 1 ^ 2 * t ^ 2 / 2 := by norm_num
    simp only [h1_eq] at hce_exp
    exact ⟨Integrable.of_finite, hce_exp⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    ⟨fun k ↦ match k with | 0 => ⊥ | _ + 1 => inferInstance,
     fun i j hij ↦ by
       rcases i with _ | i <;> rcases j with _ | j <;> first | omega | exact bot_le | exact le_rfl,
     fun k ↦ by rcases k with _ | k <;> [exact bot_le; exact le_rfl]⟩
  have hξ_adap : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (ξ k) := fun k ↦
    (measurable_of_countable (ξ k)).stronglyMeasurable
  have hsub_ℱ : ∀ k : ℕ, ∀ t : ℝ, Integrable (fun b ↦ Real.exp (t * ξ k b)) μ ∧
      μ[fun b ↦ Real.exp (t * ξ k b) | ℱ k] ≤ᵐ[μ] fun _ ↦ Real.exp (1 ^ 2 * t ^ 2 / 2) := by
    intro k t
    rcases k with _ | k
    · exact hsub0 t
    · refine ⟨Integrable.of_finite, ?_⟩
      have hce_id : μ[fun b ↦ Real.exp (t * ξ (k + 1) b) | (inferInstance : MeasurableSpace Bool)] =
          fun b ↦ Real.exp (t * ξ (k + 1) b) :=
        condExp_of_stronglyMeasurable le_rfl
          (measurable_of_countable (fun b ↦ Real.exp (t * ξ (k + 1) b))).stronglyMeasurable
          Integrable.of_finite
      filter_upwards with b
      change μ[fun b ↦ Real.exp (t * ξ (k + 1) b) | (inferInstance : MeasurableSpace Bool)] b ≤ _
      rw [hce_id]
      have h0 : ξ (k + 1) b = 0 := by simp [ξ]
      dsimp only
      rw [h0, mul_zero, Real.exp_zero]
      exact Real.one_le_exp (by positivity)
  have hconc := measureReal_weightedNorm_inv_selfNormalized_le_of_martingale
    (ℱ := ℱ) (x := x) (ξ := ξ) (fun _ ↦ stronglyMeasurable_const) hξ_adap
    zero_lt_one hsub_ℱ Matrix.PosDef.one 1 (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨hμ, hξ_ne, ?_⟩
  dsimp only [μ, x, ξ] at hconc ⊢
  linarith

end Witnesses

end ProbabilityTheory


module

public import PaperLib.Probability.Concentration.GaussianQuadraticForm
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration

import PaperLib.Probability.Concentration.Cantelli
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Moments and Laurent–Massart Concentration for Centered Gaussian Quadratic Forms

Exact first and second moments, Laurent–Massart exponential tail bounds, one-sided Cantelli
bounds, and large-deviation sharpness for centered quadratic forms
`gaussianQuadForm m M x = ⟪x - m, M.toEuclideanLin (x - m)⟫` under `X ~ multivariateGaussian m Γ`:

1. **Centered quadratic form (`gaussianQuadForm`)**: evaluation, translation invariance, scaling,
   nonnegativity (`M.PosSemidef`), Euclidean specialization (`M = 1`), and inverse-matrix bridge
   `gaussianQuadForm m S⁻¹ x = mahalanobisSq m S x`.
2. **Exact mean, `L²` membership, and variance**: for `HasLaw X (multivariateGaussian m Γ) P` with
   `Γ.PosSemidef` and `M.IsSymm`, spectral diagonalization of `CFC.sqrt Γ * M * CFC.sqrt Γ` yields
   `MemLp (fun ω ↦ gaussianQuadForm m M (X ω)) 2 P`,
   `∫ ω, gaussianQuadForm m M (X ω) ∂P = (M * Γ).trace`, and
   `Var[fun ω ↦ gaussianQuadForm m M (X ω); P] = 2 * ((M * Γ) ^ 2).trace`, specializing to
   `‖X ω - m‖ ^ 2` and `mahalanobisSq m S (X ω)`.
3. **Laurent–Massart exponential & Cantelli tail bounds**: centered univariate chi-squared MGF,
   quadratic cumulant bound on `[0, 1 / 4]`, C\*-norm duality of `CFC.sqrt M * Γ * CFC.sqrt M` and
   `CFC.sqrt Γ * M * CFC.sqrt Γ`, small-deviation bound `exp (-t ^ 2 / (8 * ((M * Γ) ^ 2).trace))`,
   global two-regime `exp (-min ...)` bound, and one-sided Cantelli bounds.
4. **Sharpness and anisotropic witnesses**: `Fin 1` large-deviation counterexample refuting global
   sub-Gaussian decay, plus an anisotropic `Fin 2` witness instantiating all hypotheses jointly.

## Main declarations

* `ProbabilityTheory.gaussianQuadForm`, `ProbabilityTheory.gaussianQuadForm_def`,
  `ProbabilityTheory.gaussianQuadForm_apply`, `ProbabilityTheory.gaussianQuadForm_self`,
  `ProbabilityTheory.gaussianQuadForm_zero_right`, `ProbabilityTheory.gaussianQuadForm_one`,
  `ProbabilityTheory.gaussianQuadForm_translate`, `ProbabilityTheory.gaussianQuadForm_smul_left`,
  `ProbabilityTheory.gaussianQuadForm_inv_eq_mahalanobisSq`,
  `ProbabilityTheory.gaussianQuadForm_nonneg`, `ProbabilityTheory.continuous_gaussianQuadForm`,
  `ProbabilityTheory.measurable_gaussianQuadForm`.
* `ProbabilityTheory.memLp_two_gaussianQuadForm`, `ProbabilityTheory.integrable_gaussianQuadForm`,
  `ProbabilityTheory.integral_gaussianQuadForm`,
  `ProbabilityTheory.integral_norm_sub_sq_of_hasLaw_multivariateGaussian`,
  `ProbabilityTheory.integral_mahalanobisSq_of_hasLaw_multivariateGaussian`,
  `ProbabilityTheory.variance_gaussianQuadForm`,
  `ProbabilityTheory.variance_norm_sub_sq_of_hasLaw_multivariateGaussian`,
  `ProbabilityTheory.variance_mahalanobisSq_of_hasLaw_multivariateGaussian`.
* `ProbabilityTheory.integral_exp_mul_sq_sub_one_gaussianReal`,
  `ProbabilityTheory.neg_half_log_one_sub_two_mul_sub_le_two_mul_sq`,
  `ProbabilityTheory.norm_toEuclideanCLM_sqrt_mul_mul_sqrt_comm`,
  `ProbabilityTheory.measureReal_gaussianQuadForm_ge_le_exp_of_le`,
  `ProbabilityTheory.measureReal_gaussianQuadForm_ge_le_exp_min`,
  `ProbabilityTheory.measureReal_gaussianQuadForm_ge_le_exp_of_l2_opNorm_le`,
  `ProbabilityTheory.measureReal_gaussianQuadForm_ge_le_exp_min_l2_opNorm`,
  `ProbabilityTheory.measureReal_gaussianQuadForm_ge_le_cantelli`,
  `ProbabilityTheory.measureReal_gaussianQuadForm_ge_add_mul_sqrt_le`.
* `ProbabilityTheory.exists_t_gaussianQuadForm_gt_subgaussian_bound`,
  `ProbabilityTheory.exists_fin2_gaussianQuadForm_moments_and_concentration_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability WithLp
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Centered Quadratic Forms on Euclidean Space -/

section QuadFormDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **centered quadratic form** `⟪x - m, M.toEuclideanLin (x - m)⟫` of `x : EuclideanSpace ℝ ι`
around center `m` with weight matrix `M : Matrix ι ι ℝ`. -/
def gaussianQuadForm (m : EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ⟪x - m, M.toEuclideanLin (x - m)⟫

/-- Function-level unfolding lemma for `gaussianQuadForm`. -/
theorem gaussianQuadForm_def (m : EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ) :
    gaussianQuadForm m M = fun x ↦ ⟪x - m, M.toEuclideanLin (x - m)⟫ := by rfl

/-- Pointwise evaluation of `gaussianQuadForm`. -/
theorem gaussianQuadForm_apply (m : EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    gaussianQuadForm m M x = ⟪x - m, M.toEuclideanLin (x - m)⟫ := by rfl

/-- At `x = m`, `gaussianQuadForm m M m` vanishes. -/
@[simp, grind =]
theorem gaussianQuadForm_self (m : EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ) :
    gaussianQuadForm m M m = 0 := by simp [gaussianQuadForm]

/-- For the zero matrix, `gaussianQuadForm m 0 x` vanishes identically. -/
@[simp, grind =]
theorem gaussianQuadForm_zero_right (m x : EuclideanSpace ℝ ι) :
    gaussianQuadForm m (0 : Matrix ι ι ℝ) x = 0 := by simp [gaussianQuadForm]

/-- At the identity matrix `M = 1`, `gaussianQuadForm m 1 x` equals `‖x - m‖ ^ 2`. -/
@[simp, grind =]
theorem gaussianQuadForm_one (m x : EuclideanSpace ℝ ι) :
    gaussianQuadForm m (1 : Matrix ι ι ℝ) x = ‖x - m‖ ^ 2 := by simp [gaussianQuadForm]

/-- Translation invariance of `gaussianQuadForm`. -/
@[simp, grind =]
theorem gaussianQuadForm_translate (m : EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ)
    (a x : EuclideanSpace ℝ ι) :
    gaussianQuadForm (m + a) M (x + a) = gaussianQuadForm m M x := by
  simp [gaussianQuadForm, add_sub_add_right_eq_sub]

/-- Scalar homogeneity of `gaussianQuadForm` in the matrix argument `M`. -/
@[simp, grind =]
theorem gaussianQuadForm_smul_left (c : ℝ) (m : EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    gaussianQuadForm m (c • M) x = c * gaussianQuadForm m M x := by
  have hlin : (c • M).toEuclideanLin (x - m) = c • M.toEuclideanLin (x - m) := by
    ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [gaussianQuadForm_apply, hlin, real_inner_smul_right, ← gaussianQuadForm_apply]

/-- Evaluating `gaussianQuadForm` at an inverse matrix `S⁻¹` recovers `mahalanobisSq m S x`. -/
theorem gaussianQuadForm_inv_eq_mahalanobisSq (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    gaussianQuadForm m S⁻¹ x = mahalanobisSq m S x := by
  rw [gaussianQuadForm_apply, mahalanobisSq_def]

/-- Nonnegativity of `gaussianQuadForm m M x` when `M` is positive semidefinite. -/
theorem gaussianQuadForm_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (m x : EuclideanSpace ℝ ι) : 0 ≤ gaussianQuadForm m M x :=
  inner_toEuclideanLin_nonneg_of_posSemidef hM (x - m)

/-- Continuity of `gaussianQuadForm m M` on `EuclideanSpace ℝ ι`. -/
@[fun_prop]
theorem continuous_gaussianQuadForm (m : EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ) :
    Continuous (gaussianQuadForm m M) := by
  rw [gaussianQuadForm_def]
  have hlin : Continuous (fun x : EuclideanSpace ℝ ι ↦ M.toEuclideanLin (x - m)) :=
    M.toEuclideanLin.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  exact (continuous_id.sub continuous_const).inner hlin

/-- Measurability of `gaussianQuadForm m M`. -/
@[fun_prop]
theorem measurable_gaussianQuadForm (m : EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ) :
    Measurable (gaussianQuadForm m M) :=
  (continuous_gaussianQuadForm m M).measurable

end QuadFormDefs

/-! ### 2. Exact Mean, `L²` Integrability, and Variance under Multivariate Gaussian Laws -/

section Moments

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}

private lemma hasLaw_sub_mean_multivariateGaussian {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef)
    (hX : HasLaw X (multivariateGaussian m Γ) P) :
    HasLaw (fun ω ↦ X ω - m) (multivariateGaussian 0 Γ) P := by
  have hshift : (multivariateGaussian m Γ).map (fun x ↦ x - m) = multivariateGaussian 0 Γ := by
    simpa [sub_eq_add_neg] using map_affine_multivariateGaussian m hΓ 1 (-m)
  exact (HasLaw.mk (measurable_id.sub measurable_const).aemeasurable hshift).fun_comp hX

private lemma map_gaussianQuadForm_eq_map_pi_eigenvalues {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {Γ M : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef)
    (hMH : M.IsHermitian) (hX : HasLaw X (multivariateGaussian m Γ) P) :
    let hΛ : (CFC.sqrt Γ * M * CFC.sqrt Γ).IsHermitian :=
      Matrix.isHermitian_sqrt_mul_mul_sqrt Γ hMH
    P.map (fun ω ↦ gaussianQuadForm m M (X ω)) =
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
        (fun c : ι → ℝ ↦ ∑ i : ι, hΛ.eigenvalues i * c i ^ 2) := by
  intro hΛ
  have hY := hasLaw_sub_mean_multivariateGaussian hΓ hX
  let Q₀ : EuclideanSpace ℝ ι → ℝ := fun y ↦ ⟪y, M.toEuclideanLin y⟫
  have hQ₀_meas : Measurable Q₀ := by
    simpa [Q₀, gaussianQuadForm_def] using measurable_gaussianQuadForm 0 M
  have hcomp : (fun ω ↦ gaussianQuadForm m M (X ω)) = Q₀ ∘ (fun ω ↦ X ω - m) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hQ₀_meas.aemeasurable hY.aemeasurable,
    hY.map_eq, multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
    Measure.map_map hQ₀_meas (by fun_prop)]
  have hsqrt : Q₀ ∘ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt Γ) =
      fun z : EuclideanSpace ℝ ι ↦ ⟪z, (CFC.sqrt Γ * M * CFC.sqrt Γ).toEuclideanLin z⟫ := by
    funext z; dsimp [Q₀]; exact Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin Γ M z
  rw [hsqrt, stdGaussian_eq_map_pi_orthonormalBasis hΛ.eigenvectorBasis,
    Measure.map_map (by simpa [gaussianQuadForm_def] using
      measurable_gaussianQuadForm 0 (CFC.sqrt Γ * M * CFC.sqrt Γ)) (by fun_prop)]
  congr 1; funext c
  simp only [Function.comp_apply, hΛ.inner_toEuclideanLin_sum_smul_eigenvectorBasis,
    RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs]

omit [DecidableEq ι] in
private lemma measurable_sum_mul_sq (w : ι → ℝ) :
    Measurable (fun c : ι → ℝ ↦ ∑ i : ι, w i * c i ^ 2) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul ((measurable_pi_apply i).pow_const 2)

private lemma memLp_two_sq_gaussianReal :
    MemLp (fun z : ℝ ↦ z ^ 2) 2 (gaussianReal 0 1) := by
  have hpow4 : Integrable (fun z : ℝ ↦ ‖z‖ ^ 4) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 4).integrable_norm_pow'
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine hpow4.congr (.of_forall fun z ↦ ?_)
  dsimp
  rw [show |z| ^ 4 = (|z| ^ 2) ^ 2 by ring, sq_abs]

private lemma variance_sq_gaussianReal_zero_one :
    Var[fun z : ℝ ↦ z ^ 2; gaussianReal 0 1] = 2 := by
  have hae : AEMeasurable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by fun_prop
  rw [variance_eq_integral hae]
  have hm2 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using integral_sq_gaussianReal 0 1
  have hm4 : ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using integral_sub_pow_four_gaussianReal 0 1
  have hi4 : Integrable (fun z : ℝ ↦ z ^ 4) (gaussianReal 0 1) :=
    memLp_two_sq_gaussianReal.integrable_sq.congr (.of_forall fun z ↦ by dsimp; ring)
  have hi2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
    memLp_two_sq_gaussianReal.integrable one_le_two
  have hsub : ∫ z : ℝ, (z ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 =
      (∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1) - 2 * (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) + 1 := by
    calc ∫ z : ℝ, (z ^ 2 - 1) ^ 2 ∂gaussianReal 0 1
        = ∫ z : ℝ, (z ^ 4 - 2 * z ^ 2 + 1) ∂gaussianReal 0 1 :=
          integral_congr_ae (.of_forall fun z ↦ by ring)
      _ = (∫ z : ℝ, (z ^ 4 - 2 * z ^ 2) ∂gaussianReal 0 1) +
            ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
          integral_add (hi4.sub (hi2.const_mul 2)) (integrable_const 1)
      _ = (∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1) - 2 * (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) + 1 := by
          rw [integral_sub hi4 (hi2.const_mul 2), integral_const_mul, integral_const,
            probReal_univ, one_smul]
  rw [hm2, hsub, hm4, hm2]; norm_num

omit [DecidableEq ι] in
private lemma memLp_two_sum_eigenvalues_pi_finset (w : ι → ℝ) (s : Finset ι) :
    MemLp (fun c : ι → ℝ ↦ ∑ i ∈ s, w i * c i ^ 2) 2
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i
    have hi_mem := (memLp_two_sq_gaussianReal.comp_measurePreserving hmp).const_mul (w i)
    exact MemLp.ae_eq (.of_forall fun c ↦ by simp [Finset.sum_insert hi]) (hi_mem.add ih)

omit [DecidableEq ι] in
private lemma integral_sum_mul_sq_pi (w : ι → ℝ) :
    (∫ c : ι → ℝ, (∑ i : ι, w i * c i ^ 2) ∂Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∑ i : ι, w i := by
  classical
  let μ_pi := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hcoord (i : ι) : (∫ c : ι → ℝ, c i ^ 2 ∂μ_pi) = 1 := by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i
    have hsq_asm : AEStronglyMeasurable (fun z : ℝ ↦ z ^ 2) (μ_pi.map (Function.eval i)) := by
      fun_prop
    calc ∫ c : ι → ℝ, c i ^ 2 ∂μ_pi
        = ∫ z : ℝ, z ^ 2 ∂(μ_pi.map (Function.eval i)) :=
          (integral_map hmp.measurable.aemeasurable hsq_asm).symm
      _ = ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 := by rw [hmp.map_eq]
      _ = 1 := by simpa using integral_sq_gaussianReal 0 1
  have hsum : ∀ s : Finset ι,
      (∫ c : ι → ℝ, (∑ i ∈ s, w i * c i ^ 2) ∂μ_pi) = ∑ i ∈ s, w i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i
      have hi_int : Integrable (fun c : ι → ℝ ↦ w i * c i ^ 2) μ_pi :=
        ((memLp_two_sq_gaussianReal.comp_measurePreserving hmp).integrable one_le_two).const_mul _
      have hs_int : Integrable (fun c : ι → ℝ ↦ ∑ j ∈ s, w j * c j ^ 2) μ_pi :=
        (memLp_two_sum_eigenvalues_pi_finset w s).integrable one_le_two
      simp_rw [Finset.sum_insert hi]
      rw [integral_add hi_int hs_int, integral_const_mul, hcoord i, mul_one, ih]
  exact hsum Finset.univ

omit [DecidableEq ι] in
private lemma variance_sum_mul_sq_pi (w : ι → ℝ) :
    Var[fun c : ι → ℝ ↦ ∑ i : ι, w i * c i ^ 2; Measure.pi fun _ : ι ↦ gaussianReal 0 1] =
      2 * ∑ i : ι, w i ^ 2 := by
  have hfn : (fun c : ι → ℝ ↦ ∑ i : ι, w i * c i ^ 2) =
      ∑ i : ι, fun c : ι → ℝ ↦ w i * c i ^ 2 := by
    funext c; simp [Finset.sum_apply]
  rw [hfn, variance_sum_pi (X := fun (i : ι) (z : ℝ) ↦ w i * z ^ 2)
    (fun i ↦ memLp_two_sq_gaussianReal.const_mul (w i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [variance_const_mul, variance_sq_gaussianReal_zero_one]
  ring

/-- **`L²` integrability of a centered multivariate Gaussian quadratic form**: if
`HasLaw X (multivariateGaussian m Γ) P` with `Γ.PosSemidef` and `M.IsSymm`, then
`ω ↦ gaussianQuadForm m M (X ω)` belongs to `MemLp · 2 P`. -/
theorem memLp_two_gaussianQuadForm {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι}
    {Γ M : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (hM : M.IsSymm)
    (hX : HasLaw X (multivariateGaussian m Γ) P) :
    MemLp (fun ω ↦ gaussianQuadForm m M (X ω)) 2 P := by
  have hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  have hΛ := Matrix.isHermitian_sqrt_mul_mul_sqrt Γ hMH
  have hQ_ae : AEMeasurable (fun ω ↦ gaussianQuadForm m M (X ω)) P :=
    (measurable_gaussianQuadForm m M).comp_aemeasurable hX.aemeasurable
  have hid : MemLp id 2 (P.map (fun ω ↦ gaussianQuadForm m M (X ω))) := by
    rw [map_gaussianQuadForm_eq_map_pi_eigenvalues hΓ hMH hX]
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_sum_mul_sq hΛ.eigenvalues).aemeasurable).mpr
      (memLp_two_sum_eigenvalues_pi_finset hΛ.eigenvalues Finset.univ)
  exact (memLp_map_measure_iff aestronglyMeasurable_id hQ_ae).mp hid

/-- **Integrability of a centered multivariate Gaussian quadratic form** under `Γ.PosSemidef` and
`M.IsSymm`. -/
theorem integrable_gaussianQuadForm {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι}
    {Γ M : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (hM : M.IsSymm)
    (hX : HasLaw X (multivariateGaussian m Γ) P) :
    Integrable (fun ω ↦ gaussianQuadForm m M (X ω)) P := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact (memLp_two_gaussianQuadForm hΓ hM hX).integrable one_le_two

/-- **Exact expectation of a centered Gaussian quadratic form**: if `X` has law
`multivariateGaussian m Γ` under `P` with `Γ.PosSemidef` and `M.IsSymm`, then
`∫ ω, gaussianQuadForm m M (X ω) ∂P = (M * Γ).trace`. -/
theorem integral_gaussianQuadForm {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι}
    {Γ M : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (hM : M.IsSymm)
    (hX : HasLaw X (multivariateGaussian m Γ) P) :
    ∫ ω, gaussianQuadForm m M (X ω) ∂P = (M * Γ).trace := by
  have hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  have hΛ := Matrix.isHermitian_sqrt_mul_mul_sqrt Γ hMH
  have hQ_ae : AEMeasurable (fun ω ↦ gaussianQuadForm m M (X ω)) P :=
    (measurable_gaussianQuadForm m M).comp_aemeasurable hX.aemeasurable
  calc ∫ ω, gaussianQuadForm m M (X ω) ∂P
      = ∫ y, id y ∂(P.map (fun ω ↦ gaussianQuadForm m M (X ω))) :=
        (integral_map hQ_ae aestronglyMeasurable_id).symm
    _ = ∫ c : ι → ℝ, (∑ i : ι, hΛ.eigenvalues i * c i ^ 2) ∂
          Measure.pi fun _ : ι ↦ gaussianReal 0 1 := by
        rw [map_gaussianQuadForm_eq_map_pi_eigenvalues hΓ hMH hX,
          integral_map (measurable_sum_mul_sq hΛ.eigenvalues).aemeasurable aestronglyMeasurable_id]
        rfl
    _ = ∑ i : ι, hΛ.eigenvalues i := integral_sum_mul_sq_pi hΛ.eigenvalues
    _ = (CFC.sqrt Γ * M * CFC.sqrt Γ).trace := by simpa using hΛ.trace_eq_sum_eigenvalues.symm
    _ = (M * Γ).trace := hΓ.trace_sqrt_mul_mul_sqrt M

/-- **Expected squared Euclidean distance from the mean**: if `X ~ multivariateGaussian m Γ` with
`Γ.PosSemidef`, then `∫ ω, ‖X ω - m‖ ^ 2 ∂P = Γ.trace`. -/
theorem integral_norm_sub_sq_of_hasLaw_multivariateGaussian {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef)
    (hX : HasLaw X (multivariateGaussian m Γ) P) :
    ∫ ω, ‖X ω - m‖ ^ 2 ∂P = Γ.trace := by
  simpa using integral_gaussianQuadForm (M := 1) hΓ Matrix.isSymm_one hX

/-- **Expected squared Mahalanobis distance under covariance mismatch**: if
`X ~ multivariateGaussian m Γ` with `Γ.PosSemidef` and `S.PosDef`, then
`∫ ω, mahalanobisSq m S (X ω) ∂P = (S⁻¹ * Γ).trace`. -/
theorem integral_mahalanobisSq_of_hasLaw_multivariateGaussian {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {Γ S : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (hS : S.PosDef)
    (hX : HasLaw X (multivariateGaussian m Γ) P) :
    ∫ ω, mahalanobisSq m S (X ω) ∂P = (S⁻¹ * Γ).trace := by
  have hsym : S⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.inv.isHermitian
  simpa [gaussianQuadForm_inv_eq_mahalanobisSq] using integral_gaussianQuadForm hΓ hsym hX

/-- **Exact variance of a centered Gaussian quadratic form**: if `X` has law
`multivariateGaussian m Γ` under `P` with `Γ.PosSemidef` and `M.IsSymm`, then
`Var[fun ω ↦ gaussianQuadForm m M (X ω); P] = 2 * ((M * Γ) ^ 2).trace`. -/
theorem variance_gaussianQuadForm {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι}
    {Γ M : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (hM : M.IsSymm)
    (hX : HasLaw X (multivariateGaussian m Γ) P) :
    Var[fun ω ↦ gaussianQuadForm m M (X ω); P] = 2 * ((M * Γ) ^ 2).trace := by
  have hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  have hΛ := Matrix.isHermitian_sqrt_mul_mul_sqrt Γ hMH
  have hQ_ae : AEMeasurable (fun ω ↦ gaussianQuadForm m M (X ω)) P :=
    (measurable_gaussianQuadForm m M).comp_aemeasurable hX.aemeasurable
  calc Var[fun ω ↦ gaussianQuadForm m M (X ω); P]
      = Var[id; P.map (fun ω ↦ gaussianQuadForm m M (X ω))] :=
        (variance_map aemeasurable_id hQ_ae).symm
    _ = Var[fun c : ι → ℝ ↦ ∑ i : ι, hΛ.eigenvalues i * c i ^ 2;
          Measure.pi fun _ : ι ↦ gaussianReal 0 1] := by
        rw [map_gaussianQuadForm_eq_map_pi_eigenvalues hΓ hMH hX,
          variance_map aemeasurable_id (measurable_sum_mul_sq hΛ.eigenvalues).aemeasurable]
        rfl
    _ = 2 * ∑ i : ι, hΛ.eigenvalues i ^ 2 := variance_sum_mul_sq_pi hΛ.eigenvalues
    _ = 2 * ((CFC.sqrt Γ * M * CFC.sqrt Γ) * (CFC.sqrt Γ * M * CFC.sqrt Γ)).trace := by
        rw [hΛ.trace_mul_self_eq_sum_eigenvalues_sq]
    _ = 2 * ((M * Γ) ^ 2).trace := by
        rw [hΓ.trace_sqrt_mul_mul_sqrt_mul_self M, sq, ← Matrix.mul_assoc]

/-- **Exact variance of the squared Euclidean deviation**: if `X ~ multivariateGaussian m Γ` with
`Γ.PosSemidef`, then `Var[fun ω ↦ ‖X ω - m‖ ^ 2; P] = 2 * (Γ ^ 2).trace`. -/
theorem variance_norm_sub_sq_of_hasLaw_multivariateGaussian {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef)
    (hX : HasLaw X (multivariateGaussian m Γ) P) :
    Var[fun ω ↦ ‖X ω - m‖ ^ 2; P] = 2 * (Γ ^ 2).trace := by
  simpa using variance_gaussianQuadForm (M := 1) hΓ Matrix.isSymm_one hX

/-- **Exact variance of the squared Mahalanobis distance under covariance mismatch**: if
`X ~ multivariateGaussian m Γ` with `Γ.PosSemidef` and `S.PosDef`, then
`Var[fun ω ↦ mahalanobisSq m S (X ω); P] = 2 * ((S⁻¹ * Γ) ^ 2).trace`. -/
theorem variance_mahalanobisSq_of_hasLaw_multivariateGaussian {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {Γ S : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (hS : S.PosDef)
    (hX : HasLaw X (multivariateGaussian m Γ) P) :
    Var[fun ω ↦ mahalanobisSq m S (X ω); P] = 2 * ((S⁻¹ * Γ) ^ 2).trace := by
  have hsym : S⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.inv.isHermitian
  simpa [gaussianQuadForm_inv_eq_mahalanobisSq] using variance_gaussianQuadForm hΓ hsym hX

end Moments

/-! ### 3. Laurent–Massart Exponential Tail Bounds and One-Sided Cantelli Bounds -/

section Concentration

/-- **Centered standard chi-squared moment-generating identity**: for `u < 1 / 2`,
`∫ z, exp (u * (z ^ 2 - 1)) ∂gaussianReal 0 1 = exp (-u) / √(1 - 2 * u)`. -/
theorem integral_exp_mul_sq_sub_one_gaussianReal {u : ℝ} (hu : u < 1 / 2) :
    ∫ z : ℝ, Real.exp (u * (z ^ 2 - 1)) ∂gaussianReal 0 1 =
      Real.exp (-u) / √(1 - 2 * u) := by
  have h2u : 2 * u * 1 < 1 := by linarith
  have hpos : 0 < 1 - 2 * u := by linarith
  have hmgf := mgf_mul_sq_gaussianReal (w := 1) (t := u) h2u
  simp only [one_mul, mul_one, mgf] at hmgf
  have hsplit : (fun z : ℝ ↦ Real.exp (u * (z ^ 2 - 1))) =
      fun z : ℝ ↦ Real.exp (-u) * Real.exp (u * z ^ 2) := by
    funext z; rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, integral_const_mul, hmgf]
  have hrpow : (1 - 2 * u) ^ (-1 / 2 : ℝ) = (√(1 - 2 * u))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hpos.le, Real.sqrt_eq_rpow]
  rw [hrpow, div_eq_mul_inv]

/-- **Quadratic cumulant bound on `[0, 1 / 4]`**: for `0 ≤ u ≤ 1 / 4`,
`-(1 / 2) * log (1 - 2 * u) - u ≤ 2 * u ^ 2`. -/
theorem neg_half_log_one_sub_two_mul_sub_le_two_mul_sq {u : ℝ} (hu0 : 0 ≤ u) (hu4 : u ≤ 1 / 4) :
    -(1 / 2 : ℝ) * Real.log (1 - 2 * u) - u ≤ 2 * u ^ 2 := by
  have h2u0 : 0 ≤ 2 * u := by linarith
  have h2u1 : 2 * u < 1 := by linarith
  have hden : (1 / 2 : ℝ) ≤ 1 - 2 * u := by linarith
  have hne : 1 - 2 * u ≠ 0 := by linarith
  have hlog := Real.neg_log_one_sub_sub_le h2u0 h2u1
  calc -(1 / 2 : ℝ) * Real.log (1 - 2 * u) - u
      = (1 / 2 : ℝ) * (-Real.log (1 - 2 * u) - 2 * u) := by ring
    _ ≤ (1 / 2 : ℝ) * ((2 * u) ^ 2 / (2 * (1 - 2 * u))) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = u ^ 2 / (1 - 2 * u) := by field_simp [hne]
    _ ≤ u ^ 2 / (1 / 2 : ℝ) := div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) hden
    _ = 2 * u ^ 2 := by ring

section MatrixConcentration

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}

/-- **C\*-norm duality of the positive semidefinite sandwich**: for `M.PosSemidef` and
`Γ.PosSemidef`, the Euclidean operator norms of `CFC.sqrt M * Γ * CFC.sqrt M` and
`CFC.sqrt Γ * M * CFC.sqrt Γ` coincide. -/
theorem norm_toEuclideanCLM_sqrt_mul_mul_sqrt_comm {M Γ : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (hΓ : Γ.PosSemidef) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt M * Γ * CFC.sqrt M)‖ =
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt Γ * M * CFC.sqrt Γ)‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM]
  let A : Matrix ι ι ℝ := CFC.sqrt M * CFC.sqrt Γ
  have hMs : (CFC.sqrt M)ᴴ = CFC.sqrt M :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian.eq
  have hΓs : (CFC.sqrt Γ)ᴴ = CFC.sqrt Γ :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Γ)).isHermitian.eq
  have hM_sq : CFC.sqrt M * CFC.sqrt M = M := by
    have h := hM.sqrt_mul_transpose_sqrt
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, hMs] at h
  have hΓ_sq : CFC.sqrt Γ * CFC.sqrt Γ = Γ := by
    have h := hΓ.sqrt_mul_transpose_sqrt
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, hΓs] at h
  have h1 : CFC.sqrt Γ * M * CFC.sqrt Γ = Aᴴ * A := by
    simp only [A, Matrix.conjTranspose_mul, hMs, hΓs, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt M) (CFC.sqrt M) (CFC.sqrt Γ), hM_sq]
  have h2 : CFC.sqrt M * Γ * CFC.sqrt M = (Aᴴ)ᴴ * Aᴴ := by
    rw [Matrix.conjTranspose_conjTranspose]
    simp only [A, Matrix.conjTranspose_mul, hMs, hΓs, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt Γ) (CFC.sqrt Γ) (CFC.sqrt M), hΓ_sq]
  rw [h2, h1, Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.l2_opNorm_conjTranspose_mul_self,
    Matrix.l2_opNorm_conjTranspose]

private lemma trace_mul_sq_eq_comm {M Γ : Matrix ι ι ℝ} :
    ((M * Γ) ^ 2).trace = (M * Γ * M * Γ).trace := by
  rw [sq, ← Matrix.mul_assoc]

private lemma trace_mul_sq_nonneg_of_posSemidef {M Γ : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (hΓ : Γ.PosSemidef) : 0 ≤ ((M * Γ) ^ 2).trace := by
  have hΛ : (CFC.sqrt Γ * M * CFC.sqrt Γ).IsHermitian :=
    Matrix.isHermitian_sqrt_mul_mul_sqrt Γ hM.isHermitian
  rw [trace_mul_sq_eq_comm, ← hΓ.trace_sqrt_mul_mul_sqrt_mul_self M]
  exact hΛ.trace_mul_self_nonneg

private lemma measureReal_gaussianQuadForm_ge_le_rational {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {Γ M : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (hM : M.PosSemidef)
    (hX : HasLaw X (multivariateGaussian m Γ) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (M * Γ).trace + t ≤ gaussianQuadForm m M (X ω)} ≤
      Real.exp (-t ^ 2 / (4 * (((M * Γ) ^ 2).trace +
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt M * Γ * CFC.sqrt M)‖ * t))) := by
  open scoped Matrix.Norms.L2Operator in
  have hY := hasLaw_sub_mean_multivariateGaussian hΓ hX
  have htail :=
    (hY.hasSubGammaMGF_inner_toEuclideanLin_sub_trace_multivariateGaussian hΓ hM).measureReal_ge_le
      ht
  have hset : {ω | (M * Γ).trace + t ≤ gaussianQuadForm m M (X ω)} =
      {ω | t ≤ ⟪X ω - m, M.toEuclideanLin (X ω - m)⟫ - (M * Γ).trace} := by
    ext ω
    simp only [Set.mem_ofPred_eq, gaussianQuadForm_apply]
    constructor <;> intro h <;> linarith
  have htr_nn : 0 ≤ (M * Γ * M * Γ).trace := by
    rw [← trace_mul_sq_eq_comm]; exact trace_mul_sq_nonneg_of_posSemidef hM hΓ
  have hnorm : ‖CFC.sqrt Γ * M * CFC.sqrt Γ‖ =
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt M * Γ * CFC.sqrt M)‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, norm_toEuclideanCLM_sqrt_mul_mul_sqrt_comm hM hΓ]
  rw [hset]
  refine htail.trans_eq ?_
  congr 1; push_cast
  rw [Real.coe_toNNReal _ htr_nn, ← trace_mul_sq_eq_comm, hnorm]; ring

/-- **Small-deviation sub-Gaussian upper-tail bound for centered Gaussian quadratic forms**: if
`HasLaw X (multivariateGaussian m Γ) P` with `Γ.PosSemidef` and `M.PosSemidef`, then for every
`0 ≤ t` with `‖Matrix.toEuclideanCLM (CFC.sqrt M * Γ * CFC.sqrt M)‖ * t ≤ ((M * Γ) ^ 2).trace`,
`P.real {ω | (M * Γ).trace + t ≤ gaussianQuadForm m M (X ω)} ≤
  exp (-t ^ 2 / (8 * ((M * Γ) ^ 2).trace))`. -/
theorem measureReal_gaussianQuadForm_ge_le_exp_of_le {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {Γ M : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (hM : M.PosSemidef)
    (hX : HasLaw X (multivariateGaussian m Γ) P) {t : ℝ} (ht : 0 ≤ t)
    (ht_le : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt M * Γ * CFC.sqrt M)‖ * t ≤
      ((M * Γ) ^ 2).trace) :
    P.real {ω | (M * Γ).trace + t ≤ gaussianQuadForm m M (X ω)} ≤
      Real.exp (-t ^ 2 / (8 * ((M * Γ) ^ 2).trace)) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  set S₂ := ((M * Γ) ^ 2).trace
  set B := ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt M * Γ * CFC.sqrt M)‖
  have hS₂_nn : 0 ≤ S₂ := trace_mul_sq_nonneg_of_posSemidef hM hΓ
  rcases eq_or_lt_of_le hS₂_nn with h0 | hS₂_pos
  · rw [← h0, mul_zero, div_zero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · refine (measureReal_gaussianQuadForm_ge_le_rational hΓ hM hX ht).trans ?_
    rw [Real.exp_le_exp]
    have hBt_nn : 0 ≤ B * t := mul_nonneg (norm_nonneg _) ht
    have hdiv : t ^ 2 / (8 * S₂) ≤ t ^ 2 / (4 * (S₂ + B * t)) :=
      div_le_div_of_nonneg_left (sq_nonneg t) (by linarith) (by linarith)
    linarith [neg_div (8 * S₂) (t ^ 2), neg_div (4 * (S₂ + B * t)) (t ^ 2)]

/-- **Global two-regime Laurent–Massart / Hanson–Wright upper-tail bound** for centered Gaussian
quadratic forms: for `HasLaw X (multivariateGaussian m Γ) P` with `Γ.PosSemidef`, `M.PosSemidef`,
and all `0 ≤ t`,
`P.real {ω | (M * Γ).trace + t ≤ gaussianQuadForm m M (X ω)} ≤
  exp (-min (t ^ 2 / (8 * ((M * Γ) ^ 2).trace))
    (t / (8 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt M * Γ * CFC.sqrt M)‖)))`. -/
theorem measureReal_gaussianQuadForm_ge_le_exp_min {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {Γ M : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (hM : M.PosSemidef)
    (hX : HasLaw X (multivariateGaussian m Γ) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (M * Γ).trace + t ≤ gaussianQuadForm m M (X ω)} ≤
      Real.exp (-min (t ^ 2 / (8 * ((M * Γ) ^ 2).trace))
        (t / (8 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt M * Γ * CFC.sqrt M)‖))) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  set S₂ := ((M * Γ) ^ 2).trace
  set B := ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt M * Γ * CFC.sqrt M)‖
  have hS₂_nn : 0 ≤ S₂ := trace_mul_sq_nonneg_of_posSemidef hM hΓ
  rcases eq_or_lt_of_le hS₂_nn with h0 | hS₂_pos
  · have hB0 : B = 0 := by
      have hΛ : (CFC.sqrt Γ * M * CFC.sqrt Γ).IsHermitian :=
        Matrix.isHermitian_sqrt_mul_mul_sqrt Γ hM.isHermitian
      have htr0 : ((CFC.sqrt Γ * M * CFC.sqrt Γ) * (CFC.sqrt Γ * M * CFC.sqrt Γ)).trace = 0 := by
        rw [hΓ.trace_sqrt_mul_mul_sqrt_mul_self M, ← trace_mul_sq_eq_comm]; exact h0.symm
      have hmat0 : CFC.sqrt Γ * M * CFC.sqrt Γ = 0 := hΛ.trace_mul_self_eq_zero_iff.mp htr0
      dsimp [B]
      rw [norm_toEuclideanCLM_sqrt_mul_mul_sqrt_comm hM hΓ, hmat0, map_zero, norm_zero]
    rw [← h0, hB0, mul_zero, div_zero, div_zero, min_self, neg_zero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · refine (measureReal_gaussianQuadForm_ge_le_rational hΓ hM hX ht).trans ?_
    rw [Real.exp_le_exp]
    have hBt_nn : 0 ≤ B * t := mul_nonneg (norm_nonneg _) ht
    have hden_pos : 0 < 4 * (S₂ + B * t) := by linarith
    rcases le_total (B * t) S₂ with hle | hge
    · have hdiv : t ^ 2 / (8 * S₂) ≤ t ^ 2 / (4 * (S₂ + B * t)) :=
        div_le_div_of_nonneg_left (sq_nonneg t) hden_pos (by linarith)
      have hmin := (min_le_left (t ^ 2 / (8 * S₂)) (t / (8 * B))).trans hdiv
      linarith [neg_div (4 * (S₂ + B * t)) (t ^ 2)]
    · rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp
      · have hB_pos : 0 < B := pos_of_mul_pos_left (lt_of_lt_of_le hS₂_pos hge) ht
        have hdiv : t ^ 2 / (8 * B * t) ≤ t ^ 2 / (4 * (S₂ + B * t)) :=
          div_le_div_of_nonneg_left (sq_nonneg t) hden_pos (by linarith)
        have hsimp : t ^ 2 / (8 * B * t) = t / (8 * B) := by field_simp [ht_pos.ne', hB_pos.ne']
        have hmin := (min_le_right (t ^ 2 / (8 * S₂)) (t / (8 * B))).trans (hsimp ▸ hdiv)
        linarith [neg_div (4 * (S₂ + B * t)) (t ^ 2)]

open scoped Matrix.Norms.L2Operator in
/-- `Matrix.Norms.L2Operator` form of `measureReal_gaussianQuadForm_ge_le_exp_of_le`. -/
theorem measureReal_gaussianQuadForm_ge_le_exp_of_l2_opNorm_le {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {Γ M : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (hM : M.PosSemidef)
    (hX : HasLaw X (multivariateGaussian m Γ) P) {t : ℝ} (ht : 0 ≤ t)
    (ht_le : ‖CFC.sqrt M * Γ * CFC.sqrt M‖ * t ≤ ((M * Γ) ^ 2).trace) :
    P.real {ω | (M * Γ).trace + t ≤ gaussianQuadForm m M (X ω)} ≤
      Real.exp (-t ^ 2 / (8 * ((M * Γ) ^ 2).trace)) := by
  refine measureReal_gaussianQuadForm_ge_le_exp_of_le hΓ hM hX ht ?_
  rwa [Matrix.l2_opNorm_toEuclideanCLM]

open scoped Matrix.Norms.L2Operator in
/-- `Matrix.Norms.L2Operator` form of `measureReal_gaussianQuadForm_ge_le_exp_min`. -/
theorem measureReal_gaussianQuadForm_ge_le_exp_min_l2_opNorm {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {Γ M : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (hM : M.PosSemidef)
    (hX : HasLaw X (multivariateGaussian m Γ) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (M * Γ).trace + t ≤ gaussianQuadForm m M (X ω)} ≤
      Real.exp (-min (t ^ 2 / (8 * ((M * Γ) ^ 2).trace))
        (t / (8 * ‖CFC.sqrt M * Γ * CFC.sqrt M‖))) := by
  simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
    measureReal_gaussianQuadForm_ge_le_exp_min hΓ hM hX ht

/-- **One-sided Cantelli upper-tail bound for centered Gaussian quadratic forms**: for any
`HasLaw X (multivariateGaussian m Γ) P` with `Γ.PosSemidef`, symmetric `M`, and `0 < t`,
`P.real {ω | (M * Γ).trace + t ≤ gaussianQuadForm m M (X ω)} ≤
  (2 * ((M * Γ) ^ 2).trace) / (t ^ 2 + 2 * ((M * Γ) ^ 2).trace)`. -/
theorem measureReal_gaussianQuadForm_ge_le_cantelli {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {Γ M : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (hM : M.IsSymm)
    (hX : HasLaw X (multivariateGaussian m Γ) P) {t : ℝ} (ht : 0 < t) :
    P.real {ω | (M * Γ).trace + t ≤ gaussianQuadForm m M (X ω)} ≤
      (2 * ((M * Γ) ^ 2).trace) / (t ^ 2 + 2 * ((M * Γ) ^ 2).trace) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hcant := measureReal_integral_add_le_variance_div (memLp_two_gaussianQuadForm hΓ hM hX) ht
  rw [integral_gaussianQuadForm hΓ hM hX, variance_gaussianQuadForm hΓ hM hX,
    add_comm (2 * ((M * Γ) ^ 2).trace) (t ^ 2)] at hcant
  exact hcant

/-- **Standardized one-sided Cantelli bound for centered Gaussian quadratic forms**: if
`HasLaw X (multivariateGaussian m Γ) P` with `Γ.PosSemidef`, symmetric `M`,
`((M * Γ) ^ 2).trace ≠ 0`, and `0 ≤ α`, then
`P.real {ω | (M * Γ).trace + α * √(2 * ((M * Γ) ^ 2).trace) ≤ gaussianQuadForm m M (X ω)} ≤
  1 / (1 + α ^ 2)`. -/
theorem measureReal_gaussianQuadForm_ge_add_mul_sqrt_le {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {Γ M : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (hM : M.IsSymm)
    (hX : HasLaw X (multivariateGaussian m Γ) P) (h0 : ((M * Γ) ^ 2).trace ≠ 0)
    {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | (M * Γ).trace + α * √(2 * ((M * Γ) ^ 2).trace) ≤ gaussianQuadForm m M (X ω)} ≤
      1 / (1 + α ^ 2) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      div_one]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · have hΛ := Matrix.isHermitian_sqrt_mul_mul_sqrt Γ (Matrix.isHermitian_iff_isSymm.mpr hM)
    have htr_nn : 0 ≤ ((M * Γ) ^ 2).trace := by
      rw [trace_mul_sq_eq_comm, ← hΓ.trace_sqrt_mul_mul_sqrt_mul_self M]
      exact hΛ.trace_mul_self_nonneg
    have hv_pos : 0 < 2 * ((M * Γ) ^ 2).trace :=
      mul_pos zero_lt_two (lt_of_le_of_ne htr_nn h0.symm)
    have ht_pos : 0 < α * √(2 * ((M * Γ) ^ 2).trace) :=
      mul_pos hα_pos (Real.sqrt_pos.mpr hv_pos)
    refine (measureReal_gaussianQuadForm_ge_le_cantelli hΓ hM hX ht_pos).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hv_pos.le]
    field_simp [hv_pos.ne']; ring

end MatrixConcentration

end Concentration

/-! ### 4. Large-Deviation Sharpness Counterexample and Anisotropic `Fin 2` Witness -/

section SharpnessAndWitnesses

/-- **Failure of the pure sub-Gaussian bound at large deviations**: for `ι = Fin 1`, `m = 0`,
`M = 1`, and `Γ = 1`, there exists `t > 0` such that `exp (-t ^ 2 / (8 * ((1 * 1) ^ 2).trace))`
strictly underestimates `(multivariateGaussian 0 1).real {x | (1 * 1).trace + t ≤ gaussianQuadForm
0 1 x}`, confirming the necessity of the linear exponential regime in
`measureReal_gaussianQuadForm_ge_le_exp_min`. -/
theorem exists_t_gaussianQuadForm_gt_subgaussian_bound :
    ∃ t : ℝ, 0 < t ∧
      Real.exp (-t ^ 2 / (8 * ((1 * (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ 2).trace)) <
        (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).real
          {x | (1 * (1 : Matrix (Fin 1) (Fin 1) ℝ)).trace + t ≤ gaussianQuadForm 0 1 x} := by
  refine ⟨24, by norm_num, ?_⟩
  have htr : ((1 : Matrix (Fin 1) (Fin 1) ℝ)).trace = 1 := by simp
  simp only [one_pow, htr, mul_one]
  rw [show (-((24 : ℝ) ^ 2) / 8 : ℝ) = -72 by norm_num]
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 1))) Matrix.PosSemidef.one (i := (0 : Fin 1))
  rw [show ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 from rfl,
    show ((1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0).toNNReal = 1 by simp] at hmp
  have hsub : ((fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Set.Ioi (5 : ℝ)) ⊆
      {x : EuclideanSpace ℝ (Fin 1) | 1 + (24 : ℝ) ≤ gaussianQuadForm 0 1 x} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_Ioi] at hx
    simp only [Set.mem_ofPred_eq, gaussianQuadForm_one, sub_zero, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hmeas_eval : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by fun_prop
  have hprob_ge : (gaussianReal 0 1).real (Set.Ioi (5 : ℝ)) ≤
      (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).real
        {x | 1 + (24 : ℝ) ≤ gaussianQuadForm 0 1 x} := by
    have heq : (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).real
        ((fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Set.Ioi (5 : ℝ)) =
        (gaussianReal 0 1).real (Set.Ioi (5 : ℝ)) := by
      rw [← map_measureReal_apply_of_aemeasurable hmeas_eval.aemeasurable measurableSet_Ioi,
        hmp.map_eq]
    exact heq ▸ measureReal_mono hsub
  have htail := mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
    (m := 0) (s := 5) (t := 1) (1 : ℝ≥0) (by norm_num)
  have hpdf : (1 : ℝ) * gaussianPDFReal 0 1 (5 + 1) = (√(2 * π))⁻¹ * Real.exp (-18) := by
    rw [one_mul, gaussianPDFReal]; norm_num
  rw [hpdf] at htail
  have hsqrt_lt : √(2 * π) < Real.exp 2 := by
    have hsq3 : √(2 * π) ≤ 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_le_four])
    exact lt_of_le_of_lt hsq3 (by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)])
  have hexp_inv : Real.exp (-2) < (√(2 * π))⁻¹ := by
    rw [Real.exp_neg, inv_lt_inv₀ (Real.exp_pos 2) (Real.sqrt_pos.mpr (by positivity))]
    exact hsqrt_lt
  have hexp20 : Real.exp (-20) < (√(2 * π))⁻¹ * Real.exp (-18) := by
    calc Real.exp (-20) = Real.exp (-2) * Real.exp (-18) := by rw [← Real.exp_add]; norm_num
      _ < (√(2 * π))⁻¹ * Real.exp (-18) := mul_lt_mul_of_pos_right hexp_inv (Real.exp_pos (-18))
  linarith [Real.exp_lt_exp.mpr (by norm_num : (-72 : ℝ) < -20)]

/-- **Anisotropic `Fin 2` non-vacuity witness**: constructs a nonzero center `m`, non-identity
positive definite covariance `Γ = diag(1, 2)`, and non-identity positive definite weight matrix
`M = diag(3, 1)` on `EuclideanSpace ℝ (Fin 2)` with exact expectation `5`, exact variance `26`,
sub-Gaussian tail bound `exp (-1 / 104)`, and Cantelli bound `26 / 27` at `t = 1`. -/
theorem exists_fin2_gaussianQuadForm_moments_and_concentration_witness :
    ∃ (m : EuclideanSpace ℝ (Fin 2)) (Γ M : Matrix (Fin 2) (Fin 2) ℝ),
      m ≠ 0 ∧ Γ.PosDef ∧ M.PosDef ∧ Γ ≠ 1 ∧ M ≠ 1 ∧
      (∫ x, gaussianQuadForm m M x ∂multivariateGaussian m Γ) = 5 ∧
      Var[gaussianQuadForm m M; multivariateGaussian m Γ] = 26 ∧
      (multivariateGaussian m Γ).real {x | 6 ≤ gaussianQuadForm m M x} ≤
        Real.exp (-1 / 104) ∧
      (multivariateGaussian m Γ).real {x | 6 ≤ gaussianQuadForm m M x} ≤ 26 / 27 := by
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
  have hm_ne : m ≠ 0 := fun h ↦ by
    have h0 : m 0 = 0 := congr_fun (congr_arg WithLp.ofLp h) 0; simp [m] at h0
  have hΓ_pd : Γ.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hM_pd : M.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hΓ_ne : Γ ≠ 1 := fun h ↦ by have h11 := congr_fun (congr_fun h 1) 1; simp [Γ] at h11
  have hM_ne : M ≠ 1 := fun h ↦ by have h00 := congr_fun (congr_fun h 0) 0; simp [M] at h00
  have hlaw : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian m Γ) (multivariateGaussian m Γ) := ⟨aemeasurable_id, Measure.map_id⟩
  have htr1 : (M * Γ).trace = 5 := by
    simp [M, Γ, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  have htr2 : ((M * Γ) ^ 2).trace = 13 := by
    simp [sq, M, Γ, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  have hM_sym : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM_pd.isHermitian
  have hmean : (∫ x, gaussianQuadForm m M x ∂multivariateGaussian m Γ) = 5 := by
    simpa [htr1] using integral_gaussianQuadForm hΓ_pd.posSemidef hM_sym hlaw
  have hvar : Var[gaussianQuadForm m M; multivariateGaussian m Γ] = 26 := by
    change Var[fun x ↦ gaussianQuadForm m M (id x); multivariateGaussian m Γ] = 26
    rw [variance_gaussianQuadForm hΓ_pd.posSemidef hM_sym hlaw, htr2]; norm_num
  have hnorm_le : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (CFC.sqrt M * Γ * CFC.sqrt M)‖ * 1 ≤
      ((M * Γ) ^ 2).trace := by
    open scoped Matrix.Norms.L2Operator in
    have hΛ_psd : (CFC.sqrt M * Γ * CFC.sqrt M).PosSemidef := by
      simpa only [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian.eq] using
        hΓ_pd.posSemidef.conjTranspose_mul_mul_same (CFC.sqrt M)
    rw [Matrix.l2_opNorm_toEuclideanCLM, mul_one, htr2]
    have hle_tr := hΛ_psd.l2_opNorm_le_trace
    rw [hM_pd.posSemidef.trace_sqrt_mul_mul_sqrt Γ, Matrix.trace_mul_comm Γ M, htr1] at hle_tr
    linarith
  have hexp : (multivariateGaussian m Γ).real {x | 6 ≤ gaussianQuadForm m M x} ≤
      Real.exp (-1 / 104) := by
    have hb := measureReal_gaussianQuadForm_ge_le_exp_of_le hΓ_pd.posSemidef
      hM_pd.posSemidef hlaw (t := 1) zero_le_one hnorm_le
    rw [htr1, htr2] at hb
    norm_num at hb ⊢
    exact hb
  have hcant : (multivariateGaussian m Γ).real {x | 6 ≤ gaussianQuadForm m M x} ≤ 26 / 27 := by
    have hc := measureReal_gaussianQuadForm_ge_le_cantelli hΓ_pd.posSemidef hM_sym hlaw
      (t := 1) zero_lt_one
    rw [htr1, htr2] at hc
    norm_num at hc ⊢
    exact hc
  exact ⟨m, Γ, M, hm_ne, hΓ_pd, hM_pd, hΓ_ne, hM_ne, hmean, hvar, hexp, hcant⟩

end SharpnessAndWitnesses

end ProbabilityTheory

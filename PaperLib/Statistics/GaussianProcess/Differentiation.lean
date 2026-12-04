/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import PaperLib.Statistics.GaussianProcess.Calibration

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Mean-Square Differentiation of Gaussian Processes

This module develops $L^2$ (mean-square) differentiation for Gaussian processes: $L^2$
completeness and closure of `HasGaussianLaw` and `IsGaussianProcess`, mixed kernel derivatives
and cross-Hessian positive semidefiniteness, mean-square convergence of directional difference
quotients and Fréchet derivative moments, joint value-gradient Gaussian laws on
`EuclideanSpace ℝ ι`, and examples illustrating the $C^2$-regularity hypothesis.

## Main definitions

* `ProbabilityTheory.kernelCrossDeriv`: directional cross-derivative of `K : E → E → ℝ` in its
  second argument.
* `ProbabilityTheory.kernelCrossHessian`: directional mixed second derivative (cross-Hessian) of
  `K : E → E → ℝ`.
* `ProbabilityTheory.kernelGradRight`: right gradient of `K` on `EuclideanSpace ℝ ι`.
* `ProbabilityTheory.kernelCrossHessianMatrix`: cross-Hessian matrix of `K` on
  `EuclideanSpace ℝ ι`.

## Main results

* `ProbabilityTheory.tendsto_l2_of_ae_tendsto_of_cauchy`,
  `ProbabilityTheory.tendsto_integral_of_tendsto_l2`,
  `ProbabilityTheory.tendsto_covariance_of_tendsto_l2`: $L^2$ completeness and moment convergence.
* `ProbabilityTheory.HasGaussianLaw.of_tendsto_l2`,
  `ProbabilityTheory.IsGaussianProcess.of_tendsto_l2`: closure of Gaussian laws and processes
  under $L^2$ limits.
* `ProbabilityTheory.tendsto_mixedDiffQuot_of_contDiff_two`,
  `ProbabilityTheory.kernelCrossHessian_symm`,
  `ProbabilityTheory.isCovarianceKernel_kernelCrossHessianMatrix`,
  `ProbabilityTheory.posSemidef_kernelCrossHessianMatrix`: mixed difference-quotient limits,
  symmetry, and cross-Hessian positive semidefiniteness for $C^2$ covariance kernels.
* `ProbabilityTheory.IsMeanCovGaussianProcess.tendsto_l2_diffQuot`,
  `ProbabilityTheory.IsMeanCovGaussianProcess.integral_fderiv`,
  `ProbabilityTheory.IsMeanCovGaussianProcess.covariance_eval_fderiv`,
  `ProbabilityTheory.IsMeanCovGaussianProcess.covariance_fderiv`: mean-square convergence and
  moments of pathwise Fréchet derivatives.
* `ProbabilityTheory.IsMeanCovGaussianProcess.gradient_isMeanCovGaussianProcess`,
  `ProbabilityTheory.IsMeanCovGaussianProcess.joint_gradient_isMeanCovGaussianProcess`,
  `ProbabilityTheory.IsMeanCovGaussianProcess.hasLaw_gradient`,
  `ProbabilityTheory.IsMeanCovGaussianProcess.covMatrix_map_gradient`,
  `ProbabilityTheory.IsMeanCovGaussianProcess.hasLaw_eval_gradient`,
  `ProbabilityTheory.IsMeanCovGaussianProcess.indepFun_eval_gradient_of_indepFun`: joint
  value-gradient Gaussian process laws and independence inheritance on `EuclideanSpace ℝ ι`.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007,
  doi:10.1007/978-0-387-48116-6.
* R. J. Adler, *An Introduction to Continuity, Extrema, and Related Topics for General Gaussian
  Processes*, Institute of Mathematical Statistics, 1990, doi:10.1214/lnms/1215467924.
* C. E. Rasmussen and C. K. I. Williams, *Gaussian Processes for Machine Learning*, MIT Press,
  2006, ISBN 978-0-262-18253-9.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Gaussian closure and moment convergence under $L^2$ limits -/

section L2Closure

private lemma pi_norm_sq_le_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] (x : ι → E) :
    ‖x‖ ^ 2 ≤ ∑ i : ι, ‖x i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖)
      (Finset.mem_univ i))) 2).trans_eq (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma norm_toLp_eq_sqrt_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ‖hf.toLp f‖ = Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
  exact congrArg Real.sqrt (integral_congr_ae (hf.coeFn_toLp.mono fun ω hω ↦ by simp [hω, sq]))

private lemma tendsto_toLp_of_tendsto_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {U_k : ℕ → Ω → ℝ} {U : Ω → ℝ} (hUk : ∀ k, MemLp (U_k k) 2 P)
    (hU : MemLp U 2 P) (hl2 : Tendsto (fun k ↦ ∫ ω, (U_k k ω - U ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (hUk k).toLp (U_k k)) atTop (𝓝 (hU.toLp U)) := by
  have hnorm (k : ℕ) :
      ‖(hUk k).toLp (U_k k) - hU.toLp U‖ = Real.sqrt (∫ ω, (U_k k ω - U ω) ^ 2 ∂P) := by
    rw [← MemLp.toLp_sub (hUk k) hU, norm_toLp_eq_sqrt_integral_sq ((hUk k).sub hU)]; rfl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, hnorm, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hl2

/-- If `Z_k : ℕ → Ω → ℝ` lies in `L²(P)`, converges `P`-a.e. to `Z`, and is Cauchy in `L²(P)`,
then `Z` lies in `L²(P)` and `Z_k` converges to `Z` in `L²(P)`. -/
theorem tendsto_l2_of_ae_tendsto_of_cauchy {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z_k : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hZk : ∀ k, MemLp (Z_k k) 2 P)
    (h_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Z_k k ω) atTop (𝓝 (Z ω)))
    (h_cauchy : Tendsto (fun p : ℕ × ℕ ↦ ∫ ω, (Z_k p.1 ω - Z_k p.2 ω) ^ 2 ∂P) atTop (𝓝 0)) :
    MemLp Z 2 P ∧ Tendsto (fun k ↦ ∫ ω, (Z_k k ω - Z ω) ^ 2 ∂P) atTop (𝓝 0) := by
  -- Step 1: A.e. measurability and Fatou tail bound on L² errors
  have hZ_meas : AEStronglyMeasurable Z P :=
    (aemeasurable_of_tendsto_metrizable_ae' (fun k ↦ (hZk k).aemeasurable)
      h_ae).aestronglyMeasurable
  have hfatou (k : ℕ) : ∫⁻ ω, ENNReal.ofReal ((Z_k k ω - Z ω) ^ 2) ∂P ≤
      liminf (fun m ↦ ENNReal.ofReal (∫ ω, (Z_k k ω - Z_k m ω) ^ 2 ∂P)) atTop := by
    rw [lintegral_congr_ae (h_ae.mono fun ω hω ↦ (ENNReal.continuous_ofReal.continuousAt.tendsto
      |>.comp ((tendsto_const_nhds.sub hω).pow 2)).liminf_eq.symm)]
    refine (lintegral_liminf_le' fun m ↦ ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (((hZk k).aemeasurable.sub (hZk m).aemeasurable).pow_const 2)).trans_eq ?_
    congr 1
    ext m
    exact (ofReal_integral_eq_lintegral_ofReal ((hZk k).sub (hZk m)).integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  have hbound (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ k ≥ N,
      ∫⁻ ω, ENNReal.ofReal ((Z_k k ω - Z ω) ^ 2) ∂P ≤ ENNReal.ofReal ε := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h_cauchy (Iic_mem_nhds hε))
    exact ⟨max N.1 N.2, fun k hk ↦ (hfatou k).trans (Filter.liminf_le_of_frequently_le
      (eventually_atTop.mpr ⟨max N.1 N.2, fun m hm ↦ ENNReal.ofReal_le_ofReal (hN (k, m)
        ⟨(le_max_left _ _).trans hk, (le_max_right _ _).trans hm⟩)⟩).frequently)⟩
  -- Step 2: Membership Z ∈ L²(P) using ε = 1
  obtain ⟨k₀, hk₀⟩ := hbound 1 zero_lt_one
  have ha : AEStronglyMeasurable (fun ω ↦ Z_k k₀ ω - Z ω) P :=
    (hZk k₀).aestronglyMeasurable.sub hZ_meas
  have hdiff_mem : MemLp (fun ω ↦ Z_k k₀ ω - Z ω) 2 P := (memLp_two_iff_integrable_sq ha).mpr
    ⟨ha.pow 2, by
      rw [hasFiniteIntegral_iff_eNorm]
      simpa [Real.eNorm_of_nonneg (sq_nonneg _)] using
        (hk₀ k₀ le_rfl).trans_lt ENNReal.ofReal_lt_top⟩
  have hZ_mem : MemLp Z 2 P := by
    rw [show Z = fun ω ↦ Z_k k₀ ω - (Z_k k₀ ω - Z ω) from by ext ω; ring]
    exact (hZk k₀).sub hdiff_mem
  -- Step 3: L² convergence Z_k → Z
  refine ⟨hZ_mem, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hbound (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hdiff_k : MemLp (fun ω ↦ Z_k k ω - Z ω) 2 P := (hZk k).sub hZ_mem
  have hle : ∫ ω, (Z_k k ω - Z ω) ^ 2 ∂P ≤ ε / 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (half_pos hε).le, ofReal_integral_eq_lintegral_ofReal
      hdiff_k.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  linarith

/-- Convergence in $L^2(P)$ implies Bochner integral convergence on finite measure spaces. -/
theorem tendsto_integral_of_tendsto_l2 {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z_k : ℕ → Ω → E} {Z : Ω → E} (hZk : ∀ k, MemLp (Z_k k) 2 P) (hZ : MemLp Z 2 P)
    (hl2 : Tendsto (fun k ↦ ∫ ω, ‖Z_k k ω - Z ω‖ ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ ω, Z_k k ω ∂P) atTop (𝓝 (∫ ω, Z ω ∂P)) := by
  let oneL2 : Lp ℝ 2 P := Lp.const 2 P (1 : ℝ)
  have hle (k : ℕ) : dist (∫ ω, Z_k k ω ∂P) (∫ ω, Z ω ∂P) ≤
      ‖oneL2‖ * Real.sqrt (∫ ω, ‖Z_k k ω - Z ω‖ ^ 2 ∂P) := by
    have hdiff : MemLp (fun ω ↦ ‖Z_k k ω - Z ω‖) 2 P := ((hZk k).sub hZ).norm
    have hint : ∫ ω, ‖Z_k k ω - Z ω‖ ∂P = ⟪oneL2, hdiff.toLp _⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 P (1 : ℝ), hdiff.coeFn_toLp] with ω h1 h2
      rw [h1, h2, Real.inner_apply, Function.const_apply, one_mul]
    rw [dist_eq_norm, ← integral_sub ((hZk k).integrable one_le_two) (hZ.integrable one_le_two)]
    exact (norm_integral_le_integral_norm _).trans <| by
      rw [hint, ← norm_toLp_eq_sqrt_integral_sq hdiff]
      exact real_inner_le_norm _ _
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) hle
    (by simpa using tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto 0).comp hl2)))

/-- Convergence in $L^2(P)$ implies covariance convergence on finite measure spaces. -/
theorem tendsto_covariance_of_tendsto_l2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {X_k Y_k : ℕ → Ω → ℝ} {X Y : Ω → ℝ}
    (hXk : ∀ k, MemLp (X_k k) 2 P) (hX : MemLp X 2 P)
    (hYk : ∀ k, MemLp (Y_k k) 2 P) (hY : MemLp Y 2 P)
    (hl2X : Tendsto (fun k ↦ ∫ ω, (X_k k ω - X ω) ^ 2 ∂P) atTop (𝓝 0))
    (hl2Y : Tendsto (fun k ↦ ∫ ω, (Y_k k ω - Y ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun k ↦ cov[X_k k, Y_k k; P]) atTop (𝓝 cov[X, Y; P]) := by
  have hcov (U V : Ω → ℝ) (hU : MemLp U 2 P) (hV : MemLp V 2 P) : cov[U, V; P] =
      ⟪hU.toLp U - Lp.const 2 P (P[U]), hV.toLp V - Lp.const 2 P (P[V])⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hU.toLp U) (Lp.const 2 P (P[U])), Lp.coeFn_sub (hV.toLp V)
      (Lp.const 2 P (P[V])), hU.coeFn_toLp, hV.coeFn_toLp, Lp.coeFn_const 2 P (P[U]),
      Lp.coeFn_const 2 P (P[V])] with ω h1 h2 h3 h4 h5 h6
    rw [h1, h2]
    simp only [Pi.sub_apply, h3, h4, h5, h6, Function.const_apply, Real.inner_apply]
  have hm (U_k : ℕ → Ω → ℝ) (U : Ω → ℝ) (hUk : ∀ k, MemLp (U_k k) 2 P) (hU : MemLp U 2 P)
      (hl2 : Tendsto (fun k ↦ ∫ ω, (U_k k ω - U ω) ^ 2 ∂P) atTop (𝓝 0)) : Tendsto (fun k ↦
      Lp.const 2 P (P[U_k k])) atTop (𝓝 (Lp.const 2 P (P[U]))) := by
    simpa only [Function.comp_def, Lp.constL_apply] using ((Lp.constL 2 P ℝ).continuous.tendsto
      _).comp (tendsto_integral_of_tendsto_l2 hUk hU (by
        simpa [Real.norm_eq_abs, sq_abs] using hl2))
  simpa only [← hcov] using Tendsto.inner (𝕜 := ℝ)
    ((tendsto_toLp_of_tendsto_integral_sq hXk hX hl2X).sub (hm X_k X hXk hX hl2X))
    ((tendsto_toLp_of_tendsto_integral_sq hYk hY hl2Y).sub (hm Y_k Y hYk hY hl2Y))

/-- Random vectors with Gaussian laws converging in $L^2(P)$ have a Gaussian limit. -/
theorem HasGaussianLaw.of_tendsto_l2 {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {Z_k : ℕ → Ω → E} {Z : Ω → E}
    (hZk : ∀ k, HasGaussianLaw (Z_k k) P) (hZ : MemLp Z 2 P)
    (hl2 : Tendsto (fun k ↦ ∫ ω, ‖Z_k k ω - Z ω‖ ^ 2 ∂P) atTop (𝓝 0)) : HasGaussianLaw Z P := by
  have _ : IsProbabilityMeasure P := (hZk 0).isProbabilityMeasure
  rw [hasGaussianLaw_iff_charFunDual_map_eq hZ.aemeasurable]
  intro L
  -- Step 1: L² convergence of scalar linear functionals W_k = L ∘ Z_k
  let W_k : ℕ → Ω → ℝ := fun k ω ↦ L (Z_k k ω)
  let W : Ω → ℝ := fun ω ↦ L (Z ω)
  have hWk_mem : ∀ k, MemLp (W_k k) 2 P := fun k ↦ ((hZk k).map_fun L).memLp_two
  have hW_mem : MemLp W 2 P := hZ.of_le_mul (L.continuous.comp_aestronglyMeasurable
    hZ.aestronglyMeasurable) (ae_of_all _ fun _ ↦ L.le_opNorm _)
  have hW_l2 : Tendsto (fun k ↦ ∫ ω, (W_k k ω - W ω) ^ 2 ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ (integral_mono
      ((hWk_mem k).sub hW_mem).integrable_sq (((hZk k).memLp_two.sub hZ).norm.integrable_sq
      |>.const_mul (‖L‖ ^ 2)) fun ω ↦ ?_).trans_eq (integral_const_mul _ _))
      (by simpa using (tendsto_const_nhds (x := ‖L‖ ^ 2)).mul hl2)
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa [W_k, W, ← map_sub] using L.le_opNorm (Z_k k ω - Z ω)) 2
  -- Step 2: Convergence of dual characteristic functions
  have hchar : Tendsto (fun k ↦ charFunDual (P.map (Z_k k)) L) atTop
      (𝓝 (charFunDual (P.map Z) L)) := by
    have hmap (Y : Ω → E) (hY : AEMeasurable Y P) : charFunDual (P.map Y) L =
        ∫ ω, Complex.exp ((L (Y ω) : ℂ) * Complex.I) ∂P := by
      rw [charFunDual_apply, integral_map hY (by fun_prop)]
    simp_rw [hmap _ (hZk _).aemeasurable, hmap _ hZ.aemeasurable]
    have hF (U : Ω → ℝ) (hU : MemLp U 2 P) : MemLp
        (fun ω ↦ Complex.exp ((U ω : ℂ) * Complex.I)) 2 P := MemLp.of_bound
      ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
        ).comp_aestronglyMeasurable hU.aestronglyMeasurable) 1
      (ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    refine tendsto_integral_of_tendsto_l2 (fun k ↦ hF (W_k k) (hWk_mem k)) (hF W hW_mem)
      (squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hW_l2)
    refine integral_mono ((hF _ (hWk_mem k)).sub (hF _ hW_mem)).norm.integrable_sq
      ((hWk_mem k).sub hW_mem).integrable_sq fun ω ↦ ?_
    have hsub : Complex.exp ((W_k k ω : ℂ) * Complex.I) - Complex.exp ((W ω : ℂ) * Complex.I) =
        Complex.exp ((W ω : ℂ) * Complex.I) * (Complex.exp (Complex.I *
          ((W_k k ω - W ω : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add]
      push_cast
      ring_nf
    refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans_eq (sq_abs _)
    rw [hsub, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)
  -- Step 3: Convergence of mean and variance, and uniqueness of limits
  have hmean := tendsto_integral_of_tendsto_l2 hWk_mem hW_mem (by
    simpa [Real.norm_eq_abs, sq_abs] using hW_l2)
  have hvar : Tendsto (fun k ↦ Var[W_k k; P]) atTop (𝓝 Var[W; P]) := by
    simp_rw [← covariance_self (hWk_mem _).aemeasurable, ← covariance_self hW_mem.aemeasurable]
    exact tendsto_covariance_of_tendsto_l2 hWk_mem hW_mem hWk_mem hW_mem hW_l2 hW_l2
  have hcont : Continuous (fun p : ℝ × ℝ ↦ Complex.exp ((p.1 : ℂ) * Complex.I - (p.2 : ℂ) / 2)) :=
    Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp continuous_fst).mul
      continuous_const).sub ((Complex.continuous_ofReal.comp continuous_snd).div_const 2))
  simpa only [W, Function.comp_def] using tendsto_nhds_unique (hchar.congr fun k ↦
    (hZk k).charFunDual_map_eq_fun L) (hcont.continuousAt.tendsto.comp (hmean.prodMk_nhds hvar))

/-- A Gaussian process limit exists under coordinatewise $L^2(P)$ convergence. -/
theorem IsGaussianProcess.of_tendsto_l2 {Ω T E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X_k : ℕ → T → Ω → E} {X : T → Ω → E} (hXk : ∀ k, IsGaussianProcess (X_k k) P)
    (hX : ∀ t, MemLp (X t) 2 P)
    (hl2 : ∀ t, Tendsto (fun k ↦ ∫ ω, ‖X_k k t ω - X t ω‖ ^ 2 ∂P) atTop (𝓝 0)) :
    IsGaussianProcess X P := by
  refine ⟨fun I ↦ ?_⟩
  have hZk (k : ℕ) : HasGaussianLaw (fun ω ↦ I.restrict (X_k k · ω)) P := (hXk k).hasGaussianLaw I
  have _ : IsProbabilityMeasure P := (hXk 0).isProbabilityMeasure
  have hZ_aem : AEMeasurable (fun ω ↦ I.restrict (X · ω)) P :=
    AEMeasurable.of_eval fun t : I ↦ (hX t.1).aemeasurable
  have hZ_mem : MemLp (fun ω ↦ I.restrict (X · ω)) 2 P := by
    rw [memLp_two_iff_integrable_sq_norm hZ_aem.aestronglyMeasurable]
    exact (integrable_finsetSum Finset.univ fun (t : I) _ ↦ (hX t.1).norm.integrable_sq).mono'
      ((hZ_aem.aestronglyMeasurable.norm).pow 2) (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_of_nonneg (sq_nonneg _)] using pi_norm_sq_le_sum (I.restrict (X · ω)))
  refine HasGaussianLaw.of_tendsto_l2 hZk hZ_mem (squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
    sq_nonneg _) (fun k ↦ ?_) (by
      simpa using tendsto_finsetSum Finset.univ fun (t : I) _ ↦ hl2 t.1))
  have hint (t : I) : Integrable (fun ω ↦ ‖X_k k t.1 ω - X t.1 ω‖ ^ 2) P :=
    (((hXk k).hasGaussianLaw_eval t.1).memLp_two.sub (hX t.1)).norm.integrable_sq
  exact (integral_mono ((hZk k).memLp_two.sub hZ_mem).norm.integrable_sq
    (integrable_finsetSum Finset.univ fun t _ ↦ hint t) fun ω ↦ by
      simpa using pi_norm_sq_le_sum (I.restrict (X_k k · ω) - I.restrict (X · ω))).trans_eq
    (integral_finsetSum Finset.univ fun t _ ↦ hint t)

end L2Closure

/-! ### 2. Kernel mixed derivatives and mixed difference-quotient limits -/

section KernelDerivatives

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional cross-derivative of `K : E → E → ℝ` in its second argument. -/
@[expose] noncomputable def kernelCrossDeriv (K : E → E → ℝ) (x x' v : E) : ℝ :=
  fderiv ℝ (fun y ↦ K x y) x' v

/-- Unfolding equation for `ProbabilityTheory.kernelCrossDeriv`. -/
theorem kernelCrossDeriv_def (K : E → E → ℝ) (x x' : E) :
    kernelCrossDeriv K x x' = fun v ↦ fderiv ℝ (fun y ↦ K x y) x' v := by rfl

/-- Evaluation of `ProbabilityTheory.kernelCrossDeriv`. -/
@[simp, grind =] theorem kernelCrossDeriv_apply (K : E → E → ℝ) (x x' v : E) :
    kernelCrossDeriv K x x' v = fderiv ℝ (fun y ↦ K x y) x' v := by rfl

/-- Directional mixed second derivative (cross-Hessian) of `K : E → E → ℝ`. -/
@[expose] noncomputable def kernelCrossHessian (K : E → E → ℝ) (x x' v w : E) : ℝ :=
  fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ K z y) x' w) x v

/-- Unfolding equation for `ProbabilityTheory.kernelCrossHessian`. -/
theorem kernelCrossHessian_def (K : E → E → ℝ) (x x' : E) : kernelCrossHessian K x x' =
    fun v w ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ K z y) x' w) x v := by rfl

/-- Evaluation of `ProbabilityTheory.kernelCrossHessian`. -/
@[simp, grind =] theorem kernelCrossHessian_apply (K : E → E → ℝ) (x x' v w : E) :
    kernelCrossHessian K x x' v w = fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ K z y) x' w) x v := by
  rfl

private lemma kernelCrossHessian_eq_sndFDeriv {K : E → E → ℝ}
    (hK : ContDiff ℝ 2 (Function.uncurry K)) (x x' v w : E) : kernelCrossHessian K x x' v w =
      fderiv ℝ (fderiv ℝ (Function.uncurry K)) (x, x') (v, 0) (0, w) := by
  have h1 : (fun z ↦ fderiv ℝ (fun y ↦ K z y) x' w) = fun z ↦
      fderiv ℝ (Function.uncurry K) (z, x') (0, w) := funext fun z ↦ by
    simpa [Function.comp_def] using congrArg (fun L : E →L[ℝ] ℝ ↦ L w) (((hK.differentiable
      (by simp)) (z, x')).hasFDerivAt.comp x' (hasFDerivAt_prodMk_right z x')).fderiv
  have hd1 := ((hK.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) (x, x')
  rw [kernelCrossHessian_apply, h1, (by simpa using (hd1.hasFDerivAt.comp x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x x')).clm_apply (hasFDerivAt_const (0, w) x) :
    HasFDerivAt (fun z ↦ fderiv ℝ (Function.uncurry K) (z, x') (0, w)) _ x).fderiv]; simp

/-- Symmetry of `kernelCrossHessian` for symmetric $C^2$ kernels. -/
theorem kernelCrossHessian_symm {K : E → E → ℝ} (hK_symm : ∀ a b, K a b = K b a)
    (hK : ContDiff ℝ 2 (Function.uncurry K)) (x x' v w : E) :
    kernelCrossHessian K x x' v w = kernelCrossHessian K x' x w v := by
  rw [kernelCrossHessian_eq_sndFDeriv hK, kernelCrossHessian_eq_sndFDeriv hK]
  let F : E × E → ℝ := Function.uncurry K
  let swap : E × E →L[ℝ] E × E := (ContinuousLinearMap.snd ℝ E E).prod
    (ContinuousLinearMap.fst ℝ E E)
  have hfderiv_eq (p : E × E) : fderiv ℝ F p = (fderiv ℝ F (swap p)).comp swap := by
    have hc := ((hK.differentiable (by simp)) (swap p)).hasFDerivAt.comp p swap.hasFDerivAt
    rw [show F ∘ swap = F from by ext ⟨a, b⟩; exact hK_symm b a] at hc; exact hc.fderiv
  have hd1 := ((hK.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) (swap (x, x'))
  have heq2 : fderiv ℝ (fderiv ℝ F) (x, x') = ((ContinuousLinearMap.compL ℝ (E × E) (E × E) ℝ
      ).flip swap).comp ((fderiv ℝ (fderiv ℝ F) (swap (x, x'))).comp swap) := by
    conv_lhs => rw [show fderiv ℝ F = fun p ↦ (fderiv ℝ F (swap p)).comp swap from
      funext hfderiv_eq]
    exact (((ContinuousLinearMap.compL ℝ (E × E) (E × E) ℝ).flip swap).hasFDerivAt.comp (x, x')
      (hd1.hasFDerivAt.comp (x, x') swap.hasFDerivAt)).fderiv
  exact (by rw [heq2]; simp [swap] : fderiv ℝ (fderiv ℝ F) (x, x') (v, 0) (0, w) =
    fderiv ℝ (fderiv ℝ F) (x', x) (0, v) (w, 0)).trans (((hK.contDiffAt (x :=
    (x', x))).isSymmSndFDerivAt (by simp)).eq (0, v) (w, 0))

private lemma exists_hasDerivAt_eq_slope_zero {f f' : ℝ → ℝ} {t : ℝ} (ht : t ≠ 0)
    (hf : ∀ r, HasDerivAt f (f' r) r) : ∃ ξ : ℝ, |ξ| < |t| ∧ f' ξ = (f t - f 0) / t := by
  rcases lt_or_gt_of_ne ht with h | h <;> obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope f f' h
    (fun r _ ↦ (hf r).continuousAt.continuousWithinAt) (fun r _ ↦ hf r)
  · exact ⟨ξ, abs_lt.mpr ⟨by linarith [hξ.1, abs_of_neg h], by linarith [hξ.2, abs_of_neg h]⟩,
      by rw [hs]; field_simp [ht]; ring⟩
  · exact ⟨ξ, abs_lt.mpr ⟨by linarith [hξ.1, abs_of_pos h], by linarith [hξ.2, abs_of_pos h]⟩,
      by simpa using hs⟩

/-- **Two-variable mixed difference-quotient limit** via repeated one-dimensional mean-value
theorem for any $C^2$ kernel `K : E → E → ℝ`. -/
theorem tendsto_mixedDiffQuot_of_contDiff_two {K : E → E → ℝ}
    (hK : ContDiff ℝ 2 (Function.uncurry K)) (x x' v w : E) :
    Tendsto (fun p : ℝ × ℝ ↦ (K (x + p.1 • v) (x' + p.2 • w) - K (x + p.1 • v) x' -
        K x (x' + p.2 • w) + K x x') / (p.1 * p.2))
      (𝓝[≠] (0 : ℝ) ×ˢ 𝓝[≠] (0 : ℝ)) (𝓝 (kernelCrossHessian K x x' v w)) := by
  -- Step 1: Continuity of the second Fréchet derivative of K at (x, x')
  let F : E × E → ℝ := Function.uncurry K
  have hF_diff : Differentiable ℝ F := hK.differentiable (by simp)
  have hf1_diff : Differentiable ℝ (fderiv ℝ F) :=
    (hK.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let φ : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (fderiv ℝ F) (x + q.1 • v, x' + q.2 • w) (v, 0) (0, w)
  have hφ_cont : Continuous φ := ((((((hK.fderiv_right (m := 1) (by norm_num)).fderiv_right
    (m := 0) (by norm_num)).continuous).comp ((continuous_const.add (continuous_fst.smul
    continuous_const)).prodMk (continuous_const.add (continuous_snd.smul
    continuous_const)))).clm_apply continuous_const).clm_apply continuous_const)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := (0, 0))) ε hε
  have hbm : Metric.ball (0 : ℝ) δ ∩ ({0}ᶜ : Set ℝ) ∈ 𝓝[≠] (0 : ℝ) :=
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos)) self_mem_nhdsWithin
  filter_upwards [Filter.prod_mem_prod hbm hbm] with p ⟨⟨htb, htn⟩, ⟨hsb, hsn⟩⟩
  -- Step 2: Apply 1D mean-value theorem in the first variable
  let g : ℝ → ℝ := fun τ ↦ K (x + τ • v) (x' + p.2 • w) - K (x + τ • v) x'
  have hg (τ : ℝ) : HasDerivAt g (fderiv ℝ F (x + τ • v, x' + p.2 • w) (v, 0) -
      fderiv ℝ F (x + τ • v, x') (v, 0)) τ := by
    have htx : HasDerivAt (fun τ : ℝ ↦ x + τ • v) v τ := by
      simpa using ((hasDerivAt_id τ).smul_const v).const_add x
    exact ((hF_diff _).hasFDerivAt.comp_hasDerivAt τ (htx.prodMk (hasDerivAt_const τ _))).sub
      ((hF_diff _).hasFDerivAt.comp_hasDerivAt τ (htx.prodMk (hasDerivAt_const τ _)))
  obtain ⟨ξ, hξ_lt, hξ_eq⟩ := exists_hasDerivAt_eq_slope_zero htn hg
  -- Step 3: Apply 1D mean-value theorem in the second variable and use symmetry of D²F
  let hfun : ℝ → ℝ := fun σ ↦ fderiv ℝ F (x + ξ • v, x' + σ • w) (v, 0)
  have hh (σ : ℝ) : HasDerivAt hfun (fderiv ℝ (fderiv ℝ F) (x + ξ • v, x' + σ • w) (0, w)
      (v, 0)) σ := by
    have hsy : HasDerivAt (fun σ : ℝ ↦ x' + σ • w) w σ := by
      simpa using ((hasDerivAt_id σ).smul_const w).const_add x'
    simpa [hfun, Function.comp_def] using ((hf1_diff _).hasFDerivAt.clm_apply
      (hasFDerivAt_const (v, (0 : E)) _)).comp_hasDerivAt σ ((hasDerivAt_const σ _).prodMk hsy)
  obtain ⟨η, hη_lt, hη_eq⟩ := exists_hasDerivAt_eq_slope_zero hsn hh
  have heq : (K (x + p.1 • v) (x' + p.2 • w) - K (x + p.1 • v) x' - K x (x' + p.2 • w) + K x x')
      / (p.1 * p.2) = fderiv ℝ (fderiv ℝ F) (x + ξ • v, x' + η • w) (v, 0) (0, w) := by
    calc _ = ((g p.1 - g 0) / p.1) / p.2 := by simp [g]; ring
      _ = (hfun p.2 - hfun 0) / p.2 := by rw [← hξ_eq]; simp [hfun]
      _ = _ := hη_eq.symm.trans (((hK.contDiffAt (x := (x + ξ • v, x' + η • w))).isSymmSndFDerivAt
          (by simp)).eq (0, w) (v, 0))
  rw [heq, kernelCrossHessian_eq_sndFDeriv hK]
  simpa only [φ, zero_smul, add_zero] using hδ (x := (ξ, η)) (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt (hξ_lt.trans (by simpa [Real.dist_eq] using htb))
      (hη_lt.trans (by simpa [Real.dist_eq] using hsb)))

end Normed

private lemma tendsto_one_div_succ :
    Tendsto (fun k : ℕ ↦ (1 / (k + 1 : ℝ))) atTop (𝓝[≠] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun _ ↦ one_div_ne_zero (by positivity)⟩

section Euclidean

variable {ι : Type*} [Fintype ι]

/-- Right gradient of a kernel `K` on `EuclideanSpace ℝ ι` in its second argument. -/
@[expose] noncomputable def kernelGradRight (K : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (x x' : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := gradient (fun y ↦ K x y) x'

/-- Unfolding equation for `ProbabilityTheory.kernelGradRight`. -/
theorem kernelGradRight_def (K : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (x x' : EuclideanSpace ℝ ι) : kernelGradRight K x x' = gradient (fun y ↦ K x y) x' := by rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.kernelGradRight`. -/
@[simp, grind =] theorem kernelGradRight_apply (K : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (x x' : EuclideanSpace ℝ ι) (i : ι) :
    kernelGradRight K x x' i = gradient (fun y ↦ K x y) x' i := by rfl

private lemma gradient_apply_eq_fderiv [DecidableEq ι] (g : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    gradient g x i = fderiv ℝ g x (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

/-- Coordinate `i` of `kernelGradRight K x x'` equals `kernelCrossDeriv` along `eᵢ`. -/
theorem kernelGradRight_apply_eq_kernelCrossDeriv [DecidableEq ι]
    (K : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) (x x' : EuclideanSpace ℝ ι) (i : ι) :
    kernelGradRight K x x' i = kernelCrossDeriv K x x' (EuclideanSpace.single i 1) :=
  gradient_apply_eq_fderiv (fun y ↦ K x y) x' i

/-- Cross-Hessian matrix of `K` on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def kernelCrossHessianMatrix [DecidableEq ι]
    (K : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) (x x' : EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ := Matrix.of fun i j ↦
  kernelCrossHessian K x x' (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Unfolding equation for `ProbabilityTheory.kernelCrossHessianMatrix`. -/
theorem kernelCrossHessianMatrix_def [DecidableEq ι]
    (K : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) (x x' : EuclideanSpace ℝ ι) :
    kernelCrossHessianMatrix K x x' = Matrix.of fun i j ↦ kernelCrossHessian K x x'
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.kernelCrossHessianMatrix`. -/
@[simp, grind =] theorem kernelCrossHessianMatrix_apply [DecidableEq ι]
    (K : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) (x x' : EuclideanSpace ℝ ι) (i j : ι) :
    kernelCrossHessianMatrix K x x' i j = fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ K z y) x'
      (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) := by rfl

/-- Entrywise identification of `kernelCrossHessianMatrix` with `kernelCrossHessian`. -/
theorem kernelCrossHessianMatrix_apply_eq [DecidableEq ι]
    (K : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) (x x' : EuclideanSpace ℝ ι) (i j : ι) :
    kernelCrossHessianMatrix K x x' i j = kernelCrossHessian K x x'
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by rfl

/-- The cross-Hessian kernel `((x, i), (x', j)) ↦ kernelCrossHessianMatrix K x x' i j` is a
positive-semidefinite covariance kernel whenever `K` is a $C^2$ covariance kernel. -/
theorem isCovarianceKernel_kernelCrossHessianMatrix [DecidableEq ι]
    {K : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ} (hK : IsCovarianceKernel K)
    (hKc : ContDiff ℝ 2 (Function.uncurry K)) : IsCovarianceKernel
      (fun (a b : EuclideanSpace ℝ ι × ι) ↦ kernelCrossHessianMatrix K a.1 b.1 a.2 b.2) := by
  intro I
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun a b ↦ ?_) fun c ↦ ?_
  · -- Step 1: Symmetry of the cross-Hessian kernel
    simp only [star_trivial, Matrix.of_apply, kernelCrossHessianMatrix_apply_eq]
    exact kernelCrossHessian_symm (fun u v ↦ hK.symm u v) hKc b.1.1 a.1.1 _ _
  · -- Step 2: Express the quadratic form as the limit of finite-difference Gram quadratic forms
    let e : ι → EuclideanSpace ℝ ι := fun i ↦ EuclideanSpace.single i 1
    let u : ℕ → I ⊕ I → EuclideanSpace ℝ ι := fun n s ↦ match s with
      | Sum.inl a => a.1.1 + (1 / (n + 1 : ℝ)) • e a.1.2
      | Sum.inr a => a.1.1
    let w : ℕ → I ⊕ I → ℝ := fun n s ↦ match s with
      | Sum.inl a => (1 / (n + 1 : ℝ))⁻¹ * c a
      | Sum.inr a => -((1 / (n + 1 : ℝ))⁻¹ * c a)
    have hquad (n : ℕ) : star (w n) ⬝ᵥ ((Matrix.of fun p q : I ⊕ I ↦ K (u n p) (u n q)) *ᵥ
        w n) = ∑ a : I, ∑ b : I, c a * c b * ((K (a.1.1 + (1 / (n + 1 : ℝ)) • e a.1.2)
          (b.1.1 + (1 / (n + 1 : ℝ)) • e b.1.2) - K (a.1.1 + (1 / (n + 1 : ℝ)) • e a.1.2) b.1.1
          - K a.1.1 (b.1.1 + (1 / (n + 1 : ℝ)) • e b.1.2) + K a.1.1 b.1.1) /
          ((1 / (n + 1 : ℝ)) * (1 / (n + 1 : ℝ)))) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_sum_type,
        u, w]
      simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hh : (1 / (n + 1 : ℝ)) ≠ 0 := one_div_ne_zero (by positivity)
      field_simp [hh]
      ring
    have hrhs : star c ⬝ᵥ ((Matrix.of fun a b : I ↦
        kernelCrossHessianMatrix K a.1.1 b.1.1 a.1.2 b.1.2) *ᵥ c) =
        ∑ a : I, ∑ b : I, c a * c b * kernelCrossHessian K a.1.1 b.1.1 (e a.1.2) (e b.1.2) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply,
        kernelCrossHessianMatrix_apply_eq, e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hlim : Tendsto (fun n : ℕ ↦ star (w n) ⬝ᵥ ((Matrix.of fun p q : I ⊕ I ↦
        K (u n p) (u n q)) *ᵥ w n)) atTop (𝓝 (star c ⬝ᵥ ((Matrix.of fun a b : I ↦
          kernelCrossHessianMatrix K a.1.1 b.1.1 a.1.2 b.1.2) *ᵥ c))) := by
      simp_rw [hquad]
      rw [hrhs]
      refine tendsto_finsetSum Finset.univ fun a _ ↦ tendsto_finsetSum Finset.univ fun b _ ↦ ?_
      have hc := (tendsto_mixedDiffQuot_of_contDiff_two hKc a.1.1 b.1.1 (e a.1.2) (e b.1.2)).comp
        (tendsto_one_div_succ.prodMk tendsto_one_div_succ)
      dsimp only [Function.comp_def] at hc
      exact tendsto_const_nhds.mul hc
    exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ((hK.comp (u n) Finset.univ).submatrix
      (fun s : I ⊕ I ↦ ⟨s, Finset.mem_univ s⟩)).dotProduct_mulVec_nonneg (w n))

/-- For any $C^2$ covariance kernel `K` on `EuclideanSpace ℝ ι`, `kernelCrossHessianMatrix K x x`
is positive semidefinite. -/
theorem posSemidef_kernelCrossHessianMatrix [DecidableEq ι]
    {K : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ} (hK : IsCovarianceKernel K)
    (hKc : ContDiff ℝ 2 (Function.uncurry K)) (x : EuclideanSpace ℝ ι) :
    (kernelCrossHessianMatrix K x x).PosSemidef :=
  ((isCovarianceKernel_kernelCrossHessianMatrix hK hKc).comp (fun i : ι ↦ (x, i))
    Finset.univ).submatrix fun i : ι ↦ ⟨i, Finset.mem_univ i⟩

end Euclidean

end KernelDerivatives

/-! ### 3. Mean-square difference quotients and Fréchet derivative moments -/

section GPDifferentiation

namespace IsMeanCovGaussianProcess

section FDerivMoments

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : E → Ω → ℝ} {m : E → ℝ} {K : E → E → ℝ}

private lemma memLp_diffQuot (hX : IsMeanCovGaussianProcess X m K P) (x v : E) (h : ℝ) :
    MemLp (fun ω ↦ (X (x + h • v) ω - X x ω) / h) 2 P := by
  simpa [div_eq_inv_mul] using ((hX.isGaussianProcess.hasGaussianLaw_eval _).memLp_two.sub
    (hX.isGaussianProcess.hasGaussianLaw_eval _).memLp_two).const_mul h⁻¹

private lemma integral_diffQuot (hX : IsMeanCovGaussianProcess X m K P) (x v : E) (h : ℝ) :
    ∫ ω, (X (x + h • v) ω - X x ω) / h ∂P = (m (x + h • v) - m x) / h := by
  have _ : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  rw [integral_div, integral_sub (hX.isGaussianProcess.hasGaussianLaw_eval _).integrable
    (hX.isGaussianProcess.hasGaussianLaw_eval _).integrable, hX.integral_eq, hX.integral_eq]

private lemma covariance_diffQuot (hX : IsMeanCovGaussianProcess X m K P) (x x' v w : E)
    (t s : ℝ) : cov[fun ω ↦ (X (x + t • v) ω - X x ω) / t,
      fun ω ↦ (X (x' + s • w) ω - X x' ω) / s; P] =
    (K (x + t • v) (x' + s • w) - K (x + t • v) x' - K x (x' + s • w) + K x x') / (t * s) := by
  have _ : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  rw [covariance_fun_div_left, covariance_fun_div_right, covariance_fun_sub_fun_sub
    (hX.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    (hX.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    (hX.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    (hX.isGaussianProcess.hasGaussianLaw_eval _).memLp_two,
    hX.covariance_eq, hX.covariance_eq, hX.covariance_eq, hX.covariance_eq, div_div, mul_comm s t]

private lemma tendsto_slope_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {x : F} (v : F) (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun h : ℝ ↦ (f (x + h • v) - f x) / h) (𝓝[≠] 0) (𝓝 (fderiv ℝ f x v)) := by
  have h0 : HasDerivAt (fun h : ℝ ↦ x + h • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact (hasDerivAt_iff_tendsto_slope.mp (hf0.comp_hasDerivAt 0 h0)).congr fun _ ↦ by
    simp [slope_def_field]

private lemma tendsto_l2_cauchy_diffQuot (hX : IsMeanCovGaussianProcess X m K P) {x : E} (v : E)
    (hm : DifferentiableAt ℝ m x) (hK : ContDiff ℝ 2 (Function.uncurry K)) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ ω, ((X (x + p.1 • v) ω - X x ω) / p.1 -
        (X (x + p.2 • v) ω - X x ω) / p.2) ^ 2 ∂P)
      (𝓝[≠] (0 : ℝ) ×ˢ 𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have _ : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  -- Step 1: Bias-variance decomposition of E[(D t - D s)²]
  let D : ℝ → Ω → ℝ := fun t ω ↦ (X (x + t • v) ω - X x ω) / t
  have hsq_eq (t s : ℝ) : ∫ ω, (D t ω - D s ω) ^ 2 ∂P = (cov[D t, D t; P] - cov[D t, D s; P] -
      cov[D s, D t; P] + cov[D s, D s; P]) +
      ((m (x + t • v) - m x) / t - (m (x + s • v) - m x) / s) ^ 2 := by
    have ht := memLp_diffQuot hX x v t
    have hs := memLp_diffQuot hX x v s
    have hvar := variance_eq_sub (ht.sub hs)
    have hcov : Var[D t - D s; P] = cov[D t, D t; P] - cov[D t, D s; P] -
        cov[D s, D t; P] + cov[D s, D s; P] := by
      rw [← covariance_self (ht.sub hs).aemeasurable, covariance_sub_sub ht hs ht hs]
    have hint : ∫ ω, (D t - D s) ω ∂P = (m (x + t • v) - m x) / t - (m (x + s • v) - m x) / s :=
      by
        simp only [Pi.sub_apply]
        rw [integral_sub (ht.integrable one_le_two) (hs.integrable one_le_two),
          integral_diffQuot hX x v t, integral_diffQuot hX x v s]
    dsimp only [Pi.sub_apply, Pi.pow_apply] at hvar hint
    rw [hcov, hint] at hvar
    linarith only [hvar]
  -- Step 2: Pass to the limit as (t, s) → (0, 0)
  have h_cov_lim : Tendsto (fun p : ℝ × ℝ ↦ cov[D p.1, D p.2; P])
      (𝓝[≠] (0 : ℝ) ×ˢ 𝓝[≠] (0 : ℝ)) (𝓝 (kernelCrossHessian K x x v v)) := by
    rw [show (fun p : ℝ × ℝ ↦ cov[D p.1, D p.2; P]) = fun p : ℝ × ℝ ↦
        (K (x + p.1 • v) (x + p.2 • v) - K (x + p.1 • v) x - K x (x + p.2 • v) + K x x) /
          (p.1 * p.2) from funext fun p ↦ covariance_diffQuot hX x x v v p.1 p.2]
    exact tendsto_mixedDiffQuot_of_contDiff_two hK x x v v
  have hc {f g : ℝ × ℝ → ℝ} (hf : Tendsto f (𝓝[≠] (0 : ℝ) ×ˢ 𝓝[≠] (0 : ℝ)) (𝓝[≠] 0))
      (hg : Tendsto g (𝓝[≠] (0 : ℝ) ×ˢ 𝓝[≠] (0 : ℝ)) (𝓝[≠] 0)) : Tendsto (fun p : ℝ × ℝ ↦
        cov[D (f p), D (g p); P]) (𝓝[≠] (0 : ℝ) ×ˢ 𝓝[≠] (0 : ℝ))
        (𝓝 (kernelCrossHessian K x x v v)) := by
    simpa only [Function.comp_def] using h_cov_lim.comp (hf.prodMk hg)
  have htot := (((hc tendsto_fst tendsto_fst).sub h_cov_lim).sub
    (hc tendsto_snd tendsto_fst)).add (hc tendsto_snd tendsto_snd) |>.add
    ((((tendsto_slope_add_smul v hm).comp (tendsto_fst (g := 𝓝[≠] (0 : ℝ)))).sub
      ((tendsto_slope_add_smul v hm).comp (tendsto_snd (f := 𝓝[≠] (0 : ℝ))))).pow 2)
  rw [show kernelCrossHessian K x x v v - kernelCrossHessian K x x v v -
      kernelCrossHessian K x x v v + kernelCrossHessian K x x v v +
      (fderiv ℝ m x v - fderiv ℝ m x v) ^ 2 = 0 by ring] at htot
  exact htot.congr fun p ↦ (hsq_eq p.1 p.2).symm

/-- **Mean-square convergence of directional difference quotients**: `ω ↦ fderiv ℝ (X · ω) x v`
lies in `L²(P)` and is the $L^2(P)$ limit of directional difference quotients as `h → 0`. -/
theorem tendsto_l2_diffQuot (hX : IsMeanCovGaussianProcess X m K P) {x : E} (v : E)
    (hm : DifferentiableAt ℝ m x) (hK : ContDiff ℝ 2 (Function.uncurry K))
    (hX_diff : ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun y ↦ X y ω) x) :
    MemLp (fun ω ↦ fderiv ℝ (fun y ↦ X y ω) x v) 2 P ∧ Tendsto (fun h : ℝ ↦
        ∫ ω, ((X (x + h • v) ω - X x ω) / h - fderiv ℝ (fun y ↦ X y ω) x v) ^ 2 ∂P)
      (𝓝[≠] 0) (𝓝 0) := by
  -- Step 1: L² completeness along the sequence h_k = 1 / (k + 1)
  let h_seq : ℕ → ℝ := fun k ↦ 1 / (k + 1 : ℝ)
  let Z_k : ℕ → Ω → ℝ := fun k ω ↦ (X (x + h_seq k • v) ω - X x ω) / h_seq k
  let Z : Ω → ℝ := fun ω ↦ fderiv ℝ (fun y ↦ X y ω) x v
  have h_seq_cauchy := (tendsto_l2_cauchy_diffQuot hX v hm hK).comp
    ((tendsto_one_div_succ.comp tendsto_fst).prodMk (tendsto_one_div_succ.comp tendsto_snd))
  dsimp only [Function.comp_def] at h_seq_cauchy
  rw [Filter.prod_atTop_atTop_eq] at h_seq_cauchy
  obtain ⟨hZ_mem, hZ_seq⟩ := tendsto_l2_of_ae_tendsto_of_cauchy
    (fun k ↦ memLp_diffQuot hX x v (h_seq k))
    (hX_diff.mono fun ω hω ↦ (tendsto_slope_add_smul v hω).comp tendsto_one_div_succ) h_seq_cauchy
  -- Step 2: Extend L² convergence from h_k to continuous h → 0 via Cauchyness
  refine ⟨hZ_mem, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨P₁, hP₁, P₂, hP₂, hP₁₂⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (tendsto_l2_cauchy_diffQuot hX v hm hK) (ε / 4) (by positivity))
  have hZ_ev : ∀ᶠ k in atTop, ∫ ω, (Z_k k ω - Z ω) ^ 2 ∂P < ε / 4 := by
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hZ_seq (ε / 4) (by positivity))]
      with k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hk
  obtain ⟨k, hkP, hk_seq⟩ := ((tendsto_one_div_succ.eventually (hP₁.and hP₂)).and hZ_ev).exists
  filter_upwards [hP₁] with t ht
  let D_t : Ω → ℝ := fun ω ↦ (X (x + t • v) ω - X x ω) / t
  have h1 : Integrable (fun ω ↦ (D_t ω - Z ω) ^ 2) P :=
    (show MemLp (fun ω ↦ D_t ω - Z ω) 2 P from (memLp_diffQuot hX x v t).sub hZ_mem).integrable_sq
  have h2a : Integrable (fun ω ↦ 2 * (D_t ω - Z_k k ω) ^ 2) P :=
    ((memLp_diffQuot hX x v t).sub (memLp_diffQuot hX x v (h_seq k))).integrable_sq.const_mul 2
  have h2b : Integrable (fun ω ↦ 2 * (Z_k k ω - Z ω) ^ 2) P :=
    ((memLp_diffQuot hX x v (h_seq k)).sub hZ_mem).integrable_sq.const_mul 2
  have h2 : Integrable (fun ω ↦ 2 * (D_t ω - Z_k k ω) ^ 2 + 2 * (Z_k k ω - Z ω) ^ 2) P :=
    h2a.add h2b
  have hmono : ∫ ω, (D_t ω - Z ω) ^ 2 ∂P ≤
      2 * ∫ ω, (D_t ω - Z_k k ω) ^ 2 ∂P + 2 * ∫ ω, (Z_k k ω - Z ω) ^ 2 ∂P :=
    (integral_mono h1 h2 fun ω ↦ by nlinarith only [sq_nonneg ((D_t ω - Z_k k ω) -
      (Z_k k ω - Z ω))]).trans_eq (by rw [integral_add h2a h2b, integral_const_mul,
      integral_const_mul])
  have hd1 := hP₁₂ ht hkP.2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hd1 ⊢
  linarith only [hd1, hk_seq, hmono]

private lemma tendsto_l2_diffQuot_seq (hX : IsMeanCovGaussianProcess X m K P) {x : E} (v : E)
    (hm : DifferentiableAt ℝ m x) (hK : ContDiff ℝ 2 (Function.uncurry K))
    (hX_diff : ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun y ↦ X y ω) x) :
    Tendsto (fun k : ℕ ↦ ∫ ω, ((X (x + (1 / (k + 1 : ℝ)) • v) ω - X x ω) /
        (1 / (k + 1 : ℝ)) - fderiv ℝ (fun y ↦ X y ω) x v) ^ 2 ∂P) atTop (𝓝 0) :=
  (hX.tendsto_l2_diffQuot v hm hK hX_diff).2.comp tendsto_one_div_succ

/-- Square-integrability of `ω ↦ fderiv ℝ (fun y ↦ X y ω) x v`. -/
theorem memLp_fderiv (hX : IsMeanCovGaussianProcess X m K P) {x : E} (v : E)
    (hm : DifferentiableAt ℝ m x) (hK : ContDiff ℝ 2 (Function.uncurry K))
    (hX_diff : ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun y ↦ X y ω) x) :
    MemLp (fun ω ↦ fderiv ℝ (fun y ↦ X y ω) x v) 2 P :=
  (hX.tendsto_l2_diffQuot v hm hK hX_diff).1

/-- Expectation commutes with pathwise directional differentiation:
`∫ ω, fderiv ℝ (fun y ↦ X y ω) x v ∂P = fderiv ℝ m x v`. -/
theorem integral_fderiv (hX : IsMeanCovGaussianProcess X m K P) {x : E} (v : E)
    (hm : DifferentiableAt ℝ m x) (hK : ContDiff ℝ 2 (Function.uncurry K))
    (hX_diff : ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun y ↦ X y ω) x) :
    ∫ ω, fderiv ℝ (fun y ↦ X y ω) x v ∂P = fderiv ℝ m x v := by
  have _ : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  have h1 := tendsto_integral_of_tendsto_l2 (fun k ↦ memLp_diffQuot hX x v (1 / (k + 1 : ℝ)))
    (hX.memLp_fderiv v hm hK hX_diff) (by
      simpa only [Real.norm_eq_abs, sq_abs] using hX.tendsto_l2_diffQuot_seq v hm hK hX_diff)
  have h2 : Tendsto (fun k : ℕ ↦ ∫ ω, (X (x + (1 / (k + 1 : ℝ)) • v) ω - X x ω) /
      (1 / (k + 1 : ℝ)) ∂P) atTop (𝓝 (fderiv ℝ m x v)) := by
    simp_rw [integral_diffQuot hX x v]
    exact (tendsto_slope_add_smul v hm).comp tendsto_one_div_succ
  exact tendsto_nhds_unique h1 h2

/-- Cross-covariance between `X x₀` and the pathwise directional derivative equals
`kernelCrossDeriv K x₀ x' v`. -/
theorem covariance_eval_fderiv (hX : IsMeanCovGaussianProcess X m K P) (x₀ : E) {x' : E}
    (v : E) (hm : DifferentiableAt ℝ m x') (hK : ContDiff ℝ 2 (Function.uncurry K))
    (hX_diff : ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun y ↦ X y ω) x') :
    cov[X x₀, fun ω ↦ fderiv ℝ (fun y ↦ X y ω) x' v; P] = kernelCrossDeriv K x₀ x' v := by
  have _ : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  have hmx₀ := (hX.isGaussianProcess.hasGaussianLaw_eval x₀).memLp_two
  have h1 := tendsto_covariance_of_tendsto_l2 (fun _ ↦ hmx₀) hmx₀
    (fun k : ℕ ↦ memLp_diffQuot hX x' v (1 / (k + 1 : ℝ))) (hX.memLp_fderiv v hm hK hX_diff)
    (by simp) (hX.tendsto_l2_diffQuot_seq v hm hK hX_diff)
  have hcov_eq (t : ℝ) : cov[X x₀, fun ω ↦ (X (x' + t • v) ω - X x' ω) / t; P] =
      (K x₀ (x' + t • v) - K x₀ x') / t := by
    rw [covariance_fun_div_right, covariance_fun_sub_right hmx₀
      (hX.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
      (hX.isGaussianProcess.hasGaussianLaw_eval _).memLp_two, hX.covariance_eq, hX.covariance_eq]
  have hd : DifferentiableAt ℝ (fun y ↦ K x₀ y) x' := ((hK.differentiable (by simp))
    (x₀, x')).comp x' (hasFDerivAt_prodMk_right x₀ x').differentiableAt
  exact tendsto_nhds_unique h1 (((tendsto_slope_add_smul v hd).comp
    tendsto_one_div_succ).congr fun k : ℕ ↦ (hcov_eq (1 / (k + 1 : ℝ))).symm)

/-- Covariance between two pathwise directional derivatives equals `kernelCrossHessian`. -/
theorem covariance_fderiv (hX : IsMeanCovGaussianProcess X m K P) {x x' : E} (v w : E)
    (hm : DifferentiableAt ℝ m x) (hm' : DifferentiableAt ℝ m x')
    (hK : ContDiff ℝ 2 (Function.uncurry K))
    (hX_diff : ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun y ↦ X y ω) x)
    (hX_diff' : ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun y ↦ X y ω) x') :
    cov[fun ω ↦ fderiv ℝ (fun y ↦ X y ω) x v,
        fun ω ↦ fderiv ℝ (fun y ↦ X y ω) x' w; P] = kernelCrossHessian K x x' v w := by
  have _ : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  have h1 := tendsto_covariance_of_tendsto_l2
    (fun k : ℕ ↦ memLp_diffQuot hX x v (1 / (k + 1 : ℝ))) (hX.memLp_fderiv v hm hK hX_diff)
    (fun k : ℕ ↦ memLp_diffQuot hX x' w (1 / (k + 1 : ℝ))) (hX.memLp_fderiv w hm' hK hX_diff')
    (hX.tendsto_l2_diffQuot_seq v hm hK hX_diff) (hX.tendsto_l2_diffQuot_seq w hm' hK hX_diff')
  have h_mix := (tendsto_mixedDiffQuot_of_contDiff_two hK x x' v w).comp
    (tendsto_one_div_succ.prodMk tendsto_one_div_succ)
  dsimp only [Function.comp_def] at h_mix
  exact tendsto_nhds_unique h1 (h_mix.congr fun k : ℕ ↦
    (covariance_diffQuot hX x x' v w _ _).symm)

end FDerivMoments

/-! ### 4. Joint and gradient Gaussian processes on `EuclideanSpace ℝ ι` -/

section GradientAndJoint

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {X : EuclideanSpace ℝ ι → Ω → ℝ} {m : EuclideanSpace ℝ ι → ℝ}
variable {K : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}

/-- Cross-covariance between `X x` and coordinate `i` of the pathwise gradient at `x'` equals
`kernelGradRight K x x' i`. -/
theorem covariance_eval_gradient [Fintype ι] (hX : IsMeanCovGaussianProcess X m K P)
    (x x' : EuclideanSpace ℝ ι) (i : ι) (hm : DifferentiableAt ℝ m x')
    (hK : ContDiff ℝ 2 (Function.uncurry K))
    (hX_diff : ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun y ↦ X y ω) x') :
    cov[X x, fun ω ↦ gradient (fun y ↦ X y ω) x' i; P] = kernelGradRight K x x' i := by
  classical
  simp_rw [gradient_apply_eq_fderiv, kernelGradRight_apply_eq_kernelCrossDeriv]
  exact hX.covariance_eval_fderiv x (EuclideanSpace.single i 1) hm hK hX_diff

private lemma diffQuot_hasGaussian (_hX : IsMeanCovGaussianProcess X m K P)
    (x v : EuclideanSpace ℝ ι) (h : ℝ) :
    ∃ (I : Finset (EuclideanSpace ℝ ι)) (L : (I → ℝ) →L[ℝ] ℝ),
      ∀ ω, (X (x + h • v) ω - X x ω) / h = L (I.restrict (X · ω)) := by
  classical
  exact ⟨{x, x + h • v}, h⁻¹ • (ContinuousLinearMap.proj (R := ℝ)
      ⟨x + h • v, Finset.mem_insert_of_mem (by simp)⟩ -
    ContinuousLinearMap.proj (R := ℝ) ⟨x, Finset.mem_insert_self _ _⟩),
    fun ω ↦ by simp [div_eq_inv_mul]⟩

private lemma sumElim_gradient_isMeanCov [Fintype ι] [DecidableEq ι]
    (hX : IsMeanCovGaussianProcess X m K P) {α β : Type*}
    (xs : α → EuclideanSpace ℝ ι) (gs : β → EuclideanSpace ℝ ι × ι)
    (hm : ∀ b, DifferentiableAt ℝ m (gs b).1) (hK : ContDiff ℝ 2 (Function.uncurry K))
    (hX_diff : ∀ b, ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun y ↦ X y ω) (gs b).1) :
    IsMeanCovGaussianProcess
      (Sum.elim (fun a ω ↦ X (xs a) ω) (fun b ω ↦ gradient (fun y ↦ X y ω) (gs b).1 (gs b).2))
      (Sum.elim (fun a ↦ m (xs a)) (fun b ↦ gradient m (gs b).1 (gs b).2))
      (Sum.elim
        (fun a ↦ Sum.elim (fun a' ↦ K (xs a) (xs a'))
          (fun b' ↦ kernelGradRight K (xs a) (gs b').1 (gs b').2))
        (fun b ↦ Sum.elim (fun a' ↦ kernelGradRight K (xs a') (gs b).1 (gs b).2)
          (fun b' ↦ kernelCrossHessianMatrix K (gs b).1 (gs b').1 (gs b).2 (gs b').2))) P := by
  -- Step 1: Finite-difference approximants Jk are Gaussian processes
  let Jk : ℕ → α ⊕ β → Ω → ℝ := fun k ↦ Sum.elim (fun a ω ↦ X (xs a) ω) fun b ω ↦
    (X ((gs b).1 + (1 / (k + 1 : ℝ)) • EuclideanSpace.single (gs b).2 1) ω - X (gs b).1 ω) /
      (1 / (k + 1 : ℝ))
  have hJk (k : ℕ) : IsGaussianProcess (Jk k) P :=
    hX.isGaussianProcess.of_isGaussianProcess fun t ↦ match t with
      | .inl a => ⟨{xs a}, ContinuousLinearMap.proj (R := ℝ) ⟨xs a, by simp⟩, fun _ ↦ rfl⟩
      | .inr b => diffQuot_hasGaussian hX (gs b).1 (EuclideanSpace.single (gs b).2 1) _
  -- Step 2: Coordinatewise L² membership and convergence of Jk to (X, ∇X)
  have hmem : ∀ t, MemLp (Sum.elim (fun a ω ↦ X (xs a) ω)
      (fun b ω ↦ gradient (fun y ↦ X y ω) (gs b).1 (gs b).2) t) 2 P := fun t ↦ match t with
    | .inl a => (hX.isGaussianProcess.hasGaussianLaw_eval (xs a)).memLp_two
    | .inr b => by simpa only [Sum.elim_inr, gradient_apply_eq_fderiv] using
        hX.memLp_fderiv (EuclideanSpace.single (gs b).2 1) (hm b) hK (hX_diff b)
  have hl2 : ∀ t, Tendsto (fun k ↦ ∫ ω, ‖Jk k t ω - Sum.elim (fun a ω ↦ X (xs a) ω)
      (fun b ω ↦ gradient (fun y ↦ X y ω) (gs b).1 (gs b).2) t ω‖ ^ 2 ∂P) atTop (𝓝 0) :=
    fun t ↦ match t with
    | .inl a => by simp [Jk]
    | .inr b => by simpa only [Jk, Sum.elim_inr, Real.norm_eq_abs, sq_abs,
        gradient_apply_eq_fderiv] using
        hX.tendsto_l2_diffQuot_seq (EuclideanSpace.single (gs b).2 1) (hm b) hK (hX_diff b)
  -- Step 3: Gaussian closure and block mean/covariance verification
  refine ⟨IsGaussianProcess.of_tendsto_l2 hJk hmem hl2, fun t ↦ ?_, fun s t ↦ ?_⟩
  · cases t with
    | inl a => exact hX.integral_eq (xs a)
    | inr b =>
      simp_rw [Sum.elim_inr, gradient_apply_eq_fderiv]
      exact hX.integral_fderiv (EuclideanSpace.single (gs b).2 1) (hm b) hK (hX_diff b)
  · cases s with
    | inl a => cases t with
      | inl a' => exact hX.covariance_eq (xs a) (xs a')
      | inr b' =>
        exact hX.covariance_eval_gradient (xs a) (gs b').1 (gs b').2 (hm b') hK (hX_diff b')
    | inr b => cases t with
      | inl a' =>
        rw [covariance_comm]
        exact hX.covariance_eval_gradient (xs a') (gs b).1 (gs b).2 (hm b) hK (hX_diff b)
      | inr b' =>
        simp_rw [Sum.elim_inr, gradient_apply_eq_fderiv]
        exact hX.covariance_fderiv (EuclideanSpace.single (gs b).2 1)
          (EuclideanSpace.single (gs b').2 1) (hm b) (hm b') hK (hX_diff b) (hX_diff b')

/-- The gradient coordinate process `(x, i) ↦ (ω ↦ gradient (X · ω) x i)` is a
mean-covariance Gaussian process with mean `gradient m` and covariance
`kernelCrossHessianMatrix K`. -/
theorem gradient_isMeanCovGaussianProcess [Fintype ι] [DecidableEq ι]
    (hX : IsMeanCovGaussianProcess X m K P) (hm : Differentiable ℝ m)
    (hK : ContDiff ℝ 2 (Function.uncurry K))
    (hX_diff : ∀ x, ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun y ↦ X y ω) x) : IsMeanCovGaussianProcess
      (fun (xi : EuclideanSpace ℝ ι × ι) ω ↦ gradient (fun y ↦ X y ω) xi.1 xi.2)
      (fun xi ↦ gradient m xi.1 xi.2)
      (fun xi xj ↦ kernelCrossHessianMatrix K xi.1 xj.1 xi.2 xj.2) P := by
  have hJ := sumElim_gradient_isMeanCov hX Empty.elim id (fun xi ↦ hm xi.1) hK
    (fun xi ↦ hX_diff xi.1)
  refine ⟨hJ.isGaussianProcess.of_isGaussianProcess fun xi ↦ ⟨{Sum.inr xi},
      ContinuousLinearMap.proj (R := ℝ) ⟨Sum.inr xi, by simp⟩, fun _ ↦ rfl⟩,
    fun xi ↦ hJ.integral_eq (Sum.inr xi), fun xi xj ↦ hJ.covariance_eq (Sum.inr xi) (Sum.inr xj)⟩

/-- The joint process `(X, ∇X)` indexed by `EuclideanSpace ℝ ι ⊕ (EuclideanSpace ℝ ι × ι)` is a
mean-covariance Gaussian process with `Sum.elim` block mean and covariance kernel. -/
theorem joint_gradient_isMeanCovGaussianProcess [Fintype ι] [DecidableEq ι]
    (hX : IsMeanCovGaussianProcess X m K P) (hm : Differentiable ℝ m)
    (hK : ContDiff ℝ 2 (Function.uncurry K))
    (hX_diff : ∀ x, ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun y ↦ X y ω) x) : IsMeanCovGaussianProcess
      (Sum.elim X (fun (xi : EuclideanSpace ℝ ι × ι) ω ↦ gradient (fun y ↦ X y ω) xi.1 xi.2))
      (Sum.elim m (fun xi ↦ gradient m xi.1 xi.2)) (Sum.elim
        (fun x ↦ Sum.elim (K x) (fun xj ↦ kernelGradRight K x xj.1 xj.2))
        (fun xi ↦ Sum.elim (fun y ↦ kernelGradRight K y xi.1 xi.2)
          (fun xj ↦ kernelCrossHessianMatrix K xi.1 xj.1 xi.2 xj.2))) P :=
  sumElim_gradient_isMeanCov hX id id (fun xi ↦ hm xi.1) hK (fun xi ↦ hX_diff xi.1)

/-- Multivariate Gaussian law of `ω ↦ gradient (fun y ↦ X y ω) x` in `EuclideanSpace ℝ ι`. -/
theorem hasLaw_gradient [Fintype ι] [DecidableEq ι]
    (hX : IsMeanCovGaussianProcess X m K P) (x : EuclideanSpace ℝ ι)
    (hm : DifferentiableAt ℝ m x) (hK : ContDiff ℝ 2 (Function.uncurry K))
    (hX_diff : ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun z ↦ X z ω) x) :
    HasLaw (fun ω ↦ gradient (fun y ↦ X y ω) x)
      (multivariateGaussian (gradient m x) (kernelCrossHessianMatrix K x x)) P := by
  have hlaw := (sumElim_gradient_isMeanCov hX (fun _ : Unit ↦ x) (fun i : ι ↦ (x, i))
    (fun _ ↦ hm) hK (fun _ ↦ hX_diff)).hasLaw_toLp (Sum.inr : ι → Unit ⊕ ι)
  have hK_eq : (Matrix.of fun i j : ι ↦ kernelCrossHessianMatrix K x x i j) =
      kernelCrossHessianMatrix K x x := by
    ext i j
    rfl
  simpa only [Sum.elim_inr, hK_eq] using hlaw

/-- Covariance matrix (`TauCeti.covMatrix`) of the pushforward law of the pathwise gradient
equals `kernelCrossHessianMatrix K x x`. -/
theorem covMatrix_map_gradient [Fintype ι] [DecidableEq ι]
    (hX : IsMeanCovGaussianProcess X m K P) (x : EuclideanSpace ℝ ι)
    (hm : DifferentiableAt ℝ m x) (hK : ContDiff ℝ 2 (Function.uncurry K))
    (hX_diff : ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun z ↦ X z ω) x) :
    TauCeti.covMatrix (P.map (fun ω ↦ gradient (fun y ↦ X y ω) x)) =
      kernelCrossHessianMatrix K x x := by
  have hlaw := hX.hasLaw_gradient x hm hK hX_diff
  ext i j
  rw [TauCeti.covMatrix_apply,
    covariance_map (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).aestronglyMeasurable
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).aestronglyMeasurable hlaw.aemeasurable]
  exact (sumElim_gradient_isMeanCov hX (fun _ : Unit ↦ x) (fun k : ι ↦ (x, k))
    (fun _ ↦ hm) hK (fun _ ↦ hX_diff)).covariance_eq (Sum.inr i) (Sum.inr j)

/-- Multivariate Gaussian joint law of `(X x, gradient (fun y ↦ X y ·) x)` in
`EuclideanSpace ℝ (Unit ⊕ ι)`. -/
theorem hasLaw_eval_gradient [Fintype ι] [DecidableEq ι]
    (hX : IsMeanCovGaussianProcess X m K P) (x : EuclideanSpace ℝ ι)
    (hm : DifferentiableAt ℝ m x) (hK : ContDiff ℝ 2 (Function.uncurry K))
    (hX_diff : ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun z ↦ X z ω) x) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ X x ω)
        (fun i ↦ gradient (fun y ↦ X y ω) x i)))
      (multivariateGaussian
        (WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ m x) (fun i ↦ gradient m x i)))
        (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ K x x)
          (Matrix.of fun (_ : Unit) (j : ι) ↦ kernelGradRight K x x j)
          (Matrix.of fun (i : ι) (_ : Unit) ↦ kernelGradRight K x x i)
          (kernelCrossHessianMatrix K x x))) P := by
  have hlaw := (sumElim_gradient_isMeanCov hX (fun _ : Unit ↦ x) (fun i : ι ↦ (x, i))
    (fun _ ↦ hm) hK (fun _ ↦ hX_diff)).hasLaw_toLp id
  have h1 : (fun ω ↦ WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ X x ω)
      (fun i ↦ gradient (fun y ↦ X y ω) x i))) = fun ω ↦ WithLp.toLp 2 fun a ↦
      Sum.elim (fun _ : Unit ↦ X x) (fun i ω' ↦ gradient (fun y ↦ X y ω') x i) (id a) ω := by
    ext ω a
    cases a <;> rfl
  have h3 : Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ K x x)
      (Matrix.of fun (_ : Unit) (j : ι) ↦ kernelGradRight K x x j)
      (Matrix.of fun (i : ι) (_ : Unit) ↦ kernelGradRight K x x i)
      (kernelCrossHessianMatrix K x x) = Matrix.of fun a b : Unit ⊕ ι ↦ Sum.elim
      (fun _ : Unit ↦ Sum.elim (fun _ : Unit ↦ K x x) (fun j ↦ kernelGradRight K x x j))
      (fun i : ι ↦ Sum.elim (fun _ : Unit ↦ kernelGradRight K x x i)
        (fun j ↦ kernelCrossHessianMatrix K x x i j)) (id a) (id b) := by
    ext a b
    cases a <;> cases b <;> rfl
  rw [h1, h3]
  exact hlaw

/-- If `Z : Ω → F` is independent of `ω ↦ (fun y ↦ X y ω)` and `X` is a.e. differentiable at `x`,
then `Z` is independent of `(X x, gradient (fun y ↦ X y ·) x)`. -/
theorem indepFun_eval_gradient_of_indepFun [Fintype ι] {F : Type*} [MeasurableSpace F]
    (_hX : IsMeanCovGaussianProcess X m K P) {Z : Ω → F}
    (hind : IndepFun Z (fun ω y ↦ X y ω) P) (x : EuclideanSpace ℝ ι)
    (hX_diff : ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun y ↦ X y ω) x) :
    IndepFun Z (fun ω ↦ (X x ω, gradient (fun y ↦ X y ω) x)) P := by
  classical
  let Φ : (EuclideanSpace ℝ ι → ℝ) → ℝ × EuclideanSpace ℝ ι := fun f ↦
    (f x, WithLp.toLp 2 fun i : ι ↦ (Filter.liminf (fun k : ℕ ↦
      (((f (x + (1 / (k + 1 : ℝ)) • EuclideanSpace.single i 1) - f x) /
        (1 / (k + 1 : ℝ)) : ℝ) : EReal)) atTop).toReal)
  have hΦ_meas : Measurable Φ := (measurable_pi_apply x).prodMk
    ((WithLp.measurable_toLp 2 (ι → ℝ)).comp (Measurable.of_eval fun i ↦
      (Measurable.liminf fun k ↦ measurable_coe_real_ereal.comp
        ((show Measurable (fun f : EuclideanSpace ℝ ι → ℝ ↦
            f (x + (1 / (k + 1 : ℝ)) • EuclideanSpace.single i 1) - f x) from
          (measurable_pi_apply _).sub (measurable_pi_apply _)).div_const _)).ereal_toReal))
  refine (hind.comp measurable_id hΦ_meas).congr (ae_eq_refl Z) ?_
  filter_upwards [hX_diff] with ω hω
  refine Prod.ext rfl (PiLp.ext fun i ↦ ?_)
  simp only [Function.comp_apply, Φ, WithLp.ofLp_toLp]
  have hsl : Tendsto (fun k : ℕ ↦
      (X (x + (1 / (k + 1 : ℝ)) • EuclideanSpace.single i 1) ω - X x ω) / (1 / (k + 1 : ℝ)))
      atTop (𝓝 (gradient (fun y ↦ X y ω) x i)) := by
    rw [gradient_apply_eq_fderiv]
    exact (tendsto_slope_add_smul (EuclideanSpace.single i 1) hω).comp tendsto_one_div_succ
  rw [(EReal.tendsto_coe.mpr hsl).liminf_eq, EReal.toReal_coe]

end GradientAndJoint

end IsMeanCovGaussianProcess

end GPDifferentiation

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness** on `EuclideanSpace ℝ (Fin 2)`: linear Gaussian process
`X x ω = ⟪ω, x⟫_ℝ` driven by `stdGaussian (EuclideanSpace ℝ (Fin 2))`. -/
theorem exists_linearGaussianProcess_gradient_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : EuclideanSpace ℝ (Fin 2) → Ω → ℝ) (m : EuclideanSpace ℝ (Fin 2) → ℝ)
      (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsMeanCovGaussianProcess X m K P ∧ Differentiable ℝ m ∧
      ContDiff ℝ 2 (Function.uncurry K) ∧ (∀ x ω, DifferentiableAt ℝ (fun y ↦ X y ω) x) ∧
      (∀ x x', kernelGradRight K x x' = x) ∧
      kernelGradRight K (EuclideanSpace.single 0 1) 0 ≠ 0 ∧
      (∀ x x', kernelCrossHessianMatrix K x x' = 1) ∧
      (∀ x, HasLaw (fun ω ↦ gradient (fun y ↦ X y ω) x)
        (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) P) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let P : Measure E := stdGaussian E
  let X : E → E → ℝ := fun x ω ↦ ⟪ω, x⟫_ℝ
  let m : E → ℝ := fun _ ↦ 0
  let K : E → E → ℝ := fun x y ↦ ⟪x, y⟫_ℝ
  have hgp : IsGaussianProcess X P := ⟨fun I ↦ by
    let L : E →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun x : I ↦ innerSL ℝ x.1
    rw [show (fun ω : E ↦ I.restrict (X · ω)) = L ∘ id from by
      ext ω x
      simp [L, X, real_inner_comm]]
    have hid : HasGaussianLaw id (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
      IsGaussian.hasGaussianLaw_id
    exact hid.map L⟩
  have hX_comm (z : E) : (fun ω : E ↦ X z ω) = fun ω ↦ ⟪z, ω⟫_ℝ :=
    funext fun ω ↦ (real_inner_comm ω z).symm
  have hmean (x : E) : ∫ ω, X x ω ∂P = m x := by
    have hint : Integrable (id : E → E) (stdGaussian E) := IsGaussian.integrable_id
    rw [show (fun ω ↦ X x ω) = fun ω ↦ ⟪x, ω⟫_ℝ from hX_comm x]
    simpa [m] using integral_inner hint x
  have hcov (x y : E) : cov[X x, X y; P] = K x y := by
    change cov[fun ω ↦ X x ω, fun ω ↦ X y ω; P] = K x y
    have hmem : MemLp (id : E → E) 2 (stdGaussian E) := IsGaussian.memLp_two_id
    rw [hX_comm x, hX_comm y, ← covarianceBilin_apply_eq_cov hmem,
      covarianceBilin_stdGaussian, innerSL_apply_apply]
  have hX : IsMeanCovGaussianProcess X m K P := ⟨hgp, hmean, hcov⟩
  have hm : Differentiable ℝ m := differentiable_const 0
  have hKc : ContDiff ℝ 2 (Function.uncurry K) := contDiff_inner
  have hX_diff : ∀ x ω, DifferentiableAt ℝ (fun y ↦ X y ω) x := fun _ ω ↦
    (innerSL ℝ ω).differentiableAt
  have hgrad_K : ∀ x x', kernelGradRight K x x' = x := fun x _ ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ x).hasFDerivAt).gradient
  have hgrad_ne : kernelGradRight K (EuclideanSpace.single 0 1) 0 ≠ 0 := by
    rw [hgrad_K]
    intro h
    have h0 := congrArg (fun v : E ↦ v 0) h
    simp at h0
  have hhess : ∀ x x', kernelCrossHessianMatrix K x x' = 1 := fun x x' ↦ by
    ext i j
    rw [kernelCrossHessianMatrix_apply]
    rw [show (fun z : E ↦ fderiv ℝ (fun y ↦ K z y) x' (EuclideanSpace.single j 1)) =
        innerSL ℝ (EuclideanSpace.single j 1) from funext fun z ↦ by
      change fderiv ℝ (innerSL ℝ z) x' (EuclideanSpace.single j 1) = _
      rw [(innerSL ℝ z).hasFDerivAt.fderiv, innerSL_apply_apply, real_inner_comm]
      rfl]
    rw [(innerSL ℝ (EuclideanSpace.single j 1)).hasFDerivAt.fderiv, innerSL_apply_apply,
      EuclideanSpace.inner_single_right]
    simp [PiLp.single_apply, Matrix.one_apply]
  exact ⟨E, inferInstance, P, inferInstance, X, m, K, hX, hm, hKc, hX_diff, hgrad_K, hgrad_ne,
    hhess, fun x ↦ by simpa [show gradient m x = 0 by simp [m], hhess x x] using
      hX.hasLaw_gradient x (hm x) hKc (ae_of_all _ fun ω ↦ hX_diff x ω)⟩

/-- **Sharpness witness**: the Brownian covariance kernel `K x y = min (max x 0) (max y 0)` on `ℝ`
is a valid `IsCovarianceKernel` realizing a Gaussian process yet fails `ContDiff ℝ 2`. -/
theorem not_contDiff_two_brownianCovariance :
    let K : ℝ → ℝ → ℝ := fun x y ↦ min (max x 0) (max y 0)
    IsCovarianceKernel K ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℝ → Ω → ℝ), IsMeanCovGaussianProcess X (fun _ ↦ 0) K P) ∧
      ¬ DifferentiableAt ℝ (fun y ↦ K 1 y) 1 ∧ ¬ ContDiff ℝ 2 (Function.uncurry K) := by
  intro K
  have hK : IsCovarianceKernel K := isCovarianceKernel_min.comp Real.toNNReal
  have hndiff : ¬ DifferentiableAt ℝ (fun y ↦ K 1 y) 1 := by
    intro hd
    have hsl := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
    have h11 : K 1 1 = 1 := by simp [K]
    have hright : Tendsto (slope (fun y ↦ K 1 y) 1) (𝓝[>] 1) (𝓝 0) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with y (hy : 1 < y)
        rw [slope_def_field, show K 1 y = 1 by simp [K, max_eq_left (zero_le_one.trans hy.le),
          min_eq_left hy.le], h11, sub_self, zero_div]
    have hleft : Tendsto (slope (fun y ↦ K 1 y) 1) (𝓝[<] 1) (𝓝 1) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y ⟨hy0, hy1⟩
        rw [slope_def_field, show K 1 y = y by simp [K, max_eq_left hy0.le, min_eq_right hy1.le],
          h11, div_self (sub_ne_zero.mpr hy1.ne)]
    linarith [tendsto_nhds_unique (hsl.mono_left (nhdsWithin_mono _ fun _ hz ↦ ne_of_gt hz))
      hright, tendsto_nhds_unique (hsl.mono_left (nhdsWithin_mono _ fun _ hz ↦ ne_of_lt hz))
      hleft]
  exact ⟨hK, ⟨ℝ → ℝ, inferInstance, gaussianProcessLaw 0 K hK, inferInstance, fun t ω ↦ ω t,
    isMeanCovGaussianProcess_gaussianProcessLaw 0 hK⟩, hndiff, fun hc ↦ hndiff
    (((hc.differentiable (by simp)) (1, 1)).comp 1
      (hasFDerivAt_prodMk_right (1 : ℝ) 1).differentiableAt)⟩

end Witnesses

end ProbabilityTheory

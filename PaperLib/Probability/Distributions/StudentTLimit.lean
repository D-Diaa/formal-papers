module

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.Moments.StudentStatistic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Distributions.StudentT.Quantile

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Distributions.Scheffe
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.StudentT.Moments
import TauCeti.Probability.Independence.InfinitePi

/-!
# Student's $t$ Asymptotics: Gaussian Weak Limit, Quantile Convergence, and Confidence Coverage

This module develops the asymptotic normal approximation for Student's $t$ distributions as the
degrees of freedom tend to infinity, together with uniform CDF convergence, interior quantile
convergence, sample-variance consistency, the Studentized central limit theorem, and asymptotic
Student-$t$ confidence interval coverage:

1. **Density $L^1$ convergence and weak convergence to the standard Gaussian**:
   - `ProbabilityTheory.tendsto_integral_abs_sub_studentTPDFReal_gaussianPDFReal`: $L^1(\mathbb{R})$
     convergence of `studentTPDFReal (ν n)` to `gaussianPDFReal 0 1` whenever `ν n → ∞`, proved
     via `MeasureTheory.tendsto_probabilityMeasure_withDensity_unnormalized_of_dom` with the
     Cauchy-type envelope `(1 + x ^ 2 / 2)⁻¹` obtained from Bernoulli's inequality without Gamma or
     Stirling asymptotics.
   - `ProbabilityTheory.tendsto_probabilityMeasure_of_eventually_eq_studentTMeasure`,
     `ProbabilityTheory.tendsto_studentTMeasure_gaussianReal`, and
     `ProbabilityTheory.tendstoInDistribution_of_hasLaw_studentTMeasure`: weak convergence of
     `studentTMeasure (ν n)` (and random variables with Student-$t$ laws) to `gaussianReal 0 1`.
2. **Uniform Kolmogorov CDF convergence and quantile convergence**:
   - `ProbabilityTheory.tendsto_kolmogorovCdfDist_studentTMeasure`: uniform convergence
     `kolmogorovCdfDist (cdf (studentTMeasure (ν n))) (cdf (gaussianReal 0 1)) → 0` via Pólya's
     theorem (`MeasureTheory.ProbabilityMeasure.tendsto_kolmogorovCdfDist_of_tendsto`).
   - `ProbabilityTheory.tendsto_quantile_studentTMeasure` and
     `ProbabilityTheory.tendsto_quantile_studentTMeasure_stdNormalQuantile`: convergence of interior
     Student-$t$ quantiles `(studentTMeasure ν).quantile u → stdNormalQuantile u` for every
     `u ∈ Set.Ioo 0 1` via
     `ProbabilityTheory.tendsto_genInvCdf_stdNormal_of_tendsto_kolmogorovCdfDist`.
3. **Sample variance consistency, Studentized CLT, and confidence interval coverage**:
   - `ProbabilityTheory.tendsto_besselSampleVariance_ae` and
     `ProbabilityTheory.tendstoInMeasure_besselSampleVariance`: almost-sure and in-probability
     consistency `besselSampleVariance (Finset.range n) (fun k ↦ X k ω) → Var[X 0; P]` for
     i.i.d. $L^2(P)$ sequences via `ProbabilityTheory.strong_law_ae` on `X` and `X ^ 2`.
   - `ProbabilityTheory.tendstoInDistribution_studentized_sampleMean` and
     `ProbabilityTheory.tendstoInDistribution_studentTStatistic_sub`: Studentized central limit
     theorem via `ProbabilityTheory.tendstoInDistribution_div_gaussianReal_std`.
   - `ProbabilityTheory.tendsto_measureReal_abs_le_of_tendstoInDistribution_gaussianReal` and
     `ProbabilityTheory.tendsto_measureReal_studentT_confidenceInterval_coverage`: exact asymptotic
     coverage probability `1 - δ` for two-sided Student-$t$ confidence intervals at any level
     `δ ∈ Set.Ioo 0 1`.
4. **Nontrivial witness and `ν = 2` sharpness**:
   - `ProbabilityTheory.exists_nontrivial_studentT_limit_and_ci`: concrete witness on the infinite
     standard Gaussian product space `(ℕ → ℝ, Measure.infinitePi (fun _ ↦ gaussianReal 0 1))`.
   - `ProbabilityTheory.not_tendsto_studentTMeasure_const_gaussianReal`: sharpness showing that
     constant degrees of freedom `ν = 2` do not converge weakly to `gaussianReal 0 1`.

## Main declarations

* `ProbabilityTheory.tendsto_integral_abs_sub_studentTPDFReal_gaussianPDFReal`
* `ProbabilityTheory.tendsto_probabilityMeasure_of_eventually_eq_studentTMeasure`
* `ProbabilityTheory.tendsto_studentTMeasure_gaussianReal`
* `ProbabilityTheory.tendstoInDistribution_of_hasLaw_studentTMeasure`
* `ProbabilityTheory.tendsto_kolmogorovCdfDist_studentTMeasure`
* `ProbabilityTheory.tendsto_quantile_studentTMeasure`
* `ProbabilityTheory.tendsto_quantile_studentTMeasure_stdNormalQuantile`
* `ProbabilityTheory.tendsto_besselSampleVariance_ae`
* `ProbabilityTheory.tendstoInMeasure_besselSampleVariance`
* `ProbabilityTheory.tendstoInDistribution_studentized_sampleMean`
* `ProbabilityTheory.tendstoInDistribution_studentTStatistic_sub`
* `ProbabilityTheory.tendsto_measureReal_abs_le_of_tendstoInDistribution_gaussianReal`
* `ProbabilityTheory.tendsto_measureReal_studentT_confidenceInterval_coverage`
* `ProbabilityTheory.exists_nontrivial_studentT_limit_and_ci`
* `ProbabilityTheory.not_tendsto_studentTMeasure_const_gaussianReal`
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Unnormalized Student-$t$ kernel bounds and weak convergence to `gaussianReal 0 1` -/

section WeakConvergence

private lemma studentTKernel_le_dom {ν : ℝ} (hν : 1 ≤ ν) (x : ℝ) :
    (1 + x ^ 2 / ν) ^ (-((ν + 1) / 2)) ≤ (1 + x ^ 2 / 2)⁻¹ := by
  have hν_pos : 0 < ν := zero_lt_one.trans_le hν
  have hbase_pos : 0 < 1 + x ^ 2 / ν := by positivity
  have hbern : 1 + ((ν + 1) / 2) * (x ^ 2 / ν) ≤ (1 + x ^ 2 / ν) ^ ((ν + 1) / 2) :=
    one_add_mul_self_le_rpow_one_add (by linarith [show (0 : ℝ) ≤ x ^ 2 / ν by positivity])
      (by linarith)
  have hhalf_le : x ^ 2 / 2 ≤ ((ν + 1) / 2) * (x ^ 2 / ν) := by
    have hdiff : ((ν + 1) / 2) * (x ^ 2 / ν) - x ^ 2 / 2 = x ^ 2 / (2 * ν) := by
      field_simp [hν_pos.ne']
      ring
    linarith [show (0 : ℝ) ≤ x ^ 2 / (2 * ν) by positivity]
  have hdom_le : 1 + x ^ 2 / 2 ≤ (1 + x ^ 2 / ν) ^ ((ν + 1) / 2) := by
    linarith
  rw [Real.rpow_neg hbase_pos.le]
  exact inv_anti₀ (by positivity) hdom_le

private lemma tendsto_studentTKernel_exp {ν : ℕ → ℝ} (hν : Tendsto ν atTop atTop) (x : ℝ) :
    Tendsto (fun n ↦ (1 + x ^ 2 / ν n) ^ (-((ν n + 1) / 2))) atTop
      (𝓝 (Real.exp (-x ^ 2 / 2))) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + x ^ 2 * t)
  have hg : HasDerivAt g (x ^ 2) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + x ^ 2 * t) (x ^ 2) 0 := by
      simpa using ((hasDerivAt_id 0).const_mul (x ^ 2)).const_add 1
    have hlog := (Real.hasDerivAt_log (by simp : 1 + x ^ 2 * (0 : ℝ) ≠ 0)).comp 0 hlin
    simpa [g, Function.comp_def] using hlog
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (1 + x ^ 2 * t)) (𝓝[>] 0) (𝓝 (x ^ 2)) := by
    simpa [g, Real.log_one, sub_zero, smul_eq_mul] using hg.tendsto_slope_zero_right
  have hinv : Tendsto (fun n ↦ (ν n)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp hν) ?_
    filter_upwards [hν.eventually_gt_atTop 0] with n hn
    exact inv_pos.mpr hn
  have hlog_prod : Tendsto (fun n ↦ ν n * Real.log (1 + x ^ 2 / ν n)) atTop (𝓝 (x ^ 2)) := by
    refine (hslope.comp hinv).congr' ?_
    filter_upwards [hν.eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply, inv_inv, div_eq_mul_inv]
  have hcoeff : Tendsto (fun n ↦ -((ν n + 1) / (2 * ν n))) atTop (𝓝 (-(1 / 2 : ℝ))) := by
    have hinv2 : Tendsto (fun n ↦ (2 * ν n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop two_pos hν)
    have hlim2 : Tendsto (fun n ↦ -(1 / 2 + (2 * ν n)⁻¹)) atTop (𝓝 (-(1 / 2 : ℝ))) := by
      simpa only [add_zero] using ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add hinv2).neg
    refine hlim2.congr' ?_
    filter_upwards [hν.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  have hexp_arg : Tendsto
      (fun n ↦ -((ν n + 1) / (2 * ν n)) * (ν n * Real.log (1 + x ^ 2 / ν n))) atTop
      (𝓝 (-x ^ 2 / 2)) := by
    simpa only [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring] using hcoeff.mul hlog_prod
  refine ((Real.continuous_exp.tendsto _).comp hexp_arg).congr' ?_
  filter_upwards [hν.eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply, Real.rpow_def_of_pos (by positivity)]
  congr 1
  field_simp [hn.ne']

private lemma integrable_inv_one_add_sq_div_two :
    Integrable (fun x : ℝ ↦ (1 + x ^ 2 / 2)⁻¹) volume := by
  let C₁ : ℝ := Real.Gamma ((1 + 1) / 2) / (√(1 * π) * Real.Gamma (1 / 2))
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]
    exact studentT_const_pos one_pos
  have hst_eq : (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) = fun x ↦ C₁⁻¹ * studentTPDFReal 1 x := by
    funext x
    dsimp only [C₁]
    rw [studentTPDFReal_of_pos one_pos, div_one, show -(((1 : ℝ) + 1) / 2) = -1 by norm_num,
      Real.rpow_neg_one, ← mul_assoc, inv_mul_cancel₀ (studentT_const_pos one_pos).ne', one_mul]
  have hst_int : Integrable (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) volume := by
    rw [hst_eq]
    exact (integrable_studentTPDFReal 1).const_mul C₁⁻¹
  refine (hst_int.const_mul 2).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hden : 1 + x ^ 2 ≤ 2 * (1 + x ^ 2 / 2) := by linarith
  have hinv := inv_anti₀ (by positivity : 0 < 1 + x ^ 2) hden
  calc (1 + x ^ 2 / 2)⁻¹ = 2 * (2 * (1 + x ^ 2 / 2))⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    _ ≤ 2 * (1 + x ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv two_pos.le

private lemma studentTPDFReal_eq_div_integral_kernel {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    studentTPDFReal ν x =
      (1 + x ^ 2 / ν) ^ (-((ν + 1) / 2)) /
        ∫ y : ℝ, (1 + y ^ 2 / ν) ^ (-((ν + 1) / 2)) := by
  let C : ℝ := Real.Gamma ((ν + 1) / 2) / (√(ν * π) * Real.Gamma (ν / 2))
  let k : ℝ → ℝ := fun y ↦ (1 + y ^ 2 / ν) ^ (-((ν + 1) / 2))
  have hpdf : ∀ y, studentTPDFReal ν y = C * k y := fun y ↦ by
    dsimp only [C, k]
    exact studentTPDFReal_of_pos hν y
  have hZ : C * ∫ y, k y = 1 := by
    rw [← integral_const_mul, ← integral_studentTPDFReal hν]
    exact integral_congr_ae (ae_of_all _ fun y ↦ (hpdf y).symm)
  have hC_eq : C = (∫ y, k y)⁻¹ := eq_inv_of_mul_eq_one_left hZ
  rw [hpdf x, hC_eq, div_eq_mul_inv, mul_comm]

private lemma gaussianPDFReal_std_eq_div_integral_kernel (x : ℝ) :
    gaussianPDFReal 0 1 x =
      Real.exp (-x ^ 2 / 2) / ∫ y : ℝ, Real.exp (-y ^ 2 / 2) := by
  let C : ℝ := (√(2 * π * (1 : ℝ)))⁻¹
  let h₀ : ℝ → ℝ := fun y ↦ Real.exp (-y ^ 2 / 2)
  have hpdf : ∀ y, gaussianPDFReal 0 1 y = C * h₀ y := fun y ↦ by
    dsimp only [C, h₀]
    simp [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, neg_div]
  have hZ : C * ∫ y, h₀ y = 1 := by
    rw [← integral_const_mul, ← integral_gaussianPDFReal_eq_one 0 one_ne_zero]
    exact integral_congr_ae (ae_of_all _ fun y ↦ (hpdf y).symm)
  have hC_eq : C = (∫ y, h₀ y)⁻¹ := eq_inv_of_mul_eq_one_left hZ
  rw [hpdf x, hC_eq, div_eq_mul_inv, mul_comm]

private lemma scheffe_studentT_clamped {ν : ℕ → ℝ} (hν : Tendsto ν atTop atTop) :
    let ν' : ℕ → ℝ := fun n ↦ max 1 (ν n)
    Tendsto (fun n ↦ ∫ x, |studentTPDFReal (ν' n) x - gaussianPDFReal 0 1 x|) atTop (𝓝 0) ∧
      ∀ μs : ℕ → ProbabilityMeasure ℝ,
        (∀ᶠ n in atTop, (μs n : Measure ℝ) = studentTMeasure (ν' n)) →
        Tendsto μs atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  intro ν'
  have hν'_ge : ∀ n, 1 ≤ ν' n := fun n ↦ le_max_left 1 (ν n)
  have hν'_pos : ∀ n, 0 < ν' n := fun n ↦ zero_lt_one.trans_le (hν'_ge n)
  have hν'_top : Tendsto ν' atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ le_max_right 1 (ν n)) hν
  let h : ℕ → ℝ → ℝ := fun n x ↦ (1 + x ^ 2 / ν' n) ^ (-((ν' n + 1) / 2))
  let h₀ : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2 / 2)
  let G : ℝ → ℝ := fun x ↦ (1 + x ^ 2 / 2)⁻¹
  have hh_meas : ∀ n, AEStronglyMeasurable (h n) volume := fun n ↦ by
    dsimp only [h]
    exact (Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity)).aestronglyMeasurable
  have hh_nn : ∀ n, 0 ≤ᵐ[volume] h n := fun n ↦ ae_of_all _ fun x ↦ by
    dsimp only [h]
    positivity
  have hdom : ∀ n, ∀ᵐ x ∂volume, h n x ≤ G x := fun n ↦ ae_of_all _ fun x ↦
    studentTKernel_le_dom (hν'_ge n) x
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n ↦ h n x) atTop (𝓝 (h₀ x)) :=
    ae_of_all _ fun x ↦ tendsto_studentTKernel_exp hν'_top x
  have h₀_pos : 0 < ∫ x : ℝ, h₀ x := by
    have hpdf : ∀ y, (√(2 * π * (1 : ℝ)))⁻¹ * h₀ y = gaussianPDFReal 0 1 y := fun y ↦ by
      rw [gaussianPDFReal_def]
      simp only [h₀, sub_zero, NNReal.coe_one, mul_one, neg_div]
    have hZ : (√(2 * π * (1 : ℝ)))⁻¹ * ∫ y : ℝ, h₀ y = 1 := by
      rw [← integral_const_mul, integral_congr_ae (ae_of_all _ hpdf),
        integral_gaussianPDFReal_eq_one 0 one_ne_zero]
    have hC_pos : (0 : ℝ) < (√(2 * π * (1 : ℝ)))⁻¹ := by positivity
    nlinarith
  obtain ⟨_, hL1, hweak, _⟩ := tendsto_probabilityMeasure_withDensity_unnormalized_of_dom
    hh_meas hh_nn integrable_inv_one_add_sq_div_two hdom hlim h₀_pos
  have hL1_pdf : Tendsto
      (fun n ↦ ∫ x, |studentTPDFReal (ν' n) x - gaussianPDFReal 0 1 x|) atTop (𝓝 0) := by
    refine hL1.congr fun n ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← studentTPDFReal_eq_div_integral_kernel (hν'_pos n) x,
      ← gaussianPDFReal_std_eq_div_integral_kernel x]
  have hgauss_eq : volume.withDensity (fun x ↦ ENNReal.ofReal (h₀ x / ∫ y, h₀ y)) =
      gaussianReal 0 1 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    congr 1
    funext x
    rw [gaussianPDF_def, ← gaussianPDFReal_std_eq_div_integral_kernel x]
  refine ⟨hL1_pdf, fun μs hμs ↦ ?_⟩
  have hμs_dens : ∀ᶠ n in atTop,
      (μs n : Measure ℝ) = volume.withDensity fun x ↦ ENNReal.ofReal (h n x / ∫ y, h n y) := by
    filter_upwards [hμs] with n hn
    rw [hn, studentTMeasure_def]
    congr 1
    funext x
    rw [studentTPDF_eq_ofReal, studentTPDFReal_eq_div_integral_kernel (hν'_pos n) x]
  have hw := hweak μs hμs_dens
  have htarget : @Measure.toProbabilityMeasure ℝ _
      (volume.withDensity fun x ↦ ENNReal.ofReal (h₀ x / ∫ y, h₀ y))
      (isProbabilityMeasure_withDensity_ofReal
        ((integrable_inv_one_add_sq_div_two.mono'
          (aestronglyMeasurable_of_tendsto_ae atTop hh_meas hlim)
          ((hlim.and (ae_all_iff.2 hdom)).mono fun x ⟨hx, hxd⟩ ↦ by
            rw [Real.norm_of_nonneg (ge_of_tendsto' hx fun n ↦ by dsimp only [h]; positivity)]
            exact le_of_tendsto' hx hxd)).div_const _)
        ((hlim.mono fun x hx ↦ ge_of_tendsto' hx fun n ↦ by dsimp only [h]; positivity).mono
          fun x hx ↦ div_nonneg hx h₀_pos.le)
        (by rw [integral_div, div_self h₀_pos.ne'])) =
      (gaussianReal 0 1).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective hgauss_eq
  rwa [htarget] at hw

/-- **$L^1(\mathbb{R})$ convergence of Student's $t$ densities to the standard Gaussian density.**
For any real sequence `ν : ℕ → ℝ` with `Tendsto ν atTop atTop`,
`∫ x, |studentTPDFReal (ν n) x - gaussianPDFReal 0 1 x| → 0` as `n → ∞`. -/
theorem tendsto_integral_abs_sub_studentTPDFReal_gaussianPDFReal {ν : ℕ → ℝ}
    (hν : Tendsto ν atTop atTop) :
    Tendsto (fun n ↦ ∫ x, |studentTPDFReal (ν n) x - gaussianPDFReal 0 1 x|) atTop (𝓝 0) := by
  refine (scheffe_studentT_clamped hν).1.congr' ?_
  filter_upwards [hν.eventually_ge_atTop 1] with n hn
  rw [max_eq_right hn]

/-- **Weak convergence of eventually Student-$t$ probability measures to `gaussianReal 0 1`.**
For any real sequence `ν : ℕ → ℝ` with `Tendsto ν atTop atTop` and any sequence
`μs : ℕ → ProbabilityMeasure ℝ` eventually equal to `studentTMeasure (ν n)`, `μs` converges weakly
in `ProbabilityMeasure ℝ` to `(gaussianReal 0 1).toProbabilityMeasure`. -/
theorem tendsto_probabilityMeasure_of_eventually_eq_studentTMeasure {ν : ℕ → ℝ}
    (hν : Tendsto ν atTop atTop) {μs : ℕ → ProbabilityMeasure ℝ}
    (hμs : ∀ᶠ n in atTop, (μs n : Measure ℝ) = studentTMeasure (ν n)) :
    Tendsto μs atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  refine (scheffe_studentT_clamped hν).2 μs ?_
  filter_upwards [hμs, hν.eventually_ge_atTop 1] with n hn hge
  rw [hn, max_eq_right hge]

/-- **Weak convergence of Student's $t$ probability measures to `gaussianReal 0 1`.** For any
positive real sequence `ν : ℕ → ℝ` with `Tendsto ν atTop atTop`,
`⟨studentTMeasure (ν n), isProbabilityMeasure_studentTMeasure (hν_pos n)⟩` converges weakly in
`ProbabilityMeasure ℝ` to `(gaussianReal 0 1).toProbabilityMeasure`. -/
theorem tendsto_studentTMeasure_gaussianReal {ν : ℕ → ℝ} (hν_pos : ∀ n, 0 < ν n)
    (hν_top : Tendsto ν atTop atTop) :
    Tendsto
      (fun n ↦ @Measure.toProbabilityMeasure ℝ _ (studentTMeasure (ν n))
        (isProbabilityMeasure_studentTMeasure (hν_pos n)))
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) :=
  tendsto_probabilityMeasure_of_eventually_eq_studentTMeasure hν_top
    (Eventually.of_forall fun _ ↦ rfl)

/-- **Convergence in distribution of Student-$t$ random variables to `gaussianReal 0 1`.** For any
varying probability spaces `(Ω n, P n)`, observables `T n : Ω n → ℝ` that eventually have law
`studentTMeasure (ν n)` with `ν n → ∞`, and `Z` with law `gaussianReal 0 1`, `T n` converges in
distribution to `Z`. -/
theorem tendstoInDistribution_of_hasLaw_studentTMeasure {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ} {ν : ℕ → ℝ} (hν_top : Tendsto ν atTop atTop)
    (hT : ∀ᶠ n in atTop, HasLaw (T n) (studentTMeasure (ν n)) (P n))
    (hT_meas : ∀ n, AEMeasurable (T n) (P n)) (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution T atTop Z P P' := by
  refine ⟨hT_meas, hZ.aemeasurable, ?_⟩
  have heq : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) =
      (gaussianReal 0 1).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective hZ.map_eq
  rw [heq]
  refine tendsto_probabilityMeasure_of_eventually_eq_studentTMeasure hν_top ?_
  filter_upwards [hT] with n hn
  exact hn.map_eq

end WeakConvergence

/-! ### 2. Uniform Kolmogorov CDF convergence and Student-$t$ quantile convergence -/

section QuantileLimit

/-- **Uniform CDF convergence of Student's $t$ laws to `gaussianReal 0 1`.** For any real sequence
`ν : ℕ → ℝ` with `Tendsto ν atTop atTop`,
`kolmogorovCdfDist (cdf (studentTMeasure (ν n))) (cdf (gaussianReal 0 1)) → 0` as `n → ∞`. -/
theorem tendsto_kolmogorovCdfDist_studentTMeasure {ν : ℕ → ℝ} (hν : Tendsto ν atTop atTop) :
    Tendsto (fun n ↦ kolmogorovCdfDist (cdf (studentTMeasure (ν n))) (cdf (gaussianReal 0 1)))
      atTop (𝓝 0) := by
  let ν' : ℕ → ℝ := fun n ↦ max 1 (ν n)
  have hν'_pos : ∀ n, 0 < ν' n := fun n ↦ zero_lt_one.trans_le (le_max_left 1 (ν n))
  have hν'_top : Tendsto ν' atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_max_right 1 (ν n)) hν
  have : NullSingletonClass ((gaussianReal 0 1).toProbabilityMeasure : Measure ℝ) := by
    rw [Measure.coe_toProbabilityMeasure]
    exact nullSingletonClass_gaussianReal one_ne_zero
  have hkol := ProbabilityMeasure.tendsto_kolmogorovCdfDist_of_tendsto
    (tendsto_studentTMeasure_gaussianReal hν'_pos hν'_top)
  refine hkol.congr' ?_
  filter_upwards [hν.eventually_ge_atTop 1] with n hn
  simp only [ν', max_eq_right hn, Measure.coe_toProbabilityMeasure]

/-- **Sequential Student-$t$ quantile convergence.** For any real sequence `ν : ℕ → ℝ` with
`Tendsto ν atTop atTop` and any interior probability level `u ∈ Set.Ioo 0 1`,
`(studentTMeasure (ν n)).quantile u → stdNormalQuantile u` as `n → ∞`. -/
theorem tendsto_quantile_studentTMeasure {ν : ℕ → ℝ} (hν : Tendsto ν atTop atTop) {u : ℝ}
    (hu : u ∈ Set.Ioo 0 1) :
    Tendsto (fun n ↦ (studentTMeasure (ν n)).quantile u) atTop (𝓝 (stdNormalQuantile u)) := by
  have hgen := tendsto_genInvCdf_stdNormal_of_tendsto_kolmogorovCdfDist
    (fun n ↦ isCdf_cdf (studentTMeasure (ν n))) (tendsto_kolmogorovCdfDist_studentTMeasure hν)
    hu.1 hu.2
  simpa only [genInvCdf_cdf] using hgen

/-- **Continuous-parameter Student-$t$ quantile convergence.** For every interior probability level
`u ∈ Set.Ioo 0 1`, `(studentTMeasure ν).quantile u → stdNormalQuantile u` as `ν → ∞` in `ℝ`. -/
theorem tendsto_quantile_studentTMeasure_stdNormalQuantile {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    Tendsto (fun ν : ℝ ↦ (studentTMeasure ν).quantile u) atTop (𝓝 (stdNormalQuantile u)) :=
  tendsto_iff_seq_tendsto.mpr fun _ hν ↦ tendsto_quantile_studentTMeasure hν hu

end QuantileLimit

/-! ### 3. Sample variance consistency, Studentized CLT, and confidence interval coverage -/

section AsymptoticConfidenceInterval

private lemma aestronglyMeasurable_besselSampleVariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ k, AEStronglyMeasurable (X k) P) (n : ℕ) :
    AEStronglyMeasurable (fun ω ↦ besselSampleVariance (Finset.range n) (fun k ↦ X k ω)) P := by
  have hmean : AEStronglyMeasurable
      (fun ω ↦ finsetSampleMean (Finset.range n) (fun k ↦ X k ω)) P := by
    simp_rw [finsetSampleMean_apply]
    exact ((Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ hX k).aemeasurable.div_const
      _).aestronglyMeasurable
  simp_rw [besselSampleVariance_def]
  exact ((Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
    ((hX k).sub hmean).pow 2).aemeasurable.div_const _).aestronglyMeasurable

private lemma besselSampleVariance_range_eq {n : ℕ} (hn : 2 ≤ n) (x : ℕ → ℝ) :
    besselSampleVariance (Finset.range n) x =
      ((n : ℝ) / ((n : ℝ) - 1)) *
        (((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, x k ^ 2) -
          ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, x k) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  rw [besselSampleVariance_def, sum_sq_sub_finsetSampleMean, Finset.card_range]
  field_simp [hn0, hn1]

/-- **Almost-sure sample variance consistency.** For mutually independent, identically distributed
`L²(P)` real random variables `X : ℕ → Ω → ℝ` on a probability space `(Ω, P)`, the Bessel-corrected
sample variance `besselSampleVariance (Finset.range n) (fun k ↦ X k ω)` converges `P`-almost surely
to `Var[X 0; P]` as `n → ∞`. -/
theorem tendsto_besselSampleVariance_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ besselSampleVariance (Finset.range n) (fun k ↦ X k ω))
      atTop (𝓝 Var[X 0; P]) := by
  have h1 : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω)
      atTop (𝓝 P[X 0]) :=
    strong_law_ae X (hX.integrable one_le_two) (fun _ _ hij ↦ hindep.indepFun hij) hident
  have h2 : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (X k ω) ^ 2)
      atTop (𝓝 P[X 0 ^ 2]) := by
    let X2 : ℕ → Ω → ℝ := fun k ω ↦ (X k ω) ^ 2
    have hX2_int : Integrable (X2 0) P := hX.integrable_sq
    have hX2_ind : Pairwise fun i j ↦ IndepFun (X2 i) (X2 j) P := fun _ _ hij ↦
      (hindep.comp (fun _ x ↦ x ^ 2) (fun _ ↦ measurable_id.pow_const 2)).indepFun hij
    have hX2_id : ∀ i, IdentDistrib (X2 i) (X2 0) P P := fun i ↦
      (hident i).comp (u := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    exact strong_law_ae X2 hX2_int hX2_ind hX2_id
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (1 - (n : ℝ)⁻¹)) atTop (𝓝 1) := by
      simpa only [Pi.div_def, sub_zero, div_one] using
        (tendsto_const_nhds (x := (1 : ℝ))).div hsub (by norm_num)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    field_simp [hn0, hn1]
  filter_upwards [h1, h2] with ω hω1 hω2
  have hω1' : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 P[X 0]) := by
    simpa only [smul_eq_mul] using hω1
  have hω2' : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (X k ω) ^ 2) atTop
      (𝓝 P[X 0 ^ 2]) := by
    simpa only [smul_eq_mul] using hω2
  have hvar_lim : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) - 1)) *
        (((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω ^ 2) -
          ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω) ^ 2))
      atTop (𝓝 (1 * (P[X 0 ^ 2] - P[X 0] ^ 2))) :=
    hratio.mul (hω2'.sub (hω1'.pow 2))
  rw [one_mul, ← variance_eq_sub hX] at hvar_lim
  refine hvar_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (besselSampleVariance_range_eq hn fun k ↦ X k ω).symm

/-- **Sample variance consistency in probability.** For mutually independent, identically
distributed `L²(P)` real random variables `X : ℕ → Ω → ℝ` on `(Ω, P)`,
`besselSampleVariance (Finset.range n) (fun k ↦ X k ω) → Var[X 0; P]` in `P`-measure. -/
theorem tendstoInMeasure_besselSampleVariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInMeasure P
      (fun n ω ↦ besselSampleVariance (Finset.range n) (fun k ↦ X k ω))
      atTop (fun _ ↦ Var[X 0; P]) :=
  tendstoInMeasure_of_tendsto_ae
    (aestronglyMeasurable_besselSampleVariance fun k ↦
      (hident k).aestronglyMeasurable_iff.mpr hX.aestronglyMeasurable)
    (tendsto_besselSampleVariance_ae hX hindep hident)

private lemma sqrt_mul_finsetSampleMean_sub_eq {n : ℕ} (x : ℕ → ℝ) (μ : ℝ) :
    √(n : ℝ) * (finsetSampleMean (Finset.range n) x - μ) =
      (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, x k - (n : ℝ) * μ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [finsetSampleMean_apply, Finset.card_range]
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
    rw [Real.sq_sqrt hn_pos.le]

/-- **Studentized central limit theorem.** For mutually independent, identically distributed `L²(P)`
real random variables `X : ℕ → Ω → ℝ` with `Var[X 0; P] ≠ 0`, and any target `W` with law
`gaussianReal 0 1`, the Studentized sample mean
`√n * (finsetSampleMean (Finset.range n) (fun k ↦ X k ω) - P[X 0]) / √(besselSampleVariance ...)`
converges in distribution to `W`. -/
theorem tendstoInDistribution_studentized_sampleMean {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P')
    (hX : MemLp (X 0) 2 P) (hvar : Var[X 0; P] ≠ 0) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (finsetSampleMean (Finset.range n) (fun k ↦ X k ω) - P[X 0]) /
        √(besselSampleVariance (Finset.range n) (fun k ↦ X k ω)))
      atTop W (fun _ ↦ P) P' := by
  let v : ℝ := Var[X 0; P]
  have hv_pos : 0 < v := lt_of_le_of_ne (variance_nonneg (X 0) P) hvar.symm
  let c : ℝ := √v
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hv_pos
  have hc_sq : (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) = v.toNNReal := by
    ext
    change c ^ 2 = (v.toNNReal : ℝ)
    dsimp only [c]
    rw [Real.sq_sqrt hv_pos.le, Real.coe_toNNReal _ hv_pos.le]
  have hclt_raw := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (Y := (id : ℝ → ℝ)) (P' := gaussianReal 0 v.toNNReal) HasLaw.id hX hindep hident
  have hclt : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (finsetSampleMean (Finset.range n) (fun k ↦ X k ω) - P[X 0]))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v.toNNReal) := by
    have hfun : (fun (n : ℕ) ω ↦
        √(n : ℝ) * (finsetSampleMean (Finset.range n) (fun k ↦ X k ω) - P[X 0])) =
        fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * P[X 0]) := by
      funext n ω
      exact sqrt_mul_finsetSampleMean_sub_eq (fun k ↦ X k ω) P[X 0]
    rwa [hfun]
  have hZ_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩)
      (gaussianReal 0 v.toNNReal) := by
    rw [hc_sq]
    exact HasLaw.id
  let s : ℕ → Ω → ℝ := fun n ω ↦ √(besselSampleVariance (Finset.range n) (fun k ↦ X k ω))
  have hX_meas : ∀ k, AEStronglyMeasurable (X k) P := fun k ↦
    (hident k).aestronglyMeasurable_iff.mpr hX.aestronglyMeasurable
  have hs_aem : ∀ n, AEMeasurable (s n) P := fun n ↦
    Real.continuous_sqrt.measurable.comp_aemeasurable
      (aestronglyMeasurable_besselSampleVariance hX_meas n).aemeasurable
  have hs_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ s n ω) atTop (𝓝 c) :=
    (tendsto_besselSampleVariance_ae hX hindep hident).mono fun ω hω ↦
      (Real.continuous_sqrt.tendsto v).comp hω
  have hs_meas : TendstoInMeasure P s atTop (fun _ ↦ c) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hs_aem n).aestronglyMeasurable) hs_ae
  have hsc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |s n ω - c|}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [Real.dist_eq] using (tendstoInMeasure_iff_measureReal_dist.mp hs_meas) ε hε
  exact tendstoInDistribution_div_gaussianReal_std hc_pos hclt hZ_law hW hs_aem hsc

/-- **Studentized CLT in terms of `ProbabilityTheory.studentTStatistic`.** Under the hypotheses of
`tendstoInDistribution_studentized_sampleMean`,
`studentTStatistic (Finset.range n) (fun k ↦ X k ω - P[X 0])` converges in distribution to `W`. -/
theorem tendstoInDistribution_studentTStatistic_sub {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P')
    (hX : MemLp (X 0) 2 P) (hvar : Var[X 0; P] ≠ 0) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ studentTStatistic (Finset.range n) (fun k ↦ X k ω - P[X 0]))
      atTop W (fun _ ↦ P) P' := by
  have heq : (fun (n : ℕ) ω ↦ studentTStatistic (Finset.range n) (fun k ↦ X k ω - P[X 0])) =
      fun (n : ℕ) ω ↦ √(n : ℝ) * (finsetSampleMean (Finset.range n) (fun k ↦ X k ω) - P[X 0]) /
        √(besselSampleVariance (Finset.range n) (fun k ↦ X k ω)) := by
    funext n ω
    rw [studentTStatistic_def, Finset.card_range]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr hn⟩
      have hmean : finsetSampleMean (Finset.range n) (fun k ↦ X k ω - P[X 0]) =
          finsetSampleMean (Finset.range n) (fun k ↦ X k ω) - P[X 0] := by
        simpa only [sub_eq_add_neg] using finsetSampleMean_add_const hne (fun k ↦ X k ω) (-P[X 0])
      have hvar' : besselSampleVariance (Finset.range n) (fun k ↦ X k ω - P[X 0]) =
          besselSampleVariance (Finset.range n) (fun k ↦ X k ω) := by
        simpa only [sub_eq_add_neg] using
          besselSampleVariance_add_const hne (fun k ↦ X k ω) (-P[X 0])
      rw [hmean, hvar']
  rw [heq]
  exact tendstoInDistribution_studentized_sampleMean hW hX hvar hindep hident

private lemma measureReal_eq_le_two_mul_kolmogorov_sup {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → ℝ} (hT : Measurable T) (x : ℝ) :
    P.real {ω | T ω = x} ≤
      2 * sSup (Set.range fun y : ℝ ↦ |P.real {ω | T ω ≤ y} - cdf (gaussianReal 0 1) y|) := by
  let D : ℝ := sSup (Set.range fun y : ℝ ↦ |P.real {ω | T ω ≤ y} - cdf (gaussianReal 0 1) y|)
  have hbdd : BddAbove
      (Set.range fun y : ℝ ↦ |P.real {ω | T ω ≤ y} - cdf (gaussianReal 0 1) y|) :=
    bddAbove_range_abs_sub_of_Icc (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
      (isCdf_cdf _).mem_Icc
  have hD : ∀ y : ℝ, |P.real {ω | T ω ≤ y} - cdf (gaussianReal 0 1) y| ≤ D := fun y ↦
    le_csSup hbdd ⟨y, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ := ε * √(2 * π)
  have hη : 0 < η := mul_pos hε (Real.sqrt_pos.mpr (by positivity))
  have hsub : {ω | T ω = x} ⊆ {ω | T ω ≤ x} \ {ω | T ω ≤ x - η} := fun ω (hω : T ω = x) ↦
    ⟨hω.le, fun (hle : T ω ≤ x - η) ↦ by linarith⟩
  have hm1 : MeasurableSet {ω | T ω ≤ x - η} := measurableSet_le hT measurable_const
  have hm_diff : P.real ({ω | T ω ≤ x} \ {ω | T ω ≤ x - η}) =
      P.real {ω | T ω ≤ x} - P.real {ω | T ω ≤ x - η} :=
    measureReal_sdiff (μ := P)
      (fun ω (hω : T ω ≤ x - η) ↦ show T ω ≤ x from hω.trans (by linarith)) hm1
  have hle_diff : P.real {ω | T ω = x} ≤ P.real {ω | T ω ≤ x} - P.real {ω | T ω ≤ x - η} :=
    (measureReal_mono hsub).trans_eq hm_diff
  have h1 : P.real {ω | T ω ≤ x} ≤ cdf (gaussianReal 0 1) x + D := by
    linarith [(abs_le.mp (hD x)).2]
  have h2 : cdf (gaussianReal 0 1) (x - η) - D ≤ P.real {ω | T ω ≤ x - η} := by
    linarith [(abs_le.mp (hD (x - η))).1]
  have hlip := abs_cdf_gaussianReal_sub_le 0 one_ne_zero x (x - η)
  simp only [NNReal.coe_one, mul_one, sub_sub_cancel] at hlip
  have hcdf_diff : cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) (x - η) ≤ ε := by
    refine (le_abs_self _).trans (hlip.trans ?_)
    rw [abs_of_pos hη]
    dsimp only [η]
    have hsqrt_ne : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [inv_mul_eq_div, mul_div_cancel_right₀ _ hsqrt_ne]
  linarith

/-- **Two-sided critical-region coverage limit under Gaussian convergence in distribution.**
If real random variables `T n` on `(Ω, P)` converge in distribution to `W` with law
`gaussianReal 0 1`, `δ ∈ Set.Ioo 0 1`, and deterministic critical thresholds `q n` satisfy
`q n → stdNormalQuantile (1 - δ / 2)`, then `P.real {ω | |T n ω| ≤ q n} → 1 - δ`. -/
theorem tendsto_measureReal_abs_le_of_tendstoInDistribution_gaussianReal {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {T : ℕ → Ω → ℝ} {W : Ω' → ℝ} {q : ℕ → ℝ}
    {δ : ℝ} (hT : TendstoInDistribution T atTop W (fun _ ↦ P) P')
    (hW : HasLaw W (gaussianReal 0 1) P') (hδ : δ ∈ Set.Ioo 0 1)
    (hq : Tendsto q atTop (𝓝 (stdNormalQuantile (1 - δ / 2)))) :
    Tendsto (fun n : ℕ ↦ P.real {ω | |T n ω| ≤ q n}) atTop (𝓝 (1 - δ)) := by
  let z : ℝ := stdNormalQuantile (1 - δ / 2)
  have hz_pos : 0 < z := by
    rw [← stdNormalQuantile_inv_two]
    exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hδ.1, hδ.2], by linarith [hδ.1]⟩ (by linarith [hδ.2])
  have hcdf_z : cdf (gaussianReal 0 1) z = 1 - δ / 2 :=
    cdf_gaussianReal_stdNormalQuantile (by linarith [hδ.1, hδ.2]) (by linarith [hδ.1])
  have hcdf_neg_z : cdf (gaussianReal 0 1) (-z) = δ / 2 := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, hcdf_z]
    ring
  have hD_lim : Tendsto (fun n ↦ sSup (Set.range fun x : ℝ ↦
      |P.real {ω | T n ω ≤ x} - cdf (gaussianReal 0 1) x|)) atTop (𝓝 0) :=
    (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub one_ne_zero
      hT.forall_aemeasurable hW).mp hT
  have hq_pos : ∀ᶠ n in atTop, 0 ≤ q n := (hq.eventually (lt_mem_nhds hz_pos)).mono fun _ hn ↦
    hn.le
  rw [Metric.tendsto_nhds]
  intro ε hε
  let D : ℕ → ℝ := fun n ↦ sSup (Set.range fun x : ℝ ↦
    |P.real {ω | T n ω ≤ x} - cdf (gaussianReal 0 1) x|)
  have herr_lim : Tendsto
      (fun n ↦ 4 * D n + 2 * ((√(2 * π))⁻¹ * |q n - z|)) atTop (𝓝 0) := by
    have hq_dist : Tendsto (fun n ↦ |q n - z|) atTop (𝓝 0) := by
      simpa only [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hq
    simpa only [mul_zero, add_zero] using
      (hD_lim.const_mul 4).add ((hq_dist.const_mul (√(2 * π))⁻¹).const_mul 2)
  filter_upwards [hq_pos, herr_lim.eventually (gt_mem_nhds hε)] with n hqn h_err
  let T' : Ω → ℝ := (hT.forall_aemeasurable n).mk (T n)
  have hT'_meas : Measurable T' := (hT.forall_aemeasurable n).measurable_mk
  have hT'_ae : T n =ᵐ[P] T' := (hT.forall_aemeasurable n).ae_eq_mk
  have hP_eq : ∀ y : ℝ, P.real {ω | T n ω ≤ y} = P.real {ω | T' ω ≤ y} := fun y ↦
    measureReal_congr (hT'_ae.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω])
  have hP_abs : P.real {ω | |T n ω| ≤ q n} = P.real {ω | |T' ω| ≤ q n} :=
    measureReal_congr (hT'_ae.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω])
  have hD_eq : D n = sSup (Set.range fun y : ℝ ↦
      |P.real {ω | T' ω ≤ y} - cdf (gaussianReal 0 1) y|) := by
    simp only [D, hP_eq]
  have hbdd : BddAbove (Set.range fun y : ℝ ↦
      |P.real {ω | T' ω ≤ y} - cdf (gaussianReal 0 1) y|) :=
    bddAbove_range_abs_sub_of_Icc (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
      (isCdf_cdf _).mem_Icc
  have hD_le : ∀ y : ℝ, |P.real {ω | T' ω ≤ y} - cdf (gaussianReal 0 1) y| ≤ D n := fun y ↦ by
    rw [hD_eq]
    exact le_csSup hbdd ⟨y, rfl⟩
  have hm : MeasurableSet {ω | T' ω ≤ -q n} := measurableSet_le hT'_meas measurable_const
  have hm_diff : P.real ({ω | T' ω ≤ q n} \ {ω | T' ω ≤ -q n}) =
      P.real {ω | T' ω ≤ q n} - P.real {ω | T' ω ≤ -q n} :=
    measureReal_sdiff (μ := P)
      (fun ω (hω : T' ω ≤ -q n) ↦ show T' ω ≤ q n from hω.trans (by linarith)) hm
  have hlow : P.real {ω | T' ω ≤ q n} - P.real {ω | T' ω ≤ -q n} ≤
      P.real {ω | |T' ω| ≤ q n} := by
    have hsub : {ω | T' ω ≤ q n} \ {ω | T' ω ≤ -q n} ⊆ {ω | |T' ω| ≤ q n} := by
      intro ω ⟨h1, h2⟩
      have h1' : T' ω ≤ q n := h1
      have h2' : ¬ T' ω ≤ -q n := h2
      exact abs_le.mpr ⟨(not_le.mp h2').le, h1'⟩
    exact hm_diff.symm.trans_le (measureReal_mono hsub)
  have hup : P.real {ω | |T' ω| ≤ q n} ≤
      P.real {ω | T' ω ≤ q n} - P.real {ω | T' ω ≤ -q n} + P.real {ω | T' ω = -q n} := by
    have hsub : {ω | |T' ω| ≤ q n} ⊆
        ({ω | T' ω ≤ q n} \ {ω | T' ω ≤ -q n}) ∪ {ω | T' ω = -q n} := by
      intro ω (hω : |T' ω| ≤ q n)
      obtain ⟨h1, h2⟩ := abs_le.mp hω
      rcases eq_or_lt_of_le h1 with h_eq | h_lt
      · exact Or.inr h_eq.symm
      · exact Or.inl ⟨h2, not_le.mpr h_lt⟩
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq (by rw [hm_diff]))
  have h_atom : P.real {ω | T' ω = -q n} ≤ 2 * D n := by
    rw [hD_eq]
    exact measureReal_eq_le_two_mul_kolmogorov_sup hT'_meas (-q n)
  have hlip1 : |cdf (gaussianReal 0 1) (q n) - cdf (gaussianReal 0 1) z| ≤
      (√(2 * π))⁻¹ * |q n - z| := by
    simpa only [NNReal.coe_one, mul_one] using abs_cdf_gaussianReal_sub_le 0 one_ne_zero (q n) z
  have hlip2 : |cdf (gaussianReal 0 1) (-q n) - cdf (gaussianReal 0 1) (-z)| ≤
      (√(2 * π))⁻¹ * |q n - z| := by
    simpa only [NNReal.coe_one, mul_one, neg_sub_neg, abs_sub_comm] using
      abs_cdf_gaussianReal_sub_le 0 one_ne_zero (-q n) (-z)
  have h_cdf_target : cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z) = 1 - δ := by
    rw [hcdf_z, hcdf_neg_z]
    ring
  rw [Real.dist_eq, hP_abs]
  obtain ⟨hD1_lo, hD1_hi⟩ := abs_le.mp (hD_le (q n))
  obtain ⟨hD2_lo, hD2_hi⟩ := abs_le.mp (hD_le (-q n))
  obtain ⟨hL1_lo, hL1_hi⟩ := abs_le.mp hlip1
  obtain ⟨hL2_lo, hL2_hi⟩ := abs_le.mp hlip2
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- **Asymptotic Student-$t$ confidence interval coverage.** For mutually independent, identically
distributed `L²(P)` real random variables `X : ℕ → Ω → ℝ` with `Var[X 0; P] ≠ 0` and any
confidence parameter `δ ∈ Set.Ioo 0 1`, the coverage probability of the two-sided Student-$t$
confidence interval around `finsetSampleMean (Finset.range n) (fun k ↦ X k ω)` with critical
value `(studentTMeasure ((n : ℝ) - 1)).quantile (1 - δ / 2)` converges to `1 - δ` as `n → ∞`. -/
theorem tendsto_measureReal_studentT_confidenceInterval_coverage {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : MemLp (X 0) 2 P)
    (hvar : Var[X 0; P] ≠ 0) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      |finsetSampleMean (Finset.range n) (fun k ↦ X k ω) - P[X 0]| ≤
        (studentTMeasure ((n : ℝ) - 1)).quantile (1 - δ / 2) *
          √(besselSampleVariance (Finset.range n) (fun k ↦ X k ω)) / √(n : ℝ)})
      atTop (𝓝 (1 - δ)) := by
  let T : ℕ → Ω → ℝ := fun n ω ↦
    √(n : ℝ) * (finsetSampleMean (Finset.range n) (fun k ↦ X k ω) - P[X 0]) /
      √(besselSampleVariance (Finset.range n) (fun k ↦ X k ω))
  let q : ℕ → ℝ := fun n ↦ (studentTMeasure ((n : ℝ) - 1)).quantile (1 - δ / 2)
  have hν_top : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hq_lim : Tendsto q atTop (𝓝 (stdNormalQuantile (1 - δ / 2))) :=
    tendsto_quantile_studentTMeasure hν_top ⟨by linarith [hδ.1, hδ.2], by linarith [hδ.1]⟩
  have hT_dist : TendstoInDistribution T atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) :=
    tendstoInDistribution_studentized_sampleMean HasLaw.id hX hvar hindep hident
  have hcov_T : Tendsto (fun n : ℕ ↦ P.real {ω | |T n ω| ≤ q n}) atTop (𝓝 (1 - δ)) :=
    tendsto_measureReal_abs_le_of_tendstoInDistribution_gaussianReal hT_dist HasLaw.id hδ hq_lim
  have hv_pos : 0 < Var[X 0; P] := lt_of_le_of_ne (variance_nonneg (X 0) P) hvar.symm
  have hS_zero : Tendsto (fun n : ℕ ↦
      P.real {ω | √(besselSampleVariance (Finset.range n) (fun k ↦ X k ω)) = 0})
      atTop (𝓝 0) := by
    have hs_in_meas := tendstoInMeasure_besselSampleVariance hX hindep hident
    have hprob := (tendstoInMeasure_iff_measureReal_dist.mp hs_in_meas) Var[X 0; P] hv_pos
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_) hprob
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    have hvar0 : besselSampleVariance (Finset.range n) (fun k ↦ X k ω) ≤ 0 := by
      rwa [Real.sqrt_eq_zero'] at hω
    rw [abs_of_neg (by linarith)]
    linarith
  have hdiff_zero : Tendsto (fun n : ℕ ↦
      P.real {ω | |finsetSampleMean (Finset.range n) (fun k ↦ X k ω) - P[X 0]| ≤
        q n * √(besselSampleVariance (Finset.range n) (fun k ↦ X k ω)) / √(n : ℝ)} -
        P.real {ω | |T n ω| ≤ q n})
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simp_rw [Real.norm_eq_abs]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hS_zero
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hset_eq : {ω | |finsetSampleMean (Finset.range 0) (fun k ↦ X k ω) - P[X 0]| ≤
          q 0 * √(besselSampleVariance (Finset.range 0) (fun k ↦ X k ω)) / √(0 : ℝ)} ⊆
          {ω | √(besselSampleVariance (Finset.range 0) (fun k ↦ X k ω)) = 0} := by
        intro ω _; simp
      have hset_T : {ω | |T 0 ω| ≤ q 0} ⊆
          {ω | √(besselSampleVariance (Finset.range 0) (fun k ↦ X k ω)) = 0} := by
        intro ω _; simp
      have h1 : P.real {ω | |finsetSampleMean (Finset.range 0) (fun k ↦ X k ω) - P[X 0]| ≤
          q 0 * √(besselSampleVariance (Finset.range 0) (fun k ↦ X k ω)) / √(0 : ℝ)} ≤
          P.real {ω | √(besselSampleVariance (Finset.range 0) (fun k ↦ X k ω)) = 0} :=
        measureReal_mono hset_eq
      have h2 : P.real {ω | |T 0 ω| ≤ q 0} ≤
          P.real {ω | √(besselSampleVariance (Finset.range 0) (fun k ↦ X k ω)) = 0} :=
        measureReal_mono hset_T
      have h0A : 0 ≤ P.real {ω | |finsetSampleMean (Finset.range 0) (fun k ↦ X k ω) - P[X 0]| ≤
          q 0 * √(besselSampleVariance (Finset.range 0) (fun k ↦ X k ω)) / √(0 : ℝ)} :=
        measureReal_nonneg
      have h0B : 0 ≤ P.real {ω | |T 0 ω| ≤ q 0} := measureReal_nonneg
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    · have hsqrt_n : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      let A := {ω | |finsetSampleMean (Finset.range n) (fun k ↦ X k ω) - P[X 0]| ≤
        q n * √(besselSampleVariance (Finset.range n) (fun k ↦ X k ω)) / √(n : ℝ)}
      let B := {ω | |T n ω| ≤ q n}
      let E := {ω | √(besselSampleVariance (Finset.range n) (fun k ↦ X k ω)) = 0}
      have hequiv : ∀ ω ∉ E, ω ∈ A ↔ ω ∈ B := by
        intro ω hωE
        have hs_pos : 0 < √(besselSampleVariance (Finset.range n) (fun k ↦ X k ω)) :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hωE)
        have hT_abs : |T n ω| = √(n : ℝ) *
            |finsetSampleMean (Finset.range n) (fun k ↦ X k ω) - P[X 0]| /
            √(besselSampleVariance (Finset.range n) (fun k ↦ X k ω)) := by
          dsimp only [T]
          rw [abs_div, abs_mul, abs_of_pos hsqrt_n, abs_of_pos hs_pos]
        simp only [A, B, Set.mem_ofPred_eq, hT_abs]
        rw [div_le_iff₀ hs_pos, le_div_iff₀ hsqrt_n, mul_comm (q n)]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      have hAB : A ⊆ B ∪ E := fun ω hωA ↦ by
        by_cases hωE : ω ∈ E
        · exact Or.inr hωE
        · exact Or.inl ((hequiv ω hωE).mp hωA)
      have hBA : B ⊆ A ∪ E := fun ω hωB ↦ by
        by_cases hωE : ω ∈ E
        · exact Or.inr hωE
        · exact Or.inl ((hequiv ω hωE).mpr hωB)
      have h1 : P.real A ≤ P.real B + P.real E :=
        (measureReal_mono hAB).trans (measureReal_union_le B E)
      have h2 : P.real B ≤ P.real A + P.real E :=
        (measureReal_mono hBA).trans (measureReal_union_le A E)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  simpa only [q, zero_add, sub_add_cancel] using hdiff_zero.add hcov_T

end AsymptoticConfidenceInterval

/-! ### 4. Nontrivial witness and `ν = 2` non-convergence sharpness -/

section Witnesses

/-- **Nontrivial witness on `(ℕ → ℝ, Measure.infinitePi (fun _ ↦ gaussianReal 0 1))`.**
Along `ν n = (n : ℝ) + 1`, Student's $t$ laws converge weakly to `gaussianReal 0 1`, the upper
quartile converges to `stdNormalQuantile (3 / 4)`, and for the i.i.d. coordinate process
`X k ω = ω k` the sample variance converges in probability to `1` while the two-sided `50%`
Student-$t$ confidence interval coverage converges to `1 - 1 / 2 = 1 / 2`. -/
theorem exists_nontrivial_studentT_limit_and_ci :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : ℕ → Ω → ℝ),
      Tendsto
        (fun (n : ℕ) ↦ @Measure.toProbabilityMeasure ℝ _ (studentTMeasure ((n : ℝ) + 1))
          (isProbabilityMeasure_studentTMeasure (by positivity)))
        atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) ∧
      Tendsto (fun (n : ℕ) ↦ (studentTMeasure ((n : ℝ) + 1)).quantile (3 / 4))
        atTop (𝓝 (stdNormalQuantile (3 / 4))) ∧
      TendstoInMeasure P
        (fun n ω ↦ besselSampleVariance (Finset.range n) (fun k ↦ X k ω))
        atTop (fun _ ↦ 1) ∧
      Tendsto (fun n : ℕ ↦ P.real {ω |
        |finsetSampleMean (Finset.range n) (fun k ↦ X k ω) - P[X 0]| ≤
          (studentTMeasure ((n : ℝ) - 1)).quantile (1 - (1 / 2 : ℝ) / 2) *
            √(besselSampleVariance (Finset.range n) (fun k ↦ X k ω)) / √(n : ℝ)})
        atTop (𝓝 (1 - 1 / 2 : ℝ)) := by
  let Ω := ℕ → ℝ
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let X : ℕ → Ω → ℝ := fun k ω ↦ ω k
  have hP_prob : IsProbabilityMeasure P := by
    dsimp only [P]
    infer_instance
  have hX0_law : HasLaw (X 0) (gaussianReal 0 1) P :=
    ⟨(measurable_pi_apply 0).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) 0⟩
  have hX0_memLp : MemLp (X 0) 2 P := by
    have mp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) 0
    exact (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving mp
  have hX0_var : Var[X 0; P] = 1 := by
    rw [hX0_law.variance_eq, variance_id_gaussianReal]
    simp
  have hX_ind : iIndepFun X P :=
    iIndepFun_eval_infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  have hX_id : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    Measure.identDistrib_eval_infinitePi (gaussianReal 0 1) i 0
  have hν_top : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hvar_in_meas := tendstoInMeasure_besselSampleVariance hX0_memLp hX_ind hX_id
  rw [hX0_var] at hvar_in_meas
  refine ⟨Ω, inferInstance, inferInstance, P, hP_prob, X,
    tendsto_studentTMeasure_gaussianReal (fun _ ↦ by positivity) hν_top,
    tendsto_quantile_studentTMeasure hν_top ⟨by norm_num, by norm_num⟩,
    hvar_in_meas,
    tendsto_measureReal_studentT_confidenceInterval_coverage hX0_memLp
      (by rw [hX0_var]; exact one_ne_zero) hX_ind hX_id ⟨by norm_num, by norm_num⟩⟩

/-- **Sharpness of `Tendsto ν atTop atTop` at the variance boundary `ν = 2`.** The constant
degree-`2` Student-$t$ sequence `n ↦ studentTMeasure 2` does not converge weakly to
`gaussianReal 0 1`, because `x ↦ x ^ 2` is integrable under `gaussianReal 0 1` whereas it fails to
be integrable under `studentTMeasure 2`. -/
theorem not_tendsto_studentTMeasure_const_gaussianReal :
    let μ₂ : ProbabilityMeasure ℝ := @Measure.toProbabilityMeasure ℝ _
      (studentTMeasure 2) (isProbabilityMeasure_studentTMeasure zero_lt_two)
    ¬ Tendsto (fun _ : ℕ ↦ μ₂) atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  intro μ₂ htend
  have h_eq : μ₂ = (gaussianReal 0 1).toProbabilityMeasure :=
    tendsto_nhds_unique tendsto_const_nhds htend
  have h_meas_eq : (μ₂ : Measure ℝ) = gaussianReal 0 1 :=
    congrArg Subtype.val h_eq
  have hint_gauss : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [← h_meas_eq] at hint_gauss
  exact not_integrable_sq_studentTMeasure zero_lt_two le_rfl hint_gauss

end Witnesses

end ProbabilityTheory

end

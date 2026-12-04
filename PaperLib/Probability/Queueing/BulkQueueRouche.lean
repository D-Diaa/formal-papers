module

public import PaperLib.Combinatorics.Analytic.QuasiPower
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Analytic.Order
public import TauCeti.Probability.Distributions.Poisson.Mixed.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Complex Probability Generating Functions, Rational Identity, and Rouché Root Localization

This module develops the complex-analytic foundation for stationary bulk-service queues
$Q = R + Y$ with $R = (Q - S)^+$ and batch capacity weights $s_0, \dots, s_C$:

1. **Complex PGF Properties**: continuity and unit bound on `closedBall 0 1`
   (`ProbabilityTheory.continuousOn_complexPgf_closedBall_one`,
   `ProbabilityTheory.norm_complexPgf_le_one`), conjugation symmetry
   (`ProbabilityTheory.complexPgf_conj`), convolution multiplicativity
   (`ProbabilityTheory.complexPgf_conv`), and second/third moment derivatives at `1`
   (`ProbabilityTheory.iteratedDeriv_two_complexPgf_one`,
   `ProbabilityTheory.iteratedDeriv_three_complexPgf_one`) for
   `Combinatorics.Analytic.complexPgf`.
2. **Stationary Rational Identity**: `ProbabilityTheory.bulkQueueNum`,
   `ProbabilityTheory.bulkQueueRevPoly`, `ProbabilityTheory.bulkQueueClearedDen`,
   `ProbabilityTheory.bulkQueueDen`, and the cleared and rational identities
   (`ProbabilityTheory.bulkQueue_cleared_identity`,
   `ProbabilityTheory.bulkQueue_rational_identity`,
   `ProbabilityTheory.bulkQueue_cleared_identity_of_measure`).
3. **Rouché Root Counting and Localization**: `ProbabilityTheory.rouche_bulkQueueClearedDen`
   establishes via `TauCeti.rouche_add` that under stability $\mathbb{E}[Y] < \mathbb{E}[S]$ the
   cleared denominator has exactly $C$ roots (counted with multiplicity) in `closedBall 0 1`, none
   in $(0, 1)$, conjugate-symmetric multiplicities, simple roots on `sphere 0 1`, and `z = 1` as
   the unique unit-circle root whenever `0 < y.real {0}` and `0 < y.real {1}`.

## Main declarations

* `ProbabilityTheory.continuousOn_complexPgf_closedBall_one`,
  `ProbabilityTheory.complexPgf_conj`, `ProbabilityTheory.complexPgf_conv`,
  `ProbabilityTheory.iteratedDeriv_two_complexPgf_one`,
  `ProbabilityTheory.iteratedDeriv_three_complexPgf_one`.
* `ProbabilityTheory.bulkQueueNum`, `ProbabilityTheory.bulkQueueRevPoly`,
  `ProbabilityTheory.bulkQueueClearedDen`, `ProbabilityTheory.bulkQueueDen`,
  `ProbabilityTheory.bulkQueueNumPoly`, `ProbabilityTheory.bulkQueue_cleared_identity`,
  `ProbabilityTheory.bulkQueue_rational_identity`,
  `ProbabilityTheory.bulkQueue_cleared_identity_of_measure`.
* `ProbabilityTheory.rouche_bulkQueueClearedDen`,
  `ProbabilityTheory.bulkQueueClearedDen_analyticOrderNatAt_one`,
  `ProbabilityTheory.bulkQueueClearedDen_analyticOrderNatAt_sphere_one`,
  `ProbabilityTheory.bulkQueueClearedDen_ne_zero_of_mem_Ioo`,
  `ProbabilityTheory.bulkQueueClearedDen_ne_zero_of_mem_sphere_one`.
-/

public section

noncomputable section

open Combinatorics.Analytic Complex Filter Finset MeasureTheory Metric Polynomial
  ProbabilityTheory Topology
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

/-! ### 1. Complex Probability Generating Function Properties -/

section ComplexPGF

/-- Evaluation of `Combinatorics.Analytic.complexPgf` at zero gives the singleton mass at `0`. -/
@[simp, grind =]
lemma complexPgf_zero (μ : Measure ℕ) : complexPgf μ 0 = (μ.real {0} : ℂ) := by
  rw [complexPgf_def, tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

/-- For a finite measure on `ℕ`, the singleton masses are summable and sum to `μ.real Set.univ`. -/
lemma hasSum_measureReal_singleton (μ : Measure ℕ) [IsFiniteMeasure μ] :
    HasSum (fun k : ℕ ↦ μ.real {k}) (μ.real Set.univ) := by
  have hint : Integrable (fun _ : ℕ ↦ (1 : ℝ)) (Measure.sum fun k : ℕ ↦ μ {k} • .dirac k) := by
    rw [Measure.sum_smul_dirac μ]; exact integrable_const (1 : ℝ)
  have hs := hasSum_integral_measure hint
  rw [Measure.sum_smul_dirac μ, integral_const, smul_eq_mul, mul_one] at hs
  exact hs.congr_fun fun k ↦ by
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, mul_one, measureReal_def]

/-- Domination and summability of the `complexPgf` series on `closedBall 0 R`. -/
lemma summable_complexPgf_of_norm_le (μ : Measure ℕ) {R : ℝ}
    (hsum : Summable fun k : ℕ ↦ μ.real {k} * R ^ k) {z : ℂ} (hz : ‖z‖ ≤ R) :
    Summable fun k : ℕ ↦ (μ.real {k} : ℂ) * z ^ k :=
  .of_norm_bounded (g := fun k : ℕ ↦ μ.real {k} * R ^ k) hsum fun k ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) measureReal_nonneg

/-- Norm bound for `Combinatorics.Analytic.complexPgf` on `closedBall 0 R`. -/
lemma norm_complexPgf_le_of_norm_le (μ : Measure ℕ) {R : ℝ}
    (hsum : Summable fun k : ℕ ↦ μ.real {k} * R ^ k) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖complexPgf μ z‖ ≤ ∑' k : ℕ, μ.real {k} * R ^ k := by
  rw [complexPgf_def]
  refine (norm_tsum_le_tsum_norm (summable_complexPgf_of_norm_le μ hsum hz).norm).trans
    (Summable.tsum_le_tsum (fun k ↦ ?_) (summable_complexPgf_of_norm_le μ hsum hz).norm hsum)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) measureReal_nonneg

/-- On the closed unit disc, `‖complexPgf μ z‖ ≤ 1` for a probability measure `μ`. -/
lemma norm_complexPgf_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {z : ℂ} (hz : z ∈ closedBall 0 1) : ‖complexPgf μ z‖ ≤ 1 := by
  have hs := hasSum_measureReal_singleton μ
  calc ‖complexPgf μ z‖
      ≤ ∑' k : ℕ, μ.real {k} * (1 : ℝ) ^ k :=
        norm_complexPgf_le_of_norm_le μ (by simpa using hs.summable) (mem_closedBall_zero_iff.mp hz)
    _ = 1 := by simpa [measureReal_def, measure_univ] using hs.tsum_eq

/-- Continuity of `Combinatorics.Analytic.complexPgf` on `closedBall 0 1` for a finite measure. -/
lemma continuousOn_complexPgf_closedBall_one (μ : Measure ℕ) [IsFiniteMeasure μ] :
    ContinuousOn (complexPgf μ) (closedBall 0 1) := by
  have hfn : complexPgf μ = fun z ↦ ∑' k : ℕ, (μ.real {k} : ℂ) * z ^ k :=
    funext (complexPgf_def μ)
  rw [hfn]
  refine continuousOn_tsum (u := fun k ↦ μ.real {k}) (fun k ↦ by fun_prop)
    (hasSum_measureReal_singleton μ).summable fun k z hz ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
  exact mul_le_of_le_one_right measureReal_nonneg
    (pow_le_one₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz))

/-- Conjugation symmetry `complexPgf μ (star z) = star (complexPgf μ z)`. -/
lemma complexPgf_conj (μ : Measure ℕ) (z : ℂ) :
    complexPgf μ (star z) = star (complexPgf μ z) := by
  rw [complexPgf_def, complexPgf_def]
  change ∑' k : ℕ, (μ.real {k} : ℂ) * (starRingEnd ℂ z) ^ k =
    starRingEnd ℂ (∑' k : ℕ, (μ.real {k} : ℂ) * z ^ k)
  rw [Complex.conj_tsum]
  refine tsum_congr fun k ↦ by rw [map_mul, map_pow, Complex.conj_ofReal]

/-- Analyticity of `complexPgf μ` on `ball 0 1` for a finite measure `μ`. -/
theorem analyticOnNhd_complexPgf_ball_one (μ : Measure ℕ) [IsFiniteMeasure μ] :
    AnalyticOnNhd ℂ (complexPgf μ) (ball 0 1) :=
  analyticOnNhd_complexPgf_of_summable zero_lt_one
    (by simpa using (hasSum_measureReal_singleton μ).summable)

/-- Iterated derivatives at zero of `complexPgf μ` recover the singleton masses. -/
lemma iteratedDeriv_complexPgf_zero (μ : Measure ℕ) [IsFiniteMeasure μ] (n : ℕ) :
    iteratedDeriv n (complexPgf μ) 0 = (n ! : ℂ) * (μ.real {n} : ℂ) := by
  have hp := hasFPowerSeriesOnBall_complexPgf_of_summable (μ := μ) zero_lt_one
    (by simpa using (hasSum_measureReal_singleton μ).summable)
  rw [hp.iteratedDeriv_eq_tsum_descFactorial_mul_pow (y := 0) (by simp) n, tsum_eq_single n]
  · simp [Nat.descFactorial_self, mul_comm]
  · intro k hk
    rcases hk.lt_or_gt with hlt | hgt
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hgt)]

/-- Complex PGF sends convolution of finite measures on `ℕ` to multiplication on `closedBall 0 1`.
-/
lemma complexPgf_conv (μ ν : Measure ℕ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {z : ℂ} (hz : z ∈ closedBall 0 1) :
    complexPgf (μ ∗ ν) z = complexPgf μ z * complexPgf ν z := by
  have hball : Set.EqOn (complexPgf (μ ∗ ν)) (fun w ↦ complexPgf μ w * complexPgf ν w)
      (ball 0 1) := by
    refine (analyticOnNhd_complexPgf_ball_one (μ ∗ ν)).eqOn_of_preconnected_of_frequently_eq
      ((analyticOnNhd_complexPgf_ball_one μ).mul (analyticOnNhd_complexPgf_ball_one ν))
      (convex_ball 0 1).isPreconnected (mem_ball_self zero_lt_one) ?_
    have hreal : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        complexPgf (μ ∗ ν) (t : ℂ) = complexPgf μ (t : ℂ) * complexPgf ν (t : ℂ) := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1))] with t ht
      have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
      rw [complexPgf_ofReal (μ ∗ ν) ht1, complexPgf_ofReal μ ht1,
        complexPgf_ofReal ν ht1, Measure.pgf_conv_of_abs_le_one μ ν ht1, Complex.ofReal_mul]
    exact (Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun _ h ↦
      by simpa using h).frequently hreal.frequently
  have hcl : closedBall (0 : ℂ) 1 ⊆ closure (ball 0 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
  exact hball.of_subset_closure (continuousOn_complexPgf_closedBall_one (μ ∗ ν))
    ((continuousOn_complexPgf_closedBall_one μ).mul (continuousOn_complexPgf_closedBall_one ν))
    ball_subset_closedBall hcl hz

/-- A finite measure on `ℕ` whose PGF converges at `R > 1` has finite moments of every order. -/
lemma integrable_pow_of_summable_mul_pow (μ : Measure ℕ) [IsFiniteMeasure μ] {R : ℝ} (hR : 1 < R)
    (hsum : Summable fun k : ℕ ↦ μ.real {k} * R ^ k) (n : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ n) μ := by
  have hlog : 0 < Real.log R := Real.log_pos hR
  have hfin : ∀ k : ℕ, μ {k} ≠ ⊤ := fun k ↦ measure_ne_top μ {k}
  have hexp : Integrable (fun k : ℕ ↦ Real.exp (Real.log R * (k : ℝ))) μ := by
    rw [← Measure.sum_smul_dirac μ, integrable_sum_dirac_iff hfin]
    exact hsum.congr fun k ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (Real.log R), Real.exp_nat_mul,
        Real.exp_log (zero_lt_one.trans hR), ← measureReal_def]
  have hneg : Integrable (fun k : ℕ ↦ Real.exp (-Real.log R * (k : ℝ))) μ := by
    rw [← Measure.sum_smul_dirac μ, integrable_sum_dirac_iff hfin]
    refine (hasSum_measureReal_singleton μ).summable.of_nonneg_of_le (fun _ ↦ by positivity)
      fun k ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← measureReal_def]
        exact mul_le_of_le_one_right measureReal_nonneg <| Real.exp_le_one_iff.mpr <|
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlog.le) (Nat.cast_nonneg k)
  exact integrable_pow_of_integrable_exp_mul hlog.ne' hexp hneg n

/-- Complex-valued first derivative of `complexPgf μ` at `1` under summability at `R > 1`. -/
lemma deriv_complexPgf_one_eq (μ : Measure ℕ) [IsFiniteMeasure μ] {R : ℝ} (hR : 1 < R)
    (hsum : Summable fun k : ℕ ↦ μ.real {k} * R ^ k) :
    deriv (complexPgf μ) 1 = ((∫ k : ℕ, (k : ℝ) ∂μ : ℝ) : ℂ) := by
  have hμ : AnalyticAt ℂ (complexPgf μ) 1 :=
    analyticOnNhd_complexPgf_of_summable (zero_lt_one.trans hR) hsum 1 (by simp [hR])
  obtain ⟨_, hre, him⟩ := deriv_complexPgf_one hμ
  exact Complex.ext (by simp [hre]) (by simp [him])

/-- Second derivative of `complexPgf μ` at `1` in terms of `E[X]` and `Var[X]`. -/
lemma iteratedDeriv_two_complexPgf_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 1 < R) (hsum : Summable fun k : ℕ ↦ μ.real {k} * R ^ k) :
    iteratedDeriv 2 (complexPgf μ) 1 =
      ((Var[fun k : ℕ ↦ (k : ℝ); μ] + (∫ k : ℕ, (k : ℝ) ∂μ) ^ 2 -
        ∫ k : ℕ, (k : ℝ) ∂μ : ℝ) : ℂ) := by
  have hμ : AnalyticAt ℂ (complexPgf μ) 1 :=
    analyticOnNhd_complexPgf_of_summable (zero_lt_one.trans hR) hsum 1 (by simp [hR])
  obtain ⟨_, hre1, him1⟩ := deriv_complexPgf_one hμ
  obtain ⟨_, hvar, him2⟩ := deriv_deriv_complexPgf_one hμ
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have him_sq : ((deriv (complexPgf μ) 1) ^ 2).im = 0 := by
    rw [sq, Complex.mul_im, him1]; ring
  have hre_sq : ((deriv (complexPgf μ) 1) ^ 2).re = (deriv (complexPgf μ) 1).re ^ 2 := by
    rw [sq, Complex.mul_re, him1]; ring
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, hre_sq] at hvar
    have hvar' : Var[fun k : ℕ ↦ (k : ℝ); μ] =
        (deriv (deriv (complexPgf μ)) 1).re + ∫ k : ℕ, (k : ℝ) ∂μ - (∫ k : ℕ, (k : ℝ) ∂μ) ^ 2 := by
      simpa [hre1] using hvar
    simp only [Complex.ofReal_re]
    linarith
  · rw [him2, Complex.ofReal_im]

/-- Third derivative of `complexPgf μ` at `1` in terms of mean, variance, and third central
moment. -/
lemma iteratedDeriv_three_complexPgf_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 1 < R) (hsum : Summable fun k : ℕ ↦ μ.real {k} * R ^ k) :
    iteratedDeriv 3 (complexPgf μ) 1 =
      ((∫ k : ℕ, ((k : ℝ) - ∫ j : ℕ, (j : ℝ) ∂μ) ^ 3 ∂μ +
        3 * ((∫ k : ℕ, (k : ℝ) ∂μ) - 1) * Var[fun k : ℕ ↦ (k : ℝ); μ] +
        (∫ k : ℕ, (k : ℝ) ∂μ) * ((∫ k : ℕ, (k : ℝ) ∂μ) - 1) *
          ((∫ k : ℕ, (k : ℝ) ∂μ) - 2) : ℝ) : ℂ) := by
  set m := ∫ k : ℕ, (k : ℝ) ∂μ
  set v := Var[fun k : ℕ ↦ (k : ℝ); μ]
  have hμ : AnalyticAt ℂ (complexPgf μ) 1 :=
    analyticOnNhd_complexPgf_of_summable (zero_lt_one.trans hR) hsum 1 (by simp [hR])
  obtain ⟨hs3, heq3⟩ := summable_descFactorial_complexPgf_of_analyticAt_one hμ 3
  have him3 : (iteratedDeriv 3 (complexPgf μ) 1).im = 0 := by
    have h3 := im_iteratedDeriv_eq_zero_of_real (c := 1) (by simpa using hμ)
      (by
        filter_upwards [Ioo_mem_nhds zero_lt_one hR] with x hx
        have hs : Summable fun k : ℕ ↦ μ.real {k} * x ^ k :=
          hsum.of_nonneg_of_le (fun k ↦ mul_nonneg measureReal_nonneg (pow_nonneg hx.1.le k))
            fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2.le k)
              measureReal_nonneg
        have hC : HasSum (fun k : ℕ ↦ ((μ.real {k} : ℝ) : ℂ) * (x : ℂ) ^ k)
            ((∑' k : ℕ, μ.real {k} * x ^ k : ℝ) : ℂ) := by
          simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow] using
            Complex.ofRealCLM.hasSum hs.hasSum
        rw [complexPgf_def, hC.tsum_eq, Complex.ofReal_im]) 3
    simpa using h3
  have h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ := by
    simpa using integrable_pow_of_summable_mul_pow μ hR hsum 1
  have h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ := integrable_pow_of_summable_mul_pow μ hR hsum 2
  have h3 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 3) μ := integrable_pow_of_summable_mul_pow μ hR hsum 3
  have hv : v = ∫ k : ℕ, (k : ℝ) ^ 2 ∂μ - m ^ 2 :=
    variance_eq_sub ((memLp_two_iff_integrable_sq (by fun_prop)).mpr h2)
  have hdesc : (fun k : ℕ ↦ (k.descFactorial 3 : ℝ)) =
      fun k : ℕ ↦ ((k : ℝ) ^ 3 - 3 * (k : ℝ) ^ 2) + 2 * (k : ℝ) := by
    ext k; rcases k with _ | _ | k
    · simp
    · norm_num
    · simp [Nat.descFactorial_succ]; ring
  have hsub3 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 3 - 3 * m * (k : ℝ) ^ 2) μ :=
    h3.sub (h2.const_mul (3 * m))
  have hadd3 : Integrable (fun k : ℕ ↦ ((k : ℝ) ^ 3 - 3 * m * (k : ℝ) ^ 2) + 3 * m ^ 2 * (k : ℝ))
      μ := hsub3.add (h1.const_mul (3 * m ^ 2))
  have hm3 : ∫ k : ℕ, ((k : ℝ) - m) ^ 3 ∂μ =
      (∫ k : ℕ, (k : ℝ) ^ 3 ∂μ) - 3 * m * (∫ k : ℕ, (k : ℝ) ^ 2 ∂μ) + 2 * m ^ 3 := by
    have hc : (fun k : ℕ ↦ ((k : ℝ) - m) ^ 3) =
        fun k : ℕ ↦ (((k : ℝ) ^ 3 - 3 * m * (k : ℝ) ^ 2) + 3 * m ^ 2 * (k : ℝ)) - m ^ 3 := by
      ext k; ring
    rw [hc, integral_sub hadd3 (integrable_const _), integral_add hsub3 (h1.const_mul (3 * m ^ 2)),
      integral_sub h3 (h2.const_mul _), integral_const_mul, integral_const_mul, integral_const]
    simp only [smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
    change (∫ k : ℕ, (k : ℝ) ^ 3 ∂μ) - 3 * m * (∫ k : ℕ, (k : ℝ) ^ 2 ∂μ) + 3 * m ^ 2 * m - m ^ 3 = _
    ring
  have hfac3 : ∫ k : ℕ, (k.descFactorial 3 : ℝ) ∂μ =
      (∫ k : ℕ, (k : ℝ) ^ 3 ∂μ) - 3 * (∫ k : ℕ, (k : ℝ) ^ 2 ∂μ) + 2 * m := by
    rw [hdesc]
    have hsub : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 3 - 3 * (k : ℝ) ^ 2) μ :=
      h3.sub (h2.const_mul 3)
    rw [integral_add hsub (h1.const_mul 2), integral_sub h3 (h2.const_mul 3),
      integral_const_mul, integral_const_mul]
  have hint3 : Integrable (fun k : ℕ ↦ (k.descFactorial 3 : ℝ)) μ :=
    h3.mono' (by fun_prop) (.of_forall fun k ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast k.descFactorial_le_pow 3)
  have heq3' : (iteratedDeriv 3 (complexPgf μ) 1).re = ∫ k : ℕ, (k.descFactorial 3 : ℝ) ∂μ := by
    rw [← heq3, integral_countable hint3]
    congr 1 with k; simp [smul_eq_mul, mul_comm]
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    rw [heq3', hfac3, hm3, hv]
    ring
  · simp [him3]

end ComplexPGF

/-! ### 2. Bulk-Service Queue Rational Transform -/

section RationalTransform

/-- Numerator polynomial of the stationary bulk-service queue PGF. -/
def bulkQueueNum (C : ℕ) (s q : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ u ∈ Finset.range (C + 1), (s u : ℂ) *
    ∑ i ∈ Finset.range (u + 1), (q i : ℂ) * (z ^ C - z ^ (C - u + i))

/-- Definitional unfolding of `ProbabilityTheory.bulkQueueNum`. -/
lemma bulkQueueNum_def (C : ℕ) (s q : ℕ → ℝ) (z : ℂ) :
    bulkQueueNum C s q z = ∑ u ∈ Finset.range (C + 1), (s u : ℂ) *
      ∑ i ∈ Finset.range (u + 1), (q i : ℂ) * (z ^ C - z ^ (C - u + i)) := by rfl

/-- Reverse capacity polynomial `∑ u ≤ C, s u * z ^ (C - u)`. -/
def bulkQueueRevPoly (C : ℕ) (s : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ u ∈ Finset.range (C + 1), (s u : ℂ) * z ^ (C - u)

/-- Definitional unfolding of `ProbabilityTheory.bulkQueueRevPoly`. -/
lemma bulkQueueRevPoly_def (C : ℕ) (s : ℕ → ℝ) (z : ℂ) :
    bulkQueueRevPoly C s z = ∑ u ∈ Finset.range (C + 1), (s u : ℂ) * z ^ (C - u) := by rfl

/-- Cleared denominator `z ^ C - Y z * bulkQueueRevPoly C s z`. -/
def bulkQueueClearedDen (C : ℕ) (s : ℕ → ℝ) (Y : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ C - Y z * bulkQueueRevPoly C s z

/-- Definitional unfolding of `ProbabilityTheory.bulkQueueClearedDen`. -/
lemma bulkQueueClearedDen_def (C : ℕ) (s : ℕ → ℝ) (Y : ℂ → ℂ) (z : ℂ) :
    bulkQueueClearedDen C s Y z = z ^ C - Y z * bulkQueueRevPoly C s z := by rfl

/-- Uncleared denominator `z ^ C / Y z - bulkQueueRevPoly C s z`. -/
def bulkQueueDen (C : ℕ) (s : ℕ → ℝ) (Y : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ C / Y z - bulkQueueRevPoly C s z

/-- Definitional unfolding of `ProbabilityTheory.bulkQueueDen`. -/
lemma bulkQueueDen_def (C : ℕ) (s : ℕ → ℝ) (Y : ℂ → ℂ) (z : ℂ) :
    bulkQueueDen C s Y z = z ^ C / Y z - bulkQueueRevPoly C s z := by rfl

/-- `bulkQueueNum` vanishes at `z = 1`. -/
@[simp, grind =]
lemma bulkQueueNum_one (C : ℕ) (s q : ℕ → ℝ) : bulkQueueNum C s q 1 = 0 := by
  simp [bulkQueueNum_def]

/-- For `1 ≤ C`, `bulkQueueNum C s q 0 = -(s C : ℂ) * (q 0 : ℂ)`. -/
@[simp, grind =]
lemma bulkQueueNum_zero {C : ℕ} (hC : 1 ≤ C) (s q : ℕ → ℝ) :
    bulkQueueNum C s q 0 = -(s C : ℂ) * (q 0 : ℂ) := by
  have hC0 : C ≠ 0 := Nat.pos_iff_ne_zero.mp hC
  rw [bulkQueueNum_def, Finset.sum_eq_single C]
  · rw [Finset.sum_eq_single 0]
    · simp [zero_pow hC0]
    · intro i _ hi; simp [zero_pow hC0, hi]
    · simp
  · intro u hu huC
    have hu_lt : u < C := by have := Finset.mem_range.mp hu; omega
    have hin : ∑ i ∈ Finset.range (u + 1),
        (q i : ℂ) * ((0 : ℂ) ^ C - (0 : ℂ) ^ (C - u + i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hpos : C - u + i ≠ 0 := by omega
        simp [zero_pow hC0, zero_pow hpos]
    rw [hin, mul_zero]
  · simp

/-- `bulkQueueRevPoly` at `z = 1` equals `∑ u ≤ C, s u`. -/
@[simp, grind =]
lemma bulkQueueRevPoly_one (C : ℕ) (s : ℕ → ℝ) :
    bulkQueueRevPoly C s 1 = ((∑ u ∈ Finset.range (C + 1), s u : ℝ) : ℂ) := by
  simp [bulkQueueRevPoly_def]

/-- `bulkQueueRevPoly` at `z = 0` equals `s C`. -/
@[simp, grind =]
lemma bulkQueueRevPoly_zero (C : ℕ) (s : ℕ → ℝ) : bulkQueueRevPoly C s 0 = (s C : ℂ) := by
  rw [bulkQueueRevPoly_def, Finset.sum_eq_single C]
  · simp
  · intro u hu huC
    have hu_lt : u < C := by have := Finset.mem_range.mp hu; omega
    simp [zero_pow (Nat.sub_ne_zero_of_lt hu_lt)]
  · simp

/-- `bulkQueueClearedDen` vanishes at `z = 1` when `Y 1 = 1` and `∑ u ≤ C, s u = 1`. -/
lemma bulkQueueClearedDen_one (C : ℕ) (s : ℕ → ℝ) (Y : ℂ → ℂ)
    (hs : ∑ u ∈ Finset.range (C + 1), s u = 1) (hY : Y 1 = 1) :
    bulkQueueClearedDen C s Y 1 = 0 := by
  rw [bulkQueueClearedDen_def, bulkQueueRevPoly_one, hs, hY]; simp

/-- Polynomial form of `bulkQueueNum`. -/
def bulkQueueNumPoly (C : ℕ) (s q : ℕ → ℝ) : ℂ[X] :=
  ∑ u ∈ Finset.range (C + 1), Polynomial.C (s u : ℂ) *
    ∑ i ∈ Finset.range (u + 1), Polynomial.C (q i : ℂ) *
      (Polynomial.X ^ C - Polynomial.X ^ (C - u + i))

/-- Definitional unfolding of `ProbabilityTheory.bulkQueueNumPoly`. -/
lemma bulkQueueNumPoly_def (C : ℕ) (s q : ℕ → ℝ) :
    bulkQueueNumPoly C s q =
      ∑ u ∈ Finset.range (C + 1), Polynomial.C (s u : ℂ) *
        ∑ i ∈ Finset.range (u + 1), Polynomial.C (q i : ℂ) *
          (Polynomial.X ^ C - Polynomial.X ^ (C - u + i)) := by rfl

/-- Evaluation of `bulkQueueNumPoly` matches `bulkQueueNum`. -/
@[simp, grind =]
lemma eval_bulkQueueNumPoly (C : ℕ) (s q : ℕ → ℝ) (z : ℂ) :
    (bulkQueueNumPoly C s q).eval z = bulkQueueNum C s q z := by
  rw [bulkQueueNumPoly_def, bulkQueueNum_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_mul, map_sum]
  simp

/-- Degree bound `natDegree (bulkQueueNumPoly C s q) ≤ C`. -/
lemma natDegree_bulkQueueNumPoly_le (C : ℕ) (s q : ℕ → ℝ) :
    (bulkQueueNumPoly C s q).natDegree ≤ C := by
  rw [bulkQueueNumPoly_def]
  refine (Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le fun u hu ↦
    (Polynomial.natDegree_C_mul_le _ _).trans <| (Polynomial.natDegree_sum_le _ _).trans <|
      Finset.sup_le fun i hi ↦ (Polynomial.natDegree_C_mul_le _ _).trans <|
        (Polynomial.natDegree_sub_le _ _).trans ?_
  have hu_le : u ≤ C := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  have hi_le : i ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp [show C - u + i ≤ C by omega]

/-- Helper for `bulkQueue_cleared_identity`: shifts the queue tail series by `u + 1`. -/
private lemma bulkQueue_tail_shift (C : ℕ) (q : ℕ → ℝ) {z : ℂ}
    (hq_summ : Summable fun k : ℕ ↦ (q k : ℂ) * z ^ k) (u : ℕ) (hu : u ≤ C) :
    (∑' j : ℕ, (q (j + 1 + u) : ℂ) * z ^ (C + (j + 1))) =
      z ^ (C - u) * ((∑' k : ℕ, (q k : ℂ) * z ^ k) -
        ∑ i ∈ Finset.range (u + 1), (q i : ℂ) * z ^ i) := by
  have h1 : (fun j : ℕ ↦ (q (j + 1 + u) : ℂ) * z ^ (C + (j + 1))) =
      fun j ↦ z ^ (C - u) * ((q (j + 1 + u) : ℂ) * z ^ (j + 1 + u)) := by
    ext j; rw [show C + (j + 1) = (C - u) + (j + 1 + u) by omega, pow_add]; ring
  rw [h1, tsum_mul_left]; congr 1
  rw [← eq_sub_of_add_eq' (hq_summ.sum_add_tsum_nat_add (u + 1))]
  exact tsum_congr fun j ↦ by rw [show j + 1 + u = j + (u + 1) by omega]

/-- Cleared rational identity relating `Q(z)` and `Y(z)` for stationary bulk-service weights. -/
theorem bulkQueue_cleared_identity (C : ℕ) (s q r : ℕ → ℝ) (Y : ℂ → ℂ)
    (hr0 : r 0 = ∑ u ∈ Finset.range (C + 1), s u * ∑ i ∈ Finset.range (u + 1), q i)
    (hr_succ : ∀ j : ℕ, 1 ≤ j → r j = ∑ u ∈ Finset.range (C + 1), s u * q (j + u))
    (hq_sum : Summable fun k : ℕ ↦ |q k|)
    {z : ℂ} (hz : z ∈ closedBall 0 1)
    (hQRY : (∑' k : ℕ, (q k : ℂ) * z ^ k) = (∑' j : ℕ, (r j : ℂ) * z ^ j) * Y z) :
    (∑' k : ℕ, (q k : ℂ) * z ^ k) * bulkQueueClearedDen C s Y z =
      bulkQueueNum C s q z * Y z := by
  set Qz := ∑' k : ℕ, (q k : ℂ) * z ^ k
  set Rz := ∑' j : ℕ, (r j : ℂ) * z ^ j
  have hznorm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hq_summ : Summable fun k : ℕ ↦ (q k : ℂ) * z ^ k :=
    .of_norm_bounded hq_sum fun k ↦ by
      rw [norm_mul, Complex.norm_real, norm_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hznorm)
  have hinj (u : ℕ) : Function.Injective (fun j : ℕ ↦ j + 1 + u) := fun _ _ h ↦ by
    dsimp at h; omega
  have hsum_u (u m : ℕ) :
      Summable fun j : ℕ ↦ (s u : ℂ) * ((q (j + 1 + u) : ℂ) * z ^ (m + (j + 1))) :=
    .of_norm_bounded (g := fun j : ℕ ↦ |s u| * |q (j + 1 + u)|)
      ((hq_sum.comp_injective (hinj u)).mul_left _) fun j ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hznorm))
          (abs_nonneg _)
  have hr_summ_j : Summable fun j : ℕ ↦ (r (j + 1) : ℂ) * z ^ (j + 1) := by
    have hcon : (fun j : ℕ ↦ (r (j + 1) : ℂ) * z ^ (j + 1)) =
        fun j ↦ ∑ u ∈ Finset.range (C + 1),
          (s u : ℂ) * ((q (j + 1 + u) : ℂ) * z ^ (0 + (j + 1))) := by
      ext j; rw [hr_succ (j + 1) (Nat.succ_pos j)]; push_cast; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ ↦ by simp [mul_assoc]
    rw [hcon]; exact summable_sum fun u _ ↦ hsum_u u 0
  have hR_split : Rz = (r 0 : ℂ) + ∑' j : ℕ, (r (j + 1) : ℂ) * z ^ (j + 1) := by
    have hR_all : Summable fun j : ℕ ↦ (r j : ℂ) * z ^ j :=
      (summable_nat_add_iff (f := fun j : ℕ ↦ (r j : ℂ) * z ^ j) 1).mp hr_summ_j
    have h1 := hR_all.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one, pow_zero, mul_one] at h1
    exact h1.symm
  have hR_tail : ∑' j : ℕ, (r (j + 1) : ℂ) * z ^ (j + 1) * z ^ C =
      ∑ u ∈ Finset.range (C + 1), (s u : ℂ) *
        ∑' j : ℕ, (q (j + 1 + u) : ℂ) * z ^ (C + (j + 1)) := by
    have hterm : (fun j : ℕ ↦ (r (j + 1) : ℂ) * z ^ (j + 1) * z ^ C) =
        fun j ↦ ∑ u ∈ Finset.range (C + 1), (s u : ℂ) *
          ((q (j + 1 + u) : ℂ) * z ^ (C + (j + 1))) := by
      ext j; rw [hr_succ (j + 1) (Nat.succ_pos j)]; push_cast; rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [pow_add]; ring
    rw [hterm, Summable.tsum_finsetSum fun u _ ↦ hsum_u u C]
    exact Finset.sum_congr rfl fun u _ ↦ tsum_mul_left
  have hR_mul : Rz * z ^ C = Qz * bulkQueueRevPoly C s z + bulkQueueNum C s q z := by
    have hstep : Rz * z ^ C =
        ∑ u ∈ Finset.range (C + 1), (s u : ℂ) *
          (Qz * z ^ (C - u) +
            ∑ i ∈ Finset.range (u + 1), (q i : ℂ) * (z ^ C - z ^ (C - u + i))) := by
      rw [hR_split, add_mul, ← tsum_mul_right, hr0, hR_tail]
      push_cast; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [bulkQueue_tail_shift C q hq_summ u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)),
        mul_assoc, ← mul_add]
      congr 1
      have hpow : ∀ i ∈ Finset.range (u + 1),
          (q i : ℂ) * (z ^ C - z ^ (C - u + i)) =
            (q i : ℂ) * z ^ C - z ^ (C - u) * ((q i : ℂ) * z ^ i) := fun i _ ↦ by
        rw [pow_add]; ring
      rw [Finset.sum_congr rfl hpow, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_mul]
      ring
    rw [hstep]
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [bulkQueueRevPoly_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [bulkQueueClearedDen_def]
  calc Qz * (z ^ C - Y z * bulkQueueRevPoly C s z)
      = (Rz * z ^ C) * Y z - Qz * bulkQueueRevPoly C s z * Y z := by rw [hQRY]; ring
    _ = bulkQueueNum C s q z * Y z := by rw [hR_mul]; ring

/-- Rational form `Q(z) = bulkQueueNum C s q z / bulkQueueDen C s Y z` away from zeros. -/
theorem bulkQueue_rational_identity (C : ℕ) (s q r : ℕ → ℝ) (Y : ℂ → ℂ)
    (hr0 : r 0 = ∑ u ∈ Finset.range (C + 1), s u * ∑ i ∈ Finset.range (u + 1), q i)
    (hr_succ : ∀ j : ℕ, 1 ≤ j → r j = ∑ u ∈ Finset.range (C + 1), s u * q (j + u))
    (hq_sum : Summable fun k : ℕ ↦ |q k|)
    {z : ℂ} (hz : z ∈ closedBall 0 1)
    (hQRY : (∑' k : ℕ, (q k : ℂ) * z ^ k) = (∑' j : ℕ, (r j : ℂ) * z ^ j) * Y z)
    (hY0 : Y z ≠ 0) (hden0 : bulkQueueClearedDen C s Y z ≠ 0) :
    (∑' k : ℕ, (q k : ℂ) * z ^ k) = bulkQueueNum C s q z / bulkQueueDen C s Y z := by
  have hcl := bulkQueue_cleared_identity C s q r Y hr0 hr_succ hq_sum hz hQRY
  rw [bulkQueueDen_def, show z ^ C / Y z - bulkQueueRevPoly C s z =
      bulkQueueClearedDen C s Y z / Y z by
    rw [bulkQueueClearedDen_def, sub_div, mul_div_cancel_left₀ _ hY0],
    eq_div_iff (div_ne_zero hden0 hY0), div_eq_mul_inv, ← mul_assoc, hcl, mul_assoc,
    mul_inv_cancel₀ hY0, mul_one]

/-- Measure-level stationary bulk-service queue identity on `closedBall 0 1` when `π = ρ ∗ y` and
`ρ` is the law of `(Q - S)^+`. -/
theorem bulkQueue_cleared_identity_of_measure (C : ℕ) (π ρ σ y : Measure ℕ)
    [IsFiniteMeasure π] [IsFiniteMeasure ρ] [IsProbabilityMeasure σ] [IsFiniteMeasure y]
    (hσ : σ {u | C < u} = 0) (hρ : ρ = (π.prod σ).map fun p ↦ p.1 - p.2)
    (hπ : π = ρ ∗ y) {z : ℂ} (hz : z ∈ closedBall 0 1) :
    complexPgf π z * bulkQueueClearedDen C (fun u ↦ σ.real {u}) (complexPgf y) z =
      bulkQueueNum C (fun u ↦ σ.real {u}) (fun i ↦ π.real {i}) z * complexPgf y z := by
  have hmeas : Measurable (fun p : ℕ × ℕ ↦ p.1 - p.2) := .of_discrete
  have hsupp : ∀ u, C < u → σ.real {u} = 0 := fun u hu ↦ by
    have hle : σ {u} ≤ σ {u | C < u} := measure_mono fun x hx ↦ by
      simp only [Set.mem_singleton_iff] at hx; subst hx; exact hu
    have h0 : σ {u} = 0 := le_antisymm (hle.trans hσ.le) bot_le
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  have hr0 : ρ.real {0} = ∑ u ∈ Finset.range (C + 1),
      σ.real {u} * ∑ i ∈ Finset.range (u + 1), π.real {i} := by
    rw [hρ, measureReal_def, Measure.map_apply hmeas (measurableSet_singleton 0)]
    have hpre : (fun p : ℕ × ℕ ↦ p.1 - p.2) ⁻¹' {0} =
        ⋃ u : ℕ, ((Finset.range (u + 1) : Finset ℕ) : Set ℕ) ×ˢ {u} := by
      ext ⟨i, u⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_prod,
        Finset.mem_coe, Finset.mem_range]; constructor
      · intro h; exact ⟨u, by omega, rfl⟩
      · rintro ⟨_, hi, rfl⟩; omega
    rw [hpre, measure_iUnion (fun u₁ u₂ hu ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦
        hu (h1.2.symm.trans h2.2)) fun _ ↦ .prod .of_discrete .of_discrete,
      ENNReal.tsum_toReal_eq (fun u ↦ measure_ne_top _ _)]
    have hterm (u : ℕ) : ((π.prod σ) (((Finset.range (u + 1) : Finset ℕ) : Set ℕ) ×ˢ {u})).toReal =
        σ.real {u} * ∑ i ∈ Finset.range (u + 1), π.real {i} := by
      rw [Measure.prod_prod, ENNReal.toReal_mul, mul_comm, ← measureReal_def, ← measureReal_def,
        sum_measureReal_singleton]
    simp_rw [hterm]
    exact tsum_eq_sum fun u hu ↦ by rw [hsupp u (by simpa [Finset.mem_range] using hu), zero_mul]
  have hr_succ (j : ℕ) (_ : 1 ≤ j) :
      ρ.real {j} = ∑ u ∈ Finset.range (C + 1), σ.real {u} * π.real {j + u} := by
    rw [hρ, measureReal_def, Measure.map_apply hmeas (measurableSet_singleton j)]
    have hpre : (fun p : ℕ × ℕ ↦ p.1 - p.2) ⁻¹' {j} = ⋃ u : ℕ, ({j + u} : Set ℕ) ×ˢ {u} := by
      ext ⟨i, u⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_prod]
      constructor
      · intro h; exact ⟨u, by omega, rfl⟩
      · rintro ⟨_, rfl, rfl⟩; omega
    rw [hpre, measure_iUnion (fun u₁ u₂ hu ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦
        hu (h1.2.symm.trans h2.2)) fun _ ↦ .prod .of_discrete .of_discrete,
      ENNReal.tsum_toReal_eq (fun u ↦ measure_ne_top _ _)]
    have hterm (u : ℕ) : ((π.prod σ) (({j + u} : Set ℕ) ×ˢ {u})).toReal =
        σ.real {u} * π.real {j + u} := by
      rw [Measure.prod_prod, ENNReal.toReal_mul, mul_comm, ← measureReal_def, ← measureReal_def]
    simp_rw [hterm]
    exact tsum_eq_sum fun u hu ↦ by rw [hsupp u (by simpa [Finset.mem_range] using hu), zero_mul]
  rw [complexPgf_def π]
  have hQRY : (∑' k : ℕ, (π.real {k} : ℂ) * z ^ k) =
      (∑' j : ℕ, (ρ.real {j} : ℂ) * z ^ j) * complexPgf y z := by
    rw [← complexPgf_def π, ← complexPgf_def ρ, hπ]
    exact complexPgf_conv ρ y hz
  exact bulkQueue_cleared_identity C (fun u ↦ σ.real {u}) (fun i ↦ π.real {i})
    (fun j ↦ ρ.real {j}) (complexPgf y) hr0 hr_succ
    (by simpa [abs_of_nonneg measureReal_nonneg] using (hasSum_measureReal_singleton π).summable)
    hz hQRY

end RationalTransform

/-! ### 3. Rouché Root Counting and Localization inside the Unit Disc -/

section RoucheRoots

/-- `bulkQueueRevPoly` is analytic on any set `U`. -/
lemma analyticOnNhd_bulkQueueRevPoly (C : ℕ) (s : ℕ → ℝ) (U : Set ℂ) :
    AnalyticOnNhd ℂ (bulkQueueRevPoly C s) U := by
  have hfn : bulkQueueRevPoly C s = fun z ↦ ∑ u ∈ Finset.range (C + 1), (s u : ℂ) * z ^ (C - u) :=
    funext (bulkQueueRevPoly_def C s)
  rw [hfn]
  exact Finset.analyticOnNhd_fun_sum _ fun u _ ↦ analyticOnNhd_const.mul (analyticOnNhd_id.pow _)

/-- `bulkQueueClearedDen` is analytic wherever `Y` is analytic. -/
lemma analyticOnNhd_bulkQueueClearedDen (C : ℕ) (s : ℕ → ℝ) {Y : ℂ → ℂ} {U : Set ℂ}
    (hY : AnalyticOnNhd ℂ Y U) : AnalyticOnNhd ℂ (bulkQueueClearedDen C s Y) U := by
  have hfn : bulkQueueClearedDen C s Y = fun z ↦ z ^ C - Y z * bulkQueueRevPoly C s z :=
    funext (bulkQueueClearedDen_def C s Y)
  rw [hfn]
  exact (analyticOnNhd_id.pow C).sub (hY.mul (analyticOnNhd_bulkQueueRevPoly C s U))

/-- Derivative of `bulkQueueRevPoly C s` at any point `w`. -/
lemma hasDerivAt_bulkQueueRevPoly (C : ℕ) (s : ℕ → ℝ) (w : ℂ) :
    HasDerivAt (bulkQueueRevPoly C s)
      (∑ u ∈ Finset.range (C + 1), (s u : ℂ) * (((C - u : ℕ) : ℂ) * w ^ (C - u - 1))) w := by
  have hfn : bulkQueueRevPoly C s = fun z ↦ ∑ u ∈ Finset.range (C + 1), (s u : ℂ) * z ^ (C - u) :=
    funext (bulkQueueRevPoly_def C s)
  rw [hfn]
  exact HasDerivAt.fun_sum fun u _ ↦ (hasDerivAt_pow (C - u) w).const_mul (s u : ℂ)

/-- Derivative of `bulkQueueClearedDen C s (complexPgf y)` at `1` equals `E[S] - E[Y]`. -/
lemma hasDerivAt_bulkQueueClearedDen_one (C : ℕ) (s : ℕ → ℝ)
    (hs : ∑ u ∈ Finset.range (C + 1), s u = 1) (y : Measure ℕ) [IsProbabilityMeasure y]
    {R₀ : ℝ} (hR₀ : 1 < R₀) (hsum : Summable fun k : ℕ ↦ y.real {k} * R₀ ^ k) :
    HasDerivAt (bulkQueueClearedDen C s (complexPgf y))
      (((∑ u ∈ Finset.range (C + 1), s u * (u : ℝ)) - ∫ k : ℕ, (k : ℝ) ∂y : ℝ) : ℂ) 1 := by
  have hY_an : AnalyticAt ℂ (complexPgf y) 1 :=
    analyticOnNhd_complexPgf_of_summable (zero_lt_one.trans hR₀) hsum 1 (by simp [hR₀])
  have hY' : HasDerivAt (complexPgf y) ((∫ k : ℕ, (k : ℝ) ∂y : ℝ) : ℂ) 1 := by
    rw [← deriv_complexPgf_one_eq y hR₀ hsum]; exact hY_an.differentiableAt.hasDerivAt
  have hP' := hasDerivAt_bulkQueueRevPoly C s 1
  have hfn : bulkQueueClearedDen C s (complexPgf y) =
      fun z ↦ z ^ C - complexPgf y z * bulkQueueRevPoly C s z :=
    funext (bulkQueueClearedDen_def C s (complexPgf y))
  have hsub := (hasDerivAt_pow C (1 : ℂ)).sub (hY'.mul hP')
  have hcast : (∑ u ∈ Finset.range (C + 1),
      (s u : ℂ) * (((C - u : ℕ) : ℂ) * (1 : ℂ) ^ (C - u - 1))) =
      ((C : ℝ) - ∑ u ∈ Finset.range (C + 1), s u * (u : ℝ) : ℂ) := by
    have heq : ∀ u ∈ Finset.range (C + 1),
        (s u : ℂ) * (((C - u : ℕ) : ℂ) * (1 : ℂ) ^ (C - u - 1)) =
          (s u : ℂ) * (C : ℂ) - (s u : ℂ) * (u : ℂ) := fun u hu ↦ by
      rw [one_pow, mul_one, Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))]; ring
    rw [Finset.sum_congr rfl heq, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hhs : ∑ u ∈ Finset.range (C + 1), (s u : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, hs, Complex.ofReal_one]
    rw [hhs, one_mul]; push_cast; rfl
  rw [hfn]
  refine hsub.congr_deriv ?_
  rw [complexPgf_one, bulkQueueRevPoly_one, hs, hcast]
  simp only [one_pow, mul_one, Complex.ofReal_one, one_mul]
  push_cast; ring

/-- Under `E[Y] < E[S]`, `z = 1` is a simple root of `bulkQueueClearedDen C s (complexPgf y)`. -/
theorem bulkQueueClearedDen_analyticOrderNatAt_one (C : ℕ) (s : ℕ → ℝ)
    (hs : ∑ u ∈ Finset.range (C + 1), s u = 1) (y : Measure ℕ) [IsProbabilityMeasure y]
    {R₀ : ℝ} (hR₀ : 1 < R₀) (hsum : Summable fun k : ℕ ↦ y.real {k} * R₀ ^ k)
    (hstab : ∫ k : ℕ, (k : ℝ) ∂y < ∑ u ∈ Finset.range (C + 1), s u * (u : ℝ)) :
    analyticOrderNatAt (bulkQueueClearedDen C s (complexPgf y)) 1 = 1 := by
  have hD_an : AnalyticAt ℂ (bulkQueueClearedDen C s (complexPgf y)) 1 :=
    analyticOnNhd_bulkQueueClearedDen C s
      (analyticOnNhd_complexPgf_of_summable (zero_lt_one.trans hR₀) hsum) 1 (by simp [hR₀])
  have hD' := hasDerivAt_bulkQueueClearedDen_one C s hs y hR₀ hsum
  have hord : analyticOrderAt (bulkQueueClearedDen C s (complexPgf y)) 1 = 1 := by
    have h1 := hD_an.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero.mpr (by
      rw [hD'.deriv]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hstab.ne'))
    simpa [bulkQueueClearedDen_one C s (complexPgf y) hs (complexPgf_one y)] using h1
  simp [analyticOrderNatAt, hord]

/-- Conjugation symmetry of `bulkQueueClearedDen C s (complexPgf y)`. -/
lemma bulkQueueClearedDen_conj (C : ℕ) (s : ℕ → ℝ) (y : Measure ℕ) (z : ℂ) :
    bulkQueueClearedDen C s (complexPgf y) (star z) =
      star (bulkQueueClearedDen C s (complexPgf y) z) := by
  rw [bulkQueueClearedDen_def, bulkQueueClearedDen_def, complexPgf_conj]
  have hrev : bulkQueueRevPoly C s (star z) = star (bulkQueueRevPoly C s z) := by
    rw [bulkQueueRevPoly_def, bulkQueueRevPoly_def, star_sum]
    refine Finset.sum_congr rfl fun u _ ↦ by simp [star_mul']
  rw [hrev]
  simp [star_sub, star_mul', star_pow, mul_comm]

/-- Derivative of `u ↦ star (f (star u))` at `z`. -/
private lemma hasDerivAt_conj_conj {f : ℂ → ℂ} {z d : ℂ} (hf : HasDerivAt f d (star z)) :
    HasDerivAt (fun u ↦ star (f (star u))) (star d) z := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have hstar : Tendsto (fun u : ℂ ↦ star u) (𝓝[≠] z) (𝓝[≠] (star z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun u hu h ↦ hu (star_injective h))
  refine ((Complex.continuous_conj.tendsto d).comp (hf.comp hstar)).congr fun u ↦ ?_
  simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub, starRingEnd_apply, star_star]

/-- Iterated derivatives of a conjugation-symmetric analytic function satisfy
`iteratedDeriv n f (star z) = star (iteratedDeriv n f z)`. -/
private lemma iteratedDeriv_conj_of_conj_symm {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hsym : ∀ w ∈ ball 0 R, f (star w) = star (f w)) :
    ∀ n : ℕ, ∀ z ∈ ball 0 R, iteratedDeriv n f (star z) = star (iteratedDeriv n f z) := by
  intro n
  induction n generalizing f with
  | zero => intro z hz; simpa using hsym z hz
  | succ n ih =>
    intro z hz
    have hderiv_sym : ∀ w ∈ ball 0 R, deriv f (star w) = star (deriv f w) := by
      intro w hw
      have hws : star w ∈ ball 0 R := by simpa [mem_ball_zero_iff] using hw
      have hd := hasDerivAt_conj_conj ((hf (star w) hws).differentiableAt.hasDerivAt)
      have hev : (fun u ↦ star (f (star u))) =ᶠ[𝓝 w] f := by
        filter_upwards [isOpen_ball.mem_nhds hw] with u hu
        rw [hsym u hu, star_star]
      have heq := (hd.congr_of_eventuallyEq hev.symm).deriv
      rw [← star_star (deriv f (star w)), heq]
    simp_rw [iteratedDeriv_succ']
    exact ih hf.deriv hderiv_sym z hz

/-- Conjugation-symmetric analytic functions have equal vanishing order at `z` and `star z`. -/
lemma analyticOrderNatAt_conj_eq {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hsym : ∀ w ∈ ball 0 R, f (star w) = star (f w))
    {z : ℂ} (hz : z ∈ ball 0 R) :
    analyticOrderNatAt f (star z) = analyticOrderNatAt f z := by
  have hzs : star z ∈ ball 0 R := by simpa [mem_ball_zero_iff] using hz
  have hord : analyticOrderAt f (star z) = analyticOrderAt f z := by
    by_cases htop : analyticOrderAt f z = ⊤
    · rw [htop, analyticOrderAt_eq_top]
      have htop' : f =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
      have hstar : Tendsto (fun u : ℂ ↦ star u) (𝓝 (star z)) (𝓝 z) := by
        simpa using Complex.continuous_conj.tendsto (star z)
      filter_upwards [hstar.eventually htop', isOpen_ball.mem_nhds hzs] with u hu hub
      have hsu : f (star u) = 0 := hu
      rw [hsym u hub] at hsu
      simpa using congrArg star hsu
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hn]
      have hnat := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf z hz)).mp hn.symm
      refine (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf (star z) hzs)).mpr
        ⟨fun k hk ↦ ?_, ?_⟩
      · rw [iteratedDeriv_conj_of_conj_symm hf hsym k z hz, hnat.1 k hk, star_zero]
      · rw [iteratedDeriv_conj_of_conj_symm hf hsym n z hz]
        exact fun h ↦ hnat.2 (by simpa using congrArg star h)
  rw [analyticOrderNatAt, analyticOrderNatAt, hord]

/-- Under `E[Y] < E[S]`, `bulkQueueClearedDen` has no roots in `(0, 1)`. -/
theorem bulkQueueClearedDen_ne_zero_of_mem_Ioo (C : ℕ) (s : ℕ → ℝ)
    (hs_nn : ∀ u ∈ Finset.range (C + 1), 0 ≤ s u)
    (hs_sum : ∑ u ∈ Finset.range (C + 1), s u = 1)
    (y : Measure ℕ) [IsProbabilityMeasure y]
    (hy_int : Integrable (fun k : ℕ ↦ (k : ℝ)) y)
    (hstab : ∫ k : ℕ, (k : ℝ) ∂y < ∑ u ∈ Finset.range (C + 1), s u * (u : ℝ))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    bulkQueueClearedDen C s (complexPgf y) (x : ℂ) ≠ 0 := by
  set t := Real.log x
  have ht_neg : t < 0 := Real.log_neg hx.1 hx.2
  have hx_eq : x = Real.exp t := (Real.exp_log hx.1).symm
  have hx_le : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩
  have hy_one := hasSum_measureReal_singleton y
  have hy_k : HasSum (fun k : ℕ ↦ y.real {k} * (k : ℝ)) (∫ k : ℕ, (k : ℝ) ∂y) := by
    have hs := (summable_measureReal_mul_norm_of_integrable hy_int).congr fun k ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
    rw [integral_countable hy_int]
    simpa [smul_eq_mul] using hs.hasSum
  have hy_x : HasSum (fun k : ℕ ↦ y.real {k} * x ^ k) (TauCeti.Probability.pgf id y x) :=
    TauCeti.Probability.hasSum_pgf y hx_le
  have hterm_le (u k : ℕ) :
      y.real {k} * (1 + t * (k : ℝ) - t * (u : ℝ)) ≤ y.real {k} * (x ^ k * (x⁻¹) ^ u) := by
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    have hexp : x ^ k * (x⁻¹) ^ u = Real.exp (t * (k : ℝ) - t * (u : ℝ)) := by
      rw [hx_eq, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    rw [hexp]; linarith [Real.add_one_le_exp (t * (k : ℝ) - t * (u : ℝ))]
  have hu_le (u : ℕ) :
      1 + t * (∫ k : ℕ, (k : ℝ) ∂y) - t * (u : ℝ) ≤
        TauCeti.Probability.pgf id y x * (x⁻¹) ^ u := by
    have hL : HasSum (fun k : ℕ ↦ y.real {k} * (1 + t * (k : ℝ) - t * (u : ℝ)))
        (1 + t * (∫ k : ℕ, (k : ℝ) ∂y) - t * (u : ℝ)) := by
      have h1 : HasSum (fun k : ℕ ↦ y.real {k} * (1 - t * (u : ℝ))) (1 - t * (u : ℝ)) := by
        simpa [measureReal_def, measure_univ] using hy_one.mul_right (1 - t * (u : ℝ))
      have h2 : HasSum (fun k : ℕ ↦ y.real {k} * (t * (k : ℝ)))
          (t * (∫ k : ℕ, (k : ℝ) ∂y)) := by simpa [mul_left_comm] using hy_k.mul_left t
      convert h1.add h2 using 1 <;> [ext k; skip] <;> ring
    exact hasSum_le (hterm_le u) hL (by simpa [mul_assoc] using hy_x.mul_right ((x⁻¹) ^ u))
  have hsum_gt : 1 < TauCeti.Probability.pgf id y x *
      ∑ u ∈ Finset.range (C + 1), s u * (x⁻¹) ^ u := by
    have h1 : 1 < 1 + (-t) * ((∑ u ∈ Finset.range (C + 1), s u * (u : ℝ)) -
        ∫ k : ℕ, (k : ℝ) ∂y) := by linarith [mul_pos (neg_pos.mpr ht_neg) (sub_pos.mpr hstab)]
    refine h1.trans_le ?_
    have hlin : 1 + (-t) * ((∑ u ∈ Finset.range (C + 1), s u * (u : ℝ)) -
        ∫ k : ℕ, (k : ℝ) ∂y) =
        ∑ u ∈ Finset.range (C + 1), s u * (1 + t * (∫ k : ℕ, (k : ℝ) ∂y) - t * (u : ℝ)) := by
      have hsplit : ∀ u ∈ Finset.range (C + 1),
          s u * (1 + t * (∫ k : ℕ, (k : ℝ) ∂y) - t * (u : ℝ)) =
            s u * (1 + t * (∫ k : ℕ, (k : ℝ) ∂y)) - t * (s u * (u : ℝ)) := fun u _ ↦ by ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, hs_sum]; ring
    rw [hlin, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have hle := mul_le_mul_of_nonneg_left (hu_le u) (hs_nn u hu)
    linarith [show s u * (TauCeti.Probability.pgf id y x * (x⁻¹) ^ u) =
      TauCeti.Probability.pgf id y x * (s u * (x⁻¹) ^ u) by ring]
  have hprod_gt : x ^ C < TauCeti.Probability.pgf id y x *
      ∑ u ∈ Finset.range (C + 1), s u * x ^ (C - u) := by
    have hmul := mul_lt_mul_of_pos_right hsum_gt (pow_pos hx.1 C)
    rw [one_mul, mul_assoc, Finset.sum_mul] at hmul
    refine hmul.trans_eq <| congrArg (TauCeti.Probability.pgf id y x * ·) <|
      Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_leC : u ≤ C := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [mul_assoc, inv_pow]
    congr 1
    field_simp [hx.1.ne']
    rw [← pow_add, Nat.add_sub_of_le hu_leC]
  intro hzero
  have hre := congrArg Complex.re hzero
  rw [bulkQueueClearedDen_def, complexPgf_ofReal y hx_le, bulkQueueRevPoly_def] at hre
  have hrev_real : (∑ u ∈ Finset.range (C + 1), (s u : ℂ) * (x : ℂ) ^ (C - u)) =
      ((∑ u ∈ Finset.range (C + 1), s u * x ^ (C - u) : ℝ) : ℂ) := by push_cast; rfl
  rw [hrev_real] at hre
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.ofReal_re, Complex.zero_re] at hre
  linarith

/-- If `0 < y.real {0}` and `0 < y.real {1}`, then `‖complexPgf y z‖ < 1` on `sphere 0 1 \ {1}`. -/
lemma norm_complexPgf_lt_one_of_mem_sphere_one (y : Measure ℕ) [IsProbabilityMeasure y]
    (hy0 : 0 < y.real {0}) (hy1 : 0 < y.real {1})
    {z : ℂ} (hz : z ∈ sphere 0 1) (hz1 : z ≠ 1) : ‖complexPgf y z‖ < 1 := by
  have hnorm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hzs : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [hnorm, one_pow, Complex.normSq_apply] at this; linarith
  have hzre : z.re < 1 := by
    refine lt_of_le_of_ne (by nlinarith) fun hre ↦ hz1 ?_
    apply Complex.ext
    · simpa using hre
    · simp only [Complex.one_im]; nlinarith
  have hpair : ‖(y.real {0} : ℂ) + (y.real {1} : ℂ) * z‖ < y.real {0} + y.real {1} := by
    have hsq : ‖(y.real {0} : ℂ) + (y.real {1} : ℂ) * z‖ ^ 2 < (y.real {0} + y.real {1}) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.add_im, Complex.mul_im, zero_add]
      have hdiff : (y.real {0} + y.real {1}) ^ 2 -
          ((y.real {0} + y.real {1} * z.re) * (y.real {0} + y.real {1} * z.re) +
            (y.real {1} * z.im) * (y.real {1} * z.im)) =
          2 * (y.real {0} * y.real {1}) * (1 - z.re) +
            y.real {1} ^ 2 * (1 - (z.re ^ 2 + z.im ^ 2)) := by ring
      have hpos : 0 < 2 * (y.real {0} * y.real {1}) * (1 - z.re) :=
        mul_pos (mul_pos two_pos (mul_pos hy0 hy1)) (sub_pos.mpr hzre)
      rw [hzs, sub_self, mul_zero, add_zero] at hdiff
      linarith
    nlinarith [norm_nonneg ((y.real {0} : ℂ) + (y.real {1} : ℂ) * z)]
  have hs := summable_complexPgf_of_norm_le y
    (by simpa using (hasSum_measureReal_singleton y).summable) hnorm.le
  have hsplit : complexPgf y z =
      ((y.real {0} : ℂ) + (y.real {1} : ℂ) * z) +
        ∑' k : ℕ, (y.real {k + 2} : ℂ) * z ^ (k + 2) := by
    rw [complexPgf_def, ← hs.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  have htail_le : ‖∑' k : ℕ, (y.real {k + 2} : ℂ) * z ^ (k + 2)‖ ≤ ∑' k : ℕ, y.real {k + 2} := by
    have ht_s : Summable fun k : ℕ ↦ (y.real {k + 2} : ℂ) * z ^ (k + 2) :=
      hs.comp_injective (add_left_injective 2)
    have hr_s : Summable fun k : ℕ ↦ y.real {k + 2} :=
      (hasSum_measureReal_singleton y).summable.comp_injective (add_left_injective 2)
    refine (norm_tsum_le_tsum_norm ht_s.norm).trans
      (Summable.tsum_le_tsum (fun k ↦ ?_) ht_s.norm hr_s)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow, hnorm,
      one_pow, mul_one]
  have htot : y.real {0} + y.real {1} + ∑' k : ℕ, y.real {k + 2} = 1 := by
    have h2 := (hasSum_measureReal_singleton y).summable.sum_add_tsum_nat_add 2
    rw [(hasSum_measureReal_singleton y).tsum_eq, measureReal_def, measure_univ,
      ENNReal.toReal_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add] at h2
    exact h2
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- If `0 < y.real {0}` and `0 < y.real {1}`, then `z = 1` is the only root of
`bulkQueueClearedDen` on `sphere 0 1`. -/
theorem bulkQueueClearedDen_ne_zero_of_mem_sphere_one (C : ℕ) (s : ℕ → ℝ)
    (hs_nn : ∀ u ∈ Finset.range (C + 1), 0 ≤ s u)
    (hs_sum : ∑ u ∈ Finset.range (C + 1), s u = 1)
    (y : Measure ℕ) [IsProbabilityMeasure y]
    (hy0 : 0 < y.real {0}) (hy1 : 0 < y.real {1})
    {z : ℂ} (hz : z ∈ sphere 0 1) (hz1 : z ≠ 1) :
    bulkQueueClearedDen C s (complexPgf y) z ≠ 0 := by
  have hnorm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hrev : ‖bulkQueueRevPoly C s z‖ ≤ 1 := by
    rw [bulkQueueRevPoly_def]
    refine (norm_sum_le _ _).trans_eq ?_
    rw [← hs_sum]
    exact Finset.sum_congr rfl fun u hu ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_nn u hu), norm_pow, hnorm,
        one_pow, mul_one]
  have hlt : ‖complexPgf y z * bulkQueueRevPoly C s z‖ < ‖z ^ C‖ := by
    rw [norm_mul, norm_pow, hnorm, one_pow]
    calc ‖complexPgf y z‖ * ‖bulkQueueRevPoly C s z‖
        ≤ ‖complexPgf y z‖ * 1 := mul_le_mul_of_nonneg_left hrev (norm_nonneg _)
      _ < 1 := by simpa using norm_complexPgf_lt_one_of_mem_sphere_one y hy0 hy1 hz hz1
  intro h0
  rw [bulkQueueClearedDen_def, sub_eq_zero] at h0
  exact hlt.ne (congrArg norm h0).symm

/-- If `1 ≤ C`, `0 < s C`, and `0 < y.real {0}`, then `z = 0` is not a root of
`bulkQueueClearedDen`. -/
lemma bulkQueueClearedDen_zero_ne_zero {C : ℕ} (hC : 1 ≤ C) (s : ℕ → ℝ) (hsC : 0 < s C)
    (y : Measure ℕ) (hy0 : 0 < y.real {0}) :
    bulkQueueClearedDen C s (complexPgf y) 0 ≠ 0 := by
  rw [bulkQueueClearedDen_def, zero_pow (Nat.pos_iff_ne_zero.mp hC), zero_sub, complexPgf_zero,
    bulkQueueRevPoly_zero]
  exact neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hy0.ne')
    (Complex.ofReal_ne_zero.mpr hsC.ne'))

/-- Every root of `bulkQueueClearedDen` on the unit circle `sphere 0 1` is simple under
`E[Y] < E[S]`. -/
theorem bulkQueueClearedDen_analyticOrderNatAt_sphere_one (C : ℕ) (s : ℕ → ℝ)
    (hs_nn : ∀ u ∈ Finset.range (C + 1), 0 ≤ s u)
    (hs_sum : ∑ u ∈ Finset.range (C + 1), s u = 1)
    (y : Measure ℕ) [IsProbabilityMeasure y]
    {R₀ : ℝ} (hR₀ : 1 < R₀) (hsum : Summable fun k : ℕ ↦ y.real {k} * R₀ ^ k)
    (hstab : ∫ k : ℕ, (k : ℝ) ∂y < ∑ u ∈ Finset.range (C + 1), s u * (u : ℝ))
    {w : ℂ} (hw : w ∈ sphere 0 1) (hDw : bulkQueueClearedDen C s (complexPgf y) w = 0) :
    analyticOrderNatAt (bulkQueueClearedDen C s (complexPgf y)) w = 1 := by
  have hwnorm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hY_le : ‖complexPgf y w‖ ≤ 1 := norm_complexPgf_le_one y (sphere_subset_closedBall hw)
  have hP_le : ‖bulkQueueRevPoly C s w‖ ≤ 1 := by
    rw [bulkQueueRevPoly_def]
    refine (norm_sum_le _ _).trans_eq ?_
    rw [← hs_sum]
    exact Finset.sum_congr rfl fun u hu ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_nn u hu), norm_pow, hwnorm,
        one_pow, mul_one]
  have hYP : complexPgf y w * bulkQueueRevPoly C s w = w ^ C := by
    rw [bulkQueueClearedDen_def, sub_eq_zero] at hDw; exact hDw.symm
  have hprod1 : ‖complexPgf y w‖ * ‖bulkQueueRevPoly C s w‖ = 1 := by
    rw [← norm_mul, hYP, norm_pow, hwnorm, one_pow]
  have hYn1 : ‖complexPgf y w‖ = 1 := by
    nlinarith [norm_nonneg (complexPgf y w), norm_nonneg (bulkQueueRevPoly C s w)]
  have hPn1 : ‖bulkQueueRevPoly C s w‖ = 1 := by
    nlinarith [norm_nonneg (complexPgf y w), norm_nonneg (bulkQueueRevPoly C s w)]
  have unit_eq_of_re_one {a : ℂ} (ha : ‖a‖ = 1) (hre : a.re = 1) : a = 1 := by
    have hsq : a.re ^ 2 + a.im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq a; rw [ha, one_pow, Complex.normSq_apply] at this; linarith
    apply Complex.ext
    · simpa using hre
    · simp only [Complex.one_im]; nlinarith
  have hYk (k : ℕ) (hk : y.real {k} ≠ 0) : w ^ k = complexPgf y w := by
    set u₀ := star (complexPgf y w)
    have hu₀ : ‖u₀‖ = 1 := by simp [u₀, hYn1]
    have hmul1 : u₀ * complexPgf y w = 1 := by simp [u₀, Complex.conj_mul', hYn1]
    have hsum_w := summable_complexPgf_of_norm_le y
      (by simpa using (hasSum_measureReal_singleton y).summable) hwnorm.le
    have hre_sum : ∑' j : ℕ, y.real {j} * (1 - (u₀ * w ^ j).re) = 0 := by
      have h1 := hasSum_measureReal_singleton y
      have h2 : HasSum (fun j : ℕ ↦ y.real {j} * (u₀ * w ^ j).re) 1 := by
        have hc := Complex.reCLM.hasSum ((hsum_w.hasSum).mul_left u₀)
        rw [← complexPgf_def, hmul1] at hc
        refine hc.congr_fun fun j ↦ ?_
        rw [show u₀ * ((y.real {j} : ℂ) * w ^ j) = (y.real {j} : ℂ) * (u₀ * w ^ j) by ring]
        simp
      have hsub := h1.sub h2
      rw [measureReal_def, measure_univ, ENNReal.toReal_one, sub_self] at hsub
      exact (hsub.congr_fun fun j ↦ by ring).tsum_eq
    have hnn (j : ℕ) : 0 ≤ y.real {j} * (1 - (u₀ * w ^ j).re) :=
      mul_nonneg measureReal_nonneg (sub_nonneg.mpr <| (Complex.re_le_norm _).trans_eq <| by
        rw [norm_mul, hu₀, norm_pow, hwnorm, one_pow, mul_one])
    have hs_nn_j : Summable fun j : ℕ ↦ y.real {j} * (1 - (u₀ * w ^ j).re) := by
      refine ((hasSum_measureReal_singleton y).summable.mul_left 2).of_nonneg_of_le hnn fun j ↦ ?_
      have hle : 1 - (u₀ * w ^ j).re ≤ 2 := by
        have := Complex.abs_re_le_norm (u₀ * w ^ j)
        rw [norm_mul, hu₀, norm_pow, hwnorm, one_pow, mul_one] at this
        linarith [neg_abs_le (u₀ * w ^ j).re]
      nlinarith [measureReal_nonneg (μ := y) (s := {j})]
    have hzero : y.real {k} * (1 - (u₀ * w ^ k).re) = 0 := by
      by_contra hne
      have hpos : 0 < y.real {k} * (1 - (u₀ * w ^ k).re) := lt_of_le_of_ne (hnn k) (Ne.symm hne)
      have hle : y.real {k} * (1 - (u₀ * w ^ k).re) ≤
          ∑' j : ℕ, y.real {j} * (1 - (u₀ * w ^ j).re) := hs_nn_j.le_tsum k fun j _ ↦ hnn j
      linarith
    have hre1 : (u₀ * w ^ k).re = 1 := by
      rcases mul_eq_zero.mp hzero with h | h
      · exact absurd h hk
      · linarith
    have huw : u₀ * w ^ k = 1 :=
      unit_eq_of_re_one (by rw [norm_mul, hu₀, norm_pow, hwnorm, one_pow, mul_one]) hre1
    calc w ^ k = complexPgf y w * (u₀ * w ^ k) := by
          rw [← mul_assoc, mul_comm (complexPgf y w) u₀, hmul1, one_mul]
      _ = complexPgf y w := by rw [huw, mul_one]
  have hPu (u : ℕ) (hu : u ∈ Finset.range (C + 1)) (hsu : s u ≠ 0) :
      w ^ (C - u) = bulkQueueRevPoly C s w := by
    set v₀ := star (bulkQueueRevPoly C s w)
    have hv₀ : ‖v₀‖ = 1 := by simp [v₀, hPn1]
    have hmul1 : v₀ * bulkQueueRevPoly C s w = 1 := by simp [v₀, Complex.conj_mul', hPn1]
    have hsum0 : ∑ j ∈ Finset.range (C + 1), s j * (1 - (v₀ * w ^ (C - j)).re) = 0 := by
      have hre1 : (v₀ * bulkQueueRevPoly C s w).re = 1 := by rw [hmul1]; simp
      rw [bulkQueueRevPoly_def, Finset.mul_sum, Complex.re_sum] at hre1
      have hsplit : ∀ j ∈ Finset.range (C + 1),
          s j * (1 - (v₀ * w ^ (C - j)).re) = s j - (v₀ * ((s j : ℂ) * w ^ (C - j))).re := by
        intro j _; rw [show v₀ * ((s j : ℂ) * w ^ (C - j)) = (s j : ℂ) * (v₀ * w ^ (C - j)) by ring,
          Complex.re_ofReal_mul]; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, hs_sum, hre1, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
      mul_nonneg (hs_nn j hj) (sub_nonneg.mpr <| (Complex.re_le_norm _).trans_eq <| by
        rw [norm_mul, hv₀, norm_pow, hwnorm, one_pow, mul_one])).mp hsum0 u hu
    have hre1 : (v₀ * w ^ (C - u)).re = 1 := by
      rcases mul_eq_zero.mp hzero with h | h
      · exact absurd h hsu
      · linarith
    have hvw : v₀ * w ^ (C - u) = 1 :=
      unit_eq_of_re_one (by rw [norm_mul, hv₀, norm_pow, hwnorm, one_pow, mul_one]) hre1
    calc w ^ (C - u) = bulkQueueRevPoly C s w * (v₀ * w ^ (C - u)) := by
          rw [← mul_assoc, mul_comm (bulkQueueRevPoly C s w) v₀, hmul1, one_mul]
      _ = bulkQueueRevPoly C s w := by rw [hvw, mul_one]
  have hp := hasFPowerSeriesOnBall_complexPgf_of_summable (μ := y) (zero_lt_one.trans hR₀) hsum
  have hw_eb : ‖w‖ₑ < ENNReal.ofReal R₀ := by
    rw [← ofReal_norm, hwnorm, ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hR₀)]
    exact hR₀
  have hY'_w : w * deriv (complexPgf y) w = ((∫ k : ℕ, (k : ℝ) ∂y : ℝ) : ℂ) * complexPgf y w := by
    rw [← iteratedDeriv_one, hp.iteratedDeriv_eq_tsum_descFactorial_mul_pow hw_eb 1,
      ← tsum_mul_left]
    have hcon : (fun k : ℕ ↦ w * ((k.descFactorial 1 : ℂ) * (y.real {k} : ℂ) * w ^ (k - 1))) =
        fun k : ℕ ↦ ((k : ℝ) * y.real {k} : ℂ) * complexPgf y w := by
      ext k
      rcases k with _ | k
      · simp
      · by_cases hk : y.real {k + 1} = 0
        · simp [hk]
        · rw [Nat.descFactorial_one, Nat.add_sub_cancel]
          have hpow : w * (((k + 1 : ℕ) : ℂ) * (y.real {k + 1} : ℂ) * w ^ k) =
              (((k + 1 : ℕ) : ℂ) * (y.real {k + 1} : ℂ)) * w ^ (k + 1) := by rw [pow_succ]; ring
          rw [hpow, hYk (k + 1) hk]
          push_cast; ring
    rw [hcon, tsum_mul_right]
    congr 1
    have hint1 : Integrable (fun k : ℕ ↦ (k : ℝ)) y := by
      simpa using integrable_pow_of_summable_mul_pow y hR₀ hsum 1
    rw [integral_countable hint1]
    have hts : HasSum (fun k : ℕ ↦ (k : ℝ) * y.real {k})
        (∑' k : ℕ, y.real {k} • (k : ℝ)) := by
      have hs1 : Summable fun k : ℕ ↦ y.real {k} * (k : ℝ) :=
        (summable_measureReal_mul_norm_of_integrable hint1).congr fun k ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
      simpa [smul_eq_mul] using hs1.hasSum.congr_fun fun k ↦ mul_comm _ _
    have htsC : HasSum (fun k : ℕ ↦ ((k : ℝ) * y.real {k} : ℂ))
        ((∑' k : ℕ, y.real {k} • (k : ℝ) : ℝ) : ℂ) := by
      simpa using Complex.ofRealCLM.hasSum hts
    exact htsC.tsum_eq
  have hP'_w : w * deriv (bulkQueueRevPoly C s) w =
      (((C : ℝ) - ∑ u ∈ Finset.range (C + 1), s u * (u : ℝ) : ℝ) : ℂ) *
        bulkQueueRevPoly C s w := by
    rw [(hasDerivAt_bulkQueueRevPoly C s w).deriv, Finset.mul_sum]
    have hterm : ∀ u ∈ Finset.range (C + 1),
        w * ((s u : ℂ) * (((C - u : ℕ) : ℂ) * w ^ (C - u - 1))) =
          ((s u * ((C - u : ℕ) : ℝ) : ℝ) : ℂ) * bulkQueueRevPoly C s w := fun u hu ↦ by
      by_cases hsu : s u = 0
      · simp [hsu]
      · by_cases hCu : C - u = 0
        · simp [hCu]
        · have hpow : w * w ^ (C - u - 1) = w ^ (C - u) := by
            conv_rhs => rw [show C - u = (C - u - 1) + 1 by omega, pow_succ']
          rw [show w * ((s u : ℂ) * (((C - u : ℕ) : ℂ) * w ^ (C - u - 1))) =
              ((s u : ℂ) * ((C - u : ℕ) : ℂ)) * (w * w ^ (C - u - 1)) by ring, hpow,
            hPu u hu hsu]
          push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    congr 1
    have hcast : (∑ u ∈ Finset.range (C + 1), s u * ((C - u : ℕ) : ℝ)) =
        (C : ℝ) - ∑ u ∈ Finset.range (C + 1), s u * (u : ℝ) := by
      have heq : ∀ u ∈ Finset.range (C + 1),
          s u * ((C - u : ℕ) : ℝ) = s u * (C : ℝ) - s u * (u : ℝ) := fun u hu ↦ by
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))]; ring
      rw [Finset.sum_congr rfl heq, Finset.sum_sub_distrib, ← Finset.sum_mul, hs_sum, one_mul]
    rw [← Complex.ofReal_sum, hcast]
  have hY_an : AnalyticAt ℂ (complexPgf y) w :=
    analyticOnNhd_complexPgf_of_summable (zero_lt_one.trans hR₀) hsum w
      (by rw [mem_ball_zero_iff, hwnorm]; exact hR₀)
  have hP_an : AnalyticAt ℂ (bulkQueueRevPoly C s) w :=
    analyticOnNhd_bulkQueueRevPoly C s Set.univ w trivial
  have hD_an : AnalyticAt ℂ (bulkQueueClearedDen C s (complexPgf y)) w :=
    analyticOnNhd_bulkQueueClearedDen C s
      (analyticOnNhd_complexPgf_of_summable (zero_lt_one.trans hR₀) hsum) w
      (by rw [mem_ball_zero_iff, hwnorm]; exact hR₀)
  have hD'_ne : deriv (bulkQueueClearedDen C s (complexPgf y)) w ≠ 0 := by
    have hfn : bulkQueueClearedDen C s (complexPgf y) =
        fun z ↦ z ^ C - complexPgf y z * bulkQueueRevPoly C s z :=
      funext (bulkQueueClearedDen_def C s (complexPgf y))
    have hD' : HasDerivAt (bulkQueueClearedDen C s (complexPgf y))
        ((C : ℂ) * w ^ (C - 1) - (deriv (complexPgf y) w * bulkQueueRevPoly C s w +
          complexPgf y w * deriv (bulkQueueRevPoly C s) w)) w := by
      rw [hfn]
      exact (hasDerivAt_pow C w).sub
        (hY_an.differentiableAt.hasDerivAt.mul hP_an.differentiableAt.hasDerivAt)
    have hmul : w * deriv (bulkQueueClearedDen C s (complexPgf y)) w =
        (((∑ u ∈ Finset.range (C + 1), s u * (u : ℝ)) - ∫ k : ℕ, (k : ℝ) ∂y : ℝ) : ℂ) * w ^ C := by
      rw [hD'.deriv]
      have hCpow : w * ((C : ℂ) * w ^ (C - 1)) = (C : ℂ) * w ^ C := by
        cases C with
        | zero => simp
        | succ m => rw [Nat.add_sub_cancel, pow_succ']; ring
      calc w * ((C : ℂ) * w ^ (C - 1) - (deriv (complexPgf y) w * bulkQueueRevPoly C s w +
              complexPgf y w * deriv (bulkQueueRevPoly C s) w))
          = w * ((C : ℂ) * w ^ (C - 1)) - (w * deriv (complexPgf y) w) * bulkQueueRevPoly C s w -
              complexPgf y w * (w * deriv (bulkQueueRevPoly C s) w) := by ring
        _ = (C : ℂ) * w ^ C - ((∫ k : ℕ, (k : ℝ) ∂y : ℝ) : ℂ) *
              (complexPgf y w * bulkQueueRevPoly C s w) -
              (((C : ℝ) - ∑ u ∈ Finset.range (C + 1), s u * (u : ℝ) : ℝ) : ℂ) *
              (complexPgf y w * bulkQueueRevPoly C s w) := by
            rw [hCpow, hY'_w, hP'_w]; ring
        _ = _ := by rw [hYP]; push_cast; ring
    intro h0
    rw [h0, mul_zero] at hmul
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hstab.ne'))
      (pow_ne_zero C hw0)) hmul.symm
  have hord := hD_an.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero.mpr hD'_ne
  simp [analyticOrderNatAt, show analyticOrderAt (bulkQueueClearedDen C s (complexPgf y)) w = 1 by
    simpa [hDw] using hord]

/-- **Rouché root counting inside the unit disc**: under stability `E[Y] < E[S]` and analyticity
of `Y` on `ball 0 R₀` (`1 < R₀`), there exists `ε > 0` with `1 + ε < R₀` such that Rouché's
strict inequality holds on `sphere 0 (1 + ε)`, `bulkQueueClearedDen` has exactly `C` roots
(counted with multiplicity) in `ball 0 (1 + ε)`, and all of them lie in `closedBall 0 1`. -/
theorem rouche_bulkQueueClearedDen {C : ℕ} (hC : 1 ≤ C) (s : ℕ → ℝ)
    (hs_nn : ∀ u ∈ Finset.range (C + 1), 0 ≤ s u)
    (hs_sum : ∑ u ∈ Finset.range (C + 1), s u = 1)
    (y : Measure ℕ) [IsProbabilityMeasure y]
    {R₀ : ℝ} (hR₀ : 1 < R₀) (hsum : Summable fun k : ℕ ↦ y.real {k} * R₀ ^ k)
    (hstab : ∫ k : ℕ, (k : ℝ) ∂y < ∑ u ∈ Finset.range (C + 1), s u * (u : ℝ)) :
    ∃ ε > 0, 1 + ε < R₀ ∧
      (∀ z ∈ sphere 0 (1 + ε),
        ‖-(complexPgf y z * bulkQueueRevPoly C s z)‖ < ‖z ^ C‖) ∧
      (∑ᶠ z ∈ ball 0 (1 + ε), analyticOrderNatAt (bulkQueueClearedDen C s (complexPgf y)) z) = C ∧
      (∀ z ∈ ball 0 (1 + ε), bulkQueueClearedDen C s (complexPgf y) z = 0 →
        z ∈ closedBall 0 1) := by
  set D := bulkQueueClearedDen C s (complexPgf y)
  have hY_an : AnalyticOnNhd ℂ (complexPgf y) (ball 0 R₀) :=
    analyticOnNhd_complexPgf_of_summable (zero_lt_one.trans hR₀) hsum
  have hD_an : AnalyticOnNhd ℂ D (ball 0 R₀) := analyticOnNhd_bulkQueueClearedDen C s hY_an
  have hD1 : D 1 = 0 := bulkQueueClearedDen_one C s (complexPgf y) hs_sum (complexPgf_one y)
  have hD' : HasDerivAt D (((∑ u ∈ Finset.range (C + 1), s u * (u : ℝ)) -
      ∫ k : ℕ, (k : ℝ) ∂y : ℝ) : ℂ) 1 :=
    hasDerivAt_bulkQueueClearedDen_one C s hs_sum y hR₀ hsum
  have hreal_D' : HasDerivAt (fun r : ℝ ↦ (D (r : ℂ)).re)
      ((∑ u ∈ Finset.range (C + 1), s u * (u : ℝ)) - ∫ k : ℕ, (k : ℝ) ∂y) 1 := by
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 1 hD'.comp_ofReal
    simpa [Function.comp_def] using h1
  have hpos_slope : ∀ᶠ r : ℝ in 𝓝[>] (1 : ℝ), 0 < (D (r : ℂ)).re := by
    have hlim := (hasDerivAt_iff_tendsto_slope.mp hreal_D').mono_left
      (nhdsWithin_mono (1 : ℝ) (s := Set.Ioi 1) (t := ({1} : Set ℝ)ᶜ) fun _ hx ↦
        Set.mem_compl_singleton_iff.mpr (ne_of_gt hx))
    have hev := hlim.eventually (Ioi_mem_nhds (sub_pos.mpr hstab))
    filter_upwards [hev, self_mem_nhdsWithin] with r hr hr1
    rw [slope_def_field, Complex.ofReal_one, hD1, Complex.zero_re, sub_zero,
      div_pos_iff_of_pos_right (sub_pos.mpr hr1)] at hr
    exact hr
  obtain ⟨δ, hδ_pos, hδ_prop⟩ :=
    Metric.nhdsWithin_basis_ball.eventually_iff.mp hpos_slope
  set δ₁ := min (δ / 2) ((R₀ - 1) / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hR₀))
  have hδ₁_R₀ : 1 + δ₁ < R₀ := by
    have : δ₁ ≤ (R₀ - 1) / 2 := min_le_right _ _; linarith
  have hrouche_on (r : ℝ) (hr1 : 1 < r) (hrδ : r ≤ 1 + δ₁) :
      ∀ z ∈ sphere 0 r, ‖-(complexPgf y z * bulkQueueRevPoly C s z)‖ < ‖z ^ C‖ := by
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hr_R₀ : r < R₀ := hrδ.trans_lt hδ₁_R₀
    have hDre : 0 < (D (r : ℂ)).re := by
      refine hδ_prop ⟨?_, hr1⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hr1)]
      exact (sub_le_iff_le_add'.mpr hrδ).trans_lt
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
    have hsum_r : Summable fun k : ℕ ↦ y.real {k} * r ^ k :=
      hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hr_R₀.le k) measureReal_nonneg
    have hDre_eq : (D (r : ℂ)).re = r ^ C - (∑' k : ℕ, y.real {k} * r ^ k) *
        (∑ u ∈ Finset.range (C + 1), s u * r ^ (C - u)) := by
      have hYr : complexPgf y (r : ℂ) = ((∑' k : ℕ, y.real {k} * r ^ k : ℝ) : ℂ) := by
        rw [complexPgf_def]
        simpa using (Complex.ofRealCLM.hasSum hsum_r.hasSum).tsum_eq
      have hPr : bulkQueueRevPoly C s (r : ℂ) =
          ((∑ u ∈ Finset.range (C + 1), s u * r ^ (C - u) : ℝ) : ℂ) := by
        rw [bulkQueueRevPoly_def]; push_cast; rfl
      rw [show D (r : ℂ) = (r : ℂ) ^ C - complexPgf y (r : ℂ) * bulkQueueRevPoly C s (r : ℂ) from
        bulkQueueClearedDen_def C s (complexPgf y) (r : ℂ), hYr, hPr]
      simp [← Complex.ofReal_pow]
    rw [hDre_eq] at hDre
    intro z hz
    have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    rw [norm_neg, norm_mul, norm_pow, hzn]
    have hYz : ‖complexPgf y z‖ ≤ ∑' k : ℕ, y.real {k} * r ^ k :=
      norm_complexPgf_le_of_norm_le y hsum_r hzn.le
    have hPz : ‖bulkQueueRevPoly C s z‖ ≤ ∑ u ∈ Finset.range (C + 1), s u * r ^ (C - u) := by
      rw [bulkQueueRevPoly_def]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_nn u hu), norm_pow, hzn]
    have hprod_le : ‖complexPgf y z‖ * ‖bulkQueueRevPoly C s z‖ ≤
        (∑' k : ℕ, y.real {k} * r ^ k) * ∑ u ∈ Finset.range (C + 1), s u * r ^ (C - u) :=
      mul_le_mul hYz hPz (norm_nonneg _) (tsum_nonneg fun _ ↦ by positivity)
    linarith
  have hD_cl_ne : D ((1 + δ₁ : ℝ) : ℂ) ≠ 0 := by
    have hmem : ((1 + δ₁ : ℝ) : ℂ) ∈ sphere (0 : ℂ) (1 + δ₁) := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hlt := hrouche_on (1 + δ₁) (by linarith) le_rfl _ hmem
    intro h0
    have h0' : ((1 + δ₁ : ℝ) : ℂ) ^ C -
        complexPgf y ((1 + δ₁ : ℝ) : ℂ) * bulkQueueRevPoly C s ((1 + δ₁ : ℝ) : ℂ) = 0 := by
      simpa only [D, bulkQueueClearedDen_def] using h0
    rw [sub_eq_zero] at h0'
    rw [norm_neg] at hlt
    exact hlt.ne (congrArg norm h0').symm
  have hfin : {z ∈ closedBall (0 : ℂ) (1 + δ₁) | D z = 0}.Finite :=
    AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact hD_an (convex_ball 0 R₀).isPreconnected
      (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          exact hδ₁_R₀)
      hD_cl_ne (isCompact_closedBall 0 (1 + δ₁)) (closedBall_subset_ball hδ₁_R₀)
  classical
  set Zout : Finset ℂ := hfin.toFinset.filter fun z ↦ 1 < ‖z‖
  obtain ⟨ε, hε_pos, hε_le, hε_no_out⟩ :
      ∃ ε > 0, ε ≤ δ₁ ∧ ∀ z ∈ closedBall (0 : ℂ) (1 + δ₁), D z = 0 → ‖z‖ < 1 + ε → ‖z‖ ≤ 1 := by
    by_cases hne : Zout.Nonempty
    · set m := Zout.inf' hne fun z ↦ ‖z‖
      have hm_gt : 1 < m := (Finset.lt_inf'_iff hne).mpr fun z hz ↦ (Finset.mem_filter.mp hz).2
      refine ⟨min δ₁ ((m - 1) / 2), lt_min hδ₁_pos (half_pos (sub_pos.mpr hm_gt)),
        min_le_left _ _, fun z hzcl hDz hzn ↦ ?_⟩
      by_contra hgt
      push Not at hgt
      have hzout : z ∈ Zout := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨hzcl, hDz⟩, hgt⟩
      have hml : m ≤ ‖z‖ := Finset.inf'_le (fun w ↦ ‖w‖) hzout
      have hle2 : min δ₁ ((m - 1) / 2) ≤ (m - 1) / 2 := min_le_right _ _
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨δ₁, hδ₁_pos, le_rfl, fun z hzcl hDz _ ↦ ?_⟩
      by_contra hgt
      push Not at hgt
      have hzout : z ∈ Zout := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨hzcl, hDz⟩, hgt⟩
      simp [hne] at hzout
  have hε_R₀ : 1 + ε < R₀ := by linarith
  have hrouche_ε := hrouche_on (1 + ε) (by linarith) (by linarith)
  have hf_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ C) (closedBall 0 (1 + ε)) := analyticOnNhd_id.pow C
  have hg_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ -(complexPgf y z * bulkQueueRevPoly C s z))
      (closedBall 0 (1 + ε)) :=
    ((hY_an.mono (closedBall_subset_ball hε_R₀)).mul
      (analyticOnNhd_bulkQueueRevPoly C s _)).neg
  have hcount := TauCeti.rouche_add hf_an hg_an hrouche_ε
  have hf_count : (∑ᶠ z ∈ ball (0 : ℂ) (1 + ε), analyticOrderNatAt (fun w : ℂ ↦ w ^ C) z) = C := by
    rw [finsum_mem_eq_sum_of_subset (f := fun z ↦ analyticOrderNatAt (fun w : ℂ ↦ w ^ C) z)
      (s := ball (0 : ℂ) (1 + ε)) (t := ({0} : Finset ℂ)) (fun z hz ↦ ?_)
      (by simp [mem_ball_self (by linarith : (0 : ℝ) < 1 + ε)])]
    · simp only [Finset.sum_singleton]
      have hord : analyticOrderAt (fun w : ℂ ↦ w ^ C) 0 = C := by
        simpa [zero_pow (Nat.pos_iff_ne_zero.mp hC)] using
          TauCeti.analyticOrderAt_pow_sub_zero_pow (𝕜 := ℂ) (Nat.pos_iff_ne_zero.mp hC)
      simp [analyticOrderNatAt, hord]
    · simp only [Finset.mem_coe, Finset.mem_singleton]
      by_contra h0
      have hord0 : analyticOrderAt (fun w : ℂ ↦ w ^ C) z = 0 :=
        analyticOrderAt_eq_zero.mpr (.inr (pow_ne_zero C h0))
      exact hz.2 (by simp [analyticOrderNatAt, hord0])
  have hfg_eq : (fun w : ℂ ↦ w ^ C + -(complexPgf y w * bulkQueueRevPoly C s w)) = D := by
    ext w; simp [D, bulkQueueClearedDen_def, sub_eq_add_neg]
  rw [hfg_eq, hf_count] at hcount
  refine ⟨ε, hε_pos, hε_R₀, hrouche_ε, hcount.symm, fun z hz hDz ↦ ?_⟩
  have hzn : ‖z‖ < 1 + ε := mem_ball_zero_iff.mp hz
  have hzcl : z ∈ closedBall (0 : ℂ) (1 + δ₁) :=
    mem_closedBall_zero_iff.mpr (hzn.le.trans (by linarith))
  exact mem_closedBall_zero_iff.mpr (hε_no_out z hzcl hDz hzn)

end RoucheRoots

end ProbabilityTheory

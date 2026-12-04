module

public import PaperLib.Analysis.Asymptotics.WrightCircleMethod.Theorem

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exponential-Pole Benchmark Witness for Wright's Circle Method

This module instantiates `Asymptotics.wrightCircleMethod` on the concrete exponential-pole
generating series $F_A(q) = (1 - q)^{-1} \exp(A q / (1 - q))$ ($A > 0$), verifying every
hypothesis (disk convergence, analyticity of $L_A$ at $0$ with $L_A(0) = \mathrm{e}^{-A/2} \ne 0$,
Stolz-sector expansion, and minor-arc exponential decay) and deriving both the all-orders and
leading-term asymptotics of its Taylor coefficients.

## Main declarations

- `Asymptotics.wrightCircleMethod_expPole_witness`: non-vacuity and concrete benchmark theorem
  for `Asymptotics.wrightCircleMethod`.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators NNReal ENNReal

namespace Asymptotics

section Witness

private noncomputable def expPoleSeries (A : ℝ) (q : ℂ) : ℂ :=
  (1 - q)⁻¹ * Complex.exp ((A : ℂ) * q / (1 - q))

private noncomputable def expTaylorH1 (z : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ k / ((k + 1).factorial : ℂ)

private noncomputable def expTaylorH2 (z : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ k / ((k + 2).factorial : ℂ)

private noncomputable def expPoleL (A : ℝ) (z : ℂ) : ℂ :=
  (Complex.exp z / expTaylorH1 z) * Complex.exp (-(A : ℂ) * (expTaylorH2 z / expTaylorH1 z))

private lemma summable_expTaylorH1 (z : ℂ) :
    Summable fun k : ℕ ↦ z ^ k / ((k + 1).factorial : ℂ) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖z‖) fun k ↦ ?_
  rw [norm_div, norm_pow, Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) k) (by positivity)
    (by exact_mod_cast Nat.factorial_le (Nat.le_succ k))

private lemma summable_expTaylorH2 (z : ℂ) :
    Summable fun k : ℕ ↦ z ^ k / ((k + 2).factorial : ℂ) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖z‖) fun k ↦ ?_
  rw [norm_div, norm_pow, Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) k) (by positivity)
    (by exact_mod_cast Nat.factorial_le (by omega))

private lemma expTaylorH1_analyticAt_zero : AnalyticAt ℂ expTaylorH1 0 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun k ↦ ((k + 1).factorial : ℂ)⁻¹
  have hr : ((1 : ℝ≥0) : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_summable (r := 1) ?_
    simp only [p, FormalMultilinearSeries.ofScalars_norm, one_pow, mul_one, NNReal.coe_one,
      norm_inv, Complex.norm_natCast]
    simpa [one_div, Function.comp_def] using
      (Real.summable_pow_div_factorial 1).comp_injective Nat.succ_injective
  refine ⟨p, 1, ⟨hr, one_pos, fun {z} _ ↦ ?_⟩⟩
  dsimp only [p]
  simp_rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
  have heq : (fun k : ℕ ↦ ((k + 1).factorial : ℂ)⁻¹ * z ^ k) =
      fun k : ℕ ↦ z ^ k / ((k + 1).factorial : ℂ) := by
    ext k; ring
  rw [heq]
  exact (summable_expTaylorH1 z).hasSum

private lemma expTaylorH2_analyticAt_zero : AnalyticAt ℂ expTaylorH2 0 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun k ↦ ((k + 2).factorial : ℂ)⁻¹
  have hr : ((1 : ℝ≥0) : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_summable (r := 1) ?_
    simp only [p, FormalMultilinearSeries.ofScalars_norm, one_pow, mul_one, NNReal.coe_one,
      norm_inv, Complex.norm_natCast]
    simpa [one_div, Function.comp_def] using
      (Real.summable_pow_div_factorial 1).comp_injective (fun a b h ↦ by omega)
  refine ⟨p, 1, ⟨hr, one_pos, fun {z} _ ↦ ?_⟩⟩
  dsimp only [p]
  simp_rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
  have heq : (fun k : ℕ ↦ ((k + 2).factorial : ℂ)⁻¹ * z ^ k) =
      fun k : ℕ ↦ z ^ k / ((k + 2).factorial : ℂ) := by
    ext k; ring
  rw [heq]
  exact (summable_expTaylorH2 z).hasSum

private lemma exp_sub_one_eq_mul_H1 (z : ℂ) :
    Complex.exp z - 1 = z * expTaylorH1 z := by
  have hexp : Complex.exp z = ∑' k : ℕ, z ^ k / (k.factorial : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hsum : Summable fun k : ℕ ↦ z ^ k / (k.factorial : ℂ) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖z‖) fun k ↦ ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
  rw [hexp, hsum.tsum_eq_zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_sub_cancel_left]
  have hmul : (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1).factorial : ℂ)) =
      fun k : ℕ ↦ z * (z ^ k / ((k + 1).factorial : ℂ)) := by
    ext k; rw [pow_succ']; ring
  rw [hmul, (summable_expTaylorH1 z).tsum_mul_left]
  rfl

private lemma expTaylorH1_eq_one_add_mul_H2 (z : ℂ) :
    expTaylorH1 z = 1 + z * expTaylorH2 z := by
  dsimp only [expTaylorH1]
  rw [(summable_expTaylorH1 z).tsum_eq_zero_add]
  simp only [pow_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one]
  have hmul : (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1 + 1).factorial : ℂ)) =
      fun k : ℕ ↦ z * (z ^ k / ((k + 2).factorial : ℂ)) := by
    ext k; rw [pow_succ']; ring
  rw [hmul, (summable_expTaylorH2 z).tsum_mul_left]
  rfl

private lemma expTaylorH1_zero : expTaylorH1 0 = 1 := by
  rw [expTaylorH1_eq_one_add_mul_H2, zero_mul, add_zero]

private lemma expTaylorH2_zero : expTaylorH2 0 = (1 / 2 : ℂ) := by
  dsimp only [expTaylorH2]
  rw [tsum_eq_single 0 fun k hk ↦ by simp [zero_pow hk]]
  norm_num

private lemma expPoleL_zero (A : ℝ) : expPoleL A 0 = Complex.exp (-(A : ℂ) / 2) := by
  dsimp only [expPoleL]
  rw [Complex.exp_zero, expTaylorH1_zero, expTaylorH2_zero, div_one, div_one, one_mul]
  congr 1; ring

private lemma expPoleL_analyticAt_zero (A : ℝ) : AnalyticAt ℂ (expPoleL A) 0 := by
  refine ((analyticAt_id.cexp'.div expTaylorH1_analyticAt_zero
      (by simp [expTaylorH1_zero])).mul
    (((analyticAt_const.mul (expTaylorH2_analyticAt_zero.div expTaylorH1_analyticAt_zero
      (by simp [expTaylorH1_zero])))).cexp'))

private lemma expPoleSeries_cexp_neg_eq (A : ℝ) {z : ℂ} (hz_re : 0 < z.re) :
    expPoleSeries A (Complex.exp (-z)) =
      z⁻¹ * Complex.exp ((A : ℂ) / z) * expPoleL A z := by
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_re
  have hexp_ne : Complex.exp (-z) ≠ 1 := fun h1 ↦ by
    have hnorm := congrArg norm h1
    rw [Complex.norm_exp, Complex.neg_re, norm_one] at hnorm
    have hlt : Real.exp (-z.re) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz_re)
    linarith
  have h1m_ne : 1 - Complex.exp (-z) ≠ 0 := sub_ne_zero.mpr hexp_ne.symm
  have hH1_ne : expTaylorH1 z ≠ 0 := fun h0 ↦ by
    have h := exp_sub_one_eq_mul_H1 z
    rw [h0, mul_zero, sub_eq_zero] at h
    have h1 : 1 - Complex.exp (-z) = 0 := by
      rw [show 1 - Complex.exp (-z) = Complex.exp (-z) * (Complex.exp z - 1) by
        rw [mul_sub, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one],
        h, sub_self, mul_zero]
    exact h1m_ne h1
  have h_one_sub : 1 - Complex.exp (-z) = Complex.exp (-z) * z * expTaylorH1 z := by
    calc 1 - Complex.exp (-z)
        = Complex.exp (-z) * (Complex.exp z - 1) := by
            rw [mul_sub, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = Complex.exp (-z) * (z * expTaylorH1 z) := by rw [exp_sub_one_eq_mul_H1]
      _ = _ := by ring
  have h_inv : (1 - Complex.exp (-z))⁻¹ = z⁻¹ * (Complex.exp z / expTaylorH1 z) := by
    rw [h_one_sub, mul_inv, mul_inv, div_eq_mul_inv, Complex.exp_neg, inv_inv]
    ring
  have h_diff : (A : ℂ) * Complex.exp (-z) / (1 - Complex.exp (-z)) - (A : ℂ) / z =
      -(A : ℂ) * (expTaylorH2 z / expTaylorH1 z) := by
    have hnum : z * Complex.exp (-z) - (1 - Complex.exp (-z)) =
        -(Complex.exp (-z) * z ^ 2 * expTaylorH2 z) := by
      have h1 := exp_sub_one_eq_mul_H1 z
      have h2 := expTaylorH1_eq_one_add_mul_H2 z
      calc z * Complex.exp (-z) - (1 - Complex.exp (-z))
          = Complex.exp (-z) * (z - (Complex.exp z - 1)) := by
              rw [mul_sub, mul_sub, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
              ring
        _ = Complex.exp (-z) * (z - z * (1 + z * expTaylorH2 z)) := by rw [h1, h2]
        _ = _ := by ring
    calc (A : ℂ) * Complex.exp (-z) / (1 - Complex.exp (-z)) - (A : ℂ) / z
        = (A : ℂ) * ((z * Complex.exp (-z) - (1 - Complex.exp (-z))) /
            ((1 - Complex.exp (-z)) * z)) := by
            field_simp [h1m_ne, hz_ne]
      _ = (A : ℂ) * (-(Complex.exp (-z) * z ^ 2 * expTaylorH2 z) /
            ((Complex.exp (-z) * z * expTaylorH1 z) * z)) := by
            rw [hnum, h_one_sub]
      _ = -(A : ℂ) * (expTaylorH2 z / expTaylorH1 z) := by
            field_simp [Complex.exp_ne_zero (-z), hz_ne, hH1_ne]
  dsimp only [expPoleSeries, expPoleL]
  rw [h_inv, show (A : ℂ) * Complex.exp (-z) / (1 - Complex.exp (-z)) =
      (A : ℂ) / z + ((A : ℂ) * Complex.exp (-z) / (1 - Complex.exp (-z)) - (A : ℂ) / z) by ring,
    h_diff, Complex.exp_add]
  ring

/-- Concrete non-vacuous benchmark for `Asymptotics.wrightCircleMethod`
(`\label{prop:asymptotics-wright-exp-pole-witness}`).

For every $A > 0$, the exponential-pole generating series
$F_A(q) = (1 - q)^{-1} \exp\bigl(\frac{A q}{1 - q}\bigr)$ ($\|q\| < 1$) is analytic on the
open unit disk with Taylor coefficients $c_n$, and satisfies all hypotheses of
`Asymptotics.wrightCircleMethod` at every expansion order $R \in \mathbb{N}$ with
$L_A(0) = \mathrm{e}^{-A/2} \ne 0$, yielding the all-orders asymptotic expansion and nonzero
leading asymptotic
\[
  c_n = \frac{\mathrm{e}^{-A/2}}{2\sqrt{\pi}\,A^{1/4}} n^{-1/4} \mathrm{e}^{2\sqrt{A n}}
    + O\!\left(n^{-3/4} \mathrm{e}^{2\sqrt{A n}}\right).
\] -/
theorem wrightCircleMethod_expPole_witness {A : ℝ} (hA : 0 < A) (R : ℕ) :
    ∃ (c a : ℕ → ℂ),
      a 0 = Complex.exp (-(A : ℂ) / 2) ∧ a 0 ≠ 0 ∧
      (∀ q : ℂ, ‖q‖ < 1 →
        HasSum (fun n : ℕ ↦ c n * q ^ n) ((1 - q)⁻¹ * Complex.exp ((A : ℂ) * q / (1 - q)))) ∧
      ((fun n : ℕ ↦
        c n - Complex.exp (2 * (Real.sqrt (A * (n : ℝ)) : ℂ)) *
          ∑ k ∈ Finset.range R, wrightPolyCoeff A a k *
            (((n : ℝ) ^ (-(1 / 4 : ℝ) - (k : ℝ) / 2) : ℝ) : ℂ))
        =O[Filter.atTop]
          (fun n : ℕ ↦ Real.exp (2 * Real.sqrt (A * (n : ℝ))) *
            (n : ℝ) ^ (-(1 / 4 : ℝ) - (R : ℝ) / 2))) ∧
      ((fun n : ℕ ↦
        c n - Complex.exp (2 * (Real.sqrt (A * (n : ℝ)) : ℂ)) *
          (a 0 / ((2 * Real.sqrt Real.pi * A ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            (((n : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)))
        =O[Filter.atTop]
          (fun n : ℕ ↦ Real.exp (2 * Real.sqrt (A * (n : ℝ))) *
            (n : ℝ) ^ (-(3 / 4 : ℝ)))) := by
  have hd_disk : DifferentiableOn ℂ (expPoleSeries A) (Metric.ball 0 1) := by
    intro q hq
    have h1q : 1 - q ≠ 0 := by
      intro h0
      have hq1 : q = 1 := by linear_combination -h0
      rw [Metric.mem_ball, dist_zero_right, hq1, norm_one] at hq
      linarith
    have hdiff_at : DifferentiableAt ℂ (expPoleSeries A) q :=
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).inv h1q |>.mul
        (((differentiableAt_const (A : ℂ)).mul differentiableAt_id).div
          ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id) h1q).cexp
    exact hdiff_at.differentiableWithinAt
  let p₀ : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries (expPoleSeries A) 0 (1 / 2 : ℝ≥0)
  have hp₀_ball : HasFPowerSeriesOnBall (expPoleSeries A) p₀ 0 (1 / 2 : ℝ≥0) :=
    (hd_disk.mono (Metric.closedBall_subset_ball (by norm_num))).hasFPowerSeriesOnBall
      (by norm_num)
  let c : ℕ → ℂ := fun n ↦ p₀.coeff n
  have hc_hasSum : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ c n * q ^ n) (expPoleSeries A q) := by
    intro q hq
    set r : ℝ≥0 := ⟨(‖q‖ + 1) / 2, by positivity⟩
    have hr_pos : 0 < r := by change 0 < (‖q‖ + 1) / 2; positivity
    have hr_lt1 : (r : ℝ) < 1 := by change (‖q‖ + 1) / 2 < 1; linarith
    have hq_lt_r : q ∈ Metric.eball (0 : ℂ) r := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr_pos)]
      change ‖q‖ < (‖q‖ + 1) / 2; linarith
    have hpr : HasFPowerSeriesOnBall (expPoleSeries A)
        (cauchyPowerSeries (expPoleSeries A) 0 r) 0 r :=
      (hd_disk.mono (Metric.closedBall_subset_ball hr_lt1)).hasFPowerSeriesOnBall hr_pos
    have hex := (hp₀_ball.exchange_radius hpr).hasSum hq_lt_r
    simpa [c, smul_eq_mul, mul_comm, zero_add] using hex
  have hc_sum : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ ↦ c n * q ^ n :=
    fun q hq ↦ (hc_hasSum q hq).summable
  obtain ⟨pL, hpL⟩ := expPoleL_analyticAt_zero A
  let a : ℕ → ℂ := fun j ↦ pL.coeff j
  have ha0 : a 0 = Complex.exp (-(A : ℂ) / 2) := by
    dsimp only [a, FormalMultilinearSeries.coeff]
    rw [hpL.coeff_zero, expPoleL_zero]
  have hF_eq : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ 1 * z.re}] 0,
      (∑' n : ℕ, c n * Complex.exp (-(n : ℂ) * z)) =
        z⁻¹ * Complex.exp ((A : ℂ) / z) * expPoleL A z := by
    refine eventually_nhdsWithin_of_forall fun z hz ↦ ?_
    have hnorm : ‖Complex.exp (-z)‖ < 1 := by
      rw [Complex.norm_exp, Complex.neg_re]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz.1)
    have hts : (∑' n : ℕ, c n * Complex.exp (-(n : ℂ) * z)) =
        expPoleSeries A (Complex.exp (-z)) := by
      have hpow : (fun n : ℕ ↦ c n * (Complex.exp (-z)) ^ n) =
          fun n : ℕ ↦ c n * Complex.exp (-(n : ℂ) * z) := by
        ext n; rw [← Complex.exp_nat_mul]; congr 2; ring
      rw [← hpow]
      exact (hc_hasSum (Complex.exp (-z)) hnorm).tsum_eq
    rw [hts, expPoleSeries_cexp_neg_eq A hz.1]
  have hL_tay_all : ∀ K : ℕ,
      (fun z : ℂ ↦ expPoleL A z - ∑ j ∈ Finset.range K, a j * z ^ j)
        =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ 1 * z.re}] 0] fun z : ℂ ↦ ‖z‖ ^ K := fun K ↦ by
    have hp := hpL.isBigO_sub_partialSum_pow K
    have hsum_eq : ∀ z : ℂ, pL.partialSum K z =
        ∑ j ∈ Finset.range K, a j * z ^ j := fun z ↦ by
      simp only [FormalMultilinearSeries.partialSum, a, FormalMultilinearSeries.coeff]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfun : (fun _ : Fin j ↦ z) = fun _ : Fin j ↦ z • (1 : ℂ) :=
        funext fun _ ↦ ((smul_eq_mul z 1).trans (mul_one z)).symm
      rw [hfun, ContinuousMultilinearMap.map_smul_univ]
      simp [smul_eq_mul, mul_comm]
    simp_rw [hsum_eq, zero_add] at hp
    exact hp.mono nhdsWithin_le_nhds
  have hF_minor : ∃ C_min ≥ 0, ∃ c_min > 0, ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (-Real.pi) Real.pi,
      1 * y ≤ |t| →
        ‖∑' n : ℕ, c n * Complex.exp (-(n : ℂ) * ((y : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          C_min * Real.exp ((A - c_min) / y) := by
    set ρ : ℝ := (1 + 1 / Real.pi ^ 2)⁻¹
    have hρ_pos : 0 < ρ := by positivity
    have hρ_lt1 : ρ < 1 := by
      dsimp only [ρ]
      exact inv_lt_one_of_one_lt₀ (by linarith [show 0 < 1 / Real.pi ^ 2 by positivity])
    set δ : ℝ := A * (1 - ρ) / 2
    have hδ_pos : 0 < δ := by positivity
    refine ⟨2 / δ, by positivity, δ, hδ_pos, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    intro t ht hty
    have hy_pos : 0 < y := hy.1
    have hy_le : y ≤ 1 / 2 := hy.2.le
    set q : ℂ := Complex.exp (-((y : ℂ) + (t : ℂ) * Complex.I))
    have hq_norm : ‖q‖ < 1 := by
      have hre : (-((y : ℂ) + (t : ℂ) * Complex.I)).re = -y := by simp
      rw [Complex.norm_exp, hre]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy_pos)
    have hpow : (fun n : ℕ ↦ c n * q ^ n) =
        fun n : ℕ ↦ c n * Complex.exp (-(n : ℂ) * ((y : ℂ) + (t : ℂ) * Complex.I)) := by
      ext n; dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 2; ring
    rw [← hpow, (hc_hasSum q hq_norm).tsum_eq]
    dsimp only [expPoleSeries]
    have hq_inv : (q)⁻¹ = (Real.exp y : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
      dsimp only [q]
      rw [← Complex.exp_neg, neg_neg, Complex.exp_add, Complex.ofReal_exp]
    have h_re_q : (q / (1 - q)).re =
        (Real.exp y * Real.cos t - 1) /
          ((Real.exp y - 1) ^ 2 + 2 * Real.exp y * (1 - Real.cos t)) := by
      have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
      have h1q_ne : 1 - q ≠ 0 := fun h0 ↦ by
        have := congrArg norm (sub_eq_zero.mp h0)
        rw [norm_one] at this; linarith
      have hqi : q / (1 - q) = (q⁻¹ - 1)⁻¹ := by field_simp [hq_ne, h1q_ne]
      rw [hqi, hq_inv, Complex.exp_mul_I]
      have hre : ((Real.exp y : ℂ) *
            (Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I) - 1).re =
          Real.exp y * Real.cos t - 1 := by
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, mul_zero, sub_zero,
          add_zero, zero_mul, mul_one]
      have him : ((Real.exp y : ℂ) *
            (Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I) - 1).im =
          Real.exp y * Real.sin t := by
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, mul_zero, sub_zero,
          add_zero, zero_mul, mul_one, zero_add]
      rw [Complex.inv_re, Complex.normSq_apply, hre, him]
      have hnsq : (Real.exp y * Real.cos t - 1) * (Real.exp y * Real.cos t - 1) +
            Real.exp y * Real.sin t * (Real.exp y * Real.sin t) =
          (Real.exp y - 1) ^ 2 + 2 * Real.exp y * (1 - Real.cos t) := by
        have hsc := Real.sin_sq_add_cos_sq t
        nlinarith [sq_nonneg (Real.exp y)]
      rw [hnsq]
    have h_ey_ge : y ≤ Real.exp y - 1 := by linarith [Real.add_one_le_exp y]
    have h_ey_le : Real.exp y - 1 ≤ 2 * y := by
      have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
      have h2 : Real.exp y ≤ (1 - y)⁻¹ := by
        rw [← inv_inv (Real.exp y), ← Real.exp_neg]
        exact inv_anti₀ (by linarith) h1
      calc Real.exp y - 1 ≤ (1 - y)⁻¹ - 1 := by linarith
        _ = y / (1 - y) := by field_simp [(by linarith : 1 - y ≠ 0)]; ring
        _ ≤ y / (1 / 2) := div_le_div_of_nonneg_left hy_pos.le (by norm_num) (by linarith)
        _ = 2 * y := by ring
    have h_cos : 1 - Real.cos t ≥ (2 / Real.pi ^ 2) * y ^ 2 := by
      have h_abs : |t| / 2 ∈ Icc 0 (Real.pi / 2) :=
        ⟨by positivity, by linarith [abs_le.mpr ht]⟩
      have hsin : 2 / Real.pi * (|t| / 2) ≤ Real.sin (|t| / 2) :=
        Real.mul_le_sin h_abs.1 h_abs.2
      have hcos_eq : 1 - Real.cos t = 2 * Real.sin (|t| / 2) ^ 2 := by
        have h1 : Real.cos t = Real.cos |t| := by
          rcases le_total 0 t with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h]
        conv_lhs => rw [h1, show |t| = 2 * (|t| / 2) by ring, Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (|t| / 2)]
      have hy_t : y ≤ |t| := by linarith
      calc 1 - Real.cos t = 2 * Real.sin (|t| / 2) ^ 2 := hcos_eq
        _ ≥ 2 * (2 / Real.pi * (|t| / 2)) ^ 2 := by gcongr
        _ = (2 / Real.pi ^ 2) * |t| ^ 2 := by ring
        _ ≥ (2 / Real.pi ^ 2) * y ^ 2 := by gcongr
    have h_re_le : (q / (1 - q)).re ≤ ρ / y := by
      rw [h_re_q]
      set u := Real.exp y - 1
      have hu_pos : 0 < u := lt_of_lt_of_le hy_pos h_ey_ge
      have hden_ge : u ^ 2 + 2 * Real.exp y * (1 - Real.cos t) ≥
          (1 + 1 / Real.pi ^ 2) * u ^ 2 := by
        have hey1 : 1 ≤ Real.exp y := Real.one_le_exp hy_pos.le
        have h_u2 : u ^ 2 ≤ 4 * y ^ 2 := by nlinarith
        have h2 : 2 * Real.exp y * (1 - Real.cos t) ≥ 2 * 1 * ((2 / Real.pi ^ 2) * y ^ 2) := by
          gcongr
        have h3 : (1 / Real.pi ^ 2) * u ^ 2 ≤ 2 * Real.exp y * (1 - Real.cos t) := by
          calc (1 / Real.pi ^ 2) * u ^ 2 ≤ (1 / Real.pi ^ 2) * (4 * y ^ 2) := by gcongr
            _ = 2 * 1 * ((2 / Real.pi ^ 2) * y ^ 2) := by ring
            _ ≤ 2 * Real.exp y * (1 - Real.cos t) := h2
        linarith
      have hnum_le : Real.exp y * Real.cos t - 1 ≤ u := by
        dsimp only [u]
        nlinarith [Real.cos_le_one t, Real.exp_pos y]
      have h1cos : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
      calc (Real.exp y * Real.cos t - 1) / (u ^ 2 + 2 * Real.exp y * (1 - Real.cos t))
          ≤ u / ((1 + 1 / Real.pi ^ 2) * u ^ 2) := by
              rcases le_total (Real.exp y * Real.cos t - 1) 0 with hneg | hpos
              · exact (div_nonpos_of_nonpos_of_nonneg hneg (by positivity)).trans (by positivity)
              · calc (Real.exp y * Real.cos t - 1) / (u ^ 2 + 2 * Real.exp y * (1 - Real.cos t))
                    ≤ u / (u ^ 2 + 2 * Real.exp y * (1 - Real.cos t)) := by gcongr
                  _ ≤ u / ((1 + 1 / Real.pi ^ 2) * u ^ 2) :=
                      div_le_div_of_nonneg_left hu_pos.le (by positivity) hden_ge
        _ = ρ / u := by dsimp only [ρ]; field_simp [hu_pos.ne']
        _ ≤ ρ / y := div_le_div_of_nonneg_left hρ_pos.le hy_pos h_ey_ge
    have h_1mq_norm : ‖(1 - q)⁻¹‖ ≤ 2 / y := by
      have h1 : y / 2 ≤ 1 - Real.exp (-y) := by
        have h_em : Real.exp (-y) ≥ 1 / 2 := by
          have h2 : Real.exp y ≤ 2 := by linarith [h_ey_le]
          rw [Real.exp_neg]
          calc (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
            _ ≤ (Real.exp y)⁻¹ := inv_anti₀ (Real.exp_pos y) h2
        have h_diff : 1 - Real.exp (-y) = (Real.exp y - 1) * Real.exp (-y) := by
          rw [sub_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [h_diff]
        nlinarith
      have h_low : y / 2 ≤ ‖1 - q‖ := by
        calc y / 2 ≤ 1 - ‖q‖ := by
              rw [show ‖q‖ = Real.exp (-y) by
                dsimp only [q]; rw [Complex.norm_exp, Complex.neg_re]; simp]
              exact h1
          _ = ‖(1 : ℂ)‖ - ‖q‖ := by rw [norm_one]
          _ ≤ ‖1 - q‖ := norm_sub_norm_le 1 q
      rw [norm_inv]
      calc ‖1 - q‖⁻¹ ≤ (y / 2)⁻¹ := inv_anti₀ (by positivity) h_low
        _ = 2 / y := by ring
    have h_y_exp : 2 / y ≤ (2 / δ) * Real.exp (δ / y) := by
      have hexp : δ / y ≤ Real.exp (δ / y) := by linarith [Real.add_one_le_exp (δ / y)]
      calc 2 / y = (2 / δ) * (δ / y) := by field_simp [hδ_pos.ne']
        _ ≤ (2 / δ) * Real.exp (δ / y) := mul_le_mul_of_nonneg_left hexp (by positivity)
    rw [norm_mul, Complex.norm_exp]
    have hA_re : ((A : ℂ) * q / (1 - q)).re = A * (q / (1 - q)).re := by
      rw [mul_div_assoc, Complex.re_ofReal_mul]
    rw [hA_re]
    calc ‖(1 - q)⁻¹‖ * Real.exp (A * (q / (1 - q)).re)
        ≤ ((2 / δ) * Real.exp (δ / y)) * Real.exp (A * (ρ / y)) := by
            refine mul_le_mul (h_1mq_norm.trans h_y_exp) ?_ (Real.exp_pos _).le (by positivity)
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h_re_le hA.le)
      _ = (2 / δ) * Real.exp ((A * ρ + δ) / y) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ = (2 / δ) * Real.exp ((A - δ) / y) := by
            dsimp only [δ]; congr 2; ring
  have hMain := wrightCircleMethod_of_taylor hA one_pos R c a (expPoleL A) hc_sum hF_eq
    (hL_tay_all R) hF_minor
  have hLead := wrightCircleMethod_orderZero hA one_pos c (a 0) (expPoleL A) (fun _ ↦ 1) hc_sum
    (hF_eq.mono fun _ h ↦ by simpa only [mul_one] using h)
    (by simpa using hL_tay_all 1) (by simp [Asymptotics.isBigO_zero]) hF_minor
  refine ⟨c, a, ha0, ?_, hc_hasSum, hMain, hLead⟩
  rw [ha0]; exact Complex.exp_ne_zero _

end Witness

end Asymptotics

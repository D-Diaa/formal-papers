module

public import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Disintegration
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Renyi
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Exponential Power-Moment Variance Factor, LLN, and CLT for Upper Log-Survival Spacings

This module develops the power-moment theory of the standard exponential distribution `expMeasure 1`
and transfers it to the upper log-survival spacings of an i.i.d. real sample with continuous CDF,
establishing the exact moment bounds, Cauchy–Schwarz variance optimality, and asymptotic normality
underlying power-mean extreme-value-index and tail-index estimators.

1. **Power-moment variance factor and Cauchy–Schwarz optimality**:
   the variance factor `expPowerVarianceFactor p = (Γ(2p + 1) / Γ(p + 1)^2 - 1) / p^2`, the exact
   second-moment threshold `-1/2 < p` and variance formula for `x ↦ x ^ p` under `expMeasure 1`,
   the Cauchy–Schwarz optimality bound `1 ≤ expPowerVarianceFactor p` with unique equality at
   `p = 1`, strict positivity for `p ≠ 0`, and the sharpness counterexample on `(-1, -1/2)` where
   the formal variance expression becomes negative.
2. **Upper log-survival spacing powers: Rényi law, Markov/Chebyshev bounds, LLN, and CLT**:
   the upper log-survival spacing vector `upperLogSurvivalSpacings`, its almost-sure strict
   positivity and exact Rényi power-sum law, Markov tail bounds for `q > -1`, Chebyshev bounds and
   weak LLN for `q > -1/2`, and the intermediate-order-statistic CLT for `p > -1/2`, `p ≠ 0`.

## Main declarations

* `ProbabilityTheory.expPowerVarianceFactor`, `ProbabilityTheory.expPowerVarianceFactor_def`,
  `ProbabilityTheory.expPowerVarianceFactor_apply`, `ProbabilityTheory.expPowerVarianceFactor_one`:
  asymptotic variance factor of the power-mean estimator and its value `1` at `p = 1`.
* `ProbabilityTheory.memLp_rpow_expMeasure_one`, `ProbabilityTheory.variance_rpow_expMeasure_one`,
  `ProbabilityTheory.not_integrable_sq_rpow_expMeasure_one`:
  exact `L²` integrability threshold `-1/2 < p` and variance of `x ↦ x ^ p` under `expMeasure 1`.
* `ProbabilityTheory.one_le_expPowerVarianceFactor`,
  `ProbabilityTheory.expPowerVarianceFactor_eq_one_iff`,
  `ProbabilityTheory.one_lt_gamma_two_mul_add_one_div_sq`,
  `ProbabilityTheory.gamma_two_mul_add_one_div_sq_sub_one_pos`,
  `ProbabilityTheory.gamma_two_mul_add_one_sub_gamma_sq_pos`,
  `ProbabilityTheory.gamma_two_mul_add_one_div_sq_sub_one_neg`:
  Cauchy–Schwarz optimality `1 ≤ expPowerVarianceFactor p` (`= 1 ↔ p = 1`), positivity on
  `(-1/2, ∞) \ {0}`, and negativity of `Γ(2p + 1) / Γ(p + 1)^2 - 1` on `(-1, -1/2)`.
* `ProbabilityTheory.upperLogSurvivalSpacings`, `ProbabilityTheory.upperLogSurvivalSpacings_def`,
  `ProbabilityTheory.upperLogSurvivalSpacings_apply`,
  `ProbabilityTheory.measurable_upperLogSurvivalSpacings`,
  `ProbabilityTheory.ae_pos_upperLogSurvivalSpacings`:
  upper log-survival spacing observables, measurability, and almost-sure positivity.
* `ProbabilityTheory.hasLaw_sum_rpow_upperLogSurvivalSpacings`,
  `ProbabilityTheory.measureReal_avg_rpow_upperLogSurvivalSpacings_ge_le`,
  `ProbabilityTheory.measureReal_abs_avg_rpow_upperLogSurvivalSpacings_sub_ge_le`,
  `ProbabilityTheory.tendsto_prob_avg_rpow_upperLogSurvivalSpacings`,
  `ProbabilityTheory.tendstoInDistribution_avg_rpow_upperLogSurvivalSpacings`:
  exact Rényi power-sum law, Markov and Chebyshev bounds, convergence in probability, and
  asymptotic standard normality for averages of upper log-survival spacing powers.
-/

public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open PaperLib.ProbabilityTheory (sortTuple sortTuple_apply measurable_sortTuple)
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Exponential Power-Moment Variance and Cauchy–Schwarz Optimality -/

section VarianceFactor

/-- Asymptotic variance factor `(Γ(2p + 1) / Γ(p + 1)^2 - 1) / p^2` of the power-mean tail
estimator for exponent `p : ℝ`. This formula is intended for `-(1 / 2 : ℝ) < p` with `p ≠ 0`
(taking junk values at `p = 0` and at the non-positive integer poles of `Real.Gamma`). -/
noncomputable def expPowerVarianceFactor (p : ℝ) : ℝ :=
  (Real.Gamma (2 * p + 1) / (Real.Gamma (p + 1)) ^ 2 - 1) / p ^ 2

/-- Function-level unfolding of `ProbabilityTheory.expPowerVarianceFactor`. -/
theorem expPowerVarianceFactor_def :
    expPowerVarianceFactor =
      fun p : ℝ ↦ (Real.Gamma (2 * p + 1) / (Real.Gamma (p + 1)) ^ 2 - 1) / p ^ 2 :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.expPowerVarianceFactor`. -/
@[simp, grind =]
theorem expPowerVarianceFactor_apply (p : ℝ) :
    expPowerVarianceFactor p =
      (Real.Gamma (2 * p + 1) / (Real.Gamma (p + 1)) ^ 2 - 1) / p ^ 2 :=
  (rfl)

/-- At `p = 1`, `expPowerVarianceFactor 1` equals `1`. -/
theorem expPowerVarianceFactor_one : expPowerVarianceFactor 1 = 1 := by
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero, hG2, mul_one]
  rw [expPowerVarianceFactor_apply]
  norm_num [hG2, hG3]

private lemma sq_rpow_ae_eq_rpow_two_mul (p : ℝ) :
    (fun x : ℝ ↦ (x ^ p) ^ 2) =ᵐ[expMeasure 1] fun x : ℝ ↦ x ^ (2 * p) := by
  filter_upwards [ae_pos_expMeasure 1] with x hx
  rw [← Real.rpow_natCast (x ^ p) 2, ← Real.rpow_mul hx.le, Nat.cast_ofNat, mul_comm]

/-- For `-(1 / 2 : ℝ) < p`, `x ↦ x ^ p` belongs to `L²(expMeasure 1)`. -/
theorem memLp_rpow_expMeasure_one {p : ℝ} (hp : -(1 / 2 : ℝ) < p) :
    MemLp (fun x : ℝ ↦ x ^ p) 2 (expMeasure 1) := by
  refine (memLp_two_iff_integrable_sq (measurable_id'.pow_const p).aestronglyMeasurable).mpr ?_
  rw [integrable_congr (sq_rpow_ae_eq_rpow_two_mul p), integrable_rpow_expMeasure_iff one_pos]
  linarith

/-- For `-(1 / 2 : ℝ) < p`, the variance of `x ↦ x ^ p` under `expMeasure 1` equals
`Real.Gamma (2 * p + 1) - (Real.Gamma (p + 1)) ^ 2`. -/
theorem variance_rpow_expMeasure_one {p : ℝ} (hp : -(1 / 2 : ℝ) < p) :
    Var[fun x : ℝ ↦ x ^ p; expMeasure 1] = Real.Gamma (2 * p + 1) - (Real.Gamma (p + 1)) ^ 2 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmem := memLp_rpow_expMeasure_one hp
  rw [variance_eq_sub hmem]
  have h1 : ∫ x : ℝ, x ^ p ∂expMeasure 1 = Real.Gamma (p + 1) := by
    rw [integral_rpow_expMeasure one_pos (by linarith : -1 < p), Real.one_rpow, div_one,
      add_comm 1 p]
  have h2 : ∫ x : ℝ, (x ^ p) ^ 2 ∂expMeasure 1 = Real.Gamma (2 * p + 1) := by
    rw [integral_congr_ae (sq_rpow_ae_eq_rpow_two_mul p),
      integral_rpow_expMeasure one_pos (by linarith : -1 < 2 * p), Real.one_rpow, div_one,
      add_comm 1 (2 * p)]
  change ∫ x : ℝ, (x ^ p) ^ 2 ∂expMeasure 1 - (∫ x : ℝ, x ^ p ∂expMeasure 1) ^ 2 = _
  rw [h1, h2]

/-- For `p ≤ -(1 / 2 : ℝ)`, `(x ^ p) ^ 2` is not integrable under `expMeasure 1`. -/
theorem not_integrable_sq_rpow_expMeasure_one {p : ℝ} (hp : p ≤ -(1 / 2 : ℝ)) :
    ¬ Integrable (fun x : ℝ ↦ (x ^ p) ^ 2) (expMeasure 1) := by
  rw [integrable_congr (sq_rpow_ae_eq_rpow_two_mul p), integrable_rpow_expMeasure_iff one_pos]
  linarith

private lemma integral_sq_rpow_sub_gamma_sub_linear {p : ℝ} (hp : -(1 / 2 : ℝ) < p) :
    ∫ x : ℝ, (x ^ p - Real.Gamma (p + 1) - p * Real.Gamma (p + 1) * (x - 1)) ^ 2 ∂expMeasure 1 =
      Real.Gamma (2 * p + 1) - (Real.Gamma (p + 1)) ^ 2 - (p * Real.Gamma (p + 1)) ^ 2 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ : Measure ℝ := expMeasure 1
  let gp : ℝ := Real.Gamma (p + 1)
  let c : ℝ := p * gp
  let g : ℝ → ℝ := fun x ↦ x ^ p - gp
  let h : ℝ → ℝ := fun x ↦ x - 1
  have hg_mem : MemLp g 2 μ := (memLp_rpow_expMeasure_one hp).sub (memLp_const gp)
  have hh_mem : MemLp h 2 μ := (memLp_id_expMeasure one_pos).sub (memLp_const 1)
  have hg_int : ∫ x, g x ^ 2 ∂μ = Real.Gamma (2 * p + 1) - gp ^ 2 := by
    have hmean : μ[fun x : ℝ ↦ x ^ p] = gp := by
      change ∫ x : ℝ, x ^ p ∂μ = gp
      rw [integral_rpow_expMeasure one_pos (by linarith : -1 < p), Real.one_rpow, div_one,
        add_comm 1 p]
    have hvar := variance_rpow_expMeasure_one hp
    rw [variance_eq_integral (measurable_id'.pow_const p).aemeasurable, hmean] at hvar
    exact hvar
  have hh_int : ∫ x, h x ^ 2 ∂μ = 1 := by
    have hmean : μ[id] = 1 := by
      change ∫ x : ℝ, x ∂μ = 1
      rw [integral_id_expMeasure one_pos, inv_one]
    have hvar := variance_id_expMeasure one_pos
    rw [variance_eq_integral measurable_id.aemeasurable, hmean, one_pow, inv_one] at hvar
    exact hvar
  have hgh_int : ∫ x, g x * h x ∂μ = c := by
    have hae : (fun x : ℝ ↦ g x * h x) =ᵐ[μ]
        fun x ↦ x ^ (p + 1) - x ^ p - gp * x + gp := by
      filter_upwards [ae_pos_expMeasure 1] with x hx
      have hmul : x ^ p * x = x ^ (p + 1) := by
        simpa only [Real.rpow_one] using (Real.rpow_add hx p 1).symm
      dsimp only [g, h]
      calc
        (x ^ p - gp) * (x - 1) = x ^ p * x - x ^ p - gp * x + gp := by ring
        _ = x ^ (p + 1) - x ^ p - gp * x + gp := by rw [hmul]
    have i1 : Integrable (fun x : ℝ ↦ x ^ (p + 1)) μ :=
      (integrable_rpow_expMeasure_iff one_pos (p + 1)).mpr (by linarith)
    have i2 : Integrable (fun x : ℝ ↦ x ^ p) μ :=
      (integrable_rpow_expMeasure_iff one_pos p).mpr (by linarith)
    have i3_base : Integrable (fun x : ℝ ↦ x) μ := by
      simpa only [pow_one] using integrable_pow_expMeasure one_pos 1
    have i3 : Integrable (fun x : ℝ ↦ gp * x) μ := i3_base.const_mul gp
    have i4 : Integrable (fun _ : ℝ ↦ gp) μ := integrable_const gp
    have i12 : Integrable (fun x : ℝ ↦ x ^ (p + 1) - x ^ p) μ := i1.sub i2
    have i123 : Integrable (fun x : ℝ ↦ x ^ (p + 1) - x ^ p - gp * x) μ := i12.sub i3
    rw [integral_congr_ae hae, integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2,
      integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_rpow_expMeasure one_pos (by linarith : -1 < p + 1),
      integral_rpow_expMeasure one_pos (by linarith : -1 < p), integral_id_expMeasure one_pos,
      Real.one_rpow, Real.one_rpow, div_one, div_one, inv_one, mul_one]
    have hGp1 : Real.Gamma (1 + (p + 1)) = (p + 1) * gp := by
      rw [show (1 : ℝ) + (p + 1) = (p + 1) + 1 by ring,
        Real.Gamma_add_one (by linarith : p + 1 ≠ 0)]
    rw [hGp1, add_comm 1 p]
    change (p + 1) * gp - gp - gp + gp = c
    dsimp only [c]
    ring
  have hsq_eq : (fun x : ℝ ↦ (g x - c * h x) ^ 2) =
      fun x ↦ g x ^ 2 - 2 * c * (g x * h x) + c ^ 2 * h x ^ 2 := by
    funext x; ring
  have ig : Integrable (fun x ↦ g x ^ 2) μ := hg_mem.integrable_sq
  have ih : Integrable (fun x ↦ h x ^ 2) μ := hh_mem.integrable_sq
  have igh : Integrable (fun x ↦ g x * h x) μ := hg_mem.integrable_mul hh_mem
  have ig_sub : Integrable (fun x : ℝ ↦ g x ^ 2 - 2 * c * (g x * h x)) μ :=
    ig.sub (igh.const_mul (2 * c))
  change ∫ x, (g x - c * h x) ^ 2 ∂μ = Real.Gamma (2 * p + 1) - gp ^ 2 - c ^ 2
  rw [hsq_eq, integral_add ig_sub (ih.const_mul (c ^ 2)),
    integral_sub ig (igh.const_mul (2 * c)), integral_const_mul, integral_const_mul,
    hg_int, hgh_int, hh_int]
  ring

/-- **Cauchy–Schwarz Gamma-variance optimality**: for every `-(1 / 2 : ℝ) < p` with `p ≠ 0`,
`1 ≤ expPowerVarianceFactor p`. -/
theorem one_le_expPowerVarianceFactor {p : ℝ} (hp : -(1 / 2 : ℝ) < p) (hp0 : p ≠ 0) :
    1 ≤ expPowerVarianceFactor p := by
  have hpos_int :
      0 ≤ ∫ x : ℝ, (x ^ p - Real.Gamma (p + 1) - p * Real.Gamma (p + 1) * (x - 1)) ^ 2
        ∂expMeasure 1 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_sq_rpow_sub_gamma_sub_linear hp] at hpos_int
  have hGp_pos : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hden_pos : 0 < (p * Real.Gamma (p + 1)) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero hp0 hGp_pos.ne')
  rw [expPowerVarianceFactor_apply, le_div_iff₀ (sq_pos_of_ne_zero hp0), one_mul,
    le_sub_iff_add_le, le_div_iff₀ (sq_pos_of_ne_zero hGp_pos.ne')]
  nlinarith

/-- **Unique optimality of the Hill exponent**: for `-(1 / 2 : ℝ) < p` with `p ≠ 0`,
`expPowerVarianceFactor p = 1` if and only if `p = 1`. -/
theorem expPowerVarianceFactor_eq_one_iff {p : ℝ} (hp : -(1 / 2 : ℝ) < p) (hp0 : p ≠ 0) :
    expPowerVarianceFactor p = 1 ↔ p = 1 := by
  constructor
  · intro heq
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have hGp_pos : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hp_sq_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp0
    have hGp_sq_ne : (Real.Gamma (p + 1)) ^ 2 ≠ 0 := pow_ne_zero 2 hGp_pos.ne'
    have hzero :
        Real.Gamma (2 * p + 1) - (Real.Gamma (p + 1)) ^ 2 - (p * Real.Gamma (p + 1)) ^ 2 = 0 := by
      rw [expPowerVarianceFactor_apply, div_eq_one_iff_eq hp_sq_ne, sub_eq_iff_eq_add,
        div_eq_iff hGp_sq_ne] at heq
      linarith
    have hint_zero :
        ∫ x : ℝ, (x ^ p - Real.Gamma (p + 1) - p * Real.Gamma (p + 1) * (x - 1)) ^ 2
          ∂expMeasure 1 = 0 := by
      rw [integral_sq_rpow_sub_gamma_sub_linear hp, hzero]
    have hmem : MemLp (fun x : ℝ ↦ x ^ p - Real.Gamma (p + 1) - p * Real.Gamma (p + 1) * (x - 1))
        2 (expMeasure 1) :=
      ((memLp_rpow_expMeasure_one hp).sub (memLp_const _)).sub
        (((memLp_id_expMeasure one_pos).sub (memLp_const 1)).const_mul _)
    have hint_Ioi :
        IntegrableOn (fun x : ℝ ↦ (1 * Real.exp (-(1 * x))) •
          (x ^ p - Real.Gamma (p + 1) - p * Real.Gamma (p + 1) * (x - 1)) ^ 2) (Ioi 0) :=
      (integrable_expMeasure_iff_integrableOn_Ioi one_pos _).mp hmem.integrable_sq
    have hzero_Ioi :
        ∫ x in Ioi (0 : ℝ), (1 * Real.exp (-(1 * x))) •
          (x ^ p - Real.Gamma (p + 1) - p * Real.Gamma (p + 1) * (x - 1)) ^ 2 = 0 := by
      rw [← integral_expMeasure_eq_integral_Ioi one_pos]
      exact hint_zero
    have hae_Ioi :
        (fun x : ℝ ↦ (1 * Real.exp (-(1 * x))) •
          (x ^ p - Real.Gamma (p + 1) - p * Real.Gamma (p + 1) * (x - 1)) ^ 2)
          =ᵐ[volume.restrict (Ioi 0)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)) hint_Ioi).mp hzero_Ioi
    have hae_diff :
        (fun x : ℝ ↦ x ^ p - Real.Gamma (p + 1) - p * Real.Gamma (p + 1) * (x - 1))
          =ᵐ[volume.restrict (Ioi 0)] 0 := by
      filter_upwards [hae_Ioi] with x hx
      simp only [Pi.zero_apply, smul_eq_mul, one_mul, mul_eq_zero,
        (Real.exp_pos (-x)).ne', false_or, sq_eq_zero_iff] at hx
      exact hx
    have hcont_diff :
        ContinuousOn (fun x : ℝ ↦ x ^ p - Real.Gamma (p + 1) - p * Real.Gamma (p + 1) * (x - 1))
          (Ioi 0) :=
      ((continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)).sub continuousOn_const).sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hEqOn :
        ∀ x ∈ Ioi (0 : ℝ),
          x ^ p - Real.Gamma (p + 1) - p * Real.Gamma (p + 1) * (x - 1) = 0 :=
      Measure.eqOn_open_of_ae_eq hae_diff isOpen_Ioi hcont_diff continuousOn_const
    have h1 := hEqOn 1 zero_lt_one
    have h2 := hEqOn 2 zero_lt_two
    have h4 := hEqOn 4 (by norm_num)
    rw [Real.one_rpow, sub_self, mul_zero, sub_zero] at h1
    have hGp_one : Real.Gamma (p + 1) = 1 := by linarith
    rw [hGp_one] at h2 h4
    have h2' : (2 : ℝ) ^ p = 1 + p := by linarith
    have h4' : (4 : ℝ) ^ p = 1 + 3 * p := by linarith
    have h4_sq : (4 : ℝ) ^ p = ((2 : ℝ) ^ p) ^ 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), sq]
    rw [h2'] at h4_sq
    have hquad : p * (p - 1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_left hp0)
  · rintro rfl
    exact expPowerVarianceFactor_one

/-- For `-(1 / 2 : ℝ) < p` with `p ≠ 0`, `1 < Real.Gamma (2 * p + 1) / (Real.Gamma (p + 1)) ^ 2`. -/
theorem one_lt_gamma_two_mul_add_one_div_sq {p : ℝ} (hp : -(1 / 2 : ℝ) < p) (hp0 : p ≠ 0) :
    1 < Real.Gamma (2 * p + 1) / (Real.Gamma (p + 1)) ^ 2 := by
  have h1 := one_le_expPowerVarianceFactor hp hp0
  rw [expPowerVarianceFactor_apply, le_div_iff₀ (sq_pos_of_ne_zero hp0), one_mul] at h1
  linarith [sq_pos_of_ne_zero hp0]

/-- For `-(1 / 2 : ℝ) < p` with `p ≠ 0`,
`0 < Real.Gamma (2 * p + 1) / (Real.Gamma (p + 1)) ^ 2 - 1`. -/
theorem gamma_two_mul_add_one_div_sq_sub_one_pos {p : ℝ} (hp : -(1 / 2 : ℝ) < p) (hp0 : p ≠ 0) :
    0 < Real.Gamma (2 * p + 1) / (Real.Gamma (p + 1)) ^ 2 - 1 :=
  sub_pos.mpr (one_lt_gamma_two_mul_add_one_div_sq hp hp0)

/-- For `-(1 / 2 : ℝ) < p` with `p ≠ 0`, `0 < Real.Gamma (2 * p + 1) - (Real.Gamma (p + 1)) ^ 2`. -/
theorem gamma_two_mul_add_one_sub_gamma_sq_pos {p : ℝ} (hp : -(1 / 2 : ℝ) < p) (hp0 : p ≠ 0) :
    0 < Real.Gamma (2 * p + 1) - (Real.Gamma (p + 1)) ^ 2 := by
  have hGp_sq : 0 < (Real.Gamma (p + 1)) ^ 2 :=
    sq_pos_of_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hlt := one_lt_gamma_two_mul_add_one_div_sq hp hp0
  rw [one_lt_div hGp_sq] at hlt
  exact sub_pos.mpr hlt

/-- **Sharpness counterexample on `(-1, -1 / 2)`**: for `-1 < p` and `p < -(1 / 2 : ℝ)`,
`Real.Gamma (2 * p + 1) / (Real.Gamma (p + 1)) ^ 2 - 1 < 0`, because `2 * p + 1 ∈ (-1, 0)` where
`Real.Gamma` is negative. -/
theorem gamma_two_mul_add_one_div_sq_sub_one_neg {p : ℝ} (hp1 : -1 < p) (hp2 : p < -(1 / 2 : ℝ)) :
    Real.Gamma (2 * p + 1) / (Real.Gamma (p + 1)) ^ 2 - 1 < 0 := by
  have hGp_sq : 0 < (Real.Gamma (p + 1)) ^ 2 :=
    sq_pos_of_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2p1_neg : 2 * p + 1 < 0 := by linarith
  have hG_add := Real.Gamma_add_one h2p1_neg.ne
  have hG_succ_pos : 0 < Real.Gamma ((2 * p + 1) + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG2p1_neg : Real.Gamma (2 * p + 1) < 0 := by
    by_contra! hnonneg
    have hmul_nonpos : (2 * p + 1) * Real.Gamma (2 * p + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h2p1_neg.le hnonneg
    linarith
  have hdiv_neg : Real.Gamma (2 * p + 1) / (Real.Gamma (p + 1)) ^ 2 < 0 :=
    div_neg_of_neg_of_pos hG2p1_neg hGp_sq
  linarith

end VarianceFactor

/-! ### 2. Upper Log-Survival Spacing Powers: Rényi Law, Markov/Chebyshev Bounds, LLN, and CLT -/

section UpperLogSurvivalSpacings

/-- The tuple of the `k` upper log-survival spacings
`i ↦ -Real.log (1 - F₀ (upperOrderStats X n k ω i)) +
  Real.log (1 - F₀ (thresholdOrderStat X n k ω))` for `i : Fin k`. -/
noncomputable def upperLogSurvivalSpacings {Ω : Type*} (F₀ : ℝ → ℝ) (X : ℕ → Ω → ℝ) (n k : ℕ)
    (ω : Ω) (i : Fin k) : ℝ :=
  -Real.log (1 - F₀ (upperOrderStats X n k ω i)) +
    Real.log (1 - F₀ (thresholdOrderStat X n k ω))

/-- Function-level unfolding of `ProbabilityTheory.upperLogSurvivalSpacings`. -/
theorem upperLogSurvivalSpacings_def {Ω : Type*} (F₀ : ℝ → ℝ) (X : ℕ → Ω → ℝ) (n k : ℕ) :
    upperLogSurvivalSpacings F₀ X n k = fun ω (i : Fin k) ↦
      -Real.log (1 - F₀ (upperOrderStats X n k ω i)) +
        Real.log (1 - F₀ (thresholdOrderStat X n k ω)) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.upperLogSurvivalSpacings`. -/
@[simp, grind =]
theorem upperLogSurvivalSpacings_apply {Ω : Type*} (F₀ : ℝ → ℝ) (X : ℕ → Ω → ℝ) (n k : ℕ)
    (ω : Ω) (i : Fin k) :
    upperLogSurvivalSpacings F₀ X n k ω i =
      -Real.log (1 - F₀ (upperOrderStats X n k ω i)) +
        Real.log (1 - F₀ (thresholdOrderStat X n k ω)) :=
  (rfl)

/-- Measurability of `upperLogSurvivalSpacings F₀ X n k` when `F₀` and each `X j` are measurable.
-/
@[fun_prop]
theorem measurable_upperLogSurvivalSpacings {Ω : Type*} [MeasurableSpace Ω] {F₀ : ℝ → ℝ}
    (hF₀ : Measurable F₀) {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (n k : ℕ) :
    Measurable (upperLogSurvivalSpacings F₀ X n k) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [upperLogSurvivalSpacings_apply]
  exact ((Real.measurable_log.comp (measurable_const.sub
    (hF₀.comp ((measurable_pi_apply i).comp (measurable_upperOrderStats hX n k))))).neg).add
    (Real.measurable_log.comp (measurable_const.sub
      (hF₀.comp (measurable_thresholdOrderStat hX n k))))

/-- Almost-sure positivity of every entry of `upperLogSurvivalSpacings (cdf (P.map (X 0))) X n k`
for i.i.d. real random variables `X` with continuous common CDF and `k < n`. -/
theorem ae_pos_upperLogSurvivalSpacings
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ} (hkn : k < n) :
    ∀ᵐ ω ∂P, ∀ i : Fin k, 0 < upperLogSurvivalSpacings (cdf (P.map (X 0))) X n k ω i := by
  have hsp := hasLaw_upperLogSurvivalSpacings hindep hident hmeas hcont hkn
  have hsp' :
      HasLaw (upperLogSurvivalSpacings (cdf (P.map (X 0))) X n k)
        ((Measure.pi fun _ : Fin k ↦ expMeasure 1).map (sortTuple k)) P := by
    simpa only [upperLogSurvivalSpacings_def] using hsp
  have hS : MeasurableSet {v : Fin k → ℝ | ∀ i : Fin k, 0 < v i} := by
    rw [show {v : Fin k → ℝ | ∀ i : Fin k, 0 < v i} = ⋂ i : Fin k, {v : Fin k → ℝ | 0 < v i} by
      ext v; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
  refine (hsp'.ae_iff hS.mem).mpr ?_
  refine (ae_map_iff (measurable_sortTuple k).aemeasurable hS).mpr ?_
  let ρ : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ expMeasure 1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hae_pi : ∀ᵐ z ∂ρ, ∀ j : Fin k, 0 < z j :=
    ae_all_iff.mpr fun j ↦ (Measure.tendsto_eval_ae_ae (i := j)).eventually (ae_pos_expMeasure 1)
  filter_upwards [hae_pi] with z hz i
  rw [sortTuple_apply, TauCeti.orderStatistic_def]
  exact hz (Tuple.sort z i)

/-- **Exact Rényi law for sums of powers of upper log-survival spacings**: for i.i.d. real random
variables `X` with continuous common CDF `F = cdf (P.map (X 0))`, `k < n`, and any `q : ℝ`,
`∑ i : Fin k, (upperLogSurvivalSpacings F X n k ω i) ^ q` has the same law as
`∑ i : Fin k, (z i) ^ q` under `k` i.i.d. `expMeasure 1` draws. -/
theorem hasLaw_sum_rpow_upperLogSurvivalSpacings
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ} (hkn : k < n) (q : ℝ) :
    HasLaw
      (fun ω ↦ ∑ i : Fin k, (upperLogSurvivalSpacings (cdf (P.map (X 0))) X n k ω i) ^ q)
      ((Measure.pi fun _ : Fin k ↦ expMeasure 1).map (fun z ↦ ∑ i : Fin k, (z i) ^ q)) P := by
  have hsp :
      HasLaw (upperLogSurvivalSpacings (cdf (P.map (X 0))) X n k)
        ((Measure.pi fun _ : Fin k ↦ expMeasure 1).map (sortTuple k)) P := by
    simpa only [upperLogSurvivalSpacings_def] using
      hasLaw_upperLogSurvivalSpacings hindep hident hmeas hcont hkn
  let S : (Fin k → ℝ) → ℝ := fun z ↦ ∑ i : Fin k, (z i) ^ q
  have hS_meas : Measurable S :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const q
  have hcomp_eq : S ∘ sortTuple k = S := by
    funext z
    simp only [Function.comp_apply, S, sortTuple_apply, TauCeti.orderStatistic_def]
    exact Equiv.sum_comp (Tuple.sort z) (fun i ↦ (z i) ^ q)
  have hpush := (hasLaw_map hS_meas.aemeasurable).comp hsp
  rwa [Measure.map_map hS_meas (measurable_sortTuple k), hcomp_eq] at hpush

private lemma integrable_avg_rpow_pi_expMeasure (k : ℕ) {q : ℝ} (hq : -1 < q) :
    Integrable (fun z : Fin k → ℝ ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, (z i) ^ q)
      (Measure.pi fun _ : Fin k ↦ expMeasure 1) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h1 : Integrable (fun x : ℝ ↦ x ^ q) (expMeasure 1) :=
    (integrable_rpow_expMeasure_iff one_pos q).mpr hq
  refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul (k : ℝ)⁻¹
  exact (measurePreserving_eval (fun _ : Fin k ↦ expMeasure 1) i).integrable_comp_of_integrable h1

private lemma integral_avg_rpow_pi_expMeasure {k : ℕ} (hk0 : 0 < k) {q : ℝ} (hq : -1 < q) :
    ∫ z : Fin k → ℝ, (k : ℝ)⁻¹ * ∑ i : Fin k, (z i) ^ q
        ∂(Measure.pi fun _ : Fin k ↦ expMeasure 1) =
      Real.Gamma (q + 1) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let ρ : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ expMeasure 1
  have h1 : Integrable (fun x : ℝ ↦ x ^ q) (expMeasure 1) :=
    (integrable_rpow_expMeasure_iff one_pos q).mpr hq
  have hmp (i : Fin k) := measurePreserving_eval (fun _ : Fin k ↦ expMeasure 1) i
  have hi (i : Fin k) : Integrable (fun z : Fin k → ℝ ↦ (z i) ^ q) ρ :=
    (hmp i).integrable_comp_of_integrable h1
  have hint_i (i : Fin k) : ∫ z : Fin k → ℝ, (z i) ^ q ∂ρ = Real.Gamma (q + 1) := by
    change ∫ z : Fin k → ℝ, (fun x : ℝ ↦ x ^ q) (Function.eval i z) ∂ρ = Real.Gamma (q + 1)
    rw [← integral_map (hmp i).measurable.aemeasurable
        (measurable_id'.pow_const q).aestronglyMeasurable,
      (hmp i).map_eq, integral_rpow_expMeasure one_pos hq, Real.one_rpow, div_one, add_comm 1 q]
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ ↦ hi i)]
  simp_rw [hint_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]

private lemma hasLaw_avg_rpow_upperLogSurvivalSpacings
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ} (hkn : k < n) (q : ℝ) :
    HasLaw
      (fun ω ↦ (k : ℝ)⁻¹ *
        ∑ i : Fin k, (upperLogSurvivalSpacings (cdf (P.map (X 0))) X n k ω i) ^ q)
      ((Measure.pi fun _ : Fin k ↦ expMeasure 1).map
        (fun z ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, (z i) ^ q)) P := by
  have hlaw := hasLaw_sum_rpow_upperLogSurvivalSpacings hindep hident hmeas hcont hkn q
  have hsum_meas : Measurable (fun z : Fin k → ℝ ↦ ∑ i : Fin k, (z i) ^ q) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const q
  have hmul := (hasLaw_map (measurable_const_mul (k : ℝ)⁻¹).aemeasurable).comp hlaw
  rwa [Measure.map_map (measurable_const_mul (k : ℝ)⁻¹) hsum_meas] at hmul

/-- **Markov tail bound for averages of upper log-survival spacing powers** (for all `q > -1`):
for i.i.d. `X` with continuous common CDF `F = cdf (P.map (X 0))`, `0 < k < n`, `-1 < q`, and
`0 < M`,
`P.real {ω | M ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, (upperLogSurvivalSpacings F X n k ω i) ^ q} ≤
  Real.Gamma (q + 1) / M`. -/
theorem measureReal_avg_rpow_upperLogSurvivalSpacings_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    {q M : ℝ} (hq : -1 < q) (hM : 0 < M) :
    P.real {ω | M ≤ (k : ℝ)⁻¹ *
        ∑ i : Fin k, (upperLogSurvivalSpacings (cdf (P.map (X 0))) X n k ω i) ^ q} ≤
      Real.Gamma (q + 1) / M := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let ρ : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ expMeasure 1
  let f : (Fin k → ℝ) → ℝ := fun z ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, (z i) ^ q
  have havg_law := hasLaw_avg_rpow_upperLogSurvivalSpacings hindep hident hmeas hcont hkn q
  have hf_meas : Measurable f :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).pow_const q)
  have hSet_meas : MeasurableSet {y : ℝ | M ≤ y} := measurableSet_Ici
  have heq_prob :
      P.real {ω | M ≤ (k : ℝ)⁻¹ *
          ∑ i : Fin k, (upperLogSurvivalSpacings (cdf (P.map (X 0))) X n k ω i) ^ q} =
        ρ.real {z | M ≤ f z} := by
    have h1 := havg_law.measureReal_eq hSet_meas
    rw [map_measureReal_apply hf_meas hSet_meas] at h1
    exact h1
  have hf_nn : 0 ≤ᵐ[ρ] f := by
    have hae_pi : ∀ᵐ z ∂ρ, ∀ i : Fin k, 0 < z i :=
      ae_all_iff.mpr fun i ↦ (Measure.tendsto_eval_ae_ae (i := i)).eventually (ae_pos_expMeasure 1)
    filter_upwards [hae_pi] with z hz
    dsimp only [Pi.zero_apply, f]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (hz i) q).le)
  have hmarkov :=
    mul_meas_ge_le_integral_of_nonneg hf_nn (integrable_avg_rpow_pi_expMeasure k hq) M
  rw [integral_avg_rpow_pi_expMeasure hk0 hq] at hmarkov
  rw [heq_prob, le_div_iff₀ hM, mul_comm]
  exact hmarkov

/-- **Chebyshev tail bound for averages of upper log-survival spacing powers** (for `q > -1 / 2`):
for i.i.d. `X` with continuous common CDF `F = cdf (P.map (X 0))`, `0 < k < n`, `-(1 / 2 : ℝ) < q`,
and `0 < ε`,
`P.real {ω | ε ≤ |(k : ℝ)⁻¹ * ∑ i : Fin k, (upperLogSurvivalSpacings F X n k ω i) ^ q -
  Real.Gamma (q + 1)|} ≤ (Real.Gamma (2 * q + 1) - (Real.Gamma (q + 1)) ^ 2) / ((k : ℝ) * ε ^ 2)`.
-/
theorem measureReal_abs_avg_rpow_upperLogSurvivalSpacings_sub_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    {q ε : ℝ} (hq : -(1 / 2 : ℝ) < q) (hε : 0 < ε) :
    P.real {ω | ε ≤ |(k : ℝ)⁻¹ *
        (∑ i : Fin k, (upperLogSurvivalSpacings (cdf (P.map (X 0))) X n k ω i) ^ q) -
        Real.Gamma (q + 1)|} ≤
      (Real.Gamma (2 * q + 1) - (Real.Gamma (q + 1)) ^ 2) / ((k : ℝ) * ε ^ 2) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let ρ : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ expMeasure 1
  let f : (Fin k → ℝ) → ℝ := fun z ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, (z i) ^ q
  have havg_law := hasLaw_avg_rpow_upperLogSurvivalSpacings hindep hident hmeas hcont hkn q
  have hf_meas : Measurable f :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).pow_const q)
  have hSet_meas : MeasurableSet {y : ℝ | ε ≤ |y - Real.Gamma (q + 1)|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
  have heq_prob :
      P.real {ω | ε ≤ |(k : ℝ)⁻¹ *
          (∑ i : Fin k, (upperLogSurvivalSpacings (cdf (P.map (X 0))) X n k ω i) ^ q) -
          Real.Gamma (q + 1)|} =
        ρ.real {z | ε ≤ |f z - Real.Gamma (q + 1)|} := by
    have h1 := havg_law.measureReal_eq hSet_meas
    rw [map_measureReal_apply hf_meas hSet_meas] at h1
    exact h1
  have hmem_single : MemLp (fun x : ℝ ↦ x ^ q) 2 (expMeasure 1) := memLp_rpow_expMeasure_one hq
  have hmem_coord (i : Fin k) : MemLp (fun z : Fin k → ℝ ↦ (z i) ^ q) 2 ρ :=
    hmem_single.comp_measurePreserving (measurePreserving_eval (fun _ : Fin k ↦ expMeasure 1) i)
  have hmem_f : MemLp f 2 ρ := (memLp_finsetSum Finset.univ fun i _ ↦ hmem_coord i).const_mul _
  have hmean_f : ρ[f] = Real.Gamma (q + 1) := integral_avg_rpow_pi_expMeasure hk0 (by linarith)
  have hvar_sum :
      Var[∑ i : Fin k, fun z : Fin k → ℝ ↦ (z i) ^ q; ρ] =
        (k : ℝ) * (Real.Gamma (2 * q + 1) - (Real.Gamma (q + 1)) ^ 2) := by
    rw [variance_sum_pi (fun _ : Fin k ↦ hmem_single)]
    simp_rw [variance_rpow_expMeasure_one hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hvar_f : Var[f; ρ] = (Real.Gamma (2 * q + 1) - (Real.Gamma (q + 1)) ^ 2) / (k : ℝ) := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
    have hf_eq : f = fun z : Fin k → ℝ ↦
        (k : ℝ)⁻¹ * (∑ i : Fin k, fun z : Fin k → ℝ ↦ (z i) ^ q) z := by
      ext z; simp [f]
    rw [hf_eq, variance_const_mul, hvar_sum]
    field_simp [hk_ne]
  have hcheb := meas_ge_le_variance_div_sq hmem_f hε
  rw [hmean_f, hvar_f, div_div] at hcheb
  rw [heq_prob, measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg
      (by
        rw [← variance_rpow_expMeasure_one hq]
        exact variance_nonneg _ _)
      (by positivity)))

/-- **Weak law of large numbers for upper log-survival spacing powers**: for `-(1 / 2 : ℝ) < q`,
`0 < k m < n m` eventually, `k m → ∞`, and `0 < ε`, the empirical mean
`(k m)⁻¹ * ∑ i : Fin (k m), (upperLogSurvivalSpacings (cdf (P.map (X 0))) X (n m) (k m) ω i) ^ q`
converges in `P`-probability to `Real.Gamma (q + 1)`. -/
theorem tendsto_prob_avg_rpow_upperLogSurvivalSpacings
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ → ℕ}
    (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m)
    (hk_top : Tendsto k atTop atTop) {q ε : ℝ} (hq : -(1 / 2 : ℝ) < q) (hε : 0 < ε) :
    Tendsto (fun m ↦ P.real {ω | ε ≤ |(k m : ℝ)⁻¹ *
        (∑ i : Fin (k m),
          (upperLogSurvivalSpacings (cdf (P.map (X 0))) X (n m) (k m) ω i) ^ q) -
        Real.Gamma (q + 1)|})
      atTop (𝓝 0) := by
  have hden_top : Tendsto (fun m ↦ (k m : ℝ) * ε ^ 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hk_top).atTop_mul_const (sq_pos_of_pos hε)
  have hrhs_zero :
      Tendsto (fun m ↦ (Real.Gamma (2 * q + 1) - (Real.Gamma (q + 1)) ^ 2) / ((k m : ℝ) * ε ^ 2))
        atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden_top
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hrhs_zero
  filter_upwards [hkn] with m hm
  exact measureReal_abs_avg_rpow_upperLogSurvivalSpacings_sub_ge_le
    hindep hident hmeas hcont hm.1 hm.2 hq hε

/-- **Central limit theorem for upper log-survival spacing powers**: for i.i.d. real random
variables `X` with continuous common CDF `F = cdf (P.map (X 0))`, `-(1 / 2 : ℝ) < p` with
`p ≠ 0`, `0 < k m < n m` eventually, `k m → ∞`, and `HasLaw Z (gaussianReal 0 1) P'`, the
normalized empirical `p`-th spacing power average converges in distribution to `Z`. -/
theorem tendstoInDistribution_avg_rpow_upperLogSurvivalSpacings
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ → ℕ}
    (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m)
    (hk_top : Tendsto k atTop atTop) {p : ℝ} (hp : -(1 / 2 : ℝ) < p) (hp0 : p ≠ 0)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun m ω ↦ Real.sqrt (k m : ℝ) * ((k m : ℝ)⁻¹ *
        (∑ i : Fin (k m),
          (upperLogSurvivalSpacings (cdf (P.map (X 0))) X (n m) (k m) ω i) ^ p) -
        Real.Gamma (p + 1)) /
        Real.sqrt (Real.Gamma (2 * p + 1) - (Real.Gamma (p + 1)) ^ 2))
      atTop Z (fun _ ↦ P) P' := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μInf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let gp : ℝ := Real.Gamma (p + 1)
  let v : ℝ := Real.Gamma (2 * p + 1) - gp ^ 2
  have hv_pos : 0 < v := gamma_two_mul_add_one_sub_gamma_sq_pos hp hp0
  have hsqrt_v_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
  let g : ℝ → ℝ := fun x ↦ (x ^ p - gp) / Real.sqrt v
  have hg_meas : Measurable g := ((measurable_id.pow_const p).sub measurable_const).div_const _
  let ξ : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ g (ω j)
  have hξ_indep : iIndepFun ξ μInf :=
    (iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)).comp
      (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hξ_ident (j : ℕ) : IdentDistrib (ξ j) (ξ 0) μInf μInf := by
    have hj : HasLaw (fun ω : ℕ → ℝ ↦ ω j) (expMeasure 1) μInf :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) j).hasLaw
    have h0 : HasLaw (fun ω : ℕ → ℝ ↦ ω 0) (expMeasure 1) μInf :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) 0).hasLaw
    exact ⟨(hg_meas.comp (measurable_pi_apply j)).aemeasurable,
      (hg_meas.comp (measurable_pi_apply 0)).aemeasurable, by
        rw [show ξ j = g ∘ (fun ω : ℕ → ℝ ↦ ω j) from rfl,
          show ξ 0 = g ∘ (fun ω : ℕ → ℝ ↦ ω 0) from rfl,
          ← Measure.map_map hg_meas (measurable_pi_apply j),
          ← Measure.map_map hg_meas (measurable_pi_apply 0), hj.map_eq, h0.map_eq]⟩
  have h0_law : HasLaw (fun ω : ℕ → ℝ ↦ ω 0) (expMeasure 1) μInf :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) 0).hasLaw
  have hmean0 : μInf[ξ 0] = 0 := by
    have hmap : ∫ ω, ξ 0 ω ∂μInf = ∫ x, g x ∂expMeasure 1 := by
      rw [← h0_law.map_eq,
        integral_map (measurable_pi_apply 0).aemeasurable hg_meas.aestronglyMeasurable]
    have hi : Integrable (fun x : ℝ ↦ x ^ p) (expMeasure 1) :=
      (integrable_rpow_expMeasure_iff one_pos p).mpr (by linarith)
    rw [hmap]
    dsimp only [g]
    rw [integral_div, integral_sub hi (integrable_const gp), integral_const, probReal_univ,
      one_smul, integral_rpow_expMeasure one_pos (by linarith : -1 < p), Real.one_rpow, div_one,
      add_comm 1 p]
    simp [gp]
  have hsq0 : μInf[ξ 0 ^ 2] = 1 := by
    have hmap : ∫ ω, (ξ 0 ω) ^ 2 ∂μInf = ∫ x, (g x) ^ 2 ∂expMeasure 1 := by
      rw [← h0_law.map_eq, integral_map (measurable_pi_apply 0).aemeasurable
        (hg_meas.pow_const 2).aestronglyMeasurable]
    have hmean_xp : (expMeasure 1)[fun x : ℝ ↦ x ^ p] = gp := by
      change ∫ x : ℝ, x ^ p ∂expMeasure 1 = gp
      rw [integral_rpow_expMeasure one_pos (by linarith : -1 < p), Real.one_rpow, div_one,
        add_comm 1 p]
    have hvar_xp : ∫ x : ℝ, (x ^ p - gp) ^ 2 ∂expMeasure 1 = v := by
      have hvar := variance_rpow_expMeasure_one hp
      rw [variance_eq_integral (measurable_id'.pow_const p).aemeasurable, hmean_xp] at hvar
      exact hvar
    change ∫ ω, (ξ 0 ω) ^ 2 ∂μInf = 1
    rw [hmap]
    dsimp only [g]
    simp_rw [div_pow, Real.sq_sqrt hv_pos.le]
    rw [integral_div, hvar_xp, div_self hv_pos.ne']
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum hZ hmean0 hsq0 hξ_indep hξ_ident
  have hclt_k :
      TendstoInDistribution
        (fun m ω ↦ (Real.sqrt (k m : ℝ))⁻¹ * ∑ j ∈ Finset.range (k m), ξ j ω)
        atTop Z (fun _ ↦ μInf) P' :=
    ⟨fun m ↦ hclt.forall_aemeasurable (k m), hclt.aemeasurable_limit,
      hclt.tendsto.comp hk_top⟩
  have hF_meas : Measurable (cdf (P.map (X 0))) := (monotone_cdf _).measurable
  have hW_meas (m : ℕ) :
      Measurable (fun ω ↦ Real.sqrt (k m : ℝ) * ((k m : ℝ)⁻¹ *
        (∑ i : Fin (k m),
          (upperLogSurvivalSpacings (cdf (P.map (X 0))) X (n m) (k m) ω i) ^ p) - gp) /
        Real.sqrt v) := by
    have hsp_m := measurable_upperLogSurvivalSpacings hF_meas hmeas (n m) (k m)
    have hsum_m :
        Measurable (fun ω ↦ ∑ i : Fin (k m),
          (upperLogSurvivalSpacings (cdf (P.map (X 0))) X (n m) (k m) ω i) ^ p) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp hsp_m).pow_const p
    exact (measurable_const.mul ((measurable_const.mul hsum_m).sub measurable_const)).div_const _
  refine ⟨fun m ↦ (hW_meas m).aemeasurable, hZ.aemeasurable, ?_⟩
  refine hclt_k.tendsto.congr' ?_
  filter_upwards [hkn] with m hm
  refine ProbabilityMeasure.toMeasure_injective ?_
  dsimp only [ProbabilityMeasure.coe_mk]
  have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hm.1
  have hsk_pos : 0 < Real.sqrt (k m : ℝ) := Real.sqrt_pos.mpr hk_pos
  let φ : ℝ → ℝ := fun y ↦ Real.sqrt (k m : ℝ) * ((k m : ℝ)⁻¹ * y - gp) / Real.sqrt v
  have hφ_meas : Measurable φ :=
    (measurable_const.mul ((measurable_const.mul measurable_id).sub measurable_const)).div_const _
  have hsum_meas : Measurable (fun z : Fin (k m) → ℝ ↦ ∑ i : Fin (k m), (z i) ^ p) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const p
  have hlaw_P :
      P.map (fun ω ↦ Real.sqrt (k m : ℝ) * ((k m : ℝ)⁻¹ *
        (∑ i : Fin (k m),
          (upperLogSurvivalSpacings (cdf (P.map (X 0))) X (n m) (k m) ω i) ^ p) - gp) /
        Real.sqrt v) =
        ((Measure.pi fun _ : Fin (k m) ↦ expMeasure 1).map
          (fun z ↦ ∑ i : Fin (k m), (z i) ^ p)).map φ := by
    have hsum_P := hasLaw_sum_rpow_upperLogSurvivalSpacings hindep hident hmeas hcont hm.2 p
    have hsp_m := measurable_upperLogSurvivalSpacings hF_meas hmeas (n m) (k m)
    have hsum_ω :
        Measurable (fun ω ↦ ∑ i : Fin (k m),
          (upperLogSurvivalSpacings (cdf (P.map (X 0))) X (n m) (k m) ω i) ^ p) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp hsp_m).pow_const p
    rw [show (fun ω ↦ Real.sqrt (k m : ℝ) * ((k m : ℝ)⁻¹ *
        (∑ i : Fin (k m),
          (upperLogSurvivalSpacings (cdf (P.map (X 0))) X (n m) (k m) ω i) ^ p) - gp) /
        Real.sqrt v) =
        φ ∘ (fun ω ↦ ∑ i : Fin (k m),
          (upperLogSurvivalSpacings (cdf (P.map (X 0))) X (n m) (k m) ω i) ^ p) from rfl,
      ← Measure.map_map hφ_meas hsum_ω, hsum_P.map_eq]
  have hlaw_inf :
      μInf.map (fun ω ↦ (Real.sqrt (k m : ℝ))⁻¹ * ∑ j ∈ Finset.range (k m), ξ j ω) =
        ((Measure.pi fun _ : Fin (k m) ↦ expMeasure 1).map
          (fun z ↦ ∑ i : Fin (k m), (z i) ^ p)).map φ := by
    have hpi :
        HasLaw (fun ω (j : Fin (k m)) ↦ ω j)
          (Measure.pi fun _ : Fin (k m) ↦ expMeasure 1) μInf :=
      ((iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)).precomp
        Fin.val_injective).hasLaw_pi fun j ↦
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) j).hasLaw
    have hproj_m : Measurable (fun (ω : ℕ → ℝ) (j : Fin (k m)) ↦ ω (j : ℕ)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j : ℕ)
    have hsum_inf :
        μInf.map (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range (k m), (ω j) ^ p) =
          (Measure.pi fun _ : Fin (k m) ↦ expMeasure 1).map
            (fun z ↦ ∑ i : Fin (k m), (z i) ^ p) := by
      have hsum_eq :
          (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range (k m), (ω j) ^ p) =
            (fun z : Fin (k m) → ℝ ↦ ∑ i : Fin (k m), (z i) ^ p) ∘
              fun ω (j : Fin (k m)) ↦ ω j := by
        funext ω
        exact (Fin.sum_univ_eq_sum_range (fun j ↦ (ω j) ^ p) (k m)).symm
      rw [hsum_eq, ← Measure.map_map hsum_meas hproj_m, hpi.map_eq]
    have hfun_eq :
        (fun ω : ℕ → ℝ ↦ (Real.sqrt (k m : ℝ))⁻¹ * ∑ j ∈ Finset.range (k m), ξ j ω) =
          φ ∘ (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range (k m), (ω j) ^ p) := by
      funext ω
      dsimp only [Function.comp_apply, φ, ξ, g]
      have hk_ne : (k m : ℝ) ≠ 0 := hk_pos.ne'
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      field_simp [hk_ne, hsk_pos.ne', hsqrt_v_pos.ne']
      rw [Real.sq_sqrt hk_pos.le]
    have hrange_meas : Measurable (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range (k m), (ω j) ^ p) :=
      Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const p
    rw [hfun_eq, ← Measure.map_map hφ_meas hrange_meas, hsum_inf]
  exact hlaw_inf.trans hlaw_P.symm

end UpperLogSurvivalSpacings

end ProbabilityTheory

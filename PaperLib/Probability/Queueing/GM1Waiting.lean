module

public import PaperLib.Probability.Queueing.GM1Stationary
public import PaperLib.Probability.Queueing.MM1Waiting
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Probability.Distributions.AtomMixture
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Stationary Waiting-Time Distribution and Lindley Stationarity of the $G/M/1$ Queue

This module develops the stationary waiting-time probability measure, cumulative distribution
function, moments, expected sojourn (system) delay, and Lindley-recursion stationarity for the
single-server $G/M/1$ queue with general interarrival distribution $\nu$ on $[0, \infty)$ and
exponential service rate $\mu > 0$:

1. **`ProbabilityTheory.gm1WaitingMeasure`**: the zero-inflated exponential stationary waiting-time
   measure `(1 - η) δ₀ + η Exp(μ (1 - η))` defined via `mm1WaitingMeasure (gm1DecayRate ν μ * μ) μ`,
   where `η = gm1DecayRate ν μ` is the unique subcritical fixed point in `(0, 1)` of
   `η ↦ gm1LaplaceTransform ν (μ * (1 - η))`.
2. **Distribution, CDF, moments, and sojourn delay**: probability normalization, idle atom
   `1 - η` at `0`, cumulative distribution function `1 - η * exp(-μ * (1 - η) * t)` for `t ≥ 0`,
   first moment `η / (μ * (1 - η))`, variance `η * (2 - η) / (μ ^ 2 * (1 - η) ^ 2)`, moment
   generating function, expected sojourn delay `gm1MeanSystemDelay ν μ = 1 / (μ * (1 - η))`,
   and specialization to deterministic $D/M/1$ interarrival distributions `Measure.dirac (1 / lam)`.
3. **Lindley stationarity**: for mutually independent `W₀ ~ gm1WaitingMeasure ν μ`,
   `H₀ ~ expMeasure μ`, and `G₁ ~ ν` in the subcritical regime `1 < μ * ∫ t, t ∂ν`, the total
   sojourn time `W₀ + H₀` has exponential law `expMeasure (μ * (1 - η))` and the next customer's
   Lindley waiting time `max (W₀ + H₀ - G₁) 0` has the same stationary law `gm1WaitingMeasure ν μ`.

## Main declarations

- `ProbabilityTheory.gm1WaitingMeasure`
- `ProbabilityTheory.isProbabilityMeasure_gm1WaitingMeasure`
- `ProbabilityTheory.gm1WaitingMeasure_real_singleton_zero`
- `ProbabilityTheory.cdf_gm1WaitingMeasure`
- `ProbabilityTheory.integral_id_gm1WaitingMeasure`
- `ProbabilityTheory.variance_id_gm1WaitingMeasure`
- `ProbabilityTheory.gm1MeanSystemDelay`
- `ProbabilityTheory.gm1MeanSystemDelay_eq_one_div_add`
- `ProbabilityTheory.gm1MeanSystemDelay_eq_add_integral`
- `ProbabilityTheory.gm1WaitingMeasure_dirac_eq_dm1WaitingMeasure`
- `ProbabilityTheory.gm1MeanSystemDelay_dirac_eq_dm1MeanSystemDelay`
- `ProbabilityTheory.hasLaw_add_gm1WaitingMeasure_expMeasure`
- `ProbabilityTheory.gm1WaitingMeasure_lindley_hasLaw`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Topology Complex

namespace ProbabilityTheory

/-! ### 1. Stationary Waiting-Time Measure and Moments of $G/M/1$ -/

/-- Stationary waiting-time distribution of a $G/M/1$ queue with interarrival distribution `ν`
and exponential service rate `μ`, given by the zero-inflated exponential mixture
`(1 - η) δ₀ + η Exp(μ (1 - η))` where `η = gm1DecayRate ν μ`. -/
def gm1WaitingMeasure (ν : Measure ℝ) (μ : ℝ) : Measure ℝ :=
  mm1WaitingMeasure (gm1DecayRate ν μ * μ) μ

/-- Definitional unfolding of `ProbabilityTheory.gm1WaitingMeasure`. -/
theorem gm1WaitingMeasure_def (ν : Measure ℝ) (μ : ℝ) :
    gm1WaitingMeasure ν μ = mm1WaitingMeasure (gm1DecayRate ν μ * μ) μ :=
  rfl

private lemma gm1DecayRate_mul_bounds {ν : Measure ℝ} {μ : ℝ} (hμ : 0 < μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) (hint : Integrable id ν)
    (hmean : 1 < μ * ∫ t, t ∂ν) :
    0 < gm1DecayRate ν μ * μ ∧ gm1DecayRate ν μ * μ < μ := by
  obtain ⟨hpos, hlt⟩ := gm1DecayRate_mem_Ioo hμ hν hint hmean
  exact ⟨mul_pos hpos hμ, mul_lt_of_lt_one_left hμ hlt⟩

/-- In the subcritical regime (`0 < μ`, `ν` supported on `[0, ∞)` with finite mean satisfying
`1 < μ * ∫ t, t ∂ν`), `gm1WaitingMeasure ν μ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_gm1WaitingMeasure {ν : Measure ℝ} {μ : ℝ} (hμ : 0 < μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) (hint : Integrable id ν)
    (hmean : 1 < μ * ∫ t, t ∂ν) :
    IsProbabilityMeasure (gm1WaitingMeasure ν μ) := by
  obtain ⟨hr0, hrmu⟩ := gm1DecayRate_mul_bounds hμ hν hint hmean
  rw [gm1WaitingMeasure_def]
  exact isProbabilityMeasure_mm1WaitingMeasure hr0.le hrmu

/-- `gm1WaitingMeasure ν μ` assigns zero mass to the negative half-line `(-∞, 0)`. -/
theorem gm1WaitingMeasure_Iio_zero (ν : Measure ℝ) (μ : ℝ) :
    gm1WaitingMeasure ν μ (Iio 0) = 0 := by
  rw [gm1WaitingMeasure_def]
  exact mm1WaitingMeasure_Iio_zero (gm1DecayRate ν μ * μ) μ

/-- Idle probability atom `(gm1WaitingMeasure ν μ).real {0} = 1 - gm1DecayRate ν μ` in the
subcritical $G/M/1$ regime. -/
theorem gm1WaitingMeasure_real_singleton_zero {ν : Measure ℝ} {μ : ℝ} (hμ : 0 < μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) (hint : Integrable id ν)
    (hmean : 1 < μ * ∫ t, t ∂ν) :
    (gm1WaitingMeasure ν μ).real {0} = 1 - gm1DecayRate ν μ := by
  obtain ⟨hr0, hrmu⟩ := gm1DecayRate_mul_bounds hμ hν hint hmean
  rw [gm1WaitingMeasure_def, mm1WaitingMeasure_real_singleton_zero hr0.le hrmu,
    mul_div_cancel_right₀ _ hμ.ne']

/-- Closed-form cumulative distribution function of `gm1WaitingMeasure ν μ` in the subcritical
$G/M/1$ regime: `1 - η * exp(-μ * (1 - η) * t)` for `t ≥ 0` and `0` for `t < 0`. -/
theorem cdf_gm1WaitingMeasure {ν : Measure ℝ} {μ : ℝ} (hμ : 0 < μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) (hint : Integrable id ν)
    (hmean : 1 < μ * ∫ t, t ∂ν) (t : ℝ) :
    cdf (gm1WaitingMeasure ν μ) t =
      if 0 ≤ t then
        1 - gm1DecayRate ν μ * Real.exp (-(μ * (1 - gm1DecayRate ν μ)) * t)
      else 0 := by
  obtain ⟨hr0, hrmu⟩ := gm1DecayRate_mul_bounds hμ hν hint hmean
  rw [gm1WaitingMeasure_def, cdf_mm1WaitingMeasure hr0.le hrmu t,
    mul_div_cancel_right₀ _ hμ.ne']
  have hrate : μ - gm1DecayRate ν μ * μ = μ * (1 - gm1DecayRate ν μ) := by ring
  rw [hrate]

/-- Complementary cumulative distribution function `(gm1WaitingMeasure ν μ).real (Ioi t)` in
the subcritical $G/M/1$ regime. -/
theorem measureReal_Ioi_gm1WaitingMeasure {ν : Measure ℝ} {μ : ℝ} (hμ : 0 < μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) (hint : Integrable id ν)
    (hmean : 1 < μ * ∫ t, t ∂ν) (t : ℝ) :
    (gm1WaitingMeasure ν μ).real (Ioi t) =
      if 0 ≤ t then
        gm1DecayRate ν μ * Real.exp (-(μ * (1 - gm1DecayRate ν μ)) * t)
      else 1 := by
  obtain ⟨hr0, hrmu⟩ := gm1DecayRate_mul_bounds hμ hν hint hmean
  rw [gm1WaitingMeasure_def, measureReal_Ioi_mm1WaitingMeasure hr0.le hrmu t,
    mul_div_cancel_right₀ _ hμ.ne']
  have hrate : μ - gm1DecayRate ν μ * μ = μ * (1 - gm1DecayRate ν μ) := by ring
  rw [hrate]

/-- All polynomial moments `x ↦ x ^ p` are integrable under `gm1WaitingMeasure ν μ`. -/
theorem integrable_pow_gm1WaitingMeasure (ν : Measure ℝ) (μ : ℝ) (p : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ p) (gm1WaitingMeasure ν μ) := by
  rw [gm1WaitingMeasure_def]
  exact integrable_pow_mm1WaitingMeasure (gm1DecayRate ν μ * μ) μ p

/-- Closed-form `p`-th raw moment of `gm1WaitingMeasure ν μ` for `p ≥ 1`. -/
theorem integral_pow_gm1WaitingMeasure {ν : Measure ℝ} {μ : ℝ} (hμ : 0 < μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) (hint : Integrable id ν)
    (hmean : 1 < μ * ∫ t, t ∂ν) {p : ℕ} (hp : 1 ≤ p) :
    ∫ x, x ^ p ∂gm1WaitingMeasure ν μ =
      gm1DecayRate ν μ * ((Nat.factorial p : ℝ) / (μ * (1 - gm1DecayRate ν μ)) ^ p) := by
  obtain ⟨hr0, hrmu⟩ := gm1DecayRate_mul_bounds hμ hν hint hmean
  rw [gm1WaitingMeasure_def, integral_pow_mm1WaitingMeasure hr0.le hrmu hp,
    mul_div_cancel_right₀ _ hμ.ne']
  have hrate : μ - gm1DecayRate ν μ * μ = μ * (1 - gm1DecayRate ν μ) := by ring
  rw [hrate]

/-- Stationary expected waiting time `η / (μ * (1 - η))` of a subcritical $G/M/1$ queue. -/
theorem integral_id_gm1WaitingMeasure {ν : Measure ℝ} {μ : ℝ} (hμ : 0 < μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) (hint : Integrable id ν)
    (hmean : 1 < μ * ∫ t, t ∂ν) :
    ∫ x, x ∂gm1WaitingMeasure ν μ =
      gm1DecayRate ν μ / (μ * (1 - gm1DecayRate ν μ)) := by
  obtain ⟨hr0, hrmu⟩ := gm1DecayRate_mul_bounds hμ hν hint hmean
  rw [gm1WaitingMeasure_def, integral_id_mm1WaitingMeasure hr0.le hrmu]
  field_simp [hμ.ne']

/-- `id` has finite second moment (`MemLp id 2`) under `gm1WaitingMeasure ν μ`. -/
theorem memLp_id_gm1WaitingMeasure (ν : Measure ℝ) (μ : ℝ) :
    MemLp id 2 (gm1WaitingMeasure ν μ) := by
  rw [gm1WaitingMeasure_def]
  exact memLp_id_mm1WaitingMeasure (gm1DecayRate ν μ * μ) μ

/-- Stationary waiting-time variance `η * (2 - η) / (μ ^ 2 * (1 - η) ^ 2)` of a subcritical
$G/M/1$ queue. -/
theorem variance_id_gm1WaitingMeasure {ν : Measure ℝ} {μ : ℝ} (hμ : 0 < μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) (hint : Integrable id ν)
    (hmean : 1 < μ * ∫ t, t ∂ν) :
    variance id (gm1WaitingMeasure ν μ) =
      gm1DecayRate ν μ * (2 - gm1DecayRate ν μ) /
        (μ ^ 2 * (1 - gm1DecayRate ν μ) ^ 2) := by
  obtain ⟨hr0, hrmu⟩ := gm1DecayRate_mul_bounds hμ hν hint hmean
  rw [gm1WaitingMeasure_def, variance_id_mm1WaitingMeasure hr0.le hrmu]
  have h1 : 1 - gm1DecayRate ν μ ≠ 0 :=
    sub_ne_zero.mpr (gm1DecayRate_mem_Ioo hμ hν hint hmean).2.ne'
  have h2 : μ - gm1DecayRate ν μ * μ ≠ 0 := by
    have : μ - gm1DecayRate ν μ * μ = μ * (1 - gm1DecayRate ν μ) := by ring
    rw [this]
    exact mul_ne_zero hμ.ne' h1
  field_simp [hμ.ne', h1, h2]

/-- Moment generating function of `gm1WaitingMeasure ν μ` for `t < μ * (1 - η)`. -/
theorem mgf_id_gm1WaitingMeasure {ν : Measure ℝ} {μ t : ℝ} (hμ : 0 < μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) (hint : Integrable id ν)
    (hmean : 1 < μ * ∫ t, t ∂ν) (ht : t < μ * (1 - gm1DecayRate ν μ)) :
    mgf id (gm1WaitingMeasure ν μ) t =
      (1 - gm1DecayRate ν μ) +
        gm1DecayRate ν μ *
          ((μ * (1 - gm1DecayRate ν μ)) / (μ * (1 - gm1DecayRate ν μ) - t)) := by
  obtain ⟨hr0, hrmu⟩ := gm1DecayRate_mul_bounds hμ hν hint hmean
  have hrate : μ - gm1DecayRate ν μ * μ = μ * (1 - gm1DecayRate ν μ) := by ring
  have ht' : t < μ - gm1DecayRate ν μ * μ := by rwa [hrate]
  rw [gm1WaitingMeasure_def, mgf_id_mm1WaitingMeasure hr0.le hrmu ht',
    mul_div_cancel_right₀ _ hμ.ne', hrate]

/-! ### 2. Expected $G/M/1$ System Sojourn Delay and $D/M/1$ Specialization -/

/-- Expected stationary total sojourn (system) delay `1 / (μ * (1 - gm1DecayRate ν μ))` of a
$G/M/1$ queue with interarrival distribution `ν` and exponential service rate `μ`. -/
def gm1MeanSystemDelay (ν : Measure ℝ) (μ : ℝ) : ℝ :=
  1 / (μ * (1 - gm1DecayRate ν μ))

/-- Definitional unfolding of `ProbabilityTheory.gm1MeanSystemDelay`. -/
theorem gm1MeanSystemDelay_def (ν : Measure ℝ) (μ : ℝ) :
    gm1MeanSystemDelay ν μ = 1 / (μ * (1 - gm1DecayRate ν μ)) :=
  rfl

/-- Decomposition `gm1MeanSystemDelay ν μ = 1 / μ + η / (μ * (1 - η))` into mean service time
and expected stationary waiting time in the subcritical $G/M/1$ regime. -/
theorem gm1MeanSystemDelay_eq_one_div_add {ν : Measure ℝ} {μ : ℝ} (hμ : 0 < μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) (hint : Integrable id ν)
    (hmean : 1 < μ * ∫ t, t ∂ν) :
    gm1MeanSystemDelay ν μ =
      1 / μ + gm1DecayRate ν μ / (μ * (1 - gm1DecayRate ν μ)) := by
  have h1 : 1 - gm1DecayRate ν μ ≠ 0 :=
    sub_ne_zero.mpr (gm1DecayRate_mem_Ioo hμ hν hint hmean).2.ne'
  rw [gm1MeanSystemDelay_def]
  field_simp [hμ.ne', h1]
  ring

/-- Identity `gm1MeanSystemDelay ν μ = 1 / μ + ∫ x, x ∂gm1WaitingMeasure ν μ` equating expected
sojourn delay to mean service time plus expected stationary waiting time. -/
theorem gm1MeanSystemDelay_eq_add_integral {ν : Measure ℝ} {μ : ℝ} (hμ : 0 < μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) (hint : Integrable id ν)
    (hmean : 1 < μ * ∫ t, t ∂ν) :
    gm1MeanSystemDelay ν μ = 1 / μ + ∫ x, x ∂gm1WaitingMeasure ν μ := by
  rw [gm1MeanSystemDelay_eq_one_div_add hμ hν hint hmean,
    integral_id_gm1WaitingMeasure hμ hν hint hmean]

/-- Specialization of `gm1WaitingMeasure` to deterministic interarrival periods
`Measure.dirac (1 / lam)` coincides with `dm1WaitingMeasure lam μ`. -/
theorem gm1WaitingMeasure_dirac_eq_dm1WaitingMeasure {lam μ : ℝ}
    (hlam : 0 < lam) (hmu : lam < μ) :
    gm1WaitingMeasure (Measure.dirac (1 / lam)) μ = dm1WaitingMeasure lam μ := by
  rw [gm1WaitingMeasure_def, dm1WaitingMeasure_def, dm1DecayRate_eq_gm1DecayRate hlam hmu]

/-- Specialization of `gm1MeanSystemDelay` to deterministic interarrival periods
`Measure.dirac (1 / lam)` coincides with `dm1MeanSystemDelay lam μ`. -/
theorem gm1MeanSystemDelay_dirac_eq_dm1MeanSystemDelay {lam μ : ℝ}
    (hlam : 0 < lam) (hmu : lam < μ) :
    gm1MeanSystemDelay (Measure.dirac (1 / lam)) μ = dm1MeanSystemDelay lam μ := by
  rw [gm1MeanSystemDelay_def, dm1MeanSystemDelay_def, dm1DecayRate_eq_gm1DecayRate hlam hmu]

/-! ### 3. Lindley Recursion Stationarity for $G/M/1$ Queues -/

/-- If `W₀ ~ gm1WaitingMeasure ν μ` and `H₀ ~ expMeasure μ` are independent on `(Ω, P)` in the
subcritical $G/M/1$ regime, then the customer sojourn time `W₀ + H₀` has exponential distribution
`expMeasure (μ * (1 - gm1DecayRate ν μ))`. -/
theorem hasLaw_add_gm1WaitingMeasure_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} {μ : ℝ} (hμ : 0 < μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) (hint : Integrable id ν)
    (hmean : 1 < μ * ∫ t, t ∂ν) {W₀ H₀ : Ω → ℝ}
    (hW₀_meas : Measurable W₀) (hH₀_meas : Measurable H₀)
    (hW₀_law : HasLaw W₀ (gm1WaitingMeasure ν μ) P)
    (hH₀_law : HasLaw H₀ (expMeasure μ) P)
    (hIndep : IndepFun W₀ H₀ P) :
    HasLaw (fun ω ↦ W₀ ω + H₀ ω) (expMeasure (μ * (1 - gm1DecayRate ν μ))) P := by
  set η : ℝ := gm1DecayRate ν μ
  obtain ⟨hη0, hη1⟩ := gm1DecayRate_mem_Ioo hμ hν hint hmean
  have hr_pos : 0 < η * μ := mul_pos hη0 hμ
  have hr_lt : η * μ < μ := mul_lt_of_lt_one_left hμ hη1
  have hrate_pos : 0 < μ * (1 - η) := mul_pos hμ (sub_pos.mpr hη1)
  have : IsProbabilityMeasure (gm1WaitingMeasure ν μ) :=
    isProbabilityMeasure_gm1WaitingMeasure hμ hν hint hmean
  have : IsProbabilityMeasure (expMeasure μ) := isProbabilityMeasure_expMeasure hμ
  have : IsProbabilityMeasure (expMeasure (μ * (1 - η))) :=
    isProbabilityMeasure_expMeasure hrate_pos
  refine ⟨(hW₀_meas.add hH₀_meas).aemeasurable, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  have hcf_add :
      charFun (P.map (fun ω ↦ W₀ ω + H₀ ω)) t =
        charFun (P.map W₀) t * charFun (P.map H₀) t := by
    have hfun := hIndep.charFun_map_add_eq_mul hW₀_meas.aemeasurable hH₀_meas.aemeasurable
    exact congrFun hfun t
  rw [hcf_add, hW₀_law.map_eq, hH₀_law.map_eq]
  rw [gm1WaitingMeasure_def, mm1WaitingMeasure_of_nonneg_of_lt hr_pos.le hr_lt]
  have hrate_eq : μ - η * μ = μ * (1 - η) := by ring
  rw [hrate_eq,
    Measure.charFun_atomMixture (expMeasure (μ * (1 - η))) 0 (mm1IdleWeight (η * μ) μ) t]
  rw [coe_mm1IdleWeight_of_nonneg_of_le hr_pos.le hr_lt.le, mul_div_cancel_right₀ _ hμ.ne']
  rw [charFun_expMeasure hrate_pos t, charFun_expMeasure hμ t]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]
  have hsub1 : (1 : ℂ) - (1 - (η : ℂ)) = (η : ℂ) := by ring
  rw [hsub1]
  set z₁ : ℂ := (μ : ℂ) * (1 - (η : ℂ)) - Complex.I * (t : ℂ)
  set z₂ : ℂ := (μ : ℂ) - Complex.I * (t : ℂ)
  have hz₁ : z₁ ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    simp only [z₁, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, Complex.one_re,
      Complex.zero_re] at hre
    linarith
  have hz₂ : z₂ ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    simp only [z₂, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, Complex.zero_re] at hre
    linarith
  change ((1 - (η : ℂ)) + (η : ℂ) * ((μ : ℂ) * (1 - (η : ℂ)) / z₁)) * ((μ : ℂ) / z₂) =
    (μ : ℂ) * (1 - (η : ℂ)) / z₁
  have h1 : z₁ * z₁⁻¹ = 1 := mul_inv_cancel₀ hz₁
  have h2 : z₂ * z₂⁻¹ = 1 := mul_inv_cancel₀ hz₂
  have hz12 : z₁ + (η : ℂ) * (μ : ℂ) = z₂ := by
    simp only [z₁, z₂]
    ring
  calc ((1 - (η : ℂ)) + (η : ℂ) * ((μ : ℂ) * (1 - (η : ℂ)) * z₁⁻¹)) * ((μ : ℂ) * z₂⁻¹)
      = ((1 - (η : ℂ)) * (z₁ * z₁⁻¹) +
          (η : ℂ) * ((μ : ℂ) * (1 - (η : ℂ)) * z₁⁻¹)) * ((μ : ℂ) * z₂⁻¹) := by rw [h1, mul_one]
    _ = ((1 - (η : ℂ)) * (z₁ + (η : ℂ) * (μ : ℂ)) * z₁⁻¹) * ((μ : ℂ) * z₂⁻¹) := by ring
    _ = ((1 - (η : ℂ)) * z₂ * z₁⁻¹) * ((μ : ℂ) * z₂⁻¹) := by rw [hz12]
    _ = ((μ : ℂ) * (1 - (η : ℂ)) * z₁⁻¹) * (z₂ * z₂⁻¹) := by ring
    _ = (μ : ℂ) * (1 - (η : ℂ)) * z₁⁻¹ := by rw [h2, mul_one]

/-- Stationarity of `gm1WaitingMeasure ν μ` under the $G/M/1$ Lindley recursion: if `W₀` has
stationary law `gm1WaitingMeasure ν μ`, `H₀` has service law `expMeasure μ`, and `G₁` has
interarrival law `ν` with `W₀`, `H₀`, and `G₁` mutually independent, then the next customer's
waiting time `W₁ = max (W₀ + H₀ - G₁) 0` also has law `gm1WaitingMeasure ν μ`. -/
theorem gm1WaitingMeasure_lindley_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} {μ : ℝ} (hμ : 0 < μ)
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) (hint : Integrable id ν)
    (hmean : 1 < μ * ∫ t, t ∂ν) {W₀ H₀ G₁ : Ω → ℝ}
    (hW₀_meas : Measurable W₀) (hH₀_meas : Measurable H₀) (hG₁_meas : Measurable G₁)
    (hW₀_law : HasLaw W₀ (gm1WaitingMeasure ν μ) P)
    (hH₀_law : HasLaw H₀ (expMeasure μ) P)
    (hG₁_law : HasLaw G₁ ν P)
    (hWH_indep : IndepFun W₀ H₀ P)
    (hWHG_indep : IndepFun (fun ω ↦ (W₀ ω, H₀ ω)) G₁ P) :
    HasLaw (fun ω ↦ max (W₀ ω + H₀ ω - G₁ ω) 0) (gm1WaitingMeasure ν μ) P := by
  set η : ℝ := gm1DecayRate ν μ
  obtain ⟨hη0, hη1⟩ := gm1DecayRate_mem_Ioo hμ hν hint hmean
  have hrate_pos : 0 < μ * (1 - η) := mul_pos hμ (sub_pos.mpr hη1)
  let S : Ω → ℝ := fun ω ↦ W₀ ω + H₀ ω
  have hS_meas : Measurable S := hW₀_meas.add hH₀_meas
  have hS_law : HasLaw S (expMeasure (μ * (1 - η))) P :=
    hasLaw_add_gm1WaitingMeasure_expMeasure hμ hν hint hmean hW₀_meas hH₀_meas
      hW₀_law hH₀_law hWH_indep
  have hSG_indep : IndepFun S G₁ P :=
    hWHG_indep.comp (measurable_fst.add measurable_snd) measurable_id
  have hW₁_meas : Measurable (fun ω ↦ max (S ω - G₁ ω) 0) :=
    (hS_meas.sub hG₁_meas).max measurable_const
  have hgm1_prob : IsProbabilityMeasure (gm1WaitingMeasure ν μ) :=
    isProbabilityMeasure_gm1WaitingMeasure hμ hν hint hmean
  have hexp_prob : IsProbabilityMeasure (expMeasure (μ * (1 - η))) :=
    isProbabilityMeasure_expMeasure hrate_pos
  have hIoi : ∀ t : ℝ,
      (P.map (fun ω ↦ max (S ω - G₁ ω) 0)) (Ioi t) =
        gm1WaitingMeasure ν μ (Ioi t) := by
    intro t
    rw [Measure.map_apply hW₁_meas measurableSet_Ioi]
    have hpre : (fun ω ↦ max (S ω - G₁ ω) 0) ⁻¹' Ioi t =
        {ω | t < max (S ω - G₁ ω) 0} := rfl
    rw [hpre]
    rcases lt_or_ge t 0 with ht | ht
    · have huniv : {ω | t < max (S ω - G₁ ω) 0} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, mem_univ, iff_true]
        exact lt_of_lt_of_le ht (le_max_right _ _)
      rw [huniv, measure_univ]
      have hIio : gm1WaitingMeasure ν μ (Iic t) = 0 :=
        measure_mono_null (fun x (hx : x ≤ t) ↦ lt_of_le_of_lt hx ht)
          (gm1WaitingMeasure_Iio_zero ν μ)
      have hcomp := measure_compl (measurableSet_Iic (a := t))
        (measure_ne_top (gm1WaitingMeasure ν μ) (Iic t))
      rw [Set.compl_Iic, measure_univ, hIio, tsub_zero] at hcomp
      exact hcomp.symm
    · have hset : {ω | t < max (S ω - G₁ ω) 0} =
          {ω | G₁ ω + t < S ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq, lt_max_iff]
        constructor
        · intro h
          rcases h with h1 | h2
          · linarith
          · exact False.elim (not_lt.mpr ht h2)
        · intro h
          exact Or.inl (by linarith)
      rw [hset]
      have hprod_map :
          P.map (fun ω ↦ (S ω, G₁ ω)) =
            (expMeasure (μ * (1 - η))).prod ν := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map
          hS_meas.aemeasurable hG₁_meas.aemeasurable).mp hSG_indep,
          hS_law.map_eq, hG₁_law.map_eq]
      let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 + t < p.1}
      have hE_meas : MeasurableSet E :=
        measurableSet_lt (measurable_snd.add measurable_const) measurable_fst
      have hmapE :
          P {ω | G₁ ω + t < S ω} = ((expMeasure (μ * (1 - η))).prod ν) E := by
        have hpreE : (fun ω ↦ (S ω, G₁ ω)) ⁻¹' E =
            {ω | G₁ ω + t < S ω} := rfl
        rw [← hpreE, ← Measure.map_apply (hS_meas.prodMk hG₁_meas) hE_meas,
          hprod_map]
      rw [hmapE, Measure.prod_apply_symm hE_meas]
      have hpre_slice : ∀ g : ℝ, (fun x : ℝ ↦ (x, g)) ⁻¹' E = Ioi (g + t) := fun _ ↦ rfl
      simp_rw [hpre_slice]
      have hae :
          (fun g : ℝ ↦ expMeasure (μ * (1 - η)) (Ioi (g + t))) =ᵐ[ν]
            fun g : ℝ ↦ ENNReal.ofReal (Real.exp (-(μ * (1 - η)) * t)) *
              ENNReal.ofReal (Real.exp (-(μ * (1 - η)) * g)) := by
        have hnonneg : ∀ᵐ g ∂ν, 0 ≤ g := by
          rw [ae_iff]
          convert hν using 2
          ext g
          simp
        filter_upwards [hnonneg] with g hg
        have hgt : 0 ≤ g + t := add_nonneg hg ht
        have hexp_ioi :
            expMeasure (μ * (1 - η)) (Ioi (g + t)) =
              ENNReal.ofReal (Real.exp (-(μ * (1 - η) * (g + t)))) := by
          simpa [hgt] using measure_Ioi_expMeasure hrate_pos (g + t)
        rw [hexp_ioi]
        have hexp :
            Real.exp (-(μ * (1 - η) * (g + t))) =
              Real.exp (-(μ * (1 - η)) * t) * Real.exp (-(μ * (1 - η)) * g) := by
          rw [← Real.exp_add]
          ring_nf
        rw [hexp, ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [lintegral_congr_ae hae]
      have hmeas_integrand :
          Measurable (fun g : ℝ ↦ ENNReal.ofReal (Real.exp (-(μ * (1 - η)) * g))) := by
        fun_prop
      rw [lintegral_const_mul _ hmeas_integrand]
      have hint_exp : Integrable (fun g : ℝ ↦ Real.exp (-(μ * (1 - η)) * g)) ν := by
        refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
        have hnonneg : ∀ᵐ g ∂ν, 0 ≤ g := by
          rw [ae_iff]
          convert hν using 2
          ext g
          simp
        filter_upwards [hnonneg] with g hg
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      have hlint_eq :
          ∫⁻ g : ℝ, ENNReal.ofReal (Real.exp (-(μ * (1 - η)) * g)) ∂ν =
            ENNReal.ofReal (∫ g : ℝ, Real.exp (-(μ * (1 - η)) * g) ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal hint_exp
          (Filter.Eventually.of_forall fun g ↦ (Real.exp_pos _).le)).symm
      have hfix : ∫ g : ℝ, Real.exp (-(μ * (1 - η)) * g) ∂ν = η :=
        gm1DecayRate_spec hμ hν hint hmean
      rw [hlint_eq, hfix, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
      have hIoi_rhs :
          gm1WaitingMeasure ν μ (Ioi t) =
            ENNReal.ofReal (η * Real.exp (-(μ * (1 - η)) * t)) := by
        have hreal :
            (gm1WaitingMeasure ν μ).real (Ioi t) =
              η * Real.exp (-(μ * (1 - η)) * t) := by
          simpa [ht] using measureReal_Ioi_gm1WaitingMeasure hμ hν hint hmean t
        rw [← ofReal_measureReal (s := Ioi t), hreal]
      exact hIoi_rhs.symm
  refine ⟨hW₁_meas.aemeasurable, Measure.ext_of_Iic _ _ fun t ↦ ?_⟩
  rw [← Set.compl_Ioi,
    measure_compl measurableSet_Ioi
      (measure_ne_top (P.map (fun ω ↦ max (S ω - G₁ ω) 0)) (Ioi t)),
    measure_compl measurableSet_Ioi (measure_ne_top (gm1WaitingMeasure ν μ) (Ioi t)),
    measure_univ, measure_univ, hIoi t]

end ProbabilityTheory

end

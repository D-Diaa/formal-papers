module

public import PaperLib.Probability.LevyProcess.ParametricStable
public import PaperLib.Probability.LevyProcess.ParametricSubordinator
public import TauCeti.Probability.Moments.Tilted

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Stable.Laplace
import TauCeti.Probability.Distributions.Stable.LaplaceIntegral
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Tempered `α`-Stable Subordinators: Exponential Tilting, Fractional Moments, and PRM Realization

Theory of positive strictly `α`-stable subordinator marginals (`0 < α < 1`, `t > 0`) and their
exponentially tilted tempered `α`-stable counterparts (`λ > 0`), proved under standard Lean
axioms:

- **Positive strictly `α`-stable subordinator marginal law** (`0 < α < 1`, `t > 0`): explicit
  Zolotarev scale `(t cos(π α / 2))^{1/α}` and location `s tan(π α / 2)` parameterizing
  `TauCeti.Probability.stableMeasure α 1 s m` so that the one-sided Laplace transform equals
  `exp(-t u^α)` for `u ≥ 0`, concentrated on `(0, ∞)` with Lebesgue density
  `positiveStableSubordinatorPDFReal α t`.
- **Exponentially tilted tempered `α`-stable subordinator marginal law** (`0 < α < 1`, `λ > 0`,
  `t > 0`): Esscher tilt `(positiveStableSubordinatorMeasure α t).tilted (fun x ↦ -λ x)`, explicit
  Lebesgue density `exp(-λ x + λ^α t) * positiveStableSubordinatorPDFReal α t x`,
  moment-generating function `exp(-t ((u + λ)^α - λ^α))` for `u > -λ`, finiteness of fractional
  moments `∫ x^q` for all `q ≥ 0`, and exact large-time fractional moment asymptotics
  `(∫ x^q ∂ν_t) / (α λ^{α - 1} t)^q → 1` as `t → ∞` for `q > 0`.
- **Tempered `α`-stable subordinator process and canonical Poisson random measure realization**:
  the process predicate `IsTemperedStableSubordinator`, fractional moment asymptotics for any
  realization, and existence via the canonical driftless PRM subordinator driven by the Lévy
  measure `(α / Γ(1 - α)) exp(-λ x) x^{-(α + 1)} dx` on `(0, ∞)`.

## Main declarations

- `ProbabilityTheory.positiveStableSubordinatorScale`,
  `ProbabilityTheory.positiveStableSubordinatorLocation`,
  `ProbabilityTheory.positiveStableSubordinatorMeasure`,
  `ProbabilityTheory.positiveStableSubordinatorPDFReal`,
  `ProbabilityTheory.mgf_id_positiveStableSubordinatorMeasure_neg`,
  `ProbabilityTheory.ae_pos_positiveStableSubordinatorMeasure`,
  `ProbabilityTheory.positiveStableSubordinatorMeasure_eq_withDensity`.
- `ProbabilityTheory.temperedStableSubordinatorMeasure`,
  `ProbabilityTheory.temperedStableSubordinatorPDFReal`,
  `ProbabilityTheory.isProbabilityMeasure_temperedStableSubordinatorMeasure`,
  `ProbabilityTheory.ae_pos_temperedStableSubordinatorMeasure`,
  `ProbabilityTheory.temperedStableSubordinatorMeasure_eq_withDensity`,
  `ProbabilityTheory.mgf_id_temperedStableSubordinatorMeasure_neg`,
  `ProbabilityTheory.integrable_rpow_temperedStableSubordinatorMeasure`,
  `ProbabilityTheory.tendsto_integral_rpow_temperedStableSubordinatorMeasure_div`.
- `ProbabilityTheory.IsTemperedStableSubordinator`,
  `ProbabilityTheory.IsTemperedStableSubordinator.tendsto_integral_rpow_div`,
  `ProbabilityTheory.temperedStableSubordinatorLevyMeasure`,
  `ProbabilityTheory.temperedStableSubordinator`,
  `ProbabilityTheory.temperedStableSubordinatorLaw`,
  `ProbabilityTheory.isSubordinatorLevyMeasure_temperedStableSubordinatorLevyMeasure`,
  `ProbabilityTheory.integral_Ioi_one_sub_exp_temperedStableSubordinatorLevyMeasure`,
  `ProbabilityTheory.isTemperedStableSubordinator_temperedStableSubordinator`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory (isSubordinatorLevyMeasure_withDensity)

/-! ### Part 1: Positive Strictly `α`-Stable Subordinator Marginal Law -/

section PositiveStableMarginal

/-- Scale parameter `((t * cos(π α / 2)) ^ α⁻¹).toNNReal` of the time-`t` marginal of a driftless
positive strictly `α`-stable subordinator with Laplace exponent `u^α` (`0 < α < 1`, `t > 0`). -/
def positiveStableSubordinatorScale (α t : ℝ) : ℝ≥0 :=
  Real.toNNReal ((t * Real.cos (Real.pi * α / 2)) ^ α⁻¹)

theorem positiveStableSubordinatorScale_def (α t : ℝ) :
    positiveStableSubordinatorScale α t =
      Real.toNNReal ((t * Real.cos (Real.pi * α / 2)) ^ α⁻¹) := by rfl

/-- Location parameter `positiveStableSubordinatorScale α t * tan(π α / 2)` centering the
Zolotarev `S_α(s, 1, m)` representation so that the one-sided Laplace transform equals
`exp(-t u^α)`. -/
def positiveStableSubordinatorLocation (α t : ℝ) : ℝ :=
  (positiveStableSubordinatorScale α t : ℝ) * Real.tan (Real.pi * α / 2)

theorem positiveStableSubordinatorLocation_def (α t : ℝ) :
    positiveStableSubordinatorLocation α t =
      (positiveStableSubordinatorScale α t : ℝ) * Real.tan (Real.pi * α / 2) := by rfl

/-- Marginal probability measure at time `t` of a positive strictly `α`-stable subordinator with
Laplace exponent `u^α`. -/
def positiveStableSubordinatorMeasure (α t : ℝ) : Measure ℝ :=
  TauCeti.Probability.stableMeasure α 1
    (positiveStableSubordinatorScale α t) (positiveStableSubordinatorLocation α t)

theorem positiveStableSubordinatorMeasure_def (α t : ℝ) :
    positiveStableSubordinatorMeasure α t =
      TauCeti.Probability.stableMeasure α 1
        (positiveStableSubordinatorScale α t) (positiveStableSubordinatorLocation α t) := by rfl

/-- Real Lebesgue probability density of `positiveStableSubordinatorMeasure α t`. -/
def positiveStableSubordinatorPDFReal (α t x : ℝ) : ℝ :=
  TauCeti.Probability.stablePDFReal α 1
    (positiveStableSubordinatorScale α t) (positiveStableSubordinatorLocation α t) x

theorem positiveStableSubordinatorPDFReal_def (α t x : ℝ) :
    positiveStableSubordinatorPDFReal α t x =
      TauCeti.Probability.stablePDFReal α 1
        (positiveStableSubordinatorScale α t) (positiveStableSubordinatorLocation α t) x := by rfl

private theorem cos_pi_mul_div_two_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < Real.cos (Real.pi * α / 2) :=
  Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

private theorem coe_positiveStableSubordinatorScale {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    (positiveStableSubordinatorScale α t : ℝ) =
      (t * Real.cos (Real.pi * α / 2)) ^ α⁻¹ := by
  rw [positiveStableSubordinatorScale_def]
  exact Real.coe_toNNReal _
    (Real.rpow_nonneg (mul_pos ht (cos_pi_mul_div_two_pos hα0 hα1)).le _)

private theorem positiveStableSubordinatorScale_pos {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    0 < positiveStableSubordinatorScale α t := by
  rw [← NNReal.coe_pos, coe_positiveStableSubordinatorScale hα0 hα1 ht]
  exact Real.rpow_pos_of_pos (mul_pos ht (cos_pi_mul_div_two_pos hα0 hα1)) _

private theorem rpow_positiveStableSubordinatorScale {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    (positiveStableSubordinatorScale α t : ℝ) ^ α = t * Real.cos (Real.pi * α / 2) := by
  have htc : 0 < t * Real.cos (Real.pi * α / 2) :=
    mul_pos ht (cos_pi_mul_div_two_pos hα0 hα1)
  rw [coe_positiveStableSubordinatorScale hα0 hα1 ht, ← Real.rpow_mul htc.le,
    inv_mul_cancel₀ hα0.ne', Real.rpow_one]

private theorem isProbabilityMeasure_positiveStableSubordinatorMeasure {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsProbabilityMeasure (positiveStableSubordinatorMeasure α t) := by
  rw [positiveStableSubordinatorMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_stableMeasure
    ⟨hα0, by linarith⟩ (by norm_num) _ _

/-- **Laplace transform of the positive strictly `α`-stable subordinator marginal**: for
`0 < α < 1`, `t > 0`, and `u ≥ 0`,
`mgf id (positiveStableSubordinatorMeasure α t) (-u) = exp (-t * u ^ α)`. -/
theorem mgf_id_positiveStableSubordinatorMeasure_neg {α t u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (hu : 0 ≤ u) :
    mgf id (positiveStableSubordinatorMeasure α t) (-u) = Real.exp (-t * u ^ α) := by
  have hα_mem : α ∈ Ioo (0 : ℝ) 2 := ⟨hα0, by linarith⟩
  have hcos : 0 < Real.cos (Real.pi * α / 2) := cos_pi_mul_div_two_pos hα0 hα1
  let s : ℝ≥0 := positiveStableSubordinatorScale α t
  have hs_nn : (0 : ℝ) ≤ s := s.2
  rw [positiveStableSubordinatorMeasure_def,
    TauCeti.Probability.mgf_id_stableMeasure_eq_exp_integral hα_mem (by norm_num) s
      (positiveStableSubordinatorLocation α t) (by linarith),
    TauCeti.Probability.integral_exp_mul_sub_one_sub_mul_sin_stableLevyMeasure_of_ne_one
      hα_mem hα1.ne (by norm_num) (by nlinarith)]
  congr 1
  have habs : |(s : ℝ) * -u| = (s : ℝ) * u := by
    rw [show (s : ℝ) * -u = -((s : ℝ) * u) by ring, abs_neg, abs_of_nonneg (mul_nonneg hs_nn hu)]
  rw [positiveStableSubordinatorLocation_def, habs, Real.mul_rpow hs_nn hu,
    rpow_positiveStableSubordinatorScale hα0 hα1 ht]
  field_simp [hcos.ne']
  ring

private theorem integrable_exp_neg_mul_positiveStableSubordinatorMeasure {α t u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (hu : 0 ≤ u) :
    Integrable (fun x : ℝ ↦ Real.exp (-u * x)) (positiveStableSubordinatorMeasure α t) := by
  have hprob : IsProbabilityMeasure (positiveStableSubordinatorMeasure α t) :=
    isProbabilityMeasure_positiveStableSubordinatorMeasure hα0 hα1
  have hpos : 0 < mgf id (positiveStableSubordinatorMeasure α t) (-u) := by
    rw [mgf_id_positiveStableSubordinatorMeasure_neg hα0 hα1 ht hu]
    exact Real.exp_pos _
  simpa using mgf_pos_iff.mp hpos

/-- For `0 < α < 1` and `t > 0`, `positiveStableSubordinatorMeasure α t` is concentrated on
`(0, ∞)`. -/
theorem ae_pos_positiveStableSubordinatorMeasure {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    ∀ᵐ x ∂positiveStableSubordinatorMeasure α t, 0 < x := by
  let μ := positiveStableSubordinatorMeasure α t
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_positiveStableSubordinatorMeasure hα0 hα1
  have hle_exp (u : ℝ) (hu : 0 ≤ u) : μ.real (Iic 0) ≤ Real.exp (-t * u ^ α) := by
    have hch := measure_le_le_exp_mul_mgf (μ := μ) (X := id) 0 (t := -u) (by linarith)
      (integrable_exp_neg_mul_positiveStableSubordinatorMeasure hα0 hα1 ht hu)
    rw [mgf_id_positiveStableSubordinatorMeasure_neg hα0 hα1 ht hu] at hch
    simpa [Iic] using hch
  have hlim : Tendsto (fun u : ℝ ↦ Real.exp (-t * u ^ α)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ t * u ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα0).const_mul_atTop ht
    have h2 : Tendsto (fun u : ℝ ↦ -(t * u ^ α)) atTop atBot := tendsto_neg_atTop_atBot.comp h1
    exact (Real.tendsto_exp_atBot.comp h2).congr fun u ↦ by dsimp; ring_nf
  have hle0 : μ.real (Iic 0) ≤ 0 :=
    ge_of_tendsto hlim (eventually_ge_atTop (0 : ℝ) |>.mono hle_exp)
  have hzero : μ (Iic 0) = 0 :=
    (measureReal_eq_zero_iff (μ := μ) (s := Iic 0)).mp (le_antisymm hle0 measureReal_nonneg)
  rw [ae_iff]
  exact measure_mono_null (fun x hx ↦ not_lt.mp hx) hzero

/-- For `0 < α < 1` and `t > 0`, `positiveStableSubordinatorMeasure α t` has Lebesgue density
`positiveStableSubordinatorPDFReal α t`. -/
theorem positiveStableSubordinatorMeasure_eq_withDensity {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    positiveStableSubordinatorMeasure α t =
      volume.withDensity fun x ↦ ENNReal.ofReal (positiveStableSubordinatorPDFReal α t x) := by
  simp_rw [positiveStableSubordinatorMeasure_def, positiveStableSubordinatorPDFReal_def]
  exact TauCeti.Probability.stableMeasure_eq_withDensity_ofReal α 1
    (positiveStableSubordinatorScale_pos hα0 hα1 ht) _

end PositiveStableMarginal

/-! ### Part 2: Exponentially Tilted Tempered `α`-Stable Subordinator Marginal Law -/

section TemperedStableMarginal

/-- Marginal probability measure at time `t` of a tempered `α`-stable subordinator (`0 < α < 1`,
`lam > 0`, `t > 0`), defined as the exponential tilt of `positiveStableSubordinatorMeasure α t`
by `x ↦ -lam * x`. -/
def temperedStableSubordinatorMeasure (α lam t : ℝ) : Measure ℝ :=
  (positiveStableSubordinatorMeasure α t).tilted fun x ↦ -lam * x

theorem temperedStableSubordinatorMeasure_def (α lam t : ℝ) :
    temperedStableSubordinatorMeasure α lam t =
      (positiveStableSubordinatorMeasure α t).tilted fun x ↦ -lam * x := by rfl

/-- Real Lebesgue probability density `exp(-lam * x + lam ^ α * t) * f_{α,t}(x)` of
`temperedStableSubordinatorMeasure α lam t`. -/
def temperedStableSubordinatorPDFReal (α lam t x : ℝ) : ℝ :=
  Real.exp (-lam * x + lam ^ α * t) * positiveStableSubordinatorPDFReal α t x

theorem temperedStableSubordinatorPDFReal_def (α lam t x : ℝ) :
    temperedStableSubordinatorPDFReal α lam t x =
      Real.exp (-lam * x + lam ^ α * t) * positiveStableSubordinatorPDFReal α t x := by rfl

/-- For `0 < α < 1`, `lam > 0`, and `t > 0`, `temperedStableSubordinatorMeasure α lam t` is a
probability measure. -/
theorem isProbabilityMeasure_temperedStableSubordinatorMeasure {α lam t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (ht : 0 < t) :
    IsProbabilityMeasure (temperedStableSubordinatorMeasure α lam t) := by
  have hprob : IsProbabilityMeasure (positiveStableSubordinatorMeasure α t) :=
    isProbabilityMeasure_positiveStableSubordinatorMeasure hα0 hα1
  rw [temperedStableSubordinatorMeasure_def]
  exact isProbabilityMeasure_tilted
    (integrable_exp_neg_mul_positiveStableSubordinatorMeasure hα0 hα1 ht hlam.le)

/-- For `0 < α < 1`, `lam > 0`, and `t > 0`, `temperedStableSubordinatorMeasure α lam t` has
Lebesgue density `temperedStableSubordinatorPDFReal α lam t`. -/
theorem temperedStableSubordinatorMeasure_eq_withDensity {α lam t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (ht : 0 < t) :
    temperedStableSubordinatorMeasure α lam t =
      volume.withDensity fun x ↦
        ENNReal.ofReal (temperedStableSubordinatorPDFReal α lam t x) := by
  ext s hs
  rw [temperedStableSubordinatorMeasure_def]
  change ((positiveStableSubordinatorMeasure α t).tilted (fun x ↦ -lam * id x)) s = _
  rw [tilted_mul_apply_mgf' hs, withDensity_apply _ hs,
    mgf_id_positiveStableSubordinatorMeasure_neg hα0 hα1 ht hlam.le]
  have hpdf_meas : Measurable (positiveStableSubordinatorPDFReal α t) := by
    rw [funext (positiveStableSubordinatorPDFReal_def α t)]
    exact TauCeti.Probability.measurable_stablePDFReal α 1 _ _
  rw [positiveStableSubordinatorMeasure_eq_withDensity hα0 hα1 ht,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hpdf_meas.ennreal_ofReal (by fun_prop) hs]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  simp only [Pi.mul_apply, id_eq, temperedStableSubordinatorPDFReal_def]
  rw [mul_comm (ENNReal.ofReal (positiveStableSubordinatorPDFReal α t x)),
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_sub]
  congr 3; ring

/-- For `0 < α < 1`, `lam > 0`, and `t > 0`, `temperedStableSubordinatorMeasure α lam t` is
concentrated on `(0, ∞)`. -/
theorem ae_pos_temperedStableSubordinatorMeasure {α lam t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (ht : 0 < t) :
    ∀ᵐ x ∂temperedStableSubordinatorMeasure α lam t, 0 < x := by
  have hpdf_meas : Measurable (positiveStableSubordinatorPDFReal α t) := by
    rw [funext (positiveStableSubordinatorPDFReal_def α t)]
    exact TauCeti.Probability.measurable_stablePDFReal α 1 _ _
  have hbase :
      ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (positiveStableSubordinatorPDFReal α t x) = 0 := by
    rw [← withDensity_apply _ measurableSet_Iic,
      ← positiveStableSubordinatorMeasure_eq_withDensity hα0 hα1 ht]
    exact measure_mono_null (fun x (hx : x ≤ 0) ↦ not_lt.mpr hx)
      (ae_iff.mp (ae_pos_positiveStableSubordinatorMeasure hα0 hα1 ht))
  have hae0 := (lintegral_eq_zero_iff hpdf_meas.ennreal_ofReal).mp hbase
  have hzero : temperedStableSubordinatorMeasure α lam t (Iic 0) = 0 := by
    rw [temperedStableSubordinatorMeasure_eq_withDensity hα0 hα1 hlam ht,
      withDensity_apply _ measurableSet_Iic]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hae0] with x hx
    simp [temperedStableSubordinatorPDFReal_def, ENNReal.ofReal_mul (Real.exp_nonneg _), hx]
  rw [ae_iff]
  exact measure_mono_null (fun x hx ↦ not_lt.mp hx) hzero

/-- **Moment-generating function of the tempered `α`-stable subordinator marginal**: for
`0 < α < 1`, `lam > 0`, `t > 0`, and `u > -lam`,
`mgf id (temperedStableSubordinatorMeasure α lam t) (-u) = exp (-t * ((u + lam) ^ α - lam ^ α))`.
-/
theorem mgf_id_temperedStableSubordinatorMeasure_neg {α lam t u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (ht : 0 < t) (hu : -lam < u) :
    mgf id (temperedStableSubordinatorMeasure α lam t) (-u) =
      Real.exp (-t * ((u + lam) ^ α - lam ^ α)) := by
  have hul : 0 ≤ u + lam := by linarith
  rw [temperedStableSubordinatorMeasure_def]
  change mgf id ((positiveStableSubordinatorMeasure α t).tilted (fun x ↦ -lam * id x)) (-u) = _
  rw [TauCeti.mgf_tilted_mul, show -lam + -u = -(u + lam) by ring,
    mgf_id_positiveStableSubordinatorMeasure_neg hα0 hα1 ht hul,
    mgf_id_positiveStableSubordinatorMeasure_neg hα0 hα1 ht hlam.le, ← Real.exp_sub]
  congr 1
  ring

private theorem exists_rpow_le_const_mul_exp {q θ : ℝ} (hq : 0 ≤ q) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → x ^ q ≤ C * Real.exp (θ * x) := by
  let n : ℕ := ⌈q⌉₊
  refine ⟨1 + (n.factorial : ℝ) / θ ^ n, by positivity, fun x hx ↦ ?_⟩
  rcases le_or_gt x 1 with hx1 | hx1
  · calc x ^ q ≤ 1 := Real.rpow_le_one hx.le hx1 hq
      _ ≤ Real.exp (θ * x) := Real.one_le_exp (mul_nonneg hθ.le hx.le)
      _ = 1 * Real.exp (θ * x) := (one_mul _).symm
      _ ≤ (1 + (n.factorial : ℝ) / θ ^ n) * Real.exp (θ * x) :=
          mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (by positivity)) (Real.exp_nonneg _)
  · have hpow : x ^ q ≤ x ^ n := by
      rw [← Real.rpow_natCast x n]
      exact Real.rpow_le_rpow_of_exponent_le hx1.le (Nat.le_ceil q)
    have hfac := Real.pow_div_factorial_le_exp (θ * x) (mul_nonneg hθ.le hx.le) n
    have hxn : x ^ n ≤ ((n.factorial : ℝ) / θ ^ n) * Real.exp (θ * x) := by
      have hθn : 0 < θ ^ n := pow_pos hθ n
      have hnf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
      rw [mul_pow, div_le_iff₀ hnf] at hfac
      rw [div_mul_eq_mul_div, le_div_iff₀ hθn]
      linarith
    calc x ^ q ≤ ((n.factorial : ℝ) / θ ^ n) * Real.exp (θ * x) := hpow.trans hxn
      _ ≤ (1 + (n.factorial : ℝ) / θ ^ n) * Real.exp (θ * x) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_nonneg _)

private theorem integrable_exp_mul_temperedStableSubordinatorMeasure {α lam t r : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (ht : 0 < t) (hr : r < lam) :
    Integrable (fun x : ℝ ↦ Real.exp (r * x)) (temperedStableSubordinatorMeasure α lam t) := by
  have hprob : IsProbabilityMeasure (temperedStableSubordinatorMeasure α lam t) :=
    isProbabilityMeasure_temperedStableSubordinatorMeasure hα0 hα1 hlam ht
  have hpos : 0 < mgf id (temperedStableSubordinatorMeasure α lam t) r := by
    rw [show r = -(-r) by ring,
      mgf_id_temperedStableSubordinatorMeasure_neg hα0 hα1 hlam ht (by linarith)]
    exact Real.exp_pos _
  simpa using mgf_pos_iff.mp hpos

/-- For `0 < α < 1`, `lam > 0`, `t > 0`, and `q ≥ 0`, `x ↦ x ^ q` is integrable against
`temperedStableSubordinatorMeasure α lam t`. -/
theorem integrable_rpow_temperedStableSubordinatorMeasure {α lam t q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (ht : 0 < t) (hq : 0 ≤ q) :
    Integrable (fun x : ℝ ↦ x ^ q) (temperedStableSubordinatorMeasure α lam t) := by
  obtain ⟨C, _, hC⟩ := exists_rpow_le_const_mul_exp hq (half_pos hlam)
  have hexp := (integrable_exp_mul_temperedStableSubordinatorMeasure
    hα0 hα1 hlam ht (half_lt_self hlam)).const_mul C
  refine hexp.mono' (measurable_id.pow_const q).aestronglyMeasurable ?_
  filter_upwards [ae_pos_temperedStableSubordinatorMeasure hα0 hα1 hlam ht] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le q)]
  exact hC x hx

private theorem hasDerivAt_temperedCumulant {α lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun r : ℝ ↦ (lam + r) ^ α - lam ^ α) (α * lam ^ (α - 1)) 0 := by
  have h1 : HasDerivAt (fun r : ℝ ↦ lam + r) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add lam
  have h2 : HasDerivAt (fun r : ℝ ↦ (lam + r) ^ α) (1 * α * (lam + 0) ^ (α - 1)) 0 :=
    h1.rpow_const (Or.inl (by linarith))
  simpa [one_mul, add_zero] using h2.sub_const (lam ^ α)

private theorem chernoff_lower_tail_temperedStable {α lam r m t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (ht : 0 < t) (hr : 0 < r) :
    (temperedStableSubordinatorMeasure α lam t).real (Iic (m * t)) ≤
      Real.exp (-(((lam + r) ^ α - lam ^ α - r * m) * t)) := by
  let ν := temperedStableSubordinatorMeasure α lam t
  have hprob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_temperedStableSubordinatorMeasure hα0 hα1 hlam ht
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-r * x)) ν :=
    integrable_exp_mul_temperedStableSubordinatorMeasure hα0 hα1 hlam ht (by linarith)
  have hch := measure_le_le_exp_mul_mgf (μ := ν) (X := id) (m * t) (t := -r) (by linarith) hint
  rw [mgf_id_temperedStableSubordinatorMeasure_neg hα0 hα1 hlam ht (by linarith),
    show r + lam = lam + r by ring] at hch
  change (temperedStableSubordinatorMeasure α lam t).real (Iic (m * t)) ≤ _ at hch
  refine hch.trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

private theorem chernoff_upper_tail_temperedStable {α lam s m t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (ht : 0 < t) (hs0 : 0 < s) (hsl : s < lam) :
    (temperedStableSubordinatorMeasure α lam t).real (Ici (m * t)) ≤
      Real.exp (-((s * m + (lam - s) ^ α - lam ^ α) * t)) := by
  let ν := temperedStableSubordinatorMeasure α lam t
  have hprob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_temperedStableSubordinatorMeasure hα0 hα1 hlam ht
  have hint : Integrable (fun x : ℝ ↦ Real.exp (s * x)) ν :=
    integrable_exp_mul_temperedStableSubordinatorMeasure hα0 hα1 hlam ht hsl
  have hch := measure_ge_le_exp_mul_mgf (μ := ν) (X := id) (m * t) (t := s) hs0.le hint
  have hmgf : mgf id ν s = Real.exp (-t * ((lam - s) ^ α - lam ^ α)) := by
    have hm := mgf_id_temperedStableSubordinatorMeasure_neg (α := α) (lam := lam) (t := t)
      (u := -s) hα0 hα1 hlam ht (by linarith)
    simpa [ν, sub_eq_add_neg, add_comm] using hm
  rw [hmgf] at hch
  change (temperedStableSubordinatorMeasure α lam t).real (Ici (m * t)) ≤ _ at hch
  refine hch.trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

private theorem eventually_lt_integral_rpow_temperedStable_div {α lam q a : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hq : 0 < q) (ha : a < 1) :
    ∀ᶠ t : ℝ in atTop, a <
      (∫ x, x ^ q ∂temperedStableSubordinatorMeasure α lam t) / (α * lam ^ (α - 1) * t) ^ q := by
  let μ₀ : ℝ := α * lam ^ (α - 1)
  have hμ₀ : 0 < μ₀ := mul_pos hα0 (Real.rpow_pos_of_pos hlam _)
  let ψ : ℝ → ℝ := fun r ↦ (lam + r) ^ α - lam ^ α
  have hslope : Tendsto (fun r : ℝ ↦ ψ r / r) (𝓝[≠] 0) (𝓝 μ₀) := by
    simpa [ψ, smul_eq_mul, div_eq_inv_mul] using
      hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_temperedCumulant (α := α) hlam)
  let a' : ℝ := max a 0
  have ha'1 : a' < 1 := max_lt ha zero_lt_one
  have hcont_lo : ContinuousAt (fun ε : ℝ ↦ (1 - ε) ^ q) 0 :=
    ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const
      (Or.inl (by norm_num))
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hcont_lo ((1 - a') / 2) (by linarith)
  let ε : ℝ := min (δ₁ / 2) (1 / 2)
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hε_pow : (1 + a') / 2 < (1 - ε) ^ q := by
    have hb1 := hball₁ (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
                           exact (min_le_left _ _).trans_lt (half_lt_self hδ₁))
    rw [Real.dist_eq, sub_zero, Real.one_rpow] at hb1
    linarith [(abs_lt.mp hb1).1]
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hslope ((ε / 2) * μ₀) (by positivity)
  let r : ℝ := δ₂ / 2
  have hr_pos : 0 < r := half_pos hδ₂
  have hc₁_pos : 0 < ψ r - r * ((1 - ε) * μ₀) := by
    have hbr := hball₂ hr_pos.ne' (by rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
                                      exact half_lt_self hδ₂)
    rw [Real.dist_eq] at hbr
    have hlt : (μ₀ - (ε / 2) * μ₀) * r < ψ r :=
      (lt_div_iff₀ hr_pos).mp (by linarith [(abs_lt.mp hbr).1])
    have hgap : r * ((1 - ε) * μ₀) < (μ₀ - (ε / 2) * μ₀) * r := by
      have heq : (μ₀ - (ε / 2) * μ₀) * r - r * ((1 - ε) * μ₀) = (ε / 2) * μ₀ * r := by ring
      exact sub_pos.mp (heq ▸ by positivity)
    exact sub_pos.mpr (hgap.trans hlt)
  let c₁ : ℝ := ψ r - r * ((1 - ε) * μ₀)
  have hlim_lo : Tendsto (fun t : ℝ ↦ (1 - ε) ^ q * (1 - Real.exp (-c₁ * t)))
      atTop (𝓝 ((1 - ε) ^ q)) := by
    have he : Tendsto (fun t : ℝ ↦ Real.exp (-c₁ * t)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop hc₁_pos))).congr fun _ ↦
        congrArg Real.exp (by dsimp; ring)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub he).const_mul ((1 - ε) ^ q)
  have hev := hlim_lo.eventually (eventually_gt_nhds
    (show a < (1 - ε) ^ q by linarith [le_max_left a 0]))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with t ht ht_lo
  refine ht_lo.trans_le ?_
  let ν := temperedStableSubordinatorMeasure α lam t
  have hprob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_temperedStableSubordinatorMeasure hα0 hα1 hlam ht
  have hint_q := integrable_rpow_temperedStableSubordinatorMeasure hα0 hα1 hlam ht hq.le
  let L : ℝ := (1 - ε) * μ₀ * t
  have hL_pos : 0 < L := mul_pos (mul_pos (sub_pos.mpr hε_lt1) hμ₀) ht
  have htail : ν.real (Iic L) ≤ Real.exp (-c₁ * t) := by
    have hch := chernoff_lower_tail_temperedStable hα0 hα1 hlam ht hr_pos (m := (1 - ε) * μ₀)
    exact (show ν.real (Iic L) ≤ _ from hch).trans_eq (by congr 1; dsimp [c₁, ψ]; ring)
  have hcompl : 1 - Real.exp (-c₁ * t) ≤ ν.real (Ioi L) := by
    have hunion : ν.real (Iic L) + ν.real (Ioi L) = 1 := by
      rw [← measureReal_union (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2)
        measurableSet_Ioi, Iic_union_Ioi, probReal_univ]
    linarith
  have hint_sub : L ^ q * ν.real (Ioi L) ≤ ∫ x, x ^ q ∂ν := by
    have h1 : L ^ q * ν.real (Ioi L) = ∫ _ in Ioi L, L ^ q ∂ν := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h2 : ∫ _ in Ioi L, L ^ q ∂ν ≤ ∫ x in Ioi L, x ^ q ∂ν :=
      setIntegral_mono_on (integrableOn_const (measure_ne_top ν _)) hint_q.integrableOn
        measurableSet_Ioi fun x hx ↦ Real.rpow_le_rpow hL_pos.le (le_of_lt hx) hq.le
    have h3 : ∫ x in Ioi L, x ^ q ∂ν ≤ ∫ x, x ^ q ∂ν :=
      setIntegral_le_integral hint_q
        ((ae_pos_temperedStableSubordinatorMeasure hα0 hα1 hlam ht).mono fun _ hx ↦
          Real.rpow_nonneg hx.le q)
    exact h1.trans_le (h2.trans h3)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos hμ₀ ht) q)]
  have hLq : (1 - ε) ^ q * (μ₀ * t) ^ q = L ^ q := by
    rw [← Real.mul_rpow (sub_pos.mpr hε_lt1).le (mul_pos hμ₀ ht).le]
    congr 1; dsimp [L]; ring
  calc (1 - ε) ^ q * (1 - Real.exp (-c₁ * t)) * (μ₀ * t) ^ q
      = ((1 - ε) ^ q * (μ₀ * t) ^ q) * (1 - Real.exp (-c₁ * t)) := by ring
    _ = L ^ q * (1 - Real.exp (-c₁ * t)) := by rw [hLq]
    _ ≤ L ^ q * ν.real (Ioi L) :=
        mul_le_mul_of_nonneg_left hcompl (Real.rpow_nonneg hL_pos.le q)
    _ ≤ ∫ x, x ^ q ∂ν := hint_sub

private theorem eventually_integral_rpow_temperedStable_div_lt {α lam q b : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hq : 0 < q) (hb : 1 < b) :
    ∀ᶠ t : ℝ in atTop,
      (∫ x, x ^ q ∂temperedStableSubordinatorMeasure α lam t) /
        (α * lam ^ (α - 1) * t) ^ q < b := by
  let μ₀ : ℝ := α * lam ^ (α - 1)
  have hμ₀ : 0 < μ₀ := mul_pos hα0 (Real.rpow_pos_of_pos hlam _)
  let ψ : ℝ → ℝ := fun r ↦ (lam + r) ^ α - lam ^ α
  have hslope : Tendsto (fun r : ℝ ↦ ψ r / r) (𝓝[≠] 0) (𝓝 μ₀) := by
    simpa [ψ, smul_eq_mul, div_eq_inv_mul] using
      hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_temperedCumulant (α := α) hlam)
  have hcont_hi : ContinuousAt (fun ε : ℝ ↦ (1 + ε) ^ q) 0 :=
    ContinuousAt.rpow (continuousAt_const.add continuousAt_id) continuousAt_const
      (Or.inl (by norm_num))
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hcont_hi ((b - 1) / 2) (by linarith)
  let ε : ℝ := min (δ₁ / 2) (1 / 2)
  have hε_pos : 0 < ε := by positivity
  have hε_pow : (1 + ε) ^ q < (1 + b) / 2 := by
    have hb1 := hball₁ (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
                           exact (min_le_left _ _).trans_lt (half_lt_self hδ₁))
    rw [Real.dist_eq, add_zero, Real.one_rpow] at hb1
    linarith [(abs_lt.mp hb1).2]
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hslope ((ε / 2) * μ₀) (by positivity)
  let s : ℝ := min (δ₂ / 2) (lam / 2)
  have hs_pos : 0 < s := by positivity
  have hs_lt_lam : s < lam := (min_le_right _ _).trans_lt (half_lt_self hlam)
  have hc₂_pos : 0 < s * ((1 + ε) * μ₀) + (lam - s) ^ α - lam ^ α := by
    have hbs := hball₂ (neg_ne_zero.mpr hs_pos.ne') (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hs_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₂))
    rw [Real.dist_eq] at hbs
    have hup : ψ (-s) / (-s) < μ₀ + (ε / 2) * μ₀ := by linarith [(abs_lt.mp hbs).2]
    have hmul : -ψ (-s) < (μ₀ + (ε / 2) * μ₀) * s := by
      have h1 : ψ (-s) / (-s) = (-ψ (-s)) / s := by field_simp [hs_pos.ne']
      exact (div_lt_iff₀ hs_pos).mp (h1 ▸ hup)
    have hgap : (μ₀ + (ε / 2) * μ₀) * s < s * ((1 + ε) * μ₀) := by
      have heq : s * ((1 + ε) * μ₀) - (μ₀ + (ε / 2) * μ₀) * s = (ε / 2) * μ₀ * s := by ring
      exact sub_pos.mp (heq ▸ by positivity)
    have hψs : ψ (-s) = (lam - s) ^ α - lam ^ α := by simp [ψ, sub_eq_add_neg]
    linarith [(hψs ▸ hmul).trans hgap]
  let c₂ : ℝ := s * ((1 + ε) * μ₀) + (lam - s) ^ α - lam ^ α
  obtain ⟨C, hC_pos, hC⟩ := exists_rpow_le_const_mul_exp hq.le (by positivity : 0 < lam / 4)
  let R : ℝ := max ((1 + ε) * μ₀) ((4 / lam) * (lam ^ α - (lam / 2) ^ α + 1)) + 1
  have hR_gt : (1 + ε) * μ₀ < R := (le_max_left _ _).trans_lt (lt_add_one _)
  have hR_pos : 0 < R := (by positivity : 0 < (1 + ε) * μ₀).trans hR_gt
  have hR_rate : 1 ≤ (lam / 4) * R + (lam / 2) ^ α - lam ^ α := by
    have hge : (4 / lam) * (lam ^ α - (lam / 2) ^ α + 1) ≤ R :=
      (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ lam / 4)
    have hcancel : (lam / 4) * ((4 / lam) * (lam ^ α - (lam / 2) ^ α + 1)) =
        lam ^ α - (lam / 2) ^ α + 1 := by field_simp [hlam.ne']
    have h1 : lam ^ α - (lam / 2) ^ α + 1 ≤ (lam / 4) * R := hcancel ▸ hmul
    calc (1 : ℝ) = (lam ^ α - (lam / 2) ^ α + 1) + ((lam / 2) ^ α - lam ^ α) := by ring
      _ ≤ (lam / 4) * R + ((lam / 2) ^ α - lam ^ α) := add_le_add_left h1 _
      _ = (lam / 4) * R + (lam / 2) ^ α - lam ^ α := by ring
  have hlim_hi : Tendsto
      (fun t : ℝ ↦
        (1 + ε) ^ q + (R / μ₀) ^ q * Real.exp (-c₂ * t) + (C / μ₀ ^ q) * Real.exp (-t))
      atTop (𝓝 ((1 + ε) ^ q)) := by
    have he1 : Tendsto (fun t : ℝ ↦ Real.exp (-c₂ * t)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop hc₂_pos))).congr fun _ ↦
        congrArg Real.exp (by dsimp; ring)
    have he2 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa using (((tendsto_const_nhds (x := (1 + ε) ^ q)).add
      (he1.const_mul ((R / μ₀) ^ q))).add (he2.const_mul (C / μ₀ ^ q)))
  have hev := hlim_hi.eventually (eventually_lt_nhds (show (1 + ε) ^ q < b by linarith))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hev] with t ht1 ht_hi
  have ht : 0 < t := zero_lt_one.trans_le ht1
  refine lt_of_le_of_lt ?_ ht_hi
  let ν := temperedStableSubordinatorMeasure α lam t
  have hprob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_temperedStableSubordinatorMeasure hα0 hα1 hlam ht
  have hint_q := integrable_rpow_temperedStableSubordinatorMeasure hα0 hα1 hlam ht hq.le
  let U : ℝ := (1 + ε) * μ₀ * t
  have hU_lt_Rt : U < R * t := mul_lt_mul_of_pos_right hR_gt ht
  have hIoi_eq : Ioi (0 : ℝ) = Ioo 0 U ∪ (Ico U (R * t) ∪ Ici (R * t)) := by
    ext x; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ico, mem_Ici]
    exact ⟨fun hx ↦ if hxU : x < U then Or.inl ⟨hx, hxU⟩
      else if hxR : x < R * t then Or.inr (Or.inl ⟨not_lt.mp hxU, hxR⟩)
      else Or.inr (Or.inr (not_lt.mp hxR)),
      fun h ↦ h.elim And.left fun h2 ↦ h2.elim
        (fun h' ↦ lt_of_lt_of_le (by positivity) h'.1)
        (fun h' ↦ lt_of_lt_of_le (by positivity) h')⟩
  have hdisj₁ : Disjoint (Ioo 0 U) (Ico U (R * t) ∪ Ici (R * t)) :=
    disjoint_left.mpr fun _ hx1 hx23 ↦ hx23.elim
      (fun h2 ↦ not_lt_of_ge h2.1 hx1.2) (fun h3 ↦ not_lt_of_ge (hU_lt_Rt.le.trans h3) hx1.2)
  have hdisj₂ : Disjoint (Ico U (R * t)) (Ici (R * t)) :=
    disjoint_left.mpr fun _ hx2 hx3 ↦ not_lt_of_ge hx3 hx2.2
  have hint_split : ∫ x, x ^ q ∂ν =
      (∫ x in Ioo 0 U, x ^ q ∂ν) + (∫ x in Ico U (R * t), x ^ q ∂ν) +
        (∫ x in Ici (R * t), x ^ q ∂ν) := by
    have hrestr : ν.restrict (Ioi (0 : ℝ)) = ν :=
      Measure.restrict_eq_self_of_ae_mem
        (ae_pos_temperedStableSubordinatorMeasure hα0 hα1 hlam ht)
    calc ∫ x, x ^ q ∂ν = ∫ x in Ioi (0 : ℝ), x ^ q ∂ν := by rw [hrestr]
      _ = _ := by
          rw [hIoi_eq, setIntegral_union hdisj₁ (measurableSet_Ico.union measurableSet_Ici)
            hint_q.integrableOn hint_q.integrableOn,
            setIntegral_union hdisj₂ measurableSet_Ici hint_q.integrableOn hint_q.integrableOn,
            add_assoc]
  have hbA₁ : (∫ x in Ioo 0 U, x ^ q ∂ν) / (μ₀ * t) ^ q ≤ (1 + ε) ^ q := by
    have h1 : ∫ x in Ioo 0 U, x ^ q ∂ν ≤ U ^ q := by
      refine (setIntegral_mono_on hint_q.integrableOn (integrableOn_const (measure_ne_top ν _))
        measurableSet_Ioo fun x hx ↦ Real.rpow_le_rpow hx.1.le hx.2.le hq.le).trans ?_
      rw [setIntegral_const, smul_eq_mul, mul_comm]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) q)
        ((measureReal_mono (subset_univ _) (measure_ne_top ν _)).trans_eq probReal_univ)
    have hUq : U ^ q / (μ₀ * t) ^ q = (1 + ε) ^ q := by
      dsimp [U]; rw [mul_assoc, Real.mul_rpow (by positivity) (by positivity),
        mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (mul_pos hμ₀ ht) q).ne']
    exact (div_le_div_of_nonneg_right h1 (Real.rpow_nonneg (by positivity) q)).trans_eq hUq
  have hbA₂ : (∫ x in Ico U (R * t), x ^ q ∂ν) / (μ₀ * t) ^ q ≤
      (R / μ₀) ^ q * Real.exp (-c₂ * t) := by
    have h2 : ν.real (Ico U (R * t)) ≤ Real.exp (-c₂ * t) := by
      have hch := chernoff_upper_tail_temperedStable hα0 hα1 hlam ht hs_pos hs_lt_lam
        (m := (1 + ε) * μ₀)
      exact (measureReal_mono Ico_subset_Ici_self (measure_ne_top ν _)).trans
        ((show ν.real (Ici U) ≤ _ from hch).trans_eq (by congr 1; dsimp [c₂]; ring))
    have h3 : ∫ x in Ico U (R * t), x ^ q ∂ν ≤ (R * t) ^ q * Real.exp (-c₂ * t) := by
      refine (setIntegral_mono_on hint_q.integrableOn (integrableOn_const (measure_ne_top ν _))
        measurableSet_Ico fun x hx ↦
          Real.rpow_le_rpow (le_trans (by positivity) hx.1) hx.2.le hq.le).trans ?_
      rw [setIntegral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by positivity) q)
    have hRq : (R * t) ^ q / (μ₀ * t) ^ q = (R / μ₀) ^ q := by
      rw [← Real.div_rpow (by positivity) (by positivity), mul_div_mul_right R μ₀ ht.ne']
    calc (∫ x in Ico U (R * t), x ^ q ∂ν) / (μ₀ * t) ^ q
        ≤ ((R * t) ^ q * Real.exp (-c₂ * t)) / (μ₀ * t) ^ q :=
          div_le_div_of_nonneg_right h3 (Real.rpow_nonneg (by positivity) q)
      _ = (R / μ₀) ^ q * Real.exp (-c₂ * t) := by rw [mul_div_right_comm, hRq]
  have hbA₃ : (∫ x in Ici (R * t), x ^ q ∂ν) / (μ₀ * t) ^ q ≤ (C / μ₀ ^ q) * Real.exp (-t) := by
    have hexp_half := integrable_exp_mul_temperedStableSubordinatorMeasure
      hα0 hα1 hlam ht (half_lt_self hlam)
    have h1 : ∫ x in Ici (R * t), x ^ q ∂ν ≤
        C * Real.exp (-(lam / 4) * R * t) * mgf id ν (lam / 2) := by
      refine (setIntegral_mono_on hint_q.integrableOn
        (hexp_half.const_mul (C * Real.exp (-(lam / 4) * R * t))).integrableOn
        measurableSet_Ici fun x (hxR : R * t ≤ x) ↦ ?_).trans ?_
      · refine (hC x (lt_of_lt_of_le (by positivity) hxR)).trans ?_
        rw [mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC_pos.le
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hexp_half (ae_of_all _ fun _ ↦ Real.exp_nonneg _))
          (by positivity)
    have hmgf_half : mgf id ν (lam / 2) = Real.exp (-t * ((lam / 2) ^ α - lam ^ α)) := by
      have hm := mgf_id_temperedStableSubordinatorMeasure_neg (α := α) (lam := lam) (t := t)
        (u := -(lam / 2)) hα0 hα1 hlam ht (by linarith)
      rwa [neg_neg, show -(lam / 2) + lam = lam / 2 by ring] at hm
    have h3 : C * Real.exp (-(lam / 4) * R * t) * mgf id ν (lam / 2) ≤ C * Real.exp (-t) := by
      rw [hmgf_half, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_pos.le
      have hmt := mul_le_mul_of_nonneg_right hR_rate ht.le
      have heq : -(lam / 4) * R * t + -t * ((lam / 2) ^ α - lam ^ α) =
          -(((lam / 4) * R + (lam / 2) ^ α - lam ^ α) * t) := by ring
      rw [heq]; rw [one_mul] at hmt; exact neg_le_neg hmt
    have hden_ge : μ₀ ^ q ≤ (μ₀ * t) ^ q :=
      Real.rpow_le_rpow hμ₀.le (le_mul_of_one_le_right hμ₀.le ht1) hq.le
    calc (∫ x in Ici (R * t), x ^ q ∂ν) / (μ₀ * t) ^ q
        ≤ (C * Real.exp (-t)) / (μ₀ * t) ^ q :=
          div_le_div_of_nonneg_right (h1.trans h3) (Real.rpow_nonneg (by positivity) q)
      _ ≤ (C * Real.exp (-t)) / μ₀ ^ q :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hμ₀ q) hden_ge
      _ = (C / μ₀ ^ q) * Real.exp (-t) := by ring
  rw [hint_split, add_div, add_div]
  exact add_le_add (add_le_add hbA₁ hbA₂) hbA₃

/-- **Large-time fractional moment asymptotics for tempered `α`-stable subordinators**: for
`0 < α < 1`, `lam > 0`, and `q > 0`,
`(∫ x, x ^ q ∂temperedStableSubordinatorMeasure α lam t) / (α * lam ^ (α - 1) * t) ^ q → 1`
as `t → ∞`. -/
theorem tendsto_integral_rpow_temperedStableSubordinatorMeasure_div {α lam q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hq : 0 < q) :
    Tendsto
      (fun t : ℝ ↦
        (∫ x, x ^ q ∂temperedStableSubordinatorMeasure α lam t) / (α * lam ^ (α - 1) * t) ^ q)
      atTop (𝓝 1) :=
  tendsto_order.mpr
    ⟨fun _ ha ↦ eventually_lt_integral_rpow_temperedStable_div hα0 hα1 hlam hq ha,
     fun _ hb ↦ eventually_integral_rpow_temperedStable_div_lt hα0 hα1 hlam hq hb⟩

end TemperedStableMarginal

/-! ### Part 3: Tempered Stable Subordinator Process and Canonical PRM Realization -/

section TemperedStableProcess

/-- A stochastic process `S : ℝ → Ω → ℝ` under `P` is a **tempered `α`-stable subordinator** with
stability index `α` and tempering rate `lam` if `S` is a subordinator, `0 < α < 1`, `0 < lam`,
and `S t` has marginal law `temperedStableSubordinatorMeasure α lam t` for every `t > 0`. -/
def IsTemperedStableSubordinator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : ℝ → Ω → ℝ) (α lam : ℝ) : Prop :=
  IsSubordinator P S ∧ 0 < α ∧ α < 1 ∧ 0 < lam ∧
    ∀ ⦃t : ℝ⦄, 0 < t → HasLaw (S t) (temperedStableSubordinatorMeasure α lam t) P

theorem isTemperedStableSubordinator_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : ℝ → Ω → ℝ) (α lam : ℝ) :
    IsTemperedStableSubordinator P S α lam =
      (IsSubordinator P S ∧ 0 < α ∧ α < 1 ∧ 0 < lam ∧
        ∀ ⦃t : ℝ⦄, 0 < t → HasLaw (S t) (temperedStableSubordinatorMeasure α lam t) P) := by rfl

@[simp, grind =] theorem isTemperedStableSubordinator_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℝ → Ω → ℝ} {α lam : ℝ} :
    IsTemperedStableSubordinator P S α lam ↔
      IsSubordinator P S ∧ 0 < α ∧ α < 1 ∧ 0 < lam ∧
        ∀ ⦃t : ℝ⦄, 0 < t → HasLaw (S t) (temperedStableSubordinatorMeasure α lam t) P := by
  rfl

/-- Every tempered `α`-stable subordinator is a subordinator. -/
theorem IsTemperedStableSubordinator.isSubordinator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℝ → Ω → ℝ} {α lam : ℝ}
    (h : IsTemperedStableSubordinator P S α lam) : IsSubordinator P S := h.1

/-- Stability index positivity `0 < α` for a tempered `α`-stable subordinator. -/
theorem IsTemperedStableSubordinator.hα_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℝ → Ω → ℝ} {α lam : ℝ}
    (h : IsTemperedStableSubordinator P S α lam) : 0 < α := h.2.1

/-- Stability index upper bound `α < 1` for a tempered `α`-stable subordinator. -/
theorem IsTemperedStableSubordinator.hα_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℝ → Ω → ℝ} {α lam : ℝ}
    (h : IsTemperedStableSubordinator P S α lam) : α < 1 := h.2.2.1

/-- Tempering parameter positivity `0 < lam` for a tempered `α`-stable subordinator. -/
theorem IsTemperedStableSubordinator.hlam_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℝ → Ω → ℝ} {α lam : ℝ}
    (h : IsTemperedStableSubordinator P S α lam) : 0 < lam := h.2.2.2.1

/-- Marginal law `HasLaw (S t) (temperedStableSubordinatorMeasure α lam t) P` at any `t > 0`. -/
theorem IsTemperedStableSubordinator.hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℝ → Ω → ℝ} {α lam : ℝ}
    (h : IsTemperedStableSubordinator P S α lam) {t : ℝ} (ht : 0 < t) :
    HasLaw (S t) (temperedStableSubordinatorMeasure α lam t) P := h.2.2.2.2 ht

/-- **Fractional moment asymptotics for any tempered `α`-stable subordinator**: for every `q > 0`,
`(∫ ω, (S t ω) ^ q ∂P) / (α * lam ^ (α - 1) * t) ^ q → 1` as `t → ∞`. -/
theorem IsTemperedStableSubordinator.tendsto_integral_rpow_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℝ → Ω → ℝ} {α lam q : ℝ}
    (hS : IsTemperedStableSubordinator P S α lam) (hq : 0 < q) :
    Tendsto
      (fun t : ℝ ↦ (∫ ω, (S t ω) ^ q ∂P) / (α * lam ^ (α - 1) * t) ^ q)
      atTop (𝓝 1) := by
  refine (tendsto_integral_rpow_temperedStableSubordinatorMeasure_div
    hS.hα_pos hS.hα_lt_one hS.hlam_pos hq).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hlaw := hS.hasLaw ht
  rw [← hlaw.map_eq,
    integral_map hlaw.aemeasurable
      (by fun_prop : Measurable fun x : ℝ ↦ x ^ q).aestronglyMeasurable]

/-- Normalized Lévy measure `(α / Γ(1 - α)) exp(-lam * x) x^{-(α + 1)} dx` on `(0, ∞)` whose
Laplace exponent equals `(u + lam)^α - lam^α`. -/
def temperedStableSubordinatorLevyMeasure (α lam : ℝ) : Measure ℝ :=
  temperedStableLevyMeasure α (α / Real.Gamma (1 - α)) lam

theorem temperedStableSubordinatorLevyMeasure_def (α lam : ℝ) :
    temperedStableSubordinatorLevyMeasure α lam =
      temperedStableLevyMeasure α (α / Real.Gamma (1 - α)) lam := by rfl

/-- Every tempered `α`-stable subordinator Lévy measure is `σ`-finite. -/
instance instSigmaFiniteTemperedStableSubordinatorLevyMeasure (α lam : ℝ) :
    SigmaFinite (temperedStableSubordinatorLevyMeasure α lam) := by
  rw [temperedStableSubordinatorLevyMeasure_def]
  infer_instance

/-- Canonical tempered `α`-stable subordinator realized on configuration space `Measure (ℝ × ℝ)`
via `prmSubordinator`. -/
def temperedStableSubordinator (α lam : ℝ) : ℝ → Measure (ℝ × ℝ) → ℝ :=
  prmSubordinator (temperedStableSubordinatorLevyMeasure α lam)

theorem temperedStableSubordinator_def (α lam : ℝ) :
    temperedStableSubordinator α lam =
      prmSubordinator (temperedStableSubordinatorLevyMeasure α lam) := by rfl

/-- Canonical Poisson random measure law on `Measure (ℝ × ℝ)` driving
`temperedStableSubordinator α lam`. -/
def temperedStableSubordinatorLaw (α lam : ℝ) : Measure (Measure (ℝ × ℝ)) :=
  ((volume.restrict (Ioi (0 : ℝ))).prod (temperedStableSubordinatorLevyMeasure α lam)).poissonLaw

theorem temperedStableSubordinatorLaw_def (α lam : ℝ) :
    temperedStableSubordinatorLaw α lam =
      ((volume.restrict (Ioi (0 : ℝ))).prod
        (temperedStableSubordinatorLevyMeasure α lam)).poissonLaw := by rfl

/-- For `0 < α < 1` and `lam > 0`, `temperedStableSubordinatorLevyMeasure α lam` is a subordinator
Lévy measure. -/
theorem isSubordinatorLevyMeasure_temperedStableSubordinatorLevyMeasure {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    IsSubordinatorLevyMeasure (temperedStableSubordinatorLevyMeasure α lam) := by
  let σ : ℝ := α / Real.Gamma (1 - α)
  have hσ : 0 < σ := div_pos hα0 (Real.Gamma_pos_of_pos (by linarith))
  have hα2 : α < 2 := by linarith
  rw [temperedStableSubordinatorLevyMeasure_def, temperedStableLevyMeasure_def]
  refine isSubordinatorLevyMeasure_withDensity (measurable_temperedStableLevyDensity α σ lam)
    (temperedStableLevyDensity_nonneg α σ lam)
    (fun _ hx ↦ temperedStableLevyDensity_of_nonpos hx) ?_ ?_
  · have hpow : IntegrableOn (fun x : ℝ ↦ σ * x ^ (-α)) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith)).const_mul σ
    refine hpow.mono'
      ((measurable_id.mul (measurable_temperedStableLevyDensity α σ lam)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [temperedStableLevyDensity_of_pos hα0 hα2 hσ hlam hx.1,
      Real.norm_of_nonneg (mul_nonneg hx.1.le
        (div_nonneg (mul_nonneg hσ.le (Real.exp_nonneg _)) (Real.rpow_nonneg hx.1.le _)))]
    have heq : x * (σ * Real.exp (-(lam * x)) / x ^ (α + 1)) =
        (σ * x ^ (-α)) * Real.exp (-(lam * x)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hx.1.le]
      have hx1 : x * x ^ (-(α + 1)) = x ^ (-α) := by
        rw [← Real.rpow_one_add' hx.1.le (by linarith)]
        congr 1; ring
      calc x * (σ * Real.exp (-(lam * x)) * x ^ (-(α + 1)))
          = σ * (x * x ^ (-(α + 1))) * Real.exp (-(lam * x)) := by ring
        _ = (σ * x ^ (-α)) * Real.exp (-(lam * x)) := by rw [hx1]
    rw [heq]
    exact mul_le_of_le_one_right (mul_nonneg hσ.le (Real.rpow_nonneg hx.1.le _))
      (Real.exp_le_one_iff.mpr (by nlinarith [hx.1.le]))
  · have hexp : IntegrableOn (fun x : ℝ ↦ σ * Real.exp (-(lam * x))) (Ici 1) := by
      have h0 : IntegrableOn (fun x : ℝ ↦ σ * Real.exp (-lam * x)) (Ici 1) :=
        ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
          (integrableOn_exp_mul_Ioi (by linarith) 1)).const_mul σ
      exact h0.congr_fun (fun x _ ↦ by ring_nf) measurableSet_Ici
    refine hexp.mono' (measurable_temperedStableLevyDensity α σ lam).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx1 : (1 : ℝ) ≤ x := hx
    rw [temperedStableLevyDensity_of_pos hα0 hα2 hσ hlam (zero_lt_one.trans_le hx1),
      Real.norm_of_nonneg (div_nonneg (mul_nonneg hσ.le (Real.exp_nonneg _))
        (Real.rpow_nonneg (zero_le_one.trans hx1) _))]
    exact div_le_self (mul_nonneg hσ.le (Real.exp_nonneg _)) (Real.one_le_rpow hx1 (by linarith))

/-- **Laplace exponent of the tempered `α`-stable subordinator Lévy measure**: for `0 < α < 1`,
`lam > 0`, and `u ≥ 0`,
`∫ x in Ioi 0, (1 - exp(-u * x)) d(temperedStableSubordinatorLevyMeasure α lam) =
(u + lam) ^ α - lam ^ α`. -/
theorem integral_Ioi_one_sub_exp_temperedStableSubordinatorLevyMeasure {α lam u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hu : 0 ≤ u) :
    ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-u * x)) ∂temperedStableSubordinatorLevyMeasure α lam =
      (u + lam) ^ α - lam ^ α := by
  let σ : ℝ := α / Real.Gamma (1 - α)
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hσ : 0 < σ := div_pos hα0 hΓ
  have hα2 : α < 2 := by linarith
  let g : ℝ → ℝ := temperedStableLevyDensity α σ lam
  have hg_meas : Measurable g := measurable_temperedStableLevyDensity α σ lam
  have hg_nn : ∀ x, 0 ≤ g x := temperedStableLevyDensity_nonneg α σ lam
  have hftc {x : ℝ} (hx : 0 < x) :
      ∫⁻ v in Ioo (0 : ℝ) u, ENNReal.ofReal (x * Real.exp (-v * x)) =
        ENNReal.ofReal (1 - Real.exp (-u * x)) := by
    have hderiv (v : ℝ) :
        HasDerivAt (fun w : ℝ ↦ -Real.exp (-w * x)) (x * Real.exp (-v * x)) v := by
      have h1 : HasDerivAt (fun w : ℝ ↦ -w * x) (-x) v := by
        simpa using ((hasDerivAt_id v).neg).mul_const x
      convert h1.exp.neg using 1; ring
    have hcont : Continuous fun v : ℝ ↦ x * Real.exp (-v * x) := by fun_prop
    have hint : ∫ v in (0 : ℝ)..u, x * Real.exp (-v * x) = 1 - Real.exp (-u * x) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hderiv v)
        (hcont.intervalIntegrable _ _)]
      simp [sub_eq_add_neg, add_comm]
    rw [← hint, intervalIntegral.integral_of_le hu, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Ioc.mono_set Ioo_subset_Ioc_self)
        (ae_of_all _ fun _ ↦ mul_nonneg hx.le (Real.exp_nonneg _))]
  have htonelli : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-u * x)) * g x) =
      ∫⁻ v in Ioo (0 : ℝ) u, ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (x * g x * Real.exp (-v * x)) := by
    let F : ℝ → ℝ → ℝ≥0∞ := fun x v ↦ ENNReal.ofReal (x * g x * Real.exp (-v * x))
    have hpm : Measurable (uncurry F) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_fst.mul (hg_meas.comp measurable_fst)).mul
          (Real.continuous_exp.measurable.comp (measurable_snd.neg.mul measurable_fst))))
    have hswap := lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ)))
      (ν := volume.restrict (Ioo (0 : ℝ) u)) hpm.aemeasurable
    change ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-u * x)) * g x) =
      ∫⁻ v in Ioo (0 : ℝ) u, ∫⁻ x in Ioi (0 : ℝ), F x v
    rw [← hswap]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hmul (v : ℝ) :
        F x v = ENNReal.ofReal (g x) * ENNReal.ofReal (x * Real.exp (-v * x)) := by
      dsimp only [F]; rw [← ENNReal.ofReal_mul (hg_nn x)]; congr 1; ring
    simp_rw [hmul]
    rw [lintegral_const_mul _ (by fun_prop), hftc hx, ← ENNReal.ofReal_mul (hg_nn x), mul_comm]
  have hinner (v : ℝ) (hv : 0 < v) :
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x * g x * Real.exp (-v * x)) =
        ENNReal.ofReal (α * (v + lam) ^ (α - 1)) := by
    have hrate : 0 < v + lam := by linarith
    have hform (x : ℝ) (hx : 0 < x) :
        x * g x * Real.exp (-v * x) =
          σ * (x ^ ((1 - α) - 1) * Real.exp (-((v + lam) * x))) := by
      dsimp only [g]
      rw [temperedStableLevyDensity_of_pos hα0 hα2 hσ hlam hx, div_eq_mul_inv,
        ← Real.rpow_neg hx.le]
      have hxpow : x * x ^ (-(α + 1)) = x ^ ((1 - α) - 1) := by
        rw [← Real.rpow_one_add' hx.le (by linarith)]
        congr 1; ring
      have hexp : Real.exp (-(lam * x)) * Real.exp (-v * x) = Real.exp (-((v + lam) * x)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc x * (σ * Real.exp (-(lam * x)) * x ^ (-(α + 1))) * Real.exp (-v * x)
          = σ * (x * x ^ (-(α + 1))) * (Real.exp (-(lam * x)) * Real.exp (-v * x)) := by ring
        _ = σ * (x ^ ((1 - α) - 1) * Real.exp (-((v + lam) * x))) := by rw [hxpow, hexp]; ring
    have hint : IntegrableOn
        (fun x : ℝ ↦ σ * (x ^ ((1 - α) - 1) * Real.exp (-((v + lam) * x)))) (Ioi 0) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) hrate).const_mul σ
    have hval : ∫ x in Ioi (0 : ℝ), σ * (x ^ ((1 - α) - 1) * Real.exp (-((v + lam) * x))) =
        α * (v + lam) ^ (α - 1) := by
      rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hrate,
        one_div, Real.inv_rpow hrate.le, ← Real.rpow_neg hrate.le,
        show -(1 - α) = α - 1 by ring]
      dsimp only [σ]
      field_simp [hΓ.ne']
    rw [setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ congrArg ENNReal.ofReal (hform x hx),
      ← ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_iff' measurableSet_Ioi).mpr <| ae_of_all _ fun x hx ↦
          mul_nonneg hσ.le (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_nonneg _))), hval]
  have houter : ∫⁻ v in Ioo (0 : ℝ) u, ENNReal.ofReal (α * (v + lam) ^ (α - 1)) =
      ENNReal.ofReal ((u + lam) ^ α - lam ^ α) := by
    have hcont : ContinuousOn (fun v : ℝ ↦ α * (v + lam) ^ (α - 1)) (Icc 0 u) :=
      continuousOn_const.mul
        (ContinuousOn.rpow (continuousOn_id.add continuousOn_const) continuousOn_const
          fun v hv ↦ Or.inl (by linarith [hv.1]))
    have hderiv : ∀ v ∈ uIcc (0 : ℝ) u,
        HasDerivAt (fun w : ℝ ↦ (w + lam) ^ α) (α * (v + lam) ^ (α - 1)) v := by
      intro v hv
      rw [uIcc_of_le hu] at hv
      have h1 : HasDerivAt (fun w : ℝ ↦ w + lam) 1 v := (hasDerivAt_id v).add_const lam
      simpa [one_mul] using h1.rpow_const (Or.inl (by linarith [hv.1]))
    have hint_outer : ∫ v in (0 : ℝ)..u, α * (v + lam) ^ (α - 1) = (u + lam) ^ α - lam ^ α := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable_of_Icc hu), zero_add]
    rw [← hint_outer, intervalIntegral.integral_of_le hu, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun v hv ↦
          mul_nonneg hα0.le (Real.rpow_nonneg (by linarith [hv.1]) _))]
  rw [temperedStableSubordinatorLevyMeasure_def, temperedStableLevyMeasure_def,
    restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hg_nn _), smul_eq_mul, mul_comm (g _)]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x : ℝ ↦ (1 - Real.exp (-u * x)) * g x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.le]))) (hg_nn x)
  have hval_nn : 0 ≤ (u + lam) ^ α - lam ^ α :=
    sub_nonneg.mpr (Real.rpow_le_rpow hlam.le (by linarith) hα0.le)
  rw [integral_eq_lintegral_of_nonneg_ae hnn (by fun_prop), htonelli,
    setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ hinner v hv.1, houter,
    ENNReal.toReal_ofReal hval_nn]

private theorem ext_of_laplace_nonneg_measure {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0)
    (h : ∀ u : ℝ, 0 ≤ u → ∫ x, Real.exp (-u * x) ∂μ = ∫ x, Real.exp (-u * x) ∂ν) :
    μ = ν := by
  have hμ_ae : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]; exact measure_mono_null (fun x hx ↦ not_le.mp hx) hμ
  have hν_ae : ∀ᵐ x ∂ν, 0 ≤ x := by
    rw [ae_iff]; exact measure_mono_null (fun x hx ↦ not_le.mp hx) hν
  have hmap_eq : μ.map Real.toNNReal = ν.map Real.toNNReal := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun u hu ↦ ?_
    have hcont : Continuous fun x : ℝ≥0 ↦ Real.exp (-u * (x : ℝ)) :=
      Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
    rw [integral_map continuous_real_toNNReal.measurable.aemeasurable hcont.aestronglyMeasurable,
      integral_map continuous_real_toNNReal.measurable.aemeasurable hcont.aestronglyMeasurable]
    have h1 : (fun x : ℝ ↦ Real.exp (-u * (x.toNNReal : ℝ))) =ᵐ[μ] fun x ↦ Real.exp (-u * x) :=
      hμ_ae.mono fun x hx ↦ congrArg Real.exp (by rw [Real.coe_toNNReal x hx])
    have h2 : (fun x : ℝ ↦ Real.exp (-u * (x.toNNReal : ℝ))) =ᵐ[ν] fun x ↦ Real.exp (-u * x) :=
      hν_ae.mono fun x hx ↦ congrArg Real.exp (by rw [Real.coe_toNNReal x hx])
    rw [integral_congr_ae h1, integral_congr_ae h2]
    exact h u hu
  have hback (ρ : Measure ℝ) (hρ : ∀ᵐ x ∂ρ, 0 ≤ x) :
      (ρ.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = ρ := by
    rw [Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
    have hid : (((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal) =ᵐ[ρ] id :=
      hρ.mono fun x hx ↦ Real.coe_toNNReal x hx
    rw [Measure.map_congr hid, Measure.map_id]
  rw [← hback μ hμ_ae, hmap_eq, hback ν hν_ae]

/-- **Canonical existence theorem**: for `0 < α < 1` and `lam > 0`, the canonical PRM process
`temperedStableSubordinator α lam` under `temperedStableSubordinatorLaw α lam` is a tempered
`α`-stable subordinator. -/
theorem isTemperedStableSubordinator_temperedStableSubordinator {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    IsTemperedStableSubordinator
      (temperedStableSubordinatorLaw α lam) (temperedStableSubordinator α lam) α lam := by
  have hQ : IsSubordinatorLevyMeasure (temperedStableSubordinatorLevyMeasure α lam) :=
    isSubordinatorLevyMeasure_temperedStableSubordinatorLevyMeasure hα0 hα1 hlam
  have hSF : SigmaFinite (temperedStableSubordinatorLevyMeasure α lam) :=
    sigmaFinite_of_isLevyMeasure hQ.1.1
  have hlaw : HasZeroDriftSubordinatorLaw
      (temperedStableSubordinatorLaw α lam) (temperedStableSubordinator α lam)
      (temperedStableSubordinatorLevyMeasure α lam) := by
    rw [temperedStableSubordinatorLaw_def, temperedStableSubordinator_def]
    exact hasZeroDriftSubordinatorLaw_prmSubordinator hQ
  refine ⟨hlaw.1, hα0, hα1, hlam, fun t ht ↦ ?_⟩
  have hmeas : Measurable (temperedStableSubordinator α lam t) := hlaw.1.1.measurable_eval ht.le
  refine ⟨hmeas.aemeasurable, ?_⟩
  have hPν : IsProbabilityMeasure (temperedStableSubordinatorMeasure α lam t) :=
    isProbabilityMeasure_temperedStableSubordinatorMeasure hα0 hα1 hlam ht
  have hPm : IsProbabilityMeasure
      (Measure.map (temperedStableSubordinator α lam t) (temperedStableSubordinatorLaw α lam)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr hlaw.1.1.isProbabilityMeasure
  refine ext_of_laplace_nonneg_measure ?_ ?_ fun u hu ↦ ?_
  · rw [Measure.map_apply hmeas measurableSet_Iio]
    exact measure_mono_null
      (fun ω (hω : temperedStableSubordinator α lam t ω < 0) ↦
        False.elim (not_lt_of_ge (hlaw.1.nonneg ω ht.le) hω))
      measure_empty
  · exact measure_mono_null (fun x (hx : x < 0) ↦ not_lt.mpr hx.le)
      (ae_iff.mp (ae_pos_temperedStableSubordinatorMeasure hα0 hα1 hlam ht))
  · rw [integral_map hmeas.aemeasurable (by fun_prop), hlaw.2.2 ht.le hu,
      integral_Ioi_one_sub_exp_temperedStableSubordinatorLevyMeasure hα0 hα1 hlam hu]
    symm
    change mgf id (temperedStableSubordinatorMeasure α lam t) (-u) = _
    exact mgf_id_temperedStableSubordinatorMeasure_neg hα0 hα1 hlam ht (by linarith)

end TemperedStableProcess

end ProbabilityTheory

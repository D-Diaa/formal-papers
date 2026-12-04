module

public import PaperLib.Probability.Diffusion.AdditiveNoise
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Probability.Process.Predictable
public import TauCeti.Probability.BrownianMotion.Filtered

import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Probability.Process.TimeAverage

/-!
# Periodic Gibbs Equilibria, Stationary Fokker–Planck Uniqueness, and Discounted Diffusion Control

This module formalizes the periodic Gibbs equilibrium law on `AddCircle (2 * Real.pi)` together
with its stationary Fokker–Planck uniqueness theorem and infinite-horizon discounted stochastic
control verification for additive Brownian diffusions:

1. **Circle evaluation and periodic Gibbs probability measure** (`PaperLib.PeriodicElliptic`):
   `circleEval`, `periodicGibbsZ`, `periodicGibbsDensity`, `periodicGibbsMeasure`,
   `periodicGibbsZ_pos`, `isProbabilityMeasure_periodicGibbsMeasure`, and
   `integral_periodicGibbsMeasure`.
2. **Stationary Fokker–Planck characterization**: `IsPeriodicStationaryFokkerPlanck` and
   `isPeriodicStationaryFokkerPlanck_iff_eq_periodicGibbsMeasure` for `0 < σ` and `2π`-periodic
   `C²` potentials `φ`.
3. **Discounted stochastic control verification and invariant-law bridge**:
   `discounted_control_verification_le`, `discounted_control_verification_eq_optimal`,
   `isPeriodicStationaryFokkerPlanck_of_stationary_sde`, and
   `eq_periodicGibbsMeasure_of_stationary_sde` on raw filtrations.
4. **Explicit witnesses**: `periodicGibbsMeasure_zero`,
   `integral_cos_periodicGibbsMeasure_neg_cos_pos`, and `periodicGibbsMeasure_neg_cos_ne_haar`.

## Main declarations

* `PaperLib.PeriodicElliptic.circleEval`, `PaperLib.PeriodicElliptic.circleEval_coe`,
  `PaperLib.PeriodicElliptic.measurable_circleEval`,
  `PaperLib.PeriodicElliptic.continuous_circleEval`,
  `PaperLib.PeriodicElliptic.integral_circleEval`.
* `PaperLib.PeriodicElliptic.periodicGibbsZ`, `PaperLib.PeriodicElliptic.periodicGibbsDensity`,
  `PaperLib.PeriodicElliptic.periodicGibbsMeasure`, `PaperLib.PeriodicElliptic.periodicGibbsZ_pos`,
  `PaperLib.PeriodicElliptic.isProbabilityMeasure_periodicGibbsMeasure`,
  `PaperLib.PeriodicElliptic.integral_periodicGibbsMeasure`.
* `PaperLib.PeriodicElliptic.IsPeriodicStationaryFokkerPlanck`,
  `PaperLib.PeriodicElliptic.isPeriodicStationaryFokkerPlanck_periodicGibbsMeasure`,
  `PaperLib.PeriodicElliptic.isPeriodicStationaryFokkerPlanck_iff_eq_periodicGibbsMeasure`.
* `PaperLib.PeriodicElliptic.discounted_control_verification_le`,
  `PaperLib.PeriodicElliptic.discounted_control_verification_eq_optimal`,
  `PaperLib.PeriodicElliptic.isPeriodicStationaryFokkerPlanck_of_stationary_sde`,
  `PaperLib.PeriodicElliptic.eq_periodicGibbsMeasure_of_stationary_sde`.
* `PaperLib.PeriodicElliptic.periodicGibbsMeasure_zero`,
  `PaperLib.PeriodicElliptic.integral_cos_periodicGibbsMeasure_neg_cos_pos`,
  `PaperLib.PeriodicElliptic.periodicGibbsMeasure_neg_cos_ne_haar`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace PaperLib.PeriodicElliptic

/-- Local positivity fact `0 < 2 * Real.pi` for `AddCircle (2 * Real.pi)` Haar measures. -/
local instance instFactTwoPiPosGibbs : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Section 1: Circle evaluation and periodic Gibbs measure on `AddCircle (2 * Real.pi)` -/

section CircleEvalAndGibbs

/-- Evaluates `f : ℝ → ℝ` on `AddCircle (2 * Real.pi)` via its representative in `[0, 2π)`. -/
def circleEval (f : ℝ → ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  f (AddCircle.equivIco (2 * Real.pi) 0 θ)

/-- Function-level unfolding of `PaperLib.PeriodicElliptic.circleEval`. -/
theorem circleEval_def (f : ℝ → ℝ) :
    circleEval f = fun θ ↦ f (AddCircle.equivIco (2 * Real.pi) 0 θ) := by rfl

/-- Pointwise evaluation formula for `PaperLib.PeriodicElliptic.circleEval`. -/
theorem circleEval_apply (f : ℝ → ℝ) (θ : AddCircle (2 * Real.pi)) :
    circleEval f θ = f (AddCircle.equivIco (2 * Real.pi) 0 θ) := by rfl

/-- For a `2π`-periodic function `f`, `circleEval f` agrees with `Function.Periodic.lift`. -/
theorem circleEval_eq_lift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    circleEval f = hf.lift := by
  ext θ; rw [circleEval_apply, ← hf.lift_coe, AddCircle.coe_equivIco]

/-- Evaluating `circleEval f` at `(x : AddCircle (2 * Real.pi))` recovers `f x` when `f` is
`2π`-periodic. -/
theorem circleEval_coe {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) (x : ℝ) :
    circleEval f (x : AddCircle (2 * Real.pi)) = f x := by
  rw [circleEval_eq_lift hf, hf.lift_coe]

/-- Evaluating `circleEval` on a constant function returns that constant. -/
@[simp] theorem circleEval_const (c : ℝ) (θ : AddCircle (2 * Real.pi)) :
    circleEval (fun _ ↦ c) θ = c := by rfl

/-- If `f : ℝ → ℝ` is Borel-measurable, then `circleEval f` is measurable. -/
theorem measurable_circleEval {f : ℝ → ℝ} (hf : Measurable f) : Measurable (circleEval f) :=
  hf.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable)

/-- If `f : ℝ → ℝ` is continuous and `2π`-periodic, then `circleEval f` is continuous. -/
theorem continuous_circleEval {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) : Continuous (circleEval f) := by
  rw [(QuotientAddGroup.isQuotientMap_mk _).continuous_iff]
  have hcomp : circleEval f ∘ ((↑) : ℝ → AddCircle (2 * Real.pi)) = f :=
    funext (circleEval_coe hper)
  rwa [hcomp]

private lemma ae_uIoc_circleEval_coe (f : ℝ → ℝ) : ∀ᵐ (x : ℝ) ∂(volume : Measure ℝ),
    x ∈ uIoc 0 (2 * Real.pi) → circleEval f (x : AddCircle (2 * Real.pi)) = f x := by
  have hno : ∀ᵐ (x : ℝ) ∂(volume : Measure ℝ), x ≠ 2 * Real.pi := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_eq_eq_singleton] using
      measure_singleton (2 * Real.pi)
  filter_upwards [hno] with x hne hx
  rw [uIoc_of_le Real.two_pi_pos.le] at hx
  have hx_ico : x ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := by
    rw [zero_add]; exact ⟨hx.1.le, lt_of_le_of_ne hx.2 hne⟩
  rw [circleEval_apply, AddCircle.equivIco_coe_of_mem hx_ico]

/-- Integrating `circleEval f` against `volume` on `AddCircle (2 * Real.pi)` equals the interval
integral of `f` over `[0, 2π]`. -/
theorem integral_circleEval (f : ℝ → ℝ) :
    ∫ θ : AddCircle (2 * Real.pi), circleEval f θ = ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
  exact intervalIntegral.integral_congr_ae (ae_uIoc_circleEval_coe f)

/-- Partition function `Z_{σ,φ} = ∫_0^{2π} exp(-2 φ(x) / σ²) dx` of the periodic Gibbs measure. -/
def periodicGibbsZ (σ : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), Real.exp (-2 * φ x / σ ^ 2)

/-- Definitional unfolding of `PaperLib.PeriodicElliptic.periodicGibbsZ`. -/
theorem periodicGibbsZ_def (σ : ℝ) (φ : ℝ → ℝ) :
    periodicGibbsZ σ φ = ∫ x in (0 : ℝ)..(2 * Real.pi), Real.exp (-2 * φ x / σ ^ 2) := by rfl

/-- Periodic Gibbs density `p_{σ,φ}(x) = exp(-2 φ(x) / σ²) / Z_{σ,φ}` relative to arc length. -/
def periodicGibbsDensity (σ : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-2 * φ x / σ ^ 2) / periodicGibbsZ σ φ

/-- Function-level unfolding of `PaperLib.PeriodicElliptic.periodicGibbsDensity`. -/
theorem periodicGibbsDensity_def (σ : ℝ) (φ : ℝ → ℝ) :
    periodicGibbsDensity σ φ = fun x ↦ Real.exp (-2 * φ x / σ ^ 2) / periodicGibbsZ σ φ := by rfl

/-- Pointwise evaluation formula for `PaperLib.PeriodicElliptic.periodicGibbsDensity`. -/
theorem periodicGibbsDensity_apply (σ : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    periodicGibbsDensity σ φ x = Real.exp (-2 * φ x / σ ^ 2) / periodicGibbsZ σ φ := by rfl

/-- Periodic Gibbs measure on `AddCircle (2 * Real.pi)` weighted by
`circleEval (periodicGibbsDensity σ φ)` relative to arc-length `volume`. -/
def periodicGibbsMeasure (σ : ℝ) (φ : ℝ → ℝ) : Measure (AddCircle (2 * Real.pi)) :=
  volume.withDensity (fun θ ↦ ENNReal.ofReal (circleEval (periodicGibbsDensity σ φ) θ))

/-- Definitional unfolding of `PaperLib.PeriodicElliptic.periodicGibbsMeasure`. -/
theorem periodicGibbsMeasure_def (σ : ℝ) (φ : ℝ → ℝ) :
    periodicGibbsMeasure σ φ =
      volume.withDensity (fun θ ↦ ENNReal.ofReal (circleEval (periodicGibbsDensity σ φ) θ)) := by
  rfl

/-- For any continuous potential `φ : ℝ → ℝ`, `periodicGibbsZ σ φ` is strictly positive. -/
theorem periodicGibbsZ_pos {σ : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) : 0 < periodicGibbsZ σ φ := by
  rw [periodicGibbsZ_def]
  exact intervalIntegral.integral_pos Real.two_pi_pos (by fun_prop)
    (fun _ _ ↦ (Real.exp_pos _).le) ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le, Real.exp_pos _⟩

/-- For any continuous potential `φ : ℝ → ℝ`, `periodicGibbsDensity σ φ` is strictly positive. -/
theorem periodicGibbsDensity_pos {σ : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) (x : ℝ) :
    0 < periodicGibbsDensity σ φ x := by
  rw [periodicGibbsDensity_apply]; exact div_pos (Real.exp_pos _) (periodicGibbsZ_pos hφ)

/-- Continuity of `periodicGibbsDensity σ φ` when `φ` is continuous. -/
theorem continuous_periodicGibbsDensity {σ : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (periodicGibbsDensity σ φ) := by rw [periodicGibbsDensity_def]; fun_prop

/-- Periodicity of `periodicGibbsDensity σ φ` when `φ` is `2π`-periodic. -/
theorem periodic_periodicGibbsDensity {σ : ℝ} {φ : ℝ → ℝ}
    (hper : Function.Periodic φ (2 * Real.pi)) :
    Function.Periodic (periodicGibbsDensity σ φ) (2 * Real.pi) := fun x ↦ by
  simp only [periodicGibbsDensity_apply, hper x]

/-- For any continuous `φ : ℝ → ℝ`, `periodicGibbsMeasure σ φ` is a probability measure. -/
theorem isProbabilityMeasure_periodicGibbsMeasure {σ : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IsProbabilityMeasure (periodicGibbsMeasure σ φ) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [periodicGibbsMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← AddCircle.lintegral_preimage (2 * Real.pi) 0, zero_add]
  have hae : ∀ᵐ (x : ℝ) ∂(volume : Measure ℝ).restrict (Ioc (0 : ℝ) (2 * Real.pi)),
      ENNReal.ofReal (circleEval (periodicGibbsDensity σ φ) (x : AddCircle (2 * Real.pi))) =
        ENNReal.ofReal (periodicGibbsDensity σ φ x) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_uIoc_circleEval_coe (periodicGibbsDensity σ φ)] with x hx hmem
    rw [uIoc_of_le Real.two_pi_pos.le] at hx; exact congrArg ENNReal.ofReal (hx hmem)
  have hint : IntegrableOn (periodicGibbsDensity σ φ) (Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    (continuous_periodicGibbsDensity hφ).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc (0 : ℝ) (2 * Real.pi))]
      periodicGibbsDensity σ φ := .of_forall fun x ↦ (periodicGibbsDensity_pos hφ x).le
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp only [periodicGibbsDensity_apply, intervalIntegral.integral_div, ← periodicGibbsZ_def,
    div_self (periodicGibbsZ_pos hφ).ne', ENNReal.ofReal_one]

/-- Integration against `periodicGibbsMeasure σ φ` reduces to the interval integral over `[0, 2π]`
weighted by `periodicGibbsDensity σ φ`. -/
theorem integral_periodicGibbsMeasure {σ : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (g : AddCircle (2 * Real.pi) → ℝ) :
    ∫ θ, g θ ∂periodicGibbsMeasure σ φ =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        g (x : AddCircle (2 * Real.pi)) * periodicGibbsDensity σ φ x := by
  have hm : Measurable (fun θ ↦ ENNReal.ofReal (circleEval (periodicGibbsDensity σ φ) θ)) :=
    (measurable_circleEval (continuous_periodicGibbsDensity hφ).measurable).ennreal_ofReal
  rw [periodicGibbsMeasure_def, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_circleEval_coe (periodicGibbsDensity σ φ)] with x hx hmem
  rw [smul_eq_mul, hx hmem, ENNReal.toReal_ofReal (periodicGibbsDensity_pos hφ x).le, mul_comm]

end CircleEvalAndGibbs

/-! ### Section 2: Stationary Fokker–Planck characterization -/

section StationaryFokkerPlanck

/-- Stationary Fokker–Planck condition `∫ ((σ² / 2) g'' - φ' g') dμ = 0` for all `2π`-periodic
`C²` test functions `g : ℝ → ℝ`. -/
def IsPeriodicStationaryFokkerPlanck (σ : ℝ) (φ : ℝ → ℝ)
    (μ : Measure (AddCircle (2 * Real.pi))) : Prop :=
  ∀ g : ℝ → ℝ, ContDiff ℝ 2 g → Function.Periodic g (2 * Real.pi) →
    ∫ θ : AddCircle (2 * Real.pi),
      ((σ ^ 2 / 2) * circleEval (deriv (deriv g)) θ -
        circleEval (deriv φ) θ * circleEval (deriv g) θ) ∂μ = 0

/-- Definitional unfolding of `PaperLib.PeriodicElliptic.IsPeriodicStationaryFokkerPlanck`. -/
theorem isPeriodicStationaryFokkerPlanck_def (σ : ℝ) (φ : ℝ → ℝ)
    (μ : Measure (AddCircle (2 * Real.pi))) :
    IsPeriodicStationaryFokkerPlanck σ φ μ =
      (∀ g : ℝ → ℝ, ContDiff ℝ 2 g → Function.Periodic g (2 * Real.pi) →
        ∫ θ : AddCircle (2 * Real.pi),
          ((σ ^ 2 / 2) * circleEval (deriv (deriv g)) θ -
            circleEval (deriv φ) θ * circleEval (deriv g) θ) ∂μ = 0) := by rfl

/-- Logical characterization of `PaperLib.PeriodicElliptic.IsPeriodicStationaryFokkerPlanck`. -/
theorem isPeriodicStationaryFokkerPlanck_iff {σ : ℝ} {φ : ℝ → ℝ}
    {μ : Measure (AddCircle (2 * Real.pi))} :
    IsPeriodicStationaryFokkerPlanck σ φ μ ↔
      ∀ g : ℝ → ℝ, ContDiff ℝ 2 g → Function.Periodic g (2 * Real.pi) →
        ∫ θ : AddCircle (2 * Real.pi),
          ((σ ^ 2 / 2) * circleEval (deriv (deriv g)) θ -
            circleEval (deriv φ) θ * circleEval (deriv g) θ) ∂μ = 0 := by rfl

/-- For `σ ≠ 0` and any `2π`-periodic `C¹` potential `φ`, `periodicGibbsMeasure σ φ` satisfies
`IsPeriodicStationaryFokkerPlanck σ φ`. -/
theorem isPeriodicStationaryFokkerPlanck_periodicGibbsMeasure {σ : ℝ} (hσ : σ ≠ 0) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ_per : Function.Periodic φ (2 * Real.pi)) :
    IsPeriodicStationaryFokkerPlanck σ φ (periodicGibbsMeasure σ φ) := by
  rw [isPeriodicStationaryFokkerPlanck_iff]; intro g hg hg_per
  rw [integral_periodicGibbsMeasure hφ.continuous]
  let Z := periodicGibbsZ σ φ
  have hZ : Z ≠ 0 := (periodicGibbsZ_pos hφ.continuous).ne'
  let P : ℝ → ℝ := fun x ↦ (σ ^ 2 / (2 * Z)) * Real.exp (-2 * φ x / σ ^ 2) * deriv g x
  have hdg_c1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hP_deriv (x : ℝ) : HasDerivAt P (((σ ^ 2 / 2) * deriv (deriv g) x -
      deriv φ x * deriv g x) * periodicGibbsDensity σ φ x) x := by
    have hφ_d := (hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt (x := x)
    have hexp_d : HasDerivAt (fun y ↦ Real.exp (-2 * φ y / σ ^ 2))
        (Real.exp (-2 * φ x / σ ^ 2) * (-2 * deriv φ x / σ ^ 2)) x := by
      simpa [mul_div_assoc] using ((hφ_d.const_mul (-2)).div_const (σ ^ 2)).exp
    have hdg_d := (hdg_c1.differentiable one_ne_zero).differentiableAt.hasDerivAt (x := x)
    convert ((hexp_d.const_mul (σ ^ 2 / (2 * Z))).mul hdg_d) using 1
    rw [periodicGibbsDensity_apply]; have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    field_simp [Z, hZ, hσ2]; ring
  have hcont : Continuous (fun x ↦
      ((σ ^ 2 / 2) * deriv (deriv g) x - deriv φ x * deriv g x) * periodicGibbsDensity σ φ x) := by
    have := hφ.continuous_deriv le_rfl; have := hdg_c1.continuous
    have := hdg_c1.continuous_deriv le_rfl
    have := continuous_periodicGibbsDensity (σ := σ) hφ.continuous; fun_prop
  rw [intervalIntegral.integral_congr fun x _ ↦ by
      rw [circleEval_coe hg_per.deriv.deriv, circleEval_coe hφ_per.deriv,
        circleEval_coe hg_per.deriv],
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hP_deriv x)
      (hcont.intervalIntegrable _ _)]
  have h1 := hφ_per 0; have h2 := hg_per.deriv 0; rw [zero_add] at h1 h2
  dsimp [P]; rw [h1, h2]; ring

private lemma periodic_primitive_of_zero_mean {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (hzero : ∫ y in (0 : ℝ)..(2 * Real.pi), f y = 0) :
    (∀ x, HasDerivAt (fun x ↦ ∫ y in (0 : ℝ)..x, f y) (f x) x) ∧
      Function.Periodic (fun x ↦ ∫ y in (0 : ℝ)..x, f y) (2 * Real.pi) := by
  refine ⟨fun x ↦ (hf.integral_hasStrictDerivAt 0 x).hasDerivAt, fun x ↦ ?_⟩
  have hadj := (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 x)
    (hf.intervalIntegrable (μ := volume) x (x + 2 * Real.pi))).symm
  have hshift : ∫ y in x..(x + 2 * Real.pi), f y = 0 := by
    rw [hper.intervalIntegral_add_eq x 0, zero_add, hzero]
  dsimp only; linarith

private lemma exists_periodic_fokkerPlanck_test {σ : ℝ} (hσ : 0 < σ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφ_per : Function.Periodic φ (2 * Real.pi))
    {χ : AddCircle (2 * Real.pi) → ℝ} (hχ : Continuous χ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ Function.Periodic g (2 * Real.pi) ∧
      ∀ θ : AddCircle (2 * Real.pi),
        (σ ^ 2 / 2) * circleEval (deriv (deriv g)) θ -
          circleEval (deriv φ) θ * circleEval (deriv g) θ =
        χ θ - ∫ θ', χ θ' ∂periodicGibbsMeasure σ φ := by
  let e : ℝ → ℝ := fun x ↦ Real.exp (-2 * φ x / σ ^ 2)
  let einv : ℝ → ℝ := fun x ↦ Real.exp (2 * φ x / σ ^ 2)
  have he_einv (x : ℝ) : einv x * e x = 1 := by
    dsimp [e, einv]; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have he_per : Function.Periodic e (2 * Real.pi) := fun x ↦ by dsimp [e]; rw [hφ_per x]
  have heinv_per : Function.Periodic einv (2 * Real.pi) := fun x ↦ by dsimp [einv]; rw [hφ_per x]
  have he_cont : Continuous e := by have := hφ.continuous; dsimp [e]; fun_prop
  have heinv_c1 : ContDiff ℝ 1 einv := by
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_two; dsimp [einv]; fun_prop
  let cχ : ℝ := ∫ θ, χ θ ∂periodicGibbsMeasure σ φ
  let F : ℝ → ℝ := fun y ↦ (2 / σ ^ 2) * e y * (χ (y : AddCircle (2 * Real.pi)) - cχ)
  have hF_cont : Continuous F := by
    have := hχ.comp (AddCircle.continuous_mk' (2 * Real.pi)); dsimp [F]; fun_prop
  have hF_per : Function.Periodic F (2 * Real.pi) := fun y ↦ by
    have hcoe := AddCircle.coe_add_period (2 * Real.pi) y; dsimp only [F]; rw [he_per y, hcoe]
  have hF_mean : ∫ y in (0 : ℝ)..(2 * Real.pi), F y = 0 := by
    have hcχ_eq : cχ = (∫ y in (0 : ℝ)..(2 * Real.pi), χ (y : AddCircle (2 * Real.pi)) * e y) /
        periodicGibbsZ σ φ := by
      dsimp [cχ, e]; rw [integral_periodicGibbsMeasure hφ.continuous]
      simp only [periodicGibbsDensity_apply, ← mul_div_assoc, intervalIntegral.integral_div]
    have h1 : IntervalIntegrable (fun y : ℝ ↦ e y * χ (y : AddCircle (2 * Real.pi)))
        volume 0 (2 * Real.pi) :=
      (Continuous.mul he_cont (hχ.comp (AddCircle.continuous_mk' _))).intervalIntegrable 0 _
    have h2 : IntervalIntegrable (fun y : ℝ ↦ e y * cχ) volume 0 (2 * Real.pi) :=
      (Continuous.mul he_cont continuous_const).intervalIntegrable 0 _
    have hsub :
        ∫ y in (0 : ℝ)..(2 * Real.pi), e y * (χ (y : AddCircle (2 * Real.pi)) - cχ) = 0 := by
      simp_rw [mul_sub]
      rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_congr fun y _ ↦ mul_comm (e y) (χ (y : AddCircle (2 * Real.pi))),
        ← periodicGibbsZ_def, hcχ_eq, mul_div_cancel₀ _ (periodicGibbsZ_pos hφ.continuous).ne',
        sub_self]
    simp only [F, mul_assoc, intervalIntegral.integral_const_mul, hsub, mul_zero]
  let q₀ : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, F y
  obtain ⟨hq₀_deriv, hq₀_per⟩ := periodic_primitive_of_zero_mean hF_cont hF_per hF_mean
  have hq₀_c1 : ContDiff ℝ 1 q₀ := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hq₀_deriv x).differentiableAt, by simp, ?_⟩
    rw [show deriv q₀ = F from funext fun x ↦ (hq₀_deriv x).deriv]; exact contDiff_zero.mpr hF_cont
  let I_inv : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), einv x
  have hI_inv_pos : 0 < I_inv :=
    intervalIntegral.integral_pos Real.two_pi_pos heinv_c1.continuous.continuousOn
      (fun _ _ ↦ (Real.exp_pos _).le) ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le, Real.exp_pos _⟩
  let C₀ : ℝ := -(∫ x in (0 : ℝ)..(2 * Real.pi), einv x * q₀ x) / I_inv
  let q : ℝ → ℝ := fun x ↦ q₀ x + C₀
  have hq_deriv (x : ℝ) : HasDerivAt q (F x) x := by simpa [q] using (hq₀_deriv x).add_const C₀
  let G : ℝ → ℝ := fun x ↦ einv x * q x
  have hG_c1 : ContDiff ℝ 1 G := heinv_c1.mul (hq₀_c1.add contDiff_const)
  have hG_per : Function.Periodic G (2 * Real.pi) := fun x ↦ by
    have hq₀x : q₀ (x + 2 * Real.pi) = q₀ x := hq₀_per x
    dsimp [G, q]; rw [heinv_per x, hq₀x]
  have hG_mean : ∫ x in (0 : ℝ)..(2 * Real.pi), G x = 0 := by
    have heq (x : ℝ) : G x = einv x * q₀ x + C₀ * einv x := by dsimp [G, q]; ring
    simp_rw [heq]
    rw [intervalIntegral.integral_add
      ((show Continuous fun x ↦ einv x * q₀ x from
        heinv_c1.continuous.mul hq₀_c1.continuous).intervalIntegrable _ _)
      ((show Continuous fun x ↦ C₀ * einv x from
        continuous_const.mul heinv_c1.continuous).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    change (∫ x in (0 : ℝ)..(2 * Real.pi), einv x * q₀ x) + C₀ * I_inv = 0
    dsimp [C₀]; rw [div_mul_cancel₀ _ hI_inv_pos.ne']; ring
  let g : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, G y
  obtain ⟨hg_deriv, hg_per⟩ := periodic_primitive_of_zero_mean hG_c1.continuous hG_per hG_mean
  have hdg_eq : deriv g = G := funext fun x ↦ (hg_deriv x).deriv
  have hg_c2 : ContDiff ℝ 2 g := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hg_deriv x).differentiableAt, by simp, ?_⟩; rwa [hdg_eq]
  refine ⟨g, hg_c2, hg_per, fun θ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [circleEval_coe hg_per.deriv.deriv, circleEval_coe hφ_per.deriv, circleEval_coe hg_per.deriv]
  have hφ_d := ((hφ.of_le one_le_two).differentiable one_ne_zero).differentiableAt.hasDerivAt
    (x := x)
  have heinv_d : HasDerivAt einv (einv x * (2 * deriv φ x / σ ^ 2)) x := by
    dsimp [einv]; simpa [mul_div_assoc] using ((hφ_d.const_mul 2).div_const (σ ^ 2)).exp
  have hG_d : HasDerivAt G (einv x * (2 * deriv φ x / σ ^ 2) * q x + einv x * F x) x :=
    heinv_d.mul (hq_deriv x)
  rw [hdg_eq, hG_d.deriv]; dsimp [G, F]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hprod : einv x * ((2 / σ ^ 2) * e x * (χ (x : AddCircle (2 * Real.pi)) - cχ)) =
      (2 / σ ^ 2) * (χ (x : AddCircle (2 * Real.pi)) - cχ) := by
    rw [show einv x * ((2 / σ ^ 2) * e x * (χ (x : AddCircle (2 * Real.pi)) - cχ)) =
      (2 / σ ^ 2) * (einv x * e x) * (χ (x : AddCircle (2 * Real.pi)) - cχ) by ring,
      he_einv x, mul_one]
  rw [hprod]; field_simp [hσ2]; ring

/-- **Uniqueness of the stationary Fokker–Planck measure**: for `0 < σ`, a `2π`-periodic `C²`
potential `φ : ℝ → ℝ`, and any probability measure `μ` on `AddCircle (2 * Real.pi)`, `μ` satisfies
`IsPeriodicStationaryFokkerPlanck σ φ μ` if and only if `μ = periodicGibbsMeasure σ φ`. -/
theorem isPeriodicStationaryFokkerPlanck_iff_eq_periodicGibbsMeasure {σ : ℝ} (hσ : 0 < σ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_per : Function.Periodic φ (2 * Real.pi))
    (μ : Measure (AddCircle (2 * Real.pi))) [IsProbabilityMeasure μ] :
    IsPeriodicStationaryFokkerPlanck σ φ μ ↔ μ = periodicGibbsMeasure σ φ := by
  refine ⟨fun hFP ↦ ?_, fun h ↦ h ▸
    isPeriodicStationaryFokkerPlanck_periodicGibbsMeasure hσ.ne' (hφ.of_le one_le_two) hφ_per⟩
  have : IsProbabilityMeasure (periodicGibbsMeasure σ φ) :=
    isProbabilityMeasure_periodicGibbsMeasure hφ.continuous
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure; intro f
  obtain ⟨g, hg_c2, hg_per, hpde⟩ := exists_periodic_fokkerPlanck_test hσ hφ hφ_per f.continuous
  have hzero := isPeriodicStationaryFokkerPlanck_iff.mp hFP g hg_c2 hg_per
  simp_rw [hpde] at hzero
  rw [integral_sub (f.integrable μ) (integrable_const _), integral_const, probReal_univ,
    one_smul] at hzero
  exact sub_eq_zero.mp hzero

end StationaryFokkerPlanck

/-! ### Section 3: Discounted stochastic control verification and invariant-law bridge -/

section DiscountedControlVerification

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : StronglyMeasurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

private lemma intervalIntegrable_of_abs_le {f : ℝ → ℝ} (hf : StronglyMeasurable f) {C : ℝ}
    (hC : ∀ t, |f t| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  have : IsFiniteMeasure (volume.restrict (uIcc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_uIcc.measure_lt_top⟩
  exact intervalIntegrable_iff.mpr (IntegrableOn.mono_set
    (integrable_of_abs_le (μ := volume.restrict (uIcc a b)) hf hC) uIoc_subset_uIcc)

private lemma integrableOn_exp_mul_Ioi_of_abs_le {β C : ℝ} (hβ : 0 < β)
    {h : ℝ → ℝ} (hh : StronglyMeasurable h) (h_bdd : ∀ t, |h t| ≤ C) :
    IntegrableOn (fun t ↦ Real.exp (-β * t) * h t) (Ioi 0) volume := by
  have hexp_sm : StronglyMeasurable (fun t : ℝ ↦ Real.exp (-β * t)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).stronglyMeasurable
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hβ) 0).const_mul (max C 0)).mono'
    (hexp_sm.mul hh).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right ((h_bdd t).trans (le_max_left _ _)) (Real.exp_pos _).le

private lemma abs_integral_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {C : ℝ} (hf : ∀ ω, |f ω| ≤ C) : |∫ ω, f ω ∂P| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := P) (C := C)
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hf ω)
  simpa [Real.norm_eq_abs] using h

private lemma exists_abs_le_of_continuous_periodic {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) hf.continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC 0 (left_mem_Icc.mpr Real.two_pi_pos.le)), fun x ↦ ?_⟩
  let y : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (x : AddCircle (2 * Real.pi)) : ℝ)
  have hy_prop : y ∈ Ico (0 : ℝ) (2 * Real.pi) := by
    simpa only [y, zero_add] using
      (AddCircle.equivIco (2 * Real.pi) 0 (x : AddCircle (2 * Real.pi))).2
  rw [← (circleEval_coe hper x : f y = f x), ← Real.norm_eq_abs]
  exact hC y (Ico_subset_Icc_self hy_prop)

private lemma exists_lipschitz_neg_deriv_of_contDiff_two_periodic {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφ_per : Function.Periodic φ (2 * Real.pi)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, |(-deriv φ x) - (-deriv φ y)| ≤ K * |x - y| := by
  have hdφ_c1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
  obtain ⟨K, hK0, hK⟩ := exists_abs_le_of_continuous_periodic
    (hdφ_c1.continuous_deriv le_rfl) hφ_per.deriv.deriv
  have hdφ_diff : Differentiable ℝ (deriv φ) := hdφ_c1.differentiable one_ne_zero
  refine ⟨K, hK0, fun x y ↦ ?_⟩
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (fun z _ ↦ hdφ_diff z)
    (fun z _ ↦ by simpa [Real.norm_eq_abs] using hK z) convex_univ (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs, show (-deriv φ x) - (-deriv φ y) = -(deriv φ x - deriv φ y) by ring,
    abs_neg] using hmv

private lemma map_coe_nnvolume_restrict_Iic (t : ℝ≥0) :
    (nnvolume.restrict (Iic t)).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Icc 0 (t : ℝ)) := by
  ext A hA
  rw [Measure.map_apply NNReal.continuous_coe.measurable hA,
    Measure.restrict_apply (NNReal.continuous_coe.measurable hA), nnvolume_apply,
    Measure.restrict_apply hA]
  congr 1; ext x; simp only [mem_image, mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
  exact ⟨fun ⟨u, ⟨hxA, hut⟩, hux⟩ ↦
      ⟨hux ▸ hxA, hux ▸ u.coe_nonneg, hux ▸ NNReal.coe_le_coe.mpr hut⟩,
    fun ⟨hxA, hx0, hxt⟩ ↦ ⟨⟨x, hx0⟩, ⟨hxA, NNReal.coe_le_coe.mp hxt⟩, rfl⟩⟩

private lemma intervalIntegral_toNNReal_eq_setIntegral_Iic (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal = ∫ u in Iic t, f u ∂nnvolume := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg, restrict_Ioc_eq_restrict_Icc,
    ← map_coe_nnvolume_restrict_Iic t,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe]

private lemma isStronglyProgressive_mono {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] {ℱ 𝒢 : Filtration ℝ≥0 mΩ} (hle : ℱ ≤ 𝒢) {u : ℝ≥0 → Ω → E}
    (hu : IsStronglyProgressive ℱ u) : IsStronglyProgressive 𝒢 u := fun t ↦
  (hu t).mono (MeasurableSpace.prod_mono le_rfl (hle t))

private lemma stronglyMeasurable_uncurry_of_progressive {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] {ℱ : Filtration ℝ≥0 mΩ}
    {u : ℝ≥0 → Ω → E} (hu : IsStronglyProgressive ℱ u) :
    StronglyMeasurable (Function.uncurry u) := by
  have hn (n : ℕ) : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ u (min p.1 (n : ℝ≥0)) p.2) := by
    have hsm : StronglyMeasurable[Subtype.instMeasurableSpace.prod mΩ]
        (fun p : Iic (n : ℝ≥0) × Ω ↦ u p.1 p.2) :=
      (hu (n : ℝ≥0)).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le (n : ℝ≥0)))
    exact hsm.comp_measurable
      (((measurable_fst.min measurable_const).subtype_mk (h := fun _ ↦ min_le_right _ _)).prodMk
        measurable_snd)
  refine stronglyMeasurable_of_tendsto atTop hn (tendsto_pi_nhds.mpr fun p ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge p.1
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n (hnN : N ≤ n) ↦ ?_)
  dsimp only [Function.uncurry_def]
  rw [min_eq_left (hN.trans (Nat.cast_le.mpr hnN))]

private lemma discounted_infinite_horizon_fubini {β m₀ Cm CD : ℝ} (hβ : 0 < β)
    {m D : ℝ → ℝ} (hm_sm : StronglyMeasurable m) (hD_sm : StronglyMeasurable D)
    (hm_bdd : ∀ t, |m t| ≤ Cm) (hD_bdd : ∀ t, |D t| ≤ CD)
    (hm_eq : ∀ t, 0 ≤ t → m t - m₀ = ∫ s in (0 : ℝ)..t, D s) :
    m₀ = ∫ t in Ioi (0 : ℝ), Real.exp (-β * t) * (β * m t - D t) := by
  let μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let K : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then β * Real.exp (-β * p.1) * D p.2 else 0
  have hK_sm : StronglyMeasurable K :=
    StronglyMeasurable.ite (isClosed_le continuous_snd continuous_fst).measurableSet
      (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).const_mul
        β).stronglyMeasurable.mul (hD_sm.comp_measurable measurable_snd))
      stronglyMeasurable_const
  have hK_int : Integrable K (μ.prod μ) := by
    rw [integrable_prod_iff hK_sm.aestronglyMeasurable]
    have h1 : ∀ t > (0 : ℝ), Integrable (fun s ↦ K (t, s)) μ := fun t ht ↦ by
      have heq : (fun s ↦ K (t, s)) = (Iic t).indicator (fun s ↦ β * Real.exp (-β * t) * D s) :=
        funext fun s ↦ by dsimp [K]; by_cases hs : s ≤ t <;> simp [hs]
      rw [heq, integrable_indicator_iff measurableSet_Iic]
      change Integrable (fun s ↦ β * Real.exp (-β * t) * D s) (μ.restrict (Iic t))
      dsimp only [μ]; rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
        ((intervalIntegrable_of_abs_le hD_sm hD_bdd 0 t).const_mul _)
    refine ⟨(ae_restrict_mem measurableSet_Ioi).mono h1, ?_⟩
    have hw : IntegrableOn (fun t : ℝ ↦ (β * max CD 0) * (t * Real.exp (-β * t))) (Ioi 0) volume :=
      IntegrableOn.congr_fun
        ((integrableOn_pow_mul_exp_neg_mul_Ioi 1 hβ).const_mul (β * max CD 0))
        (fun t _ ↦ by simp only [pow_one, neg_mul]) measurableSet_Ioi
    refine hw.mono' (hK_sm.norm.integral_prod_right').aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hnorm : (fun s ↦ ‖K (t, s)‖) =
        (Iic t).indicator (fun s ↦ β * Real.exp (-β * t) * |D s|) := funext fun s ↦ by
      dsimp [K]; by_cases hs : s ≤ t
      · simp [hs, abs_mul, abs_of_pos hβ, abs_of_pos (Real.exp_pos _)]
      · simp [hs]
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm,
      integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Iic_inter_Ioi, integral_const_mul]
    have hd_ioc : IntegrableOn (fun s ↦ |D s|) (Ioc 0 t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
        (intervalIntegrable_of_abs_le hD_sm hD_bdd 0 t).norm
    have hle : ∫ s in Ioc 0 t, |D s| ≤ max CD 0 * t := by
      have hm := setIntegral_mono_on hd_ioc (integrableOn_const (C := max CD 0) (by simp))
        measurableSet_Ioc fun s _ ↦ (hD_bdd s).trans (le_max_left _ _)
      simpa [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal ht.le, mul_comm] using hm
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)
  have hlhs : ∫ p, K p ∂(μ.prod μ) = ∫ t in Ioi (0 : ℝ), β * Real.exp (-β * t) * (m t - m₀) := by
    rw [integral_prod K hK_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have heq : (fun s ↦ K (t, s)) = (Iic t).indicator (fun s ↦ β * Real.exp (-β * t) * D s) :=
      funext fun s ↦ by dsimp [K]; by_cases hs : s ≤ t <;> simp [hs]
    rw [heq, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Iic_inter_Ioi, integral_const_mul, ← intervalIntegral.integral_of_le ht.le, hm_eq t ht.le]
  have hrhs : ∫ p, K p ∂(μ.prod μ) = ∫ s in Ioi (0 : ℝ), Real.exp (-β * s) * D s := by
    rw [integral_prod_symm K hK_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have heq : (fun t ↦ K (t, s)) = (Ici s).indicator (fun t ↦ (D s * β) * Real.exp (-β * t)) :=
      funext fun t ↦ by
        dsimp [K]
        by_cases ht : s ≤ t <;> [ (rw [ite_eq_left ht, indicator_of_mem ht]; ring); simp [ht]]
    rw [heq, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      show Ici s ∩ Ioi (0 : ℝ) = Ici s from inter_eq_left.mpr fun _ ht ↦ hs.trans_le ht,
      ← Measure.restrict_congr_set Ioi_ae_eq_Ici, integral_const_mul,
      integral_exp_mul_Ioi (neg_neg_of_pos hβ) s]
    field_simp [hβ.ne']
  have hebm_ioi := integrableOn_exp_mul_Ioi_of_abs_le hβ (hm_sm.const_mul β)
    (C := β * max Cm 0) fun t ↦ by
      rw [abs_mul, abs_of_pos hβ]
      exact mul_le_mul_of_nonneg_left ((hm_bdd t).trans (le_max_left _ _)) hβ.le
  have hed_ioi := integrableOn_exp_mul_Ioi_of_abs_le hβ hD_sm hD_bdd
  have hexp0 : ∫ t in Ioi (0 : ℝ), β * Real.exp (-β * t) = 1 := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hβ) 0]
    simp [hβ.ne']
  have hcexp_ioi : IntegrableOn (fun t ↦ m₀ * (β * Real.exp (-β * t))) (Ioi 0) volume :=
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hβ) 0).const_mul β).const_mul m₀
  have hbm_ioi : IntegrableOn (fun t ↦ β * Real.exp (-β * t) * m t) (Ioi 0) volume :=
    hebm_ioi.congr_fun (fun _ _ ↦ by dsimp only; ring) measurableSet_Ioi
  have hlhs_split : ∫ t in Ioi (0 : ℝ), β * Real.exp (-β * t) * (m t - m₀) =
      (∫ t in Ioi (0 : ℝ), Real.exp (-β * t) * (β * m t)) - m₀ := by
    have heq : (fun t ↦ β * Real.exp (-β * t) * (m t - m₀)) =
        fun t ↦ β * Real.exp (-β * t) * m t - m₀ * (β * Real.exp (-β * t)) := funext fun _ ↦ by ring
    rw [heq, integral_sub hbm_ioi hcexp_ioi, integral_const_mul, hexp0, mul_one]
    exact congrArg (· - m₀) (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring)
  have hrhs_sub : ∫ t in Ioi (0 : ℝ), Real.exp (-β * t) * (β * m t - D t) =
      (∫ t in Ioi (0 : ℝ), Real.exp (-β * t) * (β * m t)) -
        ∫ t in Ioi (0 : ℝ), Real.exp (-β * t) * D t := by
    rw [← integral_sub hebm_ioi hed_ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  linarith [hlhs, hrhs, hlhs_split, hrhs_sub]

private lemma controlled_state_regularity
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝒢 : Filtration ℝ≥0 mΩ}
    {Wc α Yc : ℝ≥0 → Ω → ℝ} (hWc : IsFilteredPreBrownianReal 𝒢 Wc P)
    (hWc_cont : ∀ ω, Continuous (fun t ↦ Wc t ω))
    (hα_prog : IsStronglyProgressive 𝒢 α) {M : ℝ} (hα_bdd : ∀ t ω, |α t ω| ≤ M)
    {σ x₀ : ℝ} (hYc_def : ∀ t ω, Yc t ω =
      x₀ + (∫ s in (0 : ℝ)..(t : ℝ), α s.toNNReal ω) + σ * (Wc t ω - Wc 0 ω)) :
    (∀ ω, Continuous (fun u ↦ Yc u ω)) ∧ StronglyAdapted 𝒢 Yc ∧ IsStronglyPredictable 𝒢 Yc := by
  have hα_meas : StronglyMeasurable (Function.uncurry α) :=
    stronglyMeasurable_uncurry_of_progressive hα_prog
  have hYc_cont (ω : Ω) : Continuous (fun u ↦ Yc u ω) := by
    have h_int_loc (a b : ℝ) := intervalIntegrable_of_abs_le
      (hα_meas.comp_measurable (measurable_real_toNNReal.prodMk measurable_const))
      (fun s ↦ hα_bdd s.toNNReal ω) a b
    have hprim := intervalIntegral.continuous_primitive h_int_loc 0
    rw [funext fun u ↦ hYc_def u ω]
    exact (continuous_const.add (hprim.comp NNReal.continuous_coe)).add
      (continuous_const.mul ((hWc_cont ω).sub continuous_const))
  have hYc_sad : StronglyAdapted 𝒢 Yc := fun u ↦ by
    have hint := hα_prog.stronglyAdapted_timeIntegral u
    have hW0 : StronglyMeasurable[𝒢 u] (Wc 0) :=
      (hWc.adapted 0).stronglyMeasurable.mono (𝒢.mono (zero_le : (0 : ℝ≥0) ≤ u))
    rw [funext fun ω ↦ hYc_def u ω]
    exact (stronglyMeasurable_const.add hint).add
      (((hWc.adapted u).stronglyMeasurable.sub hW0).const_mul σ)
  exact ⟨hYc_cont, hYc_sad, hYc_sad.isStronglyPredictable_of_continuous hYc_cont⟩

private lemma ito_expectation_const_vol
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝒢 : Filtration ℝ≥0 mΩ}
    {W b Xc : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hXc_pred : IsStronglyPredictable 𝒢 Xc) (hXc_cont : ∀ ω, Continuous (fun t ↦ Xc t ω))
    (hb_prog : IsStronglyProgressive 𝒢 b) {M : ℝ} (hb_bdd : ∀ t ω, |b t ω| ≤ M)
    {σ : ℝ} (t₀ : ℝ≥0)
    (hXc_eq : ∀ᵐ ω ∂P, ∀ s ≤ t₀, Xc s ω =
      Xc 0 ω + (∫ u in (0 : ℝ)..(s : ℝ), b u.toNNReal ω) + σ * (W s ω - W 0 ω))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hf_per : Function.Periodic f (2 * Real.pi)) :
    (∫ ω, f (Xc t₀ ω) ∂P) - (∫ ω, f (Xc 0 ω) ∂P) =
      ∫ s in (0 : ℝ)..(t₀ : ℝ), ∫ ω, (deriv f (Xc s.toNNReal ω) * b s.toNNReal ω +
        (σ ^ 2 / 2) * deriv (deriv f) (Xc s.toNNReal ω)) ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hb_meas : StronglyMeasurable (Function.uncurry b) :=
    stronglyMeasurable_uncurry_of_progressive hb_prog
  have hXc_meas : StronglyMeasurable (Function.uncurry Xc) := hXc_pred.mono 𝒢.predictable_le_prod
  let σ_proc : ℝ≥0 → Ω → ℝ := fun _ _ ↦ σ
  have hσ_bi : BrownianIntegrable 𝒢 P σ_proc :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const σ⟩
  have : IsFiniteMeasure (nnvolume.restrict (Iic t₀)) := ⟨by simp⟩
  have hb_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic t₀) nnvolume := .of_forall fun ω ↦
    integrable_of_abs_le (hb_meas.comp_measurable (measurable_id.prodMk measurable_const))
      fun s ↦ hb_bdd s ω
  have hXc_semi : ∀ᵐ ω ∂P, ∀ s ≤ t₀,
      Xc s ω = Xc 0 ω + hW.localItoIntegral σ_proc s ω + ∫ u in Iic s, b u ω ∂nnvolume := by
    filter_upwards [hXc_eq, hW.localItoIntegral_eq_itoIntegral_indist hc hσ_bi,
      hW.itoIntegral_const_indist hc stronglyMeasurable_const (memLp_const σ)]
      with ω heq hloc hc_ind s hs
    rw [heq s hs, hloc s, hc_ind s, ← intervalIntegral_toNNReal_eq_setIntegral_Iic]; ring
  have hito := hW.ito_formula_contDiff_predictable hc hf (T := t₀)
    hXc_pred (.of_forall hXc_cont) hσ_bi.locallyBrownianIntegrable hb_int hXc_semi
  obtain ⟨Cf, _, hCf⟩ := exists_abs_le_of_continuous_periodic hf.continuous hf_per
  obtain ⟨Cdf, hCdf0, hCdf⟩ := exists_abs_le_of_continuous_periodic
    (hf.continuous_deriv (by norm_num)) hf_per.deriv
  obtain ⟨Cddf, _, hCddf⟩ := exists_abs_le_of_continuous_periodic
    ((contDiff_succ_iff_deriv.mp hf).2.2.continuous_deriv le_rfl) hf_per.deriv.deriv
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv f (Xc s ω) * σ
  have hH_pred : IsStronglyPredictable 𝒢 H := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
    exact ((hf.continuous_deriv (by norm_num)).stronglyMeasurable.comp_measurable
      hXc_pred.measurable).mul stronglyMeasurable_const
  have hH_bi : BrownianIntegrable 𝒢 P H := by
    refine ⟨hH_pred, fun S ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 S)) := ⟨by simp⟩
    exact MemLp.of_bound (hH_pred.mono 𝒢.predictable_le_prod).aestronglyMeasurable (Cdf * |σ|)
      (.of_forall fun p ↦ by
        change ‖deriv f (Xc p.1 p.2) * σ‖ ≤ Cdf * |σ|
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hCdf _) (abs_nonneg _))
  let D_fn : ℝ≥0 × Ω → ℝ := fun p ↦
    deriv f (Xc p.1 p.2) * b p.1 p.2 + (1 / 2) * deriv (deriv f) (Xc p.1 p.2) * σ ^ 2
  have hD_sm : StronglyMeasurable D_fn :=
    (((hf.continuous_deriv (by norm_num)).comp_stronglyMeasurable hXc_meas).mul hb_meas).add
      ((((contDiff_succ_iff_deriv.mp hf).2.2.continuous_deriv le_rfl).comp_stronglyMeasurable
        hXc_meas |>.const_mul (1 / 2)).mul stronglyMeasurable_const)
  have hD_int_prod : Integrable D_fn ((nnvolume.restrict (Iic t₀)).prod P) :=
    integrable_of_abs_le hD_sm (C := Cdf * M + (1 / 2) * Cddf * σ ^ 2) fun p ↦ by
      dsimp only [D_fn]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul (hCdf _) (hb_bdd _ _) (abs_nonneg _) hCdf0
      · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg (sq_nonneg σ)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hCddf _) (by positivity)) (sq_nonneg _)
  have hae_eval : (fun ω ↦ f (Xc t₀ ω) - f (Xc 0 ω)) =ᵐ[P]
      fun ω ↦ hW.itoIntegral H t₀ ω + ∫ s in Iic t₀, D_fn (s, ω) ∂nnvolume := by
    filter_upwards [hito, (hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi).ae_eq_eval t₀]
      with ω h1 h2
    have h1_t₀ := h1 t₀ le_rfl; rwa [h2] at h1_t₀
  have hf_int (u : ℝ≥0) : Integrable (fun ω ↦ f (Xc u ω)) P :=
    integrable_of_abs_le
      (hf.continuous.comp_stronglyMeasurable ((hXc_pred.stronglyAdapted u).mono (𝒢.le u)))
      fun _ ↦ hCf _
  have hito_int := (hW.memLp_itoIntegral hc hH_bi t₀).integrable one_le_two
  have hexp := integral_congr_ae hae_eval
  rw [integral_sub (hf_int t₀) (hf_int 0), integral_add hito_int hD_int_prod.integral_prod_right,
    hW.integral_itoIntegral_eq_zero hc hH_bi t₀, zero_add,
    ← integral_prod_symm D_fn hD_int_prod, integral_prod D_fn hD_int_prod,
    ← intervalIntegral_toNNReal_eq_setIntegral_Iic (fun s ↦ ∫ ω, D_fn (s, ω) ∂P) t₀] at hexp
  rw [hexp]
  exact intervalIntegral.integral_congr fun s _ ↦
    integral_congr_ae (.of_forall fun ω ↦ by dsimp [D_fn]; ring)

private lemma discounted_ito_hjb_infinite_horizon
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝒢 : Filtration ℝ≥0 mΩ}
    {Wc α Yc : ℝ≥0 → Ω → ℝ} (hWc : IsFilteredPreBrownianReal 𝒢 Wc P)
    (hWc_cont : ∀ ω, Continuous (fun t ↦ Wc t ω))
    (hα_prog : IsStronglyProgressive 𝒢 α) {M : ℝ} (hM0 : 0 ≤ M)
    (hα_bdd : ∀ t ω, |α t ω| ≤ M) {β σ x₀ : ℝ} (hβ : 0 < β)
    (hYc_def : ∀ t ω, Yc t ω =
      x₀ + (∫ s in (0 : ℝ)..(t : ℝ), α s.toNNReal ω) + σ * (Wc t ω - Wc 0 ω))
    {φ L : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_per : Function.Periodic φ (2 * Real.pi))
    (hL : Continuous L) (hL_per : Function.Periodic L (2 * Real.pi))
    (hHJB : ∀ x, β * φ x - (σ ^ 2 / 2) * deriv (deriv φ) x + (1 / 2) * (deriv φ x) ^ 2 = L x) :
    φ x₀ =
      (∫ t in Ioi (0 : ℝ), Real.exp (-β * t) *
          ∫ ω, (L (Yc t.toNNReal ω) + (1 / 2) * (α t.toNNReal ω) ^ 2) ∂P) -
        ∫ t in Ioi (0 : ℝ), Real.exp (-β * t) *
          ∫ ω, ((1 / 2) * (α t.toNNReal ω + deriv φ (Yc t.toNNReal ω)) ^ 2) ∂P := by
  have : IsProbabilityMeasure P := (hWc.hasLaw_eval 0).isProbabilityMeasure
  have hα_meas : StronglyMeasurable (Function.uncurry α) :=
    stronglyMeasurable_uncurry_of_progressive hα_prog
  obtain ⟨hYc_cont, hYc_sad, hYc_pred⟩ :=
    controlled_state_regularity hWc hWc_cont hα_prog hα_bdd hYc_def
  have h_pair_meas : Measurable (fun p : ℝ × Ω ↦ (p.1.toNNReal, p.2)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  have hYc_real_sm : StronglyMeasurable (fun p : ℝ × Ω ↦ Yc p.1.toNNReal p.2) :=
    (hYc_pred.mono 𝒢.predictable_le_prod).comp_measurable h_pair_meas
  have hα_real_sm : StronglyMeasurable (fun p : ℝ × Ω ↦ α p.1.toNNReal p.2) :=
    hα_meas.comp_measurable h_pair_meas
  obtain ⟨Cφ, _, hCφ⟩ := exists_abs_le_of_continuous_periodic hφ.continuous hφ_per
  obtain ⟨Cdφ, hCdφ0, hCdφ⟩ := exists_abs_le_of_continuous_periodic
    (hφ.continuous_deriv (by norm_num)) hφ_per.deriv
  obtain ⟨Cddφ, _, hCddφ⟩ := exists_abs_le_of_continuous_periodic
    ((contDiff_succ_iff_deriv.mp hφ).2.2.continuous_deriv le_rfl) hφ_per.deriv.deriv
  obtain ⟨CL, _, hCL⟩ := exists_abs_le_of_continuous_periodic hL hL_per
  let m : ℝ → ℝ := fun t ↦ ∫ ω, φ (Yc t.toNNReal ω) ∂P
  let D : ℝ → ℝ := fun s ↦ ∫ ω, (deriv φ (Yc s.toNNReal ω) * α s.toNNReal ω +
    (σ ^ 2 / 2) * deriv (deriv φ) (Yc s.toNNReal ω)) ∂P
  have hm_eq (t : ℝ) (ht : 0 ≤ t) : m t - φ x₀ = ∫ s in (0 : ℝ)..t, D s := by
    have heq := ito_expectation_const_vol hWc (.of_forall hWc_cont) hYc_pred hYc_cont
      hα_prog hα_bdd t.toNNReal (.of_forall fun ω s _ ↦ by
        rw [hYc_def s ω, show Yc 0 ω = x₀ by simp [hYc_def 0 ω]]) hφ hφ_per
    simpa only [m, D, show Yc 0 = fun _ ↦ x₀ from funext fun ω ↦ by simp [hYc_def 0 ω],
      integral_const, probReal_univ, one_smul, Real.coe_toNNReal t ht] using heq
  have hm_sm : StronglyMeasurable m :=
    (hφ.continuous.comp_stronglyMeasurable hYc_real_sm).integral_prod_right'
  have hD_sm : StronglyMeasurable D :=
    ((((hφ.continuous_deriv (by norm_num)).comp_stronglyMeasurable hYc_real_sm).mul hα_real_sm).add
      ((((contDiff_succ_iff_deriv.mp hφ).2.2.continuous_deriv le_rfl).comp_stronglyMeasurable
        hYc_real_sm).const_mul (σ ^ 2 / 2))).integral_prod_right'
  let CD : ℝ := Cdφ * M + (σ ^ 2 / 2) * Cddφ
  have hD_pt_bdd (s : ℝ≥0) (ω : Ω) :
      |deriv φ (Yc s ω) * α s ω + (σ ^ 2 / 2) * deriv (deriv φ) (Yc s ω)| ≤ CD :=
    (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul]; exact mul_le_mul (hCdφ _) (hα_bdd _ _) (abs_nonneg _) hCdφ0)
      (by rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ σ ^ 2 / 2)]
          exact mul_le_mul_of_nonneg_left (hCddφ _) (by positivity)))
  have hid := discounted_infinite_horizon_fubini hβ hm_sm hD_sm
    (fun _ ↦ abs_integral_prob_le fun _ ↦ hCφ _)
    (fun s ↦ abs_integral_prob_le (hD_pt_bdd s.toNNReal)) hm_eq
  have h_running_bdd (t : ℝ≥0) (ω : Ω) :
      |L (Yc t ω) + (1 / 2) * (α t ω) ^ 2| ≤ CL + (1 / 2) * M ^ 2 := by
    refine (abs_add_le _ _).trans (add_le_add (hCL _) ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr (by rw [abs_of_nonneg hM0]; exact hα_bdd _ _)) (by positivity)
  have h_gap_bdd (t : ℝ≥0) (ω : Ω) :
      |(1 / 2) * (α t ω + deriv φ (Yc t ω)) ^ 2| ≤ (1 / 2) * (M + Cdφ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (by positivity)
    rw [abs_of_nonneg (by positivity : 0 ≤ M + Cdφ)]
    exact (abs_add_le _ _).trans (add_le_add (hα_bdd _ _) (hCdφ _))
  have hg₁_int : IntegrableOn (fun t ↦ Real.exp (-β * t) *
      ∫ ω, (L (Yc t.toNNReal ω) + (1 / 2) * (α t.toNNReal ω) ^ 2) ∂P) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi_of_abs_le hβ
      (((hL.comp_stronglyMeasurable hYc_real_sm).add
        (stronglyMeasurable_const.mul (hα_real_sm.pow 2))).integral_prod_right')
      (fun t ↦ abs_integral_prob_le (h_running_bdd t.toNNReal))
  have hg₂_int : IntegrableOn (fun t ↦ Real.exp (-β * t) *
      ∫ ω, ((1 / 2) * (α t.toNNReal ω + deriv φ (Yc t.toNNReal ω)) ^ 2) ∂P) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi_of_abs_le hβ
      ((stronglyMeasurable_const.mul
        ((hα_real_sm.add ((hφ.continuous_deriv (by norm_num)).comp_stronglyMeasurable
          hYc_real_sm)).pow 2)).integral_prod_right')
      (fun t ↦ abs_integral_prob_le (h_gap_bdd t.toNNReal))
  rw [hid, ← integral_sub hg₁_int hg₂_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hY_t := (hYc_sad t.toNNReal).mono (𝒢.le _)
  have hα_t : StronglyMeasurable (α t.toNNReal) :=
    hα_meas.comp_measurable (measurable_const.prodMk measurable_id)
  have hφ_t : Integrable (fun ω ↦ φ (Yc t.toNNReal ω)) P :=
    integrable_of_abs_le (hφ.continuous.comp_stronglyMeasurable hY_t) fun _ ↦ hCφ _
  have hD_t : Integrable (fun ω ↦ deriv φ (Yc t.toNNReal ω) * α t.toNNReal ω +
      (σ ^ 2 / 2) * deriv (deriv φ) (Yc t.toNNReal ω)) P :=
    integrable_of_abs_le
      ((((hφ.continuous_deriv (by norm_num)).comp_stronglyMeasurable hY_t).mul hα_t).add
        ((((contDiff_succ_iff_deriv.mp hφ).2.2.continuous_deriv le_rfl).comp_stronglyMeasurable
          hY_t).const_mul (σ ^ 2 / 2))) (hD_pt_bdd t.toNNReal)
  have h1 : Integrable (fun ω ↦ L (Yc t.toNNReal ω) + (1 / 2) * (α t.toNNReal ω) ^ 2) P :=
    integrable_of_abs_le
      ((hL.comp_stronglyMeasurable hY_t).add (stronglyMeasurable_const.mul (hα_t.pow 2)))
      (h_running_bdd t.toNNReal)
  have h2 : Integrable (fun ω ↦ (1 / 2) * (α t.toNNReal ω + deriv φ (Yc t.toNNReal ω)) ^ 2) P :=
    integrable_of_abs_le
      (stronglyMeasurable_const.mul
        ((hα_t.add ((hφ.continuous_deriv (by norm_num)).comp_stronglyMeasurable hY_t)).pow 2))
      (h_gap_bdd t.toNNReal)
  dsimp only [m, D]
  rw [← mul_sub, ← integral_const_mul, ← integral_sub (hφ_t.const_mul β) hD_t,
    ← integral_sub h1 h2]
  exact congrArg (Real.exp (-β * t) * ·)
    (integral_congr_ae (.of_forall fun ω ↦ by linarith [hHJB (Yc t.toNNReal ω)]))

/-- **Infinite-horizon discounted stochastic control verification (lower bound)**: if `0 < β`,
`φ` is `C²` and `2π`-periodic, `L` is continuous and `2π`-periodic, and `φ` solves the stationary
Hamilton–Jacobi–Bellman equation `β φ(x) - (σ² / 2) φ''(x) + (1 / 2) (φ'(x))² = L(x)` on `ℝ`, then
for any filtered Brownian motion `W` with `P`-almost-surely continuous paths, any uniformly bounded
progressively measurable control `α`, and any state process `X` satisfying
`X t ω = x₀ + ∫_0^t α_s ω ds + σ (W t ω - W 0 ω)` `P`-almost surely, `φ x₀` bounds the expected
infinite-horizon `β`-discounted quadratic-control cost from below. -/
theorem discounted_control_verification_le {β σ : ℝ} (hβ : 0 < β)
    {φ L : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_per : Function.Periodic φ (2 * Real.pi))
    (hL : Continuous L) (hL_per : Function.Periodic L (2 * Real.pi))
    (hHJB : ∀ x, β * φ x - (σ ^ 2 / 2) * deriv (deriv φ) x + (1 / 2) * (deriv φ x) ^ 2 = L x)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W α X : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hα_prog : IsStronglyProgressive ℱ α) (hα_bdd : ∃ M : ℝ, ∀ t ω, |α t ω| ≤ M)
    {x₀ : ℝ} (hX : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = x₀ + (∫ s in (0 : ℝ)..(t : ℝ), α s.toNNReal ω) + σ * (W t ω - W 0 ω)) :
    φ x₀ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-β * t) *
      ∫ ω, (L (X t.toNNReal ω) + (1 / 2) * (α t.toNNReal ω) ^ 2) ∂P := by
  rcases hα_bdd with ⟨M₀, hM₀⟩
  have hα_M (t : ℝ≥0) (ω : Ω) : |α t ω| ≤ max M₀ 0 := (hM₀ t ω).trans (le_max_left M₀ 0)
  let 𝒢 := ℱ.ambientNullAugmentation P
  obtain ⟨Wc, hWc_ad, hWc_cont, hWc_ind⟩ :=
    exists_continuous_adapted_ambientNullAugmentation hW.adapted hc
  have hWc : IsFilteredPreBrownianReal 𝒢 Wc P :=
    hW.ambientNullAugmentation.congr hWc_ad fun t ↦ (hWc_ind.ae_eq_eval t).symm
  have hα_prog' : IsStronglyProgressive 𝒢 α :=
    isStronglyProgressive_mono (ℱ.le_ambientNullAugmentation P) hα_prog
  let Yc (t : ℝ≥0) (ω : Ω) : ℝ :=
    x₀ + (∫ s in (0 : ℝ)..(t : ℝ), α s.toNNReal ω) + σ * (Wc t ω - Wc 0 ω)
  have hYc_def (t : ℝ≥0) (ω : Ω) : Yc t ω =
      x₀ + (∫ s in (0 : ℝ)..(t : ℝ), α s.toNNReal ω) + σ * (Wc t ω - Wc 0 ω) := rfl
  have hid := discounted_ito_hjb_infinite_horizon hWc hWc_cont hα_prog' (le_max_right M₀ 0) hα_M
    hβ hYc_def hφ hφ_per hL hL_per hHJB
  have hgap_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-β * t) *
      ∫ ω, ((1 / 2) * (α t.toNNReal ω + deriv φ (Yc t.toNNReal ω)) ^ 2) ∂P :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ by positivity)
  have hcost_eq : (∫ t in Ioi (0 : ℝ), Real.exp (-β * t) *
      ∫ ω, (L (Yc t.toNNReal ω) + (1 / 2) * (α t.toNNReal ω) ^ 2) ∂P) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-β * t) *
        ∫ ω, (L (X t.toNNReal ω) + (1 / 2) * (α t.toNNReal ω) ^ 2) ∂P := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrArg (Real.exp (-β * t) * ·)
      (integral_congr_ae ?_)
    filter_upwards [hWc_ind, hX] with ω hWω hXω
    have hYX : Yc t.toNNReal ω = X t.toNNReal ω := by
      dsimp only [Yc]; rw [hWω t.toNNReal, hWω 0, hXω t.toNNReal]
    rw [hYX]
  linarith [hid, hgap_nn, hcost_eq]

/-- **Infinite-horizon discounted stochastic control optimality**: under the hypotheses of
`discounted_control_verification_le`, the pathwise feedback diffusion
`XStar t ω = pathwiseAdditiveSDESolution (fun x ↦ -deriv φ x) x₀ (fun s ↦ σ * W s ω) t` with
feedback control `αStar t ω = -deriv φ (XStar t ω)` attains equality `φ x₀ = J(αStar)`. -/
theorem discounted_control_verification_eq_optimal {β σ : ℝ} (hβ : 0 < β)
    {φ L : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_per : Function.Periodic φ (2 * Real.pi))
    (hL : Continuous L) (hL_per : Function.Periodic L (2 * Real.pi))
    (hHJB : ∀ x, β * φ x - (σ ^ 2 / 2) * deriv (deriv φ) x + (1 / 2) * (deriv φ x) ^ 2 = L x)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (x₀ : ℝ) :
    let XStar : ℝ≥0 → Ω → ℝ := fun t ω ↦
      pathwiseAdditiveSDESolution (fun x ↦ -deriv φ x) x₀ (fun s ↦ σ * W s ω) t
    let αStar : ℝ≥0 → Ω → ℝ := fun t ω ↦ -deriv φ (XStar t ω)
    φ x₀ = ∫ t in Ioi (0 : ℝ), Real.exp (-β * t) *
      ∫ ω, (L (XStar t.toNNReal ω) + (1 / 2) * (αStar t.toNNReal ω) ^ 2) ∂P := by
  dsimp only
  obtain ⟨K, hK0, hK_lip⟩ := exists_lipschitz_neg_deriv_of_contDiff_two_periodic hφ hφ_per
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_continuous_periodic
    (hφ.continuous_deriv (by norm_num)) hφ_per.deriv
  let 𝒢 := ℱ.ambientNullAugmentation P
  obtain ⟨Wc, hWc_ad, hWc_cont, hWc_ind⟩ :=
    exists_continuous_adapted_ambientNullAugmentation hW.adapted hc
  have hWc : IsFilteredPreBrownianReal 𝒢 Wc P :=
    hW.ambientNullAugmentation.congr hWc_ad fun t ↦ (hWc_ind.ae_eq_eval t).symm
  let Yc (t : ℝ≥0) (ω : Ω) : ℝ :=
    pathwiseAdditiveSDESolution (fun x ↦ -deriv φ x) x₀ (fun s ↦ σ * Wc s ω) t
  let αc (t : ℝ≥0) (ω : Ω) : ℝ := -deriv φ (Yc t ω)
  have hYc_sol (ω : Ω) : SolvesPathwiseAdditiveSDE (fun x ↦ -deriv φ x) x₀
      (fun s ↦ σ * Wc s ω) (fun t ↦ Yc t ω) :=
    solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution hK0 hK_lip x₀
      (continuous_const.mul (hWc_cont ω))
  have hYc_sad : StronglyAdapted 𝒢 Yc :=
    stronglyAdapted_pathwiseAdditiveSDESolution hK0 hK_lip x₀
      (fun t ↦ (hWc_ad t).stronglyMeasurable.const_mul σ)
      (fun ω ↦ continuous_const.mul (hWc_cont ω))
  have hYc_pred : IsStronglyPredictable 𝒢 Yc :=
    hYc_sad.isStronglyPredictable_of_continuous fun ω ↦ (hYc_sol ω).continuous
  have hαc_pred : IsStronglyPredictable 𝒢 αc := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
    exact (hφ.continuous_deriv (by norm_num)).neg.stronglyMeasurable.comp_measurable
      hYc_pred.measurable
  have hαc_bdd (t : ℝ≥0) (ω : Ω) : |αc t ω| ≤ M := by dsimp [αc]; rw [abs_neg]; exact hM _
  have hYc_def (t : ℝ≥0) (ω : Ω) : Yc t ω =
      x₀ + (∫ s in (0 : ℝ)..(t : ℝ), αc s.toNNReal ω) + σ * (Wc t ω - Wc 0 ω) := by
    have h := (hYc_sol ω).eq_at t; dsimp [αc] at h ⊢; linarith
  have hid := discounted_ito_hjb_infinite_horizon hWc hWc_cont hαc_pred.isStronglyProgressive
    hM0 hαc_bdd hβ hYc_def hφ hφ_per hL hL_per hHJB
  have hgap_zero : (∫ t in Ioi (0 : ℝ), Real.exp (-β * t) *
      ∫ ω, ((1 / 2) * (αc t.toNNReal ω + deriv φ (Yc t.toNNReal ω)) ^ 2) ∂P) = 0 := by simp [αc]
  rw [hgap_zero, sub_zero] at hid; rw [hid]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrArg (Real.exp (-β * t) * ·)
    (integral_congr_ae ?_)
  filter_upwards [hWc_ind] with ω hWω
  have hdrv : (fun s ↦ σ * Wc s ω) = fun s ↦ σ * W s ω := funext fun s ↦ by rw [hWω s]
  dsimp [Yc, αc]; rw [hdrv]

/-- **Invariant-law Fokker–Planck bridge**: if `X` is an `ℱ`-adapted process solving the pathwise
additive-noise SDE `dX_t = -φ'(X_t) dt + σ dW_t` `P`-almost surely and its circle projection
`(X t · : AddCircle (2 * Real.pi))` has time-independent law `μ` for all `t ≥ 0`, then `μ`
satisfies `IsPeriodicStationaryFokkerPlanck σ φ μ`. -/
theorem isPeriodicStationaryFokkerPlanck_of_stationary_sde {σ : ℝ}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_per : Function.Periodic φ (2 * Real.pi))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hX_ad : Adapted ℱ X)
    (hX_sde : ∀ᵐ ω ∂P,
      SolvesPathwiseAdditiveSDE (fun x ↦ -deriv φ x) (X 0 ω) (fun s ↦ σ * W s ω) (fun s ↦ X s ω))
    {μ : Measure (AddCircle (2 * Real.pi))}
    (hμ : ∀ t : ℝ≥0, P.map (fun ω ↦ (X t ω : AddCircle (2 * Real.pi))) = μ) :
    IsPeriodicStationaryFokkerPlanck σ φ μ := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [isPeriodicStationaryFokkerPlanck_iff]; intro g hg hg_per
  let 𝒢 := ℱ.ambientNullAugmentation P
  obtain ⟨Xc, hXc_ad, hXc_cont, hXc_ind⟩ :=
    exists_continuous_adapted_ambientNullAugmentation hX_ad (hX_sde.mono fun _ h ↦ h.continuous)
  have hXc_pred : IsStronglyPredictable 𝒢 Xc :=
    (show StronglyAdapted 𝒢 Xc from fun t ↦ (hXc_ad t).stronglyMeasurable)
      |>.isStronglyPredictable_of_continuous hXc_cont
  obtain ⟨Cdφ, _, hCdφ⟩ := exists_abs_le_of_continuous_periodic
    (hφ.continuous_deriv (by norm_num)) hφ_per.deriv
  let b : ℝ≥0 → Ω → ℝ := fun s ω ↦ -deriv φ (Xc s ω)
  have hb_pred : IsStronglyPredictable 𝒢 b := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
    exact (hφ.continuous_deriv (by norm_num)).neg.stronglyMeasurable.comp_measurable
      hXc_pred.measurable
  have hb_bdd (t : ℝ≥0) (ω : Ω) : |b t ω| ≤ Cdφ := by dsimp [b]; rw [abs_neg]; exact hCdφ _
  have hXc_eq : ∀ᵐ ω ∂P, ∀ s ≤ (1 : ℝ≥0), Xc s ω =
      Xc 0 ω + (∫ u in (0 : ℝ)..(s : ℝ), b u.toNNReal ω) + σ * (W s ω - W 0 ω) := by
    filter_upwards [hXc_ind, hX_sde] with ω hXeq hsde s _
    have hint_eq := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := (s : ℝ))
      fun u _ ↦ (show -deriv φ (X u.toNNReal ω) = b u.toNNReal ω by dsimp [b]; rw [hXeq _])
    rw [hXeq s, hsde.eq_at s, (hXeq 0).symm, hint_eq]; ring
  have hito := ito_expectation_const_vol hW.ambientNullAugmentation hc hXc_pred hXc_cont
    hb_pred.isStronglyProgressive hb_bdd 1 hXc_eq hg hg_per
  have hg_law (t : ℝ≥0) : ∫ ω, g (Xc t ω) ∂P = ∫ θ, circleEval g θ ∂μ := by
    have hae_t : (fun ω ↦ g (Xc t ω)) =ᵐ[P]
        fun ω ↦ circleEval g (X t ω : AddCircle (2 * Real.pi)) :=
      (hXc_ind.ae_eq_eval t).mono fun _ hω ↦ by dsimp only; rw [hω, circleEval_coe hg_per]
    have hmX : AEMeasurable (fun ω ↦ (X t ω : AddCircle (2 * Real.pi))) P :=
      (AddCircle.measurable_mk'.comp ((hX_ad t).mono (ℱ.le t) le_rfl)).aemeasurable
    rw [integral_congr_ae hae_t, ← hμ t,
      integral_map hmX (continuous_circleEval hg.continuous hg_per).aestronglyMeasurable]
  rw [hg_law 1, hg_law 0, sub_self, NNReal.coe_one] at hito
  let ψ : AddCircle (2 * Real.pi) → ℝ := fun θ ↦
    (σ ^ 2 / 2) * circleEval (deriv (deriv g)) θ -
      circleEval (deriv φ) θ * circleEval (deriv g) θ
  have hψ_cont : Continuous ψ := by
    have := continuous_circleEval
      ((contDiff_succ_iff_deriv.mp hg).2.2.continuous_deriv le_rfl) hg_per.deriv.deriv
    have := continuous_circleEval (hφ.continuous_deriv (by norm_num)) hφ_per.deriv
    have := continuous_circleEval (hg.continuous_deriv (by norm_num)) hg_per.deriv
    dsimp [ψ]; fun_prop
  have hslice (s : ℝ) : (∫ ω, (deriv g (Xc s.toNNReal ω) * b s.toNNReal ω +
      (σ ^ 2 / 2) * deriv (deriv g) (Xc s.toNNReal ω)) ∂P) = ∫ θ, ψ θ ∂μ := by
    have hae_s : (fun ω ↦ deriv g (Xc s.toNNReal ω) * b s.toNNReal ω +
        (σ ^ 2 / 2) * deriv (deriv g) (Xc s.toNNReal ω)) =ᵐ[P]
        fun ω ↦ ψ (X s.toNNReal ω : AddCircle (2 * Real.pi)) :=
      (hXc_ind.ae_eq_eval s.toNNReal).mono fun _ hω ↦ by
        dsimp only [b, ψ]
        rw [circleEval_coe hg_per.deriv.deriv, circleEval_coe hφ_per.deriv,
          circleEval_coe hg_per.deriv, hω]; ring
    have hmX : AEMeasurable (fun ω ↦ (X s.toNNReal ω : AddCircle (2 * Real.pi))) P :=
      (AddCircle.measurable_mk'.comp
        ((hX_ad s.toNNReal).mono (ℱ.le s.toNNReal) le_rfl)).aemeasurable
    rw [integral_congr_ae hae_s, ← hμ s.toNNReal, integral_map hmX hψ_cont.aestronglyMeasurable]
  simp_rw [hslice, intervalIntegral.integral_const, sub_zero, one_smul] at hito
  exact hito.symm

/-- **Uniqueness of the stationary SDE circle law**: under the hypotheses of
`isPeriodicStationaryFokkerPlanck_of_stationary_sde` with `0 < σ`,
`μ = periodicGibbsMeasure σ φ`. -/
theorem eq_periodicGibbsMeasure_of_stationary_sde {σ : ℝ} (hσ : 0 < σ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_per : Function.Periodic φ (2 * Real.pi))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hX_ad : Adapted ℱ X)
    (hX_sde : ∀ᵐ ω ∂P,
      SolvesPathwiseAdditiveSDE (fun x ↦ -deriv φ x) (X 0 ω) (fun s ↦ σ * W s ω) (fun s ↦ X s ω))
    {μ : Measure (AddCircle (2 * Real.pi))}
    (hμ : ∀ t : ℝ≥0, P.map (fun ω ↦ (X t ω : AddCircle (2 * Real.pi))) = μ) :
    μ = periodicGibbsMeasure σ φ := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hm0 : Measurable (fun ω ↦ (X 0 ω : AddCircle (2 * Real.pi))) :=
    AddCircle.measurable_mk'.comp ((hX_ad 0).mono (ℱ.le 0) le_rfl)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_iff.mpr (by
    rw [← hμ 0, Measure.map_apply hm0 MeasurableSet.univ, preimage_univ, measure_univ])
  exact (isPeriodicStationaryFokkerPlanck_iff_eq_periodicGibbsMeasure hσ hφ hφ_per μ).mp
    (isPeriodicStationaryFokkerPlanck_of_stationary_sde hφ hφ_per hW hc hX_ad hX_sde hμ)

end DiscountedControlVerification

/-! ### Section 4: Equilibrium and optimal-control witnesses -/

section Witnesses

/-- At zero potential `φ = 0`, the periodic Gibbs partition function equals `2 * Real.pi`. -/
@[simp, grind =] theorem periodicGibbsZ_zero (σ : ℝ) : periodicGibbsZ σ (fun _ ↦ 0) = 2 * Real.pi :=
  by simp [periodicGibbsZ_def]

/-- At zero potential `φ = 0`, the periodic Gibbs density is constantly `(2 * Real.pi)⁻¹`. -/
theorem periodicGibbsDensity_zero (σ x : ℝ) :
    periodicGibbsDensity σ (fun _ ↦ 0) x = (2 * Real.pi)⁻¹ := by
  simp [periodicGibbsDensity_apply, div_eq_inv_mul]

/-- **Flat-potential equilibrium witness**: for `φ = 0`, `periodicGibbsMeasure σ (fun _ ↦ 0)`
equals the normalized Haar probability measure `AddCircle.haarAddCircle`. -/
@[simp] theorem periodicGibbsMeasure_zero (σ : ℝ) :
    periodicGibbsMeasure σ (fun _ ↦ 0) = AddCircle.haarAddCircle := by
  have hd : periodicGibbsDensity σ (fun _ ↦ 0) = fun _ ↦ (2 * Real.pi)⁻¹ :=
    funext (periodicGibbsDensity_zero σ)
  rw [periodicGibbsMeasure_def, hd]; simp only [circleEval_const]
  rw [withDensity_const, ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
    AddCircle.haarAddCircle_eq_smul_volume]

/-- **Cosine-potential alignment witness**: for `σ ≠ 0` and `φ x = -Real.cos x`, the cosine moment
under `periodicGibbsMeasure σ (fun x ↦ -Real.cos x)` is strictly positive. -/
theorem integral_cos_periodicGibbsMeasure_neg_cos_pos {σ : ℝ} (hσ : σ ≠ 0) :
    0 < ∫ θ, circleEval Real.cos θ ∂periodicGibbsMeasure σ (fun x ↦ -Real.cos x) := by
  have hφ_cont : Continuous (fun x : ℝ ↦ -Real.cos x) := Real.continuous_cos.neg
  rw [integral_periodicGibbsMeasure hφ_cont]
  let κ : ℝ := 2 / σ ^ 2
  have hκ : 0 < κ := div_pos zero_lt_two (sq_pos_of_ne_zero hσ)
  let h : ℝ → ℝ := fun x ↦ Real.cos x * Real.exp (κ * Real.cos x)
  have hh_cont : Continuous h := by dsimp [h]; fun_prop
  have hnum_eq : (∫ x in (0 : ℝ)..(2 * Real.pi),
      circleEval Real.cos (x : AddCircle (2 * Real.pi)) *
        periodicGibbsDensity σ (fun y ↦ -Real.cos y) x) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), h x) / periodicGibbsZ σ (fun y ↦ -Real.cos y) := by
    rw [← intervalIntegral.integral_div]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [circleEval_coe Real.cos_periodic, periodicGibbsDensity_apply]; dsimp [h, κ]; ring_nf
  rw [hnum_eq]; refine div_pos ?_ (periodicGibbsZ_pos hφ_cont)
  have hsplit_2pi : ∫ x in (0 : ℝ)..(2 * Real.pi), h x = 2 * ∫ x in (0 : ℝ)..Real.pi, h x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable 0 Real.pi) (hh_cont.intervalIntegrable Real.pi (2 * Real.pi))]
    have hsub := intervalIntegral.integral_comp_sub_left h (2 * Real.pi) (a := 0) (b := Real.pi)
    rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hsub
    have hrefl : ∫ x in Real.pi..(2 * Real.pi), h x = ∫ x in (0 : ℝ)..Real.pi, h x := by
      rw [← hsub]; exact intervalIntegral.integral_congr fun x _ ↦ by
        dsimp [h]; rw [Real.cos_two_pi_sub]
    linarith
  have hsplit_pi : ∫ x in (0 : ℝ)..Real.pi, h x =
      ∫ x in (0 : ℝ)..(Real.pi / 2),
        Real.cos x * (Real.exp (κ * Real.cos x) - Real.exp (-κ * Real.cos x)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable 0 (Real.pi / 2))
      (hh_cont.intervalIntegrable (Real.pi / 2) Real.pi)]
    have hsub := intervalIntegral.integral_comp_sub_left h Real.pi (a := 0) (b := Real.pi / 2)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
    have hrefl : ∫ x in (Real.pi / 2)..Real.pi, h x =
        ∫ x in (0 : ℝ)..(Real.pi / 2), (-Real.cos x * Real.exp (-κ * Real.cos x)) := by
      rw [← hsub]; exact intervalIntegral.integral_congr fun x _ ↦ by
        dsimp [h]; rw [Real.cos_pi_sub]; ring_nf
    have hc_neg : Continuous (fun x ↦ -Real.cos x * Real.exp (-κ * Real.cos x)) := by fun_prop
    rw [hrefl, ← intervalIntegral.integral_add (hh_cont.intervalIntegrable 0 (Real.pi / 2))
      (hc_neg.intervalIntegrable 0 (Real.pi / 2))]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp [h]; ring
  rw [hsplit_2pi, hsplit_pi]
  refine mul_pos zero_lt_two (intervalIntegral.integral_pos (by positivity)
    (by fun_prop) (fun x hx ↦ ?_) ⟨0, left_mem_Icc.mpr (by positivity), ?_⟩)
  · have hc_nn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    exact mul_nonneg hc_nn (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
  · simp only [Real.cos_zero, mul_one, one_mul, sub_pos]; exact Real.exp_lt_exp.mpr (by linarith)

/-- **Non-uniformity witness**: for `σ ≠ 0` and `φ x = -Real.cos x`,
`periodicGibbsMeasure σ (fun x ↦ -Real.cos x)` is distinct from `AddCircle.haarAddCircle`. -/
theorem periodicGibbsMeasure_neg_cos_ne_haar {σ : ℝ} (hσ : σ ≠ 0) :
    periodicGibbsMeasure σ (fun x ↦ -Real.cos x) ≠ AddCircle.haarAddCircle := by
  intro heq
  have hpos := integral_cos_periodicGibbsMeasure_neg_cos_pos hσ
  rw [heq, ← periodicGibbsMeasure_zero (1 : ℝ), integral_periodicGibbsMeasure continuous_const]
    at hpos
  have hcongr : (∫ x in (0 : ℝ)..(2 * Real.pi),
      circleEval Real.cos (x : AddCircle (2 * Real.pi)) *
        periodicGibbsDensity 1 (fun _ ↦ 0) x) =
      (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [circleEval_coe Real.cos_periodic, periodicGibbsDensity_zero, mul_comm]
  rw [hcongr, integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Wiener-space HJB optimality witness**: on canonical infinite-product Wiener space, the
periodic potential `φ x = Real.cos x` with running cost
`L x = (3 / 2) * Real.cos x + (1 / 2) * (Real.sin x) ^ 2` (`β = 1`, `σ = 1`) attains optimal
discounted cost `φ 0 = 1`. -/
private theorem exists_discounted_control_verification_cos_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ W P ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      let φ : ℝ → ℝ := Real.cos
      let L : ℝ → ℝ := fun x ↦ (3 / 2) * Real.cos x + (1 / 2) * (Real.sin x) ^ 2
      let XStar : ℝ≥0 → Ω → ℝ := fun t ω ↦
        pathwiseAdditiveSDESolution (fun x ↦ -deriv φ x) 0 (fun s ↦ W s ω) t
      (1 : ℝ) = ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
        ∫ ω, (L (XStar t.toNNReal ω) + (1 / 2) * (-deriv φ (XStar t.toNNReal ω)) ^ 2) ∂P := by
  have hm (t : ℝ≥0) := (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hcW := continuous_gluedWienerProcess
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    ℱ, gluedWienerProcess, ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩, hW, hcW, ?_⟩
  dsimp only
  let L : ℝ → ℝ := fun x ↦ (3 / 2) * Real.cos x + (1 / 2) * (Real.sin x) ^ 2
  have hL_cont : Continuous L := by dsimp [L]; fun_prop
  have hL_per : Function.Periodic L (2 * Real.pi) := fun x ↦ by
    dsimp [L]; rw [Real.cos_periodic x, Real.sin_periodic x]
  have hHJB : ∀ x, (1 : ℝ) * Real.cos x - ((1 : ℝ) ^ 2 / 2) * deriv (deriv Real.cos) x +
      (1 / 2) * (deriv Real.cos x) ^ 2 = L x := fun x ↦ by
    have hd1 : deriv Real.cos = fun y ↦ -Real.sin y := funext fun y ↦ (Real.hasDerivAt_cos y).deriv
    have hd2 : deriv (deriv Real.cos) x = -Real.cos x := by
      rw [hd1]; exact ((Real.hasDerivAt_sin x).neg).deriv
    rw [hd2, (Real.hasDerivAt_cos x).deriv]; dsimp [L]; ring
  have heq := discounted_control_verification_eq_optimal (β := 1) (σ := 1) zero_lt_one
    Real.contDiff_cos Real.cos_periodic hL_cont hL_per hHJB hW (.of_forall hcW) 0
  simpa only [Real.cos_zero, one_mul, neg_one_mul] using heq

end Witnesses

end PaperLib.PeriodicElliptic
end
end

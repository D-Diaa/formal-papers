module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.Probability.Moments.Variance

import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Importance Sampling for Unnormalized Densities

This module develops measure-theoretic importance sampling for normalizing constants of
unnormalized nonnegative densities, connecting the variance and Chebyshev sample complexity of
the i.i.d. importance estimator to the Pearson $\chi^2$-divergence and squared $L^2$-norm of the
Radon–Nikodym density ratio, together with finite discrete and uniform specializations. All
theorems are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.densityRatioL2`,
  `ProbabilityTheory.toReal_densityRatioL2_eq_integral_sq_rnDeriv`,
  `ProbabilityTheory.toReal_klDiv_le_log_densityRatioL2`: squared $L^2$-norm of the density ratio
  $\chi^2(\pi \| \mu) + 1$ and the logarithmic KL upper bound.
* `ProbabilityTheory.normalizedMeasure`, `ProbabilityTheory.isProbabilityMeasure_normalizedMeasure`,
  `ProbabilityTheory.normalizedMeasure_absolutelyContinuous`,
  `ProbabilityTheory.normalizedMeasure_ac_normalizedMeasure`,
  `ProbabilityTheory.rnDeriv_normalizedMeasure_ae`, `ProbabilityTheory.integral_normalizedMeasure`:
  probability measures normalized from unnormalized densities and their Radon–Nikodym calculus.
* `ProbabilityTheory.importanceWeight`, `ProbabilityTheory.importanceEstimator`,
  `ProbabilityTheory.integrable_importanceWeight`,
  `ProbabilityTheory.integral_importanceWeight_eq_ratio`,
  `ProbabilityTheory.chiSqDiv_normalizedMeasure_ne_top_iff_integrable_sq`,
  `ProbabilityTheory.toReal_densityRatioL2_eq_integral_sq_div_sq`,
  `ProbabilityTheory.integral_sq_div_sq_smul_invariant`: importance weights, $L^2$ second-moment
  characterization of $\chi^2$-finiteness, and scale invariance.
* `ProbabilityTheory.integral_importanceEstimator_eq`,
  `ProbabilityTheory.variance_importanceEstimator_eq`,
  `ProbabilityTheory.chebyshev_importanceEstimator_relError`,
  `ProbabilityTheory.chebyshev_importanceEstimator_relError_lt`,
  `ProbabilityTheory.importanceSampleComplexity`,
  `ProbabilityTheory.importanceSampleComplexity_le_ceil`: unbiasedness, exact variance,
  relative-error Chebyshev concentration, and sample complexity ceiling bound.
* `ProbabilityTheory.weightedDiscreteMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_weightedDiscreteMeasure`,
  `ProbabilityTheory.weightedDiscreteMeasure_real_singleton`,
  `ProbabilityTheory.chiSqDiv_weightedDiscrete_uniform_ne_top`,
  `ProbabilityTheory.toReal_densityRatioL2_weightedDiscrete_uniform`,
  `ProbabilityTheory.toReal_densityRatioL2_weightedDiscrete_uniform_le`,
  `ProbabilityTheory.toReal_klDiv_weightedDiscrete_uniform`: specialization to weighted finite
  discrete distributions against the uniform distribution.
* `ProbabilityTheory.exists_bool_importanceSampling_witness`: concrete non-degenerate witness on
  `Bool`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Squared $L^2$-norm of the density ratio -/

section DensityRatioL2

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The squared $L^2(\mu)$-norm of the Radon–Nikodym density ratio $d\pi/d\mu$, defined in
`ℝ≥0∞` as `InformationTheory.chiSqDiv π μ + 1`. -/
noncomputable def densityRatioL2 (π μ : Measure Ω) : ℝ≥0∞ :=
  InformationTheory.chiSqDiv π μ + 1

/-- Unfolding lemma for `densityRatioL2`. -/
lemma densityRatioL2_def (π μ : Measure Ω) :
    densityRatioL2 π μ = InformationTheory.chiSqDiv π μ + 1 := by rfl

/-- `densityRatioL2 π μ` is finite if and only if `InformationTheory.chiSqDiv π μ` is finite. -/
lemma densityRatioL2_ne_top_iff {π μ : Measure Ω} :
    densityRatioL2 π μ ≠ ∞ ↔ InformationTheory.chiSqDiv π μ ≠ ∞ := by
  rw [densityRatioL2_def, ENNReal.add_ne_top]
  simp

/-- Real value of `densityRatioL2 π μ` when `chiSqDiv π μ ≠ ∞`. -/
lemma toReal_densityRatioL2_of_ne_top {π μ : Measure Ω}
    (hχ : InformationTheory.chiSqDiv π μ ≠ ∞) :
    (densityRatioL2 π μ).toReal = (InformationTheory.chiSqDiv π μ).toReal + 1 := by
  rw [densityRatioL2_def, ENNReal.toReal_add hχ ENNReal.one_ne_top, ENNReal.toReal_one]

/-- When `chiSqDiv π μ ≠ ∞`, the real value `(densityRatioL2 π μ).toReal` is at least `1`. -/
lemma one_le_toReal_densityRatioL2 {π μ : Measure Ω}
    (hχ : InformationTheory.chiSqDiv π μ ≠ ∞) :
    1 ≤ (densityRatioL2 π μ).toReal := by
  rw [toReal_densityRatioL2_of_ne_top hχ]
  linarith [ENNReal.toReal_nonneg (a := InformationTheory.chiSqDiv π μ)]

/-- For probability measures `π` and `μ` with `chiSqDiv π μ ≠ ∞`, `(densityRatioL2 π μ).toReal`
equals the second moment of the Radon–Nikodym derivative `dπ / dμ` under `μ`. -/
lemma toReal_densityRatioL2_eq_integral_sq_rnDeriv {π μ : Measure Ω}
    [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
    (hχ : InformationTheory.chiSqDiv π μ ≠ ∞) :
    (densityRatioL2 π μ).toReal = ∫ x, (π.rnDeriv μ x).toReal ^ 2 ∂μ := by
  rw [toReal_densityRatioL2_of_ne_top hχ,
    InformationTheory.integral_sq_rnDeriv_eq_toReal_chiSqDiv_add_one hχ]

/-- Logarithmic upper bound on KL divergence in terms of `densityRatioL2`:
for probability measures `π` and `μ` with `chiSqDiv π μ ≠ ∞`,
`(klDiv π μ).toReal ≤ Real.log (densityRatioL2 π μ).toReal`. -/
theorem toReal_klDiv_le_log_densityRatioL2 {π μ : Measure Ω}
    [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
    (hχ : InformationTheory.chiSqDiv π μ ≠ ∞) :
    (InformationTheory.klDiv π μ).toReal ≤ Real.log (densityRatioL2 π μ).toReal := by
  have hle := InformationTheory.klDiv_le_ofReal_log_one_add_toReal_chiSqDiv hχ
  have hlog_nonneg : 0 ≤ Real.log (1 + (InformationTheory.chiSqDiv π μ).toReal) :=
    Real.log_nonneg (by linarith [ENNReal.toReal_nonneg (a := InformationTheory.chiSqDiv π μ)])
  calc (InformationTheory.klDiv π μ).toReal
      ≤ (ENNReal.ofReal (Real.log (1 + (InformationTheory.chiSqDiv π μ).toReal))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = Real.log (1 + (InformationTheory.chiSqDiv π μ).toReal) :=
        ENNReal.toReal_ofReal hlog_nonneg
    _ = Real.log (densityRatioL2 π μ).toReal := by
        rw [toReal_densityRatioL2_of_ne_top hχ, add_comm]

end DensityRatioL2

/-! ### Normalized density measures -/

section NormalizedMeasure

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Probability measure obtained by normalizing an unnormalized density `f : Ω → ℝ` with respect to
a reference measure `ν`. -/
noncomputable def normalizedMeasure (ν : Measure Ω) (f : Ω → ℝ) : Measure Ω :=
  ν.withDensity (fun x ↦ ENNReal.ofReal (f x / ∫ y, f y ∂ν))

/-- Unfolding lemma for `normalizedMeasure`. -/
lemma normalizedMeasure_def (ν : Measure Ω) (f : Ω → ℝ) :
    normalizedMeasure ν f = ν.withDensity (fun x ↦ ENNReal.ofReal (f x / ∫ y, f y ∂ν)) := by rfl

/-- If `f` is integrable and a.e. nonnegative with strictly positive integral under `ν`, then
`normalizedMeasure ν f` is a probability measure. -/
theorem isProbabilityMeasure_normalizedMeasure {ν : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable f ν) (hf₀ : 0 ≤ᵐ[ν] f) (hZ : 0 < ∫ y, f y ∂ν) :
    IsProbabilityMeasure (normalizedMeasure ν f) := by
  constructor
  rw [normalizedMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hdiv_int : Integrable (fun x ↦ f x / ∫ y, f y ∂ν) ν := hf.div_const _
  have hdiv_nonneg : 0 ≤ᵐ[ν] fun x ↦ f x / ∫ y, f y ∂ν :=
    hf₀.mono fun x hx ↦ div_nonneg hx hZ.le
  rw [← ofReal_integral_eq_lintegral_ofReal hdiv_int hdiv_nonneg, integral_div,
    div_self hZ.ne', ENNReal.ofReal_one]

/-- Every normalized density measure is absolutely continuous with respect to its reference
measure `ν`. -/
theorem normalizedMeasure_absolutelyContinuous (ν : Measure Ω) (f : Ω → ℝ) :
    normalizedMeasure ν f ≪ ν :=
  withDensity_absolutelyContinuous ν _

/-- If `g` is integrable and a.e. nonnegative with positive integral under `ν`, and `g x = 0 →
f x = 0` a.e. under `ν`, then `normalizedMeasure ν f ≪ normalizedMeasure ν g`. -/
theorem normalizedMeasure_ac_normalizedMeasure {ν : Measure Ω} {f g : Ω → ℝ}
    (hg : Integrable g ν) (hg₀ : 0 ≤ᵐ[ν] g) (hZg : 0 < ∫ y, g y ∂ν)
    (hsupp : ∀ᵐ x ∂ν, g x = 0 → f x = 0) :
    normalizedMeasure ν f ≪ normalizedMeasure ν g := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hgs ↦ ?_
  rw [normalizedMeasure_def, withDensity_apply _ hs] at hgs ⊢
  have hmeas_g : AEMeasurable (fun x ↦ ENNReal.ofReal (g x / ∫ y, g y ∂ν)) (ν.restrict s) :=
    (hg.aestronglyMeasurable.aemeasurable.div_const _).ennreal_ofReal.mono_measure
      Measure.restrict_le_self
  have hg_zero : (fun x ↦ ENNReal.ofReal (g x / ∫ y, g y ∂ν)) =ᵐ[ν.restrict s] 0 :=
    (lintegral_eq_zero_iff' hmeas_g).mp hgs
  have hf_zero : (fun x ↦ ENNReal.ofReal (f x / ∫ y, f y ∂ν)) =ᵐ[ν.restrict s] 0 := by
    have hg₀' : 0 ≤ᵐ[ν.restrict s] g := ae_restrict_of_ae hg₀
    have hsupp' : ∀ᵐ x ∂ν.restrict s, g x = 0 → f x = 0 := ae_restrict_of_ae hsupp
    filter_upwards [hg_zero, hg₀', hsupp'] with x hgx hx0 hxs
    have hle : g x / ∫ y, g y ∂ν ≤ 0 := ENNReal.ofReal_eq_zero.mp hgx
    have hgle : g x ≤ 0 := (div_nonpos_iff.mp hle).elim (fun h ↦ by linarith) (fun h ↦ h.1)
    have hgx0 : g x = 0 := le_antisymm hgle hx0
    simp [hxs hgx0]
  rw [lintegral_congr_ae hf_zero]
  simp only [Pi.zero_apply, lintegral_zero]

/-- Change-of-measure formula for `normalizedMeasure ν f`:
`∫ x, h x ∂(normalizedMeasure ν f) = (∫ x, f x * h x ∂ν) / (∫ y, f y ∂ν)`. -/
theorem integral_normalizedMeasure {ν : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable f ν) (hf₀ : 0 ≤ᵐ[ν] f) (hZ : 0 < ∫ y, f y ∂ν) (h : Ω → ℝ) :
    ∫ x, h x ∂(normalizedMeasure ν f) = (∫ x, f x * h x ∂ν) / ∫ y, f y ∂ν := by
  have hd_meas : AEMeasurable (fun x ↦ Real.toNNReal (f x / ∫ y, f y ∂ν)) ν :=
    (hf.aestronglyMeasurable.aemeasurable.div_const _).real_toNNReal
  have hmeas_eq : normalizedMeasure ν f =
      ν.withDensity (fun x ↦ (Real.toNNReal (f x / ∫ y, f y ∂ν) : ℝ≥0∞)) := rfl
  rw [hmeas_eq, integral_withDensity_eq_integral_smul₀ hd_meas]
  have hae : (fun x ↦ Real.toNNReal (f x / ∫ y, f y ∂ν) • h x) =ᵐ[ν]
      fun x ↦ (∫ y, f y ∂ν)⁻¹ * (f x * h x) := by
    filter_upwards [hf₀] with x hx
    change (Real.toNNReal (f x / ∫ y, f y ∂ν) : ℝ) * h x = (∫ y, f y ∂ν)⁻¹ * (f x * h x)
    rw [Real.coe_toNNReal _ (div_nonneg hx hZ.le)]
    ring
  rw [integral_congr_ae hae, integral_const_mul, div_eq_inv_mul]

/-- Almost-everywhere Radon–Nikodym derivative between two normalized density measures:
`(π.rnDeriv μ x).toReal = (Z_g / Z_f) * (f x / g x)` for `μ`-a.e. `x`, where
`π = normalizedMeasure ν f` and `μ = normalizedMeasure ν g`. -/
theorem rnDeriv_normalizedMeasure_ae {ν : Measure Ω} [SigmaFinite ν] {f g : Ω → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hf₀ : 0 ≤ᵐ[ν] f) (hg₀ : 0 ≤ᵐ[ν] g)
    (hZf : 0 < ∫ y, f y ∂ν) (hZg : 0 < ∫ y, g y ∂ν)
    (hsupp : ∀ᵐ x ∂ν, g x = 0 → f x = 0) :
    (fun x ↦ ((normalizedMeasure ν f).rnDeriv (normalizedMeasure ν g) x).toReal) =ᵐ[
        normalizedMeasure ν g]
      fun x ↦ ((∫ y, g y ∂ν) / ∫ y, f y ∂ν) * (f x / g x) := by
  set π := normalizedMeasure ν f
  set μ := normalizedMeasure ν g
  have : IsProbabilityMeasure π := isProbabilityMeasure_normalizedMeasure hf hf₀ hZf
  have : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedMeasure hg hg₀ hZg
  have hπμ : π ≪ μ := normalizedMeasure_ac_normalizedMeasure hg hg₀ hZg hsupp
  have hμν : μ ≪ ν := normalizedMeasure_absolutelyContinuous ν g
  have hchain : (fun x ↦ π.rnDeriv μ x * μ.rnDeriv ν x) =ᵐ[μ] π.rnDeriv ν :=
    hμν.ae_eq (Measure.rnDeriv_mul_rnDeriv (κ := ν) hπμ)
  have hπν : π.rnDeriv ν =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x / ∫ y, f y ∂ν) :=
    hμν.ae_eq (Measure.rnDeriv_withDensity₀ ν
      ((hf.aestronglyMeasurable.aemeasurable.div_const _).ennreal_ofReal))
  have hμν_rn : μ.rnDeriv ν =ᵐ[μ] fun x ↦ ENNReal.ofReal (g x / ∫ y, g y ∂ν) :=
    hμν.ae_eq (Measure.rnDeriv_withDensity₀ ν
      ((hg.aestronglyMeasurable.aemeasurable.div_const _).ennreal_ofReal))
  have hμ_pos : ∀ᵐ x ∂μ, 0 < μ.rnDeriv ν x := Measure.rnDeriv_pos hμν
  have hπ_lt_top : ∀ᵐ x ∂μ, π.rnDeriv μ x < ∞ := Measure.rnDeriv_lt_top π μ
  have hf₀_μ : 0 ≤ᵐ[μ] f := hμν.ae_le hf₀
  filter_upwards [hchain, hπν, hμν_rn, hμ_pos, hπ_lt_top, hf₀_μ] with x hch hπx hμx hpos hlt hfx0
  have hdg_pos : 0 < ENNReal.ofReal (g x / ∫ y, g y ∂ν) := hμx ▸ hpos
  have hgx_div_pos : 0 < g x / ∫ y, g y ∂ν := ENNReal.ofReal_pos.mp hdg_pos
  have hgx_ne : g x ≠ 0 := by
    intro h0
    simp [h0] at hgx_div_pos
  have heq_enn : π.rnDeriv μ x * ENNReal.ofReal (g x / ∫ y, g y ∂ν) =
      ENNReal.ofReal (f x / ∫ y, f y ∂ν) := by
    rw [← hμx, ← hπx]
    exact hch
  have heq_real : (π.rnDeriv μ x).toReal * (g x / ∫ y, g y ∂ν) = f x / ∫ y, f y ∂ν := by
    have h := congrArg ENNReal.toReal heq_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hgx_div_pos.le,
      ENNReal.toReal_ofReal (div_nonneg hfx0 hZf.le)] at h
    exact h
  have hdiv : (π.rnDeriv μ x).toReal = (f x / ∫ y, f y ∂ν) / (g x / ∫ y, g y ∂ν) :=
    eq_div_of_mul_eq hgx_div_pos.ne' heq_real
  rw [hdiv]
  field_simp [hZf.ne', hZg.ne', hgx_ne]

end NormalizedMeasure

/-! ### Importance weights, i.i.d. estimator, variance, and Chebyshev concentration -/

section ImportanceWeightDefs

universe u

variable {Ω : Type u}

/-- Unnormalized importance weight `w(x) = f(x) / g(x)`. -/
noncomputable def importanceWeight (f g : Ω → ℝ) (x : Ω) : ℝ :=
  f x / g x

/-- Unfolding lemma for `importanceWeight`. -/
lemma importanceWeight_def (f g : Ω → ℝ) :
    importanceWeight f g = fun x ↦ f x / g x := by rfl

/-- Pointwise evaluation of `importanceWeight`. -/
@[simp]
lemma importanceWeight_apply (f g : Ω → ℝ) (x : Ω) :
    importanceWeight f g x = f x / g x := by rfl

/-- The `N`-sample i.i.d. importance sampling estimator for a normalizing constant using proposal
normalizing constant `Z_g` and weight function `w`. -/
noncomputable def importanceEstimator (Z_g : ℝ) (w : Ω → ℝ) {N : ℕ} (ω : Fin N → Ω) : ℝ :=
  (Z_g / N) * ∑ i : Fin N, w (ω i)

/-- Unfolding lemma for `importanceEstimator`. -/
lemma importanceEstimator_def (Z_g : ℝ) (w : Ω → ℝ) {N : ℕ} :
    importanceEstimator Z_g w (N := N) = fun ω ↦ (Z_g / N) * ∑ i : Fin N, w (ω i) := by rfl

/-- Pointwise evaluation of `importanceEstimator`. -/
@[simp]
lemma importanceEstimator_apply (Z_g : ℝ) (w : Ω → ℝ) {N : ℕ} (ω : Fin N → Ω) :
    importanceEstimator Z_g w ω = (Z_g / N) * ∑ i : Fin N, w (ω i) := by rfl

end ImportanceWeightDefs

section ImportanceEstimator

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

private lemma importanceWeight_ae_eq_smul_rnDeriv {ν : Measure Ω} [SigmaFinite ν]
    {f g : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hf₀ : 0 ≤ᵐ[ν] f) (hg₀ : 0 ≤ᵐ[ν] g)
    (hZf : 0 < ∫ y, f y ∂ν) (hZg : 0 < ∫ y, g y ∂ν)
    (hsupp : ∀ᵐ x ∂ν, g x = 0 → f x = 0) :
    importanceWeight f g =ᵐ[normalizedMeasure ν g]
      ((∫ y, f y ∂ν) / ∫ y, g y ∂ν) •
        (fun x ↦ ((normalizedMeasure ν f).rnDeriv (normalizedMeasure ν g) x).toReal) := by
  filter_upwards [rnDeriv_normalizedMeasure_ae hf hg hf₀ hg₀ hZf hZg hsupp] with x hx
  simp only [Pi.smul_apply, smul_eq_mul, importanceWeight_apply]
  rw [hx]
  field_simp [hZf.ne', hZg.ne']

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {ρ : Measure α}
    (s : Finset ι) {F : ι → α → ℝ} (hF : ∀ i ∈ s, Integrable (F i) ρ) :
    Integrable (fun x ↦ ∑ i ∈ s, F i x) ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (F a) ρ := hF a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x ↦ ∑ i ∈ s, F i x) ρ :=
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    exact (ha_int.add hs_int).congr (ae_of_all _ fun x ↦ by simp [Finset.sum_insert ha])

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {ρ : Measure α}
    (s : Finset ι) {F : ι → α → ℝ} (hF : ∀ i ∈ s, Integrable (F i) ρ) :
    ∫ x, (∑ i ∈ s, F i x) ∂ρ = ∑ i ∈ s, ∫ x, F i x ∂ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (F a) ρ := hF a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (F i) ρ :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int (integrable_finset_sum_real s hs_int), ih hs_int]

private lemma memLp_finset_sum_real {α ι : Type*} [MeasurableSpace α] {ρ : Measure α}
    (s : Finset ι) {F : ι → α → ℝ} (hF : ∀ i ∈ s, MemLp (F i) 2 ρ) :
    MemLp (fun x ↦ ∑ i ∈ s, F i x) 2 ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha2 : MemLp (F a) 2 ρ := hF a (Finset.mem_insert_self a s)
    have hs2 := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    exact (ha2.add hs2).ae_eq (ae_of_all _ fun x ↦ by simp [Finset.sum_insert ha])

/-- The importance weight `importanceWeight f g` is integrable under the proposal measure
`normalizedMeasure ν g`. -/
theorem integrable_importanceWeight {ν : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hg₀ : 0 ≤ᵐ[ν] g) (hZg : 0 < ∫ y, g y ∂ν)
    (hsupp : ∀ᵐ x ∂ν, g x = 0 → f x = 0) :
    Integrable (importanceWeight f g) (normalizedMeasure ν g) := by
  rw [normalizedMeasure_def]
  have hd_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (g x / ∫ y, g y ∂ν)) ν :=
    (hg.aestronglyMeasurable.aemeasurable.div_const _).ennreal_ofReal
  have hd_lt : ∀ᵐ x ∂ν, ENNReal.ofReal (g x / ∫ y, g y ∂ν) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul₀' hd_meas hd_lt]
  have hae : (fun x ↦ (ENNReal.ofReal (g x / ∫ y, g y ∂ν)).toReal • importanceWeight f g x) =ᵐ[ν]
      fun x ↦ f x / ∫ y, g y ∂ν := by
    filter_upwards [hg₀, hsupp] with x hgx hxs
    simp only [smul_eq_mul, importanceWeight_apply,
      ENNReal.toReal_ofReal (div_nonneg hgx hZg.le)]
    by_cases h0 : g x = 0
    · simp [h0, hxs h0]
    · field_simp [h0, hZg.ne']
  exact (hf.div_const _).congr hae.symm

/-- Expected value of the importance weight under the proposal measure `normalizedMeasure ν g`:
`∫ x, importanceWeight f g x ∂(normalizedMeasure ν g) = (∫ y, f y ∂ν) / (∫ y, g y ∂ν)`. -/
theorem integral_importanceWeight_eq_ratio {ν : Measure Ω} {f g : Ω → ℝ}
    (hg : Integrable g ν) (hg₀ : 0 ≤ᵐ[ν] g) (hZg : 0 < ∫ y, g y ∂ν)
    (hsupp : ∀ᵐ x ∂ν, g x = 0 → f x = 0) :
    ∫ x, importanceWeight f g x ∂(normalizedMeasure ν g) =
      (∫ y, f y ∂ν) / ∫ y, g y ∂ν := by
  rw [integral_normalizedMeasure hg hg₀ hZg]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hsupp] with x hxs
  simp only [importanceWeight_apply]
  by_cases h0 : g x = 0
  · simp [h0, hxs h0]
  · exact mul_div_cancel₀ _ h0

/-- Finiteness of `chiSqDiv (normalizedMeasure ν f) (normalizedMeasure ν g)` is equivalent to
square-integrability of `importanceWeight f g` under `normalizedMeasure ν g`. -/
theorem chiSqDiv_normalizedMeasure_ne_top_iff_integrable_sq {ν : Measure Ω} [SigmaFinite ν]
    {f g : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hf₀ : 0 ≤ᵐ[ν] f) (hg₀ : 0 ≤ᵐ[ν] g)
    (hZf : 0 < ∫ y, f y ∂ν) (hZg : 0 < ∫ y, g y ∂ν)
    (hsupp : ∀ᵐ x ∂ν, g x = 0 → f x = 0) :
    InformationTheory.chiSqDiv (normalizedMeasure ν f) (normalizedMeasure ν g) ≠ ∞ ↔
      Integrable (fun x ↦ importanceWeight f g x ^ 2) (normalizedMeasure ν g) := by
  set π := normalizedMeasure ν f
  set μ := normalizedMeasure ν g
  have : IsProbabilityMeasure π := isProbabilityMeasure_normalizedMeasure hf hf₀ hZf
  have : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedMeasure hg hg₀ hZg
  have hπμ : π ≪ μ := normalizedMeasure_ac_normalizedMeasure hg hg₀ hZg hsupp
  have hrn := rnDeriv_normalizedMeasure_ae hf hg hf₀ hg₀ hZf hZg hsupp
  have hc_pos : 0 < (∫ y, g y ∂ν) / ∫ y, f y ∂ν := div_pos hZg hZf
  have hc_ne : ((∫ y, g y ∂ν) / ∫ y, f y ∂ν) ^ 2 ≠ 0 := pow_ne_zero 2 hc_pos.ne'
  have hr_int : Integrable (fun x ↦ (π.rnDeriv μ x).toReal) μ := Measure.integrable_toReal_rnDeriv
  have hsq_ae : (fun x ↦ (π.rnDeriv μ x).toReal ^ 2) =ᵐ[μ]
      fun x ↦ ((∫ y, g y ∂ν) / ∫ y, f y ∂ν) ^ 2 * importanceWeight f g x ^ 2 := by
    filter_upwards [hrn] with x hx
    simp only [importanceWeight_apply]
    rw [hx, mul_pow]
  have hchi_iff : InformationTheory.chiSqDiv π μ ≠ ∞ ↔
      Integrable (fun x ↦ ((π.rnDeriv μ x).toReal - 1) ^ 2) μ := by
    rw [InformationTheory.chiSqDiv_of_ac hπμ]
    exact lintegral_ofReal_ne_top_iff_integrable
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hshift_iff : Integrable (fun x ↦ ((π.rnDeriv μ x).toReal - 1) ^ 2) μ ↔
      Integrable (fun x ↦ (π.rnDeriv μ x).toReal ^ 2) μ := by
    constructor
    · intro h
      have heq : (fun x ↦ (π.rnDeriv μ x).toReal ^ 2) =
          fun x ↦ ((π.rnDeriv μ x).toReal - 1) ^ 2 + 2 * (π.rnDeriv μ x).toReal - 1 := by
        ext x; ring
      rw [heq]
      exact (h.add (hr_int.const_mul 2)).sub (integrable_const 1)
    · intro h
      have heq : (fun x ↦ ((π.rnDeriv μ x).toReal - 1) ^ 2) =
          fun x ↦ (π.rnDeriv μ x).toReal ^ 2 - 2 * (π.rnDeriv μ x).toReal + 1 := by
        ext x; ring
      rw [heq]
      exact (h.sub (hr_int.const_mul 2)).add (integrable_const 1)
  rw [hchi_iff, hshift_iff, integrable_congr hsq_ae,
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc_ne)]

/-- Second-moment ratio identity for `densityRatioL2`:
under finite $\chi^2$-divergence,
`(densityRatioL2 π μ).toReal = (∫ w^2 dμ) / (∫ w dμ)^2` where `w = importanceWeight f g`. -/
theorem toReal_densityRatioL2_eq_integral_sq_div_sq {ν : Measure Ω} [SigmaFinite ν]
    {f g : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hf₀ : 0 ≤ᵐ[ν] f) (hg₀ : 0 ≤ᵐ[ν] g)
    (hZf : 0 < ∫ y, f y ∂ν) (hZg : 0 < ∫ y, g y ∂ν)
    (hsupp : ∀ᵐ x ∂ν, g x = 0 → f x = 0)
    (hχ : InformationTheory.chiSqDiv (normalizedMeasure ν f) (normalizedMeasure ν g) ≠ ∞) :
    (densityRatioL2 (normalizedMeasure ν f) (normalizedMeasure ν g)).toReal =
      (∫ x, importanceWeight f g x ^ 2 ∂(normalizedMeasure ν g)) /
        (∫ x, importanceWeight f g x ∂(normalizedMeasure ν g)) ^ 2 := by
  have : IsProbabilityMeasure (normalizedMeasure ν f) :=
    isProbabilityMeasure_normalizedMeasure hf hf₀ hZf
  have : IsProbabilityMeasure (normalizedMeasure ν g) :=
    isProbabilityMeasure_normalizedMeasure hg hg₀ hZg
  rw [toReal_densityRatioL2_eq_integral_sq_rnDeriv hχ,
    integral_importanceWeight_eq_ratio hg hg₀ hZg hsupp]
  have hsq_ae : (fun x ↦ ((normalizedMeasure ν f).rnDeriv (normalizedMeasure ν g) x).toReal ^ 2)
      =ᵐ[normalizedMeasure ν g]
      fun x ↦ ((∫ y, g y ∂ν) / ∫ y, f y ∂ν) ^ 2 * importanceWeight f g x ^ 2 := by
    filter_upwards [rnDeriv_normalizedMeasure_ae hf hg hf₀ hg₀ hZf hZg hsupp] with x hx
    simp only [importanceWeight_apply]
    rw [hx, mul_pow]
  rw [integral_congr_ae hsq_ae, integral_const_mul]
  field_simp [hZf.ne', hZg.ne']

/-- Scale invariance of the normalized second-moment ratio: multiplying a weight function `w` by
any nonzero constant `c` leaves `(∫ w^2 dμ) / (∫ w dμ)^2` unchanged. -/
theorem integral_sq_div_sq_smul_invariant (μ : Measure Ω) (w : Ω → ℝ) {c : ℝ} (hc : c ≠ 0) :
    (∫ x, (c * w x) ^ 2 ∂μ) / (∫ x, c * w x ∂μ) ^ 2 =
      (∫ x, w x ^ 2 ∂μ) / (∫ x, w x ∂μ) ^ 2 := by
  have hsq : (fun x ↦ (c * w x) ^ 2) = fun x ↦ c ^ 2 * w x ^ 2 := by ext x; ring
  rw [hsq, integral_const_mul, integral_const_mul, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Under finite $\chi^2$-divergence, `importanceWeight f g` belongs to
`L²(normalizedMeasure ν g)`. -/
theorem memLp_two_importanceWeight {ν : Measure Ω} [SigmaFinite ν]
    {f g : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hf₀ : 0 ≤ᵐ[ν] f) (hg₀ : 0 ≤ᵐ[ν] g)
    (hZf : 0 < ∫ y, f y ∂ν) (hZg : 0 < ∫ y, g y ∂ν)
    (hsupp : ∀ᵐ x ∂ν, g x = 0 → f x = 0)
    (hχ : InformationTheory.chiSqDiv (normalizedMeasure ν f) (normalizedMeasure ν g) ≠ ∞) :
    MemLp (importanceWeight f g) 2 (normalizedMeasure ν g) := by
  have : IsProbabilityMeasure (normalizedMeasure ν g) :=
    isProbabilityMeasure_normalizedMeasure hg hg₀ hZg
  have hmem := (InformationTheory.memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ).const_smul
    ((∫ y, f y ∂ν) / ∫ y, g y ∂ν)
  exact hmem.ae_eq (importanceWeight_ae_eq_smul_rnDeriv hf hg hf₀ hg₀ hZf hZg hsupp).symm

/-- Variance of a single importance weight under the proposal measure `normalizedMeasure ν g`. -/
theorem variance_importanceWeight_eq {ν : Measure Ω} [SigmaFinite ν]
    {f g : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hf₀ : 0 ≤ᵐ[ν] f) (hg₀ : 0 ≤ᵐ[ν] g)
    (hZf : 0 < ∫ y, f y ∂ν) (hZg : 0 < ∫ y, g y ∂ν)
    (hsupp : ∀ᵐ x ∂ν, g x = 0 → f x = 0)
    (hχ : InformationTheory.chiSqDiv (normalizedMeasure ν f) (normalizedMeasure ν g) ≠ ∞) :
    variance (importanceWeight f g) (normalizedMeasure ν g) =
      ((∫ y, f y ∂ν) / ∫ y, g y ∂ν) ^ 2 *
        (InformationTheory.chiSqDiv (normalizedMeasure ν f) (normalizedMeasure ν g)).toReal := by
  have : IsProbabilityMeasure (normalizedMeasure ν f) :=
    isProbabilityMeasure_normalizedMeasure hf hf₀ hZf
  have : IsProbabilityMeasure (normalizedMeasure ν g) :=
    isProbabilityMeasure_normalizedMeasure hg hg₀ hZg
  rw [variance_congr (importanceWeight_ae_eq_smul_rnDeriv hf hg hf₀ hg₀ hZf hZg hsupp),
    variance_smul, InformationTheory.variance_rnDeriv_eq_toReal_chiSqDiv hχ]

/-- Unbiasedness of the `N`-sample i.i.d. importance sampling estimator for `N ≥ 1`. -/
theorem integral_importanceEstimator_eq {ν : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hg₀ : 0 ≤ᵐ[ν] g) (hZg : 0 < ∫ y, g y ∂ν)
    (hsupp : ∀ᵐ x ∂ν, g x = 0 → f x = 0) {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, importanceEstimator (∫ y, g y ∂ν) (importanceWeight f g) ω
        ∂(Measure.pi fun _ : Fin N ↦ normalizedMeasure ν g) =
      ∫ y, f y ∂ν := by
  set μ := normalizedMeasure ν g
  have : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedMeasure hg hg₀ hZg
  have hw_int : Integrable (importanceWeight f g) μ :=
    integrable_importanceWeight hf hg hg₀ hZg hsupp
  have hcomp_int : ∀ i : Fin N,
      Integrable (fun ω : Fin N → Ω ↦ importanceWeight f g (ω i))
        (Measure.pi fun _ : Fin N ↦ μ) := fun i ↦
    (measurePreserving_eval (fun _ : Fin N ↦ μ) i).integrable_comp_of_integrable hw_int
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [importanceEstimator_apply]
  rw [integral_const_mul, integral_finset_sum_real Finset.univ fun i _ ↦ hcomp_int i]
  have hterm : ∀ i : Fin N,
      ∫ ω, importanceWeight f g (ω i) ∂(Measure.pi fun _ : Fin N ↦ μ) =
        (∫ y, f y ∂ν) / ∫ y, g y ∂ν := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin N ↦ μ) i
    rw [← integral_map (measurable_pi_apply i).aemeasurable
        (by rw [hmp.map_eq]; exact hw_int.aestronglyMeasurable),
      hmp.map_eq,
      integral_importanceWeight_eq_ratio hg hg₀ hZg hsupp]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne, hZg.ne']

/-- Exact variance of the `N`-sample i.i.d. importance sampling estimator for `N ≥ 1`:
`Var[est] = Z_f ^ 2 * (chiSqDiv π μ).toReal / N`. -/
theorem variance_importanceEstimator_eq {ν : Measure Ω} [SigmaFinite ν]
    {f g : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hf₀ : 0 ≤ᵐ[ν] f) (hg₀ : 0 ≤ᵐ[ν] g)
    (hZf : 0 < ∫ y, f y ∂ν) (hZg : 0 < ∫ y, g y ∂ν)
    (hsupp : ∀ᵐ x ∂ν, g x = 0 → f x = 0)
    (hχ : InformationTheory.chiSqDiv (normalizedMeasure ν f) (normalizedMeasure ν g) ≠ ∞)
    {N : ℕ} (hN : 1 ≤ N) :
    variance (importanceEstimator (∫ y, g y ∂ν) (importanceWeight f g))
        (Measure.pi fun _ : Fin N ↦ normalizedMeasure ν g) =
      (∫ y, f y ∂ν) ^ 2 *
        (InformationTheory.chiSqDiv (normalizedMeasure ν f) (normalizedMeasure ν g)).toReal /
        N := by
  set μ := normalizedMeasure ν g
  have : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedMeasure hg hg₀ hZg
  have hw2 : MemLp (importanceWeight f g) 2 μ :=
    memLp_two_importanceWeight hf hg hf₀ hg₀ hZf hZg hsupp hχ
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hest : importanceEstimator (∫ y, g y ∂ν) (importanceWeight f g) (N := N) =
      ((∫ y, g y ∂ν) / N) • ∑ i : Fin N, (fun ω : Fin N → Ω ↦ importanceWeight f g (ω i)) := by
    ext ω
    simp [importanceEstimator_apply, Finset.sum_apply]
  rw [hest, variance_smul,
    variance_sum_pi (μ := fun _ : Fin N ↦ μ) (X := fun _ ↦ importanceWeight f g) (fun _ ↦ hw2),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    variance_importanceWeight_eq hf hg hf₀ hg₀ hZf hZg hsupp hχ]
  field_simp [hN_ne, hZg.ne']
  rfl

/-- Relative-error Chebyshev tail bound for the `N`-sample importance estimator (closed tail `≤`):
`P(|est - Z_f| ≥ ε Z_f) ≤ (chiSqDiv π μ).toReal / (N * ε ^ 2)`. -/
theorem chebyshev_importanceEstimator_relError {ν : Measure Ω} [SigmaFinite ν]
    {f g : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hf₀ : 0 ≤ᵐ[ν] f) (hg₀ : 0 ≤ᵐ[ν] g)
    (hZf : 0 < ∫ y, f y ∂ν) (hZg : 0 < ∫ y, g y ∂ν)
    (hsupp : ∀ᵐ x ∂ν, g x = 0 → f x = 0)
    (hχ : InformationTheory.chiSqDiv (normalizedMeasure ν f) (normalizedMeasure ν g) ≠ ∞)
    {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin N ↦ normalizedMeasure ν g).real
        {ω | ε * ∫ y, f y ∂ν ≤
          |importanceEstimator (∫ y, g y ∂ν) (importanceWeight f g) ω - ∫ y, f y ∂ν|} ≤
      (InformationTheory.chiSqDiv (normalizedMeasure ν f) (normalizedMeasure ν g)).toReal /
        (N * ε ^ 2) := by
  set μ := normalizedMeasure ν g
  set P := Measure.pi fun _ : Fin N ↦ μ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedMeasure hg hg₀ hZg
  have hw2 : MemLp (importanceWeight f g) 2 μ :=
    memLp_two_importanceWeight hf hg hf₀ hg₀ hZf hZg hsupp hχ
  have hest2 : MemLp (importanceEstimator (∫ y, g y ∂ν) (importanceWeight f g) (N := N)) 2 P := by
    have hsum : MemLp (fun ω : Fin N → Ω ↦ ∑ i : Fin N, importanceWeight f g (ω i)) 2 P :=
      memLp_finset_sum_real Finset.univ fun i _ ↦
        hw2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N ↦ μ) i)
    simpa only [importanceEstimator_def] using hsum.const_mul ((∫ y, g y ∂ν) / N)
  have hmean : P[importanceEstimator (∫ y, g y ∂ν) (importanceWeight f g) (N := N)] =
      ∫ y, f y ∂ν :=
    integral_importanceEstimator_eq hf hg hg₀ hZg hsupp hN
  have hcheb := meas_ge_le_variance_div_sq hest2 (mul_pos hε hZf)
  rw [hmean, variance_importanceEstimator_eq hf hg hf₀ hg₀ hZf hZg hsupp hχ hN] at hcheb
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hrhs_eq :
      ((∫ y, f y ∂ν) ^ 2 *
          (InformationTheory.chiSqDiv (normalizedMeasure ν f) μ).toReal / N) /
          (ε * ∫ y, f y ∂ν) ^ 2 =
        (InformationTheory.chiSqDiv (normalizedMeasure ν f) μ).toReal / (N * ε ^ 2) := by
    field_simp [hZf.ne', hε.ne', hN_pos.ne']
  rw [hrhs_eq] at hcheb
  have hnonneg : 0 ≤ (InformationTheory.chiSqDiv (normalizedMeasure ν f) μ).toReal / (N * ε ^ 2) :=
    div_nonneg ENNReal.toReal_nonneg (mul_pos hN_pos (sq_pos_of_pos hε)).le
  calc P.real {ω | ε * ∫ y, f y ∂ν ≤
          |importanceEstimator (∫ y, g y ∂ν) (importanceWeight f g) ω - ∫ y, f y ∂ν|}
      ≤ (ENNReal.ofReal
          ((InformationTheory.chiSqDiv (normalizedMeasure ν f) μ).toReal / (N * ε ^ 2))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    _ = (InformationTheory.chiSqDiv (normalizedMeasure ν f) μ).toReal / (N * ε ^ 2) :=
        ENNReal.toReal_ofReal hnonneg

/-- Strict relative-error Chebyshev tail bound for the `N`-sample importance estimator:
`P(|est - Z_f| > ε Z_f) ≤ (chiSqDiv π μ).toReal / (N * ε ^ 2)`. -/
theorem chebyshev_importanceEstimator_relError_lt {ν : Measure Ω} [SigmaFinite ν]
    {f g : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hf₀ : 0 ≤ᵐ[ν] f) (hg₀ : 0 ≤ᵐ[ν] g)
    (hZf : 0 < ∫ y, f y ∂ν) (hZg : 0 < ∫ y, g y ∂ν)
    (hsupp : ∀ᵐ x ∂ν, g x = 0 → f x = 0)
    (hχ : InformationTheory.chiSqDiv (normalizedMeasure ν f) (normalizedMeasure ν g) ≠ ∞)
    {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin N ↦ normalizedMeasure ν g).real
        {ω | ε * ∫ y, f y ∂ν <
          |importanceEstimator (∫ y, g y ∂ν) (importanceWeight f g) ω - ∫ y, f y ∂ν|} ≤
      (InformationTheory.chiSqDiv (normalizedMeasure ν f) (normalizedMeasure ν g)).toReal /
        (N * ε ^ 2) := by
  have : IsProbabilityMeasure (normalizedMeasure ν g) :=
    isProbabilityMeasure_normalizedMeasure hg hg₀ hZg
  refine (measureReal_mono ?_).trans
    (chebyshev_importanceEstimator_relError hf hg hf₀ hg₀ hZf hZg hsupp hχ hN hε)
  intro ω hω
  exact le_of_lt (Set.mem_ofPred.mp hω)

/-- Minimum positive sample size `N ≥ 1` ensuring that the i.i.d. importance estimator exceeds
relative error `ε` around `Z_f` with probability at most `δ`. -/
noncomputable def importanceSampleComplexity (Z_g Z_f : ℝ) (w : Ω → ℝ) (μ : Measure Ω)
    (ε δ : ℝ) : ℕ :=
  sInf {N : ℕ | 1 ≤ N ∧
    (Measure.pi fun _ : Fin N ↦ μ).real
      {ω | ε * Z_f < |importanceEstimator Z_g w ω - Z_f|} ≤ δ}

/-- Unfolding lemma for `importanceSampleComplexity`. -/
lemma importanceSampleComplexity_def (Z_g Z_f : ℝ) (w : Ω → ℝ) (μ : Measure Ω) (ε δ : ℝ) :
    importanceSampleComplexity Z_g Z_f w μ ε δ =
      sInf {N : ℕ | 1 ≤ N ∧
        (Measure.pi fun _ : Fin N ↦ μ).real
          {ω | ε * Z_f < |importanceEstimator Z_g w ω - Z_f|} ≤ δ} := by rfl

/-- Chebyshev upper bound on the importance sampling sample complexity:
`importanceSampleComplexity ≤ max 1 ⌈(chiSqDiv π μ).toReal / (δ * ε ^ 2)⌉₊`. -/
theorem importanceSampleComplexity_le_ceil {ν : Measure Ω} [SigmaFinite ν]
    {f g : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hf₀ : 0 ≤ᵐ[ν] f) (hg₀ : 0 ≤ᵐ[ν] g)
    (hZf : 0 < ∫ y, f y ∂ν) (hZg : 0 < ∫ y, g y ∂ν)
    (hsupp : ∀ᵐ x ∂ν, g x = 0 → f x = 0)
    (hχ : InformationTheory.chiSqDiv (normalizedMeasure ν f) (normalizedMeasure ν g) ≠ ∞)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    importanceSampleComplexity (∫ y, g y ∂ν) (∫ y, f y ∂ν) (importanceWeight f g)
        (normalizedMeasure ν g) ε δ ≤
      max 1 ⌈(InformationTheory.chiSqDiv (normalizedMeasure ν f)
        (normalizedMeasure ν g)).toReal / (δ * ε ^ 2)⌉₊ := by
  rw [importanceSampleComplexity_def]
  set N₀ := max 1 ⌈(InformationTheory.chiSqDiv (normalizedMeasure ν f)
    (normalizedMeasure ν g)).toReal / (δ * ε ^ 2)⌉₊
  refine Nat.sInf_le ⟨le_max_left _ _, ?_⟩
  have hN₀ : 1 ≤ N₀ := le_max_left _ _
  have htail := chebyshev_importanceEstimator_relError_lt hf hg hf₀ hg₀ hZf hZg hsupp hχ hN₀ hε
  refine htail.trans ?_
  have hN₀_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr (by omega)
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hceil : (InformationTheory.chiSqDiv (normalizedMeasure ν f)
      (normalizedMeasure ν g)).toReal / (δ * ε ^ 2) ≤ N₀ := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast le_max_right 1 _
  have hmul : (InformationTheory.chiSqDiv (normalizedMeasure ν f)
      (normalizedMeasure ν g)).toReal ≤ N₀ * (δ * ε ^ 2) :=
    (div_le_iff₀ (mul_pos hδ hε2_pos)).mp hceil
  rw [div_le_iff₀ (mul_pos hN₀_pos hε2_pos)]
  linarith

end ImportanceEstimator

/-! ### Finite discrete and uniform specialization -/

section FiniteDiscrete

universe u

variable {X : Type u} [MeasurableSpace X]

/-- Probability measure on a discrete space obtained by normalizing a weight function `Φ : X → ℝ`
against counting measure `Measure.count`. -/
noncomputable def weightedDiscreteMeasure (Φ : X → ℝ) : Measure X :=
  normalizedMeasure Measure.count Φ

/-- Unfolding lemma for `weightedDiscreteMeasure`. -/
lemma weightedDiscreteMeasure_def (Φ : X → ℝ) :
    weightedDiscreteMeasure Φ = normalizedMeasure Measure.count Φ := by rfl

private lemma integral_count_eq_sum [Fintype X] [DiscreteMeasurableSpace X] (Φ : X → ℝ) :
    ∫ y, Φ y ∂Measure.count = ∑ y, Φ y := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [Measure.real]

/-- If `Φ : X → ℝ` is nonnegative with strictly positive sum on a finite discrete space, then
`weightedDiscreteMeasure Φ` is a probability measure. -/
theorem isProbabilityMeasure_weightedDiscreteMeasure [Fintype X] [DiscreteMeasurableSpace X]
    {Φ : X → ℝ} (hΦ₀ : ∀ x, 0 ≤ Φ x) (hZ : 0 < ∑ x, Φ x) :
    IsProbabilityMeasure (weightedDiscreteMeasure Φ) := by
  rw [weightedDiscreteMeasure_def]
  exact isProbabilityMeasure_normalizedMeasure Integrable.of_finite (ae_of_all _ hΦ₀)
    (by rwa [integral_count_eq_sum])

/-- Singleton probability mass of `weightedDiscreteMeasure Φ` on a finite discrete space. -/
theorem weightedDiscreteMeasure_real_singleton [Fintype X] [DiscreteMeasurableSpace X]
    {Φ : X → ℝ} (hΦ₀ : ∀ x, 0 ≤ Φ x) (hZ : 0 < ∑ x, Φ x) (x : X) :
    (weightedDiscreteMeasure Φ).real {x} = Φ x / ∑ y, Φ y := by
  rw [weightedDiscreteMeasure_def, Measure.real, normalizedMeasure_def,
    withDensity_apply _ (measurableSet_singleton x), lintegral_singleton,
    Measure.count_singleton, mul_one, integral_count_eq_sum,
    ENNReal.toReal_ofReal (div_nonneg (hΦ₀ x) hZ.le)]

/-- The uniform probability measure `(PMF.uniformFintype X).toMeasure` coincides with
`weightedDiscreteMeasure (fun _ ↦ 1)`. -/
theorem uniformFintype_toMeasure_eq_weightedDiscreteMeasure [Fintype X] [Nonempty X]
    [DiscreteMeasurableSpace X] :
    (PMF.uniformFintype X).toMeasure = weightedDiscreteMeasure (fun _ : X ↦ (1 : ℝ)) := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), PMF.uniformFintype_apply,
    weightedDiscreteMeasure_def, normalizedMeasure_def,
    withDensity_apply _ (measurableSet_singleton x), lintegral_singleton,
    Measure.count_singleton, mul_one, integral_count_eq_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div]
  rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]

private lemma integral_uniformFintype [Fintype X] [Nonempty X] [DiscreteMeasurableSpace X]
    (h : X → ℝ) :
    ∫ x, h x ∂(PMF.uniformFintype X).toMeasure = (Fintype.card X : ℝ)⁻¹ * ∑ x, h x := by
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

/-- The Pearson $\chi^2$-divergence of `weightedDiscreteMeasure Φ` with respect to the uniform
distribution on a finite nonempty discrete space is finite. -/
theorem chiSqDiv_weightedDiscrete_uniform_ne_top [Fintype X] [Nonempty X]
    [DiscreteMeasurableSpace X] {Φ : X → ℝ} (hΦ₀ : ∀ x, 0 ≤ Φ x) (hZ : 0 < ∑ x, Φ x) :
    InformationTheory.chiSqDiv (weightedDiscreteMeasure Φ)
      (PMF.uniformFintype X).toMeasure ≠ ∞ := by
  rw [uniformFintype_toMeasure_eq_weightedDiscreteMeasure, weightedDiscreteMeasure_def,
    weightedDiscreteMeasure_def]
  have hZ1 : 0 < ∫ y, (1 : ℝ) ∂(Measure.count : Measure X) := by
    rw [integral_count_eq_sum]
    simp [Fintype.card_pos]
  rw [chiSqDiv_normalizedMeasure_ne_top_iff_integrable_sq Integrable.of_finite
    Integrable.of_finite (ae_of_all _ hΦ₀) (ae_of_all _ fun _ ↦ zero_le_one)
    (by rwa [integral_count_eq_sum]) hZ1 (ae_of_all _ fun _ h ↦ absurd h one_ne_zero)]
  have : IsProbabilityMeasure (normalizedMeasure (Measure.count : Measure X) (fun _ ↦ 1)) :=
    isProbabilityMeasure_normalizedMeasure Integrable.of_finite
      (ae_of_all _ fun _ ↦ zero_le_one) hZ1
  exact Integrable.of_finite

/-- Exact formula for `(densityRatioL2 (weightedDiscreteMeasure Φ) U).toReal` against the uniform
measure `U = (PMF.uniformFintype X).toMeasure`. -/
theorem toReal_densityRatioL2_weightedDiscrete_uniform [Fintype X] [Nonempty X]
    [DiscreteMeasurableSpace X] {Φ : X → ℝ} (hΦ₀ : ∀ x, 0 ≤ Φ x) (hZ : 0 < ∑ x, Φ x) :
    (densityRatioL2 (weightedDiscreteMeasure Φ) (PMF.uniformFintype X).toMeasure).toReal =
      ((Fintype.card X : ℝ)⁻¹ * ∑ x, Φ x ^ 2) /
        ((Fintype.card X : ℝ)⁻¹ * ∑ x, Φ x) ^ 2 := by
  have hχ := chiSqDiv_weightedDiscrete_uniform_ne_top hΦ₀ hZ
  have hZ1 : 0 < ∫ y, (1 : ℝ) ∂(Measure.count : Measure X) := by
    rw [integral_count_eq_sum]
    simp [Fintype.card_pos]
  rw [uniformFintype_toMeasure_eq_weightedDiscreteMeasure, weightedDiscreteMeasure_def,
    weightedDiscreteMeasure_def] at hχ ⊢
  rw [toReal_densityRatioL2_eq_integral_sq_div_sq Integrable.of_finite Integrable.of_finite
    (ae_of_all _ hΦ₀) (ae_of_all _ fun _ ↦ zero_le_one)
    (by rwa [integral_count_eq_sum]) hZ1 (ae_of_all _ fun _ h ↦ absurd h one_ne_zero) hχ]
  rw [← weightedDiscreteMeasure_def, ← uniformFintype_toMeasure_eq_weightedDiscreteMeasure]
  simp only [importanceWeight_apply, div_one]
  rw [integral_uniformFintype, integral_uniformFintype]

/-- Ratio bound on `densityRatioL2` for bounded positive weights: if `0 < m ≤ Φ x ≤ M` for all
`x : X`, then `(densityRatioL2 (weightedDiscreteMeasure Φ) U).toReal ≤ (M / m) ^ 2`. -/
theorem toReal_densityRatioL2_weightedDiscrete_uniform_le [Fintype X] [Nonempty X]
    [DiscreteMeasurableSpace X] {Φ : X → ℝ} {m M : ℝ} (hm : 0 < m)
    (hΦ : ∀ x, m ≤ Φ x ∧ Φ x ≤ M) :
    (densityRatioL2 (weightedDiscreteMeasure Φ) (PMF.uniformFintype X).toMeasure).toReal ≤
      (M / m) ^ 2 := by
  have hΦ₀ : ∀ x, 0 ≤ Φ x := fun x ↦ le_trans hm.le (hΦ x).1
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_ge : (Fintype.card X : ℝ) * m ≤ ∑ x : X, Φ x := by
    calc (Fintype.card X : ℝ) * m
        = ∑ _ : X, m := by simp
      _ ≤ ∑ x : X, Φ x := Finset.sum_le_sum fun x _ ↦ (hΦ x).1
  have hZ : 0 < ∑ x, Φ x := lt_of_lt_of_le (mul_pos hcard_pos hm) hsum_ge
  rw [toReal_densityRatioL2_weightedDiscrete_uniform hΦ₀ hZ, div_pow]
  have hnum : (Fintype.card X : ℝ)⁻¹ * ∑ x, Φ x ^ 2 ≤ M ^ 2 := by
    have hsum_sq : ∑ x : X, Φ x ^ 2 ≤ (Fintype.card X : ℝ) * M ^ 2 := by
      calc ∑ x : X, Φ x ^ 2
          ≤ ∑ _ : X, M ^ 2 := Finset.sum_le_sum fun x _ ↦
            sq_le_sq' (by linarith [hΦ₀ x, (hΦ x).2]) (hΦ x).2
        _ = (Fintype.card X : ℝ) * M ^ 2 := by simp
    calc (Fintype.card X : ℝ)⁻¹ * ∑ x, Φ x ^ 2
        ≤ (Fintype.card X : ℝ)⁻¹ * ((Fintype.card X : ℝ) * M ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_sq (inv_nonneg.mpr hcard_pos.le)
      _ = M ^ 2 := by field_simp [hcard_pos.ne']
  have hden : m ^ 2 ≤ ((Fintype.card X : ℝ)⁻¹ * ∑ x, Φ x) ^ 2 := by
    have hmean : m ≤ (Fintype.card X : ℝ)⁻¹ * ∑ x, Φ x := by
      calc m = (Fintype.card X : ℝ)⁻¹ * ((Fintype.card X : ℝ) * m) := by
            field_simp [hcard_pos.ne']
        _ ≤ (Fintype.card X : ℝ)⁻¹ * ∑ x, Φ x :=
            mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hcard_pos.le)
    nlinarith
  exact div_le_div₀ (sq_nonneg M) hnum (sq_pos_of_pos hm) hden

/-- Exact finite-sum formula for the KL divergence of a strictly positive weighted discrete
distribution with respect to the uniform distribution on a finite nonempty discrete space. -/
theorem toReal_klDiv_weightedDiscrete_uniform [Fintype X] [Nonempty X]
    [DiscreteMeasurableSpace X] {Φ : X → ℝ} (hΦ : ∀ x, 0 < Φ x) :
    (InformationTheory.klDiv (weightedDiscreteMeasure Φ)
      (PMF.uniformFintype X).toMeasure).toReal =
      ∑ x, (Φ x / ∑ y, Φ y) * Real.log ((Fintype.card X : ℝ) * Φ x / ∑ y, Φ y) := by
  set π := weightedDiscreteMeasure Φ
  set U := (PMF.uniformFintype X).toMeasure
  have hΦ₀ : ∀ x, 0 ≤ Φ x := fun x ↦ (hΦ x).le
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hZ : 0 < ∑ x, Φ x := Finset.sum_pos (fun x _ ↦ hΦ x) Finset.univ_nonempty
  have : IsProbabilityMeasure π := isProbabilityMeasure_weightedDiscreteMeasure hΦ₀ hZ
  have hU_ne : ∀ x : X, U {x} ≠ 0 := fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), PMF.uniformFintype_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hac : π ≪ U := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hU_ne
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac, lintegral_fintype]
  have hrn : ∀ x : X, (π.rnDeriv U x).toReal = (Fintype.card X : ℝ) * Φ x / ∑ y, Φ y := fun x ↦ by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hU_ne x) (measure_ne_top U _), ENNReal.toReal_div]
    change π.real {x} / U.real {x} = _
    rw [weightedDiscreteMeasure_real_singleton hΦ₀ hZ x, Measure.real,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), PMF.uniformFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    field_simp [hcard_pos.ne', hZ.ne']
  have hU_sing : ∀ x : X, U {x} = ENNReal.ofReal (Fintype.card X : ℝ)⁻¹ := fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), PMF.uniformFintype_apply,
      ENNReal.ofReal_inv_of_pos hcard_pos, ENNReal.ofReal_natCast]
  have hterm : ∀ x : X,
      ENNReal.ofReal (InformationTheory.klFun (π.rnDeriv U x).toReal) * U {x} =
        ENNReal.ofReal
          ((Fintype.card X : ℝ)⁻¹ *
            InformationTheory.klFun ((Fintype.card X : ℝ) * Φ x / ∑ y, Φ y)) := fun x ↦ by
    rw [hrn x, hU_sing x, ← ENNReal.ofReal_mul (InformationTheory.klFun_nonneg
      (div_nonneg (mul_nonneg hcard_pos.le (hΦ₀ x)) hZ.le)), mul_comm]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (inv_nonneg.mpr hcard_pos.le)
      (InformationTheory.klFun_nonneg (div_nonneg (mul_nonneg hcard_pos.le (hΦ₀ x)) hZ.le)),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ mul_nonneg (inv_nonneg.mpr hcard_pos.le)
      (InformationTheory.klFun_nonneg (div_nonneg (mul_nonneg hcard_pos.le (hΦ₀ x)) hZ.le)))]
  have hexpand : ∑ x : X, (Fintype.card X : ℝ)⁻¹ *
        InformationTheory.klFun ((Fintype.card X : ℝ) * Φ x / ∑ y, Φ y) =
      (∑ x : X, (Φ x / ∑ y, Φ y) * Real.log ((Fintype.card X : ℝ) * Φ x / ∑ y, Φ y)) +
        (∑ _ : X, (Fintype.card X : ℝ)⁻¹) - (∑ x : X, Φ x / ∑ y, Φ y) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [InformationTheory.klFun]
    field_simp [hcard_pos.ne', hZ.ne']
  rw [hexpand]
  have hsum1 : ∑ _ : X, (Fintype.card X : ℝ)⁻¹ = 1 := by
    simp [hcard_pos.ne']
  have hsum2 : ∑ x : X, Φ x / ∑ y, Φ y = 1 := by
    rw [← Finset.sum_div, div_self hZ.ne']
  rw [hsum1, hsum2]
  ring

end FiniteDiscrete

/-! ### Non-degenerate concrete witness on `Bool` -/

section Witness

/-- Concrete non-degenerate importance sampling witness on `Bool`: taking `Φ true = 2` and
`Φ false = 1` against the uniform proposal on `Bool` yields `(chiSqDiv π U).toReal = 1 / 9`,
`(densityRatioL2 π U).toReal = 10 / 9`, `(klDiv π U).toReal ≤ Real.log (10 / 9)`, and a finite
Chebyshev sample complexity bound `importanceSampleComplexity 2 3 w U (1 / 3) (1 / 4) ≤ 4`. -/
theorem exists_bool_importanceSampling_witness :
    ∃ Φ : Bool → ℝ,
      Φ true = 2 ∧ Φ false = 1 ∧
      let π := weightedDiscreteMeasure Φ
      let U := (PMF.uniformFintype Bool).toMeasure
      IsProbabilityMeasure π ∧
      0 < InformationTheory.chiSqDiv π U ∧
      InformationTheory.chiSqDiv π U ≠ ∞ ∧
      (InformationTheory.chiSqDiv π U).toReal = 1 / 9 ∧
      (densityRatioL2 π U).toReal = 10 / 9 ∧
      (InformationTheory.klDiv π U).toReal ≤ Real.log (10 / 9) ∧
      importanceSampleComplexity 2 3 (importanceWeight Φ (fun _ ↦ 1)) U (1 / 3) (1 / 4) ≤ 4 := by
  let Φ : Bool → ℝ := fun b ↦ if b then 2 else 1
  have hΦ₀ : ∀ b, 0 ≤ Φ b := by rintro (_ | _) <;> norm_num [Φ]
  have hsum : ∑ b : Bool, Φ b = 3 := by simp [Φ]; norm_num
  have hsum_sq : ∑ b : Bool, Φ b ^ 2 = 5 := by simp [Φ]; norm_num
  have hZ : 0 < ∑ b : Bool, Φ b := by rw [hsum]; norm_num
  set π := weightedDiscreteMeasure Φ
  set U := (PMF.uniformFintype Bool).toMeasure
  have hπ : IsProbabilityMeasure π := isProbabilityMeasure_weightedDiscreteMeasure hΦ₀ hZ
  have hχ_ne : InformationTheory.chiSqDiv π U ≠ ∞ :=
    chiSqDiv_weightedDiscrete_uniform_ne_top hΦ₀ hZ
  have hL2 : (densityRatioL2 π U).toReal = 10 / 9 := by
    rw [toReal_densityRatioL2_weightedDiscrete_uniform hΦ₀ hZ, hsum, hsum_sq]
    norm_num
  have hχ_real : (InformationTheory.chiSqDiv π U).toReal = 1 / 9 := by
    have h := toReal_densityRatioL2_of_ne_top hχ_ne
    linarith
  have hχ_pos : 0 < InformationTheory.chiSqDiv π U := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    rw [h0, ENNReal.toReal_zero] at hχ_real
    norm_num at hχ_real
  have hkl : (InformationTheory.klDiv π U).toReal ≤ Real.log (10 / 9) := by
    rw [← hL2]
    exact toReal_klDiv_le_log_densityRatioL2 hχ_ne
  have hcomp : importanceSampleComplexity 2 3 (importanceWeight Φ (fun _ ↦ 1)) U (1 / 3) (1 / 4) ≤
      4 := by
    have hZ1 : ∫ y, (1 : ℝ) ∂(Measure.count : Measure Bool) = 2 := by
      rw [integral_count_eq_sum]; norm_num
    have hZf_eq : ∫ y, Φ y ∂(Measure.count : Measure Bool) = 3 := by
      rw [integral_count_eq_sum, hsum]
    have hle := importanceSampleComplexity_le_ceil (ν := (Measure.count : Measure Bool))
      (f := Φ) (g := fun _ ↦ 1) Integrable.of_finite Integrable.of_finite
      (ae_of_all _ hΦ₀) (ae_of_all _ fun _ ↦ zero_le_one)
      (by rw [hZf_eq]; norm_num) (by rw [hZ1]; norm_num)
      (ae_of_all _ fun _ h ↦ absurd h one_ne_zero)
      (by
        simpa only [← weightedDiscreteMeasure_def,
          ← uniformFintype_toMeasure_eq_weightedDiscreteMeasure] using hχ_ne)
      (ε := 1 / 3) (δ := 1 / 4) (by norm_num) (by norm_num)
    simp only [hZ1, hZf_eq, ← weightedDiscreteMeasure_def,
      ← uniformFintype_toMeasure_eq_weightedDiscreteMeasure] at hle
    rw [hχ_real] at hle
    have hval : (1 / 9 : ℝ) / ((1 / 4 : ℝ) * (1 / 3 : ℝ) ^ 2) = 4 := by norm_num
    rw [hval] at hle
    have hceil4 : ⌈(4 : ℝ)⌉₊ = 4 := by norm_num
    rw [hceil4] at hle
    simpa using hle
  exact ⟨Φ, rfl, rfl, hπ, hχ_pos, hχ_ne, hχ_real, hL2, hkl, hcomp⟩

end Witness

end ProbabilityTheory

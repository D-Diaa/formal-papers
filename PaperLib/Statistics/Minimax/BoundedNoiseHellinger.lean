module

public import PaperLib.Analysis.Holder.IntervalHolder
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.Minimax.AssouadL2
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Smooth Compactly Supported Noise Translation and Joint-Law Hellinger Bounds

This module constructs an explicit symmetric $C^\infty$ compactly supported square-root density,
defines scaled-translated additive noise measures and joint regression design-noise laws, and
proves non-asymptotic quadratic Hellinger upper bounds in terms of $L^2(\nu)$ regression
distance (all proved under standard Lean axioms).

## Main declarations

* `ProbabilityTheory.compactSmoothUnitSqrtDensity`,
  `ProbabilityTheory.compactSmoothUnitSqrtDensity_def`,
  `ProbabilityTheory.compactSmoothUnitSqrtDensity_apply`,
  `ProbabilityTheory.compactSmoothUnitSqrtDensity_nonneg`,
  `ProbabilityTheory.compactSmoothUnitSqrtDensity_neg`,
  `ProbabilityTheory.compactSmoothUnitSqrtDensity_eq_zero_of_abs_ge`,
  `ProbabilityTheory.contDiff_compactSmoothUnitSqrtDensity`,
  `ProbabilityTheory.hasCompactSupport_compactSmoothUnitSqrtDensity`,
  `ProbabilityTheory.integral_sq_compactSmoothUnitSqrtDensity`,
  `ProbabilityTheory.integral_mul_sq_compactSmoothUnitSqrtDensity_eq_zero`,
  `ProbabilityTheory.integrable_deriv_sq_compactSmoothUnitSqrtDensity`: explicit symmetric
  $C^\infty$ square-root density supported in $[-1/2, 1/2]$ with unit $L^2$ norm.
* `ProbabilityTheory.scaledTranslateNoiseMeasure`,
  `ProbabilityTheory.scaledTranslateNoiseMeasure_def`,
  `ProbabilityTheory.scaledTranslateNoiseMeasure_apply`,
  `ProbabilityTheory.isFiniteMeasure_scaledTranslateNoiseMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_scaledTranslateNoiseMeasure`,
  `ProbabilityTheory.ae_abs_sub_le_of_scaledTranslateNoiseMeasure`,
  `ProbabilityTheory.integral_sub_eq_zero_of_scaledTranslateNoiseMeasure`,
  `ProbabilityTheory.integral_sub_sq_le_of_scaledTranslateNoiseMeasure`,
  `ProbabilityTheory.hellingerSq_scaledTranslateNoiseMeasure_le`: scaled and translated noise law
  and quadratic Hellinger bound under location shifts.
* `ProbabilityTheory.jointDesignNoiseMeasure`,
  `ProbabilityTheory.jointDesignNoiseMeasure_def`,
  `ProbabilityTheory.jointDesignNoiseMeasure_apply`,
  `ProbabilityTheory.isProbabilityMeasure_jointDesignNoiseMeasure`,
  `ProbabilityTheory.hellingerSq_jointDesignNoiseMeasure_le`,
  `ProbabilityTheory.hellingerSq_pi_jointDesignNoiseMeasure_le`: single-observation and
  $n$-sample i.i.d. Hellinger bounds for nonparametric regression models $Y = f(X) +
  \varepsilon$.
* `ProbabilityTheory.hellingerSq_scaledTranslateNoiseMeasure_self_eq_zero`,
  `ProbabilityTheory.hellingerSq_scaledTranslateNoiseMeasure_eq_two_of_le_abs`: exact zero-shift
  tightness and disjoint-support saturation for `scaledTranslateNoiseMeasure`.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal

namespace ProbabilityTheory

/-! ### Bounded-noise Hellinger translation and joint-law bounds -/

section BoundedNoiseHellinger

/-- Symmetric `C^∞` square-root density supported in `[-1/2, 1/2]` whose square integrates to `1`,
defined by normalizing `Real.smoothUnitBump` in `L²(ℝ)`. -/
def compactSmoothUnitSqrtDensity (u : ℝ) : ℝ :=
  (∫ x : ℝ, Real.smoothUnitBump x ^ 2)⁻¹ ^ (1 / 2 : ℝ) * Real.smoothUnitBump u

/-- Definitional unfolding of `ProbabilityTheory.compactSmoothUnitSqrtDensity`. -/
theorem compactSmoothUnitSqrtDensity_def :
    compactSmoothUnitSqrtDensity =
      fun u : ℝ ↦ (∫ x : ℝ, Real.smoothUnitBump x ^ 2)⁻¹ ^ (1 / 2 : ℝ) *
        Real.smoothUnitBump u := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.compactSmoothUnitSqrtDensity`. -/
@[simp, grind =]
theorem compactSmoothUnitSqrtDensity_apply (u : ℝ) :
    compactSmoothUnitSqrtDensity u =
      (∫ x : ℝ, Real.smoothUnitBump x ^ 2)⁻¹ ^ (1 / 2 : ℝ) * Real.smoothUnitBump u := by
  rfl

/-- `ProbabilityTheory.compactSmoothUnitSqrtDensity` is nonnegative everywhere. -/
theorem compactSmoothUnitSqrtDensity_nonneg (u : ℝ) :
    0 ≤ compactSmoothUnitSqrtDensity u := by
  rw [compactSmoothUnitSqrtDensity_apply]
  exact mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr Real.integral_sq_smoothUnitBump_pos.le) _)
    (Real.smoothUnitBump_nonneg u)

/-- `ProbabilityTheory.compactSmoothUnitSqrtDensity` is an even function. -/
theorem compactSmoothUnitSqrtDensity_neg (u : ℝ) :
    compactSmoothUnitSqrtDensity (-u) = compactSmoothUnitSqrtDensity u := by
  simp only [compactSmoothUnitSqrtDensity_apply, Real.smoothUnitBump_apply, neg_sq]

/-- `ProbabilityTheory.compactSmoothUnitSqrtDensity` vanishes outside `(-1/2, 1/2)`. -/
theorem compactSmoothUnitSqrtDensity_eq_zero_of_abs_ge {u : ℝ} (hu : 1 / 2 ≤ |u|) :
    compactSmoothUnitSqrtDensity u = 0 := by
  have hnot : u ∉ Ioo (-1 / 2 : ℝ) (1 / 2) := fun h ↦ by
    have habs : |u| < 1 / 2 := abs_lt.mpr ⟨by linarith [h.1], h.2⟩
    linarith
  rw [compactSmoothUnitSqrtDensity_apply, Real.smoothUnitBump_eq_zero_of_notMem hnot, mul_zero]

/-- `ProbabilityTheory.compactSmoothUnitSqrtDensity` is infinitely differentiable (`C^∞`). -/
theorem contDiff_compactSmoothUnitSqrtDensity :
    ContDiff ℝ ∞ compactSmoothUnitSqrtDensity :=
  contDiff_const.mul Real.contDiff_smoothUnitBump

/-- `ProbabilityTheory.compactSmoothUnitSqrtDensity` has compact support. -/
theorem hasCompactSupport_compactSmoothUnitSqrtDensity :
    HasCompactSupport compactSmoothUnitSqrtDensity := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)) fun u hu ↦ ?_
  by_contra hnot
  have habs : 1 / 2 ≤ |u| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h | h
    · exact le_trans (by linarith) (neg_le_abs u)
    · exact le_trans h.le (le_abs_self u)
  exact hu (compactSmoothUnitSqrtDensity_eq_zero_of_abs_ge habs)

/-- The square of `ProbabilityTheory.compactSmoothUnitSqrtDensity` integrates to `1` over `ℝ`. -/
theorem integral_sq_compactSmoothUnitSqrtDensity :
    ∫ u : ℝ, compactSmoothUnitSqrtDensity u ^ 2 = 1 := by
  set I₀ := ∫ x : ℝ, Real.smoothUnitBump x ^ 2
  have hI₀_pos : 0 < I₀ := Real.integral_sq_smoothUnitBump_pos
  have hfun : (fun u : ℝ ↦ compactSmoothUnitSqrtDensity u ^ 2) =
      fun u : ℝ ↦ (I₀⁻¹ ^ (1 / 2 : ℝ)) ^ 2 * Real.smoothUnitBump u ^ 2 := by
    ext u; rw [compactSmoothUnitSqrtDensity_apply, mul_pow]
  rw [hfun, integral_const_mul]
  have hpow : (I₀⁻¹ ^ (1 / 2 : ℝ)) ^ 2 = I₀⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hI₀_pos.le)]
    norm_num
  rw [hpow, inv_mul_cancel₀ hI₀_pos.ne']

/-- The first moment `∫ u, u * compactSmoothUnitSqrtDensity u ^ 2` vanishes by odd symmetry. -/
theorem integral_mul_sq_compactSmoothUnitSqrtDensity_eq_zero :
    ∫ u : ℝ, u * compactSmoothUnitSqrtDensity u ^ 2 = 0 := by
  let g : ℝ → ℝ := fun u ↦ u * compactSmoothUnitSqrtDensity u ^ 2
  have hneg : ∫ u : ℝ, g (-u) = ∫ u : ℝ, g u := by
    have hcomp := Measure.integral_comp_mul_left g (-1 : ℝ)
    simpa [g] using hcomp
  have hodd : ∫ u : ℝ, g (-u) = -∫ u : ℝ, g u := by
    have heq : (fun u : ℝ ↦ g (-u)) = fun u : ℝ ↦ -g u := by
      ext u; simp [g]
    rw [heq, integral_neg]
  change ∫ u : ℝ, g u = 0
  linarith

/-- The squared derivative `(deriv compactSmoothUnitSqrtDensity u) ^ 2` is Lebesgue integrable
on `ℝ`. -/
theorem integrable_deriv_sq_compactSmoothUnitSqrtDensity :
    Integrable (fun u : ℝ ↦ deriv compactSmoothUnitSqrtDensity u ^ 2) := by
  have hcd1 : ContDiff ℝ 1 compactSmoothUnitSqrtDensity :=
    contDiff_compactSmoothUnitSqrtDensity.of_le (by simp)
  have hcont : Continuous (fun u : ℝ ↦ deriv compactSmoothUnitSqrtDensity u ^ 2) :=
    (hcd1.continuous_deriv (by simp)).pow 2
  have hsupp : HasCompactSupport (fun u : ℝ ↦ deriv compactSmoothUnitSqrtDensity u ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)) fun u hu ↦ ?_
    by_contra hnot
    have hzero_on : ∀ y ∈ (Icc (-1 / 2 : ℝ) (1 / 2))ᶜ,
        compactSmoothUnitSqrtDensity y = 0 := by
      intro y hy
      rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hy
      apply compactSmoothUnitSqrtDensity_eq_zero_of_abs_ge
      rcases hy with h | h
      · exact le_trans (by linarith) (neg_le_abs y)
      · exact le_trans h.le (le_abs_self y)
    have hev : compactSmoothUnitSqrtDensity =ᶠ[nhds u] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hnot) hzero_on
    have hderiv0 : deriv compactSmoothUnitSqrtDensity u = 0 := by
      rw [hev.deriv_eq, deriv_const']
    exact hu (by simp [hderiv0])
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- Measure on `ℝ` with density `y ↦ σ⁻¹ * r₀ ((y - a) / σ) ^ 2` with respect to Lebesgue
measure. -/
def scaledTranslateNoiseMeasure (r₀ : ℝ → ℝ) (σ a : ℝ) : Measure ℝ :=
  MeasureTheory.volume.withDensity (fun y ↦ ENNReal.ofReal (σ⁻¹ * r₀ ((y - a) / σ) ^ 2))

/-- Definitional unfolding of `ProbabilityTheory.scaledTranslateNoiseMeasure`. -/
theorem scaledTranslateNoiseMeasure_def (r₀ : ℝ → ℝ) (σ a : ℝ) :
    scaledTranslateNoiseMeasure r₀ σ a =
      MeasureTheory.volume.withDensity (fun y ↦ ENNReal.ofReal (σ⁻¹ * r₀ ((y - a) / σ) ^ 2)) := by
  rfl

/-- Measurable-set evaluation of `ProbabilityTheory.scaledTranslateNoiseMeasure`. -/
@[simp, grind =]
theorem scaledTranslateNoiseMeasure_apply (r₀ : ℝ → ℝ) (σ a : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    scaledTranslateNoiseMeasure r₀ σ a s =
      ∫⁻ y in s, ENNReal.ofReal (σ⁻¹ * r₀ ((y - a) / σ) ^ 2) :=
  MeasureTheory.withDensity_apply _ hs

private lemma integral_sub_right_div_eq (g : ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    (∫ y : ℝ, σ⁻¹ * g ((y - a) / σ)) = ∫ u : ℝ, g u := by
  have hmp := measurePreserving_sub_right (volume : Measure ℝ) a
  have htrans : (∫ y : ℝ, g ((y - a) / σ)) = ∫ y : ℝ, g (y / σ) :=
    hmp.integral_comp (Homeomorph.subRight a).measurableEmbedding (fun y ↦ g (y / σ))
  rw [integral_const_mul, htrans, Measure.integral_comp_div g σ, smul_eq_mul,
    abs_of_pos hσ, ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]

private lemma integrable_sub_right_div {g : ℝ → ℝ} (hg : Integrable g)
    {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    Integrable (fun y : ℝ ↦ g ((y - a) / σ)) :=
  (measurePreserving_sub_right (volume : Measure ℝ) a).integrable_comp_emb
    (Homeomorph.subRight a).measurableEmbedding |>.mpr (hg.comp_div hσ.ne')

/-- `ProbabilityTheory.scaledTranslateNoiseMeasure r₀ σ a` is a finite measure whenever `r₀` is
continuous with compact support and `σ > 0`. -/
theorem isFiniteMeasure_scaledTranslateNoiseMeasure
    {r₀ : ℝ → ℝ} (hr₀_cont : Continuous r₀) (hr₀_supp : HasCompactSupport r₀)
    {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    IsFiniteMeasure (scaledTranslateNoiseMeasure r₀ σ a) := by
  refine ⟨?_⟩
  have hint_u : Integrable (fun u : ℝ ↦ r₀ u ^ 2) :=
    ((continuous_pow 2).comp hr₀_cont).integrable_of_hasCompactSupport
      (hr₀_supp.comp_left (g := fun u : ℝ ↦ u ^ 2) (by norm_num))
  have hint_y : Integrable (fun y : ℝ ↦ σ⁻¹ * r₀ ((y - a) / σ) ^ 2) :=
    (integrable_sub_right_div hint_u hσ a).const_mul σ⁻¹
  rw [scaledTranslateNoiseMeasure_apply r₀ σ a MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ fun _ ↦ by positivity)]
  exact ENNReal.ofReal_lt_top

/-- `ProbabilityTheory.scaledTranslateNoiseMeasure r₀ σ a` is a probability measure whenever
`r₀` is measurable, `∫ u, r₀ u ^ 2 = 1`, and `σ > 0`. -/
theorem isProbabilityMeasure_scaledTranslateNoiseMeasure
    {r₀ : ℝ → ℝ} (_hr₀_meas : Measurable r₀) (hr₀_int : ∫ u : ℝ, r₀ u ^ 2 = 1)
    {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    IsProbabilityMeasure (scaledTranslateNoiseMeasure r₀ σ a) := by
  refine ⟨?_⟩
  have hint_u : Integrable (fun u : ℝ ↦ r₀ u ^ 2) := by
    by_contra hnot
    rw [integral_undef hnot] at hr₀_int
    norm_num at hr₀_int
  have hint_y : Integrable (fun y : ℝ ↦ σ⁻¹ * r₀ ((y - a) / σ) ^ 2) :=
    (integrable_sub_right_div hint_u hσ a).const_mul σ⁻¹
  rw [scaledTranslateNoiseMeasure_apply r₀ σ a MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ fun _ ↦ by positivity),
    integral_sub_right_div_eq (fun u ↦ r₀ u ^ 2) hσ a, hr₀_int, ENNReal.ofReal_one]

/-- When `r₀` vanishes outside `(-1/2, 1/2)`, samples from
`scaledTranslateNoiseMeasure r₀ σ a` satisfy `|y - a| ≤ σ / 2` almost surely. -/
theorem ae_abs_sub_le_of_scaledTranslateNoiseMeasure
    {r₀ : ℝ → ℝ} (hr₀_supp : ∀ {u : ℝ}, 1 / 2 ≤ |u| → r₀ u = 0)
    {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∀ᵐ y ∂(scaledTranslateNoiseMeasure r₀ σ a), |y - a| ≤ σ / 2 := by
  rw [ae_iff, scaledTranslateNoiseMeasure_def]
  have hmeas_set : MeasurableSet {y : ℝ | ¬ |y - a| ≤ σ / 2} :=
    (measurableSet_le (continuous_id.sub continuous_const).abs.measurable measurable_const).compl
  rw [withDensity_apply _ hmeas_set]
  have hzero : ∀ y ∈ {y : ℝ | ¬ |y - a| ≤ σ / 2},
      ENNReal.ofReal (σ⁻¹ * r₀ ((y - a) / σ) ^ 2) = 0 := by
    intro y hy
    have hgt : σ / 2 < |y - a| := not_le.mp hy
    have hdiv_ge : 1 / 2 ≤ |(y - a) / σ| := by
      rw [abs_div, abs_of_pos hσ, le_div_iff₀ hσ]
      linarith
    simp [hr₀_supp hdiv_ge]
  exact setLIntegral_eq_zero hmeas_set hzero

/-- When `r₀` is measurable and even, the centered first moment
`∫ y, (y - a) ∂(scaledTranslateNoiseMeasure r₀ σ a)` vanishes. -/
theorem integral_sub_eq_zero_of_scaledTranslateNoiseMeasure
    {r₀ : ℝ → ℝ} (hr₀_meas : Measurable r₀) (hr₀_even : ∀ u : ℝ, r₀ (-u) = r₀ u)
    {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ y, (y - a) ∂(scaledTranslateNoiseMeasure r₀ σ a) = 0 := by
  let w : ℝ → ℝ := fun y ↦ σ⁻¹ * r₀ ((y - a) / σ) ^ 2
  have hw_meas : Measurable fun y ↦ ENNReal.ofReal (w y) :=
    ((hr₀_meas.comp ((measurable_id.sub_const a).div_const σ)).pow_const 2
      |>.const_mul _).ennreal_ofReal
  have hw_lt : ∀ᵐ y ∂volume, ENNReal.ofReal (w y) < (⊤ : ℝ≥0∞) :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [scaledTranslateNoiseMeasure_def, integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt]
  have hcongr : (fun y : ℝ ↦ (ENNReal.ofReal (w y)).toReal • (y - a)) =
      fun y : ℝ ↦ ((y - a) / σ) * r₀ ((y - a) / σ) ^ 2 := by
    ext y
    rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
    dsimp [w]
    rw [div_eq_mul_inv]
    ring
  rw [hcongr]
  let g : ℝ → ℝ := fun u ↦ u * r₀ u ^ 2
  have htrans : (∫ y : ℝ, g ((y - a) / σ)) = σ * ∫ u : ℝ, g u := by
    have hmp := measurePreserving_sub_right (volume : Measure ℝ) a
    have h1 : (∫ y : ℝ, g ((y - a) / σ)) = ∫ y : ℝ, g (y / σ) :=
      hmp.integral_comp (Homeomorph.subRight a).measurableEmbedding (fun y ↦ g (y / σ))
    rw [h1, Measure.integral_comp_div g σ, smul_eq_mul, abs_of_pos hσ]
  have hodd_int : ∫ u : ℝ, g u = 0 := by
    have hneg : ∫ u : ℝ, g (-u) = ∫ u : ℝ, g u := by
      have hcomp := Measure.integral_comp_mul_left g (-1 : ℝ)
      simpa [g] using hcomp
    have hodd : ∫ u : ℝ, g (-u) = -∫ u : ℝ, g u := by
      have heq : (fun u : ℝ ↦ g (-u)) = fun u : ℝ ↦ -g u := by
        ext u; simp [g, hr₀_even u]
      rw [heq, integral_neg]
    linarith
  change ∫ y : ℝ, g ((y - a) / σ) = 0
  rw [htrans, hodd_int, mul_zero]

/-- When `r₀` vanishes outside `(-1/2, 1/2)` and `∫ u, r₀ u ^ 2 = 1`, the centered second
moment satisfies `∫ y, (y - a) ^ 2 ∂(scaledTranslateNoiseMeasure r₀ σ a) ≤ σ ^ 2 / 4`. -/
theorem integral_sub_sq_le_of_scaledTranslateNoiseMeasure
    {r₀ : ℝ → ℝ} (hr₀_meas : Measurable r₀)
    (hr₀_supp : ∀ {u : ℝ}, 1 / 2 ≤ |u| → r₀ u = 0)
    (hr₀_int : ∫ u : ℝ, r₀ u ^ 2 = 1)
    {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ y, (y - a) ^ 2 ∂(scaledTranslateNoiseMeasure r₀ σ a) ≤ σ ^ 2 / 4 := by
  have : IsProbabilityMeasure (scaledTranslateNoiseMeasure r₀ σ a) :=
    isProbabilityMeasure_scaledTranslateNoiseMeasure hr₀_meas hr₀_int hσ a
  have hae := ae_abs_sub_le_of_scaledTranslateNoiseMeasure hr₀_supp hσ a
  have hle_ae : ∀ᵐ y ∂(scaledTranslateNoiseMeasure r₀ σ a), (y - a) ^ 2 ≤ σ ^ 2 / 4 := by
    filter_upwards [hae] with y hy
    have hsq : |y - a| ^ 2 ≤ (σ / 2) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg (y - a)]) hy
    rw [sq_abs] at hsq
    linarith
  have hint_bdd : Integrable (fun y : ℝ ↦ (y - a) ^ 2) (scaledTranslateNoiseMeasure r₀ σ a) := by
    refine Integrable.of_bound ((measurable_id.sub_const a).pow_const 2).aestronglyMeasurable
      (σ ^ 2 / 4) ?_
    filter_upwards [hle_ae] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hy
  calc ∫ y, (y - a) ^ 2 ∂(scaledTranslateNoiseMeasure r₀ σ a)
      ≤ ∫ _ : ℝ, (σ ^ 2 / 4) ∂(scaledTranslateNoiseMeasure r₀ σ a) :=
          integral_mono_ae hint_bdd (integrable_const _) hle_ae
    _ = σ ^ 2 / 4 := by simp

private lemma setIntegral_sq_le_volume_mul_setIntegral_sq
    {g : ℝ → ℝ} (s₀ : Set ℝ) (hfin : volume s₀ ≠ (⊤ : ℝ≥0∞))
    (hg_int : Integrable g (volume.restrict s₀))
    (hg2_int : Integrable (fun s : ℝ ↦ g s ^ 2) (volume.restrict s₀)) :
    (∫ s in s₀, g s) ^ 2 ≤ (volume.real s₀) * ∫ s in s₀, g s ^ 2 := by
  set μ₀ : Measure ℝ := volume.restrict s₀
  have : IsFiniteMeasure μ₀ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  rcases (measureReal_nonneg (μ := μ₀) (s := univ)).eq_or_lt with h0 | hpos
  · have hμ0 : μ₀ = 0 := Measure.measure_univ_eq_zero.mp
      ((ENNReal.toReal_eq_zero_iff _).mp h0.symm |>.resolve_right (measure_ne_top μ₀ univ))
    simp [μ₀, hμ0]
  · set A : ℝ := ∫ s, g s ∂μ₀
    set B : ℝ := ∫ s, g s ^ 2 ∂μ₀
    set V : ℝ := μ₀.real univ
    have hV_eq : V = volume.real s₀ := by simp [V, μ₀, Measure.real]
    have hquad : 0 ≤ B - 2 * (A / V) * A + (A / V) ^ 2 * V := by
      have heq : (fun s : ℝ ↦ (g s - A / V) ^ 2) =
          fun s : ℝ ↦ g s ^ 2 - 2 * (A / V) * g s + (A / V) ^ 2 := by
        ext s; ring
      have hint1 : Integrable (fun s : ℝ ↦ g s ^ 2 - 2 * (A / V) * g s) μ₀ :=
        hg2_int.sub (hg_int.const_mul (2 * (A / V)))
      calc 0 ≤ ∫ s, (g s - A / V) ^ 2 ∂μ₀ := integral_nonneg fun _ ↦ sq_nonneg _
        _ = (∫ s, (g s ^ 2 - 2 * (A / V) * g s) ∂μ₀) + ∫ _ : ℝ, (A / V) ^ 2 ∂μ₀ := by
              rw [heq, integral_add hint1 (integrable_const _)]
        _ = B - 2 * (A / V) * A + (A / V) ^ 2 * V := by
              rw [integral_sub hg2_int (hg_int.const_mul (2 * (A / V))),
                integral_const_mul, integral_const, smul_eq_mul]
              change B - 2 * (A / V) * A + V * (A / V) ^ 2 = _; ring
    have hmul : 0 ≤ V * (B - 2 * (A / V) * A + (A / V) ^ 2 * V) := mul_nonneg hpos.le hquad
    have hsimp : V * (B - 2 * (A / V) * A + (A / V) ^ 2 * V) = V * B - A ^ 2 := by
      field_simp; ring
    rw [hsimp, hV_eq] at hmul
    change A ^ 2 ≤ volume.real s₀ * B
    linarith

private lemma intervalIntegral_sq_le_abs_mul_setIntegral_sq
    {g : ℝ → ℝ} (hg : Continuous g) (d : ℝ) :
    (∫ s in (0 : ℝ)..d, g s) ^ 2 ≤ |d| * ∫ s in Set.uIoc 0 d, g s ^ 2 := by
  have hfin : volume (Set.uIoc 0 d) ≠ (⊤ : ℝ≥0∞) := by
    rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top
  have hg_int : IntegrableOn g (Set.uIoc 0 d) :=
    (hg.continuousOn.integrableOn_compact isCompact_uIcc).mono_set Set.Ioc_subset_Icc_self
  have hg2_int : IntegrableOn (fun s : ℝ ↦ g s ^ 2) (Set.uIoc 0 d) :=
    ((hg.pow 2).continuousOn.integrableOn_compact isCompact_uIcc).mono_set
      Set.Ioc_subset_Icc_self
  have hset := setIntegral_sq_le_volume_mul_setIntegral_sq (g := g) (Set.uIoc 0 d) hfin
    hg_int hg2_int
  have hvol : volume.real (Set.uIoc 0 d) = |d| := by
    rw [Measure.real, Real.volume_uIoc, sub_zero, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [hvol] at hset
  rcases le_or_gt 0 d with hd | hd
  · rw [intervalIntegral.integral_of_le hd, Set.uIoc_of_le hd]
    simpa [Set.uIoc_of_le hd] using hset
  · rw [intervalIntegral.integral_symm d 0, neg_sq,
      intervalIntegral.integral_of_le hd.le, Set.uIoc_of_ge hd.le]
    simpa [Set.uIoc_of_ge hd.le] using hset

private lemma hellingerSq_scaledTranslateNoiseMeasure_eq_integral
    {r₀ : ℝ → ℝ} (hr₀_cont : Continuous r₀) (hr₀_supp : HasCompactSupport r₀)
    (hr₀_nn : ∀ u : ℝ, 0 ≤ r₀ u) {σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    InformationTheory.hellingerSq
        (scaledTranslateNoiseMeasure r₀ σ a) (scaledTranslateNoiseMeasure r₀ σ b) =
      ∫ y : ℝ, σ⁻¹ * (r₀ ((y - a) / σ) - r₀ ((y - b) / σ)) ^ 2 := by
  have : IsFiniteMeasure (scaledTranslateNoiseMeasure r₀ σ a) :=
    isFiniteMeasure_scaledTranslateNoiseMeasure hr₀_cont hr₀_supp hσ a
  have : IsFiniteMeasure (scaledTranslateNoiseMeasure r₀ σ b) :=
    isFiniteMeasure_scaledTranslateNoiseMeasure hr₀_cont hr₀_supp hσ b
  set μ := scaledTranslateNoiseMeasure r₀ σ a
  set ν := scaledTranslateNoiseMeasure r₀ σ b
  have hμ_ac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hν_ac : ν ≪ volume := withDensity_absolutelyContinuous _ _
  have hwa : Measurable fun y : ℝ ↦ ENNReal.ofReal (σ⁻¹ * r₀ ((y - a) / σ) ^ 2) :=
    ((hr₀_cont.measurable.comp ((measurable_id.sub_const a).div_const σ)).pow_const 2
      |>.const_mul _).ennreal_ofReal
  have hwb : Measurable fun y : ℝ ↦ ENNReal.ofReal (σ⁻¹ * r₀ ((y - b) / σ) ^ 2) :=
    ((hr₀_cont.measurable.comp ((measurable_id.sub_const b).div_const σ)).pow_const 2
      |>.const_mul _).ennreal_ofReal
  have hrn_μ := Measure.rnDeriv_withDensity volume hwa
  have hrn_ν := Measure.rnDeriv_withDensity volume hwb
  rw [hellingerSq_eq_integral_of_ac hμ_ac hν_ac]
  refine integral_congr_ae ?_
  filter_upwards [hrn_μ, hrn_ν] with y hyμ hyν
  have hyμ' : (μ.rnDeriv volume) y = ENNReal.ofReal (σ⁻¹ * r₀ ((y - a) / σ) ^ 2) := hyμ
  have hyν' : (ν.rnDeriv volume) y = ENNReal.ofReal (σ⁻¹ * r₀ ((y - b) / σ) ^ 2) := hyν
  change (√((μ.rnDeriv volume y).toReal) - √((ν.rnDeriv volume y).toReal)) ^ 2 = _
  rw [hyμ', hyν', ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    Real.sqrt_mul (inv_nonneg.mpr hσ.le), Real.sqrt_mul (inv_nonneg.mpr hσ.le),
    Real.sqrt_sq (hr₀_nn _), Real.sqrt_sq (hr₀_nn _), ← mul_sub, mul_pow,
    Real.sq_sqrt (inv_nonneg.mpr hσ.le)]

private lemma integrable_scaledTranslate_diff_sq
    {r₀ : ℝ → ℝ} (hr₀_cont : Continuous r₀) (hr₀_supp : HasCompactSupport r₀)
    {σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    Integrable (fun y : ℝ ↦ σ⁻¹ * (r₀ ((y - a) / σ) - r₀ ((y - b) / σ)) ^ 2) := by
  have hint_sq : Integrable (fun u : ℝ ↦ r₀ u ^ 2) :=
    ((continuous_pow 2).comp hr₀_cont).integrable_of_hasCompactSupport
      (hr₀_supp.comp_left (g := fun u : ℝ ↦ u ^ 2) (by norm_num))
  have ha_int : Integrable (fun y : ℝ ↦ r₀ ((y - a) / σ) ^ 2) :=
    integrable_sub_right_div hint_sq hσ a
  have hb_int : Integrable (fun y : ℝ ↦ r₀ ((y - b) / σ) ^ 2) :=
    integrable_sub_right_div hint_sq hσ b
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ σ⁻¹ * (r₀ ((y - a) / σ) - r₀ ((y - b) / σ)) ^ 2) volume :=
    (((hr₀_cont.comp ((continuous_id.sub continuous_const).div_const σ)).sub
      (hr₀_cont.comp ((continuous_id.sub continuous_const).div_const σ))).pow 2
      |>.const_mul σ⁻¹).aestronglyMeasurable
  refine ((ha_int.add hb_int).const_mul (2 * σ⁻¹)).mono' hmeas (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsq2 : (r₀ ((y - a) / σ) - r₀ ((y - b) / σ)) ^ 2 ≤
      2 * (r₀ ((y - a) / σ) ^ 2 + r₀ ((y - b) / σ) ^ 2) := by
    nlinarith [sq_nonneg (r₀ ((y - a) / σ) + r₀ ((y - b) / σ))]
  calc σ⁻¹ * (r₀ ((y - a) / σ) - r₀ ((y - b) / σ)) ^ 2
      ≤ σ⁻¹ * (2 * (r₀ ((y - a) / σ) ^ 2 + r₀ ((y - b) / σ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq2 (inv_nonneg.mpr hσ.le)
    _ = 2 * σ⁻¹ * (r₀ ((y - a) / σ) ^ 2 + r₀ ((y - b) / σ) ^ 2) := by ring

/-- **Quadratic Hellinger bound under location translation**: for nonnegative `C^1` compactly
supported `r₀ : ℝ → ℝ` and `σ > 0`,
`hellingerSq (scaledTranslateNoiseMeasure r₀ σ a) (scaledTranslateNoiseMeasure r₀ σ b) ≤
  (σ⁻¹ ^ 2 * ∫ u, deriv r₀ u ^ 2) * (a - b) ^ 2`. -/
theorem hellingerSq_scaledTranslateNoiseMeasure_le
    {r₀ : ℝ → ℝ} (hr₀_cd : ContDiff ℝ 1 r₀) (hr₀_supp : HasCompactSupport r₀)
    (hr₀_nn : ∀ u : ℝ, 0 ≤ r₀ u) {σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    InformationTheory.hellingerSq
        (scaledTranslateNoiseMeasure r₀ σ a) (scaledTranslateNoiseMeasure r₀ σ b) ≤
      (σ⁻¹ ^ 2 * ∫ u : ℝ, deriv r₀ u ^ 2) * (a - b) ^ 2 := by
  rw [hellingerSq_scaledTranslateNoiseMeasure_eq_integral hr₀_cd.continuous hr₀_supp hr₀_nn hσ a b]
  have hr₀_diff : Differentiable ℝ r₀ := hr₀_cd.differentiable (by simp)
  have hr₀'_cont : Continuous (deriv r₀) := hr₀_cd.continuous_deriv (by simp)
  have hpoint : ∀ y : ℝ,
      σ⁻¹ * (r₀ ((y - a) / σ) - r₀ ((y - b) / σ)) ^ 2 ≤
        σ⁻¹ ^ 3 * |a - b| * ∫ s in Set.uIoc 0 (a - b), deriv r₀ ((y - b - s) / σ) ^ 2 := by
    intro y
    let φ : ℝ → ℝ := fun s ↦ r₀ ((y - b - s) / σ)
    have hφ_deriv : ∀ s ∈ Set.uIcc 0 (a - b),
        HasDerivAt φ (-σ⁻¹ * deriv r₀ ((y - b - s) / σ)) s := by
      intro s _
      have hinner : HasDerivAt (fun t : ℝ ↦ (y - b - t) / σ) (-σ⁻¹) s := by
        have hsub : HasDerivAt (fun t : ℝ ↦ (y - b) - t) (-1) s :=
          (hasDerivAt_id s).const_sub (y - b)
        simpa [div_eq_mul_inv, mul_comm] using hsub.div_const σ
      have hcomp := (hr₀_diff ((y - b - s) / σ)).hasDerivAt.comp s hinner
      exact hcomp.congr_deriv (by ring)
    have hcont_int : Continuous fun s : ℝ ↦ -σ⁻¹ * deriv r₀ ((y - b - s) / σ) :=
      continuous_const.mul (hr₀'_cont.comp ((continuous_const.sub continuous_id).div_const σ))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv
      (hcont_int.intervalIntegrable 0 (a - b))
    have hdiff_eq : r₀ ((y - a) / σ) - r₀ ((y - b) / σ) =
        -σ⁻¹ * ∫ s in (0 : ℝ)..(a - b), deriv r₀ ((y - b - s) / σ) := by
      have hsub_eq : y - b - (a - b) = y - a := by ring
      have hsub0 : y - b - 0 = y - b := sub_zero _
      dsimp [φ] at hftc
      rw [hsub_eq, hsub0, intervalIntegral.integral_const_mul] at hftc
      exact hftc.symm
    have hg_cont : Continuous fun s : ℝ ↦ deriv r₀ ((y - b - s) / σ) :=
      hr₀'_cont.comp ((continuous_const.sub continuous_id).div_const σ)
    have hcs := intervalIntegral_sq_le_abs_mul_setIntegral_sq hg_cont (a - b)
    calc σ⁻¹ * (r₀ ((y - a) / σ) - r₀ ((y - b) / σ)) ^ 2
        = σ⁻¹ ^ 3 * (∫ s in (0 : ℝ)..(a - b), deriv r₀ ((y - b - s) / σ)) ^ 2 := by
            rw [hdiff_eq, mul_pow, neg_sq]; ring
      _ ≤ σ⁻¹ ^ 3 * (|a - b| * ∫ s in Set.uIoc 0 (a - b), deriv r₀ ((y - b - s) / σ) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = σ⁻¹ ^ 3 * |a - b| * ∫ s in Set.uIoc 0 (a - b), deriv r₀ ((y - b - s) / σ) ^ 2 := by
            ring
  let s₀ : Set ℝ := Set.uIoc 0 (a - b)
  let F : ℝ × ℝ → ℝ := fun p ↦ deriv r₀ ((p.1 - b - p.2) / σ) ^ 2
  have hF_cont : Continuous F :=
    (hr₀'_cont.comp (((continuous_fst.sub continuous_const).sub continuous_snd).div_const σ)).pow 2
  have hint_deriv : Integrable (fun u : ℝ ↦ deriv r₀ u ^ 2) :=
    ((continuous_pow 2).comp hr₀'_cont).integrable_of_hasCompactSupport
      (hr₀_supp.deriv.comp_left (g := fun u : ℝ ↦ u ^ 2) (by norm_num))
  have hslice_int : ∀ s : ℝ, Integrable (fun y : ℝ ↦ F (y, s)) := by
    intro s
    have heq : (fun y : ℝ ↦ F (y, s)) = fun y : ℝ ↦ deriv r₀ ((y - (b + s)) / σ) ^ 2 := by
      ext y; dsimp [F]; ring_nf
    rw [heq]
    exact integrable_sub_right_div hint_deriv hσ (b + s)
  have hslice_val : ∀ s : ℝ, (∫ y : ℝ, F (y, s)) = σ * ∫ u : ℝ, deriv r₀ u ^ 2 := by
    intro s
    have heq : (fun y : ℝ ↦ F (y, s)) = fun y : ℝ ↦ deriv r₀ ((y - (b + s)) / σ) ^ 2 := by
      ext y; dsimp [F]; ring_nf
    rw [heq]
    have hmp := measurePreserving_sub_right (volume : Measure ℝ) (b + s)
    have htrans : (∫ y : ℝ, deriv r₀ ((y - (b + s)) / σ) ^ 2) =
        ∫ y : ℝ, deriv r₀ (y / σ) ^ 2 :=
      hmp.integral_comp (Homeomorph.subRight (b + s)).measurableEmbedding
        (fun y ↦ deriv r₀ (y / σ) ^ 2)
    rw [htrans, Measure.integral_comp_div (fun u ↦ deriv r₀ u ^ 2) σ, smul_eq_mul, abs_of_pos hσ]
  have : IsFiniteMeasure (volume.restrict s₀) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have hF_int : Integrable F (volume.prod (volume.restrict s₀)) := by
    rw [integrable_prod_iff' hF_cont.aestronglyMeasurable]
    refine ⟨ae_of_all _ hslice_int, ?_⟩
    have heq : (fun s : ℝ ↦ ∫ y : ℝ, ‖F (y, s)‖) =
        fun _ : ℝ ↦ σ * ∫ u : ℝ, deriv r₀ u ^ 2 := by
      ext s
      have hnn : ∀ y : ℝ, ‖F (y, s)‖ = F (y, s) := fun y ↦ Real.norm_of_nonneg (sq_nonneg _)
      simp_rw [hnn]
      exact hslice_val s
    rw [heq]
    exact integrable_const _
  have hswap :
      (∫ y : ℝ, ∫ s in s₀, deriv r₀ ((y - b - s) / σ) ^ 2) =
        |a - b| * σ * ∫ u : ℝ, deriv r₀ u ^ 2 := by
    change (∫ y : ℝ, ∫ s, F (y, s) ∂(volume.restrict s₀)) = _
    rw [integral_integral_swap hF_int]
    simp_rw [hslice_val]
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_uIoc,
      sub_zero, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
    ring
  have hint_lhs := integrable_scaledTranslate_diff_sq hr₀_cd.continuous hr₀_supp hσ a b
  have hint_rhs : Integrable (fun y : ℝ ↦
      σ⁻¹ ^ 3 * |a - b| * ∫ s in s₀, deriv r₀ ((y - b - s) / σ) ^ 2) :=
    hF_int.integral_prod_left.const_mul _
  calc ∫ y : ℝ, σ⁻¹ * (r₀ ((y - a) / σ) - r₀ ((y - b) / σ)) ^ 2
      ≤ ∫ y : ℝ, σ⁻¹ ^ 3 * |a - b| * ∫ s in s₀, deriv r₀ ((y - b - s) / σ) ^ 2 :=
          integral_mono hint_lhs hint_rhs hpoint
    _ = σ⁻¹ ^ 3 * |a - b| * (|a - b| * σ * ∫ u : ℝ, deriv r₀ u ^ 2) := by
          rw [integral_const_mul, hswap]
    _ = (σ⁻¹ ^ 2 * ∫ u : ℝ, deriv r₀ u ^ 2) * (a - b) ^ 2 := by
          rw [← sq_abs (a - b)]
          field_simp

/-- Joint distribution of `(X, f X + ε)` on `𝓧 × ℝ` where `X ~ ν` and
`ε ~ scaledTranslateNoiseMeasure r₀ σ 0`. -/
def jointDesignNoiseMeasure {𝓧 : Type*} [MeasurableSpace 𝓧]
    (ν : Measure 𝓧) (r₀ : ℝ → ℝ) (σ : ℝ) (f : 𝓧 → ℝ) : Measure (𝓧 × ℝ) :=
  (ν.prod (scaledTranslateNoiseMeasure r₀ σ 0)).map (fun p ↦ (p.1, f p.1 + p.2))

/-- Definitional unfolding of `ProbabilityTheory.jointDesignNoiseMeasure`. -/
theorem jointDesignNoiseMeasure_def {𝓧 : Type*} [MeasurableSpace 𝓧]
    (ν : Measure 𝓧) (r₀ : ℝ → ℝ) (σ : ℝ) (f : 𝓧 → ℝ) :
    jointDesignNoiseMeasure ν r₀ σ f =
      (ν.prod (scaledTranslateNoiseMeasure r₀ σ 0)).map (fun p ↦ (p.1, f p.1 + p.2)) := by
  rfl

/-- Measurable-set evaluation of `ProbabilityTheory.jointDesignNoiseMeasure`. -/
@[simp, grind =]
theorem jointDesignNoiseMeasure_apply {𝓧 : Type*} [MeasurableSpace 𝓧]
    (ν : Measure 𝓧) (r₀ : ℝ → ℝ) (σ : ℝ) (f : 𝓧 → ℝ) (hf : Measurable f)
    {s : Set (𝓧 × ℝ)} (hs : MeasurableSet s) :
    jointDesignNoiseMeasure ν r₀ σ f s =
      (ν.prod (scaledTranslateNoiseMeasure r₀ σ 0)) ((fun p ↦ (p.1, f p.1 + p.2)) ⁻¹' s) := by
  have hmap : Measurable fun p : 𝓧 × ℝ ↦ (p.1, f p.1 + p.2) :=
    measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
  rw [jointDesignNoiseMeasure_def, Measure.map_apply hmap hs]

/-- `ProbabilityTheory.jointDesignNoiseMeasure ν r₀ σ f` is a probability measure whenever
`ν` is a probability measure, `r₀` is measurable with `∫ u, r₀ u ^ 2 = 1`, `σ > 0`, and `f`
is measurable. -/
theorem isProbabilityMeasure_jointDesignNoiseMeasure {𝓧 : Type*} [MeasurableSpace 𝓧]
    (ν : Measure 𝓧) [IsProbabilityMeasure ν]
    {r₀ : ℝ → ℝ} (hr₀_meas : Measurable r₀) (hr₀_int : ∫ u : ℝ, r₀ u ^ 2 = 1)
    {σ : ℝ} (hσ : 0 < σ) {f : 𝓧 → ℝ} (hf : Measurable f) :
    IsProbabilityMeasure (jointDesignNoiseMeasure ν r₀ σ f) := by
  have : IsProbabilityMeasure (scaledTranslateNoiseMeasure r₀ σ 0) :=
    isProbabilityMeasure_scaledTranslateNoiseMeasure hr₀_meas hr₀_int hσ 0
  have hmap : Measurable fun p : 𝓧 × ℝ ↦ (p.1, f p.1 + p.2) :=
    measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
  refine ⟨?_⟩
  rw [jointDesignNoiseMeasure_def, Measure.map_apply hmap MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private lemma jointDesignNoiseMeasure_eq_withDensity {𝓧 : Type*} [MeasurableSpace 𝓧]
    (ν : Measure 𝓧) {r₀ : ℝ → ℝ} (hr₀_meas : Measurable r₀) (σ : ℝ)
    {f : 𝓧 → ℝ} (hf : Measurable f) :
    jointDesignNoiseMeasure ν r₀ σ f =
      (ν.prod volume).withDensity
        (fun q : 𝓧 × ℝ ↦ ENNReal.ofReal (σ⁻¹ * r₀ ((q.2 - f q.1) / σ) ^ 2)) := by
  let φ : (𝓧 × ℝ) ≃ᵐ (𝓧 × ℝ) :=
    { toFun := fun p ↦ (p.1, f p.1 + p.2)
      invFun := fun q ↦ (q.1, q.2 - f q.1)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp
      measurable_toFun := measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hf.comp measurable_fst)) }
  have hprod_map : (ν.prod (volume : Measure ℝ)).map φ = ν.prod volume := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply φ.measurable hs, Measure.prod_apply (hs.preimage φ.measurable),
      Measure.prod_apply hs]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hpre : (Prod.mk x ⁻¹' (φ ⁻¹' s)) = (fun u : ℝ ↦ u + f x) ⁻¹' (Prod.mk x ⁻¹' s) := by
      ext u; simp [φ, add_comm]
    dsimp only
    rw [hpre, (measurePreserving_add_right (volume : Measure ℝ) (f x)).measure_preimage
      (hs.preimage measurable_prodMk_left).nullMeasurableSet]
  let w₀ : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (σ⁻¹ * r₀ ((u - 0) / σ) ^ 2)
  have hw₀ : Measurable w₀ :=
    ((hr₀_meas.comp ((measurable_id.sub_const 0).div_const σ)).pow_const 2
      |>.const_mul _).ennreal_ofReal
  rw [jointDesignNoiseMeasure_def, scaledTranslateNoiseMeasure_def, prod_withDensity_right hw₀]
  change ((ν.prod (volume : Measure ℝ)).withDensity (fun p ↦ w₀ p.2)).map φ = _
  rw [φ.map_withDensity, hprod_map]
  congr 1
  ext q
  simp [w₀, φ]

/-- **Single-observation Hellinger bound for regression with bounded smooth noise**:
`hellingerSq (jointDesignNoiseMeasure ν r₀ σ f) (jointDesignNoiseMeasure ν r₀ σ g) ≤
  (σ⁻¹ ^ 2 * ∫ u, deriv r₀ u ^ 2) * ∫ x, (f x - g x) ^ 2 ∂ν`. -/
theorem hellingerSq_jointDesignNoiseMeasure_le {𝓧 : Type*} [MeasurableSpace 𝓧]
    (ν : Measure 𝓧) [IsFiniteMeasure ν]
    {r₀ : ℝ → ℝ} (hr₀_cd : ContDiff ℝ 1 r₀) (hr₀_supp : HasCompactSupport r₀)
    (hr₀_nn : ∀ u : ℝ, 0 ≤ r₀ u) {σ : ℝ} (hσ : 0 < σ)
    {f g : 𝓧 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hint : Integrable (fun x ↦ (f x - g x) ^ 2) ν) :
    InformationTheory.hellingerSq
        (jointDesignNoiseMeasure ν r₀ σ f) (jointDesignNoiseMeasure ν r₀ σ g) ≤
      (σ⁻¹ ^ 2 * ∫ u : ℝ, deriv r₀ u ^ 2) * ∫ x, (f x - g x) ^ 2 ∂ν := by
  have : IsFiniteMeasure (scaledTranslateNoiseMeasure r₀ σ 0) :=
    isFiniteMeasure_scaledTranslateNoiseMeasure hr₀_cd.continuous hr₀_supp hσ 0
  have hmap_f : Measurable fun p : 𝓧 × ℝ ↦ (p.1, f p.1 + p.2) :=
    measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
  have hmap_g : Measurable fun p : 𝓧 × ℝ ↦ (p.1, g p.1 + p.2) :=
    measurable_fst.prodMk ((hg.comp measurable_fst).add measurable_snd)
  have : IsFiniteMeasure (jointDesignNoiseMeasure ν r₀ σ f) := ⟨by
    rw [jointDesignNoiseMeasure_def, Measure.map_apply hmap_f MeasurableSet.univ,
      Set.preimage_univ]
    exact measure_lt_top _ _⟩
  have : IsFiniteMeasure (jointDesignNoiseMeasure ν r₀ σ g) := ⟨by
    rw [jointDesignNoiseMeasure_def, Measure.map_apply hmap_g MeasurableSet.univ,
      Set.preimage_univ]
    exact measure_lt_top _ _⟩
  have hr₀_meas : Measurable r₀ := hr₀_cd.continuous.measurable
  have hf_dens := jointDesignNoiseMeasure_eq_withDensity ν hr₀_meas σ hf
  have hg_dens := jointDesignNoiseMeasure_eq_withDensity ν hr₀_meas σ hg
  have hf_ac : jointDesignNoiseMeasure ν r₀ σ f ≪ ν.prod volume :=
    hf_dens ▸ withDensity_absolutelyContinuous _ _
  have hg_ac : jointDesignNoiseMeasure ν r₀ σ g ≪ ν.prod volume :=
    hg_dens ▸ withDensity_absolutelyContinuous _ _
  have hwf_meas : Measurable fun q : 𝓧 × ℝ ↦ ENNReal.ofReal (σ⁻¹ * r₀ ((q.2 - f q.1) / σ) ^ 2) :=
    ((hr₀_meas.comp ((measurable_snd.sub (hf.comp measurable_fst)).div_const σ)).pow_const 2
      |>.const_mul _).ennreal_ofReal
  have hwg_meas : Measurable fun q : 𝓧 × ℝ ↦ ENNReal.ofReal (σ⁻¹ * r₀ ((q.2 - g q.1) / σ) ^ 2) :=
    ((hr₀_meas.comp ((measurable_snd.sub (hg.comp measurable_fst)).div_const σ)).pow_const 2
      |>.const_mul _).ennreal_ofReal
  have hrn_f := hf_dens ▸ Measure.rnDeriv_withDensity (ν.prod volume) hwf_meas
  have hrn_g := hg_dens ▸ Measure.rnDeriv_withDensity (ν.prod volume) hwg_meas
  rw [hellingerSq_eq_integral_of_ac hf_ac hg_ac]
  let F : 𝓧 × ℝ → ℝ := fun q ↦
    σ⁻¹ * (r₀ ((q.2 - f q.1) / σ) - r₀ ((q.2 - g q.1) / σ)) ^ 2
  have hcongr : (fun q : 𝓧 × ℝ ↦
      (√(((jointDesignNoiseMeasure ν r₀ σ f).rnDeriv (ν.prod volume) q).toReal) -
        √(((jointDesignNoiseMeasure ν r₀ σ g).rnDeriv (ν.prod volume) q).toReal)) ^ 2) =ᵐ[
      ν.prod volume]
      F := by
    filter_upwards [hrn_f, hrn_g] with q hqf hqg
    rw [hqf, hqg, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      Real.sqrt_mul (inv_nonneg.mpr hσ.le), Real.sqrt_mul (inv_nonneg.mpr hσ.le),
      Real.sqrt_sq (hr₀_nn _), Real.sqrt_sq (hr₀_nn _), ← mul_sub, mul_pow,
      Real.sq_sqrt (inv_nonneg.mpr hσ.le)]
  rw [integral_congr_ae hcongr]
  have hF_meas : Measurable F := by
    have h1 := hr₀_meas.comp ((measurable_snd.sub (hf.comp measurable_fst)).div_const σ)
    have h2 := hr₀_meas.comp ((measurable_snd.sub (hg.comp measurable_fst)).div_const σ)
    exact ((h1.sub h2).pow_const 2).const_mul σ⁻¹
  have hslice_le : ∀ x : 𝓧,
      (∫ y : ℝ, F (x, y)) ≤ (σ⁻¹ ^ 2 * ∫ u : ℝ, deriv r₀ u ^ 2) * (f x - g x) ^ 2 := by
    intro x
    rw [← hellingerSq_scaledTranslateNoiseMeasure_eq_integral
      hr₀_cd.continuous hr₀_supp hr₀_nn hσ (f x) (g x)]
    exact hellingerSq_scaledTranslateNoiseMeasure_le hr₀_cd hr₀_supp hr₀_nn hσ (f x) (g x)
  have hslice_int : ∀ x : 𝓧, Integrable (fun y : ℝ ↦ F (x, y)) :=
    fun x ↦ integrable_scaledTranslate_diff_sq hr₀_cd.continuous hr₀_supp hσ (f x) (g x)
  have hF_int : Integrable F (ν.prod volume) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ hslice_int, ?_⟩
    have hmeas_norm : AEStronglyMeasurable (fun x : 𝓧 ↦ ∫ y : ℝ, ‖F (x, y)‖) ν := by
      have heq : (fun x : 𝓧 ↦ ∫ y : ℝ, ‖F (x, y)‖) = fun x : 𝓧 ↦ ∫ y : ℝ, F (x, y) := by
        ext x; refine integral_congr_ae (ae_of_all _ fun y ↦ Real.norm_of_nonneg (by positivity))
      rw [heq]
      exact hF_meas.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    refine (hint.const_mul (σ⁻¹ ^ 2 * ∫ u : ℝ, deriv r₀ u ^ 2)).mono' hmeas_norm
      (ae_of_all _ fun x ↦ ?_)
    have heq : (∫ y : ℝ, ‖F (x, y)‖) = ∫ y : ℝ, F (x, y) :=
      integral_congr_ae (ae_of_all _ fun y ↦ Real.norm_of_nonneg (by positivity))
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), heq]
    exact hslice_le x
  rw [integral_prod F hF_int]
  calc ∫ x : 𝓧, ∫ y : ℝ, F (x, y) ∂volume ∂ν
      ≤ ∫ x : 𝓧, (σ⁻¹ ^ 2 * ∫ u : ℝ, deriv r₀ u ^ 2) * (f x - g x) ^ 2 ∂ν :=
          integral_mono hF_int.integral_prod_left
            (hint.const_mul (σ⁻¹ ^ 2 * ∫ u : ℝ, deriv r₀ u ^ 2)) hslice_le
    _ = (σ⁻¹ ^ 2 * ∫ u : ℝ, deriv r₀ u ^ 2) * ∫ x, (f x - g x) ^ 2 ∂ν :=
          integral_const_mul _ _

/-- **Tensorized `n`-sample i.i.d. Hellinger bound for regression with bounded smooth noise**:
`hellingerSq (Measure.pi fun _ : Fin n ↦ jointDesignNoiseMeasure ν r₀ σ f)
  (Measure.pi fun _ : Fin n ↦ jointDesignNoiseMeasure ν r₀ σ g) ≤
    (n : ℝ) * (σ⁻¹ ^ 2 * ∫ u, deriv r₀ u ^ 2) * ∫ x, (f x - g x) ^ 2 ∂ν`. -/
theorem hellingerSq_pi_jointDesignNoiseMeasure_le {𝓧 : Type*} [MeasurableSpace 𝓧]
    (ν : Measure 𝓧) [IsProbabilityMeasure ν]
    {r₀ : ℝ → ℝ} (hr₀_cd : ContDiff ℝ 1 r₀) (hr₀_supp : HasCompactSupport r₀)
    (hr₀_nn : ∀ u : ℝ, 0 ≤ r₀ u) (hr₀_int : ∫ u : ℝ, r₀ u ^ 2 = 1)
    {σ : ℝ} (hσ : 0 < σ)
    {f g : 𝓧 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hint : Integrable (fun x ↦ (f x - g x) ^ 2) ν) (n : ℕ) :
    InformationTheory.hellingerSq
        (Measure.pi fun _ : Fin n ↦ jointDesignNoiseMeasure ν r₀ σ f)
        (Measure.pi fun _ : Fin n ↦ jointDesignNoiseMeasure ν r₀ σ g) ≤
      (n : ℝ) * (σ⁻¹ ^ 2 * ∫ u : ℝ, deriv r₀ u ^ 2) * ∫ x, (f x - g x) ^ 2 ∂ν := by
  have : IsProbabilityMeasure (jointDesignNoiseMeasure ν r₀ σ f) :=
    isProbabilityMeasure_jointDesignNoiseMeasure ν hr₀_cd.continuous.measurable hr₀_int hσ hf
  have : IsProbabilityMeasure (jointDesignNoiseMeasure ν r₀ σ g) :=
    isProbabilityMeasure_jointDesignNoiseMeasure ν hr₀_cd.continuous.measurable hr₀_int hσ hg
  calc InformationTheory.hellingerSq
        (Measure.pi fun _ : Fin n ↦ jointDesignNoiseMeasure ν r₀ σ f)
        (Measure.pi fun _ : Fin n ↦ jointDesignNoiseMeasure ν r₀ σ g)
      ≤ (n : ℝ) * InformationTheory.hellingerSq
          (jointDesignNoiseMeasure ν r₀ σ f) (jointDesignNoiseMeasure ν r₀ σ g) :=
          hellingerSq_pi_const_le _ _ n
    _ ≤ (n : ℝ) * ((σ⁻¹ ^ 2 * ∫ u : ℝ, deriv r₀ u ^ 2) * ∫ x, (f x - g x) ^ 2 ∂ν) :=
          mul_le_mul_of_nonneg_left
            (hellingerSq_jointDesignNoiseMeasure_le ν hr₀_cd hr₀_supp hr₀_nn hσ hf hg hint)
            (Nat.cast_nonneg n)
    _ = (n : ℝ) * (σ⁻¹ ^ 2 * ∫ u : ℝ, deriv r₀ u ^ 2) * ∫ x, (f x - g x) ^ 2 ∂ν := by ring

end BoundedNoiseHellinger

/-! ### Tightness and disjoint-support saturation -/

section Sharpness

/-- **Exact tightness at zero shift**:
`hellingerSq (scaledTranslateNoiseMeasure r₀ σ a) (scaledTranslateNoiseMeasure r₀ σ a) = 0`. -/
theorem hellingerSq_scaledTranslateNoiseMeasure_self_eq_zero
    (r₀ : ℝ → ℝ) (σ a : ℝ) :
    InformationTheory.hellingerSq
        (scaledTranslateNoiseMeasure r₀ σ a) (scaledTranslateNoiseMeasure r₀ σ a) = 0 :=
  InformationTheory.hellingerSq_self _

/-- **Saturation at disjoint supports**: when `r₀` is supported in `[-1/2, 1/2]` with
`∫ u, r₀ u ^ 2 = 1` and `σ ≤ |a - b|`, the shifted noise distributions have disjoint supports
and `hellingerSq` saturates at `2`. -/
theorem hellingerSq_scaledTranslateNoiseMeasure_eq_two_of_le_abs
    {r₀ : ℝ → ℝ} (hr₀_meas : Measurable r₀)
    (hr₀_supp : ∀ {u : ℝ}, 1 / 2 ≤ |u| → r₀ u = 0)
    (hr₀_int : ∫ u : ℝ, r₀ u ^ 2 = 1)
    {σ : ℝ} (hσ : 0 < σ) {a b : ℝ} (hab : σ ≤ |a - b|) :
    InformationTheory.hellingerSq
        (scaledTranslateNoiseMeasure r₀ σ a) (scaledTranslateNoiseMeasure r₀ σ b) = 2 := by
  have : IsProbabilityMeasure (scaledTranslateNoiseMeasure r₀ σ a) :=
    isProbabilityMeasure_scaledTranslateNoiseMeasure hr₀_meas hr₀_int hσ a
  have : IsProbabilityMeasure (scaledTranslateNoiseMeasure r₀ σ b) :=
    isProbabilityMeasure_scaledTranslateNoiseMeasure hr₀_meas hr₀_int hσ b
  set μ := scaledTranslateNoiseMeasure r₀ σ a
  set ν := scaledTranslateNoiseMeasure r₀ σ b
  have hμ_ac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hν_ac : ν ≪ volume := withDensity_absolutelyContinuous _ _
  have hrn_μ : μ.rnDeriv volume =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (σ⁻¹ * r₀ ((y - a) / σ) ^ 2) :=
    Measure.rnDeriv_withDensity volume
      (((hr₀_meas.comp ((measurable_id.sub_const a).div_const σ)).pow_const 2
        |>.const_mul _).ennreal_ofReal)
  have hrn_ν : ν.rnDeriv volume =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (σ⁻¹ * r₀ ((y - b) / σ) ^ 2) :=
    Measure.rnDeriv_withDensity volume
      (((hr₀_meas.comp ((measurable_id.sub_const b).div_const σ)).pow_const 2
        |>.const_mul _).ennreal_ofReal)
  have haff : InformationTheory.hellingerAffinity μ ν = 0 := by
    rw [hellingerAffinity_eq_integral_of_ac hμ_ac hν_ac]
    have hzero :
        (fun y : ℝ ↦ √((μ.rnDeriv volume y).toReal * (ν.rnDeriv volume y).toReal)) =ᵐ[volume]
          fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [hrn_μ, hrn_ν] with y hyμ hyν
      rw [hyμ, hyν, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
      have htri : σ ≤ |y - a| + |y - b| := by
        calc σ ≤ |a - b| := hab
          _ = |(y - b) - (y - a)| := by congr 1; ring
          _ ≤ |y - b| + |y - a| := abs_sub _ _
          _ = |y - a| + |y - b| := add_comm _ _
      have hdisj : 1 / 2 ≤ |(y - a) / σ| ∨ 1 / 2 ≤ |(y - b) / σ| := by
        rw [abs_div, abs_div, abs_of_pos hσ, le_div_iff₀ hσ, le_div_iff₀ hσ]
        by_contra hnot
        push Not at hnot
        linarith
      rcases hdisj with hya | hyb
      · simp [hr₀_supp hya]
      · simp [hr₀_supp hyb]
    rw [integral_congr_ae hzero, integral_zero]
  rw [hellingerSq_eq_two_mul_one_sub_hellingerAffinity, haff, sub_zero, mul_one]

end Sharpness

end ProbabilityTheory

end

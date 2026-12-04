module

public import PaperLib.Probability.ConvexOrder.CallOption
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Stop-Loss Distance and Uniform Call-Payoff Smoothing

Foundational stop-loss distance infrastructure and Lefèvre–Utev uniform call-payoff smoothing
on `ℝ`, built on `ProbabilityTheory.callPayoff`, `ProbabilityTheory.callPriceMeasure`, and
`TauCeti.wassersteinEDist`:

1. **Stop-loss distance**: defines `ProbabilityTheory.stopLossDist` as the uniform supremum
   `⨆ a : ℝ, |callPriceMeasure μ a - callPriceMeasure ν a|`, proves symmetry, nonnegativity,
   uniform boundedness for probability measures with integrable identity, characterization of upper
   bounds, the triangle inequality, Wasserstein domination `d_SL ≤ W₁`, and the nonnegative
   equal-mean half-line strike reduction `a ∈ Set.Ici (0 : ℝ)`.
2. **Uniform call-payoff smoothing & Lefèvre–Utev inequality**: defines
   `ProbabilityTheory.smoothedCallPayoff` by uniform shift averaging over `(0, ε)`, establishes its
   uniform-measure expectation identity and exact piecewise `C¹` closed form, proves uniform
   derivative bounds `0 ≤ f' ≤ 1`, `ε⁻¹`-Lipschitz continuity of the derivative, pointwise
   approximation error `0 ≤ h_{a,ε}(x) - h_a(x) ≤ ε / 2`, integrability and supremum boundedness,
   global and nonnegative equal-mean Lefèvre–Utev smoothing inequalities, and the `2 * √A`
   optimization lemma.
3. **Benchmarks**: evaluates `stopLossDist (Measure.dirac 0) (Measure.dirac 1) = 1` (attaining
   `d_SL = W₁`) and exhibits a strict inequality witness `d_SL = 1 / 2 < 1 = W₁` between
   `Measure.dirac 1` and `barycentricBalayageMeasure 0 1 2`.

## Main declarations

* `ProbabilityTheory.stopLossDist`: stop-loss distance between Borel measures on `ℝ`.
* `ProbabilityTheory.bddAbove_range_abs_callPriceMeasure_sub`,
  `ProbabilityTheory.stopLossDist_le_iff`, `ProbabilityTheory.stopLossDist_triangle`:
  boundedness, supremum characterization, and triangle inequality for `stopLossDist`.
* `ProbabilityTheory.stopLossDist_le_toReal_wassersteinEDist_one`: domination by `W₁`.
* `ProbabilityTheory.callPriceMeasure_of_nonpos`, `ProbabilityTheory.stopLossDist_eq_ciSup_Ici`,
  `ProbabilityTheory.stopLossDist_le_iff_nonneg`: half-line strike reduction for nonnegative
  equal-mean probability measures.
* `ProbabilityTheory.smoothedCallPayoff`,
  `ProbabilityTheory.smoothedCallPayoff_eq_integral_uniform`,
  `ProbabilityTheory.contDiff_one_smoothedCallPayoff`,
  `ProbabilityTheory.deriv_smoothedCallPayoff`,
  `ProbabilityTheory.abs_deriv_smoothedCallPayoff_sub_le`: uniformly smoothed call payoff and
  its `C¹` / Lipschitz-derivative regularity.
* `ProbabilityTheory.stopLossDist_le_add_iSup_smoothedCallPayoff`,
  `ProbabilityTheory.stopLossDist_le_add_iSup_Ici_smoothedCallPayoff`,
  `ProbabilityTheory.stopLossDist_le_two_mul_sqrt_of_forall_pos`: global and half-line
  Lefèvre–Utev smoothing inequalities and square-root optimization.
* `ProbabilityTheory.stopLossDist_dirac_zero_dirac_one`,
  `ProbabilityTheory.stopLossDist_dirac_one_barycentricBalayageMeasure_lt_wassersteinEDist`:
  exact and strict-separation benchmark witnesses.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Stop-Loss Distance and Basic Properties -/

section StopLossDistance

/-- The stop-loss distance `d_SL(μ, ν) = ⨆ a : ℝ, |C_μ(a) - C_ν(a)|` between two Borel
measures on `ℝ`, measuring the maximal discrepancy of expected call payoffs across strikes. -/
noncomputable def stopLossDist (μ ν : Measure ℝ) : ℝ :=
  ⨆ a : ℝ, |callPriceMeasure μ a - callPriceMeasure ν a|

/-- Definitional unfolding of `ProbabilityTheory.stopLossDist`. -/
lemma stopLossDist_def (μ ν : Measure ℝ) :
    stopLossDist μ ν = ⨆ a : ℝ, |callPriceMeasure μ a - callPriceMeasure ν a| := by rfl

/-- The stop-loss distance from a measure to itself vanishes. -/
@[simp]
theorem stopLossDist_self (μ : Measure ℝ) : stopLossDist μ μ = 0 := by
  simp [stopLossDist_def]

/-- Symmetry of the stop-loss distance `stopLossDist μ ν = stopLossDist ν μ`. -/
theorem stopLossDist_comm (μ ν : Measure ℝ) : stopLossDist μ ν = stopLossDist ν μ := by
  simp only [stopLossDist_def, abs_sub_comm]

/-- The stop-loss distance is nonnegative for all Borel measures `μ` and `ν` on `ℝ`. -/
theorem stopLossDist_nonneg (μ ν : Measure ℝ) : 0 ≤ stopLossDist μ ν :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

private lemma abs_callPayoff_add_min_le (a x : ℝ) : |callPayoff a x + min a 0| ≤ |x| := by
  rw [callPayoff_apply]
  rcases le_total a 0 with ha | ha
  · rw [min_eq_left ha]
    rcases le_total x a with hxa | hax
    · rw [max_eq_right (sub_nonpos.mpr hxa), zero_add, abs_of_nonpos ha,
        abs_of_nonpos (hxa.trans ha)]
      linarith
    · rw [max_eq_left (sub_nonneg.mpr hax), sub_add_cancel]
  · rw [min_eq_right ha, add_zero]
    rcases le_total x a with hxa | hax
    · rw [max_eq_right (sub_nonpos.mpr hxa), abs_zero]; exact abs_nonneg x
    · rw [max_eq_left (sub_nonneg.mpr hax), abs_of_nonneg (sub_nonneg.mpr hax)]
      exact (sub_le_self x ha).trans (le_abs_self x)

private lemma abs_callPriceMeasure_add_min_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (a : ℝ) :
    |callPriceMeasure μ a + min a 0| ≤ ∫ x, |x| ∂μ := by
  have h1 : callPriceMeasure μ a + min a 0 = ∫ x, (callPayoff a x + min a 0) ∂μ := by
    rw [callPriceMeasure_apply, integral_add (integrable_callPayoff_of_integrable_id hμ a)
      (integrable_const (min a 0)), integral_const, probReal_univ, one_smul]
  rw [h1]
  refine (abs_integral_le_integral_abs).trans ?_
  exact integral_mono ((integrable_callPayoff_of_integrable_id hμ a).add (integrable_const _)).abs
    hμ.norm (abs_callPayoff_add_min_le a)

/-- For Borel probability measures `μ` and `ν` on `ℝ` with integrable identities, the family of
strikewise call-price discrepancies `a ↦ |callPriceMeasure μ a - callPriceMeasure ν a|` is bounded
above by `(∫ x, |x| ∂μ) + ∫ x, |x| ∂ν`. -/
theorem bddAbove_range_abs_callPriceMeasure_sub {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    BddAbove (Set.range fun a : ℝ ↦ |callPriceMeasure μ a - callPriceMeasure ν a|) := by
  refine ⟨(∫ x, |x| ∂μ) + ∫ x, |x| ∂ν, ?_⟩
  rintro _ ⟨a, rfl⟩
  dsimp only
  have heq : callPriceMeasure μ a - callPriceMeasure ν a =
      (callPriceMeasure μ a + min a 0) - (callPriceMeasure ν a + min a 0) := by ring
  rw [heq]
  exact (abs_sub _ _).trans
    (add_le_add (abs_callPriceMeasure_add_min_le hμ a) (abs_callPriceMeasure_add_min_le hν a))

/-- For probability measures `μ` and `ν` on `ℝ` with integrable identities, every strikewise
call-price difference is bounded by `stopLossDist μ ν`. -/
theorem abs_callPriceMeasure_sub_le_stopLossDist {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (a : ℝ) :
    |callPriceMeasure μ a - callPriceMeasure ν a| ≤ stopLossDist μ ν :=
  le_ciSup (bddAbove_range_abs_callPriceMeasure_sub hμ hν) a

/-- Characterization of upper bounds on `stopLossDist μ ν` for probability measures with
integrable identities. -/
theorem stopLossDist_le_iff {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) {C : ℝ} :
    stopLossDist μ ν ≤ C ↔ ∀ a : ℝ, |callPriceMeasure μ a - callPriceMeasure ν a| ≤ C :=
  ⟨fun h a ↦ (abs_callPriceMeasure_sub_le_stopLossDist hμ hν a).trans h, fun h ↦ ciSup_le h⟩

/-- Triangle inequality for `stopLossDist` on probability measures with integrable identities. -/
theorem stopLossDist_triangle {μ ν η : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (hμ : Integrable id μ) (hν : Integrable id ν) (hη : Integrable id η) :
    stopLossDist μ η ≤ stopLossDist μ ν + stopLossDist ν η := by
  refine (stopLossDist_le_iff hμ hη).mpr fun a ↦ ?_
  calc |callPriceMeasure μ a - callPriceMeasure η a|
      ≤ |callPriceMeasure μ a - callPriceMeasure ν a| +
          |callPriceMeasure ν a - callPriceMeasure η a| := abs_sub_le _ _ _
    _ ≤ stopLossDist μ ν + stopLossDist ν η :=
        add_le_add (abs_callPriceMeasure_sub_le_stopLossDist hμ hν a)
          (abs_callPriceMeasure_sub_le_stopLossDist hν hη a)

end StopLossDistance

/-! ### 2. Wasserstein Domination and Nonnegative Equal-Mean Strike Reduction -/

section WassersteinAndHalfLine

private lemma hasFiniteMoment_one_of_integrable_id {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) : TauCeti.HasFiniteMoment 1 μ := by
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
    measurable_edist_right.aestronglyMeasurable]
  exact (memLp_congr_eNorm (by fun_prop) measurable_edist_right.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simp [eDist_eq_eNorm_sub])).mp (memLp_one_iff_integrable.mpr hμ.norm)

/-- Wasserstein domination (`d_SL ≤ W₁`): for Borel probability measures `μ` and `ν` on `ℝ` with
integrable identities, `stopLossDist μ ν ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal`. -/
theorem stopLossDist_le_toReal_wassersteinEDist_one {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    stopLossDist μ ν ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hμ1 := hasFiniteMoment_one_of_integrable_id hμ
  have hν1 := hasFiniteMoment_one_of_integrable_id hν
  have hne : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hμ1).mp hν1
  refine (stopLossDist_le_iff hμ hν).mpr fun a ↦ ?_
  have h1 : ENNReal.ofReal (callPriceMeasure μ a - callPriceMeasure ν a) ≤
      TauCeti.wassersteinEDist 1 μ ν := by
    simp only [callPriceMeasure_apply]
    exact TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (lipschitzWith_one_callPayoff_right a)
      (integrable_callPayoff_of_integrable_id hμ a)
      (integrable_callPayoff_of_integrable_id hν a)
  have h2 : ENNReal.ofReal (callPriceMeasure ν a - callPriceMeasure μ a) ≤
      TauCeti.wassersteinEDist 1 μ ν := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    simp only [callPriceMeasure_apply]
    exact TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (lipschitzWith_one_callPayoff_right a)
      (integrable_callPayoff_of_integrable_id hν a)
      (integrable_callPayoff_of_integrable_id hμ a)
  rw [ENNReal.ofReal_le_iff_le_toReal hne] at h1 h2
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

/-- For a Borel probability measure `μ` supported almost everywhere on `[0, ∞)` with integrable
identity and any nonpositive strike `a ≤ 0`, `callPriceMeasure μ a = (∫ x, x ∂μ) - a`. -/
theorem callPriceMeasure_of_nonpos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hμ1 : Integrable id μ) {a : ℝ} (ha : a ≤ 0) :
    callPriceMeasure μ a = (∫ x, x ∂μ) - a := by
  have hμ' : Integrable (fun x : ℝ ↦ x) μ := hμ1
  have hae : callPayoff a =ᵐ[μ] fun x ↦ x - a :=
    hμ_nn.mono fun x hx ↦ callPayoff_of_ge (ha.trans hx)
  rw [callPriceMeasure_apply, integral_congr_ae hae,
    integral_sub hμ' (integrable_const a), integral_const, probReal_univ, one_smul]

/-- Two Borel probability measures supported almost everywhere on `[0, ∞)` with integrable
identities and equal means have identical call-option prices at every nonpositive strike `a ≤ 0`. -/
theorem callPriceMeasure_eq_of_nonpos {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hν_nn : ∀ᵐ x ∂ν, 0 ≤ x)
    (hμ1 : Integrable id μ) (hν1 : Integrable id ν)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν) {a : ℝ} (ha : a ≤ 0) :
    callPriceMeasure μ a = callPriceMeasure ν a := by
  rw [callPriceMeasure_of_nonpos hμ_nn hμ1 ha, callPriceMeasure_of_nonpos hν_nn hν1 ha, hmean]

/-- Nonnegative equal-mean upper-bound reduction: when `μ` and `ν` are probability measures
supported a.e. on `[0, ∞)` with integrable identities and equal means, `stopLossDist μ ν ≤ C`
reduces to checking strikes `a ≥ 0`. -/
theorem stopLossDist_le_iff_nonneg {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hν_nn : ∀ᵐ x ∂ν, 0 ≤ x)
    (hμ1 : Integrable id μ) (hν1 : Integrable id ν)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν) {C : ℝ} :
    stopLossDist μ ν ≤ C ↔ ∀ a ≥ 0, |callPriceMeasure μ a - callPriceMeasure ν a| ≤ C := by
  rw [stopLossDist_le_iff hμ1 hν1]
  refine ⟨fun h a _ ↦ h a, fun h a ↦ ?_⟩
  rcases le_total 0 a with ha | ha
  · exact h a ha
  · rw [callPriceMeasure_eq_of_nonpos hμ_nn hν_nn hμ1 hν1 hmean ha, sub_self, abs_zero]
    exact (abs_nonneg _).trans (h 0 le_rfl)

/-- Nonnegative equal-mean half-line strike reduction: when `μ` and `ν` are probability measures
supported a.e. on `[0, ∞)` with integrable identities and equal means, `stopLossDist μ ν` equals
the supremum over `a : Set.Ici (0 : ℝ)`. -/
theorem stopLossDist_eq_ciSup_Ici {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hν_nn : ∀ᵐ x ∂ν, 0 ≤ x)
    (hμ1 : Integrable id μ) (hν1 : Integrable id ν)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν) :
    stopLossDist μ ν = ⨆ a : Set.Ici (0 : ℝ), |callPriceMeasure μ a - callPriceMeasure ν a| := by
  obtain ⟨M, hM⟩ := bddAbove_range_abs_callPriceMeasure_sub hμ1 hν1
  have hbdd : BddAbove (Set.range fun a : Set.Ici (0 : ℝ) ↦
      |callPriceMeasure μ a - callPriceMeasure ν a|) :=
    ⟨M, by rintro _ ⟨a, rfl⟩; exact hM ⟨a, rfl⟩⟩
  refine le_antisymm ?_ (ciSup_le fun a ↦ abs_callPriceMeasure_sub_le_stopLossDist hμ1 hν1 a)
  exact (stopLossDist_le_iff_nonneg hμ_nn hν_nn hμ1 hν1 hmean).mpr
    fun a ha ↦ le_ciSup hbdd ⟨a, ha⟩

end WassersteinAndHalfLine

/-! ### 3. Uniformly Smoothed Call Payoff and Lefèvre–Utev Smoothing Inequality -/

section SmoothedCallPayoff

/-- Uniformly smoothed call payoff `h_{a,ε}(x) = ε⁻¹ * ∫ u in 0..ε, callPayoff a (x + u)` for
`0 < ε`, defaulting to `callPayoff a x` when `ε ≤ 0`. -/
noncomputable def smoothedCallPayoff (a ε x : ℝ) : ℝ :=
  if 0 < ε then ε⁻¹ * ∫ u in (0 : ℝ)..ε, callPayoff a (x + u) else callPayoff a x

/-- Definitional unfolding of `ProbabilityTheory.smoothedCallPayoff`. -/
lemma smoothedCallPayoff_def (a ε x : ℝ) :
    smoothedCallPayoff a ε x =
      if 0 < ε then ε⁻¹ * ∫ u in (0 : ℝ)..ε, callPayoff a (x + u) else callPayoff a x := by rfl

/-- When `ε ≤ 0`, `smoothedCallPayoff a ε x` reduces to `callPayoff a x`. -/
@[simp]
lemma smoothedCallPayoff_of_nonpos (a : ℝ) {ε : ℝ} (hε : ε ≤ 0) (x : ℝ) :
    smoothedCallPayoff a ε x = callPayoff a x := by
  simp [smoothedCallPayoff_def, hε.not_gt]

/-- Evaluation formula for `smoothedCallPayoff a ε x` when `0 < ε`. -/
lemma smoothedCallPayoff_of_pos (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    smoothedCallPayoff a ε x = ε⁻¹ * ∫ u in (0 : ℝ)..ε, callPayoff a (x + u) := by
  simp [smoothedCallPayoff_def, hε]

/-- Expectation representation of `smoothedCallPayoff a ε x` against the uniform probability
measure `ENNReal.ofReal ε⁻¹ • volume.restrict (Set.Ioo 0 ε)` for `0 < ε`. -/
theorem smoothedCallPayoff_eq_integral_uniform (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    smoothedCallPayoff a ε x =
      ∫ u, callPayoff a (x + u) ∂(ENNReal.ofReal ε⁻¹ • volume.restrict (Set.Ioo 0 ε)) := by
  rw [smoothedCallPayoff_of_pos a hε x, integral_smul_measure,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hε.le,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hε.le), smul_eq_mul]

/-- For `0 < ε` and `x ≤ a - ε`, `smoothedCallPayoff a ε x = 0`. -/
theorem smoothedCallPayoff_of_le_sub (a : ℝ) {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ≤ a - ε) :
    smoothedCallPayoff a ε x = 0 := by
  rw [smoothedCallPayoff_of_pos a hε x]
  have hzero : ∫ u in (0 : ℝ)..ε, callPayoff a (x + u) = 0 := by
    rw [intervalIntegral.integral_of_le hε.le]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
    exact callPayoff_of_le (by linarith [hu.2])
  rw [hzero, mul_zero]

/-- For `0 < ε` and `a - ε ≤ x ≤ a`, `smoothedCallPayoff a ε x = (x + ε - a) ^ 2 / (2 * ε)`. -/
theorem smoothedCallPayoff_of_mem_Icc (a : ℝ) {ε : ℝ} (hε : 0 < ε) {x : ℝ}
    (hx1 : a - ε ≤ x) (hx2 : x ≤ a) :
    smoothedCallPayoff a ε x = (x + ε - a) ^ 2 / (2 * ε) := by
  rw [smoothedCallPayoff_of_pos a hε x]
  have hc : Continuous (fun u : ℝ ↦ callPayoff a (x + u)) :=
    (lipschitzWith_one_callPayoff_right a).continuous.comp (continuous_const.add continuous_id)
  have hsplit : ∫ u in (0 : ℝ)..ε, callPayoff a (x + u) =
      (∫ u in (0 : ℝ)..(a - x), callPayoff a (x + u)) +
        ∫ u in (a - x)..ε, callPayoff a (x + u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (a - x)) (hc.intervalIntegrable (a - x) ε)).symm
  have hfirst : ∫ u in (0 : ℝ)..(a - x), callPayoff a (x + u) = 0 := by
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hx2)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
    exact callPayoff_of_le (by linarith [hu.2])
  have hsecond : ∫ u in (a - x)..ε, callPayoff a (x + u) = (x + ε - a) ^ 2 / 2 := by
    have hcongr : ∫ u in (a - x)..ε, callPayoff a (x + u) =
        ∫ u in (a - x)..ε, (x + u - a) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by linarith : a - x ≤ ε)] at hu
      exact callPayoff_of_ge (by linarith [hu.1])
    rw [hcongr]
    have hderiv : ∀ u ∈ uIcc (a - x) ε,
        HasDerivAt (fun t : ℝ ↦ (x + t - a) ^ 2 / 2) (x + u - a) u := fun u _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ x + t - a) 1 u :=
        (((hasDerivAt_id' u).const_add x).sub_const a).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t : ℝ ↦ (x + t - a) * (x + t - a) / 2) (x + u - a) u :=
        ((hd1.mul hd1).div_const 2).congr_deriv (by ring)
      simpa only [sq] using hd2
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun u : ℝ ↦ x + u - a).intervalIntegrable (a - x) ε)
    rw [hint]
    ring
  rw [hsplit, hfirst, zero_add, hsecond]
  ring

/-- For `0 < ε` and `a ≤ x`, `smoothedCallPayoff a ε x = x - a + ε / 2`. -/
theorem smoothedCallPayoff_of_ge (a : ℝ) {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : a ≤ x) :
    smoothedCallPayoff a ε x = x - a + ε / 2 := by
  rw [smoothedCallPayoff_of_pos a hε x]
  have hcongr : ∫ u in (0 : ℝ)..ε, callPayoff a (x + u) = ∫ u in (0 : ℝ)..ε, (x + u - a) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hε.le] at hu
    exact callPayoff_of_ge (by linarith [hu.1])
  rw [hcongr]
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) ε,
      HasDerivAt (fun t : ℝ ↦ (x + t - a) ^ 2 / 2) (x + u - a) u := fun u _ ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ x + t - a) 1 u :=
      (((hasDerivAt_id' u).const_add x).sub_const a).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (x + t - a) * (x + t - a) / 2) (x + u - a) u :=
      ((hd1.mul hd1).div_const 2).congr_deriv (by ring)
    simpa only [sq] using hd2
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ ↦ x + u - a).intervalIntegrable 0 ε)
  rw [hint]
  have hne : ε ≠ 0 := hε.ne'
  field_simp [hne]
  ring

private lemma callPayoff_add_sub_callPayoff (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    callPayoff a (x + ε) - callPayoff a x = max 0 (min ε (x + ε - a)) := by
  rcases le_total (x + ε) a with h1 | h1
  · have hx : x ≤ a := by linarith
    rw [callPayoff_of_le h1, callPayoff_of_le hx, sub_zero, min_eq_right (by linarith),
      max_eq_left (by linarith)]
  · rcases le_total x a with h2 | h2
    · rw [callPayoff_of_ge h1, callPayoff_of_le h2, sub_zero,
        min_eq_right (by linarith), max_eq_right (by linarith)]
    · rw [callPayoff_of_ge h1, callPayoff_of_ge h2,
        min_eq_left (by linarith), max_eq_right hε.le]
      ring

/-- Exact derivative `HasDerivAt` for `smoothedCallPayoff a ε` when `0 < ε`. -/
theorem hasDerivAt_smoothedCallPayoff (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (smoothedCallPayoff a ε) (ε⁻¹ * max 0 (min ε (x + ε - a))) x := by
  let F : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, callPayoff a t
  have hcall_cont : Continuous (callPayoff a) := (lipschitzWith_one_callPayoff_right a).continuous
  have hF : ∀ y : ℝ, HasDerivAt F (callPayoff a y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hcall_cont.intervalIntegrable 0 y)
      (hcall_cont.stronglyMeasurableAtFilter _ _) hcall_cont.continuousAt
  have hcomp : HasDerivAt (fun y ↦ F (y + ε)) (callPayoff a (x + ε) * 1) x := by
    change HasDerivAt (F ∘ fun y : ℝ ↦ y + ε) (callPayoff a (x + ε) * 1) x
    exact (hF (x + ε)).comp x ((hasDerivAt_id' x).add_const ε)
  have hdiff : HasDerivAt (fun y ↦ ε⁻¹ * (F (y + ε) - F y))
      (ε⁻¹ * (callPayoff a (x + ε) - callPayoff a x)) x :=
    ((hcomp.sub (hF x)).const_mul ε⁻¹).congr_deriv (by ring)
  have heq : (fun y ↦ ε⁻¹ * (F (y + ε) - F y)) = smoothedCallPayoff a ε := by
    ext y
    rw [smoothedCallPayoff_of_pos a hε y]
    congr 1
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hcall_cont.intervalIntegrable (μ := volume) 0 y)
      (hcall_cont.intervalIntegrable (μ := volume) y (y + ε))
    have hshift : ∫ u in (0 : ℝ)..ε, callPayoff a (y + u) = ∫ t in y..(y + ε), callPayoff a t := by
      simpa only [add_zero] using
        intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := ε) (callPayoff a) y
    rw [hshift]
    dsimp only [F]
    linarith
  rw [heq, callPayoff_add_sub_callPayoff a hε x] at hdiff
  exact hdiff

/-- Explicit derivative formula `deriv (smoothedCallPayoff a ε) x = ε⁻¹ * max 0 (min ε (x + ε - a))`
for `0 < ε`. -/
theorem deriv_smoothedCallPayoff (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    deriv (smoothedCallPayoff a ε) x = ε⁻¹ * max 0 (min ε (x + ε - a)) :=
  (hasDerivAt_smoothedCallPayoff a hε x).deriv

/-- For `0 < ε`, `smoothedCallPayoff a ε` is continuously differentiable (`ContDiff ℝ 1`). -/
theorem contDiff_one_smoothedCallPayoff (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (smoothedCallPayoff a ε) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_smoothedCallPayoff a hε x).differentiableAt, ?_⟩
  have heq : deriv (smoothedCallPayoff a ε) = fun x ↦ ε⁻¹ * max 0 (min ε (x + ε - a)) :=
    funext (deriv_smoothedCallPayoff a hε)
  rw [heq]
  exact continuous_const.mul (continuous_const.max (continuous_const.min
    ((continuous_id.add continuous_const).sub continuous_const)))

/-- For `0 < ε`, the derivative of `smoothedCallPayoff a ε` satisfies `0 ≤ deriv ≤ 1` everywhere.
-/
theorem deriv_smoothedCallPayoff_mem_Icc (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ deriv (smoothedCallPayoff a ε) x ∧ deriv (smoothedCallPayoff a ε) x ≤ 1 := by
  rw [deriv_smoothedCallPayoff a hε x]
  have h1 : 0 ≤ max (0 : ℝ) (min ε (x + ε - a)) := le_max_left _ _
  have h2 : max (0 : ℝ) (min ε (x + ε - a)) ≤ ε := max_le hε.le (min_le_left _ _)
  refine ⟨mul_nonneg (inv_nonneg.mpr hε.le) h1, ?_⟩
  calc ε⁻¹ * max 0 (min ε (x + ε - a)) ≤ ε⁻¹ * ε :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hε.le)
    _ = 1 := inv_mul_cancel₀ hε.ne'

/-- For `0 < ε`, the derivative of `smoothedCallPayoff a ε` is `ε⁻¹`-Lipschitz on `ℝ`. -/
theorem abs_deriv_smoothedCallPayoff_sub_le (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    |deriv (smoothedCallPayoff a ε) x - deriv (smoothedCallPayoff a ε) y| ≤ ε⁻¹ * |x - y| := by
  rw [deriv_smoothedCallPayoff a hε x, deriv_smoothedCallPayoff a hε y, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hε)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε.le)
  have h1 : |max 0 (min ε (x + ε - a)) - max 0 (min ε (y + ε - a))| ≤
      |min ε (x + ε - a) - min ε (y + ε - a)| := by
    simpa only [max_comm _ (0 : ℝ)] using
      abs_max_sub_max_le_abs (min ε (x + ε - a)) (min ε (y + ε - a)) 0
  have h2 : |min ε (x + ε - a) - min ε (y + ε - a)| ≤ |(x + ε - a) - (y + ε - a)| := by
    rcases le_total ε (x + ε - a) with hx | hx <;>
      rcases le_total ε (y + ε - a) with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · simp only [min_eq_left hx, min_eq_right hy]
      rw [abs_of_nonneg (sub_nonneg.mpr hy)]
      exact (sub_le_sub_right hx (y + ε - a)).trans (le_abs_self _)
    · simp only [min_eq_right hx, min_eq_left hy]
      rw [abs_of_nonpos (sub_nonpos.mpr hx), neg_sub, abs_sub_comm]
      exact (sub_le_sub_right hy (x + ε - a)).trans (le_abs_self _)
    · simp [min_eq_right hx, min_eq_right hy]
  exact h1.trans (h2.trans_eq (by ring_nf))

/-- For all `a, ε : ℝ`, `smoothedCallPayoff a ε` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_one_smoothedCallPayoff (a ε : ℝ) :
    LipschitzWith 1 (smoothedCallPayoff a ε) := by
  rcases lt_or_ge 0 ε with hε | hε
  · refine lipschitzWith_of_nnNorm_deriv_le
      (contDiff_one_smoothedCallPayoff a hε).differentiable_one fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
    obtain ⟨h0, h1⟩ := deriv_smoothedCallPayoff_mem_Icc a hε x
    rwa [abs_of_nonneg h0]
  · have heq : smoothedCallPayoff a ε = callPayoff a :=
      funext (smoothedCallPayoff_of_nonpos a hε)
    rw [heq]
    exact lipschitzWith_one_callPayoff_right a

/-- Pointwise lower bound: `callPayoff a x ≤ smoothedCallPayoff a ε x` for all `a, ε, x : ℝ`. -/
theorem smoothedCallPayoff_sub_callPayoff_nonneg (a ε x : ℝ) :
    0 ≤ smoothedCallPayoff a ε x - callPayoff a x := by
  rcases lt_or_ge 0 ε with hε | hε
  · rw [smoothedCallPayoff_of_pos a hε x, sub_nonneg]
    have hc : Continuous (fun u : ℝ ↦ callPayoff a (x + u)) :=
      (lipschitzWith_one_callPayoff_right a).continuous.comp (continuous_const.add continuous_id)
    have hmono : ∫ u in (0 : ℝ)..ε, callPayoff a x ≤ ∫ u in (0 : ℝ)..ε, callPayoff a (x + u) := by
      refine intervalIntegral.integral_mono_on hε.le intervalIntegrable_const
        (hc.intervalIntegrable 0 ε) fun u hu ↦ ?_
      rw [callPayoff_apply, callPayoff_apply]
      exact max_le_max_right 0 (sub_le_sub_right (le_add_of_nonneg_right hu.1) a)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    calc callPayoff a x = ε⁻¹ * (ε * callPayoff a x) := by field_simp [hε.ne']
      _ ≤ ε⁻¹ * ∫ u in (0 : ℝ)..ε, callPayoff a (x + u) :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hε.le)
  · rw [smoothedCallPayoff_of_nonpos a hε x, sub_self]

/-- Pointwise upper bound: for `0 ≤ ε`, `smoothedCallPayoff a ε x - callPayoff a x ≤ ε / 2`. -/
theorem smoothedCallPayoff_sub_callPayoff_le (a : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    smoothedCallPayoff a ε x - callPayoff a x ≤ ε / 2 := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp
  · rw [smoothedCallPayoff_of_pos a hε_pos x]
    have hc : Continuous (fun u : ℝ ↦ callPayoff a (x + u)) :=
      (lipschitzWith_one_callPayoff_right a).continuous.comp (continuous_const.add continuous_id)
    have hupper : ∫ u in (0 : ℝ)..ε, callPayoff a (x + u) ≤
        ∫ u in (0 : ℝ)..ε, (callPayoff a x + u) := by
      refine intervalIntegral.integral_mono_on hε_pos.le (hc.intervalIntegrable 0 ε)
        ((continuous_const.add continuous_id).intervalIntegrable 0 ε) fun u hu ↦ ?_
      have hlip := (lipschitzWith_one_callPayoff_right a).dist_le_mul (x + u) x
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_cancel_left,
        abs_of_nonneg hu.1] at hlip
      linarith [(abs_le.mp hlip).2]
    have hconst_add : ∫ u in (0 : ℝ)..ε, (callPayoff a x + u) =
        ε * callPayoff a x + ε ^ 2 / 2 := by
      have hi1 : IntervalIntegrable (fun _ : ℝ ↦ callPayoff a x) volume 0 ε :=
        intervalIntegrable_const
      have hi2 : IntervalIntegrable (fun u : ℝ ↦ u) volume 0 ε :=
        (continuous_id : Continuous fun u : ℝ ↦ u).intervalIntegrable 0 ε
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const,
        integral_id, sub_zero, smul_eq_mul, zero_pow two_ne_zero, sub_zero]
    rw [hconst_add] at hupper
    have hmul : ε⁻¹ * ∫ u in (0 : ℝ)..ε, callPayoff a (x + u) ≤
        ε⁻¹ * (ε * callPayoff a x + ε ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hupper (inv_nonneg.mpr hε_pos.le)
    have hsimp : ε⁻¹ * (ε * callPayoff a x + ε ^ 2 / 2) = callPayoff a x + ε / 2 := by
      field_simp [hε_pos.ne']
    linarith

/-- Under any finite Borel measure `μ` on `ℝ` with integrable identity, `smoothedCallPayoff a ε`
is `μ`-integrable for all `a, ε : ℝ`. -/
theorem integrable_smoothedCallPayoff_of_integrable_id {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) (a ε : ℝ) : Integrable (smoothedCallPayoff a ε) μ :=
  integrable_of_lipschitzWith_of_integrable_id hμ (lipschitzWith_one_smoothedCallPayoff a ε)

/-- For any Borel probability measure `μ` on `ℝ` with integrable identity and `0 ≤ ε`,
`|(∫ x, smoothedCallPayoff a ε x ∂μ) - callPriceMeasure μ a| ≤ ε / 2`. -/
theorem abs_integral_smoothedCallPayoff_sub_callPriceMeasure_le {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) (a : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    |(∫ x, smoothedCallPayoff a ε x ∂μ) - callPriceMeasure μ a| ≤ ε / 2 := by
  have hint_s := integrable_smoothedCallPayoff_of_integrable_id hμ a ε
  have hint_c := integrable_callPayoff_of_integrable_id hμ a
  rw [callPriceMeasure_apply, ← integral_sub hint_s hint_c]
  have h1 : 0 ≤ ∫ x, (smoothedCallPayoff a ε x - callPayoff a x) ∂μ :=
    integral_nonneg (smoothedCallPayoff_sub_callPayoff_nonneg a ε)
  have h2 : ∫ x, (smoothedCallPayoff a ε x - callPayoff a x) ∂μ ≤ ε / 2 := by
    calc ∫ x, (smoothedCallPayoff a ε x - callPayoff a x) ∂μ
        ≤ ∫ _, (ε / 2 : ℝ) ∂μ :=
          integral_mono (hint_s.sub hint_c) (integrable_const _)
            (smoothedCallPayoff_sub_callPayoff_le a hε)
      _ = ε / 2 := by rw [integral_const, probReal_univ, one_smul]
  rwa [abs_of_nonneg h1]

/-- For Borel probability measures `μ` and `ν` on `ℝ` with integrable identities, the family
`a ↦ |(∫ x, smoothedCallPayoff a ε x ∂μ) - ∫ x, smoothedCallPayoff a ε x ∂ν|` is bounded above
on `ℝ`. -/
theorem bddAbove_range_abs_integral_smoothedCallPayoff_sub {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (ε : ℝ) :
    BddAbove (Set.range fun a : ℝ ↦
      |(∫ x, smoothedCallPayoff a ε x ∂μ) - ∫ x, smoothedCallPayoff a ε x ∂ν|) := by
  rcases le_or_gt ε 0 with hε | hε
  · refine ⟨stopLossDist μ ν, ?_⟩
    rintro _ ⟨a, rfl⟩
    simp only [smoothedCallPayoff_of_nonpos _ hε, ← callPriceMeasure_apply]
    exact abs_callPriceMeasure_sub_le_stopLossDist hμ hν a
  · refine ⟨stopLossDist μ ν + ε, ?_⟩
    rintro _ ⟨a, rfl⟩
    have hμ_err := abs_integral_smoothedCallPayoff_sub_callPriceMeasure_le hμ a hε.le
    have hν_err := abs_integral_smoothedCallPayoff_sub_callPriceMeasure_le hν a hε.le
    have hcall := abs_callPriceMeasure_sub_le_stopLossDist hμ hν a
    calc |(∫ x, smoothedCallPayoff a ε x ∂μ) - ∫ x, smoothedCallPayoff a ε x ∂ν|
        ≤ |(∫ x, smoothedCallPayoff a ε x ∂μ) - callPriceMeasure μ a| +
            |callPriceMeasure μ a - ∫ x, smoothedCallPayoff a ε x ∂ν| := abs_sub_le _ _ _
      _ ≤ |(∫ x, smoothedCallPayoff a ε x ∂μ) - callPriceMeasure μ a| +
            (|callPriceMeasure μ a - callPriceMeasure ν a| +
              |callPriceMeasure ν a - ∫ x, smoothedCallPayoff a ε x ∂ν|) :=
          add_le_add le_rfl (abs_sub_le _ _ _)
      _ ≤ stopLossDist μ ν + ε := by
          rw [abs_sub_comm (callPriceMeasure ν a)]
          linarith

/-- Half-line boundedness of
`a ↦ |(∫ x, smoothedCallPayoff a ε x ∂μ) - ∫ x, smoothedCallPayoff a ε x ∂ν|`
on `Set.Ici (0 : ℝ)`. -/
theorem bddAbove_range_abs_integral_smoothedCallPayoff_sub_Ici {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (ε : ℝ) :
    BddAbove (Set.range fun a : Set.Ici (0 : ℝ) ↦
      |(∫ x, smoothedCallPayoff a ε x ∂μ) - ∫ x, smoothedCallPayoff a ε x ∂ν|) := by
  obtain ⟨M, hM⟩ := bddAbove_range_abs_integral_smoothedCallPayoff_sub hμ hν ε
  exact ⟨M, by rintro _ ⟨a, rfl⟩; exact hM ⟨a, rfl⟩⟩

private lemma abs_callPriceMeasure_sub_le_add_smoothed {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    |callPriceMeasure μ a - callPriceMeasure ν a| ≤
      ε + |(∫ x, smoothedCallPayoff a ε x ∂μ) - ∫ x, smoothedCallPayoff a ε x ∂ν| := by
  have hμ_err := abs_integral_smoothedCallPayoff_sub_callPriceMeasure_le hμ a hε.le
  have hν_err := abs_integral_smoothedCallPayoff_sub_callPriceMeasure_le hν a hε.le
  calc |callPriceMeasure μ a - callPriceMeasure ν a|
      ≤ |callPriceMeasure μ a - ∫ x, smoothedCallPayoff a ε x ∂μ| +
          |(∫ x, smoothedCallPayoff a ε x ∂μ) - callPriceMeasure ν a| := abs_sub_le _ _ _
    _ ≤ |callPriceMeasure μ a - ∫ x, smoothedCallPayoff a ε x ∂μ| +
          (|(∫ x, smoothedCallPayoff a ε x ∂μ) - ∫ x, smoothedCallPayoff a ε x ∂ν| +
            |(∫ x, smoothedCallPayoff a ε x ∂ν) - callPriceMeasure ν a|) :=
        add_le_add le_rfl (abs_sub_le _ _ _)
    _ ≤ ε + |(∫ x, smoothedCallPayoff a ε x ∂μ) - ∫ x, smoothedCallPayoff a ε x ∂ν| := by
        rw [abs_sub_comm (callPriceMeasure μ a)]
        linarith

/-- **Global Lefèvre–Utev smoothing inequality**: for Borel probability measures `μ` and `ν` on
`ℝ` with integrable identities and any `ε > 0`, `stopLossDist μ ν` is at most
`ε + ⨆ a : ℝ, |(∫ x, smoothedCallPayoff a ε x ∂μ) - ∫ x, smoothedCallPayoff a ε x ∂ν|`. -/
theorem stopLossDist_le_add_iSup_smoothedCallPayoff {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) {ε : ℝ} (hε : 0 < ε) :
    stopLossDist μ ν ≤ ε +
      ⨆ a : ℝ, |(∫ x, smoothedCallPayoff a ε x ∂μ) - ∫ x, smoothedCallPayoff a ε x ∂ν| := by
  have hbdd := bddAbove_range_abs_integral_smoothedCallPayoff_sub hμ hν ε
  refine (stopLossDist_le_iff hμ hν).mpr fun a ↦ ?_
  exact (abs_callPriceMeasure_sub_le_add_smoothed hμ hν a hε).trans
    (add_le_add le_rfl (le_ciSup hbdd a))

/-- **Half-line Lefèvre–Utev smoothing inequality (Daly 2020, Lemma 3.2)**: for Borel probability
measures `μ` and `ν` supported a.e. on `[0, ∞)` with integrable identities, equal means, and
`ε > 0`, `stopLossDist μ ν` is at most
`ε + ⨆ a : Set.Ici (0 : ℝ), |(∫ x, smoothedCallPayoff a ε x ∂μ) -`
`∫ x, smoothedCallPayoff a ε x ∂ν|`. -/
theorem stopLossDist_le_add_iSup_Ici_smoothedCallPayoff {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hν_nn : ∀ᵐ x ∂ν, 0 ≤ x)
    (hμ1 : Integrable id μ) (hν1 : Integrable id ν)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν) {ε : ℝ} (hε : 0 < ε) :
    stopLossDist μ ν ≤ ε + ⨆ a : Set.Ici (0 : ℝ),
      |(∫ x, smoothedCallPayoff a ε x ∂μ) - ∫ x, smoothedCallPayoff a ε x ∂ν| := by
  have hbdd := bddAbove_range_abs_integral_smoothedCallPayoff_sub_Ici hμ1 hν1 ε
  refine (stopLossDist_le_iff_nonneg hμ_nn hν_nn hμ1 hν1 hmean).mpr fun a ha ↦ ?_
  exact (abs_callPriceMeasure_sub_le_add_smoothed hμ1 hν1 a hε).trans
    (add_le_add le_rfl (le_ciSup hbdd ⟨a, ha⟩))

/-- Square-root optimization for Lefèvre–Utev smoothing bounds: if `0 ≤ A` and
`stopLossDist μ ν ≤ ε + A / ε` for every `ε > 0`, then `stopLossDist μ ν ≤ 2 * Real.sqrt A`. -/
theorem stopLossDist_le_two_mul_sqrt_of_forall_pos {μ ν : Measure ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ ε > 0, stopLossDist μ ν ≤ ε + A / ε) :
    stopLossDist μ ν ≤ 2 * Real.sqrt A := by
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · rw [Real.sqrt_zero, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    simpa only [zero_div, add_zero, zero_add] using h ε hε
  · have hs : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
    have hopt := h (Real.sqrt A) hs
    have hdiv : A / Real.sqrt A = Real.sqrt A := by
      rw [div_eq_iff hs.ne', Real.mul_self_sqrt hA_pos.le]
    linarith

end SmoothedCallPayoff

/-! ### 4. Concrete Benchmark Witnesses -/

section Benchmarks

/-- Exact stop-loss distance between two unit-separated Dirac laws:
`stopLossDist (Measure.dirac 0) (Measure.dirac 1) = 1`. -/
theorem stopLossDist_dirac_zero_dirac_one :
    stopLossDist (Measure.dirac 0) (Measure.dirac 1) = 1 := by
  have h0 : Integrable id (Measure.dirac (0 : ℝ)) := integrable_dirac (by simp)
  have h1 : Integrable id (Measure.dirac (1 : ℝ)) := integrable_dirac (by simp)
  have hval : ∀ x₀ a : ℝ, callPriceMeasure (Measure.dirac x₀) a = max (x₀ - a) 0 := fun x₀ a ↦ by
    rw [callPriceMeasure_apply, integral_dirac, callPayoff_apply]
  refine le_antisymm ((stopLossDist_le_iff h0 h1).mpr fun a ↦ ?_) ?_
  · rw [hval 0 a, hval 1 a]
    rcases le_total a 0 with ha | ha
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      have heq : (0 - a) - (1 - a) = (-1 : ℝ) := by ring
      rw [heq]
      norm_num
    · rcases le_total a 1 with ha1 | ha1
      · rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_sub, abs_neg,
          abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        norm_num
  · have hle := abs_callPriceMeasure_sub_le_stopLossDist h0 h1 0
    rw [hval 0 0, hval 1 0] at hle
    norm_num at hle
    exact hle

/-- Exact stop-loss distance between `Measure.dirac 1` and the symmetric two-point balayage law
`barycentricBalayageMeasure 0 1 2` on `{0, 2}`: `stopLossDist = 1 / 2`. -/
theorem stopLossDist_dirac_one_barycentricBalayageMeasure :
    stopLossDist (Measure.dirac 1) (barycentricBalayageMeasure 0 1 2) = 1 / 2 := by
  let μ : Measure ℝ := Measure.dirac 1
  let ν : Measure ℝ := barycentricBalayageMeasure 0 1 2
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)
  have hμ1 : Integrable id μ := integrable_dirac (by simp)
  have hν1 : Integrable id ν := integrable_barycentricBalayageMeasure 0 1 2 id
  have hcμ : ∀ a : ℝ, callPriceMeasure μ a = max (1 - a) 0 := fun a ↦ by
    rw [callPriceMeasure_apply, integral_dirac, callPayoff_apply]
  have hcν : ∀ a : ℝ, callPriceMeasure ν a =
      (1 / 2 : ℝ) * max (-a) 0 + (1 / 2 : ℝ) * max (2 - a) 0 := fun a ↦ by
    rw [callPriceMeasure_apply, integral_barycentricBalayageMeasure
      (by norm_num) (by norm_num) (by norm_num) (callPayoff a)]
    simp only [baryWeightLeft_apply, baryWeightRight_apply, callPayoff_apply]
    norm_num
  refine le_antisymm ((stopLossDist_le_iff hμ1 hν1).mpr fun a ↦ ?_) ?_
  · rw [hcμ a, hcν a]
    rcases le_total a 0 with ha0 | ha0
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      have heq : (1 - a) - ((1 / 2 : ℝ) * (-a) + (1 / 2 : ℝ) * (2 - a)) = 0 := by ring
      rw [heq, abs_zero]
      norm_num
    · rcases le_total a 1 with ha1 | ha1
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
        have heq : (1 - a) - ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (2 - a)) = -(a / 2) := by ring
        rw [heq, abs_neg, abs_of_nonneg (by linarith)]
        linarith
      · rcases le_total a 2 with ha2 | ha2
        · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
          have heq : 0 - ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (2 - a)) = -((2 - a) / 2) := by ring
          rw [heq, abs_neg, abs_of_nonneg (by linarith)]
          linarith
        · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
          norm_num
  · have hle := abs_callPriceMeasure_sub_le_stopLossDist hμ1 hν1 1
    rw [hcμ 1, hcν 1] at hle
    norm_num at hle
    exact hle

/-- Strict separation `d_SL < W₁` witness: for `μ = Measure.dirac 1` and
`ν = barycentricBalayageMeasure 0 1 2`, `stopLossDist μ ν = 1 / 2 < 1 = W₁(μ, ν)`. -/
theorem stopLossDist_dirac_one_barycentricBalayageMeasure_lt_wassersteinEDist :
    stopLossDist (Measure.dirac 1) (barycentricBalayageMeasure 0 1 2) <
      (TauCeti.wassersteinEDist 1 (Measure.dirac 1) (barycentricBalayageMeasure 0 1 2)).toReal := by
  let ν : Measure ℝ := barycentricBalayageMeasure 0 1 2
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)
  have hμ1 : Integrable id (Measure.dirac (1 : ℝ)) := integrable_dirac (by simp)
  have hν1 : Integrable id ν := integrable_barycentricBalayageMeasure 0 1 2 id
  have hμ_mom := hasFiniteMoment_one_of_integrable_id hμ1
  have hν_mom := hasFiniteMoment_one_of_integrable_id hν1
  have hne : TauCeti.wassersteinEDist 1 (Measure.dirac 1) ν ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hμ_mom).mp hν_mom
  have hlip : LipschitzWith 1 (fun y : ℝ ↦ |y - 1|) := lipschitzWith_one_abs_sub_right 1
  have hW_lb : (1 : ℝ≥0∞) ≤ TauCeti.wassersteinEDist 1 (Measure.dirac 1) ν := by
    have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (μ := ν) (ν := Measure.dirac 1) hlip (integrable_abs_sub_of_integrable_id hν1 1)
      (integrable_abs_sub_of_integrable_id hμ1 1)
    rw [TauCeti.wassersteinEDist_comm measurable_edist] at hkr
    have hint_ν : ∫ y, |y - 1| ∂ν = 1 := by
      rw [integral_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)]
      simp only [baryWeightLeft_apply, baryWeightRight_apply]
      norm_num
    have hint_μ : ∫ y, |y - 1| ∂(Measure.dirac (1 : ℝ)) = 0 := by
      rw [integral_dirac]; norm_num
    rw [hint_ν, hint_μ, sub_zero, ENNReal.ofReal_one] at hkr
    exact hkr
  have hW_real : 1 ≤ (TauCeti.wassersteinEDist 1 (Measure.dirac 1) ν).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hne, ENNReal.ofReal_one]
    exact hW_lb
  rw [stopLossDist_dirac_one_barycentricBalayageMeasure]
  linarith

/-- Existential strict-inequality witness showing `stopLossDist` can be strictly smaller than `W₁`
on nonnegative equal-mean Borel probability measures on `ℝ`. -/
theorem exists_stopLossDist_lt_toReal_wassersteinEDist_one :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂μ, 0 ≤ x) ∧ (∀ᵐ x ∂ν, 0 ≤ x) ∧
      Integrable id μ ∧ Integrable id ν ∧ (∫ x, x ∂μ = ∫ x, x ∂ν) ∧
      stopLossDist μ ν < (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hμ_nn : ∀ᵐ x ∂(Measure.dirac (1 : ℝ)), 0 ≤ x := by
    rw [ae_iff, show {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 by ext x; simp,
      Measure.dirac_apply' _ measurableSet_Iio]
    simp
  have hν_nn : ∀ᵐ x ∂(barycentricBalayageMeasure 0 1 2), 0 ≤ x := by
    rw [ae_iff, show {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 by ext x; simp,
      barycentricBalayageMeasure_apply _ _ _ measurableSet_Iio]
    simp
  have hmean : ∫ x, x ∂(Measure.dirac (1 : ℝ)) =
      ∫ x, x ∂(barycentricBalayageMeasure 0 1 2) := by
    rw [integral_dirac,
      integral_id_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)]
  exact ⟨Measure.dirac 1, barycentricBalayageMeasure 0 1 2, inferInstance,
    isProbabilityMeasure_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num),
    hμ_nn, hν_nn, integrable_dirac (by simp), integrable_barycentricBalayageMeasure 0 1 2 id,
    hmean, stopLossDist_dirac_one_barycentricBalayageMeasure_lt_wassersteinEDist⟩

end Benchmarks

end ProbabilityTheory

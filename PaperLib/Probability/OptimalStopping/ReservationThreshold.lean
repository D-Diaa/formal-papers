module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Process.Stopping

import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration

/-!
# Stationary Threshold Optimal Stopping and Reservation Indices

This module develops stationary threshold optimal stopping theory for independent and identically
distributed real-valued rewards with an arbitrary positive service-time scale `c > 0`.

Given a probability measure `μ`, an a.e. strongly measurable reward `X : Ω → ℝ` with integrable
positive part `max (X ω) 0`, and `c > 0`, the reservation potential `r ↦ c * E[(X - r)₊] - r` is
continuous and strictly antitone with a unique zero `ProbabilityTheory.reservationThreshold μ X c
≥ 0`. This threshold uniquely maximizes the stationary renewal reward-rate ratio
`(∫_{X ≥ r} X dμ) / (1 + c * μ.real {X ≥ r})`, attaining `reservationThreshold μ X c / c`.

For i.i.d. observations `X : ℕ → Ω → ℝ` adapted to `ProbabilityTheory.seqNaturalFiltration X hX`,
the threshold hitting time `ProbabilityTheory.thresholdStoppingTime X r` is geometric with mean
`(μ {X₀ ≥ r})⁻¹` and integrable stopped reward with mean `(∫_{X₀ ≥ r} X₀ dμ) / μ.real {X₀ ≥ r}`.
A Wald-style positive-excess bound and the extended expectation `ProbabilityTheory.erealExpectation`
show that no finite-mean stopping time beats `reservationThreshold μ X₀ c / c`, which is attained
at `reservationThreshold μ X₀ c` whenever `0 < μ.real {0 ≤ X₀}`.

## Main declarations

* `ProbabilityTheory.posExcess`, `ProbabilityTheory.expectedPosExcess`: pointwise and expected
  positive excess above a threshold `r` (`posExcess_def`, `posExcess_apply`, `posExcess_nonneg`,
  `posExcess_eq_indicator`, `posExcess_le_add`, `abs_posExcess_sub_le`, `posExcess_anti`,
  `expectedPosExcess_def`, `integrable_posExcess`, `integrable_indicator_ge`,
  `expectedPosExcess_nonneg`, `expectedPosExcess_anti`, `abs_expectedPosExcess_sub_le`,
  `continuous_expectedPosExcess`, `expectedPosExcess_eq_integral_sub`).
* `ProbabilityTheory.reservationPotential`,
  `ProbabilityTheory.existsUnique_reservationPotential_eq_zero`,
  `ProbabilityTheory.reservationThreshold`: reservation potential and unique root
  (`reservationPotential_def`, `abs_reservationPotential_sub_le`,
  `continuous_reservationPotential`, `strictAnti_reservationPotential`,
  `reservationThreshold_spec`, `mul_expectedPosExcess_reservationThreshold`,
  `reservationThreshold_eq_iff`, `reservationThreshold_nonneg`,
  `mul_expectedPosExcess_le_of_ge_reservationThreshold`, `reservationThreshold_pos_iff`,
  `reservationThreshold_eq_zero_of_expectedPosExcess_zero_eq_zero`,
  `measureReal_ge_reservationThreshold_pos`).
* `ProbabilityTheory.rewardRateRatio`: stationary renewal reward-rate ratio (`rewardRateRatio_def`,
  `rewardRateRatio_le_div`, `rewardRateRatio_reservationThreshold`, `rewardRateRatio_eq_div_iff`,
  `isGreatest_rewardRateRatio`, `sSup_rewardRateRatio`).
* `ProbabilityTheory.seqNaturalFiltration`, `ProbabilityTheory.thresholdStoppingTime`,
  `ProbabilityTheory.stoppedReward`, `ProbabilityTheory.lintegral_enat_eq_tsum_measure_ge`:
  discrete-time filtration, threshold hitting time, stopped reward, and tail-sum identity.
* `ProbabilityTheory.measure_lt_thresholdStoppingTime`,
  `ProbabilityTheory.measure_thresholdStoppingTime_eq_succ`,
  `ProbabilityTheory.ae_thresholdStoppingTime_lt_top`,
  `ProbabilityTheory.lintegral_thresholdStoppingTime`,
  `ProbabilityTheory.lintegral_thresholdStoppingTime_lt_top`,
  `ProbabilityTheory.toReal_lintegral_thresholdStoppingTime`,
  `ProbabilityTheory.integrable_stoppedReward_thresholdStoppingTime`,
  `ProbabilityTheory.integral_stoppedReward_thresholdStoppingTime`: geometric distribution and
  stopped reward expectation of threshold stopping times.
* `ProbabilityTheory.lintegral_posExcess_stoppedReward_le`,
  `ProbabilityTheory.erealExpectation`, `ProbabilityTheory.renewalRewardRateEReal`,
  `ProbabilityTheory.renewalRewardRateEReal_le_reservationThreshold_div`,
  `ProbabilityTheory.renewalRewardRateEReal_thresholdStoppingTime`,
  `ProbabilityTheory.renewalRewardRateEReal_thresholdStoppingTime_reservationThreshold`: Wald-style
  excess bound and global optimality over all finite-mean stopping times.
* `ProbabilityTheory.exists_reservationThreshold_pos_bernoulli`,
  `ProbabilityTheory.exists_measureReal_ge_reservationThreshold_eq_zero`: nontrivial witnesses on
  `Bool`.
-/

public section

open Filter Set MeasureTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Positive excess and expected positive excess -/

section PosExcess

variable {Ω : Type*}

/-- Pointwise positive excess `(X ω - r)₊ = max (X ω - r) 0` of `X` above threshold `r`. -/
@[expose]
def posExcess (X : Ω → ℝ) (r : ℝ) (ω : Ω) : ℝ := max (X ω - r) 0

theorem posExcess_def (X : Ω → ℝ) (r : ℝ) : posExcess X r = fun ω ↦ max (X ω - r) 0 := rfl

@[simp, grind =]
theorem posExcess_apply (X : Ω → ℝ) (r : ℝ) (ω : Ω) : posExcess X r ω = max (X ω - r) 0 := rfl

theorem posExcess_nonneg (X : Ω → ℝ) (r : ℝ) (ω : Ω) : 0 ≤ posExcess X r ω := le_max_right _ _

theorem posExcess_eq_indicator (X : Ω → ℝ) (r : ℝ) (ω : Ω) :
    posExcess X r ω = {ω' | r ≤ X ω'}.indicator (fun ω' ↦ X ω' - r) ω := by
  rw [Set.indicator_apply]
  by_cases h : r ≤ X ω
  · simp [posExcess_apply, h, sub_nonneg.mpr h]
  · simp [posExcess_apply, h, sub_nonpos.mpr (le_of_not_ge h)]

theorem posExcess_le_add (X : Ω → ℝ) (r : ℝ) (ω : Ω) :
    posExcess X r ω ≤ max (X ω) 0 + max (-r) 0 :=
  max_le (by linarith [le_max_left (X ω) 0, le_max_left (-r) 0])
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem abs_posExcess_sub_le (X : Ω → ℝ) (r s : ℝ) (ω : Ω) :
    |posExcess X r ω - posExcess X s ω| ≤ |r - s| := by
  rw [posExcess_apply, posExcess_apply, abs_sub_le_iff]
  have h1 : max (X ω - r) 0 ≤ max (X ω - s) 0 + |r - s| :=
    max_le (by linarith [le_max_left (X ω - s) 0, neg_le_abs (r - s)])
      (add_nonneg (le_max_right _ _) (abs_nonneg _))
  have h2 : max (X ω - s) 0 ≤ max (X ω - r) 0 + |r - s| :=
    max_le (by linarith [le_max_left (X ω - r) 0, le_abs_self (r - s)])
      (add_nonneg (le_max_right _ _) (abs_nonneg _))
  exact ⟨by linarith, by linarith⟩

theorem posExcess_anti (X : Ω → ℝ) (ω : Ω) : Antitone (fun r ↦ posExcess X r ω) :=
  fun _ _ hrs ↦ max_le_max_right 0 (sub_le_sub_left hrs (X ω))

end PosExcess

section ExpectedPosExcess

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma ae_eq_set_ge {μ : Measure Ω} {X Y : Ω → ℝ} (h : X =ᵐ[μ] Y) (r : ℝ) :
    ({ω | r ≤ X ω} : Set Ω) =ᵐ[μ] {ω | r ≤ Y ω} :=
  Filter.eventuallyEqSet_iff.mpr (h.mono fun _ hω ↦ by simp [hω])

private lemma setIntegral_ge_eq_mk {μ : Measure Ω} {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (r : ℝ) :
    ∫ ω in {ω | r ≤ X ω}, X ω ∂μ = ∫ ω in {ω | r ≤ hX.mk X ω}, hX.mk X ω ∂μ := by
  rw [Measure.restrict_congr_set (ae_eq_set_ge hX.ae_eq_mk r)]
  exact setIntegral_congr_ae (measurableSet_le measurable_const hX.stronglyMeasurable_mk.measurable)
    (hX.ae_eq_mk.mono fun _ hω _ ↦ hω)

/-- Expected positive excess `∫ ω, max (X ω - r) 0 ∂μ` of `X` above threshold `r`. -/
@[expose]
noncomputable def expectedPosExcess (μ : Measure Ω) (X : Ω → ℝ) (r : ℝ) : ℝ :=
  ∫ ω, posExcess X r ω ∂μ

theorem expectedPosExcess_def (μ : Measure Ω) (X : Ω → ℝ) (r : ℝ) :
    expectedPosExcess μ X r = ∫ ω, posExcess X r ω ∂μ := rfl

theorem expectedPosExcess_nonneg (μ : Measure Ω) (X : Ω → ℝ) (r : ℝ) :
    0 ≤ expectedPosExcess μ X r := integral_nonneg (posExcess_nonneg X r)

/-- Under a finite measure, if `X` is a.e. strongly measurable with integrable positive part,
then `posExcess X r` is integrable for every threshold `r : ℝ`. -/
theorem integrable_posExcess {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) (r : ℝ) :
    Integrable (posExcess X r) μ := by
  refine (hXpos.add (integrable_const (max (-r) 0))).mono'
    ((hX.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (posExcess_nonneg X r ω)]
  exact posExcess_le_add X r ω

/-- Under a finite measure, if `X` is a.e. strongly measurable with integrable positive part,
then the truncated random variable `1_{X ≥ r} · X` is integrable for every `r : ℝ`. -/
theorem integrable_indicator_ge {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) (r : ℝ) :
    Integrable ({ω | r ≤ X ω}.indicator X) μ := by
  have hs' : MeasurableSet {ω | r ≤ hX.mk X ω} :=
    measurableSet_le measurable_const hX.stronglyMeasurable_mk.measurable
  have h_ae : ({ω | r ≤ X ω}.indicator X) =ᵐ[μ] ({ω | r ≤ hX.mk X ω}.indicator (hX.mk X)) :=
    hX.ae_eq_mk.mono fun _ hω ↦ by simp only [Set.indicator_apply, Set.mem_ofPred_eq, hω]
  have hmeas : AEStronglyMeasurable ({ω | r ≤ X ω}.indicator X) μ :=
    (hX.stronglyMeasurable_mk.indicator hs').aestronglyMeasurable.congr h_ae.symm
  refine (hXpos.add (integrable_const (max (-r) 0))).mono' hmeas ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, Set.indicator_apply]
  by_cases h : r ≤ X ω
  · simp only [Set.mem_ofPred_eq, h, ↓reduceIte, abs_le, Pi.add_apply]
    exact ⟨by linarith [le_max_right (X ω) 0, le_max_left (-r) 0],
      by linarith [le_max_left (X ω) 0, le_max_right (-r) 0]⟩
  · simp only [Set.mem_ofPred_eq, h, ↓reduceIte, abs_zero]
    exact add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem expectedPosExcess_anti {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) :
    Antitone (expectedPosExcess μ X) := fun _ _ hrs ↦
  integral_mono (integrable_posExcess hX hXpos _) (integrable_posExcess hX hXpos _)
    (fun ω ↦ posExcess_anti X ω hrs)

theorem abs_expectedPosExcess_sub_le {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) (r s : ℝ) :
    |expectedPosExcess μ X r - expectedPosExcess μ X s| ≤ |r - s| := by
  rw [expectedPosExcess_def, expectedPosExcess_def,
    ← integral_sub (integrable_posExcess hX hXpos r) (integrable_posExcess hX hXpos s)]
  calc
    |∫ ω, (posExcess X r ω - posExcess X s ω) ∂μ|
      ≤ ∫ ω, |posExcess X r ω - posExcess X s ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ω, |r - s| ∂μ :=
        integral_mono ((integrable_posExcess hX hXpos r).sub (integrable_posExcess hX hXpos s)).abs
          (integrable_const _) (fun ω ↦ abs_posExcess_sub_le X r s ω)
    _ = |r - s| := by simp

theorem continuous_expectedPosExcess {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) :
    Continuous (expectedPosExcess μ X) :=
  LipschitzWith.continuous (K := 1) <| lipschitzWith_iff_dist_le_mul.mpr fun r s ↦ by
    simpa [Real.dist_eq] using abs_expectedPosExcess_sub_le hX hXpos r s

/-- Decomposition of expected positive excess into the truncated expectation of `X` on `{X ≥ r}`
minus `r` times the tail probability `μ.real {X ≥ r}`. -/
theorem expectedPosExcess_eq_integral_sub {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) (r : ℝ) :
    expectedPosExcess μ X r = (∫ ω in {ω | r ≤ X ω}, X ω ∂μ) - r * μ.real {ω | r ≤ X ω} := by
  have hs' : MeasurableSet {ω | r ≤ hX.mk X ω} :=
    measurableSet_le measurable_const hX.stronglyMeasurable_mk.measurable
  have hX'_int : IntegrableOn (hX.mk X) {ω | r ≤ hX.mk X ω} μ :=
    (integrable_indicator_iff hs').mp (integrable_indicator_ge
      hX.stronglyMeasurable_mk.aestronglyMeasurable
      (hXpos.congr (hX.ae_eq_mk.mono fun _ hω ↦ by simp [hω])) r)
  have h1 : expectedPosExcess μ X r = ∫ ω in {ω | r ≤ hX.mk X ω}, (hX.mk X ω - r) ∂μ := by
    rw [expectedPosExcess_def, ← integral_indicator hs']
    exact integral_congr_ae (hX.ae_eq_mk.mono fun _ hω ↦ by
      rw [posExcess_eq_indicator]; simp only [Set.indicator_apply, Set.mem_ofPred_eq, hω])
  have h3 : μ.real {ω | r ≤ hX.mk X ω} = μ.real {ω | r ≤ X ω} := by
    simp only [Measure.real, measure_congr (ae_eq_set_ge hX.ae_eq_mk r).symm]
  rw [h1, integral_sub hX'_int (integrableOn_const (measure_ne_top μ _)),
    setIntegral_const, smul_eq_mul, mul_comm, ← setIntegral_ge_eq_mk hX r, h3]

end ExpectedPosExcess

/-! ### Reservation potential, unique reservation threshold, and reward-rate ratio -/

section ReservationThreshold

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The reservation potential `r ↦ c * E[(X - r)₊] - r` for reward `X` and scale `c`. -/
@[expose]
noncomputable def reservationPotential (μ : Measure Ω) (X : Ω → ℝ) (c r : ℝ) : ℝ :=
  c * expectedPosExcess μ X r - r

theorem reservationPotential_def (μ : Measure Ω) (X : Ω → ℝ) (c r : ℝ) :
    reservationPotential μ X c r = c * expectedPosExcess μ X r - r := rfl

theorem strictAnti_reservationPotential {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ)
    {c : ℝ} (hc : 0 ≤ c) :
    StrictAnti (reservationPotential μ X c) := fun _ _ hrs ↦ by
  simp only [reservationPotential_def]
  linarith [mul_le_mul_of_nonneg_left (expectedPosExcess_anti hX hXpos hrs.le) hc]

/-- The unique reservation threshold solving `c * E[(X - r)₊] = r`. -/
noncomputable def reservationThreshold (μ : Measure Ω) (X : Ω → ℝ) (c : ℝ) : ℝ :=
  Classical.epsilon fun r : ℝ ↦ reservationPotential μ X c r = 0

/-- Stationary renewal reward-rate ratio `(∫_{X ≥ r} X dμ) / (1 + c * μ.real {X ≥ r})`. -/
@[expose]
noncomputable def rewardRateRatio (μ : Measure Ω) (X : Ω → ℝ) (c r : ℝ) : ℝ :=
  (∫ ω in {ω | r ≤ X ω}, X ω ∂μ) / (1 + c * μ.real {ω | r ≤ X ω})

theorem rewardRateRatio_def (μ : Measure Ω) (X : Ω → ℝ) (c r : ℝ) :
    rewardRateRatio μ X c r =
      (∫ ω in {ω | r ≤ X ω}, X ω ∂μ) / (1 + c * μ.real {ω | r ≤ X ω}) := rfl

private lemma one_add_mul_measureReal_pos {μ : Measure Ω} (s : Set Ω) {c : ℝ} (hc : 0 < c) :
    0 < 1 + c * μ.real s :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc.le measureReal_nonneg)

section Prob

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

theorem abs_reservationPotential_sub_le (hX : AEStronglyMeasurable X μ)
    (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) (c r s : ℝ) :
    |reservationPotential μ X c r - reservationPotential μ X c s| ≤ (|c| + 1) * |r - s| := by
  have heq : reservationPotential μ X c r - reservationPotential μ X c s =
      c * (expectedPosExcess μ X r - expectedPosExcess μ X s) - (r - s) := by
    simp only [reservationPotential_def]; ring
  rw [heq]
  have h1 := abs_sub (c * (expectedPosExcess μ X r - expectedPosExcess μ X s)) (r - s)
  have h2 := mul_le_mul_of_nonneg_left (abs_expectedPosExcess_sub_le hX hXpos r s) (abs_nonneg c)
  rw [abs_mul] at h1
  linarith

theorem continuous_reservationPotential (hX : AEStronglyMeasurable X μ)
    (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) (c : ℝ) :
    Continuous (reservationPotential μ X c) :=
  (continuous_const.mul (continuous_expectedPosExcess hX hXpos)).sub continuous_id

/-- **Existence and uniqueness of the reservation threshold**: for any probability measure `μ`,
a.e. strongly measurable `X` with integrable positive part, and `c > 0`,
`reservationPotential μ X c` has a unique real root. -/
theorem existsUnique_reservationPotential_eq_zero (hX : AEStronglyMeasurable X μ)
    (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) {c : ℝ} (hc : 0 < c) :
    ∃! r : ℝ, reservationPotential μ X c r = 0 := by
  let M : ℝ := c * expectedPosExcess μ X 0
  have hM : 0 ≤ M := mul_nonneg hc.le (expectedPosExcess_nonneg μ X 0)
  have h0 : 0 ≤ reservationPotential μ X c 0 := by simp [reservationPotential_def, hM, M]
  have hMval : reservationPotential μ X c M ≤ 0 := by
    simp only [reservationPotential_def]
    linarith [mul_le_mul_of_nonneg_left (expectedPosExcess_anti hX hXpos hM) hc.le]
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc' hM
    (continuous_reservationPotential hX hXpos c).continuousOn ⟨hMval, h0⟩
  exact ⟨r, hr, fun s hs ↦
    (strictAnti_reservationPotential hX hXpos hc.le).injective (hs.trans hr.symm)⟩

theorem reservationThreshold_spec (hX : AEStronglyMeasurable X μ)
    (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) {c : ℝ} (hc : 0 < c) :
    reservationPotential μ X c (reservationThreshold μ X c) = 0 :=
  Classical.epsilon_spec (existsUnique_reservationPotential_eq_zero hX hXpos hc).exists

theorem mul_expectedPosExcess_reservationThreshold (hX : AEStronglyMeasurable X μ)
    (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) {c : ℝ} (hc : 0 < c) :
    c * expectedPosExcess μ X (reservationThreshold μ X c) = reservationThreshold μ X c :=
  sub_eq_zero.mp (reservationThreshold_spec hX hXpos hc)

theorem reservationThreshold_eq_iff (hX : AEStronglyMeasurable X μ)
    (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    reservationThreshold μ X c = r ↔ reservationPotential μ X c r = 0 :=
  ⟨fun h ↦ h ▸ reservationThreshold_spec hX hXpos hc, fun hr ↦
    (strictAnti_reservationPotential hX hXpos hc.le).injective
      ((reservationThreshold_spec hX hXpos hc).trans hr.symm)⟩

theorem reservationThreshold_nonneg (hX : AEStronglyMeasurable X μ)
    (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) {c : ℝ} (hc : 0 < c) :
    0 ≤ reservationThreshold μ X c := by
  rw [← mul_expectedPosExcess_reservationThreshold hX hXpos hc]
  exact mul_nonneg hc.le (expectedPosExcess_nonneg μ X _)

theorem mul_expectedPosExcess_le_of_ge_reservationThreshold (hX : AEStronglyMeasurable X μ)
    (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) {c r : ℝ} (hc : 0 < c)
    (hr : reservationThreshold μ X c ≤ r) :
    c * expectedPosExcess μ X r ≤ r := by
  have hle := (strictAnti_reservationPotential hX hXpos hc.le).antitone hr
  rw [reservationThreshold_spec hX hXpos hc, reservationPotential_def] at hle
  linarith

theorem reservationThreshold_pos_iff (hX : AEStronglyMeasurable X μ)
    (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) {c : ℝ} (hc : 0 < c) :
    0 < reservationThreshold μ X c ↔ 0 < expectedPosExcess μ X 0 := by
  refine ⟨fun hpos ↦ pos_of_mul_pos_right ?_ hc.le, fun hpos ↦ ?_⟩
  · calc
      0 < reservationThreshold μ X c := hpos
      _ = c * expectedPosExcess μ X (reservationThreshold μ X c) :=
          (mul_expectedPosExcess_reservationThreshold hX hXpos hc).symm
      _ ≤ c * expectedPosExcess μ X 0 :=
          mul_le_mul_of_nonneg_left (expectedPosExcess_anti hX hXpos hpos.le) hc.le
  · have hgt : reservationPotential μ X c (reservationThreshold μ X c) <
        reservationPotential μ X c 0 := by
      rw [reservationThreshold_spec hX hXpos hc, reservationPotential_def, sub_zero]
      exact mul_pos hc hpos
    exact (strictAnti_reservationPotential hX hXpos hc.le).lt_iff_gt.mp hgt

theorem reservationThreshold_eq_zero_of_expectedPosExcess_zero_eq_zero
    (hX : AEStronglyMeasurable X μ) (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) {c : ℝ}
    (hc : 0 < c) (h0 : expectedPosExcess μ X 0 = 0) :
    reservationThreshold μ X c = 0 :=
  (reservationThreshold_eq_iff hX hXpos hc 0).2 (by simp [reservationPotential_def, h0])

/-- If `X` puts positive probability on `[0, ∞)`, then it puts positive probability on
`[reservationThreshold μ X c, ∞)`. -/
theorem measureReal_ge_reservationThreshold_pos (hX : AEStronglyMeasurable X μ)
    (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) {c : ℝ} (hc : 0 < c)
    (hpos : 0 < μ.real {ω | 0 ≤ X ω}) :
    0 < μ.real {ω | reservationThreshold μ X c ≤ X ω} := by
  refine lt_of_le_of_ne measureReal_nonneg (Ne.symm fun hzero ↦ ?_)
  have hmeas0 : μ {ω | reservationThreshold μ X c ≤ X ω} = 0 := by
    simpa [Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top μ _] using hzero
  have hae : posExcess X (reservationThreshold μ X c) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [ae_iff.mpr (by simpa using hmeas0 :
      μ {ω | ¬ ¬ reservationThreshold μ X c ≤ X ω} = 0)] with ω hω
    exact max_eq_right (sub_nonpos.mpr (le_of_not_ge hω))
  have hr0 : reservationThreshold μ X c = 0 := by
    rw [← mul_expectedPosExcess_reservationThreshold hX hXpos hc, expectedPosExcess_def,
      integral_congr_ae hae, integral_zero, mul_zero]
  rw [hr0] at hzero
  exact hpos.ne' hzero

/-- For every real threshold `r`, the stationary reward-rate ratio is at most
`reservationThreshold μ X c / c`. -/
theorem rewardRateRatio_le_div (hX : AEStronglyMeasurable X μ)
    (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    rewardRateRatio μ X c r ≤ reservationThreshold μ X c / c := by
  set rStar := reservationThreshold μ X c
  set s := {ω | r ≤ X ω}
  rw [rewardRateRatio_def, div_le_div_iff₀ (one_add_mul_measureReal_pos s hc) hc]
  have hs' : MeasurableSet {ω | r ≤ hX.mk X ω} :=
    measurableSet_le measurable_const hX.stronglyMeasurable_mk.measurable
  have hX'_pos : Integrable (fun ω ↦ max (hX.mk X ω) 0) μ :=
    hXpos.congr (hX.ae_eq_mk.mono fun _ hω ↦ by simp [hω])
  have hX'_int : IntegrableOn (hX.mk X) {ω | r ≤ hX.mk X ω} μ :=
    (integrable_indicator_iff hs').mp
      (integrable_indicator_ge hX.stronglyMeasurable_mk.aestronglyMeasurable hX'_pos r)
  have hmeas_eq : μ.real s = μ.real {ω | r ≤ hX.mk X ω} := by
    dsimp only [s, Measure.real]; rw [measure_congr (ae_eq_set_ge hX.ae_eq_mk r)]
  have hdiff : (∫ ω in s, X ω ∂μ) - rStar * μ.real s ≤ expectedPosExcess μ X rStar :=
    calc
      (∫ ω in s, X ω ∂μ) - rStar * μ.real s
        = ∫ ω in {ω | r ≤ hX.mk X ω}, (hX.mk X ω - rStar) ∂μ := by
          rw [setIntegral_ge_eq_mk hX r, hmeas_eq,
            integral_sub hX'_int (integrableOn_const (measure_ne_top μ _)),
            setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in {ω | r ≤ hX.mk X ω}, posExcess (hX.mk X) rStar ω ∂μ :=
          integral_mono (hX'_int.sub (integrableOn_const (measure_ne_top μ _)))
            (integrable_posExcess hX.stronglyMeasurable_mk.aestronglyMeasurable hX'_pos
              rStar).integrableOn (fun _ ↦ le_max_left _ _)
      _ ≤ ∫ ω, posExcess (hX.mk X) rStar ω ∂μ :=
          setIntegral_le_integral
            (integrable_posExcess hX.stronglyMeasurable_mk.aestronglyMeasurable hX'_pos rStar)
            (Eventually.of_forall (posExcess_nonneg _ rStar))
      _ = expectedPosExcess μ X rStar :=
          integral_congr_ae (hX.ae_eq_mk.mono fun _ hω ↦ by simp [posExcess_apply, hω])
  have hfix : c * expectedPosExcess μ X rStar = rStar :=
    mul_expectedPosExcess_reservationThreshold hX hXpos hc
  linarith [mul_le_mul_of_nonneg_left hdiff hc.le]

theorem rewardRateRatio_reservationThreshold (hX : AEStronglyMeasurable X μ)
    (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) {c : ℝ} (hc : 0 < c) :
    rewardRateRatio μ X c (reservationThreshold μ X c) = reservationThreshold μ X c / c := by
  set rStar := reservationThreshold μ X c
  have hfix : c * expectedPosExcess μ X rStar = rStar :=
    mul_expectedPosExcess_reservationThreshold hX hXpos hc
  rw [expectedPosExcess_eq_integral_sub hX hXpos rStar] at hfix
  rw [rewardRateRatio_def, div_eq_div_iff (one_add_mul_measureReal_pos _ hc).ne' hc.ne']
  linarith

/-- Unique fixed-point characterization of the reservation threshold via `rewardRateRatio`. -/
theorem rewardRateRatio_eq_div_iff (hX : AEStronglyMeasurable X μ)
    (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    rewardRateRatio μ X c r = r / c ↔ r = reservationThreshold μ X c := by
  have hsub := expectedPosExcess_eq_integral_sub hX hXpos r
  rw [rewardRateRatio_def, div_eq_div_iff (one_add_mul_measureReal_pos _ hc).ne' hc.ne',
    eq_comm (a := r), reservationThreshold_eq_iff hX hXpos hc r, reservationPotential_def, hsub]
  constructor <;> intro h <;> linarith

/-- The reservation threshold attains the greatest value of `rewardRateRatio μ X c` over all
thresholds `r` with `0 < μ.real {X ≥ r}`, whenever `0 < μ.real {0 ≤ X}`. -/
theorem isGreatest_rewardRateRatio (hX : AEStronglyMeasurable X μ)
    (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) {c : ℝ} (hc : 0 < c)
    (hpos : 0 < μ.real {ω | 0 ≤ X ω}) :
    IsGreatest ((rewardRateRatio μ X c) '' {r : ℝ | 0 < μ.real {ω | r ≤ X ω}})
      (reservationThreshold μ X c / c) :=
  ⟨⟨reservationThreshold μ X c, measureReal_ge_reservationThreshold_pos hX hXpos hc hpos,
      rewardRateRatio_reservationThreshold hX hXpos hc⟩,
    by rintro y ⟨r, -, rfl⟩; exact rewardRateRatio_le_div hX hXpos hc r⟩

theorem sSup_rewardRateRatio (hX : AEStronglyMeasurable X μ)
    (hXpos : Integrable (fun ω ↦ max (X ω) 0) μ) {c : ℝ} (hc : 0 < c)
    (hpos : 0 < μ.real {ω | 0 ≤ X ω}) :
    sSup ((rewardRateRatio μ X c) '' {r : ℝ | 0 < μ.real {ω | r ≤ X ω}}) =
      reservationThreshold μ X c / c :=
  (isGreatest_rewardRateRatio hX hXpos hc hpos).csSup_eq

end Prob

end ReservationThreshold

/-! ### Discrete-time filtration, threshold hitting time, and stopped reward -/

section DiscreteStopping

variable {Ω : Type*}

/-- Natural filtration generated by the first `n` observations `X 0, …, X (n - 1)`, with
`seqNaturalFiltration X hX 0 = ⊥`. -/
@[expose]
def seqNaturalFiltration {m : MeasurableSpace Ω} (X : ℕ → Ω → ℝ) (hX : ∀ k, Measurable (X k)) :
    Filtration ℕ m where
  seq n := ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap (X k) inferInstance
  mono' _ _ hmn := biSup_mono fun _ hk ↦ lt_of_lt_of_le hk hmn
  le' _ := iSup₂_le fun k _ ↦ (hX k).comap_le

theorem seqNaturalFiltration_apply {m : MeasurableSpace Ω} (X : ℕ → Ω → ℝ)
    (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    seqNaturalFiltration X hX n =
      ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap (X k) inferInstance := rfl

@[simp]
theorem seqNaturalFiltration_zero {m : MeasurableSpace Ω} (X : ℕ → Ω → ℝ)
    (hX : ∀ k, Measurable (X k)) : seqNaturalFiltration X hX 0 = ⊥ := by
  simp [seqNaturalFiltration_apply]

/-- For an independent sequence `X : ℕ → Ω → ℝ`, `X n` is independent of
`seqNaturalFiltration X hX n`. -/
theorem indep_comap_seqNaturalFiltration [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X μ) (n : ℕ) :
    Indep (MeasurableSpace.comap (X n) inferInstance) (seqNaturalFiltration X hX n) μ := by
  have hdisj : Disjoint ({n} : Set ℕ) (Set.Iio n) :=
    Set.disjoint_singleton_left.mpr (lt_irrefl n)
  simpa [seqNaturalFiltration_apply, Set.mem_Iio] using
    indep_iSup_of_disjoint (fun k ↦ (hX k).comap_le) hindep hdisj

private lemma measurable_enat_of_isStoppingTime [MeasurableSpace Ω] {f : Filtration ℕ ‹_›}
    {τ : Ω → ℕ∞} (hτ : IsStoppingTime f τ) : Measurable τ :=
  measurable_to_countable' fun t ↦ match t with
    | ⊤ => hτ.measurableSet_eq_top
    | (n : ℕ) => f.le n _ (hτ.measurableSet_eq n)

private lemma measurableSet_gt_of_isStoppingTime [MeasurableSpace Ω] {f : Filtration ℕ ‹_›}
    {τ : Ω → ℕ∞} (hτ : IsStoppingTime f τ) (n : ℕ) :
    MeasurableSet[f n] {ω | (n : ℕ∞) < τ ω} := by
  have h : {ω | (n : ℕ∞) < τ ω} = {ω | τ ω ≤ (n : ℕ∞)}ᶜ := by ext ω; simp
  rw [h]; exact (hτ n).compl

private lemma measurable_indicator_one {m : MeasurableSpace Ω} {α : Type*} [MeasurableSpace α]
    [One α] [Zero α] {s : Set Ω} (hs : MeasurableSet[m] s) :
    Measurable[m] (s.indicator (1 : Ω → α)) := by
  let : MeasurableSpace Ω := m
  exact measurable_one.indicator hs

private lemma exists_eq_succ_of_one_le_of_lt_top {t : ℕ∞} (h1 : 1 ≤ t) (ht : t < ⊤) :
    ∃ n : ℕ, t = ((n + 1 : ℕ) : ℕ∞) := by
  rcases t with _ | m
  · exact absurd ht (lt_irrefl _)
  · rcases m with _ | n
    · norm_cast at h1
    · exact ⟨n, rfl⟩

/-- First 1-based observation index in `ℕ∞` at which `X k ω ≥ r` (or `⊤` if none exists). -/
@[expose]
noncomputable def thresholdStoppingTime (X : ℕ → Ω → ℝ) (r : ℝ) (ω : Ω) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : r ≤ X k ω), ((k + 1 : ℕ) : ℕ∞)

theorem thresholdStoppingTime_def (X : ℕ → Ω → ℝ) (r : ℝ) (ω : Ω) :
    thresholdStoppingTime X r ω = ⨅ (k : ℕ) (_ : r ≤ X k ω), ((k + 1 : ℕ) : ℕ∞) := rfl

theorem one_le_thresholdStoppingTime (X : ℕ → Ω → ℝ) (r : ℝ) (ω : Ω) :
    1 ≤ thresholdStoppingTime X r ω :=
  le_iInf₂ fun k _ ↦ by exact_mod_cast Nat.succ_pos k

private lemma coe_lt_iff_succ_le_enat (n : ℕ) (t : ℕ∞) :
    (n : ℕ∞) < t ↔ ((n + 1 : ℕ) : ℕ∞) ≤ t := by
  cases t with
  | top => simp
  | coe m => norm_cast

theorem lt_thresholdStoppingTime_iff (X : ℕ → Ω → ℝ) (r : ℝ) (n : ℕ) (ω : Ω) :
    (n : ℕ∞) < thresholdStoppingTime X r ω ↔ ∀ k < n, X k ω < r := by
  rw [coe_lt_iff_succ_le_enat, thresholdStoppingTime_def, le_iInf₂_iff]
  refine ⟨fun h k hkn ↦ ?_, fun h k hge ↦ ?_⟩
  · by_contra hge; push Not at hge
    have hle : n + 1 ≤ k + 1 := by exact_mod_cast h k hge
    omega
  · have hnk : n ≤ k := by by_contra hlt; exact not_lt_of_ge hge (h k (not_le.mp hlt))
    exact_mod_cast Nat.add_le_add_right hnk 1

theorem thresholdStoppingTime_eq_succ_iff (X : ℕ → Ω → ℝ) (r : ℝ) (n : ℕ) (ω : Ω) :
    thresholdStoppingTime X r ω = ((n + 1 : ℕ) : ℕ∞) ↔
      (∀ k < n, X k ω < r) ∧ r ≤ X n ω := by
  refine ⟨fun heq ↦ ?_, fun ⟨hlt, hge⟩ ↦ le_antisymm (iInf₂_le n hge)
    ((coe_lt_iff_succ_le_enat n _).mp ((lt_thresholdStoppingTime_iff X r n ω).mpr hlt))⟩
  have hlt : (n : ℕ∞) < thresholdStoppingTime X r ω := by
    rw [heq]; exact_mod_cast Nat.lt_succ_self n
  refine ⟨(lt_thresholdStoppingTime_iff X r n ω).mp hlt, ?_⟩
  by_contra hlt_n; push Not at hlt_n
  have hlt' : ((n + 1 : ℕ) : ℕ∞) < thresholdStoppingTime X r ω :=
    (lt_thresholdStoppingTime_iff X r (n + 1) ω).mpr fun k hk ↦
      (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
        ((lt_thresholdStoppingTime_iff X r n ω).mp hlt k) (fun h ↦ h ▸ hlt_n)
  exact lt_irrefl _ (heq ▸ hlt')

/-- The threshold hitting time `thresholdStoppingTime X r` is a stopping time for
`seqNaturalFiltration X hX`. -/
theorem isStoppingTime_thresholdStoppingTime [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (r : ℝ) :
    IsStoppingTime (seqNaturalFiltration X hX) (thresholdStoppingTime X r) := fun n ↦ by
  have hcompl : {ω | thresholdStoppingTime X r ω ≤ (n : ℕ∞)} =
      (⋂ (k : ℕ) (_ : k < n), {ω | X k ω < r})ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter]
    rw [← not_lt, lt_thresholdStoppingTime_iff]
  change MeasurableSet[seqNaturalFiltration X hX n]
    {ω | thresholdStoppingTime X r ω ≤ (n : ℕ∞)}
  rw [hcompl]
  exact MeasurableSet.compl (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun hkn ↦
    measurableSet_lt (Measurable.of_comap_le (le_iSup₂_of_le k hkn le_rfl)) measurable_const)

/-- Reward collected by a 1-based stopping time `τ : Ω → ℕ∞`: equals `X n ω` on `{τ = n + 1}` and
`0` on `{τ = 0} ∪ {τ = ⊤}`. -/
@[expose]
def stoppedReward (X : ℕ → Ω → ℝ) (τ : Ω → ℕ∞) (ω : Ω) : ℝ :=
  match τ ω with | some (n + 1) => X n ω | _ => 0

theorem stoppedReward_def (X : ℕ → Ω → ℝ) (τ : Ω → ℕ∞) (ω : Ω) :
    stoppedReward X τ ω = match τ ω with | some (n + 1) => X n ω | _ => 0 := rfl

theorem stoppedReward_of_eq_succ (X : ℕ → Ω → ℝ) {τ : Ω → ℕ∞} {n : ℕ} {ω : Ω}
    (h : τ ω = ((n + 1 : ℕ) : ℕ∞)) : stoppedReward X τ ω = X n ω := by
  rw [stoppedReward_def, h]

theorem measurable_stoppedReward [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {τ : Ω → ℕ∞}
    (hX : ∀ k, Measurable (X k)) (hτ : Measurable τ) :
    Measurable (stoppedReward X τ) := fun s hs ↦ by
  have hpre : stoppedReward X τ ⁻¹' s =
      (⋃ n : ℕ, {ω | τ ω = ((n + 1 : ℕ) : ℕ∞)} ∩ X n ⁻¹' s) ∪
        (({ω | τ ω = 0} ∪ {ω | τ ω = ⊤}) ∩ {ω | (0 : ℝ) ∈ s}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, stoppedReward_def]
    rcases h : τ ω with _ | m
    · change (0 : ℝ) ∈ s ↔ (∃ n : ℕ, (⊤ : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) ∧ X n ω ∈ s) ∨
        ((⊤ : ℕ∞) = 0 ∨ (⊤ : ℕ∞) = ⊤) ∧ (0 : ℝ) ∈ s
      simp only [or_true, true_and]
      exact ⟨Or.inr, fun h' ↦ h'.elim (fun ⟨_, hn, _⟩ ↦ absurd hn.symm (ENat.natCast_ne_top _)) id⟩
    · rcases m with _ | n
      · change (0 : ℝ) ∈ s ↔ (∃ n : ℕ, (0 : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) ∧ X n ω ∈ s) ∨
          ((0 : ℕ∞) = 0 ∨ (0 : ℕ∞) = ⊤) ∧ (0 : ℝ) ∈ s
        simp only [true_or, true_and]
        exact ⟨Or.inr, fun h' ↦ h'.elim (fun ⟨_, hn, _⟩ ↦ by norm_cast at hn) id⟩
      · change X n ω ∈ s ↔
          (∃ k : ℕ, ((n + 1 : ℕ) : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) ∧ X k ω ∈ s) ∨
            (((n + 1 : ℕ) : ℕ∞) = 0 ∨ ((n + 1 : ℕ) : ℕ∞) = ⊤) ∧ (0 : ℝ) ∈ s
        simp
  rw [hpre]
  exact (MeasurableSet.iUnion fun n ↦ (hτ (measurableSet_singleton _)).inter (hX n hs)).union
    (((hτ (measurableSet_singleton _)).union (hτ (measurableSet_singleton _))).inter
      (MeasurableSet.const _))

private lemma toENNReal_eq_tsum_indicator (t : ℕ∞) :
    ENat.toENNReal t = ∑' n : ℕ, if ((n + 1 : ℕ) : ℕ∞) ≤ t then (1 : ℝ≥0∞) else 0 := by
  cases t with
  | top =>
    rw [ENat.toENNReal_top]; simp only [le_top, ↓reduceIte]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe m =>
    have hcond : ∀ n : ℕ, (((n + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞)) ↔ n < m := fun _ ↦ by norm_cast
    simp_rw [hcond]
    rw [tsum_eq_sum (s := Finset.range m) (fun _ hn ↦ by simp [Finset.mem_range.not.mp hn])]
    simp only [Finset.sum_boole, ENat.toENNReal_coe, Nat.cast_inj]
    rw [Finset.filter_true_of_mem (fun _ hx ↦ Finset.mem_range.mp hx), Finset.card_range]

/-- **Tail-sum identity**: for any measurable `ℕ∞`-valued random variable `τ`, its Lebesgue
integral equals `∑' n, μ {n + 1 ≤ τ}`. -/
theorem lintegral_enat_eq_tsum_measure_ge [MeasurableSpace Ω] (μ : Measure Ω) {τ : Ω → ℕ∞}
    (hτ : Measurable τ) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ = ∑' n : ℕ, μ {ω | ((n + 1 : ℕ) : ℕ∞) ≤ τ ω} := by
  have hpt : (fun ω ↦ ENat.toENNReal (τ ω)) =
      fun ω ↦ ∑' n : ℕ, {ω' | ((n + 1 : ℕ) : ℕ∞) ≤ τ ω'}.indicator (1 : Ω → ℝ≥0∞) ω := by
    ext ω; rw [toENNReal_eq_tsum_indicator]; congr 1 with n; simp [Set.indicator_apply]
  have hm : ∀ n : ℕ, MeasurableSet {ω | ((n + 1 : ℕ) : ℕ∞) ≤ τ ω} := fun n ↦
    hτ (MeasurableSet.of_discrete (s := Set.Ici ((n + 1 : ℕ) : ℕ∞)))
  rw [hpt, lintegral_tsum (fun n ↦ (measurable_one.indicator (hm n)).aemeasurable)]
  congr 1 with n; exact lintegral_indicator_one (hm n)

private lemma indicator_eq_succ_thresholdStoppingTime (X : ℕ → Ω → ℝ) (r : ℝ) (n : ℕ) (ω : Ω) :
    {ω' | thresholdStoppingTime X r ω' = ((n + 1 : ℕ) : ℕ∞)}.indicator
      (stoppedReward X (thresholdStoppingTime X r)) ω =
    {ω' | (n : ℕ∞) < thresholdStoppingTime X r ω'}.indicator 1 ω *
      {ω' | r ≤ X n ω'}.indicator (X n) ω := by
  by_cases h : thresholdStoppingTime X r ω = ((n + 1 : ℕ) : ℕ∞)
  · have hcond := (thresholdStoppingTime_eq_succ_iff X r n ω).mp h
    have hn_lt : (n : ℕ∞) < thresholdStoppingTime X r ω := by
      rw [h]; exact_mod_cast Nat.lt_succ_self n
    rw [Set.indicator_of_mem h, Set.indicator_of_mem hn_lt, Set.indicator_of_mem hcond.2,
      Pi.one_apply, one_mul, stoppedReward_of_eq_succ X h]
  · rw [Set.indicator_of_notMem h]
    by_cases hlt : (n : ℕ∞) < thresholdStoppingTime X r ω
    · have hnot : ¬ r ≤ X n ω := fun hge ↦ h <| (thresholdStoppingTime_eq_succ_iff X r n ω).mpr
        ⟨(lt_thresholdStoppingTime_iff X r n ω).mp hlt, hge⟩
      rw [Set.indicator_of_notMem (s := {ω' | r ≤ X n ω'}) hnot, mul_zero]
    · rw [Set.indicator_of_notMem hlt, zero_mul]

end DiscreteStopping

/-! ### Geometric distribution and stopped reward of threshold stopping times -/

section GeometricStopping

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}

/-- Survival probability of `thresholdStoppingTime X r` under i.i.d. observations. -/
theorem measure_lt_thresholdStoppingTime (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) X₀ μ μ) (r : ℝ) (n : ℕ) :
    μ {ω | (n : ℕ∞) < thresholdStoppingTime X r ω} = (μ {ω | X₀ ω < r}) ^ n := by
  have hset : {ω | (n : ℕ∞) < thresholdStoppingTime X r ω} =
      ⋂ k ∈ Finset.range n, X k ⁻¹' Set.Iio r := by
    ext ω; simp [lt_thresholdStoppingTime_iff, Finset.mem_range]
  rw [hset, hindep.measure_inter_preimage_eq_mul (Finset.range n) (fun _ _ ↦ measurableSet_Iio),
    Finset.prod_congr rfl (fun k _ ↦ (hident k).measure_mem_eq measurableSet_Iio),
    Finset.prod_const, Finset.card_range]
  rfl

private lemma measure_ge_pos_of_real_pos {s : Set Ω} (h : 0 < μ.real s) : 0 < μ s := by
  by_contra hle; simp [Measure.real, nonpos_iff_eq_zero.mp (not_lt.mp hle)] at h

private lemma lintegral_ind_gt_mul_comp_of_iIndep (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) X₀ μ μ)
    {τ : Ω → ℕ∞} (hτ : IsStoppingTime (seqNaturalFiltration X hX) τ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    ∫⁻ ω, {ω' | (n : ℕ∞) < τ ω'}.indicator (1 : Ω → ℝ≥0∞) ω * (g ∘ X n) ω ∂μ =
      μ {ω | (n : ℕ∞) < τ ω} * ∫⁻ ω, (g ∘ X₀) ω ∂μ := by
  have hBn := measurableSet_gt_of_isStoppingTime hτ n
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    ((seqNaturalFiltration X hX).le n) (hX n).comap_le
    (indep_comap_seqNaturalFiltration hX hindep n).symm (measurable_indicator_one hBn)
    (hg.comp (Measurable.of_comap_le le_rfl)),
    lintegral_indicator_one ((seqNaturalFiltration X hX).le n _ hBn),
    ((hident n).comp hg).lintegral_eq]

/-- Geometric probability mass function of `thresholdStoppingTime X r` under i.i.d. rewards. -/
theorem measure_thresholdStoppingTime_eq_succ (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) X₀ μ μ) (r : ℝ) (n : ℕ) :
    μ {ω | thresholdStoppingTime X r ω = ((n + 1 : ℕ) : ℕ∞)} =
      (μ {ω | X₀ ω < r}) ^ n * μ {ω | r ≤ X₀ ω} := by
  have hset : {ω | thresholdStoppingTime X r ω = ((n + 1 : ℕ) : ℕ∞)} =
      {ω | (n : ℕ∞) < thresholdStoppingTime X r ω} ∩ {ω | r ≤ X n ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, thresholdStoppingTime_eq_succ_iff,
      lt_thresholdStoppingTime_iff]
  have hA := measurableSet_gt_of_isStoppingTime (isStoppingTime_thresholdStoppingTime hX r) n
  have hB : MeasurableSet[MeasurableSpace.comap (X n) inferInstance] {ω | r ≤ X n ω} :=
    ⟨Set.Ici r, measurableSet_Ici, rfl⟩
  have hind := (indep_comap_seqNaturalFiltration hX hindep n).symm.indepSet_of_measurableSet hA hB
  rw [hset, hind.measure_inter_eq_mul, measure_lt_thresholdStoppingTime hindep hident r n]
  exact congrArg _ ((hident n).measure_mem_eq measurableSet_Ici)

section Prob

variable [IsProbabilityMeasure μ]

private lemma measure_lt_add_measure_ge_eq_one (hX : ∀ k, Measurable (X k))
    (hident : ∀ k, IdentDistrib (X k) X₀ μ μ) (r : ℝ) :
    μ {ω | X₀ ω < r} + μ {ω | r ≤ X₀ ω} = 1 := by
  have h1 : μ {ω | X₀ ω < r} = μ (X 0 ⁻¹' Set.Iio r) :=
    ((hident 0).measure_mem_eq measurableSet_Iio).symm
  have h2 : μ {ω | r ≤ X₀ ω} = μ (X 0 ⁻¹' Set.Ici r) :=
    ((hident 0).measure_mem_eq measurableSet_Ici).symm
  have hcompl : (X 0 ⁻¹' Set.Iio r)ᶜ = X 0 ⁻¹' Set.Ici r := by ext ω; simp
  rw [h1, h2, ← hcompl, measure_add_measure_compl (hX 0 measurableSet_Iio), measure_univ]

/-- Almost-sure finiteness of `thresholdStoppingTime X r` when `0 < μ.real {X₀ ≥ r}`. -/
theorem ae_thresholdStoppingTime_lt_top (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) X₀ μ μ)
    {r : ℝ} (hpos : 0 < μ.real {ω | r ≤ X₀ ω}) :
    ∀ᵐ ω ∂μ, thresholdStoppingTime X r ω < ⊤ := by
  have hsum := measure_lt_add_measure_ge_eq_one hX hident r
  have hq : μ {ω | X₀ ω < r} < 1 := by
    by_contra hge
    have hgt : 1 < μ {ω | X₀ ω < r} + μ {ω | r ≤ X₀ ω} :=
      (not_lt.mp hge).trans_lt <| (add_zero _).symm.trans_lt
        (ENNReal.add_lt_add_left (measure_ne_top μ _) (measure_ge_pos_of_real_pos hpos))
    exact hgt.ne hsum.symm
  rw [ae_iff]
  have hle : ∀ n : ℕ, μ {ω | ¬ thresholdStoppingTime X r ω < ⊤} ≤ (μ {ω | X₀ ω < r}) ^ n := fun n ↦
    (measure_mono fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, not_lt, top_le_iff] at hω; simp [hω]).trans_eq
      (measure_lt_thresholdStoppingTime hindep hident r n)
  exact le_antisymm
    (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (Eventually.of_forall hle))
    bot_le

/-- Exact Lebesgue expectation `(μ {X₀ ≥ r})⁻¹` of `thresholdStoppingTime X r`. -/
theorem lintegral_thresholdStoppingTime (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) X₀ μ μ) (r : ℝ) :
    ∫⁻ ω, ENat.toENNReal (thresholdStoppingTime X r ω) ∂μ = (μ {ω | r ≤ X₀ ω})⁻¹ := by
  rw [lintegral_enat_eq_tsum_measure_ge μ
    (measurable_enat_of_isStoppingTime (isStoppingTime_thresholdStoppingTime hX r))]
  have hterm : ∀ n : ℕ, μ {ω | ((n + 1 : ℕ) : ℕ∞) ≤ thresholdStoppingTime X r ω} =
      (μ {ω | X₀ ω < r}) ^ n := fun n ↦ by
    have heq : {ω | ((n + 1 : ℕ) : ℕ∞) ≤ thresholdStoppingTime X r ω} =
        {ω | (n : ℕ∞) < thresholdStoppingTime X r ω} := by
      ext ω; exact (coe_lt_iff_succ_le_enat n _).symm
    rw [heq, measure_lt_thresholdStoppingTime hindep hident r n]
  simp_rw [hterm, ENNReal.tsum_geometric]
  rw [← measure_lt_add_measure_ge_eq_one hX hident r,
    ENNReal.add_sub_cancel_left (measure_ne_top μ _)]

theorem lintegral_thresholdStoppingTime_lt_top (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) X₀ μ μ)
    {r : ℝ} (hpos : 0 < μ.real {ω | r ≤ X₀ ω}) :
    ∫⁻ ω, ENat.toENNReal (thresholdStoppingTime X r ω) ∂μ < ⊤ := by
  rw [lintegral_thresholdStoppingTime hX hindep hident r]
  exact ENNReal.inv_lt_top.mpr (measure_ge_pos_of_real_pos hpos)

theorem toReal_lintegral_thresholdStoppingTime (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) X₀ μ μ) (r : ℝ) :
    (∫⁻ ω, ENat.toENNReal (thresholdStoppingTime X r ω) ∂μ).toReal =
      (μ.real {ω | r ≤ X₀ ω})⁻¹ := by
  rw [lintegral_thresholdStoppingTime hX hindep hident r, ENNReal.toReal_inv, Measure.real]

/-- Under i.i.d. rewards with integrable positive part and `0 < μ.real {X₀ ≥ r}`, the reward
collected at `thresholdStoppingTime X r` is integrable. -/
theorem integrable_stoppedReward_thresholdStoppingTime (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) X₀ μ μ)
    (hXpos : Integrable (fun ω ↦ max (X₀ ω) 0) μ)
    {r : ℝ} (hpos : 0 < μ.real {ω | r ≤ X₀ ω}) :
    Integrable (stoppedReward X (thresholdStoppingTime X r)) μ := by
  set τ := thresholdStoppingTime X r
  have hτ_st := isStoppingTime_thresholdStoppingTime hX r
  have hτ_meas := measurable_enat_of_isStoppingTime hτ_st
  refine ⟨(measurable_stoppedReward hX hτ_meas).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  let g : ℝ → ℝ≥0∞ := fun x ↦ ‖(Set.Ici r).indicator id x‖ₑ
  have hg_meas : Measurable g := (measurable_id.indicator measurableSet_Ici).eNorm
  have hpt : ∀ ω, ‖stoppedReward X τ ω‖ₑ =
      ∑' n : ℕ, {ω' | (n : ℕ∞) < τ ω'}.indicator (1 : Ω → ℝ≥0∞) ω * (g ∘ X n) ω := by
    intro ω
    have hterm_enorm : ∀ n : ℕ,
        ‖{ω' | τ ω' = ((n + 1 : ℕ) : ℕ∞)}.indicator (stoppedReward X τ) ω‖ₑ =
        {ω' | (n : ℕ∞) < τ ω'}.indicator (1 : Ω → ℝ≥0∞) ω * (g ∘ X n) ω := fun n ↦ by
      change ‖{ω' | τ ω' = ((n + 1 : ℕ) : ℕ∞)}.indicator (stoppedReward X τ) ω‖ₑ =
        {ω' | (n : ℕ∞) < τ ω'}.indicator (1 : Ω → ℝ≥0∞) ω *
          ‖{ω' | r ≤ X n ω'}.indicator (X n) ω‖ₑ
      rw [indicator_eq_succ_thresholdStoppingTime X r n ω, eNorm_mul]
      by_cases hlt : (n : ℕ∞) < τ ω
      · rw [Set.indicator_of_mem (s := {ω' | (n : ℕ∞) < τ ω'}) hlt,
          Set.indicator_of_mem (s := {ω' | (n : ℕ∞) < τ ω'}) hlt,
          Pi.one_apply, Pi.one_apply, eNorm_one]
      · rw [Set.indicator_of_notMem (s := {ω' | (n : ℕ∞) < τ ω'}) hlt,
          Set.indicator_of_notMem (s := {ω' | (n : ℕ∞) < τ ω'}) hlt, eNorm_zero]
    simp_rw [← hterm_enorm]
    by_cases htop : τ ω < ⊤
    · obtain ⟨k, hsucc⟩ :=
        exists_eq_succ_of_one_le_of_lt_top (one_le_thresholdStoppingTime X r ω) htop
      change τ ω = ((k + 1 : ℕ) : ℕ∞) at hsucc
      rw [tsum_eq_single k]
      · exact congrArg (‖·‖ₑ) (Set.indicator_of_mem hsucc _).symm
      · intro n hnk
        have hne : τ ω ≠ ((n + 1 : ℕ) : ℕ∞) := by
          rw [hsucc]; intro heq; exact hnk (Nat.succ_injective (by exact_mod_cast heq.symm))
        rw [Set.indicator_of_notMem hne, eNorm_zero]
    · have htop' : τ ω = ⊤ := top_le_iff.mp (not_lt.mp htop)
      have h0 : stoppedReward X τ ω = 0 := by rw [stoppedReward_def, htop']; rfl
      rw [h0, eNorm_zero, eq_comm, tsum_eq_zero_iff]
      intro n
      have hne : τ ω ≠ ((n + 1 : ℕ) : ℕ∞) := by rw [htop']; exact (ENat.natCast_ne_top _).symm
      rw [Set.indicator_of_notMem hne, eNorm_zero]
  simp_rw [hpt]
  have hmeas_term : ∀ n : ℕ, Measurable (fun ω ↦
      {ω' | (n : ℕ∞) < τ ω'}.indicator (1 : Ω → ℝ≥0∞) ω * (g ∘ X n) ω) := fun n ↦
    (measurable_one.indicator
      (hτ_meas (MeasurableSet.of_discrete (s := Set.Ioi (n : ℕ∞))))).mul (hg_meas.comp (hX n))
  rw [lintegral_tsum (fun n ↦ (hmeas_term n).aemeasurable)]
  have hind_term : ∀ n : ℕ,
      ∫⁻ ω, {ω' | (n : ℕ∞) < τ ω'}.indicator (1 : Ω → ℝ≥0∞) ω * (g ∘ X n) ω ∂μ =
      (μ {ω | X₀ ω < r}) ^ n * ∫⁻ ω, (g ∘ X₀) ω ∂μ := fun n ↦ by
    rw [lintegral_ind_gt_mul_comp_of_iIndep hX hindep hident hτ_st hg_meas n,
      measure_lt_thresholdStoppingTime hindep hident r n]
  simp_rw [hind_term, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  rw [← measure_lt_add_measure_ge_eq_one hX hident r,
    ENNReal.add_sub_cancel_left (measure_ne_top μ _)]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (measure_ge_pos_of_real_pos hpos))
    (integrable_indicator_ge (hident 0).aemeasurable_snd.aestronglyMeasurable hXpos r).2

/-- Exact expectation of the reward collected at `thresholdStoppingTime X r`. -/
theorem integral_stoppedReward_thresholdStoppingTime (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) X₀ μ μ)
    (hXpos : Integrable (fun ω ↦ max (X₀ ω) 0) μ)
    {r : ℝ} (hpos : 0 < μ.real {ω | r ≤ X₀ ω}) :
    ∫ ω, stoppedReward X (thresholdStoppingTime X r) ω ∂μ =
      (∫ ω in {ω | r ≤ X₀ ω}, X₀ ω ∂μ) / μ.real {ω | r ≤ X₀ ω} := by
  set τ := thresholdStoppingTime X r
  have hτ_st := isStoppingTime_thresholdStoppingTime hX r
  have hτ_meas := measurable_enat_of_isStoppingTime hτ_st
  have hInt := integrable_stoppedReward_thresholdStoppingTime hX hindep hident hXpos hpos
  let A : ℕ → Set Ω := fun n ↦ {ω | τ ω = ((n + 1 : ℕ) : ℕ∞)}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦ hτ_meas (measurableSet_singleton _)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun m n hmn ↦
    Set.disjoint_left.mpr fun ω (hm : τ ω = ((m + 1 : ℕ) : ℕ∞)) (hn : τ ω = ((n + 1 : ℕ) : ℕ∞)) ↦
      hmn (Nat.succ_injective (by exact_mod_cast hm.symm.trans hn))
  have hU_ae : (⋃ n : ℕ, A n) =ᵐ[μ] Set.univ := by
    rw [ae_eq_univ]
    refine measure_mono_null (fun ω hω ↦ ?_)
      (ae_iff.mp (ae_thresholdStoppingTime_lt_top hX hindep hident hpos))
    intro hlt
    obtain ⟨k, hk⟩ := exists_eq_succ_of_one_le_of_lt_top (one_le_thresholdStoppingTime X r ω) hlt
    exact hω (Set.mem_iUnion.mpr ⟨k, hk⟩)
  change ∫ ω, stoppedReward X τ ω ∂μ = _
  rw [← setIntegral_univ, ← Measure.restrict_congr_set hU_ae,
    integral_iUnion hA_meas hA_disj hInt.integrableOn]
  have hterm : ∀ n : ℕ, ∫ ω in A n, stoppedReward X τ ω ∂μ =
      (μ.real {ω | X₀ ω < r}) ^ n * (∫ ω in {ω | r ≤ X₀ ω}, X₀ ω ∂μ) := by
    intro n
    rw [← integral_indicator (hA_meas n)]
    have heq_ind : ∀ ω, (A n).indicator (stoppedReward X τ) ω =
        {ω' | (n : ℕ∞) < τ ω'}.indicator (1 : Ω → ℝ) ω *
          {ω' | r ≤ X n ω'}.indicator (X n) ω := indicator_eq_succ_thresholdStoppingTime X r n
    simp_rw [heq_ind]
    have hBn := measurableSet_gt_of_isStoppingTime hτ_st n
    have hf_meas : Measurable[seqNaturalFiltration X hX n]
        ({ω' | (n : ℕ∞) < τ ω'}.indicator (1 : Ω → ℝ)) := measurable_indicator_one hBn
    let g : ℝ → ℝ := (Set.Ici r).indicator id
    have hg_meas : Measurable g := measurable_id.indicator measurableSet_Ici
    have hgX_meas : Measurable[MeasurableSpace.comap (X n) inferInstance] (g ∘ X n) :=
      hg_meas.comp (Measurable.of_comap_le le_rfl)
    have hcomp : ∀ ω, {ω' | r ≤ X n ω'}.indicator (X n) ω = (g ∘ X n) ω := fun _ ↦ rfl
    simp_rw [hcomp]
    have hind_fun : IndepFun ({ω' | (n : ℕ∞) < τ ω'}.indicator (1 : Ω → ℝ)) (g ∘ X n) μ :=
      indep_of_indep_of_le (indep_comap_seqNaturalFiltration hX hindep n).symm
        hf_meas.comap_le hgX_meas.comap_le
    rw [hind_fun.integral_fun_mul_eq_mul_integral
      (hf_meas.mono ((seqNaturalFiltration X hX).le n) le_rfl).aestronglyMeasurable
      (hgX_meas.mono (hX n).comap_le le_rfl).aestronglyMeasurable,
      integral_indicator_one ((seqNaturalFiltration X hX).le n _ hBn), Measure.real,
      measure_lt_thresholdStoppingTime hindep hident r n, ENNReal.toReal_pow, ← Measure.real,
      ((hident n).comp hg_meas).integral_eq]
    congr 1
    have hX₀ : AEStronglyMeasurable X₀ μ := (hident 0).aemeasurable_snd.aestronglyMeasurable
    have hs' : MeasurableSet {ω | r ≤ hX₀.mk X₀ ω} :=
      measurableSet_le measurable_const hX₀.stronglyMeasurable_mk.measurable
    rw [setIntegral_ge_eq_mk hX₀ r, ← integral_indicator hs']
    exact integral_congr_ae (hX₀.ae_eq_mk.mono fun _ hω ↦ by
      simp only [Function.comp_apply, g, Set.indicator_apply, Set.mem_Ici, Set.mem_ofPred_eq,
        id_eq, hω])
  have hsum_real : μ.real {ω | X₀ ω < r} + μ.real {ω | r ≤ X₀ ω} = 1 := by
    have hto := congrArg ENNReal.toReal (measure_lt_add_measure_ge_eq_one hX hident r)
    rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), ENNReal.toReal_one] at hto
  rw [tsum_congr hterm, tsum_mul_right,
    tsum_geometric_of_lt_one measureReal_nonneg (by linarith)]
  have hsub : 1 - μ.real {ω | X₀ ω < r} = μ.real {ω | r ≤ X₀ ω} := by linarith
  rw [hsub, div_eq_inv_mul]

end Prob

end GeometricStopping

/-! ### Wald-style excess bound, extended expectation, and global optimality -/

section GlobalOptimality

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Extended real expectation `E[f₊] - E[f₋] ∈ EReal` of a real-valued function `f`. -/
@[expose]
noncomputable def erealExpectation (μ : Measure Ω) (f : Ω → ℝ) : EReal :=
  (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ : EReal) - (∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ : EReal)

theorem erealExpectation_def (μ : Measure Ω) (f : Ω → ℝ) :
    erealExpectation μ f =
      (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ : EReal) - (∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ : EReal) := rfl

private lemma ennreal_toEReal_eq_coe_toReal {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    (x : EReal) = ((x.toReal : ℝ) : EReal) := by
  cases x with | top => exact absurd rfl hx | coe _ => rfl

theorem erealExpectation_eq_integral {μ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f μ) :
    erealExpectation μ f = ((∫ ω, f ω ∂μ : ℝ) : EReal) := by
  have hpos_fin : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top hf.2.ne (lintegral_mono fun _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))
  have hneg_fin : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top hf.2.ne (lintegral_mono fun _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _))
  rw [erealExpectation_def, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,
    EReal.coe_sub, ennreal_toEReal_eq_coe_toReal hpos_fin,
    ennreal_toEReal_eq_coe_toReal hneg_fin]

theorem erealExpectation_eq_bot_of_lintegral_neg_eq_top {μ : Measure Ω} {f : Ω → ℝ}
    (hpos : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ < ⊤)
    (hneg : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ = ⊤) :
    erealExpectation μ f = ⊥ := by
  rw [erealExpectation_def, hneg, ennreal_toEReal_eq_coe_toReal hpos.ne]
  exact EReal.sub_top _

/-- Extended real renewal reward rate `E[X_τ] / (E[τ] + c)` for stopping time `τ` and scale `c`. -/
@[expose]
noncomputable def renewalRewardRateEReal (μ : Measure Ω) (X : ℕ → Ω → ℝ) (c : ℝ)
    (τ : Ω → ℕ∞) : EReal :=
  erealExpectation μ (stoppedReward X τ) /
    (((∫⁻ ω, ENat.toENNReal (τ ω) ∂μ).toReal + c : ℝ) : EReal)

theorem renewalRewardRateEReal_def (μ : Measure Ω) (X : ℕ → Ω → ℝ) (c : ℝ) (τ : Ω → ℕ∞) :
    renewalRewardRateEReal μ X c τ =
      erealExpectation μ (stoppedReward X τ) /
        (((∫⁻ ω, ENat.toENNReal (τ ω) ∂μ).toReal + c : ℝ) : EReal) := rfl

/-- **Wald-style positive-excess upper bound**: for any stopping time `τ` with `1 ≤ τ` and finite
mean with respect to `seqNaturalFiltration X hX` of i.i.d. rewards `X`, the expected positive
excess of `stoppedReward X τ` above any `r : ℝ` is at most `E[(X₀ - r)₊] * E[τ]`. -/
theorem lintegral_posExcess_stoppedReward_le {μ : Measure Ω} {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) X₀ μ μ) {τ : Ω → ℕ∞}
    (hτ : IsStoppingTime (seqNaturalFiltration X hX) τ) (hτ1 : ∀ ω, 1 ≤ τ ω)
    (hτfin : ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ < ⊤) (r : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (posExcess (stoppedReward X τ) r ω) ∂μ ≤
      (∫⁻ ω, ENNReal.ofReal (posExcess X₀ r ω) ∂μ) * ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ := by
  have hτ_meas := measurable_enat_of_isStoppingTime hτ
  let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (max (x - r) 0)
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp ((measurable_id.sub measurable_const).max measurable_const)
  have hae_lt : ∀ᵐ ω ∂μ, τ ω < ⊤ := by
    have h1 : ∀ᵐ ω ∂μ, ENat.toENNReal (τ ω) < ⊤ :=
      ae_lt_top ((measurable_of_countable _).comp hτ_meas) hτfin.ne
    filter_upwards [h1] with ω hω
    by_contra hge
    rw [top_le_iff.mp (not_lt.mp hge), ENat.toENNReal_top] at hω
    exact lt_irrefl _ hω
  have hle_ae : (fun ω ↦ ENNReal.ofReal (posExcess (stoppedReward X τ) r ω)) ≤ᵐ[μ]
      fun ω ↦ ∑' k : ℕ, {ω' | (k : ℕ∞) < τ ω'}.indicator (1 : Ω → ℝ≥0∞) ω * (g ∘ X k) ω := by
    filter_upwards [hae_lt] with ω hlt
    obtain ⟨n, hsucc⟩ := exists_eq_succ_of_one_le_of_lt_top (hτ1 ω) hlt
    have hn_lt : (n : ℕ∞) < τ ω := by rw [hsucc]; exact_mod_cast Nat.lt_succ_self n
    rw [posExcess_apply, stoppedReward_of_eq_succ X hsucc]
    calc
      (g ∘ X n) ω
        = {ω' | (n : ℕ∞) < τ ω'}.indicator (1 : Ω → ℝ≥0∞) ω * (g ∘ X n) ω := by
          rw [Set.indicator_of_mem hn_lt, Pi.one_apply, one_mul]
      _ ≤ ∑' k : ℕ, {ω' | (k : ℕ∞) < τ ω'}.indicator (1 : Ω → ℝ≥0∞) ω * (g ∘ X k) ω :=
          le_tsum (f := fun (k : ℕ) ↦
            {ω' | (k : ℕ∞) < τ ω'}.indicator (1 : Ω → ℝ≥0∞) ω * (g ∘ X k) ω) n
  calc
    ∫⁻ ω, ENNReal.ofReal (posExcess (stoppedReward X τ) r ω) ∂μ
      ≤ ∫⁻ ω, ∑' k : ℕ, {ω' | (k : ℕ∞) < τ ω'}.indicator (1 : Ω → ℝ≥0∞) ω * (g ∘ X k) ω ∂μ :=
        lintegral_mono_ae hle_ae
    _ = ∑' k : ℕ, ∫⁻ ω, {ω' | (k : ℕ∞) < τ ω'}.indicator (1 : Ω → ℝ≥0∞) ω * (g ∘ X k) ω ∂μ := by
        refine lintegral_tsum fun k ↦ ?_
        have hS : MeasurableSet {ω | (k : ℕ∞) < τ ω} :=
          hτ_meas (MeasurableSet.of_discrete (s := Set.Ioi (k : ℕ∞)))
        exact ((measurable_one.indicator hS).mul (hg_meas.comp (hX k))).aemeasurable
    _ = ∑' k : ℕ, (∫⁻ ω, ENNReal.ofReal (posExcess X₀ r ω) ∂μ) *
          μ {ω | ((k + 1 : ℕ) : ℕ∞) ≤ τ ω} := by
        congr 1 with k
        rw [lintegral_ind_gt_mul_comp_of_iIndep hX hindep hident hτ hg_meas k, mul_comm]
        congr 1
        congr 1
        ext ω
        exact coe_lt_iff_succ_le_enat k _
    _ = (∫⁻ ω, ENNReal.ofReal (posExcess X₀ r ω) ∂μ) * ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ := by
        rw [ENNReal.tsum_mul_left, lintegral_enat_eq_tsum_measure_ge μ hτ_meas]

section Prob

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- If `f` is a.e. strongly measurable on a probability space and its positive excess above `r`
has Lebesgue integral at most `B ≥ 0`, then `erealExpectation μ f ≤ r + B`. -/
theorem erealExpectation_le_of_posExcess_bound {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    {r B : ℝ} (hB : 0 ≤ B)
    (hbound : ∫⁻ ω, ENNReal.ofReal (posExcess f r ω) ∂μ ≤ ENNReal.ofReal B) :
    erealExpectation μ f ≤ ((r + B : ℝ) : EReal) := by
  have hpos_lt : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ < ⊤ := by
    have hle : ∀ ω, ENNReal.ofReal (f ω) ≤
        ENNReal.ofReal (max r 0) + ENNReal.ofReal (posExcess f r ω) := fun ω ↦ by
      rw [← ENNReal.ofReal_add (le_max_right _ _) (posExcess_nonneg f r ω)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [posExcess_apply]
      linarith [le_max_left r 0, le_max_left (f ω - r) 0]
    calc
      ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ
        ≤ ∫⁻ ω, (ENNReal.ofReal (max r 0) + ENNReal.ofReal (posExcess f r ω)) ∂μ :=
          lintegral_mono hle
      _ = ENNReal.ofReal (max r 0) + ∫⁻ ω, ENNReal.ofReal (posExcess f r ω) ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (max r 0) + ENNReal.ofReal B := add_le_add_right hbound _
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  by_cases hneg : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ = ⊤
  · rw [erealExpectation_eq_bot_of_lintegral_neg_eq_top hpos_lt hneg]; exact bot_le
  · have hf_int : Integrable f μ := by
      refine ⟨hf, ?_⟩
      rw [HasFiniteIntegral]
      have hnorm : ∀ ω, ‖f ω‖ₑ = ENNReal.ofReal (f ω) + ENNReal.ofReal (-f ω) := fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs]
        rcases le_total 0 (f ω) with h | h
        · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h), add_zero]
        · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
      simp_rw [hnorm]
      rw [lintegral_add_left' (f := fun ω ↦ ENNReal.ofReal (f ω))
        (ENNReal.measurable_ofReal.comp_aemeasurable hf.aemeasurable)]
      exact ENNReal.add_lt_top.mpr ⟨hpos_lt, lt_top_iff_ne_top.mpr hneg⟩
    have hex_int : Integrable (posExcess f r) μ := by
      refine ⟨(hf.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const, ?_⟩
      rw [HasFiniteIntegral]
      simp_rw [fun ω ↦ Real.eNorm_eq_ofReal (posExcess_nonneg f r ω)]
      exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top
    rw [erealExpectation_eq_integral hf_int, EReal.coe_le_coe_iff]
    have hint_ex : ∫ ω, posExcess f r ω ∂μ ≤ B := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (posExcess_nonneg f r))
        hex_int.aestronglyMeasurable]
      simpa [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    calc
      ∫ ω, f ω ∂μ
        ≤ ∫ ω, (r + posExcess f r ω) ∂μ :=
          integral_mono hf_int ((integrable_const r).add hex_int)
            (fun ω ↦ by rw [posExcess_apply]; linarith [le_max_left (f ω - r) 0])
      _ = r + ∫ ω, posExcess f r ω ∂μ := by
          rw [integral_add (integrable_const r) hex_int, integral_const, probReal_univ, one_smul]
      _ ≤ r + B := add_le_add_right hint_ex r

/-- **Global optimality upper bound**: every admissible stopping time `τ` with `1 ≤ τ` and finite
mean has extended renewal reward rate at most `reservationThreshold μ X₀ c / c`. -/
theorem renewalRewardRateEReal_le_reservationThreshold_div {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) X₀ μ μ) (hXpos : Integrable (fun ω ↦ max (X₀ ω) 0) μ)
    {c : ℝ} (hc : 0 < c) {τ : Ω → ℕ∞} (hτ : IsStoppingTime (seqNaturalFiltration X hX) τ)
    (hτ1 : ∀ ω, 1 ≤ τ ω) (hτfin : ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ < ⊤) :
    renewalRewardRateEReal μ X c τ ≤ ((reservationThreshold μ X₀ c / c : ℝ) : EReal) := by
  have hX₀ : AEStronglyMeasurable X₀ μ := (hident 0).aemeasurable_snd.aestronglyMeasurable
  set rStar := reservationThreshold μ X₀ c
  set T : ℝ := (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ).toReal
  have hEx_eq : expectedPosExcess μ X₀ rStar = rStar / c := by
    have hfix : c * expectedPosExcess μ X₀ rStar = rStar :=
      mul_expectedPosExcess_reservationThreshold hX₀ hXpos hc
    exact (eq_div_iff hc.ne').mpr (by linarith)
  have hEx_lint : ∫⁻ ω, ENNReal.ofReal (posExcess X₀ rStar ω) ∂μ =
      ENNReal.ofReal (rStar / c) := by
    rw [← hEx_eq, expectedPosExcess_def,
      ofReal_integral_eq_lintegral_ofReal (integrable_posExcess hX₀ hXpos rStar)
        (Eventually.of_forall (posExcess_nonneg X₀ rStar))]
  have hbound : ∫⁻ ω, ENNReal.ofReal (posExcess (stoppedReward X τ) rStar ω) ∂μ ≤
      ENNReal.ofReal (rStar / c * T) :=
    (lintegral_posExcess_stoppedReward_le hX hindep hident hτ hτ1 hτfin rStar).trans_eq <| by
      rw [hEx_lint, ← ENNReal.ofReal_toReal hτfin.ne,
        ← ENNReal.ofReal_mul (div_nonneg (reservationThreshold_nonneg hX₀ hXpos hc) hc.le)]
  have hE_le := erealExpectation_le_of_posExcess_bound
    (measurable_stoppedReward hX (measurable_enat_of_isStoppingTime hτ)).aestronglyMeasurable
    (mul_nonneg (div_nonneg (reservationThreshold_nonneg hX₀ hXpos hc) hc.le)
      ENNReal.toReal_nonneg) hbound
  have halg : rStar + rStar / c * T = (T + c) * (rStar / c) := by field_simp [hc.ne']; ring
  rw [renewalRewardRateEReal_def,
    EReal.div_le_iff_le_mul (EReal.coe_pos.mpr (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hc))
      (EReal.coe_ne_top _), ← EReal.coe_mul, ← halg]
  exact hE_le

/-- The extended renewal reward rate of `thresholdStoppingTime X r` equals
`rewardRateRatio μ X₀ c r` whenever `0 < μ.real {X₀ ≥ r}`. -/
theorem renewalRewardRateEReal_thresholdStoppingTime {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) X₀ μ μ) (hXpos : Integrable (fun ω ↦ max (X₀ ω) 0) μ)
    {c : ℝ} (hc : 0 < c) {r : ℝ} (hpos : 0 < μ.real {ω | r ≤ X₀ ω}) :
    renewalRewardRateEReal μ X c (thresholdStoppingTime X r) =
      ((rewardRateRatio μ X₀ c r : ℝ) : EReal) := by
  rw [renewalRewardRateEReal_def,
    erealExpectation_eq_integral
      (integrable_stoppedReward_thresholdStoppingTime hX hindep hident hXpos hpos),
    integral_stoppedReward_thresholdStoppingTime hX hindep hident hXpos hpos,
    toReal_lintegral_thresholdStoppingTime hX hindep hident r, ← EReal.coe_div, rewardRateRatio_def]
  congr 1
  have hp : μ.real {ω | r ≤ X₀ ω} ≠ 0 := hpos.ne'
  have hden : 1 + c * μ.real {ω | r ≤ X₀ ω} ≠ 0 := (one_add_mul_measureReal_pos _ hc).ne'
  field_simp [hp, hden]

/-- **Attainment of the optimal renewal reward rate**: when `0 < μ.real {0 ≤ X₀}` and `0 < c`,
stopping at `reservationThreshold μ X₀ c` attains `reservationThreshold μ X₀ c / c`. -/
theorem renewalRewardRateEReal_thresholdStoppingTime_reservationThreshold
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) X₀ μ μ) (hXpos : Integrable (fun ω ↦ max (X₀ ω) 0) μ)
    {c : ℝ} (hc : 0 < c) (hpos : 0 < μ.real {ω | 0 ≤ X₀ ω}) :
    renewalRewardRateEReal μ X c (thresholdStoppingTime X (reservationThreshold μ X₀ c)) =
      ((reservationThreshold μ X₀ c / c : ℝ) : EReal) := by
  have hX₀ : AEStronglyMeasurable X₀ μ := (hident 0).aemeasurable_snd.aestronglyMeasurable
  rw [renewalRewardRateEReal_thresholdStoppingTime hX hindep hident hXpos hc
    (measureReal_ge_reservationThreshold_pos hX₀ hXpos hc hpos),
    rewardRateRatio_reservationThreshold hX₀ hXpos hc]

end Prob

end GlobalOptimality

/-! ### Nontrivial non-vacuity and sharpness witnesses on `Bool` -/

section Witnesses

private noncomputable def fairCoinMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private instance : IsProbabilityMeasure fairCoinMeasure := by
  dsimp [fairCoinMeasure]; infer_instance

/-- Positive witness on `Bool` with the fair-coin measure: for `X b = if b then 2 else 0` and
`c = 1`, `reservationThreshold μ X 1 = 2 / 3 > 0`, `rewardRateRatio μ X 1 (2 / 3) = 2 / 3`, and
`0 < μ.real {2 / 3 ≤ X}`. -/
theorem exists_reservationThreshold_pos_bernoulli :
    ∃ (μ : Measure Bool) (X : Bool → ℝ),
      IsProbabilityMeasure μ ∧ X true ≠ X false ∧
      0 < μ.real {b | 0 ≤ X b} ∧
      reservationThreshold μ X 1 = 2 / 3 ∧
      0 < reservationThreshold μ X 1 ∧
      rewardRateRatio μ X 1 (reservationThreshold μ X 1) = 2 / 3 ∧
      0 < μ.real {b | reservationThreshold μ X 1 ≤ X b} := by
  let X : Bool → ℝ := fun b ↦ if b then 2 else 0
  have hX : AEStronglyMeasurable X fairCoinMeasure :=
    (Measurable.of_discrete (f := X)).aestronglyMeasurable
  have hXpos : Integrable (fun b ↦ max (X b) 0) fairCoinMeasure :=
    integrable_bernoulliMeasure _ _ _ _
  have hr : reservationThreshold fairCoinMeasure X 1 = 2 / 3 :=
    (reservationThreshold_eq_iff hX hXpos zero_lt_one (2 / 3)).2 <| by
      rw [reservationPotential_def, expectedPosExcess_def, fairCoinMeasure,
        integral_bernoulliMeasure]
      norm_num [posExcess_apply, X]
  have h0pos : 0 < fairCoinMeasure.real {b | 0 ≤ X b} := by
    have huniv : {b : Bool | 0 ≤ X b} = Set.univ := by ext b; cases b <;> simp [X]
    rw [huniv, probReal_univ]; exact zero_lt_one
  refine ⟨fairCoinMeasure, X, inferInstance, by simp [X], h0pos, hr, by linarith, ?_, ?_⟩
  · rw [rewardRateRatio_reservationThreshold hX hXpos zero_lt_one, hr, div_one]
  · exact measureReal_ge_reservationThreshold_pos hX hXpos zero_lt_one h0pos

/-- Sharpness witness on `Bool`: dropping `0 < μ.real {0 ≤ X}` breaks
`measureReal_ge_reservationThreshold_pos`; for `X b = if b then -1 else -2`, we have
`reservationThreshold μ X 1 = 0` and `μ.real {reservationThreshold μ X 1 ≤ X} = 0`. -/
theorem exists_measureReal_ge_reservationThreshold_eq_zero :
    ∃ (μ : Measure Bool) (X : Bool → ℝ),
      IsProbabilityMeasure μ ∧ X true ≠ X false ∧
      μ.real {b | 0 ≤ X b} = 0 ∧
      reservationThreshold μ X 1 = 0 ∧
      μ.real {b | reservationThreshold μ X 1 ≤ X b} = 0 := by
  let X : Bool → ℝ := fun b ↦ if b then -1 else -2
  have hX : AEStronglyMeasurable X fairCoinMeasure :=
    (Measurable.of_discrete (f := X)).aestronglyMeasurable
  have hXpos : Integrable (fun b ↦ max (X b) 0) fairCoinMeasure :=
    integrable_bernoulliMeasure _ _ _ _
  have hr : reservationThreshold fairCoinMeasure X 1 = 0 :=
    reservationThreshold_eq_zero_of_expectedPosExcess_zero_eq_zero hX hXpos zero_lt_one <| by
      rw [expectedPosExcess_def, fairCoinMeasure, integral_bernoulliMeasure]
      norm_num [posExcess_apply, X]
  have hemp : {b : Bool | 0 ≤ X b} = ∅ := by ext b; cases b <;> norm_num [X]
  refine ⟨fairCoinMeasure, X, inferInstance, by norm_num [X], ?_, hr, ?_⟩
  · simp [hemp]
  · simp [hr, hemp]

end Witnesses

end ProbabilityTheory

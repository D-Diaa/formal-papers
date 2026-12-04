module

public import PaperLib.Probability.Queueing.StationaryLindley
public import Mathlib.Probability.Moments.Basic

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Cramér–Lundberg Exponential Tail Asymptotics for Stationary Lindley Processes

This module develops the Cramér–Lundberg large-deviations theory for the stationary waiting-time
distribution $\pi_L = \mathrm{law}(M_\infty)$ of a negative-drift single-server Lindley process
$X_{n+1} = \max(0, X_n + Z_n)$ driven by i.i.d. increments $Z_n \sim \mu_Z$:

1. **Lundberg moment generating function and adjustment coefficient**:
   `ProbabilityTheory.lundbergMomentGen` ($\Lambda_{\mu_Z}(\theta) = \int e^{\theta z}\,\mu_Z(dz)$)
   and `ProbabilityTheory.lundbergExponent`
   ($\theta^* = \sup\{\theta \ge 0 : \Lambda_{\mu_Z}(\theta) \le 1\}$), together with strict
   positivity $\theta^* > 0$, the defining equation $\Lambda_{\mu_Z}(\theta^*) = 1$, and
   uniqueness among positive roots.
2. **Lundberg exponential upper bound**: via optional stopping of the exponential product
   martingale $\exp(\theta^* S_n)$ at the first passage above $q \ge 0$,
   $\pi_L((q, \infty)) \le e^{-\theta^* q}$ for all $q \ge 0$.
3. **Exponentially tilted measure and Cramér–Lundberg logarithmic tail asymptotic**: via the
   Esscher-tilted increment law $\tilde{\mu}_Z(dz) = e^{\theta^* z}\,\mu_Z(dz)$, positive tilted
   drift, Kolmogorov's strong law of large numbers, and overshoot-bounded first-passage
   change of measure, $\lim_{q \to \infty} q^{-1} \log \pi_L((q, \infty)) = -\theta^*$.
4. **Sharpness witness**: explicit computation $\theta^* = \log((1 - p)/p)$ for the asymmetric
   simple random walk $p\,\delta_1 + (1 - p)\,\delta_{-1}$ ($0 < p < 1/2$).

## Main declarations

* `ProbabilityTheory.lundbergMomentGen`, `ProbabilityTheory.lundbergExponent`,
  `ProbabilityTheory.lundbergExponent_pos`,
  `ProbabilityTheory.lundbergMomentGen_lundbergExponent_eq_one`,
  `ProbabilityTheory.eq_lundbergExponent_of_pos`.
* `ProbabilityTheory.lindleyStationaryMeasure_Ioi_le_exp_neg_mul`.
* `ProbabilityTheory.lundbergTiltedMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_lundbergTiltedMeasure`,
  `ProbabilityTheory.integrable_id_lundbergTiltedMeasure`,
  `ProbabilityTheory.integral_id_lundbergTiltedMeasure_pos`,
  `ProbabilityTheory.tendsto_log_lindleyStationaryMeasure_Ioi_div`.
* `ProbabilityTheory.bernoulliWalkIncrement`,
  `ProbabilityTheory.lundbergExponent_bernoulliWalkIncrement`,
  `ProbabilityTheory.tendsto_log_lindleyStationaryMeasure_bernoulliWalkIncrement`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Lundberg Moment Generating Function and Adjustment Coefficient -/

section LundbergExponent

/-- The increment moment generating function
$\Lambda_{\mu_Z}(\theta) = \int e^{\theta z}\,\mu_Z(dz)$ at parameter `θ`. -/
def lundbergMomentGen (μZ : Measure ℝ) (θ : ℝ) : ℝ :=
  ∫ z, Real.exp (θ * z) ∂μZ

/-- Function-level unfolding of `ProbabilityTheory.lundbergMomentGen`. -/
theorem lundbergMomentGen_def (μZ : Measure ℝ) :
    lundbergMomentGen μZ = fun θ ↦ ∫ z, Real.exp (θ * z) ∂μZ := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.lundbergMomentGen`. -/
@[simp, grind =]
theorem lundbergMomentGen_apply (μZ : Measure ℝ) (θ : ℝ) :
    lundbergMomentGen μZ θ = ∫ z, Real.exp (θ * z) ∂μZ := (rfl)

/-- Relation between `ProbabilityTheory.lundbergMomentGen` and `ProbabilityTheory.mgf`. -/
theorem lundbergMomentGen_eq_mgf (μZ : Measure ℝ) (θ : ℝ) :
    lundbergMomentGen μZ θ = mgf id μZ θ := (rfl)

/-- For any probability measure `μZ`, `lundbergMomentGen μZ 0 = 1`. -/
theorem lundbergMomentGen_zero (μZ : Measure ℝ) [IsProbabilityMeasure μZ] :
    lundbergMomentGen μZ 0 = 1 := by
  simp [lundbergMomentGen_apply]

/-- Unconditional nonnegativity of `ProbabilityTheory.lundbergMomentGen`. -/
theorem lundbergMomentGen_nonneg (μZ : Measure ℝ) (θ : ℝ) :
    0 ≤ lundbergMomentGen μZ θ :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- The Lundberg adjustment coefficient
$\theta^* = \sup\{\theta \ge 0 : \Lambda_{\mu_Z}(\theta) \le 1\}$. -/
def lundbergExponent (μZ : Measure ℝ) : ℝ :=
  sSup {θ : ℝ | 0 ≤ θ ∧ lundbergMomentGen μZ θ ≤ 1}

/-- Definitional unfolding of `ProbabilityTheory.lundbergExponent`. -/
theorem lundbergExponent_def (μZ : Measure ℝ) :
    lundbergExponent μZ = sSup {θ : ℝ | 0 ≤ θ ∧ lundbergMomentGen μZ θ ≤ 1} := (rfl)

/-- Unconditional nonnegativity of `ProbabilityTheory.lundbergExponent`. -/
theorem lundbergExponent_nonneg (μZ : Measure ℝ) :
    0 ≤ lundbergExponent μZ := by
  by_cases hne : ({θ : ℝ | 0 ≤ θ ∧ lundbergMomentGen μZ θ ≤ 1}).Nonempty
  · by_cases hbdd : BddAbove {θ : ℝ | 0 ≤ θ ∧ lundbergMomentGen μZ θ ≤ 1}
    · obtain ⟨θ, hθ⟩ := hne
      exact hθ.1.trans (le_csSup hbdd hθ)
    · rw [lundbergExponent_def, Real.sSup_of_not_bddAbove hbdd]
  · rw [lundbergExponent_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

private lemma exp_convex_comb_le {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.exp (a * x + b * y) ≤ a * Real.exp x + b * Real.exp y := by
  set m := a * x + b * y
  have hx := Real.add_one_le_exp (x - m)
  have hy := Real.add_one_le_exp (y - m)
  have hcomb : 1 ≤ a * Real.exp (x - m) + b * Real.exp (y - m) := by
    have h1 : a * (x - m + 1) + b * (y - m + 1) = 1 := by
      calc a * (x - m + 1) + b * (y - m + 1)
          = (a * x + b * y) - (a + b) * m + (a + b) := by ring
        _ = m - 1 * m + 1 := by rw [hab]
        _ = 1 := by ring
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos m).le
  calc Real.exp m
      = Real.exp m * 1 := (mul_one _).symm
    _ ≤ Real.exp m * (a * Real.exp (x - m) + b * Real.exp (y - m)) := hmul
    _ = a * (Real.exp m * Real.exp (x - m)) + b * (Real.exp m * Real.exp (y - m)) := by ring
    _ = a * Real.exp x + b * Real.exp y := by
        rw [← Real.exp_add, ← Real.exp_add, add_sub_cancel, add_sub_cancel]

private lemma integrable_exp_mul_of_ae_le {μZ : Measure ℝ} [IsFiniteMeasure μZ]
    {B : ℝ} (hbdd : ∀ᵐ z ∂μZ, z ≤ B) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun z ↦ Real.exp (θ * z)) μZ := by
  refine Integrable.mono' (integrable_const (Real.exp (θ * B)))
    (measurable_const.mul measurable_id).exp.aestronglyMeasurable ?_
  filter_upwards [hbdd] with z hz
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz hθ)

private lemma integrable_mul_exp_of_ae_le {μZ : Measure ℝ} [IsFiniteMeasure μZ]
    (hint : Integrable id μZ) {B : ℝ} (hB : 0 < B) (hbdd : ∀ᵐ z ∂μZ, z ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun z ↦ z * Real.exp (θ * z)) μZ := by
  refine Integrable.mono' (hint.norm.add (integrable_const (B * Real.exp (θ * B))))
    (measurable_id.mul (measurable_const.mul measurable_id).exp).aestronglyMeasurable ?_
  filter_upwards [hbdd] with z hz
  simp only [Pi.add_apply, id_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  rcases le_total 0 z with hz0 | hz0
  · rw [abs_of_nonneg hz0]
    have hmul : z * Real.exp (θ * z) ≤ B * Real.exp (θ * B) :=
      mul_le_mul hz (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz hθ))
        (Real.exp_pos _).le hB.le
    linarith [abs_nonneg z]
  · have hexp : Real.exp (θ * z) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ hz0)
    have hmul : |z| * Real.exp (θ * z) ≤ |z| * 1 :=
      mul_le_mul_of_nonneg_left hexp (abs_nonneg z)
    have hconst : 0 ≤ B * Real.exp (θ * B) := by positivity
    linarith

private lemma convexOn_lundbergMomentGen {μZ : Measure ℝ} [IsFiniteMeasure μZ]
    {B : ℝ} (hbdd : ∀ᵐ z ∂μZ, z ≤ B) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (lundbergMomentGen μZ) := by
  refine ⟨convex_Ici 0, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab ↦ ?_⟩
  have hθ : 0 ≤ a * θ₁ + b * θ₂ := add_nonneg (mul_nonneg ha hθ₁) (mul_nonneg hb hθ₂)
  simp only [lundbergMomentGen_apply, smul_eq_mul]
  calc ∫ z, Real.exp ((a * θ₁ + b * θ₂) * z) ∂μZ
      ≤ ∫ z, (a * Real.exp (θ₁ * z) + b * Real.exp (θ₂ * z)) ∂μZ := by
        refine integral_mono (integrable_exp_mul_of_ae_le hbdd hθ)
          ((integrable_exp_mul_of_ae_le hbdd hθ₁).const_mul a |>.add
            ((integrable_exp_mul_of_ae_le hbdd hθ₂).const_mul b)) fun z ↦ ?_
        have hconv := exp_convex_comb_le (x := θ₁ * z) (y := θ₂ * z) ha hb hab
        simpa only [add_mul, mul_assoc] using hconv
    _ = a * ∫ z, Real.exp (θ₁ * z) ∂μZ + b * ∫ z, Real.exp (θ₂ * z) ∂μZ := by
        rw [integral_add ((integrable_exp_mul_of_ae_le hbdd hθ₁).const_mul a)
          ((integrable_exp_mul_of_ae_le hbdd hθ₂).const_mul b),
          integral_const_mul, integral_const_mul]

private lemma continuousOn_lundbergMomentGen {μZ : Measure ℝ} [IsFiniteMeasure μZ]
    {B : ℝ} (hbdd : ∀ᵐ z ∂μZ, z ≤ B) :
    ContinuousOn (lundbergMomentGen μZ) (Set.Ici (0 : ℝ)) := by
  intro θ₀ hθ₀
  have hlt : θ₀ < θ₀ + 1 := by linarith
  have hsub : Set.Icc (0 : ℝ) (θ₀ + 1) ∈ 𝓝[Set.Ici (0 : ℝ)] θ₀ :=
    mem_nhdsWithin.mpr ⟨Set.Iio (θ₀ + 1), isOpen_Iio, hlt,
      fun θ ⟨h1, h2⟩ ↦ ⟨h2, le_of_lt h1⟩⟩
  have hcont : ContinuousOn (lundbergMomentGen μZ) (Set.Icc (0 : ℝ) (θ₀ + 1)) := by
    refine continuousOn_of_dominated
      (bound := fun _ ↦ max 1 (Real.exp ((θ₀ + 1) * B)))
      (fun θ _ ↦ (measurable_const.mul measurable_id).exp.aestronglyMeasurable)
      (fun θ hθ ↦ ?_) (integrable_const _)
      (ae_of_all _ fun z ↦
        (Real.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn)
    filter_upwards [hbdd] with z hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases le_total 0 z with hz0 | hz0
    · exact (Real.exp_le_exp.mpr
        (mul_le_mul hθ.2 hz hz0 (by linarith [hθ.1, hθ.2]))).trans (le_max_right _ _)
    · exact (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos hθ.1 hz0)).trans (le_max_left _ _)
  exact (hcont θ₀ ⟨hθ₀, le_of_lt hlt⟩).mono_of_mem_nhdsWithin hsub

private lemma exists_pos_lundbergMomentGen_lt_one {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (hbdd : ∃ B > 0, ∀ᵐ z ∂μZ, z ≤ B) :
    ∃ θ > 0, lundbergMomentGen μZ θ < 1 := by
  obtain ⟨B, hB, hbdd⟩ := hbdd
  let u : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
  have hu_pos (n : ℕ) : 0 < u n := by positivity
  have hu_le_one (n : ℕ) : u n ≤ 1 := inv_le_one_of_one_le₀ (by norm_cast; omega)
  have hu_tendsto : Tendsto u atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (by
      simpa using tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  let F : ℕ → ℝ → ℝ := fun n z ↦ (Real.exp (u n * z) - 1) / u n
  have hmeasF (n : ℕ) : AEStronglyMeasurable (F n) μZ :=
    (((measurable_const.mul measurable_id).exp.sub measurable_const).div_const
      _).aestronglyMeasurable
  have hF_tendsto : Tendsto (fun n ↦ ∫ z, F n z ∂μZ) atTop (𝓝 (∫ z, z ∂μZ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖z‖ + Real.exp B)
      (Eventually.of_forall hmeasF)
      (Eventually.of_forall fun n ↦ ?_) (hint.norm.add (integrable_const _))
      (ae_of_all _ fun z ↦ ?_)
    · filter_upwards [hbdd] with z hz
      simp only [F, Real.norm_eq_abs, abs_div, abs_of_pos (hu_pos n)]
      rw [div_le_iff₀ (hu_pos n)]
      rcases le_total 0 z with hz0 | hz0
      · have hge : 0 ≤ Real.exp (u n * z) - 1 :=
          sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (hu_pos n).le hz0))
        rw [abs_of_nonneg hge]
        have hconv := exp_convex_comb_le (x := (0 : ℝ)) (y := z)
          (sub_nonneg.mpr (hu_le_one n)) (hu_pos n).le (sub_add_cancel 1 (u n))
        simp only [mul_zero, Real.exp_zero, mul_one, zero_add] at hconv
        have hexpB : Real.exp z ≤ Real.exp B := Real.exp_le_exp.mpr hz
        have h1 : 1 ≤ Real.exp B := Real.one_le_exp hB.le
        nlinarith [abs_nonneg z, hu_pos n]
      · have hlt1 : Real.exp (u n * z) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (hu_pos n).le hz0)
        rw [abs_of_nonpos (sub_nonpos.mpr hlt1), neg_sub]
        have h1 := Real.add_one_le_exp (u n * z)
        have habs : |z| = -z := abs_of_nonpos hz0
        have hposB : 0 ≤ Real.exp B := (Real.exp_pos B).le
        nlinarith [hu_pos n]
    · have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (t * z)) z 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const z).exp
      have hsl := hderiv.tendsto_slope_zero
      have hcomp := hsl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hu_tendsto (Eventually.of_forall fun n ↦ ne_of_gt (hu_pos n)))
      refine hcomp.congr fun n ↦ ?_
      simp [F, div_eq_inv_mul]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hF_tendsto.eventually (eventually_lt_nhds hneg))
  refine ⟨u N, hu_pos N, ?_⟩
  have hFN : (∫ z, F N z ∂μZ) < 0 := hN N le_rfl
  simp only [F] at hFN
  rw [integral_div, integral_sub (integrable_exp_mul_of_ae_le hbdd (hu_pos N).le)
    (integrable_const _)] at hFN
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hFN
  have hlt : (lundbergMomentGen μZ (u N) - 1) / u N < 0 := hFN
  rw [div_lt_iff₀ (hu_pos N), zero_mul] at hlt
  linarith

private lemma tendsto_lundbergMomentGen_atTop {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hbdd : ∃ B > 0, ∀ᵐ z ∂μZ, z ≤ B) (hpos : 0 < μZ (Set.Ioi 0)) :
    Tendsto (lundbergMomentGen μZ) atTop atTop := by
  obtain ⟨B, _, hbdd⟩ := hbdd
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 0 < μZ (Set.Ioi (((k + 1 : ℕ) : ℝ)⁻¹)) := by
    by_contra! hall
    refine hpos.ne' ?_
    rw [show Set.Ioi (0 : ℝ) = ⋃ k : ℕ, Set.Ioi (((k + 1 : ℕ) : ℝ)⁻¹) by
      ext z
      simp only [Set.mem_Ioi, Set.mem_iUnion]
      refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ lt_trans (by positivity) hk⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hz
      rw [one_div] at hk
      exact ⟨k, by push_cast at hk ⊢; exact hk⟩,
      measure_iUnion_null_iff]
    exact fun k ↦ le_antisymm (hall k) zero_le
  set δ : ℝ := (((k + 1 : ℕ) : ℝ)⁻¹)
  have hδ : 0 < δ := by positivity
  have hreal_pos : 0 < μZ.real (Set.Ioi δ) := ENNReal.toReal_pos hk.ne' (measure_ne_top _ _)
  refine tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono fun θ hθ ↦ ?_)
    ((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hδ)).atTop_mul_const hreal_pos)
  have hint_exp := integrable_exp_mul_of_ae_le hbdd hθ
  calc Real.exp (θ * δ) * μZ.real (Set.Ioi δ)
      = ∫ _ in Set.Ioi δ, Real.exp (θ * δ) ∂μZ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ z in Set.Ioi δ, Real.exp (θ * z) ∂μZ :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
          hint_exp.integrableOn measurableSet_Ioi fun z hz ↦
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hz) hθ)
    _ ≤ lundbergMomentGen μZ θ :=
        setIntegral_le_integral hint_exp (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)

private lemma bddAbove_lundbergSet {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hbdd : ∃ B > 0, ∀ᵐ z ∂μZ, z ≤ B) (hpos : 0 < μZ (Set.Ioi 0)) :
    BddAbove {θ : ℝ | 0 ≤ θ ∧ lundbergMomentGen μZ θ ≤ 1} := by
  obtain ⟨Θ, hΘ⟩ := eventually_atTop.mp
    ((tendsto_lundbergMomentGen_atTop hbdd hpos).eventually (eventually_gt_atTop (1 : ℝ)))
  refine ⟨max Θ 1, fun θ hθ ↦ ?_⟩
  by_contra! hgt
  have hΘ_pos : 0 < max Θ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlt1 : 1 < lundbergMomentGen μZ (max Θ 1) := hΘ (max Θ 1) (le_max_left _ _)
  rcases hbdd with ⟨_, _, hbdd'⟩
  have hconv := (convexOn_lundbergMomentGen hbdd').2
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hθ.1)
    (sub_nonneg.mpr (div_le_one_of_le₀ hgt.le (by linarith)))
    (div_nonneg hΘ_pos.le (by linarith)) (sub_add_cancel 1 _)
  have hlin : (1 - max Θ 1 / θ) * (0 : ℝ) + max Θ 1 / θ * θ = max Θ 1 := by
    rw [mul_zero, zero_add, div_mul_cancel₀ _ (by linarith)]
  rw [smul_eq_mul, smul_eq_mul, hlin, lundbergMomentGen_zero] at hconv
  simp only [smul_eq_mul] at hconv
  have hdiv_pos : 0 < max Θ 1 / θ := div_pos hΘ_pos (by linarith)
  nlinarith [hθ.2]

/-- **Strict positivity of the Lundberg adjustment coefficient**: under negative drift,
essential upper boundedness, and positive upper-tail mass, `0 < lundbergExponent μZ`. -/
theorem lundbergExponent_pos {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (hbdd : ∃ B > 0, ∀ᵐ z ∂μZ, z ≤ B) (hpos : 0 < μZ (Set.Ioi 0)) :
    0 < lundbergExponent μZ := by
  obtain ⟨θ₁, hθ₁_pos, hθ₁_lt⟩ := exists_pos_lundbergMomentGen_lt_one hint hneg hbdd
  exact hθ₁_pos.trans_le (le_csSup (bddAbove_lundbergSet hbdd hpos) ⟨hθ₁_pos.le, hθ₁_lt.le⟩)

/-- **Defining root equation for the Lundberg exponent**:
`lundbergMomentGen μZ (lundbergExponent μZ) = 1`. -/
theorem lundbergMomentGen_lundbergExponent_eq_one {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (hbdd : ∃ B > 0, ∀ᵐ z ∂μZ, z ≤ B) (hpos : 0 < μZ (Set.Ioi 0)) :
    lundbergMomentGen μZ (lundbergExponent μZ) = 1 := by
  set θs := lundbergExponent μZ
  have hθs_pos : 0 < θs := lundbergExponent_pos hint hneg hbdd hpos
  have hS_bdd : BddAbove {θ : ℝ | 0 ≤ θ ∧ lundbergMomentGen μZ θ ≤ 1} :=
    bddAbove_lundbergSet hbdd hpos
  rcases hbdd with ⟨_, _, hbdd'⟩
  have hcont := continuousOn_lundbergMomentGen hbdd'
  have hle_one : lundbergMomentGen μZ θs ≤ 1 := by
    let u : ℕ → ℝ := fun n ↦ θs * ((n : ℝ) / ((n + 1 : ℕ) : ℝ))
    have hu_lt (n : ℕ) : u n < θs :=
      mul_lt_of_lt_one_right hθs_pos ((div_lt_one (by positivity)).mpr (by norm_cast; omega))
    have hu_nonneg (n : ℕ) : 0 ≤ u n := by positivity
    have hu_tendsto : Tendsto u atTop (𝓝 θs) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        have heq : (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) =
            fun n : ℕ ↦ 1 - ((n + 1 : ℕ) : ℝ)⁻¹ := by
          ext n; field_simp; push_cast; ring
        rw [heq]
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp (by
            simpa using tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      change Tendsto (fun n : ℕ ↦ θs * ((n : ℝ) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 θs)
      simpa using (tendsto_const_nhds (x := θs)).mul hdiv
    refine le_of_tendsto ((hcont θs (Set.mem_Ici.mpr hθs_pos.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tendsto
        (Eventually.of_forall fun n ↦ Set.mem_Ici.mpr (hu_nonneg n))))
      (Eventually.of_forall fun n ↦ ?_)
    obtain ⟨θ', hθ'S, hlt'⟩ := exists_lt_of_lt_csSup
      (s := {θ : ℝ | 0 ≤ θ ∧ lundbergMomentGen μZ θ ≤ 1}) ⟨(0 : ℝ), ⟨le_rfl, by simp⟩⟩ (hu_lt n)
    have hθ'_pos : 0 < θ' := lt_of_le_of_lt (hu_nonneg n) hlt'
    have hconv := (convexOn_lundbergMomentGen hbdd').2
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hθ'S.1)
      (sub_nonneg.mpr (div_le_one_of_le₀ hlt'.le hθ'_pos.le))
      (div_nonneg (hu_nonneg n) hθ'_pos.le) (sub_add_cancel 1 _)
    have hlin : (1 - u n / θ') * (0 : ℝ) + u n / θ' * θ' = u n := by
      rw [mul_zero, zero_add, div_mul_cancel₀ _ hθ'_pos.ne']
    rw [smul_eq_mul, smul_eq_mul, hlin, lundbergMomentGen_zero] at hconv
    simp only [Function.comp_apply, smul_eq_mul] at *
    have hdiv_nonneg : 0 ≤ u n / θ' := div_nonneg (hu_nonneg n) hθ'_pos.le
    nlinarith [hθ'S.2]
  have hge_one : 1 ≤ lundbergMomentGen μZ θs := by
    let v : ℕ → ℝ := fun n ↦ θs + ((n + 1 : ℕ) : ℝ)⁻¹
    have hv_gt (n : ℕ) : θs < v n := lt_add_of_pos_right _ (by positivity)
    have hv_pos (n : ℕ) : 0 < v n := lt_trans hθs_pos (hv_gt n)
    have hv_tendsto : Tendsto v atTop (𝓝 θs) := by
      simpa using (tendsto_const_nhds (x := θs)).add
        (tendsto_inv_atTop_zero.comp (by
          simpa using tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    refine ge_of_tendsto ((hcont θs (Set.mem_Ici.mpr hθs_pos.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_tendsto
        (Eventually.of_forall fun n ↦ Set.mem_Ici.mpr (le_of_lt (hv_pos n)))))
      (Eventually.of_forall fun n ↦ ?_)
    by_contra! hlt
    exact not_le_of_gt (hv_gt n) (le_csSup hS_bdd ⟨le_of_lt (hv_pos n), hlt.le⟩)
  exact le_antisymm hle_one hge_one

/-- **Uniqueness of the positive Lundberg root**: if `θ > 0` solves `lundbergMomentGen μZ θ = 1`,
then `θ = lundbergExponent μZ`. -/
theorem eq_lundbergExponent_of_pos {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (hbdd : ∃ B > 0, ∀ᵐ z ∂μZ, z ≤ B) (hpos : 0 < μZ (Set.Ioi 0))
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_eq : lundbergMomentGen μZ θ = 1) :
    θ = lundbergExponent μZ := by
  set θs := lundbergExponent μZ
  have hθs_eq : lundbergMomentGen μZ θs = 1 :=
    lundbergMomentGen_lundbergExponent_eq_one hint hneg hbdd hpos
  obtain ⟨θ₁, hθ₁_pos, hθ₁_lt⟩ := exists_pos_lundbergMomentGen_lt_one hint hneg hbdd
  have hθ₁_le_θs : θ₁ ≤ θs :=
    le_csSup (bddAbove_lundbergSet hbdd hpos) ⟨hθ₁_pos.le, hθ₁_lt.le⟩
  have hθ₁_lt_θs : θ₁ < θs :=
    lt_of_le_of_ne hθ₁_le_θs fun h ↦ by rw [← h] at hθs_eq; linarith
  rcases hbdd with ⟨B, hB, hbdd'⟩
  have hconv := convexOn_lundbergMomentGen hbdd'
  rcases lt_trichotomy θ θs with hlt | rfl | hgt
  · exfalso
    rcases le_total θ θ₁ with h1 | h2
    · have hc := hconv.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hθ₁_pos.le)
        (sub_nonneg.mpr (div_le_one_of_le₀ h1 hθ₁_pos.le))
        (div_nonneg hθ_pos.le hθ₁_pos.le) (sub_add_cancel 1 _)
      have hlin : (1 - θ / θ₁) * (0 : ℝ) + θ / θ₁ * θ₁ = θ := by
        rw [mul_zero, zero_add, div_mul_cancel₀ _ hθ₁_pos.ne']
      rw [smul_eq_mul, smul_eq_mul, hlin, lundbergMomentGen_zero, hθ_eq] at hc
      simp only [smul_eq_mul] at hc
      have hdiv_pos : 0 < θ / θ₁ := div_pos hθ_pos hθ₁_pos
      nlinarith
    · have hθ₁_lt_θ : θ₁ < θ := lt_of_le_of_ne h2 fun h ↦ by rw [← h] at hθ_eq; linarith
      let α := (θs - θ) / (θs - θ₁)
      have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
      have hα_lt : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hc := hconv.2 (x := θ₁) (y := θs)
        (Set.mem_Ici.mpr hθ₁_pos.le) (Set.mem_Ici.mpr (by linarith))
        hα_pos.le (sub_nonneg.mpr hα_lt.le) (add_sub_cancel α 1)
      have hlin : α * θ₁ + (1 - α) * θs = θ := by
        simp only [α]; field_simp; ring
      rw [smul_eq_mul, smul_eq_mul, hlin, hθ_eq, hθs_eq] at hc
      simp only [smul_eq_mul] at hc
      nlinarith
  · rfl
  · exfalso
    have hmem : θ ∈ {t : ℝ | 0 ≤ t ∧ lundbergMomentGen μZ t ≤ 1} := ⟨hθ_pos.le, hθ_eq.le⟩
    exact not_le_of_gt hgt (le_csSup (bddAbove_lundbergSet ⟨B, hB, hbdd'⟩ hpos) hmem)

end LundbergExponent

/-! ### 2. Lundberg Exponential Upper Bound -/

section LundbergUpperBound

private def hitBy (q : ℝ) (n : ℕ) (ω : WalkStepSpace) : Prop :=
  ∃ k ≤ n, q < walkPartialSum k ω

private lemma measurableSet_hitBy (q : ℝ) (n : ℕ) :
    MeasurableSet {ω : WalkStepSpace | hitBy q n ω} := by
  rw [show {ω : WalkStepSpace | hitBy q n ω} =
      ⋃ k ∈ Finset.range (n + 1), {ω | q < walkPartialSum k ω} by
    ext ω; simp [hitBy]]
  exact Finset.measurableSet_biUnion _ fun k _ ↦
    measurableSet_lt measurable_const (measurable_walkPartialSum k)

private def stoppedExp (θ q : ℝ) : ℕ → WalkStepSpace → ℝ
  | 0, _ => 1
  | n + 1, ω => by
      classical
      exact if hitBy q n ω then stoppedExp θ q n ω
        else stoppedExp θ q n ω * Real.exp (θ * ω n)

private lemma stoppedExp_nonneg (θ q : ℝ) (n : ℕ) (ω : WalkStepSpace) :
    0 ≤ stoppedExp θ q n ω := by
  induction n with
  | zero => simp [stoppedExp]
  | succ n ih =>
    simp only [stoppedExp]
    split_ifs
    · exact ih
    · exact mul_nonneg ih (Real.exp_pos _).le

private lemma measurable_stoppedExp (θ q : ℝ) (n : ℕ) :
    Measurable (stoppedExp θ q n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [stoppedExp]
    exact Measurable.ite (measurableSet_hitBy q n) ih
      (ih.mul (measurable_const.mul (measurable_pi_apply n)).exp)

private lemma stoppedExp_eq_exp_of_not_hitBy {θ q : ℝ} {n : ℕ} {ω : WalkStepSpace}
    (h : ¬ hitBy q n ω) :
    stoppedExp θ q n ω = Real.exp (θ * walkPartialSum n ω) := by
  classical
  induction n with
  | zero => simp [stoppedExp]
  | succ n ih =>
    have hn : ¬ hitBy q n ω := fun ⟨k, hk, hq⟩ ↦ h ⟨k, Nat.le_succ_of_le hk, hq⟩
    simp only [stoppedExp, ite_eq_right_iff.mpr fun h' ↦ absurd h' hn,
      ih hn, walkPartialSum_succ, mul_add, Real.exp_add]

private lemma exists_le_and_stoppedExp_eq_of_hitBy {θ q : ℝ} {n : ℕ} {ω : WalkStepSpace}
    (h : hitBy q n ω) :
    ∃ k ≤ n, q < walkPartialSum k ω ∧ stoppedExp θ q n ω = Real.exp (θ * walkPartialSum k ω) := by
  classical
  induction n with
  | zero =>
    obtain ⟨k, hk0, hq⟩ := h
    interval_cases k
    exact ⟨0, le_rfl, hq, by simp [stoppedExp]⟩
  | succ n ih =>
    by_cases hn : hitBy q n ω
    · obtain ⟨k, hkn, hq, heq⟩ := ih hn
      exact ⟨k, Nat.le_succ_of_le hkn, hq, by simp [stoppedExp, hn, heq]⟩
    · obtain ⟨k, hkn1, hq⟩ := h
      have hkeq : k = n + 1 := by
        by_contra hne
        exact hn ⟨k, by omega, hq⟩
      subst hkeq
      refine ⟨n + 1, le_rfl, hq, ?_⟩
      simp only [stoppedExp, ite_eq_right_iff.mpr fun h' ↦ absurd h' hn,
        stoppedExp_eq_exp_of_not_hitBy hn, walkPartialSum_succ, mul_add, Real.exp_add]

private lemma walkPartialSum_prefix_congr {n k : ℕ} (hkn : k ≤ n) (ω₁ ω₂ : WalkStepSpace)
    (h : ∀ i < n, ω₁ i = ω₂ i) :
    walkPartialSum k ω₁ = walkPartialSum k ω₂ := by
  simp only [walkPartialSum_def]
  exact Finset.sum_congr rfl fun i hi ↦ h i (lt_of_lt_of_le (Finset.mem_range.mp hi) hkn)

private lemma stoppedExp_prefix_congr (θ q : ℝ) (n : ℕ) (ω₁ ω₂ : WalkStepSpace)
    (h : ∀ i < n, ω₁ i = ω₂ i) :
    stoppedExp θ q n ω₁ = stoppedExp θ q n ω₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h' : ∀ i < n, ω₁ i = ω₂ i := fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    have hhit : hitBy q n ω₁ ↔ hitBy q n ω₂ :=
      exists_congr fun k ↦ and_congr_right fun hk ↦ by
        rw [walkPartialSum_prefix_congr hk ω₁ ω₂ h']
    by_cases h1 : hitBy q n ω₁
    · have h2 : hitBy q n ω₂ := hhit.mp h1
      simp [stoppedExp, h1, h2, ih h']
    · have h2 : ¬ hitBy q n ω₂ := hhit.not.mp h1
      simp [stoppedExp, h1, h2, ih h', h n (Nat.lt_succ_self n)]

private lemma integral_stoppedExp_eq_one {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    {θ q : ℝ} (hint_exp : Integrable (fun z ↦ Real.exp (θ * z)) μZ)
    (hmgf : lundbergMomentGen μZ θ = 1) (n : ℕ) :
    Integrable (stoppedExp θ q n) (walkStepLaw μZ) ∧
      ∫ ω, stoppedExp θ q n ω ∂(walkStepLaw μZ) = 1 := by
  induction n with
  | zero =>
    refine ⟨integrable_const 1, ?_⟩
    simp [stoppedExp]
  | succ n ih =>
    obtain ⟨hint_n, hint_eq_n⟩ := ih
    let E := {ω : WalkStepSpace | hitBy q n ω}
    have hE_meas : MeasurableSet E := measurableSet_hitBy q n
    let f : WalkStepSpace → ℝ := Eᶜ.indicator (stoppedExp θ q n)
    let g : WalkStepSpace → ℝ := fun ω ↦ Real.exp (θ * ω n)
    have hf_int : Integrable f (walkStepLaw μZ) := hint_n.indicator hE_meas.compl
    have hlaw_n := hasLaw_eval_walkStepLaw μZ n
    have hg_int : Integrable g (walkStepLaw μZ) :=
      (integrable_map_measure (measurable_const.mul measurable_id).exp.aestronglyMeasurable
        hlaw_n.aemeasurable).mp (by rwa [hlaw_n.map_eq])
    have hg_eq : ∫ ω, g ω ∂(walkStepLaw μZ) = 1 := by
      have hm : ∫ ω, g ω ∂(walkStepLaw μZ) = ∫ z, Real.exp (θ * z) ∂((walkStepLaw μZ).map (· n)) :=
        (integral_map hlaw_n.aemeasurable
          (measurable_const.mul measurable_id).exp.aestronglyMeasurable).symm
      rw [hm, hlaw_n.map_eq]
      exact hmgf
    have hindep_fg : IndepFun f g (walkStepLaw μZ) := by
      have hindep_coord : iIndepFun (fun k (ω : WalkStepSpace) ↦ ω k) (walkStepLaw μZ) := by
        rw [walkStepLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id
      have hset := hindep_coord.indepFun_set (Set.Iio n) {n}
        (Set.disjoint_singleton_right.2 (by simp)) measurable_pi_apply
      let ext : (∀ _ : Set.Iio n, ℝ) → WalkStepSpace := fun u j ↦
        if hj : j < n then u ⟨j, hj⟩ else 0
      have hext_meas : Measurable ext := measurable_pi_iff.mpr fun j ↦ by
        by_cases hj : j < n
        · simp only [ext, hj, ↓reduceDIte]; exact measurable_pi_apply _
        · simp only [ext, hj, ↓reduceDIte]; exact measurable_const
      have hf_comp : f = (f ∘ ext) ∘ (fun ω (i : Set.Iio n) ↦ ω i) := by
        ext ω
        simp only [f, Function.comp_apply]
        have hcongr : ∀ i < n, ext (fun j : Set.Iio n ↦ ω j) i = ω i := by
          intro i hi; simp [ext, hi]
        have hhit : hitBy q n (ext (fun j : Set.Iio n ↦ ω j)) ↔ hitBy q n ω :=
          exists_congr fun k ↦ and_congr_right fun hk ↦ by
            rw [walkPartialSum_prefix_congr hk _ _ hcongr]
        by_cases hmem : hitBy q n ω
        · have h1 : ext (fun j : Set.Iio n ↦ ω j) ∉ Eᶜ := by simp [E, hhit.mpr hmem]
          have h2 : ω ∉ Eᶜ := by simp [E, hmem]
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
        · have h1 : ext (fun j : Set.Iio n ↦ ω j) ∈ Eᶜ := by simp [E, hhit.not.mpr hmem]
          have h2 : ω ∈ Eᶜ := by simp [E, hmem]
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
          exact stoppedExp_prefix_congr θ q n _ _ fun i hi ↦ (hcongr i hi).symm
      have hg_comp : g = (fun v : ∀ _ : ({n} : Set ℕ), ℝ ↦ Real.exp (θ * v ⟨n, rfl⟩)) ∘
          (fun ω (i : ({n} : Set ℕ)) ↦ ω i) := rfl
      rw [hf_comp, hg_comp]
      exact hset.comp ((measurable_stoppedExp θ q n).indicator hE_meas.compl |>.comp hext_meas)
        (measurable_const.mul (measurable_pi_apply (⟨n, rfl⟩ : ({n} : Set ℕ)))).exp
    have hsplit : stoppedExp θ q (n + 1) = E.indicator (stoppedExp θ q n) + f * g := by
      ext ω
      simp only [stoppedExp, Pi.add_apply, Pi.mul_apply, f, g]
      by_cases hmem : hitBy q n ω
      · simp [E, hmem]
      · simp [E, hmem]
    have hbilin := hindep_fg.integral_bilin hf_int hg_int (ContinuousLinearMap.mul ℝ ℝ)
    simp only [ContinuousLinearMap.mul_apply'] at hbilin
    refine ⟨?_, ?_⟩
    · rw [hsplit]
      exact (hint_n.indicator hE_meas).add (hindep_fg.integrable_mul hf_int hg_int)
    · rw [hsplit]
      change ∫ ω, (E.indicator (stoppedExp θ q n) ω + (f * g) ω) ∂(walkStepLaw μZ) = 1
      rw [integral_add (hint_n.indicator hE_meas) (hindep_fg.integrable_mul hf_int hg_int)]
      simp only [Pi.mul_apply]
      rw [hbilin, hg_eq, mul_one, ← integral_add (hint_n.indicator hE_meas) hf_int]
      have hsum_ind (ω : WalkStepSpace) :
          E.indicator (stoppedExp θ q n) ω + f ω = stoppedExp θ q n ω :=
        congrFun (Set.indicator_self_add_compl E (stoppedExp θ q n)) ω
      simp_rw [hsum_ind]
      exact hint_eq_n

/-- **Lundberg exponential upper bound**: for any negative-drift increment law with an
essential upper bound and positive upper-tail mass, the stationary Lindley waiting-time
tail satisfies $\pi_L((q, \infty)) \le e^{-\theta^* q}$ for all $q \in \mathbb{R}$. -/
theorem lindleyStationaryMeasure_Ioi_le_exp_neg_mul {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (hbdd : ∃ B > 0, ∀ᵐ z ∂μZ, z ≤ B) (hpos : 0 < μZ (Set.Ioi 0)) (q : ℝ) :
    (lindleyStationaryMeasure μZ).real (Set.Ioi q) ≤ Real.exp (-lundbergExponent μZ * q) := by
  set θs := lundbergExponent μZ
  have hθs_pos : 0 < θs := lundbergExponent_pos hint hneg hbdd hpos
  have hθs_eq : lundbergMomentGen μZ θs = 1 :=
    lundbergMomentGen_lundbergExponent_eq_one hint hneg hbdd hpos
  obtain ⟨B, _, hbdd'⟩ := hbdd
  have hint_exp := integrable_exp_mul_of_ae_le hbdd' hθs_pos.le
  have hfin (N : ℕ) :
      (walkStepLaw μZ).real {ω | hitBy q N ω} ≤ Real.exp (-θs * q) := by
    obtain ⟨hint_N, hint_eq_N⟩ := integral_stoppedExp_eq_one (q := q) hint_exp hθs_eq N
    have hsub : {ω | hitBy q N ω} ⊆ {ω | Real.exp (θs * q) ≤ stoppedExp θs q N ω} := by
      intro ω hω
      obtain ⟨k, _, hq_lt, heq⟩ := exists_le_and_stoppedExp_eq_of_hitBy (θ := θs) hω
      change Real.exp (θs * q) ≤ stoppedExp θs q N ω
      rw [heq]
      exact Real.exp_le_exp.mpr (by nlinarith [hθs_pos, hq_lt])
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ (stoppedExp_nonneg θs q N)) hint_N (Real.exp (θs * q))
    rw [hint_eq_N] at hmarkov
    have hle1 : Real.exp (θs * q) * (walkStepLaw μZ).real {ω | hitBy q N ω} ≤ 1 :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans hmarkov
    rw [neg_mul, Real.exp_neg, ← mul_one (Real.exp (θs * q))⁻¹]
    exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr hle1
  have hunion : (lindleyStationaryMeasure μZ).real (Set.Ioi q) =
      (walkStepLaw μZ).real (⋃ N : ℕ, {ω | hitBy q N ω}) := by
    rw [lindleyStationaryMeasure_def, measureReal_def, measureReal_def,
      Measure.map_apply measurable_lindleyAllTimeSup measurableSet_Ioi]
    congr 1
    refine measure_congr ?_
    filter_upwards [ae_bddAbove_range_walkPartialSum hint hneg] with ω hbdd_ω
    change (q < lindleyAllTimeSup ω) ↔ (ω ∈ ⋃ N : ℕ, {ω | hitBy q N ω})
    rw [lindleyAllTimeSup_def, lt_ciSup_iff hbdd_ω, Set.mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, k, le_rfl, hk⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  rw [hunion]
  have htend : Tendsto (fun N : ℕ ↦ (walkStepLaw μZ).real {ω | hitBy q N ω}) atTop
      (𝓝 ((walkStepLaw μZ).real (⋃ N : ℕ, {ω | hitBy q N ω}))) :=
    ((ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto).comp
      (tendsto_measure_iUnion_atTop fun _ _ hmn ω ⟨k, hk, hq_lt⟩ ↦ ⟨k, hk.trans hmn, hq_lt⟩)
  exact le_of_tendsto htend (Eventually.of_forall hfin)

end LundbergUpperBound

/-! ### 3. Exponentially Tilted Measure and Cramér–Lundberg Asymptotic -/

section CramerLundbergLowerBound

/-- The exponentially tilted (Esscher-transformed) increment measure
$\tilde{\mu}_Z(dz) = e^{\theta^* z}\,\mu_Z(dz)$ at the Lundberg adjustment coefficient
$\theta^* = \mathrm{lundbergExponent}(\mu_Z)$. -/
def lundbergTiltedMeasure (μZ : Measure ℝ) : Measure ℝ :=
  μZ.withDensity (fun z ↦ ENNReal.ofReal (Real.exp (lundbergExponent μZ * z)))

/-- Definitional unfolding of `ProbabilityTheory.lundbergTiltedMeasure`. -/
theorem lundbergTiltedMeasure_def (μZ : Measure ℝ) :
    lundbergTiltedMeasure μZ =
      μZ.withDensity (fun z ↦ ENNReal.ofReal (Real.exp (lundbergExponent μZ * z))) := (rfl)

/-- Under the Cramér–Lundberg conditions, `lundbergTiltedMeasure μZ` is a probability measure. -/
theorem isProbabilityMeasure_lundbergTiltedMeasure {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (hbdd : ∃ B > 0, ∀ᵐ z ∂μZ, z ≤ B) (hpos : 0 < μZ (Set.Ioi 0)) :
    IsProbabilityMeasure (lundbergTiltedMeasure μZ) := by
  have hθs_eq : lundbergMomentGen μZ (lundbergExponent μZ) = 1 :=
    lundbergMomentGen_lundbergExponent_eq_one hint hneg hbdd hpos
  obtain ⟨_, _, hbdd'⟩ := hbdd
  have hint_exp := integrable_exp_mul_of_ae_le hbdd' (lundbergExponent_nonneg μZ)
  refine ⟨?_⟩
  rw [lundbergTiltedMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  change ENNReal.ofReal (lundbergMomentGen μZ (lundbergExponent μZ)) = 1
  rw [hθs_eq, ENNReal.ofReal_one]

/-- Under the Cramér–Lundberg conditions, the identity function is integrable with respect to
`lundbergTiltedMeasure μZ`. -/
theorem integrable_id_lundbergTiltedMeasure {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hbdd : ∃ B > 0, ∀ᵐ z ∂μZ, z ≤ B) :
    Integrable id (lundbergTiltedMeasure μZ) := by
  obtain ⟨B, hB, hbdd'⟩ := hbdd
  have hint_mul := integrable_mul_exp_of_ae_le hint hB hbdd' (lundbergExponent_nonneg μZ)
  rw [lundbergTiltedMeasure_def,
    integrable_withDensity_iff
      (f := fun z ↦ ENNReal.ofReal (Real.exp (lundbergExponent μZ * z)))
      ((measurable_const.mul measurable_id).exp.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hint_mul.congr (ae_of_all _ fun z ↦ ?_)
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]

/-- Under the Cramér–Lundberg conditions, the tilted increment mean is strictly positive:
`0 < ∫ z, z ∂(lundbergTiltedMeasure μZ)`. -/
theorem integral_id_lundbergTiltedMeasure_pos {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (hbdd : ∃ B > 0, ∀ᵐ z ∂μZ, z ≤ B) (hpos : 0 < μZ (Set.Ioi 0)) :
    0 < ∫ z, z ∂(lundbergTiltedMeasure μZ) := by
  set θs := lundbergExponent μZ
  have hθs_pos : 0 < θs := lundbergExponent_pos hint hneg hbdd hpos
  have hθs_eq : lundbergMomentGen μZ θs = 1 :=
    lundbergMomentGen_lundbergExponent_eq_one hint hneg hbdd hpos
  obtain ⟨B, hB, hbdd'⟩ := hbdd
  have hint_exp := integrable_exp_mul_of_ae_le hbdd' hθs_pos.le
  have hint_mul := integrable_mul_exp_of_ae_le hint hB hbdd' hθs_pos.le
  have htilt_eq : ∫ z, z ∂(lundbergTiltedMeasure μZ) = ∫ z, z * Real.exp (θs * z) ∂μZ := by
    rw [lundbergTiltedMeasure_def,
      integral_withDensity_eq_integral_toReal_smul
        (f := fun z ↦ ENNReal.ofReal (Real.exp (lundbergExponent μZ * z)))
        ((measurable_const.mul measurable_id).exp.ennreal_ofReal)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp [θs, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
  let g : ℝ → ℝ := fun z ↦ θs * (z * Real.exp (θs * z)) - Real.exp (θs * z) + 1
  have hg_nonneg (z : ℝ) : 0 ≤ g z := by
    have h1 := Real.add_one_le_exp (-(θs * z))
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (θs * z)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    simp only [g]
    linarith
  have hg_pos {z : ℝ} (hz : z ∈ Set.Ioi (0 : ℝ)) : 0 < g z := by
    set u := -(θs * z)
    have hu : u ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hθs_pos.ne' (ne_of_gt hz))
    have h1 : u + 1 < Real.exp u := by
      have hhalf := Real.add_one_le_exp (u / 2)
      rcases le_or_gt 0 (u / 2 + 1) with hnn | hneg'
      · have hsq : (u / 2 + 1) ^ 2 ≤ Real.exp (u / 2) ^ 2 := by gcongr
        rw [← Real.exp_nat_mul] at hsq
        have heq2 : ((2 : ℕ) : ℝ) * (u / 2) = u := by push_cast; ring
        rw [heq2] at hsq
        have hpos_sq : 0 < u ^ 2 := sq_pos_of_ne_zero hu
        nlinarith
      · exact lt_trans (by linarith) (Real.exp_pos u)
    have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos (θs * z))
    rw [← Real.exp_add] at h2
    have hzero : θs * z + u = 0 := by simp [u]
    rw [hzero, Real.exp_zero] at h2
    simp only [g, u] at h2 ⊢
    linarith
  have hg_int : Integrable g μZ :=
    ((hint_mul.const_mul θs).sub hint_exp).add (integrable_const 1)
  have hg_integral_pos : 0 < ∫ z, g z ∂μZ := by
    refine (integral_pos_iff_support_of_nonneg hg_nonneg hg_int).mpr ?_
    refine lt_of_lt_of_le hpos (measure_mono fun z hz ↦ ?_)
    exact Function.mem_support.mpr (ne_of_gt (hg_pos hz))
  have hg_eval : ∫ z, g z ∂μZ = θs * ∫ z, z ∂(lundbergTiltedMeasure μZ) := by
    have h1 : ∫ z, g z ∂μZ =
        (∫ z, θs * (z * Real.exp (θs * z)) - Real.exp (θs * z) ∂μZ) +
          ∫ _ : ℝ, (1 : ℝ) ∂μZ :=
      integral_add ((hint_mul.const_mul θs).sub hint_exp) (integrable_const 1)
    have h2 : (∫ z, θs * (z * Real.exp (θs * z)) - Real.exp (θs * z) ∂μZ) =
        (∫ z, θs * (z * Real.exp (θs * z)) ∂μZ) - ∫ z, Real.exp (θs * z) ∂μZ :=
      integral_sub (hint_mul.const_mul θs) hint_exp
    rw [h1, h2, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, mul_one,
      ← htilt_eq]
    change θs * ∫ z, z ∂(lundbergTiltedMeasure μZ) - lundbergMomentGen μZ θs + 1 = _
    rw [hθs_eq]; ring
  rw [hg_eval] at hg_integral_pos
  exact pos_of_mul_pos_right hg_integral_pos hθs_pos.le

private lemma firstPassage_change_of_measure {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (hbdd : ∃ B > 0, ∀ᵐ z ∂μZ, z ≤ B) (hpos : 0 < μZ (Set.Ioi 0))
    {B : ℝ} (hB_ae : ∀ᵐ z ∂μZ, z ≤ B) {q : ℝ} (hq : 0 < q) (N : ℕ) :
    let _ := isProbabilityMeasure_lundbergTiltedMeasure hint hneg hbdd hpos
    Real.exp (-lundbergExponent μZ * (q + B)) *
        (walkStepLaw (lundbergTiltedMeasure μZ)).real {ω | q < walkPartialSum N ω} ≤
      (lindleyStationaryMeasure μZ).real (Set.Ioi q) := by
  let _ := isProbabilityMeasure_lundbergTiltedMeasure hint hneg hbdd hpos
  set θs := lundbergExponent μZ
  have hθs_pos : 0 < θs := lundbergExponent_pos hint hneg hbdd hpos
  let μT := lundbergTiltedMeasure μZ
  let F : ℕ → Set WalkStepSpace := fun k ↦
    {ω | (∀ j < k, walkPartialSum j ω ≤ q) ∧ q < walkPartialSum k ω ∧
      walkPartialSum k ω ≤ q + B}
  have hF_meas (k : ℕ) : MeasurableSet (F k) := by
    have h1 : MeasurableSet {ω : WalkStepSpace | ∀ j < k, walkPartialSum j ω ≤ q} := by
      rw [show {ω : WalkStepSpace | ∀ j < k, walkPartialSum j ω ≤ q} =
          ⋂ j ∈ Finset.range k, {ω | walkPartialSum j ω ≤ q} by ext ω; simp]
      exact Finset.measurableSet_biInter _ fun j _ ↦
        measurableSet_le (measurable_walkPartialSum j) measurable_const
    exact h1.inter ((measurableSet_lt measurable_const (measurable_walkPartialSum k)).inter
      (measurableSet_le (measurable_walkPartialSum k) measurable_const))
  have hF_disj : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) F := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [h2.1 k₁ hlt, h1.2.1]
    · linarith [h1.1 k₂ hgt, h2.2.1]
  have hae_B_tilted : ∀ᵐ ω ∂walkStepLaw μT, ∀ j < N, ω j ≤ B := by
    have hcoord (j : ℕ) : ∀ᵐ ω ∂walkStepLaw μT, ω j ≤ B := by
      have hlaw := hasLaw_eval_walkStepLaw μT j
      rw [ae_iff] at hB_ae ⊢
      have hmeas_bad : MeasurableSet {z : ℝ | ¬ z ≤ B} :=
        (measurableSet_le measurable_id measurable_const).compl
      have hpre : {ω : WalkStepSpace | ¬ ω j ≤ B} =
          (fun ω : WalkStepSpace ↦ ω j) ⁻¹' {z : ℝ | ¬ z ≤ B} := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply j) hmeas_bad, hlaw.map_eq]
      dsimp only [μT]
      rw [lundbergTiltedMeasure_def, withDensity_apply _ hmeas_bad]
      exact setLIntegral_measure_zero _ _ hB_ae
    have hall := (eventually_all_finset (Finset.range N)).mpr fun j _ ↦ hcoord j
    filter_upwards [hall] with ω hω j hj
    exact hω j (Finset.mem_range.mpr hj)
  have hsub_ae : ∀ᵐ ω ∂walkStepLaw μT,
      ω ∈ {ω | q < walkPartialSum N ω} → ω ∈ ⋃ k ∈ Finset.Icc 1 N, F k := by
    filter_upwards [hae_B_tilted] with ω hω hqN
    classical
    have hex : ∃ m : ℕ, m ≤ N ∧ q < walkPartialSum m ω := ⟨N, le_rfl, hqN⟩
    set k := Nat.find hex with hk_def
    have hk_spec := Nat.find_spec hex
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have hq0 : q < walkPartialSum k ω := hk_spec.2
      rw [hk0, walkPartialSum_zero] at hq0
      linarith
    have hk_min : ∀ j < k, walkPartialSum j ω ≤ q := by
      intro j hj
      by_contra hgt
      exact Nat.find_min hex hj ⟨le_of_lt (lt_of_lt_of_le hj hk_spec.1), not_le.mp hgt⟩
    refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_spec.1⟩, hk_min, hk_spec.2, ?_⟩
    have hprev := hk_min (k - 1) (by omega)
    have hstep := hω (k - 1) (by omega)
    have hsucc : walkPartialSum k ω = walkPartialSum (k - 1) ω + ω (k - 1) := by
      conv_lhs => rw [(Nat.sub_add_cancel hk_pos).symm]
      exact walkPartialSum_succ (k - 1) ω
    linarith
  have hRN (k : ℕ) :
      walkStepLaw μT (F k) ≤ ENNReal.ofReal (Real.exp (θs * (q + B))) * walkStepLaw μZ (F k) := by
    let I := Finset.range k
    let E_k : Set (∀ _ : I, ℝ) :=
      {x | (∀ j < k, (∑ i ∈ Finset.range j, if h : i ∈ I then x ⟨i, h⟩ else 0) ≤ q) ∧
        q < (∑ i : I, x i) ∧ (∑ i : I, x i) ≤ q + B}
    have hEk_meas : MeasurableSet E_k := by
      have h1 : MeasurableSet {x : ∀ _ : I, ℝ |
          ∀ j < k, (∑ i ∈ Finset.range j, if h : i ∈ I then x ⟨i, h⟩ else 0) ≤ q} := by
        rw [show {x : ∀ _ : I, ℝ |
            ∀ j < k, (∑ i ∈ Finset.range j, if h : i ∈ I then x ⟨i, h⟩ else 0) ≤ q} =
            ⋂ j ∈ Finset.range k, {x : ∀ _ : I, ℝ |
              (∑ i ∈ Finset.range j, if h : i ∈ I then x ⟨i, h⟩ else 0) ≤ q} by ext x; simp]
        refine Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_le ?_ measurable_const
        refine Finset.measurable_sum _ fun i _ ↦ ?_
        by_cases hi : i ∈ I
        · simp only [hi, ↓reduceDIte]; exact measurable_pi_apply _
        · simp only [hi, ↓reduceDIte]; exact measurable_const
      have hsum_meas : Measurable (fun x : ∀ _ : I, ℝ ↦ ∑ i : I, x i) :=
        Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
      exact h1.inter ((measurableSet_lt measurable_const hsum_meas).inter
        (measurableSet_le hsum_meas measurable_const))
    have hFk_pre : F k = I.restrict ⁻¹' E_k := by
      ext ω
      simp only [F, E_k, Set.mem_preimage, Set.mem_ofPred_eq, Finset.restrict_def]
      have hsum_eq : (∑ i : I, ω i.1) = walkPartialSum k ω := by
        rw [walkPartialSum_def]
        exact Finset.sum_coe_sort I ω
      have hsub_eq (j : ℕ) (hj : j < k) :
          (∑ i ∈ Finset.range j, if h : i ∈ I then ω i else 0) = walkPartialSum j ω := by
        rw [walkPartialSum_def]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiI : i ∈ I := Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hi) hj)
        simp [hiI]
      rw [hsum_eq]
      exact and_congr_left fun _ ↦ forall₂_congr fun j hj ↦ by rw [hsub_eq j hj]
    rw [hFk_pre, walkStepLaw_def, walkStepLaw_def,
      ← Measure.map_apply (Finset.measurable_restrict I) hEk_meas,
      ← Measure.map_apply (Finset.measurable_restrict I) hEk_meas,
      Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
    dsimp only [μT, lundbergTiltedMeasure]
    rw [TauCeti.pi_withDensity (fun _ : I ↦ μZ)
        (f := fun _ z ↦ ENNReal.ofReal (Real.exp (lundbergExponent μZ * z)))
        (fun _ ↦ (measurable_const.mul measurable_id).exp.ennreal_ofReal),
      withDensity_apply _ hEk_meas]
    calc ∫⁻ x in E_k, ∏ i : I, ENNReal.ofReal (Real.exp (θs * x i)) ∂(Measure.pi fun _ : I ↦ μZ)
        ≤ ∫⁻ _ in E_k, ENNReal.ofReal (Real.exp (θs * (q + B))) ∂(Measure.pi fun _ : I ↦ μZ) := by
          refine setLIntegral_mono' hEk_meas fun x hx ↦ ?_
          rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le,
            ← Real.exp_sum, ← Finset.mul_sum]
          exact ENNReal.ofReal_le_ofReal
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2.2 hθs_pos.le))
      _ = ENNReal.ofReal (Real.exp (θs * (q + B))) * (Measure.pi fun _ : I ↦ μZ) E_k := by
          rw [setLIntegral_const, mul_comm]
  have hsum_bound :
      walkStepLaw μT {ω | q < walkPartialSum N ω} ≤
        ENNReal.ofReal (Real.exp (θs * (q + B))) *
          lindleyStationaryMeasure μZ (Set.Ioi q) := by
    calc walkStepLaw μT {ω | q < walkPartialSum N ω}
        ≤ walkStepLaw μT (⋃ k ∈ Finset.Icc 1 N, F k) := measure_mono_ae hsub_ae
      _ = ∑ k ∈ Finset.Icc 1 N, walkStepLaw μT (F k) :=
          measure_biUnion_finset hF_disj fun k _ ↦ hF_meas k
      _ ≤ ∑ k ∈ Finset.Icc 1 N,
            ENNReal.ofReal (Real.exp (θs * (q + B))) * walkStepLaw μZ (F k) :=
          Finset.sum_le_sum fun k _ ↦ hRN k
      _ = ENNReal.ofReal (Real.exp (θs * (q + B))) *
            ∑ k ∈ Finset.Icc 1 N, walkStepLaw μZ (F k) := by rw [← Finset.mul_sum]
      _ = ENNReal.ofReal (Real.exp (θs * (q + B))) *
            walkStepLaw μZ (⋃ k ∈ Finset.Icc 1 N, F k) := by
          rw [measure_biUnion_finset hF_disj fun k _ ↦ hF_meas k]
      _ ≤ ENNReal.ofReal (Real.exp (θs * (q + B))) *
            lindleyStationaryMeasure μZ (Set.Ioi q) := by
          gcongr
          rw [lindleyStationaryMeasure_def,
            Measure.map_apply measurable_lindleyAllTimeSup measurableSet_Ioi]
          refine measure_mono_ae ?_
          filter_upwards [ae_bddAbove_range_walkPartialSum hint hneg] with ω hbdd_ω hmem
          obtain ⟨k, _, hFk⟩ := Set.mem_iUnion₂.mp hmem
          change q < lindleyAllTimeSup ω
          rw [lindleyAllTimeSup_def, lt_ciSup_iff hbdd_ω]
          exact ⟨k, hFk.2.1⟩
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hsum_bound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at htoReal
  change (walkStepLaw μT).real {ω | q < walkPartialSum N ω} ≤
    Real.exp (θs * (q + B)) * (lindleyStationaryMeasure μZ).real (Set.Ioi q) at htoReal
  rw [neg_mul, Real.exp_neg]
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mpr htoReal

/-- **Cramér–Lundberg logarithmic tail asymptotic**: for any negative-drift increment law
with a finite essential upper bound and positive upper-tail mass,
$\lim_{q \to \infty} q^{-1} \log \pi_L((q, \infty)) = -\theta^*$. -/
theorem tendsto_log_lindleyStationaryMeasure_Ioi_div {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (hbdd : ∃ B > 0, ∀ᵐ z ∂μZ, z ≤ B) (hpos : 0 < μZ (Set.Ioi 0)) :
    Tendsto (fun q : ℝ ↦ Real.log ((lindleyStationaryMeasure μZ).real (Set.Ioi q)) / q)
      atTop (𝓝 (-lundbergExponent μZ)) := by
  let _ := isProbabilityMeasure_lundbergTiltedMeasure hint hneg hbdd hpos
  set θs := lundbergExponent μZ
  let μT := lundbergTiltedMeasure μZ
  have hint_T := integrable_id_lundbergTiltedMeasure hint hbdd
  have hm_pos : 0 < ∫ z, z ∂μT := integral_id_lundbergTiltedMeasure_pos hint hneg hbdd hpos
  set c : ℝ := (∫ z, z ∂μT) / 2
  have hc_pos : 0 < c := by positivity
  have hc_lt : c < ∫ z, z ∂μT := half_lt_self hm_pos
  have hslln : ∀ᵐ ω ∂walkStepLaw μT,
      Tendsto (fun n : ℕ ↦ walkPartialSum n ω / (n : ℝ)) atTop (𝓝 (∫ z, z ∂μT)) := by
    have hlaw0 := hasLaw_eval_walkStepLaw μT 0
    have hint0 : Integrable (fun ω : WalkStepSpace ↦ ω 0) (walkStepLaw μT) :=
      (integrable_map_measure aestronglyMeasurable_id hlaw0.aemeasurable).mp (by rwa [hlaw0.map_eq])
    have hindep : iIndepFun (fun n (ω : WalkStepSpace) ↦ ω n) (walkStepLaw μT) := by
      rw [walkStepLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id
    have hs := strong_law_ae_real (fun n (ω : WalkStepSpace) ↦ ω n) hint0
      (fun _ _ hne ↦ hindep.indepFun hne)
      (fun n ↦ (hasLaw_eval_walkStepLaw μT n).identDistrib hlaw0)
    have hmean : ∫ ω, ω 0 ∂walkStepLaw μT = ∫ z, z ∂μT := by
      conv_rhs => rw [← hlaw0.map_eq]
      exact (integral_map hlaw0.aemeasurable aestronglyMeasurable_id).symm
    rw [hmean] at hs
    simpa only [walkPartialSum_def] using hs
  let E_good : ℕ → Set WalkStepSpace := fun n ↦
    {ω | ∀ m ≥ n, c * (m : ℝ) < walkPartialSum m ω}
  have hE_union : ∀ᵐ ω ∂walkStepLaw μT, ω ∈ ⋃ n : ℕ, E_good n := by
    filter_upwards [hslln] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω.eventually (eventually_gt_nhds hc_lt))
    refine Set.mem_iUnion.mpr ⟨N + 1, fun m hm ↦ ?_⟩
    have hm_pos' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (lt_div_iff₀ hm_pos').mp (hN m (by omega))
  have hE_tendsto : Tendsto (fun n : ℕ ↦ (walkStepLaw μT).real (E_good n)) atTop (𝓝 1) := by
    have huniv_ae : (⋃ n : ℕ, E_good n) =ᵐ[walkStepLaw μT] Set.univ := ae_eq_univ.mpr hE_union
    have huniv : (walkStepLaw μT).real (⋃ n : ℕ, E_good n) = 1 := by
      rw [measureReal_def, measure_congr huniv_ae, measure_univ, ENNReal.toReal_one]
    rw [← huniv]
    exact ((ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto).comp
      (tendsto_measure_iUnion_atTop fun _ _ hmn ω hω k hk ↦ hω k (hmn.trans hk))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hE_tendsto.eventually (eventually_gt_nhds (show (1 / 2 : ℝ) < 1 by norm_num)))
  obtain ⟨B, hB, hB_ae⟩ := hbdd
  let N : ℝ → ℕ := fun q ↦ Nat.floor (q / c) + 1
  have hN_ge (q : ℝ) (hq : (N₀ : ℝ) * c ≤ q) : N₀ ≤ N q := by
    have hle : (N₀ : ℝ) ≤ q / c := (le_div_iff₀ hc_pos).mpr hq
    have hfl : N₀ ≤ Nat.floor (q / c) := Nat.le_floor hle
    simp only [N]; omega
  have hq_lt_cN (q : ℝ) (hq : 0 < q) : q < c * (N q : ℝ) := by
    have hlt := Nat.lt_floor_add_one (q / c)
    rw [div_lt_iff₀ hc_pos] at hlt
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith
  have hlow_ev : ∀ᶠ q : ℝ in atTop,
      (Real.log (1 / 2) - θs * B) / q - θs ≤
        Real.log ((lindleyStationaryMeasure μZ).real (Set.Ioi q)) / q := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop ((N₀ : ℝ) * c)] with q hq hqN
    have hprob_ge : (1 / 2 : ℝ) ≤ (walkStepLaw μT).real {ω | q < walkPartialSum (N q) ω} := by
      refine (hN₀ (N q) (hN_ge q hqN)).le.trans (measureReal_mono fun ω hω ↦ ?_)
      exact (hq_lt_cN q hq).trans (hω (N q) le_rfl)
    have hfp := firstPassage_change_of_measure hint hneg ⟨B, hB, hB_ae⟩ hpos hB_ae hq (N q)
    have hhalf_pos : 0 < Real.exp (-θs * (q + B)) * (1 / 2) := by positivity
    have htail_ge : Real.exp (-θs * (q + B)) * (1 / 2) ≤
        (lindleyStationaryMeasure μZ).real (Set.Ioi q) :=
      (mul_le_mul_of_nonneg_left hprob_ge (Real.exp_pos _).le).trans hfp
    have hlog := Real.log_le_log hhalf_pos htail_ge
    rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hq.le
    have hsimp : (-θs * (q + B) + Real.log (1 / 2)) / q =
        (Real.log (1 / 2) - θs * B) / q - θs := by
      field_simp; ring
    linarith
  have hhigh_ev : ∀ᶠ q : ℝ in atTop,
      Real.log ((lindleyStationaryMeasure μZ).real (Set.Ioi q)) / q ≤ -θs := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop ((N₀ : ℝ) * c)] with q hq hqN
    have hprob_ge : (1 / 2 : ℝ) ≤ (walkStepLaw μT).real {ω | q < walkPartialSum (N q) ω} := by
      refine (hN₀ (N q) (hN_ge q hqN)).le.trans (measureReal_mono fun ω hω ↦ ?_)
      exact (hq_lt_cN q hq).trans (hω (N q) le_rfl)
    have hfp := firstPassage_change_of_measure hint hneg ⟨B, hB, hB_ae⟩ hpos hB_ae hq (N q)
    have htail_pos : 0 < (lindleyStationaryMeasure μZ).real (Set.Ioi q) :=
      lt_of_lt_of_le (by positivity) hfp
    have hup := lindleyStationaryMeasure_Ioi_le_exp_neg_mul hint hneg ⟨B, hB, hB_ae⟩ hpos q
    have hlog := Real.log_le_log htail_pos hup
    rw [Real.log_exp] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hq.le
    have hsimp : -θs * q / q = -θs := by field_simp
    linarith
  have h0 : Tendsto (fun q : ℝ ↦ (Real.log (1 / 2) - θs * B) / q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hleft_tendsto :
      Tendsto (fun q : ℝ ↦ (Real.log (1 / 2) - θs * B) / q - θs) atTop (𝓝 (-θs)) := by
    simpa using h0.sub (tendsto_const_nhds (x := θs))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft_tendsto tendsto_const_nhds hlow_ev hhigh_ev

end CramerLundbergLowerBound

/-! ### 4. Non-Vacuity and Sharpness Witness -/

section Witness

/-- Increment distribution $p\,\delta_1 + (1 - p)\,\delta_{-1}$ of an asymmetric simple random
walk with upward step probability `p`. -/
def bernoulliWalkIncrement (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac (1 : ℝ) + ENNReal.ofReal (1 - p) • Measure.dirac (-1 : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.bernoulliWalkIncrement`. -/
theorem bernoulliWalkIncrement_def (p : ℝ) :
    bernoulliWalkIncrement p =
      ENNReal.ofReal p • Measure.dirac (1 : ℝ) +
        ENNReal.ofReal (1 - p) • Measure.dirac (-1 : ℝ) := (rfl)

/-- For `0 ≤ p ≤ 1`, `bernoulliWalkIncrement p` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliWalkIncrement {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliWalkIncrement p) := by
  refine ⟨?_⟩
  simp only [bernoulliWalkIncrement_def, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

/-- Explicit moment generating function of `bernoulliWalkIncrement p`:
$\Lambda(\theta) = p e^\theta + (1 - p) e^{-\theta}$. -/
theorem lundbergMomentGen_bernoulliWalkIncrement {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (θ : ℝ) :
    lundbergMomentGen (bernoulliWalkIncrement p) θ = p * Real.exp θ + (1 - p) * Real.exp (-θ) := by
  simp only [lundbergMomentGen_apply, bernoulliWalkIncrement_def]
  rw [integral_add_measure
      ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure]
  simp [ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private lemma bernoulliWalkIncrement_conditions {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    Integrable id (bernoulliWalkIncrement p) ∧
      ∫ z, z ∂(bernoulliWalkIncrement p) < 0 ∧
      (∃ B > 0, ∀ᵐ z ∂(bernoulliWalkIncrement p), z ≤ B) ∧
      0 < (bernoulliWalkIncrement p) (Set.Ioi 0) := by
  let _ := isProbabilityMeasure_bernoulliWalkIncrement hp0.le (by linarith)
  have h1 : Integrable (fun x : ℝ ↦ x) (Measure.dirac (1 : ℝ)) := integrable_dirac (by norm_num)
  have h2 : Integrable (fun x : ℝ ↦ x) (Measure.dirac (-1 : ℝ)) := integrable_dirac (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
    rw [ae_iff, bernoulliWalkIncrement_def]
    simp
  · simp only [bernoulliWalkIncrement_def]
    rw [integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
        (h2.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_ofReal hp0.le,
      ENNReal.toReal_ofReal (show 0 ≤ 1 - p by linarith), smul_eq_mul]
    linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [ae_iff, bernoulliWalkIncrement_def]
    simp
  · rw [bernoulliWalkIncrement_def, add_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Ioi]
    simp [ENNReal.ofReal_pos.mpr hp0]

/-- **Sharpness witness**: for the subcritical asymmetric simple random walk ($0 < p < 1/2$),
the Lundberg adjustment coefficient equals $\theta^* = \log((1 - p) / p) > 0$. -/
theorem lundbergExponent_bernoulliWalkIncrement {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    lundbergExponent (bernoulliWalkIncrement p) = Real.log ((1 - p) / p) := by
  let _ := isProbabilityMeasure_bernoulliWalkIncrement hp0.le (by linarith)
  obtain ⟨hint, hneg, hbdd, hpos⟩ := bernoulliWalkIncrement_conditions hp0 hp1
  set θ₀ := Real.log ((1 - p) / p)
  have hratio : 1 < (1 - p) / p := (one_lt_div hp0).mpr (by linarith)
  have hθ₀_pos : 0 < θ₀ := Real.log_pos hratio
  have hp_ne : 1 - p ≠ 0 := by linarith
  have hθ₀_eq : lundbergMomentGen (bernoulliWalkIncrement p) θ₀ = 1 := by
    rw [lundbergMomentGen_bernoulliWalkIncrement hp0.le (by linarith),
      Real.exp_log (by positivity), Real.exp_neg, Real.exp_log (by positivity), inv_div]
    field_simp
    ring
  exact (eq_lundbergExponent_of_pos hint hneg hbdd hpos hθ₀_pos hθ₀_eq).symm

/-- **Cramér–Lundberg tail exponent for the asymmetric simple random walk**: for $0 < p < 1/2$,
$\lim_{q \to \infty} q^{-1} \log \pi_L((q, \infty)) = -\log((1 - p) / p)$. -/
theorem tendsto_log_lindleyStationaryMeasure_bernoulliWalkIncrement
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    Tendsto
      (fun q : ℝ ↦
        Real.log ((lindleyStationaryMeasure (bernoulliWalkIncrement p)).real (Set.Ioi q)) / q)
      atTop (𝓝 (-Real.log ((1 - p) / p))) := by
  let _ := isProbabilityMeasure_bernoulliWalkIncrement hp0.le (by linarith)
  obtain ⟨hint, hneg, hbdd, hpos⟩ := bernoulliWalkIncrement_conditions hp0 hp1
  rw [← lundbergExponent_bernoulliWalkIncrement hp0 hp1]
  exact tendsto_log_lindleyStationaryMeasure_Ioi_div hint hneg hbdd hpos

end Witness

end ProbabilityTheory

end

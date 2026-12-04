module

public import PaperLib.Probability.ExtremeValue.TailEquivalence
public import PaperLib.Probability.Queueing.LindleyRegeneration
public import TauCeti.Probability.Ergodic.BernoulliShift
public import TauCeti.Probability.Independence.DisjointBlocks
public import TauCeti.Probability.Renewal.Measure

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Renewal.LocalBound

/-!
# Strong Subexponentiality and Cycle-Maximum Estimates for Lindley Queues

This module develops Klüppelberg's strong subexponential distribution class $\mathcal{S}^*$,
unconditional stationary tail dominance for long-tailed Lindley increments, and the core
cycle-maximum lower bound, Kac overshoot bound, and descending-ladder renewal estimate used by
`LindleyCycleMax` to prove the Asmussen / Foss–Zachary cycle-maximum tail asymptotic:

1. **Strong subexponentiality ($\mathcal{S}^*$)**: `IsStrongSubexponential`, its implications
   (`IsLongTailed`, `IsOBrienRegular`, middle-convolution negligibility, translation invariance),
   positive Pareto witnesses, and negative exponential witnesses.
2. **Stationary tail dominance**: for every negative-drift probability law $\mu_Z$ with long-tailed
   CDF, $(1 - H(x)) / (1 - F_{\pi_L}(x)) \to 0$ as $x \to +\infty$.
3. **Cycle-maximum auxiliary estimates**: integrability of `lindleyWalkCycleMax`, asymptotic
   single-big-jump lower bound, first-exit Kac overshoot bound, and descending-ladder renewal bound
   for hitting $(z, \infty)$ before $(-\infty, -y]$.

## Main declarations

* `ProbabilityTheory.IsStrongSubexponential`, `ProbabilityTheory.isStrongSubexponential_iff`,
  `ProbabilityTheory.IsStrongSubexponential.isLongTailed`,
  `ProbabilityTheory.IsStrongSubexponential.tendsto_convolution_middle_zero`,
  `ProbabilityTheory.IsStrongSubexponential.isOBrienRegular`,
  `ProbabilityTheory.IsStrongSubexponential.shift`,
  `ProbabilityTheory.isStrongSubexponential_cdf_paretoMeasure`,
  `ProbabilityTheory.not_isStrongSubexponential_cdf_expMeasure`.
* `ProbabilityTheory.one_sub_cdf_le_one_sub_cdf_lindleyStationaryMeasure`,
  `ProbabilityTheory.tendsto_one_sub_cdf_div_one_sub_cdf_lindleyStationaryMeasure_zero`.
* `ProbabilityTheory.one_le_integral_lindleyWalkCycleLen`,
  `ProbabilityTheory.integrable_lindleyWalkCycleMax`,
  `ProbabilityTheory.integrableOn_measureReal_lt_lindleyWalkCycleMax`,
  `ProbabilityTheory.eventually_le_measureReal_lindleyWalkCycleMax`,
  `ProbabilityTheory.firstExitAboveEvent`,
  `ProbabilityTheory.measure_iUnion_firstExitAboveEvent_le`,
  `ProbabilityTheory.measureReal_iUnion_firstExitAboveEvent_gt_le`,
  `ProbabilityTheory.lindleyFirstLadderDrop`,
  `ProbabilityTheory.map_lindleyFirstLadderDrop_singleton_zero_lt_one`,
  `ProbabilityTheory.walkCrossBeforeNegWithin`,
  `ProbabilityTheory.measure_walkCrossBeforeNegWithin_le_renewal`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Strong Subexponential Distributions (Class $\mathcal{S}^*$) -/

section StrongSubexponential

/-- A cumulative distribution function `H : ℝ → ℝ` is *strongly subexponential* (belongs to
Klüppelberg's class $\mathcal{S}^*$) if it has an infinite right endpoint, an integrable upper
survival function on `(0, ∞)`, and satisfies
`(∫ y in Ioc 0 x, (1 - H (x - y)) * (1 - H y)) / (1 - H x) → 2 * ∫ y in Ioi 0, (1 - H y)` as
`x → +∞`. -/
def IsStrongSubexponential (H : ℝ → ℝ) : Prop :=
  IsCdf H ∧ HasInfiniteRightEndpoint H ∧
    IntegrableOn (fun x ↦ 1 - H x) (Set.Ioi (0 : ℝ)) volume ∧
    Tendsto (fun x ↦ (∫ y in Set.Ioc 0 x, (1 - H (x - y)) * (1 - H y)) / (1 - H x))
      atTop (𝓝 (2 * ∫ y in Set.Ioi (0 : ℝ), (1 - H y)))

/-- Unfolding characterization of `ProbabilityTheory.IsStrongSubexponential`. -/
@[simp, grind =]
theorem isStrongSubexponential_iff {H : ℝ → ℝ} :
    IsStrongSubexponential H ↔
      IsCdf H ∧ HasInfiniteRightEndpoint H ∧
        IntegrableOn (fun x ↦ 1 - H x) (Set.Ioi (0 : ℝ)) volume ∧
        Tendsto (fun x ↦ (∫ y in Set.Ioc 0 x, (1 - H (x - y)) * (1 - H y)) / (1 - H x))
          atTop (𝓝 (2 * ∫ y in Set.Ioi (0 : ℝ), (1 - H y))) :=
  Iff.rfl

/-- Integrability of `1 - H` on any bounded half-open interval `Ioc a b` for a CDF `H`. -/
private lemma integrableOn_one_sub_cdf_Ioc {H : ℝ → ℝ} (hH : IsCdf H) (a b : ℝ) :
    IntegrableOn (fun y ↦ 1 - H y) (Ioc a b) volume :=
  Integrable.of_bound (measurable_const.sub hH.monotone.measurable).aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (hH.le_one y))]; linarith [hH.nonneg y])

/-- Integrability of `y ↦ (1 - H (x - y)) * (1 - H y)` on any `Ioc a b` for a CDF `H`. -/
private lemma integrableOn_surv_conv_Ioc {H : ℝ → ℝ} (hH : IsCdf H) (x a b : ℝ) :
    IntegrableOn (fun y ↦ (1 - H (x - y)) * (1 - H y)) (Ioc a b) volume :=
  Integrable.of_bound (((measurable_const.sub (hH.monotone.measurable.comp
      (measurable_const.sub measurable_id))).mul
    (measurable_const.sub hH.monotone.measurable)).aestronglyMeasurable) 1 (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (hH.le_one _))
        (sub_nonneg.mpr (hH.le_one _)))]
      nlinarith [hH.nonneg (x - y), hH.nonneg y, hH.le_one (x - y), hH.le_one y])

/-- Splitting `∫ t in Ioc a c, (1 - H (x - t)) * (1 - H t)` at `b ∈ [a, c]`. -/
private lemma setIntegral_surv_conv_split {H : ℝ → ℝ} (hH : IsCdf H) (x : ℝ) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ t in Ioc a c, (1 - H (x - t)) * (1 - H t) =
      (∫ t in Ioc a b, (1 - H (x - t)) * (1 - H t)) +
        ∫ t in Ioc b c, (1 - H (x - t)) * (1 - H t) := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (integrableOn_surv_conv_Ioc hH x a b) (integrableOn_surv_conv_Ioc hH x b c)]

/-- Lower bound `(1 - H (x - a)) * ∫ Ioc a b (1 - H) ≤ ∫ Ioc a b (1 - H (x - ·)) * (1 - H)`. -/
private lemma mul_setIntegral_le_surv_conv {H : ℝ → ℝ} (hH : IsCdf H) (x a b : ℝ) :
    (1 - H (x - a)) * ∫ t in Ioc a b, (1 - H t) ≤
      ∫ t in Ioc a b, (1 - H (x - t)) * (1 - H t) := by
  rw [← integral_const_mul]
  exact setIntegral_mono_on ((integrableOn_one_sub_cdf_Ioc hH a b).const_mul _)
    (integrableOn_surv_conv_Ioc hH x a b) measurableSet_Ioc fun t ht ↦
      mul_le_mul_of_nonneg_right (by linarith [hH.monotone (by linarith [ht.1] : x - t ≤ x - a)])
        (sub_nonneg.mpr (hH.le_one t))

/-- Splitting `∫ t in Ioi a, f t` at `b ≥ a`. -/
private lemma setIntegral_Ioi_split {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hint : IntegrableOn f (Ioi a) volume) :
    ∫ t in Ioi a, f t = (∫ t in Ioc a b, f t) + ∫ t in Ioi b, f t := by
  rw [← Ioc_union_Ioi_eq_Ioi hab, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hab))]

/-- Reflection symmetry of the survival convolution integral on `[a, b]`. -/
private lemma setIntegral_surv_conv_symm (H : ℝ → ℝ) (x : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ y in Ioc a b, (1 - H (x - y)) * (1 - H y) =
      ∫ u in Ioc (x - b) (x - a), (1 - H (x - u)) * (1 - H u) := by
  rw [← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le (sub_le_sub_left hab x)]
  simpa only [sub_sub_cancel, mul_comm] using intervalIntegral.integral_comp_sub_left
    (fun u ↦ (1 - H u) * (1 - H (x - u))) x (a := a) (b := b)

/-- Splitting `Ioc 0 x` at its midpoint doubles the integral over `Ioc 0 (x / 2)`. -/
private lemma setIntegral_surv_conv_eq_two_mul_half {H : ℝ → ℝ} (hH : IsCdf H) {x : ℝ}
    (hx : 0 ≤ x) :
    ∫ y in Ioc 0 x, (1 - H (x - y)) * (1 - H y) =
      2 * ∫ y in Ioc 0 (x / 2), (1 - H (x - y)) * (1 - H y) := by
  rw [setIntegral_surv_conv_split hH x (by linarith : (0 : ℝ) ≤ x / 2) (by linarith : x / 2 ≤ x),
    setIntegral_surv_conv_symm H x (by linarith : x / 2 ≤ x), sub_self,
    show x - x / 2 = x / 2 by ring, two_mul]

/-- The tail integral `∫ t in Ioi a, (1 - H t)` is strictly positive for any CDF with infinite
right endpoint and integrable survival function on `Ioi a`. -/
private lemma setIntegral_Ioi_one_sub_pos {H : ℝ → ℝ} (hH : IsCdf H)
    (hinf : HasInfiniteRightEndpoint H) {a : ℝ}
    (hint : IntegrableOn (fun y ↦ 1 - H y) (Ioi a) volume) :
    0 < ∫ y in Ioi a, (1 - H y) := by
  have hsub : Ioc a (a + 1) ⊆ Ioi a := fun _ hy ↦ hy.1
  have hconst : ∫ _ in Ioc a (a + 1), (1 - H (a + 1)) = 1 - H (a + 1) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, add_sub_cancel_left,
      ENNReal.toReal_ofReal zero_le_one, one_smul]
  have hle : 1 - H (a + 1) ≤ ∫ y in Ioc a (a + 1), (1 - H y) :=
    hconst ▸ setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (hint.mono_set hsub) measurableSet_Ioc fun _ hy ↦ by linarith [hH.monotone hy.2]
  exact (hinf.one_sub_pos (a + 1)).trans_le (hle.trans (setIntegral_mono_set hint
    (Eventually.of_forall fun _ ↦ sub_nonneg.mpr (hH.le_one _)) (Eventually.of_forall hsub)))

/-- Tail integrals of a nonnegative integrable function on `Ioi a` vanish at `+∞`. -/
private lemma tendsto_setIntegral_Ioi_zero {f : ℝ → ℝ} {a : ℝ}
    (hint : IntegrableOn f (Ioi a) volume) (hf : ∀ x, 0 ≤ f x) :
    Tendsto (fun b : ℝ ↦ ∫ t in Ioi b, f t) atTop (𝓝 0) := by
  have hconv : Tendsto (fun b : ℝ ↦ ∫ t in Ioi a, (Ioi b).indicator f t) atTop
      (𝓝 (∫ _ in Ioi a, (0 : ℝ))) :=
    tendsto_integral_filter_of_dominated_convergence f
      (Eventually.of_forall fun b ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun b ↦ ae_of_all _ fun t ↦ by
        by_cases ht : t ∈ Ioi b
        · rw [indicator_of_mem ht, Real.norm_of_nonneg (hf t)]
        · rw [indicator_of_notMem ht, norm_zero]; exact hf t) hint
      (ae_of_all _ fun t ↦ tendsto_const_nhds.congr' ((eventually_ge_atTop t).mono fun b hb ↦
        (indicator_of_notMem (by simp [not_lt.mpr hb]) f).symm))
  rw [integral_zero] at hconv
  exact hconv.congr' ((eventually_ge_atTop a).mono fun b hb ↦ by
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hb])

/-- Truncated integrals `∫ t in Ioc a b, f t` converge to `∫ t in Ioi a, f t` as `b → +∞`. -/
private lemma tendsto_setIntegral_Ioc_atTop {f : ℝ → ℝ} {a : ℝ}
    (hint : IntegrableOn f (Ioi a) volume) (hf : ∀ x, 0 ≤ f x) :
    Tendsto (fun b : ℝ ↦ ∫ t in Ioc a b, f t) atTop (𝓝 (∫ t in Ioi a, f t)) :=
  (by simpa using tendsto_const_nhds.sub (tendsto_setIntegral_Ioi_zero hint hf) :
    Tendsto (fun b : ℝ ↦ (∫ t in Ioi a, f t) - ∫ t in Ioi b, f t) atTop
      (𝓝 (∫ t in Ioi a, f t))).congr' ((eventually_ge_atTop a).mono fun b hb ↦ by
        linarith [setIntegral_Ioi_split hb hint])

/-- Every strongly subexponential cumulative distribution function is long-tailed. -/
theorem IsStrongSubexponential.isLongTailed {H : ℝ → ℝ} (hH : IsStrongSubexponential H) :
    IsLongTailed H := by
  obtain ⟨hCdf, hInf, hInt, hLim⟩ := hH
  refine isLongTailed_iff_pos_sub.mpr ⟨hCdf, hInf, fun y hy ↦ ?_⟩
  set m_y : ℝ := ∫ t in Ioc 0 y, (1 - H t)
  have hint_y : IntegrableOn (fun t ↦ 1 - H t) (Ioi y) volume :=
    hInt.mono_set (Ioi_subset_Ioi hy.le)
  have hm_split := setIntegral_Ioi_split hy.le hInt
  have htail_pos : 0 < ∫ t in Ioi y, (1 - H t) := setIntegral_Ioi_one_sub_pos hCdf hInf hint_y
  have hhalf_lim : Tendsto (fun x : ℝ ↦ 2 * ∫ t in Ioc y (x / 2), (1 - H t)) atTop
      (𝓝 (2 * ∫ t in Ioi y, (1 - H t))) :=
    ((tendsto_setIntegral_Ioc_atTop hint_y (fun t ↦ sub_nonneg.mpr (hCdf.le_one t))).comp
      (tendsto_id.atTop_div_const two_pos)).const_mul 2
  have hupper_lim : Tendsto
      (fun x : ℝ ↦ ((∫ t in Ioc 0 x, (1 - H (x - t)) * (1 - H t)) / (1 - H x) - 2 * m_y) /
        (2 * ∫ t in Ioc y (x / 2), (1 - H t))) atTop (𝓝 1) := by
    have hnum : Tendsto
        (fun x : ℝ ↦ (∫ t in Ioc 0 x, (1 - H (x - t)) * (1 - H t)) / (1 - H x) - 2 * m_y)
        atTop (𝓝 (2 * ∫ t in Ioi y, (1 - H t))) := by
      simpa [show 2 * (∫ t in Ioi (0 : ℝ), (1 - H t)) - 2 * m_y =
        2 * ∫ t in Ioi y, (1 - H t) by linarith] using hLim.sub_const (2 * m_y)
    simpa [Pi.div_def, div_self (mul_pos two_pos htail_pos).ne'] using
      hnum.div hhalf_lim (mul_pos two_pos htail_pos).ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Eventually.of_forall fun x ↦ (one_le_div (hInf.one_sub_pos x)).mpr
      (by linarith [hCdf.monotone (by linarith : x - y ≤ x)])) ?_
  filter_upwards [eventually_gt_atTop (2 * y),
    hhalf_lim.eventually (Ioi_mem_nhds (by linarith : ∫ t in Ioi y, (1 - H t) <
      2 * ∫ t in Ioi y, (1 - H t)))] with x hxy hden_pos
  have h1x : 0 < 1 - H x := hInf.one_sub_pos x
  have hconv_lb : 2 * ((1 - H x) * m_y) +
      2 * ((1 - H (x - y)) * ∫ t in Ioc y (x / 2), (1 - H t)) ≤
      ∫ t in Ioc 0 x, (1 - H (x - t)) * (1 - H t) := by
    rw [setIntegral_surv_conv_eq_two_mul_half hCdf (by linarith),
      setIntegral_surv_conv_split hCdf x hy.le (by linarith : y ≤ x / 2)]
    have hI1 := mul_setIntegral_le_surv_conv hCdf x 0 y; rw [sub_zero] at hI1
    linarith [mul_setIntegral_le_surv_conv hCdf x y (x / 2)]
  have hdiv := div_le_div_of_nonneg_right hconv_lb h1x.le
  rw [add_div, show 2 * ((1 - H x) * m_y) / (1 - H x) = 2 * m_y by field_simp [h1x.ne'],
    show 2 * ((1 - H (x - y)) * ∫ t in Ioc y (x / 2), (1 - H t)) / (1 - H x) =
      ((1 - H (x - y)) / (1 - H x)) * (2 * ∫ t in Ioc y (x / 2), (1 - H t)) by ring] at hdiv
  exact (le_div_iff₀ (htail_pos.trans hden_pos)).mpr (by linarith)

/-- Every strongly subexponential cumulative distribution function is O'Brien regular. -/
theorem IsStrongSubexponential.isOBrienRegular {H : ℝ → ℝ} (hH : IsStrongSubexponential H) :
    IsOBrienRegular H :=
  hH.isLongTailed.isOBrienRegular

/-- Quantitative middle-convolution bound for any threshold `A > 0` whose survival tail integral
satisfies `2 * ∫ t in Ioi A, (1 - H t) < ε`. -/
private lemma eventually_convolution_middle_lt_of_tail {H : ℝ → ℝ}
    (hH : IsStrongSubexponential H) {A ε : ℝ} (hA : 0 < A)
    (htail : 2 * ∫ t in Ioi A, (1 - H t) < ε) :
    ∀ᶠ x in atTop, (∫ t in Set.Ioc A (x - A), (1 - H t) * (1 - H (x - t))) / (1 - H x) < ε := by
  obtain ⟨hCdf, hInf, hInt, hLim⟩ := hH
  have hsplit_m := setIntegral_Ioi_split hA.le hInt
  have hdiff_lim : Tendsto
      (fun x : ℝ ↦ (∫ t in Ioc 0 x, (1 - H (x - t)) * (1 - H t)) / (1 - H x) -
        2 * ∫ t in Ioc 0 A, (1 - H t)) atTop (𝓝 (2 * ∫ t in Ioi A, (1 - H t))) := by
    simpa [show 2 * (∫ t in Ioi (0 : ℝ), (1 - H t)) - 2 * (∫ t in Ioc 0 A, (1 - H t)) =
      2 * ∫ t in Ioi A, (1 - H t) by linarith] using hLim.sub_const (2 * ∫ t in Ioc 0 A, (1 - H t))
  filter_upwards [eventually_gt_atTop (2 * A),
    hdiff_lim.eventually (Iio_mem_nhds htail)] with x hxA hbound
  have h1x : 0 < 1 - H x := hInf.one_sub_pos x
  have hmid_le : ∫ t in Ioc A (x - A), (1 - H t) * (1 - H (x - t)) ≤
      (∫ t in Ioc 0 x, (1 - H (x - t)) * (1 - H t)) -
        2 * ((1 - H x) * ∫ t in Ioc 0 A, (1 - H t)) := by
    have h1 := setIntegral_surv_conv_split hCdf x (a := 0) (b := x - A) (c := x)
      (by linarith) (by linarith)
    have h2 := setIntegral_surv_conv_split hCdf x hA.le (by linarith : A ≤ x - A)
    have hsym : ∫ t in Ioc (x - A) x, (1 - H (x - t)) * (1 - H t) =
        ∫ t in Ioc 0 A, (1 - H (x - t)) * (1 - H t) := by
      rw [setIntegral_surv_conv_symm H x (by linarith : x - A ≤ x), sub_self, sub_sub_cancel]
    have hI0A := mul_setIntegral_le_surv_conv hCdf x 0 A; rw [sub_zero] at hI0A
    have hcomm : ∫ t in Ioc A (x - A), (1 - H t) * (1 - H (x - t)) =
        ∫ t in Ioc A (x - A), (1 - H (x - t)) * (1 - H t) :=
      setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ mul_comm _ _
    linarith
  have hdiv := div_le_div_of_nonneg_right hmid_le h1x.le
  rw [sub_div, show 2 * ((1 - H x) * ∫ t in Ioc 0 A, (1 - H t)) / (1 - H x) =
    2 * ∫ t in Ioc 0 A, (1 - H t) by field_simp [h1x.ne']] at hdiv
  exact hdiv.trans_lt hbound

/-- **Middle-convolution negligibility** for strongly subexponential distributions: for every
`ε > 0`, there exists `A > 0` such that eventually
`(∫ t in Ioc A (x - A), (1 - H t) * (1 - H (x - t))) / (1 - H x) < ε`. -/
theorem IsStrongSubexponential.tendsto_convolution_middle_zero {H : ℝ → ℝ}
    (hH : IsStrongSubexponential H) {ε : ℝ} (hε : 0 < ε) :
    ∃ A > (0 : ℝ), ∀ᶠ x in atTop,
      (∫ t in Set.Ioc A (x - A), (1 - H t) * (1 - H (x - t))) / (1 - H x) < ε := by
  have htail0 : Tendsto (fun A : ℝ ↦ 2 * ∫ t in Ioi A, (1 - H t)) atTop (𝓝 0) := by
    simpa using (tendsto_setIntegral_Ioi_zero hH.2.2.1
      (fun t ↦ sub_nonneg.mpr (hH.1.le_one t))).const_mul 2
  obtain ⟨A, hA_pos, hA_small⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htail0.eventually (Iio_mem_nhds hε))).exists
  exact ⟨A, hA_pos, eventually_convolution_middle_lt_of_tail hH hA_pos hA_small⟩

/-- For a long-tailed CDF `H` and any `a ≤ b`, the boundary survival-convolution slice
`(∫ u in Ioc a b, (1 - H (X - u)) * (1 - H u)) / (1 - H X)` converges to
`∫ u in Ioc a b, (1 - H u)` as `X → +∞`. -/
private lemma tendsto_surv_conv_Ioc_div {H : ℝ → ℝ} (hlong : IsLongTailed H) (a b : ℝ) :
    Tendsto (fun X : ℝ ↦ (∫ u in Ioc a b, (1 - H (X - u)) * (1 - H u)) / (1 - H X))
      atTop (𝓝 (∫ u in Ioc a b, (1 - H u))) := by
  obtain ⟨hCdf, hInf, hLim⟩ := isLongTailed_iff.mp hlong
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (hLim a).mul_const (∫ u in Ioc a b, (1 - H u)))
    (by simpa using (hLim b).mul_const (∫ u in Ioc a b, (1 - H u)))
    (Eventually.of_forall fun X ↦ by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_setIntegral_le_surv_conv hCdf X a b)
        (hInf.one_sub_pos X).le)
    (Eventually.of_forall fun X ↦ by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (hInf.one_sub_pos X).le
      rw [← integral_const_mul]
      exact setIntegral_mono_on (integrableOn_surv_conv_Ioc hCdf X a b)
        ((integrableOn_one_sub_cdf_Ioc hCdf a b).const_mul _) measurableSet_Ioc fun u hu ↦
          mul_le_mul_of_nonneg_right
            (by linarith [hCdf.monotone (by linarith [hu.2] : X - b ≤ X - u)])
            (sub_nonneg.mpr (hCdf.le_one u)))

/-- Strong subexponentiality is invariant under arbitrary horizontal shifts `x ↦ H (x + c)`. -/
theorem IsStrongSubexponential.shift {H : ℝ → ℝ} (hH : IsStrongSubexponential H) (c : ℝ) :
    IsStrongSubexponential (fun x ↦ H (x + c)) := by
  have hlong := hH.isLongTailed
  obtain ⟨hCdf, hInf, hInt, hLim⟩ := hH
  have hCdf_c : IsCdf (fun x ↦ H (x + c)) := by
    simpa [sub_neg_eq_add] using hCdf.comp_sub_div (-c) one_pos
  have hInf_c : HasInfiniteRightEndpoint (fun x ↦ H (x + c)) :=
    hasInfiniteRightEndpoint_iff.mpr fun x ↦ hasInfiniteRightEndpoint_iff.mp hInf (x + c)
  have hInt_Ioi_c : IntegrableOn (fun u ↦ 1 - H u) (Ioi c) volume := by
    rcases le_total 0 c with hc | hc
    · exact hInt.mono_set (Ioi_subset_Ioi hc)
    · rw [← Ioc_union_Ioi_eq_Ioi hc]; exact (integrableOn_one_sub_cdf_Ioc hCdf c 0).union hInt
  have hmp := measurePreserving_add_right volume c
  have hemb := (MeasurableEquiv.addRight c).measurableEmbedding
  have hpre_Ioi : (fun y : ℝ ↦ y + c) ⁻¹' Ioi c = Ioi 0 := by ext y; simp
  refine ⟨hCdf_c, hInf_c, hpre_Ioi ▸ (hmp.integrableOn_comp_preimage hemb).mpr hInt_Ioi_c, ?_⟩
  rw [show ∫ y in Ioi (0 : ℝ), (1 - H (y + c)) = ∫ u in Ioi c, (1 - H u) from
    hpre_Ioi ▸ hmp.setIntegral_preimage_emb hemb (fun u ↦ 1 - H u) (Ioi c)]
  have hcore : Tendsto
      (fun X : ℝ ↦ (∫ u in Ioc c (X - c), (1 - H (X - u)) * (1 - H u)) / (1 - H X))
      atTop (𝓝 (2 * ∫ u in Ioi c, (1 - H u))) := by
    rcases le_total 0 c with hc | hc
    · have hsplit_m := setIntegral_Ioi_split hc hInt
      have hsub := hLim.sub ((tendsto_surv_conv_Ioc_div hlong 0 c).const_mul 2)
      rw [show 2 * (∫ u in Ioi (0 : ℝ), (1 - H u)) - 2 * (∫ u in Ioc 0 c, (1 - H u)) =
        2 * ∫ u in Ioi c, (1 - H u) by linarith] at hsub
      refine hsub.congr' ((eventually_gt_atTop (2 * c)).mono fun X hX ↦ ?_)
      have h1 := setIntegral_surv_conv_split hCdf X (a := 0) (b := X - c) (c := X)
        (by linarith) (by linarith)
      have h2 := setIntegral_surv_conv_split hCdf X hc (by linarith : c ≤ X - c)
      have hsym : ∫ u in Ioc (X - c) X, (1 - H (X - u)) * (1 - H u) =
          ∫ u in Ioc 0 c, (1 - H (X - u)) * (1 - H u) := by
        rw [setIntegral_surv_conv_symm H X (by linarith : X - c ≤ X), sub_self, sub_sub_cancel]
      field_simp [(hInf.one_sub_pos X).ne']; linarith
    · have hsplit_m := setIntegral_Ioi_split hc hInt_Ioi_c
      have hadd := hLim.add ((tendsto_surv_conv_Ioc_div hlong c 0).const_mul 2)
      rw [show 2 * (∫ u in Ioi (0 : ℝ), (1 - H u)) + 2 * (∫ u in Ioc c 0, (1 - H u)) =
        2 * ∫ u in Ioi c, (1 - H u) by linarith] at hadd
      refine hadd.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun X hX ↦ ?_)
      have h1 := setIntegral_surv_conv_split hCdf X (a := c) (b := X) (c := X - c)
        (by linarith) (by linarith)
      have h2 := setIntegral_surv_conv_split hCdf X hc hX.le
      have hsym : ∫ u in Ioc X (X - c), (1 - H (X - u)) * (1 - H u) =
          ∫ u in Ioc c 0, (1 - H (X - u)) * (1 - H u) := by
        rw [setIntegral_surv_conv_symm H X (by linarith : X ≤ X - c), sub_self, sub_sub_cancel]
      field_simp [(hInf.one_sub_pos X).ne']; linarith
  have hshift_core := (hcore.mul (((isLongTailed_iff.mp hlong).2.2 c).inv₀ one_ne_zero)).comp
    (tendsto_atTop_add_const_right _ (2 * c) tendsto_id)
  simp only [inv_one, mul_one] at hshift_core
  refine hshift_core.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only [Function.comp_apply, id_eq]
  have hpre_Ioc : (fun y : ℝ ↦ y + c) ⁻¹' Ioc c (x + c) = Ioc 0 x := by
    ext y; simp only [mem_preimage, mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hsub_eq : ∫ y in Ioc 0 x, (1 - H (x - y + c)) * (1 - H (y + c)) =
      ∫ u in Ioc c (x + 2 * c - c), (1 - H (x + 2 * c - u)) * (1 - H u) := by
    rw [show x + 2 * c - c = x + c by ring, ← hmp.setIntegral_preimage_emb hemb
      (fun u ↦ (1 - H (x + 2 * c - u)) * (1 - H u)) (Ioc c (x + c)), hpre_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
      rw [show x + 2 * c - (y + c) = x - y + c by ring]
  rw [hsub_eq, show x + 2 * c - c = x + c by ring, inv_div]
  exact div_mul_div_cancel₀ (hInf.one_sub_pos (x + 2 * c)).ne'

/-- Positive witness: every Pareto distribution `paretoMeasure x₀ α` with `0 < x₀` and `1 < α` is
strongly subexponential. -/
theorem isStrongSubexponential_cdf_paretoMeasure {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 < α) :
    IsStrongSubexponential (cdf (paretoMeasure x₀ α)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  let H : ℝ → ℝ := cdf (paretoMeasure x₀ α)
  have hCdf : IsCdf H := isCdf_cdf _
  have hInf : HasInfiniteRightEndpoint H := hasInfiniteRightEndpoint_cdf_paretoMeasure hx₀ hα0
  have hInt : IntegrableOn (fun y ↦ 1 - H y) (Ioi (0 : ℝ)) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi hx₀.le]; refine (integrableOn_one_sub_cdf_Ioc hCdf 0 x₀).union ?_
    refine IntegrableOn.congr_fun
      (((integrableOn_Ioi_rpow_iff (s := -α) hx₀).mpr (by linarith)).const_mul (x₀ ^ α))
      (fun y hy ↦ ?_) measurableSet_Ioi
    simp only [H, cdf_paretoMeasure_eq hx₀ hα0 y, ite_eq_right (not_lt.mpr hy.le), sub_sub_cancel]
    rw [div_rpow hx₀.le (hx₀.trans hy).le, rpow_neg (hx₀.trans hy).le, div_eq_mul_inv]
  refine ⟨hCdf, hInf, hInt, ?_⟩
  have hdom : Tendsto (fun x : ℝ ↦ ∫ y in Ioi (0 : ℝ),
      (Ioc 0 (x / 2)).indicator (fun y ↦ ((1 - H (x - y)) / (1 - H x)) * (1 - H y)) y)
      atTop (𝓝 (∫ y in Ioi (0 : ℝ), (1 - H y))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ (2 : ℝ) ^ α * (1 - H y))
      (Eventually.of_forall fun x ↦ (((measurable_const.sub (hCdf.monotone.measurable.comp
        (measurable_const.sub measurable_id))).div_const _).mul
        (measurable_const.sub hCdf.monotone.measurable) |>.indicator
          measurableSet_Ioc).aestronglyMeasurable) ?_ (hInt.const_mul _) ?_
    · filter_upwards [eventually_ge_atTop (2 * x₀)] with x hx; refine ae_of_all _ fun y ↦ ?_
      by_cases hy : y ∈ Ioc 0 (x / 2)
      · rw [indicator_of_mem hy]
        have hx0 : x₀ ≤ x := by linarith
        have hxy : x₀ ≤ x - y := by linarith [hy.2]
        have h1x_pos : 0 < 1 - H x := hInf.one_sub_pos x
        have h1y_nn : 0 ≤ 1 - H y := sub_nonneg.mpr (hCdf.le_one y)
        rw [Real.norm_of_nonneg (mul_nonneg
          (div_nonneg (sub_nonneg.mpr (hCdf.le_one _)) h1x_pos.le) h1y_nn)]
        refine mul_le_mul_of_nonneg_right ((div_le_iff₀ h1x_pos).mpr ?_) h1y_nn
        simp only [H, cdf_paretoMeasure_eq hx₀ hα0 (x - y), cdf_paretoMeasure_eq hx₀ hα0 x,
          ite_eq_right (not_lt.mpr hxy), ite_eq_right (not_lt.mpr hx0), sub_sub_cancel]
        have hratio : x₀ / (x - y) ≤ 2 * (x₀ / x) := by
          rw [mul_div_assoc', div_le_div_iff₀ (hx₀.trans_le hxy) (hx₀.trans_le hx0)]
          nlinarith [hy.2]
        exact (rpow_le_rpow (div_nonneg hx₀.le (hx₀.trans_le hxy).le) hratio hα0.le).trans_eq
          (mul_rpow zero_le_two (div_nonneg hx₀.le (hx₀.trans_le hx0).le))
      · rw [indicator_of_notMem hy, norm_zero]
        exact mul_nonneg (rpow_nonneg zero_le_two α) (sub_nonneg.mpr (hCdf.le_one y))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy_pos : 0 < y)
      have hpow : Tendsto (fun x : ℝ ↦ ((1 - y / x)⁻¹) ^ α) atTop (𝓝 1) := by
        simpa [Function.comp_def] using
          ((continuousAt_rpow_const _ _ (Or.inl one_ne_zero)).tendsto).comp
            (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
              (tendsto_const_nhds.div_atTop tendsto_id)).inv₀ (by norm_num) :
              Tendsto (fun x : ℝ ↦ (1 - y / x)⁻¹) atTop (𝓝 1))
      have hlim_y : Tendsto (fun x : ℝ ↦ (x / (x - y)) ^ α * (1 - H y)) atTop (𝓝 (1 - H y)) := by
        simpa using (hpow.mul_const (1 - H y)).congr' ((eventually_gt_atTop y).mono fun x hxy ↦ by
          congr 2; field_simp [(hy_pos.trans hxy).ne', (sub_pos.mpr hxy).ne'])
      refine hlim_y.congr' ((eventually_gt_atTop (max (2 * y) (x₀ + y))).mono fun x hx ↦ ?_)
      have hxy : x₀ ≤ x - y := by linarith [(le_max_right (2 * y) (x₀ + y)).trans_lt hx]
      have hx0 : x₀ ≤ x := by linarith [(le_max_left (2 * y) (x₀ + y)).trans_lt hx]
      dsimp only
      rw [indicator_of_mem (⟨hy_pos, by linarith [(le_max_left (2 * y) (x₀ + y)).trans_lt hx]⟩ :
        y ∈ Ioc 0 (x / 2))]
      simp only [H, cdf_paretoMeasure_eq hx₀ hα0 (x - y), cdf_paretoMeasure_eq hx₀ hα0 x,
        ite_eq_right (not_lt.mpr hxy), ite_eq_right (not_lt.mpr hx0), sub_sub_cancel,
        ← div_rpow (div_nonneg hx₀.le (hx₀.trans_le hxy).le)
          (div_nonneg hx₀.le (hx₀.trans_le hx0).le)]
      congr 2; field_simp [hx₀.ne', (hx₀.trans_le hxy).ne', (hx₀.trans_le hx0).ne']
  refine (hdom.const_mul 2).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  change 2 * ∫ y in Ioi (0 : ℝ),
      (Ioc 0 (x / 2)).indicator (fun y ↦ (1 - H (x - y)) / (1 - H x) * (1 - H y)) y =
    (∫ y in Ioc 0 x, (1 - H (x - y)) * (1 - H y)) / (1 - H x)
  rw [setIntegral_surv_conv_eq_two_mul_half hCdf hx.le, mul_div_assoc,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
  simp_rw [div_mul_eq_mul_div, integral_div]

/-- Negative witness: no exponential distribution `expMeasure r` (`r > 0`) is strongly
subexponential (it fails to be long-tailed). -/
theorem not_isStrongSubexponential_cdf_expMeasure {r : ℝ} (hr : 0 < r) :
    ¬ IsStrongSubexponential (cdf (expMeasure r)) := fun h ↦ by
  have hlim : Tendsto (fun x : ℝ ↦ (1 - cdf (expMeasure r) (x - 1)) / (1 - cdf (expMeasure r) x))
      atTop (𝓝 (Real.exp r)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
      dsimp only
      rw [cdf_expMeasure_eq hr (x - 1), cdf_expMeasure_eq hr x,
        ite_eq_left (by linarith : (0 : ℝ) ≤ x - 1), ite_eq_left (by linarith : (0 : ℝ) ≤ x),
        sub_sub_cancel, sub_sub_cancel, ← Real.exp_sub]
      congr 1; ring)
  linarith [tendsto_nhds_unique ((isLongTailed_iff.mp h.isLongTailed).2.2 1) hlim,
    Real.add_one_lt_exp hr.ne']

end StrongSubexponential

/-! ### 2. Unconditional Stationary Tail Dominance for Long-Tailed Increments -/

section StationaryTailDominance

/-- Coordinate increments under `walkStepLaw μZ` are mutually independent. -/
theorem iIndepFun_eval_walkStepLaw (μZ : Measure ℝ) [IsProbabilityMeasure μZ] :
    iIndepFun (fun n (ω : WalkStepSpace) ↦ ω n) (walkStepLaw μZ) := by
  rw [walkStepLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id

/-- One-dimensional right-tail measure of coordinate `n` under `walkStepLaw μZ`. -/
private lemma walkStepLaw_eval_preimage_Ioi (μZ : Measure ℝ) [IsProbabilityMeasure μZ] (n : ℕ)
    (c : ℝ) : walkStepLaw μZ ((fun ω : WalkStepSpace ↦ ω n) ⁻¹' Ioi c) = μZ (Ioi c) := by
  rw [← Measure.map_apply (measurable_pi_apply n) measurableSet_Ioi,
    (hasLaw_eval_walkStepLaw μZ n).map_eq]

/-- Finite Bonferroni lower bound for the real measure of a finite union of measurable sets. -/
private lemma bonferroni_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n)) (N : ℕ) :
    (∑ n ∈ Finset.range N, P.real (A n)) -
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i, P.real (A i ∩ A j) ≤
      P.real (⋃ n ∈ Finset.range N, A n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    let U : Set Ω := ⋃ n ∈ Finset.range N, A n
    have hunion : (⋃ n ∈ Finset.range (N + 1), A n) = U ∪ A N := by
      ext ω; simp [U, Finset.mem_range, le_iff_lt_or_eq, or_comm]
    have hadd := measureReal_union_add_inter (μ := P) (s := U) (hA N) (measure_ne_top P U)
      (measure_ne_top P (A N))
    have hinter_le : P.real (U ∩ A N) ≤ ∑ j ∈ Finset.range N, P.real (A N ∩ A j) := by
      rw [show U ∩ A N = ⋃ j ∈ Finset.range N, (A N ∩ A j) by ext ω; simp [U, and_comm]]
      exact measureReal_biUnion_finset_le (Finset.range N) (fun j ↦ A N ∩ A j)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hunion]; linarith

/-- For any negative-drift probability law `μZ`, the stationary Lindley measure `π_L` dominates
the right tail of `μZ`: `1 - cdf μZ x ≤ 1 - cdf (lindleyStationaryMeasure μZ) x`. -/
theorem one_sub_cdf_le_one_sub_cdf_lindleyStationaryMeasure {μZ : Measure ℝ}
    [IsProbabilityMeasure μZ] (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) (x : ℝ) :
    1 - cdf μZ x ≤ 1 - cdf (lindleyStationaryMeasure μZ) x := by
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, ← Measure.measureReal_Ioi_eq_one_sub_cdf,
    lindleyStationaryMeasure_def,
    map_measureReal_apply measurable_lindleyAllTimeSup measurableSet_Ioi,
    Measure.real, ← walkStepLaw_eval_preimage_Ioi μZ 0 x]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_bddAbove_range_walkPartialSum hint hneg] with ω hbdd hω
  exact (walkPartialSum_one ω ▸ hω : x < walkPartialSum 1 ω).trans_le
    (lindleyAllTimeSup_def ω ▸ le_ciSup hbdd 1)

/-- **Unconditional stationary tail dominance for long-tailed increments**: if `μZ` has finite
negative mean and a long-tailed CDF, then `(1 - cdf μZ x) / (1 - cdf π_L x) → 0` as `x → +∞`. -/
theorem tendsto_one_sub_cdf_div_one_sub_cdf_lindleyStationaryMeasure_zero {μZ : Measure ℝ}
    [IsProbabilityMeasure μZ] (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (hlong : IsLongTailed (cdf μZ)) :
    Tendsto (fun x ↦ (1 - cdf μZ x) / (1 - cdf (lindleyStationaryMeasure μZ) x))
      atTop (𝓝 0) := by
  have hInf : HasInfiniteRightEndpoint (cdf μZ) := (isLongTailed_iff.mp hlong).2.1
  let P := walkStepLaw μZ
  let πL := lindleyStationaryMeasure μZ
  have hindep := iIndepFun_eval_walkStepLaw μZ
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (4 / ε)
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h ↦ by
    subst h; simp only [Nat.cast_zero] at hN_gt; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hε]
  have hC_ex : ∀ n : ℕ, ∃ C : ℝ, (3 / 4 : ℝ) ≤ P.real {ω | -C ≤ walkPartialSum n ω} := fun n ↦ by
    have hunion : (⋃ k : ℕ, {ω : WalkStepSpace | -(k : ℝ) ≤ walkPartialSum n ω}) = Set.univ := by
      ext ω; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      obtain ⟨k, hk⟩ := exists_nat_ge (-walkPartialSum n ω); exact ⟨k, by linarith⟩
    have hlim : Tendsto (fun k : ℕ ↦ P {ω | -(k : ℝ) ≤ walkPartialSum n ω}) atTop (𝓝 1) := by
      rw [← measure_univ (μ := P), ← hunion]
      exact tendsto_measure_iUnion_atTop fun _ _ hmn _ h ↦
        show -(_ : ℝ) ≤ walkPartialSum n _ from (neg_le_neg (Nat.cast_le.mpr hmn)).trans h
    have hlim_r : Tendsto (fun k : ℕ ↦ P.real {ω | -(k : ℝ) ≤ walkPartialSum n ω}) atTop (𝓝 1) := by
      simpa only [Measure.real, Function.comp_def, ENNReal.toReal_one] using
        (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hlim
    obtain ⟨k, hk⟩ := (hlim_r.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))).exists
    exact ⟨k, hk.le⟩
  choose C_fn hC_fn using hC_ex
  let C : ℝ := (Finset.range N).sup' (Finset.nonempty_range_iff.mpr hN_pos.ne') C_fn
  have hC_ge (n : ℕ) (hn : n ∈ Finset.range N) :
      (3 / 4 : ℝ) ≤ P.real {ω | -C ≤ walkPartialSum n ω} :=
    (hC_fn n).trans (measureReal_mono fun _ h ↦ (neg_le_neg (Finset.le_sup' C_fn hn)).trans h)
  have htail0 : Tendsto (fun x : ℝ ↦ 1 - cdf μZ (x + C)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_cdf_atTop μZ).comp (tendsto_atTop_add_const_right _ C tendsto_id))
  filter_upwards [htail0.eventually (Iio_mem_nhds
      (div_pos (by positivity : (0 : ℝ) < (1 / 4) * N) (by positivity : (0 : ℝ) < (N : ℝ) ^ 2))),
    ((isLongTailed_iff_add.mp hlong).2.2 C).eventually
      (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with x hsmall hlong_x
  have h1x_pos : 0 < 1 - cdf μZ x := hInf.one_sub_pos x
  have h1xC_pos : 0 < 1 - cdf μZ (x + C) := hInf.one_sub_pos (x + C)
  have h1pi_pos : 0 < 1 - cdf πL x :=
    h1x_pos.trans_le (one_sub_cdf_le_one_sub_cdf_lindleyStationaryMeasure hint hneg x)
  let A (n : ℕ) : Set WalkStepSpace := {ω | -C ≤ walkPartialSum n ω ∧ x + C < ω n}
  have hA_meas (n : ℕ) : MeasurableSet (A n) :=
    (measurableSet_le measurable_const (measurable_walkPartialSum n)).inter
      (measurableSet_lt measurable_const (measurable_pi_apply n))
  have hA_prob (n : ℕ) : P.real (A n) =
      P.real {ω | -C ≤ walkPartialSum n ω} * (1 - cdf μZ (x + C)) := by
    have hind_n : IndepFun (walkPartialSum n) (fun ω : WalkStepSpace ↦ ω n) P := by
      have hsum : walkPartialSum n = (fun v : Fin n → ℝ ↦ ∑ i : Fin n, v i) ∘
          (fun ω (i : Fin n) ↦ ω i) := by
        ext ω; simp [walkPartialSum_def, Fin.sum_univ_eq_sum_range]
      exact hsum ▸ (hindep.indepFun_prefix measurable_pi_apply n).comp
        (Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i) measurable_id
    rw [Measure.real, show A n = walkPartialSum n ⁻¹' Ici (-C) ∩
        (fun ω : WalkStepSpace ↦ ω n) ⁻¹' Ioi (x + C) from rfl,
      hind_n.measure_inter_preimage_eq_mul _ _ measurableSet_Ici measurableSet_Ioi,
      walkStepLaw_eval_preimage_Ioi, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
      Measure.measureReal_Ioi_eq_one_sub_cdf]; rfl
  have hA_inter {i j : ℕ} (hij : i ≠ j) : P.real (A i ∩ A j) ≤ (1 - cdf μZ (x + C)) ^ 2 := by
    refine (measureReal_mono (show A i ∩ A j ⊆ (fun ω : WalkStepSpace ↦ ω i) ⁻¹' Ioi (x + C) ∩
      (fun ω : WalkStepSpace ↦ ω j) ⁻¹' Ioi (x + C) from
      fun _ ⟨hi, hj⟩ ↦ ⟨hi.2, hj.2⟩)).trans_eq ?_
    rw [Measure.real, (hindep.indepFun hij).measure_inter_preimage_eq_mul _ _
      measurableSet_Ioi measurableSet_Ioi, walkStepLaw_eval_preimage_Ioi,
      walkStepLaw_eval_preimage_Ioi, ENNReal.toReal_mul, ← Measure.real,
      Measure.measureReal_Ioi_eq_one_sub_cdf, sq]
  have hunion_le : P.real (⋃ n ∈ Finset.range N, A n) ≤ 1 - cdf πL x := by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf]
    dsimp only [πL]
    rw [lindleyStationaryMeasure_def,
      map_measureReal_apply measurable_lindleyAllTimeSup measurableSet_Ioi]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_bddAbove_range_walkPartialSum hint hneg] with ω hbdd hmem
    obtain ⟨n, _, hn⟩ := mem_iUnion₂.mp hmem
    have hgt : x < walkPartialSum (n + 1) ω := by rw [walkPartialSum_succ]; linarith [hn.1, hn.2]
    exact hgt.trans_le (lindleyAllTimeSup_def ω ▸ le_ciSup hbdd (n + 1))
  have hbonf := (bonferroni_lower_bound A hA_meas N).trans hunion_le
  have hsum_lb : (3 / 4 : ℝ) * N * (1 - cdf μZ (x + C)) ≤ ∑ n ∈ Finset.range N, P.real (A n) := by
    calc (3 / 4 : ℝ) * N * (1 - cdf μZ (x + C))
        = ∑ _n ∈ Finset.range N, (3 / 4 : ℝ) * (1 - cdf μZ (x + C)) := by simp; ring
      _ ≤ ∑ n ∈ Finset.range N, P.real (A n) := Finset.sum_le_sum fun n hn ↦ by
          rw [hA_prob n]; exact mul_le_mul_of_nonneg_right (hC_ge n hn) h1xC_pos.le
  have hpair_ub : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i, P.real (A i ∩ A j) ≤
      (N : ℝ) ^ 2 * (1 - cdf μZ (x + C)) ^ 2 := by
    calc ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i, P.real (A i ∩ A j)
        ≤ ∑ i ∈ Finset.range N, ∑ _j ∈ Finset.range i, (1 - cdf μZ (x + C)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦
            hA_inter (Finset.mem_range.mp hj).ne'
      _ ≤ ∑ _i ∈ Finset.range N, (N : ℝ) * (1 - cdf μZ (x + C)) ^ 2 :=
          Finset.sum_le_sum fun i hi ↦ by
            simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hi).le) (sq_nonneg _)
      _ = (N : ℝ) ^ 2 * (1 - cdf μZ (x + C)) ^ 2 := by simp [sq]; ring
  have hquad : (N : ℝ) ^ 2 * (1 - cdf μZ (x + C)) ≤ (1 / 4 : ℝ) * N := by
    linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)).mp hsmall]
  have hpi_lb : (1 / 4 : ℝ) * N * (1 - cdf μZ x) ≤ 1 - cdf πL x := by
    have h1 : (1 / 2 : ℝ) * (1 - cdf μZ x) < 1 - cdf μZ (x + C) := (lt_div_iff₀ h1x_pos).mp hlong_x
    have hmul := mul_le_mul_of_nonneg_right hquad h1xC_pos.le
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg h1x_pos.le h1pi_pos.le)]
  refine (div_lt_iff₀ h1pi_pos).mpr ?_
  have h4 : 4 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN_gt
  nlinarith

end StationaryTailDominance

/-! ### 3. Cycle-Maximum Tail Asymptotics for Strong Subexponential Increments -/

section CycleMaxTailAsymptotics

/-- Under negative drift, the expected zero-started walk cycle length is at least `1`. -/
theorem one_le_integral_lindleyWalkCycleLen {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    1 ≤ ∫ ω, (lindleyWalkCycleLen ω : ℝ) ∂walkStepLaw μZ := by
  rw [integral_lindleyWalkCycleLen hint hneg]
  exact (one_le_inv₀ (lindleyStationaryMeasure_real_singleton_zero_pos hint hneg)).mpr
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))

/-- Kac occupation-time total `∑' n, walkStepLaw μZ {n < τ} = (π_L {0})⁻¹`. -/
private lemma tsum_walkStepLaw_lt_firstReturn {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    (∑' n : ℕ, walkStepLaw μZ {ω | (n : WithTop ℕ) < lindleyFirstReturnWalk ω}) =
      (lindleyStationaryMeasure μZ {0})⁻¹ := by
  simpa only [mem_univ, and_true, measure_univ, mul_one] using
    tsum_walkStepLaw_lt_firstReturn_and_mem hint hneg MeasurableSet.univ

/-- Summation identity `∑' n, (walkStepLaw μZ).real {n < τ} = ∫ τ` under negative drift. -/
private lemma tsum_measureReal_lt_lindleyFirstReturnWalk {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    (∑' n : ℕ, (walkStepLaw μZ).real {ω | (n : WithTop ℕ) < lindleyFirstReturnWalk ω}) =
      ∫ ω, (lindleyWalkCycleLen ω : ℝ) ∂walkStepLaw μZ := by
  have hocc := tsum_walkStepLaw_lt_firstReturn hint hneg
  have hsum_ne_top : (∑' n : ℕ, walkStepLaw μZ
      {ω | (n : WithTop ℕ) < lindleyFirstReturnWalk ω}) ≠ ⊤ :=
    hocc ▸ (ENNReal.inv_lt_top.mpr (lindleyStationaryMeasure_singleton_zero_pos hint hneg)).ne
  rw [integral_lindleyWalkCycleLen hint hneg, Measure.real, ← ENNReal.toReal_inv, ← hocc,
    ENNReal.tsum_toReal_eq fun n ↦ ne_top_of_le_ne_top hsum_ne_top (le_tsum _ n)]
  rfl

/-- Summability of `n ↦ (walkStepLaw μZ).real {n < τ}` under negative drift. -/
private lemma summable_measureReal_lt_lindleyFirstReturnWalk {μZ : Measure ℝ}
    [IsProbabilityMeasure μZ] (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    Summable fun n : ℕ ↦
      (walkStepLaw μZ).real {ω | (n : WithTop ℕ) < lindleyFirstReturnWalk ω} :=
  ENNReal.summable_toReal <| (tsum_walkStepLaw_lt_firstReturn hint hneg) ▸
    (ENNReal.inv_lt_top.mpr (lindleyStationaryMeasure_singleton_zero_pos hint hneg)).ne

/-- Measurability of `walkPartialSum j` (`j ≤ n`) in `blockSigma` of `Iio n`. -/
theorem measurable_blockSigma_walkPartialSum {j n : ℕ} (hj : j ≤ n) :
    Measurable[blockSigma (fun k (ω : WalkStepSpace) ↦ ω k) (Iio n)] (walkPartialSum j) := by
  rw [funext (fun ω ↦ walkPartialSum_def j ω)]
  exact Finset.measurable_fun_sum _ fun i hi ↦
    measurable_blockSigma_of_mem (Z := fun k (ω : WalkStepSpace) ↦ ω k)
      (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)

/-- Independence factorization for a `blockSigma (Iio n)`-measurable event and `{c < ω n}`. -/
private lemma walkStepLaw_inter_eval_Ioi {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    {n : ℕ} {S : Set WalkStepSpace}
    (hS : MeasurableSet[blockSigma (fun k (ω : WalkStepSpace) ↦ ω k) (Iio n)] S) (c : ℝ) :
    walkStepLaw μZ (S ∩ {ω : WalkStepSpace | c < ω n}) = walkStepLaw μZ S * μZ (Ioi c) := by
  have hI : Indep (blockSigma (fun k (ω : WalkStepSpace) ↦ ω k) (Iio n))
      (blockSigma (fun k (ω : WalkStepSpace) ↦ ω k) {n}) (walkStepLaw μZ) :=
    indep_blockSigma_of_disjoint (iIndepFun_eval_walkStepLaw μZ) measurable_pi_apply
      (disjoint_singleton_right.mpr self_notMem_Iio)
  rw [(Indep_iff _ _ _).mp hI _ _ hS (measurableSet_lt measurable_const
    (measurable_blockSigma_of_mem (Z := fun k (ω : WalkStepSpace) ↦ ω k) (mem_singleton n))),
    ← walkStepLaw_eval_preimage_Ioi μZ n c]; rfl

/-- The event `{(n : WithTop ℕ) < lindleyFirstReturnWalk ω}` is measurable in `blockSigma` of the
first `n` increments `Iio n`. -/
private lemma measurableSet_blockSigma_lt_lindleyFirstReturnWalk (n : ℕ) :
    MeasurableSet[blockSigma (fun k (ω : WalkStepSpace) ↦ ω k) (Iio n)]
      {ω : WalkStepSpace | (n : WithTop ℕ) < lindleyFirstReturnWalk ω} := by
  rw [show {ω : WalkStepSpace | (n : WithTop ℕ) < lindleyFirstReturnWalk ω} =
      ⋂ j ∈ Finset.Icc 1 n, {ω | 0 < walkPartialSum j ω} by
    ext ω; simp [lt_lindleyFirstReturnWalk_iff]]
  exact Finset.measurableSet_biInter _ fun j hj ↦
    measurableSet_lt measurable_const
      (measurable_blockSigma_walkPartialSum (Finset.mem_Icc.mp hj).2)

/-- Ambient measurability of `{(n : WithTop ℕ) < lindleyFirstReturnWalk ω}`. -/
private lemma measurableSet_lt_lindleyFirstReturnWalk (n : ℕ) :
    MeasurableSet {ω : WalkStepSpace | (n : WithTop ℕ) < lindleyFirstReturnWalk ω} :=
  blockSigma_le (Iio n) (fun k _ ↦ measurable_pi_apply k) _
    (measurableSet_blockSigma_lt_lindleyFirstReturnWalk n)

/-- Pointwise nonnegativity of `lindleyWalkCycleMax`. -/
theorem lindleyWalkCycleMax_nonneg (ω : WalkStepSpace) : 0 ≤ lindleyWalkCycleMax ω := by
  rw [lindleyWalkCycleMax_def, lindleyWindowMax_def]
  split_ifs with h
  · simpa using Finset.le_sup' (fun j ↦ walkPartialSum j ω) (Finset.mem_Ico.mpr ⟨le_rfl, h⟩)
  · exact le_rfl

/-- Pointwise upper bound `lindleyWalkCycleMax ω ≤ ∑ n < τ(ω), max 0 (ω n)`. -/
private lemma lindleyWalkCycleMax_le_sum_posPart (ω : WalkStepSpace) :
    lindleyWalkCycleMax ω ≤ ∑ n ∈ Finset.range (lindleyWalkCycleLen ω), max 0 (ω n) := by
  rw [lindleyWalkCycleMax_def, lindleyWindowMax_def]
  split_ifs with h
  · refine Finset.sup'_le _ _ fun j hj ↦ ?_
    calc walkPartialSum j ω = ∑ i ∈ Finset.range j, ω i := walkPartialSum_def j ω
      _ ≤ ∑ i ∈ Finset.range j, max 0 (ω i) :=
          Finset.sum_le_sum fun i _ ↦ le_max_right 0 (ω i)
      _ ≤ ∑ i ∈ Finset.range (lindleyWalkCycleLen ω), max 0 (ω i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Finset.mem_Ico.mp hj).2.le)
            fun _ _ _ ↦ le_max_left 0 _
  · exact Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _

/-- Under finite negative drift, `lindleyWalkCycleMax` is integrable under `walkStepLaw μZ` (by
Wald's domination `M_τ ≤ ∑_{n < τ} Z_n^+`), and its upper-tail function `z ↦ P(M_τ > z)` is
integrable on `(0, ∞)`. -/
theorem integrable_lindleyWalkCycleMax {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    Integrable lindleyWalkCycleMax (walkStepLaw μZ) := by
  let P := walkStepLaw μZ
  have hint_pos : Integrable (fun z : ℝ ↦ max 0 z) μZ := (integrable_const (0 : ℝ)).sup hint
  refine ⟨measurable_lindleyWalkCycleMax.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ lindleyWalkCycleMax_nonneg)]
  let indFn (n : ℕ) (ω : WalkStepSpace) : ℝ≥0∞ :=
    {ω' : WalkStepSpace | (n : WithTop ℕ) < lindleyFirstReturnWalk ω'}.indicator
      (fun ω' ↦ ENNReal.ofReal (max 0 (ω' n))) ω
  have hle_ae : ∀ᵐ ω ∂P, ENNReal.ofReal (lindleyWalkCycleMax ω) ≤ ∑' n : ℕ, indFn n ω := by
    filter_upwards [ae_lindleyFirstReturnWalk_ne_top hint hneg] with ω hfin
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hlen : lindleyWalkCycleLen ω = m := by
      rw [lindleyWalkCycleLen_def, ← hm, WithTop.untopD_coe]
    calc ENNReal.ofReal (lindleyWalkCycleMax ω)
        ≤ ENNReal.ofReal (∑ n ∈ Finset.range m, max 0 (ω n)) :=
          ENNReal.ofReal_le_ofReal (hlen ▸ lindleyWalkCycleMax_le_sum_posPart ω)
      _ = ∑ n ∈ Finset.range m, ENNReal.ofReal (max 0 (ω n)) :=
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ le_max_left 0 _
      _ ≤ ∑' n : ℕ, indFn n ω := (sum_le_tsum (Finset.range m)).trans_eq' <|
          Finset.sum_congr rfl fun n hn ↦ indicator_of_mem
            (show (n : WithTop ℕ) < lindleyFirstReturnWalk ω from
              hm ▸ WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hn)) _
  refine lt_of_le_of_lt (lintegral_mono_ae hle_ae) ?_
  have hindFn_meas (n : ℕ) : Measurable (indFn n) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.max (measurable_pi_apply n))).indicator
      (measurableSet_lt_lindleyFirstReturnWalk n)
  rw [lintegral_tsum fun n ↦ (hindFn_meas n).aemeasurable]
  have hterm (n : ℕ) : (∫⁻ ω, indFn n ω ∂P) =
      P {ω | (n : WithTop ℕ) < lindleyFirstReturnWalk ω} *
        ∫⁻ z, ENNReal.ofReal (max 0 z) ∂μZ := by
    let E : Set WalkStepSpace := {ω | (n : WithTop ℕ) < lindleyFirstReturnWalk ω}
    have hind_n : IndepFun (E.indicator fun _ ↦ (1 : ℝ≥0∞))
        (fun ω : WalkStepSpace ↦ ENNReal.ofReal (max 0 (ω n))) P :=
      ProbabilityTheory.indep_of_indep_of_le
        (indep_blockSigma_of_disjoint (iIndepFun_eval_walkStepLaw μZ) measurable_pi_apply
          (disjoint_singleton_right.mpr self_notMem_Iio))
        (measurable_const.indicator (measurableSet_blockSigma_lt_lindleyFirstReturnWalk n)).comap_le
        (ENNReal.measurable_ofReal.comp (measurable_const.max (measurable_blockSigma_of_mem
          (Z := fun k (ω : WalkStepSpace) ↦ ω k) (mem_singleton n)))).comap_le
    rw [show (∫⁻ ω, indFn n ω ∂P) = ∫⁻ ω, (E.indicator (fun _ ↦ (1 : ℝ≥0∞)) *
          fun ω' : WalkStepSpace ↦ ENNReal.ofReal (max 0 (ω' n))) ω ∂P from
        lintegral_congr fun ω ↦ by by_cases hω : ω ∈ E <;> simp [indFn, E, hω],
      lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
        (f := E.indicator fun _ ↦ (1 : ℝ≥0∞))
        (g := fun ω : WalkStepSpace ↦ ENNReal.ofReal (max 0 (ω n)))
        (measurable_const.indicator (measurableSet_lt_lindleyFirstReturnWalk n))
        (ENNReal.measurable_ofReal.comp (measurable_const.max (measurable_pi_apply n))) hind_n,
      lintegral_indicator (measurableSet_lt_lindleyFirstReturnWalk n), lintegral_const,
      Measure.restrict_apply_univ, one_mul]
    congr 1; rw [← (hasLaw_eval_walkStepLaw μZ n).map_eq]
    exact (lintegral_map (ENNReal.measurable_ofReal.comp (measurable_const.max measurable_id))
      (measurable_pi_apply n)).symm
  rw [tsum_congr hterm, ENNReal.tsum_mul_right, tsum_walkStepLaw_lt_firstReturn hint hneg]
  exact ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.mpr (lindleyStationaryMeasure_singleton_zero_pos hint hneg))
    hint_pos.lintegral_lt_top

/-- Integrability of the cycle-maximum survival function `z ↦ P.real {z < M_τ}` on `(0, ∞)`. -/
theorem integrableOn_measureReal_lt_lindleyWalkCycleMax {μZ : Measure ℝ}
    [IsProbabilityMeasure μZ] (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    IntegrableOn (fun z : ℝ ↦ (walkStepLaw μZ).real {ω | z < lindleyWalkCycleMax ω})
      (Ioi (0 : ℝ)) volume := by
  let P := walkStepLaw μZ
  refine ⟨((Antitone.measurable fun _ _ h₁₂ ↦ measure_mono fun _ h ↦
    lt_of_le_of_lt h₁₂ h).ennreal_toReal).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ measureReal_nonneg),
    show (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (P.real {ω | z < lindleyWalkCycleMax ω})) =
      ∫⁻ z in Ioi (0 : ℝ), P {ω | z < lindleyWalkCycleMax ω} from
      setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ENNReal.ofReal_toReal (measure_ne_top P _),
    ← lintegral_eq_lintegral_meas_lt P (ae_of_all _ lindleyWalkCycleMax_nonneg)
      measurable_lindleyWalkCycleMax.aemeasurable]
  exact (integrable_lindleyWalkCycleMax hint hneg).lintegral_lt_top

/-- For an antitone nonnegative integrable function `g` on `(0, ∞)`, `A * g A → 0` as `A → +∞`. -/
theorem tendsto_mul_zero_of_antitone_integrableOn {g : ℝ → ℝ}
    (hant : Antitone g) (hnn : ∀ x, 0 ≤ g x) (hint : IntegrableOn g (Ioi (0 : ℝ)) volume) :
    Tendsto (fun A : ℝ ↦ A * g A) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ((tendsto_setIntegral_Ioi_zero hint hnn).comp
      (tendsto_id.atTop_div_const two_pos)).const_mul 2)
    ((eventually_gt_atTop (0 : ℝ)).mono fun A hA ↦ mul_nonneg hA.le (hnn A)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
  have hsub : Ioc (A / 2) A ⊆ Ioi (A / 2) := fun _ hz ↦ hz.1
  have hconst : ∫ _ in Ioc (A / 2) A, g A = (A / 2) * g A := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, show A - A / 2 = A / 2 by ring,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  have hle1 : (A / 2) * g A ≤ ∫ z in Ioc (A / 2) A, g z :=
    hconst ▸ setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (hint.mono_set (hsub.trans (Ioi_subset_Ioi (by linarith)))) measurableSet_Ioc
      fun z hz ↦ hant hz.2
  have hle2 := setIntegral_mono_set (hint.mono_set (Ioi_subset_Ioi (by linarith)))
    (Eventually.of_forall hnn) (Eventually.of_forall hsub)
  linarith

/-- **Asymptotic lower bound for `lindleyWalkCycleMax`**: under negative drift and infinite right
endpoint, for every `ε > 0`, eventually
`(1 - ε) * μ * (1 - cdf μZ x) ≤ (walkStepLaw μZ).real {ω | x < lindleyWalkCycleMax ω}`. -/
theorem eventually_le_measureReal_lindleyWalkCycleMax {μZ : Measure ℝ}
    [IsProbabilityMeasure μZ] (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (hInf : HasInfiniteRightEndpoint (cdf μZ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop,
      (1 - ε) * (∫ ω, (lindleyWalkCycleLen ω : ℝ) ∂walkStepLaw μZ) * (1 - cdf μZ x) ≤
        (walkStepLaw μZ).real {ω | x < lindleyWalkCycleMax ω} := by
  let P := walkStepLaw μZ
  let μ := ∫ ω, (lindleyWalkCycleLen ω : ℝ) ∂P
  have hμ_pos : 0 < μ := zero_lt_one.trans_le (one_le_integral_lindleyWalkCycleLen hint hneg)
  have hsum_lim : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, P.real {ω | (n : WithTop ℕ) < lindleyFirstReturnWalk ω})
      atTop (𝓝 μ) := by
    rw [show μ = ∑' n : ℕ, P.real {ω | (n : WithTop ℕ) < lindleyFirstReturnWalk ω} from
      (tsum_measureReal_lt_lindleyFirstReturnWalk hint hneg).symm]
    exact (summable_measureReal_lt_lindleyFirstReturnWalk hint hneg).hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (hsum_lim.eventually
    (Ioi_mem_nhds (by nlinarith : (1 - ε / 2) * μ < μ))).exists
  let F_ev (n : ℕ) (x : ℝ) : Set WalkStepSpace :=
    {ω | (n : WithTop ℕ) < lindleyFirstReturnWalk ω ∧ ∀ j ≤ n, walkPartialSum j ω ≤ x}
  have hF_blk (n : ℕ) (x : ℝ) :
      MeasurableSet[blockSigma (fun k (ω : WalkStepSpace) ↦ ω k) (Iio n)] (F_ev n x) := by
    rw [show F_ev n x = {ω | (n : WithTop ℕ) < lindleyFirstReturnWalk ω} ∩
      ⋂ j ∈ Finset.range (n + 1), {ω | walkPartialSum j ω ≤ x} by ext ω; simp [F_ev]]
    exact (measurableSet_blockSigma_lt_lindleyFirstReturnWalk n).inter
      (Finset.measurableSet_biInter _ fun j hj ↦ measurableSet_le
        (measurable_blockSigma_walkPartialSum (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        measurable_const)
  have hF_meas (n : ℕ) (x : ℝ) : MeasurableSet (F_ev n x) :=
    blockSigma_le (Iio n) (fun k _ ↦ measurable_pi_apply k) _ (hF_blk n x)
  have hF_lim (n : ℕ) : Tendsto (fun x : ℝ ↦ P.real (F_ev n x)) atTop
      (𝓝 (P.real {ω | (n : WithTop ℕ) < lindleyFirstReturnWalk ω})) := by
    have hseq : Tendsto (fun k : ℕ ↦ P (F_ev n (k : ℝ))) atTop
        (𝓝 (P {ω | (n : WithTop ℕ) < lindleyFirstReturnWalk ω})) := by
      have hunion : (⋃ k : ℕ, F_ev n (k : ℝ)) =
          {ω | (n : WithTop ℕ) < lindleyFirstReturnWalk ω} := by
        ext ω; simp only [mem_iUnion, F_ev, mem_ofPred_eq]
        refine ⟨fun ⟨_, h⟩ ↦ h.1, fun hlt ↦ ?_⟩
        obtain ⟨k, hk⟩ := exists_nat_ge ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          fun j ↦ walkPartialSum j ω)
        exact ⟨k, hlt, fun j hj ↦ (Finset.le_sup' (fun i ↦ walkPartialSum i ω)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans hk⟩
      exact hunion ▸ tendsto_measure_iUnion_atTop fun _ _ hab _ hω ↦
        ⟨hω.1, fun j hj ↦ (hω.2 j hj).trans (Nat.cast_le.mpr hab)⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (((ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp hseq).comp
        tendsto_nat_floor_atTop) tendsto_const_nhds
      ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ measureReal_mono fun _ hω ↦
        ⟨hω.1, fun j hj ↦ (hω.2 j hj).trans (Nat.floor_le hx)⟩)
      (Eventually.of_forall fun _ ↦ measureReal_mono fun _ hω ↦ hω.1)
  have hsum_F_lim (M : ℕ) : Tendsto (fun x : ℝ ↦ ∑ n ∈ Finset.range M, P.real (F_ev n x)) atTop
      (𝓝 (∑ n ∈ Finset.range M, P.real {ω | (n : WithTop ℕ) < lindleyFirstReturnWalk ω})) := by
    induction M with
    | zero => simp
    | succ k ih => simpa only [Finset.sum_range_succ] using ih.add (hF_lim k)
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    (hsum_F_lim N).eventually (Ioi_mem_nhds
      (lt_trans (by nlinarith : (1 - ε) * μ < (1 - ε / 2) * μ) hN))] with x hx0 hsum_x
  let E_ev (n : ℕ) : Set WalkStepSpace := F_ev n x ∩ {ω | x < ω n}
  have hE_prob (n : ℕ) : P.real (E_ev n) = P.real (F_ev n x) * (1 - cdf μZ x) := by
    rw [Measure.real, show E_ev n = F_ev n x ∩ {ω | x < ω n} from rfl,
      walkStepLaw_inter_eval_Ioi (hF_blk n x) x, ENNReal.toReal_mul, ← Measure.real,
      ← Measure.real, Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hSn_nonneg {n : ℕ} {ω : WalkStepSpace}
      (hlt : (n : WithTop ℕ) < lindleyFirstReturnWalk ω) : 0 ≤ walkPartialSum n ω := by
    cases n with
    | zero => simp
    | succ m => exact (lt_lindleyFirstReturnWalk_iff.mp hlt (m + 1)
        (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩)).le
  have hE_disj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) E_ev := by
    have haux {i j : ℕ} (hlt : i < j) {ω : WalkStepSpace} (hi : ω ∈ E_ev i) (hj : ω ∈ E_ev j) :
        False := by
      have hi2 : x < ω i := hi.2
      exact (show x < walkPartialSum (i + 1) ω by
        rw [walkPartialSum_succ]; linarith [hSn_nonneg hi.1.1]).not_ge (hj.1.2 (i + 1) hlt)
    exact fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦
      (lt_or_gt_of_ne hij).elim (fun h ↦ haux h hi hj) (fun h ↦ haux h hj hi)
  have hE_sub : (⋃ n ∈ Finset.range N, E_ev n) ≤ᵐ[P] {ω | x < lindleyWalkCycleMax ω} := by
    filter_upwards [ae_lindleyFirstReturnWalk_ne_top hint hneg] with ω hfin hmem
    obtain ⟨n, _, hn⟩ := mem_iUnion₂.mp hmem
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hn2 : x < ω n := hn.2
    have hgt : x < walkPartialSum (n + 1) ω := by
      rw [walkPartialSum_succ]; linarith [hSn_nonneg hn.1.1]
    have hpos_m : ((n + 1 : ℕ) : WithTop ℕ) < lindleyFirstReturnWalk ω :=
      lt_lindleyFirstReturnWalk_iff.mpr fun j hj ↦ by
        rcases lt_or_eq_of_le (Finset.mem_Icc.mp hj).2 with hlt_jn | rfl
        · exact lt_lindleyFirstReturnWalk_iff.mp hn.1.1 j
            (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, Nat.le_of_lt_succ hlt_jn⟩)
        · linarith
    have hlt_m : n + 1 < m := WithTop.coe_lt_coe.mp (by rwa [← hm] at hpos_m)
    change x < lindleyWalkCycleMax ω
    rw [lindleyWalkCycleMax_def, show lindleyWalkCycleLen ω = m by
        rw [lindleyWalkCycleLen_def, ← hm, WithTop.untopD_coe],
      lindleyWindowMax_def, dite_eq_left (Nat.zero_lt_of_lt hlt_m)]
    exact hgt.trans_le (Finset.le_sup' (fun j ↦ walkPartialSum j ω)
      (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hlt_m⟩))
  calc (1 - ε) * μ * (1 - cdf μZ x)
      ≤ (∑ n ∈ Finset.range N, P.real (F_ev n x)) * (1 - cdf μZ x) :=
        mul_le_mul_of_nonneg_right hsum_x.le (hInf.one_sub_pos x).le
    _ = ∑ n ∈ Finset.range N, P.real (E_ev n) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ (hE_prob n).symm
    _ = P.real (⋃ n ∈ Finset.range N, E_ev n) :=
        (measureReal_biUnion_finset hE_disj fun n _ ↦
          (hF_meas n x).inter (measurableSet_lt measurable_const (measurable_pi_apply n))).symm
    _ ≤ P.real {ω | x < lindleyWalkCycleMax ω} :=
        ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hE_sub)

/-- Iterating `shift ℝ` preserves `walkStepLaw μZ`. -/
theorem measurePreserving_shift_iterate_walkStepLaw (μZ : Measure ℝ)
    [IsProbabilityMeasure μZ] (m : ℕ) :
    MeasurePreserving ((shift ℝ)^[m]) (walkStepLaw μZ) (walkStepLaw μZ) :=
  (walkStepLaw_def μZ ▸ (Measure.ergodic_shift_infinitePi_const μZ).toMeasurePreserving).iterate m

/-- Partial-sum addition identity along `(shift ℝ)^[m]`. -/
theorem walkPartialSum_add_shift_iterate (m k : ℕ) (ω : WalkStepSpace) :
    walkPartialSum (m + k) ω = walkPartialSum m ω + walkPartialSum k ((shift ℝ)^[m] ω) := by
  rw [walkPartialSum_def, walkPartialSum_def, walkPartialSum_def, Finset.sum_range_add]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [shift_iterate_apply, Nat.add_comm]

/-- Measurability of `(shift ℝ)^[d]` from `blockSigma (Ici d)` to the ambient `WalkStepSpace`. -/
theorem measurable_blockSigma_Ici_shift_iterate (d : ℕ) :
    Measurable[blockSigma (fun k (ω : WalkStepSpace) ↦ ω k) (Ici d),
      (inferInstance : MeasurableSpace WalkStepSpace)] ((shift ℝ)^[d]) := by
  rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun i ↦ ?_
  rw [MeasurableSpace.comap_comp, show ((fun ω : WalkStepSpace ↦ ω i) ∘ (shift ℝ)^[d]) =
    fun ω ↦ ω (d + i) by ext ω; simp [shift_iterate_apply, Nat.add_comm]]
  exact (measurable_blockSigma_of_mem (Z := fun k (ω : WalkStepSpace) ↦ ω k)
    (show d + i ∈ Ici d by simp)).comap_le

/-- First exit event `{σ_A = m + 1 ∧ m < τ}` where the walk exits `[0, A]` at step `m + 1`
strictly before returning to `(−∞, 0]`. -/
def firstExitAboveEvent (A : ℝ) (m : ℕ) : Set WalkStepSpace :=
  {ω | (m : WithTop ℕ) < lindleyFirstReturnWalk ω ∧
    (∀ j ∈ Finset.Icc 1 m, walkPartialSum j ω ≤ A) ∧ A < walkPartialSum (m + 1) ω}

/-- Definitional unfolding of `ProbabilityTheory.firstExitAboveEvent`. -/
@[grind =]
theorem firstExitAboveEvent_def (A : ℝ) (m : ℕ) :
    firstExitAboveEvent A m =
      {ω | (m : WithTop ℕ) < lindleyFirstReturnWalk ω ∧
        (∀ j ∈ Finset.Icc 1 m, walkPartialSum j ω ≤ A) ∧ A < walkPartialSum (m + 1) ω} := by rfl

/-- Pairwise disjointness of `firstExitAboveEvent A m` in `m : ℕ`. -/
theorem pairwise_disjoint_firstExitAboveEvent (A : ℝ) :
    Pairwise fun m₁ m₂ : ℕ ↦ Disjoint (firstExitAboveEvent A m₁) (firstExitAboveEvent A m₂) := by
  have haux {a b : ℕ} (hlt : a < b) {ω : WalkStepSpace}
      (h₁ : ω ∈ firstExitAboveEvent A a) (h₂ : ω ∈ firstExitAboveEvent A b) : False :=
    h₁.2.2.not_ge (h₂.2.1 (a + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos a, hlt⟩))
  exact fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    (lt_or_gt_of_ne hne).elim (fun h ↦ haux h h₁ h₂) (fun h ↦ haux h h₂ h₁)

/-- `firstExitAboveEvent A m` is measurable with respect to `blockSigma` on `Iio (m + 1)`. -/
theorem measurableSet_blockSigma_firstExitAboveEvent (A : ℝ) (m : ℕ) :
    MeasurableSet[blockSigma (fun k (ω : WalkStepSpace) ↦ ω k) (Iio (m + 1))]
      (firstExitAboveEvent A m) := by
  rw [show firstExitAboveEvent A m = {ω | (m : WithTop ℕ) < lindleyFirstReturnWalk ω} ∩
      ((⋂ j ∈ Finset.Icc 1 m, {ω | walkPartialSum j ω ≤ A}) ∩
        {ω | A < walkPartialSum (m + 1) ω}) by ext ω; simp [firstExitAboveEvent]]
  exact (blockSigma_mono (Iio_subset_Iio (Nat.le_succ m)) _
    (measurableSet_blockSigma_lt_lindleyFirstReturnWalk m)).inter
      ((Finset.measurableSet_biInter _ fun j hj ↦ measurableSet_le
        (measurable_blockSigma_walkPartialSum ((Finset.mem_Icc.mp hj).2.trans (Nat.le_succ m)))
        measurable_const).inter
      (measurableSet_lt measurable_const (measurable_blockSigma_walkPartialSum le_rfl)))

/-- Ambient measurability of `firstExitAboveEvent A m`. -/
theorem measurableSet_firstExitAboveEvent (A : ℝ) (m : ℕ) :
    MeasurableSet (firstExitAboveEvent A m) :=
  blockSigma_le (Iio (m + 1)) (fun k _ ↦ measurable_pi_apply k) _
    (measurableSet_blockSigma_firstExitAboveEvent A m)

/-- The union `⋃ m, firstExitAboveEvent A m` has measure at most `P {A < M_τ}` for `0 ≤ A`. -/
theorem measure_iUnion_firstExitAboveEvent_le {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) {A : ℝ} (hA : 0 ≤ A) :
    walkStepLaw μZ (⋃ m : ℕ, firstExitAboveEvent A m) ≤
      walkStepLaw μZ {ω | A < lindleyWalkCycleMax ω} := by
  refine measure_mono_ae ?_
  filter_upwards [ae_lindleyFirstReturnWalk_ne_top hint hneg] with ω hfin hmem
  obtain ⟨m, hm⟩ := mem_iUnion.mp hmem
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hpos_m1 : ((m + 1 : ℕ) : WithTop ℕ) < lindleyFirstReturnWalk ω :=
    lt_lindleyFirstReturnWalk_iff.mpr fun j hj ↦ by
      rcases lt_or_eq_of_le (Finset.mem_Icc.mp hj).2 with hlt_jm | rfl
      · exact lt_lindleyFirstReturnWalk_iff.mp hm.1 j
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, Nat.le_of_lt_succ hlt_jm⟩)
      · exact hA.trans_lt hm.2.2
  have hlt_md : m + 1 < d := WithTop.coe_lt_coe.mp (by rwa [← hd] at hpos_m1)
  change A < lindleyWalkCycleMax ω
  rw [lindleyWalkCycleMax_def, show lindleyWalkCycleLen ω = d by
      rw [lindleyWalkCycleLen_def, ← hd, WithTop.untopD_coe],
    lindleyWindowMax_def, dite_eq_left (Nat.zero_lt_of_lt hlt_md)]
  exact hm.2.2.trans_le (Finset.le_sup' (fun j ↦ walkPartialSum j ω)
    (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hlt_md⟩))

/-- **Kac overshoot tail bound** at exit from `[0, A]`: for `0 ≤ A` and any `z : ℝ`, the
probability of exiting `[0, A]` before `τ` with overshoot `S_{σ_A} > z` is at most
`μ * (1 - cdf μZ (z - A))`. -/
theorem measureReal_iUnion_firstExitAboveEvent_gt_le {μZ : Measure ℝ}
    [IsProbabilityMeasure μZ] (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    {A : ℝ} (hA : 0 ≤ A) (z : ℝ) :
    (walkStepLaw μZ).real
        (⋃ m : ℕ, (firstExitAboveEvent A m ∩ {ω | z < walkPartialSum (m + 1) ω})) ≤
      (∫ ω, (lindleyWalkCycleLen ω : ℝ) ∂walkStepLaw μZ) * (1 - cdf μZ (z - A)) := by
  let P := walkStepLaw μZ
  have hterm_le (m : ℕ) :
      P (firstExitAboveEvent A m ∩ {ω | z < walkPartialSum (m + 1) ω}) ≤
        P {ω | (m : WithTop ℕ) < lindleyFirstReturnWalk ω} * μZ (Ioi (z - A)) := by
    have hsub : firstExitAboveEvent A m ∩ {ω | z < walkPartialSum (m + 1) ω} ⊆
        {ω | (m : WithTop ℕ) < lindleyFirstReturnWalk ω} ∩ {ω | z - A < ω m} := by
      rintro ω ⟨hE, hgt⟩; refine ⟨hE.1, ?_⟩; change z - A < ω m
      have hSm_le : walkPartialSum m ω ≤ A := by
        cases m with
        | zero => simpa using hA
        | succ k => exact hE.2.1 (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, le_rfl⟩)
      have hgt0 : z < walkPartialSum (m + 1) ω := hgt
      rw [walkPartialSum_succ] at hgt0; linarith
    exact (measure_mono hsub).trans_eq
      (walkStepLaw_inter_eval_Ioi (measurableSet_blockSigma_lt_lindleyFirstReturnWalk m) (z - A))
  have hsum_le : P (⋃ m : ℕ, (firstExitAboveEvent A m ∩ {ω | z < walkPartialSum (m + 1) ω})) ≤
      ((lindleyStationaryMeasure μZ {0})⁻¹) * μZ (Ioi (z - A)) := by
    rw [measure_iUnion (fun _ _ hne ↦ (pairwise_disjoint_firstExitAboveEvent A hne).mono
        inter_subset_left inter_subset_left) fun m ↦ (measurableSet_firstExitAboveEvent A m).inter
        (measurableSet_lt measurable_const (measurable_walkPartialSum (m + 1)))]
    exact (tsum_le_tsum hterm_le).trans_eq
      (by rw [ENNReal.tsum_mul_right, tsum_walkStepLaw_lt_firstReturn hint hneg])
  have hreal := ENNReal.toReal_mono (ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.mpr (lindleyStationaryMeasure_singleton_zero_pos hint hneg))
    (measure_lt_top μZ _)).ne hsum_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv,
    show (lindleyStationaryMeasure μZ {0}).toReal⁻¹ =
      ((lindleyStationaryMeasure μZ).real {0})⁻¹ from rfl,
    ← integral_lindleyWalkCycleLen hint hneg,
    show (μZ (Ioi (z - A))).toReal = μZ.real (Ioi (z - A)) from rfl,
    Measure.measureReal_Ioi_eq_one_sub_cdf] at hreal
  exact hreal

/-- Weak descending ladder drop `Δ_0(ω) = (-S_{τ(ω)}(ω))_+ ∈ ℝ≥0` of the zero-started walk. -/
def lindleyFirstLadderDrop (ω : WalkStepSpace) : ℝ≥0 :=
  Real.toNNReal (-walkPartialSum (lindleyWalkCycleLen ω) ω)

/-- Definitional unfolding of `ProbabilityTheory.lindleyFirstLadderDrop`. -/
@[grind =]
theorem lindleyFirstLadderDrop_def (ω : WalkStepSpace) :
    lindleyFirstLadderDrop ω = Real.toNNReal (-walkPartialSum (lindleyWalkCycleLen ω) ω) := by rfl

/-- Measurability of `lindleyFirstLadderDrop`. -/
theorem measurable_lindleyFirstLadderDrop : Measurable lindleyFirstLadderDrop := by
  refine measurable_real_toNNReal.comp (Measurable.neg fun s hs ↦ ?_)
  rw [show (fun ω : WalkStepSpace ↦ walkPartialSum (lindleyWalkCycleLen ω) ω) ⁻¹' s =
    ⋃ b : ℕ, lindleyWalkCycleLen ⁻¹' {b} ∩ walkPartialSum b ⁻¹' s by ext ω; simp]
  exact MeasurableSet.iUnion fun b ↦
    (measurable_lindleyWalkCycleLen (.singleton b)).inter (measurable_walkPartialSum b hs)

/-- Under negative drift, `(P.map lindleyFirstLadderDrop) {0} < 1`. -/
theorem map_lindleyFirstLadderDrop_singleton_zero_lt_one {μZ : Measure ℝ}
    [IsProbabilityMeasure μZ] (hneg : ∫ z, z ∂μZ < 0) :
    (Measure.map lindleyFirstLadderDrop (walkStepLaw μZ)) {0} < 1 := by
  let P := walkStepLaw μZ
  have hneg_pos : 0 < μZ (Iio 0) := by
    by_contra h0
    have hae : ∀ᵐ z ∂μZ, (0 : ℝ) ≤ z := by
      rw [ae_iff, show {z : ℝ | ¬ (0 : ℝ) ≤ z} = Iio 0 by ext z; simp]
      exact nonpos_iff_eq_zero.mp (not_lt.mp h0)
    linarith [integral_nonneg_of_ae hae]
  have hω0_pos : 0 < P {ω : WalkStepSpace | ω 0 < 0} := by
    rwa [show {ω : WalkStepSpace | ω 0 < 0} = (fun ω : WalkStepSpace ↦ ω 0) ⁻¹' Iio 0 from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Iio,
      (hasLaw_eval_walkStepLaw μZ 0).map_eq]
  have hsub : {ω : WalkStepSpace | ω 0 < 0} ⊆
      (lindleyFirstLadderDrop ⁻¹' ({0} : Set ℝ≥0))ᶜ := by
    intro ω (hω0 : ω 0 < 0); simp only [mem_compl_iff, mem_preimage, mem_singleton_iff]
    have hτ1 : lindleyFirstReturnWalk ω = ((1 : ℕ) : WithTop ℕ) := by
      refine le_antisymm ?_ ?_
      · rw [lindleyFirstReturnWalk_def]; refine hittingAfter_le_of_mem le_rfl ?_
        change lindleyWait 0 ω (fun _ ↦ 0) 1 = 0
        rw [lindleyWait_zero_interarrival_succ, lindleyWait_zero, lindleyStep_apply, zero_add]
        exact max_eq_left hω0.le
      · by_contra hlt
        have h0 : lindleyFirstReturnWalk ω ≤ ((0 : ℕ) : WithTop ℕ) := by
          cases h : lindleyFirstReturnWalk ω with
          | top => exact absurd (h ▸ hlt) (by simp)
          | coe k =>
            have hk : k < 1 := WithTop.coe_lt_coe.mp (h ▸ not_le.mp hlt)
            exact WithTop.coe_le_coe.mpr (by omega)
        rw [lindleyFirstReturnWalk_def] at h0
        obtain ⟨j, ⟨hj1, hj0⟩, _⟩ := (hittingAfter_le_iff (i := 0)).mp h0; omega
    rw [lindleyFirstLadderDrop,
      show lindleyWalkCycleLen ω = 1 by rw [lindleyWalkCycleLen_def, hτ1]; rfl, walkPartialSum_one]
    exact (Real.toNNReal_pos.mpr (neg_pos.mpr hω0)).ne'
  rw [Measure.map_apply measurable_lindleyFirstLadderDrop (measurableSet_singleton 0)]
  by_contra hge1
  exact hω0_pos.ne' (measure_mono_null hsub <|
    (prob_compl_eq_zero_iff (measurable_lindleyFirstLadderDrop (.singleton 0))).mpr
      (le_antisymm prob_le_one (not_lt.mp hge1)))

/-- `{lindleyWalkCycleLen ω = c}` (`1 ≤ c`) is measurable in `blockSigma` on `Iio c`. -/
private lemma measurableSet_blockSigma_lindleyWalkCycleLen_eq {c : ℕ} (hc : 1 ≤ c) :
    MeasurableSet[blockSigma (fun k (ω : WalkStepSpace) ↦ ω k) (Iio c)]
      {ω : WalkStepSpace | lindleyWalkCycleLen ω = c} := by
  have heq : {ω : WalkStepSpace | lindleyWalkCycleLen ω = c} =
      {ω | ((c - 1 : ℕ) : WithTop ℕ) < lindleyFirstReturnWalk ω} ∩
        {ω | walkPartialSum c ω ≤ 0} := by
    ext ω; simp only [mem_ofPred_eq, mem_inter_iff]; constructor
    · intro hlen
      have hfin : lindleyFirstReturnWalk ω = (c : WithTop ℕ) := by
        rw [lindleyWalkCycleLen_def] at hlen
        cases h : lindleyFirstReturnWalk ω with
        | top => simp [h] at hlen; omega
        | coe m => rw [h, WithTop.untopD_coe] at hlen; exact congrArg ((↑) : ℕ → WithTop ℕ) hlen
      have hlt : ((c - 1 : ℕ) : WithTop ℕ) < lindleyFirstReturnWalk ω := by
        rw [hfin]; exact WithTop.coe_lt_coe.mpr (Nat.sub_lt hc zero_lt_one)
      refine ⟨hlt, by_contra fun hpos ↦
        (hfin ▸ lt_lindleyFirstReturnWalk_iff.mpr fun j hj ↦ ?_).false⟩
      rcases lt_or_eq_of_le (Finset.mem_Icc.mp hj).2 with hjlt | rfl
      · exact lt_lindleyFirstReturnWalk_iff.mp hlt j
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, Nat.le_sub_one_of_lt hjlt⟩)
      · exact not_le.mp hpos
    · rintro ⟨hlt, hle0⟩
      have hle_c : lindleyFirstReturnWalk ω ≤ (c : WithTop ℕ) := by_contra fun hgt ↦
        (lt_lindleyFirstReturnWalk_iff.mp (not_le.mp hgt) c
          (Finset.mem_Icc.mpr ⟨hc, le_rfl⟩)).not_ge hle0
      have hfin : lindleyFirstReturnWalk ω = (c : WithTop ℕ) := by
        cases h : lindleyFirstReturnWalk ω with
        | top => exact absurd (h ▸ hle_c) (by simp)
        | coe m =>
          have h1 : c - 1 < m := WithTop.coe_lt_coe.mp (h ▸ hlt)
          have h2 : m ≤ c := WithTop.coe_le_coe.mp (h ▸ hle_c)
          exact congrArg ((↑) : ℕ → WithTop ℕ) (by omega)
      rw [lindleyWalkCycleLen_def, hfin]; rfl
  rw [heq]
  exact (blockSigma_mono (Iio_subset_Iio (Nat.sub_le c 1)) _
    (measurableSet_blockSigma_lt_lindleyFirstReturnWalk (c - 1))).inter
      (measurableSet_le (measurable_blockSigma_walkPartialSum le_rfl) measurable_const)

/-- Event that the walk hits `(z, ∞)` by step `K` strictly before hitting `(−∞, −y]`. -/
def walkCrossBeforeNegWithin (K : ℕ) (y z : ℝ) : Set WalkStepSpace :=
  {ω | ∃ k ∈ Finset.Icc 1 K, (∀ i ∈ Finset.Icc 1 k, -y < walkPartialSum i ω) ∧
    z < walkPartialSum k ω}

/-- Definitional unfolding of `ProbabilityTheory.walkCrossBeforeNegWithin`. -/
@[grind =]
theorem walkCrossBeforeNegWithin_def (K : ℕ) (y z : ℝ) :
    walkCrossBeforeNegWithin K y z =
      {ω | ∃ k ∈ Finset.Icc 1 K, (∀ i ∈ Finset.Icc 1 k, -y < walkPartialSum i ω) ∧
        z < walkPartialSum k ω} := by rfl

/-- Measurability of `walkCrossBeforeNegWithin K y z`. -/
theorem measurableSet_walkCrossBeforeNegWithin (K : ℕ) (y z : ℝ) :
    MeasurableSet (walkCrossBeforeNegWithin K y z) := by
  rw [show walkCrossBeforeNegWithin K y z = ⋃ k ∈ Finset.Icc 1 K,
      ((⋂ i ∈ Finset.Icc 1 k, {ω | -y < walkPartialSum i ω}) ∩ {ω | z < walkPartialSum k ω}) by
    ext ω; simp only [walkCrossBeforeNegWithin, mem_ofPred_eq, mem_iUnion, mem_inter_iff,
      mem_iInter, exists_prop]]
  exact Finset.measurableSet_biUnion _ fun k _ ↦
    (Finset.measurableSet_biInter _ fun i _ ↦
      measurableSet_lt measurable_const (measurable_walkPartialSum i)).inter
      (measurableSet_lt measurable_const (measurable_walkPartialSum k))

/-- **Renewal bound for hitting `(z, ∞)` before `(−∞, −y]`**: for every `K : ℕ`, `0 < y`, and
`z : ℝ`, `P (walkCrossBeforeNegWithin K y z) ≤ ∫⁻ u in Iio y₊, P {z + u < M_τ} ∂U_Δ`. -/
theorem measure_walkCrossBeforeNegWithin_le_renewal {μZ : Measure ℝ}
    [IsProbabilityMeasure μZ] (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (K : ℕ) {y : ℝ} (hy : 0 < y) (z : ℝ) :
    walkStepLaw μZ (walkCrossBeforeNegWithin K y z) ≤
      ∫⁻ u in Iio (Real.toNNReal y),
        walkStepLaw μZ {ω | z + (u : ℝ) < lindleyWalkCycleMax ω}
          ∂(Measure.map lindleyFirstLadderDrop (walkStepLaw μZ)).renewalMeasure := by
  let P := walkStepLaw μZ
  let ν := Measure.map lindleyFirstLadderDrop P
  let U_Δ := ν.renewalMeasure
  let G (w : ℝ) : ℝ≥0∞ := P {ω | w < lindleyWalkCycleMax ω}
  have hG_meas : Measurable G :=
    Antitone.measurable fun _ _ h₁₂ ↦ measure_mono fun _ h ↦ lt_of_le_of_lt h₁₂ h
  induction K generalizing y z with
  | zero => simp [walkCrossBeforeNegWithin]
  | succ K ih =>
    have hae_fin : ∀ᵐ ω ∂P, 1 ≤ lindleyWalkCycleLen ω ∧
        walkPartialSum (lindleyWalkCycleLen ω) ω ≤ 0 := by
      filter_upwards [ae_lindleyFirstReturnWalk_ne_top hint hneg] with ω hfin
      obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hc1 : 1 ≤ c := by
        by_contra h0
        have hle0 : lindleyFirstReturnWalk ω ≤ ((0 : ℕ) : WithTop ℕ) :=
          (show c = 0 by omega) ▸ hc.symm.le
        rw [lindleyFirstReturnWalk_def] at hle0
        obtain ⟨j, ⟨hj1, hj0⟩, _⟩ := (hittingAfter_le_iff (i := 0)).mp hle0; omega
      have hlen : lindleyWalkCycleLen ω = c := by rw [lindleyWalkCycleLen_def, ← hc]; rfl
      refine ⟨hlen ▸ hc1, hlen ▸ by_contra fun hgt0 ↦
        (hc.symm ▸ lt_lindleyFirstReturnWalk_iff.mpr fun j hj ↦ ?_).false⟩
      rcases lt_or_eq_of_le (Finset.mem_Icc.mp hj).2 with hjlt | rfl
      · exact lt_lindleyFirstReturnWalk_iff.mp (hc ▸ WithTop.coe_lt_coe.mpr
          (Nat.sub_lt hc1 zero_lt_one)) j
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, Nat.le_sub_one_of_lt hjlt⟩)
      · exact not_le.mp hgt0
    let R_c (c : ℕ) : Set WalkStepSpace :=
      {ω | lindleyWalkCycleLen ω = c ∧ (lindleyFirstLadderDrop ω : ℝ) < y ∧
        (shift ℝ)^[c] ω ∈ walkCrossBeforeNegWithin K (y - lindleyFirstLadderDrop ω)
          (z + lindleyFirstLadderDrop ω)}
    have hcover : walkCrossBeforeNegWithin (K + 1) y z ≤ᵐ[P]
        {ω | z < lindleyWalkCycleMax ω} ∪ ⋃ c ≥ 1, R_c c := by
      filter_upwards [ae_lindleyFirstReturnWalk_ne_top hint hneg, hae_fin]
        with ω _ ⟨hc1, hSc_le0⟩ ⟨k, hk_Icc, hk_above, hk_gt⟩
      obtain ⟨hk1, hkK1⟩ := Finset.mem_Icc.mp hk_Icc
      let c := lindleyWalkCycleLen ω
      rcases lt_trichotomy k c with hkc | rfl | hck
      · left; change z < lindleyWalkCycleMax ω
        rw [lindleyWalkCycleMax_def, lindleyWindowMax_def, dite_eq_left (Nat.zero_lt_of_lt hkc)]
        exact hk_gt.trans_le (Finset.le_sup' (fun j ↦ walkPartialSum j ω)
          (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hkc⟩))
      · left; exact (hk_gt.trans_le hSc_le0).trans_le (lindleyWalkCycleMax_nonneg ω)
      · right
        have hdrop_eq : (lindleyFirstLadderDrop ω : ℝ) = -walkPartialSum c ω := by
          rw [lindleyFirstLadderDrop, Real.coe_toNNReal _ (neg_nonneg.mpr hSc_le0)]
        have hSc_gt := hk_above c (Finset.mem_Icc.mpr ⟨hc1, hck.le⟩)
        refine mem_iUnion₂.mpr ⟨c, hc1, rfl, by linarith, k - c,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun i hi ↦ ?_, ?_⟩
        · obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
          have h1 := hk_above (c + i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          rw [walkPartialSum_add_shift_iterate] at h1; linarith
        · have h2 : z < walkPartialSum (c + (k - c)) ω := by rwa [Nat.add_sub_of_le hck.le]
          rw [walkPartialSum_add_shift_iterate] at h2; linarith
    let S_cross : Set (ℝ≥0 × WalkStepSpace) :=
      {q | (q.1 : ℝ) < y ∧ q.2 ∈ walkCrossBeforeNegWithin K (y - (q.1 : ℝ)) (z + (q.1 : ℝ))}
    have hS_cross_meas : MeasurableSet S_cross := by
      rw [show S_cross = {q : ℝ≥0 × WalkStepSpace | (q.1 : ℝ) < y} ∩ ⋃ k ∈ Finset.Icc 1 K,
          ((⋂ i ∈ Finset.Icc 1 k,
              {q : ℝ≥0 × WalkStepSpace | -(y - (q.1 : ℝ)) < walkPartialSum i q.2}) ∩
            {q : ℝ≥0 × WalkStepSpace | z + (q.1 : ℝ) < walkPartialSum k q.2}) by
        ext q; simp only [S_cross, walkCrossBeforeNegWithin, mem_ofPred_eq, mem_inter_iff,
          mem_iUnion, mem_iInter, exists_prop]]
      have hu_m : Measurable (fun q : ℝ≥0 × WalkStepSpace ↦ (q.1 : ℝ)) :=
        measurable_coe_nnreal_real.comp measurable_fst
      exact (measurableSet_lt hu_m measurable_const).inter
        (Finset.measurableSet_biUnion _ fun k _ ↦
          (Finset.measurableSet_biInter _ fun i _ ↦
            measurableSet_lt (measurable_const.sub hu_m).neg
              ((measurable_walkPartialSum i).comp measurable_snd)).inter
            (measurableSet_lt (measurable_const.add hu_m)
              ((measurable_walkPartialSum k).comp measurable_snd)))
    let φ_K : ℝ≥0 → ℝ≥0∞ := (Iio (Real.toNNReal y)).indicator
      (fun u ↦ P (walkCrossBeforeNegWithin K (y - (u : ℝ)) (z + (u : ℝ))))
    have hφ_K_eq (u : ℝ≥0) :
        φ_K u = ∫⁻ w, S_cross.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, w) ∂P := by
      by_cases hu : (u : ℝ) < y
      · rw [show φ_K u = P (walkCrossBeforeNegWithin K (y - (u : ℝ)) (z + (u : ℝ))) from
          indicator_of_mem (Real.lt_toNNReal_iff_coe_lt.mpr hu) _,
          show (fun w ↦ S_cross.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, w)) =
            (walkCrossBeforeNegWithin K (y - (u : ℝ)) (z + (u : ℝ))).indicator (fun _ ↦ 1) by
              ext w; by_cases hw : w ∈ walkCrossBeforeNegWithin K (y - (u : ℝ)) (z + (u : ℝ))
              <;> simp [S_cross, hu, hw],
          lintegral_indicator (measurableSet_walkCrossBeforeNegWithin _ _ _), lintegral_const,
          Measure.restrict_apply_univ, one_mul]
      · rw [show φ_K u = 0 from indicator_of_notMem (Real.lt_toNNReal_iff_coe_lt.not.mpr hu) _,
          show (fun w ↦ S_cross.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, w)) = fun _ ↦ 0 by
            ext w; simp [S_cross, hu], lintegral_zero]
    have hφ_K_meas : Measurable φ_K := (funext hφ_K_eq).symm ▸
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hS_cross_meas).lintegral_prod_right'
    have hRc_eq {c : ℕ} (hc1 : 1 ≤ c) :
        P (R_c c) = ∫⁻ ω in {ω | lindleyWalkCycleLen ω = c},
          φ_K (lindleyFirstLadderDrop ω) ∂P := by
      let E_c : Set WalkStepSpace := {ω | lindleyWalkCycleLen ω = c}
      have hEc_blk := measurableSet_blockSigma_lindleyWalkCycleLen_eq hc1
      have hEc_meas : MeasurableSet E_c :=
        blockSigma_le (Iio c) (fun k _ ↦ measurable_pi_apply k) _ hEc_blk
      let g_c (ω : WalkStepSpace) : ℝ≥0 := Real.toNNReal (-walkPartialSum c ω)
      let indE : WalkStepSpace → ℝ≥0∞ := E_c.indicator fun _ ↦ 1
      let X_c (ω : WalkStepSpace) : ℝ≥0∞ × ℝ≥0 := (indE ω, g_c ω)
      have hXc_blk : Measurable[blockSigma (fun k (ω : WalkStepSpace) ↦ ω k) (Iio c)] X_c :=
        (measurable_const.indicator hEc_blk).prodMk
          (measurable_real_toNNReal.comp (measurable_blockSigma_walkPartialSum le_rfl).neg)
      have hXc_meas : Measurable X_c :=
        hXc_blk.mono (blockSigma_le (Iio c) fun k _ ↦ measurable_pi_apply k) le_rfl
      have hprod_eq := (indepFun_iff_map_prod_eq_prod_map_map hXc_meas.aemeasurable
        (measurable_shift.iterate c).aemeasurable).mp (ProbabilityTheory.indep_of_indep_of_le
          (indep_blockSigma_of_disjoint (iIndepFun_eval_walkStepLaw μZ) measurable_pi_apply
            (Iio_disjoint_Ici le_rfl))
          hXc_blk.comap_le (measurable_blockSigma_Ici_shift_iterate c).comap_le)
      let T_set : Set ((ℝ≥0∞ × ℝ≥0) × WalkStepSpace) :=
        {q | q.1.1 = 1} ∩ ((fun q : (ℝ≥0∞ × ℝ≥0) × WalkStepSpace ↦ (q.1.2, q.2)) ⁻¹' S_cross)
      have hT_meas : MeasurableSet T_set :=
        ((measurable_fst.comp measurable_fst) (.singleton 1)).inter
          (((measurable_snd.comp measurable_fst).prodMk measurable_snd) hS_cross_meas)
      let Ψ : (ℝ≥0∞ × ℝ≥0) × WalkStepSpace → ℝ≥0∞ := T_set.indicator fun _ ↦ 1
      have hΨ_meas : Measurable Ψ := measurable_const.indicator hT_meas
      have hRc_pre : R_c c = (fun ω ↦ (X_c ω, (shift ℝ)^[c] ω)) ⁻¹' T_set := by
        ext ω; simp only [R_c, T_set, X_c, indE, E_c, S_cross, mem_ofPred_eq, mem_preimage,
          mem_inter_iff]
        by_cases hω : lindleyWalkCycleLen ω = c
        · have hgc_eq : lindleyFirstLadderDrop ω = g_c ω := by
            simp [lindleyFirstLadderDrop, g_c, hω]
          simp [hω, hgc_eq]
        · simp [hω]
      calc P (R_c c)
          = ∫⁻ ω, (R_c c).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P := by
            rw [lintegral_indicator (hRc_pre ▸ (hXc_meas.prodMk (measurable_shift.iterate c))
              hT_meas), lintegral_const, Measure.restrict_apply_univ, one_mul]
        _ = ∫⁻ ω, Ψ (X_c ω, (shift ℝ)^[c] ω) ∂P := lintegral_congr fun ω ↦ by rw [hRc_pre]; rfl
        _ = ∫⁻ q, Ψ q ∂(P.map (fun ω ↦ (X_c ω, (shift ℝ)^[c] ω))) :=
            (lintegral_map hΨ_meas (hXc_meas.prodMk (measurable_shift.iterate c))).symm
        _ = ∫⁻ p, ∫⁻ w, Ψ (p, w) ∂P ∂(P.map X_c) := by
            rw [hprod_eq, (measurePreserving_shift_iterate_walkStepLaw μZ c).map_eq,
              lintegral_prod Ψ hΨ_meas.aemeasurable]
        _ = ∫⁻ ω, (∫⁻ w, Ψ (X_c ω, w) ∂P) ∂P :=
            lintegral_map hΨ_meas.lintegral_prod_right' hXc_meas
        _ = ∫⁻ ω in E_c, φ_K (lindleyFirstLadderDrop ω) ∂P := by
            rw [← lintegral_indicator hEc_meas]; refine lintegral_congr fun ω ↦ ?_
            by_cases hω : ω ∈ E_c
            · have hgc_eq : g_c ω = lindleyFirstLadderDrop ω := by
                simp [lindleyFirstLadderDrop, g_c, show lindleyWalkCycleLen ω = c from hω]
              rw [indicator_of_mem hω, hφ_K_eq]
              refine lintegral_congr fun w ↦ ?_
              have hind1 : indE ω = 1 := indicator_of_mem hω _
              by_cases hw : (lindleyFirstLadderDrop ω, w) ∈ S_cross
              <;> simp [Ψ, T_set, X_c, hind1, hgc_eq, hw]
            · rw [indicator_of_notMem hω]
              have hind0 : indE ω = 0 := indicator_of_notMem hω _
              simp [show (fun w ↦ Ψ (X_c ω, w)) = fun _ ↦ 0 by ext w; simp [Ψ, T_set, X_c, hind0]]
    have hsum_Rc : P (⋃ c ≥ 1, R_c c) ≤
        ∫⁻ u in Iio (Real.toNNReal y),
          P (walkCrossBeforeNegWithin K (y - (u : ℝ)) (z + (u : ℝ))) ∂ν := by
      rw [show (⋃ c ≥ 1, R_c c) = ⋃ n : ℕ, R_c (n + 1) by
        ext ω; simp only [mem_iUnion, exists_prop]
        exact ⟨fun ⟨c, hc1, h⟩ ↦ ⟨c - 1, by rwa [Nat.sub_add_cancel hc1]⟩,
          fun ⟨n, h⟩ ↦ ⟨n + 1, Nat.succ_pos n, h⟩⟩]
      calc P (⋃ n : ℕ, R_c (n + 1))
          ≤ ∑' n : ℕ, P (R_c (n + 1)) := measure_iUnion_le _
        _ = ∑' n : ℕ, ∫⁻ ω in {ω | lindleyWalkCycleLen ω = n + 1},
              φ_K (lindleyFirstLadderDrop ω) ∂P := tsum_congr fun n ↦ hRc_eq (Nat.succ_pos n)
        _ = ∫⁻ ω in (⋃ n : ℕ, {ω | lindleyWalkCycleLen ω = n + 1}),
              φ_K (lindleyFirstLadderDrop ω) ∂P :=
            (lintegral_iUnion (fun n ↦ measurable_lindleyWalkCycleLen (.singleton (n + 1)))
              (fun _ _ hij ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
                (Nat.succ_ne_succ_iff.mpr hij) (h₁.symm.trans h₂)) _).symm
        _ ≤ ∫⁻ ω, φ_K (lindleyFirstLadderDrop ω) ∂P := setLIntegral_le_lintegral _ _
        _ = ∫⁻ u, φ_K u ∂ν := (lintegral_map hφ_K_meas measurable_lindleyFirstLadderDrop).symm
        _ = ∫⁻ u in Iio (Real.toNNReal y),
              P (walkCrossBeforeNegWithin K (y - (u : ℝ)) (z + (u : ℝ))) ∂ν :=
            lintegral_indicator measurableSet_Iio _
    have hren_eq : G z + ∫⁻ u in Iio (Real.toNNReal y),
          (∫⁻ v in Iio (Real.toNNReal (y - (u : ℝ))), G (z + (u : ℝ) + (v : ℝ)) ∂U_Δ) ∂ν =
        ∫⁻ w in Iio (Real.toNNReal y), G (z + (w : ℝ)) ∂U_Δ := by
      let ψ (w : ℝ≥0) : ℝ≥0∞ := (Iio (Real.toNNReal y)).indicator (fun w ↦ G (z + (w : ℝ))) w
      have hψ_meas : Measurable ψ :=
        (hG_meas.comp (measurable_const.add measurable_coe_nnreal_real)).indicator measurableSet_Iio
      have hU_split := congrArg (fun ρ : Measure ℝ≥0 ↦ ∫⁻ w, ψ w ∂ρ)
        (Measure.renewalMeasure_eq_dirac_add_conv ν)
      rw [lintegral_add_measure, lintegral_dirac' _ hψ_meas,
        Measure.lintegral_conv hψ_meas] at hU_split
      have hconv_eq : (∫⁻ u, ∫⁻ v, ψ (u + v) ∂U_Δ ∂ν) =
          ∫⁻ u in Iio (Real.toNNReal y),
            (∫⁻ v in Iio (Real.toNNReal (y - (u : ℝ))), G (z + (u : ℝ) + (v : ℝ)) ∂U_Δ) ∂ν := by
        rw [← lintegral_indicator measurableSet_Iio]; refine lintegral_congr fun u ↦ ?_
        by_cases hu : u ∈ Iio (Real.toNNReal y)
        · rw [indicator_of_mem hu, ← lintegral_indicator measurableSet_Iio]
          refine lintegral_congr fun v ↦ ?_
          have hiff : u + v ∈ Iio (Real.toNNReal y) ↔ v ∈ Iio (Real.toNNReal (y - (u : ℝ))) := by
            simp only [mem_Iio, Real.lt_toNNReal_iff_coe_lt, NNReal.coe_add]
            exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
          by_cases hv : v ∈ Iio (Real.toNNReal (y - (u : ℝ)))
          · rw [indicator_of_mem hv, show ψ (u + v) = G (z + ((u + v : ℝ≥0) : ℝ)) from
              indicator_of_mem (hiff.mpr hv) _]; simp [NNReal.coe_add, add_assoc]
          · rw [indicator_of_notMem hv,
              show ψ (u + v) = 0 from indicator_of_notMem (hiff.not.mpr hv) _]
        · rw [indicator_of_notMem hu]
          have huy : ¬ (u : ℝ) < y := Real.lt_toNNReal_iff_coe_lt.not.mp hu
          simp [show (fun v : ℝ≥0 ↦ ψ (u + v)) = fun _ ↦ 0 by
            ext v; refine indicator_of_notMem (fun h ↦ ?_) _
            rw [mem_Iio, Real.lt_toNNReal_iff_coe_lt, NNReal.coe_add] at h
            linarith [v.coe_nonneg]]
      rw [lintegral_indicator measurableSet_Iio, show ψ 0 = G z by
        simp [ψ, Real.toNNReal_pos.mpr hy], hconv_eq] at hU_split
      exact hU_split.symm
    calc P (walkCrossBeforeNegWithin (K + 1) y z)
        ≤ P ({ω | z < lindleyWalkCycleMax ω} ∪ ⋃ c ≥ 1, R_c c) := measure_mono_ae hcover
      _ ≤ G z + P (⋃ c ≥ 1, R_c c) := measure_union_le _ _
      _ ≤ G z + ∫⁻ u in Iio (Real.toNNReal y),
            P (walkCrossBeforeNegWithin K (y - (u : ℝ)) (z + (u : ℝ))) ∂ν :=
          add_le_add le_rfl hsum_Rc
      _ ≤ G z + ∫⁻ u in Iio (Real.toNNReal y),
            (∫⁻ v in Iio (Real.toNNReal (y - (u : ℝ))), G (z + (u : ℝ) + (v : ℝ)) ∂U_Δ) ∂ν :=
          add_le_add le_rfl (setLIntegral_mono' measurableSet_Iio fun u hu ↦
            ih (sub_pos.mpr (Real.lt_toNNReal_iff_coe_lt.mp hu)) (z + (u : ℝ)))
      _ = ∫⁻ w in Iio (Real.toNNReal y), G (z + (w : ℝ)) ∂U_Δ := hren_eq

end CycleMaxTailAsymptotics

end ProbabilityTheory

end

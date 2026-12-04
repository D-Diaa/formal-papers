module

public import PaperLib.Analysis.VariableExponent.LogHolder
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Group.Measure

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Order.Compact

/-!
# Diening's Ball Indicator Norm Equivalences and Izuki's Subset Bounds

This module develops the ball indicator norm theory for log-Hölder continuous variable exponents on
finite-dimensional real normed spaces `(E, μ)` equipped with an additive Haar measure:

1. **Local oscillation bounds under additive Haar measures**: equality of closed- and open-ball
   variable-exponent Luxemburg norms (`eVarLpNorm_indicator_closedBall_eq_ball`) and uniform local
   oscillation bounds for `|Real.log (μ.real (Metric.ball x₀ r))| * |p x - p y|`,
   `(μ.real (Metric.ball x₀ r)) ^ (1 / p y - 1 / p x)`, and
   `(μ.real (Metric.ball x₀ r)) ^ (-(p x - p y) / p y)`.
2. **Diening's ball indicator norm equivalences**: two-sided equivalence of
   `eVarLpNorm p (B.indicator 1) μ` with `(μ B) ^ (1 / p x)` for small/bounded-volume balls
   (`μ B ≤ M₀`) and with `(μ B) ^ (1 / varExpInfty p)` for large balls (`1 ≤ μ B`), upper bound
   for arbitrary measurable sets `S` with `1 ≤ μ S < ⊤`, and Nakai–Sawano ball indicator
   equivalence (both for open and closed balls).
3. **Izuki's bounds**: two-sided conjugate ball product equivalence
   `‖χ_B‖_{p(·)} * ‖χ_B‖_{p'(·)} ≃ μ(B)` and subset-to-ball power decay
   `‖χ_S‖_{p(·)} / ‖χ_B‖_{p(·)} ≤ C * (μ S / μ B) ^ δ` for `0 < δ ≤ 1 / p_+` (both in `ℝ≥0∞`
   and real quotient form, for open and closed balls).

## Main declarations

* `MeasureTheory.enormVarLpNorm_indicator_closedBall_eq_ball`,
  `MeasureTheory.eVarLpNorm_indicator_closedBall_eq_ball`,
  `MeasureTheory.exists_abs_log_measure_ball_mul_abs_sub_le`,
  `MeasureTheory.exists_ball_measure_rpow_osc_le`,
  `MeasureTheory.exists_ball_measure_rpow_neg_sub_div_le`: local Haar oscillation bounds.
* `MeasureTheory.exists_eVarLpNorm_indicator_ball_equiv_of_le`,
  `MeasureTheory.exists_eVarLpNorm_indicator_closedBall_equiv_of_le`,
  `MeasureTheory.exists_eVarLpNorm_indicator_le_rpow_varExpInfty`,
  `MeasureTheory.exists_eVarLpNorm_indicator_ball_equiv_of_one_le`,
  `MeasureTheory.exists_eVarLpNorm_indicator_closedBall_equiv_of_one_le`,
  `MeasureTheory.exists_eVarLpNorm_indicator_ball_nakaiSawano_equiv`,
  `MeasureTheory.exists_eVarLpNorm_indicator_closedBall_nakaiSawano_equiv`: Diening's ball
  indicator norm equivalences.
* `MeasureTheory.exists_eVarLpNorm_indicator_ball_mul_conjVarExp_equiv`,
  `MeasureTheory.exists_eVarLpNorm_indicator_closedBall_mul_conjVarExp_equiv`,
  `MeasureTheory.exists_eVarLpNorm_indicator_subset_ball_le`,
  `MeasureTheory.exists_eVarLpNorm_indicator_subset_closedBall_le`,
  `MeasureTheory.exists_varLpNorm_indicator_subset_ball_div_le`,
  `MeasureTheory.exists_varLpNorm_indicator_subset_closedBall_div_le`: Izuki's conjugate product
  and subset-to-ball power bounds.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Local Log-Hölder Oscillation under Additive Haar Measures (`thm:varlp-ball-norm`) -/

section HaarHelpers

private lemma measureReal_ball_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (x₀ : E) {r : ℝ} (hr : 0 < r) :
    0 < μ.real (Metric.ball x₀ r) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos μ x₀ hr).ne' measure_ball_lt_top.ne

private lemma real_rpow_le_max_inv_rpow {a t B : ℝ} (ha : 0 < a) (ht : |t| ≤ B) :
    a ^ t ≤ (max a a⁻¹) ^ B := by
  have hbase1 : 1 ≤ max a a⁻¹ := by
    rcases le_total 1 a with h | h
    · exact h.trans (le_max_left _ _)
    · exact (one_le_inv₀ ha |>.mpr h).trans (le_max_right _ _)
  have hstep : a ^ t ≤ (max a a⁻¹) ^ |t| := by
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0]
      exact Real.rpow_le_rpow ha.le (le_max_left _ _) h0
    · have h1 : (a⁻¹) ^ (-t) ≤ (max a a⁻¹) ^ (-t) :=
        Real.rpow_le_rpow (inv_nonneg.mpr ha.le) (le_max_right _ _) (neg_nonneg.mpr h0)
      rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, neg_neg] at h1
      rwa [abs_of_nonpos h0]
  exact hstep.trans (Real.rpow_le_rpow_of_exponent_le hbase1 ht)

end HaarHelpers

section HaarOscillation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Under an additive Haar measure on a nontrivial finite-dimensional normed space, indicators of
closed and open balls of equal center and radius have the same `enormVarLpNorm`. -/
theorem enormVarLpNorm_indicator_closedBall_eq_ball {F : Type*} [ENorm F] [Zero F]
    {p : E → ℝ} (f : E → F) (x₀ : E) (r : ℝ) :
    enormVarLpNorm p ((Metric.closedBall x₀ r).indicator f) μ =
      enormVarLpNorm p ((Metric.ball x₀ r).indicator f) μ := by
  refine enormVarLpNorm_congr_ae ?_
  have hnull : μ (Metric.sphere x₀ r) = 0 := μ.addHaar_sphere x₀ r
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  by_cases hxb : x ∈ Metric.ball x₀ r
  · rw [indicator_of_mem (Metric.ball_subset_closedBall hxb), indicator_of_mem hxb]
  · have hxc : x ∉ Metric.closedBall x₀ r := fun hc ↦
      hx (by rw [← Metric.closedBall_sdiff_ball]; exact ⟨hc, hxb⟩)
    rw [indicator_of_notMem hxc, indicator_of_notMem hxb]

/-- Under an additive Haar measure on a nontrivial finite-dimensional normed space, indicators of
closed and open balls of equal center and radius have the same variable-exponent Luxemburg norm. -/
theorem eVarLpNorm_indicator_closedBall_eq_ball {F : Type*} [SeminormedAddCommGroup F]
    {p : E → ℝ} (f : E → F) (x₀ : E) (r : ℝ) :
    eVarLpNorm p ((Metric.closedBall x₀ r).indicator f) μ =
      eVarLpNorm p ((Metric.ball x₀ r).indicator f) μ := by
  rw [← enormVarLpNorm_eq_eVarLpNorm, ← enormVarLpNorm_eq_eVarLpNorm]
  exact enormVarLpNorm_indicator_closedBall_eq_ball f x₀ r

private lemma measureReal_ball_eq (x₀ : E) {r : ℝ} (hr : 0 < r) :
    μ.real (Metric.ball x₀ r) = r ^ Module.finrank ℝ E * μ.real (Metric.ball (0 : E) 1) := by
  rw [← μ.addHaar_real_closedBall_eq_addHaar_real_ball x₀ r, μ.addHaar_real_closedBall x₀ hr.le]

/-- Uniform local log-Hölder oscillation bound for `|Real.log (μ.real (ball x₀ r))| * |p x - p y|`
on balls of volume at most `M₀ ≥ 1`. -/
theorem exists_abs_log_measure_ball_mul_abs_sub_le {p : E → ℝ}
    (hp : IsVariableExponent μ p) (hloc : IsLocalLogHolder p) {M₀ : ℝ} (hM₀ : 1 ≤ M₀) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r → μ (Metric.ball x₀ r) ≤ ENNReal.ofReal M₀ →
      ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
        |Real.log (μ.real (Metric.ball x₀ r))| * |p x - p y| ≤ L := by
  obtain ⟨C, hC, hloc_bd⟩ := hloc
  have hcont : Continuous p := continuous_of_isLocalLogHolder ⟨C, hC, hloc_bd⟩
  set n : ℕ := Module.finrank ℝ E
  set ω : ℝ := μ.real (Metric.ball (0 : E) 1)
  have hω : 0 < ω := measureReal_ball_pos (0 : E) zero_lt_one
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set κ : ℝ := ω / (2 : ℝ) ^ n
  have hκ : 0 < κ := by positivity
  set L₁ : ℝ := C * ((n : ℝ) + |Real.log κ| / Real.log 2)
  set mLo : ℝ := (1 / 4 : ℝ) ^ n * ω
  have hmLo : 0 < mLo := by positivity
  set L₂ : ℝ := max |Real.log mLo| (Real.log M₀) * varExpMax μ p
  have hL₁_nonneg : 0 ≤ L₁ := by positivity
  have hL₂_nonneg : 0 ≤ L₂ :=
    mul_nonneg ((abs_nonneg _).trans (le_max_left _ _)) (zero_le_one.trans hp.one_le_varExpMax)
  refine ⟨max L₁ L₂, hL₁_nonneg.trans (le_max_left _ _), fun x₀ {r} hr hμM x hx y hy ↦ ?_⟩
  have hmr_eq : μ.real (Metric.ball x₀ r) = r ^ n * ω := measureReal_ball_eq x₀ hr
  have hmr_pos : 0 < μ.real (Metric.ball x₀ r) := measureReal_ball_pos x₀ hr
  by_cases hr4 : r ≤ 1 / 4
  · refine le_trans ?_ (le_max_left L₁ L₂)
    have h2r_pos : 0 < 2 * r := by linarith
    have h2r_half : 2 * r ≤ 1 / 2 := by linarith
    have hneg_log2r : Real.log 2 ≤ -Real.log (2 * r) := by
      have h1 : Real.log (2 * r) ≤ Real.log (1 / 2) := Real.log_le_log h2r_pos h2r_half
      rw [one_div, Real.log_inv] at h1
      linarith
    have hneg_log2r_pos : 0 < -Real.log (2 * r) := hlog2.trans_le hneg_log2r
    have hlog2r_ne : Real.log (2 * r) ≠ 0 := by linarith
    have hpxy : |p x - p y| ≤ C / (-Real.log (2 * r)) := by
      rcases eq_or_ne x y with rfl | hxy
      · simp only [sub_self, abs_zero]; positivity
      have hd_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hd_le : ‖x - y‖ ≤ 2 * r := by
        have h1 : ‖x - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
        have h2 : ‖y - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
        calc
          ‖x - y‖ = ‖(x - x₀) - (y - x₀)‖ := by abel_nf
          _ ≤ ‖x - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
          _ ≤ 2 * r := by linarith
      have hlog_le : -Real.log (2 * r) ≤ -Real.log ‖x - y‖ :=
        neg_le_neg (Real.log_le_log hd_pos hd_le)
      exact (hloc_bd x y hd_pos (hd_le.trans h2r_half)).trans
        (div_le_div_of_nonneg_left hC.le hneg_log2r_pos hlog_le)
    have hmr_fac : μ.real (Metric.ball x₀ r) = (2 * r) ^ n * κ := by
      rw [hmr_eq, mul_pow]
      dsimp only [κ]
      field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) n).ne']
    have hlog_abs : |Real.log (μ.real (Metric.ball x₀ r))| ≤
        (n : ℝ) * (-Real.log (2 * r)) + |Real.log κ| := by
      rw [hmr_fac, Real.log_mul (pow_pos h2r_pos n).ne' hκ.ne', Real.log_pow]
      calc
        |(n : ℝ) * Real.log (2 * r) + Real.log κ|
          ≤ |(n : ℝ) * Real.log (2 * r)| + |Real.log κ| := abs_add_le _ _
        _ = (n : ℝ) * (-Real.log (2 * r)) + |Real.log κ| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_neg (by linarith)]
    calc
      |Real.log (μ.real (Metric.ball x₀ r))| * |p x - p y|
        ≤ ((n : ℝ) * (-Real.log (2 * r)) + |Real.log κ|) * (C / (-Real.log (2 * r))) :=
          mul_le_mul hlog_abs hpxy (abs_nonneg _) (by positivity)
      _ = C * ((n : ℝ) + |Real.log κ| / (-Real.log (2 * r))) := by
          field_simp [hneg_log2r_pos.ne', hlog2r_ne]; ring
      _ ≤ C * ((n : ℝ) + |Real.log κ| / Real.log 2) := by
          gcongr
  · refine le_trans ?_ (le_max_right L₁ L₂)
    push Not at hr4
    have hlo : mLo ≤ μ.real (Metric.ball x₀ r) := by
      rw [hmr_eq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hr4.le n) hω.le
    have hhi : μ.real (Metric.ball x₀ r) ≤ M₀ := by
      simpa [measureReal_def, ENNReal.toReal_ofReal (zero_le_one.trans hM₀)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hμM
    have hlog_abs : |Real.log (μ.real (Metric.ball x₀ r))| ≤ max |Real.log mLo| (Real.log M₀) := by
      have h1 : Real.log mLo ≤ Real.log (μ.real (Metric.ball x₀ r)) := Real.log_le_log hmLo hlo
      have h2 : Real.log (μ.real (Metric.ball x₀ r)) ≤ Real.log M₀ := Real.log_le_log hmr_pos hhi
      exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans h1),
        h2.trans (le_max_right _ _)⟩
    have hpx_lo : 0 ≤ p x := zero_le_one.trans
      (hp.one_le_varExpMin.trans (hp.varExpMin_le_of_continuous hcont x))
    have hpy_lo : 0 ≤ p y := zero_le_one.trans
      (hp.one_le_varExpMin.trans (hp.varExpMin_le_of_continuous hcont y))
    have hpx_hi : p x ≤ varExpMax μ p := hp.le_varExpMax_of_continuous hcont x
    have hpy_hi : p y ≤ varExpMax μ p := hp.le_varExpMax_of_continuous hcont y
    have hpxy : |p x - p y| ≤ varExpMax μ p := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul hlog_abs hpxy (abs_nonneg _)
      ((abs_nonneg _).trans (le_max_left _ _))

/-- **Local log-Hölder reciprocal ball-measure oscillation bound**: for `M₀ ≥ 1`, there exists
`K ≥ 1` such that `(μ.real (ball x₀ r)) ^ (1 / p y - 1 / p x) ≤ K` whenever
`μ (ball x₀ r) ≤ ENNReal.ofReal M₀` and `x, y ∈ closedBall x₀ r`. -/
theorem exists_ball_measure_rpow_osc_le {p : E → ℝ}
    (hp : IsVariableExponent μ p) (hloc : IsLocalLogHolder p) {M₀ : ℝ} (hM₀ : 1 ≤ M₀) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r → μ (Metric.ball x₀ r) ≤ ENNReal.ofReal M₀ →
      ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
        (μ.real (Metric.ball x₀ r)) ^ (1 / p y - 1 / p x) ≤ K := by
  obtain ⟨L, hL0, hL⟩ := exists_abs_log_measure_ball_mul_abs_sub_le hp hloc hM₀
  have hcont : Continuous p := continuous_of_isLocalLogHolder hloc
  refine ⟨Real.exp L, Real.one_le_exp hL0, fun x₀ {r} hr hμM x hx y hy ↦ ?_⟩
  have hmr_pos : 0 < μ.real (Metric.ball x₀ r) := measureReal_ball_pos x₀ hr
  have hpx1 : 1 ≤ p x := hp.one_le_varExpMin.trans (hp.varExpMin_le_of_continuous hcont x)
  have hpy1 : 1 ≤ p y := hp.one_le_varExpMin.trans (hp.varExpMin_le_of_continuous hcont y)
  have hdiff : |1 / p y - 1 / p x| ≤ |p x - p y| := by
    have heq : 1 / p y - 1 / p x = (p x - p y) / (p x * p y) := by
      field_simp [(zero_lt_one.trans_le hpx1).ne', (zero_lt_one.trans_le hpy1).ne']
    rw [heq, abs_div, abs_of_pos (mul_pos (zero_lt_one.trans_le hpx1) (zero_lt_one.trans_le hpy1))]
    exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hpx1 hpy1)
  rw [Real.rpow_def_of_pos hmr_pos]
  refine Real.exp_le_exp.mpr ?_
  calc
    Real.log (μ.real (Metric.ball x₀ r)) * (1 / p y - 1 / p x)
      ≤ |Real.log (μ.real (Metric.ball x₀ r)) * (1 / p y - 1 / p x)| := le_abs_self _
    _ = |Real.log (μ.real (Metric.ball x₀ r))| * |1 / p y - 1 / p x| := abs_mul _ _
    _ ≤ |Real.log (μ.real (Metric.ball x₀ r))| * |p x - p y| := by gcongr
    _ ≤ L := hL x₀ hr hμM x hx y hy

/-- **Companion local log-Hölder oscillation bound** (used in Diening's maximal-function
convexification): for `M₀ ≥ 1`, there exists `K ≥ 1` such that
`(μ.real (ball x₀ r)) ^ (-(p x - p y) / p y) ≤ K` whenever `μ (ball x₀ r) ≤ ENNReal.ofReal M₀`
and `x, y ∈ closedBall x₀ r`. -/
theorem exists_ball_measure_rpow_neg_sub_div_le {p : E → ℝ}
    (hp : IsVariableExponent μ p) (hloc : IsLocalLogHolder p) {M₀ : ℝ} (hM₀ : 1 ≤ M₀) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r → μ (Metric.ball x₀ r) ≤ ENNReal.ofReal M₀ →
      ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
        (μ.real (Metric.ball x₀ r)) ^ (-(p x - p y) / p y) ≤ K := by
  obtain ⟨L, hL0, hL⟩ := exists_abs_log_measure_ball_mul_abs_sub_le hp hloc hM₀
  have hcont : Continuous p := continuous_of_isLocalLogHolder hloc
  refine ⟨Real.exp L, Real.one_le_exp hL0, fun x₀ {r} hr hμM x hx y hy ↦ ?_⟩
  have hmr_pos : 0 < μ.real (Metric.ball x₀ r) := measureReal_ball_pos x₀ hr
  have hpy1 : 1 ≤ p y := hp.one_le_varExpMin.trans (hp.varExpMin_le_of_continuous hcont y)
  have hdiff : |-(p x - p y) / p y| ≤ |p x - p y| := by
    rw [abs_div, abs_neg, abs_of_pos (zero_lt_one.trans_le hpy1)]
    exact div_le_self (abs_nonneg _) hpy1
  rw [Real.rpow_def_of_pos hmr_pos]
  refine Real.exp_le_exp.mpr ?_
  calc
    Real.log (μ.real (Metric.ball x₀ r)) * (-(p x - p y) / p y)
      ≤ |Real.log (μ.real (Metric.ball x₀ r)) * (-(p x - p y) / p y)| := le_abs_self _
    _ = |Real.log (μ.real (Metric.ball x₀ r))| * |-(p x - p y) / p y| := abs_mul _ _
    _ ≤ |Real.log (μ.real (Metric.ball x₀ r))| * |p x - p y| := by gcongr
    _ ≤ L := hL x₀ hr hμM x hx y hy

end HaarOscillation

/-! ### 2. Diening's Ball Indicator Norm Equivalence (`thm:varlp-ball-norm`) -/

section DieningBallNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Diening's small/bounded-volume ball indicator norm equivalence**: for any volume threshold
`M₀ ≥ 1`, there exist `0 < c₁ ≤ 1 ≤ c₂` such that for every open ball `B = Metric.ball x₀ r` with
`r > 0` and `μ B ≤ ENNReal.ofReal M₀`, and every `x ∈ Metric.closedBall x₀ r`,
`c₁ * (μ B) ^ (1 / p x) ≤ eVarLpNorm p (B.indicator 1) μ ≤ c₂ * (μ B) ^ (1 / p x)`. -/
theorem exists_eVarLpNorm_indicator_ball_equiv_of_le {p : E → ℝ}
    (hp : IsVariableExponent μ p) (hloc : IsLocalLogHolder p) {M₀ : ℝ} (hM₀ : 1 ≤ M₀) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 1 ≤ c₂ ∧
      ∀ (x₀ : E) {r : ℝ}, 0 < r → μ (Metric.ball x₀ r) ≤ ENNReal.ofReal M₀ →
        ∀ x ∈ Metric.closedBall x₀ r,
          ENNReal.ofReal c₁ * (μ (Metric.ball x₀ r)) ^ (1 / p x) ≤
            eVarLpNorm p ((Metric.ball x₀ r).indicator (1 : E → ℝ)) μ ∧
          eVarLpNorm p ((Metric.ball x₀ r).indicator (1 : E → ℝ)) μ ≤
            ENNReal.ofReal c₂ * (μ (Metric.ball x₀ r)) ^ (1 / p x) := by
  obtain ⟨K, hK1, hK⟩ := exists_ball_measure_rpow_osc_le hp hloc hM₀
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  have hcont : Continuous p := continuous_of_isLocalLogHolder hloc
  refine ⟨K⁻¹, K, inv_pos.mpr hK0, inv_le_one_of_one_le₀ hK1, hK1, fun x₀ {r} hr hμM x hx ↦ ?_⟩
  have hcomp : IsCompact (Metric.closedBall x₀ r) := isCompact_closedBall x₀ r
  have hne : (Metric.closedBall x₀ r).Nonempty := ⟨x₀, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨ymin, hymin, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  obtain ⟨ymax, hymax, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  have hB0 : 0 < μ (Metric.ball x₀ r) := Metric.measure_ball_pos μ x₀ hr
  have hB_top : μ (Metric.ball x₀ r) ≠ ⊤ := measure_ball_lt_top.ne
  have ha_pos : 0 < p ymin :=
    zero_lt_one.trans_le (hp.one_le_varExpMin.trans (hp.varExpMin_le_of_continuous hcont ymin))
  have hlo := min_rpow_le_eVarLpNorm_indicator_one hp Metric.isOpen_ball.measurableSet hB0 hB_top
    ha_pos (fun z hz ↦ hmin (Metric.ball_subset_closedBall hz))
    (fun z hz ↦ hmax (Metric.ball_subset_closedBall hz))
  have hhi := eVarLpNorm_indicator_one_le_max_rpow hp Metric.isOpen_ball.measurableSet hB0 hB_top
    ha_pos (fun z hz ↦ hmin (Metric.ball_subset_closedBall hz))
    (fun z hz ↦ hmax (Metric.ball_subset_closedBall hz))
  have hcmp : ∀ z ∈ Metric.closedBall x₀ r,
      ENNReal.ofReal K⁻¹ * (μ (Metric.ball x₀ r)) ^ (1 / p x) ≤
        (μ (Metric.ball x₀ r)) ^ (1 / p z) ∧
      (μ (Metric.ball x₀ r)) ^ (1 / p z) ≤
        ENNReal.ofReal K * (μ (Metric.ball x₀ r)) ^ (1 / p x) := fun z hz ↦ by
    have hmul_le : ∀ u ∈ Metric.closedBall x₀ r, ∀ v ∈ Metric.closedBall x₀ r,
        (μ (Metric.ball x₀ r)) ^ (1 / p v) ≤
          ENNReal.ofReal K * (μ (Metric.ball x₀ r)) ^ (1 / p u) := fun u hu v hv ↦ by
      have hosc := hK x₀ hr hμM u hu v hv
      have hrpow : (μ (Metric.ball x₀ r)) ^ (1 / p v - 1 / p u) ≤ ENNReal.ofReal K := by
        have hmr : ENNReal.ofReal (μ.real (Metric.ball x₀ r)) = μ (Metric.ball x₀ r) :=
          ENNReal.ofReal_toReal hB_top
        rw [← hmr, ENNReal.ofReal_rpow_of_pos (measureReal_ball_pos x₀ hr)]
        exact ENNReal.ofReal_le_ofReal hosc
      have hadd : (μ (Metric.ball x₀ r)) ^ (1 / p v) =
          (μ (Metric.ball x₀ r)) ^ (1 / p v - 1 / p u) * (μ (Metric.ball x₀ r)) ^ (1 / p u) := by
        rw [← ENNReal.rpow_add _ _ hB0.ne' hB_top, sub_add_cancel]
      rw [hadd]; gcongr
    refine ⟨?_, hmul_le x hx z hz⟩
    have h1 := hmul_le z hz x hx
    have hK_ne0 : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.mpr hK0).ne'
    rw [ENNReal.ofReal_inv_of_pos hK0]
    exact (mul_le_mul_right h1 (ENNReal.ofReal K)⁻¹).trans_eq
      (by rw [← mul_assoc, ENNReal.inv_mul_cancel hK_ne0 ENNReal.ofReal_ne_top, one_mul])
  exact ⟨(le_min (hcmp ymin hymin).1 (hcmp ymax hymax).1).trans hlo,
    hhi.trans (max_le (hcmp ymin hymin).2 (hcmp ymax hymax).2)⟩

/-- **Diening's small/bounded-volume closed-ball indicator norm equivalence**. -/
theorem exists_eVarLpNorm_indicator_closedBall_equiv_of_le {p : E → ℝ}
    (hp : IsVariableExponent μ p) (hloc : IsLocalLogHolder p) {M₀ : ℝ} (hM₀ : 1 ≤ M₀) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 1 ≤ c₂ ∧
      ∀ (x₀ : E) {r : ℝ}, 0 < r → μ (Metric.closedBall x₀ r) ≤ ENNReal.ofReal M₀ →
        ∀ x ∈ Metric.closedBall x₀ r,
          ENNReal.ofReal c₁ * (μ (Metric.closedBall x₀ r)) ^ (1 / p x) ≤
            eVarLpNorm p ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ ∧
          eVarLpNorm p ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ ≤
            ENNReal.ofReal c₂ * (μ (Metric.closedBall x₀ r)) ^ (1 / p x) := by
  obtain ⟨c₁, c₂, hc₁, hc₁1, hc₂1, hbd⟩ := exists_eVarLpNorm_indicator_ball_equiv_of_le hp hloc hM₀
  refine ⟨c₁, c₂, hc₁, hc₁1, hc₂1, fun x₀ {r} hr hμM x hx ↦ ?_⟩
  rw [μ.addHaar_closedBall_eq_addHaar_ball x₀ r, eVarLpNorm_indicator_closedBall_eq_ball]
  exact hbd x₀ hr (by rwa [← μ.addHaar_closedBall_eq_addHaar_ball x₀ r]) x hx

/-- **Diening's large-set indicator upper bound**: for any measurable set `S` with `1 ≤ μ S < ⊤`,
`eVarLpNorm p (S.indicator 1) μ ≤ ENNReal.ofReal c₂ * (μ S) ^ (1 / varExpInfty p)`. -/
theorem exists_eVarLpNorm_indicator_le_rpow_varExpInfty {p : E → ℝ}
    (hp : IsVariableExponent μ p) (hinf : IsLogHolderAtInfinity p) :
    ∃ c₂ : ℝ, 1 ≤ c₂ ∧ ∀ {S : Set E}, MeasurableSet S → 1 ≤ μ S → μ S ≠ ⊤ →
      eVarLpNorm p (S.indicator (1 : E → ℝ)) μ ≤
        ENNReal.ofReal c₂ * (μ S) ^ (1 / varExpInfty p) := by
  obtain ⟨Cinf, hCinf, hbd_inf⟩ := exists_abs_sub_varExpInfty_le hinf
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  set ω : ℝ := μ.real (Metric.ball (0 : E) 1)
  have hω : 0 < ω := measureReal_ball_pos (0 : E) zero_lt_one
  set pmin : ℝ := varExpMin μ p
  set pmax : ℝ := varExpMax μ p
  set pInf : ℝ := varExpInfty p
  have hpmin1 : 1 ≤ pmin := hp.one_le_varExpMin
  have hpmin0 : 0 < pmin := zero_lt_one.trans_le hpmin1
  have hpmax0 : 0 < pmax := zero_lt_one.trans_le hp.one_le_varExpMax
  have hpInf_lo : pmin ≤ pInf := hp.varExpMin_le_varExpInfty hinf
  have hpInf_hi : pInf ≤ pmax := hp.varExpInfty_le_varExpMax hinf
  have hpInf0 : 0 < pInf := hpmin0.trans_le hpInf_lo
  set θ : ℝ := 1 / (2 * pmax)
  have hθ0 : 0 < θ := by positivity
  set K₀ : ℝ := (max ω ω⁻¹) ^ (pmax / pmin) * Real.exp ((n : ℝ) * Cinf / (θ * pmin))
  have hK₀_pos : 0 < K₀ := by
    have hmax_pos : 0 < max ω ω⁻¹ := hω.trans_le (le_max_left _ _)
    positivity
  set K₁ : ℝ := (max 1 (ω * (2 : ℝ) ^ n)) ^ (1 / pmin)
  have hK₁1 : 1 ≤ K₁ := Real.one_le_rpow (le_max_left _ _) (by positivity)
  set K₂ : ℝ := max 1 (K₀ + ω ^ (1 - θ))
  have hK₂1 : 1 ≤ K₂ := le_max_left _ _
  refine ⟨max K₁ K₂, hK₁1.trans (le_max_left _ _), fun {S} hS hS1 hS_top ↦ ?_⟩
  have hS0 : 0 < μ S := zero_lt_one.trans_le hS1
  have hm_pos : 0 < μ.real S := ENNReal.toReal_pos hS0.ne' hS_top
  have hm1 : 1 ≤ μ.real S := by
    simpa [measureReal_def] using ENNReal.toReal_mono hS_top hS1
  have hof_m : ENNReal.ofReal (μ.real S) = μ S := ENNReal.ofReal_toReal hS_top
  set R : ℝ := (μ.real S / ω) ^ (1 / (n : ℝ))
  have hR0 : 0 < R := Real.rpow_pos_of_pos (div_pos hm_pos hω) _
  have hRn : R ^ n = μ.real S / ω := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hm_pos.le hω.le),
      one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hm_eq : μ.real S = ω * R ^ n := by rw [hRn, mul_div_cancel₀ _ hω.ne']
  by_cases hR2 : R ≤ 2
  · have hmod : ∫⁻ x, ‖S.indicator (1 : E → ℝ) x‖ₑ ^ p x ∂μ ≤ μ S := by
      have h := lintegral_indicator_one_div_rpow hp hS 1
      simp only [div_one, inv_one, ENNReal.one_rpow, setLIntegral_const, one_mul] at h
      exact h.le
    have hle := eVarLpNorm_le_rpow_of_modular_le hp hmod hS1 hS_top.lt_top
    have hm_le : μ.real S ≤ max 1 (ω * (2 : ℝ) ^ n) := by
      have h1 : μ.real S ≤ ω * (2 : ℝ) ^ n := by
        rw [hm_eq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0.le hR2 n) hω.le
      exact h1.trans (le_max_right _ _)
    have h1 : (μ S) ^ (1 / pmin) ≤ ENNReal.ofReal K₁ := by
      rw [← hof_m, ENNReal.ofReal_rpow_of_pos hm_pos]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hm_pos.le hm_le (by positivity))
    have h2 : 1 ≤ (μ S) ^ (1 / pInf) := ENNReal.one_le_rpow hS1 (by positivity)
    calc
      eVarLpNorm p (S.indicator (1 : E → ℝ)) μ ≤ (μ S) ^ (1 / pmin) := hle
      _ ≤ ENNReal.ofReal K₁ * 1 := by simpa using h1
      _ ≤ ENNReal.ofReal (max K₁ K₂) * (μ S) ^ (1 / pInf) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) h2
  · push Not at hR2
    have hR1 : 1 < R := one_lt_two.trans hR2
    have hlogR : 0 < Real.log R := Real.log_pos hR1
    set η : ℝ≥0∞ := ENNReal.ofReal K₂ * (μ S) ^ (1 / pInf)
    have hK₂0 : 0 < K₂ := zero_lt_one.trans_le hK₂1
    have hη1 : 1 ≤ η := one_le_mul_of_one_le_of_one_le (ENNReal.one_le_ofReal.mpr hK₂1)
      (ENNReal.one_le_rpow hS1 (by positivity))
    have hη_top : η < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hS_top)
    have hle_K₂ : eVarLpNorm p (S.indicator (1 : E → ℝ)) μ ≤ η := by
      rw [eVarLpNorm_le_iff hp (zero_lt_one.trans_le hη1) hη_top,
        lintegral_indicator_one_div_rpow hp hS]
      set B : Set E := Metric.ball (0 : E) (R ^ θ)
      have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
      have hdisj : Disjoint (S \ B) (S ∩ B) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
      have hunion : (S \ B) ∪ (S ∩ B) = S := by ext x; simp
      have hsplit : ∫⁻ y in S, (η⁻¹) ^ p y ∂μ =
          (∫⁻ y in S \ B, (η⁻¹) ^ p y ∂μ) + ∫⁻ y in S ∩ B, (η⁻¹) ^ p y ∂μ := by
        rw [← lintegral_union (hS.inter hB_meas) hdisj, hunion]
      rw [hsplit]
      have hpt_out : ∀ᵐ y ∂μ.restrict (S \ B),
          (η⁻¹) ^ p y ≤ (ENNReal.ofReal K₂)⁻¹ * ENNReal.ofReal K₀ * (μ S)⁻¹ := by
        filter_upwards [ae_restrict_of_ae hp.ae_mem_Icc, ae_restrict_mem (hS.diff hB_meas)] with
          y hy hySB
        have hpy1 : 1 ≤ p y := hpmin1.trans hy.1
        have hy_norm : R ^ θ ≤ ‖y‖ := by
          have := hySB.2; simpa [B, Metric.mem_ball, dist_zero_right] using this
        have hlog_ge : θ * Real.log R ≤ Real.log (Real.exp 1 + ‖y‖) := by
          have h1 : R ^ θ < Real.exp 1 + ‖y‖ := by linarith [Real.exp_pos 1]
          have h2 := Real.log_le_log (Real.rpow_pos_of_pos hR0 θ) h1.le
          rwa [Real.log_rpow hR0] at h2
        have hdiff_y : |p y - pInf| ≤ Cinf / (θ * Real.log R) :=
          (hbd_inf y).trans (div_le_div_of_nonneg_left hCinf.le (mul_pos hθ0 hlogR) hlog_ge)
        have hratio_bd : |(pInf - p y) / pInf| ≤ pmax / pmin := by
          rw [abs_div, abs_of_pos hpInf0]
          exact div_le_div₀ (by positivity)
            (abs_le.mpr ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩) hpmin0 hpInf_lo
        have hm_pow_le : (μ.real S) ^ ((pInf - p y) / pInf) ≤ K₀ := by
          rw [hm_eq, Real.mul_rpow hω.le (pow_nonneg hR0.le n)]
          have h1 : ω ^ ((pInf - p y) / pInf) ≤ (max ω ω⁻¹) ^ (pmax / pmin) :=
            real_rpow_le_max_inv_rpow hω hratio_bd
          have h2 : (R ^ n) ^ ((pInf - p y) / pInf) ≤
              Real.exp ((n : ℝ) * Cinf / (θ * pmin)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le, Real.rpow_def_of_pos hR0]
            refine Real.exp_le_exp.mpr ?_
            have h3 : (pInf - p y) / pInf ≤ |p y - pInf| / pmin := by
              have hsub : pInf - p y ≤ |p y - pInf| := by rw [abs_sub_comm]; exact le_abs_self _
              exact (div_le_div_of_nonneg_right hsub hpInf0.le).trans
                (div_le_div_of_nonneg_left (abs_nonneg _) hpmin0 hpInf_lo)
            calc
              Real.log R * ((n : ℝ) * ((pInf - p y) / pInf))
                ≤ Real.log R * ((n : ℝ) * (|p y - pInf| / pmin)) := by gcongr
              _ ≤ Real.log R * ((n : ℝ) * ((Cinf / (θ * Real.log R)) / pmin)) := by gcongr
              _ = (n : ℝ) * Cinf / (θ * pmin) := by field_simp [hlogR.ne', hθ0.ne', hpmin0.ne']
          exact mul_le_mul h1 h2 (Real.rpow_nonneg (pow_nonneg hR0.le n) _) (by positivity)
        have hm_enn : (μ S) ^ (-(p y / pInf)) ≤ ENNReal.ofReal K₀ * (μ S)⁻¹ := by
          have hexp : -(p y / pInf) = (pInf - p y) / pInf + (-1 : ℝ) := by
            field_simp [hpInf0.ne']; ring
          rw [hexp, ENNReal.rpow_add _ _ hS0.ne' hS_top, ENNReal.rpow_neg_one, ← hof_m,
            ENNReal.ofReal_rpow_of_pos hm_pos]
          gcongr
        have hK_pow : ((ENNReal.ofReal K₂)⁻¹) ^ p y ≤ (ENNReal.ofReal K₂)⁻¹ :=
          (ENNReal.rpow_le_rpow_of_exponent_ge
            (ENNReal.inv_le_one.mpr (ENNReal.one_le_ofReal.mpr hK₂1)) hpy1).trans_eq
            (ENNReal.rpow_one _)
        have hη_inv : η⁻¹ = (ENNReal.ofReal K₂)⁻¹ * ((μ S) ^ (1 / pInf))⁻¹ := by
          rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hK₂0).ne')
            (Or.inl ENNReal.ofReal_ne_top)]
        rw [hη_inv, ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hpy1),
          ← ENNReal.rpow_neg, ← ENNReal.rpow_mul, neg_mul, one_div_mul_eq_div]
        calc
          ((ENNReal.ofReal K₂)⁻¹) ^ p y * (μ S) ^ (-(p y / pInf))
            ≤ (ENNReal.ofReal K₂)⁻¹ * (ENNReal.ofReal K₀ * (μ S)⁻¹) := mul_le_mul' hK_pow hm_enn
          _ = (ENNReal.ofReal K₂)⁻¹ * ENNReal.ofReal K₀ * (μ S)⁻¹ := (mul_assoc _ _ _).symm
      have hint_out : ∫⁻ y in S \ B, (η⁻¹) ^ p y ∂μ ≤
          (ENNReal.ofReal K₂)⁻¹ * ENNReal.ofReal K₀ := by
        refine (lintegral_mono_ae hpt_out).trans ?_
        rw [setLIntegral_const, mul_assoc]
        exact (mul_le_mul_right
          (mul_le_mul_right (measure_mono Set.sdiff_subset) (μ S)⁻¹) _).trans_eq
          (by rw [ENNReal.inv_mul_cancel hS0.ne' hS_top, mul_one])
      have hpt_in : ∀ᵐ y ∂μ.restrict (S ∩ B),
          (η⁻¹) ^ p y ≤ (ENNReal.ofReal K₂)⁻¹ * (μ S) ^ (-(1 / pmax)) := by
        filter_upwards [ae_restrict_of_ae hp.ae_mem_Icc] with y hy
        have hpy1 : 1 ≤ p y := hpmin1.trans hy.1
        have h1 : (η⁻¹) ^ p y ≤ η⁻¹ :=
          (ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.inv_le_one.mpr hη1) hpy1).trans_eq
            (ENNReal.rpow_one _)
        have hη_inv : η⁻¹ = (ENNReal.ofReal K₂)⁻¹ * (μ S) ^ (-(1 / pInf)) := by
          rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hK₂0).ne')
            (Or.inl ENNReal.ofReal_ne_top), ENNReal.rpow_neg]
        refine h1.trans (hη_inv ▸ ?_)
        gcongr
      have hμB : μ B = ENNReal.ofReal (ω ^ (1 - θ)) * (μ S) ^ θ := by
        have hRθ0 : 0 < R ^ θ := Real.rpow_pos_of_pos hR0 θ
        have h1 : μ.real B = ω ^ (1 - θ) * (μ.real S) ^ θ := by
          rw [measureReal_ball_eq (0 : E) hRθ0, show μ.real (Metric.ball (0 : E) 1) = ω from rfl,
            ← Real.rpow_natCast (R ^ θ), ← Real.rpow_mul hR0.le, mul_comm θ (n : ℝ),
            Real.rpow_mul hR0.le, Real.rpow_natCast, hRn, Real.div_rpow hm_pos.le hω.le,
            Real.rpow_sub hω, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos hω θ).ne']
        rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : E)) (r := R ^ θ)).ne,
          ← measureReal_def, h1, ENNReal.ofReal_mul (Real.rpow_nonneg hω.le _),
          ← ENNReal.ofReal_rpow_of_pos hm_pos, hof_m]
      have hint_in : ∫⁻ y in S ∩ B, (η⁻¹) ^ p y ∂μ ≤
          (ENNReal.ofReal K₂)⁻¹ * ENNReal.ofReal (ω ^ (1 - θ)) := by
        refine (lintegral_mono_ae hpt_in).trans ?_
        rw [setLIntegral_const]
        refine (mul_le_mul_right (measure_mono Set.inter_subset_right) _).trans ?_
        rw [hμB]
        have hpow_le : (μ S) ^ (-(1 / pmax)) * (μ S) ^ θ ≤ 1 := by
          rw [← ENNReal.rpow_add _ _ hS0.ne' hS_top]
          have hneg : -(1 / pmax) + θ ≤ 0 := by
            dsimp only [θ]
            have : -(1 / pmax) + 1 / (2 * pmax) = -(1 / (2 * pmax)) := by
              field_simp [hpmax0.ne']; ring
            rw [this]; linarith [show (0 : ℝ) < 1 / (2 * pmax) by positivity]
          exact (ENNReal.rpow_le_rpow_of_exponent_le hS1 hneg).trans_eq ENNReal.rpow_zero
        calc
          (ENNReal.ofReal K₂)⁻¹ * (μ S) ^ (-(1 / pmax)) *
              (ENNReal.ofReal (ω ^ (1 - θ)) * (μ S) ^ θ)
            = (ENNReal.ofReal K₂)⁻¹ * ENNReal.ofReal (ω ^ (1 - θ)) *
                ((μ S) ^ (-(1 / pmax)) * (μ S) ^ θ) := by ring
          _ ≤ (ENNReal.ofReal K₂)⁻¹ * ENNReal.ofReal (ω ^ (1 - θ)) * 1 := by gcongr
          _ = (ENNReal.ofReal K₂)⁻¹ * ENNReal.ofReal (ω ^ (1 - θ)) := mul_one _
      calc
        (∫⁻ y in S \ B, (η⁻¹) ^ p y ∂μ) + ∫⁻ y in S ∩ B, (η⁻¹) ^ p y ∂μ
          ≤ (ENNReal.ofReal K₂)⁻¹ * ENNReal.ofReal K₀ +
              (ENNReal.ofReal K₂)⁻¹ * ENNReal.ofReal (ω ^ (1 - θ)) := add_le_add hint_out hint_in
        _ = (ENNReal.ofReal K₂)⁻¹ * ENNReal.ofReal (K₀ + ω ^ (1 - θ)) := by
            rw [← mul_add, ← ENNReal.ofReal_add hK₀_pos.le (Real.rpow_nonneg hω.le _)]
        _ ≤ (ENNReal.ofReal K₂)⁻¹ * ENNReal.ofReal K₂ := by
            gcongr; exact le_max_right _ _
        _ = 1 := ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hK₂0).ne' ENNReal.ofReal_ne_top
    exact hle_K₂.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)

private lemma exists_rpow_varExpInfty_le_eVarLpNorm_indicator {p : E → ℝ}
    (hp : IsVariableExponent μ p) (hinf : IsLogHolderAtInfinity p) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ {S : Set E}, MeasurableSet S → 1 ≤ μ S → μ S ≠ ⊤ →
      ENNReal.ofReal c₁ * (μ S) ^ (1 / varExpInfty p) ≤
        eVarLpNorm p (S.indicator (1 : E → ℝ)) μ := by
  obtain ⟨Cinf, hCinf, hbd_inf⟩ := exists_abs_sub_varExpInfty_le hinf
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  set ω : ℝ := μ.real (Metric.ball (0 : E) 1)
  have hω : 0 < ω := measureReal_ball_pos (0 : E) zero_lt_one
  set pmin : ℝ := varExpMin μ p
  set pmax : ℝ := varExpMax μ p
  set pInf : ℝ := varExpInfty p
  have hpmin1 : 1 ≤ pmin := hp.one_le_varExpMin
  have hpmin0 : 0 < pmin := zero_lt_one.trans_le hpmin1
  have hpmax0 : 0 < pmax := zero_lt_one.trans_le hp.one_le_varExpMax
  have hpInf_lo : pmin ≤ pInf := hp.varExpMin_le_varExpInfty hinf
  have hpInf_hi : pInf ≤ pmax := hp.varExpInfty_le_varExpMax hinf
  have hpInf0 : 0 < pInf := hpmin0.trans_le hpInf_lo
  set a₀ : ℝ := max 1 (2 * ω)
  have ha₀1 : 1 ≤ a₀ := le_max_left _ _
  set d₁ : ℝ := a₀ ^ (1 / pmax - 1 / pInf)
  have hd₁_pos : 0 < d₁ := Real.rpow_pos_of_pos (zero_lt_one.trans_le ha₀1) _
  have hd₁_le1 : d₁ ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le ha₀1
      (sub_nonpos.mpr (one_div_le_one_div_of_le hpInf0 hpInf_hi))).trans_eq (Real.rpow_zero _)
  set c₀ : ℝ := min 1 (((max (2 * ω) (2 * ω)⁻¹) ^ (pmax / pmin) *
    Real.exp ((n : ℝ) * Cinf / pmin))⁻¹)
  have hc₀_pos : 0 < c₀ := by
    have hmax_pos : 0 < max (2 * ω) (2 * ω)⁻¹ :=
      (by positivity : 0 < 2 * ω).trans_le (le_max_left _ _)
    exact lt_min zero_lt_one (inv_pos.mpr (by positivity))
  have hc₀_le1 : c₀ ≤ 1 := min_le_left _ _
  set c₁ : ℝ := min d₁ (c₀ / 2)
  have hc₁_pos : 0 < c₁ := lt_min hd₁_pos (by positivity)
  have hc₁_le1 : c₁ ≤ 1 := (min_le_left _ _).trans hd₁_le1
  refine ⟨c₁, hc₁_pos, hc₁_le1, fun {S} hS hS1 hS_top ↦ ?_⟩
  have hS0 : 0 < μ S := zero_lt_one.trans_le hS1
  have hm_pos : 0 < μ.real S := ENNReal.toReal_pos hS0.ne' hS_top
  have hof_m : ENNReal.ofReal (μ.real S) = μ S := ENNReal.ofReal_toReal hS_top
  set r₀ : ℝ := (μ.real S / (2 * ω)) ^ (1 / (n : ℝ))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (div_pos hm_pos (by positivity)) _
  have hr₀n : r₀ ^ n = μ.real S / (2 * ω) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hm_pos.le (by positivity)),
      one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hm_eq : μ.real S = (2 * ω) * r₀ ^ n := by rw [hr₀n, mul_div_cancel₀ _ (by positivity)]
  by_cases hr₀1 : r₀ ≤ 1
  · have hm_le : μ.real S ≤ a₀ := by
      have h1 : μ.real S ≤ 2 * ω := by
        rw [hm_eq]
        exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hr₀_pos.le hr₀1)
          (by positivity)).trans_eq (mul_one _)
      exact h1.trans (le_max_right _ _)
    have hlow := min_rpow_le_eVarLpNorm_indicator_one_ae hp hS hS0 hS_top hpmin0
      (ae_restrict_of_ae hp.ae_mem_Icc)
    have hmin_eq : min ((μ S) ^ (1 / pmin)) ((μ S) ^ (1 / pmax)) = (μ S) ^ (1 / pmax) :=
      min_eq_right (ENNReal.rpow_le_rpow_of_exponent_le hS1
        (one_div_le_one_div_of_le hpmin0 hp.varExpMin_le_varExpMax))
    rw [hmin_eq] at hlow
    have hd_le : ENNReal.ofReal d₁ ≤ (μ S) ^ (1 / pmax - 1 / pInf) := by
      rw [← hof_m, ENNReal.ofReal_rpow_of_pos hm_pos]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hm_pos hm_le
        (sub_nonpos.mpr (one_div_le_one_div_of_le hpInf0 hpInf_hi)))
    calc
      ENNReal.ofReal c₁ * (μ S) ^ (1 / pInf)
        ≤ ENNReal.ofReal d₁ * (μ S) ^ (1 / pInf) := by gcongr; exact min_le_left _ _
      _ ≤ (μ S) ^ (1 / pmax - 1 / pInf) * (μ S) ^ (1 / pInf) := by gcongr
      _ = (μ S) ^ (1 / pmax) := by rw [← ENNReal.rpow_add _ _ hS0.ne' hS_top, sub_add_cancel]
      _ ≤ eVarLpNorm p (S.indicator (1 : E → ℝ)) μ := hlow
  · push Not at hr₀1
    have hlogr₀ : 0 < Real.log r₀ := Real.log_pos hr₀1
    set B₀ : Set E := Metric.ball (0 : E) r₀
    have hB₀_meas : MeasurableSet B₀ := Metric.isOpen_ball.measurableSet
    have hμB₀ : μ B₀ = μ S / 2 := by
      have h1 : μ.real B₀ = μ.real S / 2 := by
        rw [measureReal_ball_eq (0 : E) hr₀_pos, show μ.real (Metric.ball (0 : E) 1) = ω from rfl,
          hr₀n]
        field_simp [hω.ne']
      rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : E)) (r := r₀)).ne,
        ← measureReal_def, h1, ENNReal.ofReal_div_of_pos two_pos, hof_m, ENNReal.ofReal_ofNat]
    have hS'_meas : μ S / 2 ≤ μ (S \ B₀) := by
      have h1 : μ S ≤ μ B₀ + μ (S \ B₀) := by
        calc
          μ S = μ ((S ∩ B₀) ∪ (S \ B₀)) := by rw [Set.inter_union_sdiff]
          _ ≤ μ (S ∩ B₀) + μ (S \ B₀) := measure_union_le _ _
          _ ≤ μ B₀ + μ (S \ B₀) := by gcongr; exact Set.inter_subset_right
      rw [hμB₀] at h1
      have h2 : μ S / 2 + μ S / 2 = μ S := ENNReal.add_halves (μ S)
      have hfin : μ S / 2 ≠ ⊤ := (ENNReal.div_lt_top hS_top (by norm_num)).ne
      exact (ENNReal.add_le_add_iff_left hfin).mp (h2.symm ▸ h1)
    refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _) ?_
    rw [eVarLpNorm_eq_sInf]
    refine le_sInf fun η ⟨hη0, hη_top, hint⟩ ↦ ?_
    rw [lintegral_indicator_one_div_rpow hp hS] at hint
    by_contra! hlt
    set τ : ℝ≥0∞ := η / (μ S) ^ (1 / pInf)
    have hpow_pos : 0 < (μ S) ^ (1 / pInf) := ENNReal.rpow_pos hS0 hS_top
    have hpow_top : (μ S) ^ (1 / pInf) ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hS_top).ne
    have hτ_lt : τ < ENNReal.ofReal (c₀ / 2) :=
      (ENNReal.div_lt_iff (Or.inl hpow_pos.ne') (Or.inl hpow_top)).mpr hlt
    have hτ_lt1 : τ < 1 := hτ_lt.trans_le
      (ENNReal.ofReal_le_one.mpr (by linarith))
    have hτ_pos : 0 < τ := ENNReal.div_pos hη0.ne' hpow_top
    have hpt : ∀ᵐ y ∂μ.restrict (S \ B₀),
        τ⁻¹ * ENNReal.ofReal c₀ * (μ S)⁻¹ ≤ (η⁻¹) ^ p y := by
      filter_upwards [ae_restrict_of_ae hp.ae_mem_Icc, ae_restrict_mem (hS.diff hB₀_meas)] with
        y hy hyS'
      have hpy1 : 1 ≤ p y := hpmin1.trans hy.1
      have hy_norm : r₀ ≤ ‖y‖ := by
        have := hyS'.2; simpa [B₀, Metric.mem_ball, dist_zero_right] using this
      have hlog_ge : Real.log r₀ ≤ Real.log (Real.exp 1 + ‖y‖) :=
        Real.log_le_log hr₀_pos (by linarith [Real.exp_pos 1])
      have hdiff_y : |p y - pInf| ≤ Cinf / Real.log r₀ :=
        (hbd_inf y).trans (div_le_div_of_nonneg_left hCinf.le hlogr₀ hlog_ge)
      have hratio_bd : |(p y - pInf) / pInf| ≤ pmax / pmin := by
        rw [abs_div, abs_of_pos hpInf0]
        exact div_le_div₀ (by positivity)
          (abs_le.mpr ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩) hpmin0 hpInf_lo
      have hm_upper : (μ.real S) ^ ((p y - pInf) / pInf) ≤
          (max (2 * ω) (2 * ω)⁻¹) ^ (pmax / pmin) * Real.exp ((n : ℝ) * Cinf / pmin) := by
        rw [hm_eq, Real.mul_rpow (by positivity) (pow_nonneg hr₀_pos.le n)]
        have h1 : (2 * ω) ^ ((p y - pInf) / pInf) ≤ (max (2 * ω) (2 * ω)⁻¹) ^ (pmax / pmin) :=
          real_rpow_le_max_inv_rpow (by positivity) hratio_bd
        have h2 : (r₀ ^ n) ^ ((p y - pInf) / pInf) ≤ Real.exp ((n : ℝ) * Cinf / pmin) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr₀_pos.le, Real.rpow_def_of_pos hr₀_pos]
          refine Real.exp_le_exp.mpr ?_
          have h3 : (p y - pInf) / pInf ≤ |p y - pInf| / pmin :=
            (div_le_div_of_nonneg_right (le_abs_self _) hpInf0.le).trans
              (div_le_div_of_nonneg_left (abs_nonneg _) hpmin0 hpInf_lo)
          calc
            Real.log r₀ * ((n : ℝ) * ((p y - pInf) / pInf))
              ≤ Real.log r₀ * ((n : ℝ) * (|p y - pInf| / pmin)) := by gcongr
            _ ≤ Real.log r₀ * ((n : ℝ) * ((Cinf / Real.log r₀) / pmin)) := by gcongr
            _ = (n : ℝ) * Cinf / pmin := by field_simp [hlogr₀.ne', hpmin0.ne']
        exact mul_le_mul h1 h2 (Real.rpow_nonneg (pow_nonneg hr₀_pos.le n) _) (by positivity)
      have hc₀_le_rpow : c₀ ≤ (μ.real S) ^ ((pInf - p y) / pInf) := by
        have hinv : ((max (2 * ω) (2 * ω)⁻¹) ^ (pmax / pmin) *
            Real.exp ((n : ℝ) * Cinf / pmin))⁻¹ ≤ ((μ.real S) ^ ((p y - pInf) / pInf))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hm_pos _) hm_upper
        rw [← Real.rpow_neg hm_pos.le, show -((p y - pInf) / pInf) = (pInf - p y) / pInf by ring]
          at hinv
        exact (min_le_right _ _).trans hinv
      have hm_enn : ENNReal.ofReal c₀ * (μ S)⁻¹ ≤ (μ S) ^ (-(p y / pInf)) := by
        have hexp : -(p y / pInf) = (pInf - p y) / pInf + (-1 : ℝ) := by
          field_simp [hpInf0.ne']; ring
        rw [hexp, ENNReal.rpow_add _ _ hS0.ne' hS_top, ENNReal.rpow_neg_one, ← hof_m,
          ENNReal.ofReal_rpow_of_pos hm_pos]
        gcongr
      have hτ_pow : τ⁻¹ ≤ (τ⁻¹) ^ p y :=
        (ENNReal.rpow_one τ⁻¹).symm.trans_le
          (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_inv.mpr hτ_lt1.le) hpy1)
      have hη_eq : η = τ * (μ S) ^ (1 / pInf) := (ENNReal.div_mul_cancel hpow_pos.ne' hpow_top).symm
      have hη_inv : η⁻¹ = τ⁻¹ * ((μ S) ^ (1 / pInf))⁻¹ := by
        rw [hη_eq, ENNReal.mul_inv (Or.inl hτ_pos.ne')
          (Or.inl (hτ_lt1.trans ENNReal.one_lt_top).ne)]
      rw [hη_inv, ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hpy1),
        ← ENNReal.rpow_neg, ← ENNReal.rpow_mul, neg_mul, one_div_mul_eq_div]
      calc
        τ⁻¹ * ENNReal.ofReal c₀ * (μ S)⁻¹
          = τ⁻¹ * (ENNReal.ofReal c₀ * (μ S)⁻¹) := mul_assoc _ _ _
        _ ≤ (τ⁻¹) ^ p y * (μ S) ^ (-(p y / pInf)) := mul_le_mul' hτ_pow hm_enn
    have hge1 : τ⁻¹ * ENNReal.ofReal (c₀ / 2) ≤ 1 := by
      calc
        τ⁻¹ * ENNReal.ofReal (c₀ / 2)
          = τ⁻¹ * ENNReal.ofReal c₀ * (μ S)⁻¹ * (μ S / 2) := by
            rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, div_eq_mul_inv,
              div_eq_mul_inv]
            calc
              τ⁻¹ * (ENNReal.ofReal c₀ * 2⁻¹)
                = τ⁻¹ * ENNReal.ofReal c₀ * ((μ S)⁻¹ * μ S) * 2⁻¹ := by
                  rw [ENNReal.inv_mul_cancel hS0.ne' hS_top, mul_one]; ring
              _ = τ⁻¹ * ENNReal.ofReal c₀ * (μ S)⁻¹ * (μ S * 2⁻¹) := by ring
        _ ≤ τ⁻¹ * ENNReal.ofReal c₀ * (μ S)⁻¹ * μ (S \ B₀) := by gcongr
        _ = ∫⁻ _ in S \ B₀, τ⁻¹ * ENNReal.ofReal c₀ * (μ S)⁻¹ ∂μ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in S \ B₀, (η⁻¹) ^ p y ∂μ := lintegral_mono_ae hpt
        _ ≤ ∫⁻ y in S, (η⁻¹) ^ p y ∂μ := lintegral_mono_set Set.sdiff_subset
        _ ≤ 1 := hint
    have hle_τ : ENNReal.ofReal (c₀ / 2) ≤ τ := by
      have h := mul_le_mul_right hge1 τ
      rw [mul_one, ← mul_assoc, ENNReal.mul_inv_cancel hτ_pos.ne'
        (hτ_lt1.trans ENNReal.one_lt_top).ne, one_mul] at h
      exact h
    exact (hτ_lt.trans_le hle_τ).false

/-- **Diening's large-ball indicator norm equivalence**: there exist `0 < c₁ ≤ 1 ≤ c₂` such that
for every open ball `B = Metric.ball x₀ r` with `r > 0` and `1 ≤ μ B`,
`c₁ * (μ B) ^ (1 / varExpInfty p) ≤ eVarLpNorm p (B.indicator 1) μ` and
`eVarLpNorm p (B.indicator 1) μ ≤ c₂ * (μ B) ^ (1 / varExpInfty p)`. -/
theorem exists_eVarLpNorm_indicator_ball_equiv_of_one_le {p : E → ℝ}
    (hp : IsVariableExponent μ p) (hinf : IsLogHolderAtInfinity p) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 1 ≤ c₂ ∧
      ∀ (x₀ : E) {r : ℝ}, 0 < r → 1 ≤ μ (Metric.ball x₀ r) →
        ENNReal.ofReal c₁ * (μ (Metric.ball x₀ r)) ^ (1 / varExpInfty p) ≤
          eVarLpNorm p ((Metric.ball x₀ r).indicator (1 : E → ℝ)) μ ∧
        eVarLpNorm p ((Metric.ball x₀ r).indicator (1 : E → ℝ)) μ ≤
          ENNReal.ofReal c₂ * (μ (Metric.ball x₀ r)) ^ (1 / varExpInfty p) := by
  obtain ⟨c₁, hc₁, hc₁1, hlo⟩ := exists_rpow_varExpInfty_le_eVarLpNorm_indicator hp hinf
  obtain ⟨c₂, hc₂1, hhi⟩ := exists_eVarLpNorm_indicator_le_rpow_varExpInfty hp hinf
  refine ⟨c₁, c₂, hc₁, hc₁1, hc₂1, fun x₀ {r} _ hμ1 ↦
    ⟨hlo Metric.isOpen_ball.measurableSet hμ1 measure_ball_lt_top.ne,
      hhi Metric.isOpen_ball.measurableSet hμ1 measure_ball_lt_top.ne⟩⟩

/-- **Diening's large closed-ball indicator norm equivalence**. -/
theorem exists_eVarLpNorm_indicator_closedBall_equiv_of_one_le {p : E → ℝ}
    (hp : IsVariableExponent μ p) (hinf : IsLogHolderAtInfinity p) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 1 ≤ c₂ ∧
      ∀ (x₀ : E) {r : ℝ}, 0 < r → 1 ≤ μ (Metric.closedBall x₀ r) →
        ENNReal.ofReal c₁ * (μ (Metric.closedBall x₀ r)) ^ (1 / varExpInfty p) ≤
          eVarLpNorm p ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ ∧
        eVarLpNorm p ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ ≤
          ENNReal.ofReal c₂ * (μ (Metric.closedBall x₀ r)) ^ (1 / varExpInfty p) := by
  obtain ⟨c₁, c₂, hc₁, hc₁1, hc₂1, hbd⟩ := exists_eVarLpNorm_indicator_ball_equiv_of_one_le hp hinf
  refine ⟨c₁, c₂, hc₁, hc₁1, hc₂1, fun x₀ {r} hr hμ1 ↦ ?_⟩
  rw [μ.addHaar_closedBall_eq_addHaar_ball x₀ r, eVarLpNorm_indicator_closedBall_eq_ball]
  exact hbd x₀ hr (by rwa [← μ.addHaar_closedBall_eq_addHaar_ball x₀ r])

/-- **Nakai–Sawano ball indicator norm equivalence**: if `p` is globally log-Hölder and
`varExpMax μ p < q`, then `‖χ_B‖_{\tilde{q}} ≃ μ(B) ^ (-1 / q) * ‖χ_B‖_p` uniformly over all
open balls `B = Metric.ball x₀ r` (`r > 0`). -/
theorem exists_eVarLpNorm_indicator_ball_nakaiSawano_equiv {p : E → ℝ} {q : ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) (hq : varExpMax μ p < q) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (x₀ : E) {r : ℝ}, 0 < r →
        ENNReal.ofReal c₁ * (μ (Metric.ball x₀ r)) ^ (-(1 / q)) *
            eVarLpNorm p ((Metric.ball x₀ r).indicator (1 : E → ℝ)) μ ≤
          eVarLpNorm (nakaiSawanoExp p q) ((Metric.ball x₀ r).indicator (1 : E → ℝ)) μ ∧
        eVarLpNorm (nakaiSawanoExp p q) ((Metric.ball x₀ r).indicator (1 : E → ℝ)) μ ≤
          ENNReal.ofReal c₂ * (μ (Metric.ball x₀ r)) ^ (-(1 / q)) *
            eVarLpNorm p ((Metric.ball x₀ r).indicator (1 : E → ℝ)) μ := by
  have hns : IsGlobalLogHolderVarExp μ (nakaiSawanoExp p q) := hp.nakaiSawanoExp hq
  have hq_pos : 0 < q := (zero_lt_one.trans_le hp.isVariableExponent.one_le_varExpMax).trans hq
  obtain ⟨a₁, a₂, ha₁, ha₁1, ha₂1, hsm_p⟩ :=
    exists_eVarLpNorm_indicator_ball_equiv_of_le hp.isVariableExponent hp.isLocalLogHolder le_rfl
  obtain ⟨a₁', a₂', ha₁', ha₁'1, ha₂'1, hsm_q⟩ :=
    exists_eVarLpNorm_indicator_ball_equiv_of_le hns.isVariableExponent hns.isLocalLogHolder le_rfl
  obtain ⟨b₁, b₂, hb₁, hb₁1, hb₂1, hlg_p⟩ :=
    exists_eVarLpNorm_indicator_ball_equiv_of_one_le
      hp.isVariableExponent hp.isLogHolderAtInfinity
  obtain ⟨b₁', b₂', hb₁', hb₁'1, hb₂'1, hlg_q⟩ :=
    exists_eVarLpNorm_indicator_ball_equiv_of_one_le
      hns.isVariableExponent hns.isLogHolderAtInfinity
  have ha₂ : 0 < a₂ := zero_lt_one.trans_le ha₂1
  have hb₂ : 0 < b₂ := zero_lt_one.trans_le hb₂1
  set c₁ : ℝ := min (a₁' / a₂) (b₁' / b₂)
  set c₂ : ℝ := max (a₂' / a₁) (b₂' / b₁)
  have hc₁ : 0 < c₁ := lt_min (div_pos ha₁' ha₂) (div_pos hb₁' hb₂)
  have hc₁₂ : c₁ ≤ c₂ := by
    have h1 : a₁' / a₂ ≤ 1 := (div_le_one ha₂).mpr (ha₁'1.trans ha₂1)
    have h2 : 1 ≤ a₂' / a₁ := (one_le_div ha₁).mpr (ha₁1.trans ha₂'1)
    exact (min_le_left _ _).trans ((h1.trans h2).trans (le_max_left _ _))
  have hstep : ∀ {m Np Nq : ℝ≥0∞} {u₁ u₂ u₁' u₂' t t' : ℝ},
      0 < m → m ≠ ⊤ → 0 < u₁ → 0 < u₂ → 0 < u₁' → 0 < u₂' →
      1 / t' = -(1 / q) + 1 / t →
      ENNReal.ofReal u₁ * m ^ (1 / t) ≤ Np → Np ≤ ENNReal.ofReal u₂ * m ^ (1 / t) →
      ENNReal.ofReal u₁' * m ^ (1 / t') ≤ Nq → Nq ≤ ENNReal.ofReal u₂' * m ^ (1 / t') →
      ENNReal.ofReal (u₁' / u₂) * m ^ (-(1 / q)) * Np ≤ Nq ∧
      Nq ≤ ENNReal.ofReal (u₂' / u₁) * m ^ (-(1 / q)) * Np := by
    intro m Np Nq u₁ u₂ u₁' u₂' t t' hm0 hm_top hu₁ hu₂ hu₁' hu₂' hrec hp_lo hp_hi hq_lo hq_hi
    have hpow : m ^ (1 / t') = m ^ (-(1 / q)) * m ^ (1 / t) := by
      rw [hrec, ENNReal.rpow_add _ _ hm0.ne' hm_top]
    constructor
    · calc
        ENNReal.ofReal (u₁' / u₂) * m ^ (-(1 / q)) * Np
          ≤ ENNReal.ofReal (u₁' / u₂) * m ^ (-(1 / q)) * (ENNReal.ofReal u₂ * m ^ (1 / t)) := by
            gcongr
        _ = (ENNReal.ofReal (u₁' / u₂) * ENNReal.ofReal u₂) * (m ^ (-(1 / q)) * m ^ (1 / t)) := by
            ring
        _ = ENNReal.ofReal u₁' * m ^ (1 / t') := by
            rw [← ENNReal.ofReal_mul (div_nonneg hu₁'.le hu₂.le), div_mul_cancel₀ _ hu₂.ne', hpow]
        _ ≤ Nq := hq_lo
    · calc
        Nq ≤ ENNReal.ofReal u₂' * m ^ (1 / t') := hq_hi
        _ = (ENNReal.ofReal (u₂' / u₁) * ENNReal.ofReal u₁) * (m ^ (-(1 / q)) * m ^ (1 / t)) := by
            rw [← ENNReal.ofReal_mul (div_nonneg hu₂'.le hu₁.le), div_mul_cancel₀ _ hu₁.ne', hpow]
        _ = ENNReal.ofReal (u₂' / u₁) * m ^ (-(1 / q)) * (ENNReal.ofReal u₁ * m ^ (1 / t)) := by
            ring
        _ ≤ ENNReal.ofReal (u₂' / u₁) * m ^ (-(1 / q)) * Np := by gcongr
  refine ⟨c₁, c₂, hc₁, hc₁₂, fun x₀ {r} hr ↦ ?_⟩
  have hB0 : 0 < μ (Metric.ball x₀ r) := Metric.measure_ball_pos μ x₀ hr
  have hB_top : μ (Metric.ball x₀ r) ≠ ⊤ := measure_ball_lt_top.ne
  rcases le_total (μ (Metric.ball x₀ r)) 1 with hle1 | hge1
  · have hle1' : μ (Metric.ball x₀ r) ≤ ENNReal.ofReal 1 := by simpa using hle1
    have hp_eq := hsm_p x₀ hr hle1' x₀ (Metric.mem_closedBall_self hr.le)
    have hq_eq := hsm_q x₀ hr hle1' x₀ (Metric.mem_closedBall_self hr.le)
    have hrec : 1 / nakaiSawanoExp p q x₀ = -(1 / q) + 1 / p x₀ := by
      have hpx0 : 0 < p x₀ := zero_lt_one.trans_le (hp.one_le_apply x₀)
      have hpxq : p x₀ ≠ q := ((hp.apply_le_varExpMax x₀).trans_lt hq).ne
      linarith [one_div_add_one_div_nakaiSawanoExp hpx0 hq_pos hpxq]
    have h := hstep hB0 hB_top ha₁ ha₂ ha₁' (zero_lt_one.trans_le ha₂'1) hrec
      hp_eq.1 hp_eq.2 hq_eq.1 hq_eq.2
    exact ⟨(mul_le_mul_left (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (min_le_left _ _)) _) _).trans h.1,
      h.2.trans (mul_le_mul_left (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _) _)⟩
  · have hp_eq := hlg_p x₀ hr hge1
    have hq_eq := hlg_q x₀ hr hge1
    have hrec : 1 / varExpInfty (nakaiSawanoExp p q) = -(1 / q) + 1 / varExpInfty p := by
      rw [varExpInfty_nakaiSawanoExp hp hq]
      have hinf_pos : 0 < varExpInfty p :=
        (zero_lt_one.trans_le hp.isVariableExponent.one_le_varExpMin).trans_le
          hp.varExpMin_le_varExpInfty
      have hsub_pos : 0 < q - varExpInfty p := sub_pos.mpr (hp.varExpInfty_le_varExpMax.trans_lt hq)
      field_simp [hinf_pos.ne', hq_pos.ne', hsub_pos.ne']; ring
    have h := hstep hB0 hB_top hb₁ hb₂ hb₁' (zero_lt_one.trans_le hb₂'1) hrec
      hp_eq.1 hp_eq.2 hq_eq.1 hq_eq.2
    exact ⟨(mul_le_mul_left (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _) _).trans h.1,
      h.2.trans (mul_le_mul_left (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _) _)⟩

/-- **Nakai–Sawano closed-ball indicator norm equivalence**. -/
theorem exists_eVarLpNorm_indicator_closedBall_nakaiSawano_equiv {p : E → ℝ} {q : ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) (hq : varExpMax μ p < q) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (x₀ : E) {r : ℝ}, 0 < r →
        ENNReal.ofReal c₁ * (μ (Metric.closedBall x₀ r)) ^ (-(1 / q)) *
            eVarLpNorm p ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ ≤
          eVarLpNorm (nakaiSawanoExp p q) ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ ∧
        eVarLpNorm (nakaiSawanoExp p q) ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ ≤
          ENNReal.ofReal c₂ * (μ (Metric.closedBall x₀ r)) ^ (-(1 / q)) *
            eVarLpNorm p ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ := exists_eVarLpNorm_indicator_ball_nakaiSawano_equiv hp hq
  refine ⟨c₁, c₂, hc₁, hc₁₂, fun x₀ {r} hr ↦ ?_⟩
  rw [μ.addHaar_closedBall_eq_addHaar_ball x₀ r, eVarLpNorm_indicator_closedBall_eq_ball,
    eVarLpNorm_indicator_closedBall_eq_ball]
  exact hbd x₀ hr

end DieningBallNorm

/-! ### 3. Izuki's Conjugate Ball Product and Subset-to-Ball Power Bounds (`thm:varlp-subset-ball`)
-/

section IzukiBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Izuki's two-sided conjugate ball product equivalence**: for a globally log-Hölder exponent
`p` with `1 < varExpMin μ p`, `‖χ_B‖_{p(·)} * ‖χ_B‖_{p'(·)} ≃ μ(B)` uniformly over all open
balls `B = Metric.ball x₀ r` (`r > 0`), with sharp lower constant
`(1 + 1 / varExpMin μ p - 1 / varExpMax μ p)⁻¹`. -/
theorem exists_eVarLpNorm_indicator_ball_mul_conjVarExp_equiv {p : E → ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) (hmin : 1 < varExpMin μ p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r →
      (ENNReal.ofReal (1 + 1 / varExpMin μ p - 1 / varExpMax μ p))⁻¹ * μ (Metric.ball x₀ r) ≤
        eVarLpNorm p ((Metric.ball x₀ r).indicator (1 : E → ℝ)) μ *
          eVarLpNorm (conjVarExp p) ((Metric.ball x₀ r).indicator (1 : E → ℝ)) μ ∧
      eVarLpNorm p ((Metric.ball x₀ r).indicator (1 : E → ℝ)) μ *
          eVarLpNorm (conjVarExp p) ((Metric.ball x₀ r).indicator (1 : E → ℝ)) μ ≤
        ENNReal.ofReal C * μ (Metric.ball x₀ r) := by
  have hp' : IsGlobalLogHolderVarExp μ (conjVarExp p) := hp.conjVarExp hmin
  obtain ⟨a₁, a₂, _, _, ha₂1, hsm_p⟩ :=
    exists_eVarLpNorm_indicator_ball_equiv_of_le hp.isVariableExponent hp.isLocalLogHolder le_rfl
  obtain ⟨a₁', a₂', _, _, ha₂'1, hsm_p'⟩ :=
    exists_eVarLpNorm_indicator_ball_equiv_of_le hp'.isVariableExponent hp'.isLocalLogHolder le_rfl
  obtain ⟨b₁, b₂, _, _, hb₂1, hlg_p⟩ :=
    exists_eVarLpNorm_indicator_ball_equiv_of_one_le
      hp.isVariableExponent hp.isLogHolderAtInfinity
  obtain ⟨b₁', b₂', _, _, hb₂'1, hlg_p'⟩ :=
    exists_eVarLpNorm_indicator_ball_equiv_of_one_le
      hp'.isVariableExponent hp'.isLogHolderAtInfinity
  set rp : ℝ := 1 + 1 / varExpMin μ p - 1 / varExpMax μ p
  have hrp1 : 1 ≤ rp := by
    have := one_div_le_one_div_of_le (zero_lt_one.trans hmin)
      hp.isVariableExponent.varExpMin_le_varExpMax
    dsimp [rp]; linarith
  have hrp0 : 0 < rp := zero_lt_one.trans_le hrp1
  set C : ℝ := max (a₂ * a₂') (b₂ * b₂')
  have hC1 : 1 ≤ C := (one_le_mul_of_one_le_of_one_le ha₂1 ha₂'1).trans (le_max_left _ _)
  refine ⟨C, hC1, fun x₀ {r} hr ↦ ?_⟩
  set B : Set E := Metric.ball x₀ r
  have hB0 : 0 < μ B := Metric.measure_ball_pos μ x₀ hr
  have hB_top : μ B ≠ ⊤ := measure_ball_lt_top.ne
  constructor
  · have hf : AEStronglyMeasurable (B.indicator (1 : E → ℝ)) μ :=
      aestronglyMeasurable_const.indicator Metric.isOpen_ball.measurableSet
    have hhold := lintegral_enorm_mul_le_eVarLpNorm_mul_conjVarExp hp.isVariableExponent hmin hf hf
    have hlhs : ∫⁻ x, ‖B.indicator (1 : E → ℝ) x‖ₑ * ‖B.indicator (1 : E → ℝ) x‖ₑ ∂μ = μ B := by
      have heq : (fun x ↦ ‖B.indicator (1 : E → ℝ) x‖ₑ * ‖B.indicator (1 : E → ℝ) x‖ₑ) =
          B.indicator fun _ ↦ (1 : ℝ≥0∞) := by
        ext x; by_cases hx : x ∈ B <;> simp [hx]
      rw [heq, lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const, one_mul]
    rw [hlhs, mul_assoc] at hhold
    have hrp_ne0 : ENNReal.ofReal rp ≠ 0 := (ENNReal.ofReal_pos.mpr hrp0).ne'
    exact (mul_le_mul_right hhold (ENNReal.ofReal rp)⁻¹).trans_eq
      (by rw [← mul_assoc, ENNReal.inv_mul_cancel hrp_ne0 ENNReal.ofReal_ne_top, one_mul])
  · rcases le_total (μ B) 1 with hle1 | hge1
    · have hle1' : μ B ≤ ENNReal.ofReal 1 := by simpa using hle1
      have hp_hi := (hsm_p x₀ hr hle1' x₀ (Metric.mem_closedBall_self hr.le)).2
      have hp'_hi := (hsm_p' x₀ hr hle1' x₀ (Metric.mem_closedBall_self hr.le)).2
      have hrec : 1 / p x₀ + 1 / conjVarExp p x₀ = 1 :=
        one_div_add_one_div_conjVarExp (hmin.trans_le (hp.varExpMin_le_apply x₀))
      calc
        eVarLpNorm p (B.indicator (1 : E → ℝ)) μ *
            eVarLpNorm (conjVarExp p) (B.indicator (1 : E → ℝ)) μ
          ≤ (ENNReal.ofReal a₂ * (μ B) ^ (1 / p x₀)) *
              (ENNReal.ofReal a₂' * (μ B) ^ (1 / conjVarExp p x₀)) := mul_le_mul' hp_hi hp'_hi
        _ = (ENNReal.ofReal a₂ * ENNReal.ofReal a₂') *
              ((μ B) ^ (1 / p x₀) * (μ B) ^ (1 / conjVarExp p x₀)) := by ring
        _ = ENNReal.ofReal (a₂ * a₂') * μ B := by
            rw [← ENNReal.ofReal_mul (zero_le_one.trans ha₂1),
              ← ENNReal.rpow_add _ _ hB0.ne' hB_top, hrec, ENNReal.rpow_one]
        _ ≤ ENNReal.ofReal C * μ B := by gcongr; exact le_max_left _ _
    · have hp_hi := (hlg_p x₀ hr hge1).2
      have hp'_hi := (hlg_p' x₀ hr hge1).2
      have hrec : 1 / varExpInfty p + 1 / varExpInfty (conjVarExp p) = 1 := by
        rw [varExpInfty_conjVarExp hp hmin]
        exact one_div_add_one_div_conjVarExp (p := id) (x := varExpInfty p)
          (hmin.trans_le hp.varExpMin_le_varExpInfty)
      calc
        eVarLpNorm p (B.indicator (1 : E → ℝ)) μ *
            eVarLpNorm (conjVarExp p) (B.indicator (1 : E → ℝ)) μ
          ≤ (ENNReal.ofReal b₂ * (μ B) ^ (1 / varExpInfty p)) *
              (ENNReal.ofReal b₂' * (μ B) ^ (1 / varExpInfty (conjVarExp p))) :=
            mul_le_mul' hp_hi hp'_hi
        _ = (ENNReal.ofReal b₂ * ENNReal.ofReal b₂') *
              ((μ B) ^ (1 / varExpInfty p) * (μ B) ^ (1 / varExpInfty (conjVarExp p))) := by ring
        _ = ENNReal.ofReal (b₂ * b₂') * μ B := by
            rw [← ENNReal.ofReal_mul (zero_le_one.trans hb₂1),
              ← ENNReal.rpow_add _ _ hB0.ne' hB_top, hrec, ENNReal.rpow_one]
        _ ≤ ENNReal.ofReal C * μ B := by gcongr; exact le_max_right _ _

/-- **Izuki's two-sided conjugate closed-ball product equivalence**. -/
theorem exists_eVarLpNorm_indicator_closedBall_mul_conjVarExp_equiv {p : E → ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) (hmin : 1 < varExpMin μ p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r →
      (ENNReal.ofReal (1 + 1 / varExpMin μ p - 1 / varExpMax μ p))⁻¹ *
          μ (Metric.closedBall x₀ r) ≤
        eVarLpNorm p ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ *
          eVarLpNorm (conjVarExp p) ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ ∧
      eVarLpNorm p ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ *
          eVarLpNorm (conjVarExp p) ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ ≤
        ENNReal.ofReal C * μ (Metric.closedBall x₀ r) := by
  obtain ⟨C, hC1, hbd⟩ := exists_eVarLpNorm_indicator_ball_mul_conjVarExp_equiv hp hmin
  refine ⟨C, hC1, fun x₀ {r} hr ↦ ?_⟩
  rw [μ.addHaar_closedBall_eq_addHaar_ball x₀ r, eVarLpNorm_indicator_closedBall_eq_ball,
    eVarLpNorm_indicator_closedBall_eq_ball]
  exact hbd x₀ hr

/-- **Izuki's subset-to-ball power bound (`ℝ≥0∞` form)**: for a globally log-Hölder exponent `p`,
there exists `C ≥ 1` such that for every open ball `B = Metric.ball x₀ r` (`r > 0`), every
measurable `S ⊆ B`, and every `δ ∈ (0, 1 / varExpMax μ p]`,
`eVarLpNorm p (S.indicator 1) μ ≤`
`ENNReal.ofReal C * (μ S / μ B) ^ δ * eVarLpNorm p (B.indicator 1) μ`. -/
theorem exists_eVarLpNorm_indicator_subset_ball_le {p : E → ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r → ∀ {S : Set E}, S ⊆ Metric.ball x₀ r →
      MeasurableSet S → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / varExpMax μ p →
        eVarLpNorm p (S.indicator (1 : E → ℝ)) μ ≤
          ENNReal.ofReal C * (μ S / μ (Metric.ball x₀ r)) ^ δ *
            eVarLpNorm p ((Metric.ball x₀ r).indicator (1 : E → ℝ)) μ := by
  obtain ⟨c₁, _, hc₁, hc₁1, _, hsm⟩ :=
    exists_eVarLpNorm_indicator_ball_equiv_of_le hp.isVariableExponent hp.isLocalLogHolder le_rfl
  obtain ⟨d₁, d₂, hd₁, hd₁1, hd₂1, hlg⟩ :=
    exists_eVarLpNorm_indicator_ball_equiv_of_one_le
      hp.isVariableExponent hp.isLogHolderAtInfinity
  obtain ⟨d₂', hd₂'1, hlg_set⟩ :=
    exists_eVarLpNorm_indicator_le_rpow_varExpInfty hp.isVariableExponent hp.isLogHolderAtInfinity
  set C : ℝ := max c₁⁻¹ (d₂' / d₁)
  have hC1 : 1 ≤ C := (one_le_inv₀ hc₁ |>.mpr hc₁1).trans (le_max_left _ _)
  have hinv_d₁_le : d₁⁻¹ ≤ C := by
    have h1 : d₁⁻¹ ≤ d₂' / d₁ := by
      rw [div_eq_mul_inv]; exact le_mul_of_one_le_left (by positivity) hd₂'1
    exact h1.trans (le_max_right _ _)
  set pmax : ℝ := varExpMax μ p
  have hpmax0 : 0 < pmax := zero_lt_one.trans_le hp.isVariableExponent.one_le_varExpMax
  refine ⟨C, hC1, fun x₀ {r} hr {S} hSB hS {δ} hδ0 hδ_le ↦ ?_⟩
  set B : Set E := Metric.ball x₀ r
  have hB0 : 0 < μ B := Metric.measure_ball_pos μ x₀ hr
  have hB_top : μ B ≠ ⊤ := measure_ball_lt_top.ne
  rcases eq_or_ne (μ S) 0 with hS0 | hS0_ne
  · have hae0 : S.indicator (1 : E → ℝ) =ᵐ[μ] 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hS0] with x hx
      simp [indicator_of_notMem hx]
    rw [eVarLpNorm_congr_ae hae0, eVarLpNorm_zero hp.isVariableExponent.ae_pos]
    exact bot_le
  have hS0 : 0 < μ S := pos_iff_ne_zero.mpr hS0_ne
  have hS_le_B : μ S ≤ μ B := measure_mono hSB
  have hS_top : μ S ≠ ⊤ := (hS_le_B.trans_lt hB_top.lt_top).ne
  have hratio_le1 : μ S / μ B ≤ 1 := ENNReal.div_le_of_le_mul (by simpa using hS_le_B)
  have hmono_δ : (μ S / μ B) ^ (1 / pmax) ≤ (μ S / μ B) ^ δ :=
    ENNReal.rpow_le_rpow_of_exponent_ge hratio_le1 hδ_le
  suffices hsharp : eVarLpNorm p (S.indicator (1 : E → ℝ)) μ ≤
      ENNReal.ofReal C * (μ S / μ B) ^ (1 / pmax) * eVarLpNorm p (B.indicator (1 : E → ℝ)) μ by
    exact hsharp.trans (by gcongr)
  have hc₁_ne0 : ENNReal.ofReal c₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hc₁).ne'
  have hd₁_ne0 : ENNReal.ofReal d₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hd₁).ne'
  rcases le_total (μ B) 1 with hB1 | hB1
  · have hS1 : μ S ≤ 1 := hS_le_B.trans hB1
    have hcomp : IsCompact (Metric.closedBall x₀ r) := isCompact_closedBall x₀ r
    have hne : (Metric.closedBall x₀ r).Nonempty := ⟨x₀, Metric.mem_closedBall_self hr.le⟩
    obtain ⟨ymax, hymax, hmax⟩ := hcomp.exists_isMaxOn hne hp.continuous.continuousOn
    have hpy_pos : 0 < p ymax := zero_lt_one.trans_le (hp.one_le_apply ymax)
    have hS_hi : eVarLpNorm p (S.indicator (1 : E → ℝ)) μ ≤ (μ S) ^ (1 / p ymax) := by
      have h := eVarLpNorm_indicator_one_le_max_rpow hp.isVariableExponent hS hS0 hS_top
        zero_lt_one (fun z _ ↦ hp.one_le_apply z)
        (fun z hz ↦ hmax (Metric.ball_subset_closedBall (hSB hz)))
      have hmax_eq : max ((μ S) ^ (1 / (1 : ℝ))) ((μ S) ^ (1 / p ymax)) = (μ S) ^ (1 / p ymax) :=
        max_eq_right (ENNReal.rpow_le_rpow_of_exponent_ge hS1
          (one_div_le_one_div_of_le zero_lt_one (hp.one_le_apply ymax)))
      rwa [hmax_eq] at h
    have hB_lo : (μ B) ^ (1 / p ymax) ≤
        ENNReal.ofReal c₁⁻¹ * eVarLpNorm p (B.indicator (1 : E → ℝ)) μ := by
      have h := (hsm x₀ hr (by simpa using hB1) ymax hymax).1
      rw [ENNReal.ofReal_inv_of_pos hc₁]
      exact (mul_le_mul_right h (ENNReal.ofReal c₁)⁻¹).trans_eq'
        (by rw [← mul_assoc, ENNReal.inv_mul_cancel hc₁_ne0 ENNReal.ofReal_ne_top, one_mul])
    have hsplit : (μ S) ^ (1 / p ymax) = (μ S / μ B) ^ (1 / p ymax) * (μ B) ^ (1 / p ymax) := by
      rw [ENNReal.div_rpow_of_nonneg _ _ (by positivity),
        ENNReal.div_mul_cancel (ENNReal.rpow_pos hB0 hB_top).ne'
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hB_top).ne]
    have hexp : (μ S / μ B) ^ (1 / p ymax) ≤ (μ S / μ B) ^ (1 / pmax) :=
      ENNReal.rpow_le_rpow_of_exponent_ge hratio_le1
        (one_div_le_one_div_of_le hpy_pos (hp.apply_le_varExpMax ymax))
    calc
      eVarLpNorm p (S.indicator (1 : E → ℝ)) μ
        ≤ (μ S / μ B) ^ (1 / p ymax) * (μ B) ^ (1 / p ymax) := hsplit ▸ hS_hi
      _ ≤ (μ S / μ B) ^ (1 / pmax) *
            (ENNReal.ofReal c₁⁻¹ * eVarLpNorm p (B.indicator (1 : E → ℝ)) μ) :=
          mul_le_mul' hexp hB_lo
      _ = ENNReal.ofReal c₁⁻¹ * (μ S / μ B) ^ (1 / pmax) *
            eVarLpNorm p (B.indicator (1 : E → ℝ)) μ := by ring
      _ ≤ ENNReal.ofReal C * (μ S / μ B) ^ (1 / pmax) *
            eVarLpNorm p (B.indicator (1 : E → ℝ)) μ := by gcongr; exact le_max_left _ _
  · rcases le_total (μ S) 1 with hS1 | hS1
    · have hS_hi : eVarLpNorm p (S.indicator (1 : E → ℝ)) μ ≤ (μ S) ^ (1 / pmax) := by
        have h := eVarLpNorm_indicator_one_le_max_rpow hp.isVariableExponent hS hS0 hS_top
          zero_lt_one (fun z _ ↦ hp.one_le_apply z) (fun z _ ↦ hp.apply_le_varExpMax z)
        have hmax_eq : max ((μ S) ^ (1 / (1 : ℝ))) ((μ S) ^ (1 / pmax)) = (μ S) ^ (1 / pmax) :=
          max_eq_right (ENNReal.rpow_le_rpow_of_exponent_ge hS1
            (one_div_le_one_div_of_le zero_lt_one hp.isVariableExponent.one_le_varExpMax))
        rwa [hmax_eq] at h
      have hinf_pos : 0 < varExpInfty p :=
        (zero_lt_one.trans_le hp.isVariableExponent.one_le_varExpMin).trans_le
          hp.varExpMin_le_varExpInfty
      have hB_lo : (μ B) ^ (1 / pmax) ≤
          ENNReal.ofReal d₁⁻¹ * eVarLpNorm p (B.indicator (1 : E → ℝ)) μ := by
        have h1 : (μ B) ^ (1 / pmax) ≤ (μ B) ^ (1 / varExpInfty p) :=
          ENNReal.rpow_le_rpow_of_exponent_le hB1
            (one_div_le_one_div_of_le hinf_pos hp.varExpInfty_le_varExpMax)
        have h2 := (hlg x₀ hr hB1).1
        rw [ENNReal.ofReal_inv_of_pos hd₁]
        exact h1.trans ((mul_le_mul_right h2 (ENNReal.ofReal d₁)⁻¹).trans_eq'
          (by rw [← mul_assoc, ENNReal.inv_mul_cancel hd₁_ne0 ENNReal.ofReal_ne_top, one_mul]))
      have hsplit : (μ S) ^ (1 / pmax) = (μ S / μ B) ^ (1 / pmax) * (μ B) ^ (1 / pmax) := by
        rw [ENNReal.div_rpow_of_nonneg _ _ (by positivity),
          ENNReal.div_mul_cancel (ENNReal.rpow_pos hB0 hB_top).ne'
            (ENNReal.rpow_lt_top_of_nonneg (by positivity) hB_top).ne]
      calc
        eVarLpNorm p (S.indicator (1 : E → ℝ)) μ
          ≤ (μ S / μ B) ^ (1 / pmax) * (μ B) ^ (1 / pmax) := hsplit ▸ hS_hi
        _ ≤ (μ S / μ B) ^ (1 / pmax) *
              (ENNReal.ofReal d₁⁻¹ * eVarLpNorm p (B.indicator (1 : E → ℝ)) μ) := by gcongr
        _ = ENNReal.ofReal d₁⁻¹ * (μ S / μ B) ^ (1 / pmax) *
              eVarLpNorm p (B.indicator (1 : E → ℝ)) μ := by ring
        _ ≤ ENNReal.ofReal C * (μ S / μ B) ^ (1 / pmax) *
              eVarLpNorm p (B.indicator (1 : E → ℝ)) μ := by gcongr
    · have hinf_pos : 0 < varExpInfty p :=
        (zero_lt_one.trans_le hp.isVariableExponent.one_le_varExpMin).trans_le
          hp.varExpMin_le_varExpInfty
      have hS_hi := hlg_set hS hS1 hS_top
      have hB_lo : (μ B) ^ (1 / varExpInfty p) ≤
          ENNReal.ofReal d₁⁻¹ * eVarLpNorm p (B.indicator (1 : E → ℝ)) μ := by
        have h := (hlg x₀ hr hB1).1
        rw [ENNReal.ofReal_inv_of_pos hd₁]
        exact (mul_le_mul_right h (ENNReal.ofReal d₁)⁻¹).trans_eq'
          (by rw [← mul_assoc, ENNReal.inv_mul_cancel hd₁_ne0 ENNReal.ofReal_ne_top, one_mul])
      have hsplit : (μ S) ^ (1 / varExpInfty p) =
          (μ S / μ B) ^ (1 / varExpInfty p) * (μ B) ^ (1 / varExpInfty p) := by
        rw [ENNReal.div_rpow_of_nonneg _ _ (by positivity),
          ENNReal.div_mul_cancel (ENNReal.rpow_pos hB0 hB_top).ne'
            (ENNReal.rpow_lt_top_of_nonneg (by positivity) hB_top).ne]
      have hexp : (μ S / μ B) ^ (1 / varExpInfty p) ≤ (μ S / μ B) ^ (1 / pmax) :=
        ENNReal.rpow_le_rpow_of_exponent_ge hratio_le1
          (one_div_le_one_div_of_le hinf_pos hp.varExpInfty_le_varExpMax)
      calc
        eVarLpNorm p (S.indicator (1 : E → ℝ)) μ
          ≤ ENNReal.ofReal d₂' * ((μ S / μ B) ^ (1 / varExpInfty p) *
              (μ B) ^ (1 / varExpInfty p)) := hsplit ▸ hS_hi
        _ ≤ ENNReal.ofReal d₂' * ((μ S / μ B) ^ (1 / pmax) *
              (ENNReal.ofReal d₁⁻¹ * eVarLpNorm p (B.indicator (1 : E → ℝ)) μ)) := by
            gcongr
        _ = (ENNReal.ofReal d₂' * ENNReal.ofReal d₁⁻¹) * (μ S / μ B) ^ (1 / pmax) *
              eVarLpNorm p (B.indicator (1 : E → ℝ)) μ := by ring
        _ = ENNReal.ofReal (d₂' / d₁) * (μ S / μ B) ^ (1 / pmax) *
              eVarLpNorm p (B.indicator (1 : E → ℝ)) μ := by
            rw [← ENNReal.ofReal_mul (zero_le_one.trans hd₂'1), ← div_eq_mul_inv]
        _ ≤ ENNReal.ofReal C * (μ S / μ B) ^ (1 / pmax) *
              eVarLpNorm p (B.indicator (1 : E → ℝ)) μ := by gcongr; exact le_max_right _ _

/-- **Izuki's subset-to-closed-ball power bound (`ℝ≥0∞` form)**. -/
theorem exists_eVarLpNorm_indicator_subset_closedBall_le {p : E → ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r → ∀ {S : Set E}, S ⊆ Metric.closedBall x₀ r →
      MeasurableSet S → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / varExpMax μ p →
        eVarLpNorm p (S.indicator (1 : E → ℝ)) μ ≤
          ENNReal.ofReal C * (μ S / μ (Metric.closedBall x₀ r)) ^ δ *
            eVarLpNorm p ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ := by
  obtain ⟨C, hC1, hbd⟩ := exists_eVarLpNorm_indicator_subset_ball_le hp
  refine ⟨C, hC1, fun x₀ {r} hr {S} hSC hS {δ} hδ0 hδ_le ↦ ?_⟩
  set S' : Set E := S ∩ Metric.ball x₀ r
  have hdiff_sub : S \ S' ⊆ Metric.sphere x₀ r := fun x ⟨hxS, hxnot⟩ ↦ by
    have hxb : x ∉ Metric.ball x₀ r := fun hb ↦ hxnot ⟨hxS, hb⟩
    rw [← Metric.closedBall_sdiff_ball]
    exact ⟨hSC hxS, hxb⟩
  have hdiff_null : μ (S \ S') = 0 := measure_mono_null hdiff_sub (μ.addHaar_sphere x₀ r)
  have hμ_eq : μ S' = μ S := by
    have h1 : μ S ≤ μ S' + μ (S \ S') := by
      calc
        μ S = μ (S' ∪ (S \ S')) := by rw [Set.union_sdiff_cancel Set.inter_subset_left]
        _ ≤ μ S' + μ (S \ S') := measure_union_le _ _
    rw [hdiff_null, add_zero] at h1
    exact le_antisymm (measure_mono Set.inter_subset_left) h1
  have hae_ind : S.indicator (1 : E → ℝ) =ᵐ[μ] S'.indicator (1 : E → ℝ) := by
    filter_upwards [compl_mem_ae_iff.mpr hdiff_null] with x hx
    by_cases hxS' : x ∈ S'
    · rw [indicator_of_mem hxS'.1, indicator_of_mem hxS']
    · have hxS : x ∉ S := fun h ↦ hx ⟨h, hxS'⟩
      rw [indicator_of_notMem hxS, indicator_of_notMem hxS']
  rw [eVarLpNorm_congr_ae hae_ind, ← hμ_eq, μ.addHaar_closedBall_eq_addHaar_ball x₀ r,
    eVarLpNorm_indicator_closedBall_eq_ball]
  exact hbd x₀ hr Set.inter_subset_right (hS.inter Metric.isOpen_ball.measurableSet) hδ0 hδ_le

/-- **Izuki's subset-to-ball power bound (real-valued quotient form)**. -/
theorem exists_varLpNorm_indicator_subset_ball_div_le {p : E → ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r → ∀ {S : Set E}, S ⊆ Metric.ball x₀ r →
      MeasurableSet S → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / varExpMax μ p →
        varLpNorm p (S.indicator (1 : E → ℝ)) μ /
            varLpNorm p ((Metric.ball x₀ r).indicator (1 : E → ℝ)) μ ≤
          C * (μ.real S / μ.real (Metric.ball x₀ r)) ^ δ := by
  obtain ⟨C, hC1, hbd⟩ := exists_eVarLpNorm_indicator_subset_ball_le hp
  refine ⟨C, hC1, fun x₀ {r} hr {S} hSB hS {δ} hδ0 hδ_le ↦ ?_⟩
  set B : Set E := Metric.ball x₀ r
  have hB0 : 0 < μ B := Metric.measure_ball_pos μ x₀ hr
  have hB_top : μ B ≠ ⊤ := measure_ball_lt_top.ne
  have hNB_pos : 0 < eVarLpNorm p (B.indicator (1 : E → ℝ)) μ :=
    eVarLpNorm_indicator_one_pos hp.isVariableExponent Metric.isOpen_ball.measurableSet hB0 hB_top
  have hNB_top : eVarLpNorm p (B.indicator (1 : E → ℝ)) μ < ⊤ :=
    eVarLpNorm_indicator_one_lt_top hp.isVariableExponent
      Metric.isOpen_ball.measurableSet hB0 hB_top
  have hvarB_pos : 0 < varLpNorm p (B.indicator (1 : E → ℝ)) μ :=
    ENNReal.toReal_pos hNB_pos.ne' hNB_top.ne
  have hrhs_top : ENNReal.ofReal C * (μ S / μ B) ^ δ *
      eVarLpNorm p (B.indicator (1 : E → ℝ)) μ ≠ ⊤ := by
    have hdiv_le1 : μ S / μ B ≤ 1 := ENNReal.div_le_of_le_mul (by simpa using measure_mono hSB)
    have hdiv_top : (μ S / μ B) ^ δ ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg hδ0.le (hdiv_le1.trans_lt ENNReal.one_lt_top).ne).ne
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdiv_top) hNB_top.ne
  have hreal := ENNReal.toReal_mono hrhs_top (hbd x₀ hr hSB hS hδ0 hδ_le)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hC1),
    ← ENNReal.toReal_rpow, ENNReal.toReal_div] at hreal
  exact (div_le_iff₀ hvarB_pos).mpr hreal

/-- **Izuki's subset-to-closed-ball power bound (real-valued quotient form)**. -/
theorem exists_varLpNorm_indicator_subset_closedBall_div_le {p : E → ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r → ∀ {S : Set E}, S ⊆ Metric.closedBall x₀ r →
      MeasurableSet S → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / varExpMax μ p →
        varLpNorm p (S.indicator (1 : E → ℝ)) μ /
            varLpNorm p ((Metric.closedBall x₀ r).indicator (1 : E → ℝ)) μ ≤
          C * (μ.real S / μ.real (Metric.closedBall x₀ r)) ^ δ := by
  obtain ⟨C, hC1, hbd⟩ := exists_eVarLpNorm_indicator_subset_closedBall_le hp
  refine ⟨C, hC1, fun x₀ {r} hr {S} hSC hS {δ} hδ0 hδ_le ↦ ?_⟩
  set B : Set E := Metric.closedBall x₀ r
  have hB0 : 0 < μ B := by
    rw [μ.addHaar_closedBall_eq_addHaar_ball x₀ r]; exact Metric.measure_ball_pos μ x₀ hr
  have hB_top : μ B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hNB_pos : 0 < eVarLpNorm p (B.indicator (1 : E → ℝ)) μ :=
    eVarLpNorm_indicator_one_pos hp.isVariableExponent Metric.isClosed_closedBall.measurableSet
      hB0 hB_top
  have hNB_top : eVarLpNorm p (B.indicator (1 : E → ℝ)) μ < ⊤ :=
    eVarLpNorm_indicator_one_lt_top hp.isVariableExponent Metric.isClosed_closedBall.measurableSet
      hB0 hB_top
  have hvarB_pos : 0 < varLpNorm p (B.indicator (1 : E → ℝ)) μ :=
    ENNReal.toReal_pos hNB_pos.ne' hNB_top.ne
  have hrhs_top : ENNReal.ofReal C * (μ S / μ B) ^ δ *
      eVarLpNorm p (B.indicator (1 : E → ℝ)) μ ≠ ⊤ := by
    have hdiv_le1 : μ S / μ B ≤ 1 := ENNReal.div_le_of_le_mul (by simpa using measure_mono hSC)
    have hdiv_top : (μ S / μ B) ^ δ ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg hδ0.le (hdiv_le1.trans_lt ENNReal.one_lt_top).ne).ne
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdiv_top) hNB_top.ne
  have hreal := ENNReal.toReal_mono hrhs_top (hbd x₀ hr hSC hS hδ0 hδ_le)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hC1),
    ← ENNReal.toReal_rpow, ENNReal.toReal_div] at hreal
  exact (div_le_iff₀ hvarB_pos).mpr hreal

end IzukiBounds

end MeasureTheory

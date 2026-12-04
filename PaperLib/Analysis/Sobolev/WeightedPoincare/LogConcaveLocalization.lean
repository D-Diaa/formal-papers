module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Convex.LogConcave

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Log-Concave Density Bounds, One-Dimensional Four-Function Inequality, and Exponential Decay

This module develops foundational analytic estimates for log-concave functions and probability
densities used in log-concave localization and Bobkov's Poincaré inequality: algebraic closure
properties of real-valued functions with log-concave `ℝ≥0∞`-lifts, one-dimensional median,
supremum, first-moment, hazard-rate, and `[0, 1]` four-function inequalities, and `d`-dimensional
exponential tail decay with finite first and second moments on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `PaperLib.MeasureTheory.logConcave_rpow_le`, `PaperLib.MeasureTheory.logConcave_min_le`:
  real-valued segment inequalities for nonnegative functions with log-concave `ℝ≥0∞`-lifts.
* `PaperLib.MeasureTheory.logConcave_comp_affine`, `PaperLib.MeasureTheory.logConcave_mul_const`,
  `PaperLib.MeasureTheory.logConcave_indicator_convex`: preservation of log-concavity under affine
  precomposition, nonnegative scalar multiplication, and convex-set indicators.
* `PaperLib.MeasureTheory.exists_median_of_logConcave`: existence and strict positivity at a median
  of a one-dimensional log-concave probability density.
* `PaperLib.MeasureTheory.logConcave_apply_le_two_mul_median`: pointwise upper bound
  `ρ t ≤ 2 * ρ m` relative to a median `m`.
* `PaperLib.MeasureTheory.one_div_sixteen_mul_median_le_integral_abs_sub`: lower bound
  `1 / (16 * ρ m) ≤ ∫ t, |t - t₀| * ρ t` on the first absolute moment around any basepoint `t₀`.
* `PaperLib.MeasureTheory.two_mul_Iic_mul_Ici_le_div_median`: one-dimensional hazard-rate / Cheeger
  bound `2 * (∫ t in Iic r, ρ t) * (∫ t in Ici r, ρ t) ≤ ρ r / ρ m`.
* `PaperLib.MeasureTheory.logConcave_four_function_Icc`: one-dimensional four-function inequality
  on `[0, 1]` for `C¹` nonnegative functions against bounded log-concave weights.
* `PaperLib.MeasureTheory.exists_exp_decay_of_logConcave`: exponential tail decay
  `w x ≤ C * Real.exp (-a * ‖x‖)` for integrable log-concave probability densities on
  `EuclideanSpace ℝ (Fin d)`.
* `PaperLib.MeasureTheory.integrable_sq_norm_mul_of_logConcave`,
  `PaperLib.MeasureTheory.integrable_smul_of_logConcave`: finiteness of the second moment and
  barycenter integral for log-concave probability densities on `EuclideanSpace ℝ (Fin d)`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### Closure and segment properties for log-concave real functions -/

/-- For a nonnegative real-valued function `ρ` whose `ℝ≥0∞`-lift is log-concave,
`ρ x ^ a * ρ y ^ b ≤ ρ (a • x + b • y)` whenever `0 ≤ a`, `0 ≤ b`, and `a + b = 1`. -/
theorem logConcave_rpow_le {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ρ : E → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hρ_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (ρ x)))
    {x y : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ρ x ^ a * ρ y ^ b ≤ ρ (a • x + b • y) := by
  have h := hρ_lc.rpow_mul_rpow_le (x := x) (y := y) ha hb hab
  rw [ENNReal.ofReal_rpow_of_nonneg (hρ_nn x) ha, ENNReal.ofReal_rpow_of_nonneg (hρ_nn y) hb,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hρ_nn x) a),
    ENNReal.ofReal_le_ofReal_iff (hρ_nn _)] at h
  exact h

/-- For a nonnegative real-valued function `ρ` whose `ℝ≥0∞`-lift is log-concave,
`min (ρ x) (ρ y) ≤ ρ (a • x + b • y)` whenever `0 ≤ a`, `0 ≤ b`, and `a + b = 1`. -/
theorem logConcave_min_le {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ρ : E → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hρ_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (ρ x)))
    {x y : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    min (ρ x) (ρ y) ≤ ρ (a • x + b • y) := by
  have h := hρ_lc.ge_on_segment' (x := x) (y := y) ha hb hab
  exact (ENNReal.ofReal_le_ofReal_iff (hρ_nn _)).1
    ((le_min (ENNReal.ofReal_le_ofReal (min_le_left _ _))
      (ENNReal.ofReal_le_ofReal (min_le_right _ _))).trans h)

/-- Precomposing a log-concave function with an affine map `x ↦ p + L x` preserves
log-concavity. -/
theorem logConcave_comp_affine {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {f : F → ℝ≥0∞} (hf : TauCeti.LogConcave f)
    (p : F) (L : E →ₗ[ℝ] F) :
    TauCeti.LogConcave (fun x ↦ f (p + L x)) := by
  refine TauCeti.logConcave_def.2 fun x y a b ha hb hab ↦ ?_
  have haff : p + L (a • x + b • y) = a • (p + L x) + b • (p + L y) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm, ← add_smul, hab,
      one_smul]
  rw [haff]
  exact hf.rpow_mul_rpow_le ha hb hab

private lemma logConcave_comp_neg {ρ : ℝ → ℝ}
    (hρ_lc : TauCeti.LogConcave (fun t ↦ ENNReal.ofReal (ρ t))) :
    TauCeti.LogConcave (fun t ↦ ENNReal.ofReal (ρ (-t))) :=
  hρ_lc.comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)

/-- Scaling a real-valued function with log-concave `ℝ≥0∞`-lift by a nonnegative constant `c`
preserves log-concavity. -/
theorem logConcave_mul_const {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ρ : E → ℝ} (hρ_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (ρ x)))
    {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (c * ρ x)) := by
  have h := (TauCeti.logConcave_const (E := E) (ENNReal.ofReal c)).mul hρ_lc
  rwa [show (fun x ↦ ENNReal.ofReal (c * ρ x)) =
      (fun _ ↦ ENNReal.ofReal c) * (fun x ↦ ENNReal.ofReal (ρ x)) by
    funext x; exact ENNReal.ofReal_mul hc]

/-- Restricting a real-valued function with log-concave `ℝ≥0∞`-lift to the indicator of a convex
set preserves log-concavity. -/
theorem logConcave_indicator_convex {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ρ : E → ℝ} (hρ_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (ρ x)))
    {s : Set E} (hs : Convex ℝ s) :
    TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (s.indicator ρ x)) := by
  have h := (hs.logConcave_indicator 1).mul hρ_lc
  rwa [show (fun x ↦ ENNReal.ofReal (s.indicator ρ x)) =
      (s.indicator fun _ ↦ (1 : ℝ≥0∞)) * (fun x ↦ ENNReal.ofReal (ρ x)) by
    funext x; by_cases hx : x ∈ s <;> simp [hx]]

/-! ### Section 1: One-dimensional log-concave density bounds -/

private lemma integral_Iic_add_Ici {ρ : ℝ → ℝ} (hρ_int : Integrable ρ volume) (r : ℝ) :
    (∫ t in Iic r, ρ t) + (∫ t in Ici r, ρ t) = ∫ t, ρ t := by
  rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm,
    ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hρ_int.integrableOn hρ_int.integrableOn, Iic_union_Ioi, setIntegral_univ]

private lemma integral_Iic_comp_neg (ρ : ℝ → ℝ) (a : ℝ) :
    (∫ s in Iic (-a), ρ (-s)) = ∫ s in Ici a, ρ s := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
    ← integral_neg_eq_self ((Ici a).indicator ρ) volume]
  congr 1 with s
  by_cases hs : s ≤ -a <;> simp [hs, show a ≤ -s ↔ s ≤ -a by constructor <;> intro h <;> linarith]

private lemma integral_Ici_comp_neg (ρ : ℝ → ℝ) (a : ℝ) :
    (∫ s in Ici (-a), ρ (-s)) = ∫ s in Iic a, ρ s := by
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Iic,
    ← integral_neg_eq_self ((Iic a).indicator ρ) volume]
  congr 1 with s
  by_cases hs : -a ≤ s <;> simp [hs, show -s ≤ a ↔ -a ≤ s by constructor <;> intro h <;> linarith]

private lemma continuous_integral_Iic {ρ : ℝ → ℝ} (hρ_int : Integrable ρ volume) :
    Continuous (fun r : ℝ ↦ ∫ t in Iic r, ρ t) := by
  rw [continuous_iff_continuousAt]
  intro r
  simp_rw [← integral_indicator measurableSet_Iic]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖ρ t‖)
    (Eventually.of_forall fun _ ↦ (hρ_int.indicator measurableSet_Iic).aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ Iic s <;> simp [ht])
    hρ_int.norm ?_
  filter_upwards [(ae_iff.2 (by simp) : ∀ᵐ t : ℝ, t ≠ r)] with t ht
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · exact tendsto_const_nhds.congr'
      (mem_of_superset (isOpen_Ioi.mem_nhds hlt) fun s hs ↦ by simp [le_of_lt hs, le_of_lt hlt])
  · exact tendsto_const_nhds.congr'
      (mem_of_superset (isOpen_Iio.mem_nhds hgt) fun s hs ↦ by simp [not_le.2 hs, not_le.2 hgt])

private lemma tendsto_integral_Iic_atBot {ρ : ℝ → ℝ} (hρ_int : Integrable ρ volume) :
    Tendsto (fun r : ℝ ↦ ∫ t in Iic r, ρ t) atBot (𝓝 0) := by
  simp_rw [← integral_indicator measurableSet_Iic]
  rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖ρ t‖)
    (Eventually.of_forall fun _ ↦ (hρ_int.indicator measurableSet_Iic).aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ Iic s <;> simp [ht])
    hρ_int.norm (Eventually.of_forall fun t ↦ tendsto_const_nhds.congr'
      ((eventually_lt_atBot t).mono fun s hs ↦ by simp [not_le.2 hs]))

private lemma tendsto_integral_Iic_atTop {ρ : ℝ → ℝ} (hρ_int : Integrable ρ volume) :
    Tendsto (fun r : ℝ ↦ ∫ t in Iic r, ρ t) atTop (𝓝 (∫ t, ρ t)) := by
  simp_rw [← integral_indicator measurableSet_Iic]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖ρ t‖)
    (Eventually.of_forall fun _ ↦ (hρ_int.indicator measurableSet_Iic).aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ Iic s <;> simp [ht])
    hρ_int.norm (Eventually.of_forall fun t ↦ tendsto_const_nhds.congr'
      ((eventually_ge_atTop t).mono fun s hs ↦ by simp [hs]))

/-- Every one-dimensional integrable log-concave probability density admits a median `m` with
half of its mass on each side and strictly positive density `ρ m > 0`. -/
theorem exists_median_of_logConcave {ρ : ℝ → ℝ}
    (hρ_nn : ∀ t, 0 ≤ ρ t) (hρ_int : Integrable ρ volume) (hρ_prob : ∫ t, ρ t = 1)
    (hρ_lc : TauCeti.LogConcave (fun t ↦ ENNReal.ofReal (ρ t))) :
    ∃ m : ℝ, (∫ t in Iic m, ρ t) = 1 / 2 ∧ (∫ t in Ici m, ρ t) = 1 / 2 ∧ 0 < ρ m := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 <| (tendsto_integral_Iic_atBot hρ_int).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨b, hb⟩ := eventually_atTop.1 <| (hρ_prob ▸ tendsto_integral_Iic_atTop hρ_int).eventually
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨m, _, hm⟩ := intermediate_value_Icc (min_le_max (a := a) (b := b))
    (continuous_integral_Iic hρ_int).continuousOn
    ⟨le_of_lt (ha _ (min_le_left a b)), le_of_lt (hb _ (le_max_right a b))⟩
  have hm_right : (∫ t in Ici m, ρ t) = 1 / 2 := by linarith [integral_Iic_add_Ici hρ_int m]
  have hm_pos : 0 < ρ m := by
    by_contra hle
    have hm0 : ρ m = 0 := le_antisymm (not_lt.1 hle) (hρ_nn m)
    have hex_left : ∃ x < m, 0 < ρ x := by
      by_contra hno; push Not at hno
      have h0 : ∫ t in Iic m, ρ t = 0 := by
        rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
        exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ le_antisymm (hno t ht) (hρ_nn t)
      linarith
    have hex_right : ∃ y > m, 0 < ρ y := by
      by_contra hno; push Not at hno
      have h0 : ∫ t in Ici m, ρ t = 0 := by
        rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm]
        exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ le_antisymm (hno t ht) (hρ_nn t)
      linarith
    obtain ⟨x, hxm, hρx⟩ := hex_left
    obtain ⟨y, hym, hρy⟩ := hex_right
    have hxy : 0 < y - x := by linarith
    have hmin := logConcave_min_le hρ_nn hρ_lc (x := x) (y := y)
      (a := (y - m) / (y - x)) (b := (m - x) / (y - x))
      (div_nonneg (by linarith) hxy.le) (div_nonneg (by linarith) hxy.le) (by field_simp; ring)
    rw [show ((y - m) / (y - x)) • x + ((m - x) / (y - x)) • y = m by
      simp only [smul_eq_mul]; field_simp; ring, hm0] at hmin
    exact not_le_of_gt (lt_min hρx hρy) hmin
  exact ⟨m, hm, hm_right, hm_pos⟩

private lemma integral_Iic_exp_neg {c m : ℝ} (hc : 0 < c) :
    (∫ x in Iic m, Real.exp (-c * (m - x))) = 1 / c := by
  have h1 : (∫ x in Iic m, Real.exp (-c * (m - x))) = ∫ s in Ici (0 : ℝ), Real.exp (-c * s) := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
      ← integral_sub_left_eq_self ((Ici (0 : ℝ)).indicator (fun u ↦ Real.exp (-c * u))) volume m]
    congr 1 with x; by_cases hx : x ≤ m <;> simp [hx, sub_nonneg]
  rw [h1, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  simpa [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, Real.rpow_neg_one] using
    integral_exp_neg_mul_rpow zero_lt_one hc

private lemma integral_Ici_exp_neg {c r : ℝ} (hc : 0 < c) :
    (∫ x in Ici r, Real.exp (-c * (x - r))) = 1 / c := by
  have h1 : (∫ x in Ici r, Real.exp (-c * (x - r))) = ∫ s in Ici (0 : ℝ), Real.exp (-c * s) := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici,
      ← integral_sub_right_eq_self (μ := volume)
        ((Ici (0 : ℝ)).indicator (fun u ↦ Real.exp (-c * u))) r]
    congr 1 with x; by_cases hx : r ≤ x <;> simp [hx, sub_nonneg]
  rw [h1, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  simpa [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, Real.rpow_neg_one] using
    integral_exp_neg_mul_rpow zero_lt_one hc

private lemma integrableOn_Iic_exp_neg {c m : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x ↦ Real.exp (-c * (m - x))) (Iic m) volume := by
  have h0 : IntegrableOn (fun s ↦ Real.exp (-c * s)) (Ici 0) volume := by
    rw [integrableOn_congr_set_ae Ioi_ae_eq_Ici.symm]
    exact integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc) 0
  rw [← integrable_indicator_iff measurableSet_Iic]
  rw [← integrable_indicator_iff measurableSet_Ici] at h0
  exact (h0.comp_sub_left m).congr (Eventually.of_forall fun x ↦ by
    by_cases hx : x ≤ m <;> simp [hx, sub_nonneg])

private lemma integrableOn_Ici_exp_neg {c r : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x ↦ Real.exp (-c * (x - r))) (Ici r) volume := by
  have h0 : IntegrableOn (fun s ↦ Real.exp (-c * s)) (Ici 0) volume := by
    rw [integrableOn_congr_set_ae Ioi_ae_eq_Ici.symm]
    exact integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc) 0
  rw [← integrable_indicator_iff measurableSet_Ici] at h0 ⊢
  exact (h0.comp_sub_right r).congr (Eventually.of_forall fun x ↦ by
    by_cases hx : r ≤ x <;> simp [hx, sub_nonneg])

private lemma integral_Icc_exp_mul_sub {a b c : ℝ} (hab : a ≤ b) (hc : c ≠ 0) :
    (∫ x in Icc a b, Real.exp (c * (x - a))) = (Real.exp (c * (b - a)) - 1) / c := by
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t ↦ Real.exp (c * (t - a)) / c) (Real.exp (c * (x - a))) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t ↦ c * (t - a)) c x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul c
    simpa [mul_div_cancel_right₀ _ hc] using h1.exp.div_const c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x ↦ Real.exp (c * (x - a))).intervalIntegrable a b)]
  simp [sub_div]

/-- Secant interpolation lower bound for a 1D log-concave function on `[a, b]`. -/
private lemma logConcave_secant_ge {ρ : ℝ → ℝ} {a b : ℝ}
    (hρ_nn : ∀ s, 0 ≤ ρ s) (hρ_lc : TauCeti.LogConcave (fun s ↦ ENNReal.ofReal (ρ s)))
    (hab : a < b) (ha : 0 < ρ a) (hb : 0 < ρ b) {x : ℝ} (hx : x ∈ Icc a b) :
    ρ a * Real.exp ((Real.log (ρ b / ρ a) / (b - a)) * (x - a)) ≤ ρ x := by
  have hd : 0 < b - a := sub_pos.2 hab
  let θ := (x - a) / (b - a)
  have hlc := logConcave_rpow_le hρ_nn hρ_lc (x := a) (y := b)
    (a := 1 - θ) (b := θ) (sub_nonneg.2 ((div_le_one hd).2 (by linarith [hx.2])))
    (div_nonneg (sub_nonneg.2 hx.1) hd.le) (by ring)
  rw [show (1 - θ) • a + θ • b = x by simp only [smul_eq_mul, θ]; field_simp; ring] at hlc
  refine (le_of_eq ?_).trans hlc
  rw [show (Real.log (ρ b / ρ a) / (b - a)) * (x - a) = Real.log (ρ b / ρ a) * θ by
        dsimp only [θ]; ring,
    Real.exp_mul, Real.exp_log (div_pos hb ha), Real.div_rpow hb.le ha.le,
    Real.rpow_sub ha, Real.rpow_one]
  ring

/-- Secant extrapolation upper bound on `Iic a` when `a < b`. -/
private lemma logConcave_secant_le_left {ρ : ℝ → ℝ} {a b : ℝ}
    (hρ_nn : ∀ s, 0 ≤ ρ s) (hρ_lc : TauCeti.LogConcave (fun s ↦ ENNReal.ofReal (ρ s)))
    (hab : a < b) (ha : 0 < ρ a) (hb : 0 < ρ b) {x : ℝ} (hx : x ≤ a) :
    ρ x ≤ ρ a * Real.exp (-(Real.log (ρ b / ρ a) / (b - a)) * (a - x)) := by
  have hd : 0 < b - a := sub_pos.2 hab
  let u := (a - x) / (b - a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.2 hx) hd.le
  have h1u : 0 < 1 + u := by linarith
  have hlc := logConcave_rpow_le hρ_nn hρ_lc (x := x) (y := b)
    (a := 1 / (1 + u)) (b := u / (1 + u))
    (div_nonneg zero_le_one h1u.le) (div_nonneg hu h1u.le) (by field_simp)
  rw [show (1 / (1 + u)) • x + (u / (1 + u)) • b = a by
    have : b - x ≠ 0 := by linarith
    simp only [smul_eq_mul, u]; field_simp; ring] at hlc
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg (hρ_nn x) _) (Real.rpow_nonneg (hρ_nn b) _)) hlc h1u.le
  rw [Real.mul_rpow (Real.rpow_nonneg (hρ_nn x) _) (Real.rpow_nonneg (hρ_nn b) _),
    ← Real.rpow_mul (hρ_nn x), ← Real.rpow_mul (hρ_nn b),
    one_div_mul_cancel h1u.ne', div_mul_cancel₀ _ h1u.ne', Real.rpow_one,
    Real.rpow_add ha, Real.rpow_one] at hpow
  have hdiv : ρ x ≤ ρ a * (ρ a / ρ b) ^ u := by
    rw [Real.div_rpow ha.le hb.le, ← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hb u)]
    exact hpow
  refine hdiv.trans_eq ?_
  rw [Real.rpow_def_of_pos (div_pos ha hb)]
  congr 2
  rw [Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']
  dsimp only [u]; ring

private lemma logConcave_apply_le_two_mul_median_right {ρ : ℝ → ℝ} {m t : ℝ}
    (hρ_nn : ∀ s, 0 ≤ ρ s) (hρ_int : Integrable ρ volume)
    (hρ_lc : TauCeti.LogConcave (fun s ↦ ENNReal.ofReal (ρ s)))
    (hm_left : (∫ s in Iic m, ρ s) = 1 / 2) (hm_right : (∫ s in Ici m, ρ s) = 1 / 2)
    (hm_pos : 0 < ρ m) (hmt : m < t) :
    ρ t ≤ 2 * ρ m := by
  by_cases hgt : ρ t ≤ ρ m
  · linarith
  push Not at hgt
  have hρt_pos : 0 < ρ t := hm_pos.trans hgt
  have hd : 0 < t - m := sub_pos.2 hmt
  let c := Real.log (ρ t / ρ m) / (t - m)
  have hc : 0 < c := div_pos (Real.log_pos ((one_lt_div hm_pos).2 hgt)) hd
  have hint_left : 1 / 2 ≤ ρ m / c := calc
    (1 / 2 : ℝ) = ∫ x in Iic m, ρ x := hm_left.symm
    _ ≤ ∫ x in Iic m, ρ m * Real.exp (-c * (m - x)) :=
        setIntegral_mono_on hρ_int.integrableOn ((integrableOn_Iic_exp_neg hc).const_mul _)
          measurableSet_Iic fun x hx ↦ logConcave_secant_le_left hρ_nn hρ_lc hmt hm_pos hρt_pos hx
    _ = ρ m / c := by rw [integral_const_mul, integral_Iic_exp_neg hc, mul_one_div]
  have hexp_cd : Real.exp (c * (t - m)) = ρ t / ρ m := by
    dsimp only [c]; rw [div_mul_cancel₀ _ hd.ne', Real.exp_log (div_pos hρt_pos hm_pos)]
  have hint_right : (ρ t - ρ m) / c ≤ 1 / 2 := calc
    (ρ t - ρ m) / c = ρ m * ((Real.exp (c * (t - m)) - 1) / c) := by rw [hexp_cd]; field_simp
    _ = ∫ x in Icc m t, ρ m * Real.exp (c * (x - m)) := by
        rw [integral_const_mul, integral_Icc_exp_mul_sub hmt.le hc.ne']
    _ ≤ ∫ x in Icc m t, ρ x :=
        setIntegral_mono_on
          ((by fun_prop : Continuous fun x ↦ ρ m * Real.exp (c * (x - m))).integrableOn_Icc)
          hρ_int.integrableOn measurableSet_Icc
          fun x hx ↦ logConcave_secant_ge hρ_nn hρ_lc hmt hm_pos hρt_pos hx
    _ ≤ ∫ x in Ici m, ρ x :=
        setIntegral_mono_set hρ_int.integrableOn (Eventually.of_forall hρ_nn)
          (Eventually.of_forall fun _ hx ↦ hx.1)
    _ = 1 / 2 := hm_right
  have hc_le : c ≤ 2 * ρ m := by have := (le_div_iff₀ hc).1 hint_left; linarith
  have hdiff : ρ t - ρ m ≤ c / 2 := by have := (div_le_iff₀ hc).1 hint_right; linarith
  linarith

/-- For a one-dimensional log-concave probability density `ρ` with median `m`, the density is
bounded everywhere by `2 * ρ m`. -/
theorem logConcave_apply_le_two_mul_median {ρ : ℝ → ℝ} {m : ℝ}
    (hρ_nn : ∀ t, 0 ≤ ρ t) (hρ_int : Integrable ρ volume)
    (hρ_lc : TauCeti.LogConcave (fun t ↦ ENNReal.ofReal (ρ t)))
    (hm_left : (∫ t in Iic m, ρ t) = 1 / 2) (hm_right : (∫ t in Ici m, ρ t) = 1 / 2)
    (hm_pos : 0 < ρ m) (t : ℝ) :
    ρ t ≤ 2 * ρ m := by
  rcases lt_trichotomy m t with hmt | rfl | htm
  · exact logConcave_apply_le_two_mul_median_right hρ_nn hρ_int hρ_lc hm_left hm_right hm_pos hmt
  · linarith
  · simpa using logConcave_apply_le_two_mul_median_right (fun s ↦ hρ_nn (-s)) hρ_int.comp_neg
      (logConcave_comp_neg hρ_lc) (by rw [integral_Iic_comp_neg, hm_right])
      (by rw [integral_Ici_comp_neg, hm_left]) (by simpa using hm_pos) (neg_lt_neg htm)

/-- Lower bound on the first absolute moment around any basepoint `t₀` for a one-dimensional
log-concave probability density with median `m`. -/
theorem one_div_sixteen_mul_median_le_integral_abs_sub {ρ : ℝ → ℝ} {m : ℝ}
    (hρ_nn : ∀ t, 0 ≤ ρ t) (hρ_int : Integrable ρ volume) (hρ_prob : ∫ t, ρ t = 1)
    (hρ_lc : TauCeti.LogConcave (fun t ↦ ENNReal.ofReal (ρ t)))
    (hm_left : (∫ t in Iic m, ρ t) = 1 / 2) (hm_right : (∫ t in Ici m, ρ t) = 1 / 2)
    (hm_pos : 0 < ρ m) (t₀ : ℝ) (hab_int : Integrable (fun t ↦ |t - t₀| * ρ t) volume) :
    1 / (16 * ρ m) ≤ ∫ t, |t - t₀| * ρ t := by
  let δ := 1 / (8 * ρ m)
  have hδ_pos : 0 < δ := by positivity
  let S := Icc (t₀ - δ) (t₀ + δ)
  have hS_le : (∫ t in S, ρ t) ≤ 1 / 2 := calc
    (∫ t in S, ρ t) ≤ ∫ _ in S, 2 * ρ m :=
        setIntegral_mono_on hρ_int.integrableOn (integrableOn_const (by simp [S])) measurableSet_Icc
          fun t _ ↦ logConcave_apply_le_two_mul_median hρ_nn hρ_int hρ_lc hm_left hm_right hm_pos t
    _ = (volume S).toReal * (2 * ρ m) := by rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    _ = 1 / 2 := by
        simp only [S, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ t₀ + δ - (t₀ - δ)),
          δ]
        field_simp; ring
  have hSc_ge : 1 / 2 ≤ ∫ t in Sᶜ, ρ t := by
    linarith [integral_add_compl (s := S) measurableSet_Icc hρ_int]
  calc 1 / (16 * ρ m) = δ * (1 / 2) := by dsimp only [δ]; ring
    _ ≤ δ * ∫ t in Sᶜ, ρ t := by gcongr
    _ = ∫ t in Sᶜ, δ * ρ t := (integral_const_mul δ _).symm
    _ ≤ ∫ t in Sᶜ, |t - t₀| * ρ t :=
        setIntegral_mono_on (hρ_int.integrableOn.const_mul δ) hab_int.integrableOn
          measurableSet_Icc.compl fun t ht ↦ mul_le_mul_of_nonneg_right (by
            simp only [S, mem_compl_iff, mem_Icc, not_and_or, not_le] at ht
            rcases ht with h | h
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith) (hρ_nn t)
    _ ≤ ∫ t, |t - t₀| * ρ t :=
        setIntegral_le_integral hab_int
          (Eventually.of_forall fun t ↦ mul_nonneg (abs_nonneg _) (hρ_nn t))

private lemma two_mul_Ici_le_div_median_of_ge {ρ : ℝ → ℝ} {m r : ℝ}
    (hρ_nn : ∀ t, 0 ≤ ρ t) (hρ_int : Integrable ρ volume)
    (hρ_lc : TauCeti.LogConcave (fun t ↦ ENNReal.ofReal (ρ t)))
    (hm_right : (∫ t in Ici m, ρ t) = 1 / 2) (hm_pos : 0 < ρ m) (hmr : m ≤ r) :
    2 * (∫ t in Ici r, ρ t) ≤ ρ r / ρ m := by
  have hSr_le : (∫ t in Ici r, ρ t) ≤ 1 / 2 := hm_right ▸
    setIntegral_mono_set hρ_int.integrableOn (Eventually.of_forall hρ_nn)
      (Eventually.of_forall fun _ ht ↦ hmr.trans ht)
  rcases hmr.eq_or_lt with rfl | hmr
  · rw [hm_right, div_self hm_pos.ne']; norm_num
  by_cases hρr_ge : ρ m ≤ ρ r
  · linarith [(one_le_div hm_pos).2 hρr_ge]
  push Not at hρr_ge
  rcases (hρ_nn r).eq_or_lt with hρr0 | hρr_pos
  · have hSr0 : (∫ t in Ici r, ρ t) = 0 := by
      rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      by_contra hne
      have hxm : 0 < x - m := by linarith [mem_Ioi.1 hx]
      have hmin := logConcave_min_le hρ_nn hρ_lc (x := m) (y := x)
        (a := (x - r) / (x - m)) (b := (r - m) / (x - m))
        (div_nonneg (by linarith [mem_Ioi.1 hx]) hxm.le) (div_nonneg (by linarith) hxm.le)
        (by field_simp; ring)
      rw [show ((x - r) / (x - m)) • m + ((r - m) / (x - m)) • x = r by
        simp only [smul_eq_mul]; field_simp; ring, ← hρr0] at hmin
      exact not_le_of_gt (lt_min hm_pos (lt_of_le_of_ne (hρ_nn x) (Ne.symm hne))) hmin
    rw [hSr0, ← hρr0]; norm_num
  have hd : 0 < r - m := sub_pos.2 hmr
  let c := Real.log (ρ m / ρ r) / (r - m)
  have hc : 0 < c := div_pos (Real.log_pos ((one_lt_div hρr_pos).2 hρr_ge)) hd
  have hlog_neg : Real.log (ρ r / ρ m) = -Real.log (ρ m / ρ r) := by
    rw [Real.log_div hρr_pos.ne' hm_pos.ne', Real.log_div hm_pos.ne' hρr_pos.ne']; ring
  let Sr := ∫ t in Ici r, ρ t
  have hSr_nn : 0 ≤ Sr := setIntegral_nonneg measurableSet_Ici fun t _ ↦ hρ_nn t
  have hSr_ub : Sr ≤ ρ r / c := calc
    Sr ≤ ∫ x in Ici r, ρ r * Real.exp (-c * (x - r)) :=
        setIntegral_mono_on hρ_int.integrableOn ((integrableOn_Ici_exp_neg hc).const_mul _)
          measurableSet_Ici fun x hx ↦ by
            have h := logConcave_secant_le_left (ρ := fun s ↦ ρ (-s)) (fun s ↦ hρ_nn (-s))
              (logConcave_comp_neg hρ_lc) (neg_lt_neg hmr) (by simpa using hρr_pos)
              (by simpa using hm_pos) (neg_le_neg (mem_Ici.1 hx))
            simpa [c, sub_eq_add_neg, add_comm, neg_add_rev] using h
    _ = ρ r / c := by rw [integral_const_mul, integral_Ici_exp_neg hc, mul_one_div]
  have hmid : (∫ x in Icc m r, ρ x) = 1 / 2 - Sr := by
    have hdisj : Disjoint (Ico m r) (Ici r) := disjoint_left.2 fun _ hx hy ↦ not_le.2 hx.2 hy
    have hsplit : (∫ x in Ici m, ρ x) = (∫ x in Ico m r, ρ x) + Sr := by
      rw [← Ico_union_Ici_eq_Ici hmr.le, setIntegral_union hdisj measurableSet_Ici
        hρ_int.integrableOn hρ_int.integrableOn]
    rw [setIntegral_congr_set Ico_ae_eq_Icc.symm]; linarith
  have hexp_neg : Real.exp (-c * (r - m)) = ρ r / ρ m := by
    rw [show -c * (r - m) = -Real.log (ρ m / ρ r) by dsimp only [c]; field_simp,
      Real.exp_neg, Real.exp_log (div_pos hm_pos hρr_pos), inv_div]
  have hmid_lb : (ρ m - ρ r) / c ≤ 1 / 2 - Sr := calc
    (ρ m - ρ r) / c = ρ m * ((Real.exp (-c * (r - m)) - 1) / (-c)) := by
        rw [hexp_neg]; field_simp; ring
    _ = ∫ x in Icc m r, ρ m * Real.exp (-c * (x - m)) := by
        rw [integral_const_mul, integral_Icc_exp_mul_sub hmr.le (neg_ne_zero.2 hc.ne')]
    _ ≤ ∫ x in Icc m r, ρ x :=
        setIntegral_mono_on
          ((by fun_prop : Continuous fun x ↦ ρ m * Real.exp (-c * (x - m))).integrableOn_Icc)
          hρ_int.integrableOn measurableSet_Icc fun x hx ↦ by
            simpa [c, hlog_neg, neg_div] using
              logConcave_secant_ge hρ_nn hρ_lc hmr hm_pos hρr_pos hx
    _ = 1 / 2 - Sr := hmid
  have h1 : c * Sr ≤ ρ r := by have := (le_div_iff₀ hc).1 hSr_ub; linarith
  have h2 : ρ m - ρ r ≤ c * (1 / 2 - Sr) := by have := (div_le_iff₀ hc).1 hmid_lb; linarith
  have h3 : Sr * (ρ m - ρ r) ≤ (1 / 2 - Sr) * ρ r := le_of_mul_le_mul_left (calc
    c * (Sr * (ρ m - ρ r)) = (c * Sr) * (ρ m - ρ r) := by ring
    _ ≤ (c * Sr) * (c * (1 / 2 - Sr)) := mul_le_mul_of_nonneg_left h2 (mul_nonneg hc.le hSr_nn)
    _ = c * ((1 / 2 - Sr) * (c * Sr)) := by ring
    _ ≤ c * ((1 / 2 - Sr) * ρ r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by linarith)) hc.le) hc
  exact (le_div_iff₀ hm_pos).2 (by linarith)

/-- One-dimensional hazard-rate / Cheeger bound for a log-concave probability density `ρ` with
median `m`: `2 * (∫ t in Iic r, ρ t) * (∫ t in Ici r, ρ t) ≤ ρ r / ρ m` for all `r : ℝ`. -/
theorem two_mul_Iic_mul_Ici_le_div_median {ρ : ℝ → ℝ} {m : ℝ}
    (hρ_nn : ∀ t, 0 ≤ ρ t) (hρ_int : Integrable ρ volume) (hρ_prob : ∫ t, ρ t = 1)
    (hρ_lc : TauCeti.LogConcave (fun t ↦ ENNReal.ofReal (ρ t)))
    (hm_left : (∫ t in Iic m, ρ t) = 1 / 2) (hm_right : (∫ t in Ici m, ρ t) = 1 / 2)
    (hm_pos : 0 < ρ m) (r : ℝ) :
    2 * (∫ t in Iic r, ρ t) * (∫ t in Ici r, ρ t) ≤ ρ r / ρ m := by
  have hF_nn : 0 ≤ ∫ t in Iic r, ρ t := setIntegral_nonneg measurableSet_Iic fun t _ ↦ hρ_nn t
  have hS_nn : 0 ≤ ∫ t in Ici r, ρ t := setIntegral_nonneg measurableSet_Ici fun t _ ↦ hρ_nn t
  have hsum := integral_Iic_add_Ici hρ_int r
  rcases le_or_gt m r with hmr | hrm
  · calc 2 * (∫ t in Iic r, ρ t) * (∫ t in Ici r, ρ t)
        ≤ 2 * 1 * (∫ t in Ici r, ρ t) := by gcongr; linarith
      _ = 2 * (∫ t in Ici r, ρ t) := by ring
      _ ≤ ρ r / ρ m := two_mul_Ici_le_div_median_of_ge hρ_nn hρ_int hρ_lc hm_right hm_pos hmr
  · have hbound := two_mul_Ici_le_div_median_of_ge (ρ := fun s ↦ ρ (-s))
      (fun s ↦ hρ_nn (-s)) hρ_int.comp_neg (logConcave_comp_neg hρ_lc)
      (by rw [integral_Ici_comp_neg, hm_left]) (by simpa using hm_pos) (neg_le_neg hrm.le)
    rw [integral_Ici_comp_neg] at hbound
    simp only [neg_neg] at hbound
    calc 2 * (∫ t in Iic r, ρ t) * (∫ t in Ici r, ρ t)
        ≤ 2 * (∫ t in Iic r, ρ t) * 1 := by gcongr; linarith
      _ = 2 * (∫ t in Iic r, ρ t) := by ring
      _ ≤ ρ r / ρ m := hbound

/-- One-dimensional four-function inequality on `[0, 1]`: for a `C¹` nonnegative function `v`,
a continuous function `φ` with `φ ≤ 1` vanishing wherever `v ≠ 0`, a bounded measurable
nonnegative log-concave density `ρ`, and any basepoint `t₀ : ℝ`,
`(∫_[0,1] v ρ) * (∫_[0,1] φ ρ) ≤ 16 * (∫_[0,1] |v'| ρ) * (∫_[0,1] |t - t₀| ρ)`. -/
theorem logConcave_four_function_Icc
    {v φ ρ : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hv_nn : ∀ t, 0 ≤ v t)
    (hφ_cont : Continuous φ) (hφ_le : ∀ t, φ t ≤ 1)
    (hsupp : ∀ t, φ t ≠ 0 → v t = 0)
    (hρ_meas : Measurable ρ) (hρ_nn : ∀ t, 0 ≤ ρ t) (hρ_bdd : ∃ M, ∀ t, ρ t ≤ M)
    (hρ_lc : TauCeti.LogConcave (fun t ↦ ENNReal.ofReal (ρ t))) (t₀ : ℝ) :
    (∫ t in Icc (0 : ℝ) 1, v t * ρ t) * (∫ s in Icc (0 : ℝ) 1, φ s * ρ s) ≤
      16 * (∫ r in Icc (0 : ℝ) 1, |deriv v r| * ρ r) *
        (∫ t in Icc (0 : ℝ) 1, |t - t₀| * ρ t) := by
  obtain ⟨M, hM⟩ := hρ_bdd
  have hρ_intOn : IntegrableOn ρ (Icc (0 : ℝ) 1) volume :=
    IntegrableOn.of_bound (by simp) hρ_meas.aestronglyMeasurable M
      (Eventually.of_forall fun t ↦ by rw [Real.norm_of_nonneg (hρ_nn t)]; exact hM t)
  set Z := ∫ t in Icc (0 : ℝ) 1, ρ t
  have hZ_nn : 0 ≤ Z := setIntegral_nonneg measurableSet_Icc fun t _ ↦ hρ_nn t
  rcases hZ_nn.eq_or_lt with hZ0 | hZ_pos
  · have hρ0 : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), ρ t = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hρ_nn) hρ_intOn).1 hZ0.symm
    rw [integral_eq_zero_of_ae (hρ0.mono fun t ht ↦ by simp [ht]), zero_mul]
    have h3 : 0 ≤ ∫ r in Icc (0 : ℝ) 1, |deriv v r| * ρ r :=
      setIntegral_nonneg measurableSet_Icc fun r _ ↦ mul_nonneg (abs_nonneg _) (hρ_nn r)
    have h4 : 0 ≤ ∫ t in Icc (0 : ℝ) 1, |t - t₀| * ρ t :=
      setIntegral_nonneg measurableSet_Icc fun t _ ↦ mul_nonneg (abs_nonneg _) (hρ_nn t)
    positivity
  let ρ₁ : ℝ → ℝ := fun t ↦ Z⁻¹ * (Icc (0 : ℝ) 1).indicator ρ t
  have hρ₁_meas : Measurable ρ₁ := (hρ_meas.indicator measurableSet_Icc).const_mul Z⁻¹
  have hρ₁_nn : ∀ t, 0 ≤ ρ₁ t := fun t ↦
    mul_nonneg (inv_nonneg.2 hZ_pos.le) (indicator_nonneg (fun s _ ↦ hρ_nn s) t)
  have hρ₁_int : Integrable ρ₁ volume :=
    ((integrable_indicator_iff measurableSet_Icc).2 hρ_intOn).const_mul Z⁻¹
  have hρ₁_prob : ∫ t, ρ₁ t = 1 := by
    simp only [ρ₁, integral_const_mul, integral_indicator measurableSet_Icc]
    exact inv_mul_cancel₀ hZ_pos.ne'
  have hρ₁_lc : TauCeti.LogConcave (fun t ↦ ENNReal.ofReal (ρ₁ t)) :=
    logConcave_mul_const
      (logConcave_indicator_convex hρ_lc (convex_Icc 0 1)) (inv_nonneg.2 hZ_pos.le)
  obtain ⟨m, hm_left, hm_right, hm_pos⟩ :=
    exists_median_of_logConcave hρ₁_nn hρ₁_int hρ₁_prob hρ₁_lc
  have hdv_cont : Continuous (deriv v) := hv.continuous_deriv le_rfl
  have hint_prod (g : ℝ → ℝ) (hg : Continuous g) :
      IntegrableOn (fun t ↦ g t * ρ₁ t) (Icc (0 : ℝ) 1) volume := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
    refine (hρ₁_int.integrableOn.const_mul C).mono'
      (hg.aestronglyMeasurable.mul hρ₁_meas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul, Real.norm_of_nonneg (hρ₁_nn t)]
    exact mul_le_mul_of_nonneg_right (hC t ht) (hρ₁_nn t)
  -- Replace `φ` by `φp = max φ 0 ≥ 0` so Tonelli applies directly in `ℝ≥0∞`
  let φp : ℝ → ℝ := fun s ↦ max (φ s) 0
  have hφp_cont : Continuous φp := hφ_cont.max continuous_const
  have hφp_nn : ∀ s, 0 ≤ φp s := fun s ↦ le_max_right _ _
  have hftc_enn (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
      ENNReal.ofReal |v b - v a| ≤
        ∫⁻ r in Icc (0 : ℝ) 1, (Icc a b).indicator (fun r ↦ ENNReal.ofReal |deriv v r|) r := by
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hv.differentiable one_ne_zero x).hasDerivAt) (hdv_cont.intervalIntegrable a b)
    have habs : |v b - v a| ≤ ∫ r in a..b, |deriv v r| :=
      heq ▸ intervalIntegral.abs_integral_le_integral_abs hab
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc] at habs
    have hle := ENNReal.ofReal_le_ofReal habs
    rw [ofReal_integral_eq_lintegral_ofReal hdv_cont.abs.integrableOn_Icc
      (Eventually.of_forall fun _ ↦ abs_nonneg _)] at hle
    exact hle.trans_eq (by
      rw [setLIntegral_indicator measurableSet_Icc, inter_eq_left.2 (Icc_subset_Icc ha.1 hb.2)])
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hIic_enn (r : ℝ) :
      (∫⁻ x, (Iic r).indicator (fun x ↦ ENNReal.ofReal (ρ₁ x)) x ∂μ) =
        ENNReal.ofReal (∫ x in Iic r, ρ₁ x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hρ₁_int.integrableOn (Eventually.of_forall hρ₁_nn),
      setLIntegral_indicator measurableSet_Iic,
      ← lintegral_indicator (measurableSet_Iic.inter measurableSet_Icc),
      ← lintegral_indicator measurableSet_Iic]
    congr 1 with x
    by_cases hx1 : x ∈ Icc (0 : ℝ) 1 <;> by_cases hx2 : x ≤ r <;> simp [hx1, hx2, ρ₁]
  have hIci_enn (r : ℝ) :
      (∫⁻ x, (Ici r).indicator (fun x ↦ ENNReal.ofReal (ρ₁ x)) x ∂μ) =
        ENNReal.ofReal (∫ x in Ici r, ρ₁ x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hρ₁_int.integrableOn (Eventually.of_forall hρ₁_nn),
      setLIntegral_indicator measurableSet_Ici,
      ← lintegral_indicator (measurableSet_Ici.inter measurableSet_Icc),
      ← lintegral_indicator measurableSet_Ici]
    congr 1 with x
    by_cases hx1 : x ∈ Icc (0 : ℝ) 1 <;> by_cases hx2 : r ≤ x <;> simp [hx1, hx2, ρ₁]
  let F (b : Bool) (t s r : ℝ) : ℝ≥0∞ :=
    (if b then Icc s t else Icc t s).indicator (fun r ↦ ENNReal.ofReal |deriv v r|) r *
      (ENNReal.ofReal (ρ₁ t) * ENNReal.ofReal (ρ₁ s))
  have hF_meas (b : Bool) : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ F b p.1.1 p.1.2 p.2) := by
    have hS : MeasurableSet
        (if b then {q : (ℝ × ℝ) × ℝ | q.1.2 ≤ q.2 ∧ q.2 ≤ q.1.1}
         else {q : (ℝ × ℝ) × ℝ | q.1.1 ≤ q.2 ∧ q.2 ≤ q.1.2}) := by
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact (measurableSet_le measurable_fst.fst measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst.snd)
      · exact (measurableSet_le measurable_fst.snd measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst.fst)
    have heq : (fun p : (ℝ × ℝ) × ℝ ↦ F b p.1.1 p.1.2 p.2) = fun q : (ℝ × ℝ) × ℝ ↦
        (if b then {q : (ℝ × ℝ) × ℝ | q.1.2 ≤ q.2 ∧ q.2 ≤ q.1.1}
         else {q : (ℝ × ℝ) × ℝ | q.1.1 ≤ q.2 ∧ q.2 ≤ q.1.2}).indicator
          (fun q ↦ ENNReal.ofReal |deriv v q.2|) q *
        (ENNReal.ofReal (ρ₁ q.1.1) * ENNReal.ofReal (ρ₁ q.1.2)) := by
      funext ⟨⟨t, s⟩, r⟩
      cases b <;> simp [F, Set.indicator_apply]
    rw [heq]
    exact ((hdv_cont.abs.measurable.ennreal_ofReal.comp measurable_snd).indicator hS).mul
      ((hρ₁_meas.ennreal_ofReal.comp measurable_fst.fst).mul
        (hρ₁_meas.ennreal_ofReal.comp measurable_fst.snd))
  have htonelli (b : Bool) :
      (∫⁻ t, ∫⁻ s, (∫⁻ r,
        (if b then Icc s t else Icc t s).indicator (fun r ↦ ENNReal.ofReal |deriv v r|) r ∂μ) *
        (ENNReal.ofReal (ρ₁ t) * ENNReal.ofReal (ρ₁ s)) ∂μ ∂μ) =
      ∫⁻ r, ENNReal.ofReal |deriv v r| *
        (ENNReal.ofReal (∫ t in Iic r, ρ₁ t) * ENNReal.ofReal (∫ t in Ici r, ρ₁ t)) ∂μ := by
    have h1 : (∫⁻ t, ∫⁻ s, (∫⁻ r, F b t s r ∂μ) ∂μ ∂μ) =
        ∫⁻ q, (∫⁻ r, F b q.1 q.2 r ∂μ) ∂(μ.prod μ) := by
      rw [lintegral_prod _ ((hF_meas b).lintegral_prod_right').aemeasurable]
    have h2 : (∫⁻ q, (∫⁻ r, F b q.1 q.2 r ∂μ) ∂(μ.prod μ)) =
        ∫⁻ r, (∫⁻ q, F b q.1 q.2 r ∂(μ.prod μ)) ∂μ :=
      lintegral_lintegral_swap (hF_meas b).aemeasurable
    have h3 : (∫⁻ t, ∫⁻ s, (∫⁻ r,
        (if b then Icc s t else Icc t s).indicator (fun r ↦ ENNReal.ofReal |deriv v r|) r ∂μ) *
        (ENNReal.ofReal (ρ₁ t) * ENNReal.ofReal (ρ₁ s)) ∂μ ∂μ) =
        ∫⁻ t, ∫⁻ s, (∫⁻ r, F b t s r ∂μ) ∂μ ∂μ := by
      refine lintegral_congr fun t ↦ lintegral_congr fun s ↦ ?_
      rw [← lintegral_mul_const]
      cases b <;> exact hdv_cont.abs.measurable.ennreal_ofReal.indicator measurableSet_Icc
    rw [h3, h1, h2]
    refine lintegral_congr fun r ↦ ?_
    rw [lintegral_prod (fun q : ℝ × ℝ ↦ F b q.1 q.2 r)
      ((hF_meas b).comp (measurable_id.prodMk measurable_const)).aemeasurable]
    cases b
    · have hinner (t : ℝ) : (∫⁻ s, F false t s r ∂μ) =
          (ENNReal.ofReal |deriv v r| * (Iic r).indicator (fun x ↦ ENNReal.ofReal (ρ₁ x)) t) *
            ∫⁻ s, (Ici r).indicator (fun x ↦ ENNReal.ofReal (ρ₁ x)) s ∂μ := by
        rw [← lintegral_const_mul _ (hρ₁_meas.ennreal_ofReal.indicator measurableSet_Ici)]
        refine lintegral_congr fun s ↦ ?_
        by_cases ht : t ≤ r <;> by_cases hs : r ≤ s <;>
          simp [F, mem_Iic, mem_Ici, ht, hs, mul_assoc]
      have hm1 : Measurable fun t ↦
          ENNReal.ofReal |deriv v r| * (Iic r).indicator (fun x ↦ ENNReal.ofReal (ρ₁ x)) t :=
        measurable_const.mul (hρ₁_meas.ennreal_ofReal.indicator measurableSet_Iic)
      simp_rw [hinner, lintegral_mul_const _ hm1,
        lintegral_const_mul _ (hρ₁_meas.ennreal_ofReal.indicator measurableSet_Iic),
        hIic_enn, hIci_enn, mul_assoc]
    · have hinner (t : ℝ) : (∫⁻ s, F true t s r ∂μ) =
          (ENNReal.ofReal |deriv v r| * (Ici r).indicator (fun x ↦ ENNReal.ofReal (ρ₁ x)) t) *
            ∫⁻ s, (Iic r).indicator (fun x ↦ ENNReal.ofReal (ρ₁ x)) s ∂μ := by
        rw [← lintegral_const_mul _ (hρ₁_meas.ennreal_ofReal.indicator measurableSet_Iic)]
        refine lintegral_congr fun s ↦ ?_
        by_cases ht : r ≤ t <;> by_cases hs : s ≤ r <;>
          simp [F, mem_Iic, mem_Ici, ht, hs, mul_assoc]
      have hm1 : Measurable fun t ↦
          ENNReal.ofReal |deriv v r| * (Ici r).indicator (fun x ↦ ENNReal.ofReal (ρ₁ x)) t :=
        measurable_const.mul (hρ₁_meas.ennreal_ofReal.indicator measurableSet_Ici)
      simp_rw [hinner, lintegral_mul_const _ hm1,
        lintegral_const_mul _ (hρ₁_meas.ennreal_ofReal.indicator measurableSet_Ici),
        hIic_enn, hIci_enn, mul_assoc, mul_comm (ENNReal.ofReal (∫ t in Ici r, ρ₁ t))]
  have hnorm_ineq :
      (∫ t in Icc (0 : ℝ) 1, v t * ρ₁ t) * (∫ s in Icc (0 : ℝ) 1, φ s * ρ₁ s) ≤
        16 * (∫ r in Icc (0 : ℝ) 1, |deriv v r| * ρ₁ r) *
          (∫ t in Icc (0 : ℝ) 1, |t - t₀| * ρ₁ t) := by
    have hstep_enn :
        (∫⁻ t, ENNReal.ofReal (v t * ρ₁ t) ∂μ) * (∫⁻ s, ENNReal.ofReal (φp s * ρ₁ s) ∂μ) ≤
          ENNReal.ofReal (1 / ρ₁ m) * ∫⁻ r, ENNReal.ofReal (|deriv v r| * ρ₁ r) ∂μ := by
      have hL : (∫⁻ t, ENNReal.ofReal (v t * ρ₁ t) ∂μ) *
          (∫⁻ s, ENNReal.ofReal (φp s * ρ₁ s) ∂μ) =
          ∫⁻ t, ∫⁻ s, ENNReal.ofReal (v t * φp s) *
            (ENNReal.ofReal (ρ₁ t) * ENNReal.ofReal (ρ₁ s)) ∂μ ∂μ := by
        have hmv : Measurable fun t ↦ ENNReal.ofReal (v t * ρ₁ t) :=
          (hv.continuous.measurable.mul hρ₁_meas).ennreal_ofReal
        have hmφ : Measurable fun s ↦ ENNReal.ofReal (φp s * ρ₁ s) :=
          (hφp_cont.measurable.mul hρ₁_meas).ennreal_ofReal
        rw [← lintegral_mul_const _ hmv]
        refine lintegral_congr fun t ↦ ?_
        rw [← lintegral_const_mul _ hmφ]
        refine lintegral_congr fun s ↦ ?_
        rw [ENNReal.ofReal_mul (hv_nn t), ENNReal.ofReal_mul (hφp_nn s),
          ENNReal.ofReal_mul (hv_nn t)]
        ring
      have hpt : ∀ᵐ t ∂μ, ∀ᵐ s ∂μ,
          ENNReal.ofReal (v t * φp s) * (ENNReal.ofReal (ρ₁ t) * ENNReal.ofReal (ρ₁ s)) ≤
          ((∫⁻ r, (Icc s t).indicator (fun r ↦ ENNReal.ofReal |deriv v r|) r ∂μ) *
            (ENNReal.ofReal (ρ₁ t) * ENNReal.ofReal (ρ₁ s))) +
          ((∫⁻ r, (Icc t s).indicator (fun r ↦ ENNReal.ofReal |deriv v r|) r ∂μ) *
            (ENNReal.ofReal (ρ₁ t) * ENNReal.ofReal (ρ₁ s))) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ bot_le
        have hvf : v t * φp s ≤ |v t - v s| := by
          by_cases hφ0 : φp s = 0
          · simp [hφ0]
          · have hφne : φ s ≠ 0 := fun h ↦ hφ0 (by simp [φp, h])
            have hle1 : φp s ≤ 1 := max_le (hφ_le s) zero_le_one
            rw [hsupp s hφne, sub_zero, abs_of_nonneg (hv_nn t)]
            exact mul_le_of_le_one_right (hv_nn t) hle1
        refine (ENNReal.ofReal_le_ofReal hvf).trans ?_
        rcases le_total s t with hst | hts
        · exact (hftc_enn s t hs ht hst).trans le_self_add
        · rw [abs_sub_comm]; exact (hftc_enn t s ht hs hts).trans le_add_self
      calc (∫⁻ t, ENNReal.ofReal (v t * ρ₁ t) ∂μ) * (∫⁻ s, ENNReal.ofReal (φp s * ρ₁ s) ∂μ)
          = ∫⁻ t, ∫⁻ s, ENNReal.ofReal (v t * φp s) *
              (ENNReal.ofReal (ρ₁ t) * ENNReal.ofReal (ρ₁ s)) ∂μ ∂μ := hL
        _ ≤ ∫⁻ t, ((∫⁻ s, (∫⁻ r, (Icc s t).indicator (fun r ↦ ENNReal.ofReal |deriv v r|) r ∂μ) *
              (ENNReal.ofReal (ρ₁ t) * ENNReal.ofReal (ρ₁ s)) ∂μ) +
            (∫⁻ s, (∫⁻ r, (Icc t s).indicator (fun r ↦ ENNReal.ofReal |deriv v r|) r ∂μ) *
              (ENNReal.ofReal (ρ₁ t) * ENNReal.ofReal (ρ₁ s)) ∂μ)) ∂μ := by
            refine lintegral_mono_ae (hpt.mono fun t ht ↦ ?_)
            have hmeas_s : Measurable (fun s ↦ ∫⁻ r,
                (Icc s t).indicator (fun r ↦ ENNReal.ofReal |deriv v r|) r ∂μ) := by
              have hS : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ t} :=
                (measurableSet_le measurable_fst measurable_snd).inter
                  (measurableSet_le measurable_snd measurable_const)
              have hsm : Measurable (fun p : ℝ × ℝ ↦
                  (Icc p.1 t).indicator (fun r ↦ ENNReal.ofReal |deriv v r|) p.2) := by
                rw [show (fun p : ℝ × ℝ ↦
                    (Icc p.1 t).indicator (fun r ↦ ENNReal.ofReal |deriv v r|) p.2) =
                  {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ t}.indicator
                    (fun p : ℝ × ℝ ↦ ENNReal.ofReal |deriv v p.2|) by
                  funext ⟨_, _⟩; simp [Set.indicator_apply]]
                exact (hdv_cont.abs.measurable.ennreal_ofReal.comp measurable_snd).indicator hS
              exact hsm.lintegral_prod_right'
            exact (lintegral_mono_ae ht).trans (le_of_eq (lintegral_add_left
              (hmeas_s.mul (measurable_const.mul hρ₁_meas.ennreal_ofReal)) _))
        _ = (∫⁻ r, ENNReal.ofReal |deriv v r| *
              (ENNReal.ofReal (∫ t in Iic r, ρ₁ t) * ENNReal.ofReal (∫ t in Ici r, ρ₁ t)) ∂μ) +
            (∫⁻ r, ENNReal.ofReal |deriv v r| *
              (ENNReal.ofReal (∫ t in Iic r, ρ₁ t) * ENNReal.ofReal (∫ t in Ici r, ρ₁ t)) ∂μ) := by
            have hA_meas : Measurable (fun t ↦ ∫⁻ s,
                (∫⁻ r, (Icc s t).indicator (fun r ↦ ENNReal.ofReal |deriv v r|) r ∂μ) *
                  (ENNReal.ofReal (ρ₁ t) * ENNReal.ofReal (ρ₁ s)) ∂μ) := by
              rw [show (fun t ↦ ∫⁻ s,
                  (∫⁻ r, (Icc s t).indicator (fun r ↦ ENNReal.ofReal |deriv v r|) r ∂μ) *
                    (ENNReal.ofReal (ρ₁ t) * ENNReal.ofReal (ρ₁ s)) ∂μ) =
                fun t ↦ ∫⁻ s, (∫⁻ r, F true t s r ∂μ) ∂μ by
                funext t; refine lintegral_congr fun s ↦ ?_
                exact (lintegral_mul_const _
                  (hdv_cont.abs.measurable.ennreal_ofReal.indicator measurableSet_Icc)).symm]
              exact (hF_meas true).lintegral_prod_right'.lintegral_prod_right'
            have ht_true := htonelli true
            simp only [↓reduceIte] at ht_true
            have ht_false := htonelli false
            simp only [Bool.false_eq_true, ↓reduceIte] at ht_false
            rw [lintegral_add_left hA_meas, ht_true, ht_false]
        _ = ∫⁻ r, ENNReal.ofReal (|deriv v r| *
              (2 * (∫ t in Iic r, ρ₁ t) * (∫ t in Ici r, ρ₁ t))) ∂μ := by
            rw [← lintegral_add_left]
            · refine lintegral_congr fun r ↦ ?_
              have h1 : 0 ≤ ∫ t in Iic r, ρ₁ t :=
                setIntegral_nonneg measurableSet_Iic fun t _ ↦ hρ₁_nn t
              have h2 : 0 ≤ ∫ t in Ici r, ρ₁ t :=
                setIntegral_nonneg measurableSet_Ici fun t _ ↦ hρ₁_nn t
              rw [← two_mul, ENNReal.ofReal_mul (abs_nonneg _),
                ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
                ENNReal.ofReal_ofNat]; ring
            · have hIci_meas : Measurable (fun r ↦ ENNReal.ofReal (∫ t in Ici r, ρ₁ t)) := by
                rw [show (fun r ↦ ENNReal.ofReal (∫ t in Ici r, ρ₁ t)) =
                    fun r ↦ ENNReal.ofReal (1 - ∫ t in Iic r, ρ₁ t) by
                  funext r; congr 1; linarith [integral_Iic_add_Ici hρ₁_int r, hρ₁_prob]]
                exact (continuous_const.sub
                  (continuous_integral_Iic hρ₁_int)).measurable.ennreal_ofReal
              exact hdv_cont.abs.measurable.ennreal_ofReal.mul
                ((continuous_integral_Iic hρ₁_int).measurable.ennreal_ofReal.mul hIci_meas)
        _ ≤ ∫⁻ r, ENNReal.ofReal (1 / ρ₁ m) * ENNReal.ofReal (|deriv v r| * ρ₁ r) ∂μ := by
            refine lintegral_mono fun r ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hc := two_mul_Iic_mul_Ici_le_div_median hρ₁_nn hρ₁_int hρ₁_prob hρ₁_lc
              hm_left hm_right hm_pos r
            calc |deriv v r| * (2 * (∫ t in Iic r, ρ₁ t) * (∫ t in Ici r, ρ₁ t))
                ≤ |deriv v r| * (ρ₁ r / ρ₁ m) := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
              _ = (1 / ρ₁ m) * (|deriv v r| * ρ₁ r) := by ring
        _ = ENNReal.ofReal (1 / ρ₁ m) * ∫⁻ r, ENNReal.ofReal (|deriv v r| * ρ₁ r) ∂μ :=
            lintegral_const_mul _ (hdv_cont.abs.measurable.mul hρ₁_meas).ennreal_ofReal
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_prod v hv.continuous)
          (Eventually.of_forall fun t ↦ mul_nonneg (hv_nn t) (hρ₁_nn t)),
      ← ofReal_integral_eq_lintegral_ofReal (hint_prod φp hφp_cont)
          (Eventually.of_forall fun s ↦ mul_nonneg (hφp_nn s) (hρ₁_nn s)),
      ← ofReal_integral_eq_lintegral_ofReal (hint_prod (fun r ↦ |deriv v r|) hdv_cont.abs)
          (Eventually.of_forall fun r ↦ mul_nonneg (abs_nonneg _) (hρ₁_nn r)),
      ← ENNReal.ofReal_mul (setIntegral_nonneg measurableSet_Icc fun t _ ↦
          mul_nonneg (hv_nn t) (hρ₁_nn t)),
      ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Icc fun r _ ↦
          mul_nonneg (abs_nonneg _) (hρ₁_nn r)))] at hstep_enn
    have hφ_le_φp : (∫ s in Icc (0 : ℝ) 1, φ s * ρ₁ s) ≤ ∫ s in Icc (0 : ℝ) 1, φp s * ρ₁ s :=
      setIntegral_mono_on (hint_prod φ hφ_cont) (hint_prod φp hφp_cont) measurableSet_Icc
        fun s _ ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) (hρ₁_nn s)
    have hv_int_nn : 0 ≤ ∫ t in Icc (0 : ℝ) 1, v t * ρ₁ t :=
      setIntegral_nonneg measurableSet_Icc fun t _ ↦ mul_nonneg (hv_nn t) (hρ₁_nn t)
    have hab_int : Integrable (fun t ↦ |t - t₀| * ρ₁ t) volume := by
      have h1 := hint_prod (fun t ↦ |t - t₀|) (by fun_prop)
      rw [← integrable_indicator_iff measurableSet_Icc] at h1
      exact h1.congr (Eventually.of_forall fun t ↦ by
        by_cases ht : t ∈ Icc (0 : ℝ) 1 <;> simp [ht, ρ₁])
    have hmom := one_div_sixteen_mul_median_le_integral_abs_sub hρ₁_nn hρ₁_int hρ₁_prob hρ₁_lc
      hm_left hm_right hm_pos t₀ hab_int
    rw [show (∫ t, |t - t₀| * ρ₁ t) = ∫ t in Icc (0 : ℝ) 1, |t - t₀| * ρ₁ t by
      rw [← integral_indicator measurableSet_Icc]
      congr 1 with t; by_cases ht : t ∈ Icc (0 : ℝ) 1 <;> simp [ht, ρ₁]] at hmom
    have hinv_le : 1 / ρ₁ m ≤ 16 * ∫ t in Icc (0 : ℝ) 1, |t - t₀| * ρ₁ t := by
      have : 1 / (16 * ρ₁ m) = (1 / 16) * (1 / ρ₁ m) := by ring
      linarith
    calc (∫ t in Icc (0 : ℝ) 1, v t * ρ₁ t) * (∫ s in Icc (0 : ℝ) 1, φ s * ρ₁ s)
        ≤ (∫ t in Icc (0 : ℝ) 1, v t * ρ₁ t) * (∫ s in Icc (0 : ℝ) 1, φp s * ρ₁ s) :=
          mul_le_mul_of_nonneg_left hφ_le_φp hv_int_nn
      _ ≤ (1 / ρ₁ m) * ∫ r in Icc (0 : ℝ) 1, |deriv v r| * ρ₁ r := hstep_enn
      _ ≤ (16 * ∫ t in Icc (0 : ℝ) 1, |t - t₀| * ρ₁ t) *
            ∫ r in Icc (0 : ℝ) 1, |deriv v r| * ρ₁ r :=
          mul_le_mul_of_nonneg_right hinv_le
            (setIntegral_nonneg measurableSet_Icc fun r _ ↦ mul_nonneg (abs_nonneg _) (hρ₁_nn r))
      _ = 16 * (∫ r in Icc (0 : ℝ) 1, |deriv v r| * ρ₁ r) *
            (∫ t in Icc (0 : ℝ) 1, |t - t₀| * ρ₁ t) := by ring
  have hscale (g : ℝ → ℝ) :
      (∫ t in Icc (0 : ℝ) 1, g t * ρ₁ t) = Z⁻¹ * ∫ t in Icc (0 : ℝ) 1, g t * ρ t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by simp [ρ₁, ht]; ring
  rw [hscale, hscale, hscale, hscale] at hnorm_ineq
  have hmul := mul_le_mul_of_nonneg_left hnorm_ineq (sq_nonneg Z)
  have hL : Z ^ 2 * ((Z⁻¹ * ∫ t in Icc (0 : ℝ) 1, v t * ρ t) *
      (Z⁻¹ * ∫ s in Icc (0 : ℝ) 1, φ s * ρ s)) =
      (∫ t in Icc (0 : ℝ) 1, v t * ρ t) * (∫ s in Icc (0 : ℝ) 1, φ s * ρ s) := by field_simp
  have hR : Z ^ 2 * (16 * (Z⁻¹ * ∫ r in Icc (0 : ℝ) 1, |deriv v r| * ρ r) *
      (Z⁻¹ * ∫ t in Icc (0 : ℝ) 1, |t - t₀| * ρ t)) =
      16 * (∫ r in Icc (0 : ℝ) 1, |deriv v r| * ρ r) *
        (∫ t in Icc (0 : ℝ) 1, |t - t₀| * ρ t) := by field_simp
  linarith

/-! ### Section 2: Exponential decay and moments in `d` dimensions -/

private lemma convex_closedBall_subset_of_pos_volume {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_conv : Convex ℝ S) (hS_pos : 0 < volume S) :
    ∃ x₀ r, 0 < r ∧ Metric.closedBall x₀ r ⊆ S := by
  have hspan : affineSpan ℝ S = ⊤ := by
    by_contra hne
    have h0 : volume S = 0 :=
      measure_mono_null (subset_affineSpan ℝ S) (Measure.addHaar_affineSubspace volume _ hne)
    exact hS_pos.ne' h0
  obtain ⟨x₀, hx₀⟩ := hS_conv.interior_nonempty_iff_affineSpan_eq_top.2 hspan
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
  exact ⟨x₀, ε / 2, half_pos hε,
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans (hball.trans interior_subset)⟩

private lemma convex_bounded_of_closedBall_subset {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_conv : Convex ℝ S)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x₀ r ⊆ S) (hS_fin : volume S ≠ ∞) :
    ∃ R > 0, ∀ y ∈ S, ‖y - x₀‖ ≤ R := by
  let V := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2))
  have hV_pos : 0 < V :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 (half_pos hr))
  have hV_fin : V ≠ ∞ := measure_ball_lt_top.ne
  have hV_rpos : 0 < V.toReal := ENNReal.toReal_pos hV_pos.ne' hV_fin
  let N : ℕ := ⌊(volume S).toReal / V.toReal⌋₊ + 1
  have hN_gt : (volume S).toReal < (N : ℝ) * V.toReal := by
    have h1 : (volume S).toReal / V.toReal < (N : ℝ) := by
      dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
    exact (div_lt_iff₀ hV_rpos).1 h1
  refine ⟨2 * (N : ℝ) * r + 1, by positivity, fun y hy ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hy_pos : 0 < ‖y - x₀‖ := by
    have : (0 : ℝ) < 2 * (N : ℝ) * r + 1 := by positivity
    linarith
  let t : Fin N → ℝ := fun k ↦ (k : ℝ) * r / ‖y - x₀‖
  let c : Fin N → EuclideanSpace ℝ (Fin d) := fun k ↦ x₀ + t k • (y - x₀)
  have ht_mem (k : Fin N) : 0 ≤ t k ∧ t k ≤ 1 / 2 := by
    refine ⟨by positivity, (div_le_iff₀ hy_pos).2 ?_⟩
    have hk : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 k.isLt.le
    nlinarith
  have hsub (k : Fin N) : Metric.ball (c k) (r / 2) ⊆ S := by
    intro z hz
    have h1t : 1 / 2 ≤ 1 - t k := by linarith [(ht_mem k).2]
    have h1t_pos : 0 < 1 - t k := by linarith
    let w := x₀ + (1 - t k)⁻¹ • (z - c k)
    have hw : w ∈ Metric.closedBall x₀ r := by
      rw [Metric.mem_closedBall, dist_eq_norm, show w - x₀ = (1 - t k)⁻¹ • (z - c k) by simp [w],
        norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1t_pos.le)]
      have hzc : ‖z - c k‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hinv : (1 - t k)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ h1t_pos zero_lt_two]; linarith
      calc (1 - t k)⁻¹ * ‖z - c k‖ ≤ 2 * (r / 2) :=
            mul_le_mul hinv hzc.le (norm_nonneg _) zero_le_two
        _ = r := by ring
    have hcomb : (1 - t k) • w + t k • y = z := by
      dsimp only [w, c]
      rw [smul_add, smul_smul, mul_inv_cancel₀ h1t_pos.ne', one_smul]
      module
    rw [← hcomb]
    exact hS_conv (hball hw) hy h1t_pos.le (ht_mem k).1 (by ring)
  have hdisj : Pairwise fun j k : Fin N ↦
      Disjoint (Metric.ball (c j) (r / 2)) (Metric.ball (c k) (r / 2)) := by
    intro j k hjk
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm]
    have hdiff : c j - c k = (((j : ℝ) - (k : ℝ)) * r / ‖y - x₀‖) • (y - x₀) := by
      dsimp only [c, t]; rw [add_sub_add_left_eq_sub, ← sub_smul, ← sub_div, ← sub_mul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hy_pos, abs_mul, abs_of_pos hr,
      div_mul_cancel₀ _ hy_pos.ne']
    have hge1 : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
      have hne : (j : ℤ) ≠ (k : ℤ) := by exact_mod_cast Fin.val_ne_of_ne hjk
      have h1 : (1 : ℤ) ≤ |(j : ℤ) - (k : ℤ)| := Int.one_le_abs (sub_ne_zero.2 hne)
      exact_mod_cast h1
    nlinarith
  have hvol_le : (N : ℝ≥0∞) * V ≤ volume S := calc
    (N : ℝ≥0∞) * V = ∑ _ : Fin N, V := by simp
    _ = ∑ k : Fin N, volume (Metric.ball (c k) (r / 2)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          simpa [V] using (Measure.addHaar_ball_center volume (c k) (r / 2)).symm
    _ = ∑' k : Fin N, volume (Metric.ball (c k) (r / 2)) := (tsum_fintype _).symm
    _ = volume (⋃ k : Fin N, Metric.ball (c k) (r / 2)) :=
        (measure_iUnion hdisj fun _ ↦ measurableSet_ball).symm
    _ ≤ volume S := measure_mono (iUnion_subset hsub)
  have hreal := ENNReal.toReal_mono hS_fin hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  linarith

/-- Every integrable log-concave probability density on `EuclideanSpace ℝ (Fin d)` decays
exponentially in the Euclidean norm: `∃ C > 0, ∃ a > 0, ∀ x, w x ≤ C * Real.exp (-a * ‖x‖)`. -/
theorem exists_exp_decay_of_logConcave {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume)
    (hw_prob : ∫ x, w x = 1) (hw_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (w x))) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ x, w x ≤ C * Real.exp (-a * ‖x‖) := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨w 0 + 1, 1, by linarith [hw_nn 0], zero_lt_one, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0]; simp
  have hpos_meas : 0 < volume {x | 0 < w x} := by
    by_contra h0
    have hnull : volume {x | 0 < w x} = 0 := le_antisymm (not_lt.1 h0) bot_le
    have hae : ∀ᵐ x, w x = 0 := by
      filter_upwards [compl_mem_ae_iff.2 hnull] with x hx
      exact le_antisymm (not_lt.1 hx) (hw_nn x)
    rw [integral_eq_zero_of_ae hae] at hw_prob
    norm_num at hw_prob
  have hunion : {x | 0 < w x} = ⋃ n : ℕ, {x | (1 / ((n : ℝ) + 1)) ≤ w x} := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h ↦ (exists_nat_one_div_lt h).imp fun _ hn ↦ hn.le,
      fun ⟨_, hn⟩ ↦ lt_of_lt_of_le (by positivity) hn⟩
  have hex_n : ∃ n : ℕ, 0 < volume {x | (1 / ((n : ℝ) + 1)) ≤ w x} := by
    by_contra hno; push Not at hno
    have h0 : volume {x | 0 < w x} = 0 := by
      rw [hunion]
      exact measure_iUnion_null fun n ↦ le_antisymm (hno n) bot_le
    exact hpos_meas.ne' h0
  obtain ⟨n₀, hn₀⟩ := hex_n
  let c : ℝ := 1 / ((n₀ : ℝ) + 1)
  have hc_pos : 0 < c := by positivity
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | c ≤ w x}
  have hS_conv : Convex ℝ S := by
    have h := hw_lc.convex_ge (ENNReal.ofReal c)
    have heq : S = {x | ENNReal.ofReal c ≤ ENNReal.ofReal (w x)} := by
      ext x; simp [S, ENNReal.ofReal_le_ofReal_iff (hw_nn x)]
    rwa [heq]
  obtain ⟨x₀, r, hr_pos, hball⟩ := convex_closedBall_subset_of_pos_volume hS_conv hn₀
  -- Global upper bound `w y ≤ M` via midpoint ball integration
  let V := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / 2))).toReal
  have hV_pos : 0 < V := ENNReal.toReal_pos
    ((Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 (half_pos hr_pos))).trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne
  have hM_bound (y : EuclideanSpace ℝ (Fin d)) : w y ≤ (c * V ^ 2)⁻¹ := by
    let mid := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x₀
    let B := Metric.closedBall mid (r / 2)
    have hpt : ∀ u ∈ B, (w y) ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) ≤ w u := by
      intro u hu
      let z := (2 : ℝ) • u - y
      have hz : z ∈ Metric.closedBall x₀ r := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
        have hdiff : z - x₀ = (2 : ℝ) • (u - mid) := by dsimp only [z, mid]; module
        rw [hdiff, norm_smul, Real.norm_of_nonneg zero_le_two]
        linarith
      have hcomb : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = u := by dsimp only [z]; module
      calc (w y) ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ)
          ≤ (w y) ^ (1 / 2 : ℝ) * (w z) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc_pos.le (hball hz) (by norm_num))
              (Real.rpow_nonneg (hw_nn y) _)
        _ ≤ w u := hcomb ▸ logConcave_rpow_le hw_nn hw_lc (by norm_num) (by norm_num) (by norm_num)
    have hint : (w y) ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) * V ≤ 1 := calc
      (w y) ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) * V
          = ∫ _ in B, (w y) ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
            congr 1; dsimp only [V, B]
            rw [Measure.addHaar_closedBall_center volume mid (r / 2)]
      _ ≤ ∫ u in B, w u :=
          setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne) hw_int.integrableOn
            measurableSet_closedBall hpt
      _ ≤ ∫ u, w u := setIntegral_le_integral hw_int (Eventually.of_forall hw_nn)
      _ = 1 := hw_prob
    have hsq : w y * c * V ^ 2 ≤ 1 := by
      have hnn : 0 ≤ (w y) ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) * V :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (hw_nn y) _) (Real.rpow_nonneg hc_pos.le _))
          hV_pos.le
      have h1 := pow_le_pow_left₀ hnn hint 2
      have h2 : ((w y) ^ (1 / 2 : ℝ)) ^ 2 = w y := by
        rw [← Real.rpow_natCast ((w y) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (hw_nn y)]; norm_num
      have h3 : (c ^ (1 / 2 : ℝ)) ^ 2 = c := by
        rw [← Real.rpow_natCast (c ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hc_pos.le]; norm_num
      rw [mul_pow, mul_pow, h2, h3, one_pow] at h1
      exact h1
    rw [← one_div, le_div_iff₀ (by positivity)]
    linarith
  -- Boundedness of `S' = {x | c / 2 ≤ w x}`
  let S' : Set (EuclideanSpace ℝ (Fin d)) := {x | c / 2 ≤ w x}
  have hS'_conv : Convex ℝ S' := by
    have h := hw_lc.convex_ge (ENNReal.ofReal (c / 2))
    have heq : S' = {x | ENNReal.ofReal (c / 2) ≤ ENNReal.ofReal (w x)} := by
      ext x; simp [S', ENNReal.ofReal_le_ofReal_iff (hw_nn x)]
    rwa [heq]
  have hS'_fin : volume S' ≠ ∞ := by
    have hle : ENNReal.ofReal (c / 2) * volume S' ≤ ∫⁻ x, ENNReal.ofReal (w x) := calc
      ENNReal.ofReal (c / 2) * volume S' = ∫⁻ _ in S', ENNReal.ofReal (c / 2) := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ x in S', ENNReal.ofReal (w x) :=
            lintegral_mono_ae ((ae_restrict_iff' (measurableSet_le measurable_const hw_meas)).2
              (Eventually.of_forall fun x hx ↦ ENNReal.ofReal_le_ofReal hx))
      _ ≤ ∫⁻ x, ENNReal.ofReal (w x) := setLIntegral_le_lintegral _ _
    have hlt : ∫⁻ x, ENNReal.ofReal (w x) < ∞ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall hw_nn), hw_prob]
      simp
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (half_pos hc_pos)).ne'] at hle
    exact hlt.ne (top_le_iff.1 hle)
  obtain ⟨R, hR_pos, hS'_bdd⟩ := convex_bounded_of_closedBall_subset hS'_conv hr_pos
    (hball.trans fun x hx ↦ by
      have hcx : c ≤ w x := hx
      change c / 2 ≤ w x
      linarith) hS'_fin
  -- Exponential decay for `‖x - x₀‖ ≥ R + 1`
  let a : ℝ := Real.log 2 / (R + 1)
  have ha_pos : 0 < a := div_pos (Real.log_pos one_lt_two) (by linarith)
  let M : ℝ := max c (c * V ^ 2)⁻¹
  have hM_pos : 0 < M := lt_of_lt_of_le hc_pos (le_max_left _ _)
  let C : ℝ := M * Real.exp (a * (R + 1 + ‖x₀‖))
  refine ⟨C, a, by positivity, ha_pos, fun x ↦ ?_⟩
  have htri : ‖x‖ - ‖x₀‖ ≤ ‖x - x₀‖ := by
    have := norm_sub_le (x - x₀) (-x₀)
    simpa [sub_neg_eq_add] using this
  by_cases hx : ‖x - x₀‖ < R + 1
  · calc w x ≤ M := (hM_bound x).trans (le_max_right _ _)
      _ = C * Real.exp (-a * (R + 1 + ‖x₀‖)) := by
          dsimp only [C]; rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ C * Real.exp (-a * ‖x‖) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)
  · push Not at hx
    have hnx_pos : 0 < ‖x - x₀‖ := by linarith
    let θ := (R + 1) / ‖x - x₀‖
    have hθ0 : 0 < θ := div_pos (by linarith) hnx_pos
    have hθ1 : θ ≤ 1 := (div_le_one hnx_pos).2 hx
    let z := (1 - θ) • x₀ + θ • x
    have hnz : ‖z - x₀‖ = R + 1 := by
      have hdiff : z - x₀ = θ • (x - x₀) := by dsimp only [z]; module
      rw [hdiff, norm_smul, Real.norm_of_nonneg hθ0.le]
      dsimp only [θ]; exact div_mul_cancel₀ _ hnx_pos.ne'
    have hwz : w z < c / 2 := by
      by_contra hge; push Not at hge
      have := hS'_bdd z hge; linarith
    have hlc : c ^ (1 - θ) * (w x) ^ θ ≤ c / 2 := calc
      c ^ (1 - θ) * (w x) ^ θ ≤ (w x₀) ^ (1 - θ) * (w x) ^ θ :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hc_pos.le (hball (Metric.mem_closedBall_self hr_pos.le))
              (sub_nonneg.2 hθ1))
            (Real.rpow_nonneg (hw_nn x) _)
      _ ≤ w z := logConcave_rpow_le hw_nn hw_lc (sub_nonneg.2 hθ1) hθ0.le (by ring)
      _ ≤ c / 2 := hwz.le
    have hdiv : (w x / c) ^ θ ≤ 1 / 2 := by
      rw [Real.div_rpow (hw_nn x) hc_pos.le]
      have h1 : c ^ (1 - θ) = c / c ^ θ := by rw [Real.rpow_sub hc_pos, Real.rpow_one]
      rw [h1, div_mul_eq_mul_div, mul_div_assoc] at hlc
      have h2 : c * (w x ^ θ / c ^ θ) ≤ c * (1 / 2) := by linarith
      exact le_of_mul_le_mul_left h2 hc_pos
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (hw_nn x) hc_pos.le) _)
      hdiv (inv_nonneg.2 hθ0.le)
    rw [← Real.rpow_mul (div_nonneg (hw_nn x) hc_pos.le), mul_inv_cancel₀ hθ0.ne',
      Real.rpow_one] at hpow
    have hexp_eq : (1 / 2 : ℝ) ^ θ⁻¹ = Real.exp (-a * ‖x - x₀‖) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
      congr 1; dsimp only [a, θ]; field_simp
    rw [hexp_eq, div_le_iff₀ hc_pos] at hpow
    calc w x ≤ c * Real.exp (-a * ‖x - x₀‖) := by linarith
      _ ≤ M * Real.exp (-a * ‖x - x₀‖) := by gcongr; exact le_max_left _ _
      _ ≤ C * Real.exp (-a * ‖x‖) := by
          dsimp only [C]; rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hM_pos.le

private lemma integrable_exp_neg_mul_norm {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-a * ‖x‖)) volume := by
  by_cases hd : d = 0
  · subst hd
    exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 0) ↦
      Real.exp (-a * ‖x‖)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  let b : ℝ := a / (d : ℝ)
  have hb : 0 < b := div_pos ha hd_pos
  have h1d : Integrable (fun t : ℝ ↦ Real.exp (-b * |t|)) volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-b * |t|)) (Iic 0) volume :=
      (integrableOn_Iic_exp_neg hb).congr_fun
        (fun t ht ↦ by rw [abs_of_nonpos (mem_Iic.1 ht)]; ring_nf) measurableSet_Iic
    have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-b * |t|)) (Ici 0) volume :=
      (integrableOn_Ici_exp_neg hb).congr_fun
        (fun t ht ↦ by rw [abs_of_nonneg (mem_Ici.1 ht)]; ring_nf) measurableSet_Ici
    rw [← integrableOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact h1.union h2
  have hpi : Integrable (fun y : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-b * |y i|)) volume :=
    Integrable.fintype_prod fun _ ↦ h1d
  have heuc : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∏ i : Fin d, Real.exp (-b * |x i|)) volume := by
    have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
    exact (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).2
      hpi
  refine heuc.mono' (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-a * ‖x‖)).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  have hsum : ∑ i : Fin d, |x i| ≤ (d : ℝ) * ‖x‖ := calc
    ∑ i : Fin d, |x i| ≤ ∑ _ : Fin d, ‖x‖ :=
        Finset.sum_le_sum fun i _ ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    _ = (d : ℝ) * ‖x‖ := by simp
  rw [← Finset.mul_sum]
  dsimp only [b]
  have : a / (d : ℝ) * ∑ i : Fin d, |x i| ≤ a * ‖x‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd_pos]; nlinarith
  linarith

/-- Every integrable log-concave probability density on `EuclideanSpace ℝ (Fin d)` has finite
second moment `Integrable (fun x ↦ ‖x‖ ^ 2 * w x) volume`. -/
theorem integrable_sq_norm_mul_of_logConcave {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume)
    (hw_prob : ∫ x, w x = 1) (hw_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (w x))) :
    Integrable (fun x ↦ ‖x‖ ^ 2 * w x) volume := by
  obtain ⟨C, a, hC, ha, hdecay⟩ :=
    exists_exp_decay_of_logConcave hw_meas hw_nn hw_int hw_prob hw_lc
  refine ((integrable_exp_neg_mul_norm (d := d) (half_pos ha)).const_mul (C * (8 / a ^ 2))).mono'
    ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ 2).aestronglyMeasurable.mul hw_meas.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn x))]
  have hsq : ‖x‖ ^ 2 * Real.exp (-(a / 2) * ‖x‖) ≤ 8 / a ^ 2 := by
    let u := (a / 2) * ‖x‖
    have hu : 0 ≤ u := by positivity
    have hexp : u ^ 2 / 2 ≤ Real.exp u := by
      have h := Real.sum_le_exp_of_nonneg hu 3
      simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have h1 : u ^ 2 * Real.exp (-u) ≤ 2 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos u)]; linarith
    have h2 : ‖x‖ ^ 2 * Real.exp (-(a / 2) * ‖x‖) = (4 / a ^ 2) * (u ^ 2 * Real.exp (-u)) := by
      dsimp only [u]; field_simp; ring
    calc ‖x‖ ^ 2 * Real.exp (-(a / 2) * ‖x‖)
        = (4 / a ^ 2) * (u ^ 2 * Real.exp (-u)) := h2
      _ ≤ (4 / a ^ 2) * 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 8 / a ^ 2 := by ring
  have hnn : 0 ≤ Real.exp (-(a / 2) * ‖x‖) := (Real.exp_pos _).le
  calc ‖x‖ ^ 2 * w x ≤ ‖x‖ ^ 2 * (C * Real.exp (-a * ‖x‖)) := by gcongr; exact hdecay x
    _ = C * (‖x‖ ^ 2 * Real.exp (-(a / 2) * ‖x‖)) * Real.exp (-(a / 2) * ‖x‖) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add]
        have heq : -(a / 2) * ‖x‖ + -(a / 2) * ‖x‖ = -a * ‖x‖ := by ring
        rw [heq]; ring
    _ ≤ C * (8 / a ^ 2) * Real.exp (-(a / 2) * ‖x‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC.le) hnn

/-- Every integrable log-concave probability density on `EuclideanSpace ℝ (Fin d)` has a
well-defined barycenter integral `Integrable (fun x ↦ w x • x) volume`. -/
theorem integrable_smul_of_logConcave {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume)
    (hw_prob : ∫ x, w x = 1) (hw_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (w x))) :
    Integrable (fun x ↦ w x • x) volume := by
  have h2 := integrable_sq_norm_mul_of_logConcave hw_meas hw_nn hw_int hw_prob hw_lc
  refine (hw_int.add h2).mono'
    (hw_meas.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hw_nn x)]
  have h1 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  change w x * ‖x‖ ≤ w x + ‖x‖ ^ 2 * w x
  nlinarith [hw_nn x]

end PaperLib.MeasureTheory

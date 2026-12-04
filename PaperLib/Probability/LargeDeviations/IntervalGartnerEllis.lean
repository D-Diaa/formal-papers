/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.LargeDeviations.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Tilted
import TauCeti.Data.EReal.Operations
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# One-Dimensional Gärtner–Ellis Large Deviation Theorem

This module formalizes the one-dimensional Gärtner–Ellis large deviation theorem for families of
real-valued probability measures `μ : ι → Measure ℝ` along a nontrivial filter `l` at speed
`ε : ι → ℝ≥0` (`ε i → 0`, `0 < ε i` eventually):

1. **Interval Legendre–Fenchel dual (`legendreIntervalRate`)**: extended-real dual
   `Λ*_{(a,b)}(x) = sup_{t ∈ (a, b)} (t * x - Λ t)^+`, lower semicontinuity, compactness of finite
   sublevel sets (`isGoodRateFunction_legendreIntervalRate` when `a < 0 < b`), and exact attainment
   `legendreIntervalRate a b Λ x₀ = ENNReal.ofReal (t₀ * x₀ - Λ t₀)` at interior
   differentiability points of a convex limit `Λ`.
2. **Convexity of CGF limits and Chernoff / exponential tightness bounds**: convexity of `cgf` via
   Young's inequality (`convexOn_cgf_of_integrable`), convexity of pointwise CGF limits, half-line
   exponential tail bounds on `[c, ∞)` and `(-∞, c]`, exponential tightness from `a < 0 < b`, and
   the compact-set weak LDP upper bound (`limsup_mul_log_isCompact_le_of_tendsto_scaledCgf`).
3. **Esscher tilting lower bound and full 1D Gärtner–Ellis theorem**: exponential tilting at
   `t₀ / ε i` (`le_liminf_mul_log_ball_of_hasDerivAt`), weak-plus-tight full LDP
   (`hasLDP_of_tendsto_scaledCgf`), and nonnegative-support specialization
   (`hasLDP_of_tendsto_scaledCgf_nonneg`).
4. **Gaussian positive and Cauchy negative witnesses**: scaled Gaussian `gaussianReal m (v * ε i)`
   recovering the quadratic rate `(x - m)² / (2 v)` and Cauchy separation showing failure of
   exponential integrability away from `0`.

## Main declarations

- `ProbabilityTheory.legendreIntervalRate`, `ProbabilityTheory.legendreIntervalRate_def`,
  `ProbabilityTheory.lowerSemicontinuous_legendreIntervalRate`,
  `ProbabilityTheory.isCompact_sublevel_legendreIntervalRate`,
  `ProbabilityTheory.isGoodRateFunction_legendreIntervalRate`,
  `ProbabilityTheory.legendreIntervalRate_eq_of_hasDerivAt`.
- `ProbabilityTheory.convexOn_cgf_of_integrable`,
  `ProbabilityTheory.convexOn_of_tendsto_scaledCgf`,
  `ProbabilityTheory.limsup_mul_log_Ici_le_of_tendsto_scaledCgf`,
  `ProbabilityTheory.limsup_mul_log_Iic_le_of_tendsto_scaledCgf`,
  `ProbabilityTheory.isExponentiallyTight_of_tendsto_scaledCgf`,
  `ProbabilityTheory.limsup_mul_log_isCompact_le_of_tendsto_scaledCgf`,
  `ProbabilityTheory.le_liminf_mul_log_ball_of_hasDerivAt`,
  `ProbabilityTheory.hasLDP_of_tendsto_scaledCgf`,
  `ProbabilityTheory.hasLDP_of_tendsto_scaledCgf_nonneg`.
- `ProbabilityTheory.hasLDP_scaledGaussian`,
  `ProbabilityTheory.not_mem_integrableExpSet_cauchy_ne_zero`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Interval Legendre–Fenchel Dual and Rate Function Properties -/

section LegendreRate

/-- Extended-real interval Legendre–Fenchel dual
`Λ*_{(a,b)}(x) = sup_{t ∈ (a, b)} (t * x - Λ t)^+` valued in `ℝ≥0∞`. -/
def legendreIntervalRate (a b : EReal) (Λ : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ t : ℝ, a < (t : EReal) ∧ (t : EReal) < b ∧
    r = ENNReal.ofReal (t * x - Λ t)}

/-- Definitional expansion of `legendreIntervalRate`. -/
theorem legendreIntervalRate_def (a b : EReal) (Λ : ℝ → ℝ) (x : ℝ) :
    legendreIntervalRate a b Λ x =
      sSup {r : ℝ≥0∞ | ∃ t : ℝ, a < (t : EReal) ∧ (t : EReal) < b ∧
        r = ENNReal.ofReal (t * x - Λ t)} :=
  rfl

/-- Every interior parameter `t ∈ (a, b)` bounds `legendreIntervalRate a b Λ x` from below. -/
lemma le_legendreIntervalRate {a b : EReal} {Λ : ℝ → ℝ} {t : ℝ}
    (ha : a < (t : EReal)) (hb : (t : EReal) < b) (x : ℝ) :
    ENNReal.ofReal (t * x - Λ t) ≤ legendreIntervalRate a b Λ x :=
  le_sSup ⟨t, ha, hb, rfl⟩

/-- Supremum characterization of `legendreIntervalRate a b Λ x ≤ α`. -/
lemma legendreIntervalRate_le_iff {a b : EReal} {Λ : ℝ → ℝ} {x : ℝ} {α : ℝ≥0∞} :
    legendreIntervalRate a b Λ x ≤ α ↔
      ∀ t : ℝ, a < (t : EReal) → (t : EReal) < b → ENNReal.ofReal (t * x - Λ t) ≤ α := by
  rw [legendreIntervalRate_def, sSup_le_iff]
  exact ⟨fun h t ha hb ↦ h _ ⟨t, ha, hb, rfl⟩, fun h _ ⟨t, ha, hb, heq⟩ ↦ heq ▸ h t ha hb⟩

/-- Every affine term `x ↦ ENNReal.ofReal (t * x - Λ t)` is continuous, so
`legendreIntervalRate a b Λ` is lower semicontinuous on `ℝ`. -/
theorem lowerSemicontinuous_legendreIntervalRate (a b : EReal) (Λ : ℝ → ℝ) :
    LowerSemicontinuous (legendreIntervalRate a b Λ) := by
  have heq : legendreIntervalRate a b Λ =
      fun x : ℝ ↦ ⨆ t : {t : ℝ // a < (t : EReal) ∧ (t : EReal) < b},
        ENNReal.ofReal (t.1 * x - Λ t.1) := by
    ext x
    rw [legendreIntervalRate_def]
    refine le_antisymm (sSup_le ?_) (iSup_le ?_)
    · rintro _ ⟨t, ha, hb, rfl⟩
      exact le_iSup (fun s : {t : ℝ // a < (t : EReal) ∧ (t : EReal) < b} ↦
        ENNReal.ofReal (s.1 * x - Λ s.1)) ⟨t, ha, hb⟩
    · rintro ⟨t, ha, hb⟩
      exact le_sSup ⟨t, ha, hb, rfl⟩
  rw [heq]
  refine lowerSemicontinuous_iSup
    (f := fun (t : {t : ℝ // a < (t : EReal) ∧ (t : EReal) < b}) (x : ℝ) ↦
      ENNReal.ofReal (t.1 * x - Λ t.1)) fun t ↦ Continuous.lowerSemicontinuous ?_
  exact ENNReal.continuous_ofReal.comp
    (((continuous_const (y := t.1)).mul continuous_id).sub (continuous_const (y := Λ t.1)))

private lemma exists_mem_ereal_Ioo_pos {b : EReal} (hb : (0 : EReal) < b) :
    ∃ t : ℝ, 0 < t ∧ (t : EReal) < b := by
  cases b with
  | bot => exact absurd hb (by simp)
  | top => exact ⟨1, one_pos, EReal.coe_lt_top _⟩
  | coe r =>
    have hr : 0 < r := EReal.coe_lt_coe_iff.mp hb
    exact ⟨r / 2, half_pos hr, EReal.coe_lt_coe_iff.mpr (half_lt_self hr)⟩

private lemma exists_mem_ereal_Ioo_neg {a : EReal} (ha : a < 0) :
    ∃ t : ℝ, t < 0 ∧ a < (t : EReal) := by
  cases a with
  | top => exact absurd ha (by simp)
  | bot => exact ⟨-1, by norm_num, EReal.bot_lt_coe _⟩
  | coe r =>
    have hr : r < 0 := EReal.coe_lt_coe_iff.mp ha
    exact ⟨r / 2, div_neg_of_neg_of_pos hr two_pos, EReal.coe_lt_coe_iff.mpr (by linarith)⟩

/-- When `a < 0 < b`, every finite sublevel set of `legendreIntervalRate a b Λ` is compact in
`ℝ`. -/
theorem isCompact_sublevel_legendreIntervalRate {a b : EReal} (ha : a < 0) (hb : 0 < b)
    (Λ : ℝ → ℝ) {α : ℝ≥0∞} (hα : α ≠ ∞) :
    IsCompact {x : ℝ | legendreIntervalRate a b Λ x ≤ α} := by
  obtain ⟨t_pos, ht_pos0, ht_pos_b⟩ := exists_mem_ereal_Ioo_pos hb
  obtain ⟨t_neg, ht_neg0, ht_neg_a⟩ := exists_mem_ereal_Ioo_neg ha
  have ht_pos_a : a < (t_pos : EReal) := ha.trans (EReal.coe_lt_coe_iff.mpr ht_pos0)
  have ht_neg_b : (t_neg : EReal) < b := (EReal.coe_lt_coe_iff.mpr ht_neg0).trans hb
  let M : ℝ := α.toReal
  let lo : ℝ := (M + Λ t_neg) / t_neg
  let hi : ℝ := (M + Λ t_pos) / t_pos
  have hsub : {x : ℝ | legendreIntervalRate a b Λ x ≤ α} ⊆ Icc lo hi := by
    intro x hx
    have h1 : t_pos * x - Λ t_pos ≤ M := by
      have := ENNReal.toReal_mono hα ((le_legendreIntervalRate ht_pos_a ht_pos_b x).trans hx)
      simpa [M] using (le_max_left (t_pos * x - Λ t_pos) 0).trans this
    have h2 : t_neg * x - Λ t_neg ≤ M := by
      have := ENNReal.toReal_mono hα ((le_legendreIntervalRate ht_neg_a ht_neg_b x).trans hx)
      simpa [M] using (le_max_left (t_neg * x - Λ t_neg) 0).trans this
    refine ⟨?_, ?_⟩
    · dsimp only [lo]
      rw [div_le_iff_of_neg ht_neg0]
      linarith
    · dsimp only [hi]
      rw [le_div_iff₀ ht_pos0]
      linarith
  exact isCompact_Icc.of_isClosed_subset
    ((lowerSemicontinuous_legendreIntervalRate a b Λ).isClosed_preimage α) hsub

/-- When `a < 0 < b`, `legendreIntervalRate a b Λ` is a good rate function on `ℝ`. -/
theorem isGoodRateFunction_legendreIntervalRate {a b : EReal} (ha : a < 0) (hb : 0 < b)
    (Λ : ℝ → ℝ) :
    IsGoodRateFunction (legendreIntervalRate a b Λ) where
  lowerSemicontinuous := lowerSemicontinuous_legendreIntervalRate a b Λ
  isCompact_sublevel _ hα := isCompact_sublevel_legendreIntervalRate ha hb Λ hα

/-- Supporting tangent lower bound for a convex function differentiable at `t₀ ∈ S`. -/
lemma convexOn_tangent_le {S : Set ℝ} {Λ : ℝ → ℝ} (hconv : ConvexOn ℝ S Λ)
    {t₀ x₀ : ℝ} (ht₀ : t₀ ∈ S) (hderiv : HasDerivAt Λ x₀ t₀) :
    ∀ t ∈ S, Λ t₀ + x₀ * (t - t₀) ≤ Λ t := by
  intro t ht
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hslope := hconv.slope_le_of_hasDerivAt ht ht₀ hlt hderiv
    rw [slope_def_field] at hslope
    have hmul := (div_le_iff₀ (sub_pos.mpr hlt)).mp hslope
    linarith
  · simp
  · have hslope := hconv.le_slope_of_hasDerivAt ht₀ ht hgt hderiv
    rw [slope_def_field] at hslope
    have hmul := (le_div_iff₀ (sub_pos.mpr hgt)).mp hslope
    linarith

/-- At an interior differentiability point `t₀ ∈ (a, b)` of a convex function `Λ`, the interval
Legendre–Fenchel dual at `x₀ = Λ'(t₀)` attains its supremum at `t₀`. -/
theorem legendreIntervalRate_eq_of_hasDerivAt {a b : EReal} {Λ : ℝ → ℝ}
    (hconv : ConvexOn ℝ {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b} Λ)
    {t₀ x₀ : ℝ} (ha : a < (t₀ : EReal)) (hb : (t₀ : EReal) < b)
    (hderiv : HasDerivAt Λ x₀ t₀) :
    legendreIntervalRate a b Λ x₀ = ENNReal.ofReal (t₀ * x₀ - Λ t₀) := by
  refine le_antisymm ?_ (le_legendreIntervalRate ha hb x₀)
  rw [legendreIntervalRate_le_iff]
  intro t hta htb
  refine ENNReal.ofReal_le_ofReal ?_
  have htan := convexOn_tangent_le hconv ⟨ha, hb⟩ hderiv t ⟨hta, htb⟩
  linarith

end LegendreRate

/-! ### 2. Convexity of CGFs, Chernoff Bounds, and Exponential Tightness -/

section ConvexityAndUpper

/-- Convexity of the cumulant-generating function `cgf X μ` on any convex set inside the
exponential-integrability domain of `X` under a probability measure `μ`. -/
theorem convexOn_cgf_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {S : Set ℝ}
    (hconvS : Convex ℝ S) (hint : ∀ t ∈ S, Integrable (fun ω ↦ exp (t * X ω)) μ) :
    ConvexOn ℝ S (cgf X μ) := by
  refine ⟨hconvS, fun t₁ ht₁ t₂ ht₂ p q hp hq hpq ↦ ?_⟩
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · have hq1 : q = 1 := by linarith
    subst hq1; simp
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · have hp1 : p = 1 := by linarith
    subst hp1; simp
  have hint1 := hint t₁ ht₁
  have hint2 := hint t₂ ht₂
  have hint_mix := hint (p • t₁ + q • t₂) (hconvS ht₁ ht₂ hp hq hpq)
  set M₁ : ℝ := mgf X μ t₁
  set M₂ : ℝ := mgf X μ t₂
  have hM₁ : 0 < M₁ := mgf_pos hint1
  have hM₂ : 0 < M₂ := mgf_pos hint2
  have hpt : ∀ ω : Ω,
      exp ((p • t₁ + q • t₂) * X ω) / (M₁ ^ p * M₂ ^ q) ≤
        p * (exp (t₁ * X ω) / M₁) + q * (exp (t₂ * X ω) / M₂) := by
    intro ω
    have hu : 0 ≤ exp (t₁ * X ω) / M₁ := by positivity
    have hv : 0 ≤ exp (t₂ * X ω) / M₂ := by positivity
    have hgm := Real.geom_mean_le_arith_mean2_weighted hp hq hu hv hpq
    refine le_trans (le_of_eq ?_) hgm
    rw [Real.div_rpow (exp_pos _).le hM₁.le, Real.div_rpow (exp_pos _).le hM₂.le,
      ← Real.exp_mul, ← Real.exp_mul, div_mul_div_comm, ← Real.exp_add]
    congr 1
    congr 1
    simp only [smul_eq_mul]
    ring
  have hint_rhs : Integrable (fun ω ↦ p * (exp (t₁ * X ω) / M₁) + q * (exp (t₂ * X ω) / M₂)) μ :=
    ((hint1.div_const M₁).const_mul p).add ((hint2.div_const M₂).const_mul q)
  have hint_lhs : Integrable (fun ω ↦ exp ((p • t₁ + q • t₂) * X ω) / (M₁ ^ p * M₂ ^ q)) μ :=
    hint_mix.div_const (M₁ ^ p * M₂ ^ q)
  have h_int_le := integral_mono hint_lhs hint_rhs hpt
  rw [integral_add ((hint1.div_const M₁).const_mul p) ((hint2.div_const M₂).const_mul q),
    integral_const_mul, integral_const_mul] at h_int_le
  simp_rw [integral_div] at h_int_le
  have hM₁_int : (∫ ω, exp (t₁ * X ω) ∂μ) / M₁ = 1 := div_self hM₁.ne'
  have hM₂_int : (∫ ω, exp (t₂ * X ω) ∂μ) / M₂ = 1 := div_self hM₂.ne'
  rw [hM₁_int, hM₂_int, mul_one, mul_one, hpq] at h_int_le
  have hM_mix : 0 < mgf X μ (p • t₁ + q • t₂) := mgf_pos hint_mix
  have hmgf_le : mgf X μ (p • t₁ + q • t₂) ≤ M₁ ^ p * M₂ ^ q := by
    rw [mgf]
    exact (div_le_one (mul_pos (Real.rpow_pos_of_pos hM₁ p) (Real.rpow_pos_of_pos hM₂ q))).mp
      h_int_le
  calc cgf X μ (p • t₁ + q • t₂)
      = Real.log (mgf X μ (p • t₁ + q • t₂)) := rfl
    _ ≤ Real.log (M₁ ^ p * M₂ ^ q) := Real.log_le_log hM_mix hmgf_le
    _ = p * Real.log M₁ + q * Real.log M₂ := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hM₁ p).ne' (Real.rpow_pos_of_pos hM₂ q).ne',
        Real.log_rpow hM₁, Real.log_rpow hM₂]
    _ = p • cgf X μ t₁ + q • cgf X μ t₂ := rfl

private lemma convex_ereal_Ioo (a b : EReal) :
    Convex ℝ {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b} := by
  intro t₁ ⟨h₁a, h₁b⟩ t₂ ⟨h₂a, h₂b⟩ p q hp hq hpq
  simp only [Set.mem_ofPred_eq, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · by_cases hlt : t₁ ≤ t₂
    · have hle : t₁ ≤ p * t₁ + q * t₂ := by
        have : p * t₁ + q * t₂ = t₁ + q * (t₂ - t₁) := by linear_combination t₁ * hpq
        linarith [mul_nonneg hq (sub_nonneg.mpr hlt)]
      exact h₁a.trans_le (EReal.coe_le_coe_iff.mpr hle)
    · have hlt' : t₂ ≤ t₁ := (not_le.mp hlt).le
      have hle : t₂ ≤ p * t₁ + q * t₂ := by
        have : p * t₁ + q * t₂ = t₂ + p * (t₁ - t₂) := by linear_combination t₂ * hpq
        linarith [mul_nonneg hp (sub_nonneg.mpr hlt')]
      exact h₂a.trans_le (EReal.coe_le_coe_iff.mpr hle)
  · by_cases hlt : t₁ ≤ t₂
    · have hle : p * t₁ + q * t₂ ≤ t₂ := by
        have : p * t₁ + q * t₂ = t₂ - p * (t₂ - t₁) := by linear_combination t₂ * hpq
        linarith [mul_nonneg hp (sub_nonneg.mpr hlt)]
      exact (EReal.coe_le_coe_iff.mpr hle).trans_lt h₂b
    · have hlt' : t₂ ≤ t₁ := (not_le.mp hlt).le
      have hle : p * t₁ + q * t₂ ≤ t₁ := by
        have : p * t₁ + q * t₂ = t₁ - q * (t₁ - t₂) := by linear_combination t₁ * hpq
        linarith [mul_nonneg hq (sub_nonneg.mpr hlt')]
      exact (EReal.coe_le_coe_iff.mpr hle).trans_lt h₁b

/-- Pointwise convergence of scaled CGFs along a nontrivial filter implies convexity of the
limit function `Λ` on `{t | a < (t : EReal) ∧ (t : EReal) < b}`. -/
theorem convexOn_of_tendsto_scaledCgf {ι : Type*} {l : Filter ι} [l.NeBot]
    {ε : ι → ℝ≥0} (hε_pos : ∀ᶠ i in l, 0 < (ε i : ℝ))
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {a b : EReal} {Λ : ℝ → ℝ}
    (htendsto : ∀ t : ℝ, a < (t : EReal) → (t : EReal) < b →
      (∀ᶠ i in l, t / (ε i : ℝ) ∈ integrableExpSet id (μ i)) ∧
      Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t))) :
    ConvexOn ℝ {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b} Λ := by
  refine ⟨convex_ereal_Ioo a b, fun t₁ ht₁ t₂ ht₂ p q hp hq hpq ↦ ?_⟩
  let t := p • t₁ + q • t₂
  have ht : t ∈ {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b} :=
    (convex_ereal_Ioo a b) ht₁ ht₂ hp hq hpq
  have h1 := htendsto t₁ ht₁.1 ht₁.2
  have h2 := htendsto t₂ ht₂.1 ht₂.2
  have h3 := htendsto t ht.1 ht.2
  have hineq : ∀ᶠ i in l,
      (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ)) ≤
        p * ((ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ))) +
          q * ((ε i : ℝ) * cgf id (μ i) (t₂ / (ε i : ℝ))) := by
    filter_upwards [hε_pos, h1.1, h2.1] with i hiε hi1 hi2
    have hconv_base : ConvexOn ℝ (integrableExpSet id (μ i)) (cgf id (μ i)) :=
      convexOn_cgf_of_integrable (convex_integrableExpSet (X := id) (μ := μ i)) fun _ hs ↦ hs
    have hdiv : t / (ε i : ℝ) = p • (t₁ / (ε i : ℝ)) + q • (t₂ / (ε i : ℝ)) := by
      simp only [t, smul_eq_mul]; ring
    have hci := hconv_base.2 hi1 hi2 hp hq hpq
    rw [← hdiv] at hci
    simp only [smul_eq_mul] at hci ⊢
    nlinarith
  have hlim_rhs : Tendsto (fun i ↦ p * ((ε i : ℝ) * cgf id (μ i) (t₁ / (ε i : ℝ))) +
      q * ((ε i : ℝ) * cgf id (μ i) (t₂ / (ε i : ℝ)))) l (𝓝 (p * Λ t₁ + q * Λ t₂)) :=
    (h1.2.const_mul p).add (h2.2.const_mul q)
  simpa [t, smul_eq_mul] using le_of_tendsto_of_tendsto h3.2 hlim_rhs hineq

/-- When `0 ∈ (a, b)` and each `μ i` is a probability measure, the CGF limit vanishes at `0`. -/
lemma tendsto_scaledCgf_zero_eq {ι : Type*} {l : Filter ι} [l.NeBot]
    {ε : ι → ℝ≥0} {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {a b : EReal} {Λ : ℝ → ℝ} (ha : a < 0) (hb : 0 < b)
    (htendsto : ∀ t : ℝ, a < (t : EReal) → (t : EReal) < b →
      (∀ᶠ i in l, t / (ε i : ℝ) ∈ integrableExpSet id (μ i)) ∧
      Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t))) :
    Λ 0 = 0 := by
  have h0 := (htendsto 0 ha hb).2
  have hzero : (fun i ↦ (ε i : ℝ) * cgf id (μ i) ((0 : ℝ) / (ε i : ℝ))) = fun _ ↦ (0 : ℝ) := by
    ext i; simp
  rw [hzero] at h0
  exact (tendsto_const_nhds_iff.mp h0).symm

/-- Asymptotic right-tail Chernoff bound on `[c, ∞)` for `t ≥ 0` in `(a, b)`. -/
theorem limsup_mul_log_Ici_le_of_tendsto_scaledCgf {ι : Type*} {l : Filter ι} [l.NeBot]
    {ε : ι → ℝ≥0} (hε_pos : ∀ᶠ i in l, 0 < (ε i : ℝ))
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {a b : EReal} {Λ : ℝ → ℝ}
    (htendsto : ∀ t : ℝ, a < (t : EReal) → (t : EReal) < b →
      (∀ᶠ i in l, t / (ε i : ℝ) ∈ integrableExpSet id (μ i)) ∧
      Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t)))
    {t : ℝ} (ht0 : 0 ≤ t) (ha : a < (t : EReal)) (hb : (t : EReal) < b) (c : ℝ) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Ici c))) l ≤
      (-(t * c - Λ t) : ℝ) := by
  have ht := htendsto t ha hb
  have hbound : ∀ᶠ i in l,
      ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Ici c)) ≤
        ((-(t * c - (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) : ℝ) : EReal) := by
    filter_upwards [hε_pos, ht.1] with i hiε hit
    have hch : (μ i).real (Ici c) ≤
        exp (-((t / (ε i : ℝ)) * c - cgf id (μ i) (t / (ε i : ℝ)))) := by
      have h' := measure_ge_le_exp_cgf (μ := μ i) (X := id) (t := t / (ε i : ℝ)) c
        (div_nonneg ht0 hiε.le) hit
      refine h'.trans_eq ?_
      congr 1; ring
    have hle_ofReal : μ i (Ici c) ≤
        ENNReal.ofReal (exp (-((t / (ε i : ℝ)) * c - cgf id (μ i) (t / (ε i : ℝ))))) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (μ i) (Ici c))]
      exact ENNReal.ofReal_le_ofReal hch
    have hlog_le : ENNReal.log (μ i (Ici c)) ≤
        ((-( (t / (ε i : ℝ)) * c - cgf id (μ i) (t / (ε i : ℝ))) : ℝ) : EReal) := by
      refine (ENNReal.log_monotone hle_ofReal).trans_eq ?_
      rw [ENNReal.log_ofReal_of_pos (exp_pos _), Real.log_exp]
    have hmul := mul_le_mul_of_nonneg_left hlog_le (EReal.coe_nonneg.mpr hiε.le)
    refine hmul.trans_eq ?_
    rw [← EReal.coe_mul]
    congr 1
    field_simp [hiε.ne']
  have hlim : Tendsto (fun i ↦
      ((-(t * c - (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) : ℝ) : EReal))
      l (𝓝 ((-(t * c - Λ t) : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp ((ht.2.const_sub (t * c)).neg)
  exact (limsup_le_limsup hbound).trans_eq hlim.limsup_eq

/-- Asymptotic left-tail Chernoff bound on `(-∞, c]` for `t ≤ 0` in `(a, b)`. -/
theorem limsup_mul_log_Iic_le_of_tendsto_scaledCgf {ι : Type*} {l : Filter ι} [l.NeBot]
    {ε : ι → ℝ≥0} (hε_pos : ∀ᶠ i in l, 0 < (ε i : ℝ))
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {a b : EReal} {Λ : ℝ → ℝ}
    (htendsto : ∀ t : ℝ, a < (t : EReal) → (t : EReal) < b →
      (∀ᶠ i in l, t / (ε i : ℝ) ∈ integrableExpSet id (μ i)) ∧
      Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t)))
    {t : ℝ} (ht0 : t ≤ 0) (ha : a < (t : EReal)) (hb : (t : EReal) < b) (c : ℝ) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Iic c))) l ≤
      (-(t * c - Λ t) : ℝ) := by
  have ht := htendsto t ha hb
  have hbound : ∀ᶠ i in l,
      ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Iic c)) ≤
        ((-(t * c - (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) : ℝ) : EReal) := by
    filter_upwards [hε_pos, ht.1] with i hiε hit
    have hch : (μ i).real (Iic c) ≤
        exp (-((t / (ε i : ℝ)) * c - cgf id (μ i) (t / (ε i : ℝ)))) := by
      have h' := measure_le_le_exp_cgf (μ := μ i) (X := id) (t := t / (ε i : ℝ)) c
        (div_nonpos_of_nonpos_of_nonneg ht0 hiε.le) hit
      refine h'.trans_eq ?_
      congr 1; ring
    have hle_ofReal : μ i (Iic c) ≤
        ENNReal.ofReal (exp (-((t / (ε i : ℝ)) * c - cgf id (μ i) (t / (ε i : ℝ))))) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (μ i) (Iic c))]
      exact ENNReal.ofReal_le_ofReal hch
    have hlog_le : ENNReal.log (μ i (Iic c)) ≤
        ((-( (t / (ε i : ℝ)) * c - cgf id (μ i) (t / (ε i : ℝ))) : ℝ) : EReal) := by
      refine (ENNReal.log_monotone hle_ofReal).trans_eq ?_
      rw [ENNReal.log_ofReal_of_pos (exp_pos _), Real.log_exp]
    have hmul := mul_le_mul_of_nonneg_left hlog_le (EReal.coe_nonneg.mpr hiε.le)
    refine hmul.trans_eq ?_
    rw [← EReal.coe_mul]
    congr 1
    field_simp [hiε.ne']
  have hlim : Tendsto (fun i ↦
      ((-(t * c - (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) : ℝ) : EReal))
      l (𝓝 ((-(t * c - Λ t) : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp ((ht.2.const_sub (t * c)).neg)
  exact (limsup_le_limsup hbound).trans_eq hlim.limsup_eq

/-- Exponential tightness follows automatically when `0 ∈ (a, b)`. -/
theorem isExponentiallyTight_of_tendsto_scaledCgf {ι : Type*} {l : Filter ι} [l.NeBot]
    {ε : ι → ℝ≥0} (hε_tendsto : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < (ε i : ℝ))
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {a b : EReal} {Λ : ℝ → ℝ} (ha : a < 0) (hb : 0 < b)
    (htendsto : ∀ t : ℝ, a < (t : EReal) → (t : EReal) < b →
      (∀ᶠ i in l, t / (ε i : ℝ) ∈ integrableExpSet id (μ i)) ∧
      Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t))) :
    IsExponentiallyTight l ε μ := by
  rw [isExponentiallyTight_def]
  intro M
  obtain ⟨t_pos, ht_pos0, ht_pos_b⟩ := exists_mem_ereal_Ioo_pos hb
  obtain ⟨t_neg, ht_neg0, ht_neg_a⟩ := exists_mem_ereal_Ioo_neg ha
  have ht_pos_a : a < (t_pos : EReal) := ha.trans (EReal.coe_lt_coe_iff.mpr ht_pos0)
  have ht_neg_b : (t_neg : EReal) < b := (EReal.coe_lt_coe_iff.mpr ht_neg0).trans hb
  let R : ℝ := max 1 (max (((M : ℝ) + 1 + Λ t_pos) / t_pos) (((M : ℝ) + 1 + Λ t_neg) / (-t_neg)))
  refine ⟨Icc (-R) R, isCompact_Icc, ?_⟩
  have hsub : (Icc (-R) R)ᶜ ⊆ Iic (-R) ∪ Ici R := by
    intro x hx
    rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  have hmono :
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Icc (-R) R)ᶜ)) l ≤
        max (limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Iic (-R)))) l)
            (limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Ici R))) l) := by
    refine (limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono hsub)) (by exact_mod_cast (ε i).2))).trans_eq ?_
    exact limsup_mul_log_measure_union hε_tendsto μ (Iic (-R)) (Ici R)
  have hright := limsup_mul_log_Ici_le_of_tendsto_scaledCgf hε_pos htendsto ht_pos0.le
    ht_pos_a ht_pos_b R
  have hleft := limsup_mul_log_Iic_le_of_tendsto_scaledCgf hε_pos htendsto ht_neg0.le
    ht_neg_a ht_neg_b (-R)
  have hR1 : (M : ℝ) + 1 ≤ t_pos * R - Λ t_pos := by
    have h1 : ((M : ℝ) + 1 + Λ t_pos) / t_pos ≤ R :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h2 := (div_le_iff₀ ht_pos0).mp h1
    linarith
  have hR2 : (M : ℝ) + 1 ≤ t_neg * (-R) - Λ t_neg := by
    have h1 : ((M : ℝ) + 1 + Λ t_neg) / (-t_neg) ≤ R :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h2 := (div_le_iff₀ (neg_pos.mpr ht_neg0)).mp h1
    linarith
  have hlt1 : ((-(t_pos * R - Λ t_pos) : ℝ) : EReal) < -((M : ℝ) : EReal) := by
    rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith
  have hlt2 : ((-(t_neg * (-R) - Λ t_neg) : ℝ) : EReal) < -((M : ℝ) : EReal) := by
    rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith
  exact hmono.trans_lt (max_lt (hleft.trans_lt hlt2) (hright.trans_lt hlt1))

private lemma limsup_mul_bot_eq_bot {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}
    (hε_pos : ∀ᶠ i in l, 0 < (ε i : ℝ)) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ⊥) l = ⊥ := by
  refine le_bot_iff.mp (limsup_le_of_le (by isBoundedDefault) ?_)
  filter_upwards [hε_pos] with i hi
  rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hi)]

/-- Compact-set weak LDP upper bound for `legendreIntervalRate a b Λ`. -/
theorem limsup_mul_log_isCompact_le_of_tendsto_scaledCgf {ι : Type*} {l : Filter ι} [l.NeBot]
    {ε : ι → ℝ≥0} (hε_tendsto : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < (ε i : ℝ))
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {a b : EReal} {Λ : ℝ → ℝ} (ha : a < 0) (hb : 0 < b)
    (htendsto : ∀ t : ℝ, a < (t : EReal) → (t : EReal) < b →
      (∀ᶠ i in l, t / (ε i : ℝ) ∈ integrableExpSet id (μ i)) ∧
      Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t)))
    {K : Set ℝ} (hK : IsCompact K) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l ≤
      -(↑(sInf (legendreIntervalRate a b Λ '' K)) : EReal) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | _
  · simp only [measure_empty, ENNReal.log_zero, limsup_mul_bot_eq_bot hε_pos]
    exact bot_le
  have hΛ0 : Λ 0 = 0 := tendsto_scaledCgf_zero_eq ha hb htendsto
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  rcases le_or_gt 0 z with hz0 | hzn
  · have hle0 : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l ≤ 0 := by
      refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun i ↦ ?_)
      have hlog : ENNReal.log (μ i K) ≤ 0 :=
        (ENNReal.log_monotone (measure_mono (subset_univ K))).trans (by simp [measure_univ])
      exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr (ε i).2) hlog
    exact hle0.trans (EReal.coe_nonneg.mpr hz0)
  · let r : ℝ := -z
    have hr_pos : 0 < r := neg_pos.mpr hzn
    have hr_lt_inf : ENNReal.ofReal r < sInf (legendreIntervalRate a b Λ '' K) := by
      have hz' : -(↑(sInf (legendreIntervalRate a b Λ '' K)) : EReal) < -((-z : ℝ) : EReal) := by
        simpa [EReal.coe_neg] using hz
      have hneg := EReal.neg_lt_neg_iff.mp hz'
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
        max_eq_left hr_pos.le]
      exact hneg
    have hcov : ∀ x ∈ K, ∃ δ > 0,
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l ≤
          (z : EReal) := by
      intro x hx
      have hx_lt : ENNReal.ofReal r < legendreIntervalRate a b Λ x :=
        hr_lt_inf.trans_le (sInf_le (mem_image_of_mem _ hx))
      obtain ⟨_, ⟨t, hta, htb, rfl⟩, hrt⟩ := lt_sSup_iff.mp hx_lt
      have hrt' : r < t * x - Λ t := by
        by_contra hle
        rw [not_lt] at hle
        exact hrt.not_ge (ENNReal.ofReal_le_ofReal hle)
      rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
      · let δ : ℝ := (t * x - Λ t - r) / (2 * (-t))
        have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hrt') (mul_pos two_pos (neg_pos.mpr ht_neg))
        have hsub_ball : Metric.ball x δ ⊆ Iic (x + δ) := fun y hy ↦ by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
          exact mem_Iic.mpr (by linarith)
        have hle_Iic := limsup_mul_log_Iic_le_of_tendsto_scaledCgf hε_pos htendsto ht_neg.le hta htb
          (x + δ)
        have hbound_val : r ≤ t * (x + δ) - Λ t := by
          have : t * δ = -(t * x - Λ t - r) / 2 := by
            dsimp [δ]
            calc t * ((t * x - Λ t - r) / (2 * -t))
                = (t / -t) * ((t * x - Λ t - r) / 2) := by ring
              _ = (-1) * ((t * x - Λ t - r) / 2) := by rw [div_neg, div_self ht_neg.ne]
              _ = -(t * x - Λ t - r) / 2 := by ring
          linarith
        refine ⟨δ, hδ_pos, ?_⟩
        refine (limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
          (ENNReal.log_monotone (measure_mono hsub_ball))
          (by exact_mod_cast (ε i).2))).trans (hle_Iic.trans ?_)
        rw [EReal.coe_le_coe_iff]
        linarith
      · rw [zero_mul, hΛ0, sub_zero] at hrt'
        exact absurd (hr_pos.trans hrt') (lt_irrefl 0)
      · let δ : ℝ := (t * x - Λ t - r) / (2 * t)
        have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hrt') (mul_pos two_pos ht_pos)
        have hsub_ball : Metric.ball x δ ⊆ Ici (x - δ) := fun y hy ↦ by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
          exact mem_Ici.mpr (by linarith)
        have hle_Ici := limsup_mul_log_Ici_le_of_tendsto_scaledCgf hε_pos htendsto ht_pos.le hta htb
          (x - δ)
        have hbound_val : r ≤ t * (x - δ) - Λ t := by
          have hden : 2 * t ≠ 0 := mul_ne_zero two_ne_zero ht_pos.ne'
          have : t * δ = (t * x - Λ t - r) / 2 := by
            dsimp [δ]; field_simp
          linarith
        refine ⟨δ, hδ_pos, ?_⟩
        refine (limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
          (ENNReal.log_monotone (measure_mono hsub_ball))
          (by exact_mod_cast (ε i).2))).trans (hle_Ici.trans ?_)
        rw [EReal.coe_le_coe_iff]
        linarith
    choose δ hδ_pos hδ_le using fun x (hx : x ∈ K) ↦ hcov x hx
    obtain ⟨s, _, hs_sub⟩ := hK.elim_nhds_subcover
      (fun x ↦ if hx : x ∈ K then Metric.ball x (δ x hx) else ∅) (fun x hx ↦ by
        simp only [hx, ↓reduceDIte]
        exact Metric.ball_mem_nhds x (hδ_pos x hx))
    have hK_sub : K ⊆ ⋃ x ∈ s, if hx : x ∈ K then Metric.ball x (δ x hx) else ∅ := hs_sub
    have hmono : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l ≤
        limsup (fun i ↦ ((ε i : ℝ) : EReal) *
          ENNReal.log (μ i (⋃ x ∈ s, if hx : x ∈ K then Metric.ball x (δ x hx) else ∅))) l :=
      limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone (measure_mono hK_sub)) (EReal.coe_nonneg.mpr (ε i).2))
    rw [limsup_mul_log_measure_biUnion_finset hε_tendsto
      (hε_pos.mono fun _ h ↦ NNReal.coe_pos.mp h) μ s
      (fun x ↦ if hx : x ∈ K then Metric.ball x (δ x hx) else ∅)] at hmono
    refine hmono.trans (Finset.sup_le fun x _ ↦ ?_)
    by_cases hxK : x ∈ K
    · simp only [hxK, ↓reduceDIte]
      exact hδ_le x hxK
    · simp [hxK, limsup_mul_bot_eq_bot hε_pos]

end ConvexityAndUpper

/-! ### 3. Esscher Tilting Lower Bound and 1D Gärtner–Ellis Theorem -/

section LowerAndMain

private lemma tilted_scaledCgf_tendsto {ι : Type*} {l : Filter ι}
    {ε : ι → ℝ≥0} (hε_pos : ∀ᶠ i in l, 0 < (ε i : ℝ))
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {a b : EReal} {Λ : ℝ → ℝ}
    (htendsto : ∀ t : ℝ, a < (t : EReal) → (t : EReal) < b →
      (∀ᶠ i in l, t / (ε i : ℝ) ∈ integrableExpSet id (μ i)) ∧
      Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t)))
    {t₀ h : ℝ} (ha₀ : a < (t₀ : EReal)) (hb₀ : (t₀ : EReal) < b)
    (hah : a < ((t₀ + h : ℝ) : EReal)) (hbh : ((t₀ + h : ℝ) : EReal) < b) :
    (∀ᶠ i in l, h / (ε i : ℝ) ∈ integrableExpSet id ((μ i).tilted ((t₀ / (ε i : ℝ)) * id ·))) ∧
    Tendsto (fun i ↦ (ε i : ℝ) * cgf id ((μ i).tilted ((t₀ / (ε i : ℝ)) * id ·)) (h / (ε i : ℝ)))
      l (𝓝 (Λ (t₀ + h) - Λ t₀)) := by
  have ht₀ := htendsto t₀ ha₀ hb₀
  have hth := htendsto (t₀ + h) hah hbh
  have hint : ∀ᶠ i in l,
      h / (ε i : ℝ) ∈ integrableExpSet id ((μ i).tilted ((t₀ / (ε i : ℝ)) * id ·)) := by
    filter_upwards [hε_pos, ht₀.1, hth.1] with i _ hit₀ hith
    change Integrable (fun x : ℝ ↦ exp ((h / (ε i : ℝ)) * id x))
      ((μ i).tilted ((t₀ / (ε i : ℝ)) * id ·))
    rw [integrable_tilted_iff hit₀]
    have heq : (fun x : ℝ ↦ exp ((t₀ / (ε i : ℝ)) * id x) • exp ((h / (ε i : ℝ)) * id x)) =
        fun x : ℝ ↦ exp (((t₀ + h) / (ε i : ℝ)) * id x) := by
      ext x
      simp only [smul_eq_mul, id_eq, ← Real.exp_add]
      congr 1; ring
    rw [heq]
    exact hith
  refine ⟨hint, ?_⟩
  have hcgf_eq : ∀ᶠ i in l,
      (ε i : ℝ) * cgf id ((μ i).tilted ((t₀ / (ε i : ℝ)) * id ·)) (h / (ε i : ℝ)) =
        (ε i : ℝ) * cgf id (μ i) ((t₀ + h) / (ε i : ℝ)) -
          (ε i : ℝ) * cgf id (μ i) (t₀ / (ε i : ℝ)) := by
    filter_upwards [hε_pos, ht₀.1, hth.1] with i _ hit₀ hith
    have hmgf_tilted :
        mgf id ((μ i).tilted ((t₀ / (ε i : ℝ)) * id ·)) (h / (ε i : ℝ)) =
          mgf id (μ i) ((t₀ + h) / (ε i : ℝ)) / mgf id (μ i) (t₀ / (ε i : ℝ)) := by
      rw [mgf, integral_tilted_mul_eq_mgf, mgf, mgf, ← integral_div]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [id_eq, smul_eq_mul]
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      congr 2; ring
    have hm1 : 0 < mgf id (μ i) ((t₀ + h) / (ε i : ℝ)) := mgf_pos hith
    have hm0 : 0 < mgf id (μ i) (t₀ / (ε i : ℝ)) := mgf_pos hit₀
    rw [cgf, hmgf_tilted, Real.log_div hm1.ne' hm0.ne']
    change (ε i : ℝ) * (cgf id (μ i) ((t₀ + h) / (ε i : ℝ)) - cgf id (μ i) (t₀ / (ε i : ℝ))) = _
    ring
  exact (hth.2.sub ht₀.2).congr' (hcgf_eq.mono fun _ eq ↦ eq.symm)

/-- **Esscher-tilt open-ball lower bound**: at any interior differentiability point `t₀ ∈ (a, b)`
with `x₀ = Λ'(t₀)`, every open ball around `x₀` satisfies the Gärtner–Ellis lower bound. -/
theorem le_liminf_mul_log_ball_of_hasDerivAt {ι : Type*} {l : Filter ι}
    {ε : ι → ℝ≥0} (hε_tendsto : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < (ε i : ℝ))
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {a b : EReal} {Λ : ℝ → ℝ}
    (htendsto : ∀ t : ℝ, a < (t : EReal) → (t : EReal) < b →
      (∀ᶠ i in l, t / (ε i : ℝ) ∈ integrableExpSet id (μ i)) ∧
      Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t)))
    {t₀ x₀ : ℝ} (ha₀ : a < (t₀ : EReal)) (hb₀ : (t₀ : EReal) < b)
    (hderiv : HasDerivAt Λ x₀ t₀) {δ : ℝ} (hδ : 0 < δ) :
    ((-(t₀ * x₀ - Λ t₀) : ℝ) : EReal) ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x₀ δ))) l := by
  let ν : ι → Measure ℝ := fun i ↦ (μ i).tilted ((t₀ / (ε i : ℝ)) * id ·)
  have ht₀ := htendsto t₀ ha₀ hb₀
  have hprob_ν : ∀ᶠ i in l, IsProbabilityMeasure (ν i) := by
    filter_upwards [ht₀.1] with i hit₀
    exact isProbabilityMeasure_tilted hit₀
  have h_ball_lower : ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ →
      ((-(t₀ * x₀ - Λ t₀ + |t₀| * δ') : ℝ) : EReal) ≤
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x₀ δ))) l := by
    intro δ' hδ'_pos hδ'_le
    have h_slope_tend : Tendsto (slope Λ t₀) (𝓝[≠] t₀) (𝓝 x₀) :=
      hasDerivAt_iff_tendsto_slope.mp hderiv
    have h_diff_pos : ∃ h_pos > 0, ((t₀ + h_pos : ℝ) : EReal) < b ∧
        (Λ (t₀ + h_pos) - Λ t₀) / h_pos < x₀ + δ' / 2 := by
      have h_add : Tendsto (fun h : ℝ ↦ slope Λ t₀ (t₀ + h)) (𝓝[>] 0) (𝓝 x₀) := by
        refine h_slope_tend.comp ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hcont : Continuous (fun h : ℝ ↦ t₀ + h) := continuous_const.add continuous_id
          simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with h hh
          simp [ne_of_gt hh]
      have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), (Λ (t₀ + h) - Λ t₀) / h < x₀ + δ' / 2 := by
        filter_upwards [h_add.eventually (gt_mem_nhds (by linarith : x₀ < x₀ + δ' / 2))] with h hh
        simpa [slope_def_field] using hh
      have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), ((t₀ + h : ℝ) : EReal) < b := by
        cases b with
        | bot => exact absurd hb₀ (by simp)
        | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
        | coe rb =>
          have hrb : t₀ < rb := EReal.coe_lt_coe_iff.mp hb₀
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hrb)] with h hh
          exact EReal.coe_lt_coe_iff.mpr (by linarith [hh.2])
      obtain ⟨h_pos, hh1, hh2, hh3⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
      exact ⟨h_pos, hh3, hh2, hh1⟩
    have h_diff_neg : ∃ h_neg < 0, a < ((t₀ + h_neg : ℝ) : EReal) ∧
        x₀ - δ' / 2 < (Λ (t₀ + h_neg) - Λ t₀) / h_neg := by
      have h_add : Tendsto (fun h : ℝ ↦ slope Λ t₀ (t₀ + h)) (𝓝[<] 0) (𝓝 x₀) := by
        refine h_slope_tend.comp ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hcont : Continuous (fun h : ℝ ↦ t₀ + h) := continuous_const.add continuous_id
          simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with h hh
          simp [ne_of_lt hh]
      have h1 : ∀ᶠ h in 𝓝[<] (0 : ℝ), x₀ - δ' / 2 < (Λ (t₀ + h) - Λ t₀) / h := by
        filter_upwards [h_add.eventually (lt_mem_nhds (by linarith : x₀ - δ' / 2 < x₀))] with h hh
        simpa [slope_def_field] using hh
      have h2 : ∀ᶠ h in 𝓝[<] (0 : ℝ), a < ((t₀ + h : ℝ) : EReal) := by
        cases a with
        | top => exact absurd ha₀ (by simp)
        | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
        | coe ra =>
          have hra : ra < t₀ := EReal.coe_lt_coe_iff.mp ha₀
          filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hra)] with h hh
          exact EReal.coe_lt_coe_iff.mpr (by linarith [hh.1])
      obtain ⟨h_neg, hh1, hh2, hh3⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
      exact ⟨h_neg, hh3, hh2, hh1⟩
    obtain ⟨h_pos, h_pos0, h_pos_b, h_pos_sl⟩ := h_diff_pos
    obtain ⟨h_neg, h_neg0, h_neg_a, h_neg_sl⟩ := h_diff_neg
    have h_pos_a : a < ((t₀ + h_pos : ℝ) : EReal) :=
      ha₀.trans (EReal.coe_lt_coe_iff.mpr (by linarith))
    have h_neg_b : ((t₀ + h_neg : ℝ) : EReal) < b :=
      (EReal.coe_lt_coe_iff.mpr (by linarith)).trans hb₀
    have h_tilt_pos := tilted_scaledCgf_tendsto hε_pos htendsto ha₀ hb₀ h_pos_a h_pos_b
    have h_tilt_neg := tilted_scaledCgf_tendsto hε_pos htendsto ha₀ hb₀ h_neg_a h_neg_b
    have h_right_decay : ∀ᶠ i in l,
        ν i (Ici (x₀ + δ')) ≤ ENNReal.ofReal (exp (-(h_pos * δ' / 4) / (ε i : ℝ))) := by
      have hmul_pos : Λ (t₀ + h_pos) - Λ t₀ < (x₀ + δ' / 2) * h_pos :=
        (div_lt_iff₀ h_pos0).mp h_pos_sl
      have hlim_pos := h_tilt_pos.2.eventually (gt_mem_nhds
        (by nlinarith : Λ (t₀ + h_pos) - Λ t₀ < h_pos * (x₀ + δ') - h_pos * δ' / 4))
      filter_upwards [hε_pos, hprob_ν, h_tilt_pos.1, hlim_pos] with i hiε _ hi_int h_cgf_lt
      have hch := measure_ge_le_exp_cgf (μ := ν i) (X := id) (t := h_pos / (ε i : ℝ))
        (x₀ + δ') (div_nonneg h_pos0.le hiε.le) hi_int
      rw [← ENNReal.ofReal_toReal (measure_ne_top (ν i) (Ici (x₀ + δ')))]
      refine ENNReal.ofReal_le_ofReal (hch.trans (exp_le_exp.mpr ?_))
      have h1 : -(h_pos / (ε i : ℝ)) * (x₀ + δ') + cgf id (ν i) (h_pos / (ε i : ℝ)) =
          -(h_pos * (x₀ + δ') - (ε i : ℝ) * cgf id (ν i) (h_pos / (ε i : ℝ))) / (ε i : ℝ) := by
        field_simp [hiε.ne']; ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith) hiε.le
    have h_left_decay : ∀ᶠ i in l,
        ν i (Iic (x₀ - δ')) ≤ ENNReal.ofReal (exp (-((-h_neg) * δ' / 4) / (ε i : ℝ))) := by
      have hmul_neg : Λ (t₀ + h_neg) - Λ t₀ < (x₀ - δ' / 2) * h_neg :=
        (lt_div_iff_of_neg h_neg0).mp h_neg_sl
      have hlim_neg := h_tilt_neg.2.eventually (gt_mem_nhds
        (by nlinarith : Λ (t₀ + h_neg) - Λ t₀ < h_neg * (x₀ - δ') - (-h_neg) * δ' / 4))
      filter_upwards [hε_pos, hprob_ν, h_tilt_neg.1, hlim_neg] with i hiε _ hi_int h_cgf_lt
      have hch := measure_le_le_exp_cgf (μ := ν i) (X := id) (t := h_neg / (ε i : ℝ))
        (x₀ - δ') (div_nonpos_of_nonpos_of_nonneg h_neg0.le hiε.le) hi_int
      rw [← ENNReal.ofReal_toReal (measure_ne_top (ν i) (Iic (x₀ - δ')))]
      refine ENNReal.ofReal_le_ofReal (hch.trans (exp_le_exp.mpr ?_))
      have h1 : -(h_neg / (ε i : ℝ)) * (x₀ - δ') + cgf id (ν i) (h_neg / (ε i : ℝ)) =
          -(h_neg * (x₀ - δ') - (ε i : ℝ) * cgf id (ν i) (h_neg / (ε i : ℝ))) / (ε i : ℝ) := by
        field_simp [hiε.ne']; ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith) hiε.le
    have hε_tendsto_coe : Tendsto (fun i ↦ (ε i : ℝ)) l (𝓝 0) :=
      NNReal.tendsto_coe.2 hε_tendsto
    have h_half : ∀ᶠ i in l, (1 / 2 : ℝ≥0∞) ≤ ν i (Metric.ball x₀ δ') := by
      have h_neg_div : ∀ c : ℝ, 0 < c → Tendsto (fun i ↦ -c / (ε i : ℝ)) l atBot := by
        intro c hc
        have ht_inv : Tendsto (fun i ↦ (ε i : ℝ)⁻¹) l atTop :=
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_tendsto_coe
            hε_pos).inv_tendsto_nhdsGT_zero
        simpa only [div_eq_mul_inv] using ht_inv.const_mul_atTop_of_neg (neg_neg_of_pos hc)
      have hlim1 : ∀ᶠ i in l, ENNReal.ofReal (exp (-(h_pos * δ' / 4) / (ε i : ℝ))) ≤ 1 / 4 := by
        have ht2 := (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_exp_atBot.comp (h_neg_div (h_pos * δ' / 4) (by positivity)))
        exact ht2.eventually (ge_mem_nhds (by norm_num : ENNReal.ofReal 0 < 1 / 4))
      have hlim2 : ∀ᶠ i in l,
          ENNReal.ofReal (exp (-((-h_neg) * δ' / 4) / (ε i : ℝ))) ≤ 1 / 4 := by
        have ht2 := (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_exp_atBot.comp (h_neg_div ((-h_neg) * δ' / 4)
            (div_pos (mul_pos (neg_pos.mpr h_neg0) hδ'_pos) (by norm_num))))
        exact ht2.eventually (ge_mem_nhds (by norm_num : ENNReal.ofReal 0 < 1 / 4))
      filter_upwards [hprob_ν, h_right_decay, h_left_decay, hlim1, hlim2] with i _ hr hl hr4 hl4
      have hcompl : (Metric.ball x₀ δ')ᶜ ⊆ Iic (x₀ - δ') ∪ Ici (x₀ + δ') := fun y hy ↦ by
        rw [mem_compl_iff, Metric.mem_ball, Real.dist_eq, not_lt, le_abs'] at hy
        rcases hy with h | h
        · exact Or.inl (mem_Iic.mpr (by linarith))
        · exact Or.inr (mem_Ici.mpr (by linarith))
      have hν_compl : ν i (Metric.ball x₀ δ')ᶜ ≤ 1 / 2 := by
        calc ν i (Metric.ball x₀ δ')ᶜ
            ≤ ν i (Iic (x₀ - δ') ∪ Ici (x₀ + δ')) := measure_mono hcompl
          _ ≤ ν i (Iic (x₀ - δ')) + ν i (Ici (x₀ + δ')) := measure_union_le _ _
          _ ≤ 1 / 4 + 1 / 4 := add_le_add (hl.trans hl4) (hr.trans hr4)
          _ = 1 / 2 := by
            have hsum : ((1 / 4 : ℝ≥0) : ℝ≥0∞) + ((1 / 4 : ℝ≥0) : ℝ≥0∞) =
                ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
              rw [← ENNReal.coe_add]
              congr 1
              norm_num
            simpa using hsum
      have hadd := measure_add_measure_compl (μ := ν i)
        (measurableSet_ball (x := x₀) (ε := δ'))
      rw [measure_univ] at hadd
      by_contra hlt
      rw [not_le] at hlt
      have : ν i (Metric.ball x₀ δ') + ν i (Metric.ball x₀ δ')ᶜ < 1 / 2 + 1 / 2 :=
        ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) hlt hν_compl
      rw [hadd, one_div, ENNReal.inv_two_add_inv_two] at this
      exact lt_irrefl 1 this
    refine le_of_forall_lt fun w hw ↦ ?_
    obtain ⟨γ, hγ_pos, hwγ⟩ :
        ∃ γ > 0, w < ((-(t₀ * x₀ - Λ t₀ + |t₀| * δ' + γ) : ℝ) : EReal) := by
      induction w using EReal.rec with
      | bot => exact ⟨1, zero_lt_one, EReal.bot_lt_coe _⟩
      | top => exact absurd hw not_top_lt
      | coe wr =>
        have hw' := EReal.coe_lt_coe_iff.mp hw
        exact ⟨(-(t₀ * x₀ - Λ t₀ + |t₀| * δ') - wr) / 2, by linarith,
          EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    refine hwγ.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
    have hcgf_near : ∀ᶠ i in l,
        (ε i : ℝ) * cgf id (μ i) (t₀ / (ε i : ℝ)) ≥ Λ t₀ - γ / 2 :=
      (ht₀.2.eventually (lt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
    have hlog_half : ∀ᶠ i in l, (ε i : ℝ) * Real.log (1 / 2) ≥ -γ / 2 :=
      (hε_tendsto_coe.mul_const (Real.log (1 / 2))).eventually (lt_mem_nhds (by linarith)) |>.mono
        fun _ h ↦ h.le
    filter_upwards [hε_pos, ht₀.1, hprob_ν, h_half, hcgf_near, hlog_half] with
        i hiε hit₀ _ hi_half hcgf_i hlog_i
    have hball_sub : Metric.ball x₀ δ' ⊆ Metric.ball x₀ δ := Metric.ball_subset_ball hδ'_le
    have hμ_ge : ENNReal.ofReal (exp (-((t₀ * x₀ - (ε i : ℝ) * cgf id (μ i) (t₀ / (ε i : ℝ)) +
        |t₀| * δ') / (ε i : ℝ)))) * (1 / 2) ≤ μ i (Metric.ball x₀ δ) := by
      let C_exp : ℝ := exp (((t₀ * x₀ + |t₀| * δ') / (ε i : ℝ)) - cgf id (μ i) (t₀ / (ε i : ℝ)))
      have h_ub : ν i (Metric.ball x₀ δ') ≤ ENNReal.ofReal C_exp * μ i (Metric.ball x₀ δ') := by
        change ((μ i).tilted ((t₀ / (ε i : ℝ)) * id ·)) (Metric.ball x₀ δ') ≤
          ENNReal.ofReal C_exp * μ i (Metric.ball x₀ δ')
        rw [tilted_mul_apply_cgf' (μ := μ i) (X := id) (t := t₀ / (ε i : ℝ))
          measurableSet_ball hit₀]
        calc ∫⁻ x in Metric.ball x₀ δ',
              ENNReal.ofReal (exp ((t₀ / (ε i : ℝ)) * id x - cgf id (μ i) (t₀ / (ε i : ℝ)))) ∂(μ i)
            ≤ ∫⁻ _ in Metric.ball x₀ δ', ENNReal.ofReal C_exp ∂(μ i) := by
              refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun x hx ↦ ?_)
              refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
              rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
              have hdiff : t₀ * (x - x₀) ≤ |t₀| * δ' :=
                (le_abs_self _).trans (by
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left (abs_lt.mpr hx).le (abs_nonneg t₀))
              have hdiv : (t₀ / (ε i : ℝ)) * x ≤ (t₀ * x₀ + |t₀| * δ') / (ε i : ℝ) := by
                have hmul : t₀ * x ≤ t₀ * x₀ + |t₀| * δ' := by linarith
                rw [div_mul_eq_mul_div]
                exact div_le_div_of_nonneg_right hmul hiε.le
              simp only [id_eq]
              linarith
          _ = ENNReal.ofReal C_exp * μ i (Metric.ball x₀ δ') := by
              rw [setLIntegral_const]
      have hC_inv : ENNReal.ofReal (exp (-((t₀ * x₀ - (ε i : ℝ) * cgf id (μ i) (t₀ / (ε i : ℝ)) +
          |t₀| * δ') / (ε i : ℝ)))) * ENNReal.ofReal C_exp = 1 := by
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← Real.exp_add]
        have harg : -((t₀ * x₀ - (ε i : ℝ) * cgf id (μ i) (t₀ / (ε i : ℝ)) +
            |t₀| * δ') / (ε i : ℝ)) +
            (((t₀ * x₀ + |t₀| * δ') / (ε i : ℝ)) - cgf id (μ i) (t₀ / (ε i : ℝ))) = 0 := by
          field_simp [hiε.ne']
          ring
        rw [harg, Real.exp_zero, ENNReal.ofReal_one]
      calc ENNReal.ofReal (exp (-((t₀ * x₀ - (ε i : ℝ) * cgf id (μ i) (t₀ / (ε i : ℝ)) +
              |t₀| * δ') / (ε i : ℝ)))) * (1 / 2)
          ≤ ENNReal.ofReal (exp (-((t₀ * x₀ - (ε i : ℝ) * cgf id (μ i) (t₀ / (ε i : ℝ)) +
              |t₀| * δ') / (ε i : ℝ)))) * ν i (Metric.ball x₀ δ') :=
            mul_le_mul_of_nonneg_left hi_half (by positivity)
        _ ≤ ENNReal.ofReal (exp (-((t₀ * x₀ - (ε i : ℝ) * cgf id (μ i) (t₀ / (ε i : ℝ)) +
              |t₀| * δ') / (ε i : ℝ)))) * (ENNReal.ofReal C_exp * μ i (Metric.ball x₀ δ')) :=
            mul_le_mul_of_nonneg_left h_ub (by positivity)
        _ = (ENNReal.ofReal (exp (-((t₀ * x₀ - (ε i : ℝ) * cgf id (μ i) (t₀ / (ε i : ℝ)) +
              |t₀| * δ') / (ε i : ℝ)))) * ENNReal.ofReal C_exp) * μ i (Metric.ball x₀ δ') := by
            ring
        _ = μ i (Metric.ball x₀ δ') := by rw [hC_inv, one_mul]
        _ ≤ μ i (Metric.ball x₀ δ) := measure_mono hball_sub
    have hlog_ge := ENNReal.log_monotone hμ_ge
    rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (exp_pos _), Real.log_exp,
      show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp [one_div, ENNReal.ofReal_inv_of_pos],
      ENNReal.log_ofReal_of_pos (by norm_num)] at hlog_ge
    have hmul_ge := mul_le_mul_of_nonneg_left hlog_ge (EReal.coe_nonneg.mpr hiε.le)
    refine le_trans ?_ hmul_ge
    rw [← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    have h_alg : (ε i : ℝ) * (-((t₀ * x₀ - (ε i : ℝ) * cgf id (μ i) (t₀ / (ε i : ℝ)) +
        |t₀| * δ') / (ε i : ℝ)) + Real.log (1 / 2)) =
        -(t₀ * x₀ - (ε i : ℝ) * cgf id (μ i) (t₀ / (ε i : ℝ)) + |t₀| * δ') +
          (ε i : ℝ) * Real.log (1 / 2) := by
      field_simp [hiε.ne']
    rw [h_alg]
    linarith
  refine EReal.ge_of_forall_gt_iff_ge.1 fun w_r hw ↦ ?_
  have hw' : w_r < -(t₀ * x₀ - Λ t₀) := EReal.coe_lt_coe_iff.mp hw
  let ε_d : ℝ := (-(t₀ * x₀ - Λ t₀) - w_r) / 2
  have hε_d : 0 < ε_d := by dsimp only [ε_d]; linarith
  let δ' : ℝ := min δ (ε_d / (|t₀| + 1))
  have hδ'_pos : 0 < δ' := lt_min hδ (div_pos hε_d (by positivity))
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have h_abs_le : |t₀| * δ' ≤ ε_d := by
    calc |t₀| * δ' ≤ |t₀| * (ε_d / (|t₀| + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
      _ ≤ (|t₀| + 1) * (ε_d / (|t₀| + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε_d := mul_div_cancel₀ _ (by positivity)
  have h_w_le : ((w_r : ℝ) : EReal) ≤ ((-(t₀ * x₀ - Λ t₀ + |t₀| * δ') : ℝ) : EReal) := by
    dsimp only [ε_d] at h_abs_le
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  exact h_w_le.trans (h_ball_lower δ' hδ'_pos hδ'_le)

/-- **One-Dimensional Gärtner–Ellis Theorem (`TauCeti.Probability.HasLDP`)**:
if scaled cumulant-generating functions converge on `(a, b)` containing `0` to a differentiable
limit `Λ`, and every point `x` with `legendreIntervalRate a b Λ x ≠ ⊤` is exposed as `deriv Λ t`
for some `t ∈ (a, b)`, then `(μ i)` satisfies `HasLDP l ε μ (legendreIntervalRate a b Λ)`. -/
theorem hasLDP_of_tendsto_scaledCgf {ι : Type*} {l : Filter ι} [l.NeBot]
    {ε : ι → ℝ≥0} (hε_tendsto : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < (ε i : ℝ))
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {a b : EReal} {Λ : ℝ → ℝ} (ha : a < 0) (hb : 0 < b)
    (htendsto : ∀ t : ℝ, a < (t : EReal) → (t : EReal) < b →
      (∀ᶠ i in l, t / (ε i : ℝ) ∈ integrableExpSet id (μ i)) ∧
      Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t)))
    (hdiff : ∀ t : ℝ, a < (t : EReal) → (t : EReal) < b → DifferentiableAt ℝ Λ t)
    (h_exposed : ∀ x : ℝ, legendreIntervalRate a b Λ x ≠ ∞ →
      ∃ t : ℝ, a < (t : EReal) ∧ (t : EReal) < b ∧ deriv Λ t = x) :
    HasLDP l ε μ (legendreIntervalRate a b Λ) := by
  have hconv : ConvexOn ℝ {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b} Λ :=
    convexOn_of_tendsto_scaledCgf hε_pos htendsto
  have hweak : HasWeakLDP l ε μ (legendreIntervalRate a b Λ) := by
    refine ⟨lowerSemicontinuous_legendreIntervalRate a b Λ, ?_, ?_⟩
    · intro G hG
      rw [EReal.neg_le, sInf_image, EReal.coe_ennreal_iInf]
      refine le_iInf fun x ↦ ?_
      rw [EReal.coe_ennreal_iInf]
      refine le_iInf fun hxG ↦ EReal.neg_le.mp ?_
      by_cases htop : legendreIntervalRate a b Λ x = ∞
      · rw [htop, EReal.coe_ennreal_top, EReal.neg_top]; exact bot_le
      obtain ⟨t₀, ha₀, hb₀, ht₀_eq⟩ := h_exposed x htop
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hG x hxG
      have hderiv : HasDerivAt Λ x t₀ := ht₀_eq ▸ (hdiff t₀ ha₀ hb₀).hasDerivAt
      have hrate : legendreIntervalRate a b Λ x = ENNReal.ofReal (t₀ * x - Λ t₀) :=
        legendreIntervalRate_eq_of_hasDerivAt hconv ha₀ hb₀ hderiv
      have hlim := le_liminf_mul_log_ball_of_hasDerivAt hε_tendsto hε_pos htendsto
        ha₀ hb₀ hderiv hδ
      have hmono : liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l ≤
          liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l :=
        liminf_le_liminf (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
          (ENNReal.log_monotone (measure_mono hball)) (by exact_mod_cast (ε i).2))
      have hrate_ge : -(legendreIntervalRate a b Λ x : EReal) ≤
          ((-(t₀ * x - Λ t₀) : ℝ) : EReal) := by
        rw [hrate, EReal.coe_ennreal_ofReal, ← EReal.coe_neg]
        exact EReal.coe_le_coe_iff.mpr (neg_le_neg (le_max_left _ _))
      exact hrate_ge.trans (hlim.trans hmono)
    · intro K hK
      exact limsup_mul_log_isCompact_le_of_tendsto_scaledCgf hε_tendsto hε_pos ha hb htendsto hK
  exact hweak.hasLDP_of_isExponentiallyTight hε_tendsto
    (isExponentiallyTight_of_tendsto_scaledCgf hε_tendsto hε_pos ha hb htendsto)

/-- **Positive-half-line Gärtner–Ellis specialization**: when `a = ⊥`, `b = (b₀ : EReal) > 0`
(or `b = ⊤`), `Λ t → -∞` as `t → -∞`, and `deriv Λ` surjects onto `Ioi 0` on `Iio b`, every
`x ≤ 0` has infinite rate and every `x > 0` is exposed, yielding `HasLDP`. -/
theorem hasLDP_of_tendsto_scaledCgf_nonneg {ι : Type*} {l : Filter ι} [l.NeBot]
    {ε : ι → ℝ≥0} (hε_tendsto : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < (ε i : ℝ))
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {b : EReal} {Λ : ℝ → ℝ} (hb : 0 < b)
    (htendsto : ∀ t : ℝ, (t : EReal) < b →
      (∀ᶠ i in l, t / (ε i : ℝ) ∈ integrableExpSet id (μ i)) ∧
      Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t)))
    (hdiff : ∀ t : ℝ, (t : EReal) < b → DifferentiableAt ℝ Λ t)
    (hbot : Tendsto Λ atBot atBot)
    (hsurj : ∀ x : ℝ, 0 < x → ∃ t : ℝ, (t : EReal) < b ∧ deriv Λ t = x) :
    HasLDP l ε μ (legendreIntervalRate ⊥ b Λ) := by
  have htendsto' : ∀ t : ℝ, ⊥ < (t : EReal) → (t : EReal) < b →
      (∀ᶠ i in l, t / (ε i : ℝ) ∈ integrableExpSet id (μ i)) ∧
      Tendsto (fun i ↦ (ε i : ℝ) * cgf id (μ i) (t / (ε i : ℝ))) l (𝓝 (Λ t)) :=
    fun t _ htb ↦ htendsto t htb
  refine hasLDP_of_tendsto_scaledCgf hε_tendsto hε_pos (EReal.bot_lt_coe 0) hb htendsto'
    (fun t _ htb ↦ hdiff t htb) fun x hfin ↦ ?_
  have hx_pos : 0 < x := by
    by_contra hx_le
    rw [not_lt] at hx_le
    apply hfin
    rw [eq_top_iff]
    refine le_of_forall_lt fun α hα ↦ ?_
    lift α to ℝ≥0 using hα.ne_top
    have h1 : ∀ᶠ s in atBot, Λ s ≤ -((α : ℝ) + 1) :=
      hbot.eventually (eventually_le_atBot (-((α : ℝ) + 1)))
    obtain ⟨s, hs_le, hs_neg⟩ := (h1.and (eventually_le_atBot (-1 : ℝ))).exists
    have hsb : (s : EReal) < b := (EReal.coe_lt_coe_iff.mpr (by linarith)).trans hb
    have hval : (α : ℝ) < s * x - Λ s := by
      have hsx : 0 ≤ s * x := mul_nonneg_of_nonpos_of_nonpos (by linarith) hx_le
      linarith
    have hpos_val : 0 < s * x - Λ s := lt_of_le_of_lt α.coe_nonneg hval
    refine lt_of_lt_of_le ?_ (le_legendreIntervalRate (EReal.bot_lt_coe s) hsb x)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos_val).mpr hval
  obtain ⟨t, htb, hdt⟩ := hsurj x hx_pos
  exact ⟨t, EReal.bot_lt_coe t, htb, hdt⟩

end LowerAndMain

/-! ### 4. Scaled Gaussian Positive Witness and Cauchy Heavy-Tail Negative Witness -/

section Witnesses

/-- **Positive witness**: scaled Gaussian laws `gaussianReal m (v * ε i)` (`v > 0`) satisfy
`HasLDP` with rate `ENNReal.ofReal ((x - m)^2 / (2 * v))`. -/
theorem hasLDP_scaledGaussian (m : ℝ) {v : ℝ≥0} (hv : 0 < v) {ι : Type*} {l : Filter ι}
    [l.NeBot] {ε : ι → ℝ≥0} (hε_tendsto : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < (ε i : ℝ)) :
    HasLDP l ε (fun i ↦ gaussianReal m (v * ε i))
      (fun x ↦ ENNReal.ofReal ((x - m) ^ 2 / (2 * (v : ℝ)))) := by
  let Λ : ℝ → ℝ := fun t ↦ m * t + (v : ℝ) * t ^ 2 / 2
  have hrate_eq : legendreIntervalRate ⊥ ⊤ Λ =
      fun x ↦ ENNReal.ofReal ((x - m) ^ 2 / (2 * (v : ℝ))) := by
    ext x
    refine le_antisymm ?_ ?_
    · rw [legendreIntervalRate_le_iff]
      intro t _ _
      refine ENNReal.ofReal_le_ofReal ?_
      have hv_pos : (0 : ℝ) < (v : ℝ) := hv
      have hsq : 0 ≤ ((v : ℝ) * t - (x - m)) ^ 2 / (2 * (v : ℝ)) := by positivity
      linarith [show (x - m) ^ 2 / (2 * (v : ℝ)) - (t * x - Λ t) =
        ((v : ℝ) * t - (x - m)) ^ 2 / (2 * (v : ℝ)) by dsimp [Λ]; field_simp [hv_pos.ne']; ring]
    · refine (le_legendreIntervalRate (EReal.bot_lt_coe ((x - m) / (v : ℝ)))
        (EReal.coe_lt_top _) x).trans_eq' ?_
      congr 1
      have hv_pos : (0 : ℝ) < (v : ℝ) := hv
      dsimp [Λ]
      field_simp [hv_pos.ne']
      ring
  rw [← hrate_eq]
  refine hasLDP_of_tendsto_scaledCgf hε_tendsto hε_pos (EReal.bot_lt_coe 0) (EReal.coe_lt_top 0)
    (fun t _ _ ↦ ?_) (fun t _ _ ↦ ?_) (fun x _ ↦ ?_)
  · refine ⟨Eventually.of_forall fun i ↦
        integrable_exp_mul_gaussianReal (μ := m) (v := v * ε i) _, ?_⟩
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hε_pos] with i hiε
    rw [cgf, mgf_id_gaussianReal, Real.log_exp]
    simp only [NNReal.coe_mul, Λ]
    field_simp [hiε.ne']
  · dsimp [Λ]
    fun_prop
  · refine ⟨(x - m) / (v : ℝ), EReal.bot_lt_coe _, EReal.coe_lt_top _, ?_⟩
    have hder : HasDerivAt Λ (m + (v : ℝ) * ((x - m) / (v : ℝ))) ((x - m) / (v : ℝ)) := by
      have h1 := ((hasDerivAt_id ((x - m) / (v : ℝ))).const_mul m)
      have h2 := ((hasDerivAt_pow 2 ((x - m) / (v : ℝ))).const_mul ((v : ℝ) / 2))
      convert h1.add h2 using 1
      · ext t; dsimp [Λ]; ring
      · ring
    have hv_pos : (0 : ℝ) < (v : ℝ) := hv
    rw [hder.deriv]
    field_simp [hv_pos.ne']
    ring

/-- **Negative separation witness**: for `cauchyMeasure 0 1`, no nonzero `t` lies in the
exponential-integrability domain, so Gärtner–Ellis interior exponential moment hypotheses fail. -/
theorem not_mem_integrableExpSet_cauchy_ne_zero {t : ℝ} (ht : t ≠ 0) :
    t ∉ integrableExpSet id (cauchyMeasure 0 1) := by
  rw [TauCeti.Probability.integrableExpSet_id_cauchyMeasure 0 one_ne_zero]
  exact ht

end Witnesses

end ProbabilityTheory

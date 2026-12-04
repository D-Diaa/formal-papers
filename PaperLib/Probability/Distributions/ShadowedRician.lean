/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.Analytic.Binomial
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# The Shadowed-Rician Fading Distribution

This module develops the three-parameter Shadowed-Rician power distribution
`ProbabilityTheory.shadowedRicianMeasure m c Ω` on `ℝ` (Abdi, Lau, Alouini, and Kaveh 2003),
modeling the squared envelope $|h|^2$ of a line-of-sight (LOS) Nakagami-$m$ shadowed link with
scattered half-power parameter $c > 0$ (average scattered power $2c$), Nakagami fading severity
$m > 0$, and average LOS power $\Omega \ge 0$.

For $m > 0$, $c > 0$, $\Omega \ge 0$, and $x > 0$, the Lebesgue density is
$$f_{\mathrm{SR}}(m, c, \Omega; x)
  = \alpha e^{-\beta x} {}_1F_1(m; 1; \delta x),$$
where $\alpha = \frac{(2cm)^m}{2c(2cm + \Omega)^m}$, $\beta = \frac{1}{2c}$, and
$\delta = \frac{\Omega}{2c(2cm + \Omega)}$. Nonvalid parameter triples ($m \le 0$, $c \le 0$,
or $\Omega < 0$) yield the zero measure.

## Main declarations

* `ProbabilityTheory.shadowedRicianAlpha`, `ProbabilityTheory.shadowedRicianBeta`,
  `ProbabilityTheory.shadowedRicianDelta`, `ProbabilityTheory.shadowedRicianPDFReal`,
  `ProbabilityTheory.shadowedRicianPDF`, `ProbabilityTheory.shadowedRicianMeasure`:
  canonical parameters, densities, and Borel measure, with `_def` unfolding lemmas and
  `@[simp, grind =]` specializations.
* `ProbabilityTheory.hasSum_re_kummerM_one`, `ProbabilityTheory.one_le_re_kummerM_one_of_nonneg`,
  `ProbabilityTheory.measurable_shadowedRicianPDFReal`,
  `ProbabilityTheory.continuousOn_shadowedRicianPDFReal_Ioi`,
  `ProbabilityTheory.ae_pos_shadowedRicianMeasure`: Kummer series, regularity, and support.
* `ProbabilityTheory.setLIntegral_exp_neg_mul_re_kummerM_one_Ioi`,
  `ProbabilityTheory.lintegral_shadowedRicianPDF_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_shadowedRicianMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_shadowedRicianMeasure_iff`,
  `ProbabilityTheory.shadowedRicianProbabilityMeasure`,
  `ProbabilityTheory.integrable_shadowedRicianPDFReal`,
  `ProbabilityTheory.integral_shadowedRicianPDFReal`,
  `ProbabilityTheory.integrable_shadowedRicianMeasure_iff`,
  `ProbabilityTheory.integral_shadowedRicianMeasure_eq`: Tonelli probability normalization and
  density transfer.
* `ProbabilityTheory.shadowedRicianMeasure_eq_expMeasure_of_los_zero`,
  `ProbabilityTheory.shadowedRicianMeasure_one`,
  `ProbabilityTheory.not_isProbabilityMeasure_shadowedRicianMeasure_zero`: exact reductions to
  `ProbabilityTheory.expMeasure` at $\Omega = 0$ and $m = 1$, and boundary sharpness witness.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal Nat NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

/-! ### 1. Parameters, densities, and measure interface -/

/-- Pre-factor $\alpha(m, c, \Omega) = (2 c m)^m / (2 c (2 c m + \Omega)^m)$ of the
Shadowed-Rician power distribution. -/
@[expose] def shadowedRicianAlpha (m c Ω : ℝ) : ℝ :=
  (2 * c * m) ^ m / (2 * c * (2 * c * m + Ω) ^ m)

/-- Unfolding lemma for `ProbabilityTheory.shadowedRicianAlpha`. -/
theorem shadowedRicianAlpha_def (m c Ω : ℝ) :
    shadowedRicianAlpha m c Ω = (2 * c * m) ^ m / (2 * c * (2 * c * m + Ω) ^ m) := rfl

/-- Scattered inverse-scale parameter $\beta(c) = (2 c)^{-1}$ of the Shadowed-Rician power
distribution. -/
@[expose] def shadowedRicianBeta (c : ℝ) : ℝ := (2 * c)⁻¹

/-- Unfolding lemma for `ProbabilityTheory.shadowedRicianBeta`. -/
theorem shadowedRicianBeta_def (c : ℝ) : shadowedRicianBeta c = (2 * c)⁻¹ := rfl

/-- Kummer scale parameter $\delta(m, c, \Omega) = \Omega / (2 c (2 c m + \Omega))$ of the
Shadowed-Rician power distribution. -/
@[expose] def shadowedRicianDelta (m c Ω : ℝ) : ℝ :=
  Ω / (2 * c * (2 * c * m + Ω))

/-- Unfolding lemma for `ProbabilityTheory.shadowedRicianDelta`. -/
theorem shadowedRicianDelta_def (m c Ω : ℝ) :
    shadowedRicianDelta m c Ω = Ω / (2 * c * (2 * c * m + Ω)) := rfl

/-- Real-valued Shadowed-Rician power density function, vanishing outside
`0 < m ∧ 0 < c ∧ 0 ≤ Ω ∧ 0 < x`. -/
@[expose] def shadowedRicianPDFReal (m c Ω x : ℝ) : ℝ :=
  if 0 < m ∧ 0 < c ∧ 0 ≤ Ω ∧ 0 < x then
    shadowedRicianAlpha m c Ω * Real.exp (-shadowedRicianBeta c * x) *
      (Complex.kummerM (m : ℂ) 1 ((shadowedRicianDelta m c Ω * x : ℝ) : ℂ)).re
  else 0

/-- Unfolding lemma for `ProbabilityTheory.shadowedRicianPDFReal`. -/
theorem shadowedRicianPDFReal_def (m c Ω x : ℝ) :
    shadowedRicianPDFReal m c Ω x =
      if 0 < m ∧ 0 < c ∧ 0 ≤ Ω ∧ 0 < x then
        shadowedRicianAlpha m c Ω * Real.exp (-shadowedRicianBeta c * x) *
          (Complex.kummerM (m : ℂ) 1 ((shadowedRicianDelta m c Ω * x : ℝ) : ℂ)).re
      else 0 := rfl

/-- `ℝ≥0∞`-valued Shadowed-Rician power density. -/
@[expose] def shadowedRicianPDF (m c Ω x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (shadowedRicianPDFReal m c Ω x)

/-- Unfolding lemma for `ProbabilityTheory.shadowedRicianPDF`. -/
theorem shadowedRicianPDF_def (m c Ω x : ℝ) :
    shadowedRicianPDF m c Ω x = ENNReal.ofReal (shadowedRicianPDFReal m c Ω x) := rfl

/-- Shadowed-Rician power Borel measure on `ℝ` with parameters `(m, c, Ω)`. Invalid parameters
yield the zero measure. -/
@[expose] def shadowedRicianMeasure (m c Ω : ℝ) : Measure ℝ :=
  volume.withDensity (shadowedRicianPDF m c Ω)

/-- Unfolding lemma for `ProbabilityTheory.shadowedRicianMeasure`. -/
theorem shadowedRicianMeasure_def (m c Ω : ℝ) :
    shadowedRicianMeasure m c Ω = volume.withDensity (shadowedRicianPDF m c Ω) := rfl

/-- Strict positivity of `shadowedRicianAlpha m c Ω` for `0 < m`, `0 < c`, `0 ≤ Ω`. -/
theorem shadowedRicianAlpha_pos {m c Ω : ℝ} (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) :
    0 < shadowedRicianAlpha m c Ω := by
  rw [shadowedRicianAlpha_def]
  have h1 : 0 < 2 * c * m := by positivity
  have h2 : 0 < 2 * c * m + Ω := by positivity
  positivity

/-- Strict positivity of `shadowedRicianBeta c` for `0 < c`. -/
theorem shadowedRicianBeta_pos {c : ℝ} (hc : 0 < c) : 0 < shadowedRicianBeta c := by
  rw [shadowedRicianBeta_def]
  positivity

/-- Nonnegativity of `shadowedRicianDelta m c Ω` for `0 < m`, `0 < c`, `0 ≤ Ω`. -/
theorem shadowedRicianDelta_nonneg {m c Ω : ℝ} (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) :
    0 ≤ shadowedRicianDelta m c Ω := by
  rw [shadowedRicianDelta_def]
  have h1 : 0 < 2 * c * m + Ω := by positivity
  positivity

/-- Strict positivity of `shadowedRicianDelta m c Ω` when `0 < Ω`. -/
theorem shadowedRicianDelta_pos {m c Ω : ℝ} (hm : 0 < m) (hc : 0 < c) (hΩ : 0 < Ω) :
    0 < shadowedRicianDelta m c Ω := by
  rw [shadowedRicianDelta_def]
  positivity

/-- Exact formula `β - δ = m / (2 * c * m + Ω)` for `0 < m`, `0 < c`, `0 ≤ Ω`. -/
theorem shadowedRicianBeta_sub_shadowedRicianDelta {m c Ω : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) :
    shadowedRicianBeta c - shadowedRicianDelta m c Ω = m / (2 * c * m + Ω) := by
  rw [shadowedRicianBeta_def, shadowedRicianDelta_def]
  have hc0 : c ≠ 0 := hc.ne'
  have hden : 2 * c * m + Ω ≠ 0 := (by positivity : 0 < 2 * c * m + Ω).ne'
  field_simp [hc0, hden]
  ring

/-- Strict positivity `0 < β - δ` for `0 < m`, `0 < c`, `0 ≤ Ω`. -/
theorem shadowedRicianBeta_sub_shadowedRicianDelta_pos {m c Ω : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) :
    0 < shadowedRicianBeta c - shadowedRicianDelta m c Ω := by
  rw [shadowedRicianBeta_sub_shadowedRicianDelta hm hc hΩ]
  positivity

/-- Ordering `δ < β` for `0 < m`, `0 < c`, `0 ≤ Ω`. -/
theorem shadowedRicianDelta_lt_shadowedRicianBeta {m c Ω : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) :
    shadowedRicianDelta m c Ω < shadowedRicianBeta c :=
  sub_pos.mp (shadowedRicianBeta_sub_shadowedRicianDelta_pos hm hc hΩ)

/-- Exact ratio `δ / β = Ω / (2 * c * m + Ω)`. -/
theorem shadowedRicianDelta_div_shadowedRicianBeta {m c Ω : ℝ} (hc : 0 < c) :
    shadowedRicianDelta m c Ω / shadowedRicianBeta c = Ω / (2 * c * m + Ω) := by
  rw [shadowedRicianDelta_def, shadowedRicianBeta_def]
  have hc0 : c ≠ 0 := hc.ne'
  field_simp [hc0]

/-- Normalization algebraic relation `α / β = (1 - δ / β) ^ m`. -/
theorem shadowedRicianAlpha_div_shadowedRicianBeta {m c Ω : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) :
    shadowedRicianAlpha m c Ω / shadowedRicianBeta c =
      (1 - shadowedRicianDelta m c Ω / shadowedRicianBeta c) ^ m := by
  have h2cm : 0 < 2 * c * m := by positivity
  have hden : 0 < 2 * c * m + Ω := by positivity
  have h1 : 1 - shadowedRicianDelta m c Ω / shadowedRicianBeta c =
      (2 * c * m) / (2 * c * m + Ω) := by
    rw [shadowedRicianDelta_div_shadowedRicianBeta hc]
    field_simp [hden.ne']
    ring
  rw [h1, Real.div_rpow h2cm.le hden.le, shadowedRicianAlpha_def, shadowedRicianBeta_def]
  have hc0 : c ≠ 0 := hc.ne'
  field_simp [hc0]

/-- Special value `shadowedRicianDelta m c 0 = 0`. -/
@[simp, grind =]
theorem shadowedRicianDelta_zero (m c : ℝ) : shadowedRicianDelta m c 0 = 0 := by
  simp [shadowedRicianDelta_def]

/-- Special value `shadowedRicianAlpha m c 0 = shadowedRicianBeta c` for `0 < m`, `0 < c`. -/
theorem shadowedRicianAlpha_zero {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    shadowedRicianAlpha m c 0 = shadowedRicianBeta c := by
  rw [shadowedRicianAlpha_def, shadowedRicianBeta_def, add_zero]
  have hpos : (2 * c * m) ^ m ≠ 0 := (Real.rpow_pos_of_pos (by positivity) m).ne'
  have hc0 : c ≠ 0 := hc.ne'
  field_simp [hc0, hpos]

/-- Special value `shadowedRicianAlpha 1 c Ω = (2 * c + Ω)⁻¹` for `0 < c`, `0 ≤ Ω`. -/
theorem shadowedRicianAlpha_one {c Ω : ℝ} (hc : 0 < c) (hΩ : 0 ≤ Ω) :
    shadowedRicianAlpha 1 c Ω = (2 * c + Ω)⁻¹ := by
  rw [shadowedRicianAlpha_def, mul_one, Real.rpow_one, Real.rpow_one]
  have hc0 : c ≠ 0 := hc.ne'
  have hden : 2 * c + Ω ≠ 0 := (by positivity : 0 < 2 * c + Ω).ne'
  field_simp [hc0, hden]

/-- Special value `β c - δ 1 c Ω = (2 * c + Ω)⁻¹` for `0 < c`, `0 ≤ Ω`. -/
theorem shadowedRicianBeta_sub_shadowedRicianDelta_one {c Ω : ℝ} (hc : 0 < c) (hΩ : 0 ≤ Ω) :
    shadowedRicianBeta c - shadowedRicianDelta 1 c Ω = (2 * c + Ω)⁻¹ := by
  rw [shadowedRicianBeta_sub_shadowedRicianDelta one_pos hc hΩ, mul_one, one_div]

/-- Explicit formula for `shadowedRicianPDFReal` on the valid positive domain. -/
@[simp, grind =]
theorem shadowedRicianPDFReal_of_pos {m c Ω x : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) (hx : 0 < x) :
    shadowedRicianPDFReal m c Ω x =
      shadowedRicianAlpha m c Ω * Real.exp (-shadowedRicianBeta c * x) *
        (Complex.kummerM (m : ℂ) 1 ((shadowedRicianDelta m c Ω * x : ℝ) : ℂ)).re := by
  simp [shadowedRicianPDFReal, hm, hc, hΩ, hx]

/-- `shadowedRicianPDFReal` vanishes on `(-∞, 0]`. -/
@[simp, grind =]
theorem shadowedRicianPDFReal_of_nonpos {m c Ω x : ℝ} (hx : x ≤ 0) :
    shadowedRicianPDFReal m c Ω x = 0 := by
  simp [shadowedRicianPDFReal, not_lt.mpr hx]

/-- `shadowedRicianPDFReal` vanishes for invalid parameter triples. -/
@[simp, grind =]
theorem shadowedRicianPDFReal_of_not_pos {m c Ω : ℝ}
    (h : ¬ (0 < m ∧ 0 < c ∧ 0 ≤ Ω)) (x : ℝ) :
    shadowedRicianPDFReal m c Ω x = 0 :=
  ite_eq_right_iff.mpr fun hx ↦ False.elim (h ⟨hx.1, hx.2.1, hx.2.2.1⟩)

/-- Explicit formula for `shadowedRicianPDF` on the valid positive domain. -/
@[simp]
theorem shadowedRicianPDF_of_pos {m c Ω x : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) (hx : 0 < x) :
    shadowedRicianPDF m c Ω x =
      ENNReal.ofReal (shadowedRicianAlpha m c Ω * Real.exp (-shadowedRicianBeta c * x) *
        (Complex.kummerM (m : ℂ) 1 ((shadowedRicianDelta m c Ω * x : ℝ) : ℂ)).re) := by
  rw [shadowedRicianPDF_def, shadowedRicianPDFReal_of_pos hm hc hΩ hx]

/-- `shadowedRicianPDF` vanishes on `(-∞, 0]`. -/
@[simp, grind =]
theorem shadowedRicianPDF_of_nonpos {m c Ω x : ℝ} (hx : x ≤ 0) :
    shadowedRicianPDF m c Ω x = 0 := by
  rw [shadowedRicianPDF_def, shadowedRicianPDFReal_of_nonpos hx, ENNReal.ofReal_zero]

/-- `shadowedRicianPDF` vanishes for invalid parameter triples. -/
@[simp, grind =]
theorem shadowedRicianPDF_of_not_pos {m c Ω : ℝ}
    (h : ¬ (0 < m ∧ 0 < c ∧ 0 ≤ Ω)) (x : ℝ) :
    shadowedRicianPDF m c Ω x = 0 := by
  rw [shadowedRicianPDF_def, shadowedRicianPDFReal_of_not_pos h x, ENNReal.ofReal_zero]

/-- When `(m, c, Ω)` is invalid, `shadowedRicianMeasure m c Ω` is the zero measure. -/
@[simp, grind =]
theorem shadowedRicianMeasure_of_not_pos {m c Ω : ℝ}
    (h : ¬ (0 < m ∧ 0 < c ∧ 0 ≤ Ω)) :
    shadowedRicianMeasure m c Ω = 0 := by
  have hpdf : shadowedRicianPDF m c Ω = 0 := funext fun x ↦ shadowedRicianPDF_of_not_pos h x
  rw [shadowedRicianMeasure_def, hpdf, withDensity_zero]

private lemma ascPochhammer_cast_real_eq_complex (n : ℕ) (m : ℝ) :
    (((ascPochhammer ℝ n).eval m : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (m : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma one_add_nat_ne_zero_complex (n : ℕ) : (1 : ℂ) + n ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Real convergent series expansion of `(Complex.kummerM (m : ℂ) 1 (t : ℂ)).re` for real
`m, t : ℝ`. -/
theorem hasSum_re_kummerM_one (m t : ℝ) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval m / ((n.factorial : ℝ) ^ 2) * t ^ n)
      (Complex.kummerM (m : ℂ) 1 (t : ℂ)).re := by
  have hC := Complex.hasSum_kummerM (m : ℂ) one_add_nat_ne_zero_complex (t : ℂ)
  have hre := Complex.reCLM.hasSum hC
  refine hre.congr_fun fun n ↦ ?_
  dsimp only [Complex.reCLM_apply]
  have heq :
      (ascPochhammer ℂ n).eval (m : ℂ) / ((ascPochhammer ℂ n).eval 1 * (n.factorial : ℂ)) *
          (t : ℂ) ^ n =
        (((ascPochhammer ℝ n).eval m / ((n.factorial : ℝ) ^ 2) * t ^ n : ℝ) : ℂ) := by
    rw [ascPochhammer_eval_one, ← ascPochhammer_cast_real_eq_complex]
    push_cast
    ring
  rw [heq, Complex.ofReal_re]

/-- For `0 < m` and `0 ≤ t`, every term in Kummer's `₁F₁(m; 1; t)` series is nonnegative and
`(Complex.kummerM (m : ℂ) 1 (t : ℂ)).re ≥ 1`. -/
theorem one_le_re_kummerM_one_of_nonneg {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) :
    1 ≤ (Complex.kummerM (m : ℂ) 1 (t : ℂ)).re := by
  have hsum := hasSum_re_kummerM_one m t
  have hnn : ∀ n : ℕ, 0 ≤ (ascPochhammer ℝ n).eval m / ((n.factorial : ℝ) ^ 2) * t ^ n :=
    fun n ↦ by
      have hpoch := ascPochhammer_pos n m hm
      positivity
  have h0 : (1 : ℝ) = (ascPochhammer ℝ 0).eval m / (((0 : ℕ).factorial : ℝ) ^ 2) * t ^ 0 := by
    simp
  rw [h0]
  exact le_hasSum hsum 0 fun n _ ↦ hnn n

/-- Strict positivity of `shadowedRicianPDFReal` on `(0, ∞)` for valid parameters. -/
theorem shadowedRicianPDFReal_pos {m c Ω x : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) (hx : 0 < x) :
    0 < shadowedRicianPDFReal m c Ω x := by
  rw [shadowedRicianPDFReal_of_pos hm hc hΩ hx]
  have hα := shadowedRicianAlpha_pos hm hc hΩ
  have hδ := shadowedRicianDelta_nonneg hm hc hΩ
  have hk := one_le_re_kummerM_one_of_nonneg hm (mul_nonneg hδ hx.le)
  positivity

/-- Nonnegativity of `shadowedRicianPDFReal` everywhere on `ℝ`. -/
theorem shadowedRicianPDFReal_nonneg (m c Ω x : ℝ) : 0 ≤ shadowedRicianPDFReal m c Ω x := by
  by_cases h : 0 < m ∧ 0 < c ∧ 0 ≤ Ω ∧ 0 < x
  · exact (shadowedRicianPDFReal_pos h.1 h.2.1 h.2.2.1 h.2.2.2).le
  · simp [shadowedRicianPDFReal, h]

/-- At valid parameters, `0 < shadowedRicianPDFReal m c Ω x` holds iff `0 < x`. -/
theorem shadowedRicianPDFReal_pos_iff {m c Ω x : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) :
    0 < shadowedRicianPDFReal m c Ω x ↔ 0 < x :=
  ⟨fun h ↦ not_le.mp fun hx ↦ (shadowedRicianPDFReal_of_nonpos hx ▸ h).false,
    shadowedRicianPDFReal_pos hm hc hΩ⟩

/-- Converting `shadowedRicianPDF` back to `ℝ` recovers `shadowedRicianPDFReal`. -/
@[simp, grind =]
theorem toReal_shadowedRicianPDF (m c Ω x : ℝ) :
    (shadowedRicianPDF m c Ω x).toReal = shadowedRicianPDFReal m c Ω x :=
  ENNReal.toReal_ofReal (shadowedRicianPDFReal_nonneg m c Ω x)

private lemma continuous_re_kummerM_one (m a : ℝ) :
    Continuous fun x : ℝ ↦ (Complex.kummerM (m : ℂ) 1 ((a * x : ℝ) : ℂ)).re := by
  have han : AnalyticOnNhd ℂ (Complex.kummerM (m : ℂ) 1) Set.univ :=
    Complex.analyticOnNhd_kummerM (m : ℂ) one_add_nat_ne_zero_complex
  have hC : Continuous (Complex.kummerM (m : ℂ) 1) :=
    continuous_iff_continuousAt.mpr fun z ↦ (han z trivial).continuousAt
  exact Complex.continuous_re.comp <|
    hC.comp <| Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)

/-- Borel measurability of `shadowedRicianPDFReal m c Ω`. -/
@[fun_prop]
theorem measurable_shadowedRicianPDFReal (m c Ω : ℝ) :
    Measurable (shadowedRicianPDFReal m c Ω) := by
  by_cases h : 0 < m ∧ 0 < c ∧ 0 ≤ Ω
  · have hfn : shadowedRicianPDFReal m c Ω =
        fun x ↦ if 0 < x then
          shadowedRicianAlpha m c Ω * Real.exp (-shadowedRicianBeta c * x) *
            (Complex.kummerM (m : ℂ) 1 ((shadowedRicianDelta m c Ω * x : ℝ) : ℂ)).re
        else 0 := by
      ext x
      simp [shadowedRicianPDFReal_def, h]
    rw [hfn]
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
    exact ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).mul
      (continuous_re_kummerM_one m (shadowedRicianDelta m c Ω))).measurable
  · have hfn : shadowedRicianPDFReal m c Ω = 0 :=
      funext fun x ↦ shadowedRicianPDFReal_of_not_pos h x
    rw [hfn]
    exact measurable_const

/-- Borel measurability of `shadowedRicianPDF m c Ω`. -/
@[fun_prop]
theorem measurable_shadowedRicianPDF (m c Ω : ℝ) :
    Measurable (shadowedRicianPDF m c Ω) :=
  (measurable_shadowedRicianPDFReal m c Ω).ennreal_ofReal

/-- Continuity of `shadowedRicianPDFReal m c Ω` on `(0, ∞)`. -/
theorem continuousOn_shadowedRicianPDFReal_Ioi (m c Ω : ℝ) :
    ContinuousOn (shadowedRicianPDFReal m c Ω) (Set.Ioi 0) := by
  by_cases h : 0 < m ∧ 0 < c ∧ 0 ≤ Ω
  · have hcont : Continuous fun x : ℝ ↦
        shadowedRicianAlpha m c Ω * Real.exp (-shadowedRicianBeta c * x) *
          (Complex.kummerM (m : ℂ) 1 ((shadowedRicianDelta m c Ω * x : ℝ) : ℂ)).re :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).mul
        (continuous_re_kummerM_one m (shadowedRicianDelta m c Ω))
    refine hcont.continuousOn.congr fun x (hx : 0 < x) ↦ ?_
    exact shadowedRicianPDFReal_of_pos h.1 h.2.1 h.2.2 hx
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun x _ ↦ ?_
    exact shadowedRicianPDFReal_of_not_pos h x

/-- Every `shadowedRicianMeasure m c Ω` is `SigmaFinite`. -/
instance instSigmaFiniteShadowedRicianMeasure (m c Ω : ℝ) :
    SigmaFinite (shadowedRicianMeasure m c Ω) := by
  rw [shadowedRicianMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top' fun x ↦ by simp [shadowedRicianPDF_def]

/-- Every singleton has zero `shadowedRicianMeasure m c Ω`. -/
instance instNullSingletonClassShadowedRicianMeasure (m c Ω : ℝ) :
    NullSingletonClass (shadowedRicianMeasure m c Ω) := by
  rw [shadowedRicianMeasure_def]
  infer_instance

/-- `shadowedRicianMeasure m c Ω` assigns zero mass to `(-∞, 0]`. -/
@[simp]
theorem shadowedRicianMeasure_Iic_zero (m c Ω : ℝ) :
    shadowedRicianMeasure m c Ω (Set.Iic 0) = 0 := by
  rw [shadowedRicianMeasure_def, withDensity_apply _ measurableSet_Iic]
  refine setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ ?_
  exact shadowedRicianPDF_of_nonpos hx

/-- A random variable distributed according to `shadowedRicianMeasure m c Ω` is almost surely
strictly positive. -/
theorem ae_pos_shadowedRicianMeasure (m c Ω : ℝ) :
    ∀ᵐ x ∂shadowedRicianMeasure m c Ω, 0 < x := by
  rw [ae_iff]
  simp [Set.Iic_def, not_lt]

/-! ### 2. Tonelli normalization, probability measure, and exponential cases -/

private lemma Ring_choose_eq_ascPochhammer_div_factorial (m : ℝ) (n : ℕ) :
    Ring.choose (m + (n : ℝ) - 1) n = (ascPochhammer ℝ n).eval m / (n.factorial : ℝ) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer m n
  rw [nsmul_eq_mul, Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← h]
  field_simp [hn]

private lemma integral_Ioi_pow_mul_exp_neg_mul (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-r * x) = (n.factorial : ℝ) / r ^ (n + 1) := by
  have hcongr : Set.EqOn (fun x : ℝ ↦ x ^ n * Real.exp (-r * x))
      (fun x : ℝ ↦ x ^ (((n : ℝ) + 1) - 1) * Real.exp (-(r * x))) (Set.Ioi 0) := by
    intro x _
    dsimp only
    rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by positivity : (0 : ℝ) < (n : ℝ) + 1) hr,
    Real.Gamma_nat_eq_factorial, Real.rpow_neg hr.le,
    show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, inv_mul_eq_div]

private lemma hasSum_binomial_inv_rpow {m y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval m / (n.factorial : ℝ) * y ^ n)
      (1 / (1 - y) ^ m) := by
  have hpow := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero m
  have hball : y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hy0,
      ENNReal.ofReal_lt_one]
    exact hy1
  have hsum : HasSum (fun n : ℕ ↦ y ^ n * Ring.choose (m + (n : ℝ) - 1) n)
      (1 / (1 - y) ^ m) := by
    simpa using hpow.hasSum hball
  refine hsum.congr_fun fun n ↦ ?_
  rw [Ring_choose_eq_ascPochhammer_div_factorial, mul_comm]

/-- Core Tonelli-binomial evaluation for Kummer's confluent hypergeometric kernel on `(0, ∞)`:
for `0 < m`, `0 < r`, and `0 ≤ δ < r`,
`∫⁻ x in Ioi 0, ofReal (exp (-r * x) * (kummerM m 1 (δ * x)).re) = ofReal (r^(m-1) / (r - δ)^m)`.
-/
theorem setLIntegral_exp_neg_mul_re_kummerM_one_Ioi {m r δ : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hδ : 0 ≤ δ) (hδr : δ < r) :
    ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-r * x) *
          (Complex.kummerM (m : ℂ) 1 ((δ * x : ℝ) : ℂ)).re) =
      ENNReal.ofReal (r ^ (m - 1) / (r - δ) ^ m) := by
  let t : ℕ → ℝ → ℝ := fun n x ↦
    ((ascPochhammer ℝ n).eval m / ((n.factorial : ℝ) ^ 2) * δ ^ n) * (x ^ n * Real.exp (-r * x))
  have ht_nn : ∀ n : ℕ, ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ t n x := fun n x (hx : 0 < x) ↦ by
    have hpoch := ascPochhammer_pos n m hm
    dsimp only [t]
    positivity
  have hcongr_int :
      Set.EqOn
        (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-r * x) *
          (Complex.kummerM (m : ℂ) 1 ((δ * x : ℝ) : ℂ)).re))
        (fun x : ℝ ↦ ∑' n : ℕ, ENNReal.ofReal (t n x))
        (Set.Ioi 0) := by
    intro x hx
    dsimp only
    have hsum_real : HasSum (fun n : ℕ ↦ t n x)
        (Real.exp (-r * x) * (Complex.kummerM (m : ℂ) 1 ((δ * x : ℝ) : ℂ)).re) := by
      refine ((hasSum_re_kummerM_one m (δ * x)).mul_left (Real.exp (-r * x))).congr_fun fun n ↦ ?_
      dsimp only [t]
      rw [mul_pow]
      ring
    rw [← hsum_real.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ ht_nn n x hx)
      hsum_real.summable]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_int]
  have ht_meas : ∀ n : ℕ, Measurable (fun x : ℝ ↦ ENNReal.ofReal (t n x)) := fun n ↦ by
    dsimp only [t]
    fun_prop
  rw [lintegral_tsum (fun n ↦ (ht_meas n).aemeasurable)]
  have hterm : ∀ n : ℕ,
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (t n x) =
        ENNReal.ofReal ((ascPochhammer ℝ n).eval m / (n.factorial : ℝ) * (δ / r) ^ n / r) := by
    intro n
    have hint : IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-r * x)) (Set.Ioi 0) := by
      refine (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
        (by positivity : (0 : ℝ) < (n : ℝ) + 1) hr le_rfl).congr_fun
        (fun x _ ↦ by dsimp only; rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul])
        measurableSet_Ioi
    have hint_t : IntegrableOn (t n) (Set.Ioi 0) := hint.const_mul _
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] t n := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact ht_nn n x hx
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t hnn_ae]
    congr 1
    dsimp only [t]
    rw [integral_const_mul, integral_Ioi_pow_mul_exp_neg_mul n hr]
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hr0 : r ≠ 0 := hr.ne'
    rw [div_pow, pow_succ]
    field_simp [hn, hr0]
    ring
  simp_rw [hterm]
  have hy0 : 0 ≤ δ / r := div_nonneg hδ hr.le
  have hy1 : δ / r < 1 := (div_lt_one hr).mpr hδr
  have hbin := (hasSum_binomial_inv_rpow (m := m) hy0 hy1).div_const r
  have hval : 1 / (1 - δ / r) ^ m / r = r ^ (m - 1) / (r - δ) ^ m := by
    have hrd : 0 < r - δ := sub_pos.mpr hδr
    have h1 : 1 - δ / r = (r - δ) / r := by field_simp [hr.ne']
    rw [h1, Real.div_rpow hrd.le hr.le, Real.rpow_sub hr, Real.rpow_one]
    have hrm : r ^ m ≠ 0 := (Real.rpow_pos_of_pos hr m).ne'
    have hrdm : (r - δ) ^ m ≠ 0 := (Real.rpow_pos_of_pos hrd m).ne'
    field_simp [hr.ne', hrm, hrdm]
  rw [hval] at hbin
  have hbin_nn : ∀ n : ℕ,
      0 ≤ (ascPochhammer ℝ n).eval m / (n.factorial : ℝ) * (δ / r) ^ n / r := fun n ↦ by
    have hpoch := ascPochhammer_pos n m hm
    positivity
  rw [← hbin.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hbin_nn hbin.summable]

/-- Total `ℝ≥0∞` mass of `shadowedRicianPDF m c Ω` is `1` for `0 < m`, `0 < c`, `0 ≤ Ω`. -/
theorem lintegral_shadowedRicianPDF_eq_one {m c Ω : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) :
    ∫⁻ x : ℝ, shadowedRicianPDF m c Ω x = 1 := by
  have hsplit : (∫⁻ x in Set.Ioi (0 : ℝ), shadowedRicianPDF m c Ω x) +
      (∫⁻ x in (Set.Ioi (0 : ℝ))ᶜ, shadowedRicianPDF m c Ω x) =
      ∫⁻ x : ℝ, shadowedRicianPDF m c Ω x :=
    lintegral_add_compl (shadowedRicianPDF m c Ω) (measurableSet_Ioi (a := (0 : ℝ)))
  have hcompl : ∫⁻ x in (Set.Ioi (0 : ℝ))ᶜ, shadowedRicianPDF m c Ω x = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ioi.compl fun x hx ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_Ioi, not_lt] at hx
    exact shadowedRicianPDF_of_nonpos hx
  have hcongr : Set.EqOn (shadowedRicianPDF m c Ω)
      (fun x : ℝ ↦ ENNReal.ofReal (shadowedRicianAlpha m c Ω) *
        ENNReal.ofReal (Real.exp (-shadowedRicianBeta c * x) *
          (Complex.kummerM (m : ℂ) 1 ((shadowedRicianDelta m c Ω * x : ℝ) : ℂ)).re))
      (Set.Ioi 0) := by
    intro x (hx : 0 < x)
    rw [shadowedRicianPDF_of_pos hm hc hΩ hx, mul_assoc,
      ENNReal.ofReal_mul (shadowedRicianAlpha_pos hm hc hΩ).le]
  have hmeas_ker : AEMeasurable (fun x : ℝ ↦
      ENNReal.ofReal (Real.exp (-shadowedRicianBeta c * x) *
        (Complex.kummerM (m : ℂ) 1 ((shadowedRicianDelta m c Ω * x : ℝ) : ℂ)).re))
      (volume.restrict (Set.Ioi 0)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_re_kummerM_one m (shadowedRicianDelta m c Ω))).measurable.ennreal_ofReal
      |>.aemeasurable
  have hIoi : ∫⁻ x in Set.Ioi (0 : ℝ), shadowedRicianPDF m c Ω x = 1 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_const_mul'' _ hmeas_ker,
      setLIntegral_exp_neg_mul_re_kummerM_one_Ioi hm (shadowedRicianBeta_pos hc)
        (shadowedRicianDelta_nonneg hm hc hΩ) (shadowedRicianDelta_lt_shadowedRicianBeta hm hc hΩ),
      ← ENNReal.ofReal_mul (shadowedRicianAlpha_pos hm hc hΩ).le]
    have hprod :
        shadowedRicianAlpha m c Ω *
          ((shadowedRicianBeta c) ^ (m - 1) /
            (shadowedRicianBeta c - shadowedRicianDelta m c Ω) ^ m) = 1 := by
      have hβ := shadowedRicianBeta_pos hc
      have hβδ := shadowedRicianBeta_sub_shadowedRicianDelta_pos hm hc hΩ
      have hratio := shadowedRicianAlpha_div_shadowedRicianBeta hm hc hΩ
      have hsub : 1 - shadowedRicianDelta m c Ω / shadowedRicianBeta c =
          (shadowedRicianBeta c - shadowedRicianDelta m c Ω) / shadowedRicianBeta c := by
        field_simp [hβ.ne']
      rw [hsub, Real.div_rpow hβδ.le hβ.le] at hratio
      have hαeq : shadowedRicianAlpha m c Ω =
          shadowedRicianBeta c *
            ((shadowedRicianBeta c - shadowedRicianDelta m c Ω) ^ m /
              (shadowedRicianBeta c) ^ m) := by
        field_simp [hβ.ne'] at hratio ⊢
        linarith
      rw [hαeq, Real.rpow_sub hβ, Real.rpow_one]
      have hβm : (shadowedRicianBeta c) ^ m ≠ 0 := (Real.rpow_pos_of_pos hβ m).ne'
      have hβδm : (shadowedRicianBeta c - shadowedRicianDelta m c Ω) ^ m ≠ 0 :=
        (Real.rpow_pos_of_pos hβδ m).ne'
      field_simp [hβ.ne', hβm, hβδm]
    rw [hprod, ENNReal.ofReal_one]
  rw [← hsplit, hIoi, hcompl, add_zero]

/-- For valid parameters `0 < m`, `0 < c`, `0 ≤ Ω`, `shadowedRicianMeasure m c Ω` is a
probability measure. -/
theorem isProbabilityMeasure_shadowedRicianMeasure {m c Ω : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) :
    IsProbabilityMeasure (shadowedRicianMeasure m c Ω) := by
  refine ⟨?_⟩
  rw [shadowedRicianMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact lintegral_shadowedRicianPDF_eq_one hm hc hΩ

/-- Characterization: `shadowedRicianMeasure m c Ω` is a probability measure iff
`0 < m ∧ 0 < c ∧ 0 ≤ Ω`. -/
theorem isProbabilityMeasure_shadowedRicianMeasure_iff (m c Ω : ℝ) :
    IsProbabilityMeasure (shadowedRicianMeasure m c Ω) ↔ 0 < m ∧ 0 < c ∧ 0 ≤ Ω := by
  constructor
  · intro hprob
    by_contra h
    rw [shadowedRicianMeasure_of_not_pos h] at hprob
    have h1 : (0 : Measure ℝ) Set.univ = 1 := hprob.measure_univ
    simp at h1
  · rintro ⟨hm, hc, hΩ⟩
    exact isProbabilityMeasure_shadowedRicianMeasure hm hc hΩ

/-- Typeclass `IsFiniteMeasure` instance for every `shadowedRicianMeasure m c Ω`. -/
instance instIsFiniteMeasureShadowedRicianMeasure (m c Ω : ℝ) :
    IsFiniteMeasure (shadowedRicianMeasure m c Ω) := by
  by_cases h : 0 < m ∧ 0 < c ∧ 0 ≤ Ω
  · have _ : IsProbabilityMeasure (shadowedRicianMeasure m c Ω) :=
      isProbabilityMeasure_shadowedRicianMeasure h.1 h.2.1 h.2.2
    infer_instance
  · rw [shadowedRicianMeasure_of_not_pos h]
    infer_instance

/-- Typeclass `IsProbabilityMeasure` instance under `[Fact (0 < m)]`, `[Fact (0 < c)]`,
`[Fact (0 ≤ Ω)]`. -/
instance instIsProbabilityMeasureShadowedRicianMeasure (m c Ω : ℝ)
    [Fact (0 < m)] [Fact (0 < c)] [Fact (0 ≤ Ω)] :
    IsProbabilityMeasure (shadowedRicianMeasure m c Ω) :=
  isProbabilityMeasure_shadowedRicianMeasure Fact.out Fact.out Fact.out

/-- Bundled `ProbabilityMeasure ℝ` for a valid Shadowed-Rician distribution. -/
@[expose] def shadowedRicianProbabilityMeasure (m c Ω : ℝ)
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) : ProbabilityMeasure ℝ :=
  ⟨shadowedRicianMeasure m c Ω, isProbabilityMeasure_shadowedRicianMeasure hm hc hΩ⟩

/-- Unfolding lemma for the underlying measure of `shadowedRicianProbabilityMeasure`. -/
@[simp]
theorem coe_shadowedRicianProbabilityMeasure (m c Ω : ℝ)
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) :
    (shadowedRicianProbabilityMeasure m c Ω hm hc hΩ : Measure ℝ) =
      shadowedRicianMeasure m c Ω := rfl

/-- The real Shadowed-Rician density is Lebesgue integrable on `ℝ` for every parameter triple. -/
theorem integrable_shadowedRicianPDFReal (m c Ω : ℝ) :
    Integrable (shadowedRicianPDFReal m c Ω) volume :=
  TauCeti.Probability.integrable_of_eq_withDensity
    (rfl : shadowedRicianMeasure m c Ω =
      volume.withDensity fun x ↦ ENNReal.ofReal (shadowedRicianPDFReal m c Ω x))
    (measurable_shadowedRicianPDFReal m c Ω).aemeasurable
    (ae_of_all _ (shadowedRicianPDFReal_nonneg m c Ω))

/-- The total Lebesgue integral of `shadowedRicianPDFReal m c Ω` is `1` on the valid domain. -/
theorem integral_shadowedRicianPDFReal {m c Ω : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) :
    ∫ x : ℝ, shadowedRicianPDFReal m c Ω x = 1 := by
  have hint := integrable_shadowedRicianPDFReal m c Ω
  have hnn : 0 ≤ᵐ[volume] shadowedRicianPDFReal m c Ω :=
    ae_of_all _ (shadowedRicianPDFReal_nonneg m c Ω)
  have h1 := ofReal_integral_eq_lintegral_ofReal hint hnn
  have heq : ∫⁻ x : ℝ, ENNReal.ofReal (shadowedRicianPDFReal m c Ω x) = 1 := by
    simpa only [← shadowedRicianPDF_def] using lintegral_shadowedRicianPDF_eq_one hm hc hΩ
  rw [heq] at h1
  exact ENNReal.ofReal_eq_one.mp h1

/-- Integrability transfer under `shadowedRicianMeasure`. -/
theorem integrable_shadowedRicianMeasure_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m c Ω : ℝ} {g : ℝ → E} :
    Integrable g (shadowedRicianMeasure m c Ω) ↔
      Integrable (fun x : ℝ ↦ shadowedRicianPDFReal m c Ω x • g x) volume := by
  have hpdf : shadowedRicianPDF m c Ω =
      fun x ↦ ENNReal.ofReal (shadowedRicianPDFReal m c Ω x) := rfl
  rw [shadowedRicianMeasure_def, hpdf]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_shadowedRicianPDFReal m c Ω).aemeasurable
    (ae_of_all _ (shadowedRicianPDFReal_nonneg m c Ω))

/-- Integral transfer under `shadowedRicianMeasure`. -/
theorem integral_shadowedRicianMeasure_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (m c Ω : ℝ) (g : ℝ → E) :
    ∫ x : ℝ, g x ∂shadowedRicianMeasure m c Ω =
      ∫ x : ℝ, shadowedRicianPDFReal m c Ω x • g x := by
  have hpdf : shadowedRicianPDF m c Ω =
      fun x ↦ ENNReal.ofReal (shadowedRicianPDFReal m c Ω x) := rfl
  rw [shadowedRicianMeasure_def, hpdf]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (measurable_shadowedRicianPDFReal m c Ω).aemeasurable
    (ae_of_all _ (shadowedRicianPDFReal_nonneg m c Ω)) g

/-- Any random variable with law `shadowedRicianMeasure m c Ω` admits a Lebesgue density. -/
theorem hasPDF_of_hasLaw_shadowedRicianMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {X : Ω₀ → ℝ} {m c Ω : ℝ}
    (hX : HasLaw X (shadowedRicianMeasure m c Ω) P) : HasPDF X P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_shadowedRicianPDF m c Ω).aemeasurable hX

/-- The Lebesgue PDF of a random variable with law `shadowedRicianMeasure m c Ω` equals
`shadowedRicianPDF m c Ω` almost everywhere. -/
theorem pdf_eq_shadowedRicianPDF_of_hasLaw_shadowedRicianMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {X : Ω₀ → ℝ} {m c Ω : ℝ}
    (hX : HasLaw X (shadowedRicianMeasure m c Ω) P) :
    pdf X P volume =ᵐ[volume] shadowedRicianPDF m c Ω :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_shadowedRicianPDF m c Ω).aemeasurable hX

/-- When `Ω = 0`, `shadowedRicianPDFReal m c 0` agrees with `exponentialPDFReal (2 * c)⁻¹` at
every `x ≠ 0`. -/
theorem shadowedRicianPDFReal_eq_exponentialPDFReal_of_los_zero {m c x : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hx : x ≠ 0) :
    shadowedRicianPDFReal m c 0 x = exponentialPDFReal (2 * c)⁻¹ x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [shadowedRicianPDFReal_of_nonpos hneg.le, exponentialPDFReal, gammaPDFReal,
      ite_eq_right (not_le.mpr hneg)]
  · rw [shadowedRicianPDFReal_of_pos hm hc le_rfl hpos,
      shadowedRicianAlpha_zero hm hc, shadowedRicianBeta_def, shadowedRicianDelta_zero,
      zero_mul, Complex.ofReal_zero, Complex.kummerM_zero_right, Complex.one_re, mul_one,
      exponentialPDFReal, gammaPDFReal, ite_eq_left hpos.le,
      Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one, neg_mul]

/-- When `Ω = 0` (`0 < m, 0 < c`), `shadowedRicianMeasure m c 0 = expMeasure (2 * c)⁻¹`. -/
theorem shadowedRicianMeasure_eq_expMeasure_of_los_zero {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    shadowedRicianMeasure m c 0 = expMeasure (2 * c)⁻¹ := by
  rw [shadowedRicianMeasure_def, TauCeti.Probability.expMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hae] with x hx
  rw [shadowedRicianPDF_def, shadowedRicianPDFReal_eq_exponentialPDFReal_of_los_zero hm hc hx,
    exponentialPDF]

/-- At unit Nakagami parameter `m = 1` (`0 < c, 0 ≤ Ω`), `shadowedRicianPDFReal 1 c Ω` agrees
with `exponentialPDFReal (2 * c + Ω)⁻¹` at every `x ≠ 0`. -/
theorem shadowedRicianPDFReal_one {c Ω x : ℝ} (hc : 0 < c) (hΩ : 0 ≤ Ω) (hx : x ≠ 0) :
    shadowedRicianPDFReal 1 c Ω x = exponentialPDFReal (2 * c + Ω)⁻¹ x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [shadowedRicianPDFReal_of_nonpos hneg.le, exponentialPDFReal, gammaPDFReal,
      ite_eq_right (not_le.mpr hneg)]
  · rw [shadowedRicianPDFReal_of_pos one_pos hc hΩ hpos,
      shadowedRicianAlpha_one hc hΩ, Complex.ofReal_one,
      Complex.kummerM_self one_add_nat_ne_zero_complex,
      ← Complex.ofReal_exp, Complex.ofReal_re, mul_assoc, ← Real.exp_add,
      show -shadowedRicianBeta c * x + shadowedRicianDelta 1 c Ω * x =
        -((shadowedRicianBeta c - shadowedRicianDelta 1 c Ω) * x) by ring,
      shadowedRicianBeta_sub_shadowedRicianDelta_one hc hΩ,
      exponentialPDFReal, gammaPDFReal, ite_eq_left hpos.le,
      Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]

/-- At unit Nakagami parameter `m = 1` (`0 < c, 0 ≤ Ω`),
`shadowedRicianMeasure 1 c Ω = expMeasure (2 * c + Ω)⁻¹`. -/
theorem shadowedRicianMeasure_one {c Ω : ℝ} (hc : 0 < c) (hΩ : 0 ≤ Ω) :
    shadowedRicianMeasure 1 c Ω = expMeasure (2 * c + Ω)⁻¹ := by
  rw [shadowedRicianMeasure_def, TauCeti.Probability.expMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hae] with x hx
  rw [shadowedRicianPDF_def, shadowedRicianPDFReal_one hc hΩ hx, exponentialPDF]

/-- Sharpness witness: at `m = 0`, `shadowedRicianMeasure 0 1 1` is the zero measure and not a
probability measure. -/
theorem not_isProbabilityMeasure_shadowedRicianMeasure_zero :
    shadowedRicianMeasure 0 1 1 = 0 ∧ ¬ IsProbabilityMeasure (shadowedRicianMeasure 0 1 1) := by
  have hz : shadowedRicianMeasure 0 1 1 = 0 :=
    shadowedRicianMeasure_of_not_pos (by norm_num)
  refine ⟨hz, ?_⟩
  rw [isProbabilityMeasure_shadowedRicianMeasure_iff]
  norm_num

end ProbabilityTheory

end

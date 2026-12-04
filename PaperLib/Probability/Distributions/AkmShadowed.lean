module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Distributions.Weibull.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# The $(\alpha\text{-}\kappa\text{-}\mu)$-Shadowed Distribution

This module defines the $(\alpha\text{-}\kappa\text{-}\mu)$-shadowed probability distribution on
`(0, ∞)` (Ramírez-Espinosa et al., 2019), which models generalized multipath wireless fading with
non-linear envelope parameter `α > 0`, dominant-to-scattered power ratio `κ ≥ 0`, cluster parameter
`μ > 0`, Nakagami-`m` line-of-sight shadowing parameter `x > 0`, and mean power `Ω > 0`.

## Main declarations

* `ProbabilityTheory.akmShadowedScale`, `ProbabilityTheory.akmShadowedScale_pos`: normalized scale
  constant `d(α, κ, μ, x)` and its strict positivity on the parameter domain.
* `ProbabilityTheory.akmShadowedCoeffA1`, `ProbabilityTheory.akmShadowedCoeffA2`,
  `ProbabilityTheory.akmShadowedCoeffA3`: PDF scale and shape parameters `𝒜₁`, `𝒜₂`, `𝒜₃`.
* `ProbabilityTheory.akmShadowedPDFReal`, `ProbabilityTheory.akmShadowedPDF`,
  `ProbabilityTheory.akmShadowedMeasure`: real and `ℝ≥0∞`-valued Lebesgue densities and
  probability measure on `ℝ`.
* `ProbabilityTheory.akmShadowedPDFReal_eq_tsum`: expansion in powers via Kummer's confluent
  hypergeometric series `Complex.kummerM`.
* `ProbabilityTheory.integral_akmShadowedPDFReal_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_akmShadowedMeasure`: total mass normalization.
* `ProbabilityTheory.cdf_akmShadowedMeasure_eq_tsum_nat`: double-series closed-form CDF for
  positive integer `μ = m ≥ 1` via `TauCeti.regularizedGamma_natCast`.
* `ProbabilityTheory.akmShadowedPDFReal_kappa_zero_mu_one_eq_weibull`,
  `ProbabilityTheory.akmShadowedPDFReal_rayleigh`,
  `ProbabilityTheory.akmShadowedPDFReal_nakagami`: specialization to Weibull, Rayleigh, and
  Nakagami-`m` power densities.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

private def akmHypergeomArg (κ μ x : ℝ) : ℝ :=
  μ * κ / (μ * κ + x)

private lemma akmHypergeomArg_nonneg {κ μ x : ℝ} (hκ : 0 ≤ κ) (hμ : 0 < μ) (hx : 0 < x) :
    0 ≤ akmHypergeomArg κ μ x := by
  unfold akmHypergeomArg
  exact div_nonneg (mul_nonneg hμ.le hκ) (by positivity)

private lemma akmHypergeomArg_lt_one {κ μ x : ℝ} (hκ : 0 ≤ κ) (hμ : 0 < μ) (hx : 0 < x) :
    akmHypergeomArg κ μ x < 1 := by
  unfold akmHypergeomArg
  rw [div_lt_one (by positivity)]
  linarith

private lemma ordinaryHypergeometric_akm_ge_one {α κ μ x : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hμ : 0 < μ) (hx : 0 < x) :
    1 ≤ ordinaryHypergeometric x (μ + 2 / α) μ (akmHypergeomArg κ μ x) := by
  have hz0 : 0 ≤ akmHypergeomArg κ μ x := akmHypergeomArg_nonneg hκ hμ hx
  have hz1 : akmHypergeomArg κ μ x < 1 := akmHypergeomArg_lt_one hκ hμ hx
  have hnorm : ‖akmHypergeomArg κ μ x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hz0]
    exact hz1
  have hsum := hasSum_ordinaryHypergeometric x (μ + 2 / α) μ hnorm
  have hnonneg : ∀ n : ℕ, 0 ≤ ordinaryHypergeometricCoefficient x (μ + 2 / α) μ n *
      (akmHypergeomArg κ μ x) ^ n := by
    intro n
    unfold ordinaryHypergeometricCoefficient
    have h1 : 0 < (ascPochhammer ℝ n).eval x := ascPochhammer_pos n x hx
    have h2 : 0 < (ascPochhammer ℝ n).eval (μ + 2 / α) :=
      ascPochhammer_pos n (μ + 2 / α) (by positivity)
    have h3 : 0 < (ascPochhammer ℝ n).eval μ := ascPochhammer_pos n μ hμ
    have h4 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have h5 : 0 ≤ (akmHypergeomArg κ μ x) ^ n := pow_nonneg hz0 n
    positivity
  have hle := hsum.summable.le_tsum 0 (fun n _ ↦ hnonneg n)
  rw [hsum.tsum_eq] at hle
  simpa [ordinaryHypergeometricCoefficient] using hle

/-- Normalized scale constant `d(α, κ, μ, x)` for the `(α-κ-μ)`-shadowed distribution,
returning `0` outside the valid parameter domain `0 < α`, `0 ≤ κ`, `0 < μ`, `0 < x`. -/
@[expose] def akmShadowedScale (α κ μ x : ℝ) : ℝ :=
  if 0 < α ∧ 0 ≤ κ ∧ 0 < μ ∧ 0 < x then
    (((μ * κ + x) ^ x * Real.Gamma μ) /
      (x ^ x * Real.Gamma (μ + 2 / α) *
        ordinaryHypergeometric x (μ + 2 / α) μ (μ * κ / (μ * κ + x)))) ^ (α / 2)
  else
    0

/-- Unfolding formula for `ProbabilityTheory.akmShadowedScale`. -/
theorem akmShadowedScale_def (α κ μ x : ℝ) :
    akmShadowedScale α κ μ x =
      if 0 < α ∧ 0 ≤ κ ∧ 0 < μ ∧ 0 < x then
        (((μ * κ + x) ^ x * Real.Gamma μ) /
          (x ^ x * Real.Gamma (μ + 2 / α) *
            ordinaryHypergeometric x (μ + 2 / α) μ (μ * κ / (μ * κ + x)))) ^ (α / 2)
      else
        0 :=
  rfl

/-- The normalized scale constant `akmShadowedScale α κ μ x` is strictly positive on its
parameter domain. -/
theorem akmShadowedScale_pos {α κ μ x : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hμ : 0 < μ) (hx : 0 < x) :
    0 < akmShadowedScale α κ μ x := by
  unfold akmShadowedScale
  split_ifs with h
  · have h2f1 : 0 < ordinaryHypergeometric x (μ + 2 / α) μ (μ * κ / (μ * κ + x)) :=
      lt_of_lt_of_le zero_lt_one (ordinaryHypergeometric_akm_ge_one hα hκ hμ hx)
    have hnum : 0 < (μ * κ + x) ^ x * Real.Gamma μ :=
      mul_pos (rpow_pos_of_pos (by positivity) x) (Real.Gamma_pos_of_pos hμ)
    have hden : 0 < x ^ x * Real.Gamma (μ + 2 / α) *
        ordinaryHypergeometric x (μ + 2 / α) μ (μ * κ / (μ * κ + x)) :=
      mul_pos (mul_pos (rpow_pos_of_pos hx x) (Real.Gamma_pos_of_pos (by positivity))) h2f1
    exact rpow_pos_of_pos (div_pos hnum hden) (α / 2)
  · exact absurd ⟨hα, hκ, hμ, hx⟩ h

/-- Shape coefficient `𝒜₁(α, κ, μ, x, Ω)` of the `(α-κ-μ)`-shadowed PDF. -/
@[expose] def akmShadowedCoeffA1 (α κ μ x Ω : ℝ) : ℝ :=
  let d := akmShadowedScale α κ μ x
  (x ^ x * α * Ω ^ (-(α * μ / 2))) / (2 * d ^ μ * Real.Gamma μ * (μ * κ + x) ^ x)

/-- Unfolding formula for `ProbabilityTheory.akmShadowedCoeffA1`. -/
theorem akmShadowedCoeffA1_def (α κ μ x Ω : ℝ) :
    akmShadowedCoeffA1 α κ μ x Ω =
      (x ^ x * α * Ω ^ (-(α * μ / 2))) /
        (2 * (akmShadowedScale α κ μ x) ^ μ * Real.Gamma μ * (μ * κ + x) ^ x) :=
  rfl

/-- Rate coefficient `𝒜₂(α, κ, μ, x, Ω)` of the `(α-κ-μ)`-shadowed PDF. -/
@[expose] def akmShadowedCoeffA2 (α κ μ x Ω : ℝ) : ℝ :=
  1 / (akmShadowedScale α κ μ x * Ω ^ (α / 2))

/-- Unfolding formula for `ProbabilityTheory.akmShadowedCoeffA2`. -/
theorem akmShadowedCoeffA2_def (α κ μ x Ω : ℝ) :
    akmShadowedCoeffA2 α κ μ x Ω = 1 / (akmShadowedScale α κ μ x * Ω ^ (α / 2)) :=
  rfl

/-- Confluent argument coefficient `𝒜₃(α, κ, μ, x, Ω)` of the `(α-κ-μ)`-shadowed PDF. -/
@[expose] def akmShadowedCoeffA3 (α κ μ x Ω : ℝ) : ℝ :=
  (μ * κ) / (akmShadowedScale α κ μ x * (μ * κ + x) * Ω ^ (α / 2))

/-- Unfolding formula for `ProbabilityTheory.akmShadowedCoeffA3`. -/
theorem akmShadowedCoeffA3_def (α κ μ x Ω : ℝ) :
    akmShadowedCoeffA3 α κ μ x Ω =
      (μ * κ) / (akmShadowedScale α κ μ x * (μ * κ + x) * Ω ^ (α / 2)) :=
  rfl

/-- Real-valued probability density function of the `(α-κ-μ)`-shadowed distribution on `(0, ∞)`,
extended by `0` for `γ ≤ 0` or invalid parameters. -/
@[expose] def akmShadowedPDFReal (α κ μ x Ω γ : ℝ) : ℝ :=
  if 0 < α ∧ 0 ≤ κ ∧ 0 < μ ∧ 0 < x ∧ 0 < Ω ∧ 0 < γ then
    akmShadowedCoeffA1 α κ μ x Ω * γ ^ (α * μ / 2 - 1) *
      Real.exp (-akmShadowedCoeffA2 α κ μ x Ω * γ ^ (α / 2)) *
      (Complex.kummerM (x : ℂ) (μ : ℂ)
        ((akmShadowedCoeffA3 α κ μ x Ω * γ ^ (α / 2) : ℝ) : ℂ)).re
  else
    0

/-- Unfolding formula for `ProbabilityTheory.akmShadowedPDFReal`. -/
theorem akmShadowedPDFReal_def (α κ μ x Ω γ : ℝ) :
    akmShadowedPDFReal α κ μ x Ω γ =
      if 0 < α ∧ 0 ≤ κ ∧ 0 < μ ∧ 0 < x ∧ 0 < Ω ∧ 0 < γ then
        akmShadowedCoeffA1 α κ μ x Ω * γ ^ (α * μ / 2 - 1) *
          Real.exp (-akmShadowedCoeffA2 α κ μ x Ω * γ ^ (α / 2)) *
          (Complex.kummerM (x : ℂ) (μ : ℂ)
            ((akmShadowedCoeffA3 α κ μ x Ω * γ ^ (α / 2) : ℝ) : ℂ)).re
      else
        0 :=
  rfl

/-- `ℝ≥0∞`-valued probability density function of the `(α-κ-μ)`-shadowed distribution. -/
@[expose] def akmShadowedPDF (α κ μ x Ω γ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (akmShadowedPDFReal α κ μ x Ω γ)

/-- The `(α-κ-μ)`-shadowed probability measure on `ℝ`. -/
@[expose] def akmShadowedMeasure (α κ μ x Ω : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).withDensity (akmShadowedPDF α κ μ x Ω)

/-- Unfolding formula for `ProbabilityTheory.akmShadowedMeasure`. -/
theorem akmShadowedMeasure_def (α κ μ x Ω : ℝ) :
    akmShadowedMeasure α κ μ x Ω = (volume : Measure ℝ).withDensity (akmShadowedPDF α κ μ x Ω) :=
  rfl

@[simp]
theorem akmShadowedPDF_eq_ofReal (α κ μ x Ω γ : ℝ) :
    akmShadowedPDF α κ μ x Ω γ = ENNReal.ofReal (akmShadowedPDFReal α κ μ x Ω γ) :=
  rfl

theorem akmShadowedPDFReal_of_nonpos {α κ μ x Ω γ : ℝ} (hγ : γ ≤ 0) :
    akmShadowedPDFReal α κ μ x Ω γ = 0 := by
  unfold akmShadowedPDFReal
  split_ifs with h
  · linarith [h.2.2.2.2.2]
  · rfl

private lemma akm_coeff_pos {α κ μ x Ω : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hμ : 0 < μ) (hx : 0 < x) (hΩ : 0 < Ω) :
    0 < akmShadowedCoeffA1 α κ μ x Ω ∧
      0 < akmShadowedCoeffA2 α κ μ x Ω ∧
      0 ≤ akmShadowedCoeffA3 α κ μ x Ω := by
  have hd : 0 < akmShadowedScale α κ μ x := akmShadowedScale_pos hα hκ hμ hx
  refine ⟨?_, ?_, ?_⟩
  · unfold akmShadowedCoeffA1
    dsimp only
    have h1 : 0 < x ^ x * α * Ω ^ (-(α * μ / 2)) :=
      mul_pos (mul_pos (rpow_pos_of_pos hx x) hα) (rpow_pos_of_pos hΩ _)
    have h2 : 0 < 2 * (akmShadowedScale α κ μ x) ^ μ * Real.Gamma μ * (μ * κ + x) ^ x :=
      mul_pos (mul_pos (mul_pos two_pos (rpow_pos_of_pos hd μ)) (Real.Gamma_pos_of_pos hμ))
        (rpow_pos_of_pos (by positivity) x)
    exact div_pos h1 h2
  · unfold akmShadowedCoeffA2
    exact one_div_pos.mpr (mul_pos hd (rpow_pos_of_pos hΩ (α / 2)))
  · unfold akmShadowedCoeffA3
    exact div_nonneg (mul_nonneg hμ.le hκ)
      (mul_nonneg (mul_nonneg hd.le (by positivity)) (rpow_pos_of_pos hΩ (α / 2)).le)

private lemma ascPochhammer_eval_ofReal (a : ℝ) (i : ℕ) :
    (ascPochhammer ℂ i).eval (a : ℂ) = (((ascPochhammer ℝ i).eval a : ℝ) : ℂ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    ring

private lemma kummerM_ofReal_re_hasSum {a b z : ℝ} (hb : 0 < b) :
    HasSum (fun i : ℕ ↦
      (ascPochhammer ℝ i).eval a / ((ascPochhammer ℝ i).eval b * (i.factorial : ℝ)) * z ^ i)
      (Complex.kummerM (a : ℂ) (b : ℂ) (z : ℂ)).re := by
  have hb' : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := by
    intro n h
    have hre := congrArg Complex.re h
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsum := Complex.hasSum_kummerM (a : ℂ) hb' (z : ℂ)
  have hre_sum := Complex.reCLM.hasSum hsum
  refine hre_sum.congr_fun fun i ↦ ?_
  rw [ascPochhammer_eval_ofReal, ascPochhammer_eval_ofReal]
  have hterm : (((ascPochhammer ℝ i).eval a : ℝ) : ℂ) /
      ((((ascPochhammer ℝ i).eval b : ℝ) : ℂ) * (i.factorial : ℂ)) * (z : ℂ) ^ i =
      (((ascPochhammer ℝ i).eval a /
        ((ascPochhammer ℝ i).eval b * (i.factorial : ℝ)) * z ^ i : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [Complex.reCLM_apply, hterm, Complex.ofReal_re]

private def akmSeriesTerm (α κ μ x Ω : ℝ) (i : ℕ) (γ : ℝ) : ℝ :=
  akmShadowedCoeffA1 α κ μ x Ω *
    ((ascPochhammer ℝ i).eval x / ((ascPochhammer ℝ i).eval μ * (i.factorial : ℝ)) *
      (akmShadowedCoeffA3 α κ μ x Ω) ^ i) *
    γ ^ (α * (μ + i) / 2 - 1) *
    Real.exp (-akmShadowedCoeffA2 α κ μ x Ω * γ ^ (α / 2))

private lemma akmSeriesTerm_nonneg {α κ μ x Ω γ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hμ : 0 < μ) (hx : 0 < x) (hΩ : 0 < Ω) (hγ : 0 < γ) (i : ℕ) :
    0 ≤ akmSeriesTerm α κ μ x Ω i γ := by
  rcases akm_coeff_pos hα hκ hμ hx hΩ with ⟨hA1, _, hA3⟩
  unfold akmSeriesTerm
  have hp1 : 0 < (ascPochhammer ℝ i).eval x := ascPochhammer_pos i x hx
  have hp2 : 0 < (ascPochhammer ℝ i).eval μ := ascPochhammer_pos i μ hμ
  have hp3 : (0 : ℝ) < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
  have hp4 : 0 ≤ (akmShadowedCoeffA3 α κ μ x Ω) ^ i := pow_nonneg hA3 i
  have hp5 : 0 < γ ^ (α * (μ + i) / 2 - 1) := rpow_pos_of_pos hγ _
  have hp6 : 0 < Real.exp (-akmShadowedCoeffA2 α κ μ x Ω * γ ^ (α / 2)) := Real.exp_pos _
  positivity

private lemma measurable_akmSeriesTerm (α κ μ x Ω : ℝ) (i : ℕ) :
    Measurable (akmSeriesTerm α κ μ x Ω i) := by
  unfold akmSeriesTerm
  have hpow1 : Measurable fun (γ : ℝ) ↦ γ ^ (α * (μ + i) / 2 - 1) :=
    measurable_id.pow_const _
  have hpow2 : Measurable fun (γ : ℝ) ↦ γ ^ (α / 2) :=
    measurable_id.pow_const _
  have hexp : Measurable fun (γ : ℝ) ↦
      Real.exp (-akmShadowedCoeffA2 α κ μ x Ω * γ ^ (α / 2)) :=
    Real.measurable_exp.comp (measurable_const.mul hpow2)
  exact (measurable_const.mul hpow1).mul hexp

/-- Series expansion of `akmShadowedPDFReal` in powers `γ ^ (α * (μ + i) / 2 - 1)`. -/
theorem akmShadowedPDFReal_eq_tsum {α κ μ x Ω γ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hμ : 0 < μ) (hx : 0 < x) (hΩ : 0 < Ω) (hγ : 0 < γ) :
    akmShadowedPDFReal α κ μ x Ω γ =
      ∑' i : ℕ, akmShadowedCoeffA1 α κ μ x Ω *
        ((ascPochhammer ℝ i).eval x / ((ascPochhammer ℝ i).eval μ * (i.factorial : ℝ)) *
          (akmShadowedCoeffA3 α κ μ x Ω) ^ i) *
        γ ^ (α * (μ + i) / 2 - 1) *
        Real.exp (-akmShadowedCoeffA2 α κ μ x Ω * γ ^ (α / 2)) := by
  unfold akmShadowedPDFReal
  split_ifs with h
  · set A1 := akmShadowedCoeffA1 α κ μ x Ω
    set A2 := akmShadowedCoeffA2 α κ μ x Ω
    set A3 := akmShadowedCoeffA3 α κ μ x Ω
    have hkum := (kummerM_ofReal_re_hasSum (a := x) (b := μ) (z := A3 * γ ^ (α / 2)) hμ).tsum_eq
    rw [← hkum, ← tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    have hrpow : γ ^ (α * (μ + i) / 2 - 1) = γ ^ (α * μ / 2 - 1) * (γ ^ (α / 2)) ^ i := by
      rw [← rpow_natCast (γ ^ (α / 2)) i, ← rpow_mul hγ.le, ← rpow_add hγ]
      congr 1
      ring
    rw [mul_pow, hrpow]
    ring
  · exact absurd ⟨hα, hκ, hμ, hx, hΩ, hγ⟩ h

/-- Nonnegativity of the real-valued `(α-κ-μ)`-shadowed density everywhere on `ℝ`. -/
theorem akmShadowedPDFReal_nonneg (α κ μ x Ω γ : ℝ) :
    0 ≤ akmShadowedPDFReal α κ μ x Ω γ := by
  by_cases h : 0 < α ∧ 0 ≤ κ ∧ 0 < μ ∧ 0 < x ∧ 0 < Ω ∧ 0 < γ
  · rcases h with ⟨hα, hκ, hμ, hx, hΩ, hγ⟩
    rw [akmShadowedPDFReal_eq_tsum hα hκ hμ hx hΩ hγ]
    exact tsum_nonneg fun i ↦ akmSeriesTerm_nonneg hα hκ hμ hx hΩ hγ i
  · unfold akmShadowedPDFReal
    exact le_of_eq (ite_eq_right (fun hc ↦ absurd hc h)).symm

/-- Measurability of `akmShadowedPDFReal α κ μ x Ω`. -/
theorem measurable_akmShadowedPDFReal (α κ μ x Ω : ℝ) :
    Measurable (akmShadowedPDFReal α κ μ x Ω) := by
  by_cases hp : 0 < α ∧ 0 ≤ κ ∧ 0 < μ ∧ 0 < x ∧ 0 < Ω
  · rcases hp with ⟨hα, hκ, hμ, hx, hΩ⟩
    have heq : akmShadowedPDFReal α κ μ x Ω = fun (γ : ℝ) ↦
        if 0 < γ then
          akmShadowedCoeffA1 α κ μ x Ω * γ ^ (α * μ / 2 - 1) *
            Real.exp (-akmShadowedCoeffA2 α κ μ x Ω * γ ^ (α / 2)) *
            (Complex.kummerM (x : ℂ) (μ : ℂ)
              ((akmShadowedCoeffA3 α κ μ x Ω * γ ^ (α / 2) : ℝ) : ℂ)).re
        else 0 := by
      ext γ
      by_cases hγ : 0 < γ
      · simp [akmShadowedPDFReal, hα, hκ, hμ, hx, hΩ, hγ]
      · simp [akmShadowedPDFReal, hγ]
    rw [heq]
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    have hpow1 : Measurable fun (γ : ℝ) ↦ γ ^ (α * μ / 2 - 1) :=
      measurable_id.pow_const _
    have hpow2 : Measurable fun (γ : ℝ) ↦ γ ^ (α / 2) :=
      measurable_id.pow_const _
    have hexp : Measurable fun (γ : ℝ) ↦
        Real.exp (-akmShadowedCoeffA2 α κ μ x Ω * γ ^ (α / 2)) :=
      Real.measurable_exp.comp (measurable_const.mul hpow2)
    have hkum : Measurable fun (γ : ℝ) ↦
        (Complex.kummerM (x : ℂ) (μ : ℂ)
          ((akmShadowedCoeffA3 α κ μ x Ω * γ ^ (α / 2) : ℝ) : ℂ)).re := by
      have hb' : ∀ n : ℕ, (μ : ℂ) + n ≠ 0 := by
        intro n h
        have hre := congrArg Complex.re h
        simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hcont_kum : Continuous fun (z : ℂ) ↦ Complex.kummerM (x : ℂ) (μ : ℂ) z :=
        continuous_iff_continuousAt.mpr fun z ↦
          (Complex.analyticOnNhd_kummerM (x : ℂ) hb' z trivial).continuousAt
      exact Complex.continuous_re.measurable.comp
        (hcont_kum.measurable.comp
          (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hpow2)))
    exact ((measurable_const.mul hpow1).mul hexp).mul hkum
  · have heq : akmShadowedPDFReal α κ μ x Ω = fun _ ↦ 0 := by
      ext γ
      unfold akmShadowedPDFReal
      exact ite_eq_right (fun hc ↦ hp ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
    rw [heq]
    exact measurable_const

/-- Measurability of `akmShadowedPDF α κ μ x Ω`. -/
theorem measurable_akmShadowedPDF (α κ μ x Ω : ℝ) :
    Measurable (akmShadowedPDF α κ μ x Ω) :=
  ENNReal.measurable_ofReal.comp (measurable_akmShadowedPDFReal α κ μ x Ω)

private lemma descPochhammer_smeval_eq_ascPochhammer (a : ℂ) (i : ℕ) :
    (descPochhammer ℤ i).smeval (a + i - 1) = (ascPochhammer ℂ i).eval a := by
  induction i generalizing a with
  | zero => simp
  | succ i ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, ascPochhammer_succ_left,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
    have hsub : a + ((i + 1 : ℕ) : ℂ) - 1 = (a + 1) + i - 1 := by push_cast; ring
    rw [hsub, ih (a + 1)]
    simp only [pow_one, pow_zero, nsmul_eq_mul, mul_one]
    ring

private lemma ringChoose_add_sub_one_mul_factorial (a : ℂ) (i : ℕ) :
    Ring.choose (a + i - 1) i * (i.factorial : ℂ) = (ascPochhammer ℂ i).eval a := by
  rw [← nsmul_eq_mul', ← Ring.descPochhammer_eq_factorial_smul_choose,
    descPochhammer_smeval_eq_ascPochhammer]

private lemma neg_binomial_tsum {x z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun i : ℕ ↦ (ascPochhammer ℝ i).eval x / (i.factorial : ℝ) * z ^ i)
      ((1 - z) ^ (-x)) := by
  have hedist : edist (z : ℂ) 0 < 1 := by
    rw [edist_dist, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hz0, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact hz1
  have hball := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (x : ℂ)).hasSum hedist
  simp only [zero_add] at hball
  have hcoeff : ∀ i : ℕ,
      (FormalMultilinearSeries.ofScalars ℂ
        fun n ↦ Ring.choose ((x : ℂ) + n - 1) n) i (fun _ ↦ (z : ℂ)) =
        (((ascPochhammer ℝ i).eval x / (i.factorial : ℝ) * z ^ i : ℝ) : ℂ) := by
    intro i
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    have hfac_ne : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hch : Ring.choose ((x : ℂ) + i - 1) i =
        (ascPochhammer ℂ i).eval (x : ℂ) / (i.factorial : ℂ) :=
      eq_div_of_mul_eq hfac_ne (ringChoose_add_sub_one_mul_factorial (x : ℂ) i)
    rw [hch, ascPochhammer_eval_ofReal]
    push_cast
    rfl
  have hval : 1 / (1 - (z : ℂ)) ^ (x : ℂ) = (((1 - z) ^ (-x) : ℝ) : ℂ) := by
    rw [one_div, ← Complex.cpow_neg, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_neg, Complex.ofReal_cpow (by linarith)]
  rw [hval] at hball
  have hre := Complex.reCLM.hasSum hball
  refine hre.congr_fun fun i ↦ ?_
  rw [Complex.reCLM_apply, hcoeff i, Complex.ofReal_re]

private lemma gamma_add_nat_eq_ascPochhammer_mul {μ : ℝ} (hμ : 0 < μ) (i : ℕ) :
    Real.Gamma (μ + i) = (ascPochhammer ℝ i).eval μ * Real.Gamma μ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hne : μ + i ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hne, ih, ascPochhammer_succ_eval]
    ring

private lemma akm_prefactor_identity {α κ μ x Ω : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hμ : 0 < μ) (hx : 0 < x) (hΩ : 0 < Ω) :
    (2 * akmShadowedCoeffA1 α κ μ x Ω * Real.Gamma μ) /
      (α * (akmShadowedCoeffA2 α κ μ x Ω) ^ μ) =
      (x / (μ * κ + x)) ^ x := by
  have hd : 0 < akmShadowedScale α κ μ x := akmShadowedScale_pos hα hκ hμ hx
  have hΓ : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  have hΩ1 : Ω ^ (-(α * μ / 2)) * Ω ^ (α * μ / 2) = 1 := by
    rw [← rpow_add hΩ, neg_add_cancel, rpow_zero]
  unfold akmShadowedCoeffA1 akmShadowedCoeffA2
  dsimp only
  rw [one_div, inv_rpow (mul_nonneg hd.le (rpow_nonneg hΩ.le (α / 2))),
    mul_rpow hd.le (rpow_nonneg hΩ.le (α / 2)), ← rpow_mul hΩ.le, div_rpow hx.le (by positivity)]
  have hpow : α / 2 * μ = α * μ / 2 := by ring
  rw [hpow]
  have hd_ne : akmShadowedScale α κ μ x ≠ 0 := hd.ne'
  have hdμ_ne : (akmShadowedScale α κ μ x) ^ μ ≠ 0 := (rpow_pos_of_pos hd μ).ne'
  have hmkx_ne : (μ * κ + x) ^ x ≠ 0 := (rpow_pos_of_pos (by positivity) x).ne'
  have hΩm_ne : Ω ^ (α * μ / 2) ≠ 0 := (rpow_pos_of_pos hΩ (α * μ / 2)).ne'
  calc
    2 * (x ^ x * α * Ω ^ (-(α * μ / 2)) /
        (2 * akmShadowedScale α κ μ x ^ μ * Real.Gamma μ * (μ * κ + x) ^ x)) * Real.Gamma μ /
        (α * (akmShadowedScale α κ μ x ^ μ * Ω ^ (α * μ / 2))⁻¹)
      = x ^ x / (μ * κ + x) ^ x * (Ω ^ (-(α * μ / 2)) * Ω ^ (α * μ / 2)) := by
          field_simp [hα.ne', hΓ, hd_ne, hdμ_ne, hmkx_ne, hΩm_ne]
    _ = x ^ x / (μ * κ + x) ^ x := by rw [hΩ1, mul_one]

private lemma akm_ratio_A3_A2 {α κ μ x Ω : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hμ : 0 < μ) (hx : 0 < x) (hΩ : 0 < Ω) :
    akmShadowedCoeffA3 α κ μ x Ω / akmShadowedCoeffA2 α κ μ x Ω = akmHypergeomArg κ μ x := by
  have hd : 0 < akmShadowedScale α κ μ x := akmShadowedScale_pos hα hκ hμ hx
  unfold akmShadowedCoeffA3 akmShadowedCoeffA2 akmHypergeomArg
  field_simp [hd.ne', (rpow_pos_of_pos hΩ (α / 2)).ne',
    (by positivity : 0 < μ * κ + x).ne']

private lemma bijOn_rpow_Ioi {k : ℝ} (hk : 0 < k) :
    BijOn (fun (γ : ℝ) ↦ γ ^ k) (Ioi 0) (Ioi 0) := by
  refine ⟨fun γ hγ ↦ rpow_pos_of_pos hγ k, ?_, ?_⟩
  · intro γ₁ hγ₁ γ₂ hγ₂ heq
    exact rpow_left_injOn hk.ne' (le_of_lt hγ₁) (le_of_lt hγ₂) heq
  · intro u hu
    refine ⟨u ^ k⁻¹, rpow_pos_of_pos hu k⁻¹, ?_⟩
    dsimp only
    rw [← rpow_mul (le_of_lt hu), inv_mul_cancel₀ hk.ne', rpow_one]

private lemma bijOn_scale_rpow_Ioi {k A2 : ℝ} (hk : 0 < k) (hA2 : 0 < A2) :
    BijOn (fun (γ : ℝ) ↦ A2 * γ ^ k) (Ioi 0) (Ioi 0) := by
  refine ⟨fun γ hγ ↦ mul_pos hA2 (rpow_pos_of_pos hγ k), ?_, ?_⟩
  · intro γ₁ hγ₁ γ₂ hγ₂ heq
    have h1 : γ₁ ^ k = γ₂ ^ k := mul_left_cancel₀ hA2.ne' heq
    exact rpow_left_injOn hk.ne' (le_of_lt hγ₁) (le_of_lt hγ₂) h1
  · intro u hu
    refine ⟨(u / A2) ^ k⁻¹, rpow_pos_of_pos (div_pos hu hA2) k⁻¹, ?_⟩
    dsimp only
    rw [← rpow_mul (div_pos hu hA2).le, inv_mul_cancel₀ hk.ne', rpow_one,
      mul_div_cancel₀ _ hA2.ne']

private lemma integral_rpow_sub_one_exp_neg_rpow_Ioi {α p A2 : ℝ}
    (hα : 0 < α) (hp : 0 < p) (hA2 : 0 < A2) :
    ∫ γ in Ioi (0 : ℝ), γ ^ (α * p / 2 - 1) * Real.exp (-A2 * γ ^ (α / 2)) =
      (2 / (α * A2 ^ p)) * Real.Gamma p := by
  set k := α / 2
  have hk : 0 < k := half_pos hα
  have hsub := Real.integral_rpow_mul_exp_neg_mul_Ioi hp hA2
  have hbij := bijOn_rpow_Ioi hk
  have hderiv : ∀ γ ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun (t : ℝ) ↦ t ^ k) (k * γ ^ (k - 1)) (Ioi 0) γ := by
    intro γ hγ
    exact (Real.hasDerivAt_rpow_const (p := k) (Or.inl hγ.ne')).hasDerivWithinAt
  have hcv : ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-(A2 * t)) =
      ∫ γ in Ioi (0 : ℝ),
        (k * γ ^ (k - 1)) * ((γ ^ k) ^ (p - 1) * Real.exp (-(A2 * γ ^ k))) := by
    have h1 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hbij.injOn
      (fun (t : ℝ) ↦ t ^ (p - 1) * Real.exp (-(A2 * t)))
    rw [hbij.image_eq] at h1
    rw [h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun γ hγ ↦ ?_
    have hγ0 : 0 < γ := hγ
    have hpos : 0 ≤ k * γ ^ (k - 1) := by positivity
    rw [smul_eq_mul, abs_of_nonneg hpos]
  rw [hcv] at hsub
  have heq_fn : EqOn
      (fun (γ : ℝ) ↦ (k * γ ^ (k - 1)) * ((γ ^ k) ^ (p - 1) * Real.exp (-(A2 * γ ^ k))))
      (fun (γ : ℝ) ↦ k * (γ ^ (α * p / 2 - 1) * Real.exp (-A2 * γ ^ k)))
      (Ioi 0) := by
    intro γ hγ
    dsimp only
    rw [← rpow_mul hγ.le, ← mul_assoc, ← mul_assoc, mul_assoc k, ← rpow_add hγ]
    have hexp : k - 1 + k * (p - 1) = α * p / 2 - 1 := by dsimp [k]; ring
    rw [hexp, neg_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi heq_fn, integral_const_mul] at hsub
  have h1div : (1 / A2) ^ p = (A2 ^ p)⁻¹ := by
    rw [one_div, inv_rpow hA2.le]
  have hmul_k : (∫ γ in Ioi (0 : ℝ), γ ^ (α * p / 2 - 1) * Real.exp (-A2 * γ ^ k)) * k =
      (1 / A2) ^ p * Real.Gamma p := by
    rw [mul_comm]
    exact hsub
  calc
    ∫ γ in Ioi (0 : ℝ), γ ^ (α * p / 2 - 1) * Real.exp (-A2 * γ ^ (α / 2))
      = ((1 / A2) ^ p * Real.Gamma p) / k := eq_div_of_mul_eq hk.ne' hmul_k
    _ = (2 / (α * A2 ^ p)) * Real.Gamma p := by
      rw [h1div]
      dsimp [k]
      field_simp [hα.ne', (rpow_pos_of_pos hA2 p).ne']

private lemma integrableOn_rpow_sub_one_exp_neg_rpow_Ioi {α p A2 : ℝ}
    (hα : 0 < α) (hp : 0 < p) (hA2 : 0 < A2) :
    IntegrableOn (fun (γ : ℝ) ↦ γ ^ (α * p / 2 - 1) * Real.exp (-A2 * γ ^ (α / 2))) (Ioi 0) := by
  set k := α / 2
  have hk : 0 < k := half_pos hα
  have hbij := bijOn_scale_rpow_Ioi hk hA2
  have hderiv : ∀ γ ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun (t : ℝ) ↦ A2 * t ^ k) (k * A2 * γ ^ (k - 1)) (Ioi 0) γ := by
    intro γ hγ
    have hd1 := ((Real.hasDerivAt_rpow_const (p := k) (Or.inl hγ.ne')).const_mul A2)
    convert hd1.hasDerivWithinAt using 1
    ring
  have hgam : IntegrableOn (fun (u : ℝ) ↦ Real.exp (-u) * u ^ (p - 1))
      ((fun (t : ℝ) ↦ A2 * t ^ k) '' (Ioi 0)) := by
    rw [hbij.image_eq]
    exact Real.GammaIntegral_convergent hp
  have himg := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv
    hbij.injOn (fun (u : ℝ) ↦ Real.exp (-u) * u ^ (p - 1))).mp hgam
  have hcongr : EqOn
      (fun (γ : ℝ) ↦ |k * A2 * γ ^ (k - 1)| •
        (Real.exp (-(A2 * γ ^ k)) * (A2 * γ ^ k) ^ (p - 1)))
      (fun (γ : ℝ) ↦ (k * A2 ^ p) * (γ ^ (α * p / 2 - 1) * Real.exp (-A2 * γ ^ k)))
      (Ioi 0) := by
    intro γ hγ
    dsimp only
    have hγ0 : 0 < γ := hγ
    have hpos : 0 ≤ k * A2 * γ ^ (k - 1) := by positivity
    rw [smul_eq_mul, abs_of_nonneg hpos, mul_rpow hA2.le (rpow_nonneg hγ0.le k), ← rpow_mul hγ0.le]
    have hp1 : A2 * A2 ^ (p - 1) = A2 ^ p := by
      nth_rw 1 [← rpow_one A2]
      rw [← rpow_add hA2, add_sub_cancel]
    have hp2 : γ ^ (k - 1) * γ ^ (k * (p - 1)) = γ ^ (α * p / 2 - 1) := by
      rw [← rpow_add hγ0]; congr 1; dsimp [k]; ring
    calc
      k * A2 * γ ^ (k - 1) * (Real.exp (-(A2 * γ ^ k)) * (A2 ^ (p - 1) * γ ^ (k * (p - 1))))
        = (k * (A2 * A2 ^ (p - 1))) *
            ((γ ^ (k - 1) * γ ^ (k * (p - 1))) * Real.exp (-A2 * γ ^ k)) := by
          rw [neg_mul]
          ring
      _ = (k * A2 ^ p) * (γ ^ (α * p / 2 - 1) * Real.exp (-A2 * γ ^ k)) := by rw [hp1, hp2]
  have hint1 : IntegrableOn
      (fun (γ : ℝ) ↦ (k * A2 ^ p) * (γ ^ (α * p / 2 - 1) * Real.exp (-A2 * γ ^ k))) (Ioi 0) :=
    himg.congr_fun hcongr measurableSet_Ioi
  have hkA2 : k * A2 ^ p ≠ 0 := by positivity
  refine IntegrableOn.congr_fun (hint1.const_mul (k * A2 ^ p)⁻¹) (fun γ _ ↦ ?_) measurableSet_Ioi
  field_simp [hkA2]

private lemma lintegral_rpow_sub_one_exp_neg_rpow_Ioi {α p A2 : ℝ}
    (hα : 0 < α) (hp : 0 < p) (hA2 : 0 < A2) :
    ∫⁻ γ in Ioi (0 : ℝ), ENNReal.ofReal (γ ^ (α * p / 2 - 1) * Real.exp (-A2 * γ ^ (α / 2))) =
      ENNReal.ofReal ((2 / (α * A2 ^ p)) * Real.Gamma p) := by
  have hint := integrableOn_rpow_sub_one_exp_neg_rpow_Ioi hα hp hA2
  have hnonneg : ∀ᵐ γ ∂(volume : Measure ℝ).restrict (Ioi (0 : ℝ)),
      0 ≤ γ ^ (α * p / 2 - 1) * Real.exp (-A2 * γ ^ (α / 2)) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun γ hγ ↦ mul_nonneg (rpow_nonneg hγ.le _) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    integral_rpow_sub_one_exp_neg_rpow_Ioi hα hp hA2]

private lemma lintegral_akmSeriesTerm_Ioi {α κ μ x Ω : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hμ : 0 < μ) (hx : 0 < x) (hΩ : 0 < Ω) (i : ℕ) :
    ∫⁻ γ in Ioi (0 : ℝ), ENNReal.ofReal (akmSeriesTerm α κ μ x Ω i γ) =
      ENNReal.ofReal ((x / (μ * κ + x)) ^ x *
        ((ascPochhammer ℝ i).eval x / (i.factorial : ℝ) * (akmHypergeomArg κ μ x) ^ i)) := by
  rcases akm_coeff_pos hα hκ hμ hx hΩ with ⟨hA1, hA2, hA3⟩
  set c := akmShadowedCoeffA1 α κ μ x Ω *
    ((ascPochhammer ℝ i).eval x / ((ascPochhammer ℝ i).eval μ * (i.factorial : ℝ)) *
      (akmShadowedCoeffA3 α κ μ x Ω) ^ i)
  have hc : 0 ≤ c := by
    have hp1 := ascPochhammer_pos i x hx
    have hp2 := ascPochhammer_pos i μ hμ
    positivity
  have heq : ∀ γ : ℝ, ENNReal.ofReal (akmSeriesTerm α κ μ x Ω i γ) =
      ENNReal.ofReal c * ENNReal.ofReal (γ ^ (α * (μ + i) / 2 - 1) *
        Real.exp (-akmShadowedCoeffA2 α κ μ x Ω * γ ^ (α / 2))) := by
    intro γ
    unfold akmSeriesTerm
    rw [← ENNReal.ofReal_mul hc]
    congr 1; dsimp [c]; ring
  simp_rw [heq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_rpow_sub_one_exp_neg_rpow_Ioi hα (by positivity : 0 < μ + (i : ℝ)) hA2,
    ← ENNReal.ofReal_mul hc, gamma_add_nat_eq_ascPochhammer_mul hμ i]
  congr 1
  set A1 := akmShadowedCoeffA1 α κ μ x Ω
  set A2 := akmShadowedCoeffA2 α κ μ x Ω
  set A3 := akmShadowedCoeffA3 α κ μ x Ω
  have hA2pow : A2 ^ (μ + (i : ℝ)) = A2 ^ μ * A2 ^ i := by
    rw [rpow_add hA2, rpow_natCast]
  have hpμ : (ascPochhammer ℝ i).eval μ ≠ 0 := (ascPochhammer_pos i μ hμ).ne'
  rw [hA2pow]
  have hsimp : c * (2 / (α * (A2 ^ μ * A2 ^ i)) * ((ascPochhammer ℝ i).eval μ * Real.Gamma μ)) =
      ((2 * A1 * Real.Gamma μ) / (α * A2 ^ μ)) *
        ((ascPochhammer ℝ i).eval x / (i.factorial : ℝ) * (A3 / A2) ^ i) := by
    dsimp [c, A1, A2, A3]
    rw [div_pow]
    field_simp [hα.ne', hpμ, (rpow_pos_of_pos hA2 μ).ne', (pow_pos hA2 i).ne',
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))]
  rw [hsimp, akm_prefactor_identity hα hκ hμ hx hΩ, akm_ratio_A3_A2 hα hκ hμ hx hΩ]

private lemma lintegral_akmShadowedPDF_eq_one {α κ μ x Ω : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hμ : 0 < μ) (hx : 0 < x) (hΩ : 0 < Ω) :
    ∫⁻ γ : ℝ, akmShadowedPDF α κ μ x Ω γ = 1 := by
  have hsplit : ∫⁻ γ : ℝ, akmShadowedPDF α κ μ x Ω γ =
      ∫⁻ γ in Ioi (0 : ℝ), akmShadowedPDF α κ μ x Ω γ := by
    have hcomp : (Ioi (0 : ℝ))ᶜ = Iic (0 : ℝ) := Set.compl_Ioi
    rw [← lintegral_add_compl (akmShadowedPDF α κ μ x Ω) measurableSet_Ioi, hcomp]
    have hzero : EqOn (akmShadowedPDF α κ μ x Ω) 0 (Iic (0 : ℝ)) := by
      intro γ hγ
      simp [akmShadowedPDF, akmShadowedPDFReal_of_nonpos hγ]
    rw [setLIntegral_congr_fun measurableSet_Iic hzero]
    simp only [Pi.zero_apply, lintegral_zero, add_zero]
  rw [hsplit]
  have hcongr : EqOn (akmShadowedPDF α κ μ x Ω)
      (fun (γ : ℝ) ↦ ∑' i : ℕ, ENNReal.ofReal (akmSeriesTerm α κ μ x Ω i γ)) (Ioi (0 : ℝ)) := by
    intro γ hγ
    have hγ' : 0 < γ := hγ
    rw [akmShadowedPDF, akmShadowedPDFReal_eq_tsum hα hκ hμ hx hΩ hγ']
    have hsumm : Summable fun i : ℕ ↦ akmSeriesTerm α κ μ x Ω i γ := by
      set A1 := akmShadowedCoeffA1 α κ μ x Ω
      set A3 := akmShadowedCoeffA3 α κ μ x Ω
      have hk := (kummerM_ofReal_re_hasSum (a := x) (b := μ) (z := A3 * γ ^ (α / 2)) hμ).summable
      have hk' := hk.mul_left
        (A1 * γ ^ (α * μ / 2 - 1) * Real.exp (-akmShadowedCoeffA2 α κ μ x Ω * γ ^ (α / 2)))
      refine hk'.congr fun i ↦ ?_
      unfold akmSeriesTerm
      have hrpow : γ ^ (α * (μ + i) / 2 - 1) = γ ^ (α * μ / 2 - 1) * (γ ^ (α / 2)) ^ i := by
        rw [← rpow_natCast (γ ^ (α / 2)) i, ← rpow_mul hγ'.le, ← rpow_add hγ']
        congr 1; ring
      rw [mul_pow, hrpow]; ring
    exact ENNReal.ofReal_tsum_of_nonneg (fun i ↦ akmSeriesTerm_nonneg hα hκ hμ hx hΩ hγ' i) hsumm
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_tsum (f := fun i (γ : ℝ) ↦ ENNReal.ofReal (akmSeriesTerm α κ μ x Ω i γ))
      (fun i ↦ (ENNReal.measurable_ofReal.comp
        (measurable_akmSeriesTerm α κ μ x Ω i)).aemeasurable)]
  simp_rw [lintegral_akmSeriesTerm_Ioi hα hκ hμ hx hΩ]
  have hz0 := akmHypergeomArg_nonneg hκ hμ hx
  have hz1 := akmHypergeomArg_lt_one hκ hμ hx
  have hbin := (neg_binomial_tsum (x := x) hz0 hz1).mul_left ((x / (μ * κ + x)) ^ x)
  have hnonneg_t : ∀ i : ℕ, 0 ≤ (x / (μ * κ + x)) ^ x *
      ((ascPochhammer ℝ i).eval x / (i.factorial : ℝ) * (akmHypergeomArg κ μ x) ^ i) := by
    intro i
    have hp1 := ascPochhammer_pos i x hx
    positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg_t hbin.summable, hbin.tsum_eq]
  have h1sub : 1 - akmHypergeomArg κ μ x = x / (μ * κ + x) := by
    unfold akmHypergeomArg
    field_simp [(by positivity : 0 < μ * κ + x).ne']
    ring
  rw [h1sub, ← rpow_add (div_pos hx (by positivity)), add_neg_cancel, rpow_zero, ENNReal.ofReal_one]

/-- `akmShadowedMeasure α κ μ x Ω` is a probability measure on `ℝ` whenever
`0 < α`, `0 ≤ κ`, `0 < μ`, `0 < x`, and `0 < Ω`. -/
theorem isProbabilityMeasure_akmShadowedMeasure {α κ μ x Ω : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hμ : 0 < μ) (hx : 0 < x) (hΩ : 0 < Ω) :
    IsProbabilityMeasure (akmShadowedMeasure α κ μ x Ω) := by
  refine ⟨?_⟩
  rw [akmShadowedMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact lintegral_akmShadowedPDF_eq_one hα hκ hμ hx hΩ

/-- The real-valued `(α-κ-μ)`-shadowed density integrates to `1` over `ℝ`. -/
theorem integral_akmShadowedPDFReal_eq_one {α κ μ x Ω : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hμ : 0 < μ) (hx : 0 < x) (hΩ : 0 < Ω) :
    ∫ γ : ℝ, akmShadowedPDFReal α κ μ x Ω γ = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun γ ↦ akmShadowedPDFReal_nonneg α κ μ x Ω γ)
    (measurable_akmShadowedPDFReal α κ μ x Ω).aestronglyMeasurable]
  change (∫⁻ γ : ℝ, akmShadowedPDF α κ μ x Ω γ).toReal = 1
  rw [lintegral_akmShadowedPDF_eq_one hα hκ hμ hx hΩ, ENNReal.toReal_one]

/-- Closed-form double-series CDF of `akmShadowedMeasure α κ m x Ω` for positive integer shape
parameter `m ≥ 1` and `γ > 0`, expressed via the regularized incomplete Gamma expansion
`TauCeti.regularizedGamma_natCast`. -/
theorem cdf_akmShadowedMeasure_eq_tsum_nat {α κ x Ω γ : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hα : 0 < α) (hκ : 0 ≤ κ) (hx : 0 < x) (hΩ : 0 < Ω) (hγ : 0 < γ) :
    cdf (akmShadowedMeasure α κ m x Ω) γ =
      1 - (2 * akmShadowedCoeffA1 α κ m x Ω / α) *
        ∑' i : ℕ, ∑ j ∈ Finset.range (m + i),
          (((ascPochhammer ℝ i).eval x /
              ((ascPochhammer ℝ i).eval (m : ℝ) * (i.factorial : ℝ)) *
              (akmShadowedCoeffA3 α κ m x Ω) ^ i) *
            ((m + i - 1).factorial : ℝ) /
            ((j.factorial : ℝ) * (akmShadowedCoeffA2 α κ m x Ω) ^ (m + i - j))) *
          γ ^ (α * (j : ℝ) / 2) *
          Real.exp (-akmShadowedCoeffA2 α κ m x Ω * γ ^ (α / 2)) := by
  have hμ : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have : IsProbabilityMeasure (akmShadowedMeasure α κ m x Ω) :=
    isProbabilityMeasure_akmShadowedMeasure hα hκ hμ hx hΩ
  rcases akm_coeff_pos hα hκ hμ hx hΩ with ⟨hA1, hA2, hA3⟩
  rw [cdf_eq_real, measureReal_def, akmShadowedMeasure,
    withDensity_apply _ measurableSet_Iic]
  have hsplit : ∫⁻ t in Iic γ, akmShadowedPDF α κ m x Ω t =
      ∫⁻ t in Ioc 0 γ, akmShadowedPDF α κ m x Ω t := by
    have hunion : Iic γ = Iic (0 : ℝ) ∪ Ioc (0 : ℝ) γ := (Iic_union_Ioc_eq_Iic hγ.le).symm
    rw [hunion, lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc (le_refl 0))]
    have hzero : EqOn (akmShadowedPDF α κ m x Ω) 0 (Iic (0 : ℝ)) := by
      intro t ht; simp [akmShadowedPDF, akmShadowedPDFReal_of_nonpos ht]
    rw [setLIntegral_congr_fun measurableSet_Iic hzero]
    simp only [Pi.zero_apply, lintegral_zero, zero_add]
  rw [hsplit]
  have hcongr : EqOn (akmShadowedPDF α κ m x Ω)
      (fun (t : ℝ) ↦ ∑' i : ℕ, ENNReal.ofReal (akmSeriesTerm α κ m x Ω i t)) (Ioc (0 : ℝ) γ) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    rw [akmShadowedPDF, akmShadowedPDFReal_eq_tsum hα hκ hμ hx hΩ ht0]
    have hsumm : Summable fun i : ℕ ↦ akmSeriesTerm α κ m x Ω i t := by
      set A1 := akmShadowedCoeffA1 α κ m x Ω
      set A3 := akmShadowedCoeffA3 α κ m x Ω
      have hk := (kummerM_ofReal_re_hasSum (a := x) (b := m) (z := A3 * t ^ (α / 2)) hμ).summable
      have hk' := hk.mul_left
        (A1 * t ^ (α * m / 2 - 1) * Real.exp (-akmShadowedCoeffA2 α κ m x Ω * t ^ (α / 2)))
      refine hk'.congr fun i ↦ ?_
      unfold akmSeriesTerm
      have hrpow : t ^ (α * ((m : ℝ) + i) / 2 - 1) =
          t ^ (α * (m : ℝ) / 2 - 1) * (t ^ (α / 2)) ^ i := by
        rw [← rpow_natCast (t ^ (α / 2)) i, ← rpow_mul ht0.le, ← rpow_add ht0]
        congr 1; ring
      rw [mul_pow, hrpow]; ring
    exact ENNReal.ofReal_tsum_of_nonneg (fun i ↦ akmSeriesTerm_nonneg hα hκ hμ hx hΩ ht0 i) hsumm
  rw [setLIntegral_congr_fun measurableSet_Ioc hcongr,
    lintegral_tsum (f := fun i (t : ℝ) ↦ ENNReal.ofReal (akmSeriesTerm α κ m x Ω i t))
      (fun i ↦ (ENNReal.measurable_ofReal.comp
        (measurable_akmSeriesTerm α κ m x Ω i)).aemeasurable)]
  set A1 := akmShadowedCoeffA1 α κ m x Ω
  set A2 := akmShadowedCoeffA2 α κ m x Ω
  set A3 := akmShadowedCoeffA3 α κ m x Ω
  set y := A2 * γ ^ (α / 2)
  have hy : 0 < y := mul_pos hA2 (rpow_pos_of_pos hγ (α / 2))
  let fullTerm : ℕ → ℝ := fun i ↦
    (x / ((m : ℝ) * κ + x)) ^ x *
      ((ascPochhammer ℝ i).eval x / (i.factorial : ℝ) * (akmHypergeomArg κ m x) ^ i)
  let tailTerm : ℕ → ℝ := fun i ↦
    (2 * A1 / α) * ∑ j ∈ Finset.range (m + i),
      (((ascPochhammer ℝ i).eval x / ((ascPochhammer ℝ i).eval (m : ℝ) * (i.factorial : ℝ)) *
          A3 ^ i) *
        ((m + i - 1).factorial : ℝ) / ((j.factorial : ℝ) * A2 ^ (m + i - j))) *
      γ ^ (α * (j : ℝ) / 2) * Real.exp (-A2 * γ ^ (α / 2))
  have hreal_eq : ∀ i : ℕ,
      ∫ t in Ioc (0 : ℝ) γ, akmSeriesTerm α κ m x Ω i t = fullTerm i - tailTerm i := by
    intro i
    set k := α / 2
    have hk : 0 < k := half_pos hα
    set c := A1 * ((ascPochhammer ℝ i).eval x /
      ((ascPochhammer ℝ i).eval (m : ℝ) * (i.factorial : ℝ)) * A3 ^ i)
    have heq_f : akmSeriesTerm α κ m x Ω i = fun (t : ℝ) ↦
        c * (t ^ (α * ((m : ℝ) + i) / 2 - 1) * Real.exp (-A2 * t ^ k)) := by
      ext t; unfold akmSeriesTerm; dsimp [c, A1, A2, A3, k]; ring
    rw [heq_f, integral_const_mul]
    have hbij : BijOn (fun (t : ℝ) ↦ A2 * t ^ k) (Ioo 0 γ) (Ioo 0 y) := by
      refine ⟨fun t ht ↦ ⟨mul_pos hA2 (rpow_pos_of_pos ht.1 k),
        mul_lt_mul_of_pos_left (rpow_lt_rpow ht.1.le ht.2 hk) hA2⟩, ?_, ?_⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        exact rpow_left_injOn hk.ne' ht₁.1.le ht₂.1.le (mul_left_cancel₀ hA2.ne' heq)
      · intro u hu
        refine ⟨(u / A2) ^ k⁻¹, ⟨rpow_pos_of_pos (div_pos hu.1 hA2) k⁻¹, ?_⟩, ?_⟩
        · have hlt1 : u / A2 < γ ^ k := (div_lt_iff₀ hA2).mpr (by simpa [y, mul_comm] using hu.2)
          calc
            (u / A2) ^ k⁻¹ < (γ ^ k) ^ k⁻¹ :=
              rpow_lt_rpow (div_pos hu.1 hA2).le hlt1 (inv_pos.mpr hk)
            _ = γ := by rw [← rpow_mul hγ.le, mul_inv_cancel₀ hk.ne', rpow_one]
        · dsimp only
          rw [← rpow_mul (div_pos hu.1 hA2).le, inv_mul_cancel₀ hk.ne', rpow_one,
            mul_div_cancel₀ _ hA2.ne']
    have hderiv : ∀ t ∈ Ioo (0 : ℝ) γ,
        HasDerivWithinAt (fun (s : ℝ) ↦ A2 * s ^ k) (k * A2 * t ^ (k - 1)) (Ioo 0 γ) t := by
      intro t ht
      have hd1 := ((Real.hasDerivAt_rpow_const (p := k) (Or.inl ht.1.ne')).const_mul A2)
      convert hd1.hasDerivWithinAt using 1; ring
    have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hbij.injOn
      (fun (u : ℝ) ↦ u ^ (((m + i : ℕ) : ℝ) - 1) * Real.exp (-u))
    rw [hbij.image_eq] at hcv
    have hgamma_inc : ∫ u in Ioo 0 y, u ^ (((m + i : ℕ) : ℝ) - 1) * Real.exp (-u) =
        TauCeti.lowerIncompleteGamma (m + i : ℕ) y := by
      rw [TauCeti.lowerIncompleteGamma_eq_integral hy.le,
        intervalIntegral.integral_of_le hy.le, integral_Ioc_eq_integral_Ioo]
    rw [hgamma_inc] at hcv
    have heq_in : EqOn
        (fun (t : ℝ) ↦ |k * A2 * t ^ (k - 1)| •
          ((A2 * t ^ k) ^ (((m + i : ℕ) : ℝ) - 1) * Real.exp (-(A2 * t ^ k))))
        (fun (t : ℝ) ↦ (k * A2 ^ (m + i)) *
          (t ^ (α * ((m : ℝ) + i) / 2 - 1) * Real.exp (-A2 * t ^ k)))
        (Ioo 0 γ) := by
      intro t ht
      dsimp only
      have ht0 : 0 < t := ht.1
      have hpos : 0 ≤ k * A2 * t ^ (k - 1) := by positivity
      rw [smul_eq_mul, abs_of_nonneg hpos, mul_rpow hA2.le (rpow_nonneg ht0.le k),
        ← rpow_mul ht0.le]
      have hp1 : A2 * A2 ^ (((m + i : ℕ) : ℝ) - 1) = A2 ^ (m + i) := by
        nth_rw 1 [← rpow_one A2]
        rw [← rpow_add hA2, add_sub_cancel, rpow_natCast]
      have hp2 : t ^ (k - 1) * t ^ (k * (((m + i : ℕ) : ℝ) - 1)) =
          t ^ (α * ((m : ℝ) + i) / 2 - 1) := by
        rw [← rpow_add ht0]
        congr 1; dsimp [k]; push_cast; ring
      calc
        k * A2 * t ^ (k - 1) *
            (A2 ^ (((m + i : ℕ) : ℝ) - 1) * t ^ (k * (((m + i : ℕ) : ℝ) - 1)) *
              Real.exp (-(A2 * t ^ k)))
          = (k * (A2 * A2 ^ (((m + i : ℕ) : ℝ) - 1))) *
              (t ^ (k - 1) * t ^ (k * (((m + i : ℕ) : ℝ) - 1)) *
                Real.exp (-A2 * t ^ k)) := by
            simp only [mul_assoc, mul_left_comm, neg_mul]
        _ = (k * A2 ^ (m + i)) *
              (t ^ (α * ((m : ℝ) + i) / 2 - 1) * Real.exp (-A2 * t ^ k)) := by rw [hp1, hp2]
    rw [setIntegral_congr_fun measurableSet_Ioo heq_in, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo] at hcv
    have hkA2 : k * A2 ^ (m + i) ≠ 0 := by positivity
    have hJ : ∫ t in Ioc 0 γ, t ^ (α * ((m : ℝ) + i) / 2 - 1) * Real.exp (-A2 * t ^ k) =
        TauCeti.lowerIncompleteGamma (m + i : ℕ) y / (k * A2 ^ (m + i)) :=
      eq_div_of_mul_eq hkA2 (by rw [mul_comm]; exact hcv.symm)
    rw [hJ]
    have hreg := TauCeti.regularizedGamma_natCast (n := m + i) (by omega) hy.le
    have hreg_div := TauCeti.regularizedGamma_eq_div (m + i : ℕ) y
    have hΓ_nat : Real.Gamma ((m + i : ℕ) : ℝ) = ((m + i - 1).factorial : ℝ) := by
      have hmi : ((m + i : ℕ) : ℝ) = ((m + i - 1 : ℕ) : ℝ) + 1 := by
        have : m + i = (m + i - 1) + 1 := by omega
        exact_mod_cast this
      rw [hmi, Real.Gamma_nat_eq_factorial]
    have hΓ_ne : Real.Gamma ((m + i : ℕ) : ℝ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
    have hlow : TauCeti.lowerIncompleteGamma (m + i : ℕ) y =
        ((m + i - 1).factorial : ℝ) *
          (1 - Real.exp (-y) * ∑ j ∈ Finset.range (m + i), y ^ j / (j.factorial : ℝ)) := by
      rw [← div_mul_cancel₀ (TauCeti.lowerIncompleteGamma (m + i : ℕ) y) hΓ_ne,
        ← hreg_div, hreg, hΓ_nat, mul_comm]
    rw [hlow]
    have hfull_eq : c * (((m + i - 1).factorial : ℝ) / (k * A2 ^ (m + i))) = fullTerm i := by
      have hΓ_eq2 : ((m + i - 1).factorial : ℝ) =
          (ascPochhammer ℝ i).eval (m : ℝ) * Real.Gamma (m : ℝ) := by
        rw [← hΓ_nat, Nat.cast_add, gamma_add_nat_eq_ascPochhammer_mul hμ i]
      rw [hΓ_eq2]
      have hpμ : (ascPochhammer ℝ i).eval (m : ℝ) ≠ 0 := (ascPochhammer_pos i (m : ℝ) hμ).ne'
      have hA2p : A2 ^ (m + i) = A2 ^ (m : ℝ) * A2 ^ i := by
        rw [pow_add, ← rpow_natCast A2 m]
      rw [hA2p]
      have hsimp2 : c * (((ascPochhammer ℝ i).eval (m : ℝ) * Real.Gamma (m : ℝ)) /
          (k * (A2 ^ (m : ℝ) * A2 ^ i))) =
          ((2 * A1 * Real.Gamma (m : ℝ)) / (α * A2 ^ (m : ℝ))) *
            ((ascPochhammer ℝ i).eval x / (i.factorial : ℝ) * (A3 / A2) ^ i) := by
        dsimp [c, A1, A2, A3, k]
        rw [div_pow]
        field_simp [hα.ne', hpμ, (rpow_pos_of_pos hA2 (m : ℝ)).ne', (pow_pos hA2 i).ne',
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))]
      rw [hsimp2, akm_prefactor_identity hα hκ hμ hx hΩ, akm_ratio_A3_A2 hα hκ hμ hx hΩ]
    have htail_eq : c * (((m + i - 1).factorial : ℝ) *
        (Real.exp (-y) * ∑ j ∈ Finset.range (m + i), y ^ j / (j.factorial : ℝ)) /
          (k * A2 ^ (m + i))) = tailTerm i := by
      dsimp [tailTerm, c, k, y]
      rw [← mul_div_assoc, ← mul_assoc]
      simp only [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m + i := Nat.le_of_lt (Finset.mem_range.mp hj)
      have hA2_split : A2 ^ (m + i) = A2 ^ j * A2 ^ (m + i - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjm]
      rw [mul_pow, ← rpow_natCast (γ ^ (α / 2)) j, ← rpow_mul hγ.le, hA2_split]
      have harg : α / 2 * (j : ℝ) = α * (j : ℝ) / 2 := by ring
      rw [harg]
      field_simp [hα.ne', (pow_pos hA2 j).ne', (pow_pos hA2 (m + i - j)).ne',
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]
    calc
      c * (((m + i - 1).factorial : ℝ) *
          (1 - Real.exp (-y) * ∑ j ∈ Finset.range (m + i), y ^ j / (j.factorial : ℝ)) /
            (k * A2 ^ (m + i)))
        = c * (((m + i - 1).factorial : ℝ) / (k * A2 ^ (m + i))) -
            c * (((m + i - 1).factorial : ℝ) *
              (Real.exp (-y) * ∑ j ∈ Finset.range (m + i), y ^ j / (j.factorial : ℝ)) /
                (k * A2 ^ (m + i))) := by ring
      _ = fullTerm i - tailTerm i := by rw [hfull_eq, htail_eq]
  have hterm_eq : ∀ i : ℕ,
      ∫⁻ t in Ioc (0 : ℝ) γ, ENNReal.ofReal (akmSeriesTerm α κ m x Ω i t) =
        ENNReal.ofReal (fullTerm i - tailTerm i) := by
    intro i
    have hsub_le : Ioc (0 : ℝ) γ ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
    have hfin_Ioc : ∫⁻ t in Ioc (0 : ℝ) γ, ENNReal.ofReal (akmSeriesTerm α κ m x Ω i t) < ⊤ :=
      lt_of_le_of_lt (lintegral_mono_set hsub_le)
        (by rw [lintegral_akmSeriesTerm_Ioi hα hκ hμ hx hΩ i]; exact ENNReal.ofReal_lt_top)
    have hnonneg_Ioc : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc (0 : ℝ) γ),
        0 ≤ akmSeriesTerm α κ m x Ω i t := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun t ht ↦ akmSeriesTerm_nonneg hα hκ hμ hx hΩ ht.1 i
    rw [← hreal_eq i, integral_eq_lintegral_of_nonneg_ae hnonneg_Ioc
      (measurable_akmSeriesTerm α κ m x Ω i).aestronglyMeasurable,
      ENNReal.ofReal_toReal hfin_Ioc.ne]
  simp_rw [hterm_eq]
  have hfull_nonneg : ∀ i : ℕ, 0 ≤ fullTerm i := by
    intro i; dsimp [fullTerm]
    have hz0 := akmHypergeomArg_nonneg hκ hμ hx
    have hp1 := ascPochhammer_pos i x hx
    positivity
  have htail_nonneg : ∀ i : ℕ, 0 ≤ tailTerm i := by
    intro i; dsimp [tailTerm]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
    have hp1 := ascPochhammer_pos i x hx
    have hp2 := ascPochhammer_pos i (m : ℝ) hμ
    positivity
  have hdiff_nonneg : ∀ i : ℕ, 0 ≤ fullTerm i - tailTerm i := by
    intro i
    have hnonneg_Ioc : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc (0 : ℝ) γ),
        0 ≤ akmSeriesTerm α κ m x Ω i t := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun t ht ↦ akmSeriesTerm_nonneg hα hκ hμ hx hΩ ht.1 i
    have hlin : 0 ≤ ∫ t in Ioc (0 : ℝ) γ, akmSeriesTerm α κ m x Ω i t :=
      integral_nonneg_of_ae hnonneg_Ioc
    rw [hreal_eq i] at hlin
    exact hlin
  have hfull_sum : HasSum fullTerm 1 := by
    have hz0 := akmHypergeomArg_nonneg hκ hμ hx
    have hz1 := akmHypergeomArg_lt_one hκ hμ hx
    have hbin := (neg_binomial_tsum (x := x) hz0 hz1).mul_left ((x / ((m : ℝ) * κ + x)) ^ x)
    have h1sub : 1 - akmHypergeomArg κ m x = x / ((m : ℝ) * κ + x) := by
      unfold akmHypergeomArg; field_simp [(by positivity : 0 < (m : ℝ) * κ + x).ne']; ring
    rw [h1sub, ← rpow_add (div_pos hx (by positivity)), add_neg_cancel, rpow_zero] at hbin
    exact hbin
  have htail_summ : Summable tailTerm :=
    Summable.of_nonneg_of_le htail_nonneg (fun i ↦ by linarith [hdiff_nonneg i]) hfull_sum.summable
  have hdiff_sum : HasSum (fun i ↦ fullTerm i - tailTerm i) (1 - ∑' i, tailTerm i) :=
    hfull_sum.sub htail_summ.hasSum
  rw [← ENNReal.ofReal_tsum_of_nonneg hdiff_nonneg hdiff_sum.summable, hdiff_sum.tsum_eq,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (by
      have := hdiff_sum.tsum_eq ▸ tsum_nonneg hdiff_nonneg
      linarith))]
  dsimp [tailTerm]
  rw [tsum_mul_left]

/-- Reduction of `akmShadowedPDFReal` at `κ = 0`, `μ = 1` to `TauCeti.Probability.weibullPDFReal`
with shape `α / 2` and scale `Ω / Real.Gamma (1 + 2 / α)`. -/
theorem akmShadowedPDFReal_kappa_zero_mu_one_eq_weibull {α x Ω γ : ℝ}
    (hα : 0 < α) (hx : 0 < x) (hΩ : 0 < Ω) (hγ : 0 < γ) :
    akmShadowedPDFReal α 0 1 x Ω γ =
      TauCeti.Probability.weibullPDFReal (α / 2) (Ω / Real.Gamma (1 + 2 / α)) γ := by
  have hΓ1 : 0 < Real.Gamma (1 + 2 / α) := Real.Gamma_pos_of_pos (by positivity)
  have hxx : x ^ x ≠ 0 := (rpow_pos_of_pos hx x).ne'
  have hd : akmShadowedScale α 0 1 x = (Real.Gamma (1 + 2 / α)) ^ (-(α / 2)) := by
    unfold akmShadowedScale
    split_ifs with h
    · have h0 : (1 : ℝ) * 0 / (1 * 0 + x) = 0 := by simp
      rw [h0, ordinaryHypergeometric_zero]
      simp only [mul_zero, zero_add, Real.Gamma_one, mul_one]
      rw [div_mul_cancel_left₀ hxx, inv_rpow hΓ1.le, ← rpow_neg hΓ1.le]
    · exact absurd ⟨hα, le_rfl, zero_lt_one, hx⟩ h
  have hA3 : akmShadowedCoeffA3 α 0 1 x Ω = 0 := by
    unfold akmShadowedCoeffA3; simp
  have hd_Ω : akmShadowedScale α 0 1 x * Ω ^ (α / 2) =
      (Ω / Real.Gamma (1 + 2 / α)) ^ (α / 2) := by
    rw [div_rpow hΩ.le hΓ1.le, hd, rpow_neg hΓ1.le, ← div_eq_inv_mul]
  unfold akmShadowedPDFReal
  split_ifs with h
  · rw [hA3, zero_mul, Complex.ofReal_zero, Complex.kummerM_zero_right, Complex.one_re, mul_one,
      TauCeti.Probability.weibullPDFReal_of_pos (half_pos hα) (div_pos hΩ hΓ1) hγ]
    unfold akmShadowedCoeffA1 akmShadowedCoeffA2
    dsimp only
    simp only [mul_zero, zero_add, rpow_one, Real.Gamma_one, mul_one]
    rw [hd_Ω, div_rpow hγ.le (div_pos hΩ hΓ1).le]
    have hΩ_id : Ω ^ (-(α / 2)) = (Ω ^ (α / 2))⁻¹ := rpow_neg hΩ.le (α / 2)
    rw [hΩ_id, hd, rpow_neg hΓ1.le, div_rpow hΩ.le hΓ1.le]
    have h12 : 1 + 2 / α = (α + 2) / α := by field_simp [hα.ne']
    rw [h12] at hΓ1
    have hΓ1_ne : Real.Gamma ((α + 2) / α) ≠ 0 := hΓ1.ne'
    have hΓ1p_ne : (Real.Gamma ((α + 2) / α)) ^ (α / 2) ≠ 0 :=
      (rpow_pos_of_pos hΓ1 (α / 2)).ne'
    have hΩp_ne : Ω ^ (α / 2) ≠ 0 := (rpow_pos_of_pos hΩ (α / 2)).ne'
    rw [h12]
    field_simp [hα.ne', hxx, hΓ1_ne, hΩp_ne, hΓ1p_ne]
    set Γ := Real.Gamma ((α + 2) / α)
    have h_exp : (Γ * γ / Ω) ^ (α / 2) =
        Γ ^ (α / 2) * γ ^ (α / 2) / Ω ^ (α / 2) := by
      rw [div_rpow (mul_nonneg hΓ1.le hγ.le) hΩ.le, mul_rpow hΓ1.le hγ.le]
    have hΩ_pow : Ω * Ω ^ ((α - 2) / 2) = Ω ^ (α / 2) := by
      nth_rw 1 [← rpow_one Ω]
      rw [← rpow_add hΩ]
      congr 1; ring
    have hΓ_pow : Γ ^ (α / 2) / Γ ^ ((α - 2) / 2) = Γ := by
      rw [← rpow_sub hΓ1]
      have : α / 2 - (α - 2) / 2 = 1 := by ring
      rw [this, rpow_one]
    rw [h_exp, div_rpow hΩ.le hΓ1.le]
    calc
      Γ ^ (α / 2) * Real.exp (-(Γ ^ (α / 2) * γ ^ (α / 2) / Ω ^ (α / 2))) * Ω *
          (Ω ^ ((α - 2) / 2) / Γ ^ ((α - 2) / 2))
        = (Ω * Ω ^ ((α - 2) / 2)) * (Γ ^ (α / 2) / Γ ^ ((α - 2) / 2)) *
            Real.exp (-(Γ ^ (α / 2) * γ ^ (α / 2) / Ω ^ (α / 2))) := by ring
      _ = Ω ^ (α / 2) * Γ * Real.exp (-(Γ ^ (α / 2) * γ ^ (α / 2) / Ω ^ (α / 2))) := by
          rw [hΩ_pow, hΓ_pow]
  · exact absurd ⟨hα, le_rfl, zero_lt_one, hx, hΩ, hγ⟩ h

/-- Reduction of `akmShadowedPDFReal` at `α = 2`, `κ = 0`, `μ = 1` to the standard Rayleigh
power density `TauCeti.Probability.weibullPDFReal 1 Ω γ`. -/
theorem akmShadowedPDFReal_rayleigh {x Ω γ : ℝ} (hx : 0 < x) (hΩ : 0 < Ω) (hγ : 0 < γ) :
    akmShadowedPDFReal 2 0 1 x Ω γ = TauCeti.Probability.weibullPDFReal 1 Ω γ := by
  rw [akmShadowedPDFReal_kappa_zero_mu_one_eq_weibull two_pos hx hΩ hγ]
  have h2 : (2 : ℝ) / 2 = 1 := div_self two_ne_zero
  rw [h2, one_add_one_eq_two, Real.Gamma_two, div_one]

/-- Reduction of `akmShadowedPDFReal` at `α = 2`, `κ = 0`, `μ = m > 0` to the Gamma power
density `(m / Ω) ^ m / Real.Gamma m * γ ^ (m - 1) * Real.exp (-(m / Ω) * γ)` of a squared
Nakagami-`m` fading envelope. -/
theorem akmShadowedPDFReal_nakagami {m x Ω γ : ℝ}
    (hm : 0 < m) (hx : 0 < x) (hΩ : 0 < Ω) (hγ : 0 < γ) :
    akmShadowedPDFReal 2 0 m x Ω γ =
      (m / Ω) ^ m / Real.Gamma m * γ ^ (m - 1) * Real.exp (-(m / Ω) * γ) := by
  have hΓ : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hxx : x ^ x ≠ 0 := (rpow_pos_of_pos hx x).ne'
  have hd : akmShadowedScale 2 0 m x = m⁻¹ := by
    unfold akmShadowedScale
    split_ifs with h
    · have h0 : m * 0 / (m * 0 + x) = 0 := by simp
      have h2 : (2 : ℝ) / 2 = 1 := div_self two_ne_zero
      rw [h0, ordinaryHypergeometric_zero, h2, rpow_one]
      simp only [mul_zero, zero_add, mul_one]
      rw [Real.Gamma_add_one hm.ne']
      field_simp [hm.ne', hΓ, hxx]
    · exact absurd ⟨two_pos, le_rfl, hm, hx⟩ h
  have hA3 : akmShadowedCoeffA3 2 0 m x Ω = 0 := by
    unfold akmShadowedCoeffA3; simp
  unfold akmShadowedPDFReal
  split_ifs with h
  · rw [hA3, zero_mul, Complex.ofReal_zero, Complex.kummerM_zero_right, Complex.one_re, mul_one]
    unfold akmShadowedCoeffA1 akmShadowedCoeffA2
    dsimp only
    simp only [mul_zero, zero_add]
    have h2 : (2 : ℝ) / 2 = 1 := div_self two_ne_zero
    have h2m : 2 * m / 2 = m := by ring
    rw [hd, h2, h2m, rpow_one, rpow_one, inv_rpow hm.le, div_rpow hm.le hΩ.le,
      rpow_neg hΩ.le m]
    have hΩm : Ω ^ m ≠ 0 := (rpow_pos_of_pos hΩ m).ne'
    have hmm : m ^ m ≠ 0 := (rpow_pos_of_pos hm m).ne'
    field_simp [hm.ne', hΓ, hxx, hΩm, hmm]
  · exact absurd ⟨two_pos, le_rfl, hm, hx, hΩ, hγ⟩ h

end ProbabilityTheory

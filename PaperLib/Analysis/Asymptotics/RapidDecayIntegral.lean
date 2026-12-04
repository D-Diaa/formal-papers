module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rapid-Decay Exponential Integrals and Integration-by-Parts Asymptotics

This file develops integration-by-parts identities, remainder bounds, and asymptotic formulas for
one-dimensional exponential integrals of the form `∫ y in Set.Ioi x, Complex.exp (μ * h y)` and
their real counterparts `∫ y in Set.Ioi x, Real.exp (μ * h y)`.

Integrating `d/dy (exp (μ * h y) / (μ * h' y))` yields the exact identity
`∫ y in Set.Ioi x, exp (μ * h y) = -(exp (μ * h x) / (μ * h' x)) + μ⁻¹ * ∫ y in Set.Ioi x, ...`,
together with norm remainder estimates, an asymptotic equivalence theorem under `h'' / h'^2 → 0`
and a real exponential comparison bound, a self-contained real decreasing-phase version deriving
integrability, decay, and the comparison bound directly, and explicit positive and negative
sharpness witnesses.

All declarations in this file depend only on standard Lean axioms.
-/

open Filter MeasureTheory Set
open scoped Topology

public section

namespace Asymptotics

private lemma hasDerivAt_cexp_mul_div {h h' h'' : ℝ → ℂ} {μ : ℂ} {y : ℝ} (hμ : μ ≠ 0)
    (hh : HasDerivAt h (h' y) y) (hh' : HasDerivAt h' (h'' y) y) (hh'_ne : h' y ≠ 0) :
    HasDerivAt (fun t ↦ Complex.exp (μ * h t) / (μ * h' t))
      (Complex.exp (μ * h y) - μ⁻¹ * (Complex.exp (μ * h y) * h'' y / (h' y) ^ 2)) y := by
  have hexp : HasDerivAt (fun t ↦ Complex.exp (μ * h t))
      (Complex.exp (μ * h y) * (μ * h' y)) y := by
    have hcomp := HasDerivAt.scomp y (Complex.hasDerivAt_exp (μ * h y)) (hh.const_mul μ)
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hcomp
  have hden : HasDerivAt (fun t ↦ μ * h' t) (μ * h'' y) y := hh'.const_mul μ
  have hden_ne : μ * h' y ≠ 0 := mul_ne_zero hμ hh'_ne
  have hdiv := hexp.div hden hden_ne
  convert hdiv using 1
  field_simp [hμ, hh'_ne]

private lemma continuousOn_cexp_comp_of_hasDerivAt {h h' : ℝ → ℂ} {μ : ℂ} {s : Set ℝ}
    (hh : ∀ y ∈ s, HasDerivAt h (h' y) y) :
    ContinuousOn (fun y ↦ Complex.exp (μ * h y)) s := by
  have hcont : ContinuousOn h s := fun y hy ↦ (hh y hy).continuousAt.continuousWithinAt
  exact (continuousOn_const.mul hcont).cexp

private lemma continuousOn_cexp_comp_rem_of_hasDerivAt {h h' h'' : ℝ → ℂ} {μ : ℂ} {s : Set ℝ}
    (hh : ∀ y ∈ s, HasDerivAt h (h' y) y) (hh' : ∀ y ∈ s, HasDerivAt h' (h'' y) y)
    (hh'_ne : ∀ y ∈ s, h' y ≠ 0) (hh'' : ContinuousOn h'' s) :
    ContinuousOn (fun y ↦ Complex.exp (μ * h y) * h'' y / (h' y) ^ 2) s := by
  have hcont_exp := continuousOn_cexp_comp_of_hasDerivAt (μ := μ) hh
  have hcont_h' : ContinuousOn h' s := fun y hy ↦ (hh' y hy).continuousAt.continuousWithinAt
  exact (hcont_exp.mul hh'').div (hcont_h'.pow 2) (fun y hy ↦ pow_ne_zero 2 (hh'_ne y hy))

/-- Integration by parts for `Complex.exp (μ * h y)` over a compact interval `[a, b]`. -/
theorem intervalIntegral_cexp_comp_eq_sub_integral {h h' h'' : ℝ → ℂ} {μ : ℂ} {a b : ℝ}
    (hab : a ≤ b) (hμ : μ ≠ 0) (hh : ∀ y ∈ Icc a b, HasDerivAt h (h' y) y)
    (hh' : ∀ y ∈ Icc a b, HasDerivAt h' (h'' y) y) (hh'_ne : ∀ y ∈ Icc a b, h' y ≠ 0)
    (hh'' : ContinuousOn h'' (Icc a b)) :
    ∫ y in a..b, Complex.exp (μ * h y) =
      Complex.exp (μ * h b) / (μ * h' b) - Complex.exp (μ * h a) / (μ * h' a) +
        μ⁻¹ * ∫ y in a..b, Complex.exp (μ * h y) * h'' y / (h' y) ^ 2 := by
  have hderiv : ∀ y ∈ uIcc a b,
      HasDerivAt (fun t ↦ Complex.exp (μ * h t) / (μ * h' t))
        (Complex.exp (μ * h y) - μ⁻¹ * (Complex.exp (μ * h y) * h'' y / (h' y) ^ 2)) y := by
    intro y hy
    rw [uIcc_of_le hab] at hy
    exact hasDerivAt_cexp_mul_div hμ (hh y hy) (hh' y hy) (hh'_ne y hy)
  have hint₁ : IntervalIntegrable (fun y ↦ Complex.exp (μ * h y)) volume a b :=
    (continuousOn_cexp_comp_of_hasDerivAt hh).intervalIntegrable_of_Icc hab
  have hint₂ : IntervalIntegrable
      (fun y ↦ Complex.exp (μ * h y) * h'' y / (h' y) ^ 2) volume a b :=
    (continuousOn_cexp_comp_rem_of_hasDerivAt hh hh' hh'_ne hh'').intervalIntegrable_of_Icc hab
  have hintF' : IntervalIntegrable
      (fun y ↦ Complex.exp (μ * h y) - μ⁻¹ * (Complex.exp (μ * h y) * h'' y / (h' y) ^ 2))
      volume a b := hint₁.sub (hint₂.const_mul μ⁻¹)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintF'
  rw [intervalIntegral.integral_sub hint₁ (hint₂.const_mul μ⁻¹),
    intervalIntegral.integral_const_mul] at hftc
  exact eq_add_of_sub_eq hftc

/-- Integration by parts for `Complex.exp (μ * h y)` over `(x, ∞)` when the boundary term
`Complex.exp (μ * h b) / (μ * h' b)` vanishes as `b → +∞`. -/
theorem integral_Ioi_cexp_comp_eq_neg_div_add {h h' h'' : ℝ → ℂ} {μ : ℂ} {x : ℝ}
    (hμ : μ ≠ 0) (hh : ∀ y ∈ Ici x, HasDerivAt h (h' y) y)
    (hh' : ∀ y ∈ Ici x, HasDerivAt h' (h'' y) y) (hh'_ne : ∀ y ∈ Ici x, h' y ≠ 0)
    (hint₁ : IntegrableOn (fun y ↦ Complex.exp (μ * h y)) (Ioi x))
    (hint₂ : IntegrableOn (fun y ↦ Complex.exp (μ * h y) * h'' y / (h' y) ^ 2) (Ioi x))
    (hF_tendsto : Tendsto (fun b ↦ Complex.exp (μ * h b) / (μ * h' b)) atTop (𝓝 0)) :
    ∫ y in Ioi x, Complex.exp (μ * h y) =
      -(Complex.exp (μ * h x) / (μ * h' x)) +
        μ⁻¹ * ∫ y in Ioi x, Complex.exp (μ * h y) * h'' y / (h' y) ^ 2 := by
  have hderiv : ∀ y ∈ Ici x,
      HasDerivAt (fun t ↦ Complex.exp (μ * h t) / (μ * h' t))
        (Complex.exp (μ * h y) - μ⁻¹ * (Complex.exp (μ * h y) * h'' y / (h' y) ^ 2)) y :=
    fun y hy ↦ hasDerivAt_cexp_mul_div hμ (hh y hy) (hh' y hy) (hh'_ne y hy)
  have hintF' : IntegrableOn
      (fun y ↦ Complex.exp (μ * h y) - μ⁻¹ * (Complex.exp (μ * h y) * h'' y / (h' y) ^ 2))
      (Ioi x) := hint₁.sub (hint₂.const_mul μ⁻¹)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hintF' hF_tendsto
  rw [integral_sub hint₁ (hint₂.const_mul μ⁻¹), integral_const_mul, zero_sub] at hftc
  exact eq_add_of_sub_eq hftc

/-- Remainder norm bound for the improper integration-by-parts expansion of `Complex.exp (μ * h y)`.
-/
theorem norm_integral_Ioi_cexp_comp_add_div_le {h h' h'' : ℝ → ℂ} {μ : ℂ} {x : ℝ}
    (hμ : μ ≠ 0) (hh : ∀ y ∈ Ici x, HasDerivAt h (h' y) y)
    (hh' : ∀ y ∈ Ici x, HasDerivAt h' (h'' y) y) (hh'_ne : ∀ y ∈ Ici x, h' y ≠ 0)
    (hint₁ : IntegrableOn (fun y ↦ Complex.exp (μ * h y)) (Ioi x))
    (hint₂ : IntegrableOn (fun y ↦ Complex.exp (μ * h y) * h'' y / (h' y) ^ 2) (Ioi x))
    (hF_tendsto : Tendsto (fun b ↦ Complex.exp (μ * h b) / (μ * h' b)) atTop (𝓝 0)) :
    ‖(∫ y in Ioi x, Complex.exp (μ * h y)) + Complex.exp (μ * h x) / (μ * h' x)‖ ≤
      ‖μ‖⁻¹ * ∫ y in Ioi x, Real.exp ((μ * h y).re) * ‖h'' y / (h' y) ^ 2‖ := by
  have hibp := integral_Ioi_cexp_comp_eq_neg_div_add hμ hh hh' hh'_ne hint₁ hint₂ hF_tendsto
  have hsub : (∫ y in Ioi x, Complex.exp (μ * h y)) + Complex.exp (μ * h x) / (μ * h' x) =
      μ⁻¹ * ∫ y in Ioi x, Complex.exp (μ * h y) * h'' y / (h' y) ^ 2 := by
    rw [hibp]
    ring
  rw [hsub, norm_mul, norm_inv]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg μ))
  calc
    ‖∫ y in Ioi x, Complex.exp (μ * h y) * h'' y / (h' y) ^ 2‖
        ≤ ∫ y in Ioi x, ‖Complex.exp (μ * h y) * h'' y / (h' y) ^ 2‖ :=
      MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ y in Ioi x, Real.exp ((μ * h y).re) * ‖h'' y / (h' y) ^ 2‖ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [mul_div_assoc, norm_mul, Complex.norm_exp]

/-- Uniform remainder bound when `‖h'' y / (h' y) ^ 2‖ ≤ δ` on `(x, ∞)`. -/
theorem norm_integral_Ioi_cexp_comp_add_div_le_of_bound {h h' h'' : ℝ → ℂ} {μ : ℂ} {x δ : ℝ}
    (hμ : μ ≠ 0) (hh : ∀ y ∈ Ici x, HasDerivAt h (h' y) y)
    (hh' : ∀ y ∈ Ici x, HasDerivAt h' (h'' y) y) (hh'_ne : ∀ y ∈ Ici x, h' y ≠ 0)
    (hint₁ : IntegrableOn (fun y ↦ Complex.exp (μ * h y)) (Ioi x))
    (hint₂ : IntegrableOn (fun y ↦ Complex.exp (μ * h y) * h'' y / (h' y) ^ 2) (Ioi x))
    (hF_tendsto : Tendsto (fun b ↦ Complex.exp (μ * h b) / (μ * h' b)) atTop (𝓝 0))
    (hbound : ∀ y ∈ Ioi x, ‖h'' y / (h' y) ^ 2‖ ≤ δ) :
    ‖(∫ y in Ioi x, Complex.exp (μ * h y)) + Complex.exp (μ * h x) / (μ * h' x)‖ ≤
      (δ / ‖μ‖) * ∫ y in Ioi x, Real.exp ((μ * h y).re) := by
  have hle := norm_integral_Ioi_cexp_comp_add_div_le hμ hh hh' hh'_ne hint₁ hint₂ hF_tendsto
  have hint_lhs :
      IntegrableOn (fun y ↦ Real.exp ((μ * h y).re) * ‖h'' y / (h' y) ^ 2‖) (Ioi x) := by
    have hnorm :
        IntegrableOn (fun y ↦ ‖Complex.exp (μ * h y) * h'' y / (h' y) ^ 2‖) (Ioi x) :=
      hint₂.norm
    refine hnorm.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [mul_div_assoc, norm_mul, Complex.norm_exp]
  have hint_rhs : IntegrableOn (fun y ↦ Real.exp ((μ * h y).re) * δ) (Ioi x) := by
    have hnorm : IntegrableOn (fun y ↦ ‖Complex.exp (μ * h y)‖) (Ioi x) := hint₁.norm
    have hexp : IntegrableOn (fun y ↦ Real.exp ((μ * h y).re)) (Ioi x) :=
      hnorm.congr_fun (fun y _ ↦ Complex.norm_exp (μ * h y)) measurableSet_Ioi
    exact hexp.mul_const δ
  have hmono : ∫ y in Ioi x, Real.exp ((μ * h y).re) * ‖h'' y / (h' y) ^ 2‖ ≤
      ∫ y in Ioi x, Real.exp ((μ * h y).re) * δ := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun y hy ↦ ?_
    exact mul_le_mul_of_nonneg_left (hbound y hy) (Real.exp_pos _).le
  have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (norm_nonneg μ))
  rw [integral_mul_const] at hmul
  calc
    ‖(∫ y in Ioi x, Complex.exp (μ * h y)) + Complex.exp (μ * h x) / (μ * h' x)‖
        ≤ ‖μ‖⁻¹ * ∫ y in Ioi x, Real.exp ((μ * h y).re) * ‖h'' y / (h' y) ^ 2‖ := hle
    _ ≤ ‖μ‖⁻¹ * ((∫ y in Ioi x, Real.exp ((μ * h y).re)) * δ) := hmul
    _ = (δ / ‖μ‖) * ∫ y in Ioi x, Real.exp ((μ * h y).re) := by ring

/-- Asymptotic equivalence `∫ y in Ioi x, exp (μ * h y) ~ -(exp (μ * h x) / (μ * h' x))` as
`x → +∞`, assuming `h'' / (h')^2 → 0` and a real exponential tail comparison bound. -/
theorem tendsto_integral_Ioi_cexp_comp_div_eq_one {h h' h'' : ℝ → ℂ} {μ : ℂ} {x₀ : ℝ}
    (hμ : μ ≠ 0) (hh : ∀ y ∈ Ici x₀, HasDerivAt h (h' y) y)
    (hh' : ∀ y ∈ Ici x₀, HasDerivAt h' (h'' y) y) (hh'_ne : ∀ y ∈ Ici x₀, h' y ≠ 0)
    (hh'' : ContinuousOn h'' (Ici x₀))
    (hint₁ : IntegrableOn (fun y ↦ Complex.exp (μ * h y)) (Ioi x₀))
    (hF_tendsto : Tendsto (fun b ↦ Complex.exp (μ * h b) / (μ * h' b)) atTop (𝓝 0))
    (h_ratio : Tendsto (fun y ↦ h'' y / (h' y) ^ 2) atTop (𝓝 0))
    (h_comp : ∃ C : ℝ, ∀ᶠ x in atTop,
      ∫ y in Ioi x, Real.exp ((μ * h y).re) ≤ C * ‖Complex.exp (μ * h x) / (μ * h' x)‖) :
    Tendsto
      (fun x ↦ (∫ y in Ioi x, Complex.exp (μ * h y)) / (-(Complex.exp (μ * h x) / (μ * h' x))))
      atTop (𝓝 1) := by
  rcases h_comp with ⟨C, hC⟩
  have h1 : ∀ᶠ y in atTop, ‖h'' y / (h' y) ^ 2‖ ≤ 1 := by
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp h_ratio 1 zero_lt_one)] with
      y hy
    simpa [dist_zero_right] using hy.le
  rw [eventually_atTop] at hC h1
  rcases hC with ⟨x₁, hx₁⟩
  rcases h1 with ⟨x₂, hx₂⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let D : ℝ := max C 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  let δ : ℝ := ε * ‖μ‖ / (2 * D)
  have hδ_pos : 0 < δ := div_pos (mul_pos hε hμ_pos) (mul_pos two_pos hD_pos)
  rcases Metric.tendsto_atTop.mp h_ratio δ hδ_pos with ⟨x₃, hx₃⟩
  refine ⟨max (max x₀ x₁) (max x₂ x₃), fun x hx ↦ ?_⟩
  have hx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx₁' : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx₂' : x₂ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx₃' : x₃ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hsub : Ici x ⊆ Ici x₀ := Ici_subset_Ici.mpr hx₀
  have hsub_oi : Ioi x ⊆ Ioi x₀ := Ioi_subset_Ioi hx₀
  have hint₁x : IntegrableOn (fun y ↦ Complex.exp (μ * h y)) (Ioi x) := hint₁.mono_set hsub_oi
  have hcont_rem : ContinuousOn (fun y ↦ Complex.exp (μ * h y) * h'' y / (h' y) ^ 2) (Ioi x) :=
    (continuousOn_cexp_comp_rem_of_hasDerivAt hh hh' hh'_ne hh'').mono
      (Ioi_subset_Ici_self.trans hsub)
  have hint₂x : IntegrableOn (fun y ↦ Complex.exp (μ * h y) * h'' y / (h' y) ^ 2) (Ioi x) := by
    refine Integrable.mono hint₁x (hcont_rem.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy₂ : x₂ ≤ y := hx₂'.trans hy.le
    rw [mul_div_assoc, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hx₂ y hy₂)
  have hbound : ∀ y ∈ Ioi x, ‖h'' y / (h' y) ^ 2‖ ≤ δ := fun y hy ↦ by
    have hy₃ : x₃ ≤ y := hx₃'.trans hy.le
    simpa [dist_zero_right] using (hx₃ y hy₃).le
  have hrem := norm_integral_Ioi_cexp_comp_add_div_le_of_bound hμ
    (fun y hy ↦ hh y (hsub hy)) (fun y hy ↦ hh' y (hsub hy))
    (fun y hy ↦ hh'_ne y (hsub hy)) hint₁x hint₂x hF_tendsto hbound
  have hM_ne : -(Complex.exp (μ * h x) / (μ * h' x)) ≠ 0 := by
    simp [Complex.exp_ne_zero, hμ, hh'_ne x hx₀]
  have hM_norm_pos : 0 < ‖-(Complex.exp (μ * h x) / (μ * h' x))‖ := norm_pos_iff.mpr hM_ne
  rw [dist_eq_norm]
  have hdiv : (∫ y in Ioi x, Complex.exp (μ * h y)) /
        (-(Complex.exp (μ * h x) / (μ * h' x))) - 1 =
      ((∫ y in Ioi x, Complex.exp (μ * h y)) + Complex.exp (μ * h x) / (μ * h' x)) /
        (-(Complex.exp (μ * h x) / (μ * h' x))) := by
    have hh'_x : h' x ≠ 0 := hh'_ne x hx₀
    have hExp_ne : Complex.exp (μ * h x) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hμ, hh'_x, hExp_ne]
    ring
  rw [hdiv, norm_div, norm_neg]
  have hcomp_x : ∫ y in Ioi x, Real.exp ((μ * h y).re) ≤
      D * ‖Complex.exp (μ * h x) / (μ * h' x)‖ := by
    refine (hx₁ x hx₁').trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _)
  have hrem2 : ‖(∫ y in Ioi x, Complex.exp (μ * h y)) + Complex.exp (μ * h x) / (μ * h' x)‖ ≤
      (δ / ‖μ‖) * (D * ‖Complex.exp (μ * h x) / (μ * h' x)‖) := by
    refine hrem.trans ?_
    exact mul_le_mul_of_nonneg_left hcomp_x (div_nonneg hδ_pos.le (norm_nonneg μ))
  have hM_norm_pos' : 0 < ‖Complex.exp (μ * h x) / (μ * h' x)‖ := by
    simpa [norm_neg] using hM_norm_pos
  have hdiv_le : ‖(∫ y in Ioi x, Complex.exp (μ * h y)) + Complex.exp (μ * h x) / (μ * h' x)‖ /
      ‖Complex.exp (μ * h x) / (μ * h' x)‖ ≤ δ * D / ‖μ‖ := by
    rw [div_le_iff₀ hM_norm_pos']
    calc
      ‖(∫ y in Ioi x, Complex.exp (μ * h y)) + Complex.exp (μ * h x) / (μ * h' x)‖
          ≤ (δ / ‖μ‖) * (D * ‖Complex.exp (μ * h x) / (μ * h' x)‖) := hrem2
      _ = δ * D / ‖μ‖ * ‖Complex.exp (μ * h x) / (μ * h' x)‖ := by ring
  refine hdiv_le.trans_lt ?_
  have hcalc : δ * D / ‖μ‖ = ε / 2 := by
    dsimp [δ]
    field_simp [hμ_pos.ne', hD_pos.ne']
  rw [hcalc]
  linarith

private lemma hasDerivAt_neg_rexp_div {h h' h'' : ℝ → ℝ} {μ : ℝ} {y : ℝ} (hμ : 0 < μ)
    (hh : HasDerivAt h (h' y) y) (hh' : HasDerivAt h' (h'' y) y) (hh'_neg : h' y < 0) :
    HasDerivAt (fun t ↦ -(Real.exp (μ * h t) / (μ * h' t)))
      (-(Real.exp (μ * h y) * (1 - h'' y / (μ * (h' y) ^ 2)))) y := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (μ * h t)) (Real.exp (μ * h y) * (μ * h' y)) y :=
    (hh.const_mul μ).exp
  have hden : HasDerivAt (fun t ↦ μ * h' t) (μ * h'' y) y := hh'.const_mul μ
  have hden_ne : μ * h' y ≠ 0 := mul_ne_zero hμ.ne' hh'_neg.ne
  have hdiv := (hexp.div hden hden_ne).neg
  convert hdiv using 1
  field_simp [hμ.ne', hh'_neg.ne]

private lemma rexp_comp_antitone_tail {h h' h'' : ℝ → ℝ} {μ x₁ : ℝ} (hμ : 0 < μ)
    (hh : ∀ y ∈ Ici x₁, HasDerivAt h (h' y) y) (hh' : ∀ y ∈ Ici x₁, HasDerivAt h' (h'' y) y)
    (hh'_neg : ∀ y ∈ Ici x₁, h' y < 0) (hh'' : ContinuousOn h'' (Ici x₁))
    (hsmall : ∀ y ∈ Ici x₁, |h'' y / (h' y) ^ 2| ≤ μ / 2) :
    ∀ ⦃a b : ℝ⦄, x₁ ≤ a → a ≤ b →
      -(Real.exp (μ * h b) / (μ * h' b)) ≤ -(Real.exp (μ * h a) / (μ * h' a)) ∧
        ∫ y in a..b, Real.exp (μ * h y) ≤
          2 * (-(Real.exp (μ * h a) / (μ * h' a))) := by
  intro a b ha hab
  let M : ℝ → ℝ := fun t ↦ -(Real.exp (μ * h t) / (μ * h' t))
  let M' : ℝ → ℝ := fun t ↦ -(Real.exp (μ * h t) * (1 - h'' t / (μ * (h' t) ^ 2)))
  have hderiv : ∀ y ∈ Icc a b, HasDerivAt M (M' y) y := fun y hy ↦
    hasDerivAt_neg_rexp_div hμ (hh y (ha.trans hy.1)) (hh' y (ha.trans hy.1))
      (hh'_neg y (ha.trans hy.1))
  have hcont_h : ContinuousOn h (Icc a b) := fun y hy ↦
    (hh y (ha.trans hy.1)).continuousAt.continuousWithinAt
  have hcont_h' : ContinuousOn h' (Icc a b) := fun y hy ↦
    (hh' y (ha.trans hy.1)).continuousAt.continuousWithinAt
  have hcont_M : ContinuousOn M (Icc a b) :=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hcont_h)).div
      (continuousOn_const.mul hcont_h')
      fun y hy ↦ mul_ne_zero hμ.ne' (hh'_neg y (ha.trans hy.1)).ne).neg
  have hfrac_le : ∀ y ∈ Ici x₁, h'' y / (μ * (h' y) ^ 2) ≤ 1 / 2 := fun y hy₁ ↦ by
    have hbd := (abs_le.mp (hsmall y hy₁)).2
    have hdiv : h'' y / (h' y) ^ 2 / μ ≤ 1 / 2 := by
      calc
        h'' y / (h' y) ^ 2 / μ ≤ (μ / 2) / μ := div_le_div_of_nonneg_right hbd hμ.le
        _ = 1 / 2 := by field_simp [hμ.ne']
    simpa [div_div, mul_comm] using hdiv
  have hM'_nonpos : ∀ y ∈ Ioo a b, M' y ≤ 0 := fun y hy ↦ by
    have hpos : 0 ≤ Real.exp (μ * h y) * (1 - h'' y / (μ * (h' y) ^ 2)) :=
      mul_nonneg (Real.exp_pos _).le (by linarith [hfrac_le y (ha.trans hy.1.le)])
    exact neg_nonpos.mpr hpos
  have hanti : M b ≤ M a := by
    have hle := antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont_M
      (fun y hy ↦ (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by
        rw [(hderiv y (interior_subset hy)).deriv]
        exact hM'_nonpos y (by simpa [interior_Icc] using hy))
    exact hle (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  refine ⟨hanti, ?_⟩
  have hcont_exp : ContinuousOn (fun y ↦ Real.exp (μ * h y)) (Icc a b) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hcont_h)
  have hcont_M' : ContinuousOn M' (Icc a b) := by
    have hsub : Icc a b ⊆ Ici x₁ := fun y hy ↦ ha.trans hy.1
    have hquot : ContinuousOn (fun y ↦ h'' y / (μ * (h' y) ^ 2)) (Icc a b) :=
      (hh''.mono hsub).div (continuousOn_const.mul (hcont_h'.pow 2)) fun y hy ↦
        mul_ne_zero hμ.ne' (pow_ne_zero 2 (hh'_neg y (ha.trans hy.1)).ne)
    exact (hcont_exp.mul (continuousOn_const.sub hquot)).neg
  have hint_exp : IntervalIntegrable (fun y ↦ Real.exp (μ * h y)) volume a b :=
    hcont_exp.intervalIntegrable_of_Icc hab
  have hint_rhs : IntervalIntegrable (fun y ↦ 2 * (-M' y)) volume a b :=
    (continuousOn_const.mul hcont_M'.neg).intervalIntegrable_of_Icc hab
  have hint_M' : IntervalIntegrable M' volume a b := hcont_M'.intervalIntegrable_of_Icc hab
  have hpt : ∀ y ∈ Icc a b, Real.exp (μ * h y) ≤ 2 * (-M' y) := fun y hy ↦ by
    have hfr := hfrac_le y (ha.trans hy.1)
    dsimp [M']
    nlinarith [Real.exp_pos (μ * h y)]
  have hmono : ∫ y in a..b, Real.exp (μ * h y) ≤ ∫ y in a..b, 2 * (-M' y) :=
    intervalIntegral.integral_mono_on hab hint_exp hint_rhs hpt
  have hftc : ∫ y in a..b, M' y = M b - M a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hint_M'
    intro y hy
    rw [uIcc_of_le hab] at hy
    exact hderiv y hy
  have hMb_pos : 0 < M b := by
    dsimp [M]
    exact neg_pos.mpr (div_neg_of_pos_of_neg (Real.exp_pos _)
      (mul_neg_of_pos_of_neg hμ (hh'_neg b (ha.trans hab))))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hftc] at hmono
  linarith

/-- For a smooth real decreasing phase `h` with `h' < 0` and `h'' / h'^2 → 0`, the real
exponential `Real.exp (μ * h y)` (`μ > 0`) is integrable on `(x₀, ∞)`. -/
theorem integrableOn_Ioi_rexp_comp_of_neg_deriv {h h' h'' : ℝ → ℝ} {μ x₀ : ℝ} (hμ : 0 < μ)
    (hh : ∀ y ∈ Ici x₀, HasDerivAt h (h' y) y) (hh' : ∀ y ∈ Ici x₀, HasDerivAt h' (h'' y) y)
    (hh'_neg : ∀ y ∈ Ici x₀, h' y < 0) (hh'' : ContinuousOn h'' (Ici x₀))
    (h_ratio : Tendsto (fun y ↦ h'' y / (h' y) ^ 2) atTop (𝓝 0)) :
    IntegrableOn (fun y ↦ Real.exp (μ * h y)) (Ioi x₀) := by
  rcases Metric.tendsto_atTop.mp h_ratio (μ / 2) (half_pos hμ) with ⟨x₁, hx₁⟩
  let x₂ : ℝ := max x₀ x₁
  have hx₀₂ : x₀ ≤ x₂ := le_max_left x₀ x₁
  have hx₁₂ : x₁ ≤ x₂ := le_max_right x₀ x₁
  have hsub₂ : Ici x₂ ⊆ Ici x₀ := Ici_subset_Ici.mpr hx₀₂
  have hsmall : ∀ y ∈ Ici x₂, |h'' y / (h' y) ^ 2| ≤ μ / 2 := fun y hy ↦ by
    have hd := (hx₁ y (hx₁₂.trans hy)).le
    rwa [Real.dist_eq, sub_zero] at hd
  have hint_tail : IntegrableOn (fun y ↦ Real.exp (μ * h y)) (Ioi x₂) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (2 * (-(Real.exp (μ * h x₂) / (μ * h' x₂)))) x₂ (b := id) ?_ tendsto_id ?_
    · intro b
      by_cases hb : x₂ ≤ b
      · have hcont_h : ContinuousOn h (Icc x₂ b) := fun y hy ↦
          (hh y (hx₀₂.trans hy.1)).continuousAt.continuousWithinAt
        exact ((Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul hcont_h)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      · rw [show Ioc x₂ (id b) = ∅ from Ioc_eq_empty_of_le (not_le.mp hb).le]
        exact integrableOn_empty
    · rw [eventually_atTop]
      refine ⟨x₂, fun b hb ↦ ?_⟩
      have htail := (rexp_comp_antitone_tail hμ (fun y hy ↦ hh y (hsub₂ hy))
        (fun y hy ↦ hh' y (hsub₂ hy)) (fun y hy ↦ hh'_neg y (hsub₂ hy))
        (hh''.mono hsub₂) hsmall (le_refl x₂) hb).2
      have hnorm : ∫ y in x₂..b, ‖Real.exp (μ * h y)‖ = ∫ y in x₂..b, Real.exp (μ * h y) := by
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa [id, hnorm] using htail
  have hint_head : IntegrableOn (fun y ↦ Real.exp (μ * h y)) (Ioc x₀ x₂) := by
    have hcont_h : ContinuousOn h (Icc x₀ x₂) := fun y hy ↦
      (hh y hy.1).continuousAt.continuousWithinAt
    exact ((Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hcont_h)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← Ioc_union_Ioi_eq_Ioi hx₀₂]
  exact hint_head.union hint_tail

/-- Tail comparison bound
`∫ y in Ioi x, Real.exp (μ * h y) ≤ 2 * (-(Real.exp (μ * h x) / (μ * h' x)))` for real
decreasing phase `h` with `h' < 0` and `h'' / h'^2 → 0`. -/
theorem integral_Ioi_rexp_comp_le_two_mul_of_neg_deriv {h h' h'' : ℝ → ℝ} {μ x₀ : ℝ}
    (hμ : 0 < μ) (hh : ∀ y ∈ Ici x₀, HasDerivAt h (h' y) y)
    (hh' : ∀ y ∈ Ici x₀, HasDerivAt h' (h'' y) y) (hh'_neg : ∀ y ∈ Ici x₀, h' y < 0)
    (hh'' : ContinuousOn h'' (Ici x₀))
    (h_ratio : Tendsto (fun y ↦ h'' y / (h' y) ^ 2) atTop (𝓝 0)) :
    ∀ᶠ x in atTop, ∫ y in Ioi x, Real.exp (μ * h y) ≤
      2 * (-(Real.exp (μ * h x) / (μ * h' x))) := by
  have hint₀ := integrableOn_Ioi_rexp_comp_of_neg_deriv hμ hh hh' hh'_neg hh'' h_ratio
  rcases Metric.tendsto_atTop.mp h_ratio (μ / 2) (half_pos hμ) with ⟨x₁, hx₁⟩
  let x₂ : ℝ := max x₀ x₁
  have hx₀₂ : x₀ ≤ x₂ := le_max_left x₀ x₁
  have hx₁₂ : x₁ ≤ x₂ := le_max_right x₀ x₁
  have hsub₂ : Ici x₂ ⊆ Ici x₀ := Ici_subset_Ici.mpr hx₀₂
  have hsmall : ∀ y ∈ Ici x₂, |h'' y / (h' y) ^ 2| ≤ μ / 2 := fun y hy ↦ by
    have hd := (hx₁ y (hx₁₂.trans hy)).le
    rwa [Real.dist_eq, sub_zero] at hd
  rw [eventually_atTop]
  refine ⟨x₂, fun x hx ↦ ?_⟩
  have hintx : IntegrableOn (fun y ↦ Real.exp (μ * h y)) (Ioi x) :=
    hint₀.mono_set (Ioi_subset_Ioi (hx₀₂.trans hx))
  have htend := intervalIntegral_tendsto_integral_Ioi x hintx tendsto_id
  refine le_of_tendsto htend ?_
  rw [eventually_atTop]
  refine ⟨x, fun b hb ↦ ?_⟩
  exact (rexp_comp_antitone_tail hμ (fun y hy ↦ hh y (hsub₂ hy))
    (fun y hy ↦ hh' y (hsub₂ hy)) (fun y hy ↦ hh'_neg y (hsub₂ hy))
    (hh''.mono hsub₂) hsmall hx hb).2

/-- Boundary decay `Real.exp (μ * h b) / (μ * h' b) → 0` as `b → +∞` for a real decreasing phase
`h` with `μ > 0`, `h' < 0`, and `h'' / h'^2 → 0`. -/
theorem tendsto_rexp_comp_div_eq_zero_of_neg_deriv {h h' h'' : ℝ → ℝ} {μ x₀ : ℝ} (hμ : 0 < μ)
    (hh : ∀ y ∈ Ici x₀, HasDerivAt h (h' y) y) (hh' : ∀ y ∈ Ici x₀, HasDerivAt h' (h'' y) y)
    (hh'_neg : ∀ y ∈ Ici x₀, h' y < 0) (hh'' : ContinuousOn h'' (Ici x₀))
    (h_ratio : Tendsto (fun y ↦ h'' y / (h' y) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun b ↦ Real.exp (μ * h b) / (μ * h' b)) atTop (𝓝 0) := by
  let M : ℝ → ℝ := fun t ↦ -(Real.exp (μ * h t) / (μ * h' t))
  have hM_eq : (fun b ↦ Real.exp (μ * h b) / (μ * h' b)) = fun b ↦ -M b := by
    ext b
    dsimp [M]
    ring
  rw [hM_eq]
  suffices hM : Tendsto M atTop (𝓝 0) by
    simpa using hM.neg
  rcases Metric.tendsto_atTop.mp h_ratio (min (μ / 2) 1) (lt_min (half_pos hμ) zero_lt_one) with
    ⟨x₁, hx₁⟩
  let x₂ : ℝ := max x₀ x₁
  have hx₀₂ : x₀ ≤ x₂ := le_max_left x₀ x₁
  have hx₁₂ : x₁ ≤ x₂ := le_max_right x₀ x₁
  have hsub₂ : Ici x₂ ⊆ Ici x₀ := Ici_subset_Ici.mpr hx₀₂
  have hsmall_mu : ∀ y ∈ Ici x₂, |h'' y / (h' y) ^ 2| ≤ μ / 2 := fun y hy ↦ by
    have hd := (hx₁ y (hx₁₂.trans hy)).le
    rw [Real.dist_eq, sub_zero] at hd
    exact hd.trans (min_le_left _ _)
  have hsmall_one : ∀ y ∈ Ici x₂, h'' y / (h' y) ^ 2 ≤ 1 := fun y hy ↦ by
    have hd := (hx₁ y (hx₁₂.trans hy)).le
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans (hd.trans (min_le_right _ _))
  have hanti : ∀ ⦃a b : ℝ⦄, x₂ ≤ a → a ≤ b → M b ≤ M a := fun a b ha hab ↦
    (rexp_comp_antitone_tail hμ (fun y hy ↦ hh y (hsub₂ hy)) (fun y hy ↦ hh' y (hsub₂ hy))
      (fun y hy ↦ hh'_neg y (hsub₂ hy)) (hh''.mono hsub₂) hsmall_mu ha hab).1
  have hM_pos : ∀ t ∈ Ici x₂, 0 < M t := fun t ht ↦ by
    dsimp [M]
    exact neg_pos.mpr (div_neg_of_pos_of_neg (Real.exp_pos _)
      (mul_neg_of_pos_of_neg hμ (hh'_neg t (hx₀₂.trans ht))))
  let M_tail : ℝ → ℝ := fun t ↦ M (max t x₂)
  have hM_tail_anti : Antitone M_tail := fun a b hab ↦
    hanti (le_max_right a x₂) (max_le_max hab (le_refl x₂))
  have hM_tail_bdd : BddBelow (range M_tail) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact (hM_pos _ (le_max_right t x₂)).le⟩
  let L : ℝ := ⨅ t, M_tail t
  have hM_tail_tend : Tendsto M_tail atTop (𝓝 L) :=
    tendsto_atTop_ciInf hM_tail_anti hM_tail_bdd
  have hM_tend : Tendsto M atTop (𝓝 L) := by
    refine hM_tail_tend.congr' ?_
    rw [EventuallyEq, eventually_atTop]
    refine ⟨x₂, fun t ht ↦ ?_⟩
    dsimp [M_tail]
    rw [max_eq_left ht]
  have hL_nonneg : 0 ≤ L := le_ciInf fun t ↦ (hM_pos _ (le_max_right t x₂)).le
  have hL_le : ∀ t ∈ Ici x₂, L ≤ M t := fun t ht ↦ by
    have hle := ciInf_le hM_tail_bdd t
    dsimp [M_tail] at hle
    rwa [max_eq_left ht] at hle
  suffices hL_zero : L = 0 by rwa [hL_zero] at hM_tend
  by_contra hL_ne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL_ne)
  let g : ℝ → ℝ := fun t ↦ -(h' t)⁻¹
  have hg_deriv : ∀ t ∈ Ici x₂, HasDerivAt g (h'' t / (h' t) ^ 2) t := fun t ht ↦ by
    have hh'_ne : h' t ≠ 0 := (hh'_neg t (hx₀₂.trans ht)).ne
    have hinv := (hh' t (hx₀₂.trans ht)).inv hh'_ne
    convert hinv.neg using 1
    ring
  have hg_pos : ∀ t ∈ Ici x₂, 0 < g t := fun t ht ↦
    neg_pos.mpr (inv_lt_zero.mpr (hh'_neg t (hx₀₂.trans ht)))
  let C₁ : ℝ := g x₂ - x₂ + 1
  have hC₁_pos : ∀ t ∈ Ici x₂, 0 < C₁ + t := fun t ht ↦ by
    have : x₂ ≤ t := ht
    linarith [hg_pos x₂ (le_refl x₂)]
  have hg_bound : ∀ t ∈ Ici x₂, g t ≤ C₁ + t := fun t ht ↦ by
    have hcont_g : ContinuousOn g (Icc x₂ t) := fun y hy ↦
      (hg_deriv y hy.1).continuousAt.continuousWithinAt
    have hdiff : ∀ y ∈ Icc x₂ t, HasDerivAt (fun s ↦ g s - s) (h'' y / (h' y) ^ 2 - 1) y :=
      fun y hy ↦ (hg_deriv y hy.1).sub (hasDerivAt_id y)
    have hanti_g : AntitoneOn (fun s ↦ g s - s) (Icc x₂ t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x₂ t)
        (hcont_g.sub continuousOn_id)
        (fun y hy ↦ (hdiff y (interior_subset hy)).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ ?_)
      have hy₁ : y ∈ Ici x₂ := ((interior_subset hy).1)
      have hderiv_eq : deriv (fun s ↦ g s - s) y = h'' y / (h' y) ^ 2 - 1 :=
        (hdiff y (interior_subset hy)).deriv
      rw [hderiv_eq]
      exact sub_nonpos.mpr (hsmall_one y hy₁)
    have hle' := hanti_g (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    dsimp [C₁]
    linarith
  have hneg_h'_lb : ∀ t ∈ Ici x₂, (C₁ + t)⁻¹ ≤ -h' t := fun t ht ↦ by
    have hg_eq : -h' t = (g t)⁻¹ := by dsimp [g]; simp
    rw [hg_eq]
    exact inv_anti₀ (hg_pos t ht) (hg_bound t ht)
  let M' : ℝ → ℝ := fun t ↦ -(Real.exp (μ * h t) * (1 - h'' t / (μ * (h' t) ^ 2)))
  have hM'_bound : ∀ b, x₂ ≤ b →
      (μ * L / 2) * Real.log ((C₁ + b) / (C₁ + x₂)) ≤ M x₂ := fun b hb ↦ by
    have hderiv_M : ∀ y ∈ uIcc x₂ b, HasDerivAt M (M' y) y := fun y hy ↦ by
      rw [uIcc_of_le hb] at hy
      exact hasDerivAt_neg_rexp_div hμ (hh y (hx₀₂.trans hy.1)) (hh' y (hx₀₂.trans hy.1))
        (hh'_neg y (hx₀₂.trans hy.1))
    have hcont_h : ContinuousOn h (Icc x₂ b) := fun y hy ↦
      (hh y (hx₀₂.trans hy.1)).continuousAt.continuousWithinAt
    have hcont_h' : ContinuousOn h' (Icc x₂ b) := fun y hy ↦
      (hh' y (hx₀₂.trans hy.1)).continuousAt.continuousWithinAt
    have hcont_M' : ContinuousOn M' (Icc x₂ b) := by
      have hsub : Icc x₂ b ⊆ Ici x₂ := fun y hy ↦ hy.1
      have hquot : ContinuousOn (fun y ↦ h'' y / (μ * (h' y) ^ 2)) (Icc x₂ b) :=
        (hh''.mono (hsub.trans hsub₂)).div (continuousOn_const.mul (hcont_h'.pow 2)) fun y hy ↦
          mul_ne_zero hμ.ne' (pow_ne_zero 2 (hh'_neg y (hx₀₂.trans hy.1)).ne)
      exact ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hcont_h)).mul
        (continuousOn_const.sub hquot)).neg
    have hint_M' : IntervalIntegrable M' volume x₂ b := hcont_M'.intervalIntegrable_of_Icc hb
    have hint_inv : IntervalIntegrable (fun t ↦ (μ * L / 2) * (C₁ + t)⁻¹) volume x₂ b := by
      have hcont_inv : ContinuousOn (fun t ↦ (C₁ + t)⁻¹) (Icc x₂ b) :=
        (continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦ (hC₁_pos t ht.1).ne'
      exact (continuousOn_const.mul hcont_inv).intervalIntegrable_of_Icc hb
    have hpt : ∀ t ∈ Icc x₂ b, (μ * L / 2) * (C₁ + t)⁻¹ ≤ -M' t := fun t ht ↦ by
      have ht₂ : t ∈ Ici x₂ := ht.1
      have hfr : 1 / 2 ≤ 1 - h'' t / (μ * (h' t) ^ 2) := by
        have hbd := (abs_le.mp (hsmall_mu t ht₂)).2
        have hdiv : h'' t / (h' t) ^ 2 / μ ≤ 1 / 2 := by
          calc
            h'' t / (h' t) ^ 2 / μ ≤ (μ / 2) / μ := div_le_div_of_nonneg_right hbd hμ.le
            _ = 1 / 2 := by field_simp [hμ.ne']
        have hdiv' : h'' t / (μ * (h' t) ^ 2) ≤ 1 / 2 := by
          simpa [div_div, mul_comm] using hdiv
        linarith
      have hneg_M' : -M' t = μ * (-h' t) * M t * (1 - h'' t / (μ * (h' t) ^ 2)) := by
        dsimp [M', M]
        have hh'_ne : h' t ≠ 0 := (hh'_neg t (hx₀₂.trans ht₂)).ne
        field_simp [hμ.ne', hh'_ne]
      rw [hneg_M']
      have h1 : (μ * L / 2) * (C₁ + t)⁻¹ ≤ μ * (-h' t) * M t * (1 / 2) := by
        have hprod1 : (C₁ + t)⁻¹ * L ≤ (-h' t) * M t :=
          mul_le_mul (hneg_h'_lb t ht₂) (hL_le t ht₂) hL_pos.le
            (neg_nonneg.mpr (hh'_neg t (hx₀₂.trans ht₂)).le)
        nlinarith [hμ]
      have h2 : μ * (-h' t) * M t * (1 / 2) ≤
          μ * (-h' t) * M t * (1 - h'' t / (μ * (h' t) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left hfr ?_
        exact mul_nonneg (mul_nonneg hμ.le (neg_nonneg.mpr (hh'_neg t (hx₀₂.trans ht₂)).le))
          (hM_pos t ht₂).le
      exact h1.trans h2
    have hmono := intervalIntegral.integral_mono_on hb hint_inv hint_M'.neg hpt
    have hftc : ∫ t in x₂..b, M' t = M b - M x₂ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_M hint_M'
    have hlog : ∫ t in x₂..b, (C₁ + t)⁻¹ = Real.log ((C₁ + b) / (C₁ + x₂)) := by
      have hadd : ∫ t in x₂..b, (C₁ + t)⁻¹ = ∫ t in (C₁ + x₂)..(C₁ + b), t⁻¹ := by
        simp [add_comm]
      rw [hadd]
      exact integral_inv_of_pos (hC₁_pos x₂ (le_refl x₂)) (hC₁_pos b hb)
    rw [intervalIntegral.integral_const_mul, hlog,
      show (∫ t in x₂..b, (-M') t) = -∫ t in x₂..b, M' t from intervalIntegral.integral_neg,
      hftc] at hmono
    linarith [(hM_pos b hb).le]
  have htend_log : Tendsto (fun b ↦ (μ * L / 2) * Real.log ((C₁ + b) / (C₁ + x₂))) atTop atTop := by
    have hc_pos : 0 < μ * L / 2 := div_pos (mul_pos hμ hL_pos) two_pos
    have hsum : Tendsto (fun b : ℝ ↦ C₁ + b) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_id
    have harg : Tendsto (fun b ↦ (C₁ + b) / (C₁ + x₂)) atTop atTop :=
      hsum.atTop_div_const (hC₁_pos x₂ (le_refl x₂))
    exact (Real.tendsto_log_atTop.comp harg).const_mul_atTop hc_pos
  rcases ((tendsto_atTop.mp htend_log (M x₂ + 1)).and
    (tendsto_atTop.mp tendsto_id x₂)).exists with ⟨b', hb'_log, hb'_ge⟩
  linarith [hM'_bound b' hb'_ge]

/-- Asymptotic equivalence
`∫ y in Ioi x, Complex.exp (μ * h y) ~ -(Complex.exp (μ * h x) / (μ * h' x))` for a real decreasing
phase `h : ℝ → ℝ` with `μ > 0`, `h' < 0`, and `h'' / h'^2 → 0`. -/
theorem tendsto_integral_Ioi_cexp_comp_div_eq_one_of_real_neg_deriv {h h' h'' : ℝ → ℝ}
    {μ x₀ : ℝ} (hμ : 0 < μ) (hh : ∀ y ∈ Ici x₀, HasDerivAt h (h' y) y)
    (hh' : ∀ y ∈ Ici x₀, HasDerivAt h' (h'' y) y) (hh'_neg : ∀ y ∈ Ici x₀, h' y < 0)
    (hh'' : ContinuousOn h'' (Ici x₀))
    (h_ratio : Tendsto (fun y ↦ h'' y / (h' y) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun x ↦ (∫ y in Ioi x, Complex.exp ((μ : ℂ) * (h y : ℂ))) /
      (-(Complex.exp ((μ : ℂ) * (h x : ℂ)) / ((μ : ℂ) * (h' x : ℂ))))) atTop (𝓝 1) := by
  have hc_μ : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hc_hh : ∀ y ∈ Ici x₀, HasDerivAt (fun t ↦ (h t : ℂ)) ((h' y : ℂ)) y := fun y hy ↦
    (hh y hy).ofReal_comp
  have hc_hh' : ∀ y ∈ Ici x₀, HasDerivAt (fun t ↦ (h' t : ℂ)) ((h'' y : ℂ)) y := fun y hy ↦
    (hh' y hy).ofReal_comp
  have hc_hh'_ne : ∀ y ∈ Ici x₀, (h' y : ℂ) ≠ 0 := fun y hy ↦
    Complex.ofReal_ne_zero.mpr (hh'_neg y hy).ne
  have hc_hh'' : ContinuousOn (fun t ↦ (h'' t : ℂ)) (Ici x₀) :=
    Complex.continuous_ofReal.comp_continuousOn hh''
  have hint_real := integrableOn_Ioi_rexp_comp_of_neg_deriv hμ hh hh' hh'_neg hh'' h_ratio
  have hint_c : IntegrableOn (fun y ↦ Complex.exp ((μ : ℂ) * (h y : ℂ))) (Ioi x₀) := by
    have hcast : (fun y ↦ Complex.exp ((μ : ℂ) * (h y : ℂ))) =
        fun y ↦ (Real.exp (μ * h y) : ℂ) := by
      ext y
      rw [← Complex.ofReal_mul, Complex.ofReal_exp]
    rw [hcast]
    exact hint_real.ofReal
  have hF_real := tendsto_rexp_comp_div_eq_zero_of_neg_deriv hμ hh hh' hh'_neg hh'' h_ratio
  have hF_c : Tendsto (fun b ↦ Complex.exp ((μ : ℂ) * (h b : ℂ)) /
      ((μ : ℂ) * (h' b : ℂ))) atTop (𝓝 0) := by
    have hcast : (fun b ↦ Complex.exp ((μ : ℂ) * (h b : ℂ)) / ((μ : ℂ) * (h' b : ℂ))) =
        fun b ↦ ((Real.exp (μ * h b) / (μ * h' b) : ℝ) : ℂ) := by
      ext b
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_div]
    rw [hcast]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hF_real).congr
      (fun b ↦ rfl)
  have h_ratio_c : Tendsto (fun y ↦ (h'' y : ℂ) / (h' y : ℂ) ^ 2) atTop (𝓝 0) := by
    have hcast : (fun y ↦ (h'' y : ℂ) / (h' y : ℂ) ^ 2) =
        fun y ↦ ((h'' y / (h' y) ^ 2 : ℝ) : ℂ) := by
      ext y
      push_cast
      rfl
    rw [hcast]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h_ratio).congr (fun y ↦ rfl)
  have h_comp : ∃ C : ℝ, ∀ᶠ x in atTop,
      ∫ y in Ioi x, Real.exp (((μ : ℂ) * (h y : ℂ)).re) ≤
        C * ‖Complex.exp ((μ : ℂ) * (h x : ℂ)) / ((μ : ℂ) * (h' x : ℂ))‖ := by
    refine ⟨2, ?_⟩
    filter_upwards [integral_Ioi_rexp_comp_le_two_mul_of_neg_deriv hμ hh hh' hh'_neg hh'' h_ratio,
      eventually_ge_atTop x₀] with x hx hx₀
    have hre : (fun y ↦ Real.exp (((μ : ℂ) * (h y : ℂ)).re)) = fun y ↦ Real.exp (μ * h y) := by
      ext y
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    have hnorm : ‖Complex.exp ((μ : ℂ) * (h x : ℂ)) / ((μ : ℂ) * (h' x : ℂ))‖ =
        -(Real.exp (μ * h x) / (μ * h' x)) := by
      have hcast : Complex.exp ((μ : ℂ) * (h x : ℂ)) / ((μ : ℂ) * (h' x : ℂ)) =
          ((Real.exp (μ * h x) / (μ * h' x) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_div]
      rw [hcast, Complex.norm_real, Real.norm_of_nonpos]
      exact (div_neg_of_pos_of_neg (Real.exp_pos _) (mul_neg_of_pos_of_neg hμ (hh'_neg x hx₀))).le
    rw [hre, hnorm]
    exact hx
  exact tendsto_integral_Ioi_cexp_comp_div_eq_one hc_μ hc_hh hc_hh' hc_hh'_ne hc_hh''
    hint_c hF_c h_ratio_c h_comp

/-- Purely real asymptotic equivalence
`∫ y in Ioi x, Real.exp (μ * h y) ~ -(Real.exp (μ * h x) / (μ * h' x))` for a decreasing phase
`h : ℝ → ℝ` with `μ > 0`, `h' < 0`, and `h'' / h'^2 → 0`. -/
theorem tendsto_integral_Ioi_rexp_comp_div_eq_one_of_neg_deriv {h h' h'' : ℝ → ℝ} {μ x₀ : ℝ}
    (hμ : 0 < μ) (hh : ∀ y ∈ Ici x₀, HasDerivAt h (h' y) y)
    (hh' : ∀ y ∈ Ici x₀, HasDerivAt h' (h'' y) y) (hh'_neg : ∀ y ∈ Ici x₀, h' y < 0)
    (hh'' : ContinuousOn h'' (Ici x₀))
    (h_ratio : Tendsto (fun y ↦ h'' y / (h' y) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun x ↦ (∫ y in Ioi x, Real.exp (μ * h y)) /
      (-(Real.exp (μ * h x) / (μ * h' x)))) atTop (𝓝 1) := by
  have hc :=
    tendsto_integral_Ioi_cexp_comp_div_eq_one_of_real_neg_deriv hμ hh hh' hh'_neg hh'' h_ratio
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hc
  have hcast : (Complex.re ∘ fun x ↦ (∫ y in Ioi x, Complex.exp ((μ : ℂ) * (h y : ℂ))) /
      (-(Complex.exp ((μ : ℂ) * (h x : ℂ)) / ((μ : ℂ) * (h' x : ℂ))))) =
      fun x ↦ (∫ y in Ioi x, Real.exp (μ * h y)) / (-(Real.exp (μ * h x) / (μ * h' x))) := by
    ext x
    dsimp [Function.comp_def]
    have hint_eq : ∫ y in Ioi x, Complex.exp ((μ : ℂ) * (h y : ℂ)) =
        ((∫ y in Ioi x, Real.exp (μ * h y) : ℝ) : ℂ) := by
      have hpt : (fun y ↦ Complex.exp ((μ : ℂ) * (h y : ℂ))) =
          fun y ↦ (Real.exp (μ * h y) : ℂ) := by
        ext y
        rw [← Complex.ofReal_mul, Complex.ofReal_exp]
      rw [hpt]
      exact integral_ofReal
    rw [hint_eq]
    have hden : -(Complex.exp ((μ : ℂ) * (h x : ℂ)) / ((μ : ℂ) * (h' x : ℂ))) =
        ((-(Real.exp (μ * h x) / (μ * h' x)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_div,
        ← Complex.ofReal_neg]
    rw [hden, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hcast] at hre
  simpa using hre

/-- Positive witness: for `h(y) = -y` and `μ = 1 + I`, the integration-by-parts asymptotic
hypotheses hold and `∫ y in Ioi x, exp ((1 + I) * (-y)) = -(exp ((1 + I) * (-x)) / (-(1 + I)))`. -/
theorem witness_linear_complex_phase (x : ℝ) :
    ∫ y in Ioi x, Complex.exp ((1 + Complex.I) * (-(y : ℂ))) =
      -(Complex.exp ((1 + Complex.I) * (-(x : ℂ))) / ((1 + Complex.I) * (-1))) ∧
    Tendsto (fun t : ℝ ↦ (∫ y in Ioi t, Complex.exp ((1 + Complex.I) * (-(y : ℂ)))) /
      (-(Complex.exp ((1 + Complex.I) * (-(t : ℂ))) / ((1 + Complex.I) * (-1)))))
      atTop (𝓝 1) := by
  let μ : ℂ := 1 + Complex.I
  let h : ℝ → ℂ := fun y ↦ -(y : ℂ)
  let h' : ℝ → ℂ := fun _ ↦ -1
  let h'' : ℝ → ℂ := fun _ ↦ 0
  have hμ : μ ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp [μ] at this
  have hh : ∀ y ∈ Ici x, HasDerivAt h (h' y) y := fun y _ ↦ by
    change HasDerivAt (fun y : ℝ ↦ -(y : ℂ)) (-1) y
    have hof : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    exact hof.neg
  have hh' : ∀ y ∈ Ici x, HasDerivAt h' (h'' y) y := fun y _ ↦
    hasDerivAt_const y (-1 : ℂ)
  have hh'_ne : ∀ y ∈ Ici x, h' y ≠ 0 := fun _ _ ↦ by simp [h']
  have hint_fn : ∀ a : ℝ, IntegrableOn (fun y ↦ Complex.exp (μ * h y)) (Ioi a) := by
    intro a
    have hnorm : IntegrableOn (fun y : ℝ ↦ Real.exp (-y)) (Ioi a) := by
      simpa using exp_neg_integrableOn_Ioi a zero_lt_one
    have hmeas : AEStronglyMeasurable (fun y ↦ Complex.exp (μ * h y)) (volume.restrict (Ioi a)) :=
      ((continuous_const.mul Complex.continuous_ofReal.neg).cexp).aestronglyMeasurable
    refine Integrable.mono' hnorm hmeas ?_
    filter_upwards with y
    rw [Complex.norm_exp]
    have hre : (μ * h y).re = -y := by
      simp [μ, h]
    rw [hre]
  have hint₁ : IntegrableOn (fun y ↦ Complex.exp (μ * h y)) (Ioi x) := hint_fn x
  have hint₂ : IntegrableOn (fun y ↦ Complex.exp (μ * h y) * h'' y / (h' y) ^ 2) (Ioi x) := by
    simp [h'']
  have hF_tendsto : Tendsto (fun b ↦ Complex.exp (μ * h b) / (μ * h' b)) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun b : ℝ ↦ ‖Complex.exp (μ * h b) / (μ * h' b)‖) atTop (𝓝 0) := by
      have h_eq : (fun b : ℝ ↦ ‖Complex.exp (μ * h b) / (μ * h' b)‖) =
          fun b ↦ Real.exp (-b) / ‖μ‖ := by
        ext b
        rw [norm_div, Complex.norm_exp, show (μ * h b).re = -b by simp [μ, h],
          show μ * h' b = -μ by simp [h'], norm_neg]
      rw [h_eq]
      have hrexp : Tendsto (fun b : ℝ ↦ Real.exp (-b)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using hrexp.div_const ‖μ‖
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hibp := integral_Ioi_cexp_comp_eq_neg_div_add hμ hh hh' hh'_ne hint₁ hint₂ hF_tendsto
  have hrem_zero : ∫ y in Ioi x, Complex.exp (μ * h y) * h'' y / (h' y) ^ 2 = 0 := by
    simp [h'']
  rw [hrem_zero, mul_zero, add_zero] at hibp
  refine ⟨hibp, ?_⟩
  have h_eq : ∀ t : ℝ, (∫ y in Ioi t, Complex.exp (μ * h y)) /
      (-(Complex.exp (μ * h t) / (μ * h' t))) = 1 := fun t ↦ by
    have hF : Tendsto (fun b ↦ Complex.exp (μ * h b) / (μ * h' b)) atTop (𝓝 0) := hF_tendsto
    have hht : ∀ y ∈ Ici t, HasDerivAt h (h' y) y := fun y _ ↦ by
      change HasDerivAt (fun y : ℝ ↦ -(y : ℂ)) (-1) y
      exact (Complex.ofRealCLM.hasDerivAt (x := y)).neg
    have hh't : ∀ y ∈ Ici t, HasDerivAt h' (h'' y) y := fun y _ ↦
      hasDerivAt_const y (-1 : ℂ)
    have hibp_t := integral_Ioi_cexp_comp_eq_neg_div_add hμ hht hh't
      (fun _ _ ↦ by simp [h']) (hint_fn t) (by simp [h'']) hF
    rw [show (∫ y in Ioi t, Complex.exp (μ * h y) * h'' y / (h' y) ^ 2) = 0 by simp [h''],
      mul_zero, add_zero] at hibp_t
    rw [hibp_t]
    have hden_ne : -(Complex.exp (μ * h t) / (μ * h' t)) ≠ 0 := by
      simp [Complex.exp_ne_zero, hμ, h']
    exact div_self hden_ne
  exact tendsto_const_nhds.congr (fun t ↦ (h_eq t).symm)

/-- Positive witness: the quadratic decreasing phase `h(y) = -y^2` on `[1, ∞)` satisfies all
hypotheses of `tendsto_integral_Ioi_rexp_comp_div_eq_one_of_neg_deriv` with `μ = 1`. -/
theorem witness_quadratic_real_phase :
    IntegrableOn (fun y ↦ Real.exp (1 * (-(y ^ 2)))) (Ioi (1 : ℝ)) ∧
    Tendsto (fun x ↦ (∫ y in Ioi x, Real.exp (1 * (-(y ^ 2)))) /
      (-(Real.exp (1 * (-(x ^ 2))) / (1 * (-(2 * x)))))) atTop (𝓝 1) := by
  let h : ℝ → ℝ := fun y ↦ -(y ^ 2)
  let h' : ℝ → ℝ := fun y ↦ -(2 * y)
  let h'' : ℝ → ℝ := fun _ ↦ -2
  have hh : ∀ y ∈ Ici (1 : ℝ), HasDerivAt h (h' y) y := fun y _ ↦ by
    change HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-(2 * y)) y
    have hp := (hasDerivAt_pow 2 y).neg
    convert hp using 1
    ring
  have hh' : ∀ y ∈ Ici (1 : ℝ), HasDerivAt h' (h'' y) y := fun y _ ↦ by
    change HasDerivAt (fun t : ℝ ↦ -(2 * t)) (-2) y
    have h2 : HasDerivAt (fun t : ℝ ↦ -(2 * t)) (-(2 * 1)) y :=
      ((hasDerivAt_id' y).const_mul (2 : ℝ)).neg
    exact h2.congr_deriv (by ring)
  have hh'_neg : ∀ y ∈ Ici (1 : ℝ), h' y < 0 := fun y hy ↦ by
    dsimp [h']
    linarith [show (1 : ℝ) ≤ y from hy]
  have hh'' : ContinuousOn h'' (Ici (1 : ℝ)) := continuousOn_const
  have h_ratio : Tendsto (fun y ↦ h'' y / (h' y) ^ 2) atTop (𝓝 0) := by
    have heq : (fun y ↦ h'' y / (h' y) ^ 2) = fun y ↦ (-1 / 2 : ℝ) * (y ^ 2)⁻¹ := by
      ext y
      dsimp [h', h'']
      ring
    rw [heq]
    have hsq : Tendsto (fun y : ℝ ↦ y ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    simpa using (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsq))
  exact ⟨integrableOn_Ioi_rexp_comp_of_neg_deriv one_pos hh hh' hh'_neg hh'' h_ratio,
    tendsto_integral_Ioi_rexp_comp_div_eq_one_of_neg_deriv one_pos hh hh' hh'_neg hh'' h_ratio⟩

/-- Negative sharpness witness: replacing `-(exp (μ * h x) / (μ * h' x))` by
`+(exp (μ * h x) / (μ * h' x))` in `integral_Ioi_cexp_comp_eq_neg_div_add` fails at
`h(y) = -y, μ = 1, x = 0`, where the integral equals `+1` while `+exp(0) / (1 * (-1)) = -1`. -/
theorem witness_positive_boundary_sign_false :
    ∫ y in Ioi (0 : ℝ), Complex.exp ((1 : ℂ) * (-(y : ℂ))) ≠
      Complex.exp ((1 : ℂ) * (-(0 : ℂ))) / ((1 : ℂ) * (-1)) +
        (1 : ℂ)⁻¹ * ∫ y in Ioi (0 : ℝ), Complex.exp ((1 : ℂ) * (-(y : ℂ))) * 0 / (-1) ^ 2 := by
  have hreal : ∫ y in Ioi (0 : ℝ), Complex.exp ((1 : ℂ) * (-(y : ℂ))) = 1 := by
    have hnorm : IntegrableOn (fun y : ℝ ↦ Real.exp (-y)) (Ioi (0 : ℝ)) := by
      simpa using exp_neg_integrableOn_Ioi (0 : ℝ) zero_lt_one
    have hpt : (fun y : ℝ ↦ Complex.exp ((1 : ℂ) * (-(y : ℂ)))) =
        fun y ↦ (Real.exp (-y) : ℂ) := by
      ext y
      simp [Complex.ofReal_exp]
    rw [hpt, show (∫ y in Ioi (0 : ℝ), (Real.exp (-y) : ℂ)) =
        ((∫ y in Ioi (0 : ℝ), Real.exp (-y) : ℝ) : ℂ) from integral_ofReal]
    have hexp_val : ∫ y in Ioi (0 : ℝ), Real.exp (-y) = 1 := by
      have hderiv : ∀ y ∈ Ici (0 : ℝ),
          HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-y)) y := fun y _ ↦ by
        have h2 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (-(Real.exp (-y) * -1)) y :=
          (hasDerivAt_neg y).exp.neg
        exact h2.congr_deriv (by ring)
      have htend : Tendsto (fun t : ℝ ↦ -Real.exp (-t)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hnorm htend
      simpa using hftc
    rw [hexp_val]
    norm_num
  have hwrong : Complex.exp ((1 : ℂ) * (-(0 : ℂ))) / ((1 : ℂ) * (-1)) +
      (1 : ℂ)⁻¹ * ∫ y in Ioi (0 : ℝ), Complex.exp ((1 : ℂ) * (-(y : ℂ))) * 0 / (-1) ^ 2 = -1 := by
    simp
  rw [hreal, hwrong]
  norm_num

end Asymptotics


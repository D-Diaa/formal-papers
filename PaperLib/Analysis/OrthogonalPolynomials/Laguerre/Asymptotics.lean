module

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.Analysis.SpecialFunctions.FresnelTransition
public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerreContour
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Fejér's Asymptotic Formula for Classical Laguerre Polynomials

Establishes the bridge from `PaperLib.Polynomial.laguerre` to `ProbabilityTheory.laguerrePoly 0`,
proves 1D
stationary-phase integral bounds on `[0, π / 2]` and `[-π, π]`, proves Fejér's asymptotic formula
for `Polynomial.aeval x (PaperLib.Polynomial.laguerre n)` at `x > 0` with `O(n ^ (-3 / 4))`
remainder, and
deduces infinite oscillatory sign changes.

## Main declarations

* `Polynomial.map_laguerre_eq_laguerrePolynomial`, `Polynomial.eval_map_laguerre_eq_laguerrePoly`,
  `Polynomial.aeval_laguerre_eq_laguerrePoly`: bridge to `ProbabilityTheory.laguerrePoly 0`.
* `Polynomial.norm_integral_Icc_zero_pi_div_two_mul_cexp_sin_le`,
  `Polynomial.norm_integral_periodic_mul_cexp_sin_le`,
  `Polynomial.norm_integral_vanishing_stationary_phase_le`: 1D stationary-phase bounds.
* `Polynomial.fejer_asymptotic_laguerre`, `Polynomial.isBigO_fejer_asymptotic_laguerre`:
  Fejér's asymptotic formula for `PaperLib.Polynomial.laguerre n` at fixed `x > 0`.
* `Polynomial.exists_pos_and_neg_aeval_laguerre`: infinite sign changes at every `x > 0`.
-/

public section

open PaperLib.Polynomial
noncomputable section

open Asymptotics Complex Filter MeasureTheory Set intervalIntegral
open scoped ComplexConjugate ContDiff Real Topology

namespace Polynomial

/-! ### Section 1: Bridge Between `PaperLib.Polynomial.laguerre` and
`ProbabilityTheory.laguerrePoly` -/
section Bridge

/-- Scalar extension of `PaperLib.Polynomial.laguerre n` to `ℝ[X]` agrees with
`ProbabilityTheory.laguerrePolynomial 0 n`. -/
theorem map_laguerre_eq_laguerrePolynomial (n : ℕ) :
    (laguerre n).map (algebraMap ℚ ℝ) = ProbabilityTheory.laguerrePolynomial 0 n := by
  rw [← genLaguerre_zero_param ℝ n, ← Nat.cast_zero, genLaguerre_natCast_eq_laguerrePolynomial 0 n]

/-- Evaluation of `(laguerre n).map (algebraMap ℚ ℝ)` at `x : ℝ` agrees with
`ProbabilityTheory.laguerrePoly 0 n x`. -/
theorem eval_map_laguerre_eq_laguerrePoly (n : ℕ) (x : ℝ) :
    ((laguerre n).map (algebraMap ℚ ℝ)).eval x = ProbabilityTheory.laguerrePoly 0 n x := by
  rw [map_laguerre_eq_laguerrePolynomial, ProbabilityTheory.eval_laguerrePolynomial]

/-- Evaluation of `PaperLib.Polynomial.laguerre n` at `x : ℝ` via `aeval` agrees with
`ProbabilityTheory.laguerrePoly 0 n x`. -/
theorem aeval_laguerre_eq_laguerrePoly (n : ℕ) (x : ℝ) :
    aeval x (laguerre n) = ProbabilityTheory.laguerrePoly 0 n x := by
  rw [aeval_def, eval₂_eq_eval_map, eval_map_laguerre_eq_laguerrePoly]
end Bridge

/-! ### Section 2: General 1D Stationary-Phase Integral Estimates -/

section StationaryPhase

private noncomputable def oscKer (A θ : ℝ) : ℂ := exp (-2 * I * (A : ℂ) * Real.sin θ)
private lemma oscKer_def (A θ : ℝ) : oscKer A θ = exp (-2 * I * (A : ℂ) * Real.sin θ) := rfl
private lemma continuous_oscKer (A : ℝ) : Continuous (oscKer A) := by unfold oscKer; fun_prop
private lemma norm_coe_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
  rw [Complex.norm_real, Real.norm_of_nonneg hr]
private lemma norm_oscKer (A θ : ℝ) : ‖oscKer A θ‖ = 1 := by
  unfold oscKer
  rw [show -2 * I * (A : ℂ) * Real.sin θ = ((-2 * A * Real.sin θ : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]
private lemma norm_inv_two_I_mul (A : ℝ) (hA0 : 0 < A) : ‖(-2 * I * (A : ℂ))⁻¹‖ = (2 * A)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_I, mul_one,
    norm_coe_nonneg hA0.le]
private lemma hasDerivAt_oscKer (A θ : ℝ) :
    HasDerivAt (oscKer A) ((-2 * I * (A : ℂ) * Real.cos θ) * oscKer A θ) θ := by
  unfold oscKer; have h := (((Real.hasDerivAt_sin θ).ofReal_comp).const_mul (-2 * I * (A : ℂ))).cexp
  exact h.congr_deriv (by simp; ring)
private lemma oscKer_conj_neg (A u : ℝ) : conj (oscKer A (-u)) = oscKer A u := by
  unfold oscKer
  rw [← exp_conj, map_mul, map_mul, map_mul, map_neg, map_ofNat, conj_ofReal, conj_I, conj_ofReal,
    Real.sin_neg, ofReal_neg]; congr 1; ring
private lemma oscKer_pi_sub (A u : ℝ) : oscKer A (π - u) = oscKer A u := by
  unfold oscKer; rw [Real.sin_pi_sub]
private lemma oscKer_add_two_pi (A θ : ℝ) : oscKer A (θ + 2 * π) = oscKer A θ := by
  unfold oscKer; rw [Real.sin_add_two_pi]
private lemma cos_ge_half_pi_div_two_sub {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ π / 2) :
    (π / 2 - θ) / 2 ≤ Real.cos θ := by
  rw [← Real.sin_pi_div_two_sub]; have h1 := Real.mul_le_sin (sub_nonneg.mpr hθ) (sub_le_self _ hθ0)
  have hpi : π < 4 := Real.pi_lt_four
  exact (show (π / 2 - θ) / 2 ≤ 2 / π * (π / 2 - θ) by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ two_pos Real.pi_pos]; nlinarith).trans h1
private lemma cos_pos_on_subinterval {δ : ℝ} (hδ0 : 0 < δ) :
    ∀ θ ∈ Icc (0 : ℝ) (π / 2 - δ), 0 < Real.cos θ := fun θ hθ ↦ by
  have hθle : θ ≤ π / 2 - δ := hθ.2; linarith [cos_ge_half_pi_div_two_sub hθ.1 (by linarith)]
private lemma hasDerivAt_conj_neg {f f' : ℝ → ℂ} {u : ℝ} (hfm : HasDerivAt f (f' (-u)) (-u)) :
    HasDerivAt (fun t : ℝ ↦ conj (f (-t))) (-conj (f' (-u))) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ f (-t)) (-f' (-u)) u :=
    ((hfm.scomp u (hasDerivAt_neg u)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
  exact ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt u h1).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
private lemma hasDerivAt_neg_conj_neg {f' f'' : ℝ → ℂ} {u : ℝ}
    (hfm : HasDerivAt f' (f'' (-u)) (-u)) :
    HasDerivAt (fun t : ℝ ↦ -conj (f' (-t))) (conj (f'' (-u))) u :=
  (hasDerivAt_conj_neg hfm).neg.congr_deriv (by simp)
private lemma integral_inv_cos_le {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) :
    ∫ θ in (0 : ℝ)..(π / 2 - δ), (Real.cos θ)⁻¹ ≤ 4 / δ := by
  set b := π / 2 - δ; have hb0 : 0 ≤ b := sub_nonneg.mpr hδ
  have hcos_pos := cos_pos_on_subinterval hδ0
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ (Real.cos θ)⁻¹) volume 0 b :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hb0]
      exact ContinuousOn.inv₀ Real.continuous_cos.continuousOn fun θ hθ ↦ (hcos_pos θ hθ).ne')
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦ 2 * (π / 2 - θ)⁻¹) volume 0 b :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hb0]; exact ContinuousOn.mul continuousOn_const
        (ContinuousOn.inv₀ (by fun_prop) fun θ hθ ↦ by have hθle : θ ≤ π / 2 - δ := hθ.2; linarith))
  have hinv_pi : ∫ θ in (0 : ℝ)..b, (π / 2 - θ)⁻¹ ≤ 2 / δ := by
    have hcomp := integral_comp_sub_left (fun t : ℝ ↦ t⁻¹) (π / 2) (a := (0 : ℝ)) (b := b)
    rw [show π / 2 - b = δ by simp [b], sub_zero] at hcomp
    rw [hcomp, _root_.integral_inv_of_pos hδ0 (by positivity)]
    have hpi : π / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    linarith [Real.log_le_sub_one_of_pos (div_pos Real.pi_div_two_pos hδ0),
      div_le_div_of_nonneg_right hpi hδ0.le]
  calc ∫ θ in (0 : ℝ)..b, (Real.cos θ)⁻¹ ≤ ∫ θ in (0 : ℝ)..b, 2 * (π / 2 - θ)⁻¹ :=
        integral_mono_on hb0 hint1 hint2 fun θ hθ ↦ by
          have hθle : θ ≤ π / 2 - δ := hθ.2
          simpa [div_eq_mul_inv, mul_comm] using inv_anti₀ (by linarith : 0 < (π / 2 - θ) / 2)
            (cos_ge_half_pi_div_two_sub hθ.1 (by linarith))
    _ = 2 * ∫ θ in (0 : ℝ)..b, (π / 2 - θ)⁻¹ := intervalIntegral.integral_const_mul _ _
    _ ≤ 4 / δ := (mul_le_mul_of_nonneg_left hinv_pi zero_le_two).trans_eq (by ring)
private lemma integral_sin_div_cos_sq_le {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) :
    ∫ θ in (0 : ℝ)..(π / 2 - δ), Real.sin θ / Real.cos θ ^ 2 ≤ 2 / δ := by
  set b := π / 2 - δ; have hb0 : 0 ≤ b := sub_nonneg.mpr hδ
  have hcos_pos := cos_pos_on_subinterval hδ0
  rw [integral_eq_sub_of_hasDerivAt (fun θ hθ ↦ by
      rw [uIcc_of_le hb0] at hθ
      exact ((Real.hasDerivAt_cos θ).inv (hcos_pos θ hθ).ne').congr_deriv (by ring))
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hb0]; exact ContinuousOn.div Real.continuous_sin.continuousOn
        ((Real.continuous_cos.pow 2).continuousOn) fun θ hθ ↦ pow_ne_zero 2 (hcos_pos θ hθ).ne'))]
  simp only [Pi.inv_apply, Real.cos_zero, inv_one]
  have hinv : (Real.cos b)⁻¹ ≤ 2 / δ := by
    rw [show (2 : ℝ) / δ = (δ / 2)⁻¹ by ring]; exact inv_anti₀ (by positivity)
      (by simpa [b] using cos_ge_half_pi_div_two_sub hb0 (sub_le_self _ hδ0.le))
  linarith
private lemma integral_neg_pi_div_two_pi_div_two_conj_split {f : ℝ → ℂ} {A : ℝ}
    (hf_cont : ContinuousOn f (Icc (-(π / 2)) (π / 2))) :
    ∫ θ in (-(π / 2))..(π / 2), f θ * oscKer A θ = (∫ θ in (0 : ℝ)..(π / 2), f θ * oscKer A θ) +
      conj (∫ u in (0 : ℝ)..(π / 2), conj (f (-u)) * oscKer A u) := by
  have hint_full : IntervalIntegrable (fun θ ↦ f θ * oscKer A θ) volume (-(π / 2)) (π / 2) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le (by linarith [Real.pi_pos])]
    exact hf_cont.mul (continuous_oscKer A).continuousOn
  have hmem0 : (0 : ℝ) ∈ uIcc (-(π / 2)) (π / 2) :=
    mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], by positivity⟩)
  have hsplit := (integral_add_adjacent_intervals
    (hint_full.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem0))
    (hint_full.mono_set (uIcc_subset_uIcc hmem0 right_mem_uIcc))).symm
  have hconj : ∫ θ in (-(π / 2))..0, f θ * oscKer A θ =
      conj (∫ u in (0 : ℝ)..(π / 2), conj (f (-u)) * oscKer A u) := by
    have hcomp := integral_comp_neg (a := (0 : ℝ)) (b := π / 2) (fun θ ↦ f θ * oscKer A θ)
    rw [neg_zero] at hcomp; rw [← hcomp, ← intervalIntegral_conj]
    refine integral_congr fun u _ ↦ ?_; rw [map_mul, conj_conj, ← oscKer_conj_neg A u, conj_conj]
  rw [hsplit, hconj, add_comm]
private lemma norm_integral_periodic_split_le {f : ℝ → ℂ} {A : ℝ}
    (hf_cont : Continuous f) (hper : Function.Periodic f (2 * π)) :
    ‖∫ θ in (-π)..π, f θ * oscKer A θ‖ ≤ ‖∫ θ in (-(π / 2))..(π / 2), f θ * oscKer A θ‖ +
      ‖∫ u in (-(π / 2))..(π / 2), f (π - u) * oscKer A u‖ := by
  let g : ℝ → ℂ := fun θ ↦ f θ * oscKer A θ
  have hg_per : Function.Periodic g (2 * π) :=
    fun θ ↦ by dsimp only [g]; rw [hper θ, oscKer_add_two_pi]
  have hshift := hg_per.intervalIntegral_add_eq (-π) (-(π / 2))
  rw [show -π + 2 * π = π by ring, show -(π / 2) + 2 * π = 3 * π / 2 by ring] at hshift
  have hg_cont : Continuous g := hf_cont.mul (continuous_oscKer A)
  have hsplit := (integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) (-(π / 2)) (π / 2))
    (hg_cont.intervalIntegrable (μ := volume) (π / 2) (3 * π / 2))).symm
  have hrefl : ∫ θ in (π / 2)..(3 * π / 2), g θ =
      ∫ u in (-(π / 2))..(π / 2), f (π - u) * oscKer A u := by
    have hcomp := integral_comp_sub_left g π (a := -(π / 2)) (b := π / 2)
    rw [show π - π / 2 = π / 2 by ring, show π - -(π / 2) = 3 * π / 2 by ring] at hcomp
    rw [← hcomp]; exact integral_congr fun u _ ↦ by dsimp only [g]; rw [oscKer_pi_sub]
  rw [hshift, hsplit, hrefl]; exact norm_add_le _ _
private lemma ibp_one_step_oscKer {f f' : ℝ → ℂ} {A b : ℝ} (hA0 : 0 < A) (hb0 : 0 ≤ b)
    (hcos_pos : ∀ θ ∈ Icc (0 : ℝ) b, 0 < Real.cos θ)
    (hf : ∀ θ ∈ Icc (0 : ℝ) b, HasDerivAt f (f' θ) θ) (hf'_cont : ContinuousOn f' (Icc 0 b)) :
    let c : ℂ := (-2 * I * (A : ℂ))⁻¹; let F : ℝ → ℂ := fun θ ↦ c * (f θ / (Real.cos θ : ℂ))
    let F' : ℝ → ℂ :=
      fun θ ↦ c * (f' θ / (Real.cos θ : ℂ) + f θ * (Real.sin θ : ℂ) / (Real.cos θ : ℂ) ^ 2)
    ∫ θ in (0 : ℝ)..b, f θ * oscKer A θ =
      F b * oscKer A b - F 0 * oscKer A 0 - ∫ θ in (0 : ℝ)..b, F' θ * oscKer A θ := by
  intro c F F'
  have hcos_ne : ∀ θ ∈ Icc (0 : ℝ) b, (Real.cos θ : ℂ) ≠ 0 :=
    fun θ hθ ↦ ofReal_ne_zero.mpr (hcos_pos θ hθ).ne'
  have hf_cont : ContinuousOn f (Icc 0 b) := fun θ hθ ↦ (hf θ hθ).continuousAt.continuousWithinAt
  have hF_deriv : ∀ θ ∈ uIcc 0 b, HasDerivAt F (F' θ) θ := fun θ hθ ↦ by
    rw [uIcc_of_le hb0] at hθ
    have hcos_d : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) (-Real.sin θ : ℂ) θ :=
      (Real.hasDerivAt_cos θ).ofReal_comp.congr_deriv (by simp)
    refine ((hf θ hθ).div hcos_d (hcos_ne θ hθ) |>.const_mul c).congr_deriv ?_
    dsimp only [F']; field_simp [hcos_ne θ hθ]; ring
  have hF'_int : IntervalIntegrable F' volume 0 b := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hb0]
    exact ContinuousOn.mul continuousOn_const ((hf'_cont.div (by fun_prop) hcos_ne).add
      ((hf_cont.mul (by fun_prop)).div (by fun_prop) fun θ hθ ↦ pow_ne_zero 2 (hcos_ne θ hθ)))
  have hibp := integral_mul_deriv_eq_deriv_mul hF_deriv (fun θ _ ↦ hasDerivAt_oscKer A θ) hF'_int
    (Continuous.intervalIntegrable (by unfold oscKer; fun_prop) 0 b)
  have heq : ∫ θ in (0 : ℝ)..b, F θ * ((-2 * I * (A : ℂ) * Real.cos θ) * oscKer A θ) =
      ∫ θ in (0 : ℝ)..b, f θ * oscKer A θ :=
    integral_congr fun θ hθ ↦ by
      rw [uIcc_of_le hb0] at hθ; dsimp only [F, c]
      field_simp [ofReal_ne_zero.mpr hA0.ne', I_ne_zero, hcos_ne θ hθ]
      rw [mul_comm (f θ), mul_assoc, mul_div_cancel_left₀ _ (hcos_ne θ hθ)]
  simpa only [heq] using hibp

/-- One-dimensional `C¹` stationary-phase estimate on `[0, π / 2]` for the phase `-2 * A * sin θ`.
If `f` is `C¹` on `[0, π / 2]` with `‖f θ‖ ≤ M₀` and `‖f' θ‖ ≤ M₁`, then for every `1 ≤ A`,
`‖∫ θ in 0..(π / 2), f θ * exp (-2 * I * A * sin θ)‖ ≤ 4 * (M₀ + M₁) * A ^ (-1 / 2 : ℝ)`. -/
theorem norm_integral_Icc_zero_pi_div_two_mul_cexp_sin_le {f f' : ℝ → ℂ} {M₀ M₁ A : ℝ}
    (hf : ∀ θ ∈ Icc (0 : ℝ) (π / 2), HasDerivAt f (f' θ) θ)
    (hf'_cont : ContinuousOn f' (Icc (0 : ℝ) (π / 2)))
    (hM₀ : ∀ θ ∈ Icc (0 : ℝ) (π / 2), ‖f θ‖ ≤ M₀)
    (hM₁ : ∀ θ ∈ Icc (0 : ℝ) (π / 2), ‖f' θ‖ ≤ M₁) (hA : 1 ≤ A) :
    ‖∫ θ in (0 : ℝ)..(π / 2), f θ * exp (-2 * I * (A : ℂ) * Real.sin θ)‖ ≤
      4 * (M₀ + M₁) * A ^ (-1 / 2 : ℝ) := by
  change ‖∫ θ in (0 : ℝ)..(π / 2), f θ * oscKer A θ‖ ≤ 4 * (M₀ + M₁) * A ^ (-1 / 2 : ℝ)
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  set δ := A ^ (-1 / 2 : ℝ); have hδ0 : 0 < δ := Real.rpow_pos_of_pos hA0 _
  have hδlt : δ < π / 2 := (Real.rpow_le_one_of_one_le_of_nonpos hA (by norm_num)).trans_lt
    (by linarith [Real.pi_gt_three])
  set b := π / 2 - δ; have hb0 : 0 ≤ b := sub_nonneg.mpr hδlt.le
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, by positivity⟩)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, by positivity⟩)
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) (π / 2)) :=
    fun θ hθ ↦ (hf θ hθ).continuousAt.continuousWithinAt
  have hint_full : IntervalIntegrable (fun θ ↦ f θ * oscKer A θ) volume 0 (π / 2) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le (by positivity)]
    exact hf_cont.mul (continuous_oscKer A).continuousOn
  have hmemb : b ∈ uIcc (0 : ℝ) (π / 2) := mem_uIcc.mpr (Or.inl ⟨hb0, sub_le_self _ hδ0.le⟩)
  have hsplit := (integral_add_adjacent_intervals
    (hint_full.mono_set (uIcc_subset_uIcc left_mem_uIcc hmemb))
    (hint_full.mono_set (uIcc_subset_uIcc hmemb right_mem_uIcc))).symm
  have htail : ‖∫ θ in b..(π / 2), f θ * oscKer A θ‖ ≤ M₀ * δ := by
    simpa [b, abs_of_pos hδ0] using norm_integral_le_of_norm_le_const
      (a := b) (b := π / 2) (C := M₀) fun θ hθ ↦ by
        rw [uIoc_of_le (by dsimp only [b]; linarith)] at hθ
        rw [norm_mul, norm_oscKer, mul_one]; exact hM₀ θ ⟨hb0.trans hθ.1.le, hθ.2⟩
  have hcos_pos := cos_pos_on_subinterval hδ0
  have hIcc_sub : Icc 0 b ⊆ Icc 0 (π / 2) := Icc_subset_Icc_right (sub_le_self _ hδ0.le)
  have hibp := ibp_one_step_oscKer hA0 hb0 hcos_pos
    (fun θ hθ ↦ hf θ (hIcc_sub hθ)) (hf'_cont.mono hIcc_sub)
  set c : ℂ := (-2 * I * (A : ℂ))⁻¹; set F : ℝ → ℂ := fun θ ↦ c * (f θ / (Real.cos θ : ℂ))
  set F' : ℝ → ℂ :=
    fun θ ↦ c * (f' θ / (Real.cos θ : ℂ) + f θ * (Real.sin θ : ℂ) / (Real.cos θ : ℂ) ^ 2)
  have hnorm_c : ‖c‖ = (2 * A)⁻¹ := norm_inv_two_I_mul A hA0
  have hinv_eq : A⁻¹ * δ⁻¹ = δ := by
    dsimp only [δ]; rw [← Real.rpow_neg_one A, ← Real.rpow_neg hA0.le, ← Real.rpow_add hA0]
    congr 1; norm_num
  have hb_term : ‖F b * oscKer A b‖ ≤ M₀ * δ := by
    have hcosb : δ / 2 ≤ Real.cos b := by
      simpa [b] using cos_ge_half_pi_div_two_sub hb0 (sub_le_self _ hδ0.le)
    rw [norm_mul, norm_oscKer, mul_one]; dsimp only [F]
    rw [norm_mul, norm_div, hnorm_c, norm_coe_nonneg (hcos_pos b ⟨hb0, le_rfl⟩).le]
    exact ((mul_le_mul_of_nonneg_left (div_le_div₀ hM₀_nn (hM₀ b ⟨hb0, sub_le_self _ hδ0.le⟩)
      (by positivity) hcosb) (by positivity))).trans_eq
      (by rw [show (2 * A)⁻¹ * (M₀ / (δ / 2)) = M₀ * (A⁻¹ * δ⁻¹) by ring, hinv_eq])
  have h0_term : ‖F 0 * oscKer A 0‖ ≤ (1 / 2) * M₀ * δ := by
    rw [norm_mul, norm_oscKer, mul_one]; dsimp only [F]
    rw [norm_mul, norm_div, hnorm_c, Real.cos_zero, ofReal_one, norm_one, div_one]
    exact (mul_le_mul_of_nonneg_left (hM₀ 0 ⟨le_rfl, by positivity⟩) (by positivity)).trans
      (by rw [show (2 * A)⁻¹ * M₀ = (1 / 2) * M₀ * A⁻¹ by ring]; gcongr
          rw [← Real.rpow_neg_one A]; exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num))
  have hF'v_bound : ‖∫ θ in (0 : ℝ)..b, F' θ * oscKer A θ‖ ≤ (M₀ + 2 * M₁) * δ := by
    have hint1 : IntervalIntegrable (fun θ : ℝ ↦ M₁ * (Real.cos θ)⁻¹) volume 0 b :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hb0]; exact ContinuousOn.mul continuousOn_const
          (ContinuousOn.inv₀ Real.continuous_cos.continuousOn fun θ hθ ↦ (hcos_pos θ hθ).ne'))
    have hint2 : IntervalIntegrable (fun θ : ℝ ↦ M₀ * (Real.sin θ / Real.cos θ ^ 2)) volume 0 b :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hb0]; refine ContinuousOn.mul continuousOn_const ?_
        exact ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ ↦
          pow_ne_zero 2 (hcos_pos θ hθ).ne')
    have hle := norm_integral_le_of_norm_le (f := fun θ ↦ F' θ * oscKer A θ)
      (g := fun θ ↦ (2 * A)⁻¹ * (M₁ * (Real.cos θ)⁻¹ + M₀ * (Real.sin θ / Real.cos θ ^ 2)))
      hb0 (Eventually.of_forall fun θ hθ ↦ by
        have hθfull : θ ∈ Icc (0 : ℝ) (π / 2) := ⟨hθ.1.le, hθ.2.trans (sub_le_self _ hδ0.le)⟩
        have hcos_nn : 0 ≤ Real.cos θ := (hcos_pos θ ⟨hθ.1.le, hθ.2⟩).le
        have hsin_nn : 0 ≤ Real.sin θ :=
          Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (hθfull.2.trans (by linarith [Real.pi_pos]))
        rw [norm_mul, norm_oscKer, mul_one]; dsimp only [F']; rw [norm_mul, hnorm_c]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
        rw [norm_div, norm_coe_nonneg hcos_nn, norm_div, norm_mul, norm_pow,
          norm_coe_nonneg hsin_nn, norm_coe_nonneg hcos_nn]
        exact add_le_add
          (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (hM₁ θ hθfull) (by positivity))
          (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (hM₀ θ hθfull) (by positivity)))
      ((hint1.add hint2).const_mul (2 * A)⁻¹)
    rw [intervalIntegral.integral_const_mul, integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
    exact (hle.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (integral_inv_cos_le hδ0 hδlt.le) hM₁_nn)
        (mul_le_mul_of_nonneg_left (integral_sin_div_cos_sq_le hδ0 hδlt.le) hM₀_nn))
      (by positivity))).trans_eq (by rw [show (2 * A)⁻¹ * (M₁ * (4 / δ) + M₀ * (2 / δ)) =
        (M₀ + 2 * M₁) * (A⁻¹ * δ⁻¹) by ring, hinv_eq])
  rw [hsplit, hibp]
  exact ((norm_add_le _ _).trans (add_le_add
    (((norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)).trans
      (show ‖F b * oscKer A b‖ + ‖F 0 * oscKer A 0‖ + ‖∫ θ in (0 : ℝ)..b, F' θ * oscKer A θ‖ ≤
        ((5 / 2) * M₀ + 2 * M₁) * δ by linarith)) htail)).trans (by nlinarith [hδ0])
private lemma norm_integral_Icc_neg_pi_div_two_pi_div_two_mul_cexp_sin_le
    {f f' : ℝ → ℂ} {M₀ M₁ A : ℝ}
    (hf : ∀ θ ∈ Icc (-(π / 2)) (π / 2), HasDerivAt f (f' θ) θ)
    (hf'_cont : ContinuousOn f' (Icc (-(π / 2)) (π / 2)))
    (hM₀ : ∀ θ ∈ Icc (-(π / 2)) (π / 2), ‖f θ‖ ≤ M₀)
    (hM₁ : ∀ θ ∈ Icc (-(π / 2)) (π / 2), ‖f' θ‖ ≤ M₁) (hA : 1 ≤ A) :
    ‖∫ θ in (-(π / 2))..(π / 2), f θ * oscKer A θ‖ ≤ 8 * (M₀ + M₁) * A ^ (-1 / 2 : ℝ) := by
  have hf_cont : ContinuousOn f (Icc (-(π / 2)) (π / 2)) :=
    fun θ hθ ↦ (hf θ hθ).continuousAt.continuousWithinAt
  have hpos_bd := norm_integral_Icc_zero_pi_div_two_mul_cexp_sin_le
    (fun θ hθ ↦ hf θ ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    (hf'_cont.mono (Icc_subset_Icc_left (by linarith [Real.pi_pos])))
    (fun θ hθ ↦ hM₀ θ ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    (fun θ hθ ↦ hM₁ θ ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩) hA
  have hneg_bd := norm_integral_Icc_zero_pi_div_two_mul_cexp_sin_le
    (fun u hu ↦ hasDerivAt_conj_neg (hf (-u) ⟨by linarith [hu.2], by linarith [hu.1, Real.pi_pos]⟩))
    (continuous_conj.comp_continuousOn (hf'_cont.comp continuous_neg.continuousOn
      fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1, Real.pi_pos]⟩)).neg
    (fun u hu ↦ by simpa using hM₀ (-u) ⟨by linarith [hu.2], by linarith [hu.1, Real.pi_pos]⟩)
    (fun u hu ↦ by simpa using hM₁ (-u) ⟨by linarith [hu.2], by linarith [hu.1, Real.pi_pos]⟩) hA
  rw [integral_neg_pi_div_two_pi_div_two_conj_split hf_cont]; simp only [oscKer_def]
  exact (norm_add_le _ _).trans (by rw [RCLike.norm_conj]; linarith [add_le_add hpos_bd hneg_bd])

/-- General one-dimensional `C¹` stationary-phase estimate over `[-π, π]` for a `2π`-periodic
amplitude `ψ : ℝ → ℂ` and phase `-2 * A * sin θ` (`1 ≤ A`). -/
theorem norm_integral_periodic_mul_cexp_sin_le {ψ : ℝ → ℂ} {M₀ M₁ A : ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hper : Function.Periodic ψ (2 * π))
    (hM₀ : ∀ θ, ‖ψ θ‖ ≤ M₀) (hM₁ : ∀ θ, ‖deriv ψ θ‖ ≤ M₁) (hA : 1 ≤ A) :
    ‖∫ θ in (-π)..π, ψ θ * exp (-2 * I * (A : ℂ) * Real.sin θ)‖ ≤
      16 * (M₀ + M₁) * A ^ (-1 / 2 : ℝ) := by
  change ‖∫ θ in (-π)..π, ψ θ * oscKer A θ‖ ≤ 16 * (M₀ + M₁) * A ^ (-1 / 2 : ℝ)
  have hψ_deriv : ∀ θ, HasDerivAt ψ (deriv ψ θ) θ :=
    fun θ ↦ (hψ.differentiable one_ne_zero θ).hasDerivAt
  have hψ'_cont : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  have hbd1 := norm_integral_Icc_neg_pi_div_two_pi_div_two_mul_cexp_sin_le
    (fun θ _ ↦ hψ_deriv θ) hψ'_cont.continuousOn (fun θ _ ↦ hM₀ θ) (fun θ _ ↦ hM₁ θ) hA
  have hψr_deriv : ∀ u ∈ Icc (-(π / 2)) (π / 2),
      HasDerivAt (fun t : ℝ ↦ ψ (π - t)) (-deriv ψ (π - u)) u := fun u _ ↦
    (((hψ_deriv (π - u)).scomp u ((hasDerivAt_id' u).const_sub π)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
  have hbd2 := norm_integral_Icc_neg_pi_div_two_pi_div_two_mul_cexp_sin_le hψr_deriv
    (hψ'_cont.comp (continuous_const.sub continuous_id)).neg.continuousOn
    (fun u _ ↦ hM₀ (π - u)) (fun u _ ↦ by simpa using hM₁ (π - u)) hA
  exact (norm_integral_periodic_split_le hψ.continuous hper).trans (by
    linarith [add_le_add hbd1 hbd2])
private lemma norm_taylor_two_le_of_zero {g g' g'' : ℝ → ℂ} {M₂ : ℝ}
    (hg : ∀ θ ∈ Icc (0 : ℝ) (π / 2), HasDerivAt g (g' θ) θ)
    (hg' : ∀ θ ∈ Icc (0 : ℝ) (π / 2), HasDerivAt g' (g'' θ) θ)
    (hg''_cont : ContinuousOn g'' (Icc (0 : ℝ) (π / 2))) (h0 : g (π / 2) = 0) (h1 : g' (π / 2) = 0)
    (hM₂ : ∀ θ ∈ Icc (0 : ℝ) (π / 2), ‖g'' θ‖ ≤ M₂) :
    ∀ θ ∈ Icc (0 : ℝ) (π / 2), ‖g' θ‖ ≤ M₂ * (π / 2 - θ) ∧ ‖g θ‖ ≤ (M₂ / 2) * (π / 2 - θ) ^ 2 := by
  intro θ hθ
  have hg'_bd : ∀ s ∈ Icc (0 : ℝ) (π / 2), ‖g' s‖ ≤ M₂ * (π / 2 - s) := fun s hs ↦ by
    have hsub_s : uIcc s (π / 2) ⊆ Icc 0 (π / 2) := by
      rw [uIcc_of_le hs.2]; exact Icc_subset_Icc_left hs.1
    have hftc := integral_eq_sub_of_hasDerivAt (fun t ht ↦ hg' t (hsub_s ht))
      (hg''_cont.mono hsub_s).intervalIntegrable
    rw [h1, zero_sub] at hftc
    rw [show ‖g' s‖ = ‖∫ t in s..(π / 2), g'' t‖ by rw [← norm_neg (g' s), ← hftc]]
    exact (norm_integral_le_of_norm_le_const (a := s) (b := π / 2) (C := M₂) fun t ht ↦ by
      rw [uIoc_of_le hs.2] at ht; exact hM₂ t ⟨hs.1.trans ht.1.le, ht.2⟩).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hs.2)])
  refine ⟨hg'_bd θ hθ, ?_⟩
  have hsub : uIcc θ (π / 2) ⊆ Icc 0 (π / 2) := by
    rw [uIcc_of_le hθ.2]; exact Icc_subset_Icc_left hθ.1
  have hg'_cont : ContinuousOn g' (Icc 0 (π / 2)) :=
    fun t ht ↦ (hg' t ht).continuousAt.continuousWithinAt
  have hftc := integral_eq_sub_of_hasDerivAt (fun t ht ↦ hg t (hsub ht))
    (hg'_cont.mono hsub).intervalIntegrable
  rw [h0, zero_sub] at hftc
  rw [show ‖g θ‖ = ‖∫ t in θ..(π / 2), g' t‖ by rw [← norm_neg (g θ), ← hftc]]
  exact (norm_integral_le_of_norm_le hθ.2
    (Eventually.of_forall fun t ht ↦ hg'_bd t ⟨hθ.1.trans ht.1.le, ht.2⟩)
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)).trans_eq (by
      rw [intervalIntegral.integral_const_mul, integral_comp_sub_left (fun t : ℝ ↦ t) (π / 2),
        sub_self, _root_.integral_id, zero_pow two_ne_zero]; ring)
private noncomputable def doubleIBPKernel (g' g'' g : ℝ → ℂ) (A : ℝ) (θ : ℝ) : ℂ :=
  (-2 * I * (A : ℂ))⁻¹ ^ 2 *
    (g'' θ / (Real.cos θ : ℂ) ^ 2 + 3 * g' θ * (Real.sin θ : ℂ) / (Real.cos θ : ℂ) ^ 3 +
      g θ * (1 + 2 * (Real.sin θ : ℂ) ^ 2) / (Real.cos θ : ℂ) ^ 4)
private lemma norm_doubleIBPKernel_le {g g' g'' : ℝ → ℂ} {M₂ A δ : ℝ} (hA0 : 0 < A)
    (hδ0 : 0 < δ) (hM₂_nn : 0 ≤ M₂) (htaylor : ∀ θ ∈ Icc (0 : ℝ) (π / 2),
      ‖g' θ‖ ≤ M₂ * (π / 2 - θ) ∧ ‖g θ‖ ≤ (M₂ / 2) * (π / 2 - θ) ^ 2)
    (hM₂ : ∀ θ ∈ Icc (0 : ℝ) (π / 2), ‖g'' θ‖ ≤ M₂) :
    ∀ θ ∈ Icc (0 : ℝ) (π / 2 - δ),
      ‖doubleIBPKernel g' g'' g A θ‖ ≤ 13 * M₂ * (A ^ 2)⁻¹ * (π / 2 - θ) ^ (-2 : ℤ) := by
  intro θ hθ; have hθle : θ ≤ π / 2 - δ := hθ.2
  have hθfull : θ ∈ Icc (0 : ℝ) (π / 2) := ⟨hθ.1, by linarith⟩
  set t := π / 2 - θ; have ht0 : 0 < t := by dsimp only [t]; linarith
  have hcos_pos : 0 < Real.cos θ := cos_pos_on_subinterval hδ0 θ hθ
  have hinv_cos : (Real.cos θ)⁻¹ ≤ 2 * t⁻¹ := by
    simpa [div_eq_mul_inv, mul_comm] using
      inv_anti₀ (by positivity : 0 < t / 2) (cos_ge_half_pi_div_two_sub hθ.1 hθfull.2)
  obtain ⟨hg'bd, hgbd⟩ := htaylor θ hθfull
  have hsin_bd : ‖Real.sin θ‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one θ
  have ht2 : t ^ (-2 : ℤ) = (t⁻¹) ^ 2 := by
    rw [zpow_neg, inv_pow, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
  have h1 : ‖g'' θ / (Real.cos θ : ℂ) ^ 2‖ ≤ 4 * M₂ * t ^ (-2 : ℤ) := by
    rw [norm_div, norm_pow, norm_coe_nonneg hcos_pos.le, div_eq_mul_inv, ← inv_pow]
    exact (mul_le_mul (hM₂ θ hθfull) (pow_le_pow_left₀ (by positivity) hinv_cos 2) (by positivity)
      hM₂_nn).trans_eq (by rw [ht2]; ring)
  have h2 : ‖3 * g' θ * (Real.sin θ : ℂ) / (Real.cos θ : ℂ) ^ 3‖ ≤ 24 * M₂ * t ^ (-2 : ℤ) := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, show ‖(3 : ℂ)‖ = 3 by norm_num, Complex.norm_real,
      norm_coe_nonneg hcos_pos.le, div_eq_mul_inv, ← inv_pow]
    exact (by gcongr : 3 * ‖g' θ‖ * ‖Real.sin θ‖ * (Real.cos θ)⁻¹ ^ 3 ≤
      3 * (M₂ * t) * 1 * (2 * t⁻¹) ^ 3).trans_eq (by rw [ht2]; field_simp [ht0.ne']; ring)
  have h3 : ‖g θ * (1 + 2 * (Real.sin θ : ℂ) ^ 2) / (Real.cos θ : ℂ) ^ 4‖ ≤
      24 * M₂ * t ^ (-2 : ℤ) := by
    have htri : ‖(1 : ℂ) + 2 * (Real.sin θ : ℂ) ^ 2‖ ≤ 3 := (norm_add_le _ _).trans (by
      rw [norm_one, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real]
      have : 1 + 2 * ‖Real.sin θ‖ ^ 2 ≤ 1 + 2 * 1 ^ 2 := by gcongr
      linarith)
    rw [norm_div, norm_mul, norm_pow, norm_coe_nonneg hcos_pos.le, div_eq_mul_inv, ← inv_pow]
    exact (by gcongr : ‖g θ‖ * ‖(1 : ℂ) + 2 * (Real.sin θ : ℂ) ^ 2‖ * (Real.cos θ)⁻¹ ^ 4 ≤
      ((M₂ / 2) * t ^ 2) * 3 * (2 * t⁻¹) ^ 4).trans_eq (by rw [ht2]; field_simp [ht0.ne']; ring)
  dsimp only [doubleIBPKernel]; rw [norm_mul, norm_pow, norm_inv_two_I_mul A hA0, inv_pow]
  exact (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3))
    (by positivity)).trans_eq (by ring)
private lemma norm_integral_Icc_zero_pi_div_two_vanishing_le {g g' g'' : ℝ → ℂ} {M₂ A : ℝ}
    (hg : ∀ θ ∈ Icc (0 : ℝ) (π / 2), HasDerivAt g (g' θ) θ)
    (hg' : ∀ θ ∈ Icc (0 : ℝ) (π / 2), HasDerivAt g' (g'' θ) θ)
    (hg''_cont : ContinuousOn g'' (Icc (0 : ℝ) (π / 2))) (h0 : g (π / 2) = 0) (h1 : g' (π / 2) = 0)
    (hM₂ : ∀ θ ∈ Icc (0 : ℝ) (π / 2), ‖g'' θ‖ ≤ M₂) (hA : 1 ≤ A) :
    ‖(∫ θ in (0 : ℝ)..(π / 2), g θ * oscKer A θ) -
        (-(-2 * I * (A : ℂ))⁻¹ * g 0 + (-2 * I * (A : ℂ))⁻¹ ^ 2 * g' 0)‖ ≤
      16 * M₂ * A ^ (-3 / 2 : ℝ) := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  set δ := A ^ (-1 / 2 : ℝ); have hδ0 : 0 < δ := Real.rpow_pos_of_pos hA0 _
  have hδlt : δ < π / 2 := (Real.rpow_le_one_of_one_le_of_nonpos hA (by norm_num)).trans_lt
    (by linarith [Real.pi_gt_three])
  set b := π / 2 - δ; have hb0 : 0 ≤ b := sub_nonneg.mpr hδlt.le
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, by positivity⟩)
  have htaylor := norm_taylor_two_le_of_zero hg hg' hg''_cont h0 h1 hM₂
  have hg_cont : ContinuousOn g (Icc 0 (π / 2)) :=
    fun θ hθ ↦ (hg θ hθ).continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn g' (Icc 0 (π / 2)) :=
    fun θ hθ ↦ (hg' θ hθ).continuousAt.continuousWithinAt
  have hint_full : IntervalIntegrable (fun θ ↦ g θ * oscKer A θ) volume 0 (π / 2) :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le (by positivity)]; exact hg_cont.mul (continuous_oscKer A).continuousOn)
  have hmemb : b ∈ uIcc (0 : ℝ) (π / 2) := mem_uIcc.mpr (Or.inl ⟨hb0, sub_le_self _ hδ0.le⟩)
  have hsplit := (integral_add_adjacent_intervals
    (hint_full.mono_set (uIcc_subset_uIcc left_mem_uIcc hmemb))
    (hint_full.mono_set (uIcc_subset_uIcc hmemb right_mem_uIcc))).symm
  have hδ3 : δ ^ 3 = A ^ (-3 / 2 : ℝ) := by
    dsimp only [δ]; rw [← Real.rpow_natCast (A ^ (-1 / 2 : ℝ)) 3, ← Real.rpow_mul hA0.le]
    congr 1; norm_num
  have htail : ‖∫ θ in b..(π / 2), g θ * oscKer A θ‖ ≤ (1 / 2) * M₂ * A ^ (-3 / 2 : ℝ) := by
    refine (norm_integral_le_of_norm_le_const (a := b) (b := π / 2) (C := (M₂ / 2) * δ ^ 2)
      fun θ hθ ↦ ?_).trans_eq (by simp only [b, sub_sub_cancel, abs_of_pos hδ0]; rw [← hδ3]; ring)
    rw [uIoc_of_le (show b ≤ π / 2 from sub_le_self _ hδ0.le)] at hθ
    have hθle : b < θ := hθ.1; rw [norm_mul, norm_oscKer, mul_one]
    exact (htaylor θ ⟨hb0.trans hθle.le, hθ.2⟩).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hθ.2) (by dsimp only [b] at hθle; linarith) 2)
      (by positivity))
  have hcos_pos := cos_pos_on_subinterval hδ0
  have hcos_ne : ∀ θ ∈ Icc (0 : ℝ) b, (Real.cos θ : ℂ) ≠ 0 :=
    fun θ hθ ↦ ofReal_ne_zero.mpr (hcos_pos θ hθ).ne'
  have hIcc_sub : Icc 0 b ⊆ Icc 0 (π / 2) := Icc_subset_Icc_right (sub_le_self _ hδ0.le)
  have hibp1 := ibp_one_step_oscKer hA0 hb0 hcos_pos
    (fun θ hθ ↦ hg θ (hIcc_sub hθ)) (hg'_cont.mono hIcc_sub)
  set c : ℂ := (-2 * I * (A : ℂ))⁻¹; set F : ℝ → ℂ := fun θ ↦ c * (g θ / (Real.cos θ : ℂ))
  set F' : ℝ → ℂ :=
    fun θ ↦ c * (g' θ / (Real.cos θ : ℂ) + g θ * (Real.sin θ : ℂ) / (Real.cos θ : ℂ) ^ 2)
  let H : ℝ → ℂ :=
    fun θ ↦ c ^ 2 * (g' θ / (Real.cos θ : ℂ) ^ 2 + g θ * (Real.sin θ : ℂ) / (Real.cos θ : ℂ) ^ 3)
  let H' : ℝ → ℂ := doubleIBPKernel g' g'' g A; have hcA : (A : ℂ) ≠ 0 := ofReal_ne_zero.mpr hA0.ne'
  have hH_deriv : ∀ θ ∈ uIcc 0 b, HasDerivAt H (H' θ) θ := fun θ hθ ↦ by
    rw [uIcc_of_le hb0] at hθ; have hc_cos := hcos_ne θ hθ
    have hcos_d : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) (-Real.sin θ : ℂ) θ :=
      (Real.hasDerivAt_cos θ).ofReal_comp.congr_deriv (by simp)
    have hsin_d : HasDerivAt (fun t : ℝ ↦ (Real.sin t : ℂ)) (Real.cos θ : ℂ) θ :=
      (Real.hasDerivAt_sin θ).ofReal_comp.congr_deriv (by simp)
    refine (((hg' θ (hIcc_sub hθ)).div (hcos_d.fun_pow 2) (pow_ne_zero 2 hc_cos) |>.add
      (((hg θ (hIcc_sub hθ)).mul hsin_d).div (hcos_d.fun_pow 3)
        (pow_ne_zero 3 hc_cos))).const_mul (c ^ 2)).congr_deriv ?_
    dsimp only [H', doubleIBPKernel, Pi.mul_apply]; congr 1
    field_simp [hc_cos]
    rw [show (Real.sin θ : ℂ) ^ 2 = 1 - (Real.cos θ : ℂ) ^ 2 from
      eq_sub_of_add_eq' (by exact_mod_cast Real.cos_sq_add_sin_sq θ)]; ring
  have hH'_int : IntervalIntegrable H' volume 0 b := ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le hb0]; exact ContinuousOn.mul continuousOn_const
      ((((hg''_cont.mono hIcc_sub).div (by fun_prop) fun θ hθ ↦ pow_ne_zero 2 (hcos_ne θ hθ)).add
        (((continuousOn_const.mul (hg'_cont.mono hIcc_sub)).mul (by fun_prop)).div (by fun_prop)
          fun θ hθ ↦ pow_ne_zero 3 (hcos_ne θ hθ))).add
        (((hg_cont.mono hIcc_sub).mul (by fun_prop)).div (by fun_prop)
          fun θ hθ ↦ pow_ne_zero 4 (hcos_ne θ hθ))))
  have hibp2 := integral_mul_deriv_eq_deriv_mul hH_deriv (fun θ _ ↦ hasDerivAt_oscKer A θ) hH'_int
    (Continuous.intervalIntegrable (by unfold oscKer; fun_prop) 0 b)
  rw [show ∫ θ in (0 : ℝ)..b, H θ * ((-2 * I * (A : ℂ) * Real.cos θ) * oscKer A θ) =
      ∫ θ in (0 : ℝ)..b, F' θ * oscKer A θ from integral_congr fun θ hθ ↦ by
        rw [uIcc_of_le hb0] at hθ; dsimp only [H, F', c]; field_simp [hcA, I_ne_zero, hcos_ne θ hθ]]
    at hibp2
  have hid : (∫ θ in (0 : ℝ)..b, g θ * oscKer A θ) - (-c * g 0 + c ^ 2 * g' 0) =
      F b * oscKer A b - H b * oscKer A b + ∫ θ in (0 : ℝ)..b, H' θ * oscKer A θ := by
    rw [hibp1, hibp2, show F 0 * oscKer A 0 = c * g 0 by simp [F, oscKer],
      show H 0 * oscKer A 0 = c ^ 2 * g' 0 by simp [H, oscKer]]; ring
  have hnorm_c : ‖c‖ = (2 * A)⁻¹ := norm_inv_two_I_mul A hA0
  have hcosb : δ / 2 ≤ Real.cos b := by
    simpa [b] using cos_ge_half_pi_div_two_sub hb0 (sub_le_self _ hδ0.le)
  have hcosb_nn : 0 ≤ Real.cos b := (hcos_pos b ⟨hb0, le_rfl⟩).le
  have hA32_1 : A⁻¹ * δ = A ^ (-3 / 2 : ℝ) := by
    dsimp only [δ]; rw [← Real.rpow_neg_one A, ← Real.rpow_add hA0]; congr 1; norm_num
  have hA32_2 : (A ^ 2)⁻¹ * δ⁻¹ = A ^ (-3 / 2 : ℝ) := by
    dsimp only [δ]; rw [← Real.rpow_natCast A 2, ← Real.rpow_neg hA0.le, ← Real.rpow_neg hA0.le,
      ← Real.rpow_add hA0]; congr 1; norm_num
  have hgb : ‖g b‖ ≤ (M₂ / 2) * δ ^ 2 := by
    simpa [b] using (htaylor b ⟨hb0, sub_le_self _ hδ0.le⟩).2
  have hFb : ‖F b * oscKer A b‖ ≤ (1 / 2) * M₂ * A ^ (-3 / 2 : ℝ) := by
    rw [norm_mul, norm_oscKer, mul_one]; dsimp only [F]
    rw [norm_mul, norm_div, hnorm_c, norm_coe_nonneg hcosb_nn]
    calc (2 * A)⁻¹ * (‖g b‖ / Real.cos b) ≤ (2 * A)⁻¹ * (((M₂ / 2) * δ ^ 2) / (δ / 2)) := by gcongr
      _ = (1 / 2) * M₂ * A ^ (-3 / 2 : ℝ) := by rw [← hA32_1]; field_simp [hδ0.ne']
  have hHb : ‖H b * oscKer A b‖ ≤ 2 * M₂ * A ^ (-3 / 2 : ℝ) := by
    have hg'b : ‖g' b‖ ≤ M₂ * δ := by simpa [b] using (htaylor b ⟨hb0, sub_le_self _ hδ0.le⟩).1
    have hsinb : ‖Real.sin b‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one b
    rw [norm_mul, norm_oscKer, mul_one]; dsimp only [H]; rw [norm_mul, norm_pow, hnorm_c]
    calc ((2 * A)⁻¹) ^ 2 *
          ‖g' b / (Real.cos b : ℂ) ^ 2 + g b * (Real.sin b : ℂ) / (Real.cos b : ℂ) ^ 3‖
        ≤ ((2 * A)⁻¹) ^ 2 * (‖g' b‖ / Real.cos b ^ 2 + ‖g b‖ * ‖Real.sin b‖ / Real.cos b ^ 3) := by
          gcongr; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_div, norm_pow, norm_coe_nonneg hcosb_nn]
          · rw [norm_div, norm_mul, norm_pow, Complex.norm_real, norm_coe_nonneg hcosb_nn]
      _ ≤ ((2 * A)⁻¹) ^ 2 * ((M₂ * δ) / (δ / 2) ^ 2 + ((M₂ / 2) * δ ^ 2 * 1) / (δ / 2) ^ 3) := by
          gcongr
      _ = 2 * M₂ * A ^ (-3 / 2 : ℝ) := by rw [← hA32_2]; field_simp [hδ0.ne']; ring
  have hH'_bd : ‖∫ θ in (0 : ℝ)..b, H' θ * oscKer A θ‖ ≤ 13 * M₂ * A ^ (-3 / 2 : ℝ) := by
    have hnorm_le := norm_integral_le_of_norm_le hb0 (Eventually.of_forall fun θ _ ↦
        (by rw [norm_mul, norm_oscKer, mul_one] : ‖H' θ * oscKer A θ‖ ≤ ‖H' θ‖)) hH'_int.norm
    have hint2 : IntervalIntegrable
        (fun θ : ℝ ↦ 13 * M₂ * (A ^ 2)⁻¹ * (π / 2 - θ) ^ (-2 : ℤ)) volume 0 b :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hb0]
        exact ContinuousOn.mul continuousOn_const (ContinuousOn.zpow₀ (by fun_prop) _ fun θ hθ ↦
          Or.inl (by have hθle : θ ≤ π / 2 - δ := hθ.2; linarith)))
    have hsq_int : ∫ θ in (0 : ℝ)..b, (π / 2 - θ) ^ (-2 : ℤ) ≤ 1 / δ := by
      have hcomp := integral_comp_sub_left (fun t : ℝ ↦ t ^ (-2 : ℤ)) (π / 2) (a := 0) (b := b)
      rw [show π / 2 - b = δ by simp [b], sub_zero] at hcomp
      rw [hcomp, _root_.integral_zpow (Or.inr ⟨by norm_num, notMem_uIcc_of_lt hδ0 (by positivity)⟩)]
      norm_num; rw [show (2 / π - δ⁻¹) / (-1) = δ⁻¹ - 2 / π by ring]
      linarith [show 0 ≤ 2 / π by positivity]
    refine hnorm_le.trans ?_
    calc ∫ θ in (0 : ℝ)..b, ‖H' θ‖
        ≤ 13 * M₂ * (A ^ 2)⁻¹ * ∫ θ in (0 : ℝ)..b, (π / 2 - θ) ^ (-2 : ℤ) := by
          rw [← intervalIntegral.integral_const_mul]
          exact integral_mono_on hb0 hH'_int.norm hint2
            (norm_doubleIBPKernel_le hA0 hδ0 hM₂_nn htaylor hM₂)
      _ ≤ 13 * M₂ * (A ^ 2)⁻¹ * (1 / δ) := by gcongr
      _ = 13 * M₂ * A ^ (-3 / 2 : ℝ) := by rw [one_div, mul_assoc, hA32_2]
  rw [hsplit, show (∫ θ in (0 : ℝ)..b, g θ * oscKer A θ) +
        (∫ θ in b..(π / 2), g θ * oscKer A θ) - (-c * g 0 + c ^ 2 * g' 0) =
      ((∫ θ in (0 : ℝ)..b, g θ * oscKer A θ) - (-c * g 0 + c ^ 2 * g' 0)) +
        (∫ θ in b..(π / 2), g θ * oscKer A θ) by ring, hid]
  calc ‖F b * oscKer A b - H b * oscKer A b + (∫ θ in (0 : ℝ)..b, H' θ * oscKer A θ) +
          (∫ θ in b..(π / 2), g θ * oscKer A θ)‖
      ≤ ‖F b * oscKer A b‖ + ‖H b * oscKer A b‖ +
          ‖∫ θ in (0 : ℝ)..b, H' θ * oscKer A θ‖ + ‖∫ θ in b..(π / 2), g θ * oscKer A θ‖ :=
        (norm_add_le _ _).trans (by
          gcongr; exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _))
    _ ≤ (1 / 2) * M₂ * A ^ (-3 / 2 : ℝ) + 2 * M₂ * A ^ (-3 / 2 : ℝ) +
          13 * M₂ * A ^ (-3 / 2 : ℝ) + (1 / 2) * M₂ * A ^ (-3 / 2 : ℝ) := by gcongr
    _ = 16 * M₂ * A ^ (-3 / 2 : ℝ) := by ring
private lemma norm_integral_Icc_neg_pi_div_two_pi_div_two_vanishing_le {g g' g'' : ℝ → ℂ} {M₂ A : ℝ}
    (hg : ∀ θ ∈ Icc (-(π / 2)) (π / 2), HasDerivAt g (g' θ) θ)
    (hg' : ∀ θ ∈ Icc (-(π / 2)) (π / 2), HasDerivAt g' (g'' θ) θ)
    (hg''_cont : ContinuousOn g'' (Icc (-(π / 2)) (π / 2)))
    (h0_pos : g (π / 2) = 0) (h0_neg : g (-(π / 2)) = 0)
    (h1_pos : g' (π / 2) = 0) (h1_neg : g' (-(π / 2)) = 0)
    (hM₂ : ∀ θ ∈ Icc (-(π / 2)) (π / 2), ‖g'' θ‖ ≤ M₂) (hA : 1 ≤ A) :
    ‖∫ θ in (-(π / 2))..(π / 2), g θ * oscKer A θ‖ ≤ 32 * M₂ * A ^ (-3 / 2 : ℝ) := by
  have hpos_bd := norm_integral_Icc_zero_pi_div_two_vanishing_le
    (fun θ hθ ↦ hg θ ⟨(by linarith [Real.pi_pos] : -(π / 2) ≤ 0).trans hθ.1, hθ.2⟩)
    (fun θ hθ ↦ hg' θ ⟨(by linarith [Real.pi_pos] : -(π / 2) ≤ 0).trans hθ.1, hθ.2⟩)
    (hg''_cont.mono (Icc_subset_Icc_left (by linarith [Real.pi_pos]))) h0_pos h1_pos
    (fun θ hθ ↦ hM₂ θ ⟨(by linarith [Real.pi_pos] : -(π / 2) ≤ 0).trans hθ.1, hθ.2⟩) hA
  have hneg_bd := norm_integral_Icc_zero_pi_div_two_vanishing_le
    (fun u hu ↦ hasDerivAt_conj_neg (hg (-u) ⟨by linarith [hu.2], by linarith [hu.1, Real.pi_pos]⟩))
    (fun u hu ↦ hasDerivAt_neg_conj_neg
      (hg' (-u) ⟨by linarith [hu.2], by linarith [hu.1, Real.pi_pos]⟩))
    (continuous_conj.comp_continuousOn (hg''_cont.comp continuous_neg.continuousOn
      fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1, Real.pi_pos]⟩))
    (by simp [h0_neg]) (by simp [h1_neg])
    (fun u hu ↦ by simpa using hM₂ (-u) ⟨by linarith [hu.2], by linarith [hu.1, Real.pi_pos]⟩) hA
  let c : ℂ := (-2 * I * (A : ℂ))⁻¹
  have hconj_c : conj c = -c := by
    dsimp only [c]; rw [map_inv₀, map_mul, map_mul, map_neg, map_ofNat, conj_I, conj_ofReal]; ring
  have hcancel : (-c * g 0 + c ^ 2 * g' 0) +
      conj (-c * conj (g (-0)) + c ^ 2 * (-conj (g' (-0)))) = 0 := by
    rw [neg_zero, map_add, map_mul, map_neg, map_mul, map_pow, hconj_c, conj_conj, map_neg,
      conj_conj]; ring
  rw [integral_neg_pi_div_two_pi_div_two_conj_split
    (fun θ hθ ↦ (hg θ hθ).continuousAt.continuousWithinAt)]
  set I₁ := ∫ θ in (0 : ℝ)..(π / 2), g θ * oscKer A θ
  set I₂ := ∫ u in (0 : ℝ)..(π / 2), conj (g (-u)) * oscKer A u
  rw [show I₁ + conj I₂ = (I₁ - (-c * g 0 + c ^ 2 * g' 0)) +
      conj (I₂ - (-c * conj (g (-0)) + c ^ 2 * (-conj (g' (-0))))) from sub_eq_zero.mp (by
    rw [map_sub]
    exact (by ring : _ = ((-c * g 0 + c ^ 2 * g' 0) +
      conj (-c * conj (g (-0)) + c ^ 2 * (-conj (g' (-0)))))).trans hcancel)]
  exact ((norm_add_le _ _).trans (by rw [RCLike.norm_conj])).trans
    ((add_le_add hpos_bd hneg_bd).trans_eq (by ring))

/-- Refined `C²` stationary-phase estimate over `[-π, π]` for a `2π`-periodic amplitude `Δ : ℝ → ℂ`
whose value and first derivative vanish at both stationary points `±π / 2`: for every `1 ≤ A`,
`‖∫ θ in -π..π, Δ θ * exp (-2 * I * A * sin θ)‖ ≤ 64 * M₂ * A ^ (-3 / 2 : ℝ)`. -/
theorem norm_integral_vanishing_stationary_phase_le {Δ : ℝ → ℂ} {M₂ A : ℝ}
    (hΔ : ContDiff ℝ 2 Δ) (hper : Function.Periodic Δ (2 * π))
    (h0_pos : Δ (π / 2) = 0) (h0_neg : Δ (-(π / 2)) = 0)
    (h1_pos : deriv Δ (π / 2) = 0) (h1_neg : deriv Δ (-(π / 2)) = 0)
    (hM₂ : ∀ θ, ‖deriv (deriv Δ) θ‖ ≤ M₂) (hA : 1 ≤ A) :
    ‖∫ θ in (-π)..π, Δ θ * exp (-2 * I * (A : ℂ) * Real.sin θ)‖ ≤ 64 * M₂ * A ^ (-3 / 2 : ℝ) := by
  change ‖∫ θ in (-π)..π, Δ θ * oscKer A θ‖ ≤ 64 * M₂ * A ^ (-3 / 2 : ℝ)
  have hΔ_diff : Differentiable ℝ Δ := hΔ.differentiable (by decide)
  have hΔ1 : ContDiff ℝ 1 (deriv Δ) := (contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hΔ |>.2.2
  have hΔ'_diff : Differentiable ℝ (deriv Δ) := hΔ1.differentiable one_ne_zero
  have hΔ''_cont : Continuous (deriv (deriv Δ)) := hΔ1.continuous_deriv le_rfl
  have hbd1 := norm_integral_Icc_neg_pi_div_two_pi_div_two_vanishing_le
    (fun θ _ ↦ (hΔ_diff θ).hasDerivAt) (fun θ _ ↦ (hΔ'_diff θ).hasDerivAt)
    hΔ''_cont.continuousOn h0_pos h0_neg h1_pos h1_neg (fun θ _ ↦ hM₂ θ) hA
  have hper_deriv : Function.Periodic (deriv Δ) (2 * π) := fun θ ↦ by
    have hd : deriv (fun t ↦ Δ (t + 2 * π)) θ = deriv Δ (θ + 2 * π) := by
      simpa [Function.comp_def] using ((hΔ_diff (θ + 2 * π)).hasDerivAt.scomp θ
        ((hasDerivAt_id' θ).add_const (2 * π))).deriv
    rw [← hd, show (fun t ↦ Δ (t + 2 * π)) = Δ from _root_.funext fun t ↦ hper t]
  let Δr : ℝ → ℂ := fun u ↦ Δ (π - u); let Δr' : ℝ → ℂ := fun u ↦ -deriv Δ (π - u)
  let Δr'' : ℝ → ℂ := fun u ↦ deriv (deriv Δ) (π - u)
  have hΔr : ∀ u ∈ Icc (-(π / 2)) (π / 2), HasDerivAt Δr (Δr' u) u := fun u _ ↦
    (((hΔ_diff (π - u)).hasDerivAt.scomp u ((hasDerivAt_id' u).const_sub π)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [Δr'])
  have hΔr' : ∀ u ∈ Icc (-(π / 2)) (π / 2), HasDerivAt Δr' (Δr'' u) u := fun u _ ↦
    ((((hΔ'_diff (π - u)).hasDerivAt.scomp u
      ((hasDerivAt_id' u).const_sub π)).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [Δr''])
  have hbd2 := norm_integral_Icc_neg_pi_div_two_pi_div_two_vanishing_le hΔr hΔr'
    (hΔ''_cont.comp (continuous_const.sub continuous_id)).continuousOn
    (by dsimp only [Δr]; rw [show π - π / 2 = π / 2 by ring, h0_pos])
    (by dsimp only [Δr]; rw [show π - -(π / 2) = -(π / 2) + 2 * π by ring, hper, h0_neg])
    (by dsimp only [Δr']; rw [show π - π / 2 = π / 2 by ring, h1_pos, neg_zero])
    (by dsimp only [Δr']
        rw [show π - -(π / 2) = -(π / 2) + 2 * π by ring, hper_deriv, h1_neg, neg_zero])
    (fun u _ ↦ hM₂ (π - u)) hA
  exact (norm_integral_periodic_split_le hΔ.continuous hper).trans (by
    linarith [add_le_add hbd1 hbd2])

end StationaryPhase

/-! ### Section 3: Fejér's Asymptotic Formula for Classical Laguerre Polynomials -/

section FejerAsymptotic

private lemma norm_cexp_sub_cexp_le {M : ℝ} {u v : ℂ} (hu : u.re ≤ M) (hv : v.re ≤ M) :
    ‖exp u - exp v‖ ≤ Real.exp M * ‖u - v‖ := by
  let φ : ℝ → ℂ := fun t ↦ exp (v + (t : ℂ) * (u - v))
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ ((u - v) * φ t) t := fun t _ ↦ by
    have harg : HasDerivAt (fun s : ℝ ↦ v + (s : ℂ) * (u - v)) (u - v) t :=
      (((hasDerivAt_id' t).ofReal_comp.mul_const (u - v)).const_add v).congr_deriv (by simp)
    simpa [φ, mul_comm] using harg.cexp
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖(u - v) * φ t‖ ≤ Real.exp M * ‖u - v‖ := fun t ht ↦ by
    rw [norm_mul, norm_exp, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re]; nlinarith [ht.1, ht.2.le]
  simpa [φ] using norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbound 1 (right_mem_Icc.mpr zero_le_one)
private lemma integral_oscKer_eq_four_mul (A : ℝ) : ∫ θ in (-π)..π, oscKer A θ =
      ((4 * ∫ t in (0 : ℝ)..(π / 2), Real.cos (2 * A * Real.cos t) : ℝ) : ℂ) := by
  have hpt : ∀ θ : ℝ, oscKer A θ = ((Real.cos (2 * A * Real.sin θ) : ℝ) : ℂ) -
      I * ((Real.sin (2 * A * Real.sin θ) : ℝ) : ℂ) := fun θ ↦ by
    unfold oscKer; rw [show -2 * I * (A : ℂ) * Real.sin θ =
        ((-2 * A * Real.sin θ : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos,
      ← ofReal_sin, show -2 * A * Real.sin θ = -(2 * A * Real.sin θ) by ring, Real.cos_neg,
      Real.sin_neg]; push_cast; ring
  simp_rw [hpt]; rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_ofReal, integral_ofReal]
  have hodd : ∫ θ in (-π)..π, Real.sin (2 * A * Real.sin θ) = 0 := by
    have hc := integral_comp_neg (a := (0 : ℝ)) (b := π) (fun θ : ℝ ↦ Real.sin (2 * A * Real.sin θ))
    rw [neg_zero] at hc
    rw [← integral_add_adjacent_intervals (Continuous.intervalIntegrable (by fun_prop) (-π) 0)
      (Continuous.intervalIntegrable (by fun_prop) 0 π), ← hc]
    simp_rw [Real.sin_neg, mul_neg, Real.sin_neg, intervalIntegral.integral_neg]; ring
  have heven : ∫ θ in (-π)..π, Real.cos (2 * A * Real.sin θ) =
      4 * ∫ t in (0 : ℝ)..(π / 2), Real.cos (2 * A * Real.cos t) := by
    have hneg : ∫ θ in (-π)..0, Real.cos (2 * A * Real.sin θ) =
        ∫ u in (0 : ℝ)..π, Real.cos (2 * A * Real.sin u) := by
      have hc := integral_comp_neg (a := (0 : ℝ)) (b := π)
        (fun θ : ℝ ↦ Real.cos (2 * A * Real.sin θ))
      rw [neg_zero] at hc; rw [← hc]
      exact integral_congr fun u _ ↦ by rw [Real.sin_neg, mul_neg, Real.cos_neg]
    have href : ∫ θ in (π / 2)..π, Real.cos (2 * A * Real.sin θ) =
        ∫ u in (0 : ℝ)..(π / 2), Real.cos (2 * A * Real.sin u) := by
      have hcomp := integral_comp_sub_left (fun θ : ℝ ↦ Real.cos (2 * A * Real.sin θ)) π
        (a := (0 : ℝ)) (b := π / 2)
      rw [sub_zero, show π - π / 2 = π / 2 by ring] at hcomp; rw [← hcomp]
      exact integral_congr fun u _ ↦ by rw [Real.sin_pi_sub]
    have hshift : ∫ u in (0 : ℝ)..(π / 2), Real.cos (2 * A * Real.sin u) =
        ∫ t in (0 : ℝ)..(π / 2), Real.cos (2 * A * Real.cos t) := by
      have hcomp := integral_comp_sub_left (fun u : ℝ ↦ Real.cos (2 * A * Real.sin u)) (π / 2)
        (a := (0 : ℝ)) (b := π / 2)
      rw [sub_zero, sub_self] at hcomp; rw [← hcomp]
      exact integral_congr fun t _ ↦ by rw [Real.sin_pi_div_two_sub]
    rw [← integral_add_adjacent_intervals (Continuous.intervalIntegrable (by fun_prop) (-π) 0)
      (Continuous.intervalIntegrable (by fun_prop) 0 π), hneg, ← integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2))
      (Continuous.intervalIntegrable (by fun_prop) (π / 2) π), href, hshift]; ring
  rw [hodd, ofReal_zero, mul_zero, sub_zero, heven, ofReal_mul, ofReal_ofNat]
private noncomputable def laguerreRemKernel (t : ℝ) : ℝ :=
  Real.sin (t / 4) / (2 * Real.cos (t / 4) * Real.cos (t / 2))
private lemma exists_bound_integral_one_sub_cos_half_mul_cos : ∃ C > 0, ∀ A : ℝ, 1 ≤ A →
      |∫ t in (0 : ℝ)..(π / 2), (1 - Real.cos (t / 2)) * Real.cos (2 * A * Real.cos t)| ≤
        C * A ^ (-3 / 2 : ℝ) := by
  have hcos_pos : ∀ t ∈ Ioo (-1 : ℝ) 2, 2 * Real.cos (t / 4) * Real.cos (t / 2) ≠ 0 := fun t ht ↦ by
    have hpi3 := Real.pi_gt_three
    have hc1 := Real.cos_pos_of_mem_Ioo (x := t / 4) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hc2 := Real.cos_pos_of_mem_Ioo (x := t / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    positivity
  have hcd2 : ContDiffOn ℝ 2 laguerreRemKernel (Ioo (-1 : ℝ) 2) :=
    ContDiffOn.div (by fun_prop) (by fun_prop) hcos_pos
  have hsub : Icc (0 : ℝ) (π / 2) ⊆ Ioo (-1 : ℝ) 2 :=
    fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans_lt (by linarith [Real.pi_lt_four])⟩
  have hk_diff : ∀ t ∈ Icc (0 : ℝ) (π / 2),
      HasDerivAt laguerreRemKernel (deriv laguerreRemKernel t) t := fun t ht ↦
    ((hcd2.differentiableOn (by decide)).differentiableAt
      (isOpen_Ioo.mem_nhds (hsub ht))).hasDerivAt
  have hcd1 : ContDiffOn ℝ 1 (deriv laguerreRemKernel) (Ioo (-1 : ℝ) 2) :=
    hcd2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hk'_diff : ∀ t ∈ Icc (0 : ℝ) (π / 2),
      HasDerivAt (deriv laguerreRemKernel) (deriv (deriv laguerreRemKernel) t) t := fun t ht ↦
    ((hcd1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds (hsub ht))).hasDerivAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcd1.continuousOn.mono hsub)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hcd1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub)
  refine ⟨2 * (M₀ + M₁) + 1, by
    have := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, by positivity⟩)
    have := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, by positivity⟩); positivity, fun A hA ↦ ?_⟩
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  let v : ℝ → ℝ := fun t ↦ -Real.sin (2 * A * Real.cos t) / (2 * A)
  let v' : ℝ → ℝ := fun t ↦ Real.sin t * Real.cos (2 * A * Real.cos t)
  have hint_congr :
      ∫ t in (0 : ℝ)..(π / 2), (1 - Real.cos (t / 2)) * Real.cos (2 * A * Real.cos t) =
        ∫ t in (0 : ℝ)..(π / 2), laguerreRemKernel t * v' t := integral_congr fun t ht ↦ by
    rw [uIcc_of_le (by positivity)] at ht; have hne := hcos_pos t (hsub ht)
    have hc4 : Real.cos (t / 4) ≠ 0 := fun h ↦ hne (by simp [h])
    have hc2 : Real.cos (t / 2) ≠ 0 := fun h ↦ hne (by simp [h])
    have hs1 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      simpa [two_mul, mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.sin_two_mul (t / 2)
    have hs2 : Real.sin (t / 2) = 2 * Real.sin (t / 4) * Real.cos (t / 4) := by
      simpa [show 2 * (t / 4) = t / 2 by ring] using Real.sin_two_mul (t / 4)
    dsimp only [laguerreRemKernel, v']; rw [show 1 - Real.cos (t / 2) = 2 * Real.sin (t / 4) ^ 2 by
      rw [Real.sin_sq_eq_half_sub]; ring_nf, hs1, hs2]; field_simp [hc4, hc2]
  have hibp := integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := π / 2)
    (v := v) (v' := v') (fun t ht ↦ hk_diff t (by rwa [uIcc_of_le (by positivity)] at ht))
    (fun t _ ↦ ((((Real.hasDerivAt_cos t).const_mul (2 * A)).sin.neg).div_const (2 * A)).congr_deriv
      (by dsimp only [v']; field_simp [hA0.ne']))
    ((hcd1.continuousOn.mono hsub).mono (by rw [uIcc_of_le (by positivity)])).intervalIntegrable
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [show laguerreRemKernel (π / 2) * v (π / 2) = 0 by simp [v, Real.cos_pi_div_two],
    show laguerreRemKernel 0 * v 0 = 0 by simp [laguerreRemKernel, v], sub_zero, zero_sub] at hibp
  rw [hint_congr, hibp, abs_neg]
  have hcomp_deriv : ∫ t in (0 : ℝ)..(π / 2), deriv laguerreRemKernel t * v t = -(2 * A)⁻¹ *
      ∫ θ in (0 : ℝ)..(π / 2),
        deriv laguerreRemKernel (π / 2 - θ) * Real.sin (2 * A * Real.sin θ) := by
    rw [show (fun t ↦ deriv laguerreRemKernel t * v t) = fun t ↦
        -(2 * A)⁻¹ * (deriv laguerreRemKernel t * Real.sin (2 * A * Real.cos t)) by
      ext t; dsimp only [v]; ring, intervalIntegral.integral_const_mul]
    congr 1; have hsub_int := integral_comp_sub_left
      (fun t : ℝ ↦ deriv laguerreRemKernel t * Real.sin (2 * A * Real.cos t)) (π / 2)
      (a := (0 : ℝ)) (b := π / 2)
    rw [sub_zero, sub_self] at hsub_int; rw [← hsub_int]
    exact integral_congr fun θ _ ↦ by rw [Real.cos_pi_div_two_sub]
  rw [hcomp_deriv, abs_mul, abs_neg, abs_of_pos (by positivity)]
  let f : ℝ → ℂ := fun θ ↦ ((deriv laguerreRemKernel (π / 2 - θ) : ℝ) : ℂ)
  let f' : ℝ → ℂ := fun θ ↦ ((-deriv (deriv laguerreRemKernel) (π / 2 - θ) : ℝ) : ℂ)
  have hf_deriv : ∀ θ ∈ Icc (0 : ℝ) (π / 2), HasDerivAt f (f' θ) θ := fun θ hθ ↦ by
    have hc : HasDerivAt (fun t : ℝ ↦ deriv laguerreRemKernel (π / 2 - t))
        (-deriv (deriv laguerreRemKernel) (π / 2 - θ)) θ := by
      simpa [Function.comp_def] using (hk'_diff _ ⟨sub_nonneg.mpr hθ.2, sub_le_self _ hθ.1⟩).comp
        θ ((hasDerivAt_id' θ).const_sub (π / 2))
    exact hc.ofReal_comp
  have hf'_cont : ContinuousOn f' (Icc (0 : ℝ) (π / 2)) := by
    have hcomp : ContinuousOn (fun θ : ℝ ↦ deriv (deriv laguerreRemKernel) (π / 2 - θ))
        (Icc 0 (π / 2)) := ((hcd1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub).comp
      (continuous_const.sub continuous_id).continuousOn
      fun θ (hθ : θ ∈ Icc (0 : ℝ) (π / 2)) ↦ ⟨sub_nonneg.mpr hθ.2, sub_le_self _ hθ.1⟩
    exact continuous_ofReal.comp_continuousOn hcomp.neg
  have hsp := norm_integral_Icc_zero_pi_div_two_mul_cexp_sin_le hf_deriv hf'_cont
    (fun θ (hθ : θ ∈ Icc (0 : ℝ) (π / 2)) ↦ by
      simpa [f, Complex.norm_real] using hM₀ (π / 2 - θ) ⟨sub_nonneg.mpr hθ.2, sub_le_self _ hθ.1⟩)
    (fun θ (hθ : θ ∈ Icc (0 : ℝ) (π / 2)) ↦ by
      simpa [f', Complex.norm_real] using hM₁ (π / 2 - θ) ⟨sub_nonneg.mpr hθ.2, sub_le_self _ hθ.1⟩)
    hA
  have him_eq : ∫ θ in (0 : ℝ)..(π / 2),
      deriv laguerreRemKernel (π / 2 - θ) * Real.sin (2 * A * Real.sin θ) =
      -(∫ θ in (0 : ℝ)..(π / 2), f θ * exp (-2 * I * (A : ℂ) * Real.sin θ)).im := by
    have hint_f : IntervalIntegrable (fun θ ↦ f θ * exp (-2 * I * (A : ℂ) * Real.sin θ))
        volume 0 (π / 2) := ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le (by positivity)]
      exact ContinuousOn.mul (fun θ hθ ↦ (hf_deriv θ hθ).continuousAt.continuousWithinAt)
        (by fun_prop))
    rw [show (∫ θ in (0 : ℝ)..(π / 2), f θ * exp (-2 * I * (A : ℂ) * Real.sin θ)).im =
        RCLike.im (∫ θ in (0 : ℝ)..(π / 2), f θ * exp (-2 * I * (A : ℂ) * Real.sin θ)) from rfl,
      ← intervalIntegral_im hint_f, ← intervalIntegral.integral_neg]
    refine integral_congr fun θ _ ↦ ?_
    rw [show -RCLike.im (f θ * exp (-2 * I * (A : ℂ) * Real.sin θ)) =
        -(f θ * exp (-2 * I * (A : ℂ) * Real.sin θ)).im from rfl]
    dsimp only [f]; rw [show -2 * I * (A : ℂ) * Real.sin θ =
        ((-2 * A * Real.sin θ : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos,
      ← ofReal_sin, show -2 * A * Real.sin θ = -(2 * A * Real.sin θ) by ring, Real.sin_neg,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, I_re, I_im]; ring
  have habs_le : |∫ θ in (0 : ℝ)..(π / 2),
      deriv laguerreRemKernel (π / 2 - θ) * Real.sin (2 * A * Real.sin θ)| ≤
      4 * (M₀ + M₁) * A ^ (-1 / 2 : ℝ) := by
    rw [him_eq, abs_neg]; exact (Complex.abs_im_le_norm _).trans hsp
  calc (2 * A)⁻¹ * |∫ θ in (0 : ℝ)..(π / 2),
          deriv laguerreRemKernel (π / 2 - θ) * Real.sin (2 * A * Real.sin θ)|
      ≤ (2 * A)⁻¹ * (4 * (M₀ + M₁) * A ^ (-1 / 2 : ℝ)) := by gcongr
    _ = 2 * (M₀ + M₁) * A ^ (-3 / 2 : ℝ) := by
        rw [show (2 * A)⁻¹ * (4 * (M₀ + M₁) * A ^ (-1 / 2 : ℝ)) =
          2 * (M₀ + M₁) * (A⁻¹ * A ^ (-1 / 2 : ℝ)) by ring, ← Real.rpow_neg_one A,
          ← Real.rpow_add hA0]; congr 2; norm_num
    _ ≤ (2 * (M₀ + M₁) + 1) * A ^ (-3 / 2 : ℝ) := by gcongr; linarith
private lemma abs_integral_cos_half_mul_cos_sub_main_le {A : ℝ} (hA : 1 ≤ A) :
    |(∫ t in (0 : ℝ)..(π / 2), Real.cos (t / 2) * Real.cos (2 * A * Real.cos t)) -
        (√π / 2) * (√A)⁻¹ * Real.cos (2 * A - π / 4)| ≤ (1 / 4) * A ^ (-3 / 2 : ℝ) := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA; have hsA : 0 < √A := Real.sqrt_pos.mpr hA0
  have hsub1 : ∫ t in (0 : ℝ)..(π / 2), Real.cos (t / 2) * Real.cos (2 * A * Real.cos t) =
      ∫ u in (0 : ℝ)..√2, Real.cos (2 * A - A * u ^ 2) := by
    have hcomp := integral_comp_mul_deriv (a := (0 : ℝ)) (b := π / 2)
      (f := fun t : ℝ ↦ 2 * Real.sin (t / 2)) (g := fun u : ℝ ↦ Real.cos (2 * A - A * u ^ 2))
      (fun t _ ↦ (((hasDerivAt_id' t).div_const 2).sin.const_mul 2).congr_deriv (by ring))
      (by fun_prop : ContinuousOn (fun t : ℝ ↦ Real.cos (t / 2)) (uIcc 0 (π / 2))) (by fun_prop)
    dsimp only [Function.comp_def] at hcomp
    rw [show 2 * Real.sin (0 / 2) = 0 by simp, show 2 * Real.sin (π / 2 / 2) = √2 by
      rw [show π / 2 / 2 = π / 4 by ring, Real.sin_pi_div_four]; ring] at hcomp
    rw [← hcomp]; refine integral_congr fun t _ ↦ ?_
    rw [show Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 by
      rw [Real.sin_sq_eq_half_sub, show 2 * (t / 2) = t by ring]; ring]; ring_nf
  have hsub2 : ∫ u in (0 : ℝ)..√2, Real.cos (2 * A - A * u ^ 2) =
      (√A)⁻¹ * ∫ y in (0 : ℝ)..√(2 * A), Real.cos (2 * A - y ^ 2) := by
    have hcomp := integral_comp_mul_left (a := (0 : ℝ)) (b := √2)
      (fun y : ℝ ↦ Real.cos (2 * A - y ^ 2)) hsA.ne'
    simp only [smul_eq_mul, mul_zero] at hcomp
    rw [← Real.sqrt_mul hA0.le, mul_comm A 2] at hcomp; rw [← hcomp]
    exact integral_congr fun u _ ↦ by rw [mul_pow, Real.sq_sqrt hA0.le]
  set a := √(2 * A); have ha0 : 0 < a := Real.sqrt_pos.mpr (by positivity)
  let e : ℝ → ℂ := fun y ↦ exp (I * (y : ℂ) ^ 2)
  have hcre : ∫ y in (0 : ℝ)..a, Real.cos (2 * A - y ^ 2) =
      (exp (-2 * I * (A : ℂ)) * ∫ y in (0 : ℝ)..a, e y).re := by
    have hint_c : IntervalIntegrable e volume 0 a := Continuous.intervalIntegrable (by fun_prop) _ _
    rw [show (exp (-2 * I * (A : ℂ)) * ∫ y in (0 : ℝ)..a, e y).re =
        RCLike.re (∫ y in (0 : ℝ)..a, exp (-2 * I * (A : ℂ)) * e y) by
      rw [← intervalIntegral.integral_const_mul]; rfl, ← intervalIntegral_re (hint_c.const_mul _)]
    refine integral_congr fun y _ ↦ ?_
    rw [show RCLike.re (exp (-2 * I * (A : ℂ)) * e y) = (exp (-2 * I * (A : ℂ)) * e y).re from rfl]
    dsimp only [e]; rw [← exp_add, show -2 * I * (A : ℂ) + I * (y : ℂ) ^ 2 =
        ((y ^ 2 - 2 * A : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero, ← Real.cos_neg, neg_sub]
  have hfres_eq : ∫ y in (0 : ℝ)..a, e y =
      ((Real.fresnelCosTail 0 : ℂ) + I * Real.fresnelSinTail 0) -
        ((Real.fresnelCosTail a : ℂ) + I * Real.fresnelSinTail a) := by
    have hsum : Tendsto (fun b : ℝ ↦ (∫ y in (0 : ℝ)..a, e y) + ∫ y in a..b, e y) atTop
        (𝓝 ((∫ y in (0 : ℝ)..a, e y) +
          ((Real.fresnelCosTail a : ℂ) + I * Real.fresnelSinTail a))) :=
      tendsto_const_nhds.add (Real.tendsto_intervalIntegral_exp_I_sq_atTop a)
    exact eq_sub_of_add_eq (tendsto_nhds_unique (hsum.congr fun b ↦ integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) 0 a)
      (Continuous.intervalIntegrable (by fun_prop) a b))
      (Real.tendsto_intervalIntegral_exp_I_sq_atTop 0))
  have hmain_eval : (exp (-2 * I * (A : ℂ)) *
        ((Real.fresnelCosTail 0 : ℂ) + I * Real.fresnelSinTail 0)).re =
      (√π / 2) * Real.cos (2 * A - π / 4) := by
    rw [Real.fresnelCosTail_zero, Real.fresnelSinTail_zero,
      show -2 * I * (A : ℂ) = ((-2 * A : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos,
      ← ofReal_sin, show -2 * A = -(2 * A) by ring, Real.cos_neg, Real.sin_neg,
      show (((Real.cos (2 * A) : ℝ) : ℂ) + ((-(Real.sin (2 * A)) : ℝ) : ℂ) * I) *
        (((√(π / 2) / 2 : ℝ) : ℂ) + I * ((√(π / 2) / 2 : ℝ) : ℂ)) =
        ((√(π / 2) / 2 : ℝ) : ℂ) * (((Real.cos (2 * A) + Real.sin (2 * A) : ℝ) : ℂ) +
          ((Real.cos (2 * A) - Real.sin (2 * A) : ℝ) : ℂ) * I) by
        push_cast; ring_nf; simp [I_sq]; ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, I_re, I_im, mul_zero, add_zero]
    rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.sqrt_div Real.pi_pos.le 2]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    rw [Real.sq_sqrt (by norm_num)]
  have htail_bd : |(exp (-2 * I * (A : ℂ)) *
        ((Real.fresnelCosTail a : ℂ) + I * Real.fresnelSinTail a)).re| ≤ 1 / (2 * a ^ 3) := by
    let z : ℂ := (Real.fresnelCosTail a : ℂ) + I * Real.fresnelSinTail a
    let w : ℂ := -exp (I * (a : ℂ) ^ 2) / (2 * I * (a : ℂ))
    have hw_re : (exp (-2 * I * (A : ℂ)) * w).re = 0 := by
      have ha2 : (a : ℂ) ^ 2 = 2 * (A : ℂ) := by
        dsimp only [a]; exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 2 * A)
      dsimp only [w]; rw [ha2, show I * (2 * (A : ℂ)) = 2 * I * (A : ℂ) by ring,
        mul_div_assoc', mul_neg, neg_div, ← exp_add,
        show -2 * I * (A : ℂ) + 2 * I * (A : ℂ) = 0 by ring, exp_zero,
        show -(1 / (2 * I * (a : ℂ))) = I * ((2 * a)⁻¹ : ℝ) by
          push_cast; field_simp [I_ne_zero, ofReal_ne_zero.mpr ha0.ne']; rw [I_sq]]; simp
    rw [show (exp (-2 * I * (A : ℂ)) * z).re = (exp (-2 * I * (A : ℂ)) * (z - w)).re by
      rw [mul_sub, Complex.sub_re, hw_re, sub_zero]]
    calc |(exp (-2 * I * (A : ℂ)) * (z - w)).re|
        ≤ ‖exp (-2 * I * (A : ℂ)) * (z - w)‖ := Complex.abs_re_le_norm _
      _ = ‖z - w‖ := by rw [norm_mul, show -2 * I * (A : ℂ) =
          ((-2 * A : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, one_mul]
      _ ≤ 1 / (2 * a ^ 3) := Real.norm_fresnelCosTail_add_im_fresnelSinTail_sub_le ha0
  rw [hsub1, hsub2, hcre, hfres_eq, mul_sub, Complex.sub_re, hmain_eval, mul_sub, sub_right_comm,
    show (√A)⁻¹ * (√π / 2 * Real.cos (2 * A - π / 4)) - √π / 2 * (√A)⁻¹ * Real.cos (2 * A - π / 4) =
      0 by ring, zero_sub, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hsA)]
  have ha3 : 2 * A ^ (3 / 2 : ℝ) ≤ a ^ 3 := by
    have hsq2 : 2 ≤ (√2) ^ 3 := by
      rw [pow_succ, Real.sq_sqrt zero_le_two]
      linarith [Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 2)]
    rw [show a ^ 3 = (√2) ^ 3 * A ^ (3 / 2 : ℝ) by
      dsimp only [a]; rw [Real.sqrt_mul zero_le_two, mul_pow, Real.sqrt_eq_rpow A,
        ← Real.rpow_natCast (A ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hA0.le]; congr 2; norm_num]
    exact mul_le_mul_of_nonneg_right hsq2 (Real.rpow_nonneg hA0.le _)
  have hinv_le : 1 / (2 * a ^ 3) ≤ 1 / (4 * A ^ (3 / 2 : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  calc (√A)⁻¹ * |(exp (-2 * I * (A : ℂ)) *
          ((Real.fresnelCosTail a : ℂ) + I * Real.fresnelSinTail a)).re|
      ≤ (√A)⁻¹ * (1 / (4 * A ^ (3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (htail_bd.trans hinv_le) (by positivity)
    _ = (1 / 4) * A ^ (-2 : ℝ) := by
        have hexp : -(1 / 2 : ℝ) + -(3 / 2 : ℝ) = -2 := by norm_num
        rw [Real.sqrt_eq_rpow A, one_div (4 * A ^ (3 / 2 : ℝ)), mul_inv, ← Real.rpow_neg hA0.le,
          ← Real.rpow_neg hA0.le, mul_left_comm, ← Real.rpow_add hA0, hexp, one_div]
    _ ≤ (1 / 4) * A ^ (-3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (by norm_num)
private noncomputable def lagW (x : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  ((√(x / (n : ℝ)) : ℝ) : ℂ) * exp (-I * θ)
private noncomputable def lagPhi (x : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  (1 + lagW x n θ) ^ n * exp (-(n : ℂ) * lagW x n θ)
private noncomputable def lagPsi (x θ : ℝ) : ℂ := exp (-(x / 2 : ℂ) * exp (-2 * I * θ))
private noncomputable def lagE (x : ℝ) (n : ℕ) (θ : ℝ) : ℂ := lagPhi x n θ - lagPsi x θ
private noncomputable def lagDelta (x θ : ℝ) : ℂ :=
  (lagPsi x θ + lagPsi x (π - θ)) / 2 - (Real.exp (x / 2) : ℂ)
private lemma continuous_lagW (x : ℝ) (n : ℕ) : Continuous (lagW x n) := by unfold lagW; fun_prop
private lemma continuous_lagPsi (x : ℝ) : Continuous (lagPsi x) := by unfold lagPsi; fun_prop
private lemma continuous_lagPhi (x : ℝ) (n : ℕ) : Continuous (lagPhi x n) := by
  have hw := continuous_lagW x n; unfold lagPhi
  exact ((continuous_const.add hw).pow n).mul (continuous_const.mul hw).cexp
private lemma continuous_lagE (x : ℝ) (n : ℕ) : Continuous (lagE x n) :=
  (continuous_lagPhi x n).sub (continuous_lagPsi x)
private lemma continuous_lagDelta (x : ℝ) : Continuous (lagDelta x) := (((continuous_lagPsi x).add
    ((continuous_lagPsi x).comp (continuous_const.sub continuous_id))).div_const 2).sub
    continuous_const
private lemma lagPsi_add_pi (x θ : ℝ) : lagPsi x (θ + π) = lagPsi x θ := by
  dsimp only [lagPsi]
  rw [ofReal_add, mul_add, exp_add, show -2 * I * (π : ℂ) = -(2 * π * I) by ring, exp_neg,
    exp_two_pi_mul_I, inv_one, mul_one]
private lemma lagPsi_add_two_pi (x θ : ℝ) : lagPsi x (θ + 2 * π) = lagPsi x θ := by
  rw [show θ + 2 * π = (θ + π) + π by ring, lagPsi_add_pi, lagPsi_add_pi]
private lemma lagPsi_pi_div_two (x : ℝ) : lagPsi x (π / 2) = (Real.exp (x / 2) : ℂ) := by
  dsimp only [lagPsi]
  rw [show -2 * I * ((π / 2 : ℝ) : ℂ) = -(π * I) by push_cast; ring, exp_neg, exp_pi_mul_I, inv_neg,
    inv_one, mul_neg_one, neg_neg, show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; ring,
    ofReal_exp]
private lemma norm_cexp_mul_I (a θ : ℝ) : ‖exp ((a : ℂ) * I * θ)‖ = 1 := by
  rw [show (a : ℂ) * I * θ = ((a * θ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
private lemma norm_lagPsi_le {x : ℝ} (hx : 0 < x) (θ : ℝ) : ‖lagPsi x θ‖ ≤ Real.exp (x / 2) := by
  dsimp only [lagPsi]; rw [norm_exp]; refine Real.exp_le_exp.mpr ((re_le_norm _).trans_eq ?_)
  rw [norm_mul, norm_neg, norm_div, norm_coe_nonneg hx.le, show ‖(2 : ℂ)‖ = 2 by norm_num,
    show (-2 : ℂ) * I * θ = ((-2 : ℝ) : ℂ) * I * θ by norm_num, norm_cexp_mul_I, mul_one]
private lemma hasDerivAt_lagPsi (x θ : ℝ) :
    HasDerivAt (lagPsi x) (I * (x : ℂ) * exp (-2 * I * θ) * lagPsi x θ) θ :=
  ((((hasDerivAt_id' θ).ofReal_comp.const_mul (-2 * I)).cexp.const_mul
    (-(x / 2 : ℂ))).cexp).congr_deriv
    (by dsimp only [lagPsi, id_eq]; simp only [ofReal_one, mul_one]; ring)
private lemma hasDerivAt_deriv_lagPsi (x θ : ℝ) : HasDerivAt (deriv (lagPsi x))
      ((2 * (x : ℂ) * exp (-2 * I * θ) - (x : ℂ) ^ 2 * exp (-4 * I * θ)) * lagPsi x θ) θ := by
  rw [show deriv (lagPsi x) = fun t : ℝ ↦ I * (x : ℂ) * exp (-2 * I * t) * lagPsi x t from
    _root_.funext fun t ↦ (hasDerivAt_lagPsi x t).deriv]
  refine ((((hasDerivAt_id' θ).ofReal_comp.const_mul (-2 * I)).cexp.const_mul
    (I * (x : ℂ))).mul (hasDerivAt_lagPsi x θ)).congr_deriv ?_
  have hexp2 : exp (-2 * I * (θ : ℂ)) ^ 2 =
      exp (-4 * I * (θ : ℂ)) := by rw [sq, ← exp_add]; congr 1; ring
  simp only [ofReal_one, mul_one]; rw [← hexp2]; ring_nf; rw [I_sq]; ring
private lemma norm_laguerre_E_integral_le {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n)
    (hn4x : 4 * x ≤ (n : ℝ)) (hA : 1 ≤ √((n : ℝ) * x)) :
    let CE := 2 * x * (Real.exp x * (x * √x) + √x * Real.exp (x / 2)) + Real.exp x * (x * √x)
    ‖(1 / (2 * π : ℂ)) * ∫ θ in (-π)..π, lagE x n θ * oscKer (√((n : ℝ) * x)) θ‖ ≤
      (16 * CE * x ^ (-1 / 4 : ℝ)) / (2 * π) * (n : ℝ) ^ (-3 / 4 : ℝ) := by
  intro CE; have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set A := √((n : ℝ) * x)
  have hw_norm : ∀ θ : ℝ, ‖lagW x n θ‖ = √(x / (n : ℝ)) := fun θ ↦ by
    dsimp only [lagW]; rw [norm_mul, norm_coe_nonneg (Real.sqrt_nonneg _),
      show -I * (θ : ℂ) = ((-1 : ℝ) : ℂ) * I * θ by push_cast; ring, norm_cexp_mul_I, mul_one]
  have hw_half : ∀ θ : ℝ, ‖lagW x n θ‖ ≤ 1 / 2 := fun θ ↦ by
    rw [hw_norm, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by rw [div_le_iff₀ hn0]; linarith)
  have h1w_ge : ∀ θ : ℝ, 1 / 2 ≤ ‖1 + lagW x n θ‖ := fun θ ↦ by
    have htri := norm_sub_norm_le (1 : ℂ) (-lagW x n θ)
    rw [sub_neg_eq_add, norm_one, norm_neg] at htri; linarith [hw_half θ]
  have h1w_ne : ∀ θ : ℝ, 1 + lagW x n θ ≠ 0 :=
    fun θ h ↦ by have := h1w_ge θ; rw [h, norm_zero] at this; norm_num at this
  have hsqrt_eq : √(x / (n : ℝ)) = √x * (n : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [Real.sqrt_div hx.le, Real.sqrt_eq_rpow (n : ℝ), div_eq_mul_inv, ← Real.rpow_neg hn0.le,
      show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
  have hE_norm : ∀ θ : ℝ, ‖lagE x n θ‖ ≤ Real.exp x * (x * √x) * (n : ℝ) ^ (-1 / 2 : ℝ) :=
    fun θ ↦ by
      have hw1 : ‖lagW x n θ‖ < 1 := (hw_half θ).trans_lt (by norm_num)
      have h1w_inv : (1 - ‖lagW x n θ‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) two_pos]; linarith [hw_half θ]
      let u := (n : ℂ) * (log (1 + lagW x n θ) - lagW x n θ)
      let v := -(x / 2 : ℂ) * exp (-2 * I * θ)
      have hu_re : u.re ≤ x := (re_le_norm u).trans (by
        dsimp only [u]; rw [norm_mul, norm_natCast]
        calc (n : ℝ) * ‖log (1 + lagW x n θ) - lagW x n θ‖
            ≤ (n : ℝ) * (‖lagW x n θ‖ ^ 2 * (1 - ‖lagW x n θ‖)⁻¹ / 2) :=
              mul_le_mul_of_nonneg_left (norm_log_one_add_sub_self_le hw1) hn0.le
          _ ≤ (n : ℝ) * ((x / (n : ℝ)) * 2 / 2) := by
              gcongr; rw [hw_norm, Real.sq_sqrt (div_nonneg hx.le hn0.le)]
          _ = x := by field_simp [hn0.ne'])
      have hv_re : v.re ≤ x := (re_le_norm v).trans (by
        dsimp only [v]; rw [norm_mul, norm_neg, norm_div, norm_coe_nonneg hx.le,
          show ‖(2 : ℂ)‖ = 2 by norm_num,
          show (-2 : ℂ) * I * θ = ((-2 : ℝ) : ℂ) * I * θ by norm_num,
          norm_cexp_mul_I, mul_one]; linarith)
      have huv : ‖u - v‖ ≤ x * √x * (n : ℝ) ^ (-1 / 2 : ℝ) := by
        have hvw : v = (n : ℂ) * (-(lagW x n θ ^ 2 / 2)) := by
          dsimp only [v, lagW]; rw [mul_pow, ← ofReal_pow, Real.sq_sqrt (div_nonneg hx.le hn0.le),
            ← exp_nat_mul]
          have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [show (x : ℂ) = (n : ℂ) * ((x / (n : ℝ) : ℝ) : ℂ) by push_cast; field_simp [hnc],
            show -2 * I * (θ : ℂ) = (2 : ℕ) * (-I * θ) by push_cast; ring]; ring
        rw [show u - v = (n : ℂ) * (log (1 + lagW x n θ) - logTaylor 3 (lagW x n θ)) by
          rw [hvw, show logTaylor 3 (lagW x n θ) = lagW x n θ - lagW x n θ ^ 2 / 2 by
            simp [logTaylor, Finset.sum_range_succ]; ring]; dsimp only [u]; ring,
          norm_mul, norm_natCast]
        have hrem := norm_log_sub_logTaylor_le 2 hw1; norm_num at hrem
        calc (n : ℝ) * ‖log (1 + lagW x n θ) - logTaylor 3 (lagW x n θ)‖
            ≤ (n : ℝ) * (‖lagW x n θ‖ ^ 3 * (1 - ‖lagW x n θ‖)⁻¹ / 3) :=
              mul_le_mul_of_nonneg_left hrem hn0.le
          _ ≤ (n : ℝ) * (‖lagW x n θ‖ ^ 3 * 2 / 3) := by gcongr
          _ ≤ (n : ℝ) * ‖lagW x n θ‖ ^ 3 := by
              gcongr; linarith [pow_nonneg (norm_nonneg (lagW x n θ)) 3]
          _ = x * √x * (n : ℝ) ^ (-1 / 2 : ℝ) := by
              rw [hw_norm, show (3 : ℕ) = 2 + 1 from rfl, pow_succ,
                Real.sq_sqrt (div_nonneg hx.le hn0.le), hsqrt_eq]; field_simp [hn0.ne']
      dsimp only [lagE]; rw [show lagPhi x n θ = exp u by
        dsimp only [lagPhi, u]; conv_lhs => rw [← exp_log (h1w_ne θ)]
        rw [← exp_nat_mul, ← exp_add, mul_sub]; ring_nf]
      exact ((norm_cexp_sub_cexp_le hu_re hv_re).trans
        (mul_le_mul_of_nonneg_left huv (Real.exp_pos x).le)).trans_eq (by ring)
  have hE_d : ∀ θ : ℝ, HasDerivAt (lagE x n) (I * (x : ℂ) * exp (-2 * I * θ) *
      ((lagE x n θ - lagW x n θ * lagPsi x θ) / (1 + lagW x n θ))) θ := fun θ ↦ by
    have hw_d : HasDerivAt (lagW x n) (-I * lagW x n θ) θ :=
      ((((hasDerivAt_id' θ).ofReal_comp.const_mul (-I)).cexp).const_mul
        ((√(x / (n : ℝ)) : ℝ) : ℂ)).congr_deriv (by dsimp only [lagW]; simp; ring)
    have hΦ_d : HasDerivAt (lagPhi x n) (I * (x : ℂ) * exp (-2 * I * θ) *
        (lagPhi x n θ / (1 + lagW x n θ))) θ := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      refine ((by simpa using (hw_d.const_add 1).fun_pow (m + 1) :
          HasDerivAt (fun t ↦ (1 + lagW x (m + 1) t) ^ (m + 1)) (((m + 1 : ℕ) : ℂ) *
            (1 + lagW x (m + 1) θ) ^ m * (-I * lagW x (m + 1) θ)) θ).mul
        (hw_d.const_mul (-((m + 1 : ℕ) : ℂ))).cexp).congr_deriv ?_
      have hm0 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
      have hw_sq : ((m + 1 : ℕ) : ℂ) * lagW x (m + 1) θ ^ 2 = (x : ℂ) * exp (-2 * I * θ) := by
        dsimp only [lagW]; rw [mul_pow, ← ofReal_pow,
          Real.sq_sqrt (div_nonneg hx.le (by positivity)), ← exp_nat_mul,
          show ((2 : ℕ) : ℂ) * (-I * (θ : ℂ)) = -2 * I * θ by push_cast; ring]
        push_cast; rw [mul_assoc, ← mul_assoc ((m : ℂ) + 1), mul_div_cancel₀ _ hm0]
      rw [show lagPhi x (m + 1) θ = (1 + lagW x (m + 1) θ) ^ (m + 1) *
          exp (-((m + 1 : ℕ) : ℂ) * lagW x (m + 1) θ) from rfl, pow_succ]
      field_simp [h1w_ne θ]
      rw [show -((I : ℂ) * 2 * (θ : ℂ)) = -2 * I * (θ : ℂ) by ring, ← hw_sq]; ring
    refine (hΦ_d.sub (hasDerivAt_lagPsi x θ)).congr_deriv ?_
    rw [show lagE x n θ = lagPhi x n θ - lagPsi x θ from rfl]; field_simp [h1w_ne θ]; ring
  have hE_cd : ContDiff ℝ 1 (lagE x n) := contDiff_one_iff_deriv.mpr ⟨fun θ ↦
    (hE_d θ).differentiableAt, by
      rw [_root_.funext fun θ ↦ (hE_d θ).deriv]
      exact Continuous.mul (by fun_prop)
        (((continuous_lagE x n).sub ((continuous_lagW x n).mul (continuous_lagPsi x))).div
          (continuous_const.add (continuous_lagW x n)) h1w_ne)⟩
  have hE_per : Function.Periodic (lagE x n) (2 * π) := fun θ ↦ by
    have hw_per : lagW x n (θ + 2 * π) = lagW x n θ := by
      dsimp only [lagW]; rw [ofReal_add, mul_add, exp_add,
        show -I * ((2 * π : ℝ) : ℂ) = -(2 * π * I) by push_cast; ring,
        exp_neg, exp_two_pi_mul_I, inv_one, mul_one]
    change lagPhi x n (θ + 2 * π) - lagPsi x (θ + 2 * π) = lagPhi x n θ - lagPsi x θ
    rw [show lagPhi x n (θ + 2 * π) = lagPhi x n θ by simp only [lagPhi, hw_per], lagPsi_add_two_pi]
  have hE_deriv : ∀ θ : ℝ, ‖deriv (lagE x n) θ‖ ≤ 2 * x * (Real.exp x * (x * √x) +
      √x * Real.exp (x / 2)) * (n : ℝ) ^ (-1 / 2 : ℝ) := fun θ ↦ by
    have hinv1w : ‖1 + lagW x n θ‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith [h1w_ge θ]) two_pos]; linarith [h1w_ge θ]
    rw [(hE_d θ).deriv, norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_coe_nonneg hx.le,
      show (-2 : ℂ) * I * θ = ((-2 : ℝ) : ℂ) * I * θ by norm_num, norm_cexp_mul_I, mul_one,
      norm_div, div_eq_mul_inv]
    calc x * (‖lagE x n θ - lagW x n θ * lagPsi x θ‖ * ‖1 + lagW x n θ‖⁻¹)
        ≤ x * ((‖lagE x n θ‖ + ‖lagW x n θ‖ * ‖lagPsi x θ‖) * 2) := by
          gcongr; exact (norm_sub_le _ _).trans (by gcongr; rw [norm_mul])
      _ ≤ x * ((Real.exp x * (x * √x) * (n : ℝ) ^ (-1 / 2 : ℝ) +
            √x * (n : ℝ) ^ (-1 / 2 : ℝ) * Real.exp (x / 2)) * 2) := by
          gcongr
          · exact hE_norm θ
          · rw [hw_norm, hsqrt_eq]
          · exact norm_lagPsi_le hx θ
      _ = _ := by ring
  have hsp := norm_integral_periodic_mul_cexp_sin_le hE_cd hE_per hE_norm hE_deriv hA
  have hA_eq : A ^ (-1 / 2 : ℝ) = (n : ℝ) ^ (-1 / 4 : ℝ) * x ^ (-1 / 4 : ℝ) := by
    dsimp only [A]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      Real.mul_rpow hn0.le hx.le]; congr 1 <;> ring_nf
  have hn_rpow : (n : ℝ) ^ (-1 / 2 : ℝ) * (n : ℝ) ^ (-1 / 4 : ℝ) = (n : ℝ) ^ (-3 / 4 : ℝ) := by
    rw [← Real.rpow_add hn0]; congr 1; norm_num
  rw [norm_mul, norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
    norm_coe_nonneg Real.pi_pos.le]
  exact (mul_le_mul_of_nonneg_left (by simpa only [oscKer_def] using hsp) (by positivity)).trans_eq
    (by rw [hA_eq]; dsimp only [CE]; rw [← hn_rpow]; ring)
private lemma norm_laguerre_Delta_integral_le {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n)
    (hA : 1 ≤ √((n : ℝ) * x)) :
    let CΔ := (2 * x + x ^ 2) * Real.exp (x / 2)
    ‖(1 / (2 * π : ℂ)) * ∫ θ in (-π)..π, lagDelta x θ * oscKer (√((n : ℝ) * x)) θ‖ ≤
      (64 * CΔ * x ^ (-3 / 4 : ℝ)) / (2 * π) * (n : ℝ) ^ (-3 / 4 : ℝ) := by
  intro CΔ; have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set A := √((n : ℝ) * x)
  have hΔ_d : ∀ θ : ℝ, HasDerivAt (lagDelta x)
      ((deriv (lagPsi x) θ - deriv (lagPsi x) (π - θ)) / 2) θ := fun θ ↦ by
    have h1 := (hasDerivAt_lagPsi x θ).congr_deriv (hasDerivAt_lagPsi x θ).deriv.symm
    have h2 : HasDerivAt (fun t : ℝ ↦ lagPsi x (π - t)) (-deriv (lagPsi x) (π - θ)) θ :=
      (((hasDerivAt_lagPsi x (π - θ)).scomp θ
        ((hasDerivAt_id' θ).const_sub π)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by rw [← (hasDerivAt_lagPsi x (π - θ)).deriv]; simp)
    exact (((h1.add h2).div_const 2).sub_const _).congr_deriv (by ring)
  have hΔ_d2 : ∀ θ : ℝ, HasDerivAt (deriv (lagDelta x))
      ((deriv (deriv (lagPsi x)) θ + deriv (deriv (lagPsi x)) (π - θ)) / 2) θ := fun θ ↦ by
    rw [_root_.funext fun t ↦ (hΔ_d t).deriv]
    have hψ'_diff : Differentiable ℝ (deriv (lagPsi x)) :=
      fun t ↦ (hasDerivAt_deriv_lagPsi x t).differentiableAt
    have h2 : HasDerivAt (fun t : ℝ ↦ -deriv (lagPsi x) (π - t))
        (deriv (deriv (lagPsi x)) (π - θ)) θ :=
      ((((hψ'_diff (π - θ)).hasDerivAt.scomp θ
        ((hasDerivAt_id' θ).const_sub π)).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    exact (((hψ'_diff θ).hasDerivAt.add h2).div_const 2).congr_deriv (by ring)
  have hΔ_cd : ContDiff ℝ 2 (lagDelta x) := by
    rw [show (2 : ℕ∞ω) = ((1 : ℕ) : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun θ ↦ (hΔ_d θ).differentiableAt, by simp,
      contDiff_one_iff_deriv.mpr ⟨fun θ ↦ (hΔ_d2 θ).differentiableAt, ?_⟩⟩
    have hψ_cont := continuous_lagPsi x
    have hψr_cont : Continuous (fun θ : ℝ ↦ lagPsi x (π - θ)) :=
      hψ_cont.comp (continuous_const.sub continuous_id)
    rw [show deriv (deriv (lagDelta x)) = fun θ : ℝ ↦ ((2 * (x : ℂ) * exp (-2 * I * θ) -
          (x : ℂ) ^ 2 * exp (-4 * I * θ)) * lagPsi x θ +
        (2 * (x : ℂ) * exp (-2 * I * (π - θ : ℝ)) - (x : ℂ) ^ 2 * exp (-4 * I * (π - θ : ℝ))) *
          lagPsi x (π - θ)) / 2 from _root_.funext fun θ ↦ by
      rw [(hΔ_d2 θ).deriv, (hasDerivAt_deriv_lagPsi x θ).deriv,
        (hasDerivAt_deriv_lagPsi x (π - θ)).deriv]]; fun_prop
  have hΔ_per : Function.Periodic (lagDelta x) (2 * π) := fun θ ↦ by
    have hsub : lagPsi x ((π - θ) - 2 * π) = lagPsi x (π - θ) :=
      (lagPsi_add_two_pi x (π - θ - 2 * π)).symm.trans (by ring_nf)
    dsimp only [lagDelta]; rw [lagPsi_add_two_pi,
      show π - (θ + 2 * π) = (π - θ) - 2 * π by ring, hsub]
  have hΔ0_pos : lagDelta x (π / 2) = 0 := by
    dsimp only [lagDelta]; rw [show π - π / 2 = π / 2 by ring, lagPsi_pi_div_two]; ring
  have hΔ0_neg : lagDelta x (-(π / 2)) = 0 := by
    dsimp only [lagDelta]; rw [show -(π / 2) = π / 2 - π by ring,
      (lagPsi_add_pi x _).symm.trans (by rw [sub_add_cancel, lagPsi_pi_div_two]),
      show π - (π / 2 - π) = π / 2 + π by ring, lagPsi_add_pi, lagPsi_pi_div_two]; ring
  have hΔ1_pos : deriv (lagDelta x) (π / 2) = 0 := by
    rw [(hΔ_d (π / 2)).deriv, show π - π / 2 = π / 2 by ring, sub_self, zero_div]
  have hΔ1_neg : deriv (lagDelta x) (-(π / 2)) = 0 := by
    rw [(hΔ_d (-(π / 2))).deriv, show π - -(π / 2) = -(π / 2) + 2 * π by ring,
      (hasDerivAt_lagPsi x _).deriv, (hasDerivAt_lagPsi x _).deriv, lagPsi_add_two_pi,
      show exp (-2 * I * ((-(π / 2) + 2 * π : ℝ) : ℂ)) = exp (-2 * I * ((-(π / 2) : ℝ) : ℂ)) by
        rw [ofReal_add, mul_add, exp_add,
          show -2 * I * ((2 * π : ℝ) : ℂ) = (-2 : ℤ) * (2 * π * I) by push_cast; ring,
          exp_int_mul, exp_two_pi_mul_I, one_zpow, mul_one], sub_self, zero_div]
  have hψd2_bd : ∀ θ : ℝ, ‖deriv (deriv (lagPsi x)) θ‖ ≤ CΔ := fun θ ↦ by
    rw [(hasDerivAt_deriv_lagPsi x θ).deriv, norm_mul]
    exact mul_le_mul ((norm_sub_le _ _).trans (by
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_coe_nonneg hx.le,
        show (-2 : ℂ) * I * θ = ((-2 : ℝ) : ℂ) * I * θ by norm_num, norm_cexp_mul_I, mul_one,
        norm_mul, norm_pow, norm_coe_nonneg hx.le,
        show (-4 : ℂ) * I * θ = ((-4 : ℝ) : ℂ) * I * θ by norm_num, norm_cexp_mul_I, mul_one]))
      (norm_lagPsi_le hx θ) (norm_nonneg _) (by positivity)
  have hΔ_M₂ : ∀ θ : ℝ, ‖deriv (deriv (lagDelta x)) θ‖ ≤ CΔ := fun θ ↦ by
    rw [(hΔ_d2 θ).deriv, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith [(norm_add_le (deriv (deriv (lagPsi x)) θ) (deriv (deriv (lagPsi x)) (π - θ))).trans
      (add_le_add (hψd2_bd θ) (hψd2_bd (π - θ)))]
  have hsp := norm_integral_vanishing_stationary_phase_le hΔ_cd hΔ_per hΔ0_pos hΔ0_neg
    hΔ1_pos hΔ1_neg hΔ_M₂ hA
  have hA32 : A ^ (-3 / 2 : ℝ) = (n : ℝ) ^ (-3 / 4 : ℝ) * x ^ (-3 / 4 : ℝ) := by
    dsimp only [A]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      Real.mul_rpow hn0.le hx.le]; congr 1 <;> ring_nf
  rw [norm_mul, norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
    norm_coe_nonneg Real.pi_pos.le]
  exact (mul_le_mul_of_nonneg_left (by simpa only [oscKer_def] using hsp) (by positivity)).trans_eq
    (by rw [hA32]; ring)
private lemma laguerrePoly_circle_decomp {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    aeval x (laguerre n) = ((1 / (2 * π : ℂ)) *
          ∫ θ in (-π)..π, lagE x n θ * oscKer (√((n : ℝ) * x)) θ).re +
        ((1 / (2 * π : ℂ)) * ∫ θ in (-π)..π, lagDelta x θ * oscKer (√((n : ℝ) * x)) θ).re +
        (2 * Real.exp (x / 2) / π) *
          ∫ t in (0 : ℝ)..(π / 2), Real.cos (2 * √((n : ℝ) * x) * Real.cos t) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set A := √((n : ℝ) * x); have hr : 0 < √((n : ℝ) / x) := Real.sqrt_pos.mpr (div_pos hn0 hx)
  have hcontour := ProbabilityTheory.ofReal_laguerrePoly_eq_circle_integral 0 n x hr
  rw [Nat.add_zero] at hcontour
  have hxr : x * √((n : ℝ) / x) = A := by
    rw [show x * √((n : ℝ) / x) = √(x ^ 2) * √((n : ℝ) / x) by rw [Real.sqrt_sq hx.le],
      ← Real.sqrt_mul (sq_nonneg x)]; dsimp only [A]; congr 1; field_simp [hx.ne']
  have hnw : (n : ℝ) * √(x / (n : ℝ)) = A := by
    rw [show (n : ℝ) * √(x / (n : ℝ)) = √((n : ℝ) ^ 2) * √(x / (n : ℝ)) by rw [Real.sqrt_sq hn0.le],
      ← Real.sqrt_mul (sq_nonneg _)]; dsimp only [A]; congr 1; field_simp [hn0.ne']
  have hint_rew : ((ProbabilityTheory.laguerrePoly 0 n x : ℝ) : ℂ) = (1 / (2 * π : ℂ)) *
      ∫ θ in (-π)..π, lagPhi x n θ * oscKer A θ := by
    rw [hcontour]; congr 1; refine integral_congr fun θ _ ↦ ?_
    have hre_ne : (√((n : ℝ) / x) : ℂ) * exp (I * θ) ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)
    have hw_inv : ((√((n : ℝ) / x) : ℂ) * exp (I * θ))⁻¹ = lagW x n θ := by
      dsimp only [lagW]; rw [mul_inv, ← ofReal_inv, ← Real.sqrt_inv, inv_div, ← exp_neg, mul_comm]
      ring_nf
    have hpow : (1 + (√((n : ℝ) / x) : ℂ) * exp (I * θ)) ^ n *
        ((√((n : ℝ) / x) : ℂ) * exp (I * θ)) ^ (-(n : ℤ)) = (1 + lagW x n θ) ^ n := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow, add_mul, one_mul, mul_inv_cancel₀ hre_ne,
        hw_inv, add_comm]
    have hexp : exp (-(x : ℂ) * √((n : ℝ) / x) * exp (I * θ)) =
        exp (-(n : ℂ) * lagW x n θ) * oscKer A θ := by
      unfold oscKer; rw [← exp_add]; congr 1
      have hsin_id : exp (-I * θ) - exp (I * θ) = -2 * I * Real.sin θ := by
        rw [show -I * θ = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
          show I * θ = ((θ : ℝ) : ℂ) * I by ring, exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin,
          ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, ofReal_neg]; ring
      have hxr_c : -(x : ℂ) * √((n : ℝ) / x) = -(A : ℂ) := by
        rw [show -(x : ℂ) * √((n : ℝ) / x) = -((x : ℂ) * √((n : ℝ) / x)) by ring,
          show (x : ℂ) * √((n : ℝ) / x) = (A : ℂ) by exact_mod_cast hxr]
      have hnw_c : (n : ℂ) * lagW x n θ = (A : ℂ) * exp (-I * θ) := by
        dsimp only [lagW]; rw [← mul_assoc, ← ofReal_natCast, ← ofReal_mul, hnw]
      calc -(x : ℂ) * √((n : ℝ) / x) * exp (I * θ)
          = -(A : ℂ) * exp (-I * θ) + (A : ℂ) * (exp (-I * θ) - exp (I * θ)) := by rw [hxr_c]; ring
        _ = -(n : ℂ) * lagW x n θ + -2 * I * (A : ℂ) * Real.sin θ := by
              rw [hsin_id, neg_mul, ← hnw_c]; ring
    rw [hpow, hexp]; dsimp only [lagPhi]; ring
  let ψsym : ℝ → ℂ := fun θ ↦ (lagPsi x θ + lagPsi x (π - θ)) / 2
  have hcont_ψ := continuous_lagPsi x
  have hcont_ψr : Continuous (fun θ : ℝ ↦ lagPsi x (π - θ)) :=
    hcont_ψ.comp (continuous_const.sub continuous_id)
  have hcont_Φ := continuous_lagPhi x n; have hcont_E := continuous_lagE x n
  have hcont_Δ := continuous_lagDelta x; have hcont_o := continuous_oscKer A
  have hsym_int : ∫ θ in (-π)..π, lagPsi x θ * oscKer A θ =
      ∫ θ in (-π)..π, ψsym θ * oscKer A θ := by
    have hperψ : Function.Periodic (fun θ ↦ lagPsi x θ * oscKer A θ) (2 * π) :=
      fun θ ↦ by dsimp only; rw [lagPsi_add_two_pi, oscKer_add_two_pi]
    have href : ∫ θ in (-π)..π, lagPsi x (π - θ) * oscKer A θ =
        ∫ θ in (-π)..π, lagPsi x θ * oscKer A θ := by
      rw [show (fun θ ↦ lagPsi x (π - θ) * oscKer A θ) =
          fun θ ↦ lagPsi x (π - θ) * oscKer A (π - θ) by ext θ; rw [oscKer_pi_sub],
        integral_comp_sub_left (fun θ ↦ lagPsi x θ * oscKer A θ) π (a := -π) (b := π),
        sub_self, show π - -π = 0 + 2 * π by ring]
      simpa [show -π + 2 * π = π by ring] using hperψ.intervalIntegral_add_eq 0 (-π)
    rw [show (fun θ ↦ ψsym θ * oscKer A θ) = fun θ ↦ (1 / 2 : ℂ) *
          (lagPsi x θ * oscKer A θ + lagPsi x (π - θ) * oscKer A θ) by
        ext θ; dsimp only [ψsym]; ring, intervalIntegral.integral_const_mul,
      integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), href]; ring
  have hsplit1 : ∫ θ in (-π)..π, lagPhi x n θ * oscKer A θ =
      (∫ θ in (-π)..π, lagE x n θ * oscKer A θ) + (∫ θ in (-π)..π, lagPsi x θ * oscKer A θ) := by
    rw [← integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact integral_congr fun θ _ ↦ by dsimp only [lagE]; ring
  have hsplit2 : ∫ θ in (-π)..π, ψsym θ * oscKer A θ = (∫ θ in (-π)..π, lagDelta x θ * oscKer A θ) +
      (Real.exp (x / 2) : ℂ) * ∫ θ in (-π)..π, oscKer A θ := by
    rw [← intervalIntegral.integral_const_mul, ← integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact integral_congr fun θ _ ↦ by dsimp only [lagDelta, ψsym]; ring
  have hfull_c : ((ProbabilityTheory.laguerrePoly 0 n x : ℝ) : ℂ) =
      ((1 / (2 * π : ℂ)) * ∫ θ in (-π)..π, lagE x n θ * oscKer A θ) +
      ((1 / (2 * π : ℂ)) * ∫ θ in (-π)..π, lagDelta x θ * oscKer A θ) +
      (((2 * Real.exp (x / 2) / π) *
        ∫ t in (0 : ℝ)..(π / 2), Real.cos (2 * A * Real.cos t) : ℝ) : ℂ) := by
    rw [hint_rew, hsplit1, mul_add, hsym_int, hsplit2, mul_add, integral_oscKer_eq_four_mul A,
      ← add_assoc, show (1 / (2 * π : ℂ)) * ((Real.exp (x / 2) : ℂ) *
        ((4 * ∫ t in (0 : ℝ)..(π / 2), Real.cos (2 * A * Real.cos t) : ℝ) : ℂ)) =
        (((2 * Real.exp (x / 2) / π) *
          ∫ t in (0 : ℝ)..(π / 2), Real.cos (2 * A * Real.cos t) : ℝ) : ℂ) by
        push_cast; ring]
  rw [aeval_laguerre_eq_laguerrePoly, ← Complex.ofReal_re (ProbabilityTheory.laguerrePoly 0 n x),
    hfull_c]
  simp only [Complex.add_re, Complex.ofReal_re]

/-- **Fejér's asymptotic formula for the classical Laguerre polynomials**: for every fixed `x > 0`,
`Polynomial.aeval x (PaperLib.Polynomial.laguerre n)` equals
`π ^ (-1 / 2) * exp (x / 2) * (n * x) ^ (-1 / 4) * cos (2 * √(n * x) - π / 4)` up to an
`O(n ^ (-3 / 4))` remainder. -/
theorem fejer_asymptotic_laguerre : ∀ x : ℝ, 0 < x → ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N,
      |aeval x (laguerre n) - π ^ (-1 / 2 : ℝ) * Real.exp (x / 2) * ((n : ℝ) * x) ^ (-1 / 4 : ℝ) *
            Real.cos (2 * √((n : ℝ) * x) - π / 4)| ≤ C * (n : ℝ) ^ (-3 / 4 : ℝ) := by
  intro x hx; obtain ⟨Ck, _, hCk⟩ := exists_bound_integral_one_sub_cos_half_mul_cos
  set CE : ℝ := 2 * x * (Real.exp x * (x * √x) + √x * Real.exp (x / 2)) + Real.exp x * (x * √x)
  set CΔ : ℝ := (2 * x + x ^ 2) * Real.exp (x / 2)
  set Ctot : ℝ := (16 * CE * x ^ (-1 / 4 : ℝ)) / (2 * π) + (64 * CΔ * x ^ (-3 / 4 : ℝ)) / (2 * π) +
    (2 * Real.exp (x / 2) / π) * (Ck + 1 / 4) * x ^ (-3 / 4 : ℝ) + 1
  refine ⟨Ctot, by positivity, max 1 (max ⌈4 * x⌉₊ ⌈1 / x⌉₊), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn4x : 4 * x ≤ (n : ℝ) :=
    Nat.le_of_ceil_le (le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hn)
  have hn1x : 1 / x ≤ (n : ℝ) :=
    Nat.le_of_ceil_le (le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hn)
  set A : ℝ := √((n : ℝ) * x); have hA : 1 ≤ A := Real.one_le_sqrt.mpr (by rwa [← div_le_iff₀ hx])
  let M₀ := (√π / 2) * (√A)⁻¹ * Real.cos (2 * A - π / 4)
  have hmain_id : (2 * Real.exp (x / 2) / π) * M₀ =
      π ^ (-1 / 2 : ℝ) * Real.exp (x / 2) * ((n : ℝ) * x) ^ (-1 / 4 : ℝ) *
        Real.cos (2 * √((n : ℝ) * x) - π / 4) := by
    have hpi_eq : √π / π = π ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one π, ← Real.rpow_add Real.pi_pos]
      congr 1; norm_num
    have hA_eq : (√A)⁻¹ = ((n : ℝ) * x) ^ (-1 / 4 : ℝ) := by
      dsimp only [A]; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        ← Real.rpow_neg (by positivity)]; congr 1; norm_num
    dsimp only [M₀]; rw [← hpi_eq, ← hA_eq]; ring
  have hA32_eq : A ^ (-3 / 2 : ℝ) = x ^ (-3 / 4 : ℝ) * (n : ℝ) ^ (-3 / 4 : ℝ) := by
    dsimp only [A]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      Real.mul_rpow hn0.le hx.le, show (1 / 2 : ℝ) * (-3 / 2) = -3 / 4 by norm_num, mul_comm]
  have hpiece3 : |(2 * Real.exp (x / 2) / π) *
        ((∫ t in (0 : ℝ)..(π / 2), Real.cos (2 * A * Real.cos t)) - M₀)| ≤
      (2 * Real.exp (x / 2) / π) * (Ck + 1 / 4) * x ^ (-3 / 4 : ℝ) * (n : ℝ) ^ (-3 / 4 : ℝ) := by
    rw [abs_mul, abs_of_pos (by positivity),
      show ∫ t in (0 : ℝ)..(π / 2), Real.cos (2 * A * Real.cos t) =
        (∫ t in (0 : ℝ)..(π / 2), Real.cos (t / 2) * Real.cos (2 * A * Real.cos t)) +
        ∫ t in (0 : ℝ)..(π / 2), (1 - Real.cos (t / 2)) * Real.cos (2 * A * Real.cos t) by
          rw [← integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)]
          exact integral_congr fun t _ ↦ by ring,
      add_sub_right_comm]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
      (abs_integral_cos_half_mul_cos_sub_main_le hA) (hCk A hA))) (by positivity)).trans_eq
      (by rw [hA32_eq]; ring)
  have hE_bd := norm_laguerre_E_integral_le hx hn1 hn4x hA
  have hΔ_bd := norm_laguerre_Delta_integral_le hx hn1 hA
  rw [laguerrePoly_circle_decomp hx hn1, ← hmain_id]
  set zE := (1 / (2 * π : ℂ)) * ∫ θ in (-π)..π, lagE x n θ * oscKer A θ
  set zΔ := (1 / (2 * π : ℂ)) * ∫ θ in (-π)..π, lagDelta x θ * oscKer A θ
  rw [show (zE.re + zΔ.re + 2 * Real.exp (x / 2) / π *
        (∫ t in (0 : ℝ)..(π / 2), Real.cos (2 * √((n : ℝ) * x) * Real.cos t))) -
      2 * Real.exp (x / 2) / π * M₀ = zE.re + zΔ.re + 2 * Real.exp (x / 2) / π *
        ((∫ t in (0 : ℝ)..(π / 2), Real.cos (2 * A * Real.cos t)) - M₀) by dsimp only [A, M₀]; ring]
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _))) le_rfl)).trans
    ((add_le_add (add_le_add hE_bd hΔ_bd) hpiece3).trans ?_)
  have := Real.rpow_pos_of_pos hn0 (-3 / 4 : ℝ); dsimp only [Ctot]; nlinarith

/-- `IsBigO` formulation of Fejér's asymptotic formula for `PaperLib.Polynomial.laguerre` at any `x
> 0`. -/
theorem isBigO_fejer_asymptotic_laguerre {x : ℝ} (hx : 0 < x) : (fun n : ℕ ↦ aeval x (laguerre n) -
        π ^ (-1 / 2 : ℝ) * Real.exp (x / 2) * ((n : ℝ) * x) ^ (-1 / 4 : ℝ) *
          Real.cos (2 * √((n : ℝ) * x) - π / 4)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-3 / 4 : ℝ)) := by
  obtain ⟨C, _, N, hN⟩ := fejer_asymptotic_laguerre x hx
  refine IsBigO.of_bound C (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact hN n hn

end FejerAsymptotic

/-! ### Section 4: Infinite Sign Changes of Classical Laguerre Polynomials at `x > 0` -/

section SignChanges

private lemma exists_cos_ge_half_of_fejer_phase {x : ℝ} (hx : 0 < x) (K : ℕ) (φ₀ : ℝ) :
    ∃ n ≥ K, 1 / 2 ≤ Real.cos (2 * √((n : ℝ) * x) - π / 4 - φ₀) := by
  let f : ℕ → ℝ := fun n ↦ 2 * √((n : ℝ) * x) - π / 4 - φ₀
  have hf_top : Tendsto f Filter.atTop Filter.atTop := by
    have hsqrt : Tendsto (fun n : ℕ ↦ 2 * √((n : ℝ) * x)) Filter.atTop Filter.atTop :=
      (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hx)).const_mul_atTop two_pos
    exact Filter.tendsto_atTop.mpr fun B ↦
      (Filter.tendsto_atTop.mp hsqrt (B + π / 4 + φ₀)).mono fun n hn ↦ by dsimp [f]; linarith
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, ∀ n ≥ M₀, f (n + 1) - f n < π / 3 := by
    obtain ⟨M, hM⟩ := exists_nat_gt ((3 * √x / π) ^ 2)
    refine ⟨max 1 M, fun n hn ↦ ?_⟩; have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hsq1 : √((n + 1 : ℕ) : ℝ) - √(n : ℝ) = 1 / (√((n + 1 : ℕ) : ℝ) + √(n : ℝ)) := by
      have hpos : 0 < √((n + 1 : ℕ) : ℝ) + √(n : ℝ) := by positivity
      field_simp [hpos.ne']; rw [show (√((n + 1 : ℕ) : ℝ) - √(n : ℝ)) *
          (√((n + 1 : ℕ) : ℝ) + √(n : ℝ)) = √((n + 1 : ℕ) : ℝ) ^ 2 - √(n : ℝ) ^ 2 by ring,
        Real.sq_sqrt (by positivity), Real.sq_sqrt hn0.le]; push_cast; ring
    have hsq2 : 2 * √(n : ℝ) ≤ √((n + 1 : ℕ) : ℝ) + √(n : ℝ) := by
      linarith [Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
    have hstep : f (n + 1) - f n ≤ √x / √(n : ℝ) := by
      dsimp only [f]; rw [show 2 * √(((n + 1 : ℕ) : ℝ) * x) - π / 4 - φ₀ -
          (2 * √((n : ℝ) * x) - π / 4 - φ₀) = 2 * √x * (√((n + 1 : ℕ) : ℝ) - √(n : ℝ)) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hn0.le]; ring, hsq1]
      exact (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hsq2)
        (by positivity)).trans_eq (by field_simp [(Real.sqrt_pos.mpr hn0).ne'])
    have hsq : 3 * √x / π < √(n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * √x / π)]; exact Real.sqrt_lt_sqrt (sq_nonneg _)
        (hM.trans_le (by exact_mod_cast le_trans (le_max_right _ _) hn))
    rw [div_lt_iff₀ Real.pi_pos] at hsq; refine hstep.trans_lt ?_
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hn0) (by norm_num)]; linarith
  set K₀ := max K M₀
  obtain ⟨k, hk⟩ : ∃ k : ℤ, f K₀ < (2 * (k : ℝ)) * π := by
    obtain ⟨k, hk⟩ := exists_int_gt (f K₀ / (2 * π))
    exact ⟨k, by rw [div_lt_iff₀ (by positivity)] at hk; linarith⟩
  have hex : ∃ n : ℕ, K₀ ≤ n ∧ (2 * (k : ℝ)) * π ≤ f n := by
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp hf_top) ((2 * (k : ℝ)) * π))
    exact ⟨max K₀ N₁, le_max_left _ _, hN₁ _ (le_max_right _ _)⟩
  classical
  let n₀ := Nat.find hex; have hn₀_spec := Nat.find_spec hex
  have hn₀_gt : K₀ < n₀ := lt_of_le_of_ne hn₀_spec.1 fun h ↦ by
    have heq : (2 * (k : ℝ)) * π ≤ f n₀ := hn₀_spec.2; rw [← h] at heq; linarith
  have hn₀_pred_lt : f (n₀ - 1) < (2 * (k : ℝ)) * π := by
    by_contra hge; push Not at hge; exact Nat.find_min hex (by omega) ⟨by omega, hge⟩
  have hstep := hM₀ (n₀ - 1) ((le_max_right K M₀).trans (by omega))
  rw [show n₀ - 1 + 1 = n₀ by omega] at hstep; refine ⟨n₀, (le_max_left K M₀).trans hn₀_spec.1, ?_⟩
  rw [show Real.cos (f n₀) = Real.cos (f n₀ - (2 * (k : ℝ)) * π) by
      rw [show (2 * (k : ℝ)) * π = (k : ℤ) * (2 * π) by ring, Real.cos_sub_int_mul_two_pi],
    ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hn₀_spec.2) (by linarith [Real.pi_pos])
    (by linarith)

/-- **Oscillatory sign changes**: for every fixed `x > 0`, the classical Laguerre sequence
`n ↦ Polynomial.aeval x (PaperLib.Polynomial.laguerre n)` changes sign infinitely often, taking both
strictly positive and strictly negative values above every threshold `N : ℕ`. -/
theorem exists_pos_and_neg_aeval_laguerre (x : ℝ) (hx : 0 < x) (N : ℕ) :
    (∃ n ≥ N, 0 < aeval x (laguerre n)) ∧ (∃ m ≥ N, aeval x (laguerre m) < 0) := by
  obtain ⟨C, _, N₀, hN₀⟩ := fejer_asymptotic_laguerre x hx
  set M : ℝ := π ^ (-1 / 2 : ℝ) * Real.exp (x / 2) * x ^ (-1 / 4 : ℝ)
  have hM_pos : 0 < M := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 * C / M) ^ 2); set K := max 1 (max N (max N₀ N₁))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKN : N ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKN0 : N₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)
  have hKN1 : N₁ ≤ K := (le_max_right _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)
  have hrem_lt : ∀ n ≥ K, C * (n : ℝ) ^ (-3 / 4 : ℝ) < (M / 2) * (n : ℝ) ^ (-1 / 4 : ℝ) := by
    intro n hn; have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast le_trans hK1 hn
    have hsq : 2 * C / M < √(n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C / M)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (hN₁.trans_le (by exact_mod_cast le_trans hKN1 hn))
    have hC_lt : C < (M / 2) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; rw [div_lt_iff₀ hM_pos] at hsq; linarith
    have hmul := mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hn0 (-3 / 4 : ℝ))
    rwa [mul_assoc, ← Real.rpow_add hn0, show (1 / 2 : ℝ) + (-3 / 4) = -1 / 4 by norm_num] at hmul
  have hmain_id (n : ℕ) : π ^ (-1 / 2 : ℝ) * Real.exp (x / 2) * ((n : ℝ) * x) ^ (-1 / 4 : ℝ) =
      M * (n : ℝ) ^ (-1 / 4 : ℝ) := by dsimp [M]; rw [Real.mul_rpow (by positivity) hx.le]; ring
  constructor
  · obtain ⟨n, hnK, hcos⟩ := exists_cos_ge_half_of_fejer_phase hx K 0; rw [sub_zero] at hcos
    have hbd := (abs_le.mp (hN₀ n (le_trans hKN0 hnK))).1; rw [hmain_id n] at hbd
    have hM_mul := mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ M * (n : ℝ) ^ (-1 / 4 : ℝ))
    exact ⟨n, le_trans hKN hnK, by linarith [hrem_lt n hnK]⟩
  · obtain ⟨m, hmK, hcos⟩ := exists_cos_ge_half_of_fejer_phase hx K π; rw [Real.cos_sub_pi] at hcos
    have hbd := (abs_le.mp (hN₀ m (le_trans hKN0 hmK))).2; rw [hmain_id m] at hbd
    have hM_mul := mul_le_mul_of_nonneg_left
      (by linarith : Real.cos (2 * √((m : ℝ) * x) - π / 4) ≤ -(1 / 2))
      (by positivity : 0 ≤ M * (m : ℝ) ^ (-1 / 4 : ℝ))
    exact ⟨m, le_trans hKN hmK, by linarith [hrem_lt m hmK]⟩

end SignChanges
end Polynomial

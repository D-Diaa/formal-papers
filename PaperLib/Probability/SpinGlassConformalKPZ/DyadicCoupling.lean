module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiHessian

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Dyadic Forward Coupling for the Parisi Functional

Gaussian product-measure helpers and the forward Cameron–Martin dyadic coupling
used to establish strict convexity of `parisiFunctional β h`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace ProbabilityTheory

section ConvexityHelpers

lemma sq_integral_mul_le {α : Type*} {m : MeasurableSpace α} (μ : Measure α)
    {f g : α → ℝ} (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ)
    (hg2 : Integrable (fun x ↦ (g x) ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  let A : ℝ := ∫ x, (f x) ^ 2 ∂μ
  let B : ℝ := ∫ x, f x * g x ∂μ
  let C : ℝ := ∫ x, (g x) ^ 2 ∂μ
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * C - 2 * t * B + A := by
    have heq : (fun x ↦ (f x - t * g x) ^ 2) =
        fun x ↦ ((f x) ^ 2 - (2 * t) * (f x * g x)) + t ^ 2 * (g x) ^ 2 := by
      ext x; ring
    have hint : Integrable (fun x ↦ (f x - t * g x) ^ 2) μ := by
      rw [heq]
      exact (hf2.sub (hfg.const_mul (2 * t))).add (hg2.const_mul (t ^ 2))
    have hnn : 0 ≤ ∫ x, (f x - t * g x) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have h1 := integral_add (hf2.sub (hfg.const_mul (2 * t))) (hg2.const_mul (t ^ 2))
    have h2 := integral_sub hf2 (hfg.const_mul (2 * t))
    simp only [Pi.sub_apply] at h1 h2
    have heq_int : ∫ x, (f x - t * g x) ^ 2 ∂μ = t ^ 2 * C - 2 * t * B + A := by
      rw [heq, h1, h2, integral_const_mul, integral_const_mul]
      dsimp only [A, B, C]; ring
    linarith
  rcases eq_or_lt_of_le (show 0 ≤ C from integral_nonneg fun x ↦ sq_nonneg _) with hC0 | hCpos
  · have hB0 : B = 0 := by
      by_contra hB
      have hq := hquad ((A + 1) / (2 * B))
      have hC0' : C = 0 := hC0.symm
      rw [hC0', mul_zero, zero_sub] at hq
      have hmul : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hB]
      linarith
    rw [show (∫ x, f x * g x ∂μ) = B from rfl, hB0]
    simpa using mul_nonneg (integral_nonneg fun x ↦ sq_nonneg (f x))
      (integral_nonneg fun x ↦ sq_nonneg (g x))
  · have hq := hquad (B / C)
    have hsimp : (B / C) ^ 2 * C - 2 * (B / C) * B + A = (A * C - B ^ 2) / C := by
      field_simp [hCpos.ne']; ring
    rw [hsimp] at hq
    have hmul := mul_nonneg hq hCpos.le
    rw [div_mul_cancel₀ _ hCpos.ne'] at hmul
    change B ^ 2 ≤ A * C
    linarith

lemma integrable_pi_coord_pow {M : ℕ} (j : Fin M) (p : ℕ) :
    Integrable (fun z : Fin M → ℝ ↦ (z j) ^ p)
      (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) := by
  have hmp := measurePreserving_eval (fun _ : Fin M ↦ gaussianReal 0 1) j
  exact hmp.integrable_comp_of_integrable (TauCeti.integrable_pow_gaussianReal 0 1 p)

lemma integrable_pi_abs_coord {M : ℕ} (j : Fin M) :
    Integrable (fun z : Fin M → ℝ ↦ |z j|)
      (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) := by
  have hmp := measurePreserving_eval (fun _ : Fin M ↦ gaussianReal 0 1) j
  exact hmp.integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)

lemma integral_pi_coord_sq {M : ℕ} (j : Fin M) :
    ∫ z : Fin M → ℝ, (z j) ^ 2 ∂(Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) = 1 := by
  have hmp := measurePreserving_eval (fun _ : Fin M ↦ gaussianReal 0 1) j
  have himp : ∫ x : ℝ, x ^ 2 ∂Measure.map (Function.eval j)
      (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) =
      ∫ z : Fin M → ℝ, (z j) ^ 2 ∂(Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) :=
    integral_map (measurable_pi_apply j : Measurable fun z : Fin M → ℝ ↦ z j).aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable
  rw [hmp.map_eq] at himp
  rw [← himp]
  simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1

lemma integrable_pi_coord_mul {M : ℕ} (i j : Fin M) :
    Integrable (fun z : Fin M → ℝ ↦ z i * z j)
      (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) := by
  refine ((integrable_pi_coord_pow i 2).add (integrable_pi_coord_pow j 2)).mono'
    ((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  change |z i| * |z j| ≤ (z i) ^ 2 + (z j) ^ 2
  nlinarith [sq_nonneg (|z i| - |z j|), sq_abs (z i), sq_abs (z j)]

lemma integral_pi_coord_mul_eq_zero {M : ℕ} {i j : Fin M} (hij : i ≠ j) :
    ∫ z : Fin M → ℝ, z i * z j ∂(Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) = 0 := by
  rw [← TauCeti.integral_integral_update_pi (fun _ : Fin M ↦ gaussianReal 0 1) j
    (integrable_pi_coord_mul i j)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun z ↦ ?_)
  have heq : (fun y : ℝ ↦ Function.update z j y i * Function.update z j y j) =
      fun y ↦ z i * y := by
    ext y; rw [Function.update_of_ne hij, Function.update_self]
  change (∫ y : ℝ, Function.update z j y i * Function.update z j y j ∂gaussianReal 0 1) = 0
  rw [heq, integral_const_mul, integral_id_gaussianReal, mul_zero]

lemma integral_pi_linear_sq {M : ℕ} (w : Fin M → ℝ) :
    ∫ z : Fin M → ℝ, (∑ j : Fin M, w j * z j) ^ 2
        ∂(Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) =
      ∑ j : Fin M, (w j) ^ 2 := by
  let μ := Measure.pi (fun _ : Fin M ↦ gaussianReal 0 1)
  have heq : (fun z : Fin M → ℝ ↦ (∑ j : Fin M, w j * z j) ^ 2) =
      fun z ↦ ∑ i : Fin M, ∑ j : Fin M, (w i * w j) * (z i * z j) := by
    ext z; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_pi_coord_mul i j).const_mul _]
  have hrow (i : Fin M) : ∫ z : Fin M → ℝ, ∑ j : Fin M, (w i * w j) * (z i * z j) ∂μ =
      (w i) ^ 2 := by
    rw [integral_finsetSum _ fun j _ ↦ (integrable_pi_coord_mul i j).const_mul _]
    have hdiag : ∀ j : Fin M, j ∈ Finset.univ → j ≠ i →
        ∫ z : Fin M → ℝ, (w i * w j) * (z i * z j) ∂μ = 0 := fun j _ hji ↦ by
      rw [integral_const_mul, integral_pi_coord_mul_eq_zero hji.symm, mul_zero]
    rw [Finset.sum_eq_single i hdiag (fun hi ↦ (hi (Finset.mem_univ i)).elim),
      integral_const_mul]
    have hsq : (fun z : Fin M → ℝ ↦ z i * z i) = fun z ↦ (z i) ^ 2 := by ext z; ring
    rw [hsq, integral_pi_coord_sq i]; ring
  exact Finset.sum_congr rfl fun i _ ↦ hrow i

lemma convex_gap_terminal_pointwise {θ a₀ a₁ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {R : ℝ} (hR : 0 < R) (B : ℝ) (hdiff : |a₀ - a₁| ≤ B) (x : ℝ)
    (hx : x = (1 - θ) * a₀ + θ * a₁) :
    (1 / 2 : ℝ) * θ * (1 - θ) / (Real.cosh (R + B)) ^ 2 *
        ((a₀ - a₁) ^ 2 - B ^ 2 * x ^ 2 / R ^ 2) ≤
      (1 - θ) * parisiTerminal a₀ + θ * parisiTerminal a₁ - parisiTerminal x := by
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans hdiff
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hconv : ConvexOn ℝ Set.univ parisiTerminal := by
    refine convexOn_of_deriv2_nonneg convex_univ
      (parisiStepReg_parisiTerminal zero_le_one).differentiable.continuous.continuousOn
      (fun y _ ↦ (parisiStepReg_parisiTerminal zero_le_one).differentiable.differentiableAt
        |>.differentiableWithinAt)
      (fun y _ ↦ (parisiStepReg_parisiTerminal zero_le_one).differentiable_deriv.differentiableAt
        |>.differentiableWithinAt)
      fun y _ ↦ ((parisiStepReg_parisiTerminal zero_le_one).deriv2_pos y).le
  have hgap_nn :
      0 ≤ (1 - θ) * parisiTerminal a₀ + θ * parisiTerminal a₁ - parisiTerminal x := by
    have hc := hconv.2 (Set.mem_univ a₀) (Set.mem_univ a₁) h1θ hθ0 (by ring)
    simp only [smul_eq_mul] at hc
    rw [hx]; linarith
  by_cases hxR : |x| ≤ R
  · have ha₀x : |a₀ - x| ≤ B := by
      have h1 : a₀ - x = θ * (a₀ - a₁) := by rw [hx]; ring
      rw [h1, abs_mul, abs_of_nonneg hθ0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ1).trans hdiff
    have ha₁x : |a₁ - x| ≤ B := by
      have h1 : a₁ - x = -(1 - θ) * (a₀ - a₁) := by rw [hx]; ring
      rw [h1, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hdiff
    have ha₀_bd : |a₀| ≤ R + B := by
      calc |a₀| = |(a₀ - x) + x| := by ring_nf
        _ ≤ |a₀ - x| + |x| := abs_add_le _ _
        _ ≤ B + R := add_le_add ha₀x hxR
        _ = R + B := add_comm _ _
    have ha₁_bd : |a₁| ≤ R + B := by
      calc |a₁| = |(a₁ - x) + x| := by ring_nf
        _ ≤ |a₁ - x| + |x| := abs_add_le _ _
        _ ≤ B + R := add_le_add ha₁x hxR
        _ = R + B := add_comm _ _
    set c : ℝ := 1 / (Real.cosh (R + B)) ^ 2
    let ψ : ℝ → ℝ := fun y ↦ parisiTerminal y - (c / 2) * y ^ 2
    have hd2_pt (y : ℝ) (hy : |y| ≤ R + B) : c ≤ deriv (deriv parisiTerminal) y := by
      have hd1 : deriv parisiTerminal = Real.tanh :=
        funext fun z ↦ (hasDerivAt_parisiTerminal z).deriv
      have hd2 : deriv (deriv parisiTerminal) y = 1 / (Real.cosh y) ^ 2 := by
        rw [hd1, show Real.tanh = fun z ↦ Real.sinh z / Real.cosh z from
          funext Real.tanh_eq_sinh_div_cosh]
        have hch : Real.cosh y * Real.cosh y - Real.sinh y * Real.sinh y = 1 := by
          linarith [Real.cosh_sq_sub_sinh_sq y]
        have hd := (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) (Real.cosh_pos y).ne'
        rw [hch] at hd; exact hd.deriv
      rw [hd2]
      have hcosh : Real.cosh y ≤ Real.cosh (R + B) :=
        Real.cosh_le_cosh.mpr (hy.trans_eq (abs_of_nonneg (by linarith)).symm)
      dsimp only [c]; gcongr
    have hψ_diff1 : Differentiable ℝ ψ :=
      (parisiStepReg_parisiTerminal zero_le_one).differentiable.sub
        ((differentiable_id.pow 2).const_mul (c / 2))
    have hψ_der1 (y : ℝ) : deriv ψ y = deriv parisiTerminal y - c * y := by
      have hd := ((parisiStepReg_parisiTerminal zero_le_one).differentiable y).hasDerivAt.sub
        (((hasDerivAt_id y).pow 2).const_mul (c / 2))
      have hfun : (parisiTerminal - fun z : ℝ ↦ (c / 2) * z ^ 2) = ψ := rfl
      have hdeq : deriv ψ y = deriv parisiTerminal y - (c / 2) * (2 * y ^ (2 - 1) * 1) := by
        rw [← hfun]; simpa using hd.deriv
      rw [hdeq]; ring
    have hψ_diff2 : Differentiable ℝ (deriv ψ) := by
      rw [show deriv ψ = fun y ↦ deriv parisiTerminal y - c * y from funext hψ_der1]
      exact (parisiStepReg_parisiTerminal zero_le_one).differentiable_deriv.sub
        (differentiable_const _ |>.mul differentiable_id)
    have hψ_der2 (y : ℝ) : deriv (deriv ψ) y = deriv (deriv parisiTerminal) y - c := by
      rw [show deriv ψ = fun z ↦ deriv parisiTerminal z - c * z from funext hψ_der1]
      have hd :=
        ((parisiStepReg_parisiTerminal zero_le_one).differentiable_deriv y).hasDerivAt.sub
          ((hasDerivAt_id y).const_mul c)
      have hfun : (deriv parisiTerminal - fun z : ℝ ↦ c * z) =
          fun z ↦ deriv parisiTerminal z - c * z := rfl
      rw [← hfun]; simpa using hd.deriv
    have hψ_conv : ConvexOn ℝ (Set.Icc (-(R + B)) (R + B)) ψ := by
      refine convexOn_of_deriv2_nonneg (convex_Icc _ _) hψ_diff1.continuous.continuousOn
        (fun y _ ↦ hψ_diff1.differentiableAt.differentiableWithinAt)
        (fun y _ ↦ hψ_diff2.differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
      change 0 ≤ deriv (deriv ψ) y
      have hy' := interior_subset hy
      rw [hψ_der2]; exact sub_nonneg.mpr (hd2_pt y (abs_le.mpr ⟨hy'.1, hy'.2⟩))
    have hc_gap : 0 ≤ (1 - θ) * ψ a₀ + θ * ψ a₁ - ψ x := by
      have h0 := hψ_conv.2 (abs_le.mp ha₀_bd) (abs_le.mp ha₁_bd) h1θ hθ0 (by ring)
      simp only [smul_eq_mul] at h0
      rw [hx]; linarith
    have halg : (1 - θ) * ψ a₀ + θ * ψ a₁ - ψ x =
        ((1 - θ) * parisiTerminal a₀ + θ * parisiTerminal a₁ - parisiTerminal x) -
          (c / 2) * θ * (1 - θ) * (a₀ - a₁) ^ 2 := by
      dsimp only [ψ]; rw [hx]; ring
    have hsub : (1 / 2 : ℝ) * θ * (1 - θ) * c * (a₀ - a₁) ^ 2 ≤
        (1 - θ) * parisiTerminal a₀ + θ * parisiTerminal a₁ - parisiTerminal x := by
      linarith
    have hdrop : (1 / 2 : ℝ) * θ * (1 - θ) / (Real.cosh (R + B)) ^ 2 *
          ((a₀ - a₁) ^ 2 - B ^ 2 * x ^ 2 / R ^ 2) ≤
        (1 / 2 : ℝ) * θ * (1 - θ) * c * (a₀ - a₁) ^ 2 := by
      have hc_nn : 0 ≤ (1 / 2 : ℝ) * θ * (1 - θ) * c := by positivity
      calc (1 / 2 : ℝ) * θ * (1 - θ) / (Real.cosh (R + B)) ^ 2 *
            ((a₀ - a₁) ^ 2 - B ^ 2 * x ^ 2 / R ^ 2)
          = ((1 / 2 : ℝ) * θ * (1 - θ) * c) * ((a₀ - a₁) ^ 2 - B ^ 2 * x ^ 2 / R ^ 2) := by
            dsimp only [c]; ring
        _ ≤ ((1 / 2 : ℝ) * θ * (1 - θ) * c) * (a₀ - a₁) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ hc_nn
            linarith [show 0 ≤ B ^ 2 * x ^ 2 / R ^ 2 by positivity]
    exact hdrop.trans hsub
  · have hx_gt : R < |x| := not_le.mp hxR
    have hsq_R : R ^ 2 < x ^ 2 := by
      simpa only [sq_abs] using pow_lt_pow_left₀ hx_gt hR.le two_ne_zero
    have hdiff_sq : (a₀ - a₁) ^ 2 ≤ B ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    have hB_le : B ^ 2 ≤ B ^ 2 * x ^ 2 / R ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_ne_zero hR.ne')]
      exact mul_le_mul_of_nonneg_left hsq_R.le (sq_nonneg B)
    have hneg : (1 / 2 : ℝ) * θ * (1 - θ) / (Real.cosh (R + B)) ^ 2 *
          ((a₀ - a₁) ^ 2 - B ^ 2 * x ^ 2 / R ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    exact hneg.trans hgap_nn

lemma pSpinCovDeriv_sub_le_mul {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    pSpinCovDeriv β b - pSpinCovDeriv β a ≤ pSpinCovSecondDeriv β 1 * (b - a) := by
  have hcont : ContinuousOn (pSpinCovSecondDeriv β) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (continuousOn_pSpinCovSecondDeriv hβ).mono (Set.Icc_subset_Icc (by linarith) hb)
  have hder : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (pSpinCovDeriv β) (pSpinCovSecondDeriv β t) t := by
    rw [Set.uIcc_of_le hab]; intro t ht
    exact hasDerivAt_pSpinCovDeriv hβ (abs_le.mpr ⟨by linarith [ht.1], ht.2.trans hb⟩)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  have hle : ∫ t in a..b, pSpinCovSecondDeriv β t ≤
      ∫ _ in a..b, pSpinCovSecondDeriv β 1 := by
    refine intervalIntegral.integral_mono_on hab hcont.intervalIntegrable intervalIntegrable_const
      fun t ht ↦ ?_
    rw [pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def]
    refine (hβ.summable_covSecondDeriv
        (abs_le.mpr ⟨by linarith [ha.trans ht.1], ht.2.trans hb⟩)).tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (ha.trans ht.1) (ht.2.trans hb) k) (by positivity))
      (hβ.summable_covSecondDeriv (by norm_num))
  exact hle.trans_eq (by simp [mul_comm])

lemma pSpinCovDeriv_sub_ge_mul {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {c a b : ℝ} (hc0 : 0 ≤ c) (hca : c ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    pSpinCovSecondDeriv β c * (b - a) ≤ pSpinCovDeriv β b - pSpinCovDeriv β a := by
  have hcont : ContinuousOn (pSpinCovSecondDeriv β) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (continuousOn_pSpinCovSecondDeriv hβ).mono (Set.Icc_subset_Icc (by linarith) hb)
  have hder : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (pSpinCovDeriv β) (pSpinCovSecondDeriv β t) t := by
    rw [Set.uIcc_of_le hab]; intro t ht
    exact hasDerivAt_pSpinCovDeriv hβ
      (abs_le.mpr ⟨by linarith [hca.trans ht.1], ht.2.trans hb⟩)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  have hge : ∫ _ in a..b, pSpinCovSecondDeriv β c ≤
      ∫ t in a..b, pSpinCovSecondDeriv β t := by
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hcont.intervalIntegrable
      fun t ht ↦ ?_
    rw [pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def]
    refine (hβ.summable_covSecondDeriv (abs_le.mpr ⟨by linarith, hca.trans (hab.trans hb)⟩))
      |>.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hc0 (hca.trans ht.1) k) (by positivity))
        (hβ.summable_covSecondDeriv (abs_le.mpr ⟨by linarith [hca.trans ht.1], ht.2.trans hb⟩))
  simpa [mul_comm] using hge

end ConvexityHelpers

section DyadicForwardCoupling

/-- Dyadic coupling helper `dyadicQ`. -/
noncomputable def dyadicQ (n k : ℕ) : ℝ := (k : ℝ) / (2 : ℝ) ^ n

lemma dyadicQ_def (n k : ℕ) : dyadicQ n k = (k : ℝ) / (2 : ℝ) ^ n := rfl

@[simp] lemma dyadicQ_zero (n : ℕ) : dyadicQ n 0 = 0 := by simp [dyadicQ]

/-- Dyadic coupling helper `dyadicV`. -/
noncomputable def dyadicV (β : ℕ → ℝ) (n k : ℕ) : ℝ :=
  pSpinCovDeriv β (dyadicQ n (k + 1)) - pSpinCovDeriv β (dyadicQ n k)

lemma dyadicV_def (β : ℕ → ℝ) (n k : ℕ) :
    dyadicV β n k = pSpinCovDeriv β (dyadicQ n (k + 1)) - pSpinCovDeriv β (dyadicQ n k) := rfl

/-- Dyadic coupling helper `dyadicF`. -/
noncomputable def dyadicF (β : ℕ → ℝ) (ζ : ParisiMeasure) (n k : ℕ) : ℝ → ℝ :=
  parisiDyadicBackward β ζ n (2 ^ n - k)

/-- Dyadic coupling helper `dyadicDrift`. -/
noncomputable def dyadicDrift (β : ℕ → ℝ) (ζθ : ParisiMeasure) (n k : ℕ)
    (x : ℝ) : ℝ :=
  deriv (dyadicF β ζθ n (k + 1)) x

/-- Dyadic coupling helper `dyadicXH`. -/
noncomputable def dyadicXH (β : ℕ → ℝ) (ζ ζθ : ParisiMeasure) (n : ℕ) (h : ℝ) :
    ℕ → (Fin (2 ^ n) → ℝ) → ℝ
  | 0, _ => h
  | k + 1, z =>
    if hk : k < 2 ^ n then
      dyadicXH β ζ ζθ n h k z +
        parisiCDF ζ (dyadicQ n k) * dyadicV β n k *
          dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z) +
        z ⟨k, hk⟩ * Real.sqrt (dyadicV β n k)
    else dyadicXH β ζ ζθ n h k z

@[simp] lemma dyadicXH_zero (β : ℕ → ℝ) (ζ ζθ : ParisiMeasure) (n : ℕ) (h : ℝ)
    (z : Fin (2 ^ n) → ℝ) : dyadicXH β ζ ζθ n h 0 z = h := rfl

lemma dyadicXH_succ (β : ℕ → ℝ) (ζ ζθ : ParisiMeasure) (n : ℕ) (h : ℝ)
    (k : ℕ) (z : Fin (2 ^ n) → ℝ) :
    dyadicXH β ζ ζθ n h (k + 1) z =
      if hk : k < 2 ^ n then
        dyadicXH β ζ ζθ n h k z +
          parisiCDF ζ (dyadicQ n k) * dyadicV β n k *
            dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z) +
          z ⟨k, hk⟩ * Real.sqrt (dyadicV β n k)
      else dyadicXH β ζ ζθ n h k z := rfl

/-- Dyadic coupling helper `dyadicW`. -/
noncomputable def dyadicW (β : ℕ → ℝ) (ζθ : ParisiMeasure) (n k : ℕ) (x : ℝ) : ℝ :=
  1 + parisiCDF ζθ (dyadicQ n k) * dyadicV β n k * deriv (dyadicDrift β ζθ n k) x

lemma dyadicW_def (β : ℕ → ℝ) (ζθ : ParisiMeasure) (n k : ℕ) (x : ℝ) :
    dyadicW β ζθ n k x =
      1 + parisiCDF ζθ (dyadicQ n k) * dyadicV β n k * deriv (dyadicDrift β ζθ n k) x := rfl

/-- Dyadic coupling helper `dyadicP`. -/
noncomputable def dyadicP (β : ℕ → ℝ) (ζθ : ParisiMeasure) (n : ℕ) (h : ℝ) (k : ℕ)
    (z : Fin (2 ^ n) → ℝ) : ℝ :=
  ∏ r ∈ Finset.range k, dyadicW β ζθ n r (dyadicXH β ζθ ζθ n h r z)

lemma dyadicP_def (β : ℕ → ℝ) (ζθ : ParisiMeasure) (n : ℕ) (h : ℝ) (k : ℕ)
    (z : Fin (2 ^ n) → ℝ) :
    dyadicP β ζθ n h k z =
      ∏ r ∈ Finset.range k, dyadicW β ζθ n r (dyadicXH β ζθ ζθ n h r z) := rfl

/-- Dyadic coupling helper `dyadicG`. -/
noncomputable def dyadicG (β : ℕ → ℝ) (ζ₀ ζ₁ ζθ : ParisiMeasure) (n : ℕ) (h : ℝ)
    (k : ℕ) (z : Fin (2 ^ n) → ℝ) : ℝ :=
  ∑ m ∈ Finset.Ico k (2 ^ n),
    dyadicP β ζθ n h m z *
      (parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)) * dyadicV β n m *
      deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z)

lemma dyadicG_def (β : ℕ → ℝ) (ζ₀ ζ₁ ζθ : ParisiMeasure) (n : ℕ) (h : ℝ)
    (k : ℕ) (z : Fin (2 ^ n) → ℝ) :
    dyadicG β ζ₀ ζ₁ ζθ n h k z =
      ∑ m ∈ Finset.Ico k (2 ^ n),
        dyadicP β ζθ n h m z *
          (parisiCDF ζ₀ (dyadicQ n m) - parisiCDF ζ₁ (dyadicQ n m)) * dyadicV β n m *
          deriv (dyadicDrift β ζθ n m) (dyadicXH β ζθ ζθ n h m z) := rfl

lemma dyadicV_nonneg {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {n k : ℕ} (hk : k < 2 ^ n) : 0 ≤ dyadicV β n k := by
  dsimp only [dyadicV, dyadicQ]
  have h1 : 0 ≤ (k : ℝ) / (2 : ℝ) ^ n := by positivity
  have h2 : (k : ℝ) / (2 : ℝ) ^ n ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    gcongr; exact_mod_cast Nat.le_succ k
  have h3 : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_of_lt hk
  exact sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2)

lemma dyadicV_sum_Ico (β : ℕ → ℝ) (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, dyadicV β n k =
      pSpinCovDeriv β (dyadicQ n b) - pSpinCovDeriv β (dyadicQ n a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    dsimp only [dyadicV]; ring

lemma dyadicV_sum_range (β : ℕ → ℝ) (n k : ℕ) :
    ∑ r ∈ Finset.range k, dyadicV β n r = pSpinCovDeriv β (dyadicQ n k) := by
  rw [← Nat.Ico_zero_eq_range, dyadicV_sum_Ico β n (Nat.zero_le k)]
  simp [dyadicQ]

lemma dyadicF_zero (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) :
    dyadicF β ζ n 0 = parisiDyadicInit β ζ n := by
  ext x; simp [dyadicF, parisiDyadicInit_def]

lemma dyadicF_top (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) :
    dyadicF β ζ n (2 ^ n) = parisiTerminal := by
  simp [dyadicF, parisiDyadicBackward_zero]

lemma dyadicF_step (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) {k : ℕ} (hk : k < 2 ^ n) :
    dyadicF β ζ n k =
      parisiStepOp (parisiCDF ζ (dyadicQ n k)) (dyadicV β n k) (dyadicF β ζ n (k + 1)) := by
  dsimp only [dyadicF]
  have heq : 2 ^ n - k = (2 ^ n - 1 - k) + 1 := by omega
  have hlt : 2 ^ n - 1 - k < 2 ^ n := by omega
  have hr : 2 ^ n - 1 - (2 ^ n - 1 - k) = k := by omega
  have hnext : 2 ^ n - (k + 1) = 2 ^ n - 1 - k := by omega
  rw [heq, parisiDyadicBackward_succ]
  simp only [hlt, ↓reduceIte, hr, hnext, dyadicQ_def, dyadicV_def]

lemma parisiStepReg_dyadicF (ζ : ParisiMeasure) (β : ℕ → ℝ) (n k : ℕ) :
    ParisiStepReg 0 (dyadicF β ζ n k) :=
  parisiStepReg_dyadicBackward ζ β n (2 ^ n - k)

private lemma continuous_dyadicXH_self (β : ℕ → ℝ) (ζθ : ParisiMeasure) (n : ℕ) (h : ℝ)
    (k : ℕ) : Continuous (dyadicXH β ζθ ζθ n h k) := by
  induction k with
  | zero => dsimp only [dyadicXH]; exact continuous_const
  | succ k ih =>
    by_cases hk : k < 2 ^ n
    · simp only [dyadicXH, hk, ↓reduceDIte]
      exact (ih.add (continuous_const.mul
        ((parisiStepReg_dyadicF ζθ β n (k + 1)).differentiable_deriv.continuous.comp
          ih))).add ((continuous_apply _).mul continuous_const)
    · simp only [dyadicXH, hk, ↓reduceDIte]; exact ih

lemma continuous_dyadicXH (β : ℕ → ℝ) (ζ ζθ : ParisiMeasure) (n : ℕ) (h : ℝ)
    (k : ℕ) : Continuous (dyadicXH β ζ ζθ n h k) := by
  induction k with
  | zero => dsimp only [dyadicXH]; exact continuous_const
  | succ k ih =>
    by_cases hk : k < 2 ^ n
    · simp only [dyadicXH, hk, ↓reduceDIte]
      exact (ih.add (continuous_const.mul
        ((parisiStepReg_dyadicF ζθ β n (k + 1)).differentiable_deriv.continuous.comp
          (continuous_dyadicXH_self β ζθ n h k)))).add
        ((continuous_apply _).mul continuous_const)
    · simp only [dyadicXH, hk, ↓reduceDIte]; exact ih

lemma dyadicXH_eq_h_add_drift_add_noise (β : ℕ → ℝ) (ζ ζθ : ParisiMeasure) (n : ℕ)
    (h : ℝ) {k : ℕ} (hk : k ≤ 2 ^ n) (z : Fin (2 ^ n) → ℝ) :
    dyadicXH β ζ ζθ n h k z = h +
      (∑ r ∈ Finset.range k, parisiCDF ζ (dyadicQ n r) * dyadicV β n r *
        dyadicDrift β ζθ n r (dyadicXH β ζθ ζθ n h r z)) +
      ∑ j : Fin (2 ^ n), if j.1 < k then z j * Real.sqrt (dyadicV β n j.1) else 0 := by
  induction k with
  | zero => simp [dyadicXH]
  | succ k ih =>
    have hlt : k < 2 ^ n := Nat.lt_of_succ_le hk
    simp only [dyadicXH, hlt, ↓reduceDIte]
    rw [ih (Nat.le_of_lt hlt), Finset.sum_range_succ]
    have hnoise : (∑ j : Fin (2 ^ n),
          if j.1 < k + 1 then z j * Real.sqrt (dyadicV β n j.1) else 0) =
        (∑ j : Fin (2 ^ n),
          if j.1 < k then z j * Real.sqrt (dyadicV β n j.1) else 0) +
          z ⟨k, hlt⟩ * Real.sqrt (dyadicV β n k) := by
      have hsplit : (∑ j : Fin (2 ^ n),
            ((if j.1 < k then z j * Real.sqrt (dyadicV β n j.1) else 0) +
              (if j = ⟨k, hlt⟩ then z ⟨k, hlt⟩ * Real.sqrt (dyadicV β n k) else 0))) =
          (∑ j : Fin (2 ^ n),
            if j.1 < k then z j * Real.sqrt (dyadicV β n j.1) else 0) +
            z ⟨k, hlt⟩ * Real.sqrt (dyadicV β n k) := by
        rw [Finset.sum_add_distrib]
        have hsingle : (∑ x : Fin (2 ^ n),
              if x = ⟨k, hlt⟩ then z ⟨k, hlt⟩ * Real.sqrt (dyadicV β n k) else 0) =
            z ⟨k, hlt⟩ * Real.sqrt (dyadicV β n k) := by
          rw [Finset.sum_eq_single (⟨k, hlt⟩ : Fin (2 ^ n))
            (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ (hb h).elim)
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp only [↓reduceIte]
        rw [hsingle]
      rw [← hsplit]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 < k
      · have hne : j ≠ ⟨k, hlt⟩ := fun h ↦ by simp [h] at hj
        simp [hj, show j.1 < k + 1 by omega, hne]
      · by_cases heq : j = ⟨k, hlt⟩
        · subst heq; simp
        · have hj1 : ¬ (j.1 < k + 1) := by
            intro h1; apply heq; ext; simp only; omega
          simp [hj, hj1, heq]
    rw [hnoise]; ring

lemma abs_dyadicXH_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ ζθ : ParisiMeasure) (n : ℕ) (h : ℝ) {k : ℕ} (hk : k ≤ 2 ^ n)
    (z : Fin (2 ^ n) → ℝ) :
    |dyadicXH β ζ ζθ n h k z| ≤
      |h| + pSpinCovDeriv β 1 +
        ∑ j : Fin (2 ^ n), Real.sqrt (dyadicV β n j.1) * |z j| := by
  rw [dyadicXH_eq_h_add_drift_add_noise β ζ ζθ n h hk z]
  have hdrift_bd : |∑ r ∈ Finset.range k, parisiCDF ζ (dyadicQ n r) * dyadicV β n r *
        dyadicDrift β ζθ n r (dyadicXH β ζθ ζθ n h r z)| ≤ pSpinCovDeriv β 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∑ r ∈ Finset.range k, |parisiCDF ζ (dyadicQ n r) * dyadicV β n r *
          dyadicDrift β ζθ n r (dyadicXH β ζθ ζθ n h r z)| ≤
        ∑ r ∈ Finset.range k, dyadicV β n r := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hr_lt : r < 2 ^ n := (Finset.mem_range.mp hr).trans_le hk
      have hv : 0 ≤ dyadicV β n r := dyadicV_nonneg hβ hr_lt
      rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg (parisiCDF_nonneg _ _)]
      calc parisiCDF ζ (dyadicQ n r) * dyadicV β n r *
            |dyadicDrift β ζθ n r (dyadicXH β ζθ ζθ n h r z)|
          ≤ 1 * dyadicV β n r * 1 := mul_le_mul
            (mul_le_mul_of_nonneg_right (parisiCDF_le_one _ _) hv)
            ((parisiStepReg_dyadicF ζθ β n (r + 1)).abs_deriv_le _)
            (abs_nonneg _) (by positivity)
        _ = dyadicV β n r := by ring
    refine hterm.trans ?_
    rw [dyadicV_sum_range]
    have hq0 : 0 ≤ dyadicQ n k := by dsimp [dyadicQ]; positivity
    have hq1 : dyadicQ n k ≤ 1 := by
      dsimp [dyadicQ]; rw [div_le_one (by positivity)]; exact_mod_cast hk
    exact monotoneOn_pSpinCovDeriv hβ ⟨hq0, hq1⟩ ⟨zero_le_one, le_rfl⟩ hq1
  have hnoise_bd : |∑ j : Fin (2 ^ n),
        if j.1 < k then z j * Real.sqrt (dyadicV β n j.1) else 0| ≤
      ∑ j : Fin (2 ^ n), Real.sqrt (dyadicV β n j.1) * |z j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    split_ifs
    · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
    · simp only [abs_zero]; exact mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  calc |h + (∑ r ∈ Finset.range k, parisiCDF ζ (dyadicQ n r) * dyadicV β n r *
          dyadicDrift β ζθ n r (dyadicXH β ζθ ζθ n h r z)) +
        ∑ j : Fin (2 ^ n), if j.1 < k then z j * Real.sqrt (dyadicV β n j.1) else 0|
      ≤ |h + ∑ r ∈ Finset.range k, parisiCDF ζ (dyadicQ n r) * dyadicV β n r *
          dyadicDrift β ζθ n r (dyadicXH β ζθ ζθ n h r z)| +
        |∑ j : Fin (2 ^ n), if j.1 < k then z j * Real.sqrt (dyadicV β n j.1) else 0| :=
          abs_add_le _ _
    _ ≤ |h| + |∑ r ∈ Finset.range k, parisiCDF ζ (dyadicQ n r) * dyadicV β n r *
          dyadicDrift β ζθ n r (dyadicXH β ζθ ζθ n h r z)| +
        |∑ j : Fin (2 ^ n), if j.1 < k then z j * Real.sqrt (dyadicV β n j.1) else 0| := by
          gcongr; exact abs_add_le _ _
    _ ≤ |h| + pSpinCovDeriv β 1 + ∑ j : Fin (2 ^ n), Real.sqrt (dyadicV β n j.1) * |z j| :=
          add_le_add (add_le_add le_rfl hdrift_bd) hnoise_bd

lemma integrable_dyadicXH {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ ζθ : ParisiMeasure) (n : ℕ) (h : ℝ) {k : ℕ} (hk : k ≤ 2 ^ n) :
    Integrable (dyadicXH β ζ ζθ n h k)
      (Measure.pi fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1) := by
  refine ((integrable_const (|h| + pSpinCovDeriv β 1)).add
    (integrable_finsetSum _ fun j _ ↦ (integrable_pi_abs_coord j).const_mul _)).mono'
    (continuous_dyadicXH β ζ ζθ n h k).aestronglyMeasurable
    (ae_of_all _ fun z ↦ abs_dyadicXH_le hβ ζ ζθ n h hk z)

lemma integrable_dyadicF_comp_XH {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ ζθ : ParisiMeasure) (n : ℕ) (h : ℝ) {k m : ℕ} (hk : k ≤ 2 ^ n) :
    Integrable (fun z ↦ dyadicF β ζ n m (dyadicXH β ζ ζθ n h k z))
      (Measure.pi fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1) := by
  have hreg := parisiStepReg_dyadicF ζ β n m
  refine ((integrable_const |dyadicF β ζ n m 0|).add
    ((integrable_dyadicXH hβ ζ ζθ n h hk).abs)).mono'
    (hreg.differentiable.continuous.comp
      (continuous_dyadicXH β ζ ζθ n h k)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  have hlip := hreg.lip (dyadicXH β ζ ζθ n h k z) 0
  rw [sub_zero] at hlip
  calc |dyadicF β ζ n m (dyadicXH β ζ ζθ n h k z)|
      = |(dyadicF β ζ n m (dyadicXH β ζ ζθ n h k z) - dyadicF β ζ n m 0) +
          dyadicF β ζ n m 0| := by ring_nf
    _ ≤ |dyadicF β ζ n m (dyadicXH β ζ ζθ n h k z) - dyadicF β ζ n m 0| +
          |dyadicF β ζ n m 0| := abs_add_le _ _
    _ ≤ |dyadicXH β ζ ζθ n h k z| + |dyadicF β ζ n m 0| := by gcongr
    _ = |dyadicF β ζ n m 0| + |dyadicXH β ζ ζθ n h k z| := add_comm _ _

lemma integrable_dyadicXH_sq {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ ζθ : ParisiMeasure) (n : ℕ) (h : ℝ) {k : ℕ} (hk : k ≤ 2 ^ n) :
    Integrable (fun z ↦ (dyadicXH β ζ ζθ n h k z) ^ 2)
      (Measure.pi fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1) := by
  let μ := Measure.pi (fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1)
  have hbd (z : Fin (2 ^ n) → ℝ) : (dyadicXH β ζ ζθ n h k z) ^ 2 ≤
      2 * (|h| + pSpinCovDeriv β 1) ^ 2 +
        2 * (2 ^ n : ℝ) * ∑ j : Fin (2 ^ n), dyadicV β n j.1 * (z j) ^ 2 := by
    have ha := abs_dyadicXH_le hβ ζ ζθ n h hk z
    have h1 : (dyadicXH β ζ ζθ n h k z) ^ 2 ≤
        (|h| + pSpinCovDeriv β 1 +
          ∑ j : Fin (2 ^ n), Real.sqrt (dyadicV β n j.1) * |z j|) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    have h2 : (|h| + pSpinCovDeriv β 1 +
          ∑ j : Fin (2 ^ n), Real.sqrt (dyadicV β n j.1) * |z j|) ^ 2 ≤
        2 * (|h| + pSpinCovDeriv β 1) ^ 2 +
          2 * (∑ j : Fin (2 ^ n), Real.sqrt (dyadicV β n j.1) * |z j|) ^ 2 := by
      nlinarith [sq_nonneg ((|h| + pSpinCovDeriv β 1) -
        ∑ j : Fin (2 ^ n), Real.sqrt (dyadicV β n j.1) * |z j|)]
    have h3 : (∑ j : Fin (2 ^ n), Real.sqrt (dyadicV β n j.1) * |z j|) ^ 2 ≤
        (2 ^ n : ℝ) * ∑ j : Fin (2 ^ n), dyadicV β n j.1 * (z j) ^ 2 := by
      have hcs := sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset (Fin (2 ^ n))))
        (f := fun j : Fin (2 ^ n) ↦ Real.sqrt (dyadicV β n j.1) * |z j|)
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hcs
      refine hcs.trans_eq ?_
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (dyadicV_nonneg hβ j.2), sq_abs]
    linarith
  have hint_rhs : Integrable (fun z : Fin (2 ^ n) → ℝ ↦
      2 * (|h| + pSpinCovDeriv β 1) ^ 2 +
        2 * (2 ^ n : ℝ) * ∑ j : Fin (2 ^ n), dyadicV β n j.1 * (z j) ^ 2) μ :=
    (integrable_const _).add ((integrable_finsetSum _ fun j _ ↦
      (integrable_pi_coord_pow j 2).const_mul _).const_mul _)
  refine hint_rhs.mono' ((continuous_dyadicXH β ζ ζθ n h k).pow 2).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hbd z

lemma integral_dyadicXH_sq_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ ζθ : ParisiMeasure) (n : ℕ) (h : ℝ) {k : ℕ} (hk : k ≤ 2 ^ n) :
    ∫ z : Fin (2 ^ n) → ℝ, (dyadicXH β ζ ζθ n h k z) ^ 2
        ∂(Measure.pi fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1) ≤
      2 * (|h| + pSpinCovDeriv β 1) ^ 2 + 2 * pSpinCovDeriv β 1 := by
  let μ := Measure.pi (fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1)
  let A : (Fin (2 ^ n) → ℝ) → ℝ := fun z ↦ h +
    ∑ r ∈ Finset.range k, parisiCDF ζ (dyadicQ n r) * dyadicV β n r *
      dyadicDrift β ζθ n r (dyadicXH β ζθ ζθ n h r z)
  let w : Fin (2 ^ n) → ℝ := fun j ↦ if j.1 < k then Real.sqrt (dyadicV β n j.1) else 0
  let B : (Fin (2 ^ n) → ℝ) → ℝ := fun z ↦ ∑ j : Fin (2 ^ n), w j * z j
  have hpt (z : Fin (2 ^ n) → ℝ) : (dyadicXH β ζ ζθ n h k z) ^ 2 ≤
      2 * (|h| + pSpinCovDeriv β 1) ^ 2 + 2 * (B z) ^ 2 := by
    have heq : dyadicXH β ζ ζθ n h k z = A z + B z := by
      rw [dyadicXH_eq_h_add_drift_add_noise β ζ ζθ n h hk z]
      dsimp only [A, B, w]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    have hA : |A z| ≤ |h| + pSpinCovDeriv β 1 := by
      have hdrift : |∑ r ∈ Finset.range k, parisiCDF ζ (dyadicQ n r) * dyadicV β n r *
            dyadicDrift β ζθ n r (dyadicXH β ζθ ζθ n h r z)| ≤ pSpinCovDeriv β 1 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∑ r ∈ Finset.range k, |parisiCDF ζ (dyadicQ n r) * dyadicV β n r *
              dyadicDrift β ζθ n r (dyadicXH β ζθ ζθ n h r z)| ≤
            ∑ r ∈ Finset.range k, dyadicV β n r := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr_lt : r < 2 ^ n := (Finset.mem_range.mp hr).trans_le hk
          have hv : 0 ≤ dyadicV β n r := dyadicV_nonneg hβ hr_lt
          rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg (parisiCDF_nonneg _ _)]
          calc parisiCDF ζ (dyadicQ n r) * dyadicV β n r *
                |dyadicDrift β ζθ n r (dyadicXH β ζθ ζθ n h r z)|
              ≤ 1 * dyadicV β n r * 1 := mul_le_mul
                (mul_le_mul_of_nonneg_right (parisiCDF_le_one _ _) hv)
                ((parisiStepReg_dyadicF ζθ β n (r + 1)).abs_deriv_le _)
                (abs_nonneg _) (by positivity)
            _ = dyadicV β n r := by ring
        refine hterm.trans ?_
        rw [dyadicV_sum_range]
        have hq0 : 0 ≤ dyadicQ n k := by dsimp [dyadicQ]; positivity
        have hq1 : dyadicQ n k ≤ 1 := by
          dsimp [dyadicQ]; rw [div_le_one (by positivity)]; exact_mod_cast hk
        exact monotoneOn_pSpinCovDeriv hβ ⟨hq0, hq1⟩ ⟨zero_le_one, le_rfl⟩ hq1
      calc |A z| ≤ |h| + |∑ r ∈ Finset.range k, parisiCDF ζ (dyadicQ n r) * dyadicV β n r *
            dyadicDrift β ζθ n r (dyadicXH β ζθ ζθ n h r z)| := abs_add_le _ _
        _ ≤ |h| + pSpinCovDeriv β 1 := by gcongr
    have hAsq : (A z) ^ 2 ≤ (|h| + pSpinCovDeriv β 1) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hA 2
    have h2 : (A z + B z) ^ 2 ≤ 2 * (A z) ^ 2 + 2 * (B z) ^ 2 := by
      nlinarith [sq_nonneg (A z - B z)]
    rw [heq]; linarith
  have hint_B2 : Integrable (fun z ↦ (B z) ^ 2) μ := by
    have heq : (fun z ↦ (B z) ^ 2) = fun z ↦ ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ n),
        (w i * w j) * (z i * z j) := by
      ext z; dsimp only [B]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_pi_coord_mul i j).const_mul _
  have hint_rhs : Integrable (fun z ↦ 2 * (|h| + pSpinCovDeriv β 1) ^ 2 + 2 * (B z) ^ 2) μ :=
    (integrable_const _).add (hint_B2.const_mul 2)
  have hmono := integral_mono (integrable_dyadicXH_sq hβ ζ ζθ n h hk) hint_rhs hpt
  rw [integral_add (integrable_const _) (hint_B2.const_mul 2), integral_const, probReal_univ,
    one_smul, integral_const_mul, show ∫ z, (B z) ^ 2 ∂μ = ∑ j : Fin (2 ^ n), (w j) ^ 2 from
      integral_pi_linear_sq w] at hmono
  have hw_sum : ∑ j : Fin (2 ^ n), (w j) ^ 2 ≤ pSpinCovDeriv β 1 := by
    have hterm (j : Fin (2 ^ n)) : (w j) ^ 2 ≤ dyadicV β n j.1 := by
      dsimp only [w]
      split_ifs
      · rw [Real.sq_sqrt (dyadicV_nonneg hβ j.2)]
      · rw [sq, mul_zero]; exact dyadicV_nonneg hβ j.2
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ dyadicV β n r), dyadicV_sum_range]
    simp [dyadicQ]
  nlinarith

lemma dyadicXH_convexComb {β : ℕ → ℝ} {ζ₀ ζ₁ : ParisiMeasure}
    {a b : ℝ≥0∞} (hab : a + b = 1) (n : ℕ) (h : ℝ) (k : ℕ) (z : Fin (2 ^ n) → ℝ) :
    let θ := b.toReal
    let ζθ := ProbabilityMeasure.convexComb hab ζ₀ ζ₁
    (1 - θ) * dyadicXH β ζ₀ ζθ n h k z + θ * dyadicXH β ζ₁ ζθ n h k z =
      dyadicXH β ζθ ζθ n h k z := by
  intro θ ζθ
  induction k with
  | zero => dsimp only [dyadicXH]; ring
  | succ k ih =>
    by_cases hk : k < 2 ^ n
    · simp only [dyadicXH, hk, ↓reduceDIte]
      have hcdf := parisiCDF_convexComb (ζ₀ := ζ₀) (ζ₁ := ζ₁) hab (dyadicQ n k)
      linear_combination ih -
        (dyadicV β n k * dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z)) * hcdf
    · simp only [dyadicXH, hk, ↓reduceDIte]; exact ih

lemma dyadicXH_update_of_le (β : ℕ → ℝ) (ζ ζθ : ParisiMeasure) (n : ℕ) (h : ℝ)
    {j : Fin (2 ^ n)} {k : ℕ} (hkj : k ≤ j.1) (z : Fin (2 ^ n) → ℝ) (t : ℝ) :
    dyadicXH β ζ ζθ n h k (Function.update z j t) = dyadicXH β ζ ζθ n h k z := by
  have hθ : ∀ m ≤ j.1,
      dyadicXH β ζθ ζθ n h m (Function.update z j t) = dyadicXH β ζθ ζθ n h m z := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ihm =>
      have hmlt : m < 2 ^ n := lt_of_lt_of_le (Nat.lt_of_succ_le hm) (Nat.le_of_lt j.2)
      have hne : (⟨m, hmlt⟩ : Fin (2 ^ n)) ≠ j := fun heq ↦ by
        have : m = j.1 := congrArg Fin.val heq
        omega
      simp only [dyadicXH, hmlt, ↓reduceDIte]
      rw [ihm (Nat.le_of_lt hm), Function.update_of_ne hne]
  induction k with
  | zero => rfl
  | succ k ih =>
    have hklt : k < 2 ^ n := lt_of_lt_of_le (Nat.lt_of_succ_le hkj) (Nat.le_of_lt j.2)
    have hne : (⟨k, hklt⟩ : Fin (2 ^ n)) ≠ j := fun heq ↦ by
      have : k = j.1 := congrArg Fin.val heq
      omega
    simp only [dyadicXH, hklt, ↓reduceDIte]
    rw [ih (Nat.le_of_lt hkj), hθ k (Nat.le_of_lt hkj), Function.update_of_ne hne]

lemma dyadicXH_update_succ (β : ℕ → ℝ) (ζ ζθ : ParisiMeasure) (n : ℕ) (h : ℝ)
    (j : Fin (2 ^ n)) (z : Fin (2 ^ n) → ℝ) (t : ℝ) :
    dyadicXH β ζ ζθ n h (j.1 + 1) (Function.update z j t) =
      dyadicXH β ζ ζθ n h j.1 z +
        parisiCDF ζ (dyadicQ n j.1) * dyadicV β n j.1 *
          dyadicDrift β ζθ n j.1 (dyadicXH β ζθ ζθ n h j.1 z) +
        t * Real.sqrt (dyadicV β n j.1) := by
  simp only [dyadicXH, j.2, ↓reduceDIte]
  rw [dyadicXH_update_of_le β ζ ζθ n h le_rfl z t,
    dyadicXH_update_of_le β ζθ ζθ n h le_rfl z t,
    show (⟨j.1, j.2⟩ : Fin (2 ^ n)) = j from Fin.eta j j.2, Function.update_self]

lemma cameronMartin_dyadic_step {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {ζ₀ ζ₁ : ParisiMeasure} {a b : ℝ≥0∞} (hab : a + b = 1) (n : ℕ) (h : ℝ)
    (hv_bd : ∀ k < 2 ^ n, dyadicV β n k ≤ 1 / 4) {k : ℕ} (hk : k < 2 ^ n) :
    let θ := b.toReal
    let ζθ := ProbabilityMeasure.convexComb hab ζ₀ ζ₁
    let μ := Measure.pi fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1
    (∫ z, ((1 - θ) * dyadicF β ζ₀ n (k + 1) (dyadicXH β ζ₀ ζθ n h (k + 1) z) +
        θ * dyadicF β ζ₁ n (k + 1) (dyadicXH β ζ₁ ζθ n h (k + 1) z) -
        dyadicF β ζθ n (k + 1) (dyadicXH β ζθ ζθ n h (k + 1) z)) ∂μ) -
      parisiCMUpperConst * (dyadicV β n k) ^ 2 ≤
    ∫ z, ((1 - θ) * dyadicF β ζ₀ n k (dyadicXH β ζ₀ ζθ n h k z) +
        θ * dyadicF β ζ₁ n k (dyadicXH β ζ₁ ζθ n h k z) -
        dyadicF β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ∂μ := by
  intro θ ζθ μ
  have hθ0 : 0 ≤ θ := ENNReal.toReal_nonneg
  have hθ1 : θ ≤ 1 := by
    have hb1 : b ≤ 1 := hab ▸ le_add_self
    simpa [θ] using ENNReal.toReal_mono ENNReal.one_ne_top hb1
  have hv_nn : 0 ≤ dyadicV β n k := dyadicV_nonneg hβ hk
  have hv14 : dyadicV β n k ≤ 1 / 4 := hv_bd k hk
  let j : Fin (2 ^ n) := ⟨k, hk⟩
  have hj_val : j.1 = k := rfl
  have h_lb (ζ : ParisiMeasure) :
      (∫ z, dyadicF β ζ n (k + 1) (dyadicXH β ζ ζθ n h (k + 1) z) ∂μ) -
        (1 / 2 : ℝ) * dyadicV β n k *
          ∫ z, parisiCDF ζ (dyadicQ n k) *
            (dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ^ 2 ∂μ ≤
      ∫ z, dyadicF β ζ n k (dyadicXH β ζ ζθ n h k z) ∂μ := by
    have hpt (z : Fin (2 ^ n) → ℝ) :
        (∫ t : ℝ, dyadicF β ζ n (k + 1)
            (dyadicXH β ζ ζθ n h (k + 1) (Function.update z j t)) ∂gaussianReal 0 1) -
          (1 / 2 : ℝ) * dyadicV β n k * (parisiCDF ζ (dyadicQ n k) *
            (dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ^ 2) ≤
          dyadicF β ζ n k (dyadicXH β ζ ζθ n h k z) := by
      have heq_f : dyadicF β ζ n k (dyadicXH β ζ ζθ n h k z) =
          parisiStepOp (parisiCDF ζ (dyadicQ n k)) (dyadicV β n k) (dyadicF β ζ n (k + 1))
            (dyadicXH β ζ ζθ n h k z) := by
        rw [dyadicF_step β ζ n hk]
      have hcm := parisiStepOp_cameronMartin_lb (parisiCDF_nonneg ζ (dyadicQ n k)) hv_nn
        (parisiStepReg_dyadicF ζ β n (k + 1)).lip
        (dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z)) (dyadicXH β ζ ζθ n h k z)
      have hint_eq : (∫ t : ℝ, dyadicF β ζ n (k + 1)
            (dyadicXH β ζ ζθ n h (k + 1) (Function.update z j t)) ∂gaussianReal 0 1) =
          ∫ t : ℝ, dyadicF β ζ n (k + 1) (dyadicXH β ζ ζθ n h k z +
            parisiCDF ζ (dyadicQ n k) * dyadicV β n k *
              dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z) +
            t * Real.sqrt (dyadicV β n k)) ∂gaussianReal 0 1 := by
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only; congr 1
        exact (hj_val ▸ dyadicXH_update_succ β ζ ζθ n h j z t)
      rw [heq_f, hint_eq]
      linarith
    have hint1 : Integrable (fun z ↦ ∫ t : ℝ, dyadicF β ζ n (k + 1)
        (dyadicXH β ζ ζθ n h (k + 1) (Function.update z j t)) ∂gaussianReal 0 1) μ := by
      have hm := (TauCeti.measurePreserving_update_prod_pi
        (fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1) j).integrable_comp_of_integrable
        (integrable_dyadicF_comp_XH (k := k + 1) (m := k + 1) hβ ζ ζθ n h
          (Nat.succ_le_of_lt hk))
      exact hm.integral_prod_left
    have hint2 : Integrable (fun z ↦ parisiCDF ζ (dyadicQ n k) *
        (dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ^ 2) μ := by
      refine (integrable_const (1 : ℝ)).mono'
        (continuous_const.mul
          (((parisiStepReg_dyadicF ζθ β n (k + 1)).differentiable_deriv.continuous.comp
            (continuous_dyadicXH β ζθ ζθ n h k)).pow 2)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (parisiCDF_nonneg _ _),
        abs_of_nonneg (sq_nonneg _)]
      have hsq : (dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ^ 2 ≤ 1 :=
        (sq_le_one_iff_abs_le_one _).mpr ((parisiStepReg_dyadicF ζθ β n (k + 1)).abs_deriv_le _)
      calc parisiCDF ζ (dyadicQ n k) *
            (dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ^ 2
          ≤ 1 * 1 := mul_le_mul (parisiCDF_le_one _ _) hsq (sq_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hmono := integral_mono (hint1.sub (hint2.const_mul _))
      (integrable_dyadicF_comp_XH (k := k) (m := k) hβ ζ ζθ n h (Nat.le_of_lt hk)) hpt
    simp only [Pi.sub_apply] at hmono
    have hsub := integral_sub hint1 (hint2.const_mul ((1 / 2 : ℝ) * dyadicV β n k))
    have hupd := TauCeti.integral_integral_update_pi
      (fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1) j
      (integrable_dyadicF_comp_XH (k := k + 1) (m := k + 1) hβ ζ ζθ n h (Nat.succ_le_of_lt hk))
    rw [hsub, integral_const_mul, hupd] at hmono
    exact hmono
  have h_ub : (∫ z, dyadicF β ζθ n k (dyadicXH β ζθ ζθ n h k z) ∂μ) -
      parisiCMUpperConst * (dyadicV β n k) ^ 2 ≤
      (∫ z, dyadicF β ζθ n (k + 1) (dyadicXH β ζθ ζθ n h (k + 1) z) ∂μ) -
        (1 / 2 : ℝ) * dyadicV β n k *
          ∫ z, parisiCDF ζθ (dyadicQ n k) *
            (dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ^ 2 ∂μ := by
    have hpt (z : Fin (2 ^ n) → ℝ) :
        dyadicF β ζθ n k (dyadicXH β ζθ ζθ n h k z) -
          parisiCMUpperConst * (dyadicV β n k) ^ 2 ≤
        (∫ t : ℝ, dyadicF β ζθ n (k + 1)
            (dyadicXH β ζθ ζθ n h (k + 1) (Function.update z j t)) ∂gaussianReal 0 1) -
          (1 / 2 : ℝ) * dyadicV β n k * (parisiCDF ζθ (dyadicQ n k) *
            (dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ^ 2) := by
      have heq_f : dyadicF β ζθ n k (dyadicXH β ζθ ζθ n h k z) =
          parisiStepOp (parisiCDF ζθ (dyadicQ n k)) (dyadicV β n k) (dyadicF β ζθ n (k + 1))
            (dyadicXH β ζθ ζθ n h k z) := by
        rw [dyadicF_step β ζθ n hk]
      have hcm := parisiStepOp_cameronMartin_ub (parisiCDF_nonneg ζθ (dyadicQ n k))
        (parisiCDF_le_one ζθ (dyadicQ n k)) hv_nn hv14
        (parisiStepReg_dyadicF ζθ β n (k + 1)) (dyadicXH β ζθ ζθ n h k z)
      have hint_eq : (∫ t : ℝ, dyadicF β ζθ n (k + 1)
            (dyadicXH β ζθ ζθ n h (k + 1) (Function.update z j t)) ∂gaussianReal 0 1) =
          ∫ t : ℝ, dyadicF β ζθ n (k + 1) (dyadicXH β ζθ ζθ n h k z +
            parisiCDF ζθ (dyadicQ n k) * dyadicV β n k *
              dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z) +
            t * Real.sqrt (dyadicV β n k)) ∂gaussianReal 0 1 := by
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only; congr 1
        exact (hj_val ▸ dyadicXH_update_succ β ζθ ζθ n h j z t)
      dsimp only [dyadicDrift] at hcm hint_eq ⊢
      rw [heq_f, hint_eq]
      linarith
    have hint1 : Integrable (fun z ↦ ∫ t : ℝ, dyadicF β ζθ n (k + 1)
        (dyadicXH β ζθ ζθ n h (k + 1) (Function.update z j t)) ∂gaussianReal 0 1) μ := by
      have hm := (TauCeti.measurePreserving_update_prod_pi
        (fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1) j).integrable_comp_of_integrable
        (integrable_dyadicF_comp_XH (k := k + 1) (m := k + 1) hβ ζθ ζθ n h
          (Nat.succ_le_of_lt hk))
      exact hm.integral_prod_left
    have hint2 : Integrable (fun z ↦ parisiCDF ζθ (dyadicQ n k) *
        (dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ^ 2) μ := by
      refine (integrable_const (1 : ℝ)).mono'
        (continuous_const.mul
          (((parisiStepReg_dyadicF ζθ β n (k + 1)).differentiable_deriv.continuous.comp
            (continuous_dyadicXH β ζθ ζθ n h k)).pow 2)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (parisiCDF_nonneg _ _),
        abs_of_nonneg (sq_nonneg _)]
      have hsq : (dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ^ 2 ≤ 1 :=
        (sq_le_one_iff_abs_le_one _).mpr ((parisiStepReg_dyadicF ζθ β n (k + 1)).abs_deriv_le _)
      calc parisiCDF ζθ (dyadicQ n k) *
            (dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ^ 2
          ≤ 1 * 1 := mul_le_mul (parisiCDF_le_one _ _) hsq (sq_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hiF := integrable_dyadicF_comp_XH (k := k) (m := k) hβ ζθ ζθ n h (Nat.le_of_lt hk)
    have hmono := integral_mono
      (hiF.sub (integrable_const (parisiCMUpperConst * (dyadicV β n k) ^ 2)))
      (hint1.sub (hint2.const_mul _)) hpt
    simp only [Pi.sub_apply] at hmono
    have hsub1 := integral_sub hiF (integrable_const (parisiCMUpperConst * (dyadicV β n k) ^ 2))
    have hsub2 := integral_sub hint1 (hint2.const_mul ((1 / 2 : ℝ) * dyadicV β n k))
    have hupd := TauCeti.integral_integral_update_pi
      (fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1) j
      (integrable_dyadicF_comp_XH (k := k + 1) (m := k + 1) hβ ζθ ζθ n h
        (Nat.succ_le_of_lt hk))
    rw [hsub1, integral_const, probReal_univ, one_smul, hsub2, integral_const_mul, hupd] at hmono
    exact hmono
  have hcomb_drift : (1 - θ) * (∫ z, parisiCDF ζ₀ (dyadicQ n k) *
          (dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ^ 2 ∂μ) +
        θ * (∫ z, parisiCDF ζ₁ (dyadicQ n k) *
          (dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ^ 2 ∂μ) =
      ∫ z, parisiCDF ζθ (dyadicQ n k) *
        (dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ^ 2 ∂μ := by
    have hlin : (fun z ↦ (1 - θ) * (parisiCDF ζ₀ (dyadicQ n k) *
          (dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ^ 2) +
        θ * (parisiCDF ζ₁ (dyadicQ n k) *
          (dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ^ 2)) =
        fun z ↦ parisiCDF ζθ (dyadicQ n k) *
          (dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ^ 2 := by
      ext z
      have hcdf := parisiCDF_convexComb (ζ₀ := ζ₀) (ζ₁ := ζ₁) hab (dyadicQ n k)
      linear_combination -(dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ^ 2 * hcdf
    have hi (ζ : ParisiMeasure) : Integrable (fun z ↦ parisiCDF ζ (dyadicQ n k) *
        (dyadicDrift β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ^ 2) μ := by
      refine (integrable_const (1 : ℝ)).mono'
        (continuous_const.mul
          (((parisiStepReg_dyadicF ζθ β n (k + 1)).differentiable_deriv.continuous.comp
            (continuous_dyadicXH β ζθ ζθ n h k)).pow 2)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (parisiCDF_nonneg _ _),
        abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul (parisiCDF_le_one _ _) ((sq_le_one_iff_abs_le_one _).mpr
        ((parisiStepReg_dyadicF ζθ β n (k + 1)).abs_deriv_le _))
        (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi ζ₀).const_mul _)
      ((hi ζ₁).const_mul _), hlin]
  have hsplit_lhs : ∫ z,
        ((1 - θ) * dyadicF β ζ₀ n (k + 1) (dyadicXH β ζ₀ ζθ n h (k + 1) z) +
          θ * dyadicF β ζ₁ n (k + 1) (dyadicXH β ζ₁ ζθ n h (k + 1) z) -
          dyadicF β ζθ n (k + 1) (dyadicXH β ζθ ζθ n h (k + 1) z)) ∂μ =
      (1 - θ) * (∫ z, dyadicF β ζ₀ n (k + 1) (dyadicXH β ζ₀ ζθ n h (k + 1) z) ∂μ) +
        θ * (∫ z, dyadicF β ζ₁ n (k + 1) (dyadicXH β ζ₁ ζθ n h (k + 1) z) ∂μ) -
        ∫ z, dyadicF β ζθ n (k + 1) (dyadicXH β ζθ ζθ n h (k + 1) z) ∂μ := by
    have hi₀ := integrable_dyadicF_comp_XH (k := k + 1) (m := k + 1) hβ ζ₀ ζθ n h
      (Nat.succ_le_of_lt hk)
    have hi₁ := integrable_dyadicF_comp_XH (k := k + 1) (m := k + 1) hβ ζ₁ ζθ n h
      (Nat.succ_le_of_lt hk)
    have hiθ := integrable_dyadicF_comp_XH (k := k + 1) (m := k + 1) hβ ζθ ζθ n h
      (Nat.succ_le_of_lt hk)
    have h1 := integral_sub ((hi₀.const_mul (1 - θ)).add (hi₁.const_mul θ)) hiθ
    have h2 := integral_add (hi₀.const_mul (1 - θ)) (hi₁.const_mul θ)
    simp only [Pi.add_apply] at h1 h2
    rw [h1, h2, integral_const_mul, integral_const_mul]
  have hsplit_rhs : ∫ z, ((1 - θ) * dyadicF β ζ₀ n k (dyadicXH β ζ₀ ζθ n h k z) +
        θ * dyadicF β ζ₁ n k (dyadicXH β ζ₁ ζθ n h k z) -
        dyadicF β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ∂μ =
      (1 - θ) * (∫ z, dyadicF β ζ₀ n k (dyadicXH β ζ₀ ζθ n h k z) ∂μ) +
        θ * (∫ z, dyadicF β ζ₁ n k (dyadicXH β ζ₁ ζθ n h k z) ∂μ) -
        ∫ z, dyadicF β ζθ n k (dyadicXH β ζθ ζθ n h k z) ∂μ := by
    have hi₀ := integrable_dyadicF_comp_XH (k := k) (m := k) hβ ζ₀ ζθ n h (Nat.le_of_lt hk)
    have hi₁ := integrable_dyadicF_comp_XH (k := k) (m := k) hβ ζ₁ ζθ n h (Nat.le_of_lt hk)
    have hiθ := integrable_dyadicF_comp_XH (k := k) (m := k) hβ ζθ ζθ n h (Nat.le_of_lt hk)
    have h1 := integral_sub ((hi₀.const_mul (1 - θ)).add (hi₁.const_mul θ)) hiθ
    have h2 := integral_add (hi₀.const_mul (1 - θ)) (hi₁.const_mul θ)
    simp only [Pi.add_apply] at h1 h2
    rw [h1, h2, integral_const_mul, integral_const_mul]
  rw [hsplit_lhs, hsplit_rhs]
  have h0_scaled := mul_le_mul_of_nonneg_left (h_lb ζ₀) (by linarith : 0 ≤ 1 - θ)
  have h1_scaled := mul_le_mul_of_nonneg_left (h_lb ζ₁) hθ0
  have h01 := add_le_add h0_scaled h1_scaled
  linear_combination h01 + h_ub + (1 / 2 * dyadicV β n k) * hcomb_drift

lemma cameronMartin_dyadic_gap_lb {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {ζ₀ ζ₁ : ParisiMeasure} {a b : ℝ≥0∞} (hab : a + b = 1) (n : ℕ) (h : ℝ)
    (hv_bd : ∀ k < 2 ^ n, dyadicV β n k ≤ 1 / 4) :
    let θ := b.toReal
    let ζθ := ProbabilityMeasure.convexComb hab ζ₀ ζ₁
    let μ := Measure.pi fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1
    (∫ z, ((1 - θ) * parisiTerminal (dyadicXH β ζ₀ ζθ n h (2 ^ n) z) +
        θ * parisiTerminal (dyadicXH β ζ₁ ζθ n h (2 ^ n) z) -
        parisiTerminal (dyadicXH β ζθ ζθ n h (2 ^ n) z)) ∂μ) -
      parisiCMUpperConst * ∑ k ∈ Finset.range (2 ^ n), (dyadicV β n k) ^ 2 ≤
    (1 - θ) * parisiDyadicInit β ζ₀ n h + θ * parisiDyadicInit β ζ₁ n h -
      parisiDyadicInit β ζθ n h := by
  intro θ ζθ μ
  let gap (k : ℕ) : ℝ := ∫ z,
      ((1 - θ) * dyadicF β ζ₀ n k (dyadicXH β ζ₀ ζθ n h k z) +
        θ * dyadicF β ζ₁ n k (dyadicXH β ζ₁ ζθ n h k z) -
        dyadicF β ζθ n k (dyadicXH β ζθ ζθ n h k z)) ∂μ
  have htel (k : ℕ) (hk : k ≤ 2 ^ n) :
      gap k - parisiCMUpperConst * ∑ r ∈ Finset.range k, (dyadicV β n r) ^ 2 ≤ gap 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := cameronMartin_dyadic_step (ζ₀ := ζ₀) (ζ₁ := ζ₁) hβ hab n h hv_bd hk
      have hih := ih (Nat.le_of_lt hk)
      rw [Finset.sum_range_succ, mul_add]
      change gap (k + 1) - parisiCMUpperConst * (dyadicV β n k) ^ 2 ≤ gap k at hstep
      linarith
  have hfin := htel (2 ^ n) le_rfl
  have hgap0 : gap 0 = (1 - θ) * parisiDyadicInit β ζ₀ n h +
      θ * parisiDyadicInit β ζ₁ n h - parisiDyadicInit β ζθ n h := by
    dsimp only [gap]
    simp only [dyadicF_zero, dyadicXH, integral_const, probReal_univ, one_smul]
  have hgapTop : gap (2 ^ n) = ∫ z,
      ((1 - θ) * parisiTerminal (dyadicXH β ζ₀ ζθ n h (2 ^ n) z) +
        θ * parisiTerminal (dyadicXH β ζ₁ ζθ n h (2 ^ n) z) -
        parisiTerminal (dyadicXH β ζθ ζθ n h (2 ^ n) z)) ∂μ := by
    dsimp only [gap]; simp only [dyadicF_top]
  linarith

end DyadicForwardCoupling

end ProbabilityTheory

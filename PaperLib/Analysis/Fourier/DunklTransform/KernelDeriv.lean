/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.DunklTransform.DifferentialOp

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Derivative Estimates and Eigenfunction Property for the 1D Dunkl Kernel

Proves that the one-dimensional Dunkl kernel `Complex.dunklKernel1D k z ·` is smooth and satisfies
the eigenfunction equation
`dunklDiffOp k (Complex.dunklKernel1D k z ·) x = z * Complex.dunklKernel1D k z x`
for all `-1 / 2 ≤ k`, `z : ℂ`, and `x : ℝ`, and establishes uniform derivative bounds and
continuity for `iteratedDeriv n (fun y ↦ Complex.dunklKernel1D k (-Complex.I * y) x) ξ`.

## Main declarations

* `MeasureTheory.dunklDiffOp_dunklKernel1D`: eigenfunction identity
  `dunklDiffOp k (Complex.dunklKernel1D k z ·) x = z * Complex.dunklKernel1D k z x`.
* `MeasureTheory.contDiff_one_dunklKernel1D_right`: $C^1$ regularity of
  `y ↦ Complex.dunklKernel1D k z y`.
* `MeasureTheory.norm_iteratedDeriv_dunklKernel1D_right_le`,
  `MeasureTheory.norm_iteratedDeriv_dunklKernel1D_le`: uniform bounds `≤ ‖z‖ ^ n` and `≤ |x| ^ n`
  for iterated derivatives of the Dunkl kernel.
* `MeasureTheory.continuous_iteratedDeriv_dunklKernel1D`,
  `MeasureTheory.contDiff_iteratedDeriv_dunklKernel1D`: continuity and $C^1$ regularity of
  iterated kernel derivatives.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval NNReal Nat Real

namespace MeasureTheory

/-! ### 1. Kernel Derivatives and Eigenfunction Identity -/

private lemma integrableOn_Ioc_one_sub_sq_rpow {k : ℝ} (hk : -1 / 2 < k) :
    IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (k - 1 / 2)) (Set.Ioc (-1) 1) volume := by
  have h := (TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := k + 1 / 2)
    (by linarith)).congr_set_ae Ioo_ae_eq_Ioc.symm
  rwa [show k + 1 / 2 - 1 = k - 1 / 2 by ring] at h

private noncomputable def mehlerMomentIntegral (k : ℝ) (n : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  (Real.dunklMehlerConst k : ℂ) *
    ∫ t in (-1 : ℝ)..1,
      (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) * (z * (t : ℂ)) ^ n *
        Complex.exp (z * (x : ℂ) * (t : ℂ))

private lemma hasDerivAt_mehlerMomentIntegral {k : ℝ} (hk : -1 / 2 < k)
    (n : ℕ) (z : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ mehlerMomentIntegral k n z y)
      (mehlerMomentIntegral k (n + 1) z x) x := by
  have hw_ioc := integrableOn_Ioc_one_sub_sq_rpow hk
  have hw_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (k - 1 / 2)) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hw_ioc
  let F : ℝ → ℝ → ℂ := fun y t ↦
    (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) * (z * (t : ℂ)) ^ n *
      Complex.exp (z * (y : ℂ) * (t : ℂ))
  let F' : ℝ → ℝ → ℂ := fun y t ↦
    (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) * (z * (t : ℂ)) ^ (n + 1) *
      Complex.exp (z * (y : ℂ) * (t : ℂ))
  let M : ℝ := 2 * ‖z‖ ^ (n + 1) * Real.exp (‖z‖ * (|x| + 1))
  let bound : ℝ → ℝ := fun t ↦ M * (1 - t ^ 2) ^ (k - 1 / 2)
  have hcont_c : ∀ y : ℝ, Continuous fun t : ℝ ↦
      (z * (t : ℂ)) ^ n * Complex.exp (z * (y : ℂ) * (t : ℂ)) := fun y ↦
    ((continuous_const (y := z)).mul Complex.continuous_ofReal |>.pow n).mul
      (Complex.continuous_exp.comp
        ((continuous_const (y := z * (y : ℂ))).mul Complex.continuous_ofReal))
  have hcont_c' : Continuous fun t : ℝ ↦
      (z * (t : ℂ)) ^ (n + 1) * Complex.exp (z * (x : ℂ) * (t : ℂ)) :=
    ((continuous_const (y := z)).mul Complex.continuous_ofReal |>.pow (n + 1)).mul
      (Complex.continuous_exp.comp
        ((continuous_const (y := z * (x : ℂ))).mul Complex.continuous_ofReal))
  have h1 : AEStronglyMeasurable
      (fun t : ℝ ↦ (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ))
      (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((continuous_const.add continuous_id).aestronglyMeasurable.mul hw_ioc.aestronglyMeasurable)
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) (volume.restrict (Ι (-1 : ℝ) 1)) := by
    refine Eventually.of_forall fun y ↦ ?_
    rw [uIoc_of_le (by norm_num)]
    exact (h1.mul (hcont_c y).aestronglyMeasurable).congr
      (ae_of_all _ fun t ↦ by simp only [Pi.mul_apply]; dsimp only [F]; ring)
  have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict (Ι (-1 : ℝ) 1)) := by
    rw [uIoc_of_le (by norm_num)]
    exact (h1.mul hcont_c'.aestronglyMeasurable).congr
      (ae_of_all _ fun t ↦ by simp only [Pi.mul_apply]; dsimp only [F']; ring)
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι (-1 : ℝ) 1 → ∀ y ∈ Metric.ball x 1,
      ‖F' y t‖ ≤ bound t := by
    refine ae_of_all _ fun t ht y hy ↦ ?_
    rw [uIoc_of_le (by norm_num)] at ht
    have h1t : 0 ≤ (1 - t ^ 2) ^ (k - 1 / 2) := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    have h1pt : |1 + t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht_le : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
    have hy_le : |y| ≤ |x| + 1 := by
      have hdist : |y - x| < 1 := by simpa [Real.dist_eq] using hy
      have htri := abs_add_le (y - x) x
      rw [sub_add_cancel] at htri
      linarith
    have hexp_le : ‖Complex.exp (z * (y : ℂ) * (t : ℂ))‖ ≤ Real.exp (‖z‖ * (|x| + 1)) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      calc (z * (y : ℂ) * (t : ℂ)).re
          ≤ ‖z * (y : ℂ) * (t : ℂ)‖ := Complex.re_le_norm _
        _ = ‖z‖ * |y| * |t| := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖z‖ * (|x| + 1) * 1 := by gcongr
        _ = ‖z‖ * (|x| + 1) := mul_one _
    dsimp only [F', bound, M]
    rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1t]
    have hpow_le : (‖z‖ * |t|) ^ (n + 1) ≤ ‖z‖ ^ (n + 1) := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg t) ht_le)
    calc |1 + t| * (1 - t ^ 2) ^ (k - 1 / 2) * (‖z‖ * |t|) ^ (n + 1) *
          ‖Complex.exp (z * (y : ℂ) * (t : ℂ))‖
        ≤ 2 * (1 - t ^ 2) ^ (k - 1 / 2) * ‖z‖ ^ (n + 1) * Real.exp (‖z‖ * (|x| + 1)) := by
          gcongr
      _ = 2 * ‖z‖ ^ (n + 1) * Real.exp (‖z‖ * (|x| + 1)) * (1 - t ^ 2) ^ (k - 1 / 2) := by
          ring
  have hF_int : IntervalIntegrable (F x) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hFm : AEStronglyMeasurable (F x) (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
      (h1.mul (hcont_c x).aestronglyMeasurable).congr
        (ae_of_all _ fun t ↦ by simp only [Pi.mul_apply]; dsimp only [F]; ring)
    refine (hw_ioc.const_mul (2 * ‖z‖ ^ n * Real.exp (‖z‖ * |x|))).mono' hFm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1t : 0 ≤ (1 - t ^ 2) ^ (k - 1 / 2) := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    have h1pt : |1 + t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht_le : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
    have hexp_le : ‖Complex.exp (z * (x : ℂ) * (t : ℂ))‖ ≤ Real.exp (‖z‖ * |x|) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      calc (z * (x : ℂ) * (t : ℂ)).re
          ≤ ‖z * (x : ℂ) * (t : ℂ)‖ := Complex.re_le_norm _
        _ = ‖z‖ * |x| * |t| := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖z‖ * |x| * 1 := by gcongr
        _ = ‖z‖ * |x| := mul_one _
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1t]
    have hpow_le : (‖z‖ * |t|) ^ n ≤ ‖z‖ ^ n := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg t) ht_le)
    calc |1 + t| * (1 - t ^ 2) ^ (k - 1 / 2) * (‖z‖ * |t|) ^ n *
          ‖Complex.exp (z * (x : ℂ) * (t : ℂ))‖
        ≤ 2 * (1 - t ^ 2) ^ (k - 1 / 2) * ‖z‖ ^ n * Real.exp (‖z‖ * |x|) := by gcongr
      _ = 2 * ‖z‖ ^ n * Real.exp (‖z‖ * |x|) * (1 - t ^ 2) ^ (k - 1 / 2) := by ring
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι (-1 : ℝ) 1 → ∀ y ∈ Metric.ball x 1,
      HasDerivAt (fun u ↦ F u t) (F' y t) y := by
    refine ae_of_all _ fun t _ y _ ↦ ?_
    have hlin : HasDerivAt (fun u : ℝ ↦ z * (u : ℂ) * (t : ℂ)) (z * (t : ℂ)) y := by
      have h1' : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      simpa using ((h1'.const_mul z).mul_const (t : ℂ))
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (z * (u : ℂ) * (t : ℂ)))
        (Complex.exp (z * (y : ℂ) * (t : ℂ)) * (z * (t : ℂ))) y :=
      (Complex.hasDerivAt_exp _).comp y hlin
    have hmul := hexp.const_mul
      ((((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) * (z * (t : ℂ)) ^ n)
    refine hmul.congr_deriv ?_
    dsimp only [F']
    rw [pow_succ]
    ring
  have hint := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x zero_lt_one) hF_meas hF_int hF'_meas h_bound
    (hw_int.const_mul M) h_diff).2
  simpa only [mehlerMomentIntegral] using hint.const_mul (Real.dunklMehlerConst k : ℂ)

private lemma dunklKernel1D_iteratedDeriv_eq_mehler {k : ℝ} (hk : -1 / 2 < k)
    (n : ℕ) (z : ℂ) :
    ContDiff ℝ (n : ℕ∞) (fun y : ℝ ↦ Complex.dunklKernel1D k z y) ∧
      ∀ x : ℝ, iteratedDeriv n (fun y : ℝ ↦ Complex.dunklKernel1D k z y) x =
        mehlerMomentIntegral k n z x := by
  have h_aux : ∀ m r : ℕ,
      ContDiff ℝ (m : ℕ∞) (fun y : ℝ ↦ mehlerMomentIntegral k r z y) ∧
      ∀ x : ℝ, iteratedDeriv m (fun y : ℝ ↦ mehlerMomentIntegral k r z y) x =
        mehlerMomentIntegral k (r + m) z x := by
    intro m
    induction m with
    | zero =>
      intro r
      refine ⟨contDiff_zero.mpr ?_, fun x ↦ by simp⟩
      exact continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_mehlerMomentIntegral hk r z x).continuousAt
    | succ m ih =>
      intro r
      obtain ⟨hcd, heq⟩ := ih (r + 1)
      have hderiv_fn : deriv (fun y : ℝ ↦ mehlerMomentIntegral k r z y) =
          fun y : ℝ ↦ mehlerMomentIntegral k (r + 1) z y := by
        ext y
        exact (hasDerivAt_mehlerMomentIntegral hk r z y).deriv
      have hdiff_fn : Differentiable ℝ (fun y : ℝ ↦ mehlerMomentIntegral k r z y) :=
        fun y ↦ (hasDerivAt_mehlerMomentIntegral hk r z y).differentiableAt
      refine ⟨contDiff_succ_iff_deriv.mpr
        ⟨hdiff_fn, fun h ↦ absurd h (WithTop.natCast_ne_top m), by rwa [hderiv_fn]⟩, fun x ↦ ?_⟩
      rw [iteratedDeriv_succ', hderiv_fn, heq x, add_assoc, add_comm 1 m]
  obtain ⟨hcd, heq⟩ := h_aux n 0
  have hfun : (fun y : ℝ ↦ Complex.dunklKernel1D k z y) =
      fun y : ℝ ↦ mehlerMomentIntegral k 0 z y := by
    ext y
    rw [Complex.dunklKernel1D_eq_mehlerIntegral hk z (y : ℂ)]
    simp [mehlerMomentIntegral]
  rw [hfun]
  exact ⟨hcd, fun x ↦ by simpa using heq x⟩

private lemma intervalIntegrable_ofReal {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ (f t : ℂ)) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (Complex.ofRealCLM.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf))

private lemma dunklMehlerConst_mul_integral_one_sub_sq {k : ℝ} (hk : -1 / 2 < k) :
    (Real.dunklMehlerConst k : ℂ) *
      ∫ t in (-1 : ℝ)..1, (((1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) = 1 := by
  have h0 := Complex.dunklKernel1D_eq_mehlerIntegral hk 0 0
  rw [Complex.dunklKernel1D_zero_left (by linarith)] at h0
  have hw_ioc := integrableOn_Ioc_one_sub_sq_rpow hk
  have hw_int : IntervalIntegrable (fun t : ℝ ↦ (((1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ))
      volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
      (Complex.ofRealCLM.integrable_comp hw_ioc)
  have htw_int : IntervalIntegrable (fun t : ℝ ↦ ((t * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ))
      volume (-1) 1 := by
    have htw_real :
        IntervalIntegrable (fun t : ℝ ↦ t * (1 - t ^ 2) ^ (k - 1 / 2)) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      refine hw_ioc.mono'
        (continuous_id.aestronglyMeasurable.mul hw_ioc.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
        (abs_le.mpr ⟨ht.1.le, ht.2⟩)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at htw_real ⊢
    exact Complex.ofRealCLM.integrable_comp htw_real
  have hsplit : ∫ t in (-1 : ℝ)..1,
      (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) * Complex.exp (0 * 0 * (t : ℂ)) =
      ∫ t in (-1 : ℝ)..1, (((1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) := by
    have hcongr : (fun t : ℝ ↦
        (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) * Complex.exp (0 * 0 * (t : ℂ))) =
        fun t : ℝ ↦ (((1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) +
          ((t * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) := by
      ext t
      simp only [zero_mul, Complex.exp_zero, mul_one]
      push_cast
      ring
    have hodd_fn : Function.Odd (fun t : ℝ ↦ ((t * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ)) := by
      intro t
      simp only [neg_sq, neg_mul, Complex.ofReal_neg]
    rw [hcongr, intervalIntegral.integral_add hw_int htw_int,
      intervalIntegral.integral_eq_zero_of_odd hodd_fn 1, add_zero]
  rw [hsplit] at h0
  exact h0.symm

/-- **Eigenfunction identity for `dunklDiffOp`**: for every `-1 / 2 ≤ k`, `z : ℂ`, and `x : ℝ`,
`dunklDiffOp k (fun t : ℝ ↦ Complex.dunklKernel1D k z t) x = z * Complex.dunklKernel1D k z x`. -/
theorem dunklDiffOp_dunklKernel1D (k : ℝ) (hk : -1 / 2 ≤ k) (z : ℂ) (x : ℝ) :
    dunklDiffOp k (fun t : ℝ ↦ Complex.dunklKernel1D k z t) x =
      z * Complex.dunklKernel1D k z x := by
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · have hfn : (fun t : ℝ ↦ Complex.dunklKernel1D (-1 / 2) z t) =
        fun t : ℝ ↦ Complex.exp (z * (t : ℂ)) :=
      funext fun t ↦ Complex.dunklKernel1D_neg_one_half z t
    have hderiv : ∀ y : ℝ, deriv (fun t : ℝ ↦ Complex.exp (z * (t : ℂ))) y =
        z * Complex.exp (z * (y : ℂ)) := fun y ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (z * (t : ℂ)))
          (Complex.exp (z * (y : ℂ)) * z) y :=
        (Complex.hasDerivAt_exp _).comp y (by simpa using Complex.ofRealCLM.hasDerivAt.const_mul z)
      rw [h1.deriv, mul_comm]
    rw [hfn]
    by_cases hx : x = 0
    · subst hx
      rw [dunklDiffOp_zero, hderiv 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      push_cast; norm_num
    · rw [dunklDiffOp_of_ne_zero (-1 / 2) _ hx, hderiv x,
        Complex.dunklKernel1D_neg_one_half z (x : ℂ)]
      have h0 : ((-1 / 2 : ℝ) + 1 / 2 : ℝ) = 0 := by norm_num
      rw [h0]; simp
  · by_cases hz : z = 0
    · subst hz
      have hfn : (fun t : ℝ ↦ Complex.dunklKernel1D k 0 t) = fun _ ↦ (1 : ℂ) :=
        funext fun t ↦ Complex.dunklKernel1D_zero_left (by linarith) (t : ℂ)
      rw [hfn, Complex.dunklKernel1D_zero_left (by linarith), zero_mul]
      by_cases hx : x = 0
      · subst hx; simp
      · simp [hx]
    · have hw_ioc := integrableOn_Ioc_one_sub_sq_rpow hk_lt
      have hw_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (k - 1 / 2)) volume (-1) 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hw_ioc
      have hderiv_eq : ∀ y : ℝ, deriv (fun t : ℝ ↦ Complex.dunklKernel1D k z t) y =
          mehlerMomentIntegral k 1 z y := fun y ↦
        (hasDerivAt_mehlerMomentIntegral hk_lt 0 z y).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ by
            rw [Complex.dunklKernel1D_eq_mehlerIntegral hk_lt z (u : ℂ)]
            simp [mehlerMomentIntegral]) |>.deriv
      by_cases hx : x = 0
      · subst hx
        rw [dunklDiffOp_zero, hderiv_eq 0, Complex.ofReal_zero,
          Complex.dunklKernel1D_zero_right (by linarith), mul_one]
        have htw_int : IntervalIntegrable (fun t : ℝ ↦ t * (1 - t ^ 2) ^ (k - 1 / 2))
            volume (-1) 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
          refine hw_ioc.mono'
            (continuous_id.aestronglyMeasurable.mul hw_ioc.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)]
          exact mul_le_of_le_one_left (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
            (abs_le.mpr ⟨ht.1.le, ht.2⟩)
        have ht2w_int : IntervalIntegrable
            (fun t : ℝ ↦ t ^ 2 * (1 - t ^ 2) ^ (k - 1 / 2)) volume (-1) 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
          refine hw_ioc.mono'
            ((continuous_pow 2).aestronglyMeasurable.mul hw_ioc.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht_le : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
          rw [Real.norm_eq_abs, abs_mul, abs_pow,
            abs_of_nonneg (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)]
          exact mul_le_of_le_one_left (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
            (pow_le_one₀ (abs_nonneg t) ht_le)
        have hibp_real :
            ∫ t in (-1 : ℝ)..1, t * (-(2 * k + 1) * t * (1 - t ^ 2) ^ (k - 1 / 2)) =
              -∫ t in (-1 : ℝ)..1, 1 * (1 - t ^ 2) ^ (k + 1 / 2) := by
          have hu : ContinuousOn (fun t : ℝ ↦ t) [[-1, 1]] := continuousOn_id
          have hv : ContinuousOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (k + 1 / 2)) [[-1, 1]] :=
            ((continuous_const.sub (continuous_pow 2)).rpow_const
              fun _ ↦ Or.inr (by linarith)).continuousOn
          have huu' : ∀ t ∈ Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1),
              HasDerivAt (fun s : ℝ ↦ s) 1 t := fun t _ ↦ hasDerivAt_id t
          have hvv' : ∀ t ∈ Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1),
              HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) ^ (k + 1 / 2))
                (-(2 * k + 1) * t * (1 - t ^ 2) ^ (k - 1 / 2)) t := by
            intro t ht
            rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at ht
            have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
            have hbase : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
              simpa using (hasDerivAt_pow 2 t).const_sub (1 : ℝ)
            have hrpow := (Real.hasDerivAt_rpow_const (Or.inl h1t.ne') (p := k + 1 / 2)).comp t
              hbase
            exact hrpow.congr_deriv (by
              rw [show k + 1 / 2 - 1 = k - 1 / 2 by ring]; ring)
          have hv' : IntervalIntegrable
              (fun t : ℝ ↦ -(2 * k + 1) * t * (1 - t ^ 2) ^ (k - 1 / 2)) volume (-1) 1 := by
            simpa [mul_assoc] using htw_int.const_mul (-(2 * k + 1))
          have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
            hu hv huu' hvv' intervalIntegrable_const hv'
          have hv1 : (1 - (1 : ℝ) ^ 2) ^ (k + 1 / 2) = 0 := by
            norm_num; exact Real.zero_rpow (by linarith)
          have hvm1 : (1 - (-1 : ℝ) ^ 2) ^ (k + 1 / 2) = 0 := by
            norm_num; exact Real.zero_rpow (by linarith)
          rw [hv1, hvm1, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
          exact hibp
        have hrel : (2 * (k + 1)) * ∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ (k - 1 / 2) =
            ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (k - 1 / 2) := by
          have h1 : ∫ t in (-1 : ℝ)..1, t * (-(2 * k + 1) * t * (1 - t ^ 2) ^ (k - 1 / 2)) =
              -(2 * k + 1) * ∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ (k - 1 / 2) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            ring
          have h2 : ∫ t in (-1 : ℝ)..1, 1 * (1 - t ^ 2) ^ (k + 1 / 2) =
              (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (k - 1 / 2)) -
                ∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ (k - 1 / 2) := by
            have hcongr2 :
                ∫ t in (-1 : ℝ)..1, 1 * (1 - t ^ 2) ^ (k + 1 / 2) =
                  ∫ t in (-1 : ℝ)..1,
                    ((1 - t ^ 2) ^ (k - 1 / 2) - t ^ 2 * (1 - t ^ 2) ^ (k - 1 / 2)) := by
              refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
              rw [uIoc_of_le (by norm_num)] at ht
              by_cases ht1 : t ^ 2 = 1
              · have h0a : (1 - t ^ 2) ^ (k + 1 / 2) = 0 := by
                  rw [ht1, sub_self]; exact Real.zero_rpow (by linarith)
                rw [one_mul, h0a, ht1, sub_self, one_mul, sub_self]
              · have hpos : 0 < 1 - t ^ 2 := lt_of_le_of_ne (by nlinarith [ht.1, ht.2])
                  (fun h ↦ ht1 (by linarith))
                rw [one_mul, show k + 1 / 2 = (1 : ℝ) + (k - 1 / 2) by ring,
                  Real.rpow_add hpos, Real.rpow_one]
                ring
            rw [hcongr2]
            exact intervalIntegral.integral_sub hw_int ht2w_int
          have hibp_eq :
              -(2 * k + 1) * ∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ (k - 1 / 2) =
                -((∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (k - 1 / 2)) -
                  ∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ (k - 1 / 2)) := by
            calc -(2 * k + 1) * ∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ (k - 1 / 2)
                = ∫ t in (-1 : ℝ)..1, t * (-(2 * k + 1) * t * (1 - t ^ 2) ^ (k - 1 / 2)) :=
                  h1.symm
              _ = -∫ t in (-1 : ℝ)..1, 1 * (1 - t ^ 2) ^ (k + 1 / 2) := hibp_real
              _ = -((∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (k - 1 / 2)) -
                    ∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ (k - 1 / 2)) := by rw [h2]
          linarith
        have hmeh1 : mehlerMomentIntegral k 1 z 0 =
            z * ((Real.dunklMehlerConst k : ℂ) *
              ((∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ)) := by
          have hcongr : (fun t : ℝ ↦
              (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) * (z * (t : ℂ)) ^ 1 *
                Complex.exp (z * ((0 : ℝ) : ℂ) * (t : ℂ))) =
              fun t : ℝ ↦ z * (((t * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) +
                ((t ^ 2 * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ)) := by
            ext t
            simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, pow_one]
            push_cast
            ring
          have hodd_t : Function.Odd (fun t : ℝ ↦ ((t * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ)) :=
            fun t ↦ by simp only [neg_sq, neg_mul, Complex.ofReal_neg]
          dsimp only [mehlerMomentIntegral]
          rw [hcongr, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add (intervalIntegrable_ofReal (by norm_num) htw_int)
              (intervalIntegrable_ofReal (by norm_num) ht2w_int),
            intervalIntegral.integral_eq_zero_of_odd hodd_t 1, zero_add,
            intervalIntegral.integral_ofReal]
          ring
        rw [hmeh1]
        have hrel_c : ((2 * (k + 1) : ℝ) : ℂ) *
            ((∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) =
            ((∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) := by
          exact_mod_cast hrel
        calc ((2 * (k + 1) : ℂ) *
              (z * ((Real.dunklMehlerConst k : ℂ) *
                ((∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ))))
            = z * ((Real.dunklMehlerConst k : ℂ) *
                (((2 * (k + 1) : ℝ) : ℂ) *
                  ((∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ))) := by
              push_cast; ring
          _ = z * ((Real.dunklMehlerConst k : ℂ) *
                ((∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ)) := by rw [hrel_c]
          _ = z * ((Real.dunklMehlerConst k : ℂ) *
                ∫ t in (-1 : ℝ)..1, (((1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ)) := by
              rw [intervalIntegral.integral_ofReal]
          _ = z * 1 := by rw [dunklMehlerConst_mul_integral_one_sub_sq hk_lt]
          _ = z := mul_one z
      · rw [dunklDiffOp_of_ne_zero k _ hx, hderiv_eq x]
        have hker_pos : Complex.dunklKernel1D k z (x : ℂ) = mehlerMomentIntegral k 0 z x := by
          rw [Complex.dunklKernel1D_eq_mehlerIntegral hk_lt z (x : ℂ)]
          simp [mehlerMomentIntegral]
        have hker_neg : Complex.dunklKernel1D k z ((-x : ℝ) : ℂ) =
            (Real.dunklMehlerConst k : ℂ) *
              ∫ t in (-1 : ℝ)..1,
                (((1 - t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) *
                  Complex.exp (z * (x : ℂ) * (t : ℂ)) := by
          rw [Complex.dunklKernel1D_eq_mehlerIntegral hk_lt z ((-x : ℝ) : ℂ)]
          congr 1
          have hneg := (intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
            (fun t : ℝ ↦ (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) *
              Complex.exp (z * ((-x : ℝ) : ℂ) * (t : ℂ)))).symm
          simp only [neg_neg] at hneg
          rw [hneg]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          simp only [Complex.ofReal_neg, neg_sq]
          ring_nf
        have h1_meas : AEStronglyMeasurable
            (fun t : ℝ ↦ (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ))
            (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable
            ((continuous_const.add continuous_id).aestronglyMeasurable.mul
              hw_ioc.aestronglyMeasurable)
        have hcexp : Continuous fun t : ℝ ↦ Complex.exp (z * (x : ℂ) * (t : ℂ)) :=
          Complex.continuous_exp.comp
            ((continuous_const (y := z * (x : ℂ))).mul Complex.continuous_ofReal)
        have hint_p : IntervalIntegrable
            (fun t : ℝ ↦ (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) *
              Complex.exp (z * (x : ℂ) * (t : ℂ))) volume (-1) 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
          refine (hw_ioc.const_mul (2 * Real.exp (‖z‖ * |x|))).mono'
            (h1_meas.mul hcexp.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have h1t : 0 ≤ (1 - t ^ 2) ^ (k - 1 / 2) :=
            Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
          have h1pt : |1 + t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have ht_le : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
          have hexp : ‖Complex.exp (z * (x : ℂ) * (t : ℂ))‖ ≤ Real.exp (‖z‖ * |x|) := by
            rw [Complex.norm_exp]
            refine Real.exp_le_exp.mpr ?_
            calc (z * (x : ℂ) * (t : ℂ)).re
                ≤ ‖z * (x : ℂ) * (t : ℂ)‖ := Complex.re_le_norm _
              _ = ‖z‖ * |x| * |t| := by
                  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              _ ≤ ‖z‖ * |x| * 1 := by gcongr
              _ = ‖z‖ * |x| := mul_one _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1t]
          calc |1 + t| * (1 - t ^ 2) ^ (k - 1 / 2) * ‖Complex.exp (z * (x : ℂ) * (t : ℂ))‖
              ≤ 2 * (1 - t ^ 2) ^ (k - 1 / 2) * Real.exp (‖z‖ * |x|) := by gcongr
            _ = 2 * Real.exp (‖z‖ * |x|) * (1 - t ^ 2) ^ (k - 1 / 2) := by ring
        have hint_m : IntervalIntegrable
            (fun t : ℝ ↦ (((1 - t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) *
              Complex.exp (z * (x : ℂ) * (t : ℂ))) volume (-1) 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
          have h1m_meas : AEStronglyMeasurable
              (fun t : ℝ ↦ (((1 - t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ))
              (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
            Complex.continuous_ofReal.comp_aestronglyMeasurable
              ((continuous_const.sub continuous_id).aestronglyMeasurable.mul
                hw_ioc.aestronglyMeasurable)
          refine (hw_ioc.const_mul (2 * Real.exp (‖z‖ * |x|))).mono'
            (h1m_meas.mul hcexp.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have h1t : 0 ≤ (1 - t ^ 2) ^ (k - 1 / 2) :=
            Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
          have h1mt : |1 - t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
          have ht_le : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
          have hexp : ‖Complex.exp (z * (x : ℂ) * (t : ℂ))‖ ≤ Real.exp (‖z‖ * |x|) := by
            rw [Complex.norm_exp]
            refine Real.exp_le_exp.mpr ?_
            calc (z * (x : ℂ) * (t : ℂ)).re
                ≤ ‖z * (x : ℂ) * (t : ℂ)‖ := Complex.re_le_norm _
              _ = ‖z‖ * |x| * |t| := by
                  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              _ ≤ ‖z‖ * |x| * 1 := by gcongr
              _ = ‖z‖ * |x| := mul_one _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1t]
          calc |1 - t| * (1 - t ^ 2) ^ (k - 1 / 2) * ‖Complex.exp (z * (x : ℂ) * (t : ℂ))‖
              ≤ 2 * (1 - t ^ 2) ^ (k - 1 / 2) * Real.exp (‖z‖ * |x|) := by gcongr
            _ = 2 * Real.exp (‖z‖ * |x|) * (1 - t ^ 2) ^ (k - 1 / 2) := by ring
        have hint_tp : IntervalIntegrable
            (fun t : ℝ ↦ (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) * (z * (t : ℂ)) ^ 1 *
              Complex.exp (z * (x : ℂ) * (t : ℂ))) volume (-1) 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
          have hct : Continuous fun t : ℝ ↦
              (z * (t : ℂ)) ^ 1 * Complex.exp (z * (x : ℂ) * (t : ℂ)) :=
            ((continuous_const.mul Complex.continuous_ofReal).pow 1).mul hcexp
          have hFm : AEStronglyMeasurable
              (fun t : ℝ ↦ (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) * (z * (t : ℂ)) ^ 1 *
                Complex.exp (z * (x : ℂ) * (t : ℂ)))
              (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
            (h1_meas.mul hct.aestronglyMeasurable).congr
              (ae_of_all _ fun t ↦ by simp only [Pi.mul_apply]; ring)
          refine (hw_ioc.const_mul (2 * ‖z‖ * Real.exp (‖z‖ * |x|))).mono' hFm ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have h1t : 0 ≤ (1 - t ^ 2) ^ (k - 1 / 2) :=
            Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
          have h1pt : |1 + t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have ht_le : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
          have hexp : ‖Complex.exp (z * (x : ℂ) * (t : ℂ))‖ ≤ Real.exp (‖z‖ * |x|) := by
            rw [Complex.norm_exp]
            refine Real.exp_le_exp.mpr ?_
            calc (z * (x : ℂ) * (t : ℂ)).re
                ≤ ‖z * (x : ℂ) * (t : ℂ)‖ := Complex.re_le_norm _
              _ = ‖z‖ * |x| * |t| := by
                  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              _ ≤ ‖z‖ * |x| * 1 := by gcongr
              _ = ‖z‖ * |x| := mul_one _
          rw [pow_one, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1t]
          calc |1 + t| * (1 - t ^ 2) ^ (k - 1 / 2) * (‖z‖ * |t|) *
                ‖Complex.exp (z * (x : ℂ) * (t : ℂ))‖
              ≤ 2 * (1 - t ^ 2) ^ (k - 1 / 2) * (‖z‖ * 1) * Real.exp (‖z‖ * |x|) := by gcongr
            _ = 2 * ‖z‖ * Real.exp (‖z‖ * |x|) * (1 - t ^ 2) ^ (k - 1 / 2) := by ring
        have hsub_kernel :
            Complex.dunklKernel1D k z (x : ℂ) - Complex.dunklKernel1D k z ((-x : ℝ) : ℂ) =
              (Real.dunklMehlerConst k : ℂ) *
                ∫ t in (-1 : ℝ)..1,
                  ((2 * t * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) *
                    Complex.exp (z * (x : ℂ) * (t : ℂ)) := by
          rw [hker_pos, hker_neg]
          dsimp only [mehlerMomentIntegral]
          simp only [pow_zero, mul_one]
          rw [← mul_sub, ← intervalIntegral.integral_sub hint_p hint_m]
          congr 1
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          push_cast
          ring
        have hdiff_mehler :
            z * Complex.dunklKernel1D k z (x : ℂ) - mehlerMomentIntegral k 1 z x =
              (Real.dunklMehlerConst k : ℂ) * z *
                ∫ t in (-1 : ℝ)..1,
                  (((1 - t ^ 2) ^ (k + 1 / 2) : ℝ) : ℂ) *
                    Complex.exp (z * (x : ℂ) * (t : ℂ)) := by
          rw [hker_pos]
          dsimp only [mehlerMomentIntegral]
          simp only [pow_zero, mul_one]
          rw [mul_left_comm z (Real.dunklMehlerConst k : ℂ), ← mul_sub,
            ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_sub (hint_p.const_mul z) hint_tp, mul_assoc]
          congr 1
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
          rw [uIoc_of_le (by norm_num)] at ht
          have hpos_le : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
          by_cases ht1 : 1 - t ^ 2 = 0
          · have ht1_sq : t ^ 2 = 1 := by linarith
            have ht_eq1 : t = 1 := by
              rcases sq_eq_one_iff.mp ht1_sq with h | h
              · exact h
              · exfalso; linarith [ht.1]
            subst ht_eq1
            simp only [one_pow, sub_self, one_add_one_eq_two]
            rw [Real.zero_rpow (by linarith : k + 1 / 2 ≠ 0), Complex.ofReal_zero]
            push_cast
            ring
          · have hpos : 0 < 1 - t ^ 2 := lt_of_le_of_ne hpos_le (Ne.symm ht1)
            rw [show k + 1 / 2 = (1 : ℝ) + (k - 1 / 2) by ring, Real.rpow_add hpos, Real.rpow_one]
            push_cast
            ring
        have hibp_c :
            ∫ t in (-1 : ℝ)..1,
              (((1 - t ^ 2) ^ (k + 1 / 2) : ℝ) : ℂ) * Complex.exp (z * (x : ℂ) * (t : ℂ)) =
              ((k + 1 / 2 : ℝ) : ℂ) / (z * (x : ℂ)) *
                ∫ t in (-1 : ℝ)..1,
                  ((2 * t * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) *
                    Complex.exp (z * (x : ℂ) * (t : ℂ)) := by
          let u : ℝ → ℂ := fun t ↦ (((1 - t ^ 2) ^ (k + 1 / 2) : ℝ) : ℂ)
          let u' : ℝ → ℂ := fun t ↦ -(((2 * k + 1) * t * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ)
          let v : ℝ → ℂ := fun t ↦ Complex.exp (z * (x : ℂ) * (t : ℂ)) / (z * (x : ℂ))
          let v' : ℝ → ℂ := fun t ↦ Complex.exp (z * (x : ℂ) * (t : ℂ))
          have hu : ContinuousOn u [[-1, 1]] :=
            (Complex.continuous_ofReal.comp
              ((continuous_const.sub (continuous_pow 2)).rpow_const
                fun _ ↦ Or.inr (by linarith))).continuousOn
          have hv : ContinuousOn v [[-1, 1]] := (hcexp.div_const (z * (x : ℂ))).continuousOn
          have huu' : ∀ t ∈ Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1), HasDerivAt u (u' t) t := by
            intro t ht
            rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at ht
            have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
            have hbase : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
              simpa using (hasDerivAt_pow 2 t).const_sub (1 : ℝ)
            have hrpow := (Real.hasDerivAt_rpow_const (Or.inl h1t.ne') (p := k + 1 / 2)).comp t
              hbase
            have hcomp := hrpow.ofReal_comp
            refine hcomp.congr_deriv ?_
            show (((k + 1 / 2) * (1 - t ^ 2) ^ (k + 1 / 2 - 1) * (-2 * t) : ℝ) : ℂ) = u' t
            dsimp only [u']
            rw [show k + 1 / 2 - 1 = k - 1 / 2 by ring]
            push_cast
            ring
          have hzx : z * (x : ℂ) ≠ 0 := mul_ne_zero hz (Complex.ofReal_ne_zero.mpr hx)
          have hvv' : ∀ t ∈ Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1), HasDerivAt v (v' t) t := by
            intro t _
            have hlin : HasDerivAt (fun s : ℝ ↦ z * (x : ℂ) * (s : ℂ)) (z * (x : ℂ)) t := by
              have h1' : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
              simpa using h1'.const_mul (z * (x : ℂ))
            have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (z * (x : ℂ) * (s : ℂ)))
                (Complex.exp (z * (x : ℂ) * (t : ℂ)) * (z * (x : ℂ))) t :=
              (Complex.hasDerivAt_exp _).comp t hlin
            exact (hexp.div_const (z * (x : ℂ))).congr_deriv
              (mul_div_cancel_right₀ (Complex.exp (z * (x : ℂ) * (t : ℂ))) hzx)
          have hu' : IntervalIntegrable u' volume (-1) 1 := by
            have htw_int : IntervalIntegrable (fun t : ℝ ↦ t * (1 - t ^ 2) ^ (k - 1 / 2))
                volume (-1) 1 := by
              rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
              refine hw_ioc.mono'
                (continuous_id.aestronglyMeasurable.mul hw_ioc.aestronglyMeasurable) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)]
              exact mul_le_of_le_one_left (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
                (abs_le.mpr ⟨ht.1.le, ht.2⟩)
            have h1' : IntervalIntegrable
                (fun t : ℝ ↦ -((2 * k + 1) * (t * (1 - t ^ 2) ^ (k - 1 / 2)))) volume (-1) 1 :=
              (htw_int.const_mul (2 * k + 1)).neg
            refine (intervalIntegrable_ofReal (by norm_num) h1').congr_ae
              (ae_of_all _ fun t ↦ ?_)
            dsimp only [u']
            push_cast
            ring
          have hv' : IntervalIntegrable v' volume (-1) 1 := hcexp.intervalIntegrable (-1) 1
          have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
            hu hv huu' hvv' hu' hv'
          have hu1 : u 1 = 0 := by
            dsimp only [u]; norm_num; exact Real.zero_rpow (by linarith)
          have hum1 : u (-1) = 0 := by
            dsimp only [u]; norm_num; exact Real.zero_rpow (by linarith)
          rw [hu1, hum1, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
          change ∫ t in (-1 : ℝ)..1, u t * v' t = _
          rw [hibp, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          dsimp only [u', v]
          push_cast
          field_simp [hzx]
        have hquot_eq : ((k + 1 / 2 : ℝ) : ℂ) *
            ((Complex.dunklKernel1D k z (x : ℂ) - Complex.dunklKernel1D k z ((-x : ℝ) : ℂ)) /
              (x : ℂ)) =
            z * Complex.dunklKernel1D k z (x : ℂ) - mehlerMomentIntegral k 1 z x := by
          rw [hsub_kernel, hdiff_mehler, hibp_c]
          have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
          field_simp [hz, hxc]
        calc mehlerMomentIntegral k 1 z x +
              ((k + 1 / 2 : ℝ) : ℂ) *
                ((Complex.dunklKernel1D k z (x : ℂ) - Complex.dunklKernel1D k z ((-x : ℝ) : ℂ)) /
                  (x : ℂ))
            = mehlerMomentIntegral k 1 z x +
                (z * Complex.dunklKernel1D k z (x : ℂ) - mehlerMomentIntegral k 1 z x) := by
              rw [hquot_eq]
          _ = z * Complex.dunklKernel1D k z (x : ℂ) := add_sub_cancel _ _

/-! ### 2. Intertwining of `dunklDiffOp` with `dunklIntegral1D` -/

/-- $C^1$ regularity of `y ↦ Complex.dunklKernel1D k z y` for `-1 / 2 ≤ k`. -/
theorem contDiff_one_dunklKernel1D_right (k : ℝ) (hk : -1 / 2 ≤ k) (z : ℂ) :
    ContDiff ℝ 1 (fun y : ℝ ↦ Complex.dunklKernel1D k z y) := by
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · have hfn : (fun y : ℝ ↦ Complex.dunklKernel1D (-1 / 2) z y) =
        fun y : ℝ ↦ Complex.exp (z * (y : ℂ)) :=
      funext fun y ↦ Complex.dunklKernel1D_neg_one_half z y
    rw [hfn]
    have hcd_lin : ContDiff ℝ 1 (fun y : ℝ ↦ z * (y : ℂ)) :=
      contDiff_const.mul Complex.ofRealCLM.contDiff
    exact hcd_lin.cexp
  · exact (dunklKernel1D_iteratedDeriv_eq_mehler hk_lt 1 z).1

/-- Uniform bound on iterated derivatives of `y ↦ Complex.dunklKernel1D k z y` along the
imaginary axis. -/
theorem norm_iteratedDeriv_dunklKernel1D_right_le {k : ℝ} (hk : -1 / 2 ≤ k)
    (n : ℕ) (z : ℂ) (hz_re : z.re = 0) (x : ℝ) :
    ‖iteratedDeriv n (fun y : ℝ ↦ Complex.dunklKernel1D k z y) x‖ ≤ ‖z‖ ^ n := by
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · have hfn : (fun y : ℝ ↦ Complex.dunklKernel1D (-1 / 2) z y) =
        fun y : ℝ ↦ Complex.exp (z * (y : ℂ)) :=
      funext fun y ↦ Complex.dunklKernel1D_neg_one_half z y
    have hiter : ∀ m : ℕ, ∀ y : ℝ,
        iteratedDeriv m (fun u : ℝ ↦ Complex.exp (z * (u : ℂ))) y =
          z ^ m * Complex.exp (z * (y : ℂ)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro y
        have hev : iteratedDeriv m (fun u : ℝ ↦ Complex.exp (z * (u : ℂ))) =
            fun u : ℝ ↦ z ^ m * Complex.exp (z * (u : ℂ)) := funext ih
        rw [iteratedDeriv_succ, hev]
        have h1 : HasDerivAt (fun u : ℝ ↦ z ^ m * Complex.exp (z * (u : ℂ)))
            (z ^ (m + 1) * Complex.exp (z * (y : ℂ))) y := by
          have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (z * (u : ℂ)))
              (Complex.exp (z * (y : ℂ)) * z) y :=
            (Complex.hasDerivAt_exp _).comp y
              (by simpa using Complex.ofRealCLM.hasDerivAt.const_mul z)
          convert hexp.const_mul (z ^ m) using 1
          rw [pow_succ]; ring
        exact h1.deriv
    rw [hfn, hiter n x, norm_mul, norm_pow, Complex.norm_exp]
    have hre0 : (z * (x : ℂ)).re = 0 := by simp [Complex.mul_re, hz_re]
    rw [hre0, Real.exp_zero, mul_one]
  · rw [(dunklKernel1D_iteratedDeriv_eq_mehler hk_lt n z).2 x]
    dsimp only [mehlerMomentIntegral]
    have hmc_nn : 0 ≤ Real.dunklMehlerConst k := (Real.dunklMehlerConst_pos hk_lt).le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hmc_nn]
    have hw_ioc := integrableOn_Ioc_one_sub_sq_rpow hk_lt
    have h1_meas : AEStronglyMeasurable
        (fun t : ℝ ↦ (1 + t) * (1 - t ^ 2) ^ (k - 1 / 2))
        (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
      (continuous_const.add continuous_id).aestronglyMeasurable.mul hw_ioc.aestronglyMeasurable
    have h1pw_int : IntervalIntegrable
        (fun t : ℝ ↦ ‖z‖ ^ n * ((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2))) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      refine (hw_ioc.const_mul (2 * ‖z‖ ^ n)).mono'
        (aestronglyMeasurable_const.mul h1_meas) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h1t : 0 ≤ (1 - t ^ 2) ^ (k - 1 / 2) := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
      have h1pt : |1 + t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg h1t]
      calc ‖z‖ ^ n * (|1 + t| * (1 - t ^ 2) ^ (k - 1 / 2))
          ≤ ‖z‖ ^ n * (2 * (1 - t ^ 2) ^ (k - 1 / 2)) := by gcongr
        _ = 2 * ‖z‖ ^ n * (1 - t ^ 2) ^ (k - 1 / 2) := by ring
    have hint_le : ‖∫ t in (-1 : ℝ)..1,
        (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) * (z * (t : ℂ)) ^ n *
          Complex.exp (z * (x : ℂ) * (t : ℂ))‖ ≤
        ∫ t in (-1 : ℝ)..1, ‖z‖ ^ n * ((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ h1pw_int
      have hae : ∀ᵐ t ∂volume, t ∈ Set.Ioc (-1 : ℝ) 1 →
          ‖(((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) * (z * (t : ℂ)) ^ n *
            Complex.exp (z * (x : ℂ) * (t : ℂ))‖ ≤
            ‖z‖ ^ n * ((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2)) := by
        refine ae_of_all _ fun t ht ↦ ?_
        have h1t : 0 ≤ (1 - t ^ 2) ^ (k - 1 / 2) := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
        have h1pt : 0 ≤ 1 + t := by linarith [ht.1]
        have ht_le : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
        have hexp1 : ‖Complex.exp (z * (x : ℂ) * (t : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]
          have hre : (z * (x : ℂ) * (t : ℂ)).re = 0 := by simp [Complex.mul_re, hz_re]
          rw [hre, Real.exp_zero]
        rw [norm_mul, norm_mul, hexp1, mul_one, norm_pow, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg h1pt, abs_of_nonneg h1t]
        have hpow_le : (‖z‖ * |t|) ^ n ≤ ‖z‖ ^ n := by
          rw [mul_pow]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg t) ht_le)
        calc (1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) * (‖z‖ * |t|) ^ n
            ≤ (1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) * ‖z‖ ^ n := by gcongr
          _ = ‖z‖ ^ n * ((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2)) := by ring
      simpa [ae_restrict_iff' measurableSet_Ioc] using hae
    have hnorm_eq : Real.dunklMehlerConst k *
        ∫ t in (-1 : ℝ)..1, (1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) = 1 := by
      have h0 := Complex.dunklKernel1D_eq_mehlerIntegral hk_lt 0 0
      rw [Complex.dunklKernel1D_zero_left (by linarith)] at h0
      have hcongr : ∫ t in (-1 : ℝ)..1,
          (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) * Complex.exp (0 * 0 * (t : ℂ)) =
          ((∫ t in (-1 : ℝ)..1, (1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) := by
        simp only [zero_mul, Complex.exp_zero, mul_one, intervalIntegral.integral_ofReal]
      rw [hcongr, ← Complex.ofReal_mul] at h0
      exact Complex.ofReal_inj.mp h0.symm
    calc Real.dunklMehlerConst k * ‖∫ t in (-1 : ℝ)..1,
          (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) * (z * (t : ℂ)) ^ n *
            Complex.exp (z * (x : ℂ) * (t : ℂ))‖
        ≤ Real.dunklMehlerConst k *
            ∫ t in (-1 : ℝ)..1, ‖z‖ ^ n * ((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2)) := by gcongr
      _ = ‖z‖ ^ n * (Real.dunklMehlerConst k *
            ∫ t in (-1 : ℝ)..1, (1 + t) * (1 - t ^ 2) ^ (k - 1 / 2)) := by
          rw [intervalIntegral.integral_const_mul]; ring
      _ = ‖z‖ ^ n * 1 := by rw [hnorm_eq]
      _ = ‖z‖ ^ n := mul_one _

/-- Symmetry `E_k(-i y, x) = E_k(-i x, y)` for real `x, y`. -/
theorem dunklKernel1D_neg_I_mul_symm (k : ℝ) (y x : ℝ) :
    Complex.dunklKernel1D k (-Complex.I * (y : ℂ)) (x : ℂ) =
      Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) (y : ℂ) := by
  rw [Complex.dunklKernel1D_scale, Complex.dunklKernel1D_comm]

/-- **Kernel derivative bound**: for `-1 / 2 ≤ k`, `n : ℕ`, and `ξ x : ℝ`,
`‖iteratedDeriv n (fun y : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * y) x) ξ‖ ≤ |x| ^ n`. -/
theorem norm_iteratedDeriv_dunklKernel1D_le {k : ℝ} (hk : -1 / 2 ≤ k)
    (n : ℕ) (ξ x : ℝ) :
    ‖iteratedDeriv n (fun y : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * y) x) ξ‖ ≤ |x| ^ n := by
  have hfn : (fun y : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * (y : ℂ)) (x : ℂ)) =
      fun y : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) (y : ℂ) :=
    funext fun y ↦ dunklKernel1D_neg_I_mul_symm k y x
  rw [hfn]
  have hre : (-Complex.I * (x : ℂ)).re = 0 := by simp
  have hnorm : ‖-Complex.I * (x : ℂ)‖ = |x| := by simp
  simpa [hnorm] using norm_iteratedDeriv_dunklKernel1D_right_le hk n (-Complex.I * (x : ℂ)) hre ξ

/-- Continuity of `x ↦ iteratedDeriv m (fun y ↦ Complex.dunklKernel1D k (-Complex.I * y) x) ξ`. -/
theorem continuous_iteratedDeriv_dunklKernel1D {k : ℝ} (hk : -1 / 2 ≤ k)
    (m : ℕ) (ξ : ℝ) :
    Continuous (fun x : ℝ ↦
      iteratedDeriv m (fun y : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * y) x) ξ) := by
  have hsymm : ∀ x : ℝ,
      iteratedDeriv m (fun y : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * (y : ℂ)) (x : ℂ)) ξ =
        iteratedDeriv m (fun y : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) (y : ℂ)) ξ := by
    intro x
    congr 1
    ext y
    exact dunklKernel1D_neg_I_mul_symm k y x
  simp_rw [hsymm]
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · have hfn : (fun x : ℝ ↦
        iteratedDeriv m
          (fun y : ℝ ↦ Complex.dunklKernel1D (-1 / 2) (-Complex.I * (x : ℂ)) (y : ℂ)) ξ) =
        fun x : ℝ ↦ (-Complex.I * (x : ℂ)) ^ m * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) := by
      ext x
      have hexp : (fun y : ℝ ↦ Complex.dunklKernel1D (-1 / 2) (-Complex.I * (x : ℂ)) (y : ℂ)) =
          fun y : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) :=
        funext fun y ↦ Complex.dunklKernel1D_neg_one_half _ y
      rw [hexp]
      have hiter : ∀ (n : ℕ) (y : ℝ),
          iteratedDeriv n (fun u : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (u : ℂ))) y =
            (-Complex.I * (x : ℂ)) ^ n * Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          intro y
          have hev : iteratedDeriv n (fun u : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (u : ℂ))) =
              fun u : ℝ ↦ (-Complex.I * (x : ℂ)) ^ n *
                Complex.exp (-Complex.I * (x : ℂ) * (u : ℂ)) := funext ih
          rw [iteratedDeriv_succ, hev]
          have hd : HasDerivAt (fun u : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (u : ℂ)))
              (Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * (-Complex.I * (x : ℂ))) y :=
            (Complex.hasDerivAt_exp _).comp y
              (by simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-Complex.I * (x : ℂ)))
          have h1 : HasDerivAt
              (fun u : ℝ ↦ (-Complex.I * (x : ℂ)) ^ n *
                Complex.exp (-Complex.I * (x : ℂ) * (u : ℂ)))
              ((-Complex.I * (x : ℂ)) ^ (n + 1) *
                Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ))) y := by
            convert hd.const_mul ((-Complex.I * (x : ℂ)) ^ n) using 1
            rw [pow_succ]; ring
          exact h1.deriv
      exact hiter m ξ
    rw [hfn]
    exact ((continuous_const.mul Complex.continuous_ofReal).pow m).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  · have hfn : (fun x : ℝ ↦
        iteratedDeriv m (fun y : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) (y : ℂ)) ξ) =
        fun x : ℝ ↦ mehlerMomentIntegral k m (-Complex.I * (x : ℂ)) ξ := by
      ext x
      exact (dunklKernel1D_iteratedDeriv_eq_mehler hk_lt m (-Complex.I * (x : ℂ))).2 ξ
    rw [hfn, continuous_iff_continuousAt]
    intro x₀
    have hw_ioc := integrableOn_Ioc_one_sub_sq_rpow hk_lt
    have hw_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (k - 1 / 2)) volume (-1) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hw_ioc
    let F : ℝ → ℝ → ℂ := fun x t ↦
      (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) *
        ((-Complex.I * (x : ℂ)) * (t : ℂ)) ^ m *
          Complex.exp ((-Complex.I * (x : ℂ)) * (ξ : ℂ) * (t : ℂ))
    have h1_meas : AEStronglyMeasurable
        (fun t : ℝ ↦ (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ))
        (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((continuous_const.add continuous_id).aestronglyMeasurable.mul
          hw_ioc.aestronglyMeasurable)
    have hcont_at : ContinuousAt (fun x : ℝ ↦ ∫ t in (-1 : ℝ)..1, F x t) x₀ := by
      refine intervalIntegral.continuousAt_of_dominated_interval
        (bound := fun t : ℝ ↦ 2 * (|x₀| + 1) ^ m * (1 - t ^ 2) ^ (k - 1 / 2)) ?_ ?_ ?_ ?_
      · refine Eventually.of_forall fun x ↦ ?_
        rw [uIoc_of_le (by norm_num)]
        have hct : Continuous fun t : ℝ ↦
            ((-Complex.I * (x : ℂ)) * (t : ℂ)) ^ m *
              Complex.exp ((-Complex.I * (x : ℂ)) * (ξ : ℂ) * (t : ℂ)) :=
          ((continuous_const.mul Complex.continuous_ofReal).pow m).mul
            (Complex.continuous_exp.comp
              ((continuous_const (y := (-Complex.I * (x : ℂ)) * (ξ : ℂ))).mul
                Complex.continuous_ofReal))
        exact (h1_meas.mul hct.aestronglyMeasurable).congr
          (ae_of_all _ fun t ↦ by simp only [Pi.mul_apply]; dsimp only [F]; ring)
      · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
        refine ae_of_all _ fun t ht ↦ ?_
        rw [uIoc_of_le (by norm_num)] at ht
        have h1t : 0 ≤ (1 - t ^ 2) ^ (k - 1 / 2) := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
        have h1pt : |1 + t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have ht_le : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
        have hx_le : |x| ≤ |x₀| + 1 := by
          have hdist : |x - x₀| < 1 := by simpa [Real.dist_eq] using hx
          have htri := abs_add_le (x - x₀) x₀
          rw [sub_add_cancel] at htri
          linarith
        have hexp1 : ‖Complex.exp ((-Complex.I * (x : ℂ)) * (ξ : ℂ) * (t : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]
          have hre : ((-Complex.I * (x : ℂ)) * (ξ : ℂ) * (t : ℂ)).re = 0 := by simp
          rw [hre, Real.exp_zero]
        dsimp only [F]
        rw [norm_mul, norm_mul, hexp1, mul_one, norm_pow, norm_mul, norm_mul,
          norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg h1t]
        have hpow_le : (|x| * |t|) ^ m ≤ (|x₀| + 1) ^ m := by
          rw [mul_pow, ← mul_one ((|x₀| + 1) ^ m)]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx_le m)
            (pow_le_one₀ (abs_nonneg t) ht_le) (by positivity) (by positivity)
        calc |1 + t| * (1 - t ^ 2) ^ (k - 1 / 2) * (|x| * |t|) ^ m
            ≤ 2 * (1 - t ^ 2) ^ (k - 1 / 2) * (|x₀| + 1) ^ m := by gcongr
          _ = 2 * (|x₀| + 1) ^ m * (1 - t ^ 2) ^ (k - 1 / 2) := by ring
      · exact hw_int.const_mul (2 * (|x₀| + 1) ^ m)
      · refine ae_of_all _ fun t _ ↦ ?_
        have hcx : Continuous fun x : ℝ ↦ F x t :=
          (continuous_const.mul
            ((((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).pow m))).mul
            (Complex.continuous_exp.comp
              (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).mul
                continuous_const))
        exact hcx.continuousAt
    exact hcont_at.const_mul (Real.dunklMehlerConst k : ℂ)

/-- $C^1$ regularity in `ξ` of
`iteratedDeriv m (fun y ↦ Complex.dunklKernel1D k (-Complex.I * y) x) ξ`. -/
theorem contDiff_iteratedDeriv_dunklKernel1D {k : ℝ} (hk : -1 / 2 ≤ k)
    (m : ℕ) (x : ℝ) :
    ContDiff ℝ 1 (fun ξ : ℝ ↦
      iteratedDeriv m (fun y : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * y) x) ξ) := by
  have hsymm : (fun ξ : ℝ ↦
      iteratedDeriv m (fun y : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * y) x) ξ) =
      iteratedDeriv m (fun y : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) (y : ℂ)) := by
    ext ξ
    congr 1
    ext y
    exact dunklKernel1D_neg_I_mul_symm k y x
  rw [hsymm]
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · have hfn : (fun y : ℝ ↦ Complex.dunklKernel1D (-1 / 2) (-Complex.I * (x : ℂ)) (y : ℂ)) =
        fun y : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) :=
      funext fun y ↦ Complex.dunklKernel1D_neg_one_half _ y
    have hcd_exp : ContDiff ℝ (m + 1 : ℕ)
        (fun y : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ))) :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
    rw [hfn]
    exact (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hcd_exp).2
  · have h1 := (dunklKernel1D_iteratedDeriv_eq_mehler hk_lt (m + 1) (-Complex.I * (x : ℂ))).1
    have hcd : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞)
        (fun y : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * (x : ℂ)) (y : ℂ)) := by
      simpa using h1
    rw [contDiff_iff_iteratedDeriv] at hcd
    exact contDiff_one_iff_deriv.mpr ⟨hcd.2 m (by exact_mod_cast Nat.lt_succ_self m), by
      rw [← iteratedDeriv_succ]
      exact hcd.1 (m + 1) le_rfl⟩

end MeasureTheory

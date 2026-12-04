/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FisherKPP.StrongMaxHopf

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Linearized Future-Point `C¹` Estimate for Semilinear Parabolic Equations

Under standard Lean axioms, future-point linearized `C¹` regularity estimate for nonnegative
differences of bounded
classical solutions of semilinear parabolic equations `∂_t u = Δ u + g(u)` on `(0, ∞) × ℝ^N`.

## Main declarations

* `TauCeti.PDE.exists_c1_bound_of_semilinear_diff_future_point`: if two bounded classical solutions
  of `∂_t u = Δ u + g(u)` satisfy `u₂ ≤ u₁` and are `η`-close at a future time `τ + 1` at `x`,
  then `u₁(τ, x) - u₂(τ, x) < ε` and `‖∇ u₁(τ, x) - ∇ u₂(τ, x)‖ < ε`.
* `TauCeti.PDE.heatKernel_c1_bound_of_future_point`: concrete non-vacuity witness on `ℝ²`.

## Source correspondence

* Future-point linearized Harnack and `C¹` stability estimate used for truncation approximation in
  asymptotic one-dimensional symmetry of Fisher--KPP solutions on `ℝ^N`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set Topology
open scoped ContDiff Convolution NNReal RealInnerProductSpace

/-! ### Linearized future-point `C¹` estimate -/

section FuturePointC1Estimate

/-- Taylor interpolation for nonnegative `C²` functions:
`‖fderiv ℝ f x‖ ≤ f x / h + M₂ * h` for every `h > 0`. -/
private lemma norm_fderiv_le_of_nonneg_of_norm_d2_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {M₂ h : ℝ}
    (hf : ContDiff ℝ 2 f) (hf0 : ∀ y, 0 ≤ f y)
    (hf2 : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ M₂) (hh : 0 < h) (x : E) :
    ‖fderiv ℝ f x‖ ≤ f x / h + M₂ * h := by
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hf2 x)
  have hunit : ∀ v : E, ‖v‖ = 1 → fderiv ℝ f x v ≤ f x / h + M₂ * h := fun v hv ↦ by
    let φ : ℝ → ℝ := fun r ↦ f (x - r • v) + r * fderiv ℝ f x v
    have hφd : ∀ r, HasDerivAt φ (-fderiv ℝ f (x - r • v) v + fderiv ℝ f x v) r := fun r ↦ by
      have hf' := (hf.differentiable (by norm_num) (x - r • v)).hasFDerivAt
      have hlin : HasDerivAt (fun s : ℝ ↦ x - s • v) (-v) r := by
        simpa using (hasDerivAt_const r x).fun_sub ((hasDerivAt_id r).smul_const v)
      have hcomp : HasDerivAt (fun s : ℝ ↦ f (x - s • v)) (-fderiv ℝ f (x - r • v) v) r := by
        simpa only [Function.comp_def, map_neg] using hf'.comp_hasDerivAt r hlin
      simpa [φ] using hcomp.fun_add ((hasDerivAt_id r).mul_const (fderiv ℝ f x v))
    have hmvt := (convex_Icc 0 h).norm_image_sub_le_of_norm_deriv_le
      (fun r _ ↦ (hφd r).differentiableAt) (fun r hr ↦ by
        rw [(hφd r).deriv, Real.norm_eq_abs]
        have hlip : ‖fderiv ℝ f x - fderiv ℝ f (x - r • v)‖ ≤ M₂ * ‖x - (x - r • v)‖ :=
          convex_univ.norm_image_sub_le_of_norm_fderiv_le
            (fun z _ ↦ (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
              one_ne_zero z)
            (fun z _ ↦ by
              have := hf2 z
              rwa [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv])
            (mem_univ _) (mem_univ _)
        rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hr.1, hv, mul_one] at hlip
        have h1 : |fderiv ℝ f x v - fderiv ℝ f (x - r • v) v| ≤
            ‖fderiv ℝ f x - fderiv ℝ f (x - r • v)‖ := by
          simpa [sub_apply, hv] using (fderiv ℝ f x - fderiv ℝ f (x - r • v)).le_opNorm v
        rw [show -fderiv ℝ f (x - r • v) v + fderiv ℝ f x v =
          fderiv ℝ f x v - fderiv ℝ f (x - r • v) v by ring]
        exact h1.trans (hlip.trans (mul_le_mul_of_nonneg_left hr.2 hM₂)))
      ⟨le_rfl, hh.le⟩ ⟨hh.le, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hh.le] at hmvt
    have hdiff : φ h - φ 0 ≤ M₂ * h * h := (le_abs_self _).trans hmvt
    have hle_mul : h * fderiv ℝ f x v ≤ f x + M₂ * h * h := by
      have h0 : 0 ≤ f (x - h • v) := hf0 _
      dsimp only [φ] at hdiff
      simp only [zero_smul, sub_zero, zero_mul, add_zero] at hdiff
      linarith
    have hmul_le : fderiv ℝ f x v * h ≤ (f x / h + M₂ * h) * h := by
      rw [add_mul, div_mul_cancel₀ _ hh.ne']
      linarith
    exact le_of_mul_le_mul_right hmul_le hh
  have hfx0 : 0 ≤ f x := hf0 x
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  by_cases hv0 : v = 0
  · simp [hv0]
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let e : E := ‖v‖⁻¹ • v
  have hne : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hnv.ne']
  have hne' : ‖-e‖ = 1 := by simpa using hne
  have habs : |fderiv ℝ f x e| ≤ f x / h + M₂ * h :=
    abs_le.mpr ⟨by simpa using neg_le_neg (hunit (-e) hne'), hunit e hne⟩
  have hv_eq : v = ‖v‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hnv.ne']
  have hscale : ‖fderiv ℝ f x v‖ = ‖v‖ * |fderiv ℝ f x e| := by
    conv_lhs => rw [hv_eq]
    rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hnv]
  rw [hscale, mul_comm]
  exact mul_le_mul_of_nonneg_right habs hnv.le

/-- Positivity of the integral of `heatKernel 1` over `closedBall 0 δ` for `δ > 0`. -/
private lemma setIntegral_closedBall_heatKernel_pos (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 < ∫ z in closedBall (0 : EuclideanSpace ℝ (Fin N)) δ, heatKernel 1 z := by
  let E := EuclideanSpace ℝ (Fin N)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun z ↦ (heatKernel_pos one_pos z).le)
    (integrable_heatKernel one_pos).integrableOn]
  have hsupp : Function.support (heatKernel 1 : E → ℝ) = univ :=
    eq_univ_iff_forall.mpr fun z ↦ (heatKernel_pos one_pos z).ne'
  rw [hsupp, univ_inter]
  exact (isOpen_ball.measure_pos volume ⟨0, mem_ball_self hδ⟩).trans_le
    (measure_mono ball_subset_closedBall)

/-- Pointwise bound for a bounded nonnegative Lipschitz function via its `K_1` convolution. -/
private lemma value_le_of_heatKernel_conv_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {M_f K₁ δ : ℝ}
    (hf_cont : Continuous f) (hf_bdd : ∀ y, |f y| ≤ M_f) (hf0 : ∀ y, 0 ≤ f y)
    (hf_lip : ∀ x y, |f x - f y| ≤ K₁ * ‖x - y‖) (hK₁ : 0 ≤ K₁) (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin N)) :
    f x ≤ K₁ * δ + (heatKernel 1 ⋆ f) x /
      (∫ z in closedBall (0 : EuclideanSpace ℝ (Fin N)) δ, heatKernel 1 z) := by
  let E := EuclideanSpace ℝ (Fin N)
  set m : ℝ := ∫ z in closedBall (0 : E) δ, heatKernel 1 z
  have hm_pos : 0 < m := setIntegral_closedBall_heatKernel_pos N hδ
  have hconv_nonneg : 0 ≤ (heatKernel 1 ⋆ f) x := by
    rw [convolution_def]
    exact integral_nonneg fun z ↦ mul_nonneg (heatKernel_pos one_pos z).le (hf0 _)
  by_cases hle0 : f x - K₁ * δ ≤ 0
  · linarith [div_nonneg hconv_nonneg hm_pos.le]
  push Not at hle0
  let ψ : E → ℝ := (closedBall x δ).indicator fun _ ↦ f x - K₁ * δ
  have hψ_le : ∀ y, heatKernel 1 (x - y) * ψ y ≤ heatKernel 1 (x - y) * f y := fun y ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (heatKernel_pos one_pos _).le
    by_cases hy : y ∈ closedBall x δ
    · rw [show ψ y = f x - K₁ * δ from indicator_of_mem hy _]
      have hdist : ‖x - y‖ ≤ δ := by
        simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
      have h1 : f x - f y ≤ K₁ * ‖x - y‖ := (abs_le.mp (hf_lip x y)).2
      linarith [mul_le_mul_of_nonneg_left hdist hK₁]
    · rw [show ψ y = 0 from indicator_of_notMem hy _]
      exact hf0 y
  have hint_lhs : Integrable fun y ↦ heatKernel 1 (x - y) * ψ y := by
    have hind : (fun y ↦ heatKernel 1 (x - y) * ψ y) =
        (closedBall x δ).indicator (fun y ↦ heatKernel 1 (x - y) * (f x - K₁ * δ)) := by
      ext y
      by_cases hy : y ∈ closedBall x δ <;> simp [ψ, hy]
    rw [hind]
    exact ((integrable_heatKernel one_pos).comp_sub_left x |>.mul_const _).indicator
      measurableSet_closedBall
  have hint_rhs : Integrable fun y ↦ heatKernel 1 (x - y) * f y := by
    simpa [mul_comm] using ((integrable_heatKernel one_pos).comp_sub_left x).bdd_mul
      hf_cont.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hf_bdd y)
  have hint_mono := integral_mono hint_lhs hint_rhs hψ_le
  have hlhs_eq : ∫ y, heatKernel 1 (x - y) * ψ y = (f x - K₁ * δ) * m := by
    have hind : (fun y ↦ heatKernel 1 (x - y) * ψ y) =
        fun y ↦ (f x - K₁ * δ) * (closedBall (0 : E) δ).indicator (heatKernel 1) (x - y) := by
      ext y
      have hmem : y ∈ closedBall x δ ↔ x - y ∈ closedBall (0 : E) δ := by
        simp [mem_closedBall, dist_eq_norm, norm_sub_rev]
      by_cases hy : y ∈ closedBall x δ
      · have hy' := hmem.mp hy
        simp [ψ, hy, hy', mul_comm]
      · have hy' := mt hmem.mpr hy
        simp [ψ, hy, hy']
    rw [hind, integral_const_mul,
      integral_sub_left_eq_self (fun z ↦ (closedBall (0 : E) δ).indicator (heatKernel 1) z)
        volume x,
      integral_indicator measurableSet_closedBall]
  have hrhs_eq : ∫ y, heatKernel 1 (x - y) * f y = (heatKernel 1 ⋆ f) x := by
    rw [convolution_def]
    simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel] using
      (integral_sub_left_eq_self (fun y ↦ heatKernel 1 (x - y) * f y) volume x).symm
  rw [hlhs_eq, hrhs_eq] at hint_mono
  have hdiv : f x - K₁ * δ ≤ (heatKernel 1 ⋆ f) x / m :=
    (le_div_iff₀ hm_pos).mpr hint_mono
  linarith

/-- **Linearized future-point `C¹` estimate** for nonnegative differences of bounded classical
solutions of `∂ₜu = Δu + g(u)` on `(0, ∞) × E` with `LipschitzWith L g`. Given `N, L, M₀, M_g`
and `ε > 0`, there exists `η > 0` such that whenever `u₁, u₂` are classical solutions bounded
by `M₀` with `u₂ ≤ u₁`, `u₁(τ + 1, x) - u₂(τ + 1, x) < η` at any `τ ≥ 1` implies both
`u₁(τ, x) - u₂(τ, x) < ε` and `‖fderiv ℝ (fun y ↦ u₁ τ y - u₂ τ y) x‖ < ε`. -/
theorem exists_c1_bound_of_semilinear_diff_future_point (N : ℕ) (L : ℝ≥0) {M₀ M_g ε : ℝ}
    (hM₀ : 0 ≤ M₀) (hMg : 0 ≤ M_g) (hε : 0 < ε) :
    ∃ η > 0, ∀ (g : ℝ → ℝ) (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ),
      LipschitzWith L g → (∀ s ∈ Icc (-M₀) M₀, |g s| ≤ M_g) →
      ContinuousOn (Function.uncurry u₁) (Ioi 0 ×ˢ univ) →
      ContinuousOn (Function.uncurry u₂) (Ioi 0 ×ˢ univ) →
      (∀ t > 0, ∀ x, |u₁ t x| ≤ M₀) →
      (∀ t > 0, ∀ x, |u₂ t x| ≤ M₀) →
      (∀ t > 0, ContDiff ℝ 2 (u₁ t)) →
      (∀ t > 0, ContDiff ℝ 2 (u₂ t)) →
      (∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ u₁ s x) t) →
      (∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ u₂ s x) t) →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        deriv (fun s ↦ u₁ s p.2) p.1) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        deriv (fun s ↦ u₂ s p.2) p.1) (Ioi 0 ×ˢ univ) →
      (∀ t > 0, ∀ x, deriv (fun s ↦ u₁ s x) t = Δ (u₁ t) x + g (u₁ t x)) →
      (∀ t > 0, ∀ x, deriv (fun s ↦ u₂ s x) t = Δ (u₂ t) x + g (u₂ t x)) →
      (∀ t > 0, ∀ x, u₂ t x ≤ u₁ t x) →
      ∀ τ ≥ 1, ∀ x : EuclideanSpace ℝ (Fin N),
        u₁ (τ + 1) x - u₂ (τ + 1) x < η →
        u₁ τ x - u₂ τ x < ε ∧ ‖fderiv ℝ (fun y ↦ u₁ τ y - u₂ τ y) x‖ < ε := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨K, hK0, hK⟩ := exists_c2_holder_bounds_of_semilinear_pde N L hM₀ hMg
  set K₁ : ℝ := 2 * K
  set K₂ : ℝ := 2 * K
  have hK₁0 : 0 < K₁ := by positivity
  set h : ℝ := ε / (8 * K)
  have hh0 : 0 < h := by positivity
  set ε₁ : ℝ := min ε (h * ε / 2)
  have hε₁0 : 0 < ε₁ := lt_min hε (by positivity)
  set δ : ℝ := ε₁ / (2 * K₁)
  have hδ0 : 0 < δ := by positivity
  set m : ℝ := ∫ z in closedBall (0 : E) δ, heatKernel 1 z
  have hm0 : 0 < m := setIntegral_closedBall_heatKernel_pos N hδ0
  set η : ℝ := (ε₁ / 2) * m * exp (-(L : ℝ))
  refine ⟨η, by positivity, fun g u₁ u₂ hg_lip hg_b hu₁_c hu₂_c hu₁_b hu₂_b hu₁_c2 hu₂_c2
      hu₁_dt hu₂_dt hu₁_dtc hu₂_dtc hpde₁ hpde₂ hle τ hτ x hfut ↦ ?_⟩
  have h1 := hK g u₁ hg_lip hg_b hu₁_c hu₁_b hu₁_c2 hu₁_dt hu₁_dtc hpde₁
  have h2 := hK g u₂ hg_lip hg_b hu₂_c hu₂_b hu₂_c2 hu₂_dt hu₂_dtc hpde₂
  let w : ℝ → E → ℝ := fun t y ↦ u₁ t y - u₂ t y
  have hw_cont : ContinuousOn (Function.uncurry w) (Icc τ (τ + 1) ×ˢ univ) :=
    (hu₁_c.mono (prod_mono (fun s hs ↦ by change 0 < s; linarith [hs.1]) le_rfl)).sub
      (hu₂_c.mono (prod_mono (fun s hs ↦ by change 0 < s; linarith [hs.1]) le_rfl))
  have hw_bdd : ∀ t ∈ Icc τ (τ + 1), ∀ y, |w t y| ≤ 2 * M₀ := fun t ht y ↦ by
    have ht0 : 0 < t := by linarith [ht.1]
    exact (abs_sub _ _).trans (by linarith [hu₁_b t ht0 y, hu₂_b t ht0 y])
  have hw_c2 : ∀ t ∈ Ioc τ (τ + 1), ContDiff ℝ 2 (w t) := fun t ht ↦
    (hu₁_c2 t (by linarith [ht.1])).sub (hu₂_c2 t (by linarith [ht.1]))
  have hw_dt : ∀ t ∈ Ioc τ (τ + 1), ∀ y, DifferentiableAt ℝ (fun s ↦ w s y) t := fun t ht y ↦
    (hu₁_dt t (by linarith [ht.1]) y).sub (hu₂_dt t (by linarith [ht.1]) y)
  have hw_pde : ∀ t ∈ Ioc τ (τ + 1), ∀ y,
      Δ (w t) y - (L : ℝ) * w t y ≤ deriv (fun s ↦ w s y) t := fun t ht y ↦ by
    have ht0 : 0 < t := by linarith [ht.1]
    have hd1 := hu₁_dt t ht0 y
    have hd2 := hu₂_dt t ht0 y
    have hc1 := (hu₁_c2 t ht0).contDiffAt (x := y)
    have hc2 := (hu₂_c2 t ht0).contDiffAt (x := y)
    rw [deriv_fun_sub hd1 hd2, hpde₁ t ht0 y, hpde₂ t ht0 y,
      show w t = u₁ t - u₂ t from rfl, hc1.laplacian_sub hc2]
    have hglip : |g (u₁ t y) - g (u₂ t y)| ≤ (L : ℝ) * |u₁ t y - u₂ t y| := by
      simpa [Real.dist_eq] using hg_lip.dist_le_mul (u₁ t y) (u₂ t y)
    have hnonneg : 0 ≤ u₁ t y - u₂ t y := sub_nonneg.mpr (hle t ht0 y)
    rw [abs_of_nonneg hnonneg] at hglip
    have hg_low : -(L : ℝ) * (u₁ t y - u₂ t y) ≤ g (u₁ t y) - g (u₂ t y) := by
      linarith [(abs_le.mp hglip).1]
    simp only [Pi.sub_apply]
    linarith
  have hwτ_cont : Continuous (w τ) :=
    (hu₁_c2 τ (by linarith)).continuous.sub (hu₂_c2 τ (by linarith)).continuous
  have hcomp := exp_mul_heatCauchyPotential_le_of_supersol hw_cont hw_bdd hw_c2 hw_dt hw_pde
    hwτ_cont (hw_bdd τ ⟨le_rfl, by linarith⟩) (fun _ ↦ le_rfl)
    (τ + 1) ⟨by linarith, le_rfl⟩ x
  rw [add_sub_cancel_left, mul_one, heatCauchyPotential_eq_convolution (w τ) one_pos x] at hcomp
  have hconv_lt : (heatKernel 1 ⋆ w τ) x < (ε₁ / 2) * m := by
    have hexp_pos : 0 < exp (L : ℝ) := Real.exp_pos _
    have hmul : (heatKernel 1 ⋆ w τ) x ≤ exp (L : ℝ) * w (τ + 1) x := by
      have h1 := mul_le_mul_of_nonneg_left hcomp hexp_pos.le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1
      exact h1
    have hstrict : exp (L : ℝ) * w (τ + 1) x < exp (L : ℝ) * η :=
      mul_lt_mul_of_pos_left hfut hexp_pos
    have heta_eq : exp (L : ℝ) * η = (ε₁ / 2) * m := by
      dsimp only [η]
      rw [← mul_assoc, mul_comm (exp (L : ℝ)), mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, mul_one]
    linarith
  have hwτ_lip : ∀ y₁ y₂, |w τ y₁ - w τ y₂| ≤ K₁ * ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    have ha := (h1.2 τ hτ τ hτ y₁ y₂).1
    have hb := (h2.2 τ hτ τ hτ y₁ y₂).1
    rw [sub_self, abs_zero, add_zero] at ha hb
    have htri : |w τ y₁ - w τ y₂| ≤ |u₁ τ y₁ - u₁ τ y₂| + |u₂ τ y₁ - u₂ τ y₂| := by
      rw [show w τ y₁ - w τ y₂ = (u₁ τ y₁ - u₁ τ y₂) - (u₂ τ y₁ - u₂ τ y₂) by dsimp [w]; ring]
      exact abs_sub _ _
    dsimp only [K₁]
    linarith
  have hwτ_val := value_le_of_heatKernel_conv_le hwτ_cont (hw_bdd τ ⟨le_rfl, by linarith⟩)
    (fun y ↦ sub_nonneg.mpr (hle τ (by linarith) y)) hwτ_lip hK₁0.le hδ0 x
  have hdiv_lt : (heatKernel 1 ⋆ w τ) x / m < ε₁ / 2 :=
    (div_lt_iff₀ hm0).mpr hconv_lt
  have hKδ : K₁ * δ = ε₁ / 2 := by
    dsimp only [δ]
    field_simp [hK₁0.ne']
  have hwτ_lt : w τ x < ε₁ := by
    change w τ x ≤ K₁ * δ + (heatKernel 1 ⋆ w τ) x / m at hwτ_val
    linarith
  have hwτ_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 (w τ) y‖ ≤ K₂ := fun y ↦ by
    have hd1 : DifferentiableAt ℝ (fderiv ℝ (u₁ τ)) y :=
      ((hu₁_c2 τ (by linarith)).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero y
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (u₂ τ)) y :=
      ((hu₂_c2 τ (by linarith)).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero y
    have heq : iteratedFDeriv ℝ 2 (w τ) y =
        iteratedFDeriv ℝ 2 (u₁ τ) y - iteratedFDeriv ℝ 2 (u₂ τ) y := by
      have hfderiv_eq : fderiv ℝ (w τ) = fderiv ℝ (u₁ τ) - fderiv ℝ (u₂ τ) := funext fun z ↦
        fderiv_fun_sub ((hu₁_c2 τ (by linarith)).differentiable (by norm_num) z)
          ((hu₂_c2 τ (by linarith)).differentiable (by norm_num) z)
      ext v
      simp only [iteratedFDeriv_two_apply, sub_apply, hfderiv_eq, fderiv_sub hd1 hd2]
    rw [heq]
    exact (norm_sub_le _ _).trans (by
      dsimp only [K₂]; linarith [(h1.1 τ hτ y).2.1, (h2.1 τ hτ y).2.1])
  have hfd_le := norm_fderiv_le_of_nonneg_of_norm_d2_le
    ((hu₁_c2 τ (by linarith)).sub (hu₂_c2 τ (by linarith)))
    (fun y ↦ sub_nonneg.mpr (hle τ (by linarith) y)) hwτ_d2 hh0 x
  have hdiv_h : w τ x / h < ε / 2 :=
    (div_lt_iff₀ hh0).mpr (by
      have hle_prod : ε₁ ≤ h * ε / 2 := min_le_right ε (h * ε / 2)
      linarith)
  have hK₂h : K₂ * h = ε / 4 := by
    dsimp only [K₂, h]
    field_simp [hK0.ne']
    ring
  refine ⟨hwτ_lt.trans_le (min_le_left _ _), ?_⟩
  change ‖fderiv ℝ (w τ) x‖ < ε
  linarith

end FuturePointC1Estimate


/-! ### Non-vacuity and concrete witness on `ℝ²` -/

section Witnesses

/-- Joint continuity of the shifted 2D heat kernel `(t, x) ↦ heatKernel (t + a) x` on
`{t | 0 < t + a} × ℝ²`. -/
private lemma continuousOn_heatKernel_shift {s : Set ℝ} {a : ℝ} (hs : ∀ t ∈ s, 0 < t + a) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ heatKernel (p.1 + a) p.2)
      (s ×ˢ univ) := by
  let E := EuclideanSpace ℝ (Fin 2)
  rw [show (fun p : ℝ × E ↦ heatKernel (p.1 + a) p.2) = fun p ↦
      (4 * π * (p.1 + a)) ^ (-(finrank ℝ E : ℝ) / 2) * exp (-‖p.2‖ ^ 2 / (4 * (p.1 + a))) from
      funext fun p ↦ heatKernel_apply (p.1 + a) p.2]
  exact ((continuous_const.mul (continuous_fst.add continuous_const)).continuousOn.rpow_const
    fun p hp ↦ Or.inl (by
      have hpos : 0 < p.1 + a := hs p.1 hp.1
      change 4 * π * (p.1 + a) ≠ 0
      positivity)).mul
    (((continuous_snd.norm.pow 2).neg.continuousOn.div
      (continuous_const.mul (continuous_fst.add continuous_const)).continuousOn fun p hp ↦ by
        have hpos : 0 < p.1 + a := hs p.1 hp.1
        change 4 * (p.1 + a) ≠ 0
        positivity).rexp)

/-- Pointwise upper bound `heatKernel t x ≤ (4 * π)⁻¹` on `ℝ²` whenever `1 ≤ t`. -/
private lemma heatKernel_two_le_inv_four_pi {t : ℝ} (ht : 1 ≤ t) (x : EuclideanSpace ℝ (Fin 2)) :
    heatKernel t x ≤ (4 * π)⁻¹ := by
  refine (heatKernel_le (by linarith) x).trans ?_
  have hpi : 0 < 4 * π := by positivity
  simp only [finrank_euclideanSpace_fin]
  have hexp : (-(2 : ℕ) : ℝ) / 2 = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one]
  exact inv_anti₀ hpi (by nlinarith [Real.pi_gt_three])


/-- Concrete witness for `exists_c1_bound_of_semilinear_diff_future_point`: a small multiple of
the time-shifted 2D heat kernel compared against `u₂ ≡ 0` satisfies both the future-point
smallness premise and the current-time `C¹` conclusion. -/
theorem heatKernel_c1_bound_of_future_point :
    ∃ η > 0, ∃ u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      u 2 0 < η ∧ u 1 0 < 1 / 2 ∧ ‖fderiv ℝ (u 1) 0‖ < 1 / 2 := by
  let E := EuclideanSpace ℝ (Fin 2)
  obtain ⟨η, hη, hbound⟩ := exists_c1_bound_of_semilinear_diff_future_point
    2 1 (M₀ := 1) (M_g := 1) (ε := 1 / 2) zero_le_one zero_le_one (by norm_num)
  set c : ℝ := min 1 (η / 2)
  have hc0 : 0 < c := lt_min zero_lt_one (half_pos hη)
  let u : ℝ → E → ℝ := fun t x ↦ c * heatKernel (t + 1) x
  have hinv_le : (4 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hu_bdd : ∀ t > (0 : ℝ), ∀ x : E, |u t x| ≤ 1 := fun t ht x ↦ by
    have ht0 : 0 < t + 1 := by linarith
    have ht1 : 1 ≤ t + 1 := by linarith
    rw [abs_mul, abs_of_pos hc0, abs_of_pos (heatKernel_pos ht0 x)]
    have hle := (heatKernel_two_le_inv_four_pi ht1 x).trans hinv_le
    exact (mul_le_mul_of_nonneg_left hle hc0.le).trans (by linarith [min_le_left 1 (η / 2)])
  have hu_c : ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ univ) :=
    continuousOn_const.mul
      (continuousOn_heatKernel_shift (s := Ioi 0) (a := 1) fun t ht ↦ by
        have ht0 : 0 < t := ht
        linarith)
  have hu_c2 : ∀ t > (0 : ℝ), ContDiff ℝ 2 (u t) := fun t _ ↦
    contDiff_const.mul (contDiff_heatKernel (k := 2) (t + 1))
  have hu_dt : ∀ t > (0 : ℝ), ∀ x : E,
      HasDerivAt (fun s ↦ u s x) (Δ (u t) x) t := fun t ht x ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := by
      simpa using (hasDerivAt_id t).fun_add (hasDerivAt_const t 1)
    have hd : HasDerivAt (fun s ↦ heatKernel (s + 1) x) (Δ (heatKernel (t + 1) : E → ℝ) x) t := by
      simpa only [Function.comp_def, mul_one] using
        (hasDerivAt_heatKernel (by linarith : 0 < t + 1) x).comp t hlin
    have hΔ : Δ (u t) x = c * Δ (heatKernel (t + 1) : E → ℝ) x := by
      rw [show u t = c • (heatKernel (t + 1) : E → ℝ) from rfl,
        laplacian_smul c (contDiff_heatKernel (t + 1)).contDiffAt, smul_eq_mul]
    rw [hΔ]
    exact hd.const_mul c
  have hu_dtc : ContinuousOn (fun p : ℝ × E ↦ deriv (fun s ↦ u s p.2) p.1) (Ioi 0 ×ˢ univ) := by
    have heq : EqOn (fun p : ℝ × E ↦ deriv (fun s ↦ u s p.2) p.1)
        (fun p : ℝ × E ↦ c * ((‖p.2‖ ^ 2 / (4 * (p.1 + 1) ^ 2) -
          (finrank ℝ E : ℝ) / (2 * (p.1 + 1))) * heatKernel (p.1 + 1) p.2)) (Ioi 0 ×ˢ univ) :=
      fun p hp ↦ by
        dsimp only
        rw [(hu_dt p.1 hp.1 p.2).deriv]
        have hΔ : Δ (u p.1) p.2 = c * Δ (heatKernel (p.1 + 1) : E → ℝ) p.2 := by
          rw [show u p.1 = c • (heatKernel (p.1 + 1) : E → ℝ) from rfl,
            laplacian_smul c (contDiff_heatKernel (p.1 + 1)).contDiffAt, smul_eq_mul]
        rw [hΔ, laplacian_heatKernel]
    refine ContinuousOn.congr ?_ heq
    have hcoef : ContinuousOn (fun p : ℝ × E ↦
        ‖p.2‖ ^ 2 / (4 * (p.1 + 1) ^ 2) - (finrank ℝ E : ℝ) / (2 * (p.1 + 1)))
        (Ioi 0 ×ˢ univ) :=
      ((continuous_snd.norm.pow 2).continuousOn.div
        (continuous_const.mul ((continuous_fst.add continuous_const).pow 2)).continuousOn
        fun p hp ↦ by
          have hp1 : 0 < p.1 := hp.1
          change 4 * (p.1 + 1) ^ 2 ≠ 0
          positivity).sub
        (continuousOn_const.div (continuous_const.mul
          (continuous_fst.add continuous_const)).continuousOn
          fun p hp ↦ by
            have hp1 : 0 < p.1 := hp.1
            change 2 * (p.1 + 1) ≠ 0
            positivity)
    exact continuousOn_const.mul (hcoef.mul
      (continuousOn_heatKernel_shift (s := Ioi 0) (a := 1) fun t ht ↦ by
        have ht0 : 0 < t := ht
        linarith))
  have hfut : u (1 + 1) 0 - (0 : ℝ) < η := by
    rw [sub_zero]
    have hle := (heatKernel_two_le_inv_four_pi (by norm_num : (1 : ℝ) ≤ 1 + 1 + 1) 0).trans hinv_le
    have hcu : u (1 + 1) 0 ≤ c := by simpa [u] using mul_le_of_le_one_right hc0.le hle
    linarith [min_le_right 1 (η / 2)]
  have hres := hbound (fun _ ↦ 0) u (fun _ _ ↦ 0)
    ((LipschitzWith.const 0).weaken zero_le_one)
    (fun _ _ ↦ by simp) hu_c continuousOn_const hu_bdd (fun _ _ _ ↦ by simp)
    hu_c2 (fun _ _ ↦ contDiff_const) (fun t ht y ↦ (hu_dt t ht y).differentiableAt)
    (fun _ _ _ ↦ differentiableAt_const _) hu_dtc
    (by
      have heq : EqOn (fun p : ℝ × E ↦ deriv (fun _ : ℝ ↦ (0 : ℝ)) p.1)
          (fun _ ↦ 0) (Ioi 0 ×ˢ univ) := fun _ _ ↦ deriv_const _ _
      exact continuousOn_const.congr heq)
    (fun t ht y ↦ by rw [(hu_dt t ht y).deriv, add_zero])
    (fun _ _ _ ↦ by rw [deriv_const, laplacian_const, Pi.zero_apply, add_zero])
    (fun t ht y ↦ mul_nonneg hc0.le (heatKernel_pos (by linarith) y).le)
    1 le_rfl 0 hfut
  simp only [sub_zero] at hfut hres
  have hfut2 : u 2 0 < η := by simpa [one_add_one_eq_two] using hfut
  exact ⟨η, hη, u, hfut2, hres.1, hres.2⟩

end Witnesses

end TauCeti.PDE

end

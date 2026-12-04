/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.HeatConv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ParametricIntegral
/-!
# Heat Semigroup and Global Energy Identities

This module establishes the semigroup and $L^2$ energy dissipation identities for the Gaussian heat
extension $u_f(x, t) = (K_t * f)(x)$ of a Gaussian-decay function $f : \mathbb{R}^n \to \mathbb{R}$:

1. **Semigroup identities (`heatConv_semigroup`, `heatConvDx_semigroup`,
   `heatConvDt_semigroup`)**: allowing higher-order energy identities without fourth derivatives.
2. **Energy identities (`hasDerivAt_heatE0`, `hasDerivAt_heatE1`,
   `integral_sum_heatConvDxx_sq_eq`, `heatConv_gaussian_carleson_le`)**: exact dissipation
   identities and $(t - a)^k$-weighted Carleson integral bounds for Gaussian-decay initial data.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Set Filter Topology Real

namespace MeasureTheory

/-! ## 1. Semigroup Properties -/

section HeatSemigroup

/-- Semigroup property for heat convolution: $K_s * (K_{t_0} * f) = K_{t_0 + s} * f$. -/
theorem heatConv_semigroup {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) {t₀ s : ℝ} (ht₀ : 0 < t₀) (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatConv n (fun y ↦ heatConv n f y t₀) x s = heatConv n f x (t₀ + s) := by
  rcases hf with ⟨hcont, C_f, b_f, hCf, hbf, hf_bd⟩
  simp only [heatConv_def]
  have hpush : (fun y : EuclideanSpace ℝ (Fin n) ↦
      heatKernel n s (x - y) * ∫ z, heatKernel n t₀ (y - z) * f z) =
      fun y ↦ ∫ z, heatKernel n s (x - y) * (heatKernel n t₀ (y - z) * f z) := by
    ext y; exact (integral_const_mul _ _).symm
  rw [hpush]
  have hint_prod : Integrable (Function.uncurry fun y z : EuclideanSpace ℝ (Fin n) ↦
      heatKernel n s (x - y) * (heatKernel n t₀ (y - z) * f z)) (volume.prod volume) := by
    have hK_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ heatKernel n s (x - y)) :=
      (integrable_heatKernel hs).comp_sub_left x
    have hf_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
        ((√(4 * Real.pi * t₀))⁻¹ ^ n * C_f) * Real.exp (-b_f * ‖z‖ ^ 2)) :=
      (integrable_exp_neg_mul_norm_sq (n := n) hbf).const_mul _
    have hdom := hK_int.mul_prod hf_int
    have haesm : AEStronglyMeasurable (Function.uncurry fun y z : EuclideanSpace ℝ (Fin n) ↦
        heatKernel n s (x - y) * (heatKernel n t₀ (y - z) * f z)) (volume.prod volume) := by
      simp only [heatKernel_def]; fun_prop
    refine hdom.mono' haesm (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (heatKernel_pos hs _),
      abs_of_pos (heatKernel_pos ht₀ _)]
    have hKt0 : heatKernel n t₀ (p.1 - p.2) ≤ (√(4 * Real.pi * t₀))⁻¹ ^ n := by
      rw [heatKernel_def]
      have hexp : Real.exp (-(‖p.1 - p.2‖ ^ 2) / (4 * t₀)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have : 0 ≤ ‖p.1 - p.2‖ ^ 2 / (4 * t₀) := by positivity
          have hr : -(‖p.1 - p.2‖ ^ 2) / (4 * t₀) = -(‖p.1 - p.2‖ ^ 2 / (4 * t₀)) := by ring
          linarith)
      have hc : 0 ≤ (√(4 * Real.pi * t₀))⁻¹ ^ n := by positivity
      nlinarith
    have h1 := hf_bd p.2
    have hKs := heatKernel_nonneg hs (x - p.1)
    calc heatKernel n s (x - p.1) * (heatKernel n t₀ (p.1 - p.2) * |f p.2|)
        ≤ heatKernel n s (x - p.1) *
            ((√(4 * Real.pi * t₀))⁻¹ ^ n * (C_f * Real.exp (-b_f * ‖p.2‖ ^ 2))) := by gcongr
      _ = _ := by ring
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  have hmul : (fun y : EuclideanSpace ℝ (Fin n) ↦
      heatKernel n s (x - y) * (heatKernel n t₀ (y - z) * f z)) =
      fun y ↦ (heatKernel n s (x - y) * heatKernel n t₀ (y - z)) * f z := by ext y; ring
  dsimp only
  rw [hmul, integral_mul_const]
  congr 1
  have hsub := integral_sub_right_eq_self (μ := volume)
    (fun w : EuclideanSpace ℝ (Fin n) ↦
      heatKernel n s ((x - z) - w) * heatKernel n t₀ w) z
  have harg : (fun y : EuclideanSpace ℝ (Fin n) ↦
      heatKernel n s (x - y) * heatKernel n t₀ (y - z)) =
      fun y ↦ heatKernel n s ((x - z) - (y - z)) * heatKernel n t₀ (y - z) := by
    ext y; congr 2; abel
  rw [harg, hsub, integral_heatKernel_conv hs ht₀ (x - z), add_comm s t₀]

/-- Semigroup property for spatial derivatives:
$K_s * (\partial_j (K_{t_0} * f)) = \partial_j (K_{t_0 + s} * f)$. -/
theorem heatConvDx_semigroup {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) (j : Fin n) {t₀ s : ℝ} (ht₀ : 0 < t₀) (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatConv n (fun y ↦ heatConvDx n f j y t₀) x s = heatConvDx n f j x (t₀ + s) := by
  obtain ⟨M, β, hM, hβ, hbd⟩ := gaussian_bound_heatConvDx hf j ht₀ le_rfl
  have hK_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ heatKernel n s (x - y) * M) :=
    ((integrable_heatKernel hs).comp_sub_left x).mul_const M
  have hLHS : HasDerivAt
      (fun h : ℝ ↦ ∫ y, heatKernel n s (x - y) *
        heatConv n f (y + h • EuclideanSpace.single j (1 : ℝ)) t₀)
      (heatConv n (fun y ↦ heatConvDx n f j y t₀) x s) 0 := by
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun h y ↦ heatKernel n s (x - y) *
        heatConv n f (y + h • EuclideanSpace.single j (1 : ℝ)) t₀)
      (F' := fun h y ↦ heatKernel n s (x - y) *
        heatConvDx n f j (y + h • EuclideanSpace.single j (1 : ℝ)) t₀)
      (x₀ := (0 : ℝ)) (s := univ) univ_mem
      (Filter.Eventually.of_forall fun h ↦ by
        have hc1 : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ heatKernel n s (x - y)) := by
          simp only [heatKernel_def]; fun_prop
        have hc2 : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
            heatConv n f (y + h • EuclideanSpace.single j (1 : ℝ)) t₀) :=
          continuous_iff_continuousAt.mpr fun y ↦
            (continuousAt_heatConv hf.hasLinearGrowth _ ht₀).comp
              (f := fun z : EuclideanSpace ℝ (Fin n) ↦
                (z + h • EuclideanSpace.single j (1 : ℝ), t₀))
              ((continuous_id.add continuous_const).prodMk continuous_const).continuousAt
        exact (hc1.mul hc2).aestronglyMeasurable)
      (by
        simpa [zero_smul, add_zero] using
          integrable_heatKernel_mul (by
            obtain ⟨M0, β0, hM0, hβ0, hbd0⟩ := gaussian_bound_heatConv hf ht₀ le_rfl
            exact HasGaussianDecay.hasLinearGrowth ⟨continuous_iff_continuousAt.mpr fun y ↦
              (continuousAt_heatConv hf.hasLinearGrowth y ht₀).comp
                (f := fun z : EuclideanSpace ℝ (Fin n) ↦ (z, t₀))
                (continuous_id.prodMk continuous_const).continuousAt,
              M0, β0, hM0, hβ0, fun y ↦ hbd0 y t₀ ⟨le_rfl, le_rfl⟩⟩) x hs)
      (by
        have hc1 : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ heatKernel n s (x - y)) := by
          simp only [heatKernel_def]; fun_prop
        have hc2 : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
            heatConvDx n f j (y + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) t₀) := by
          simpa using (hasGaussianDecay_heatConvDx hf j ht₀).1
        exact (hc1.mul hc2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y h _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos hs _)]
        have h1 := hbd (y + h • EuclideanSpace.single j (1 : ℝ)) t₀ ⟨le_rfl, le_rfl⟩
        have hexp : Real.exp (-β * ‖y + h • EuclideanSpace.single j (1 : ℝ)‖ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (by nlinarith [sq_nonneg ‖y + h • EuclideanSpace.single j (1 : ℝ)‖])
        have hle : |heatConvDx n f j (y + h • EuclideanSpace.single j (1 : ℝ)) t₀| ≤ M := by
          nlinarith
        exact mul_le_mul_of_nonneg_left hle (heatKernel_nonneg hs _))
      hK_int
      (Filter.Eventually.of_forall fun y h _ ↦ by
        have h0 : HasDerivAt
            (fun u : ℝ ↦ heatConv n f ((y + h • EuclideanSpace.single j (1 : ℝ)) +
              u • EuclideanSpace.single j (1 : ℝ)) t₀)
            (heatConvDx n f j (y + h • EuclideanSpace.single j (1 : ℝ)) t₀)
            ((fun u : ℝ ↦ u - h) h) := by
          simpa [sub_self] using hasDerivAt_heatConv_coord hf.hasLinearGrowth j
            (y + h • EuclideanSpace.single j (1 : ℝ)) ht₀
        have hcomp := HasDerivAt.comp (h := fun u : ℝ ↦ u - h) h h0 ((hasDerivAt_id' h).sub_const h)
        have h1 : HasDerivAt
            (fun u : ℝ ↦ heatConv n f (y + u • EuclideanSpace.single j (1 : ℝ)) t₀)
            (heatConvDx n f j (y + h • EuclideanSpace.single j (1 : ℝ)) t₀) h := by
          simpa only [Function.comp_def, mul_one] using hcomp.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun u ↦ by
              dsimp only [Function.comp_def]; congr 1; rw [sub_smul]; abel)
        exact h1.const_mul _)
    simpa [heatConv_def, zero_smul, add_zero] using hres.2
  have heq : (fun h : ℝ ↦ ∫ y, heatKernel n s (x - y) *
      heatConv n f (y + h • EuclideanSpace.single j (1 : ℝ)) t₀) =
      fun h : ℝ ↦ heatConv n f (x + h • EuclideanSpace.single j (1 : ℝ)) (t₀ + s) := by
    ext h
    have hshift := integral_add_right_eq_self (μ := volume)
      (fun u : EuclideanSpace ℝ (Fin n) ↦
        heatKernel n s ((x + h • EuclideanSpace.single j (1 : ℝ)) - u) * heatConv n f u t₀)
      (h • EuclideanSpace.single j (1 : ℝ))
    have hrew : (fun y : EuclideanSpace ℝ (Fin n) ↦
        heatKernel n s (x - y) * heatConv n f (y + h • EuclideanSpace.single j (1 : ℝ)) t₀) =
        fun y ↦ heatKernel n s ((x + h • EuclideanSpace.single j (1 : ℝ)) -
          (y + h • EuclideanSpace.single j (1 : ℝ))) *
          heatConv n f (y + h • EuclideanSpace.single j (1 : ℝ)) t₀ := by
      ext y; congr 2; abel
    rw [hrew, hshift]
    exact heatConv_semigroup hf ht₀ hs (x + h • EuclideanSpace.single j (1 : ℝ))
  rw [heq] at hLHS
  exact hLHS.unique (hasDerivAt_heatConv_coord hf.hasLinearGrowth j x (by linarith))

/-- Semigroup property for time derivatives:
$K_s * (\partial_t (K_{t_0} * f)) = \partial_t (K_{t_0 + s} * f)$. -/
theorem heatConvDt_semigroup {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) {t₀ s : ℝ} (ht₀ : 0 < t₀) (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatConv n (fun y ↦ heatConvDt n f y t₀) x s = heatConvDt n f x (t₀ + s) := by
  obtain ⟨M, β, hM, hβ, hbd⟩ := gaussian_bound_heatConvDt hf
    (t₁ := t₀ / 2) (t₂ := 3 * t₀ / 2) (by positivity) (by linarith)
  have hK_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ heatKernel n s (x - y) * M) :=
    ((integrable_heatKernel hs).comp_sub_left x).mul_const M
  have hLHS : HasDerivAt
      (fun τ : ℝ ↦ ∫ y, heatKernel n s (x - y) * heatConv n f y τ)
      (heatConv n (fun y ↦ heatConvDt n f y t₀) x s) t₀ := by
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun τ y ↦ heatKernel n s (x - y) * heatConv n f y τ)
      (F' := fun τ y ↦ heatKernel n s (x - y) * heatConvDt n f y τ)
      (x₀ := t₀) (s := Ioo (t₀ / 2) (3 * t₀ / 2))
      (Ioo_mem_nhds (by linarith) (by linarith))
      (by
        filter_upwards [Ioi_mem_nhds ht₀] with τ hτ
        have hc1 : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ heatKernel n s (x - y)) := by
          simp only [heatKernel_def]; fun_prop
        have hc2 : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ heatConv n f y τ) :=
          continuous_iff_continuousAt.mpr fun y ↦
            (continuousAt_heatConv hf.hasLinearGrowth y hτ).comp
              (f := fun z : EuclideanSpace ℝ (Fin n) ↦ (z, τ))
              (continuous_id.prodMk continuous_const).continuousAt
        exact (hc1.mul hc2).aestronglyMeasurable)
      (integrable_heatKernel_mul (by
        obtain ⟨M0, β0, hM0, hβ0, hbd0⟩ := gaussian_bound_heatConv hf ht₀ le_rfl
        exact HasGaussianDecay.hasLinearGrowth ⟨continuous_iff_continuousAt.mpr fun y ↦
          (continuousAt_heatConv hf.hasLinearGrowth y ht₀).comp
            (f := fun z : EuclideanSpace ℝ (Fin n) ↦ (z, t₀))
            (continuous_id.prodMk continuous_const).continuousAt,
          M0, β0, hM0, hβ0, fun y ↦ hbd0 y t₀ ⟨le_rfl, le_rfl⟩⟩) x hs)
      (by
        have hc1 : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ heatKernel n s (x - y)) := by
          simp only [heatKernel_def]; fun_prop
        exact (hc1.mul (hasGaussianDecay_heatConvDt hf ht₀).1).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y τ hτ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos hs _)]
        have h1 := hbd y τ ⟨hτ.1.le, hτ.2.le⟩
        have hexp : Real.exp (-β * ‖y‖ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y‖])
        have hle : |heatConvDt n f y τ| ≤ M := by nlinarith
        exact mul_le_mul_of_nonneg_left hle (heatKernel_nonneg hs _))
      hK_int
      (Filter.Eventually.of_forall fun y τ hτ ↦
        (hasDerivAt_heatConv_time hf.hasLinearGrowth y (by linarith [hτ.1])).const_mul _)
    exact hres.2
  have hRHS : HasDerivAt (fun τ : ℝ ↦ heatConv n f x (τ + s))
      (heatConvDt n f x (t₀ + s)) t₀ := by
    have h0 := hasDerivAt_heatConv_time hf.hasLinearGrowth x (t := t₀ + s) (by linarith)
    simpa only [Function.comp_def, mul_one] using
      HasDerivAt.comp (h := fun τ : ℝ ↦ τ + s) t₀ h0 ((hasDerivAt_id' t₀).add_const s)
  have hev : (fun τ : ℝ ↦ ∫ y, heatKernel n s (x - y) * heatConv n f y τ) =ᶠ[𝓝 t₀]
      fun τ : ℝ ↦ heatConv n f x (τ + s) := by
    filter_upwards [Ioi_mem_nhds ht₀] with τ hτ
    exact heatConv_semigroup hf hτ hs x
  exact (hLHS.congr_of_eventuallyEq hev.symm).unique hRHS

theorem heatConvDx_heatConvDx_semigroup {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) (j i : Fin n) {t₀ s : ℝ} (ht₀ : 0 < t₀) (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatConvDx n (fun y ↦ heatConvDx n f j y t₀) i x s = heatConvDxx n f j i x (t₀ + s) := by
  have h1 := hasDerivAt_heatConv_coord (hasGaussianDecay_heatConvDx hf j ht₀).hasLinearGrowth
    i x hs
  have h2 := hasDerivAt_heatConvDx_coord hf.hasLinearGrowth j i x (by linarith : 0 < t₀ + s)
  have heq : (fun h : ℝ ↦ heatConv n (fun y ↦ heatConvDx n f j y t₀)
      (x + h • EuclideanSpace.single i (1 : ℝ)) s) =
      fun h ↦ heatConvDx n f j (x + h • EuclideanSpace.single i (1 : ℝ)) (t₀ + s) :=
    funext fun h ↦ heatConvDx_semigroup hf j ht₀ hs _
  rw [heq] at h1
  exact h1.unique h2

theorem heatConvDx_heatConvDt_semigroup {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) (i : Fin n) {t₀ s : ℝ} (ht₀ : 0 < t₀) (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatConvDx n (fun y ↦ heatConvDt n f y t₀) i x s = heatConvDxt n f i x (t₀ + s) := by
  have h1 := hasDerivAt_heatConv_coord (hasGaussianDecay_heatConvDt hf ht₀).hasLinearGrowth
    i x hs
  have h2 := hasDerivAt_heatConvDt_coord hf.hasLinearGrowth i x (by linarith : 0 < t₀ + s)
  have heq : (fun h : ℝ ↦ heatConv n (fun y ↦ heatConvDt n f y t₀)
      (x + h • EuclideanSpace.single i (1 : ℝ)) s) =
      fun h ↦ heatConvDt n f (x + h • EuclideanSpace.single i (1 : ℝ)) (t₀ + s) :=
    funext fun h ↦ heatConvDt_semigroup hf ht₀ hs _
  rw [heq] at h1
  exact h1.unique h2

theorem heatConvDt_heatConvDt_semigroup {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) {t₀ s : ℝ} (ht₀ : 0 < t₀) (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatConvDt n (fun y ↦ heatConvDt n f y t₀) x s = heatConvDtt n f x (t₀ + s) := by
  have h1 := hasDerivAt_heatConv_time (hasGaussianDecay_heatConvDt hf ht₀).hasLinearGrowth x hs
  have h2 : HasDerivAt (fun τ : ℝ ↦ heatConvDt n f x (t₀ + τ)) (heatConvDtt n f x (t₀ + s)) s := by
    have h0 := hasDerivAt_heatConvDt_time hf.hasLinearGrowth x (t := t₀ + s) (by linarith)
    have hlin : HasDerivAt (fun τ : ℝ ↦ t₀ + τ) 1 s := by
      simpa using (hasDerivAt_const s t₀).fun_add (hasDerivAt_id' s)
    simpa only [Function.comp_def, mul_one] using
      HasDerivAt.comp (h := fun τ : ℝ ↦ t₀ + τ) s h0 hlin
  have hev : (fun τ : ℝ ↦ heatConv n (fun y ↦ heatConvDt n f y t₀) x τ) =ᶠ[𝓝 s]
      fun τ ↦ heatConvDt n f x (t₀ + τ) := by
    filter_upwards [Ioi_mem_nhds hs] with τ hτ
    exact heatConvDt_semigroup hf ht₀ hτ x
  exact (h1.congr_of_eventuallyEq hev.symm).unique h2

end HeatSemigroup

/-! ## 2. Energy Identities and Weighted Carleson Integrals -/

section HeatEnergy

/-- Zeroth-order heat energy $E_0(f, t) = \int_{\mathbb{R}^n} (K_t * f)(x)^2\,dx$. -/
noncomputable def heatE0 (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n), (heatConv n f x t) ^ 2

/-- First-order Dirichlet energy
$E_1(f, t) = \int_{\mathbb{R}^n} \sum_i (\partial_i(K_t * f))^2$. -/
noncomputable def heatE1 (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, (heatConvDx n f i x t) ^ 2

/-- Time-derivative energy $E_0(\partial_t u, t) = \int_{\mathbb{R}^n} (\partial_t(K_t * f))^2$. -/
noncomputable def heatE0Dt (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n), (heatConvDt n f x t) ^ 2

theorem heatE0_def (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    heatE0 n f t = ∫ x : EuclideanSpace ℝ (Fin n), (heatConv n f x t) ^ 2 := rfl

theorem heatE1_def (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    heatE1 n f t = ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, (heatConvDx n f i x t) ^ 2 := rfl

theorem heatE0Dt_def (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    heatE0Dt n f t = ∫ x : EuclideanSpace ℝ (Fin n), (heatConvDt n f x t) ^ 2 := rfl

@[simp] theorem heatE0_zero_fun (n : ℕ) (t : ℝ) : heatE0 n (fun _ ↦ 0) t = 0 := by
  simp [heatE0]

@[simp] theorem heatE1_zero_fun (n : ℕ) (t : ℝ) : heatE1 n (fun _ ↦ 0) t = 0 := by
  simp [heatE1]

@[simp] theorem heatE0Dt_zero_fun (n : ℕ) (t : ℝ) : heatE0Dt n (fun _ ↦ 0) t = 0 := by
  simp [heatE0Dt]

private lemma integrable_mul_of_gaussian {n : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {M₁ M₂ β₁ β₂ : ℝ} (hc₁ : Continuous g₁) (hc₂ : Continuous g₂)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (h1 : ∀ x, |g₁ x| ≤ M₁ * Real.exp (-β₁ * ‖x‖ ^ 2))
    (h2 : ∀ x, |g₂ x| ≤ M₂ * Real.exp (-β₂ * ‖x‖ ^ 2)) :
    Integrable (fun x ↦ g₁ x * g₂ x) := by
  have hM₁ : 0 ≤ M₁ := by
    have h0 := h1 0; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, Real.exp_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hM₂ : 0 ≤ M₂ := by
    have h0 := h2 0; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, Real.exp_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hdom := (integrable_exp_neg_mul_norm_sq (n := n) (b := β₁ + β₂) (by positivity)).const_mul
    (M₁ * M₂)
  refine hdom.mono' (hc₁.mul hc₂).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |g₁ x| * |g₂ x|
      ≤ (M₁ * Real.exp (-β₁ * ‖x‖ ^ 2)) * (M₂ * Real.exp (-β₂ * ‖x‖ ^ 2)) :=
        mul_le_mul (h1 x) (h2 x) (abs_nonneg _) (by positivity)
    _ = M₁ * M₂ * Real.exp (-(β₁ + β₂) * ‖x‖ ^ 2) := by
        rw [show -(β₁ + β₂) * ‖x‖ ^ 2 = -β₁ * ‖x‖ ^ 2 + -β₂ * ‖x‖ ^ 2 by ring, Real.exp_add]; ring

private lemma continuous_heatConv_slice {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) {t : ℝ} (ht : 0 < t) :
    Continuous (fun x ↦ heatConv n f x t) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (continuousAt_heatConv hf x ht).comp (f := fun y ↦ (y, t))
      (continuous_id.prodMk continuous_const).continuousAt

private lemma continuous_heatConvDx_slice {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (i : Fin n) {t : ℝ} (ht : 0 < t) :
    Continuous (fun x ↦ heatConvDx n f i x t) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (continuousAt_heatConvDx hf i x ht).comp (f := fun y ↦ (y, t))
      (continuous_id.prodMk continuous_const).continuousAt

private lemma continuous_heatConvDxx_slice {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (i j : Fin n) {t : ℝ} (ht : 0 < t) :
    Continuous (fun x ↦ heatConvDxx n f i j x t) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (continuousAt_heatConvDxx hf i j x ht).comp (f := fun y ↦ (y, t))
      (continuous_id.prodMk continuous_const).continuousAt

private lemma continuous_heatConvDt_slice {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) {t : ℝ} (ht : 0 < t) :
    Continuous (fun x ↦ heatConvDt n f x t) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (continuousAt_heatConvDt hf x ht).comp (f := fun y ↦ (y, t))
      (continuous_id.prodMk continuous_const).continuousAt

private lemma continuous_heatConvDxt_slice {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (i : Fin n) {t : ℝ} (ht : 0 < t) :
    Continuous (fun x ↦ heatConvDxt n f i x t) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (continuousAt_heatConvDxt hf i x ht).comp (f := fun y ↦ (y, t))
      (continuous_id.prodMk continuous_const).continuousAt

/-- Energy identity 1: $\frac{d}{dt} E_0(f, t) = -2 E_1(f, t)$. -/
theorem hasDerivAt_heatE0 {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (heatE0 n f) (-2 * heatE1 n f t) t := by
  have ht1 : 0 < t / 2 := by positivity
  obtain ⟨M₀, β₀, hM₀, hβ₀, hbd₀⟩ :=
    gaussian_bound_heatConv hf ht1 (by linarith : t / 2 ≤ 3 * t / 2)
  obtain ⟨Mt, βt, hMt, hβt, hbdt⟩ := gaussian_bound_heatConvDt hf ht1
    (by linarith : t / 2 ≤ 3 * t / 2)
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (2 * M₀ * Mt) * Real.exp (-(β₀ + βt) * ‖x‖ ^ 2)) :=
    (integrable_exp_neg_mul_norm_sq (n := n) (b := β₀ + βt) (by positivity)).const_mul _
  have hdiff : HasDerivAt (heatE0 n f)
      (∫ x, 2 * heatConv n f x t * heatConvDt n f x t) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s x ↦ (heatConv n f x s) ^ 2)
      (F' := fun s x ↦ 2 * heatConv n f x s * heatConvDt n f x s)
      (x₀ := t) (s := Ioo (t / 2) (3 * t / 2)) (Ioo_mem_nhds (by linarith) (by linarith))
      (by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact ((continuous_heatConv_slice hf.hasLinearGrowth hs).pow 2).aestronglyMeasurable)
      (by
        have h := integrable_mul_of_gaussian (continuous_heatConv_slice hf.hasLinearGrowth ht)
          (continuous_heatConv_slice hf.hasLinearGrowth ht) hβ₀ hβ₀
          (fun x ↦ hbd₀ x t ⟨by linarith, by linarith⟩)
          (fun x ↦ hbd₀ x t ⟨by linarith, by linarith⟩)
        simpa [sq] using h)
      (((continuous_heatConv_slice hf.hasLinearGrowth ht).const_mul 2).mul
        (continuous_heatConvDt_slice hf.hasLinearGrowth ht)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
        have h1 := hbd₀ x s ⟨hs.1.le, hs.2.le⟩
        have h2 := hbdt x s ⟨hs.1.le, hs.2.le⟩
        calc 2 * |heatConv n f x s| * |heatConvDt n f x s|
            ≤ 2 * (M₀ * Real.exp (-β₀ * ‖x‖ ^ 2)) * (Mt * Real.exp (-βt * ‖x‖ ^ 2)) := by gcongr
          _ = (2 * M₀ * Mt) * Real.exp (-(β₀ + βt) * ‖x‖ ^ 2) := by
              rw [show -(β₀ + βt) * ‖x‖ ^ 2 = -β₀ * ‖x‖ ^ 2 + -βt * ‖x‖ ^ 2 by ring,
                Real.exp_add]; ring)
      hdom
      (Filter.Eventually.of_forall fun x s hs ↦ by
        have hd := hasDerivAt_heatConv_time hf.hasLinearGrowth x (lt_trans ht1 hs.1)
        convert hd.fun_pow 2 using 1; ring)).2
  convert hdiff using 1
  have hterm_int : ∀ i : Fin n,
      Integrable (fun x ↦ heatConv n f x t * heatConvDxx n f i i x t) := fun i ↦ by
    obtain ⟨Mi, βi, _, hβi, hbdi⟩ := gaussian_bound_heatConvDxx hf i i ht le_rfl
    exact integrable_mul_of_gaussian (continuous_heatConv_slice hf.hasLinearGrowth ht)
      (continuous_heatConvDxx_slice hf.hasLinearGrowth i i ht) hβ₀ hβi
      (fun x ↦ hbd₀ x t ⟨by linarith, by linarith⟩) (fun x ↦ hbdi x t ⟨le_rfl, le_rfl⟩)
  have hdx_int : ∀ i : Fin n, Integrable (fun x ↦ (heatConvDx n f i x t) ^ 2) := fun i ↦ by
    obtain ⟨Mi, βi, _, hβi, hbdi⟩ := gaussian_bound_heatConvDx hf i ht le_rfl
    simpa [sq] using integrable_mul_of_gaussian
      (continuous_heatConvDx_slice hf.hasLinearGrowth i ht)
      (continuous_heatConvDx_slice hf.hasLinearGrowth i ht) hβi hβi
      (fun x ↦ hbdi x t ⟨le_rfl, le_rfl⟩) (fun x ↦ hbdi x t ⟨le_rfl, le_rfl⟩)
  have hibp : ∀ i : Fin n,
      ∫ x, heatConv n f x t * heatConvDxx n f i i x t =
        -(∫ x, (heatConvDx n f i x t) ^ 2) := fun i ↦ by
    obtain ⟨Mi, βi, _, hβi, hbdi⟩ := gaussian_bound_heatConvDx hf i ht le_rfl
    have h12 := integrable_mul_of_gaussian (continuous_heatConv_slice hf.hasLinearGrowth ht)
      (continuous_heatConvDx_slice hf.hasLinearGrowth i ht) hβ₀ hβi
      (fun x ↦ hbd₀ x t ⟨by linarith, by linarith⟩) (fun x ↦ hbdi x t ⟨le_rfl, le_rfl⟩)
    have hsq : (fun x ↦ heatConvDx n f i x t * heatConvDx n f i x t) =
        fun x ↦ (heatConvDx n f i x t) ^ 2 := funext fun x ↦ (sq _).symm
    have hres := integral_mul_partial_eq_neg i h12 (by rw [hsq]; exact hdx_int i) (hterm_int i)
      (fun x ↦ hasDerivAt_heatConv_coord hf.hasLinearGrowth i x ht)
      (fun x ↦ hasDerivAt_heatConvDx_coord hf.hasLinearGrowth i i x ht)
    rw [hsq] at hres
    linarith
  have hrew : (fun x : EuclideanSpace ℝ (Fin n) ↦ 2 * heatConv n f x t * heatConvDt n f x t) =
      fun x ↦ 2 * ∑ i : Fin n, heatConv n f x t * heatConvDxx n f i i x t := by
    ext x
    rw [← Finset.mul_sum, sum_heatConvDxx_diag_eq_heatConvDt hf.hasLinearGrowth x ht]; ring
  rw [hrew, integral_const_mul, integral_finsetSum _ fun i _ ↦ hterm_int i]
  simp_rw [hibp, Finset.sum_neg_distrib]
  unfold heatE1
  rw [integral_finsetSum _ fun i _ ↦ hdx_int i]
  ring

/-- Energy identity 2: $\frac{d}{dt} E_1(f, t) = -2 E_0(\partial_t u, t)$. -/
theorem hasDerivAt_heatE1 {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (heatE1 n f) (-2 * heatE0Dt n f t) t := by
  have ht1 : 0 < t / 2 := by positivity
  have hcoord : ∀ i : Fin n,
      HasDerivAt (fun s : ℝ ↦ ∫ x, (heatConvDx n f i x s) ^ 2)
        (∫ x, 2 * heatConvDx n f i x t * heatConvDxt n f i x t) t := fun i ↦ by
    obtain ⟨M₁, β₁, hM₁, hβ₁, hbd₁⟩ := gaussian_bound_heatConvDx hf i ht1
      (by linarith : t / 2 ≤ 3 * t / 2)
    obtain ⟨M₂, β₂, hM₂, hβ₂, hbd₂⟩ := gaussian_bound_heatConvDxt hf i ht1
      (by linarith : t / 2 ≤ 3 * t / 2)
    have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (2 * M₁ * M₂) * Real.exp (-(β₁ + β₂) * ‖x‖ ^ 2)) :=
      (integrable_exp_neg_mul_norm_sq (n := n) (b := β₁ + β₂) (by positivity)).const_mul _
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s x ↦ (heatConvDx n f i x s) ^ 2)
      (F' := fun s x ↦ 2 * heatConvDx n f i x s * heatConvDxt n f i x s)
      (x₀ := t) (s := Ioo (t / 2) (3 * t / 2)) (Ioo_mem_nhds (by linarith) (by linarith))
      (by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact ((continuous_heatConvDx_slice hf.hasLinearGrowth i hs).pow 2).aestronglyMeasurable)
      (by
        simpa [sq] using integrable_mul_of_gaussian
          (continuous_heatConvDx_slice hf.hasLinearGrowth i ht)
          (continuous_heatConvDx_slice hf.hasLinearGrowth i ht) hβ₁ hβ₁
          (fun x ↦ hbd₁ x t ⟨by linarith, by linarith⟩)
          (fun x ↦ hbd₁ x t ⟨by linarith, by linarith⟩))
      (((continuous_heatConvDx_slice hf.hasLinearGrowth i ht).const_mul 2).mul
        (continuous_heatConvDxt_slice hf.hasLinearGrowth i ht)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
        have h1 := hbd₁ x s ⟨hs.1.le, hs.2.le⟩
        have h2 := hbd₂ x s ⟨hs.1.le, hs.2.le⟩
        calc 2 * |heatConvDx n f i x s| * |heatConvDxt n f i x s|
            ≤ 2 * (M₁ * Real.exp (-β₁ * ‖x‖ ^ 2)) * (M₂ * Real.exp (-β₂ * ‖x‖ ^ 2)) := by gcongr
          _ = (2 * M₁ * M₂) * Real.exp (-(β₁ + β₂) * ‖x‖ ^ 2) := by
              rw [show -(β₁ + β₂) * ‖x‖ ^ 2 = -β₁ * ‖x‖ ^ 2 + -β₂ * ‖x‖ ^ 2 by ring,
                Real.exp_add]; ring)
      hdom
      (Filter.Eventually.of_forall fun x s hs ↦ by
        have hd := hasDerivAt_heatConvDx_time hf.hasLinearGrowth i x (lt_trans ht1 hs.1)
        convert hd.fun_pow 2 using 1; ring)).2
  have hsum_deriv : HasDerivAt (fun s : ℝ ↦ ∑ i : Fin n, ∫ x, (heatConvDx n f i x s) ^ 2)
      (∑ i : Fin n, ∫ x, 2 * heatConvDx n f i x t * heatConvDxt n f i x t) t :=
    HasDerivAt.fun_sum fun i _ ↦ hcoord i
  have hev : (fun s : ℝ ↦ ∑ i : Fin n, ∫ x, (heatConvDx n f i x s) ^ 2) =ᶠ[𝓝 t] heatE1 n f := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    unfold heatE1
    rw [integral_finsetSum _ fun i _ ↦ by
      obtain ⟨Mi, βi, _, hβi, hbdi⟩ := gaussian_bound_heatConvDx hf i hs le_rfl
      simpa [sq] using integrable_mul_of_gaussian
        (continuous_heatConvDx_slice hf.hasLinearGrowth i hs)
        (continuous_heatConvDx_slice hf.hasLinearGrowth i hs) hβi hβi
        (fun x ↦ hbdi x s ⟨le_rfl, le_rfl⟩) (fun x ↦ hbdi x s ⟨le_rfl, le_rfl⟩)]
  have hdiff := hsum_deriv.congr_of_eventuallyEq hev.symm
  convert hdiff using 1
  obtain ⟨Mt, βt, _, hβt, hbdt⟩ := gaussian_bound_heatConvDt hf ht le_rfl
  have hterm_int : ∀ i : Fin n,
      Integrable (fun x ↦ heatConvDxx n f i i x t * heatConvDt n f x t) := fun i ↦ by
    obtain ⟨Mi, βi, _, hβi, hbdi⟩ := gaussian_bound_heatConvDxx hf i i ht le_rfl
    exact integrable_mul_of_gaussian (continuous_heatConvDxx_slice hf.hasLinearGrowth i i ht)
      (continuous_heatConvDt_slice hf.hasLinearGrowth ht) hβi hβt
      (fun x ↦ hbdi x t ⟨le_rfl, le_rfl⟩) (fun x ↦ hbdt x t ⟨le_rfl, le_rfl⟩)
  have hibp : ∀ i : Fin n,
      ∫ x, 2 * heatConvDx n f i x t * heatConvDxt n f i x t =
        -2 * ∫ x, heatConvDxx n f i i x t * heatConvDt n f x t := fun i ↦ by
    obtain ⟨M₁, β₁, _, hβ₁, hbd₁⟩ := gaussian_bound_heatConvDx hf i ht le_rfl
    obtain ⟨M₂, β₂, _, hβ₂, hbd₂⟩ := gaussian_bound_heatConvDxt hf i ht le_rfl
    have h12 := integrable_mul_of_gaussian (continuous_heatConvDx_slice hf.hasLinearGrowth i ht)
      (continuous_heatConvDt_slice hf.hasLinearGrowth ht) hβ₁ hβt
      (fun x ↦ hbd₁ x t ⟨le_rfl, le_rfl⟩) (fun x ↦ hbdt x t ⟨le_rfl, le_rfl⟩)
    have hf1g2 := integrable_mul_of_gaussian (continuous_heatConvDx_slice hf.hasLinearGrowth i ht)
      (continuous_heatConvDxt_slice hf.hasLinearGrowth i ht) hβ₁ hβ₂
      (fun x ↦ hbd₁ x t ⟨le_rfl, le_rfl⟩) (fun x ↦ hbd₂ x t ⟨le_rfl, le_rfl⟩)
    have hres := integral_mul_partial_eq_neg i h12 (hterm_int i) hf1g2
      (fun x ↦ hasDerivAt_heatConvDx_coord hf.hasLinearGrowth i i x ht)
      (fun x ↦ hasDerivAt_heatConvDt_coord hf.hasLinearGrowth i x ht)
    have hrew : (fun x ↦ 2 * heatConvDx n f i x t * heatConvDxt n f i x t) =
        fun x ↦ 2 * (heatConvDx n f i x t * heatConvDxt n f i x t) := by ext x; ring
    rw [hrew, integral_const_mul]; linarith
  simp_rw [hibp, ← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦ hterm_int i]
  congr 1
  unfold heatE0Dt
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← Finset.sum_mul, sum_heatConvDxx_diag_eq_heatConvDt hf.hasLinearGrowth x ht, sq]

/-- Hessian-to-Laplacian $L^2$ identity proved via semigroup differentiation (zero 3rd derivatives):
$\int \sum_{j, i} (\partial_i \partial_j u)^2 = \int (\partial_t u)^2$.
-/
theorem integral_sum_heatConvDxx_sq_eq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin n), ∑ j : Fin n, ∑ i : Fin n, (heatConvDxx n f j i x t) ^ 2 =
      heatE0Dt n f t := by
  set t₀ : ℝ := t / 2
  have ht₀ : 0 < t₀ := by positivity
  have hLHS : HasDerivAt
      (fun s : ℝ ↦ ∑ j : Fin n, heatE0 n (fun y ↦ heatConvDx n f j y t₀) s)
      (∑ j : Fin n, -2 * heatE1 n (fun y ↦ heatConvDx n f j y t₀) t₀) t₀ :=
    HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_heatE0 (hasGaussianDecay_heatConvDx hf j ht₀) ht₀
  have hRHS : HasDerivAt (fun s : ℝ ↦ heatE1 n f (t₀ + s)) (-2 * heatE0Dt n f (t₀ + t₀)) t₀ := by
    have h0 := hasDerivAt_heatE1 hf (t := t₀ + t₀) (by positivity)
    have hlin : HasDerivAt (fun s : ℝ ↦ t₀ + s) 1 t₀ := by
      simpa using (hasDerivAt_const t₀ t₀).fun_add (hasDerivAt_id' t₀)
    simpa only [Function.comp_def, mul_one] using
      HasDerivAt.comp (h := fun s : ℝ ↦ t₀ + s) t₀ h0 hlin
  have hev : (fun s : ℝ ↦ ∑ j : Fin n, heatE0 n (fun y ↦ heatConvDx n f j y t₀) s) =ᶠ[𝓝 t₀]
      fun s ↦ heatE1 n f (t₀ + s) := by
    filter_upwards [Ioi_mem_nhds ht₀] with s hs
    have hs_pos : 0 < s := hs
    have hts : 0 < t₀ + s := by linarith
    have hterm : ∀ j : Fin n,
        heatE0 n (fun y ↦ heatConvDx n f j y t₀) s =
          ∫ x, (heatConvDx n f j x (t₀ + s)) ^ 2 := fun j ↦ by
      unfold heatE0
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [heatConvDx_semigroup hf j ht₀ hs_pos x]
    simp_rw [hterm]
    unfold heatE1
    rw [integral_finsetSum _ fun j _ ↦ by
      obtain ⟨Mj, βj, _, hβj, hbdj⟩ := gaussian_bound_heatConvDx hf j hts le_rfl
      simpa [sq] using integrable_mul_of_gaussian
        (continuous_heatConvDx_slice hf.hasLinearGrowth j hts)
        (continuous_heatConvDx_slice hf.hasLinearGrowth j hts) hβj hβj
        (fun x ↦ hbdj x (t₀ + s) ⟨le_rfl, le_rfl⟩) (fun x ↦ hbdj x (t₀ + s) ⟨le_rfl, le_rfl⟩)]
  have heq := (hLHS.congr_of_eventuallyEq hev.symm).unique hRHS
  have ht_eq : t₀ + t₀ = t := by dsimp only [t₀]; ring
  rw [ht_eq] at heq
  have h1 : ∑ j : Fin n, heatE1 n (fun y ↦ heatConvDx n f j y t₀) t₀ =
      ∫ x : EuclideanSpace ℝ (Fin n),
        ∑ j : Fin n, ∑ i : Fin n, (heatConvDxx n f j i x t) ^ 2 := by
    have hinner : ∀ j : Fin n,
        heatE1 n (fun y ↦ heatConvDx n f j y t₀) t₀ =
          ∫ x, ∑ i : Fin n, (heatConvDxx n f j i x t) ^ 2 := fun j ↦ by
      unfold heatE1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [heatConvDx_heatConvDx_semigroup hf j i ht₀ ht₀ x, ht_eq]
    simp_rw [hinner]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ by
      obtain ⟨Mji, βji, _, hβji, hbdji⟩ := gaussian_bound_heatConvDxx hf j i ht le_rfl
      simpa [sq] using integrable_mul_of_gaussian
        (continuous_heatConvDxx_slice hf.hasLinearGrowth j i ht)
        (continuous_heatConvDxx_slice hf.hasLinearGrowth j i ht) hβji hβji
        (fun x ↦ hbdji x t ⟨le_rfl, le_rfl⟩) (fun x ↦ hbdji x t ⟨le_rfl, le_rfl⟩)]
  rw [← Finset.mul_sum, h1] at heq
  linarith

private lemma continuousOn_heatE0Dt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (heatE0Dt n f) (Icc a b) := by
  have ha2 : 0 < a / 2 := by positivity
  obtain ⟨M, β, hM, hβ, hbd⟩ := gaussian_bound_heatConvDt hf ha2 (by linarith : a / 2 ≤ b + 1)
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      M ^ 2 * Real.exp (-(2 * β) * ‖x‖ ^ 2)) :=
    (integrable_exp_neg_mul_norm_sq (n := n) (b := 2 * β) (by positivity)).const_mul _
  intro t₀ ht₀
  refine ContinuousAt.continuousWithinAt ?_
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le ha ht₀.1
  have hnhds : Ioo (a / 2) (b + 1) ∈ 𝓝 t₀ :=
    Ioo_mem_nhds (by linarith [ht₀.1]) (by linarith [ht₀.2])
  refine continuousAt_of_dominated (bound := fun x ↦ M ^ 2 * Real.exp (-(2 * β) * ‖x‖ ^ 2))
    ?_ ?_ hdom ?_
  · filter_upwards [hnhds] with s hs
    exact ((continuous_heatConvDt_slice hf.hasLinearGrowth (lt_trans ha2 hs.1)).pow
      2).aestronglyMeasurable
  · filter_upwards [hnhds] with s hs
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := hbd x s ⟨hs.1.le, hs.2.le⟩
    have h2 : (heatConvDt n f x s) ^ 2 = |heatConvDt n f x s| ^ 2 := (sq_abs _).symm
    rw [h2]
    calc |heatConvDt n f x s| ^ 2 ≤ (M * Real.exp (-β * ‖x‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = M ^ 2 * Real.exp (-(2 * β) * ‖x‖ ^ 2) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    exact ((continuousAt_heatConvDt hf.hasLinearGrowth x ht₀_pos).comp
      (f := fun s : ℝ ↦ (x, s)) (continuous_const.prodMk continuous_id).continuousAt).pow 2

private lemma continuousOn_heatE1 {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (heatE1 n f) (Icc a b) := by
  have hcont : ∀ t₀ ∈ Icc a b, ContinuousAt (heatE1 n f) t₀ := fun t₀ ht₀ ↦
    (hasDerivAt_heatE1 hf (lt_of_lt_of_le ha ht₀.1)).continuousAt
  exact fun t₀ ht₀ ↦ (hcont t₀ ht₀).continuousWithinAt

/-- Weighted energy integrals on `[a, b]` for any Gaussian-decay function `f`,
using semigroup shift at `a / 2` to avoid 4th derivatives. -/
theorem heatEnergy_carleson_integrals {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, heatE0Dt n f t ≤ (1 / 2 : ℝ) * heatE1 n f a) ∧
    (∫ t in a..b, (t - a) * (∫ x, ∑ i : Fin n, (heatConvDxt n f i x t) ^ 2) ≤
      (1 / 4 : ℝ) * heatE1 n f a) ∧
    (∫ t in a..b, (t - a) ^ 2 * (∫ x, (heatConvDtt n f x t) ^ 2) ≤
      (1 / 4 : ℝ) * heatE1 n f a) := by
  have h1 : ∫ t in a..b, heatE0Dt n f t ≤ (1 / 2 : ℝ) * heatE1 n f a := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := heatE1 n f) (f' := fun t ↦ -2 * heatE0Dt n f t)
      (fun t ht ↦ hasDerivAt_heatE1 hf
        (lt_of_lt_of_le ha (by rw [uIcc_of_le hab] at ht; exact ht.1)))
      (((continuousOn_heatE0Dt hf ha hab).const_mul (-2)).intervalIntegrable_of_Icc hab)
    rw [intervalIntegral.integral_const_mul] at hftc
    have hE1b : 0 ≤ heatE1 n f b := integral_nonneg fun x ↦
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    linarith
  set t₀ : ℝ := a / 2
  have ht₀ : 0 < t₀ := by positivity
  let hv : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ heatConvDt n f y t₀
  have hhv : HasGaussianDecay hv := hasGaussianDecay_heatConvDt hf ht₀
  have hE0_hv : ∀ t, t₀ < t → heatE0 n hv (t - t₀) = heatE0Dt n f t := fun t ht ↦ by
    unfold heatE0 heatE0Dt
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have h := heatConvDt_semigroup hf ht₀ (sub_pos.mpr ht) x
    rw [add_sub_cancel] at h; dsimp only [hv]; rw [h]
  have hE1_hv : ∀ t, t₀ < t →
      heatE1 n hv (t - t₀) = ∫ x, ∑ i : Fin n, (heatConvDxt n f i x t) ^ 2 := fun t ht ↦ by
    unfold heatE1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := heatConvDx_heatConvDt_semigroup hf i ht₀ (sub_pos.mpr ht) x
    rw [add_sub_cancel] at h; dsimp only [hv]; rw [h]
  have hE0Dt_hv : ∀ t, t₀ < t →
      heatE0Dt n hv (t - t₀) = ∫ x, (heatConvDtt n f x t) ^ 2 := fun t ht ↦ by
    unfold heatE0Dt
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have h := heatConvDt_heatConvDt_semigroup hf ht₀ (sub_pos.mpr ht) x
    rw [add_sub_cancel] at h; dsimp only [hv]; rw [h]
  have hcont_E1hv : ContinuousOn (fun t ↦ heatE1 n hv (t - t₀)) (Icc a b) := by
    have hsub : MapsTo (fun t ↦ t - t₀) (Icc a b) (Icc (a - t₀) (b - t₀)) :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (continuousOn_heatE1 hhv (by dsimp only [t₀]; linarith)).comp
      (continuous_id.sub continuous_const).continuousOn hsub
  have hcont_E0Dthv : ContinuousOn (fun t ↦ heatE0Dt n hv (t - t₀)) (Icc a b) := by
    have hsub : MapsTo (fun t ↦ t - t₀) (Icc a b) (Icc (a - t₀) (b - t₀)) :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (continuousOn_heatE0Dt hhv (by dsimp only [t₀]; linarith) (by linarith)).comp
      (continuous_id.sub continuous_const).continuousOn hsub
  have h2 : ∫ t in a..b, (t - a) * (∫ x, ∑ i : Fin n, (heatConvDxt n f i x t) ^ 2) ≤
      (1 / 4 : ℝ) * heatE1 n f a := by
    have hderiv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun s ↦ (s - a) * heatE0 n hv (s - t₀))
          (heatE0 n hv (t - t₀) + (t - a) * (-2 * heatE1 n hv (t - t₀))) t := fun t ht ↦ by
      rw [uIcc_of_le hab] at ht
      have ht_gt : t₀ < t := by dsimp only [t₀]; linarith [ht.1]
      have hd1 : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := (hasDerivAt_id' t).sub_const a
      have hd2 : HasDerivAt (fun s : ℝ ↦ heatE0 n hv (s - t₀)) (-2 * heatE1 n hv (t - t₀)) t := by
        have h0 := hasDerivAt_heatE0 hhv (sub_pos.mpr ht_gt)
        simpa only [Function.comp_def, mul_one] using
          HasDerivAt.comp (h := fun s : ℝ ↦ s - t₀) t h0 ((hasDerivAt_id' t).sub_const t₀)
      convert hd1.fun_mul hd2 using 1; ring
    have hcont_rhs : ContinuousOn
        (fun t ↦ heatE0 n hv (t - t₀) + (t - a) * (-2 * heatE1 n hv (t - t₀))) (Icc a b) := by
      have hcont_E0hv : ContinuousOn (fun t ↦ heatE0 n hv (t - t₀)) (Icc a b) :=
        (continuousOn_heatE0Dt hf ha hab).congr fun t ht ↦
          hE0_hv t (by dsimp only [t₀]; linarith [ht.1])
      exact hcont_E0hv.add
        ((continuous_id.sub continuous_const).continuousOn.mul (hcont_E1hv.const_mul (-2)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_rhs.intervalIntegrable_of_Icc hab)
    have hcont_E0hv : ContinuousOn (fun t ↦ heatE0 n hv (t - t₀)) (Icc a b) :=
      (continuousOn_heatE0Dt hf ha hab).congr fun t ht ↦
        hE0_hv t (by dsimp only [t₀]; linarith [ht.1])
    have hi1 : IntervalIntegrable (fun t ↦ heatE0 n hv (t - t₀)) volume a b :=
      hcont_E0hv.intervalIntegrable_of_Icc hab
    have hi2 : IntervalIntegrable (fun t ↦ (t - a) * (-2 * heatE1 n hv (t - t₀))) volume a b :=
      ((continuous_id.sub continuous_const).continuousOn.mul
        (hcont_E1hv.const_mul (-2))).intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_add hi1 hi2] at hftc
    have hcongr1 : ∫ t in a..b, heatE0 n hv (t - t₀) = ∫ t in a..b, heatE0Dt n f t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hab] at ht; exact hE0_hv t (by dsimp only [t₀]; linarith [ht.1])
    have hcongr2 : ∫ t in a..b, (t - a) * (-2 * heatE1 n hv (t - t₀)) =
        -2 * ∫ t in a..b, (t - a) * (∫ x, ∑ i : Fin n, (heatConvDxt n f i x t) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hab] at ht
      rw [hE1_hv t (by dsimp only [t₀]; linarith [ht.1])]; ring
    rw [hcongr1, hcongr2, sub_self, zero_mul, sub_zero] at hftc
    have hE0b : 0 ≤ (b - a) * heatE0 n hv (b - t₀) :=
      mul_nonneg (sub_nonneg.mpr hab) (integral_nonneg fun x ↦ sq_nonneg _)
    linarith
  have h3 : ∫ t in a..b, (t - a) ^ 2 * (∫ x, (heatConvDtt n f x t) ^ 2) ≤
      (1 / 4 : ℝ) * heatE1 n f a := by
    have hderiv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun s ↦ (s - a) ^ 2 * heatE1 n hv (s - t₀))
          (2 * (t - a) * heatE1 n hv (t - t₀) + (t - a) ^ 2 * (-2 * heatE0Dt n hv (t - t₀))) t :=
      fun t ht ↦ by
        rw [uIcc_of_le hab] at ht
        have ht_gt : t₀ < t := by dsimp only [t₀]; linarith [ht.1]
        have hd1 : HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2) (2 * (t - a)) t := by
          convert ((hasDerivAt_id' t).sub_const a).fun_pow 2 using 1; ring
        have hd2 : HasDerivAt (fun s : ℝ ↦ heatE1 n hv (s - t₀))
            (-2 * heatE0Dt n hv (t - t₀)) t := by
          have h0 := hasDerivAt_heatE1 hhv (sub_pos.mpr ht_gt)
          simpa only [Function.comp_def, mul_one] using
            HasDerivAt.comp (h := fun s : ℝ ↦ s - t₀) t h0 ((hasDerivAt_id' t).sub_const t₀)
        exact hd1.fun_mul hd2
    have hcont1 : ContinuousOn (fun t ↦ 2 * (t - a) * heatE1 n hv (t - t₀)) (Icc a b) :=
      (((continuous_id.sub continuous_const).continuousOn.const_mul 2).mul hcont_E1hv)
    have hcont2 : ContinuousOn (fun t ↦ (t - a) ^ 2 * (-2 * heatE0Dt n hv (t - t₀))) (Icc a b) :=
      (((continuous_id.sub continuous_const).pow 2).continuousOn.mul (hcont_E0Dthv.const_mul (-2)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcont1.add hcont2).intervalIntegrable_of_Icc hab)
    rw [intervalIntegral.integral_add (hcont1.intervalIntegrable_of_Icc hab)
      (hcont2.intervalIntegrable_of_Icc hab)] at hftc
    have hcongr1 : ∫ t in a..b, 2 * (t - a) * heatE1 n hv (t - t₀) =
        2 * ∫ t in a..b, (t - a) * (∫ x, ∑ i : Fin n, (heatConvDxt n f i x t) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hab] at ht
      rw [hE1_hv t (by dsimp only [t₀]; linarith [ht.1])]; ring
    have hcongr2 : ∫ t in a..b, (t - a) ^ 2 * (-2 * heatE0Dt n hv (t - t₀)) =
        -2 * ∫ t in a..b, (t - a) ^ 2 * (∫ x, (heatConvDtt n f x t) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hab] at ht
      rw [hE0Dt_hv t (by dsimp only [t₀]; linarith [ht.1])]; ring
    rw [hcongr1, hcongr2, sub_self, zero_pow two_ne_zero, zero_mul, sub_zero] at hftc
    have hE1b : 0 ≤ (b - a) ^ 2 * heatE1 n hv (b - t₀) :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun x ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    linarith
  exact ⟨h1, h2, h3⟩

/-- Second-order Hessian energy density of `(x, s) ↦ (K_{(s + ε₀)^2} * f)(x)`. -/
noncomputable def heatHessianSq (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℝ :=
  ∑ j : Fin n, ∑ i : Fin n, (heatConvDxx n f j i x ((s + ε₀) ^ 2)) ^ 2 +
    ∑ i : Fin n, (2 * (s + ε₀) * heatConvDxt n f i x ((s + ε₀) ^ 2)) ^ 2 +
    (2 * heatConvDt n f x ((s + ε₀) ^ 2) +
      4 * (s + ε₀) ^ 2 * heatConvDtt n f x ((s + ε₀) ^ 2)) ^ 2

theorem heatHessianSq_def (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    heatHessianSq n f ε₀ x s =
      ∑ j : Fin n, ∑ i : Fin n, (heatConvDxx n f j i x ((s + ε₀) ^ 2)) ^ 2 +
        ∑ i : Fin n, (2 * (s + ε₀) * heatConvDxt n f i x ((s + ε₀) ^ 2)) ^ 2 +
        (2 * heatConvDt n f x ((s + ε₀) ^ 2) +
          4 * (s + ε₀) ^ 2 * heatConvDtt n f x ((s + ε₀) ^ 2)) ^ 2 := rfl

@[simp] theorem heatHessianSq_zero_fun (n : ℕ) (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    heatHessianSq n (fun _ ↦ 0) ε₀ x s = 0 := by
  simp [heatHessianSq]

theorem heatHessianSq_nonneg (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    0 ≤ heatHessianSq n f ε₀ x s := by
  unfold heatHessianSq
  have h1 : 0 ≤ ∑ j : Fin n, ∑ i : Fin n, (heatConvDxx n f j i x ((s + ε₀) ^ 2)) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ i : Fin n, (2 * (s + ε₀) * heatConvDxt n f i x ((s + ε₀) ^ 2)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  linarith [sq_nonneg (2 * heatConvDt n f x ((s + ε₀) ^ 2) +
    4 * (s + ε₀) ^ 2 * heatConvDtt n f x ((s + ε₀) ^ 2))]

theorem continuousOn_heatHessianSq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ heatHessianSq n f ε₀ p.1 p.2)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
  intro ⟨x, s⟩ ⟨_, hs⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hs0 : 0 ≤ s := hs
  have ht : 0 < (s + ε₀) ^ 2 := by positivity
  have hpair : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, (p.2 + ε₀) ^ 2))
      (x, s) :=
    (continuous_fst.prodMk ((continuous_snd.add continuous_const).pow 2)).continuousAt
  have hsum : ∀ (S : Finset (Fin n)) (F : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
      (∀ a ∈ S, ContinuousAt (F a) (x, s)) →
      ContinuousAt (fun p ↦ ∑ a ∈ S, F a p) (x, s) := by
    intro S F hF
    refine Finset.induction_on S ?_ ?_ hF
    · intro _; simpa using continuousAt_const
    · intro a S' ha ih hF'
      have h1 := hF' a (Finset.mem_insert_self a S')
      have h2 := ih fun b hb ↦ hF' b (Finset.mem_insert_of_mem hb)
      have hadd : ContinuousAt (fun p ↦ F a p + ∑ b ∈ S', F b p) (x, s) :=
        ContinuousAt.add h1 h2
      simpa only [Finset.sum_insert ha] using hadd
  have h1 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ∑ j : Fin n, ∑ i : Fin n, (heatConvDxx n f j i p.1 ((p.2 + ε₀) ^ 2)) ^ 2) (x, s) :=
    hsum Finset.univ _ fun j _ ↦ hsum Finset.univ _ fun i _ ↦ by
      have h0 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          heatConvDxx n f j i p.1 ((p.2 + ε₀) ^ 2)) (x, s) := by
        simpa only [Function.comp_def] using
          (continuousAt_heatConvDxx hf j i x ht).comp
            (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, (p.2 + ε₀) ^ 2)) hpair
      exact h0.pow 2
  have h2 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ∑ i : Fin n, (2 * (p.2 + ε₀) * heatConvDxt n f i p.1 ((p.2 + ε₀) ^ 2)) ^ 2) (x, s) :=
    hsum Finset.univ _ fun i _ ↦ by
      have ha : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ 2 * (p.2 + ε₀)) (x, s) :=
        ((continuous_snd.add continuous_const).const_mul 2).continuousAt
      have hb : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          heatConvDxt n f i p.1 ((p.2 + ε₀) ^ 2)) (x, s) := by
        simpa only [Function.comp_def] using
          (continuousAt_heatConvDxt hf i x ht).comp
            (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, (p.2 + ε₀) ^ 2)) hpair
      exact (ha.mul hb).pow 2
  have h3 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      (2 * heatConvDt n f p.1 ((p.2 + ε₀) ^ 2) +
        4 * (p.2 + ε₀) ^ 2 * heatConvDtt n f p.1 ((p.2 + ε₀) ^ 2)) ^ 2) (x, s) := by
    have ha0 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        heatConvDt n f p.1 ((p.2 + ε₀) ^ 2)) (x, s) := by
      simpa only [Function.comp_def] using
        (continuousAt_heatConvDt hf x ht).comp
          (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, (p.2 + ε₀) ^ 2)) hpair
    have ha := ha0.const_mul 2
    have hb : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        4 * (p.2 + ε₀) ^ 2) (x, s) :=
      (((continuous_snd.add continuous_const).pow 2).const_mul 4).continuousAt
    have hc : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        heatConvDtt n f p.1 ((p.2 + ε₀) ^ 2)) (x, s) := by
      simpa only [Function.comp_def] using
        (continuousAt_heatConvDtt hf x ht).comp
          (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, (p.2 + ε₀) ^ 2)) hpair
    exact (ha.add (hb.mul hc)).pow 2
  exact (h1.add h2).add h3

theorem integrable_heatHessianSq_of_gaussian {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) {ε₀ s : ℝ} (hε₀ : 0 < ε₀) (hs : 0 ≤ s) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ heatHessianSq n f ε₀ x s) := by
  set τ : ℝ := s + ε₀
  set t : ℝ := τ ^ 2
  have hτ : 0 < τ := by dsimp only [τ]; linarith
  have ht : 0 < t := by positivity
  have ht0 : 0 < t / 2 := by positivity
  have hhv := hasGaussianDecay_heatConvDt hf ht0
  have hI1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ j : Fin n, ∑ i : Fin n, (heatConvDxx n f j i x t) ^ 2) :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ by
      obtain ⟨M, β, _, hβ, hbd⟩ := gaussian_bound_heatConvDxx hf j i ht le_rfl
      simpa [sq] using integrable_mul_of_gaussian
        (continuous_heatConvDxx_slice hf.hasLinearGrowth j i ht)
        (continuous_heatConvDxx_slice hf.hasLinearGrowth j i ht) hβ hβ
        (fun x ↦ hbd x t ⟨le_rfl, le_rfl⟩) (fun x ↦ hbd x t ⟨le_rfl, le_rfl⟩)
  have hI2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, (2 * τ * heatConvDxt n f i x t) ^ 2) :=
    integrable_finsetSum _ fun i _ ↦ by
      obtain ⟨M, β, _, hβ, hbd⟩ := gaussian_bound_heatConvDxt hf i ht le_rfl
      have h1 : Integrable (fun x ↦ (heatConvDxt n f i x t) ^ 2) := by
        simpa [sq] using integrable_mul_of_gaussian
          (continuous_heatConvDxt_slice hf.hasLinearGrowth i ht)
          (continuous_heatConvDxt_slice hf.hasLinearGrowth i ht) hβ hβ
          (fun x ↦ hbd x t ⟨le_rfl, le_rfl⟩) (fun x ↦ hbd x t ⟨le_rfl, le_rfl⟩)
      convert h1.const_mul ((2 * τ) ^ 2) using 1; ext x; ring
  have hI3 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (2 * heatConvDt n f x t + 4 * t * heatConvDtt n f x t) ^ 2) := by
    obtain ⟨M1, β1, _, hβ1, hbd1⟩ := gaussian_bound_heatConvDt hf ht le_rfl
    obtain ⟨M2, β2, _, hβ2, hbd2⟩ := gaussian_bound_heatConvDt hhv ht0 le_rfl
    have hi_dt : Integrable (fun x ↦ (heatConvDt n f x t) ^ 2) := by
      simpa [sq] using integrable_mul_of_gaussian
        (continuous_heatConvDt_slice hf.hasLinearGrowth ht)
        (continuous_heatConvDt_slice hf.hasLinearGrowth ht) hβ1 hβ1
        (fun x ↦ hbd1 x t ⟨le_rfl, le_rfl⟩) (fun x ↦ hbd1 x t ⟨le_rfl, le_rfl⟩)
    have hi_dtt : Integrable (fun x ↦ (heatConvDtt n f x t) ^ 2) := by
      have heq : (fun x ↦ (heatConvDtt n f x t) ^ 2) =
          fun x ↦ (heatConvDt n (fun y ↦ heatConvDt n f y (t / 2)) x (t / 2)) ^ 2 := by
        ext x; have hsg := heatConvDt_heatConvDt_semigroup hf ht0 ht0 x
        rw [add_halves] at hsg; rw [hsg]
      rw [heq]
      simpa [sq] using integrable_mul_of_gaussian
        (continuous_heatConvDt_slice hhv.hasLinearGrowth ht0)
        (continuous_heatConvDt_slice hhv.hasLinearGrowth ht0) hβ2 hβ2
        (fun x ↦ hbd2 x (t / 2) ⟨le_rfl, le_rfl⟩) (fun x ↦ hbd2 x (t / 2) ⟨le_rfl, le_rfl⟩)
    have hc1 := continuous_heatConvDt_slice hf.hasLinearGrowth ht
    have hc2 : Continuous (fun x ↦ heatConvDtt n f x t) :=
      continuous_iff_continuousAt.mpr fun x ↦
        (continuousAt_heatConvDtt hf.hasLinearGrowth x ht).comp (f := fun y ↦ (y, t))
          (continuous_id.prodMk continuous_const).continuousAt
    refine ((hi_dt.const_mul 8).add (hi_dtt.const_mul (32 * t ^ 2))).mono'
      (((hc1.const_mul 2).add (hc2.const_mul (4 * t))).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (2 * heatConvDt n f x t - 4 * t * heatConvDtt n f x t)]
  exact (hI1.add hI2).add hI3

theorem continuousOn_integral_heatHessianSq_of_gaussian {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : HasGaussianDecay f)
    {R ε₀ : ℝ} (hR : 0 < R) (hε₀ : 0 < ε₀) :
    ContinuousOn (fun s : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin n), s * heatHessianSq n f ε₀ x s)
      (Icc 0 (2 * R)) := by
  set a : ℝ := ε₀ ^ 2 / 2
  set b : ℝ := (2 * R + ε₀) ^ 2
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by dsimp only [a, b]; nlinarith
  have ht₀ : 0 < a / 2 := by positivity
  have hhv := hasGaussianDecay_heatConvDt hf ht₀
  obtain ⟨Mdt, βdt, hMdt, hβdt, hbddt⟩ := gaussian_bound_heatConvDt hf ha hab
  obtain ⟨Mdtt, βdtt, hMdtt, hβdtt, hbddtt⟩ := gaussian_bound_heatConvDt hhv
    (by linarith : 0 < a - a / 2) (by linarith : a - a / 2 ≤ b - a / 2)
  have hDxx : ∀ j i : Fin n, ∃ M β : ℝ, 0 ≤ M ∧ 0 < β ∧
      ∀ x, ∀ t ∈ Icc a b, |heatConvDxx n f j i x t| ≤ M * Real.exp (-β * ‖x‖ ^ 2) :=
    fun j i ↦ gaussian_bound_heatConvDxx hf j i ha hab
  have hDxt : ∀ i : Fin n, ∃ M β : ℝ, 0 ≤ M ∧ 0 < β ∧
      ∀ x, ∀ t ∈ Icc a b, |heatConvDxt n f i x t| ≤ M * Real.exp (-β * ‖x‖ ^ 2) :=
    fun i ↦ gaussian_bound_heatConvDxt hf i ha hab
  choose Mxx βxx hMxx hβxx hbdxx using hDxx
  choose Mxt βxt hMxt hβxt hbdxt using hDxt
  let Dom : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (2 * R) * (∑ j : Fin n, ∑ i : Fin n,
        (Mxx j i) ^ 2 * Real.exp (-(2 * βxx j i) * ‖x‖ ^ 2) +
      ∑ i : Fin n, (2 * (2 * R + ε₀) * Mxt i) ^ 2 *
        Real.exp (-(2 * βxt i) * ‖x‖ ^ 2) +
      8 * Mdt ^ 2 * Real.exp (-(2 * βdt) * ‖x‖ ^ 2) +
      32 * b ^ 2 * Mdtt ^ 2 * Real.exp (-(2 * βdtt) * ‖x‖ ^ 2))
  have hDom_int : Integrable Dom := by
    have hi1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ j : Fin n, ∑ i : Fin n, (Mxx j i) ^ 2 * Real.exp (-(2 * βxx j i) * ‖x‖ ^ 2)) :=
      integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦
        (integrable_exp_neg_mul_norm_sq (n := n) (b := 2 * βxx j i)
          (by linarith [hβxx j i])).const_mul _
    have hi2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin n, (2 * (2 * R + ε₀) * Mxt i) ^ 2 * Real.exp (-(2 * βxt i) * ‖x‖ ^ 2)) :=
      integrable_finsetSum _ fun i _ ↦
        (integrable_exp_neg_mul_norm_sq (n := n) (b := 2 * βxt i)
          (by linarith [hβxt i])).const_mul _
    exact (((hi1.add hi2).add ((integrable_exp_neg_mul_norm_sq (n := n) (b := 2 * βdt)
      (by positivity)).const_mul _)).add ((integrable_exp_neg_mul_norm_sq (n := n)
      (b := 2 * βdtt) (by positivity)).const_mul _)).const_mul _
  intro s₀ hs₀
  refine continuousWithinAt_of_dominated (bound := Dom) ?_ ?_ hDom_int ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((integrable_heatHessianSq_of_gaussian hf hε₀ hs.1).const_mul s).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hsq_in : (s + ε₀) ^ 2 ∈ Icc a b :=
      ⟨by dsimp only [a]; nlinarith [hs.1], by dsimp only [b]; nlinarith [hs.1, hs.2]⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.1 (heatHessianSq_nonneg n f ε₀ x s))]
    have hs1 : ∑ j : Fin n, ∑ i : Fin n, (heatConvDxx n f j i x ((s + ε₀) ^ 2)) ^ 2 ≤
        ∑ j : Fin n, ∑ i : Fin n, (Mxx j i) ^ 2 * Real.exp (-(2 * βxx j i) * ‖x‖ ^ 2) :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs]
        calc |heatConvDxx n f j i x ((s + ε₀) ^ 2)| ^ 2
            ≤ (Mxx j i * Real.exp (-βxx j i * ‖x‖ ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hbdxx j i x _ hsq_in) 2
          _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hs2 : ∑ i : Fin n, (2 * (s + ε₀) * heatConvDxt n f i x ((s + ε₀) ^ 2)) ^ 2 ≤
        ∑ i : Fin n, (2 * (2 * R + ε₀) * Mxt i) ^ 2 * Real.exp (-(2 * βxt i) * ‖x‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ by
        have h2s : 0 < 2 * (s + ε₀) := by linarith [hs.1]
        rw [← sq_abs, abs_mul, abs_of_pos h2s]
        have h1 : 2 * (s + ε₀) * |heatConvDxt n f i x ((s + ε₀) ^ 2)| ≤
            (2 * (2 * R + ε₀) * Mxt i) * Real.exp (-βxt i * ‖x‖ ^ 2) := by
          calc 2 * (s + ε₀) * |heatConvDxt n f i x ((s + ε₀) ^ 2)|
              ≤ (2 * (2 * R + ε₀)) * (Mxt i * Real.exp (-βxt i * ‖x‖ ^ 2)) :=
                mul_le_mul (by linarith [hs.2]) (hbdxt i x _ hsq_in) (abs_nonneg _) (by positivity)
            _ = _ := by ring
        calc (2 * (s + ε₀) * |heatConvDxt n f i x ((s + ε₀) ^ 2)|) ^ 2
            ≤ ((2 * (2 * R + ε₀) * Mxt i) * Real.exp (-βxt i * ‖x‖ ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg h2s.le (abs_nonneg _)) h1 2
          _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hs3 : (2 * heatConvDt n f x ((s + ε₀) ^ 2) +
        4 * (s + ε₀) ^ 2 * heatConvDtt n f x ((s + ε₀) ^ 2)) ^ 2 ≤
        8 * Mdt ^ 2 * Real.exp (-(2 * βdt) * ‖x‖ ^ 2) +
        32 * b ^ 2 * Mdtt ^ 2 * Real.exp (-(2 * βdtt) * ‖x‖ ^ 2) := by
      have hsq : (2 * heatConvDt n f x ((s + ε₀) ^ 2) +
          4 * (s + ε₀) ^ 2 * heatConvDtt n f x ((s + ε₀) ^ 2)) ^ 2 ≤
          8 * (heatConvDt n f x ((s + ε₀) ^ 2)) ^ 2 +
            32 * ((s + ε₀) ^ 2) ^ 2 * (heatConvDtt n f x ((s + ε₀) ^ 2)) ^ 2 := by
        nlinarith [sq_nonneg (2 * heatConvDt n f x ((s + ε₀) ^ 2) -
          4 * (s + ε₀) ^ 2 * heatConvDtt n f x ((s + ε₀) ^ 2))]
      have ha1 : (heatConvDt n f x ((s + ε₀) ^ 2)) ^ 2 ≤
          Mdt ^ 2 * Real.exp (-(2 * βdt) * ‖x‖ ^ 2) := by
        rw [← sq_abs]
        calc |heatConvDt n f x ((s + ε₀) ^ 2)| ^ 2
            ≤ (Mdt * Real.exp (-βdt * ‖x‖ ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hbddt x _ hsq_in) 2
          _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      have ha2 : (heatConvDtt n f x ((s + ε₀) ^ 2)) ^ 2 ≤
          Mdtt ^ 2 * Real.exp (-(2 * βdtt) * ‖x‖ ^ 2) := by
        have hgt : a / 2 < (s + ε₀) ^ 2 := by linarith [hsq_in.1]
        have hsg := heatConvDt_heatConvDt_semigroup hf ht₀ (sub_pos.mpr hgt) x
        rw [add_sub_cancel] at hsg; rw [← hsg, ← sq_abs]
        have hbd2 := hbddtt x ((s + ε₀) ^ 2 - a / 2)
          ⟨by linarith [hsq_in.1], by linarith [hsq_in.2]⟩
        calc |heatConvDt n (fun y ↦ heatConvDt n f y (a / 2)) x ((s + ε₀) ^ 2 - a / 2)| ^ 2
            ≤ (Mdtt * Real.exp (-βdtt * ‖x‖ ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hbd2 2
          _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      have hb2 : ((s + ε₀) ^ 2) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) hsq_in.2 2
      have hm2 := mul_le_mul hb2 ha2 (sq_nonneg _) (by positivity)
      linarith
    dsimp only [Dom, heatHessianSq]
    exact mul_le_mul hs.2 (by linarith) (heatHessianSq_nonneg n f ε₀ x s) (by positivity)
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    exact continuousWithinAt_id.mul
      ((continuousOn_heatHessianSq hf.hasLinearGrowth hε₀ (x, s₀) ⟨trivial, hs₀.1⟩).comp
        (f := fun s ↦ (x, s)) (continuous_const.prodMk continuous_id).continuousWithinAt
        fun s hs ↦ ⟨trivial, hs.1⟩)

/-- Full global Carleson second-derivative bound for any Gaussian-decay function `f`:
the `s`-weighted `L²` integral of `heatHessianSq n f ε₀` is bounded by
`20 * heatE1 n f (ε₀ ^ 2 / 2)`. -/
theorem heatConv_gaussian_carleson_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) {R ε₀ : ℝ} (hR : 0 < R) (hε₀ : 0 < ε₀) :
    ∫ s in (0 : ℝ)..(2 * R), ∫ x : EuclideanSpace ℝ (Fin n),
      s * heatHessianSq n f ε₀ x s ≤
      20 * heatE1 n f (ε₀ ^ 2 / 2) := by
  set a : ℝ := ε₀ ^ 2 / 2
  set b : ℝ := (2 * R + ε₀) ^ 2
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by dsimp only [a, b]; nlinarith
  have heps_ab : ε₀ ^ 2 ≤ b := by dsimp only [b]; nlinarith
  obtain ⟨hE1, hE2, hE3⟩ := heatEnergy_carleson_integrals hf ha hab
  set t₀ : ℝ := a / 2
  have ht₀ : 0 < t₀ := by positivity
  let hv : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ heatConvDt n f y t₀
  have hhv : HasGaussianDecay hv := hasGaussianDecay_heatConvDt hf ht₀
  let G : ℝ → ℝ := fun t ↦
    9 * heatE0Dt n f t + 4 * t * (∫ x, ∑ i : Fin n, (heatConvDxt n f i x t) ^ 2) +
      32 * t ^ 2 * (∫ x, (heatConvDtt n f x t) ^ 2)
  have hG_cont : ContinuousOn G (Icc a b) := by
    have h1 : ContinuousOn (fun t ↦ 9 * heatE0Dt n f t) (Icc a b) :=
      (continuousOn_heatE0Dt hf ha hab).const_mul 9
    have h2 : ContinuousOn (fun t ↦ 4 * t * (∫ x, ∑ i : Fin n, (heatConvDxt n f i x t) ^ 2))
        (Icc a b) := by
      have hsub : MapsTo (fun t ↦ t - t₀) (Icc a b) (Icc (a - t₀) (b - t₀)) :=
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hc := (continuousOn_heatE1 hhv (by dsimp only [t₀]; linarith)).comp
        (continuous_id.sub continuous_const).continuousOn hsub
      refine ((continuous_id.const_mul 4).continuousOn.mul hc).congr fun t ht ↦ ?_
      dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq, Function.comp_apply]
      congr 1; unfold heatE1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h := heatConvDx_heatConvDt_semigroup hf i ht₀ (s := t - t₀)
        (by dsimp only [t₀]; linarith [ht.1]) x
      rw [add_sub_cancel] at h; dsimp only [hv]; rw [h]
    have h3 : ContinuousOn (fun t ↦ 32 * t ^ 2 * (∫ x, (heatConvDtt n f x t) ^ 2)) (Icc a b) := by
      have hsub : MapsTo (fun t ↦ t - t₀) (Icc a b) (Icc (a - t₀) (b - t₀)) :=
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hc := (continuousOn_heatE0Dt hhv (by dsimp only [t₀]; linarith) (by linarith)).comp
        (continuous_id.sub continuous_const).continuousOn hsub
      refine (((continuous_id.pow 2).const_mul 32).continuousOn.mul hc).congr fun t ht ↦ ?_
      dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq, Function.comp_apply]
      congr 1; unfold heatE0Dt
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      have h := heatConvDt_heatConvDt_semigroup hf ht₀ (s := t - t₀)
        (by dsimp only [t₀]; linarith [ht.1]) x
      rw [add_sub_cancel] at h; dsimp only [hv]; rw [h]
    exact (h1.add h2).add h3
  have hinner_le : ∀ s ∈ Icc (0 : ℝ) (2 * R),
      ∫ x : EuclideanSpace ℝ (Fin n), s * heatHessianSq n f ε₀ x s ≤
        (1 / 2 : ℝ) * (G ((s + ε₀) ^ 2) * (2 * (s + ε₀))) := fun s hs ↦ by
    set τ : ℝ := s + ε₀
    set t : ℝ := τ ^ 2
    have hτ : 0 < τ := by dsimp only [τ]; linarith [hs.1]
    have ht : 0 < t := by positivity
    have hI1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ j : Fin n, ∑ i : Fin n, (heatConvDxx n f j i x t) ^ 2) :=
      integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ by
        obtain ⟨M, β, _, hβ, hbd⟩ := gaussian_bound_heatConvDxx hf j i ht le_rfl
        simpa [sq] using integrable_mul_of_gaussian
          (continuous_heatConvDxx_slice hf.hasLinearGrowth j i ht)
          (continuous_heatConvDxx_slice hf.hasLinearGrowth j i ht) hβ hβ
          (fun x ↦ hbd x t ⟨le_rfl, le_rfl⟩) (fun x ↦ hbd x t ⟨le_rfl, le_rfl⟩)
    have hI2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin n, (heatConvDxt n f i x t) ^ 2) :=
      integrable_finsetSum _ fun i _ ↦ by
        obtain ⟨M, β, _, hβ, hbd⟩ := gaussian_bound_heatConvDxt hf i ht le_rfl
        simpa [sq] using integrable_mul_of_gaussian
          (continuous_heatConvDxt_slice hf.hasLinearGrowth i ht)
          (continuous_heatConvDxt_slice hf.hasLinearGrowth i ht) hβ hβ
          (fun x ↦ hbd x t ⟨le_rfl, le_rfl⟩) (fun x ↦ hbd x t ⟨le_rfl, le_rfl⟩)
    have hI3 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (heatConvDt n f x t) ^ 2) := by
      obtain ⟨M, β, _, hβ, hbd⟩ := gaussian_bound_heatConvDt hf ht le_rfl
      simpa [sq] using integrable_mul_of_gaussian
        (continuous_heatConvDt_slice hf.hasLinearGrowth ht)
        (continuous_heatConvDt_slice hf.hasLinearGrowth ht) hβ hβ
        (fun x ↦ hbd x t ⟨le_rfl, le_rfl⟩) (fun x ↦ hbd x t ⟨le_rfl, le_rfl⟩)
    have hI4 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (heatConvDtt n f x t) ^ 2) := by
      have ht_gt : t₀ < t := by dsimp only [t, τ, t₀, a]; nlinarith [hs.1]
      obtain ⟨M, β, _, hβ, hbd⟩ := gaussian_bound_heatConvDt hhv (sub_pos.mpr ht_gt) le_rfl
      have heq : (fun x ↦ (heatConvDtt n f x t) ^ 2) =
          fun x ↦ (heatConvDt n hv x (t - t₀)) ^ 2 := by
        ext x; have h := heatConvDt_heatConvDt_semigroup hf ht₀ (sub_pos.mpr ht_gt) x
        rw [add_sub_cancel] at h; rw [h]
      rw [heq]
      simpa [sq] using integrable_mul_of_gaussian
        (continuous_heatConvDt_slice hhv.hasLinearGrowth (sub_pos.mpr ht_gt))
        (continuous_heatConvDt_slice hhv.hasLinearGrowth (sub_pos.mpr ht_gt)) hβ hβ
        (fun x ↦ hbd x (t - t₀) ⟨le_rfl, le_rfl⟩) (fun x ↦ hbd x (t - t₀) ⟨le_rfl, le_rfl⟩)
    have hI2' : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        4 * t * (∑ i : Fin n, (heatConvDxt n f i x t) ^ 2)) := hI2.const_mul (4 * t)
    have hI3' : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        8 * (heatConvDt n f x t) ^ 2) := hI3.const_mul 8
    have hI4' : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        32 * t ^ 2 * (heatConvDtt n f x t) ^ 2) := hI4.const_mul (32 * t ^ 2)
    have hI12 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ j : Fin n, ∑ i : Fin n, (heatConvDxx n f j i x t) ^ 2 +
        4 * t * (∑ i : Fin n, (heatConvDxt n f i x t) ^ 2)) := hI1.add hI2'
    have hI34 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        8 * (heatConvDt n f x t) ^ 2 + 32 * t ^ 2 * (heatConvDtt n f x t) ^ 2) := hI3'.add hI4'
    have hdom_x : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ j : Fin n, ∑ i : Fin n, (heatConvDxx n f j i x t) ^ 2 +
        4 * t * (∑ i : Fin n, (heatConvDxt n f i x t) ^ 2) +
        (8 * (heatConvDt n f x t) ^ 2 + 32 * t ^ 2 * (heatConvDtt n f x t) ^ 2)) := hI12.add hI34
    have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
        heatHessianSq n f ε₀ x s ≤
        ∑ j : Fin n, ∑ i : Fin n, (heatConvDxx n f j i x t) ^ 2 +
          4 * t * (∑ i : Fin n, (heatConvDxt n f i x t) ^ 2) +
          (8 * (heatConvDt n f x t) ^ 2 + 32 * t ^ 2 * (heatConvDtt n f x t) ^ 2) := fun x ↦ by
      unfold heatHessianSq
      have hmid : ∑ i : Fin n, (2 * τ * heatConvDxt n f i x t) ^ 2 =
          4 * t * ∑ i : Fin n, (heatConvDxt n f i x t) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [t]; ring
      have hlast : (2 * heatConvDt n f x t + 4 * t * heatConvDtt n f x t) ^ 2 ≤
          8 * (heatConvDt n f x t) ^ 2 + 32 * t ^ 2 * (heatConvDtt n f x t) ^ 2 := by
        nlinarith [sq_nonneg (2 * heatConvDt n f x t - 4 * t * heatConvDtt n f x t)]
      dsimp only [t, τ] at hmid hlast ⊢
      linarith
    rw [integral_const_mul]
    have hint_le : ∫ x, heatHessianSq n f ε₀ x s ≤ G t := by
      calc ∫ x, heatHessianSq n f ε₀ x s
          ≤ ∫ x, (∑ j : Fin n, ∑ i : Fin n, (heatConvDxx n f j i x t) ^ 2 +
              4 * t * (∑ i : Fin n, (heatConvDxt n f i x t) ^ 2) +
              (8 * (heatConvDt n f x t) ^ 2 + 32 * t ^ 2 * (heatConvDtt n f x t) ^ 2)) :=
            integral_mono (integrable_heatHessianSq_of_gaussian hf hε₀ hs.1) hdom_x hpt
        _ = G t := by
            rw [integral_add hI12 hI34, integral_add hI1 hI2', integral_add hI3' hI4',
              integral_const_mul, integral_const_mul, integral_const_mul,
              integral_sum_heatConvDxx_sq_eq hf ht]
            dsimp only [G, heatE0Dt]; ring
    have hs_le : s ≤ τ := by dsimp only [τ]; linarith
    have hnn : 0 ≤ ∫ x, heatHessianSq n f ε₀ x s :=
      integral_nonneg fun x ↦ heatHessianSq_nonneg n f ε₀ x s
    have hmul_le : s * ∫ x, heatHessianSq n f ε₀ x s ≤ τ * G t :=
      mul_le_mul hs_le hint_le hnn hτ.le
    linarith [show (1 / 2 : ℝ) * (G t * (2 * τ)) = τ * G t by ring]
  have hRHS_int : IntervalIntegrable (fun s : ℝ ↦ (1 / 2 : ℝ) * (G ((s + ε₀) ^ 2) * (2 * (s + ε₀))))
      volume 0 (2 * R) := by
    have hmap : MapsTo (fun s : ℝ ↦ (s + ε₀) ^ 2) (Icc 0 (2 * R)) (Icc a b) := fun s hs ↦
      ⟨by dsimp only [a]; nlinarith [hs.1], by dsimp only [b]; nlinarith [hs.1, hs.2]⟩
    have hc : ContinuousOn (fun s : ℝ ↦ (1 / 2 : ℝ) * (G ((s + ε₀) ^ 2) * (2 * (s + ε₀))))
        (Icc 0 (2 * R)) :=
      ((hG_cont.comp (((continuous_id.add continuous_const).pow 2).continuousOn) hmap).mul
        (((continuous_id.add continuous_const).const_mul 2).continuousOn)).const_mul (1 / 2 : ℝ)
    exact hc.intervalIntegrable_of_Icc (by positivity)
  have hLHS_int : IntervalIntegrable
      (fun s : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin n), s * heatHessianSq n f ε₀ x s)
      volume 0 (2 * R) :=
    (continuousOn_integral_heatHessianSq_of_gaussian hf hR hε₀).intervalIntegrable_of_Icc
      (by positivity)
  have hstep1 : ∫ s in (0 : ℝ)..(2 * R), ∫ x : EuclideanSpace ℝ (Fin n),
        s * heatHessianSq n f ε₀ x s ≤
      (1 / 2 : ℝ) * ∫ t in (ε₀ ^ 2)..b, G t := by
    have hle := intervalIntegral.integral_mono_on (by positivity) hLHS_int hRHS_int hinner_le
    rw [intervalIntegral.integral_const_mul] at hle
    have hsub : ∫ s in (0 : ℝ)..(2 * R), G ((s + ε₀) ^ 2) * (2 * (s + ε₀)) =
        ∫ t in (ε₀ ^ 2)..b, G t := by
      have hcomp := intervalIntegral.integral_comp_mul_deriv'
        (a := (0 : ℝ)) (b := 2 * R) (f := fun s : ℝ ↦ (s + ε₀) ^ 2)
        (f' := fun s : ℝ ↦ 2 * (s + ε₀)) (g := G)
        (fun s _ ↦ by convert ((hasDerivAt_id' s).add_const ε₀).fun_pow 2 using 1; ring)
        ((continuous_id.add continuous_const).const_mul 2).continuousOn
        (hG_cont.mono (by
          rintro _ ⟨s, hs, rfl⟩
          rw [uIcc_of_le (by positivity)] at hs
          exact ⟨by dsimp only [a]; nlinarith [hs.1], by dsimp only [b]; nlinarith [hs.1, hs.2]⟩))
      simpa [b, zero_add] using hcomp
    rwa [hsub] at hle
  have hG_nn : ∀ t ∈ Icc a b, 0 ≤ G t := fun t ht ↦ by
    have h1 : 0 ≤ heatE0Dt n f t := integral_nonneg fun x ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ x, ∑ i : Fin n, (heatConvDxt n f i x t) ^ 2 :=
      integral_nonneg fun x ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have h3 : 0 ≤ ∫ x, (heatConvDtt n f x t) ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
    have ht_nn : 0 ≤ t := (lt_of_lt_of_le ha ht.1).le
    dsimp only [G]; positivity
  have hstep2 : ∫ t in (ε₀ ^ 2)..b, G t ≤
      9 * (∫ t in a..b, heatE0Dt n f t) +
      8 * (∫ t in a..b, (t - a) * (∫ x, ∑ i : Fin n, (heatConvDxt n f i x t) ^ 2)) +
      128 * (∫ t in a..b, (t - a) ^ 2 * (∫ x, (heatConvDtt n f x t) ^ 2)) := by
    let H : ℝ → ℝ := fun t ↦
      9 * heatE0Dt n f t + 8 * ((t - a) * (∫ x, ∑ i : Fin n, (heatConvDxt n f i x t) ^ 2)) +
      128 * ((t - a) ^ 2 * (∫ x, (heatConvDtt n f x t) ^ 2))
    have hH_cont : ContinuousOn H (Icc a b) := by
      have h1 := (continuousOn_heatE0Dt hf ha hab).const_mul 9
      have hsub : MapsTo (fun t ↦ t - t₀) (Icc a b) (Icc (a - t₀) (b - t₀)) :=
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2_inner : ContinuousOn (fun t ↦ ∫ x, ∑ i : Fin n, (heatConvDxt n f i x t) ^ 2)
          (Icc a b) :=
        ((continuousOn_heatE1 hhv (by dsimp only [t₀]; linarith)).comp
          (continuous_id.sub continuous_const).continuousOn hsub).congr fun t ht ↦ by
          dsimp only [Pi.sub_apply, id_eq, Function.comp_apply]
          unfold heatE1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h := heatConvDx_heatConvDt_semigroup hf i ht₀ (s := t - t₀)
            (by dsimp only [t₀]; linarith [ht.1]) x
          rw [add_sub_cancel] at h; dsimp only [hv]; rw [h]
      have h3_inner : ContinuousOn (fun t ↦ ∫ x, (heatConvDtt n f x t) ^ 2) (Icc a b) :=
        ((continuousOn_heatE0Dt hhv (by dsimp only [t₀]; linarith) (by linarith)).comp
          (continuous_id.sub continuous_const).continuousOn hsub).congr fun t ht ↦ by
          dsimp only [Pi.sub_apply, id_eq, Function.comp_apply]
          unfold heatE0Dt; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          have h := heatConvDt_heatConvDt_semigroup hf ht₀ (s := t - t₀)
            (by dsimp only [t₀]; linarith [ht.1]) x
          rw [add_sub_cancel] at h; dsimp only [hv]; rw [h]
      exact (h1.add (((continuous_id.sub continuous_const).continuousOn.mul
        h2_inner).const_mul 8)).add
        ((((continuous_id.sub continuous_const).pow 2).continuousOn.mul h3_inner).const_mul 128)
    have hle_eps : ∫ t in (ε₀ ^ 2)..b, G t ≤ ∫ t in (ε₀ ^ 2)..b, H t := by
      refine intervalIntegral.integral_mono_on heps_ab
        ((hG_cont.mono (Icc_subset_Icc (by dsimp only [a]; nlinarith)
          le_rfl)).intervalIntegrable_of_Icc heps_ab)
        ((hH_cont.mono (Icc_subset_Icc (by dsimp only [a]; nlinarith)
          le_rfl)).intervalIntegrable_of_Icc heps_ab)
        fun t ht ↦ ?_
      have ht_ge : t ≤ 2 * (t - a) := by dsimp only [a]; linarith [ht.1]
      have ht2_ge : t ^ 2 ≤ 4 * (t - a) ^ 2 := by dsimp only [a]; nlinarith [ht.1]
      have hnn2 : 0 ≤ ∫ x, ∑ i : Fin n, (heatConvDxt n f i x t) ^ 2 :=
        integral_nonneg fun x ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hnn3 : 0 ≤ ∫ x, (heatConvDtt n f x t) ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
      dsimp only [G, H]; nlinarith
    have hH_nn : ∀ t ∈ Icc a (ε₀ ^ 2), 0 ≤ H t := fun t ht ↦ by
      have h1 : 0 ≤ heatE0Dt n f t := integral_nonneg fun x ↦ sq_nonneg _
      have h2 : 0 ≤ ∫ x, ∑ i : Fin n, (heatConvDxt n f i x t) ^ 2 :=
        integral_nonneg fun x ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have h3 : 0 ≤ ∫ x, (heatConvDtt n f x t) ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
      dsimp only [H]; have : 0 ≤ t - a := sub_nonneg.mpr ht.1; positivity
    have ha_eps : a ≤ ε₀ ^ 2 := by dsimp only [a]; nlinarith
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := a) (b := ε₀ ^ 2) (c := b) (f := H)
      ((hH_cont.mono (Icc_subset_Icc le_rfl heps_ab)).intervalIntegrable_of_Icc ha_eps)
      ((hH_cont.mono (Icc_subset_Icc ha_eps le_rfl)).intervalIntegrable_of_Icc heps_ab)
    have hhead_nn : 0 ≤ ∫ t in a..(ε₀ ^ 2), H t :=
      intervalIntegral.integral_nonneg ha_eps hH_nn
    have hH_eval : ∫ t in a..b, H t =
        9 * (∫ t in a..b, heatE0Dt n f t) +
        8 * (∫ t in a..b, (t - a) * (∫ x, ∑ i : Fin n, (heatConvDxt n f i x t) ^ 2)) +
        128 * (∫ t in a..b, (t - a) ^ 2 * (∫ x, (heatConvDtt n f x t) ^ 2)) := by
      have hsub : MapsTo (fun t ↦ t - t₀) (Icc a b) (Icc (a - t₀) (b - t₀)) :=
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hi1 : IntervalIntegrable (fun t ↦ 9 * heatE0Dt n f t) volume a b :=
        ((continuousOn_heatE0Dt hf ha hab).const_mul 9).intervalIntegrable_of_Icc hab
      have h2_c : ContinuousOn (fun t ↦ ∫ x, ∑ i : Fin n, (heatConvDxt n f i x t) ^ 2) (Icc a b) :=
        ((continuousOn_heatE1 hhv (by dsimp only [t₀]; linarith)).comp
          (continuous_id.sub continuous_const).continuousOn hsub).congr fun t ht ↦ by
          change ∫ x, ∑ i : Fin n, (heatConvDxt n f i x t) ^ 2 = heatE1 n hv (t - t₀)
          unfold heatE1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h := heatConvDx_heatConvDt_semigroup hf i ht₀ (s := t - t₀)
            (by dsimp only [t₀]; linarith [ht.1]) x
          rw [add_sub_cancel] at h; rw [h]
      have h3_c : ContinuousOn (fun t ↦ ∫ x, (heatConvDtt n f x t) ^ 2) (Icc a b) :=
        ((continuousOn_heatE0Dt hhv (by dsimp only [t₀]; linarith) (by linarith)).comp
          (continuous_id.sub continuous_const).continuousOn hsub).congr fun t ht ↦ by
          change ∫ x, (heatConvDtt n f x t) ^ 2 = heatE0Dt n hv (t - t₀)
          unfold heatE0Dt; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          have h := heatConvDt_heatConvDt_semigroup hf ht₀ (s := t - t₀)
            (by dsimp only [t₀]; linarith [ht.1]) x
          rw [add_sub_cancel] at h; dsimp only [hv]; rw [h]
      have hi2 : IntervalIntegrable
          (fun t ↦ 8 * ((t - a) * ∫ x, ∑ i : Fin n, (heatConvDxt n f i x t) ^ 2)) volume a b :=
        (((continuous_id.sub continuous_const).continuousOn.mul h2_c).const_mul
          8).intervalIntegrable_of_Icc hab
      have hi3 : IntervalIntegrable
          (fun t ↦ 128 * ((t - a) ^ 2 * ∫ x, (heatConvDtt n f x t) ^ 2)) volume a b :=
        ((((continuous_id.sub continuous_const).pow 2).continuousOn.mul h3_c).const_mul
          128).intervalIntegrable_of_Icc hab
      have hEqH : H = fun t ↦ 9 * heatE0Dt n f t +
          8 * ((t - a) * ∫ x, ∑ i : Fin n, (heatConvDxt n f i x t) ^ 2) +
          128 * ((t - a) ^ 2 * ∫ x, (heatConvDtt n f x t) ^ 2) := rfl
      rw [hEqH, intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    linarith
  have hE1_nn : 0 ≤ heatE1 n f a := integral_nonneg fun x ↦
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  linarith

end HeatEnergy

end MeasureTheory

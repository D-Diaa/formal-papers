/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.HeatEnergy
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lipschitz Heat-Extension Bounds and Carleson Hessian Estimate

This module proves the Dahlberg–Kenig–Stein Carleson-measure estimate for the second-order
derivatives of the heat extension $u_A(x, \tau) = (K_{\tau^2} * A)(x)$ of a Lipschitz function
$A : \mathbb{R}^n \to \mathbb{R}$:

1. **Constant and linear properties** (`heatConv*_const`, `heatConv*_add`).
2. **Pointwise approximation and gradient bounds** (`abs_heatConv_sub_le`,
   `abs_heatConvDx_le_of_lipschitz`, `abs_two_mul_heatConvDt_le_of_lipschitz`).
3. **Smooth spatial truncation** (`truncLip`, `hasGaussianDecay_truncLip`, `lipschitz_truncLip`,
   `heatE1_truncLip_le`).
4. **Far-field truncation tail bounds** (`tailLip`, pointwise $O(L / R)$ second-derivative bounds).
5. **Carleson Hessian estimate** (`heatConv_hessian_carleson`, `heatConv_hessian_carleson_ball`).
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Set Filter Topology Real

namespace MeasureTheory

/-! ## 1. Linearity and Constant Functions -/

section LinearityAndConst

theorem HasLinearGrowth.add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (hg : HasLinearGrowth g) :
    HasLinearGrowth (fun x ↦ f x + g x) := by
  rcases hf with ⟨hcf, Cf, hCf, hbf⟩
  rcases hg with ⟨hcg, Cg, hCg, hbg⟩
  refine ⟨hcf.add hcg, Cf + Cg, add_nonneg hCf hCg, fun x ↦ ?_⟩
  calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ Cf * (1 + ‖x‖) + Cg * (1 + ‖x‖) := add_le_add (hbf x) (hbg x)
    _ = (Cf + Cg) * (1 + ‖x‖) := by ring

theorem integrable_heatKernelDxt_mul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y ↦ heatKernelDxt n i t (x - y) * f y) := by
  simp_rw [heatKernelDxt_def]
  exact integrable_heatPoly_mul hf
    (P := fun z ↦ z i / (2 * t ^ 2) + -(z i) / (2 * t) *
      (‖z‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t)))
    (A := 1 / (2 * t ^ 2) + 1 / (8 * t ^ 3) + (n : ℝ) / (4 * t ^ 2)) (m := 3)
    (by fun_prop) (fun z ↦ abs_poly_heatKernelDxt_le i ht le_rfl z) x ht

theorem integrable_heatKernelDtt_mul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y ↦ heatKernelDtt n t (x - y) * f y) := by
  simp_rw [heatKernelDtt_def]
  exact integrable_heatPoly_mul hf
    (P := fun z ↦ -(‖z‖ ^ 2) / (2 * t ^ 3) + (n : ℝ) / (2 * t ^ 2) +
      (‖z‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t)) ^ 2)
    (A := 1 / (2 * t ^ 3) + (n : ℝ) / (2 * t ^ 2) + 1 / (8 * t ^ 4) +
      (n : ℝ) ^ 2 / (2 * t ^ 2)) (m := 4)
    (by fun_prop) (fun z ↦ abs_poly_heatKernelDtt_le (n := n) ht le_rfl z) x ht

theorem heatConvDxx_add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (hg : HasLinearGrowth g) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    heatConvDxx n (fun y ↦ f y + g y) i j x t =
      heatConvDxx n f i j x t + heatConvDxx n g i j x t := by
  simp only [heatConvDxx_def]
  have heq : (fun y ↦ heatKernelDxx n i j t (x - y) * (f y + g y)) =
      fun y ↦ heatKernelDxx n i j t (x - y) * f y + heatKernelDxx n i j t (x - y) * g y := by
    ext y; ring
  rw [heq, integral_add (integrable_heatKernelDxx_mul hf i j x ht)
    (integrable_heatKernelDxx_mul hg i j x ht)]

theorem heatConvDt_add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (hg : HasLinearGrowth g)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    heatConvDt n (fun y ↦ f y + g y) x t =
      heatConvDt n f x t + heatConvDt n g x t := by
  simp only [heatConvDt_def]
  have heq : (fun y ↦ heatKernelDt n t (x - y) * (f y + g y)) =
      fun y ↦ heatKernelDt n t (x - y) * f y + heatKernelDt n t (x - y) * g y := by
    ext y; ring
  rw [heq, integral_add (integrable_heatKernelDt_mul hf x ht)
    (integrable_heatKernelDt_mul hg x ht)]

theorem heatConvDxt_add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (hg : HasLinearGrowth g) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    heatConvDxt n (fun y ↦ f y + g y) i x t =
      heatConvDxt n f i x t + heatConvDxt n g i x t := by
  simp only [heatConvDxt_def]
  have heq : (fun y ↦ heatKernelDxt n i t (x - y) * (f y + g y)) =
      fun y ↦ heatKernelDxt n i t (x - y) * f y + heatKernelDxt n i t (x - y) * g y := by
    ext y; ring
  rw [heq, integral_add (integrable_heatKernelDxt_mul hf i x ht)
    (integrable_heatKernelDxt_mul hg i x ht)]

theorem heatConvDtt_add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (hg : HasLinearGrowth g)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    heatConvDtt n (fun y ↦ f y + g y) x t =
      heatConvDtt n f x t + heatConvDtt n g x t := by
  simp only [heatConvDtt_def]
  have heq : (fun y ↦ heatKernelDtt n t (x - y) * (f y + g y)) =
      fun y ↦ heatKernelDtt n t (x - y) * f y + heatKernelDtt n t (x - y) * g y := by
    ext y; ring
  rw [heq, integral_add (integrable_heatKernelDtt_mul hf x ht)
    (integrable_heatKernelDtt_mul hg x ht)]

theorem heatConv_const {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    heatConv n (fun _ ↦ c) x t = c := by
  rw [heatConv_eq_sub, integral_mul_const, integral_heatKernel ht, one_mul]

theorem heatConvDx_const {n : ℕ} (c : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 < t) : heatConvDx n (fun _ ↦ c) i x t = 0 := by
  have h1 := hasDerivAt_heatConv_coord (hasLinearGrowth_of_lipschitz le_rfl
    (f := fun _ ↦ c) fun _ _ ↦ by simp) i x ht
  have heq : (fun h : ℝ ↦ heatConv n (fun _ ↦ c)
      (x + h • EuclideanSpace.single i (1 : ℝ)) t) =
      fun _ ↦ c := funext fun _ ↦ heatConv_const c _ ht
  rw [heq] at h1
  exact h1.unique (hasDerivAt_const (0 : ℝ) c)

theorem heatConvDxx_const {n : ℕ} (c : ℝ) (i j : Fin n) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 < t) : heatConvDxx n (fun _ ↦ c) i j x t = 0 := by
  have h1 := hasDerivAt_heatConvDx_coord (hasLinearGrowth_of_lipschitz le_rfl
    (f := fun _ ↦ c) fun _ _ ↦ by simp) i j x ht
  have heq : (fun h : ℝ ↦ heatConvDx n (fun _ ↦ c) i
      (x + h • EuclideanSpace.single j (1 : ℝ)) t) = fun _ ↦ 0 :=
    funext fun _ ↦ heatConvDx_const c i _ ht
  rw [heq] at h1
  exact h1.unique (hasDerivAt_const (0 : ℝ) 0)

theorem heatConvDt_const {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 < t) : heatConvDt n (fun _ ↦ c) x t = 0 := by
  rw [← sum_heatConvDxx_diag_eq_heatConvDt (hasLinearGrowth_of_lipschitz le_rfl
    (f := fun _ ↦ c) fun _ _ ↦ by simp) x ht]
  exact Finset.sum_eq_zero fun i _ ↦ heatConvDxx_const c i i x ht

theorem heatConvDxt_const {n : ℕ} (c : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 < t) : heatConvDxt n (fun _ ↦ c) i x t = 0 := by
  have h1 := hasDerivAt_heatConvDt_coord (hasLinearGrowth_of_lipschitz le_rfl
    (f := fun _ ↦ c) fun _ _ ↦ by simp) i x ht
  have heq : (fun h : ℝ ↦ heatConvDt n (fun _ ↦ c)
      (x + h • EuclideanSpace.single i (1 : ℝ)) t) = fun _ ↦ 0 :=
    funext fun _ ↦ heatConvDt_const c _ ht
  rw [heq] at h1
  exact h1.unique (hasDerivAt_const (0 : ℝ) 0)

theorem heatConvDtt_const {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 < t) : heatConvDtt n (fun _ ↦ c) x t = 0 := by
  have h1 := hasDerivAt_heatConvDt_time (hasLinearGrowth_of_lipschitz le_rfl
    (f := fun _ ↦ c) fun _ _ ↦ by simp) x ht
  have hev : (fun s : ℝ ↦ heatConvDt n (fun _ ↦ c) x s) =ᶠ[𝓝 t] fun _ ↦ 0 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs; exact heatConvDt_const c x hs
  exact (h1.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const t 0)

end LinearityAndConst

/-! ## 2. Pointwise Bounds for Lipschitz Functions -/

section LipschitzPointwise

/-- Approximation bound for the heat extension of an `L`-Lipschitz function:
$|(K_t * A)(x) - A(x)| \le L \sqrt{2 n t}$. -/
theorem abs_heatConv_sub_le {n : ℕ} {A : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hA : ∀ x y, |A x - A y| ≤ L * ‖x - y‖)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    |heatConv n A x t - A x| ≤ L * √(2 * (n : ℝ) * t) := by
  have hlin := hasLinearGrowth_of_lipschitz hL hA
  have hsub : heatConv n A x t - A x =
      ∫ z : EuclideanSpace ℝ (Fin n), heatKernel n t z * (A (x - z) - A x) := by
    rw [heatConv_eq_sub]
    have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ heatKernel n t z * A (x - z)) := by
      simpa only [sub_sub_cancel] using (integrable_heatKernel_mul hlin x ht).comp_sub_left x
    have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ heatKernel n t z * A x) :=
      (integrable_heatKernel ht).mul_const (A x)
    have hmul : (fun z ↦ heatKernel n t z * (A (x - z) - A x)) =
        fun z ↦ heatKernel n t z * A (x - z) - heatKernel n t z * A x := by ext z; ring
    rw [hmul, integral_sub h1 h2, integral_mul_const, integral_heatKernel ht, one_mul]
  rw [hsub]
  have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      L * (‖z‖ * heatKernel n t z)) := by
    have h := (integrable_norm_pow_mul_exp_neg_mul_sq (n := n) 1 (b := 1 / (4 * t))
      (by positivity)).const_mul (L * (√(4 * Real.pi * t))⁻¹ ^ n)
    convert h using 1; ext z; rw [heatKernel_def, pow_one]; ring_nf
  calc |∫ z, heatKernel n t z * (A (x - z) - A x)|
      = ‖∫ z, heatKernel n t z * (A (x - z) - A x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z, L * (‖z‖ * heatKernel n t z) :=
        norm_integral_le_of_norm_le hdom (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos ht z)]
          have h := hA (x - z) x
          rw [sub_sub_cancel_left, norm_neg] at h
          have hk := heatKernel_nonneg ht z
          nlinarith)
    _ = L * ∫ z, ‖z‖ * heatKernel n t z := integral_const_mul _ _
    _ ≤ L * √(2 * (n : ℝ) * t) :=
        mul_le_mul_of_nonneg_left (integral_norm_mul_heatKernel_le ht) hL

/-- Scale-change representation $(K_{\tau^2} * A)(x) = \int K_1(w) A(x - \tau w)\,dw$. -/
theorem heatConv_eq_scale {n : ℕ} (A : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) :
    heatConv n A x (τ ^ 2) =
      ∫ w : EuclideanSpace ℝ (Fin n), heatKernel n 1 w * A (x - τ • w) := by
  rw [heatConv_eq_sub]
  have hK_sc : ∀ w : EuclideanSpace ℝ (Fin n),
      heatKernel n 1 w = τ ^ n * heatKernel n (τ ^ 2) (τ • w) := fun w ↦ by
    simp only [heatKernel_def]
    have harg : -(‖τ • w‖ ^ 2) / (4 * τ ^ 2) = -(‖w‖ ^ 2) / (4 * 1) := by
      rw [norm_smul, Real.norm_of_nonneg hτ.le, mul_pow]
      field_simp [hτ.ne']
    rw [harg]
    have hsqrt : √(4 * Real.pi * τ ^ 2) = τ * √(4 * Real.pi * 1) := by
      rw [show 4 * Real.pi * τ ^ 2 = τ ^ 2 * (4 * Real.pi * 1) by ring,
        Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq hτ.le]
    rw [hsqrt, mul_inv, mul_pow]
    have hne : τ ^ n ≠ 0 := (pow_pos hτ n).ne'
    rw [inv_pow]
    calc (√(4 * Real.pi * 1) ^ n)⁻¹ * Real.exp (-(‖w‖ ^ 2) / (4 * 1))
        = (τ ^ n * (τ ^ n)⁻¹) * ((√(4 * Real.pi * 1) ^ n)⁻¹ *
            Real.exp (-(‖w‖ ^ 2) / (4 * 1))) := by rw [mul_inv_cancel₀ hne, one_mul]
      _ = _ := by ring
  have hfun : (fun w : EuclideanSpace ℝ (Fin n) ↦ heatKernel n 1 w * A (x - τ • w)) =
      fun w ↦ τ ^ n * (heatKernel n (τ ^ 2) (τ • w) * A (x - τ • w)) := by
    ext w; rw [hK_sc w]; ring
  rw [hfun, integral_const_mul]
  have hsc := Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (fun z ↦ heatKernel n (τ ^ 2) z * A (x - z)) τ (hR := hτ.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsc
  rw [hsc, ← mul_assoc, mul_inv_cancel₀ (pow_pos hτ n).ne', one_mul]

/-- Spatial gradient bound for the heat extension of an `L`-Lipschitz function:
$|\partial_i (K_t * A)(x)| \le L$. -/
theorem abs_heatConvDx_le_of_lipschitz {n : ℕ} {A : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hA : ∀ x y, |A x - A y| ≤ L * ‖x - y‖)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    |heatConvDx n A i x t| ≤ L := by
  have hlin := hasLinearGrowth_of_lipschitz hL hA
  have hd := hasDerivAt_heatConv_coord hlin i x ht
  have hK_int := integrable_heatKernel (n := n) ht
  have hslope : ∀ h : ℝ, h ≠ 0 →
      |slope (fun s ↦ heatConv n A (x + s • EuclideanSpace.single i (1 : ℝ)) t) 0 h| ≤ L := by
    intro h hh
    rw [slope_def_field, zero_smul, add_zero, sub_zero, abs_div]
    have hdiff : heatConv n A (x + h • EuclideanSpace.single i (1 : ℝ)) t - heatConv n A x t =
        ∫ z, heatKernel n t z *
          (A (x + h • EuclideanSpace.single i (1 : ℝ) - z) - A (x - z)) := by
      rw [heatConv_eq_sub, heatConv_eq_sub]
      have hi1 : Integrable (fun z ↦ heatKernel n t z *
          A (x + h • EuclideanSpace.single i (1 : ℝ) - z)) := by
        simpa only [sub_sub_cancel] using
          (integrable_heatKernel_mul hlin
            (x + h • EuclideanSpace.single i (1 : ℝ)) ht).comp_sub_left
            (x + h • EuclideanSpace.single i (1 : ℝ))
      have hi2 : Integrable (fun z ↦ heatKernel n t z * A (x - z)) := by
        simpa only [sub_sub_cancel] using (integrable_heatKernel_mul hlin x ht).comp_sub_left x
      have hm : (fun z ↦ heatKernel n t z *
          (A (x + h • EuclideanSpace.single i (1 : ℝ) - z) - A (x - z))) =
          fun z ↦ heatKernel n t z * A (x + h • EuclideanSpace.single i (1 : ℝ) - z) -
            heatKernel n t z * A (x - z) := by ext z; ring
      rw [hm, integral_sub hi1 hi2]
    rw [hdiff]
    have hnum : |∫ z, heatKernel n t z *
        (A (x + h • EuclideanSpace.single i (1 : ℝ) - z) - A (x - z))| ≤ L * |h| := by
      calc |∫ z, heatKernel n t z *
              (A (x + h • EuclideanSpace.single i (1 : ℝ) - z) - A (x - z))|
          = ‖∫ z, heatKernel n t z *
              (A (x + h • EuclideanSpace.single i (1 : ℝ) - z) - A (x - z))‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ z, (L * |h|) * heatKernel n t z :=
            norm_integral_le_of_norm_le (hK_int.const_mul (L * |h|))
              (Filter.Eventually.of_forall fun z ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos ht z)]
                have hlip := hA (x + h • EuclideanSpace.single i (1 : ℝ) - z) (x - z)
                have harg : (x + h • EuclideanSpace.single i (1 : ℝ) - z) - (x - z) =
                    h • EuclideanSpace.single i (1 : ℝ) := by abel
                rw [harg, norm_smul, Real.norm_eq_abs, norm_single_one, mul_one] at hlip
                have hk := heatKernel_nonneg ht z
                nlinarith)
        _ = L * |h| := by rw [integral_const_mul, integral_heatKernel ht, mul_one]
    exact (div_le_iff₀ (abs_pos.mpr hh)).mpr hnum
  have htend := (hasDerivAt_iff_tendsto_slope.mp hd).norm
  have hle_ev : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ),
      ‖slope (fun s ↦ heatConv n A
        (x + s • EuclideanSpace.single i (1 : ℝ)) t) 0 h‖ ≤ L := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [Real.norm_eq_abs]; exact hslope h hh
  simpa [Real.norm_eq_abs] using le_of_tendsto htend hle_ev

/-- Vertical derivative bound for the heat extension of an `L`-Lipschitz function:
$|2 \tau \, \partial_t (K_{\tau^2} * A)(x)| \le L \sqrt{2 n}$. -/
theorem abs_two_mul_heatConvDt_le_of_lipschitz {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hA : ∀ x y, |A x - A y| ≤ L * ‖x - y‖)
    (x : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) :
    |2 * τ * heatConvDt n A x (τ ^ 2)| ≤ L * √(2 * (n : ℝ)) := by
  have hlin := hasLinearGrowth_of_lipschitz hL hA
  have hd : HasDerivAt (fun s : ℝ ↦ heatConv n A x (s ^ 2))
      (2 * τ * heatConvDt n A x (τ ^ 2)) τ := by
    have h0 := hasDerivAt_heatConv_time hlin x (t := τ ^ 2) (by positivity)
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * τ) τ := by
      convert hasDerivAt_pow 2 τ using 1; ring
    simpa only [Function.comp_def, mul_comm] using
      HasDerivAt.comp (h := fun s : ℝ ↦ s ^ 2) τ h0 hsq
  have hdom_w : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ * heatKernel n 1 w) := by
    have h := (integrable_norm_pow_mul_exp_neg_mul_sq (n := n) 1 (b := 1 / (4 * 1))
      (by positivity)).const_mul ((√(4 * Real.pi * 1))⁻¹ ^ n)
    convert h using 1; ext w; rw [heatKernel_def, pow_one]; ring_nf
  have hint_scale : ∀ s : ℝ, 0 < s →
      Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ heatKernel n 1 w * A (x - s • w)) := by
    intro s hs
    rcases hlin with ⟨hcont, C, hC, hbd⟩
    have h0 := integrable_exp_neg_mul_norm_sq (n := n) (b := 1 / 4) (by positivity)
    have h1 := integrable_norm_pow_mul_exp_neg_mul_sq (n := n) 1 (b := 1 / 4) (by positivity)
    have hdom := ((h0.const_mul (C * (1 + ‖x‖))).add (h1.const_mul (C * s))).const_mul
      ((√(4 * Real.pi * 1))⁻¹ ^ n)
    refine hdom.mono' (by simp only [heatKernel_def]; fun_prop)
      (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos one_pos w), heatKernel_def]
    have harg : -(‖w‖ ^ 2) / (4 * 1) = -(1 / 4) * ‖w‖ ^ 2 := by ring
    rw [harg]
    have htri : ‖x - s • w‖ ≤ ‖x‖ + s * ‖w‖ := by
      calc ‖x - s • w‖ ≤ ‖x‖ + ‖s • w‖ := norm_sub_le _ _
        _ = ‖x‖ + s * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
    have hw := hbd (x - s • w)
    have hfac : |A (x - s • w)| ≤ C * (1 + ‖x‖) + C * s * ‖w‖ ^ 1 := by
      rw [pow_one]; nlinarith
    have hpos : 0 ≤ (√(4 * Real.pi * 1))⁻¹ ^ n * Real.exp (-(1 / 4) * ‖w‖ ^ 2) := by
      positivity
    calc (√(4 * Real.pi * 1))⁻¹ ^ n * Real.exp (-(1 / 4) * ‖w‖ ^ 2) * |A (x - s • w)|
        ≤ (√(4 * Real.pi * 1))⁻¹ ^ n * Real.exp (-(1 / 4) * ‖w‖ ^ 2) *
            (C * (1 + ‖x‖) + C * s * ‖w‖ ^ 1) := mul_le_mul_of_nonneg_left hfac hpos
      _ = _ := by simp only [Pi.add_apply]; ring
  have htend := (hasDerivAt_iff_tendsto_slope.mp hd).norm
  have hle_ev : ∀ᶠ s : ℝ in 𝓝[≠] τ,
      ‖slope (fun u ↦ heatConv n A x (u ^ 2)) τ s‖ ≤ L * √(2 * (n : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hτ)] with s hs_ne hs_pos
    rw [Real.norm_eq_abs, slope_def_field, abs_div]
    rw [heatConv_eq_scale A x hs_pos, heatConv_eq_scale A x hτ]
    rw [← integral_sub (hint_scale s hs_pos) (hint_scale τ hτ)]
    have hnum : |∫ w, (heatKernel n 1 w * A (x - s • w) -
          heatKernel n 1 w * A (x - τ • w))| ≤
        L * √(2 * (n : ℝ)) * |s - τ| := by
      calc |∫ w, (heatKernel n 1 w * A (x - s • w) - heatKernel n 1 w * A (x - τ • w))|
          = ‖∫ w, (heatKernel n 1 w * A (x - s • w) -
              heatKernel n 1 w * A (x - τ • w))‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ w, (L * |s - τ|) * (‖w‖ * heatKernel n 1 w) :=
            norm_integral_le_of_norm_le (hdom_w.const_mul (L * |s - τ|))
              (Filter.Eventually.of_forall fun w ↦ by
                rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (heatKernel_pos one_pos w)]
                have hlip := hA (x - s • w) (x - τ • w)
                have harg : (x - s • w) - (x - τ • w) = -(s - τ) • w := by
                  rw [neg_smul, sub_smul]; abel
                rw [harg, norm_smul, Real.norm_eq_abs, abs_neg] at hlip
                have hk := heatKernel_nonneg one_pos w
                nlinarith)
        _ = (L * |s - τ|) * ∫ w, ‖w‖ * heatKernel n 1 w := integral_const_mul _ _
        _ ≤ (L * |s - τ|) * √(2 * (n : ℝ) * 1) :=
            mul_le_mul_of_nonneg_left (integral_norm_mul_heatKernel_le one_pos) (by positivity)
        _ = L * √(2 * (n : ℝ)) * |s - τ| := by rw [mul_one]; ring
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hs_ne))).mpr hnum
  simpa [Real.norm_eq_abs] using le_of_tendsto htend hle_ev

end LipschitzPointwise

/-! ## 3. Spatial Truncation and Initial Dirichlet Energy Bound -/

section TruncationAndTail

/-- Smooth radial truncation of `A - A 0` at scale `8 R`. -/
noncomputable def truncLip {n : ℕ} (R : ℝ) (A : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  radCut (8 * R) x * (A x - A 0)

/-- Far-field remainder `(1 - radCut (8 * R)) * (A - A 0)`. -/
noncomputable def tailLip {n : ℕ} (R : ℝ) (A : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - radCut (8 * R) x) * (A x - A 0)

@[simp] theorem truncLip_zero {n : ℕ} (R : ℝ) (A : EuclideanSpace ℝ (Fin n) → ℝ) :
    truncLip R A 0 = 0 := by
  simp [truncLip]

@[simp] theorem tailLip_zero {n : ℕ} (R : ℝ) (A : EuclideanSpace ℝ (Fin n) → ℝ) :
    tailLip R A 0 = 0 := by
  simp [tailLip]

theorem truncLip_add_tailLip {n : ℕ} (R : ℝ) (A : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    truncLip R A x + tailLip R A x + A 0 = A x := by
  unfold truncLip tailLip; ring

theorem truncLip_eq_zero_of_norm_ge {n : ℕ} {R : ℝ} (hR : 0 < R)
    (A : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : 12 * R ≤ ‖x‖) : truncLip R A x = 0 := by
  unfold truncLip
  rw [radCut_of_norm_ge (by positivity : (0 : ℝ) < 8 * R) (by linarith), zero_mul]

theorem tailLip_eq_zero_of_norm_le {n : ℕ} {R : ℝ} (hR : 0 < R)
    (A : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ 8 * R) : tailLip R A x = 0 := by
  unfold tailLip
  rw [radCut_of_norm_le (by positivity : (0 : ℝ) < 8 * R) hx, sub_self, zero_mul]

theorem hasGaussianDecay_truncLip {n : ℕ} {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    {A : EuclideanSpace ℝ (Fin n) → ℝ} (hA : ∀ x y, |A x - A y| ≤ L * ‖x - y‖) :
    HasGaussianDecay (truncLip R A) := by
  have hcontA : Continuous A := (hasLinearGrowth_of_lipschitz hL hA).1
  refine ⟨(continuous_radCut (8 * R)).mul (hcontA.sub continuous_const),
    12 * L * R * Real.exp ((12 * R) ^ 2), 1, by positivity, one_pos, fun x ↦ ?_⟩
  by_cases hx : 12 * R ≤ ‖x‖
  · rw [truncLip_eq_zero_of_norm_ge hR A hx, abs_zero]; positivity
  · push Not at hx
    unfold truncLip
    rw [abs_mul, abs_of_nonneg (radCut_nonneg _ _)]
    have h1 : radCut (8 * R) x ≤ 1 := radCut_le_one _ _
    have h2 : |A x - A 0| ≤ 12 * L * R := by
      have h := hA x 0; rw [sub_zero] at h; nlinarith
    have h3 : (1 : ℝ) ≤ Real.exp ((12 * R) ^ 2) * Real.exp (-1 * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [norm_nonneg x])
    calc radCut (8 * R) x * |A x - A 0| ≤ 1 * (12 * L * R) :=
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 12 * L * R * 1 := by ring
      _ ≤ 12 * L * R * (Real.exp ((12 * R) ^ 2) * Real.exp (-1 * ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring

theorem hasLinearGrowth_tailLip {n : ℕ} {R L : ℝ} (hL : 0 ≤ L)
    {A : EuclideanSpace ℝ (Fin n) → ℝ} (hA : ∀ x y, |A x - A y| ≤ L * ‖x - y‖) :
    HasLinearGrowth (tailLip R A) := by
  have hcontA : Continuous A := (hasLinearGrowth_of_lipschitz hL hA).1
  refine ⟨(continuous_const.sub (continuous_radCut (8 * R))).mul (hcontA.sub continuous_const),
    L, hL, fun x ↦ ?_⟩
  unfold tailLip
  have hrc0 := radCut_nonneg (8 * R) x
  have hrc1 := radCut_le_one (8 * R) x
  rw [abs_mul, abs_of_nonneg (by linarith)]
  have hAx : |A x - A 0| ≤ L * ‖x‖ := by simpa using hA x 0
  calc (1 - radCut (8 * R) x) * |A x - A 0| ≤ 1 * (L * ‖x‖) :=
        mul_le_mul (by linarith) hAx (abs_nonneg _) zero_le_one
    _ ≤ L * (1 + ‖x‖) := by nlinarith

theorem lipschitz_truncLip {n : ℕ} {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    {A : EuclideanSpace ℝ (Fin n) → ℝ} (hA : ∀ x y, |A x - A y| ≤ L * ‖x - y‖)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |truncLip R A x - truncLip R A y| ≤ 9 * L * ‖x - y‖ := by
  have hcase : ∀ u v : EuclideanSpace ℝ (Fin n), ‖u‖ ≤ 12 * R →
      |truncLip R A u - truncLip R A v| ≤ 9 * L * ‖u - v‖ := fun u v hu ↦ by
    unfold truncLip
    have hsplit : radCut (8 * R) u * (A u - A 0) - radCut (8 * R) v * (A v - A 0) =
        (radCut (8 * R) u - radCut (8 * R) v) * (A u - A 0) +
          radCut (8 * R) v * (A u - A v) := by ring
    rw [hsplit]
    have h1 : |(radCut (8 * R) u - radCut (8 * R) v) * (A u - A 0)| ≤
        (15 / 2 : ℝ) * L * ‖u - v‖ := by
      rw [abs_mul]
      have hrc := lipschitz_radCut (by positivity : (0 : ℝ) < 8 * R) u v
      have hAu : |A u - A 0| ≤ 12 * L * R := by
        have h := hA u 0; rw [sub_zero] at h; nlinarith
      calc |radCut (8 * R) u - radCut (8 * R) v| * |A u - A 0|
          ≤ ((5 / (8 * R)) * ‖u - v‖) * (12 * L * R) :=
            mul_le_mul hrc hAu (abs_nonneg _) (by positivity)
        _ = (15 / 2 : ℝ) * L * ‖u - v‖ := by field_simp [hR.ne']; ring
    have h2 : |radCut (8 * R) v * (A u - A v)| ≤ L * ‖u - v‖ := by
      rw [abs_mul, abs_of_nonneg (radCut_nonneg _ _)]
      calc radCut (8 * R) v * |A u - A v| ≤ 1 * (L * ‖u - v‖) :=
            mul_le_mul (radCut_le_one (8 * R) v) (hA u v) (abs_nonneg _) zero_le_one
        _ = L * ‖u - v‖ := one_mul _
    calc |(radCut (8 * R) u - radCut (8 * R) v) * (A u - A 0) +
            radCut (8 * R) v * (A u - A v)|
        ≤ |(radCut (8 * R) u - radCut (8 * R) v) * (A u - A 0)| +
            |radCut (8 * R) v * (A u - A v)| := abs_add_le _ _
      _ ≤ (15 / 2 : ℝ) * L * ‖u - v‖ + L * ‖u - v‖ := add_le_add h1 h2
      _ ≤ 9 * L * ‖u - v‖ := by nlinarith [norm_nonneg (u - v)]
  by_cases hx : ‖x‖ ≤ 12 * R
  · exact hcase x y hx
  · by_cases hy : ‖y‖ ≤ 12 * R
    · rw [abs_sub_comm, norm_sub_rev]; exact hcase y x hy
    · push Not at hx hy
      rw [truncLip_eq_zero_of_norm_ge hR A hx.le, truncLip_eq_zero_of_norm_ge hR A hy.le,
        sub_self, abs_zero]; positivity

private lemma pow_rpow_exp_bound (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ ((k : ℝ) / 2) * Real.exp (-u) ≤ ((k + 1).factorial : ℝ) + 1 := by
  have h1 : u ^ ((k : ℝ) / 2) ≤ 1 + u ^ k := by
    rcases le_total u 1 with h | h
    · have : u ^ ((k : ℝ) / 2) ≤ 1 := Real.rpow_le_one hu h (by positivity)
      linarith [pow_nonneg hu k]
    · have : u ^ ((k : ℝ) / 2) ≤ u ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h (by linarith [Nat.cast_nonneg (α := ℝ) k])
      rw [Real.rpow_natCast] at this; linarith
  have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 := exp_poly_bound k hu
  have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  calc u ^ ((k : ℝ) / 2) * Real.exp (-u)
      ≤ (1 + u ^ k) * Real.exp (-u) := by gcongr
    _ = Real.exp (-u) + u ^ k * Real.exp (-u) := by ring
    _ ≤ 1 + (k.factorial : ℝ) := add_le_add hexp1 h2
    _ ≤ ((k + 1).factorial : ℝ) + 1 := by linarith

private lemma norm_pow_mul_rpow_exp_le (n k : ℕ) {t : ℝ} (ht : 0 < t)
    {z : EuclideanSpace ℝ (Fin n)} (hz : 0 < ‖z‖) :
    ‖z‖ ^ k * t ^ (-(((n + k + 1 : ℕ) : ℝ) / 2)) * Real.exp (-(‖z‖ ^ 2) / (8 * t)) ≤
      (8 : ℝ) ^ (((n + k + 1 : ℕ) : ℝ) / 2) * (((n + k + 2).factorial : ℝ) + 1) /
        ‖z‖ ^ (n + 1) := by
  set m : ℕ := n + k + 1
  set u : ℝ := ‖z‖ ^ 2 / (8 * t)
  have hu : 0 < u := by positivity
  have hid : ‖z‖ ^ k * t ^ (-((m : ℝ) / 2)) =
      (8 : ℝ) ^ ((m : ℝ) / 2) * u ^ ((m : ℝ) / 2) / ‖z‖ ^ (n + 1) := by
    have h8u : 8 * u = ‖z‖ ^ 2 / t := by dsimp only [u]; field_simp [ht.ne']
    have hrpow : (8 : ℝ) ^ ((m : ℝ) / 2) * u ^ ((m : ℝ) / 2) =
        ‖z‖ ^ m * t ^ (-((m : ℝ) / 2)) := by
      rw [← Real.mul_rpow (by positivity) hu.le, h8u, Real.div_rpow (sq_nonneg _) ht.le,
        ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z),
        show ((2 : ℕ) : ℝ) * ((m : ℝ) / 2) = (m : ℝ) by push_cast; ring, Real.rpow_natCast,
        div_eq_mul_inv, Real.rpow_neg ht.le]
    have hpow : ‖z‖ ^ m = ‖z‖ ^ (n + 1) * ‖z‖ ^ k := by
      rw [← pow_add]; congr 1; dsimp only [m]; omega
    rw [hrpow, hpow, mul_assoc, mul_div_cancel_left₀ _ (pow_pos hz (n + 1)).ne']
  have hexp : -(‖z‖ ^ 2) / (8 * t) = -u := by dsimp only [u]; ring
  rw [hid, hexp]
  have hp := pow_rpow_exp_bound m hu.le
  have h1 : (8 : ℝ) ^ ((m : ℝ) / 2) * u ^ ((m : ℝ) / 2) / ‖z‖ ^ (n + 1) * Real.exp (-u) =
      (8 : ℝ) ^ ((m : ℝ) / 2) * (u ^ ((m : ℝ) / 2) * Real.exp (-u)) /
        ‖z‖ ^ (n + 1) := by ring
  rw [h1, show n + k + 2 = m + 1 by rfl]
  gcongr

private lemma rpow_heat_factor (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (√(4 * Real.pi * t))⁻¹ ^ n = (√(4 * Real.pi))⁻¹ ^ n * t ^ (-((n : ℝ) / 2)) := by
  rw [Real.sqrt_mul (by positivity) t, mul_inv, mul_pow]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  congr 1; ring

/-- Uniform initial Dirichlet-energy bound for `truncLip R A`:
$E_1(\widetilde{A}, a) \le C_{E_1}(n) L^2 R^n$ for every $0 < a \le R^2 / 2$. -/
theorem heatE1_truncLip_le {n : ℕ} {R L a : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (ha : 0 < a) (haR : a ≤ R ^ 2 / 2)
    {A : EuclideanSpace ℝ (Fin n) → ℝ} (hA : ∀ x y, |A x - A y| ≤ L * ‖x - y‖) :
    heatE1 n (truncLip R A) a ≤
      ((n : ℝ) * (81 * (24 : ℝ) ^ n * (volume (Metric.closedBall
          (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal +
        (((√(4 * Real.pi))⁻¹ ^ n * (8 : ℝ) ^ (((n + 2 : ℕ) : ℝ) / 2) *
          (((n + 3).factorial : ℝ) + 1) *
          (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) ^ 2) *
          (√(Real.pi / (1 / 8))) ^ n)) * L ^ 2 * R ^ n := by
  let g := truncLip R A
  have hg_dec := hasGaussianDecay_truncLip hR hL hA
  have hg_lip : ∀ x y, |g x - g y| ≤ 9 * L * ‖x - y‖ := lipschitz_truncLip hR hL hA
  set B24 : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (24 * R)
  set B12 : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (12 * R)
  set ω_n : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hvol_B : ∀ r : ℝ, 0 < r →
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).toReal = r ^ n * ω_n := by
    intro r hr
    dsimp only [ω_n]
    rw [Measure.addHaar_closedBall volume _ hr.le,
      Measure.addHaar_closedBall volume (0 : EuclideanSpace ℝ (Fin n)) zero_le_one,
      finrank_euclideanSpace_fin, one_pow, ENNReal.ofReal_one, one_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le n)]
  have hdx_int : ∀ i : Fin n, Integrable (fun x ↦ (heatConvDx n g i x a) ^ 2) := fun i ↦ by
    obtain ⟨M, β, _, hβ, hbd⟩ := gaussian_bound_heatConvDx hg_dec i ha le_rfl
    have hcont : Continuous (fun x ↦ heatConvDx n g i x a) :=
      continuous_iff_continuousAt.mpr fun x ↦
        (continuousAt_heatConvDx hg_dec.hasLinearGrowth i x ha).comp (f := fun y ↦ (y, a))
          (continuous_id.prodMk continuous_const).continuousAt
    have hM0 : 0 ≤ M := by
      have h0 := hbd 0 a ⟨le_rfl, le_rfl⟩
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Real.exp_zero, mul_one] at h0
      exact (abs_nonneg _).trans h0
    refine ((integrable_exp_neg_mul_norm_sq (n := n) (b := 2 * β) (by positivity)).const_mul
      (M ^ 2)).mono' (hcont.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc |heatConvDx n g i x a| ^ 2 ≤ (M * Real.exp (-β * ‖x‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hbd x a ⟨le_rfl, le_rfl⟩) 2
      _ = M ^ 2 * Real.exp (-(2 * β) * ‖x‖ ^ 2) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  set C_far : ℝ := (√(4 * Real.pi))⁻¹ ^ n * (8 : ℝ) ^ (((n + 2 : ℕ) : ℝ) / 2) *
    (((n + 3).factorial : ℝ) + 1) * ω_n
  have hfar : ∀ i : Fin n, ∀ x ∉ B24,
      |heatConvDx n g i x a| ≤ C_far * L * Real.exp (-(1 / (16 * R ^ 2)) * ‖x‖ ^ 2) := by
    intro i x hx
    have hx_gt : 24 * R < ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx; linarith
    rw [heatConvDx_def]
    have hsplit : ∫ y, heatKernelDx n i a (x - y) * g y =
        ∫ y in B12, heatKernelDx n i a (x - y) * g y := by
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ B12
      · exact (Set.indicator_of_mem (M := ℝ) hy
          (fun y ↦ heatKernelDx n i a (x - y) * g y)).symm
      · rw [Set.indicator_of_notMem (M := ℝ) hy (fun y ↦ heatKernelDx n i a (x - y) * g y)]
        dsimp only [g]
        rw [truncLip_eq_zero_of_norm_ge hR A (by
          rw [Metric.mem_closedBall, dist_zero_right] at hy; linarith), mul_zero]
    rw [hsplit]
    have hpt : ∀ y ∈ B12,
        ‖heatKernelDx n i a (x - y) * g y‖ ≤
          (C_far / ω_n * L * Real.exp (-(1 / (16 * R ^ 2)) * ‖x‖ ^ 2)) / (12 * R) ^ n := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      have hxy_ge1 : ‖x‖ / 2 ≤ ‖x - y‖ := by
        have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
          calc ‖x‖ = ‖(x - y) + y‖ := congrArg norm (by abel)
            _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
        linarith
      have hxy_ge : 12 * R ≤ ‖x - y‖ := by linarith
      have hxy_pos : 0 < ‖x - y‖ := by linarith
      rw [Real.norm_eq_abs, abs_mul]
      have hg_bd : |g y| ≤ 12 * L * R := by
        dsimp only [g, truncLip]
        rw [abs_mul, abs_of_nonneg (radCut_nonneg _ _)]
        have h2 := hA y 0; rw [sub_zero] at h2
        calc radCut (8 * R) y * |A y - A 0| ≤ 1 * (L * ‖y‖) :=
              mul_le_mul (radCut_le_one (8 * R) y) h2 (abs_nonneg _) zero_le_one
          _ ≤ 12 * L * R := by nlinarith
      have hK_bd : |heatKernelDx n i a (x - y)| ≤
          ((√(4 * Real.pi))⁻¹ ^ n * (8 : ℝ) ^ (((n + 2 : ℕ) : ℝ) / 2) *
            (((n + 3).factorial : ℝ) + 1)) / (12 * R) ^ (n + 1) *
            Real.exp (-(1 / (16 * R ^ 2)) * ‖x‖ ^ 2) := by
        rw [heatKernelDx_def, heatKernel_def, abs_mul, abs_div, abs_neg,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * a),
          abs_of_pos (by positivity : (0 : ℝ) < (√(4 * Real.pi * a))⁻¹ ^ n *
            Real.exp (-(‖x - y‖ ^ 2) / (4 * a)))]
        have hxi : |(x - y) i| ≤ ‖x - y‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
        have hexp_split : Real.exp (-(‖x - y‖ ^ 2) / (4 * a)) =
            Real.exp (-(‖x - y‖ ^ 2) / (8 * a)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * a)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp2 : Real.exp (-(‖x - y‖ ^ 2) / (8 * a)) ≤
            Real.exp (-(1 / (16 * R ^ 2)) * ‖x‖ ^ 2) := by
          apply Real.exp_le_exp.mpr
          have h1 : ‖x‖ ^ 2 / (16 * R ^ 2) ≤ ‖x - y‖ ^ 2 / (8 * a) := by
            have hnum : ‖x‖ ^ 2 / 4 ≤ ‖x - y‖ ^ 2 := by nlinarith [norm_nonneg x]
            calc ‖x‖ ^ 2 / (16 * R ^ 2) = (‖x‖ ^ 2 / 4) / (4 * R ^ 2) := by ring
              _ ≤ ‖x - y‖ ^ 2 / (8 * a) :=
                div_le_div₀ (sq_nonneg _) hnum (by positivity) (by linarith)
          linarith [show -(1 / (16 * R ^ 2)) * ‖x‖ ^ 2 = -(‖x‖ ^ 2 / (16 * R ^ 2)) by ring,
            show -(‖x - y‖ ^ 2) / (8 * a) = -(‖x - y‖ ^ 2 / (8 * a)) by ring]
        have hcomb : ‖x - y‖ / a * a ^ (-((n : ℝ) / 2)) =
            ‖x - y‖ ^ 1 * a ^ (-(((n + 1 + 1 : ℕ) : ℝ) / 2)) := by
          rw [pow_one, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one a, ← Real.rpow_add ha]
          congr 2; push_cast; ring
        have habs := norm_pow_mul_rpow_exp_le n 1 ha hxy_pos
        have hden : (12 * R) ^ (n + 1) ≤ ‖x - y‖ ^ (n + 1) :=
          pow_le_pow_left₀ (by positivity) hxy_ge (n + 1)
        calc |(x - y) i| / (2 * a) * ((√(4 * Real.pi * a))⁻¹ ^ n *
                Real.exp (-(‖x - y‖ ^ 2) / (4 * a)))
            ≤ ‖x - y‖ / a * ((√(4 * Real.pi))⁻¹ ^ n * a ^ (-((n : ℝ) / 2)) *
                (Real.exp (-(‖x - y‖ ^ 2) / (8 * a)) *
                  Real.exp (-(‖x - y‖ ^ 2) / (8 * a)))) := by
              rw [rpow_heat_factor n ha, hexp_split]
              have hle1 : |(x - y) i| / (2 * a) ≤ ‖x - y‖ / a :=
                le_trans (div_le_div_of_nonneg_right hxi (by positivity))
                  (div_le_div_of_nonneg_left (norm_nonneg _) ha (by linarith))
              exact mul_le_mul_of_nonneg_right hle1 (by positivity)
          _ = (√(4 * Real.pi))⁻¹ ^ n *
                (‖x - y‖ ^ 1 * a ^ (-(((n + 1 + 1 : ℕ) : ℝ) / 2)) *
                  Real.exp (-(‖x - y‖ ^ 2) / (8 * a))) *
                Real.exp (-(‖x - y‖ ^ 2) / (8 * a)) := by rw [← hcomb]; ring
          _ ≤ (√(4 * Real.pi))⁻¹ ^ n *
                ((8 : ℝ) ^ (((n + 1 + 1 : ℕ) : ℝ) / 2) * (((n + 1 + 2).factorial : ℝ) + 1) /
                  ‖x - y‖ ^ (n + 1)) *
                Real.exp (-(1 / (16 * R ^ 2)) * ‖x‖ ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left habs (by positivity)) hexp2
                (by positivity) (by positivity)
          _ ≤ ((√(4 * Real.pi))⁻¹ ^ n * (8 : ℝ) ^ (((n + 2 : ℕ) : ℝ) / 2) *
                (((n + 3).factorial : ℝ) + 1)) / (12 * R) ^ (n + 1) *
                Real.exp (-(1 / (16 * R ^ 2)) * ‖x‖ ^ 2) := by
              have hrew : (√(4 * Real.pi))⁻¹ ^ n *
                  ((8 : ℝ) ^ (((n + 1 + 1 : ℕ) : ℝ) / 2) *
                    (((n + 1 + 2).factorial : ℝ) + 1) / ‖x - y‖ ^ (n + 1)) =
                  ((√(4 * Real.pi))⁻¹ ^ n * (8 : ℝ) ^ (((n + 2 : ℕ) : ℝ) / 2) *
                    (((n + 3).factorial : ℝ) + 1)) / ‖x - y‖ ^ (n + 1) := by
                have h1 : n + 1 + 1 = n + 2 := by omega
                have h2 : n + 1 + 2 = n + 3 := by omega
                rw [h1, h2]; ring
              rw [hrew]
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left (by positivity) (by positivity) hden) (by positivity)
      have hcalc : ((√(4 * Real.pi))⁻¹ ^ n * (8 : ℝ) ^ (((n + 2 : ℕ) : ℝ) / 2) *
            (((n + 3).factorial : ℝ) + 1)) / (12 * R) ^ (n + 1) *
            Real.exp (-(1 / (16 * R ^ 2)) * ‖x‖ ^ 2) * (12 * L * R) =
          (C_far / ω_n * L * Real.exp (-(1 / (16 * R ^ 2)) * ‖x‖ ^ 2)) / (12 * R) ^ n := by
        dsimp only [C_far]; rw [pow_succ]; field_simp [hω_pos.ne', hR.ne']
      calc |heatKernelDx n i a (x - y)| * |g y|
          ≤ (((√(4 * Real.pi))⁻¹ ^ n * (8 : ℝ) ^ (((n + 2 : ℕ) : ℝ) / 2) *
              (((n + 3).factorial : ℝ) + 1)) / (12 * R) ^ (n + 1) *
              Real.exp (-(1 / (16 * R ^ 2)) * ‖x‖ ^ 2)) * (12 * L * R) :=
            mul_le_mul hK_bd hg_bd (abs_nonneg _) (by positivity)
        _ = _ := hcalc
    have hconst_int : IntegrableOn
        (fun _ : EuclideanSpace ℝ (Fin n) ↦
          (C_far / ω_n * L * Real.exp (-(1 / (16 * R ^ 2)) * ‖x‖ ^ 2)) / (12 * R) ^ n) B12 :=
      integrableOn_const (hs := measure_closedBall_lt_top.ne)
    calc |∫ y in B12, heatKernelDx n i a (x - y) * g y|
        = ‖∫ y in B12, heatKernelDx n i a (x - y) * g y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ _ in B12,
            (C_far / ω_n * L * Real.exp (-(1 / (16 * R ^ 2)) * ‖x‖ ^ 2)) / (12 * R) ^ n :=
          norm_integral_le_of_norm_le hconst_int
            ((ae_restrict_iff' measurableSet_closedBall).mpr (Filter.Eventually.of_forall hpt))
      _ = (volume B12).toReal *
            ((C_far / ω_n * L * Real.exp (-(1 / (16 * R ^ 2)) * ‖x‖ ^ 2)) / (12 * R) ^ n) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      _ = C_far * L * Real.exp (-(1 / (16 * R ^ 2)) * ‖x‖ ^ 2) := by
          rw [hvol_B (12 * R) (by positivity)]
          field_simp [hω_pos.ne', hR.ne']
  rw [heatE1_def, integral_finsetSum _ fun i _ ↦ hdx_int i]
  have hcoord_le : ∀ i : Fin n, ∫ x, (heatConvDx n g i x a) ^ 2 ≤
      (81 * (24 : ℝ) ^ n * ω_n + C_far ^ 2 * (√(Real.pi / (1 / 8))) ^ n) * L ^ 2 * R ^ n := by
    intro i
    rw [← integral_add_compl (s := B24) measurableSet_closedBall (hdx_int i)]
    have hnear : ∫ x in B24, (heatConvDx n g i x a) ^ 2 ≤
        81 * (24 : ℝ) ^ n * ω_n * L ^ 2 * R ^ n := by
      have hbd_in : ∀ x ∈ B24, (heatConvDx n g i x a) ^ 2 ≤ (9 * L) ^ 2 := fun x _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_heatConvDx_le_of_lipschitz (by positivity) hg_lip i x ha) 2
      calc ∫ x in B24, (heatConvDx n g i x a) ^ 2
          ≤ ∫ _ in B24, (9 * L) ^ 2 :=
            setIntegral_mono_on (hdx_int i).integrableOn
              (integrableOn_const (hs := measure_closedBall_lt_top.ne))
              measurableSet_closedBall hbd_in
        _ = (volume B24).toReal * (9 * L) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def]
        _ = 81 * (24 : ℝ) ^ n * ω_n * L ^ 2 * R ^ n := by
            rw [hvol_B (24 * R) (by positivity), mul_pow]; ring
    have hout : ∫ x in B24ᶜ, (heatConvDx n g i x a) ^ 2 ≤
        C_far ^ 2 * (√(Real.pi / (1 / 8))) ^ n * L ^ 2 * R ^ n := by
      have hdom_out : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
          (C_far * L) ^ 2 * Real.exp (-(1 / (8 * R ^ 2)) * ‖x‖ ^ 2)) :=
        (integrable_exp_neg_mul_norm_sq (n := n) (b := 1 / (8 * R ^ 2))
          (by positivity)).const_mul _
      have hle_out : ∫ x in B24ᶜ, (heatConvDx n g i x a) ^ 2 ≤
          ∫ x in B24ᶜ, (C_far * L) ^ 2 * Real.exp (-(1 / (8 * R ^ 2)) * ‖x‖ ^ 2) := by
        refine setIntegral_mono_on (hdx_int i).integrableOn hdom_out.integrableOn
          measurableSet_closedBall.compl fun x hx ↦ ?_
        rw [← sq_abs]
        calc |heatConvDx n g i x a| ^ 2
            ≤ (C_far * L * Real.exp (-(1 / (16 * R ^ 2)) * ‖x‖ ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hfar i x hx) 2
          _ = (C_far * L) ^ 2 * Real.exp (-(1 / (8 * R ^ 2)) * ‖x‖ ^ 2) := by
              rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      have hle_all : ∫ x in B24ᶜ,
            (C_far * L) ^ 2 * Real.exp (-(1 / (8 * R ^ 2)) * ‖x‖ ^ 2) ≤
          ∫ x : EuclideanSpace ℝ (Fin n),
            (C_far * L) ^ 2 * Real.exp (-(1 / (8 * R ^ 2)) * ‖x‖ ^ 2) :=
        setIntegral_le_integral hdom_out (Filter.Eventually.of_forall fun x ↦ by positivity)
      have heval : ∫ x : EuclideanSpace ℝ (Fin n),
            (C_far * L) ^ 2 * Real.exp (-(1 / (8 * R ^ 2)) * ‖x‖ ^ 2) =
          C_far ^ 2 * (√(Real.pi / (1 / 8))) ^ n * L ^ 2 * R ^ n := by
        rw [integral_const_mul, integral_exp_neg_mul_norm_sq]
        have hsqrt : √(Real.pi / (1 / (8 * R ^ 2))) = √(Real.pi / (1 / 8)) * R := by
          rw [show Real.pi / (1 / (8 * R ^ 2)) = Real.pi / (1 / 8) * R ^ 2 by
              field_simp [hR.ne'],
            Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le]
        rw [hsqrt, mul_pow]; ring
      linarith
    linarith
  calc ∑ i : Fin n, ∫ x, (heatConvDx n g i x a) ^ 2
      ≤ ∑ _i : Fin n,
          (81 * (24 : ℝ) ^ n * ω_n + C_far ^ 2 * (√(Real.pi / (1 / 8))) ^ n) * L ^ 2 * R ^ n :=
        Finset.sum_le_sum fun i _ ↦ hcoord_le i
    _ = _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private noncomputable def tailMonoConst (n k : ℕ) : ℝ :=
  (√(4 * Real.pi))⁻¹ ^ n * (8 : ℝ) ^ (((n + k + 1 : ℕ) : ℝ) / 2) *
    (((n + k + 2).factorial : ℝ) + 1) / (6 : ℝ) ^ (n + 1)

private lemma tailMonoConst_nonneg (n k : ℕ) : 0 ≤ tailMonoConst n k := by
  unfold tailMonoConst; positivity

/-- Unified far-field monomial bound: absorbs `t^{-(k + 1)/2} K_t(z)` into `‖z‖^{-(n + 1)}`
and a fixed-scale Gaussian `exp(-‖z‖^2 / (72 R^2))` for `‖z‖ ≥ 6 R`, `0 < t ≤ 9 R^2`. -/
private lemma tail_term_le (n k : ℕ) {R t p : ℝ} (hR : 0 < R) (ht : 0 < t)
    (htR : t ≤ 9 * R ^ 2) {z : EuclideanSpace ℝ (Fin n)} (hz : 6 * R ≤ ‖z‖)
    (hp : p = -(((k + 1 : ℕ) : ℝ) / 2)) :
    ‖z‖ ^ k * t ^ p * heatKernel n t z ≤
      (tailMonoConst n k / R ^ (n + 1)) * Real.exp (-(1 / (72 * R ^ 2)) * ‖z‖ ^ 2) := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have hexp_split : Real.exp (-(‖z‖ ^ 2) / (4 * t)) =
      Real.exp (-(‖z‖ ^ 2) / (8 * t)) * Real.exp (-(‖z‖ ^ 2) / (8 * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-(‖z‖ ^ 2) / (8 * t)) ≤
      Real.exp (-(1 / (72 * R ^ 2)) * ‖z‖ ^ 2) := by
    apply Real.exp_le_exp.mpr
    have h1 : ‖z‖ ^ 2 / (72 * R ^ 2) ≤ ‖z‖ ^ 2 / (8 * t) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    linarith [show -(1 / (72 * R ^ 2)) * ‖z‖ ^ 2 = -(‖z‖ ^ 2 / (72 * R ^ 2)) by ring,
      show -(‖z‖ ^ 2) / (8 * t) = -(‖z‖ ^ 2 / (8 * t)) by ring]
  have hp_comb : t ^ p * t ^ (-((n : ℝ) / 2)) = t ^ (-(((n + k + 1 : ℕ) : ℝ) / 2)) := by
    rw [← Real.rpow_add ht, hp]; congr 1; push_cast; ring
  have habs := norm_pow_mul_rpow_exp_le n k ht hz_pos
  have hden : (6 * R) ^ (n + 1) ≤ ‖z‖ ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity) hz (n + 1)
  have h1 : (√(4 * Real.pi))⁻¹ ^ n *
      ((8 : ℝ) ^ (((n + k + 1 : ℕ) : ℝ) / 2) * (((n + k + 2).factorial : ℝ) + 1) /
        ‖z‖ ^ (n + 1)) ≤ tailMonoConst n k / R ^ (n + 1) := by
    unfold tailMonoConst
    have hrew1 : (√(4 * Real.pi))⁻¹ ^ n *
        ((8 : ℝ) ^ (((n + k + 1 : ℕ) : ℝ) / 2) * (((n + k + 2).factorial : ℝ) + 1) /
          ‖z‖ ^ (n + 1)) =
        ((√(4 * Real.pi))⁻¹ ^ n * (8 : ℝ) ^ (((n + k + 1 : ℕ) : ℝ) / 2) *
          (((n + k + 2).factorial : ℝ) + 1)) / ‖z‖ ^ (n + 1) := by ring
    have hrew2 : (√(4 * Real.pi))⁻¹ ^ n * (8 : ℝ) ^ (((n + k + 1 : ℕ) : ℝ) / 2) *
        (((n + k + 2).factorial : ℝ) + 1) / (6 : ℝ) ^ (n + 1) / R ^ (n + 1) =
        ((√(4 * Real.pi))⁻¹ ^ n * (8 : ℝ) ^ (((n + k + 1 : ℕ) : ℝ) / 2) *
          (((n + k + 2).factorial : ℝ) + 1)) / (6 * R) ^ (n + 1) := by rw [mul_pow]; ring
    rw [hrew1, hrew2]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  calc ‖z‖ ^ k * t ^ p * heatKernel n t z
      = (√(4 * Real.pi))⁻¹ ^ n *
          (‖z‖ ^ k * t ^ (-(((n + k + 1 : ℕ) : ℝ) / 2)) *
            Real.exp (-(‖z‖ ^ 2) / (8 * t))) *
          Real.exp (-(‖z‖ ^ 2) / (8 * t)) := by
        rw [heatKernel_def, rpow_heat_factor n ht, hexp_split, ← hp_comb]; ring
    _ ≤ (√(4 * Real.pi))⁻¹ ^ n *
          ((8 : ℝ) ^ (((n + k + 1 : ℕ) : ℝ) / 2) * (((n + k + 2).factorial : ℝ) + 1) /
            ‖z‖ ^ (n + 1)) *
          Real.exp (-(1 / (72 * R ^ 2)) * ‖z‖ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left habs (by positivity)) hexp2
          (by positivity) (by positivity)
    _ ≤ (tailMonoConst n k / R ^ (n + 1)) * Real.exp (-(1 / (72 * R ^ 2)) * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)

/-- Unified integral wrapper for far-field tail convolutions. -/
private lemma tail_integral_bound {n : ℕ} {R L M : ℝ} (hR : 0 < R) (hL : 0 ≤ L) (hM : 0 ≤ M)
    {A : EuclideanSpace ℝ (Fin n) → ℝ} (hA : ∀ x y, |A x - A y| ≤ L * ‖x - y‖)
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ 2 * R)
    (hpt : ∀ y : EuclideanSpace ℝ (Fin n), 6 * R ≤ ‖x - y‖ →
      |K (x - y)| * ‖x - y‖ ≤
        (M / R ^ (n + 1)) * Real.exp (-(1 / (72 * R ^ 2)) * ‖x - y‖ ^ 2)) :
    |∫ y : EuclideanSpace ℝ (Fin n), K (x - y) * tailLip R A y| ≤
      (4 / 3 : ℝ) * M * (√(72 * Real.pi)) ^ n * L / R := by
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ((4 / 3 : ℝ) * M * L / R ^ (n + 1)) *
        Real.exp (-(1 / (72 * R ^ 2)) * ‖x - y‖ ^ 2)) :=
    ((integrable_exp_neg_mul_norm_sq (n := n) (b := 1 / (72 * R ^ 2))
      (by positivity)).comp_sub_left x).const_mul _
  have hbound : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖K (x - y) * tailLip R A y‖ ≤
        ((4 / 3 : ℝ) * M * L / R ^ (n + 1)) *
          Real.exp (-(1 / (72 * R ^ 2)) * ‖x - y‖ ^ 2) := fun y ↦ by
    by_cases hy : ‖y‖ ≤ 8 * R
    · rw [tailLip_eq_zero_of_norm_le hR A hy, mul_zero, norm_zero]; positivity
    · push Not at hy
      have htri1 : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
        calc ‖y‖ = ‖x - (x - y)‖ := congrArg norm (by abel)
          _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
          _ = ‖x - y‖ + ‖x‖ := add_comm _ _
      have hxy : 6 * R ≤ ‖x - y‖ := by linarith
      have htail : |tailLip R A y| ≤ (4 / 3 : ℝ) * L * ‖x - y‖ := by
        unfold tailLip
        have h0 := radCut_nonneg (8 * R) y
        have h1 := radCut_le_one (8 * R) y
        rw [abs_mul, abs_of_nonneg (by linarith)]
        have hAy : |A y - A 0| ≤ L * ‖y‖ := by simpa using hA y 0
        calc (1 - radCut (8 * R) y) * |A y - A 0| ≤ 1 * (L * ‖y‖) :=
              mul_le_mul (by linarith) hAy (abs_nonneg _) zero_le_one
          _ ≤ (4 / 3 : ℝ) * L * ‖x - y‖ := by nlinarith
      rw [Real.norm_eq_abs, abs_mul]
      calc |K (x - y)| * |tailLip R A y|
          ≤ |K (x - y)| * ((4 / 3 : ℝ) * L * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left htail (abs_nonneg _)
        _ = (4 / 3 : ℝ) * L * (|K (x - y)| * ‖x - y‖) := by ring
        _ ≤ (4 / 3 : ℝ) * L * ((M / R ^ (n + 1)) *
              Real.exp (-(1 / (72 * R ^ 2)) * ‖x - y‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hpt y hxy) (by positivity)
        _ = ((4 / 3 : ℝ) * M * L / R ^ (n + 1)) *
              Real.exp (-(1 / (72 * R ^ 2)) * ‖x - y‖ ^ 2) := by ring
  have heval : ∫ y : EuclideanSpace ℝ (Fin n),
      Real.exp (-(1 / (72 * R ^ 2)) * ‖x - y‖ ^ 2) = (√(72 * Real.pi)) ^ n * R ^ n := by
    rw [integral_sub_left_eq_self (μ := volume)
      (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(1 / (72 * R ^ 2)) * ‖z‖ ^ 2)) x,
      integral_exp_neg_mul_norm_sq]
    have hsqrt : √(Real.pi / (1 / (72 * R ^ 2))) = √(72 * Real.pi) * R := by
      rw [show Real.pi / (1 / (72 * R ^ 2)) = (72 * Real.pi) * R ^ 2 by field_simp [hR.ne'],
        Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le]
    rw [hsqrt, mul_pow]
  calc |∫ y, K (x - y) * tailLip R A y|
      = ‖∫ y, K (x - y) * tailLip R A y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ((4 / 3 : ℝ) * M * L / R ^ (n + 1)) *
          Real.exp (-(1 / (72 * R ^ 2)) * ‖x - y‖ ^ 2) :=
        norm_integral_le_of_norm_le hdom (Filter.Eventually.of_forall hbound)
    _ = ((4 / 3 : ℝ) * M * L / R ^ (n + 1)) * ((√(72 * Real.pi)) ^ n * R ^ n) := by
        rw [integral_const_mul, heval]
    _ = (4 / 3 : ℝ) * M * (√(72 * Real.pi)) ^ n * L / R := by
        rw [pow_succ]; field_simp [hR.ne']

private lemma rpow_neg_nat {t : ℝ} (ht : 0 < t) (m : ℕ) : (t ^ m)⁻¹ = t ^ (-(m : ℝ)) := by
  rw [← Real.rpow_natCast t m, ← Real.rpow_neg ht.le]

private lemma abs_heatConvDxx_tailLip_le {n : ℕ} {R L τ : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (hτ : 0 < τ) (hτR : τ ≤ 3 * R) {A : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ x y, |A x - A y| ≤ L * ‖x - y‖) (j i : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 2 * R) :
    |heatConvDxx n (tailLip R A) j i x (τ ^ 2)| ≤
      (4 / 3 : ℝ) * ((1 / 4 : ℝ) * tailMonoConst n 3 + (1 / 2 : ℝ) * tailMonoConst n 1) *
        (√(72 * Real.pi)) ^ n * L / R := by
  set t : ℝ := τ ^ 2
  have ht : 0 < t := by positivity
  have htR : t ≤ 9 * R ^ 2 := by dsimp only [t]; nlinarith
  rw [heatConvDxx_def]
  refine tail_integral_bound (M := (1 / 4 : ℝ) * tailMonoConst n 3 +
    (1 / 2 : ℝ) * tailMonoConst n 1) hR hL (by
    have h1 := tailMonoConst_nonneg n 3; have h2 := tailMonoConst_nonneg n 1; positivity)
    hA hx fun y hxy ↦ ?_
  set z := x - y
  rw [heatKernelDxx_def, abs_mul, abs_of_pos (heatKernel_pos ht z)]
  have hpoly : |z j * z i / (4 * t ^ 2) - if j = i then 1 / (2 * t) else 0| ≤
      ‖z‖ ^ 2 / (4 * t ^ 2) + 1 / (2 * t) := by
    have h1 : |z j * z i / (4 * t ^ 2)| ≤ ‖z‖ ^ 2 / (4 * t ^ 2) := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 4 * t ^ 2)]
      have hj : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
      have hi : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
      exact div_le_div_of_nonneg_right (by nlinarith [abs_nonneg (z j), abs_nonneg (z i)])
        (by positivity)
    have h2 : |if j = i then 1 / (2 * t) else (0 : ℝ)| ≤ 1 / (2 * t) := by
      split_ifs
      · rw [abs_of_pos (by positivity)]
      · rw [abs_zero]; positivity
    calc |z j * z i / (4 * t ^ 2) - if j = i then 1 / (2 * t) else 0|
        ≤ |z j * z i / (4 * t ^ 2)| + |if j = i then 1 / (2 * t) else 0| := abs_sub _ _
      _ ≤ _ := add_le_add h1 h2
  have hb3 := tail_term_le n 3 hR ht htR hxy (p := -2) (by norm_num)
  have hb1 := tail_term_le n 1 hR ht htR hxy (p := -1) (by norm_num)
  have hrew : (‖z‖ ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) * heatKernel n t z * ‖z‖ =
      (1 / 4 : ℝ) * (‖z‖ ^ 3 * t ^ (-2 : ℝ) * heatKernel n t z) +
      (1 / 2 : ℝ) * (‖z‖ ^ 1 * t ^ (-1 : ℝ) * heatKernel n t z) := by
    rw [← show (t ^ 2)⁻¹ = t ^ (-2 : ℝ) by rw [rpow_neg_nat ht 2]; norm_num,
      Real.rpow_neg_one t]; field_simp [ht.ne']
  have hk_nn : 0 ≤ heatKernel n t z * ‖z‖ :=
    mul_nonneg (heatKernel_nonneg ht z) (norm_nonneg z)
  calc |z j * z i / (4 * t ^ 2) - if j = i then 1 / (2 * t) else 0| * heatKernel n t z * ‖z‖
      ≤ (‖z‖ ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) * heatKernel n t z * ‖z‖ := by nlinarith
    _ = _ := hrew
    _ ≤ (1 / 4 : ℝ) * ((tailMonoConst n 3 / R ^ (n + 1)) *
          Real.exp (-(1 / (72 * R ^ 2)) * ‖z‖ ^ 2)) +
        (1 / 2 : ℝ) * ((tailMonoConst n 1 / R ^ (n + 1)) *
          Real.exp (-(1 / (72 * R ^ 2)) * ‖z‖ ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hb3 (by positivity))
          (mul_le_mul_of_nonneg_left hb1 (by positivity))
    _ = _ := by ring

private lemma abs_two_tau_heatConvDxt_tailLip_le {n : ℕ} {R L τ : ℝ} (hR : 0 < R)
    (hL : 0 ≤ L) (hτ : 0 < τ) (hτR : τ ≤ 3 * R) {A : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ x y, |A x - A y| ≤ L * ‖x - y‖) (i : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 2 * R) :
    |2 * τ * heatConvDxt n (tailLip R A) i x (τ ^ 2)| ≤
      (4 / 3 : ℝ) * ((1 / 4 : ℝ) * tailMonoConst n 4 +
        (((n : ℝ) + 2) / 2) * tailMonoConst n 2) * (√(72 * Real.pi)) ^ n * L / R := by
  set t : ℝ := τ ^ 2
  have ht : 0 < t := by positivity
  have htR : t ≤ 9 * R ^ 2 := by dsimp only [t]; nlinarith
  have hmul : 2 * τ * heatConvDxt n (tailLip R A) i x t =
      ∫ y, (2 * τ * heatKernelDxt n i t (x - y)) * tailLip R A y := by
    rw [heatConvDxt_def, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
  rw [hmul]
  refine tail_integral_bound (K := fun z ↦ 2 * τ * heatKernelDxt n i t z)
    (M := (1 / 4 : ℝ) * tailMonoConst n 4 +
    (((n : ℝ) + 2) / 2) * tailMonoConst n 2) hR hL (by
    have h1 := tailMonoConst_nonneg n 4; have h2 := tailMonoConst_nonneg n 2; positivity)
    hA hx fun y hxy ↦ ?_
  set z := x - y
  rw [heatKernelDxt_def, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hτ,
    abs_of_pos (heatKernel_pos ht z)]
  have hpoly : |z i / (2 * t ^ 2) + -(z i) / (2 * t) *
      (‖z‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t))| ≤
      ‖z‖ ^ 3 / (8 * t ^ 3) + ((n : ℝ) + 2) * ‖z‖ / (4 * t ^ 2) := by
    have hzi : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
    have hrew : z i / (2 * t ^ 2) + -(z i) / (2 * t) *
        (‖z‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t)) =
        -(z i * ‖z‖ ^ 2) / (8 * t ^ 3) + ((n : ℝ) + 2) * z i / (4 * t ^ 2) := by
      field_simp [ht.ne']; ring
    rw [hrew]
    calc |-(z i * ‖z‖ ^ 2) / (8 * t ^ 3) + ((n : ℝ) + 2) * z i / (4 * t ^ 2)|
        ≤ |-(z i * ‖z‖ ^ 2) / (8 * t ^ 3)| + |((n : ℝ) + 2) * z i / (4 * t ^ 2)| :=
          abs_add_le _ _
      _ = |z i| * ‖z‖ ^ 2 / (8 * t ^ 3) + ((n : ℝ) + 2) * |z i| / (4 * t ^ 2) := by
          rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖z‖),
            abs_of_pos (by positivity : 0 < 8 * t ^ 3), abs_div, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2),
            abs_of_pos (by positivity : 0 < 4 * t ^ 2)]
      _ ≤ ‖z‖ ^ 3 / (8 * t ^ 3) + ((n : ℝ) + 2) * ‖z‖ / (4 * t ^ 2) := by
          have h1 : |z i| * ‖z‖ ^ 2 ≤ ‖z‖ ^ 3 := by
            have := mul_le_mul_of_nonneg_right hzi (sq_nonneg ‖z‖)
            linarith [pow_succ' ‖z‖ 2]
          have h2 : ((n : ℝ) + 2) * |z i| ≤ ((n : ℝ) + 2) * ‖z‖ :=
            mul_le_mul_of_nonneg_left hzi (by positivity)
          exact add_le_add (div_le_div_of_nonneg_right h1 (by positivity))
            (div_le_div_of_nonneg_right h2 (by positivity))
  have hb4 := tail_term_le n 4 hR ht htR hxy (p := -((5 : ℝ) / 2)) (by norm_num)
  have hb2 := tail_term_le n 2 hR ht htR hxy (p := -((3 : ℝ) / 2)) (by norm_num)
  have hτ_rpow : τ = t ^ ((1 : ℝ) / 2) := by
    dsimp only [t]; rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hτ.le]
  have hp5 : τ / t ^ 3 = t ^ (-((5 : ℝ) / 2)) := by
    rw [div_eq_mul_inv, hτ_rpow,
      show (t ^ 3)⁻¹ = t ^ (-3 : ℝ) by rw [rpow_neg_nat ht 3]; norm_num,
      ← Real.rpow_add ht]; congr 1; ring
  have hp3 : τ / t ^ 2 = t ^ (-((3 : ℝ) / 2)) := by
    rw [div_eq_mul_inv, hτ_rpow,
      show (t ^ 2)⁻¹ = t ^ (-2 : ℝ) by rw [rpow_neg_nat ht 2]; norm_num,
      ← Real.rpow_add ht]; congr 1; ring
  have hrew : 2 * τ * ((‖z‖ ^ 3 / (8 * t ^ 3) + ((n : ℝ) + 2) * ‖z‖ / (4 * t ^ 2)) *
        heatKernel n t z) * ‖z‖ =
      (1 / 4 : ℝ) * (‖z‖ ^ 4 * t ^ (-((5 : ℝ) / 2)) * heatKernel n t z) +
      (((n : ℝ) + 2) / 2) * (‖z‖ ^ 2 * t ^ (-((3 : ℝ) / 2)) * heatKernel n t z) := by
    rw [← hp5, ← hp3]; field_simp [ht.ne']; ring
  have hk_nn : 0 ≤ 2 * τ * heatKernel n t z * ‖z‖ := by
    have hk := heatKernel_nonneg ht z; positivity
  calc 2 * τ * (|z i / (2 * t ^ 2) + -(z i) / (2 * t) *
          (‖z‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t))| * heatKernel n t z) * ‖z‖
      ≤ 2 * τ * ((‖z‖ ^ 3 / (8 * t ^ 3) + ((n : ℝ) + 2) * ‖z‖ / (4 * t ^ 2)) *
          heatKernel n t z) * ‖z‖ := by nlinarith
    _ = _ := hrew
    _ ≤ (1 / 4 : ℝ) * ((tailMonoConst n 4 / R ^ (n + 1)) *
          Real.exp (-(1 / (72 * R ^ 2)) * ‖z‖ ^ 2)) +
        (((n : ℝ) + 2) / 2) * ((tailMonoConst n 2 / R ^ (n + 1)) *
          Real.exp (-(1 / (72 * R ^ 2)) * ‖z‖ ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hb4 (by positivity))
          (mul_le_mul_of_nonneg_left hb2 (by positivity))
    _ = _ := by ring

private lemma abs_heatConvDt_tailLip_le {n : ℕ} {R L τ : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (hτ : 0 < τ) (hτR : τ ≤ 3 * R) {A : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ x y, |A x - A y| ≤ L * ‖x - y‖)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 2 * R) :
    |heatConvDt n (tailLip R A) x (τ ^ 2)| ≤
      (4 / 3 : ℝ) * ((1 / 4 : ℝ) * tailMonoConst n 3 + ((n : ℝ) / 2) * tailMonoConst n 1) *
        (√(72 * Real.pi)) ^ n * L / R := by
  set t : ℝ := τ ^ 2
  have ht : 0 < t := by positivity
  have htR : t ≤ 9 * R ^ 2 := by dsimp only [t]; nlinarith
  rw [heatConvDt_def]
  refine tail_integral_bound (M := (1 / 4 : ℝ) * tailMonoConst n 3 +
    ((n : ℝ) / 2) * tailMonoConst n 1) hR hL (by
    have h1 := tailMonoConst_nonneg n 3; have h2 := tailMonoConst_nonneg n 1; positivity)
    hA hx fun y hxy ↦ ?_
  set z := x - y
  rw [heatKernelDt_def, abs_mul, abs_of_pos (heatKernel_pos ht z)]
  have hpoly : |‖z‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t)| ≤
      ‖z‖ ^ 2 / (4 * t ^ 2) + (n : ℝ) / (2 * t) := by
    calc |‖z‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t)|
        ≤ |‖z‖ ^ 2 / (4 * t ^ 2)| + |(n : ℝ) / (2 * t)| := abs_sub _ _
      _ = ‖z‖ ^ 2 / (4 * t ^ 2) + (n : ℝ) / (2 * t) := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hb3 := tail_term_le n 3 hR ht htR hxy (p := -2) (by norm_num)
  have hb1 := tail_term_le n 1 hR ht htR hxy (p := -1) (by norm_num)
  have hrew : (‖z‖ ^ 2 / (4 * t ^ 2) + (n : ℝ) / (2 * t)) * heatKernel n t z * ‖z‖ =
      (1 / 4 : ℝ) * (‖z‖ ^ 3 * t ^ (-2 : ℝ) * heatKernel n t z) +
      ((n : ℝ) / 2) * (‖z‖ ^ 1 * t ^ (-1 : ℝ) * heatKernel n t z) := by
    rw [← show (t ^ 2)⁻¹ = t ^ (-2 : ℝ) by rw [rpow_neg_nat ht 2]; norm_num,
      Real.rpow_neg_one t]; field_simp [ht.ne']
  have hk_nn : 0 ≤ heatKernel n t z * ‖z‖ :=
    mul_nonneg (heatKernel_nonneg ht z) (norm_nonneg z)
  calc |‖z‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t)| * heatKernel n t z * ‖z‖
      ≤ (‖z‖ ^ 2 / (4 * t ^ 2) + (n : ℝ) / (2 * t)) * heatKernel n t z * ‖z‖ := by
        nlinarith
    _ = _ := hrew
    _ ≤ (1 / 4 : ℝ) * ((tailMonoConst n 3 / R ^ (n + 1)) *
          Real.exp (-(1 / (72 * R ^ 2)) * ‖z‖ ^ 2)) +
        ((n : ℝ) / 2) * ((tailMonoConst n 1 / R ^ (n + 1)) *
          Real.exp (-(1 / (72 * R ^ 2)) * ‖z‖ ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hb3 (by positivity))
          (mul_le_mul_of_nonneg_left hb1 (by positivity))
    _ = _ := by ring

private lemma abs_four_t_heatConvDtt_tailLip_le {n : ℕ} {R L τ : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (hτ : 0 < τ) (hτR : τ ≤ 3 * R) {A : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ x y, |A x - A y| ≤ L * ‖x - y‖)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 2 * R) :
    |4 * τ ^ 2 * heatConvDtt n (tailLip R A) x (τ ^ 2)| ≤
      (4 / 3 : ℝ) * ((1 / 4 : ℝ) * tailMonoConst n 5 +
        ((n : ℝ) + 2) * tailMonoConst n 3 +
        (n : ℝ) * ((n : ℝ) + 2) * tailMonoConst n 1) * (√(72 * Real.pi)) ^ n * L / R := by
  set t : ℝ := τ ^ 2
  have ht : 0 < t := by positivity
  have htR : t ≤ 9 * R ^ 2 := by dsimp only [t]; nlinarith
  have hmul : 4 * t * heatConvDtt n (tailLip R A) x t =
      ∫ y, (4 * t * heatKernelDtt n t (x - y)) * tailLip R A y := by
    rw [heatConvDtt_def, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
  rw [hmul]
  refine tail_integral_bound (K := fun z ↦ 4 * t * heatKernelDtt n t z)
    (M := (1 / 4 : ℝ) * tailMonoConst n 5 +
    ((n : ℝ) + 2) * tailMonoConst n 3 +
    (n : ℝ) * ((n : ℝ) + 2) * tailMonoConst n 1) hR hL (by
    have h1 := tailMonoConst_nonneg n 5; have h2 := tailMonoConst_nonneg n 3
    have h3 := tailMonoConst_nonneg n 1; positivity)
    hA hx fun y hxy ↦ ?_
  set z := x - y
  rw [heatKernelDtt_def, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos ht, abs_of_pos (heatKernel_pos ht z)]
  have hpoly : |-(‖z‖ ^ 2) / (2 * t ^ 3) + (n : ℝ) / (2 * t ^ 2) +
      (‖z‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t)) ^ 2| ≤
      ‖z‖ ^ 4 / (16 * t ^ 4) + ((n : ℝ) + 2) * ‖z‖ ^ 2 / (4 * t ^ 3) +
        (n : ℝ) * ((n : ℝ) + 2) / (4 * t ^ 2) := by
    have hrew : -(‖z‖ ^ 2) / (2 * t ^ 3) + (n : ℝ) / (2 * t ^ 2) +
        (‖z‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t)) ^ 2 =
        ‖z‖ ^ 4 / (16 * t ^ 4) - ((n : ℝ) + 2) * ‖z‖ ^ 2 / (4 * t ^ 3) +
          (n : ℝ) * ((n : ℝ) + 2) / (4 * t ^ 2) := by
      field_simp [ht.ne']; ring
    rw [hrew]
    calc |‖z‖ ^ 4 / (16 * t ^ 4) - ((n : ℝ) + 2) * ‖z‖ ^ 2 / (4 * t ^ 3) +
            (n : ℝ) * ((n : ℝ) + 2) / (4 * t ^ 2)|
        ≤ |‖z‖ ^ 4 / (16 * t ^ 4) - ((n : ℝ) + 2) * ‖z‖ ^ 2 / (4 * t ^ 3)| +
            |(n : ℝ) * ((n : ℝ) + 2) / (4 * t ^ 2)| := abs_add_le _ _
      _ ≤ (|‖z‖ ^ 4 / (16 * t ^ 4)| + |((n : ℝ) + 2) * ‖z‖ ^ 2 / (4 * t ^ 3)|) +
            |(n : ℝ) * ((n : ℝ) + 2) / (4 * t ^ 2)| := add_le_add (abs_sub _ _) le_rfl
      _ = _ := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
            abs_of_nonneg (by positivity)]
  have hb5 := tail_term_le n 5 hR ht htR hxy (p := -3) (by norm_num)
  have hb3 := tail_term_le n 3 hR ht htR hxy (p := -2) (by norm_num)
  have hb1 := tail_term_le n 1 hR ht htR hxy (p := -1) (by norm_num)
  have hrew : 4 * t * ((‖z‖ ^ 4 / (16 * t ^ 4) + ((n : ℝ) + 2) * ‖z‖ ^ 2 / (4 * t ^ 3) +
        (n : ℝ) * ((n : ℝ) + 2) / (4 * t ^ 2)) * heatKernel n t z) * ‖z‖ =
      (1 / 4 : ℝ) * (‖z‖ ^ 5 * t ^ (-3 : ℝ) * heatKernel n t z) +
      ((n : ℝ) + 2) * (‖z‖ ^ 3 * t ^ (-2 : ℝ) * heatKernel n t z) +
      (n : ℝ) * ((n : ℝ) + 2) * (‖z‖ ^ 1 * t ^ (-1 : ℝ) * heatKernel n t z) := by
    rw [← show (t ^ 3)⁻¹ = t ^ (-3 : ℝ) by rw [rpow_neg_nat ht 3]; norm_num,
      ← show (t ^ 2)⁻¹ = t ^ (-2 : ℝ) by rw [rpow_neg_nat ht 2]; norm_num,
      Real.rpow_neg_one t]; field_simp [ht.ne']; ring
  have hk_nn : 0 ≤ 4 * t * heatKernel n t z * ‖z‖ := by
    have hk := heatKernel_nonneg ht z; positivity
  calc 4 * t * (|-(‖z‖ ^ 2) / (2 * t ^ 3) + (n : ℝ) / (2 * t ^ 2) +
          (‖z‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t)) ^ 2| * heatKernel n t z) * ‖z‖
      ≤ 4 * t * ((‖z‖ ^ 4 / (16 * t ^ 4) + ((n : ℝ) + 2) * ‖z‖ ^ 2 / (4 * t ^ 3) +
          (n : ℝ) * ((n : ℝ) + 2) / (4 * t ^ 2)) * heatKernel n t z) * ‖z‖ := by nlinarith
    _ = _ := hrew
    _ ≤ (1 / 4 : ℝ) * ((tailMonoConst n 5 / R ^ (n + 1)) *
          Real.exp (-(1 / (72 * R ^ 2)) * ‖z‖ ^ 2)) +
        ((n : ℝ) + 2) * ((tailMonoConst n 3 / R ^ (n + 1)) *
          Real.exp (-(1 / (72 * R ^ 2)) * ‖z‖ ^ 2)) +
        (n : ℝ) * ((n : ℝ) + 2) * ((tailMonoConst n 1 / R ^ (n + 1)) *
          Real.exp (-(1 / (72 * R ^ 2)) * ‖z‖ ^ 2)) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb5 (by positivity))
          (mul_le_mul_of_nonneg_left hb3 (by positivity)))
          (mul_le_mul_of_nonneg_left hb1 (by positivity))
    _ = _ := by ring

end TruncationAndTail

/-! ## 4. Main Carleson Hessian Estimate -/

section CarlesonHessian

/-- Dahlberg–Kenig–Stein Carleson Hessian estimate for the heat extension of an `L`-Lipschitz
function on the Carleson box `closedBall 0 (2 * R) × [0, 2 * R]`. -/
theorem heatConv_hessian_carleson (n : ℕ) :
    ∃ C_carl : ℝ, 0 < C_carl ∧
      ∀ {L R ε₀ : ℝ} {A : EuclideanSpace ℝ (Fin n) → ℝ},
        0 ≤ L → 0 < R → 0 < ε₀ → ε₀ ≤ R →
        (∀ x y, |A x - A y| ≤ L * ‖x - y‖) →
        ∫ s in (0 : ℝ)..(2 * R),
          ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R),
            s * heatHessianSq n A ε₀ x s ≤
          C_carl * L ^ 2 * R ^ n := by
  set ω_n : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  set C_E1 : ℝ := (n : ℝ) * (81 * (24 : ℝ) ^ n * ω_n +
    (((√(4 * Real.pi))⁻¹ ^ n * (8 : ℝ) ^ (((n + 2 : ℕ) : ℝ) / 2) *
      (((n + 3).factorial : ℝ) + 1) * ω_n) ^ 2) * (√(Real.pi / (1 / 8))) ^ n)
  set C_xx : ℝ := (4 / 3 : ℝ) * ((1 / 4 : ℝ) * tailMonoConst n 3 +
    (1 / 2 : ℝ) * tailMonoConst n 1) * (√(72 * Real.pi)) ^ n
  set C_xt : ℝ := (4 / 3 : ℝ) * ((1 / 4 : ℝ) * tailMonoConst n 4 +
    (((n : ℝ) + 2) / 2) * tailMonoConst n 2) * (√(72 * Real.pi)) ^ n
  set C_dt : ℝ := (4 / 3 : ℝ) * ((1 / 4 : ℝ) * tailMonoConst n 3 +
    ((n : ℝ) / 2) * tailMonoConst n 1) * (√(72 * Real.pi)) ^ n
  set C_dtt : ℝ := (4 / 3 : ℝ) * ((1 / 4 : ℝ) * tailMonoConst n 5 +
    ((n : ℝ) + 2) * tailMonoConst n 3 +
    (n : ℝ) * ((n : ℝ) + 2) * tailMonoConst n 1) * (√(72 * Real.pi)) ^ n
  set C_tail : ℝ := (n : ℝ) ^ 2 * C_xx ^ 2 + (n : ℝ) * C_xt ^ 2 + (2 * C_dt + C_dtt) ^ 2
  set C_carl : ℝ := 40 * C_E1 + 4 * (2 : ℝ) ^ n * ω_n * C_tail + 1
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hC_E1_nn : 0 ≤ C_E1 := by dsimp only [C_E1]; positivity
  have hC_tail_nn : 0 ≤ C_tail := by dsimp only [C_tail]; positivity
  refine ⟨C_carl, by dsimp only [C_carl]; positivity, ?_⟩
  intro L R ε₀ A hL hR hε₀ hεR hA
  let g := truncLip R A
  let h := tailLip R A
  have hg_dec : HasGaussianDecay g := hasGaussianDecay_truncLip hR hL hA
  have hg_lin : HasLinearGrowth g := hg_dec.hasLinearGrowth
  have hh_lin : HasLinearGrowth h := hasLinearGrowth_tailLip hL hA
  have hc_lin : HasLinearGrowth (fun _ : EuclideanSpace ℝ (Fin n) ↦ A 0) :=
    hasLinearGrowth_of_lipschitz le_rfl fun _ _ ↦ by simp
  have hA_lin : HasLinearGrowth A := hasLinearGrowth_of_lipschitz hL hA
  have hA_eq : A = fun y ↦ g y + (h y + A 0) :=
    funext fun y ↦ by dsimp only [g, h]; linarith [truncLip_add_tailLip R A y]
  set B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (2 * R)
  have hvol_B : (volume B).toReal = (2 : ℝ) ^ n * ω_n * R ^ n := by
    dsimp only [B, ω_n]
    rw [Measure.addHaar_closedBall volume _ (by positivity : (0 : ℝ) ≤ 2 * R),
      Measure.addHaar_closedBall volume (0 : EuclideanSpace ℝ (Fin n)) zero_le_one,
      finrank_euclideanSpace_fin, one_pow, ENNReal.ofReal_one, one_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * R) n), mul_pow]
    ring
  have hsq_add : ∀ {a b c : ℝ}, b ^ 2 ≤ c → (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * c :=
    fun {a b c} hb ↦ by nlinarith [sq_nonneg (a - b)]
  have hhess_le : ∀ x ∈ B, ∀ s ∈ Icc (0 : ℝ) (2 * R),
      heatHessianSq n A ε₀ x s ≤
        2 * heatHessianSq n g ε₀ x s + 2 * (C_tail * L ^ 2 / R ^ 2) := fun x hx s hs ↦ by
    have hτ : 0 < s + ε₀ := by linarith [hs.1]
    have hτR : s + ε₀ ≤ 3 * R := by linarith [hs.2]
    have ht : 0 < (s + ε₀) ^ 2 := by positivity
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hdxx : ∀ j i : Fin n,
        heatConvDxx n A j i x ((s + ε₀) ^ 2) =
          heatConvDxx n g j i x ((s + ε₀) ^ 2) + heatConvDxx n h j i x ((s + ε₀) ^ 2) := by
      intro j i
      rw [hA_eq, heatConvDxx_add hg_lin (hh_lin.add hc_lin) j i x ht,
        heatConvDxx_add hh_lin hc_lin j i x ht, heatConvDxx_const (A 0) j i x ht, add_zero]
    have hdxt : ∀ i : Fin n,
        heatConvDxt n A i x ((s + ε₀) ^ 2) =
          heatConvDxt n g i x ((s + ε₀) ^ 2) + heatConvDxt n h i x ((s + ε₀) ^ 2) := by
      intro i
      rw [hA_eq, heatConvDxt_add hg_lin (hh_lin.add hc_lin) i x ht,
        heatConvDxt_add hh_lin hc_lin i x ht, heatConvDxt_const (A 0) i x ht, add_zero]
    have hdt : heatConvDt n A x ((s + ε₀) ^ 2) =
        heatConvDt n g x ((s + ε₀) ^ 2) + heatConvDt n h x ((s + ε₀) ^ 2) := by
      rw [hA_eq, heatConvDt_add hg_lin (hh_lin.add hc_lin) x ht,
        heatConvDt_add hh_lin hc_lin x ht, heatConvDt_const (A 0) x ht, add_zero]
    have hdtt : heatConvDtt n A x ((s + ε₀) ^ 2) =
        heatConvDtt n g x ((s + ε₀) ^ 2) + heatConvDtt n h x ((s + ε₀) ^ 2) := by
      rw [hA_eq, heatConvDtt_add hg_lin (hh_lin.add hc_lin) x ht,
        heatConvDtt_add hh_lin hc_lin x ht, heatConvDtt_const (A 0) x ht, add_zero]
    have hsum1 : ∑ j : Fin n, ∑ i : Fin n, (heatConvDxx n A j i x ((s + ε₀) ^ 2)) ^ 2 ≤
        2 * (∑ j : Fin n, ∑ i : Fin n, (heatConvDxx n g j i x ((s + ε₀) ^ 2)) ^ 2) +
          2 * ((n : ℝ) ^ 2 * C_xx ^ 2 * L ^ 2 / R ^ 2) := by
      have hterm : ∀ j i : Fin n, (heatConvDxx n A j i x ((s + ε₀) ^ 2)) ^ 2 ≤
          2 * (heatConvDxx n g j i x ((s + ε₀) ^ 2)) ^ 2 + 2 * (C_xx * L / R) ^ 2 := by
        intro j i
        rw [hdxx j i]
        have h2 : (heatConvDxx n h j i x ((s + ε₀) ^ 2)) ^ 2 ≤ (C_xx * L / R) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_heatConvDxx_tailLip_le hR hL hτ hτR hA j i hx) 2
        exact hsq_add h2
      calc ∑ j : Fin n, ∑ i : Fin n, (heatConvDxx n A j i x ((s + ε₀) ^ 2)) ^ 2
          ≤ ∑ j : Fin n, ∑ i : Fin n,
              (2 * (heatConvDxx n g j i x ((s + ε₀) ^ 2)) ^ 2 + 2 * (C_xx * L / R) ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hterm j i
        _ = 2 * (∑ j : Fin n, ∑ i : Fin n, (heatConvDxx n g j i x ((s + ε₀) ^ 2)) ^ 2) +
              2 * ((n : ℝ) ^ 2 * C_xx ^ 2 * L ^ 2 / R ^ 2) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_fin, nsmul_eq_mul]; ring
    have hsum2 : ∑ i : Fin n, (2 * (s + ε₀) * heatConvDxt n A i x ((s + ε₀) ^ 2)) ^ 2 ≤
        2 * (∑ i : Fin n, (2 * (s + ε₀) * heatConvDxt n g i x ((s + ε₀) ^ 2)) ^ 2) +
          2 * ((n : ℝ) * C_xt ^ 2 * L ^ 2 / R ^ 2) := by
      have hterm : ∀ i : Fin n, (2 * (s + ε₀) * heatConvDxt n A i x ((s + ε₀) ^ 2)) ^ 2 ≤
          2 * (2 * (s + ε₀) * heatConvDxt n g i x ((s + ε₀) ^ 2)) ^ 2 +
            2 * (C_xt * L / R) ^ 2 := by
        intro i
        rw [hdxt i, mul_add]
        have h2 : (2 * (s + ε₀) * heatConvDxt n h i x ((s + ε₀) ^ 2)) ^ 2 ≤
            (C_xt * L / R) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_two_tau_heatConvDxt_tailLip_le hR hL hτ hτR hA i hx) 2
        exact hsq_add h2
      calc ∑ i : Fin n, (2 * (s + ε₀) * heatConvDxt n A i x ((s + ε₀) ^ 2)) ^ 2
          ≤ ∑ i : Fin n, (2 * (2 * (s + ε₀) * heatConvDxt n g i x ((s + ε₀) ^ 2)) ^ 2 +
              2 * (C_xt * L / R) ^ 2) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = 2 * (∑ i : Fin n, (2 * (s + ε₀) * heatConvDxt n g i x ((s + ε₀) ^ 2)) ^ 2) +
              2 * ((n : ℝ) * C_xt ^ 2 * L ^ 2 / R ^ 2) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_fin, nsmul_eq_mul]; ring
    have hterm3 : (2 * heatConvDt n A x ((s + ε₀) ^ 2) +
            4 * (s + ε₀) ^ 2 * heatConvDtt n A x ((s + ε₀) ^ 2)) ^ 2 ≤
        2 * (2 * heatConvDt n g x ((s + ε₀) ^ 2) +
            4 * (s + ε₀) ^ 2 * heatConvDtt n g x ((s + ε₀) ^ 2)) ^ 2 +
          2 * ((2 * C_dt + C_dtt) ^ 2 * L ^ 2 / R ^ 2) := by
      have hsplit : 2 * heatConvDt n A x ((s + ε₀) ^ 2) +
            4 * (s + ε₀) ^ 2 * heatConvDtt n A x ((s + ε₀) ^ 2) =
          (2 * heatConvDt n g x ((s + ε₀) ^ 2) +
            4 * (s + ε₀) ^ 2 * heatConvDtt n g x ((s + ε₀) ^ 2)) +
          (2 * heatConvDt n h x ((s + ε₀) ^ 2) +
            4 * (s + ε₀) ^ 2 * heatConvDtt n h x ((s + ε₀) ^ 2)) := by
        rw [hdt, hdtt]; ring
      rw [hsplit]
      have hbd_h : |2 * heatConvDt n h x ((s + ε₀) ^ 2) +
            4 * (s + ε₀) ^ 2 * heatConvDtt n h x ((s + ε₀) ^ 2)| ≤
          (2 * C_dt + C_dtt) * L / R := by
        have h1 := abs_heatConvDt_tailLip_le hR hL hτ hτR hA hx
        have h2 := abs_four_t_heatConvDtt_tailLip_le hR hL hτ hτR hA hx
        calc |2 * heatConvDt n h x ((s + ε₀) ^ 2) +
                4 * (s + ε₀) ^ 2 * heatConvDtt n h x ((s + ε₀) ^ 2)|
            ≤ |2 * heatConvDt n h x ((s + ε₀) ^ 2)| +
                |4 * (s + ε₀) ^ 2 * heatConvDtt n h x ((s + ε₀) ^ 2)| := abs_add_le _ _
          _ = 2 * |heatConvDt n h x ((s + ε₀) ^ 2)| +
                |4 * (s + ε₀) ^ 2 * heatConvDtt n h x ((s + ε₀) ^ 2)| := by
              rw [abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * (C_dt * L / R) + C_dtt * L / R :=
              add_le_add (mul_le_mul_of_nonneg_left h1 zero_le_two) h2
          _ = (2 * C_dt + C_dtt) * L / R := by ring
      have hsq_h : (2 * heatConvDt n h x ((s + ε₀) ^ 2) +
            4 * (s + ε₀) ^ 2 * heatConvDtt n h x ((s + ε₀) ^ 2)) ^ 2 ≤
          (2 * C_dt + C_dtt) ^ 2 * L ^ 2 / R ^ 2 := by
        rw [← sq_abs, show (2 * C_dt + C_dtt) ^ 2 * L ^ 2 / R ^ 2 =
          ((2 * C_dt + C_dtt) * L / R) ^ 2 by ring]
        exact pow_le_pow_left₀ (abs_nonneg _) hbd_h 2
      exact hsq_add hsq_h
    simp only [heatHessianSq_def]
    have hsum_all := add_le_add (add_le_add hsum1 hsum2) hterm3
    refine hsum_all.trans_eq ?_
    dsimp only [C_tail]
    ring
  have hcont_ball : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, HasLinearGrowth f →
      ContinuousOn (fun s ↦ ∫ x in B, s * heatHessianSq n f ε₀ x s) (Icc 0 (2 * R)) := by
    intro f hf
    have hcf : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        p.2 * heatHessianSq n f ε₀ p.1 p.2) (B ×ˢ Icc 0 (2 * R)) :=
      continuous_snd.continuousOn.mul ((continuousOn_heatHessianSq hf hε₀).mono
        (Set.prod_mono (subset_univ _) fun _ hs ↦ hs.1))
    obtain ⟨M_f, hMf⟩ :=
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R)).prod
        isCompact_Icc).exists_bound_of_continuousOn hcf
    intro s₀ hs₀
    refine continuousWithinAt_of_dominated
      (bound := fun _ : EuclideanSpace ℝ (Fin n) ↦ M_f) ?_ ?_
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hcf.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨hx, hs⟩).integrableOn_compact (isCompact_closedBall 0 (2 * R))
        |>.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ae_restrict_iff' measurableSet_closedBall).mpr
        (Filter.Eventually.of_forall fun x hx ↦ hMf (x, s) ⟨hx, hs⟩)
    · exact (ae_restrict_iff' measurableSet_closedBall).mpr
        (Filter.Eventually.of_forall fun x hx ↦
          (hcf (x, s₀) ⟨hx, hs₀⟩).comp (f := fun s ↦ (x, s))
            (continuous_const.prodMk continuous_id).continuousWithinAt
            fun s hs ↦ ⟨hx, hs⟩)
  have hslice_int : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, HasLinearGrowth f →
      ∀ s ∈ Icc (0 : ℝ) (2 * R),
        IntegrableOn (fun x ↦ s * heatHessianSq n f ε₀ x s) B := by
    intro f hf s hs
    have hcf : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        p.2 * heatHessianSq n f ε₀ p.1 p.2) (B ×ˢ Icc 0 (2 * R)) :=
      continuous_snd.continuousOn.mul ((continuousOn_heatHessianSq hf hε₀).mono
        (Set.prod_mono (subset_univ _) fun _ hs ↦ hs.1))
    exact (hcf.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, hs⟩).integrableOn_compact (isCompact_closedBall 0 (2 * R))
  have hslice_le : ∀ s ∈ Icc (0 : ℝ) (2 * R),
      ∫ x in B, s * heatHessianSq n A ε₀ x s ≤
        2 * (∫ x in B, s * heatHessianSq n g ε₀ x s) +
          2 * (volume B).toReal * (C_tail * L ^ 2 / R ^ 2) * s := fun s hs ↦ by
    have hdom1 : IntegrableOn (fun x ↦ 2 * (s * heatHessianSq n g ε₀ x s)) B :=
      (hslice_int hg_lin s hs).const_mul 2
    have hdom2 : IntegrableOn
        (fun _ : EuclideanSpace ℝ (Fin n) ↦ 2 * (C_tail * L ^ 2 / R ^ 2) * s) B :=
      integrableOn_const (hs := measure_closedBall_lt_top.ne)
    have hdom : IntegrableOn (fun x ↦ 2 * (s * heatHessianSq n g ε₀ x s) +
        2 * (C_tail * L ^ 2 / R ^ 2) * s) B := hdom1.add hdom2
    calc ∫ x in B, s * heatHessianSq n A ε₀ x s
        ≤ ∫ x in B, (2 * (s * heatHessianSq n g ε₀ x s) +
            2 * (C_tail * L ^ 2 / R ^ 2) * s) :=
          setIntegral_mono_on (hslice_int hA_lin s hs) hdom measurableSet_closedBall fun x hx ↦ by
            have h1 := mul_le_mul_of_nonneg_left (hhess_le x hx s hs) hs.1
            exact h1.trans_eq (by ring)
      _ = 2 * (∫ x in B, s * heatHessianSq n g ε₀ x s) +
            2 * (volume B).toReal * (C_tail * L ^ 2 / R ^ 2) * s := by
          rw [integral_add hdom1 hdom2, integral_const_mul, setIntegral_const, smul_eq_mul,
            Measure.real_def]
          ring
  have hg_global : ∫ s in (0 : ℝ)..(2 * R), ∫ x in B, s * heatHessianSq n g ε₀ x s ≤
      20 * C_E1 * L ^ 2 * R ^ n := by
    have hcar := heatConv_gaussian_carleson_le hg_dec hR hε₀
    have he1 := heatE1_truncLip_le hR hL (a := ε₀ ^ 2 / 2) (by positivity) (by nlinarith) hA
    have hstep : ∫ s in (0 : ℝ)..(2 * R), ∫ x in B, s * heatHessianSq n g ε₀ x s ≤
        ∫ s in (0 : ℝ)..(2 * R), ∫ x : EuclideanSpace ℝ (Fin n),
          s * heatHessianSq n g ε₀ x s :=
      intervalIntegral.integral_mono_on (by positivity)
        ((hcont_ball hg_lin).intervalIntegrable_of_Icc (by positivity))
        ((continuousOn_integral_heatHessianSq_of_gaussian hg_dec hR hε₀).intervalIntegrable_of_Icc
          (by positivity))
        fun s hs ↦ setIntegral_le_integral
          ((integrable_heatHessianSq_of_gaussian hg_dec hε₀ hs.1).const_mul s)
          (Filter.Eventually.of_forall fun x ↦
            mul_nonneg hs.1 (heatHessianSq_nonneg n g ε₀ x s))
    calc ∫ s in (0 : ℝ)..(2 * R), ∫ x in B, s * heatHessianSq n g ε₀ x s
        ≤ 20 * heatE1 n g (ε₀ ^ 2 / 2) := hstep.trans hcar
      _ ≤ 20 * (C_E1 * L ^ 2 * R ^ n) := mul_le_mul_of_nonneg_left he1 (by norm_num)
      _ = 20 * C_E1 * L ^ 2 * R ^ n := by ring
  have htail_int : ∫ s in (0 : ℝ)..(2 * R),
        2 * (volume B).toReal * (C_tail * L ^ 2 / R ^ 2) * s =
      4 * (2 : ℝ) ^ n * ω_n * C_tail * L ^ 2 * R ^ n := by
    rw [intervalIntegral.integral_const_mul, integral_id,
      zero_pow two_ne_zero, sub_zero, hvol_B]
    field_simp [hR.ne']; ring
  have hI_g : IntervalIntegrable
      (fun s : ℝ ↦ 2 * ∫ x in B, s * heatHessianSq n g ε₀ x s) volume 0 (2 * R) :=
    ((hcont_ball hg_lin).const_mul 2).intervalIntegrable_of_Icc (by positivity)
  have hI_t : IntervalIntegrable
      (fun s : ℝ ↦ 2 * (volume B).toReal * (C_tail * L ^ 2 / R ^ 2) * s) volume 0 (2 * R) :=
    (continuous_id.const_mul _).continuousOn.intervalIntegrable_of_Icc (by positivity)
  have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * R)
    ((hcont_ball hA_lin).intervalIntegrable_of_Icc (by positivity)) (hI_g.add hI_t) hslice_le
  rw [intervalIntegral.integral_add hI_g hI_t, intervalIntegral.integral_const_mul,
    htail_int] at hmono
  have hlast : (0 : ℝ) ≤ L ^ 2 * R ^ n := by positivity
  calc ∫ s in (0 : ℝ)..(2 * R), ∫ x in B, s * heatHessianSq n A ε₀ x s
      ≤ 2 * (20 * C_E1 * L ^ 2 * R ^ n) +
          4 * (2 : ℝ) ^ n * ω_n * C_tail * L ^ 2 * R ^ n :=
        hmono.trans (add_le_add (mul_le_mul_of_nonneg_left hg_global zero_le_two) le_rfl)
    _ = (40 * C_E1 + 4 * (2 : ℝ) ^ n * ω_n * C_tail) * (L ^ 2 * R ^ n) := by ring
    _ ≤ (40 * C_E1 + 4 * (2 : ℝ) ^ n * ω_n * C_tail + 1) * (L ^ 2 * R ^ n) :=
        mul_le_mul_of_nonneg_right (by linarith) hlast
    _ = C_carl * L ^ 2 * R ^ n := by dsimp only [C_carl]; ring

/-- Shifted Dahlberg–Kenig–Stein Carleson Hessian estimate on
`closedBall x₀ (2 * R) × [0, 2 * R]`. -/
theorem heatConv_hessian_carleson_ball (n : ℕ) :
    ∃ C_carl : ℝ, 0 < C_carl ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {L R ε₀ : ℝ}
        {A : EuclideanSpace ℝ (Fin n) → ℝ},
        0 ≤ L → 0 < R → 0 < ε₀ → ε₀ ≤ R →
        (∀ x y, |A x - A y| ≤ L * ‖x - y‖) →
        ∫ s in (0 : ℝ)..(2 * R),
          ∫ x in Metric.closedBall x₀ (2 * R),
            s * heatHessianSq n A ε₀ x s ≤
          C_carl * L ^ 2 * R ^ n := by
  obtain ⟨C_carl, hC_pos, hcarl⟩ := heatConv_hessian_carleson n
  refine ⟨C_carl, hC_pos, fun x₀ L R ε₀ A hL hR hε₀ hεR hA ↦ ?_⟩
  let A' : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ A (u + x₀)
  have hA' : ∀ u v, |A' u - A' v| ≤ L * ‖u - v‖ := fun u v ↦ by
    simpa [A', add_sub_add_right_eq_sub] using hA (u + x₀) (v + x₀)
  have hshift : ∀ (u : EuclideanSpace ℝ (Fin n)) (s : ℝ),
      heatHessianSq n A ε₀ (u + x₀) s = heatHessianSq n A' ε₀ u s := fun u s ↦ by
    have hD : ∀ (K : EuclideanSpace ℝ (Fin n) → ℝ),
        ∫ y, K ((u + x₀) - y) * A y = ∫ y, K (u - y) * A' y := fun K ↦ by
      rw [← integral_add_right_eq_self (μ := volume)
        (fun y : EuclideanSpace ℝ (Fin n) ↦ K ((u + x₀) - y) * A y) x₀]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      simp [A', add_sub_add_right_eq_sub]
    simp only [heatHessianSq_def, heatConvDxx_def, heatConvDxt_def, heatConvDt_def,
      heatConvDtt_def, hD]
  have heq : ∀ s : ℝ, ∫ x in Metric.closedBall x₀ (2 * R), s * heatHessianSq n A ε₀ x s =
      ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R),
        s * heatHessianSq n A' ε₀ u s := fun s ↦ by
    have hpre : (fun u : EuclideanSpace ℝ (Fin n) ↦ u + x₀) ⁻¹'
        Metric.closedBall x₀ (2 * R) =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) := by
      ext u; simp [Metric.mem_closedBall, dist_eq_norm]
    have hmp := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) x₀
    rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight x₀), hpre]
    exact setIntegral_congr_fun measurableSet_closedBall fun u _ ↦ by rw [hshift u s]
  calc ∫ s in (0 : ℝ)..(2 * R), ∫ x in Metric.closedBall x₀ (2 * R),
          s * heatHessianSq n A ε₀ x s
      = ∫ s in (0 : ℝ)..(2 * R),
          ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R),
            s * heatHessianSq n A' ε₀ u s :=
        intervalIntegral.integral_congr fun s _ ↦ heq s
    _ ≤ C_carl * L ^ 2 * R ^ n := hcarl hL hR hε₀ hεR hA'

end CarlesonHessian

end MeasureTheory

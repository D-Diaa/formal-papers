module

public import PaperLib.Analysis.QuantitativeRectifiability.CalderonZygmundKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import PaperLib.Analysis.HarmonicAnalysis.CarlesonMeasure
import PaperLib.Analysis.MetricMeasure.AhlforsRegular
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tent Averaging Kernel, Wavelet Bounds, and Carleson Paraproduct Estimate

This module defines the $1$-Lipschitz radial tent kernel $\varphi(z) = \max(0, 2 - \lVert z \rVert)$
and its dyadic rescalings $\varphi_{d,k}$, extracts uniform support, supremum, and Lipschitz bounds
for any smooth compactly supported odd wavelet kernel, and proves the discrete paraproduct $L^2$
bound for Ahlfors–David regular measures via Carleson's $L^2$ embedding
(`MeasureTheory.lintegral_rpow_le_carleson_mul_lintegral_rpow`).

## Main declarations

* `MeasureTheory.tentKernel`, `MeasureTheory.dyadicTentKernel`: tent averaging kernel and its
  dyadic rescalings.
* `MeasureTheory.IsSmoothCompactOddKernel.exists_support_sup_lip_bounds`: uniform support, sup,
  and Lipschitz constants for any `IsSmoothCompactOddKernel`.
* `MeasureTheory.tentMass`, `MeasureTheory.waveletAvg`, `MeasureTheory.tentAvg`: normalized tent
  averaging operators on a measure $\nu$ supported on $\Gamma$.
* `MeasureTheory.tentParaproduct_bound`: Carleson $L^2$ bound for the discrete paraproduct
  $\sum_{k \in \mathbb{Z}} \int (b_k P_k f)^2 \, d\nu$.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section TentKernel

/-- Compactly supported $1$-Lipschitz radial tent kernel $\varphi(z) = \max(0, 2 - \lVert z \rVert)$
on $\mathbb{R}^N$. -/
noncomputable def tentKernel {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  max 0 (2 - ‖z‖)

/-- Evaluation of `MeasureTheory.tentKernel` at the origin. -/
@[simp] theorem tentKernel_zero (N : ℕ) :
    tentKernel (0 : EuclideanSpace ℝ (Fin N)) = 2 := by
  simp [tentKernel]

/-- Nonnegativity of `MeasureTheory.tentKernel`. -/
theorem tentKernel_nonneg {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) :
    0 ≤ tentKernel z := le_max_left _ _

/-- Upper bound `tentKernel z ≤ 2`. -/
theorem tentKernel_le_two {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) :
    tentKernel z ≤ 2 := max_le (by norm_num) (by linarith [norm_nonneg z])

/-- Lower bound `1 ≤ tentKernel z` for `‖z‖ ≤ 1`. -/
theorem one_le_tentKernel_of_norm_le_one {N : ℕ}
    {z : EuclideanSpace ℝ (Fin N)} (hz : ‖z‖ ≤ 1) :
    1 ≤ tentKernel z := le_max_of_le_right (by linarith)

/-- Vanishing of `MeasureTheory.tentKernel` outside the open ball of radius $2$. -/
theorem tentKernel_eq_zero_of_two_le_norm {N : ℕ}
    {z : EuclideanSpace ℝ (Fin N)} (hz : 2 ≤ ‖z‖) :
    tentKernel z = 0 := max_eq_left (by linarith)

/-- Global $1$-Lipschitz property of `MeasureTheory.tentKernel`. -/
theorem abs_tentKernel_sub_le {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) :
    |tentKernel u - tentKernel v| ≤ ‖u - v‖ := by
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]
    have h1 := le_abs_self (a - b)
    have h2 := neg_le_abs (a - b)
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      simp only [max_eq_right, max_eq_left, ha, hb] <;> constructor <;> linarith
  calc |tentKernel u - tentKernel v|
      ≤ |(2 - ‖u‖) - (2 - ‖v‖)| := hmax _ _
    _ = |‖v‖ - ‖u‖| := by congr 1; ring
    _ ≤ ‖v - u‖ := abs_norm_sub_norm_le v u
    _ = ‖u - v‖ := norm_sub_rev v u

/-- Continuity of `MeasureTheory.tentKernel`. -/
theorem continuous_tentKernel (N : ℕ) :
    Continuous (tentKernel (N := N)) :=
  continuous_const.max (continuous_const.sub continuous_norm)

/-- Dyadically rescaled $d$-dimensional tent kernel
$\varphi_{d,k}(z) = (2^{-k})^d \varphi(2^{-k} z)$. -/
noncomputable def dyadicTentKernel {N : ℕ} (d : ℕ) (k : ℤ)
    (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ((2 : ℝ) ^ (-k)) ^ d * tentKernel ((2 : ℝ) ^ (-k) • z)

/-- Definitional evaluation of `MeasureTheory.dyadicTentKernel`. -/
@[simp] theorem dyadicTentKernel_apply {N : ℕ} (d : ℕ) (k : ℤ)
    (z : EuclideanSpace ℝ (Fin N)) :
    dyadicTentKernel d k z = ((2 : ℝ) ^ (-k)) ^ d * tentKernel ((2 : ℝ) ^ (-k) • z) := rfl

/-- Nonnegativity of `MeasureTheory.dyadicTentKernel`. -/
theorem dyadicTentKernel_nonneg {N : ℕ} (d : ℕ) (k : ℤ) (z : EuclideanSpace ℝ (Fin N)) :
    0 ≤ dyadicTentKernel d k z :=
  mul_nonneg (by positivity) (tentKernel_nonneg _)

/-- Continuity of `MeasureTheory.dyadicTentKernel`. -/
theorem continuous_dyadicTentKernel {N : ℕ} (d : ℕ) (k : ℤ) :
    Continuous (dyadicTentKernel (N := N) d k) :=
  continuous_const.mul ((continuous_tentKernel N).comp (continuous_const_smul ((2 : ℝ) ^ (-k))))

/-- Upper bound for `MeasureTheory.dyadicTentKernel`. -/
theorem dyadicTentKernel_le {N : ℕ} (d : ℕ) (k : ℤ) (z : EuclideanSpace ℝ (Fin N)) :
    dyadicTentKernel d k z ≤ 2 * ((2 : ℝ) ^ (-k)) ^ d := by
  rw [dyadicTentKernel_apply, mul_comm]
  exact mul_le_mul_of_nonneg_right (tentKernel_le_two _) (by positivity)

/-- Lower bound for `MeasureTheory.dyadicTentKernel` inside `‖z‖ ≤ 2 ^ k`. -/
theorem zpow_le_dyadicTentKernel {N : ℕ} (d : ℕ) (k : ℤ) {z : EuclideanSpace ℝ (Fin N)}
    (hz : ‖z‖ ≤ (2 : ℝ) ^ k) :
    ((2 : ℝ) ^ (-k)) ^ d ≤ dyadicTentKernel d k z := by
  rw [dyadicTentKernel_apply]
  have hnorm : ‖(2 : ℝ) ^ (-k) • z‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (2 : ℝ) ^ (-k) * ‖z‖
        ≤ (2 : ℝ) ^ (-k) * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = 1 := by rw [zpow_neg, inv_mul_cancel₀ (by positivity)]
  calc ((2 : ℝ) ^ (-k)) ^ d = ((2 : ℝ) ^ (-k)) ^ d * 1 := (mul_one _).symm
    _ ≤ ((2 : ℝ) ^ (-k)) ^ d * tentKernel ((2 : ℝ) ^ (-k) • z) :=
      mul_le_mul_of_nonneg_left (one_le_tentKernel_of_norm_le_one hnorm) (by positivity)

/-- Vanishing of `MeasureTheory.dyadicTentKernel` for `2 * 2 ^ k ≤ ‖z‖`. -/
theorem dyadicTentKernel_eq_zero_of_le_norm {N : ℕ} (d : ℕ) (k : ℤ)
    {z : EuclideanSpace ℝ (Fin N)} (hz : 2 * (2 : ℝ) ^ k ≤ ‖z‖) :
    dyadicTentKernel d k z = 0 := by
  rw [dyadicTentKernel_apply]
  have hnorm : 2 ≤ ‖(2 : ℝ) ^ (-k) • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (2 : ℝ) = (2 : ℝ) ^ (-k) * (2 * (2 : ℝ) ^ k) := by
          rw [zpow_neg]; field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
      _ ≤ (2 : ℝ) ^ (-k) * ‖z‖ := mul_le_mul_of_nonneg_left hz (by positivity)
  rw [tentKernel_eq_zero_of_two_le_norm hnorm, mul_zero]

/-- Lipschitz bound for `MeasureTheory.dyadicTentKernel`. -/
theorem abs_dyadicTentKernel_sub_le {N : ℕ} (d : ℕ) (k : ℤ)
    (u v : EuclideanSpace ℝ (Fin N)) :
    |dyadicTentKernel d k u - dyadicTentKernel d k v| ≤
      ((2 : ℝ) ^ (-k)) ^ (d + 1) * ‖u - v‖ := by
  rw [dyadicTentKernel_apply, dyadicTentKernel_apply, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity)]
  calc ((2 : ℝ) ^ (-k)) ^ d *
        |tentKernel ((2 : ℝ) ^ (-k) • u) - tentKernel ((2 : ℝ) ^ (-k) • v)|
      ≤ ((2 : ℝ) ^ (-k)) ^ d * ‖(2 : ℝ) ^ (-k) • u - (2 : ℝ) ^ (-k) • v‖ :=
        mul_le_mul_of_nonneg_left (abs_tentKernel_sub_le _ _) (by positivity)
    _ = ((2 : ℝ) ^ (-k)) ^ (d + 1) * ‖u - v‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), pow_succ, mul_assoc]

end TentKernel

section WaveletAndL2Helpers

/-- Every smooth compactly supported odd wavelet kernel admits positive uniform support radius,
supremum bound, and global Lipschitz constant. -/
theorem IsSmoothCompactOddKernel.exists_support_sup_lip_bounds {N : ℕ}
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : IsSmoothCompactOddKernel ψ) :
    ∃ (R_ψ M_ψ L_ψ : ℝ), 1 ≤ R_ψ ∧ 1 ≤ M_ψ ∧ 1 ≤ L_ψ ∧
      (∀ z, R_ψ ≤ ‖z‖ → ψ z = 0) ∧
      (∀ z, |ψ z| ≤ M_ψ) ∧
      (∀ u v, |ψ u - ψ v| ≤ L_ψ * ‖u - v‖) := by
  obtain ⟨R₀, hR₀⟩ :=
    hψ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin N))
  let R_ψ : ℝ := max R₀ 1
  have hR_ge : 1 ≤ R_ψ := le_max_right _ _
  have hsupp : ∀ z, R_ψ ≤ ‖z‖ → ψ z = 0 := fun z hz ↦ by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hlt : ‖z‖ < R₀ := by simpa [dist_zero_right] using Metric.mem_ball.mp (hR₀ hmem)
    linarith [le_max_left R₀ 1]
  have hcont : Continuous ψ := hψ.contDiff.continuous
  have hK_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R_ψ).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨z₀, _, hz₀_max⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R_ψ).exists_isMaxOn
      hK_ne (continuous_abs.comp hcont).continuousOn
  let M_ψ : ℝ := max |ψ z₀| 1
  have hsup : ∀ z, |ψ z| ≤ M_ψ := fun z ↦ by
    by_cases hz : ‖z‖ ≤ R_ψ
    · exact (isMaxOn_iff.mp hz₀_max z (by simpa [dist_zero_right] using hz)).trans
        (le_max_left _ _)
    · rw [hsupp z (le_of_not_ge hz), abs_zero]; exact zero_le_one.trans (le_max_right _ _)
  have hc1 : ContDiff ℝ 1 ψ := hψ.contDiff.of_le (by simp)
  have hcont_fd : Continuous fun w ↦ ‖fderiv ℝ ψ w‖ :=
    continuous_norm.comp (hc1.continuous_fderiv one_ne_zero)
  have hK2_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (R_ψ + 1)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨w₀, _, hw₀_max⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (R_ψ + 1)).exists_isMaxOn
      hK2_ne hcont_fd.continuousOn
  let L_ψ : ℝ := max ‖fderiv ℝ ψ w₀‖ 1
  have hfd_le : ∀ w, ‖fderiv ℝ ψ w‖ ≤ L_ψ := fun w ↦ by
    by_cases hw : ‖w‖ ≤ R_ψ + 1
    · exact (isMaxOn_iff.mp hw₀_max w (by simpa [dist_zero_right] using hw)).trans
        (le_max_left _ _)
    · push Not at hw
      have hloc : ψ =ᶠ[𝓝 w] (0 : EuclideanSpace ℝ (Fin N) → ℝ) := by
        filter_upwards [Metric.ball_mem_nhds w (show (0 : ℝ) < 1 by norm_num)] with y hy
        have hy_norm : R_ψ ≤ ‖y‖ := by
          have h1 : ‖y - w‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy
          have h2 : ‖w‖ - ‖y‖ ≤ ‖y - w‖ := by
            simpa [norm_sub_rev] using norm_sub_norm_le w y
          linarith
        exact hsupp y hy_norm
      have hfd0 : fderiv ℝ ψ w = 0 := by
        rw [hloc.fderiv_eq]
        exact fderiv_const_apply (0 : ℝ)
      rw [hfd0, norm_zero]
      exact zero_le_one.trans (le_max_right _ _)
  have hlip : ∀ u v, |ψ u - ψ v| ≤ L_ψ * ‖u - v‖ := fun u v ↦ by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun w _ ↦ hc1.differentiable one_ne_zero w)
      (fun w _ ↦ hfd_le w) convex_univ (Set.mem_univ v) (Set.mem_univ u)
    simpa [Real.norm_eq_abs] using h
  exact ⟨R_ψ, M_ψ, L_ψ, hR_ge, le_max_right _ _, le_max_right _ _, hsupp, hsup, hlip⟩

/-- Real Cauchy–Schwarz inequality for `MemLp · 2 μ` functions. -/
theorem abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hf_sq : Integrable (fun x ↦ f x ^ 2) μ := hf.integrable_sq
  have hg_sq : Integrable (fun x ↦ g x ^ 2) μ := hg.integrable_sq
  set A : ℝ := Real.sqrt (∫ x, f x ^ 2 ∂μ)
  set B : ℝ := Real.sqrt (∫ x, g x ^ 2 ∂μ)
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hA_sq : A ^ 2 = ∫ x, f x ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB_sq : B ^ 2 = ∫ x, g x ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  by_cases hA0 : A = 0
  · have hf0 : ∫ x, f x ^ 2 ∂μ = 0 := by rw [← hA_sq, hA0, zero_pow two_ne_zero]
    have hae : (fun x ↦ f x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (f x)) hf_sq).mp hf0
    have hmul0 : (fun x ↦ f x * g x) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae] with x hx
      have hfx : f x = 0 := sq_eq_zero_iff.mp hx
      simp [hfx]
    rw [integral_congr_ae hmul0, integral_zero, abs_zero, hA0, zero_mul]
  · by_cases hB0 : B = 0
    · have hg0 : ∫ x, g x ^ 2 ∂μ = 0 := by rw [← hB_sq, hB0, zero_pow two_ne_zero]
      have hae : (fun x ↦ g x ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (g x)) hg_sq).mp hg0
      have hmul0 : (fun x ↦ f x * g x) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae] with x hx
        have hgx : g x = 0 := sq_eq_zero_iff.mp hx
        simp [hgx]
      rw [integral_congr_ae hmul0, integral_zero, abs_zero, hB0, mul_zero]
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have hbound : ∀ x, |f x * g x| ≤ (B / (2 * A)) * f x ^ 2 + (A / (2 * B)) * g x ^ 2 := by
        intro x
        have hsq : 0 ≤ (B * |f x| - A * |g x|) ^ 2 := sq_nonneg _
        have h1 : 2 * (A * B) * (|f x| * |g x|) ≤ B ^ 2 * f x ^ 2 + A ^ 2 * g x ^ 2 := by
          nlinarith [sq_abs (f x), sq_abs (g x)]
        have hdiv : 0 < 2 * (A * B) := by positivity
        rw [abs_mul]
        calc |f x| * |g x|
            ≤ (B ^ 2 * f x ^ 2 + A ^ 2 * g x ^ 2) / (2 * (A * B)) :=
              (le_div_iff₀ hdiv).mpr (by linarith)
          _ = (B / (2 * A)) * f x ^ 2 + (A / (2 * B)) * g x ^ 2 := by
              field_simp [hA_pos.ne', hB_pos.ne']
      calc |∫ x, f x * g x ∂μ|
          ≤ ∫ x, |f x * g x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ x, ((B / (2 * A)) * f x ^ 2 + (A / (2 * B)) * g x ^ 2) ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              ((hf_sq.const_mul _).add (hg_sq.const_mul _)) (ae_of_all _ hbound)
        _ = (B / (2 * A)) * (∫ x, f x ^ 2 ∂μ) + (A / (2 * B)) * (∫ x, g x ^ 2 ∂μ) := by
            rw [integral_add (hf_sq.const_mul _) (hg_sq.const_mul _),
              integral_const_mul, integral_const_mul]
        _ = A * B := by
            rw [← hA_sq, ← hB_sq]; field_simp [hA_pos.ne', hB_pos.ne']; ring

/-- Conversion between lower Lebesgue and Bochner integrals of `f ^ 2` for `f ∈ L^2(μ)`. -/
theorem lintegral_ofReal_sq_eq_ofReal_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)).symm

/-- `MemLp` with exponent $2$ from `AEStronglyMeasurable` and a finite `lintegral` of the square. -/
theorem memLp_two_of_lintegral_ofReal_sq_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hfm : AEStronglyMeasurable f μ)
    (hfin : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ < ⊤) :
    MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hfm]
  refine ⟨hfm.pow 2, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun x ↦ ‖f x ^ 2‖ₑ) = fun x ↦ ENNReal.ofReal (f x ^ 2) := by
    ext x; exact Real.eNorm_eq_ofReal (sq_nonneg _)
  rwa [heq]

/-- From a uniform all-radius upper bound on $\Gamma$ and $\nu(\Gamma^c) = 0$, the upper bound
holds around every center $x \in \mathbb{R}^N$ with factor $2^d c_2$. -/
theorem measure_closedBall_le_everywhere {d N : ℕ} {c₂ : ℝ}
    {Γ : Set (EuclideanSpace ℝ (Fin N))} {ν : Measure (EuclideanSpace ℝ (Fin N))}
    (hν_supp : ν Γᶜ = 0)
    (hν_upper : ∀ x ∈ Γ, ∀ r > 0,
      ν (Metric.closedBall x r) ≤ ENNReal.ofReal (c₂ * r ^ d))
    (x : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    ν (Metric.closedBall x r) ≤ ENNReal.ofReal (c₂ * (2 : ℝ) ^ d * r ^ d) := by
  by_cases hne : (Γ ∩ Metric.closedBall x r).Nonempty
  · obtain ⟨y, hyΓ, hyB⟩ := hne
    have hsub : Metric.closedBall x r ⊆ Metric.closedBall y (2 * r) := fun z hz ↦ by
      rw [Metric.mem_closedBall] at hyB hz ⊢
      linarith [dist_triangle_right z y x]
    have h1 := (measure_mono hsub).trans (hν_upper y hyΓ (2 * r) (by positivity))
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow]; ring_nf; exact le_rfl
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : Metric.closedBall x r ⊆ Γᶜ := fun z hz hzΓ ↦ by
      have : z ∈ (∅ : Set (EuclideanSpace ℝ (Fin N))) := hne ▸ ⟨hzΓ, hz⟩
      exact this
    rw [measure_mono_null hsub hν_supp]
    exact bot_le

end WaveletAndL2Helpers

section Paraproduct

/-- Tent weight $w_k(x) = \int \varphi_{d,k}(x - y) \, d\nu(y)$. -/
noncomputable def tentMass {N : ℕ} (d : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin N)))
    (k : ℤ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ y, dyadicTentKernel d k (x - y) ∂ν

/-- Dyadic wavelet average $b_k(x) = \int \psi_{d,k}(x - y) \, d\nu(y)$. -/
noncomputable def waveletAvg {N : ℕ} (d : ℕ) (ψ : EuclideanSpace ℝ (Fin N) → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (k : ℤ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ y, dyadicScaledKernel d ψ k (x - y) ∂ν

/-- Normalized tent averaging operator $P_k f(x)$ on $\Gamma$ (vanishing off $\Gamma$). -/
noncomputable def tentAvg {N : ℕ} (d : ℕ) (Γ : Set (EuclideanSpace ℝ (Fin N)))
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (k : ℤ)
    (g : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Γ.indicator
    (fun z ↦ (tentMass d ν k z)⁻¹ * ∫ y, dyadicTentKernel d k (z - y) * g y ∂ν) x

/-- Lower bound `c₁ ≤ tentMass d ν k x` for `x ∈ Γ` under a lower $d$-ADR bound. -/
theorem tentMass_ge_of_adr {d N : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    {Γ : Set (EuclideanSpace ℝ (Fin N))} {ν : Measure (EuclideanSpace ℝ (Fin N))}
    (hν_supp : ν Γᶜ = 0)
    (hν_lower : ∀ x ∈ Γ, ∀ r > 0, ENNReal.ofReal (c₁ * r ^ d) ≤ ν (Metric.ball x r))
    (hν_upper : ∀ x ∈ Γ, ∀ r > 0,
      ν (Metric.closedBall x r) ≤ ENNReal.ofReal (c₂ * r ^ d))
    (k : ℤ) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Γ) :
    c₁ ≤ tentMass d ν k x := by
  have hφk_int : Integrable (fun y ↦ dyadicTentKernel d k (x - y)) ν := by
    have hcont : Continuous (fun y ↦ dyadicTentKernel d k (x - y)) :=
      (continuous_dyadicTentKernel d k).comp (continuous_const.sub continuous_id)
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ y, ‖dyadicTentKernel d k (x - y)‖ₑ ∂ν
        ≤ ∫⁻ _ in Metric.closedBall x (2 * (2 : ℝ) ^ k),
            ENNReal.ofReal (2 * ((2 : ℝ) ^ (-k)) ^ d) ∂ν := by
          rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ Metric.closedBall x (2 * (2 : ℝ) ^ k)
          · rw [Set.indicator_of_mem hy, Real.eNorm_eq_ofReal (dyadicTentKernel_nonneg d k _)]
            exact ENNReal.ofReal_le_ofReal (dyadicTentKernel_le d k _)
          · rw [Set.indicator_of_notMem hy]
            have hgt : 2 * (2 : ℝ) ^ k < ‖x - y‖ := by
              rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy; exact hy
            rw [dyadicTentKernel_eq_zero_of_le_norm d k hgt.le]; simp
      _ = ENNReal.ofReal (2 * ((2 : ℝ) ^ (-k)) ^ d) *
            ν (Metric.closedBall x (2 * (2 : ℝ) ^ k)) := by rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((measure_closedBall_le_everywhere hν_supp hν_upper x (by positivity)).trans_lt
            ENNReal.ofReal_lt_top)
  have h1 : ENNReal.ofReal c₁ ≤ ENNReal.ofReal (tentMass d ν k x) := by
    rw [tentMass, ofReal_integral_eq_lintegral_ofReal hφk_int
      (ae_of_all _ fun _ ↦ dyadicTentKernel_nonneg d k _)]
    calc ENNReal.ofReal c₁
        = ENNReal.ofReal (((2 : ℝ) ^ (-k)) ^ d) *
            ENNReal.ofReal (c₁ * ((2 : ℝ) ^ k) ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [zpow_neg, inv_pow]
          field_simp [show ((2 : ℝ) ^ k) ^ d ≠ 0 by positivity]
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (-k)) ^ d) * ν (Metric.ball x ((2 : ℝ) ^ k)) :=
          mul_le_mul_right (hν_lower x hx _ (by positivity)) _
      _ = ∫⁻ _ in Metric.ball x ((2 : ℝ) ^ k),
            ENNReal.ofReal (((2 : ℝ) ^ (-k)) ^ d) ∂ν := by rw [setLIntegral_const]
      _ ≤ ∫⁻ y in Metric.ball x ((2 : ℝ) ^ k),
            ENNReal.ofReal (dyadicTentKernel d k (x - y)) ∂ν := by
          refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
          refine ENNReal.ofReal_le_ofReal (zpow_le_dyadicTentKernel d k ?_)
          have hlt : dist y x < (2 : ℝ) ^ k := Metric.mem_ball.mp hy
          rw [dist_eq_norm, norm_sub_rev] at hlt; exact hlt.le
      _ ≤ ∫⁻ y, ENNReal.ofReal (dyadicTentKernel d k (x - y)) ∂ν :=
          setLIntegral_le_lintegral _ _
  dsimp only [tentMass] at h1 ⊢
  exact (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun _ ↦ dyadicTentKernel_nonneg d k _)).mp h1

/-- **Discrete Carleson paraproduct $L^2$ bound** on an Ahlfors–David regular measure $\nu$
supported on a measurable set $\Gamma \subseteq \mathbb{R}^N$. -/
theorem tentParaproduct_bound {d N : ℕ}
    {c₁ c₂ C_Carl : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hCarl : 0 < C_Carl)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : IsSmoothCompactOddKernel ψ) :
    ∃ C_para : ℝ, 0 < C_para ∧
      ∀ ⦃Γ : Set (EuclideanSpace ℝ (Fin N))⦄
        ⦃ν : Measure (EuclideanSpace ℝ (Fin N))⦄,
        MeasurableSet Γ → ν Γᶜ = 0 →
        (∀ x ∈ Γ, ∀ r > 0, ENNReal.ofReal (c₁ * r ^ d) ≤ ν (Metric.ball x r)) →
        (∀ x ∈ Γ, ∀ r > 0,
          ν (Metric.closedBall x r) ≤ ENNReal.ofReal (c₂ * r ^ d)) →
        (∀ x ∈ Γ, ∀ r > 0,
          (∑' k : ℤ, if (2 : ℝ) ^ k < r then
            ∫⁻ y in Metric.ball x r, ENNReal.ofReal (waveletAvg d ψ ν k y ^ 2) ∂ν
            else 0) ≤ ENNReal.ofReal (C_Carl * r ^ d)) →
        ∀ ⦃f : EuclideanSpace ℝ (Fin N) → ℝ⦄, MemLp f 2 ν →
          (∑' k : ℤ, ∫⁻ x,
            ENNReal.ofReal ((waveletAvg d ψ ν k x * tentAvg d Γ ν k f x) ^ 2) ∂ν) ≤
          ENNReal.ofReal C_para * ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂ν := by
  let c₁_nn : ℝ≥0 := ⟨c₁, hc₁.le⟩
  let c₂_nn : ℝ≥0 := ⟨c₂, hc₂.le⟩
  let D_nn : ℝ≥0 := max 1 ((2 : ℝ≥0) ^ (d : ℝ) * c₂_nn / c₁_nn)
  let C_C_nn : ℝ≥0 := ⟨C_Carl / c₁, div_nonneg hCarl.le hc₁.le⟩
  let A_para : ℝ := 2 * c₁⁻¹ * c₂ * (8 : ℝ) ^ d
  have hA_para_pos : 0 < A_para := by positivity
  let C_para : ℝ := (C_C_nn : ℝ) * A_para ^ 2 * 8 * (D_nn : ℝ) ^ 12 + 1
  refine ⟨C_para, by positivity,
    fun Γ ν hΓ_meas hν_supp hν_lower hν_upper hν_carl f hf ↦ ?_⟩
  have hloc : IsLocallyFiniteMeasure ν := ⟨fun x ↦ ⟨Metric.closedBall x 1,
    Metric.closedBall_mem_nhds x zero_lt_one,
    (measure_closedBall_le_everywhere hν_supp hν_upper x zero_lt_one).trans_lt
      ENNReal.ofReal_lt_top⟩⟩
  have hsf : SigmaFinite ν := inferInstance
  let fm : EuclideanSpace ℝ (Fin N) → ℝ := hf.aestronglyMeasurable.mk f
  have hfm_meas : Measurable fm := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfm_ae : f =ᵐ[ν] fm := hf.aestronglyMeasurable.ae_eq_mk
  have hψk_cont : ∀ k : ℤ, Continuous (dyadicScaledKernel d ψ k) := fun k ↦
    continuous_const.mul (hψ.contDiff.continuous.comp (continuous_const_smul ((2 : ℝ) ^ (-k))))
  have hw_meas : ∀ k : ℤ, Measurable (tentMass d ν k) := fun k ↦
    (((continuous_dyadicTentKernel d k).comp (continuous_fst.sub continuous_snd)).stronglyMeasurable
      ).integral_prod_right'.measurable
  have hb_meas : ∀ k : ℤ, Measurable (waveletAvg d ψ ν k) := fun k ↦
    (((hψk_cont k).comp (continuous_fst.sub continuous_snd)).stronglyMeasurable
      ).integral_prod_right'.measurable
  have hP_meas : ∀ k : ℤ, Measurable (tentAvg d Γ ν k fm) := fun k ↦ by
    have hprod : Measurable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        dyadicTentKernel d k (p.1 - p.2) * fm p.2) :=
      (((continuous_dyadicTentKernel d k).comp
        (continuous_fst.sub continuous_snd)).measurable).mul (hfm_meas.comp measurable_snd)
    have hint_m : Measurable (fun x ↦ ∫ y, dyadicTentKernel d k (x - y) * fm y ∂ν) :=
      hprod.stronglyMeasurable.integral_prod_right'.measurable
    exact (((hw_meas k).inv).mul hint_m).indicator hΓ_meas
  have hν_inter_Γ : ∀ s : Set (EuclideanSpace ℝ (Fin N)), ν (Γ ∩ s) = ν s := fun s ↦ by
    refine le_antisymm (measure_mono Set.inter_subset_right) ?_
    calc ν s ≤ ν (Γ ∩ s ∪ Γᶜ) := measure_mono fun z hz ↦ by
          by_cases h : z ∈ Γ
          · exact Or.inl ⟨h, hz⟩
          · exact Or.inr h
      _ ≤ ν (Γ ∩ s) + ν Γᶜ := measure_union_le _ _
      _ = ν (Γ ∩ s) := by rw [hν_supp, add_zero]
  let ν_Γ : Measure Γ := Measure.comap Subtype.val ν
  have hEmb : MeasurableEmbedding (Subtype.val : Γ → EuclideanSpace ℝ (Fin N)) :=
    MeasurableEmbedding.subtype_coe hΓ_meas
  have hνΓ_apply : ∀ s : Set Γ, MeasurableSet s → ν_Γ s = ν (Subtype.val '' s) :=
    fun s hs ↦ Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦ hEmb.measurableSet_image.mpr ht) ν hs
  have hmap_eq : Measure.map (Subtype.val : Γ → EuclideanSpace ℝ (Fin N)) ν_Γ = ν := by
    ext s hs
    rw [Measure.map_apply measurable_subtype_coe hs,
      hνΓ_apply _ (hs.preimage measurable_subtype_coe),
      Subtype.image_preimage_coe, hν_inter_Γ]
  have hνΓ_ball : ∀ (x : Γ) (r : ℝ),
      ν_Γ (Metric.ball x r) = ν (Metric.ball (x : _) r) := fun x r ↦ by
    rw [hνΓ_apply _ Metric.isOpen_ball.measurableSet]
    have himg : Subtype.val '' Metric.ball x r = Γ ∩ Metric.ball (x : _) r := by
      ext z; constructor
      · rintro ⟨⟨z, hzΓ⟩, hzB, rfl⟩; exact ⟨hzΓ, hzB⟩
      · rintro ⟨hzΓ, hzB⟩; exact ⟨⟨z, hzΓ⟩, hzB, rfl⟩
    rw [himg, hν_inter_Γ]
  have hνΓ_cball : ∀ (x : Γ) (r : ℝ),
      ν_Γ (Metric.closedBall x r) = ν (Metric.closedBall (x : _) r) := fun x r ↦ by
    rw [hνΓ_apply _ Metric.isClosed_closedBall.measurableSet]
    have himg : Subtype.val '' Metric.closedBall x r = Γ ∩ Metric.closedBall (x : _) r := by
      ext z; constructor
      · rintro ⟨⟨z, hzΓ⟩, hzB, rfl⟩; exact ⟨hzΓ, hzB⟩
      · rintro ⟨hzΓ, hzB⟩; exact ⟨⟨z, hzΓ⟩, hzB, rfl⟩
    rw [himg, hν_inter_Γ]
  have hADR_Γ : IsAhlforsRegularWith (d : ℝ) c₁_nn c₂_nn ν_Γ := by
    refine ⟨⟨hc₁, fun x r hr _ ↦ ?_⟩, ⟨hc₂, fun x r hr ↦ ?_⟩⟩
    · rw [hνΓ_cball]
      have hconst : (c₁_nn : ℝ≥0∞) * ENNReal.ofReal r ^ (d : ℝ) =
          ENNReal.ofReal (c₁ * r ^ d) := by
        rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_coe_nnreal]
        change ENNReal.ofReal c₁ * ENNReal.ofReal (r ^ d) = ENNReal.ofReal (c₁ * r ^ d)
        rw [← ENNReal.ofReal_mul hc₁.le]
      rw [hconst]
      exact (hν_lower x.1 x.2 r hr).trans (measure_mono Metric.ball_subset_closedBall)
    · rw [hνΓ_cball]
      refine (hν_upper x.1 x.2 r hr).trans_eq ?_
      rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_coe_nnreal]
      change ENNReal.ofReal (c₂ * r ^ d) = ENNReal.ofReal c₂ * ENNReal.ofReal (r ^ d)
      rw [ENNReal.ofReal_mul hc₂.le]
  have hD_Γ : IsDoublingMeasureWith D_nn ν_Γ := hADR_Γ.isDoublingMeasureWith
  let sliceMap : ℤ → Γ → Γ × ℝ := fun k y ↦ (y, (2 : ℝ) ^ (k + 2))
  have hslice_meas : ∀ k : ℤ, Measurable (sliceMap k) := fun k ↦
    measurable_id.prodMk measurable_const
  let ν_slice : ℤ → Measure (Γ × ℝ) := fun k ↦
    (ν_Γ.withDensity (fun y ↦ ENNReal.ofReal (waveletAvg d ψ ν k y.1 ^ 2))).map (sliceMap k)
  let ν_C : Measure (Γ × ℝ) := Measure.sum ν_slice
  have hCarl_νC : IsCarlesonMeasureWith C_C_nn ν_Γ ν_C := by
    refine ⟨?_, fun c r hr ↦ ?_⟩
    · rw [Measure.sum_apply _ (MeasurableSet.univ.prod measurableSet_Iic)]
      refine tsum_eq_zero_iff.mpr fun k ↦ ?_
      rw [Measure.map_apply (hslice_meas k) (MeasurableSet.univ.prod measurableSet_Iic)]
      have hpre : sliceMap k ⁻¹' (Set.univ ×ˢ Set.Iic 0) = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Iic,
          Set.mem_empty_iff_false, iff_false, not_le, sliceMap]
        positivity
      rw [hpre, measure_empty]
    · rw [Measure.sum_apply _ (measurableSet_carlesonTent c r)]
      have hterm : ∀ k : ℤ, ν_slice k (carlesonTent c r) ≤
          if (2 : ℝ) ^ k < r then
            ∫⁻ y in Metric.ball (c : EuclideanSpace ℝ (Fin N)) r,
              ENNReal.ofReal (waveletAvg d ψ ν k y ^ 2) ∂ν
          else 0 := fun k ↦ by
        rw [Measure.map_apply (hslice_meas k) (measurableSet_carlesonTent c r)]
        by_cases hk : (2 : ℝ) ^ (k + 2) < r
        · have hk0 : (2 : ℝ) ^ k < r := by
            have hlt : (2 : ℝ) ^ k < (2 : ℝ) ^ (k + 2) :=
              zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
            linarith
          simp only [hk0, ↓reduceIte]
          have hpre : sliceMap k ⁻¹' carlesonTent c r = Metric.ball c r := by
            ext y
            simp only [Set.mem_preimage, mem_carlesonTent_iff, sliceMap, Metric.mem_ball]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by positivity, hk⟩⟩
          rw [hpre, withDensity_apply _ Metric.isOpen_ball.measurableSet]
          have hlin : ∫⁻ y in Metric.ball c r,
                ENNReal.ofReal (waveletAvg d ψ ν k y.1 ^ 2) ∂ν_Γ =
              ∫⁻ y in Metric.ball (c : EuclideanSpace ℝ (Fin N)) r,
                ENNReal.ofReal (waveletAvg d ψ ν k y ^ 2) ∂ν := by
            have hr1 : ∫⁻ y in Metric.ball (c : EuclideanSpace ℝ (Fin N)) r,
                  ENNReal.ofReal (waveletAvg d ψ ν k y ^ 2) ∂ν =
                ∫⁻ y, (Metric.ball (c : EuclideanSpace ℝ (Fin N)) r).indicator
                  (fun z ↦ ENNReal.ofReal (waveletAvg d ψ ν k z ^ 2)) y ∂ν :=
              (lintegral_indicator Metric.isOpen_ball.measurableSet _).symm
            have hind_m : Measurable (fun y : EuclideanSpace ℝ (Fin N) ↦
                (Metric.ball (c : EuclideanSpace ℝ (Fin N)) r).indicator
                  (fun z ↦ ENNReal.ofReal (waveletAvg d ψ ν k z ^ 2)) y) :=
              (ENNReal.measurable_ofReal.comp ((hb_meas k).pow_const 2)).indicator
                Metric.isOpen_ball.measurableSet
            have hpull := lintegral_map hind_m measurable_subtype_coe (μ := ν_Γ)
            rw [hmap_eq] at hpull
            rw [hr1, hpull, ← lintegral_indicator Metric.isOpen_ball.measurableSet]
            refine lintegral_congr fun y ↦ ?_
            by_cases hy : y ∈ Metric.ball c r
            · have hy' : (y : EuclideanSpace ℝ (Fin N)) ∈
                  Metric.ball (c : EuclideanSpace ℝ (Fin N)) r := hy
              rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
            · have hy' : (y : EuclideanSpace ℝ (Fin N)) ∉
                  Metric.ball (c : EuclideanSpace ℝ (Fin N)) r := hy
              rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
          exact hlin.le
        · have hpre : sliceMap k ⁻¹' carlesonTent c r = ∅ := by
            ext y
            simp only [Set.mem_preimage, mem_carlesonTent_iff, sliceMap,
              Set.mem_empty_iff_false, iff_false]
            intro h; exact hk h.2.2
          rw [hpre, measure_empty]; exact bot_le
      calc ∑' k : ℤ, ν_slice k (carlesonTent c r)
          ≤ ∑' k : ℤ, if (2 : ℝ) ^ k < r then
              ∫⁻ y in Metric.ball (c : EuclideanSpace ℝ (Fin N)) r,
                ENNReal.ofReal (waveletAvg d ψ ν k y ^ 2) ∂ν
            else 0 := tsum_le_tsum hterm
        _ ≤ ENNReal.ofReal (C_Carl * r ^ d) := hν_carl c.1 c.2 r hr
        _ = (C_C_nn : ℝ≥0∞) * ENNReal.ofReal (c₁ * r ^ d) := by
            rw [← ENNReal.ofReal_coe_nnreal]
            change ENNReal.ofReal (C_Carl * r ^ d) =
              ENNReal.ofReal (C_Carl / c₁) * ENNReal.ofReal (c₁ * r ^ d)
            rw [← ENNReal.ofReal_mul (div_nonneg hCarl.le hc₁.le)]
            congr 1; field_simp [hc₁.ne']
        _ ≤ (C_C_nn : ℝ≥0∞) * ν (Metric.ball (c : EuclideanSpace ℝ (Fin N)) r) :=
            mul_le_mul_right (hν_lower c.1 c.2 r hr) _
        _ = (C_C_nn : ℝ≥0∞) * ν_Γ (Metric.ball c r) := by rw [hνΓ_ball]
  let u : Γ × ℝ → ℝ≥0∞ := fun q ↦
    ∑' k : ℤ, (Set.Ico ((2 : ℝ) ^ (k + 2)) ((2 : ℝ) ^ (k + 3))).indicator
      (fun _ ↦ ENNReal.ofReal |tentAvg d Γ ν k fm q.1.1|) q.2
  have hu_meas : Measurable u := by
    refine Measurable.tsum fun k ↦ ?_
    have hset : MeasurableSet
        {q : Γ × ℝ | q.2 ∈ Set.Ico ((2 : ℝ) ^ (k + 2)) ((2 : ℝ) ^ (k + 3))} :=
      measurableSet_Ico.preimage measurable_snd
    have hval : Measurable (fun q : Γ × ℝ ↦ ENNReal.ofReal |tentAvg d Γ ν k fm q.1.1|) :=
      ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp ((hP_meas k).comp
          (measurable_subtype_coe.comp measurable_fst)))
    have heq : (fun q : Γ × ℝ ↦
        (Set.Ico ((2 : ℝ) ^ (k + 2)) ((2 : ℝ) ^ (k + 3))).indicator
          (fun _ ↦ ENNReal.ofReal |tentAvg d Γ ν k fm q.1.1|) q.2) =
        {q : Γ × ℝ | q.2 ∈ Set.Ico ((2 : ℝ) ^ (k + 2)) ((2 : ℝ) ^ (k + 3))}.indicator
          (fun q ↦ ENNReal.ofReal |tentAvg d Γ ν k fm q.1.1|) := by
      ext q
      by_cases h : q.2 ∈ Set.Ico ((2 : ℝ) ^ (k + 2)) ((2 : ℝ) ^ (k + 3))
      · have hq : q ∈
            {q : Γ × ℝ | q.2 ∈ Set.Ico ((2 : ℝ) ^ (k + 2)) ((2 : ℝ) ^ (k + 3))} := h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem hq]
      · have hq : q ∉
            {q : Γ × ℝ | q.2 ∈ Set.Ico ((2 : ℝ) ^ (k + 2)) ((2 : ℝ) ^ (k + 3))} := h
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hq]
    rw [heq]
    exact hval.indicator hset
  have hu_at : ∀ (y : Γ) (k : ℤ),
      u (y, (2 : ℝ) ^ (k + 2)) = ENNReal.ofReal |tentAvg d Γ ν k fm y.1| := fun y k ↦ by
    dsimp only [u]
    rw [tsum_eq_single k]
    · have hmem : (2 : ℝ) ^ (k + 2) ∈
          Set.Ico ((2 : ℝ) ^ (k + 2)) ((2 : ℝ) ^ (k + 3)) :=
        ⟨le_rfl, zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)⟩
      exact Set.indicator_of_mem hmem _
    · intro j hj
      refine Set.indicator_of_notMem ?_ _
      rintro ⟨hlo, hhi⟩
      have h1 : j + 2 ≤ k + 2 :=
        (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlo
      have h2 : k + 2 < j + 3 :=
        (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hhi
      omega
  have hmaj : ∀ (y : Γ) {t : ℝ}, 0 < t →
      ‖u (y, t)‖ₑ ≤
        ENNReal.ofReal A_para * ⨍⁻ z in Metric.ball y t, ‖fm z.1‖ₑ ∂ν_Γ := by
    intro y t ht
    rw [eNorm_eq_self]
    let k₀ : ℤ := ⌊Real.logb 2 t⌋ - 2
    have hk₀_lo : (2 : ℝ) ^ (k₀ + 2) ≤ t := by
      have h1 : ((k₀ + 2 : ℤ) : ℝ) ≤ Real.logb 2 t := by
        dsimp [k₀]; push_cast; linarith [Int.floor_le (Real.logb 2 t)]
      calc (2 : ℝ) ^ (k₀ + 2)
          = (2 : ℝ) ^ ((k₀ + 2 : ℤ) : ℝ) := (Real.rpow_intCast 2 _).symm
        _ ≤ (2 : ℝ) ^ (Real.logb 2 t) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = t := Real.rpow_logb (by norm_num) (by norm_num) ht
    have hk₀_hi : t < (2 : ℝ) ^ (k₀ + 3) := by
      have h1 : Real.logb 2 t < ((k₀ + 3 : ℤ) : ℝ) := by
        dsimp [k₀]; push_cast; linarith [Int.lt_floor_add_one (Real.logb 2 t)]
      calc t = (2 : ℝ) ^ (Real.logb 2 t) := (Real.rpow_logb (by norm_num) (by norm_num) ht).symm
        _ < (2 : ℝ) ^ ((k₀ + 3 : ℤ) : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
        _ = (2 : ℝ) ^ (k₀ + 3) := Real.rpow_intCast 2 _
    have hu_val : u (y, t) = ENNReal.ofReal |tentAvg d Γ ν k₀ fm y.1| := by
      dsimp only [u]
      rw [tsum_eq_single k₀]
      · have hmem : t ∈ Set.Ico ((2 : ℝ) ^ (k₀ + 2)) ((2 : ℝ) ^ (k₀ + 3)) :=
          ⟨hk₀_lo, hk₀_hi⟩
        exact Set.indicator_of_mem hmem _
      · intro j hj
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨hlo, hhi⟩
        have h1 : (2 : ℝ) ^ (j + 2) < (2 : ℝ) ^ (k₀ + 3) := hlo.trans_lt hk₀_hi
        have h2 : (2 : ℝ) ^ (k₀ + 2) < (2 : ℝ) ^ (j + 3) := hk₀_lo.trans_lt hhi
        have h1' : j + 2 < k₀ + 3 :=
          (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h1
        have h2' : k₀ + 2 < j + 3 :=
          (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2
        omega
    rw [hu_val]
    have h2k_lt_t : 2 * (2 : ℝ) ^ k₀ < t := by
      have : (2 : ℝ) ^ (k₀ + 2) = 4 * (2 : ℝ) ^ k₀ := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
      linarith [show (0 : ℝ) < (2 : ℝ) ^ k₀ by positivity]
    have ht_lt_8k : t < 8 * (2 : ℝ) ^ k₀ := by
      have : (2 : ℝ) ^ (k₀ + 3) = 8 * (2 : ℝ) ^ k₀ := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
      linarith
    have hmeas_ball :
        ν_Γ (Metric.ball y t) ≤ ENNReal.ofReal (c₂ * (8 * (2 : ℝ) ^ k₀) ^ d) := by
      rw [hνΓ_ball]
      exact (measure_mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall ht_lt_8k.le))).trans
          (hν_upper y.1 y.2 _ (by positivity))
    have hmeas_pos : 0 < ν_Γ (Metric.ball y t) := by
      rw [hνΓ_ball]
      exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le (hν_lower y.1 y.2 t ht)
    have hmeas_top : ν_Γ (Metric.ball y t) ≠ ⊤ :=
      (hmeas_ball.trans_lt ENNReal.ofReal_lt_top).ne
    have hw_lo : c₁ ≤ tentMass d ν k₀ y.1 :=
      tentMass_ge_of_adr hc₁ hν_supp hν_lower hν_upper k₀ y.2
    have hw_pos : 0 < tentMass d ν k₀ y.1 := hc₁.trans_le hw_lo
    have hP_le : ENNReal.ofReal |tentAvg d Γ ν k₀ fm y.1| ≤
        ENNReal.ofReal (2 * c₁⁻¹ * ((2 : ℝ) ^ (-k₀)) ^ d) *
          ∫⁻ z in Metric.ball (y : EuclideanSpace ℝ (Fin N)) t, ‖fm z‖ₑ ∂ν := by
      dsimp only [tentAvg]
      rw [Set.indicator_of_mem y.2, abs_mul, abs_of_nonneg (inv_nonneg.mpr hw_pos.le)]
      have hwinv : (tentMass d ν k₀ y.1)⁻¹ ≤ c₁⁻¹ :=
        (inv_le_inv₀ hw_pos hc₁).mpr hw_lo
      have hint_le : ENNReal.ofReal |∫ z, dyadicTentKernel d k₀ (y.1 - z) * fm z ∂ν| ≤
          ENNReal.ofReal (2 * ((2 : ℝ) ^ (-k₀)) ^ d) *
            ∫⁻ z in Metric.ball (y : EuclideanSpace ℝ (Fin N)) t, ‖fm z‖ₑ ∂ν := by
        calc ENNReal.ofReal |∫ z, dyadicTentKernel d k₀ (y.1 - z) * fm z ∂ν|
            ≤ ∫⁻ z, ‖dyadicTentKernel d k₀ (y.1 - z) * fm z‖ₑ ∂ν := by
              rw [← Real.eNorm_eq_ofReal_abs]
              exact eNorm_integral_le_lintegral_eNorm _
          _ ≤ ∫⁻ z in Metric.ball (y : EuclideanSpace ℝ (Fin N)) t,
                ENNReal.ofReal (2 * ((2 : ℝ) ^ (-k₀)) ^ d) * ‖fm z‖ₑ ∂ν := by
              rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
              refine lintegral_mono fun z ↦ ?_
              by_cases hz : z ∈ Metric.ball (y : EuclideanSpace ℝ (Fin N)) t
              · rw [Set.indicator_of_mem hz, eNorm_mul,
                  Real.eNorm_eq_ofReal (dyadicTentKernel_nonneg d k₀ _)]
                exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (dyadicTentKernel_le d k₀ _)) _
              · rw [Set.indicator_of_notMem hz]
                have hge : 2 * (2 : ℝ) ^ k₀ ≤ ‖y.1 - z‖ := by
                  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hz
                  linarith
                rw [dyadicTentKernel_eq_zero_of_le_norm d k₀ hge, zero_mul, eNorm_zero]
          _ = ENNReal.ofReal (2 * ((2 : ℝ) ^ (-k₀)) ^ d) *
                ∫⁻ z in Metric.ball (y : EuclideanSpace ℝ (Fin N)) t, ‖fm z‖ₑ ∂ν :=
              lintegral_const_mul _ hfm_meas.eNorm
      calc ENNReal.ofReal
            ((tentMass d ν k₀ y.1)⁻¹ *
              |∫ z, dyadicTentKernel d k₀ (y.1 - z) * fm z ∂ν|)
          = ENNReal.ofReal (tentMass d ν k₀ y.1)⁻¹ *
              ENNReal.ofReal |∫ z, dyadicTentKernel d k₀ (y.1 - z) * fm z ∂ν| :=
            ENNReal.ofReal_mul (inv_nonneg.mpr hw_pos.le)
        _ ≤ ENNReal.ofReal c₁⁻¹ * (ENNReal.ofReal (2 * ((2 : ℝ) ^ (-k₀)) ^ d) *
              ∫⁻ z in Metric.ball (y : EuclideanSpace ℝ (Fin N)) t, ‖fm z‖ₑ ∂ν) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hwinv) hint_le
        _ = ENNReal.ofReal (2 * c₁⁻¹ * ((2 : ℝ) ^ (-k₀)) ^ d) *
              ∫⁻ z in Metric.ball (y : EuclideanSpace ℝ (Fin N)) t, ‖fm z‖ₑ ∂ν := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁.le)]
            congr 2; ring
    have hint_eq : ∫⁻ z in Metric.ball (y : EuclideanSpace ℝ (Fin N)) t, ‖fm z‖ₑ ∂ν =
        ∫⁻ z in Metric.ball y t, ‖fm z.1‖ₑ ∂ν_Γ := by
      have hind_m : Measurable (fun z : EuclideanSpace ℝ (Fin N) ↦
          (Metric.ball (y : EuclideanSpace ℝ (Fin N)) t).indicator (fun w ↦ ‖fm w‖ₑ) z) :=
        hfm_meas.eNorm.indicator Metric.isOpen_ball.measurableSet
      have hpull := lintegral_map hind_m measurable_subtype_coe (μ := ν_Γ)
      rw [hmap_eq] at hpull
      rw [← lintegral_indicator Metric.isOpen_ball.measurableSet, hpull,
        ← lintegral_indicator Metric.isOpen_ball.measurableSet]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ Metric.ball y t
      · have hz' : (z : EuclideanSpace ℝ (Fin N)) ∈
            Metric.ball (y : EuclideanSpace ℝ (Fin N)) t := hz
        rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz]
      · have hz' : (z : EuclideanSpace ℝ (Fin N)) ∉
            Metric.ball (y : EuclideanSpace ℝ (Fin N)) t := hz
        rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz]
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul, ← mul_assoc]
    refine hP_le.trans ?_
    rw [hint_eq]
    refine mul_le_mul_left ?_ _
    change ENNReal.ofReal (2 * c₁⁻¹ * ((2 : ℝ) ^ (-k₀)) ^ d) ≤
      ENNReal.ofReal A_para / ν_Γ (Metric.ball y t)
    rw [ENNReal.le_div_iff_mul_le (Or.inl hmeas_pos.ne') (Or.inl hmeas_top)]
    calc ENNReal.ofReal (2 * c₁⁻¹ * ((2 : ℝ) ^ (-k₀)) ^ d) * ν_Γ (Metric.ball y t)
        ≤ ENNReal.ofReal (2 * c₁⁻¹ * ((2 : ℝ) ^ (-k₀)) ^ d) *
            ENNReal.ofReal (c₂ * (8 * (2 : ℝ) ^ k₀) ^ d) := mul_le_mul_right hmeas_ball _
      _ = ENNReal.ofReal A_para := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [mul_pow, zpow_neg, inv_pow]
          dsimp [A_para]
          field_simp [show ((2 : ℝ) ^ k₀) ^ d ≠ 0 by positivity]
  have hcar := lintegral_rpow_le_carleson_mul_lintegral_rpow (p := (2 : ℝ))
    hD_Γ hCarl_νC hu_meas.eNorm.aemeasurable
    ((hfm_meas.comp measurable_subtype_coe).eNorm.aemeasurable) hmaj (by norm_num)
  have hlhs : ∫⁻ q, ‖u q‖ₑ ^ (2 : ℝ) ∂ν_C =
      ∑' k : ℤ, ∫⁻ x,
        ENNReal.ofReal ((waveletAvg d ψ ν k x * tentAvg d Γ ν k f x) ^ 2) ∂ν := by
    simp_rw [eNorm_eq_self]
    rw [lintegral_sum_measure]
    refine tsum_congr fun k ↦ ?_
    rw [lintegral_map (hu_meas.pow_const (2 : ℝ)) (hslice_meas k)]
    simp_rw [sliceMap, hu_at]
    have hdens_m : Measurable (fun y : Γ ↦ ENNReal.ofReal (waveletAvg d ψ ν k y.1 ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hb_meas k).pow_const 2 |>.comp measurable_subtype_coe)
    have hint_m : Measurable (fun y : Γ ↦ ENNReal.ofReal |tentAvg d Γ ν k fm y.1| ^ (2 : ℝ)) :=
      (ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp ((hP_meas k).comp measurable_subtype_coe))).pow_const
          (2 : ℝ)
    rw [lintegral_withDensity_eq_lintegral_mul ν_Γ hdens_m hint_m]
    have hconv : ∫⁻ a : Γ,
          ((fun y : Γ ↦ ENNReal.ofReal (waveletAvg d ψ ν k y.1 ^ 2)) *
            fun y : Γ ↦ ENNReal.ofReal |tentAvg d Γ ν k fm y.1| ^ (2 : ℝ)) a ∂ν_Γ =
        ∫⁻ y : Γ, ENNReal.ofReal
          ((waveletAvg d ψ ν k y.1 * tentAvg d Γ ν k fm y.1) ^ 2) ∂ν_Γ := by
      refine lintegral_congr fun y ↦ ?_
      simp only [Pi.mul_apply]
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
        ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
    rw [hconv]
    have hprod_m : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦
        ENNReal.ofReal ((waveletAvg d ψ ν k x * tentAvg d Γ ν k fm x) ^ 2)) :=
      ENNReal.measurable_ofReal.comp (((hb_meas k).mul (hP_meas k)).pow_const 2)
    have hpull := lintegral_map hprod_m measurable_subtype_coe (μ := ν_Γ)
    rw [hmap_eq] at hpull
    rw [← hpull]
    refine lintegral_congr fun x ↦ ?_
    have hPeq : tentAvg d Γ ν k fm x = tentAvg d Γ ν k f x := by
      dsimp only [tentAvg]
      by_cases hx : x ∈ Γ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        congr 1; exact integral_congr_ae (hfm_ae.symm.mono fun y hy ↦ by dsimp only; rw [hy])
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    rw [hPeq]
  have hrhs_int : ∫⁻ y : Γ, ‖(fm ∘ Subtype.val) y‖ₑ ^ (2 : ℝ) ∂ν_Γ =
      ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂ν := by
    have heq : (fun y : Γ ↦ ‖(fm ∘ Subtype.val) y‖ₑ ^ (2 : ℝ)) =
        fun y : Γ ↦ ENNReal.ofReal (fm y.1 ^ 2) := by
      ext y
      simp only [Function.comp_apply]
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _),
        sq_abs]
    rw [heq]
    have hfm2_m : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦ ENNReal.ofReal (fm x ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hfm_meas.pow_const 2)
    have hpull := lintegral_map hfm2_m measurable_subtype_coe (μ := ν_Γ)
    rw [hmap_eq] at hpull
    rw [← hpull]
    exact lintegral_congr_ae (hfm_ae.symm.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [hlhs, hrhs_int] at hcar
  refine hcar.trans (mul_le_mul_left ?_ _)
  have hconst : (C_C_nn : ℝ≥0∞) * ENNReal.ofReal A_para ^ (2 : ℝ) *
      ENNReal.ofReal ((2 : ℝ) * 2 ^ (2 : ℝ) / ((2 : ℝ) - 1)) * (D_nn : ℝ≥0∞) ^ 12 ≤
      ENNReal.ofReal C_para := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow hA_para_pos.le,
      show ((2 : ℝ) * 2 ^ (2 : ℝ) / ((2 : ℝ) - 1)) = 8 by norm_num,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_pow D_nn.coe_nonneg,
      ← ENNReal.ofReal_mul C_C_nn.coe_nonneg,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by dsimp [C_para]; linarith)
  exact hconst

end Paraproduct

end MeasureTheory

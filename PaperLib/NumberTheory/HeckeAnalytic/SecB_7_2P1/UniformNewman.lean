/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.NumberTheory.LSeries.Newman.Detour

import TauCeti.Analysis.Complex.ClosedHalfPlane
import TauCeti.NumberTheory.LSeries.Newman.Semicircle
import TauCeti.NumberTheory.LSeries.Newman.Tauberian

/-!
# Uniform Newman Tauberian Theorem on Compact Sets of the Imaginary Axis

This module extends Newman's Tauberian theorem for bounded Laplace transforms from pointwise
convergence at `0` to uniform convergence along compact subsets of the imaginary axis.

Let `f : ℝ → ℂ` be measurable and bounded by `M` on `[0, ∞)`, and let `G` be holomorphic on an
open set `Ω` containing the closed right half-plane `0 ≤ re z` and equal to the Laplace transform
`∫ t in Ici 0, f t * exp (-z t)` on `0 < re z`. For any compact set `K ⊆ ℝ`, applying Newman's
contour argument to the shifted functions `f_τ t = f t * exp (-I * τ * t)` and
`G_τ w = G (w + I * τ)` on a common open convex domain `U` containing the right semicircle of
radius `R` and the parabolic detour `newmanDetour R δ` shows that the truncated Fourier–Laplace
integrals `∫ t in 0..T, f t * exp (-I * τ * t)` converge uniformly for `τ ∈ K` to `G (I * τ)` as
`T → ∞`.

## Main declarations

- `NumberField.HeckeAnalytic.exists_convex_newmanDetour_subset_shift`: constructs a
  common open convex domain `U` and detour width `δ > 0` whose imaginary shifts `U + I * τ` stay
  inside `Ω` for all `τ ∈ K`.
- `NumberField.HeckeAnalytic.tendsto_integral_exp_neg_mul_one_sub_sq`: dominated
  convergence decay of the uniform detour integral `∫ s in -1..1, exp (-(T * δ * (1 - s ^ 2)))`
  to `0` as `T → ∞`.
- `NumberField.HeckeAnalytic.tendstoUniformlyOn_newmanLaplace`: uniform Newman
  Tauberian theorem on compact subsets `K ⊆ ℝ` for `G` holomorphic on an open neighborhood `Ω` of
  the closed right half-plane.
- `NumberField.HeckeAnalytic.tendstoUniformlyOn_newmanLaplace_of_analyticAt`:
  pointwise-analyticity variant assuming `AnalyticAt ℂ G z` on the imaginary axis `re z = 0`.
-/

public section

open Filter MeasureTheory Set Metric Complex
open scoped Topology Real Interval

namespace NumberField.HeckeAnalytic

/-- **Uniform shifted detour inside the continuation domain.** If `Ω` is open and contains the
closed right half-plane `0 ≤ re z`, `K ⊆ ℝ` is compact, and `0 ≤ R`, then there exist `δ > 0`
and an open convex set `U ⊆ ℂ` containing both the right semicircle of radius `R` and the
parabolic detour `newmanDetour R δ` such that `w + I * τ ∈ Ω` for every `τ ∈ K` and `w ∈ U`. -/
theorem exists_convex_newmanDetour_subset_shift {Ω : Set ℂ} {K : Set ℝ} {R : ℝ}
    (hΩ : IsOpen Ω) (hcover : {z : ℂ | 0 ≤ z.re} ⊆ Ω) (hK : IsCompact K) (hR : 0 ≤ R) :
    ∃ δ > 0, ∃ U : Set ℂ, IsOpen U ∧ Convex ℝ U ∧
      (∀ τ ∈ K, ∀ w ∈ U, w + Complex.I * τ ∈ Ω) ∧
      (∀ θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2), circleMap 0 R θ ∈ U) ∧
      (∀ s ∈ Set.Icc (-1 : ℝ) 1, TauCeti.LSeries.newmanDetour R δ s ∈ U) := by
  obtain ⟨B₀, hB₀⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  set B : ℝ := max B₀ 0
  have hB : ∀ τ ∈ K, |τ| ≤ B := fun τ hτ ↦ by
    have hτ' : dist τ 0 ≤ B₀ := mem_closedBall.mp (hB₀ hτ)
    rw [Real.dist_eq, sub_zero] at hτ'
    exact hτ'.trans (le_max_left B₀ 0)
  set S : Set ℂ := {z | z.re = 0} ∩ closedBall 0 (R + B + 1)
  have hS : IsCompact S :=
    (isCompact_closedBall 0 (R + B + 1)).inter_left (isClosed_eq continuous_re continuous_const)
  obtain ⟨r, hr, hrΩ⟩ := hS.exists_thickening_subset_open hΩ
    fun z hz ↦ hcover (le_of_eq hz.1.symm)
  set η := min r 1
  have hη : 0 < η := lt_min hr one_pos
  have hηr : η ≤ r := min_le_left r 1
  have hη1 : η ≤ 1 := min_le_right r 1
  set U : Set ℂ := {w | -η < w.re} ∩ ({w | -(R + η) < w.im} ∩ {w | w.im < R + η})
  refine ⟨η / 2, half_pos hη, U, ?_, ?_, fun τ hτ w hw ↦ ?_, fun θ hθ ↦ ?_, fun s hs ↦ ?_⟩
  · exact (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))
  · exact (convex_halfSpace_re_gt _).inter
      ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  · obtain ⟨hw1, hw2, hw3⟩ := hw
    set z : ℂ := w + Complex.I * (τ : ℂ)
    have hzre : z.re = w.re := by simp [z]
    have hzim : z.im = w.im + τ := by simp [z]
    rcases le_or_gt 0 z.re with h0 | h0
    · exact hcover h0
    refine hrΩ (mem_thickening_iff.mpr ⟨z.im * Complex.I, ⟨by simp, ?_⟩, ?_⟩)
    · rw [mem_closedBall, dist_zero_right, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_eq_abs, hzim]
      have hwim : |w.im| ≤ R + η := abs_le.mpr <| by
        simp only [mem_ofPred_eq] at hw2 hw3
        exact ⟨by linarith, by linarith⟩
      calc |w.im + τ| ≤ |w.im| + |τ| := abs_add_le w.im τ
        _ ≤ (R + η) + B := add_le_add hwim (hB τ hτ)
        _ ≤ R + B + 1 := by linarith
    · have he : z - z.im * Complex.I = z.re := by
        nth_rewrite 1 [← re_add_im z]
        ring
      rw [dist_eq_norm, he, norm_real, Real.norm_eq_abs, abs_of_neg h0, hzre]
      simp only [mem_ofPred_eq] at hw1
      linarith
  · have hc := circleMap_mem_closedBall (0 : ℂ) hR θ
    rw [mem_closedBall, dist_zero_right] at hc
    have him := abs_le.mp ((abs_im_le_norm _).trans hc)
    have hre : 0 ≤ (circleMap 0 R θ).re := by
      rw [circleMap_zero_re]
      exact mul_nonneg hR (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [mem_ofPred_eq] <;> linarith [him.1, him.2]
  · have hs2 : 1 - s ^ 2 ≤ 1 := by nlinarith
    have hs2' : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hRs : |R * s| ≤ R := by
      rw [abs_mul, abs_of_nonneg hR]
      exact mul_le_of_le_one_right hR (abs_le.mpr hs)
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [mem_ofPred_eq, TauCeti.LSeries.newmanDetour_re, TauCeti.LSeries.newmanDetour_im]
    · nlinarith
    · linarith [neg_abs_le (R * s), le_abs_self (R * s)]
    · linarith [neg_abs_le (R * s), le_abs_self (R * s)]

/-- **Decay of the uniform detour damping integral.** For `δ > 0`, the integral
`∫ s in -1..1, exp (-(T * δ * (1 - s ^ 2)))` tends to `0` as `T → ∞`, by dominated convergence
against the constant `1` on `[-1, 1]`. -/
theorem tendsto_integral_exp_neg_mul_one_sub_sq {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun T : ℝ ↦ ∫ s in (-1 : ℝ)..1, Real.exp (-(T * δ * (1 - s ^ 2))))
      Filter.atTop (nhds 0) := by
  have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (μ := volume) (a := -1) (b := 1)
    (F := fun (T : ℝ) s ↦ Real.exp (-(T * δ * (1 - s ^ 2))))
    (f := fun _ ↦ (0 : ℝ)) (bound := fun _ ↦ (1 : ℝ))
    (.of_forall fun T ↦
      (by fun_prop : Continuous fun s : ℝ ↦
        Real.exp (-(T * δ * (1 - s ^ 2)))).aestronglyMeasurable)
    ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ .of_forall fun s hs ↦ by
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
      have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (by positivity))
    intervalIntegrable_const ?_
  · simpa using hlim
  · filter_upwards [Measure.ae_ne volume (1 : ℝ)] with s hs1 hs
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    have hs2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, lt_of_le_of_ne hs.2 hs1]
    have hcoeff : -(δ * (1 - s ^ 2)) < 0 := neg_lt_zero.mpr (mul_pos hδ hs2)
    refine (Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hcoeff)).congr
      fun T ↦ by
        simp only [Function.comp_apply, id_eq]
        congr 1
        ring

/-- Newman's fixed-radius estimate combining the contour identity with the two semicircle bounds. -/
private theorem norm_sub_intervalIntegral_le_add_norm_detour {f : ℝ → ℂ} {G : ℂ → ℂ}
    {M T R δ : ℝ} {U : Set ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hbound : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ M)
    (hLaplace : ∀ z : ℂ, 0 < z.re → G z = ∫ t in Ici (0 : ℝ), f t * cexp (-z * t))
    (hR : 0 < R) (hδ : 0 < δ) (hT : 0 ≤ T) (hU : IsOpen U) (hconv : Convex ℝ U)
    (hG : DifferentiableOn ℂ G U) (hcirc : ∀ θ ∈ Icc (-π / 2) (π / 2), circleMap 0 R θ ∈ U)
    (hdet : ∀ s ∈ Icc (-1 : ℝ) 1, TauCeti.LSeries.newmanDetour R δ s ∈ U) :
    ‖G 0 - ∫ t in (0 : ℝ)..T, f t‖ ≤ 2 * M / R + ‖(∫ s in (-1 : ℝ)..1,
      deriv (TauCeti.LSeries.newmanDetour R δ) s *
        (G (TauCeti.LSeries.newmanDetour R δ s) *
          cexp (T * TauCeti.LSeries.newmanDetour R δ s) *
          (1 + TauCeti.LSeries.newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) /
          TauCeti.LSeries.newmanDetour R δ s)) / (2 * π * I)‖ := by
  have hid := TauCeti.LSeries.integral_right_semicircle_add_integral_newmanDetour_mul_kernel
    (f := f) (T := T) hR hδ hU hconv hG hcirc hdet
  have h2πI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hR' := TauCeti.LSeries.norm_integral_right_semicircle_mul_kernel_le hf hbound hLaplace hR hT
  have hL' := TauCeti.LSeries.norm_integral_left_semicircle_mul_kernel_le
    (f := f) (fun t ht ↦ hbound t ht.1) hR hT
  rw [← mul_div_cancel_left₀ (G 0 - ∫ t in (0 : ℝ)..T, f t) h2πI, eq_sub_of_add_eq hid.symm,
    sub_div, add_div]
  refine (norm_sub_le_of_le (norm_add_le _ _) le_rfl).trans ?_
  linarith [show 2 * M / R = M / R + M / R by ring]

/-- Uniform bound on the detour kernel factor over `[-1, 1] × K`. -/
private theorem exists_uniform_detour_bound {G : ℂ → ℂ} {Ω U : Set ℂ} {K : Set ℝ} {R δ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hG : DifferentiableOn ℂ G Ω) (hK : IsCompact K)
    (hUΩ : ∀ τ ∈ K, ∀ w ∈ U, w + Complex.I * τ ∈ Ω)
    (hdet : ∀ s ∈ Icc (-1 : ℝ) 1, TauCeti.LSeries.newmanDetour R δ s ∈ U) :
    ∃ C : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ τ ∈ K,
      ‖deriv (TauCeti.LSeries.newmanDetour R δ) s *
        (G (TauCeti.LSeries.newmanDetour R δ s + I * τ) *
          (1 + TauCeti.LSeries.newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) /
          TauCeti.LSeries.newmanDetour R δ s)‖ ≤ C := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨τ₀, hτ₀⟩
  · exact ⟨0, fun _ _ _ h ↦ h.elim⟩
  set γ := TauCeti.LSeries.newmanDetour R δ
  set S : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ K
  set Φ : ℝ × ℝ → ℝ := fun p ↦
    ‖deriv γ p.1 * (G (γ p.1 + I * p.2) * (1 + γ p.1 ^ 2 / (R : ℂ) ^ 2) / γ p.1)‖
  have hS : IsCompact S := isCompact_Icc.prod hK
  have hSne : S.Nonempty := ⟨(0, τ₀), ⟨by norm_num, by norm_num⟩, hτ₀⟩
  have hγ' : Continuous (fun p : ℝ × ℝ ↦ deriv γ p.1) := by
    have : (fun p : ℝ × ℝ ↦ deriv γ p.1) = fun p : ℝ × ℝ ↦ 2 * (δ : ℂ) * p.1 - R * I := by
      funext p
      exact TauCeti.LSeries.deriv_newmanDetour R δ p.1
    rw [this]
    fun_prop
  have hγ1 : Continuous (fun p : ℝ × ℝ ↦ γ p.1) :=
    (TauCeti.LSeries.continuous_newmanDetour R δ).comp continuous_fst
  have hGcomp : ContinuousOn (fun p : ℝ × ℝ ↦ G (γ p.1 + I * p.2)) S :=
    hG.continuousOn.comp
      (hγ1.add (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).continuousOn
      fun p hp ↦ hUΩ p.2 hp.2 (γ p.1) (hdet p.1 hp.1)
  have hpoly : Continuous (fun p : ℝ × ℝ ↦ (1 : ℂ) + γ p.1 ^ 2 / (R : ℂ) ^ 2) :=
    continuous_const.add ((hγ1.pow 2).div_const _)
  have hΦ : ContinuousOn Φ S :=
    (hγ'.continuousOn.mul ((hGcomp.mul hpoly.continuousOn).div hγ1.continuousOn
      fun p _ ↦ TauCeti.LSeries.newmanDetour_ne_zero hR.ne' hδ.ne' p.1)).norm
  obtain ⟨p₀, _, hp₀⟩ := hS.exists_isMaxOn hSne hΦ
  exact ⟨Φ p₀, fun s hs τ hτ ↦ isMaxOn_iff.mp hp₀ (s, τ) ⟨hs, hτ⟩⟩

/-- **Uniform Newman Tauberian theorem.** Let `f : ℝ → ℂ` be measurable and bounded by `M` on
`[0, ∞)`, and let `G` be holomorphic on an open set `Ω` containing the closed half-plane
`0 ≤ re z`, agreeing with the Laplace transform `∫ t in Ici 0, f t * exp (-z t)` on `0 < re z`.
Then for every compact set `K ⊆ ℝ`, the truncated Fourier–Laplace integrals
`∫ t in 0..T, f t * exp (-I * τ * t)` converge uniformly for `τ ∈ K` to `G (I * τ)` as
`T → ∞`. -/
theorem tendstoUniformlyOn_newmanLaplace {f : ℝ → ℂ} {G : ℂ → ℂ} {M : ℝ} {Ω : Set ℂ} {K : Set ℝ}
    (hf : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ici 0)))
    (hbound : ∀ t ∈ Set.Ici (0 : ℝ), ‖f t‖ ≤ M)
    (hΩ : IsOpen Ω) (hcover : {z : ℂ | 0 ≤ z.re} ⊆ Ω)
    (hG : DifferentiableOn ℂ G Ω)
    (hLaplace : ∀ z : ℂ, 0 < z.re →
      G z = ∫ t in Set.Ici (0 : ℝ), f t * Complex.exp (-z * t))
    (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (T : ℝ) (τ : ℝ) ↦
        ∫ t in (0 : ℝ)..T, f t * Complex.exp (-(Complex.I * (τ : ℂ)) * t))
      (fun τ : ℝ ↦ G (Complex.I * (τ : ℂ))) Filter.atTop K := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbound 0 (mem_Ici.mpr le_rfl))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set R : ℝ := 4 * (M + 1) / ε
  have hR : 0 < R := by positivity
  have hMR : 2 * M / R ≤ ε / 2 := by
    rw [div_le_iff₀ hR]
    simp only [R]
    field_simp
    nlinarith
  obtain ⟨δ, hδ, U, hU, hconv, hUΩ, hcirc, hdet⟩ :=
    exists_convex_newmanDetour_subset_shift hΩ hcover hK hR.le
  obtain ⟨C, hC⟩ := exists_uniform_detour_bound hR hδ hG hK hUΩ hdet
  have hlim : Tendsto
      (fun T : ℝ ↦ (C / (2 * π)) * ∫ s in (-1 : ℝ)..1, Real.exp (-(T * δ * (1 - s ^ 2))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_integral_exp_neg_mul_one_sub_sq hδ).const_mul (C / (2 * π))
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))] with T hT hTeps τ hτ
  let fτ : ℝ → ℂ := fun t ↦ f t * cexp (-(I * (τ : ℂ)) * t)
  let Gτ : ℂ → ℂ := fun w ↦ G (w + I * (τ : ℂ))
  have hfτ : AEStronglyMeasurable fτ (volume.restrict (Ici 0)) :=
    (TauCeti.aestronglyMeasurable_mul_cexp_neg_mul_iff (I * (τ : ℂ))).mpr hf
  have hboundτ : ∀ t ∈ Ici (0 : ℝ), ‖fτ t‖ ≤ M := fun t ht ↦ by
    have hre : (-(I * (τ : ℂ)) * (t : ℂ)).re = 0 := by simp
    simpa [fτ, norm_mul, Complex.norm_exp, hre] using hbound t ht
  have hLaplaceτ : ∀ w : ℂ, 0 < w.re → Gτ w = ∫ t in Ici (0 : ℝ), fτ t * cexp (-w * t) := by
    intro w hw
    have hw' : 0 < (w + I * (τ : ℂ)).re := by simpa using hw
    rw [show Gτ w = G (w + I * (τ : ℂ)) from rfl, hLaplace _ hw']
    congr 1 with t
    simp only [fτ, mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hGτ : DifferentiableOn ℂ Gτ U :=
    hG.comp (differentiable_id.add_const (I * (τ : ℂ))).differentiableOn
      fun w hw ↦ hUΩ τ hτ w hw
  have hstep := norm_sub_intervalIntegral_le_add_norm_detour hfτ hboundτ hLaplaceτ hR hδ hT hU
    hconv hGτ hcirc hdet
  have hdet_bound : ‖(∫ s in (-1 : ℝ)..1,
      deriv (TauCeti.LSeries.newmanDetour R δ) s *
        (Gτ (TauCeti.LSeries.newmanDetour R δ s) *
          cexp (T * TauCeti.LSeries.newmanDetour R δ s) *
          (1 + TauCeti.LSeries.newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) /
          TauCeti.LSeries.newmanDetour R δ s)) / (2 * π * I)‖ ≤
      (C / (2 * π)) * ∫ s in (-1 : ℝ)..1, Real.exp (-(T * δ * (1 - s ^ 2))) := by
    have hi : ‖∫ s in (-1 : ℝ)..1,
        deriv (TauCeti.LSeries.newmanDetour R δ) s *
          (Gτ (TauCeti.LSeries.newmanDetour R δ s) *
            cexp (T * TauCeti.LSeries.newmanDetour R δ s) *
            (1 + TauCeti.LSeries.newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) /
            TauCeti.LSeries.newmanDetour R δ s)‖ ≤
        C * ∫ s in (-1 : ℝ)..1, Real.exp (-(T * δ * (1 - s ^ 2))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (-1 : ℝ) ≤ 1)
        (.of_forall fun s hs ↦ ?_)
        ((by fun_prop : Continuous fun s : ℝ ↦
          C * Real.exp (-(T * δ * (1 - s ^ 2)))).intervalIntegrable _ _)
      have hrew : deriv (TauCeti.LSeries.newmanDetour R δ) s *
            (Gτ (TauCeti.LSeries.newmanDetour R δ s) *
              cexp (T * TauCeti.LSeries.newmanDetour R δ s) *
              (1 + TauCeti.LSeries.newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) /
              TauCeti.LSeries.newmanDetour R δ s) =
          (deriv (TauCeti.LSeries.newmanDetour R δ) s *
            (G (TauCeti.LSeries.newmanDetour R δ s + I * τ) *
              (1 + TauCeti.LSeries.newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) /
              TauCeti.LSeries.newmanDetour R δ s)) *
            cexp (T * TauCeti.LSeries.newmanDetour R δ s) := by
        simp only [Gτ]
        ring
      rw [hrew, norm_mul, Complex.norm_exp, Complex.re_ofReal_mul,
        TauCeti.LSeries.newmanDetour_re,
        show T * -(δ * (1 - s ^ 2)) = -(T * δ * (1 - s ^ 2)) by ring]
      exact mul_le_mul_of_nonneg_right (hC s (Ioc_subset_Icc_self hs) τ hτ) (Real.exp_pos _).le
    rw [norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hi (by positivity)
  rw [dist_eq_norm]
  have hGτ0 : Gτ 0 = G (I * (τ : ℂ)) := by simp [Gτ]
  rw [hGτ0] at hstep
  linarith

/-- **Uniform Newman Tauberian theorem, with a pointwise continuation hypothesis.** Let
`f : ℝ → ℂ` be measurable and bounded by `M` on `[0, ∞)`, and let `G` agree with the Laplace
transform `∫ t in Ici 0, f t * exp (-z t)` on the open right half-plane `0 < re z` and be analytic
at every point of the imaginary axis `re z = 0`. Then for every compact set `K ⊆ ℝ`, the
truncated Fourier–Laplace integrals `∫ t in 0..T, f t * exp (-I * τ * t)` converge uniformly for
`τ ∈ K` to `G (I * τ)` as `T → ∞`. -/
theorem tendstoUniformlyOn_newmanLaplace_of_analyticAt
    {f : ℝ → ℂ} {G : ℂ → ℂ} {M : ℝ} {K : Set ℝ}
    (hf : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ici 0)))
    (hbound : ∀ t ∈ Set.Ici (0 : ℝ), ‖f t‖ ≤ M)
    (hG : ∀ z : ℂ, z.re = 0 → AnalyticAt ℂ G z)
    (hLaplace : ∀ z : ℂ, 0 < z.re →
      G z = ∫ t in Set.Ici (0 : ℝ), f t * Complex.exp (-z * t))
    (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (T : ℝ) (τ : ℝ) ↦
        ∫ t in (0 : ℝ)..T, f t * Complex.exp (-(Complex.I * (τ : ℂ)) * t))
      (fun τ : ℝ ↦ G (Complex.I * (τ : ℂ))) Filter.atTop K := by
  obtain ⟨Ω, hΩ, hcover, hGΩ⟩ := (TauCeti.exists_isOpen_differentiableOn_iff_analyticAt
    ((TauCeti.differentiableOn_integral_mul_cexp_neg_mul hbound).congr hLaplace)).mpr hG
  exact tendstoUniformlyOn_newmanLaplace hf hbound hΩ hcover hGΩ hLaplace hK

end NumberField.HeckeAnalytic

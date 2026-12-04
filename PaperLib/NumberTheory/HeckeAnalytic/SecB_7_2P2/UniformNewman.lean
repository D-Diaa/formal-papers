/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.LSeries.Basic
public import TauCeti.NumberTheory.LSeries.BoundaryConvergence.StepCorrection
public import TauCeti.NumberTheory.LSeries.Newman.Detour

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.Complex.ClosedHalfPlane
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.Endpoint
import TauCeti.NumberTheory.LSeries.Newman.Semicircle
import TauCeti.NumberTheory.LSeries.Newman.Tauberian

/-!
# Uniform Newman Tauberian Theorem on Compact Vertical Segments

This module upgrades Newman's contour-detour Tauberian theorem and the ordered boundary convergence
of bounded Dirichlet series to uniform convergence over compact vertical shifts `K ⊆ ℝ`
(and locally uniform convergence on `ℝ`), on standard Lean axioms.

## Main results

- `PaperLib.LSeries.tendstoUniformlyOn_integral_newmanDetour_mul_kernel_param`: uniform vanishing
  of parameterized Newman detour integrals over `K₀`.
- `PaperLib.LSeries.tendstoUniformlyOn_integral_newmanDetour_mul_kernel`: uniform vanishing of
  shift-family Newman detour integrals over compact `K ⊆ ℝ`.
- `PaperLib.LSeries.tendstoUniformlyOn_newmanLaplace_param`: parameterized uniform Newman
  Tauberian theorem over `K₀`.
- `PaperLib.LSeries.tendstoUniformlyOn_newmanLaplace_integral`: shift-family uniform Newman
  Tauberian theorem over compact `K ⊆ ℝ`.
- `PaperLib.LSeries.exists_uniform_newmanDetour_shift`: uniform convex detour domain and bound for
  `z ↦ F (z + 1 + I * t) + stepCorrection a (z + I * t)` over compact `K₀ ⊆ ℝ`.
- `PaperLib.LSeries.tendstoUniformlyOn_dirichlet_of_tendstoUniformlyOn_stepIntegral`: transfer from
  uniform step-integral convergence to uniform Dirichlet partial-sum convergence on `K₀`.
- `PaperLib.LSeries.tendstoUniformlyOn_boundedDirichlet_ordered_one_add_mul_I`: uniform ordered
  boundary convergence on `1 + I * K` for bounded holomorphic Dirichlet series.
- `PaperLib.LSeries.tendstoLocallyUniformlyOn_boundedDirichlet_ordered_one_add_mul_I`: locally
  uniform boundary convergence on `ℝ` for bounded holomorphic Dirichlet series.
- `PaperLib.LSeries.tendstoUniformlyOn_boundedDirichlet_ordered_one_add_mul_I_of_analyticAt`:
  pointwise boundary-analyticity formulation.

## References

- D. J. Newman, *Simple Analytic Proof of the Prime Number Theorem*, Amer. Math. Monthly 87
  (1980), 693–696.
- D. Zagier, *Newman's Short Proof of the Prime Number Theorem*, Amer. Math. Monthly 104 (1997),
  705–708.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*, CUP, 2006.
- H. Davenport, *Multiplicative Number Theory*, Springer, 1980.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti.LSeries
open scoped BigOperators Interval Real Topology

namespace PaperLib.LSeries

private lemma exists_abs_le_of_isCompact {K : Set ℝ} (hK : IsCompact K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ K, |t| ≤ L := by
  obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max C 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have h := mem_closedBall_zero_iff.mp (hC ht)
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

private lemma exists_nonneg_bound_on_prod_Icc {K : Set ℝ} (hK : IsCompact K)
    {φ : ℝ → ℝ → ℂ} (hφ : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1 p.2) (K ×ˢ Icc (-1 : ℝ) 1)) :
    ∃ B ≥ 0, ∀ t ∈ K, ∀ s ∈ Icc (-1 : ℝ) 1, ‖φ t s‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hφ
  exact ⟨max B₀ 0, le_max_right _ _, fun t ht s hs ↦ (hB₀ (t, s) ⟨ht, hs⟩).trans (le_max_left _ _)⟩

private lemma exists_uniform_detour_strip {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hcover : {w : ℂ | 0 ≤ w.re} ⊆ Ω) {K : Set ℝ} (hK : IsCompact K)
    {R : ℝ} (hR : 0 < R) (η_cap : ℝ) (hη_cap : 0 < η_cap) :
    ∃ δ > 0, ∃ U : Set ℂ,
      IsOpen U ∧ Convex ℝ U ∧
      (∀ θ ∈ Icc (-π / 2) (π / 2), circleMap 0 R θ ∈ U) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, newmanDetour R δ s ∈ U) ∧
      (∀ t ∈ K, ∀ z ∈ U, z + I * t ∈ Ω) ∧
      (∀ z ∈ U, -η_cap < z.re) := by
  obtain ⟨L, _, hL⟩ := exists_abs_le_of_isCompact hK
  obtain ⟨r, hr, hrΩ⟩ := ((isCompact_closedBall 0 (R + L + 1)).inter_left
    (isClosed_eq continuous_re continuous_const)).exists_thickening_subset_open hΩ
      fun z hz ↦ hcover (le_of_eq hz.1.symm)
  set η : ℝ := min r (min η_cap 1)
  have hη : 0 < η := lt_min hr (lt_min hη_cap one_pos)
  have hηr : η ≤ r := min_le_left _ _
  have hηc : η ≤ η_cap := (min_le_right _ _).trans (min_le_left _ _)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set δ : ℝ := η / 2
  have hδ : 0 < δ := half_pos hη; have hδη : δ < η := half_lt_self hη
  refine ⟨δ, hδ, {z : ℂ | -η < z.re} ∩ ({z : ℂ | -(R + η) < z.im} ∩ {z : ℂ | z.im < R + η}),
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)),
    (convex_halfSpace_re_gt _).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)),
    fun θ hθ ↦ ?_, fun s hs ↦ ?_, fun t ht z ⟨hz1, hz2, hz3⟩ ↦ ?_,
    fun _ hz ↦ by have hz1 : -η < _ := hz.1; linarith⟩
  · have hc := circleMap_mem_closedBall (0 : ℂ) hR.le θ
    rw [mem_closedBall, dist_zero_right] at hc
    have him := abs_le.mp ((Complex.abs_im_le_norm _).trans hc)
    have hre : 0 ≤ (circleMap 0 R θ).re := by
      rw [circleMap_zero_re]
      exact mul_nonneg hR.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [mem_ofPred_eq] <;> linarith [him.1, him.2]
  · have hRs : |R * s| ≤ R := by
      rw [abs_mul, abs_of_pos hR]; exact mul_le_of_le_one_right hR.le (abs_le.mpr hs)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [mem_ofPred_eq, newmanDetour_re, newmanDetour_im]
    · have h1 : δ * (1 - s ^ 2) ≤ δ := mul_le_of_le_one_right hδ.le (by nlinarith)
      linarith
    · linarith [neg_abs_le (R * s), le_abs_self (R * s)]
    · linarith [neg_abs_le (R * s), le_abs_self (R * s)]
  · rcases le_or_gt 0 z.re with h0 | h0
    · exact hcover (by simpa using h0)
    · refine hrΩ (mem_thickening_iff.mpr ⟨((z.im + t : ℝ) : ℂ) * I, ⟨by simp, ?_⟩, ?_⟩)
      · rw [mem_closedBall, dist_zero_right, norm_mul, norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_le]
        have htL := abs_le.mp (hL t ht); simp only [mem_ofPred_eq] at hz2 hz3
        constructor <;> linarith
      · have he : z + I * t - ((z.im + t : ℝ) : ℂ) * I = z.re := by apply Complex.ext <;> simp
        rw [dist_eq_norm, he, Complex.norm_real, Real.norm_eq_abs, abs_of_neg h0]
        simp only [mem_ofPred_eq] at hz1; linarith

/-- Parameterized uniform-on-compacts decay of the Newman detour integral: if `H t` is
continuous along `newmanDetour R δ` and uniformly bounded by `B` for all `t ∈ K₀`, then its
detour integral against Newman's kernel tends to `0` uniformly on `K₀` as `T → ∞`. -/
theorem tendstoUniformlyOn_integral_newmanDetour_mul_kernel_param
    {R δ B : ℝ} {K₀ : Set ℝ} {H : ℝ → ℂ → ℂ}
    (hR : 0 < R) (hδ : 0 < δ)
    (hcont : ∀ t ∈ K₀, ContinuousOn (fun s ↦ H t (newmanDetour R δ s)) (Icc (-1) 1))
    (hbound : ∀ t ∈ K₀, ∀ s ∈ Icc (-1) 1, ‖H t (newmanDetour R δ s)‖ ≤ B) :
    TendstoUniformlyOn
      (fun T : ℝ ↦ fun t : ℝ ↦
        ∫ s in (-1 : ℝ)..1, deriv (newmanDetour R δ) s *
          (H t (newmanDetour R δ s) * cexp (T * newmanDetour R δ s) *
            (1 + newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) / newmanDetour R δ s))
      (fun _ ↦ 0) atTop K₀ := by
  let ψ : ℝ → ℂ := fun s ↦
    deriv (newmanDetour R δ) s * (1 + newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) / newmanDetour R δ s
  have hψ_cont : Continuous ψ :=
    (((by rw [funext (deriv_newmanDetour R δ)]; fun_prop :
      Continuous (deriv (newmanDetour R δ))).mul (by fun_prop)).div
        (continuous_newmanDetour R δ) (newmanDetour_ne_zero hR.ne' hδ.ne'))
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hψ_cont.continuousOn
  set C : ℝ := max C₀ 0
  have hI : [[(-1 : ℝ), 1]] = Icc (-1 : ℝ) 1 := uIcc_of_le (by norm_num)
  have hscalar : Tendsto (fun T : ℝ ↦
      (C * B) * ∫ s in (-1 : ℝ)..1, Real.exp (T * (-(δ * (1 - s ^ 2))))) atTop (𝓝 0) := by
    have hdom := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (l := atTop) (μ := volume) (a := -1) (b := 1)
      (F := fun (T : ℝ) s ↦ Real.exp (T * (-(δ * (1 - s ^ 2)))))
      (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
      (.of_forall fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
      ((eventually_ge_atTop 0).mono fun T hT ↦ .of_forall fun s hs ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have hre := newmanDetour_re_nonpos (R := R) hδ.le (hI ▸ uIoc_subset_uIcc hs)
        rw [newmanDetour_re] at hre; exact mul_nonpos_of_nonneg_of_nonpos hT hre)
      intervalIntegrable_const (by
        filter_upwards [Measure.ae_ne volume 1] with s hs1 hs
        rw [uIoc_of_le (by norm_num)] at hs
        have hre := newmanDetour_re_neg (R := R) hδ ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
        rw [newmanDetour_re] at hre
        exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hre))
    simpa using (by simpa using hdom : Tendsto (fun T : ℝ ↦
      ∫ s in (-1 : ℝ)..1, Real.exp (T * (-(δ * (1 - s ^ 2))))) atTop (𝓝 0)).const_mul (C * B)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hscalar.eventually (gt_mem_nhds hε)] with T hT t ht
  rw [dist_zero_left]
  have hrew (s : ℝ) : deriv (newmanDetour R δ) s *
      (H t (newmanDetour R δ s) * cexp (T * newmanDetour R δ s) *
        (1 + newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) / newmanDetour R δ s) =
      ψ s * H t (newmanDetour R δ s) * cexp (T * newmanDetour R δ s) := by simp only [ψ]; ring
  have hint_norm : IntervalIntegrable (fun s : ℝ ↦
      ‖deriv (newmanDetour R δ) s * (H t (newmanDetour R δ s) * cexp (T * newmanDetour R δ s) *
          (1 + newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) / newmanDetour R δ s)‖) volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [hI]
    exact (((hψ_cont.continuousOn.mul (hcont t ht)).mul (by fun_prop : Continuous fun s : ℝ ↦
      cexp (T * newmanDetour R δ s)).continuousOn).congr fun s _ ↦ hrew s).norm
  have hcb_int : IntervalIntegrable (fun s : ℝ ↦
      (C * B) * Real.exp (T * (-(δ * (1 - s ^ 2))))) volume (-1) 1 := (by fun_prop : Continuous
    fun s : ℝ ↦ (C * B) * Real.exp (T * (-(δ * (1 - s ^ 2))))).intervalIntegrable _ _
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans_lt
    ((intervalIntegral.integral_mono_on (by norm_num) hint_norm hcb_int fun s hs ↦ ?_).trans_lt
      (by rwa [intervalIntegral.integral_const_mul]))
  rw [hrew s, norm_mul, norm_mul, Complex.norm_exp, re_ofReal_mul, newmanDetour_re]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul ((hC₀ s hs).trans (le_max_left _ _)) (hbound t ht s hs) (norm_nonneg _)
      (le_max_right _ _)) (Real.exp_pos _).le

/-- Uniform vanishing of the Newman detour integral over a compact set `K ⊆ ℝ` of vertical shifts.
Given `G` continuous on `{newmanDetour R δ s + I * t | s ∈ [-1, 1], t ∈ K}`, the detour integral
tends to `0` uniformly for `t ∈ K` as `T → ∞`. -/
theorem tendstoUniformlyOn_integral_newmanDetour_mul_kernel
    {G : ℂ → ℂ} {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) {K : Set ℝ} (hK : IsCompact K)
    (hG : ContinuousOn G ((fun p : ℝ × ℝ ↦ newmanDetour R δ p.1 + I * (p.2 : ℂ)) ''
      (Icc (-1 : ℝ) 1 ×ˢ K))) :
    TendstoUniformlyOn
      (fun (T : ℝ) (t : ℝ) ↦ ∫ s in (-1 : ℝ)..1,
        deriv (newmanDetour R δ) s *
          (G (newmanDetour R δ s + I * t) * cexp (T * newmanDetour R δ s) *
            (1 + newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) / newmanDetour R δ s))
      (fun _ ↦ (0 : ℂ)) atTop K := by
  have hG_comp : ContinuousOn (fun p : ℝ × ℝ ↦ G (newmanDetour R δ p.2 + I * (p.1 : ℂ)))
      (K ×ˢ Icc (-1 : ℝ) 1) :=
    hG.comp (((continuous_newmanDetour R δ).comp continuous_snd).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).continuousOn
      fun p hp ↦ ⟨(p.2, p.1), ⟨hp.2, hp.1⟩, rfl⟩
  obtain ⟨B, _, hB⟩ := exists_nonneg_bound_on_prod_Icc hK
    (φ := fun t s ↦ G (newmanDetour R δ s + I * t)) hG_comp
  exact tendstoUniformlyOn_integral_newmanDetour_mul_kernel_param (H := fun t z ↦ G (z + I * t))
    hR hδ (fun t ht ↦ hG_comp.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs ↦ Set.mk_mem_prod ht hs) hB

/-- **Uniform-on-compacts Newman Tauberian theorem for parameterized bounded Laplace transforms.**
If `f t` is uniformly bounded by `M` on `[0, ∞)`, its Laplace transform agrees with `G t` on
`Re z > 0`, and for every radius `R > 0` there is a single open convex set `U` containing the
right semicircle and a detour `newmanDetour R δ` on which every `G t` (`t ∈ K₀`) is holomorphic
and uniformly bounded along the detour, then `∫ u in 0..T, f t u → G t 0` uniformly on `K₀`. -/
theorem tendstoUniformlyOn_newmanLaplace_param
    {K₀ : Set ℝ} {f : ℝ → ℝ → ℂ} {G : ℝ → ℂ → ℂ} {M : ℝ}
    (hf_meas : ∀ t ∈ K₀, AEStronglyMeasurable (f t) (volume.restrict (Ici 0)))
    (hf_bound : ∀ t ∈ K₀, ∀ u ∈ Ici (0 : ℝ), ‖f t u‖ ≤ M)
    (hLaplace : ∀ t ∈ K₀, ∀ z : ℂ, 0 < z.re →
      G t z = ∫ u in Ici (0 : ℝ), f t u * cexp (-z * u))
    (hcont : ∀ R : ℝ, 0 < R →
      ∃ δ > 0, ∃ U : Set ℂ, ∃ B ≥ 0,
        IsOpen U ∧ Convex ℝ U ∧
        (∀ θ ∈ Icc (-π / 2) (π / 2), circleMap 0 R θ ∈ U) ∧
        (∀ s ∈ Icc (-1 : ℝ) 1, newmanDetour R δ s ∈ U) ∧
        (∀ t ∈ K₀, DifferentiableOn ℂ (G t) U) ∧
        (∀ t ∈ K₀, ∀ s ∈ Icc (-1 : ℝ) 1, ‖G t (newmanDetour R δ s)‖ ≤ B)) :
    TendstoUniformlyOn
      (fun T : ℝ ↦ fun t : ℝ ↦ ∫ u in (0 : ℝ)..T, f t u)
      (fun t : ℝ ↦ G t 0) atTop K₀ := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases K₀.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact Eventually.of_forall fun _ _ h ↦ h.elim
  have hM : 0 ≤ M := (norm_nonneg (f t₀ 0)).trans (hf_bound t₀ ht₀ 0 Set.self_mem_Ici)
  set R : ℝ := 4 * (M + 1) / ε
  have hR : 0 < R := by positivity
  obtain ⟨δ, hδ, U, B, _, hU, hconv, hcirc, hdet, hG, hGB⟩ := hcont R hR
  have hdet_unif := tendstoUniformlyOn_integral_newmanDetour_mul_kernel_param hR hδ
    (fun t ht ↦ (hG t ht).continuousOn.comp (continuous_newmanDetour R δ).continuousOn
      (fun s hs ↦ hdet s hs)) hGB
  have h2π_pos : 0 < 2 * π := by positivity
  have h2πI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  filter_upwards [eventually_ge_atTop (0 : ℝ),
      (Metric.tendstoUniformlyOn_iff.mp hdet_unif) (2 * π * (ε / 4)) (by positivity)]
    with T hT hDT t ht
  rw [dist_eq_norm]
  have hid := integral_right_semicircle_add_integral_newmanDetour_mul_kernel
    (f := f t) (G := G t) (T := T) hR hδ hU hconv (hG t ht) hcirc hdet
  have hR' := norm_integral_right_semicircle_mul_kernel_le
    (hf_meas t ht) (hf_bound t ht) (hLaplace t ht) hR hT
  have hL' := norm_integral_left_semicircle_mul_kernel_le
    (f := f t) (fun u hu ↦ hf_bound t ht u hu.1) hR hT
  have hnorm_det : ‖(∫ s in (-1 : ℝ)..1, deriv (newmanDetour R δ) s *
      (G t (newmanDetour R δ s) * cexp (T * newmanDetour R δ s) *
        (1 + newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) / newmanDetour R δ s)) /
      (2 * π * I)‖ < ε / 4 := by
    have hD := hDT t ht; rw [dist_zero_left] at hD
    rw [norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, div_lt_iff₀ h2π_pos]; linarith
  have hstep : ‖G t 0 - ∫ u in (0 : ℝ)..T, f t u‖ ≤ 2 * M / R +
      ‖(∫ s in (-1 : ℝ)..1, deriv (newmanDetour R δ) s *
        (G t (newmanDetour R δ s) * cexp (T * newmanDetour R δ s) *
          (1 + newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) / newmanDetour R δ s)) /
        (2 * π * I)‖ := by
    rw [← mul_div_cancel_left₀ (G t 0 - ∫ u in (0 : ℝ)..T, f t u) h2πI,
      eq_sub_of_add_eq hid.symm, sub_div, add_div]
    exact (norm_sub_le_of_le (norm_add_le _ _) le_rfl).trans (by
      linarith [show 2 * M / R = M / R + M / R by ring])
  have hMR : 2 * M / R ≤ ε / 2 := by rw [div_le_iff₀ hR]; simp only [R]; field_simp; nlinarith
  linarith

/-- **Uniform Newman Tauberian theorem on compact vertical shifts.** Let `f : ℝ → ℂ` be measurable
and bounded by `M` on `[0, ∞)`, and let `G` be holomorphic on an open set `Ω` containing the
closed half-plane `{z | 0 ≤ z.re}` and equal to the Laplace transform
`∫ u in Ici 0, f u * exp (-z u)` on `{z | 0 < z.re}`. Then for every compact set `K ⊆ ℝ`,
`∫ u in 0..T, f u * exp (-I * t * u) → G (I * t)` as `T → ∞`, **uniformly for `t ∈ K`**. -/
theorem tendstoUniformlyOn_newmanLaplace_integral
    {f : ℝ → ℂ} {G : ℂ → ℂ} {M : ℝ} {Ω : Set ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hbound : ∀ u ∈ Ici (0 : ℝ), ‖f u‖ ≤ M)
    (hΩ : IsOpen Ω) (hcover : {z : ℂ | 0 ≤ z.re} ⊆ Ω)
    (hG : DifferentiableOn ℂ G Ω)
    (hLaplace : ∀ z : ℂ, 0 < z.re → G z = ∫ u in Ici (0 : ℝ), f u * cexp (-z * u))
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (T : ℝ) (t : ℝ) ↦ ∫ u in (0 : ℝ)..T, f u * cexp (-(I * (t : ℂ) * (u : ℂ))))
      (fun t : ℝ ↦ G (I * t)) atTop K := by
  let fsh : ℝ → ℝ → ℂ := fun t u ↦ f u * cexp (-(I * (t : ℂ) * (u : ℂ)))
  let Gsh : ℝ → ℂ → ℂ := fun t z ↦ G (z + I * t)
  refine (tendstoUniformlyOn_newmanLaplace_param (M := M) (f := fsh) (G := Gsh)
    (fun t _ ↦ hf.mul ((by fun_prop : Continuous fun u : ℝ ↦
      cexp (-(I * (t : ℂ) * (u : ℂ)))).aestronglyMeasurable))
    (fun t _ u hu ↦ by
      rw [show fsh t u = f u * cexp (-(I * (t : ℂ) * (u : ℂ))) from rfl, norm_mul,
        Complex.norm_exp, show (-(I * (t : ℂ) * (u : ℂ))).re = 0 by simp, Real.exp_zero, mul_one]
      exact hbound u hu)
    (fun t _ z hz ↦ by
      rw [show Gsh t z = G (z + I * t) from rfl, hLaplace (z + I * t) (by simpa using hz)]
      refine setIntegral_congr_fun measurableSet_Ici fun u _ ↦ ?_
      simp only [fsh, mul_assoc, ← Complex.exp_add]; congr 2; ring)
    fun R hR ↦ ?_).congr_right fun t _ ↦ by simp [Gsh]
  obtain ⟨δ, hδ, U, hU, hconv, hcirc, hdet, hU_sub, _⟩ :=
    exists_uniform_detour_strip hΩ hcover hK hR 1 one_pos
  obtain ⟨B, hB0, hB⟩ := exists_nonneg_bound_on_prod_Icc hK (φ := fun t s ↦
      G (newmanDetour R δ s + I * t)) (hG.continuousOn.comp
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ newmanDetour R δ p.2 + I * p.1).continuousOn
    fun p hp ↦ hU_sub p.1 hp.1 _ (hdet p.2 hp.2))
  exact ⟨δ, hδ, U, B, hB0, hU, hconv, hcirc, hdet,
    fun t ht ↦ hG.comp (differentiable_id.add_const (I * (t : ℂ))).differentiableOn (hU_sub t ht),
    hB⟩

/-- Uniform convex detour domain and uniform bound for a shifted function
`G t z = F (z + 1 + I * t) + stepCorrection a (z + I * t)` over a compact `K₀ ⊆ ℝ`. -/
theorem exists_uniform_newmanDetour_shift
    {a : ℕ → ℂ} {M : ℝ} (hbound : ∀ n, 1 ≤ n → ‖a n‖ ≤ M)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hcover : {s : ℂ | 1 ≤ s.re} ⊆ Ω)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F Ω)
    {K₀ : Set ℝ} (hK : IsCompact K₀) {R : ℝ} (hR : 0 < R) :
    ∃ δ > 0, ∃ U : Set ℂ, ∃ B ≥ 0,
      IsOpen U ∧ Convex ℝ U ∧
      (∀ θ ∈ Icc (-π / 2) (π / 2), circleMap 0 R θ ∈ U) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, newmanDetour R δ s ∈ U) ∧
      (∀ t ∈ K₀, DifferentiableOn ℂ
        (fun z ↦ F (z + 1 + I * t) + stepCorrection a (z + I * t)) U) ∧
      (∀ t ∈ K₀, ∀ s ∈ Icc (-1 : ℝ) 1,
        ‖F (newmanDetour R δ s + 1 + I * t) +
          stepCorrection a (newmanDetour R δ s + I * t)‖ ≤ B) := by
  let Ω₀ : Set ℂ := (fun z : ℂ ↦ z + 1) ⁻¹' Ω
  obtain ⟨δ, hδ, U, hU, hconv, hcirc, hdet, hU_sub, hU_re⟩ := exists_uniform_detour_strip
    (hΩ.preimage (continuous_id.add continuous_const))
    (fun w (hw : 0 ≤ w.re) ↦ hcover (show 1 ≤ (w + 1).re by simpa using hw))
    hK hR (1 / 2) (by norm_num)
  have hU_shift_Ω : ∀ t ∈ K₀, ∀ z ∈ U, z + 1 + I * t ∈ Ω := fun t ht z hz ↦ by
    simpa [Ω₀, add_right_comm] using hU_sub t ht z hz
  have hU_step : ∀ t ∈ K₀, ∀ z ∈ U, -1 < (z + I * t).re := fun _ _ z hz ↦ by
    have hz1 := hU_re z hz
    simp only [add_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self, add_zero]
    linarith
  obtain ⟨B, hB0, hB⟩ := exists_nonneg_bound_on_prod_Icc hK (φ := fun t s ↦
      F (newmanDetour R δ s + 1 + I * t) + stepCorrection a (newmanDetour R δ s + I * t))
    ((hF.continuousOn.comp
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ newmanDetour R δ p.2 + 1 + I * p.1).continuousOn
      (fun (p : ℝ × ℝ) (hp : p ∈ K₀ ×ˢ Icc (-1 : ℝ) 1) ↦
        hU_shift_Ω p.1 hp.1 _ (hdet p.2 hp.2))).add
      ((differentiableOn_stepCorrection hbound).continuousOn.comp
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ newmanDetour R δ p.2 + I * p.1).continuousOn
        (fun (p : ℝ × ℝ) (hp : p ∈ K₀ ×ˢ Icc (-1 : ℝ) 1) ↦
          hU_step p.1 hp.1 _ (hdet p.2 hp.2))))
  refine ⟨δ, hδ, U, B, hB0, hU, hconv, hcirc, hdet, fun t ht ↦ ?_, hB⟩
  exact (hF.comp ((differentiable_id.add_const 1).add_const (I * t)).differentiableOn
    (hU_shift_Ω t ht)).add ((differentiableOn_stepCorrection hbound).comp
    (differentiable_id.add_const (I * t)).differentiableOn (hU_step t ht))

private lemma tendstoUniformlyOn_stepCorrection_partialSum
    {a : ℕ → ℂ} {M : ℝ} (hbound : ∀ n, 1 ≤ n → ‖a n‖ ≤ M)
    {K₀ : Set ℝ} (hK : IsCompact K₀) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun t : ℝ ↦ ∑ n ∈ Finset.range (N + 1), stepCorrectionTerm a n (I * t))
      (fun t : ℝ ↦ stepCorrection a (I * t)) atTop K₀ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbound 1 le_rfl)
  obtain ⟨T₀, _, hT₀⟩ := exists_abs_le_of_isCompact hK
  let u : ℕ → ℝ := fun n ↦ M * (T₀ + 1) * (n : ℝ) ^ (-2 : ℝ)
  have hu_summable : Summable u :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).mul_left _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [((tendsto_sum_nat_add u).comp (tendsto_add_atTop_nat 1)).eventually
    (gt_mem_nhds hε)] with N hN t ht
  rw [dist_eq_norm]
  have hs_t : Summable (fun n : ℕ ↦ stepCorrectionTerm a n (I * t)) :=
    (hasSum_stepCorrection hbound (by simp : (-1 : ℝ) < (I * (t : ℂ)).re)).summable
  rw [stepCorrection_def, sub_eq_of_eq_add' (hs_t.sum_add_tsum_nat_add (N + 1)).symm]
  refine (norm_tsum_le_tsum_norm (hs_t.norm.comp_injective (add_left_injective (N + 1)))).trans_lt
    ((Summable.tsum_le_tsum (fun k ↦ ?_) (hs_t.norm.comp_injective (add_left_injective (N + 1)))
      ((summable_nat_add_iff (N + 1)).mpr hu_summable)).trans_lt hN)
  have h1 := norm_stepCorrectionTerm_le a (k + (N + 1)) (by simp : -2 ≤ (I * (t : ℂ)).re)
  rw [show (I * (t : ℂ)).re = 0 by simp, neg_zero, zero_sub] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul (hbound _ (by omega))
    ((norm_add_le _ _).trans (by
      simp [Complex.norm_real, Real.norm_eq_abs]; linarith [hT₀ t ht]))
    (norm_nonneg _) hM) (by positivity))

/-- Transfer uniform convergence of the truncated step-function integral along `T → ∞` to uniform
convergence of the Dirichlet partial sums along `N → ∞` by setting `T = log (N + 1)` and
subtracting the step correction. -/
theorem tendstoUniformlyOn_dirichlet_of_tendstoUniformlyOn_stepIntegral
    {a : ℕ → ℂ} {M : ℝ} (hbound : ∀ n, 1 ≤ n → ‖a n‖ ≤ M)
    {K₀ : Set ℝ} (hK : IsCompact K₀) {L : ℝ → ℂ}
    (hstep : TendstoUniformlyOn
      (fun T : ℝ ↦ fun t : ℝ ↦ ∫ u in (0 : ℝ)..T, a ⌊Real.exp u⌋₊ * cexp (-(I * t) * u))
      (fun t : ℝ ↦ L t + stepCorrection a (I * t)) atTop K₀) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ (1 + I * t))
      L atTop K₀ := by
  have hlog : TendstoUniformlyOn
      (fun N : ℕ ↦ fun t : ℝ ↦
        ∫ u in (0 : ℝ)..Real.log (N + 1), a ⌊Real.exp u⌋₊ * cexp (-(I * t) * u))
      (fun t : ℝ ↦ L t + stepCorrection a (I * t)) atTop K₀ :=
    fun U hU ↦ (Real.tendsto_log_natCast_add_atTop 1).eventually (hstep U hU)
  refine ((hlog.sub (tendstoUniformlyOn_stepCorrection_partialSum hbound hK)).congr_right
    fun t _ ↦ by simp).congr (Eventually.of_forall fun N t _ ↦ ?_)
  simp only [Pi.sub_apply, intervalIntegral_floor_exp_mul_cexp_neg_mul_log_succ a N (I * t),
    Finset.sum_add_distrib, add_sub_cancel_right, Finset.range_eq_Ico]
  rw [Finset.sum_eq_sum_Ico_succ_bot N.succ_pos, _root_.LSeries.term_zero, zero_add, zero_add,
    Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]
  exact Finset.sum_congr rfl fun n hn ↦ by
    rw [_root_.LSeries.term_of_ne_zero (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1),
      add_comm]

/-- **Uniform ordered boundary convergence of bounded Dirichlet series on `1 + I * K`.**
Let `a : ℕ → ℂ` satisfy `‖a n‖ ≤ M` for all `n ≥ 1`, and let `F` be holomorphic on an open set `Ω`
containing `{s | 1 ≤ s.re}` with `LSeriesHasSum a s (F s)` for `1 < s.re`. Then for every compact
subset `K ⊆ ℝ`,
`∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ (1 + I * t) → F (1 + I * t)`
as `N → ∞`, **uniformly for `t ∈ K`**. -/
theorem tendstoUniformlyOn_boundedDirichlet_ordered_one_add_mul_I
    {M : ℝ} {a : ℕ → ℂ} {F : ℂ → ℂ} (hbound : ∀ n, 1 ≤ n → ‖a n‖ ≤ M)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hcover : {s : ℂ | 1 ≤ s.re} ⊆ Ω)
    (hF : DifferentiableOn ℂ F Ω)
    (hseries : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (F s))
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦ ∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ (1 + I * t))
      (fun t : ℝ ↦ F (1 + I * t)) atTop K := by
  let f : ℝ → ℝ → ℂ := fun t u ↦ a ⌊Real.exp u⌋₊ * cexp (-(I * t) * u)
  let G : ℝ → ℂ → ℂ := fun t z ↦ F (z + 1 + I * t) + stepCorrection a (z + I * t)
  refine tendstoUniformlyOn_dirichlet_of_tendstoUniformlyOn_stepIntegral hbound hK
    ((tendstoUniformlyOn_newmanLaplace_param (M := M) (f := f) (G := G)
      (fun t _ ↦ ((measurable_from_nat.comp Real.measurable_exp.nat_floor).aestronglyMeasurable).mul
        (by fun_prop : Continuous fun u : ℝ ↦ cexp (-(I * t) * u)).aestronglyMeasurable)
      (fun t _ u hu ↦ by
        have hexp : ‖cexp (-(I * t) * u)‖ = 1 := by rw [Complex.norm_exp]; simp
        rw [show f t u = a ⌊Real.exp u⌋₊ * cexp (-(I * t) * u) from rfl, norm_mul, hexp, mul_one]
        exact hbound _ (Nat.le_floor (by simpa using Real.one_le_exp (mem_Ici.mp hu))))
      (fun t _ z hz ↦ by
        have hrew (u : ℝ) : f t u * cexp (-z * u) = a ⌊Real.exp u⌋₊ * cexp (-(z + I * t) * u) := by
          simp only [f, mul_assoc, ← Complex.exp_add]; congr 2; ring
        simp_rw [hrew]
        rw [integral_floor_exp_mul_cexp_neg_mul hbound (by simpa using hz),
          show z + I * t + 1 = z + 1 + I * t by ring,
          (hseries (z + 1 + I * t) (by simpa using hz)).LSeries_eq])
      fun _ hR ↦ exists_uniform_newmanDetour_shift hbound hΩ hcover hF hK hR).congr_right
      fun t _ ↦ by simp [G])

/-- **Locally uniform ordered boundary convergence on `1 + I * ℝ`** for a bounded Dirichlet series
whose sum extends holomorphically across `{s | 1 ≤ s.re}`. -/
theorem tendstoLocallyUniformlyOn_boundedDirichlet_ordered_one_add_mul_I
    {M : ℝ} {a : ℕ → ℂ} {F : ℂ → ℂ} (hbound : ∀ n, 1 ≤ n → ‖a n‖ ≤ M)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hcover : {s : ℂ | 1 ≤ s.re} ⊆ Ω)
    (hF : DifferentiableOn ℂ F Ω)
    (hseries : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (F s)) :
    TendstoLocallyUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦ ∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ (1 + I * t))
      (fun t : ℝ ↦ F (1 + I * t)) atTop Set.univ :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr fun _ _ hK ↦
    tendstoUniformlyOn_boundedDirichlet_ordered_one_add_mul_I hbound hΩ hcover hF hseries hK

/-- **Pointwise analyticity version of uniform ordered boundary convergence on `1 + I * K`**:
if `F` sums `LSeries a` on `1 < s.re` and is analytic at every point of `s.re = 1`, then the
ordered partial sums converge uniformly on every compact `K ⊆ ℝ`. -/
theorem tendstoUniformlyOn_boundedDirichlet_ordered_one_add_mul_I_of_analyticAt
    {M : ℝ} {a : ℕ → ℂ} {F : ℂ → ℂ} (hbound : ∀ n, 1 ≤ n → ‖a n‖ ≤ M)
    (hF : ∀ s : ℂ, s.re = 1 → AnalyticAt ℂ F s)
    (hseries : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (F s))
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦ ∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ (1 + I * t))
      (fun t : ℝ ↦ F (1 + I * t)) atTop K := by
  have habs : _root_.LSeries.abscissaOfAbsConv a ≤ (1 : ℝ) :=
    _root_.LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      (hseries y (by simpa using hy)).LSeriesSummable
  obtain ⟨Ω, hΩ, hcover, hFΩ⟩ := (TauCeti.exists_isOpen_differentiableOn_iff_analyticAt
    (((LSeries_differentiableOn a).mono (s := {s | (1 : ℝ) < s.re}) fun _ hs ↦
      habs.trans_lt (EReal.coe_lt_coe_iff.mpr hs)).congr fun s hs ↦
        (hseries s hs).LSeries_eq.symm)).mpr hF
  exact tendstoUniformlyOn_boundedDirichlet_ordered_one_add_mul_I hbound hΩ hcover hFΩ hseries hK

end PaperLib.LSeries

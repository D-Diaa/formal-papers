module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited

/-!
# Finite-Spectrum Exponential Sum Theorem for Bounded Continuous Functions

This module proves the one-dimensional finite-spectrum distributional characterization of finite
exponential sums on `ℝ`: if `g : ℝ → ℂ` is continuous, uniformly bounded, and orthogonal to every
Schwartz test function `w ∈ 𝓢(ℝ, ℂ)` whose Fourier transform is compactly supported and disjoint
from a finite set `F : Finset ℝ`, then `g` is a linear combination of the characters
`x ↦ Real.fourierChar (-(lam * x))` for `lam ∈ F`.

## Main declarations

* `MeasureTheory.eq_zero_of_integral_schwartz_eq_zero`: empty-spectrum uniqueness for bounded
  continuous functions orthogonal to all `w = 𝓕⁻ η` with compactly supported `η ∈ 𝓢(ℝ, ℂ)`.
* `MeasureTheory.forall_add_eq_of_integral_schwartz_eq_zero_singleton_zero`,
  `MeasureTheory.exists_const_of_integral_schwartz_eq_zero_singleton_zero`: singleton-`{0}`
  spectrum translation invariance and constancy via `dslope Complex.exp 0` cutoffs.
* `MeasureTheory.exists_eq_sum_fourierChar_of_integral_schwartz_eq_zero`: finite-spectrum
  exponential sum theorem.
* `MeasureTheory.exists_eq_sum_fourierChar_singleton_zero_witness`,
  `MeasureTheory.not_forall_integral_schwartz_eq_zero_of_exp_decay`: positive and negative
  witnesses.
-/

@[expose] public section
noncomputable section

open Complex Filter Metric Set
open scoped ContDiff Convolution FourierTransform LineDeriv SchwartzMap Topology

namespace MeasureTheory

/-! ### 1. Empty-Spectrum Uniqueness (`eq_zero_of_integral_schwartz_eq_zero`) -/

section EmptySpectrum

private def realScaleCLE (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)

private lemma realScaleCLE_apply (c : ℝ) (hc : c ≠ 0) (x : ℝ) :
    realScaleCLE c hc x = c * x := by simp [realScaleCLE, smul_eq_mul]

private def unitBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private def unitBumpSchwartz : 𝓢(ℝ, ℂ) :=
  (unitBump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp unitBump.contDiff)

private lemma unitBumpSchwartz_hasCompactSupport :
    HasCompactSupport (unitBumpSchwartz : ℝ → ℂ) :=
  unitBump.hasCompactSupport.comp_left Complex.ofReal_zero

private lemma unitBumpSchwartz_zero : unitBumpSchwartz 0 = 1 := by
  have h0 : unitBump 0 = 1 :=
    unitBump.one_of_mem_closedBall (mem_closedBall_self unitBump.rIn_pos.le)
  change (unitBump 0 : ℂ) = 1; simp [h0]

private lemma norm_unitBumpSchwartz_le (x : ℝ) : ‖unitBumpSchwartz x‖ ≤ 1 := by
  change ‖(unitBump x : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg unitBump.nonneg]; exact unitBump.le_one

private lemma support_unitBumpSchwartz_subset :
    Function.support (unitBumpSchwartz : ℝ → ℂ) ⊆ Metric.ball (0 : ℝ) 2 := by
  intro x hx
  have hne : unitBump x ≠ 0 := fun h0 ↦ hx (by change (unitBump x : ℂ) = 0; simp [h0])
  change x ∈ Function.support (unitBump : ℝ → ℝ) at hne; rwa [unitBump.support_eq] at hne

private lemma unitBumpSchwartz_eq_one_of_mem_closedBall {x : ℝ}
    (hx : x ∈ Metric.closedBall (0 : ℝ) 1) : unitBumpSchwartz x = 1 := by
  have h1 : unitBump x = 1 := unitBump.one_of_mem_closedBall (by simpa [unitBump] using hx)
  change (unitBump x : ℂ) = 1; simp [h1]

private lemma integrable_mul_schwartz_of_bounded {f : ℝ → ℂ} (hf_cont : Continuous f)
    {M : ℝ} (hM : ∀ y : ℝ, ‖f y‖ ≤ M) (w : 𝓢(ℝ, ℂ)) :
    Integrable (fun y : ℝ ↦ f y * w y) volume :=
  (w.integrable.norm.const_mul M).mono' (hf_cont.mul w.continuous).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _))

private lemma integral_fourierInv_unitBumpSchwartz :
    ∫ u : ℝ, (𝓕⁻ unitBumpSchwartz : 𝓢(ℝ, ℂ)) u = 1 := by
  let k : 𝓢(ℝ, ℂ) := 𝓕⁻ unitBumpSchwartz
  have h0 : ∫ u : ℝ, k u = 𝓕 (k : ℝ → ℂ) 0 := by rw [Real.fourier_eq]; simp
  rw [h0, ← SchwartzMap.fourier_coe]
  change (𝓕 (𝓕⁻ unitBumpSchwartz) : 𝓢(ℝ, ℂ)) 0 = 1
  rw [FourierTransform.fourier_fourierInv_eq, unitBumpSchwartz_zero]

private lemma fourierInv_scale_unitBumpSchwartz {N : ℝ} (hN : 0 < N) (t : ℝ) :
    (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (realScaleCLE N⁻¹ (inv_ne_zero hN.ne')) unitBumpSchwartz) : 𝓢(ℝ, ℂ)) t =
      (N : ℂ) * (𝓕⁻ unitBumpSchwartz : 𝓢(ℝ, ℂ)) (N * t) := by
  let χN : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (realScaleCLE N⁻¹ (inv_ne_zero hN.ne')) unitBumpSchwartz
  change (𝓕⁻ χN : 𝓢(ℝ, ℂ)) t = _
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq, Real.fourierInv_eq]
  have hcoe : (fun ξ : ℝ ↦ 𝐞 (inner ℝ ξ t) • χN ξ) =
      fun ξ : ℝ ↦ (fun s : ℝ ↦ 𝐞 (inner ℝ s (N * t)) • unitBumpSchwartz s) (N⁻¹ * ξ) := by
    ext ξ; dsimp only
    have hcomp : χN ξ = unitBumpSchwartz (N⁻¹ * ξ) := by
      simp [χN, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, realScaleCLE_apply]
    rw [hcomp, Real.inner_apply, Real.inner_apply]; congr 2; field_simp [hN.ne']
  rw [hcoe, Measure.integral_comp_mul_left
    (fun s : ℝ ↦ 𝐞 (inner ℝ s (N * t)) • unitBumpSchwartz s) N⁻¹,
    abs_inv, abs_of_pos (inv_pos.mpr hN), inv_inv, Complex.real_smul]

private lemma integral_norm_comp_sub_le (gC : 𝓢(ℝ, ℂ)) (d : ℝ) :
    ∫ y : ℝ, ‖gC (y - d) - gC y‖ ≤ 2 * ∫ y : ℝ, ‖gC y‖ := by
  have hint_sub : Integrable (fun y : ℝ ↦ ‖gC (y - d)‖ + ‖gC y‖) volume :=
    (gC.integrable.norm.comp_sub_right d).add gC.integrable.norm
  have hint_lhs : Integrable (fun y : ℝ ↦ ‖gC (y - d) - gC y‖) volume :=
    hint_sub.mono' ((gC.continuous.comp (continuous_id.sub continuous_const)).sub
      gC.continuous).norm.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le _ _)
  calc ∫ y : ℝ, ‖gC (y - d) - gC y‖
      ≤ ∫ y : ℝ, (‖gC (y - d)‖ + ‖gC y‖) := integral_mono hint_lhs hint_sub fun y ↦ norm_sub_le _ _
    _ = 2 * ∫ y : ℝ, ‖gC y‖ := by
        rw [integral_add (gC.integrable.norm.comp_sub_right d) gC.integrable.norm,
          integral_sub_right_eq_self (fun y : ℝ ↦ ‖gC y‖) d, two_mul]

private lemma integrable_prod_norm_mul_norm_sub (k gC : 𝓢(ℝ, ℂ)) (c : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ ‖k p.2‖ * ‖gC (p.1 - c * p.2) - gC p.1‖)
      (volume.prod volume) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ ‖k p.2‖ * ‖gC (p.1 - c * p.2) - gC p.1‖
  have hcont : Continuous F := (k.continuous.comp continuous_snd).norm.mul
    ((gC.continuous.comp (continuous_fst.sub (continuous_const.mul continuous_snd))).sub
      (gC.continuous.comp continuous_fst)).norm
  refine (integrable_prod_iff' hcont.aestronglyMeasurable).2 ⟨ae_of_all _ fun u ↦ ?_, ?_⟩
  · have hmeas_y : AEStronglyMeasurable (fun y : ℝ ↦ F (y, u)) volume := by
      dsimp only [F]
      exact (continuous_const.mul ((gC.continuous.comp (continuous_id.sub continuous_const)).sub
        gC.continuous).norm).aestronglyMeasurable
    refine (((gC.integrable.norm.comp_sub_right (c * u)).add gC.integrable.norm).const_mul
      ‖k u‖).mono' hmeas_y (ae_of_all _ fun y ↦ ?_)
    dsimp only [F]; rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
  · refine (k.integrable.norm.mul_const (2 * ∫ y : ℝ, ‖gC y‖)).mono'
      hcont.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    have hF_eq : (∫ y : ℝ, ‖F (y, u)‖) = ∫ y : ℝ, F (y, u) :=
      integral_congr_ae (ae_of_all _ fun y ↦ Real.norm_of_nonneg (by positivity))
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hF_eq]
    change (∫ y : ℝ, ‖k u‖ * ‖gC (y - c * u) - gC y‖) ≤ ‖k u‖ * (2 * ∫ y : ℝ, ‖gC y‖)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_norm_comp_sub_le gC (c * u)) (norm_nonneg _)

private lemma tendsto_integral_norm_comp_sub_zero (gC : 𝓢(ℝ, ℂ))
    (hgC_supp : HasCompactSupport (gC : ℝ → ℂ)) (u : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ y : ℝ, ‖gC (y - ((n : ℝ) + 1)⁻¹ * u) - gC y‖) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hgC_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := SchwartzMap.seminorm ℝ 0 0 gC
  let bound : ℝ → ℝ := (Set.Icc (-(R + |u|)) (R + |u|)).indicator (fun _ ↦ 2 * M)
  have h_dom : ∀ n : ℕ, ∀ᵐ y ∂volume,
      ‖‖gC (y - ((n : ℝ) + 1)⁻¹ * u) - gC y‖‖ ≤ bound y := fun n ↦ ae_of_all _ fun y ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hstep_le : |((n : ℝ) + 1)⁻¹ * u| ≤ |u| := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_left (abs_nonneg u) (inv_le_one_of_one_le₀ (by linarith))
    by_cases hy : y ∈ Set.Icc (-(R + |u|)) (R + |u|)
    · dsimp only [bound]; rw [Set.indicator_of_mem hy]
      exact (norm_sub_le _ _).trans (by
        linarith [show ‖gC (y - ((n : ℝ) + 1)⁻¹ * u)‖ ≤ M from by
          simpa [M] using gC.norm_le_seminorm ℝ _,
          show ‖gC y‖ ≤ M from by simpa [M] using gC.norm_le_seminorm ℝ y])
    · dsimp only [bound]; rw [Set.indicator_of_notMem hy]
      have hy_abs : R + |u| < |y| := lt_of_not_ge fun hle ↦ hy (abs_le.mp hle)
      have h1 : gC y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have := hR hm; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
        linarith [abs_nonneg u]
      have h2 : gC (y - ((n : ℝ) + 1)⁻¹ * u) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have := hR hm; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
        have htri : |y| ≤ |y - ((n : ℝ) + 1)⁻¹ * u| + |((n : ℝ) + 1)⁻¹ * u| := by
          simpa [sub_add_cancel] using abs_add_le (y - ((n : ℝ) + 1)⁻¹ * u) (((n : ℝ) + 1)⁻¹ * u)
        linarith
      simp [h1, h2]
  have hlim := tendsto_integral_of_dominated_convergence bound
    (fun n ↦ ((gC.continuous.comp (continuous_id.sub continuous_const)).sub
      gC.continuous).norm.aestronglyMeasurable)
    ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)))
    h_dom (ae_of_all _ fun y ↦ by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa [sub_self] using (((gC.continuous.tendsto y).comp (by
        simpa using tendsto_const_nhds.sub (hinv.mul_const u))).sub
        (tendsto_const_nhds (x := gC y))).norm)
  rwa [integral_zero] at hlim

private lemma tendsto_approx_identity_L1 (gC : 𝓢(ℝ, ℂ))
    (hgC_supp : HasCompactSupport (gC : ℝ → ℂ)) :
    let approx : ℕ → 𝓢(ℝ, ℂ) := fun n ↦
      let N : ℝ := (n : ℝ) + 1
      let χN : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (realScaleCLE N⁻¹ (inv_ne_zero (by positivity))) unitBumpSchwartz
      SchwartzMap.convolution (.mul ℂ ℂ) (𝓕⁻ χN) gC
    Tendsto (fun n : ℕ ↦ ∫ y : ℝ, ‖(approx n) y - gC y‖) atTop (𝓝 0) := by
  intro approx; let k : 𝓢(ℝ, ℂ) := 𝓕⁻ unitBumpSchwartz
  have h_approx_apply : ∀ n : ℕ, ∀ y : ℝ,
      (approx n) y = ∫ u : ℝ, k u * gC (y - ((n : ℝ) + 1)⁻¹ * u) := fun n y ↦ by
    have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp only [approx]; rw [SchwartzMap.convolution_apply]
    simp only [convolution_def, ContinuousLinearMap.mul_apply']
    have hsub : (fun t : ℝ ↦ ((𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (realScaleCLE ((n : ℝ) + 1)⁻¹ (inv_ne_zero hN.ne')) unitBumpSchwartz) : 𝓢(ℝ, ℂ)) t) *
        gC (y - t)) = fun t : ℝ ↦ (((n : ℝ) + 1 : ℝ) : ℂ) *
          (k (((n : ℝ) + 1) * t) * gC (y - ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) * t))) := by
      ext t; rw [fourierInv_scale_unitBumpSchwartz hN t, inv_mul_cancel_left₀ hN.ne', mul_assoc]
    rw [hsub, integral_const_mul, Measure.integral_comp_mul_left
      (fun u : ℝ ↦ k u * gC (y - ((n : ℝ) + 1)⁻¹ * u)) ((n : ℝ) + 1),
      abs_inv, abs_of_pos hN, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hN.ne', Complex.ofReal_one, one_mul]
  have h_diff_bound : ∀ n : ℕ, ∫ y : ℝ, ‖(approx n) y - gC y‖ ≤
      ∫ u : ℝ, ‖k u‖ * ∫ y : ℝ, ‖gC (y - ((n : ℝ) + 1)⁻¹ * u) - gC y‖ := fun n ↦ by
    have hpt_le : ∀ y : ℝ, ‖(approx n) y - gC y‖ ≤
        ∫ u : ℝ, ‖k u‖ * ‖gC (y - ((n : ℝ) + 1)⁻¹ * u) - gC y‖ := fun y ↦ by
      rw [h_approx_apply n y]
      have hg_eq : gC y = ∫ u : ℝ, k u * gC y := by
        rw [integral_mul_const, integral_fourierInv_unitBumpSchwartz, one_mul]
      have hsub_int : (∫ u : ℝ, k u * gC (y - ((n : ℝ) + 1)⁻¹ * u)) - gC y =
          ∫ u : ℝ, k u * (gC (y - ((n : ℝ) + 1)⁻¹ * u) - gC y) := by
        conv_lhs => rhs; rw [hg_eq]
        rw [← integral_sub]
        · exact integral_congr_ae (ae_of_all _ fun u ↦ by ring)
        · refine (k.integrable.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 gC)).mono'
            ((k.continuous.mul (gC.continuous.comp
              (continuous_const.sub (continuous_const.mul continuous_id)))).aestronglyMeasurable)
            (ae_of_all _ fun u ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (by simpa using gC.norm_le_seminorm ℝ _) (norm_nonneg _)
        · exact k.integrable.mul_const (gC y)
      rw [hsub_int]; exact (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_mul])
    have h_int_prod := integrable_prod_norm_mul_norm_sub k gC ((n : ℝ) + 1)⁻¹
    calc ∫ y : ℝ, ‖(approx n) y - gC y‖
        ≤ ∫ y : ℝ, ∫ u : ℝ, ‖k u‖ * ‖gC (y - ((n : ℝ) + 1)⁻¹ * u) - gC y‖ :=
          integral_mono (approx n - gC).integrable.norm h_int_prod.integral_prod_left hpt_le
      _ = ∫ u : ℝ, ‖k u‖ * ∫ y : ℝ, ‖gC (y - ((n : ℝ) + 1)⁻¹ * u) - gC y‖ := by
          rw [integral_integral_swap h_int_prod]
          exact integral_congr_ae (ae_of_all _ fun u ↦ integral_const_mul _ _)
  have h_outer_lim : Tendsto
      (fun n : ℕ ↦ ∫ u : ℝ, ‖k u‖ * ∫ y : ℝ, ‖gC (y - ((n : ℝ) + 1)⁻¹ * u) - gC y‖)
      atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence
      (fun u ↦ ‖k u‖ * (2 * ∫ y : ℝ, ‖gC y‖))
      (fun n ↦ by simpa only [integral_const_mul] using
        (integrable_prod_norm_mul_norm_sub k gC
          ((n : ℝ) + 1)⁻¹).integral_prod_right.aestronglyMeasurable)
      (k.integrable.norm.mul_const _)
      (fun n ↦ ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (integral_nonneg fun _ ↦ norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left (integral_norm_comp_sub_le gC _) (norm_nonneg _))
      (ae_of_all _ fun u ↦ by
        simpa using (tendsto_integral_norm_comp_sub_zero gC hgC_supp u).const_mul ‖k u‖)
    rwa [integral_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_outer_lim
    (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) h_diff_bound

/-- **Empty-spectrum uniqueness**: a continuous uniformly bounded function `f : ℝ → ℂ`
orthogonal to every `w = 𝓕⁻ η` with `η : 𝓢(ℝ, ℂ)` compactly supported vanishes identically. -/
theorem eq_zero_of_integral_schwartz_eq_zero
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bdd : ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M)
    (hzero : ∀ η : 𝓢(ℝ, ℂ), HasCompactSupport (η : ℝ → ℂ) →
      ∫ y : ℝ, f y * (𝓕⁻ η : 𝓢(ℝ, ℂ)) y = 0) :
    ∀ x : ℝ, f x = 0 := by
  obtain ⟨M₀, hM₀⟩ := hf_bdd; set M : ℝ := max 0 M₀
  have hM : ∀ x : ℝ, ‖f x‖ ≤ M := fun x ↦ (hM₀ x).trans (le_max_right _ _)
  have hae : f =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hf_cont.locallyIntegrable
      fun φ hφ_smooth hφ_supp ↦ ?_
    have hgC_supp : HasCompactSupport (fun x : ℝ ↦ (φ x : ℂ)) :=
      hφ_supp.comp_left Complex.ofReal_zero
    let gC : 𝓢(ℝ, ℂ) := hgC_supp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ_smooth)
    rw [show (∫ x : ℝ, φ x • f x) = ∫ x : ℝ, f x * gC x from
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [Complex.real_smul, mul_comm]; rfl)]
    let approx : ℕ → 𝓢(ℝ, ℂ) := fun n ↦
      let χN : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (realScaleCLE ((n : ℝ) + 1)⁻¹ (inv_ne_zero (by positivity))) unitBumpSchwartz
      SchwartzMap.convolution (.mul ℂ ℂ) (𝓕⁻ χN) gC
    have h_approx_zero : ∀ n : ℕ, ∫ y : ℝ, f y * (approx n) y = 0 := fun n ↦ by
      let χN : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (realScaleCLE ((n : ℝ) + 1)⁻¹ (inv_ne_zero (by positivity))) unitBumpSchwartz
      let ηn : 𝓢(ℝ, ℂ) := SchwartzMap.pairing (.mul ℂ ℂ) χN (𝓕 gC)
      have hχN_supp : HasCompactSupport (χN : ℝ → ℂ) := by
        simpa [χN, SchwartzMap.compCLMOfContinuousLinearEquiv_apply] using
          unitBumpSchwartz_hasCompactSupport.comp_homeomorph
            (realScaleCLE ((n : ℝ) + 1)⁻¹ (inv_ne_zero (by positivity))).toHomeomorph
      have hwn : approx n = 𝓕⁻ ηn := by
        calc approx n = 𝓕⁻ (𝓕 (approx n)) := (FourierPair.fourierInv_fourier_eq _).symm
          _ = 𝓕⁻ ηn := by
              change 𝓕⁻ (𝓕 (SchwartzMap.convolution (.mul ℂ ℂ) (𝓕⁻ χN) gC)) = _
              rw [SchwartzMap.fourier_convolution, FourierTransform.fourier_fourierInv_eq]
      rw [hwn]; exact hzero ηn hχN_supp.mul_right
    have h_bound_int : ∀ n : ℕ, ‖∫ x : ℝ, f x * gC x‖ ≤ M * ∫ y : ℝ, ‖(approx n) y - gC y‖ :=
      fun n ↦ by
      have hdiff_eq : (∫ x : ℝ, f x * gC x) = ∫ y : ℝ, f y * (gC y - (approx n) y) := by
        have h1 : (∫ x : ℝ, f x * gC x) - (∫ y : ℝ, f y * (approx n) y) =
            ∫ y : ℝ, f y * (gC y - (approx n) y) := by
          rw [← integral_sub (integrable_mul_schwartz_of_bounded hf_cont hM gC)
            (integrable_mul_schwartz_of_bounded hf_cont hM (approx n))]
          exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
        rwa [h_approx_zero n, sub_zero] at h1
      rw [hdiff_eq]
      calc ‖∫ y : ℝ, f y * (gC y - (approx n) y)‖
          ≤ ∫ y : ℝ, ‖f y * (gC y - (approx n) y)‖ := norm_integral_le_integral_norm _
        _ ≤ M * ∫ y : ℝ, ‖(approx n) y - gC y‖ := by
            rw [← integral_const_mul]
            exact integral_mono (integrable_mul_schwartz_of_bounded hf_cont hM (gC - approx n)).norm
              ((approx n - gC).integrable.norm.const_mul M) fun y ↦ by
                rw [norm_mul, norm_sub_rev (gC y)]
                exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
    exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto
      (by simpa using (tendsto_approx_identity_L1 gC hgC_supp).const_mul M)
      (Eventually.of_forall h_bound_int)) (norm_nonneg _))
  exact congrFun ((hf_cont.ae_eq_iff_eq volume continuous_zero).mp hae)

private lemma eq_zero_of_integral_fourier_compactSupport_eq_zero
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bdd : ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M)
    (hzero : ∀ w : 𝓢(ℝ, ℂ), HasCompactSupport (𝓕 (w : ℝ → ℂ)) →
      ∫ y : ℝ, f y * w y = 0) :
    ∀ x : ℝ, f x = 0 := by
  refine eq_zero_of_integral_schwartz_eq_zero hf_cont hf_bdd fun η hη_supp ↦ ?_
  apply hzero (𝓕⁻ η)
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]; exact hη_supp

end EmptySpectrum

/-! ### 2. Singleton-`{0}` Spectrum Constancy -/

section SingletonZeroSpectrum

private lemma fourierInv_exp_mul_sub_one (η σ : 𝓢(ℝ, ℂ)) (a : ℝ)
    (hσ : ∀ ξ : ℝ, σ ξ = ((Real.fourierChar (-a * ξ) : ℂ) - 1) * η ξ) (y : ℝ) :
    (𝓕⁻ σ : 𝓢(ℝ, ℂ)) y = (𝓕⁻ η : 𝓢(ℝ, ℂ)) (y - a) - (𝓕⁻ η : 𝓢(ℝ, ℂ)) y := by
  rw [SchwartzMap.fourierInv_coe σ, SchwartzMap.fourierInv_coe η,
    Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq]
  have hint (z : ℝ) : Integrable (fun ξ : ℝ ↦ 𝐞 (inner ℝ ξ z) • η ξ) volume :=
    η.integrable.norm.mono'
      ((Real.continuous_fourierChar.comp (continuous_inner.comp
        (continuous_id.prodMk continuous_const))).aestronglyMeasurable.smul
        η.continuous.aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ by simp [Circle.norm_smul])
  rw [← integral_sub (hint (y - a)) (hint y)]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hchar : (Real.fourierChar (ξ * (y - a)) : ℂ) =
      (Real.fourierChar (ξ * y) : ℂ) * (Real.fourierChar (-a * ξ) : ℂ) := by
    rw [← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul]; congr 2; ring
  simp only [Circle.smul_def, Real.inner_apply, hσ ξ, hchar]; ring

private lemma norm_deriv_le_seminorm_one (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    ‖deriv (f : ℝ → ℂ) ξ‖ ≤ SchwartzMap.seminorm ℝ 0 1 f := by
  have hle := f.norm_iteratedFDeriv_le_seminorm ℝ 1 ξ
  rw [norm_iteratedFDeriv_one] at hle
  have hd : deriv (f : ℝ → ℂ) ξ = fderiv ℝ (f : ℝ → ℂ) ξ 1 := rfl
  rw [hd]; exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa using hle)

private lemma cutoff_deriv_bound (qS σ : 𝓢(ℝ, ℂ))
    (hσ_eq : ∀ ξ : ℝ, σ ξ = (ξ : ℂ) * qS ξ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let ψδ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (realScaleCLE δ⁻¹ (inv_ne_zero hδ.ne')) unitBumpSchwartz
    ∀ ξ ∈ Metric.closedBall (0 : ℝ) (2 * δ),
      ‖deriv (fun t : ℝ ↦ ψδ t * σ t) ξ‖ ≤
        2 * SchwartzMap.seminorm ℝ 0 1 unitBumpSchwartz * SchwartzMap.seminorm ℝ 0 0 qS +
          SchwartzMap.seminorm ℝ 0 0 qS + 2 * SchwartzMap.seminorm ℝ 0 1 qS := by
  intro ψδ ξ hξ
  set B₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 qS
  set B₁ : ℝ := SchwartzMap.seminorm ℝ 0 1 qS
  set Dψ : ℝ := SchwartzMap.seminorm ℝ 0 1 unitBumpSchwartz
  have hξ_abs : |ξ| ≤ 2 * δ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hξ
  have hξ_le2 : |ξ| ≤ 2 := hξ_abs.trans (by linarith)
  have hd_ψδ : ‖deriv (ψδ : ℝ → ℂ) ξ‖ ≤ δ⁻¹ * Dψ := by
    have hcomp : (ψδ : ℝ → ℂ) = fun t ↦ unitBumpSchwartz (δ⁻¹ * t) := by
      ext t; simp [ψδ, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, realScaleCLE_apply]
    have h1 : deriv (ψδ : ℝ → ℂ) ξ = δ⁻¹ • deriv (unitBumpSchwartz : ℝ → ℂ) (δ⁻¹ * ξ) := by
      rw [hcomp]; exact deriv_comp_mul_left δ⁻¹ (unitBumpSchwartz : ℝ → ℂ) ξ
    rw [h1, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hδ).le]
    exact mul_le_mul_of_nonneg_left (norm_deriv_le_seminorm_one unitBumpSchwartz _) (by positivity)
  have hd_σ : ‖deriv (σ : ℝ → ℂ) ξ‖ ≤ B₀ + 2 * B₁ := by
    have hderiv_σ : deriv (σ : ℝ → ℂ) ξ = (1 : ℂ) * qS ξ + (ξ : ℂ) * deriv (qS : ℝ → ℂ) ξ := by
      rw [show (σ : ℝ → ℂ) = fun t : ℝ ↦ (t : ℂ) * qS t from funext hσ_eq]
      exact (Complex.ofRealCLM.hasDerivAt.mul qS.differentiableAt.hasDerivAt).deriv
    rw [hderiv_σ, one_mul]
    refine (norm_add_le _ _).trans (add_le_add (by simpa [B₀] using qS.norm_le_seminorm ℝ ξ) ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hξ_le2 (norm_deriv_le_seminorm_one qS ξ) (norm_nonneg _) zero_le_two
  have hψδ_le : ‖ψδ ξ‖ ≤ 1 := by
    simpa [ψδ, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, realScaleCLE_apply] using
      norm_unitBumpSchwartz_le (δ⁻¹ * ξ)
  have hσ_le : ‖σ ξ‖ ≤ 2 * δ * B₀ := by
    rw [hσ_eq ξ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hξ_abs (by simpa [B₀] using qS.norm_le_seminorm ℝ ξ)
      (norm_nonneg _) (by positivity)
  have hderiv_r : deriv (fun t : ℝ ↦ ψδ t * σ t) ξ =
      deriv (ψδ : ℝ → ℂ) ξ * σ ξ + ψδ ξ * deriv (σ : ℝ → ℂ) ξ :=
    (ψδ.differentiableAt.hasDerivAt.mul σ.differentiableAt.hasDerivAt).deriv
  calc ‖deriv (fun t : ℝ ↦ ψδ t * σ t) ξ‖
      ≤ ‖deriv (ψδ : ℝ → ℂ) ξ‖ * ‖σ ξ‖ + ‖ψδ ξ‖ * ‖deriv (σ : ℝ → ℂ) ξ‖ := by
        rw [hderiv_r]; exact (norm_add_le _ _).trans (by simp)
    _ ≤ (δ⁻¹ * Dψ) * (2 * δ * B₀) + 1 * (B₀ + 2 * B₁) :=
        add_le_add (mul_le_mul hd_ψδ hσ_le (norm_nonneg _) (by positivity))
          (mul_le_mul hψδ_le hd_σ (norm_nonneg _) zero_le_one)
    _ = 2 * Dψ * B₀ + B₀ + 2 * B₁ := by field_simp [hδ.ne']; ring

private lemma exists_integral_norm_fourierInv_cutoff_le (η : 𝓢(ℝ, ℂ))
    (hη_supp : HasCompactSupport (η : ℝ → ℂ)) (a : ℝ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ r : 𝓢(ℝ, ℂ),
        (∀ ξ ∈ Metric.ball (0 : ℝ) δ, r ξ = ((Real.fourierChar (-a * ξ) : ℂ) - 1) * η ξ) ∧
        HasCompactSupport (r : ℝ → ℂ) ∧
        ∫ y : ℝ, ‖(𝓕⁻ r : 𝓢(ℝ, ℂ)) y‖ ≤ C₀ * δ := by
  let α : ℂ := -2 * (Real.pi : ℂ) * (a : ℂ) * Complex.I
  have hdslope_contDiff : ContDiff ℝ ∞ (dslope Complex.exp 0) :=
    (AnalyticOnNhd.dslope (fun _ _ ↦ analyticAt_cexp) 0).contDiff.restrict_scalars ℝ
  have hq_smooth : ContDiff ℝ ∞ (fun ξ : ℝ ↦ α * dslope Complex.exp 0 (α * (ξ : ℂ)) * η ξ) :=
    (contDiff_const.mul (hdslope_contDiff.comp (contDiff_const.mul
      Complex.ofRealCLM.contDiff))).mul (η.smooth ⊤)
  have hq_supp : HasCompactSupport
      (fun ξ : ℝ ↦ α * dslope Complex.exp 0 (α * (ξ : ℂ)) * η ξ) := hη_supp.mul_left
  let qS : 𝓢(ℝ, ℂ) := hq_supp.toSchwartzMap hq_smooth
  have hσ_eq : ∀ ξ : ℝ, ((Real.fourierChar (-a * ξ) : ℂ) - 1) * η ξ = (ξ : ℂ) * qS ξ := fun ξ ↦ by
    have hexp : (Real.fourierChar (-a * ξ) : ℂ) - 1 =
        (ξ : ℂ) * (α * dslope Complex.exp 0 (α * (ξ : ℂ))) := by
      rw [Real.fourierChar_apply]
      have harg : ((2 * Real.pi * (-a * ξ) : ℝ) : ℂ) * Complex.I = α * (ξ : ℂ) := by
        dsimp only [α]; push_cast; ring
      rw [harg, ← Complex.exp_zero, ← sub_smul_dslope Complex.exp 0 (α * (ξ : ℂ)),
        sub_zero, smul_eq_mul]; ring
    rw [hexp]; change (ξ : ℂ) * (α * dslope Complex.exp 0 (α * (ξ : ℂ))) * η ξ =
      (ξ : ℂ) * (α * dslope Complex.exp 0 (α * (ξ : ℂ)) * η ξ); ring
  have hσ_smooth : ContDiff ℝ ∞ (fun ξ : ℝ ↦ ((Real.fourierChar (-a * ξ) : ℂ) - 1) * η ξ) := by
    have hmul : ContDiff ℝ ∞ (fun ξ : ℝ ↦ (ξ : ℂ) * qS ξ) :=
      Complex.ofRealCLM.contDiff.mul (qS.smooth ⊤)
    simpa only [funext hσ_eq] using hmul
  let σ : 𝓢(ℝ, ℂ) := hη_supp.mul_left.toSchwartzMap hσ_smooth
  let b := stdOrthonormalBasis ℝ ℝ
  obtain ⟨C₁, hC₁, hBernstein⟩ :=
    SchwartzMap.exists_integral_norm_fourierInv_le_of_support_subset (H := ℂ) b (N := 1) (by simp)
  set B₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 qS
  set B₁ : ℝ := SchwartzMap.seminorm ℝ 0 1 qS
  set Dψ : ℝ := SchwartzMap.seminorm ℝ 0 1 unitBumpSchwartz
  set K : ℝ := max (2 * B₀) (2 * (2 * Dψ * B₀ + B₀ + 2 * B₁))
  have hK_nn : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C₁ * K, mul_nonneg hC₁ hK_nn, fun δ hδ hδ1 ↦ ?_⟩
  let ψδ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (realScaleCLE δ⁻¹ (inv_ne_zero hδ.ne')) unitBumpSchwartz
  have hr_supp : HasCompactSupport (fun ξ : ℝ ↦ ψδ ξ * σ ξ) := hη_supp.mul_left.mul_left
  let r : 𝓢(ℝ, ℂ) := hr_supp.toSchwartzMap ((ψδ.smooth ⊤).mul (σ.smooth ⊤))
  have hr_apply : ∀ ξ : ℝ, r ξ = unitBumpSchwartz (δ⁻¹ * ξ) * σ ξ := fun ξ ↦ by
    simp [r, ψδ, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, realScaleCLE_apply]
  refine ⟨r, fun ξ hξ ↦ ?_, hr_supp, ?_⟩
  · rw [hr_apply ξ, unitBumpSchwartz_eq_one_of_mem_closedBall, one_mul]
    · rfl
    · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hδ)]
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hξ
      exact ((mul_lt_mul_of_pos_left hξ (inv_pos.mpr hδ)).trans_eq (inv_mul_cancel₀ hδ.ne')).le
  · have hsupp_sub : Function.support (r : ℝ → ℂ) ⊆ Metric.closedBall (0 : ℝ) (2 * δ) := by
      intro ξ hξ
      have hψ_ne : ψδ ξ ≠ 0 := fun h0 ↦ hξ (by simp [r, h0])
      have hmem : δ⁻¹ * ξ ∈ Function.support (unitBumpSchwartz : ℝ → ℂ) := by
        simpa [ψδ, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, realScaleCLE_apply] using hψ_ne
      have hball := support_unitBumpSchwartz_subset hmem
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hδ)] at hball
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have hmul := mul_lt_mul_of_pos_left hball hδ
      rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at hmul; linarith [hmul.le]
    have hr_bound : ∀ ξ : ℝ, ‖r ξ‖ ≤ K * δ := fun ξ ↦ by
      by_cases hξ : ξ ∈ Metric.closedBall (0 : ℝ) (2 * δ)
      · have hξ_abs : |ξ| ≤ 2 * δ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hξ
        have hσ_val : σ ξ = (ξ : ℂ) * qS ξ := hσ_eq ξ
        rw [hr_apply ξ, hσ_val, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖unitBumpSchwartz (δ⁻¹ * ξ)‖ * (|ξ| * ‖qS ξ‖)
            ≤ 1 * ((2 * δ) * B₀) := mul_le_mul (norm_unitBumpSchwartz_le _)
              (mul_le_mul hξ_abs (by simpa [B₀] using qS.norm_le_seminorm ℝ ξ)
                (norm_nonneg _) (by positivity)) (by positivity) zero_le_one
          _ ≤ K * δ := by linarith [mul_le_mul_of_nonneg_right (le_max_left (2 * B₀)
              (2 * (2 * Dψ * B₀ + B₀ + 2 * B₁))) hδ.le]
      · have hr0 : r ξ = 0 := by by_contra hne; exact hξ (hsupp_sub hne)
        rw [hr0, norm_zero]; exact mul_nonneg hK_nn hδ.le
    have hderiv_bound : ∀ i : Fin (Module.finrank ℝ ℝ), ∀ ξ : ℝ,
        ‖(∂_{b i})^[1] r ξ‖ ≤ K * δ / (2 * δ) ^ 1 := fun i ξ ↦ by
      rw [pow_one, Function.iterate_one, SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have hsm : fderiv ℝ (r : ℝ → ℂ) ξ (b i) = (b i) • deriv (r : ℝ → ℂ) ξ := by
        calc fderiv ℝ (r : ℝ → ℂ) ξ (b i) = fderiv ℝ (r : ℝ → ℂ) ξ (b i • (1 : ℝ)) := by simp
          _ = (b i) • fderiv ℝ (r : ℝ → ℂ) ξ 1 := ContinuousLinearMap.map_smul _ _ _
          _ = (b i) • deriv (r : ℝ → ℂ) ξ := rfl
      rw [hsm, norm_smul, b.orthonormal.1 i, one_mul]
      have hK_half : 2 * Dψ * B₀ + B₀ + 2 * B₁ ≤ K * δ / (2 * δ) := by
        rw [show K * δ / (2 * δ) = K / 2 by field_simp [hδ.ne']]
        exact (le_div_iff₀ zero_lt_two).mpr (by rw [mul_comm]; exact le_max_right _ _)
      by_cases hξ : ξ ∈ Metric.closedBall (0 : ℝ) (2 * δ)
      · exact (cutoff_deriv_bound qS σ hσ_eq hδ hδ1 ξ hξ).trans hK_half
      · have hev : (r : ℝ → ℂ) =ᶠ[𝓝 ξ] 0 := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hξ] with t ht
          by_contra hne; exact ht (hsupp_sub hne)
        rw [hev.deriv_eq, Pi.zero_def, deriv_const, norm_zero]
        exact div_nonneg (mul_nonneg hK_nn hδ.le) (by positivity)
    exact (hBernstein r (by positivity) hsupp_sub hr_bound hderiv_bound).trans_eq (by ring)

/-- **Singleton-`{0}` spectrum translation invariance**: a bounded continuous `h : ℝ → ℂ`
orthogonal to every Schwartz function whose Fourier transform is compactly supported away from `0`
is invariant under every translation. -/
theorem forall_add_eq_of_integral_schwartz_eq_zero_singleton_zero
    {h : ℝ → ℂ} (hh_cont : Continuous h) (hh_bdd : ∃ M : ℝ, ∀ x : ℝ, ‖h x‖ ≤ M)
    (hspec : ∀ u : 𝓢(ℝ, ℂ),
      HasCompactSupport (𝓕 (u : ℝ → ℂ)) →
      (0 : ℝ) ∉ tsupport (𝓕 (u : ℝ → ℂ)) →
      ∫ y : ℝ, h y * u y = 0) :
    ∀ a x : ℝ, h (x + a) = h x := by
  intro a x; obtain ⟨M₀, hM₀⟩ := hh_bdd; set M : ℝ := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hM : ∀ y : ℝ, ‖h y‖ ≤ M := fun y ↦ (hM₀ y).trans (le_max_right _ _)
  have hdiff_zero : ∀ y : ℝ, h (y + a) - h y = 0 := by
    refine eq_zero_of_integral_schwartz_eq_zero
      ((hh_cont.comp (continuous_id.add continuous_const)).sub hh_cont)
      ⟨2 * M, fun y ↦ (norm_sub_le _ _).trans (by linarith [hM (y + a), hM y])⟩
      fun η hη_supp ↦ ?_
    have h1' : Integrable (fun y : ℝ ↦ h (y + a) * (𝓕⁻ η : 𝓢(ℝ, ℂ)) y) volume :=
      integrable_mul_schwartz_of_bounded
        (hh_cont.comp (continuous_id.add continuous_const)) (fun y ↦ hM (y + a)) (𝓕⁻ η)
    have h2' := integrable_mul_schwartz_of_bounded hh_cont hM (𝓕⁻ η)
    have htrans_int : Integrable (fun y : ℝ ↦ h y * (𝓕⁻ η : 𝓢(ℝ, ℂ)) (y - a)) volume := by
      simpa [sub_add_cancel] using h1'.comp_sub_right a
    have hshift : (∫ y : ℝ, (h (y + a) - h y) * (𝓕⁻ η : 𝓢(ℝ, ℂ)) y) =
        ∫ y : ℝ, h y * ((𝓕⁻ η : 𝓢(ℝ, ℂ)) (y - a) - (𝓕⁻ η : 𝓢(ℝ, ℂ)) y) := by
      have hsub : (∫ y : ℝ, (h (y + a) - h y) * (𝓕⁻ η : 𝓢(ℝ, ℂ)) y) =
          (∫ y : ℝ, h (y + a) * (𝓕⁻ η : 𝓢(ℝ, ℂ)) y) - ∫ y : ℝ, h y * (𝓕⁻ η : 𝓢(ℝ, ℂ)) y := by
        rw [← integral_sub h1' h2']; exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      have htrans : (∫ y : ℝ, h (y + a) * (𝓕⁻ η : 𝓢(ℝ, ℂ)) y) =
          ∫ y : ℝ, h y * (𝓕⁻ η : 𝓢(ℝ, ℂ)) (y - a) := by
        rw [← integral_add_right_eq_self (fun y : ℝ ↦ h y * (𝓕⁻ η : 𝓢(ℝ, ℂ)) (y - a)) a]
        simp [add_sub_cancel_right]
      rw [hsub, htrans, ← integral_sub htrans_int h2']
      exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    have hσ_smooth : ContDiff ℝ ∞ (fun ξ : ℝ ↦ ((Real.fourierChar (-a * ξ) : ℂ) - 1) * η ξ) := by
      have hfun : (fun ξ : ℝ ↦ (Real.fourierChar (-a * ξ) : ℂ)) =
          fun ξ : ℝ ↦ Complex.exp ((Complex.ofRealCLM (2 * Real.pi * (-a * ξ))) * Complex.I) := by
        ext ξ; exact Real.fourierChar_apply (-a * ξ)
      have hchar : ContDiff ℝ ∞ (fun ξ : ℝ ↦ (Real.fourierChar (-a * ξ) : ℂ)) := by
        rw [hfun]
        exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
          (contDiff_const.mul contDiff_id))).mul contDiff_const).cexp
      exact (hchar.sub contDiff_const).mul (η.smooth ⊤)
    have hσ_supp : HasCompactSupport (fun ξ : ℝ ↦ ((Real.fourierChar (-a * ξ) : ℂ) - 1) * η ξ) :=
      hη_supp.mul_left
    let σ : 𝓢(ℝ, ℂ) := hσ_supp.toSchwartzMap hσ_smooth
    have hσ_def : ∀ ξ : ℝ, σ ξ = ((Real.fourierChar (-a * ξ) : ℂ) - 1) * η ξ := fun _ ↦ rfl
    rw [hshift, show (∫ y : ℝ, h y * ((𝓕⁻ η : 𝓢(ℝ, ℂ)) (y - a) - (𝓕⁻ η : 𝓢(ℝ, ℂ)) y)) =
        ∫ y : ℝ, h y * (𝓕⁻ σ : 𝓢(ℝ, ℂ)) y from integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only; rw [fourierInv_exp_mul_sub_one η σ a hσ_def y])]
    obtain ⟨C₀, hC₀, hcut⟩ := exists_integral_norm_fourierInv_cutoff_le η hη_supp a
    have hnorm_le : ∀ ε > 0, ‖∫ y : ℝ, h y * (𝓕⁻ σ : 𝓢(ℝ, ℂ)) y‖ ≤ ε := fun ε hε ↦ by
      set δ : ℝ := min 1 (ε / (M * C₀ + 1))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
      obtain ⟨r, hr_ball, hr_supp, hr_L1⟩ := hcut δ hδ_pos (min_le_left _ _)
      let u : 𝓢(ℝ, ℂ) := 𝓕⁻ (σ - r)
      have hFu_supp : HasCompactSupport (𝓕 (u : ℝ → ℂ)) := by
        rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
        exact hσ_supp.sub hr_supp
      have hFu_zero : (0 : ℝ) ∉ tsupport (𝓕 (u : ℝ → ℂ)) := by
        rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq,
          notMem_tsupport_iff_eventuallyEq]
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with ξ hξ
        simp [σ, hr_ball ξ hξ]
      have hint_u := integrable_mul_schwartz_of_bounded hh_cont hM u
      have hint_r := integrable_mul_schwartz_of_bounded hh_cont hM (𝓕⁻ r)
      have hsplit : (∫ y : ℝ, h y * (𝓕⁻ σ : 𝓢(ℝ, ℂ)) y) =
          ∫ y : ℝ, h y * (𝓕⁻ r : 𝓢(ℝ, ℂ)) y := by
        have hadd : (𝓕⁻ σ : 𝓢(ℝ, ℂ)) = u + 𝓕⁻ r := by
          calc (𝓕⁻ σ : 𝓢(ℝ, ℂ)) = 𝓕⁻ ((σ - r) + r) := by rw [sub_add_cancel]
            _ = u + 𝓕⁻ r := FourierInvAdd.fourierInv_add (σ - r) r
        calc (∫ y : ℝ, h y * (𝓕⁻ σ : 𝓢(ℝ, ℂ)) y)
            = ∫ y : ℝ, (h y * u y + h y * (𝓕⁻ r : 𝓢(ℝ, ℂ)) y) :=
              integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hadd, add_apply, mul_add])
          _ = (∫ y : ℝ, h y * u y) + ∫ y : ℝ, h y * (𝓕⁻ r : 𝓢(ℝ, ℂ)) y := integral_add hint_u hint_r
          _ = ∫ y : ℝ, h y * (𝓕⁻ r : 𝓢(ℝ, ℂ)) y := by rw [hspec u hFu_supp hFu_zero, zero_add]
      rw [hsplit]
      calc ‖∫ y : ℝ, h y * (𝓕⁻ r : 𝓢(ℝ, ℂ)) y‖
          ≤ ∫ y : ℝ, ‖h y * (𝓕⁻ r : 𝓢(ℝ, ℂ)) y‖ := norm_integral_le_integral_norm _
        _ ≤ M * ∫ y : ℝ, ‖(𝓕⁻ r : 𝓢(ℝ, ℂ)) y‖ := by
            rw [← integral_const_mul]
            exact integral_mono hint_r.norm ((𝓕⁻ r).integrable.norm.const_mul M) fun y ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
        _ ≤ M * (C₀ * δ) := mul_le_mul_of_nonneg_left hr_L1 hM_nn
        _ ≤ M * C₀ * (ε / (M * C₀ + 1)) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ ≤ ε := by
            have hle : M * C₀ / (M * C₀ + 1) ≤ 1 :=
              (div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)
            calc M * C₀ * (ε / (M * C₀ + 1)) = ε * (M * C₀ / (M * C₀ + 1)) := by ring
              _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hle hε.le
              _ = ε := mul_one ε
    exact norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
      simpa using hnorm_le ε hε) (norm_nonneg _))
  exact sub_eq_zero.mp (hdiff_zero x)

/-- **Singleton-`{0}` spectrum constancy**: a bounded continuous `h : ℝ → ℂ` orthogonal to every
Schwartz function whose Fourier transform is compactly supported away from `0` is constant. -/
theorem exists_const_of_integral_schwartz_eq_zero_singleton_zero
    {h : ℝ → ℂ} (hh_cont : Continuous h) (hh_bdd : ∃ M : ℝ, ∀ x : ℝ, ‖h x‖ ≤ M)
    (hspec : ∀ u : 𝓢(ℝ, ℂ),
      HasCompactSupport (𝓕 (u : ℝ → ℂ)) →
      (0 : ℝ) ∉ tsupport (𝓕 (u : ℝ → ℂ)) →
      ∫ y : ℝ, h y * u y = 0) :
    ∃ c : ℂ, ∀ x : ℝ, h x = c :=
  ⟨h 0, fun x ↦ by
    simpa using forall_add_eq_of_integral_schwartz_eq_zero_singleton_zero hh_cont hh_bdd hspec x 0⟩

end SingletonZeroSpectrum

/-! ### 3. Finite-Spectrum Exponential Sum Theorem and Witnesses -/

section FiniteSpectrum

private lemma exists_separation_scale (F : Finset ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ lam₁ ∈ F, ∀ lam₂ ∈ F, lam₁ ≠ lam₂ →
      Disjoint (Metric.closedBall lam₁ (2 * δ)) (Metric.closedBall lam₂ (2 * δ)) := by
  classical
  let diffs : Finset ℝ := (F.offDiag).image (fun p ↦ |p.1 - p.2|)
  by_cases hne : diffs.Nonempty
  · let m : ℝ := diffs.min' hne
    obtain ⟨p, hp_mem, hp_eq⟩ := Finset.mem_image.mp (Finset.min'_mem diffs hne)
    have hm_pos : 0 < m := by
      dsimp only [m]; rw [← hp_eq]
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp_mem).2.2)
    refine ⟨m / 5, by positivity, fun lam₁ h1 lam₂ h2 hne12 ↦ ?_⟩
    rw [Set.disjoint_left]; intro ξ hξ1 hξ2
    have hle : m ≤ |lam₁ - lam₂| := Finset.min'_le diffs _
      (Finset.mem_image.mpr ⟨(lam₁, lam₂), Finset.mem_offDiag.mpr ⟨h1, h2, hne12⟩, rfl⟩)
    rw [Metric.mem_closedBall, Real.dist_eq] at hξ1 hξ2
    have htri : |lam₁ - lam₂| ≤ |lam₁ - ξ| + |ξ - lam₂| := by
      simpa [sub_add_sub_cancel] using abs_add_le (lam₁ - ξ) (ξ - lam₂)
    rw [abs_sub_comm lam₁ ξ] at htri; linarith
  · refine ⟨1, zero_lt_one, fun lam₁ h1 lam₂ h2 hne12 ↦ ?_⟩
    exfalso; exact hne ⟨|lam₁ - lam₂|, Finset.mem_image.mpr ⟨(lam₁, lam₂),
      Finset.mem_offDiag.mpr ⟨h1, h2, hne12⟩, rfl⟩⟩

private def bumpAt (lam δ : ℝ) (hδ : 0 < δ) : 𝓢(ℝ, ℂ) :=
  let η₀ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (realScaleCLE δ⁻¹ (inv_ne_zero hδ.ne')) unitBumpSchwartz
  have hsupp : HasCompactSupport (fun ξ : ℝ ↦ η₀ (ξ - lam)) := by
    have hη₀ : HasCompactSupport (η₀ : ℝ → ℂ) := by
      simpa [η₀, SchwartzMap.compCLMOfContinuousLinearEquiv_apply] using
        unitBumpSchwartz_hasCompactSupport.comp_homeomorph
          (realScaleCLE δ⁻¹ (inv_ne_zero hδ.ne')).toHomeomorph
    exact hη₀.comp_homeomorph (Homeomorph.subRight lam)
  hsupp.toSchwartzMap ((η₀.smooth ⊤).comp (contDiff_id.sub contDiff_const))

private lemma bumpAt_apply (lam δ : ℝ) (hδ : 0 < δ) (ξ : ℝ) :
    bumpAt lam δ hδ ξ = unitBumpSchwartz (δ⁻¹ * (ξ - lam)) := by
  simp [bumpAt, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, realScaleCLE_apply]

private lemma bumpAt_hasCompactSupport (lam δ : ℝ) (hδ : 0 < δ) :
    HasCompactSupport (bumpAt lam δ hδ : ℝ → ℂ) := by
  have hη₀ : HasCompactSupport (fun ξ : ℝ ↦ unitBumpSchwartz (δ⁻¹ * ξ)) :=
    unitBumpSchwartz_hasCompactSupport.comp_homeomorph
      (realScaleCLE δ⁻¹ (inv_ne_zero hδ.ne')).toHomeomorph
  have hcomp : (bumpAt lam δ hδ : ℝ → ℂ) =
      (fun ξ : ℝ ↦ unitBumpSchwartz (δ⁻¹ * ξ)) ∘ (Homeomorph.subRight lam) := by
    ext ξ; exact bumpAt_apply lam δ hδ ξ
  rw [hcomp]; exact hη₀.comp_homeomorph (Homeomorph.subRight lam)

private lemma tsupport_bumpAt_subset (lam δ : ℝ) (hδ : 0 < δ) :
    tsupport (bumpAt lam δ hδ : ℝ → ℂ) ⊆ Metric.closedBall lam (2 * δ) := by
  refine closure_minimal (fun ξ hξ ↦ ?_) isClosed_closedBall
  have hmem : δ⁻¹ * (ξ - lam) ∈ Function.support (unitBumpSchwartz : ℝ → ℂ) := by
    simpa [bumpAt_apply] using hξ
  have hball := support_unitBumpSchwartz_subset hmem
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hδ)] at hball
  rw [Metric.mem_closedBall, Real.dist_eq]
  have hmul := mul_lt_mul_of_pos_left hball hδ
  rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at hmul; linarith [hmul.le]

private lemma bumpAt_eq_one_of_mem_ball (lam δ : ℝ) (hδ : 0 < δ) {ξ : ℝ}
    (hξ : ξ ∈ Metric.ball lam δ) : bumpAt lam δ hδ ξ = 1 := by
  rw [bumpAt_apply]; apply unitBumpSchwartz_eq_one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hδ)]
  rw [Metric.mem_ball, Real.dist_eq] at hξ
  exact ((mul_lt_mul_of_pos_left hξ (inv_pos.mpr hδ)).trans_eq (inv_mul_cancel₀ hδ.ne')).le

private def freqCutoffOp (η w : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (η : ℝ → ℂ) (𝓕 w))

private lemma fourier_freqCutoffOp (η w : 𝓢(ℝ, ℂ)) :
    (𝓕 (freqCutoffOp η w) : 𝓢(ℝ, ℂ)) = SchwartzMap.smulLeftCLM ℂ (η : ℝ → ℂ) (𝓕 w) := by
  simp [freqCutoffOp]

private lemma freqCutoffOp_apply (η w : 𝓢(ℝ, ℂ)) (y : ℝ) :
    freqCutoffOp η w y = ∫ x : ℝ, (𝓕 η : 𝓢(ℝ, ℂ)) (x - y) * w x := by
  have hlhs : freqCutoffOp η w y =
      ∫ ξ : ℝ, (Real.fourierChar (ξ * y) : ℂ) * (η ξ * (𝓕 w : 𝓢(ℝ, ℂ)) ξ) := by
    rw [freqCutoffOp, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
    rw [Circle.smul_def, SchwartzMap.smulLeftCLM_apply_apply η.hasTemperateGrowth,
      Real.inner_apply, mul_comm ξ y, smul_eq_mul, smul_eq_mul]
  have hrhs : (∫ x : ℝ, (𝓕 η : 𝓢(ℝ, ℂ)) (x - y) * w x) =
      ∫ x : ℝ, ∫ ξ : ℝ, (Real.fourierChar (-(x - y) * ξ) : ℂ) * η ξ * w x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
    rw [Circle.smul_def, Real.inner_apply, mul_comm ξ (x - y), neg_mul, smul_eq_mul]
  have hprod : Integrable
      (fun p : ℝ × ℝ ↦ (Real.fourierChar (-(p.1 - y) * p.2) : ℂ) * η p.2 * w p.1)
      (volume.prod volume) :=
    (w.integrable.norm.mul_prod η.integrable.norm).mono'
      ((((Real.continuous_fourierChar.comp (by fun_prop)).subtype_val.mul
        (η.continuous.comp continuous_snd)).mul
          (w.continuous.comp continuous_fst)).aestronglyMeasurable)
      (ae_of_all _ fun ⟨x, ξ⟩ ↦ by
        rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]; exact (mul_comm _ _).le)
  rw [hlhs, hrhs, integral_integral_swap hprod]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hchar : ∀ x : ℝ, (Real.fourierChar (-(x - y) * ξ) : ℂ) * η ξ * w x =
      ((Real.fourierChar (ξ * y) : ℂ) * η ξ) * ((Real.fourierChar (-x * ξ) : ℂ) * w x) := fun x ↦ by
    have heq : (Real.fourierChar (-(x - y) * ξ) : ℂ) =
        (Real.fourierChar (ξ * y) : ℂ) * (Real.fourierChar (-x * ξ) : ℂ) := by
      rw [← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul]; congr 2; ring
    rw [heq]; ring
  simp_rw [hchar, integral_const_mul]
  have hFw : (∫ x : ℝ, (Real.fourierChar (-x * ξ) : ℂ) * w x) = (𝓕 w : 𝓢(ℝ, ℂ)) ξ := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [Circle.smul_def, Real.inner_apply, neg_mul, smul_eq_mul]
  rw [hFw]; ring

private lemma continuous_and_bdd_spectralPiece {g : ℝ → ℂ} (hg_cont : Continuous g)
    {M : ℝ} (hM : ∀ y : ℝ, ‖g y‖ ≤ M) (η : 𝓢(ℝ, ℂ)) :
    Continuous (fun x : ℝ ↦ ∫ y : ℝ, g y * (𝓕 η : 𝓢(ℝ, ℂ)) (x - y)) ∧
      ∃ C : ℝ, ∀ x : ℝ, ‖∫ y : ℝ, g y * (𝓕 η : 𝓢(ℝ, ℂ)) (x - y)‖ ≤ C := by
  have hpiece_eq : ∀ x : ℝ, (∫ y : ℝ, g y * (𝓕 η : 𝓢(ℝ, ℂ)) (x - y)) =
      ∫ t : ℝ, g (x - t) * (𝓕 η : 𝓢(ℝ, ℂ)) t := fun x ↦ by
    simpa [sub_sub_cancel] using
      integral_sub_left_eq_self (fun t : ℝ ↦ g (x - t) * (𝓕 η : 𝓢(ℝ, ℂ)) t) volume x
  have hcont : Continuous (fun x : ℝ ↦ ∫ y : ℝ, g y * (𝓕 η : 𝓢(ℝ, ℂ)) (x - y)) := by
    simp_rw [funext hpiece_eq]
    refine continuous_of_dominated (bound := fun t : ℝ ↦ M * ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖) ?_ ?_
      ((𝓕 η).integrable.norm.const_mul M) ?_
    · exact fun x ↦ ((hg_cont.comp (continuous_const.sub continuous_id)).mul
        (𝓕 η).continuous).aestronglyMeasurable
    · exact fun x ↦ ae_of_all _ fun t ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    · exact ae_of_all _ fun t ↦
        (hg_cont.comp (continuous_id.sub continuous_const)).mul continuous_const
  refine ⟨hcont, M * ∫ t : ℝ, ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖, fun x ↦ ?_⟩
  rw [hpiece_eq x]
  calc ‖∫ t : ℝ, g (x - t) * (𝓕 η : 𝓢(ℝ, ℂ)) t‖
      ≤ ∫ t : ℝ, ‖g (x - t) * (𝓕 η : 𝓢(ℝ, ℂ)) t‖ := norm_integral_le_integral_norm _
    _ ≤ M * ∫ t : ℝ, ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖ := by
        rw [← integral_const_mul]
        exact integral_mono (((𝓕 η).integrable.norm.const_mul M).mono'
          (((hg_cont.comp (continuous_const.sub continuous_id)).mul
            (𝓕 η).continuous).norm).aestronglyMeasurable
          (ae_of_all _ fun t ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
            exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)))
          ((𝓕 η).integrable.norm.const_mul M)
          (fun t ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))

private lemma integral_spectralPiece_mul_eq {g : ℝ → ℂ} (hg_cont : Continuous g)
    {M : ℝ} (hM : ∀ y : ℝ, ‖g y‖ ≤ M) (η w : 𝓢(ℝ, ℂ)) :
    ∫ x : ℝ, (∫ y : ℝ, g y * (𝓕 η : 𝓢(ℝ, ℂ)) (x - y)) * w x =
      ∫ y : ℝ, g y * freqCutoffOp η w y := by
  have hlhs : (∫ x : ℝ, (∫ y : ℝ, g y * (𝓕 η : 𝓢(ℝ, ℂ)) (x - y)) * w x) =
      ∫ x : ℝ, ∫ y : ℝ, g y * ((𝓕 η : 𝓢(ℝ, ℂ)) (x - y) * w x) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [← integral_mul_const]; exact integral_congr_ae (ae_of_all _ fun y ↦ by ring))
  have hrhs : (∫ y : ℝ, g y * freqCutoffOp η w y) =
      ∫ y : ℝ, ∫ x : ℝ, g y * ((𝓕 η : 𝓢(ℝ, ℂ)) (x - y) * w x) :=
    integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [freqCutoffOp_apply, ← integral_const_mul])
  have hcont : Continuous (fun p : ℝ × ℝ ↦ g p.2 * ((𝓕 η : 𝓢(ℝ, ℂ)) (p.1 - p.2) * w p.1)) :=
    (hg_cont.comp continuous_snd).mul
      (((𝓕 η).continuous.comp (continuous_fst.sub continuous_snd)).mul
        (w.continuous.comp continuous_fst))
  have hprod : Integrable (fun p : ℝ × ℝ ↦ g p.2 * ((𝓕 η : 𝓢(ℝ, ℂ)) (p.1 - p.2) * w p.1))
      (volume.prod volume) := by
    refine (integrable_prod_iff hcont.aestronglyMeasurable).2 ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
    · refine ((𝓕 η).integrable.norm.comp_sub_left x |>.const_mul (M * ‖w x‖)).mono'
        ((hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [norm_mul, norm_mul]
          exact (mul_le_mul_of_nonneg_right (hM y) (by positivity)).trans_eq (by ring))
    · refine (w.integrable.norm.const_mul (M * ∫ t : ℝ, ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖)).mono'
        hcont.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      change ‖∫ y : ℝ, ‖g y * ((𝓕 η : 𝓢(ℝ, ℂ)) (x - y) * w x)‖‖ ≤ _
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ y : ℝ, ‖g y * ((𝓕 η : 𝓢(ℝ, ℂ)) (x - y) * w x)‖
          ≤ ∫ y : ℝ, (M * ‖w x‖) * ‖(𝓕 η : 𝓢(ℝ, ℂ)) (x - y)‖ :=
            integral_mono (((𝓕 η).integrable.norm.comp_sub_left x |>.const_mul
              (M * ‖w x‖)).mono' (hcont.norm.comp (continuous_const.prodMk continuous_id)
                |>.aestronglyMeasurable) (ae_of_all _ fun y ↦ by
                rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul]
                exact (mul_le_mul_of_nonneg_right (hM y) (by positivity)).trans_eq (by ring)))
              ((𝓕 η).integrable.norm.comp_sub_left x |>.const_mul (M * ‖w x‖))
              (fun y ↦ by rw [norm_mul, norm_mul]; exact (mul_le_mul_of_nonneg_right
                (hM y) (by positivity)).trans_eq (by ring))
        _ = (M * ∫ t : ℝ, ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖) * ‖w x‖ := by
            rw [integral_const_mul, integral_sub_left_eq_self
              (fun t : ℝ ↦ ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖) volume x]; ring
  rw [hlhs, hrhs, integral_integral_swap hprod]

private lemma spectralRemainder_fourier_disjoint (F : Finset ℝ) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_disj : ∀ lam₁ ∈ F, ∀ lam₂ ∈ F, lam₁ ≠ lam₂ →
      Disjoint (Metric.closedBall lam₁ (2 * δ)) (Metric.closedBall lam₂ (2 * δ)))
    (w : 𝓢(ℝ, ℂ)) (hw_supp : HasCompactSupport (𝓕 (w : ℝ → ℂ))) :
    let η : ℝ → 𝓢(ℝ, ℂ) := fun lam ↦ bumpAt lam δ hδ_pos
    let wRem : 𝓢(ℝ, ℂ) := w - ∑ lam ∈ F, freqCutoffOp (η lam) w
    HasCompactSupport (𝓕 (wRem : ℝ → ℂ)) ∧
      Disjoint (tsupport (𝓕 (wRem : ℝ → ℂ))) (F : Set ℝ) := by
  intro η wRem
  have hFwRem : ∀ ξ : ℝ, 𝓕 (wRem : ℝ → ℂ) ξ =
      (1 - ∑ lam ∈ F, (η lam : ℝ → ℂ) ξ) * 𝓕 (w : ℝ → ℂ) ξ := fun ξ ↦ by
    rw [← SchwartzMap.fourier_coe]
    change ((FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ)
      (w - ∑ lam ∈ F, freqCutoffOp (η lam) w) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ = _
    rw [map_sub, map_sum]
    simp only [FourierTransform.fourierCLM_apply, fourier_freqCutoffOp, sub_apply, sum_apply,
      SchwartzMap.smulLeftCLM_apply_apply (η _).hasTemperateGrowth, smul_eq_mul,
      ← Finset.sum_mul, sub_mul, one_mul, SchwartzMap.fourier_coe]
  have hfun : 𝓕 (wRem : ℝ → ℂ) =
      (fun ξ : ℝ ↦ 1 - ∑ lam ∈ F, (η lam : ℝ → ℂ) ξ) * 𝓕 (w : ℝ → ℂ) := funext hFwRem
  refine ⟨hfun ▸ hw_supp.mul_left, ?_⟩
  rw [Set.disjoint_right]; intro lam₀ hlam₀; rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [Metric.ball_mem_nhds lam₀ hδ_pos] with ξ hξ
  rw [hFwRem ξ]
  have hsum_eq : ∑ lam ∈ F, (η lam : ℝ → ℂ) ξ = 1 := by
    rw [← Finset.add_sum_erase F _ hlam₀, bumpAt_eq_one_of_mem_ball lam₀ δ hδ_pos hξ]
    have hrest : ∑ lam ∈ F.erase lam₀, (η lam : ℝ → ℂ) ξ = 0 := by
      refine Finset.sum_eq_zero fun lam hlam ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
      have hne : lam ≠ lam₀ := (Finset.mem_erase.mp hlam).1
      have hmem_F : lam ∈ F := (Finset.mem_erase.mp hlam).2
      have h2 : ξ ∈ Metric.closedBall lam₀ (2 * δ) := by
        rw [Metric.mem_ball, Real.dist_eq] at hξ
        rw [Metric.mem_closedBall, Real.dist_eq]; linarith [hξ.le]
      exact (Set.disjoint_left.mp (hδ_disj lam hmem_F lam₀ hlam₀ hne))
        (tsupport_bumpAt_subset lam δ hδ_pos hmem) h2
    rw [hrest, add_zero]
  simp [hsum_eq]

private lemma spectralPiece_eq_const_mul_fourierChar {g : ℝ → ℂ} (hg_cont : Continuous g)
    {M : ℝ} (hM : ∀ y : ℝ, ‖g y‖ ≤ M) (F : Finset ℝ) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_disj : ∀ lam₁ ∈ F, ∀ lam₂ ∈ F, lam₁ ≠ lam₂ →
      Disjoint (Metric.closedBall lam₁ (2 * δ)) (Metric.closedBall lam₂ (2 * δ)))
    (hspec : ∀ w : 𝓢(ℝ, ℂ), HasCompactSupport (𝓕 (w : ℝ → ℂ)) →
      Disjoint (tsupport (𝓕 (w : ℝ → ℂ))) (F : Set ℝ) → ∫ y : ℝ, g y * w y = 0)
    {lam : ℝ} (hlam : lam ∈ F) :
    let η := bumpAt lam δ hδ_pos
    let piece : ℝ → ℂ := fun x ↦ ∫ y : ℝ, g y * (𝓕 η : 𝓢(ℝ, ℂ)) (x - y)
    ∃ c_lam : ℂ, ∀ x : ℝ, piece x = c_lam * (Real.fourierChar (-(lam * x)) : ℂ) := by
  intro η piece
  have hpiece_prop := continuous_and_bdd_spectralPiece hg_cont hM η
  let h_lam : ℝ → ℂ := fun x ↦ (Real.fourierChar (lam * x) : ℂ) * piece x
  have hh_cont : Continuous h_lam :=
    ((Real.continuous_fourierChar.comp (continuous_const.mul continuous_id)).subtype_val).mul
      hpiece_prop.1
  have hh_bdd : ∃ K : ℝ, ∀ x : ℝ, ‖h_lam x‖ ≤ K := by
    obtain ⟨C, hC⟩ := hpiece_prop.2
    exact ⟨C, fun x ↦ by simpa [h_lam, norm_mul, Circle.norm_coe] using hC x⟩
  have hh_const : ∃ c_lam : ℂ, ∀ x : ℝ, h_lam x = c_lam := by
    refine exists_const_of_integral_schwartz_eq_zero_singleton_zero hh_cont hh_bdd
      fun u hu_supp hu_zero ↦ ?_
    let ηShiftFn : ℝ → ℂ := fun ξ ↦ 𝓕 (u : ℝ → ℂ) (ξ - lam)
    let ηShift : 𝓢(ℝ, ℂ) := (hu_supp.comp_homeomorph (Homeomorph.subRight lam)).toSchwartzMap
      (((𝓕 u : 𝓢(ℝ, ℂ)).smooth ⊤).comp (contDiff_id.sub contDiff_const))
    let v : 𝓢(ℝ, ℂ) := 𝓕⁻ ηShift
    have hv_apply : ∀ x : ℝ, v x = (Real.fourierChar (lam * x) : ℂ) * u x := fun x ↦ by
      have hF : (𝓕⁻ ηShift : 𝓢(ℝ, ℂ)) x =
          (Real.fourierChar (lam * x) : ℂ) * (𝓕⁻ (𝓕 u : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) x := by
        rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
          Real.fourierInv_eq, Real.fourierInv_eq, ← integral_const_mul]
        have hsub : (∫ ξ : ℝ, 𝐞 (inner ℝ ξ x) • ηShift ξ) =
            ∫ s : ℝ, 𝐞 (inner ℝ (s + lam) x) • 𝓕 (u : ℝ → ℂ) s := by
          rw [← integral_add_right_eq_self (fun s : ℝ ↦ 𝐞 (inner ℝ s x) • ηShift s) lam]
          refine integral_congr_ae (ae_of_all _ fun s ↦ ?_); dsimp only
          have hηS : ηShift (s + lam) = 𝓕 (u : ℝ → ℂ) s := by
            change ηShiftFn (s + lam) = _; simp [ηShiftFn]
          rw [hηS]
        rw [hsub]
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        have hchar : (Real.fourierChar ((s + lam) * x) : ℂ) =
            (Real.fourierChar (lam * x) : ℂ) * (Real.fourierChar (s * x) : ℂ) := by
          rw [← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul]; congr 2; ring
        simp only [Circle.smul_def, Real.inner_apply, hchar, ← SchwartzMap.fourier_coe]; ring
      rwa [FourierPair.fourierInv_fourier_eq] at hF
    have hTv_supp : HasCompactSupport (𝓕 (freqCutoffOp η v : ℝ → ℂ)) := by
      rw [← SchwartzMap.fourier_coe, fourier_freqCutoffOp]
      have hmem : (SchwartzMap.smulLeftCLM ℂ (η : ℝ → ℂ) (𝓕 v) : ℝ → ℂ) =
          fun ξ : ℝ ↦ (η : ℝ → ℂ) ξ * (𝓕 v : 𝓢(ℝ, ℂ)) ξ := by
        ext ξ; exact SchwartzMap.smulLeftCLM_apply_apply η.hasTemperateGrowth (𝓕 v) ξ
      rw [hmem]; exact (bumpAt_hasCompactSupport lam δ hδ_pos).mul_right
    have hTv_disj : Disjoint (tsupport (𝓕 (freqCutoffOp η v : ℝ → ℂ))) (F : Set ℝ) := by
      rw [Set.disjoint_right]; intro mu hmu
      rw [← SchwartzMap.fourier_coe, fourier_freqCutoffOp, notMem_tsupport_iff_eventuallyEq]
      have hF_apply : ∀ ξ : ℝ, (SchwartzMap.smulLeftCLM ℂ (η : ℝ → ℂ) (𝓕 v) : ℝ → ℂ) ξ =
          (η : ℝ → ℂ) ξ * 𝓕 (u : ℝ → ℂ) (ξ - lam) := fun ξ ↦ by
        rw [SchwartzMap.smulLeftCLM_apply_apply η.hasTemperateGrowth, smul_eq_mul]
        congr 1; simp only [v, FourierTransform.fourier_fourierInv_eq]; rfl
      by_cases hml : mu = lam
      · subst hml; rw [notMem_tsupport_iff_eventuallyEq] at hu_zero
        obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp hu_zero
        filter_upwards [Metric.ball_mem_nhds mu hr_pos] with ξ hξ
        have hFu0 : 𝓕 (u : ℝ → ℂ) (ξ - mu) = 0 :=
          hr_ball (ξ - mu) (by simpa [Metric.mem_ball, Real.dist_eq] using hξ)
        rw [hF_apply ξ, hFu0, mul_zero]; rfl
      · have hdisj_mu : mu ∉ tsupport (η : ℝ → ℂ) := fun hmem ↦
          (Set.disjoint_left.mp (hδ_disj lam hlam mu hmu (Ne.symm hml)))
            (tsupport_bumpAt_subset lam δ hδ_pos hmem) (Metric.mem_closedBall_self (by positivity))
        rw [notMem_tsupport_iff_eventuallyEq] at hdisj_mu
        filter_upwards [hdisj_mu] with ξ hξ
        have hη0 : (η : ℝ → ℂ) ξ = 0 := hξ
        rw [hF_apply ξ, hη0, zero_mul]; rfl
    calc ∫ x : ℝ, h_lam x * u x
        = ∫ x : ℝ, piece x * v x := integral_congr_ae (ae_of_all _ fun x ↦ by
            change h_lam x * u x = piece x * v x; rw [hv_apply x]; dsimp only [h_lam]; ring)
      _ = ∫ y : ℝ, g y * freqCutoffOp η v y := integral_spectralPiece_mul_eq hg_cont hM η v
      _ = 0 := hspec (freqCutoffOp η v) hTv_supp hTv_disj
  obtain ⟨c_lam, hc_lam⟩ := hh_const
  refine ⟨c_lam, fun x ↦ ?_⟩
  have hmul : (Real.fourierChar (-(lam * x)) : ℂ) * h_lam x = piece x := by
    dsimp only [h_lam]
    rw [← mul_assoc, ← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul, neg_add_cancel,
      Real.fourierChar.map_zero_eq_one, Circle.coe_one, one_mul]
  rw [← hmul, hc_lam x, mul_comm]

/-- **Finite-Spectrum Exponential Sum Theorem**: if `g : ℝ → ℂ` is continuous, uniformly bounded,
and orthogonal to every Schwartz function `w` whose Fourier transform is compactly supported and
disjoint from a finite set `F : Finset ℝ`, then `g` is a linear combination of the characters
`x ↦ Real.fourierChar (-(lam * x))` over `lam ∈ F`. -/
theorem exists_eq_sum_fourierChar_of_integral_schwartz_eq_zero
    {g : ℝ → ℂ} (hg_cont : Continuous g) (hg_bdd : ∃ M : ℝ, ∀ x : ℝ, ‖g x‖ ≤ M)
    (F : Finset ℝ)
    (hspec : ∀ w : 𝓢(ℝ, ℂ),
      HasCompactSupport (𝓕 (w : ℝ → ℂ)) →
      Disjoint (tsupport (𝓕 (w : ℝ → ℂ))) (F : Set ℝ) →
      ∫ y : ℝ, g y * w y = 0) :
    ∃ c : ℝ → ℂ, ∀ x : ℝ,
      g x = ∑ lam ∈ F, c lam * (Real.fourierChar (-(lam * x)) : ℂ) := by
  by_cases hF : F = ∅
  · subst hF
    exact ⟨fun _ ↦ 0, fun x ↦ by
      simp [eq_zero_of_integral_fourier_compactSupport_eq_zero hg_cont hg_bdd
        (fun w hw ↦ hspec w hw (by simp)) x]⟩
  obtain ⟨M₀, hM₀⟩ := hg_bdd; set M : ℝ := max 0 M₀
  have hM : ∀ y : ℝ, ‖g y‖ ≤ M := fun y ↦ (hM₀ y).trans (le_max_right _ _)
  obtain ⟨δ, hδ_pos, hδ_disj⟩ := exists_separation_scale F
  let η : ℝ → 𝓢(ℝ, ℂ) := fun lam ↦ bumpAt lam δ hδ_pos
  let piece : ℝ → ℝ → ℂ := fun lam x ↦ ∫ y : ℝ, g y * (𝓕 (η lam) : 𝓢(ℝ, ℂ)) (x - y)
  have hpiece_prop : ∀ lam : ℝ, Continuous (piece lam) ∧ ∃ C : ℝ, ∀ x : ℝ, ‖piece lam x‖ ≤ C :=
    fun lam ↦ continuous_and_bdd_spectralPiece hg_cont hM (η lam)
  have hg_sum : ∀ x : ℝ, g x = ∑ lam ∈ F, piece lam x := by
    have hsum_cont : ∀ s : Finset ℝ, Continuous (fun x : ℝ ↦ ∑ lam ∈ s, piece lam x) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        convert (hpiece_prop a).1.add ih using 1
        ext x; exact Finset.sum_insert ha
    have hdiff_bdd : ∃ K : ℝ, ∀ x : ℝ, ‖g x - ∑ lam ∈ F, piece lam x‖ ≤ K := by
      choose C hC using fun lam : ℝ ↦ (hpiece_prop lam).2
      refine ⟨M + ∑ lam ∈ F, C lam, fun x ↦ ?_⟩
      calc ‖g x - ∑ lam ∈ F, piece lam x‖
          ≤ ‖g x‖ + ‖∑ lam ∈ F, piece lam x‖ := norm_sub_le _ _
        _ ≤ M + ∑ lam ∈ F, ‖piece lam x‖ := add_le_add (hM x) (norm_sum_le _ _)
        _ ≤ M + ∑ lam ∈ F, C lam := add_le_add le_rfl (Finset.sum_le_sum fun lam _ ↦ hC lam x)
    have hdiff_zero : ∀ x : ℝ, g x - ∑ lam ∈ F, piece lam x = 0 := by
      refine eq_zero_of_integral_fourier_compactSupport_eq_zero (hg_cont.sub (hsum_cont F))
        hdiff_bdd fun w hw_supp ↦ ?_
      let wRem : 𝓢(ℝ, ℂ) := w - ∑ lam ∈ F, freqCutoffOp (η lam) w
      have hw_split : (∫ x : ℝ, (g x - ∑ lam ∈ F, piece lam x) * w x) =
          ∫ y : ℝ, g y * wRem y := by
        have hint_gw := integrable_mul_schwartz_of_bounded hg_cont hM w
        have hint_pw : ∀ lam ∈ F, Integrable (fun x : ℝ ↦ piece lam x * w x) volume := by
          intro lam _
          obtain ⟨C, hC⟩ := (hpiece_prop lam).2
          exact integrable_mul_schwartz_of_bounded (hpiece_prop lam).1 hC w
        have hint_sum : Integrable (fun x : ℝ ↦ (∑ lam ∈ F, piece lam x) * w x) volume := by
          simp_rw [Finset.sum_mul]; exact integrable_finsetSum F hint_pw
        have hint_gT : ∀ lam ∈ F, Integrable (fun y : ℝ ↦ g y * freqCutoffOp (η lam) w y) volume :=
          fun lam _ ↦ integrable_mul_schwartz_of_bounded hg_cont hM (freqCutoffOp (η lam) w)
        calc ∫ x : ℝ, (g x - ∑ lam ∈ F, piece lam x) * w x
            = (∫ x : ℝ, g x * w x) - ∫ x : ℝ, (∑ lam ∈ F, piece lam x) * w x := by
              rw [← integral_sub hint_gw hint_sum]
              exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
          _ = (∫ x : ℝ, g x * w x) - ∑ lam ∈ F, ∫ x : ℝ, piece lam x * w x := by
              congr 1; simp_rw [Finset.sum_mul]; exact integral_finsetSum F hint_pw
          _ = (∫ y : ℝ, g y * w y) - ∑ lam ∈ F, ∫ y : ℝ, g y * freqCutoffOp (η lam) w y := by
              congr 1; exact Finset.sum_congr rfl fun lam _ ↦
                integral_spectralPiece_mul_eq hg_cont hM (η lam) w
          _ = (∫ y : ℝ, g y * w y) - ∫ y : ℝ, ∑ lam ∈ F, g y * freqCutoffOp (η lam) w y := by
              congr 1; exact (integral_finsetSum F hint_gT).symm
          _ = ∫ y : ℝ, g y * wRem y := by
              rw [← integral_sub hint_gw (integrable_finsetSum F hint_gT)]
              exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [wRem, mul_sub, Finset.mul_sum])
      obtain ⟨hwRem_supp, hwRem_disj⟩ :=
        spectralRemainder_fourier_disjoint F hδ_pos hδ_disj w hw_supp
      rw [hw_split]; exact hspec wRem hwRem_supp hwRem_disj
    exact fun x ↦ sub_eq_zero.mp (hdiff_zero x)
  choose c hc using fun lam : F ↦
    spectralPiece_eq_const_mul_fourierChar hg_cont hM F hδ_pos hδ_disj hspec lam.2
  refine ⟨fun lam ↦ if hlam : lam ∈ F then c ⟨lam, hlam⟩ else 0, fun x ↦ ?_⟩
  rw [hg_sum x]
  refine Finset.sum_congr rfl fun lam hlam ↦ ?_
  simp only [hlam, ↓reduceDIte]; exact hc ⟨lam, hlam⟩ x

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- **Positive witness** for `exists_eq_sum_fourierChar_of_integral_schwartz_eq_zero` on `F = {0}`:
the constant function `g = 2` satisfies the `{0}`-spectrum hypothesis and admits the finite
exponential sum representation `g x = ∑ lam ∈ ({0} : Finset ℝ), c lam * 𝐞 (-(lam * x))`. -/
theorem exists_eq_sum_fourierChar_singleton_zero_witness :
    ∃ c : ℝ → ℂ, ∀ x : ℝ,
      (2 : ℂ) = ∑ lam ∈ ({0} : Finset ℝ), c lam * (Real.fourierChar (-(lam * x)) : ℂ) := by
  refine exists_eq_sum_fourierChar_of_integral_schwartz_eq_zero continuous_const
    ⟨2, fun _ ↦ by norm_num⟩ {0} fun w _ hw_disj ↦ ?_
  have hF0 : 𝓕 (w : ℝ → ℂ) 0 = 0 := image_eq_zero_of_notMem_tsupport (by simpa using hw_disj)
  have hint : ∫ y : ℝ, (2 : ℂ) * w y = (2 : ℂ) * 𝓕 (w : ℝ → ℂ) 0 := by
    rw [Real.fourier_eq]; simp [integral_const_mul]
  rw [hint, hF0, mul_zero]

/-- **Negative witness** for the `{0}`-spectrum hypothesis: the Gaussian `y ↦ Real.exp (-y ^ 2)`
is continuous and bounded by `1`, yet cannot satisfy the `{0}`-spectrum orthogonality hypothesis. -/
theorem not_forall_integral_schwartz_eq_zero_of_exp_decay :
    ¬ (∀ w : 𝓢(ℝ, ℂ),
        HasCompactSupport (𝓕 (w : ℝ → ℂ)) →
        (0 : ℝ) ∉ tsupport (𝓕 (w : ℝ → ℂ)) →
        ∫ y : ℝ, ((Real.exp (-y ^ 2) : ℝ) : ℂ) * w y = 0) := by
  intro hall
  have hbdd : ∃ M : ℝ, ∀ y : ℝ, ‖((Real.exp (-y ^ 2) : ℝ) : ℂ)‖ ≤ M :=
    ⟨1, fun y ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith)⟩
  obtain ⟨c, hc⟩ := exists_const_of_integral_schwartz_eq_zero_singleton_zero (by fun_prop) hbdd hall
  have hreal : Real.exp 0 = Real.exp (-1) := by
    simpa using Complex.ofReal_inj.mp (by rw [hc 0, hc 1] :
      ((Real.exp (-0 ^ 2) : ℝ) : ℂ) = ((Real.exp (-1 ^ 2) : ℝ) : ℂ))
  have : (0 : ℝ) = -1 := Real.exp_injective hreal
  norm_num at this

end Witnesses

end FiniteSpectrum

end MeasureTheory

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.WeightedMoebius
public import PaperLib.Geometry.Hyperbolic.DiskIsoperimetry
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import PaperLib.Analysis.CoronaCauchyBeltrami.WolffGreen
import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.Quasiminimizer.SuperlevelCalibration
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.LevelSet
import TauCeti.Analysis.Calculus.IteratedGradient.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# Origin Rigidity and Regular Superlevel Gauss–Green Geometry on $A_\beta^p(\mathbb{D})$

Builds on `PaperLib.Analysis.Complex.DiskSpace.WeightedMoebius` to establish:

## Main declarations

* `Complex.const_of_norm_apply_zero_rpow_eq_weightedDiskAreaMeasure`: origin equality rigidity
  forcing a holomorphic `f ∈ L^p(dA_β)` ($0 < p$, $\beta > -1$) to be constant on $\mathbb{D}$
  whenever $|f(0)|^p = (\beta + 1) \int_{\mathbb{D}} |f|^p\,\mathrm{d}A_\beta$.
* `Complex.laplacian_log_norm_rpow_mul_weight`: strict log-subharmonicity identity
  $\Delta \log\bigl(|f(z)|^p (1 - |z|^2)^{\beta + 2}\bigr) = -4(\beta + 2)(1 - |z|^2)^{-2}$ at
  every $z \in \mathbb{D}$ with $f(z) \ne 0$.
* `Complex.exists_cutoff_log_superlevel_gaussGreen`: compactly supported smooth cutoff and
  Gauss–Green boundary integral
  $\int_{\{u_{\mathrm{cut}} = t\}} |\nabla u_{\mathrm{cut}}|\,\mathrm{d}\mathcal{H}^1 =
  (\beta + 2) t A_{\mathbb{D}}(\{u_{\mathrm{cut}} > t\})$ at every positive regular level $t$.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate ENNReal Gradient InnerProductSpace Laplacian Real RealInnerProductSpace

namespace Complex

/-! ### 1. Origin Rigidity in $A_\beta^p(\mathbb{D})$ -/

section OriginRigidity

private lemma continuousOn_circleAverage_norm_rpow {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    ContinuousOn (fun r : ℝ ↦ Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) (Ioo 0 1) := by
  intro r₀ hr₀
  let r₁ : ℝ := r₀ / 2
  let r₂ : ℝ := (1 + r₀) / 2
  have hr₁0 : 0 < r₁ := half_pos hr₀.1
  have hr₂1 : r₂ < 1 := by dsimp only [r₂]; linarith [hr₀.2]
  have hr₁₂ : r₁ < r₂ := by dsimp only [r₁, r₂]; linarith [hr₀.1, hr₀.2]
  let clamp : ℝ → ℝ := fun r ↦ max r₁ (min r₂ r)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ r : ℝ, clamp r ∈ Ioo (0 : ℝ) 1 := fun r ↦
    ⟨lt_of_lt_of_le hr₁0 (le_max_left _ _),
      max_lt (hr₁₂.trans hr₂1) ((min_le_left _ _).trans_lt hr₂1)⟩
  let gmap : ℝ × ℝ → ball (0 : ℂ) 1 := fun q ↦
    ⟨(clamp q.1 : ℂ) * Complex.exp (q.2 * Complex.I), by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hclamp_mem q.1).1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (hclamp_mem q.1).2⟩
  have hgmap_cont : Continuous gmap := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp (hclamp_cont.comp continuous_fst)).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
        continuous_const))
  have hf_sub_cont : Continuous ((ball (0 : ℂ) 1).domRestrict f) :=
    continuousOn_iff_continuous_domRestrict.mp hf.continuousOn
  have hkern_cont : Continuous (fun q : ℝ × ℝ ↦ ‖f (gmap q)‖ ^ p) :=
    ((hf_sub_cont.comp hgmap_cont).norm).rpow_const fun _ ↦ Or.inr hp.le
  have hint_cont : Continuous (fun r : ℝ ↦
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖f (gmap (r, θ))‖ ^ p) :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r θ ↦ ‖f (gmap (r, θ))‖ ^ p) hkern_cont 0 (2 * π))
  have hev : (fun r : ℝ ↦ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖f (gmap (r, θ))‖ ^ p) =ᶠ[𝓝 r₀]
      fun r : ℝ ↦ Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
    refine eventually_nhds_iff.mpr ⟨Ioo r₁ r₂, fun r hr ↦ ?_, isOpen_Ioo,
      ⟨by dsimp only [r₁]; linarith [hr₀.1], by dsimp only [r₂]; linarith [hr₀.2]⟩⟩
    have hclamp_eq : clamp r = r := by
      simp only [clamp, min_eq_right hr.2.le, max_eq_right hr.1.le]
    dsimp only
    rw [Real.circleAverage_def, smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [gmap, hclamp_eq, circleMap_zero]
  exact (hint_cont.continuousAt.congr hev).continuousWithinAt

/-- **Origin rigidity**: for `0 < p`, `-1 < β`, and `f` holomorphic on `Metric.ball (0 : ℂ) 1` with
`Integrable (fun z ↦ ‖f z‖ ^ p) (weightedDiskAreaMeasure β)`, if
`‖f 0‖ ^ p = (β + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β`, then `f` is constant on
`Metric.ball (0 : ℂ) 1`. -/
theorem const_of_norm_apply_zero_rpow_eq_weightedDiskAreaMeasure {p β : ℝ} (hp : 0 < p)
    (hβ : -1 < β) {f : ℂ → ℂ} (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_int : Integrable (fun z ↦ ‖f z‖ ^ p) (weightedDiskAreaMeasure β))
    (heq : ‖f 0‖ ^ p = (β + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β) :
    ∀ z ∈ ball (0 : ℂ) 1, f z = f 0 := by
  let _ : Fact (-1 < β) := ⟨hβ⟩
  have hβ1 : 0 < β + 1 := by linarith
  by_cases hf0 : f 0 = 0
  · rw [hf0, norm_zero, Real.zero_rpow hp.ne'] at heq
    have hint0 : ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β = 0 := by
      by_contra hne
      have hpos : 0 < ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β :=
        lt_of_le_of_ne (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Ne.symm hne)
      linarith [mul_pos hβ1 hpos]
    rw [integral_weightedDiskAreaMeasure_eq, integral_diskAreaMeasure_eq, smul_eq_mul] at hint0
    have hint_ball : IntegrableOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ β * ‖f z‖ ^ p)
        (ball (0 : ℂ) 1) volume := by
      have hi := (integrable_weightedDiskAreaMeasure_iff.mp hf_int).congr
        (Eventually.of_forall fun _ ↦ smul_eq_mul _ _)
      exact integrable_diskAreaMeasure_iff.mp hi
    have hint_vol0 : ∫ z in ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ β * ‖f z‖ ^ p = 0 := by
      simpa [Real.pi_ne_zero] using hint0
    have hae0 : (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ β * ‖f z‖ ^ p) =ᵐ[volume.restrict (ball (0 : ℂ) 1)]
        0 := by
      refine (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem
        isOpen_ball.measurableSet fun z hz ↦ mul_nonneg (Real.rpow_nonneg (by
          nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]) _) (Real.rpow_nonneg
          (norm_nonneg _) _)) hint_ball).mp hint_vol0
    intro z hz
    rw [hf0]
    by_contra hfz
    let g : ℂ → ℝ := fun w ↦ (1 - ‖w‖ ^ 2) ^ β * ‖f w‖ ^ p
    have hg_cont : ContinuousOn g (ball (0 : ℂ) 1) :=
      ((continuous_const.sub (continuous_norm.pow 2)).continuousOn.rpow_const fun w hw ↦
        Or.inl (ne_of_gt (show 0 < 1 - ‖w‖ ^ 2 by
          nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]))).mul
        ((hf_holo.continuousOn.norm).rpow_const fun _ _ ↦ Or.inr hp.le)
    have hgz_pos : 0 < g z := mul_pos (Real.rpow_pos_of_pos (by
      nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]) _)
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hfz) _)
    obtain ⟨r, hr0, hr_ball⟩ := Metric.isOpen_iff.mp
      (ContinuousOn.isOpen_inter_preimage hg_cont isOpen_ball isOpen_Ioi) z ⟨hz, hgz_pos⟩
    have hsub_ball : ball z r ⊆ ball (0 : ℂ) 1 := fun w hw ↦ (hr_ball hw).1
    have hae_sub := ae_restrict_of_ae_restrict_of_subset hsub_ball hae0
    have hvol0 : volume (ball z r) = 0 := by
      rw [← Measure.restrict_apply_self (μ := volume) (s := ball z r)]
      refine measure_mono_null (fun w hw ↦
        show (1 - ‖w‖ ^ 2) ^ β * ‖f w‖ ^ p ≠ (0 : ℂ → ℝ) w from (hr_ball hw).2.ne')
        (ae_iff.mp hae_sub)
    exact (measure_ball_pos volume z hr0).ne' hvol0
  · have hconst_int : Integrable (fun _ : ℂ ↦ ‖f 0‖ ^ p) (weightedDiskAreaMeasure β) :=
      integrable_const _
    have hint_diff : ∫ r in Ioo (0 : ℝ) 1,
        2 * r * (1 - r ^ 2) ^ β * (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r - ‖f 0‖ ^ p) = 0 := by
      have hi1 := integrableOn_radial_circleAverage_weighted hf_int
      have hi2 : IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ β * ‖f 0‖ ^ p)
          (Ioo (0 : ℝ) 1) volume :=
        (integrableOn_radial_circleAverage_weighted hconst_int).congr_fun
          (fun r _ ↦ by simp [Real.circleAverage_const]) measurableSet_Ioo
      have h1 : ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ β * ‖f 0‖ ^ p =
          (β + 1)⁻¹ * ‖f 0‖ ^ p := by
        have h := integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real hconst_int
        simp only [integral_const, weightedDiskAreaMeasure_real_univ, one_div, smul_eq_mul,
          Real.circleAverage_const] at h
        exact h.symm
      have h2 : ∫ r in Ioo (0 : ℝ) 1,
          2 * r * (1 - r ^ 2) ^ β * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r =
          (β + 1)⁻¹ * ‖f 0‖ ^ p := by
        rw [← integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real hf_int]
        calc ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β
            = (β + 1)⁻¹ * ((β + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β) := by
              rw [← mul_assoc, inv_mul_cancel₀ hβ1.ne', one_mul]
          _ = (β + 1)⁻¹ * ‖f 0‖ ^ p := by rw [← heq]
      have hsub := integral_sub hi1 hi2
      rw [h2, h1, sub_self] at hsub
      exact (setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by ring).trans hsub
    have hint_on : IntegrableOn (fun r : ℝ ↦
        2 * r * (1 - r ^ 2) ^ β * (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r - ‖f 0‖ ^ p))
        (Ioo 0 1) volume := by
      have hi2 : IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ β * ‖f 0‖ ^ p)
          (Ioo (0 : ℝ) 1) volume :=
        (integrableOn_radial_circleAverage_weighted hconst_int).congr_fun
          (fun r _ ↦ by simp [Real.circleAverage_const]) measurableSet_Ioo
      have hsub := (integrableOn_radial_circleAverage_weighted hf_int).sub hi2
      exact hsub.congr_fun (fun r _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioo
    have hae_diff : (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ β *
        (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r - ‖f 0‖ ^ p)) =ᵐ[volume.restrict (Ioo 0 1)]
        0 := by
      refine (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioo
        fun r ⟨hr0, hr1⟩ ↦ mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg
          (by nlinarith) _)) (sub_nonneg.mpr (norm_rpow_le_circleAverage hp hr0 hr1 hf_holo)))
        hint_on).mp hint_diff
    have havg_eq : ∀ r ∈ Ioo (0 : ℝ) 1,
        Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r = ‖f 0‖ ^ p := fun r hr ↦ by
      let H : ℝ → ℝ := fun s ↦ 2 * s * (1 - s ^ 2) ^ β *
        (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 s - ‖f 0‖ ^ p)
      have hH_cont : ContinuousOn H (Ioo 0 1) :=
        ((continuous_const.mul continuous_id).continuousOn.mul
          ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun s hs ↦
            Or.inl (ne_of_gt (show 0 < 1 - s ^ 2 by nlinarith [hs.1, hs.2])))).mul
          ((continuousOn_circleAverage_norm_rpow hp hf_holo).sub continuousOn_const)
      have hHr0 : H r = 0 := by
        by_contra hne
        obtain ⟨δ, hδ0, hδ_ball⟩ := Metric.isOpen_iff.mp
          (ContinuousOn.isOpen_inter_preimage hH_cont isOpen_Ioo
            (isOpen_compl_singleton (x := (0 : ℝ)))) r ⟨hr, hne⟩
        have hs_ball : ∀ s ∈ Ioo (r - δ) (r + δ), s ∈ ball r δ := fun s hs ↦ by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hs.1, hs.2]
        have hsub : Ioo (r - δ) (r + δ) ⊆ Ioo 0 1 := fun s hs ↦ (hδ_ball (hs_ball s hs)).1
        have hae_sub := ae_restrict_of_ae_restrict_of_subset hsub hae_diff
        have hvol0 : volume (Ioo (r - δ) (r + δ)) = 0 := by
          rw [← Measure.restrict_apply_self (μ := volume) (s := Ioo (r - δ) (r + δ))]
          refine measure_mono_null (fun s hs ↦
            show 2 * s * (1 - s ^ 2) ^ β *
                (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 s - ‖f 0‖ ^ p) ≠ (0 : ℝ → ℝ) s from
              (hδ_ball (hs_ball s hs)).2)
            (ae_iff.mp hae_sub)
        rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
        linarith
      have hw_pos : 0 < 2 * r * (1 - r ^ 2) ^ β :=
        mul_pos (by linarith [hr.1]) (Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) _)
      rcases mul_eq_zero.mp hHr0 with hw0 | hsub0
      · linarith
      · linarith
    have hf_cont0 : ContinuousAt (fun z : ℂ ↦ f z / f 0) 0 :=
      (hf_holo.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).div_const (f 0)
    have hnhds : {z : ℂ | ‖f z / f 0 - 1‖ < 1} ∈ 𝓝 (0 : ℂ) := by
      have h0 : ‖f 0 / f 0 - 1‖ < 1 := by simp [div_self hf0]
      exact (hf_cont0.sub continuousAt_const).norm.eventually_lt continuousAt_const h0
    obtain ⟨R, hR0, hR_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))
    let R₀ : ℝ := min R (1 / 2)
    have hR₀_pos : 0 < R₀ := lt_min hR0 (by norm_num)
    have hR₀_lt1 : R₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    let ρ : ℝ := R₀ / 2
    have hρ0 : 0 < ρ := half_pos hR₀_pos
    have hρ1 : ρ < 1 := (half_lt_self hR₀_pos).trans hR₀_lt1
    have hslit : ∀ z ∈ ball (0 : ℂ) R₀, f z / f 0 ∈ slitPlane := fun z hz ↦ by
      have hzR : z ∈ ball (0 : ℂ) R := ball_subset_ball (min_le_left _ _) hz
      have hnorm : ‖f z / f 0 - 1‖ < 1 := (hR_sub hzR).1
      have hre : ‖(f z / f 0 - 1).re‖ ≤ ‖f z / f 0 - 1‖ := Complex.abs_re_le_norm _
      refine Or.inl ?_
      have h1 := (abs_lt.mp (hre.trans_lt hnorm)).1
      simp only [sub_re, one_re] at h1
      linarith
    let q : ℂ → ℂ := fun z ↦ (f z / f 0) ^ ((p / 2 : ℝ) : ℂ)
    have hq_diff : DifferentiableOn ℂ q (ball (0 : ℂ) R₀) := fun z hz ↦
      (((hf_holo.differentiableAt (isOpen_ball.mem_nhds (hR_sub (ball_subset_ball
        (min_le_left _ _) hz)).2)).div_const (f 0)).cpow_const
        (hslit z hz)).differentiableWithinAt
    let q_ρ : ℂ → ℂ := fun w ↦ q ((ρ : ℂ) * w)
    have hmaps_ρ : MapsTo (fun w : ℂ ↦ (ρ : ℂ) * w) (ball (0 : ℂ) (3 / 2)) (ball (0 : ℂ) R₀) :=
      fun w hw ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
        have hw' : ‖w‖ < 3 / 2 := mem_ball_zero_iff.mp hw
        dsimp only [ρ]; nlinarith
    have hqρ_diff : DifferentiableOn ℂ q_ρ (ball (0 : ℂ) (3 / 2)) :=
      hq_diff.comp (differentiableOn_const _ |>.mul differentiableOn_id) hmaps_ρ
    have hqρ_0 : q_ρ 0 = 1 := by simp [q_ρ, q, div_self hf0]
    have hqρ_sq : ∀ w ∈ ball (0 : ℂ) (3 / 2), ‖q_ρ w‖ ^ 2 = ‖f ((ρ : ℂ) * w)‖ ^ p / ‖f 0‖ ^ p :=
      fun w hw ↦ by
        have hne : f ((ρ : ℂ) * w) / f 0 ≠ 0 := slitPlane_ne_zero (hslit _ (hmaps_ρ hw))
        dsimp only [q_ρ, q]
        rw [Complex.norm_cpow_of_ne_zero hne]
        simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one, norm_div]
        rw [← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (div_nonneg (norm_nonneg _) (norm_nonneg _)),
          Nat.cast_ofNat, div_mul_cancel₀ p two_ne_zero,
          Real.div_rpow (norm_nonneg _) (norm_nonneg _)]
    have hqρ_cd : ContDiffOn ℝ 2 (fun w ↦ ‖q_ρ w‖ ^ 2) (ball (0 : ℂ) (3 / 2)) := by
      have hre : (fun w ↦ ‖q_ρ w‖ ^ 2) = fun w ↦ Complex.reCLM (q_ρ w * conj (q_ρ w)) := by
        ext w
        rw [Complex.reCLM_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hre]
      have hq_cd : ContDiffOn ℝ 2 q_ρ (ball (0 : ℂ) (3 / 2)) := by
        have han : AnalyticOnNhd ℂ q_ρ (ball (0 : ℂ) (3 / 2)) :=
          hqρ_diff.analyticOnNhd isOpen_ball
        intro w hw; exact ((han w hw).contDiffAt (n := 2)).restrict_scalars ℝ |>.contDiffWithinAt
      exact Complex.reCLM.contDiff.comp_contDiffOn
        (hq_cd.mul (Complex.conjCLE.contDiff.comp_contDiffOn hq_cd))
    have hgreen := integral_laplacian_mul_log_inv_eq (by norm_num : (1 : ℝ) < 3 / 2) hqρ_cd
    have hca1 : Real.circleAverage (fun w ↦ ‖q_ρ w‖ ^ 2) 0 1 = 1 := by
      have hcongr : Real.circleAverage (fun w ↦ ‖q_ρ w‖ ^ 2) 0 1 =
          Real.circleAverage (fun w ↦ ‖f ((ρ : ℂ) * w)‖ ^ p / ‖f 0‖ ^ p) 0 1 := by
        refine Real.circleAverage_congr_sphere fun w hw ↦ hqρ_sq w ?_
        rw [abs_one, mem_sphere_zero_iff_norm] at hw
        rw [mem_ball_zero_iff, hw]; norm_num
      rw [hcongr, show (fun w ↦ ‖f ((ρ : ℂ) * w)‖ ^ p / ‖f 0‖ ^ p) =
          (‖f 0‖ ^ p)⁻¹ • fun w ↦ ‖f ((ρ : ℂ) * w)‖ ^ p by ext w; simp [div_eq_inv_mul],
        Real.circleAverage_smul, Real.circleAverage_def]
      simp only [smul_eq_mul]
      have hrho_eq : ∫ θ in (0 : ℝ)..(2 * π), ‖f ((ρ : ℂ) * circleMap 0 1 θ)‖ ^ p =
          ∫ θ in (0 : ℝ)..(2 * π), ‖f (circleMap 0 ρ θ)‖ ^ p := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        simp [circleMap_zero]
      rw [hrho_eq]
      have hfρ := havg_eq ρ ⟨hρ0, hρ1⟩
      rw [Real.circleAverage_def, smul_eq_mul] at hfρ
      calc (‖f 0‖ ^ p)⁻¹ * ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖f (circleMap 0 ρ θ)‖ ^ p)
          = (‖f 0‖ ^ p)⁻¹ * ‖f 0‖ ^ p := by rw [hfρ]
        _ = 1 := inv_mul_cancel₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hf0) p).ne'
    have hint_log0 : ∫ w in ball (0 : ℂ) 1,
        Real.log (1 / ‖w‖) * (4 * ‖deriv q_ρ w‖ ^ 2) = 0 := by
      have hcongr : ∫ w in ball (0 : ℂ) 1,
          Real.log (1 / ‖w‖) * (4 * ‖deriv q_ρ w‖ ^ 2) =
          ∫ w in ball (0 : ℂ) 1, Real.log (1 / ‖w‖) • Δ (fun y ↦ ‖q_ρ y‖ ^ 2) w :=
        setIntegral_congr_fun isOpen_ball.measurableSet fun w hw ↦ by
          rw [smul_eq_mul, laplacian_norm_sq_holomorphic isOpen_ball hqρ_diff
            (ball_subset_ball (by norm_num) hw)]
      rw [hcongr, hgreen, hca1, hqρ_0, norm_one, one_pow, sub_self, smul_zero]
    have hlog_int : IntegrableOn (fun w : ℂ ↦ Real.log (1 / ‖w‖) * (4 * ‖deriv q_ρ w‖ ^ 2))
        (ball (0 : ℂ) 1) volume := by
      have hcont_d : ContinuousOn (fun w : ℂ ↦ 4 * ‖deriv q_ρ w‖ ^ 2) (closedBall (0 : ℂ) 1) := by
        have han : AnalyticOnNhd ℂ q_ρ (ball (0 : ℂ) (3 / 2)) :=
          hqρ_diff.analyticOnNhd isOpen_ball
        refine continuousOn_const.mul ((ContinuousOn.norm fun w hw ↦ ?_).pow 2)
        exact (han w (closedBall_subset_ball
          (by norm_num) hw)).deriv.continuousAt.continuousWithinAt
      have hi := integrableOn_log_inv_norm_smul_of_continuousOn hcont_d
      exact hi.congr_fun (fun w _ ↦ smul_eq_mul _ _) isOpen_ball.measurableSet
    have hae_d : (fun w : ℂ ↦ Real.log (1 / ‖w‖) * (4 * ‖deriv q_ρ w‖ ^ 2)) =ᵐ[
        volume.restrict (ball (0 : ℂ) 1)] 0 := by
      refine (setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun w hw ↦ ?_) hlog_int).mp hint_log0
      by_cases hw0 : w = 0
      · simp [hw0]
      · refine mul_nonneg (Real.log_nonneg ?_) (by positivity)
        rw [one_le_div (norm_pos_iff.mpr hw0)]
        exact (mem_ball_zero_iff.mp hw).le
    have hderiv_qρ0 : ∀ w ∈ ball (0 : ℂ) 1, deriv q_ρ w = 0 := by
      have han_d : ContinuousOn (deriv q_ρ) (ball (0 : ℂ) 1) := by
        have han : AnalyticOnNhd ℂ q_ρ (ball (0 : ℂ) (3 / 2)) :=
          hqρ_diff.analyticOnNhd isOpen_ball
        intro w hw
        exact (han w (ball_subset_ball (by norm_num) hw)).deriv.continuousAt.continuousWithinAt
      intro w hw
      by_contra hne
      obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp
        (ContinuousOn.isOpen_inter_preimage han_d isOpen_ball
          (isOpen_compl_singleton (x := (0 : ℂ)))) w ⟨hw, hne⟩
      have hae_sub := ae_restrict_of_ae_restrict_of_subset (fun y hy ↦ (hr_sub hy).1) hae_d
      have hne_0 : volume (ball w r \ ({0} : Set ℂ)) = 0 := by
        rw [← Measure.restrict_apply_self (μ := volume) (s := ball w r \ ({0} : Set ℂ))]
        have hae_sub' :=
          ae_restrict_of_ae_restrict_of_subset (sdiff_subset (t := ({0} : Set ℂ))) hae_sub
        refine measure_mono_null (fun y hy ↦
          show Real.log (1 / ‖y‖) * (4 * ‖deriv q_ρ y‖ ^ 2) ≠ (0 : ℂ → ℝ) y from ?_)
          (ae_iff.mp hae_sub')
        have hy_n0 : y ≠ 0 := by simpa using hy.2
        have hlog_pos : 0 < Real.log (1 / ‖y‖) := by
          rw [Real.log_pos_iff (one_div_pos.mpr (norm_pos_iff.mpr hy_n0)).le,
            one_lt_div (norm_pos_iff.mpr hy_n0)]
          exact mem_ball_zero_iff.mp (hr_sub hy.1).1
        have hdy : deriv q_ρ y ≠ 0 := (hr_sub hy.1).2
        have hm0 : Real.log (1 / ‖y‖) * (4 * ‖deriv q_ρ y‖ ^ 2) > 0 :=
          mul_pos hlog_pos (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hdy)))
        exact hm0.ne'
      have hvol_pos : 0 < volume (ball w r \ ({0} : Set ℂ)) := by
        rw [measure_sdiff_null (measure_singleton 0)]
        exact measure_ball_pos volume w hr0
      exact hvol_pos.ne' hne_0
    have hderiv_f0 : ∀ z ∈ ball (0 : ℂ) ρ, deriv f z = 0 := fun z hz ↦ by
      let w : ℂ := (ρ⁻¹ : ℝ) * z
      have hw1 : w ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le), ← div_eq_inv_mul, div_lt_one hρ0]
        exact mem_ball_zero_iff.mp hz
      have hzw : (ρ : ℂ) * w = z := by
        dsimp only [w]
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hρ0.ne', Complex.ofReal_one, one_mul]
      have hzR₀ : z ∈ ball (0 : ℂ) R₀ :=
        ball_subset_ball (show ρ ≤ R₀ by dsimp only [ρ]; linarith) hz
      have hfz_diff : DifferentiableAt ℂ f z :=
        hf_holo.differentiableAt (isOpen_ball.mem_nhds (hR_sub (ball_subset_ball
          (min_le_left _ _) hzR₀)).2)
      have hq_comp : HasDerivAt q_ρ ((ρ : ℂ) * deriv q z) w := by
        have hq_at : HasDerivAt q (deriv q z) ((ρ : ℂ) * w) := by
          rw [hzw]
          exact (hq_diff.differentiableAt (isOpen_ball.mem_nhds hzR₀)).hasDerivAt
        have hline : HasDerivAt (fun y : ℂ ↦ (ρ : ℂ) * y) (ρ : ℂ) w := by
          simpa using (hasDerivAt_id w).const_mul (ρ : ℂ)
        have hc := hq_at.comp w hline
        exact hc.congr_deriv (mul_comm _ _)
      have hdq0 : deriv q z = 0 := by
        have h1 := hq_comp.deriv.symm.trans (hderiv_qρ0 w hw1)
        exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hρ0.ne')
      have hq_exp : HasDerivAt q
          (((p / 2 : ℝ) : ℂ) * (f z / f 0) ^ (((p / 2 : ℝ) : ℂ) - 1) * (deriv f z / f 0)) z :=
        (hfz_diff.hasDerivAt.div_const (f 0)).cpow_const (hslit z hzR₀)
      have h1 := hq_exp.deriv.symm.trans hdq0
      have hp2_ne : ((p / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hcp_ne : (f z / f 0) ^ (((p / 2 : ℝ) : ℂ) - 1) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (hslit z hzR₀)))
      have hdf_div : deriv f z / f 0 = 0 :=
        (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hp2_ne hcp_ne)
      exact (div_eq_zero_iff.mp hdf_div).resolve_right hf0
    have hf_const_ρ : ∀ z ∈ ball (0 : ℂ) ρ, f z = f 0 := fun z hz ↦ by
      have hdiff_ρ : DifferentiableOn ℂ f (ball (0 : ℂ) ρ) :=
        hf_holo.mono (ball_subset_ball hρ1.le)
      have hfd0 : ∀ y ∈ ball (0 : ℂ) ρ, fderivWithin ℂ f (ball (0 : ℂ) ρ) y = 0 := fun y hy ↦ by
        rw [DifferentiableAt.fderivWithin (hdiff_ρ.differentiableAt (isOpen_ball.mem_nhds hy))
          (isOpen_ball.uniqueDiffOn y hy),
          (hdiff_ρ.differentiableAt (isOpen_ball.mem_nhds hy)).hasDerivAt.hasFDerivAt.fderiv]
        ext1
        simp [hderiv_f0 y hy]
      exact (convex_ball (0 : ℂ) ρ).is_const_of_fderivWithin_eq_zero hdiff_ρ hfd0 hz
        (mem_ball_self hρ0)
    have hev : f =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ f 0 :=
      eventually_nhds_iff.mpr ⟨ball (0 : ℂ) ρ, hf_const_ρ, isOpen_ball, mem_ball_self hρ0⟩
    exact (hf_holo.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hev

end OriginRigidity

/-! ### 2. Strict Log-Subharmonicity and Regular Superlevel Gauss–Green Identity -/

section LogSuperlevelGaussGreen

/-- **Log-subharmonicity Laplacian identity**: for `p β : ℝ`, `f` holomorphic on
`Metric.ball (0 : ℂ) 1`, and any `z ∈ Metric.ball (0 : ℂ) 1` with `f z ≠ 0`,
`Δ (fun w ↦ Real.log (‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (β + 2))) z = -(4 * (β + 2)) / (1 - ‖z‖ ^ 2) ^ 2`.
-/
theorem laplacian_log_norm_rpow_mul_weight {p β : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hfz : f z ≠ 0) :
    Δ (fun w ↦ Real.log (‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (β + 2))) z =
      -(4 * (β + 2)) / (1 - ‖z‖ ^ 2) ^ 2 := by
  have han : AnalyticAt ℂ f z := (hf.analyticOnNhd isOpen_ball) z hz
  have hharm : HarmonicAt (fun w ↦ Real.log ‖f w‖) z := han.harmonicAt_log_norm hfz
  have hΔ_logf : Δ (fun w ↦ Real.log ‖f w‖) z = 0 := by simpa using hharm.2.self_of_nhds
  have hcd_logf : ContDiffAt ℝ 2 (fun w ↦ Real.log ‖f w‖) z := by
    have hsq : ContDiffAt ℝ 2 (fun w ↦ ‖f w‖ ^ 2) z := by
      have hre : (fun w ↦ ‖f w‖ ^ 2) = fun w ↦ Complex.reCLM (f w * conj (f w)) := by
        ext w
        rw [Complex.reCLM_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hre]
      have hf2 : ContDiffAt ℝ 2 f z := (han.contDiffAt (n := 2)).restrict_scalars ℝ
      exact Complex.reCLM.contDiff.contDiffAt.comp z
        (hf2.mul (Complex.conjCLE.contDiff.contDiffAt.comp z hf2))
    have hpos : 0 < ‖f z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hfz)
    have hlog_sq : ContDiffAt ℝ 2 (fun w ↦ (1 / 2 : ℝ) * Real.log (‖f w‖ ^ 2)) z :=
      contDiffAt_const.mul (hsq.log hpos.ne')
    refine hlog_sq.congr_of_eventuallyEq ?_
    have hf_cont : ContinuousAt f z := han.continuousAt
    filter_upwards [hf_cont.eventually_ne hfz] with w hfw
    rw [Real.log_pow, Nat.cast_ofNat]
    ring
  let F : ℝ → ℝ := fun s ↦ Real.log (1 - s)
  let q : ℂ → ℝ := fun w ↦ ‖w‖ ^ 2
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hF_cd : ContDiffAt ℝ 2 F (q z) :=
    (Real.contDiffAt_log.mpr h1z.ne').comp (q z) (contDiffAt_const.sub contDiffAt_id)
  have hq_cd : ContDiffAt ℝ 2 q z := by
    have hre : q = fun w ↦ w.re ^ 2 + w.im ^ 2 := by
      ext w; dsimp only [q]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hre]
    exact ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).contDiffAt
  have hF_d1 : ∀ s < 1, deriv F s = -(1 - s)⁻¹ := fun s hs ↦ by
    have hd := (Real.hasDerivAt_log (sub_pos.mpr hs).ne').comp s
      ((hasDerivAt_id s).const_sub (1 : ℝ))
    exact (hd.congr_deriv (by simp)).deriv
  have hF_d1z : deriv F (q z) = -(1 - ‖z‖ ^ 2)⁻¹ := hF_d1 (q z) (by linarith)
  have hF_d2z : deriv (deriv F) (q z) = -(1 - ‖z‖ ^ 2) ^ (-2 : ℤ) := by
    have hev_d : deriv F =ᶠ[𝓝 (q z)] fun s : ℝ ↦ -(1 - s)⁻¹ := by
      filter_upwards [Iio_mem_nhds (show q z < 1 by dsimp only [q]; linarith)] with s hs
      exact hF_d1 s hs
    rw [hev_d.deriv_eq]
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) (q z) := by
      simpa using (hasDerivAt_id (q z)).const_sub (1 : ℝ)
    have hd := (hsub.inv h1z.ne').neg
    refine hd.deriv.trans ?_
    rw [zpow_neg, zpow_two]
    ring
  have hq_grad : ∇ q z = (2 : ℝ) • z := by
    simpa [q] using TauCeti.gradient_norm_sq_sub (0 : ℂ) z
  have hq_lap : Δ q z = 4 := by
    dsimp only [q]
    rw [TauCeti.laplacian_norm_sq z, Complex.finrank_real_complex]
    norm_num
  have hΔ_logw : Δ (F ∘ q) z = -4 / (1 - ‖z‖ ^ 2) ^ 2 := by
    rw [ContDiffAt.laplacian_comp hF_cd hq_cd, hF_d2z, hF_d1z, hq_grad, hq_lap,
      norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow, zpow_neg, zpow_two]
    norm_num
    field_simp [h1z.ne']
    ring
  have hcd_logw : ContDiffAt ℝ 2 (F ∘ q) z := hF_cd.comp z hq_cd
  have hev_log : (fun w ↦ Real.log (‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (β + 2))) =ᶠ[𝓝 z]
      (fun w ↦ p • Real.log ‖f w‖ + (β + 2) • (F ∘ q) w) := by
    filter_upwards [han.continuousAt.eventually_ne hfz, isOpen_ball.mem_nhds hz] with w hfw hwb
    have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hwb, norm_nonneg w]
    dsimp only [smul_eq_mul, Function.comp_apply, F, q]
    rw [Real.log_mul (Real.rpow_pos_of_pos (norm_pos_iff.mpr hfw) _).ne'
      (Real.rpow_pos_of_pos h1w _).ne',
      Real.log_rpow (norm_pos_iff.mpr hfw), Real.log_rpow h1w]
  have hev_lap : ∀ {g₁ g₂ : ℂ → ℝ}, g₁ =ᶠ[𝓝 z] g₂ → Δ g₁ z = Δ g₂ z := fun {g₁ g₂} h ↦ by
    have hfd : fderiv ℝ g₁ =ᶠ[𝓝 z] fderiv ℝ g₂ := Filter.EventuallyEq.fderiv h
    simp only [TauCeti.laplacian_eq_traceL]
    rw [hfd.fderiv_eq]
  have hadd : Δ (fun y ↦ p • Real.log ‖f y‖ + (β + 2) • (F ∘ q) y) z =
      Δ (fun y ↦ p • Real.log ‖f y‖) z + Δ (fun y ↦ (β + 2) • (F ∘ q) y) z :=
    (hcd_logf.const_smul p).laplacian_add (hcd_logw.const_smul (β + 2))
  have hsm1 : Δ (fun y ↦ p • Real.log ‖f y‖) z = p • Δ (fun w ↦ Real.log ‖f w‖) z :=
    InnerProductSpace.laplacian_smul p hcd_logf
  have hsm2 : Δ (fun y ↦ (β + 2) • (F ∘ q) y) z = (β + 2) • Δ (F ∘ q) z :=
    InnerProductSpace.laplacian_smul (β + 2) hcd_logw
  rw [hev_lap hev_log, hadd, hsm1, hsm2, hΔ_logf, hΔ_logw, smul_zero, zero_add, smul_eq_mul]
  ring

/-- **Cutoff Gauss–Green boundary integral on positive regular superlevel sets**: for `0 < p`,
`-1 < β`, `0 < δ`, `f` holomorphic on `Metric.ball (0 : ℂ) 1` belonging to
`MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure β)`, writing
`u = (ball (0 : ℂ) 1).indicator (fun z ↦ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2))`, there exists a
smooth compactly supported function `u_cut : ℂ → ℝ` agreeing with `u` on a neighborhood of
`{z ∈ ball (0 : ℂ) 1 | δ ≤ u z}` such that for every regular level `t ≥ δ`:
1. `{z | t < u_cut z} = {z ∈ ball (0 : ℂ) 1 | t < u z}`;
2. `∫ z in {w | u_cut w = t}, ‖∇ u_cut z‖ ∂μHE[1] =
    (β + 2) * t * HyperbolicGeometry.diskHypArea {w | t < u_cut w}`. -/
theorem exists_cutoff_log_superlevel_gaussGreen {p β δ : ℝ} (hp : 0 < p) (hβ : -1 < β)
    (hδ : 0 < δ) {f : ℂ → ℂ} (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_lp : MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure β)) :
    let u : ℂ → ℝ :=
      (ball (0 : ℂ) 1).indicator (fun z ↦ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2))
    ∃ u_cut : ℂ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) u_cut ∧
      HasCompactSupport u_cut ∧
      tsupport u_cut ⊆ ball (0 : ℂ) 1 ∧
      (∀ z, 0 ≤ u_cut z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, u_cut z ≤ u z) ∧
      (∀ t : ℝ, δ ≤ t → {z | t < u_cut z} = {z ∈ ball (0 : ℂ) 1 | t < u z}) ∧
      (∀ t : ℝ, δ ≤ t → (∀ z, u_cut z = t → fderiv ℝ u_cut z ≠ 0) →
        ∫ z in {w | u_cut w = t}, ‖∇ u_cut z‖ ∂μHE[1] =
          (β + 2) * t * HyperbolicGeometry.diskHypArea {w | t < u_cut w}) := by
  classical
  intro u
  let u₀ : ℂ → ℝ := fun z ↦ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)
  let K : Set ℂ := {z ∈ ball (0 : ℂ) 1 | δ ≤ u₀ z}
  let V : Set ℂ := {z ∈ ball (0 : ℂ) 1 | δ / 2 < u₀ z}
  have hK_comp : IsCompact K := isCompact_superlevel_norm_rpow_mul_weight hp hβ hδ hf_holo hf_lp
  have hu₀_cont : ContinuousOn u₀ (ball (0 : ℂ) 1) :=
    ((hf_holo.continuousOn.norm).rpow_const fun _ _ ↦ Or.inr hp.le).mul
      ((continuous_const.sub (continuous_norm.pow 2)).continuousOn.rpow_const fun z hz ↦
        Or.inl (ne_of_gt (show 0 < 1 - ‖z‖ ^ 2 by
          nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z])))
  have hV_open : IsOpen V := ContinuousOn.isOpen_inter_preimage hu₀_cont isOpen_ball isOpen_Ioi
  have hK_sub_V : K ⊆ V := fun z ⟨hzB, hzd⟩ ↦ ⟨hzB, by linarith⟩
  have hV_sub_B : V ⊆ ball (0 : ℂ) 1 := fun _ hz ↦ hz.1
  obtain ⟨χ, hχ_cd, hχ_ran, hχ_one, hχ_hc, hχ_supp⟩ :=
    hK_comp.exists_contDiff_cutoff hV_open hK_sub_V
  have hu₀_cd_on : ∀ z ∈ V, ContDiffAt ℝ (⊤ : ℕ∞) u₀ z ∧ 0 < u₀ z ∧ f z ≠ 0 := fun z hzV ↦ by
    have hzB : z ∈ ball (0 : ℂ) 1 := hzV.1
    have hzd : δ / 2 < u₀ z := hzV.2
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hzB, norm_nonneg z]
    have hfz : f z ≠ 0 := by
      intro h0
      have : u₀ z = 0 := by simp [u₀, h0, Real.zero_rpow hp.ne']
      linarith
    have han : AnalyticAt ℂ f z := (hf_holo.analyticOnNhd isOpen_ball) z hzB
    have hfz_cd : ContDiffAt ℝ (⊤ : ℕ∞) f z :=
      (han.contDiffAt (n := (⊤ : ℕ∞))).restrict_scalars ℝ
    have hsq_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ ‖f w‖ ^ 2) z := by
      have hre : (fun w ↦ ‖f w‖ ^ 2) = fun w ↦ Complex.reCLM (f w * conj (f w)) := by
        ext w
        rw [Complex.reCLM_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hre]
      exact Complex.reCLM.contDiff.contDiffAt.comp z
        (hfz_cd.mul (Complex.conjCLE.contDiff.contDiffAt.comp z hfz_cd))
    have hfp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ ‖f w‖ ^ p) z := by
      have hrp := hsq_cd.rpow_const_of_ne (sq_pos_of_pos (norm_pos_iff.mpr hfz)).ne' (p := p / 2)
      refine hrp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
      dsimp only
      rw [← Real.rpow_natCast ‖f w‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    have hw_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ (1 - ‖w‖ ^ 2) ^ (β + 2)) z := by
      have hq : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ ↦ 1 - (w.re ^ 2 + w.im ^ 2)) z :=
        contDiffAt_const.sub ((Complex.reCLM.contDiff.pow 2).add
          (Complex.imCLM.contDiff.pow 2)).contDiffAt
      have hq_eq : (fun w : ℂ ↦ 1 - ‖w‖ ^ 2) = fun w : ℂ ↦ 1 - (w.re ^ 2 + w.im ^ 2) := by
        ext w; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hq_eq' : (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ (β + 2)) =
          fun w : ℂ ↦ (1 - (w.re ^ 2 + w.im ^ 2)) ^ (β + 2) := by
        ext w; rw [congrFun hq_eq w]
      rw [hq_eq']
      have h1z_re : 1 - (z.re ^ 2 + z.im ^ 2) ≠ 0 := by
        have := congrFun hq_eq z
        simpa [this] using h1z.ne'
      exact hq.rpow_const_of_ne h1z_re (p := β + 2)
    exact ⟨hfp_cd.mul hw_cd, by linarith, hfz⟩
  let u_cut : ℂ → ℝ := fun z ↦ if z ∈ V then χ z * u₀ z else 0
  let ψ : ℂ → ℝ := fun z ↦ if z ∈ V then χ z * Real.log (u₀ z) else 0
  have hu_cut_cd : ContDiff ℝ (⊤ : ℕ∞) u_cut := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzV : z ∈ V
    · have hev : u_cut =ᶠ[𝓝 z] fun w ↦ χ w * u₀ w :=
        eventually_nhds_iff.mpr ⟨V, fun w hw ↦ by simp [u_cut, hw], hV_open, hzV⟩
      exact (hχ_cd.contDiffAt.mul (hu₀_cd_on z hzV).1).congr_of_eventuallyEq hev
    · have hz_nts : z ∉ tsupport χ := fun hts ↦ hzV (hχ_supp hts)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz_nts] with w hw
      have hχ0 : χ w = 0 := image_eq_zero_of_notMem_tsupport hw
      by_cases hwV : w ∈ V <;> simp [u_cut, hwV, hχ0]
  have hu_cut_supp : tsupport u_cut ⊆ tsupport χ := by
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closure
    by_contra hz_nts
    apply hz
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz_nts
    by_cases hzV : z ∈ V <;> simp [u_cut, hzV, hχ0]
  have hu_cut_hc : HasCompactSupport u_cut :=
    HasCompactSupport.of_support_subset_isCompact hχ_hc.isCompact
      ((subset_tsupport u_cut).trans hu_cut_supp)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzV : z ∈ V
    · have hev : ψ =ᶠ[𝓝 z] fun w ↦ χ w * Real.log (u₀ w) :=
        eventually_nhds_iff.mpr ⟨V, fun w hw ↦ by simp [ψ, hw], hV_open, hzV⟩
      have hlog_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ Real.log (u₀ w)) z :=
        (Real.contDiffAt_log.mpr (hu₀_cd_on z hzV).2.1.ne').comp z (hu₀_cd_on z hzV).1
      exact (hχ_cd.contDiffAt.mul hlog_cd).congr_of_eventuallyEq hev
    · have hz_nts : z ∉ tsupport χ := fun hts ↦ hzV (hχ_supp hts)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz_nts] with w hw
      have hχ0 : χ w = 0 := image_eq_zero_of_notMem_tsupport hw
      by_cases hwV : w ∈ V <;> simp [ψ, hwV, hχ0]
  have hψ_supp : tsupport ψ ⊆ tsupport χ := by
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closure
    by_contra hz_nts
    apply hz
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz_nts
    by_cases hzV : z ∈ V <;> simp [ψ, hzV, hχ0]
  have hψ_hc : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact hχ_hc.isCompact
      ((subset_tsupport ψ).trans hψ_supp)
  have hu_cut_nn : ∀ z, 0 ≤ u_cut z := fun z ↦ by
    by_cases hzV : z ∈ V
    · simp only [u_cut, hzV, ↓reduceIte]
      exact mul_nonneg (hχ_ran (mem_range_self z)).1 (hu₀_cd_on z hzV).2.1.le
    · simp [u_cut, hzV]
  have hu_cut_le : ∀ z ∈ ball (0 : ℂ) 1, u_cut z ≤ u z := fun z hzB ↦ by
    simp only [u, indicator_of_mem hzB]
    by_cases hzV : z ∈ V
    · simp only [u_cut, hzV, ↓reduceIte]
      exact mul_le_of_le_one_left (hu₀_cd_on z hzV).2.1.le (hχ_ran (mem_range_self z)).2
    · simp only [u_cut, hzV, ↓reduceIte]
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (by nlinarith [mem_ball_zero_iff.mp hzB, norm_nonneg z]) _)
  have hlevel_eq : ∀ t : ℝ, δ ≤ t → {z | t < u_cut z} = {z ∈ ball (0 : ℂ) 1 | t < u z} := by
    intro t ht
    ext z
    simp only [mem_ofPred_eq]
    constructor
    · intro htz
      have hzV : z ∈ V := by
        by_contra hnv
        have : u_cut z = 0 := by simp [u_cut, hnv]
        linarith
      have hzu : t < u₀ z := by
        have h1 := hu_cut_le z hzV.1
        simp only [u, indicator_of_mem hzV.1] at h1
        exact htz.trans_le h1
      exact ⟨hzV.1, by simpa [u, indicator_of_mem hzV.1] using hzu⟩
    · rintro ⟨hzB, htu⟩
      have hzu : t < u₀ z := by simpa [u, indicator_of_mem hzB] using htu
      have hzK : z ∈ K := ⟨hzB, ht.trans hzu.le⟩
      have hχ1 : χ z = 1 := hχ_one hzK |> interior_subset
      have hzV : z ∈ V := hK_sub_V hzK
      simpa [u_cut, hzV, hχ1] using hzu
  refine ⟨u_cut, hu_cut_cd, hu_cut_hc, hu_cut_supp.trans (hχ_supp.trans hV_sub_B),
    hu_cut_nn, hu_cut_le, hlevel_eq, fun t ht hreg ↦ ?_⟩
  have ht0 : 0 < t := hδ.trans_le ht
  let v_t : ℂ → ℝ := fun z ↦ (2 / t) * (u_cut z - t)
  have hv_cd : ContDiff ℝ 2 v_t :=
    contDiff_const.mul ((hu_cut_cd.of_le (by simp)).sub contDiff_const)
  have hv_comp : IsCompact {z | -1 ≤ v_t z} := by
    refine IsCompact.of_isClosed_subset hu_cut_hc.isCompact
      (isClosed_le continuous_const hv_cd.continuous) fun z hz ↦ ?_
    by_contra hnts
    have h0 : u_cut z = 0 := image_eq_zero_of_notMem_tsupport hnts
    have hv2 : v_t z = -2 := by simp [v_t, h0, div_mul_cancel₀ _ ht0.ne']
    rw [mem_ofPred_eq, hv2] at hz
    linarith
  have hv_reg : ∀ z, v_t z = 0 → fderiv ℝ v_t z ≠ 0 := fun z hz ↦ by
    have huz : u_cut z = t := by
      have : (2 / t) * (u_cut z - t) = 0 := hz
      rcases mul_eq_zero.mp this with hc0 | hs0
      · exfalso; exact (div_pos zero_lt_two ht0).ne' hc0
      · linarith
    have hfd_eq : fderiv ℝ v_t z = (2 / t) • fderiv ℝ u_cut z := by
      have hu_at : HasFDerivAt u_cut (fderiv ℝ u_cut z) z :=
        (hu_cut_cd.differentiable (by simp) z).hasFDerivAt
      exact (((hu_at.sub (hasFDerivAt_const t z)).const_mul (2 / t))).fderiv.trans (by simp)
    rw [hfd_eq]
    exact smul_ne_zero (div_pos zero_lt_two ht0).ne' (hreg z huz)
  have hset_eq : {z | 0 < v_t z} = {z | t < u_cut z} := by
    ext z
    simp only [mem_ofPred_eq, v_t, mul_pos_iff_of_pos_left (div_pos zero_lt_two ht0), sub_pos]
  have hlfp :
      PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn volume ⊤ {z | t < u_cut z} := by
    rw [← hset_eq]
    exact (TauCeti.isC2BoundedDomain_setOf_pos hv_cd hv_comp hv_reg).2.2.1
  have hfr_eq : frontier {z | t < u_cut z} = {z | u_cut z = t} :=
    hu_cut_cd.continuous.frontier_setOf_lt_eq_of_fderiv_ne_zero hreg
  have hmem_K : ∀ z, t ≤ u_cut z → z ∈ K := fun z htz ↦ by
    have hzV : z ∈ V := by
      by_contra hnv
      have : u_cut z = 0 := by simp [u_cut, hnv]
      linarith
    have hle : u_cut z ≤ u₀ z := by simpa [u, indicator_of_mem hzV.1] using hu_cut_le z hzV.1
    exact ⟨hzV.1, ht.trans (htz.trans hle)⟩
  have hnbhd_eq : ∀ z ∈ K,
      ψ =ᶠ[𝓝 z] (fun w ↦ Real.log (u₀ w)) ∧ u_cut =ᶠ[𝓝 z] u₀ := fun z hzK ↦ by
    have hχ_nhd : interior (χ ⁻¹' {1}) ∈ 𝓝 z := isOpen_interior.mem_nhds (hχ_one hzK)
    have hV_nhd : V ∈ 𝓝 z := hV_open.mem_nhds (hK_sub_V hzK)
    refine ⟨?_, ?_⟩
    · filter_upwards [hχ_nhd, hV_nhd] with w hwχ hwV
      have h1 : χ w = 1 := interior_subset hwχ
      simp [ψ, hwV, h1]
    · filter_upwards [hχ_nhd, hV_nhd] with w hwχ hwV
      have h1 : χ w = 1 := interior_subset hwχ
      simp [u_cut, hwV, h1]
  let φ : ℂ → ℂ := ∇ ψ
  have hφ_cd : ContDiff ℝ 1 φ := hψ_cd.gradient_right (by norm_num)
  have hφ_hc : HasCompactSupport φ := hψ_hc.gradient
  have hgg := hlfp.integral_trace_fderiv_eq_integral_inner_outerNormal hφ_cd hφ_hc
    (fun _ _ ↦ trivial)
  have hlhs_eq :
      ∫ z in {w | t < u_cut w}, LinearMap.trace ℝ ℂ (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ) =
        -(β + 2) * HyperbolicGeometry.diskHypArea {w | t < u_cut w} := by
    have hcongr :
        ∫ z in {w | t < u_cut w}, LinearMap.trace ℝ ℂ (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ) =
          ∫ z in {w | t < u_cut w}, -(4 * (β + 2)) / (1 - ‖z‖ ^ 2) ^ 2 := by
      refine setIntegral_congr_fun (isOpen_lt continuous_const hu_cut_cd.continuous).measurableSet
        fun z hz ↦ ?_
      have hzK : z ∈ K := hmem_K z (le_of_lt hz)
      have htr : LinearMap.trace ℝ ℂ (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ) = Δ ψ z := by
        have h := TauCeti.laplacian_eq_trace_iteratedGradientChain_one ψ z
        rw [TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero] at h
        exact h.symm
      have hev_ψ := (hnbhd_eq z hzK).1
      have hlap_eq : Δ ψ z = Δ (fun w ↦ Real.log (u₀ w)) z := by
        simp only [TauCeti.laplacian_eq_traceL]
        rw [hev_ψ.fderiv.fderiv_eq]
      rw [htr, hlap_eq]
      exact laplacian_log_norm_rpow_mul_weight hf_holo hzK.1 (hu₀_cd_on z (hK_sub_V hzK)).2.2
    rw [hcongr, HyperbolicGeometry.diskHypArea_def]
    have hinter : {w | t < u_cut w} ∩ (HyperbolicGeometry.diskOpen : Set ℂ) =
        {w | t < u_cut w} := by
      rw [HyperbolicGeometry.diskOpen_def]
      exact inter_eq_left.mpr fun z hz ↦ (hmem_K z (le_of_lt hz)).1
    rw [hinter, ← integral_const_mul]
    refine setIntegral_congr_fun (isOpen_lt continuous_const hu_cut_cd.continuous).measurableSet
      fun z _ ↦ ?_
    ring
  have hrhs_eq :
      ∫ z in TauCeti.reducedBoundary volume ⊤ {w | t < u_cut w},
          ⟪φ z, TauCeti.outerNormal volume ⊤ {w | t < u_cut w} z⟫_ℝ ∂μHE[1] =
        -t⁻¹ * ∫ z in {w | u_cut w = t}, ‖∇ u_cut z‖ ∂μHE[1] := by
    have hred_eq : TauCeti.reducedBoundary volume ⊤ {w | t < u_cut w} = {w | u_cut w = t} := by
      refine Subset.antisymm (TauCeti.reducedBoundary_subset_frontier.trans hfr_eq.subset)
        fun z hz ↦ ?_
      rw [← hset_eq]
      have hz_fr : z ∈ frontier {w | 0 < v_t w} := by rwa [hset_eq, hfr_eq]
      exact (TauCeti.outerNormal_setOf_pos (by simp [Complex.finrank_real_complex])
        hv_cd hv_comp hv_reg hz_fr).1
    have hcongr_out :
        ∫ z in TauCeti.reducedBoundary volume ⊤ {w | t < u_cut w},
            ⟪φ z, TauCeti.outerNormal volume ⊤ {w | t < u_cut w} z⟫_ℝ ∂μHE[1] =
          ∫ z in {w | u_cut w = t}, -t⁻¹ * ‖∇ u_cut z‖ ∂μHE[1] := by
      rw [hred_eq]
      refine setIntegral_congr_fun (isClosed_eq hu_cut_cd.continuous continuous_const).measurableSet
        fun z (hz : u_cut z = t) ↦ ?_
      have hz_fr : z ∈ frontier {w | 0 < v_t w} := by rwa [hset_eq, hfr_eq]
      have hout := (TauCeti.outerNormal_setOf_pos (by simp [Complex.finrank_real_complex])
        hv_cd hv_comp hv_reg hz_fr).2
      rw [hset_eq] at hout
      rw [hout]
      have hgrad_vt : ∇ v_t z = (2 / t) • ∇ u_cut z := by
        have h1 : fderiv ℝ v_t z = (2 / t) • fderiv ℝ u_cut z := by
          have hu_at : HasFDerivAt u_cut (fderiv ℝ u_cut z) z :=
            (hu_cut_cd.differentiable (by simp) z).hasFDerivAt
          exact (((hu_at.sub (hasFDerivAt_const t z)).const_mul (2 / t))).fderiv.trans (by simp)
        simp only [gradient, h1, map_smul]
      have hout_u : -‖∇ v_t z‖⁻¹ • ∇ v_t z = -‖∇ u_cut z‖⁻¹ • ∇ u_cut z := by
        rw [hgrad_vt, norm_smul, Real.norm_of_nonneg (div_pos zero_lt_two ht0).le, mul_inv,
          smul_smul]
        congr 1
        field_simp [(div_pos zero_lt_two ht0).ne']
      have hgrad_φ : φ z = t⁻¹ • ∇ u_cut z := by
        have hzK : z ∈ K := hmem_K z hz.ge
        have hev_eq : ψ =ᶠ[𝓝 z] fun w ↦ Real.log (u_cut w) :=
          (hnbhd_eq z hzK).1.trans ((hnbhd_eq z hzK).2.symm.fun_comp Real.log)
        have hgrad_fd : ∇ ψ z = ∇ (fun w ↦ Real.log (u_cut w)) z := by
          simp only [gradient, hev_eq.fderiv_eq]
        have hu_grad : HasGradientAt u_cut (∇ u_cut z) z :=
          (hu_cut_cd.differentiable (by simp) z).hasFDerivAt.hasGradientAt
        have hlog_grad :=
          (Real.hasDerivAt_log (by rw [hz]; exact ht0.ne')).comp_hasGradientAt hu_grad
        have hcomp : (fun w ↦ Real.log (u_cut w)) = Real.log ∘ u_cut := rfl
        rw [show φ z = ∇ ψ z from rfl, hgrad_fd, hcomp, hlog_grad.gradient, hz]
      rw [hout_u, hgrad_φ, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hnorm_ne : ‖∇ u_cut z‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (TauCeti.gradient_eq_zero_iff.not.mpr (hreg z hz))
      field_simp [ht0.ne', hnorm_ne]
    rw [hcongr_out, integral_const_mul]
  rw [Complex.finrank_real_complex, show (2 : ℕ) - 1 = 1 from rfl] at hgg
  rw [hlhs_eq, hrhs_eq] at hgg
  have hmul := congrArg (fun x : ℝ ↦ -t * x) hgg
  calc ∫ z in {w | u_cut w = t}, ‖∇ u_cut z‖ ∂μHE[1]
      = -t * (-t⁻¹ * ∫ z in {w | u_cut w = t}, ‖∇ u_cut z‖ ∂μHE[1]) := by
        rw [← mul_assoc, neg_mul_neg, mul_inv_cancel₀ ht0.ne', one_mul]
    _ = -t * (-(β + 2) * HyperbolicGeometry.diskHypArea {w | t < u_cut w}) := hmul.symm
    _ = (β + 2) * t * HyperbolicGeometry.diskHypArea {w | t < u_cut w} := by ring

end LogSuperlevelGaussGreen

end Complex

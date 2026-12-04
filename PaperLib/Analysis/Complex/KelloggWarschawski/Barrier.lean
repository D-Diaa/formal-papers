/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.KelloggWarschawski.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Topology.JordanCurve.Enclosure
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Topology.Separation.InvFunOn

/-!
# Warschawski Harmonic Barrier Primitives and Local $C^{1,\alpha}$ Wedge Geometry

This module establishes the geometric and potential-theoretic primitives underlying Warschawski's
uniform derivative theorem on $C^{1,\alpha}$ Jordan domains:
1. Koebe-$1/4$ and Schwarz–Pick equivalence between $\mathrm{dist}(f(z), \partial D)$ and
   $|f'(z)|(1 - |z|^2)$ throughout $\mathbb{D}$ (`Complex.infDist_compl_bounds_of_biholomorph`).
2. Explicit Warschawski harmonic barrier primitives
   $z \mapsto \mathrm{Im}\,z + \sigma\,\mathrm{Re}((-i z)^p)$ ($1 < p \le 5/4$) on slit cones
   together with boundary cosine negativity bounds.
3. Uniform local $C^{1,\alpha}$ graph/wedge coordinates at every boundary point $w_0 \in \partial D$
   (`Complex.exists_local_wedge_of_isCkHolderJordanDomain`) and inward-normal alignment of
   closest-boundary-point rays (`Complex.closest_frontier_point_eq_inward_normal`).

## Main declarations

* `Complex.infDist_compl_bounds_of_biholomorph`: Koebe-$1/4$ and Schwarz–Pick two-sided bounds on
  `Metric.infDist (f z) Dᶜ`.
* `Complex.exists_local_wedge_of_isCkHolderJordanDomain`: uniform local $C^{1,\alpha}$ wedge
  coordinates at every point of `frontier D`.
* `Complex.closest_frontier_point_eq_inward_normal`: inward-normal alignment of closest-boundary
  rays on $C^{1,\alpha}$ Jordan domains.
-/

@[expose] public section

open Filter InnerProductSpace Laplacian Metric Real Set Topology
open scoped Real

namespace Complex

/-! ### Section 1: Koebe-1/4 and Schwarz–Pick interior distance–derivative equivalence -/

/-- **Koebe-1/4 and Schwarz–Pick distance–derivative equivalence.**
For any biholomorphism `f : ball 0 1 → D` onto an open set `D ⊆ ℂ` with `Dᶜ.Nonempty`, every
`z ∈ ball 0 1` satisfies
`(1 / 4) * ‖deriv f z‖ * (1 - ‖z‖ ^ 2) ≤ infDist (f z) Dᶜ ≤ ‖deriv f z‖ * (1 - ‖z‖ ^ 2)`. -/
theorem infDist_compl_bounds_of_biholomorph {D : Set ℂ} (hD_open : IsOpen D)
    {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hbij : BijOn f (ball (0 : ℂ) 1) D) (hDc_ne : Dᶜ.Nonempty)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 / 4 : ℝ) * ‖deriv f z‖ * (1 - ‖z‖ ^ 2) ≤ Metric.infDist (f z) Dᶜ ∧
      Metric.infDist (f z) Dᶜ ≤ ‖deriv f z‖ * (1 - ‖z‖ ^ 2) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hdf_ne : deriv f z ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hd isOpen_ball hbij.injOn hz
  have hdf_pos : 0 < ‖deriv f z‖ := norm_pos_iff.mpr hdf_ne
  have hlow : (1 / 4 : ℝ) * ‖deriv f z‖ * (1 - ‖z‖ ^ 2) ≤ Metric.infDist (f z) Dᶜ := by
    let φ : ℂ → ℂ := fun ζ ↦ (ζ + z) / (1 + starRingEnd ℂ z * ζ)
    have hden_ne : ∀ ζ ∈ ball (0 : ℂ) 1, (1 : ℂ) + starRingEnd ℂ z * ζ ≠ 0 := fun ζ hζ h0 ↦ by
      have h1 : ‖starRingEnd ℂ z * ζ‖ < 1 := by
        rw [norm_mul, Complex.norm_conj]
        nlinarith [mem_ball_zero_iff.mp hζ, norm_nonneg z, norm_nonneg ζ]
      have h2 : (1 : ℝ) = ‖starRingEnd ℂ z * ζ‖ := by
        have := congrArg norm (eq_neg_of_add_eq_zero_right h0)
        simpa using this.symm
      linarith
    have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun ζ hζ ↦ by
      rw [mem_ball_zero_iff, norm_div]
      have hne := hden_ne ζ hζ
      rw [div_lt_one (norm_pos_iff.mpr hne)]
      have hsq : ‖ζ + z‖ ^ 2 < ‖(1 : ℂ) + starRingEnd ℂ z * ζ‖ ^ 2 := by
        have hdiff : ‖(1 : ℂ) + starRingEnd ℂ z * ζ‖ ^ 2 - ‖ζ + z‖ ^ 2 =
            (1 - ‖z‖ ^ 2) * (1 - ‖ζ‖ ^ 2) := by
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul,
            Complex.normSq_conj, map_one, one_mul, mul_re, conj_re, conj_im]
          ring
        have hζ2 : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hζ, norm_nonneg ζ]
        linarith [mul_pos h1z2 hζ2]
      nlinarith [norm_nonneg (ζ + z), norm_nonneg ((1 : ℂ) + starRingEnd ℂ z * ζ)]
    have hzz : starRingEnd ℂ z * z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
      rw [mul_comm, Complex.mul_conj']
    have hφ_inj : InjOn φ (ball (0 : ℂ) 1) := fun ζ₁ hζ₁ ζ₂ hζ₂ heq ↦ by
      dsimp [φ] at heq
      rw [div_eq_div_iff (hden_ne ζ₁ hζ₁) (hden_ne ζ₂ hζ₂)] at heq
      have hfac : (ζ₁ - ζ₂) * ((1 : ℂ) - ((‖z‖ : ℝ) : ℂ) ^ 2) = 0 := by
        have hlin : (ζ₁ + z) * (1 + starRingEnd ℂ z * ζ₂) -
            (ζ₂ + z) * (1 + starRingEnd ℂ z * ζ₁) =
            (ζ₁ - ζ₂) * (1 - starRingEnd ℂ z * z) := by ring
        have h0 := sub_eq_zero.mpr heq
        rw [hlin, hzz] at h0; exact h0
      have h1ne : (1 : ℂ) - ((‖z‖ : ℝ) : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1z2.ne'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right h1ne)
    have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
      (differentiableOn_id.add (differentiableOn_const z)).div
        ((differentiableOn_const 1).add ((differentiableOn_const _).mul differentiableOn_id))
        hden_ne
    have hφ0_deriv : HasDerivAt φ ((1 : ℂ) - ((‖z‖ : ℝ) : ℂ) ^ 2) 0 := by
      have h1 : HasDerivAt (fun ζ : ℂ ↦ ζ + z) 1 0 := (hasDerivAt_id 0).add_const z
      have h2 : HasDerivAt (fun ζ : ℂ ↦ (1 : ℂ) + starRingEnd ℂ z * ζ) (starRingEnd ℂ z) 0 := by
        simpa using ((hasDerivAt_id 0).const_mul (starRingEnd ℂ z)).const_add 1
      have hdq := h1.div h2 (by simp)
      refine hdq.congr_deriv ?_
      have hzz' : z * starRingEnd ℂ z = ((‖z‖ : ℝ) : ℂ) ^ 2 := Complex.mul_conj' z
      simp [hzz']
    let c : ℂ := deriv f z * ((1 : ℂ) - ((‖z‖ : ℝ) : ℂ) ^ 2)
    have hc_ne : c ≠ 0 := mul_ne_zero hdf_ne (by exact_mod_cast h1z2.ne')
    let g : ℂ → ℂ := fun ζ ↦ (f (φ ζ) - f z) / c
    have hg_sch : IsSchlicht g := by
      refine isSchlicht_iff.mpr ⟨?_, ?_, by simp [g, φ], ?_⟩
      · exact ((hd.comp hφ_diff hφ_maps).sub (differentiableOn_const _)).div_const c
      · intro ζ₁ hζ₁ ζ₂ hζ₂ heq
        have heq' : f (φ ζ₁) = f (φ ζ₂) := by
          have hsub : f (φ ζ₁) - f z = f (φ ζ₂) - f z :=
            mul_right_cancel₀ (inv_ne_zero hc_ne) (by simpa [g, div_eq_mul_inv] using heq)
          exact sub_left_injective hsub
        exact hφ_inj hζ₁ hζ₂ (hbij.injOn (hφ_maps hζ₁) (hφ_maps hζ₂) heq')
      · have hfz : HasDerivAt f (deriv f z) (φ 0) := by
          simpa [φ] using (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
        have hcomp : HasDerivAt g (deriv f z * ((1 : ℂ) - ((‖z‖ : ℝ) : ℂ) ^ 2) / c) 0 := by
          simpa [Function.comp_def, g] using ((hfz.comp 0 hφ0_deriv).sub_const (f z)).div_const c
        rw [hcomp.deriv, div_self hc_ne]
    have hball_sub : Metric.ball (f z) ((1 / 4 : ℝ) * ‖deriv f z‖ * (1 - ‖z‖ ^ 2)) ⊆ D := by
      intro w hw
      rw [mem_ball_iff_norm] at hw
      have hc_norm : ‖c‖ = ‖deriv f z‖ * (1 - ‖z‖ ^ 2) := by
        rw [norm_mul, show ((1 : ℂ) - ((‖z‖ : ℝ) : ℂ) ^ 2) = (((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) by
          push_cast; ring, Complex.norm_real, Real.norm_of_nonneg h1z2.le]
      have hwc : (w - f z) / c ∈ Metric.ball (0 : ℂ) (1 / 4) := by
        rw [mem_ball_zero_iff, norm_div, hc_norm, div_lt_iff₀ (mul_pos hdf_pos h1z2)]
        linarith
      obtain ⟨ζ, hζ, hζeq⟩ := ball_one_fourth_subset_image_of_isSchlicht hg_sch hwc
      have hfw : f (φ ζ) = w := by
        have := mul_right_cancel₀ (inv_ne_zero hc_ne) (by simpa [g, div_eq_mul_inv] using hζeq)
        linear_combination this
      rw [← hfw]; exact hbij.mapsTo (hφ_maps hζ)
    exact (Metric.le_infDist hDc_ne).mpr fun w hw ↦ by
      by_contra hlt; push Not at hlt
      exact hw (hball_sub (mem_ball.mpr (by rwa [dist_comm])))
  have hup : Metric.infDist (f z) Dᶜ ≤ ‖deriv f z‖ * (1 - ‖z‖ ^ 2) := by
    set R : ℝ := Metric.infDist (f z) Dᶜ
    have hR_pos : 0 < R :=
      (hD_open.isClosed_compl.notMem_iff_infDist_pos hDc_ne).mp fun h ↦ h (hbij.mapsTo hz)
    let finv : ℂ → ℂ := Function.invFunOn f (ball (0 : ℂ) 1)
    have hfinv_diff : DifferentiableOn ℂ finv D := by
      have h1 := DifferentiableOn.invFunOn hd isOpen_ball hbij.injOn
      rwa [hbij.image_eq] at h1
    have hfinv_maps : MapsTo finv D (ball (0 : ℂ) 1) := fun w hw ↦
      Function.invFunOn_mem (hbij.surjOn hw)
    have hball_D : ball (f z) R ⊆ D := Metric.ball_infDist_compl_subset
    let h : ℂ → ℂ := fun ζ ↦ finv (f z + (R : ℂ) * ζ)
    have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
      hfinv_diff.comp ((differentiableOn_const _).add
        ((differentiableOn_const _).mul differentiableOn_id)) fun ζ hζ ↦ hball_D (by
          rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hR_pos.le]
          nlinarith [mem_ball_zero_iff.mp hζ])
    have hh_maps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun ζ hζ ↦
      hfinv_maps (hball_D (by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hR_pos.le]
        nlinarith [mem_ball_zero_iff.mp hζ]))
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hh_diff hh_maps (mem_ball_self one_pos)
    have hh0 : h 0 = z := by
      simp only [h, mul_zero, add_zero, finv]; exact hbij.injOn.leftInvOn_invFunOn hz
    rw [norm_zero, sq (0 : ℝ), mul_zero, sub_zero, div_one, hh0, div_le_one h1z2] at hsp
    have hfinv_fz : HasDerivAt finv (deriv f z)⁻¹ (f z) := by
      have hdf_at := (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hfinv_at := (hfinv_diff.differentiableAt (hD_open.mem_nhds (hbij.mapsTo hz))).hasDerivAt
      have hid : id =ᶠ[𝓝 z] finv ∘ f := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact (hbij.injOn.leftInvOn_invFunOn hw).symm
      have hcomp := (hfinv_at.comp z hdf_at).congr_of_eventuallyEq hid
      have hprod : deriv finv (f z) * deriv f z = 1 := hcomp.unique (hasDerivAt_id z)
      have hval : deriv finv (f z) = (deriv f z)⁻¹ := eq_inv_of_mul_eq_one_left hprod
      rwa [hval] at hfinv_at
    have hh0_deriv : HasDerivAt h ((deriv f z)⁻¹ * (R : ℂ)) 0 := by
      have hlin : HasDerivAt (fun ζ : ℂ ↦ f z + (R : ℂ) * ζ) (R : ℂ) 0 := by
        simpa using ((hasDerivAt_id 0).const_mul (R : ℂ)).const_add (f z)
      have hfz0 : HasDerivAt finv (deriv f z)⁻¹ (f z + (R : ℂ) * 0) := by
        simpa using hfinv_fz
      exact HasDerivAt.comp (0 : ℂ) hfz0 hlin
    rw [hh0_deriv.deriv, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hR_pos.le] at hsp
    have := mul_le_mul_of_nonneg_left hsp hdf_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hdf_pos.ne', one_mul] at this
  exact ⟨hlow, hup⟩

/-! ### Section 2: Warschawski harmonic barrier primitives -/

/-- Harmonicity of the Warschawski barrier `z ↦ z.im + σ * Re((-I * z)^p)` on the rotated slit
plane `{z : ℂ | -I * z ∈ slitPlane}`. -/
theorem harmonicOnNhd_warschawskiBarrier_slit (σ p : ℝ) :
    HarmonicOnNhd (fun z : ℂ ↦ z.im + σ * (((-Complex.I * z) ^ (p : ℂ)).re))
      {z : ℂ | -Complex.I * z ∈ Complex.slitPlane} := by
  intro z hz
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ (-Complex.I * w) ^ (p : ℂ)) z :=
    (analyticAt_const.mul analyticAt_id).cpow analyticAt_const hz
  have h2 : AnalyticAt ℂ (fun w : ℂ ↦ -Complex.I * w + (σ : ℂ) * (-Complex.I * w) ^ (p : ℂ)) z :=
    (analyticAt_const.mul analyticAt_id).add (analyticAt_const.mul h1)
  exact (harmonicAt_congr_nhds (Filter.Eventually.of_forall fun w ↦ by
    simp [add_re, mul_re])).mp h2.harmonicAt_re

private lemma re_cpow_neg_I_mul_eq (p : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ((-Complex.I * z) ^ (p : ℂ)).re = ‖z‖ ^ p * Real.cos (p * Complex.arg (-Complex.I * z)) := by
  have hne : -Complex.I * z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz
  have hnorm : ‖-Complex.I * z‖ = ‖z‖ := by simp
  rw [Complex.cpow_def_of_ne_zero hne, Complex.log, add_mul, Complex.exp_add]
  have h1 : (Complex.exp (↑(Real.log ‖-Complex.I * z‖) * ↑p)).re = ‖z‖ ^ p := by
    rw [← Complex.ofReal_mul, Complex.exp_ofReal_re, hnorm,
      Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
  have h2 : (Complex.exp (↑(Real.log ‖-Complex.I * z‖) * ↑p)).im = 0 := by
    rw [← Complex.ofReal_mul, Complex.exp_ofReal_im]
  have h3 : (Complex.exp (↑(Complex.arg (-Complex.I * z)) * Complex.I * ↑p)).re =
      Real.cos (p * Complex.arg (-Complex.I * z)) := by
    rw [show ↑(Complex.arg (-Complex.I * z)) * Complex.I * ↑p =
        ((p * Complex.arg (-Complex.I * z) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  rw [Complex.mul_re, h1, h2, h3, zero_mul, sub_zero]

private lemma norm_cpow_neg_I_mul_eq (p : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖(-Complex.I * z) ^ (p : ℂ)‖ = ‖z‖ ^ p := by
  have hne : -Complex.I * z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz
  rw [Complex.cpow_def_of_ne_zero hne, Complex.log, add_mul, Complex.norm_exp]
  have hre : (↑(Real.log ‖-Complex.I * z‖) * (p : ℂ) +
      ↑(Complex.arg (-Complex.I * z)) * Complex.I * (p : ℂ)).re = Real.log ‖z‖ * p := by simp
  rw [hre, Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

/-- Pointwise bound `|Re((-I * z)^p)| ≤ ‖z‖^p` for `0 < p`. -/
theorem abs_re_cpow_neg_I_mul_le (p : ℝ) (hp : 0 < p) (z : ℂ) :
    |((-Complex.I * z) ^ (p : ℂ)).re| ≤ ‖z‖ ^ p := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hp.ne'), Real.zero_rpow hp.ne']
  · exact (Complex.abs_re_le_norm _).trans_eq (norm_cpow_neg_I_mul_eq p hz)

/-- Continuity of `z ↦ Re((-I * z)^p)` (`0 < p`) on `insert 0 {z | -I * z ∈ slitPlane}`. -/
theorem continuous_re_cpow_neg_I_mul_on_slit_insert_zero {p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun z : ℂ ↦ ((-Complex.I * z) ^ (p : ℂ)).re)
      (insert 0 {z : ℂ | -Complex.I * z ∈ Complex.slitPlane}) := by
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε ^ (1 / p), Real.rpow_pos_of_pos hε _, fun w _ hw ↦ ?_⟩
    rw [dist_zero_right] at hw
    rw [Real.dist_eq, mul_zero, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hp.ne'),
      Complex.zero_re, sub_zero]
    calc |((-Complex.I * w) ^ (p : ℂ)).re| ≤ ‖w‖ ^ p := abs_re_cpow_neg_I_mul_le p hp w
      _ < (ε ^ (1 / p)) ^ p := Real.rpow_lt_rpow (norm_nonneg _) hw hp
      _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  · have hmem : -Complex.I * z ∈ Complex.slitPlane := by
      rcases hz with rfl | h
      · exact absurd rfl hz0
      · exact h
    have hc : ContinuousAt (fun w : ℂ ↦ (-Complex.I * w) ^ (p : ℂ)) z :=
      (continuousAt_cpow_const hmem).comp (continuousAt_const.mul continuousAt_id)
    exact (Complex.continuous_re.continuousAt.comp hc).continuousWithinAt

/-- Near the real axis (`|z.im| ≤ δ * ‖z‖`), `-I * z` lies in `slitPlane` and `Re((-I * z)^p)`
is uniformly negative for `1 < p ≤ 5 / 4`. -/
theorem warschawski_cos_bound {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 5 / 4) :
    let a : ℝ := -Real.cos (p * (Real.pi / 2))
    0 < a ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ z : ℂ, z ≠ 0 → |z.im| ≤ δ * ‖z‖ →
        -Complex.I * z ∈ Complex.slitPlane ∧
        ((-Complex.I * z) ^ (p : ℂ)).re ≤ -(a / 2) * ‖z‖ ^ p := by
  intro a
  have hpi2_lt : Real.pi / 2 < p * (Real.pi / 2) := by nlinarith [Real.pi_pos]
  have hpi_gt : p * (Real.pi / 2) < Real.pi + Real.pi / 2 := by nlinarith [Real.pi_pos]
  have ha_pos : 0 < a := by
    simp only [a, neg_pos]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt hpi2_lt hpi_gt
  have hcont_cos : ContinuousAt (fun θ : ℝ ↦ Real.cos (p * θ)) (Real.pi / 2) :=
    Real.continuous_cos.continuousAt.comp (continuousAt_const.mul continuousAt_id)
  obtain ⟨η, hη_pos, hη⟩ := (Metric.continuousAt_iff.mp hcont_cos) (a / 2) (half_pos ha_pos)
  let δ : ℝ := min (1 / 2) (min (η / 3) (1 / 4))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by norm_num))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  refine ⟨ha_pos, δ, hδ_pos, hδ_le_half, fun z hz0 him_le ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hre_ge : (1 / 2 : ℝ) * ‖z‖ ≤ |z.re| := by
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have him_half : |z.im| ≤ (1 / 2 : ℝ) * ‖z‖ :=
      him_le.trans (mul_le_mul_of_nonneg_right hδ_le_half hz_pos.le)
    have him2 : z.im ^ 2 ≤ (1 / 4 : ℝ) * ‖z‖ ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg z.im) him_half
      rw [← sq, sq_abs] at this
      calc z.im ^ 2 ≤ (1 / 2 * ‖z‖) * (1 / 2 * ‖z‖) := this
        _ = 1 / 4 * ‖z‖ ^ 2 := by ring
    nlinarith [sq_abs z.re, abs_nonneg z.re]
  have hre_ne : z.re ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hre_ge; linarith
  have hslit : -Complex.I * z ∈ Complex.slitPlane := by right; simp [hre_ne]
  refine ⟨hslit, ?_⟩
  rw [re_cpow_neg_I_mul_eq p hz0]
  set w : ℂ := -Complex.I * z
  have hw_re : w.re = z.im := by simp [w]
  have hw_norm : ‖w‖ = ‖z‖ := by simp [w]
  have hw_pos : 0 < ‖w‖ := hw_norm.symm ▸ hz_pos
  have habs_arg : |(|Complex.arg w|) - Real.pi / 2| < η := by
    have hcos_arg : Real.cos (Complex.arg w) = w.re / ‖w‖ :=
      Complex.cos_arg (norm_pos_iff.mp hw_pos)
    have hsin_eq : Real.sin (Real.pi / 2 - |Complex.arg w|) = w.re / ‖w‖ := by
      rw [Real.sin_pi_div_two_sub, Real.cos_abs, hcos_arg]
    have harg_mem : Real.pi / 2 - |Complex.arg w| ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have h1 : 0 ≤ |Complex.arg w| := abs_nonneg _
      have h2 : |Complex.arg w| ≤ Real.pi := Complex.abs_arg_le_pi w
      constructor <;> linarith
    have heq_arcsin : Real.pi / 2 - |Complex.arg w| = Real.arcsin (w.re / ‖w‖) := by
      rw [← hsin_eq, Real.arcsin_sin harg_mem.1 harg_mem.2]
    have hratio : |w.re / ‖w‖| ≤ δ := by
      rw [abs_div, abs_of_pos hw_pos, hw_re, hw_norm]
      exact (div_le_iff₀ hz_pos).mpr him_le
    have hratio_le_half : |w.re / ‖w‖| ≤ 1 / 2 := hratio.trans hδ_le_half
    have harcsin_le : |Real.arcsin (w.re / ‖w‖)| ≤ (Real.pi / 2) * |w.re / ‖w‖| := by
      set t : ℝ := Real.arcsin (w.re / ‖w‖)
      have ht_mem : |t| ≤ Real.pi / 2 := abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _,
        Real.arcsin_le_pi_div_two _⟩
      have hsin_t : Real.sin |t| = |w.re / ‖w‖| := by
        rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (ht_mem.trans (by linarith [Real.pi_pos])),
          Real.sin_arcsin (by linarith [(abs_le.mp hratio_le_half).1])
            (by linarith [(abs_le.mp hratio_le_half).2])]
      have hjo := mul_le_sin (abs_nonneg t) ht_mem
      rw [hsin_t] at hjo
      have := mul_le_mul_of_nonneg_left hjo (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
      have hsimp : Real.pi / 2 * (2 / Real.pi * |t|) = |t| := by field_simp [Real.pi_pos.ne']
      linarith
    have hpi_half_lt : Real.pi / 2 < 2 := by linarith [Real.pi_lt_four]
    rw [abs_sub_comm, heq_arcsin]
    have hδ_lt_eta : δ ≤ η / 3 := (min_le_right _ _).trans (min_le_left _ _)
    calc |Real.arcsin (w.re / ‖w‖)| ≤ (Real.pi / 2) * |w.re / ‖w‖| := harcsin_le
      _ ≤ 2 * δ := by nlinarith [abs_nonneg (w.re / ‖w‖)]
      _ < η := by linarith
  have hcos_close : |Real.cos (p * |Complex.arg w|) - Real.cos (p * (Real.pi / 2))| < a / 2 := by
    simpa [Real.dist_eq] using hη (by simpa [Real.dist_eq] using habs_arg)
  have hcos_le : Real.cos (p * Complex.arg w) ≤ -(a / 2) := by
    have heven : Real.cos (p * Complex.arg w) = Real.cos (p * |Complex.arg w|) := by
      rcases le_total 0 (Complex.arg w) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
    rw [heven]
    have h1 := (abs_le.mp hcos_close.le).2
    simp only [a] at h1 ⊢; linarith
  calc ‖z‖ ^ p * Real.cos (p * Complex.arg w)
      ≤ ‖z‖ ^ p * -(a / 2) := mul_le_mul_of_nonneg_left hcos_le (Real.rpow_nonneg hz_pos.le p)
    _ = -(a / 2) * ‖z‖ ^ p := by ring

/-! ### Section 3: Local $C^{1,\alpha}$ wedge geometry and inward-normal alignment -/

private lemma curve_param_sep_of_isCkHolder {γ : ℝ → ℂ} {α : ℝ}
    (hper : Function.Periodic γ (2 * Real.pi)) (hcd : ContDiff ℝ 1 γ)
    (hinj : Set.InjOn γ (Set.Ico 0 (2 * Real.pi))) :
    ∀ δ > 0, ∃ ρ > 0, ∀ s t : ℝ, ‖γ s - γ t‖ < ρ →
      ∃ k : ℤ, |s - t - k * (2 * Real.pi)| < δ := by
  let _ := α
  intro δ hδ
  by_contra hnot; push Not at hnot
  let S : Set (ℝ × ℝ) := (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) ∩
    {p : ℝ × ℝ | ∀ k : ℤ, δ ≤ |p.1 - p.2 - k * (2 * Real.pi)|}
  have hS_closed : IsClosed S := by
    refine (isClosed_Icc.prod isClosed_Icc).inter ?_
    rw [show {p : ℝ × ℝ | ∀ k : ℤ, δ ≤ |p.1 - p.2 - k * (2 * Real.pi)|} =
      ⋂ k : ℤ, {p : ℝ × ℝ | δ ≤ |p.1 - p.2 - k * (2 * Real.pi)|} by ext p; simp]
    exact isClosed_iInter fun k ↦ isClosed_le continuous_const
      (continuous_abs.comp ((continuous_fst.sub continuous_snd).sub continuous_const))
  have hS_comp : IsCompact S := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hS_closed
    inter_subset_left
  have hS_ne : S.Nonempty := by
    obtain ⟨s, t, _, hst⟩ := hnot 1 one_pos
    let qs : ℤ := ⌊s / (2 * Real.pi)⌋
    let qt : ℤ := ⌊t / (2 * Real.pi)⌋
    have hs0 : 0 ≤ s - qs * (2 * Real.pi) := by
      have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (s / (2 * Real.pi))); linarith
    have hs1 : s - qs * (2 * Real.pi) ≤ 2 * Real.pi := by
      have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (s / (2 * Real.pi))); linarith
    have ht0 : 0 ≤ t - qt * (2 * Real.pi) := by
      have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (t / (2 * Real.pi))); linarith
    have ht1 : t - qt * (2 * Real.pi) ≤ 2 * Real.pi := by
      have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * Real.pi))); linarith
    refine ⟨(s - qs * (2 * Real.pi), t - qt * (2 * Real.pi)),
      ⟨⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, fun k ↦ ?_⟩⟩
    simpa [show s - qs * (2 * Real.pi) - (t - qt * (2 * Real.pi)) - k * (2 * Real.pi) =
      s - t - ((qs - qt + k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring] using
      hst (qs - qt + k)
  have hcont : Continuous (fun p : ℝ × ℝ ↦ ‖γ p.1 - γ p.2‖) :=
    ((hcd.continuous.comp continuous_fst).sub (hcd.continuous.comp continuous_snd)).norm
  obtain ⟨p₀, hp₀S, hp₀_min⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
  have hpos : 0 < ‖γ p₀.1 - γ p₀.2‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    have hp1 : p₀.1 ∈ Icc 0 (2 * Real.pi) := hp₀S.1.1
    have hp2 : p₀.2 ∈ Icc 0 (2 * Real.pi) := hp₀S.1.2
    have hmod : ∃ k : ℤ, p₀.1 - p₀.2 = k * (2 * Real.pi) := by
      rcases eq_or_lt_of_le hp1.2 with h1e | h1l <;> rcases eq_or_lt_of_le hp2.2 with h2e | h2l
      · exact ⟨0, by push_cast; linarith⟩
      · have h0 := hinj (left_mem_Ico.mpr Real.two_pi_pos) ⟨hp2.1, h2l⟩
          (by rw [← hper 0, zero_add, ← h1e]; exact heq)
        exact ⟨1, by push_cast; linarith⟩
      · have h0 := hinj ⟨hp1.1, h1l⟩ (left_mem_Ico.mpr Real.two_pi_pos)
          (by rw [← hper 0, zero_add, ← h2e]; exact heq)
        exact ⟨-1, by push_cast; linarith⟩
      · have h0 := hinj ⟨hp1.1, h1l⟩ ⟨hp2.1, h2l⟩ heq
        exact ⟨0, by push_cast; linarith⟩
    obtain ⟨k, hk⟩ := hmod
    have := hp₀S.2 k; rw [hk, sub_self, abs_zero] at this; linarith
  obtain ⟨s, t, hlt, hst⟩ := hnot ‖γ p₀.1 - γ p₀.2‖ hpos
  let qs : ℤ := ⌊s / (2 * Real.pi)⌋
  let qt : ℤ := ⌊t / (2 * Real.pi)⌋
  have hs0 : 0 ≤ s - qs * (2 * Real.pi) := by
    have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (s / (2 * Real.pi))); linarith
  have hs1 : s - qs * (2 * Real.pi) ≤ 2 * Real.pi := by
    have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (s / (2 * Real.pi))); linarith
  have ht0 : 0 ≤ t - qt * (2 * Real.pi) := by
    have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (t / (2 * Real.pi))); linarith
  have ht1 : t - qt * (2 * Real.pi) ≤ 2 * Real.pi := by
    have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * Real.pi))); linarith
  have hmem : (s - qs * (2 * Real.pi), t - qt * (2 * Real.pi)) ∈ S :=
    ⟨⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, fun k ↦ by
      simpa [show s - qs * (2 * Real.pi) - (t - qt * (2 * Real.pi)) - k * (2 * Real.pi) =
        s - t - ((qs - qt + k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring] using
        hst (qs - qt + k)⟩
  have hper_s : γ (s - qs * (2 * Real.pi)) = γ s := by
    simpa [sub_eq_add_neg, mul_comm] using hper.int_mul (-qs) s
  have hper_t : γ (t - qt * (2 * Real.pi)) = γ t := by
    simpa [sub_eq_add_neg, mul_comm] using hper.int_mul (-qt) t
  have hle : ‖γ p₀.1 - γ p₀.2‖ ≤ ‖γ (s - qs * (2 * Real.pi)) - γ (t - qt * (2 * Real.pi))‖ :=
    hp₀_min hmem
  rw [hper_s, hper_t] at hle
  linarith

private lemma convex_combo_strict_gt {a b c : ℝ} (ha : c < a) (hb : c < b) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : c < (1 - t) * a + t * b := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simpa using ha
  · rcases eq_or_lt_of_le ht1 with rfl | ht1'
    · simpa using hb
    · calc c = (1 - t) * c + t * c := by ring
        _ < (1 - t) * a + t * b :=
          add_lt_add (mul_lt_mul_of_pos_left ha (by linarith)) (mul_lt_mul_of_pos_left hb ht0')

private lemma convex_combo_strict_lt {a b c : ℝ} (ha : a < c) (hb : b < c) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (1 - t) * a + t * b < c := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simpa using ha
  · rcases eq_or_lt_of_le ht1 with rfl | ht1'
    · simpa using hb
    · calc (1 - t) * a + t * b < (1 - t) * c + t * c :=
          add_lt_add (mul_lt_mul_of_pos_left ha (by linarith)) (mul_lt_mul_of_pos_left hb ht0')
        _ = c := by ring

private lemma epigraph_isPreconnected {g : ℝ → ℝ} {r₂ : ℝ} (hr₂_pos : 0 < r₂)
    (hg_lt : ∀ x : ℝ, |x| < r₂ → |g x| < r₂ / 2) :
    IsPreconnected {ζ : ℂ | |ζ.re| < r₂ ∧ g ζ.re < ζ.im ∧ ζ.im < r₂} ∧
      IsPreconnected {ζ : ℂ | |ζ.re| < r₂ ∧ -r₂ < ζ.im ∧ ζ.im < g ζ.re} := by
  let U_pos : Set ℂ := {ζ : ℂ | |ζ.re| < r₂ ∧ g ζ.re < ζ.im ∧ ζ.im < r₂}
  let U_neg : Set ℂ := {ζ : ℂ | |ζ.re| < r₂ ∧ -r₂ < ζ.im ∧ ζ.im < g ζ.re}
  constructor
  · let y₀ : ℝ := 3 * r₂ / 4
    have hy₀_lo : ∀ x : ℝ, |x| < r₂ → g x < y₀ := fun x hx ↦ by
      have h2 := (abs_lt.mp (hg_lt x hx)).2; dsimp [y₀]; linarith
    let p₀ : ℂ := ((y₀ : ℝ) : ℂ) * Complex.I
    have hp₀_re : p₀.re = 0 := by simp [p₀]
    have hp₀_im : p₀.im = y₀ := by simp [p₀]
    have hp₀_mem : p₀ ∈ U_pos :=
      ⟨by rw [hp₀_re, abs_zero]; exact hr₂_pos,
       by rw [hp₀_re, hp₀_im]; exact hy₀_lo 0 (by rw [abs_zero]; exact hr₂_pos),
       by rw [hp₀_im]; dsimp [y₀]; linarith⟩
    have hpc : IsPathConnected U_pos := ⟨p₀, hp₀_mem, fun ζ hζ ↦ by
      let q : ℂ := (ζ.re : ℂ) + (y₀ : ℂ) * Complex.I
      have hseg1 : segment ℝ p₀ q ⊆ U_pos := by
        rintro _ ⟨a, b, ha, hb, hab, rfl⟩
        have hb01 : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
        have ha_eq : a = 1 - b := by linarith
        subst ha_eq
        have hre : ((1 - b) • p₀ + b • q).re = b * ζ.re := by simp [p₀, q, Complex.real_smul]
        have him : ((1 - b) • p₀ + b • q).im = y₀ := by simp [p₀, q, Complex.real_smul]; ring
        have hre_lt : |b * ζ.re| < r₂ := by
          rw [abs_mul, abs_of_nonneg hb01.1]
          have : b * |ζ.re| ≤ 1 * |ζ.re| := mul_le_mul_of_nonneg_right hb01.2 (abs_nonneg _)
          linarith [hζ.1]
        exact ⟨by rwa [hre], by rw [hre, him]; exact hy₀_lo _ hre_lt,
          by rw [him]; dsimp [y₀]; linarith⟩
      have hseg2 : segment ℝ q ζ ⊆ U_pos := by
        rintro _ ⟨a, b, ha, hb, hab, rfl⟩
        have hb01 : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
        have ha_eq : a = 1 - b := by linarith
        subst ha_eq
        have hre : ((1 - b) • q + b • ζ).re = ζ.re := by simp [q, Complex.real_smul]; ring
        have him : ((1 - b) • q + b • ζ).im = (1 - b) * y₀ + b * ζ.im := by
          simp [q, Complex.real_smul]
        exact ⟨by rw [hre]; exact hζ.1,
          by rw [hre, him]; exact convex_combo_strict_gt (hy₀_lo ζ.re hζ.1) hζ.2.1 hb01.1 hb01.2,
          by rw [him]; exact convex_combo_strict_lt (by dsimp [y₀]; linarith) hζ.2.2 hb01.1 hb01.2⟩
      exact (JoinedIn.of_segment_subset hseg1).trans (JoinedIn.of_segment_subset hseg2)⟩
    exact hpc.isConnected.isPreconnected
  · let y₀ : ℝ := -(3 * r₂ / 4)
    have hy₀_hi : ∀ x : ℝ, |x| < r₂ → y₀ < g x := fun x hx ↦ by
      have h2 := (abs_lt.mp (hg_lt x hx)).1; dsimp [y₀]; linarith
    let p₀ : ℂ := ((y₀ : ℝ) : ℂ) * Complex.I
    have hp₀_re : p₀.re = 0 := by simp [p₀]
    have hp₀_im : p₀.im = y₀ := by simp [p₀]
    have hp₀_mem : p₀ ∈ U_neg :=
      ⟨by rw [hp₀_re, abs_zero]; exact hr₂_pos,
       by rw [hp₀_im]; dsimp [y₀]; linarith,
       by rw [hp₀_re, hp₀_im]; exact hy₀_hi 0 (by rw [abs_zero]; exact hr₂_pos)⟩
    have hpc : IsPathConnected U_neg := ⟨p₀, hp₀_mem, fun ζ hζ ↦ by
      let q : ℂ := (ζ.re : ℂ) + (y₀ : ℂ) * Complex.I
      have hseg1 : segment ℝ p₀ q ⊆ U_neg := by
        rintro _ ⟨a, b, ha, hb, hab, rfl⟩
        have hb01 : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
        have ha_eq : a = 1 - b := by linarith
        subst ha_eq
        have hre : ((1 - b) • p₀ + b • q).re = b * ζ.re := by simp [p₀, q, Complex.real_smul]
        have him : ((1 - b) • p₀ + b • q).im = y₀ := by simp [p₀, q, Complex.real_smul]; ring
        have hre_lt : |b * ζ.re| < r₂ := by
          rw [abs_mul, abs_of_nonneg hb01.1]
          have : b * |ζ.re| ≤ 1 * |ζ.re| := mul_le_mul_of_nonneg_right hb01.2 (abs_nonneg _)
          linarith [hζ.1]
        exact ⟨by rwa [hre], by rw [him]; dsimp [y₀]; linarith,
          by rw [hre, him]; exact hy₀_hi _ hre_lt⟩
      have hseg2 : segment ℝ q ζ ⊆ U_neg := by
        rintro _ ⟨a, b, ha, hb, hab, rfl⟩
        have hb01 : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
        have ha_eq : a = 1 - b := by linarith
        subst ha_eq
        have hre : ((1 - b) • q + b • ζ).re = ζ.re := by simp [q, Complex.real_smul]; ring
        have him : ((1 - b) • q + b • ζ).im = (1 - b) * y₀ + b * ζ.im := by
          simp [q, Complex.real_smul]
        exact ⟨by rw [hre]; exact hζ.1,
          by rw [him]; exact convex_combo_strict_gt (by dsimp [y₀]; linarith) hζ.2.1 hb01.1 hb01.2,
          by rw [hre, him]; exact convex_combo_strict_lt (hy₀_hi ζ.re hζ.1) hζ.2.2 hb01.1 hb01.2⟩
      exact (JoinedIn.of_segment_subset hseg1).trans (JoinedIn.of_segment_subset hseg2)⟩
    exact hpc.isConnected.isPreconnected

private lemma taylor_curve_bound {γ : ℝ → ℂ} {α H : ℝ} (hα0 : 0 < α) (hH0 : 0 ≤ H)
    (hγ_diff : Differentiable ℝ γ)
    (hH' : ∀ s t : ℝ, ‖deriv γ s - deriv γ t‖ ≤ H * |s - t| ^ α)
    (t₀ t : ℝ) :
    ‖γ t - γ t₀ - ((t - t₀ : ℝ) : ℂ) * deriv γ t₀‖ ≤ H * |t - t₀| ^ (1 + α) := by
  let g : ℝ → ℂ := fun s ↦ γ s - ((s - t₀ : ℝ) : ℂ) * deriv γ t₀
  have hg_diff : ∀ s ∈ Set.uIcc t₀ t, HasDerivAt g (deriv γ s - deriv γ t₀) s := fun s _ ↦ by
    have h1 := (hγ_diff s).hasDerivAt
    have h2 : HasDerivAt (fun u : ℝ ↦ ((u - t₀ : ℝ) : ℂ) * deriv γ t₀) (deriv γ t₀) s := by
      have hlin : HasDerivAt (fun u : ℝ ↦ ((u - t₀ : ℝ) : ℂ)) 1 s := by
        simpa [Complex.ofReal_sub] using
          (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := s)).sub_const (t₀ : ℂ)
      simpa using hlin.mul_const (deriv γ t₀)
    exact h1.sub h2
  have hbd : ∀ s ∈ Set.uIcc t₀ t, ‖deriv γ s - deriv γ t₀‖ ≤ H * |t - t₀| ^ α := fun s hs ↦ by
    refine (hH' s t₀).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) ?_ hα0.le) hH0)
    rcases le_total t₀ t with hle | hle
    · rw [Set.uIcc_of_le hle] at hs
      rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith)]; linarith [hs.2]
    · rw [Set.uIcc_of_ge hle] at hs
      rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith)]; linarith [hs.1]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun s ↦ deriv γ s - deriv γ t₀) (s := Set.uIcc t₀ t)
    (fun s hs ↦ (hg_diff s hs).hasDerivWithinAt) hbd (convex_uIcc t₀ t)
    Set.left_mem_uIcc Set.right_mem_uIcc
  have hgt : g t - g t₀ = γ t - γ t₀ - ((t - t₀ : ℝ) : ℂ) * deriv γ t₀ := by
    simp [g]; ring
  rw [hgt, Real.norm_eq_abs] at hmvt
  calc ‖γ t - γ t₀ - ((t - t₀ : ℝ) : ℂ) * deriv γ t₀‖
      ≤ H * |t - t₀| ^ α * |t - t₀| := hmvt
    _ = H * |t - t₀| ^ (1 + α) := by
        rcases eq_or_ne |t - t₀| 0 with h0 | hne
        · rw [h0, mul_zero, Real.zero_rpow (by linarith), mul_zero]
        · have hpos : 0 < |t - t₀| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
          rw [Real.rpow_add hpos, Real.rpow_one]; ring

private lemma exists_local_wedge_at_point {α : ℝ} {D : Set ℂ} {γ : ℝ → ℂ} {H m δ₀ ρ₀ : ℝ}
    (hα0 : 0 < α) (hJ : TauCeti.IsJordanDomain D)
    (hper : Function.Periodic γ (2 * Real.pi))
    (hγ_diff : Differentiable ℝ γ) (hreg : ∀ t, deriv γ t ≠ 0)
    (hH0 : 0 ≤ H) (hH' : ∀ s t, ‖deriv γ s - deriv γ t‖ ≤ H * |s - t| ^ α)
    (hrange : Set.range γ = frontier D)
    (hm_pos : 0 < m) (hm_le : ∀ t, m ≤ ‖deriv γ t‖)
    (hδ₀_pos : 0 < δ₀) (hHδ₀ : H * δ₀ ^ α ≤ m / 2)
    (hρ₀ : ∀ s t : ℝ, ‖γ s - γ t‖ < ρ₀ → ∃ k : ℤ, |s - t - k * (2 * Real.pi)| < δ₀)
    {r₀ A₀ A : ℝ} (hr₀_pos : 0 < r₀) (hr₀_ρ : r₀ ≤ ρ₀ / 2)
    (hA₀_def : A₀ = (H + 1) * (2 / m) ^ (1 + α)) (hA_def : A = A₀ + 1) (t₀ : ℝ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      (∀ w ∈ frontier D, ‖w - γ t₀‖ < r₀ →
        |(u * (w - γ t₀)).im| ≤ A * |(u * (w - γ t₀)).re| ^ (1 + α)) ∧
      (∀ ζ : ℂ, ‖ζ‖ < r₀ → A * |ζ.re| ^ (1 + α) < ζ.im → γ t₀ + u⁻¹ * ζ ∈ D) ∧
      (∀ ζ : ℂ, ‖ζ‖ < r₀ → ζ.im < -A * |ζ.re| ^ (1 + α) → γ t₀ + u⁻¹ * ζ ∉ closure D) ∧
      (∀ w ∈ D, ‖w - γ t₀‖ < r₀ → -A * |(u * (w - γ t₀)).re| ^ (1 + α) < (u * (w - γ t₀)).im) := by
  have hA₀_pos : 0 < A₀ := by rw [hA₀_def]; positivity
  let τ : ℂ := deriv γ t₀ / (‖deriv γ t₀‖ : ℂ)
  have hτ_norm : ‖τ‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_pos_iff.mpr (hreg t₀)).ne']
  have hτ_ne : τ ≠ 0 := norm_pos_iff.mp (by linarith)
  let v : ℂ := τ⁻¹
  have hv_norm : ‖v‖ = 1 := by rw [norm_inv, hτ_norm, inv_one]
  have hv_ne : v ≠ 0 := inv_ne_zero hτ_ne
  have htaylor := taylor_curve_bound hα0 hH0 hγ_diff hH'
  have hbdry_v : ∀ (ε : ℝ), ε ^ 2 = 1 → ∀ w ∈ frontier D, ‖w - γ t₀‖ < r₀ →
      |(((ε : ℂ) * v) * (w - γ t₀)).im| ≤ A₀ * |(((ε : ℂ) * v) * (w - γ t₀)).re| ^ (1 + α) := by
    intro ε hε2 w hw hwr
    have hε_abs : |ε| = 1 := by rcases sq_eq_one_iff.mp hε2 with rfl | rfl <;> simp
    rw [← hrange] at hw; obtain ⟨t', rfl⟩ := hw
    obtain ⟨k, hk⟩ := hρ₀ t' t₀ (hwr.trans_le (hr₀_ρ.trans (by linarith)))
    let t : ℝ := t' - k * (2 * Real.pi)
    have hγt : γ t = γ t' := by simpa [t, sub_eq_add_neg, mul_comm] using hper.int_mul (-k) t'
    rw [← hγt]
    have htd : |t - t₀| < δ₀ := by
      rwa [show t - t₀ = t' - t₀ - k * (2 * Real.pi) by dsimp [t]; ring]
    set R : ℂ := γ t - γ t₀ - ((t - t₀ : ℝ) : ℂ) * deriv γ t₀
    have hv_mul : v * (γ t - γ t₀) = (((t - t₀) * ‖deriv γ t₀‖ : ℝ) : ℂ) + v * R := by
      have hvd : v * deriv γ t₀ = (‖deriv γ t₀‖ : ℂ) := by
        simp only [v, τ, inv_div]; field_simp [hreg t₀]
      calc v * (γ t - γ t₀) = v * (((t - t₀ : ℝ) : ℂ) * deriv γ t₀ + R) := by simp [R]
        _ = ((t - t₀ : ℝ) : ℂ) * (v * deriv γ t₀) + v * R := by ring
        _ = _ := by rw [hvd, Complex.ofReal_mul]
    have hR_le : ‖v * R‖ ≤ H * |t - t₀| ^ (1 + α) := by
      rw [norm_mul, hv_norm, one_mul]; exact htaylor t₀ t
    have hR_half : ‖v * R‖ ≤ (m / 2) * |t - t₀| := by
      rcases eq_or_ne |t - t₀| 0 with h0 | hne
      · rw [h0, Real.zero_rpow (by linarith), mul_zero] at hR_le; rw [h0, mul_zero]; exact hR_le
      · have hpos : 0 < |t - t₀| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
        calc ‖v * R‖ ≤ H * |t - t₀| ^ (1 + α) := hR_le
          _ = (H * |t - t₀| ^ α) * |t - t₀| := by rw [Real.rpow_add hpos, Real.rpow_one]; ring
          _ ≤ (H * δ₀ ^ α) * |t - t₀| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le htd.le hα0.le) hH0) hpos.le
          _ ≤ (m / 2) * |t - t₀| := mul_le_mul_of_nonneg_right hHδ₀ hpos.le
    have hre_ge : (m / 2) * |t - t₀| ≤ |(v * (γ t - γ t₀)).re| := by
      rw [hv_mul, add_re, Complex.ofReal_re]
      have h1 : |(v * R).re| ≤ (m / 2) * |t - t₀| := (Complex.abs_re_le_norm _).trans hR_half
      have h2 : m * |t - t₀| ≤ |(t - t₀) * ‖deriv γ t₀‖| := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg _), mul_comm |t - t₀|]
        exact mul_le_mul_of_nonneg_right (hm_le t₀) (abs_nonneg _)
      have h3 := abs_sub_abs_le_abs_sub ((t - t₀) * ‖deriv γ t₀‖) (-(v * R).re)
      rw [sub_neg_eq_add, abs_neg] at h3; linarith
    have him_le : |(v * (γ t - γ t₀)).im| ≤ H * |t - t₀| ^ (1 + α) := by
      rw [hv_mul, add_im, Complex.ofReal_im, zero_add]
      exact (Complex.abs_im_le_norm _).trans hR_le
    have ht_le_re : |t - t₀| ≤ (2 / m) * |(v * (γ t - γ t₀)).re| := by
      have := mul_le_mul_of_nonneg_left hre_ge (show (0 : ℝ) ≤ 2 / m by positivity)
      have hsimp : 2 / m * (m / 2 * |t - t₀|) = |t - t₀| := by field_simp [hm_pos.ne']
      linarith
    have him_ε : |(((ε : ℂ) * v) * (γ t - γ t₀)).im| = |(v * (γ t - γ t₀)).im| := by
      rw [mul_assoc, Complex.im_ofReal_mul, abs_mul, hε_abs, one_mul]
    have hre_ε : |(((ε : ℂ) * v) * (γ t - γ t₀)).re| = |(v * (γ t - γ t₀)).re| := by
      rw [mul_assoc, Complex.re_ofReal_mul, abs_mul, hε_abs, one_mul]
    rw [him_ε, hre_ε]
    calc |(v * (γ t - γ t₀)).im| ≤ H * |t - t₀| ^ (1 + α) := him_le
      _ ≤ (H + 1) * ((2 / m) * |(v * (γ t - γ t₀)).re|) ^ (1 + α) :=
          mul_le_mul (by linarith) (Real.rpow_le_rpow (abs_nonneg _) ht_le_re (by linarith))
            (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
      _ = A₀ * |(v * (γ t - γ t₀)).re| ^ (1 + α) := by
          rw [Real.mul_rpow (by positivity) (abs_nonneg _), hA₀_def]; ring
  let W_pos : Set ℂ := {ζ : ℂ | ‖ζ‖ < r₀ ∧ A₀ * |ζ.re| ^ (1 + α) < ζ.im}
  let W_neg : Set ℂ := {ζ : ℂ | ‖ζ‖ < r₀ ∧ ζ.im < -A₀ * |ζ.re| ^ (1 + α)}
  have hW_pos_disj : ∀ ζ ∈ W_pos, γ t₀ + v⁻¹ * ζ ∉ frontier D := fun ζ hζ hmem ↦ by
    have hnorm : ‖(γ t₀ + v⁻¹ * ζ) - γ t₀‖ < r₀ := by
      rw [add_sub_cancel_left, norm_mul, norm_inv, hv_norm, inv_one, one_mul]; exact hζ.1
    have hbd := hbdry_v 1 (by norm_num) _ hmem hnorm
    rw [Complex.ofReal_one, one_mul, add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ hv_ne,
      one_mul] at hbd
    linarith [le_abs_self ζ.im, hζ.2]
  have hW_neg_disj : ∀ ζ ∈ W_neg, γ t₀ + v⁻¹ * ζ ∉ frontier D := fun ζ hζ hmem ↦ by
    have hnorm : ‖(γ t₀ + v⁻¹ * ζ) - γ t₀‖ < r₀ := by
      rw [add_sub_cancel_left, norm_mul, norm_inv, hv_norm, inv_one, one_mul]; exact hζ.1
    have hbd := hbdry_v 1 (by norm_num) _ hmem hnorm
    rw [Complex.ofReal_one, one_mul, add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ hv_ne,
      one_mul] at hbd
    linarith [neg_le_abs ζ.im, hζ.2]
  have hW_pos_conv : Convex ℝ W_pos := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    refine ⟨mem_ball_zero_iff.mp (convex_ball (0 : ℂ) r₀
      (mem_ball_zero_iff.mpr hz₁.1) (mem_ball_zero_iff.mpr hz₂.1) ha hb hab), ?_⟩
    have hpow_conv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (1 + α)) :=
      convexOn_rpow (by linarith)
    have habs : |(a • z₁ + b • z₂).re| ≤ a * |z₁.re| + b * |z₂.re| := by
      simp only [add_re, Complex.real_smul, mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have hrp : |(a • z₁ + b • z₂).re| ^ (1 + α) ≤
        a * |z₁.re| ^ (1 + α) + b * |z₂.re| ^ (1 + α) :=
      (Real.rpow_le_rpow (abs_nonneg _) habs (by linarith)).trans
        (hpow_conv.2 (abs_nonneg z₁.re) (abs_nonneg z₂.re) ha hb hab)
    have him : (a • z₁ + b • z₂).im = a * z₁.im + b * z₂.im := by simp [Complex.real_smul]
    rw [him]
    have hstrict : a * (A₀ * |z₁.re| ^ (1 + α)) + b * (A₀ * |z₂.re| ^ (1 + α)) <
        a * z₁.im + b * z₂.im := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simp [hz₂.2]
      · rcases eq_or_lt_of_le hb with rfl | hb'
        · have ha1 : a = 1 := by linarith
          subst ha1; simp [hz₁.2]
        · exact add_lt_add (mul_lt_mul_of_pos_left hz₁.2 ha') (mul_lt_mul_of_pos_left hz₂.2 hb')
    nlinarith
  have hW_neg_conv : Convex ℝ W_neg := by
    have heq : W_neg = (fun ζ ↦ -ζ) '' W_pos := by
      ext ζ; simp only [W_neg, W_pos, mem_image, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨-ζ, ⟨by simpa using h.1, by simpa using by linarith [h.2]⟩, neg_neg ζ⟩,
        fun ⟨η, hη, he⟩ ↦ by
          subst he; exact ⟨by simpa using hη.1, by simpa using by linarith [hη.2]⟩⟩
    rw [heq]; exact hW_pos_conv.linear_image (-LinearMap.id)
  let φ : ℂ → ℂ := fun ζ ↦ γ t₀ + v⁻¹ * ζ
  have hφ_cont : Continuous φ := continuous_const.add (continuous_const.mul continuous_id)
  have hdich : ∀ S : Set ℂ, IsPreconnected S → (∀ ζ ∈ S, φ ζ ∉ frontier D) →
      (∀ ζ ∈ S, φ ζ ∈ D) ∨ (∀ ζ ∈ S, φ ζ ∉ closure D) := by
    intro S hS hdisj
    have hconn : IsPreconnected (φ '' S) := hS.image φ hφ_cont.continuousOn
    have hdisj_img : Disjoint (φ '' S) (frontier D) := by
      rw [Set.disjoint_left]; rintro _ ⟨ζ, hζ, rfl⟩; exact hdisj ζ hζ
    rcases hJ.isJordanCurve_frontier.subset_jordanInside_or_jordanOutside hconn hdisj_img with
      hIn | hOut
    · left; intro ζ hζ
      have hmem := hIn (mem_image_of_mem φ hζ)
      rwa [hJ.jordanInside_frontier] at hmem
    · right; intro ζ hζ hcl
      have hmem := hOut (mem_image_of_mem φ hζ)
      rw [TauCeti.mem_jordanOutside_iff, ← hJ.isJordanCurve_frontier.closure_jordanInside,
        hJ.jordanInside_frontier] at hmem
      exact hmem hcl
  have hW_pos_dich := hdich W_pos hW_pos_conv.isPreconnected hW_pos_disj
  have hW_neg_dich := hdich W_neg hW_neg_conv.isPreconnected hW_neg_disj
  have hderiv_re_ge : ∀ t : ℝ, |t - t₀| ≤ δ₀ → (m / 2) ≤ (v * deriv γ t).re := fun t ht ↦ by
    have hdiff_d : ‖deriv γ t - deriv γ t₀‖ ≤ H * δ₀ ^ α :=
      (hH' t t₀).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) ht hα0.le) hH0)
    have hvd0 : v * deriv γ t₀ = (‖deriv γ t₀‖ : ℂ) := by
      simp only [v, τ, inv_div]; field_simp [hreg t₀]
    have h1 : |(v * (deriv γ t - deriv γ t₀)).re| ≤ m / 2 :=
      (Complex.abs_re_le_norm _).trans
        (by rw [norm_mul, hv_norm, one_mul]; exact hdiff_d.trans hHδ₀)
    have h2 : (v * deriv γ t).re = ‖deriv γ t₀‖ + (v * (deriv γ t - deriv γ t₀)).re := by
      rw [show v * deriv γ t = v * deriv γ t₀ + v * (deriv γ t - deriv γ t₀) by ring, add_re, hvd0,
        Complex.ofReal_re]
    linarith [hm_le t₀, (abs_le.mp h1).1]
  let xFn : ℝ → ℝ := fun t ↦ (v * (γ t - γ t₀)).re
  have hxFn_deriv : ∀ t : ℝ, HasDerivAt xFn (v * deriv γ t).re t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ v * (γ s - γ t₀)) (v * deriv γ t) t :=
      ((hγ_diff t).hasDerivAt.sub_const _).const_mul v
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
  have hxFn_cont : Continuous xFn :=
    continuous_iff_continuousAt.mpr fun t ↦ (hxFn_deriv t).continuousAt
  have hxFn_mono : StrictMonoOn xFn (Set.Icc (t₀ - δ₀) (t₀ + δ₀)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hxFn_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hxFn_deriv t).deriv]
    exact lt_of_lt_of_le (half_pos hm_pos) (hderiv_re_ge t (abs_le.mpr ⟨by linarith [ht.1],
      by linarith [ht.2]⟩))
  have hmvt_t : ∀ t : ℝ, |t - t₀| ≤ δ₀ → (m / 2) * |t - t₀| ≤ |xFn t| ∧
      (t ≤ t₀ → xFn t ≤ -(m / 2) * (t₀ - t)) ∧ (t₀ ≤ t → (m / 2) * (t - t₀) ≤ xFn t) := by
    intro t ht
    have ht_lo : t₀ - δ₀ ≤ t := by linarith [(abs_le.mp ht).1]
    have ht_hi : t ≤ t₀ + δ₀ := by linarith [(abs_le.mp ht).2]
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope xFn (fun s ↦ (v * deriv γ s).re)
        hlt hxFn_cont.continuousOn (fun s _ ↦ hxFn_deriv s)
      have hcre := hderiv_re_ge c (abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩)
      have hx0 : xFn t₀ = 0 := by simp [xFn]
      rw [hx0, zero_sub] at hceq
      have hpos : 0 < t₀ - t := by linarith
      have hmul := congrArg (· * (t₀ - t)) hceq
      rw [div_mul_cancel₀ _ hpos.ne'] at hmul
      refine ⟨?_, fun _ ↦ by nlinarith, fun h ↦ absurd hlt (not_lt_of_ge h)⟩
      rw [abs_of_neg (by linarith), abs_of_neg (by nlinarith)]; nlinarith
    · simp [xFn]
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope xFn (fun s ↦ (v * deriv γ s).re)
        hgt hxFn_cont.continuousOn (fun s _ ↦ hxFn_deriv s)
      have hcre := hderiv_re_ge c (abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩)
      have hx0 : xFn t₀ = 0 := by simp [xFn]
      rw [hx0, sub_zero] at hceq
      have hpos : 0 < t - t₀ := by linarith
      have hmul := congrArg (· * (t - t₀)) hceq
      rw [div_mul_cancel₀ _ hpos.ne'] at hmul
      refine ⟨?_, fun h ↦ absurd hgt (not_lt_of_ge h), fun _ ↦ by nlinarith⟩
      rw [abs_of_pos hpos, abs_of_nonneg (by nlinarith)]; nlinarith
  let r₁ : ℝ := min (r₀ / 2) (min ((m / 4) * δ₀) ((1 / (8 * A₀)) ^ (1 / α)))
  have hr₁_pos : 0 < r₁ :=
    lt_min (half_pos hr₀_pos) (lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _))
  have hr₁_lt_r₀ : r₁ < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀_pos)
  have hAr₁ : A₀ * r₁ ^ (1 + α) ≤ r₁ / 8 := by
    have h1 : r₁ ^ α ≤ 1 / (8 * A₀) := by
      calc r₁ ^ α ≤ ((1 / (8 * A₀)) ^ (1 / α)) ^ α :=
            Real.rpow_le_rpow hr₁_pos.le ((min_le_right _ _).trans (min_le_right _ _)) hα0.le
        _ = 1 / (8 * A₀) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
    calc A₀ * r₁ ^ (1 + α) = (A₀ * r₁ ^ α) * r₁ := by
          rw [Real.rpow_add hr₁_pos, Real.rpow_one]; ring
      _ ≤ (A₀ * (1 / (8 * A₀))) * r₁ := by gcongr
      _ = r₁ / 8 := by field_simp [hA₀_pos.ne']
  have hex_unique_t : ∀ x : ℝ, |x| < r₁ →
      ∃! t : ℝ, t ∈ Set.Icc (t₀ - δ₀) (t₀ + δ₀) ∧ xFn t = x := fun x hx ↦ by
    have hgap : r₁ < (m / 2) * δ₀ := by
      have hle : r₁ ≤ (m / 4) * δ₀ := (min_le_right _ _).trans (min_le_left _ _)
      linarith [mul_pos hm_pos hδ₀_pos]
    have hx_lo : xFn (t₀ - δ₀) ≤ -(m / 2) * δ₀ := by
      have h := (hmvt_t (t₀ - δ₀) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ₀_pos])).2.1
        (by linarith)
      linarith
    have hx_hi : (m / 2) * δ₀ ≤ xFn (t₀ + δ₀) := by
      have h := (hmvt_t (t₀ + δ₀) (by rw [add_sub_cancel_left, abs_of_pos hδ₀_pos])).2.2
        (by linarith)
      linarith
    have hx_mem : x ∈ Set.Icc (xFn (t₀ - δ₀)) (xFn (t₀ + δ₀)) :=
      ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩
    obtain ⟨t, ht_mem, htx⟩ := intermediate_value_Icc (by linarith : t₀ - δ₀ ≤ t₀ + δ₀)
      hxFn_cont.continuousOn hx_mem
    exact ⟨t, ⟨ht_mem, htx⟩, fun s ⟨hs_mem, hsx⟩ ↦
      hxFn_mono.injOn hs_mem ht_mem (hsx.trans htx.symm)⟩
  have hfr_param : ∀ w ∈ frontier D, ‖w - γ t₀‖ < r₀ →
      ∃ t ∈ Set.Icc (t₀ - δ₀) (t₀ + δ₀), γ t = w := fun w hw hwr ↦ by
    rw [← hrange] at hw; obtain ⟨t', rfl⟩ := hw
    obtain ⟨k, hk⟩ := hρ₀ t' t₀ (hwr.trans_le (hr₀_ρ.trans (by linarith)))
    refine ⟨t' - k * (2 * Real.pi), ⟨by linarith [(abs_lt.mp hk).1],
      by linarith [(abs_lt.mp hk).2]⟩, ?_⟩
    simpa [sub_eq_add_neg, mul_comm] using hper.int_mul (-k) t'
  classical
  let tOf : ℝ → ℝ := fun x ↦ if hx : |x| < r₁ then (hex_unique_t x hx).choose else t₀
  let g : ℝ → ℝ := fun x ↦ (v * (γ (tOf x) - γ t₀)).im
  have hg_spec : ∀ x : ℝ, |x| < r₁ →
      tOf x ∈ Set.Icc (t₀ - δ₀) (t₀ + δ₀) ∧ xFn (tOf x) = x ∧
        v * (γ (tOf x) - γ t₀) = (x : ℂ) + (g x : ℂ) * Complex.I := fun x hx ↦ by
    have hch := (hex_unique_t x hx).choose_spec.1
    have ht_eq : tOf x = (hex_unique_t x hx).choose := dite_eq_left hx
    refine ⟨ht_eq ▸ hch.1, ht_eq ▸ hch.2, ?_⟩
    apply Complex.ext
    · have h2 : xFn (tOf x) = x := ht_eq ▸ hch.2
      simpa [xFn] using h2
    · simp [g]
  have hg_bound : ∀ x : ℝ, |x| < r₁ → |g x| ≤ A₀ * |x| ^ (1 + α) := fun x hx ↦ by
    obtain ⟨ht_mem, htx, _⟩ := hg_spec x hx
    have ht_le : |tOf x - t₀| ≤ (2 / m) * |x| := by
      have h1 := (hmvt_t (tOf x) (abs_le.mpr ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩)).1
      rw [htx] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / m by positivity)
      have hsimp : 2 / m * (m / 2 * |tOf x - t₀|) = |tOf x - t₀| := by field_simp [hm_pos.ne']
      linarith
    set R : ℂ := γ (tOf x) - γ t₀ - ((tOf x - t₀ : ℝ) : ℂ) * deriv γ t₀
    have hv_mul : v * (γ (tOf x) - γ t₀) =
        (((tOf x - t₀) * ‖deriv γ t₀‖ : ℝ) : ℂ) + v * R := by
      have hvd : v * deriv γ t₀ = (‖deriv γ t₀‖ : ℂ) := by
        simp only [v, τ, inv_div]; field_simp [hreg t₀]
      calc v * (γ (tOf x) - γ t₀)
          = v * (((tOf x - t₀ : ℝ) : ℂ) * deriv γ t₀ + R) := by simp [R]
        _ = ((tOf x - t₀ : ℝ) : ℂ) * (v * deriv γ t₀) + v * R := by ring
        _ = _ := by rw [hvd, Complex.ofReal_mul]
    have him_le : |g x| ≤ H * |tOf x - t₀| ^ (1 + α) := by
      change |(v * (γ (tOf x) - γ t₀)).im| ≤ H * |tOf x - t₀| ^ (1 + α)
      rw [hv_mul, add_im, Complex.ofReal_im, zero_add]
      calc |(v * R).im| ≤ ‖v * R‖ := Complex.abs_im_le_norm _
        _ = ‖R‖ := by rw [norm_mul, hv_norm, one_mul]
        _ ≤ H * |tOf x - t₀| ^ (1 + α) := htaylor t₀ (tOf x)
    calc |g x| ≤ H * |tOf x - t₀| ^ (1 + α) := him_le
      _ ≤ (H + 1) * ((2 / m) * |x|) ^ (1 + α) :=
          mul_le_mul (by linarith) (Real.rpow_le_rpow (abs_nonneg _) ht_le (by linarith))
            (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
      _ = A₀ * |x| ^ (1 + α) := by
          rw [Real.mul_rpow (by positivity) (abs_nonneg _), hA₀_def]; ring
  let r₂ : ℝ := r₁ / 2
  have hr₂_pos : 0 < r₂ := half_pos hr₁_pos
  have hr₂_lt_r₀ : r₂ < r₀ := (half_lt_self hr₁_pos).trans hr₁_lt_r₀
  have hg_lt_half : ∀ x : ℝ, |x| < r₂ → |g x| < r₂ / 2 := fun x hx ↦ by
    have hx1 : |x| < r₁ := hx.trans (half_lt_self hr₁_pos)
    have h1 := hg_bound x hx1
    have h2 : |x| ^ (1 + α) ≤ r₁ ^ (1 + α) := Real.rpow_le_rpow (abs_nonneg _) hx1.le (by linarith)
    have h3 : A₀ * |x| ^ (1 + α) ≤ r₁ / 8 :=
      (mul_le_mul_of_nonneg_left h2 hA₀_pos.le).trans hAr₁
    dsimp [r₂]; linarith
  have hfr_box : ∀ ζ : ℂ, |ζ.re| < r₂ → |ζ.im| < r₂ →
      (φ ζ ∈ frontier D ↔ ζ.im = g ζ.re) := fun ζ hre him ↦ by
    have hre1 : |ζ.re| < r₁ := hre.trans (half_lt_self hr₁_pos)
    have hζ_norm : ‖ζ‖ < r₀ := by
      have hsq : ‖ζ‖ ^ 2 < r₁ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have h1 : ζ.re ^ 2 < (r₁ / 2) ^ 2 := by
          have := mul_self_lt_mul_self (abs_nonneg ζ.re) hre
          simpa [sq, sq_abs] using this
        have h2 : ζ.im ^ 2 < (r₁ / 2) ^ 2 := by
          have := mul_self_lt_mul_self (abs_nonneg ζ.im) him
          simpa [sq, sq_abs] using this
        nlinarith
      exact (by nlinarith [norm_nonneg ζ] : ‖ζ‖ < r₁).trans hr₁_lt_r₀
    constructor
    · intro hmem
      have hnorm_φ : ‖φ ζ - γ t₀‖ < r₀ := by simpa [φ, hv_norm] using hζ_norm
      obtain ⟨t, ht_mem, hgt⟩ := hfr_param (φ ζ) hmem hnorm_φ
      have h1 : v * (φ ζ - γ t₀) = ζ := by
        simp only [φ, add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ hv_ne, one_mul]
      have hxt : xFn t = ζ.re := by rw [← hgt] at h1; simpa [xFn] using congrArg Complex.re h1
      have ht_eq : t = tOf ζ.re :=
        (hex_unique_t ζ.re hre1).unique ⟨ht_mem, hxt⟩
          ⟨(hg_spec ζ.re hre1).1, (hg_spec ζ.re hre1).2.1⟩
      rw [← hgt, ht_eq] at h1
      simpa [g] using congrArg Complex.im h1.symm
    · intro hyeq
      obtain ⟨_, _, hmul⟩ := hg_spec ζ.re hre1
      set x₀ : ℝ := ζ.re
      have hζ_eq : ζ = v * (γ (tOf x₀) - γ t₀) := by
        rw [hmul, ← hyeq]; exact (Complex.re_add_im ζ).symm
      have hφ_eq : φ ζ = γ (tOf x₀) := by
        dsimp [φ]
        rw [hζ_eq, ← mul_assoc, inv_mul_cancel₀ hv_ne, one_mul, add_sub_cancel]
      rw [hφ_eq, ← hrange]; exact mem_range_self _
  let U_pos : Set ℂ := {ζ : ℂ | |ζ.re| < r₂ ∧ g ζ.re < ζ.im ∧ ζ.im < r₂}
  let U_neg : Set ℂ := {ζ : ℂ | |ζ.re| < r₂ ∧ -r₂ < ζ.im ∧ ζ.im < g ζ.re}
  have hU_conn := epigraph_isPreconnected hr₂_pos hg_lt_half
  have hU_pos_disj : ∀ ζ ∈ U_pos, φ ζ ∉ frontier D := fun ζ hζ hmem ↦ by
    have him_abs : |ζ.im| < r₂ := abs_lt.mpr
      ⟨by linarith [(abs_lt.mp (hg_lt_half ζ.re hζ.1)).1, hζ.2.1], hζ.2.2⟩
    linarith [(hfr_box ζ hζ.1 him_abs).mp hmem, hζ.2.1]
  have hU_neg_disj : ∀ ζ ∈ U_neg, φ ζ ∉ frontier D := fun ζ hζ hmem ↦ by
    have him_abs : |ζ.im| < r₂ := abs_lt.mpr
      ⟨hζ.2.1, by linarith [(abs_lt.mp (hg_lt_half ζ.re hζ.1)).2, hζ.2.2]⟩
    linarith [(hfr_box ζ hζ.1 him_abs).mp hmem, hζ.2.2]
  have hU_pos_dich := hdich U_pos hU_conn.1 hU_pos_disj
  have hU_neg_dich := hdich U_neg hU_conn.2 hU_neg_disj
  have hbox_nhds : φ '' {ζ : ℂ | |ζ.re| < r₂ ∧ |ζ.im| < r₂} ∈ 𝓝 (γ t₀) := by
    let R_box : Set ℂ := {ζ : ℂ | |ζ.re| < r₂ ∧ |ζ.im| < r₂}
    have hR_open : IsOpen R_box :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    have h0_mem : (0 : ℂ) ∈ R_box := by simp [R_box, hr₂_pos]
    have hpre : φ '' R_box = (fun w : ℂ ↦ v * (w - γ t₀)) ⁻¹' R_box := by
      ext w; simp only [mem_image, mem_preimage]
      refine ⟨fun ⟨ζ, hζ, hw⟩ ↦ ?_, fun hw ↦ ⟨v * (w - γ t₀), hw, ?_⟩⟩
      · rw [← hw]; simpa [φ, ← mul_assoc, mul_inv_cancel₀ hv_ne] using hζ
      · dsimp [φ]; rw [← mul_assoc, inv_mul_cancel₀ hv_ne, one_mul, add_sub_cancel]
    rw [hpre]
    exact (continuous_const.mul
      (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds
        (hR_open.mem_nhds (by simpa [R_box] using h0_mem))
  have hfr_pt : γ t₀ ∈ frontier D := hrange ▸ mem_range_self t₀
  have hmeet_D : ∃ ζ, |ζ.re| < r₂ ∧ |ζ.im| < r₂ ∧ φ ζ ∈ D := by
    obtain ⟨w, ⟨ζ, hζ, rfl⟩, hw_D⟩ :=
      mem_closure_iff_nhds.mp (frontier_subset_closure hfr_pt) _ hbox_nhds
    exact ⟨ζ, hζ.1, hζ.2, hw_D⟩
  have hmeet_ext : ∃ ζ, |ζ.re| < r₂ ∧ |ζ.im| < r₂ ∧ φ ζ ∉ closure D := by
    have hcl_ext : γ t₀ ∈ closure (closure D)ᶜ := by
      have hout_eq : (closure D)ᶜ = TauCeti.jordanOutside (frontier D) := by
        rw [TauCeti.jordanOutside_def, ← hJ.isJordanCurve_frontier.closure_jordanInside,
          hJ.jordanInside_frontier]
      rw [hout_eq, hJ.isJordanCurve_frontier.closure_jordanOutside, hJ.jordanInside_frontier]
      exact fun hD_pt ↦ hfr_pt.2 (by rwa [hJ.isOpen.interior_eq])
    obtain ⟨w, ⟨ζ, hζ, rfl⟩, hw_ext⟩ := mem_closure_iff_nhds.mp hcl_ext _ hbox_nhds
    exact ⟨ζ, hζ.1, hζ.2, hw_ext⟩
  have hsplit : ∀ ζ : ℂ, |ζ.re| < r₂ → |ζ.im| < r₂ →
      ζ ∈ U_pos ∨ ζ ∈ U_neg ∨ φ ζ ∈ frontier D := fun ζ hre him ↦ by
    rcases lt_trichotomy ζ.im (g ζ.re) with hlt | heq | hgt
    · exact Or.inr (Or.inl ⟨hre, (abs_lt.mp him).1, hlt⟩)
    · exact Or.inr (Or.inr ((hfr_box ζ hre him).mpr heq))
    · exact Or.inl ⟨hre, hgt, (abs_lt.mp him).2⟩
  have hg0 : g 0 = 0 := by
    have h01 : |(0 : ℝ)| < r₁ := by rw [abs_zero]; exact hr₁_pos
    have ht0_mem : t₀ ∈ Set.Icc (t₀ - δ₀) (t₀ + δ₀) := ⟨by linarith, by linarith⟩
    have := (hex_unique_t 0 h01).unique ⟨(hg_spec 0 h01).1, (hg_spec 0 h01).2.1⟩
      ⟨ht0_mem, by simp [xFn]⟩
    simp only [g, ← this, sub_self, mul_zero, zero_im]
  let p_pos : ℂ := ((3 * r₂ / 4 : ℝ) : ℂ) * Complex.I
  have hp_pos_re : p_pos.re = 0 := by simp [p_pos]
  have hp_pos_im : p_pos.im = 3 * r₂ / 4 := by simp [p_pos]
  have hp_pos_norm : ‖p_pos‖ = 3 * r₂ / 4 := by
    rw [show p_pos = ((3 * r₂ / 4 : ℝ) : ℂ) * Complex.I from rfl, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
  have hW_pos_cap_U_pos : p_pos ∈ W_pos ∩ U_pos :=
    ⟨⟨by rw [hp_pos_norm]; linarith [hr₂_lt_r₀],
      by rw [hp_pos_re, hp_pos_im, abs_zero, Real.zero_rpow (by linarith), mul_zero]; positivity⟩,
     ⟨by rw [hp_pos_re, abs_zero]; exact hr₂_pos,
      by rw [hp_pos_re, hp_pos_im, hg0]; positivity,
      by rw [hp_pos_im]; linarith⟩⟩
  have hW_neg_cap_U_neg : -p_pos ∈ W_neg ∩ U_neg :=
    ⟨⟨by rw [norm_neg, hp_pos_norm]; linarith [hr₂_lt_r₀],
      by rw [neg_re, hp_pos_re, neg_im, hp_pos_im, neg_zero, abs_zero,
           Real.zero_rpow (by linarith), mul_zero]; linarith⟩,
     ⟨by rw [neg_re, hp_pos_re, neg_zero, abs_zero]; exact hr₂_pos,
      by rw [neg_im, hp_pos_im]; linarith,
      by rw [neg_re, hp_pos_re, neg_im, hp_pos_im, neg_zero, hg0]; linarith⟩⟩
  have hpack : ∀ (ε : ℝ), ε ^ 2 = 1 →
      (∀ ζ : ℂ, ‖ζ‖ < r₀ → A₀ * |ζ.re| ^ (1 + α) < ζ.im → γ t₀ + ((ε : ℂ) * v)⁻¹ * ζ ∈ D) →
      (∀ ζ : ℂ, ‖ζ‖ < r₀ → ζ.im < -A₀ * |ζ.re| ^ (1 + α) →
        γ t₀ + ((ε : ℂ) * v)⁻¹ * ζ ∉ closure D) →
      ∃ u : ℂ, ‖u‖ = 1 ∧
        (∀ w ∈ frontier D, ‖w - γ t₀‖ < r₀ →
          |(u * (w - γ t₀)).im| ≤ A * |(u * (w - γ t₀)).re| ^ (1 + α)) ∧
        (∀ ζ : ℂ, ‖ζ‖ < r₀ → A * |ζ.re| ^ (1 + α) < ζ.im → γ t₀ + u⁻¹ * ζ ∈ D) ∧
        (∀ ζ : ℂ, ‖ζ‖ < r₀ → ζ.im < -A * |ζ.re| ^ (1 + α) → γ t₀ + u⁻¹ * ζ ∉ closure D) ∧
        (∀ w ∈ D, ‖w - γ t₀‖ < r₀ →
          -A * |(u * (w - γ t₀)).re| ^ (1 + α) < (u * (w - γ t₀)).im) := by
    intro ε hε2 hIn hOut
    let u : ℂ := (ε : ℂ) * v
    have hε_abs : |ε| = 1 := by rcases sq_eq_one_iff.mp hε2 with rfl | rfl <;> simp
    have hu_norm : ‖u‖ = 1 := by
      simp [u, Complex.norm_real, Real.norm_eq_abs, hε_abs, hv_norm]
    have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith)
    have hA_le : A₀ ≤ A := by linarith
    refine ⟨u, hu_norm, fun w hw hwr ↦ ?_, fun ζ hζ1 hζ2 ↦ ?_, fun ζ hζ1 hζ2 ↦ ?_,
      fun w hw hwr ↦ ?_⟩
    · exact (hbdry_v ε hε2 w hw hwr).trans
        (mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg (abs_nonneg _) _))
    · exact hIn ζ hζ1 (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg (abs_nonneg _) _)) hζ2)
    · exact hOut ζ hζ1 (lt_of_lt_of_le hζ2 (by
        have : A₀ * |ζ.re| ^ (1 + α) ≤ A * |ζ.re| ^ (1 + α) :=
          mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg (abs_nonneg _) _)
        linarith))
    · set ζ : ℂ := u * (w - γ t₀)
      have hζ_norm : ‖ζ‖ < r₀ := by rw [norm_mul, hu_norm, one_mul]; exact hwr
      have hw_eq : γ t₀ + u⁻¹ * ζ = w := by
        simp only [ζ, ← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul, add_sub_cancel]
      have hge : -A₀ * |ζ.re| ^ (1 + α) ≤ ζ.im := by
        by_contra hlt; push Not at hlt
        exact hOut ζ hζ_norm hlt (hw_eq ▸ subset_closure hw)
      by_cases hre0 : ζ.re = 0
      · have hzpow : |(0 : ℝ)| ^ (1 + α) = 0 := by rw [abs_zero, Real.zero_rpow (by linarith)]
        rw [hre0, hzpow, mul_zero] at hge ⊢
        rcases eq_or_lt_of_le hge with him0 | hpos
        · exfalso
          have hζ0 : ζ = 0 := Complex.ext hre0 him0.symm
          have hw_eq0 : w = γ t₀ := by rw [← hw_eq, hζ0, mul_zero, add_zero]
          exact hfr_pt.2 (by rw [hJ.isOpen.interior_eq, ← hw_eq0]; exact hw)
        · exact hpos
      · have hrp_pos : 0 < |ζ.re| ^ (1 + α) := Real.rpow_pos_of_pos (abs_pos.mpr hre0) _
        have hlt_A : A₀ * |ζ.re| ^ (1 + α) < A * |ζ.re| ^ (1 + α) :=
          mul_lt_mul_of_pos_right (by linarith) hrp_pos
        linarith
  rcases hU_pos_dich with hUp_D | hUp_out <;> rcases hU_neg_dich with hUn_D | hUn_out
  · obtain ⟨ζ, hre, him, hζ_ext⟩ := hmeet_ext
    rcases hsplit ζ hre him with h1 | h2 | h3
    · exact absurd (subset_closure (hUp_D ζ h1)) hζ_ext
    · exact absurd (subset_closure (hUn_D ζ h2)) hζ_ext
    · exact absurd (frontier_subset_closure h3) hζ_ext
  · have hWp_D : ∀ ζ ∈ W_pos, φ ζ ∈ D := by
      rcases hW_pos_dich with h | h
      · exact h
      · exact absurd (subset_closure (hUp_D _ hW_pos_cap_U_pos.2)) (h _ hW_pos_cap_U_pos.1)
    have hWn_out : ∀ ζ ∈ W_neg, φ ζ ∉ closure D := by
      rcases hW_neg_dich with h | h
      · exact absurd (subset_closure (h _ hW_neg_cap_U_neg.1)) (hUn_out _ hW_neg_cap_U_neg.2)
      · exact h
    exact hpack 1 (by norm_num) (by simpa [φ] using fun ζ h1 h2 ↦ hWp_D ζ ⟨h1, h2⟩)
      (by simpa [φ] using fun ζ h1 h2 ↦ hWn_out ζ ⟨h1, h2⟩)
  · have hWp_out : ∀ ζ ∈ W_pos, φ ζ ∉ closure D := by
      rcases hW_pos_dich with h | h
      · exact absurd (subset_closure (h _ hW_pos_cap_U_pos.1)) (hUp_out _ hW_pos_cap_U_pos.2)
      · exact h
    have hWn_D : ∀ ζ ∈ W_neg, φ ζ ∈ D := by
      rcases hW_neg_dich with h | h
      · exact h
      · exact absurd (subset_closure (hUn_D _ hW_neg_cap_U_neg.2)) (h _ hW_neg_cap_U_neg.1)
    refine hpack (-1) (by norm_num) (fun ζ h1 h2 ↦ ?_) (fun ζ h1 h2 ↦ ?_)
    · have hmem : -ζ ∈ W_neg := ⟨by rwa [norm_neg], by
        rw [neg_im, neg_re, abs_neg, neg_mul]
        exact neg_lt_neg h2⟩
      simpa [φ, mul_neg, neg_mul] using hWn_D (-ζ) hmem
    · have hmem : -ζ ∈ W_pos := ⟨by rwa [norm_neg], by
        rw [neg_im, neg_re, abs_neg]
        exact lt_neg_of_lt_neg (by rwa [neg_mul] at h2)⟩
      simpa [φ, mul_neg, neg_mul] using hWp_out (-ζ) hmem
  · obtain ⟨ζ, hre, him, hζ_D⟩ := hmeet_D
    rcases hsplit ζ hre him with h1 | h2 | h3
    · exact absurd (subset_closure hζ_D) (hUp_out ζ h1)
    · exact absurd (subset_closure hζ_D) (hUn_out ζ h2)
    · exact absurd hζ_D (fun hwD ↦ h3.2 (by rw [hJ.isOpen.interior_eq]; exact hwD))

/-- **Uniform local `C^{1,α}` wedge coordinates:** on any `C^{1,α}` Jordan domain (`0 < α`), there
exist uniform `r₀ > 0` and `A > 0` such that at every `w₀ ∈ frontier D`, after rotating by a unit
complex number `u`, `frontier D` lies inside `|Im ζ| ≤ A |Re ζ|^{1+α}`, the upper `C^{1,α}` wedge
lies in `D`, and the lower `C^{1,α}` wedge lies outside `closure D`. -/
theorem exists_local_wedge_of_isCkHolderJordanDomain {α : ℝ} {D : Set ℂ}
    (hα0 : 0 < α) (hD : IsCkHolderJordanDomain 1 α D) :
    ∃ r₀ > 0, ∃ A > 0, ∀ w₀ ∈ frontier D, ∃ u : ℂ, ‖u‖ = 1 ∧
      (∀ w ∈ frontier D, ‖w - w₀‖ < r₀ →
        |(u * (w - w₀)).im| ≤ A * |(u * (w - w₀)).re| ^ (1 + α)) ∧
      (∀ ζ : ℂ, ‖ζ‖ < r₀ → A * |ζ.re| ^ (1 + α) < ζ.im → w₀ + u⁻¹ * ζ ∈ D) ∧
      (∀ ζ : ℂ, ‖ζ‖ < r₀ → ζ.im < -A * |ζ.re| ^ (1 + α) → w₀ + u⁻¹ * ζ ∉ closure D) ∧
      (∀ w ∈ D, ‖w - w₀‖ < r₀ → -A * |(u * (w - w₀)).re| ^ (1 + α) < (u * (w - w₀)).im) := by
  obtain ⟨hJ, γ, hper, hcd, hreg, ⟨H, hH0, hH⟩, hinj, hrange⟩ := hD
  have hγ_diff : Differentiable ℝ γ := (contDiff_one_iff_deriv.mp hcd).1
  have hγ'_cont : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hcd).2
  have hH' : ∀ s t : ℝ, ‖deriv γ s - deriv γ t‖ ≤ H * |s - t| ^ α := by
    simpa [iteratedDeriv_one] using hH
  obtain ⟨m, hm_pos, hm_le⟩ : ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, m ≤ ‖deriv γ t‖ := by
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr Real.two_pi_pos.le) hγ'_cont.norm.continuousOn
    refine ⟨‖deriv γ t₀‖, norm_pos_iff.mpr (hreg t₀), fun t ↦ ?_⟩
    let q : ℤ := ⌊t / (2 * Real.pi)⌋
    have h1 : 0 ≤ t - q * (2 * Real.pi) := by
      have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (t / (2 * Real.pi))); linarith
    have h2 : t - q * (2 * Real.pi) ≤ 2 * Real.pi := by
      have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * Real.pi))); linarith
    have hpt : deriv γ t = deriv γ (t - q * (2 * Real.pi)) := by
      have hd : ∀ x : ℝ, deriv γ (x + 2 * Real.pi) = deriv γ x := fun x ↦ by
        have hfun : (fun s ↦ γ (s + 2 * Real.pi)) = γ := funext hper
        simpa [hfun] using (deriv_comp_add_const γ (2 * Real.pi) x).symm
      simpa [sub_eq_add_neg, mul_comm] using
        ((Function.Periodic.int_mul hd (-q)) t).symm
    rw [hpt]; exact ht₀ ⟨h1, h2⟩
  let δ₀ : ℝ := min 1 ((m / (2 * (H + 1))) ^ (1 / α))
  have hδ₀_pos : 0 < δ₀ := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hHδ₀ : H * δ₀ ^ α ≤ m / 2 := by
    have h1 : δ₀ ^ α ≤ m / (2 * (H + 1)) := by
      calc δ₀ ^ α ≤ ((m / (2 * (H + 1))) ^ (1 / α)) ^ α :=
            Real.rpow_le_rpow hδ₀_pos.le (min_le_right _ _) hα0.le
        _ = m / (2 * (H + 1)) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
    calc H * δ₀ ^ α ≤ (H + 1) * (m / (2 * (H + 1))) :=
          mul_le_mul (by linarith) h1 (Real.rpow_nonneg hδ₀_pos.le _) (by positivity)
      _ = m / 2 := by field_simp [(by linarith : (0 : ℝ) < H + 1).ne']
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := curve_param_sep_of_isCkHolder (α := α) hper hcd hinj δ₀ hδ₀_pos
  let A₀ : ℝ := (H + 1) * (2 / m) ^ (1 + α)
  let A : ℝ := A₀ + 1
  have hA_pos : 0 < A := by dsimp [A, A₀]; positivity
  let r₀ : ℝ := min (ρ₀ / 2) (min 1 ((1 / (2 * A)) ^ (1 / α)))
  have hr₀_pos : 0 < r₀ :=
    lt_min (half_pos hρ₀_pos) (lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _))
  refine ⟨r₀, hr₀_pos, A, hA_pos, fun w₀ hw₀ ↦ ?_⟩
  rw [← hrange] at hw₀
  obtain ⟨t₀, rfl⟩ := hw₀
  exact exists_local_wedge_at_point hα0 hJ hper hγ_diff hreg hH0 hH' hrange hm_pos hm_le
    hδ₀_pos hHδ₀ hρ₀ hr₀_pos (min_le_left _ _) rfl rfl t₀

/-- **Closest-boundary-point inward normal alignment:** if `w ∈ D` attains minimal distance to
`frontier D` at `w₀ ∈ frontier D` with `‖w - w₀‖ < r₀`, then in the local inward-normal coordinate
system `u * (w - w₀)` at `w₀`, `w` lies on the positive imaginary axis:
`u * (w - w₀) = ‖w - w₀‖ * I`. -/
theorem closest_frontier_point_eq_inward_normal {α : ℝ} {D : Set ℂ}
    (hα0 : 0 < α) (hJ : TauCeti.IsJordanDomain D) {w w₀ u : ℂ} {r₀ A : ℝ}
    (hwD : w ∈ D) (hw₀ : w₀ ∈ frontier D)
    (hmin : ∀ ξ ∈ frontier D, ‖w - w₀‖ ≤ ‖w - ξ‖)
    (hu : ‖u‖ = 1) (hwr : ‖w - w₀‖ < r₀) (hA_pos : 0 < A)
    (hDin : ∀ ξ ∈ D, ‖ξ - w₀‖ < r₀ → -A * |(u * (ξ - w₀)).re| ^ (1 + α) < (u * (ξ - w₀)).im) :
    u * (w - w₀) = ((‖w - w₀‖ : ℝ) : ℂ) * Complex.I := by
  set ζ : ℂ := u * (w - w₀)
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith)
  have hζ_norm : ‖ζ‖ = ‖w - w₀‖ := by simp [ζ, hu]
  have hw_ne : w ≠ w₀ := fun h ↦ hw₀.2 (by rw [hJ.isOpen.interior_eq, ← h]; exact hwD)
  have hζ_pos : 0 < ‖ζ‖ := by rw [hζ_norm]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne)
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt (norm_nonneg _) hwr
  have hball_D : ball w ‖w - w₀‖ ⊆ D := by
    have hdisj : Disjoint (ball w ‖w - w₀‖) (frontier D) := by
      rw [Set.disjoint_left]
      intro ξ hξ hfr
      have h1 := mem_ball.mp hξ
      rw [dist_comm, dist_eq_norm] at h1
      linarith [hmin ξ hfr]
    rcases hJ.isJordanCurve_frontier.subset_jordanInside_or_jordanOutside
        (convex_ball w ‖w - w₀‖).isPreconnected hdisj with hIn | hOut
    · rwa [hJ.jordanInside_frontier] at hIn
    · exfalso
      have hw_mem := hOut (mem_ball_self (norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne)))
      rw [TauCeti.mem_jordanOutside_iff, ← hJ.isJordanCurve_frontier.closure_jordanInside,
        hJ.jordanInside_frontier] at hw_mem
      exact hw_mem (subset_closure hwD)
  have hre0 : ζ.re = 0 := by
    by_contra hne
    have habs_pos : 0 < |ζ.re| := abs_pos.mpr hne
    let sgn : ℝ := if 0 < ζ.re then 1 else -1
    have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> simp
    have hsgn_mul : sgn * ζ.re = |ζ.re| := by
      dsimp [sgn]; split_ifs with h
      · rw [one_mul, abs_of_pos h]
      · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hne)]
    let B : ℝ := 2 * A * |ζ.im| + A ^ 2 + 1
    have hB_pos : 0 < B := by positivity
    let ε : ℝ := min (min (r₀ / (2 * (A + 1))) 1)
      (min (|ζ.re| / 2) ((|ζ.re| / (2 * B)) ^ (1 / α)))
    have hε_pos : 0 < ε := lt_min (lt_min (by positivity) one_pos)
      (lt_min (half_pos habs_pos) (Real.rpow_pos_of_pos (by positivity) _))
    have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    let t : ℝ := ε * sgn
    have ht_abs : |t| = ε := by rw [abs_mul, abs_of_pos hε_pos, hsgn_abs, mul_one]
    let y : ℝ := -A * ε ^ (1 + α)
    let η : ℂ := (t : ℂ) + (y : ℂ) * Complex.I
    have hη_re : η.re = t := by simp [η]
    have hη_im : η.im = y := by simp [η]
    have hε_pow_le : ε ^ (1 + α) ≤ ε := by
      rw [Real.rpow_add hε_pos, Real.rpow_one]
      exact mul_le_of_le_one_right hε_pos.le (Real.rpow_le_one hε_pos.le hε1 hα0.le)
    have hη_norm : ‖η‖ < r₀ := by
      have h1 : ‖η‖ ≤ |t| + |y| := by
        calc ‖η‖ ≤ ‖(t : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |t| + |y| := by simp [Complex.norm_real]
      have h2 : |y| ≤ A * ε := by
        dsimp [y]
        rw [abs_mul, abs_neg, abs_of_pos hA_pos, abs_of_pos (Real.rpow_pos_of_pos hε_pos _)]
        exact mul_le_mul_of_nonneg_left hε_pow_le hA_pos.le
      have h3 : ε ≤ r₀ / (2 * (A + 1)) := (min_le_left _ _).trans (min_le_left _ _)
      have h4 : (A + 1) * ε ≤ r₀ / 2 := by
        have := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ A + 1 by positivity)
        have hsimp : (A + 1) * (r₀ / (2 * (A + 1))) = r₀ / 2 := by
          field_simp [(by positivity : (0 : ℝ) < A + 1).ne']
        linarith
      rw [ht_abs] at h1
      linarith
    let ξ : ℂ := w₀ + u⁻¹ * η
    have hξ_not_D : ξ ∉ D := fun hξD ↦ by
      have hξ_norm : ‖ξ - w₀‖ < r₀ := by
        simpa [ξ, norm_mul, norm_inv, hu] using hη_norm
      have h1 := hDin ξ hξD hξ_norm
      have huξ : u * (ξ - w₀) = η := by
        simp only [ξ, add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
      rw [huξ, hη_re, hη_im, ht_abs] at h1
      dsimp [y] at h1; linarith
    have hξ_not_ball : ξ ∉ ball w ‖w - w₀‖ := fun hb ↦ hξ_not_D (hball_D hb)
    have hdist_ge : ‖ζ‖ ^ 2 ≤ ‖ζ - η‖ ^ 2 := by
      rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at hξ_not_ball
      have hnorm_eq : ‖w - ξ‖ = ‖ζ - η‖ := by
        have : u * (w - ξ) = ζ - η := by
          simp only [ζ, ξ, show w - (w₀ + u⁻¹ * η) = (w - w₀) - u⁻¹ * η by ring, mul_sub,
            ← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
        rw [← this, norm_mul, hu, one_mul]
      rw [hnorm_eq, ← hζ_norm] at hξ_not_ball
      simpa [sq] using mul_self_le_mul_self (norm_nonneg _) hξ_not_ball
    have hdiff_sq : ‖ζ - η‖ ^ 2 - ‖ζ‖ ^ 2 =
        -2 * ε * |ζ.re| + ε ^ 2 + 2 * A * ζ.im * ε ^ (1 + α) + A ^ 2 * ε ^ (2 + 2 * α) := by
      have h1 : ‖ζ - η‖ ^ 2 = (ζ.re - t) ^ 2 + (ζ.im - y) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, hη_re, hη_im]; ring
      have h2 : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have htsq : t ^ 2 = ε ^ 2 := by
        have := congrArg (· ^ 2) ht_abs; simpa [sq_abs] using this
      have htz : t * ζ.re = ε * |ζ.re| := by dsimp [t]; rw [mul_assoc, hsgn_mul]
      have hy2 : y ^ 2 = A ^ 2 * ε ^ (2 + 2 * α) := by
        dsimp [y]
        rw [mul_pow, ← Real.rpow_natCast (ε ^ (1 + α)) 2, ← Real.rpow_mul hε_pos.le]
        ring_nf
      rw [h1, h2]
      calc (ζ.re - t) ^ 2 + (ζ.im - y) ^ 2 - (ζ.re ^ 2 + ζ.im ^ 2)
          = -2 * (t * ζ.re) + t ^ 2 - 2 * ζ.im * y + y ^ 2 := by ring
        _ = -2 * ε * |ζ.re| + ε ^ 2 + 2 * A * ζ.im * ε ^ (1 + α) + A ^ 2 * ε ^ (2 + 2 * α) := by
            rw [htz, htsq, hy2]; dsimp [y]; ring
    have herr1 : ε ^ 2 ≤ ε * (|ζ.re| / 2) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hε_pos.le
    have hεa_le : ε ^ α ≤ |ζ.re| / (2 * B) := by
      calc ε ^ α ≤ (((|ζ.re| / (2 * B)) ^ (1 / α))) ^ α :=
            Real.rpow_le_rpow hε_pos.le ((min_le_right _ _).trans (min_le_right _ _)) hα0.le
        _ = |ζ.re| / (2 * B) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
    have herr2 : 2 * A * ζ.im * ε ^ (1 + α) + A ^ 2 * ε ^ (2 + 2 * α) ≤ ε * (|ζ.re| / 2) := by
      have hp1 : ε ^ (1 + α) = ε * ε ^ α := by rw [Real.rpow_add hε_pos, Real.rpow_one]
      have hp2 : ε ^ (2 + 2 * α) ≤ ε * ε ^ α := by
        have hle : 1 + α ≤ 2 + 2 * α := by linarith
        rw [← hp1]; exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε1 hle
      have h1 : 2 * A * ζ.im * ε ^ (1 + α) ≤ 2 * A * |ζ.im| * (ε * ε ^ α) := by
        rw [hp1, mul_assoc (2 * A), mul_assoc (2 * A)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_abs_self ζ.im) (by positivity)) (by positivity)
      have h2 : A ^ 2 * ε ^ (2 + 2 * α) ≤ A ^ 2 * (ε * ε ^ α) :=
        mul_le_mul_of_nonneg_left hp2 (sq_nonneg A)
      calc 2 * A * ζ.im * ε ^ (1 + α) + A ^ 2 * ε ^ (2 + 2 * α)
          ≤ (2 * A * |ζ.im| + A ^ 2) * (ε * ε ^ α) := by linarith
        _ ≤ B * (ε * ε ^ α) :=
            mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)
        _ = ε * (B * ε ^ α) := by ring
        _ ≤ ε * (B * (|ζ.re| / (2 * B))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεa_le hB_pos.le) hε_pos.le
        _ = ε * (|ζ.re| / 2) := by field_simp [hB_pos.ne']
    have hneg : ‖ζ - η‖ ^ 2 - ‖ζ‖ ^ 2 < 0 := by
      rw [hdiff_sq]
      have : 0 < ε * |ζ.re| := mul_pos hε_pos habs_pos
      linarith
    linarith
  have him_pos : 0 < ζ.im := by
    have h1 := hDin w hwD hwr
    simpa [ζ, hre0, Real.zero_rpow (by linarith : (1 + α) ≠ 0)] using h1
  have him_eq : ζ.im = ‖w - w₀‖ := by
    have hsq : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hre0, zero_pow two_ne_zero, zero_add, hζ_norm] at hsq
    nlinarith [norm_nonneg (w - w₀)]
  exact Complex.ext (by simp [hre0]) (by simp [him_eq])

end Complex

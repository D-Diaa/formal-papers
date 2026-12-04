/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.BesselWolff
public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.Solution
public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.Truncation

import PaperLib.Analysis.NonlinearPotentialPDE.CapacityCutoffs
import PaperLib.Analysis.NonlinearPotentialPDE.EssentialLiminf
import TauCeti.Analysis.Sobolev.Poincare.Slab

/-!
# Diffuse-Measure $L^1$-Lebesgue Points for Weak Dirichlet Gradients

This module establishes the $\sigma$-almost-everywhere $L^1$-Lebesgue point theorem for functions
with weak Dirichlet gradient `HasWeakDirichletGrad p Ω w gw` ($1 < p$) and any finite $p$-capacity
diffuse measure $\sigma$ on an open domain $\Omega \subseteq \mathbb{R}^N$. The proof extracts a
fast Cauchy sequence of smooth test functions, dominates their Hardy–Littlewood maximal functions
via smooth bump convolutions and log-sum-exp smooth maxima on finite covers of compact subsets,
and applies the strong-type $(p, p)$ Hardy–Littlewood maximal inequality together with the ball
$p$-Poincaré inequality.

## Main declarations

* `TauCeti.PDE.ae_tendsto_average_abs_sub_of_hasWeakDirichletGrad`: $\sigma$-a.e. $L^1$-Lebesgue
  point theorem for `HasWeakDirichletGrad p Ω w gw` ($1 < p$) and any finite $p$-capacity diffuse
  measure $\sigma$.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Smooth Maximal Approximations and Diffuse $L^1$-Lebesgue Points -/

section DiffuseLebesgue

variable {N : ℕ}

private lemma ofReal_setAverage_ball_eq {x : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : IntegrableOn F (Metric.ball x r) volume)
    (hFnn : ∀ y, 0 ≤ F y) :
    ENNReal.ofReal (⨍ y in Metric.ball x r, F y ∂volume) =
      ⨍⁻ y in Metric.ball x r, ‖F y‖ₑ ∂volume := by
  rw [setAverage_eq, smul_eq_mul, Measure.real,
    ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos
      (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne),
    ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    ofReal_integral_eq_lintegral_ofReal hF (Eventually.of_forall hFnn),
    setLAverage_eq, ENNReal.div_eq_inv_mul]
  congr 1; exact lintegral_congr fun y ↦ (Real.eNorm_eq_ofReal (hFnn y)).symm

private lemma sum_half_pow_le_two_local (M : ℕ) : ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k ≤ 2 := by
  rw [geom_sum_eq (by norm_num),
    show ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ M by ring]
  linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M by positivity]

/-- Smooth regularized absolute value `y ↦ √((φ y)^2 + η^2) - η` of a test function `φ`. -/
private lemma smoothAbs_props {Ω : Set (EuclideanSpace ℝ (Fin N))} {hΩ : IsOpen Ω}
    (φ : 𝓓(⟨Ω, hΩ⟩, ℝ)) {η : ℝ} (hη : 0 < η) :
    let h : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ Real.sqrt ((φ y) ^ 2 + η ^ 2) - η
    ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ Ω ∧
      (∀ y, 0 ≤ h y ∧ h y ≤ |φ y| ∧ |φ y| - η ≤ h y) ∧
      ∀ y, ‖gradient h y‖ ≤ ‖gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ) y‖ := by
  intro h
  have hpos : ∀ y, 0 < (φ y) ^ 2 + η ^ 2 := fun y ↦ by positivity
  have hcd : ContDiff ℝ ∞ h := ContDiff.sub (contDiff_iff_contDiffAt.mpr fun y ↦
    (Real.contDiffAt_sqrt (hpos y).ne').comp y ((φ.contDiff.pow 2).add contDiff_const).contDiffAt)
    contDiff_const
  have hsupp : Function.support h ⊆ Function.support (φ : EuclideanSpace ℝ (Fin N) → ℝ) :=
    fun y hy h0 ↦ hy (by simp [h, h0, Real.sqrt_sq hη.le])
  refine ⟨hcd, φ.hasCompactSupport.mono' (hsupp.trans subset_closure),
    (closure_mono hsupp).trans φ.tsupport_subset, fun y ↦ ⟨?_, ?_, ?_⟩, fun y ↦ ?_⟩
  · have := Real.sqrt_le_sqrt (show η ^ 2 ≤ (φ y) ^ 2 + η ^ 2 by nlinarith [sq_nonneg (φ y)])
    rw [Real.sqrt_sq hη.le] at this; dsimp only [h]; linarith
  · have := Real.sqrt_le_sqrt (show (φ y) ^ 2 + η ^ 2 ≤ (|φ y| + η) ^ 2 by
      nlinarith [sq_abs (φ y), abs_nonneg (φ y)])
    rw [Real.sqrt_sq (by positivity)] at this; dsimp only [h]; linarith
  · have := Real.sqrt_le_sqrt (show |φ y| ^ 2 ≤ (φ y) ^ 2 + η ^ 2 by nlinarith [sq_abs (φ y)])
    rw [Real.sqrt_sq (abs_nonneg _)] at this; dsimp only [h]; linarith
  · have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + η ^ 2) (2 * φ y) (φ y) := by
      simpa using (hasDerivAt_pow 2 (φ y)).add_const (η ^ 2)
    have hfd_sq : HasFDerivAt (fun z ↦ (φ z) ^ 2 + η ^ 2)
        ((2 * φ y) • fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) y) y :=
      hd1.comp_hasFDerivAt y (φ.contDiff.differentiable (by simp) y).hasFDerivAt
    have hsq_pos : 0 < Real.sqrt ((φ y) ^ 2 + η ^ 2) := Real.sqrt_pos.mpr (hpos y)
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt t - η)
        (1 / (2 * Real.sqrt ((φ y) ^ 2 + η ^ 2))) ((φ y) ^ 2 + η ^ 2) := by
      simpa [one_div] using (Real.hasDerivAt_sqrt (hpos y).ne').sub_const η
    have hfd_h : HasFDerivAt h ((φ y / Real.sqrt ((φ y) ^ 2 + η ^ 2)) •
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) y) y := by
      have hc := hd2.comp_hasFDerivAt y hfd_sq
      rw [smul_smul, show 1 / (2 * Real.sqrt ((φ y) ^ 2 + η ^ 2)) * (2 * φ y) =
        φ y / Real.sqrt ((φ y) ^ 2 + η ^ 2) by field_simp [hsq_pos.ne']] at hc
      exact hc
    rw [TauCeti.norm_gradient_eq_norm_fderiv, TauCeti.norm_gradient_eq_norm_fderiv, hfd_h.fderiv,
      norm_smul, Real.norm_eq_abs]
    have hle1 : |φ y / Real.sqrt ((φ y) ^ 2 + η ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hsq_pos, div_le_one hsq_pos, ← Real.sqrt_sq (abs_nonneg (φ y))]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_abs (φ y)])
    exact (mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)).trans_eq (one_mul _)

private lemma setIntegral_ball_sub_left (x : EuclideanSpace ℝ (Fin N)) (R : ℝ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) :
    ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, F (x - t) ∂volume =
      ∫ y in Metric.ball x R, F y ∂volume := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have heq : (fun t ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R).indicator
      (fun s ↦ F (x - s)) t) = fun t ↦ (Metric.ball x R).indicator F (x - t) := funext fun t ↦ by
    have hiff : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ↔ x - t ∈ Metric.ball x R := by
      simp [Metric.mem_ball, dist_eq_norm]
    by_cases ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R
    · simp [ht, hiff.mp ht]
    · simp [ht, mt hiff.mpr ht]
  rw [heq]; exact integral_sub_left_eq_self (fun y ↦ (Metric.ball x R).indicator F y) volume x

/-- Two-sided ball-average bounds for convolution with a normalized bump of radii `(r, 2r)`. -/
private lemma bumpConv_scalar_bounds {r : ℝ} (hr : 0 < r)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hFc : Continuous F) (hFsupp : HasCompactSupport F)
    (hFnn : ∀ y, 0 ≤ F y) :
    let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := ⟨r, 2 * r, hr, by linarith⟩
    let u : EuclideanSpace ℝ (Fin N) → ℝ :=
      (b.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
    (∀ x, 0 ≤ u x) ∧
    (∀ x, ⨍ y in Metric.ball x r, F y ∂volume ≤ (2 : ℝ) ^ N * u x) ∧
    (∀ x, ENNReal.ofReal (u x) ≤
      ENNReal.ofReal ((2 : ℝ) ^ N) * TauCeti.maximalFunction volume F x) := by
  intro b u
  have h2r : 0 < 2 * r := by positivity
  have hvol_r_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
  have hvol_scale : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * r))).toReal =
      (2 : ℝ) ^ N * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r)).toReal := by
    rw [volume_ball_eq_ofReal_pow 0 h2r, volume_ball_eq_ofReal_pow 0 hr, mul_pow,
      ENNReal.ofReal_mul (by positivity), mul_assoc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hb_int : Integrable b volume :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hI_lo : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r)).toReal ≤
      ∫ y, b y ∂volume := by
    have h1 : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r)).toReal =
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r, b y ∂volume := by
      rw [← show ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r, (1 : ℝ) ∂volume =
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r)).toReal by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]]
      exact setIntegral_congr_fun measurableSet_ball fun y hy ↦
        (b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)).symm
    exact h1.le.trans (setIntegral_le_integral hb_int (Eventually.of_forall fun _ ↦ b.nonneg))
  have hI_hi : ∫ y, b y ∂volume ≤
      (2 : ℝ) ^ N * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r)).toReal := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
        Function.notMem_support.mp fun hm ↦ hy (b.support_eq ▸ hm), ← hvol_scale]
    exact (setIntegral_mono_on hb_int.integrableOn (integrableOn_const measure_ball_lt_top.ne)
      measurableSet_ball fun _ _ ↦ b.le_one).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real])
  have hI_pos : 0 < ∫ y, b y ∂volume := hvol_r_pos.trans_le hI_lo
  have hF_int : Integrable F volume := hFc.integrable_of_hasCompactSupport hFsupp
  have hprod_int : ∀ x, Integrable (fun t ↦ b.normed volume t * F (x - t)) volume := fun x ↦ by
    obtain ⟨M, hM⟩ := hFsupp.exists_bound_of_continuous hFc
    refine (b.integrable_normed.mul_const (max M 0)).mono'
      (b.continuous_normed.aestronglyMeasurable.mul
        (hFc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (b.nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left ((hM (x - t)).trans (le_max_left M 0)) (b.nonneg_normed t))
  refine ⟨fun x ↦ integral_nonneg fun t ↦ mul_nonneg (b.nonneg_normed t) (hFnn (x - t)),
    fun x ↦ ?_, fun x ↦ ?_⟩
  · have hvol_eq : (volume (Metric.ball x r)).toReal =
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r)).toReal := by
      rw [volume_ball_eq_ofReal_pow x hr, volume_ball_eq_ofReal_pow 0 hr]
    have h1 : ((2 : ℝ) ^ N)⁻¹ * ⨍ y in Metric.ball x r, F y ∂volume ≤ u x := by
      rw [setAverage_eq, smul_eq_mul, Measure.real, hvol_eq, ← setIntegral_ball_sub_left x r F,
        ← mul_assoc, ← integral_const_mul]
      refine (setIntegral_mono_on ((hF_int.comp_sub_left x).const_mul _).integrableOn
        (hprod_int x).integrableOn measurableSet_ball fun t ht ↦
        mul_le_mul_of_nonneg_right ?_ (hFnn (x - t))).trans (setIntegral_le_integral (hprod_int x)
          (Eventually.of_forall fun t ↦ mul_nonneg (b.nonneg_normed t) (hFnn (x - t))))
      rw [b.normed_def, b.one_of_mem_closedBall (Metric.ball_subset_closedBall ht), one_div,
        ← mul_inv, mul_comm]
      exact inv_anti₀ hI_pos (hI_hi.trans_eq (mul_comm _ _))
    have h2 : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    calc ⨍ y in Metric.ball x r, F y ∂volume
        = (2 : ℝ) ^ N * (((2 : ℝ) ^ N)⁻¹ * ⨍ y in Metric.ball x r, F y ∂volume) := by
          field_simp [h2.ne']
      _ ≤ (2 : ℝ) ^ N * u x := mul_le_mul_of_nonneg_left h1 h2.le
  · have hu_le : u x ≤ (2 : ℝ) ^ N * ⨍ y in Metric.ball x (2 * r), F y ∂volume := by
      have hvol_eq2 : (volume (Metric.ball x (2 * r))).toReal =
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * r))).toReal := by
        rw [volume_ball_eq_ofReal_pow x h2r, volume_ball_eq_ofReal_pow 0 h2r]
      have heq_u : u x = ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * r),
          b.normed volume t * F (x - t) ∂volume :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
          have hb0 : b.normed volume t = 0 := Function.notMem_support.mp fun hm ↦
            ht (b.support_normed_eq (μ := volume) ▸ hm)
          simp [hb0]).symm
      rw [heq_u, setAverage_eq, smul_eq_mul, Measure.real, hvol_eq2,
        ← setIntegral_ball_sub_left x (2 * r) F, ← mul_assoc, ← integral_const_mul]
      refine setIntegral_mono_on (hprod_int x).integrableOn
        ((hF_int.comp_sub_left x).const_mul _).integrableOn measurableSet_ball fun t _ ↦
        mul_le_mul_of_nonneg_right ?_ (hFnn (x - t))
      have hcoeff : (2 : ℝ) ^ N *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * r))).toReal⁻¹ =
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r)).toReal⁻¹ := by
        rw [hvol_scale, mul_inv]; have : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        field_simp [this.ne', hvol_r_pos.ne']
      rw [hcoeff, b.normed_def, div_eq_inv_mul]
      exact ((mul_le_mul_of_nonneg_left b.le_one (inv_nonneg.mpr hI_pos.le)).trans_eq
        (mul_one _)).trans (inv_anti₀ hvol_r_pos hI_lo)
    calc ENNReal.ofReal (u x)
        ≤ ENNReal.ofReal ((2 : ℝ) ^ N) *
            ENNReal.ofReal (⨍ y in Metric.ball x (2 * r), F y ∂volume) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal hu_le
      _ = ENNReal.ofReal ((2 : ℝ) ^ N) * ⨍⁻ y in Metric.ball x (2 * r), ‖F y‖ₑ ∂volume := by
          rw [ofReal_setAverage_ball_eq h2r hF_int.integrableOn hFnn]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ N) * TauCeti.maximalFunction volume F x :=
          mul_le_mul' le_rfl (TauCeti.setLAverage_le_maximalFunction volume F x h2r)

/-- Smooth bump convolution properties including smooth regularity and gradient maximal bound. -/
private lemma bumpConv_smooth_props {r : ℝ} (hr : 0 < r)
    {h : EuclideanSpace ℝ (Fin N) → ℝ} (hh_cd : ContDiff ℝ ∞ h) (hh_supp : HasCompactSupport h)
    (hh_nn : ∀ y, 0 ≤ h y) :
    let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := ⟨r, 2 * r, hr, by linarith⟩
    let u : EuclideanSpace ℝ (Fin N) → ℝ :=
      (b.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
    ContDiff ℝ ∞ u ∧ (∀ x, 0 ≤ u x) ∧
    (∀ x, ⨍ y in Metric.ball x r, h y ∂volume ≤ (2 : ℝ) ^ N * u x) ∧
    (∀ x, ENNReal.ofReal (u x) ≤
      ENNReal.ofReal ((2 : ℝ) ^ N) * TauCeti.maximalFunction volume h x) ∧
    (∀ x, ENNReal.ofReal ‖gradient u x‖ ≤
      ENNReal.ofReal ((2 : ℝ) ^ N) * TauCeti.maximalFunction volume (gradient h) x) := by
  intro b u
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hsc := bumpConv_scalar_bounds hr hh_cd.continuous hh_supp hh_nn
  refine ⟨b.hasCompactSupport_normed.contDiff_convolution_left L b.contDiff_normed
      hh_cd.continuous.locallyIntegrable, hsc.1, hsc.2.1, hsc.2.2, fun x ↦ ?_⟩
  have hsc_g := (bumpConv_scalar_bounds hr (hh_cd.continuous_gradient (by simp)).norm
    ((hh_supp.fderiv ℝ).comp_left (map_zero _)).norm (fun _ ↦ norm_nonneg _)).2.2 x
  have hbn_loc : LocallyIntegrable (b.normed volume) volume :=
    (b.continuous_normed (μ := volume)).locallyIntegrable
  have hfd := (hh_supp.hasFDerivAt_convolution_right L hbn_loc (hh_cd.of_le (by simp)) x).fderiv
  have hgnorm_le : ‖gradient u x‖ ≤
      ((b.normed volume) ⋆[L, volume] (fun y ↦ ‖gradient h y‖)) x := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv, hfd]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall
      fun t ↦ ?_))
    have hsm : (L.precompR (EuclideanSpace ℝ (Fin N))) (b.normed volume t) (fderiv ℝ h (x - t)) =
        b.normed volume t • fderiv ℝ h (x - t) := by ext v; rfl
    dsimp only
    rw [hsm, norm_smul, Real.norm_of_nonneg (b.nonneg_normed t),
      ← TauCeti.norm_gradient_eq_norm_fderiv]; rfl
  have hmax_eq : TauCeti.maximalFunction volume (fun y ↦ ‖gradient h y‖) x =
      TauCeti.maximalFunction volume (gradient h) x := by
    simp only [TauCeti.maximalFunction_def]
    refine iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
    rw [setLAverage_eq, setLAverage_eq]; congr 1
    exact lintegral_congr fun y ↦ by rw [Real.eNorm_eq_ofReal (norm_nonneg _), ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal hgnorm_le).trans (hmax_eq ▸ hsc_g)

/-- Smooth log-sum-exp maximum `S_δ` of a finite nonempty family of nonnegative smooth functions. -/
private lemma smoothMax_props {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (u : ι → EuclideanSpace ℝ (Fin N) → ℝ)
    (hu_cd : ∀ i ∈ s, ContDiff ℝ ∞ (u i)) (hu_nn : ∀ i ∈ s, ∀ x, 0 ≤ u i x)
    {δ : ℝ} (hδ : 0 < δ) :
    let S : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun x ↦ δ * Real.log (∑ i ∈ s, Real.exp (u i x / δ)) - δ * Real.log (s.card : ℝ)
    ContDiff ℝ ∞ S ∧ (∀ x, 0 ≤ S x) ∧
    (∀ x, ∀ i ∈ s, u i x - δ * Real.log (s.card : ℝ) ≤ S x) ∧
    (∀ x (M : ℝ), (∀ i ∈ s, u i x ≤ M) → S x ≤ M) ∧
    (∀ x (G : ℝ), (∀ i ∈ s, ‖gradient (u i) x‖ ≤ G) → ‖gradient S x‖ ≤ G) := by
  intro S
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hZ_pos : ∀ x, 0 < ∑ i ∈ s, Real.exp (u i x / δ) := fun x ↦
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs
  have hZ_cd : ContDiff ℝ ∞ (fun x ↦ ∑ i ∈ s, Real.exp (u i x / δ)) :=
    ContDiff.sum fun i hi ↦ Real.contDiff_exp.comp ((hu_cd i hi).div_const δ)
  refine ⟨(contDiff_const.mul (hZ_cd.log fun x ↦ (hZ_pos x).ne')).sub contDiff_const,
    fun x ↦ ?_, fun x i hi ↦ ?_, fun x M hM ↦ ?_, fun x G hG ↦ ?_⟩
  · have hge : (s.card : ℝ) ≤ ∑ i ∈ s, Real.exp (u i x / δ) :=
      (by simp : (s.card : ℝ) = ∑ _ ∈ s, (1 : ℝ)).le.trans
        (Finset.sum_le_sum fun i hi ↦ Real.one_le_exp (div_nonneg (hu_nn i hi x) hδ.le))
    dsimp only [S]; nlinarith [Real.log_le_log hcard_pos hge]
  · have hlog : Real.log (Real.exp (u i x / δ)) ≤ Real.log (∑ j ∈ s, Real.exp (u j x / δ)) :=
      Real.log_le_log (Real.exp_pos _)
        (Finset.single_le_sum (fun j _ ↦ (Real.exp_pos (u j x / δ)).le) hi)
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at hmul; dsimp only [S]; linarith
  · have hsum : ∑ i ∈ s, Real.exp (u i x / δ) ≤ (s.card : ℝ) * Real.exp (M / δ) :=
      (Finset.sum_le_sum fun i hi ↦
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hM i hi) hδ.le)).trans_eq (by simp)
    have hlog := Real.log_le_log (hZ_pos x) hsum
    rw [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hδ.le
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at hmul; dsimp only [S]; linarith
  · set Z : ℝ := ∑ i ∈ s, Real.exp (u i x / δ); have hZ : 0 < Z := hZ_pos x
    have hfd_sum : HasFDerivAt (fun y ↦ ∑ i ∈ s, Real.exp (u i y / δ))
        (∑ i ∈ s, (Real.exp (u i x / δ) / δ) • fderiv ℝ (u i) x) x :=
      HasFDerivAt.fun_sum fun i hi ↦ by
        have hdiv : HasFDerivAt (fun y ↦ u i y / δ) (δ⁻¹ • fderiv ℝ (u i) x) x := by
          simpa only [div_eq_inv_mul] using
            ((hu_cd i hi).differentiable (by simp) x).hasFDerivAt.const_mul δ⁻¹
        have h := (Real.hasDerivAt_exp (u i x / δ)).comp_hasFDerivAt x hdiv
        rwa [smul_smul, ← div_eq_mul_inv] at h
    have hfd_S : HasFDerivAt S (∑ i ∈ s, (Real.exp (u i x / δ) / Z) • fderiv ℝ (u i) x) x := by
      have h1 := ((hfd_sum.log hZ.ne').const_mul δ).sub_const (δ * Real.log (s.card : ℝ))
      have heq : δ • (Z⁻¹ • ∑ i ∈ s, (Real.exp (u i x / δ) / δ) • fderiv ℝ (u i) x) =
          ∑ i ∈ s, (Real.exp (u i x / δ) / Z) • fderiv ℝ (u i) x := by
        rw [smul_smul, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; congr 1; field_simp [hδ.ne', hZ.ne']
      rwa [heq] at h1
    rw [TauCeti.norm_gradient_eq_norm_fderiv, hfd_S.fderiv]
    calc ‖∑ i ∈ s, (Real.exp (u i x / δ) / Z) • fderiv ℝ (u i) x‖
        ≤ ∑ i ∈ s, (Real.exp (u i x / δ) / Z) * ‖gradient (u i) x‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hZ.le),
              TauCeti.norm_gradient_eq_norm_fderiv])
      _ ≤ (∑ i ∈ s, Real.exp (u i x / δ) / Z) * G := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (hG i hi) (div_nonneg (Real.exp_pos _).le hZ.le)
      _ = G := by rw [← Finset.sum_div, div_self hZ.ne', one_mul]

/-- Smooth cutoff-localized maximal dominator for a single test function `φ` on a finite radius set,
with gradient `L^p` constant depending only on `(n, p, R, G_K)`. -/
private lemma exists_smooth_maximal_dom_of_testFunction {n : ℕ} {p : ℝ} (hp1 : 1 < p)
    {Ω K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 < R) (hΩR : Ω ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R)
    {χ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_tsub : tsupport χ ⊆ Ω)
    (hχ_01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχ_one : ∀ x ∈ K, χ x = 1)
    {G_K : ℝ} (hG_K : 0 ≤ G_K) (hχ_grad : ∀ x, ‖gradient χ x‖ ≤ G_K)
    (φ : 𝓓(⟨Ω, hΩ⟩, ℝ)) {t : ℝ} (ht : 0 < t)
    (Rset : Finset {r : ℝ // 0 < r}) (hRne : Rset.Nonempty) :
    let C_HL : ℝ :=
      (2 * p * (2 : ℝ) ^ (p - 1) / (p - 1) * (4 : ℝ) ^ (n + 1)) ^ (1 / p)
    let C_tot : ℝ := (2 : ℝ) ^ (2 * (n + 1) + 2) * C_HL * (1 + 2 * R * G_K)
    let hη : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      fun y ↦ Real.sqrt ((φ y) ^ 2 + (t / 2) ^ 2) - t / 2
    let u : {r : ℝ // 0 < r} → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun r ↦
      ((⟨r.1, 2 * r.1, r.2, by linarith [r.2]⟩ :
        ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1)))).normed volume)
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] hη
    ∃ g : 𝓓(⟨Ω, hΩ⟩, ℝ),
      (∀ x, 0 ≤ g x) ∧
      (∀ x ∈ K, (∃ r ∈ Rset, t / (2 : ℝ) ^ (n + 2) < u r x) → 1 ≤ g x) ∧
      (eLpNorm (gradient (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) (ENNReal.ofReal p)
        (volume.restrict Ω)).toReal ≤
        (C_tot / t) *
          (eLpNorm (gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) (ENNReal.ofReal p)
            (volume.restrict Ω)).toReal := by
  intro C_HL C_tot hη u
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpE_gt1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := ENNReal.one_lt_ofReal.mpr hp1
  have hpE_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := hpE_gt1.le
  obtain ⟨hh_cd, hh_supp, _, hh_bd, hh_grad⟩ := smoothAbs_props φ (half_pos ht)
  have hu_props := fun r : {r : ℝ // 0 < r} ↦
    bumpConv_smooth_props r.2 hh_cd hh_supp (fun y ↦ (hh_bd y).1)
  set c : ℝ := t / (2 : ℝ) ^ (n + 2); have hc_pos : 0 < c := by positivity
  have hlog_nn : 0 ≤ Real.log (Rset.card : ℝ) := Real.log_nonneg (by exact_mod_cast hRne.card_pos)
  set δ : ℝ := (c / 2) / (Real.log (Rset.card : ℝ) + 1); have hδ_pos : 0 < δ := by positivity
  have hδ_log : δ * Real.log (Rset.card : ℝ) ≤ c / 2 := by
    dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  set S : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun x ↦ δ * Real.log (∑ r ∈ Rset, Real.exp (u r x / δ)) - δ * Real.log (Rset.card : ℝ)
  obtain ⟨hS_cd, hS_nn, hS_ge, hS_le, hS_grad⟩ := smoothMax_props Rset hRne u
    (fun r _ ↦ (hu_props r).1) (fun r _ x ↦ (hu_props r).2.1 x) hδ_pos
  set gf : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ (2 / c) * (χ x * S x)
  have hgf_supp : Function.support gf ⊆ Function.support χ := fun x hx h0 ↦ hx (by simp [gf, h0])
  let g : 𝓓(⟨Ω, hΩ⟩, ℝ) := ⟨gf, contDiff_const.mul (hχ_cd.mul hS_cd),
    hχ_supp.mono' (hgf_supp.trans subset_closure), (closure_mono hgf_supp).trans hχ_tsub⟩
  refine ⟨g, fun x ↦ mul_nonneg (by positivity) (mul_nonneg (hχ_01 x).1 (hS_nn x)),
    fun x hxK ⟨r, hr, hru⟩ ↦ ?_, ?_⟩
  · change 1 ≤ (2 / c) * (χ x * S x); rw [hχ_one x hxK, one_mul]
    have hS_lo : c / 2 ≤ S x := by linarith [hS_ge x r hr, hδ_log]
    calc (1 : ℝ) = (2 / c) * (c / 2) := by field_simp [hc_pos.ne']
      _ ≤ (2 / c) * S x := mul_le_mul_of_nonneg_left hS_lo (by positivity)
  · have hlift : ∀ {a : ℝ} {M : ℝ≥0∞} {f : {r : ℝ // 0 < r} → ℝ},
        (∀ B : ℝ, (∀ r ∈ Rset, f r ≤ B) → a ≤ B) →
        (∀ r, ENNReal.ofReal (f r) ≤ ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) * M) →
        ENNReal.ofReal a ≤ ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) * M := fun {a M f} ha hf ↦ by
      by_cases htop : M = ⊤
      · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
      · set B := (2 : ℝ) ^ (n + 1) * M.toReal
        have hB : ENNReal.ofReal B = ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) * M := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal htop]
        rw [← hB]
        exact ENNReal.ofReal_le_ofReal (ha B fun r _ ↦
          (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ((hf r).trans_eq hB.symm))
    have hM_hη : ∀ x, TauCeti.maximalFunction volume hη x ≤
        TauCeti.maximalFunction volume (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x := fun x ↦
      TauCeti.maximalFunction_mono_ae (Eventually.of_forall fun y ↦ by
        rw [Real.eNorm_eq_ofReal (hh_bd y).1, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hh_bd y).2.1)
    have hM_gh : ∀ x, TauCeti.maximalFunction volume (gradient hη) x ≤
        TauCeti.maximalFunction volume (gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) x :=
      fun x ↦ TauCeti.maximalFunction_mono_ae (Eventually.of_forall fun y ↦ by
        rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hh_grad y))
    have hS_enorm : ∀ x, ‖S x‖ₑ ≤ ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) *
        TauCeti.maximalFunction volume (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x := fun x ↦
      Real.eNorm_eq_ofReal (hS_nn x) ▸ hlift (hS_le x) fun r ↦
        ((hu_props r).2.2.2.1 x).trans (mul_le_mul' le_rfl (hM_hη x))
    have hgS_enorm : ∀ x, ‖gradient S x‖ₑ ≤ ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) *
        TauCeti.maximalFunction volume (gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) x :=
      fun x ↦ ofReal_norm (gradient S x) ▸ hlift (hS_grad x) fun r ↦
        ((hu_props r).2.2.2.2 x).trans (mul_le_mul' le_rfl (hM_gh x))
    have hgrad_g_pt : ∀ x, ‖gradient (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x‖ₑ ≤
        ENNReal.ofReal (2 / c * (2 : ℝ) ^ (n + 1)) *
          (ENNReal.ofReal G_K *
              TauCeti.maximalFunction volume (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x +
            TauCeti.maximalFunction volume
              (gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) x) := fun x ↦ by
      have hfd_g : HasFDerivAt gf ((2 / c) • (S x • fderiv ℝ χ x + χ x • fderiv ℝ S x)) x := by
        have h : HasFDerivAt (fun y ↦ (2 / c) * (χ y * S y))
            ((2 / c) • (χ x • fderiv ℝ S x + S x • fderiv ℝ χ x)) x :=
          (((hχ_cd.differentiable (by simp) x).hasFDerivAt.mul
            (hS_cd.differentiable (by simp) x).hasFDerivAt).const_mul (2 / c))
        rw [add_comm (χ x • fderiv ℝ S x)] at h
        exact h
      have hng : ‖gradient (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x‖ ≤
          (2 / c) * (G_K * S x + ‖gradient S x‖) := by
        change ‖gradient gf x‖ ≤ _
        rw [TauCeti.norm_gradient_eq_norm_fderiv, hfd_g.fderiv, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hS_nn x),
          Real.norm_of_nonneg (hχ_01 x).1, ← TauCeti.norm_gradient_eq_norm_fderiv,
          ← TauCeti.norm_gradient_eq_norm_fderiv]
        nlinarith [hχ_grad x, (hχ_01 x).2, hS_nn x, norm_nonneg (gradient S x)]
      calc ‖gradient (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x‖ₑ
          ≤ ENNReal.ofReal (2 / c) * (ENNReal.ofReal G_K * ‖S x‖ₑ + ‖gradient S x‖ₑ) := by
            rw [← ofReal_norm, Real.eNorm_eq_ofReal (hS_nn x), ← ofReal_norm,
              ← ENNReal.ofReal_mul hG_K,
              ← ENNReal.ofReal_add (mul_nonneg hG_K (hS_nn x)) (norm_nonneg _),
              ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal hng
        _ ≤ ENNReal.ofReal (2 / c * (2 : ℝ) ^ (n + 1)) * _ := by
            rw [ENNReal.ofReal_mul (by positivity)]
            exact (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (hS_enorm x))
              (hgS_enorm x))).trans_eq (by ring)
    have hCHL_eq :
        TauCeti.maximalFunctionConst (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
            (ENNReal.ofReal p).toReal ^
          (1 / (ENNReal.ofReal p).toReal) = ENNReal.ofReal C_HL := by
      rw [TauCeti.maximalFunctionConst_def, ENNReal.toReal_ofReal hp0.le,
        show finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 by simp,
        show (4 : ℝ≥0∞) ^ (n + 1) = ENNReal.ofReal ((4 : ℝ) ^ (n + 1)) by
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_mul (by have := sub_pos.mpr hp1; positivity),
        ENNReal.ofReal_rpow_of_nonneg (by have := sub_pos.mpr hp1; positivity) (by positivity)]
    have hMφ : eLpNorm (TauCeti.maximalFunction volume (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C_HL *
          eLpNorm (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (ENNReal.ofReal p) volume :=
      hCHL_eq ▸ TauCeti.eLpNorm_maximalFunction_le volume φ.continuous.eNorm.aemeasurable
        hpE_gt1 ENNReal.ofReal_ne_top
    have hMgφ : eLpNorm (TauCeti.maximalFunction volume
        (gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C_HL * eLpNorm (gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
          (ENNReal.ofReal p) volume :=
      hCHL_eq ▸ TauCeti.eLpNorm_maximalFunction_le volume
        (φ.contDiff.continuous_gradient (by simp)).eNorm.aemeasurable hpE_gt1 ENNReal.ofReal_ne_top
    have hpoin : eLpNorm (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (2 * R) * eLpNorm (gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
          (ENNReal.ofReal p) volume := by
      have hp_f := TauCeti.eLpNorm_le_eLpNorm_fderiv_of_support_subset_ball
        (φ.contDiff.of_le (by simp)) ((subset_tsupport _).trans (φ.tsupport_subset.trans hΩR))
        hpE_ge1
      rwa [eLpNorm_congr_norm_ae
        (φ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable
        (φ.contDiff.continuous_gradient (by simp)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (TauCeti.norm_gradient_eq_norm_fderiv _ x).symm)] at hp_f
    have hgradφ_vol : eLpNorm (gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
        (ENNReal.ofReal p) volume =
        eLpNorm (gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
          (ENNReal.ofReal p) (volume.restrict Ω) :=
      (eLpNorm_restrict_eq_of_support_subset (φ.contDiff.continuous_gradient (by simp)
        ).aestronglyMeasurable fun x hx ↦ φ.tsupport_subset (tsupport_fderiv_subset ℝ
          (subset_closure fun h0 ↦ hx (by simp [gradient, h0])))).symm
    have hconst_mul : ∀ (a : ℝ≥0∞) {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞},
        a ≠ ⊤ → Measurable F →
        eLpNorm (fun x ↦ a * F x) (ENNReal.ofReal p) volume =
          a * eLpNorm F (ENNReal.ofReal p) volume := fun a F ha hFm ↦ by
      have hm : Measurable (fun x ↦ a * F x) := measurable_const.mul hFm
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top hFm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      simp_rw [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ha),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    have hCHL_nn : 0 ≤ C_HL := by dsimp only [C_HL]; have := sub_pos.mpr hp1; positivity
    have hconst_eq : 2 / c * (2 : ℝ) ^ (n + 1) * (G_K * (C_HL * (2 * R)) + C_HL) = C_tot / t := by
      dsimp only [C_tot, c]
      rw [show (2 : ℝ) ^ (2 * (n + 1) + 2) = 2 * (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ (n + 1) by
        rw [show 2 * (n + 1) + 2 = 1 + (n + 2) + (n + 1) by omega, pow_add, pow_add, pow_one]]
      field_simp [ht.ne']; ring
    have heLp_le : eLpNorm (gradient (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
        (ENNReal.ofReal p) (volume.restrict Ω) ≤ ENNReal.ofReal (C_tot / t) *
          eLpNorm (gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
            (ENNReal.ofReal p) (volume.restrict Ω) := by
      have hm1 : Measurable (TauCeti.maximalFunction volume
          (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) :=
        TauCeti.measurable_maximalFunction volume _
      have hm2 : Measurable (TauCeti.maximalFunction volume
          (gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))) :=
        TauCeti.measurable_maximalFunction volume _
      have h12 : eLpNorm (gradient (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
          (ENNReal.ofReal p) (volume.restrict Ω) ≤
          ENNReal.ofReal (2 / c * (2 : ℝ) ^ (n + 1)) *
            (ENNReal.ofReal G_K * eLpNorm (TauCeti.maximalFunction volume
              (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) (ENNReal.ofReal p) volume +
            eLpNorm (TauCeti.maximalFunction volume
              (gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))) (ENNReal.ofReal p) volume) := by
        have hmono : eLpNorm (gradient (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
              (ENNReal.ofReal p) volume ≤
            eLpNorm (fun x ↦ ENNReal.ofReal (2 / c * (2 : ℝ) ^ (n + 1)) *
              (ENNReal.ofReal G_K *
                  TauCeti.maximalFunction volume (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x +
                TauCeti.maximalFunction volume
                  (gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) x))
              (ENNReal.ofReal p) volume :=
          eLpNorm_mono_eNorm (g.contDiff.continuous_gradient (by simp)).aestronglyMeasurable
            fun x ↦ by simpa only [eNorm_eq_self] using hgrad_g_pt x
        refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hmono.trans ?_)
        have hm12 : Measurable (fun x ↦ ENNReal.ofReal G_K *
            TauCeti.maximalFunction volume (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x +
            TauCeti.maximalFunction volume
              (gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) x) :=
          (measurable_const.mul hm1).add hm2
        rw [hconst_mul _ ENNReal.ofReal_ne_top hm12]
        refine mul_le_mul' le_rfl ?_
        have hadd : eLpNorm (fun x ↦ ENNReal.ofReal G_K *
            TauCeti.maximalFunction volume (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x +
            TauCeti.maximalFunction volume
              (gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) x)
            (ENNReal.ofReal p) volume ≤
            eLpNorm (fun x ↦ ENNReal.ofReal G_K *
              TauCeti.maximalFunction volume (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)
              (ENNReal.ofReal p) volume +
            eLpNorm (TauCeti.maximalFunction volume
              (gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))) (ENNReal.ofReal p) volume :=
          eLpNorm_add_le hpE_ge1
        rwa [hconst_mul _ ENNReal.ofReal_ne_top hm1] at hadd
      refine h12.trans ((mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl
        (hMφ.trans (mul_le_mul' le_rfl hpoin))) hMgφ)).trans_eq ?_)
      have hconstE : ENNReal.ofReal (2 / c * (2 : ℝ) ^ (n + 1)) *
          (ENNReal.ofReal G_K * (ENNReal.ofReal C_HL * ENNReal.ofReal (2 * R)) +
            ENNReal.ofReal C_HL) = ENNReal.ofReal (C_tot / t) := by
        rw [← hconst_eq, ← ENNReal.ofReal_mul hCHL_nn, ← ENNReal.ofReal_mul hG_K,
          ← ENNReal.ofReal_add (by positivity) hCHL_nn, ← ENNReal.ofReal_mul (by positivity)]
      rw [hgradφ_vol, ← hconstE]; ring
    have hgradφ_neTop : eLpNorm (gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
        (ENNReal.ofReal p) (volume.restrict Ω) ≠ ⊤ :=
      ((φ.contDiff.continuous_gradient (by simp)).memLp_of_hasCompactSupport
        ((φ.hasCompactSupport.fderiv ℝ).comp_left (map_zero _))).restrict Ω |>.eLpNorm_ne_top
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgradφ_neTop)
      heLp_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by dsimp only [C_tot]; positivity)] at htoReal

/-- Capacity-nullity of the maximal limsup exceptional set for a fast-decaying sequence of smooth
test functions `d : ℕ → 𝓓(⟨Ω, hΩ⟩, ℝ)` with `‖∇(d k)‖_{L^p(Ω)} ≤ 4^{-k}`. -/
private lemma measure_maximal_limsup_eq_zero {n : ℕ} {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {d : ℕ → 𝓓(⟨Ω, hΩ⟩, ℝ)}
    (hd_grad : ∀ k : ℕ, (eLpNorm (gradient (d k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
      (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ (1 / 4 : ℝ) ^ k)
    (σ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) [IsFiniteMeasure (σ.restrict Ω)]
    (hσ : IsPCapDiffuseOn p Ω σ) :
    σ (⋂ m : ℕ, ⋃ k : ℕ, {x ∈ Ω | ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + k)) <
      TauCeti.maximalFunction volume (d (m + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x}) = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpE_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1.le
  let B := ⋂ m : ℕ, ⋃ k : ℕ, {x ∈ Ω | ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + k)) <
    TauCeti.maximalFunction volume (d (m + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x}
  have hB_meas : MeasurableSet B := MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    (hΩ.inter
      ((TauCeti.lowerSemicontinuous_maximalFunction volume _).isOpen_preimage _)).measurableSet
  have hB_sub : B ⊆ Ω := fun _ hx ↦ (mem_iUnion.mp (mem_iInter.mp hx 0)).choose_spec.1
  refine measure_eq_zero_of_forall_compact_relSobolevCapacity_zero hΩ hσ hB_meas hB_sub
    fun K hKB hK ↦ ?_
  obtain ⟨R₀, hR₀⟩ := hΩb.subset_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
  set R : ℝ := max R₀ 0 + 1; have hR : 0 < R := by positivity
  have hΩR : Ω ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R :=
    hR₀.trans (Metric.closedBall_subset_ball (by dsimp only [R]; linarith [le_max_left R₀ 0]))
  obtain ⟨χ, hχ_cd, hχ_supp, hχ_tsub, hχ_01, hχ_one⟩ :=
    exists_smoothUrysohn_of_isCompact_subset_isOpen hK hΩ (hKB.trans hB_sub)
  obtain ⟨G₀, hG₀⟩ := ((hχ_supp.fderiv ℝ).comp_left (map_zero _)).exists_bound_of_continuous
    (hχ_cd.continuous_gradient (by simp))
  set G_K : ℝ := max G₀ 0
  set C_HL : ℝ := (2 * p * (2 : ℝ) ^ (p - 1) / (p - 1) * (4 : ℝ) ^ (n + 1)) ^ (1 / p)
  set C_tot : ℝ := (2 : ℝ) ^ (2 * (n + 1) + 2) * C_HL * (1 + 2 * R * G_K)
  have hC_tot_nn : 0 ≤ C_tot := by
    dsimp only [C_tot, C_HL, G_K]; have := sub_pos.mpr hp1; positivity
  have hcap_m : ∀ m : ℕ, MeasureTheory.relSobolevCapacity volume p K ⟨Ω, hΩ⟩ ≤
      ENNReal.ofReal ((2 * C_tot * (1 / 2 : ℝ) ^ m) ^ p) := fun m ↦ by
    classical
    let t : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (m + k)
    let hη : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun k y ↦
      Real.sqrt ((d (m + k) y) ^ 2 + (t k / 2) ^ 2) - t k / 2
    let u : ℕ × {r : ℝ // 0 < r} → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun q ↦
      ((⟨q.2.1, 2 * q.2.1, q.2.2, by linarith [q.2.2]⟩ :
        ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1)))).normed volume)
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (hη q.1)
    let W : ℕ × {r : ℝ // 0 < r} → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun q ↦
      {x | t q.1 / (2 : ℝ) ^ (n + 2) < u q x}
    have hW_open : ∀ q, IsOpen (W q) := fun q ↦ by
      have hh := smoothAbs_props (d (m + q.1))
        (half_pos (show 0 < t q.1 by dsimp only [t]; positivity))
      exact isOpen_lt continuous_const
        (bumpConv_smooth_props q.2.2 hh.1 hh.2.1 (fun y ↦ (hh.2.2.2.1 y).1)).1.continuous
    have hK_cov : K ⊆ ⋃ q : ℕ × {r : ℝ // 0 < r}, W q := fun x hxK ↦ by
      rcases mem_iUnion.mp (mem_iInter.mp (hKB hxK) m) with ⟨k, hk⟩
      have hlt : ENNReal.ofReal (t k) <
          TauCeti.maximalFunction volume (d (m + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x := hk.2
      rw [TauCeti.maximalFunction_def, lt_iSup_iff] at hlt
      rcases hlt with ⟨r, hlt'⟩; rw [lt_iSup_iff] at hlt'; rcases hlt' with ⟨hr, havg_lt⟩
      have hd_int : Integrable (fun y ↦ |(d (m + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y|)
          volume :=
        (d (m + k)).continuous.abs.integrable_of_hasCompactSupport (d (m + k)).hasCompactSupport.abs
      have havg_eq := ofReal_setAverage_ball_eq (x := x) hr hd_int.integrableOn
        (fun _ ↦ abs_nonneg _)
      have hreal_lt : t k < ⨍ y in Metric.ball x r,
          |(d (m + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| ∂volume := by
        refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by dsimp only [t]; positivity)).mp ?_
        rwa [havg_eq, show (fun y ↦ ‖|(d (m + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y|‖ₑ) =
          fun y ↦ ‖(d (m + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y‖ₑ by
            funext y; simp [Real.eNorm_eq_ofReal_abs]]
      have hh := smoothAbs_props (d (m + k)) (half_pos (show 0 < t k by dsimp only [t]; positivity))
      have hh_int : Integrable (hη k) volume :=
        hh.1.continuous.integrable_of_hasCompactSupport hh.2.1
      have hpos_v : 0 < (volume (Metric.ball x r)).toReal :=
        ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
      have hsub_le : (⨍ y in Metric.ball x r,
          |(d (m + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| ∂volume) - t k / 2 ≤
          ⨍ y in Metric.ball x r, hη k y ∂volume := by
        have hsub_i : IntegrableOn
            (fun y ↦ |(d (m + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| - t k / 2)
            (Metric.ball x r) volume :=
          (hd_int.integrableOn (s := Metric.ball x r)).sub
            (integrableOn_const (C := t k / 2) measure_ball_lt_top.ne)
        have h1 := mul_le_mul_of_nonneg_left
          (integral_mono hsub_i hh_int.integrableOn fun y ↦ (hh.2.2.2.1 y).2.2)
          (inv_nonneg.mpr hpos_v.le)
        rw [integral_sub hd_int.integrableOn
            (integrableOn_const (C := t k / 2) measure_ball_lt_top.ne),
          setIntegral_const, smul_eq_mul, Measure.real, mul_sub,
          show (volume (Metric.ball x r)).toReal⁻¹ *
            ((volume (Metric.ball x r)).toReal * (t k / 2)) = t k / 2 by
              field_simp [hpos_v.ne']] at h1
        simpa only [setAverage_eq, smul_eq_mul, Measure.real] using h1
      have hu_bd := (bumpConv_smooth_props hr hh.1 hh.2.1 (fun y ↦ (hh.2.2.2.1 y).1)).2.2.1 x
      refine mem_iUnion.mpr ⟨(k, ⟨r, hr⟩), ?_⟩
      change t k / (2 : ℝ) ^ (n + 2) < u (k, ⟨r, hr⟩) x
      rw [show (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) by
        rw [show n + 2 = 1 + (n + 1) by omega, pow_add, pow_one], div_lt_iff₀ (by positivity)]
      linarith
    obtain ⟨F, hFK⟩ := hK.elim_finite_subcover W hW_open hK_cov
    let S : Finset ℕ := F.image Prod.fst
    let Rk : ℕ → Finset {r : ℝ // 0 < r} := fun k ↦ (F.filter fun q ↦ q.1 = k).image Prod.snd
    have hRk_ne : ∀ k ∈ S, (Rk k).Nonempty := fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨q, hqF, rfl⟩
      exact ⟨q.2, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqF, rfl⟩, rfl⟩⟩
    have hmk : ∀ k : ℕ, ∃ g : 𝓓(⟨Ω, hΩ⟩, ℝ), (∀ x, 0 ≤ g x) ∧
        (k ∈ S → ∀ x ∈ K, (∃ r ∈ Rk k, t k / (2 : ℝ) ^ (n + 2) < u (k, r) x) → 1 ≤ g x) ∧
        (k ∈ S → (eLpNorm (gradient (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
          (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ C_tot * (1 / 2 : ℝ) ^ (m + k)) :=
      fun k ↦ by
        by_cases hkS : k ∈ S
        · obtain ⟨g, hg_nn, hg_ge, hg_lp⟩ := exists_smooth_maximal_dom_of_testFunction hp1 hΩ hR
            hΩR hχ_cd hχ_supp hχ_tsub hχ_01 hχ_one (le_max_right G₀ 0)
            (fun x ↦ (hG₀ x).trans (le_max_left G₀ 0)) (d (m + k))
            (show 0 < t k by dsimp only [t]; positivity) (Rk k) (hRk_ne k hkS)
          refine ⟨g, hg_nn, fun _ ↦ hg_ge, fun _ ↦ hg_lp.trans ?_⟩
          refine (mul_le_mul_of_nonneg_left (hd_grad (m + k))
            (div_nonneg hC_tot_nn (by dsimp only [t]; positivity))).trans_eq ?_
          dsimp only [t]
          rw [show (1 / 4 : ℝ) ^ (m + k) = (1 / 2 : ℝ) ^ (m + k) * (1 / 2 : ℝ) ^ (m + k) by
            rw [← mul_pow]; norm_num]
          have : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + k) := by positivity
          field_simp [this.ne']
        · exact ⟨0, fun _ ↦ le_rfl, fun h ↦ absurd h hkS, fun h ↦ absurd h hkS⟩
    choose g hg_nn hg_ge hg_lp using hmk
    let Ψ : 𝓓(⟨Ω, hΩ⟩, ℝ) := ∑ k ∈ S, g k
    have hΨ_eval : ∀ x, (Ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x = ∑ k ∈ S, g k x := fun x ↦ by
      change ((∑ k ∈ S, g k : 𝓓(⟨Ω, hΩ⟩, ℝ)) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x = _
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp only [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]
    have hΨ_ge : ∀ x ∈ K, 1 ≤ Ψ x := fun x hxK ↦ by
      rcases mem_iUnion₂.mp (hFK hxK) with ⟨q, hqF, hqx⟩
      have hkS : q.1 ∈ S := Finset.mem_image.mpr ⟨q, hqF, rfl⟩
      rw [hΨ_eval x]
      exact (hg_ge q.1 hkS x hxK ⟨q.2, Finset.mem_image.mpr
        ⟨q, Finset.mem_filter.mpr ⟨hqF, rfl⟩, rfl⟩, hqx⟩).trans
        (Finset.single_le_sum (fun j _ ↦ hg_nn j x) hkS)
    have hgrad_Ψ : gradient (Ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =
        ∑ k ∈ S, gradient (g k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) := funext fun x ↦ by
      rw [show (Ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =
        ∑ k ∈ S, (g k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) from
          funext fun y ↦ by rw [hΨ_eval y, Finset.sum_apply], Finset.sum_apply]
      simp only [gradient, fderiv_sum fun k _ ↦ (g k).contDiff.differentiable (by simp) x, map_sum]
    have hg_fin : ∀ k ∈ S, eLpNorm (gradient (g k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
        (ENNReal.ofReal p) (volume.restrict Ω) ≠ ⊤ := fun k _ ↦
      (((g k).contDiff.continuous_gradient (by simp)).memLp_of_hasCompactSupport
        (((g k).hasCompactSupport.fderiv ℝ).comp_left (map_zero _))).restrict Ω |>.eLpNorm_ne_top
    have heLp_Ψ : eLpNorm (gradient (Ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
        (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal (2 * C_tot * (1 / 2 : ℝ) ^ m) := by
      refine (hgrad_Ψ ▸ eLpNorm_sum_le hpE_ge1).trans
        ((ENNReal.le_ofReal_iff_toReal_le (ENNReal.sum_ne_top.mpr hg_fin) (by positivity)).mpr ?_)
      rw [ENNReal.toReal_sum hg_fin]; set M := S.sup id + 1
      calc ∑ k ∈ S, (eLpNorm (gradient (g k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
              (ENNReal.ofReal p) (volume.restrict Ω)).toReal
          ≤ ∑ k ∈ Finset.range M, C_tot * (1 / 2 : ℝ) ^ (m + k) :=
            (Finset.sum_le_sum fun k hk ↦ hg_lp k hk).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦
                Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)))
                fun _ _ _ ↦ by positivity)
        _ = C_tot * (1 / 2 : ℝ) ^ m * ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring
        _ ≤ 2 * C_tot * (1 / 2 : ℝ) ^ m := by
            nlinarith [sum_half_pow_le_two_local M,
              show (0 : ℝ) ≤ C_tot * (1 / 2 : ℝ) ^ m by positivity]
    calc MeasureTheory.relSobolevCapacity volume p K ⟨Ω, hΩ⟩
        ≤ ∫⁻ x in (⟨Ω, hΩ⟩ : Opens _),
            ‖gradient (Ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x‖ₑ ^ p ∂volume :=
          MeasureTheory.relSobolevCapacity_le_lintegral volume p hΨ_ge
      _ = (eLpNorm (gradient (Ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) (ENNReal.ofReal p)
            (volume.restrict Ω)) ^ p := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
            ENNReal.ofReal_ne_top (Ψ.contDiff.continuous_gradient (by simp)).aestronglyMeasurable,
            ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
            ENNReal.rpow_one]; rfl
      _ ≤ ENNReal.ofReal ((2 * C_tot * (1 / 2 : ℝ) ^ m) ^ p) :=
          (ENNReal.rpow_le_rpow heLp_Ψ hp0.le).trans_eq
            (ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le)
  have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((2 * C_tot * (1 / 2 : ℝ) ^ m) ^ p))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ 2 * C_tot * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * C_tot)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    have h2 := (Real.continuous_rpow_const hp0.le).continuousAt (x := 0) |>.tendsto.comp h1
    rw [Real.zero_rpow hp0.ne'] at h2
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt (x := 0) |>.tendsto.comp h2
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hcap_m)

/-- **Diffuse-measure `L^1`-Lebesgue point theorem for `HasWeakDirichletGrad`**: for `1 < p`,
bounded open `Ω ⊆ ℝ^N`, `HasWeakDirichletGrad p Ω w gw`, and every finite `p`-capacity diffuse
measure `σ` on `Ω`, `σ`-almost every point `x ∈ Ω` is an `L^1`-Lebesgue point of `w`. -/
theorem ae_tendsto_average_abs_sub_of_hasWeakDirichletGrad {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw)
    (σ : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure (σ.restrict Ω)]
    (hσ : IsPCapDiffuseOn p Ω σ) :
    ∀ᵐ x ∂(σ.restrict Ω),
      Tendsto (fun r : ℝ ↦ ⨍ y in Metric.ball x r, |w y - w x| ∂volume) (𝓝[>] 0) (𝓝 0) := by
  cases N with
  | zero =>
    refine Eventually.of_forall fun x ↦ ?_
    have h0 : (fun r : ℝ ↦ ⨍ y in Metric.ball x r, |w y - w x| ∂volume) = fun _ ↦ 0 :=
      funext fun r ↦ by
        simp [show ∀ y : EuclideanSpace ℝ (Fin 0), |w y - w x| = 0 from fun y ↦ by
          rw [Subsingleton.elim y x, sub_self, abs_zero]]
    rw [h0]; exact tendsto_const_nhds
  | succ n =>
    have hp0 : 0 < p := zero_lt_one.trans hp1
    have hpE_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1.le
    obtain ⟨ψ₀, hψ₀_val, hψ₀_grad, hψ₀_ae⟩ :=
      exists_testFunctionSeq_of_hasWeakDirichletGrad hp1.le hΩ hΩb hw
    have hex_seq : ∃ idx : ℕ → ℕ, StrictMono idx ∧ ∀ k : ℕ,
        eLpNorm (fun x ↦ gradient (ψ₀ (idx k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x - gw x)
          (ENNReal.ofReal p) (volume.restrict Ω) <
            ENNReal.ofReal ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k) := by
      have hstep : ∀ k m : ℕ, ∃ j > m,
          eLpNorm (fun x ↦ gradient (ψ₀ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x - gw x)
            (ENNReal.ofReal p) (volume.restrict Ω) <
              ENNReal.ofReal ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k) := fun k m ↦ by
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hψ₀_grad.eventually
          (Iio_mem_nhds (ENNReal.ofReal_pos.mpr
            (show 0 < (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k by positivity))))
        exact ⟨max N₀ (m + 1), by omega, hN₀ _ (le_max_left _ _)⟩
      choose next hnext_gt hnext_lt using hstep
      let idx : ℕ → ℕ := Nat.rec (next 0 0) (fun k prev ↦ next (k + 1) prev)
      refine ⟨idx, strictMono_nat_of_lt_succ fun k ↦ hnext_gt (k + 1) (idx k), fun k ↦ ?_⟩
      cases k with | zero => exact hnext_lt 0 0 | succ k => exact hnext_lt (k + 1) (idx k)
    obtain ⟨idx, hidx_mono, hidx_lt⟩ := hex_seq
    let ψ : ℕ → 𝓓(⟨Ω, hΩ⟩, ℝ) := fun k ↦ ψ₀ (idx k)
    let d : ℕ → 𝓓(⟨Ω, hΩ⟩, ℝ) := fun k ↦ ψ (k + 1) - ψ k
    have hd_grad : ∀ k : ℕ,
        (eLpNorm (gradient (d k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) (ENNReal.ofReal p)
          (volume.restrict Ω)).toReal ≤ (1 / 4 : ℝ) ^ k := fun k ↦ by
      have hgrad_sub : gradient (d k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =
          (fun x ↦ gradient (ψ (k + 1) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x - gw x) +
          -(fun x ↦ gradient (ψ k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x - gw x) :=
        funext fun x ↦ by
        have hd := ((ψ (k + 1)).contDiff.differentiable (by simp) x).hasFDerivAt.sub
          ((ψ k).contDiff.differentiable (by simp) x).hasFDerivAt
        have hcoe : (d k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =
            (ψ (k + 1) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) - (ψ k : _ → ℝ) := rfl
        rw [gradient, hcoe, hd.fderiv, map_sub]
        simp only [Pi.add_apply, Pi.neg_apply, gradient]; abel
      have htri : eLpNorm (gradient (d k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
          (ENNReal.ofReal p) (volume.restrict Ω) ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
        rw [hgrad_sub]
        refine (eLpNorm_add_le hpE_ge1).trans ?_
        rw [eLpNorm_neg]
        refine (add_le_add (hidx_lt (k + 1)).le (hidx_lt k).le).trans ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          (by rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k by positivity])
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top htri
      rwa [ENNReal.toReal_ofReal (by positivity)] at hle
    have hB_zero := measure_maximal_limsup_eq_zero hp1 hΩ hΩb hd_grad σ hσ
    have hw_compl : ∀ x ∈ Ωᶜ, w x = 0 := (hasWeakDirichletGrad_iff.mp hw).1
    have hw_lp : MemLp w (ENNReal.ofReal p) (volume.restrict Ω) :=
      (hasWeakDirichletGrad_iff.mp hw).2.1
    have hvol_fin : IsFiniteMeasure (volume.restrict Ω) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
    have hw_int_Ω : IntegrableOn w Ω volume := (hw_lp.mono_exponent hpE_ge1).integrable le_rfl
    have hw_int : Integrable w volume := by
      rw [show w = Ω.indicator w from funext fun x ↦ by
        by_cases hx : x ∈ Ω <;> simp [hx, hw_compl]]
      exact (integrable_indicator_iff hΩ.measurableSet).mpr hw_int_Ω
    have hψ_int : ∀ j, Integrable (ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) volume := fun j ↦
      (ψ j).continuous.integrable_of_hasCompactSupport (ψ j).hasCompactSupport
    have hψ_l1_tend : Tendsto (fun m ↦ ∫ y, |w y - (ψ m : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y|
        ∂volume) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m ↦ ((volume Ω).toReal ^ (1 - 1 / p)) *
          (eLpNorm (fun y ↦ (ψ m : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y - w y)
            (ENNReal.ofReal p) (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
        have ht0 : Tendsto (fun m ↦
            (eLpNorm (fun y ↦ (ψ m : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y - w y)
              (ENNReal.ofReal p) (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
          simpa only [Function.comp_def, ENNReal.toReal_zero, ψ] using
            (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
              (hψ₀_val.comp hidx_mono.tendsto_atTop)
        simpa using tendsto_const_nhds.mul ht0
      refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun m ↦ ?_) h1
      have heq_int : ∫ y, |w y - (ψ m : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| ∂volume =
          (eLpNorm (fun y ↦ (ψ m : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y - w y) 1
            (volume.restrict Ω)).toReal := by
        have hsub_m : AEStronglyMeasurable
            (fun y ↦ (ψ m : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y - w y) (volume.restrict Ω) :=
          (hψ_int m).integrableOn.aestronglyMeasurable.sub hw_int_Ω.aestronglyMeasurable
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun y hy ↦ by
            have h0 : (ψ m : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm ↦ hy ((ψ m).tsupport_subset hm)
            rw [hw_compl y hy, h0, sub_self, abs_zero],
          eLpNorm_one_eq_lintegral_eNorm hsub_m]
        have hsub_int : IntegrableOn
            (fun y ↦ |w y - (ψ m : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y|) Ω volume :=
          (hw_int_Ω.sub (hψ_int m).integrableOn).abs
        have hlin : ∫⁻ y in Ω, ‖(ψ m : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y - w y‖ₑ ∂volume =
            ENNReal.ofReal
              (∫ y in Ω, |w y - (ψ m : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| ∂volume) := by
          rw [ofReal_integral_eq_lintegral_ofReal hsub_int
            (Eventually.of_forall fun _ ↦ abs_nonneg _)]
          exact lintegral_congr fun y ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_sub_comm]
        rw [hlin, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
      rw [heq_int]
      have hdiff_lp : MemLp (fun y ↦ (ψ m : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y - w y)
          (ENNReal.ofReal p) (volume.restrict Ω) :=
        (((ψ m).continuous.memLp_of_hasCompactSupport (ψ m).hasCompactSupport).restrict Ω).sub hw_lp
      have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hdiff_lp.eLpNorm_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by
          simp only [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hp0.le]
          exact sub_nonneg.mpr ((div_le_one hp0).mpr hp1.le))
          (by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top.ne)))
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpE_ge1
          ((hψ_int m).integrableOn.sub hw_int_Ω).aestronglyMeasurable)
      rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Measure.restrict_apply_univ,
        ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hp0.le, mul_comm] at htoReal
    have hnotB_ae : ∀ᵐ x ∂(σ.restrict Ω), x ∉ ⋂ m : ℕ, ⋃ k : ℕ,
        {x ∈ Ω | ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + k)) <
          TauCeti.maximalFunction volume (d (m + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x} := by
      rw [ae_iff, Measure.restrict_apply' hΩ.measurableSet]
      exact measure_mono_null (fun x ⟨hx, _⟩ ↦ not_not.mp hx) hB_zero
    filter_upwards [hnotB_ae, hψ₀_ae σ ‹_› hσ, ae_restrict_mem hΩ.measurableSet] with
      x hxB hx_lim hxΩ
    have hx_ψ : Tendsto (fun j ↦ (ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x) atTop (𝓝 (w x)) :=
      hx_lim.comp hidx_mono.tendsto_atTop
    have hm₀_ex : ∃ m₀ : ℕ, ∀ k ≥ m₀,
        TauCeti.maximalFunction volume (d k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      have hnot_all : ¬ ∀ m, x ∈ ⋃ k : ℕ, {y ∈ Ω | ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + k)) <
          TauCeti.maximalFunction volume (d (m + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y} :=
        fun h ↦ hxB (mem_iInter.mpr h)
      push Not at hnot_all; rcases hnot_all with ⟨m₀, hm₀⟩
      refine ⟨m₀, fun k hk ↦ not_lt.mp fun hlt ↦ hm₀ (mem_iUnion.mpr ⟨k - m₀, ?_⟩)⟩
      simp only [mem_ofPred_eq, Nat.add_sub_cancel' hk]; exact ⟨hxΩ, hlt⟩
    obtain ⟨m₀, hm₀⟩ := hm₀_ex
    have htail : ∀ j ≥ m₀, ∀ r > 0,
        ⨍ y in Metric.ball x r, |w y - (ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| ∂volume ≤
          2 * (1 / 2 : ℝ) ^ j := fun j hj r hr ↦ by
      have hstep_m : ∀ M : ℕ,
          ⨍ y in Metric.ball x r, |w y - (ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| ∂volume ≤
            (volume (Metric.ball x r)).toReal⁻¹ *
              (∫ y, |w y - (ψ (j + M) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| ∂volume) +
            2 * (1 / 2 : ℝ) ^ j := fun M ↦ by
        have hpt : ∀ y, |w y - (ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| ≤
            |w y - (ψ (j + M) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| +
            ∑ k ∈ Finset.range M, |(d (j + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| := fun y ↦ by
          have htel : w y - (ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y =
              (w y - (ψ (j + M) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y) +
              ∑ k ∈ Finset.range M, (d (j + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y := by
            induction M with
            | zero => simp
            | succ M ih =>
              rw [Finset.sum_range_succ, ← add_assoc, show j + (M + 1) = j + M + 1 by omega]
              have hdM : (d (j + M) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y =
                  (ψ (j + M + 1) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y -
                    (ψ (j + M) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y := rfl
              rw [hdM]; linarith
          rw [htel]
          exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
        have hdi : ∀ k, IntegrableOn (fun y ↦ |(d (j + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y|)
            (Metric.ball x r) volume := fun k ↦
          ((d (j + k)).continuous.abs.integrable_of_hasCompactSupport
            (d (j + k)).hasCompactSupport.abs).integrableOn
        have havg_dk : ∀ k, ⨍ y in Metric.ball x r,
            |(d (j + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| ∂volume ≤
            (1 / 2 : ℝ) ^ (j + k) := fun k ↦ by
          have hle := (TauCeti.setLAverage_le_maximalFunction volume
            (d (j + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x hr).trans (hm₀ (j + k) (by omega))
          have havg_eq := ofReal_setAverage_ball_eq hr (hdi k) (fun _ ↦ abs_nonneg _)
          refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
          rw [havg_eq]
          rwa [show (fun y ↦ ‖|(d (j + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y|‖ₑ) =
            fun y ↦ ‖(d (j + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y‖ₑ by
              funext y; simp [Real.eNorm_eq_ofReal_abs]]
        have hwm : IntegrableOn (fun y ↦ |w y - (ψ (j + M) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y|)
            (Metric.ball x r) volume := (hw_int.sub (hψ_int (j + M))).abs.integrableOn
        have hwj : IntegrableOn (fun y ↦ |w y - (ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y|)
            (Metric.ball x r) volume := (hw_int.sub (hψ_int j)).abs.integrableOn
        have hsum_i : IntegrableOn (fun y ↦ ∑ k ∈ Finset.range M,
            |(d (j + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y|) (Metric.ball x r) volume :=
          integrable_finsetSum _ fun k _ ↦ hdi k
        have hint_le : ∫ y in Metric.ball x r,
            |w y - (ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| ∂volume ≤
            (∫ y in Metric.ball x r,
              |w y - (ψ (j + M) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| ∂volume) +
            ∑ k ∈ Finset.range M, ∫ y in Metric.ball x r,
              |(d (j + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| ∂volume := by
          rw [← integral_finsetSum _ (fun k _ ↦ hdi k), ← integral_add hwm hsum_i]
          exact integral_mono hwj (hwm.add hsum_i) hpt
        calc ⨍ y in Metric.ball x r, |w y - (ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| ∂volume
            ≤ (volume (Metric.ball x r)).toReal⁻¹ *
                (∫ y in Metric.ball x r,
                  |w y - (ψ (j + M) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| ∂volume) +
                ∑ k ∈ Finset.range M, ⨍ y in Metric.ball x r,
                  |(d (j + k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| ∂volume := by
              rw [setAverage_eq, smul_eq_mul, Measure.real]
              refine (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr ENNReal.toReal_nonneg)
                ).trans_eq ?_
              rw [mul_add, Finset.mul_sum]; congr 1
              exact Finset.sum_congr rfl fun _ _ ↦ by rw [setAverage_eq, smul_eq_mul, Measure.real]
          _ ≤ (volume (Metric.ball x r)).toReal⁻¹ *
                (∫ y, |w y - (ψ (j + M) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| ∂volume) +
                2 * (1 / 2 : ℝ) ^ j := by
              refine add_le_add (mul_le_mul_of_nonneg_left
                (setIntegral_le_integral (hw_int.sub (hψ_int (j + M))).abs
                  (Eventually.of_forall fun _ ↦ abs_nonneg _))
                (inv_nonneg.mpr ENNReal.toReal_nonneg))
                ((Finset.sum_le_sum fun k _ ↦ havg_dk k).trans ?_)
              rw [show ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (j + k) =
                (1 / 2 : ℝ) ^ j * ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ pow_add _ _ _]
              linarith [mul_le_mul_of_nonneg_left (sum_half_pow_le_two_local M)
                (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j by positivity)]
      have hlim_M : Tendsto (fun M : ℕ ↦ (volume (Metric.ball x r)).toReal⁻¹ *
          (∫ y, |w y - (ψ (j + M) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| ∂volume) +
          2 * (1 / 2 : ℝ) ^ j) atTop (𝓝 (2 * (1 / 2 : ℝ) ^ j)) := by
        have h0 : Tendsto (fun M : ℕ ↦
            ∫ y, |w y - (ψ (j + M) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| ∂volume)
            atTop (𝓝 0) := by
          simpa only [Function.comp_def, add_comm j] using
            hψ_l1_tend.comp (tendsto_add_atTop_nat j)
        simpa using (tendsto_const_nhds.mul h0).add tendsto_const_nhds
      exact ge_of_tendsto' hlim_M hstep_m
    rw [Metric.tendsto_nhds]; intro ε hε
    have hpow_tend : Tendsto (fun j : ℕ ↦ 2 * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    obtain ⟨j, hj_ge, hj_pow, hj_val⟩ := ((eventually_ge_atTop m₀).and
      ((hpow_tend.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).and
        (hx_ψ.eventually (Metric.ball_mem_nhds (w x) (show 0 < ε / 3 by positivity))))).exists
    obtain ⟨δ, hδ, hψ_cont⟩ := Metric.continuousAt_iff.mp (ψ j).continuous.continuousAt
      (ε / 3) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨hr0, hrδ⟩
    have hpos : 0 < (volume (Metric.ball x r)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume x hr0).ne' measure_ball_lt_top.ne
    have havg_nn : 0 ≤ ⨍ y in Metric.ball x r, |w y - w x| ∂volume := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun _ ↦ abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg havg_nn]
    have h0i : IntegrableOn (fun y ↦ |w y - w x|) (Metric.ball x r) volume :=
      (hw_int.integrableOn.sub (integrableOn_const measure_ball_lt_top.ne)).abs
    have h1 : IntegrableOn (fun y ↦ |w y - (ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y|)
        (Metric.ball x r) volume := (hw_int.sub (hψ_int j)).abs.integrableOn
    have h2 : IntegrableOn (fun y ↦ |(ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y - ψ j x|)
        (Metric.ball x r) volume :=
      ((hψ_int j).integrableOn.sub (integrableOn_const measure_ball_lt_top.ne)).abs
    have h3 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦
        |(ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x - w x|) (Metric.ball x r) volume :=
      integrableOn_const measure_ball_lt_top.ne
    have h12 : IntegrableOn (fun y ↦ |w y - (ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| +
        |(ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y - ψ j x|) (Metric.ball x r) volume :=
      h1.add h2
    have h123 : IntegrableOn (fun y ↦ |w y - (ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| +
        |(ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y - ψ j x| +
        |(ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x - w x|) (Metric.ball x r) volume :=
      h12.add h3
    have hint_le : ∫ y in Metric.ball x r, |w y - w x| ∂volume ≤
        (∫ y in Metric.ball x r, |w y - (ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y| ∂volume) +
        (∫ y in Metric.ball x r, |(ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y - ψ j x| ∂volume) +
        (volume (Metric.ball x r)).toReal *
          |(ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x - w x| := by
      have hm := integral_mono h0i h123 fun y ↦ by
        have h1' := abs_add_le (w y - (ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y)
          (((ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y - ψ j x) + (ψ j x - w x))
        have h2' := abs_add_le ((ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y - ψ j x) (ψ j x - w x)
        rw [show w y - w x = (w y - ψ j y) + ((ψ j y - ψ j x) + (ψ j x - w x)) by ring]
        linarith
      rwa [integral_add h12 h3, integral_add h1 h2, setIntegral_const, smul_eq_mul,
        Measure.real] at hm
    have hmid_le : (volume (Metric.ball x r)).toReal⁻¹ *
        ∫ y in Metric.ball x r, |(ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y - ψ j x| ∂volume ≤
        ε / 3 := by
      refine (mul_le_mul_of_nonneg_left (setIntegral_mono_on h2
        (integrableOn_const (C := ε / 3) measure_ball_lt_top.ne) measurableSet_ball fun y hy ↦ by
          simpa [Real.dist_eq] using (hψ_cont ((Metric.mem_ball.mp hy).trans hrδ)).le)
        (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real]; field_simp [hpos.ne']
    have htri := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hpos.le)
    rw [mul_add, mul_add, show (volume (Metric.ball x r)).toReal⁻¹ *
      ((volume (Metric.ball x r)).toReal * |(ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x - w x|) =
      |(ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x - w x| by field_simp [hpos.ne']] at htri
    have hval_lt : |(ψ j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x - w x| < ε / 3 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hj_val
    have htail_j := htail j hj_ge r hr0
    simp only [setAverage_eq, smul_eq_mul, Measure.real] at htail_j ⊢
    linarith

end DiffuseLebesgue

end TauCeti.PDE

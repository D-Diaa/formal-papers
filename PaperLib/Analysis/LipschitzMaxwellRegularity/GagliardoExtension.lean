/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.InterfaceHalfTrace
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij

import TauCeti.Analysis.Sobolev.WeakDeriv.Removable
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Gagliardo $H^{1/2}(\mathbb{R}^2) \to H^1(\mathbb{R}^3_+)$ right-inverse extension

This file proves `MeasureTheory.exists_gagliardo_halfSpace_extension`: there is an absolute
constant `C > 0` such that every `η ∈ H^{1/2}(ℝ²)` extends to a Sobolev function
`G ∈ TauCeti.W1p volume nsUpperHalf3 2` satisfying `halfSpaceTrace3 G =ᵐ[volume] η` and
`‖G‖ ≤ C * (‖η‖_{L²(ℝ²)} + [η]_{H^{1/2}(ℝ²)})`.

The extension is given explicitly on `nsUpperHalf3` by
`gExt y = ζ(y 2) * (ρ_{y 2} ⋆ η)(y')`, where `ρ` is a normalized smooth bump on `NsEuc2`
supported in `ball 0 1` and `ζ` is a smooth vertical cutoff equal to `1` on `[0, 1/2]` and
vanishing on `[1, ∞)`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Metric
open scoped ContDiff Distributions Gradient ENNReal InnerProductSpace Convolution

namespace MeasureTheory

section GagliardoExtension

private def unitBump2 : ContDiffBump (0 : NsEuc2) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def unitKernel2 : NsEuc2 → ℝ :=
  unitBump2.normed (volume : Measure NsEuc2)

private def scaledBump2 {t : ℝ} (ht : 0 < t) : ContDiffBump (0 : NsEuc2) :=
  ⟨t / 2, t, half_pos ht, half_lt_self ht⟩

private lemma scaledBump2_apply {t : ℝ} (ht : 0 < t) (z : NsEuc2) :
    scaledBump2 ht z = unitBump2 (t⁻¹ • z) := by
  change (someContDiffBumpBase NsEuc2).toFun (t / (t / 2)) ((t / 2)⁻¹ • (z - 0)) =
    (someContDiffBumpBase NsEuc2).toFun (1 / (1 / 2)) ((1 / 2)⁻¹ • (t⁻¹ • z - 0))
  congr 1
  · field_simp [ht.ne']
  · simp only [sub_zero, smul_smul]
    congr 1
    field_simp [ht.ne']

private lemma integral_scaledBump2 {t : ℝ} (ht : 0 < t) :
    ∫ z : NsEuc2, scaledBump2 ht z = t ^ 2 * ∫ z : NsEuc2, unitBump2 z := by
  simp_rw [scaledBump2_apply ht]
  rw [Measure.integral_comp_inv_smul (μ := (volume : Measure NsEuc2))
    (fun z : NsEuc2 ↦ (unitBump2 z : ℝ)) t]
  have hdim : Module.finrank ℝ NsEuc2 = 2 := finrank_euclideanSpace_fin
  rw [hdim, abs_of_nonneg (sq_nonneg t), smul_eq_mul]

private lemma scaledBump2_normed_apply {t : ℝ} (ht : 0 < t) (z : NsEuc2) :
    (scaledBump2 ht).normed (volume : Measure NsEuc2) z =
      t⁻¹ ^ 2 * unitKernel2 (t⁻¹ • z) := by
  rw [ContDiffBump.normed_def, unitKernel2, ContDiffBump.normed_def,
    scaledBump2_apply ht, integral_scaledBump2 ht]
  field_simp [ht.ne']

private def poissonKernel (y : Euclid3) (w : NsEuc2) : ℝ :=
  (y 2)⁻¹ ^ 2 * unitKernel2 ((y 2)⁻¹ • (tangentialCoord y - w))

private def poissonKernelFDeriv (y : Euclid3) (w : NsEuc2) : Euclid3 →L[ℝ] ℝ :=
  let t : ℝ := y 2
  let z : NsEuc2 := t⁻¹ • (tangentialCoord y - w)
  let e2L : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  t⁻¹ ^ 3 • ((-2 * unitKernel2 z) • e2L +
    (fderiv ℝ unitKernel2 z).comp (tangentialCoordL - e2L.smulRight z))

private lemma continuous_poissonKernel (y : Euclid3) :
    Continuous (fun w : NsEuc2 ↦ poissonKernel y w) :=
  continuous_const.mul
    (unitBump2.continuous_normed.comp (by fun_prop))

private lemma continuous_poissonKernelFDeriv (y : Euclid3) :
    Continuous (fun w : NsEuc2 ↦ poissonKernelFDeriv y w) := by
  unfold poissonKernelFDeriv
  have hcz : Continuous fun w : NsEuc2 ↦ (y 2)⁻¹ • (tangentialCoord y - w) := by fun_prop
  have h1 : Continuous fun w : NsEuc2 ↦
      (-2 * unitKernel2 ((y 2)⁻¹ • (tangentialCoord y - w))) •
        (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ) :=
    (continuous_const.mul (unitBump2.continuous_normed.comp hcz)).smul continuous_const
  have hsr : Continuous fun z : NsEuc2 ↦
      (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).smulRight z :=
    (ContinuousLinearMap.smulRightL ℝ Euclid3 NsEuc2
      (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)).continuous
  have h2 : Continuous fun w : NsEuc2 ↦
      (fderiv ℝ unitKernel2 ((y 2)⁻¹ • (tangentialCoord y - w))).comp
        (tangentialCoordL - (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).smulRight
          ((y 2)⁻¹ • (tangentialCoord y - w))) :=
    (ContinuousLinearMap.compL ℝ Euclid3 NsEuc2 ℝ).continuous₂.comp
      ((((unitBump2.contDiff_normed (n := 1)).continuous_fderiv one_ne_zero).comp hcz).prodMk
        (continuous_const.sub (hsr.comp hcz)))
  exact (h1.add h2).const_smul ((y 2)⁻¹ ^ 3)

private lemma hasFDerivAt_poissonKernel {y : Euclid3} (hy : 0 < y 2) (w : NsEuc2) :
    HasFDerivAt (fun x : Euclid3 ↦ poissonKernel x w) (poissonKernelFDeriv y w) y := by
  let e2L : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have ht0 : y 2 ≠ 0 := hy.ne'
  have he2 : HasFDerivAt (fun x : Euclid3 ↦ e2L x) e2L y := e2L.hasFDerivAt
  have hinv : HasFDerivAt (fun x : Euclid3 ↦ (e2L x)⁻¹)
      ((-(y 2)⁻¹ ^ 2) • e2L) y := by
    have h1 := (hasDerivAt_inv ht0).comp_hasFDerivAt y he2
    rw [inv_pow]
    exact h1
  have hinv2 : HasFDerivAt (fun x : Euclid3 ↦ (e2L x)⁻¹ ^ 2)
      ((-2 * (y 2)⁻¹ ^ 3) • e2L) y := by
    have h1 := (hasDerivAt_pow 2 (y 2)⁻¹).comp_hasFDerivAt y hinv
    have hder : (-2 * (y 2)⁻¹ ^ 3) • e2L =
        ((2 : ℝ) * (y 2)⁻¹ ^ (2 - 1)) • (-(y 2)⁻¹ ^ 2) • e2L := by
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hder]
    exact h1
  have hdiff : HasFDerivAt (fun x : Euclid3 ↦ tangentialCoord x - w) tangentialCoordL y :=
    tangentialCoordL.hasFDerivAt.sub_const w
  have hz_fd : HasFDerivAt (fun x : Euclid3 ↦ (e2L x)⁻¹ • (tangentialCoord x - w))
      ((y 2)⁻¹ • (tangentialCoordL -
        e2L.smulRight ((y 2)⁻¹ • (tangentialCoord y - w)))) y := by
    have h1 := hinv.smul hdiff
    have hder : (y 2)⁻¹ • (tangentialCoordL -
          e2L.smulRight ((y 2)⁻¹ • (tangentialCoord y - w))) =
        (y 2)⁻¹ • tangentialCoordL +
          ((-(y 2)⁻¹ ^ 2) • e2L).smulRight (tangentialCoord y - w) := by
      ext v i
      simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, ContinuousLinearMap.smulRight_apply, WithLp.ofLp_add, WithLp.ofLp_sub,
        WithLp.ofLp_smul, smul_eq_mul]
      ring
    rw [hder]
    exact h1
  have hρ_fd :
      HasFDerivAt (fun x : Euclid3 ↦ unitKernel2 ((e2L x)⁻¹ • (tangentialCoord x - w)))
        ((fderiv ℝ unitKernel2 ((y 2)⁻¹ • (tangentialCoord y - w))).comp
          ((y 2)⁻¹ • (tangentialCoordL -
            e2L.smulRight ((y 2)⁻¹ • (tangentialCoord y - w))))) y :=
    (((unitBump2.contDiff_normed (n := 1)).differentiable one_ne_zero _).hasFDerivAt).comp y hz_fd
  have hmul := hinv2.mul hρ_fd
  have hder : poissonKernelFDeriv y w =
      ((y 2)⁻¹ ^ 2) • ((fderiv ℝ unitKernel2 ((y 2)⁻¹ • (tangentialCoord y - w))).comp
        ((y 2)⁻¹ • (tangentialCoordL -
          e2L.smulRight ((y 2)⁻¹ • (tangentialCoord y - w))))) +
      unitKernel2 ((y 2)⁻¹ • (tangentialCoord y - w)) • ((-2 * (y 2)⁻¹ ^ 3) • e2L) := by
    ext v
    simp only [poissonKernelFDeriv, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, map_smul]
    ring
  rw [hder]
  exact hmul

private lemma notMem_tsupport_unitKernel2_of_notMem_closedBall {y : Euclid3} (hy : 0 < y 2)
    {w : NsEuc2} (hw : w ∉ closedBall (tangentialCoord y) (y 2)) :
    (y 2)⁻¹ • (tangentialCoord y - w) ∉ tsupport unitKernel2 := by
  have hlt : y 2 < ‖tangentialCoord y - w‖ := by
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hw
    exact hw
  have hgt1 : 1 < ‖(y 2)⁻¹ • (tangentialCoord y - w)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hy.le),
      inv_mul_eq_div, one_lt_div hy]
    exact hlt
  rw [unitKernel2, unitBump2.tsupport_normed_eq, mem_closedBall_zero_iff, not_le]
  exact hgt1

private lemma poissonKernel_eq_zero_of_notMem_closedBall {y : Euclid3} (hy : 0 < y 2)
    {w : NsEuc2} (hw : w ∉ closedBall (tangentialCoord y) (y 2)) :
    poissonKernel y w = 0 := by
  have hnot := notMem_tsupport_unitKernel2_of_notMem_closedBall hy hw
  simp [poissonKernel, image_eq_zero_of_notMem_tsupport hnot]

private lemma poissonKernelFDeriv_eq_zero_of_notMem_closedBall {y : Euclid3} (hy : 0 < y 2)
    {w : NsEuc2} (hw : w ∉ closedBall (tangentialCoord y) (y 2)) :
    poissonKernelFDeriv y w = 0 := by
  have hnot := notMem_tsupport_unitKernel2_of_notMem_closedBall hy hw
  simp [poissonKernelFDeriv, image_eq_zero_of_notMem_tsupport hnot,
    fderiv_of_notMem_tsupport ℝ hnot]

private lemma exists_unitKernel2_bounds :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ (y : Euclid3), 0 < y 2 → ∀ w : NsEuc2,
        ‖poissonKernelFDeriv y w‖ ≤ C_K * (y 2)⁻¹ ^ 3 := by
  have hK : IsCompact (tsupport unitKernel2) := unitBump2.hasCompactSupport_normed.isCompact
  obtain ⟨M₀', hM₀'⟩ :=
    hK.exists_bound_of_continuousOn unitBump2.continuous_normed.continuousOn
  obtain ⟨M₁', hM₁'⟩ := hK.exists_bound_of_continuousOn
    ((unitBump2.contDiff_normed (n := 1)).continuous_fderiv one_ne_zero).continuousOn
  let M₀ : ℝ := max M₀' 0
  let M₁ : ℝ := max M₁' 0
  have hM₀0 : 0 ≤ M₀ := le_max_right _ _
  have hM₁0 : 0 ≤ M₁ := le_max_right _ _
  have hM₀ : ∀ z : NsEuc2, |unitKernel2 z| ≤ M₀ := fun z ↦ by
    by_cases hz : z ∈ tsupport unitKernel2
    · exact (show |unitKernel2 z| ≤ M₀' by
        simpa only [unitKernel2, Real.norm_eq_abs] using hM₀' z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]; exact hM₀0
  have hM₁ : ∀ z : NsEuc2, ‖fderiv ℝ unitKernel2 z‖ ≤ M₁ := fun z ↦ by
    by_cases hz : z ∈ tsupport unitKernel2
    · exact (hM₁' z hz).trans (le_max_left _ _)
    · rw [fderiv_of_notMem_tsupport ℝ hz, norm_zero]; exact hM₁0
  refine ⟨2 * M₀ + 2 * M₁ + 1, by positivity, fun y hy w ↦ ?_⟩
  by_cases hw : w ∈ closedBall (tangentialCoord y) (y 2)
  · have hz_le : ‖(y 2)⁻¹ • (tangentialCoord y - w)‖ ≤ 1 := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hw
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hy.le),
        inv_mul_eq_div, div_le_one hy]
      exact hw
    have he2_norm : ‖(EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      change ‖v 2‖ ≤ 1 * ‖v‖
      rw [one_mul]
      exact PiLp.norm_apply_le v (2 : Fin 3)
    have hsr_norm :
        ‖(EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).smulRight
          ((y 2)⁻¹ • (tangentialCoord y - w))‖ ≤ 1 := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact (mul_le_mul he2_norm hz_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hdiff_norm :
        ‖tangentialCoordL - (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).smulRight
          ((y 2)⁻¹ • (tangentialCoord y - w))‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [opNorm_tangentialCoordL_le_one, hsr_norm])
    have hinner : ‖(-2 * unitKernel2 ((y 2)⁻¹ • (tangentialCoord y - w))) •
        (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ) +
        (fderiv ℝ unitKernel2 ((y 2)⁻¹ • (tangentialCoord y - w))).comp
          (tangentialCoordL - (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).smulRight
            ((y 2)⁻¹ • (tangentialCoord y - w)))‖ ≤ 2 * M₀ + 2 * M₁ + 1 := by
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖(-2 * unitKernel2 ((y 2)⁻¹ • (tangentialCoord y - w))) •
          (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)‖ ≤ 2 * M₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_two]
        have hle := hM₀ ((y 2)⁻¹ • (tangentialCoord y - w))
        calc 2 * |unitKernel2 ((y 2)⁻¹ • (tangentialCoord y - w))| *
              ‖(EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)‖
            ≤ (2 * M₀) * 1 :=
              mul_le_mul (by linarith) he2_norm (norm_nonneg _) (by positivity)
          _ = 2 * M₀ := mul_one _
      have h2 : ‖(fderiv ℝ unitKernel2 ((y 2)⁻¹ • (tangentialCoord y - w))).comp
          (tangentialCoordL - (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).smulRight
            ((y 2)⁻¹ • (tangentialCoord y - w)))‖ ≤ 2 * M₁ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc ‖fderiv ℝ unitKernel2 ((y 2)⁻¹ • (tangentialCoord y - w))‖ *
              ‖tangentialCoordL - _‖
            ≤ M₁ * 2 := mul_le_mul (hM₁ _) hdiff_norm (norm_nonneg _) hM₁0
          _ = 2 * M₁ := mul_comm _ _
      linarith
    rw [poissonKernelFDeriv, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (inv_nonneg.2 hy.le) 3), mul_comm]
    exact mul_le_mul_of_nonneg_right hinner (pow_nonneg (inv_nonneg.2 hy.le) 3)
  · rw [poissonKernelFDeriv_eq_zero_of_notMem_closedBall hy hw, norm_zero]
    positivity

private def poissonAvg (η : NsEuc2 → ℝ) (y : Euclid3) : ℝ :=
  ∫ w : NsEuc2, poissonKernel y w * η w

private lemma poissonAvg_eq_convolution (η : NsEuc2 → ℝ) {y : Euclid3} (hy : 0 < y 2) :
    poissonAvg η y =
      ((scaledBump2 hy).normed (volume : Measure NsEuc2) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
        (volume : Measure NsEuc2)] η) (tangentialCoord y) := by
  rw [poissonAvg, convolution_def]
  have h1 : (∫ w : NsEuc2,
        (scaledBump2 hy).normed volume w • η (tangentialCoord y - w)) =
      ∫ w : NsEuc2,
        (scaledBump2 hy).normed volume (tangentialCoord y - w) • η w := by
    simpa only [sub_sub_cancel] using
      integral_sub_left_eq_self
        (fun w ↦ (scaledBump2 hy).normed volume (tangentialCoord y - w) • η w)
        (volume : Measure NsEuc2) (tangentialCoord y)
  simp only [ContinuousLinearMap.lsmul_apply]
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [scaledBump2_normed_apply hy, poissonKernel, smul_eq_mul]

private lemma integral_poissonKernel {y : Euclid3} (hy : 0 < y 2) :
    ∫ w : NsEuc2, poissonKernel y w = 1 := by
  have h1 : (fun w : NsEuc2 ↦ poissonKernel y w) =
      fun w ↦ (scaledBump2 hy).normed volume (tangentialCoord y - w) :=
    funext fun w ↦ (scaledBump2_normed_apply hy _).symm
  rw [h1, integral_sub_left_eq_self
    ((scaledBump2 hy).normed volume) volume (tangentialCoord y)]
  exact (scaledBump2 hy).integral_normed

private lemma poissonKernelFDeriv_loc_bound {y : Euclid3} (hy : 0 < y 2)
    {C_K : ℝ} (hCK_pos : 0 < C_K)
    (hCK : ∀ (x : Euclid3), 0 < x 2 → ∀ w : NsEuc2,
      ‖poissonKernelFDeriv x w‖ ≤ C_K * (x 2)⁻¹ ^ 3)
    {x : Euclid3} (hx : y 2 / 2 < x 2 ∧ x 2 < 2 * y 2 ∧
      ‖tangentialCoord x - tangentialCoord y‖ < y 2) (w : NsEuc2) :
    ‖poissonKernelFDeriv x w‖ ≤
      (closedBall (tangentialCoord y) (3 * y 2)).indicator
        (fun _ ↦ C_K * (y 2 / 2)⁻¹ ^ 3) w := by
  have hx_pos : 0 < x 2 := lt_trans (half_pos hy) hx.1
  by_cases hw : w ∈ closedBall (tangentialCoord x) (x 2)
  · have hwK : w ∈ closedBall (tangentialCoord y) (3 * y 2) := by
      rw [mem_closedBall, dist_eq_norm] at hw ⊢
      have htri : ‖w - tangentialCoord y‖ ≤
          ‖w - tangentialCoord x‖ + ‖tangentialCoord x - tangentialCoord y‖ := by
        simpa only [sub_add_sub_cancel] using
          norm_add_le (w - tangentialCoord x) (tangentialCoord x - tangentialCoord y)
      linarith [hx.2.1, hx.2.2]
    rw [indicator_of_mem hwK]
    refine (hCK x hx_pos w).trans (mul_le_mul_of_nonneg_left ?_ hCK_pos.le)
    exact pow_le_pow_left₀ (inv_nonneg.2 hx_pos.le) (inv_anti₀ (half_pos hy) hx.1.le) 3
  · rw [poissonKernelFDeriv_eq_zero_of_notMem_closedBall hx_pos hw, norm_zero]
    exact indicator_nonneg (fun _ _ ↦ by positivity) w

private lemma integral_poissonKernelFDeriv_eq_zero {y : Euclid3} (hy : 0 < y 2) :
    ∫ w : NsEuc2, poissonKernelFDeriv y w = 0 := by
  obtain ⟨C_K, hCK_pos, hCK⟩ := exists_unitKernel2_bounds
  let s : Set Euclid3 := {x : Euclid3 | y 2 / 2 < x 2 ∧ x 2 < 2 * y 2 ∧
    ‖tangentialCoord x - tangentialCoord y‖ < y 2}
  have hs_open : IsOpen s := by
    have h1 : IsOpen {x : Euclid3 | y 2 / 2 < x 2} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous
    have h2 : IsOpen {x : Euclid3 | x 2 < 2 * y 2} :=
      isOpen_lt (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const
    have h3 : IsOpen {x : Euclid3 | ‖tangentialCoord x - tangentialCoord y‖ < y 2} :=
      isOpen_lt (tangentialCoordL.continuous.sub continuous_const).norm continuous_const
    exact h1.inter (h2.inter h3)
  have hy_s : y ∈ s := ⟨half_lt_self hy, by linarith, by simpa using hy⟩
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (hs := hs_open.mem_nhds hy_s)
    (hF_meas := Filter.Eventually.mono (hs_open.mem_nhds hy_s) fun x _ ↦
      (continuous_poissonKernel x).aestronglyMeasurable)
    (hF_int := by
      have h1 : (fun w : NsEuc2 ↦ poissonKernel y w) =
          fun w ↦ (scaledBump2 hy).normed volume (tangentialCoord y - w) :=
        funext fun w ↦ (scaledBump2_normed_apply hy _).symm
      rw [h1]
      exact (scaledBump2 hy).integrable_normed.comp_sub_left (tangentialCoord y))
    (hF'_meas := (continuous_poissonKernelFDeriv y).aestronglyMeasurable)
    (h_bound := Eventually.of_forall fun w x hx ↦
      poissonKernelFDeriv_loc_bound hy hCK_pos hCK hx w)
    (bound_integrable := (integrableOn_const
      (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall)
    (h_diff := Eventually.of_forall fun w x hx ↦
      hasFDerivAt_poissonKernel (lt_trans (half_pos hy) hx.1) w)
  have hconst : (fun x : Euclid3 ↦ ∫ w : NsEuc2, poissonKernel x w) =ᶠ[nhds y]
      fun _ ↦ (1 : ℝ) :=
    Filter.Eventually.mono (hs_open.mem_nhds hy_s) fun x hx ↦
      integral_poissonKernel (lt_trans (half_pos hy) hx.1)
  exact hfd.unique ((hasFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq hconst)

private lemma hasFDerivAt_poissonAvg {η : NsEuc2 → ℝ}
    (hη : MemLp η 2 (volume : Measure NsEuc2)) {y : Euclid3} (hy : 0 < y 2) :
    HasFDerivAt (poissonAvg η)
      (∫ w : NsEuc2, (η w - η (tangentialCoord y)) • poissonKernelFDeriv y w) y := by
  obtain ⟨C_K, hCK_pos, hCK⟩ := exists_unitKernel2_bounds
  let s : Set Euclid3 := {x : Euclid3 | y 2 / 2 < x 2 ∧ x 2 < 2 * y 2 ∧
    ‖tangentialCoord x - tangentialCoord y‖ < y 2}
  have hs_open : IsOpen s := by
    have h1 : IsOpen {x : Euclid3 | y 2 / 2 < x 2} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous
    have h2 : IsOpen {x : Euclid3 | x 2 < 2 * y 2} :=
      isOpen_lt (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const
    have h3 : IsOpen {x : Euclid3 | ‖tangentialCoord x - tangentialCoord y‖ < y 2} :=
      isOpen_lt (tangentialCoordL.continuous.sub continuous_const).norm continuous_const
    exact h1.inter (h2.inter h3)
  have hy_s : y ∈ s := ⟨half_lt_self hy, by linarith, by simpa using hy⟩
  let Kset : Set NsEuc2 := closedBall (tangentialCoord y) (3 * y 2)
  let B : ℝ := C_K * (y 2 / 2)⁻¹ ^ 3
  have hbound : ∀ w : NsEuc2, ∀ x ∈ s,
      ‖η w • poissonKernelFDeriv x w‖ ≤ Kset.indicator (fun w ↦ B * |η w|) w := by
    intro w x hx
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := poissonKernelFDeriv_loc_bound hy hCK_pos hCK hx w
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (η w))
    refine h2.trans_eq ?_
    by_cases hw : w ∈ Kset <;> simp [hw, Kset, B, mul_comm]
  have hη_loc : LocallyIntegrable η volume := hη.locallyIntegrable (by norm_num)
  have hbd_int : Integrable (Kset.indicator (fun w ↦ B * |η w|)) volume :=
    IntegrableOn.integrable_indicator
      ((hη_loc.integrableOn_isCompact
        (isCompact_closedBall (tangentialCoord y) (3 * y 2))).norm.const_mul B)
      measurableSet_closedBall
  have hF_int : Integrable (fun w : NsEuc2 ↦ poissonKernel y w * η w) volume := by
    let c0 : ℝ := (y 2)⁻¹ ^ 2 * (1 / volume.real (closedBall (0 : NsEuc2) (1 / 2)))
    have hcb : Integrable
        ((closedBall (tangentialCoord y) (y 2)).indicator (fun w ↦ c0 * |η w|)) volume :=
      IntegrableOn.integrable_indicator
        ((hη_loc.integrableOn_isCompact
          (isCompact_closedBall (tangentialCoord y) (y 2))).norm.const_mul c0)
        measurableSet_closedBall
    refine hcb.mono'
      ((continuous_poissonKernel y).aestronglyMeasurable.mul hη.aestronglyMeasurable)
      (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ closedBall (tangentialCoord y) (y 2)
    · rw [indicator_of_mem hw, Real.norm_eq_abs, abs_mul, poissonKernel, unitKernel2,
        abs_of_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.2 hy.le) 2)
          (unitBump2.nonneg_normed _))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (unitBump2.normed_le_div_measure_closedBall_rIn volume _)
          (pow_nonneg (inv_nonneg.2 hy.le) 2)) (abs_nonneg _)
    · rw [poissonKernel_eq_zero_of_notMem_closedBall hy hw, zero_mul, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ by positivity) w
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x w ↦ poissonKernel x w * η w) (hs := hs_open.mem_nhds hy_s)
    (hF_meas := Filter.Eventually.mono (hs_open.mem_nhds hy_s) fun x _ ↦
      (continuous_poissonKernel x).aestronglyMeasurable.mul hη.aestronglyMeasurable)
    (hF_int := hF_int)
    (hF'_meas := hη.aestronglyMeasurable.smul
      (continuous_poissonKernelFDeriv y).aestronglyMeasurable)
    (h_bound := Eventually.of_forall hbound)
    (bound_integrable := hbd_int)
    (h_diff := Eventually.of_forall fun w x hx ↦
      (hasFDerivAt_poissonKernel (lt_trans (half_pos hy) hx.1) w).mul_const (η w))
  have hDK_int : Integrable (fun w : NsEuc2 ↦ poissonKernelFDeriv y w) volume := by
    have hconst : IntegrableOn (fun _ : NsEuc2 ↦ C_K * (y 2)⁻¹ ^ 3)
        (closedBall (tangentialCoord y) (y 2)) volume :=
      integrableOn_const (hs := measure_closedBall_lt_top.ne)
    refine (hconst.integrable_indicator measurableSet_closedBall).mono'
      (continuous_poissonKernelFDeriv y).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ closedBall (tangentialCoord y) (y 2)
    · rw [indicator_of_mem hw]; exact hCK y hy w
    · rw [poissonKernelFDeriv_eq_zero_of_notMem_closedBall hy hw, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ by positivity) w
  have hηDK_int : Integrable (fun w : NsEuc2 ↦ η w • poissonKernelFDeriv y w) volume :=
    hbd_int.mono'
      (hη.aestronglyMeasurable.smul (continuous_poissonKernelFDeriv y).aestronglyMeasurable)
      (Eventually.of_forall fun w ↦ hbound w y hy_s)
  have hconst_int : Integrable
      (fun w : NsEuc2 ↦ η (tangentialCoord y) • poissonKernelFDeriv y w) volume :=
    hDK_int.smul (η (tangentialCoord y))
  have heq : (∫ w : NsEuc2, (η w - η (tangentialCoord y)) • poissonKernelFDeriv y w) =
      ∫ w : NsEuc2, η w • poissonKernelFDeriv y w := by
    simp_rw [sub_smul]
    rw [integral_sub hηDK_int hconst_int, integral_smul,
      integral_poissonKernelFDeriv_eq_zero hy, smul_zero, sub_zero]
  rw [heq]
  exact hfd

private lemma sq_integral_abs_sub_le_ball {η : NsEuc2 → ℝ} (hη : MemLp η 2 volume)
    (y' : NsEuc2) {t : ℝ} (ht : 0 < t) :
    (∫ w in closedBall y' t, |η w - η y'|) ^ 2 ≤
      t ^ 2 * volume.real (ball (0 : NsEuc2) 1) *
        ∫ w in closedBall y' t, (η w - η y') ^ 2 := by
  let μB : Measure NsEuc2 := volume.restrict (closedBall y' t)
  let _ : IsFiniteMeasure μB := ⟨by simp [μB, measure_closedBall_lt_top]⟩
  have hsub_lp : MemLp (fun w ↦ η w - η y') 2 μB :=
    (hη.restrict _).sub (memLp_const (η y'))
  have h1_lp : MemLp (fun _ : NsEuc2 ↦ (1 : ℝ)) (ENNReal.ofReal 2) μB := by
    rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]
    exact memLp_const 1
  have habs_lp : MemLp (fun w ↦ |η w - η y'|) (ENNReal.ofReal 2) μB := by
    rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]
    exact hsub_lp.abs
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ ↦ zero_le_one) (Eventually.of_forall fun _ ↦ abs_nonneg _)
    h1_lp habs_lp
  simp only [one_mul, Real.rpow_two, one_pow, sq_abs] at hholder
  have hsq := (sq_le_sq₀ (integral_nonneg fun _ ↦ abs_nonneg _)
    (mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ ↦ zero_le_one) _)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _))).mpr hholder
  have hsq1 : ((∫ _ : NsEuc2, (1 : ℝ) ∂μB) ^ (1 / 2 : ℝ)) ^ 2 =
      ∫ _ : NsEuc2, (1 : ℝ) ∂μB := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ zero_le_one)]
    norm_num
  have hsq2 : ((∫ w : NsEuc2, (η w - η y') ^ 2 ∂μB) ^ (1 / 2 : ℝ)) ^ 2 =
      ∫ w : NsEuc2, (η w - η y') ^ 2 ∂μB := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    norm_num
  rw [mul_pow, hsq1, hsq2] at hsq
  have hvol : ∫ _ in closedBall y' t, (1 : ℝ) = t ^ 2 * volume.real (ball (0 : NsEuc2) 1) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      Measure.addHaar_closedBall_eq_addHaar_ball, Measure.addHaar_ball_of_pos volume y' ht]
    have hdim : Module.finrank ℝ NsEuc2 = 2 := finrank_euclideanSpace_fin
    rw [hdim, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg t), measureReal_def]
  simpa only [μB, hvol] using hsq

private lemma lintegral_Ico_inv_pow_four_le {r : ℝ} (hr : 0 < r) :
    ∫⁻ t in Ico r 1, ENNReal.ofReal (t⁻¹ ^ 4) ≤ ENNReal.ofReal (r⁻¹ ^ 3 / 3) := by
  by_cases hr1 : r < 1
  · have hint : IntervalIntegrable (fun t : ℝ ↦ t⁻¹ ^ 4) volume r 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hr1.le]
      exact ((continuousOn_id (s := Icc r 1)).inv₀
        fun t ht ↦ (lt_of_lt_of_le hr ht.1).ne').pow 4
    have hftc : ∫ t in r..1, t⁻¹ ^ 4 = r⁻¹ ^ 3 / 3 - 1 / 3 := by
      have hderiv : ∀ t ∈ uIcc r 1,
          HasDerivAt (fun s : ℝ ↦ -(s⁻¹ ^ 3 / 3)) (t⁻¹ ^ 4) t := by
        intro t ht
        rw [uIcc_of_le hr1.le] at ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hr ht.1).ne'
        have h1 : HasDerivAt (fun s : ℝ ↦ -(s⁻¹ ^ 3 / 3))
            (-((3 : ℝ) * t⁻¹ ^ (3 - 1) * -(t ^ 2)⁻¹ / 3)) t :=
          (((hasDerivAt_pow 3 t⁻¹).comp t (hasDerivAt_inv ht0)).div_const 3).neg
        have hder : t⁻¹ ^ 4 = -((3 : ℝ) * t⁻¹ ^ (3 - 1) * -(t ^ 2)⁻¹ / 3) := by
          norm_num
          field_simp [ht0]
        rw [hder]
        exact h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      ring
    have hnonneg : ∀ᵐ t ∂volume.restrict (Ioc r 1), 0 ≤ t⁻¹ ^ 4 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact pow_nonneg (inv_nonneg.2 (lt_trans hr ht.1).le) 4
    have hset : ∫⁻ t in Ico r 1, ENNReal.ofReal (t⁻¹ ^ 4) =
        ENNReal.ofReal (∫ t in Ioc r 1, t⁻¹ ^ 4) := by
      rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
        ofReal_integral_eq_lintegral_ofReal hint.1 hnonneg]
    rw [hset, ← intervalIntegral.integral_of_le hr1.le, hftc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [Ico_eq_empty hr1, setLIntegral_empty]
    exact bot_le

private lemma exists_lintegral_poissonAvg_fderiv_sq_le :
    ∃ C_G : ℝ, 0 < C_G ∧
      ∀ (η : NsEuc2 → ℝ), Measurable η → MemLp η 2 (volume : Measure NsEuc2) →
        ∫⁻ y in {y : Euclid3 | 0 < y 2 ∧ y 2 < 1},
            ‖fderiv ℝ (poissonAvg η) y‖ₑ ^ 2 ≤
          ENNReal.ofReal C_G *
            (gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η) ^ 2 := by
  obtain ⟨C_K, hCK_pos, hCK⟩ := exists_unitKernel2_bounds
  let V₁ : ℝ := volume.real (ball (0 : NsEuc2) 1)
  have hV₁_nonneg : 0 ≤ V₁ := ENNReal.toReal_nonneg
  let C_G : ℝ := C_K ^ 2 * V₁ / 3 + 1
  refine ⟨C_G, by positivity, fun η hηm hη ↦ ?_⟩
  let S : Set Euclid3 := {y : Euclid3 | 0 < y 2 ∧ y 2 < 1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const
      (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable).inter
      (measurableSet_lt (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable measurable_const)
  have hpt : ∀ y ∈ S, ‖fderiv ℝ (poissonAvg η) y‖ₑ ^ 2 ≤
      ENNReal.ofReal (C_K ^ 2 * V₁) *
        ∫⁻ w : NsEuc2,
          (closedBall (tangentialCoord y) (y 2)).indicator
            (fun w ↦ ENNReal.ofReal
              ((y 2)⁻¹ ^ 4 * (η w - η (tangentialCoord y)) ^ 2)) w := by
    intro y hy
    have hy0 : 0 < y 2 := hy.1
    rw [(hasFDerivAt_poissonAvg hη hy0).fderiv]
    have hnorm :
        ‖∫ w : NsEuc2, (η w - η (tangentialCoord y)) • poissonKernelFDeriv y w‖ ≤
        C_K * (y 2)⁻¹ ^ 3 * ∫ w in closedBall (tangentialCoord y) (y 2),
          |η w - η (tangentialCoord y)| := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul, ← integral_indicator measurableSet_closedBall]
      have hη_loc : LocallyIntegrable η volume := hη.locallyIntegrable (by norm_num)
      have hint_rhs : Integrable
          ((closedBall (tangentialCoord y) (y 2)).indicator
            (fun w ↦ C_K * (y 2)⁻¹ ^ 3 * |η w - η (tangentialCoord y)|)) volume := by
        have hsub_int : IntegrableOn (fun w ↦ |η w - η (tangentialCoord y)|)
            (closedBall (tangentialCoord y) (y 2)) volume :=
          ((hη_loc.integrableOn_isCompact
            (isCompact_closedBall (tangentialCoord y) (y 2))).sub
            (integrableOn_const (hs := measure_closedBall_lt_top.ne))).abs
        exact IntegrableOn.integrable_indicator (hsub_int.const_mul _) measurableSet_closedBall
      have hpw : ∀ w : NsEuc2,
          ‖(η w - η (tangentialCoord y)) • poissonKernelFDeriv y w‖ ≤
            (closedBall (tangentialCoord y) (y 2)).indicator
              (fun w ↦ C_K * (y 2)⁻¹ ^ 3 * |η w - η (tangentialCoord y)|) w := by
        intro w
        rw [norm_smul, Real.norm_eq_abs]
        by_cases hw : w ∈ closedBall (tangentialCoord y) (y 2)
        · rw [indicator_of_mem hw, mul_comm (C_K * _)]
          exact mul_le_mul_of_nonneg_left (hCK y hy0 w) (abs_nonneg _)
        · rw [poissonKernelFDeriv_eq_zero_of_notMem_closedBall hy0 hw, norm_zero, mul_zero]
          exact indicator_nonneg (fun _ _ ↦ by positivity) w
      have hint_lhs : Integrable
          (fun w : NsEuc2 ↦
            ‖(η w - η (tangentialCoord y)) • poissonKernelFDeriv y w‖) volume :=
        hint_rhs.mono'
          (((hη.aestronglyMeasurable.sub aestronglyMeasurable_const).smul
            (continuous_poissonKernelFDeriv y).aestronglyMeasurable).norm)
          (Eventually.of_forall fun w ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpw w)
      exact integral_mono hint_lhs hint_rhs hpw
    have hsq_real :
        ‖∫ w : NsEuc2, (η w - η (tangentialCoord y)) • poissonKernelFDeriv y w‖ ^ 2 ≤
        (C_K ^ 2 * V₁) *
          ∫ w in closedBall (tangentialCoord y) (y 2),
            (y 2)⁻¹ ^ 4 * (η w - η (tangentialCoord y)) ^ 2 := by
      have hsq1 := (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _))).mpr hnorm
      have hcs := sq_integral_abs_sub_le_ball hη (tangentialCoord y) hy0
      rw [integral_const_mul]
      calc ‖_‖ ^ 2
          ≤ (C_K * (y 2)⁻¹ ^ 3) ^ 2 *
              (∫ w in closedBall (tangentialCoord y) (y 2),
                |η w - η (tangentialCoord y)|) ^ 2 := by
            simpa only [mul_pow] using hsq1
        _ ≤ (C_K * (y 2)⁻¹ ^ 3) ^ 2 *
              ((y 2) ^ 2 * V₁ *
                ∫ w in closedBall (tangentialCoord y) (y 2),
                  (η w - η (tangentialCoord y)) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = (C_K ^ 2 * V₁) * ((y 2)⁻¹ ^ 4 *
              ∫ w in closedBall (tangentialCoord y) (y 2),
                (η w - η (tangentialCoord y)) ^ 2) := by
            have ht0 : y 2 ≠ 0 := hy0.ne'
            field_simp [ht0]
    have hsub_sq_int : IntegrableOn (fun w ↦ (y 2)⁻¹ ^ 4 * (η w - η (tangentialCoord y)) ^ 2)
        (closedBall (tangentialCoord y) (y 2)) volume := by
      let μB : Measure NsEuc2 := volume.restrict (closedBall (tangentialCoord y) (y 2))
      let _ : IsFiniteMeasure μB := ⟨by simp [μB, measure_closedBall_lt_top]⟩
      have hlp : MemLp (fun w ↦ η w - η (tangentialCoord y)) 2 μB :=
        (hη.restrict _).sub (memLp_const _)
      exact hlp.integrable_sq.const_mul ((y 2)⁻¹ ^ 4)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal hsq_real).trans ?_
    rw [ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal hsub_sq_int
        (Eventually.of_forall fun _ ↦ by positivity),
      ← lintegral_indicator measurableSet_closedBall]
  let F : ℝ × NsEuc2 → NsEuc2 → ℝ≥0∞ := fun p w ↦
    if ‖p.2 - w‖ ≤ p.1 then ENNReal.ofReal (p.1⁻¹ ^ 4 * (η w - η p.2) ^ 2) else 0
  have hF_meas : Measurable (Function.uncurry F) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le
        ((measurable_snd.comp measurable_fst).sub measurable_snd).norm
        (measurable_fst.comp measurable_fst)
    · exact ENNReal.measurable_ofReal.comp
        (((measurable_fst.comp measurable_fst).inv.pow_const 4).mul
          (((hηm.comp measurable_snd).sub
            (hηm.comp (measurable_snd.comp measurable_fst))).pow_const 2))
  have hstep1 : ∫⁻ y in S, ‖fderiv ℝ (poissonAvg η) y‖ₑ ^ 2 ≤
      ENNReal.ofReal (C_K ^ 2 * V₁) *
        ∫⁻ y in S, ∫⁻ w : NsEuc2, F (y 2, tangentialCoord y) w := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' hS_meas (Eventually.of_forall fun y hy ↦ ?_)
    refine (hpt y hy).trans_eq ?_
    congr 1
    refine lintegral_congr fun w ↦ ?_
    by_cases hw : w ∈ closedBall (tangentialCoord y) (y 2)
    · have hle : ‖tangentialCoord y - w‖ ≤ y 2 := by
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hw
        exact hw
      rw [indicator_of_mem hw]
      simp only [F, hle, ↓reduceIte]
    · have hnot : ¬‖tangentialCoord y - w‖ ≤ y 2 := by
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hw
        exact hw
      rw [indicator_of_notMem hw]
      simp only [F, hnot, ↓reduceIte]
  have hmp_split : MeasurePreserving (fun y : Euclid3 ↦ (y 2, tangentialCoord y))
      volume (volume.prod volume) :=
    (WithLp.volume_preserving_ofLp ℝ NsEuc2).comp
      nsSplit3Equiv.measurePreserving
  have hchg : ∫⁻ y in S, ∫⁻ w : NsEuc2, F (y 2, tangentialCoord y) w =
      ∫⁻ p in (Ioo (0 : ℝ) 1 ×ˢ (univ : Set NsEuc2)), (∫⁻ w : NsEuc2, F p w)
        ∂(volume.prod volume) := by
    have hpre : (fun y : Euclid3 ↦ (y 2, tangentialCoord y)) ⁻¹'
        (Ioo (0 : ℝ) 1 ×ˢ (univ : Set NsEuc2)) = S := by ext y; simp [S]
    rw [← hpre]
    exact hmp_split.setLIntegral_comp_preimage_emb
      ((WithLp.homeomorphProd 2 ℝ NsEuc2).measurableEmbedding.comp
        nsSplit3Equiv.toHomeomorph.measurableEmbedding)
      (fun p ↦ ∫⁻ w : NsEuc2, F p w) (Ioo (0 : ℝ) 1 ×ˢ (univ : Set NsEuc2))
  have htonelli :
      ∫⁻ p in (Ioo (0 : ℝ) 1 ×ˢ (univ : Set NsEuc2)), (∫⁻ w : NsEuc2, F p w)
        ∂(volume.prod volume) =
      ∫⁻ y' : NsEuc2, ∫⁻ w : NsEuc2,
        ENNReal.ofReal ((η w - η y') ^ 2) *
          ∫⁻ t in Ico ‖y' - w‖ 1, ENNReal.ofReal (t⁻¹ ^ 4) := by
    have hF_int_meas : Measurable (fun p : ℝ × NsEuc2 ↦ ∫⁻ w : NsEuc2, F p w) :=
      hF_meas.lintegral_prod_right'
    rw [← Measure.restrict_prod_eq_prod_univ,
      lintegral_prod (fun p : ℝ × NsEuc2 ↦ ∫⁻ w : NsEuc2, F p w)
        hF_int_meas.aemeasurable,
      lintegral_lintegral_swap hF_int_meas.aemeasurable]
    refine lintegral_congr fun y' ↦ ?_
    have hFy'_meas : AEMeasurable (Function.uncurry fun t w ↦ F (t, y') w)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) :=
      (hF_meas.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable
    rw [lintegral_lintegral_swap (f := fun t w ↦ F (t, y') w) hFy'_meas]
    refine lintegral_congr fun w ↦ ?_
    have hsplit : ∀ t ∈ Ioo (0 : ℝ) 1,
        F (t, y') w = ENNReal.ofReal ((η w - η y') ^ 2) *
          (Ico ‖y' - w‖ 1).indicator (fun s ↦ ENNReal.ofReal (s⁻¹ ^ 4)) t := by
      intro t ht
      by_cases hle : ‖y' - w‖ ≤ t
      · simp only [F, hle, ↓reduceIte,
          indicator_of_mem (show t ∈ Ico ‖y' - w‖ 1 from ⟨hle, ht.2⟩), mul_comm]
        rw [ENNReal.ofReal_mul (sq_nonneg _)]
      · simp [F, hle]
    rw [setLIntegral_congr_fun measurableSet_Ioo hsplit,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
    by_cases h0 : ‖y' - w‖ = 0
    · rw [h0]
      have hsub : Ico (0 : ℝ) 1 ∩ Ioo 0 1 = Ioo 0 1 := inter_eq_right.2 Ioo_subset_Ico_self
      rw [hsub, Measure.restrict_congr_set Ioo_ae_eq_Ico]
    · have hpos : 0 < ‖y' - w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hsub : Ico ‖y' - w‖ 1 ∩ Ioo (0 : ℝ) 1 = Ico ‖y' - w‖ 1 :=
        inter_eq_left.2 fun t ht ↦ ⟨lt_of_lt_of_le hpos ht.1, ht.2⟩
      rw [hsub]
  have hstep2 :
      ∫⁻ y' : NsEuc2, ∫⁻ w : NsEuc2,
        ENNReal.ofReal ((η w - η y') ^ 2) *
          ∫⁻ t in Ico ‖y' - w‖ 1, ENNReal.ofReal (t⁻¹ ^ 4) ≤
      ENNReal.ofReal (1 / 3) *
        (gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η) ^ 2 := by
    have hgag : (gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η) ^ 2 =
        ∫⁻ y' : NsEuc2, ∫⁻ w : NsEuc2,
          ENNReal.ofReal ((η w - η y') ^ 2 * ‖y' - w‖⁻¹ ^ 3) := by
      rw [gagliardoSeminorm_apply, Measure.restrict_univ, eLpNorm'_eq_lintegral_eNorm,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
      rw [lintegral_prod]
      · refine lintegral_congr fun y' ↦ lintegral_congr fun w ↦ ?_
        dsimp only
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs,
          div_pow]
        congr 1
        have hden : (‖y' - w‖ ^ (3 / 2 : ℝ)) ^ 2 = ‖y' - w‖ ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
          norm_num
        rw [hden, div_eq_mul_inv, sub_sq_comm]
      · exact ((((hηm.comp measurable_fst).sub (hηm.comp measurable_snd)).div
          (((measurable_fst.sub measurable_snd).norm).pow_const _)).eNorm.pow_const
          _).aemeasurable
    rw [hgag, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y' ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w ↦ ?_
    by_cases heq : y' = w
    · subst heq; simp
    · have hr : 0 < ‖y' - w‖ := norm_pos_iff.2 (sub_ne_zero.2 heq)
      calc ENNReal.ofReal ((η w - η y') ^ 2) *
            ∫⁻ t in Ico ‖y' - w‖ 1, ENNReal.ofReal (t⁻¹ ^ 4)
          ≤ ENNReal.ofReal ((η w - η y') ^ 2) * ENNReal.ofReal (‖y' - w‖⁻¹ ^ 3 / 3) := by
            gcongr; exact lintegral_Ico_inv_pow_four_le hr
        _ = ENNReal.ofReal (1 / 3) *
              ENNReal.ofReal ((η w - η y') ^ 2 * ‖y' - w‖⁻¹ ^ 3) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
  calc ∫⁻ y in S, ‖fderiv ℝ (poissonAvg η) y‖ₑ ^ 2
      ≤ ENNReal.ofReal (C_K ^ 2 * V₁) *
          (ENNReal.ofReal (1 / 3) *
            (gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η) ^ 2) := by
        refine hstep1.trans ?_
        rw [hchg, htonelli]
        gcongr
    _ = ENNReal.ofReal (C_K ^ 2 * V₁ / 3) *
          (gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η) ^ 2 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
    _ ≤ ENNReal.ofReal C_G *
          (gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η) ^ 2 := by
        gcongr; simp [C_G]

private def vertCutoff : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private lemma exists_vertCutoff_deriv_bound :
    ∃ M_ζ : ℝ, 0 ≤ M_ζ ∧ ∀ t : ℝ, |deriv (vertCutoff : ℝ → ℝ) t| ≤ M_ζ := by
  have hK : IsCompact (tsupport (vertCutoff : ℝ → ℝ)) :=
    vertCutoff.hasCompactSupport.isCompact
  have hc : Continuous (deriv (vertCutoff : ℝ → ℝ)) :=
    (vertCutoff.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ tsupport (vertCutoff : ℝ → ℝ)
  · exact (show |deriv (vertCutoff : ℝ → ℝ) t| ≤ M by
      simpa only [Real.norm_eq_abs] using hM t ht).trans (le_max_left _ _)
  · have hzero : (vertCutoff : ℝ → ℝ) =ᶠ[nhds t] 0 := notMem_tsupport_iff_eventuallyEq.1 ht
    rw [hzero.deriv_eq]
    simp

private lemma gagSeminorm_ae_ns {η η₀ : NsEuc2 → ℝ}
    (h : η =ᵐ[volume] η₀) :
    gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η =
      gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η₀ := by
  rw [gagliardoSeminorm_apply, gagliardoSeminorm_apply, Measure.restrict_univ]
  refine eLpNorm'_congr_ae ?_
  have h1 : (fun z : NsEuc2 × NsEuc2 ↦ η z.1) =ᵐ[volume.prod volume] fun z ↦ η₀ z.1 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h
  have h2 : (fun z : NsEuc2 × NsEuc2 ↦ η z.2) =ᵐ[volume.prod volume] fun z ↦ η₀ z.2 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h
  filter_upwards [h1, h2] with z hz1 hz2
  simp only [gagliardoDiffQuotient_apply, hz1, hz2]

private lemma hasFDerivAt_gExt {η₀ : NsEuc2 → ℝ}
    (hη₀ : MemLp η₀ 2 (volume : Measure NsEuc2)) {y : Euclid3}
    (hy : y ∈ (nsUpperHalf3 : Set Euclid3)) :
    HasFDerivAt (fun x : Euclid3 ↦ vertCutoff (x 2) * poissonAvg η₀ x)
      (vertCutoff (y 2) • fderiv ℝ (poissonAvg η₀) y +
        (deriv (vertCutoff : ℝ → ℝ) (y 2) * poissonAvg η₀ y) •
          (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)) y := by
  have hP : HasFDerivAt (poissonAvg η₀) (fderiv ℝ (poissonAvg η₀) y) y :=
    (hasFDerivAt_poissonAvg hη₀ (mem_uHalfSpace3_ns.mp hy)).differentiableAt.hasFDerivAt
  have hζ1 :
      HasDerivAt (vertCutoff : ℝ → ℝ) (deriv (vertCutoff : ℝ → ℝ) (y 2)) (y 2) :=
    ((vertCutoff.contDiff (n := 1)).differentiable one_ne_zero (y 2)).hasDerivAt
  have hζ := hζ1.comp_hasFDerivAt y
    (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).hasFDerivAt
  have hmul := hζ.mul hP
  have hder :
      vertCutoff (y 2) • fderiv ℝ (poissonAvg η₀) y +
        (deriv (vertCutoff : ℝ → ℝ) (y 2) * poissonAvg η₀ y) •
          (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ) =
      vertCutoff (y 2) • fderiv ℝ (poissonAvg η₀) y +
        poissonAvg η₀ y • (deriv (vertCutoff : ℝ → ℝ) (y 2) •
          (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)) := by
    ext v
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hder]
  exact hmul

private lemma halfSpaceTrace3_eq_ae_of_gExt {η₀ : NsEuc2 → ℝ}
    (hη₀ : MemLp η₀ 2 (volume : Measure NsEuc2))
    (G : TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2)
    (hgExt_val : TauCeti.W1p.value G =ᵐ[volume.restrict (nsUpperHalf3 : Set Euclid3)]
      fun y ↦ vertCutoff (y 2) * poissonAvg η₀ y)
    (hDg_grad : TauCeti.W1p.gradient G =ᵐ[volume.restrict (nsUpperHalf3 : Set Euclid3)]
      fun y ↦ (InnerProductSpace.toDual ℝ Euclid3).symm
        (vertCutoff (y 2) • fderiv ℝ (poissonAvg η₀) y +
          (deriv (vertCutoff : ℝ → ℝ) (y 2) * poissonAvg η₀ y) •
            (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ))) :
    halfSpaceTrace3 G =ᵐ[volume] η₀ := by
  let gExt : Euclid3 → ℝ := fun y ↦ vertCutoff (y 2) * poissonAvg η₀ y
  let Dg : Euclid3 → Euclid3 →L[ℝ] ℝ := fun y ↦
    vertCutoff (y 2) • fderiv ℝ (poissonAvg η₀) y +
      (deriv (vertCutoff : ℝ → ℝ) (y 2) * poissonAvg η₀ y) •
        (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)
  have hfd_gExt : ∀ y ∈ (nsUpperHalf3 : Set Euclid3), HasFDerivAt gExt (Dg y) y :=
    fun _ hy ↦ hasFDerivAt_gExt hη₀ hy
  have hgExt_lp : MemLp gExt 2 (volume.restrict (nsUpperHalf3 : Set Euclid3)) :=
    (Lp.memLp (TauCeti.W1p.value G)).ae_eq hgExt_val
  have hDg_e2_lp : MemLp (fun y ↦ Dg y e2V) 2
      (volume.restrict (nsUpperHalf3 : Set Euclid3)) := by
    have h1 : (fun y ↦ ⟪e2V, TauCeti.W1p.gradient G y⟫_ℝ) =ᵐ[
        volume.restrict (nsUpperHalf3 : Set Euclid3)] fun y ↦ Dg y e2V := by
      filter_upwards [hDg_grad] with y hy
      rw [hy, real_inner_comm, InnerProductSpace.toDual_symm_apply]
    exact ((innerSL ℝ e2V).comp_memLp (TauCeti.W1p.gradient G)).ae_eq h1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (halfSpaceTrace3 G)).locallyIntegrable (by norm_num))
    (hη₀.locallyIntegrable (by norm_num)) fun θ hθ hθc ↦ ?_
  let χ : Euclid3 → ℝ := fun y ↦ θ (tangentialCoord y) * vertCutoff (y 2)
  have hχ : ContDiff ℝ 1 χ :=
    ((hθ.comp tangentialCoordL.contDiff).mul
      (vertCutoff.contDiff.comp (EuclideanSpace.proj (2 : Fin 3)).contDiff)).of_le (by simp)
  have hχc : HasCompactSupport χ :=
    hasCompactSupport_tangential_mul_vertical hθc vertCutoff.hasCompactSupport
  have hχ0 (y' : NsEuc2) : χ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y'))) = θ y' := by
    have hζ0 : vertCutoff (0 : ℝ) = 1 :=
      vertCutoff.one_of_mem_closedBall (mem_closedBall_self vertCutoff.rIn_pos.le)
    simp [χ, hζ0]
  let F : Euclid3 → ℝ := fun y ↦ fderiv ℝ χ y e2V * gExt y + χ y * Dg y e2V
  have hF_int : IntegrableOn F (nsUpperHalf3 : Set Euclid3) volume := by
    have h1 : MemLp (fun y ↦ fderiv ℝ χ y e2V) 2
        (volume.restrict (nsUpperHalf3 : Set Euclid3)) :=
      (((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hχc.fderiv_apply (𝕜 := ℝ) e2V)).restrict _
    have h2 : MemLp χ 2 (volume.restrict (nsUpperHalf3 : Set Euclid3)) :=
      (hχ.continuous.memLp_of_hasCompactSupport hχc).restrict _
    exact (h1.integrable_mul hgExt_lp).add (h2.integrable_mul hDg_e2_lp)
  have hgg : ∫ y in nsUpperHalf3, F y = -(∫ y' : NsEuc2, halfSpaceTrace3 G y' * θ y') := by
    have h1 := setIntegral_upperHalfSpace3_fderiv_e2_add G hχ hχc
    simp_rw [hχ0] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hgExt_val, hDg_grad] with y hv hg
    rw [hv, hg, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  -- Evaluate `∫_{y 2 > ε_n} F y` by Fubini + 1D FTC and take `n → ∞`.
  let ε : ℕ → ℝ := fun n ↦ 1 / (2 * ((n : ℝ) + 2))
  have hε_pos (n : ℕ) : 0 < ε n := by positivity
  have hε_lt_half (n : ℕ) : ε n < 1 / 2 := by
    have hn : (2 : ℝ) < 2 * ((n : ℝ) + 2) := by linarith
    exact one_div_lt_one_div_of_lt (by norm_num) hn
  have hε_tendsto : Tendsto ε atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
    exact tendsto_const_nhds.div_atTop h1
  let Hn : ℕ → Set Euclid3 := fun n ↦ {y : Euclid3 | ε n < y 2}
  have hHn_meas (n : ℕ) : MeasurableSet (Hn n) :=
    measurableSet_lt measurable_const (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable
  have hHn_sub (n : ℕ) : Hn n ⊆ (nsUpperHalf3 : Set Euclid3) := fun y hy ↦
    mem_uHalfSpace3_ns.mpr (lt_trans (hε_pos n) hy)
  have hslice_eq (n : ℕ) :
      ∫ y in Hn n, F y =
        -(∫ y' : NsEuc2, θ y' *
          ((scaledBump2 (hε_pos n)).normed volume
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η₀) y') := by
    have hF_Hn : IntegrableOn F (Hn n) volume := hF_int.mono_set (hHn_sub n)
    have hmp : MeasurePreserving (fun p : ℝ × NsEuc2 ↦
        nsSplit3Equiv.symm (WithLp.toLp 2 p)) (volume.prod volume) volume :=
      nsSplit3Equiv.symm.measurePreserving.comp
        (WithLp.volume_preserving_toLp ℝ NsEuc2)
    have hpre : (fun p : ℝ × NsEuc2 ↦ nsSplit3Equiv.symm (WithLp.toLp 2 p)) ⁻¹' Hn n =
        Ioi (ε n) ×ˢ (univ : Set NsEuc2) := by ext ⟨t, y'⟩; simp [Hn]
    have hprod_int : Integrable (fun p : ℝ × NsEuc2 ↦
        F (nsSplit3Equiv.symm (WithLp.toLp 2 p)))
        ((volume.restrict (Ioi (ε n))).prod volume) := by
      rw [Measure.restrict_prod_eq_prod_univ, ← hpre]
      have h1 := (hmp.integrableOn_comp_preimage
        (nsSplit3Equiv.symm.toHomeomorph.measurableEmbedding.comp
          (WithLp.homeomorphProd 2 ℝ NsEuc2).symm.measurableEmbedding)).mpr hF_Hn
      exact h1
    have hcoord : ∫ y in Hn n, F y =
        ∫ y' : NsEuc2, ∫ t in Ioi (ε n),
          F (nsSplit3Equiv.symm (WithLp.toLp 2 (t, y'))) := by
      rw [← integral_prod_symm _ hprod_int, Measure.restrict_prod_eq_prod_univ, ← hpre]
      exact (hmp.setIntegral_preimage_emb
        (nsSplit3Equiv.symm.toHomeomorph.measurableEmbedding.comp
          (WithLp.homeomorphProd 2 ℝ NsEuc2).symm.measurableEmbedding) F (Hn n)).symm
    rw [hcoord, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hprod_int.prod_left_ae] with y' hy'_int
    let γ : ℝ → Euclid3 := fun t ↦ nsSplit3Equiv.symm (WithLp.toLp 2 (t, y'))
    have hγ_eq (t : ℝ) :
        γ t = t • e2V + nsSplit3Equiv.symm (WithLp.toLp 2 (0, y')) := by
      apply nsSplit3Equiv.injective
      simp [γ]
    have hγ_deriv (t : ℝ) : HasDerivAt γ e2V t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • e2V +
          nsSplit3Equiv.symm (WithLp.toLp 2 (0, y'))) ((1 : ℝ) • e2V) t :=
        ((hasDerivAt_id t).smul_const e2V).add_const _
      simpa only [one_smul, ← hγ_eq] using h1
    have hF_zero_gt1 : ∀ t ∈ Ioi (1 : ℝ), F (γ t) = 0 := by
      intro t ht
      have hnot : t ∉ tsupport (vertCutoff : ℝ → ℝ) := by
        rw [vertCutoff.tsupport_eq, mem_closedBall_zero_iff, Real.norm_eq_abs,
          abs_of_pos (lt_trans zero_lt_one ht), not_le]
        exact ht
      have hζ0 : vertCutoff t = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hdζ0 : deriv (vertCutoff : ℝ → ℝ) t = 0 := by
        have hz : (vertCutoff : ℝ → ℝ) =ᶠ[nhds t] 0 :=
          notMem_tsupport_iff_eventuallyEq.1 hnot
        rw [hz.deriv_eq]
        simp
      have hγ2 : γ t 2 = t := by simp [γ]
      simp [F, χ, gExt, Dg, hγ2, hζ0, hdζ0]
    have hε1 : ε n ≤ 1 := (hε_lt_half n).le.trans (by norm_num)
    have hsplit_Ioi : ∫ t in Ioi (ε n), F (γ t) = ∫ t in Ioc (ε n) 1, F (γ t) := by
      have hunion : Ioi (ε n) = Ioc (ε n) 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi hε1).symm
      rw [hunion, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
        (IntegrableOn.mono_set hy'_int Ioc_subset_Ioi_self)
        (IntegrableOn.mono_set hy'_int (Ioi_subset_Ioi hε1)),
        setIntegral_eq_zero_of_forall_eq_zero hF_zero_gt1, add_zero]
    have hint_int : IntervalIntegrable (fun t ↦ F (γ t)) volume (ε n) 1 :=
      intervalIntegrable_iff_integrableOn_Ioc_of_le hε1 |>.mpr
        (IntegrableOn.mono_set hy'_int Ioc_subset_Ioi_self)
    have hderiv_prod : ∀ t ∈ uIcc (ε n) 1,
        HasDerivAt (fun s ↦ χ (γ s) * gExt (γ s)) (F (γ t)) t := by
      intro t ht
      rw [uIcc_of_le hε1] at ht
      have hgt : 0 < γ t 2 := by
        simp only [γ, euclid3SplitEquiv_symm_coord_two, WithLp.toLp_fst]
        exact lt_of_lt_of_le (hε_pos n) ht.1
      have h1 := ((hχ.differentiable one_ne_zero (γ t)).hasFDerivAt).comp_hasDerivAt
        t (hγ_deriv t)
      have h2 := (hfd_gExt (γ t) (mem_uHalfSpace3_ns.mpr hgt)).comp_hasDerivAt
        t (hγ_deriv t)
      exact h1.mul h2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod hint_int
    rw [hsplit_Ioi, ← intervalIntegral.integral_of_le hε1, hftc]
    have hζ1 : vertCutoff (1 : ℝ) = 0 :=
      vertCutoff.zero_of_le_dist (by simp [vertCutoff])
    have hζε : vertCutoff (ε n) = 1 :=
      vertCutoff.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_pos (hε_pos n)]
        exact (hε_lt_half n).le)
    have hγ1_2 : γ 1 2 = 1 := by
      simpa only [γ, WithLp.toLp_fst] using
        euclid3SplitEquiv_symm_coord_two (WithLp.toLp 2 (1, y'))
    have hγε_2 : γ (ε n) 2 = ε n := by
      simpa only [γ, WithLp.toLp_fst] using
        euclid3SplitEquiv_symm_coord_two (WithLp.toLp 2 (ε n, y'))
    have hγε_t : tangentialCoord (γ (ε n)) = y' := by
      simpa only [γ, WithLp.toLp_snd] using
        tangentialCoord_euclid3SplitEquiv_symm (WithLp.toLp 2 (ε n, y'))
    have hP_conv : poissonAvg η₀ (γ (ε n)) =
        ((scaledBump2 (hε_pos n)).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η₀) y' := by
      have hgt : 0 < γ (ε n) 2 := hγε_2.symm ▸ hε_pos n
      have h1 := poissonAvg_eq_convolution η₀ hgt
      rw [h1, hγε_t]
      have hk : (scaledBump2 hgt).normed (volume : Measure NsEuc2) =
          (scaledBump2 (hε_pos n)).normed (volume : Measure NsEuc2) := by
        funext z
        rw [scaledBump2_normed_apply hgt, scaledBump2_normed_apply (hε_pos n), hγε_2]
      rw [hk]
    simp only [χ, gExt, hγ1_2, hγε_2, hγε_t, hζ1, hζε, hP_conv]
    ring
  have hlim_lhs : Tendsto (fun n : ℕ ↦ ∫ y in Hn n, F y) atTop
      (nhds (∫ y in nsUpperHalf3, F y)) := by
    have heq_ind (n : ℕ) : ∫ y in Hn n, F y =
        ∫ y in nsUpperHalf3, (Hn n).indicator F y := by
      rw [setIntegral_indicator (hHn_meas n), inter_eq_right.2 (hHn_sub n)]
    simp_rw [heq_ind]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖F y‖)
      (fun n ↦ hF_int.aestronglyMeasurable.indicator (hHn_meas n)) hF_int.norm
      (fun n ↦ Eventually.of_forall fun y ↦ norm_indicator_le_norm_self F y) ?_
    filter_upwards [ae_restrict_mem nsUpperHalf3.isOpen.measurableSet] with y hy
    refine tendsto_const_nhds.congr' ?_
    have hev : ∀ᶠ n in atTop, ε n < y 2 :=
      hε_tendsto.eventually (gt_mem_nhds (mem_uHalfSpace3_ns.mp hy))
    exact hev.mono fun n hn ↦ (indicator_of_mem hn F).symm
  have hlim_rhs : Tendsto (fun n : ℕ ↦
        -(∫ y' : NsEuc2, θ y' *
          ((scaledBump2 (hε_pos n)).normed volume
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η₀) y'))
      atTop (nhds (-(∫ y' : NsEuc2, θ y' * η₀ y'))) := by
    have hθ_lp : MemLp θ 2 (volume : Measure NsEuc2) :=
      hθ.continuous.memLp_of_hasCompactSupport hθc
    have hconv := TauCeti.tendsto_integral_smul_normed_convolution
      (p := 2) (q := 2) (F := ℝ) (phi := fun n ↦ scaledBump2 (hε_pos n))
      (by simpa only [scaledBump2] using hε_tendsto) hθ_lp hη₀
    simpa only [smul_eq_mul] using hconv.neg
  have hlim_lhs' : Tendsto (fun n : ℕ ↦ ∫ y in Hn n, F y) atTop
      (nhds (-(∫ y' : NsEuc2, θ y' * η₀ y'))) := by
    simpa only [← hslice_eq] using hlim_rhs
  have heq_int := tendsto_nhds_unique hlim_lhs hlim_lhs'
  rw [hgg] at heq_int
  have hpos_int := neg_inj.mp heq_int
  simpa only [smul_eq_mul, mul_comm] using hpos_int

/-- **Gagliardo $H^{1/2}(\mathbb{R}^2) \to H^1(\mathbb{R}^3_+)$ continuous right-inverse
extension.** There is an absolute constant `C > 0` such that every `η ∈ H^{1/2}(ℝ²)` extends
to `G ∈ H¹(ℝ³₊)` with `halfSpaceTrace3 G =ᵐ η` and
`‖G‖ ≤ C * (‖η‖_{L²(ℝ²)} + [η]_{H^{1/2}(ℝ²)})`. -/
theorem exists_gagliardo_halfSpace_extension :
    ∃ C : ℝ, 0 < C ∧
      ∀ η : NsEuc2 → ℝ, MemLp η 2 (volume : Measure NsEuc2) →
        gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η < ⊤ →
        ∃ G : TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2,
          halfSpaceTrace3 G =ᵐ[volume] η ∧
          ‖G‖ ≤ C * ((eLpNorm η 2 (volume : Measure NsEuc2)).toReal +
            (gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η).toReal) := by
  obtain ⟨M_ζ, hMζ_nonneg, hMζ⟩ := exists_vertCutoff_deriv_bound
  obtain ⟨C_G, hCG_pos, hCG_bound⟩ := exists_lintegral_poissonAvg_fderiv_sq_le
  let C : ℝ := 1 + M_ζ + Real.sqrt C_G + 1
  refine ⟨C, by positivity, fun η hη hgag_lt ↦ ?_⟩
  let η₀ : NsEuc2 → ℝ := hη.aestronglyMeasurable.mk η
  have hη₀_ae : η =ᵐ[volume] η₀ := hη.aestronglyMeasurable.ae_eq_mk
  have hη₀m : Measurable η₀ := hη.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hη₀ : MemLp η₀ 2 (volume : Measure NsEuc2) := hη.ae_eq hη₀_ae
  have hη₀_norm : eLpNorm η₀ 2 volume = eLpNorm η 2 volume := eLpNorm_congr_ae hη₀_ae.symm
  have hη₀_gag : gagliardoSeminorm 2 (1 / 2) 2 univ volume η₀ =
      gagliardoSeminorm 2 (1 / 2) 2 univ volume η :=
    (gagSeminorm_ae_ns hη₀_ae).symm
  let gExt : Euclid3 → ℝ := fun y ↦ vertCutoff (y 2) * poissonAvg η₀ y
  let Dg : Euclid3 → Euclid3 →L[ℝ] ℝ := fun y ↦
    vertCutoff (y 2) • fderiv ℝ (poissonAvg η₀) y +
      (deriv (vertCutoff : ℝ → ℝ) (y 2) * poissonAvg η₀ y) •
        (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)
  have hfd_gExt : ∀ y ∈ (nsUpperHalf3 : Set Euclid3), HasFDerivAt gExt (Dg y) y :=
    fun _ hy ↦ hasFDerivAt_gExt hη₀ hy
  have hmp_split : MeasurePreserving (fun y : Euclid3 ↦ (y 2, tangentialCoord y))
      volume (volume.prod volume) :=
    (WithLp.volume_preserving_ofLp ℝ NsEuc2).comp
      nsSplit3Equiv.measurePreserving
  let S : Set Euclid3 := {y : Euclid3 | 0 < y 2 ∧ y 2 < 1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const
      (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable).inter
      (measurableSet_lt (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable measurable_const)
  have hP_cont : ContinuousOn (poissonAvg η₀) nsUpperHalf3 := fun y hy ↦
    (hasFDerivAt_poissonAvg hη₀ (mem_uHalfSpace3_ns.mp hy)).continuousAt.continuousWithinAt
  have hP_aesm : AEStronglyMeasurable (poissonAvg η₀)
      (volume.restrict (nsUpperHalf3 : Set Euclid3)) :=
    hP_cont.aestronglyMeasurable nsUpperHalf3.isOpen.measurableSet
  -- Step 1: `L²` bound on `poissonAvg η₀` on the slab `{0 < y 2 < 1}`.
  have hP_slab_sq :
      ∫⁻ y in S, ‖poissonAvg η₀ y‖ₑ ^ 2 ≤ (eLpNorm η₀ 2 volume) ^ 2 := by
    have hpre : (fun y : Euclid3 ↦ (y 2, tangentialCoord y)) ⁻¹'
        (Ioo (0 : ℝ) 1 ×ˢ (univ : Set NsEuc2)) = S := by ext y; simp [S]
    have hP_meas : AEMeasurable
        (fun p : ℝ × NsEuc2 ↦
          ‖poissonAvg η₀ (nsSplit3Equiv.symm (WithLp.toLp 2 p))‖ₑ ^ 2)
        ((volume.prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set NsEuc2))) := by
      have hcont_P : ContinuousOn
          (fun p : ℝ × NsEuc2 ↦ poissonAvg η₀ (nsSplit3Equiv.symm (WithLp.toLp 2 p)))
          (Ioo (0 : ℝ) 1 ×ˢ (univ : Set NsEuc2)) := by
        refine hP_cont.comp (nsSplit3Equiv.symm.continuous.comp
          (WithLp.homeomorphProd 2 ℝ NsEuc2).symm.continuous).continuousOn fun p hp ↦ ?_
        simp [hp.1.1]
      exact (hcont_P.aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)).eNorm.pow_const 2
    have hchg : ∫⁻ y in S, ‖poissonAvg η₀ y‖ₑ ^ 2 =
        ∫⁻ p in (Ioo (0 : ℝ) 1 ×ˢ (univ : Set NsEuc2)),
          ‖poissonAvg η₀ (nsSplit3Equiv.symm (WithLp.toLp 2 p))‖ₑ ^ 2
            ∂(volume.prod volume) := by
      have hfun : (fun y : Euclid3 ↦ ‖poissonAvg η₀ y‖ₑ ^ 2) =
          fun y ↦ ‖poissonAvg η₀
            (nsSplit3Equiv.symm (WithLp.toLp 2 (y 2, tangentialCoord y)))‖ₑ ^ 2 := by
        funext y
        have heq : nsSplit3Equiv.symm (WithLp.toLp 2 (y 2, tangentialCoord y)) = y :=
          nsSplit3Equiv.symm_apply_apply y
        rw [heq]
      rw [hfun, ← hpre]
      exact hmp_split.setLIntegral_comp_preimage_emb
        ((WithLp.homeomorphProd 2 ℝ NsEuc2).measurableEmbedding.comp
          nsSplit3Equiv.toHomeomorph.measurableEmbedding)
        (fun p ↦ ‖poissonAvg η₀ (nsSplit3Equiv.symm (WithLp.toLp 2 p))‖ₑ ^ 2)
        (Ioo (0 : ℝ) 1 ×ˢ (univ : Set NsEuc2))
    rw [← Measure.restrict_prod_eq_prod_univ] at hP_meas
    rw [hchg, ← Measure.restrict_prod_eq_prod_univ, lintegral_prod _ hP_meas]
    have hslice : ∀ t ∈ Ioo (0 : ℝ) 1,
        ∫⁻ y' : NsEuc2,
            ‖poissonAvg η₀ (nsSplit3Equiv.symm (WithLp.toLp 2 (t, y')))‖ₑ ^ 2 ≤
          (eLpNorm η₀ 2 volume) ^ 2 := by
      intro t ht
      have hconv_eq : (fun y' : NsEuc2 ↦
            poissonAvg η₀ (nsSplit3Equiv.symm (WithLp.toLp 2 (t, y')))) =
          ((scaledBump2 ht.1).normed volume
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η₀) := by
        funext y'
        have hy : 0 < (nsSplit3Equiv.symm (WithLp.toLp 2 (t, y'))) 2 := by
          simpa only [WithLp.toLp_fst] using
            (euclid3SplitEquiv_symm_coord_two (WithLp.toLp 2 (t, y'))).symm ▸ ht.1
        have h1 := poissonAvg_eq_convolution η₀ hy
        have h2 : (nsSplit3Equiv.symm (WithLp.toLp 2 (t, y'))) 2 = t := by
          simpa only [WithLp.toLp_fst] using
            euclid3SplitEquiv_symm_coord_two (WithLp.toLp 2 (t, y'))
        have h3 : tangentialCoord (nsSplit3Equiv.symm (WithLp.toLp 2 (t, y'))) = y' := by
          simpa only [WithLp.toLp_snd] using
            tangentialCoord_euclid3SplitEquiv_symm (WithLp.toLp 2 (t, y'))
        rw [h1, h3]
        have hk : (scaledBump2 hy).normed (volume : Measure NsEuc2) =
            (scaledBump2 ht.1).normed (volume : Measure NsEuc2) := by
          funext z
          rw [scaledBump2_normed_apply hy, scaledBump2_normed_apply ht.1, h2]
        rw [hk]
      simp_rw [congrFun hconv_eq]
      have hlp_le := TauCeti.eLpNorm_normed_convolution_le (p := 2) ENNReal.ofNat_ne_top
        (scaledBump2 ht.1) hη₀
      have hconv_lp : MemLp
          ((scaledBump2 ht.1).normed volume
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η₀) 2 volume :=
        lt_of_le_of_lt hlp_le hη₀.eLpNorm_lt_top
      have hsq_eq : (eLpNorm
          ((scaledBump2 ht.1).normed volume
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η₀) 2 volume) ^ 2 =
          ∫⁻ y' : NsEuc2,
            ‖((scaledBump2 ht.1).normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η₀) y'‖ₑ ^ 2 := by
        rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top
            hconv_lp.aestronglyMeasurable,
          eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      rw [← hsq_eq]
      exact pow_le_pow_left' hlp_le 2
    calc ∫⁻ t in Ioo (0 : ℝ) 1,
          ∫⁻ y' : NsEuc2,
            ‖poissonAvg η₀ (nsSplit3Equiv.symm (WithLp.toLp 2 (t, y')))‖ₑ ^ 2
        ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, (eLpNorm η₀ 2 volume) ^ 2 :=
          setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hslice)
      _ = (eLpNorm η₀ 2 volume) ^ 2 := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
  -- Step 2: `L²` bound on `gExt`.
  have hgExt_aesm : AEStronglyMeasurable gExt (volume.restrict (nsUpperHalf3 : Set Euclid3)) :=
    ((vertCutoff.continuous.comp
      (EuclideanSpace.proj (2 : Fin 3)).continuous).aestronglyMeasurable).mul hP_aesm
  have hgExt_eLpNorm : eLpNorm gExt 2 (volume.restrict (nsUpperHalf3 : Set Euclid3)) ≤
      eLpNorm η₀ 2 volume := by
    have hsq : ∫⁻ y in nsUpperHalf3, ‖gExt y‖ₑ ^ 2 ≤
        (eLpNorm η₀ 2 volume) ^ 2 := by
      refine (?_ : ∫⁻ y in nsUpperHalf3, ‖gExt y‖ₑ ^ 2 ≤
        ∫⁻ y in S, ‖poissonAvg η₀ y‖ₑ ^ 2).trans hP_slab_sq
      rw [← lintegral_indicator nsUpperHalf3.isOpen.measurableSet,
        ← lintegral_indicator hS_meas]
      refine lintegral_mono fun y ↦ ?_
      by_cases hyH : y ∈ (nsUpperHalf3 : Set Euclid3)
      · rw [indicator_of_mem hyH]
        have hy0 : 0 < y 2 := mem_uHalfSpace3_ns.mp hyH
        by_cases hy1 : y 2 < 1
        · rw [indicator_of_mem (show y ∈ S from ⟨hy0, hy1⟩)]
          have hle1 : ‖gExt y‖ₑ ≤ ‖poissonAvg η₀ y‖ₑ := by
            rw [← ofReal_norm, ← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ?_
            simp only [gExt, Real.norm_eq_abs, abs_mul, abs_of_nonneg vertCutoff.nonneg]
            exact mul_le_of_le_one_left (abs_nonneg _) vertCutoff.le_one
          exact pow_le_pow_left' hle1 2
        · have hzero : vertCutoff (y 2) = 0 := vertCutoff.zero_of_le_dist (by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hy0.le]
            exact le_of_not_gt hy1)
          simp [gExt, hzero]
      · rw [indicator_of_notMem hyH]; exact bot_le
    rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hgExt_aesm,
      eLpNorm'_eq_lintegral_eNorm]
    have h2 : (∫⁻ y in nsUpperHalf3, ‖gExt y‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        ((eLpNorm η₀ 2 volume) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      simpa only [ENNReal.rpow_two] using hsq
    simpa only [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
      mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using h2
  have hgExt_lp : MemLp gExt 2 (volume.restrict (nsUpperHalf3 : Set Euclid3)) :=
    lt_of_le_of_lt hgExt_eLpNorm hη₀.eLpNorm_lt_top
  -- Step 3: `L²` bound on `Dg`.
  let Dg1 : Euclid3 → Euclid3 →L[ℝ] ℝ :=
    fun y ↦ vertCutoff (y 2) • fderiv ℝ (poissonAvg η₀) y
  let Dg2 : Euclid3 → Euclid3 →L[ℝ] ℝ := fun y ↦
    (deriv (vertCutoff : ℝ → ℝ) (y 2) * poissonAvg η₀ y) •
      (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)
  have hDg1_aesm : AEStronglyMeasurable Dg1 (volume.restrict (nsUpperHalf3 : Set Euclid3)) :=
    ((vertCutoff.continuous.comp
      (EuclideanSpace.proj (2 : Fin 3)).continuous).aestronglyMeasurable).smul
      (measurable_fderiv ℝ (poissonAvg η₀)).aestronglyMeasurable
  have hDg2_aesm : AEStronglyMeasurable Dg2 (volume.restrict (nsUpperHalf3 : Set Euclid3)) :=
    ((((vertCutoff.contDiff (n := 1)).continuous_deriv le_rfl).comp
      (EuclideanSpace.proj (2 : Fin 3)).continuous).aestronglyMeasurable.mul hP_aesm).smul
      aestronglyMeasurable_const
  have hDg1_eLpNorm : eLpNorm Dg1 2 (volume.restrict (nsUpperHalf3 : Set Euclid3)) ≤
      ENNReal.ofReal (Real.sqrt C_G) *
        gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η₀ := by
    have hsq : ∫⁻ y in nsUpperHalf3, ‖Dg1 y‖ₑ ^ 2 ≤
        (ENNReal.ofReal (Real.sqrt C_G) *
          gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η₀) ^ 2 := by
      have hle_S : ∫⁻ y in nsUpperHalf3, ‖Dg1 y‖ₑ ^ 2 ≤
          ∫⁻ y in S, ‖fderiv ℝ (poissonAvg η₀) y‖ₑ ^ 2 := by
        rw [← lintegral_indicator nsUpperHalf3.isOpen.measurableSet,
          ← lintegral_indicator hS_meas]
        refine lintegral_mono fun y ↦ ?_
        by_cases hyH : y ∈ (nsUpperHalf3 : Set Euclid3)
        · rw [indicator_of_mem hyH]
          have hy0 : 0 < y 2 := mem_uHalfSpace3_ns.mp hyH
          by_cases hy1 : y 2 < 1
          · rw [indicator_of_mem (show y ∈ S from ⟨hy0, hy1⟩)]
            have hle1 : ‖Dg1 y‖ₑ ≤ ‖fderiv ℝ (poissonAvg η₀) y‖ₑ := by
              rw [← ofReal_norm, ← ofReal_norm]
              refine ENNReal.ofReal_le_ofReal ?_
              simp only [Dg1, norm_smul, Real.norm_eq_abs, abs_of_nonneg vertCutoff.nonneg]
              exact mul_le_of_le_one_left (norm_nonneg _) vertCutoff.le_one
            exact pow_le_pow_left' hle1 2
          · have hzero : vertCutoff (y 2) = 0 := vertCutoff.zero_of_le_dist (by
              rw [Real.dist_eq, sub_zero, abs_of_nonneg hy0.le]
              exact le_of_not_gt hy1)
            simp [Dg1, hzero]
        · rw [indicator_of_notMem hyH]; exact bot_le
      refine hle_S.trans ((hCG_bound η₀ hη₀m hη₀).trans_eq ?_)
      rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hCG_pos.le]
    rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hDg1_aesm,
      eLpNorm'_eq_lintegral_eNorm]
    have h2 : (∫⁻ y in nsUpperHalf3, ‖Dg1 y‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        ((ENNReal.ofReal (Real.sqrt C_G) *
          gagliardoSeminorm 2 (1 / 2) 2 univ volume η₀) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      simpa only [ENNReal.rpow_two] using hsq
    simpa only [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
      mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using h2
  have hDg2_eLpNorm : eLpNorm Dg2 2 (volume.restrict (nsUpperHalf3 : Set Euclid3)) ≤
      ENNReal.ofReal M_ζ * eLpNorm η₀ 2 volume := by
    have he2_norm : ‖(EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      change ‖v 2‖ ≤ 1 * ‖v‖
      rw [one_mul]
      exact PiLp.norm_apply_le v (2 : Fin 3)
    have hsq : ∫⁻ y in nsUpperHalf3, ‖Dg2 y‖ₑ ^ 2 ≤
        (ENNReal.ofReal M_ζ * eLpNorm η₀ 2 volume) ^ 2 := by
      have hle_S : ∫⁻ y in nsUpperHalf3, ‖Dg2 y‖ₑ ^ 2 ≤
          ENNReal.ofReal M_ζ ^ 2 * ∫⁻ y in S, ‖poissonAvg η₀ y‖ₑ ^ 2 := by
        rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
          ← lintegral_indicator nsUpperHalf3.isOpen.measurableSet,
          ← lintegral_indicator hS_meas]
        refine lintegral_mono_ae ?_
        have hnot1 : ∀ᵐ y : Euclid3 ∂volume, y 2 ≠ 1 := by
          let e_inv : ℝ × NsEuc2 → Euclid3 :=
            fun p ↦ nsSplit3Equiv.symm (WithLp.toLp 2 p)
          have hpre : {y : Euclid3 | y 2 = 1} =
              e_inv '' ({(1 : ℝ)} ×ˢ (univ : Set NsEuc2)) := by
            ext y
            constructor
            · intro hy
              refine ⟨(1, tangentialCoord y), ⟨rfl, trivial⟩, ?_⟩
              have hsym := nsSplit3Equiv.symm_apply_apply y
              rw [euclid3SplitEquiv_apply, hy] at hsym
              exact hsym
            · rintro ⟨⟨t, y'⟩, ⟨ht, _⟩, rfl⟩
              simpa [e_inv] using ht
          have hvol0 : volume {y : Euclid3 | y 2 = 1} = 0 := by
            rw [hpre]
            have hmp : MeasurePreserving e_inv (volume.prod volume) volume :=
              nsSplit3Equiv.symm.measurePreserving.comp
                (WithLp.volume_preserving_toLp ℝ NsEuc2)
            have he_emb : MeasurableEmbedding e_inv :=
              nsSplit3Equiv.symm.toHomeomorph.measurableEmbedding.comp
                (WithLp.homeomorphProd 2 ℝ NsEuc2).symm.measurableEmbedding
            rw [← hmp.map_eq, Measure.map_apply hmp.measurable
              (he_emb.measurableSet_image.mpr
                ((measurableSet_singleton 1).prod MeasurableSet.univ)),
              preimage_image_eq _ he_emb.injective,
              Measure.prod_prod, Real.volume_singleton, zero_mul]
          exact compl_mem_ae_iff.mpr hvol0
        filter_upwards [hnot1] with y hyne1
        by_cases hyH : y ∈ (nsUpperHalf3 : Set Euclid3)
        · rw [indicator_of_mem hyH]
          have hy0 : 0 < y 2 := mem_uHalfSpace3_ns.mp hyH
          by_cases hy1 : y 2 < 1
          · rw [indicator_of_mem (show y ∈ S from ⟨hy0, hy1⟩)]
            have hle1 : ‖Dg2 y‖ₑ ≤ ENNReal.ofReal M_ζ * ‖poissonAvg η₀ y‖ₑ := by
              rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hMζ_nonneg]
              refine ENNReal.ofReal_le_ofReal ?_
              simp only [Dg2, norm_smul, Real.norm_eq_abs, abs_mul]
              calc |deriv (vertCutoff : ℝ → ℝ) (y 2)| * |poissonAvg η₀ y| *
                    ‖(EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)‖
                  ≤ (M_ζ * |poissonAvg η₀ y|) * 1 :=
                    mul_le_mul (mul_le_mul_of_nonneg_right (hMζ (y 2)) (abs_nonneg _))
                      he2_norm (norm_nonneg _) (by positivity)
                _ = M_ζ * |poissonAvg η₀ y| := mul_one _
            calc ‖Dg2 y‖ₑ ^ 2 ≤ (ENNReal.ofReal M_ζ * ‖poissonAvg η₀ y‖ₑ) ^ 2 :=
                  pow_le_pow_left' hle1 2
              _ = ENNReal.ofReal M_ζ ^ 2 * ‖poissonAvg η₀ y‖ₑ ^ 2 := mul_pow _ _ 2
          · have hgt1 : 1 < y 2 := lt_of_le_of_ne (le_of_not_gt hy1) hyne1.symm
            have hnot : y 2 ∉ tsupport (vertCutoff : ℝ → ℝ) := by
              rw [vertCutoff.tsupport_eq, mem_closedBall_zero_iff, Real.norm_eq_abs,
                abs_of_pos (lt_trans zero_lt_one hgt1), not_le]
              exact hgt1
            have hd0 : deriv (vertCutoff : ℝ → ℝ) (y 2) = 0 := by
              have hz : (vertCutoff : ℝ → ℝ) =ᶠ[nhds (y 2)] 0 :=
                notMem_tsupport_iff_eventuallyEq.1 hnot
              rw [hz.deriv_eq]
              simp
            simp [Dg2, hd0]
        · rw [indicator_of_notMem hyH]; exact bot_le
      refine hle_S.trans ?_
      rw [mul_pow]
      gcongr
    rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hDg2_aesm,
      eLpNorm'_eq_lintegral_eNorm]
    have h2 : (∫⁻ y in nsUpperHalf3, ‖Dg2 y‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        ((ENNReal.ofReal M_ζ * eLpNorm η₀ 2 volume) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      simpa only [ENNReal.rpow_two] using hsq
    simpa only [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
      mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using h2
  have hDg_eLpNorm : eLpNorm Dg 2 (volume.restrict (nsUpperHalf3 : Set Euclid3)) ≤
      ENNReal.ofReal (Real.sqrt C_G) *
          gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η₀ +
        ENNReal.ofReal M_ζ * eLpNorm η₀ 2 volume :=
    (eLpNorm_add_le (by norm_num)).trans (add_le_add hDg1_eLpNorm hDg2_eLpNorm)
  have hDg_lt : eLpNorm Dg 2 (volume.restrict (nsUpperHalf3 : Set Euclid3)) < ⊤ := by
    refine lt_of_le_of_lt hDg_eLpNorm (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hη₀_gag.symm ▸ hgag_lt)
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hη₀.eLpNorm_lt_top
  have hDg_lp : MemLp Dg 2 (volume.restrict (nsUpperHalf3 : Set Euclid3)) := hDg_lt
  -- Step 4: Construct `G ∈ W^{1,2}(nsUpperHalf3)` and prove its trace and norm bound.
  have hgExt_cont : ContinuousOn gExt nsUpperHalf3 :=
    (vertCutoff.continuous.comp (EuclideanSpace.proj (2 : Fin 3)).continuous).continuousOn.mul
      hP_cont
  have hDg_aesm : AEStronglyMeasurable Dg (volume.restrict (nsUpperHalf3 : Set Euclid3)) :=
    hDg1_aesm.add hDg2_aesm
  have hweak : TauCeti.HasWeakFDerivOn (volume : Measure Euclid3) nsUpperHalf3 gExt Dg :=
    TauCeti.hasWeakFDerivOn_of_hasFDerivAt_off_countable (s := ∅) countable_empty hgExt_cont
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        (MemLp.locallyIntegrable hDg_lp (by norm_num)))
      fun y hy ↦ hfd_gExt y hy.1
  choose G hGval hGgrad using
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hgExt_lp hDg_lp hweak
  have htrace : halfSpaceTrace3 G =ᵐ[volume] η :=
    (halfSpaceTrace3_eq_ae_of_gExt hη₀ G hGval hGgrad).trans hη₀_ae.symm
  have hval_norm : ‖TauCeti.W1p.value G‖ ≤ (eLpNorm η 2 volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hGval, ← hη₀_norm]
    exact ENNReal.toReal_mono hη₀.eLpNorm_lt_top.ne hgExt_eLpNorm
  have hgrad_norm : ‖TauCeti.W1p.gradient G‖ ≤
      Real.sqrt C_G * (gagliardoSeminorm 2 (1 / 2) 2 univ volume η).toReal +
        M_ζ * (eLpNorm η 2 volume).toReal := by
    have hgrad_eq : eLpNorm (TauCeti.W1p.gradient G) 2
        (volume.restrict (nsUpperHalf3 : Set Euclid3)) =
        eLpNorm Dg 2 (volume.restrict (nsUpperHalf3 : Set Euclid3)) := by
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) hDg_aesm ?_
      filter_upwards [hGgrad] with y hy
      rw [hy, LinearIsometryEquiv.norm_map]
    rw [Lp.norm_def, hgrad_eq]
    have hfin : ENNReal.ofReal (Real.sqrt C_G) *
          gagliardoSeminorm 2 (1 / 2) 2 univ volume η₀ +
        ENNReal.ofReal M_ζ * eLpNorm η₀ 2 volume ≠ ⊤ :=
      (ENNReal.add_lt_top.mpr ⟨
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hη₀_gag.symm ▸ hgag_lt),
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hη₀.eLpNorm_lt_top⟩).ne
    refine (ENNReal.toReal_mono hfin hDg_eLpNorm).trans_eq ?_
    rw [ENNReal.toReal_add
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hη₀_gag.symm ▸ hgag_lt)).ne
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hη₀.eLpNorm_lt_top).ne,
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal hMζ_nonneg,
      hη₀_gag, hη₀_norm]
  have hG_norm : ‖G‖ ≤ ‖TauCeti.W1p.value G‖ + ‖TauCeti.W1p.gradient G‖ := by
    have hsq := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq G
    have hle : ‖G‖ ^ 2 ≤ (‖TauCeti.W1p.value G‖ + ‖TauCeti.W1p.gradient G‖) ^ 2 := by
      rw [hsq]
      nlinarith [norm_nonneg (TauCeti.W1p.value G), norm_nonneg (TauCeti.W1p.gradient G)]
    exact (sq_le_sq₀ (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp hle
  refine ⟨G, htrace, hG_norm.trans ?_⟩
  have hn1 : 0 ≤ (eLpNorm η 2 volume).toReal := ENNReal.toReal_nonneg
  have hn2 : 0 ≤ (gagliardoSeminorm 2 (1 / 2) 2 univ volume η).toReal := ENNReal.toReal_nonneg
  have hsqC : 0 ≤ Real.sqrt C_G := Real.sqrt_nonneg _
  have h1 : 1 + M_ζ ≤ C := by simp only [C]; linarith
  have h2 : Real.sqrt C_G ≤ C := by simp only [C]; linarith
  nlinarith

end GagliardoExtension

end MeasureTheory

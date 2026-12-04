/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.SemigroupVorticity

import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Biot–Savart Field, Joint Integrability, and Far-Field Decay

This module constructs the Biot–Savart velocity reconstruction field
`biotSavartField d ζ x = ∫ N(x - y) d(y) dy - ∫ (N(x - y) × ζ(y)) dy` for compactly supported
$d \in L^1(\mathbb{R}^3)$ and locally integrable $\zeta$ with $O(\|y\|^{-2})$ decay, and proves:

1. **Radial integral bounds**: `integrableOn_inv_norm_ball` ($\int_{B(0, R)} \|z\|^{-1}\,dz \le
   8 |B(0, 1)| R^2$) and `integrableOn_inv_norm_pow4_compl` ($\int_{B(0, R)^c} \|z\|^{-4}\,dz =
   I_4 R^{-1}$).
2. **Joint local integrability**: `integrable_bsDiv_ball` and `integrable_bsVort_ball` on
   $B(0, M) \times \mathbb{R}^3$.
3. **Far-field $O(\|x\|^{-1})$ decay**: `biotSavartField_far_decay` via the 4-region splitting.
-/

@[expose] public section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Pointwise

/-! ### Section 1: Elementary Radial Integral Bounds -/

section RadialIntegralBounds

private lemma biotSavartConst_nonneg_fd : 0 ≤ biotSavartConst := by
  let z₀ : Euclid3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hz0 : z₀ ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by
      simpa [z₀] using congrArg (fun v : Euclid3 ↦ v (0 : Fin 3)) h)
  have hpos : 0 < ‖z₀‖ ^ (-2 : ℤ) := zpow_pos (norm_pos_iff.2 hz0) (-2)
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (norm_biotSavartKernel_le z₀)) hpos

lemma integrableOn_inv_norm_ball {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : Euclid3 ↦ ‖z‖⁻¹) (ball (0 : Euclid3) R) volume ∧
      ∫ z in ball (0 : Euclid3) R, ‖z‖⁻¹ ≤
        8 * volume.real (ball (0 : Euclid3) 1) * R ^ 2 := by
  obtain ⟨hsq_int, hsq_le⟩ := integrableOn_inv_norm_sq_ball hR
  have hmeas : AEStronglyMeasurable (fun z : Euclid3 ↦ ‖z‖⁻¹)
      (volume.restrict (ball (0 : Euclid3) R)) :=
    (continuous_norm.measurable.inv).aestronglyMeasurable
  have hpt : ∀ z ∈ ball (0 : Euclid3) R, ‖z‖⁻¹ ≤ R * ‖z‖ ^ (-2 : ℤ) := by
    intro z hz
    have hzR : ‖z‖ < R := mem_ball_zero_iff.1 hz
    by_cases h0 : z = 0
    · simp [h0]
    · have hzn : 0 < ‖z‖ := norm_pos_iff.2 h0
      rw [zpow_neg, zpow_ofNat]
      calc ‖z‖⁻¹ = ‖z‖ * (‖z‖ ^ 2)⁻¹ := by field_simp [hzn.ne']
        _ ≤ R * (‖z‖ ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hzR.le (by positivity)
  have hint : IntegrableOn (fun z : Euclid3 ↦ ‖z‖⁻¹) (ball (0 : Euclid3) R) volume :=
    (hsq_int.const_mul R).mono' hmeas ((ae_restrict_iff' measurableSet_ball).2
      (ae_of_all _ fun z hz ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg z))]
        exact hpt z hz))
  refine ⟨hint, ?_⟩
  calc ∫ z in ball (0 : Euclid3) R, ‖z‖⁻¹
      ≤ ∫ z in ball (0 : Euclid3) R, R * ‖z‖ ^ (-2 : ℤ) :=
        setIntegral_mono_on hint (hsq_int.const_mul R) measurableSet_ball hpt
    _ = R * ∫ z in ball (0 : Euclid3) R, ‖z‖ ^ (-2 : ℤ) := integral_const_mul _ _
    _ ≤ R * (8 * volume.real (ball (0 : Euclid3) 1) * R) :=
        mul_le_mul_of_nonneg_left hsq_le hR.le
    _ = 8 * volume.real (ball (0 : Euclid3) 1) * R ^ 2 := by ring

private lemma integrableOn_inv_norm_pow4_unit :
    IntegrableOn (fun w : Euclid3 ↦ ‖w‖ ^ (-4 : ℤ)) (ball (0 : Euclid3) 1)ᶜ volume := by
  have hmeas : AEStronglyMeasurable (fun w : Euclid3 ↦ ‖w‖ ^ (-2 : ℤ))
      (volume.restrict (ball (0 : Euclid3) (2 * (1 / 2 : ℝ)))ᶜ) :=
    (continuous_norm.measurable.pow_const (-2 : ℤ)).aestronglyMeasurable
  have hmem : MemLp (fun w : Euclid3 ↦ ‖w‖ ^ (-2 : ℤ)) 2
      (volume.restrict (ball (0 : Euclid3) (2 * (1 / 2 : ℝ)))ᶜ) :=
    memLp_two_compl_ball_of_norm_le_zpow_neg_two (R₀ := 1 / 2) (C := 1) (by norm_num) zero_le_one
      hmeas fun w _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
  have hsq : Integrable (fun w : Euclid3 ↦ ‖‖w‖ ^ (-2 : ℤ)‖ ^ (2 : ℝ))
      (volume.restrict (ball (0 : Euclid3) 1)ᶜ) := by
    have h1 := hmem.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] using h1
  refine hsq.congr (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, ← zpow_natCast, ← zpow_mul]
  norm_num

private lemma integrableOn_inv_norm_pow4_compl {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : Euclid3 ↦ ‖z‖ ^ (-4 : ℤ)) (ball (0 : Euclid3) R)ᶜ volume ∧
      ∫ z in (ball (0 : Euclid3) R)ᶜ, ‖z‖ ^ (-4 : ℤ) =
        (∫ w in (ball (0 : Euclid3) 1)ᶜ, ‖w‖ ^ (-4 : ℤ)) * R⁻¹ := by
  have hunit := integrableOn_inv_norm_pow4_unit
  have hsmul_set : R • (ball (0 : Euclid3) 1)ᶜ = (ball (0 : Euclid3) R)ᶜ := by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem₀ hR.ne']
    simp only [mem_compl_iff, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hR]
    rw [inv_mul_lt_iff₀ hR, mul_one]
  have hind_eq : (fun w : Euclid3 ↦
      ((ball (0 : Euclid3) R)ᶜ).indicator (fun z : Euclid3 ↦ ‖z‖ ^ (-4 : ℤ)) (R • w)) =
      fun w ↦ R ^ (-4 : ℤ) *
        ((ball (0 : Euclid3) 1)ᶜ).indicator (fun z : Euclid3 ↦ ‖z‖ ^ (-4 : ℤ)) w := by
    funext w
    have hmem_iff : R • w ∈ (ball (0 : Euclid3) R)ᶜ ↔ w ∈ (ball (0 : Euclid3) 1)ᶜ := by
      simp only [mem_compl_iff, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      exact not_congr ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    by_cases hw : w ∈ (ball (0 : Euclid3) 1)ᶜ
    · rw [indicator_of_mem (hmem_iff.2 hw), indicator_of_mem hw, norm_smul, Real.norm_eq_abs,
        abs_of_pos hR, mul_zpow]
    · rw [indicator_of_notMem (fun h ↦ hw (hmem_iff.1 h)), indicator_of_notMem hw, mul_zero]
  have hint :
      IntegrableOn (fun z : Euclid3 ↦ ‖z‖ ^ (-4 : ℤ)) (ball (0 : Euclid3) R)ᶜ volume := by
    refine (integrable_indicator_iff measurableSet_ball.compl).1 ?_
    exact (integrable_comp_smul_iff volume _ hR.ne').1 (by
      rw [hind_eq]
      exact (hunit.integrable_indicator measurableSet_ball.compl).const_mul _)
  refine ⟨hint, ?_⟩
  have hsc := Measure.setIntegral_comp_smul_of_pos (μ := volume)
    (fun z : Euclid3 ↦ ‖z‖ ^ (-4 : ℤ)) (ball (0 : Euclid3) 1)ᶜ hR
  rw [hsmul_set, finrank_euclideanSpace_fin, smul_eq_mul] at hsc
  have hlhs : ∫ w in (ball (0 : Euclid3) 1)ᶜ, ‖R • w‖ ^ (-4 : ℤ) =
      R ^ (-4 : ℤ) * ∫ w in (ball (0 : Euclid3) 1)ᶜ, ‖w‖ ^ (-4 : ℤ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball.compl fun w _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_zpow]
  rw [hlhs] at hsc
  have hR3 : R ^ 3 ≠ 0 := by positivity
  calc ∫ z in (ball (0 : Euclid3) R)ᶜ, ‖z‖ ^ (-4 : ℤ)
      = R ^ 3 * ((R ^ 3)⁻¹ * ∫ z in (ball (0 : Euclid3) R)ᶜ, ‖z‖ ^ (-4 : ℤ)) := by
          field_simp [hR3]
    _ = R ^ 3 * (R ^ (-4 : ℤ) * ∫ w in (ball (0 : Euclid3) 1)ᶜ, ‖w‖ ^ (-4 : ℤ)) := by
          rw [← hsc]
    _ = (∫ w in (ball (0 : Euclid3) 1)ᶜ, ‖w‖ ^ (-4 : ℤ)) * R⁻¹ := by
          rw [zpow_neg, show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast]
          field_simp [hR.ne']

end RadialIntegralBounds

/-! ### Section 2: Biot–Savart Field, Joint Integrability, and $O(\|x\|^{-1})$ Decay -/

section BiotSavartField

/-- Biot–Savart velocity reconstruction field
`u_BS(x) = ∫ N(x - y) d(y) dy - ∫ (N(x - y) × ζ(y)) dy`. -/
noncomputable def biotSavartField (d : Euclid3 → ℂ) (ζ : Euclid3 → Vec3C)
    (x : Euclid3) : Vec3C :=
  (∫ y : Euclid3, d y • ofRealVec3 (biotSavartKernel (x - y))) -
    (∫ y : Euclid3, crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y))

/-- Vanishing of `biotSavartField` when both `d = 0` and `ζ = 0`. -/
@[simp] lemma biotSavartField_zero (x : Euclid3) : biotSavartField 0 0 x = 0 := by
  have h0 : ∀ v : Vec3C, crossVec3C v 0 = 0 := fun v ↦ by
    ext j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl <;> simp
  simp [biotSavartField, h0]

private lemma aestronglyMeasurable_bsDiv_kernel {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] {μ : Measure α}
    {d : Euclid3 → ℂ} {fx fy : α → Euclid3} (hfx : Continuous fx) (hfy : Continuous fy)
    (hd_m : AEStronglyMeasurable (fun a ↦ d (fy a)) μ) :
    AEStronglyMeasurable
      (fun a ↦ d (fy a) • ofRealVec3 (biotSavartKernel (fx a - fy a))) μ := by
  have hN : AEStronglyMeasurable (fun a ↦ biotSavartKernel (fx a - fy a)) μ :=
    stronglyMeasurable_biotSavartKernel.aestronglyMeasurable.comp_measurable
      (hfx.sub hfy).measurable
  have hcomp : ∀ j : Fin 3, AEStronglyMeasurable
      (fun a ↦ (d (fy a) • ofRealVec3 (biotSavartKernel (fx a - fy a))) j) μ := fun j ↦ by
    have hNj : AEStronglyMeasurable (fun a ↦ (biotSavartKernel (fx a - fy a) j : ℂ)) μ :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((EuclideanSpace.proj (𝕜 := ℝ) j : Euclid3 →L[ℝ] ℝ).continuous
          |>.comp_aestronglyMeasurable hN)
    convert hd_m.mul hNj using 1
    ext a; simp only [Pi.mul_apply, PiLp.smul_apply, smul_eq_mul, ofRealVec3_apply]
  have htoLp : (fun a ↦ d (fy a) • ofRealVec3 (biotSavartKernel (fx a - fy a))) =
      fun a ↦ WithLp.toLp 2 fun j : Fin 3 ↦
        (d (fy a) • ofRealVec3 (biotSavartKernel (fx a - fy a))) j := by
    funext a; ext j; rfl
  rw [htoLp]
  exact (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
    (aestronglyMeasurable_iff_aemeasurable.2
      (AEMeasurable.of_eval fun j ↦ (hcomp j).aemeasurable))

private lemma aestronglyMeasurable_bsVort_kernel {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] {μ : Measure α}
    {ζ : Euclid3 → Vec3C} {fx fy : α → Euclid3} (hfx : Continuous fx) (hfy : Continuous fy)
    (hζ_m : AEStronglyMeasurable (fun a ↦ ζ (fy a)) μ) :
    AEStronglyMeasurable
      (fun a ↦ crossVec3C (ofRealVec3 (biotSavartKernel (fx a - fy a))) (ζ (fy a))) μ := by
  have hN : AEStronglyMeasurable (fun a ↦ biotSavartKernel (fx a - fy a)) μ :=
    stronglyMeasurable_biotSavartKernel.aestronglyMeasurable.comp_measurable
      (hfx.sub hfy).measurable
  have hNk : ∀ k : Fin 3, AEStronglyMeasurable
      (fun a ↦ (biotSavartKernel (fx a - fy a) k : ℂ)) μ := fun k ↦
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((EuclideanSpace.proj (𝕜 := ℝ) k : Euclid3 →L[ℝ] ℝ).continuous
        |>.comp_aestronglyMeasurable hN)
  have hζk : ∀ k : Fin 3, AEStronglyMeasurable (fun a ↦ ζ (fy a) k) μ := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℂ) k : Vec3C →L[ℂ] ℂ).continuous
      |>.comp_aestronglyMeasurable hζ_m
  have hcomp : ∀ j : Fin 3, AEStronglyMeasurable
      (fun a ↦ crossVec3C (ofRealVec3 (biotSavartKernel (fx a - fy a))) (ζ (fy a)) j) μ := by
    intro j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl
    · convert ((hNk 1).mul (hζk 2)).sub ((hNk 2).mul (hζk 1)) using 1
      ext a; simp only [Pi.sub_apply, Pi.mul_apply, crossVec3C_zero, ofRealVec3_apply]
    · convert ((hNk 2).mul (hζk 0)).sub ((hNk 0).mul (hζk 2)) using 1
      ext a; simp only [Pi.sub_apply, Pi.mul_apply, crossVec3C_one, ofRealVec3_apply]
    · convert ((hNk 0).mul (hζk 1)).sub ((hNk 1).mul (hζk 0)) using 1
      ext a; simp only [Pi.sub_apply, Pi.mul_apply, crossVec3C_two, ofRealVec3_apply]
  have htoLp : (fun a ↦ crossVec3C (ofRealVec3 (biotSavartKernel (fx a - fy a))) (ζ (fy a))) =
      fun a ↦ WithLp.toLp 2 fun j : Fin 3 ↦
        crossVec3C (ofRealVec3 (biotSavartKernel (fx a - fy a))) (ζ (fy a)) j := by
    funext a; ext j; rfl
  rw [htoLp]
  exact (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
    (aestronglyMeasurable_iff_aemeasurable.2
      (AEMeasurable.of_eval fun j ↦ (hcomp j).aemeasurable))

private lemma lintegral_inv_norm_sq_sub_ball_le {M R : ℝ} (hM : 0 < M) (hR : 0 < R)
    {y : Euclid3} (hy : ‖y‖ ≤ R) :
    ∫⁻ x in ball (0 : Euclid3) M, ENNReal.ofReal (‖x - y‖ ^ (-2 : ℤ)) ≤
      ENNReal.ofReal (8 * volume.real (ball (0 : Euclid3) 1) * (M + R)) := by
  let T : Euclid3 ≃ₜ Euclid3 := Homeomorph.subRight y
  have hT_mp : MeasurePreserving T volume volume := measurePreserving_sub_right volume y
  have hT_sub : T '' ball (0 : Euclid3) M ⊆ ball (0 : Euclid3) (M + R) := by
    rintro z ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff] at hx ⊢
    change ‖x - y‖ < M + R
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      _ < M + R := by linarith
  obtain ⟨hsq_int, hsq_le⟩ := integrableOn_inv_norm_sq_ball (by positivity : 0 < M + R)
  calc ∫⁻ x in ball (0 : Euclid3) M, ENNReal.ofReal (‖T x‖ ^ (-2 : ℤ))
      = ∫⁻ z in T '' ball (0 : Euclid3) M, ENNReal.ofReal (‖z‖ ^ (-2 : ℤ)) := by
        rw [← hT_mp.setLIntegral_comp_preimage_emb T.measurableEmbedding
          (fun z ↦ ENNReal.ofReal (‖z‖ ^ (-2 : ℤ))) (T '' ball (0 : Euclid3) M),
          T.preimage_image]
    _ ≤ ∫⁻ z in ball (0 : Euclid3) (M + R), ENNReal.ofReal (‖z‖ ^ (-2 : ℤ)) :=
        lintegral_mono_set hT_sub
    _ = ENNReal.ofReal (∫ z in ball (0 : Euclid3) (M + R), ‖z‖ ^ (-2 : ℤ)) :=
        (ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ by positivity)).symm
    _ ≤ ENNReal.ofReal (8 * volume.real (ball (0 : Euclid3) 1) * (M + R)) :=
        ENNReal.ofReal_le_ofReal hsq_le

lemma integrable_bsDiv_ball {R_d M : ℝ} (hRd : 0 < R_d) (hM : 0 < M)
    {d : Euclid3 → ℂ} (hd : Integrable d volume)
    (hd_supp : ∀ y : Euclid3, R_d < ‖y‖ → d y = 0) :
    Integrable (fun p : Euclid3 × Euclid3 ↦ d p.2 • ofRealVec3 (biotSavartKernel (p.1 - p.2)))
      ((volume.restrict (ball (0 : Euclid3) M)).prod volume) := by
  let μx : Measure Euclid3 := volume.restrict (ball (0 : Euclid3) M)
  have hC : 0 ≤ biotSavartConst := biotSavartConst_nonneg_fd
  have hd_m : AEStronglyMeasurable (fun p : Euclid3 × Euclid3 ↦ d p.2) (μx.prod volume) :=
    hd.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hmeas := aestronglyMeasurable_bsDiv_kernel continuous_fst continuous_snd hd_m
  refine ⟨hmeas, ?_⟩
  have hlint : ∫⁻ p : Euclid3 × Euclid3,
        ‖d p.2 • ofRealVec3 (biotSavartKernel (p.1 - p.2))‖ₑ ∂(μx.prod volume) ≤
      ENNReal.ofReal (biotSavartConst * (8 * volume.real (ball (0 : Euclid3) 1) * (M + R_d))) *
        ∫⁻ y : Euclid3, ‖d y‖ₑ := by
    rw [lintegral_prod_symm _ hmeas.eNorm]
    calc ∫⁻ y : Euclid3,
          (∫⁻ x, ‖d y • ofRealVec3 (biotSavartKernel (x - y))‖ₑ ∂μx)
        ≤ ∫⁻ y : Euclid3,
            ENNReal.ofReal (biotSavartConst *
              (8 * volume.real (ball (0 : Euclid3) 1) * (M + R_d))) * ‖d y‖ₑ := by
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : R_d < ‖y‖
          · simp [hd_supp y hy]
          · push Not at hy
            have hpt : ∀ x : Euclid3,
                ‖d y • ofRealVec3 (biotSavartKernel (x - y))‖ₑ ≤
                  (ENNReal.ofReal biotSavartConst * ‖d y‖ₑ) *
                    ENNReal.ofReal (‖x - y‖ ^ (-2 : ℤ)) := fun x ↦ by
              rw [eNorm_smul, ← ofReal_norm (ofRealVec3 _), norm_ofRealVec3]
              calc ‖d y‖ₑ * ENNReal.ofReal ‖biotSavartKernel (x - y)‖
                  ≤ ‖d y‖ₑ * ENNReal.ofReal (biotSavartConst * ‖x - y‖ ^ (-2 : ℤ)) :=
                    mul_le_mul' le_rfl
                      (ENNReal.ofReal_le_ofReal (norm_biotSavartKernel_le (x - y)))
                _ = (ENNReal.ofReal biotSavartConst * ‖d y‖ₑ) *
                      ENNReal.ofReal (‖x - y‖ ^ (-2 : ℤ)) := by
                    rw [ENNReal.ofReal_mul hC]; ring
            have hmeas_x : AEMeasurable
                (fun x : Euclid3 ↦ ENNReal.ofReal (‖x - y‖ ^ (-2 : ℤ))) μx :=
              (ENNReal.continuous_ofReal.measurable.comp
                ((continuous_id.sub continuous_const).norm.measurable.pow_const (-2 : ℤ)))
                |>.aemeasurable
            calc ∫⁻ x, ‖d y • ofRealVec3 (biotSavartKernel (x - y))‖ₑ ∂μx
                ≤ ∫⁻ x, (ENNReal.ofReal biotSavartConst * ‖d y‖ₑ) *
                    ENNReal.ofReal (‖x - y‖ ^ (-2 : ℤ)) ∂μx := lintegral_mono hpt
              _ = (ENNReal.ofReal biotSavartConst * ‖d y‖ₑ) *
                    ∫⁻ x in ball (0 : Euclid3) M, ENNReal.ofReal (‖x - y‖ ^ (-2 : ℤ)) :=
                  lintegral_const_mul'' _ hmeas_x
              _ ≤ (ENNReal.ofReal biotSavartConst * ‖d y‖ₑ) *
                    ENNReal.ofReal (8 * volume.real (ball (0 : Euclid3) 1) * (M + R_d)) :=
                  mul_le_mul' le_rfl (lintegral_inv_norm_sq_sub_ball_le hM hRd hy)
              _ = ENNReal.ofReal (biotSavartConst *
                    (8 * volume.real (ball (0 : Euclid3) 1) * (M + R_d))) * ‖d y‖ₑ := by
                  rw [mul_assoc, mul_comm ‖d y‖ₑ, ← mul_assoc, ← ENNReal.ofReal_mul hC]
      _ = ENNReal.ofReal (biotSavartConst * (8 * volume.real (ball (0 : Euclid3) 1) * (M + R_d))) *
            ∫⁻ y : Euclid3, ‖d y‖ₑ :=
          lintegral_const_mul'' _ hd.aestronglyMeasurable.eNorm
  exact hlint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd.2)

lemma integrable_bsVort_ball {R_ζ C_ζ M : ℝ} (hRζ : 0 < R_ζ) (hCζ : 0 ≤ C_ζ) (hM : 0 < M)
    {ζ : Euclid3 → Vec3C}
    (hζ_loc : ∀ R : ℝ, 0 < R → IntegrableOn ζ (ball (0 : Euclid3) R) volume)
    (hζ_meas : AEStronglyMeasurable ζ volume)
    (hζ_dec : ∀ y : Euclid3, R_ζ ≤ ‖y‖ → ‖ζ y‖ ≤ C_ζ * ‖y‖ ^ (-2 : ℤ)) :
    Integrable (fun p : Euclid3 × Euclid3 ↦
        crossVec3C (ofRealVec3 (biotSavartKernel (p.1 - p.2))) (ζ p.2))
      ((volume.restrict (ball (0 : Euclid3) M)).prod volume) := by
  let μx : Measure Euclid3 := volume.restrict (ball (0 : Euclid3) M)
  have hC : 0 ≤ biotSavartConst := biotSavartConst_nonneg_fd
  have hζ_m : AEStronglyMeasurable (fun p : Euclid3 × Euclid3 ↦ ζ p.2) (μx.prod volume) :=
    hζ_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hmeas := aestronglyMeasurable_bsVort_kernel continuous_fst continuous_snd hζ_m
  refine ⟨hmeas, ?_⟩
  let M' : ℝ := max (2 * M) R_ζ
  have hM' : 0 < M' := lt_of_lt_of_le hRζ (le_max_right _ _)
  have hM'_2M : 2 * M ≤ M' := le_max_left _ _
  have hM'_Rζ : R_ζ ≤ M' := le_max_right _ _
  rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm]
  have hsplit : ∫⁻ y : Euclid3,
      (∫⁻ x, ‖crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)‖ₑ ∂μx) =
      (∫⁻ y in ball (0 : Euclid3) M',
        (∫⁻ x, ‖crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)‖ₑ ∂μx)) +
      (∫⁻ y in (ball (0 : Euclid3) M')ᶜ,
        (∫⁻ x, ‖crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)‖ₑ ∂μx)) :=
    (lintegral_add_compl _ measurableSet_ball).symm
  rw [hsplit]
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · -- Near region `y ∈ ball 0 M'`.
    have hnear : ∫⁻ y in ball (0 : Euclid3) M',
          (∫⁻ x, ‖crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)‖ₑ ∂μx) ≤
        ENNReal.ofReal (2 * biotSavartConst *
            (8 * volume.real (ball (0 : Euclid3) 1) * (M + M'))) *
          ∫⁻ y in ball (0 : Euclid3) M', ‖ζ y‖ₑ := by
      calc ∫⁻ y in ball (0 : Euclid3) M',
            (∫⁻ x, ‖crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)‖ₑ ∂μx)
          ≤ ∫⁻ y in ball (0 : Euclid3) M',
              ENNReal.ofReal (2 * biotSavartConst *
                (8 * volume.real (ball (0 : Euclid3) 1) * (M + M'))) * ‖ζ y‖ₑ := by
            refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun y hy ↦ ?_)
            have hyM' : ‖y‖ ≤ M' := (mem_ball_zero_iff.1 hy).le
            have hpt : ∀ x : Euclid3,
                ‖crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)‖ₑ ≤
                  (ENNReal.ofReal (2 * biotSavartConst) * ‖ζ y‖ₑ) *
                    ENNReal.ofReal (‖x - y‖ ^ (-2 : ℤ)) := fun x ↦ by
              rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              calc ‖crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)‖
                  ≤ 2 * ‖ofRealVec3 (biotSavartKernel (x - y))‖ * ‖ζ y‖ :=
                    norm_crossVec3C_le _ _
                _ = 2 * ‖biotSavartKernel (x - y)‖ * ‖ζ y‖ := by rw [norm_ofRealVec3]
                _ ≤ 2 * (biotSavartConst * ‖x - y‖ ^ (-2 : ℤ)) * ‖ζ y‖ := by
                    gcongr; exact norm_biotSavartKernel_le _
                _ = 2 * biotSavartConst * ‖ζ y‖ * ‖x - y‖ ^ (-2 : ℤ) := by ring
            have hmeas_x : AEMeasurable
                (fun x : Euclid3 ↦ ENNReal.ofReal (‖x - y‖ ^ (-2 : ℤ))) μx :=
              (ENNReal.continuous_ofReal.measurable.comp
                ((continuous_id.sub continuous_const).norm.measurable.pow_const (-2 : ℤ)))
                |>.aemeasurable
            calc ∫⁻ x, ‖crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)‖ₑ ∂μx
                ≤ ∫⁻ x, (ENNReal.ofReal (2 * biotSavartConst) * ‖ζ y‖ₑ) *
                    ENNReal.ofReal (‖x - y‖ ^ (-2 : ℤ)) ∂μx := lintegral_mono hpt
              _ = (ENNReal.ofReal (2 * biotSavartConst) * ‖ζ y‖ₑ) *
                    ∫⁻ x in ball (0 : Euclid3) M, ENNReal.ofReal (‖x - y‖ ^ (-2 : ℤ)) :=
                  lintegral_const_mul'' _ hmeas_x
              _ ≤ (ENNReal.ofReal (2 * biotSavartConst) * ‖ζ y‖ₑ) *
                    ENNReal.ofReal (8 * volume.real (ball (0 : Euclid3) 1) * (M + M')) :=
                  mul_le_mul' le_rfl (lintegral_inv_norm_sq_sub_ball_le hM hM' hyM')
              _ = ENNReal.ofReal (2 * biotSavartConst *
                    (8 * volume.real (ball (0 : Euclid3) 1) * (M + M'))) * ‖ζ y‖ₑ := by
                  rw [mul_assoc, mul_comm ‖ζ y‖ₑ, ← mul_assoc,
                    ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (2 * biotSavartConst *
              (8 * volume.real (ball (0 : Euclid3) 1) * (M + M'))) *
            ∫⁻ y in ball (0 : Euclid3) M', ‖ζ y‖ₑ :=
            lintegral_const_mul'' _ (hζ_loc M' hM').aestronglyMeasurable.eNorm
    exact hnear.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hζ_loc M' hM').2)
  · -- Far region `y ∈ (ball 0 M')ᶜ`.
    obtain ⟨h4_int, _⟩ := integrableOn_inv_norm_pow4_compl hM'
    have hfar : ∫⁻ y in (ball (0 : Euclid3) M')ᶜ,
          (∫⁻ x, ‖crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)‖ₑ ∂μx) ≤
        (ENNReal.ofReal (8 * biotSavartConst * C_ζ) * volume (ball (0 : Euclid3) M)) *
          ∫⁻ y in (ball (0 : Euclid3) M')ᶜ, ENNReal.ofReal (‖y‖ ^ (-4 : ℤ)) := by
      calc ∫⁻ y in (ball (0 : Euclid3) M')ᶜ,
            (∫⁻ x, ‖crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)‖ₑ ∂μx)
          ≤ ∫⁻ y in (ball (0 : Euclid3) M')ᶜ,
              (ENNReal.ofReal (8 * biotSavartConst * C_ζ) * volume (ball (0 : Euclid3) M)) *
                ENNReal.ofReal (‖y‖ ^ (-4 : ℤ)) := by
            refine setLIntegral_mono_ae' measurableSet_ball.compl (ae_of_all _ fun y hy ↦ ?_)
            have hyM' : M' ≤ ‖y‖ := by simpa [mem_compl_iff, mem_ball_zero_iff] using hy
            have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hM' hyM'
            have hpt : ∀ x ∈ ball (0 : Euclid3) M,
                ‖crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)‖ₑ ≤
                  ENNReal.ofReal (8 * biotSavartConst * C_ζ * ‖y‖ ^ (-4 : ℤ)) := by
              intro x hx
              have hxM : ‖x‖ < M := mem_ball_zero_iff.1 hx
              have hxy_ge : ‖y‖ / 2 ≤ ‖x - y‖ := by
                have htr : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
                  rw [norm_sub_rev]; exact norm_sub_norm_le y x
                linarith
              have hinv_le : ‖x - y‖ ^ (-2 : ℤ) ≤ 4 * ‖y‖ ^ (-2 : ℤ) := by
                rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
                have hsq : (‖y‖ / 2) ^ 2 ≤ ‖x - y‖ ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hxy_ge 2
                have h1 : (‖x - y‖ ^ 2)⁻¹ ≤ ((‖y‖ / 2) ^ 2)⁻¹ :=
                  inv_anti₀ (by positivity) hsq
                calc (‖x - y‖ ^ 2)⁻¹ ≤ ((‖y‖ / 2) ^ 2)⁻¹ := h1
                  _ = 4 * (‖y‖ ^ 2)⁻¹ := by field_simp [hy_pos.ne']; ring
              rw [← ofReal_norm]
              refine ENNReal.ofReal_le_ofReal ?_
              calc ‖crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)‖
                  ≤ 2 * ‖ofRealVec3 (biotSavartKernel (x - y))‖ * ‖ζ y‖ :=
                    norm_crossVec3C_le _ _
                _ = 2 * ‖biotSavartKernel (x - y)‖ * ‖ζ y‖ := by rw [norm_ofRealVec3]
                _ ≤ 2 * (biotSavartConst * (4 * ‖y‖ ^ (-2 : ℤ))) *
                      (C_ζ * ‖y‖ ^ (-2 : ℤ)) := by
                    have h1 : ‖biotSavartKernel (x - y)‖ ≤
                        biotSavartConst * (4 * ‖y‖ ^ (-2 : ℤ)) :=
                      (norm_biotSavartKernel_le _).trans (mul_le_mul_of_nonneg_left hinv_le hC)
                    have h2 : ‖ζ y‖ ≤ C_ζ * ‖y‖ ^ (-2 : ℤ) :=
                      hζ_dec y (hM'_Rζ.trans hyM')
                    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
                      (norm_nonneg _) (by positivity)
                _ = 8 * biotSavartConst * C_ζ * ‖y‖ ^ (-4 : ℤ) := by
                    have hpow :
                        ‖y‖ ^ (-2 : ℤ) * ‖y‖ ^ (-2 : ℤ) = ‖y‖ ^ (-4 : ℤ) := by
                      rw [← zpow_add₀ hy_pos.ne']; norm_num
                    calc 2 * (biotSavartConst * (4 * ‖y‖ ^ (-2 : ℤ))) *
                          (C_ζ * ‖y‖ ^ (-2 : ℤ))
                        = 8 * biotSavartConst * C_ζ *
                            (‖y‖ ^ (-2 : ℤ) * ‖y‖ ^ (-2 : ℤ)) := by ring
                      _ = 8 * biotSavartConst * C_ζ * ‖y‖ ^ (-4 : ℤ) := by rw [hpow]
            calc ∫⁻ x in ball (0 : Euclid3) M,
                  ‖crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)‖ₑ
                ≤ ∫⁻ _x in ball (0 : Euclid3) M,
                    ENNReal.ofReal (8 * biotSavartConst * C_ζ * ‖y‖ ^ (-4 : ℤ)) :=
                  setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ hpt)
              _ = ENNReal.ofReal (8 * biotSavartConst * C_ζ * ‖y‖ ^ (-4 : ℤ)) *
                    volume (ball (0 : Euclid3) M) := setLIntegral_const _ _
              _ = (ENNReal.ofReal (8 * biotSavartConst * C_ζ) * volume (ball (0 : Euclid3) M)) *
                    ENNReal.ofReal (‖y‖ ^ (-4 : ℤ)) := by
                  rw [ENNReal.ofReal_mul (by positivity), mul_assoc,
                    mul_comm (ENNReal.ofReal (‖y‖ ^ (-4 : ℤ))), ← mul_assoc]
        _ = (ENNReal.ofReal (8 * biotSavartConst * C_ζ) * volume (ball (0 : Euclid3) M)) *
              ∫⁻ y in (ball (0 : Euclid3) M')ᶜ, ENNReal.ofReal (‖y‖ ^ (-4 : ℤ)) :=
            lintegral_const_mul'' _ (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
              h4_int.aestronglyMeasurable.aemeasurable)
    have h4_lt : ∫⁻ y in (ball (0 : Euclid3) M')ᶜ,
        ENNReal.ofReal (‖y‖ ^ (-4 : ℤ)) < (∞ : ℝ≥0∞) := by
      rw [← ofReal_integral_eq_lintegral_ofReal h4_int (ae_of_all _ fun _ ↦ by positivity)]
      exact ENNReal.ofReal_lt_top
    exact hfar.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top) h4_lt)

lemma biotSavartField_far_decay {R₂ C_ζ : ℝ} (hR₂ : 0 < R₂) (hCζ : 0 ≤ C_ζ)
    {d : Euclid3 → ℂ} {ζ : Euclid3 → Vec3C}
    (hd : Integrable d volume) (hd_supp : ∀ y : Euclid3, R₂ < ‖y‖ → d y = 0)
    (hζ_loc : ∀ R : ℝ, 0 < R → IntegrableOn ζ (ball (0 : Euclid3) R) volume)
    (hζ_meas : AEStronglyMeasurable ζ volume)
    (hζ_dec : ∀ y : Euclid3, R₂ ≤ ‖y‖ → ‖ζ y‖ ≤ C_ζ * ‖y‖ ^ (-2 : ℤ)) :
    ∃ C_BS : ℝ, 0 < C_BS ∧ ∀ x : Euclid3, 2 * R₂ ≤ ‖x‖ →
      ‖biotSavartField d ζ x‖ ≤ C_BS * ‖x‖⁻¹ := by
  have hC : 0 ≤ biotSavartConst := biotSavartConst_nonneg_fd
  let I₄ : ℝ := ∫ w in (ball (0 : Euclid3) 1)ᶜ, ‖w‖ ^ (-4 : ℤ)
  have hI₄ : 0 ≤ I₄ := integral_nonneg fun _ ↦ by positivity
  let J_d : ℝ := ∫ y : Euclid3, ‖d y‖
  let J_ζ : ℝ := ∫ y in ball (0 : Euclid3) R₂, ‖ζ y‖
  let V₁ : ℝ := volume.real (ball (0 : Euclid3) 1)
  have hJd : 0 ≤ J_d := integral_nonneg fun _ ↦ norm_nonneg _
  have hJζ : 0 ≤ J_ζ := integral_nonneg fun _ ↦ norm_nonneg _
  have hV₁ : 0 ≤ V₁ := ENNReal.toReal_nonneg
  let C_BS : ℝ :=
    (2 * biotSavartConst * J_d / R₂) +
      (4 * biotSavartConst * J_ζ / R₂ + 224 * biotSavartConst * C_ζ * V₁ +
        4 * biotSavartConst * C_ζ * I₄) + 1
  refine ⟨C_BS, by dsimp only [C_BS]; positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := by linarith
  have hinv_sq_le : ‖x‖ ^ (-2 : ℤ) ≤ (2 * R₂)⁻¹ * ‖x‖⁻¹ := by
    rw [zpow_neg, zpow_ofNat, sq, mul_inv]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hx) (by positivity)
  -- Part A: Divergence term `‖∫ y, d y • ofRealVec3 (biotSavartKernel (x - y))‖`.
  have hdiv_le : ‖∫ y : Euclid3, d y • ofRealVec3 (biotSavartKernel (x - y))‖ ≤
      (2 * biotSavartConst * J_d / R₂) * ‖x‖⁻¹ := by
    have hpt : ∀ y : Euclid3,
        ‖d y • ofRealVec3 (biotSavartKernel (x - y))‖ ≤
          (4 * biotSavartConst * ‖x‖ ^ (-2 : ℤ)) * ‖d y‖ := fun y ↦ by
      by_cases hy : R₂ < ‖y‖
      · simp [hd_supp y hy]
      · push Not at hy
        have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by
          have h1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
          linarith
        have hinv : ‖x - y‖ ^ (-2 : ℤ) ≤ 4 * ‖x‖ ^ (-2 : ℤ) := by
          rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
          have h1 : (‖x - y‖ ^ 2)⁻¹ ≤ ((‖x‖ / 2) ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hxy 2)
          calc (‖x - y‖ ^ 2)⁻¹ ≤ ((‖x‖ / 2) ^ 2)⁻¹ := h1
            _ = 4 * (‖x‖ ^ 2)⁻¹ := by field_simp [hx_pos.ne']; ring
        rw [norm_smul, norm_ofRealVec3]
        calc ‖d y‖ * ‖biotSavartKernel (x - y)‖
            ≤ ‖d y‖ * (biotSavartConst * (4 * ‖x‖ ^ (-2 : ℤ))) :=
              mul_le_mul_of_nonneg_left
                ((norm_biotSavartKernel_le _).trans (mul_le_mul_of_nonneg_left hinv hC))
                (norm_nonneg _)
          _ = (4 * biotSavartConst * ‖x‖ ^ (-2 : ℤ)) * ‖d y‖ := by ring
    have hint_d : Integrable (fun y : Euclid3 ↦ d y • ofRealVec3 (biotSavartKernel (x - y)))
        volume :=
      (hd.norm.const_mul (4 * biotSavartConst * ‖x‖ ^ (-2 : ℤ))).mono'
        (aestronglyMeasurable_bsDiv_kernel continuous_const continuous_id hd.aestronglyMeasurable)
        (ae_of_all _ hpt)
    calc ‖∫ y : Euclid3, d y • ofRealVec3 (biotSavartKernel (x - y))‖
        ≤ ∫ y : Euclid3, ‖d y • ofRealVec3 (biotSavartKernel (x - y))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : Euclid3, (4 * biotSavartConst * ‖x‖ ^ (-2 : ℤ)) * ‖d y‖ :=
          integral_mono hint_d.norm (hd.norm.const_mul _) hpt
      _ = 4 * biotSavartConst * ‖x‖ ^ (-2 : ℤ) * J_d := integral_const_mul _ _
      _ ≤ 4 * biotSavartConst * ((2 * R₂)⁻¹ * ‖x‖⁻¹) * J_d := by gcongr
      _ = (2 * biotSavartConst * J_d / R₂) * ‖x‖⁻¹ := by field_simp [hR₂.ne']; ring
  -- Part B: Vorticity term.
  have hvort_le : ‖∫ y : Euclid3,
        crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)‖ ≤
      (4 * biotSavartConst * J_ζ / R₂ + 224 * biotSavartConst * C_ζ * V₁ +
        4 * biotSavartConst * C_ζ * I₄) * ‖x‖⁻¹ := by
    let g : Euclid3 → Vec3C :=
      fun y ↦ crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)
    have hg_meas : AEStronglyMeasurable g volume :=
      aestronglyMeasurable_bsVort_kernel continuous_const continuous_id hζ_meas
    let S₁ : Set Euclid3 := ball (0 : Euclid3) R₂
    let S₂ : Set Euclid3 := ball (0 : Euclid3) (‖x‖ / 2) \ ball (0 : Euclid3) R₂
    let S₃ : Set Euclid3 := ball (0 : Euclid3) (2 * ‖x‖) \ ball (0 : Euclid3) (‖x‖ / 2)
    let S₄ : Set Euclid3 := (ball (0 : Euclid3) (2 * ‖x‖))ᶜ
    have hcov : (Set.univ : Set Euclid3) ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
      intro y _
      by_cases h1 : ‖y‖ < R₂
      · exact Or.inl (Or.inl (Or.inl (mem_ball_zero_iff.2 h1)))
      · by_cases h2 : ‖y‖ < ‖x‖ / 2
        · exact Or.inl (Or.inl (Or.inr ⟨mem_ball_zero_iff.2 h2,
            by simpa [mem_ball_zero_iff] using h1⟩))
        · by_cases h3 : ‖y‖ < 2 * ‖x‖
          · exact Or.inl (Or.inr ⟨mem_ball_zero_iff.2 h3,
              by simpa [mem_ball_zero_iff] using h2⟩)
          · exact Or.inr (by simpa [S₄, mem_compl_iff, mem_ball_zero_iff] using h3)
    -- Bound on `S₁ = ball 0 R₂`.
    have hS₁ : ∫⁻ y in S₁, ‖g y‖ₑ ≤
        ENNReal.ofReal ((4 * biotSavartConst * J_ζ / R₂) * ‖x‖⁻¹) := by
      have hpt : ∀ y ∈ S₁, ‖g y‖ₑ ≤
          ENNReal.ofReal (8 * biotSavartConst * ‖x‖ ^ (-2 : ℤ)) * ‖ζ y‖ₑ := by
        intro y hy
        have hyR₂ : ‖y‖ < R₂ := mem_ball_zero_iff.1 hy
        have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by
          have h1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
          linarith
        have hinv : ‖x - y‖ ^ (-2 : ℤ) ≤ 4 * ‖x‖ ^ (-2 : ℤ) := by
          rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
          have h1 : (‖x - y‖ ^ 2)⁻¹ ≤ ((‖x‖ / 2) ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hxy 2)
          calc (‖x - y‖ ^ 2)⁻¹ ≤ ((‖x‖ / 2) ^ 2)⁻¹ := h1
            _ = 4 * (‖x‖ ^ 2)⁻¹ := by field_simp [hx_pos.ne']; ring
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖g y‖ ≤ 2 * ‖ofRealVec3 (biotSavartKernel (x - y))‖ * ‖ζ y‖ :=
              norm_crossVec3C_le _ _
          _ = 2 * ‖biotSavartKernel (x - y)‖ * ‖ζ y‖ := by rw [norm_ofRealVec3]
          _ ≤ 2 * (biotSavartConst * (4 * ‖x‖ ^ (-2 : ℤ))) * ‖ζ y‖ := by
              gcongr; exact (norm_biotSavartKernel_le _).trans
                (mul_le_mul_of_nonneg_left hinv hC)
          _ = 8 * biotSavartConst * ‖x‖ ^ (-2 : ℤ) * ‖ζ y‖ := by ring
      calc ∫⁻ y in S₁, ‖g y‖ₑ
          ≤ ∫⁻ y in S₁,
              ENNReal.ofReal (8 * biotSavartConst * ‖x‖ ^ (-2 : ℤ)) * ‖ζ y‖ₑ :=
            setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ hpt)
        _ = ENNReal.ofReal (8 * biotSavartConst * ‖x‖ ^ (-2 : ℤ)) *
              ∫⁻ y in S₁, ‖ζ y‖ₑ :=
            lintegral_const_mul'' _ (hζ_loc R₂ hR₂).aestronglyMeasurable.eNorm
        _ = ENNReal.ofReal (8 * biotSavartConst * ‖x‖ ^ (-2 : ℤ) * J_ζ) := by
            rw [← ofReal_integral_norm_eq_lintegral_eNorm (hζ_loc R₂ hR₂),
              ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal ((4 * biotSavartConst * J_ζ / R₂) * ‖x‖⁻¹) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc 8 * biotSavartConst * ‖x‖ ^ (-2 : ℤ) * J_ζ
                ≤ 8 * biotSavartConst * ((2 * R₂)⁻¹ * ‖x‖⁻¹) * J_ζ := by gcongr
              _ = (4 * biotSavartConst * J_ζ / R₂) * ‖x‖⁻¹ := by
                field_simp [hR₂.ne']; ring
    -- Bound on `S₂ = ball 0 (‖x‖ / 2) \ ball 0 R₂`.
    have hS₂ : ∫⁻ y in S₂, ‖g y‖ₑ ≤
        ENNReal.ofReal ((32 * biotSavartConst * C_ζ * V₁) * ‖x‖⁻¹) := by
      obtain ⟨hsq_int, hsq_le⟩ := integrableOn_inv_norm_sq_ball (half_pos hx_pos)
      have hpt : ∀ y ∈ S₂, ‖g y‖ₑ ≤
          ENNReal.ofReal (8 * biotSavartConst * C_ζ * ‖x‖ ^ (-2 : ℤ)) *
            ENNReal.ofReal (‖y‖ ^ (-2 : ℤ)) := fun y hy ↦ by
        have hy_lt : ‖y‖ < ‖x‖ / 2 := mem_ball_zero_iff.1 hy.1
        have hy_ge : R₂ ≤ ‖y‖ := by simpa [mem_ball_zero_iff] using hy.2
        have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by
          have h1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
          linarith
        have hinv : ‖x - y‖ ^ (-2 : ℤ) ≤ 4 * ‖x‖ ^ (-2 : ℤ) := by
          rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
          have h1 : (‖x - y‖ ^ 2)⁻¹ ≤ ((‖x‖ / 2) ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hxy 2)
          calc (‖x - y‖ ^ 2)⁻¹ ≤ ((‖x‖ / 2) ^ 2)⁻¹ := h1
            _ = 4 * (‖x‖ ^ 2)⁻¹ := by field_simp [hx_pos.ne']; ring
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖g y‖ ≤ 2 * ‖ofRealVec3 (biotSavartKernel (x - y))‖ * ‖ζ y‖ :=
              norm_crossVec3C_le _ _
          _ = 2 * ‖biotSavartKernel (x - y)‖ * ‖ζ y‖ := by rw [norm_ofRealVec3]
          _ ≤ 2 * (biotSavartConst * (4 * ‖x‖ ^ (-2 : ℤ))) *
                (C_ζ * ‖y‖ ^ (-2 : ℤ)) := by
              have h1 : ‖biotSavartKernel (x - y)‖ ≤
                  biotSavartConst * (4 * ‖x‖ ^ (-2 : ℤ)) :=
                (norm_biotSavartKernel_le _).trans (mul_le_mul_of_nonneg_left hinv hC)
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) (hζ_dec y hy_ge)
                (norm_nonneg _) (by positivity)
          _ = 8 * biotSavartConst * C_ζ * ‖x‖ ^ (-2 : ℤ) * ‖y‖ ^ (-2 : ℤ) := by ring
      have hmeas_y : AEMeasurable (fun y : Euclid3 ↦ ENNReal.ofReal (‖y‖ ^ (-2 : ℤ)))
          (volume.restrict S₂) :=
        (ENNReal.continuous_ofReal.measurable.comp
          (continuous_norm.measurable.pow_const (-2 : ℤ))).aemeasurable
      calc ∫⁻ y in S₂, ‖g y‖ₑ
          ≤ ∫⁻ y in S₂, ENNReal.ofReal (8 * biotSavartConst * C_ζ * ‖x‖ ^ (-2 : ℤ)) *
              ENNReal.ofReal (‖y‖ ^ (-2 : ℤ)) :=
            setLIntegral_mono_ae' (measurableSet_ball.diff measurableSet_ball) (ae_of_all _ hpt)
        _ = ENNReal.ofReal (8 * biotSavartConst * C_ζ * ‖x‖ ^ (-2 : ℤ)) *
              ∫⁻ y in S₂, ENNReal.ofReal (‖y‖ ^ (-2 : ℤ)) :=
            lintegral_const_mul'' _ hmeas_y
        _ ≤ ENNReal.ofReal (8 * biotSavartConst * C_ζ * ‖x‖ ^ (-2 : ℤ)) *
              ∫⁻ y in ball (0 : Euclid3) (‖x‖ / 2), ENNReal.ofReal (‖y‖ ^ (-2 : ℤ)) :=
            mul_le_mul' le_rfl (lintegral_mono_set Set.sdiff_subset)
        _ = ENNReal.ofReal (8 * biotSavartConst * C_ζ * ‖x‖ ^ (-2 : ℤ)) *
              ENNReal.ofReal (∫ y in ball (0 : Euclid3) (‖x‖ / 2), ‖y‖ ^ (-2 : ℤ)) := by
            rw [ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ by positivity)]
        _ ≤ ENNReal.ofReal (8 * biotSavartConst * C_ζ * ‖x‖ ^ (-2 : ℤ)) *
              ENNReal.ofReal (8 * V₁ * (‖x‖ / 2)) :=
            mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hsq_le)
        _ = ENNReal.ofReal ((32 * biotSavartConst * C_ζ * V₁) * ‖x‖⁻¹) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [zpow_neg, zpow_ofNat]
            field_simp [hx_pos.ne']; ring
    -- Bound on `S₃ = ball 0 (2 * ‖x‖) \ ball 0 (‖x‖ / 2)`.
    have hS₃ : ∫⁻ y in S₃, ‖g y‖ₑ ≤
        ENNReal.ofReal ((192 * biotSavartConst * C_ζ * V₁) * ‖x‖⁻¹) := by
      have hpt : ∀ y ∈ S₃, ‖g y‖ₑ ≤
          ENNReal.ofReal (8 * biotSavartConst * C_ζ * ‖x‖ ^ (-2 : ℤ)) *
            ENNReal.ofReal (‖y - x‖ ^ (-2 : ℤ)) := fun y hy ↦ by
        have hy_ge : ‖x‖ / 2 ≤ ‖y‖ := by simpa [mem_ball_zero_iff] using hy.2
        have hinv : ‖y‖ ^ (-2 : ℤ) ≤ 4 * ‖x‖ ^ (-2 : ℤ) := by
          rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
          have h1 : (‖y‖ ^ 2)⁻¹ ≤ ((‖x‖ / 2) ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hy_ge 2)
          calc (‖y‖ ^ 2)⁻¹ ≤ ((‖x‖ / 2) ^ 2)⁻¹ := h1
            _ = 4 * (‖x‖ ^ 2)⁻¹ := by field_simp [hx_pos.ne']; ring
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖g y‖ ≤ 2 * ‖ofRealVec3 (biotSavartKernel (x - y))‖ * ‖ζ y‖ :=
              norm_crossVec3C_le _ _
          _ = 2 * ‖biotSavartKernel (x - y)‖ * ‖ζ y‖ := by rw [norm_ofRealVec3]
          _ ≤ 2 * (biotSavartConst * ‖y - x‖ ^ (-2 : ℤ)) *
                (C_ζ * (4 * ‖x‖ ^ (-2 : ℤ))) := by
              have h1 : ‖biotSavartKernel (x - y)‖ ≤
                  biotSavartConst * ‖y - x‖ ^ (-2 : ℤ) := by
                rw [norm_sub_rev]; exact norm_biotSavartKernel_le (x - y)
              have h2 : ‖ζ y‖ ≤ C_ζ * (4 * ‖x‖ ^ (-2 : ℤ)) :=
                (hζ_dec y (by linarith)).trans (mul_le_mul_of_nonneg_left hinv hCζ)
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
                (norm_nonneg _) (by positivity)
          _ = 8 * biotSavartConst * C_ζ * ‖x‖ ^ (-2 : ℤ) *
                ‖y - x‖ ^ (-2 : ℤ) := by ring
      have hmeas_y : AEMeasurable (fun y : Euclid3 ↦ ENNReal.ofReal (‖y - x‖ ^ (-2 : ℤ)))
          (volume.restrict S₃) :=
        (ENNReal.continuous_ofReal.measurable.comp
          ((continuous_id.sub continuous_const).norm.measurable.pow_const (-2 : ℤ))).aemeasurable
      calc ∫⁻ y in S₃, ‖g y‖ₑ
          ≤ ∫⁻ y in S₃, ENNReal.ofReal (8 * biotSavartConst * C_ζ * ‖x‖ ^ (-2 : ℤ)) *
              ENNReal.ofReal (‖y - x‖ ^ (-2 : ℤ)) :=
            setLIntegral_mono_ae' (measurableSet_ball.diff measurableSet_ball) (ae_of_all _ hpt)
        _ = ENNReal.ofReal (8 * biotSavartConst * C_ζ * ‖x‖ ^ (-2 : ℤ)) *
              ∫⁻ y in S₃, ENNReal.ofReal (‖y - x‖ ^ (-2 : ℤ)) :=
            lintegral_const_mul'' _ hmeas_y
        _ ≤ ENNReal.ofReal (8 * biotSavartConst * C_ζ * ‖x‖ ^ (-2 : ℤ)) *
              ∫⁻ y in ball (0 : Euclid3) (2 * ‖x‖),
                ENNReal.ofReal (‖y - x‖ ^ (-2 : ℤ)) :=
            mul_le_mul' le_rfl (lintegral_mono_set Set.sdiff_subset)
        _ ≤ ENNReal.ofReal (8 * biotSavartConst * C_ζ * ‖x‖ ^ (-2 : ℤ)) *
              ENNReal.ofReal (8 * V₁ * (2 * ‖x‖ + ‖x‖)) :=
            mul_le_mul' le_rfl (lintegral_inv_norm_sq_sub_ball_le (by positivity) hx_pos le_rfl)
        _ = ENNReal.ofReal ((192 * biotSavartConst * C_ζ * V₁) * ‖x‖⁻¹) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [zpow_neg, zpow_ofNat]
            field_simp [hx_pos.ne']; ring
    -- Bound on `S₄ = (ball 0 (2 * ‖x‖))ᶜ`.
    have hS₄ : ∫⁻ y in S₄, ‖g y‖ₑ ≤
        ENNReal.ofReal ((4 * biotSavartConst * C_ζ * I₄) * ‖x‖⁻¹) := by
      obtain ⟨h4_int, h4_eq⟩ :=
        integrableOn_inv_norm_pow4_compl (by positivity : 0 < 2 * ‖x‖)
      have hpt : ∀ y ∈ S₄, ‖g y‖ₑ ≤
          ENNReal.ofReal (8 * biotSavartConst * C_ζ) * ENNReal.ofReal (‖y‖ ^ (-4 : ℤ)) := by
        intro y hy
        have hy_ge : 2 * ‖x‖ ≤ ‖y‖ := by
          simpa [S₄, mem_compl_iff, mem_ball_zero_iff] using hy
        have hy_pos : 0 < ‖y‖ := by linarith
        have hxy : ‖y‖ / 2 ≤ ‖x - y‖ := by
          have h1 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
            rw [norm_sub_rev]; exact norm_sub_norm_le y x
          linarith
        have hinv : ‖x - y‖ ^ (-2 : ℤ) ≤ 4 * ‖y‖ ^ (-2 : ℤ) := by
          rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
          have h1 : (‖x - y‖ ^ 2)⁻¹ ≤ ((‖y‖ / 2) ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hxy 2)
          calc (‖x - y‖ ^ 2)⁻¹ ≤ ((‖y‖ / 2) ^ 2)⁻¹ := h1
            _ = 4 * (‖y‖ ^ 2)⁻¹ := by field_simp [hy_pos.ne']; ring
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖g y‖ ≤ 2 * ‖ofRealVec3 (biotSavartKernel (x - y))‖ * ‖ζ y‖ :=
              norm_crossVec3C_le _ _
          _ = 2 * ‖biotSavartKernel (x - y)‖ * ‖ζ y‖ := by rw [norm_ofRealVec3]
          _ ≤ 2 * (biotSavartConst * (4 * ‖y‖ ^ (-2 : ℤ))) *
                (C_ζ * ‖y‖ ^ (-2 : ℤ)) := by
              have h1 : ‖biotSavartKernel (x - y)‖ ≤
                  biotSavartConst * (4 * ‖y‖ ^ (-2 : ℤ)) :=
                (norm_biotSavartKernel_le _).trans (mul_le_mul_of_nonneg_left hinv hC)
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num))
                (hζ_dec y (by linarith)) (norm_nonneg _) (by positivity)
          _ = 8 * biotSavartConst * C_ζ * ‖y‖ ^ (-4 : ℤ) := by
              have hpow : ‖y‖ ^ (-2 : ℤ) * ‖y‖ ^ (-2 : ℤ) = ‖y‖ ^ (-4 : ℤ) := by
                rw [← zpow_add₀ hy_pos.ne']; norm_num
              calc 2 * (biotSavartConst * (4 * ‖y‖ ^ (-2 : ℤ))) *
                    (C_ζ * ‖y‖ ^ (-2 : ℤ))
                  = 8 * biotSavartConst * C_ζ *
                      (‖y‖ ^ (-2 : ℤ) * ‖y‖ ^ (-2 : ℤ)) := by ring
                _ = 8 * biotSavartConst * C_ζ * ‖y‖ ^ (-4 : ℤ) := by rw [hpow]
      calc ∫⁻ y in S₄, ‖g y‖ₑ
          ≤ ∫⁻ y in S₄, ENNReal.ofReal (8 * biotSavartConst * C_ζ) *
              ENNReal.ofReal (‖y‖ ^ (-4 : ℤ)) :=
            setLIntegral_mono_ae' measurableSet_ball.compl (ae_of_all _ hpt)
        _ = ENNReal.ofReal (8 * biotSavartConst * C_ζ) *
              ∫⁻ y in S₄, ENNReal.ofReal (‖y‖ ^ (-4 : ℤ)) :=
            lintegral_const_mul'' _ (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
              h4_int.aestronglyMeasurable.aemeasurable)
        _ = ENNReal.ofReal (8 * biotSavartConst * C_ζ) *
              ENNReal.ofReal (I₄ * (2 * ‖x‖)⁻¹) := by
            rw [← ofReal_integral_eq_lintegral_ofReal h4_int
                (ae_of_all _ fun _ ↦ by positivity),
              h4_eq]
        _ = ENNReal.ofReal ((4 * biotSavartConst * C_ζ * I₄) * ‖x‖⁻¹) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [hx_pos.ne']; ring
    -- Combine the 4 regions to get `∫⁻ y, ‖g y‖ₑ ≤ ENNReal.ofReal (...)`.
    have htotal : ∫⁻ y : Euclid3, ‖g y‖ₑ ≤
        ENNReal.ofReal ((4 * biotSavartConst * J_ζ / R₂ +
          224 * biotSavartConst * C_ζ * V₁ +
          4 * biotSavartConst * C_ζ * I₄) * ‖x‖⁻¹) := by
      have hsub : ∫⁻ y : Euclid3, ‖g y‖ₑ ≤
          (∫⁻ y in S₁, ‖g y‖ₑ) + (∫⁻ y in S₂, ‖g y‖ₑ) +
            (∫⁻ y in S₃, ‖g y‖ₑ) + (∫⁻ y in S₄, ‖g y‖ₑ) := by
        calc ∫⁻ y : Euclid3, ‖g y‖ₑ
            = ∫⁻ y in (Set.univ : Set Euclid3), ‖g y‖ₑ := by rw [Measure.restrict_univ]
          _ ≤ ∫⁻ y in S₁ ∪ S₂ ∪ S₃ ∪ S₄, ‖g y‖ₑ := lintegral_mono_set hcov
          _ ≤ (∫⁻ y in S₁ ∪ S₂ ∪ S₃, ‖g y‖ₑ) +
                ∫⁻ y in S₄, ‖g y‖ₑ :=
              lintegral_union_le _ _ _
          _ ≤ ((∫⁻ y in S₁ ∪ S₂, ‖g y‖ₑ) + ∫⁻ y in S₃, ‖g y‖ₑ) +
                ∫⁻ y in S₄, ‖g y‖ₑ :=
              add_le_add (lintegral_union_le _ _ _) le_rfl
          _ ≤ (∫⁻ y in S₁, ‖g y‖ₑ) + (∫⁻ y in S₂, ‖g y‖ₑ) +
                (∫⁻ y in S₃, ‖g y‖ₑ) + (∫⁻ y in S₄, ‖g y‖ₑ) :=
              add_le_add (add_le_add (lintegral_union_le _ _ _) le_rfl) le_rfl
      calc ∫⁻ y : Euclid3, ‖g y‖ₑ
          ≤ ENNReal.ofReal ((4 * biotSavartConst * J_ζ / R₂) * ‖x‖⁻¹) +
              ENNReal.ofReal ((32 * biotSavartConst * C_ζ * V₁) * ‖x‖⁻¹) +
              ENNReal.ofReal ((192 * biotSavartConst * C_ζ * V₁) * ‖x‖⁻¹) +
              ENNReal.ofReal ((4 * biotSavartConst * C_ζ * I₄) * ‖x‖⁻¹) :=
            hsub.trans (add_le_add (add_le_add (add_le_add hS₁ hS₂) hS₃) hS₄)
        _ = ENNReal.ofReal ((4 * biotSavartConst * J_ζ / R₂ +
              224 * biotSavartConst * C_ζ * V₁ +
          4 * biotSavartConst * C_ζ * I₄) * ‖x‖⁻¹) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hg_int : Integrable g volume := ⟨hg_meas, htotal.trans_lt ENNReal.ofReal_lt_top⟩
    have hnorm_le : ∫ y : Euclid3, ‖g y‖ ≤
        (4 * biotSavartConst * J_ζ / R₂ + 224 * biotSavartConst * C_ζ * V₁ +
          4 * biotSavartConst * C_ζ * I₄) * ‖x‖⁻¹ := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hg_int,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
        ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    exact (norm_integral_le_integral_norm g).trans hnorm_le
  -- Combine Part A and Part B.
  calc ‖biotSavartField d ζ x‖
      ≤ ‖∫ y : Euclid3, d y • ofRealVec3 (biotSavartKernel (x - y))‖ +
          ‖∫ y : Euclid3, crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)‖ :=
        norm_sub_le _ _
    _ ≤ (2 * biotSavartConst * J_d / R₂) * ‖x‖⁻¹ +
          (4 * biotSavartConst * J_ζ / R₂ + 224 * biotSavartConst * C_ζ * V₁ +
            4 * biotSavartConst * C_ζ * I₄) * ‖x‖⁻¹ := add_le_add hdiv_le hvort_le
    _ ≤ C_BS * ‖x‖⁻¹ := by
        dsimp only [C_BS]
        have hpos_inv : 0 ≤ ‖x‖⁻¹ := by positivity
        nlinarith


/-- Coordinatewise formula for `biotSavartField`. -/
lemma biotSavartField_apply (d : Euclid3 → ℂ) (ζ : Euclid3 → Vec3C)
    (x : Euclid3) (a : Fin 3) :
    biotSavartField d ζ x a =
      ((∫ y : Euclid3, d y • ofRealVec3 (biotSavartKernel (x - y))) a) -
        ((∫ y : Euclid3, crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)) a) := by
  simp [biotSavartField]

end BiotSavartField

end TauCeti.PDE

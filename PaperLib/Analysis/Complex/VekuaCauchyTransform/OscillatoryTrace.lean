/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.VekuaCauchyTransform.OscillatoryDifferentiability

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Oscillatory Half-Plane Trace Bounds and Square-Integrability

This module establishes integrability and uniform `L^∞` bounds (`ν ≥ 3`) for the half-plane
trace functional `PaperLib.VekuaCauchyTransform.halfPlaneTrace`, together with dispersive
`min 1 (|x| ^ (-(1 - 1 / μ)))` decay and `L^2(ℝ)` integrability for weight `ν = 4` data.

## Main declarations

* `PaperLib.VekuaCauchyTransform.integrableOn_halfPlaneTrace`,
  `PaperLib.VekuaCauchyTransform.norm_halfPlaneTrace_le`: integrability and uniform bound for
  `halfPlaneTrace` with `ν ≥ 3` data.
* `PaperLib.VekuaCauchyTransform.norm_halfPlaneTrace_osc_le`,
  `PaperLib.VekuaCauchyTransform.continuousOn_halfPlaneTrace_osc`: dispersive `|x| ^ (-(1 - 1 / μ))`
  decay and continuity on `ℝ \ {0}` for `ν = 4` data.
* `PaperLib.VekuaCauchyTransform.memLp_two_min_one_abs_rpow`,
  `PaperLib.VekuaCauchyTransform.memLp_two_of_continuousOn_compl_zero_of_bound`:
  square-integrability on `ℝ` from dispersive decay.
-/

public section

noncomputable section

namespace PaperLib.VekuaCauchyTransform

open _root_.Complex MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Real

section HalfPlaneTraceEstimates

private theorem holderConjugate_of_two_lt_trace {p : ℝ} (hp : 2 < p) :
    p.HolderConjugate (p / (p - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨by linarith, ?_⟩
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp
  ring

private theorem conjugate_lt_two_of_two_lt_trace {p : ℝ} (hp : 2 < p) :
    p / (p - 1) < 2 := by
  have hp1 : 0 < p - 1 := by linarith
  rw [div_lt_iff₀ hp1]
  linarith

private theorem memLp_sub_inv_norm_innerHalfDisk (upper : Bool) {q : ℝ} (hq0 : 0 < q)
    (hq2 : q < 2) (k : ℂ) :
    MemLp (fun z : ℂ ↦ ‖z - k‖⁻¹) (ENNReal.ofReal q)
      (volume.restrict (innerHalfDisk upper)) := by
  have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : AEStronglyMeasurable (fun z : ℂ ↦ ‖z - k‖⁻¹)
      (volume.restrict (innerHalfDisk upper)) :=
    (measurable_id.sub measurable_const).norm.inv.aestronglyMeasurable
  refine (integrable_norm_rpow_iff hm hq_ne hq_top).1 ?_
  rw [ENNReal.toReal_ofReal hq0.le]
  obtain ⟨R, hR⟩ := (isBounded_innerHalfDisk upper).subset_ball k
  have hint : IntegrableOn (fun z : ℂ ↦ ‖k - z‖ ^ (-q)) (ball k R) volume :=
    TauCeti.integrableOn_norm_sub_rpow_ball (E := ℂ) (mu := volume) (s := -q)
      (by rw [Complex.finrank_real_complex]; norm_num; linarith) k
  have hint_eq : IntegrableOn (fun z : ℂ ↦ ‖‖z - k‖⁻¹‖ ^ q) (ball k R) volume := by
    refine hint.congr_fun (fun z _ ↦ ?_) measurableSet_ball
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), Real.inv_rpow (norm_nonneg _),
      ← Real.rpow_neg (norm_nonneg _), norm_sub_rev]
  exact hint_eq.mono_set hR

private theorem eLpNorm_toReal_eq_integral_rpow_trace {E : Type*} [NormedAddCommGroup E]
    {μm : Measure ℂ} {p : ℝ} (hp : 0 < p) {f : ℂ → E} (hf : MemLp f (ENNReal.ofReal p) μm) :
    (eLpNorm f (ENNReal.ofReal p) μm).toReal = (∫ z, ‖f z‖ ^ p ∂μm) ^ (1 / p) := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun z ↦ by positivity)
      (hf.aestronglyMeasurable.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable,
    ENNReal.toReal_rpow]
  congr 2
  refine lintegral_congr fun z ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

private theorem trace_outer_integrand_ae_eq {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (upper : Bool) (e : ℂ → ℂ) (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (ψ : InvWeightedLp p 0 E₁) {ν : ℝ} (W : InvWeightedLp q ν E₂) :
    (fun w ↦ (‖w‖ ^ (-4 : ℝ)) • (e w⁻¹ • B (ψ.toFun w⁻¹) (W.toFun w⁻¹))) =ᵐ[
      volume.restrict (innerHalfDisk (!upper))]
    fun w ↦ ((‖w‖ ^ (ν - 4) : ℝ) : ℂ) • (e w⁻¹ • B (ψ.outer w) (W.outer w)) := by
  have hm_out := measurableSet_innerHalfDisk (!upper)
  have hsub_out := innerHalfDisk_subset_unitClosedDisk (!upper)
  have hsphere : ∀ᵐ w ∂(volume : Measure ℂ), w ∉ sphere (0 : ℂ) 1 :=
    measure_mono_null (fun _ hw ↦ not_not.mp hw) (Measure.addHaar_sphere volume (0 : ℂ) 1)
  have hψ_out := ae_restrict_of_ae_restrict_of_subset hsub_out ψ.invWeight_toFun_ae_eq_outer
  have hW_out := ae_restrict_of_ae_restrict_of_subset hsub_out W.invWeight_toFun_ae_eq_outer
  filter_upwards [ae_restrict_mem hm_out, ae_restrict_of_ae hsphere, hψ_out, hW_out] with
    w hw hsph hψw hWw
  have hw0 : w ≠ 0 := fun h ↦ by cases upper <;> simp [h] at hw
  have hw_lt : ‖w‖ < 1 :=
    lt_of_le_of_ne (mem_unitClosedDisk.mp (hsub_out hw))
      (fun h ↦ hsph (mem_sphere_zero_iff_norm.mpr h))
  have hψ_w : ψ.toFun w⁻¹ = ψ.outer w := by
    rw [← hψw, invWeight_zero_exponent]
  have hW_w : W.toFun w⁻¹ = ((‖w‖ ^ ν : ℝ) : ℂ) • W.outer w := by
    rw [← hWw, invWeight_def, smul_smul, ← Complex.ofReal_mul,
      ← Real.rpow_add (norm_pos_iff.mpr hw0), add_neg_cancel, Real.rpow_zero,
      Complex.ofReal_one, one_smul]
  rw [hψ_w, hW_w, (B (ψ.outer w)).map_smul, ← Complex.coe_smul (‖w‖ ^ (-4 : ℝ))]
  simp only [smul_smul]
  congr 1
  have hrp : ((‖w‖ ^ (-4 : ℝ) : ℝ) : ℂ) * ((‖w‖ ^ ν : ℝ) : ℂ) =
      ((‖w‖ ^ (ν - 4) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (norm_pos_iff.mpr hw0),
      show (-4 : ℝ) + ν = ν - 4 by ring]
  calc ((‖w‖ ^ (-4 : ℝ) : ℝ) : ℂ) * (e w⁻¹ * ((‖w‖ ^ ν : ℝ) : ℂ))
      = (((‖w‖ ^ (-4 : ℝ) : ℝ) : ℂ) * ((‖w‖ ^ ν : ℝ) : ℂ)) * e w⁻¹ := by ring
    _ = ((‖w‖ ^ (ν - 4) : ℝ) : ℂ) * e w⁻¹ := by rw [hrp]

private theorem halfPlane_inv_mem_halfPlane {upper : Bool} {w : ℂ}
    (hw : w ∈ innerHalfDisk (!upper)) : w⁻¹ ∈ halfPlane upper := by
  have hw0 : w ≠ 0 := fun h ↦ by cases upper <;> simp [h] at hw
  cases upper
  · simp only [Bool.not_false, innerHalfDisk_true] at hw
    rw [halfPlane_false, mem_lowerHalfPlane, Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mem_upperInnerHalfDisk.mp hw).2)
      (Complex.normSq_pos.mpr hw0)
  · simp only [Bool.not_true, innerHalfDisk_false] at hw
    rw [halfPlane_true, mem_upperHalfPlane, Complex.inv_im]
    exact div_pos (neg_pos_of_neg (mem_lowerInnerHalfDisk.mp hw).2)
      (Complex.normSq_pos.mpr hw0)

private theorem halfPlane_inner_outer_bilin {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (upper : Bool) (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (ψ : InvWeightedLp (ENNReal.ofReal p) 0 E₁)
    {ν : ℝ} (W : InvWeightedLp (ENNReal.ofReal q) ν E₂) :
    MemLp (fun z ↦ B (ψ.inner z) (W.inner z)) (ENNReal.ofReal μ)
        (volume.restrict (innerHalfDisk upper)) ∧
      MemLp (fun w ↦ B (ψ.outer w) (W.outer w)) (ENNReal.ofReal μ)
        (volume.restrict (innerHalfDisk (!upper))) := by
  have hψ_in : MemLp (ψ.inner : ℂ → E₁) (ENNReal.ofReal p)
      (volume.restrict (innerHalfDisk upper)) :=
    (Lp.memLp ψ.inner).mono_measure
      (Measure.restrict_mono (innerHalfDisk_subset_unitClosedDisk upper) le_rfl)
  have hW_in : MemLp (W.inner : ℂ → E₂) (ENNReal.ofReal q)
      (volume.restrict (innerHalfDisk upper)) :=
    (Lp.memLp W.inner).mono_measure
      (Measure.restrict_mono (innerHalfDisk_subset_unitClosedDisk upper) le_rfl)
  have hψ_out : MemLp (ψ.outer : ℂ → E₁) (ENNReal.ofReal p)
      (volume.restrict (innerHalfDisk (!upper))) :=
    (Lp.memLp ψ.outer).mono_measure
      (Measure.restrict_mono (innerHalfDisk_subset_unitClosedDisk (!upper)) le_rfl)
  have hW_out : MemLp (W.outer : ℂ → E₂) (ENNReal.ofReal q)
      (volume.restrict (innerHalfDisk (!upper))) :=
    (Lp.memLp W.outer).mono_measure
      (Measure.restrict_mono (innerHalfDisk_subset_unitClosedDisk (!upper)) le_rfl)
  exact ⟨(memLp_bilin_of_memLp hp1.le hq1.le (by linarith) hpqμ B hψ_in hW_in).1,
    (memLp_bilin_of_memLp hp1.le hq1.le (by linarith) hpqμ B hψ_out hW_out).1⟩

/-- Integrability of the half-plane trace integrand for `ν ≥ 3` data. -/
theorem integrableOn_halfPlaneTrace {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {p q μ ν : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    (hν3 : 3 ≤ ν) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (upper : Bool) (e : ℂ → ℂ) (he : Measurable e) (he_bd : ∀ z ∈ halfPlane upper, ‖e z‖ ≤ 1)
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (ψ : InvWeightedLp (ENNReal.ofReal p) 0 E₁) (W : InvWeightedLp (ENNReal.ofReal q) ν E₂) :
    IntegrableOn (fun z ↦ e z • B (ψ.toFun z) (W.toFun z)) (halfPlane upper) volume := by
  have hm_in := measurableSet_innerHalfDisk upper
  have hm_out := measurableSet_innerHalfDisk (!upper)
  have hsub_in := innerHalfDisk_subset_unitClosedDisk upper
  have hsub_out := innerHalfDisk_subset_unitClosedDisk (!upper)
  set μ' : ℝ := μ / (μ - 1)
  have hμ' : μ.HolderConjugate μ' := holderConjugate_of_two_lt_trace hμ2
  have hμ'_one : 1 < μ' := (Real.holderConjugate_iff.mp hμ'.symm).1
  obtain ⟨hbil_in, hbil_out⟩ := halfPlane_inner_outer_bilin hp1 hq1 hμ2 hpqμ upper B ψ W
  have hin_int : IntegrableOn (fun z ↦ e z • B (ψ.toFun z) (W.toFun z))
      (innerHalfDisk upper) volume := by
    have hae : (fun z ↦ e z • B (ψ.toFun z) (W.toFun z)) =ᵐ[volume.restrict (innerHalfDisk upper)]
        fun z ↦ e z • B (ψ.inner z) (W.inner z) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_in ψ.toFun_ae_eq_inner,
        ae_restrict_of_ae_restrict_of_subset hsub_in W.toFun_ae_eq_inner] with z hψz hWz
      rw [hψz, hWz]
    have haesm :=
      (he.aestronglyMeasurable.restrict.smul hbil_in.aestronglyMeasurable).congr hae.symm
    have : IsFiniteMeasure (volume.restrict (innerHalfDisk upper)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_innerHalfDisk upper).measure_lt_top⟩
    obtain ⟨hprod, _⟩ := memLp_mul_of_nonneg (by linarith) hμ'_one.le le_rfl
      (by simpa [one_div] using hμ'.inv_add_inv_eq_one)
      (fun z ↦ norm_nonneg (B (ψ.inner z) (W.inner z))) (fun _ ↦ zero_le_one)
      hbil_in.norm (memLp_const 1)
    refine (memLp_one_iff_integrable.mp (ENNReal.ofReal_one ▸ hprod)).mono haesm ?_
    filter_upwards [ae_restrict_mem hm_in,
      ae_restrict_of_ae_restrict_of_subset hsub_in ψ.toFun_ae_eq_inner,
      ae_restrict_of_ae_restrict_of_subset hsub_in W.toFun_ae_eq_inner] with z hz hψz hWz
    rw [hψz, hWz, norm_smul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) zero_le_one), mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (he_bd z (innerHalfDisk_subset_halfPlane upper hz))
  have hker : MemLp (fun w : ℂ ↦ ‖w - 0‖⁻¹) (ENNReal.ofReal μ')
      (volume.restrict (innerHalfDisk (!upper))) :=
    memLp_sub_inv_norm_innerHalfDisk (!upper) hμ'.symm.pos (conjugate_lt_two_of_two_lt_trace hμ2) 0
  obtain ⟨hprod_out, _⟩ := memLp_mul_of_nonneg (by linarith) hμ'_one.le le_rfl
    (by simpa [one_div] using hμ'.inv_add_inv_eq_one)
    (fun w ↦ norm_nonneg (B (ψ.outer w) (W.outer w)))
    (fun w ↦ inv_nonneg.mpr (norm_nonneg (w - 0))) hbil_out.norm hker
  have hout_int : IntegrableOn (fun z ↦ e z • B (ψ.toFun z) (W.toFun z))
      (outerHalfDisk upper) volume := by
    rw [integrableOn_outerHalfDisk_iff]
    have hae := trace_outer_integrand_ae_eq upper e B ψ W
    have haesm : AEStronglyMeasurable
        (fun w ↦ ((‖w‖ ^ (ν - 4) : ℝ) : ℂ) • (e w⁻¹ • B (ψ.outer w) (W.outer w)))
        (volume.restrict (innerHalfDisk (!upper))) :=
      ((Complex.continuous_ofReal.measurable.comp
        (continuous_norm.measurable.pow_const _)).aestronglyMeasurable.restrict.smul
        ((he.comp measurable_id.inv).aestronglyMeasurable.restrict.smul
          hbil_out.aestronglyMeasurable))
    have hint_w : IntegrableOn
        (fun w ↦ ((‖w‖ ^ (ν - 4) : ℝ) : ℂ) • (e w⁻¹ • B (ψ.outer w) (W.outer w)))
        (innerHalfDisk (!upper)) volume := by
      refine (memLp_one_iff_integrable.mp (ENNReal.ofReal_one ▸ hprod_out)).mono haesm ?_
      filter_upwards [ae_restrict_mem hm_out] with w hw
      have hw0 : w ≠ 0 := fun h ↦ by cases upper <;> simp [h] at hw
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hw_le : ‖w‖ ≤ 1 := mem_unitClosedDisk.mp (hsub_out hw)
      have he_le : ‖e w⁻¹‖ ≤ 1 := he_bd w⁻¹ (halfPlane_inv_mem_halfPlane hw)
      have hrpow_le : ‖w‖ ^ (ν - 4) ≤ ‖w - 0‖⁻¹ := by
        rw [sub_zero, ← Real.rpow_neg_one ‖w‖]
        exact Real.rpow_le_rpow_of_exponent_ge hw_pos hw_le (by linarith)
      rw [norm_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hw_pos.le _),
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _)))]
      calc ‖w‖ ^ (ν - 4) * (‖e w⁻¹‖ * ‖B (ψ.outer w) (W.outer w)‖)
          ≤ ‖w‖ ^ (ν - 4) * (1 * ‖B (ψ.outer w) (W.outer w)‖) := by gcongr
        _ = ‖w‖ ^ (ν - 4) * ‖B (ψ.outer w) (W.outer w)‖ := by ring
        _ ≤ ‖w - 0‖⁻¹ * ‖B (ψ.outer w) (W.outer w)‖ := by gcongr
        _ = ‖B (ψ.outer w) (W.outer w)‖ * ‖w - 0‖⁻¹ := by ring
    exact hint_w.congr_fun_ae hae.symm
  exact (integrableOn_halfPlane_iff_inner_outer upper _).mpr ⟨hin_int, hout_int⟩

private theorem norm_halfPlaneTrace_of_inner_outer_le {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (upper : Bool) (e : ℂ → ℂ) (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (ψ : InvWeightedLp (ENNReal.ofReal p) 0 E₁)
    {ν : ℝ} (W : InvWeightedLp (ENNReal.ofReal q) ν E₂)
    (hint_in : IntegrableOn (fun z ↦ e z • B (ψ.toFun z) (W.toFun z)) (innerHalfDisk upper) volume)
    (hint_out : IntegrableOn (fun z ↦ e z • B (ψ.toFun z) (W.toFun z)) (outerHalfDisk upper) volume)
    {A_in A_out : ℝ} (hA_in : 0 ≤ A_in)
    (hin_le : ‖∫ z in innerHalfDisk upper, e z • B (ψ.toFun z) (W.toFun z)‖ ≤
      A_in * (‖B‖ * (eLpNorm (ψ.inner : ℂ → E₁) (ENNReal.ofReal p)
          (volume.restrict (innerHalfDisk upper))).toReal *
        (eLpNorm (W.inner : ℂ → E₂) (ENNReal.ofReal q)
          (volume.restrict (innerHalfDisk upper))).toReal))
    (hout_le : ‖∫ z in outerHalfDisk upper, e z • B (ψ.toFun z) (W.toFun z)‖ ≤
      A_out * (‖B‖ * (eLpNorm (ψ.outer : ℂ → E₁) (ENNReal.ofReal p)
          (volume.restrict (innerHalfDisk (!upper)))).toReal *
        (eLpNorm (W.outer : ℂ → E₂) (ENNReal.ofReal q)
          (volume.restrict (innerHalfDisk (!upper)))).toReal)) :
    ‖halfPlaneTrace upper e B ψ.toFun W.toFun‖ ≤
      (Real.pi⁻¹ * max A_in A_out) * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper := by
  set W1 : ℝ := (eLpNorm (W.inner : ℂ → E₂) (ENNReal.ofReal q)
      (volume.restrict (innerHalfDisk upper))).toReal
  set W2 : ℝ := (eLpNorm (W.outer : ℂ → E₂) (ENNReal.ofReal q)
      (volume.restrict (innerHalfDisk (!upper)))).toReal
  set ψ1 : ℝ := (eLpNorm (ψ.inner : ℂ → E₁) (ENNReal.ofReal p)
      (volume.restrict (innerHalfDisk upper))).toReal
  set ψ2 : ℝ := (eLpNorm (ψ.outer : ℂ → E₁) (ENNReal.ofReal p)
      (volume.restrict (innerHalfDisk (!upper)))).toReal
  have hW1 : 0 ≤ W1 := ENNReal.toReal_nonneg
  have hW2 : 0 ≤ W2 := ENNReal.toReal_nonneg
  have hψ1 : 0 ≤ ψ1 := ENNReal.toReal_nonneg
  have hψ2 : 0 ≤ ψ2 := ENNReal.toReal_nonneg
  have hM_nn : 0 ≤ max A_in A_out := le_trans hA_in (le_max_left _ _)
  rw [halfPlaneTrace_def, integral_halfPlane_eq_inner_add_outer upper hint_in hint_out,
    norm_smul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc Real.pi⁻¹ *
        ‖(∫ z in innerHalfDisk upper, e z • B (ψ.toFun z) (W.toFun z)) +
          (∫ z in outerHalfDisk upper, e z • B (ψ.toFun z) (W.toFun z))‖
      ≤ Real.pi⁻¹ *
          (‖∫ z in innerHalfDisk upper, e z • B (ψ.toFun z) (W.toFun z)‖ +
            ‖∫ z in outerHalfDisk upper, e z • B (ψ.toFun z) (W.toFun z)‖) := by
          gcongr
          exact norm_add_le _ _
    _ ≤ Real.pi⁻¹ * (A_in * (‖B‖ * ψ1 * W1) + A_out * (‖B‖ * ψ2 * W2)) := by gcongr
    _ ≤ Real.pi⁻¹ * (max A_in A_out * (‖B‖ * ψ1 * W1) + max A_in A_out * (‖B‖ * ψ2 * W2)) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
    _ ≤ Real.pi⁻¹ * (max A_in A_out * (‖B‖ * W1 * ψ1 + ‖B‖ * W1 * ψ2 + ‖B‖ * W2 * ψ1 +
          ‖B‖ * W2 * ψ2)) := by
          have hsum_le : max A_in A_out * (‖B‖ * ψ1 * W1) + max A_in A_out * (‖B‖ * ψ2 * W2) ≤
              max A_in A_out * (‖B‖ * W1 * ψ1 + ‖B‖ * W1 * ψ2 + ‖B‖ * W2 * ψ1 +
                ‖B‖ * W2 * ψ2) := by
            have h1 : 0 ≤ max A_in A_out * (‖B‖ * W1 * ψ2) := by positivity
            have h2 : 0 ≤ max A_in A_out * (‖B‖ * W2 * ψ1) := by positivity
            linarith
          exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr Real.pi_pos.le)
    _ = (Real.pi⁻¹ * max A_in A_out) * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper := by
          rw [W.halfPlaneNorm_eq upper, ψ.halfPlaneNorm_eq upper]
          ring

/-- General weighted trace bound on `halfPlane upper` when `e` is bounded by `1` on
`halfPlane upper` and `W` has inversion weight `ν ≥ 3`. -/
theorem norm_halfPlaneTrace_le {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {p q μ ν : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    (hν3 : 3 ≤ ν) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    ∃ C > 0,
      ∀ (upper : Bool) (e : ℂ → ℂ), Measurable e → (∀ z ∈ halfPlane upper, ‖e z‖ ≤ 1) →
      ∀ (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
        (ψ : InvWeightedLp (ENNReal.ofReal p) 0 E₁)
        (W : InvWeightedLp (ENNReal.ofReal q) ν E₂),
        ‖halfPlaneTrace upper e B ψ.toFun W.toFun‖ ≤
          C * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper := by
  set μ' : ℝ := μ / (μ - 1)
  have hμ' : μ.HolderConjugate μ' := holderConjugate_of_two_lt_trace hμ2
  have hμ'_pos : 0 < μ' := hμ'.symm.pos
  have hμ'_one : 1 < μ' := (Real.holderConjugate_iff.mp hμ'.symm).1
  set K₀ : ℝ :=
    (eLpNorm (fun w : ℂ ↦ ‖w - 0‖⁻¹) (ENNReal.ofReal μ')
      (volume.restrict unitClosedDisk)).toReal
  have hker_unit : MemLp (fun w : ℂ ↦ ‖w - 0‖⁻¹) (ENNReal.ofReal μ')
      (volume.restrict unitClosedDisk) := by
    have hm : AEStronglyMeasurable (fun w : ℂ ↦ ‖w - 0‖⁻¹) (volume.restrict unitClosedDisk) :=
      (measurable_id.sub measurable_const).norm.inv.aestronglyMeasurable
    refine (integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hμ'_pos).ne'
      ENNReal.ofReal_ne_top).1 ?_
    rw [ENNReal.toReal_ofReal hμ'_pos.le]
    obtain ⟨R, hR⟩ := isBounded_unitClosedDisk.subset_ball 0
    have hint : IntegrableOn (fun w : ℂ ↦ ‖(0 : ℂ) - w‖ ^ (-μ')) (ball 0 R) volume :=
      TauCeti.integrableOn_norm_sub_rpow_ball (E := ℂ) (mu := volume) (s := -μ')
        (by
          rw [Complex.finrank_real_complex]
          norm_num
          exact conjugate_lt_two_of_two_lt_trace hμ2) 0
    exact (hint.congr_fun (fun w _ ↦ by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), Real.inv_rpow (norm_nonneg _),
        ← Real.rpow_neg (norm_nonneg _), norm_sub_rev]) measurableSet_ball).mono_set hR
  set C : ℝ := Real.pi⁻¹ * max (Real.pi ^ (1 / μ')) K₀
  have hC_pos : 0 < C := mul_pos (inv_pos.mpr Real.pi_pos)
    (lt_of_lt_of_le (Real.rpow_pos_of_pos Real.pi_pos _) (le_max_left _ _))
  refine ⟨C, hC_pos, fun upper e he he_bd B ψ W ↦ ?_⟩
  have hm_in := measurableSet_innerHalfDisk upper
  have hm_out := measurableSet_innerHalfDisk (!upper)
  have hsub_in := innerHalfDisk_subset_unitClosedDisk upper
  have hsub_out := innerHalfDisk_subset_unitClosedDisk (!upper)
  obtain ⟨hbil_in, hbil_out⟩ := halfPlane_inner_outer_bilin hp1 hq1 hμ2 hpqμ upper B ψ W
  obtain ⟨hint_in, hint_out⟩ := (integrableOn_halfPlane_iff_inner_outer upper _).mp
    (integrableOn_halfPlaneTrace hp1 hq1 hμ2 hpqμ hν3 upper e he he_bd B ψ W)
  have hin_norm_le :
      ‖∫ z in innerHalfDisk upper, e z • B (ψ.toFun z) (W.toFun z)‖ ≤
        Real.pi ^ (1 / μ') *
          (‖B‖ * (eLpNorm (ψ.inner : ℂ → E₁) (ENNReal.ofReal p)
              (volume.restrict (innerHalfDisk upper))).toReal *
            (eLpNorm (W.inner : ℂ → E₂) (ENNReal.ofReal q)
              (volume.restrict (innerHalfDisk upper))).toReal) := by
    have : IsFiniteMeasure (volume.restrict (innerHalfDisk upper)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_innerHalfDisk upper).measure_lt_top⟩
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hμ'
      (.of_forall fun z ↦ norm_nonneg (B (ψ.inner z) (W.inner z)))
      (.of_forall fun _ ↦ zero_le_one) hbil_in.norm
      (memLp_const 1 : MemLp (fun _ : ℂ ↦ (1 : ℝ)) (ENNReal.ofReal μ')
        (volume.restrict (innerHalfDisk upper)))
    have hbil_eq : (∫ z in innerHalfDisk upper, ‖B (ψ.inner z) (W.inner z)‖ ^ μ) ^ (1 / μ) =
        (eLpNorm (fun z ↦ B (ψ.inner z) (W.inner z)) (ENNReal.ofReal μ)
          (volume.restrict (innerHalfDisk upper))).toReal :=
      (eLpNorm_toReal_eq_integral_rpow_trace (by linarith) hbil_in).symm
    have hvol_le : (∫ _ in innerHalfDisk upper, (1 : ℝ) ^ μ') ^ (1 / μ') ≤ Real.pi ^ (1 / μ') := by
      simp only [Real.one_rpow, setIntegral_const, smul_eq_mul, mul_one]
      refine Real.rpow_le_rpow measureReal_nonneg ?_ (by positivity)
      calc (volume : Measure ℂ).real (innerHalfDisk upper)
          ≤ (volume : Measure ℂ).real unitClosedDisk :=
            measureReal_mono hsub_in measure_unitClosedDisk_lt_top.ne
        _ = Real.pi := by
            rw [measureReal_def, volume_unitClosedDisk, ENNReal.toReal_ofReal Real.pi_pos.le]
    have hbil_int1 : Integrable (fun z ↦ ‖B (ψ.inner z) (W.inner z)‖ * 1)
        (volume.restrict (innerHalfDisk upper)) :=
      (hbil_in.norm.integrable (ENNReal.one_le_ofReal.mpr (by linarith))).congr
        (.of_forall fun z ↦ (mul_one _).symm)
    calc ‖∫ z in innerHalfDisk upper, e z • B (ψ.toFun z) (W.toFun z)‖
        ≤ ∫ z in innerHalfDisk upper, ‖e z • B (ψ.toFun z) (W.toFun z)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z in innerHalfDisk upper, ‖B (ψ.inner z) (W.inner z)‖ * 1 := by
          refine integral_mono_ae hint_in.norm hbil_int1 ?_
          filter_upwards [ae_restrict_mem hm_in,
            ae_restrict_of_ae_restrict_of_subset hsub_in ψ.toFun_ae_eq_inner,
            ae_restrict_of_ae_restrict_of_subset hsub_in W.toFun_ae_eq_inner] with z hz hψz hWz
          rw [hψz, hWz, norm_smul, mul_one]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (he_bd z (innerHalfDisk_subset_halfPlane upper hz))
      _ ≤ (∫ z in innerHalfDisk upper, ‖B (ψ.inner z) (W.inner z)‖ ^ μ) ^ (1 / μ) *
            (∫ _ in innerHalfDisk upper, (1 : ℝ) ^ μ') ^ (1 / μ') := hholder
      _ ≤ (eLpNorm (fun z ↦ B (ψ.inner z) (W.inner z)) (ENNReal.ofReal μ)
            (volume.restrict (innerHalfDisk upper))).toReal * Real.pi ^ (1 / μ') := by
          rw [hbil_eq]; exact mul_le_mul_of_nonneg_left hvol_le ENNReal.toReal_nonneg
      _ ≤ _ := by
          have hbl := (memLp_bilin_of_memLp hp1.le hq1.le (by linarith) hpqμ B
            ((Lp.memLp ψ.inner).mono_measure (Measure.restrict_mono hsub_in le_rfl))
            ((Lp.memLp W.inner).mono_measure (Measure.restrict_mono hsub_in le_rfl))).2
          rw [mul_comm (Real.pi ^ (1 / μ'))]
          exact mul_le_mul_of_nonneg_right hbl (Real.rpow_nonneg Real.pi_pos.le _)
  have hout_norm_le :
      ‖∫ z in outerHalfDisk upper, e z • B (ψ.toFun z) (W.toFun z)‖ ≤
        K₀ *
          (‖B‖ * (eLpNorm (ψ.outer : ℂ → E₁) (ENNReal.ofReal p)
              (volume.restrict (innerHalfDisk (!upper)))).toReal *
            (eLpNorm (W.outer : ℂ → E₂) (ENNReal.ofReal q)
              (volume.restrict (innerHalfDisk (!upper)))).toReal) := by
    have hker_sub : MemLp (fun w : ℂ ↦ ‖w - 0‖⁻¹) (ENNReal.ofReal μ')
        (volume.restrict (innerHalfDisk (!upper))) :=
      hker_unit.mono_measure (Measure.restrict_mono hsub_out le_rfl)
    obtain ⟨hprod_out, _⟩ := memLp_mul_of_nonneg (by linarith) hμ'_one.le le_rfl
      (by simpa [one_div] using hμ'.inv_add_inv_eq_one)
      (fun w ↦ norm_nonneg (B (ψ.outer w) (W.outer w)))
      (fun w ↦ inv_nonneg.mpr (norm_nonneg (w - 0))) hbil_out.norm hker_sub
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hμ'
      (.of_forall fun w ↦ norm_nonneg (B (ψ.outer w) (W.outer w)))
      (.of_forall fun w ↦ inv_nonneg.mpr (norm_nonneg (w - 0))) hbil_out.norm hker_sub
    have hbil_eq : (∫ w in innerHalfDisk (!upper), ‖B (ψ.outer w) (W.outer w)‖ ^ μ) ^ (1 / μ) =
        (eLpNorm (fun w ↦ B (ψ.outer w) (W.outer w)) (ENNReal.ofReal μ)
          (volume.restrict (innerHalfDisk (!upper)))).toReal :=
      (eLpNorm_toReal_eq_integral_rpow_trace (by linarith) hbil_out).symm
    have hker_eq : (∫ w in innerHalfDisk (!upper), (‖w - 0‖⁻¹) ^ μ') ^ (1 / μ') ≤ K₀ := by
      have h1 : (∫ w in innerHalfDisk (!upper), (‖w - 0‖⁻¹) ^ μ') ^ (1 / μ') =
          (eLpNorm (fun w : ℂ ↦ ‖w - 0‖⁻¹) (ENNReal.ofReal μ')
            (volume.restrict (innerHalfDisk (!upper)))).toReal := by
        rw [eLpNorm_toReal_eq_integral_rpow_trace hμ'_pos hker_sub]
        congr 2; ext w; rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      rw [h1]
      exact ENNReal.toReal_mono hker_unit.eLpNorm_lt_top.ne
        (eLpNorm_mono_measure _ (Measure.restrict_mono hsub_out le_rfl))
    have hout_eq := trace_outer_integrand_ae_eq upper e B ψ W
    have hint_w' : IntegrableOn
        (fun w ↦ ((‖w‖ ^ (ν - 4) : ℝ) : ℂ) • (e w⁻¹ • B (ψ.outer w) (W.outer w)))
        (innerHalfDisk (!upper)) volume :=
      ((integrableOn_outerHalfDisk_iff upper _).mp hint_out).congr_fun_ae hout_eq
    rw [integral_outerHalfDisk_eq, integral_congr_ae hout_eq]
    calc ‖∫ w in innerHalfDisk (!upper),
            ((‖w‖ ^ (ν - 4) : ℝ) : ℂ) • (e w⁻¹ • B (ψ.outer w) (W.outer w))‖
        ≤ ∫ w in innerHalfDisk (!upper),
            ‖((‖w‖ ^ (ν - 4) : ℝ) : ℂ) • (e w⁻¹ • B (ψ.outer w) (W.outer w))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w in innerHalfDisk (!upper), ‖B (ψ.outer w) (W.outer w)‖ * ‖w - 0‖⁻¹ := by
          refine integral_mono_ae hint_w'.norm
            (memLp_one_iff_integrable.mp (ENNReal.ofReal_one ▸ hprod_out)) ?_
          filter_upwards [ae_restrict_mem hm_out] with w hw
          have hw0 : w ≠ 0 := fun h ↦ by cases upper <;> simp [h] at hw
          have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
          have hw_le : ‖w‖ ≤ 1 := mem_unitClosedDisk.mp (hsub_out hw)
          have he_le : ‖e w⁻¹‖ ≤ 1 := he_bd w⁻¹ (halfPlane_inv_mem_halfPlane hw)
          have hrpow_le : ‖w‖ ^ (ν - 4) ≤ ‖w - 0‖⁻¹ := by
            rw [sub_zero, ← Real.rpow_neg_one ‖w‖]
            exact Real.rpow_le_rpow_of_exponent_ge hw_pos hw_le (by linarith)
          rw [norm_smul, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg hw_pos.le _)]
          calc ‖w‖ ^ (ν - 4) * (‖e w⁻¹‖ * ‖B (ψ.outer w) (W.outer w)‖)
              ≤ ‖w‖ ^ (ν - 4) * (1 * ‖B (ψ.outer w) (W.outer w)‖) := by gcongr
            _ = ‖w‖ ^ (ν - 4) * ‖B (ψ.outer w) (W.outer w)‖ := by ring
            _ ≤ ‖w - 0‖⁻¹ * ‖B (ψ.outer w) (W.outer w)‖ := by gcongr
            _ = ‖B (ψ.outer w) (W.outer w)‖ * ‖w - 0‖⁻¹ := by ring
      _ ≤ (∫ w in innerHalfDisk (!upper), ‖B (ψ.outer w) (W.outer w)‖ ^ μ) ^ (1 / μ) *
            (∫ w in innerHalfDisk (!upper), (‖w - 0‖⁻¹) ^ μ') ^ (1 / μ') := hholder
      _ ≤ (eLpNorm (fun w ↦ B (ψ.outer w) (W.outer w)) (ENNReal.ofReal μ)
            (volume.restrict (innerHalfDisk (!upper)))).toReal * K₀ := by
          rw [hbil_eq]; exact mul_le_mul_of_nonneg_left hker_eq ENNReal.toReal_nonneg
      _ ≤ _ := by
          have hbl := (memLp_bilin_of_memLp hp1.le hq1.le (by linarith) hpqμ B
            ((Lp.memLp ψ.outer).mono_measure (Measure.restrict_mono hsub_out le_rfl))
            ((Lp.memLp W.outer).mono_measure (Measure.restrict_mono hsub_out le_rfl))).2
          rw [mul_comm K₀]
          exact mul_le_mul_of_nonneg_right hbl ENNReal.toReal_nonneg
  exact norm_halfPlaneTrace_of_inner_outer_le upper e B ψ W hint_in hint_out
    (Real.rpow_nonneg Real.pi_pos.le _) hin_norm_le hout_norm_le

private theorem integrable_exp_neg_mul_abs_and_integral_eq {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : ℝ ↦ Real.exp (-a * |v|)) volume ∧
      ∫ v : ℝ, Real.exp (-a * |v|) = 2 / a := by
  have hIic : IntegrableOn (fun v : ℝ ↦ Real.exp (-a * |v|)) (Iic 0) volume :=
    (integrableOn_exp_mul_Iic ha 0).congr_fun
      (fun v hv ↦ by rw [abs_of_nonpos (mem_Iic.mp hv), mul_neg, neg_mul, neg_neg])
      measurableSet_Iic
  have hIoi : IntegrableOn (fun v : ℝ ↦ Real.exp (-a * |v|)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).congr_fun
      (fun v hv ↦ by rw [abs_of_pos (mem_Ioi.mp hv)]) measurableSet_Ioi
  have hint : Integrable (fun v : ℝ ↦ Real.exp (-a * |v|)) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hIoi
  refine ⟨hint, ?_⟩
  have hIic_int : ∫ v in Iic (0 : ℝ), Real.exp (-a * |v|) = 1 / a := by
    rw [setIntegral_congr_fun measurableSet_Iic fun v hv ↦ by
      rw [abs_of_nonpos (mem_Iic.mp hv), mul_neg, neg_mul, neg_neg],
      integral_exp_mul_Iic ha 0, mul_zero, Real.exp_zero]
  have hIoi_int : ∫ v in Ioi (0 : ℝ), Real.exp (-a * |v|) = 1 / a := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by
      rw [abs_of_pos (mem_Ioi.mp hv)],
      integral_exp_mul_Ioi (neg_neg_of_pos ha) 0, mul_zero, Real.exp_zero, neg_div_neg_eq]
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic hIoi, hIic_int, hIoi_int]
  ring

private theorem integral_exp_neg_mul_im_innerHalfDisk_le (upper : Bool) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun z : ℂ ↦ Real.exp (-a * |z.im|)) (innerHalfDisk upper) volume ∧
      ∫ z in innerHalfDisk upper, Real.exp (-a * |z.im|) ≤ 4 / a := by
  let g₁ : ℝ → ℝ := Set.indicator (Icc (-1 : ℝ) 1) (fun _ ↦ 1)
  let g₂ : ℝ → ℝ := fun v ↦ Real.exp (-a * |v|)
  have hg₁_int : Integrable g₁ volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  obtain ⟨hg₂_int, hg₂_eq⟩ := integrable_exp_neg_mul_abs_and_integral_eq ha
  have hprod_int : Integrable (fun q : ℝ × ℝ ↦ g₁ q.1 * g₂ q.2) volume := hg₁_int.mul_prod hg₂_int
  have hprod_eq : ∫ q : ℝ × ℝ, g₁ q.1 * g₂ q.2 = 4 / a := by
    rw [Measure.volume_eq_prod, integral_prod_mul, integral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by norm_num), hg₂_eq]
    ring
  have hmp : MeasurePreserving Complex.measurableEquivRealProd volume volume :=
    Complex.volume_preserving_equiv_real_prod
  have hfull_int : Integrable (fun z : ℂ ↦ g₁ z.re * g₂ z.im) volume :=
    (hmp.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding).mpr hprod_int
  have hfull_eq : ∫ z : ℂ, g₁ z.re * g₂ z.im = 4 / a :=
    (hmp.integral_comp' (g := fun q : ℝ × ℝ ↦ g₁ q.1 * g₂ q.2)).trans hprod_eq
  have hcongr : Set.EqOn (fun z : ℂ ↦ g₁ z.re * g₂ z.im) (fun z : ℂ ↦ Real.exp (-a * |z.im|))
      (innerHalfDisk upper) := fun z hz ↦ by
    have hre : z.re ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le]
      exact (Complex.abs_re_le_norm z).trans
        (mem_unitClosedDisk.mp (innerHalfDisk_subset_unitClosedDisk upper hz))
    simp [g₁, g₂, Set.indicator_of_mem hre]
  refine ⟨hfull_int.integrableOn.congr_fun hcongr (measurableSet_innerHalfDisk upper), ?_⟩
  rw [← setIntegral_congr_fun (measurableSet_innerHalfDisk upper) hcongr, ← hfull_eq]
  exact setIntegral_le_integral hfull_int (.of_forall fun z ↦
    mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (Real.exp_pos _).le)

private theorem innerHalfDisk_exp_mul_bilin_le {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    (b : Bool) (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    {u : ℂ → E₁} {v : ℂ → E₂}
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict (innerHalfDisk b)))
    (hv : MemLp v (ENNReal.ofReal q) (volume.restrict (innerHalfDisk b)))
    {x : ℝ} (hx : 0 < |x|) :
    Integrable (fun w ↦ ‖B (u w) (v w)‖ * Real.exp (-2 * |x| * |w.im|))
      (volume.restrict (innerHalfDisk b)) ∧
    ∫ w in innerHalfDisk b, ‖B (u w) (v w)‖ * Real.exp (-2 * |x| * |w.im|) ≤
      ((2 / (μ / (μ - 1))) ^ (1 / (μ / (μ - 1))) * |x| ^ (-(1 - 1 / μ))) *
        (‖B‖ * (eLpNorm u (ENNReal.ofReal p) (volume.restrict (innerHalfDisk b))).toReal *
          (eLpNorm v (ENNReal.ofReal q) (volume.restrict (innerHalfDisk b))).toReal) := by
  set μ' : ℝ := μ / (μ - 1)
  have hμ' : μ.HolderConjugate μ' := holderConjugate_of_two_lt_trace hμ2
  have hμ'_pos : 0 < μ' := hμ'.symm.pos
  have hμ'_one : 1 < μ' := (Real.holderConjugate_iff.mp hμ'.symm).1
  have hμ'_inv : 1 / μ' = 1 - 1 / μ := by
    have hsum : 1 / μ + 1 / μ' = 1 := by simpa [one_div] using hμ'.inv_add_inv_eq_one
    linarith
  obtain ⟨hbil, hbil_le⟩ := memLp_bilin_of_memLp hp1 hq1 (by linarith : 1 ≤ μ) hpqμ B hu hv
  set a : ℝ := 2 * μ' * |x|
  have ha_pos : 0 < a := by positivity
  have hexp_pow : ∀ t : ℝ, (Real.exp (-2 * |x| * |t|)) ^ μ' = Real.exp (-a * |t|) := fun t ↦ by
    rw [← Real.exp_mul]; congr 1; dsimp [a]; ring
  obtain ⟨hint_b, hle_b⟩ := integral_exp_neg_mul_im_innerHalfDisk_le b ha_pos
  have hm_b : AEStronglyMeasurable (fun w : ℂ ↦ Real.exp (-2 * |x| * |w.im|))
      (volume.restrict (innerHalfDisk b)) :=
    (Real.continuous_exp.comp
      ((continuous_const.mul continuous_abs).comp Complex.continuous_im)).aestronglyMeasurable
  have hexp_mem : MemLp (fun w : ℂ ↦ Real.exp (-2 * |x| * |w.im|)) (ENNReal.ofReal μ')
      (volume.restrict (innerHalfDisk b)) := by
    refine (integrable_norm_rpow_iff hm_b (ENNReal.ofReal_pos.mpr hμ'_pos).ne'
      ENNReal.ofReal_ne_top).1 ?_
    rw [ENNReal.toReal_ofReal hμ'_pos.le]
    refine hint_b.congr_fun (fun w _ ↦ ?_) (measurableSet_innerHalfDisk b)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, hexp_pow]
  obtain ⟨hprod, _⟩ := memLp_mul_of_nonneg (by linarith) hμ'_one.le le_rfl
    (by simpa [one_div] using hμ'.inv_add_inv_eq_one)
    (fun w ↦ norm_nonneg (B (u w) (v w)))
    (fun w ↦ (Real.exp_pos (-2 * |x| * |w.im|)).le) hbil.norm hexp_mem
  refine ⟨memLp_one_iff_integrable.mp (ENNReal.ofReal_one ▸ hprod), ?_⟩
  have hpow_bound : (4 / a) ^ (1 / μ') = (2 / μ') ^ (1 / μ') * |x| ^ (-(1 - 1 / μ)) := by
    have h4a : 4 / a = (2 / μ') * |x|⁻¹ := by dsimp [a]; field_simp; ring
    rw [h4a, Real.mul_rpow (by positivity) (inv_nonneg.mpr hx.le),
      Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, hμ'_inv]
  have hexp_le : (∫ w in innerHalfDisk b, (Real.exp (-2 * |x| * |w.im|)) ^ μ') ^ (1 / μ') ≤
      (2 / μ') ^ (1 / μ') * |x| ^ (-(1 - 1 / μ)) := by
    rw [← hpow_bound]
    refine Real.rpow_le_rpow (integral_nonneg fun w ↦ by positivity) ?_ (by positivity)
    simpa only [hexp_pow] using hle_b
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hμ'
    (.of_forall fun w ↦ norm_nonneg (B (u w) (v w)))
    (.of_forall fun w ↦ (Real.exp_pos (-2 * |x| * |w.im|)).le) hbil.norm hexp_mem
  have hbil_eq :
      (∫ w in innerHalfDisk b, ‖B (u w) (v w)‖ ^ μ) ^ (1 / μ) =
        (eLpNorm (fun w ↦ B (u w) (v w)) (ENNReal.ofReal μ)
          (volume.restrict (innerHalfDisk b))).toReal :=
    (eLpNorm_toReal_eq_integral_rpow_trace (by linarith) hbil).symm
  calc ∫ w in innerHalfDisk b, ‖B (u w) (v w)‖ * Real.exp (-2 * |x| * |w.im|)
      ≤ (∫ w in innerHalfDisk b, ‖B (u w) (v w)‖ ^ μ) ^ (1 / μ) *
          (∫ w in innerHalfDisk b, (Real.exp (-2 * |x| * |w.im|)) ^ μ') ^ (1 / μ') := hholder
    _ ≤ (eLpNorm (fun w ↦ B (u w) (v w)) (ENNReal.ofReal μ)
          (volume.restrict (innerHalfDisk b))).toReal *
          ((2 / μ') ^ (1 / μ') * |x| ^ (-(1 - 1 / μ))) := by
        rw [hbil_eq]; exact mul_le_mul_of_nonneg_left hexp_le ENNReal.toReal_nonneg
    _ ≤ (‖B‖ * (eLpNorm u (ENNReal.ofReal p) (volume.restrict (innerHalfDisk b))).toReal *
          (eLpNorm v (ENNReal.ofReal q) (volume.restrict (innerHalfDisk b))).toReal) *
          ((2 / μ') ^ (1 / μ') * |x| ^ (-(1 - 1 / μ))) := by gcongr
    _ = ((2 / μ') ^ (1 / μ') * |x| ^ (-(1 - 1 / μ))) *
          (‖B‖ * (eLpNorm u (ENNReal.ofReal p) (volume.restrict (innerHalfDisk b))).toReal *
            (eLpNorm v (ENNReal.ofReal q) (volume.restrict (innerHalfDisk b))).toReal) := by ring

/-- Dispersive decay estimate for `halfPlaneTrace` with oscillatory Fourier-Laplace multiplier
`boundedOscExp plus upper x` and weight `ν = 4` data:
`‖halfPlaneTrace upper (boundedOscExp plus upper x) B ψ.toFun W.toFun‖ ≤`
`  C * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper * min 1 (|x| ^ (-(1 - 1 / μ)))`. -/
theorem norm_halfPlaneTrace_osc_le {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    ∃ C > 0,
      ∀ (plus upper : Bool) (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
        (ψ : InvWeightedLp (ENNReal.ofReal p) 0 E₁)
        (W : InvWeightedLp (ENNReal.ofReal q) 4 E₂) (x : ℝ),
        ‖halfPlaneTrace upper (boundedOscExp plus upper x) B ψ.toFun W.toFun‖ ≤
          C * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper *
            min 1 (|x| ^ (-(1 - 1 / μ))) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    norm_halfPlaneTrace_le (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) hp1 hq1 hμ2 hpqμ
      (by norm_num : (3 : ℝ) ≤ 4)
  set μ' : ℝ := μ / (μ - 1)
  have hμ' : μ.HolderConjugate μ' := holderConjugate_of_two_lt_trace hμ2
  have hμ'_pos : 0 < μ' := hμ'.symm.pos
  set C₁ : ℝ := Real.pi⁻¹ * (2 / μ') ^ (1 / μ')
  have hC₁_pos : 0 < C₁ := by positivity
  set C : ℝ := max C₀ C₁
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun plus upper B ψ W x ↦ ?_⟩
  have hW_nn : 0 ≤ W.halfPlaneNorm upper := W.halfPlaneNorm_nonneg upper
  have hψ_nn : 0 ≤ ψ.halfPlaneNorm upper := ψ.halfPlaneNorm_nonneg upper
  have hM_nn : 0 ≤ C * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper := by positivity
  by_cases hsign : (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1) * x < 0
  · have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hsign
    have hx_pos : 0 < |x| := abs_pos.mpr hx_ne
    have hbd1 : ‖halfPlaneTrace upper (boundedOscExp plus upper x) B ψ.toFun W.toFun‖ ≤
        C * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper * 1 := by
      calc ‖halfPlaneTrace upper (boundedOscExp plus upper x) B ψ.toFun W.toFun‖
          ≤ C₀ * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper :=
            hC₀ upper (boundedOscExp plus upper x) (measurable_boundedOscExp plus upper x)
              (norm_boundedOscExp_le_one plus upper x) B ψ W
        _ ≤ C * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper := by
            gcongr; exact le_max_left _ _
        _ = C * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper * 1 := (mul_one _).symm
    have hbd2 : ‖halfPlaneTrace upper (boundedOscExp plus upper x) B ψ.toFun W.toFun‖ ≤
        C * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper * |x| ^ (-(1 - 1 / μ)) := by
      have hm_in := measurableSet_innerHalfDisk upper
      have hm_out := measurableSet_innerHalfDisk (!upper)
      have hsub_in := innerHalfDisk_subset_unitClosedDisk upper
      have hsub_out := innerHalfDisk_subset_unitClosedDisk (!upper)
      obtain ⟨hint_in, hint_out⟩ := (integrableOn_halfPlane_iff_inner_outer upper _).mp
        (integrableOn_halfPlaneTrace hp1 hq1 hμ2 hpqμ (by norm_num : (3 : ℝ) ≤ 4)
          upper (boundedOscExp plus upper x) (measurable_boundedOscExp plus upper x)
          (norm_boundedOscExp_le_one plus upper x) B ψ W)
      obtain ⟨hprod_in_int, hbil_in_bound⟩ := innerHalfDisk_exp_mul_bilin_le hp1.le hq1.le hμ2 hpqμ
        upper B ((Lp.memLp ψ.inner).mono_measure (Measure.restrict_mono hsub_in le_rfl))
        ((Lp.memLp W.inner).mono_measure (Measure.restrict_mono hsub_in le_rfl)) hx_pos
      obtain ⟨hprod_out_int, hbil_out_bound⟩ := innerHalfDisk_exp_mul_bilin_le hp1.le hq1.le hμ2
        hpqμ (!upper) B ((Lp.memLp ψ.outer).mono_measure (Measure.restrict_mono hsub_out le_rfl))
        ((Lp.memLp W.outer).mono_measure (Measure.restrict_mono hsub_out le_rfl)) hx_pos
      set D : ℝ := (2 / μ') ^ (1 / μ') * |x| ^ (-(1 - 1 / μ))
      have hD_nn : 0 ≤ D := by positivity
      have hin_norm_le :
          ‖∫ z in innerHalfDisk upper,
              boundedOscExp plus upper x z • B (ψ.toFun z) (W.toFun z)‖ ≤
            D * (‖B‖ * (eLpNorm (ψ.inner : ℂ → E₁) (ENNReal.ofReal p)
                  (volume.restrict (innerHalfDisk upper))).toReal *
                (eLpNorm (W.inner : ℂ → E₂) (ENNReal.ofReal q)
                  (volume.restrict (innerHalfDisk upper))).toReal) := by
        calc ‖∫ z in innerHalfDisk upper,
                boundedOscExp plus upper x z • B (ψ.toFun z) (W.toFun z)‖
            ≤ ∫ z in innerHalfDisk upper,
                ‖boundedOscExp plus upper x z • B (ψ.toFun z) (W.toFun z)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ z in innerHalfDisk upper,
                ‖B (ψ.inner z) (W.inner z)‖ * Real.exp (-2 * |x| * |z.im|) := by
              refine integral_mono_ae hint_in.norm hprod_in_int ?_
              filter_upwards [ae_restrict_mem hm_in,
                ae_restrict_of_ae_restrict_of_subset hsub_in ψ.toFun_ae_eq_inner,
                ae_restrict_of_ae_restrict_of_subset hsub_in W.toFun_ae_eq_inner] with z hz hψz hWz
              rw [hψz, hWz, boundedOscExp_eq_oscExp hsign, norm_smul, mul_comm]
              exact mul_le_mul_of_nonneg_left (norm_oscExp_inner_le_exp hsign.le hz) (norm_nonneg _)
          _ ≤ _ := hbil_in_bound
      have hout_norm_le :
          ‖∫ z in outerHalfDisk upper,
              boundedOscExp plus upper x z • B (ψ.toFun z) (W.toFun z)‖ ≤
            D * (‖B‖ * (eLpNorm (ψ.outer : ℂ → E₁) (ENNReal.ofReal p)
                  (volume.restrict (innerHalfDisk (!upper)))).toReal *
                (eLpNorm (W.outer : ℂ → E₂) (ENNReal.ofReal q)
                  (volume.restrict (innerHalfDisk (!upper)))).toReal) := by
        have hout_eq := trace_outer_integrand_ae_eq upper (boundedOscExp plus upper x) B ψ W
        have hint_w' : IntegrableOn
            (fun w ↦ ((‖w‖ ^ ((4 : ℝ) - 4) : ℝ) : ℂ) •
              (boundedOscExp plus upper x w⁻¹ • B (ψ.outer w) (W.outer w)))
            (innerHalfDisk (!upper)) volume :=
          ((integrableOn_outerHalfDisk_iff upper _).mp hint_out).congr_fun_ae hout_eq
        rw [integral_outerHalfDisk_eq, integral_congr_ae hout_eq]
        calc ‖∫ w in innerHalfDisk (!upper),
                ((‖w‖ ^ ((4 : ℝ) - 4) : ℝ) : ℂ) •
                  (boundedOscExp plus upper x w⁻¹ • B (ψ.outer w) (W.outer w))‖
            ≤ ∫ w in innerHalfDisk (!upper),
                ‖((‖w‖ ^ ((4 : ℝ) - 4) : ℝ) : ℂ) •
                  (boundedOscExp plus upper x w⁻¹ • B (ψ.outer w) (W.outer w))‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ w in innerHalfDisk (!upper),
                ‖B (ψ.outer w) (W.outer w)‖ * Real.exp (-2 * |x| * |w.im|) := by
              refine integral_mono_ae hint_w'.norm hprod_out_int ?_
              filter_upwards [ae_restrict_mem hm_out] with w hw
              rw [sub_self, Real.rpow_zero, Complex.ofReal_one, one_smul,
                boundedOscExp_eq_oscExp hsign, norm_smul, mul_comm]
              exact mul_le_mul_of_nonneg_left (norm_oscExp_inv_le_exp hsign.le hw) (norm_nonneg _)
          _ ≤ _ := hbil_out_bound
      have hcomb := norm_halfPlaneTrace_of_inner_outer_le upper (boundedOscExp plus upper x) B ψ W
        hint_in hint_out hD_nn hin_norm_le hout_norm_le
      rw [max_self] at hcomb
      have hC₁_eq : Real.pi⁻¹ * D = C₁ * |x| ^ (-(1 - 1 / μ)) := by dsimp [C₁, D]; ring
      calc ‖halfPlaneTrace upper (boundedOscExp plus upper x) B ψ.toFun W.toFun‖
          ≤ (Real.pi⁻¹ * D) * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper := hcomb
        _ = C₁ * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper * |x| ^ (-(1 - 1 / μ)) := by
            rw [hC₁_eq]; ring
        _ ≤ C * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper * |x| ^ (-(1 - 1 / μ)) := by
            gcongr; exact le_max_right _ _
    rw [mul_min_of_nonneg _ _ hM_nn]
    exact le_min hbd1 hbd2
  · rw [not_lt] at hsign
    have hzero : halfPlaneTrace upper (boundedOscExp plus upper x) B ψ.toFun W.toFun = 0 := by
      simp [halfPlaneTrace_def, boundedOscExp_eq_zero hsign]
    rw [hzero, norm_zero]
    exact mul_nonneg hM_nn (le_min zero_le_one (Real.rpow_nonneg (abs_nonneg x) _))

/-- Continuity of `x ↦ halfPlaneTrace upper (boundedOscExp plus upper x) B ψ.toFun W.toFun` on
`ℝ \ {0}` for `ν ≥ 3` data. -/
theorem continuousOn_halfPlaneTrace_osc {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {p q μ ν : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    (hν3 : 3 ≤ ν) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (plus upper : Bool) (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (ψ : InvWeightedLp (ENNReal.ofReal p) 0 E₁)
    (W : InvWeightedLp (ENNReal.ofReal q) ν E₂) :
    ContinuousOn
      (fun x : ℝ ↦ halfPlaneTrace upper (boundedOscExp plus upper x) B ψ.toFun W.toFun)
      ({0} : Set ℝ)ᶜ := by
  intro x₀ hx₀
  rw [mem_compl_iff, mem_singleton_iff] at hx₀
  set s : ℝ := (if upper then (1 : ℝ) else -1) * (if plus then 1 else -1)
  have hs_ne : s ≠ 0 := by cases upper <;> cases plus <;> norm_num [s]
  rcases lt_or_gt_of_ne (mul_ne_zero hs_ne hx₀) with hneg | hpos
  · have h1 := integrableOn_halfPlaneTrace hp1 hq1 hμ2 hpqμ hν3 upper
      (fun _ ↦ (1 : ℂ)) measurable_const (fun _ _ ↦ by simp) B ψ W
    have hint_bd : IntegrableOn (fun z : ℂ ↦ ‖B (ψ.toFun z) (W.toFun z)‖)
        (halfPlane upper) volume := by
      rw [IntegrableOn]
      simpa only [one_smul] using h1.norm
    have hU_open : IsOpen {x : ℝ | s * x < 0} :=
      isOpen_lt (continuous_const.mul continuous_id) continuous_const
    have hU_nhds : {x : ℝ | s * x < 0} ∈ 𝓝 x₀ := hU_open.mem_nhds hneg
    have hlim : Tendsto
        (fun x : ℝ ↦ ∫ z in halfPlane upper,
          boundedOscExp plus upper x z • B (ψ.toFun z) (W.toFun z))
        (𝓝 x₀)
        (𝓝 (∫ z in halfPlane upper,
          boundedOscExp plus upper x₀ z • B (ψ.toFun z) (W.toFun z))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun z ↦ ‖B (ψ.toFun z) (W.toFun z)‖) ?_ ?_ hint_bd ?_
      · filter_upwards with x
        exact ((measurable_boundedOscExp plus upper x).aestronglyMeasurable.restrict).smul
          (by have ha := h1.aestronglyMeasurable; simpa only [one_smul] using ha)
      · filter_upwards with x
        filter_upwards [ae_restrict_mem (measurableSet_halfPlane upper)] with z hz
        rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_boundedOscExp_le_one plus upper x z hz)
      · filter_upwards with z
        have hcont_z : Continuous (fun x : ℝ ↦ oscExp plus x z • B (ψ.toFun z) (W.toFun z)) :=
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).smul continuous_const
        have heq_nhds : (fun x : ℝ ↦ oscExp plus x z • B (ψ.toFun z) (W.toFun z)) =ᶠ[𝓝 x₀]
            fun x : ℝ ↦ boundedOscExp plus upper x z • B (ψ.toFun z) (W.toFun z) :=
          Eventually.mono hU_nhds fun x hx ↦ by dsimp only; rw [boundedOscExp_eq_oscExp hx]
        have ht := hcont_z.continuousAt.tendsto.congr' heq_nhds
        rw [← boundedOscExp_eq_oscExp hneg] at ht
        exact ht
    exact ContinuousAt.continuousWithinAt
      ((continuous_const_smul (-(Real.pi : ℂ)⁻¹)).continuousAt.tendsto.comp hlim)
  · have hU_open : IsOpen {x : ℝ | 0 < s * x} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_id)
    have hU_nhds : {x : ℝ | 0 < s * x} ∈ 𝓝 x₀ := hU_open.mem_nhds hpos
    have hx₀_zero : halfPlaneTrace upper (boundedOscExp plus upper x₀) B ψ.toFun W.toFun = 0 := by
      simp [halfPlaneTrace_def, boundedOscExp_eq_zero hpos.le]
    have hconst :
        (fun x : ℝ ↦ halfPlaneTrace upper (boundedOscExp plus upper x) B ψ.toFun W.toFun) =ᶠ[
          𝓝 x₀] fun _ ↦ (0 : E₃) := by
      filter_upwards [hU_nhds] with x hx
      simp [halfPlaneTrace_def, boundedOscExp_eq_zero hx.le]
    rw [ContinuousWithinAt, hx₀_zero]
    exact tendsto_const_nhds.congr' (hconst.symm.filter_mono nhdsWithin_le_nhds)

/-- Square-integrability on `ℝ` of `x ↦ min 1 (|x| ^ (-α))` whenever `1 / 2 < α`. -/
theorem memLp_two_min_one_abs_rpow {α : ℝ} (hα : 1 / 2 < α) :
    MemLp (fun x : ℝ ↦ min 1 (|x| ^ (-α))) 2 volume := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ min 1 (|x| ^ (-α))) volume :=
    (measurable_const.min (continuous_abs.measurable.pow_const (-α))).aestronglyMeasurable
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  refine (integrable_norm_rpow_iff hm (by norm_num) ENNReal.ofReal_ne_top).1 ?_
  rw [ENNReal.toReal_ofReal (by norm_num)]
  have hIoi : IntegrableOn (fun x : ℝ ↦ ‖min 1 (|x| ^ (-α))‖ ^ (2 : ℝ)) (Ioi 1) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -2 * α < -1) zero_lt_one).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioi
    have hx1 : 1 < x := mem_Ioi.mp hx
    have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hrpow_le : x ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by linarith)
    rw [abs_of_pos hx_pos, min_eq_right hrpow_le,
      Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _), ← Real.rpow_mul hx_pos.le,
      show -α * 2 = -2 * α by ring]
  have hIio : IntegrableOn (fun x : ℝ ↦ ‖min 1 (|x| ^ (-α))‖ ^ (2 : ℝ)) (Iio (-1)) volume := by
    have hIoi' : IntegrableOn (fun x : ℝ ↦ ‖min 1 (|x| ^ (-α))‖ ^ (2 : ℝ))
        (Ioi (-(-1 : ℝ))) volume := by
      simpa only [neg_neg] using hIoi
    refine hIoi'.comp_neg_Iio.congr_fun (fun x _ ↦ ?_) measurableSet_Iio
    simp only [abs_neg]
  have hIcc : IntegrableOn (fun x : ℝ ↦ ‖min 1 (|x| ^ (-α))‖ ^ (2 : ℝ)) (Icc (-1) 1) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).mono'
      (hm.norm.aemeasurable.pow_const 2).aestronglyMeasurable.restrict (.of_forall fun x ↦ ?_)
    have h0 : 0 ≤ min 1 (|x| ^ (-α)) := le_min zero_le_one (Real.rpow_nonneg (abs_nonneg x) _)
    have h1 : min 1 (|x| ^ (-α)) ≤ 1 := min_le_left _ _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_of_nonneg h0]
    exact Real.rpow_le_one h0 h1 (by norm_num)
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (-1 : ℝ)),
    ← Icc_union_Ioi_eq_Ici (by norm_num : (-1 : ℝ) ≤ 1)]
  exact hIio.union (hIcc.union hIoi)

/-- Any function `f : ℝ → E` continuous on `ℝ \ {0}` and dominated pointwise by
`M * min 1 (|x| ^ (-α))` with `1 / 2 < α` belongs to `L^2(ℝ; E)`. -/
theorem memLp_two_of_continuousOn_compl_zero_of_bound {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf_cont : ContinuousOn f ({0} : Set ℝ)ᶜ) {M α : ℝ} (hα : 1 / 2 < α)
    (hf_bd : ∀ x : ℝ, ‖f x‖ ≤ M * min 1 (|x| ^ (-α))) :
    MemLp f 2 volume := by
  have hm : AEStronglyMeasurable f volume := by
    have hsub : (volume.restrict ({0} : Set ℝ)ᶜ) = volume := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      rw [ae_iff]
      simp
    rw [← hsub]
    exact hf_cont.aestronglyMeasurable (measurableSet_singleton 0).compl
  refine ((memLp_two_min_one_abs_rpow hα).const_mul (max M 0)).mono hm (.of_forall fun x ↦ ?_)
  have hmin_nn : 0 ≤ min 1 (|x| ^ (-α)) := le_min zero_le_one (Real.rpow_nonneg (abs_nonneg x) _)
  rw [Real.norm_of_nonneg (mul_nonneg (le_max_right M 0) hmin_nn)]
  exact (hf_bd x).trans (mul_le_mul_of_nonneg_right (le_max_left M 0) hmin_nn)

end HalfPlaneTraceEstimates

end PaperLib.VekuaCauchyTransform

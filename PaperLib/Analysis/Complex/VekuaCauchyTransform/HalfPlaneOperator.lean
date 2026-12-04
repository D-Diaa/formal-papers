/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.VekuaCauchyTransform.BoundedDomain
public import PaperLib.Analysis.Complex.VekuaCauchyTransform.HalfPlane

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Boundedness of the Half-Plane Oscillatory Cauchy-Green Operator

This module proves uniform supremum and global supercritical Hölder bounds for the half-plane
oscillatory Cauchy-Green operator `PaperLib.VekuaCauchyTransform.halfPlaneCauchy` and packages it
as a continuous `ℂ`-linear operator `PaperLib.VekuaCauchyTransform.halfPlaneCauchyCLM` from
`InvWeightedLp p 0 E₁` into `HolderSpace (supercriticalHolderExponent μ hμ) ℂ E₃` for weight
`ν = 2` data.

## Main declarations

* `PaperLib.VekuaCauchyTransform.memLp_mul_of_nonneg`,
  `PaperLib.VekuaCauchyTransform.memLp_bilin_of_memLp`: Hölder product estimates on restricted
  Lebesgue measures.
* `PaperLib.VekuaCauchyTransform.norm_halfPlaneCauchy_le_and_sub_le`: uniform supremum and global
  `((μ - 2) / μ)`-Hölder estimates across all half-planes, bounded oscillatory multipliers,
  bilinear maps, and weights.
* `PaperLib.VekuaCauchyTransform.halfPlaneCauchyCLM`,
  `PaperLib.VekuaCauchyTransform.halfPlaneCauchyCLM_apply`,
  `PaperLib.VekuaCauchyTransform.norm_halfPlaneCauchyCLM_le`: bounded `ℂ`-linear half-plane
  operator into `HolderSpace (supercriticalHolderExponent μ hμ) ℂ E₃`.
-/

public section

noncomputable section

namespace PaperLib.VekuaCauchyTransform

open TauCeti

open _root_.Complex MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Real PaperLib.VekuaCauchyTransform

private theorem holderConjugate_of_two_lt {p : ℝ} (hp : 2 < p) :
    p.HolderConjugate (p / (p - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨by linarith, ?_⟩
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp
  ring

private theorem conjugate_lt_two_of_two_lt {p : ℝ} (hp : 2 < p) :
    p / (p - 1) < 2 := by
  have hp1 : 0 < p - 1 := by linarith
  rw [div_lt_iff₀ hp1]
  linarith

private theorem memLp_sub_inv_norm_of_bounded {G : Set ℂ} (hG : Bornology.IsBounded G)
    {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) (k : ℂ) :
    MemLp (fun z : ℂ ↦ ‖z - k‖⁻¹) (ENNReal.ofReal q) (volume.restrict G) := by
  have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : AEStronglyMeasurable (fun z : ℂ ↦ ‖z - k‖⁻¹) (volume.restrict G) :=
    (measurable_id.sub measurable_const).norm.inv.aestronglyMeasurable
  refine (integrable_norm_rpow_iff hm hq_ne hq_top).1 ?_
  rw [ENNReal.toReal_ofReal hq0.le]
  obtain ⟨R, hR⟩ := hG.subset_ball k
  have hint : IntegrableOn (fun z : ℂ ↦ ‖k - z‖ ^ (-q)) (ball k R) volume :=
    integrableOn_norm_sub_rpow_ball (E := ℂ) (mu := volume) (s := -q)
      (by rw [Complex.finrank_real_complex]; norm_num; linarith) k
  have hint_eq : IntegrableOn (fun z : ℂ ↦ ‖‖z - k‖⁻¹‖ ^ q) (ball k R) volume := by
    refine hint.congr_fun (fun z _ ↦ ?_) measurableSet_ball
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), Real.inv_rpow (norm_nonneg _),
      ← Real.rpow_neg (norm_nonneg _), norm_sub_rev]
  exact hint_eq.mono_set hR

private theorem eLpNorm_toReal_eq_integral_rpow {E : Type*} [NormedAddCommGroup E]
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

/-- Scalar Hölder product lemma for nonnegative real functions on `volume.restrict S`. -/
theorem memLp_mul_of_nonneg {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (habc : 1 / a + 1 / b = 1 / c) {S : Set ℂ}
    {f g : ℂ → ℝ} (hf_nn : ∀ z, 0 ≤ f z) (hg_nn : ∀ z, 0 ≤ g z)
    (hf : MemLp f (ENNReal.ofReal a) (volume.restrict S))
    (hg : MemLp g (ENNReal.ofReal b) (volume.restrict S)) :
    MemLp (fun z ↦ f z * g z) (ENNReal.ofReal c) (volume.restrict S) ∧
      (eLpNorm (fun z ↦ f z * g z) (ENNReal.ofReal c) (volume.restrict S)).toReal ≤
        (eLpNorm f (ENNReal.ofReal a) (volume.restrict S)).toReal *
          (eLpNorm g (ENNReal.ofReal b) (volume.restrict S)).toReal := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  set a' : ℝ := a / c
  set b' : ℝ := b / c
  have ha'b' : a'.HolderConjugate b' := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_lt_div hc0]
      have hinv : 1 / a < 1 / c := by linarith [one_div_pos.mpr hb0]
      exact (one_div_lt_one_div ha0 hc0).mp hinv
    · dsimp [a', b']
      calc (a / c)⁻¹ + (b / c)⁻¹
          = c / a + c / b := by rw [inv_div, inv_div]
        _ = (1 / a + 1 / b) * c := by ring
        _ = (1 / c) * c := by rw [habc]
        _ = 1 := one_div_mul_cancel hc0.ne'
  have hF_aesm : AEStronglyMeasurable (fun z ↦ f z ^ c) (volume.restrict S) :=
    (hf.aestronglyMeasurable.aemeasurable.pow_const c).aestronglyMeasurable
  have hG_aesm : AEStronglyMeasurable (fun z ↦ g z ^ c) (volume.restrict S) :=
    (hg.aestronglyMeasurable.aemeasurable.pow_const c).aestronglyMeasurable
  have hf_int : Integrable (fun z ↦ ‖f z‖ ^ a) (volume.restrict S) := by
    have h := (integrable_norm_rpow_iff hf.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr ha0).ne' ENNReal.ofReal_ne_top).mpr hf
    simpa only [ENNReal.toReal_ofReal ha0.le] using h
  have hg_int : Integrable (fun z ↦ ‖g z‖ ^ b) (volume.restrict S) := by
    have h := (integrable_norm_rpow_iff hg.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hb0).ne' ENNReal.ofReal_ne_top).mpr hg
    simpa only [ENNReal.toReal_ofReal hb0.le] using h
  have hF : MemLp (fun z ↦ f z ^ c) (ENNReal.ofReal a') (volume.restrict S) := by
    refine (integrable_norm_rpow_iff hF_aesm (ENNReal.ofReal_pos.mpr ha'b'.pos).ne'
      ENNReal.ofReal_ne_top).1 ?_
    rw [ENNReal.toReal_ofReal ha'b'.nonneg]
    refine hf_int.congr (.of_forall fun z ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (hf_nn z), Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn z) _),
      ← Real.rpow_mul (hf_nn z)]
    congr 1
    dsimp [a']
    field_simp
  have hG : MemLp (fun z ↦ g z ^ c) (ENNReal.ofReal b') (volume.restrict S) := by
    refine (integrable_norm_rpow_iff hG_aesm (ENNReal.ofReal_pos.mpr ha'b'.symm.pos).ne'
      ENNReal.ofReal_ne_top).1 ?_
    rw [ENNReal.toReal_ofReal ha'b'.symm.nonneg]
    refine hg_int.congr (.of_forall fun z ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (hg_nn z), Real.norm_of_nonneg (Real.rpow_nonneg (hg_nn z) _),
      ← Real.rpow_mul (hg_nn z)]
    congr 1
    dsimp [b']
    field_simp
  have ht : (ENNReal.ofReal a').HolderTriple (ENNReal.ofReal b') 1 := by
    rw [ENNReal.holderTriple_iff, inv_one, ← ENNReal.ofReal_inv_of_pos ha'b'.pos,
      ← ENNReal.ofReal_inv_of_pos ha'b'.symm.pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr ha'b'.nonneg) (inv_nonneg.mpr ha'b'.symm.nonneg),
      ha'b'.inv_add_inv_eq_one, ENNReal.ofReal_one]
  have hFG_int : Integrable (fun z ↦ f z ^ c * g z ^ c) (volume.restrict S) :=
    memLp_one_iff_integrable.mp (hF.mul hG)
  have hprod_aesm : AEStronglyMeasurable (fun z ↦ f z * g z) (volume.restrict S) :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hprod : MemLp (fun z ↦ f z * g z) (ENNReal.ofReal c) (volume.restrict S) := by
    refine (integrable_norm_rpow_iff hprod_aesm (ENNReal.ofReal_pos.mpr hc0).ne'
      ENNReal.ofReal_ne_top).1 ?_
    rw [ENNReal.toReal_ofReal hc0.le]
    refine hFG_int.congr (.of_forall fun z ↦ ?_)
    dsimp only
    rw [← Real.mul_rpow (hf_nn z) (hg_nn z),
      Real.norm_of_nonneg (mul_nonneg (hf_nn z) (hg_nn z))]
  refine ⟨hprod, ?_⟩
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg ha'b'
    (.of_forall fun z ↦ Real.rpow_nonneg (hf_nn z) c)
    (.of_forall fun z ↦ Real.rpow_nonneg (hg_nn z) c) hF hG
  have hI₁ : 0 ≤ ∫ z in S, (f z ^ c) ^ a' :=
    integral_nonneg fun z ↦ Real.rpow_nonneg (Real.rpow_nonneg (hf_nn z) c) a'
  have hI₂ : 0 ≤ ∫ z in S, (g z ^ c) ^ b' :=
    integral_nonneg fun z ↦ Real.rpow_nonneg (Real.rpow_nonneg (hg_nn z) c) b'
  have hI₁₂ : 0 ≤ ∫ z in S, f z ^ c * g z ^ c :=
    integral_nonneg fun z ↦ mul_nonneg (Real.rpow_nonneg (hf_nn z) c) (Real.rpow_nonneg (hg_nn z) c)
  have hpow : (∫ z in S, f z ^ c * g z ^ c) ^ (1 / c) ≤
      ((∫ z in S, (f z ^ c) ^ a') ^ (1 / a') * (∫ z in S, (g z ^ c) ^ b') ^ (1 / b')) ^ (1 / c) :=
    Real.rpow_le_rpow hI₁₂ hholder (by positivity)
  rw [Real.mul_rpow (Real.rpow_nonneg hI₁ _) (Real.rpow_nonneg hI₂ _),
    ← Real.rpow_mul hI₁, ← Real.rpow_mul hI₂] at hpow
  have hpow_a : (1 / a') * (1 / c) = 1 / a := by
    dsimp [a']
    field_simp
  have hpow_b : (1 / b') * (1 / c) = 1 / b := by
    dsimp [b']
    field_simp
  rw [hpow_a, hpow_b] at hpow
  have hL : (eLpNorm (fun z ↦ f z * g z) (ENNReal.ofReal c) (volume.restrict S)).toReal =
      (∫ z in S, f z ^ c * g z ^ c) ^ (1 / c) := by
    rw [eLpNorm_toReal_eq_integral_rpow hc0 hprod]
    congr 1
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn z) (hg_nn z)), Real.mul_rpow (hf_nn z) (hg_nn z)]
  have hR₁ : (eLpNorm f (ENNReal.ofReal a) (volume.restrict S)).toReal =
      (∫ z in S, (f z ^ c) ^ a') ^ (1 / a) := by
    rw [eLpNorm_toReal_eq_integral_rpow ha0 hf]
    congr 1
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (hf_nn z), ← Real.rpow_mul (hf_nn z)]
    congr 1
    dsimp [a']
    field_simp
  have hR₂ : (eLpNorm g (ENNReal.ofReal b) (volume.restrict S)).toReal =
      (∫ z in S, (g z ^ c) ^ b') ^ (1 / b) := by
    rw [eLpNorm_toReal_eq_integral_rpow hb0 hg]
    congr 1
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (hg_nn z), ← Real.rpow_mul (hg_nn z)]
    congr 1
    dsimp [b']
    field_simp
  rwa [hL, hR₁, hR₂]

/-- Bilinear `L^p × L^q → L^μ` product bound on `volume.restrict S` for `1/p + 1/q = 1/μ`. -/
theorem memLp_bilin_of_memLp {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hμ1 : 1 ≤ μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    {S : Set ℂ} (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃) {u : ℂ → E₁} {v : ℂ → E₂}
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict S))
    (hv : MemLp v (ENNReal.ofReal q) (volume.restrict S)) :
    MemLp (fun z ↦ B (u z) (v z)) (ENNReal.ofReal μ) (volume.restrict S) ∧
      (eLpNorm (fun z ↦ B (u z) (v z)) (ENNReal.ofReal μ) (volume.restrict S)).toReal ≤
        ‖B‖ * (eLpNorm u (ENNReal.ofReal p) (volume.restrict S)).toReal *
          (eLpNorm v (ENNReal.ofReal q) (volume.restrict S)).toReal := by
  obtain ⟨hprod, hprod_le⟩ := memLp_mul_of_nonneg hp1 hq1 hμ1 hpqμ
    (fun z ↦ norm_nonneg (u z)) (fun z ↦ norm_nonneg (v z)) hu.norm hv.norm
  have haesm : AEStronglyMeasurable (fun z ↦ B (u z) (v z)) (volume.restrict S) :=
    B.continuous₂.comp_aestronglyMeasurable (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)
  have hscaled : MemLp (fun z ↦ ‖B‖ * (‖u z‖ * ‖v z‖)) (ENNReal.ofReal μ) (volume.restrict S) :=
    hprod.const_smul ‖B‖
  have hmem : MemLp (fun z ↦ B (u z) (v z)) (ENNReal.ofReal μ) (volume.restrict S) := by
    refine hscaled.mono' haesm (.of_forall fun z ↦ ?_)
    rw [← mul_assoc]
    exact B.le_opNorm₂ (u z) (v z)
  refine ⟨hmem, ?_⟩
  have hmono : eLpNorm (fun z ↦ B (u z) (v z)) (ENNReal.ofReal μ) (volume.restrict S) ≤
      eLpNorm (fun z ↦ ‖B‖ * (‖u z‖ * ‖v z‖)) (ENNReal.ofReal μ) (volume.restrict S) :=
    eLpNorm_mono_ae haesm (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg B)
        (mul_nonneg (norm_nonneg (u z)) (norm_nonneg (v z)))), ← mul_assoc]
      exact B.le_opNorm₂ (u z) (v z))
  have hreal : (eLpNorm (fun z ↦ B (u z) (v z)) (ENNReal.ofReal μ) (volume.restrict S)).toReal ≤
      (eLpNorm (fun z ↦ ‖B‖ * (‖u z‖ * ‖v z‖)) (ENNReal.ofReal μ) (volume.restrict S)).toReal :=
    ENNReal.toReal_mono hscaled.eLpNorm_lt_top.ne hmono
  have hsmul : (eLpNorm (fun z ↦ ‖B‖ * (‖u z‖ * ‖v z‖)) (ENNReal.ofReal μ)
        (volume.restrict S)).toReal =
      ‖B‖ * (eLpNorm (fun z ↦ ‖u z‖ * ‖v z‖) (ENNReal.ofReal μ) (volume.restrict S)).toReal := by
    change (eLpNorm (‖B‖ • fun z ↦ ‖u z‖ * ‖v z‖) (ENNReal.ofReal μ) (volume.restrict S)).toReal = _
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm,
      Real.norm_of_nonneg (norm_nonneg B), ENNReal.toReal_ofReal (norm_nonneg B)]
  rw [hsmul] at hreal
  have hnorm_u : (eLpNorm (fun z ↦ ‖u z‖) (ENNReal.ofReal p) (volume.restrict S)).toReal =
      (eLpNorm u (ENNReal.ofReal p) (volume.restrict S)).toReal :=
    congrArg ENNReal.toReal (eLpNorm_norm u hu.aestronglyMeasurable)
  have hnorm_v : (eLpNorm (fun z ↦ ‖v z‖) (ENNReal.ofReal q) (volume.restrict S)).toReal =
      (eLpNorm v (ENNReal.ofReal q) (volume.restrict S)).toReal :=
    congrArg ENNReal.toReal (eLpNorm_norm v hv.aestronglyMeasurable)
  rw [hnorm_u, hnorm_v] at hprod_le
  calc (eLpNorm (fun z ↦ B (u z) (v z)) (ENNReal.ofReal μ) (volume.restrict S)).toReal
      ≤ ‖B‖ * (eLpNorm (fun z ↦ ‖u z‖ * ‖v z‖) (ENNReal.ofReal μ)
          (volume.restrict S)).toReal := hreal
    _ ≤ ‖B‖ * ((eLpNorm u (ENNReal.ofReal p) (volume.restrict S)).toReal *
          (eLpNorm v (ENNReal.ofReal q) (volume.restrict S)).toReal) :=
        mul_le_mul_of_nonneg_left hprod_le (norm_nonneg B)
    _ = ‖B‖ * (eLpNorm u (ENNReal.ofReal p) (volume.restrict S)).toReal *
          (eLpNorm v (ENNReal.ofReal q) (volume.restrict S)).toReal := by ring

private def rotUnit (w : ℂ) : ℂ :=
  if w = 0 then 0 else w / star w

private theorem measurable_rotUnit : Measurable rotUnit :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_id.div continuous_star.measurable)

private theorem norm_rotUnit_le_one (w : ℂ) : ‖rotUnit w‖ ≤ 1 := by
  dsimp [rotUnit]
  split_ifs with hw
  · simp
  · simp only [norm_div, Complex.norm_conj]
    rw [div_self (norm_ne_zero_iff.mpr hw)]

private theorem rotUnit_mul_rpow_inv_sq {w : ℂ} (hw : w ≠ 0) :
    rotUnit w * (w ^ 2)⁻¹ = ((‖w‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
  dsimp [rotUnit]
  split_ifs with h0
  · exact absurd h0 hw
  have hns : (Complex.normSq w : ℂ) = w * (starRingEnd ℂ) w := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hrp : ((‖w‖ ^ (-2 : ℝ) : ℝ) : ℂ) = (w * (starRingEnd ℂ) w)⁻¹ := by
    have h1 : (‖w‖ ^ (-2 : ℝ) : ℝ) = (Complex.normSq w)⁻¹ := by
      rw [Complex.normSq_eq_norm_sq, ← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_neg (norm_nonneg w)]
      norm_num
    rw [h1, Complex.ofReal_inv, hns]
  rw [hrp]
  change w / (starRingEnd ℂ) w * (w ^ 2)⁻¹ = (w * (starRingEnd ℂ) w)⁻¹
  have hsw : (starRingEnd ℂ) w ≠ 0 := star_ne_zero.mpr hw
  field_simp [hw, hsw]

private def eInv (upper : Bool) (e : ℂ → ℂ) (w : ℂ) : ℂ := by
  classical
  exact if w ∈ innerHalfDisk (!upper) ∧ ‖w‖ < 1 then e w⁻¹ else 0

private theorem measurable_eInv (upper : Bool) {e : ℂ → ℂ} (he : Measurable e) :
    Measurable (eInv upper e) := by
  classical
  exact Measurable.ite
    ((measurableSet_innerHalfDisk (!upper)).inter (continuous_norm.measurable measurableSet_Iio))
    (he.comp measurable_id.inv) measurable_const

private theorem norm_eInv_le_one (upper : Bool) {e : ℂ → ℂ}
    (he_bd : ∀ z ∈ halfPlane upper, ‖e z‖ ≤ 1) (w : ℂ) :
    ‖eInv upper e w‖ ≤ 1 := by
  classical
  dsimp [eInv]
  split_ifs with hw
  · refine he_bd w⁻¹ ?_
    have hw0 : w ≠ 0 := fun h ↦ by cases upper <;> simp [h] at hw
    have hnorm : 1 < ‖w⁻¹‖ := by
      rw [norm_inv]
      exact one_lt_inv₀ (norm_pos_iff.mpr hw0) |>.mpr hw.2
    cases upper
    · rw [halfPlane_false]
      simp only [Bool.not_false, innerHalfDisk_true] at hw
      refine lowerOuterHalfDisk_subset_lowerHalfPlane (mem_lowerOuterHalfDisk.mpr ⟨hnorm, ?_⟩)
      rw [Complex.inv_im]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (mem_upperInnerHalfDisk.mp hw.1).2)
        (Complex.normSq_pos.mpr hw0)
    · rw [halfPlane_true]
      simp only [Bool.not_true, innerHalfDisk_false] at hw
      refine upperOuterHalfDisk_subset_upperHalfPlane (mem_upperOuterHalfDisk.mpr ⟨hnorm, ?_⟩)
      rw [Complex.inv_im]
      exact div_pos (neg_pos_of_neg (mem_lowerInnerHalfDisk.mp hw.1).2)
        (Complex.normSq_pos.mpr hw0)
  · simp

private theorem eInv_ae_eq (upper : Bool) (e : ℂ → ℂ) :
    eInv upper e =ᵐ[volume.restrict (innerHalfDisk (!upper))] fun w ↦ e w⁻¹ := by
  classical
  have hsphere : ∀ᵐ w ∂(volume : Measure ℂ), w ∉ sphere (0 : ℂ) 1 :=
    measure_mono_null (fun _ hw ↦ not_not.mp hw) (Measure.addHaar_sphere volume (0 : ℂ) 1)
  filter_upwards [ae_restrict_mem (measurableSet_innerHalfDisk (!upper)),
    ae_restrict_of_ae hsphere] with w hw hsph
  have hle : ‖w‖ ≤ 1 := mem_unitClosedDisk.mp (innerHalfDisk_subset_unitClosedDisk (!upper) hw)
  have hne : ‖w‖ ≠ 1 := fun h ↦ hsph (mem_sphere_zero_iff_norm.mpr h)
  dsimp [eInv]
  split_ifs with hcond
  · rfl
  · exact absurd ⟨hw, lt_of_le_of_ne hle hne⟩ hcond

private def halfPlaneInnerData {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (upper : Bool) (e : ℂ → ℂ) (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (ψ : InvWeightedLp p 0 E₁) (W : InvWeightedLp q 2 E₂) : ℂ → E₃ :=
  (innerHalfDisk upper).indicator fun z ↦ e z • B (ψ.inner z) (W.inner z)

private def halfPlaneOuterData {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (upper : Bool) (e : ℂ → ℂ) (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (ψ : InvWeightedLp p 0 E₁) (W : InvWeightedLp q 2 E₂) : ℂ → E₃ :=
  (innerHalfDisk (!upper)).indicator fun w ↦
    (rotUnit w * eInv upper e w) • B (ψ.outer w) (W.outer w)

private theorem memLp_halfPlaneInnerData {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (upper : Bool) (e : ℂ → ℂ) (he : Measurable e) (he_bd : ∀ z ∈ halfPlane upper, ‖e z‖ ≤ 1)
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (ψ : InvWeightedLp (ENNReal.ofReal p) 0 E₁) (W : InvWeightedLp (ENNReal.ofReal q) 2 E₂) :
    MemLp (halfPlaneInnerData upper e B ψ W) (ENNReal.ofReal μ)
        (volume.restrict unitClosedDisk) ∧
      (eLpNorm (halfPlaneInnerData upper e B ψ W) (ENNReal.ofReal μ)
          (volume.restrict unitClosedDisk)).toReal ≤
        ‖B‖ * (eLpNorm (W.inner : ℂ → E₂) (ENNReal.ofReal q)
            (volume.restrict (innerHalfDisk upper))).toReal *
          (eLpNorm (ψ.inner : ℂ → E₁) (ENNReal.ofReal p)
            (volume.restrict (innerHalfDisk upper))).toReal := by
  have hsub := innerHalfDisk_subset_unitClosedDisk upper
  have hm := measurableSet_innerHalfDisk upper
  have hψ : MemLp (ψ.inner : ℂ → E₁) (ENNReal.ofReal p) (volume.restrict (innerHalfDisk upper)) :=
    (Lp.memLp ψ.inner).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hW : MemLp (W.inner : ℂ → E₂) (ENNReal.ofReal q) (volume.restrict (innerHalfDisk upper)) :=
    (Lp.memLp W.inner).mono_measure (Measure.restrict_mono hsub le_rfl)
  obtain ⟨hbil, hbil_le⟩ :=
    memLp_bilin_of_memLp hp1.le hq1.le (by linarith : 1 ≤ μ) hpqμ B hψ hW
  set g : ℂ → E₃ := fun z ↦ e z • B (ψ.inner z) (W.inner z)
  have hg_aesm : AEStronglyMeasurable g (volume.restrict (innerHalfDisk upper)) :=
    he.aestronglyMeasurable.restrict.smul hbil.aestronglyMeasurable
  have hg_mem : MemLp g (ENNReal.ofReal μ) (volume.restrict (innerHalfDisk upper)) := by
    refine hbil.mono hg_aesm ?_
    filter_upwards [ae_restrict_mem hm] with z hz
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (he_bd z (innerHalfDisk_subset_halfPlane upper hz))
  have hg_le : (eLpNorm g (ENNReal.ofReal μ) (volume.restrict (innerHalfDisk upper))).toReal ≤
      (eLpNorm (fun z ↦ B (ψ.inner z) (W.inner z)) (ENNReal.ofReal μ)
        (volume.restrict (innerHalfDisk upper))).toReal := by
    refine ENNReal.toReal_mono hbil.eLpNorm_lt_top.ne (eLpNorm_mono_ae hg_aesm ?_)
    filter_upwards [ae_restrict_mem hm] with z hz
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (he_bd z (innerHalfDisk_subset_halfPlane upper hz))
  have hind : MemLp (halfPlaneInnerData upper e B ψ W) (ENNReal.ofReal μ)
      (volume.restrict unitClosedDisk) := by
    rw [halfPlaneInnerData, memLp_indicator_iff_restrict hm.nullMeasurableSet,
      Measure.restrict_restrict hm, Set.inter_eq_left.mpr hsub]
    exact hg_mem
  have heq_norm : (eLpNorm (halfPlaneInnerData upper e B ψ W) (ENNReal.ofReal μ)
        (volume.restrict unitClosedDisk)).toReal =
      (eLpNorm g (ENNReal.ofReal μ) (volume.restrict (innerHalfDisk upper))).toReal := by
    congr 1
    rw [halfPlaneInnerData, eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet,
      Measure.restrict_restrict hm, Set.inter_eq_left.mpr hsub]
  refine ⟨hind, ?_⟩
  rw [heq_norm]
  calc (eLpNorm g (ENNReal.ofReal μ) (volume.restrict (innerHalfDisk upper))).toReal
      ≤ (eLpNorm (fun z ↦ B (ψ.inner z) (W.inner z)) (ENNReal.ofReal μ)
          (volume.restrict (innerHalfDisk upper))).toReal := hg_le
    _ ≤ ‖B‖ * (eLpNorm (ψ.inner : ℂ → E₁) (ENNReal.ofReal p)
          (volume.restrict (innerHalfDisk upper))).toReal *
        (eLpNorm (W.inner : ℂ → E₂) (ENNReal.ofReal q)
          (volume.restrict (innerHalfDisk upper))).toReal := hbil_le
    _ = ‖B‖ * (eLpNorm (W.inner : ℂ → E₂) (ENNReal.ofReal q)
          (volume.restrict (innerHalfDisk upper))).toReal *
        (eLpNorm (ψ.inner : ℂ → E₁) (ENNReal.ofReal p)
          (volume.restrict (innerHalfDisk upper))).toReal := by ring

private theorem memLp_halfPlaneOuterData {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (upper : Bool) (e : ℂ → ℂ) (he : Measurable e) (he_bd : ∀ z ∈ halfPlane upper, ‖e z‖ ≤ 1)
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (ψ : InvWeightedLp (ENNReal.ofReal p) 0 E₁) (W : InvWeightedLp (ENNReal.ofReal q) 2 E₂) :
    MemLp (halfPlaneOuterData upper e B ψ W) (ENNReal.ofReal μ)
        (volume.restrict unitClosedDisk) ∧
      (eLpNorm (halfPlaneOuterData upper e B ψ W) (ENNReal.ofReal μ)
          (volume.restrict unitClosedDisk)).toReal ≤
        ‖B‖ * (eLpNorm (W.outer : ℂ → E₂) (ENNReal.ofReal q)
            (volume.restrict (innerHalfDisk (!upper)))).toReal *
          (eLpNorm (ψ.outer : ℂ → E₁) (ENNReal.ofReal p)
            (volume.restrict (innerHalfDisk (!upper)))).toReal := by
  have hsub := innerHalfDisk_subset_unitClosedDisk (!upper)
  have hm := measurableSet_innerHalfDisk (!upper)
  have hψ : MemLp (ψ.outer : ℂ → E₁) (ENNReal.ofReal p)
      (volume.restrict (innerHalfDisk (!upper))) :=
    (Lp.memLp ψ.outer).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hW : MemLp (W.outer : ℂ → E₂) (ENNReal.ofReal q)
      (volume.restrict (innerHalfDisk (!upper))) :=
    (Lp.memLp W.outer).mono_measure (Measure.restrict_mono hsub le_rfl)
  obtain ⟨hbil, hbil_le⟩ :=
    memLp_bilin_of_memLp hp1.le hq1.le (by linarith : 1 ≤ μ) hpqμ B hψ hW
  set g : ℂ → E₃ := fun w ↦ (rotUnit w * eInv upper e w) • B (ψ.outer w) (W.outer w)
  have hg_aesm : AEStronglyMeasurable g (volume.restrict (innerHalfDisk (!upper))) :=
    ((measurable_rotUnit.mul (measurable_eInv upper he)).aestronglyMeasurable.restrict).smul
      hbil.aestronglyMeasurable
  have hfac_le : ∀ w : ℂ, ‖rotUnit w * eInv upper e w‖ ≤ 1 := fun w ↦ by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (norm_rotUnit_le_one w) (norm_nonneg _)).trans
      (by simpa using norm_eInv_le_one upper he_bd w)
  have hg_mem : MemLp g (ENNReal.ofReal μ) (volume.restrict (innerHalfDisk (!upper))) := by
    refine hbil.mono hg_aesm (.of_forall fun w ↦ ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hfac_le w)
  have hg_le : (eLpNorm g (ENNReal.ofReal μ) (volume.restrict (innerHalfDisk (!upper)))).toReal ≤
      (eLpNorm (fun w ↦ B (ψ.outer w) (W.outer w)) (ENNReal.ofReal μ)
        (volume.restrict (innerHalfDisk (!upper)))).toReal := by
    refine ENNReal.toReal_mono hbil.eLpNorm_lt_top.ne
      (eLpNorm_mono_ae hg_aesm (.of_forall fun w ↦ ?_))
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hfac_le w)
  have hind : MemLp (halfPlaneOuterData upper e B ψ W) (ENNReal.ofReal μ)
      (volume.restrict unitClosedDisk) := by
    rw [halfPlaneOuterData, memLp_indicator_iff_restrict hm.nullMeasurableSet,
      Measure.restrict_restrict hm, Set.inter_eq_left.mpr hsub]
    exact hg_mem
  have heq_norm : (eLpNorm (halfPlaneOuterData upper e B ψ W) (ENNReal.ofReal μ)
        (volume.restrict unitClosedDisk)).toReal =
      (eLpNorm g (ENNReal.ofReal μ) (volume.restrict (innerHalfDisk (!upper)))).toReal := by
    congr 1
    rw [halfPlaneOuterData, eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet,
      Measure.restrict_restrict hm, Set.inter_eq_left.mpr hsub]
  refine ⟨hind, ?_⟩
  rw [heq_norm]
  calc (eLpNorm g (ENNReal.ofReal μ) (volume.restrict (innerHalfDisk (!upper)))).toReal
      ≤ (eLpNorm (fun w ↦ B (ψ.outer w) (W.outer w)) (ENNReal.ofReal μ)
          (volume.restrict (innerHalfDisk (!upper)))).toReal := hg_le
    _ ≤ ‖B‖ * (eLpNorm (ψ.outer : ℂ → E₁) (ENNReal.ofReal p)
          (volume.restrict (innerHalfDisk (!upper)))).toReal *
        (eLpNorm (W.outer : ℂ → E₂) (ENNReal.ofReal q)
          (volume.restrict (innerHalfDisk (!upper)))).toReal := hbil_le
    _ = ‖B‖ * (eLpNorm (W.outer : ℂ → E₂) (ENNReal.ofReal q)
          (volume.restrict (innerHalfDisk (!upper)))).toReal *
        (eLpNorm (ψ.outer : ℂ → E₁) (ENNReal.ofReal p)
          (volume.restrict (innerHalfDisk (!upper)))).toReal := by ring

private theorem integrableOn_sub_inv_smul_of_memLp_innerHalfDisk {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : ℝ} (hμ2 : 2 < μ) (upper : Bool) {f : ℂ → E}
    (hf : MemLp f (ENNReal.ofReal μ) (volume.restrict unitClosedDisk)) (k : ℂ) :
    IntegrableOn (fun z ↦ (k - z)⁻¹ • f z) (innerHalfDisk upper) volume := by
  set μ' : ℝ := μ / (μ - 1)
  have hμ' : μ.HolderConjugate μ' := holderConjugate_of_two_lt hμ2
  have hμ'_one : 1 < μ' := (Real.holderConjugate_iff.mp hμ'.symm).1
  have hker : MemLp (fun z : ℂ ↦ ‖z - k‖⁻¹) (ENNReal.ofReal μ')
      (volume.restrict (innerHalfDisk upper)) :=
    memLp_sub_inv_norm_of_bounded (isBounded_innerHalfDisk upper) hμ'.symm.pos
      (conjugate_lt_two_of_two_lt hμ2) k
  have hf_sub : MemLp f (ENNReal.ofReal μ) (volume.restrict (innerHalfDisk upper)) :=
    hf.mono_measure (Measure.restrict_mono (innerHalfDisk_subset_unitClosedDisk upper) le_rfl)
  obtain ⟨hprod, _⟩ := memLp_mul_of_nonneg (by linarith) hμ'_one.le le_rfl
    (by simpa [one_div] using hμ'.inv_add_inv_eq_one)
    (fun z ↦ norm_nonneg (f z)) (fun z ↦ inv_nonneg.mpr (norm_nonneg (z - k)))
    hf_sub.norm hker
  have haesm : AEStronglyMeasurable (fun z ↦ (k - z)⁻¹ • f z)
      (volume.restrict (innerHalfDisk upper)) :=
    (measurable_const.sub measurable_id).inv.aestronglyMeasurable.smul hf_sub.aestronglyMeasurable
  refine (memLp_one_iff_integrable.mp (ENNReal.ofReal_one ▸ hprod)).mono
    haesm (.of_forall fun z ↦ ?_)
  rw [norm_smul, norm_inv, norm_sub_rev, mul_comm,
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _)))]

private theorem outerHalfDisk_integrand_ae_eq {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (upper : Bool) (e : ℂ → ℂ) (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (ψ : InvWeightedLp p 0 E₁) (W : InvWeightedLp q 2 E₂) (k : ℂ) :
    (fun w ↦ (‖w‖ ^ (-4 : ℝ)) • ((k - w⁻¹)⁻¹ • (e w⁻¹ • B (ψ.toFun w⁻¹) (W.toFun w⁻¹)))) =ᵐ[
      volume.restrict (innerHalfDisk (!upper))]
    fun w ↦ ((k - w⁻¹)⁻¹ * (w ^ 2)⁻¹) • halfPlaneOuterData upper e B ψ W w := by
  have hm_out := measurableSet_innerHalfDisk (!upper)
  have hsub_out := innerHalfDisk_subset_unitClosedDisk (!upper)
  have hsphere : ∀ᵐ w ∂(volume : Measure ℂ), w ∉ sphere (0 : ℂ) 1 :=
    measure_mono_null (fun _ hw ↦ not_not.mp hw) (Measure.addHaar_sphere volume (0 : ℂ) 1)
  filter_upwards [ae_restrict_mem hm_out, ae_restrict_of_ae hsphere,
    eInv_ae_eq upper e] with w hw hsph hew
  have hw0 : w ≠ 0 := fun h ↦ by cases upper <;> simp [h] at hw
  have hw_lt : ‖w‖ < 1 :=
    lt_of_le_of_ne (mem_unitClosedDisk.mp (hsub_out hw))
      (fun h ↦ hsph (mem_sphere_zero_iff_norm.mpr h))
  have hwinv_not : w⁻¹ ∉ unitClosedDisk := by
    rw [mem_unitClosedDisk, norm_inv, not_le]
    exact one_lt_inv₀ (norm_pos_iff.mpr hw0) |>.mpr hw_lt
  have hψ_w : ψ.toFun w⁻¹ = ψ.outer w := by
    rw [ψ.toFun_apply_of_notMem hwinv_not, inv_inv, neg_zero, Real.rpow_zero,
      Complex.ofReal_one, one_smul]
  have hW_w : W.toFun w⁻¹ = ((‖w‖ ^ (2 : ℝ) : ℝ) : ℂ) • W.outer w := by
    rw [W.toFun_apply_of_notMem hwinv_not, inv_inv, norm_inv,
      Real.inv_rpow (norm_pos_iff.mpr hw0).le, ← Real.rpow_neg (norm_nonneg w), neg_neg]
  rw [halfPlaneOuterData, indicator_of_mem hw, hew, hψ_w, hW_w, (B (ψ.outer w)).map_smul,
    ← Complex.coe_smul (‖w‖ ^ (-4 : ℝ))]
  simp only [smul_smul]
  congr 1
  have hrp : ((‖w‖ ^ (2 : ℝ) : ℝ) : ℂ) * ((‖w‖ ^ (-4 : ℝ) : ℝ) : ℂ) =
      ((‖w‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (norm_pos_iff.mpr hw0)]
    norm_num
  calc ((‖w‖ ^ (-4 : ℝ) : ℝ) : ℂ) * ((k - w⁻¹)⁻¹ * (e w⁻¹ * ((‖w‖ ^ (2 : ℝ) : ℝ) : ℂ)))
      = (k - w⁻¹)⁻¹ * e w⁻¹ *
          (((‖w‖ ^ (2 : ℝ) : ℝ) : ℂ) * ((‖w‖ ^ (-4 : ℝ) : ℝ) : ℂ)) := by ring
    _ = (k - w⁻¹)⁻¹ * e w⁻¹ * (rotUnit w * (w ^ 2)⁻¹) := by
        rw [hrp, rotUnit_mul_rpow_inv_sq hw0]
    _ = ((k - w⁻¹)⁻¹ * (w ^ 2)⁻¹) * (rotUnit w * e w⁻¹) := by ring

/-- Integrability and inner/outer splitting of the half-plane Cauchy-Green integrand. -/
theorem integrableOn_halfPlane_and_split {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (upper : Bool) (e : ℂ → ℂ) (he : Measurable e) (he_bd : ∀ z ∈ halfPlane upper, ‖e z‖ ≤ 1)
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (ψ : InvWeightedLp (ENNReal.ofReal p) 0 E₁) (W : InvWeightedLp (ENNReal.ofReal q) 2 E₂)
    (k : ℂ) :
    IntegrableOn (fun z ↦ (k - z)⁻¹ • (e z • B (ψ.toFun z) (W.toFun z)))
        (halfPlane upper) volume ∧
      IntegrableOn (fun z ↦ (k - z)⁻¹ • (e z • B (ψ.toFun z) (W.toFun z)))
        (outerHalfDisk upper) volume ∧
      halfPlaneCauchy upper e B ψ.toFun W.toFun k =
        boundedCauchyTransform unitClosedDisk
            ((innerHalfDisk upper).indicator fun z ↦ e z • B (ψ.inner z) (W.inner z)) k +
          (Real.pi : ℂ)⁻¹ • ∫ z in outerHalfDisk upper,
            (k - z)⁻¹ • (e z • B (ψ.toFun z) (W.toFun z)) := by
  have hm_in := measurableSet_innerHalfDisk upper
  have hm_out := measurableSet_innerHalfDisk (!upper)
  have hsub_in := innerHalfDisk_subset_unitClosedDisk upper
  obtain ⟨hF₁_mem, _⟩ := memLp_halfPlaneInnerData hp1 hq1 hμ2 hpqμ upper e he he_bd B ψ W
  obtain ⟨hF₂_mem, _⟩ := memLp_halfPlaneOuterData hp1 hq1 hμ2 hpqμ upper e he he_bd B ψ W
  have hin_eq : (fun z ↦ (k - z)⁻¹ • (e z • B (ψ.toFun z) (W.toFun z))) =ᵐ[
      volume.restrict (innerHalfDisk upper)]
      fun z ↦ (k - z)⁻¹ • halfPlaneInnerData upper e B ψ W z := by
    have hψ_ae := ae_restrict_of_ae_restrict_of_subset hsub_in ψ.toFun_ae_eq_inner
    have hW_ae := ae_restrict_of_ae_restrict_of_subset hsub_in W.toFun_ae_eq_inner
    filter_upwards [ae_restrict_mem hm_in, hψ_ae, hW_ae] with z hz hψz hWz
    rw [halfPlaneInnerData, indicator_of_mem hz, hψz, hWz]
  have hint_in : IntegrableOn (fun z ↦ (k - z)⁻¹ • (e z • B (ψ.toFun z) (W.toFun z)))
      (innerHalfDisk upper) volume :=
    (integrableOn_sub_inv_smul_of_memLp_innerHalfDisk hμ2 upper hF₁_mem k).congr_fun_ae
      hin_eq.symm
  have hout_eq := outerHalfDisk_integrand_ae_eq upper e B ψ W k
  have hout_F₂ :
      IntegrableOn (fun w ↦ ((k - w⁻¹)⁻¹ * (w ^ 2)⁻¹) • halfPlaneOuterData upper e B ψ W w)
        (innerHalfDisk (!upper)) volume := by
    by_cases hk0 : k = 0
    · subst hk0
      have h0 :
          (fun w ↦ ((0 - w⁻¹)⁻¹ * (w ^ 2)⁻¹) • halfPlaneOuterData upper e B ψ W w) =ᵐ[
            volume.restrict (innerHalfDisk (!upper))]
          fun w ↦ ((0 : ℂ) - w)⁻¹ • halfPlaneOuterData upper e B ψ W w := by
        filter_upwards [ae_restrict_mem hm_out] with w hw
        have hw0 : w ≠ 0 := fun h ↦ by cases upper <;> simp [h] at hw
        congr 1
        field_simp [hw0]
        ring
      exact (integrableOn_sub_inv_smul_of_memLp_innerHalfDisk hμ2 (!upper) hF₂_mem 0).congr_fun_ae
        h0.symm
    · have hk_inv_ae : ∀ᵐ w ∂(volume.restrict (innerHalfDisk (!upper))), w ≠ k⁻¹ := by
        rw [ae_iff]
        push Not
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton k⁻¹).le) bot_le
      have hsplit :
          (fun w ↦ ((k - w⁻¹)⁻¹ * (w ^ 2)⁻¹) • halfPlaneOuterData upper e B ψ W w) =ᵐ[
            volume.restrict (innerHalfDisk (!upper))]
          (fun w ↦ ((0 : ℂ) - w)⁻¹ • halfPlaneOuterData upper e B ψ W w) -
            (fun w ↦ (k⁻¹ - w)⁻¹ • halfPlaneOuterData upper e B ψ W w) := by
        filter_upwards [ae_restrict_mem hm_out, hk_inv_ae] with w hw hwk
        have hw0 : w ≠ 0 := fun h ↦ by cases upper <;> simp [h] at hw
        have h1 : k - w⁻¹ ≠ 0 := fun h ↦ hwk (by rw [sub_eq_zero.mp h, inv_inv])
        have h2 : k⁻¹ - w ≠ 0 := sub_ne_zero.mpr hwk.symm
        rw [Pi.sub_apply, ← sub_smul]
        congr 1
        have h1' : k * w - 1 ≠ 0 := by
          have := mul_ne_zero h1 hw0
          rwa [sub_mul, inv_mul_cancel₀ hw0] at this
        have h1'' : w * k - 1 ≠ 0 := by rwa [mul_comm]
        have hkw_inv : (k⁻¹ - w)⁻¹ = -k * (k * w - 1)⁻¹ := by
          rw [inv_eq_iff_eq_inv]
          field_simp [hk0, h1', h1'']
          ring
        calc (k - w⁻¹)⁻¹ * (w ^ 2)⁻¹
            = (w * (k * w - 1))⁻¹ := by
                field_simp [hw0, h1, h1', h1'']
          _ = -w⁻¹ - (-k * (k * w - 1)⁻¹) := by
                field_simp [hw0, h1', h1'']
                ring
          _ = ((0 : ℂ) - w)⁻¹ - (k⁻¹ - w)⁻¹ := by
                rw [zero_sub, inv_neg, hkw_inv]
      have hint0 := integrableOn_sub_inv_smul_of_memLp_innerHalfDisk hμ2 (!upper) hF₂_mem 0
      have hintk := integrableOn_sub_inv_smul_of_memLp_innerHalfDisk hμ2 (!upper) hF₂_mem k⁻¹
      exact (hint0.sub hintk).congr_fun_ae hsplit.symm
  have hint_out : IntegrableOn (fun z ↦ (k - z)⁻¹ • (e z • B (ψ.toFun z) (W.toFun z)))
      (outerHalfDisk upper) volume :=
    (integrableOn_outerHalfDisk_iff upper _).mpr (hout_F₂.congr_fun_ae hout_eq.symm)
  have hint_full : IntegrableOn (fun z ↦ (k - z)⁻¹ • (e z • B (ψ.toFun z) (W.toFun z)))
      (halfPlane upper) volume :=
    (integrableOn_halfPlane_iff_inner_outer upper _).mpr ⟨hint_in, hint_out⟩
  refine ⟨hint_full, hint_out, ?_⟩
  rw [halfPlaneCauchy_def, integral_halfPlane_eq_inner_add_outer upper hint_in hint_out, smul_add]
  congr 1
  rw [boundedCauchyTransform_def, integral_congr_ae hin_eq]
  congr 1
  rw [← integral_indicator hm_in, ← integral_indicator measurableSet_unitClosedDisk]
  congr 1
  ext z
  by_cases hzm : z ∈ innerHalfDisk upper
  · simp [halfPlaneInnerData, hzm, hsub_in hzm]
  · by_cases hz1 : z ∈ unitClosedDisk <;> simp [halfPlaneInnerData, hzm, hz1]

private theorem outerHalfDisk_integral_eq_g0 {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (upper : Bool) (e : ℂ → ℂ) (he : Measurable e) (he_bd : ∀ z ∈ halfPlane upper, ‖e z‖ ≤ 1)
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (ψ : InvWeightedLp (ENNReal.ofReal p) 0 E₁) (W : InvWeightedLp (ENNReal.ofReal q) 2 E₂)
    (k : ℂ) :
    (Real.pi : ℂ)⁻¹ • ∫ z in outerHalfDisk upper,
        (k - z)⁻¹ • (e z • B (ψ.toFun z) (W.toFun z)) =
      if k = 0 then
        boundedCauchyTransform unitClosedDisk (halfPlaneOuterData upper e B ψ W) 0
      else
        boundedCauchyTransform unitClosedDisk (halfPlaneOuterData upper e B ψ W) 0 -
          boundedCauchyTransform unitClosedDisk (halfPlaneOuterData upper e B ψ W) k⁻¹ := by
  have hm_out := measurableSet_innerHalfDisk (!upper)
  have hsub_out := innerHalfDisk_subset_unitClosedDisk (!upper)
  obtain ⟨hF₂_mem, _⟩ := memLp_halfPlaneOuterData hp1 hq1 hμ2 hpqμ upper e he he_bd B ψ W
  have hout_eq := outerHalfDisk_integrand_ae_eq upper e B ψ W k
  have hunit_eq : ∀ lam : ℂ,
      boundedCauchyTransform unitClosedDisk (halfPlaneOuterData upper e B ψ W) lam =
        (Real.pi : ℂ)⁻¹ • ∫ w in innerHalfDisk (!upper),
          (lam - w)⁻¹ • halfPlaneOuterData upper e B ψ W w := fun lam ↦ by
    rw [boundedCauchyTransform_def]
    congr 1
    rw [← integral_indicator hm_out, ← integral_indicator measurableSet_unitClosedDisk]
    congr 1
    ext w
    by_cases hwm : w ∈ innerHalfDisk (!upper)
    · simp [hwm, hsub_out hwm]
    · by_cases hw1 : w ∈ unitClosedDisk <;> simp [halfPlaneOuterData, hwm, hw1]
  rw [integral_outerHalfDisk_eq, integral_congr_ae hout_eq]
  split_ifs with hk0
  · subst hk0
    rw [hunit_eq 0]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hm_out] with w hw
    have hw0 : w ≠ 0 := fun h ↦ by cases upper <;> simp [h] at hw
    congr 1
    field_simp [hw0]
    ring
  · rw [hunit_eq 0, hunit_eq k⁻¹, ← smul_sub]
    congr 1
    have hint0 := integrableOn_sub_inv_smul_of_memLp_innerHalfDisk hμ2 (!upper) hF₂_mem 0
    have hintk := integrableOn_sub_inv_smul_of_memLp_innerHalfDisk hμ2 (!upper) hF₂_mem k⁻¹
    rw [← integral_sub hint0 hintk]
    have hk_inv_ae : ∀ᵐ w ∂(volume.restrict (innerHalfDisk (!upper))), w ≠ k⁻¹ := by
      rw [ae_iff]
      push Not
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton k⁻¹).le) bot_le
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hm_out, hk_inv_ae] with w hw hwk
    have hw0 : w ≠ 0 := fun h ↦ by cases upper <;> simp [h] at hw
    have h1 : k - w⁻¹ ≠ 0 := fun h ↦ hwk (by rw [sub_eq_zero.mp h, inv_inv])
    have h2 : k⁻¹ - w ≠ 0 := sub_ne_zero.mpr hwk.symm
    rw [← sub_smul]
    congr 1
    have h1' : k * w - 1 ≠ 0 := by
      have := mul_ne_zero h1 hw0
      rwa [sub_mul, inv_mul_cancel₀ hw0] at this
    have h1'' : w * k - 1 ≠ 0 := by rwa [mul_comm]
    have hkw_inv : (k⁻¹ - w)⁻¹ = -k * (k * w - 1)⁻¹ := by
      rw [inv_eq_iff_eq_inv]
      field_simp [hk0, h1', h1'']
      ring
    calc (k - w⁻¹)⁻¹ * (w ^ 2)⁻¹
        = (w * (k * w - 1))⁻¹ := by
            field_simp [hw0, h1, h1', h1'']
      _ = -w⁻¹ - (-k * (k * w - 1)⁻¹) := by
            field_simp [hw0, h1', h1'']
            ring
      _ = ((0 : ℂ) - w)⁻¹ - (k⁻¹ - w)⁻¹ := by
            rw [zero_sub, inv_neg, hkw_inv]

private theorem outerHalfDisk_integral_eq_near {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (upper : Bool) (e : ℂ → ℂ)
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (ψ : InvWeightedLp p 0 E₁) (W : InvWeightedLp q 2 E₂)
    {k : ℂ} (hk : ‖k‖ ≤ 3 / 4) :
    (Real.pi : ℂ)⁻¹ • ∫ z in outerHalfDisk upper,
        (k - z)⁻¹ • (e z • B (ψ.toFun z) (W.toFun z)) =
      (Real.pi : ℂ)⁻¹ • ∫ w in innerHalfDisk (!upper),
        (-(w * (1 - k * w))⁻¹) • halfPlaneOuterData upper e B ψ W w := by
  have hm_out := measurableSet_innerHalfDisk (!upper)
  have hsub_out := innerHalfDisk_subset_unitClosedDisk (!upper)
  have hsphere : ∀ᵐ w ∂(volume : Measure ℂ), w ∉ sphere (0 : ℂ) 1 :=
    measure_mono_null (fun _ hw ↦ not_not.mp hw) (Measure.addHaar_sphere volume (0 : ℂ) 1)
  rw [integral_outerHalfDisk_eq]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hm_out, ae_restrict_of_ae hsphere,
    eInv_ae_eq upper e] with w hw hsph hew
  have hw0 : w ≠ 0 := fun h ↦ by cases upper <;> simp [h] at hw
  have hw_le : ‖w‖ ≤ 1 := mem_unitClosedDisk.mp (hsub_out hw)
  have hw_lt : ‖w‖ < 1 := lt_of_le_of_ne hw_le (fun h ↦ hsph (mem_sphere_zero_iff_norm.mpr h))
  have hwinv_not : w⁻¹ ∉ unitClosedDisk := by
    rw [mem_unitClosedDisk, norm_inv, not_le]
    exact one_lt_inv₀ (norm_pos_iff.mpr hw0) |>.mpr hw_lt
  have hψ_w : ψ.toFun w⁻¹ = ψ.outer w := by
    rw [ψ.toFun_apply_of_notMem hwinv_not, inv_inv, neg_zero, Real.rpow_zero,
      Complex.ofReal_one, one_smul]
  have hW_w : W.toFun w⁻¹ = ((‖w‖ ^ (2 : ℝ) : ℝ) : ℂ) • W.outer w := by
    rw [W.toFun_apply_of_notMem hwinv_not, inv_inv, norm_inv,
      Real.inv_rpow (norm_pos_iff.mpr hw0).le, ← Real.rpow_neg (norm_nonneg w), neg_neg]
  rw [halfPlaneOuterData, indicator_of_mem hw, hew, hψ_w, hW_w, (B (ψ.outer w)).map_smul,
    ← Complex.coe_smul (‖w‖ ^ (-4 : ℝ))]
  simp only [smul_smul]
  congr 1
  have hrp : ((‖w‖ ^ (2 : ℝ) : ℝ) : ℂ) * ((‖w‖ ^ (-4 : ℝ) : ℝ) : ℂ) =
      ((‖w‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (norm_pos_iff.mpr hw0)]
    norm_num
  have hkw_ne : 1 - k * w ≠ 0 := by
    intro h0
    have h1 : k * w = 1 := (sub_eq_zero.mp h0).symm
    have h2 : ‖k * w‖ = 1 := by rw [h1, norm_one]
    rw [norm_mul] at h2
    have h3 : ‖k‖ * ‖w‖ ≤ 3 / 4 := by nlinarith [norm_nonneg k, norm_nonneg w]
    linarith
  have hkw_div : k - w⁻¹ = (k * w - 1) / w := by field_simp
  have h1w_eq : 1 - k * w = -(k * w - 1) := by ring
  have hkz_eq : (k - w⁻¹)⁻¹ * (w ^ 2)⁻¹ = -(w * (1 - k * w))⁻¹ := by
    rw [hkw_div, h1w_eq]
    field_simp [hw0, hkw_ne]
  calc ((‖w‖ ^ (-4 : ℝ) : ℝ) : ℂ) * ((k - w⁻¹)⁻¹ * (e w⁻¹ * ((‖w‖ ^ (2 : ℝ) : ℝ) : ℂ)))
      = (k - w⁻¹)⁻¹ * e w⁻¹ *
          (((‖w‖ ^ (2 : ℝ) : ℝ) : ℂ) * ((‖w‖ ^ (-4 : ℝ) : ℝ) : ℂ)) := by ring
    _ = (k - w⁻¹)⁻¹ * e w⁻¹ * (rotUnit w * (w ^ 2)⁻¹) := by
        rw [hrp, rotUnit_mul_rpow_inv_sq hw0]
    _ = ((k - w⁻¹)⁻¹ * (w ^ 2)⁻¹) * (rotUnit w * e w⁻¹) := by ring
    _ = -(w * (1 - k * w))⁻¹ * (rotUnit w * e w⁻¹) := by rw [hkz_eq]

private theorem outerHalfDisk_integral_sub_near_le {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (upper : Bool) (e : ℂ → ℂ) (he : Measurable e) (he_bd : ∀ z ∈ halfPlane upper, ‖e z‖ ≤ 1)
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (ψ : InvWeightedLp (ENNReal.ofReal p) 0 E₁) (W : InvWeightedLp (ENNReal.ofReal q) 2 E₂)
    {k₁ k₂ : ℂ} (hk₁ : ‖k₁‖ ≤ 3 / 4) (hk₂ : ‖k₂‖ ≤ 3 / 4) (hk₁₂ : ‖k₁ - k₂‖ < 1 / 4) :
    ‖(Real.pi : ℂ)⁻¹ • (∫ z in outerHalfDisk upper,
          (k₁ - z)⁻¹ • (e z • B (ψ.toFun z) (W.toFun z))) -
        (Real.pi : ℂ)⁻¹ • (∫ z in outerHalfDisk upper,
          (k₂ - z)⁻¹ • (e z • B (ψ.toFun z) (W.toFun z)))‖ ≤
      (16 * Real.pi⁻¹ * Real.pi ^ (1 / (μ / (μ - 1)))) *
        (eLpNorm (halfPlaneOuterData upper e B ψ W) (ENNReal.ofReal μ)
          (volume.restrict unitClosedDisk)).toReal *
        ‖k₁ - k₂‖ ^ ((μ - 2) / μ) := by
  have hm_out := measurableSet_innerHalfDisk (!upper)
  have hsub_out := innerHalfDisk_subset_unitClosedDisk (!upper)
  obtain ⟨hF₂_mem, _⟩ := memLp_halfPlaneOuterData hp1 hq1 hμ2 hpqμ upper e he he_bd B ψ W
  set F₂ := halfPlaneOuterData upper e B ψ W
  set μ' : ℝ := μ / (μ - 1)
  have hμ' : μ.HolderConjugate μ' := holderConjugate_of_two_lt hμ2
  have hμ'_pos : 0 < μ' := hμ'.symm.pos
  have hμ'_one : 1 < μ' := (Real.holderConjugate_iff.mp hμ'.symm).1
  have : IsFiniteMeasure (volume.restrict (innerHalfDisk (!upper))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hsub_out).trans_lt measure_unitClosedDisk_lt_top⟩
  have hnear : ∀ k : ℂ, ‖k‖ ≤ 3 / 4 →
      IntegrableOn (fun w ↦ (-(w * (1 - k * w))⁻¹) • F₂ w)
        (innerHalfDisk (!upper)) volume := fun k hk ↦ by
    have hae : (fun w ↦ (-(w * (1 - k * w))⁻¹) • F₂ w) =ᵐ[volume.restrict (innerHalfDisk (!upper))]
        (fun w ↦ ((0 : ℂ) - w)⁻¹ • F₂ w) -
          (fun w ↦ k • ((1 - k * w)⁻¹ • F₂ w)) := by
      filter_upwards [ae_restrict_mem hm_out] with w hw
      have hw0 : w ≠ 0 := fun h ↦ by cases upper <;> simp [h] at hw
      have hw_le : ‖w‖ ≤ 1 := mem_unitClosedDisk.mp (hsub_out hw)
      have hkw_ne : 1 - k * w ≠ 0 := fun h0 ↦ by
        have h1 : ‖k * w‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
        rw [norm_mul] at h1
        have h2 : ‖k‖ * ‖w‖ ≤ 3 / 4 := by nlinarith [norm_nonneg k, norm_nonneg w]
        linarith
      have hkw_ne' : 1 - w * k ≠ 0 := by rwa [mul_comm]
      rw [Pi.sub_apply, smul_smul, ← sub_smul]
      congr 1
      calc -(w * (1 - k * w))⁻¹
          = -w⁻¹ - k * (1 - k * w)⁻¹ := by
              field_simp [hw0, hkw_ne, hkw_ne']
              ring
        _ = ((0 : ℂ) - w)⁻¹ - k * (1 - k * w)⁻¹ := by simp
    have hint0 := integrableOn_sub_inv_smul_of_memLp_innerHalfDisk hμ2 (!upper) hF₂_mem 0
    have hint1 : IntegrableOn (fun w ↦ (1 - k * w)⁻¹ • F₂ w) (innerHalfDisk (!upper)) volume := by
      have hF₂_sub : MemLp F₂ (ENNReal.ofReal μ) (volume.restrict (innerHalfDisk (!upper))) :=
        hF₂_mem.mono_measure (Measure.restrict_mono hsub_out le_rfl)
      have hone_mem : MemLp (fun _ : ℂ ↦ (4 : ℝ)) (ENNReal.ofReal μ')
          (volume.restrict (innerHalfDisk (!upper))) :=
        memLp_const 4
      obtain ⟨hprod, _⟩ := memLp_mul_of_nonneg (by linarith) hμ'_one.le le_rfl
        (by simpa [one_div] using hμ'.inv_add_inv_eq_one)
        (fun w ↦ norm_nonneg (F₂ w)) (fun _ ↦ by norm_num) hF₂_sub.norm hone_mem
      have haesm : AEStronglyMeasurable (fun w ↦ (1 - k * w)⁻¹ • F₂ w)
          (volume.restrict (innerHalfDisk (!upper))) :=
        (measurable_const.sub (measurable_const.mul measurable_id)).inv.aestronglyMeasurable.smul
          hF₂_sub.aestronglyMeasurable
      refine (memLp_one_iff_integrable.mp (ENNReal.ofReal_one ▸ hprod)).mono haesm ?_
      filter_upwards [ae_restrict_mem hm_out] with w hw
      have hw_le : ‖w‖ ≤ 1 := mem_unitClosedDisk.mp (hsub_out hw)
      have hkw_ge : 1 / 4 ≤ ‖1 - k * w‖ := by
        have htri := norm_sub_norm_le 1 (k * w)
        rw [norm_one, norm_mul] at htri
        have hkw_le : ‖k‖ * ‖w‖ ≤ 3 / 4 := by nlinarith [norm_nonneg k, norm_nonneg w]
        linarith
      rw [norm_smul, norm_inv,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg (F₂ w)) (by norm_num)), mul_comm]
      exact mul_le_mul_of_nonneg_left (inv_le_of_inv_le₀ (by norm_num) (by linarith))
        (norm_nonneg (F₂ w))
    exact (hint0.sub (hint1.smul k)).congr_fun_ae hae.symm
  have hI₁ := outerHalfDisk_integral_eq_near upper e B ψ W hk₁
  have hI₂ := outerHalfDisk_integral_eq_near upper e B ψ W hk₂
  rw [hI₁, hI₂, ← smul_sub, ← integral_sub (hnear k₁ hk₁) (hnear k₂ hk₂)]
  have hpt : ∀ᵐ w ∂(volume.restrict (innerHalfDisk (!upper))),
      ‖(-(w * (1 - k₁ * w))⁻¹) • F₂ w - (-(w * (1 - k₂ * w))⁻¹) • F₂ w‖ ≤
        (16 * ‖k₁ - k₂‖) * ‖F₂ w‖ := by
    filter_upwards [ae_restrict_mem hm_out] with w hw
    have hw0 : w ≠ 0 := fun h ↦ by cases upper <;> simp [h] at hw
    have hw_le : ‖w‖ ≤ 1 := mem_unitClosedDisk.mp (hsub_out hw)
    have hkw₁ : 1 / 4 ≤ ‖1 - k₁ * w‖ := by
      have htri := norm_sub_norm_le 1 (k₁ * w)
      rw [norm_one, norm_mul] at htri
      have hle : ‖k₁‖ * ‖w‖ ≤ 3 / 4 := by nlinarith [norm_nonneg k₁, norm_nonneg w]
      linarith
    have hkw₂ : 1 / 4 ≤ ‖1 - k₂ * w‖ := by
      have htri := norm_sub_norm_le 1 (k₂ * w)
      rw [norm_one, norm_mul] at htri
      have hle : ‖k₂‖ * ‖w‖ ≤ 3 / 4 := by nlinarith [norm_nonneg k₂, norm_nonneg w]
      linarith
    have hne₁ : 1 - k₁ * w ≠ 0 := norm_pos_iff.mp (by linarith)
    have hne₂ : 1 - k₂ * w ≠ 0 := norm_pos_iff.mp (by linarith)
    have hne₁' : 1 - w * k₁ ≠ 0 := by rwa [mul_comm]
    have hne₂' : 1 - w * k₂ ≠ 0 := by rwa [mul_comm]
    have hid : -(w * (1 - k₁ * w))⁻¹ - -(w * (1 - k₂ * w))⁻¹ =
        (k₂ - k₁) / ((1 - k₁ * w) * (1 - k₂ * w)) := by
      field_simp [hw0, hne₁, hne₂, hne₁', hne₂']
      ring
    rw [← sub_smul, hid, norm_smul, norm_div, norm_mul, norm_sub_rev k₂ k₁]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (F₂ w))
    rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    have hden : (1 / 16 : ℝ) ≤ ‖1 - k₁ * w‖ * ‖1 - k₂ * w‖ := by nlinarith
    nlinarith [norm_nonneg (k₁ - k₂)]
  have hF₂_sub : MemLp F₂ (ENNReal.ofReal μ) (volume.restrict (innerHalfDisk (!upper))) :=
    hF₂_mem.mono_measure (Measure.restrict_mono hsub_out le_rfl)
  have hF₂_int : Integrable (fun w ↦ ‖F₂ w‖) (volume.restrict (innerHalfDisk (!upper))) := by
    have hone : MemLp (fun _ : ℂ ↦ (1 : ℝ)) (ENNReal.ofReal μ')
        (volume.restrict (innerHalfDisk (!upper))) :=
      memLp_const 1
    exact (memLp_one_iff_integrable.mp
      (ENNReal.ofReal_one ▸
        (memLp_mul_of_nonneg (by linarith) hμ'_one.le le_rfl
          (by simpa [one_div] using hμ'.inv_add_inv_eq_one)
          (fun w ↦ norm_nonneg (F₂ w)) (fun _ ↦ zero_le_one) hF₂_sub.norm hone).1)).congr
      (.of_forall fun w ↦ mul_one _)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hμ'
    (.of_forall fun w ↦ norm_nonneg (F₂ w)) (.of_forall fun _ ↦ zero_le_one)
    hF₂_sub.norm (memLp_const (1 : ℝ) : MemLp (fun _ : ℂ ↦ (1 : ℝ)) (ENNReal.ofReal μ')
      (volume.restrict (innerHalfDisk (!upper))))
  have hF₂_norm_eq : (∫ w in innerHalfDisk (!upper), ‖F₂ w‖ ^ μ) ^ (1 / μ) =
      (eLpNorm F₂ (ENNReal.ofReal μ) (volume.restrict unitClosedDisk)).toReal := by
    rw [← eLpNorm_toReal_eq_integral_rpow (by linarith) hF₂_sub]
    congr 1
    calc eLpNorm F₂ (ENNReal.ofReal μ) (volume.restrict (innerHalfDisk (!upper)))
        = eLpNorm F₂ (ENNReal.ofReal μ)
            (volume.restrict (unitClosedDisk ∩ innerHalfDisk (!upper))) := by
            rw [Set.inter_eq_right.mpr hsub_out]
      _ = eLpNorm ((innerHalfDisk (!upper)).indicator F₂) (ENNReal.ofReal μ)
            (volume.restrict unitClosedDisk) := by
            rw [Set.inter_comm, eLpNorm_indicator_eq_eLpNorm_restrict hm_out.nullMeasurableSet,
              Measure.restrict_restrict hm_out]
      _ = eLpNorm F₂ (ENNReal.ofReal μ) (volume.restrict unitClosedDisk) := by
            congr 1
            ext w
            by_cases hw : w ∈ innerHalfDisk (!upper) <;> simp [F₂, halfPlaneOuterData, hw]
  have hvol_le : (∫ _ in innerHalfDisk (!upper), (1 : ℝ) ^ μ') ^ (1 / μ') ≤
      Real.pi ^ (1 / μ') := by
    simp only [Real.one_rpow, setIntegral_const, smul_eq_mul, mul_one]
    refine Real.rpow_le_rpow measureReal_nonneg ?_ (by positivity)
    calc (volume : Measure ℂ).real (innerHalfDisk (!upper))
        ≤ (volume : Measure ℂ).real unitClosedDisk :=
          measureReal_mono hsub_out measure_unitClosedDisk_lt_top.ne
      _ = Real.pi := by
          rw [measureReal_def, volume_unitClosedDisk, ENNReal.toReal_ofReal Real.pi_pos.le]
  have hα_lt : (μ - 2) / μ ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hk_rpow : ‖k₁ - k₂‖ ≤ ‖k₁ - k₂‖ ^ ((μ - 2) / μ) := by
    rcases eq_or_ne (k₁ - k₂) 0 with h0 | hne
    · rw [h0, norm_zero, Real.zero_rpow (div_pos (by linarith) (by linarith)).ne']
    · have hpos : 0 < ‖k₁ - k₂‖ := norm_pos_iff.mpr hne
      have hle1 : ‖k₁ - k₂‖ ≤ 1 := by linarith
      nth_rw 1 [← Real.rpow_one ‖k₁ - k₂‖]
      exact Real.rpow_le_rpow_of_exponent_ge hpos hle1 hα_lt
  calc ‖(Real.pi : ℂ)⁻¹ • ∫ w in innerHalfDisk (!upper),
          ((-(w * (1 - k₁ * w))⁻¹) • F₂ w - (-(w * (1 - k₂ * w))⁻¹) • F₂ w)‖
      = Real.pi⁻¹ * ‖∫ w in innerHalfDisk (!upper),
          ((-(w * (1 - k₁ * w))⁻¹) • F₂ w - (-(w * (1 - k₂ * w))⁻¹) • F₂ w)‖ := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    _ ≤ Real.pi⁻¹ * ∫ w in innerHalfDisk (!upper),
          ‖(-(w * (1 - k₁ * w))⁻¹) • F₂ w - (-(w * (1 - k₂ * w))⁻¹) • F₂ w‖ := by
        gcongr
        exact norm_integral_le_integral_norm _
    _ ≤ Real.pi⁻¹ * ∫ w in innerHalfDisk (!upper), (16 * ‖k₁ - k₂‖) * ‖F₂ w‖ := by
        refine mul_le_mul_of_nonneg_left
          (integral_mono_ae ((hnear k₁ hk₁).sub (hnear k₂ hk₂)).norm
            (hF₂_int.const_mul _) hpt)
          (inv_nonneg.mpr Real.pi_pos.le)
    _ = Real.pi⁻¹ * ((16 * ‖k₁ - k₂‖) * ∫ w in innerHalfDisk (!upper), ‖F₂ w‖ * 1) := by
        simp_rw [mul_one]
        rw [integral_const_mul]
    _ ≤ Real.pi⁻¹ * ((16 * ‖k₁ - k₂‖) *
          ((eLpNorm F₂ (ENNReal.ofReal μ) (volume.restrict unitClosedDisk)).toReal *
            Real.pi ^ (1 / μ'))) := by
        gcongr
        calc ∫ w in innerHalfDisk (!upper), ‖F₂ w‖ * 1
            ≤ (∫ w in innerHalfDisk (!upper), ‖F₂ w‖ ^ μ) ^ (1 / μ) *
                (∫ _ in innerHalfDisk (!upper), (1 : ℝ) ^ μ') ^ (1 / μ') := hholder
          _ ≤ (eLpNorm F₂ (ENNReal.ofReal μ) (volume.restrict unitClosedDisk)).toReal *
                Real.pi ^ (1 / μ') := by
              rw [hF₂_norm_eq]
              exact mul_le_mul_of_nonneg_left hvol_le ENNReal.toReal_nonneg
    _ = (16 * Real.pi⁻¹ * Real.pi ^ (1 / μ')) *
          (eLpNorm F₂ (ENNReal.ofReal μ) (volume.restrict unitClosedDisk)).toReal *
          ‖k₁ - k₂‖ := by ring
    _ ≤ (16 * Real.pi⁻¹ * Real.pi ^ (1 / μ')) *
          (eLpNorm F₂ (ENNReal.ofReal μ) (volume.restrict unitClosedDisk)).toReal *
          ‖k₁ - k₂‖ ^ ((μ - 2) / μ) := by
        gcongr

/-- Uniform supremum and global `((μ - 2) / μ)`-Hölder estimates for the half-plane oscillatory
Cauchy-Green operator `halfPlaneCauchy upper e B ψ.toFun W.toFun`. -/
theorem norm_halfPlaneCauchy_le_and_sub_le
    {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ (upper : Bool) (e : ℂ → ℂ), Measurable e → (∀ z ∈ halfPlane upper, ‖e z‖ ≤ 1) →
      ∀ (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
        (ψ : InvWeightedLp (ENNReal.ofReal p) 0 E₁)
        (W : InvWeightedLp (ENNReal.ofReal q) 2 E₂),
        (∀ k : ℂ,
          ‖halfPlaneCauchy upper e B ψ.toFun W.toFun k‖ ≤
            C₁ * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper) ∧
        (∀ k₁ k₂ : ℂ,
          ‖halfPlaneCauchy upper e B ψ.toFun W.toFun k₁ -
            halfPlaneCauchy upper e B ψ.toFun W.toFun k₂‖ ≤
            C₂ * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper *
              ‖k₁ - k₂‖ ^ ((μ - 2) / μ)) := by
  obtain ⟨M₄, hM₄_pos, hM₄⟩ :=
    norm_boundedCauchyTransform_le (F := E₃) isBounded_unitClosedDisk hμ2
  obtain ⟨M₅, hM₅_pos, hM₅⟩ := norm_boundedCauchyTransform_sub_le (F := E₃) hμ2
  set α : ℝ := (μ - 2) / μ
  have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
  set μ' : ℝ := μ / (μ - 1)
  have hμ' : μ.HolderConjugate μ' := holderConjugate_of_two_lt hμ2
  set C_mid : ℝ := 16 * Real.pi⁻¹ * Real.pi ^ (1 / μ')
  set C₁ : ℝ := 3 * M₄
  set C₂ : ℝ := max M₅ (max (4 * M₄ * 4 ^ α) (max C_mid (M₅ * 4 ^ α)))
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le hM₅_pos (le_max_left _ _)
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun upper e he he_bd B ψ W ↦ ?_⟩
  obtain ⟨hF₁_mem, hF₁_norm⟩ := memLp_halfPlaneInnerData hp1 hq1 hμ2 hpqμ upper e he he_bd B ψ W
  obtain ⟨hF₂_mem, hF₂_norm⟩ := memLp_halfPlaneOuterData hp1 hq1 hμ2 hpqμ upper e he he_bd B ψ W
  set F₁ := halfPlaneInnerData upper e B ψ W
  set F₂ := halfPlaneOuterData upper e B ψ W
  set N₁ : ℝ := (eLpNorm F₁ (ENNReal.ofReal μ) (volume.restrict unitClosedDisk)).toReal
  set N₂ : ℝ := (eLpNorm F₂ (ENNReal.ofReal μ) (volume.restrict unitClosedDisk)).toReal
  have hN₁_nn : 0 ≤ N₁ := ENNReal.toReal_nonneg
  have hN₂_nn : 0 ≤ N₂ := ENNReal.toReal_nonneg
  have hN_sum : N₁ + N₂ ≤ ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper := by
    rw [InvWeightedLp.halfPlaneNorm_eq, InvWeightedLp.halfPlaneNorm_eq]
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
    have hc1 : 0 ≤ ‖B‖ * W1 * ψ2 := mul_nonneg (mul_nonneg (norm_nonneg B) hW1) hψ2
    have hc2 : 0 ≤ ‖B‖ * W2 * ψ1 := mul_nonneg (mul_nonneg (norm_nonneg B) hW2) hψ1
    have hexp : ‖B‖ * (W1 + W2) * (ψ1 + ψ2) =
        ‖B‖ * W1 * ψ1 + ‖B‖ * W1 * ψ2 + ‖B‖ * W2 * ψ1 + ‖B‖ * W2 * ψ2 := by ring
    rw [hexp]
    linarith [hF₁_norm, hF₂_norm, hc1, hc2]
  let g₁ : ℂ → E₃ := boundedCauchyTransform unitClosedDisk F₁
  let g₂ : ℂ → E₃ := fun k ↦ (Real.pi : ℂ)⁻¹ • (∫ z in outerHalfDisk upper,
    (k - z)⁻¹ • (e z • B (ψ.toFun z) (W.toFun z)))
  have hdecomp : ∀ k : ℂ, halfPlaneCauchy upper e B ψ.toFun W.toFun k = g₁ k + g₂ k := fun k ↦
    (integrableOn_halfPlane_and_split hp1 hq1 hμ2 hpqμ upper e he he_bd B ψ W k).2.2
  have hg₁_bd : ∀ k : ℂ, ‖g₁ k‖ ≤ M₄ * N₁ := fun k ↦ hM₄ F₁ hF₁_mem k
  have hg₂_bd : ∀ k : ℂ, ‖g₂ k‖ ≤ 2 * M₄ * N₂ := fun k ↦ by
    dsimp [g₂]
    rw [outerHalfDisk_integral_eq_g0 hp1 hq1 hμ2 hpqμ upper e he he_bd B ψ W k]
    split_ifs
    · linarith [hM₄ F₂ hF₂_mem 0, mul_nonneg hM₄_pos.le hN₂_nn]
    · calc ‖boundedCauchyTransform unitClosedDisk F₂ 0 -
              boundedCauchyTransform unitClosedDisk F₂ k⁻¹‖
          ≤ ‖boundedCauchyTransform unitClosedDisk F₂ 0‖ +
              ‖boundedCauchyTransform unitClosedDisk F₂ k⁻¹‖ := norm_sub_le _ _
        _ ≤ M₄ * N₂ + M₄ * N₂ := add_le_add (hM₄ F₂ hF₂_mem 0) (hM₄ F₂ hF₂_mem k⁻¹)
        _ = 2 * M₄ * N₂ := by ring
  refine ⟨fun k ↦ ?_, fun k₁ k₂ ↦ ?_⟩
  · rw [hdecomp k]
    calc ‖g₁ k + g₂ k‖ ≤ ‖g₁ k‖ + ‖g₂ k‖ := norm_add_le _ _
      _ ≤ M₄ * N₁ + 2 * M₄ * N₂ := add_le_add (hg₁_bd k) (hg₂_bd k)
      _ ≤ 3 * M₄ * (N₁ + N₂) := by
          linarith [mul_nonneg hM₄_pos.le hN₁_nn, mul_nonneg hM₄_pos.le hN₂_nn]
      _ ≤ C₁ * (‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper) :=
          mul_le_mul_of_nonneg_left hN_sum hC₁_pos.le
      _ = C₁ * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper := by ring
  · have hg₁_sub : ‖g₁ k₁ - g₁ k₂‖ ≤ M₅ * N₁ * ‖k₁ - k₂‖ ^ α :=
      hM₅ unitClosedDisk isBounded_unitClosedDisk F₁ hF₁_mem k₁ k₂
    have hg₂_sub : ‖g₂ k₁ - g₂ k₂‖ ≤
        max (4 * M₄ * 4 ^ α) (max C_mid (M₅ * 4 ^ α)) * N₂ * ‖k₁ - k₂‖ ^ α := by
      by_cases hfar : 1 / 4 ≤ ‖k₁ - k₂‖
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hN₂_nn)
          (Real.rpow_nonneg (norm_nonneg _) _))
        have h1_le : (1 : ℝ) ≤ 4 ^ α * ‖k₁ - k₂‖ ^ α := by
          have hmul1 : (4 : ℝ) ^ α * (1 / 4 : ℝ) ^ α = 1 := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            norm_num
          rw [← hmul1]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hfar hα_pos.le) (by positivity)
        calc ‖g₂ k₁ - g₂ k₂‖ ≤ ‖g₂ k₁‖ + ‖g₂ k₂‖ := norm_sub_le _ _
          _ ≤ 2 * M₄ * N₂ + 2 * M₄ * N₂ := add_le_add (hg₂_bd k₁) (hg₂_bd k₂)
          _ = (4 * M₄ * N₂) * 1 := by ring
          _ ≤ (4 * M₄ * N₂) * (4 ^ α * ‖k₁ - k₂‖ ^ α) :=
              mul_le_mul_of_nonneg_left h1_le (by positivity)
          _ = (4 * M₄ * 4 ^ α) * N₂ * ‖k₁ - k₂‖ ^ α := by ring
      · have hlt_quarter : ‖k₁ - k₂‖ < 1 / 4 := lt_of_not_ge hfar
        by_cases hnear : ‖k₁‖ < 1 / 2 ∨ ‖k₂‖ < 1 / 2
        · refine le_trans ?_ (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (le_max_of_le_right (le_max_left _ _)) hN₂_nn)
            (Real.rpow_nonneg (norm_nonneg _) _))
          have hk₁_le : ‖k₁‖ ≤ 3 / 4 := by
            rcases hnear with h1 | h2
            · linarith
            · have htri := norm_sub_le k₂ (k₂ - k₁)
              rw [show k₂ - (k₂ - k₁) = k₁ by ring, norm_sub_rev] at htri
              linarith
          have hk₂_le : ‖k₂‖ ≤ 3 / 4 := by
            rcases hnear with h1 | h2
            · have htri := norm_sub_le k₁ (k₁ - k₂)
              rw [show k₁ - (k₁ - k₂) = k₂ by ring] at htri
              linarith
            · linarith
          exact (outerHalfDisk_integral_sub_near_le hp1 hq1 hμ2 hpqμ upper e he he_bd B ψ W
            hk₁_le hk₂_le hlt_quarter)
        · rw [not_or, not_lt, not_lt] at hnear
          refine le_trans ?_ (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (le_max_of_le_right (le_max_right _ _)) hN₂_nn)
            (Real.rpow_nonneg (norm_nonneg _) _))
          have hk₁_ne : k₁ ≠ 0 := norm_pos_iff.mp (by linarith)
          have hk₂_ne : k₂ ≠ 0 := norm_pos_iff.mp (by linarith)
          dsimp [g₂]
          rw [outerHalfDisk_integral_eq_g0 hp1 hq1 hμ2 hpqμ upper e he he_bd B ψ W k₁,
            outerHalfDisk_integral_eq_g0 hp1 hq1 hμ2 hpqμ upper e he he_bd B ψ W k₂,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hk₁_ne),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hk₂_ne)]
          have hsub_eq : (boundedCauchyTransform unitClosedDisk F₂ 0 -
                boundedCauchyTransform unitClosedDisk F₂ k₁⁻¹) -
              (boundedCauchyTransform unitClosedDisk F₂ 0 -
                boundedCauchyTransform unitClosedDisk F₂ k₂⁻¹) =
              boundedCauchyTransform unitClosedDisk F₂ k₂⁻¹ -
                boundedCauchyTransform unitClosedDisk F₂ k₁⁻¹ := by abel
          rw [hsub_eq]
          have hinv_le : ‖k₂⁻¹ - k₁⁻¹‖ ≤ 4 * ‖k₁ - k₂‖ := by
            have hid : k₂⁻¹ - k₁⁻¹ = (k₁ - k₂) / (k₁ * k₂) := by field_simp
            rw [hid, norm_div, norm_mul, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
            have hden : (1 / 4 : ℝ) ≤ ‖k₁‖ * ‖k₂‖ := by nlinarith
            nlinarith [norm_nonneg (k₁ - k₂)]
          have hrpow_le : ‖k₂⁻¹ - k₁⁻¹‖ ^ α ≤ 4 ^ α * ‖k₁ - k₂‖ ^ α :=
            (Real.rpow_le_rpow (norm_nonneg _) hinv_le hα_pos.le).trans_eq
              (Real.mul_rpow zero_le_four (norm_nonneg _))
          calc ‖boundedCauchyTransform unitClosedDisk F₂ k₂⁻¹ -
                  boundedCauchyTransform unitClosedDisk F₂ k₁⁻¹‖
              ≤ M₅ * N₂ * ‖k₂⁻¹ - k₁⁻¹‖ ^ α :=
                hM₅ unitClosedDisk isBounded_unitClosedDisk F₂ hF₂_mem k₂⁻¹ k₁⁻¹
            _ ≤ M₅ * N₂ * (4 ^ α * ‖k₁ - k₂‖ ^ α) :=
                mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hM₅_pos.le hN₂_nn)
            _ = (M₅ * 4 ^ α) * N₂ * ‖k₁ - k₂‖ ^ α := by ring
    rw [hdecomp k₁, hdecomp k₂, ← sub_add_sub_comm]
    calc ‖(g₁ k₁ - g₁ k₂) + (g₂ k₁ - g₂ k₂)‖
        ≤ ‖g₁ k₁ - g₁ k₂‖ + ‖g₂ k₁ - g₂ k₂‖ := norm_add_le _ _
      _ ≤ M₅ * N₁ * ‖k₁ - k₂‖ ^ α +
            max (4 * M₄ * 4 ^ α) (max C_mid (M₅ * 4 ^ α)) * N₂ * ‖k₁ - k₂‖ ^ α :=
          add_le_add hg₁_sub hg₂_sub
      _ ≤ C₂ * N₁ * ‖k₁ - k₂‖ ^ α + C₂ * N₂ * ‖k₁ - k₂‖ ^ α := by
          gcongr
          · exact le_max_left M₅ _
          · exact le_max_right M₅ _
      _ = C₂ * (N₁ + N₂) * ‖k₁ - k₂‖ ^ α := by ring
      _ ≤ C₂ * (‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper) * ‖k₁ - k₂‖ ^ α := by
          gcongr
      _ = C₂ * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper * ‖k₁ - k₂‖ ^ α := by ring

private noncomputable def halfPlaneCauchyHolder {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedSpace ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (upper : Bool) (e : ℂ → ℂ) (he : Measurable e) (he_bd : ∀ z ∈ halfPlane upper, ‖e z‖ ≤ 1)
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (W : InvWeightedLp (ENNReal.ofReal q) 2 E₂)
    (ψ : InvWeightedLp (ENNReal.ofReal p) 0 E₁) :
    HolderSpace (supercriticalHolderExponent μ hμ2) ℂ E₃ :=
  let γ : ℝ≥0 := supercriticalHolderExponent μ hμ2
  have hγ_pos : 0 < γ := supercriticalHolderExponent_pos μ hμ2
  let hspec := Classical.choose_spec
    (norm_halfPlaneCauchy_le_and_sub_le (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) hp1 hq1 hμ2 hpqμ)
  let C₁ : ℝ := Classical.choose
    (norm_halfPlaneCauchy_le_and_sub_le (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) hp1 hq1 hμ2 hpqμ)
  let C₂ : ℝ := Classical.choose hspec.2
  have hbd_all := (Classical.choose_spec hspec.2).2 upper e he he_bd B ψ W
  have hψ_le : ψ.halfPlaneNorm upper ≤ ‖ψ‖ := ψ.halfPlaneNorm_le_norm upper
  have hW_nn : 0 ≤ W.halfPlaneNorm upper := W.halfPlaneNorm_nonneg upper
  have hB_nn : 0 ≤ ‖B‖ := norm_nonneg B
  have hC₁_nn : 0 ≤ C₁ := hspec.1.le
  have hC₂_nn : 0 ≤ C₂ := (Classical.choose_spec hspec.2).1.le
  have hψ_nn : 0 ≤ ψ.halfPlaneNorm upper := ψ.halfPlaneNorm_nonneg upper
  have hsup : ∀ k : ℂ, ‖halfPlaneCauchy upper e B ψ.toFun W.toFun k‖ ≤
      (C₁ * ‖B‖ * W.halfPlaneNorm upper) * ‖ψ‖ := fun k ↦
    (hbd_all.1 k).trans (by
      change (C₁ * ‖B‖ * W.halfPlaneNorm upper) * ψ.halfPlaneNorm upper ≤
        (C₁ * ‖B‖ * W.halfPlaneNorm upper) * ‖ψ‖
      exact mul_le_mul_of_nonneg_left hψ_le (by positivity))
  have hdiam : ∀ x y : ℂ,
      dist (halfPlaneCauchy upper e B ψ.toFun W.toFun x)
          (halfPlaneCauchy upper e B ψ.toFun W.toFun y) ≤
        2 * ((C₁ * ‖B‖ * W.halfPlaneNorm upper) * ‖ψ‖) := fun x y ↦ by
    rw [dist_eq_norm]
    calc ‖halfPlaneCauchy upper e B ψ.toFun W.toFun x -
            halfPlaneCauchy upper e B ψ.toFun W.toFun y‖
        ≤ ‖halfPlaneCauchy upper e B ψ.toFun W.toFun x‖ +
            ‖halfPlaneCauchy upper e B ψ.toFun W.toFun y‖ := norm_sub_le _ _
      _ ≤ (C₁ * ‖B‖ * W.halfPlaneNorm upper) * ‖ψ‖ +
            (C₁ * ‖B‖ * W.halfPlaneNorm upper) * ‖ψ‖ := add_le_add (hsup x) (hsup y)
      _ = 2 * ((C₁ * ‖B‖ * W.halfPlaneNorm upper) * ‖ψ‖) := by ring
  have hhol : HolderWith (C₂ * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper).toNNReal γ
      (halfPlaneCauchy upper e B ψ.toFun W.toFun) := by
    intro k₁ k₂
    have hcoeff_nn : 0 ≤ C₂ * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper := by positivity
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (k₁ - k₂)) γ.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hcoeff_nn, ← ENNReal.ofReal_mul hcoeff_nn]
    exact ENNReal.ofReal_le_ofReal (by
      rw [coe_supercriticalHolderExponent]
      exact hbd_all.2 k₁ k₂)
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfBound
      ⟨halfPlaneCauchy upper e B ψ.toFun W.toFun, hhol.continuous hγ_pos⟩
      (2 * ((C₁ * ‖B‖ * W.halfPlaneNorm upper) * ‖ψ‖)) hdiam)
    hhol.memHolder

@[simp]
private theorem halfPlaneCauchyHolder_apply {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedSpace ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (upper : Bool) (e : ℂ → ℂ) (he : Measurable e) (he_bd : ∀ z ∈ halfPlane upper, ‖e z‖ ≤ 1)
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (W : InvWeightedLp (ENNReal.ofReal q) 2 E₂)
    (ψ : InvWeightedLp (ENNReal.ofReal p) 0 E₁) (k : ℂ) :
    halfPlaneCauchyHolder hp1 hq1 hμ2 hpqμ upper e he he_bd B W ψ k =
      halfPlaneCauchy upper e B ψ.toFun W.toFun k :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ k

private theorem norm_halfPlaneCauchyHolder_le {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedSpace ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (upper : Bool) (e : ℂ → ℂ) (he : Measurable e) (he_bd : ∀ z ∈ halfPlane upper, ‖e z‖ ≤ 1)
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (W : InvWeightedLp (ENNReal.ofReal q) 2 E₂)
    (ψ : InvWeightedLp (ENNReal.ofReal p) 0 E₁) :
    ‖halfPlaneCauchyHolder hp1 hq1 hμ2 hpqμ upper e he he_bd B W ψ‖ ≤
      (Classical.choose (norm_halfPlaneCauchy_le_and_sub_le
          (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) hp1 hq1 hμ2 hpqμ) +
        Classical.choose (Classical.choose_spec (norm_halfPlaneCauchy_le_and_sub_le
          (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) hp1 hq1 hμ2 hpqμ)).2) *
        ‖B‖ * W.halfPlaneNorm upper * ‖ψ‖ := by
  have hspec := Classical.choose_spec
    (norm_halfPlaneCauchy_le_and_sub_le (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) hp1 hq1 hμ2 hpqμ)
  set C₁ : ℝ := Classical.choose
    (norm_halfPlaneCauchy_le_and_sub_le (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) hp1 hq1 hμ2 hpqμ)
  set C₂ : ℝ := Classical.choose hspec.2
  have hC₁_nn : 0 ≤ C₁ := hspec.1.le
  have hC₂_nn : 0 ≤ C₂ := (Classical.choose_spec hspec.2).1.le
  have hbd_all := (Classical.choose_spec hspec.2).2 upper e he he_bd B ψ W
  have hψ_le : ψ.halfPlaneNorm upper ≤ ‖ψ‖ := ψ.halfPlaneNorm_le_norm upper
  have hW_nn : 0 ≤ W.halfPlaneNorm upper := W.halfPlaneNorm_nonneg upper
  have hB_nn : 0 ≤ ‖B‖ := norm_nonneg B
  have hψ_nn : 0 ≤ ψ.halfPlaneNorm upper := ψ.halfPlaneNorm_nonneg upper
  have hhol : HolderWith (C₂ * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper).toNNReal
      (supercriticalHolderExponent μ hμ2)
      (halfPlaneCauchyHolder hp1 hq1 hμ2 hpqμ upper e he he_bd B W ψ) := by
    intro k₁ k₂
    have hcoeff_nn : 0 ≤ C₂ * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper := by
      positivity
    rw [halfPlaneCauchyHolder_apply, halfPlaneCauchyHolder_apply,
      edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (k₁ - k₂))
        (supercriticalHolderExponent μ hμ2).coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hcoeff_nn,
      ← ENNReal.ofReal_mul hcoeff_nn]
    exact ENNReal.ofReal_le_ofReal (by
      rw [coe_supercriticalHolderExponent]
      exact hbd_all.2 k₁ k₂)
  have hsup_nn : 0 ≤ C₁ * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper := by positivity
  refine (HolderSpace.norm_le_of_norm_le_of_holderWith hsup_nn (fun k ↦ ?_) hhol).trans ?_
  · rw [halfPlaneCauchyHolder_apply]
    exact hbd_all.1 k
  · rw [Real.coe_toNNReal _ (by positivity)]
    calc C₁ * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper +
          C₂ * ‖B‖ * W.halfPlaneNorm upper * ψ.halfPlaneNorm upper
        = ((C₁ + C₂) * ‖B‖ * W.halfPlaneNorm upper) * ψ.halfPlaneNorm upper := by ring
      _ ≤ ((C₁ + C₂) * ‖B‖ * W.halfPlaneNorm upper) * ‖ψ‖ :=
          mul_le_mul_of_nonneg_left hψ_le (by positivity)
      _ = (C₁ + C₂) * ‖B‖ * W.halfPlaneNorm upper * ‖ψ‖ := by ring

private theorem normedSpace_real_eq_complexToReal {E : Type*}
    [NormedAddCommGroup E] [instR : NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] :
    instR = NormedSpace.complexToReal := by
  have hmod : instR.toModule = (NormedSpace.complexToReal (E := E)).toModule := by
    refine Module.ext' instR.toModule (NormedSpace.complexToReal (E := E)).toModule fun r x ↦ ?_
    change r • x = (r : ℂ) • x
    nth_rw 1 [← one_smul ℂ x]
    rw [← smul_assoc r (1 : ℂ) x, Complex.real_smul, mul_one]
  cases instR
  dsimp only at hmod
  cases hmod
  rfl

/-- Continuous `ℂ`-linear half-plane oscillatory Cauchy-Green operator mapping
`InvWeightedLp (ENNReal.ofReal p) 0 E₁` into
`HolderSpace (supercriticalHolderExponent μ hμ2) ℂ E₃`. -/
def halfPlaneCauchyCLM {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [instR₃ : NormedSpace ℝ E₃] [NormedSpace ℂ E₃] [IsScalarTower ℝ ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (upper : Bool) (e : ℂ → ℂ) (he : Measurable e) (he_bd : ∀ z ∈ halfPlane upper, ‖e z‖ ≤ 1)
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (W : InvWeightedLp (ENNReal.ofReal q) 2 E₂) :
    InvWeightedLp (ENNReal.ofReal p) 0 E₁ →L[ℂ]
      HolderSpace (supercriticalHolderExponent μ hμ2) ℂ E₃ :=
  LinearMap.mkContinuous
    { toFun := halfPlaneCauchyHolder hp1 hq1 hμ2 hpqμ upper e he he_bd B W
      map_add' ψ₁ ψ₂ := by
        ext k
        rw [HolderSpace.add_apply, halfPlaneCauchyHolder_apply, halfPlaneCauchyHolder_apply,
          halfPlaneCauchyHolder_apply]
        have h1 :=
          (integrableOn_halfPlane_and_split hp1 hq1 hμ2 hpqμ upper e he he_bd B ψ₁ W k).1
        have h2 :=
          (integrableOn_halfPlane_and_split hp1 hq1 hμ2 hpqμ upper e he he_bd B ψ₂ W k).1
        have hae : (fun z ↦ (k - z)⁻¹ • (e z • B ((ψ₁ + ψ₂).toFun z) (W.toFun z))) =ᵐ[
            volume.restrict (halfPlane upper)]
            fun z ↦ ((k - z)⁻¹ • (e z • B (ψ₁.toFun z) (W.toFun z))) +
              ((k - z)⁻¹ • (e z • B (ψ₂.toFun z) (W.toFun z))) := by
          filter_upwards [ae_restrict_of_ae (InvWeightedLp.toFun_add_ae_eq ψ₁ ψ₂)] with z hz
          rw [Pi.add_apply] at hz
          rw [hz, B.map_add, add_apply, smul_add, smul_add]
        obtain rfl : instR₃ = NormedSpace.complexToReal :=
          normedSpace_real_eq_complexToReal (E := E₃)
        simp only [halfPlaneCauchy_def]
        rw [integral_congr_ae hae, integral_add h1 h2, smul_add]
      map_smul' c ψ := by
        ext k
        rw [RingHom.id_apply, PaperLib.HolderSpace.smul_complex_apply,
          halfPlaneCauchyHolder_apply, halfPlaneCauchyHolder_apply]
        have hae : (fun z ↦ (k - z)⁻¹ • (e z • B ((c • ψ).toFun z) (W.toFun z))) =ᵐ[
            volume.restrict (halfPlane upper)]
            fun z ↦ c • ((k - z)⁻¹ • (e z • B (ψ.toFun z) (W.toFun z))) := by
          filter_upwards [ae_restrict_of_ae (InvWeightedLp.toFun_smul_ae_eq c ψ)] with z hz
          rw [Pi.smul_apply] at hz
          rw [hz, B.map_smul, smul_apply, smul_comm (e z) c, smul_comm (k - z)⁻¹ c]
        obtain rfl : instR₃ = NormedSpace.complexToReal :=
          normedSpace_real_eq_complexToReal (E := E₃)
        simp only [halfPlaneCauchy_def]
        rw [integral_congr_ae hae, integral_smul, smul_comm (Real.pi : ℂ)⁻¹ c] }
    ((Classical.choose (norm_halfPlaneCauchy_le_and_sub_le
        (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) hp1 hq1 hμ2 hpqμ) +
      Classical.choose (Classical.choose_spec (norm_halfPlaneCauchy_le_and_sub_le
        (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) hp1 hq1 hμ2 hpqμ)).2) *
      ‖B‖ * W.halfPlaneNorm upper)
    (norm_halfPlaneCauchyHolder_le hp1 hq1 hμ2 hpqμ upper e he he_bd B W)

@[simp]
theorem halfPlaneCauchyCLM_apply {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedSpace ℂ E₃] [IsScalarTower ℝ ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (upper : Bool) (e : ℂ → ℂ) (he : Measurable e) (he_bd : ∀ z ∈ halfPlane upper, ‖e z‖ ≤ 1)
    (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (W : InvWeightedLp (ENNReal.ofReal q) 2 E₂)
    (ψ : InvWeightedLp (ENNReal.ofReal p) 0 E₁) (k : ℂ) :
    halfPlaneCauchyCLM hp1 hq1 hμ2 hpqμ upper e he he_bd B W ψ k =
      halfPlaneCauchy upper e B ψ.toFun W.toFun k :=
  halfPlaneCauchyHolder_apply hp1 hq1 hμ2 hpqμ upper e he he_bd B W ψ k

/-- Uniform operator-norm bound for `halfPlaneCauchyCLM` across all half-planes, bounded
oscillatory multipliers, bilinear maps, and weights. -/
theorem norm_halfPlaneCauchyCLM_le
    {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedSpace ℂ E₃] [IsScalarTower ℝ ℂ E₃]
    {p q μ : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) (hμ2 : 2 < μ) (hpqμ : 1 / p + 1 / q = 1 / μ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    ∃ C > 0,
      ∀ (upper : Bool) (e : ℂ → ℂ) (he : Measurable e)
        (he_bd : ∀ z ∈ halfPlane upper, ‖e z‖ ≤ 1)
        (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
        (W : InvWeightedLp (ENNReal.ofReal q) 2 E₂),
        ‖halfPlaneCauchyCLM hp1 hq1 hμ2 hpqμ upper e he he_bd B W‖ ≤
          C * ‖B‖ * W.halfPlaneNorm upper := by
  have hspec := Classical.choose_spec
    (norm_halfPlaneCauchy_le_and_sub_le (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) hp1 hq1 hμ2 hpqμ)
  set C₁ : ℝ := Classical.choose
    (norm_halfPlaneCauchy_le_and_sub_le (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) hp1 hq1 hμ2 hpqμ)
  set C₂ : ℝ := Classical.choose hspec.2
  have hC₁_nn : 0 ≤ C₁ := hspec.1.le
  have hC₂_nn : 0 ≤ C₂ := (Classical.choose_spec hspec.2).1.le
  refine ⟨C₁ + C₂, add_pos hspec.1 (Classical.choose_spec hspec.2).1,
    fun upper e he he_bd B W ↦ ?_⟩
  have hW_nn : 0 ≤ W.halfPlaneNorm upper := W.halfPlaneNorm_nonneg upper
  have hB_nn : 0 ≤ ‖B‖ := norm_nonneg B
  exact LinearMap.mkContinuous_norm_le _ (by positivity)
    (norm_halfPlaneCauchyHolder_le hp1 hq1 hμ2 hpqμ upper e he he_bd B W)

end PaperLib.VekuaCauchyTransform

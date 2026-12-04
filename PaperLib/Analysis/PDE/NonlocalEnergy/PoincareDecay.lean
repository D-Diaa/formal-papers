module

public import PaperLib.Analysis.PDE.NonlocalEnergy.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Nonlocal Poincaré Inequalities, Moment Decay, and Fractional Kernels

This module establishes the nonlocal Poincaré inequality on finite-measure and bounded measurable
Euclidean domains, asymptotic second-moment decay at infinity for Lévy kernels, energy bounds for
globally integrable kernels, and concrete fractional kernel witnesses `fractionalKernel n s`.

## Main declarations

- `PaperLib.NonlocalEnergy.volume_mul_lintegral_sub_average_sq_le`,
  `PaperLib.NonlocalEnergy.lintegral_sub_average_sq_le`,
  `PaperLib.NonlocalEnergy.integral_sub_average_sq_le`: nonlocal Poincaré inequalities in `ℝ≥0∞`
  and `ℝ` on finite-measure / bounded measurable domains `Ω ⊆ EuclideanSpace ℝ (Fin n)`.
- `PaperLib.NonlocalEnergy.tendsto_inv_sq_mul_lintegral_ball_atTop`: asymptotic decay of the
  normalized second moment
  `R⁻¹ ^ 2 * (∫⁻ z in Metric.ball 0 R, ENNReal.ofReal (‖z‖ ^ 2) * j z).toReal` for Lévy kernels as
  `R → ∞`.
- `PaperLib.NonlocalEnergy.nonlocalEnergy_le_of_integrable`: upper bound on `nonlocalEnergy Ω j m`
  for globally integrable kernels `j`.
- `PaperLib.NonlocalEnergy.fractionalKernel`, `PaperLib.NonlocalEnergy.fractionalKernel_def`,
  `PaperLib.NonlocalEnergy.isSymmetricKernel_fractionalKernel`,
  `PaperLib.NonlocalEnergy.isLevyKernel_fractionalKernel`,
  `PaperLib.NonlocalEnergy.isNonIntegrableKernel_fractionalKernel`,
  `PaperLib.NonlocalEnergy.hasFractionalLowerBound_fractionalKernel`: canonical fractional kernel
  witness `z ↦ ENNReal.ofReal (‖z‖ ^ (-(n : ℝ) - 2 * s))`.
-/

public section

noncomputable section

namespace PaperLib.NonlocalEnergy

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Nonlocal Poincaré Inequality -/

section Poincare

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [NormedSpace ℝ F] [CompleteSpace F] in
private lemma enorm_sq_eq_ofReal_norm_sq (v : F) :
    ‖v‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖v‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg v)]

private lemma pointwise_volume_mul_sub_average_sq_le
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_top : volume Ω ≠ ⊤)
    (m : Lp F 2 (volume.restrict Ω)) (x : EuclideanSpace ℝ (Fin n)) :
    volume Ω * ENNReal.ofReal (‖m x - (volume.real Ω)⁻¹ • ∫ y in Ω, m y‖ ^ 2) ≤
      ∫⁻ y in Ω, ENNReal.ofReal (‖m x - m y‖ ^ 2) := by
  rcases eq_or_ne (volume Ω) 0 with hΩ0 | hΩ0
  · simp [hΩ0]
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ_top
  have hm_int : IntegrableOn m Ω volume := (Lp.memLp m).integrable one_le_two
  let f : EuclideanSpace ℝ (Fin n) → F := fun y ↦ m x - m y
  have havg : (⨍ y in Ω, f y ∂volume) = m x - (volume.real Ω)⁻¹ • ∫ y in Ω, m y := by
    rw [setAverage_fun_sub (integrableOn_const hΩ_top) hm_int,
      setAverage_const hΩ0 hΩ_top, setAverage_eq]
  have hf_meas : AEStronglyMeasurable f (volume.restrict Ω) :=
    aestronglyMeasurable_const.sub (Lp.aestronglyMeasurable m)
  have hf_avg : ‖⨍ y in Ω, f y ∂volume‖ₑ ≤
      (volume Ω)⁻¹ * ∫⁻ y in Ω, ‖f y‖ₑ ∂volume := by
    rw [setAverage_eq, eNorm_smul, Real.eNorm_eq_ofReal (by positivity), measureReal_def,
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hΩ0 hΩ_top), ENNReal.ofReal_toReal hΩ_top]
    exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
  have hL1_L2 : (∫⁻ y in Ω, ‖f y‖ₑ ∂volume) ≤
      (∫⁻ y in Ω, ‖f y‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) * volume Ω ^ (1 / 2 : ℝ) := by
    have hlp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict Ω)
      (f := f) (p := 1) (q := 2) (by norm_num) hf_meas
    rw [eLpNorm_one_eq_lintegral_eNorm hf_meas,
      eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf_meas,
      eLpNorm'_eq_lintegral_eNorm] at hlp
    simp only [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, ENNReal.toReal_one,
      div_one] at hlp
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf] at hlp
    exact hlp
  have hjensen : ‖m x - (volume.real Ω)⁻¹ • ∫ y in Ω, m y‖ₑ ^ (2 : ℝ) ≤
      (volume Ω)⁻¹ * ∫⁻ y in Ω, ‖f y‖ₑ ^ (2 : ℝ) ∂volume := by
    have h1 : ‖⨍ y in Ω, f y ∂volume‖ₑ ≤
        (volume Ω)⁻¹ *
          ((∫⁻ y in Ω, ‖f y‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) * volume Ω ^ (1 / 2 : ℝ)) :=
      hf_avg.trans (mul_le_mul_right hL1_L2 _)
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
    rw [havg, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h2
    norm_num at h2
    have hcancel : (volume Ω)⁻¹ ^ 2 * volume Ω = (volume Ω)⁻¹ := by
      rw [sq, mul_assoc, ENNReal.inv_mul_cancel hΩ0 hΩ_top, mul_one]
    rw [ENNReal.rpow_two]
    simp_rw [ENNReal.rpow_two]
    calc
      ‖m x - (volume.real Ω)⁻¹ • ∫ y in Ω, m y‖ₑ ^ 2
          ≤ (volume Ω)⁻¹ ^ 2 * ((∫⁻ y in Ω, ‖f y‖ₑ ^ 2 ∂volume) * volume Ω) := h2
      _ = ((volume Ω)⁻¹ ^ 2 * volume Ω) * ∫⁻ y in Ω, ‖f y‖ₑ ^ 2 ∂volume := by ring
      _ = (volume Ω)⁻¹ * ∫⁻ y in Ω, ‖f y‖ₑ ^ 2 ∂volume := by rw [hcancel]
  rw [enorm_sq_eq_ofReal_norm_sq] at hjensen
  simp_rw [f, enorm_sq_eq_ofReal_norm_sq] at hjensen
  calc
    volume Ω * ENNReal.ofReal (‖m x - (volume.real Ω)⁻¹ • ∫ y in Ω, m y‖ ^ 2)
        ≤ volume Ω * ((volume Ω)⁻¹ * ∫⁻ y in Ω, ENNReal.ofReal (‖m x - m y‖ ^ 2)) :=
          mul_le_mul_right hjensen _
    _ = (volume Ω * (volume Ω)⁻¹) * ∫⁻ y in Ω, ENNReal.ofReal (‖m x - m y‖ ^ 2) := by
          rw [mul_assoc]
    _ = ∫⁻ y in Ω, ENNReal.ofReal (‖m x - m y‖ ^ 2) := by
          rw [ENNReal.mul_inv_cancel hΩ0 hΩ_top, one_mul]

/-- Cauchy-Schwarz / Jensen variance bound on a finite-measure measurable domain `Ω`:
`volume Ω * ∫⁻ x in Ω, ENNReal.ofReal (‖m x - (volume.real Ω)⁻¹ • ∫ y in Ω, m y‖ ^ 2) ≤
  ∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal (‖m x - m y‖ ^ 2)`. -/
theorem volume_mul_lintegral_sub_average_sq_le
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_top : volume Ω ≠ ⊤)
    (hΩ_meas : MeasurableSet Ω) (m : Lp F 2 (volume.restrict Ω)) :
    volume Ω *
        ∫⁻ x in Ω, ENNReal.ofReal (‖m x - (volume.real Ω)⁻¹ • ∫ y in Ω, m y‖ ^ 2) ≤
      ∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal (‖m x - m y‖ ^ 2) := by
  calc
    volume Ω * ∫⁻ x in Ω, ENNReal.ofReal (‖m x - (volume.real Ω)⁻¹ • ∫ y in Ω, m y‖ ^ 2)
        = ∫⁻ x in Ω,
            volume Ω * ENNReal.ofReal (‖m x - (volume.real Ω)⁻¹ • ∫ y in Ω, m y‖ ^ 2) :=
          (lintegral_const_mul' _ _ hΩ_top).symm
    _ ≤ ∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal (‖m x - m y‖ ^ 2) :=
          setLIntegral_mono' hΩ_meas fun x _ ↦
            pointwise_volume_mul_sub_average_sq_le hΩ_top m x

/-- Extended-nonnegative nonlocal Poincaré inequality on a bounded measurable domain `Ω`:
`essInfBall j (Metric.diam Ω) * volume Ω *
    ∫⁻ x in Ω, ENNReal.ofReal (‖m x - (volume.real Ω)⁻¹ • ∫ y in Ω, m y‖ ^ 2) ≤
  nonlocalEnergy Ω j m`. -/
theorem lintegral_sub_average_sq_le
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_meas : MeasurableSet Ω) (j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (m : Lp F 2 (volume.restrict Ω)) :
    essInfBall j (Metric.diam Ω) * volume Ω *
        ∫⁻ x in Ω, ENNReal.ofReal (‖m x - (volume.real Ω)⁻¹ • ∫ y in Ω, m y‖ ^ 2) ≤
      nonlocalEnergy Ω j m := by
  let c₀ : ℝ≥0∞ := essInfBall j (Metric.diam Ω)
  let avg : F := (volume.real Ω)⁻¹ • ∫ y in Ω, m y
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : (∫⁻ x in Ω, ENNReal.ofReal (‖m x - avg‖ ^ 2)) = 0 := by
      have hvar := volume_mul_lintegral_sub_average_sq_le hΩ_bdd.measure_lt_top.ne hΩ_meas m
      have hR0 : (∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal (‖m x - m y‖ ^ 2)) = 0 := by
        have hpt0 : ∀ x y : EuclideanSpace ℝ (Fin 0), ENNReal.ofReal (‖m x - m y‖ ^ 2) = 0 := by
          intro x y
          rw [Subsingleton.elim x y, sub_self, norm_zero, sq, mul_zero, ENNReal.ofReal_zero]
        simp [hpt0]
      rw [hR0, nonpos_iff_eq_zero, mul_eq_zero] at hvar
      rcases hvar with hΩ0 | hI0
      · simp [Measure.restrict_eq_zero.mpr hΩ0]
      · exact hI0
    rw [hzero, mul_zero]
    exact zero_le
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  have hae_ball : ∀ᵐ z ∂volume,
      z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Metric.diam Ω) → c₀ ≤ j z := by
    have hae_open := ae_essInfBall_le j (Metric.diam Ω)
    have hball_ae :
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Metric.diam Ω) : Set _) =ᵐ[volume]
          Metric.ball 0 (Metric.diam Ω) := by
      rw [ae_eq_set]
      refine ⟨?_, ?_⟩
      · rw [Metric.closedBall_sdiff_ball]
        exact volume.addHaar_sphere 0 (Metric.diam Ω)
      · rw [sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]
    have hset_eq : (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (Metric.closedBall 0 (Metric.diam Ω)) =
        volume.restrict (Metric.ball 0 (Metric.diam Ω)) :=
      Measure.restrict_congr_set hball_ae
    rw [← hset_eq, ae_restrict_iff' isClosed_closedBall.measurableSet] at hae_open
    exact hae_open
  have h_inner : ∀ x ∈ Ω,
      c₀ * ∫⁻ y in Ω, ENNReal.ofReal (‖m x - m y‖ ^ 2) ≤
        ∫⁻ y in Ω, j (x - y) * ENNReal.ofReal (‖m x - m y‖ ^ 2) := by
    intro x hx
    have hy_meas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ m x - m y)
        (volume.restrict Ω) :=
      aestronglyMeasurable_const.sub (Lp.aestronglyMeasurable m)
    have hy_aem : AEMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (‖m x - m y‖ ^ 2)) (volume.restrict Ω) :=
      (hy_meas.norm.aemeasurable.pow_const 2).ennreal_ofReal
    rw [← lintegral_const_mul'' _ hy_aem]
    have hae_y : ∀ᵐ y ∂(volume.restrict Ω), c₀ ≤ j (x - y) := by
      have hmp := volume.measurePreserving_sub_left x
      have hae_sub := hmp.quasiMeasurePreserving.ae hae_ball
      rw [ae_restrict_iff' hΩ_meas]
      filter_upwards [hae_sub] with y hy_imp hyΩ
      refine hy_imp ?_
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hΩ_bdd hx hyΩ
    refine lintegral_mono_ae ?_
    filter_upwards [hae_y] with y hy
    exact mul_le_mul_left hy _
  have hsub_meas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ m x - avg)
      (volume.restrict Ω) :=
    (Lp.aestronglyMeasurable m).sub aestronglyMeasurable_const
  have hsub_aem : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (‖m x - avg‖ ^ 2)) (volume.restrict Ω) :=
    (hsub_meas.norm.aemeasurable.pow_const 2).ennreal_ofReal
  calc
    c₀ * volume Ω * ∫⁻ x in Ω, ENNReal.ofReal (‖m x - avg‖ ^ 2)
        = (c₀ * volume Ω) * ∫⁻ x in Ω, ENNReal.ofReal (‖m x - avg‖ ^ 2) := rfl
    _ = ∫⁻ x in Ω, (c₀ * volume Ω) * ENNReal.ofReal (‖m x - avg‖ ^ 2) :=
          (lintegral_const_mul'' _ hsub_aem).symm
    _ ≤ nonlocalEnergy Ω j m := by
          rw [nonlocalEnergy_def]
          refine setLIntegral_mono' hΩ_meas fun x hx ↦ ?_
          rw [mul_assoc]
          exact (mul_le_mul_right
            (pointwise_volume_mul_sub_average_sq_le hΩ_bdd.measure_lt_top.ne m x) c₀).trans
            (h_inner x hx)

/-- Real-valued nonlocal Poincaré inequality on a bounded measurable domain `Ω` for functions of
finite nonlocal energy:
`∫ x in Ω, ‖m x - (volume.real Ω)⁻¹ • ∫ y in Ω, m y‖ ^ 2 ≤
  ((essInfBall j (Metric.diam Ω)).toReal * volume.real Ω)⁻¹ * (nonlocalEnergy Ω j m).toReal`. -/
theorem integral_sub_average_sq_le
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_meas : MeasurableSet Ω) {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hpos : IsPositiveEssInfOnBall j Ω)
    (m : Lp F 2 (volume.restrict Ω)) (hE : nonlocalEnergy Ω j m ≠ ⊤) :
    ∫ x in Ω, ‖m x - (volume.real Ω)⁻¹ • ∫ y in Ω, m y‖ ^ 2 ≤
      ((essInfBall j (Metric.diam Ω)).toReal * volume.real Ω)⁻¹ *
        (nonlocalEnergy Ω j m).toReal := by
  rcases eq_or_ne (volume Ω) 0 with hΩ0 | hΩ0
  · have hμ0 : (volume.restrict Ω : Measure (EuclideanSpace ℝ (Fin n))) = 0 :=
      Measure.restrict_eq_zero.mpr hΩ0
    simp [nonlocalEnergy_def, hμ0, measureReal_def, hΩ0]
  have hΩ_pos : 0 < volume Ω := pos_iff_ne_zero.mpr hΩ0
  have hΩ_top : volume Ω ≠ ⊤ := hΩ_bdd.measure_lt_top.ne
  have hΩ_real_pos : 0 < volume.real Ω := ENNReal.toReal_pos hΩ_pos.ne' hΩ_top
  let avg : F := (volume.real Ω)⁻¹ • ∫ y in Ω, m y
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ_top
  have hsub_memLp : MemLp (fun x ↦ m x - avg) 2 (volume.restrict Ω) :=
    (Lp.memLp m).sub (memLp_const avg)
  have hint_eq : ∫ x in Ω, ‖m x - avg‖ ^ 2 =
      (∫⁻ x in Ω, ENNReal.ofReal (‖m x - avg‖ ^ 2)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((hsub_memLp.aestronglyMeasurable.norm.aemeasurable.pow_const 2).aestronglyMeasurable)]
  have hpoinc := lintegral_sub_average_sq_le hΩ_bdd hΩ_meas j m
  by_cases hc₀_top : essInfBall j (Metric.diam Ω) = ⊤
  · have hI0 : (∫⁻ x in Ω, ENNReal.ofReal (‖m x - avg‖ ^ 2)) = 0 := by
      by_contra hI
      have htop : essInfBall j (Metric.diam Ω) * volume Ω *
          ∫⁻ x in Ω, ENNReal.ofReal (‖m x - avg‖ ^ 2) = ⊤ := by
        rw [hc₀_top, ENNReal.top_mul hΩ_pos.ne', ENNReal.top_mul hI]
      exact hE (top_le_iff.mp (htop ▸ hpoinc))
    rw [hint_eq, hI0, ENNReal.toReal_zero, hc₀_top, ENNReal.toReal_top, zero_mul, inv_zero,
      zero_mul]
  · rw [isPositiveEssInfOnBall_def] at hpos
    have hc₀_pos : 0 < (essInfBall j (Metric.diam Ω)).toReal :=
      ENNReal.toReal_pos hpos.ne' hc₀_top
    have hmono := ENNReal.toReal_mono hE hpoinc
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← hint_eq] at hmono
    exact (le_inv_mul_iff₀ (mul_pos hc₀_pos hΩ_real_pos)).mpr hmono

end Poincare

/-! ### Second-Moment Decay and Integrable Kernel Bound -/

section DecayAndIntegrable

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F]

/-- Asymptotic decay of the normalized second moment of a Lévy kernel at infinity:
`R⁻¹ ^ 2 * (∫⁻ z in Metric.ball 0 R, ENNReal.ofReal (‖z‖ ^ 2) * j z).toReal → 0` as `R → ∞`. -/
theorem tendsto_inv_sq_mul_lintegral_ball_atTop
    {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hj : AEMeasurable j volume) (hj_levy : IsLevyKernel j) :
    Filter.Tendsto
      (fun R : ℝ ↦
        R⁻¹ ^ 2 *
          (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
            ENNReal.ofReal (‖z‖ ^ 2) * j z).toReal)
      Filter.atTop (nhds 0) := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun z ↦ min 1 (ENNReal.ofReal (‖z‖ ^ 2)) * j z
  have hg_meas : AEMeasurable g volume :=
    (measurable_const.min (continuous_norm.measurable.pow_const 2).ennreal_ofReal).aemeasurable.mul
      hj
  let g' : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := hg_meas.mk g
  have hg_eq : g =ᵐ[volume] g' := hg_meas.ae_eq_mk
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.withDensity g'
  have hμ_univ : μ Set.univ < ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← lintegral_congr_ae hg_eq,
      ← levyIntegral_def]
    exact hj_levy.lt_top
  have hfin : IsFiniteMeasure μ := ⟨hμ_univ⟩
  let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ (Metric.ball 0 (k + 1 : ℝ))ᶜ
  have hA_meas : ∀ k, MeasurableSet (A k) := fun _ ↦ measurableSet_ball.compl
  have hA_anti : Antitone A := fun k₁ k₂ hk ↦
    compl_subset_compl.mpr (Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hk 1))
  have hA_inter : (⋂ k : ℕ, A k) = ∅ := by
    ext z
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    exact ⟨Nat.floor ‖z‖, by simp [A, Nat.lt_floor_add_one ‖z‖]⟩
  have htend_μ : Filter.Tendsto (fun k : ℕ ↦ (μ (A k)).toReal) Filter.atTop (nhds 0) := by
    have h0 := tendsto_measure_iInter_atTop (fun k ↦ (hA_meas k).nullMeasurableSet) hA_anti
      ⟨0, measure_ne_top μ (A 0)⟩
    rw [hA_inter, measure_empty] at h0
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp htend_μ) (ε / 2) (half_pos hε)
  have hk_lt : (μ (A k)).toReal < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hk k le_rfl
  let K : ℝ := (k : ℝ) + 1
  have hK1 : 1 ≤ K := by linarith [Nat.cast_nonneg (α := ℝ) k]
  let I_K : ℝ :=
    (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) K,
      ENNReal.ofReal (‖z‖ ^ 2) * j z).toReal
  have hIK1_pos : 0 < I_K + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  let R₀ : ℝ := max K (Real.sqrt (2 * (I_K + 1) / ε))
  refine ⟨R₀, fun R hR ↦ ?_⟩
  have hKR : K ≤ R := (le_max_left _ _).trans hR
  have hR1 : 1 ≤ R := hK1.trans hKR
  have hRpos : 0 < R := zero_lt_one.trans_le hR1
  have hsqrtR : Real.sqrt (2 * (I_K + 1) / ε) ≤ R := (le_max_right _ _).trans hR
  have hIK_bound : R⁻¹ ^ 2 * I_K < ε / 2 := by
    have hsq : 2 * (I_K + 1) / ε ≤ R ^ 2 := by
      have hnonneg : 0 ≤ 2 * (I_K + 1) / ε := by positivity
      calc
        2 * (I_K + 1) / ε = (Real.sqrt (2 * (I_K + 1) / ε)) ^ 2 :=
            (Real.sq_sqrt hnonneg).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrtR 2
    have hR2pos : 0 < R ^ 2 := sq_pos_of_pos hRpos
    calc
      R⁻¹ ^ 2 * I_K = I_K / R ^ 2 := by ring
      _ < (I_K + 1) / R ^ 2 := div_lt_div_of_pos_right (by linarith) hR2pos
      _ ≤ (I_K + 1) / (2 * (I_K + 1) / ε) :=
          div_le_div_of_nonneg_left hIK1_pos.le (by positivity) hsq
      _ = ε / 2 := by
          field_simp [hIK1_pos.ne']
  have hball_split :
      (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ENNReal.ofReal (‖z‖ ^ 2) * j z) ≤
        (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) K, ENNReal.ofReal (‖z‖ ^ 2) * j z) +
          ENNReal.ofReal (R ^ 2) * μ (A k) := by
    have hsub_union : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆
        Metric.ball 0 K ∪ (Metric.ball 0 R \ Metric.ball 0 K) := by
      intro z hz
      by_cases hzK : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) K
      · exact Or.inl hzK
      · exact Or.inr ⟨hz, hzK⟩
    have h_annulus :
        (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ Metric.ball 0 K,
            ENNReal.ofReal (‖z‖ ^ 2) * j z) ≤
          ENNReal.ofReal (R ^ 2) * μ (A k) := by
      have hpt_ann : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ Metric.ball 0 K,
          ENNReal.ofReal (‖z‖ ^ 2) * j z ≤ ENNReal.ofReal (R ^ 2) * g z := by
        intro z ⟨hzR, hzK⟩
        rw [Metric.mem_ball, dist_zero_right] at hzR hzK
        rw [not_lt] at hzK
        have hz1 : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ (hK1.trans hzK)
        have hzR2 : ‖z‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg z]) hzR.le
        have hmin1 : min 1 (ENNReal.ofReal (‖z‖ ^ 2)) = 1 :=
          min_eq_left (ENNReal.one_le_ofReal.mpr hz1)
        calc
          ENNReal.ofReal (‖z‖ ^ 2) * j z
              ≤ ENNReal.ofReal (R ^ 2) * j z :=
                mul_le_mul_left (ENNReal.ofReal_le_ofReal hzR2) _
          _ = ENNReal.ofReal (R ^ 2) * (min 1 (ENNReal.ofReal (‖z‖ ^ 2)) * j z) := by
                rw [hmin1, one_mul]
      have hmeas_diff : MeasurableSet
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ Metric.ball 0 K) :=
        measurableSet_ball.diff measurableSet_ball
      calc
        (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ Metric.ball 0 K,
            ENNReal.ofReal (‖z‖ ^ 2) * j z)
            ≤ ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ Metric.ball 0 K,
                ENNReal.ofReal (R ^ 2) * g z :=
              setLIntegral_mono' hmeas_diff hpt_ann
        _ ≤ ∫⁻ z in A k, ENNReal.ofReal (R ^ 2) * g z := by
              refine lintegral_mono_set fun z ⟨_, hzK⟩ ↦ ?_
              exact hzK
        _ = ENNReal.ofReal (R ^ 2) * ∫⁻ z in A k, g z :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (R ^ 2) * μ (A k) := by
              congr 1
              rw [withDensity_apply _ (hA_meas k)]
              exact lintegral_congr_ae (ae_restrict_of_ae hg_eq)
    calc
      (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ENNReal.ofReal (‖z‖ ^ 2) * j z)
          ≤ ∫⁻ z in Metric.ball 0 K ∪ (Metric.ball 0 R \ Metric.ball 0 K),
              ENNReal.ofReal (‖z‖ ^ 2) * j z :=
            lintegral_mono_set hsub_union
      _ ≤ (∫⁻ z in Metric.ball 0 K, ENNReal.ofReal (‖z‖ ^ 2) * j z) +
            ∫⁻ z in Metric.ball 0 R \ Metric.ball 0 K, ENNReal.ofReal (‖z‖ ^ 2) * j z :=
            lintegral_union_le _ _ _
      _ ≤ (∫⁻ z in Metric.ball 0 K, ENNReal.ofReal (‖z‖ ^ 2) * j z) +
            ENNReal.ofReal (R ^ 2) * μ (A k) :=
            add_le_add le_rfl h_annulus
  have hIK_top :
      (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) K,
        ENNReal.ofReal (‖z‖ ^ 2) * j z) ≠ ⊤ := by
    have hpt_K : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) K,
        ENNReal.ofReal (‖z‖ ^ 2) * j z ≤ ENNReal.ofReal (K ^ 2) * g z := by
      intro z hzK
      rw [Metric.mem_ball, dist_zero_right] at hzK
      have hreal : ‖z‖ ^ 2 ≤ K ^ 2 * min 1 (‖z‖ ^ 2) := by
        rcases le_or_gt ‖z‖ 1 with hz1 | hz1
        · rw [min_eq_right (by nlinarith [norm_nonneg z])]
          have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK1
          nlinarith [sq_nonneg ‖z‖]
        · rw [min_eq_left (one_le_pow₀ hz1.le), mul_one]
          exact sq_le_sq' (by linarith [norm_nonneg z]) hzK.le
      have henn : ENNReal.ofReal (‖z‖ ^ 2) ≤
          ENNReal.ofReal (K ^ 2) * min 1 (ENNReal.ofReal (‖z‖ ^ 2)) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_min, ← ENNReal.ofReal_mul (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hreal
      calc
        ENNReal.ofReal (‖z‖ ^ 2) * j z
            ≤ (ENNReal.ofReal (K ^ 2) * min 1 (ENNReal.ofReal (‖z‖ ^ 2))) * j z :=
              mul_le_mul_left henn _
        _ = ENNReal.ofReal (K ^ 2) * g z := by
              dsimp only [g]
              ring
    have hle_K :
        (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) K, ENNReal.ofReal (‖z‖ ^ 2) * j z) ≤
          ENNReal.ofReal (K ^ 2) * levyIntegral j := by
      calc
        (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) K, ENNReal.ofReal (‖z‖ ^ 2) * j z)
            ≤ ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) K, ENNReal.ofReal (K ^ 2) * g z :=
              setLIntegral_mono' measurableSet_ball hpt_K
        _ ≤ ∫⁻ z, ENNReal.ofReal (K ^ 2) * g z :=
              lintegral_mono' Measure.restrict_le_self le_rfl
        _ = ENNReal.ofReal (K ^ 2) * levyIntegral j := by
              rw [levyIntegral_def]
              exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    exact (hle_K.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hj_levy.lt_top)).ne
  have hRHS_top :
      (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) K, ENNReal.ofReal (‖z‖ ^ 2) * j z) +
        ENNReal.ofReal (R ^ 2) * μ (A k) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hIK_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)⟩
  have hreal_mono := ENNReal.toReal_mono hRHS_top hball_split
  rw [ENNReal.toReal_add hIK_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg R)] at hreal_mono
  have h_final :
      R⁻¹ ^ 2 *
          (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
            ENNReal.ofReal (‖z‖ ^ 2) * j z).toReal < ε := by
    calc
      R⁻¹ ^ 2 *
          (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
            ENNReal.ofReal (‖z‖ ^ 2) * j z).toReal
          ≤ R⁻¹ ^ 2 * (I_K + R ^ 2 * (μ (A k)).toReal) :=
            mul_le_mul_of_nonneg_left hreal_mono (sq_nonneg _)
      _ = R⁻¹ ^ 2 * I_K + (R⁻¹ ^ 2 * R ^ 2) * (μ (A k)).toReal := by ring
      _ = R⁻¹ ^ 2 * I_K + (μ (A k)).toReal := by
            rw [← mul_pow, inv_mul_cancel₀ hRpos.ne', one_pow, one_mul]
      _ < ε / 2 + ε / 2 := add_lt_add hIK_bound hk_lt
      _ = ε := add_halves ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)]
  exact h_final

/-- Upper bound on `nonlocalEnergy Ω j m` by
`4 * (∫⁻ z, j z) * ∫⁻ x in Ω, ENNReal.ofReal (‖m x‖ ^ 2)` for any `AEStronglyMeasurable`
function `m` on `Ω`. -/
theorem nonlocalEnergy_le_of_integrable
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {j : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {m : EuclideanSpace ℝ (Fin n) → F}
    (hm : AEStronglyMeasurable m (volume.restrict Ω)) :
    nonlocalEnergy Ω j m ≤
      4 * (∫⁻ z, j z) * ∫⁻ x in Ω, ENNReal.ofReal (‖m x‖ ^ 2) := by
  let m' : EuclideanSpace ℝ (Fin n) → F := hm.mk m
  have hm'_sm : StronglyMeasurable m' := hm.stronglyMeasurable_mk
  have hm'_norm_sq : Measurable (fun x ↦ ENNReal.ofReal (‖m' x‖ ^ 2)) :=
    ((continuous_norm.comp_stronglyMeasurable hm'_sm).measurable.pow_const 2).ennreal_ofReal
  have hm_eq : m =ᵐ[volume.restrict Ω] m' := hm.ae_eq_mk
  have hL_eq : (∫⁻ x in Ω, ENNReal.ofReal (‖m x‖ ^ 2)) =
      ∫⁻ x in Ω, ENNReal.ofReal (‖m' x‖ ^ 2) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hm_eq] with x hx
    rw [hx]
  rw [nonlocalEnergy_congr_ae hm_eq, hL_eq]
  rcases eq_or_ne (∫⁻ z, j z) ⊤ with hj_top | _
  · rcases eq_or_ne (∫⁻ x in Ω, ENNReal.ofReal (‖m' x‖ ^ 2)) 0 with hL0 | hLpos
    · have hm'0 : m' =ᵐ[volume.restrict Ω] 0 := by
        rw [lintegral_eq_zero_iff hm'_norm_sq] at hL0
        filter_upwards [hL0] with x hx
        have hsq : ‖m' x‖ ^ 2 = 0 :=
          le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [nonlocalEnergy_congr_ae hm'0, nonlocalEnergy_zero]
      exact zero_le
    · rw [hj_top, ENNReal.mul_top (by norm_num), ENNReal.top_mul hLpos]
      exact le_top
  · let Ωm : Set (EuclideanSpace ℝ (Fin n)) := toMeasurable volume Ω
    have hΩm_meas : MeasurableSet Ωm := measurableSet_toMeasurable volume Ω
    have hμ_eq : volume.restrict Ωm = volume.restrict Ω :=
      Measure.restrict_toMeasurable_of_sfinite Ω
    rw [nonlocalEnergy_def, ← hμ_eq]
    obtain ⟨j₀, hj₀m, hj₀le, hj₀eq⟩ := exists_measurable_minorant_kernel j
    have h_eq_j₀ :
        (∫⁻ x in Ωm, ∫⁻ y in Ωm, j (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2)) =
          ∫⁻ x in Ωm, ∫⁻ y in Ωm, j₀ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) := by
      refine setLIntegral_congr_fun hΩm_meas fun x _ ↦ ?_
      have hwm : Measurable (fun y ↦ ENNReal.ofReal (‖m' x - m' y‖ ^ 2)) :=
        ((continuous_norm.comp_stronglyMeasurable
          (stronglyMeasurable_const.sub hm'_sm)).measurable.pow_const 2).ennreal_ofReal
      exact hj₀eq x Ωm _ hΩm_meas hwm (fun _ ↦ ENNReal.ofReal_ne_top)
    rw [h_eq_j₀]
    have hpt : ∀ x y : EuclideanSpace ℝ (Fin n),
        j₀ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2) ≤
          2 * (j₀ (x - y) * ENNReal.ofReal (‖m' x‖ ^ 2)) +
            2 * (j₀ (x - y) * ENNReal.ofReal (‖m' y‖ ^ 2)) := by
      intro x y
      have hsq : ‖m' x - m' y‖ ^ 2 ≤ 2 * ‖m' x‖ ^ 2 + 2 * ‖m' y‖ ^ 2 := by
        have h1 : ‖m' x - m' y‖ ^ 2 ≤ (‖m' x‖ + ‖m' y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
        have h2 : (‖m' x‖ + ‖m' y‖) ^ 2 ≤ 2 * (‖m' x‖ ^ 2 + ‖m' y‖ ^ 2) := add_sq_le
        linarith
      have henn : ENNReal.ofReal (‖m' x - m' y‖ ^ 2) ≤
          2 * ENNReal.ofReal (‖m' x‖ ^ 2) + 2 * ENNReal.ofReal (‖m' y‖ ^ 2) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal hsq
      calc
        j₀ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2)
            ≤ j₀ (x - y) * (2 * ENNReal.ofReal (‖m' x‖ ^ 2) + 2 * ENNReal.ofReal (‖m' y‖ ^ 2)) :=
              mul_le_mul_right henn _
        _ = 2 * (j₀ (x - y) * ENNReal.ofReal (‖m' x‖ ^ 2)) +
              2 * (j₀ (x - y) * ENNReal.ofReal (‖m' y‖ ^ 2)) := by
            ring
    have hA_meas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        2 * (j₀ (p.1 - p.2) * ENNReal.ofReal (‖m' p.1‖ ^ 2))) :=
      measurable_const.mul
        ((hj₀m.comp (measurable_fst.sub measurable_snd)).mul (hm'_norm_sq.comp measurable_fst))
    have hB_meas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        2 * (j₀ (p.1 - p.2) * ENNReal.ofReal (‖m' p.2‖ ^ 2))) :=
      measurable_const.mul
        ((hj₀m.comp (measurable_fst.sub measurable_snd)).mul (hm'_norm_sq.comp measurable_snd))
    have hj₀_int : (∫⁻ z, j₀ z) ≤ ∫⁻ z, j z := lintegral_mono hj₀le
    have h_term1 :
        (∫⁻ x in Ωm, ∫⁻ y in Ωm, 2 * (j₀ (x - y) * ENNReal.ofReal (‖m' x‖ ^ 2))) ≤
          2 * (∫⁻ z, j z) * ∫⁻ x in Ωm, ENNReal.ofReal (‖m' x‖ ^ 2) := by
      have h_in : ∀ x,
          (∫⁻ y in Ωm, 2 * (j₀ (x - y) * ENNReal.ofReal (‖m' x‖ ^ 2))) ≤
            2 * (∫⁻ z, j z) * ENNReal.ofReal (‖m' x‖ ^ 2) := by
        intro x
        rw [lintegral_const_mul' _ _ (by norm_num),
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
        refine mul_le_mul_left (mul_le_mul_right ?_ 2) _
        calc
          ∫⁻ y in Ωm, j₀ (x - y)
              ≤ ∫⁻ y, j₀ (x - y) := lintegral_mono' Measure.restrict_le_self le_rfl
          _ = ∫⁻ z, j₀ z :=
                (volume.measurePreserving_sub_left x).lintegral_comp_emb
                  (MeasurableEquiv.subLeft x).measurableEmbedding j₀
          _ ≤ ∫⁻ z, j z := hj₀_int
      calc
        (∫⁻ x in Ωm, ∫⁻ y in Ωm, 2 * (j₀ (x - y) * ENNReal.ofReal (‖m' x‖ ^ 2)))
            ≤ ∫⁻ x in Ωm, (2 * ∫⁻ z, j z) * ENNReal.ofReal (‖m' x‖ ^ 2) :=
              setLIntegral_mono' hΩm_meas fun x _ ↦ h_in x
        _ = (2 * ∫⁻ z, j z) * ∫⁻ x in Ωm, ENNReal.ofReal (‖m' x‖ ^ 2) :=
              lintegral_const_mul _ hm'_norm_sq
    have h_term2 :
        (∫⁻ x in Ωm, ∫⁻ y in Ωm, 2 * (j₀ (x - y) * ENNReal.ofReal (‖m' y‖ ^ 2))) ≤
          2 * (∫⁻ z, j z) * ∫⁻ x in Ωm, ENNReal.ofReal (‖m' x‖ ^ 2) := by
      rw [lintegral_lintegral_swap hB_meas.aemeasurable]
      have h_in : ∀ y,
          (∫⁻ x in Ωm, 2 * (j₀ (x - y) * ENNReal.ofReal (‖m' y‖ ^ 2))) ≤
            2 * (∫⁻ z, j z) * ENNReal.ofReal (‖m' y‖ ^ 2) := by
        intro y
        rw [lintegral_const_mul' _ _ (by norm_num),
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
        refine mul_le_mul_left (mul_le_mul_right ?_ 2) _
        calc
          ∫⁻ x in Ωm, j₀ (x - y)
              ≤ ∫⁻ x, j₀ (x - y) := lintegral_mono' Measure.restrict_le_self le_rfl
          _ = ∫⁻ z, j₀ z :=
                (measurePreserving_sub_right volume y).lintegral_comp_emb
                  (MeasurableEquiv.subRight y).measurableEmbedding j₀
          _ ≤ ∫⁻ z, j z := hj₀_int
      calc
        (∫⁻ y in Ωm, ∫⁻ x in Ωm, 2 * (j₀ (x - y) * ENNReal.ofReal (‖m' y‖ ^ 2)))
            ≤ ∫⁻ y in Ωm, (2 * ∫⁻ z, j z) * ENNReal.ofReal (‖m' y‖ ^ 2) :=
              setLIntegral_mono' hΩm_meas fun y _ ↦ h_in y
        _ = (2 * ∫⁻ z, j z) * ∫⁻ y in Ωm, ENNReal.ofReal (‖m' y‖ ^ 2) :=
              lintegral_const_mul _ hm'_norm_sq
    have h_bound :
        (∫⁻ x in Ωm, ∫⁻ y in Ωm, j₀ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2)) ≤
          4 * (∫⁻ z, j z) * ∫⁻ x in Ωm, ENNReal.ofReal (‖m' x‖ ^ 2) := by
      calc
        (∫⁻ x in Ωm, ∫⁻ y in Ωm, j₀ (x - y) * ENNReal.ofReal (‖m' x - m' y‖ ^ 2))
            ≤ ∫⁻ x in Ωm, ∫⁻ y in Ωm,
                (2 * (j₀ (x - y) * ENNReal.ofReal (‖m' x‖ ^ 2)) +
                 2 * (j₀ (x - y) * ENNReal.ofReal (‖m' y‖ ^ 2))) := by
              refine setLIntegral_mono' hΩm_meas fun x _ ↦ ?_
              exact setLIntegral_mono' hΩm_meas fun y _ ↦ hpt x y
        _ = (∫⁻ x in Ωm, ∫⁻ y in Ωm, 2 * (j₀ (x - y) * ENNReal.ofReal (‖m' x‖ ^ 2))) +
              (∫⁻ x in Ωm, ∫⁻ y in Ωm, 2 * (j₀ (x - y) * ENNReal.ofReal (‖m' y‖ ^ 2))) := by
              rw [← lintegral_add_left' hA_meas.lintegral_prod_right'.aemeasurable]
              refine setLIntegral_congr_fun hΩm_meas fun x _ ↦ ?_
              exact lintegral_add_left'
                (hA_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable _
        _ ≤ 2 * (∫⁻ z, j z) * (∫⁻ x in Ωm, ENNReal.ofReal (‖m' x‖ ^ 2)) +
              2 * (∫⁻ z, j z) * ∫⁻ x in Ωm, ENNReal.ofReal (‖m' x‖ ^ 2) :=
              add_le_add h_term1 h_term2
        _ = 4 * (∫⁻ z, j z) * ∫⁻ x in Ωm, ENNReal.ofReal (‖m' x‖ ^ 2) := by
              ring
    simpa only [hμ_eq] using h_bound

end DecayAndIntegrable

/-! ### Concrete Fractional Kernel Witness -/

section FractionalKernel

private lemma integrableOn_norm_rpow_ball_euclidean {n : ℕ} (hn : 1 ≤ n) {p R : ℝ}
    (hp : -(n : ℝ) < p) (hR : 0 < R) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ p)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) volume := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn0)
  let f : ℝ → ℝ := (Ioo 0 R).indicator fun r ↦ r ^ p
  have hae : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun z ↦ ‖z‖ ^ p) =ᵐ[volume]
      fun z ↦ f ‖z‖ := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
      with z hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    by_cases hzR : ‖z‖ < R
    · have hz_mem : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
        simpa [Metric.mem_ball, dist_zero_right] using hzR
      simp [f, indicator_of_mem hz_mem, indicator_of_mem (show ‖z‖ ∈ Ioo 0 R from ⟨hz_pos, hzR⟩)]
    · have hz_nmem : z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
        simpa [Metric.mem_ball, dist_zero_right] using hzR
      have hnorm_nmem : ‖z‖ ∉ Ioo 0 R := fun h ↦ hzR h.2
      simp [f, indicator_of_notMem hz_nmem, indicator_of_notMem hnorm_nmem]
  have hrad_int : IntegrableOn (fun y : ℝ ↦ y ^ ((n : ℝ) - 1 + p)) (Ioo 0 R) volume := by
    have hII := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (r := (n : ℝ) - 1 + p)
      (by linarith)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp hII).mono_set
      Ioo_subset_Ioc_self
  have hrad_ind : Integrable ((Ioo 0 R).indicator (fun y : ℝ ↦ y ^ ((n : ℝ) - 1 + p))) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hrad_int
  have hrad_Ioi : IntegrableOn (fun y : ℝ ↦ y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) •
      f y) (Ioi 0) volume := by
    refine hrad_ind.integrableOn.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    by_cases hyR : y < R
    · have hy_mem : y ∈ Ioo 0 R := ⟨hy, hyR⟩
      simp only [f, indicator_of_mem hy_mem, smul_eq_mul, finrank_euclideanSpace_fin]
      rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one, ← Real.rpow_add hy]
    · have hy_nmem : y ∉ Ioo 0 R := fun h ↦ hyR h.2
      simp [f, hy_nmem]
  have hf_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ f ‖z‖) volume :=
    (MeasureTheory.integrable_fun_norm_addHaar volume).mpr hrad_Ioi
  exact (integrable_indicator_iff measurableSet_ball).mp (hf_int.congr hae.symm)

private lemma integrableOn_norm_rpow_compl_closedBall_euclidean {n : ℕ} (hn : 1 ≤ n) {p R : ℝ}
    (hp : p < -(n : ℝ)) (hR : 0 < R) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ p)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ volume := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn0)
  let f : ℝ → ℝ := (Ioi R).indicator fun r ↦ r ^ p
  have hind : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ.indicator
      (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ p) = fun z ↦ f ‖z‖ := by
    ext z
    simp [f, indicator, Metric.mem_closedBall, dist_zero_right]
  rw [← integrable_indicator_iff isClosed_closedBall.measurableSet.compl, hind,
    MeasureTheory.integrable_fun_norm_addHaar volume]
  have hrad : Integrable ((Ioi R).indicator (fun y : ℝ ↦ y ^ ((n : ℝ) - 1 + p))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_Ioi_rpow_of_lt (by linarith) hR)
  refine hrad.integrableOn.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
  by_cases hyR : R < y
  · simp only [f, indicator_of_mem (show y ∈ Ioi R from hyR), smul_eq_mul,
      finrank_euclideanSpace_fin]
    rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one, ← Real.rpow_add hy]
  · simp [f, hyR]

private lemma not_integrableOn_norm_rpow_ball_euclidean {n : ℕ} (hn : 1 ≤ n) {p R : ℝ}
    (hp : p ≤ -(n : ℝ)) (hR : 0 < R) :
    ¬ IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ p)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) volume := by
  intro hball
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn0)
  let f : ℝ → ℝ := (Ioo 0 R).indicator fun r ↦ r ^ p
  have hae : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun z ↦ ‖z‖ ^ p) =ᵐ[volume]
      fun z ↦ f ‖z‖ := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
      with z hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    by_cases hzR : ‖z‖ < R
    · have hz_mem : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
        simpa [Metric.mem_ball, dist_zero_right] using hzR
      simp [f, indicator_of_mem hz_mem, indicator_of_mem (show ‖z‖ ∈ Ioo 0 R from ⟨hz_pos, hzR⟩)]
    · have hz_nmem : z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
        simpa [Metric.mem_ball, dist_zero_right] using hzR
      have hnorm_nmem : ‖z‖ ∉ Ioo 0 R := fun h ↦ hzR h.2
      simp [f, indicator_of_notMem hz_nmem, indicator_of_notMem hnorm_nmem]
  have hf_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ f ‖z‖) volume :=
    ((integrable_indicator_iff measurableSet_ball).mpr hball).congr hae
  have hrad_Ioi := (MeasureTheory.integrable_fun_norm_addHaar volume).mp hf_int
  let r₀ : ℝ := min R 1
  have hr₀_pos : 0 < r₀ := lt_min hR zero_lt_one
  have hr₀_le_R : r₀ ≤ R := min_le_left R 1
  have hr₀_le_one : r₀ ≤ 1 := min_le_right R 1
  have hpow_int : IntegrableOn (fun y : ℝ ↦ y ^ ((n : ℝ) - 1 + p)) (Ioo 0 r₀) volume := by
    have hsub : Ioo 0 r₀ ⊆ Ioi 0 := fun _ hy ↦ hy.1
    refine (hrad_Ioi.mono_set hsub).congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    have hyR : y ∈ Ioo 0 R := ⟨hy.1, hy.2.trans_le hr₀_le_R⟩
    simp only [f, indicator_of_mem hyR, smul_eq_mul, finrank_euclideanSpace_fin]
    rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one, ← Real.rpow_add hy.1]
  have hinv_int_Ioo : IntegrableOn (fun y : ℝ ↦ y⁻¹) (Ioo 0 r₀) volume := by
    refine hpow_int.mono' (measurable_inv.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine ae_of_all _ fun y hy ↦ ?_
    have hy0 : 0 < y := hy.1
    have hy1 : y ≤ 1 := hy.2.le.trans hr₀_le_one
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hy0.le), ← Real.rpow_neg_one y]
    exact Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (by linarith)
  have hinv_int_Ioc : IntegrableOn (fun y : ℝ ↦ y⁻¹) (Ioc 0 r₀) volume := by
    have hae_set : (Ioo 0 r₀ : Set ℝ) =ᵐ[volume] Ioc 0 r₀ := by
      rw [ae_eq_set]
      refine ⟨?_, ?_⟩
      · rw [sdiff_eq_empty.mpr Ioo_subset_Ioc_self, measure_empty]
      · refine measure_mono_null (fun y hy ↦ ?_) (measure_singleton r₀)
        exact le_antisymm hy.1.2 (not_lt.mp fun hlt ↦ hy.2 ⟨hy.1.1, hlt⟩)
    exact hinv_int_Ioo.congr_set_ae hae_set.symm
  have hII := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr₀_pos.le).mpr hinv_int_Ioc
  rw [intervalIntegrable_inv_iff] at hII
  rcases hII with h0 | hmem
  · exact hr₀_pos.ne h0
  · exact hmem (left_mem_uIcc)

/-- Standard `s`-fractional interaction kernel `z ↦ ENNReal.ofReal (‖z‖ ^ (-(n : ℝ) - 2 * s))`
on `EuclideanSpace ℝ (Fin n)`. -/
def fractionalKernel (n : ℕ) (s : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖z‖ ^ (-(n : ℝ) - 2 * s))

/-- Definitional unfolding of `fractionalKernel`. -/
theorem fractionalKernel_def (n : ℕ) (s : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    fractionalKernel n s z = ENNReal.ofReal (‖z‖ ^ (-(n : ℝ) - 2 * s)) := by
  rfl

/-- Symmetry of `fractionalKernel n s`. -/
theorem isSymmetricKernel_fractionalKernel (n : ℕ) (s : ℝ) :
    IsSymmetricKernel (fractionalKernel n s) := by
  rw [isSymmetricKernel_def]
  intro z
  simp [fractionalKernel_def]

/-- Lévy integrability of `fractionalKernel n s` for `1 ≤ n` and `0 < s < 1`. -/
theorem isLevyKernel_fractionalKernel {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    IsLevyKernel (fractionalKernel n s) := by
  rw [isLevyKernel_iff_lt_top, levyIntegral_def]
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn0)
  have hzero : (volume : Measure (EuclideanSpace ℝ (Fin n))) ({0} : Set _) = 0 :=
    measure_singleton 0
  have hint_ball : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (2 - (n : ℝ) - 2 * s))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) volume :=
    (integrableOn_norm_rpow_ball_euclidean hn (by linarith) two_pos).mono_set
      (Metric.closedBall_subset_ball one_lt_two)
  have hfin_ball :
      (∫⁻ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          min 1 (ENNReal.ofReal (‖z‖ ^ 2)) * fractionalKernel n s z ∂volume) < ⊤ := by
    have hae : ∀ᵐ z ∂(volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)),
        min 1 (ENNReal.ofReal (‖z‖ ^ 2)) * fractionalKernel n s z ≤
          ENNReal.ofReal (‖z‖ ^ (2 - (n : ℝ) - 2 * s)) := by
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hzero)] with z hz
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      calc
        min 1 (ENNReal.ofReal (‖z‖ ^ 2)) * fractionalKernel n s z
            ≤ ENNReal.ofReal (‖z‖ ^ 2) * ENNReal.ofReal (‖z‖ ^ (-(n : ℝ) - 2 * s)) := by
              rw [fractionalKernel_def]
              exact mul_le_mul_left (min_le_right _ _) _
        _ = ENNReal.ofReal (‖z‖ ^ (2 : ℝ) * ‖z‖ ^ (-(n : ℝ) - 2 * s)) := by
              rw [Real.rpow_two, ← ENNReal.ofReal_mul (sq_nonneg _)]
        _ = ENNReal.ofReal (‖z‖ ^ (2 - (n : ℝ) - 2 * s)) := by
              rw [← Real.rpow_add hz_pos]
              ring_nf
    refine (lintegral_mono_ae hae).trans_lt ?_
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ by positivity)).mp
      hint_ball.hasFiniteIntegral
  have hint_compl : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (-(n : ℝ) - 2 * s))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ volume :=
    integrableOn_norm_rpow_compl_closedBall_euclidean hn (by linarith) zero_lt_one
  have hfin_compl :
      (∫⁻ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
          min 1 (ENNReal.ofReal (‖z‖ ^ 2)) * fractionalKernel n s z ∂volume) < ⊤ := by
    have hle : ∀ z : EuclideanSpace ℝ (Fin n),
        min 1 (ENNReal.ofReal (‖z‖ ^ 2)) * fractionalKernel n s z ≤
          ENNReal.ofReal (‖z‖ ^ (-(n : ℝ) - 2 * s)) := fun z ↦ by
      rw [← fractionalKernel_def]
      exact (mul_le_mul_left (min_le_left _ _) _).trans_eq (one_mul _)
    refine (lintegral_mono hle).trans_lt ?_
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ by positivity)).mp
      hint_compl.hasFiniteIntegral
  rw [← lintegral_add_compl _ isClosed_closedBall.measurableSet]
  exact ENNReal.add_lt_top.mpr ⟨hfin_ball, hfin_compl⟩

/-- Non-integrability of `fractionalKernel n s` on positive balls when `1 ≤ n` and `0 < s`. -/
theorem isNonIntegrableKernel_fractionalKernel {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    IsNonIntegrableKernel (fractionalKernel n s) := by
  rw [isNonIntegrableKernel_def]
  intro R hR
  have hnot : ¬ IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (-(n : ℝ) - 2 * s))
      (Metric.ball 0 R) volume :=
    not_integrableOn_norm_rpow_ball_euclidean hn (by linarith) hR
  by_contra hne
  have hfin : HasFiniteIntegral
      (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (-(n : ℝ) - 2 * s))
      (volume.restrict (Metric.ball 0 R)) := by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ by positivity)]
    simpa [fractionalKernel_def] using lt_top_iff_ne_top.mpr hne
  exact hnot ⟨(continuous_norm.measurable.pow_const _).aestronglyMeasurable, hfin⟩

/-- Fractional lower bound for `fractionalKernel n s` when `1 ≤ n` and `0 < s < 1`. -/
theorem hasFractionalLowerBound_fractionalKernel {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    HasFractionalLowerBound (fractionalKernel n s) := by
  refine hasFractionalLowerBound_of_forall hn zero_lt_one zero_lt_one hs₀ hs₁ fun z _ ↦ ?_
  rw [fractionalKernel_def, one_div, ← Real.rpow_neg (norm_nonneg z)]
  ring_nf
  exact le_rfl

end FractionalKernel

end PaperLib.NonlocalEnergy

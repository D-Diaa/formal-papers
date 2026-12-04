/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.SubharmonicSuperlevel

import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.Quasiminimizer.SuperlevelCalibration
import PaperLib.Geometry.MeasureTheory.RectifiableBoundary
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.Calculus.FDeriv.LevelSet
import TauCeti.Analysis.Calculus.Sard.VanishingDerivative

/-!
# Kulikov Hyperbolic Superlevel Monotonicity on Weighted Bergman Spaces

Establishes Aleksei Kulikov's differential/monotonicity estimate for hyperbolic areas of
superlevel sets of weighted Bergman functions (*Ann. of Math.* (2) **196** (2022), no. 2,
799–808), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) for all exponents $0 < p < \infty$ and all weights $\beta > -1$.

## Main declarations

* `Complex.kulikov_superlevel_area_mono`: hyperbolic superlevel monotonicity showing that
  `t ↦ t * (diskHypArea {z ∈ ball 0 1 | t < u z} + 4 * π) ^ (β + 2)` is non-increasing on `(0, T)`
  for `u(z) = ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)`, proved via coarea, Sard's theorem,
  Cauchy–Schwarz, the Poincaré disc hyperbolic isoperimetric inequality, and the regular superlevel
  Gauss–Green identity.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate ENNReal Gradient InnerProductSpace NNReal Real RealInnerProductSpace

namespace Complex

open PaperLib.Geometry.MeasureTheory

/-! ### 1. Coarea, Isoperimetric–Gauss–Green Inequality, and Superlevel Monotonicity -/

section SuperlevelMonotonicity

private def hypAreaDensity (z : ℂ) : ℝ≥0∞ :=
  (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (4 / (1 - ‖w‖ ^ 2) ^ 2)) z

private def hypAreaMeasure : Measure ℂ :=
  volume.withDensity hypAreaDensity

private lemma measurable_hypAreaDensity : Measurable hypAreaDensity := by
  have hm : Measurable (fun w : ℂ ↦ ENNReal.ofReal (4 / (1 - ‖w‖ ^ 2) ^ 2)) :=
    (measurable_const.div
      ((measurable_const.sub (continuous_norm.measurable.pow_const 2)).pow_const 2)).ennreal_ofReal
  exact hm.indicator isOpen_ball.measurableSet

private lemma hypAreaMeasure_apply_eq_of_isCompact_subset {K s : Set ℂ} (hK : IsCompact K)
    (hKB : K ⊆ ball (0 : ℂ) 1) (hs : MeasurableSet s) (hsK : s ⊆ K) :
    hypAreaMeasure s = ENNReal.ofReal (HyperbolicGeometry.diskHypArea s) ∧
      hypAreaMeasure s < ∞ := by
  have hsB : s ⊆ ball (0 : ℂ) 1 := hsK.trans hKB
  have hinter : s ∩ (HyperbolicGeometry.diskOpen : Set ℂ) = s := by
    rw [HyperbolicGeometry.diskOpen_def]
    exact inter_eq_left.mpr hsB
  have hcont : ContinuousOn (fun z : ℂ ↦ 4 / (1 - ‖z‖ ^ 2) ^ 2) K := by
    refine continuousOn_const.div
      ((continuous_const.sub (continuous_norm.pow 2)).pow 2).continuousOn fun z hz ↦ ?_
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by
      nlinarith [mem_ball_zero_iff.mp (hKB hz), norm_nonneg z]
    exact pow_ne_zero 2 h1z.ne'
  have hint : IntegrableOn (fun z : ℂ ↦ 4 / (1 - ‖z‖ ^ 2) ^ 2) s volume :=
    (hcont.integrableOn_compact hK).mono_set hsK
  have hnn : 0 ≤ᵐ[volume.restrict s] fun z : ℂ ↦ 4 / (1 - ‖z‖ ^ 2) ^ 2 :=
    ae_of_all _ fun _ ↦ by positivity
  have heq : hypAreaMeasure s = ENNReal.ofReal (HyperbolicGeometry.diskHypArea s) := by
    rw [hypAreaMeasure, withDensity_apply _ hs, HyperbolicGeometry.diskHypArea_def, hinter,
      ofReal_integral_eq_lintegral_ofReal hint hnn]
    refine setLIntegral_congr_fun hs fun z hz ↦ ?_
    simp [hypAreaDensity, indicator_of_mem (hsB hz)]
  exact ⟨heq, heq ▸ ENNReal.ofReal_lt_top⟩

private lemma diskHypArea_pos_of_isOpen_nonempty_subset {U : Set ℂ} (hU : IsOpen U)
    (hUne : U.Nonempty) (hUB : U ⊆ ball (0 : ℂ) 1) (hK : IsCompact (closure U))
    (hKB : closure U ⊆ ball (0 : ℂ) 1) :
    0 < HyperbolicGeometry.diskHypArea U := by
  obtain ⟨z, hz⟩ := hUne
  obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hU z hz
  have hinter : U ∩ (HyperbolicGeometry.diskOpen : Set ℂ) = U := by
    rw [HyperbolicGeometry.diskOpen_def]
    exact inter_eq_left.mpr hUB
  have hcont : ContinuousOn (fun w : ℂ ↦ 4 / (1 - ‖w‖ ^ 2) ^ 2) (closure U) := by
    refine continuousOn_const.div
      ((continuous_const.sub (continuous_norm.pow 2)).pow 2).continuousOn fun w hw ↦ ?_
    have h1w : 0 < 1 - ‖w‖ ^ 2 := by
      nlinarith [mem_ball_zero_iff.mp (hKB hw), norm_nonneg w]
    exact pow_ne_zero 2 h1w.ne'
  have hint : IntegrableOn (fun w : ℂ ↦ 4 / (1 - ‖w‖ ^ 2) ^ 2) U volume :=
    (hcont.integrableOn_compact hK).mono_set subset_closure
  have hball_int : IntegrableOn (fun _ : ℂ ↦ (4 : ℝ)) (ball z r) volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hle : ∫ _ in ball z r, (4 : ℝ) ≤ ∫ w in U, 4 / (1 - ‖w‖ ^ 2) ^ 2 := by
    have hmono1 : ∫ _ in ball z r, (4 : ℝ) ≤ ∫ w in ball z r, 4 / (1 - ‖w‖ ^ 2) ^ 2 := by
      refine setIntegral_mono_on hball_int (hint.mono_set hrU) measurableSet_ball fun w hw ↦ ?_
      have hwB : w ∈ ball (0 : ℂ) 1 := hUB (hrU hw)
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hwB
      have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      have hsq_le : (1 - ‖w‖ ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖w‖]
      rw [le_div_iff₀ (pow_pos h1w 2)]
      nlinarith
    have hmono2 : ∫ w in ball z r, 4 / (1 - ‖w‖ ^ 2) ^ 2 ≤ ∫ w in U, 4 / (1 - ‖w‖ ^ 2) ^ 2 :=
      setIntegral_mono_set hint (ae_of_all _ fun _ ↦ by positivity) hrU.eventuallySubset
    exact hmono1.trans hmono2
  have h4pos : 0 < ∫ _ in ball z r, (4 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul]
    have hvp : 0 < volume.real (ball z r) :=
      ENNReal.toReal_pos (measure_ball_pos volume z hr0).ne' measure_ball_lt_top.ne
    positivity
  rw [HyperbolicGeometry.diskHypArea_def, hinter]
  exact h4pos.trans_le hle

private lemma diskHypArea_sdiff_eq_of_isCompact_subset {K s t : Set ℂ} (hK : IsCompact K)
    (hKB : K ⊆ ball (0 : ℂ) 1) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hsK : s ⊆ K) (hts : t ⊆ s) :
    HyperbolicGeometry.diskHypArea (s \ t) =
      HyperbolicGeometry.diskHypArea s - HyperbolicGeometry.diskHypArea t := by
  have hst :=
    hypAreaMeasure_apply_eq_of_isCompact_subset hK hKB (hs.diff ht) (Set.sdiff_subset.trans hsK)
  have hs' := hypAreaMeasure_apply_eq_of_isCompact_subset hK hKB hs hsK
  have ht' := hypAreaMeasure_apply_eq_of_isCompact_subset hK hKB ht (hts.trans hsK)
  have hsum : hypAreaMeasure s = hypAreaMeasure (s \ t) + hypAreaMeasure t := by
    calc hypAreaMeasure s
        = hypAreaMeasure ((s \ t) ∪ t) := by rw [Set.sdiff_union_of_subset hts]
      _ = hypAreaMeasure (s \ t) + hypAreaMeasure t :=
          measure_union disjoint_sdiff_self_left ht
  rw [hs'.1, hst.1, ht'.1] at hsum
  have hnn1 : 0 ≤ HyperbolicGeometry.diskHypArea (s \ t) :=
    HyperbolicGeometry.diskHypArea_nonneg _
  have hnn2 : 0 ≤ HyperbolicGeometry.diskHypArea t :=
    HyperbolicGeometry.diskHypArea_nonneg _
  rw [← ENNReal.ofReal_add hnn1 hnn2] at hsum
  have hadd := (ENNReal.ofReal_eq_ofReal_iff (HyperbolicGeometry.diskHypArea_nonneg _)
    (add_nonneg hnn1 hnn2)).mp hsum
  linarith

private lemma lipschitzWith_of_contDiff_hasCompactSupport {u : ℂ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u) :
    ∃ K : ℝ≥0, LipschitzWith K u := by
  have hfc : Continuous (fun z : ℂ ↦ ‖fderiv ℝ u z‖) :=
    (hu.continuous_fderiv (by simp)).norm
  rcases eq_empty_or_nonempty (tsupport u) with hempty | hne
  · refine ⟨0, lipschitzWith_of_nnNorm_fderiv_le (hu.differentiable (by simp)) fun z ↦ ?_⟩
    have hz : z ∉ tsupport u := by rw [hempty]; exact notMem_empty z
    simp [fderiv_of_notMem_tsupport ℝ hz]
  · obtain ⟨C, hC⟩ := hc.isCompact.exists_bound_of_continuousOn hfc.continuousOn
    obtain ⟨w₀, hw₀⟩ := hne
    have hCnn : 0 ≤ C := (norm_nonneg _).trans (hC w₀ hw₀)
    refine ⟨C.toNNReal, lipschitzWith_of_nnNorm_fderiv_le (hu.differentiable (by simp)) fun z ↦ ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hCnn]
    by_cases hz : z ∈ tsupport u
    · simpa using hC z hz
    · simpa [fderiv_of_notMem_tsupport ℝ hz] using hCnn

private lemma map_variationMeasure_eq_withDensity_of_contDiff {u : ℂ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u) :
    Measure.map ((↑) : (⊤ : Opens ℂ) → ℂ) (TauCeti.variationMeasure volume ⊤ u) =
      volume.withDensity (fun z ↦ ‖fderiv ℝ u z‖ₑ) := by
  obtain ⟨K, hK⟩ := lipschitzWith_of_contDiff_hasCompactSupport hu hc
  have hloc : MeasureTheory.LocallyIntegrableOn u (⊤ : Opens ℂ) volume :=
    hu.continuous.locallyIntegrable.locallyIntegrableOn _
  have hfin : ∀ C, IsCompact C → C ⊆ ((⊤ : Opens ℂ) : Set ℂ) →
      ∃ U : Opens ℂ, C ⊆ (U : Set ℂ) ∧ TauCeti.totalVariationOn volume U u ≠ ∞ :=
    fun _ _ _ ↦ ⟨⊤, subset_univ _, (hc.totalVariationOn_lt_top hK).ne⟩
  let νℂ : Measure ℂ := volume.withDensity (fun z ↦ ‖fderiv ℝ u z‖ₑ)
  have hν_lt_top : νℂ univ < ∞ := by
    calc νℂ univ = ∫⁻ z, ‖fderiv ℝ u z‖ₑ := by simp [νℂ]
      _ ≤ ∫⁻ z, (tsupport u).indicator (fun _ ↦ (K : ℝ≥0∞)) z := by
          refine lintegral_mono fun z ↦ ?_
          by_cases hz : z ∈ tsupport u
          · rw [indicator_of_mem hz, eNorm_eq_nnNorm, ENNReal.coe_le_coe]
            exact norm_fderiv_le_of_lipschitz (𝕜 := ℝ) hK
          · simp [fderiv_of_notMem_tsupport ℝ hz, hz]
      _ < ∞ := by
          rw [lintegral_indicator_const (isClosed_tsupport u).measurableSet]
          exact ENNReal.mul_lt_top ENNReal.coe_lt_top hc.isCompact.measure_lt_top
  have : IsFiniteMeasure νℂ := ⟨hν_lt_top⟩
  have : Measure.OuterRegular νℂ := inferInstance
  have hemb : IsOpenEmbedding ((↑) : (⊤ : Opens ℂ) → ℂ) := isOpen_univ.isOpenEmbedding_subtypeVal
  let ν : Measure (⊤ : Opens ℂ) := νℂ.comap ((↑) : (⊤ : Opens ℂ) → ℂ)
  have : ν.OuterRegular := Measure.OuterRegular.comap' νℂ hemb.continuous hemb.measurableEmbedding
  have hvar : ν = TauCeti.variationMeasure volume ⊤ u := by
    refine TauCeti.eq_variationMeasure hloc hfin fun U _ ↦ ?_
    rw [hemb.measurableEmbedding.comap_apply]
    have himg : ((↑) : (⊤ : Opens ℂ) → ℂ) '' ((↑) ⁻¹' (U : Set ℂ)) = (U : Set ℂ) := by
      ext z; simp
    have hlocU : LocallyLipschitzOn (U : Set ℂ) u := hK.locallyLipschitz.locallyLipschitzOn
    dsimp only [νℂ]
    rw [himg, withDensity_apply _ U.isOpen.measurableSet,
      hlocU.totalVariationOn_eq_setLIntegral_enorm_fderiv]
  rw [← hvar, hemb.measurableEmbedding.map_comap]
  have hrng : range ((↑) : (⊤ : Opens ℂ) → ℂ) = univ := by ext z; simp
  rw [hrng, Measure.restrict_univ]

private lemma cauchy_schwarz_inv_weight {ν : Measure ℂ} {A B : ℂ → ℝ}
    (hAnn : ∀ᵐ z ∂ν, 0 ≤ A z) (hBpos : ∀ᵐ z ∂ν, 0 < B z)
    (hAi : Integrable A ν) (hBi : Integrable B ν)
    (hQi : Integrable (fun z ↦ A z ^ 2 / B z) ν) :
    (∫ z, A z ∂ν) ^ 2 ≤ (∫ z, A z ^ 2 / B z ∂ν) * (∫ z, B z ∂ν) := by
  set L : ℝ := ∫ z, A z ∂ν
  set P : ℝ := ∫ z, A z ^ 2 / B z ∂ν
  set Q : ℝ := ∫ z, B z ∂ν
  have hLnn : 0 ≤ L := integral_nonneg_of_ae hAnn
  have hPnn : 0 ≤ P := integral_nonneg_of_ae (hBpos.mono fun z hz ↦ div_nonneg (sq_nonneg _) hz.le)
  have hQnn : 0 ≤ Q := integral_nonneg_of_ae (hBpos.mono fun z hz ↦ hz.le)
  have h_amgm : ∀ s : ℝ, 0 < s → 2 * L ≤ s * P + s⁻¹ * Q := fun s hs ↦ by
    have hpt : ∀ᵐ z ∂ν, 2 * A z ≤ s * (A z ^ 2 / B z) + s⁻¹ * B z := by
      filter_upwards [hBpos] with z hz
      have hsq : 0 ≤ (s * A z - B z) ^ 2 := sq_nonneg _
      have hmul : 2 * A z * (s * B z) ≤ (s * (A z ^ 2 / B z) + s⁻¹ * B z) * (s * B z) := by
        calc 2 * A z * (s * B z) = 2 * (s * A z) * B z := by ring
          _ ≤ (s * A z) ^ 2 + B z ^ 2 := by linarith
          _ = (s * (A z ^ 2 / B z) + s⁻¹ * B z) * (s * B z) := by
              field_simp [hs.ne', hz.ne']
      exact le_of_mul_le_mul_right hmul (mul_pos hs hz)
    have hle := integral_mono_ae (hAi.const_mul 2) ((hQi.const_mul s).add (hBi.const_mul s⁻¹)) hpt
    simp only [Pi.add_apply] at hle
    rw [integral_const_mul, integral_add (hQi.const_mul s) (hBi.const_mul s⁻¹),
      integral_const_mul, integral_const_mul] at hle
    exact hle
  rcases eq_or_lt_of_le hLnn with hL0 | hLpos
  · rw [← hL0, zero_pow two_ne_zero]; exact mul_nonneg hPnn hQnn
  · rcases eq_or_lt_of_le hPnn with hP0 | hPpos
    · exfalso
      have hbad := h_amgm ((Q + 1) / L) (div_pos (by linarith) hLpos)
      rw [← hP0, mul_zero, zero_add, inv_div] at hbad
      have hlt : L / (Q + 1) * Q < L := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    · rcases eq_or_lt_of_le hQnn with hQ0 | hQpos
      · exfalso
        have hbad := h_amgm (L / P) (div_pos hLpos hPpos)
        rw [← hQ0, mul_zero, add_zero, div_mul_cancel₀ _ hPpos.ne'] at hbad
        linarith
      · set s : ℝ := Real.sqrt (Q / P)
        have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hQpos hPpos)
        have hs_sq : s ^ 2 = Q / P := Real.sq_sqrt (div_nonneg hQnn hPnn)
        have h2L := h_amgm s hs
        have hsum : s * P + s⁻¹ * Q = 2 * (s * P) := by
          have hs_eq : s⁻¹ * Q = s * P := by
            rw [inv_mul_eq_div, div_eq_iff hs.ne']
            calc Q = (Q / P) * P := (div_mul_cancel₀ _ hPpos.ne').symm
              _ = s ^ 2 * P := by rw [hs_sq]
              _ = (s * P) * s := by ring
          linarith
        rw [hsum] at h2L
        have hL_le : L ≤ s * P := by linarith
        have hsq := pow_le_pow_left₀ hLnn hL_le 2
        refine hsq.trans_eq ?_
        rw [mul_pow, hs_sq]
        field_simp [hPpos.ne']

private lemma integrable_restrict_of_continuousOn_compact {s : Set ℂ} {μ : Measure ℂ}
    [IsFiniteMeasure (μ.restrict s)] (hs_mble : MeasurableSet s) (hs_comp : IsCompact s)
    {F : ℂ → ℝ} (hF_mble : Measurable F) (hF_cont : ContinuousOn F s) :
    Integrable F (μ.restrict s) := by
  rcases eq_empty_or_nonempty s with rfl | hne
  · simp [integrable_zero_measure]
  · obtain ⟨C, hC⟩ := hs_comp.exists_bound_of_continuousOn hF_cont
    exact Integrable.of_bound hF_mble.aestronglyMeasurable C
      (ae_restrict_of_forall_mem hs_mble hC)

private lemma regular_level_reducedBoundary_and_isop {u_cut : ℂ → ℝ}
    (hcd : ContDiff ℝ (⊤ : ℕ∞) u_cut) (hhc : HasCompactSupport u_cut)
    (hsupp : tsupport u_cut ⊆ ball (0 : ℂ) 1) {t : ℝ} (ht0 : 0 < t)
    (hreg : ∀ z, u_cut z = t → fderiv ℝ u_cut z ≠ 0) :
    HasLocallyFinitePerimeterOn volume ⊤ {z | t < u_cut z} ∧
      TauCeti.reducedBoundary volume ⊤ {z | t < u_cut z} = {z | u_cut z = t} ∧
      ENNReal.ofReal (4 * π * HyperbolicGeometry.diskHypArea {z | t < u_cut z} +
        HyperbolicGeometry.diskHypArea {z | t < u_cut z} ^ 2) ≤
        HyperbolicGeometry.diskHypPerimeter {z | t < u_cut z} ^ 2 := by
  let v_t : ℂ → ℝ := fun z ↦ (2 / t) * (u_cut z - t)
  have hv_cd : ContDiff ℝ 2 v_t :=
    contDiff_const.mul ((hcd.of_le (by simp)).sub contDiff_const)
  have hv_comp : IsCompact {z | -1 ≤ v_t z} := by
    refine IsCompact.of_isClosed_subset hhc.isCompact
      (isClosed_le continuous_const hv_cd.continuous) fun z hz ↦ ?_
    by_contra hnts
    have h0 : u_cut z = 0 := image_eq_zero_of_notMem_tsupport hnts
    have hv2 : v_t z = -2 := by simp [v_t, h0, div_mul_cancel₀ _ ht0.ne']
    rw [mem_ofPred_eq, hv2] at hz
    linarith
  have hv_reg : ∀ z, v_t z = 0 → fderiv ℝ v_t z ≠ 0 := fun z hz ↦ by
    have huz : u_cut z = t := by
      rcases mul_eq_zero.mp (hz : (2 / t) * (u_cut z - t) = 0) with hc0 | hs0
      · exfalso; exact (div_pos zero_lt_two ht0).ne' hc0
      · linarith
    have hfd_eq : fderiv ℝ v_t z = (2 / t) • fderiv ℝ u_cut z := by
      have hu_at : HasFDerivAt u_cut (fderiv ℝ u_cut z) z :=
        (hcd.differentiable (by simp) z).hasFDerivAt
      exact (((hu_at.sub (hasFDerivAt_const t z)).const_mul (2 / t))).fderiv.trans (by simp)
    rw [hfd_eq]
    exact smul_ne_zero (div_pos zero_lt_two ht0).ne' (hreg z huz)
  have hset_eq : {z | 0 < v_t z} = {z | t < u_cut z} := by
    ext z
    simp only [mem_ofPred_eq, v_t, mul_pos_iff_of_pos_left (div_pos zero_lt_two ht0), sub_pos]
  have hsub_tsupp : closure {z | t < u_cut z} ⊆ tsupport u_cut := by
    refine closure_minimal (fun z hz ↦ subset_tsupport u_cut ?_) isClosed_closure
    change u_cut z ≠ 0; linarith [show t < u_cut z from hz]
  have hsub_disk : closure {z | 0 < v_t z} ⊆ (HyperbolicGeometry.diskOpen : Set ℂ) := by
    rw [hset_eq, HyperbolicGeometry.diskOpen_def]
    exact hsub_tsupp.trans hsupp
  have hisop :=
    HyperbolicGeometry.diskHypIsoperimetric_of_contDiff_two hv_cd hv_comp hv_reg hsub_disk
  rw [hset_eq] at hisop
  have hlfp : HasLocallyFinitePerimeterOn volume ⊤ {z | t < u_cut z} := by
    rw [← hset_eq]
    exact (TauCeti.isC2BoundedDomain_setOf_pos hv_cd hv_comp hv_reg).2.2.1
  have hfr_eq : frontier {z | t < u_cut z} = {z | u_cut z = t} :=
    hcd.continuous.frontier_setOf_lt_eq_of_fderiv_ne_zero hreg
  have hred_top : TauCeti.reducedBoundary volume ⊤ {z | t < u_cut z} = {z | u_cut z = t} := by
    refine Subset.antisymm (TauCeti.reducedBoundary_subset_frontier.trans hfr_eq.subset)
      fun z hz ↦ ?_
    rw [← hset_eq]
    have hz_fr : z ∈ frontier {w | 0 < v_t w} := by rwa [hset_eq, hfr_eq]
    exact (TauCeti.outerNormal_setOf_pos (by simp) hv_cd hv_comp hv_reg hz_fr).1
  exact ⟨hlfp, hred_top, hisop⟩

private lemma regular_level_coarea_integrand_lower_bound {β δ : ℝ} (hβ : -1 < β)
    {u_cut : ℂ → ℝ} (hcd : ContDiff ℝ (⊤ : ℕ∞) u_cut) (hhc : HasCompactSupport u_cut)
    (hsupp : tsupport u_cut ⊆ ball (0 : ℂ) 1)
    (hgg : ∀ t : ℝ, δ ≤ t → (∀ z, u_cut z = t → fderiv ℝ u_cut z ≠ 0) →
      ∫ z in {w | u_cut w = t}, ‖∇ u_cut z‖ ∂μHE[1] =
        (β + 2) * t * HyperbolicGeometry.diskHypArea {w | t < u_cut w})
    {t : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t)
    (hApos : 0 < HyperbolicGeometry.diskHypArea {w | t < u_cut w})
    (hreg : ∀ z, u_cut z = t → fderiv ℝ u_cut z ≠ 0) :
    ENNReal.ofReal ((HyperbolicGeometry.diskHypArea {w | t < u_cut w} + 4 * π) / ((β + 2) * t)) ≤
      ∫⁻ z in {w | u_cut w = t},
        ENNReal.ofReal (4 / ((1 - ‖z‖ ^ 2) ^ 2 * ‖∇ u_cut z‖)) ∂μHE[1] := by
  have hβ2 : 0 < β + 2 := by linarith
  have ht0 : 0 < t := hδ.trans_le hδt
  obtain ⟨hlfp, hred_top, hisop⟩ :=
    regular_level_reducedBoundary_and_isop hcd hhc hsupp ht0 hreg
  have hlev_sub_tsupp : {w | u_cut w = t} ⊆ tsupport u_cut := fun z hz ↦
    subset_tsupport u_cut (by change u_cut z ≠ 0; linarith [show u_cut z = t from hz])
  have hred_disk : TauCeti.reducedBoundary volume HyperbolicGeometry.diskOpen {z | t < u_cut z} =
      {z | u_cut z = t} := by
    rw [HasLocallyFinitePerimeterOn.reducedBoundary_eq_inter_of_le hlfp le_top,
      hred_top, HyperbolicGeometry.diskOpen_def]
    exact inter_eq_left.mpr (hlev_sub_tsupp.trans hsupp)
  let ν : Measure ℂ := μHE[1].restrict {w | u_cut w = t}
  have hν_fin : ν univ < ∞ := by
    have hlt := TauCeti.euclideanHausdorffMeasure_reducedBoundary_inter_lt_top
      (Ω := ⊤) {z | t < u_cut z} hhc.isCompact (fun _ _ ↦ trivial)
    rw [Complex.finrank_real_complex, show (2 : ℕ) - 1 = 1 from rfl, hred_top] at hlt
    have hinter : {w | u_cut w = t} ∩ tsupport u_cut = {w | u_cut w = t} :=
      inter_eq_left.mpr hlev_sub_tsupp
    rw [hinter] at hlt
    simpa [ν] using hlt
  have : IsFiniteMeasure ν := ⟨hν_fin⟩
  have hper_eq : HyperbolicGeometry.diskHypPerimeter {z | t < u_cut z} =
      ∫⁻ z, ENNReal.ofReal (2 / (1 - ‖z‖ ^ 2)) ∂ν := by
    rw [HyperbolicGeometry.diskHypPerimeter_def,
      weightedPerimeter_of_hasLocallyFinitePerimeterOn
        (HasLocallyFinitePerimeterOn.mono_opens hlfp le_top),
      Complex.finrank_real_complex, show (2 : ℕ) - 1 = 1 from rfl, hred_disk]
  let A : ℂ → ℝ := fun z ↦ 2 / (1 - ‖z‖ ^ 2)
  let B : ℂ → ℝ := fun z ↦ ‖∇ u_cut z‖
  have hlev_meas : MeasurableSet {w | u_cut w = t} :=
    (isClosed_eq hcd.continuous continuous_const).measurableSet
  have hlev_comp : IsCompact {w | u_cut w = t} :=
    IsCompact.of_isClosed_subset hhc.isCompact (isClosed_eq hcd.continuous continuous_const)
      hlev_sub_tsupp
  have hA_mble : Measurable A :=
    measurable_const.div (measurable_const.sub (continuous_norm.measurable.pow_const 2))
  have hB_mble : Measurable B :=
    (hcd.continuous_gradient (by simp)).norm.measurable
  have hA_cont : ContinuousOn A {w | u_cut w = t} := by
    refine continuousOn_const.div (continuous_const.sub (continuous_norm.pow 2)).continuousOn
      fun z hz ↦ ?_
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by
      nlinarith [mem_ball_zero_iff.mp (hsupp (hlev_sub_tsupp hz)), norm_nonneg z]
    exact h1z.ne'
  have hB_cont : ContinuousOn B {w | u_cut w = t} :=
    (hcd.continuous_gradient (by simp)).norm.continuousOn
  have hB_pos_on : ∀ z ∈ {w | u_cut w = t}, 0 < B z := fun z hz ↦
    norm_pos_iff.mpr (TauCeti.gradient_eq_zero_iff.not.mpr (hreg z hz))
  have hAi : Integrable A ν :=
    integrable_restrict_of_continuousOn_compact hlev_meas hlev_comp hA_mble hA_cont
  have hBi : Integrable B ν :=
    integrable_restrict_of_continuousOn_compact hlev_meas hlev_comp hB_mble hB_cont
  have hQi : Integrable (fun z ↦ A z ^ 2 / B z) ν :=
    integrable_restrict_of_continuousOn_compact hlev_meas hlev_comp
      ((hA_mble.pow_const 2).div hB_mble)
      ((hA_cont.pow 2).div hB_cont fun z hz ↦ (hB_pos_on z hz).ne')
  have hAnn : ∀ᵐ z ∂ν, 0 ≤ A z := by
    refine ae_restrict_of_forall_mem hlev_meas fun z hz ↦ ?_
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by
      nlinarith [mem_ball_zero_iff.mp (hsupp (hlev_sub_tsupp hz)), norm_nonneg z]
    exact div_nonneg zero_le_two h1z.le
  have hBpos : ∀ᵐ z ∂ν, 0 < B z := ae_restrict_of_forall_mem hlev_meas hB_pos_on
  have hcs := cauchy_schwarz_inv_weight hAnn hBpos hAi hBi hQi
  have hL_eq : HyperbolicGeometry.diskHypPerimeter {z | t < u_cut z} =
      ENNReal.ofReal (∫ z, A z ∂ν) := by
    rw [hper_eq, ofReal_integral_eq_lintegral_ofReal hAi hAnn]
  have hL_sq_le : 4 * π * HyperbolicGeometry.diskHypArea {w | t < u_cut w} +
      HyperbolicGeometry.diskHypArea {w | t < u_cut w} ^ 2 ≤ (∫ z, A z ∂ν) ^ 2 := by
    rw [hL_eq, ← ENNReal.ofReal_pow (integral_nonneg_of_ae hAnn)] at hisop
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hisop
  have hQ_eq : ∫ z, B z ∂ν =
      (β + 2) * t * HyperbolicGeometry.diskHypArea {w | t < u_cut w} :=
    hgg t hδt hreg
  have hP_eq : ∫ z, A z ^ 2 / B z ∂ν =
      ∫ z, 4 / ((1 - ‖z‖ ^ 2) ^ 2 * ‖∇ u_cut z‖) ∂ν := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only [A, B]
    rw [div_pow, div_div, show (2 : ℝ) ^ 2 = 4 by norm_num]
  rw [hQ_eq, hP_eq] at hcs
  have hmul_le : HyperbolicGeometry.diskHypArea {w | t < u_cut w} *
      (HyperbolicGeometry.diskHypArea {w | t < u_cut w} + 4 * π) ≤
      HyperbolicGeometry.diskHypArea {w | t < u_cut w} *
        ((∫ z, 4 / ((1 - ‖z‖ ^ 2) ^ 2 * ‖∇ u_cut z‖) ∂ν) * ((β + 2) * t)) := by
    linarith [hL_sq_le, hcs]
  have hdiv_le : (HyperbolicGeometry.diskHypArea {w | t < u_cut w} + 4 * π) / ((β + 2) * t) ≤
      ∫ z, 4 / ((1 - ‖z‖ ^ 2) ^ 2 * ‖∇ u_cut z‖) ∂ν := by
    rw [div_le_iff₀ (mul_pos hβ2 ht0)]
    exact le_of_mul_le_mul_left hmul_le hApos
  have hPnn : 0 ≤ᵐ[ν] fun z : ℂ ↦ 4 / ((1 - ‖z‖ ^ 2) ^ 2 * ‖∇ u_cut z‖) :=
    ae_of_all _ fun _ ↦ by positivity
  have hP_int : Integrable (fun z : ℂ ↦ 4 / ((1 - ‖z‖ ^ 2) ^ 2 * ‖∇ u_cut z‖)) ν := by
    refine hQi.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [A, B]
    rw [div_pow, div_div, show (2 : ℝ) ^ 2 = 4 by norm_num]
  rw [← ofReal_integral_eq_lintegral_ofReal hP_int hPnn]
  exact ENNReal.ofReal_le_ofReal hdiv_le

private lemma integral_log_ratio_le_diskHypArea_sub {p β δ : ℝ} (hp : 0 < p) (hβ : -1 < β)
    (hδ : 0 < δ) {f : ℂ → ℂ} (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_lp : MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure β))
    {u_cut : ℂ → ℝ} (hcd : ContDiff ℝ (⊤ : ℕ∞) u_cut) (hhc : HasCompactSupport u_cut)
    (hsupp : tsupport u_cut ⊆ ball (0 : ℂ) 1)
    (hlevel_eq : ∀ t : ℝ, δ ≤ t → {z | t < u_cut z} =
      {z ∈ ball (0 : ℂ) 1 |
        t < (ball (0 : ℂ) 1).indicator (fun w ↦ ‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (β + 2)) z})
    (hgg : ∀ t : ℝ, δ ≤ t → (∀ z, u_cut z = t → fderiv ℝ u_cut z ≠ 0) →
      ∫ z in {w | u_cut w = t}, ‖∇ u_cut z‖ ∂μHE[1] =
        (β + 2) * t * HyperbolicGeometry.diskHypArea {w | t < u_cut w})
    {s r : ℝ} (hδs : δ ≤ s) (hsr : s < r)
    (hrT : ∃ z₀ ∈ ball (0 : ℂ) 1, r < ‖f z₀‖ ^ p * (1 - ‖z₀‖ ^ 2) ^ (β + 2)) :
    (HyperbolicGeometry.diskHypArea {w | r < u_cut w} + 4 * π) / (β + 2) * Real.log (r / s) ≤
      HyperbolicGeometry.diskHypArea {w | s < u_cut w} -
        HyperbolicGeometry.diskHypArea {w | r < u_cut w} := by
  let _ := hp; let _ := hf_holo; let _ := hf_lp
  have hβ2 : 0 < β + 2 := by linarith
  have hs0 : 0 < s := hδ.trans_le hδs
  have hr0 : 0 < r := hs0.trans hsr
  let S : Set ℂ := {z : ℂ | s < u_cut z ∧ u_cut z ≤ r ∧ ∇ u_cut z ≠ 0}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt (continuous_const (y := s)) hcd.continuous).measurableSet.inter
      ((isClosed_le hcd.continuous (continuous_const (y := r))).measurableSet.inter
        ((hcd.continuous_gradient (by simp)).measurable (measurableSet_singleton (0 : ℂ)).compl))
  let G : ℂ → ℝ≥0∞ :=
    S.indicator fun z ↦ ENNReal.ofReal (4 / ((1 - ‖z‖ ^ 2) ^ 2 * ‖∇ u_cut z‖))
  have hG_mble : Measurable G :=
    ((measurable_const.div (((measurable_const.sub (continuous_norm.measurable.pow_const
      2)).pow_const 2).mul
      (hcd.continuous_gradient (by simp)).norm.measurable)).ennreal_ofReal).indicator hS_meas
  have hmul_pt : ∀ z : ℂ, G z * ‖fderiv ℝ u_cut z‖ₑ =
      S.indicator (fun w ↦ ENNReal.ofReal (4 / (1 - ‖w‖ ^ 2) ^ 2)) z := fun z ↦ by
    by_cases hzS : z ∈ S
    · dsimp only [G]
      rw [indicator_of_mem hzS, indicator_of_mem hzS]
      have hz_ts : z ∈ tsupport u_cut := subset_tsupport u_cut (by
        change u_cut z ≠ 0; linarith [hzS.1])
      have h1z : 0 < 1 - ‖z‖ ^ 2 := by
        nlinarith [mem_ball_zero_iff.mp (hsupp hz_ts), norm_nonneg z]
      have hgz_pos : 0 < ‖∇ u_cut z‖ := norm_pos_iff.mpr hzS.2.2
      have hen : ‖fderiv ℝ u_cut z‖ₑ = ENNReal.ofReal ‖∇ u_cut z‖ := by
        rw [← ofReal_norm, TauCeti.norm_gradient_eq_norm_fderiv]
      rw [hen, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [hgz_pos.ne']
    · dsimp only [G]
      rw [indicator_of_notMem hzS, indicator_of_notMem hzS, zero_mul]
  let A_sr : Set ℂ := {w | s < u_cut w} \ {w | r < u_cut w}
  have hS_sub : S ⊆ A_sr := fun z ⟨hsz, hzr, _⟩ ↦ ⟨hsz, not_lt.mpr hzr⟩
  have hA_sr_sub : A_sr ⊆ tsupport u_cut := fun z ⟨hsz, _⟩ ↦
    subset_tsupport u_cut (by change u_cut z ≠ 0; linarith [show s < u_cut z from hsz])
  have h_top_bound : ∫⁻ z, G z * ‖fderiv ℝ u_cut z‖ₑ ≤
      ENNReal.ofReal (HyperbolicGeometry.diskHypArea {w | s < u_cut w} -
        HyperbolicGeometry.diskHypArea {w | r < u_cut w}) := by
    have hs_meas : MeasurableSet {w | s < u_cut w} :=
      (isOpen_lt continuous_const hcd.continuous).measurableSet
    have hr_meas : MeasurableSet {w | r < u_cut w} :=
      (isOpen_lt continuous_const hcd.continuous).measurableSet
    have hs_sub : {w | s < u_cut w} ⊆ tsupport u_cut := fun z hz ↦
      subset_tsupport u_cut (by change u_cut z ≠ 0; linarith [show s < u_cut z from hz])
    have hrs_sub : {w | r < u_cut w} ⊆ {w | s < u_cut w} := fun z hz ↦ hsr.trans hz
    have hdiff_eq := diskHypArea_sdiff_eq_of_isCompact_subset hhc.isCompact hsupp hs_meas hr_meas
      hs_sub hrs_sub
    have hhyp_eq := hypAreaMeasure_apply_eq_of_isCompact_subset hhc.isCompact hsupp
      (hs_meas.diff hr_meas) hA_sr_sub
    rw [← hdiff_eq, ← hhyp_eq.1, hypAreaMeasure, withDensity_apply _ (hs_meas.diff hr_meas),
      ← lintegral_indicator (hs_meas.diff hr_meas)]
    refine lintegral_mono fun z ↦ ?_
    rw [hmul_pt z]
    by_cases hzS : z ∈ S
    · have hzA : z ∈ A_sr := hS_sub hzS
      have hzB : z ∈ ball (0 : ℂ) 1 := hsupp (hA_sr_sub hzA)
      rw [indicator_of_mem hzS, indicator_of_mem hzA, hypAreaDensity, indicator_of_mem hzB]
    · rw [indicator_of_notMem hzS]; exact bot_le
  have hcoarea_eq : ∫⁻ z, G z * ‖fderiv ℝ u_cut z‖ₑ =
      ∫⁻ t, ∫⁻ z in TauCeti.reducedBoundary volume ⊤ {w | t < u_cut w}, G z ∂μHE[1] := by
    have h1 : ∫⁻ z, G z * ‖fderiv ℝ u_cut z‖ₑ =
        ∫⁻ z, G z ∂(volume.withDensity (fun z ↦ ‖fderiv ℝ u_cut z‖ₑ)) := by
      rw [lintegral_withDensity_eq_lintegral_mul _
        (hcd.continuous_fderiv (by simp)).eNorm.measurable hG_mble]
      exact lintegral_congr fun _ ↦ mul_comm _ _
    have hloc : MeasureTheory.LocallyIntegrableOn u_cut (⊤ : Opens ℂ) volume :=
      hcd.continuous.locallyIntegrable.locallyIntegrableOn _
    obtain ⟨K, hK⟩ := lipschitzWith_of_contDiff_hasCompactSupport hcd hhc
    have hfin : ∀ C, IsCompact C → C ⊆ ((⊤ : Opens ℂ) : Set ℂ) →
        ∃ U : Opens ℂ, C ⊆ (U : Set ℂ) ∧ TauCeti.totalVariationOn volume U u_cut ≠ ∞ :=
      fun _ _ _ ↦ ⟨⊤, subset_univ _, (hhc.totalVariationOn_lt_top hK).ne⟩
    have h2 : ∫⁻ z, G z ∂(volume.withDensity (fun z ↦ ‖fderiv ℝ u_cut z‖ₑ)) =
        ∫⁻ x : (⊤ : Opens ℂ), G x ∂TauCeti.variationMeasure volume ⊤ u_cut := by
      rw [← map_variationMeasure_eq_withDensity_of_contDiff hcd hhc,
        lintegral_map hG_mble continuous_subtype_val.measurable]
    have h3 := TauCeti.lintegral_variationMeasure_eq_lintegral_lintegral hloc hfin
      (hG_mble.comp continuous_subtype_val.measurable).aemeasurable
    refine h1.trans (h2.trans (h3.trans ?_))
    refine lintegral_congr fun t ↦ ?_
    dsimp only [Function.comp_def]
    rw [← lintegral_map hG_mble continuous_subtype_val.measurable,
      TauCeti.map_variationMeasure_eq_restrict_reducedBoundary ⊤ {w | t < u_cut w},
      Complex.finrank_real_complex, show (2 : ℕ) - 1 = 1 from rfl]
  have hSard : volume (u_cut '' {z : ℂ | fderiv ℝ u_cut z = 0}) = 0 :=
    ContDiff.addHaar_image_vanishingFDeriv_eq_zero volume (k := 2) hcd
      (by norm_cast) (by simp [Complex.finrank_real_complex])
  have hae_reg : ∀ᵐ t ∂volume.restrict (Ioo s r),
      t ∈ Ioo s r ∧ ∀ z, u_cut z = t → fderiv ℝ u_cut z ≠ 0 := by
    have h1 : ∀ᵐ t ∂volume.restrict (Ioo s r), t ∈ Ioo s r := ae_restrict_mem measurableSet_Ioo
    have h2 : ∀ᵐ t ∂volume.restrict (Ioo s r), t ∉ u_cut '' {z : ℂ | fderiv ℝ u_cut z = 0} :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hSard)
    filter_upwards [h1, h2] with t ht htN
    refine ⟨ht, fun z hz hfd ↦ htN ⟨z, hfd, hz⟩⟩
  have h_low_le :
      ∫⁻ t in Ioo s r, ENNReal.ofReal
          ((HyperbolicGeometry.diskHypArea {w | r < u_cut w} + 4 * π) / ((β + 2) * t)) ≤
        ∫⁻ t, ∫⁻ z in TauCeti.reducedBoundary volume ⊤ {w | t < u_cut w}, G z ∂μHE[1] := by
    refine (setLIntegral_mono_ae' measurableSet_Ioo
      ((ae_restrict_iff' measurableSet_Ioo).mp ?_)).trans (setLIntegral_le_lintegral _ _)
    filter_upwards [hae_reg] with t ⟨⟨hst, htr⟩, hreg⟩
    have hδt : δ ≤ t := hδs.trans hst.le
    have ht0 : 0 < t := hδ.trans_le hδt
    have hred_eq : TauCeti.reducedBoundary volume ⊤ {w | t < u_cut w} = {w | u_cut w = t} :=
      (regular_level_reducedBoundary_and_isop hcd hhc hsupp ht0 hreg).2.1
    have hAt_pos : 0 < HyperbolicGeometry.diskHypArea {w | t < u_cut w} := by
      obtain ⟨z₀, hz₀B, hz₀⟩ := hrT
      have hopen : IsOpen {w | t < u_cut w} := isOpen_lt continuous_const hcd.continuous
      have hz₀_mem : z₀ ∈ {w | t < u_cut w} := by
        rw [hlevel_eq t hδt]
        refine ⟨hz₀B, ?_⟩
        rw [indicator_of_mem hz₀B]
        exact htr.trans hz₀
      have hsub_ts : closure {w | t < u_cut w} ⊆ tsupport u_cut := by
        refine closure_minimal (fun z hz ↦ subset_tsupport u_cut ?_) isClosed_closure
        change u_cut z ≠ 0; linarith [show t < u_cut z from hz]
      exact diskHypArea_pos_of_isOpen_nonempty_subset hopen ⟨z₀, hz₀_mem⟩ (subset_closure.trans
        (hsub_ts.trans hsupp)) (hhc.isCompact.of_isClosed_subset isClosed_closure hsub_ts)
        (hsub_ts.trans hsupp)
    have hAt_ge : HyperbolicGeometry.diskHypArea {w | r < u_cut w} ≤
        HyperbolicGeometry.diskHypArea {w | t < u_cut w} := by
      have hr_sub : {w | r < u_cut w} ⊆ {w | t < u_cut w} := fun z hz ↦ htr.trans hz
      have ht_sub : {w | t < u_cut w} ⊆ tsupport u_cut := fun z hz ↦
        subset_tsupport u_cut (by change u_cut z ≠ 0; linarith [show t < u_cut z from hz])
      have ht_meas : MeasurableSet {w | t < u_cut w} :=
        (isOpen_lt continuous_const hcd.continuous).measurableSet
      have hr_meas : MeasurableSet {w | r < u_cut w} :=
        (isOpen_lt continuous_const hcd.continuous).measurableSet
      have h1 := hypAreaMeasure_apply_eq_of_isCompact_subset hhc.isCompact hsupp ht_meas ht_sub
      have h2 := hypAreaMeasure_apply_eq_of_isCompact_subset hhc.isCompact hsupp hr_meas
        (hr_sub.trans ht_sub)
      have hm : hypAreaMeasure {w | r < u_cut w} ≤ hypAreaMeasure {w | t < u_cut w} :=
        measure_mono hr_sub
      rw [h1.1, h2.1] at hm
      exact (ENNReal.ofReal_le_ofReal_iff (HyperbolicGeometry.diskHypArea_nonneg _)).mp hm
    have hlb1 : ENNReal.ofReal ((HyperbolicGeometry.diskHypArea {w | r < u_cut w} + 4 * π) /
        ((β + 2) * t)) ≤
        ENNReal.ofReal ((HyperbolicGeometry.diskHypArea {w | t < u_cut w} + 4 * π) /
          ((β + 2) * t)) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith) (mul_pos hβ2 ht0).le)
    have hlb2 := regular_level_coarea_integrand_lower_bound hβ hcd hhc hsupp hgg hδ hδt hAt_pos hreg
    have hcongr :
        ∫⁻ z in {w | u_cut w = t},
          ENNReal.ofReal (4 / ((1 - ‖z‖ ^ 2) ^ 2 * ‖∇ u_cut z‖)) ∂μHE[1] =
        ∫⁻ z in TauCeti.reducedBoundary volume ⊤ {w | t < u_cut w}, G z ∂μHE[1] := by
      rw [hred_eq]
      refine setLIntegral_congr_fun (isClosed_eq hcd.continuous continuous_const).measurableSet
        fun z hz ↦ ?_
      have hzS : z ∈ S := ⟨by linarith [show u_cut z = t from hz],
        by linarith [show u_cut z = t from hz],
        TauCeti.gradient_eq_zero_iff.not.mpr (hreg z hz)⟩
      simp [G, indicator_of_mem hzS]
    exact hlb1.trans (hlb2.trans_eq hcongr)
  let C : ℝ := (HyperbolicGeometry.diskHypArea {w | r < u_cut w} + 4 * π) / (β + 2)
  have hAr_nn : 0 ≤ HyperbolicGeometry.diskHypArea {w | r < u_cut w} :=
    HyperbolicGeometry.diskHypArea_nonneg _
  have hCnn : 0 ≤ C := div_nonneg (by linarith [Real.pi_pos]) hβ2.le
  have hlhs_eval : ∫⁻ t in Ioo s r, ENNReal.ofReal (C / t) =
      ENNReal.ofReal (C * Real.log (r / s)) := by
    have hcongr : ∫⁻ t in Ioo s r, ENNReal.ofReal (C / t) =
        ∫⁻ t in Ioo s r, ENNReal.ofReal C * ENNReal.ofReal t⁻¹ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [← ENNReal.ofReal_mul hCnn, div_eq_mul_inv]
    have hint_inv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume s r := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hsr.le]
      exact continuousOn_inv₀.mono fun t ht h0 ↦ by rw [h0] at ht; linarith [ht.1]
    have hnn_inv : 0 ≤ᵐ[volume.restrict (Ioo s r)] fun t : ℝ ↦ t⁻¹ :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ inv_nonneg.mpr (hs0.trans ht.1).le
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (hint_inv.1.mono_set Ioo_subset_Ioc_self) hnn_inv,
      ← ENNReal.ofReal_mul hCnn,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsr.le,
      integral_inv_of_pos hs0 hr0]
  have hlhs_congr :
      ∫⁻ t in Ioo s r, ENNReal.ofReal (C / t) =
      ∫⁻ t in Ioo s r, ENNReal.ofReal
        ((HyperbolicGeometry.diskHypArea {w | r < u_cut w} + 4 * π) / ((β + 2) * t)) :=
    setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      congr 1; dsimp only [C]; rw [div_div]
  rw [hlhs_congr] at hlhs_eval
  have hfin_le := (hlhs_eval.symm.trans_le h_low_le).trans (hcoarea_eq.symm.trans_le h_top_bound)
  have hrhs_nn : 0 ≤ HyperbolicGeometry.diskHypArea {w | s < u_cut w} -
      HyperbolicGeometry.diskHypArea {w | r < u_cut w} := by
    have hs_sub : {w | s < u_cut w} ⊆ tsupport u_cut := fun z hz ↦
      subset_tsupport u_cut (by change u_cut z ≠ 0; linarith [show s < u_cut z from hz])
    have hrs_sub : {w | r < u_cut w} ⊆ {w | s < u_cut w} := fun z hz ↦ hsr.trans hz
    have h1 := hypAreaMeasure_apply_eq_of_isCompact_subset hhc.isCompact hsupp
      (isOpen_lt continuous_const hcd.continuous).measurableSet hs_sub
    have h2 := hypAreaMeasure_apply_eq_of_isCompact_subset hhc.isCompact hsupp
      (isOpen_lt continuous_const hcd.continuous).measurableSet (hrs_sub.trans hs_sub)
    have hm := measure_mono hrs_sub (μ := hypAreaMeasure)
    rw [h1.1, h2.1] at hm
    have hle := (ENNReal.ofReal_le_ofReal_iff (HyperbolicGeometry.diskHypArea_nonneg _)).mp hm
    linarith
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hfin_le

/-- **Kulikov hyperbolic superlevel monotonicity**: for any `0 < p`, `-1 < β`, holomorphic `f` on
`Metric.ball (0 : ℂ) 1` in `L^p(weightedDiskAreaMeasure β)`, and levels `0 < a ≤ b` strictly below
the supremum of `u(z) = ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)`,
`b * (diskHypArea {z ∈ ball 0 1 | b < u z} + 4 * π) ^ (β + 2) ≤
  a * (diskHypArea {z ∈ ball 0 1 | a < u z} + 4 * π) ^ (β + 2)`. -/
theorem kulikov_superlevel_area_mono {p β : ℝ} (hp : 0 < p) (hβ : -1 < β) {f : ℂ → ℂ}
    (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_lp : MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure β))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbT : ∃ z₀ ∈ ball (0 : ℂ) 1, b < ‖f z₀‖ ^ p * (1 - ‖z₀‖ ^ 2) ^ (β + 2)) :
    b * (HyperbolicGeometry.diskHypArea
      {z ∈ ball (0 : ℂ) 1 | b < ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)} + 4 * π) ^ (β + 2) ≤
    a * (HyperbolicGeometry.diskHypArea
      {z ∈ ball (0 : ℂ) 1 | a < ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)} + 4 * π) ^ (β + 2) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact le_rfl
  obtain ⟨u_cut, hcd, hhc, hsupp, _, _, hlevel_eq, hgg⟩ :=
    exists_cutoff_log_superlevel_gaussGreen hp hβ ha hf_holo hf_lp
  let M : ℝ → ℝ := fun t ↦ HyperbolicGeometry.diskHypArea {w | t < u_cut w}
  have hM_eq : ∀ t : ℝ, a ≤ t → M t =
      HyperbolicGeometry.diskHypArea
        {z ∈ ball (0 : ℂ) 1 | t < ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)} := by
    intro t ht
    dsimp only [M]
    rw [hlevel_eq t ht]
    congr 1
    ext z
    simp only [mem_ofPred_eq]
    constructor <;> rintro ⟨hzB, htz⟩
    · rw [indicator_of_mem hzB] at htz
      exact ⟨hzB, htz⟩
    · exact ⟨hzB, by simpa [indicator_of_mem hzB] using htz⟩
  rw [← hM_eq a le_rfl, ← hM_eq b hab_lt.le]
  have hβ2 : 0 < β + 2 := by linarith
  let c : ℝ := Real.log (b / a) / (β + 2)
  have hba1 : 1 < b / a := (one_lt_div ha).mpr hab_lt
  have hc_pos : 0 < c := div_pos (Real.log_pos hba1) hβ2
  have hstep : ∀ n : ℕ, 1 ≤ n →
      (M b + 4 * π) * (1 + c / (n : ℝ)) ^ n ≤ M a + 4 * π := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let q : ℝ := (b / a) ^ (1 / (n : ℝ))
    have hq1 : 1 < q := Real.one_lt_rpow hba1 (one_div_pos.mpr hn_pos)
    have hq_pow : q ^ n = b / a := by
      dsimp only [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hn_pos.ne',
        Real.rpow_one]
    let t : ℕ → ℝ := fun k ↦ a * q ^ k
    have ht_mono : ∀ k : ℕ, t k < t (k + 1) := fun k ↦ by
      dsimp only [t]
      rw [pow_succ]
      have hqk : 0 < a * q ^ k := mul_pos ha (pow_pos (zero_lt_one.trans hq1) k)
      nlinarith
    have ht_ge : ∀ k : ℕ, a ≤ t k := fun k ↦ by
      dsimp only [t]
      have h1 : (1 : ℝ) ≤ q ^ k := one_le_pow₀ hq1.le
      nlinarith
    have ht_le_b : ∀ k ≤ n, t k ≤ b := fun k hk ↦ by
      dsimp only [t]
      have h1 : q ^ k ≤ q ^ n := pow_le_pow_right₀ hq1.le hk
      have h2 : a * q ^ k ≤ a * q ^ n := mul_le_mul_of_nonneg_left h1 ha.le
      rwa [hq_pow, mul_div_cancel₀ _ ha.ne'] at h2
    have hind : ∀ k ≤ n, (M (t k) + 4 * π) * (1 + c / (n : ℝ)) ^ k ≤ M a + 4 * π := by
      intro k hk
      induction k with
      | zero => simp [t]
      | succ k ih =>
        have hk_lt : k < n := Nat.lt_of_succ_le hk
        have htk1_le : t (k + 1) ≤ b := ht_le_b (k + 1) hk
        have hT : ∃ z₀ ∈ ball (0 : ℂ) 1,
            t (k + 1) < ‖f z₀‖ ^ p * (1 - ‖z₀‖ ^ 2) ^ (β + 2) := by
          obtain ⟨z₀, hz₀B, hz₀⟩ := hbT
          exact ⟨z₀, hz₀B, htk1_le.trans_lt hz₀⟩
        have hineq := integral_log_ratio_le_diskHypArea_sub hp hβ ha hf_holo hf_lp hcd hhc hsupp
          hlevel_eq hgg (ht_ge k) (ht_mono k) hT
        have hlog_eq : Real.log (t (k + 1) / t k) = Real.log (b / a) / (n : ℝ) := by
          have hdiv : t (k + 1) / t k = q := by
            dsimp only [t]
            rw [pow_succ]
            field_simp [ha.ne', (pow_pos (zero_lt_one.trans hq1) k).ne']
          rw [hdiv]
          dsimp only [q]
          rw [Real.log_rpow (by positivity), one_div_mul_eq_div]
        rw [hlog_eq] at hineq
        have hsingle : (M (t (k + 1)) + 4 * π) * (1 + c / (n : ℝ)) ≤ M (t k) + 4 * π := by
          have hmul : (M (t (k + 1)) + 4 * π) * (c / (n : ℝ)) =
              (M (t (k + 1)) + 4 * π) / (β + 2) * (Real.log (b / a) / (n : ℝ)) := by
            dsimp only [c]; ring
          linarith
        have hc_nn : 0 ≤ (1 + c / (n : ℝ)) ^ k := pow_nonneg (by positivity) k
        calc (M (t (k + 1)) + 4 * π) * (1 + c / (n : ℝ)) ^ (k + 1)
            = ((M (t (k + 1)) + 4 * π) * (1 + c / (n : ℝ))) * (1 + c / (n : ℝ)) ^ k := by
              rw [pow_succ]; ring
          _ ≤ (M (t k) + 4 * π) * (1 + c / (n : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_right hsingle hc_nn
          _ ≤ M a + 4 * π := ih hk_lt.le
    have htn : t n = b := by
      dsimp only [t]
      rw [hq_pow, mul_div_cancel₀ _ ha.ne']
    simpa [htn] using hind n le_rfl
  have hM_nn : ∀ t : ℝ, 0 ≤ M t := fun _ ↦ HyperbolicGeometry.diskHypArea_nonneg _
  have hMb_pos : 0 < M b + 4 * π := by linarith [hM_nn b, Real.pi_pos]
  have hpow_le : ∀ n : ℕ, 1 ≤ n →
      (M b + 4 * π) ^ (β + 2) * ((1 + c / (n : ℝ)) ^ n) ^ (β + 2) ≤
        (M a + 4 * π) ^ (β + 2) := fun n hn ↦ by
    have h1 := Real.rpow_le_rpow (mul_nonneg hMb_pos.le (pow_nonneg (by positivity) n))
      (hstep n hn) hβ2.le
    rwa [Real.mul_rpow hMb_pos.le (pow_nonneg (by positivity) n)] at h1
  have htend_exp : Tendsto (fun n : ℕ ↦ (1 + c / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp c)) :=
    Real.tendsto_one_add_div_pow_exp c
  have htend_rpow :
      Tendsto (fun n : ℕ ↦ (M b + 4 * π) ^ (β + 2) * ((1 + c / (n : ℝ)) ^ n) ^ (β + 2))
        atTop (𝓝 ((M b + 4 * π) ^ (β + 2) * (Real.exp c) ^ (β + 2))) :=
    tendsto_const_nhds.mul ((htend_exp.rpow_const (Or.inl (Real.exp_pos c).ne')))
  have hlim : (M b + 4 * π) ^ (β + 2) * (Real.exp c) ^ (β + 2) ≤ (M a + 4 * π) ^ (β + 2) :=
    le_of_tendsto htend_rpow (eventually_atTop.mpr ⟨1, hpow_le⟩)
  have hexp_c : (Real.exp c) ^ (β + 2) = b / a := by
    rw [← Real.exp_mul]
    have hmul : c * (β + 2) = Real.log (b / a) := by dsimp only [c]; field_simp [hβ2.ne']
    rw [hmul, Real.exp_log (by positivity)]
  rw [hexp_c] at hlim
  have hmul_a := mul_le_mul_of_nonneg_left hlim ha.le
  calc b * (M b + 4 * π) ^ (β + 2)
      = a * ((M b + 4 * π) ^ (β + 2) * (b / a)) := by field_simp [ha.ne']
    _ ≤ a * (M a + 4 * π) ^ (β + 2) := hmul_a

end SuperlevelMonotonicity

end Complex

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.EdgeResolvent
public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SilversteinLaw

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Finite-BCF Edge Windows, Product Measurability, and Helly–Bray Transfer

This module lifts the sequential edge-window regularity of `EdgeResolvent` to explicit
finite-family bounded-continuous-function (BCF) neighborhoods around `(c₀, H₀)` with arbitrary
bulk support upper bound `u ≥ upperSupportEdge H₀`, and supplies the measurability, `IndepFun`
conditioning, and Helly–Bray BCF convergence primitives needed for uniform-in-`A` spectral edge
exclusion and spiked outlier analysis.

## Main results

* `ProbabilityTheory.exists_bcf_nhds_generalizedCompanionMPStieltjes`: fixed-`z ∈ ℂ⁺` continuity
  of `generalizedCompanionMPStieltjes` in a finite-BCF neighborhood of `(c₀, H₀)`.
* `ProbabilityTheory.exists_bcf_nhds_upperSupportEdge_companion_le`: uniform companion bulk edge
  bound `upperSupportEdge (generalizedCompanionMPMeasure c H) ≤ a₀ - δ` in a finite-BCF
  neighborhood for `upperSupportEdge H ≤ u` and `max u (silversteinSpikeThreshold c₀ H₀) < x_a`.
* `ProbabilityTheory.exists_bcf_nhds_uniform_companionStieltjesExt_sub_lt` and
  `ProbabilityTheory.exists_edge_window_bcf_bounds`: finite-BCF uniform edge-window holomorphy,
  reality, norm, denominator, and `1 - J` bounds.
* `ProbabilityTheory.measurable_anisotropicSampleCovariance_prod`,
  `ProbabilityTheory.measure_bad_le_of_indepFun`, and
  `ProbabilityTheory.tendstoInMeasure_integral_bcf_of_hasLimitingSpectralDistributionInProb`:
  product measurability, independence conditioning, and Helly–Bray BCF transfer from LSD.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix MatrixOrder ComplexConjugate BigOperators
open scoped Matrix.Norms.L2Operator InnerProductSpace BoundedContinuousFunction

namespace ProbabilityTheory

/-! ### Finite-BCF neighborhood combinators and complex-BCF splitting -/

section FiniteBCFHelpers

private lemma bcf_nhds_finset_inter {ι : Type*} (F : Finset ι)
    (Q : ℝ → Measure ℝ → Prop) (R : ι → ℝ → Measure ℝ → Prop) {c₀ : ℝ} {H₀ : Measure ℝ}
    (h : ∀ q ∈ F, ∃ (Φ : Finset (ℝ →ᵇ ℝ)) (ε_c ε_Φ : ℝ), 0 < ε_c ∧ 0 < ε_Φ ∧
      ∀ (c : ℝ) (H : Measure ℝ), Q c H → |c - c₀| < ε_c →
        (∀ f ∈ Φ, |∫ t : ℝ, f t ∂H - ∫ t : ℝ, f t ∂H₀| < ε_Φ) → R q c H) :
    ∃ (Φ : Finset (ℝ →ᵇ ℝ)) (ε_c ε_Φ : ℝ), 0 < ε_c ∧ 0 < ε_Φ ∧
      ∀ (c : ℝ) (H : Measure ℝ), Q c H → |c - c₀| < ε_c →
        (∀ f ∈ Φ, |∫ t : ℝ, f t ∂H - ∫ t : ℝ, f t ∂H₀| < ε_Φ) → ∀ q ∈ F, R q c H := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨∅, 1, 1, zero_lt_one, zero_lt_one,
      fun _ _ _ _ _ q hq ↦ absurd hq (Finset.notMem_empty q)⟩
  | @insert a s ha ih =>
    obtain ⟨Φ₁, εc₁, εΦ₁, hεc₁, hεΦ₁, h₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨Φ₂, εc₂, εΦ₂, hεc₂, hεΦ₂, h₂⟩ :=
      ih fun q hq ↦ h q (Finset.mem_insert_of_mem hq)
    refine ⟨Φ₁ ∪ Φ₂, min εc₁ εc₂, min εΦ₁ εΦ₂, lt_min hεc₁ hεc₂, lt_min hεΦ₁ hεΦ₂,
      fun c H hQ hc hΦ q hq ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · exact h₁ c H hQ (hc.trans_le (min_le_left _ _)) fun f hf ↦
        (hΦ f (Finset.mem_union_left _ hf)).trans_le (min_le_left _ _)
    · exact h₂ c H hQ (hc.trans_le (min_le_right _ _)) (fun f hf ↦
        (hΦ f (Finset.mem_union_right _ hf)).trans_le (min_le_right _ _)) q hqs

private lemma exists_pair_bcf_of_complex_bcf {g : ℝ → ℂ} {B : ℝ} (hg_cont : Continuous g)
    (hg_bdd : ∀ t : ℝ, ‖g t‖ ≤ B) :
    ∃ (fRe fIm : ℝ →ᵇ ℝ),
      (∀ t : ℝ, fRe t = (g t).re) ∧ (∀ t : ℝ, fIm t = (g t).im) ∧
      ∀ (H H₀ : Measure ℝ), IsProbabilityMeasure H → IsProbabilityMeasure H₀ →
        ‖∫ t : ℝ, g t ∂H - ∫ t : ℝ, g t ∂H₀‖ ≤
          |∫ t : ℝ, fRe t ∂H - ∫ t : ℝ, fRe t ∂H₀| +
          |∫ t : ℝ, fIm t ∂H - ∫ t : ℝ, fIm t ∂H₀| := by
  let fRe : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun t ↦ (g t).re)
    (Complex.continuous_re.comp hg_cont) B fun t ↦ (Complex.abs_re_le_norm (g t)).trans (hg_bdd t)
  let fIm : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun t ↦ (g t).im)
    (Complex.continuous_im.comp hg_cont) B fun t ↦ (Complex.abs_im_le_norm (g t)).trans (hg_bdd t)
  refine ⟨fRe, fIm, fun _ ↦ rfl, fun _ ↦ rfl, fun H H₀ hH hH₀ ↦ ?_⟩
  have hint : ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → Integrable g μ := fun μ hμ ↦
    Integrable.of_bound hg_cont.aestronglyMeasurable B (ae_of_all μ hg_bdd)
  have hre : (∫ t : ℝ, g t ∂H - ∫ t : ℝ, g t ∂H₀).re =
      ∫ t : ℝ, fRe t ∂H - ∫ t : ℝ, fRe t ∂H₀ := by
    rw [Complex.sub_re]
    change Complex.reCLM (∫ t : ℝ, g t ∂H) - Complex.reCLM (∫ t : ℝ, g t ∂H₀) = _
    rw [← Complex.reCLM.integral_comp_comm (hint H hH),
      ← Complex.reCLM.integral_comp_comm (hint H₀ hH₀)]
    rfl
  have him : (∫ t : ℝ, g t ∂H - ∫ t : ℝ, g t ∂H₀).im =
      ∫ t : ℝ, fIm t ∂H - ∫ t : ℝ, fIm t ∂H₀ := by
    rw [Complex.sub_im]
    change Complex.imCLM (∫ t : ℝ, g t ∂H) - Complex.imCLM (∫ t : ℝ, g t ∂H₀) = _
    rw [← Complex.imCLM.integral_comp_comm (hint H hH),
      ← Complex.imCLM.integral_comp_comm (hint H₀ hH₀)]
    rfl
  set w : ℂ := ∫ t : ℝ, g t ∂H - ∫ t : ℝ, g t ∂H₀
  calc ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * I‖ := norm_add_le _ _
    _ = |w.re| + |w.im| := by simp
    _ = |∫ t : ℝ, fRe t ∂H - ∫ t : ℝ, fRe t ∂H₀| +
        |∫ t : ℝ, fIm t ∂H - ∫ t : ℝ, fIm t ∂H₀| := by rw [hre, him]

private lemma integral_clamped_eq' {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {u : ℝ} (hu : upperSupportEdge H ≤ u) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ t : ℝ, g t ∂H = ∫ t : ℝ, g (min (max t 0) u) ∂H := by
  refine integral_congr_ae <| hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ ?_
  dsimp only
  rw [max_eq_left ht.1, min_eq_left (ht.2.trans hu)]

/-- **Finite-BCF fixed-`z` continuity of `generalizedCompanionMPStieltjes`**: for any `c₀ ≥ 0`,
compactly supported nonnegative probability measure `H₀`, `z ∈ ℂ⁺`, and `ε > 0`, there exist a
finite set `Φ` of bounded continuous real functions and tolerances `ε_c, ε_Φ > 0` such that
`‖generalizedCompanionMPStieltjes c H z - generalizedCompanionMPStieltjes c₀ H₀ z‖ < ε`
whenever `|c - c₀| < ε_c` and `H` is within `ε_Φ` of `H₀` on all `f ∈ Φ`. -/
theorem exists_bcf_nhds_generalizedCompanionMPStieltjes {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    {H₀ : Measure ℝ} (hH₀ : IsCompactNonnegProbMeasure H₀) {z : ℂ} (hz : 0 < z.im)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : Finset (ℝ →ᵇ ℝ)) (ε_c ε_Φ : ℝ), 0 < ε_c ∧ 0 < ε_Φ ∧
      ∀ {c : ℝ}, 0 ≤ c → ∀ {H : Measure ℝ}, IsCompactNonnegProbMeasure H →
        |c - c₀| < ε_c → (∀ f ∈ Φ, |∫ t : ℝ, f t ∂H - ∫ t : ℝ, f t ∂H₀| < ε_Φ) →
        ‖generalizedCompanionMPStieltjes c H z - generalizedCompanionMPStieltjes c₀ H₀ z‖ < ε := by
  classical
  set m₀ : ℂ := generalizedCompanionMPStieltjes c₀ H₀ z
  have hm₀ : 0 < m₀.im := im_generalizedCompanionMPStieltjes_pos hc₀ hH₀ hz
  let g : ℝ → ℂ := fun t ↦ ((max t 0 : ℝ) : ℂ) / (1 + ((max t 0 : ℝ) : ℂ) * m₀)
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp (continuous_id.max continuous_const)).div
      (continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_id.max continuous_const)).mul
          continuous_const))
      fun t h ↦ by
        have him : (max t 0) * m₀.im = 0 := by simpa using congrArg Complex.im h
        rcases mul_eq_zero.mp him with ht | hm
        · simp [ht] at h
        · exact hm₀.ne' hm
  have hg_bdd : ∀ t : ℝ, ‖g t‖ ≤ m₀.im⁻¹ := fun t ↦ by
    set u : ℝ := max t 0
    have hu : 0 ≤ u := le_max_right t 0
    change ‖(u : ℂ) / (1 + (u : ℂ) * m₀)‖ ≤ m₀.im⁻¹
    rcases hu.eq_or_lt with hu0 | hu_pos
    · rw [← hu0]; simp [inv_nonneg.mpr hm₀.le]
    · have him : u * m₀.im ≤ ‖1 + (u : ℂ) * m₀‖ := by
        have h1 : (1 + (u : ℂ) * m₀).im = u * m₀.im := by simp
        rw [← h1]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
      calc u / ‖1 + (u : ℂ) * m₀‖
          ≤ u / (u * m₀.im) :=
            div_le_div_of_nonneg_left hu_pos.le (mul_pos hu_pos hm₀) him
        _ = m₀.im⁻¹ := by field_simp [hu_pos.ne', hm₀.ne']
  obtain ⟨fRe, fIm, _, _, hsplit⟩ := exists_pair_bcf_of_complex_bcf hg_cont hg_bdd
  set η : ℝ := min (z.im / 2) (ε * z.im ^ 2 / 8)
  have hη : 0 < η := lt_min (half_pos hz) (by positivity)
  set ε_c : ℝ := η / (2 * (m₀.im⁻¹ + 1))
  set ε_Φ : ℝ := η / (4 * (c₀ + 1))
  refine ⟨{fRe, fIm}, ε_c, ε_Φ, by positivity, by positivity, fun {c} hc {H} hH hcc hΦ ↦ ?_⟩
  have := hH.isProbabilityMeasure
  have := hH₀.isProbabilityMeasure
  have hg_eq : ∀ {μ : Measure ℝ}, IsCompactNonnegProbMeasure μ →
      ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m₀) ∂μ = ∫ t : ℝ, g t ∂μ := fun hμ ↦
    integral_congr_ae <| hμ.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ by
      simp only [g, max_eq_left ht.1]
  set δ : ℂ := (c : ℂ) * (∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m₀) ∂H) -
    (c₀ : ℂ) * (∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m₀) ∂H₀)
  have hδ_eq : δ = ((c - c₀ : ℝ) : ℂ) * (∫ t : ℝ, g t ∂H) +
      (c₀ : ℂ) * ((∫ t : ℝ, g t ∂H) - (∫ t : ℝ, g t ∂H₀)) := by
    dsimp only [δ]; rw [hg_eq hH, hg_eq hH₀]; push_cast; ring
  have hg_int_bd : ‖∫ t : ℝ, g t ∂H‖ ≤ m₀.im⁻¹ := by
    simpa [probReal_univ] using norm_integral_le_of_norm_le_const (ae_of_all H hg_bdd)
  have hdiff_lt : ‖∫ t : ℝ, g t ∂H - ∫ t : ℝ, g t ∂H₀‖ < 2 * ε_Φ := by
    have h1 := hsplit H H₀ hH.isProbabilityMeasure hH₀.isProbabilityMeasure
    have hre := hΦ fRe (by simp)
    have him := hΦ fIm (by simp)
    linarith
  have hδ_lt : ‖δ‖ < η := by
    rw [hδ_eq]
    have hterm1 : ‖((c - c₀ : ℝ) : ℂ) * (∫ t : ℝ, g t ∂H)‖ < η / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |c - c₀| * ‖∫ t : ℝ, g t ∂H‖
          ≤ |c - c₀| * m₀.im⁻¹ := mul_le_mul_of_nonneg_left hg_int_bd (abs_nonneg _)
        _ ≤ |c - c₀| * (m₀.im⁻¹ + 1) := by gcongr; linarith
        _ < ε_c * (m₀.im⁻¹ + 1) := mul_lt_mul_of_pos_right hcc (by positivity)
        _ = η / 2 := by
            dsimp only [ε_c]; field_simp [(show m₀.im⁻¹ + 1 ≠ 0 by positivity)]
    have hterm2 : ‖(c₀ : ℂ) * ((∫ t : ℝ, g t ∂H) - (∫ t : ℝ, g t ∂H₀))‖ < η / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc₀]
      calc c₀ * ‖∫ t : ℝ, g t ∂H - ∫ t : ℝ, g t ∂H₀‖
          ≤ (c₀ + 1) * ‖∫ t : ℝ, g t ∂H - ∫ t : ℝ, g t ∂H₀‖ := by gcongr; linarith
        _ < (c₀ + 1) * (2 * ε_Φ) := mul_lt_mul_of_pos_left hdiff_lt (by positivity)
        _ = η / 2 := by
            dsimp only [ε_Φ]; field_simp [(show c₀ + 1 ≠ 0 by positivity)]; ring
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hfix : -m₀⁻¹ = z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m₀) ∂H + δ := by
    have h0 := neg_inv_generalizedCompanionMPStieltjes_eq hc₀ hH₀ hz
    dsimp only [δ, m₀]; linear_combination h0
  have hstab := norm_sub_genCompanionMPStieltjes_le hc hH hz hm₀
    (hδ_lt.le.trans (min_le_left _ _)) hfix
  rw [norm_sub_rev]
  calc ‖m₀ - generalizedCompanionMPStieltjes c H z‖
      ≤ (4 / z.im ^ 2) * ‖δ‖ := hstab
    _ < (4 / z.im ^ 2) * η := mul_lt_mul_of_pos_left hδ_lt (by positivity)
    _ ≤ (4 / z.im ^ 2) * (ε * z.im ^ 2 / 8) := by gcongr; exact min_le_right _ _
    _ = ε / 2 := by field_simp [hz.ne']; ring
    _ < ε := half_lt_self hε

/-- **Finite-BCF companion bulk-edge bound**: given `0 < c₀`, `H₀` with `upperSupportEdge H₀ ≤ u`,
and `max u (silversteinSpikeThreshold c₀ H₀) < x_a`, setting `a₀ := silversteinPsi c₀ H₀ x_a`,
there exist `δ > 0`, a finite BCF family `Φ`, and `ε_c, ε_Φ > 0` such that
`upperSupportEdge (generalizedCompanionMPMeasure c H) ≤ a₀ - δ` for all `(c, H)` in the
neighborhood with `upperSupportEdge H ≤ u`. -/
theorem exists_bcf_nhds_upperSupportEdge_companion_le {c₀ u x_a : ℝ} (hc₀ : 0 < c₀)
    {H₀ : Measure ℝ} (hH₀ : IsCompactNonnegProbMeasure H₀) (hu : upperSupportEdge H₀ ≤ u)
    (hx_a : max u (silversteinSpikeThreshold c₀ H₀) < x_a) :
    let a₀ : ℝ := silversteinPsi c₀ H₀ x_a
    ∃ (δ : ℝ) (Φ : Finset (ℝ →ᵇ ℝ)) (ε_c ε_Φ : ℝ), 0 < δ ∧ 0 < ε_c ∧ 0 < ε_Φ ∧
      ∀ {c : ℝ}, 0 ≤ c → ∀ {H : Measure ℝ}, IsCompactNonnegProbMeasure H →
        upperSupportEdge H ≤ u → |c - c₀| < ε_c →
        (∀ f ∈ Φ, |∫ t : ℝ, f t ∂H - ∫ t : ℝ, f t ∂H₀| < ε_Φ) →
        upperSupportEdge (generalizedCompanionMPMeasure c H) ≤ a₀ - δ := by
  classical
  intro a₀
  have hu_nn : 0 ≤ u := hH₀.upperSupportEdge_nonneg.trans hu
  set x₁ : ℝ := (max u (silversteinSpikeThreshold c₀ H₀) + x_a) / 2
  have hx₁_u : u < x₁ := by
    have : u ≤ max u (silversteinSpikeThreshold c₀ H₀) := le_max_left _ _
    dsimp only [x₁]; linarith
  have hx₁_st : silversteinSpikeThreshold c₀ H₀ < x₁ := by
    have : silversteinSpikeThreshold c₀ H₀ ≤ max u (silversteinSpikeThreshold c₀ H₀) :=
      le_max_right _ _
    dsimp only [x₁]; linarith
  have hx₁_lt : x₁ < x_a := by dsimp only [x₁]; linarith
  have hx₁_pos : 0 < x₁ := hu_nn.trans_lt hx₁_u
  have hpsi_lt : silversteinPsi c₀ H₀ x₁ < a₀ :=
    strictMonoOn_silversteinPsi_Ioi_spikeThreshold hH₀ hc₀.le hx₁_st
      ((le_max_right _ _).trans_lt hx_a) hx₁_lt
  have hJ₁ : silversteinThresholdIntegral c₀ H₀ x₁ < 1 :=
    silversteinThresholdIntegral_lt_one_of_gt_spikeThreshold hH₀ hc₀.le hx₁_st
  set δ : ℝ := (a₀ - silversteinPsi c₀ H₀ x₁) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let clamp : ℝ → ℝ := fun t ↦ min (max t 0) u
  have hclamp_cont : Continuous clamp := (continuous_id.max continuous_const).min continuous_const
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc (0 : ℝ) u := fun t ↦
    ⟨le_min (le_max_right t 0) hu_nn, min_le_right _ _⟩
  have hgap : 0 < x₁ - u := sub_pos.mpr hx₁_u
  have hden_ge : ∀ t : ℝ, x₁ - u ≤ x₁ - clamp t := fun t ↦ by linarith [(hclamp_mem t).2]
  set B₂ : ℝ := u / (x₁ - u)
  have hB₂ : 0 ≤ B₂ := by positivity
  set B₁ : ℝ := B₂ ^ 2
  have hB₁ : 0 ≤ B₁ := sq_nonneg B₂
  have hf₂_bd : ∀ t : ℝ, 0 ≤ clamp t / (x₁ - clamp t) ∧ clamp t / (x₁ - clamp t) ≤ B₂ := fun t ↦
    ⟨div_nonneg (hclamp_mem t).1 (hgap.trans_le (hden_ge t)).le,
      div_le_div₀ hu_nn (hclamp_mem t).2 hgap (hden_ge t)⟩
  have hf₁_bd : ∀ t : ℝ, 0 ≤ (clamp t / (x₁ - clamp t)) ^ 2 ∧
      (clamp t / (x₁ - clamp t)) ^ 2 ≤ B₁ := fun t ↦
    ⟨sq_nonneg _, pow_le_pow_left₀ (hf₂_bd t).1 (hf₂_bd t).2 2⟩
  let f₁ : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t ↦ (clamp t / (x₁ - clamp t)) ^ 2)
    ((hclamp_cont.div (continuous_const.sub hclamp_cont)
      fun t ↦ (hgap.trans_le (hden_ge t)).ne').pow 2)
    B₁ fun t ↦ by rw [Real.norm_of_nonneg (hf₁_bd t).1]; exact (hf₁_bd t).2
  let f₂ : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t ↦ clamp t / (x₁ - clamp t))
    (hclamp_cont.div (continuous_const.sub hclamp_cont)
      fun t ↦ (hgap.trans_le (hden_ge t)).ne')
    B₂ fun t ↦ by rw [Real.norm_of_nonneg (hf₂_bd t).1]; exact (hf₂_bd t).2
  set η : ℝ := min (1 - silversteinThresholdIntegral c₀ H₀ x₁) (δ / x₁)
  have hη : 0 < η := lt_min (by linarith) (div_pos hδ hx₁_pos)
  set Bmax : ℝ := max B₁ B₂ + 1
  set ε_c : ℝ := η / (2 * Bmax)
  set ε_Φ : ℝ := η / (2 * (c₀ + 1))
  refine ⟨δ, {f₁, f₂}, ε_c, ε_Φ, hδ, by positivity, by positivity,
    fun {c} hc {H} hH hHu hcc hΦ ↦ ?_⟩
  have := hH.isProbabilityMeasure
  have := hH₀.isProbabilityMeasure
  have hsq_swap : ∀ t : ℝ, (t / (t - x₁)) ^ 2 = (t / (x₁ - t)) ^ 2 := fun t ↦ by
    rw [← neg_sub x₁ t, div_neg, neg_sq]
  have hJ_int : ∀ {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ),
      upperSupportEdge μ ≤ u →
      silversteinThresholdIntegral c μ x₁ = c * ∫ t : ℝ, f₁ t ∂μ := fun hμ hμu ↦ by
    rw [silversteinThresholdIntegral_def]
    congr 1
    simp_rw [hsq_swap]
    exact integral_clamped_eq' hμ hμu fun t ↦ (t / (x₁ - t)) ^ 2
  have hJ₀_int : silversteinThresholdIntegral c₀ H₀ x₁ = c₀ * ∫ t : ℝ, f₁ t ∂H₀ := by
    rw [silversteinThresholdIntegral_def]
    congr 1
    simp_rw [hsq_swap]
    exact integral_clamped_eq' hH₀ hu fun t ↦ (t / (x₁ - t)) ^ 2
  have hpsi_int : ∀ (c' : ℝ) {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ),
      upperSupportEdge μ ≤ u →
      silversteinPsi c' μ x₁ = x₁ * (1 + c' * ∫ t : ℝ, f₂ t ∂μ) := fun c' {_} hμ hμu ↦ by
    rw [silversteinPsi_def]
    congr 3
    exact integral_clamped_eq' hμ hμu fun t ↦ t / (x₁ - t)
  have hf_prod_diff : ∀ (f : ℝ →ᵇ ℝ) (Bf : ℝ), Bf ≤ Bmax →
      (∀ t, ‖f t‖ ≤ Bf) → |∫ t : ℝ, f t ∂H - ∫ t : ℝ, f t ∂H₀| < ε_Φ →
      |c * ∫ t : ℝ, f t ∂H - c₀ * ∫ t : ℝ, f t ∂H₀| < η := fun f Bf hBf hfb hfd ↦ by
    have hsplit : c * ∫ t : ℝ, f t ∂H - c₀ * ∫ t : ℝ, f t ∂H₀ =
        (c - c₀) * ∫ t : ℝ, f t ∂H + c₀ * (∫ t : ℝ, f t ∂H - ∫ t : ℝ, f t ∂H₀) := by ring
    have hint_bd : |∫ t : ℝ, f t ∂H| ≤ Bf := by
      simpa [Real.norm_eq_abs, probReal_univ] using
        norm_integral_le_of_norm_le_const (ae_of_all H hfb)
    rw [hsplit]
    have h1 : |(c - c₀) * ∫ t : ℝ, f t ∂H| < η / 2 := by
      rw [abs_mul]
      calc |c - c₀| * |∫ t : ℝ, f t ∂H|
          ≤ |c - c₀| * Bmax := mul_le_mul_of_nonneg_left (hint_bd.trans hBf) (abs_nonneg _)
        _ < ε_c * Bmax := mul_lt_mul_of_pos_right hcc (by positivity)
        _ = η / 2 := by dsimp only [ε_c]; field_simp [(show Bmax ≠ 0 by positivity)]
    have h2 : |c₀ * (∫ t : ℝ, f t ∂H - ∫ t : ℝ, f t ∂H₀)| < η / 2 := by
      rw [abs_mul, abs_of_nonneg hc₀.le]
      calc c₀ * |∫ t : ℝ, f t ∂H - ∫ t : ℝ, f t ∂H₀|
          ≤ (c₀ + 1) * |∫ t : ℝ, f t ∂H - ∫ t : ℝ, f t ∂H₀| := by gcongr; linarith
        _ < (c₀ + 1) * ε_Φ := mul_lt_mul_of_pos_left hfd (by positivity)
        _ = η / 2 := by dsimp only [ε_Φ]; field_simp [(show c₀ + 1 ≠ 0 by positivity)]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hJ_diff : |silversteinThresholdIntegral c H x₁ - silversteinThresholdIntegral c₀ H₀ x₁| <
      η := by
    rw [hJ_int hH hHu, hJ₀_int]
    exact hf_prod_diff f₁ B₁ (by dsimp only [Bmax]; linarith [le_max_left B₁ B₂])
      (fun t ↦ by simp only [f₁, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
        Real.norm_of_nonneg (hf₁_bd t).1]; exact (hf₁_bd t).2)
      (hΦ f₁ (by simp))
  have hpsi_diff : |silversteinPsi c H x₁ - silversteinPsi c₀ H₀ x₁| < δ := by
    rw [hpsi_int c hH hHu, hpsi_int c₀ hH₀ hu,
      show x₁ * (1 + c * ∫ t : ℝ, f₂ t ∂H) - x₁ * (1 + c₀ * ∫ t : ℝ, f₂ t ∂H₀) =
        x₁ * (c * ∫ t : ℝ, f₂ t ∂H - c₀ * ∫ t : ℝ, f₂ t ∂H₀) by ring,
      abs_mul, abs_of_pos hx₁_pos]
    have h2 := hf_prod_diff f₂ B₂ (by dsimp only [Bmax]; linarith [le_max_right B₁ B₂])
      (fun t ↦ by simp only [f₂, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
        Real.norm_of_nonneg (hf₂_bd t).1]; exact (hf₂_bd t).2)
      (hΦ f₂ (by simp))
    calc x₁ * |c * ∫ t : ℝ, f₂ t ∂H - c₀ * ∫ t : ℝ, f₂ t ∂H₀|
        < x₁ * η := mul_lt_mul_of_pos_left h2 hx₁_pos
      _ ≤ x₁ * (δ / x₁) := by gcongr; exact min_le_right _ _
      _ = δ := mul_div_cancel₀ δ hx₁_pos.ne'
  have hJk : silversteinThresholdIntegral c H x₁ < 1 := by
    have := (abs_lt.mp hJ_diff).2
    have hη1 : η ≤ 1 - silversteinThresholdIntegral c₀ H₀ x₁ := min_le_left _ _
    linarith
  have hpsik : silversteinPsi c H x₁ < a₀ - δ := by
    have := (abs_lt.mp hpsi_diff).2
    dsimp only [δ] at this ⊢; linarith
  have hμb := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc hH
  have hx₁_H : upperSupportEdge H < x₁ := hHu.trans_lt hx₁_u
  have hJk' : c * ∫ t : ℝ, (t / (x₁ - t)) ^ 2 ∂H < 1 := by
    rw [silversteinThresholdIntegral_def] at hJk
    simpa [hsq_swap] using hJk
  have hsub := support_generalizedCompanionMPMeasure_subset_of_threshold_lt_one hc hH hx₁_H hJk'
  rw [upperSupportEdge_def]
  refine (csSup_le hμb.support_nonempty fun s hs ↦ ?_).trans hpsik.le
  simpa [silversteinPsi_def] using (hsub hs).2

/-- **Finite-BCF uniform convergence of `companionStieltjesExt`** on a compact rectangle
`Icc a₀ b₀ ×ˢ Icc 0 η₁` where `a₀ := silversteinPsi c₀ H₀ x_a` and
`max u (silversteinSpikeThreshold c₀ H₀) < x_a`. -/
theorem exists_bcf_nhds_uniform_companionStieltjesExt_sub_lt {c₀ u x_a b₀ η₁ ε : ℝ}
    (hc₀ : 0 < c₀) {H₀ : Measure ℝ} (hH₀ : IsCompactNonnegProbMeasure H₀)
    (hu : upperSupportEdge H₀ ≤ u)
    (hx_a : max u (silversteinSpikeThreshold c₀ H₀) < x_a)
    (hab : silversteinPsi c₀ H₀ x_a ≤ b₀) (hη₁ : 0 < η₁) (hε : 0 < ε) :
    let a₀ : ℝ := silversteinPsi c₀ H₀ x_a
    ∃ (δ : ℝ) (Φ : Finset (ℝ →ᵇ ℝ)) (ε_c ε_Φ : ℝ), 0 < δ ∧ 0 < ε_c ∧ 0 < ε_Φ ∧
      upperSupportEdge (generalizedCompanionMPMeasure c₀ H₀) ≤ a₀ - δ ∧
      ∀ {c : ℝ}, 0 ≤ c → ∀ {H : Measure ℝ}, IsCompactNonnegProbMeasure H →
        upperSupportEdge H ≤ u → |c - c₀| < ε_c →
        (∀ f ∈ Φ, |∫ t : ℝ, f t ∂H - ∫ t : ℝ, f t ∂H₀| < ε_Φ) →
        upperSupportEdge (generalizedCompanionMPMeasure c H) ≤ a₀ - δ ∧
        ∀ x ∈ Icc a₀ b₀, ∀ y ∈ Icc (0 : ℝ) η₁,
          ‖companionStieltjesExt c H ((x : ℂ) + (y : ℂ) * I) -
            companionStieltjesExt c₀ H₀ ((x : ℂ) + (y : ℂ) * I)‖ < ε := by
  classical
  have _ := hab
  intro a₀
  obtain ⟨δ, Φ₀, εc₀, εΦ₀, hδ, hεc₀, hεΦ₀, hub⟩ :=
    exists_bcf_nhds_upperSupportEdge_companion_le hc₀ hH₀ hu hx_a
  have hub₀ : upperSupportEdge (generalizedCompanionMPMeasure c₀ H₀) ≤ a₀ - δ :=
    hub hc₀.le hH₀ hu (by simp [hεc₀]) fun f _ ↦ by simp [hεΦ₀]
  set L : ℝ := δ⁻¹ ^ 2
  have hL : 0 < L := sq_pos_of_pos (inv_pos.mpr hδ)
  set r : ℝ := min (ε / (12 * L)) (η₁ / 2)
  have hr : 0 < r := lt_min (by positivity) (half_pos hη₁)
  have hcomp : IsCompact (Icc a₀ b₀ ×ˢ Icc (0 : ℝ) η₁) := isCompact_Icc.prod isCompact_Icc
  let S_type := Icc a₀ b₀ ×ˢ Icc (0 : ℝ) η₁
  have hcov : Icc a₀ b₀ ×ˢ Icc (0 : ℝ) η₁ ⊆ ⋃ p : S_type, Metric.ball p.1 r := fun p hp ↦
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self hr⟩
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover (fun p : S_type ↦ Metric.ball p.1 r)
    (fun _ ↦ Metric.isOpen_ball) hcov
  let zpt : S_type → ℂ := fun q ↦ (q.1.1 : ℂ) + ((max q.1.2 r : ℝ) : ℂ) * I
  have hzpt_im : ∀ q : S_type, 0 < (zpt q).im := fun q ↦ by
    simp only [zpt, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add]
    exact hr.trans_le (le_max_right _ _)
  obtain ⟨Φ₁, εc₁, εΦ₁, hεc₁, hεΦ₁, hpts⟩ := bcf_nhds_finset_inter F
    (fun c H ↦ 0 ≤ c ∧ IsCompactNonnegProbMeasure H)
    (fun q c H ↦ ‖companionStieltjesExt c H (zpt q) -
      companionStieltjesExt c₀ H₀ (zpt q)‖ < ε / 2)
    (c₀ := c₀) (H₀ := H₀) fun q _ ↦ by
      obtain ⟨Φq, εcq, εΦq, hεcq, hεΦq, hq⟩ :=
        exists_bcf_nhds_generalizedCompanionMPStieltjes hc₀.le hH₀ (hzpt_im q) (half_pos hε)
      refine ⟨Φq, εcq, εΦq, hεcq, hεΦq, fun c H ⟨hc, hH⟩ hcc hΦ ↦ ?_⟩
      rw [companionStieltjesExt_eq_of_im_pos hc hH (hzpt_im q),
        companionStieltjesExt_eq_of_im_pos hc₀.le hH₀ (hzpt_im q)]
      exact hq hc hH hcc hΦ
  have hμb₀ := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc₀.le hH₀
  refine ⟨δ, Φ₀ ∪ Φ₁, min εc₀ εc₁, min εΦ₀ εΦ₁, hδ, lt_min hεc₀ hεc₁, lt_min hεΦ₀ hεΦ₁,
    hub₀, fun {c} hc {H} hH hHu hcc hΦ ↦ ?_⟩
  have hub_c : upperSupportEdge (generalizedCompanionMPMeasure c H) ≤ a₀ - δ :=
    hub hc hH hHu (hcc.trans_le (min_le_left _ _)) fun f hf ↦
      (hΦ f (Finset.mem_union_left _ hf)).trans_le (min_le_left _ _)
  have hpts_c := hpts c H ⟨hc, hH⟩ (hcc.trans_le (min_le_right _ _)) fun f hf ↦
    (hΦ f (Finset.mem_union_right _ hf)).trans_le (min_le_right _ _)
  refine ⟨hub_c, fun x hx y hy ↦ ?_⟩
  have hμb := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc hH
  obtain ⟨q, hqF, hdist⟩ := Set.mem_iUnion₂.mp (hF (Set.mk_mem_prod hx hy))
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hdx : |x - q.1.1| < r := by
    have h1 : dist x q.1.1 ≤ dist (x, y) q.1 := le_max_left _ _
    simpa [Real.dist_eq] using h1.trans_lt (Metric.mem_ball.mp hdist)
  have hdy : |y - q.1.2| < r := by
    have h1 : dist y q.1.2 ≤ dist (x, y) q.1 := le_max_right _ _
    simpa [Real.dist_eq] using h1.trans_lt (Metric.mem_ball.mp hdist)
  have hdy_max : |y - max q.1.2 r| ≤ 2 * r := by
    by_cases hq2 : r ≤ q.1.2
    · rw [max_eq_left hq2]; linarith
    · push Not at hq2
      rw [max_eq_right hq2.le]
      have h1 : |q.1.2 - r| ≤ r := by rw [abs_le]; constructor <;> linarith [q.2.2.1, hq2]
      calc |y - r| = |(y - q.1.2) + (q.1.2 - r)| := by ring_nf
        _ ≤ |y - q.1.2| + |q.1.2 - r| := abs_add_le _ _
        _ ≤ r + r := by linarith
        _ = 2 * r := by ring
  have hdz : ‖z - zpt q‖ ≤ 3 * r := by
    have hsub : z - zpt q = ((x - q.1.1 : ℝ) : ℂ) + ((y - max q.1.2 r : ℝ) : ℂ) * I := by
      simp only [z, zpt]; push_cast; ring
    rw [hsub]
    calc ‖((x - q.1.1 : ℝ) : ℂ) + ((y - max q.1.2 r : ℝ) : ℂ) * I‖
        ≤ ‖((x - q.1.1 : ℝ) : ℂ)‖ + ‖((y - max q.1.2 r : ℝ) : ℂ) * I‖ := norm_add_le _ _
      _ = |x - q.1.1| + |y - max q.1.2 r| := by
          simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 3 * r := by linarith
  have hz_re : a₀ ≤ z.re := by simp [z, hx.1]
  have hzq_re : a₀ ≤ (zpt q).re := by simp [zpt, q.2.1.1]
  have hlip_c : ‖companionStieltjesExt c H z - companionStieltjesExt c H (zpt q)‖ ≤
      L * ‖z - zpt q‖ :=
    norm_resolventTransform_sub_le_of_re_ge hμb hδ (by linarith) (by linarith)
  have hlip_0 : ‖companionStieltjesExt c₀ H₀ (zpt q) - companionStieltjesExt c₀ H₀ z‖ ≤
      L * ‖zpt q - z‖ :=
    norm_resolventTransform_sub_le_of_re_ge hμb₀ hδ (by linarith) (by linarith)
  have hLr : L * (3 * r) ≤ ε / 4 := by
    have hr1 : r ≤ ε / (12 * L) := min_le_left _ _
    have h1 : L * (3 * r) ≤ L * (3 * (ε / (12 * L))) := by gcongr
    have h2 : L * (3 * (ε / (12 * L))) = ε / 4 := by field_simp [hL.ne']; ring
    linarith
  have htri : companionStieltjesExt c H z - companionStieltjesExt c₀ H₀ z =
      (companionStieltjesExt c H z - companionStieltjesExt c H (zpt q)) +
      (companionStieltjesExt c H (zpt q) - companionStieltjesExt c₀ H₀ (zpt q)) +
      (companionStieltjesExt c₀ H₀ (zpt q) - companionStieltjesExt c₀ H₀ z) := by ring
  rw [htri]
  have hpt_lt := hpts_c q hqF
  have hnorm_sym : ‖zpt q - z‖ = ‖z - zpt q‖ := norm_sub_rev _ _
  calc ‖_‖
      ≤ ‖companionStieltjesExt c H z - companionStieltjesExt c H (zpt q)‖ +
          ‖companionStieltjesExt c H (zpt q) - companionStieltjesExt c₀ H₀ (zpt q)‖ +
          ‖companionStieltjesExt c₀ H₀ (zpt q) - companionStieltjesExt c₀ H₀ z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < L * ‖z - zpt q‖ + ε / 2 + L * ‖zpt q - z‖ := by linarith
    _ ≤ L * (3 * r) + ε / 2 + L * (3 * r) := by rw [hnorm_sym]; nlinarith [hL, hdz]
    _ ≤ ε / 4 + ε / 2 + ε / 4 := by linarith
    _ = ε := by ring

end FiniteBCFHelpers

/-! ### Master finite-BCF edge regularity window -/

section EdgeWindowBCF

private lemma norm_silversteinJ_kernel_sub_le' {u M₀ δ₀ : ℝ} (hu : 0 ≤ u) (hM₀ : 0 ≤ M₀)
    (hδ₀ : 0 < δ₀) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) u) {m₁ m₂ : ℂ}
    (hm₁ : ‖m₁‖ ≤ M₀) (hm₂ : ‖m₂‖ ≤ M₀)
    (hd₁ : δ₀ ≤ ‖1 + (t : ℂ) * m₁‖) (hd₂ : δ₀ ≤ ‖1 + (t : ℂ) * m₂‖) :
    ‖((t : ℂ) * m₁ / (1 + (t : ℂ) * m₁)) ^ 2 - ((t : ℂ) * m₂ / (1 + (t : ℂ) * m₂)) ^ 2‖ ≤
      (2 * u ^ 2 * M₀ / δ₀ ^ 3) * ‖m₁ - m₂‖ := by
  have hne1 : 1 + (t : ℂ) * m₁ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hd₁; linarith
  have hne2 : 1 + (t : ℂ) * m₂ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hd₂; linarith
  set a₁ : ℂ := (t : ℂ) * m₁ / (1 + (t : ℂ) * m₁)
  set a₂ : ℂ := (t : ℂ) * m₂ / (1 + (t : ℂ) * m₂)
  have hdiff : a₁ - a₂ = (t : ℂ) * (m₁ - m₂) / ((1 + (t : ℂ) * m₁) * (1 + (t : ℂ) * m₂)) := by
    dsimp only [a₁, a₂]; field_simp [hne1, hne2]; ring
  have ha1 : ‖a₁‖ ≤ u * M₀ / δ₀ := by
    dsimp only [a₁]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact div_le_div₀ (by positivity) (mul_le_mul ht.2 hm₁ (norm_nonneg _) hu) hδ₀ hd₁
  have ha2 : ‖a₂‖ ≤ u * M₀ / δ₀ := by
    dsimp only [a₂]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact div_le_div₀ (by positivity) (mul_le_mul ht.2 hm₂ (norm_nonneg _) hu) hδ₀ hd₂
  have hda : ‖a₁ - a₂‖ ≤ u * ‖m₁ - m₂‖ / δ₀ ^ 2 := by
    rw [hdiff, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    have hden : δ₀ ^ 2 ≤ ‖1 + (t : ℂ) * m₁‖ * ‖1 + (t : ℂ) * m₂‖ := by
      rw [sq]; exact mul_le_mul hd₁ hd₂ hδ₀.le (norm_nonneg _)
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))
      (sq_pos_of_pos hδ₀) hden
  have hsq : a₁ ^ 2 - a₂ ^ 2 = (a₁ + a₂) * (a₁ - a₂) := by ring
  rw [hsq, norm_mul]
  calc ‖a₁ + a₂‖ * ‖a₁ - a₂‖
      ≤ (‖a₁‖ + ‖a₂‖) * (u * ‖m₁ - m₂‖ / δ₀ ^ 2) :=
        mul_le_mul (norm_add_le _ _) hda (norm_nonneg _) (by positivity)
    _ ≤ (u * M₀ / δ₀ + u * M₀ / δ₀) * (u * ‖m₁ - m₂‖ / δ₀ ^ 2) := by gcongr
    _ = (2 * u ^ 2 * M₀ / δ₀ ^ 3) * ‖m₁ - m₂‖ := by ring

/-- **Master finite-BCF uniform edge regularity theorem**: for `0 < c₀`, `H₀` with
`upperSupportEdge H₀ ≤ u`, `max u (silversteinSpikeThreshold c₀ H₀) < x_a`,
`a₀ := silversteinPsi c₀ H₀ x_a ≤ b₀`, there exist positive constants `η₀, δ₀, c₁, M₀`, an open
neighborhood `U` of `[a₀, b₀] × [0, η₀]`, a finite BCF family `Φ`, and tolerances `ε_c, ε_Φ > 0`
such that for EVERY `(c, H)` in the neighborhood with `upperSupportEdge H ≤ u`,
`companionStieltjesExt c H` is holomorphic on `U`, real on `[a₀, b₀]`, bounded by `M₀`, and
satisfies `‖1 + t m(z)‖ ≥ δ₀` on `t ∈ [0, u]` and `‖1 - silversteinJ c H (m(z))‖ ≥ c₁` on `U`. -/
theorem exists_edge_window_bcf_bounds {c₀ u x_a b₀ : ℝ} (hc₀ : 0 < c₀)
    {H₀ : Measure ℝ} (hH₀ : IsCompactNonnegProbMeasure H₀)
    (hu : upperSupportEdge H₀ ≤ u)
    (hx_a : max u (silversteinSpikeThreshold c₀ H₀) < x_a)
    (hab : silversteinPsi c₀ H₀ x_a ≤ b₀) :
    let a₀ : ℝ := silversteinPsi c₀ H₀ x_a
    ∃ (η₀ δ₀ c₁ M₀ : ℝ) (U : Set ℂ) (Φ : Finset (ℝ →ᵇ ℝ)) (ε_c ε_Φ : ℝ),
      0 < η₀ ∧ 0 < δ₀ ∧ 0 < c₁ ∧ 0 < M₀ ∧ 0 < ε_c ∧ 0 < ε_Φ ∧ IsOpen U ∧
      (∀ x ∈ Icc a₀ b₀, ∀ y ∈ Icc (0 : ℝ) η₀, (x : ℂ) + (y : ℂ) * I ∈ U) ∧
      (∀ z ∈ U, a₀ / 2 ≤ z.re ∧ ‖z‖ ≤ b₀ + η₀ + 1) ∧
      ∀ {c : ℝ}, 0 ≤ c → ∀ {H : Measure ℝ}, IsCompactNonnegProbMeasure H →
        upperSupportEdge H ≤ u → |c - c₀| < ε_c →
        (∀ f ∈ Φ, |∫ t : ℝ, f t ∂H - ∫ t : ℝ, f t ∂H₀| < ε_Φ) →
        DifferentiableOn ℂ (companionStieltjesExt c H) U ∧
        (∀ x ∈ Icc a₀ b₀, (companionStieltjesExt c H (x : ℂ)).im = 0) ∧
        (∀ z ∈ U, ‖companionStieltjesExt c H z‖ ≤ M₀) ∧
        (∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) u, δ₀ ≤ ‖1 + (t : ℂ) * companionStieltjesExt c H z‖) ∧
        (∀ z ∈ U, c₁ ≤ ‖1 - silversteinJ c H (companionStieltjesExt c H z)‖) := by
  classical
  intro a₀
  have := hH₀.isProbabilityMeasure
  have hu_nn : 0 ≤ u := hH₀.upperSupportEdge_nonneg.trans hu
  have hx_a_u : u < x_a := (le_max_left _ _).trans_lt hx_a
  have hx_a_st : silversteinSpikeThreshold c₀ H₀ < x_a := (le_max_right _ _).trans_lt hx_a
  have hx_a_pos : 0 < x_a := hu_nn.trans_lt hx_a_u
  have ha₀_pos : 0 < a₀ := silversteinPsi_pos_of_gt_spikeThreshold hH₀ hc₀.le hx_a_st
  have ha₀_gt : generalizedMPBulkEdge c₀ H₀ < a₀ := by
    set x₁ : ℝ := (silversteinSpikeThreshold c₀ H₀ + x_a) / 2
    have hx₁_st : silversteinSpikeThreshold c₀ H₀ < x₁ := by dsimp only [x₁]; linarith
    have hx₁_lt : x₁ < x_a := by dsimp only [x₁]; linarith
    have hbdd : BddBelow (silversteinPsi c₀ H₀ '' Ioi (silversteinSpikeThreshold c₀ H₀)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨ξ, hξ, rfl⟩
      exact (silversteinPsi_pos_of_gt_spikeThreshold hH₀ hc₀.le hξ).le
    have hle : generalizedMPBulkEdge c₀ H₀ ≤ silversteinPsi c₀ H₀ x₁ := by
      rw [generalizedMPBulkEdge_def]
      exact csInf_le hbdd ⟨x₁, hx₁_st, rfl⟩
    exact hle.trans_lt (strictMonoOn_silversteinPsi_Ioi_spikeThreshold hH₀ hc₀.le hx₁_st hx_a_st
      hx₁_lt)
  have hJa : silversteinThresholdIntegral c₀ H₀ x_a < 1 :=
    silversteinThresholdIntegral_lt_one_of_gt_spikeThreshold hH₀ hc₀.le hx_a_st
  obtain ⟨δ, Φ_ub, εc_ub, εΦ_ub, hδ, hεc_ub, hεΦ_ub, hub_fn⟩ :=
    exists_bcf_nhds_upperSupportEdge_companion_le hc₀ hH₀ hu hx_a
  have hub₀ : upperSupportEdge (generalizedCompanionMPMeasure c₀ H₀) ≤ a₀ - δ :=
    hub_fn hc₀.le hH₀ hu (by simp [hεc_ub]) fun f _ ↦ by simp [hεΦ_ub]
  set δ₀ : ℝ := (1 - u / x_a) / 2
  have hδ₀ : 0 < δ₀ := by
    dsimp only [δ₀]; have : u / x_a < 1 := (div_lt_one hx_a_pos).mpr hx_a_u; linarith
  set c₁ : ℝ := (1 - silversteinThresholdIntegral c₀ H₀ x_a) / 3
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; linarith
  set M₀ : ℝ := (δ / 2)⁻¹
  have hM₀ : 0 < M₀ := inv_pos.mpr (half_pos hδ)
  set L : ℝ := (δ / 2)⁻¹ ^ 2
  have hL : 0 < L := sq_pos_of_pos (inv_pos.mpr (half_pos hδ))
  set L_J : ℝ := (c₀ + 1) * (2 * u ^ 2 * M₀ / δ₀ ^ 3) + 1
  have hLJ : 0 < L_J := by positivity
  set ε_m : ℝ := min (δ₀ / (u + 1)) (c₁ / L_J)
  have hε_m : 0 < ε_m := lt_min (by positivity) (by positivity)
  set r₀ : ℝ := min (min (δ / 4) (a₀ / 4)) (min (1 / 4) (ε_m / (12 * L)))
  have hr₀ : 0 < r₀ := by positivity
  set η₀ : ℝ := r₀
  have hη₀ : 0 < η₀ := hr₀
  let U : Set ℂ := {z : ℂ | a₀ - r₀ < z.re ∧ z.re < b₀ + r₀ ∧ -r₀ < z.im ∧ z.im < η₀ + r₀}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter <|
      (isOpen_lt Complex.continuous_re continuous_const).inter <|
        (isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)
  have hrect : ∀ x ∈ Icc a₀ b₀, ∀ y ∈ Icc (0 : ℝ) η₀, (x : ℂ) + (y : ℂ) * I ∈ U :=
    fun x hx y hy ↦ by
      simp only [U, Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, Complex.ofReal_im, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      exact ⟨by linarith [hx.1], by linarith [hx.2], by linarith [hy.1], by linarith [hy.2]⟩
  have hU_re_norm : ∀ z ∈ U, a₀ / 2 ≤ z.re ∧ ‖z‖ ≤ b₀ + η₀ + 1 := fun z hz ↦ by
    have hr_a : r₀ ≤ a₀ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hr_1 : r₀ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    refine ⟨by linarith [hz.1], ?_⟩
    have hre_le : |z.re| ≤ b₀ + r₀ := by
      rw [abs_le]; constructor <;> linarith [hz.1, hz.2.1, ha₀_pos, hab]
    have him_le : |z.im| ≤ η₀ + r₀ := by
      rw [abs_le]; constructor <;> linarith [hz.2.2.1, hz.2.2.2, hη₀]
    calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp
      _ ≤ (b₀ + r₀) + (η₀ + r₀) := by linarith
      _ ≤ b₀ + η₀ + 1 := by linarith
  have hreal0 : ∀ x ∈ Icc a₀ b₀,
      (∀ t ∈ Icc (0 : ℝ) u, 2 * δ₀ ≤ ‖1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ)‖) ∧
      3 * c₁ ≤ ‖1 - silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (x : ℂ))‖ := fun x hx ↦ by
    obtain ⟨ξ, hξ_gt, hpsi_ξ⟩ := exists_silversteinPsi_eq_of_gt_bulkEdge hH₀ hc₀
      (ha₀_gt.trans_le hx.1)
    have hx_le_ξ : x_a ≤ ξ := by
      by_contra! hlt
      have h1 := strictMonoOn_silversteinPsi_Ioi_spikeThreshold hH₀ hc₀.le hξ_gt hx_a_st hlt
      linarith [hx.1]
    have hξ_pos : 0 < ξ := hx_a_pos.trans_le hx_le_ξ
    have hm_eq : companionStieltjesExt c₀ H₀ (x : ℂ) = ((-ξ⁻¹ : ℝ) : ℂ) := by
      rw [← hpsi_ξ]; exact companionStieltjesExt_silversteinPsi_eq hH₀ hc₀ hξ_gt
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · rw [hm_eq]
      have hcast : (1 : ℂ) + (t : ℂ) * ((-ξ⁻¹ : ℝ) : ℂ) = ((1 - t / ξ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      have hdiv : t / ξ ≤ u / x_a := div_le_div₀ hu_nn ht.2 hx_a_pos hx_le_ξ
      have hpos : 0 ≤ 1 - t / ξ := by dsimp only [δ₀] at hδ₀; linarith
      rw [abs_of_nonneg hpos]; dsimp only [δ₀]; linarith
    · rw [hm_eq, silversteinJ_def]
      have hker : ∀ t ∈ Icc (0 : ℝ) u,
          ((t : ℂ) * ((-ξ⁻¹ : ℝ) : ℂ) / (1 + (t : ℂ) * ((-ξ⁻¹ : ℝ) : ℂ))) ^ 2 =
            (((t / (t - ξ)) ^ 2 : ℝ) : ℂ) := fun t ht ↦ by
        have hne : ξ - t ≠ 0 := (sub_pos.mpr (ht.2.trans_lt (hx_a_u.trans_le hx_le_ξ))).ne'
        have hξ' : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ_pos.ne'
        have hsub' : (ξ : ℂ) - (t : ℂ) ≠ 0 := by exact_mod_cast hne
        have hsub2' : (t : ℂ) - (ξ : ℂ) ≠ 0 := fun h ↦ hsub' (by linear_combination -h)
        push_cast
        have h1 : 1 + (t : ℂ) * -((ξ : ℂ)⁻¹) = ((ξ : ℂ) - (t : ℂ)) / (ξ : ℂ) := by
          field_simp [hξ']; ring
        rw [h1]
        have h2 : (t : ℂ) * -((ξ : ℂ)⁻¹) / (((ξ : ℂ) - (t : ℂ)) / (ξ : ℂ)) =
            (t : ℂ) / ((t : ℂ) - (ξ : ℂ)) := by
          field_simp [hξ', hsub', hsub2']; ring
        rw [h2]
      have hint_eq : ∫ t : ℝ, ((t : ℂ) * ((-ξ⁻¹ : ℝ) : ℂ) /
          (1 + (t : ℂ) * ((-ξ⁻¹ : ℝ) : ℂ))) ^ 2 ∂H₀ =
          ((∫ t : ℝ, (t / (t - ξ)) ^ 2 ∂H₀ : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        exact integral_congr_ae <| hH₀.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦
          hker t ⟨ht.1, ht.2.trans hu⟩
      rw [hint_eq]
      have hcast : (1 : ℂ) - (c₀ : ℂ) * ((∫ t : ℝ, (t / (t - ξ)) ^ 2 ∂H₀ : ℝ) : ℂ) =
          ((1 - silversteinThresholdIntegral c₀ H₀ ξ : ℝ) : ℂ) := by
        rw [silversteinThresholdIntegral_def]; push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      have hx_a_u₀ : upperSupportEdge H₀ < x_a := hu.trans_lt hx_a_u
      have hJ_le : silversteinThresholdIntegral c₀ H₀ ξ ≤ silversteinThresholdIntegral c₀ H₀ x_a :=
        antitoneOn_silversteinThresholdIntegral hH₀ hc₀.le hx_a_u₀
          (hx_a_u₀.trans_le hx_le_ξ) hx_le_ξ
      have hge : 3 * c₁ ≤ 1 - silversteinThresholdIntegral c₀ H₀ ξ := by dsimp only [c₁]; linarith
      rw [abs_of_nonneg (by linarith)]; exact hge
  have hμb₀ := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc₀.le hH₀
  have hm0_bd : ∀ x ∈ Icc a₀ b₀, ‖companionStieltjesExt c₀ H₀ (x : ℂ)‖ ≤ M₀ := fun x hx ↦
    norm_resolventTransform_le_of_re_ge hμb₀ (half_pos hδ) (by simp; linarith [hx.1])
  -- Finite-BCF uniform convergence of `silversteinJ c H (m₀(x))` on `Icc a₀ b₀`
  set r_x : ℝ := c₁ / (4 * L_J * L)
  have hr_x : 0 < r_x := by positivity
  have hcov_x : Icc a₀ b₀ ⊆ ⋃ x : Icc a₀ b₀, Metric.ball x.1 r_x := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hr_x⟩
  obtain ⟨Fx, hFx⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : Icc a₀ b₀ ↦ Metric.ball x.1 r_x) (fun _ ↦ Metric.isOpen_ball) hcov_x
  obtain ⟨Φ_J, εc_J, εΦ_J, hεc_J, hεΦ_J, hJ_Fx⟩ := bcf_nhds_finset_inter Fx
    (fun c H ↦ 0 ≤ c ∧ IsCompactNonnegProbMeasure H ∧ upperSupportEdge H ≤ u)
    (fun x c H ↦ ‖silversteinJ c H (companionStieltjesExt c₀ H₀ (x.1 : ℂ)) -
      silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (x.1 : ℂ))‖ < c₁ / 2)
    (c₀ := c₀) (H₀ := H₀) fun x _ ↦ by
      set m : ℂ := companionStieltjesExt c₀ H₀ (x.1 : ℂ)
      let clamp : ℝ → ℝ := fun t ↦ min (max t 0) u
      have hclamp_cont : Continuous clamp :=
        (continuous_id.max continuous_const).min continuous_const
      have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc (0 : ℝ) u := fun t ↦
        ⟨le_min (le_max_right t 0) hu_nn, min_le_right _ _⟩
      have hden_ge : ∀ t : ℝ, 2 * δ₀ ≤ ‖1 + (clamp t : ℂ) * m‖ := fun t ↦
        (hreal0 x.1 x.2).1 (clamp t) (hclamp_mem t)
      set Bk : ℝ := (u * M₀ / (2 * δ₀)) ^ 2
      have hker_bd : ∀ t : ℝ, ‖((clamp t : ℂ) * m / (1 + (clamp t : ℂ) * m)) ^ 2‖ ≤ Bk := fun t ↦ by
        rw [norm_pow, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hclamp_mem t).1]
        exact pow_le_pow_left₀ (by positivity)
          (div_le_div₀ (by positivity) (mul_le_mul (hclamp_mem t).2 (hm0_bd x.1 x.2)
            (norm_nonneg _) hu_nn) (by positivity) (hden_ge t)) 2
      have hker_cont : Continuous (fun t : ℝ ↦
          ((clamp t : ℂ) * m / (1 + (clamp t : ℂ) * m)) ^ 2) :=
        (((Complex.continuous_ofReal.comp hclamp_cont).mul continuous_const).div
          (continuous_const.add ((Complex.continuous_ofReal.comp hclamp_cont).mul continuous_const))
          fun t h ↦ by
            simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply] at h
            have := hden_ge t; rw [h, norm_zero] at this; linarith).pow 2
      obtain ⟨fRe, fIm, _, _, hsplit⟩ :=
        exists_pair_bcf_of_complex_bcf hker_cont hker_bd
      set εcx : ℝ := c₁ / (4 * (Bk + 1))
      set εΦx : ℝ := c₁ / (8 * (c₀ + 1))
      refine ⟨{fRe, fIm}, εcx, εΦx, by positivity, by positivity,
        fun c H ⟨hc, hH, hHu⟩ hcc hΦ ↦ ?_⟩
      have := hH.isProbabilityMeasure
      let g : ℝ → ℂ := fun t ↦ ((clamp t : ℂ) * m / (1 + (clamp t : ℂ) * m)) ^ 2
      have hJc : silversteinJ c H m = (c : ℂ) * ∫ t : ℝ, g t ∂H := by
        rw [silversteinJ_def]; congr 1
        exact integral_clamped_eq' hH hHu fun t ↦ ((t : ℂ) * m / (1 + (t : ℂ) * m)) ^ 2
      have hJ0 : silversteinJ c₀ H₀ m = (c₀ : ℂ) * ∫ t : ℝ, g t ∂H₀ := by
        rw [silversteinJ_def]; congr 1
        exact integral_clamped_eq' hH₀ hu fun t ↦ ((t : ℂ) * m / (1 + (t : ℂ) * m)) ^ 2
      rw [hJc, hJ0, show (c : ℂ) * ∫ t : ℝ, g t ∂H - (c₀ : ℂ) * ∫ t : ℝ, g t ∂H₀ =
          ((c - c₀ : ℝ) : ℂ) * (∫ t : ℝ, g t ∂H) +
            (c₀ : ℂ) * ((∫ t : ℝ, g t ∂H) - (∫ t : ℝ, g t ∂H₀)) by push_cast; ring]
      have hg_bd : ‖∫ t : ℝ, g t ∂H‖ ≤ Bk := by
        simpa [probReal_univ] using norm_integral_le_of_norm_le_const (ae_of_all H hker_bd)
      have hdiff_lt : ‖∫ t : ℝ, g t ∂H - ∫ t : ℝ, g t ∂H₀‖ < 2 * εΦx := by
        have h1 := hsplit H H₀ hH.isProbabilityMeasure hH₀.isProbabilityMeasure
        have hre := hΦ fRe (by simp); have him := hΦ fIm (by simp); linarith
      have ht1 : ‖((c - c₀ : ℝ) : ℂ) * (∫ t : ℝ, g t ∂H)‖ < c₁ / 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |c - c₀| * ‖∫ t : ℝ, g t ∂H‖
            ≤ |c - c₀| * (Bk + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ < εcx * (Bk + 1) := mul_lt_mul_of_pos_right hcc (by positivity)
          _ = c₁ / 4 := by dsimp only [εcx]; field_simp [(show Bk + 1 ≠ 0 by positivity)]
      have ht2 : ‖(c₀ : ℂ) * ((∫ t : ℝ, g t ∂H) - (∫ t : ℝ, g t ∂H₀))‖ < c₁ / 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc₀.le]
        calc c₀ * ‖∫ t : ℝ, g t ∂H - ∫ t : ℝ, g t ∂H₀‖
            ≤ (c₀ + 1) * ‖∫ t : ℝ, g t ∂H - ∫ t : ℝ, g t ∂H₀‖ := by gcongr; linarith
          _ < (c₀ + 1) * (2 * εΦx) := mul_lt_mul_of_pos_left hdiff_lt (by positivity)
          _ = c₁ / 4 := by dsimp only [εΦx]; field_simp [(show c₀ + 1 ≠ 0 by positivity)]; ring
      exact (norm_add_le _ _).trans_lt (by linarith)
  obtain ⟨_, Φ_m, εc_m, εΦ_m, _, hεc_m, hεΦ_m, _, hm_unif⟩ :=
    exists_bcf_nhds_uniform_companionStieltjesExt_sub_lt hc₀ hH₀ hu hx_a hab hη₀ (half_pos hε_m)
  let Φ_tot : Finset (ℝ →ᵇ ℝ) := (Φ_ub ∪ Φ_m) ∪ Φ_J
  let εc_tot : ℝ := min (min εc_ub εc_m) (min εc_J 1)
  let εΦ_tot : ℝ := min (min εΦ_ub εΦ_m) εΦ_J
  refine ⟨η₀, δ₀, c₁, M₀, U, Φ_tot, εc_tot, εΦ_tot, hη₀, hδ₀, hc₁, hM₀,
    lt_min (lt_min hεc_ub hεc_m) (lt_min hεc_J zero_lt_one),
    lt_min (lt_min hεΦ_ub hεΦ_m) hεΦ_J, hU_open, hrect, hU_re_norm,
    fun {c} hc {H} hH hHu hcc hΦ ↦ ?_⟩
  have hcc_ub : |c - c₀| < εc_ub := hcc.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hcc_m : |c - c₀| < εc_m := hcc.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hcc_J : |c - c₀| < εc_J := hcc.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hcc_1 : c ≤ c₀ + 1 := by
    have : |c - c₀| < 1 := hcc.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith [(abs_lt.mp this).2]
  have hΦ_ub : ∀ f ∈ Φ_ub, |∫ t : ℝ, f t ∂H - ∫ t : ℝ, f t ∂H₀| < εΦ_ub := fun f hf ↦
    (hΦ f (Finset.mem_union_left _ (Finset.mem_union_left _ hf))).trans_le
      ((min_le_left _ _).trans (min_le_left _ _))
  have hΦ_m : ∀ f ∈ Φ_m, |∫ t : ℝ, f t ∂H - ∫ t : ℝ, f t ∂H₀| < εΦ_m := fun f hf ↦
    (hΦ f (Finset.mem_union_left _ (Finset.mem_union_right _ hf))).trans_le
      ((min_le_left _ _).trans (min_le_right _ _))
  have hΦ_J : ∀ f ∈ Φ_J, |∫ t : ℝ, f t ∂H - ∫ t : ℝ, f t ∂H₀| < εΦ_J := fun f hf ↦
    (hΦ f (Finset.mem_union_right _ hf)).trans_le (min_le_right _ _)
  have hubk : upperSupportEdge (generalizedCompanionMPMeasure c H) ≤ a₀ - δ :=
    hub_fn hc hH hHu hcc_ub hΦ_ub
  have hmk := (hm_unif hc hH hHu hcc_m hΦ_m).2
  have hFx_k := hJ_Fx c H ⟨hc, hH, hHu⟩ hcc_J hΦ_J
  have hJk : ∀ x ∈ Icc a₀ b₀,
      ‖silversteinJ c H (companionStieltjesExt c₀ H₀ (x : ℂ)) -
        silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (x : ℂ))‖ < c₁ := fun x hx ↦ by
    obtain ⟨q, hqF, hdist⟩ := Set.mem_iUnion₂.mp (hFx hx)
    have hxq : |x - q.1| < r_x := by simpa [Real.dist_eq, Metric.mem_ball] using hdist
    have hdm : ‖companionStieltjesExt c₀ H₀ (x : ℂ) - companionStieltjesExt c₀ H₀ (q.1 : ℂ)‖ ≤
        L * r_x := by
      have h1 := norm_resolventTransform_sub_le_of_re_ge hμb₀ (half_pos hδ)
        (z₁ := (x : ℂ)) (z₂ := (q.1 : ℂ)) (by simp; linarith [hx.1]) (by simp; linarith [q.2.1])
      have hnorm : ‖(x : ℂ) - (q.1 : ℂ)‖ = |x - q.1| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hxq.le hL.le)
    have hJ_lip : ∀ (c' : ℝ) (H' : Measure ℝ) (hH' : IsCompactNonnegProbMeasure H'),
        0 ≤ c' → c' ≤ c₀ + 1 → upperSupportEdge H' ≤ u →
        ‖silversteinJ c' H' (companionStieltjesExt c₀ H₀ (x : ℂ)) -
          silversteinJ c' H' (companionStieltjesExt c₀ H₀ (q.1 : ℂ))‖ ≤
          L_J * (L * r_x) := fun c' H' hH' hc'0 hc'1 hH'u ↦ by
      have := hH'.isProbabilityMeasure
      rw [silversteinJ_def, silversteinJ_def, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hc'0]
      have hint_m : ∀ (y' : ℝ) (hy' : y' ∈ Icc a₀ b₀),
          Integrable (fun t : ℝ ↦ ((t : ℂ) * companionStieltjesExt c₀ H₀ (y' : ℂ) /
            (1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (y' : ℂ))) ^ 2) H' := fun y' hy' ↦
        hH'.integrable_of_continuousOn <| (ContinuousOn.div
          (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
          (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
          fun t ht h ↦ by
            simp only [Pi.add_apply, Pi.mul_apply] at h
            have h1 := (hreal0 y' hy').1 t ⟨ht.1, ht.2.trans hH'u⟩
            rw [h, norm_zero] at h1; linarith).pow 2
      rw [← integral_sub (hint_m x hx) (hint_m q.1 q.2)]
      have hbd_ae : ∀ᵐ t : ℝ ∂H',
          ‖((t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ) /
              (1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ))) ^ 2 -
            ((t : ℂ) * companionStieltjesExt c₀ H₀ (q.1 : ℂ) /
              (1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (q.1 : ℂ))) ^ 2‖ ≤
            (2 * u ^ 2 * M₀ / δ₀ ^ 3) * (L * r_x) :=
        hH'.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ by
          have htu : t ∈ Icc (0 : ℝ) u := ⟨ht.1, ht.2.trans hH'u⟩
          have h1 := norm_silversteinJ_kernel_sub_le' hu_nn hM₀.le hδ₀ htu
            (hm0_bd x hx) (hm0_bd q.1 q.2)
            (by linarith [(hreal0 x hx).1 t htu]) (by linarith [(hreal0 q.1 q.2).1 t htu])
          exact h1.trans (mul_le_mul_of_nonneg_left hdm (by positivity))
      have hint_le : ‖∫ t : ℝ, (((t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ) /
            (1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ))) ^ 2 -
          ((t : ℂ) * companionStieltjesExt c₀ H₀ (q.1 : ℂ) /
            (1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (q.1 : ℂ))) ^ 2) ∂H'‖ ≤
          (2 * u ^ 2 * M₀ / δ₀ ^ 3) * (L * r_x) := by
        simpa [probReal_univ] using norm_integral_le_of_norm_le_const hbd_ae
      calc c' * ‖∫ t : ℝ, _ ∂H'‖
          ≤ (c₀ + 1) * ((2 * u ^ 2 * M₀ / δ₀ ^ 3) * (L * r_x)) :=
            mul_le_mul hc'1 hint_le (norm_nonneg _) (by positivity)
        _ ≤ L_J * (L * r_x) := by dsimp only [L_J]; nlinarith [mul_nonneg hL.le hr_x.le]
    have h1 := hJ_lip c H hH hc hcc_1 hHu
    have h2 := hJ_lip c₀ H₀ hH₀ hc₀.le (by linarith) hu
    have h3 := hFx_k q hqF
    have hLrx : L_J * (L * r_x) = c₁ / 4 := by dsimp only [r_x]; field_simp [hLJ.ne', hL.ne']
    have htri : silversteinJ c H (companionStieltjesExt c₀ H₀ (x : ℂ)) -
          silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (x : ℂ)) =
        (silversteinJ c H (companionStieltjesExt c₀ H₀ (x : ℂ)) -
          silversteinJ c H (companionStieltjesExt c₀ H₀ (q.1 : ℂ))) +
        (silversteinJ c H (companionStieltjesExt c₀ H₀ (q.1 : ℂ)) -
          silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (q.1 : ℂ))) -
        (silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (x : ℂ)) -
          silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (q.1 : ℂ))) := by ring
    rw [htri]
    calc ‖_‖ ≤ ‖silversteinJ c H (companionStieltjesExt c₀ H₀ (x : ℂ)) -
            silversteinJ c H (companionStieltjesExt c₀ H₀ (q.1 : ℂ))‖ +
          ‖silversteinJ c H (companionStieltjesExt c₀ H₀ (q.1 : ℂ)) -
            silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (q.1 : ℂ))‖ +
          ‖silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (x : ℂ)) -
            silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (q.1 : ℂ))‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < c₁ / 4 + c₁ / 2 + c₁ / 4 := by linarith
      _ = c₁ := by ring
  have hμbk := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc hH
  have hU_re_gt : ∀ z ∈ U, upperSupportEdge (generalizedCompanionMPMeasure c H) + δ / 2 ≤ z.re :=
    fun z hz ↦ by
      have hr_d : r₀ ≤ δ / 4 := (min_le_left _ _).trans (min_le_left _ _)
      linarith [hubk, hz.1, hr_d, hδ]
  have hhol : DifferentiableOn ℂ (companionStieltjesExt c H) U :=
    (differentiableOn_resolventTransform_rightHalf hμbk).mono fun z hz ↦ by
      change upperSupportEdge (generalizedCompanionMPMeasure c H) < z.re
      linarith [hU_re_gt z hz, hδ]
  have hreal_k : ∀ x ∈ Icc a₀ b₀, (companionStieltjesExt c H (x : ℂ)).im = 0 :=
    fun x _ ↦ im_companionStieltjesExt_ofReal_eq_zero c H x
  have hnorm_k : ∀ z ∈ U, ‖companionStieltjesExt c H z‖ ≤ M₀ := fun z hz ↦
    norm_resolventTransform_le_of_re_ge hμbk (half_pos hδ) (hU_re_gt z hz)
  have hproj : ∀ z ∈ U, ∃ x ∈ Icc a₀ b₀,
      ‖companionStieltjesExt c H z - companionStieltjesExt c₀ H₀ (x : ℂ)‖ ≤ ε_m := fun z hz ↦ by
    set x : ℝ := min (max z.re a₀) b₀
    have hx : x ∈ Icc a₀ b₀ := ⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩
    refine ⟨x, hx, ?_⟩
    have hre_dist : |z.re - x| ≤ r₀ := by
      dsimp only [x]
      by_cases h1 : z.re < a₀
      · rw [max_eq_right h1.le, min_eq_left hab, abs_le]; constructor <;> linarith [hz.1, h1]
      · push Not at h1; rw [max_eq_left h1]
        by_cases h2 : z.re ≤ b₀
        · rw [min_eq_left h2, sub_self, abs_zero]; exact hr₀.le
        · push Not at h2; rw [min_eq_right h2.le, abs_le]; constructor <;> linarith [hz.2.1, h2]
    have him_dist : |z.im| ≤ 2 * r₀ := by
      rw [abs_le]; constructor <;> linarith [hz.2.2.1, hz.2.2.2, hη₀]
    have hdz : ‖z - (x : ℂ)‖ ≤ 3 * r₀ := by
      have hsub : z - (x : ℂ) = ((z.re - x : ℝ) : ℂ) + (z.im : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [hsub]
      calc ‖((z.re - x : ℝ) : ℂ) + (z.im : ℂ) * I‖
          ≤ ‖((z.re - x : ℝ) : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
        _ = |z.re - x| + |z.im| := by
            simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 3 * r₀ := by linarith
    have hlip := norm_resolventTransform_sub_le_of_re_ge hμbk (half_pos hδ)
      (hU_re_gt z hz) (hU_re_gt (x : ℂ) (by simpa using hrect x hx 0 ⟨le_rfl, hη₀.le⟩))
    rw [← companionStieltjesExt_def, ← companionStieltjesExt_def] at hlip
    have hpt := hmk x hx 0 ⟨le_rfl, hη₀.le⟩
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hpt
    have hLr : L * (3 * r₀) ≤ ε_m / 2 := by
      have hr_e : r₀ ≤ ε_m / (12 * L) := (min_le_right _ _).trans (min_le_right _ _)
      have h1 : L * (3 * r₀) ≤ L * (3 * (ε_m / (12 * L))) := by gcongr
      have h2 : L * (3 * (ε_m / (12 * L))) = ε_m / 4 := by field_simp [hL.ne']; ring
      linarith
    have hLdz : L * ‖z - (x : ℂ)‖ ≤ L * (3 * r₀) := mul_le_mul_of_nonneg_left hdz hL.le
    dsimp only [L] at hLdz
    calc ‖companionStieltjesExt c H z - companionStieltjesExt c₀ H₀ (x : ℂ)‖
        ≤ ‖companionStieltjesExt c H z - companionStieltjesExt c H (x : ℂ)‖ +
            ‖companionStieltjesExt c H (x : ℂ) - companionStieltjesExt c₀ H₀ (x : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L * (3 * r₀) + ε_m / 2 := by dsimp only [L]; linarith
      _ ≤ ε_m := by linarith
  have hden_k : ∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) u,
      δ₀ ≤ ‖1 + (t : ℂ) * companionStieltjesExt c H z‖ := fun z hz t ht ↦ by
    obtain ⟨x, hx, hdiff⟩ := hproj z hz
    have h0 := (hreal0 x hx).1 t ht
    have hpert : ‖(1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ)) -
        (1 + (t : ℂ) * companionStieltjesExt c H z)‖ ≤ δ₀ := by
      have hrew : (1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ)) -
          (1 + (t : ℂ) * companionStieltjesExt c H z) =
          -((t : ℂ) * (companionStieltjesExt c H z -
            companionStieltjesExt c₀ H₀ (x : ℂ))) := by ring
      rw [hrew, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hε1 : ε_m ≤ δ₀ / (u + 1) := min_le_left _ _
      calc t * ‖companionStieltjesExt c H z - companionStieltjesExt c₀ H₀ (x : ℂ)‖
          ≤ u * ε_m := mul_le_mul ht.2 hdiff (norm_nonneg _) hu_nn
        _ ≤ u * (δ₀ / (u + 1)) := by gcongr
        _ ≤ (u + 1) * (δ₀ / (u + 1)) := by gcongr; linarith
        _ = δ₀ := mul_div_cancel₀ δ₀ (by positivity)
    have hrev := norm_sub_norm_le (1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ))
      (1 + (t : ℂ) * companionStieltjesExt c H z)
    linarith
  have hJ_k : ∀ z ∈ U, c₁ ≤ ‖1 - silversteinJ c H (companionStieltjesExt c H z)‖ := fun z hz ↦ by
    obtain ⟨x, hx, hdiff⟩ := hproj z hz
    have h0 := (hreal0 x hx).2
    have hJ_x := hJk x hx
    have hJ_lip : ‖silversteinJ c H (companionStieltjesExt c H z) -
        silversteinJ c H (companionStieltjesExt c₀ H₀ (x : ℂ))‖ ≤ c₁ := by
      have := hH.isProbabilityMeasure
      rw [silversteinJ_def, silversteinJ_def, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hc]
      have hint1 : Integrable (fun t : ℝ ↦ ((t : ℂ) * companionStieltjesExt c H z /
          (1 + (t : ℂ) * companionStieltjesExt c H z)) ^ 2) H :=
        hH.integrable_of_continuousOn <| (ContinuousOn.div
          (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
          (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
          fun t ht h ↦ by
            simp only [Pi.add_apply, Pi.mul_apply] at h
            have h1 := hden_k z hz t ⟨ht.1, ht.2.trans hHu⟩
            rw [h, norm_zero] at h1; linarith).pow 2
      have hint2 : Integrable (fun t : ℝ ↦ ((t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ) /
          (1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ))) ^ 2) H :=
        hH.integrable_of_continuousOn <| (ContinuousOn.div
          (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
          (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
          fun t ht h ↦ by
            simp only [Pi.add_apply, Pi.mul_apply] at h
            have h1 := (hreal0 x hx).1 t ⟨ht.1, ht.2.trans hHu⟩
            rw [h, norm_zero] at h1; linarith).pow 2
      rw [← integral_sub hint1 hint2]
      have hbd_ae : ∀ᵐ t : ℝ ∂H,
          ‖((t : ℂ) * companionStieltjesExt c H z /
              (1 + (t : ℂ) * companionStieltjesExt c H z)) ^ 2 -
            ((t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ) /
              (1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ))) ^ 2‖ ≤
            (2 * u ^ 2 * M₀ / δ₀ ^ 3) * ε_m :=
        hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ by
          have htu : t ∈ Icc (0 : ℝ) u := ⟨ht.1, ht.2.trans hHu⟩
          have h1 := norm_silversteinJ_kernel_sub_le' hu_nn hM₀.le hδ₀ htu
            (hnorm_k z hz) (hm0_bd x hx)
            (hden_k z hz t htu) (by linarith [(hreal0 x hx).1 t htu])
          exact h1.trans (mul_le_mul_of_nonneg_left hdiff (by positivity))
      have hint_le : ‖∫ t : ℝ, (((t : ℂ) * companionStieltjesExt c H z /
            (1 + (t : ℂ) * companionStieltjesExt c H z)) ^ 2 -
          ((t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ) /
            (1 + (t : ℂ) * companionStieltjesExt c₀ H₀ (x : ℂ))) ^ 2) ∂H‖ ≤
          (2 * u ^ 2 * M₀ / δ₀ ^ 3) * ε_m := by
        simpa [probReal_univ] using norm_integral_le_of_norm_le_const hbd_ae
      have hε2 : ε_m ≤ c₁ / L_J := min_le_right _ _
      calc c * ‖∫ t : ℝ, _ ∂H‖
          ≤ (c₀ + 1) * ((2 * u ^ 2 * M₀ / δ₀ ^ 3) * ε_m) :=
            mul_le_mul hcc_1 hint_le (norm_nonneg _) (by positivity)
        _ ≤ L_J * ε_m := by dsimp only [L_J]; nlinarith [hε_m]
        _ ≤ L_J * (c₁ / L_J) := by gcongr
        _ = c₁ := mul_div_cancel₀ c₁ hLJ.ne'
    have htot : ‖(1 - silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (x : ℂ))) -
        (1 - silversteinJ c H (companionStieltjesExt c H z))‖ ≤ 2 * c₁ := by
      have hrew : (1 - silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (x : ℂ))) -
          (1 - silversteinJ c H (companionStieltjesExt c H z)) =
          (silversteinJ c H (companionStieltjesExt c H z) -
            silversteinJ c H (companionStieltjesExt c₀ H₀ (x : ℂ))) +
          (silversteinJ c H (companionStieltjesExt c₀ H₀ (x : ℂ)) -
            silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (x : ℂ))) := by ring
      rw [hrew]
      exact (norm_add_le _ _).trans (by linarith)
    have hrev := norm_sub_norm_le
      (1 - silversteinJ c₀ H₀ (companionStieltjesExt c₀ H₀ (x : ℂ)))
      (1 - silversteinJ c H (companionStieltjesExt c H z))
    linarith
  exact ⟨hhol, hreal_k, hnorm_k, hden_k, hJ_k⟩

end EdgeWindowBCF

/-! ### Product measurability, `IndepFun` conditioning, and Helly–Bray BCF transfer -/

section MeasurabilityAndIndep

/-- The CFC matrix square root `CFC.sqrt : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ`
is Borel measurable. -/
theorem measurable_matrix_sqrt {p : ℕ} :
    Measurable (CFC.sqrt : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) := by
  classical
  have hpiece : (CFC.sqrt : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) =
      {A : Matrix (Fin p) (Fin p) ℝ | 0 ≤ A}.piecewise (cfc Real.sqrt) 0 := by
    ext1 A
    by_cases hA : 0 ≤ A
    · have hm : A ∈ {A : Matrix (Fin p) (Fin p) ℝ | 0 ≤ A} := hA
      rw [Set.piecewise_eq_of_mem _ _ _ hm, CFC.sqrt_eq_real_sqrt A hA, cfcₙ_eq_cfc]
    · have hm : A ∉ {A : Matrix (Fin p) (Fin p) ℝ | 0 ≤ A} := hA
      rw [Set.piecewise_eq_of_notMem _ _ _ hm, Pi.zero_apply, CFC.sqrt_of_not_nonneg hA]
  rw [hpiece]
  exact Measurable.piecewise (isClosed_le continuous_const continuous_id).measurableSet
    (TauCeti.measurable_matrix_cfc Real.continuous_sqrt) measurable_const

/-- Joint Borel measurability of `(A, Z) ↦ Matrix.anisotropicSampleCovariance A Z`. -/
theorem measurable_anisotropicSampleCovariance_prod {p n : ℕ} :
    Measurable (fun x : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin n) ℝ ↦
      Matrix.anisotropicSampleCovariance x.1 x.2) := by
  have hS : Measurable (fun Z : Matrix (Fin p) (Fin n) ℝ ↦ Matrix.sampleCovariance Z) := by
    rw [Matrix.measurable_iff]
    intro i j
    simp only [Matrix.sampleCovariance_apply]
    exact (Finset.measurable_sum _ fun k _ ↦
      (Matrix.measurable_apply (i := i) (j := k)).mul
        (Matrix.measurable_apply (i := j) (j := k))).const_mul _
  have hsqrt : Measurable (fun x : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin n) ℝ ↦
      CFC.sqrt x.1) := measurable_matrix_sqrt.comp measurable_fst
  have hcov : Measurable (fun x : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin n) ℝ ↦
      Matrix.sampleCovariance x.2) := hS.comp measurable_snd
  have heq : (fun x : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin n) ℝ ↦
      Matrix.anisotropicSampleCovariance x.1 x.2) =
      fun x ↦ CFC.sqrt x.1 * Matrix.sampleCovariance x.2 * CFC.sqrt x.1 := funext fun x ↦
    Matrix.anisotropicSampleCovariance_def x.1 x.2
  rw [heq]
  exact TauCeti.measurable_matrix_mul.comp
    ((TauCeti.measurable_matrix_mul.comp (hsqrt.prodMk hcov)).prodMk hsqrt)

/-- Totalized `j`-th decreasing eigenvalue of a real square matrix (0 if non-Hermitian). -/
@[expose] def hermNthEigenvalue {p : ℕ} (j : ℕ) (A : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  if hA : A.IsHermitian then hA.nthEigenvalue j else 0

/-- Definitional formula for `hermNthEigenvalue`. -/
theorem hermNthEigenvalue_def {p : ℕ} (j : ℕ) (A : Matrix (Fin p) (Fin p) ℝ) :
    hermNthEigenvalue j A = if hA : A.IsHermitian then hA.nthEigenvalue j else 0 := rfl

/-- Totalized `j`-th eigenvalue is Borel measurable on all real square matrices. -/
theorem measurable_hermNthEigenvalue {p : ℕ} (j : ℕ) :
    Measurable (hermNthEigenvalue (p := p) j) := by
  classical
  by_cases hj : j < p
  · have hclosed : IsClosed {A : Matrix (Fin p) (Fin p) ℝ | A.IsHermitian} :=
      isClosed_eq (by fun_prop) continuous_id
    have hcont : ContinuousOn (hermNthEigenvalue (p := p) j)
        {A : Matrix (Fin p) (Fin p) ℝ | A.IsHermitian} := by
      have hsub : Continuous (fun A : {A : Matrix (Fin p) (Fin p) ℝ // A.IsHermitian} ↦
          A.2.eigenvalues₀ ⟨j, by simpa using hj⟩) := by
        simpa only [Function.comp_def] using
          (continuous_apply (⟨j, by simpa using hj⟩ : Fin (Fintype.card (Fin p)))).comp
            (Matrix.continuous_eigenvalues₀ (n := Fin p) (𝕜 := ℝ))
      rw [continuousOn_iff_continuous_domRestrict]
      refine hsub.congr fun A ↦ ?_
      rw [Set.domRestrict_apply, hermNthEigenvalue_def, dite_eq_left A.2,
        A.2.nthEigenvalue_of_lt (by simpa using hj)]
    have hpiece : hermNthEigenvalue (p := p) j =
        {A : Matrix (Fin p) (Fin p) ℝ | A.IsHermitian}.piecewise
          (hermNthEigenvalue (p := p) j) 0 := by
      ext1 A
      by_cases hA : A.IsHermitian
      · have hm : A ∈ {A : Matrix (Fin p) (Fin p) ℝ | A.IsHermitian} := hA
        rw [Set.piecewise_eq_of_mem _ _ _ hm]
      · have hm : A ∉ {A : Matrix (Fin p) (Fin p) ℝ | A.IsHermitian} := hA
        rw [Set.piecewise_eq_of_notMem _ _ _ hm, Pi.zero_apply, hermNthEigenvalue_def,
          dite_eq_right hA]
    rw [hpiece]
    exact hcont.measurable_piecewise continuousOn_const hclosed.measurableSet
  · have hzero : hermNthEigenvalue (p := p) j = fun _ ↦ 0 := funext fun A ↦ by
      rw [hermNthEigenvalue_def]
      split_ifs with hA
      · exact hA.nthEigenvalue_of_le (by simpa using not_lt.mp hj)
      · rfl
    rw [hzero]; exact measurable_const

/-- Totalized empirical spectral integral of a bounded continuous real function `f`
(`0` if non-Hermitian). -/
@[expose] def spectralIntegral {p : ℕ} [Nonempty (Fin p)] (f : ℝ →ᵇ ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  if hA : A.IsHermitian then ∫ t : ℝ, f t ∂(A.spectralMeasure hA : Measure ℝ) else 0

/-- Definitional formula for `spectralIntegral`. -/
theorem spectralIntegral_def {p : ℕ} [Nonempty (Fin p)] (f : ℝ →ᵇ ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) :
    spectralIntegral f A =
      if hA : A.IsHermitian then ∫ t : ℝ, f t ∂(A.spectralMeasure hA : Measure ℝ) else 0 := rfl

/-- Totalized empirical spectral integral of a bounded continuous real function is measurable. -/
theorem measurable_spectralIntegral {p : ℕ} [Nonempty (Fin p)] (f : ℝ →ᵇ ℝ) :
    Measurable (spectralIntegral (p := p) f) := by
  classical
  have hsum : spectralIntegral (p := p) f =
      {A : Matrix (Fin p) (Fin p) ℝ | A.IsHermitian}.piecewise
        (fun A ↦ (p : ℝ)⁻¹ * ∑ i : Fin p, f (hermNthEigenvalue i.val A)) 0 := by
    ext1 A
    by_cases hA : A.IsHermitian
    · have hm : A ∈ {A : Matrix (Fin p) (Fin p) ℝ | A.IsHermitian} := hA
      rw [Set.piecewise_eq_of_mem _ _ _ hm, spectralIntegral_def, dite_eq_left hA]
      rw [Matrix.integral_spectralMeasure, Fintype.card_fin, smul_eq_mul]
      congr 1
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
      let e' : Fin (Fintype.card (Fin p)) ≃ Fin p := finCongr (Fintype.card_fin p)
      rw [← Equiv.sum_comp e]
      refine Fintype.sum_equiv e' _ _ fun i ↦ ?_
      have hi : (e' i).val < Fintype.card (Fin p) := by simpa [e'] using i.isLt
      rw [hermNthEigenvalue_def, dite_eq_left hA, hA.nthEigenvalue_of_lt hi]
      have hval : (⟨(e' i).val, hi⟩ : Fin (Fintype.card (Fin p))) = i := by
        ext; simp [e']
      rw [hval]
      simp only [e, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
    · have hm : A ∉ {A : Matrix (Fin p) (Fin p) ℝ | A.IsHermitian} := hA
      rw [Set.piecewise_eq_of_notMem _ _ _ hm, Pi.zero_apply, spectralIntegral_def,
        dite_eq_right hA]
  rw [hsum]
  have hclosed : IsClosed {A : Matrix (Fin p) (Fin p) ℝ | A.IsHermitian} :=
    isClosed_eq (by fun_prop) continuous_id
  have hm_sum : Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦
      (p : ℝ)⁻¹ * ∑ i : Fin p, f (hermNthEigenvalue i.val A)) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      f.continuous.measurable.comp (measurable_hermNthEigenvalue i.val)).const_mul _
  exact Measurable.piecewise hclosed.measurableSet hm_sum measurable_const

/-- Joint Borel measurability of the `j`-th eigenvalue of `Matrix.anisotropicSampleCovariance`. -/
theorem measurable_nthEigenvalue_anisotropicSampleCovariance_prod {p n : ℕ} (j : ℕ) :
    Measurable (fun x : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin n) ℝ ↦
      (Matrix.isHermitian_anisotropicSampleCovariance x.1 x.2).nthEigenvalue j) := by
  have heq : (fun x : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin n) ℝ ↦
      (Matrix.isHermitian_anisotropicSampleCovariance x.1 x.2).nthEigenvalue j) =
      fun x ↦ hermNthEigenvalue j (Matrix.anisotropicSampleCovariance x.1 x.2) := funext fun x ↦ by
    rw [hermNthEigenvalue_def,
      dite_eq_left (Matrix.isHermitian_anisotropicSampleCovariance x.1 x.2)]
  rw [heq]
  exact (measurable_hermNthEigenvalue j).comp measurable_anisotropicSampleCovariance_prod

/-- Joint Borel measurability of the `ℓ²` operator norm of `Matrix.anisotropicSampleCovariance`. -/
theorem measurable_l2_opNorm_anisotropicSampleCovariance_prod {p n : ℕ} :
    Measurable (fun x : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin n) ℝ ↦
      ‖Matrix.anisotropicSampleCovariance x.1 x.2‖) := by
  have heq : (fun x : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin n) ℝ ↦
      ‖Matrix.anisotropicSampleCovariance x.1 x.2‖) =
      fun x ↦ (Matrix.isHermitian_anisotropicSampleCovariance x.1 x.2).nthEigenvalue 0 :=
    funext fun x ↦
      (Matrix.posSemidef_anisotropicSampleCovariance x.1 x.2).l2_opNorm_eq_nthEigenvalue_zero
  rw [heq]
  exact measurable_nthEigenvalue_anisotropicSampleCovariance_prod 0

/-- Joint Borel measurability of the empirical resolvent transform of
`Matrix.anisotropicSampleCovariance` at any non-real `z`. -/
theorem measurable_resolventTransform_anisotropicSampleCovariance_prod {p n : ℕ} [Nonempty (Fin p)]
    {z : ℂ} (hz : z.im ≠ 0) :
    Measurable (fun x : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin n) ℝ ↦
      resolventTransform
        ((Matrix.anisotropicSampleCovariance x.1 x.2).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance x.1 x.2) : Measure ℝ) z) := by
  have heq : (fun x : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin n) ℝ ↦
      resolventTransform
        ((Matrix.anisotropicSampleCovariance x.1 x.2).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance x.1 x.2) : Measure ℝ) z) =
      fun x ↦ ((p : ℂ)⁻¹) *
        (ofRealMat (Matrix.anisotropicSampleCovariance x.1 x.2) - z • 1)⁻¹.trace := funext fun x ↦
    resolventTransform_spectralMeasure_real
      (Matrix.isHermitian_anisotropicSampleCovariance x.1 x.2) hz
  rw [heq]
  have hofReal : Measurable (ofRealMat : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℂ) := by
    rw [Matrix.measurable_iff]
    intro i j
    exact Complex.continuous_ofReal.measurable.comp (Matrix.measurable_apply (i := i) (j := j))
  have hsub : Measurable (fun x : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin n) ℝ ↦
      ofRealMat (Matrix.anisotropicSampleCovariance x.1 x.2) -
        z • (1 : Matrix (Fin p) (Fin p) ℂ)) :=
    (hofReal.comp measurable_anisotropicSampleCovariance_prod).sub measurable_const
  have hinv : Measurable (fun x : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin n) ℝ ↦
      (ofRealMat (Matrix.anisotropicSampleCovariance x.1 x.2) - z • 1)⁻¹) :=
    TauCeti.measurable_matrix_inv.comp hsub
  have htr : Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M.trace) := by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ Matrix.measurable_apply (i := i) (j := i)
  exact (htr.comp hinv).const_mul _

/-- **`IndepFun` conditioning bound**: if `T` and `Z` are independent, `Bad` and `G` are
measurable, and `P {(a, Z ω) ∈ Bad} ≤ δ` for every `a ∈ G`, then
`P {(T ω, Z ω) ∈ Bad} ≤ P {T ω ∉ G} + δ`. -/
theorem measure_bad_le_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → α} {Z : Ω → β} (hT : AEMeasurable T P) (hZ : AEMeasurable Z P)
    (hInd : IndepFun T Z P) {Bad : Set (α × β)} (hBad : MeasurableSet Bad)
    {G : Set α} (hG_meas : MeasurableSet G) {δ : ℝ≥0∞}
    (hG : ∀ a ∈ G, P {ω | (a, Z ω) ∈ Bad} ≤ δ) :
    P {ω | (T ω, Z ω) ∈ Bad} ≤ P {ω | T ω ∉ G} + δ := by
  have hprod : P.map (fun ω ↦ (T ω, Z ω)) = (P.map T).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hT hZ).mp hInd
  have hLHS : P {ω | (T ω, Z ω) ∈ Bad} =
      ∫⁻ a, (P.map Z) (Prod.mk a ⁻¹' Bad) ∂(P.map T) := by
    calc P {ω | (T ω, Z ω) ∈ Bad}
        = (P.map (fun ω ↦ (T ω, Z ω))) Bad :=
          (Measure.map_apply_of_aemeasurable (hT.prodMk hZ) hBad).symm
      _ = ((P.map T).prod (P.map Z)) Bad := by rw [hprod]
      _ = ∫⁻ a, (P.map Z) (Prod.mk a ⁻¹' Bad) ∂(P.map T) := Measure.prod_apply hBad
  have hpt : ∀ a : α, (P.map Z) (Prod.mk a ⁻¹' Bad) ≤ Gᶜ.indicator 1 a + δ := by
    intro a
    by_cases ha : a ∈ G
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ha), zero_add]
      have hmap : (P.map Z) (Prod.mk a ⁻¹' Bad) = P {ω | (a, Z ω) ∈ Bad} :=
        Measure.map_apply_of_aemeasurable hZ (hBad.preimage measurable_prodMk_left)
      rw [hmap]
      exact hG a ha
    · rw [Set.indicator_of_mem ha, Pi.one_apply]
      exact prob_le_one.trans le_self_add
  rw [hLHS]
  calc ∫⁻ a, (P.map Z) (Prod.mk a ⁻¹' Bad) ∂(P.map T)
      ≤ ∫⁻ a, (Gᶜ.indicator 1 a + δ) ∂(P.map T) := lintegral_mono hpt
    _ = (∫⁻ a, Gᶜ.indicator 1 a ∂(P.map T)) + ∫⁻ _, δ ∂(P.map T) :=
        lintegral_add_right _ measurable_const
    _ = (P.map T) Gᶜ + δ := by
        rw [lintegral_indicator_one hG_meas.compl, lintegral_const, measure_univ, mul_one]
    _ = P {ω | T ω ∉ G} + δ := by
        rw [Measure.map_apply_of_aemeasurable hT hG_meas.compl]; rfl

/-- **Helly–Bray BCF convergence in probability from LSD**: if random real Hermitian matrices
`A k` have limiting spectral distribution `H` in probability, then for every bounded continuous
real function `f : ℝ →ᵇ ℝ`, `∫ f ∂(A k ω).spectralMeasure → ∫ f ∂H` in probability. -/
theorem tendstoInMeasure_integral_bcf_of_hasLimitingSpectralDistributionInProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    {A : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA : ∀ k ω, (A k ω).IsHermitian)
    (hMeas : ∀ k, AEMeasurable (A k) P) {H : Measure ℝ}
    (hLSD : HasLimitingSpectralDistributionInProb P hA H) (f : ℝ →ᵇ ℝ) :
    TendstoInMeasure P
      (fun k ω ↦ ∫ t : ℝ, f t ∂((A k ω).spectralMeasure (hA k ω) : Measure ℝ))
      atTop (fun _ ↦ ∫ t : ℝ, f t ∂H) := by
  obtain ⟨hH_prob, hLSD_cdf⟩ := (hasLimitingSpectralDistributionInProb_iff ..).mp hLSD
  have hf_meas : ∀ k, AEStronglyMeasurable
      (fun ω ↦ ∫ t : ℝ, f t ∂((A k ω).spectralMeasure (hA k ω) : Measure ℝ)) P := fun k ↦ by
    have heq : (fun ω ↦ ∫ t : ℝ, f t ∂((A k ω).spectralMeasure (hA k ω) : Measure ℝ)) =
        fun ω ↦ spectralIntegral f (A k ω) := funext fun ω ↦ by
      rw [spectralIntegral_def, dite_eq_left (hA k ω)]
    rw [heq]
    exact ((measurable_spectralIntegral f).comp_aemeasurable (hMeas k)).aestronglyMeasurable
  rw [exists_seq_tendstoInMeasure_atTop_iff hf_meas]
  intro ns hns
  let Cset : Set ℝ := {x : ℝ | ContinuousAt (cdf H) x}
  have hC_dense : Dense Cset := by
    have h := ((cdf H).mono.countable_not_continuousAt).dense_compl ℝ
    simpa [Cset, Set.compl_def] using h
  obtain ⟨D, hD_sub, hD_count, hD_dense_in_C⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace Cset).exists_countable_dense_subset
  have hD_dense : Dense D := by
    rw [dense_iff_closure_eq] at hC_dense ⊢
    exact Set.eq_univ_of_univ_subset (hC_dense.symm.subset.trans
      (closure_minimal hD_dense_in_C isClosed_closure))
  have hD_cnt : Countable D := hD_count.to_subtype
  obtain ⟨ns', hns', hae_D⟩ := exists_subseq_ae_tendsto_forall (α := D)
    (f := fun x k ω ↦ cdf ((A (ns k) ω).spectralMeasure (hA (ns k) ω) : Measure ℝ) x.1)
    (g := fun x _ ↦ cdf H x.1) fun x ↦ by
      have hx0 : H {x.1} = 0 := (Measure.continuousAt_cdf_iff H x.1).1 (hD_sub x.2)
      exact (hLSD_cdf x.1 hx0).comp hns.tendsto_atTop
  refine ⟨ns', hns', ?_⟩
  have hae_all : ∀ᵐ ω ∂P, ∀ x : D,
      Tendsto (fun k ↦ cdf ((A (ns (ns' k)) ω).spectralMeasure (hA (ns (ns' k)) ω) : Measure ℝ) x.1)
        atTop (𝓝 (cdf H x.1)) := ae_all_iff.mpr hae_D
  filter_upwards [hae_all] with ω hω
  have hweak : Tendsto
      (fun k ↦ (A (ns (ns' k)) ω).spectralMeasure (hA (ns (ns' k)) ω))
      atTop (𝓝 ⟨H, hH_prob⟩) :=
    ProbabilityMeasure.tendsto_of_tendsto_cdf_of_dense hD_dense fun x hx ↦ hω ⟨x, hx⟩
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) f

end MeasurabilityAndIndep

end ProbabilityTheory

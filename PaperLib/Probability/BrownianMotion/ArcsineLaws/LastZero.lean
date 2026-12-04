module

public import PaperLib.Probability.BrownianMotion.ArcsineLaws.Basic
public import PaperLib.Probability.FunctionalLimit.Donsker

import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import Mathlib.Data.NNRat.Encodable
import TauCeti.Probability.Distributions.Arcsine.Cdf

/-!
# Lévy's Second Arcsine Law for Brownian Motion (Last Zero)

This module proves Lévy's second arcsine law for standard one-dimensional Brownian motion
(`ProbabilityTheory.IsBrownianReal`): the last zero time
`g_1 = brownianLastZero W 1 = sup {t ∈ [0, 1] | W_t = 0}` has the standard arcsine law
`TauCeti.Probability.arcsineMeasure`, with cumulative distribution function
`P.real {g_1 ≤ t} = (2 / π) * arcsin (√t)` for `t ∈ [0, 1]`, and for any horizon `θ > 0` the
last zero time `brownianLastZero W θ` has rescaled law `arcsineMeasure.map (θ * ·)`.

The proof works first on canonical Wiener space (`gluedWienerProcess`, `stdWienerInfinitePi`): for
fixed `t ∈ (0, 1)`, the post-`t` shifted process `B_u = W_{t + u} - W_t` is a standard Brownian
motion independent of `W_t`. By the reflection law for the running maximum of `B` and `-B` over
`[0, 1 - t]`, the one-sided post-`t` excursion supremum `Y` opposing the sign of `W_t` is
independent of `X = |W_t|` with law `foldedNormalMeasure 0 √(1 - t)`. By the intermediate value
theorem on continuous paths, `{g_1 ≤ t}` agrees almost surely with `{Y ≤ X}`, whose probability
is `(2 / π) * arcsin (√t)`. Transferring from canonical Wiener space via rational-coordinate law
invariance yields the result for every `IsBrownianReal` with measurable coordinates.

## Main declarations

* `ProbabilityTheory.IsBrownianReal.hasLaw_brownianLastZero`: Lévy's second arcsine law on `[0, 1]`.
* `ProbabilityTheory.IsBrownianReal.measureReal_brownianLastZero_le`: exact cumulative distribution
  function `P.real {brownianLastZero W 1 ≤ t} = 2 / π * arcsin (√t)` for `t ∈ [0, 1]`.
* `ProbabilityTheory.IsBrownianReal.hasLaw_brownianLastZero_of_pos`: rescaled arcsine law for
  `brownianLastZero W θ` at any positive horizon `0 < θ`.
* `ProbabilityTheory.exists_gluedWiener_lastZero_arcsine_witness`: domain-authentic Wiener-space
  non-vacuity witness exhibiting the exact arcsine law, median `1 / 2`, and expectation `1 / 2`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section LastZeroHelpers

private lemma exists_nnrat_btwn {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ q : ℚ≥0, a < (q : ℝ) ∧ (q : ℝ) < b := by
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
  exact ⟨⟨q, by exact_mod_cast ha.trans hqa.le⟩, hqa, hqb⟩

private def ratSupNonneg (T : ℝ≥0) (f : ℝ≥0 → ℝ) : ℝ :=
  (⨆ q : {q : ℚ≥0 // (q : ℝ≥0) ≤ T}, ENNReal.ofReal (f (q : ℝ≥0))).toReal

private lemma measurable_ratSupNonneg (T : ℝ≥0) : Measurable (ratSupNonneg T) :=
  (Measurable.iSup fun q : {q : ℚ≥0 // (q : ℝ≥0) ≤ T} ↦
    (measurable_pi_apply (q.1 : ℝ≥0)).ennreal_ofReal).ennreal_toReal

private lemma ratSupNonneg_eq_processRunningMax {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (h0 : X 0 ω = 0) (T : ℝ≥0) :
    ratSupNonneg T (X · ω) = processRunningMax X T ω := by
  set M : ℝ := processRunningMax X T ω
  have hM_nonneg : 0 ≤ M := h0 ▸ le_processRunningMax_of_mem_Icc hcont ⟨le_rfl, zero_le⟩
  have hsup_le : (⨆ q : {q : ℚ≥0 // (q : ℝ≥0) ≤ T}, ENNReal.ofReal (X (q.1 : ℝ≥0) ω)) ≤
      ENNReal.ofReal M :=
    iSup_le fun q ↦ ENNReal.ofReal_le_ofReal
      (le_processRunningMax_of_mem_Icc hcont ⟨zero_le, q.2⟩)
  have hsup_ne_top : (⨆ q : {q : ℚ≥0 // (q : ℝ≥0) ≤ T}, ENNReal.ofReal (X (q.1 : ℝ≥0) ω)) ≠ ⊤ :=
    (hsup_le.trans_lt ENNReal.ofReal_lt_top).ne
  refine le_antisymm ?_ ?_
  · calc ratSupNonneg T (X · ω)
        ≤ (ENNReal.ofReal M).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_le
      _ = M := ENNReal.toReal_ofReal hM_nonneg
  · obtain ⟨t₀, ht₀, hXt₀⟩ := exists_mem_Icc_eq_processRunningMax hcont T
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT0 | hT_pos
    · subst hT0
      have hq0 : ENNReal.ofReal M ≤
          ⨆ q : {q : ℚ≥0 // (q : ℝ≥0) ≤ (0 : ℝ≥0)}, ENNReal.ofReal (X (q.1 : ℝ≥0) ω) := by
        refine le_iSup_of_le ⟨0, by simp⟩ ?_
        simp [M]
      calc M = (ENNReal.ofReal M).toReal := (ENNReal.toReal_ofReal hM_nonneg).symm
        _ ≤ ratSupNonneg 0 (X · ω) := ENNReal.toReal_mono hsup_ne_top hq0
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hopen : IsOpen ((X · ω) ⁻¹' Ioi (M - ε)) := isOpen_Ioi.preimage hcont
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen t₀
        (by simp only [mem_preimage, mem_Ioi, hXt₀]; linarith)
      have hT_pos' : (0 : ℝ) < T := NNReal.coe_pos.mpr hT_pos
      have hlo : max (0 : ℝ) ((t₀ : ℝ) - δ) < min (T : ℝ) ((t₀ : ℝ) + δ) :=
        lt_min (max_lt hT_pos' (by linarith [NNReal.coe_le_coe.mpr ht₀.2]))
          (max_lt (by linarith [t₀.coe_nonneg]) (by linarith))
      obtain ⟨q, hq1, hq2⟩ := exists_nnrat_btwn (le_max_left 0 ((t₀ : ℝ) - δ)) hlo
      have hq_le : (q : ℝ≥0) ≤ T := NNReal.coe_le_coe.mp (hq2.le.trans (min_le_left _ _))
      have hdist : dist (q : ℝ≥0) t₀ < δ := by
        rw [NNReal.dist_eq, abs_lt]
        have hq_coe : ((q : ℝ≥0) : ℝ) = (q : ℝ) := rfl
        rw [hq_coe]
        constructor <;> linarith [le_max_right (0 : ℝ) ((t₀ : ℝ) - δ),
          min_le_right (T : ℝ) ((t₀ : ℝ) + δ)]
      have hXq : M - ε < X (q : ℝ≥0) ω := hball hdist
      have hle_sup : ENNReal.ofReal (M - ε) ≤
          ⨆ r : {r : ℚ≥0 // (r : ℝ≥0) ≤ T}, ENNReal.ofReal (X (r.1 : ℝ≥0) ω) :=
        (ENNReal.ofReal_le_ofReal hXq.le).trans
          (le_iSup (fun r : {r : ℚ≥0 // (r : ℝ≥0) ≤ T} ↦ ENNReal.ofReal (X (r.1 : ℝ≥0) ω))
            ⟨q, hq_le⟩)
      have htoReal : (ENNReal.ofReal (M - ε)).toReal ≤ ratSupNonneg T (X · ω) :=
        ENNReal.toReal_mono hsup_ne_top hle_sup
      have hmax : M - ε ≤ (ENNReal.ofReal (M - ε)).toReal := by
        rw [ENNReal.toReal_ofReal']
        exact le_max_left _ _
      linarith

private lemma hasLaw_and_indepFun_abs_ite {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z S₁ S₂ : Ω → ℝ} {ν : Measure ℝ}
    (hZ : Measurable Z) (hS₁ : Measurable S₁) (hS₂ : Measurable S₂)
    (hindep : IndepFun (fun ω ↦ (S₁ ω, S₂ ω)) Z P)
    (h₁ : HasLaw S₁ ν P) (h₂ : HasLaw S₂ ν P) :
    HasLaw (fun ω ↦ if 0 ≤ Z ω then S₁ ω else S₂ ω) ν P ∧
      IndepFun (fun ω ↦ |Z ω|) (fun ω ↦ if 0 ≤ Z ω then S₁ ω else S₂ ω) P := by
  let X : Ω → ℝ := fun ω ↦ |Z ω|
  let Y : Ω → ℝ := fun ω ↦ if 0 ≤ Z ω then S₁ ω else S₂ ω
  have hY_meas : Measurable Y := Measurable.ite (hZ measurableSet_Ici) hS₁ hS₂
  have hS₁Z : IndepFun S₁ Z P := hindep.comp measurable_fst measurable_id
  have hS₂Z : IndepFun S₂ Z P := hindep.comp measurable_snd measurable_id
  have hfactor : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
      P (X ⁻¹' A ∩ Y ⁻¹' B) = P (X ⁻¹' A) * ν B := fun A B hA hB ↦ by
    let Apos : Set ℝ := Ici (0 : ℝ) ∩ (fun x : ℝ ↦ |x|) ⁻¹' A
    let Aneg : Set ℝ := Iio (0 : ℝ) ∩ (fun x : ℝ ↦ |x|) ⁻¹' A
    have hApos : MeasurableSet Apos := measurableSet_Ici.inter (continuous_abs.measurable hA)
    have hAneg : MeasurableSet Aneg := measurableSet_Iio.inter (continuous_abs.measurable hA)
    have hsplit : X ⁻¹' A ∩ Y ⁻¹' B =
        (Z ⁻¹' Apos ∩ S₁ ⁻¹' B) ∪ (Z ⁻¹' Aneg ∩ S₂ ⁻¹' B) := by
      ext ω
      simp only [X, Y, Apos, Aneg, mem_inter_iff, mem_preimage, mem_union, mem_Ici, mem_Iio]
      by_cases h0 : 0 ≤ Z ω
      · simp [h0, not_lt.mpr h0]
      · simp [h0, lt_of_not_ge h0]
    have hdisj : Disjoint (Z ⁻¹' Apos ∩ S₁ ⁻¹' B) (Z ⁻¹' Aneg ∩ S₂ ⁻¹' B) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ not_lt.mpr h1.1.1 h2.1.1
    have hsplit_X : X ⁻¹' A = Z ⁻¹' Apos ∪ Z ⁻¹' Aneg := by
      ext ω
      simp only [X, Apos, Aneg, mem_preimage, mem_union, mem_inter_iff, mem_Ici, mem_Iio]
      by_cases h0 : 0 ≤ Z ω
      · simp [h0]
      · simp [h0, lt_of_not_ge h0]
    have hdisj_X : Disjoint (Z ⁻¹' Apos) (Z ⁻¹' Aneg) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ not_lt.mpr h1.1 h2.1
    have hm1 : P (Z ⁻¹' Apos ∩ S₁ ⁻¹' B) = P (Z ⁻¹' Apos) * ν B := by
      rw [inter_comm, hS₁Z.measure_inter_preimage_eq_mul B Apos hB hApos, mul_comm,
        ← Measure.map_apply hS₁ hB, h₁.map_eq]
    have hm2 : P (Z ⁻¹' Aneg ∩ S₂ ⁻¹' B) = P (Z ⁻¹' Aneg) * ν B := by
      rw [inter_comm, hS₂Z.measure_inter_preimage_eq_mul B Aneg hB hAneg, mul_comm,
        ← Measure.map_apply hS₂ hB, h₂.map_eq]
    rw [hsplit, measure_union hdisj ((hZ hAneg).inter (hS₂ hB)), hm1, hm2, ← add_mul,
      ← measure_union hdisj_X (hZ hAneg), ← hsplit_X]
  have hlaw_Y : HasLaw Y ν P := by
    refine ⟨hY_meas.aemeasurable, Measure.ext fun B hB ↦ ?_⟩
    rw [Measure.map_apply hY_meas hB]
    simpa only [preimage_univ, univ_inter, measure_univ, one_mul] using
      hfactor univ B MeasurableSet.univ hB
  refine ⟨hlaw_Y, indepFun_iff_measure_inter_preimage_eq_mul.mpr fun A B hA hB ↦ ?_⟩
  rw [hfactor A B hA hB, ← hlaw_Y.map_eq, Measure.map_apply hY_meas hB]

private lemma brownianLastZero_le_iff_ite_lt {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hne : W t.toNNReal ω ≠ 0) :
    brownianLastZero W 1 ω ≤ t ↔
      (if 0 ≤ W t.toNNReal ω then
          processRunningMax (-(fun u ω' ↦ W (t.toNNReal + u) ω' - W t.toNNReal ω'))
            (1 - t).toNNReal ω
        else
          processRunningMax (fun u ω' ↦ W (t.toNNReal + u) ω' - W t.toNNReal ω')
            (1 - t).toNNReal ω) <
        |W t.toNNReal ω| := by
  let t₀ : ℝ≥0 := t.toNNReal
  let s₀ : ℝ≥0 := (1 - t).toNNReal
  let B : ℝ≥0 → Ω → ℝ := fun u ω' ↦ W (t₀ + u) ω' - W t₀ ω'
  have ht₀_coe : (t₀ : ℝ) = t := Real.coe_toNNReal t ht.1.le
  have hs₀_coe : (s₀ : ℝ) = 1 - t := Real.coe_toNNReal (1 - t) (sub_nonneg.mpr ht.2.le)
  have ht₀_add_s₀ : t₀ + s₀ = 1 := NNReal.eq (by simp [ht₀_coe, hs₀_coe])
  have hB_cont : Continuous (B · ω) :=
    (hcont.comp (continuous_const.add continuous_id)).sub continuous_const
  have hBneg_cont : Continuous ((-B) · ω) := continuous_neg.comp hB_cont
  have hno_iff : brownianLastZero W 1 ω ≤ t ↔ ∀ s ∈ Icc t (1 : ℝ≥0), W s.toNNReal ω ≠ 0 := by
    rw [brownianLastZero_le_iff h0 ⟨ht.1.le, by simpa using ht.2.le⟩]
    refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ h s ⟨hs.1.le, hs.2⟩⟩
    rcases hs.1.eq_or_lt with rfl | hlt
    · exact hne
    · exact h s ⟨hlt, hs.2⟩
  rw [hno_iff]
  change (∀ s ∈ Icc t (1 : ℝ≥0), W s.toNNReal ω ≠ 0) ↔
    (if 0 ≤ W t₀ ω then processRunningMax (-B) s₀ ω else processRunningMax B s₀ ω) < |W t₀ ω|
  by_cases hpos : 0 ≤ W t₀ ω
  · have hgt : 0 < W t₀ ω := lt_of_le_of_ne hpos (Ne.symm hne)
    rw [ite_eq_left hpos, abs_of_pos hgt]
    have hlt_iff : processRunningMax (-B) s₀ ω < W t₀ ω ↔
        ∀ u ∈ Icc (0 : ℝ≥0) s₀, 0 < W (t₀ + u) ω := by
      constructor
      · intro hlt u hu
        have hle := le_processRunningMax_of_mem_Icc hBneg_cont hu
        change -(W (t₀ + u) ω - W t₀ ω) ≤ processRunningMax (-B) s₀ ω at hle
        linarith
      · intro hall
        obtain ⟨u, hu, hu_eq⟩ := exists_mem_Icc_eq_processRunningMax hBneg_cont s₀
        have hval : -(W (t₀ + u) ω - W t₀ ω) = processRunningMax (-B) s₀ ω := hu_eq
        linarith [hall u hu]
    rw [hlt_iff]
    constructor
    · intro hno u hu
      by_contra hle0
      push Not at hle0
      have hcont_on : ContinuousOn (fun s : ℝ ↦ W s.toNNReal ω) (Icc t ((t₀ + u : ℝ≥0) : ℝ)) :=
        (hcont.comp continuous_real_toNNReal).continuousOn
      have hle_end : t ≤ ((t₀ + u : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_add, ht₀_coe]; linarith [u.coe_nonneg]
      have hmem : (0 : ℝ) ∈ Icc (W ((t₀ + u : ℝ≥0) : ℝ).toNNReal ω) (W t.toNNReal ω) := by
        simpa [Real.toNNReal_coe] using ⟨hle0, hgt.le⟩
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hle_end hcont_on hmem
      have hr_le1 : r ≤ (1 : ℝ≥0) :=
        hr.2.trans (NNReal.coe_le_coe.mpr (ht₀_add_s₀ ▸ add_le_add le_rfl hu.2))
      exact hno r ⟨hr.1, hr_le1⟩ hr0
    · intro hall s hs
      have ht₀_le : t₀ ≤ s.toNNReal := NNReal.coe_le_coe.mp
        (by rw [ht₀_coe, Real.coe_toNNReal s (ht.1.le.trans hs.1)]; exact hs.1)
      have hs_le1 : s.toNNReal ≤ 1 := NNReal.coe_le_coe.mp
        (by rw [Real.coe_toNNReal s (ht.1.le.trans hs.1)]; exact hs.2)
      have hu_le : s.toNNReal - t₀ ≤ s₀ := tsub_le_iff_left.mpr (ht₀_add_s₀.symm ▸ hs_le1)
      have hadd : t₀ + (s.toNNReal - t₀) = s.toNNReal := add_tsub_cancel_of_le ht₀_le
      exact (hadd ▸ hall (s.toNNReal - t₀) ⟨zero_le, hu_le⟩).ne'
  · have hneg : W t₀ ω < 0 := lt_of_not_ge hpos
    rw [ite_eq_right hpos, abs_of_neg hneg]
    have hlt_iff : processRunningMax B s₀ ω < -W t₀ ω ↔
        ∀ u ∈ Icc (0 : ℝ≥0) s₀, W (t₀ + u) ω < 0 := by
      constructor
      · intro hlt u hu
        have hle := le_processRunningMax_of_mem_Icc hB_cont hu
        change W (t₀ + u) ω - W t₀ ω ≤ processRunningMax B s₀ ω at hle
        linarith
      · intro hall
        obtain ⟨u, hu, hu_eq⟩ := exists_mem_Icc_eq_processRunningMax hB_cont s₀
        have hval : W (t₀ + u) ω - W t₀ ω = processRunningMax B s₀ ω := hu_eq
        linarith [hall u hu]
    rw [hlt_iff]
    constructor
    · intro hno u hu
      by_contra hge0
      push Not at hge0
      have hcont_on : ContinuousOn (fun s : ℝ ↦ W s.toNNReal ω) (Icc t ((t₀ + u : ℝ≥0) : ℝ)) :=
        (hcont.comp continuous_real_toNNReal).continuousOn
      have hle_end : t ≤ ((t₀ + u : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_add, ht₀_coe]; linarith [u.coe_nonneg]
      have hmem : (0 : ℝ) ∈ Icc (W t.toNNReal ω) (W ((t₀ + u : ℝ≥0) : ℝ).toNNReal ω) := by
        simpa [Real.toNNReal_coe] using ⟨hneg.le, hge0⟩
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hle_end hcont_on hmem
      have hr_le1 : r ≤ (1 : ℝ≥0) :=
        hr.2.trans (NNReal.coe_le_coe.mpr (ht₀_add_s₀ ▸ add_le_add le_rfl hu.2))
      exact hno r ⟨hr.1, hr_le1⟩ hr0
    · intro hall s hs
      have ht₀_le : t₀ ≤ s.toNNReal := NNReal.coe_le_coe.mp
        (by rw [ht₀_coe, Real.coe_toNNReal s (ht.1.le.trans hs.1)]; exact hs.1)
      have hs_le1 : s.toNNReal ≤ 1 := NNReal.coe_le_coe.mp
        (by rw [Real.coe_toNNReal s (ht.1.le.trans hs.1)]; exact hs.2)
      have hu_le : s.toNNReal - t₀ ≤ s₀ := tsub_le_iff_left.mpr (ht₀_add_s₀.symm ▸ hs_le1)
      have hadd : t₀ + (s.toNNReal - t₀) = s.toNNReal := add_tsub_cancel_of_le ht₀_le
      exact (hadd ▸ hall (s.toNNReal - t₀) ⟨zero_le, hu_le⟩).ne

private lemma measureReal_brownianLastZero_gluedWienerProcess_le_of_mem_Ioo
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    stdWienerInfinitePi.real {ω | brownianLastZero gluedWienerProcess 1 ω ≤ t} =
      2 / Real.pi * Real.arcsin (Real.sqrt t) := by
  let W := gluedWienerProcess
  let P := stdWienerInfinitePi
  let t₀ : ℝ≥0 := t.toNNReal
  let s₀ : ℝ≥0 := (1 - t).toNNReal
  have ht₀_coe : (t₀ : ℝ) = t := Real.coe_toNNReal t ht.1.le
  have hs₀_coe : (s₀ : ℝ) = 1 - t := Real.coe_toNNReal (1 - t) (sub_nonneg.mpr ht.2.le)
  have ht₀_pos : 0 < t₀ := NNReal.coe_pos.mp (ht₀_coe.symm ▸ ht.1)
  have hs₀_pos : 0 < s₀ := NNReal.coe_pos.mp (hs₀_coe.symm ▸ sub_pos.mpr ht.2)
  let B : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun u ω ↦ W (t₀ + u) ω - W t₀ ω
  have hB_pre : IsPreBrownianReal B P := isPreBrownianReal_gluedWienerProcess.shift t₀
  have hB_meas : ∀ u, Measurable (B u) := fun u ↦
    (measurable_gluedWienerProcess (t₀ + u)).sub (measurable_gluedWienerProcess t₀)
  have hB_cont : ∀ ω, Continuous (B · ω) := fun ω ↦
    ((continuous_gluedWienerProcess ω).comp (continuous_const.add continuous_id)).sub
      continuous_const
  have hBneg_cont : ∀ ω, Continuous ((-B) · ω) := fun ω ↦ continuous_neg.comp (hB_cont ω)
  have hB_zero : ∀ ω, B 0 ω = 0 := fun ω ↦ by simp [B]
  have hBneg_zero : ∀ ω, (-B) 0 ω = 0 := fun ω ↦ by
    change -B 0 ω = 0; rw [hB_zero ω, neg_zero]
  have hB_filt := hB_pre.isFilteredPreBrownianReal_natural
    (fun u ↦ (hB_meas u).stronglyMeasurable)
  have hBneg_filt := hB_pre.neg.isFilteredPreBrownianReal_natural
    (fun u ↦ (hB_meas u).neg.stronglyMeasurable)
  let S₁ : (ℕ → C(unitInterval, ℝ)) → ℝ := processRunningMax (-B) s₀
  let S₂ : (ℕ → C(unitInterval, ℝ)) → ℝ := processRunningMax B s₀
  have hS₁_law : HasLaw S₁ (foldedNormalMeasure 0 (Real.sqrt (1 - t))) P := by
    simpa only [hs₀_coe] using hBneg_filt.hasLaw_processRunningMax_foldedNormalMeasure
      hBneg_cont hBneg_zero hs₀_pos
  have hS₂_law : HasLaw S₂ (foldedNormalMeasure 0 (Real.sqrt (1 - t))) P := by
    simpa only [hs₀_coe] using hB_filt.hasLaw_processRunningMax_foldedNormalMeasure
      hB_cont hB_zero hs₀_pos
  have hS₁_meas : Measurable S₁ :=
    measurable_processRunningMax (fun u ↦ (hB_meas u).neg) hBneg_cont s₀
  have hS₂_meas : Measurable S₂ := measurable_processRunningMax hB_meas hB_cont s₀
  have hindep_pair : IndepFun (fun ω ↦ (S₁ ω, S₂ ω)) (W t₀) P := by
    have hshift := isPreBrownianReal_gluedWienerProcess.indepFun_shift t₀
    let φ : (ℝ≥0 → ℝ) → ℝ × ℝ := fun f ↦ (ratSupNonneg s₀ (-f), ratSupNonneg s₀ f)
    have hφ_meas : Measurable φ :=
      ((measurable_ratSupNonneg s₀).comp
        (measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u).neg)).prodMk
        (measurable_ratSupNonneg s₀)
    have hcomp := hshift.comp hφ_meas (measurable_pi_apply (⟨t₀, le_rfl⟩ : Set.Iic t₀))
    have heq_l : (φ ∘ fun ω u ↦ W (t₀ + u) ω - W t₀ ω) = fun ω ↦ (S₁ ω, S₂ ω) := by
      ext ω
      · exact ratSupNonneg_eq_processRunningMax (hBneg_cont ω) (hBneg_zero ω) s₀
      · exact ratSupNonneg_eq_processRunningMax (hB_cont ω) (hB_zero ω) s₀
    have heq_r : ((fun f : Set.Iic t₀ → ℝ ↦ f ⟨t₀, le_rfl⟩) ∘
        fun ω (u : Set.Iic t₀) ↦ W u ω) = W t₀ := rfl
    rwa [heq_l, heq_r] at hcomp
  let X : (ℕ → C(unitInterval, ℝ)) → ℝ := fun ω ↦ |W t₀ ω|
  let Y : (ℕ → C(unitInterval, ℝ)) → ℝ := fun ω ↦ if 0 ≤ W t₀ ω then S₁ ω else S₂ ω
  obtain ⟨hY_law, hXY_indep⟩ := hasLaw_and_indepFun_abs_ite
    (measurable_gluedWienerProcess t₀) hS₁_meas hS₂_meas hindep_pair hS₁_law hS₂_law
  have hX_law : HasLaw X (foldedNormalMeasure 0 (Real.sqrt t)) P := by
    simpa only [ht₀_coe] using
      (isPreBrownianReal_gluedWienerProcess.hasLaw_eval t₀).abs_gaussianReal_foldedNormalMeasure
        ht₀_pos.ne'
  have hW_ne_zero : ∀ᵐ ω ∂P, W t₀ ω ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) ht₀_pos.ne'
    have hzero : P {ω | W t₀ ω = 0} = 0 := by
      have h1 := (isPreBrownianReal_gluedWienerProcess.hasLaw_eval t₀).measure_eq
        (measurableSet_singleton (0 : ℝ))
      simpa only [Set.mem_singleton_iff, Set.ofPred_eq_eq_singleton, measure_singleton] using h1
    exact ae_iff.mpr (by simpa only [not_not] using hzero)
  have hXY_ne : ∀ᵐ ω ∂P, X ω ≠ Y ω :=
    ae_iff.mpr (by simpa only [not_not] using
      measure_eq_zero_of_indepFun_foldedNormalMeasure ht.1 ht.2 hXY_indep hX_law hY_law)
  have hae_set : {ω | brownianLastZero W 1 ω ≤ t} =ᵐ[P] {ω | Y ω ≤ X ω} := by
    filter_upwards [hW_ne_zero, hXY_ne] with ω hne hxy
    rw [brownianLastZero_le_iff_ite_lt (continuous_gluedWienerProcess ω)
      (gluedWienerProcess_zero ω) ht hne]
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hxy.symm⟩
  rw [measureReal_congr hae_set]
  exact measureReal_le_of_indepFun_foldedNormalMeasure ht.1 ht.2 hXY_indep hX_law hY_law

private lemma hasLaw_arcsineMeasure_of_Ioo {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → ℝ} (hG_meas : Measurable G)
    (hG_Icc : ∀ ω, G ω ∈ Icc (0 : ℝ) 1)
    (hG_cdf : ∀ t ∈ Ioo (0 : ℝ) 1,
      P.real {ω | G ω ≤ t} = 2 / Real.pi * Real.arcsin (Real.sqrt t)) :
    HasLaw G arcsineMeasure P := by
  refine ⟨hG_meas.aemeasurable, ?_⟩
  have : IsProbabilityMeasure (P.map G) :=
    ⟨by rw [Measure.map_apply hG_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change (P.map G).real (Iic t) = arcsineMeasure.real (Iic t)
  rw [Measure.real, Measure.map_apply hG_meas measurableSet_Iic, ← Measure.real, ← cdf_eq_real]
  change P.real {ω | G ω ≤ t} = cdf arcsineMeasure t
  rcases lt_or_ge t 0 with ht_neg | ht_nonneg
  · have hempty : {ω | G ω ≤ t} = ∅ := eq_empty_of_forall_notMem fun ω hω ↦
      not_le_of_gt ht_neg ((hG_Icc ω).1.trans hω)
    rw [hempty, measureReal_empty, cdf_arcsineMeasure_of_nonpos ht_neg.le]
  · rcases le_or_gt 1 t with ht_ge1 | ht_lt1
    · have huniv : {ω | G ω ≤ t} = univ := eq_univ_of_forall fun ω ↦ (hG_Icc ω).2.trans ht_ge1
      rw [huniv, probReal_univ, cdf_arcsineMeasure_of_one_le ht_ge1]
    · rcases ht_nonneg.eq_or_lt with rfl | ht_pos
      · rw [cdf_arcsineMeasure_of_nonpos le_rfl]
        refine le_antisymm ?_ measureReal_nonneg
        have hseq_lim : Tendsto (fun n : ℕ ↦ 2 / Real.pi * Real.arcsin (Real.sqrt ((n : ℝ) + 2)⁻¹))
            atTop (𝓝 0) := by
          have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hcont_f : Continuous (fun x : ℝ ↦ 2 / Real.pi * Real.arcsin (Real.sqrt x)) := by
            fun_prop
          simpa [Function.comp_def] using (hcont_f.tendsto 0).comp hinv
        refine ge_of_tendsto hseq_lim (Eventually.of_forall fun n ↦ ?_)
        have hε_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
        have hε_lt1 : ((n : ℝ) + 2)⁻¹ < 1 :=
          inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg' (α := ℝ) n])
        rw [← hG_cdf _ ⟨hε_pos, hε_lt1⟩]
        exact measureReal_mono (fun ω hω ↦ hω.trans hε_pos.le)
      · rw [hG_cdf t ⟨ht_pos, ht_lt1⟩, cdf_arcsineMeasure_eq t]

private lemma hasLaw_brownianLastZero_gluedWienerProcess :
    HasLaw (brownianLastZero gluedWienerProcess 1) arcsineMeasure stdWienerInfinitePi :=
  hasLaw_arcsineMeasure_of_Ioo
    (measurable_brownianLastZero measurable_gluedWienerProcess continuous_gluedWienerProcess
      gluedWienerProcess_zero 1)
    (fun ω ↦ ⟨brownianLastZero_nonneg (gluedWienerProcess_zero ω) 1,
      by simpa using brownianLastZero_le (gluedWienerProcess_zero ω) 1⟩)
    (fun _ ht ↦ measureReal_brownianLastZero_gluedWienerProcess_le_of_mem_Ioo ht)

end LastZeroHelpers

section MainTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Lévy's second arcsine law**: for any standard real Brownian motion `W` with measurable
coordinates, the last zero time `brownianLastZero W 1` on `[0, 1]` has the standard arcsine law
`TauCeti.Probability.arcsineMeasure`. -/
theorem IsBrownianReal.hasLaw_brownianLastZero (hW : IsBrownianReal W P)
    (hmeas : ∀ t, Measurable (W t)) :
    HasLaw (brownianLastZero W 1) arcsineMeasure P := by
  have hid := hW.identDistrib_brownianLastZero isBrownianReal_gluedWienerProcess
    hmeas measurable_gluedWienerProcess 1
  exact ⟨hid.aemeasurable_fst, hid.map_eq.trans hasLaw_brownianLastZero_gluedWienerProcess.map_eq⟩

/-- **Cumulative distribution function of the Brownian last zero**: for any standard real Brownian
motion `W` with measurable coordinates and every `t ∈ [0, 1]`,
`P.real {ω | brownianLastZero W 1 ω ≤ t} = 2 / π * arcsin (√t)`. -/
theorem IsBrownianReal.measureReal_brownianLastZero_le (hW : IsBrownianReal W P)
    (hmeas : ∀ t, Measurable (W t)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.real {ω | brownianLastZero W 1 ω ≤ t} = 2 / Real.pi * Real.arcsin (Real.sqrt t) := by
  have hlaw := hW.hasLaw_brownianLastZero hmeas
  have hmap : P.real {ω | brownianLastZero W 1 ω ≤ t} = arcsineMeasure.real (Iic t) := by
    rw [Measure.real, Measure.real, ← hlaw.map_eq,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic]
    rfl
  rw [hmap, ← cdf_eq_real]
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp [cdf_arcsineMeasure_of_nonpos]
  · rcases ht.2.eq_or_lt with rfl | ht1
    · rw [cdf_arcsineMeasure_of_one_le le_rfl, Real.sqrt_one, Real.arcsin_one]
      field_simp [Real.pi_ne_zero]
    · exact cdf_arcsineMeasure_eq t

/-- **Rescaled Lévy second arcsine law**: for any standard real Brownian motion `W` with measurable
coordinates and any positive horizon `0 < θ`, the last zero time `brownianLastZero W θ` on `[0, θ]`
has law `arcsineMeasure.map (θ * ·)`. -/
theorem IsBrownianReal.hasLaw_brownianLastZero_of_pos (hW : IsBrownianReal W P)
    (hmeas : ∀ t, Measurable (W t)) {θ : ℝ≥0} (hθ : 0 < θ) :
    HasLaw (brownianLastZero W θ) (arcsineMeasure.map ((θ : ℝ) * ·)) P := by
  have hlaw1 := hW.hasLaw_brownianLastZero hmeas
  have hid := hW.identDistrib_brownianLastZero_mul hmeas hθ
  refine ⟨hid.aemeasurable_fst, hid.map_eq.trans ?_⟩
  rw [← hlaw1.map_eq,
    AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (θ : ℝ)).aemeasurable
      hlaw1.aemeasurable]
  rfl

/-- **Domain-authentic Wiener-space witness for Lévy's second arcsine law**: on the nontrivial
Wiener sequence space `ℕ → C(unitInterval, ℝ)` under `stdWienerInfinitePi`,
`brownianLastZero gluedWienerProcess 1` has law `arcsineMeasure`, median probability
`P.real {g_1 ≤ 1 / 2} = 1 / 2`, and expectation `1 / 2`. -/
theorem exists_gluedWiener_lastZero_arcsine_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      HasLaw (brownianLastZero gluedWienerProcess 1) arcsineMeasure stdWienerInfinitePi ∧
      stdWienerInfinitePi.real {ω | brownianLastZero gluedWienerProcess 1 ω ≤ (1 / 2 : ℝ)} =
        1 / 2 ∧
      (∫ ω, brownianLastZero gluedWienerProcess 1 ω ∂stdWienerInfinitePi) = 1 / 2 := by
  have hlaw := isBrownianReal_gluedWienerProcess.hasLaw_brownianLastZero
    measurable_gluedWienerProcess
  refine ⟨inferInstance, hlaw, ?_, ?_⟩
  · rw [isBrownianReal_gluedWienerProcess.measureReal_brownianLastZero_le
      measurable_gluedWienerProcess ⟨by norm_num, by norm_num⟩]
    have hsqrt : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [h2]
      rw [Real.sq_sqrt zero_le_two]
    have harcsin : Real.arcsin (Real.sqrt 2 / 2) = Real.pi / 4 := by
      rw [← Real.sin_pi_div_four,
        Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [hsqrt, harcsin]
    field_simp [Real.pi_ne_zero]
    norm_num
  · rw [hlaw.integral_eq, integral_id_arcsineMeasure]

end MainTheorems

end ProbabilityTheory

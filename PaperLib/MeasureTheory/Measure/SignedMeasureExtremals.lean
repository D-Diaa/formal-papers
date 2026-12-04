/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Measure.Support
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.MeasureTheory.Integral.GelfandIntegral

/-!
# Extremals, Weak-$*$ Compactness, and Subdifferentials of Signed Borel Measures

This module develops extremal structure for the closed total-variation unit ball of finite signed
Borel measures (`MeasureTheory.RadonSignedMeasure`), together with the weak-$*$ identification
with `WeakDual ℝ C(K, ℝ)`, weak-$*$ compactness of closed total-variation balls,
inner-product-space preadjoint existence for weak-$*$-to-norm continuous operators, and the exact
subdifferential of the weighted total-variation norm on compact metric spaces. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `MeasureTheory.RadonSignedMeasure.toWeakDual`: canonical `ℝ`-linear bijection identifying
  `RadonSignedMeasure K` with `WeakDual ℝ C(K, ℝ)` via the compact signed
  Riesz–Markov–Kakutani equivalence.
* `MeasureTheory.RadonSignedMeasure.pairing`: canonical duality pairing between
  `RadonSignedMeasure K` and `C(K, ℝ)` given by integration.

## Main results

* `MeasureTheory.Measure.exists_measurableSet_pos_pos_of_not_smul_dirac`: Borel splitting of any
  nonzero finite Borel measure on a second-countable metric space that is not a scalar multiple of a
  Dirac mass.
* `MeasureTheory.RadonSignedMeasure.norm_eq_posPart_add_negPart`,
  `MeasureTheory.RadonSignedMeasure.extremePoints_closedUnitBall`: Jordan-mass formula for the
  total-variation norm and characterization of the extreme points of the closed TV unit ball as
  signed Dirac masses `± δ_x`.
* `MeasureTheory.RadonSignedMeasure.toWeakDual_def`,
  `MeasureTheory.RadonSignedMeasure.toWeakDual_apply`,
  `MeasureTheory.RadonSignedMeasure.toWeakDual_bijective`,
  `MeasureTheory.RadonSignedMeasure.pairing_def`,
  `MeasureTheory.RadonSignedMeasure.pairing_apply`,
  `MeasureTheory.RadonSignedMeasure.isCompact_toWeakDual_closedBall`: weak-$*$ identification,
  pairing API, and Banach–Alaoglu compactness of closed total-variation balls.
* `MeasureTheory.RadonSignedMeasure.exists_preadjoint_of_weakStarContinuous`: existence and
  uniqueness of a continuous preadjoint `L_star : Y →L[ℝ] C(K, ℝ)` for any weak-$*$-to-norm
  continuous linear operator `L : RadonSignedMeasure K →ₗ[ℝ] Y`.
* `MeasureTheory.RadonSignedMeasure.sSup_pairing_closedUnitBall`,
  `MeasureTheory.RadonSignedMeasure.exists_mem_closedUnitBall_pairing_eq_iSup_abs`,
  `MeasureTheory.RadonSignedMeasure.mem_subdifferential_tv_iff`: dual supremum, signed Dirac
  attainment, and support characterization of the weighted TV subdifferential.
* `MeasureTheory.RadonSignedMeasure.dirac_zero_mem_extremePoints_unitInterval`,
  `MeasureTheory.RadonSignedMeasure.half_dirac_notMem_extremePoints_unitInterval`,
  `MeasureTheory.RadonSignedMeasure.subdifferential_tv_unitInterval_witness`: concrete extremal and
  subdifferential witnesses on `unitInterval`.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, 1991, ISBN `0-07-054236-8`.
* C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A Hitchhiker's Guide*,
  3rd ed., Springer, 2006, `doi:10.1007/3-540-29587-9`.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  `doi:10.1515/9781400873173`.

## Tags

signed measure, total variation, extreme points, weak-star compactness, preadjoint, subdifferential
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Extreme Points of the Total-Variation Unit Ball of `RadonSignedMeasure` -/

namespace MeasureTheory

section NonDiracSplit

/-- On a second-countable metric space with its Borel $\sigma$-algebra, every nonzero finite
measure that is not a scalar multiple of a Dirac mass admits a Borel set `E` with `0 < ρ E` and
`0 < ρ Eᶜ`. -/
theorem Measure.exists_measurableSet_pos_pos_of_not_smul_dirac {Ω : Type*}
    [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
    {ρ : Measure Ω} [IsFiniteMeasure ρ] (hρ0 : ρ ≠ 0)
    (hnot : ∀ (c : ℝ≥0∞) (x : Ω), ρ ≠ c • Measure.dirac x) :
    ∃ E : Set Ω, MeasurableSet E ∧ 0 < ρ E ∧ 0 < ρ Eᶜ := by
  obtain ⟨x, hx⟩ := Measure.nonempty_support hρ0
  by_cases hcompl : ρ ({x}ᶜ) = 0
  · exfalso
    refine hnot (ρ {x}) x ?_
    ext s hs
    have hsplit : ρ s = ρ (s ∩ {x}) + ρ (s ∩ {x}ᶜ) := by
      rw [← measure_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
        (hs.inter (measurableSet_singleton x).compl), inter_union_compl]
    have h2 : ρ (s ∩ {x}ᶜ) = 0 := measure_mono_null inter_subset_right hcompl
    rw [hsplit, h2, add_zero, smul_apply, Measure.dirac_apply' x hs, smul_eq_mul]
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs, Pi.one_apply, mul_one, inter_singleton_of_mem hxs]
    · rw [Set.indicator_of_notMem hxs, mul_zero, inter_singleton_of_notMem hxs, measure_empty]
  · have hcompl_pos : 0 < ρ ({x}ᶜ) := pos_iff_ne_zero.mpr hcompl
    by_cases hx_pos : 0 < ρ {x}
    · exact ⟨{x}, measurableSet_singleton x, hx_pos, hcompl_pos⟩
    · have hx0 : ρ {x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hx_pos)
      have hiInter : (⋂ n : ℕ, Metric.closedBall x (1 / ((n : ℝ) + 1))) = {x} := by
        ext y
        simp only [mem_iInter, Metric.mem_closedBall, mem_singleton_iff]
        refine ⟨fun hy ↦ dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_),
          fun hy n ↦ by rw [hy, dist_self]; positivity⟩
        rw [zero_add]
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        exact (hy n).trans hn.le
      have htend : Tendsto (fun n : ℕ ↦ ρ (Metric.closedBall x (1 / ((n : ℝ) + 1))))
          atTop (𝓝 (ρ {x})) := by
        rw [← hiInter]
        refine tendsto_measure_iInter_atTop
          (fun n ↦ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)
          (fun m n hmn ↦ Metric.closedBall_subset_closedBall
            (one_div_le_one_div_of_le (by positivity) (by gcongr)))
          ⟨0, measure_ne_top ρ _⟩
      rw [hx0] at htend
      have htot_pos : 0 < ρ Set.univ := Measure.measure_univ_pos.mpr hρ0
      obtain ⟨n, hn⟩ := (tendsto_order.mp htend).2 (ρ Set.univ) htot_pos |>.exists
      let E : Set Ω := Metric.closedBall x (1 / ((n : ℝ) + 1))
      have hE_meas : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
      have hE_pos : 0 < ρ E :=
        (Measure.mem_support_iff_forall x).mp hx E
          (Metric.closedBall_mem_nhds x (by positivity))
      have hEc_pos : 0 < ρ Eᶜ := by
        by_contra hnot_pos
        have hEc0 : ρ Eᶜ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot_pos)
        have hEq : ρ E = ρ Set.univ := by
          have hadd := measure_add_measure_compl (μ := ρ) hE_meas
          rw [hEc0, add_zero] at hadd
          exact hadd
        exact hn.ne hEq
      exact ⟨E, hE_meas, hE_pos, hEc_pos⟩

end NonDiracSplit

namespace RadonSignedMeasure

section UnitBallExtremals

/-- The total-variation norm of a `RadonSignedMeasure` is the sum of the total masses of its
Jordan positive and negative parts. -/
theorem norm_eq_posPart_add_negPart {α : Type*} [MeasurableSpace α] (μ : RadonSignedMeasure α) :
    ‖μ‖ = μ.toSignedMeasure.toJordanDecomposition.posPart.real Set.univ +
      μ.toSignedMeasure.toJordanDecomposition.negPart.real Set.univ := by
  rw [norm_def, SignedMeasure.radonNorm_def, SignedMeasure.totalVariation, measureReal_add_apply]

private lemma norm_smul_dirac {α : Type*} [MeasurableSpace α] (σ : ℝ) (x : α) :
    ‖σ • dirac x‖ = |σ| := by
  rw [norm_smul, Real.norm_eq_abs, norm_dirac, mul_one]

private lemma eq_posPart_sub_negPart {α : Type*} [MeasurableSpace α] (μ : RadonSignedMeasure α) :
    μ = ofMeasure μ.toSignedMeasure.toJordanDecomposition.posPart -
      ofMeasure μ.toSignedMeasure.toJordanDecomposition.negPart :=
  (posPart_sub_negPart μ).symm

private lemma ofMeasure_congr {α : Type*} [MeasurableSpace α]
    {ρ₁ ρ₂ : Measure α} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (h : ρ₁ = ρ₂) :
    ofMeasure ρ₁ = ofMeasure ρ₂ := by
  ext s hs
  change ofMeasure ρ₁ s = ofMeasure ρ₂ s
  rw [ofMeasure_apply hs, ofMeasure_apply hs, h]

private lemma ofMeasure_eq_zero {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} [IsFiniteMeasure ρ] (h : ρ = 0) :
    ofMeasure ρ = 0 := by
  ext s hs
  change ofMeasure ρ s = (0 : RadonSignedMeasure α) s
  rw [ofMeasure_apply hs, h, measureReal_zero_apply, zero_apply]

private lemma restrict_add_compl_eq {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsFiniteMeasure ρ] {E : Set α} (hE : MeasurableSet E) :
    ofMeasure (ρ.restrict E) + ofMeasure (ρ.restrict Eᶜ) = ofMeasure ρ := by
  ext s hs
  change (ofMeasure (ρ.restrict E) + ofMeasure (ρ.restrict Eᶜ)) s = ofMeasure ρ s
  rw [add_apply, ofMeasure_apply hs, ofMeasure_apply hs, ofMeasure_apply hs,
    measureReal_restrict_apply hs, measureReal_restrict_apply hs,
    ← measureReal_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
      (hs.inter hE.compl), inter_union_compl]

private lemma smul_dirac_mem_extremePoints_closedUnitBall {Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x : Ω) :
    σ • dirac x ∈ ({μ : RadonSignedMeasure Ω | ‖μ‖ ≤ 1}).extremePoints ℝ := by
  have habsσ : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hmem : ‖σ • dirac x‖ ≤ 1 := by rw [norm_smul_dirac, habsσ]
  refine ⟨hmem, fun μ hμ ν hν hseg ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
  have h1 : σ • dirac x = a • μ + b • ν := heq.symm
  have hμ_sing : |μ {x}| ≤ ‖μ‖ := μ.abs_apply_le_norm {x}
  have hν_sing : |ν {x}| ≤ ‖ν‖ := ν.abs_apply_le_norm {x}
  have hval_x : a * μ {x} + b * ν {x} = σ := by
    have h := congrArg (fun τ : RadonSignedMeasure Ω ↦ τ {x}) h1
    simp only [smul_apply, add_apply, dirac_apply x (measurableSet_singleton x),
      indicator_of_mem (mem_singleton x), Pi.one_apply, mul_one] at h
    exact h.symm
  have hμx : μ {x} = σ := by
    have hμ_le : |μ {x}| ≤ 1 := hμ_sing.trans hμ
    have hν_le : |ν {x}| ≤ 1 := hν_sing.trans hν
    rcases abs_le.mp hμ_le with ⟨hμ1, hμ2⟩
    rcases abs_le.mp hν_le with ⟨hν1, hν2⟩
    rcases hσ with rfl | rfl <;> nlinarith
  have hμ_norm1 : ‖μ‖ = 1 := le_antisymm hμ (by rw [← habsσ, ← hμx]; exact hμ_sing)
  have htot_split : μ.toSignedMeasure.totalVariation.real Set.univ =
      μ.toSignedMeasure.totalVariation.real {x} + μ.toSignedMeasure.totalVariation.real ({x}ᶜ) :=
    (measureReal_add_measureReal_compl (μ := μ.toSignedMeasure.totalVariation)
      (measurableSet_singleton x)).symm
  have hsing_le : |μ {x}| ≤ μ.toSignedMeasure.totalVariation.real {x} :=
    μ.toSignedMeasure.norm_le_totalVariation {x}
  have hcompl_zero : μ.toSignedMeasure.totalVariation ({x}ᶜ) = 0 := by
    have hreal0 : μ.toSignedMeasure.totalVariation.real ({x}ᶜ) = 0 := by
      have htv_univ : μ.toSignedMeasure.totalVariation.real Set.univ = 1 := by
        rw [← SignedMeasure.radonNorm_def, ← norm_def, hμ_norm1]
      have h1' : 1 ≤ μ.toSignedMeasure.totalVariation.real {x} := by rwa [hμx, habsσ] at hsing_le
      have hnn : 0 ≤ μ.toSignedMeasure.totalVariation.real ({x}ᶜ) := measureReal_nonneg
      linarith
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal0
  ext s hs
  have hμ_split : μ s = μ (s ∩ {x}) + μ (s ∩ {x}ᶜ) := by
    change μ.toSignedMeasure s = μ.toSignedMeasure (s ∩ {x}) + μ.toSignedMeasure (s ∩ {x}ᶜ)
    rw [← VectorMeasure.of_union
      (disjoint_compl_right.mono inter_subset_right inter_subset_right)
      (hs.inter (measurableSet_singleton x)) (hs.inter (measurableSet_singleton x).compl),
      inter_union_compl]
  have hμ_compl0 : μ (s ∩ {x}ᶜ) = 0 := by
    have hle := μ.toSignedMeasure.norm_le_totalVariation (s ∩ {x}ᶜ)
    have h0 : μ.toSignedMeasure.totalVariation (s ∩ {x}ᶜ) = 0 :=
      measure_mono_null inter_subset_right hcompl_zero
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hle
    exact abs_nonpos_iff.mp hle
  change μ s = (σ • dirac x) s
  rw [hμ_split, hμ_compl0, add_zero, smul_apply, dirac_apply x hs]
  by_cases hxs : x ∈ s
  · rw [inter_singleton_of_mem hxs, hμx, indicator_of_mem hxs, Pi.one_apply, mul_one]
  · rw [inter_singleton_of_notMem hxs,
      show μ ∅ = 0 from μ.toSignedMeasure.empty, indicator_of_notMem hxs, mul_zero]

private lemma split_dirac_of_extremePoint {Ω : Type*}
    [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
    {ρ : Measure Ω} [IsFiniteMeasure ρ] (hρ_univ : ρ.real Set.univ = 1)
    (hρ_ext : ofMeasure ρ ∈ ({ν : RadonSignedMeasure Ω | ‖ν‖ ≤ 1}).extremePoints ℝ) :
    ∃ x : Ω, ofMeasure ρ = dirac x := by
  have hρ_ne0 : ρ ≠ 0 := by
    intro h0
    rw [h0] at hρ_univ
    simp at hρ_univ
  by_contra hnot_x
  have hnot_smul : ∀ (c : ℝ≥0∞) (x : Ω), ρ ≠ c • Measure.dirac x := by
    intro c x hcx
    have hc_real : c.toReal = 1 := by
      have h1 : (c • Measure.dirac x).real Set.univ = 1 := by rwa [← hcx]
      simpa [measureReal_def] using h1
    have hc_ne_top : c ≠ ⊤ := by
      intro htop
      rw [htop] at hc_real
      simp at hc_real
    have hc1 : c = 1 := by
      rw [← ENNReal.ofReal_toReal hc_ne_top, hc_real, ENNReal.ofReal_one]
    have hρ_dir : ρ = Measure.dirac x := by rw [hcx, hc1, one_smul]
    exact hnot_x ⟨x, (ofMeasure_congr hρ_dir).trans (dirac_def x).symm⟩
  obtain ⟨E, hE, hE_pos, hEc_pos⟩ :=
    Measure.exists_measurableSet_pos_pos_of_not_smul_dirac hρ_ne0 hnot_smul
  have hE_rpos : 0 < ρ.real E := ENNReal.toReal_pos hE_pos.ne' (measure_ne_top ρ E)
  have hEc_rpos : 0 < ρ.real Eᶜ := ENNReal.toReal_pos hEc_pos.ne' (measure_ne_top ρ Eᶜ)
  have hE_sum : ρ.real E + ρ.real Eᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hE, hρ_univ]
  let ν₁ : RadonSignedMeasure Ω := (ρ.real E)⁻¹ • ofMeasure (ρ.restrict E)
  let ν₂ : RadonSignedMeasure Ω := (ρ.real Eᶜ)⁻¹ • ofMeasure (ρ.restrict Eᶜ)
  have hν₁_mem : ‖ν₁‖ ≤ 1 := by
    dsimp only [ν₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hE_rpos), norm_ofMeasure,
      measureReal_restrict_apply MeasurableSet.univ, univ_inter, inv_mul_cancel₀ hE_rpos.ne']
  have hν₂_mem : ‖ν₂‖ ≤ 1 := by
    dsimp only [ν₂]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hEc_rpos), norm_ofMeasure,
      measureReal_restrict_apply MeasurableSet.univ, univ_inter, inv_mul_cancel₀ hEc_rpos.ne']
  have hseg : ofMeasure ρ ∈ openSegment ℝ ν₁ ν₂ := by
    refine ⟨ρ.real E, ρ.real Eᶜ, hE_rpos, hEc_rpos, hE_sum, ?_⟩
    dsimp only [ν₁, ν₂]
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hE_rpos.ne', mul_inv_cancel₀ hEc_rpos.ne',
      one_smul, one_smul, restrict_add_compl_eq ρ hE]
  have hν₁_eq : ν₁ = ofMeasure ρ := hρ_ext.2 hν₁_mem hν₂_mem hseg
  have hEc_val := congrArg (fun τ : RadonSignedMeasure Ω ↦ τ Eᶜ) hν₁_eq
  dsimp only [ν₁] at hEc_val
  rw [smul_apply, ofMeasure_apply hE.compl, ofMeasure_apply hE.compl,
    measureReal_restrict_apply hE.compl, compl_inter_self, measureReal_empty, mul_zero] at hEc_val
  exact hEc_rpos.ne hEc_val

/-- **Extreme points of the total-variation unit ball**: on a nonempty second-countable metric
space `Ω` with its Borel $\sigma$-algebra, the extreme points of the closed unit ball
`{μ : RadonSignedMeasure Ω | ‖μ‖ ≤ 1}` are precisely the signed Dirac point masses `± δ_x`. -/
theorem extremePoints_closedUnitBall {Ω : Type*}
    [MetricSpace Ω] [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω] :
    ({μ : RadonSignedMeasure Ω | ‖μ‖ ≤ 1}).extremePoints ℝ =
      {μ | ∃ (σ : ℝ) (x : Ω), (σ = 1 ∨ σ = -1) ∧ μ = σ • dirac x} := by
  ext μ
  constructor
  · intro hμ_ext
    -- Step 1: Show `μ ≠ 0` and `‖μ‖ = 1` by ruling out midpoint and radial decompositions.
    have hμ_le1 : ‖μ‖ ≤ 1 := hμ_ext.1
    have hμ_ne0 : μ ≠ 0 := by
      intro h0; subst h0
      obtain ⟨x₀⟩ := ‹Nonempty Ω›
      have hd1 : ‖dirac x₀‖ ≤ 1 := by rw [norm_dirac]
      have hd2 : ‖-dirac x₀‖ ≤ 1 := by rw [norm_neg, norm_dirac]
      have hseg : (0 : RadonSignedMeasure Ω) ∈ openSegment ℝ (dirac x₀) (-dirac x₀) := by
        refine ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
        rw [smul_neg, add_neg_cancel]
      have hdir0 : dirac x₀ = 0 := hμ_ext.2 hd1 hd2 hseg
      have h10 := congrArg norm hdir0
      simp [norm_dirac] at h10
    have hμ_norm_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ_ne0
    have hμ_norm1 : ‖μ‖ = 1 := by
      refine le_antisymm hμ_le1 ?_
      by_contra hlt
      have hlt' : ‖μ‖ < 1 := not_le.mp hlt
      let ν : RadonSignedMeasure Ω := ‖μ‖⁻¹ • μ
      have hν_mem : ‖ν‖ ≤ 1 := by
        dsimp only [ν]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ_norm_pos),
          inv_mul_cancel₀ hμ_norm_pos.ne']
      have h0_mem : ‖(0 : RadonSignedMeasure Ω)‖ ≤ 1 := by simp
      have hseg : μ ∈ openSegment ℝ 0 ν := by
        refine ⟨1 - ‖μ‖, ‖μ‖, sub_pos.mpr hlt', hμ_norm_pos, by ring, ?_⟩
        dsimp only [ν]
        rw [smul_zero, zero_add, smul_smul, mul_inv_cancel₀ hμ_norm_pos.ne', one_smul]
      exact hμ_ne0 (hμ_ext.2 h0_mem hν_mem hseg).symm
    -- Step 2: Use the Jordan decomposition `μ = μ⁺ - μ⁻` to prove one part vanishes.
    set p : Measure Ω := μ.toSignedMeasure.toJordanDecomposition.posPart
    set q : Measure Ω := μ.toSignedMeasure.toJordanDecomposition.negPart
    have hpq_sum : p.real Set.univ + q.real Set.univ = 1 := by
      rw [← norm_eq_posPart_add_negPart μ, hμ_norm1]
    have hp_or_q : p = 0 ∨ q = 0 := by
      by_contra hboth; push Not at hboth
      have hp_pos : 0 < p.real Set.univ :=
        ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hboth.1).ne' (measure_ne_top p _)
      have hq_pos : 0 < q.real Set.univ :=
        ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hboth.2).ne' (measure_ne_top q _)
      let μ₁ : RadonSignedMeasure Ω := (p.real Set.univ)⁻¹ • ofMeasure p
      let μ₂ : RadonSignedMeasure Ω := (q.real Set.univ)⁻¹ • (-ofMeasure q)
      have hμ₁_mem : ‖μ₁‖ ≤ 1 := by
        dsimp only [μ₁]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos), norm_ofMeasure,
          inv_mul_cancel₀ hp_pos.ne']
      have hμ₂_mem : ‖μ₂‖ ≤ 1 := by
        dsimp only [μ₂]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq_pos), norm_neg,
          norm_ofMeasure, inv_mul_cancel₀ hq_pos.ne']
      have hseg : μ ∈ openSegment ℝ μ₁ μ₂ := by
        refine ⟨p.real Set.univ, q.real Set.univ, hp_pos, hq_pos, hpq_sum, ?_⟩
        dsimp only [μ₁, μ₂]
        rw [smul_smul, smul_smul, mul_inv_cancel₀ hp_pos.ne', mul_inv_cancel₀ hq_pos.ne',
          one_smul, one_smul, ← sub_eq_add_neg]
        exact (eq_posPart_sub_negPart μ).symm
      have hμ₁_eq : μ₁ = μ := hμ_ext.2 hμ₁_mem hμ₂_mem hseg
      have hμ_nonneg : 0 ≤ μ := by
        rw [← hμ₁_eq]; dsimp only [μ₁]
        exact smul_nonneg (inv_nonneg.mpr hp_pos.le) (ofMeasure_nonneg p)
      exact hboth.2 (negPart_eq_zero_of_nonneg hμ_nonneg)
    -- Step 3: Reduce the surviving unit-mass probability measure to a Dirac mass `± δ_x`.
    rcases hp_or_q with hp0 | hq0
    · have hq_univ : q.real Set.univ = 1 := by
        rw [hp0, measureReal_zero_apply, zero_add] at hpq_sum; exact hpq_sum
      have hμ_eq : μ = -ofMeasure q := by
        calc μ = ofMeasure p - ofMeasure q := eq_posPart_sub_negPart μ
          _ = 0 - ofMeasure q := by rw [ofMeasure_eq_zero hp0]
          _ = -ofMeasure q := zero_sub _
      have hq_ext : ofMeasure q ∈ ({ν : RadonSignedMeasure Ω | ‖ν‖ ≤ 1}).extremePoints ℝ := by
        refine ⟨show ‖ofMeasure q‖ ≤ 1 by rw [norm_ofMeasure, hq_univ],
          fun ν₁ hν₁ ν₂ hν₂ hseg ↦ ?_⟩
        have hneg_seg : μ ∈ openSegment ℝ (-ν₁) (-ν₂) := by
          obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
          refine ⟨a, b, ha, hb, hab, ?_⟩
          rw [smul_neg, smul_neg, ← neg_add, heq]
          exact hμ_eq.symm
        have h1 : -ν₁ = μ := hμ_ext.2 (by simpa using hν₁) (by simpa using hν₂) hneg_seg
        exact neg_inj.mp (h1.trans hμ_eq)
      obtain ⟨x, hx⟩ := split_dirac_of_extremePoint hq_univ hq_ext
      exact ⟨-1, x, Or.inr rfl, by rw [hμ_eq, hx, neg_one_smul]⟩
    · have hp_univ : p.real Set.univ = 1 := by
        rw [hq0, measureReal_zero_apply, add_zero] at hpq_sum; exact hpq_sum
      have hμ_eq : μ = ofMeasure p := by
        calc μ = ofMeasure p - ofMeasure q := eq_posPart_sub_negPart μ
          _ = ofMeasure p - 0 := by rw [ofMeasure_eq_zero hq0]
          _ = ofMeasure p := sub_zero _
      obtain ⟨x, hx⟩ := split_dirac_of_extremePoint hp_univ (hμ_eq ▸ hμ_ext)
      exact ⟨1, x, Or.inl rfl, by rw [hμ_eq, hx, one_smul]⟩
  · rintro ⟨σ, x, hσ, rfl⟩
    exact smul_dirac_mem_extremePoints_closedUnitBall hσ x

end UnitBallExtremals

/-! ### 2. Weak-$*$ Topology, Preadjoint Existence, and TV Subdifferential -/

private lemma continuousMap_norm_eq_iSup_abs {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (q : C(K, ℝ)) : ‖q‖ = ⨆ x : K, |q x| := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  exact iSup_congr fun x ↦ Real.norm_eq_abs (q x)

section WeakStarAndSubdifferential

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Canonical `ℝ`-linear map identifying `RadonSignedMeasure K` with `WeakDual ℝ C(K, ℝ)` via the
compact signed Riesz–Markov–Kakutani equivalence. -/
@[expose]
def toWeakDual : RadonSignedMeasure K →ₗ[ℝ] WeakDual ℝ C(K, ℝ) :=
  StrongDual.toWeakDual.toLinearMap.comp
    (signedRieszMarkovEquiv (K := K)).symm.toLinearEquiv.toLinearMap

/-- Definitional expansion of `RadonSignedMeasure.toWeakDual`. -/
theorem toWeakDual_def (μ : RadonSignedMeasure K) :
    toWeakDual μ = StrongDual.toWeakDual (signedRieszMarkovEquiv.symm μ) := rfl

/-- Evaluation of `RadonSignedMeasure.toWeakDual μ` at a continuous function `f : C(K, ℝ)`. -/
@[simp, grind =]
theorem toWeakDual_apply (μ : RadonSignedMeasure K) (f : C(K, ℝ)) :
    toWeakDual μ f = μ.toContinuousMapDual f := rfl

/-- `RadonSignedMeasure.toWeakDual` is bijective. -/
theorem toWeakDual_bijective : Function.Bijective (toWeakDual (K := K)) :=
  StrongDual.toWeakDual.bijective.comp (signedRieszMarkovEquiv (K := K)).symm.bijective

/-- Canonical bilinear pairing between `RadonSignedMeasure K` and `C(K, ℝ)` given by integration
`μ ↦ f ↦ μ.toContinuousMapDual f`. -/
@[expose]
def pairing : RadonSignedMeasure K →ₗ[ℝ] C(K, ℝ) →ₗ[ℝ] ℝ where
  toFun μ := μ.toContinuousMapDual.toLinearMap
  map_add' μ ν := by ext f; simp [map_add]
  map_smul' c μ := by ext f; simp [map_smul]

/-- Definitional expansion of `RadonSignedMeasure.pairing`. -/
theorem pairing_def (μ : RadonSignedMeasure K) :
    pairing μ = μ.toContinuousMapDual.toLinearMap := rfl

/-- Evaluation of `RadonSignedMeasure.pairing` at `μ` and `f`. -/
@[simp, grind =]
theorem pairing_apply (μ : RadonSignedMeasure K) (f : C(K, ℝ)) :
    pairing μ f = μ.toContinuousMapDual f := rfl

/-- **Weak-$*$ compactness of total-variation closed balls**: for every radius `r : ℝ`, the image
of `{μ : RadonSignedMeasure K | ‖μ‖ ≤ r}` under `toWeakDual` is compact in `WeakDual ℝ C(K, ℝ)`. -/
theorem isCompact_toWeakDual_closedBall (r : ℝ) :
    IsCompact (toWeakDual '' {μ : RadonSignedMeasure K | ‖μ‖ ≤ r}) := by
  have heq : toWeakDual '' {μ : RadonSignedMeasure K | ‖μ‖ ≤ r} =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(K, ℝ)) r := by
    ext φ
    simp only [mem_image, mem_ofPred_eq, mem_preimage, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      rw [toWeakDual_def, StrongDual.toStrongDual_toWeakDual,
        LinearIsometryEquiv.norm_map]
      exact hμ
    · intro hφ
      refine ⟨signedRieszMarkovEquiv (WeakDual.toStrongDual φ), ?_, ?_⟩
      · rw [LinearIsometryEquiv.norm_map]; exact hφ
      · rw [toWeakDual_def, LinearIsometryEquiv.symm_apply_apply]; rfl
  rw [heq]
  exact WeakDual.isCompact_closedBall 0 r

/-- **Preadjoint existence for weak-$*$-to-norm continuous operators into an inner product space**:
if `Y` is a real inner product space and `L : RadonSignedMeasure K →ₗ[ℝ] Y` is weak-$*$-to-norm
continuous (i.e. `φ ↦ L (signedRieszMarkovEquiv (WeakDual.toStrongDual φ))` is continuous from
`WeakDual ℝ C(K, ℝ)` to `Y`), then there exists a unique continuous linear operator
`L_star : Y →L[ℝ] C(K, ℝ)` satisfying `⟪L μ, y⟫_ℝ = μ.toContinuousMapDual (L_star y)` for all
`μ : RadonSignedMeasure K` and `y : Y`. -/
theorem exists_preadjoint_of_weakStarContinuous {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (L : RadonSignedMeasure K →ₗ[ℝ] Y)
    (hL : Continuous (fun φ : WeakDual ℝ C(K, ℝ) ↦
      L (signedRieszMarkovEquiv (WeakDual.toStrongDual φ)))) :
    ∃! L_star : Y →L[ℝ] C(K, ℝ),
      ∀ (μ : RadonSignedMeasure K) (y : Y),
        ⟪L μ, y⟫_ℝ = μ.toContinuousMapDual (L_star y) := by
  -- Step 1: Represent each weak-*-continuous functional `φ ↦ ⟪L (Φ φ), y⟫` by `raw y : C(K, ℝ)`.
  have hcomp_cont (y : Y) : Continuous (fun φ : WeakDual ℝ C(K, ℝ) ↦
      ⟪L (signedRieszMarkovEquiv (WeakDual.toStrongDual φ)), y⟫_ℝ) :=
    hL.inner continuous_const
  have hfunc (y : Y) : ∃ f : C(K, ℝ),
      ∀ φ : WeakDual ℝ C(K, ℝ),
        ⟪L (signedRieszMarkovEquiv (WeakDual.toStrongDual φ)), y⟫_ℝ = φ f := by
    let Λ : WeakDual ℝ C(K, ℝ) →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun φ ↦ ⟪L (signedRieszMarkovEquiv (WeakDual.toStrongDual φ)), y⟫_ℝ
            map_add' := fun φ₁ φ₂ ↦ by simp only [map_add, inner_add_left]
            map_smul' := fun c φ ↦ by
              simp only [map_smul, inner_smul_left, RingHom.id_apply, RCLike.conj_to_real,
                smul_eq_mul] }
        cont := hcomp_cont y }
    obtain ⟨f, hf⟩ := WeakDual.exists_eq_eval Λ
    exact ⟨f, fun φ ↦ by simpa [Λ] using congrArg (fun T : WeakDual ℝ C(K, ℝ) →L[ℝ] ℝ ↦ T φ) hf⟩
  -- Step 2: Deduce uniqueness via Dirac masses and assemble the linear map `rawLin`.
  have huniq_f (y : Y) {f₁ f₂ : C(K, ℝ)}
      (h₁ : ∀ μ : RadonSignedMeasure K, ⟪L μ, y⟫_ℝ = μ.toContinuousMapDual f₁)
      (h₂ : ∀ μ : RadonSignedMeasure K, ⟪L μ, y⟫_ℝ = μ.toContinuousMapDual f₂) : f₁ = f₂ := by
    ext x
    have hx₁ := h₁ (dirac x)
    have hx₂ := h₂ (dirac x)
    rw [toContinuousMapDual_dirac] at hx₁ hx₂
    exact hx₁.symm.trans hx₂
  let raw : Y → C(K, ℝ) := fun y ↦ (hfunc y).choose
  have hraw_eq (μ : RadonSignedMeasure K) (y : Y) :
      ⟪L μ, y⟫_ℝ = μ.toContinuousMapDual (raw y) := by
    have h := (hfunc y).choose_spec (toWeakDual μ)
    rw [toWeakDual_def, StrongDual.toStrongDual_toWeakDual,
      LinearIsometryEquiv.apply_symm_apply] at h
    exact h
  let rawLin : Y →ₗ[ℝ] C(K, ℝ) :=
    { toFun := raw
      map_add' := fun y₁ y₂ ↦ huniq_f (y₁ + y₂) (fun μ ↦ hraw_eq μ (y₁ + y₂)) (fun μ ↦ by
        rw [inner_add_right, hraw_eq μ y₁, hraw_eq μ y₂, map_add])
      map_smul' := fun c y ↦ huniq_f (c • y) (fun μ ↦ hraw_eq μ (c • y)) (fun μ ↦ by
        simp only [inner_smul_right, hraw_eq μ y, map_smul, smul_eq_mul, RingHom.id_apply]) }
  -- Step 3: Bound `L` on the weak-* compact TV unit ball to upgrade `rawLin` to `Y →L[ℝ] C(K, ℝ)`.
  have hbdd_ball : Bornology.IsBounded (L '' {μ : RadonSignedMeasure K | ‖μ‖ ≤ 1}) := by
    have himg : L '' {μ : RadonSignedMeasure K | ‖μ‖ ≤ 1} =
        (fun φ : WeakDual ℝ C(K, ℝ) ↦
          L (signedRieszMarkovEquiv (WeakDual.toStrongDual φ))) ''
            (toWeakDual '' {μ : RadonSignedMeasure K | ‖μ‖ ≤ 1}) := by
      ext y
      simp only [mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨μ, hμ, rfl⟩
        refine ⟨toWeakDual μ, ⟨μ, hμ, rfl⟩, ?_⟩
        rw [toWeakDual_def, StrongDual.toStrongDual_toWeakDual,
          LinearIsometryEquiv.apply_symm_apply]
      · rintro ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩
        refine ⟨μ, hμ, ?_⟩
        rw [toWeakDual_def, StrongDual.toStrongDual_toWeakDual,
          LinearIsometryEquiv.apply_symm_apply]
    rw [himg]
    exact ((isCompact_toWeakDual_closedBall 1).image hL).isBounded
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Y)).mp hbdd_ball
  have hC_nn : 0 ≤ C := by
    have h0 : L 0 ∈ Metric.closedBall (0 : Y) C := hC ⟨0, by simp, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using h0
  have hraw_bound (y : Y) : ‖rawLin y‖ ≤ C * ‖y‖ := by
    rw [ContinuousMap.norm_le _ (mul_nonneg hC_nn (norm_nonneg y))]
    intro x
    have hdx_ball : L (dirac x) ∈ Metric.closedBall (0 : Y) C :=
      hC ⟨dirac x, show ‖dirac x‖ ≤ 1 by rw [norm_dirac], rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hdx_ball
    have hval : rawLin y x = ⟪L (dirac x), y⟫_ℝ := by
      have h := hraw_eq (dirac x) y
      rw [toContinuousMapDual_dirac] at h
      exact h.symm
    rw [hval, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (L (dirac x)) y).trans
      (mul_le_mul_of_nonneg_right hdx_ball (norm_nonneg y))
  let L_star : Y →L[ℝ] C(K, ℝ) := rawLin.mkContinuous C hraw_bound
  refine ⟨L_star, fun μ y ↦ hraw_eq μ y, fun T hT ↦ ?_⟩
  ext y x
  exact congrArg (fun f : C(K, ℝ) ↦ f x) (huniq_f y (fun μ ↦ hT μ y) (fun μ ↦ hraw_eq μ y))

private lemma toContinuousMapDual_apply_le (μ : RadonSignedMeasure K) (q : C(K, ℝ)) :
    μ.toContinuousMapDual q ≤ ‖μ‖ * ‖q‖ := by
  calc μ.toContinuousMapDual q ≤ ‖μ.toContinuousMapDual q‖ := Real.le_norm_self _
    _ ≤ ‖μ.toContinuousMapDual‖ * ‖q‖ := μ.toContinuousMapDual.le_opNorm q
    _ = ‖μ‖ * ‖q‖ := by rw [LinearIsometry.norm_map]

/-- **Signed Dirac attainment of the TV unit-ball pairing supremum**: on a nonempty compact
metric space `K`, every `q : C(K, ℝ)` attains `⨆ x : K, |q x|` at some signed Dirac mass
`σ • dirac x₀` (`σ ∈ {1, -1}`) with `|q x₀| = ‖q‖`. -/
private lemma exists_smul_dirac_pairing_eq_iSup_abs [Nonempty K] (q : C(K, ℝ)) :
    ∃ (σ : ℝ) (x₀ : K), (σ = 1 ∨ σ = -1) ∧ |q x₀| = ‖q‖ ∧
      (σ • dirac x₀).toContinuousMapDual q = ⨆ x : K, |q x| := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_abs.comp q.continuous).continuousOn
  have hq_norm : |q x₀| = ‖q‖ := by
    refine le_antisymm ?_ ?_
    · rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm q x₀
    · rw [ContinuousMap.norm_le _ (abs_nonneg _)]
      intro x; rw [Real.norm_eq_abs]; exact hx₀ (mem_univ x)
  have hq_eq : |q x₀| = ⨆ x : K, |q x| := hq_norm.trans (continuousMap_norm_eq_iSup_abs q)
  rcases le_total 0 (q x₀) with hq | hq
  · refine ⟨1, x₀, Or.inl rfl, hq_norm, ?_⟩
    rw [one_smul, toContinuousMapDual_dirac, ← hq_eq, abs_of_nonneg hq]
  · refine ⟨-1, x₀, Or.inr rfl, hq_norm, ?_⟩
    rw [neg_one_smul, map_neg, _root_.neg_apply, toContinuousMapDual_dirac, ← hq_eq,
      abs_of_nonpos hq]

/-- **Attainment of the TV unit-ball pairing supremum**: on a nonempty compact metric space `K`,
every `q : C(K, ℝ)` attains `⨆ x : K, |q x|` at some measure `μ` in the closed total-variation
unit ball. -/
theorem exists_mem_closedUnitBall_pairing_eq_iSup_abs [Nonempty K] (q : C(K, ℝ)) :
    ∃ μ : RadonSignedMeasure K, ‖μ‖ ≤ 1 ∧ μ.toContinuousMapDual q = ⨆ x : K, |q x| := by
  obtain ⟨σ, x₀, hσ, _, hq⟩ := exists_smul_dirac_pairing_eq_iSup_abs q
  refine ⟨σ • dirac x₀, ?_, hq⟩
  rw [norm_smul_dirac]
  rcases hσ with rfl | rfl <;> norm_num

/-- **Supremum of continuous-function pairing over the TV unit ball**: on a nonempty compact metric
space `K`, for every `q : C(K, ℝ)`, the supremum of `μ ↦ μ.toContinuousMapDual q` over the closed
total-variation unit ball equals `⨆ x : K, |q x|`. -/
theorem sSup_pairing_closedUnitBall [Nonempty K] (q : C(K, ℝ)) :
    sSup ((fun μ : RadonSignedMeasure K ↦ μ.toContinuousMapDual q) ''
      {μ : RadonSignedMeasure K | ‖μ‖ ≤ 1}) = ⨆ x : K, |q x| := by
  rw [← continuousMap_norm_eq_iSup_abs q]
  have hne : ((fun μ : RadonSignedMeasure K ↦ μ.toContinuousMapDual q) ''
      {μ : RadonSignedMeasure K | ‖μ‖ ≤ 1}).Nonempty :=
    ⟨0, 0, by simp, by simp⟩
  have hle_norm : ∀ μ : RadonSignedMeasure K, ‖μ‖ ≤ 1 → μ.toContinuousMapDual q ≤ ‖q‖ :=
    fun μ hμ ↦ (toContinuousMapDual_apply_le μ q).trans
      ((mul_le_mul_of_nonneg_right hμ (norm_nonneg q)).trans (one_mul _).le)
  have hbdd : BddAbove ((fun μ : RadonSignedMeasure K ↦ μ.toContinuousMapDual q) ''
      {μ : RadonSignedMeasure K | ‖μ‖ ≤ 1}) :=
    ⟨‖q‖, fun _ ⟨μ, hμ, hEq⟩ ↦ hEq ▸ hle_norm μ hμ⟩
  refine le_antisymm (csSup_le hne fun _ ⟨μ, hμ, hEq⟩ ↦ hEq ▸ hle_norm μ hμ) ?_
  obtain ⟨μ₀, hμ₀, hq₀⟩ := exists_mem_closedUnitBall_pairing_eq_iSup_abs q
  rw [continuousMap_norm_eq_iSup_abs q, ← hq₀]
  exact le_csSup hbdd ⟨μ₀, hμ₀, rfl⟩

private lemma integrable_continuous_of_finite (ρ : Measure K) [IsFiniteMeasure ρ]
    (q : C(K, ℝ)) : Integrable q ρ :=
  Integrable.of_bound q.continuous.aestronglyMeasurable ‖q‖
    (ae_of_all _ fun x ↦ q.norm_coe_le_norm x)

private lemma support_subset_of_integral_eq {ρ : Measure K} [IsFiniteMeasure ρ]
    {q : C(K, ℝ)} {α : ℝ} (hle : ∀ x : K, q x ≤ α)
    (heq : ∫ x, q x ∂ρ = α * ρ.real Set.univ) :
    ρ.support ⊆ {x : K | q x = α} := by
  have hint_q : Integrable q ρ := integrable_continuous_of_finite ρ q
  have hint_diff : Integrable (fun x ↦ α - q x) ρ := (integrable_const α).sub hint_q
  have hnn : 0 ≤ fun x ↦ α - q x := fun x ↦ sub_nonneg.mpr (hle x)
  have hint0 : ∫ x, (α - q x) ∂ρ = 0 := by
    rw [integral_sub (integrable_const α) hint_q, integral_const, smul_eq_mul,
      mul_comm (ρ.real Set.univ) α, heq, sub_self]
  have hae : (fun x ↦ α - q x) =ᵐ[ρ] 0 :=
    (integral_eq_zero_iff_of_nonneg hnn hint_diff).mp hint0
  have hae_eq : {x : K | q x = α} ∈ ae ρ := by
    filter_upwards [hae] with x hx
    exact (sub_eq_zero.mp hx).symm
  have hclosed : IsClosed {x : K | q x = α} :=
    isClosed_eq q.continuous continuous_const
  exact Measure.support_subset_of_isClosed hclosed hae_eq

/-- **Subdifferential of the weighted total-variation norm**: for `α > 0`,
`μ : RadonSignedMeasure K`, and `q : C(K, ℝ)`, `q` lies in the subdifferential of `ν ↦ α * ‖ν‖` at
`μ` (for `RadonSignedMeasure.pairing`) if and only if `|q x| ≤ α` everywhere on `K`, `q = α` on the
support of `μ⁺`, and `q = -α` on the support of `μ⁻`. -/
theorem mem_subdifferential_tv_iff {α : ℝ} (hα : 0 < α)
    (μ : RadonSignedMeasure K) (q : C(K, ℝ)) :
    q ∈ TauCeti.subdifferential (pairing (K := K))
      (fun ν ↦ ((α * ‖ν‖ : ℝ) : EReal)) μ ↔
      (∀ x : K, |q x| ≤ α) ∧
        μ.toSignedMeasure.toJordanDecomposition.posPart.support ⊆ {x : K | q x = α} ∧
        μ.toSignedMeasure.toJordanDecomposition.negPart.support ⊆ {x : K | q x = -α} := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  set p : Measure K := μ.toSignedMeasure.toJordanDecomposition.posPart
  set n : Measure K := μ.toSignedMeasure.toJordanDecomposition.negPart
  have hnorm_μ : ‖μ‖ = p.real Set.univ + n.real Set.univ := norm_eq_posPart_add_negPart μ
  have hpair_μ : μ.toContinuousMapDual q = ∫ x, q x ∂p - ∫ x, q x ∂n :=
    toContinuousMapDual_apply μ q
  constructor
  · -- Step 1: Extract `‖q‖_∞ ≤ α` and saturation `⟨μ, q⟩ = α ‖μ‖`, forcing support inclusions.
    intro hsub
    have hbd_all (ν : RadonSignedMeasure K) : ν.toContinuousMapDual q ≤ α * ‖ν‖ := by
      have h1 := hsub (μ + ν)
      simp only [add_sub_cancel_left, pairing_apply] at h1
      have htri : ‖μ + ν‖ ≤ ‖μ‖ + ‖ν‖ := norm_add_le μ ν
      nlinarith [mul_le_mul_of_nonneg_left htri hα.le]
    have hle_α : ∀ x : K, |q x| ≤ α := fun x ↦ by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h := hbd_all (-dirac x)
        rw [map_neg, _root_.neg_apply, toContinuousMapDual_dirac,
          norm_neg, norm_dirac, mul_one] at h
        linarith
      · have h := hbd_all (dirac x)
        rw [toContinuousMapDual_dirac, norm_dirac, mul_one] at h
        exact h
    have heq_μ : μ.toContinuousMapDual q = α * ‖μ‖ := by
      refine le_antisymm (hbd_all μ) ?_
      have h0 := hsub 0
      simp only [norm_zero, mul_zero, zero_sub, map_neg, LinearMap.neg_apply,
        pairing_apply] at h0
      linarith
    have hp_le : ∫ x, q x ∂p ≤ α * p.real Set.univ := by
      calc ∫ x, q x ∂p ≤ ∫ _x, α ∂p :=
            integral_mono (integrable_continuous_of_finite p q) (integrable_const α)
              fun x ↦ (abs_le.mp (hle_α x)).2
        _ = α * p.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
    have hn_le : ∫ x, (-q x) ∂n ≤ α * n.real Set.univ := by
      calc ∫ x, (-q x) ∂n ≤ ∫ _x, α ∂n :=
            integral_mono (integrable_continuous_of_finite n q).neg (integrable_const α)
              fun x ↦ by linarith [(abs_le.mp (hle_α x)).1]
        _ = α * n.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
    have hn_le' : -(∫ x, q x ∂n) ≤ α * n.real Set.univ := by
      rwa [integral_neg] at hn_le
    have hp_eq : ∫ x, q x ∂p = α * p.real Set.univ := by
      rw [hpair_μ, hnorm_μ] at heq_μ
      linarith
    have hn_eq : ∫ x, (-q x) ∂n = α * n.real Set.univ := by
      rw [hpair_μ, hnorm_μ] at heq_μ
      rw [integral_neg]
      linarith
    refine ⟨hle_α, ?_, ?_⟩
    · exact support_subset_of_integral_eq (fun x ↦ (abs_le.mp (hle_α x)).2) hp_eq
    · have hsub_neg := support_subset_of_integral_eq (q := -q)
        (fun x ↦ by change -q x ≤ α; linarith [(abs_le.mp (hle_α x)).1]) hn_eq
      intro x hx
      have hqx : (-q) x = α := hsub_neg hx
      change q x = -α
      change -q x = α at hqx
      linarith
  · -- Step 2: Combine `q = ±α` on `supp(μ^±)` with `|q| ≤ α` to deduce the subgradient bound.
    rintro ⟨hle_α, hsupp_p, hsupp_n⟩ ν
    have hp_eq : ∫ x, q x ∂p = α * p.real Set.univ := by
      have hae : q =ᵐ[p] fun _ ↦ α := by
        filter_upwards [Measure.support_mem_ae (μ := p)] with x hx
        exact hsupp_p hx
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_comm]
    have hn_eq : ∫ x, q x ∂n = (-α) * n.real Set.univ := by
      have hae : q =ᵐ[n] fun _ ↦ -α := by
        filter_upwards [Measure.support_mem_ae (μ := n)] with x hx
        exact hsupp_n hx
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_comm]
    have hμ_eq : μ.toContinuousMapDual q = α * ‖μ‖ := by
      rw [hpair_μ, hp_eq, hn_eq, hnorm_μ]; ring
    have hν_le : ν.toContinuousMapDual q ≤ α * ‖ν‖ := by
      have hq_norm : ‖q‖ ≤ α := by
        rw [ContinuousMap.norm_le _ hα.le]
        intro x; rw [Real.norm_eq_abs]; exact hle_α x
      exact (toContinuousMapDual_apply_le ν q).trans
        ((mul_le_mul_of_nonneg_left hq_norm (norm_nonneg ν)).trans (mul_comm _ _).le)
    simp only [map_sub, LinearMap.sub_apply, pairing_apply]
    linarith

end WeakStarAndSubdifferential

/-! ### 3. Concrete Nontrivial Witnesses on `unitInterval` -/

section Witnesses

private lemma unitInterval_zero_ne_one : (0 : unitInterval) ≠ (1 : unitInterval) := by
  intro h
  have hval := congrArg Subtype.val h
  norm_num at hval

/-- Positive witness on `unitInterval`: `dirac 0` is an extreme point of the closed total-variation
unit ball of `RadonSignedMeasure unitInterval`. -/
theorem dirac_zero_mem_extremePoints_unitInterval :
    dirac (0 : unitInterval) ∈
      ({μ : RadonSignedMeasure unitInterval | ‖μ‖ ≤ 1}).extremePoints ℝ := by
  rw [extremePoints_closedUnitBall]
  exact ⟨1, 0, Or.inl rfl, (one_smul ℝ _).symm⟩

/-- Negative witness on `unitInterval`: the midpoint `(1/2 : ℝ) • dirac 0 + (1/2 : ℝ) • dirac 1`
is not an extreme point of the closed total-variation unit ball. -/
theorem half_dirac_notMem_extremePoints_unitInterval :
    (1 / 2 : ℝ) • dirac (0 : unitInterval) + (1 / 2 : ℝ) • dirac (1 : unitInterval) ∉
      ({μ : RadonSignedMeasure unitInterval | ‖μ‖ ≤ 1}).extremePoints ℝ := by
  intro hmem
  rw [extremePoints_closedUnitBall] at hmem
  rcases hmem with ⟨σ, x, _, heq⟩
  have h01 := unitInterval_zero_ne_one
  have hval0 := congrArg (fun τ : RadonSignedMeasure unitInterval ↦ τ {(0 : unitInterval)}) heq
  have hval1 := congrArg (fun τ : RadonSignedMeasure unitInterval ↦ τ {(1 : unitInterval)}) heq
  simp only [add_apply, smul_apply, dirac_apply _ (measurableSet_singleton _),
    mem_singleton_iff, indicator_of_mem, Pi.one_apply, mul_one] at hval0 hval1
  have h0' : (1 / 2 : ℝ) = σ * ({(0 : unitInterval)} : Set unitInterval).indicator 1 x := by
    simpa [h01, h01.symm] using hval0
  have h1' : (1 / 2 : ℝ) = σ * ({(1 : unitInterval)} : Set unitInterval).indicator 1 x := by
    simpa [h01, h01.symm] using hval1
  by_cases hx0 : x = 0
  · subst hx0
    simp [h01] at h1'
  · simp [hx0] at h0'

/-- Positive and negative subdifferential witness on `unitInterval`: for `α = 1` and
`μ = dirac 0 - dirac 1`, the continuous function `x ↦ 1 - 2x` belongs to the TV subdifferential at
`μ`, whereas the constant function `1` does not. -/
theorem subdifferential_tv_unitInterval_witness :
    let μ : RadonSignedMeasure unitInterval := dirac 0 - dirac 1
    let q_pos : C(unitInterval, ℝ) := ⟨fun x ↦ 1 - 2 * (x : ℝ), by fun_prop⟩
    let q_neg : C(unitInterval, ℝ) := ContinuousMap.const unitInterval 1
    q_pos ∈ TauCeti.subdifferential (pairing (K := unitInterval))
        (fun ν ↦ (((1 : ℝ) * ‖ν‖ : ℝ) : EReal)) μ ∧
      q_neg ∉ TauCeti.subdifferential (pairing (K := unitInterval))
        (fun ν ↦ (((1 : ℝ) * ‖ν‖ : ℝ) : EReal)) μ := by
  intro μ q_pos q_neg
  have h01 := unitInterval_zero_ne_one
  have hms : (Measure.dirac (0 : unitInterval)) ⟂ₘ (Measure.dirac (1 : unitInterval)) := by
    refine ⟨{(1 : unitInterval)}, measurableSet_singleton 1, ?_, ?_⟩
    · rw [Measure.dirac_apply' 0 (measurableSet_singleton 1)]
      simp [h01]
    · rw [Measure.dirac_apply' 1 (measurableSet_singleton 1).compl]
      simp
  have hjd : μ.toSignedMeasure.toJordanDecomposition =
      ⟨Measure.dirac 0, Measure.dirac 1, hms⟩ := by
    refine SignedMeasure.toJordanDecomposition_eq ?_
    rfl
  have hsupp_dirac (x : unitInterval) : (Measure.dirac x).support = {x} := by
    ext y
    constructor
    · intro hy
      by_contra hyx
      have hopen : IsOpen ({x}ᶜ : Set unitInterval) := isClosed_singleton.isOpen_compl
      have hpos := (Measure.mem_support_iff_forall y).mp hy ({x}ᶜ) (hopen.mem_nhds hyx)
      rw [Measure.dirac_apply' x hopen.measurableSet] at hpos
      simp at hpos
    · intro hy
      rw [mem_singleton_iff] at hy; subst hy
      rw [Measure.mem_support_iff_forall]
      intro U hU
      rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
      exact zero_lt_one
  rw [mem_subdifferential_tv_iff zero_lt_one, mem_subdifferential_tv_iff zero_lt_one,
    hjd]
  simp only [hsupp_dirac, singleton_subset_iff, mem_ofPred_eq]
  constructor
  · refine ⟨fun x ↦ ?_, ?_, ?_⟩
    · change |1 - 2 * (x : ℝ)| ≤ 1
      have hx0 : 0 ≤ (x : ℝ) := x.2.1
      have hx1 : (x : ℝ) ≤ 1 := x.2.2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change 1 - 2 * (0 : ℝ) = 1; norm_num
    · change 1 - 2 * (1 : ℝ) = -1; norm_num
  · rintro ⟨_, _, hneg⟩
    change (1 : ℝ) = -1 at hneg
    norm_num at hneg

end Witnesses

end RadonSignedMeasure

end MeasureTheory

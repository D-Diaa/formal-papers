/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeasureTheory.ApproximateTangent.Basic
public import PaperLib.Geometry.MeasureTheory.NormalFlowDecomposition.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import PaperLib.Geometry.MeasureTheory.NormalFlowDecomposition.SmirnovDecomposition
import PaperLib.Meta.Megatheorem
import TauCeti.Analysis.ConstantSpeed
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Covering.HausdorffDensity
import TauCeti.MeasureTheory.Function.AreaFormula.Curve
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Šilhavý's Rectifiable Structure Theorem for Divergence-Measure Fields

Šilhavý's structure theorem for divergence-measure vector fields (M. Šilhavý 2008, *Quaderni di
Matematica* Vol. 20, pp. 217–237, Theorem 3.1), derived as a corollary of the full
Smirnov–Paolini–Stepanov decomposition pillar
(`PaperLib.Geometry.MeasureTheory.smirnov_normalFlow_decomposition`): for every
$F \in \mathcal{DM}^n(\mathbb{R}^n)$, the positive upper $1$-density support
$S = \{x \mid \Theta^{*1}(|F|, x) > 0\}$ is countably $1$-rectifiable,
$|F \llcorner S| \ll \mathcal{H}^1 \llcorner S$, and on every measurable subset $T \subseteq S$
with $\mathcal{H}^1(T) < \infty$, the Radon–Nikodym vector density
$d(F \llcorner S)/d(\mathcal{H}^1 \llcorner S)$ lies in an approximate tangent $1$-plane of $T$ at
$\mathcal{H}^1$-almost every point of $T$.

## Main declarations

- `MeasureTheory.silhavy_divergenceMeasure_decomposition`
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

section ProofHelpers

variable {n : ℕ}

/-! ### Step 1: Curve Area-Formula Nullity -/

private lemma variation_curveVectorMeasure_eq_zero_of_h1_inter_eq_zero
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0} (hγ : LipschitzOnWith K γ (Icc (0 : ℝ) 1))
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B)
    (hnull : μHE[1] (B ∩ γ '' Icc (0 : ℝ) 1) = 0) :
    (curveVectorMeasure γ).variation B = 0 := by
  let γc : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ γ (max 0 (min 1 t))
  have hclamp_mem : ∀ t : ℝ, max (0 : ℝ) (min 1 t) ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_eq : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → max (0 : ℝ) (min 1 t) = t := fun ht ↦ by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hγc : Measurable γc :=
    (hγ.continuousOn.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      hclamp_mem).measurable
  have hderiv : Integrable (deriv γ) (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    have hγu : LipschitzOnWith K γ (uIcc (0 : ℝ) 1) := by rwa [uIcc_of_le zero_le_one]
    exact hγu.absolutelyContinuousOnInterval.integrableOn_deriv_Ioc
  have hmeas_g : Measurable (fun t : ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γc t)) :=
    (measurable_const.indicator hB).comp hγc
  let μ₀ := (volume.restrict (Icc (0 : ℝ) 1)).withDensityᵥ (deriv γ)
  have hle : (curveVectorMeasure γ).variation B ≤
      ∫⁻ t in Icc (0 : ℝ) 1, ‖deriv γ t‖ₑ * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γc t) := by
    rw [curveVectorMeasure_def]
    calc (μ₀.map γc).variation B
        ≤ (μ₀.variation.map γc) B := VectorMeasure.variation_map_le B
      _ = ((volume.restrict (Icc (0 : ℝ) 1)).withDensity fun t ↦ ‖deriv γ t‖ₑ) (γc ⁻¹' B) := by
            rw [Measure.map_apply hγc hB, Measure.variation_withDensityᵥ hderiv]
      _ = ∫⁻ t in γc ⁻¹' B, ‖deriv γ t‖ₑ ∂(volume.restrict (Icc (0 : ℝ) 1)) :=
            withDensity_apply _ (hγc hB)
      _ = ∫⁻ t in Icc (0 : ℝ) 1, ‖deriv γ t‖ₑ * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γc t) := by
            rw [← lintegral_indicator (hγc hB)]
            congr 1; funext t; by_cases ht : γc t ∈ B <;> simp [ht]
  have hzero : ∫⁻ t in Icc (0 : ℝ) 1,
      ‖deriv γ t‖ₑ * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γc t) = 0 := by
    rw [hγ.lintegral_enorm_deriv_mul_eq_lintegral_tsum hmeas_g]
    have hae : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∑' t : ↥(Icc (0 : ℝ) 1 ∩ γ ⁻¹' {y}),
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γc t.1)) =ᵐ[μHE[1]]
        fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
      by_cases hyimg : y ∈ γ '' Icc (0 : ℝ) 1
      · have hyB : y ∉ B := fun h ↦ hy ⟨h, hyimg⟩
        refine tsum_eq_zero_iff.mpr fun t ↦ ?_
        have hγct : γc t.1 = y := by
          dsimp only [γc]
          rw [hclamp_eq t.2.1]
          exact t.2.2
        simp [hγct, hyB]
      · have : IsEmpty ↥(Icc (0 : ℝ) 1 ∩ γ ⁻¹' {y}) :=
          ⟨fun ⟨t, ht, hgt⟩ ↦ hyimg ⟨t, ht, hgt⟩⟩
        exact tsum_empty
    simpa using lintegral_congr_ae hae
  exact le_antisymm (hle.trans_eq hzero) bot_le

/-! ### Step 2: Variation Vanishing on Curve-Null Sets and Absolute Continuity -/

private lemma variation_eq_zero_of_forall_lipCurve_h1_inter_eq_zero
    {F F₀ G : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))}
    {ν₀ η : Measure C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))}
    (hFG : F = F₀ + G)
    (hF₀ : PaperLib.Geometry.MeasureTheory.IsUnitSpeedCurveSuperposition F₀ ν₀)
    (hG : IsCurveSuperposition G μp μm η)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B)
    (hnull : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
      LipschitzOnWith K γ (Icc (0 : ℝ) 1) → μHE[1] (B ∩ γ '' Icc (0 : ℝ) 1) = 0) :
    F.variation B = 0 := by
  obtain ⟨_, hspeed, _, hvar₀⟩ :=
    (PaperLib.Geometry.MeasureTheory.isUnitSpeedCurveSuperposition_def F₀ ν₀).mp hF₀
  have hF0_B : F₀.variation B = 0 := by
    rw [hvar₀ B hB]
    have hae : (fun α ↦ (curveVectorMeasure (clampUnitCurve α)).variation B) =ᵐ[ν₀]
        fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [hspeed] with α hα
      exact variation_curveVectorMeasure_eq_zero_of_h1_inter_eq_zero
        hα.lipschitzOnWith hB (hnull _ _ hα.lipschitzOnWith)
    simpa using lintegral_congr_ae hae
  have hG_B : G.variation B = 0 := by
    obtain ⟨_, hsimp, _, _, _, hvar⟩ := (isCurveSuperposition_def G μp μm η).mp hG
    rw [hvar B hB]
    have hae : (fun α ↦ (curveVectorMeasure (clampUnitCurve α)).variation B) =ᵐ[η]
        fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [hsimp] with α hα
      obtain ⟨⟨K, hK⟩, _⟩ := (isSimpleOrConstLipCurve_def α).mp hα
      exact variation_curveVectorMeasure_eq_zero_of_h1_inter_eq_zero
        hK.lipschitzOnWith hB (hnull _ _ hK.lipschitzOnWith)
    simpa using lintegral_congr_ae hae
  refine le_antisymm ?_ bot_le
  calc F.variation B = (F₀ + G).variation B := by rw [hFG]
    _ ≤ F₀.variation B + G.variation B := VectorMeasure.variation_add_le B
    _ = 0 := by rw [hF0_B, hG_B, add_zero]

private lemma variation_restrict_ac_hausdorffMeasure
    {F F₀ G : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))}
    {ν₀ η : Measure C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))}
    (hFG : F = F₀ + G)
    (hF₀ : PaperLib.Geometry.MeasureTheory.IsUnitSpeedCurveSuperposition F₀ ν₀)
    (hG : IsCurveSuperposition G μp μm η)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) :
    (F.restrict S).variation ≪ μHE[1].restrict S := by
  intro B hB0
  obtain ⟨B', hBB', hB'm, hB'0⟩ := exists_measurable_superset_of_null hB0
  rw [Measure.restrict_apply hB'm] at hB'0
  have hF_B' : F.variation (B' ∩ S) = 0 :=
    variation_eq_zero_of_forall_lipCurve_h1_inter_eq_zero hFG hF₀ hG (hB'm.inter hS)
      fun γ _ _ ↦ measure_mono_null inter_subset_left hB'0
  refine measure_mono_null hBB' ?_
  rw [VectorMeasure.variation_restrict hS, Measure.restrict_apply hB'm]
  exact hF_B'

/-! ### Step 3: Greedy Countable $1$-Rectifiable Exhaustion -/

private lemma countablyRectifiable_image_lipCurve
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0} (hγ : LipschitzOnWith K γ (Icc (0 : ℝ) 1)) :
    TauCeti.CountablyRectifiable 1 (γ '' Icc (0 : ℝ) 1) := by
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin n) := fun u ↦ γ (u 0)
  let A : Set (EuclideanSpace ℝ (Fin 1)) := {u | u 0 ∈ Icc (0 : ℝ) 1}
  have hg : LipschitzOnWith K g A := fun u hu v hv ↦ by
    have hproj : edist (u 0) (v 0) ≤ edist u v := by
      rw [edist_dist, edist_dist]
      exact ENNReal.ofReal_le_ofReal (by
        rw [dist_eq_norm, dist_eq_norm]
        simpa using PiLp.norm_apply_le (u - v) (0 : Fin 1))
    exact (hγ hu hv).trans (by gcongr)
  have himg : g '' A = γ '' Icc (0 : ℝ) 1 := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u 0, hu, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨EuclideanSpace.single (0 : Fin 1) t, ?_, ?_⟩
      · simpa [A] using ht
      · simp [g]
  rw [← himg]
  exact TauCeti.CountablyRectifiable.of_lipschitzOnWith hg

private lemma density_level_hausdorff_le_variation
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    [VectorMeasure.HasBoundedVariation F]
    (k : ℕ) {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : B ⊆ {x | (1 / (k + 1 : ℝ≥0∞)) < upperDensity1 F.variation x}) :
    (1 / (k + 1 : ℝ≥0∞)) * μHE[1] B ≤ F.variation B := by
  have hfreq : ∀ x ∈ B, ∃ᶠ r in 𝓝[>] (0 : ℝ),
      (1 / (k + 1 : ℝ≥0∞)) * ENNReal.ofReal (2 * r) ^ (1 : ℝ) ≤
        F.variation (Metric.closedBall x r) := fun x hx ↦ by
    have hlt : 1 / (k + 1 : ℝ≥0∞) <
        limsup (fun r : ℝ ↦ F.variation (Metric.ball x r) / ENNReal.ofReal (2 * r)) (𝓝[>] 0) := by
      simpa only [mem_ofPred_eq, upperDensity1_def] using hB hx
    have hfreq' := frequently_lt_of_lt_limsup (by isBoundedDefault) hlt
    refine (hfreq'.and_eventually self_mem_nhdsWithin).mono fun r hr ↦ ?_
    have h2r_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * r) :=
      ENNReal.ofReal_pos.mpr (by linarith [hr.2])
    rw [ENNReal.rpow_one]
    exact (((ENNReal.lt_div_iff_mul_lt (Or.inl h2r_pos.ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp hr.1).le).trans
      (measure_mono Metric.ball_subset_closedBall)
  rw [Measure.euclideanHausdorffMeasure_one]
  exact Measure.mul_hausdorffMeasure_le_measure F.variation zero_le_one hfreq

private lemma countablyRectifiable_densitySupport1
    {F F₀ G : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    [VectorMeasure.HasBoundedVariation F]
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))}
    {ν₀ η : Measure C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))}
    (hFG : F = F₀ + G)
    (hF₀ : PaperLib.Geometry.MeasureTheory.IsUnitSpeedCurveSuperposition F₀ ν₀)
    (hG : IsCurveSuperposition G μp μm η) :
    TauCeti.CountablyRectifiable 1 (densitySupport1 F.variation) := by
  classical
  let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    {x | (1 / (k + 1 : ℝ≥0∞)) < upperDensity1 F.variation x}
  have hS_eq : densitySupport1 F.variation = ⋃ k : ℕ, A k := by
    ext x
    simp only [mem_densitySupport1_iff, A, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hpos
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
      refine ⟨k, (?_ : (1 : ℝ≥0∞) / (k + 1 : ℝ≥0∞) ≤ (k : ℝ≥0∞)⁻¹).trans_lt hk⟩
      rw [one_div]
      exact ENNReal.inv_le_inv.mpr (by norm_cast; omega)
    · rintro ⟨k, hk⟩
      exact (ENNReal.div_pos one_ne_zero (by finiteness)).trans hk
  rw [hS_eq]
  refine TauCeti.CountablyRectifiable.iUnion fun k ↦ ?_
  have hc_pos : (0 : ℝ≥0∞) < 1 / (k + 1 : ℝ≥0∞) := ENNReal.div_pos one_ne_zero (by finiteness)
  have hAk_meas : MeasurableSet (A k) :=
    measurableSet_lt measurable_const (measurable_upperDensity1 F.variation)
  have hAk_fin : μHE[1] (A k) < ⊤ := by
    have hle := density_level_hausdorff_le_variation (F := F) k (Subset.rfl : A k ⊆ A k)
    have hfin := hle.trans_lt (measure_lt_top F.variation (A k))
    rcases eq_or_ne (μHE[1] (A k)) 0 with h0 | hne
    · simp [h0]
    · exact ((ENNReal.mul_lt_top_iff.mp hfin).resolve_right (by simp [hne])).2
  -- Class of all Lipschitz curves on `[0, 1]`.
  let LipCurve := {γ : ℝ → EuclideanSpace ℝ (Fin n) // ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc 0 1)}
  let img (c : LipCurve) : Set (EuclideanSpace ℝ (Fin n)) := c.1 '' Icc (0 : ℝ) 1
  have himg_meas : ∀ c : LipCurve, MeasurableSet (img c) := fun c ↦ by
    obtain ⟨K, hK⟩ := c.2
    exact (isCompact_Icc.image_of_continuousOn hK.continuousOn).isClosed.measurableSet
  have himg_rect : ∀ c : LipCurve, TauCeti.CountablyRectifiable 1 (img c) := fun c ↦ by
    obtain ⟨K, hK⟩ := c.2
    exact countablyRectifiable_image_lipCurve hK
  let supCap (U : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ := ⨆ c : LipCurve, μHE[1] (U ∩ img c)
  have hchoose : ∀ U : Set (EuclideanSpace ℝ (Fin n)), U ⊆ A k →
      ∃ c : LipCurve, supCap U ≤ 2 * μHE[1] (U ∩ img c) := fun U hU ↦ by
    have hsup_lt : supCap U < ⊤ :=
      (iSup_le fun c ↦ measure_mono (inter_subset_left.trans hU)).trans_lt hAk_fin
    by_cases h0 : supCap U = 0
    · refine ⟨⟨0, 0, (LipschitzWith.const 0).lipschitzOnWith⟩, ?_⟩
      simp [h0]
    · have hhalf : supCap U / 2 < supCap U := ENNReal.half_lt_self h0 hsup_lt.ne
      obtain ⟨c, hc⟩ := lt_iSup_iff.mp hhalf
      refine ⟨c, ?_⟩
      have hmul : (2 : ℝ≥0∞) * (supCap U / 2) ≤ 2 * μHE[1] (U ∩ img c) := by gcongr
      rwa [ENNReal.mul_div_cancel (by norm_num) (by finiteness)] at hmul
  -- Greedy induction capturing at least half the remaining supremum at each step.
  let stepPair : Set (EuclideanSpace ℝ (Fin n)) →
      Set (EuclideanSpace ℝ (Fin n)) × LipCurve := fun U ↦
    if hU : U ⊆ A k then
      let c := Classical.choose (hchoose U hU)
      (U \ img c, c)
    else
      (U, ⟨0, 0, (LipschitzWith.const 0).lipschitzOnWith⟩)
  let seq : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    Nat.rec (A k) (fun _ U ↦ (stepPair U).1)
  have hseq_sub : ∀ j, seq j ⊆ A k := fun j ↦ by
    induction j with
    | zero => exact Subset.rfl
    | succ j ih =>
      change (stepPair (seq j)).1 ⊆ A k
      simp only [stepPair, ih, ↓reduceDIte]
      exact sdiff_subset.trans ih
  let γseq : ℕ → LipCurve := fun j ↦ (stepPair (seq j)).2
  have hseq_succ : ∀ j, seq (j + 1) = seq j \ img (γseq j) := fun j ↦ by
    change (stepPair (seq j)).1 = seq j \ img (stepPair (seq j)).2
    simp only [stepPair, hseq_sub j, ↓reduceDIte]
  have hseq_anti : Antitone seq := antitone_nat_of_succ_le fun j ↦ by
    rw [hseq_succ j]; exact sdiff_subset
  have hseq_meas : ∀ j, MeasurableSet (seq j) := fun j ↦ by
    induction j with
    | zero => exact hAk_meas
    | succ j ih => rw [hseq_succ j]; exact ih.diff (himg_meas (γseq j))
  have hcap : ∀ j, supCap (seq j) ≤ 2 * μHE[1] (seq j ∩ img (γseq j)) := fun j ↦ by
    have hspec := Classical.choose_spec (hchoose (seq j) (hseq_sub j))
    have hγ_eq : γseq j = Classical.choose (hchoose (seq j) (hseq_sub j)) := by
      simp only [γseq, stepPair, hseq_sub j, ↓reduceDIte]
    rwa [hγ_eq]
  -- Captured slices `D j = seq j ∩ img (γseq j)` are pairwise disjoint subsets of `A k`.
  let D : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦ seq j ∩ img (γseq j)
  have hD_meas : ∀ j, MeasurableSet (D j) := fun j ↦ (hseq_meas j).inter (himg_meas (γseq j))
  have hD_disj : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    have hsub : seq j ⊆ seq (i + 1) := hseq_anti (Nat.succ_le_of_lt hlt)
    have hx_diff := hsub hxj.1
    rw [hseq_succ i] at hx_diff
    exact hx_diff.2 hxi.2
  have hsum_lt : (∑' j, μHE[1] (D j)) < ⊤ := by
    rw [← measure_iUnion hD_disj hD_meas]
    exact (measure_mono (iUnion_subset fun j ↦ inter_subset_left.trans (hseq_sub j))).trans_lt
      hAk_fin
  -- Remainder `U_inf = A k \ ⋃ j, img (γseq j)` has zero intersection with every Lipschitz curve.
  let U_inf : Set (EuclideanSpace ℝ (Fin n)) := A k \ ⋃ j, img (γseq j)
  have hU_inf_meas : MeasurableSet U_inf :=
    hAk_meas.diff (MeasurableSet.iUnion fun j ↦ himg_meas (γseq j))
  have hU_inf_sub : ∀ j, U_inf ⊆ seq j := fun j ↦ by
    induction j with
    | zero => exact sdiff_subset
    | succ j ih =>
      rw [hseq_succ j]
      intro x hx
      exact ⟨ih hx, fun hmem ↦ hx.2 (mem_iUnion.mpr ⟨j, hmem⟩)⟩
  have hU_inf_curve_null : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
      LipschitzOnWith K γ (Icc (0 : ℝ) 1) → μHE[1] (U_inf ∩ γ '' Icc (0 : ℝ) 1) = 0 := by
    intro γ K hγ
    let c : LipCurve := ⟨γ, K, hγ⟩
    have hle_j : ∀ j, μHE[1] (U_inf ∩ img c) ≤ 2 * μHE[1] (D j) := fun j ↦
      (measure_mono (inter_subset_inter_left _ (hU_inf_sub j))).trans
        ((le_iSup (fun c' : LipCurve ↦ μHE[1] (seq j ∩ img c')) c).trans (hcap j))
    by_contra hne
    have hpos : 0 < μHE[1] (U_inf ∩ img c) := pos_iff_ne_zero.mpr hne
    have hdiv_pos : 0 < μHE[1] (U_inf ∩ img c) / 2 :=
      ENNReal.div_pos hpos.ne' (by finiteness)
    have hconst_le : ∀ j, μHE[1] (U_inf ∩ img c) / 2 ≤ μHE[1] (D j) := fun j ↦ by
      rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by finiteness)), mul_comm]
      exact hle_j j
    have htop : (∑' _ : ℕ, μHE[1] (U_inf ∩ img c) / 2) = ⊤ :=
      ENNReal.tsum_const_eq_top_of_ne_zero hdiv_pos.ne'
    have hle_top : (⊤ : ℝ≥0∞) ≤ ∑' j, μHE[1] (D j) :=
      htop ▸ tsum_le_tsum hconst_le
    exact hsum_lt.not_ge hle_top
  have hF_U_inf : F.variation U_inf = 0 :=
    variation_eq_zero_of_forall_lipCurve_h1_inter_eq_zero hFG hF₀ hG hU_inf_meas hU_inf_curve_null
  have hH1_U_inf : μHE[1] U_inf = 0 := by
    have hle := density_level_hausdorff_le_variation (F := F) k (sdiff_subset : U_inf ⊆ A k)
    rw [hF_U_inf, nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.resolve_left hc_pos.ne'
  have hAk_cov : A k ⊆ U_inf ∪ ⋃ j, img (γseq j) := subset_sdiff_union _ _
  exact ((TauCeti.CountablyRectifiable.of_null hH1_U_inf).union
    (TauCeti.CountablyRectifiable.iUnion fun j ↦ himg_rect (γseq j))).mono hAk_cov

/-! ### Step 4: Tangent Alignment Along Lipschitz Curves -/

private lemma deriv_mem_of_isApproximateTangentPlaneAt
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0} (hγ : LipschitzOnWith K γ (Icc (0 : ℝ) 1))
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT_meas : MeasurableSet T)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {v : EuclideanSpace ℝ (Fin n)} (hdiff : HasDerivAt γ v t)
    (hdens : Tendsto (fun δ : ℝ ↦
      volume ({s ∈ Icc (0 : ℝ) 1 | γ s ∈ T} ∩ Metric.closedBall t δ) /
        volume (Metric.closedBall t δ)) (𝓝[>] 0) (𝓝 1))
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hTan : IsApproximateTangentPlaneAt 1 T (γ t) P) :
    v ∈ P := by
  by_contra hvP
  let w : EuclideanSpace ℝ (Fin n) := v - P.starProjection v
  have hw_ne : w ≠ 0 := by
    intro h0
    have heq : P.starProjection v = v := (sub_eq_zero.mp h0).symm
    exact hvP (Submodule.starProjection_eq_self_iff.mp heq)
  have hw_orth : w ∈ Pᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hc_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let c : ℝ := ‖w‖
  let u : EuclideanSpace ℝ (Fin n) := c⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos), inv_mul_cancel₀ hc_pos.ne']
  have hu_orth : u ∈ Pᗮ := Pᗮ.smul_mem c⁻¹ hw_orth
  have huv : ⟪u, v⟫_ℝ = c := by
    have hwp : ⟪w, P.starProjection v⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem P v) hw_orth
    have hwv : ⟪w, v⟫_ℝ = c * c := by
      have hv_split : v = w + P.starProjection v := by simp [w]
      conv_lhs => rw [hv_split]
      rw [inner_add_right, hwp, add_zero, real_inner_self_eq_norm_mul_norm]
    rw [real_inner_smul_left, hwv, inv_mul_cancel_left₀ hc_pos.ne']
  have hM_pos : 0 < ‖v‖ := by
    have : v ≠ 0 := fun hv0 ↦ hvP (hv0 ▸ P.zero_mem)
    exact norm_pos_iff.mpr this
  let M : ℝ := ‖v‖
  have hc_le_M : c ≤ M := by
    have := abs_real_inner_le_norm u v
    rw [huv, hu_norm, one_mul, abs_of_pos hc_pos] at this
    exact this
  let L : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪u, z - γ t⟫_ℝ
  have hL_lip : LipschitzWith 1 L := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, L, ← inner_sub_right,
      sub_sub_sub_cancel_right]
    calc |⟪u, z₁ - z₂⟫_ℝ| ≤ ‖u‖ * ‖z₁ - z₂‖ := abs_real_inner_le_norm u (z₁ - z₂)
      _ = dist z₁ z₂ := by rw [hu_norm, one_mul, dist_eq_norm]
  have hL_le_infDist : ∀ z : EuclideanSpace ℝ (Fin n),
      |L z| ≤ Metric.infDist (z - γ t) (P : Set (EuclideanSpace ℝ (Fin n))) := fun z ↦ by
    rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun p ↦ ?_
    have hup : ⟪u, (p : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal p.2 hu_orth
    have hinner : ⟪u, (z - γ t) - (p : EuclideanSpace ℝ (Fin n))⟫_ℝ = L z := by
      rw [inner_sub_right, hup, sub_zero]
    calc |L z| = |⟪u, (z - γ t) - (p : EuclideanSpace ℝ (Fin n))⟫_ℝ| := by rw [hinner]
      _ ≤ ‖u‖ * ‖(z - γ t) - (p : EuclideanSpace ℝ (Fin n))‖ := abs_real_inner_le_norm _ _
      _ = dist (z - γ t) (p : EuclideanSpace ℝ (Fin n)) := by
          rw [hu_norm, one_mul, dist_eq_norm]
  let g : ℝ → ℝ := fun s ↦ L (γ s)
  -- First-order Taylor control near `t`.
  have htaylor : ∀ᶠ s in 𝓝 t, ‖γ s - γ t - (s - t) • v‖ ≤ (c / 4) * |s - t| := by
    have hlim := hasDerivAt_iff_isLittleO.mp hdiff
    have hbound := hlim.bound (show 0 < c / 4 by linarith)
    filter_upwards [hbound] with s hs
    simpa [Real.norm_eq_abs] using hs
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp htaylor
  let δ₀ : ℝ := min (δ₁ / 2) (min t (1 - t))
  have hδ₀_pos : 0 < δ₀ := by
    simp only [δ₀, lt_min_iff]
    exact ⟨half_pos hδ₁_pos, ht.1, sub_pos.mpr ht.2⟩
  have hIcc_sub : ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ → Icc (t - δ) (t + δ) ⊆ Icc (0 : ℝ) 1 := by
    intro δ _ hδ s hs
    have h1 : δ ≤ t := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : δ ≤ 1 - t := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hball_taylor : ∀ {s : ℝ}, |s - t| ≤ δ₀ →
      ‖γ s - γ t - (s - t) • v‖ ≤ (c / 4) * |s - t| := by
    intro s hs
    apply hδ₁
    rw [Real.dist_eq]
    have hlt : δ₀ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
    exact hs.trans_lt hlt
  have hdist_le : ∀ {s : ℝ}, |s - t| ≤ δ₀ → dist (γ s) (γ t) ≤ 2 * M * |s - t| := by
    intro s hs
    rw [dist_eq_norm]
    have htri : ‖γ s - γ t‖ ≤ ‖γ s - γ t - (s - t) • v‖ + ‖(s - t) • v‖ := by
      have := norm_add_le (γ s - γ t - (s - t) • v) ((s - t) • v)
      simpa using this
    have h2 : ‖(s - t) • v‖ = M * |s - t| := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
    nlinarith [hball_taylor hs, h2, abs_nonneg (s - t), hc_le_M]
  have hg_err : ∀ {s : ℝ}, |s - t| ≤ δ₀ → |g s - c * (s - t)| ≤ (c / 4) * |s - t| := by
    intro s hs
    have heq : g s - c * (s - t) = ⟪u, γ s - γ t - (s - t) • v⟫_ℝ := by
      simp only [g, L, inner_sub_right, real_inner_smul_right, huv]
      ring
    rw [heq]
    calc |⟪u, γ s - γ t - (s - t) • v⟫_ℝ|
        ≤ ‖u‖ * ‖γ s - γ t - (s - t) • v‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ((c / 4) * |s - t|) := by
          rw [hu_norm]
          exact mul_le_mul_of_nonneg_left (hball_taylor hs) zero_le_one
      _ = (c / 4) * |s - t| := one_mul _
  -- Use `IsApproximateTangentPlaneAt` exterior-cone vanishing with `ε = c / (4 * M)`.
  let ε : ℝ := c / (4 * M)
  have hε_pos : 0 < ε := div_pos hc_pos (by positivity)
  have hcone_tendsto := hTan.2.2 ε hε_pos
  have hscale_tendsto : Tendsto (fun δ : ℝ ↦ 2 * M * δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun δ : ℝ ↦ 2 * M * δ) (𝓝[>] 0) (𝓝 (2 * M * 0)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_pos (by positivity) hδ
  have hcone_δ : Tendsto (fun δ : ℝ ↦
      μHE[1] {z ∈ T ∩ Metric.closedBall (γ t) (2 * M * δ) |
        ε * dist z (γ t) < Metric.infDist (z - γ t) (P : Set _)} /
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (2 * M * δ)))
      (𝓝[>] 0) (𝓝 0) := hcone_tendsto.comp hscale_tendsto
  let V₁ : ℝ≥0∞ := volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
  have hV₁_lt_top : V₁ < ⊤ := measure_closedBall_lt_top
  let lb : ℝ≥0∞ := ENNReal.ofReal (c / (2 * M)) / V₁
  have hlb_pos : 0 < lb :=
    ENNReal.div_pos (ENNReal.ofReal_pos.mpr (div_pos hc_pos (by positivity))).ne' hV₁_lt_top.ne
  -- Density condition gives `K * volume (B_δ) ≤ ENNReal.ofReal ((c / 2) * δ)` for small `δ > 0`.
  let A : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | γ s ∈ T}
  have hA_meas : MeasurableSet A := by
    let γc : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ γ (max 0 (min 1 s))
    have hclamp_mem : ∀ s : ℝ, max (0 : ℝ) (min 1 s) ∈ Icc (0 : ℝ) 1 := fun s ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hγc : Measurable γc :=
      (hγ.continuousOn.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        hclamp_mem).measurable
    have hA_eq : A = Icc (0 : ℝ) 1 ∩ γc ⁻¹' T := by
      ext s
      simp only [A, mem_ofPred_eq, mem_inter_iff, mem_preimage, γc]
      exact ⟨fun ⟨hs, hT⟩ ↦ ⟨hs, by rwa [min_eq_right hs.2, max_eq_right hs.1]⟩,
        fun ⟨hs, hT⟩ ↦ ⟨hs, by rwa [min_eq_right hs.2, max_eq_right hs.1] at hT⟩⟩
    rw [hA_eq]
    exact measurableSet_Icc.inter (hγc hT_meas)
  have hη_pos : 0 < c / (4 * ((K : ℝ) + 1)) := div_pos hc_pos (by positivity)
  let η' : ℝ := min (1 / 2) (c / (4 * ((K : ℝ) + 1)))
  have hη'_pos : 0 < η' := lt_min (by norm_num) hη_pos
  have hη'_lt_one : η' < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1m_lt : ENNReal.ofReal (1 - η') < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  have hev_dens : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (1 - η') <
        volume (A ∩ Metric.closedBall t δ) / volume (Metric.closedBall t δ) :=
    hdens.eventually (Ioi_mem_nhds h1m_lt)
  have hev_cone : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      μHE[1] {z ∈ T ∩ Metric.closedBall (γ t) (2 * M * δ) |
        ε * dist z (γ t) < Metric.infDist (z - γ t) (P : Set _)} /
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (2 * M * δ)) < lb :=
    hcone_δ.eventually (Iio_mem_nhds hlb_pos)
  have hev_small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ ≤ δ₀ := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hδ₀_pos] with δ hδ1 hδ2
    exact ⟨hδ1, hδ2.2.le⟩
  obtain ⟨δ, ⟨hδ_pos, hδ_le⟩, hdens_δ, hcone_lt⟩ :=
    (hev_small.and (hev_dens.and hev_cone)).exists
  -- Derive `lb ≤ ...` at this `δ`, contradicting `hcone_lt`.
  have hcb_eq : Metric.closedBall t δ = Icc (t - δ) (t + δ) := Real.closedBall_eq_Icc
  have hIcc_δ : Icc (t - δ) (t + δ) ⊆ Icc (0 : ℝ) 1 := hIcc_sub hδ_pos hδ_le
  have hvol_cb : volume (Metric.closedBall t δ) = ENNReal.ofReal (2 * δ) :=
    Real.volume_closedBall t δ
  have hvol_cb_ne_top : volume (Metric.closedBall t δ) ≠ ⊤ := by
    rw [hvol_cb]; exact ENNReal.ofReal_ne_top
  have hvol_cb_ne_zero : volume (Metric.closedBall t δ) ≠ 0 := by
    rw [hvol_cb]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  let A_δ : Set ℝ := A ∩ Icc (t - δ) (t + δ)
  let B_δ : Set ℝ := Icc (t - δ) (t + δ) \ A_δ
  have hB_δ_le : volume B_δ ≤ ENNReal.ofReal (2 * η' * δ) := by
    have hmul : ENNReal.ofReal (1 - η') * ENNReal.ofReal (2 * δ) ≤ volume A_δ := by
      rw [← hvol_cb, show A_δ = A ∩ Metric.closedBall t δ by rw [hcb_eq]]
      exact ((ENNReal.lt_div_iff_mul_lt (Or.inl hvol_cb_ne_zero) (Or.inl hvol_cb_ne_top)).mp
        hdens_δ).le
    have hB_eq : B_δ = Metric.closedBall t δ \ A := by
      ext s; simp [B_δ, A_δ, hcb_eq]
    have hsplit : volume (Metric.closedBall t δ ∩ A) + volume (Metric.closedBall t δ \ A) =
        volume (Metric.closedBall t δ) := measure_inter_add_sdiff _ hA_meas
    have hsum_le : ENNReal.ofReal (1 - η') * ENNReal.ofReal (2 * δ) + volume B_δ ≤
        ENNReal.ofReal (2 * δ) := by
      calc ENNReal.ofReal (1 - η') * ENNReal.ofReal (2 * δ) + volume B_δ
          ≤ volume A_δ + volume B_δ := by gcongr
        _ = volume (Metric.closedBall t δ) := by
            rw [show A_δ = Metric.closedBall t δ ∩ A by rw [inter_comm, hcb_eq], hB_eq, hsplit]
        _ = ENNReal.ofReal (2 * δ) := hvol_cb
    have hdecomp : ENNReal.ofReal (2 * δ) =
        ENNReal.ofReal (1 - η') * ENNReal.ofReal (2 * δ) + ENNReal.ofReal (2 * η' * δ) := by
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    exact ENNReal.le_of_add_le_add_left
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (hsum_le.trans_eq hdecomp)
  -- Lower bound on `volume (g '' (A_δ \ {t}))` via IVT.
  have hg_cont : ContinuousOn g (Icc (t - δ) (t + δ)) :=
    hL_lip.continuous.comp_continuousOn (hγ.continuousOn.mono hIcc_δ)
  have hg_left : g (t - δ) ≤ -(3 / 4) * c * δ := by
    have hst : |(t - δ) - t| = δ := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
    have herr := hg_err (s := t - δ) (hst.symm ▸ hδ_le)
    rw [hst, sub_sub_cancel_left] at herr
    linarith [(abs_le.mp herr).2]
  have hg_right : (3 / 4) * c * δ ≤ g (t + δ) := by
    have hst : |(t + δ) - t| = δ := by rw [add_sub_cancel_left, abs_of_pos hδ_pos]
    have herr := hg_err (s := t + δ) (hst.symm ▸ hδ_le)
    rw [hst, add_sub_cancel_left] at herr
    linarith [(abs_le.mp herr).1]
  have hivt : Icc (-(3 / 4) * c * δ) ((3 / 4) * c * δ) ⊆ g '' Icc (t - δ) (t + δ) := by
    have hsub : Icc (-(3 / 4) * c * δ) ((3 / 4) * c * δ) ⊆ Icc (g (t - δ)) (g (t + δ)) :=
      Icc_subset_Icc hg_left hg_right
    exact hsub.trans (intermediate_value_Icc (by linarith) hg_cont)
  have hcov_g : Icc (-(3 / 4) * c * δ) ((3 / 4) * c * δ) \ {0} ⊆
      g '' (A_δ \ {t}) ∪ g '' B_δ := by
    intro y ⟨hyI, hy0⟩
    obtain ⟨s, hsI, rfl⟩ := hivt hyI
    by_cases hsA : s ∈ A_δ
    · left
      refine ⟨s, ⟨hsA, fun hst ↦ hy0 ?_⟩, rfl⟩
      subst hst
      simp [g, L]
    · right
      exact ⟨s, ⟨hsI, hsA⟩, rfl⟩
  have hg_lip : LipschitzOnWith K g (Icc (t - δ) (t + δ)) := by
    have h1 := hL_lip.lipschitzOnWith (s := γ '' Icc (t - δ) (t + δ))
    have h2 := hγ.mono hIcc_δ
    have hcomp := h1.comp h2 (mapsTo_image γ _)
    rw [one_mul] at hcomp
    exact hcomp
  have hvol_gB : volume (g '' B_δ) ≤ ENNReal.ofReal ((c / 2) * δ) := by
    have hle := (hg_lip.mono (sdiff_subset : B_δ ⊆ Icc (t - δ) (t + δ))).hausdorffMeasure_image_le
      zero_le_one
    rw [hausdorffMeasure_real, ENNReal.rpow_one] at hle
    calc volume (g '' B_δ)
        ≤ (K : ℝ≥0∞) * volume B_δ := hle
      _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal (2 * η' * δ) := by gcongr
      _ = ENNReal.ofReal ((K : ℝ) * (2 * η' * δ)) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
      _ ≤ ENNReal.ofReal ((c / 2) * δ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hη_le : η' ≤ c / (4 * ((K : ℝ) + 1)) := min_le_right _ _
          have hK0 : (0 : ℝ) ≤ K := NNReal.coe_nonneg K
          have h1 : (K : ℝ) * (2 * η' * δ) ≤
              ((K : ℝ) + 1) * (2 * (c / (4 * ((K : ℝ) + 1))) * δ) := by
            nlinarith [mul_le_mul_of_nonneg_left hη_le hK0]
          have h2 : ((K : ℝ) + 1) * (2 * (c / (4 * ((K : ℝ) + 1))) * δ) = (c / 2) * δ := by
            have hpos : (K : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hpos]
            ring
          linarith
  have hvol_lhs : volume (Icc (-(3 / 4) * c * δ) ((3 / 4) * c * δ) \ {0}) =
      ENNReal.ofReal ((3 / 2) * c * δ) := by
    rw [measure_sdiff_null (measure_singleton 0), Real.volume_Icc]
    congr 1; ring
  have hvol_gA : ENNReal.ofReal (c * δ) ≤ volume (g '' (A_δ \ {t})) := by
    have hsum : ENNReal.ofReal ((3 / 2) * c * δ) ≤ volume (g '' (A_δ \ {t})) +
        ENNReal.ofReal ((c / 2) * δ) := by
      calc ENNReal.ofReal ((3 / 2) * c * δ)
          = volume (Icc (-(3 / 4) * c * δ) ((3 / 4) * c * δ) \ {0}) := hvol_lhs.symm
        _ ≤ volume (g '' (A_δ \ {t}) ∪ g '' B_δ) := measure_mono hcov_g
        _ ≤ volume (g '' (A_δ \ {t})) + volume (g '' B_δ) := measure_union_le _ _
        _ ≤ volume (g '' (A_δ \ {t})) + ENNReal.ofReal ((c / 2) * δ) := by gcongr
    have hsplit : ENNReal.ofReal ((3 / 2) * c * δ) =
        ENNReal.ofReal (c * δ) + ENNReal.ofReal ((c / 2) * δ) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    rw [hsplit] at hsum
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hsum
  -- Show `γ '' (A_δ \ {t}) ⊆ E_r` where `E_r` is the exterior cone set at radius `2 * M * δ`.
  let E_r : Set (EuclideanSpace ℝ (Fin n)) :=
    {z ∈ T ∩ Metric.closedBall (γ t) (2 * M * δ) |
      ε * dist z (γ t) < Metric.infDist (z - γ t) (P : Set _)}
  have hγA_sub : γ '' (A_δ \ {t}) ⊆ E_r := by
    rintro _ ⟨s, ⟨⟨⟨_, hsT⟩, hsI⟩, hst⟩, rfl⟩
    have hst_le : |s - t| ≤ δ := by
      rw [abs_le]; constructor <;> linarith [hsI.1, hsI.2]
    have hst_pos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
    have hst_δ0 : |s - t| ≤ δ₀ := hst_le.trans hδ_le
    refine ⟨⟨hsT, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall]
      exact (hdist_le hst_δ0).trans (mul_le_mul_of_nonneg_left hst_le (by positivity))
    · have hgs_lb : (3 / 4) * c * |s - t| ≤ |g s| := by
        have herr := hg_err hst_δ0
        have htri : c * |s - t| - |g s| ≤ |g s - c * (s - t)| := by
          have := abs_sub_abs_le_abs_sub (c * (s - t)) (g s)
          rw [abs_sub_comm, abs_mul, abs_of_pos hc_pos] at this
          exact this
        linarith
      have hε_ub : ε * dist (γ s) (γ t) ≤ (1 / 2) * c * |s - t| := by
        have hM_ne : M ≠ 0 := hM_pos.ne'
        calc ε * dist (γ s) (γ t)
            ≤ (c / (4 * M)) * (2 * M * |s - t|) :=
              mul_le_mul_of_nonneg_left (hdist_le hst_δ0) hε_pos.le
          _ = (1 / 2) * c * |s - t| := by field_simp [hM_ne]; ring
      have hstrict : (1 / 2) * c * |s - t| < (3 / 4) * c * |s - t| := by nlinarith
      exact (hε_ub.trans_lt hstrict).trans_le (hgs_lb.trans (hL_le_infDist (γ s)))
  have hE_r_lb : ENNReal.ofReal (c * δ) ≤ μHE[1] E_r := by
    have hcomp : g '' (A_δ \ {t}) = L '' (γ '' (A_δ \ {t})) := by
      rw [← image_comp]; rfl
    have hL_meas := (hL_lip.lipschitzOnWith (s := E_r)).hausdorffMeasure_image_le zero_le_one
    rw [hausdorffMeasure_real, ENNReal.coe_one, ENNReal.one_rpow, one_mul,
      ← Measure.euclideanHausdorffMeasure_one] at hL_meas
    calc ENNReal.ofReal (c * δ)
        ≤ volume (g '' (A_δ \ {t})) := hvol_gA
      _ = volume (L '' (γ '' (A_δ \ {t}))) := by rw [hcomp]
      _ ≤ volume (L '' E_r) := measure_mono (image_mono hγA_sub)
      _ ≤ μHE[1] E_r := hL_meas
  have hvol_Euc : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (2 * M * δ)) =
      ENNReal.ofReal (2 * M * δ) * V₁ := by
    rw [Measure.addHaar_closedBall' volume (0 : EuclideanSpace ℝ (Fin 1)) (by positivity),
      finrank_euclideanSpace_fin, pow_one]
  have hlb_le : lb ≤ μHE[1] E_r /
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (2 * M * δ)) := by
    rw [hvol_Euc]
    calc lb = ENNReal.ofReal (c / (2 * M)) / V₁ := rfl
      _ = ENNReal.ofReal (c * δ) / (ENNReal.ofReal (2 * M * δ) * V₁) := by
          conv_rhs =>
            rw [div_eq_mul_inv, ENNReal.mul_inv
              (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top),
              ← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv]
          congr 1
          rw [ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * M),
            ENNReal.mul_div_mul_right _ _ (ENNReal.ofReal_pos.mpr hδ_pos).ne'
              ENNReal.ofReal_ne_top, ← ENNReal.ofReal_div_of_pos (by positivity)]
      _ ≤ μHE[1] E_r / (ENNReal.ofReal (2 * M * δ) * V₁) :=
          ENNReal.div_le_div_right hE_r_lb _
  exact hcone_lt.not_ge hlb_le

/-! ### Step 5 Helper: Vanishing of Line Integrals of Normal Vector Fields -/

private lemma curve_integral_normalField_eq_zero
    {T T' : Set (EuclideanSpace ℝ (Fin n))} (hT_meas : MeasurableSet T) (hT'_sub_T : T' ⊆ T)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ_zero : ∀ x, x ∉ T' → φ x = 0)
    (hφ_orth : ∀ x ∈ T', ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      IsApproximateTangentPlaneAt 1 T x P ∧ φ x ∈ Pᗮ)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0} (hγ : LipschitzOnWith K γ (Icc (0 : ℝ) 1)) :
    ∫ t in Icc (0 : ℝ) 1, ⟪φ (γ t), deriv γ t⟫_ℝ = 0 := by
  have hγu : LipschitzOnWith K γ (uIcc (0 : ℝ) 1) := by rwa [uIcc_of_le zero_le_one]
  have hdiff_ae : ∀ᵐ t ∂volume, t ∈ uIcc (0 : ℝ) 1 → DifferentiableAt ℝ γ t :=
    hγu.absolutelyContinuousOnInterval.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  let A' : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | γ s ∈ T'}
  let A : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | γ s ∈ T}
  have hA'_sub : A' ⊆ A := fun s ⟨hs, hT'⟩ ↦ ⟨hs, hT'_sub_T hT'⟩
  have hdens_A' : ∀ᵐ t ∂volume, t ∈ A' →
      Tendsto (fun δ : ℝ ↦ volume (A' ∩ Metric.closedBall t δ) /
        volume (Metric.closedBall t δ)) (𝓝[>] 0) (𝓝 1) := by
    have h0 := nonpos_iff_eq_zero.mp ((Measure.le_restrict_apply _ _).trans_eq
      (ae_iff.mp (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume A' 1)))
    rw [ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) h0
    refine ⟨fun hall ↦ (not_imp.mp ht).2 ?_, (not_imp.mp ht).1⟩
    exact hall (fun _ ↦ t) id tendsto_id (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      simp only [Metric.mem_closedBall, dist_self, one_mul]
      exact hδ.le)
  have hae : (fun t ↦ ⟪φ (γ t), deriv γ t⟫_ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun _ ↦ (0 : ℝ) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne (1 : ℝ), hdiff_ae, hdens_A'] with
        t ht0 ht1 hdiff hdens htIcc
    by_cases hγT' : γ t ∈ T'
    · have htIoo : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne htIcc.1 (Ne.symm ht0), lt_of_le_of_ne htIcc.2 ht1⟩
      have htA' : t ∈ A' := ⟨htIcc, hγT'⟩
      have hdens_A : Tendsto (fun δ : ℝ ↦ volume (A ∩ Metric.closedBall t δ) /
          volume (Metric.closedBall t δ)) (𝓝[>] 0) (𝓝 1) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hdens htA') tendsto_const_nhds ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with δ _
          exact ENNReal.div_le_div_right (measure_mono (inter_subset_inter_left _ hA'_sub)) _
        · filter_upwards [self_mem_nhdsWithin] with δ hδ
          have hne0 : volume (Metric.closedBall t δ) ≠ 0 := by
            rw [Real.volume_closedBall]
            exact (ENNReal.ofReal_pos.mpr (by linarith [mem_Ioi.mp hδ])).ne'
          have hnetop : volume (Metric.closedBall t δ) ≠ ⊤ := by
            rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top
          rw [ENNReal.div_le_iff_le_mul (Or.inl hne0) (Or.inl hnetop), one_mul]
          exact measure_mono inter_subset_right
      obtain ⟨P, hTan, hφP⟩ := hφ_orth (γ t) hγT'
      have hderiv_mem : deriv γ t ∈ P :=
        deriv_mem_of_isApproximateTangentPlaneAt hγ hT_meas htIoo
          (hdiff (by rwa [uIcc_of_le zero_le_one])).hasDerivAt hdens_A hTan
      exact Submodule.inner_left_of_mem_orthogonal hderiv_mem hφP
    · rw [hφ_zero (γ t) hγT', inner_zero_left]
  simpa using integral_congr_ae hae

end ProofHelpers

/-- **Šilhavý's Structure Theorem for Divergence-Measure Vector Fields** (M. Šilhavý 2008,
"Divergence measure vectorfields: their structure and the divergence theorem", in
*Mathematical Modelling of Bodies with Complicated Bulk and Boundary Behavior*, Quaderni di
Matematica Vol. 20, Aracne, Napoli, pp. 217–237, Theorem 3.1): for every
$F \in \mathcal{DM}^n(\mathbb{R}^n)$, the positive upper $1$-density support
$S = \{x \mid \Theta^{*1}(|F|, x) > 0\}$ is countably $1$-rectifiable,
$|F \llcorner S| \ll \mathcal{H}^1 \llcorner S$, and on every measurable subset $T \subseteq S$
with $\mathcal{H}^1(T) < \infty$, the Radon–Nikodym vector density
$d(F \llcorner S)/d(\mathcal{H}^1 \llcorner S)$ lies in an approximate tangent $1$-plane of $T$
at $\mathcal{H}^1$-almost every point of $T$.
Derived from `PaperLib.Geometry.MeasureTheory.smirnov_normalFlow_decomposition`. -/
@[megatheorem_corollary]
theorem silhavy_divergenceMeasure_decomposition {n : ℕ}
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (hF : IsDivMeasureField F) :
    let S := densitySupport1 F.variation
    TauCeti.CountablyRectifiable 1 S ∧
    (F.restrict S).variation ≪ μHE[1].restrict S ∧
    (∀ (T : Set (EuclideanSpace ℝ (Fin n))),
      MeasurableSet T → T ⊆ S → μHE[1] T < ⊤ →
        ∀ᵐ x ∂μHE[1].restrict T,
          ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
            IsApproximateTangentPlaneAt 1 T x P ∧
            vectorRNDeriv (F.restrict S) (μHE[1].restrict S) x ∈ P) := by
  classical
  intro S
  obtain ⟨μp, μm, hdist⟩ := (isDivMeasureField_iff_exists_hasDistDiv F).mp hF
  have : VectorMeasure.HasBoundedVariation F := hdist.hasBoundedVariation
  obtain ⟨F₀, G, ν₀, η, hFG, hF₀_div, hG_div, _, hF₀_sup, hG_sup⟩ :=
    PaperLib.Geometry.MeasureTheory.smirnov_normalFlow_decomposition hdist
  have hS_meas : MeasurableSet S := measurableSet_densitySupport1 F.variation
  have hS_rect : TauCeti.CountablyRectifiable 1 S :=
    countablyRectifiable_densitySupport1 hFG hF₀_sup hG_sup
  have hS_ac : (F.restrict S).variation ≪ μHE[1].restrict S :=
    variation_restrict_ac_hausdorffMeasure hFG hF₀_sup hG_sup hS_meas
  refine ⟨hS_rect, hS_ac, ?_⟩
  -- Step 5: Tangency of `vectorRNDeriv (F.restrict S) (μHE[1].restrict S)` on every measurable
  -- `T ⊆ S` with `μHE[1] T < ⊤`.
  intro T hT_meas hTS hT_fin
  have hT_rect : TauCeti.CountablyRectifiable 1 T := hS_rect.mono hTS
  have : IsFiniteMeasure (μHE[1].restrict T) := ⟨by rw [Measure.restrict_apply_univ]; exact hT_fin⟩
  obtain ⟨Q, hQm, hQ_ae⟩ :=
    exists_measurable_approximateTangentProjection hT_rect hT_meas.nullMeasurableSet
  let bad : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ T | ¬ ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      IsApproximateTangentPlaneAt 1 T x P ∧ Q x = P.starProjection}
  have hbad_null : μHE[1] bad = 0 := by
    rw [ae_iff] at hQ_ae
    refine measure_mono_null (fun x hx ↦ ?_) hQ_ae
    exact fun h ↦ hx.2 (h hx.1)
  obtain ⟨N, hbad_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hbad_null
  let T' : Set (EuclideanSpace ℝ (Fin n)) := T \ N
  have hT'_meas : MeasurableSet T' := hT_meas.diff hN_meas
  have hT'_sub_T : T' ⊆ T := sdiff_subset
  have hT'_sub_S : T' ⊆ S := hT'_sub_T.trans hTS
  have hT'_tan : ∀ x ∈ T', ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      IsApproximateTangentPlaneAt 1 T x P ∧ Q x = P.starProjection := fun x hx ↦ by
    by_contra hno
    exact hx.2 (hbad_sub ⟨hx.1, hno⟩)
  -- Construct the bounded Borel normal test vector field `φ` on `T'`.
  let ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    vectorRNDeriv (F.restrict S) (μHE[1].restrict S)
  let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ ξ x - Q x (ξ x)
  have hξ_meas : Measurable ξ := measurable_vectorRNDeriv _ _
  have hψ_meas : Measurable ψ :=
    hξ_meas.sub ((continuous_fst.clm_apply continuous_snd).measurable.comp (hQm.prodMk hξ_meas))
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    if x ∈ T' then (if ψ x = 0 then 0 else (‖ψ x‖)⁻¹ • ψ x) else 0
  have hφ_meas : Measurable φ := by
    refine Measurable.ite hT'_meas ?_ measurable_const
    refine Measurable.ite (hψ_meas (measurableSet_singleton 0)) measurable_const ?_
    exact (hψ_meas.norm.inv).smul hψ_meas
  have hφ_bound : ∀ x, ‖φ x‖ ≤ 1 := fun x ↦ by
    dsimp only [φ]
    split_ifs with h1 h2
    · norm_num
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h2)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h2)]
    · norm_num
  have hφ_zero : ∀ x, x ∉ T' → φ x = 0 := fun x hx ↦ by
    simp only [φ, hx, ↓reduceIte]
  have hφ_orth : ∀ x ∈ T', ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      IsApproximateTangentPlaneAt 1 T x P ∧ φ x ∈ Pᗮ := fun x hx ↦ by
    obtain ⟨P, hTan, hQP⟩ := hT'_tan x hx
    refine ⟨P, hTan, ?_⟩
    simp only [φ, hx, ↓reduceIte]
    split_ifs
    · exact Pᗮ.zero_mem
    · refine Pᗮ.smul_mem _ ?_
      dsimp only [ψ]
      rw [hQP]
      exact Submodule.sub_starProjection_mem_orthogonal _
  -- (A) Evaluate `∫ᵛ x, φ x ∂[innerSL ℝ; F] = ∫ x in T', ‖ψ x‖ ∂μHE[1]`.
  have : SigmaFinite (μHE[1].restrict S) := by
    let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
      {x | (1 / (k + 1 : ℝ≥0∞)) < upperDensity1 F.variation x}
    refine ⟨⟨{
      set := fun k ↦ A k ∪ Sᶜ
      set_mem := fun _ ↦ trivial
      finite := fun k ↦ by
        rw [Measure.restrict_apply' hS_meas, union_inter_distrib_right, compl_inter_self,
          union_empty]
        have hle := density_level_hausdorff_le_variation (F := F) k
          (inter_subset_left : A k ∩ S ⊆ A k)
        have hfin := hle.trans_lt (measure_lt_top F.variation (A k ∩ S))
        rcases eq_or_ne (μHE[1] (A k ∩ S)) 0 with h0 | hne
        · simp [h0]
        · exact ((ENNReal.mul_lt_top_iff.mp hfin).resolve_right (by simp [hne])).2
      spanning := by
        ext x
        simp only [mem_iUnion, mem_union, mem_compl_iff, mem_univ, iff_true]
        by_cases hx : x ∈ S
        · obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt ((mem_densitySupport1_iff _ _).mp hx).ne'
          refine ⟨k, Or.inl ?_⟩
          exact (show (1 : ℝ≥0∞) / (k + 1 : ℝ≥0∞) ≤ (k : ℝ≥0∞)⁻¹ by
            rw [one_div]; exact ENNReal.inv_le_inv.mpr (by norm_cast; omega)).trans_lt hk
        · exact ⟨0, Or.inr hx⟩ }⟩⟩
  have hF_restrict_eq : (μHE[1].restrict S).withDensityᵥ ξ = F.restrict S :=
    withDensityᵥ_vectorRNDeriv (F.restrict S) (μHE[1].restrict S) hS_ac
  have hLHS : ∫ᵛ x, φ x ∂[innerSL ℝ; F] = ∫ x in T', ‖ψ x‖ ∂μHE[1] := by
    have hsplit_F : F = F.restrict S + F.restrict Sᶜ :=
      (VectorMeasure.restrict_add_restrict_compl (v := F) hS_meas).symm
    have : VectorMeasure.HasBoundedVariation (F.restrict S) := by
      rw [VectorMeasure.hasBoundedVariation_iff_isFiniteMeasure_variation,
        VectorMeasure.variation_restrict hS_meas]
      infer_instance
    have : VectorMeasure.HasBoundedVariation (F.restrict Sᶜ) := by
      rw [VectorMeasure.hasBoundedVariation_iff_isFiniteMeasure_variation,
        VectorMeasure.variation_restrict hS_meas.compl]
      infer_instance
    have hφ_S : (F.restrict S).Integrable φ :=
      Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (ae_of_all _ hφ_bound)
    have hφ_Sc : (F.restrict Sᶜ).Integrable φ :=
      Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (ae_of_all _ hφ_bound)
    have hSc_zero : ∫ᵛ x, φ x ∂[innerSL ℝ; F.restrict Sᶜ] = 0 := by
      rw [integral_inner_eq_integral_variation (F.restrict Sᶜ) hφ_Sc]
      have hae : (fun x ↦ ⟪φ x, vectorRNDeriv (F.restrict Sᶜ) (F.restrict Sᶜ).variation x⟫_ℝ)
          =ᵐ[(F.restrict Sᶜ).variation] fun _ ↦ (0 : ℝ) := by
        rw [VectorMeasure.variation_restrict hS_meas.compl, Filter.EventuallyEq,
          ae_restrict_iff' hS_meas.compl]
        filter_upwards with x hx
        have hxT' : x ∉ T' := fun h ↦ hx (hT'_sub_S h)
        rw [hφ_zero x hxT', inner_zero_left]
      simpa using integral_congr_ae hae
    have hS_int : ∫ᵛ x, φ x ∂[innerSL ℝ; F.restrict S] = ∫ x in S, ⟪φ x, ξ x⟫_ℝ ∂μHE[1] := by
      have hφ_wd : ((μHE[1].restrict S).withDensityᵥ ξ).Integrable φ := hF_restrict_eq.symm ▸ hφ_S
      conv_lhs => rw [← hF_restrict_eq]
      rw [VectorMeasure.integral_withDensityᵥ (innerSL ℝ)
        (integrable_vectorRNDeriv (F.restrict S) (μHE[1].restrict S)) hφ_wd]
      rfl
    have hinner_eq : ∀ x ∈ S, ⟪φ x, ξ x⟫_ℝ = T'.indicator (fun y ↦ ‖ψ y‖) x := fun x _ ↦ by
      by_cases hx : x ∈ T'
      · rw [indicator_of_mem hx]
        obtain ⟨P, _, hQP⟩ := hT'_tan x hx
        have hψ_orth : ψ x ∈ Pᗮ := by
          dsimp only [ψ]; rw [hQP]; exact Submodule.sub_starProjection_mem_orthogonal (ξ x)
        have hψ_inner : ⟪ψ x, ξ x⟫_ℝ = ‖ψ x‖ * ‖ψ x‖ := by
          have h1 : ⟪ψ x, P.starProjection (ξ x)⟫_ℝ = 0 :=
            Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem P (ξ x))
              hψ_orth
          have h2 : ξ x = ψ x + P.starProjection (ξ x) := by
            dsimp only [ψ]; rw [hQP]; abel
          conv_lhs => rw [h2]
          rw [inner_add_right, h1, add_zero, real_inner_self_eq_norm_mul_norm]
        simp only [φ, hx, ↓reduceIte]
        by_cases hψ0 : ψ x = 0
        · simp [hψ0]
        · simp only [hψ0, ↓reduceIte]
          rw [real_inner_smul_left, hψ_inner, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hψ0)]
      · rw [indicator_of_notMem hx, hφ_zero x hx, inner_zero_left]
    calc ∫ᵛ x, φ x ∂[innerSL ℝ; F]
        = ∫ᵛ x, φ x ∂[innerSL ℝ; F.restrict S] + ∫ᵛ x, φ x ∂[innerSL ℝ; F.restrict Sᶜ] := by
            conv_lhs => rw [hsplit_F]
            exact VectorMeasure.integral_add_vectorMeasure hφ_S hφ_Sc
      _ = ∫ x in S, ⟪φ x, ξ x⟫_ℝ ∂μHE[1] := by rw [hS_int, hSc_zero, add_zero]
      _ = ∫ x in S, T'.indicator (fun y ↦ ‖ψ y‖) x ∂μHE[1] :=
            setIntegral_congr_fun hS_meas hinner_eq
      _ = ∫ x in T', ‖ψ x‖ ∂μHE[1] := by
            rw [integral_indicator hT'_meas, Measure.restrict_restrict hT'_meas,
              inter_eq_left.mpr hT'_sub_S]
  -- (B) Show `∫ᵛ x, φ x ∂[innerSL ℝ; F] = 0` via the curve superpositions `ν₀` and `η`.
  have hRHS : ∫ᵛ x, φ x ∂[innerSL ℝ; F] = 0 := by
    have : VectorMeasure.HasBoundedVariation F₀ := hF₀_div.hasBoundedVariation
    have : VectorMeasure.HasBoundedVariation G := hG_div.hasBoundedVariation
    have hφ_F0 : F₀.Integrable φ :=
      Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (ae_of_all _ hφ_bound)
    have hφ_G : G.Integrable φ :=
      Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (ae_of_all _ hφ_bound)
    obtain ⟨_, hspeed, hpair₀, _⟩ :=
      (PaperLib.Geometry.MeasureTheory.isUnitSpeedCurveSuperposition_def F₀ ν₀).mp hF₀_sup
    have hpair_F0 : ∫ᵛ x, φ x ∂[innerSL ℝ; F₀] = 0 := by
      rw [hpair₀ φ hφ_meas ⟨1, hφ_bound⟩]
      have hae : (fun α ↦ ∫ t in Icc (0 : ℝ) 1,
          ⟪φ (clampUnitCurve α t), deriv (clampUnitCurve α) t⟫_ℝ) =ᵐ[ν₀] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hspeed] with α hα
        exact curve_integral_normalField_eq_zero hT_meas hT'_sub_T hφ_zero hφ_orth
          hα.lipschitzOnWith
      simpa using integral_congr_ae hae
    have hpair_G : ∫ᵛ x, φ x ∂[innerSL ℝ; G] = 0 := by
      obtain ⟨_, hsimp, _, _, hpair, _⟩ := (isCurveSuperposition_def G μp μm η).mp hG_sup
      rw [hpair φ hφ_meas ⟨1, hφ_bound⟩]
      have hae : (fun α ↦ ∫ t in Icc (0 : ℝ) 1,
          ⟪φ (clampUnitCurve α t), deriv (clampUnitCurve α) t⟫_ℝ) =ᵐ[η] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hsimp] with α hα
        obtain ⟨⟨K, hK⟩, _⟩ := (isSimpleOrConstLipCurve_def α).mp hα
        exact curve_integral_normalField_eq_zero hT_meas hT'_sub_T hφ_zero hφ_orth
          hK.lipschitzOnWith
      simpa using integral_congr_ae hae
    rw [hFG, VectorMeasure.integral_add_vectorMeasure hφ_F0 hφ_G, hpair_F0, hpair_G, add_zero]
  -- (C) Deduce `ψ x = 0` a.e. on `T'`, hence `ξ x ∈ P` a.e. on `T`.
  have hint_ψ : IntegrableOn (fun x ↦ ‖ψ x‖) T' μHE[1] := by
    have hξ_int : IntegrableOn ξ T' μHE[1] := by
      have h1 := integrable_vectorRNDeriv (F.restrict S) (μHE[1].restrict S)
      exact h1.mono_measure (Measure.restrict_mono hT'_sub_S le_rfl)
    refine Integrable.mono' hξ_int.norm hψ_meas.norm.aestronglyMeasurable ?_
    rw [ae_restrict_iff' hT'_meas]
    filter_upwards with x hx
    obtain ⟨P, _, hQP⟩ := hT'_tan x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    dsimp only [ψ]
    rw [hQP]
    have horth : ⟪ξ x - P.starProjection (ξ x), P.starProjection (ξ x)⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem P (ξ x))
        (Submodule.sub_starProjection_mem_orthogonal (ξ x))
    have hpyth : ‖(ξ x - P.starProjection (ξ x)) + P.starProjection (ξ x)‖ ^ 2 =
        ‖ξ x - P.starProjection (ξ x)‖ ^ 2 + ‖P.starProjection (ξ x)‖ ^ 2 := by
      rw [norm_add_sq_real, horth]; ring
    rw [sub_add_cancel] at hpyth
    nlinarith [sq_nonneg ‖P.starProjection (ξ x)‖, norm_nonneg (ξ x),
      norm_nonneg (ξ x - P.starProjection (ξ x))]
  have hψ_ae : ∀ᵐ x ∂μHE[1].restrict T', ‖ψ x‖ = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _) hint_ψ).mp
      (hLHS.symm.trans hRHS)
  rw [ae_restrict_iff' hT_meas]
  have hψ_ae' : ∀ᵐ x ∂μHE[1], x ∈ T' → ‖ψ x‖ = 0 := (ae_restrict_iff' hT'_meas).mp hψ_ae
  filter_upwards [hψ_ae', compl_mem_ae_iff.mpr hN_null] with x hxψ hxN hxT
  have hxT' : x ∈ T' := ⟨hxT, hxN⟩
  obtain ⟨P, hTan, hQP⟩ := hT'_tan x hxT'
  refine ⟨P, hTan, ?_⟩
  have hψ0 : ψ x = 0 := norm_eq_zero.mp (hxψ hxT')
  have hproj : P.starProjection (ξ x) = ξ x := by
    have : ξ x - P.starProjection (ξ x) = 0 := by simpa only [ψ, hQP] using hψ0
    exact (sub_eq_zero.mp this).symm
  exact Submodule.starProjection_eq_self_iff.mp hproj

end MeasureTheory

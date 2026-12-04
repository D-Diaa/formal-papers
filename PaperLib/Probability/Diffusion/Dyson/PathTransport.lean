/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.Diffusion.Dyson.Defs
public import PaperLib.Probability.Diffusion.Dyson.Labeling
public import PaperLib.Probability.Diffusion.Dyson.LyonsZheng

/-!
# Universe-Lift Transport and Drift Bridges for Ordered Dyson Paths

This module provides standard-Lean-axioms measurability and probability-law transport lemmas for
lifting filtered independent Brownian families and almost-everywhere path properties along
`ULift.{v} OrderedZPath`, together with initial-labeling and sequential-drift bridges used in
`PaperLib.Probability.DysonDiffusion.EquilibriumPillar`.

## Main definitions

* `PaperLib.ProbabilityTheory.uliftOrderedZPathSpace`,
  `PaperLib.ProbabilityTheory.uliftOrderedZPathFiltration`.

## Main results

* `PaperLib.ProbabilityTheory.measurable_uliftUp_orderedZPath`,
  `PaperLib.ProbabilityTheory.measurable_uliftDown_orderedZPath`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_map_uliftUp`,
  `PaperLib.ProbabilityTheory.map_uliftDown_map_uliftUp`,
  `PaperLib.ProbabilityTheory.ae_ulift_of_ae`,
  `PaperLib.ProbabilityTheory.isIndepBrownian_ulift`,
  `PaperLib.ProbabilityTheory.isFilteredIndepPreBrownian_ulift`.
* `PaperLib.ProbabilityTheory.ae_eval_zero_canonicalLabel_of_map_eq`,
  `PaperLib.ProbabilityTheory.dysonFullDriftNat_isde_bridge`.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling **99**, Springer Nature Switzerland (2021),
  DOI: `10.1007/978-3-030-61871-1`, Chapters 1 & 11.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Universe-Lift Transport on `OrderedZPath` -/

section ULiftTransport

/-- Pullback measurable space on `ULift.{v} OrderedZPath` induced by `ULift.down`. -/
@[expose, instance_reducible]
def uliftOrderedZPathSpace.{v} : MeasurableSpace (ULift.{v} OrderedZPath) :=
  MeasurableSpace.comap ULift.down inferInstance

/-- Local measurable space instance on `ULift.{v} OrderedZPath` given by
`uliftOrderedZPathSpace.{v}`. -/
private local instance instMeasurableSpaceULiftOrderedZPath.{v} :
    MeasurableSpace (ULift.{v} OrderedZPath) :=
  uliftOrderedZPathSpace.{v}

/-- Measurability of `ULift.up : OrderedZPath → ULift.{v} OrderedZPath` into
`uliftOrderedZPathSpace.{v}`. -/
theorem measurable_uliftUp_orderedZPath.{v} :
    @Measurable OrderedZPath (ULift.{v} OrderedZPath) inferInstance uliftOrderedZPathSpace.{v}
      ULift.up :=
  measurable_iff_comap_le.mpr (by
    change MeasurableSpace.comap ULift.up (MeasurableSpace.comap ULift.down inferInstance) ≤
      (inferInstance : MeasurableSpace OrderedZPath)
    rw [MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_id.le)

/-- Measurability of `ULift.down : ULift.{v} OrderedZPath → OrderedZPath` from
`uliftOrderedZPathSpace.{v}`. -/
theorem measurable_uliftDown_orderedZPath.{v} :
    @Measurable (ULift.{v} OrderedZPath) OrderedZPath uliftOrderedZPathSpace.{v} inferInstance
      ULift.down :=
  comap_measurable ULift.down

/-- Pullback filtration on `ULift.{v} OrderedZPath` induced by `ULift.down`. -/
@[expose] def uliftOrderedZPathFiltration.{v}
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace OrderedZPath)) :
    Filtration ℝ≥0 uliftOrderedZPathSpace.{v} where
  seq t := MeasurableSpace.comap ULift.down (ℱ t)
  mono' _ _ h := MeasurableSpace.comap_mono (ℱ.mono h)
  le' t := MeasurableSpace.comap_mono (ℱ.le t)

/-- Pushing a probability measure on `OrderedZPath` forward along `ULift.up` yields a probability
measure on `ULift.{v} OrderedZPath`. -/
theorem isProbabilityMeasure_map_uliftUp.{v} {P : Measure OrderedZPath} [IsProbabilityMeasure P] :
    @IsProbabilityMeasure (ULift.{v} OrderedZPath) uliftOrderedZPathSpace.{v}
      (@Measure.map OrderedZPath (ULift.{v} OrderedZPath) inferInstance
        uliftOrderedZPathSpace.{v} ULift.up P) := by
  refine ⟨?_⟩
  rw [Measure.map_apply measurable_uliftUp_orderedZPath.{v} MeasurableSet.univ]
  exact measure_univ

/-- Pushing `P.map ULift.up` back down along `ULift.down` recovers `P`. -/
theorem map_uliftDown_map_uliftUp.{v} (P : Measure OrderedZPath) :
    @Measure.map (ULift.{v} OrderedZPath) OrderedZPath uliftOrderedZPathSpace.{v} inferInstance
      ULift.down
      (@Measure.map OrderedZPath (ULift.{v} OrderedZPath) inferInstance
        uliftOrderedZPathSpace.{v} ULift.up P) = P := by
  rw [Measure.map_map measurable_uliftDown_orderedZPath.{v} measurable_uliftUp_orderedZPath.{v}]
  exact Measure.map_id

/-- Pushing `P.map ULift.up` along `f ∘ ULift.down` equals `P.map f` for every measurable `f`. -/
theorem map_comp_uliftDown_map_uliftUp.{v} {α : Type*} [MeasurableSpace α]
    (P : Measure OrderedZPath) {f : OrderedZPath → α} (hf : Measurable f) :
    @Measure.map (ULift.{v} OrderedZPath) α uliftOrderedZPathSpace.{v} inferInstance
      (fun ω ↦ f ω.down)
      (@Measure.map OrderedZPath (ULift.{v} OrderedZPath) inferInstance
        uliftOrderedZPathSpace.{v} ULift.up P) = P.map f := by
  change (Measure.map ULift.up P).map (f ∘ ULift.down) = P.map f
  rw [← Measure.map_map hf measurable_uliftDown_orderedZPath.{v}, map_uliftDown_map_uliftUp.{v}]

/-- Lifting any almost-everywhere predicate `q : OrderedZPath → Prop` from `P` to `P.map ULift.up`
without requiring measurability of `q`. -/
theorem ae_ulift_of_ae.{v} {P : Measure OrderedZPath} {q : OrderedZPath → Prop}
    (hq : ∀ᵐ w ∂P, q w) :
    ∀ᵐ ω ∂(@Measure.map OrderedZPath (ULift.{v} OrderedZPath) inferInstance
      uliftOrderedZPathSpace.{v} ULift.up P), q ω.down := by
  obtain ⟨S, hSub, hSm, hS0⟩ := exists_measurable_superset_of_null (ae_iff.mp hq)
  refine ae_iff.mpr (measure_mono_null (t := ULift.down ⁻¹' S) (fun ω hω ↦ hSub hω) ?_)
  rw [Measure.map_apply measurable_uliftUp_orderedZPath.{v}
    (measurable_uliftDown_orderedZPath.{v} hSm)]
  exact hS0

private lemma isPreBrownianReal_ulift.{v} {P : Measure OrderedZPath}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace OrderedZPath)}
    {B : ℤ → ℝ≥0 → OrderedZPath → ℝ}
    (hB_ind : IsIndepBrownian B P) (hB_filt : IsFilteredIndepPreBrownian ℱ B P) (i : ℤ) :
    @IsPreBrownianReal (ULift.{v} OrderedZPath) uliftOrderedZPathSpace.{v}
      (fun t ω ↦ B i t ω.down)
      (@Measure.map OrderedZPath (ULift.{v} OrderedZPath) inferInstance
        uliftOrderedZPathSpace.{v} ULift.up P) := by
  refine ⟨fun I ↦ ?_⟩
  have hm : Measurable (fun w : OrderedZPath ↦ I.restrict fun x ↦ B i x w) :=
    Measurable.of_eval fun x : I ↦ (hB_filt.2.2.1 i x.1).mono (ℱ.le x.1) le_rfl
  refine ⟨(hm.comp measurable_uliftDown_orderedZPath.{v}).aemeasurable, ?_⟩
  rw [show (fun ω : ULift.{v} OrderedZPath ↦ I.restrict fun x ↦ B i x ω.down) =
        (fun w ↦ I.restrict fun x ↦ B i x w) ∘ ULift.down from rfl,
    ← Measure.map_map hm measurable_uliftDown_orderedZPath.{v},
    map_uliftDown_map_uliftUp.{v} P]
  exact ((hB_ind.1.coord i).hasLaw I).map_eq

/-- Lifting an independent Brownian family `B` along `ULift.up`. -/
theorem isIndepBrownian_ulift.{v} {P : Measure OrderedZPath}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace OrderedZPath)}
    {B : ℤ → ℝ≥0 → OrderedZPath → ℝ}
    (hB_ind : IsIndepBrownian B P) (hB_filt : IsFilteredIndepPreBrownian ℱ B P) :
    @IsIndepBrownian ℤ (ULift.{v} OrderedZPath) uliftOrderedZPathSpace.{v}
      (fun i t ω ↦ B i t ω.down)
      (@Measure.map OrderedZPath (ULift.{v} OrderedZPath) inferInstance
        uliftOrderedZPathSpace.{v} ULift.up P) := by
  have _ : IsProbabilityMeasure P := hB_ind.1.1
  refine ⟨⟨isProbabilityMeasure_map_uliftUp.{v}, isPreBrownianReal_ulift.{v} hB_ind hB_filt, ?_⟩,
    fun i ↦ ae_ulift_of_ae.{v} (hB_ind.2 i)⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have h1 := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hB_ind.1.iIndepFun) S hsets
  have hm : ∀ i ∈ S, MeasurableSet ((fun w : OrderedZPath ↦ fun t ↦ B i t w) ⁻¹' sets i) :=
    fun i hi ↦ (Measurable.of_eval fun t ↦ (hB_filt.2.2.1 i t).mono (ℱ.le t) le_rfl) (hsets i hi)
  have hpre : ∀ i ∈ S,
      (P.map ULift.up) ((fun ω : ULift.{v} OrderedZPath ↦ fun t ↦ B i t ω.down) ⁻¹' sets i) =
        P ((fun w t ↦ B i t w) ⁻¹' sets i) := fun i hi ↦ by
    change (P.map ULift.up) (ULift.down ⁻¹' ((fun w t ↦ B i t w) ⁻¹' sets i)) = _
    exact Measure.map_apply measurable_uliftUp_orderedZPath.{v}
      (measurable_uliftDown_orderedZPath.{v} (hm i hi))
  have hinter : (⋂ i ∈ S, (fun ω : ULift.{v} OrderedZPath ↦ fun t ↦ B i t ω.down) ⁻¹' sets i) =
      ULift.down ⁻¹' (⋂ i ∈ S, (fun w t ↦ B i t w) ⁻¹' sets i) := by ext ω; simp
  rw [hinter, Measure.map_apply measurable_uliftUp_orderedZPath.{v}
    (measurable_uliftDown_orderedZPath.{v} (Finset.measurableSet_biInter S hm))]
  exact h1.trans (Finset.prod_congr rfl fun i hi ↦ (hpre i hi).symm)

/-- Lifting a filtered independent pre-Brownian family `(ℱ, B)` along `ULift.up`. -/
theorem isFilteredIndepPreBrownian_ulift.{v} {P : Measure OrderedZPath}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace OrderedZPath)}
    {B : ℤ → ℝ≥0 → OrderedZPath → ℝ}
    (hB_ind : IsIndepBrownian B P) (hB_filt : IsFilteredIndepPreBrownian ℱ B P) :
    @IsFilteredIndepPreBrownian ℤ (ULift.{v} OrderedZPath) uliftOrderedZPathSpace.{v}
      (uliftOrderedZPathFiltration.{v} ℱ) (fun i t ω ↦ B i t ω.down)
      (@Measure.map OrderedZPath (ULift.{v} OrderedZPath) inferInstance
        uliftOrderedZPathSpace.{v} ULift.up P) := by
  have _ : IsProbabilityMeasure P := hB_ind.1.1
  refine ⟨isProbabilityMeasure_map_uliftUp.{v}, isPreBrownianReal_ulift.{v} hB_ind hB_filt,
    fun i t ↦ (hB_filt.2.2.1 i t).comp (comap_measurable ULift.down), fun s t hst ↦ ⟨?_, ?_⟩⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have h1 := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hB_filt.2.2.2 hst).1) S hsets
    have hm : ∀ i ∈ S, MeasurableSet ((fun w : OrderedZPath ↦ B i t w - B i s w) ⁻¹' sets i) :=
      fun i hi ↦ (((hB_filt.2.2.1 i t).mono (ℱ.le t) le_rfl).sub
        ((hB_filt.2.2.1 i s).mono (ℱ.le s) le_rfl)) (hsets i hi)
    have hpre : ∀ i ∈ S,
        (P.map ULift.up)
          ((fun ω : ULift.{v} OrderedZPath ↦ B i t ω.down - B i s ω.down) ⁻¹' sets i) =
          P ((fun w ↦ B i t w - B i s w) ⁻¹' sets i) := fun i hi ↦ by
      change (P.map ULift.up) (ULift.down ⁻¹' ((fun w ↦ B i t w - B i s w) ⁻¹' sets i)) = _
      exact Measure.map_apply measurable_uliftUp_orderedZPath.{v}
        (measurable_uliftDown_orderedZPath.{v} (hm i hi))
    have hinter :
        (⋂ i ∈ S, (fun ω : ULift.{v} OrderedZPath ↦ B i t ω.down - B i s ω.down) ⁻¹' sets i) =
          ULift.down ⁻¹' (⋂ i ∈ S, (fun w ↦ B i t w - B i s w) ⁻¹' sets i) := by ext ω; simp
    rw [hinter, Measure.map_apply measurable_uliftUp_orderedZPath.{v}
      (measurable_uliftDown_orderedZPath.{v} (Finset.measurableSet_biInter S hm))]
    exact h1.trans (Finset.prod_congr rfl fun i hi ↦ (hpre i hi).symm)
  · rw [Indep_iff]
    rintro _ _ ⟨A, hA, rfl⟩ ⟨C, hC, rfl⟩
    have hA_m : MeasurableSet ((fun w i ↦ B i t w - B i s w) ⁻¹' A) :=
      (Measurable.of_eval fun i ↦ ((hB_filt.2.2.1 i t).mono (ℱ.le t) le_rfl).sub
        ((hB_filt.2.2.1 i s).mono (ℱ.le s) le_rfl)) hA
    have hC_m : MeasurableSet C := ℱ.le s C hC
    have hind := (Indep_iff _ _ _).mp (hB_filt.2.2.2 hst).2 _ _ ⟨A, hA, rfl⟩ hC
    change (P.map ULift.up) (ULift.down ⁻¹' ((fun w i ↦ B i t w - B i s w) ⁻¹' A ∩ C)) =
      (P.map ULift.up) (ULift.down ⁻¹' ((fun w i ↦ B i t w - B i s w) ⁻¹' A)) *
        (P.map ULift.up) (ULift.down ⁻¹' C)
    rw [Measure.map_apply measurable_uliftUp_orderedZPath.{v}
        (measurable_uliftDown_orderedZPath.{v} (hA_m.inter hC_m)),
      Measure.map_apply measurable_uliftUp_orderedZPath.{v}
        (measurable_uliftDown_orderedZPath.{v} hA_m),
      Measure.map_apply measurable_uliftUp_orderedZPath.{v}
        (measurable_uliftDown_orderedZPath.{v} hC_m)]
    exact hind

end ULiftTransport

/-! ### 2. Canonical Initial-Labeling and Sequential-Drift Bridges -/

section DriftBridges

/-- Almost sure canonical initial labeling `w 0 = canonicalLabel (unlabelConfig (w 0))` under any
path law `P` whose time-`0` marginal is `μ.map canonicalLabel` for a probability measure `μ`
concentrated on `twoSidedInfiniteConfig`. -/
theorem ae_eval_zero_canonicalLabel_of_map_eq {μ : Measure (PointConfig ℝ)}
    [IsProbabilityMeasure μ] {P : Measure OrderedZPath}
    (hμ_two : μ twoSidedInfiniteConfig = 1)
    (hP0 : P.map (fun w ↦ w 0) = μ.map canonicalLabel) :
    ∀ᵐ w ∂P, w 0 = canonicalLabel (unlabelConfig (w 0)) := by
  let S : Set OrderedZSeq := { s | s = canonicalLabel (unlabelConfig s) }
  have hS : MeasurableSet S :=
    measurableSet_eq_fun measurable_id (measurable_canonicalLabel.comp measurable_unlabelConfig)
  have hnull : P ((fun w : OrderedZPath ↦ w 0) ⁻¹' Sᶜ) = 0 := by
    rw [← Measure.map_apply (continuous_eval_const 0).measurable hS.compl, hP0,
      Measure.map_apply measurable_canonicalLabel hS.compl]
    have hsub : canonicalLabel ⁻¹' Sᶜ ⊆ twoSidedInfiniteConfigᶜ := fun ω hω htwo ↦
      hω (by simp [S, unlabelConfig_canonicalLabel htwo])
    have htwo0 : μ twoSidedInfiniteConfigᶜ = 0 := by
      rw [measure_compl measurableSet_twoSidedInfiniteConfig (measure_ne_top μ _),
        hμ_two, measure_univ, tsub_self]
    exact measure_mono_null hsub htwo0
  exact ae_iff.mpr hnull

/-- Replacing the continuous-radius principal-value drift by the Borel sequential drift
`dysonFullDriftNat` inside a Dyson ISDE identity on `[0, t]` (`t ≤ T`). -/
theorem dysonFullDriftNat_isde_bridge {w : OrderedZPath} {i : ℤ} {t : ℝ≥0} {T : ℕ}
    (ht : t ≤ (T : ℝ≥0)) {Bval : ℝ}
    (hlf : ∀ s ∈ Set.Icc (0 : ℝ≥0) (T : ℝ≥0), IsLocallyFiniteOrderedSeq (w s))
    (hHas : ∀ᵐ u ∂(volume.restrict (uIcc (0 : ℝ) (t : ℝ))), ∃ L : ℝ, Tendsto
      (fun r : ℝ ↦ ∑' j : ℤ, if j ≠ i ∧ |(w u.toNNReal).1 i - (w u.toNNReal).1 j| < r then
        ((w u.toNNReal).1 i - (w u.toNNReal).1 j)⁻¹ else 0) atTop (𝓝 L))
    (hInt : IntervalIntegrable (fun u : ℝ ↦ limUnder atTop fun r : ℝ ↦
      ∑' j : ℤ, if j ≠ i ∧ |(w u.toNNReal).1 i - (w u.toNNReal).1 j| < r then
        ((w u.toNNReal).1 i - (w u.toNNReal).1 j)⁻¹ else 0) volume 0 (t : ℝ))
    (hEq : (w t).1 i - (w 0).1 i = Bval + ∫ u in (0 : ℝ)..(t : ℝ), limUnder atTop fun r : ℝ ↦
      ∑' j : ℤ, if j ≠ i ∧ |(w u.toNNReal).1 i - (w u.toNNReal).1 j| < r then
        ((w u.toNNReal).1 i - (w u.toNNReal).1 j)⁻¹ else 0) :
    IntervalIntegrable (fun u : ℝ ↦ dysonFullDriftNat (w u.toNNReal) i) volume 0 (t : ℝ) ∧
    (w t).1 i - (w 0).1 i =
      Bval + ∫ u in (0 : ℝ)..(t : ℝ), dysonFullDriftNat (w u.toNNReal) i := by
  let g : ℝ → ℝ := fun u ↦ limUnder atTop fun r : ℝ ↦
    ∑' j : ℤ, if j ≠ i ∧ |(w u.toNNReal).1 i - (w u.toNNReal).1 j| < r then
      ((w u.toNNReal).1 i - (w u.toNNReal).1 j)⁻¹ else 0
  have hae_uIcc : (fun u : ℝ ↦ dysonFullDriftNat (w u.toNNReal) i) =ᵐ[
      volume.restrict (uIcc (0 : ℝ) (t : ℝ))] g := by
    filter_upwards [hHas, ae_restrict_mem measurableSet_uIcc] with u ⟨L, hL⟩ hu
    rw [Set.uIcc_of_le t.coe_nonneg] at hu
    have huT : u.toNNReal ≤ (T : ℝ≥0) := by
      change (u.toNNReal : ℝ) ≤ (T : ℝ)
      rw [Real.coe_toNNReal u hu.1]
      exact hu.2.trans (by exact_mod_cast ht)
    rw [dysonFullDriftNat_eq_of_isLocallyFinite_of_tendsto (hlf u.toNNReal ⟨zero_le, huT⟩) hL]
    exact hL.limUnder_eq.symm
  have hae_uIoc : (fun u : ℝ ↦ dysonFullDriftNat (w u.toNNReal) i) =ᵐ[
      volume.restrict (uIoc (0 : ℝ) (t : ℝ))] g :=
    ae_restrict_of_ae_restrict_of_subset Set.uIoc_subset_uIcc hae_uIcc
  refine ⟨hInt.congr_ae hae_uIoc.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae_uIoc)]
  exact hEq

end DriftBridges

end PaperLib.ProbabilityTheory

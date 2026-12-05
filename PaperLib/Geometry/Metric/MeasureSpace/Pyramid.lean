module

public import PaperLib.Geometry.Metric.MeasureSpace.BoxObservableDist
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map

/-!
# Gromov Lipschitz Order, Pyramids, Hausdorff Box Control, and Precompactness

This module develops Gromov's order structure, pyramid theory, and precompactness criteria on the
space `GromovMM.MMClass` of isomorphism classes of metric measure spaces.

## Main declarations

* `GromovMM.LipschitzDominates`, `GromovMM.MMClass.instPartialOrder`,
  `GromovMM.MMClass.instOrderBot`, and `GromovMM.prodSupSpace`: the Gromov Lipschitz domination
  order `X ≤ Y` (existence of a `1`-Lipschitz measure-preserving map `Y.support → X.support`),
  proved reflexive, transitive, and antisymmetric on all Polish probability mm-spaces, with joint
  stability under `□_1`-limits (`GromovMM.lipschitzDominates_of_tendsto_boxDist`) and weak closures
  of `1`-Lipschitz pushforwards (`GromovMM.lipschitzDominates_of_tendsto_weak_mapLipschitz`),
  yielding `GromovMM.MMClass.isCompact_Iic`, `GromovMM.MMClass.isClosed_Iic`, and
  `GromovMM.MMClass.isClosed_Ici`.
* `GromovMM.IsPyramid` and `GromovMM.principalPyramid`: Gromov pyramids (nonempty, downward-closed,
  upward-directed, `□_1`-closed subsets of `MMClass`), principal pyramids `𝒫_X := {a | a ≤ ⟦X⟧}`,
  compactness of every principal pyramid (`GromovMM.isCompact_principalPyramid`), and the universal
  non-principal pyramid witness (`GromovMM.isPyramid_univ` and
  `GromovMM.not_exists_principalPyramid_eq_univ`).
* `GromovMM.hausdorffBoxDist`: Hausdorff `□_1`-distance on subsets of `MMClass`, satisfying the
  `1`-Lipschitz bound `GromovMM.hausdorffBoxDist_principalPyramid_le_boxDist` (and
  `GromovMM.hausdorffBoxDist_principalPyramid_le_two_mul_boxDist`) and controlling
  `GromovMM.observableDist` via
  `GromovMM.observableDist_pointSpace_le_hausdorffBoxDist_principalPyramid`,
  `GromovMM.tendsto_observableDist_of_tendsto_hausdorffBoxDist_principalPyramid`, and
  `GromovMM.exists_delta_observableDist_lt_of_hausdorffBoxDist_principalPyramid_lt`.
* `GromovMM.weakLawMap`, `GromovMM.IsUniformDiamTightSet`, and
  `GromovMM.IsUniformCoverBoundedSet`: continuous injective distance-matrix law embedding into the
  product weak topology, weak-topology precompactness on uniformly tight diameter-profile sets
  (`GromovMM.isCompact_closure_image_weakLawMap`), and `□_1`-total boundedness on uniformly
  covering-bounded sets (`GromovMM.totallyBounded_of_isUniformCoverBoundedSet`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace GromovMM

universe u v w u'

/-! ### 1. Gromov's Lipschitz Order (`X ≤ Y`), Principal Compactness, and Weak Closure -/

/-- **Gromov's Lipschitz domination preorder** `LipschitzDominates X Y` (`X ≤ Y`): there exists a
`1`-Lipschitz map `f : Y.support → X.support` pushing `Y.supportMeasure` forward to
`X.supportMeasure`. -/
def LipschitzDominates (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) : Prop :=
  ∃ f : Y.support → X.support,
    LipschitzWith 1 f ∧ MeasurePreserving f Y.supportMeasure X.supportMeasure

theorem lipschitzDominates_def (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) :
    LipschitzDominates X Y = (∃ f : Y.support → X.support,
      LipschitzWith 1 f ∧ MeasurePreserving f Y.supportMeasure X.supportMeasure) := rfl

@[refl] theorem LipschitzDominates.refl (X : MetricMeasureSpace.{u}) : LipschitzDominates X X :=
  ⟨id, LipschitzWith.id, MeasurePreserving.id X.supportMeasure⟩

@[trans] theorem LipschitzDominates.trans {X : MetricMeasureSpace.{u}} {Y : MetricMeasureSpace.{v}}
    {Z : MetricMeasureSpace.{w}} (hXY : LipschitzDominates X Y)
    (hYZ : LipschitzDominates Y Z) : LipschitzDominates X Z := by
  obtain ⟨f, hf_lip, hf_mp⟩ := hXY; obtain ⟨g, hg_lip, hg_mp⟩ := hYZ
  exact ⟨f ∘ g, by simpa using hf_lip.comp hg_lip, hf_mp.comp hg_mp⟩

theorem IsMMIsomorphic.lipschitzDominates {X : MetricMeasureSpace.{u}}
    {Y : MetricMeasureSpace.{v}} (h : IsMMIsomorphic X Y) : LipschitzDominates X Y :=
  let ⟨e⟩ := h; ⟨e.symm, e.symm.isometry.lipschitzWith, e.symm.measurePreserving⟩

theorem lipschitzDominates_congr {X₁ : MetricMeasureSpace.{u}} {X₂ : MetricMeasureSpace.{v}}
    {Y₁ : MetricMeasureSpace.{w}} {Y₂ : MetricMeasureSpace.{u'}}
    (hX : IsMMIsomorphic X₁ X₂) (hY : IsMMIsomorphic Y₁ Y₂) :
    LipschitzDominates X₁ Y₁ ↔ LipschitzDominates X₂ Y₂ :=
  ⟨fun h ↦ hX.symm.lipschitzDominates.trans (h.trans hY.lipschitzDominates),
    fun h ↦ hX.lipschitzDominates.trans (h.trans hY.symm.lipschitzDominates)⟩

/-- Any `1`-Lipschitz pushforward `Y.mapLipschitz F hF` is Lipschitz-dominated by `Y`. -/
theorem lipschitzDominates_mapLipschitz (Y : MetricMeasureSpace.{u}) {α : Type v}
    [MetricSpace α] [CompleteSpace α] [TopologicalSpace.SeparableSpace α] [MeasurableSpace α]
    [BorelSpace α] (F : Y → α) (hF : LipschitzWith 1 F) :
    LipschitzDominates (Y.mapLipschitz F hF) Y := by
  have hmem : ∀ y : Y.support, F y.1 ∈ (Y.mapLipschitz F hF).support := fun y ↦ by
    rw [Y.support_mapLipschitz F hF]
    exact subset_closure ⟨y.1, y.2, rfl⟩
  let f : Y.support → (Y.mapLipschitz F hF).support := fun y ↦ ⟨F y.1, hmem y⟩
  have hf_lip : LipschitzWith 1 f :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦
      (hF.dist_le_mul y₁.1 y₂.1).trans_eq (by rw [Subtype.dist_eq])
  refine ⟨f, hf_lip, hf_lip.continuous.measurable, ?_⟩
  have hemb := MeasurableEmbedding.subtype_coe (Y.mapLipschitz F hF).measurableSet_support
  refine hemb.map_injective ?_
  rw [(Y.mapLipschitz F hF).map_supportMeasure,
    Measure.map_map measurable_subtype_coe hf_lip.continuous.measurable]
  have hcomp : (Subtype.val : (Y.mapLipschitz F hF).support → α) ∘ f =
      F ∘ (Subtype.val : Y.support → Y) := rfl
  rw [hcomp]
  change Y.supportMeasure.map (F ∘ (Subtype.val : Y.support → Y)) = Y.measure.map F
  rw [← Measure.map_map hF.continuous.measurable measurable_subtype_coe, Y.map_supportMeasure]

/-- Any `1`-Lipschitz measure-preserving map `f : Y → X` between ambient Gromov mm-spaces induces
`LipschitzDominates X Y` on supports. -/
theorem lipschitzDominates_of_measurePreserving {X : MetricMeasureSpace.{u}}
    {Y : MetricMeasureSpace.{v}} {f : Y → X} (hf_lip : LipschitzWith 1 f)
    (hf_mp : MeasurePreserving f Y.measure X.measure) : LipschitzDominates X Y := by
  have hmem : ∀ y : Y.support, f y.1 ∈ X.support := fun y ↦ by
    rw [X.support_def, Measure.mem_support_iff_forall]; intro U hU
    obtain ⟨V, hVU, hVopen, hfyV⟩ := mem_nhds_iff.mp hU
    have hposV := (Measure.mem_support_iff_forall y.1).mp y.2 (f ⁻¹' V)
      ((hf_lip.continuous.isOpen_preimage V hVopen).mem_nhds hfyV)
    have hmapV : X.measure V = Y.measure (f ⁻¹' V) := by
      rw [← hf_mp.map_eq, Measure.map_apply hf_mp.measurable hVopen.measurableSet]
    exact (hposV.trans_eq hmapV.symm).trans_le (measure_mono hVU)
  let f₀ : Y.support → X.support := fun y ↦ ⟨f y.1, hmem y⟩
  have hf₀_lip : LipschitzWith 1 f₀ :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦
      (hf_lip.dist_le_mul y₁.1 y₂.1).trans_eq (by rw [Subtype.dist_eq])
  refine ⟨f₀, hf₀_lip, hf₀_lip.continuous.measurable, ?_⟩
  refine (MeasurableEmbedding.subtype_coe X.measurableSet_support).map_injective ?_
  rw [X.map_supportMeasure, Measure.map_map measurable_subtype_coe hf₀_lip.continuous.measurable,
    show (Subtype.val : X.support → X) ∘ f₀ = f ∘ (Subtype.val : Y.support → Y) from rfl,
    ← Measure.map_map hf_mp.measurable measurable_subtype_coe, Y.map_supportMeasure]
  exact hf_mp.map_eq

/-- `LipschitzDominates X Y` implies monotonicity of `observableDiameter` for every `κ > 0`. -/
theorem LipschitzDominates.observableDiameter_le {X : MetricMeasureSpace.{u}}
    {Y : MetricMeasureSpace.{v}} (h : LipschitzDominates X Y) {κ : ℝ} (hκ : 0 < κ) :
    observableDiameter X κ ≤ observableDiameter Y κ := by
  obtain ⟨f, hf_lip, hf_mp⟩ := h
  have hed : observableEDiameter X κ ≤ observableEDiameter Y κ := by
    rw [← observableEDiameter_supportSpace X, ← observableEDiameter_supportSpace Y]
    change MeasureTheory.obsDiam X.supportMeasure (ENNReal.ofReal κ) ≤
      MeasureTheory.obsDiam Y.supportMeasure (ENNReal.ofReal κ)
    refine MeasureTheory.obsDiam_le fun g hg ↦ ?_
    have hg_mp : X.supportMeasure.map g = Y.supportMeasure.map (g ∘ f) := by
      rw [← hf_mp.map_eq, Measure.map_map hg.continuous.measurable hf_mp.measurable]
    rw [hg_mp]
    exact MeasureTheory.partialDiam_map_le_obsDiam (by simpa using hg.comp hf_lip)
  exact ENNReal.toReal_mono (observableEDiameter_lt_top_of_pos Y hκ).ne hed

/-- **Antisymmetry of Gromov's Lipschitz order**: if `LipschitzDominates X Y` and
`LipschitzDominates Y X`, then `X` and `Y` are mm-isomorphic (`IsMMIsomorphic X Y`), proved via
truncated distance integrals on `Y.support × Y.support` without any boundedness hypothesis. -/
theorem LipschitzDominates.isMMIsomorphic {X : MetricMeasureSpace.{u}}
    {Y : MetricMeasureSpace.{v}} (hXY : LipschitzDominates X Y)
    (hYX : LipschitzDominates Y X) : IsMMIsomorphic X Y := by
  obtain ⟨f, hf_lip, hf_mp⟩ := hXY; obtain ⟨g, hg_lip, hg_mp⟩ := hYX
  let h : Y.support → Y.support := g ∘ f
  have hh_lip : LipschitzWith 1 h := by simpa using hg_lip.comp hf_lip
  have hh_mp : MeasurePreserving h Y.supportMeasure Y.supportMeasure := hg_mp.comp hf_mp
  let ν₂ : Measure (Y.support × Y.support) := Y.supportMeasure.prod Y.supportMeasure
  have hprod_mp : MeasurePreserving (Prod.map h h) ν₂ ν₂ := by
    refine ⟨hh_mp.measurable.prodMap hh_mp.measurable, symm <| Measure.prod_eq fun A B hA hB ↦ ?_⟩
    rw [Measure.map_apply (hh_mp.measurable.prodMap hh_mp.measurable) (hA.prod hB),
      show Prod.map h h ⁻¹' (A ×ˢ B) = (h ⁻¹' A) ×ˢ (h ⁻¹' B) from rfl,
      Measure.prod_prod, hh_mp.measure_preimage hA.nullMeasurableSet,
      hh_mp.measure_preimage hB.nullMeasurableSet]
  have hf_isom : Isometry f := Isometry.of_dist_eq fun y₁ y₂ ↦ by
    have hle₁ : dist (f y₁) (f y₂) ≤ dist y₁ y₂ := by simpa using hf_lip.dist_le_mul y₁ y₂
    have hle₂ : dist (h y₁) (h y₂) ≤ dist (f y₁) (f y₂) := by
      simpa [h] using hg_lip.dist_le_mul (f y₁) (f y₂)
    refine le_antisymm hle₁ (hle₂.trans' ?_)
    by_contra hlt; push Not at hlt
    set M : ℝ := dist y₁ y₂ + 1; have hM_pos : 0 < M := by positivity
    let φ : Y.support × Y.support → ℝ := fun p ↦ min M (dist p.1 p.2)
    let ψ : Y.support × Y.support → ℝ := fun p ↦ min M (dist (h p.1) (h p.2))
    have hφ_cont : Continuous φ := continuous_const.min continuous_dist
    have hψ_cont : Continuous ψ :=
      continuous_const.min (continuous_dist.comp (hh_lip.continuous.prodMap hh_lip.continuous))
    have hφ_int : Integrable φ ν₂ := Integrable.of_bound hφ_cont.aestronglyMeasurable M
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (le_min hM_pos.le dist_nonneg)]; exact min_le_left _ _)
    have hψ_int : Integrable ψ ν₂ := Integrable.of_bound hψ_cont.aestronglyMeasurable M
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (le_min hM_pos.le dist_nonneg)]; exact min_le_left _ _)
    have hint_eq : ∫ p, ψ p ∂ν₂ = ∫ p, φ p ∂ν₂ := by
      change ∫ p, φ (Prod.map h h p) ∂ν₂ = ∫ p, φ p ∂ν₂
      conv_rhs => rw [← hprod_mp.map_eq]
      exact (integral_map hprod_mp.measurable.aemeasurable hφ_cont.aestronglyMeasurable).symm
    have hdiff_zero : ∫ p, (φ p - ψ p) ∂ν₂ = 0 := by
      rw [integral_sub hφ_int hψ_int, hint_eq, sub_self]
    have hdiff_nn : ∀ p, 0 ≤ φ p - ψ p := fun p ↦ sub_nonneg.mpr <| min_le_min_left M <| by
      simpa using hh_lip.dist_le_mul p.1 p.2
    have hpt_pos : 0 < φ (y₁, y₂) - ψ (y₁, y₂) := by
      have hφ_val : φ (y₁, y₂) = dist y₁ y₂ := min_eq_right (by linarith)
      have hψ_val : ψ (y₁, y₂) = dist (h y₁) (h y₂) := min_eq_right (by linarith)
      linarith
    set δ : ℝ := (φ (y₁, y₂) - ψ (y₁, y₂)) / 2; have hδ_pos : 0 < δ := half_pos hpt_pos
    have hU_open : IsOpen {p : Y.support × Y.support | δ < φ p - ψ p} :=
      isOpen_lt continuous_const (hφ_cont.sub hψ_cont)
    obtain ⟨U₁, U₂, hU₁, hU₂, hy₁U, hy₂U, hprod_sub⟩ :=
      isOpen_prod_iff.mp hU_open y₁ y₂ (by dsimp only [mem_ofPred_eq, δ]; linarith)
    have hpos₁ : 0 < Y.supportMeasure U₁ := hU₁.measure_pos Y.supportMeasure ⟨y₁, hy₁U⟩
    have hpos₂ : 0 < Y.supportMeasure U₂ := hU₂.measure_pos Y.supportMeasure ⟨y₂, hy₂U⟩
    have hpos_prod : 0 < ν₂ (U₁ ×ˢ U₂) := by
      rw [Measure.prod_prod]; exact ENNReal.mul_pos hpos₁.ne' hpos₂.ne'
    have hpos_real : 0 < ν₂.real (U₁ ×ˢ U₂) := ENNReal.toReal_pos hpos_prod.ne' (measure_ne_top _ _)
    have hlow : δ * ν₂.real (U₁ ×ˢ U₂) ≤ ∫ p, (φ p - ψ p) ∂ν₂ := by
      have hind_int : Integrable ((U₁ ×ˢ U₂).indicator fun _ ↦ δ) ν₂ :=
        (integrable_const δ).indicator (hU₁.measurableSet.prod hU₂.measurableSet)
      have hle_pt : ∀ p, ((U₁ ×ˢ U₂).indicator fun _ ↦ δ) p ≤ φ p - ψ p := fun p ↦ by
        by_cases hp : p ∈ U₁ ×ˢ U₂
        · rw [indicator_of_mem hp]; exact (hprod_sub hp).le
        · rw [indicator_of_notMem hp]; exact hdiff_nn p
      have hint_ind : ∫ p, ((U₁ ×ˢ U₂).indicator fun _ ↦ δ) p ∂ν₂ = δ * ν₂.real (U₁ ×ˢ U₂) := by
        rw [integral_indicator (hU₁.measurableSet.prod hU₂.measurableSet), setIntegral_const,
          smul_eq_mul, mul_comm]
      exact hint_ind ▸ integral_mono hind_int (hφ_int.sub hψ_int) hle_pt
    linarith [mul_pos hδ_pos hpos_real]
  have hiso_supp : IsMMIsomorphic Y.supportSpace X.supportSpace :=
    isMMIsomorphic_of_measurePreserving_isometry (X := Y.supportSpace) (Y := X.supportSpace)
      hf_isom hf_mp
  exact ((isMMIsomorphic_supportSpace X).trans hiso_supp.symm).trans
    (isMMIsomorphic_supportSpace Y).symm

/-- Gromov's Lipschitz domination induces a `PartialOrder` on `MMClass.{u}`. -/
instance MMClass.instPartialOrder : PartialOrder MMClass.{u} where
  le := Quotient.lift₂ LipschitzDominates fun _ _ _ _ h₁ h₂ ↦
    propext (lipschitzDominates_congr h₁ h₂)
  le_refl := Quotient.ind fun X ↦ LipschitzDominates.refl X
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h₁ h₂ ↦
    Quotient.sound (h₁.isMMIsomorphic h₂)

@[simp]
theorem MMClass.mk_le_mk {X Y : MetricMeasureSpace.{u}} :
    (⟦X⟧ : MMClass.{u}) ≤ ⟦Y⟧ ↔ LipschitzDominates X Y := Iff.rfl

/-- Every mm-space dominates the one-point space `pointSpace`. -/
theorem lipschitzDominates_pointSpace (X : MetricMeasureSpace.{u}) :
    LipschitzDominates pointSpace.{v} X := by
  obtain ⟨z₀⟩ := (pointSpace.{v}).instNonemptySupport
  refine ⟨fun _ ↦ z₀, (LipschitzWith.const z₀).weaken zero_le_one, measurable_const, ?_⟩
  have hemb := MeasurableEmbedding.subtype_coe (pointSpace.{v}).measurableSet_support
  refine hemb.map_injective ?_
  rw [(pointSpace.{v}).map_supportMeasure, Measure.map_map measurable_subtype_coe measurable_const]
  change X.supportMeasure.map (fun _ : X.support ↦ (z₀.1 : PUnit)) = Measure.dirac PUnit.unit
  rw [Measure.map_const, measure_univ, one_smul, Subsingleton.elim (α := PUnit) z₀.1 PUnit.unit]
  rfl

/-- `⟦pointSpace⟧` is the least element of `MMClass.{u}`. -/
instance MMClass.instOrderBot : OrderBot MMClass.{u} where
  bot := ⟦pointSpace.{u}⟧
  bot_le := Quotient.ind fun X ↦ lipschitzDominates_pointSpace X

@[simp]
theorem MMClass.bot_eq_pointSpace : (⊥ : MMClass.{u}) = ⟦pointSpace.{u}⟧ := rfl

/-- The product sup-metric mm-space `(X × Y, d_∞, μ_X ⊗ μ_Y)` dominating both `X` and `Y`. -/
def prodSupSpace (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) :
    MetricMeasureSpace.{max u v} :=
  MetricMeasureSpace.ofProbabilityMeasure (X.measure.prod Y.measure)

theorem lipschitzDominates_fst_prodSupSpace (X : MetricMeasureSpace.{u})
    (Y : MetricMeasureSpace.{v}) : LipschitzDominates X (prodSupSpace X Y) :=
  lipschitzDominates_of_measurePreserving (f := Prod.fst) LipschitzWith.prod_fst
    ⟨measurable_fst, Measure.fst_prod⟩

theorem lipschitzDominates_snd_prodSupSpace (X : MetricMeasureSpace.{u})
    (Y : MetricMeasureSpace.{v}) : LipschitzDominates Y (prodSupSpace X Y) :=
  lipschitzDominates_of_measurePreserving (f := Prod.snd) LipschitzWith.prod_snd
    ⟨measurable_snd, Measure.snd_prod⟩

private theorem completeSpace_ulift {α : Type v} [MetricSpace α] [CompleteSpace α] :
    CompleteSpace (ULift.{u, v} α) :=
  Metric.complete_of_cauchySeq_tendsto fun seq hseq ↦ by
    have hd : CauchySeq (fun n ↦ (seq n).down) := by
      rw [Metric.cauchySeq_iff] at hseq ⊢; exact hseq
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hd
    have hz' := Metric.tendsto_atTop.mp hz
    exact ⟨ULift.up z, Metric.tendsto_atTop.mpr hz'⟩

private theorem separableSpace_ulift {α : Type v} [PseudoMetricSpace α]
    [TopologicalSpace.SeparableSpace α] :
    TopologicalSpace.SeparableSpace (ULift.{u, v} α) := by
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense α
  refine ⟨ULift.up '' s, hs_cnt.image _, Metric.dense_iff.mpr fun ⟨x⟩ r hr ↦ ?_⟩
  obtain ⟨y, hb, hys⟩ := Metric.dense_iff.mp hs_dense x r hr
  exact ⟨ULift.up y, hb, y, hys, rfl⟩

private theorem separableSpace_closure_range {α : Type u} {β : Type v} [PseudoMetricSpace α]
    [TopologicalSpace.SeparableSpace α] [MetricSpace β] {F : α → β} (hF : LipschitzWith 1 F) :
    TopologicalSpace.SeparableSpace (closure (Set.range F)) := by
  obtain ⟨d, hd_cnt, hd_dense⟩ := TopologicalSpace.exists_countable_dense α
  have hsub : F '' d ⊆ closure (Set.range F) := fun _ ⟨x, _, hx⟩ ↦ hx ▸ subset_closure ⟨x, rfl⟩
  refine ⟨Set.range (Set.inclusion hsub), ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · have : Countable (F '' d) := (hd_cnt.image F).to_subtype
    exact Set.countable_range _
  · rw [Metric.mem_closure_iff]
    intro η hη
    obtain ⟨w, ⟨x, rfl⟩, hzw⟩ := Metric.mem_closure_iff.mp hz (η / 2) (half_pos hη)
    obtain ⟨x', hx'd, hxx'⟩ := Metric.mem_closure_iff.mp (hd_dense x) (η / 2) (half_pos hη)
    refine ⟨⟨F x', subset_closure ⟨x', rfl⟩⟩, ⟨⟨F x', ⟨x', hx'd, rfl⟩⟩, rfl⟩, ?_⟩
    rw [Subtype.dist_eq]
    have hlip : dist (F x) (F x') ≤ dist x x' := by simpa using hF.dist_le_mul x x'
    exact (dist_triangle z (F x) (F x')).trans_lt (by linarith)

/-- Kuratowski distance-difference isometric embedding of any nonempty separable metric space into
`ℕ →ᵇ ℝ`. -/
private theorem exists_kuratowski_isometry (S : Type u) [MetricSpace S]
    [TopologicalSpace.SeparableSpace S] [Nonempty S] :
    ∃ κ : S → (ℕ →ᵇ ℝ), Isometry κ := by
  obtain ⟨a₀⟩ := ‹Nonempty S›
  obtain ⟨c, hc_dense⟩ := TopologicalSpace.exists_dense_seq S
  let κ : S → (ℕ →ᵇ ℝ) := fun z ↦
    BoundedContinuousFunction.mkOfDiscrete (fun i : ℕ ↦ dist z (c i) - dist a₀ (c i))
      (2 * dist z a₀) fun i j ↦ by
        rw [Real.dist_eq]
        have hi := abs_dist_sub_le z a₀ (c i)
        have hj := abs_dist_sub_le z a₀ (c j)
        linarith [abs_sub (dist z (c i) - dist a₀ (c i)) (dist z (c j) - dist a₀ (c j))]
  refine ⟨κ, Isometry.of_dist_eq fun z₁ z₂ ↦ le_antisymm ?_ ?_⟩
  · refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun i ↦ ?_
    simp only [κ, BoundedContinuousFunction.mkOfDiscrete_apply, Real.dist_eq]
    have hring : (dist z₁ (c i) - dist a₀ (c i)) - (dist z₂ (c i) - dist a₀ (c i)) =
        dist z₁ (c i) - dist z₂ (c i) := by ring
    exact hring ▸ abs_dist_sub_le z₁ z₂ (c i)
  · refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp (hc_dense z₂) (η / 2) (half_pos hη)
    have hcoef := BoundedContinuousFunction.dist_coe_le_dist (f := κ z₁) (g := κ z₂) i
    simp only [κ, BoundedContinuousFunction.mkOfDiscrete_apply, Real.dist_eq] at hcoef
    have hring : (dist z₁ (c i) - dist a₀ (c i)) - (dist z₂ (c i) - dist a₀ (c i)) =
        dist z₁ (c i) - dist z₂ (c i) := by ring
    rw [hring] at hcoef
    have htri := dist_triangle z₁ (c i) z₂
    rw [dist_comm (c i) z₂] at htri
    linarith [le_abs_self (dist z₁ (c i) - dist z₂ (c i))]

/-- Every `MetricMeasureSpace.{u}` is mm-isomorphic to a small `MetricMeasureSpace.{0}` via
Kuratowski embedding of its support into `ℕ →ᵇ ℝ`. -/
private theorem exists_isMMIsomorphic_zero (X : MetricMeasureSpace.{u}) :
    ∃ X₀ : MetricMeasureSpace.{0}, IsMMIsomorphic X X₀ := by
  have : Nonempty X.support := X.instNonemptySupport
  obtain ⟨κ, hκ⟩ := exists_kuratowski_isometry X.support
  let C : Set (ℕ →ᵇ ℝ) := closure (Set.range κ)
  have : CompleteSpace C := isClosed_closure.isComplete.completeSpace_coe
  have : TopologicalSpace.SeparableSpace C := separableSpace_closure_range hκ.lipschitzWith
  let : MeasurableSpace C := borel C
  have : BorelSpace C := ⟨rfl⟩
  let κC : X.support → C := fun z ↦ ⟨κ z, subset_closure ⟨z, rfl⟩⟩
  have hκC : Isometry κC :=
    Isometry.of_dist_eq fun z₁ z₂ ↦ (Subtype.dist_eq _ _).trans (hκ.dist_eq z₁ z₂)
  let X₀ : MetricMeasureSpace.{0} := X.supportSpace.mapLipschitz κC hκC.lipschitzWith
  exact ⟨X₀, (isMMIsomorphic_supportSpace X).trans
    (isMMIsomorphic_of_measurePreserving_isometry (X := X.supportSpace) (Y := X₀)
      hκC ⟨hκC.continuous.measurable, rfl⟩)⟩

/-- Asymmetric Kuratowski–McShane lifting lemma: every element `a ≤ ⟦X⟧` lies within `boxDist X Y`
of some element `b ≤ ⟦Y⟧`. -/
private theorem infDist_Iic_mk_le_boxDist (X Y : MetricMeasureSpace.{u})
    {a : MMClass.{u}} (ha : a ∈ Set.Iic (⟦X⟧ : MMClass.{u})) :
    Metric.infDist a (Set.Iic (⟦Y⟧ : MMClass.{u})) ≤ boxDist X Y := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let A : MetricMeasureSpace.{u} := Quotient.out a
  have hA_eq : (⟦A⟧ : MMClass.{u}) = a := Quotient.out_eq a
  have hdom : LipschitzDominates A X := by
    rwa [← hA_eq, Set.mem_Iic, MMClass.mk_le_mk] at ha
  obtain ⟨f, hf_lip, hf_mp⟩ := hdom
  have hbox_supp : boxDist X.supportSpace Y = boxDist X Y :=
    boxDist_congr (isMMIsomorphic_supportSpace X).symm (IsMMIsomorphic.refl Y)
  obtain ⟨ε₀, ⟨hε₀, φ, ψ, I₀, hI₀, hvol, hdist⟩, hε₀_lt⟩ :=
    (csInf_lt_iff (bddBelow_boxAdmissibleSet 1 X.supportSpace Y)
      (boxAdmissibleSet_nonempty zero_lt_one X.supportSpace Y)).mp
      (lt_add_of_pos_right (boxDist X.supportSpace Y) hδ)
  rw [hbox_supp] at hε₀_lt
  rcases I₀.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ε₀ := by
      simpa only [compl_empty, measure_univ, one_mul] using hvol
    have hε₀_ge_one : 1 ≤ ε₀ := by
      by_contra hlt; push Not at hlt
      have hlt' : ENNReal.ofReal ε₀ < 1 := by
        rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt
      exact (not_le.mpr hlt') h1
    have hbot_mem : (⊥ : MMClass.{u}) ∈ Set.Iic ⟦Y⟧ := Set.mem_Iic.mpr bot_le
    refine (Metric.infDist_le_dist_of_mem hbot_mem).trans ?_
    exact (MMClass.dist_le_one a ⊥).trans (hε₀_ge_one.trans hε₀_lt.le)
  have : Nonempty A.support := A.instNonemptySupport
  obtain ⟨κ, hκ_isom⟩ := exists_kuratowski_isometry A.support
  let h : ℕ → ParamDomain → ℝ := fun i s ↦ κ (f (φ s)) i
  have hh_slack : ∀ i : ℕ, ∀ s ∈ I₀, ∀ t ∈ I₀, h i s - h i t ≤ dist (ψ s) (ψ t) + ε₀ :=
    fun i s hs t ht ↦ by
      have h1 : |h i s - h i t| ≤ dist (κ (f (φ s))) (κ (f (φ t))) := by
        simpa only [Real.dist_eq, h] using
          BoundedContinuousFunction.dist_coe_le_dist (f := κ (f (φ s))) (g := κ (f (φ t))) i
      rw [hκ_isom.dist_eq] at h1
      have h2 : dist (f (φ s)) (f (φ t)) ≤ dist (φ s) (φ t) :=
        (hf_lip.dist_le_mul (φ s) (φ t)).trans_eq (by rw [NNReal.coe_one, one_mul]; rfl)
      have h3 := (abs_sub_le_iff.mp (hdist s hs t ht)).1
      linarith [le_abs_self (h i s - h i t)]
  have hbdd_inf : ∀ (i : ℕ) (y : Y),
      BddBelow (Set.range fun t : I₀ ↦ h i t.1 + dist y (ψ t.1)) := fun i y ↦ by
    refine ⟨h i s₀ - ε₀ - dist y (ψ s₀), ?_⟩
    rintro _ ⟨t, rfl⟩
    have hsl := hh_slack i s₀ hs₀ t.1 t.2
    have htri := dist_triangle (ψ s₀) y (ψ t.1)
    rw [dist_comm (ψ s₀) y] at htri
    linarith
  have : Nonempty I₀ := ⟨⟨s₀, hs₀⟩⟩
  obtain ⟨C₀, hC₀⟩ := (κ (f (φ s₀))).bounded
  let Bnd : Y → ℝ := fun y ↦ |κ (f (φ s₀)) 0| + max 0 C₀ + dist y (ψ s₀) + 2 * ε₀
  let g_raw : Y → ℕ → ℝ := fun y i ↦ (⨅ t : I₀, (h i t.1 + dist y (ψ t.1))) + ε₀ / 2
  have hg_bdd_pt : ∀ (y : Y) (i : ℕ), |g_raw y i| ≤ Bnd y := fun y i ↦ by
    have hup : ⨅ t : I₀, (h i t.1 + dist y (ψ t.1)) ≤ h i s₀ + dist y (ψ s₀) :=
      ciInf_le (hbdd_inf i y) ⟨s₀, hs₀⟩
    have hlow : h i s₀ - ε₀ - dist y (ψ s₀) ≤ ⨅ t : I₀, (h i t.1 + dist y (ψ t.1)) :=
      le_ciInf fun t ↦ by
        have hsl := hh_slack i s₀ hs₀ t.1 t.2
        have htri := dist_triangle (ψ s₀) y (ψ t.1)
        rw [dist_comm (ψ s₀) y] at htri
        linarith
    have hh0 : |h i s₀| ≤ |κ (f (φ s₀)) 0| + max 0 C₀ := by
      have hd : |h i s₀ - κ (f (φ s₀)) 0| ≤ C₀ := by
        simpa only [Real.dist_eq, h] using hC₀ i 0
      have htri : |h i s₀| ≤ |h i s₀ - κ (f (φ s₀)) 0| + |κ (f (φ s₀)) 0| := by
        simpa using abs_add_le (h i s₀ - κ (f (φ s₀)) 0) (κ (f (φ s₀)) 0)
      linarith [le_max_right 0 C₀]
    rcases abs_le.mp hh0 with ⟨hh0_l, hh0_r⟩
    dsimp only [g_raw, Bnd]
    exact abs_le.mpr ⟨by linarith [dist_nonneg (x := y) (y := ψ s₀), le_max_left 0 C₀],
      by linarith [dist_nonneg (x := y) (y := ψ s₀), le_max_left 0 C₀]⟩
  let G : Y → (ℕ →ᵇ ℝ) := fun y ↦
    BoundedContinuousFunction.mkOfDiscrete (g_raw y) (2 * Bnd y) fun i j ↦ by
      rw [Real.dist_eq]
      linarith [hg_bdd_pt y i, hg_bdd_pt y j, abs_sub (g_raw y i) (g_raw y j)]
  have hG_lip : LipschitzWith 1 G :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [NNReal.coe_one, one_mul]
      refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun i ↦ ?_
      simp only [G, BoundedContinuousFunction.mkOfDiscrete_apply, Real.dist_eq, g_raw]
      have hring : ((⨅ t : I₀, (h i t.1 + dist y₁ (ψ t.1))) + ε₀ / 2) -
          ((⨅ t : I₀, (h i t.1 + dist y₂ (ψ t.1))) + ε₀ / 2) =
          (⨅ t : I₀, (h i t.1 + dist y₁ (ψ t.1))) -
          (⨅ t : I₀, (h i t.1 + dist y₂ (ψ t.1))) := by ring
      rw [hring]
      have hle1 : (⨅ t : I₀, (h i t.1 + dist y₁ (ψ t.1))) - dist y₁ y₂ ≤
          ⨅ t : I₀, (h i t.1 + dist y₂ (ψ t.1)) :=
        le_ciInf fun t ↦ by
          linarith [ciInf_le (hbdd_inf i y₁) t, dist_triangle y₁ y₂ (ψ t.1)]
      have hle2 : (⨅ t : I₀, (h i t.1 + dist y₂ (ψ t.1))) - dist y₁ y₂ ≤
          ⨅ t : I₀, (h i t.1 + dist y₁ (ψ t.1)) :=
        le_ciInf fun t ↦ by
          have htri := dist_triangle y₂ y₁ (ψ t.1)
          rw [dist_comm y₂ y₁] at htri
          linarith [ciInf_le (hbdd_inf i y₂) t]
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hG_approx : ∀ s ∈ I₀, dist (κ (f (φ s))) (G (ψ s)) ≤ ε₀ / 2 := fun s hs ↦ by
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun i ↦ ?_
    simp only [G, BoundedContinuousFunction.mkOfDiscrete_apply, Real.dist_eq, g_raw]
    have hup : ⨅ t : I₀, (h i t.1 + dist (ψ s) (ψ t.1)) ≤ h i s := by
      simpa only [dist_self, add_zero] using ciInf_le (hbdd_inf i (ψ s)) ⟨s, hs⟩
    have hlow : h i s - ε₀ ≤ ⨅ t : I₀, (h i t.1 + dist (ψ s) (ψ t.1)) :=
      le_ciInf fun t ↦ by linarith [hh_slack i s hs t.1 t.2]
    change |h i s - ((⨅ t : I₀, (h i t.1 + dist (ψ s) (ψ t.1))) + ε₀ / 2)| ≤ ε₀ / 2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  let C : Set (ℕ →ᵇ ℝ) := closure (Set.range G)
  have : CompleteSpace C := isClosed_closure.isComplete.completeSpace_coe
  have : TopologicalSpace.SeparableSpace C := separableSpace_closure_range hG_lip
  let Cu : Type u := ULift.{u} C
  have : CompleteSpace Cu := completeSpace_ulift
  have : TopologicalSpace.SeparableSpace Cu := separableSpace_ulift
  let : MeasurableSpace Cu := borel Cu
  have : BorelSpace Cu := ⟨rfl⟩
  let Gu : Y → Cu := fun y ↦ ULift.up ⟨G y, subset_closure ⟨y, rfl⟩⟩
  have hGu_lip : LipschitzWith 1 Gu :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ hG_lip.dist_le_mul y₁ y₂
  let B : MetricMeasureSpace.{u} := Y.mapLipschitz Gu hGu_lip
  have hB_mem : (⟦B⟧ : MMClass.{u}) ∈ Set.Iic ⟦Y⟧ :=
    lipschitzDominates_mapLipschitz Y Gu hGu_lip
  have hboxAB : boxDist A B ≤ ε₀ := by
    let φA : ParamDomain → A := (Subtype.val : A.support → A) ∘ f ∘ φ
    have hφA_mp : MeasurePreserving φA paramMeasure A.measure :=
      (⟨measurable_subtype_coe, A.map_supportMeasure⟩ :
        MeasurePreserving (Subtype.val : A.support → A) A.supportMeasure A.measure).comp
        (hf_mp.comp φ.measurePreserving_coe)
    let φB : ParamDomain → B := Gu ∘ ψ
    have hGu_mp : MeasurePreserving (Gu : Y → B) Y.measure B.measure :=
      ⟨hGu_lip.continuous.measurable, rfl⟩
    have hφB_mp : MeasurePreserving φB paramMeasure B.measure :=
      hGu_mp.comp ψ.measurePreserving_coe
    refine boxDistWeighted_le_of_mem ⟨hε₀, ⟨φA, hφA_mp⟩, ⟨φB, hφB_mp⟩, I₀, hI₀, hvol,
      fun s hs t ht ↦ ?_⟩
    have hdA : dist (φA s) (φA t) = dist (κ (f (φ s))) (κ (f (φ t))) :=
      (Subtype.dist_eq _ _).trans (hκ_isom.dist_eq _ _).symm
    have hdB : dist (φB s) (φB t) = dist (G (ψ s)) (G (ψ t)) := rfl
    change |dist (φA s) (φA t) - dist (φB s) (φB t)| ≤ ε₀
    rw [hdA, hdB]
    have hs_ap := hG_approx s hs
    have ht_ap := hG_approx t ht
    have ht1 := dist_triangle4 (κ (f (φ s))) (G (ψ s)) (G (ψ t)) (κ (f (φ t)))
    have ht2 := dist_triangle4 (G (ψ s)) (κ (f (φ s))) (κ (f (φ t))) (G (ψ t))
    rw [dist_comm (G (ψ t)) (κ (f (φ t)))] at ht1
    rw [dist_comm (G (ψ s)) (κ (f (φ s)))] at ht2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  refine (Metric.infDist_le_dist_of_mem hB_mem).trans ?_
  rw [← hA_eq, MMClass.dist_mk]
  exact hboxAB.trans hε₀_lt.le

/-- Auxiliary wrapper carrying a limiting pseudometric on `S`. -/
private structure LimitCarrier (S : Type u) where
  val : S

/-- **Compactness of principal lower intervals**: every principal lower interval `{a | a ≤ b}` in
`MMClass.{u}` is compact in the `□_1` topology. -/
theorem MMClass.isCompact_Iic (b : MMClass.{u}) : IsCompact (Set.Iic b) := by
  induction b using Quotient.ind with | _ Y =>
  refine IsSeqCompact.isCompact fun xs hxs ↦ ?_
  let X : ℕ → MetricMeasureSpace.{u} := fun n ↦ Quotient.out (xs n)
  have hX_eq : ∀ n, (⟦X n⟧ : MMClass.{u}) = xs n := fun n ↦ Quotient.out_eq (xs n)
  have hdom : ∀ n, LipschitzDominates (X n) Y := fun n ↦ by
    have h := hxs n
    rwa [← hX_eq n, Set.mem_Iic, MMClass.mk_le_mk] at h
  choose fn hfn_lip hfn_mp using hdom
  have : Nonempty Y.support := Y.instNonemptySupport
  obtain ⟨c, hc_dense⟩ := TopologicalSpace.exists_dense_seq Y.support
  let Ω := ∀ q : ℕ × ℕ, Set.Icc (0 : ℝ) (dist (c q.1) (c q.2))
  have : ∀ q : ℕ × ℕ, CompactSpace (Set.Icc (0 : ℝ) (dist (c q.1) (c q.2))) :=
    fun _ ↦ isCompact_iff_compactSpace.mp isCompact_Icc
  let ω : ℕ → Ω := fun n q ↦ ⟨dist (fn n (c q.1)) (fn n (c q.2)), dist_nonneg,
    (hfn_lip n).dist_le_mul (c q.1) (c q.2) |>.trans_eq (NNReal.coe_one ▸ one_mul _)⟩
  obtain ⟨ω_lim, -, sub, hsub_mono, hω_tendsto⟩ :=
    isCompact_univ.isSeqCompact (fun n ↦ mem_univ (ω n))
  have hω_coord : ∀ i j : ℕ, Tendsto (fun k ↦ dist (fn (sub k) (c i)) (fn (sub k) (c j)))
      atTop (𝓝 (ω_lim (i, j) : ℝ)) := fun i j ↦
    (continuous_subtype_val.tendsto _).comp ((tendsto_pi_nhds.mp hω_tendsto) (i, j))
  let dk : ℕ → Y.support → Y.support → ℝ := fun k y₁ y₂ ↦ dist (fn (sub k) y₁) (fn (sub k) y₂)
  have hdk_eq : ∀ k y₁ y₁' y₂ y₂',
      |dk k y₁ y₂ - dk k y₁' y₂'| ≤ dist y₁ y₁' + dist y₂ y₂' := fun k y₁ y₁' y₂ y₂' ↦ by
    have h1 : dist (fn (sub k) y₁) (fn (sub k) y₁') ≤ dist y₁ y₁' := by
      simpa using (hfn_lip (sub k)).dist_le_mul y₁ y₁'
    have h2 : dist (fn (sub k) y₂) (fn (sub k) y₂') ≤ dist y₂ y₂' := by
      simpa using (hfn_lip (sub k)).dist_le_mul y₂ y₂'
    have ht1 := dist_triangle4 (fn (sub k) y₁) (fn (sub k) y₁') (fn (sub k) y₂') (fn (sub k) y₂)
    have ht2 := dist_triangle4 (fn (sub k) y₁') (fn (sub k) y₁) (fn (sub k) y₂) (fn (sub k) y₂')
    rw [dist_comm (fn (sub k) y₂') (fn (sub k) y₂)] at ht1
    rw [dist_comm (fn (sub k) y₁') (fn (sub k) y₁)] at ht2
    exact abs_sub_le_iff.mpr ⟨by dsimp only [dk]; linarith, by dsimp only [dk]; linarith⟩
  have hcau : ∀ y₁ y₂ : Y.support, CauchySeq (fun k ↦ dk k y₁ y₂) := fun y₁ y₂ ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp (hc_dense y₁) (ε / 6) (by positivity)
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.mp (hc_dense y₂) (ε / 6) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hω_coord i j).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := hdk_eq k y₁ (c i) y₂ (c j)
    have h2 := hdk_eq l y₁ (c i) y₂ (c j)
    have h3 : |dk k (c i) (c j) - dk l (c i) (c j)| < ε / 3 := by
      simpa only [Real.dist_eq, dk] using hN k hk l hl
    have htri1 := abs_sub_le (dk k y₁ y₂) (dk k (c i) (c j)) (dk l y₁ y₂)
    have htri2 := abs_sub_le (dk k (c i) (c j)) (dk l (c i) (c j)) (dk l y₁ y₂)
    rw [abs_sub_comm (dk l (c i) (c j)) (dk l y₁ y₂)] at htri2
    linarith
  choose dlim hdlim using fun y₁ y₂ ↦ cauchySeq_tendsto_of_complete (hcau y₁ y₂)
  have hdlim_self : ∀ y, dlim y y = 0 := fun y ↦
    tendsto_nhds_unique (hdlim y y) (by simp only [dk, dist_self]; exact tendsto_const_nhds)
  have hdlim_comm : ∀ y₁ y₂, dlim y₁ y₂ = dlim y₂ y₁ := fun y₁ y₂ ↦
    tendsto_nhds_unique (hdlim y₁ y₂)
      ((hdlim y₂ y₁).congr fun k ↦ by dsimp only [dk]; exact dist_comm _ _)
  have hdlim_tri : ∀ y₁ y₂ y₃, dlim y₁ y₃ ≤ dlim y₁ y₂ + dlim y₂ y₃ := fun y₁ y₂ y₃ ↦
    le_of_tendsto_of_tendsto (hdlim y₁ y₃) ((hdlim y₁ y₂).add (hdlim y₂ y₃))
      (Eventually.of_forall fun k ↦ dist_triangle _ _ _)
  have hdlim_le : ∀ y₁ y₂, dlim y₁ y₂ ≤ dist y₁ y₂ := fun y₁ y₂ ↦
    le_of_tendsto (hdlim y₁ y₂) (Eventually.of_forall fun k ↦ by
      simpa using (hfn_lip (sub k)).dist_le_mul y₁ y₂)
  let : PseudoMetricSpace (LimitCarrier Y.support) :=
    { dist := fun a b ↦ dlim a.val b.val
      dist_self := fun a ↦ hdlim_self a.val
      dist_comm := fun a b ↦ hdlim_comm a.val b.val
      dist_triangle := fun a b c ↦ hdlim_tri a.val b.val c.val }
  let Zc : Type u := UniformSpace.Completion (LimitCarrier Y.support)
  let ι : Y.support → Zc := fun y ↦ ((⟨y⟩ : LimitCarrier Y.support) : Zc)
  have hι_dist : ∀ y₁ y₂ : Y.support, dist (ι y₁) (ι y₂) = dlim y₁ y₂ := fun y₁ y₂ ↦
    UniformSpace.Completion.dist_eq (⟨y₁⟩ : LimitCarrier Y.support) ⟨y₂⟩
  have hι_lip : LipschitzWith 1 ι :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [NNReal.coe_one, one_mul, hι_dist]; exact hdlim_le y₁ y₂
  have : TopologicalSpace.SeparableSpace (LimitCarrier Y.support) :=
    ⟨Set.range (LimitCarrier.mk ∘ c), Set.countable_range _, fun ⟨y⟩ ↦
      Metric.mem_closure_iff.mpr fun r hr ↦
        let ⟨_, ⟨i, rfl⟩, hyi⟩ := Metric.mem_closure_iff.mp (hc_dense y) r hr
        ⟨⟨c i⟩, ⟨i, rfl⟩, (hdlim_le y (c i)).trans_lt hyi⟩⟩
  have : TopologicalSpace.SeparableSpace Zc := by
    obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense (LimitCarrier Y.support)
    refine ⟨((↑) : LimitCarrier Y.support → Zc) '' s, hs_cnt.image _, fun z ↦
      Metric.mem_closure_iff.mpr fun r hr ↦ ?_⟩
    obtain ⟨_, ⟨x, rfl⟩, hzx⟩ :=
      Metric.mem_closure_iff.mp (UniformSpace.Completion.denseRange_coe z) (r / 2) (half_pos hr)
    obtain ⟨w, hws, hxw⟩ := Metric.mem_closure_iff.mp (hs_dense x) (r / 2) (half_pos hr)
    have hdxw : dist (x : Zc) (w : Zc) = dist x w := UniformSpace.Completion.dist_eq x w
    exact ⟨w, ⟨w, hws, rfl⟩, (dist_triangle z x w).trans_lt (by rw [hdxw]; linarith)⟩
  let : MeasurableSpace Zc := borel Zc
  have : BorelSpace Zc := ⟨rfl⟩
  let Z : MetricMeasureSpace.{u} := Y.supportSpace.mapLipschitz ι hι_lip
  have hZ_mem : (⟦Z⟧ : MMClass.{u}) ∈ Set.Iic ⟦Y⟧ :=
    (lipschitzDominates_mapLipschitz Y.supportSpace ι hι_lip).trans
      (isMMIsomorphic_supportSpace Y).symm.lipschitzDominates
  refine ⟨⟦Z⟧, hZ_mem, sub, hsub_mono, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htight : IsTightMeasureSet ({Y.supportMeasure} : Set (Measure Y.support)) :=
    isTightMeasureSet_singleton_of_innerRegular
  obtain ⟨K, hK_comp, hK_compl⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
      (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  have hK_le : Y.supportMeasure Kᶜ ≤ ENNReal.ofReal (ε / 2) := hK_compl _ rfl
  obtain ⟨F, hF_fin, hF_cov⟩ :=
    Metric.totallyBounded_iff.mp (hK_comp.prod hK_comp).totallyBounded (ε / 16) (by positivity)
  have hconv_pt : ∀ p : Y.support × Y.support,
      ∀ᶠ k in atTop, |dk k p.1 p.2 - dlim p.1 p.2| < ε / 4 := fun p ↦ by
    simpa only [Real.dist_eq] using
      Metric.tendsto_nhds.mp (hdlim p.1 p.2) (ε / 4) (by positivity)
  have hev_F : ∀ᶠ k in atTop, ∀ p ∈ F, |dk k p.1 p.2 - dlim p.1 p.2| < ε / 4 :=
    ((Filter.eventually_all_finset hF_fin.toFinset).mpr fun p _ ↦ hconv_pt p).mono
      fun _ hk p hp ↦ hk p (hF_fin.mem_toFinset.mpr hp)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_F
  obtain ⟨ψY⟩ := exists_parameterization Y.supportSpace
  let ψ₀ : ParamDomain → Y.support := ψY
  have hψ₀_mp : MeasurePreserving ψ₀ paramMeasure Y.supportMeasure := ψY.measurePreserving_coe
  refine ⟨N, fun k hk ↦ ?_⟩
  change dist (xs (sub k)) ⟦Z⟧ < ε
  rw [← hX_eq (sub k), MMClass.dist_mk]
  let φk_fn : ParamDomain → X (sub k) :=
    (Subtype.val : (X (sub k)).support → X (sub k)) ∘ fn (sub k) ∘ ψ₀
  have hφk_mp : MeasurePreserving φk_fn paramMeasure (X (sub k)).measure := by
    have hval_mp : MeasurePreserving (Subtype.val : (X (sub k)).support → X (sub k))
        (X (sub k)).supportMeasure (X (sub k)).measure :=
      ⟨measurable_subtype_coe, (X (sub k)).map_supportMeasure⟩
    exact hval_mp.comp ((hfn_mp (sub k)).comp hψ₀_mp)
  let φZ_fn : ParamDomain → Z := ι ∘ ψ₀
  have hι_mp : MeasurePreserving (ι : Y.support → Z) Y.supportMeasure Z.measure :=
    ⟨hι_lip.continuous.measurable, rfl⟩
  have hφZ_mp : MeasurePreserving φZ_fn paramMeasure Z.measure := hι_mp.comp hψ₀_mp
  let hKc_meas : MeasurableSet Kᶜ := hK_comp.isClosed.measurableSet.compl
  let I₀ : Set ParamDomain := ψ₀ ⁻¹' K
  have hI₀_meas : MeasurableSet I₀ := hψ₀_mp.measurable hK_comp.isClosed.measurableSet
  have hI₀_compl : paramMeasure I₀ᶜ ≤ ENNReal.ofReal (1 * (ε / 2)) := by
    dsimp only [I₀]
    rw [one_mul, ← preimage_compl, hψ₀_mp.measure_preimage hKc_meas.nullMeasurableSet]
    exact hK_le
  have hle_half : boxDist (X (sub k)) Z ≤ ε / 2 := by
    refine boxDistWeighted_le_of_mem ⟨(half_pos hε).le, ⟨φk_fn, hφk_mp⟩, ⟨φZ_fn, hφZ_mp⟩,
      I₀, hI₀_meas, hI₀_compl, fun s hs t ht ↦ ?_⟩
    have hdk_s : dist (φk_fn s) (φk_fn t) = dk k (ψ₀ s) (ψ₀ t) := Subtype.dist_eq _ _
    have hdZ_s : dist (φZ_fn s) (φZ_fn t) = dlim (ψ₀ s) (ψ₀ t) := hι_dist (ψ₀ s) (ψ₀ t)
    change |dist (φk_fn s) (φk_fn t) - dist (φZ_fn s) (φZ_fn t)| ≤ ε / 2
    rw [hdk_s, hdZ_s]
    have hmem_KK : (ψ₀ s, ψ₀ t) ∈ K ×ˢ K := ⟨hs, ht⟩
    obtain ⟨p, hpF, hp_ball⟩ := Set.mem_iUnion₂.mp (hF_cov hmem_KK)
    rw [Metric.mem_ball, Prod.dist_eq] at hp_ball
    have hp1 : dist (ψ₀ s) p.1 < ε / 16 := (le_max_left _ _).trans_lt hp_ball
    have hp2 : dist (ψ₀ t) p.2 < ε / 16 := (le_max_right _ _).trans_lt hp_ball
    have h1 := hdk_eq k (ψ₀ s) p.1 (ψ₀ t) p.2
    have h2 : |dlim (ψ₀ s) (ψ₀ t) - dlim p.1 p.2| ≤ dist (ψ₀ s) p.1 + dist (ψ₀ t) p.2 := by
      have ha : dlim (ψ₀ s) (ψ₀ t) ≤ dlim (ψ₀ s) p.1 + dlim p.1 p.2 + dlim p.2 (ψ₀ t) :=
        (hdlim_tri _ _ _).trans (add_le_add (hdlim_tri _ _ _) le_rfl)
      have hb : dlim p.1 p.2 ≤ dlim p.1 (ψ₀ s) + dlim (ψ₀ s) (ψ₀ t) + dlim (ψ₀ t) p.2 :=
        (hdlim_tri _ _ _).trans (add_le_add (hdlim_tri _ _ _) le_rfl)
      rw [hdlim_comm p.2 (ψ₀ t)] at ha
      rw [hdlim_comm p.1 (ψ₀ s)] at hb
      have hl1 := hdlim_le (ψ₀ s) p.1
      have hl2 := hdlim_le (ψ₀ t) p.2
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have h3 := hN k hk p hpF
    have hsplit : dk k (ψ₀ s) (ψ₀ t) - dlim (ψ₀ s) (ψ₀ t) =
        (dk k (ψ₀ s) (ψ₀ t) - dk k p.1 p.2) + (dk k p.1 p.2 - dlim p.1 p.2) +
        (dlim p.1 p.2 - dlim (ψ₀ s) (ψ₀ t)) := by ring
    rw [hsplit]
    have htri : |(dk k (ψ₀ s) (ψ₀ t) - dk k p.1 p.2) + (dk k p.1 p.2 - dlim p.1 p.2) +
        (dlim p.1 p.2 - dlim (ψ₀ s) (ψ₀ t))| ≤
        |dk k (ψ₀ s) (ψ₀ t) - dk k p.1 p.2| + |dk k p.1 p.2 - dlim p.1 p.2| +
        |dlim (ψ₀ s) (ψ₀ t) - dlim p.1 p.2| := by
      rw [abs_sub_comm (dlim (ψ₀ s) (ψ₀ t)) (dlim p.1 p.2)]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  linarith

/-- Every principal lower interval `{a | a ≤ b}` in `MMClass.{u}` is `□_1`-closed. -/
theorem MMClass.isClosed_Iic (b : MMClass.{u}) : IsClosed (Set.Iic b) :=
  (MMClass.isCompact_Iic b).isClosed

/-- **Joint stability of `LipschitzDominates` under `□_1`-limits**: if
`LipschitzDominates (A_seq n) (B_seq n)` for all `n : ℕ`, `boxDist (A_seq n) A → 0`, and
`boxDist (B_seq n) B → 0`, then `LipschitzDominates A B`. -/
theorem lipschitzDominates_of_tendsto_boxDist {A_seq : ℕ → MetricMeasureSpace.{u}}
    {B_seq : ℕ → MetricMeasureSpace.{v}} {A : MetricMeasureSpace.{w}}
    {B : MetricMeasureSpace.{u'}} (hdom : ∀ n, LipschitzDominates (A_seq n) (B_seq n))
    (hboxA : Tendsto (fun n ↦ boxDist (A_seq n) A) atTop (𝓝 0))
    (hboxB : Tendsto (fun n ↦ boxDist (B_seq n) B) atTop (𝓝 0)) :
    LipschitzDominates A B := by
  obtain ⟨A₀, hA₀⟩ := exists_isMMIsomorphic_zero A
  obtain ⟨B₀, hB₀⟩ := exists_isMMIsomorphic_zero B
  choose An₀ hAn₀ using fun n ↦ exists_isMMIsomorphic_zero (A_seq n)
  choose Bn₀ hBn₀ using fun n ↦ exists_isMMIsomorphic_zero (B_seq n)
  rw [lipschitzDominates_congr hA₀ hB₀]
  have hdom₀ : ∀ n, (⟦An₀ n⟧ : MMClass.{0}) ∈ Set.Iic ⟦Bn₀ n⟧ := fun n ↦
    (lipschitzDominates_congr (hAn₀ n) (hBn₀ n)).mp (hdom n)
  have hboxA₀ : Tendsto (fun n ↦ dist (⟦An₀ n⟧ : MMClass.{0}) ⟦A₀⟧) atTop (𝓝 0) :=
    hboxA.congr fun n ↦ boxDist_congr (hAn₀ n) hA₀
  have hboxB₀ : Tendsto (fun n ↦ boxDist (Bn₀ n) B₀) atTop (𝓝 0) :=
    hboxB.congr fun n ↦ boxDist_congr (hBn₀ n) hB₀
  have hc_ex : ∀ n : ℕ, ∃ c ∈ Set.Iic (⟦B₀⟧ : MMClass.{0}),
      dist (⟦An₀ n⟧ : MMClass.{0}) c < boxDist (Bn₀ n) B₀ + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : Metric.infDist (⟦An₀ n⟧ : MMClass.{0}) (Set.Iic ⟦B₀⟧) <
        boxDist (Bn₀ n) B₀ + 1 / ((n : ℝ) + 1) :=
      (infDist_Iic_mk_le_boxDist (Bn₀ n) B₀ (hdom₀ n)).trans_lt
        (lt_add_of_pos_right _ (by positivity))
    exact (Metric.infDist_lt_iff ⟨⟦B₀⟧, Set.mem_Iic.mpr le_rfl⟩).mp hlt
  choose c hc_mem hc_dist using hc_ex
  have hc_lim : Tendsto c atTop (𝓝 (⟦A₀⟧ : MMClass.{0})) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hd_An_c : Tendsto (fun n ↦ dist (⟦An₀ n⟧ : MMClass.{0}) (c n)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hc_dist n).le)
        (by simpa using hboxB₀.add tendsto_one_div_add_atTop_nhds_zero_nat)
    have hsum : Tendsto (fun n ↦ dist (⟦An₀ n⟧ : MMClass.{0}) ⟦A₀⟧ +
        dist (⟦An₀ n⟧ : MMClass.{0}) (c n)) atTop (𝓝 0) := by
      simpa using hboxA₀.add hd_An_c
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hsum
    rw [dist_comm (c n) ⟦A₀⟧, dist_comm (⟦An₀ n⟧ : MMClass.{0}) ⟦A₀⟧]
    exact dist_triangle _ ⟦An₀ n⟧ _
  exact (MMClass.isClosed_Iic (⟦B₀⟧ : MMClass.{0})).mem_of_tendsto hc_lim
    (Eventually.of_forall hc_mem)

/-- Left-hand `□_1`-limit stability of `LipschitzDominates`. -/
theorem lipschitzDominates_of_tendsto_boxDist_left {X : MetricMeasureSpace.{u}}
    {Y : ℕ → MetricMeasureSpace.{v}} {Z : MetricMeasureSpace.{w}}
    (hdom : ∀ n, LipschitzDominates (Y n) X)
    (hbox : Tendsto (fun n ↦ boxDist (Y n) Z) atTop (𝓝 0)) :
    LipschitzDominates Z X :=
  lipschitzDominates_of_tendsto_boxDist (B_seq := fun _ ↦ X) hdom hbox
    (by simp only [boxDist_self]; exact tendsto_const_nhds)

/-- Right-hand `□_1`-limit stability of `LipschitzDominates`. -/
theorem lipschitzDominates_of_tendsto_boxDist_right {X : MetricMeasureSpace.{u}}
    {Y : ℕ → MetricMeasureSpace.{v}} {Z : MetricMeasureSpace.{w}}
    (hdom : ∀ n, LipschitzDominates X (Y n))
    (hbox : Tendsto (fun n ↦ boxDist (Y n) Z) atTop (𝓝 0)) :
    LipschitzDominates X Z :=
  lipschitzDominates_of_tendsto_boxDist (A_seq := fun _ ↦ X) hdom
    (by simp only [boxDist_self]; exact tendsto_const_nhds) hbox

/-- **Weak-closure compatibility of `LipschitzDominates`**: any weak limit of `1`-Lipschitz
pushforwards of `Y` into a Polish metric space `α` is Lipschitz-dominated by `Y`. -/
theorem lipschitzDominates_of_tendsto_weak_mapLipschitz (Y : MetricMeasureSpace.{u})
    {α : Type v} [MetricSpace α] [CompleteSpace α] [TopologicalSpace.SeparableSpace α]
    [MeasurableSpace α] [BorelSpace α] {F : ℕ → Y → α} (hF : ∀ n, LipschitzWith 1 (F n))
    {μs : ℕ → ProbabilityMeasure α} {μ : ProbabilityMeasure α}
    (hμs : ∀ n, (μs n : Measure α) = Y.measure.map (F n))
    (hweak : Tendsto μs atTop (𝓝 μ)) :
    LipschitzDominates (MetricMeasureSpace.ofProbabilityMeasure (μ : Measure α)) Y := by
  refine lipschitzDominates_of_tendsto_boxDist_left
    (fun n ↦ lipschitzDominates_mapLipschitz Y (F n) (hF n)) ?_
  refine (tendsto_boxDist_of_tendsto_probabilityMeasure hweak).congr fun n ↦ ?_
  have hiso : IsMMIsomorphic (MetricMeasureSpace.ofProbabilityMeasure (μs n : Measure α))
      (Y.mapLipschitz (F n) (hF n)) :=
    isMMIsomorphic_of_measurePreserving_isometry isometry_id ⟨measurable_id, by
      change (μs n : Measure α).map id = Y.measure.map (F n)
      rw [Measure.map_id, hμs n]⟩
  exact boxDist_congr hiso (IsMMIsomorphic.refl _)

/-- Every principal upper interval `{b | a ≤ b}` in `MMClass.{u}` is `□_1`-closed. -/
theorem MMClass.isClosed_Ici (a : MMClass.{u}) : IsClosed (Set.Ici a) := by
  refine IsSeqClosed.isClosed fun xs z hmem htend ↦ ?_
  induction a using Quotient.ind with | _ X =>
  induction z using Quotient.ind with | _ Z =>
  have hY : ∀ n, LipschitzDominates X (Quotient.out (xs n)) := fun n ↦ by
    have h := hmem n
    rwa [← Quotient.out_eq (xs n), Set.mem_Ici, MMClass.mk_le_mk] at h
  have hbox : Tendsto (fun n ↦ boxDist (Quotient.out (xs n)) Z) atTop (𝓝 0) := by
    have hd := tendsto_iff_dist_tendsto_zero.mp htend
    refine hd.congr fun n ↦ ?_
    conv_lhs => rw [← Quotient.out_eq (xs n)]
    rfl
  exact lipschitzDominates_of_tendsto_boxDist_right hY hbox

/-! ### 2. Gromov Pyramids, Principal Pyramids, and Compactness -/

/-- A subset `P ⊆ MMClass.{u}` is a **Gromov pyramid** if it is nonempty, downward-closed under
Gromov's Lipschitz order `≤`, upward-directed under `≤`, and closed in the `□_1` topology. -/
def IsPyramid (P : Set MMClass.{u}) : Prop :=
  P.Nonempty ∧
    (∀ ⦃a b : MMClass.{u}⦄, a ≤ b → b ∈ P → a ∈ P) ∧
    (∀ ⦃a b : MMClass.{u}⦄, a ∈ P → b ∈ P → ∃ c ∈ P, a ≤ c ∧ b ≤ c) ∧
    IsClosed P

theorem isPyramid_def (P : Set MMClass.{u}) :
    IsPyramid P = (P.Nonempty ∧ (∀ ⦃a b : MMClass.{u}⦄, a ≤ b → b ∈ P → a ∈ P) ∧
      (∀ ⦃a b : MMClass.{u}⦄, a ∈ P → b ∈ P → ∃ c ∈ P, a ≤ c ∧ b ≤ c) ∧ IsClosed P) := rfl

theorem IsPyramid.nonempty {P : Set MMClass.{u}} (hP : IsPyramid P) : P.Nonempty := hP.1

theorem IsPyramid.mem_of_le {P : Set MMClass.{u}} (hP : IsPyramid P) {a b : MMClass.{u}}
    (hab : a ≤ b) (hb : b ∈ P) : a ∈ P := hP.2.1 hab hb

theorem IsPyramid.directed {P : Set MMClass.{u}} (hP : IsPyramid P) {a b : MMClass.{u}}
    (ha : a ∈ P) (hb : b ∈ P) : ∃ c ∈ P, a ≤ c ∧ b ≤ c := hP.2.2.1 ha hb

theorem IsPyramid.isClosed {P : Set MMClass.{u}} (hP : IsPyramid P) : IsClosed P := hP.2.2.2

/-- Every Gromov pyramid contains the one-point class `⊥ = ⟦pointSpace⟧`. -/
theorem IsPyramid.bot_mem {P : Set MMClass.{u}} (hP : IsPyramid P) : (⊥ : MMClass.{u}) ∈ P :=
  let ⟨_, hb⟩ := hP.nonempty; hP.mem_of_le bot_le hb

/-- The **principal pyramid** `𝒫_X := {a ∈ MMClass | a ≤ ⟦X⟧}` generated by an mm-space `X`. -/
def principalPyramid (X : MetricMeasureSpace.{u}) : Set MMClass.{u} := Set.Iic ⟦X⟧

theorem principalPyramid_def (X : MetricMeasureSpace.{u}) : principalPyramid X = Set.Iic ⟦X⟧ := rfl

@[simp] theorem mem_principalPyramid_iff {X : MetricMeasureSpace.{u}} {a : MMClass.{u}} :
    a ∈ principalPyramid X ↔ a ≤ ⟦X⟧ := Set.mem_Iic

/-- Representative membership characterization for `principalPyramid`. -/
theorem mk_mem_principalPyramid_iff {X Y : MetricMeasureSpace.{u}} :
    ⟦Y⟧ ∈ principalPyramid X ↔ LipschitzDominates Y X := Set.mem_Iic

theorem self_mem_principalPyramid (X : MetricMeasureSpace.{u}) : ⟦X⟧ ∈ principalPyramid X :=
  Set.mem_Iic.mpr le_rfl

/-- Every principal pyramid `principalPyramid X` is a Gromov pyramid. -/
theorem isPyramid_principalPyramid (X : MetricMeasureSpace.{u}) :
    IsPyramid (principalPyramid X) :=
  ⟨⟨⟦X⟧, self_mem_principalPyramid X⟩,
    fun _ _ hab hb ↦ Set.mem_Iic.mpr (hab.trans (Set.mem_Iic.mp hb)),
    fun _ _ ha hb ↦ ⟨⟦X⟧, self_mem_principalPyramid X, Set.mem_Iic.mp ha, Set.mem_Iic.mp hb⟩,
    MMClass.isClosed_Iic ⟦X⟧⟩

/-- **Compactness of principal pyramids**: for every Gromov mm-space `Y`, its principal pyramid
`principalPyramid Y` is compact in `(MMClass, boxDist)`. -/
theorem isCompact_principalPyramid (Y : MetricMeasureSpace.{u}) :
    IsCompact (principalPyramid Y) := MMClass.isCompact_Iic ⟦Y⟧

/-- Inclusion of principal pyramids characterizes Gromov's Lipschitz order. -/
theorem principalPyramid_subset_iff {X Y : MetricMeasureSpace.{u}} :
    principalPyramid X ⊆ principalPyramid Y ↔ LipschitzDominates X Y :=
  ⟨fun h ↦ Set.mem_Iic.mp (h (self_mem_principalPyramid X)),
    fun h _ ha ↦ Set.mem_Iic.mpr ((Set.mem_Iic.mp ha).trans h)⟩

/-- Equality of principal pyramids characterizes mm-isomorphism. -/
theorem principalPyramid_eq_iff_isMMIsomorphic {X Y : MetricMeasureSpace.{u}} :
    principalPyramid X = principalPyramid Y ↔ IsMMIsomorphic X Y := by
  rw [Set.Subset.antisymm_iff, principalPyramid_subset_iff, principalPyramid_subset_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ h₁.isMMIsomorphic h₂,
    fun h ↦ ⟨h.lipschitzDominates, h.symm.lipschitzDominates⟩⟩

/-- The principal pyramid of `pointSpace` is the singleton `{⟦pointSpace⟧}`. -/
@[simp] theorem principalPyramid_pointSpace :
    principalPyramid pointSpace.{u} = {⟦pointSpace.{u}⟧} := by
  ext a; simp [mem_principalPyramid_iff, ← MMClass.bot_eq_pointSpace, le_bot_iff]

/-- The entire space `Set.univ : Set MMClass.{u}` is a Gromov pyramid (upward-directed via
`prodSupSpace`). -/
theorem isPyramid_univ : IsPyramid (Set.univ : Set MMClass.{u}) := by
  refine ⟨⟨⊥, mem_univ _⟩, fun _ _ _ _ ↦ mem_univ _, fun a b _ _ ↦ ?_, isClosed_univ⟩
  induction a using Quotient.ind with | _ X =>
  induction b using Quotient.ind with | _ Y =>
  exact ⟨⟦prodSupSpace X Y⟧, mem_univ _, lipschitzDominates_fst_prodSupSpace X Y,
    lipschitzDominates_snd_prodSupSpace X Y⟩

/-- Non-vacuity witness: `Set.univ : Set MMClass.{u}` is a genuine **non-principal** Gromov pyramid
(no single mm-space `X` can Lipschitz-dominate two-point spaces of arbitrarily large separation). -/
theorem not_exists_principalPyramid_eq_univ :
    ¬ ∃ X : MetricMeasureSpace.{u}, principalPyramid X = Set.univ := by
  rintro ⟨X, hX⟩
  set R : ℝ := observableDiameter X (1 / 4) + 1
  have hR_pos : 0 < R := by linarith [observableDiameter_nonneg X (1 / 4)]
  let upR : twoPointSpace R → ULift.{u} ℝ := ULift.up
  have hup_isom : Isometry upR := Isometry.of_dist_eq fun _ _ ↦ rfl
  have : CompleteSpace (ULift.{u} ℝ) := completeSpace_ulift
  have : TopologicalSpace.SeparableSpace (ULift.{u} ℝ) := separableSpace_ulift
  let : MeasurableSpace (ULift.{u} ℝ) := borel (ULift.{u} ℝ)
  have : BorelSpace (ULift.{u} ℝ) := ⟨rfl⟩
  let W : MetricMeasureSpace.{u} := (twoPointSpace R).mapLipschitz upR hup_isom.lipschitzWith
  have hisoW : IsMMIsomorphic (twoPointSpace R) W :=
    isMMIsomorphic_of_measurePreserving_isometry hup_isom ⟨hup_isom.continuous.measurable, rfl⟩
  have hdom : LipschitzDominates W X := by
    have hmem : (⟦W⟧ : MMClass.{u}) ∈ principalPyramid X := hX.symm ▸ mem_univ _
    exact mk_mem_principalPyramid_iff.mp hmem
  have hle : observableDiameter (twoPointSpace R) (1 / 4) ≤ observableDiameter X (1 / 4) := by
    rw [hisoW.observableDiameter_eq]
    exact hdom.observableDiameter_le (by norm_num)
  have hge : R ≤ observableDiameter (twoPointSpace R) (1 / 4) := by
    have hed : ENNReal.ofReal R ≤ observableEDiameter (twoPointSpace R) (1 / 4) := by
      let μ₂ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac R
      change ENNReal.ofReal R ≤ MeasureTheory.obsDiam μ₂ (ENNReal.ofReal (1 / 4))
      have hid := MeasureTheory.partialDiam_map_le_obsDiam (μ := μ₂)
        (κ := ENNReal.ofReal (1 / 4)) (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ))
      rw [Measure.map_id] at hid
      refine le_trans ?_ hid
      refine le_iInf fun E ↦ le_iInf fun hE_meas ↦ le_iInf fun hE_mass ↦ ?_
      have hgt_half : (2 : ℝ≥0∞)⁻¹ < μ₂ E := by
        have hlt : (2 : ℝ≥0∞)⁻¹ < 1 - ENNReal.ofReal (1 / 4) := by
          have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
            rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
          rw [h2, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
          exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
        exact hlt.trans_le hE_mass
      have h0E : (0 : ℝ) ∈ E := by
        by_contra h0
        have hle2 : μ₂ E ≤ (2 : ℝ≥0∞)⁻¹ := by
          simp only [μ₂, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
            smul_eq_mul, Measure.dirac_apply' _ hE_meas, indicator_of_notMem h0, mul_zero, zero_add]
          by_cases hR : R ∈ E <;> simp [hR]
        exact (not_lt.mpr hle2) hgt_half
      have hRE : R ∈ E := by
        by_contra hR
        have hle2 : μ₂ E ≤ (2 : ℝ≥0∞)⁻¹ := by
          simp only [μ₂, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
            smul_eq_mul, Measure.dirac_apply' _ hE_meas, indicator_of_notMem hR, mul_zero, add_zero]
          by_cases h0 : (0 : ℝ) ∈ E <;> simp [h0]
        exact (not_lt.mpr hle2) hgt_half
      have hed0R : ENNReal.ofReal R = edist (0 : ℝ) R := by
        rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hR_pos]
      exact hed0R ▸ Metric.edist_le_ediam_of_mem h0E hRE
    have htr := ENNReal.toReal_mono
      (observableEDiameter_lt_top_of_pos (twoPointSpace R) (by norm_num)).ne hed
    rwa [ENNReal.toReal_ofReal hR_pos.le] at htr
  linarith

/-! ### 3. Hausdorff Box Distance on Pyramids and Control of `observableDist` -/

/-- The **Hausdorff `□_1`-distance** on subsets of `MMClass.{u}`. -/
def hausdorffBoxDist (P Q : Set MMClass.{u}) : ℝ := Metric.hausdorffDist P Q

theorem hausdorffBoxDist_def (P Q : Set MMClass.{u}) :
    hausdorffBoxDist P Q = Metric.hausdorffDist P Q := rfl

theorem hausdorffBoxDist_nonneg (P Q : Set MMClass.{u}) : 0 ≤ hausdorffBoxDist P Q :=
  Metric.hausdorffDist_nonneg

@[simp] theorem hausdorffBoxDist_self (P : Set MMClass.{u}) : hausdorffBoxDist P P = 0 :=
  Metric.hausdorffDist_self_zero

theorem hausdorffBoxDist_symm (P Q : Set MMClass.{u}) :
    hausdorffBoxDist P Q = hausdorffBoxDist Q P := Metric.hausdorffDist_comm

private theorem isBounded_set_mmClass (P : Set MMClass.{u}) : Bornology.IsBounded P :=
  Metric.isBounded_iff.mpr ⟨1, fun a _ b _ ↦ MMClass.dist_le_one a b⟩

private theorem hausdorffEDist_ne_top_of_nonempty {P Q : Set MMClass.{u}} (hP : P.Nonempty)
    (hQ : Q.Nonempty) : Metric.hausdorffEDist P Q ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hP hQ
    (isBounded_set_mmClass P) (isBounded_set_mmClass Q)

theorem hausdorffBoxDist_le_one (P Q : Set MMClass.{u}) : hausdorffBoxDist P Q ≤ 1 := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp [hausdorffBoxDist]
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · simp [hausdorffBoxDist]
  exact Metric.hausdorffDist_le_of_mem_dist zero_le_one
    (fun a _ ↦ ⟨q₀, hq₀, MMClass.dist_le_one a q₀⟩) (fun b _ ↦ ⟨p₀, hp₀, MMClass.dist_le_one b p₀⟩)

/-- Triangle inequality for `hausdorffBoxDist` on nonempty subsets of `MMClass.{u}`. -/
theorem hausdorffBoxDist_triangle {P Q R : Set MMClass.{u}} (hP : P.Nonempty) (hQ : Q.Nonempty) :
    hausdorffBoxDist P R ≤ hausdorffBoxDist P Q + hausdorffBoxDist Q R :=
  Metric.hausdorffDist_triangle (hausdorffEDist_ne_top_of_nonempty hP hQ)

/-- Two Gromov pyramids have `hausdorffBoxDist = 0` if and only if they are equal. -/
theorem hausdorffBoxDist_eq_zero_iff_of_isPyramid {P Q : Set MMClass.{u}}
    (hP : IsPyramid P) (hQ : IsPyramid Q) :
    hausdorffBoxDist P Q = 0 ↔ P = Q :=
  hP.isClosed.hausdorffDist_zero_iff_eq hQ.isClosed
    (hausdorffEDist_ne_top_of_nonempty hP.nonempty hQ.nonempty)

/-- **1-Lipschitz stability of principal pyramids**: the Hausdorff box distance between
`principalPyramid X` and `principalPyramid Y` is at most `boxDist X Y`. -/
theorem hausdorffBoxDist_principalPyramid_le_boxDist (X Y : MetricMeasureSpace.{u}) :
    hausdorffBoxDist (principalPyramid X) (principalPyramid Y) ≤ boxDist X Y :=
  Metric.hausdorffDist_le_of_infDist (boxDist_nonneg X Y)
    (fun _ ha ↦ infDist_Iic_mk_le_boxDist X Y ha)
    (fun _ hb ↦ (infDist_Iic_mk_le_boxDist Y X hb).trans_eq (boxDist_symm Y X))

/-- Corollary with factor `2`: `hausdorffBoxDist (principalPyramid X) (principalPyramid Y)` is at
most `2 * boxDist X Y`. -/
theorem hausdorffBoxDist_principalPyramid_le_two_mul_boxDist (X Y : MetricMeasureSpace.{u}) :
    hausdorffBoxDist (principalPyramid X) (principalPyramid Y) ≤ 2 * boxDist X Y := by
  linarith [boxDist_nonneg X Y, hausdorffBoxDist_principalPyramid_le_boxDist X Y]

/-- Exact identity with `pointSpace`: `hausdorffBoxDist (principalPyramid X) (principalPyramid *)`
equals `boxDist X *`. -/
theorem hausdorffBoxDist_principalPyramid_pointSpace (X : MetricMeasureSpace.{u}) :
    hausdorffBoxDist (principalPyramid X) (principalPyramid pointSpace.{u}) =
      boxDist X pointSpace.{u} := by
  refine le_antisymm (hausdorffBoxDist_principalPyramid_le_boxDist X pointSpace.{u}) ?_
  have hinf := Metric.infDist_le_hausdorffDist_of_mem (self_mem_principalPyramid X)
    (hausdorffEDist_ne_top_of_nonempty (isPyramid_principalPyramid X).nonempty
      (isPyramid_principalPyramid pointSpace.{u}).nonempty)
  simpa only [principalPyramid_pointSpace, Metric.infDist_singleton, MMClass.dist_mk,
    hausdorffBoxDist] using hinf

/-- **Quantitative control at the one-point pyramid**: `observableDist X pointSpace` is bounded
above by `hausdorffBoxDist (principalPyramid X) (principalPyramid pointSpace)`. -/
theorem observableDist_pointSpace_le_hausdorffBoxDist_principalPyramid
    (X : MetricMeasureSpace.{u}) :
    observableDist X pointSpace.{u} ≤
      hausdorffBoxDist (principalPyramid X) (principalPyramid pointSpace.{u}) :=
  (observableDist_le_boxDist X pointSpace.{u}).trans_eq
    (hausdorffBoxDist_principalPyramid_pointSpace X).symm

/-- `hausdorffBoxDist` between principal pyramids vanishes if and only if `X` and `Y` are
mm-isomorphic. -/
theorem hausdorffBoxDist_principalPyramid_eq_zero_iff {X Y : MetricMeasureSpace.{u}} :
    hausdorffBoxDist (principalPyramid X) (principalPyramid Y) = 0 ↔ IsMMIsomorphic X Y :=
  (hausdorffBoxDist_eq_zero_iff_of_isPyramid (isPyramid_principalPyramid X)
    (isPyramid_principalPyramid Y)).trans principalPyramid_eq_iff_isMMIsomorphic

/-- Convergence of principal pyramids in `hausdorffBoxDist` to `principalPyramid Y` implies
`boxDist (X n) Y → 0`. -/
theorem tendsto_boxDist_of_tendsto_hausdorffBoxDist_principalPyramid
    {X : ℕ → MetricMeasureSpace.{u}} {Y : MetricMeasureSpace.{u}}
    (h : Tendsto (fun n ↦ hausdorffBoxDist (principalPyramid (X n)) (principalPyramid Y))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ boxDist (X n) Y) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀_pos, hfreq⟩ := hnot
  obtain ⟨s₁, hs₁_mono, hs₁_ge⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hsub_lim : Tendsto
      (fun k ↦ hausdorffBoxDist (principalPyramid (X (s₁ k))) (principalPyramid Y))
      atTop (𝓝 0) := h.comp hs₁_mono.tendsto_atTop
  have hchoose_b : ∀ k : ℕ, ∃ b ∈ principalPyramid Y, dist (⟦X (s₁ k)⟧ : MMClass.{u}) b <
      hausdorffBoxDist (principalPyramid (X (s₁ k))) (principalPyramid Y) + 1 / ((k : ℝ) + 1) :=
    fun k ↦ Metric.exists_dist_lt_of_hausdorffDist_lt (self_mem_principalPyramid (X (s₁ k)))
      (lt_add_of_pos_right _ (by positivity))
      (hausdorffEDist_ne_top_of_nonempty (isPyramid_principalPyramid _).nonempty
        (isPyramid_principalPyramid Y).nonempty)
  have hchoose_a : ∀ k : ℕ, ∃ a ∈ principalPyramid (X (s₁ k)), dist (⟦Y⟧ : MMClass.{u}) a <
      hausdorffBoxDist (principalPyramid (X (s₁ k))) (principalPyramid Y) + 1 / ((k : ℝ) + 1) :=
    fun k ↦ by
      have hlt : hausdorffBoxDist (principalPyramid Y) (principalPyramid (X (s₁ k))) <
          hausdorffBoxDist (principalPyramid (X (s₁ k))) (principalPyramid Y) +
            1 / ((k : ℝ) + 1) := by
        rw [hausdorffBoxDist_symm]; exact lt_add_of_pos_right _ (by positivity)
      exact Metric.exists_dist_lt_of_hausdorffDist_lt (self_mem_principalPyramid Y) hlt
        (hausdorffEDist_ne_top_of_nonempty (isPyramid_principalPyramid Y).nonempty
          (isPyramid_principalPyramid _).nonempty)
  choose b hb_mem hb_dist using hchoose_b
  choose a ha_mem ha_dist using hchoose_a
  obtain ⟨b_star, hb_star_mem, s₂, hs₂_mono, hb_conv⟩ :=
    (isCompact_principalPyramid Y).isSeqCompact hb_mem
  have hrhs_lim : Tendsto (fun k : ℕ ↦
      hausdorffBoxDist (principalPyramid (X (s₁ k))) (principalPyramid Y) + 1 / ((k : ℝ) + 1))
      atTop (𝓝 0) := by
    simpa using hsub_lim.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hX_to_b : Tendsto (fun m ↦ (⟦X (s₁ (s₂ m))⟧ : MMClass.{u})) atTop (𝓝 b_star) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hd1 : Tendsto (fun m ↦ dist (⟦X (s₁ (s₂ m))⟧ : MMClass.{u}) (b (s₂ m))) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ (hb_dist (s₂ m)).le)
        (hrhs_lim.comp hs₂_mono.tendsto_atTop)
    have hd2 : Tendsto (fun m ↦ dist (b (s₂ m)) b_star) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hb_conv
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ dist_triangle _ (b (s₂ m)) _)
      (by simpa using hd1.add hd2)
  have ha_to_Y : Tendsto (fun m ↦ a (s₂ m)) atTop (𝓝 (⟦Y⟧ : MMClass.{u})) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun m ↦ by rw [dist_comm]; exact (ha_dist (s₂ m)).le)
      (hrhs_lim.comp hs₂_mono.tendsto_atTop)
  induction b_star using Quotient.ind with | _ B_star =>
  have hY_le_B : (⟦Y⟧ : MMClass.{u}) ≤ ⟦B_star⟧ := by
    rw [MMClass.mk_le_mk]
    have hdom_m : ∀ m, LipschitzDominates (Quotient.out (a (s₂ m))) (X (s₁ (s₂ m))) := fun m ↦ by
      have hm := ha_mem (s₂ m)
      rwa [← Quotient.out_eq (a (s₂ m)), mem_principalPyramid_iff, MMClass.mk_le_mk] at hm
    have hboxA : Tendsto (fun m ↦ boxDist (Quotient.out (a (s₂ m))) Y) atTop (𝓝 0) :=
      (tendsto_iff_dist_tendsto_zero.mp ha_to_Y).congr fun m ↦ by
        conv_lhs => rw [← Quotient.out_eq (a (s₂ m))]
        exact MMClass.dist_mk _ _
    have hboxB : Tendsto (fun m ↦ boxDist (X (s₁ (s₂ m))) B_star) atTop (𝓝 0) :=
      (tendsto_iff_dist_tendsto_zero.mp hX_to_b).congr fun _ ↦ MMClass.dist_mk _ _
    exact lipschitzDominates_of_tendsto_boxDist hdom_m hboxA hboxB
  have hB_eq_Y : (⟦B_star⟧ : MMClass.{u}) = ⟦Y⟧ := le_antisymm (Set.mem_Iic.mp hb_star_mem) hY_le_B
  rw [hB_eq_Y] at hX_to_b
  have hd0 : Tendsto (fun m ↦ boxDist (X (s₁ (s₂ m))) Y) atTop (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.mp hX_to_b).congr fun _ ↦ MMClass.dist_mk _ _
  obtain ⟨m, hm⟩ := (hd0.eventually (Metric.ball_mem_nhds 0 hε₀_pos)).exists
  have hm' : dist (boxDist (X (s₁ (s₂ m))) Y) 0 < ε₀ := Metric.mem_ball.mp hm
  have hge' : ε₀ ≤ dist (boxDist (X (s₁ (s₂ m))) Y) 0 := hs₁_ge (s₂ m)
  exact (not_lt.mpr hge') hm'

/-- **Control of `observableDist` by Hausdorff box distance of principal pyramids** (sequential
form): if `hausdorffBoxDist (principalPyramid (X n)) (principalPyramid Y) → 0`, then
`observableDist (X n) Y → 0`. -/
theorem tendsto_observableDist_of_tendsto_hausdorffBoxDist_principalPyramid
    {X : ℕ → MetricMeasureSpace.{u}} {Y : MetricMeasureSpace.{u}}
    (h : Tendsto (fun n ↦ hausdorffBoxDist (principalPyramid (X n)) (principalPyramid Y))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ observableDist (X n) Y) atTop (𝓝 0) :=
  squeeze_zero (fun n ↦ observableDist_nonneg (X n) Y)
    (fun n ↦ observableDist_le_boxDist (X n) Y)
    (tendsto_boxDist_of_tendsto_hausdorffBoxDist_principalPyramid h)

/-- **Uniform `ε`-`δ` control of `observableDist` by `hausdorffBoxDist` of principal pyramids**
around any target mm-space `Y`. -/
theorem exists_delta_observableDist_lt_of_hausdorffBoxDist_principalPyramid_lt
    (Y : MetricMeasureSpace.{u}) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : MetricMeasureSpace.{u},
      hausdorffBoxDist (principalPyramid X) (principalPyramid Y) < δ → observableDist X Y < ε := by
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ X : MetricMeasureSpace.{u},
      hausdorffBoxDist (principalPyramid X) (principalPyramid Y) < 1 / ((n : ℝ) + 1) ∧
      ε ≤ observableDist X Y := fun n ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity)
  choose X hX_lt hX_ge using hex
  have hH_lim : Tendsto (fun n ↦ hausdorffBoxDist (principalPyramid (X n)) (principalPyramid Y))
      atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ hausdorffBoxDist_nonneg _ _) (fun n ↦ (hX_lt n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hobs_lim := tendsto_observableDist_of_tendsto_hausdorffBoxDist_principalPyramid hH_lim
  obtain ⟨n, hn⟩ := (hobs_lim.eventually (gt_mem_nhds hε)).exists
  exact (not_lt.mpr (hX_ge n)) hn

/-! ### 4. Weak-Topology Embedding and Precompactness on Bounded-Profile Sets -/

/-- Gromov's **distance-matrix law map** sending an isomorphism class `⟦X⟧ ∈ MMClass.{u}` to its
full tower `(k ↦ distanceMatrixLaw k X)` of `k`-point distance-matrix probability laws in the
product weak topology. -/
def weakLawMap : MMClass.{u} → ∀ k : ℕ, ProbabilityMeasure (Matrix (Fin k) (Fin k) ℝ) :=
  Quotient.lift (fun X k ↦ ⟨distanceMatrixLaw k X, inferInstance⟩) fun _ _ h ↦
    funext fun k ↦ Subtype.ext (h.distanceMatrixLaw_eq k)

@[simp]
theorem weakLawMap_mk_toMeasure (X : MetricMeasureSpace.{u}) (k : ℕ) :
    (weakLawMap (⟦X⟧ : MMClass.{u}) k).toMeasure = distanceMatrixLaw k X := rfl

/-- By Gromov's Reconstruction Theorem, `weakLawMap` is injective on `MMClass.{u}`. -/
theorem weakLawMap_injective : Function.Injective weakLawMap.{u} :=
  Quotient.ind₂ fun _ _ h ↦ Quotient.sound <|
    isMMIsomorphic_of_forall_distanceMatrixLaw_eq fun k ↦
      congrArg ProbabilityMeasure.toMeasure (congrFun h k)

/-- `weakLawMap` is continuous from `(MMClass.{u}, boxDist)` to the product of weak topologies. -/
theorem continuous_weakLawMap : Continuous weakLawMap.{u} := by
  refine continuous_pi fun k ↦ ?_
  let pTable : MMClass.{u} → ProbabilityMeasure (Fin k → Fin k → ℝ) :=
    Quotient.lift (fun X ↦ ⟨distanceTableLaw k X, inferInstance⟩) fun _ _ h ↦
      Subtype.ext ((distanceTableLaw_eq_iff k).mpr (h.distanceMatrixLaw_eq k))
  have hpLP_cont : Continuous (fun a : MMClass.{u} ↦ LevyProkhorov.ofMeasure (pTable a)) := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨max 1 (k : ℝ), by positivity⟩) ?_).continuous
    exact Quotient.ind₂ fun X Y ↦ by
      rw [LevyProkhorov.dist_probabilityMeasure_def, MMClass.dist_mk]
      exact levyProkhorovDist_distanceTableLaw_le k X Y
  have hp_cont : Continuous pTable :=
    LevyProkhorov.continuous_toMeasure_probabilityMeasure.comp hpLP_cont
  let toMat : (Fin k → Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ := Matrix.of
  have htoMat_cont : Continuous toMat := continuous_id
  have htoMat_meas : Measurable toMat := (Matrix.ofMeasurableEquiv (Fin k) (Fin k) ℝ).measurable
  have hmap_cont : Continuous (fun a : MMClass.{u} ↦ (pTable a).map toMat) :=
    (ProbabilityMeasure.continuous_map_of_measurable htoMat_cont htoMat_meas).comp hp_cont
  refine hmap_cont.congr (Quotient.ind fun X ↦ Subtype.ext ?_)
  change (distanceTableLaw k X).map toMat = distanceMatrixLaw k X
  rw [distanceTableLaw_def, Measure.map_map htoMat_meas
    (Matrix.ofMeasurableEquiv (Fin k) (Fin k) ℝ).symm.measurable]
  have hid : toMat ∘ (Matrix.ofMeasurableEquiv (Fin k) (Fin k) ℝ).symm = id := by
    ext M i j; rfl
  rw [hid, Measure.map_id]

/-- A set `S ⊆ MMClass.{u}` has **uniformly tight diameter profile** if for every `ε > 0`, there
exists `D ≥ 0` such that every representative `X` with `⟦X⟧ ∈ S` admits a measurable subset `A ⊆ X`
of metric diameter at most `D` and complement mass `X.measure Aᶜ ≤ ENNReal.ofReal ε`. -/
def IsUniformDiamTightSet (S : Set MMClass.{u}) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 ≤ D ∧ ∀ X : MetricMeasureSpace.{u}, ⟦X⟧ ∈ S →
    ∃ A : Set X, MeasurableSet A ∧ X.measure Aᶜ ≤ ENNReal.ofReal ε ∧
      ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D

/-- **Weak-topology precompactness on uniformly tight diameter-profile sets**: if
`S ⊆ MMClass.{u}` satisfies `IsUniformDiamTightSet S`, then the closure of `weakLawMap '' S` in the
product weak topology `∀ k, ProbabilityMeasure (Matrix (Fin k) (Fin k) ℝ)` is compact. -/
theorem isCompact_closure_image_weakLawMap {S : Set MMClass.{u}} (hS : IsUniformDiamTightSet S) :
    IsCompact (closure (weakLawMap '' S)) := by
  have hcoord_comp : ∀ k : ℕ, IsCompact (closure ((fun a ↦ weakLawMap a k) '' S)) := fun k ↦ by
    refine isCompact_closure_of_isTightMeasureSet ?_
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro η hη
    set δ : ℝ := (min η 1).toReal / ((k : ℝ) + 1)
    have hmin_pos : 0 < (min η 1).toReal :=
      ENNReal.toReal_pos (lt_min hη zero_lt_one).ne'
        (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
    have hδ_pos : 0 < δ := div_pos hmin_pos (by positivity)
    obtain ⟨D, hD_nn, hD⟩ := hS δ hδ_pos
    let K : Set (Matrix (Fin k) (Fin k) ℝ) := (Set.Icc (0 : ℝ) D).matrix
    have hK_comp : IsCompact K := IsCompact.matrix isCompact_Icc
    refine ⟨K, hK_comp, ?_⟩
    rintro _ ⟨_, ⟨a, haS, rfl⟩, rfl⟩
    induction a using Quotient.ind with | _ X =>
    obtain ⟨A, hA_meas, hA_compl, hA_diam⟩ := hD X haS
    change (distanceMatrixLaw k X) Kᶜ ≤ η
    rw [distanceMatrixLaw_def,
      Measure.map_apply (measurable_distanceMatrix k) hK_comp.isClosed.measurableSet.compl]
    have hsub : distanceMatrix k ⁻¹' Kᶜ ⊆ ⋃ i : Fin k, (fun x : Fin k → X ↦ x i) ⁻¹' Aᶜ := by
      intro x hx
      by_contra hall
      simp only [mem_iUnion, mem_preimage, mem_compl_iff, not_exists, not_not] at hall
      exact hx fun i j ↦ ⟨dist_nonneg, hA_diam (x i) (hall i) (x j) (hall j)⟩
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    have hev : ∀ i : Fin k,
        (sampleMeasureFin k X) ((fun x : Fin k → X ↦ x i) ⁻¹' Aᶜ) ≤ ENNReal.ofReal δ := fun i ↦ by
      rw [sampleMeasureFin_def,
        (MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ X.measure) i).measure_preimage
          hA_meas.compl.nullMeasurableSet]
      exact hA_compl
    refine (Finset.sum_le_sum fun i _ ↦ hev i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    have hkδ : (k : ℝ) * δ ≤ (min η 1).toReal := by
      dsimp only [δ]
      rw [← mul_div_assoc, mul_comm (k : ℝ), mul_div_assoc]
      exact mul_le_of_le_one_right hmin_pos.le
        ((div_le_one (by positivity)).mpr (by linarith))
    refine (ENNReal.ofReal_le_ofReal hkδ).trans ?_
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
    exact min_le_left _ _
  have hpi_comp := isCompact_pi_infinite hcoord_comp
  have hpi_closed : IsClosed {x : ∀ k : ℕ, ProbabilityMeasure (Matrix (Fin k) (Fin k) ℝ) |
      ∀ k, x k ∈ closure ((fun a ↦ weakLawMap a k) '' S)} := by
    have heq : {x : ∀ k : ℕ, ProbabilityMeasure (Matrix (Fin k) (Fin k) ℝ) |
        ∀ k, x k ∈ closure ((fun a ↦ weakLawMap a k) '' S)} =
        ⋂ k : ℕ, (fun x : ∀ j : ℕ, ProbabilityMeasure (Matrix (Fin j) (Fin j) ℝ) ↦ x k) ⁻¹'
          closure ((fun a ↦ weakLawMap a k) '' S) := by ext x; simp
    rw [heq]
    exact isClosed_iInter fun k ↦ isClosed_closure.preimage (continuous_apply k)
  refine hpi_comp.of_isClosed_subset isClosed_closure (closure_minimal ?_ hpi_closed)
  rintro _ ⟨a, haS, rfl⟩ k
  exact subset_closure ⟨a, haS, rfl⟩

/-- Gromov's **uniformly covering-bounded profile** (`Prof(ε)` criterion) on `S ⊆ MMClass.{u}`:
for every `ε > 0`, there exist `N : ℕ` and `D ≥ 0` such that every representative `X` with
`⟦X⟧ ∈ S` admits `N + 1` centers `c : Fin (N + 1) → X` with mutual distances at most `D` whose
open `ε`-balls cover `X` up to complement mass `≤ ε`. -/
def IsUniformCoverBoundedSet (S : Set MMClass.{u}) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ X : MetricMeasureSpace.{u}, ⟦X⟧ ∈ S →
    ∃ c : Fin (N + 1) → X, (∀ i j, dist (c i) (c j) ≤ D) ∧
      X.measure (⋃ i : Fin (N + 1), Metric.ball (c i) ε)ᶜ ≤ ENNReal.ofReal ε

/-- Every uniformly covering-bounded set has uniformly tight diameter profile. -/
theorem IsUniformCoverBoundedSet.isUniformDiamTightSet {S : Set MMClass.{u}}
    (hS : IsUniformCoverBoundedSet S) : IsUniformDiamTightSet S := fun ε hε ↦ by
  obtain ⟨N, D, hD_nn, hcov⟩ := hS ε hε
  refine ⟨D + 2 * ε, by positivity, fun X hX ↦ ?_⟩
  obtain ⟨c, hc_diam, hc_mass⟩ := hcov X hX
  refine ⟨⋃ i : Fin (N + 1), Metric.ball (c i) ε,
    (isOpen_iUnion fun _ ↦ Metric.isOpen_ball).measurableSet, hc_mass, fun x hx y hy ↦ ?_⟩
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  obtain ⟨j, hyj⟩ := mem_iUnion.mp hy
  have h1 : dist x (c i) < ε := Metric.mem_ball.mp hxi
  have h2 : dist y (c j) < ε := Metric.mem_ball.mp hyj
  have h3 := hc_diam i j
  have htri := dist_triangle4 x (c i) (c j) y
  rw [dist_comm (c j) y] at htri
  linarith

private def selectCenterIndex {α : Type u} [MetricSpace α] {M : ℕ} (c : Fin (M + 1) → α)
    (ε : ℝ) : ℕ → α → Fin (M + 1)
  | 0 => fun _ ↦ 0
  | k + 1 => fun x ↦
      if hk : k < M + 1 then
        by classical exact
          if x ∈ Metric.ball (c ⟨k, hk⟩) ε then ⟨k, hk⟩ else selectCenterIndex c ε k x
      else selectCenterIndex c ε k x

private theorem measurable_selectCenterIndex {α : Type u} [MetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {M : ℕ} (c : Fin (M + 1) → α) (ε : ℝ) :
    ∀ k : ℕ, Measurable (selectCenterIndex c ε k)
  | 0 => measurable_const
  | k + 1 => by
      classical
      dsimp only [selectCenterIndex]
      by_cases hk : k < M + 1
      · simp only [hk, ↓reduceDIte]
        exact measurable_const.ite Metric.isOpen_ball.measurableSet
          (measurable_selectCenterIndex c ε k)
      · simp only [hk, ↓reduceDIte]
        exact measurable_selectCenterIndex c ε k

private theorem mem_ball_selectCenterIndex {α : Type u} [MetricSpace α] {M : ℕ}
    (c : Fin (M + 1) → α) (ε : ℝ) :
    ∀ (k : ℕ) (x : α), (∃ j : Fin (M + 1), j.1 < k ∧ x ∈ Metric.ball (c j) ε) →
      x ∈ Metric.ball (c (selectCenterIndex c ε k x)) ε
  | 0, _, ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j.1)
  | k + 1, x, ⟨j, hj_lt, hj_ball⟩ => by
      classical
      dsimp only [selectCenterIndex]
      by_cases hk : k < M + 1
      · simp only [hk, ↓reduceDIte]
        by_cases hball : x ∈ Metric.ball (c ⟨k, hk⟩) ε
        · simp only [hball, ↓reduceIte]
        · simp only [hball, ↓reduceIte]
          refine mem_ball_selectCenterIndex c ε k x ⟨j, ?_, hj_ball⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj_lt with hlt | heq
          · exact hlt
          · have hj_eq : j = ⟨k, hk⟩ := Fin.ext heq
            exact absurd (hj_eq ▸ hj_ball) hball
      · simp only [hk, ↓reduceDIte]
        exact mem_ball_selectCenterIndex c ε k x ⟨j, j.2.trans_le (Nat.not_lt.mp hk), hj_ball⟩

/-- **Gromov's `□_1`-Precompactness Theorem**: every uniformly covering-bounded subset
`S ⊆ MMClass.{u}` is totally bounded in `(MMClass.{u}, boxDist)`. -/
theorem totallyBounded_of_isUniformCoverBoundedSet {S : Set MMClass.{u}}
    (hS : IsUniformCoverBoundedSet S) : TotallyBounded S := by
  rw [Metric.totallyBounded_iff]
  intro r hr
  set ε : ℝ := r / 8 with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨N, D, hD_nn, hcov⟩ := hS ε hε
  let Q₀ := Fin (N + 1) → Set.Icc (0 : ℝ) D
  have : CompactSpace (Set.Icc (0 : ℝ) D) := isCompact_iff_compactSpace.mp isCompact_Icc
  let Q : Type u := ULift.{u} Q₀
  have : CompactSpace Q := isCompact_univ_iff.mp <| by
    rw [show (Set.univ : Set Q) = Set.range (ULift.up : Q₀ → Q) by ext ⟨x⟩; simp]
    have hupQ : Isometry (ULift.up : Q₀ → Q) := Isometry.of_dist_eq fun _ _ ↦ rfl
    exact isCompact_range hupQ.continuous
  have : TopologicalSpace.SeparableSpace Q := separableSpace_ulift
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  have hcomp_LP : IsCompact (Set.univ : Set (LevyProkhorov (ProbabilityMeasure Q))) := by
    rw [← (LevyProkhorov.probabilityMeasureHomeomorph (Ω := Q)).range_coe]
    exact isCompact_range (LevyProkhorov.probabilityMeasureHomeomorph (Ω := Q)).continuous
  obtain ⟨F_LP, hF_fin, hF_cov⟩ :=
    Metric.totallyBounded_iff.mp hcomp_LP.totallyBounded (ε / 2) (half_pos hε)
  let toMM : LevyProkhorov (ProbabilityMeasure Q) → MMClass.{u} := fun q ↦
    ⟦MetricMeasureSpace.ofProbabilityMeasure (LevyProkhorov.toMeasure q).toMeasure⟧
  refine ⟨toMM '' F_LP, hF_fin.image toMM, fun a haS ↦ ?_⟩
  induction a using Quotient.ind with | _ X =>
  obtain ⟨c, hc_diam, hc_mass⟩ := hcov X haS
  let qMap : Fin (N + 1) → Q := fun i ↦
    ULift.up fun j : Fin (N + 1) ↦ ⟨dist (c i) (c j), dist_nonneg, hc_diam i j⟩
  have hqMap_dist : ∀ i₁ i₂ : Fin (N + 1), dist (qMap i₁) (qMap i₂) = dist (c i₁) (c i₂) :=
    fun i₁ i₂ ↦ by
      refine le_antisymm ?_ ?_
      · refine (dist_pi_le_iff dist_nonneg).mpr fun j ↦ ?_
        rw [Subtype.dist_eq, Real.dist_eq]
        exact abs_dist_sub_le (c i₁) (c i₂) (c j)
      · have hle : dist ((qMap i₁).down i₂) ((qMap i₂).down i₂) ≤ dist (qMap i₁) (qMap i₂) :=
          dist_le_pi_dist (qMap i₁).down (qMap i₂).down i₂
        have heq : dist ((qMap i₁).down i₂) ((qMap i₂).down i₂) = dist (c i₁) (c i₂) := by
          change |dist (c i₁) (c i₂) - dist (c i₂) (c i₂)| = dist (c i₁) (c i₂)
          rw [dist_self, sub_zero, abs_of_nonneg dist_nonneg]
        exact heq ▸ hle
  let sel : X → Fin (N + 1) := selectCenterIndex c ε (N + 1)
  have hsel_meas : Measurable sel := measurable_selectCenterIndex c ε (N + 1)
  let Φ : X → Q := qMap ∘ sel
  have hΦ_meas : Measurable Φ := Measurable.of_discrete.comp hsel_meas
  have : IsProbabilityMeasure (X.measure.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).mpr inferInstance
  let P_X : ProbabilityMeasure Q := ⟨X.measure.map Φ, inferInstance⟩
  let M_P : MetricMeasureSpace.{u} := MetricMeasureSpace.ofProbabilityMeasure P_X.toMeasure
  obtain ⟨q₀, hq₀F, hq₀_ball⟩ :=
    Set.mem_iUnion₂.mp (hF_cov (mem_univ (LevyProkhorov.ofMeasure P_X)))
  let M_Q : MetricMeasureSpace.{u} :=
    MetricMeasureSpace.ofProbabilityMeasure (LevyProkhorov.toMeasure q₀).toMeasure
  have hbox_PQ : boxDist M_P M_Q < ε := by
    have hLP : levyProkhorovDist P_X.toMeasure (LevyProkhorov.toMeasure q₀).toMeasure < ε / 2 := by
      simpa only [Metric.mem_ball, LevyProkhorov.dist_probabilityMeasure_def] using hq₀_ball
    linarith [boxDist_ofProbabilityMeasure_le_two_mul_levyProkhorovDist
      P_X.toMeasure (LevyProkhorov.toMeasure q₀).toMeasure]
  have hbox_XP : boxDist X M_P ≤ 2 * ε := by
    obtain ⟨φ⟩ := exists_parameterization X
    let ψ_fn : ParamDomain → M_P := Φ ∘ φ
    have hΦ_mp : MeasurePreserving (Φ : X → M_P) X.measure M_P.measure := ⟨hΦ_meas, rfl⟩
    have hψ_mp : MeasurePreserving ψ_fn paramMeasure M_P.measure :=
      hΦ_mp.comp φ.measurePreserving_coe
    let U : Set X := ⋃ i : Fin (N + 1), Metric.ball (c i) ε
    have hU_meas : MeasurableSet U := (isOpen_iUnion fun _ ↦ Metric.isOpen_ball).measurableSet
    let I₀ : Set ParamDomain := φ ⁻¹' U
    have hI₀_compl : paramMeasure I₀ᶜ ≤ ENNReal.ofReal (1 * (2 * ε)) := by
      rw [one_mul, ← preimage_compl,
        φ.measurePreserving_coe.measure_preimage hU_meas.compl.nullMeasurableSet]
      exact hc_mass.trans (ENNReal.ofReal_le_ofReal (by linarith))
    refine boxDistWeighted_le_of_mem ⟨by positivity, φ, ⟨ψ_fn, hψ_mp⟩, I₀,
      φ.measurable hU_meas, hI₀_compl, fun s hs t ht ↦ ?_⟩
    obtain ⟨js, hjs⟩ := mem_iUnion.mp hs
    obtain ⟨jt, hjt⟩ := mem_iUnion.mp ht
    have hds : dist (φ s) (c (sel (φ s))) < ε :=
      Metric.mem_ball.mp (mem_ball_selectCenterIndex c ε (N + 1) (φ s) ⟨js, js.2, hjs⟩)
    have hdt : dist (φ t) (c (sel (φ t))) < ε :=
      Metric.mem_ball.mp (mem_ball_selectCenterIndex c ε (N + 1) (φ t) ⟨jt, jt.2, hjt⟩)
    have hdψ : dist (ψ_fn s) (ψ_fn t) = dist (c (sel (φ s))) (c (sel (φ t))) :=
      hqMap_dist (sel (φ s)) (sel (φ t))
    change |dist (φ s) (φ t) - dist (ψ_fn s) (ψ_fn t)| ≤ 2 * ε
    rw [hdψ]
    have ht1 := dist_triangle4 (φ s) (c (sel (φ s))) (c (sel (φ t))) (φ t)
    have ht2 := dist_triangle4 (c (sel (φ s))) (φ s) (φ t) (c (sel (φ t)))
    rw [dist_comm (c (sel (φ t))) (φ t)] at ht1
    rw [dist_comm (c (sel (φ s))) (φ s)] at ht2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  refine Set.mem_iUnion₂.mpr ⟨toMM q₀, ⟨q₀, hq₀F, rfl⟩, ?_⟩
  rw [Metric.mem_ball]
  have htri : boxDist X M_Q ≤ boxDist X M_P + boxDist M_P M_Q := boxDist_triangle X M_P M_Q
  change boxDist X M_Q < r
  linarith [hε_def]

/-- Non-vacuity witness: every principal pyramid `principalPyramid Y` satisfies Gromov's uniformly
covering-bounded profile condition `IsUniformCoverBoundedSet`. -/
theorem isUniformCoverBoundedSet_principalPyramid (Y : MetricMeasureSpace.{u}) :
    IsUniformCoverBoundedSet (principalPyramid Y) := fun ε hε ↦ by
  classical
  have : Nonempty Y.support := Y.instNonemptySupport
  obtain ⟨y₀⟩ := Y.instNonemptySupport
  have htight : IsTightMeasureSet ({Y.supportMeasure} : Set (Measure Y.support)) :=
    isTightMeasureSet_singleton_of_innerRegular
  obtain ⟨K₀, hK₀_comp, hK₀_compl⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
      (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  let K : Set Y.support := insert y₀ K₀
  have hK_comp : IsCompact K := hK₀_comp.insert y₀
  obtain ⟨F, hF_fin, hF_cov⟩ := Metric.totallyBounded_iff.mp hK_comp.totallyBounded ε hε
  let F' : Finset Y.support := insert y₀ hF_fin.toFinset
  have hF'_ne : F'.Nonempty := Finset.insert_nonempty y₀ _
  set N : ℕ := F'.card - 1
  have hcard : F'.card = N + 1 := (Nat.sub_add_cancel (Finset.Nonempty.card_pos hF'_ne)).symm
  let eF : Fin (N + 1) ≃ F' := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let y : Fin (N + 1) → Y.support := fun i ↦ (eF i).1
  let pairs : Finset (Fin (N + 1) × Fin (N + 1)) := Finset.univ
  have hpairs_ne : pairs.Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  let D : ℝ := max 0 (pairs.sup' hpairs_ne fun p ↦ dist (y p.1) (y p.2))
  refine ⟨N, D, le_max_left 0 _, fun X hX ↦ ?_⟩
  obtain ⟨f, hf_lip, hf_mp⟩ := hX
  let c : Fin (N + 1) → X := fun i ↦ (f (y i)).1
  refine ⟨c, fun i j ↦ ?_, ?_⟩
  · have h1 : dist (c i) (c j) ≤ dist (y i) (y j) := by
      simpa [c, Subtype.dist_eq] using hf_lip.dist_le_mul (y i) (y j)
    refine h1.trans
      ((Finset.le_sup' (f := fun p : Fin (N + 1) × Fin (N + 1) ↦ dist (y p.1) (y p.2))
        (Finset.mem_univ (i, j))).trans (le_max_right 0 _))
  · have hval_mp : MeasurePreserving ((Subtype.val : X.support → X) ∘ f)
        Y.supportMeasure X.measure :=
      (⟨measurable_subtype_coe, X.map_supportMeasure⟩ :
        MeasurePreserving (Subtype.val : X.support → X) X.supportMeasure X.measure).comp hf_mp
    let U : Set X := ⋃ i : Fin (N + 1), Metric.ball (c i) ε
    have hU_meas : MeasurableSet U := (isOpen_iUnion fun _ ↦ Metric.isOpen_ball).measurableSet
    rw [← hval_mp.measure_preimage hU_meas.compl.nullMeasurableSet]
    have hsub : ((Subtype.val : X.support → X) ∘ f) ⁻¹' Uᶜ ⊆ K₀ᶜ := by
      intro z hz hzK₀
      have hzK : z ∈ K := Set.mem_insert_of_mem y₀ hzK₀
      obtain ⟨w, hwF, hzw⟩ := Set.mem_iUnion₂.mp (hF_cov hzK)
      have hwF' : w ∈ F' := Finset.mem_insert_of_mem (hF_fin.mem_toFinset.mpr hwF)
      let i : Fin (N + 1) := eF.symm ⟨w, hwF'⟩
      have hyi : y i = w := congrArg Subtype.val (eF.apply_symm_apply ⟨w, hwF'⟩)
      refine hz (mem_iUnion.mpr ⟨i, Metric.mem_ball.mpr ?_⟩)
      have hlip : dist ((f z).1) (c i) ≤ dist z (y i) := by
        simpa [c, Subtype.dist_eq] using hf_lip.dist_le_mul z (y i)
      exact hlip.trans_lt (hyi.symm ▸ Metric.mem_ball.mp hzw)
    exact (measure_mono hsub).trans (hK₀_compl _ rfl)

end GromovMM

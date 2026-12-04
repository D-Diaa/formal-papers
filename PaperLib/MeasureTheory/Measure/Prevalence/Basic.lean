module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Probability.ProductMeasure

/-!
# Christensen–Hunt–Sauer–Yorke Shyness and Prevalence in Normed and Banach Spaces

This module develops the general measure-theoretic foundations of *shy* (Haar-null) and *prevalent*
sets in topological groups, real normed spaces, and real Banach spaces, following Christensen (1972)
and Hunt, Sauer, and Yorke (1992).

On an infinite-dimensional Banach space no nonzero $\sigma$-finite translation-invariant Borel
measure exists. Shyness replaces global Haar measure zero by the existence of a Borel superset `B`
and a compactly concentrated finite nonzero Borel transverse measure `μ` vanishing on every
translate `(v + ·) '' B`, while prevalence is shyness of the complement.

## Main definitions

- `PaperLib.MeasureTheory.IsCompactTransverseMeasure`: compactly concentrated finite nonzero
  transverse measures.
- `PaperLib.MeasureTheory.WitnessesShyness`: transverse measures vanishing on all translates of a
  set.
- `PaperLib.MeasureTheory.IsShy`: shy (Haar-null) subsets via Borel supersets admitting a transverse
  witness.
- `PaperLib.MeasureTheory.IsPrevalent`: prevalent subsets (shy complement).
- `PaperLib.MeasureTheory.IsPrevalentIn`: relative prevalence inside an ambient set.

## Main results

- `PaperLib.MeasureTheory.isCompactTransverseMeasure_iff`,
  `PaperLib.MeasureTheory.witnessesShyness_iff`, `PaperLib.MeasureTheory.isShy_iff`,
  `PaperLib.MeasureTheory.isPrevalent_iff`, `PaperLib.MeasureTheory.isPrevalentIn_iff`:
  definitional equivalences for transverse measures, shyness, and prevalence.
- `PaperLib.MeasureTheory.isCompactTransverseMeasure_iff_measure_univ`,
  `PaperLib.MeasureTheory.isProbabilityMeasure_inv_smul_restrict`,
  `PaperLib.MeasureTheory.witnessesShyness_inv_smul_restrict_iff`,
  `PaperLib.MeasureTheory.not_isCompactTransverseMeasure_count_restrict_Icc`: finiteness
  characterization, probability normalization on compact supports, and necessity of finiteness on
  `[0, 1]`.
- `PaperLib.MeasureTheory.witnessesShyness_iff_preimage_add_left`,
  `PaperLib.MeasureTheory.witnessesShyness_iff_preimage_add_right`,
  `PaperLib.MeasureTheory.isShy_iff_of_measurableSet`,
  `PaperLib.MeasureTheory.isShy_measurableSet_iff_exists_prob_closedBall`: preimage
  characterizations, Borel self-witnessing, and small-radius closed-ball probability measure
  normalization.
- `PaperLib.MeasureTheory.isShy_empty`, `PaperLib.MeasureTheory.IsShy.mono`,
  `PaperLib.MeasureTheory.IsPrevalent.mono`, `PaperLib.MeasureTheory.IsPrevalentIn.mono`,
  `PaperLib.MeasureTheory.IsPrevalentIn.anti_right`,
  `PaperLib.MeasureTheory.IsPrevalent.isPrevalentIn`, `PaperLib.MeasureTheory.isPrevalent_univ`:
  empty/universal sets and heredity.
- `PaperLib.MeasureTheory.isShy_image_add_left_iff`,
  `PaperLib.MeasureTheory.isShy_preimage_add_left_iff`, `PaperLib.MeasureTheory.isShy_neg_iff`,
  `PaperLib.MeasureTheory.isShy_image_continuousLinearEquiv_iff`: translation, negation, and
  continuous linear equivalence invariance.
- `PaperLib.MeasureTheory.not_isShy_of_isOpen`, `PaperLib.MeasureTheory.not_isShy_univ`,
  `PaperLib.MeasureTheory.IsPrevalent.nonempty_inter_of_isOpen`,
  `PaperLib.MeasureTheory.IsPrevalent.dense`,
  `PaperLib.MeasureTheory.IsPrevalentIn.subset_closure_inter_of_isOpen`,
  `PaperLib.MeasureTheory.IsPrevalentIn.nonempty_inter_of_isOpen`: topological non-degeneracy and
  density.
- `PaperLib.MeasureTheory.isShy_of_proper_measurable_submodule`,
  `PaperLib.MeasureTheory.isShy_submodule_of_isClosed_of_ne_top`,
  `PaperLib.MeasureTheory.isShy_singleton`: shyness of proper Borel/closed subspaces and singletons.
- `PaperLib.MeasureTheory.IsShy.iUnion`, `PaperLib.MeasureTheory.isShy_biUnion_of_countable`,
  `PaperLib.MeasureTheory.IsShy.union`, `PaperLib.MeasureTheory.IsPrevalent.iInter`,
  `PaperLib.MeasureTheory.IsPrevalent.inter`, `PaperLib.MeasureTheory.IsPrevalentIn.iInter`,
  `PaperLib.MeasureTheory.IsPrevalentIn.inter`: the Hunt–Sauer–Yorke countable-union and
  countable-intersection theorems on complete normed groups and Banach spaces.
- `PaperLib.MeasureTheory.isShy_lp_eval_zero`, `PaperLib.MeasureTheory.isShy_lp_eventually_eq_zero`,
  `PaperLib.MeasureTheory.isPrevalent_lp_not_eventually_eq_zero`,
  `PaperLib.MeasureTheory.dense_lp_not_eventually_eq_zero`: infinite-dimensional examples on
  `lp (fun _ : ℕ ↦ ℝ) 2`.

## References

- J. P. R. Christensen, *On sets of Haar measure zero in abelian Polish groups*, Israel J. Math.
  13 (1972), 255–260, DOI `10.1007/bf02762799`.
- B. R. Hunt, T. Sauer, J. A. Yorke, *Prevalence: a translation-invariant "almost every" on
  infinite-dimensional spaces*, Bull. Amer. Math. Soc. 27 (1992), 217–238,
  DOI `10.1090/s0273-0979-1992-00328-2`.
- V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  DOI `10.1007/978-3-540-34514-5`.
- D. L. Cohn, *Measure Theory*, 2nd ed., Birkhäuser, Springer New York, 2013,
  DOI `10.1007/978-1-4614-6956-8`.
-/

public section

open Filter Set Topology MeasureTheory
open scoped ENNReal Pointwise

namespace PaperLib.MeasureTheory

/-! ### Section 1: Transverse Measures, Shy Sets, Prevalent Sets, and Finiteness -/

section Defs

/-- A measure `μ` on a topological measurable space `E` is a *compactly concentrated finite
transverse measure* if `μ` is finite, nonzero, and assigns measure zero to the complement of some
compact subset `K ⊆ E`. -/
def IsCompactTransverseMeasure {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (μ : Measure E) : Prop :=
  IsFiniteMeasure μ ∧ μ ≠ 0 ∧ ∃ K : Set E, IsCompact K ∧ μ Kᶜ = 0

/-- Characterization of `IsCompactTransverseMeasure μ` by finiteness, nonvanishing, and compact
concentration. -/
theorem isCompactTransverseMeasure_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} :
    IsCompactTransverseMeasure μ ↔
      IsFiniteMeasure μ ∧ μ ≠ 0 ∧ ∃ K : Set E, IsCompact K ∧ μ Kᶜ = 0 :=
  Iff.rfl

/-- A measure `μ` on an additive topological measurable space `E` *witnesses shyness* of `B ⊆ E` if
`μ` is a compactly concentrated finite transverse measure and `μ ((v + ·) '' B) = 0` for every
translate `v : E`. -/
def WitnessesShyness {E : Type*} [Add E] [TopologicalSpace E] [MeasurableSpace E]
    (μ : Measure E) (B : Set E) : Prop :=
  IsCompactTransverseMeasure μ ∧ ∀ v : E, μ ((v + ·) '' B) = 0

/-- Characterization of `WitnessesShyness μ B`. -/
theorem witnessesShyness_iff {E : Type*} [Add E] [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} {B : Set E} :
    WitnessesShyness μ B ↔ IsCompactTransverseMeasure μ ∧ ∀ v : E, μ ((v + ·) '' B) = 0 :=
  Iff.rfl

/-- A subset `W ⊆ E` is *shy* (Christensen Haar-null) if it is contained in a measurable set `B`
that admits a compactly concentrated finite transverse measure witnessing shyness of `B`. -/
def IsShy {E : Type*} [Add E] [TopologicalSpace E] [MeasurableSpace E] (W : Set E) : Prop :=
  ∃ B : Set E, MeasurableSet B ∧ W ⊆ B ∧ ∃ μ : Measure E, WitnessesShyness μ B

/-- Characterization of `IsShy W` via a measurable superset admitting a shyness witness. -/
theorem isShy_iff {E : Type*} [Add E] [TopologicalSpace E] [MeasurableSpace E] {W : Set E} :
    IsShy W ↔ ∃ B : Set E, MeasurableSet B ∧ W ⊆ B ∧ ∃ μ : Measure E, WitnessesShyness μ B :=
  Iff.rfl

/-- A subset `W ⊆ E` is *prevalent* if its complement `Wᶜ` is shy. -/
def IsPrevalent {E : Type*} [Add E] [TopologicalSpace E] [MeasurableSpace E] (W : Set E) : Prop :=
  IsShy Wᶜ

/-- Characterization of `IsPrevalent W` as shyness of `Wᶜ`. -/
theorem isPrevalent_iff {E : Type*} [Add E] [TopologicalSpace E] [MeasurableSpace E] {W : Set E} :
    IsPrevalent W ↔ IsShy Wᶜ :=
  Iff.rfl

/-- A subset `W ⊆ E` is *prevalent in* an ambient set `A ⊆ E` if the relative complement `A \ W`
is shy in `E`. -/
def IsPrevalentIn {E : Type*} [Add E] [TopologicalSpace E] [MeasurableSpace E]
    (W A : Set E) : Prop :=
  IsShy (A \ W)

/-- Characterization of `IsPrevalentIn W A` as shyness of `A \ W`. -/
theorem isPrevalentIn_iff {E : Type*} [Add E] [TopologicalSpace E] [MeasurableSpace E]
    {W A : Set E} :
    IsPrevalentIn W A ↔ IsShy (A \ W) :=
  Iff.rfl

end Defs

section Finiteness

/-- Characterization of `IsCompactTransverseMeasure μ` via `0 < μ Set.univ < ⊤` and compact
concentration. -/
theorem isCompactTransverseMeasure_iff_measure_univ {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] {μ : Measure E} :
    IsCompactTransverseMeasure μ ↔
      0 < μ Set.univ ∧ μ Set.univ < ⊤ ∧ ∃ K : Set E, IsCompact K ∧ μ Kᶜ = 0 := by
  rw [isCompactTransverseMeasure_iff]
  refine ⟨fun ⟨hfin, hne, hK⟩ ↦ ⟨?_, measure_lt_top μ Set.univ, hK⟩,
    fun ⟨hpos, hlt, hK⟩ ↦ ⟨⟨hlt⟩, ?_, hK⟩⟩
  · exact pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp hne)
  · exact mt Measure.measure_univ_eq_zero.mpr hpos.ne'

/-- Restricting any measure `ν` satisfying `0 < ν K < ⊤` on a subset `K` to `K` and normalizing by
`(ν K)⁻¹` produces a probability measure. -/
theorem isProbabilityMeasure_inv_smul_restrict {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {K : Set E} (hpos : 0 < ν K) (hlt : ν K < ⊤) :
    IsProbabilityMeasure ((ν K)⁻¹ • ν.restrict K) := by
  refine ⟨?_⟩
  rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hpos.ne' hlt.ne]

/-- Restricting a measure `ν` with `0 < ν K < ⊤` on a measurable compact set `K ⊆ E` to `K` and
dividing by `ν K` yields a compactly concentrated probability measure witnessing shyness of a set
`B` if and only if `ν.restrict K` vanishes on all translates of `B`. -/
theorem witnessesShyness_inv_smul_restrict_iff {E : Type*} [Add E] [TopologicalSpace E]
    [MeasurableSpace E] {ν : Measure E} {K B : Set E} (hK : IsCompact K) (hKm : MeasurableSet K)
    (hpos : 0 < ν K) (hlt : ν K < ⊤) :
    WitnessesShyness ((ν K)⁻¹ • ν.restrict K) B ↔ ∀ v : E, (ν.restrict K) ((v + ·) '' B) = 0 := by
  have hprob : IsProbabilityMeasure ((ν K)⁻¹ • ν.restrict K) :=
    isProbabilityMeasure_inv_smul_restrict hpos hlt
  have hinv_ne : (ν K)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hlt.ne
  have htrans : IsCompactTransverseMeasure ((ν K)⁻¹ • ν.restrict K) := by
    refine ⟨inferInstance, IsProbabilityMeasure.ne_zero _, K, hK, ?_⟩
    rw [smul_apply, Measure.restrict_apply hKm.compl, compl_inter_self, measure_empty,
      smul_zero]
  rw [witnessesShyness_iff, and_iff_right htrans]
  refine forall_congr' fun v ↦ ?_
  rw [smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hinv_ne]

/-- Counting measure on `ℝ` restricted to `[0, 1]` is nonzero and vanishes outside the compact
interval `[0, 1]`, yet fails to be a compactly concentrated finite transverse measure because its
total mass is infinite. -/
theorem not_isCompactTransverseMeasure_count_restrict_Icc :
    ((Measure.count : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) ≠ 0 ∧
      ((Measure.count : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ¬ IsCompactTransverseMeasure ((Measure.count : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  let μ : Measure ℝ := (Measure.count : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have hinf : (Set.Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite zero_lt_one
  have huniv : μ Set.univ = ⊤ := by
    rw [Measure.restrict_apply_univ, Measure.count_apply_infinite hinf]
  refine ⟨fun h0 ↦ ENNReal.top_ne_zero (huniv.symm.trans ?_), ?_, ?_⟩
  · change ((Measure.count : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 0
    rw [h0]
    simp
  · rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  · rw [isCompactTransverseMeasure_iff_measure_univ]
    rintro ⟨_, hlt, _⟩
    exact hlt.ne huniv

end Finiteness

/-! ### Section 2: Preimage Characterizations and Small-Ball Probability Normalization -/

section Normalization

/-- On an additive group `E`, `WitnessesShyness μ B` is equivalent to compact concentration and
`μ ((v + ·) ⁻¹' B) = 0` for all `v : E`. -/
theorem witnessesShyness_iff_preimage_add_left {E : Type*} [AddGroup E] [TopologicalSpace E]
    [MeasurableSpace E] {μ : Measure E} {B : Set E} :
    WitnessesShyness μ B ↔ IsCompactTransverseMeasure μ ∧ ∀ v : E, μ ((v + ·) ⁻¹' B) = 0 := by
  rw [witnessesShyness_iff]
  refine and_congr_right' ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · simpa [Set.image_add_left] using h (-v)
  · simpa [Set.image_add_left] using h (-v)

/-- On a commutative additive group `E`, `WitnessesShyness μ B` is equivalent to compact
concentration and `μ ((· + v) ⁻¹' B) = 0` for all `v : E`. -/
theorem witnessesShyness_iff_preimage_add_right {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [MeasurableSpace E] {μ : Measure E} {B : Set E} :
    WitnessesShyness μ B ↔ IsCompactTransverseMeasure μ ∧ ∀ v : E, μ ((· + v) ⁻¹' B) = 0 := by
  rw [witnessesShyness_iff_preimage_add_left]
  simp_rw [add_comm]

/-- A measurable set `W` is shy if and only if `W` itself admits a transverse measure witnessing
its shyness. -/
theorem isShy_iff_of_measurableSet {E : Type*} [Add E] [TopologicalSpace E] [MeasurableSpace E]
    {W : Set E} (hW : MeasurableSet W) :
    IsShy W ↔ ∃ μ : Measure E, WitnessesShyness μ W := by
  rw [isShy_iff]
  refine ⟨fun ⟨B, _, hWB, μ, hμ, hB⟩ ↦ ⟨μ, hμ, fun v ↦ ?_⟩,
    fun ⟨μ, hμ⟩ ↦ ⟨W, hW, Subset.rfl, μ, hμ⟩⟩
  exact measure_mono_null (Set.image_mono hWB) (hB v)

/-- **Small-radius compact probability normalization**: on a normed additive group `E` equipped
with its Borel $\sigma$-algebra, a Borel set `B` is shy if and only if for a given radius `ε > 0`
there exist a nonempty compact set `K ⊆ Metric.closedBall 0 ε` and a Borel probability measure `μ`
concentrated on `K` vanishing on every translate `(v + ·) '' B`. -/
theorem isShy_measurableSet_iff_exists_prob_closedBall {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {B : Set E} (hB : MeasurableSet B) {ε : ℝ} (hε : 0 < ε) :
    IsShy B ↔ ∃ (K : Set E) (μ : Measure E), K.Nonempty ∧ IsCompact K ∧
      K ⊆ Metric.closedBall 0 ε ∧ IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧
      ∀ v : E, μ ((v + ·) '' B) = 0 := by
  rw [isShy_iff_of_measurableSet hB]
  refine ⟨fun ⟨μ₀, htrans, hB₀⟩ ↦ ?_, fun ⟨K, μ, _, hK, _, hprob, hKc, hBμ⟩ ↦ ?_⟩
  · rcases htrans with ⟨hfin, hne, C, hC, hCc⟩
    have hμC_ne : μ₀ C ≠ 0 := by
      intro hC0
      have huniv : μ₀ Set.univ = 0 := nonpos_iff_eq_zero.mp <| calc
        μ₀ Set.univ = μ₀ (C ∪ Cᶜ) := by rw [union_compl_self]
        _ ≤ μ₀ C + μ₀ Cᶜ := measure_union_le C Cᶜ
        _ = 0 := by simp [hC0, hCc]
      exact hne (Measure.measure_univ_eq_zero.mp huniv)
    obtain ⟨t, ht_cov⟩ := hC.elim_finite_subcover (fun z : E ↦ Metric.ball z ε)
      (fun _ ↦ Metric.isOpen_ball) (fun z _ ↦ mem_iUnion.mpr ⟨z, Metric.mem_ball_self hε⟩)
    have h_exists : ∃ z ∈ t, μ₀ (C ∩ Metric.closedBall z ε) ≠ 0 := by
      by_contra! hall
      apply hμC_ne
      have hsub : C ⊆ ⋃ z ∈ t, C ∩ Metric.closedBall z ε := fun x hx ↦ by
        rcases mem_iUnion₂.mp (ht_cov hx) with ⟨z, hzt, hxz⟩
        exact mem_iUnion₂.mpr ⟨z, hzt, hx, Metric.ball_subset_closedBall hxz⟩
      refine nonpos_iff_eq_zero.mp <| calc
        μ₀ C ≤ μ₀ (⋃ z ∈ t, C ∩ Metric.closedBall z ε) := measure_mono hsub
        _ ≤ ∑ z ∈ t, μ₀ (C ∩ Metric.closedBall z ε) := measure_biUnion_finset_le t _
        _ = 0 := Finset.sum_eq_zero hall
    rcases h_exists with ⟨z, _, hCz_ne⟩
    let C₀ : Set E := C ∩ Metric.closedBall z ε
    have hC₀_comp : IsCompact C₀ := hC.inter_right Metric.isClosed_closedBall
    have hC₀_meas : MeasurableSet C₀ := hC₀_comp.isClosed.measurableSet
    have hC₀_ne : C₀.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ hCz_ne (by simp [C₀, h0])
    let K : Set E := (-z + ·) '' C₀
    have hK_comp : IsCompact K := hC₀_comp.image (continuous_const_add (-z))
    have hK_sub : K ⊆ Metric.closedBall 0 ε := by
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [Metric.mem_closedBall, dist_zero_right, neg_add_eq_sub, ← dist_eq_norm]
      exact hx.2
    let τ : E ≃ᵐ E := (Homeomorph.addLeft (-z)).toMeasurableEquiv
    let ν : Measure E := (μ₀ C₀)⁻¹ • ((μ₀.restrict C₀).map τ)
    have hν_prob : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      rw [smul_apply, τ.map_apply, preimage_univ, Measure.restrict_apply_univ,
        smul_eq_mul, ENNReal.inv_mul_cancel hCz_ne (measure_ne_top μ₀ C₀)]
    have hν_Kc : ν Kᶜ = 0 := by
      have hdisj : τ ⁻¹' Kᶜ ∩ C₀ = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxK, hxC⟩ ↦ hxK ⟨x, hxC, rfl⟩
      rw [smul_apply, τ.map_apply, Measure.restrict_apply' hC₀_meas, hdisj,
        measure_empty, smul_zero]
    refine ⟨K, ν, hC₀_ne.image _, hK_comp, hK_sub, hν_prob, hν_Kc, fun v ↦ ?_⟩
    have hpre : τ ⁻¹' ((v + ·) '' B) = ((z + v) + ·) '' B := by
      rw [Set.image_add_left, Set.image_add_left, ← Set.preimage_comp]
      congr 1
      ext x
      simp only [Function.comp_apply, τ, Homeomorph.toMeasurableEquiv_coe,
        Homeomorph.coe_addLeft, neg_add_rev, add_assoc]
    rw [smul_apply, τ.map_apply, hpre, Measure.restrict_apply' hC₀_meas]
    have h0 : μ₀ (((z + v) + ·) '' B ∩ C₀) = 0 :=
      measure_mono_null inter_subset_left (hB₀ (z + v))
    rw [h0, smul_zero]
  · exact ⟨μ, ⟨inferInstance, IsProbabilityMeasure.ne_zero μ, K, hK, hKc⟩, hBμ⟩

end Normalization

/-! ### Section 3: Elementary Invariance, Non-Degeneracy, and Proper Subspaces -/

section Heredity

variable {E : Type*} [Add E] [TopologicalSpace E] [MeasurableSpace E]

/-- The empty subset of a nonempty topological measurable space with measurable singletons is
shy. -/
@[simp]
theorem isShy_empty [MeasurableSingletonClass E] [Nonempty E] : IsShy (∅ : Set E) := by
  let x₀ : E := Classical.arbitrary E
  refine ⟨∅, MeasurableSet.empty, Subset.rfl, Measure.dirac x₀, ?_, fun v ↦ by simp⟩
  refine ⟨inferInstance, IsProbabilityMeasure.ne_zero _, {x₀}, isCompact_singleton, ?_⟩
  simp

/-- Subsets of shy sets are shy. -/
theorem IsShy.mono {W₁ W₂ : Set E} (h : IsShy W₂) (hsub : W₁ ⊆ W₂) : IsShy W₁ := by
  rcases h with ⟨B, hBm, hW₂B, μ, hμ⟩
  exact ⟨B, hBm, hsub.trans hW₂B, μ, hμ⟩

/-- Supersets of prevalent sets are prevalent. -/
theorem IsPrevalent.mono {W₁ W₂ : Set E} (h : IsPrevalent W₁) (hsub : W₁ ⊆ W₂) :
    IsPrevalent W₂ :=
  IsShy.mono h (compl_subset_compl.mpr hsub)

/-- Relative prevalence is monotone in the target set `W`. -/
theorem IsPrevalentIn.mono {W₁ W₂ A : Set E} (h : IsPrevalentIn W₁ A) (hsub : W₁ ⊆ W₂) :
    IsPrevalentIn W₂ A :=
  IsShy.mono h (sdiff_subset_sdiff_right hsub)

/-- Relative prevalence is antitone in the ambient set `A`. -/
theorem IsPrevalentIn.anti_right {W A₁ A₂ : Set E} (h : IsPrevalentIn W A₁) (hsub : A₂ ⊆ A₁) :
    IsPrevalentIn W A₂ :=
  IsShy.mono h (sdiff_subset_sdiff_left hsub)

/-- Every globally prevalent set is prevalent in every ambient subset `A ⊆ E`. -/
theorem IsPrevalent.isPrevalentIn {W A : Set E} (h : IsPrevalent W) : IsPrevalentIn W A :=
  IsShy.mono h (sdiff_subset_compl A W)

/-- The ambient space `Set.univ` is prevalent whenever `E` is nonempty with measurable
singletons. -/
@[simp]
theorem isPrevalent_univ [MeasurableSingletonClass E] [Nonempty E] :
    IsPrevalent (Set.univ : Set E) := by
  rw [isPrevalent_iff, compl_univ]
  exact isShy_empty

end Heredity

section Invariance

/-- Left translation `(w + ·) '' W` preserves shyness in any additive group with measurable
left translations. -/
theorem isShy_image_add_left_iff {E : Type*} [AddGroup E] [TopologicalSpace E] [MeasurableSpace E]
    [MeasurableAdd E] {w : E} {W : Set E} :
    IsShy ((w + ·) '' W) ↔ IsShy W := by
  have hfwd : ∀ (u : E) (S : Set E), IsShy S → IsShy ((u + ·) '' S) := by
    rintro u S ⟨B, hBm, hSB, μ, htrans, hB⟩
    have hBm' : MeasurableSet ((u + ·) '' B) := by
      rw [Set.image_add_left]
      exact measurable_const_add (-u) hBm
    refine ⟨(u + ·) '' B, hBm', Set.image_mono hSB, μ, htrans, fun v ↦ ?_⟩
    have heq : (v + ·) '' ((u + ·) '' B) = ((v + u) + ·) '' B := by
      rw [Set.image_image]
      simp_rw [add_assoc]
    rw [heq]
    exact hB (v + u)
  refine ⟨fun h ↦ ?_, hfwd w W⟩
  have h' := hfwd (-w) ((w + ·) '' W) h
  have hid : (fun x : E ↦ -w + (w + x)) = id := funext (neg_add_cancel_left w)
  rwa [Set.image_image, hid, Set.image_id] at h'

/-- Preimage under left translation `(w + ·) ⁻¹' W` preserves shyness in any additive group with
measurable left translations. -/
theorem isShy_preimage_add_left_iff {E : Type*} [AddGroup E] [TopologicalSpace E]
    [MeasurableSpace E] [MeasurableAdd E] {w : E} {W : Set E} :
    IsShy ((w + ·) ⁻¹' W) ↔ IsShy W := by
  rw [← Set.image_add_left', isShy_image_add_left_iff]

/-- Pointwise negation `-W` preserves shyness on any Borel commutative topological group. -/
@[simp]
theorem isShy_neg_iff {E : Type*} [AddCommGroup E] [TopologicalSpace E] [ContinuousNeg E]
    [MeasurableSpace E] [BorelSpace E] {W : Set E} :
    IsShy (-W) ↔ IsShy W := by
  have hfwd : ∀ S : Set E, IsShy S → IsShy (-S) := by
    rintro S ⟨B, hBm, hSB, μ, htrans, hB⟩
    let e : E ≃ᵐ E := (Homeomorph.neg E).toMeasurableEquiv
    have hBm' : MeasurableSet (-B) := measurable_neg hBm
    rcases htrans with ⟨hfin, hne, K, hK, hKc⟩
    let ν : Measure E := μ.map e
    have hν_ne : ν ≠ 0 := by
      intro h0
      apply hne
      rw [← Measure.measure_univ_eq_zero]
      have hu : ν Set.univ = 0 := by simp [h0]
      rwa [e.map_apply, preimage_univ] at hu
    have hν_Kc : ν (-K)ᶜ = 0 := by
      have hpre : e ⁻¹' (-K)ᶜ = Kᶜ := by
        ext x
        simp [e]
      rw [e.map_apply, hpre]
      exact hKc
    refine ⟨-B, hBm', Set.neg_subset_neg.mpr hSB, ν,
      ⟨inferInstance, hν_ne, -K, hK.neg, hν_Kc⟩, fun v ↦ ?_⟩
    have hpre : e ⁻¹' ((v + ·) '' (-B)) = ((-v) + ·) '' B := by
      ext x
      simp only [e, Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_neg, Set.image_add_left,
        mem_preimage, Set.mem_neg, neg_neg]
      have h_eq : -(-v + -x) = v + x := by
        rw [neg_add_rev, neg_neg, neg_neg, add_comm]
      rw [h_eq]
    rw [e.map_apply, hpre]
    exact hB (-v)
  exact ⟨fun h ↦ by simpa using hfwd (-W) h, hfwd W⟩

private lemma isShy_image_continuousLinearEquiv {𝕜 E F : Type*} [Semiring 𝕜]
    [AddCommMonoid E] [TopologicalSpace E] [Module 𝕜 E] [MeasurableSpace E] [BorelSpace E]
    [AddCommMonoid F] [TopologicalSpace F] [Module 𝕜 F] [MeasurableSpace F] [BorelSpace F]
    (L : E ≃L[𝕜] F) {W : Set E} (hW : IsShy W) :
    IsShy (L '' W) := by
  rcases hW with ⟨B, hBm, hSB, μ, ⟨hfin, hne, K, hK, hKc⟩, hB⟩
  let em : E ≃ᵐ F := L.toHomeomorph.toMeasurableEquiv
  have hMBm : MeasurableSet (L '' B) := em.measurableSet_image.mpr hBm
  let ν : Measure F := μ.map em
  have hν_ne : ν ≠ 0 := by
    intro h0
    apply hne
    rw [← Measure.measure_univ_eq_zero]
    have hu : ν Set.univ = 0 := by simp [h0]
    rwa [em.map_apply, preimage_univ] at hu
  have hν_Kc : ν (L '' K)ᶜ = 0 := by
    have hpre : em ⁻¹' (L '' K)ᶜ = Kᶜ := by
      ext x
      simp [em, L.injective.eq_iff]
    rw [em.map_apply, hpre]
    exact hKc
  refine ⟨L '' B, hMBm, Set.image_mono hSB, ν,
    ⟨inferInstance, hν_ne, L '' K, hK.image L.continuous, hν_Kc⟩, fun u ↦ ?_⟩
  have hpre : em ⁻¹' ((u + ·) '' (L '' B)) = (L.symm u + ·) '' B := by
    ext x
    simp only [em, Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
      mem_preimage, mem_image]
    refine ⟨fun ⟨_, ⟨b, hb, rfl⟩, hux⟩ ↦ ⟨b, hb, L.injective ?_⟩,
      fun ⟨b, hb, hbx⟩ ↦ ⟨L b, ⟨b, hb, rfl⟩, ?_⟩⟩
    · simpa [map_add] using hux
    · simpa [map_add] using congrArg L hbx
  rw [em.map_apply, hpre]
  exact hB (L.symm u)

/-- Continuous linear equivalences between Borel modules preserve shyness. -/
@[simp]
theorem isShy_image_continuousLinearEquiv_iff {𝕜 E F : Type*} [Semiring 𝕜]
    [AddCommMonoid E] [TopologicalSpace E] [Module 𝕜 E] [MeasurableSpace E] [BorelSpace E]
    [AddCommMonoid F] [TopologicalSpace F] [Module 𝕜 F] [MeasurableSpace F] [BorelSpace F]
    (L : E ≃L[𝕜] F) {W : Set E} :
    IsShy (L '' W) ↔ IsShy W := by
  refine ⟨fun h ↦ ?_, isShy_image_continuousLinearEquiv L⟩
  have h' := isShy_image_continuousLinearEquiv L.symm h
  have hid : (fun x : E ↦ L.symm (L x)) = id := funext L.symm_apply_apply
  rwa [Set.image_image, hid, Set.image_id] at h'

end Invariance

section OpenAndDensity

variable {E : Type*} [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [MeasurableSpace E]

/-- No nonempty open subset of a topological additive group is shy. -/
theorem not_isShy_of_isOpen {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) : ¬ IsShy U := by
  rintro ⟨B, _, hUB, μ, ⟨_, hμ_ne, K, hK, hKc⟩, hB⟩
  rcases hne with ⟨u₀, hu₀⟩
  have hcov : K ⊆ ⋃ v : E, (v + ·) '' U := fun x _ ↦
    mem_iUnion.mpr ⟨x - u₀, u₀, hu₀, sub_add_cancel x u₀⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun v : E ↦ (v + ·) '' U)
    (fun v ↦ isOpenMap_add_left v U hU) hcov
  apply hμ_ne
  rw [← Measure.measure_univ_eq_zero]
  have huniv_sub : (Set.univ : Set E) ⊆ (⋃ v ∈ t, (v + ·) '' B) ∪ Kᶜ := fun x _ ↦ by
    by_cases hxK : x ∈ K
    · left
      rcases mem_iUnion₂.mp (ht hxK) with ⟨v, hvt, hxv⟩
      exact mem_iUnion₂.mpr ⟨v, hvt, Set.image_mono hUB hxv⟩
    · exact Or.inr hxK
  refine nonpos_iff_eq_zero.mp <| calc
    μ Set.univ ≤ μ ((⋃ v ∈ t, (v + ·) '' B) ∪ Kᶜ) := measure_mono huniv_sub
    _ ≤ μ (⋃ v ∈ t, (v + ·) '' B) + μ Kᶜ := measure_union_le _ _
    _ ≤ (∑ v ∈ t, μ ((v + ·) '' B)) + μ Kᶜ := add_le_add_left (measure_biUnion_finset_le t _) _
    _ = 0 := by simp_rw [hB, Finset.sum_const_zero, zero_add, hKc]

/-- No nonempty topological additive group is shy in itself. -/
@[simp]
theorem not_isShy_univ [Nonempty E] : ¬ IsShy (Set.univ : Set E) :=
  not_isShy_of_isOpen isOpen_univ Set.univ_nonempty

/-- Every prevalent set meets every nonempty open set. -/
theorem IsPrevalent.nonempty_inter_of_isOpen {W U : Set E} (hW : IsPrevalent W) (hU : IsOpen U)
    (hne : U.Nonempty) : (U ∩ W).Nonempty := by
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  have hsub : U ⊆ Wᶜ := Set.disjoint_iff_inter_eq_empty.mpr h_empty |>.subset_compl_right
  exact not_isShy_of_isOpen hU hne (IsShy.mono hW hsub)

/-- Every prevalent set in a topological additive group is dense. -/
theorem IsPrevalent.dense {W : Set E} (hW : IsPrevalent W) : Dense W :=
  dense_iff_inter_open.mpr fun _ hU hne ↦ hW.nonempty_inter_of_isOpen hU hne

/-- If `U` is open and `W` is prevalent in `U`, then `U ∩ W` is dense in `U`
(`U ⊆ closure (U ∩ W)`). -/
theorem IsPrevalentIn.subset_closure_inter_of_isOpen {W U : Set E} (hW : IsPrevalentIn W U)
    (hU : IsOpen U) : U ⊆ closure (U ∩ W) := by
  intro x hxU
  rw [mem_closure_iff]
  intro V hV hxV
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  have hsub : V ∩ U ⊆ U \ W := fun y ⟨hyV, hyU⟩ ↦
    ⟨hyU, fun hyW ↦ Set.eq_empty_iff_forall_notMem.mp h_empty y ⟨hyV, hyU, hyW⟩⟩
  exact not_isShy_of_isOpen (hV.inter hU) ⟨x, hxV, hxU⟩ (IsShy.mono hW hsub)

/-- If `U` is a nonempty open set and `W` is prevalent in `U`, then `U ∩ W` is nonempty. -/
theorem IsPrevalentIn.nonempty_inter_of_isOpen {W U : Set E} (hW : IsPrevalentIn W U)
    (hU : IsOpen U) (hne : U.Nonempty) : (U ∩ W).Nonempty := by
  rcases hne with ⟨x, hxU⟩
  exact mem_closure_iff.mp (hW.subset_closure_inter_of_isOpen hU hxU) U hU hxU |>.mono
    inter_subset_right

end OpenAndDensity

section ProperSubspaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every proper Borel `ℝ`-linear subspace `V ≠ ⊤` of a real normed space is shy: pushing
`volume.restrict (Set.Icc (0 : ℝ) 1)` forward along `t ↦ t • e` for `e ∉ V` yields a compactly
concentrated Borel probability measure meeting every translate of `V` in at most one parameter. -/
theorem isShy_of_proper_measurable_submodule {V : Submodule ℝ E} (hV : V ≠ ⊤)
    (hVm : MeasurableSet (V : Set E)) : IsShy (V : Set E) := by
  have hex : ∃ e : E, e ∉ V := by
    by_contra! hall
    exact hV (Submodule.eq_top_iff'.mpr hall)
  rcases hex with ⟨e, he⟩
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let ν₀ : Measure ℝ := volume.restrict I
  have hν₀_prob : IsProbabilityMeasure ν₀ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  let γ : ℝ → E := fun t ↦ t • e
  have hγ_cont : Continuous γ := continuous_id.smul continuous_const
  have hγ_meas : Measurable γ := hγ_cont.measurable
  let μ : Measure E := ν₀.map γ
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hγ_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let K : Set E := γ '' I
  have hK_comp : IsCompact K := isCompact_Icc.image hγ_cont
  have hμ_Kc : μ Kᶜ = 0 := by
    have hdisj : γ ⁻¹' Kᶜ ∩ I = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun t ⟨htK, htI⟩ ↦ htK ⟨t, htI, rfl⟩
    rw [Measure.map_apply hγ_meas hK_comp.isClosed.measurableSet.compl,
      Measure.restrict_apply' measurableSet_Icc, hdisj, measure_empty]
  refine ⟨(V : Set E), hVm, Subset.rfl, μ,
    ⟨inferInstance, IsProbabilityMeasure.ne_zero μ, K, hK_comp, hμ_Kc⟩, fun v ↦ ?_⟩
  have hvV_meas : MeasurableSet ((v + ·) '' (V : Set E)) := by
    rw [Set.image_add_left]
    exact measurable_const_add (-v) hVm
  rw [Measure.map_apply hγ_meas hvV_meas]
  have hsub : (γ ⁻¹' ((v + ·) '' (V : Set E))).Subsingleton := by
    rintro t₁ ⟨x₁, hx₁, ht₁⟩ t₂ ⟨x₂, hx₂, ht₂⟩
    dsimp only [γ] at ht₁ ht₂
    by_contra hne
    have hsub_ne : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
    have hdiff : (t₁ - t₂) • e ∈ V := by
      have heq : (t₁ - t₂) • e = x₁ - x₂ := by
        calc
          (t₁ - t₂) • e = t₁ • e - t₂ • e := sub_smul t₁ t₂ e
          _ = (v + x₁) - (v + x₂) := by rw [← ht₁, ← ht₂]
          _ = x₁ - x₂ := add_sub_add_left_eq_sub x₁ x₂ v
      rw [heq]
      exact V.sub_mem hx₁ hx₂
    have heV : e ∈ V := by
      simpa [smul_smul, inv_mul_cancel₀ hsub_ne] using V.smul_mem (t₁ - t₂)⁻¹ hdiff
    exact he heV
  exact nonpos_iff_eq_zero.mp
    ((Measure.restrict_apply_le _ _).trans (le_of_eq (hsub.countable.measure_zero volume)))

/-- Every proper closed `ℝ`-linear subspace of a real normed space is shy. -/
theorem isShy_submodule_of_isClosed_of_ne_top (V : Submodule ℝ E)
    (hVc : IsClosed (V : Set E)) (hV : V ≠ ⊤) : IsShy (V : Set E) :=
  isShy_of_proper_measurable_submodule hV hVc.measurableSet

/-- Every singleton `{x}` in a nontrivial real normed space is shy. -/
theorem isShy_singleton [Nontrivial E] (x : E) : IsShy ({x} : Set E) := by
  have hbot : ((⊥ : Submodule ℝ E) : Set E) = {0} := by
    ext y
    simp
  have h0 : IsShy ({0} : Set E) := by
    rw [← hbot]
    exact isShy_submodule_of_isClosed_of_ne_top (⊥ : Submodule ℝ E)
      (by rw [hbot]; exact isClosed_singleton) bot_ne_top
  have hx : ({x} : Set E) = (x + ·) '' ({0} : Set E) := by simp
  rw [hx, isShy_image_add_left_iff]
  exact h0

end ProperSubspaces

/-! ### Section 4: Hunt–Sauer–Yorke Countable-Union Theorem on Complete Normed Groups -/

section CountableUnion

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

private lemma summable_half_pow_succ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
  have h : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n
    ring
  rw [h]
  exact summable_geometric_two.mul_left (1 / 2)

/-- Factorization of `Measure.infinitePi` along a single coordinate `m : ℕ` via
`Homeomorph.piSplitAt`. -/
private lemma infinitePi_eq_map_piSplitAt_symm {X : ℕ → Type*}
    [∀ n, TopologicalSpace (X n)] [∀ n, SecondCountableTopology (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)] (m : ℕ) :
    (((μ m).prod (Measure.infinitePi (fun j : {n : ℕ // n ≠ m} ↦ μ j.1))).map
      (Homeomorph.piSplitAt m X).toMeasurableEquiv.symm) = Measure.infinitePi μ := by
  let e : (∀ n, X n) ≃ᵐ X m × (∀ j : {n : ℕ // n ≠ m}, X j) :=
    (Homeomorph.piSplitAt m X).toMeasurableEquiv
  refine (Measure.eq_infinitePi μ fun s t ht ↦ ?_)
  rw [e.symm.map_apply]
  let s' : Finset {n : ℕ // n ≠ m} := s.subtype (· ≠ m)
  have hpre : e.symm ⁻¹' Set.pi s t =
      (if m ∈ s then t m else Set.univ) ×ˢ
        Set.pi (s' : Set {n : ℕ // n ≠ m}) (fun j : {n : ℕ // n ≠ m} ↦ t j.1) := by
    ext ⟨y, η⟩
    simp only [e, Homeomorph.toMeasurableEquiv_symm_coe, mem_preimage, Set.mem_pi, mem_prod]
    constructor
    · intro h
      refine ⟨?_, fun j hj ↦ ?_⟩
      · split_ifs with hm
        · have h_eval := h m (Finset.mem_coe.mpr hm)
          rwa [Homeomorph.piSplitAt_symm_apply, dite_eq_left rfl] at h_eval
        · trivial
      · have hj_mem : j.1 ∈ (s : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_subtype.mp hj)
        have h_eval := h j.1 hj_mem
        rwa [Homeomorph.piSplitAt_symm_apply, dite_eq_right j.2] at h_eval
    · rintro ⟨hy, hη⟩ i hi
      have hi_s : i ∈ s := Finset.mem_coe.mp hi
      by_cases him : i = m
      · subst him
        rw [Homeomorph.piSplitAt_symm_apply, dite_eq_left rfl]
        simpa [hi_s] using hy
      · rw [Homeomorph.piSplitAt_symm_apply, dite_eq_right him]
        exact hη ⟨i, him⟩ (Finset.mem_coe.mpr (Finset.mem_subtype.mpr hi_s))
  have hs'_meas : ∀ j ∈ s', MeasurableSet (t j.1) := fun j _ ↦ ht j.1
  have hprod : (∏ j ∈ s', μ j.1 (t j.1)) = ∏ i ∈ s.erase m, μ i (t i) :=
    Finset.prod_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_subtype.mp hj⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩,
        Finset.mem_subtype.mpr (Finset.mem_erase.mp hi).2, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ hs'_meas, hprod]
  by_cases hm : m ∈ s
  · rw [ite_eq_left hm, Finset.mul_prod_erase s (fun i ↦ μ i (t i)) hm]
  · rw [ite_eq_right hm, measure_univ, one_mul, Finset.erase_eq_of_notMem hm]

/-- Countable union of `ℕ`-indexed shy sets via Kolmogorov infinite product measures on compact
small-ball supports. -/
private lemma isShy_iUnion_nat {W : ℕ → Set E} (hW : ∀ n, IsShy (W n)) : IsShy (⋃ n, W n) := by
  have hex : ∀ n : ℕ, ∃ (B K : Set E) (ν : Measure E),
      MeasurableSet B ∧ W n ⊆ B ∧ K.Nonempty ∧ IsCompact K ∧
      K ⊆ Metric.closedBall 0 ((1 / 2 : ℝ) ^ (n + 1)) ∧
      IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ ∀ v : E, ν ((v + ·) '' B) = 0 := by
    intro n
    rcases hW n with ⟨B, hBm, hWB, μ₀, hμ₀⟩
    have hB_shy : IsShy B := ⟨B, hBm, Subset.rfl, μ₀, hμ₀⟩
    have hε : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    obtain ⟨K, ν, hKne, hKcomp, hKball, hνprob, hνKc, hνB⟩ :=
      (isShy_measurableSet_iff_exists_prob_closedBall hBm hε).mp hB_shy
    exact ⟨B, K, ν, hBm, hWB, hKne, hKcomp, hKball, hνprob, hνKc, hνB⟩
  choose B K ν hBm hWB _ hKcomp hKball hνprob hνKc hνB using hex
  have hXcomp (n : ℕ) : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hKcomp n)
  have hKmeas (n : ℕ) : MeasurableSet (K n) := (hKcomp n).isClosed.measurableSet
  let μK : ∀ n : ℕ, Measure (K n) := fun n ↦ (ν n).comap Subtype.val
  have hmap_μK (n : ℕ) : (μK n).map Subtype.val = ν n := by
    rw [map_comap_subtype_coe (hKmeas n)]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hνKc n))
  have hμK_prob (n : ℕ) : IsProbabilityMeasure (μK n) := by
    refine ⟨?_⟩
    have hu : ((μK n).map Subtype.val) Set.univ = 1 := by rw [hmap_μK n, measure_univ]
    rwa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at hu
  let P : Measure (∀ n : ℕ, K n) := Measure.infinitePi μK
  have hnorm (n : ℕ) (ω : ∀ k : ℕ, K k) : ‖(ω n : E)‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hKball n (ω n).2
  let S : (∀ n : ℕ, K n) → E := fun ω ↦ ∑' n : ℕ, (ω n : E)
  have hS_cont : Continuous S :=
    continuous_tsum (fun n ↦ continuous_subtype_val.comp (continuous_apply n))
      summable_half_pow_succ hnorm
  have hS_meas : Measurable S := hS_cont.measurable
  let μ : Measure E := P.map S
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hS_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let K_inf : Set E := Set.range S
  have hKinf_comp : IsCompact K_inf := isCompact_range hS_cont
  have hμ_Kinf : μ K_infᶜ = 0 := by
    rw [Measure.map_apply hS_meas hKinf_comp.isClosed.measurableSet.compl]
    simp [K_inf]
  have hμ_Bm (m : ℕ) (v : E) : μ ((v + ·) '' B m) = 0 := by
    have hvBm_meas : MeasurableSet ((v + ·) '' B m) := by
      rw [Set.image_add_left]
      exact measurable_const_add (-v) (hBm m)
    rw [Measure.map_apply hS_meas hvBm_meas]
    let Ω' := ∀ j : {n : ℕ // n ≠ m}, K j
    let e : (∀ n : ℕ, K n) ≃ᵐ K m × Ω' :=
      (Homeomorph.piSplitAt m (fun n ↦ ↥(K n))).toMeasurableEquiv
    let Q : Measure Ω' := Measure.infinitePi (fun j : {n : ℕ // n ≠ m} ↦ μK j.1)
    have hP_eq : ((μK m).prod Q).map e.symm = P := infinitePi_eq_map_piSplitAt_symm μK m
    let S' : Ω' → E := fun η ↦ ∑' j : {n : ℕ // n ≠ m}, (η j : E)
    have hS'_cont : Continuous S' := by
      refine continuous_tsum (fun j ↦ continuous_subtype_val.comp (continuous_apply j))
        (summable_half_pow_succ.subtype _) (fun j η ↦ ?_)
      simpa [Metric.mem_closedBall, dist_zero_right] using hKball j.1 (η j).2
    have hS_split (p : K m × Ω') : S (e.symm p) = (p.1 : E) + S' p.2 := by
      let ω := e.symm p
      have hsum_ω : Summable (fun n : ℕ ↦ (ω n : E)) :=
        Summable.of_norm_bounded summable_half_pow_succ (fun n ↦ hnorm n ω)
      have hcompl := hsum_ω.sum_add_tsum_compl (s := ({m} : Finset ℕ))
      simp only [Finset.sum_singleton] at hcompl
      change ∑' x : ℕ, (ω x : E) = (p.1 : E) + S' p.2
      rw [← hcompl]
      congr 1
      · have h_m : ω m = p.1 := by
          change (Homeomorph.piSplitAt m (fun n ↦ ↥(K n))).symm p m = p.1
          rw [Homeomorph.piSplitAt_symm_apply, dite_eq_left rfl]
        rw [h_m]
      · let eqv : ↥(({m} : Finset ℕ) : Set ℕ)ᶜ ≃ {n : ℕ // n ≠ m} :=
          Equiv.subtypeEquivRight fun n ↦ by simp
        refine (tsum_congr fun x ↦ ?_).trans (eqv.tsum_eq fun j : {n : ℕ // n ≠ m} ↦ (p.2 j : E))
        have hxm : x.1 ≠ m := by simpa using x.2
        have h_x : ω x.1 = p.2 (eqv x) := by
          change (Homeomorph.piSplitAt m (fun n ↦ ↥(K n))).symm p x.1 = p.2 ⟨x.1, hxm⟩
          rw [Homeomorph.piSplitAt_symm_apply, dite_eq_right hxm]
        rw [h_x]
    let φ : K m × Ω' → E := fun p ↦ (p.1 : E) + S' p.2
    have hφ_meas : Measurable φ :=
      ((continuous_subtype_val.comp continuous_fst).add (hS'_cont.comp continuous_snd)).measurable
    let A : Set (K m × Ω') := φ ⁻¹' ((v + ·) '' B m)
    have hA_meas : MeasurableSet A := hφ_meas hvBm_meas
    have hpre_eq : e.symm ⁻¹' (S ⁻¹' ((v + ·) '' B m)) = A := by
      ext p
      simp [A, φ, hS_split p]
    rw [← hP_eq, e.symm.map_apply, hpre_eq, Measure.prod_apply_symm hA_meas]
    have hslice (η : Ω') : μK m ((fun y : K m ↦ (y, η)) ⁻¹' A) = 0 := by
      have hsl : (fun y : K m ↦ (y, η)) ⁻¹' A =
          Subtype.val ⁻¹' (((v - S' η) + ·) '' B m) := by
        ext y
        simp only [A, φ, Set.image_add_left, mem_preimage]
        have h_eq : -v + ((y : E) + S' η) = -(v - S' η) + (y : E) := by
          rw [neg_sub, sub_eq_add_neg, add_comm (S' η) (-v), add_assoc, add_comm (y : E) (S' η),
            ← add_assoc]
        rw [h_eq]
      have htr_meas : MeasurableSet (((v - S' η) + ·) '' B m) := by
        rw [Set.image_add_left]
        exact measurable_const_add (-(v - S' η)) (hBm m)
      rw [hsl, ← Measure.map_apply measurable_subtype_coe htr_meas, hmap_μK m]
      exact hνB m (v - S' η)
    simp [hslice]
  refine ⟨⋃ n, B n, MeasurableSet.iUnion hBm, iUnion_mono hWB, μ,
    ⟨inferInstance, IsProbabilityMeasure.ne_zero μ, K_inf, hKinf_comp, hμ_Kinf⟩, fun v ↦ ?_⟩
  rw [Set.image_iUnion]
  refine nonpos_iff_eq_zero.mp <| calc
    μ (⋃ i, (v + ·) '' B i) ≤ ∑' i : ℕ, μ ((v + ·) '' B i) := measure_iUnion_le _
    _ = 0 := by simp_rw [hμ_Bm, tsum_zero]

/-- **Hunt–Sauer–Yorke Countable-Union Theorem**: in any complete Borel normed additive group (in
particular, any real Banach space), a countable union of shy sets is shy. -/
theorem IsShy.iUnion {ι : Type*} [Countable ι] {W : ι → Set E} (hW : ∀ i, IsShy (W i)) :
    IsShy (⋃ i, W i) := by
  rcases isEmpty_or_nonempty ι with h_emp | h_ne
  · rw [iUnion_of_empty]
    exact isShy_empty
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    have heq : (⋃ i, W i) = ⋃ n : ℕ, W (f n) := (hf.iUnion_comp W).symm
    rw [heq]
    exact isShy_iUnion_nat fun n ↦ hW (f n)

/-- A countable bounded union of shy sets in a complete Borel normed additive group is shy. -/
theorem isShy_biUnion_of_countable {ι : Type*} {s : Set ι} (hs : s.Countable)
    {W : ι → Set E} (hW : ∀ i ∈ s, IsShy (W i)) : IsShy (⋃ i ∈ s, W i) := by
  have : Countable s := hs.to_subtype
  rw [biUnion_eq_iUnion]
  exact IsShy.iUnion fun i : s ↦ hW i.1 i.2

/-- The binary union of two shy sets in a complete Borel normed additive group is shy. -/
theorem IsShy.union {W₁ W₂ : Set E} (h₁ : IsShy W₁) (h₂ : IsShy W₂) : IsShy (W₁ ∪ W₂) := by
  rw [union_eq_iUnion]
  exact IsShy.iUnion fun b ↦ Bool.casesOn b h₂ h₁

/-- A countable intersection of prevalent sets in a complete Borel normed additive group is
prevalent. -/
theorem IsPrevalent.iInter {ι : Type*} [Countable ι] {W : ι → Set E}
    (hW : ∀ i, IsPrevalent (W i)) : IsPrevalent (⋂ i, W i) := by
  rw [isPrevalent_iff, compl_iInter]
  exact IsShy.iUnion hW

/-- The binary intersection of two prevalent sets in a complete Borel normed additive group is
prevalent. -/
theorem IsPrevalent.inter {W₁ W₂ : Set E} (h₁ : IsPrevalent W₁) (h₂ : IsPrevalent W₂) :
    IsPrevalent (W₁ ∩ W₂) := by
  rw [isPrevalent_iff, compl_inter]
  exact h₁.union h₂

/-- A countable intersection of sets prevalent in `A` is prevalent in `A`. -/
theorem IsPrevalentIn.iInter {ι : Type*} [Countable ι] {W : ι → Set E} {A : Set E}
    (hW : ∀ i, IsPrevalentIn (W i) A) : IsPrevalentIn (⋂ i, W i) A := by
  rw [isPrevalentIn_iff, sdiff_iInter]
  exact IsShy.iUnion hW

/-- The binary intersection of two sets prevalent in `A` is prevalent in `A`. -/
theorem IsPrevalentIn.inter {W₁ W₂ A : Set E} (h₁ : IsPrevalentIn W₁ A)
    (h₂ : IsPrevalentIn W₂ A) : IsPrevalentIn (W₁ ∩ W₂) A := by
  rw [isPrevalentIn_iff, sdiff_inter]
  exact h₁.union h₂

end CountableUnion

/-! ### Section 5: Infinite-Dimensional Examples on `lp (fun _ : ℕ ↦ ℝ) 2` -/

section LpExamples

/-- On the real Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2` equipped with its Borel
$\sigma$-algebra, the closed coordinate hyperplane `{x | x 0 = 0}` is shy. -/
theorem isShy_lp_eval_zero :
    let : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
    IsShy {x : lp (fun _ : ℕ ↦ ℝ) 2 | x 0 = 0} := by
  let : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  let φ : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0
  let V : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := LinearMap.ker (φ : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] ℝ)
  have hV_set : (V : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = {x | x 0 = 0} := rfl
  have hV_closed : IsClosed (V : Set (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    isClosed_singleton.preimage φ.continuous
  have hV_ne_top : V ≠ ⊤ := by
    intro htop
    have hmem : lp.single 2 0 (1 : ℝ) ∈ V := htop ▸ Submodule.mem_top
    have hval : (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)) 0 = 0 := hmem
    rw [lp.single_apply_self] at hval
    exact one_ne_zero hval
  rw [← hV_set]
  exact isShy_submodule_of_isClosed_of_ne_top V hV_closed hV_ne_top

/-- On `lp (fun _ : ℕ ↦ ℝ) 2` equipped with its Borel $\sigma$-algebra, the dense subspace `c₀₀` of
eventually-zero (finitely supported) sequences `{x | ∃ N : ℕ, ∀ k ≥ N, x k = 0}` is shy. -/
theorem isShy_lp_eventually_eq_zero :
    let : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
    IsShy {x : lp (fun _ : ℕ ↦ ℝ) 2 | ∃ N : ℕ, ∀ k ≥ N, x k = 0} := by
  let : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  have heq : {x : lp (fun _ : ℕ ↦ ℝ) 2 | ∃ N : ℕ, ∀ k ≥ N, x k = 0} =
      ⋃ N : ℕ, {x : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ k ≥ N, x k = 0} := by
    ext x
    simp
  rw [heq]
  refine IsShy.iUnion fun N ↦ ?_
  let V : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    { carrier := {x | ∀ k ≥ N, x k = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun ha hb k hk ↦ by simp [ha k hk, hb k hk]
      smul_mem' := fun c _ hx k hk ↦ by simp [hx k hk] }
  have hV_closed : IsClosed (V : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    have h_inter : (V : Set (lp (fun _ : ℕ ↦ ℝ) 2)) =
        ⋂ k : {k : ℕ // k ≥ N},
          (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k.1) ⁻¹' ({0} : Set ℝ) := by
      ext x
      simp only [SetLike.mem_coe, mem_iInter, mem_preimage, mem_singleton_iff]
      exact ⟨fun h ⟨k, hk⟩ ↦ h k hk, fun h k hk ↦ h ⟨k, hk⟩⟩
    rw [h_inter]
    exact isClosed_iInter fun k ↦ isClosed_singleton.preimage
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k.1).continuous
  have hV_ne_top : V ≠ ⊤ := by
    intro htop
    have hmem : lp.single 2 N (1 : ℝ) ∈ V := htop ▸ Submodule.mem_top
    have hval : (lp.single (E := fun _ : ℕ ↦ ℝ) 2 N (1 : ℝ)) N = 0 := hmem N le_rfl
    rw [lp.single_apply_self] at hval
    exact one_ne_zero hval
  exact isShy_submodule_of_isClosed_of_ne_top V hV_closed hV_ne_top

/-- On `lp (fun _ : ℕ ↦ ℝ) 2` equipped with its Borel $\sigma$-algebra, the complement of finitely
supported sequences is prevalent. -/
theorem isPrevalent_lp_not_eventually_eq_zero :
    let : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
    IsPrevalent ({x : lp (fun _ : ℕ ↦ ℝ) 2 | ∃ N : ℕ, ∀ k ≥ N, x k = 0}ᶜ) := by
  let : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
  rw [isPrevalent_iff, compl_compl]
  exact isShy_lp_eventually_eq_zero

/-- On `lp (fun _ : ℕ ↦ ℝ) 2`, the set of infinitely supported sequences (complement of finitely
supported sequences) is dense. -/
theorem dense_lp_not_eventually_eq_zero :
    Dense ({x : lp (fun _ : ℕ ↦ ℝ) 2 | ∃ N : ℕ, ∀ k ≥ N, x k = 0}ᶜ) := by
  let : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
  exact isPrevalent_lp_not_eventually_eq_zero.dense

end LpExamples

end PaperLib.MeasureTheory

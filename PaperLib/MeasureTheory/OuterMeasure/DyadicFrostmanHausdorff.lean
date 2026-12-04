module

public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
public import PaperLib.Dynamics.IntervalMap.AffineCantorSet
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.Instances.CantorSet

import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube
import PaperLib.MeasureTheory.Geometric.FrostmanLemma
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.OuterMeasure.OfFunction
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.MetricSeparated
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Rogers–Munroe Method I & II Outer Measures, Dyadic Net Measure, and Frostman's Lemma

This module develops the metric outer measure theory underlying Hausdorff measures and
Frostman's lemma in Euclidean space, under standard Lean axioms:

1. **Rogers–Munroe Method I and Method II Outer Measures**: constructs `methodIOuterMeasure`
   from an arbitrary covering family `ℱ : Set (Set X)` and gauge `τ : Set X → ℝ≥0∞` via
   `OuterMeasure.ofFunction`, restricts to `δ`-mesh covers `methodIPreOuterMeasure`, and takes
   the supremum `munroeMethodIIOuterMeasure` as `δ → 0⁺`. Proves Carathéodory's metric
   criterion (`munroeMethodII_meshDelta_isMetricOuterMeasure`), Borel measurability and Borel
   regularity (`munroeMethodII_borel_le_caratheodory`, `munroeMethodII_isBorelRegular`), exact
   identification with Hausdorff measure when `ℱ = Set.univ` and `τ S = ediam S ^ s`, and
   a counterexample showing Method I need not be metric
   (`exists_not_isMetric_methodIOuterMeasure`).
2. **Dyadic Net Outer Measure**: specializes Method II to dyadic cubes on `ι → ℝ`
   (`dyadicNetOuterMeasure`, `dyadicNetMeasure`) and establishes bi-Lipschitz comparability
   with Hausdorff measure with sharp covering constant `5 ^ Fintype.card ι` on `ι → ℝ` and
   transfer to `EuclideanSpace ℝ (Fin d)`.
3. **Frostman's Lemma on Compact Subsets**: proves that for compact `K` and `s ≥ 0`,
   `0 < μH[s] K` holds if and only if `K` supports a finite nonzero Borel measure satisfying
   the normalized Frostman ball-growth bound `μ (closedBall x r) ≤ ENNReal.ofReal (r ^ s)`,
   for `EuclideanSpace ℝ (Fin d)`, `ι → ℝ`, and `ℝ`.
4. **Middle-Third Cantor Set**: constructs the canonical uniform Cantor measure
   `cantorUniformMeasure`, proves `dimH cantorSet = ENNReal.ofReal (Real.log 2 / Real.log 3)`
   with `0 < μH[log 2 / log 3] cantorSet ≤ 1`, and gives an explicit Frostman witness and
   supercritical nullity witness.

## Main declarations

- `PaperLib.MeasureTheory.OuterMeasure.methodIOuterMeasure`,
  `PaperLib.MeasureTheory.OuterMeasure.methodIPreOuterMeasure`,
  `PaperLib.MeasureTheory.OuterMeasure.munroeMethodIIOuterMeasure`,
  `PaperLib.MeasureTheory.OuterMeasure.munroeMethodII_meshDelta_isMetricOuterMeasure`,
  `PaperLib.MeasureTheory.OuterMeasure.exists_not_isMetric_methodIOuterMeasure`
- `PaperLib.MeasureTheory.OuterMeasure.dyadicNetOuterMeasure`,
  `PaperLib.MeasureTheory.OuterMeasure.dyadicNetMeasure`,
  `PaperLib.MeasureTheory.OuterMeasure.dyadicNetMeasure_biLipschitz_hausdorffOuter`,
  `PaperLib.MeasureTheory.OuterMeasure.dyadicNetMeasure_biLipschitz_hausdorffOuter_euclidean`
- `PaperLib.MeasureTheory.OuterMeasure.frostmanLemma_compactPosHausdorff_ballGrowth`,
  `PaperLib.MeasureTheory.OuterMeasure.frostmanLemma_compactPosHausdorff_ballGrowth_pi`,
  `PaperLib.MeasureTheory.OuterMeasure.frostmanLemma_compactPosHausdorff_ballGrowth_real`,
  `PaperLib.MeasureTheory.OuterMeasure.frostmanLemma_compact_isFrostmanMeasure`
- `PaperLib.MeasureTheory.OuterMeasure.cantorUniformMeasure`,
  `PaperLib.MeasureTheory.OuterMeasure.middleThirdCantor_log2DivLog3_frostman_wit`,
  `PaperLib.MeasureTheory.OuterMeasure.not_hausdorffMeasure_pos_cantorSet_gt`

## Source correspondence

Corresponds 1-to-1 to the paired `DyadicFrostmanHausdorff.tex` outline
(Sections `\ref{sec:dfh_overview}`–`\ref{subsec:dfh_cantor}`), following Rogers
(*Hausdorff Measures*), Munroe (*Introduction to Measure and Integration*), and Mattila
(*Geometry of Sets and Measures in Euclidean Spaces*).
-/

public section

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal MeasureTheory

namespace PaperLib.MeasureTheory.OuterMeasure

/-! ### 1. Rogers–Munroe Method I & Method II Outer Measures -/

section MethodI

private noncomputable def methodIGauge {X : Type*} (τ : Set X → ℝ≥0∞) (ℱ : Set (Set X))
    (S : Set X) : ℝ≥0∞ :=
  ⨆ (_ : S.Nonempty), ⨅ (_ : S ∈ ℱ), τ S

private lemma methodIGauge_empty {X : Type*} (τ : Set X → ℝ≥0∞) (ℱ : Set (Set X)) :
    methodIGauge τ ℱ ∅ = 0 := by
  simp [methodIGauge]

/-- **Rogers–Munroe Method I outer measure** generated by a gauge `τ : Set X → ℝ≥0∞` on a
covering family `ℱ : Set (Set X)` via `OuterMeasure.ofFunction`. -/
noncomputable def methodIOuterMeasure {X : Type*} (τ : Set X → ℝ≥0∞)
    (ℱ : Set (Set X)) : OuterMeasure X :=
  OuterMeasure.ofFunction (methodIGauge τ ℱ) (methodIGauge_empty τ ℱ)

/-- Definitional unfolding of `methodIOuterMeasure`. -/
theorem methodIOuterMeasure_def {X : Type*} (τ : Set X → ℝ≥0∞) (ℱ : Set (Set X)) :
    methodIOuterMeasure τ ℱ =
      OuterMeasure.ofFunction (fun S ↦ ⨆ (_ : S.Nonempty), ⨅ (_ : S ∈ ℱ), τ S)
        (by simp) := by
  rfl

/-- Explicit infimum formula for `methodIOuterMeasure` over countable covers by sets in
`ℱ ∪ {∅}`. -/
theorem methodIOuterMeasure_apply {X : Type*} (τ : Set X → ℝ≥0∞) (ℱ : Set (Set X))
    (E : Set X) :
    methodIOuterMeasure τ ℱ E =
      ⨅ (t : ℕ → Set X) (_ : ∀ n, t n = ∅ ∨ t n ∈ ℱ) (_ : E ⊆ ⋃ n, t n),
        ∑' n, ⨆ (_ : (t n).Nonempty), τ (t n) := by
  have htop : ∀ S : Set X, ¬ (S = ∅ ∨ S ∈ ℱ) → methodIGauge τ ℱ S = ∞ := by
    intro S hS
    rw [not_or] at hS
    have hne : S.Nonempty := nonempty_iff_ne_empty.mpr hS.1
    simp [methodIGauge, hne, hS.2]
  rw [methodIOuterMeasure, OuterMeasure.ofFunction_eq_iInf_mem _ _ htop E]
  refine surjective_id.iInf_congr _ fun t ↦
    iInf_congr_Prop Iff.rfl fun ht ↦
      iInf_congr_Prop Iff.rfl fun _ ↦ ?_
  refine tsum_congr fun n ↦ ?_
  rcases ht n with h0 | hn
  · simp [methodIGauge, h0]
  · simp [methodIGauge, hn]

/-- Characterization of outer measures bounded above by `methodIOuterMeasure τ ℱ`. -/
theorem le_methodIOuterMeasure {X : Type*} {τ : Set X → ℝ≥0∞} {ℱ : Set (Set X)}
    {μ : OuterMeasure X} :
    μ ≤ methodIOuterMeasure τ ℱ ↔ ∀ S ∈ ℱ, μ S ≤ τ S := by
  rw [methodIOuterMeasure, OuterMeasure.le_ofFunction]
  constructor
  · intro h S hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · simpa [methodIGauge, hne, hS] using h S
  · intro h S
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · by_cases hS : S ∈ ℱ
      · simpa [methodIGauge, hne, hS] using h S hS
      · simp [methodIGauge, hne, hS]

/-- Every set `S ∈ ℱ` has Method I outer measure at most `τ S`. -/
theorem methodIOuterMeasure_le_of_mem {X : Type*} (τ : Set X → ℝ≥0∞) {ℱ : Set (Set X)}
    {S : Set X} (hS : S ∈ ℱ) :
    methodIOuterMeasure τ ℱ S ≤ τ S :=
  le_methodIOuterMeasure.mp le_rfl S hS

/-- Method I outer measure is antitone in the covering family `ℱ`. -/
theorem methodIOuterMeasure_mono_family {X : Type*} (τ : Set X → ℝ≥0∞)
    {ℱ₁ ℱ₂ : Set (Set X)} (hℱ : ℱ₁ ⊆ ℱ₂) :
    methodIOuterMeasure τ ℱ₂ ≤ methodIOuterMeasure τ ℱ₁ :=
  le_methodIOuterMeasure.mpr fun _ hS ↦ methodIOuterMeasure_le_of_mem τ (hℱ hS)

/-- Method I outer measure is monotone in the gauge `τ` on `ℱ`. -/
theorem methodIOuterMeasure_mono_gauge {X : Type*} {τ₁ τ₂ : Set X → ℝ≥0∞}
    {ℱ : Set (Set X)} (hτ : ∀ S ∈ ℱ, τ₁ S ≤ τ₂ S) :
    methodIOuterMeasure τ₁ ℱ ≤ methodIOuterMeasure τ₂ ℱ :=
  le_methodIOuterMeasure.mpr fun S hS ↦ (methodIOuterMeasure_le_of_mem τ₁ hS).trans (hτ S hS)

end MethodI

section MethodII

variable {X : Type*}

/-- **Mesh-`δ` Method I pre-outer measure**, restricting the covering family `ℱ` to sets of
extended diameter at most `δ`. -/
noncomputable def methodIPreOuterMeasure [PseudoEMetricSpace X] (τ : Set X → ℝ≥0∞)
    (ℱ : Set (Set X)) (δ : ℝ≥0∞) : OuterMeasure X :=
  methodIOuterMeasure τ {S ∈ ℱ | Metric.ediam S ≤ δ}

/-- Definitional unfolding of `methodIPreOuterMeasure`. -/
theorem methodIPreOuterMeasure_def [PseudoEMetricSpace X] (τ : Set X → ℝ≥0∞)
    (ℱ : Set (Set X)) (δ : ℝ≥0∞) :
    methodIPreOuterMeasure τ ℱ δ = methodIOuterMeasure τ {S ∈ ℱ | Metric.ediam S ≤ δ} := by
  rfl

/-- `methodIPreOuterMeasure τ ℱ` is antitone in the mesh parameter `δ`. -/
theorem methodIPreOuterMeasure_antitone [PseudoEMetricSpace X] (τ : Set X → ℝ≥0∞)
    (ℱ : Set (Set X)) :
    Antitone (methodIPreOuterMeasure τ ℱ) := by
  intro _ _ hδ
  exact methodIOuterMeasure_mono_family τ fun _ hS ↦ ⟨hS.1, hS.2.trans hδ⟩

/-- **Rogers–Munroe Method II outer measure**, obtained as the supremum of `δ`-mesh Method I
pre-outer measures over `δ > 0`. -/
noncomputable def munroeMethodIIOuterMeasure [PseudoEMetricSpace X] (τ : Set X → ℝ≥0∞)
    (ℱ : Set (Set X)) : OuterMeasure X :=
  ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), methodIPreOuterMeasure τ ℱ δ

/-- Definitional unfolding of `munroeMethodIIOuterMeasure`. -/
theorem munroeMethodIIOuterMeasure_def [PseudoEMetricSpace X] (τ : Set X → ℝ≥0∞)
    (ℱ : Set (Set X)) :
    munroeMethodIIOuterMeasure τ ℱ =
      ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), methodIPreOuterMeasure τ ℱ δ := by
  rfl

/-- Pointwise evaluation formula for `munroeMethodIIOuterMeasure`. -/
theorem munroeMethodIIOuterMeasure_apply [PseudoEMetricSpace X] (τ : Set X → ℝ≥0∞)
    (ℱ : Set (Set X)) (E : Set X) :
    munroeMethodIIOuterMeasure τ ℱ E =
      ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), methodIPreOuterMeasure τ ℱ δ E := by
  simp [munroeMethodIIOuterMeasure_def]

/-- Sequential mesh `δ = n⁻¹` characterization of `munroeMethodIIOuterMeasure`. -/
theorem munroeMethodIIOuterMeasure_eq_iSup_nat [PseudoEMetricSpace X] (τ : Set X → ℝ≥0∞)
    (ℱ : Set (Set X)) :
    munroeMethodIIOuterMeasure τ ℱ =
      ⨆ n : ℕ, methodIPreOuterMeasure τ ℱ (n : ℝ≥0∞)⁻¹ := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun δ hδ ↦ ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
    exact le_iSup_of_le n (methodIPreOuterMeasure_antitone τ ℱ hn.le)
  · refine iSup_le fun n ↦ ?_
    have hpos : (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)
    exact le_iSup₂_of_le (n : ℝ≥0∞)⁻¹ hpos le_rfl

/-- As `δ → 0⁺`, `methodIPreOuterMeasure τ ℱ δ E` converges to
`munroeMethodIIOuterMeasure τ ℱ E`. -/
theorem tendsto_methodIPreOuterMeasure_nhdsWithin_zero [PseudoEMetricSpace X]
    (τ : Set X → ℝ≥0∞) (ℱ : Set (Set X)) (E : Set X) :
    Tendsto (fun δ ↦ methodIPreOuterMeasure τ ℱ δ E) (𝓝[>] 0)
      (𝓝 (munroeMethodIIOuterMeasure τ ℱ E)) := by
  rw [← tendsto_comp_coe_Ioi_atBot]
  simp only [munroeMethodIIOuterMeasure_apply, iSup_subtype']
  exact tendsto_atBot_iSup fun _ _ hδ ↦ methodIPreOuterMeasure_antitone τ ℱ hδ E

/-- On any Borel extended metric space, the Method II outer measure generated by `Set.univ`
and `S ↦ Metric.ediam S ^ s` coincides with `s`-dimensional Hausdorff measure `μH[s]`. -/
theorem munroeMethodII_eq_hausdorffMeasure [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (s : ℝ) (E : Set X) :
    munroeMethodIIOuterMeasure (fun S ↦ Metric.ediam S ^ s) Set.univ E = μH[s] E := by
  rw [munroeMethodIIOuterMeasure_apply, Measure.hausdorffMeasure_apply]
  refine iSup_congr fun δ ↦ iSup_congr fun _ ↦ ?_
  rw [methodIPreOuterMeasure_def, methodIOuterMeasure_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun t hEt ↦ le_iInf fun hdiam ↦ ?_
    exact iInf_le_of_le t (iInf_le_of_le (fun n ↦ Or.inr ⟨mem_univ _, hdiam n⟩)
      (iInf_le_of_le hEt le_rfl))
  · refine le_iInf₂ fun t ht ↦ le_iInf fun hEt ↦ ?_
    have hdiam : ∀ n, Metric.ediam (t n) ≤ δ := fun n ↦ by
      rcases ht n with h0 | h1
      · simp [h0]
      · exact h1.2
    exact iInf_le_of_le t (iInf_le_of_le hEt (iInf_le_of_le hdiam le_rfl))

/-- **Carathéodory additivity on separated sets**: on any extended pseudometric space,
`munroeMethodIIOuterMeasure` is additive on metric separated pairs of sets. -/
theorem munroeMethodII_separated_union_add [PseudoEMetricSpace X] (τ : Set X → ℝ≥0∞)
    (ℱ : Set (Set X)) {A B : Set X} (hAB : Metric.AreSeparated A B) :
    munroeMethodIIOuterMeasure τ ℱ (A ∪ B) =
      munroeMethodIIOuterMeasure τ ℱ A + munroeMethodIIOuterMeasure τ ℱ B := by
  obtain ⟨r, hr0, hr⟩ := hAB
  rw [← pos_iff_ne_zero] at hr0
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_methodIPreOuterMeasure_nhdsWithin_zero τ ℱ (A ∪ B))
    ((tendsto_methodIPreOuterMeasure_nhdsWithin_zero τ ℱ A).add
      (tendsto_methodIPreOuterMeasure_nhdsWithin_zero τ ℱ B)) ?_
  filter_upwards [Ioo_mem_nhdsGT hr0] with δ hδ
  rw [methodIPreOuterMeasure_def, methodIOuterMeasure]
  refine OuterMeasure.ofFunction_union_of_top_of_nonempty_inter fun u ⟨x, hxA, hxu⟩ ⟨y, hyB,
    hyu⟩ ↦ ?_
  have hlt : δ < Metric.ediam u :=
    hδ.2.trans_le ((hr x hxA y hyB).trans (Metric.edist_le_ediam_of_mem hxu hyu))
  have hne : u.Nonempty := ⟨x, hxu⟩
  simp [methodIGauge, hne, hlt.not_ge]

/-- **Carathéodory metric criterion**: every Method II outer measure on an extended metric
space is a metric outer measure. -/
theorem munroeMethodII_meshDelta_isMetricOuterMeasure [EMetricSpace X]
    (τ : Set X → ℝ≥0∞) (ℱ : Set (Set X)) :
    (munroeMethodIIOuterMeasure τ ℱ).IsMetric :=
  fun _ _ hAB ↦ munroeMethodII_separated_union_add τ ℱ hAB

/-- Every Borel subset of an extended metric space is Carathéodory measurable with respect to
`munroeMethodIIOuterMeasure τ ℱ`. -/
theorem munroeMethodII_borel_le_caratheodory [EMetricSpace X] (τ : Set X → ℝ≥0∞)
    (ℱ : Set (Set X)) :
    borel X ≤ (munroeMethodIIOuterMeasure τ ℱ).caratheodory :=
  (munroeMethodII_meshDelta_isMetricOuterMeasure τ ℱ).borel_le_caratheodory

private lemma exists_borel_superset_le_methodIPre [EMetricSpace X] (τ : Set X → ℝ≥0∞)
    (ℱ : Set (Set X)) (hℱ : ∀ S ∈ ℱ, @MeasurableSet X (borel X) S) (δ : ℝ≥0∞) (E : Set X) :
    ∃ B : Set X, E ⊆ B ∧ @MeasurableSet X (borel X) B ∧
      methodIPreOuterMeasure τ ℱ δ B ≤ methodIPreOuterMeasure τ ℱ δ E := by
  classical
  set m := methodIPreOuterMeasure τ ℱ δ
  by_cases htop : m E = ⊤
  · exact ⟨Set.univ, subset_univ E, @MeasurableSet.univ X (borel X), htop ▸ le_top⟩
  have hcov : ∀ k : ℕ, ∃ t : ℕ → Set X,
      (∀ i, t i = ∅ ∨ (t i ∈ ℱ ∧ Metric.ediam (t i) ≤ δ)) ∧
      E ⊆ ⋃ i, t i ∧
      ∑' i, (⨆ _ : (t i).Nonempty, τ (t i)) < m E + ((k : ℝ≥0∞) + 1)⁻¹ := by
    intro k
    have hlt : ⨅ (t : ℕ → Set X) (_ : ∀ i, t i = ∅ ∨ t i ∈ {S ∈ ℱ | Metric.ediam S ≤ δ})
        (_ : E ⊆ ⋃ i, t i), ∑' i, ⨆ (_ : (t i).Nonempty), τ (t i) <
        m E + ((k : ℝ≥0∞) + 1)⁻¹ := by
      rw [← methodIOuterMeasure_apply, ← methodIPreOuterMeasure_def]
      exact ENNReal.lt_add_right htop (ENNReal.inv_ne_zero.mpr (by simp))
    obtain ⟨t, hlt1⟩ := iInf_lt_iff.mp hlt
    obtain ⟨ht_mem, hlt2⟩ := iInf_lt_iff.mp hlt1
    obtain ⟨htE, htsum⟩ := iInf_lt_iff.mp hlt2
    exact ⟨t, ht_mem, htE, htsum⟩
  choose t ht_mem htE htsum using hcov
  let B : Set X := ⋂ k : ℕ, ⋃ i : ℕ, t k i
  refine ⟨B, subset_iInter fun k ↦ htE k, ?_, ?_⟩
  · refine @MeasurableSet.iInter X ℕ (borel X) _ _ fun k ↦
      @MeasurableSet.iUnion X ℕ (borel X) _ _ fun i ↦ ?_
    rcases ht_mem k i with h0 | h1
    · exact h0 ▸ @MeasurableSet.empty X (borel X)
    · exact hℱ _ h1.1
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_pos.mpr hε).ne'
    have hk1 : ((k : ℝ≥0∞) + 1)⁻¹ ≤ ε := by
      refine le_trans ?_ hk.le
      rw [ENNReal.inv_le_inv]
      exact le_add_of_nonneg_right zero_le_one
    calc m B ≤ m (⋃ i, t k i) := m.mono (iInter_subset _ k)
      _ ≤ ∑' i, m (t k i) := measure_iUnion_le _
      _ ≤ ∑' i, ⨆ (_ : (t k i).Nonempty), τ (t k i) := by
          refine tsum_le_tsum fun i ↦ ?_
          rcases ht_mem k i with h0 | h1
          · simp [h0]
          · rcases (t k i).eq_empty_or_nonempty with hemp | hne
            · simp [hemp]
            · simp only [hne, ciSup_pos]
              exact methodIOuterMeasure_le_of_mem τ h1
      _ ≤ m E + ((k : ℝ≥0∞) + 1)⁻¹ := (htsum k).le
      _ ≤ m E + (ε : ℝ≥0∞) := by gcongr

/-- **Borel regularity of Method II outer measures**: if every set in `ℱ` is Borel
measurable, then every Borel set is Carathéodory measurable and every set `E ⊆ X` admits a
Borel superset `B ⊇ E` of equal Method II outer measure. -/
theorem munroeMethodII_isBorelRegular [EMetricSpace X] (τ : Set X → ℝ≥0∞) (ℱ : Set (Set X))
    (hℱ : ∀ S ∈ ℱ, @MeasurableSet X (borel X) S) :
    borel X ≤ (munroeMethodIIOuterMeasure τ ℱ).caratheodory ∧
      ∀ E : Set X, ∃ B : Set X, E ⊆ B ∧ @MeasurableSet X (borel X) B ∧
        munroeMethodIIOuterMeasure τ ℱ B = munroeMethodIIOuterMeasure τ ℱ E := by
  refine ⟨munroeMethodII_borel_le_caratheodory τ ℱ, fun E ↦ ?_⟩
  choose B hEB hBm hBle using
    fun n : ℕ ↦ exists_borel_superset_le_methodIPre τ ℱ hℱ (n : ℝ≥0∞)⁻¹ E
  refine ⟨⋂ n : ℕ, B n, subset_iInter hEB, @MeasurableSet.iInter X ℕ (borel X) _ _ hBm, ?_⟩
  refine le_antisymm ?_ ((munroeMethodIIOuterMeasure τ ℱ).mono (subset_iInter hEB))
  conv_lhs =>
    rw [munroeMethodIIOuterMeasure_eq_iSup_nat, MeasureTheory.OuterMeasure.iSup_apply]
  refine iSup_le fun n ↦ ?_
  have hpos : (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)
  calc methodIPreOuterMeasure τ ℱ (n : ℝ≥0∞)⁻¹ (⋂ m, B m)
      ≤ methodIPreOuterMeasure τ ℱ (n : ℝ≥0∞)⁻¹ (B n) :=
        (methodIPreOuterMeasure τ ℱ (n : ℝ≥0∞)⁻¹).mono (iInter_subset _ n)
    _ ≤ methodIPreOuterMeasure τ ℱ (n : ℝ≥0∞)⁻¹ E := hBle n
    _ ≤ munroeMethodIIOuterMeasure τ ℱ E := by
        rw [munroeMethodIIOuterMeasure_apply]
        exact le_iSup₂_of_le (n : ℝ≥0∞)⁻¹ hpos le_rfl

/-- Trimming `munroeMethodIIOuterMeasure τ ℱ` with respect to `borel X` leaves it unchanged
whenever every set in `ℱ` is Borel measurable. -/
theorem munroeMethodII_trim_eq [EMetricSpace X] (τ : Set X → ℝ≥0∞) (ℱ : Set (Set X))
    (hℱ : ∀ S ∈ ℱ, @MeasurableSet X (borel X) S) :
    @MeasureTheory.OuterMeasure.trim X (borel X) (munroeMethodIIOuterMeasure τ ℱ) =
      munroeMethodIIOuterMeasure τ ℱ := by
  refine le_antisymm (fun E ↦ ?_) (@MeasureTheory.OuterMeasure.le_trim X (borel X) _)
  obtain ⟨_, hEB, hBm, hmB⟩ := (munroeMethodII_isBorelRegular τ ℱ hℱ).2 E
  rw [@MeasureTheory.OuterMeasure.trim_eq_iInf X (borel X)]
  exact iInf₂_le_of_le _ hEB (iInf_le_of_le hBm hmB.le)

/-- **Non-metric Method I counterexample**: on `ℝ`, Method I outer measure with constant gauge `1`
over `Set.univ` is not a metric outer measure (`μ ({0} ∪ {2}) = 1 ≠ 2 = μ {0} + μ {2}`). -/
theorem exists_not_isMetric_methodIOuterMeasure :
    ∃ (τ : Set ℝ → ℝ≥0∞) (ℱ : Set (Set ℝ)), ¬ (methodIOuterMeasure τ ℱ).IsMetric := by
  refine ⟨fun _ ↦ 1, Set.univ, fun hm ↦ ?_⟩
  let μ := methodIOuterMeasure (fun _ : Set ℝ ↦ (1 : ℝ≥0∞)) Set.univ
  have hval : ∀ E : Set ℝ, E.Nonempty → μ E = 1 := fun E ⟨x, hx⟩ ↦ by
    refine le_antisymm (methodIOuterMeasure_le_of_mem _ (mem_univ E)) ?_
    rw [methodIOuterMeasure_apply]
    refine le_iInf₂ fun t _ ↦ le_iInf fun hEt ↦ ?_
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hEt hx)
    have hne : (t n).Nonempty := ⟨x, hn⟩
    exact (le_tsum _ n).trans' (by simp [hne])
  have hsep : Metric.AreSeparated ({0} : Set ℝ) {2} :=
    ⟨1, one_ne_zero, fun x hx y hy ↦ by
      rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy, edist_dist, Real.dist_eq]
      norm_num⟩
  have hadd := hm {0} {2} hsep
  rw [hval _ ⟨0, by simp⟩, hval _ ⟨0, rfl⟩, hval _ ⟨2, rfl⟩] at hadd
  norm_num at hadd

end MethodII

/-! ### 2. Dyadic Net Outer Measure & Bi-Lipschitz Comparability -/

section DyadicNet

/-- The family of all dyadic boxes `∏ i, [(m i) * 2^k, (m i + 1) * 2^k)` in `ι → ℝ`,
which coincides with `TauCeti.dyadicCube k m`. -/
private def dyadicBoxFamily (ι : Type*) : Set (Set (ι → ℝ)) :=
  {Q : Set (ι → ℝ) |
    ∃ (k : ℤ) (m : ι → ℤ),
      Q = Set.univ.pi fun i ↦ Set.Ico ((m i : ℝ) * 2 ^ k) ((m i + 1) * 2 ^ k)}

private lemma dyadicBoxFamily_eq_dyadicCube (ι : Type*) :
    dyadicBoxFamily ι =
      {Q : Set (ι → ℝ) | ∃ (k : ℤ) (m : ι → ℤ), Q = TauCeti.dyadicCube k m} := by
  ext Q
  simp only [dyadicBoxFamily, mem_ofPred_eq, TauCeti.dyadicCube_eq_pi]

/-- **Dyadic net outer measure** on `ι → ℝ`, defined as the Rogers–Munroe Method II outer
measure over the family of all dyadic cubes with weight `Metric.ediam Q ^ s`. -/
noncomputable def dyadicNetOuterMeasure (ι : Type*) [Fintype ι] (s : ℝ) :
    MeasureTheory.OuterMeasure (ι → ℝ) :=
  munroeMethodIIOuterMeasure (fun Q : Set (ι → ℝ) ↦ Metric.ediam Q ^ s)
    (dyadicBoxFamily ι)

/-- Definitional unfolding of `dyadicNetOuterMeasure`. -/
theorem dyadicNetOuterMeasure_def (ι : Type*) [Fintype ι] (s : ℝ) :
    dyadicNetOuterMeasure ι s =
      munroeMethodIIOuterMeasure (fun Q : Set (ι → ℝ) ↦ Metric.ediam Q ^ s)
        {Q : Set (ι → ℝ) |
          ∃ (k : ℤ) (m : ι → ℤ),
            Q = Set.univ.pi fun i ↦ Set.Ico ((m i : ℝ) * 2 ^ k) ((m i + 1) * 2 ^ k)} := by
  rfl

/-- `dyadicNetOuterMeasure ι s` is a metric outer measure. -/
theorem dyadicNetOuterMeasure_isMetric (ι : Type*) [Fintype ι] (s : ℝ) :
    (dyadicNetOuterMeasure ι s).IsMetric :=
  munroeMethodII_meshDelta_isMetricOuterMeasure _ _

/-- `dyadicNetOuterMeasure ι s` is Borel regular: every Borel set is Carathéodory measurable
and every subset admits a Borel superset of equal outer measure. -/
theorem dyadicNetOuterMeasure_isBorelRegular (ι : Type*) [Fintype ι] (s : ℝ) :
    borel (ι → ℝ) ≤ (dyadicNetOuterMeasure ι s).caratheodory ∧
      ∀ E : Set (ι → ℝ), ∃ B : Set (ι → ℝ), E ⊆ B ∧ @MeasurableSet (ι → ℝ) (borel (ι → ℝ)) B ∧
        dyadicNetOuterMeasure ι s B = dyadicNetOuterMeasure ι s E := by
  refine munroeMethodII_isBorelRegular _ _ ?_
  rw [dyadicBoxFamily_eq_dyadicCube]
  rintro Q ⟨k, m, rfl⟩
  rw [← BorelSpace.measurable_eq (α := ι → ℝ)]
  exact TauCeti.measurableSet_dyadicCube k m

/-- **Dyadic net Borel measure** on `ι → ℝ`, induced from `dyadicNetOuterMeasure ι s`. -/
noncomputable def dyadicNetMeasure (ι : Type*) [Fintype ι] (s : ℝ) : Measure (ι → ℝ) :=
  (dyadicNetOuterMeasure ι s).toMeasure
    (by
      rw [BorelSpace.measurable_eq (α := ι → ℝ)]
      exact (dyadicNetOuterMeasure_isMetric ι s).borel_le_caratheodory)

/-- Definitional unfolding of `dyadicNetMeasure`. -/
theorem dyadicNetMeasure_def (ι : Type*) [Fintype ι] (s : ℝ) :
    dyadicNetMeasure ι s =
      (dyadicNetOuterMeasure ι s).toMeasure
        (by
          rw [BorelSpace.measurable_eq (α := ι → ℝ)]
          exact (dyadicNetOuterMeasure_isMetric ι s).borel_le_caratheodory) := by
  rfl

/-- On every subset `E : Set (ι → ℝ)`, `dyadicNetMeasure ι s E` equals
`dyadicNetOuterMeasure ι s E`. -/
@[simp]
theorem dyadicNetMeasure_apply (ι : Type*) [Fintype ι] (s : ℝ) (E : Set (ι → ℝ)) :
    dyadicNetMeasure ι s E = dyadicNetOuterMeasure ι s E := by
  have htrim :
      @MeasureTheory.OuterMeasure.trim (ι → ℝ) (borel (ι → ℝ)) (dyadicNetOuterMeasure ι s) =
      dyadicNetOuterMeasure ι s := by
    refine munroeMethodII_trim_eq _ _ ?_
    rw [dyadicBoxFamily_eq_dyadicCube]
    rintro Q ⟨k, m, rfl⟩
    rw [← BorelSpace.measurable_eq (α := ι → ℝ)]
    exact TauCeti.measurableSet_dyadicCube k m
  have htrim_eq : (dyadicNetMeasure ι s).toOuterMeasure = dyadicNetOuterMeasure ι s := by
    rw [dyadicNetMeasure_def, toMeasure_toOuterMeasure]
    convert htrim
    exact BorelSpace.measurable_eq (α := ι → ℝ)
  exact DFunLike.congr_fun htrim_eq E

/-- Hausdorff measure `μH[s]` is bounded above by `dyadicNetOuterMeasure ι s`. -/
theorem hausdorffMeasure_le_dyadicNetOuterMeasure {ι : Type*} [Fintype ι] (s : ℝ)
    (E : Set (ι → ℝ)) :
    μH[s] E ≤ dyadicNetOuterMeasure ι s E := by
  rw [← munroeMethodII_eq_hausdorffMeasure s E, dyadicNetOuterMeasure,
    munroeMethodIIOuterMeasure_apply, munroeMethodIIOuterMeasure_apply]
  refine iSup₂_le fun δ hδ ↦ ?_
  rw [methodIPreOuterMeasure_def]
  refine (methodIOuterMeasure_mono_family _
    (show {S ∈ dyadicBoxFamily ι | Metric.ediam S ≤ δ} ⊆
        {S ∈ (Set.univ : Set (Set (ι → ℝ))) | Metric.ediam S ≤ δ} from
      fun _ hQ ↦ ⟨mem_univ _, hQ.2⟩) E).trans ?_
  rw [← methodIPreOuterMeasure_def]
  exact le_iSup₂ (f := fun r (_ : 0 < r) ↦
    methodIPreOuterMeasure (fun Q : Set (ι → ℝ) ↦ Metric.ediam Q ^ s)
      (dyadicBoxFamily ι) r E) δ hδ

private lemma ediam_dyadicCube {ι : Type*} [Fintype ι] [Nonempty ι] (k : ℤ) (m : ι → ℤ) :
    Metric.ediam (TauCeti.dyadicCube k m) = ENNReal.ofReal ((2 : ℝ) ^ k) := by
  refine le_antisymm ?_ ?_
  · refine Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
    exact (TauCeti.dist_lt_of_mem_dyadicCube hx hy).le
  · rw [← Metric.ediam_closure, TauCeti.closure_dyadicCube]
    let x₀ : ι → ℝ := fun i ↦ (m i : ℝ) * 2 ^ k
    let x₁ : ι → ℝ := fun i ↦ ((m i : ℝ) + 1) * 2 ^ k
    have hx₀ : x₀ ∈ Metric.closedBall (fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k) (2 ^ k / 2) := by
      rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
      intro i
      rw [Real.dist_eq]
      have hdiff : x₀ i - ((m i : ℝ) + 2⁻¹) * 2 ^ k = -(2 ^ k / 2) := by simp [x₀]; ring
      rw [hdiff, abs_neg, abs_of_pos (by positivity)]
    have hx₁ : x₁ ∈ Metric.closedBall (fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k) (2 ^ k / 2) := by
      rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
      intro i
      rw [Real.dist_eq]
      have hdiff : x₁ i - ((m i : ℝ) + 2⁻¹) * 2 ^ k = 2 ^ k / 2 := by simp [x₁]; ring
      rw [hdiff, abs_of_pos (by positivity)]
    let i₀ : ι := Classical.arbitrary ι
    have hdist : (2 : ℝ) ^ k ≤ dist x₀ x₁ := by
      calc (2 : ℝ) ^ k = |x₀ i₀ - x₁ i₀| := by
            have hsub : x₀ i₀ - x₁ i₀ = -(2 ^ k) := by simp [x₀, x₁]; ring
            rw [hsub, abs_neg, abs_of_pos (by positivity)]
        _ = dist (x₀ i₀) (x₁ i₀) := (Real.dist_eq _ _).symm
        _ ≤ dist x₀ x₁ := dist_le_pi_dist x₀ x₁ i₀
    calc ENNReal.ofReal ((2 : ℝ) ^ k) ≤ ENNReal.ofReal (dist x₀ x₁) :=
          ENNReal.ofReal_le_ofReal hdist
      _ = edist x₀ x₁ := (edist_dist x₀ x₁).symm
      _ ≤ Metric.ediam (Metric.closedBall (fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k) (2 ^ k / 2)) :=
          Metric.edist_le_ediam_of_mem hx₀ hx₁

private lemma exists_zpow_le_lt {r : ℝ} (hr : 0 < r) :
    ∃ k : ℤ, (2 : ℝ) ^ k ≤ r ∧ r < (2 : ℝ) ^ (k + 1) := by
  let k : ℤ := ⌊Real.logb 2 r⌋
  refine ⟨k, ?_, ?_⟩
  · have hle : (k : ℝ) ≤ Real.logb 2 r := Int.floor_le _
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_intCast 2 k).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 r) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      _ = r := Real.rpow_logb (by norm_num) (by norm_num) hr
  · have hlt : Real.logb 2 r < (k : ℝ) + 1 := Int.lt_floor_add_one _
    calc r = (2 : ℝ) ^ (Real.logb 2 r) := (Real.rpow_logb (by norm_num) (by norm_num) hr).symm
      _ < (2 : ℝ) ^ ((k : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
      _ = (2 : ℝ) ^ (k + 1) := by rw [← Real.rpow_intCast 2 (k + 1)]; norm_cast

private lemma subset_biUnion_five_pow_dyadicCube_of_dist_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {k : ℤ} {x₀ : ι → ℝ}
    (hdiam : ∀ y ∈ U, dist y x₀ < (2 : ℝ) ^ (k + 1)) :
    let m₀ := TauCeti.dyadicIndex k x₀
    let I : Finset (ι → ℤ) := Fintype.piFinset fun i ↦ Finset.Icc (m₀ i - 2) (m₀ i + 2)
    I.card ≤ 5 ^ Fintype.card ι ∧ U ⊆ ⋃ m ∈ I, TauCeti.dyadicCube k m := by
  intro m₀ I
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  refine ⟨?_, fun y hy ↦ ?_⟩
  · dsimp only [I]
    rw [Fintype.card_piFinset]
    calc ∏ i : ι, (Finset.Icc (m₀ i - 2) (m₀ i + 2)).card
        = ∏ _i : ι, 5 := Finset.prod_congr rfl fun i _ ↦ by
            rw [Int.card_Icc]; omega
      _ = 5 ^ Fintype.card ι := by simp
      _ ≤ 5 ^ Fintype.card ι := le_rfl
  · refine mem_iUnion₂.mpr ⟨TauCeti.dyadicIndex k y, ?_, TauCeti.mem_dyadicCube_dyadicIndex k y⟩
    dsimp only [I]
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hx₀m := (TauCeti.dyadicCube_eq_pi k m₀ ▸
      TauCeti.mem_dyadicCube_dyadicIndex k x₀) i (mem_univ i)
    have hdist : |y i - x₀ i| < 2 * (2 : ℝ) ^ k := by
      have h1 := (dist_le_pi_dist y x₀ i).trans_lt (hdiam y hy)
      rwa [Real.dist_eq, zpow_add_one₀ two_ne_zero, mul_comm _ 2] at h1
    rw [abs_sub_lt_iff] at hdist
    have hym := (TauCeti.dyadicCube_eq_pi k (TauCeti.dyadicIndex k y) ▸
      TauCeti.mem_dyadicCube_dyadicIndex k y) i (mem_univ i)
    have hlow : ((m₀ i - 2 : ℤ) : ℝ) * (2 : ℝ) ^ k <
        ((TauCeti.dyadicIndex k y i : ℤ) + 1 : ℝ) * (2 : ℝ) ^ k := by
      push_cast
      linarith [hx₀m.1, hdist.2, hym.2]
    have hup : (TauCeti.dyadicIndex k y i : ℝ) * (2 : ℝ) ^ k <
        ((m₀ i + 3 : ℤ) : ℝ) * (2 : ℝ) ^ k := by
      push_cast
      linarith [hx₀m.2, hdist.1, hym.1]
    have hlow_int : m₀ i - 2 < TauCeti.dyadicIndex k y i + 1 := by
      exact_mod_cast (mul_lt_mul_iff_left₀ h2pos).mp hlow
    have hup_int : TauCeti.dyadicIndex k y i < m₀ i + 3 := by
      exact_mod_cast (mul_lt_mul_iff_left₀ h2pos).mp hup
    omega

private lemma methodIPre_dyadic_singleton_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {s : ℝ} (hs : 0 ≤ s) {δ : ℝ≥0∞} (hδ : 0 < δ) (x : ι → ℝ) :
    methodIPreOuterMeasure (fun Q : Set (ι → ℝ) ↦ Metric.ediam Q ^ s)
        (dyadicBoxFamily ι) δ {x} ≤
      (5 : ℝ≥0∞) ^ Fintype.card ι * (Metric.ediam ({x} : Set (ι → ℝ)) ^ s) := by
  set m := methodIPreOuterMeasure (fun Q : Set (ι → ℝ) ↦ Metric.ediam Q ^ s)
    (dyadicBoxFamily ι) δ
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp only [ENNReal.rpow_zero, mul_one]
    have h2 : ∃ k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ k) ≤ δ := by
      by_cases hδtop : δ = ⊤
      · exact ⟨0, hδtop ▸ le_top⟩
      · obtain ⟨k, hk, _⟩ := exists_zpow_le_lt (ENNReal.toReal_pos hδ.ne' hδtop)
        exact ⟨k, (ENNReal.ofReal_le_ofReal hk).trans_eq (ENNReal.ofReal_toReal hδtop)⟩
    obtain ⟨k, hk⟩ := h2
    let Q := TauCeti.dyadicCube k (TauCeti.dyadicIndex k x)
    have hQ_mem : Q ∈ dyadicBoxFamily ι := by
      rw [dyadicBoxFamily_eq_dyadicCube]
      exact ⟨k, TauCeti.dyadicIndex k x, rfl⟩
    calc m {x} ≤ m Q := m.mono (singleton_subset_iff.mpr (TauCeti.mem_dyadicCube_dyadicIndex k x))
      _ ≤ Metric.ediam Q ^ (0 : ℝ) := methodIOuterMeasure_le_of_mem _
          ⟨hQ_mem, (ediam_dyadicCube k _).le.trans hk⟩
      _ = 1 := by simp
      _ ≤ (5 : ℝ≥0∞) ^ Fintype.card ι := one_le_pow₀ (by norm_num)
  · suffices m {x} = 0 by simp [this]
    rw [← nonpos_iff_eq_zero]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hpow_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ)))) atTop (𝓝 0) := by
      have h1 : (fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ)))) =
          fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ n := by
        ext n
        rw [zpow_neg, zpow_natCast, ← inv_pow, ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      rw [h1]
      exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    have htend : Tendsto (fun n : ℕ ↦ (ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ)))) ^ s) atTop
        (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hs_pos] using
        ((ENNReal.continuous_rpow_const (y := s)).tendsto 0).comp hpow_lim
    have h2 : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ))) ≤ δ := by
      exact hpow_lim.eventually (ge_mem_nhds hδ)
    obtain ⟨n, hn_eps, hn_δ⟩ :=
      ((htend.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hε))).and h2).exists
    let Q := TauCeti.dyadicCube (-(n : ℤ)) (TauCeti.dyadicIndex (-(n : ℤ)) x)
    have hQ_mem : Q ∈ dyadicBoxFamily ι := by
      rw [dyadicBoxFamily_eq_dyadicCube]
      exact ⟨-(n : ℤ), TauCeti.dyadicIndex (-(n : ℤ)) x, rfl⟩
    calc m {x} ≤ m Q :=
          m.mono (singleton_subset_iff.mpr (TauCeti.mem_dyadicCube_dyadicIndex (-(n : ℤ)) x))
      _ ≤ Metric.ediam Q ^ s := methodIOuterMeasure_le_of_mem _
          ⟨hQ_mem, (ediam_dyadicCube _ _).le.trans hn_δ⟩
      _ = (ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ)))) ^ s := by rw [ediam_dyadicCube]
      _ ≤ (ε : ℝ≥0∞) := hn_eps.le

private lemma methodIPre_dyadic_le_of_ediam_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {s : ℝ} (hs : 0 ≤ s) {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδtop : δ ≠ ⊤)
    {U : Set (ι → ℝ)} (hdiam : Metric.ediam U ≤ δ) :
    methodIPreOuterMeasure (fun Q : Set (ι → ℝ) ↦ Metric.ediam Q ^ s)
        (dyadicBoxFamily ι) δ U ≤
      (5 : ℝ≥0∞) ^ Fintype.card ι * (⨆ _ : U.Nonempty, Metric.ediam U ^ s) := by
  classical
  set m := methodIPreOuterMeasure (fun Q : Set (ι → ℝ) ↦ Metric.ediam Q ^ s)
    (dyadicBoxFamily ι) δ
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  simp only [Set.Nonempty.mono subset_rfl ⟨x₀, hx₀⟩, ciSup_pos]
  rcases eq_or_ne (Metric.ediam U) 0 with h0 | hne0
  · have hsub : U = {x₀} := (Metric.ediam_eq_zero_iff.mp h0).eq_singleton_of_mem hx₀
    rw [hsub]
    exact methodIPre_dyadic_singleton_le hs hδ0 x₀
  · have hpos : 0 < Metric.ediam U := pos_iff_ne_zero.mpr hne0
    have hU_top : Metric.ediam U ≠ ⊤ := (hdiam.trans_lt hδtop.lt_top).ne
    have hU_real_pos : 0 < (Metric.ediam U).toReal := ENNReal.toReal_pos hpos.ne' hU_top
    obtain ⟨k, hk_le, hk_lt⟩ := exists_zpow_le_lt hU_real_pos
    have hdist_lt : ∀ y ∈ U, dist y x₀ < (2 : ℝ) ^ (k + 1) := fun y hy ↦ by
      have hed : edist y x₀ ≤ Metric.ediam U := Metric.edist_le_ediam_of_mem hy hx₀
      have hd : dist y x₀ ≤ (Metric.ediam U).toReal := by
        simpa [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using ENNReal.toReal_mono hU_top hed
      exact hd.trans_lt hk_lt
    obtain ⟨hcard, hcov⟩ := subset_biUnion_five_pow_dyadicCube_of_dist_lt hdist_lt
    let m₀ := TauCeti.dyadicIndex k x₀
    let I : Finset (ι → ℤ) := Fintype.piFinset fun i ↦ Finset.Icc (m₀ i - 2) (m₀ i + 2)
    have hQ_diam : ∀ p ∈ I, Metric.ediam (TauCeti.dyadicCube k p) ≤ δ := fun p _ ↦ by
      calc Metric.ediam (TauCeti.dyadicCube k p)
          = ENNReal.ofReal ((2 : ℝ) ^ k) := ediam_dyadicCube k p
        _ ≤ ENNReal.ofReal ((Metric.ediam U).toReal) := ENNReal.ofReal_le_ofReal hk_le
        _ = Metric.ediam U := ENNReal.ofReal_toReal hU_top
        _ ≤ δ := hdiam
    have hQ_pow : ∀ p ∈ I, Metric.ediam (TauCeti.dyadicCube k p) ^ s ≤ Metric.ediam U ^ s :=
      fun p _ ↦ by
        refine ENNReal.rpow_le_rpow ?_ hs
        calc Metric.ediam (TauCeti.dyadicCube k p)
            = ENNReal.ofReal ((2 : ℝ) ^ k) := ediam_dyadicCube k p
          _ ≤ Metric.ediam U :=
              (ENNReal.ofReal_le_ofReal hk_le).trans_eq (ENNReal.ofReal_toReal hU_top)
    have hQ_mem : ∀ p, TauCeti.dyadicCube k p ∈ dyadicBoxFamily ι := fun p ↦ by
      rw [dyadicBoxFamily_eq_dyadicCube]
      exact ⟨k, p, rfl⟩
    calc m U ≤ m (⋃ p ∈ I, TauCeti.dyadicCube k p) := m.mono hcov
      _ ≤ ∑ p ∈ I, m (TauCeti.dyadicCube k p) := measure_biUnion_finset_le I _
      _ ≤ ∑ p ∈ I, Metric.ediam (TauCeti.dyadicCube k p) ^ s :=
          Finset.sum_le_sum fun p hp ↦
            methodIOuterMeasure_le_of_mem _ ⟨hQ_mem p, hQ_diam p hp⟩
      _ ≤ ∑ _p ∈ I, Metric.ediam U ^ s := Finset.sum_le_sum hQ_pow
      _ = (I.card : ℝ≥0∞) * Metric.ediam U ^ s := by simp
      _ ≤ (5 : ℝ≥0∞) ^ Fintype.card ι * Metric.ediam U ^ s := by
          gcongr
          exact_mod_cast hcard

private lemma methodIPre_dyadic_le_mul_hausdorff {ι : Type*} [Fintype ι] [Nonempty ι]
    {s : ℝ} (hs : 0 ≤ s) {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδtop : δ ≠ ⊤) (E : Set (ι → ℝ)) :
    methodIPreOuterMeasure (fun Q : Set (ι → ℝ) ↦ Metric.ediam Q ^ s)
        (dyadicBoxFamily ι) δ E ≤
      (5 : ℝ≥0∞) ^ Fintype.card ι * μH[s] E := by
  rw [Measure.hausdorffMeasure_apply]
  have hC0 : (5 : ℝ≥0∞) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by norm_num)
  have hCtop : (5 : ℝ≥0∞) ^ Fintype.card ι ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  let F : ℝ≥0∞ → ℝ≥0∞ := fun r ↦
    ⨅ (t : ℕ → Set (ι → ℝ)) (_ : E ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ r),
      ∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s
  calc methodIPreOuterMeasure (fun Q ↦ Metric.ediam Q ^ s) (dyadicBoxFamily ι) δ E
      ≤ (5 : ℝ≥0∞) ^ Fintype.card ι * F δ := by
        dsimp only [F]
        rw [ENNReal.mul_iInf_of_ne hC0 hCtop]
        refine le_iInf fun t ↦ ?_
        rw [ENNReal.mul_iInf_of_ne hC0 hCtop]
        refine le_iInf fun hEt ↦ ?_
        rw [ENNReal.mul_iInf_of_ne hC0 hCtop]
        refine le_iInf fun hdiam ↦ ?_
        rw [← ENNReal.tsum_mul_left]
        calc methodIPreOuterMeasure _ (dyadicBoxFamily ι) δ E
            ≤ methodIPreOuterMeasure _ (dyadicBoxFamily ι) δ (⋃ n, t n) :=
              MeasureTheory.OuterMeasure.mono _ hEt
          _ ≤ ∑' n, methodIPreOuterMeasure _ (dyadicBoxFamily ι) δ (t n) :=
              measure_iUnion_le _
          _ ≤ ∑' n, (5 : ℝ≥0∞) ^ Fintype.card ι *
                ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s :=
              tsum_le_tsum fun n ↦ methodIPre_dyadic_le_of_ediam_le hs hδ0 hδtop (hdiam n)
    _ ≤ (5 : ℝ≥0∞) ^ Fintype.card ι * ⨆ (r : ℝ≥0∞) (_ : 0 < r), F r :=
        mul_le_mul_right (le_iSup₂ (f := fun r _ ↦ F r) δ hδ0) _

/-- **Bi-Lipschitz comparability of dyadic net outer measure and Hausdorff measure** on
`ι → ℝ` (`μH[s] E ≤ dyadicNetOuterMeasure ι s E ≤ 5 ^ |ι| * μH[s] E`). -/
theorem dyadicNetMeasure_biLipschitz_hausdorffOuter {ι : Type*} [Fintype ι] [Nonempty ι]
    {s : ℝ} (hs : 0 ≤ s) (E : Set (ι → ℝ)) :
    μH[s] E ≤ dyadicNetOuterMeasure ι s E ∧
      dyadicNetOuterMeasure ι s E ≤ (5 : ℝ≥0∞) ^ Fintype.card ι * μH[s] E := by
  refine ⟨hausdorffMeasure_le_dyadicNetOuterMeasure s E, ?_⟩
  rw [dyadicNetOuterMeasure, munroeMethodIIOuterMeasure_apply]
  refine iSup₂_le fun δ hδ ↦ ?_
  by_cases hδtop : δ = ⊤
  · subst hδtop
    refine (methodIPreOuterMeasure_antitone _ _ (le_top : (1 : ℝ≥0∞) ≤ ⊤) E).trans ?_
    exact methodIPre_dyadic_le_mul_hausdorff hs zero_lt_one ENNReal.one_ne_top E
  · exact methodIPre_dyadic_le_mul_hausdorff hs hδ hδtop E

/-- Bi-Lipschitz comparability between the Borel measure `dyadicNetMeasure ι s` and
Hausdorff measure `μH[s]` on `ι → ℝ`. -/
theorem dyadicNetMeasure_biLipschitz_hausdorffMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {s : ℝ} (hs : 0 ≤ s) (E : Set (ι → ℝ)) :
    μH[s] E ≤ dyadicNetMeasure ι s E ∧
      dyadicNetMeasure ι s E ≤ (5 : ℝ≥0∞) ^ Fintype.card ι * μH[s] E := by
  simpa only [dyadicNetMeasure_apply] using dyadicNetMeasure_biLipschitz_hausdorffOuter hs E

/-- Euclidean transfer of dyadic net / Hausdorff comparability via
`WithLp.equiv 2 (Fin d → ℝ)`. -/
theorem dyadicNetMeasure_biLipschitz_hausdorffOuter_euclidean {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs : 0 ≤ s) (E : Set (EuclideanSpace ℝ (Fin d))) :
    μH[s] E ≤ (d : ℝ≥0∞) ^ (s / 2) *
        dyadicNetOuterMeasure (Fin d) s (WithLp.equiv 2 (Fin d → ℝ) '' E) ∧
      dyadicNetOuterMeasure (Fin d) s (WithLp.equiv 2 (Fin d → ℝ) '' E) ≤
        (5 : ℝ≥0∞) ^ d * μH[s] E := by
  have hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let e := WithLp.equiv 2 (Fin d → ℝ)
  have he_lip : LipschitzWith 1 e := by
    intro x y
    have hanti := (PiLp.antilipschitzWith_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)) (e x) (e y)
    simpa only [ENNReal.coe_one, one_mul, e, WithLp.equiv_apply, WithLp.toLp_ofLp] using hanti
  have he_symm_lip : LipschitzWith ((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal)
      e.symm :=
    PiLp.lipschitzWith_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)
  have h1 : μH[s] (e '' E) ≤ μH[s] E := by
    simpa using he_lip.hausdorffMeasure_image_le hs E
  have h2 : μH[s] E ≤ (d : ℝ≥0∞) ^ (s / 2) * μH[s] (e '' E) := by
    have himg : e.symm '' (e '' E) = E := e.symm_image_image E
    have hlip := he_symm_lip.hausdorffMeasure_image_le hs (e '' E)
    rw [himg] at hlip
    refine hlip.trans_eq ?_
    have hpow : (((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal : ℝ≥0) : ℝ≥0∞) ^ s =
        (d : ℝ≥0∞) ^ (s / 2) := by
      have hhalf : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
      rw [hhalf, Fintype.card_fin, ENNReal.coe_rpow_of_ne_zero (by exact_mod_cast hd.ne'),
        ENNReal.coe_natCast, ← ENNReal.rpow_mul, one_div_mul_eq_div]
    rw [hpow]
  obtain ⟨hlow, hup⟩ := dyadicNetMeasure_biLipschitz_hausdorffOuter hs (e '' E)
  refine ⟨h2.trans (mul_le_mul_right hlow _), hup.trans ?_⟩
  simpa only [Fintype.card_fin] using mul_le_mul_right h1 ((5 : ℝ≥0∞) ^ d)

end DyadicNet

/-! ### 3. Frostman's Lemma on Compact Subsets -/

section FrostmanLemma

private lemma isFrostmanMeasure_one_of_ballGrowth {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {s : ℝ} (hs : 0 ≤ s)
    (h_ball : ∀ x : X, ∀ r : ℝ, μ (Metric.closedBall x r) ≤ ENNReal.ofReal (r ^ s)) :
    MeasureTheory.IsFrostmanMeasure μ s 1 1 := by
  refine MeasureTheory.isFrostmanMeasure_of_closedBall_le zero_lt_one ENNReal.one_ne_top ?_
  intro x r _
  rw [one_mul]
  refine (h_ball x r).trans_eq ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg r.coe_nonneg hs, ENNReal.ofReal_coe_nnreal]

private lemma rescale_frostmanMeasure_to_one {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {s : ℝ} (hs : 0 ≤ s) {K : Set X} (hK : IsCompact K)
    (hK_compl : μ Kᶜ = 0) (hK_pos : 0 < μ K) {C : ℝ≥0∞}
    (hμ : MeasureTheory.IsFrostmanMeasure μ s C ⊤) :
    ∃ μ' : Measure X,
      IsFiniteMeasure μ' ∧ μ' Kᶜ = 0 ∧ 0 < μ' K ∧
        (∀ x : X, ∀ r : ℝ, μ' (Metric.closedBall x r) ≤ ENNReal.ofReal (r ^ s)) ∧
        MeasureTheory.IsFrostmanMeasure μ' s 1 ⊤ := by
  have hKne : K.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty] at hK_pos
    exact lt_irrefl 0 hK_pos
  obtain ⟨x₀, _⟩ := hKne
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall x₀
  let R' : ℝ := max R 0
  have hR'0 : 0 ≤ R' := le_max_right R 0
  have hK_sub : K ⊆ Metric.closedEBall x₀ (ENNReal.ofReal R') := fun y hy ↦ by
    rw [Metric.mem_closedEBall, edist_dist]
    exact ENNReal.ofReal_le_ofReal ((Metric.mem_closedBall.mp (hKR hy)).trans (le_max_left R 0))
  have hC0 : C ≠ 0 := by
    intro h0
    have hle : μ K ≤ 0 := by
      calc μ K ≤ μ (Metric.closedEBall x₀ (ENNReal.ofReal R')) := measure_mono hK_sub
        _ ≤ C * (ENNReal.ofReal R') ^ s := hμ.measure_closedEBall_le x₀ le_top
        _ = 0 := by simp [h0]
    exact hK_pos.ne' (le_bot_iff.mp hle)
  have hCinv_top : C⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hC0
  have hCinv_pos : C⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hμ.const_ne_top
  let μ' : Measure X := C⁻¹ • μ
  have hfin' : IsFiniteMeasure μ' := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hCinv_top.lt_top (measure_lt_top μ univ)
  have hcompl' : μ' Kᶜ = 0 := by simp [μ', hK_compl]
  have hpos' : 0 < μ' K := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos hCinv_pos hK_pos.ne'
  have hfrost' : MeasureTheory.IsFrostmanMeasure μ' s 1 ⊤ := by
    have hsm := hμ.smul hCinv_top
    rwa [ENNReal.inv_mul_cancel hC0 hμ.const_ne_top] at hsm
  have hball' : ∀ x : X, ∀ r : ℝ, μ' (Metric.closedBall x r) ≤ ENNReal.ofReal (r ^ s) := by
    intro x r
    by_cases hr : 0 ≤ r
    · have hsub : Metric.closedBall x r ⊆ Metric.closedEBall x (ENNReal.ofReal r) := fun y hy ↦ by
        rw [Metric.mem_closedEBall, edist_dist]
        exact ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.mp hy)
      calc μ' (Metric.closedBall x r)
          ≤ μ' (Metric.closedEBall x (ENNReal.ofReal r)) := measure_mono hsub
        _ ≤ 1 * (ENNReal.ofReal r) ^ s := hfrost'.measure_closedEBall_le x le_top
        _ = ENNReal.ofReal (r ^ s) := by rw [one_mul, ENNReal.ofReal_rpow_of_nonneg hr hs]
    · rw [Metric.closedBall_eq_empty.mpr (lt_of_not_ge hr), measure_empty]
      exact zero_le
  exact ⟨μ', hfin', hcompl', hpos', hball', hfrost'⟩

/-- **Frostman's lemma (`IsFrostmanMeasure` characterization on compact sets)**: for compact
`K ⊆ EuclideanSpace ℝ (Fin d)` and `s ≥ 0`, `0 < μH[s] K` holds if and only if `K` supports a
finite nonzero Borel measure satisfying `IsFrostmanMeasure μ s 1 ⊤`. -/
theorem frostmanLemma_compact_isFrostmanMeasure {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    0 < μH[s] K ↔
      ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
        IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ 0 < μ K ∧ MeasureTheory.IsFrostmanMeasure μ s 1 ⊤ := by
  constructor
  · intro hpos
    obtain ⟨μ, _, hfin, hcompl, hμpos, hfrost⟩ :=
      MeasureTheory.exists_frostmanMeasure_of_isCompact hs hK hpos
    obtain ⟨μ', hfin', hcompl', hpos', _, hfrost'⟩ :=
      rescale_frostmanMeasure_to_one hs hK hcompl hμpos hfrost
    exact ⟨μ', hfin', hcompl', hpos', hfrost'⟩
  · rintro ⟨μ, _, _, hμpos, hfrost⟩
    exact pos_iff_ne_zero.mpr (hfrost.hausdorffMeasure_ne_zero hμpos.ne')

/-- **Frostman's lemma on Euclidean space**: for `d : ℕ`, `s ≥ 0`, and compact
`K ⊆ EuclideanSpace ℝ (Fin d)`, `0 < μH[s] K` holds if and only if `K` supports a finite
nonzero Borel measure satisfying `μ (closedBall x r) ≤ ENNReal.ofReal (r ^ s)` for all
`x` and `r : ℝ`. -/
theorem frostmanLemma_compactPosHausdorff_ballGrowth {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    0 < μH[s] K ↔
      ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
        IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ 0 < μ K ∧
          ∀ x : EuclideanSpace ℝ (Fin d), ∀ r : ℝ,
            μ (Metric.closedBall x r) ≤ ENNReal.ofReal (r ^ s) := by
  constructor
  · intro hpos
    obtain ⟨μ, _, hfin, hcompl, hμpos, hfrost⟩ :=
      MeasureTheory.exists_frostmanMeasure_of_isCompact hs hK hpos
    obtain ⟨μ', hfin', hcompl', hpos', hball', _⟩ :=
      rescale_frostmanMeasure_to_one hs hK hcompl hμpos hfrost
    exact ⟨μ', hfin', hcompl', hpos', hball'⟩
  · rintro ⟨μ, _, _, hμpos, hball⟩
    exact pos_iff_ne_zero.mpr
      ((isFrostmanMeasure_one_of_ballGrowth hs hball).hausdorffMeasure_ne_zero hμpos.ne')

/-- **Frostman's lemma on `ι → ℝ`**: for finite `ι`, `s ≥ 0`, and compact `K ⊆ ι → ℝ`,
`0 < μH[s] K` holds if and only if `K` supports a finite nonzero Borel measure satisfying
`μ (closedBall x r) ≤ ENNReal.ofReal (r ^ s)` for all `x : ι → ℝ` and `r : ℝ`. -/
theorem frostmanLemma_compactPosHausdorff_ballGrowth_pi {ι : Type*} [Fintype ι] {s : ℝ}
    (hs : 0 ≤ s) {K : Set (ι → ℝ)} (hK : IsCompact K) :
    0 < μH[s] K ↔
      ∃ μ : Measure (ι → ℝ),
        IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ 0 < μ K ∧
          ∀ x : ι → ℝ, ∀ r : ℝ, μ (Metric.closedBall x r) ≤ ENNReal.ofReal (r ^ s) := by
  constructor
  · intro hpos
    rcases isEmpty_or_nonempty ι with hι | hι
    · have hsub : ∀ a b : ι → ℝ, a = b := fun a b ↦ funext fun i ↦ (hι.false i).elim
      have hKne : K.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        rw [h, measure_empty] at hpos
        exact lt_irrefl 0 hpos
      have hs0 : s = 0 := by
        by_contra hne
        have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hne)
        have : NullSingletonClass (μH[s] : Measure (ι → ℝ)) :=
          Measure.nullSingletonClass_hausdorff (ι → ℝ) hs_pos
        obtain ⟨x₀, hx₀⟩ := hKne
        have hKeq : K = {x₀} := by ext y; simp [hsub y x₀, hx₀]
        rw [hKeq, measure_singleton] at hpos
        exact lt_irrefl 0 hpos
      subst hs0
      obtain ⟨x₀, hx₀⟩ := hKne
      have hKeq : K = univ := by ext y; simp [hsub y x₀, hx₀]
      refine ⟨Measure.dirac x₀, inferInstance, by simp [hKeq], by simp [hKeq], fun x r ↦ ?_⟩
      simp only [Real.rpow_zero, ENNReal.ofReal_one]
      exact (measure_mono (subset_univ _)).trans measure_univ.le
    · let d : ℕ := Fintype.card ι
      have hd : 0 < d := Fintype.card_pos
      let e₀ : ι ≃ Fin d := Fintype.equivFin ι
      let Φ : EuclideanSpace ℝ (Fin d) → (ι → ℝ) := fun x i ↦ x (e₀ i)
      let Ψ : (ι → ℝ) → EuclideanSpace ℝ (Fin d) := fun y ↦ WithLp.toLp 2 (fun j ↦ y (e₀.symm j))
      have hΦΨ : ∀ y, Φ (Ψ y) = y := fun y ↦ by ext i; simp [Φ, Ψ]
      have hΨΦ : ∀ x, Ψ (Φ x) = x := fun x ↦ by ext j; simp [Φ, Ψ]
      have hΦ_lip : LipschitzWith 1 Φ := by
        refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
        rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
        intro i
        have hle := PiLp.norm_apply_le (x₁ - x₂) (e₀ i)
        simpa [Φ, Real.dist_eq, Real.norm_eq_abs, dist_eq_norm] using hle
      have hΨ_lip : ∀ y₁ y₂ : ι → ℝ, dist (Ψ y₁) (Ψ y₂) ≤ √d * dist y₁ y₂ := fun y₁ y₂ ↦ by
        rw [EuclideanSpace.dist_eq]
        have hsum : ∑ j : Fin d, dist (Ψ y₁ j) (Ψ y₂ j) ^ 2 ≤ (d : ℝ) * dist y₁ y₂ ^ 2 := by
          calc ∑ j : Fin d, dist (Ψ y₁ j) (Ψ y₂ j) ^ 2
              ≤ ∑ _j : Fin d, dist y₁ y₂ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                have h1 := dist_le_pi_dist y₁ y₂ (e₀.symm j)
                have h0 : 0 ≤ dist (y₁ (e₀.symm j)) (y₂ (e₀.symm j)) := dist_nonneg
                exact sq_le_sq' (by linarith) h1
            _ = (d : ℝ) * dist y₁ y₂ ^ 2 := by simp [d]
        calc √(∑ j : Fin d, dist (Ψ y₁ j) (Ψ y₂ j) ^ 2) ≤ √((d : ℝ) * dist y₁ y₂ ^ 2) :=
              Real.sqrt_le_sqrt hsum
          _ = √d * dist y₁ y₂ := by
              rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq dist_nonneg]
      have hΨ_cont : Continuous Ψ := Metric.continuous_iff.mpr fun y ε hε ↦ by
        have hsq_pos : 0 < √d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
        refine ⟨ε / √d, div_pos hε hsq_pos, fun y' hy' ↦ ?_⟩
        calc dist (Ψ y') (Ψ y) ≤ √d * dist y' y := hΨ_lip y' y
          _ < √d * (ε / √d) := mul_lt_mul_of_pos_left hy' hsq_pos
          _ = ε := mul_div_cancel₀ ε hsq_pos.ne'
      let K' : Set (EuclideanSpace ℝ (Fin d)) := Ψ '' K
      have hK'_compact : IsCompact K' := hK.image hΨ_cont
      have hK'_pos : 0 < μH[s] K' := by
        have himg : Φ '' K' = K := by
          ext y
          exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ by subst hy; rwa [hΦΨ],
            fun hy ↦ ⟨Ψ y, ⟨y, hy, rfl⟩, hΦΨ y⟩⟩
        have hle := hΦ_lip.hausdorffMeasure_image_le hs K'
        rw [himg] at hle
        simpa using hpos.trans_le hle
      obtain ⟨ν, hν_fin, hν_compl, hν_pos, hν_ball⟩ :=
        (frostmanLemma_compactPosHausdorff_ballGrowth hs hK'_compact).mp hK'_pos
      let c : ℝ := √d ^ s
      have hc_pos : 0 < c := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by exact_mod_cast hd)) s
      let μ₀ : Measure (ι → ℝ) := ν.map Φ
      let μ : Measure (ι → ℝ) := (ENNReal.ofReal c)⁻¹ • μ₀
      have hΦ_meas : Measurable Φ := hΦ_lip.continuous.measurable
      have hpre_K : Φ ⁻¹' K = K' := by
        ext x; simp only [mem_preimage, K', mem_image]
        exact ⟨fun hx ↦ ⟨Φ x, hx, hΨΦ x⟩, fun ⟨y, hy, hxy⟩ ↦ by rwa [← hxy, hΦΨ]⟩
      have hc_ne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
      have hc_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
      have hfin_μ : IsFiniteMeasure μ := by
        have : IsFiniteMeasure μ₀ := Measure.isFiniteMeasure_map ν Φ
        refine ⟨?_⟩
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hc_ne0).lt_top (measure_lt_top μ₀ univ)
      refine ⟨μ, hfin_μ, ?_, ?_, fun x r ↦ ?_⟩
      · rw [smul_apply, smul_eq_mul, Measure.map_apply hΦ_meas hK.measurableSet.compl,
          preimage_compl, hpre_K, hν_compl, mul_zero]
      · rw [smul_apply, smul_eq_mul, Measure.map_apply hΦ_meas hK.measurableSet, hpre_K]
        exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hc_top) hν_pos.ne'
      · by_cases hr : 0 ≤ r
        · have hsub : Φ ⁻¹' Metric.closedBall x r ⊆
              Metric.closedBall (Ψ x) (√d * r) := fun z hz ↦ by
            rw [mem_preimage, Metric.mem_closedBall] at hz
            rw [Metric.mem_closedBall, ← hΨΦ z]
            exact (hΨ_lip (Φ z) x).trans (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg d))
          rw [smul_apply, smul_eq_mul,
            Measure.map_apply hΦ_meas Metric.isClosed_closedBall.measurableSet]
          calc (ENNReal.ofReal c)⁻¹ * ν (Φ ⁻¹' Metric.closedBall x r)
              ≤ (ENNReal.ofReal c)⁻¹ * ν (Metric.closedBall (Ψ x) (√d * r)) :=
                mul_le_mul_right (measure_mono hsub) _
            _ ≤ (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal ((√d * r) ^ s) :=
                mul_le_mul_right (hν_ball (Ψ x) (√d * r)) _
            _ = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * ENNReal.ofReal (r ^ s)) := by
                rw [Real.mul_rpow (Real.sqrt_nonneg d) hr,
                  ENNReal.ofReal_mul (Real.rpow_nonneg (Real.sqrt_nonneg d) s)]
            _ = ENNReal.ofReal (r ^ s) := ENNReal.inv_mul_cancel_left hc_ne0 hc_top
        · rw [Metric.closedBall_eq_empty.mpr (lt_of_not_ge hr), measure_empty]
          exact zero_le
  · rintro ⟨μ, _, _, hμpos, hball⟩
    exact pos_iff_ne_zero.mpr
      ((isFrostmanMeasure_one_of_ballGrowth hs hball).hausdorffMeasure_ne_zero hμpos.ne')

/-- **Frostman's lemma on `ℝ`**: for `s ≥ 0` and compact `K ⊆ ℝ`, `0 < μH[s] K` holds if and
only if `K` supports a finite nonzero Borel measure satisfying
`μ (closedBall x r) ≤ ENNReal.ofReal (r ^ s)` for all `x r : ℝ`. -/
theorem frostmanLemma_compactPosHausdorff_ballGrowth_real {s : ℝ} (hs : 0 ≤ s) {K : Set ℝ}
    (hK : IsCompact K) :
    0 < μH[s] K ↔
      ∃ μ : Measure ℝ,
        IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ 0 < μ K ∧
          ∀ x r : ℝ, μ (Metric.closedBall x r) ≤ ENNReal.ofReal (r ^ s) := by
  constructor
  · intro hpos
    let Φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let Ψ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
    have hΦΨ : ∀ t, Φ (Ψ t) = t := fun _ ↦ rfl
    have hΨΦ : ∀ x, Ψ (Φ x) = x := fun x ↦ by ext i; fin_cases i; rfl
    have hdist_Φ : ∀ x y, dist (Φ x) (Φ y) = dist x y := fun x y ↦ by
      rw [EuclideanSpace.dist_eq]; simp [Φ, Real.sqrt_sq dist_nonneg]
    have hdist_Ψ : ∀ t₁ t₂, dist (Ψ t₁) (Ψ t₂) = dist t₁ t₂ := fun t₁ t₂ ↦ by
      rw [← hdist_Φ (Ψ t₁) (Ψ t₂), hΦΨ, hΦΨ]
    have hΦ_lip : LipschitzWith 1 Φ := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, hdist_Φ]
    let K' : Set (EuclideanSpace ℝ (Fin 1)) := Ψ '' K
    have hK'_pos : 0 < μH[s] K' := by
      have himg : Φ '' K' = K := by
        ext t; exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, ht⟩ ↦ by simpa [hΦΨ] using ht ▸ hu,
          fun ht ↦ ⟨Ψ t, ⟨t, ht, rfl⟩, hΦΨ t⟩⟩
      have hle := hΦ_lip.hausdorffMeasure_image_le hs K'
      rw [himg] at hle; simpa using hpos.trans_le hle
    obtain ⟨ν, _, hν_compl, hν_pos, hν_ball⟩ :=
      (frostmanLemma_compactPosHausdorff_ballGrowth hs
        (hK.image (Isometry.of_dist_eq hdist_Ψ).continuous)).mp hK'_pos
    have hΦ_meas : Measurable Φ := hΦ_lip.continuous.measurable
    have hpre_K : Φ ⁻¹' K = K' := by
      ext x; simp only [mem_preimage, K', mem_image]
      exact ⟨fun hx ↦ ⟨Φ x, hx, hΨΦ x⟩, fun ⟨t, ht, hxt⟩ ↦ by rwa [← hxt, hΦΨ]⟩
    refine ⟨ν.map Φ, Measure.isFiniteMeasure_map ν Φ, ?_, ?_, fun x r ↦ ?_⟩
    · rw [Measure.map_apply hΦ_meas hK.measurableSet.compl, preimage_compl, hpre_K, hν_compl]
    · rw [Measure.map_apply hΦ_meas hK.measurableSet, hpre_K]; exact hν_pos
    · rw [Measure.map_apply hΦ_meas Metric.isClosed_closedBall.measurableSet]
      have hsub : Φ ⁻¹' Metric.closedBall x r ⊆ Metric.closedBall (Ψ x) r := fun z hz ↦ by
        rw [mem_preimage, Metric.mem_closedBall] at hz
        rw [Metric.mem_closedBall, ← hΨΦ z, hdist_Ψ]; exact hz
      exact (measure_mono hsub).trans (hν_ball (Ψ x) r)
  · rintro ⟨μ, _, _, hμpos, hball⟩
    exact pos_iff_ne_zero.mpr
      ((isFrostmanMeasure_one_of_ballGrowth hs hball).hausdorffMeasure_ne_zero hμpos.ne')

end FrostmanLemma

/-! ### 4. Middle-Third Cantor Set -/

section CantorSet

private lemma ediam_closedBall_le {X : Type*} [PseudoMetricSpace X] (x : X) {r : ℝ} (_hr : 0 ≤ r) :
    Metric.ediam (Metric.closedBall x r) ≤ ENNReal.ofReal (2 * r) := by
  refine Metric.ediam_le_of_forall_dist_le fun a ha b hb ↦ ?_
  calc dist a b ≤ dist a x + dist x b := dist_triangle a x b
    _ ≤ r + r := add_le_add ha (by simpa [dist_comm] using hb)
    _ = 2 * r := (two_mul r).symm

private noncomputable def cantorTernaryMap (α : ℕ → Fin 2) : ℝ :=
  Real.ofDigits (fun i ↦ if (α i).1 = 0 then (0 : Fin 3) else 2)

private lemma continuous_cantorTernaryMap : Continuous cantorTernaryMap :=
  Real.continuous_ofDigits.comp <| continuous_pi fun i ↦
    Continuous.comp (continuous_of_discreteTopology
      (f := fun b : Fin 2 ↦ if b.1 = 0 then (0 : Fin 3) else 2)) (continuous_apply i)

private lemma cantorTernaryMap_mem_cantorSet (α : ℕ → Fin 2) :
    cantorTernaryMap α ∈ cantorSet := by
  refine ofDigits_zero_two_sequence_mem_cantorSet fun i ↦ ?_
  rcases (by omega : (α i).1 = 0 ∨ (α i).1 = 1) with h | h <;> simp [h]

private lemma cantorTernaryMap_sep (α β : ℕ → Fin 2) (k : ℕ) (hk : α k ≠ β k) :
    (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ k ≤ dist (cantorTernaryMap α) (cantorTernaryMap β) := by
  classical
  have hex : ∃ n, α n ≠ β n := ⟨k, hk⟩
  let j := Nat.find hex
  have hj_le : j ≤ k := Nat.find_le hk
  have hj_ne : α j ≠ β j := Nat.find_spec hex
  have hj_lt : ∀ i < j, α i = β i := fun i hi ↦ not_ne_iff.mp (Nat.find_min hex hi)
  let a : ℕ → Fin 3 := fun i ↦ if (α i).1 = 0 then 0 else 2
  let b : ℕ → Fin 3 := fun i ↦ if (β i).1 = 0 then 0 else 2
  have ha_eq := Real.ofDigits_eq_sum_add_ofDigits a (j + 1)
  have hb_eq := Real.ofDigits_eq_sum_add_ofDigits b (j + 1)
  have hsum_j : ∑ i ∈ Finset.range j, Real.ofDigitsTerm a i =
      ∑ i ∈ Finset.range j, Real.ofDigitsTerm b i :=
    Finset.sum_congr rfl fun i hi ↦ by
      dsimp only [Real.ofDigitsTerm]
      rw [show a i = b i by simp [a, b, hj_lt i (Finset.mem_range.mp hi)]]
  have hdiff_eq : cantorTernaryMap α - cantorTernaryMap β =
      (Real.ofDigitsTerm a j - Real.ofDigitsTerm b j) + ((3 : ℝ) ^ (j + 1))⁻¹ *
        (Real.ofDigits (fun i ↦ a (i + (j + 1))) - Real.ofDigits (fun i ↦ b (i + (j + 1)))) := by
    change Real.ofDigits a - Real.ofDigits b = _
    rw [ha_eq, hb_eq, Finset.sum_range_succ, Finset.sum_range_succ, hsum_j]
    ring
  have htail : |Real.ofDigits (fun i ↦ a (i + (j + 1))) -
      Real.ofDigits (fun i ↦ b (i + (j + 1)))| ≤ 1 := by
    have h1 := Real.ofDigits_nonneg (fun i ↦ a (i + (j + 1)))
    have h2 := Real.ofDigits_le_one (fun i ↦ a (i + (j + 1)))
    have h3 := Real.ofDigits_nonneg (fun i ↦ b (i + (j + 1)))
    have h4 := Real.ofDigits_le_one (fun i ↦ b (i + (j + 1)))
    rw [abs_le]; constructor <;> linarith
  have hpos3 : (0 : ℝ) < ((3 : ℝ) ^ (j + 1))⁻¹ := by positivity
  have hterm : |Real.ofDigitsTerm a j - Real.ofDigitsTerm b j| = 2 * ((3 : ℝ) ^ (j + 1))⁻¹ := by
    rcases (by omega : (α j).1 = 0 ∨ (α j).1 = 1) with hα | hα <;>
      rcases (by omega : (β j).1 = 0 ∨ (β j).1 = 1) with hβ | hβ
    · exact absurd (Fin.ext (by omega)) hj_ne
    · simp only [Real.ofDigitsTerm, a, b, hα, hβ, ↓reduceIte, Fin.val_zero, CharP.cast_eq_zero,
        zero_mul, zero_sub, abs_neg]
      norm_num [Fin.val_ofNat, abs_of_pos hpos3]
    · simp only [Real.ofDigitsTerm, a, b, hα, hβ, ↓reduceIte, Fin.val_zero, CharP.cast_eq_zero,
        zero_mul, sub_zero]
      norm_num [Fin.val_ofNat, abs_of_pos hpos3]
    · exact absurd (Fin.ext (by omega)) hj_ne
  have hlow_j : ((3 : ℝ) ^ (j + 1))⁻¹ ≤ |cantorTernaryMap α - cantorTernaryMap β| := by
    have htri := abs_add_le (cantorTernaryMap α - cantorTernaryMap β)
      (-(((3 : ℝ) ^ (j + 1))⁻¹ * (Real.ofDigits (fun i ↦ a (i + (j + 1))) -
        Real.ofDigits (fun i ↦ b (i + (j + 1))))))
    have hsub_eq : cantorTernaryMap α - cantorTernaryMap β +
        (-(((3 : ℝ) ^ (j + 1))⁻¹ * (Real.ofDigits (fun i ↦ a (i + (j + 1))) -
          Real.ofDigits (fun i ↦ b (i + (j + 1)))))) =
        Real.ofDigitsTerm a j - Real.ofDigitsTerm b j := by rw [hdiff_eq]; ring
    rw [hsub_eq, hterm, abs_neg, abs_mul, abs_of_pos hpos3] at htri
    have hmul_le : ((3 : ℝ) ^ (j + 1))⁻¹ * |Real.ofDigits (fun i ↦ a (i + (j + 1))) -
        Real.ofDigits (fun i ↦ b (i + (j + 1)))| ≤ ((3 : ℝ) ^ (j + 1))⁻¹ :=
      mul_le_of_le_one_right hpos3.le htail
    linarith
  have hpow : (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ k ≤ ((3 : ℝ) ^ (j + 1))⁻¹ := by
    rw [one_div, ← inv_pow, ← pow_succ']
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hj_le 1)
  rw [Real.dist_eq]
  exact hpow.trans hlow_j

/-- Canonical uniform probability measure on the middle-third Cantor set, constructed as the
pushforward of `Dynamics.uniformCylinderMeasure 2` under the base-3 `{0, 2}` digit map. -/
noncomputable def cantorUniformMeasure : Measure ℝ :=
  (Dynamics.uniformCylinderMeasure 2).map cantorTernaryMap

/-- Definitional unfolding of `cantorUniformMeasure`. -/
theorem cantorUniformMeasure_def :
    cantorUniformMeasure =
      (Dynamics.uniformCylinderMeasure 2).map
        (fun α : ℕ → Fin 2 ↦ Real.ofDigits (fun i ↦ if (α i).1 = 0 then (0 : Fin 3) else 2)) := by
  unfold cantorUniformMeasure cantorTernaryMap
  rfl

/-- `cantorUniformMeasure` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_cantorUniformMeasure :
    IsProbabilityMeasure cantorUniformMeasure :=
  (Measure.isProbabilityMeasure_map_iff
    continuous_cantorTernaryMap.measurable.aemeasurable).mpr inferInstance

/-- `cantorUniformMeasure` is supported on `cantorSet`: the complement has measure zero. -/
@[simp]
theorem cantorUniformMeasure_cantorSet_compl : cantorUniformMeasure cantorSetᶜ = 0 := by
  rw [cantorUniformMeasure, Measure.map_apply continuous_cantorTernaryMap.measurable
    isClosed_cantorSet.measurableSet.compl]
  have hemp : cantorTernaryMap ⁻¹' cantorSetᶜ = ∅ := by
    ext α; simp [cantorTernaryMap_mem_cantorSet α]
  rw [hemp, measure_empty]

/-- `cantorUniformMeasure` gives full mass `1` to `cantorSet`. -/
@[simp]
theorem cantorUniformMeasure_cantorSet : cantorUniformMeasure cantorSet = 1 := by
  have hprob := isProbabilityMeasure_cantorUniformMeasure
  have hsum : cantorUniformMeasure cantorSet + cantorUniformMeasure cantorSetᶜ = 1 := by
    rw [measure_add_measure_compl isClosed_cantorSet.measurableSet, measure_univ]
  rwa [cantorUniformMeasure_cantorSet_compl, add_zero] at hsum

/-- `cantorUniformMeasure` is a Frostman measure of exponent `Real.log 2 / Real.log 3`. -/
theorem isFrostmanMeasure_cantorUniformMeasure :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      MeasureTheory.IsFrostmanMeasure cantorUniformMeasure (Real.log 2 / Real.log 3) C ⊤ := by
  have hs_eq : -Real.log ((2 : ℕ) : ℝ) / Real.log (1 / 3 : ℝ) = Real.log 2 / Real.log 3 := by
    rw [Nat.cast_ofNat, one_div, Real.log_inv, neg_div_neg_eq]
  have hs0 : 0 ≤ Real.log 2 / Real.log 3 := by positivity
  let s₀ := Real.log 2 / Real.log 3
  let r₀ : ℝ≥0 := (18 : ℝ≥0)⁻¹
  let C₀ : ℝ≥0∞ :=
    ENNReal.ofReal (((1 / 3 * (1 / 3 : ℝ))⁻¹) ^ s₀) * (2 : ℝ≥0∞) ^ s₀
  have hC₀_top : C₀ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hs0 (by simp))
  have hfrost_r0 : MeasureTheory.IsFrostmanMeasure cantorUniformMeasure s₀ C₀ r₀ := by
    refine MeasureTheory.isFrostmanMeasure_of_closedBall_le
      (inv_pos.mpr (by norm_num) : (0 : ℝ≥0) < r₀) hC₀_top ?_
    intro x r hr
    have hr_le : (r : ℝ) ≤ 1 / 18 := by simpa [r₀] using NNReal.coe_le_coe.mpr hr
    have hdiam : Metric.ediam (Metric.closedBall x (r : ℝ)) ≤
        ENNReal.ofReal ((1 / 3 : ℝ) * (1 / 3 : ℝ)) :=
      (ediam_closedBall_le x r.coe_nonneg).trans (ENNReal.ofReal_le_ofReal (by linarith))
    have hmap := Dynamics.map_uniformCylinderMeasure_apply_le_of_ediam_le (N := 2) le_rfl
      (δ := 1 / 3) (r := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
      continuous_cantorTernaryMap cantorTernaryMap_sep hdiam
    rw [hs_eq] at hmap
    calc cantorUniformMeasure (Metric.closedBall x r)
        ≤ ENNReal.ofReal (((1 / 3 * (1 / 3 : ℝ))⁻¹) ^ s₀) *
            Metric.ediam (Metric.closedBall x (r : ℝ)) ^ s₀ := hmap
      _ ≤ ENNReal.ofReal (((1 / 3 * (1 / 3 : ℝ))⁻¹) ^ s₀) * (2 * (r : ℝ≥0∞)) ^ s₀ := by
          gcongr
          exact (ediam_closedBall_le x r.coe_nonneg).trans_eq
            (by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
              ENNReal.ofReal_coe_nnreal])
      _ = C₀ * (r : ℝ≥0∞) ^ s₀ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hs0, mul_assoc]
  have hprob := isProbabilityMeasure_cantorUniformMeasure
  exact MeasureTheory.isFrostmanMeasure_top_of_isFiniteMeasure hs0 hfrost_r0

private noncomputable def cantorIntervalStart : (n : ℕ) → (Fin n → Fin 2) → ℝ
  | 0, _ => 0
  | n + 1, t =>
      let tail : Fin n → Fin 2 := fun i ↦ t i.succ
      if (t 0).1 = 0 then cantorIntervalStart n tail / 3
      else (2 + cantorIntervalStart n tail) / 3

private noncomputable def cantorInterval (n : ℕ) (t : Fin n → Fin 2) : Set ℝ :=
  Set.Icc (cantorIntervalStart n t) (cantorIntervalStart n t + (1 / 3 : ℝ) ^ n)

private lemma preCantorSet_eq_iUnion_cantorInterval (n : ℕ) :
    preCantorSet n = ⋃ t : Fin n → Fin 2, cantorInterval n t := by
  induction n with
  | zero =>
      ext x
      simp only [preCantorSet_zero, mem_iUnion, cantorInterval, cantorIntervalStart, pow_zero,
        zero_add]
      exact ⟨fun hx ↦ ⟨Fin.elim0, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
  | succ n ih =>
      have hpow : (1 / 3 : ℝ) ^ (n + 1) = (1 / 3 : ℝ) ^ n / 3 := by ring
      rw [preCantorSet_succ, ih]
      ext x
      simp only [mem_union, mem_image, mem_iUnion]
      constructor
      · rintro (⟨y, ⟨t, hy⟩, rfl⟩ | ⟨y, ⟨t, hy⟩, rfl⟩)
        · refine ⟨Fin.cons 0 t, ?_⟩
          simp only [cantorInterval, cantorIntervalStart, Fin.cons_zero, Fin.cons_succ,
            Fin.val_zero, ↓reduceIte, mem_Icc, hpow] at hy ⊢
          constructor <;> linarith [hy.1, hy.2]
        · refine ⟨Fin.cons 1 t, ?_⟩
          simp only [cantorInterval, cantorIntervalStart, Fin.cons_zero, Fin.cons_succ,
            Fin.val_one, Nat.one_ne_zero, ↓reduceIte, mem_Icc, hpow] at hy ⊢
          constructor <;> linarith [hy.1, hy.2]
      · rintro ⟨t, ht⟩
        let tail : Fin n → Fin 2 := fun i ↦ t i.succ
        by_cases h0 : (t 0).1 = 0
        · left; refine ⟨3 * x, ⟨tail, ?_⟩, by ring⟩
          simp only [cantorInterval, cantorIntervalStart, h0, ↓reduceIte, mem_Icc, hpow] at ht ⊢
          constructor <;> linarith [ht.1, ht.2]
        · right; refine ⟨3 * x - 2, ⟨tail, ?_⟩, by ring⟩
          simp only [cantorInterval, cantorIntervalStart, h0, ↓reduceIte, mem_Icc, hpow] at ht ⊢
          constructor <;> linarith [ht.1, ht.2]

private lemma ediam_cantorInterval_le (n : ℕ) (t : Fin n → Fin 2) :
    Metric.ediam (cantorInterval n t) ≤ ENNReal.ofReal ((1 / 3 : ℝ) ^ n) := by
  refine Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
  simp only [cantorInterval, mem_Icc] at hx hy
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private lemma two_mul_one_third_rpow_log2DivLog3 :
    (2 : ℝ) * ((1 / 3 : ℝ) ^ (Real.log 2 / Real.log 3)) = 1 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hpow : (1 / 3 : ℝ) ^ (Real.log 2 / Real.log 3) = (2 : ℝ)⁻¹ := by
    rw [one_div, Real.inv_rpow (by positivity), Real.rpow_def_of_pos (by norm_num),
      mul_div_cancel₀ _ hlog3.ne', Real.exp_log two_pos]
  rw [hpow]; norm_num

private lemma hausdorffMeasure_cantorSet_le_of_ge {s : ℝ} (hs : Real.log 2 / Real.log 3 ≤ s) :
    μH[s] cantorSet ≤ 1 := by
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((1 / 3 : ℝ) ^ n)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [r, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h0
  have hcov : ∀ n : ℕ, cantorSet ⊆ ⋃ t : Fin n → Fin 2, cantorInterval n t := fun n ↦ by
    rw [← preCantorSet_eq_iUnion_cantorInterval n]
    exact iInter_subset preCantorSet n
  have hle_lim : μH[s] cantorSet ≤
      Filter.liminf (fun n : ℕ ↦ ∑' t : Fin n → Fin 2, Metric.ediam (cantorInterval n t) ^ s)
        atTop :=
    Measure.hausdorffMeasure_le_liminf_tsum s cantorSet r hr cantorInterval
      (Eventually.of_forall ediam_cantorInterval_le) (Eventually.of_forall hcov)
  have hsum_le : ∀ n : ℕ,
      (∑' t : Fin n → Fin 2, Metric.ediam (cantorInterval n t) ^ s) ≤ 1 := fun n ↦ by
    calc ∑' t : Fin n → Fin 2, Metric.ediam (cantorInterval n t) ^ s
        ≤ ∑' _t : Fin n → Fin 2, (ENNReal.ofReal ((1 / 3 : ℝ) ^ n)) ^ s :=
          tsum_le_tsum fun t ↦ ENNReal.rpow_le_rpow (ediam_cantorInterval_le n t) hs0
      _ = (2 : ℝ≥0∞) ^ n * (ENNReal.ofReal ((1 / 3 : ℝ) ^ n)) ^ s := by
          simp [tsum_fintype, nsmul_eq_mul]
      _ = (ENNReal.ofReal (2 * ((1 / 3 : ℝ) ^ s))) ^ n := by
          have hrp : ((1 / 3 : ℝ) ^ n) ^ s = ((1 / 3 : ℝ) ^ s) ^ n := by
            rw [← Real.rpow_natCast (1 / 3 : ℝ) n, ← Real.rpow_mul (by positivity),
              mul_comm (n : ℝ) s, Real.rpow_mul (by positivity), Real.rpow_natCast]
          have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0, hrp,
            ← ENNReal.ofReal_pow (by positivity), h2, ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← mul_pow, ENNReal.ofReal_pow (by positivity)]
      _ ≤ 1 := by
          have hle1 : (2 : ℝ) * (1 / 3 : ℝ) ^ s ≤ 1 := by
            calc (2 : ℝ) * (1 / 3 : ℝ) ^ s
                ≤ 2 * (1 / 3 : ℝ) ^ (Real.log 2 / Real.log 3) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) hs)
                    (by positivity)
              _ = 1 := two_mul_one_third_rpow_log2DivLog3
          exact pow_le_one' (ENNReal.ofReal_le_one.mpr hle1) n
  calc μH[s] cantorSet
      ≤ Filter.liminf (fun n : ℕ ↦ ∑' t : Fin n → Fin 2, Metric.ediam (cantorInterval n t) ^ s)
          atTop := hle_lim
    _ ≤ Filter.liminf (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop := by
        refine Filter.liminf_le_liminf (Eventually.of_forall hsum_le) ?_
        isBoundedDefault
    _ = 1 := Filter.liminf_const 1

/-- **Supercritical Hausdorff nullity on the middle-third Cantor set**: for every
`s > Real.log 2 / Real.log 3`, the `s`-dimensional Hausdorff measure of `cantorSet` is zero. -/
theorem not_hausdorffMeasure_pos_cantorSet_gt {s : ℝ} (hs : Real.log 2 / Real.log 3 < s) :
    μH[s] cantorSet = 0 := by
  set s' := (Real.log 2 / Real.log 3 + s) / 2
  have hs'1 : Real.log 2 / Real.log 3 ≤ s' := by dsimp [s']; linarith
  have hs'2 : s' < s := by dsimp [s']; linarith
  have hfin : μH[s'] cantorSet ≠ ∞ :=
    ((hausdorffMeasure_cantorSet_le_of_ge hs'1).trans_lt ENNReal.one_lt_top).ne
  exact (Measure.hausdorffMeasure_zero_or_top hs'2 cantorSet).resolve_right hfin

/-- **Middle-third Cantor set Hausdorff dimension and Frostman witness**: `cantorUniformMeasure`
is a Borel probability measure supported on `cantorSet` satisfying the Frostman condition at
exponent `s₀ = Real.log 2 / Real.log 3`, establishing `0 < μH[s₀] cantorSet ≤ 1` and
`dimH cantorSet = ENNReal.ofReal (Real.log 2 / Real.log 3)`. -/
theorem middleThirdCantor_log2DivLog3_frostman_wit :
    let s₀ : ℝ := Real.log 2 / Real.log 3
    IsProbabilityMeasure cantorUniformMeasure ∧
    cantorUniformMeasure cantorSetᶜ = 0 ∧
    cantorUniformMeasure cantorSet = 1 ∧
    (∃ C : ℝ≥0∞, C ≠ ⊤ ∧ MeasureTheory.IsFrostmanMeasure cantorUniformMeasure s₀ C ⊤) ∧
    0 < μH[s₀] cantorSet ∧
    μH[s₀] cantorSet ≤ 1 ∧
    dimH cantorSet = ENNReal.ofReal s₀ := by
  let s₀ : ℝ := Real.log 2 / Real.log 3
  have hs₀_pos : 0 ≤ s₀ := by positivity
  obtain ⟨C, hC_top, hfrost⟩ := isFrostmanMeasure_cantorUniformMeasure
  have hH_pos : 0 < μH[s₀] cantorSet := by
    refine pos_iff_ne_zero.mpr (hfrost.hausdorffMeasure_ne_zero ?_)
    simp [cantorUniformMeasure_cantorSet]
  have hH_le : μH[s₀] cantorSet ≤ 1 := hausdorffMeasure_cantorSet_le_of_ge le_rfl
  have hdim_ge : ENNReal.ofReal s₀ ≤ dimH cantorSet := by
    refine hfrost.ofReal_le_dimH ?_
    simp [cantorUniformMeasure_cantorSet]
  have hdim_le : dimH cantorSet ≤ ENNReal.ofReal s₀ := by
    refine dimH_le fun d hd ↦ ?_
    by_contra hlt
    rw [not_le] at hlt
    have hlt' : ENNReal.ofReal s₀ < ENNReal.ofReal (d : ℝ) := by
      simpa [ENNReal.ofReal_coe_nnreal] using hlt
    have hd_real : s₀ < (d : ℝ) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs₀_pos).mp hlt'
    have hzero : μH[(d : ℝ)] cantorSet = 0 := not_hausdorffMeasure_pos_cantorSet_gt hd_real
    rw [hzero] at hd
    exact absurd hd ENNReal.zero_ne_top
  refine ⟨isProbabilityMeasure_cantorUniformMeasure, cantorUniformMeasure_cantorSet_compl,
    cantorUniformMeasure_cantorSet, ⟨C, hC_top, hfrost⟩, hH_pos, hH_le,
    le_antisymm hdim_le hdim_ge⟩

end CantorSet

end PaperLib.MeasureTheory.OuterMeasure

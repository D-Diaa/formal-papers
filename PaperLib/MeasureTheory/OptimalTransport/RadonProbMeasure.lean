module

public import PaperLib.Topology.MetricSpace.BoundedMetricCombinators
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Compactness.SigmaCompact
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.MetricSpace.Completion
import TauCeti.MeasureTheory.Measure.Subtype
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Radon Probability Measures and Couplings on General Metric Spaces

Constructs the type `MeasureTheory.RadonProbMeasure X` of inner-regular (Radon) Borel probability
measures on an arbitrary metric space `X` (without assuming `SecondCountableTopology X`), equipped
with Dirac masses, continuous pushforwards, countable $\sigma$-compact and closed separable
supports, subspace pullbacks, and Radon couplings `MeasureTheory.RadonCoupling`.

Every Radon probability measure (and every countable family of such measures) on a metric space `X`
is supported on a nonempty $\sigma$-compact, hence separable and standard Borel, subspace of `X`,
and therefore also on a nonempty closed separable subspace `Z ⊆ X`. Pulling back along `Subtype.val`
produces a Borel probability measure (and a `TauCeti.WassersteinSpace 1 Z` element whenever `X` is
1-bounded) on a second-countable metric space, while pushing forward along `Subtype.val` embeds
Radon probability measures on `Z` back into `RadonProbMeasure X`. All results are proved under
standard Lean axioms.

## Main declarations

- `MeasureTheory.RadonProbMeasure`: Borel probability measures on a metric space `X` (for `borel X`)
  satisfying `Measure.InnerRegularCompactLTTop`, with `dirac`, `map`, `map_id`, `map_comp`, and
  `map_dirac`.
- `MeasureTheory.RadonProbMeasure.exists_isSigmaCompact_support`,
  `exists_isSigmaCompact_support_countable`, `exists_isClosed_isSeparable_support`,
  `exists_isClosed_isSeparable_support_countable`, `exists_isClosed_isSeparable_support_pair`:
  countable $\sigma$-compact and closed separable supports for Radon probability measures.
- `MeasureTheory.RadonProbMeasure.comapMeasure`, `comapProba`, `comapWasserstein`,
  `ofSubtypeMeasure`: pullback to supporting subspaces and pushforward back to `X`.
- `MeasureTheory.RadonCoupling`: Radon couplings in `RadonProbMeasure (X × X)` (for `borel (X × X)`)
  with `diag`, `swap`, `map`, `prod`, and `toRadon_compl_prod_eq_zero`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal Topology

universe u v w

namespace MeasureTheory

/-! ### Radon Probability Measures on Metric Spaces -/

/-- A Radon (inner-regular by compact sets) Borel probability measure on a metric space `X`,
defined with respect to the canonical Borel $\sigma$-algebra `borel X`. -/
structure RadonProbMeasure (X : Type u) [MetricSpace X] where
  /-- The underlying Borel measure on `X`. -/
  toMeasure : @Measure X (borel X)
  /-- The underlying measure is a probability measure. -/
  isProbabilityMeasure : @IsProbabilityMeasure X (borel X) toMeasure
  /-- The underlying measure is inner regular by compact sets on finite-measure Borel sets. -/
  innerRegular : @Measure.InnerRegularCompactLTTop X (borel X) _ toMeasure

namespace RadonProbMeasure

variable {X : Type u} {Y : Type v} {Z : Type w} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

instance instCoeFun : CoeFun (RadonProbMeasure X) (fun _ ↦ Set X → ℝ≥0∞) :=
  ⟨fun μ s ↦ μ.toMeasure s⟩

@[simp, grind =]
theorem coe_apply (μ : RadonProbMeasure X) (s : Set X) : μ s = μ.toMeasure s := by rfl

/-- Two Radon probability measures are equal iff their underlying Borel measures are equal. -/
@[ext]
theorem ext {μ ν : RadonProbMeasure X} (h : μ.toMeasure = ν.toMeasure) : μ = ν := by
  cases μ
  cases ν
  congr

/-- The map sending a Radon probability measure to its underlying Borel measure is injective. -/
theorem toMeasure_injective :
    Function.Injective (toMeasure : RadonProbMeasure X → @Measure X (borel X)) :=
  fun _ _ h ↦ ext h

@[simp]
theorem measure_univ (μ : RadonProbMeasure X) : μ.toMeasure Set.univ = 1 :=
  @MeasureTheory.measure_univ X (borel X) μ.toMeasure μ.isProbabilityMeasure

theorem measure_le_one (μ : RadonProbMeasure X) (s : Set X) : μ.toMeasure s ≤ 1 := by
  let _ : MeasurableSpace X := borel X
  have := μ.isProbabilityMeasure
  exact prob_le_one

theorem measure_ne_top (μ : RadonProbMeasure X) (s : Set X) : μ.toMeasure s ≠ ⊤ := by
  let _ : MeasurableSpace X := borel X
  have := μ.isProbabilityMeasure
  exact MeasureTheory.measure_ne_top μ.toMeasure s

/-- Every metric space supporting a Radon probability measure is nonempty. -/
theorem nonempty_of_radonProbMeasure (μ : RadonProbMeasure X) : Nonempty X := by
  let _ : MeasurableSpace X := borel X
  have := μ.isProbabilityMeasure
  exact Measure.nonempty_of_neZero μ.toMeasure

/-- The Dirac point mass at `x : X` as a Radon probability measure. -/
noncomputable def dirac (x : X) : RadonProbMeasure X where
  toMeasure := @Measure.dirac X (borel X) x
  isProbabilityMeasure := @Measure.dirac.isProbabilityMeasure X (borel X) x
  innerRegular := by
    let _ : MeasurableSpace X := borel X
    have : BorelSpace X := ⟨rfl⟩
    refine ⟨fun A hA r hr ↦ ?_⟩
    by_cases hx : x ∈ A
    · refine ⟨{x}, Set.singleton_subset_iff.mpr hx, isCompact_singleton, ?_⟩
      simpa [Measure.dirac_apply' _ hA.1, hx] using hr
    · rw [Measure.dirac_apply' _ hA.1, Set.indicator_of_notMem hx] at hr
      exact False.elim (not_lt_of_ge zero_le hr)

@[simp, grind =]
theorem toMeasure_dirac (x : X) :
    (dirac x).toMeasure = @Measure.dirac X (borel X) x := by rfl

/-- The Dirac embedding `x ↦ dirac x` is injective. -/
theorem dirac_injective : Function.Injective (dirac : X → RadonProbMeasure X) := by
  intro x y h
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have h1 : (Measure.dirac x : Measure X) {x} = (Measure.dirac y : Measure X) {x} :=
    congrArg (fun ν : RadonProbMeasure X ↦ ν.toMeasure {x}) h
  rw [Measure.dirac_apply' _ (measurableSet_singleton x),
    Measure.dirac_apply' _ (measurableSet_singleton x)] at h1
  by_contra hne
  have hx : ({x} : Set X).indicator 1 x = (1 : ℝ≥0∞) := by simp
  have hy : ({x} : Set X).indicator 1 y = (0 : ℝ≥0∞) := by
    simp [Set.indicator_of_notMem, Ne.symm hne]
  rw [hx, hy] at h1
  exact one_ne_zero h1

noncomputable instance instNonempty [Nonempty X] : Nonempty (RadonProbMeasure X) :=
  ⟨dirac (Classical.arbitrary X)⟩

/-- Pushforward of a Radon probability measure along a continuous map. -/
noncomputable def map (f : X → Y) (hf : Continuous f) (μ : RadonProbMeasure X) :
    RadonProbMeasure Y where
  toMeasure := @Measure.map X Y (borel X) (borel Y) f μ.toMeasure
  isProbabilityMeasure := by
    let _ : MeasurableSpace X := borel X
    let _ : MeasurableSpace Y := borel Y
    have : BorelSpace X := ⟨rfl⟩
    have : BorelSpace Y := ⟨rfl⟩
    have := μ.isProbabilityMeasure
    exact (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance
  innerRegular := by
    let _ : MeasurableSpace X := borel X
    let _ : MeasurableSpace Y := borel Y
    have : BorelSpace X := ⟨rfl⟩
    have : BorelSpace Y := ⟨rfl⟩
    have := μ.innerRegular
    exact Measure.InnerRegularCompactLTTop.map_of_continuous hf

@[simp, grind =]
theorem toMeasure_map (f : X → Y) (hf : Continuous f) (μ : RadonProbMeasure X) :
    (μ.map f hf).toMeasure = @Measure.map X Y (borel X) (borel Y) f μ.toMeasure := by rfl

@[simp]
theorem map_id (μ : RadonProbMeasure X) : μ.map id continuous_id = μ := by
  ext
  let _ : MeasurableSpace X := borel X
  simp [toMeasure_map]

theorem map_comp (g : Y → Z) (hg : Continuous g) (f : X → Y) (hf : Continuous f)
    (μ : RadonProbMeasure X) :
    (μ.map f hf).map g hg = μ.map (g ∘ f) (hg.comp hf) := by
  ext
  let _ : MeasurableSpace X := borel X
  let _ : MeasurableSpace Y := borel Y
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace X := ⟨rfl⟩
  have : BorelSpace Y := ⟨rfl⟩
  have : BorelSpace Z := ⟨rfl⟩
  simp only [toMeasure_map]
  exact Measure.map_map hg.measurable hf.measurable

@[simp]
theorem map_dirac (f : X → Y) (hf : Continuous f) (x : X) :
    (dirac x).map f hf = dirac (f x) := by
  ext
  let _ : MeasurableSpace X := borel X
  let _ : MeasurableSpace Y := borel Y
  have : BorelSpace X := ⟨rfl⟩
  have : BorelSpace Y := ⟨rfl⟩
  simp only [toMeasure_map, toMeasure_dirac]
  exact Measure.map_dirac' hf.measurable x

/-! ### Separable Supports and Subspace Pullback -/

/-- Every $\sigma$-compact subset of a metric space is separable. -/
theorem isSeparable_of_isSigmaCompact {S : Set X} (hS : IsSigmaCompact S) :
    TopologicalSpace.IsSeparable S := by
  rcases hS with ⟨K, hK, rfl⟩
  exact TopologicalSpace.IsSeparable.iUnion fun n ↦ (hK n).isSeparable

/-- Every $\sigma$-compact subset of a metric space is Borel measurable. -/
theorem measurableSet_of_isSigmaCompact {S : Set X} (hS : IsSigmaCompact S) :
    @MeasurableSet X (borel X) S := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  rcases hS with ⟨K, hK, rfl⟩
  exact MeasurableSet.iUnion fun n ↦ (hK n).isClosed.measurableSet

/-- Subtype inclusion of a Borel subset `S ⊆ X` is a measurable embedding for `borel S` and
`borel X`. -/
theorem measurableEmbedding_subtypeVal {S : Set X}
    (hS : @MeasurableSet X (borel X) S) :
    @MeasurableEmbedding S X (borel S) (borel X) Subtype.val := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have heq : (borel S : MeasurableSpace S) = Subtype.instMeasurableSpace := by
    change borel S = (borel X).comap Subtype.val
    exact borel_comap
  rw [heq]
  exact MeasurableEmbedding.subtype_coe hS

/-- Product subtype inclusion `S × S → X × X` for a Borel separable subset `S ⊆ X` is a measurable
embedding for the product Borel $\sigma$-algebra on `S × S` and `borel (X × X)`. -/
theorem measurableEmbedding_prodMap_subtypeVal {S : Set X}
    (hS : @MeasurableSet X (borel X) S) (hsep : TopologicalSpace.IsSeparable S) :
    @MeasurableEmbedding (S × S) (X × X)
      (@Prod.instMeasurableSpace S S (borel S) (borel S)) (borel (X × X))
      (Prod.map Subtype.val Subtype.val) := by
  let _ : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  have : SecondCountableTopology S := hsep.secondCountableTopology
  have hprod : (@Prod.instMeasurableSpace S S (borel S) (borel S)) = borel (S × S) :=
    (Prod.borelSpace (α := S) (β := S)).measurable_eq
  have hemb : Topology.IsEmbedding (Prod.map (Subtype.val : S → X) (Subtype.val : S → X)) :=
    Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.subtypeVal
  have hcomap : borel (S × S) =
      (borel (X × X)).comap (Prod.map (Subtype.val : S → X) (Subtype.val : S → X)) := by
    have hind : (inferInstance : TopologicalSpace (S × S)) =
        TopologicalSpace.induced (Prod.map (Subtype.val : S → X) (Subtype.val : S → X))
          (inferInstance : TopologicalSpace (X × X)) := hemb.eq_induced
    exact (congrArg (@borel (S × S)) hind).trans
      (@borel_comap (S × S) (X × X) (Prod.map Subtype.val Subtype.val) inferInstance)
  have hrange : @MeasurableSet (X × X) (borel (X × X)) (S ×ˢ S) := by
    let _ : MeasurableSpace X := borel X
    let _ : MeasurableSpace (X × X) := borel (X × X)
    have : BorelSpace X := ⟨rfl⟩
    have : BorelSpace (X × X) := ⟨rfl⟩
    exact (continuous_fst.measurable hS).inter (continuous_snd.measurable hS)
  rw [hprod]
  let _ : MeasurableSpace (S × S) := borel (S × S)
  let _ : MeasurableSpace (X × X) := borel (X × X)
  have : BorelSpace (S × S) := ⟨rfl⟩
  have : BorelSpace (X × X) := ⟨rfl⟩
  refine ⟨Subtype.val_injective.prodMap Subtype.val_injective, hemb.continuous.measurable, ?_⟩
  intro U hU
  rw [hcomap] at hU
  rcases hU with ⟨V, hV, rfl⟩
  rw [Set.image_preimage_eq_inter_range, Set.range_prodMap, Subtype.range_coe]
  exact hV.inter hrange

private theorem polishSpace_induced_equiv {α β : Type*} (e : α ≃ β) [TopologicalSpace β]
    [PolishSpace β] : @PolishSpace α (TopologicalSpace.induced e ‹TopologicalSpace β›) := by
  let _ : TopologicalSpace α := TopologicalSpace.induced e ‹TopologicalSpace β›
  let e' : α ≃ₜ β :=
    { toEquiv := e
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr (by simpa using continuous_id) }
  exact e'.isClosedEmbedding.polishSpace

private theorem standardBorelSpace_of_homeomorph {α β : Type*} (tα : TopologicalSpace α)
    (tβ : TopologicalSpace β) (e : @Homeomorph α β tα tβ)
    (hβ : @StandardBorelSpace β (@borel β tβ)) :
    @StandardBorelSpace α (@borel α tα) := by
  obtain ⟨tR, htR_bor, htR_pol⟩ := hβ
  have hpol : @PolishSpace α (TopologicalSpace.induced e tR) :=
    @polishSpace_induced_equiv α β (@Homeomorph.toEquiv α β tα tβ e) tR htR_pol
  have hbor : @BorelSpace α (TopologicalSpace.induced e tR) (@borel α tα) := by
    refine @BorelSpace.mk α (TopologicalSpace.induced e tR) (@borel α tα) ?_
    have hind : tα = TopologicalSpace.induced e tβ := @Topology.IsInducing.eq_induced α β tα tβ e
      (@Homeomorph.isInducing α β tα tβ e)
    have h1 : (@borel α tα) = (@borel β tβ).comap e :=
      (congrArg (@borel α) hind).trans (@borel_comap α β e tβ)
    have h2 : (@borel β tβ) = @borel β tR := @BorelSpace.measurable_eq β tR (@borel β tβ) htR_bor
    have h3 : (@borel β tR).comap e = @borel α (TopologicalSpace.induced e tR) :=
      (@borel_comap α β e tR).symm
    exact (h1.trans (congrArg (MeasurableSpace.comap e) h2)).trans h3
  exact @StandardBorelSpace.mk α (@borel α tα) ⟨TopologicalSpace.induced e tR, hbor, hpol⟩

/-- Every $\sigma$-compact subset of a metric space is standard Borel for `borel S`. -/
theorem standardBorelSpace_of_isSigmaCompact {S : Set X} (hS : IsSigmaCompact S) :
    @StandardBorelSpace S (borel S) := by
  have hsep : TopologicalSpace.IsSeparable S := isSeparable_of_isSigmaCompact hS
  have : TopologicalSpace.SeparableSpace S := hsep.separableSpace
  have : SecondCountableTopology S := hsep.secondCountableTopology
  have : SigmaCompactSpace S := isSigmaCompact_iff_sigmaCompactSpace.mp hS
  let f : S → UniformSpace.Completion S := (↑)
  have hf_iso : Isometry f := UniformSpace.Completion.coe_isometry
  have hf_emb : Topology.IsEmbedding f := hf_iso.isEmbedding
  have hC_sep : TopologicalSpace.SeparableSpace (UniformSpace.Completion S) :=
    (UniformSpace.Completion.denseRange_coe (α := S)).separableSpace hf_iso.continuous
  have : SecondCountableTopology (UniformSpace.Completion S) :=
    UniformSpace.secondCountable_of_separable (UniformSpace.Completion S)
  have : PolishSpace (UniformSpace.Completion S) := inferInstance
  let _ : MeasurableSpace (UniformSpace.Completion S) := borel (UniformSpace.Completion S)
  have : BorelSpace (UniformSpace.Completion S) := ⟨rfl⟩
  have hR_sc : IsSigmaCompact (Set.range f) := by
    rw [← Set.image_univ]
    exact isSigmaCompact_univ.image hf_emb.continuous
  have hR_meas : MeasurableSet (Set.range f) := by
    rcases hR_sc with ⟨K, hK, hKeq⟩
    rw [← hKeq]
    exact MeasurableSet.iUnion fun n ↦ (hK n).isClosed.measurableSet
  have hR_sb : StandardBorelSpace (Set.range f) := hR_meas.standardBorel
  have hbr : (@Subtype.instMeasurableSpace (UniformSpace.Completion S)
      (fun x ↦ x ∈ Set.range f) (borel (UniformSpace.Completion S))) =
      borel (Set.range f) := by
    change (borel (UniformSpace.Completion S)).comap Subtype.val = borel (Set.range f)
    exact (@borel_comap (Set.range f) (UniformSpace.Completion S) Subtype.val inferInstance).symm
  have hR_sb' : @StandardBorelSpace (Set.range f) (borel (Set.range f)) := by
    rw [← hbr]; exact hR_sb
  exact standardBorelSpace_of_homeomorph inferInstance inferInstance hf_emb.toHomeomorph hR_sb'

/-- Every Radon probability measure is supported on a nonempty $\sigma$-compact (hence separable)
subset of `X`. -/
theorem exists_isSigmaCompact_support (μ : RadonProbMeasure X) :
    ∃ S : Set X, IsSigmaCompact S ∧ TopologicalSpace.IsSeparable S ∧ S.Nonempty ∧
      μ.toMeasure Sᶜ = 0 := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have := μ.isProbabilityMeasure
  have := μ.innerRegular
  have hK : ∀ n : ℕ, ∃ K : Set X, IsCompact K ∧ μ.toMeasure Kᶜ ≤ (n + 1 : ℝ≥0∞)⁻¹ := by
    intro n
    have hpos : (0 : ℝ≥0∞) < (n + 1 : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_pos.mpr (by simp)
    have hlt : 1 - (n + 1 : ℝ≥0∞)⁻¹ < μ.toMeasure Set.univ := by
      rw [μ.measure_univ]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
    obtain ⟨K, -, hKc, hKgt⟩ :=
      MeasurableSet.exists_lt_isCompact_of_ne_top MeasurableSet.univ (μ.measure_ne_top _) hlt
    refine ⟨K, hKc, ?_⟩
    rw [measure_compl hKc.isClosed.measurableSet (μ.measure_ne_top _), μ.measure_univ]
    exact tsub_le_iff_left.mpr <| le_of_lt <| by
      calc (1 : ℝ≥0∞) = (1 - (n + 1 : ℝ≥0∞)⁻¹) + (n + 1 : ℝ≥0∞)⁻¹ := by
            rw [tsub_add_cancel_of_le]
            exact ENNReal.inv_le_one.mpr (by norm_cast; omega)
        _ < μ.toMeasure K + (n + 1 : ℝ≥0∞)⁻¹ :=
            ENNReal.add_lt_add_right (ENNReal.inv_ne_top.mpr (by positivity)) hKgt
  choose K hKc hKbd using hK
  refine ⟨⋃ n, K n, isSigmaCompact_iUnion_of_isCompact K hKc,
    isSeparable_of_isSigmaCompact (isSigmaCompact_iUnion_of_isCompact K hKc), ?_, ?_⟩
  · have hzero : μ.toMeasure (⋃ n, K n)ᶜ = 0 := by
      refine le_antisymm ?_ zero_le
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [zero_add]
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.mpr hε.ne')
      calc μ.toMeasure (⋃ k, K k)ᶜ ≤ μ.toMeasure (K n)ᶜ :=
            measure_mono (Set.compl_subset_compl.mpr (Set.subset_iUnion K n))
        _ ≤ (n + 1 : ℝ≥0∞)⁻¹ := hKbd n
        _ ≤ (n : ℝ≥0∞)⁻¹ := by
            by_cases hn0 : n = 0
            · subst hn0; simp
            · exact ENNReal.inv_le_inv.mpr (by norm_cast; omega)
        _ ≤ (ε : ℝ≥0∞) := by
            by_cases hn0 : n = 0
            · subst hn0; simp at hn
            · exact hn.le
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.compl_empty, μ.measure_univ] at hzero
    exact one_ne_zero hzero
  · refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.mpr hε.ne')
    have hn_pos : 0 < n := by
      by_contra h0
      have : n = 0 := Nat.eq_zero_of_not_pos h0
      subst this
      simp at hn
    calc μ.toMeasure (⋃ k, K k)ᶜ ≤ μ.toMeasure (K n)ᶜ :=
          measure_mono (Set.compl_subset_compl.mpr (Set.subset_iUnion K n))
      _ ≤ (n + 1 : ℝ≥0∞)⁻¹ := hKbd n
      _ ≤ (n : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr (by norm_cast; omega)
      _ ≤ (ε : ℝ≥0∞) := hn.le

/-- Every countable family of Radon probability measures admits a common nonempty $\sigma$-compact
(hence separable) support. -/
theorem exists_isSigmaCompact_support_countable (μs : ℕ → RadonProbMeasure X) :
    ∃ S : Set X, IsSigmaCompact S ∧ TopologicalSpace.IsSeparable S ∧ S.Nonempty ∧
      ∀ n, (μs n).toMeasure Sᶜ = 0 := by
  choose S hSc _ hSne hSnull using fun n ↦ exists_isSigmaCompact_support (μs n)
  refine ⟨⋃ n, S n, isSigmaCompact_iUnion S hSc,
    isSeparable_of_isSigmaCompact (isSigmaCompact_iUnion S hSc),
    (hSne 0).mono (Set.subset_iUnion S 0), fun n ↦ ?_⟩
  let _ : MeasurableSpace X := borel X
  exact measure_mono_null (Set.compl_subset_compl.mpr (Set.subset_iUnion S n)) (hSnull n)

/-- Every Radon probability measure is supported on a nonempty closed separable subset of `X`. -/
theorem exists_isClosed_isSeparable_support (μ : RadonProbMeasure X) :
    ∃ Z : Set X, IsClosed Z ∧ TopologicalSpace.IsSeparable Z ∧ Z.Nonempty ∧
      μ.toMeasure Zᶜ = 0 := by
  obtain ⟨S, _, hsep, hne, hnull⟩ := exists_isSigmaCompact_support μ
  refine ⟨closure S, isClosed_closure, hsep.closure, hne.closure, ?_⟩
  let _ : MeasurableSpace X := borel X
  exact measure_mono_null (Set.compl_subset_compl.mpr subset_closure) hnull

/-- Every countable family of Radon probability measures admits a common nonempty closed separable
support. -/
theorem exists_isClosed_isSeparable_support_countable (μs : ℕ → RadonProbMeasure X) :
    ∃ Z : Set X, IsClosed Z ∧ TopologicalSpace.IsSeparable Z ∧ Z.Nonempty ∧
      ∀ n, (μs n).toMeasure Zᶜ = 0 := by
  obtain ⟨S, _, hsep, hne, hnull⟩ := exists_isSigmaCompact_support_countable μs
  refine ⟨closure S, isClosed_closure, hsep.closure, hne.closure, fun n ↦ ?_⟩
  let _ : MeasurableSpace X := borel X
  exact measure_mono_null (Set.compl_subset_compl.mpr subset_closure) (hnull n)

/-- Any pair of Radon probability measures admits a common nonempty closed separable support. -/
theorem exists_isClosed_isSeparable_support_pair (μ ν : RadonProbMeasure X) :
    ∃ Z : Set X, IsClosed Z ∧ TopologicalSpace.IsSeparable Z ∧ Z.Nonempty ∧
      μ.toMeasure Zᶜ = 0 ∧ ν.toMeasure Zᶜ = 0 := by
  let μs : ℕ → RadonProbMeasure X := fun n ↦ if n = 0 then μ else ν
  obtain ⟨Z, hZc, hZsep, hZne, hZnull⟩ := exists_isClosed_isSeparable_support_countable μs
  exact ⟨Z, hZc, hZsep, hZne, hZnull 0, hZnull 1⟩

/-- Pullback of a Radon probability measure to a subset `Z ⊆ X` equipped with `borel Z`. -/
noncomputable def comapMeasure (μ : RadonProbMeasure X) (Z : Set X) : @Measure Z (borel Z) :=
  @Measure.comap Z X (borel Z) (borel X) Subtype.val μ.toMeasure

theorem comapMeasure_def (μ : RadonProbMeasure X) (Z : Set X) :
    μ.comapMeasure Z = @Measure.comap Z X (borel Z) (borel X) Subtype.val μ.toMeasure := by rfl

private theorem measure_inter_eq_of_null_compl_borel {α : Type*} (m : MeasurableSpace α)
    (μ : @Measure α m) (A Z : Set α) (hZ : μ Zᶜ = 0) :
    μ (A ∩ Z) = μ A := by
  let _ := m
  rw [Set.inter_comm]
  refine Measure.measure_inter_eq_of_ae ?_
  rw [ae_iff]
  exact hZ

/-- Pushing `μ.comapMeasure Z` back along `Subtype.val` recovers `μ.toMeasure` whenever `Z` is
Borel and has full `μ`-measure. -/
theorem map_val_comapMeasure (μ : RadonProbMeasure X) {Z : Set X}
    (hZ : @MeasurableSet X (borel X) Z) (hμ : μ.toMeasure Zᶜ = 0) :
    @Measure.map Z X (borel Z) (borel X) Subtype.val (μ.comapMeasure Z) = μ.toMeasure := by
  let _ : MeasurableSpace X := borel X
  let _ : MeasurableSpace Z := borel Z
  have hemb := measurableEmbedding_subtypeVal hZ
  ext s hs
  rw [Measure.map_apply hemb.measurable hs, comapMeasure_def,
    hemb.comap_apply, Set.image_preimage_eq_inter_range, Subtype.range_coe]
  exact measure_inter_eq_of_null_compl_borel (borel X) μ.toMeasure s Z hμ

/-- The pullback `μ.comapMeasure Z` is a probability measure whenever `Z` is Borel with full
`μ`-measure. -/
theorem isProbabilityMeasure_comapMeasure (μ : RadonProbMeasure X) {Z : Set X}
    (hZ : @MeasurableSet X (borel X) Z) (hμ : μ.toMeasure Zᶜ = 0) :
    @IsProbabilityMeasure Z (borel Z) (μ.comapMeasure Z) := by
  let _ : MeasurableSpace X := borel X
  let _ : MeasurableSpace Z := borel Z
  have hemb := measurableEmbedding_subtypeVal hZ
  refine ⟨?_⟩
  rw [comapMeasure_def, hemb.comap_apply, Set.image_univ, Subtype.range_coe]
  have : μ.toMeasure Z = μ.toMeasure (Set.univ ∩ Z) := by simp
  rw [this, measure_inter_eq_of_null_compl_borel (borel X) μ.toMeasure Set.univ Z hμ,
    μ.measure_univ]

/-- The pullback `μ.comapMeasure Z` is inner regular by compacts whenever `Z` is Borel. -/
theorem innerRegular_comapMeasure (μ : RadonProbMeasure X) {Z : Set X}
    (hZ : @MeasurableSet X (borel X) Z) :
    @Measure.InnerRegularCompactLTTop Z (borel Z) _ (μ.comapMeasure Z) := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have := μ.innerRegular
  have heq : (borel Z : MeasurableSpace Z) = Subtype.instMeasurableSpace := by
    change borel Z = (borel X).comap Subtype.val
    exact borel_comap
  rw [comapMeasure_def]
  convert Measure.InnerRegularCompactLTTop.comap_subtype_coe (μ := μ.toMeasure) hZ

/-- Pullback of a Radon probability measure supported on a closed set `Z` as a
`ProbabilityMeasure Z`. -/
noncomputable def comapProba (μ : RadonProbMeasure X) {Z : Set X} (hZ : IsClosed Z)
    (hμ : μ.toMeasure Zᶜ = 0) : @ProbabilityMeasure Z (borel Z) :=
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  ⟨μ.comapMeasure Z, μ.isProbabilityMeasure_comapMeasure hZ.measurableSet hμ⟩

@[simp, grind =]
theorem toMeasure_comapProba (μ : RadonProbMeasure X) {Z : Set X} (hZ : IsClosed Z)
    (hμ : μ.toMeasure Zᶜ = 0) :
    @ProbabilityMeasure.toMeasure Z (borel Z) (μ.comapProba hZ hμ) = μ.comapMeasure Z := by
  rfl

theorem comapProba_def (μ : RadonProbMeasure X) {Z : Set X} (hZ : IsClosed Z)
    (hμ : μ.toMeasure Zᶜ = 0) :
    μ.comapProba hZ hμ =
      let _ : MeasurableSpace X := borel X
      have : BorelSpace X := ⟨rfl⟩
      ⟨μ.comapMeasure Z, μ.isProbabilityMeasure_comapMeasure hZ.measurableSet hμ⟩ := by
  rfl

/-- Pullback of a Radon probability measure on a 1-bounded metric space supported on a closed set
`Z` as an element of `TauCeti.WassersteinSpace 1 Z`. -/
noncomputable def comapWasserstein [Metric.IsOneBoundedMetric X] (μ : RadonProbMeasure X)
    {Z : Set X} (hZ : IsClosed Z) (hμ : μ.toMeasure Zᶜ = 0) :
    @TauCeti.WassersteinSpace 1 Z (borel Z) _ := by
  let _ : MeasurableSpace X := borel X
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace X := ⟨rfl⟩
  have : BorelSpace Z := ⟨rfl⟩
  have hprob : IsProbabilityMeasure (μ.comapProba hZ hμ : Measure Z) :=
    (μ.comapProba hZ hμ).prop
  have hne : Nonempty Z := Measure.nonempty_of_neZero (μ.comapProba hZ hμ : Measure Z)
  have hbdd : BoundedSpace Z :=
    ⟨Metric.isBounded_iff.mpr ⟨1, fun x _ y _ ↦ Metric.IsOneBoundedMetric.dist_le_one x.1 y.1⟩⟩
  exact TauCeti.WassersteinSpace.mk (μ.comapProba hZ hμ)
    (TauCeti.hasFiniteMoment_of_boundedSpace (μ.comapProba hZ hμ : Measure Z))

@[simp, grind =]
theorem coe_comapWasserstein [Metric.IsOneBoundedMetric X] (μ : RadonProbMeasure X)
    {Z : Set X} (hZ : IsClosed Z) (hμ : μ.toMeasure Zᶜ = 0) :
    @ProbabilityMeasure.toMeasure Z (borel Z)
      (@TauCeti.WassersteinSpace.toProbabilityMeasure Z 1 (borel Z) _
        (μ.comapWasserstein hZ hμ)) = μ.comapMeasure Z := by
  let _ : MeasurableSpace X := borel X
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace X := ⟨rfl⟩
  have : BorelSpace Z := ⟨rfl⟩
  change ((TauCeti.WassersteinSpace.toProbabilityMeasure (μ.comapWasserstein hZ hμ)) :
    Measure Z) = μ.comapMeasure Z
  rw [comapWasserstein, TauCeti.WassersteinSpace.coe_mk]
  rfl

theorem comapWasserstein_def [Metric.IsOneBoundedMetric X] (μ : RadonProbMeasure X)
    {Z : Set X} (hZ : IsClosed Z) (hμ : μ.toMeasure Zᶜ = 0) :
    μ.comapWasserstein hZ hμ =
      let _ : MeasurableSpace X := borel X
      let _ : MeasurableSpace Z := borel Z
      have : BorelSpace X := ⟨rfl⟩
      have : BorelSpace Z := ⟨rfl⟩
      have : IsProbabilityMeasure (μ.comapProba hZ hμ : Measure Z) :=
        (μ.comapProba hZ hμ).prop
      have : Nonempty Z := Measure.nonempty_of_neZero (μ.comapProba hZ hμ : Measure Z)
      have : BoundedSpace Z :=
        ⟨Metric.isBounded_iff.mpr ⟨1, fun x _ y _ ↦ Metric.IsOneBoundedMetric.dist_le_one x.1 y.1⟩⟩
      TauCeti.WassersteinSpace.mk (μ.comapProba hZ hμ)
        (TauCeti.hasFiniteMoment_of_boundedSpace (μ.comapProba hZ hμ : Measure Z)) := by
  rfl

/-- Pushforward of a Radon probability measure on a subspace `Z ⊆ X` back to
`RadonProbMeasure X`. -/
noncomputable def ofSubtypeMeasure {Z : Set X} (ν : @Measure Z (borel Z))
    [hν : @IsProbabilityMeasure Z (borel Z) ν]
    [hreg : @Measure.InnerRegularCompactLTTop Z (borel Z) _ ν] : RadonProbMeasure X :=
  (⟨ν, hν, hreg⟩ : RadonProbMeasure Z).map Subtype.val continuous_subtype_val

@[simp, grind =]
theorem toMeasure_ofSubtypeMeasure {Z : Set X} (ν : @Measure Z (borel Z))
    [hν : @IsProbabilityMeasure Z (borel Z) ν]
    [hreg : @Measure.InnerRegularCompactLTTop Z (borel Z) _ ν] :
    (ofSubtypeMeasure ν).toMeasure = @Measure.map Z X (borel Z) (borel X) Subtype.val ν := by rfl

theorem ofSubtypeMeasure_def {Z : Set X} (ν : @Measure Z (borel Z))
    [hν : @IsProbabilityMeasure Z (borel Z) ν]
    [hreg : @Measure.InnerRegularCompactLTTop Z (borel Z) _ ν] :
    ofSubtypeMeasure ν =
      (⟨ν, hν, hreg⟩ : RadonProbMeasure Z).map Subtype.val continuous_subtype_val := by
  rfl

theorem ofSubtypeMeasure_compl_eq_zero {Z : Set X} (hZ : @MeasurableSet X (borel X) Z)
    (ν : @Measure Z (borel Z)) [hν : @IsProbabilityMeasure Z (borel Z) ν]
    [hreg : @Measure.InnerRegularCompactLTTop Z (borel Z) _ ν] :
    (ofSubtypeMeasure ν).toMeasure Zᶜ = 0 := by
  let _ : MeasurableSpace X := borel X
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace X := ⟨rfl⟩
  have : BorelSpace Z := ⟨rfl⟩
  rw [toMeasure_ofSubtypeMeasure, Measure.map_apply continuous_subtype_val.measurable hZ.compl]
  have : (Subtype.val : Z → X) ⁻¹' Zᶜ = ∅ := by ext ⟨x, _⟩; simp
  rw [this, measure_empty]

theorem comapMeasure_ofSubtypeMeasure {Z : Set X} (hZ : @MeasurableSet X (borel X) Z)
    (ν : @Measure Z (borel Z)) [hν : @IsProbabilityMeasure Z (borel Z) ν]
    [hreg : @Measure.InnerRegularCompactLTTop Z (borel Z) _ ν] :
    (ofSubtypeMeasure ν).comapMeasure Z = ν := by
  let _ : MeasurableSpace X := borel X
  let _ : MeasurableSpace Z := borel Z
  have hemb := measurableEmbedding_subtypeVal hZ
  ext s hs
  rw [comapMeasure_def, toMeasure_ofSubtypeMeasure,
    hemb.comap_apply, hemb.map_apply, Set.preimage_image_eq _ Subtype.val_injective]

end RadonProbMeasure

/-! ### Radon Couplings -/

/-- A Radon coupling between two Radon probability measures `μ` and `ν` on a metric space `X`:
a Radon probability measure on `X × X` (with `borel (X × X)`) whose marginals are `μ` and `ν`. -/
structure RadonCoupling {X : Type u} [MetricSpace X] (μ ν : RadonProbMeasure X) where
  /-- The joint Radon probability measure on `X × X`. -/
  toRadon : RadonProbMeasure (X × X)
  /-- The first marginal equals `μ`. -/
  fst_eq : @Measure.map (X × X) X (borel (X × X)) (borel X) Prod.fst toRadon.toMeasure =
    μ.toMeasure
  /-- The second marginal equals `ν`. -/
  snd_eq : @Measure.map (X × X) X (borel (X × X)) (borel X) Prod.snd toRadon.toMeasure =
    ν.toMeasure

namespace RadonCoupling

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- Two Radon couplings are equal iff their joint Radon probability measures coincide. -/
@[ext]
theorem ext {μ ν : RadonProbMeasure X} {ω₁ ω₂ : RadonCoupling μ ν}
    (h : ω₁.toRadon = ω₂.toRadon) : ω₁ = ω₂ := by
  cases ω₁
  cases ω₂
  congr

/-- The diagonal coupling of a Radon probability measure with itself. -/
noncomputable def diag (μ : RadonProbMeasure X) : RadonCoupling μ μ where
  toRadon := μ.map (fun x ↦ (x, x)) (continuous_id.prodMk continuous_id)
  fst_eq := by
    let _ : MeasurableSpace X := borel X
    let _ : MeasurableSpace (X × X) := borel (X × X)
    have : BorelSpace X := ⟨rfl⟩
    have : BorelSpace (X × X) := ⟨rfl⟩
    have hdiag : Measurable (fun x : X ↦ (x, x)) :=
      (continuous_id.prodMk continuous_id).measurable
    rw [RadonProbMeasure.toMeasure_map]
    change Measure.map Prod.fst (Measure.map (fun x ↦ (x, x)) μ.toMeasure) = μ.toMeasure
    rw [Measure.map_map continuous_fst.measurable hdiag]
    exact Measure.map_id'
  snd_eq := by
    let _ : MeasurableSpace X := borel X
    let _ : MeasurableSpace (X × X) := borel (X × X)
    have : BorelSpace X := ⟨rfl⟩
    have : BorelSpace (X × X) := ⟨rfl⟩
    have hdiag : Measurable (fun x : X ↦ (x, x)) :=
      (continuous_id.prodMk continuous_id).measurable
    rw [RadonProbMeasure.toMeasure_map]
    change Measure.map Prod.snd (Measure.map (fun x ↦ (x, x)) μ.toMeasure) = μ.toMeasure
    rw [Measure.map_map continuous_snd.measurable hdiag]
    exact Measure.map_id'

@[simp, grind =]
theorem toRadon_diag (μ : RadonProbMeasure X) :
    (diag μ).toRadon = μ.map (fun x ↦ (x, x)) (continuous_id.prodMk continuous_id) := by rfl

/-- Swapping the coordinates of a Radon coupling. -/
noncomputable def swap {μ ν : RadonProbMeasure X} (ω : RadonCoupling μ ν) :
    RadonCoupling ν μ where
  toRadon := ω.toRadon.map Prod.swap continuous_swap
  fst_eq := by
    let _ : MeasurableSpace X := borel X
    let _ : MeasurableSpace (X × X) := borel (X × X)
    have : BorelSpace X := ⟨rfl⟩
    have : BorelSpace (X × X) := ⟨rfl⟩
    rw [RadonProbMeasure.toMeasure_map]
    change Measure.map Prod.fst (Measure.map Prod.swap ω.toRadon.toMeasure) = ν.toMeasure
    rw [Measure.map_map continuous_fst.measurable continuous_swap.measurable]
    exact ω.snd_eq
  snd_eq := by
    let _ : MeasurableSpace X := borel X
    let _ : MeasurableSpace (X × X) := borel (X × X)
    have : BorelSpace X := ⟨rfl⟩
    have : BorelSpace (X × X) := ⟨rfl⟩
    rw [RadonProbMeasure.toMeasure_map]
    change Measure.map Prod.snd (Measure.map Prod.swap ω.toRadon.toMeasure) = μ.toMeasure
    rw [Measure.map_map continuous_snd.measurable continuous_swap.measurable]
    exact ω.fst_eq

@[simp, grind =]
theorem toRadon_swap {μ ν : RadonProbMeasure X} (ω : RadonCoupling μ ν) :
    ω.swap.toRadon = ω.toRadon.map Prod.swap continuous_swap := by rfl

/-- Pushforward of a Radon coupling along a continuous map `f : X → Y`. -/
noncomputable def map (f : X → Y) (hf : Continuous f) {μ ν : RadonProbMeasure X}
    (ω : RadonCoupling μ ν) : RadonCoupling (μ.map f hf) (ν.map f hf) where
  toRadon := ω.toRadon.map (Prod.map f f) (hf.prodMap hf)
  fst_eq := by
    let _ : MeasurableSpace X := borel X
    let _ : MeasurableSpace Y := borel Y
    let _ : MeasurableSpace (X × X) := borel (X × X)
    let _ : MeasurableSpace (Y × Y) := borel (Y × Y)
    have : BorelSpace X := ⟨rfl⟩
    have : BorelSpace Y := ⟨rfl⟩
    have : BorelSpace (X × X) := ⟨rfl⟩
    have : BorelSpace (Y × Y) := ⟨rfl⟩
    rw [RadonProbMeasure.toMeasure_map, RadonProbMeasure.toMeasure_map]
    change Measure.map Prod.fst (Measure.map (Prod.map f f) ω.toRadon.toMeasure) =
      Measure.map f μ.toMeasure
    rw [Measure.map_map continuous_fst.measurable (hf.prodMap hf).measurable,
      show (Prod.fst ∘ Prod.map f f : X × X → Y) = f ∘ Prod.fst from rfl,
      ← Measure.map_map hf.measurable continuous_fst.measurable, ω.fst_eq]
  snd_eq := by
    let _ : MeasurableSpace X := borel X
    let _ : MeasurableSpace Y := borel Y
    let _ : MeasurableSpace (X × X) := borel (X × X)
    let _ : MeasurableSpace (Y × Y) := borel (Y × Y)
    have : BorelSpace X := ⟨rfl⟩
    have : BorelSpace Y := ⟨rfl⟩
    have : BorelSpace (X × X) := ⟨rfl⟩
    have : BorelSpace (Y × Y) := ⟨rfl⟩
    rw [RadonProbMeasure.toMeasure_map, RadonProbMeasure.toMeasure_map]
    change Measure.map Prod.snd (Measure.map (Prod.map f f) ω.toRadon.toMeasure) =
      Measure.map f ν.toMeasure
    rw [Measure.map_map continuous_snd.measurable (hf.prodMap hf).measurable,
      show (Prod.snd ∘ Prod.map f f : X × X → Y) = f ∘ Prod.snd from rfl,
      ← Measure.map_map hf.measurable continuous_snd.measurable, ω.snd_eq]

@[simp, grind =]
theorem toRadon_map (f : X → Y) (hf : Continuous f) {μ ν : RadonProbMeasure X}
    (ω : RadonCoupling μ ν) :
    (ω.map f hf).toRadon = ω.toRadon.map (Prod.map f f) (hf.prodMap hf) := by rfl

private theorem isProbabilityMeasure_cast_prod {S : Type*} [TopologicalSpace S]
    (m : MeasurableSpace (S × S))
    (hprod : (@Prod.instMeasurableSpace S S (borel S) (borel S)) = m)
    (π : @Measure (S × S) (@Prod.instMeasurableSpace S S (borel S) (borel S)))
    (hπ : @IsProbabilityMeasure (S × S) (@Prod.instMeasurableSpace S S (borel S) (borel S)) π) :
    @IsProbabilityMeasure (S × S) m (hprod ▸ π) := by
  cases hprod
  exact hπ

private theorem innerRegular_cast_prod {S : Type*} [TopologicalSpace S]
    (m : MeasurableSpace (S × S))
    (hprod : (@Prod.instMeasurableSpace S S (borel S) (borel S)) = m)
    (π : @Measure (S × S) (@Prod.instMeasurableSpace S S (borel S) (borel S)))
    (hπ : @Measure.InnerRegularCompactLTTop (S × S)
      (@Prod.instMeasurableSpace S S (borel S) (borel S)) _ π) :
    @Measure.InnerRegularCompactLTTop (S × S) m _ (hprod ▸ π) := by
  cases hprod
  exact hπ

private theorem map_cast_prod {S : Type*} {β : Type*} [TopologicalSpace S]
    (m : MeasurableSpace (S × S)) (mb : MeasurableSpace β)
    (hprod : (@Prod.instMeasurableSpace S S (borel S) (borel S)) = m)
    (f : S × S → β)
    (π : @Measure (S × S) (@Prod.instMeasurableSpace S S (borel S) (borel S))) :
    @Measure.map (S × S) β m mb f (hprod ▸ π) =
      @Measure.map (S × S) β (@Prod.instMeasurableSpace S S (borel S) (borel S)) mb f π := by
  cases hprod
  rfl

/-- Convert a Borel coupling on a $\sigma$-compact support `S × S` into a `RadonCoupling μ ν`. -/
noncomputable def ofSigmaCompactCoupling {μ ν : RadonProbMeasure X} {S : Set X}
    (hS : IsSigmaCompact S) (hμ : μ.toMeasure Sᶜ = 0) (hν : ν.toMeasure Sᶜ = 0)
    (π : @Measure (S × S) (@Prod.instMeasurableSpace S S (borel S) (borel S)))
    (hπ : @TauCeti.IsCoupling S S (borel S) (borel S) π (μ.comapMeasure S) (ν.comapMeasure S)) :
    RadonCoupling μ ν := by
  have hSmeas : @MeasurableSet X (borel X) S := RadonProbMeasure.measurableSet_of_isSigmaCompact hS
  have hsep : TopologicalSpace.IsSeparable S := RadonProbMeasure.isSeparable_of_isSigmaCompact hS
  have : SecondCountableTopology S := hsep.secondCountableTopology
  have : SigmaCompactSpace S := isSigmaCompact_iff_sigmaCompactSpace.mp hS
  let _ : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  have hprod : (@Prod.instMeasurableSpace S S (borel S) (borel S)) = borel (S × S) :=
    (Prod.borelSpace (α := S) (β := S)).measurable_eq
  have hprobμ : IsProbabilityMeasure (μ.comapMeasure S) :=
    μ.isProbabilityMeasure_comapMeasure hSmeas hμ
  have hprobπ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hregπ : Measure.InnerRegularCompactLTTop π := by
    have : Measure.Regular π := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure π
    infer_instance
  let πRadon : RadonProbMeasure (S × S) :=
    ⟨hprod ▸ π,
      isProbabilityMeasure_cast_prod (borel (S × S)) hprod π hprobπ,
      innerRegular_cast_prod (borel (S × S)) hprod π hregπ⟩
  let ι : S × S → X × X := Prod.map Subtype.val Subtype.val
  have hι : Continuous ι := continuous_subtype_val.prodMap continuous_subtype_val
  refine ⟨πRadon.map ι hι, ?_, ?_⟩
  · let _ : MeasurableSpace X := borel X
    let _ : MeasurableSpace (X × X) := borel (X × X)
    let _ : MeasurableSpace (S × S) := borel (S × S)
    have : BorelSpace X := ⟨rfl⟩
    have : BorelSpace (X × X) := ⟨rfl⟩
    have : BorelSpace (S × S) := ⟨rfl⟩
    rw [RadonProbMeasure.toMeasure_map]
    change Measure.map Prod.fst (Measure.map ι πRadon.toMeasure) = μ.toMeasure
    rw [Measure.map_map continuous_fst.measurable hι.measurable,
      show (Prod.fst ∘ ι : S × S → X) = Subtype.val ∘ Prod.fst from rfl,
      ← Measure.map_map continuous_subtype_val.measurable continuous_fst.measurable]
    have hfst : @Measure.map (S × S) S (borel (S × S)) (borel S) Prod.fst πRadon.toMeasure =
        μ.comapMeasure S := by
      change @Measure.map (S × S) S (borel (S × S)) (borel S) Prod.fst (hprod ▸ π) =
        μ.comapMeasure S
      rw [map_cast_prod (borel (S × S)) (borel S) hprod Prod.fst π]
      exact hπ.fst_eq
    rw [hfst]
    exact μ.map_val_comapMeasure hSmeas hμ
  · let _ : MeasurableSpace X := borel X
    let _ : MeasurableSpace (X × X) := borel (X × X)
    let _ : MeasurableSpace (S × S) := borel (S × S)
    have : BorelSpace X := ⟨rfl⟩
    have : BorelSpace (X × X) := ⟨rfl⟩
    have : BorelSpace (S × S) := ⟨rfl⟩
    rw [RadonProbMeasure.toMeasure_map]
    change Measure.map Prod.snd (Measure.map ι πRadon.toMeasure) = ν.toMeasure
    rw [Measure.map_map continuous_snd.measurable hι.measurable,
      show (Prod.snd ∘ ι : S × S → X) = Subtype.val ∘ Prod.snd from rfl,
      ← Measure.map_map continuous_subtype_val.measurable continuous_snd.measurable]
    have hsnd : @Measure.map (S × S) S (borel (S × S)) (borel S) Prod.snd πRadon.toMeasure =
        ν.comapMeasure S := by
      change @Measure.map (S × S) S (borel (S × S)) (borel S) Prod.snd (hprod ▸ π) =
        ν.comapMeasure S
      rw [map_cast_prod (borel (S × S)) (borel S) hprod Prod.snd π]
      exact hπ.snd_eq
    rw [hsnd]
    exact ν.map_val_comapMeasure hSmeas hν

@[simp, grind =]
theorem toMeasure_toRadon_ofSigmaCompactCoupling {μ ν : RadonProbMeasure X} {S : Set X}
    (hS : IsSigmaCompact S) (hμ : μ.toMeasure Sᶜ = 0) (hν : ν.toMeasure Sᶜ = 0)
    (π : @Measure (S × S) (@Prod.instMeasurableSpace S S (borel S) (borel S)))
    (hπ : @TauCeti.IsCoupling S S (borel S) (borel S) π (μ.comapMeasure S) (ν.comapMeasure S)) :
    (ofSigmaCompactCoupling hS hμ hν π hπ).toRadon.toMeasure =
      @Measure.map (S × S) (X × X) (@Prod.instMeasurableSpace S S (borel S) (borel S))
        (borel (X × X)) (Prod.map Subtype.val Subtype.val) π := by
  have hsep : TopologicalSpace.IsSeparable S := RadonProbMeasure.isSeparable_of_isSigmaCompact hS
  have : SecondCountableTopology S := hsep.secondCountableTopology
  let _ : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  have hprod : (@Prod.instMeasurableSpace S S (borel S) (borel S)) = borel (S × S) :=
    (Prod.borelSpace (α := S) (β := S)).measurable_eq
  exact map_cast_prod (borel (S × S)) (borel (X × X)) hprod (Prod.map Subtype.val Subtype.val) π

/-- The independent product Radon coupling of `μ` and `ν`, constructed via a common $\sigma$-compact
separable support. -/
noncomputable def prod (μ ν : RadonProbMeasure X) : RadonCoupling μ ν := by
  let μs : ℕ → RadonProbMeasure X := fun n ↦ if n = 0 then μ else ν
  have hS := RadonProbMeasure.exists_isSigmaCompact_support_countable μs
  let S := hS.choose
  have hSc : IsSigmaCompact S := hS.choose_spec.1
  have hμ : μ.toMeasure Sᶜ = 0 := hS.choose_spec.2.2.2 0
  have hν : ν.toMeasure Sᶜ = 0 := hS.choose_spec.2.2.2 1
  have hSmeas : @MeasurableSet X (borel X) S := RadonProbMeasure.measurableSet_of_isSigmaCompact hSc
  let _ : MeasurableSpace S := borel S
  have : IsProbabilityMeasure (μ.comapMeasure S) := μ.isProbabilityMeasure_comapMeasure hSmeas hμ
  have : IsProbabilityMeasure (ν.comapMeasure S) := ν.isProbabilityMeasure_comapMeasure hSmeas hν
  exact ofSigmaCompactCoupling hSc hμ hν ((μ.comapMeasure S).prod (ν.comapMeasure S))
    (TauCeti.isCoupling_prod (μ.comapMeasure S) (ν.comapMeasure S))

@[simp, grind =]
theorem toRadon_prod (μ ν : RadonProbMeasure X) :
    (prod μ ν).toRadon =
      (let μs : ℕ → RadonProbMeasure X := fun n ↦ if n = 0 then μ else ν
      let hS := RadonProbMeasure.exists_isSigmaCompact_support_countable μs
      let S := hS.choose
      let hSc : IsSigmaCompact S := hS.choose_spec.1
      let hμ : μ.toMeasure Sᶜ = 0 := hS.choose_spec.2.2.2 0
      let hν : ν.toMeasure Sᶜ = 0 := hS.choose_spec.2.2.2 1
      let hSmeas : @MeasurableSet X (borel X) S :=
        RadonProbMeasure.measurableSet_of_isSigmaCompact hSc
      let _ : MeasurableSpace S := borel S
      have : IsProbabilityMeasure (μ.comapMeasure S) :=
        μ.isProbabilityMeasure_comapMeasure hSmeas hμ
      have : IsProbabilityMeasure (ν.comapMeasure S) :=
        ν.isProbabilityMeasure_comapMeasure hSmeas hν
      (ofSigmaCompactCoupling hSc hμ hν ((μ.comapMeasure S).prod (ν.comapMeasure S))
        (TauCeti.isCoupling_prod (μ.comapMeasure S) (ν.comapMeasure S))).toRadon) := by
  rfl

noncomputable instance instNonempty (μ ν : RadonProbMeasure X) : Nonempty (RadonCoupling μ ν) :=
  ⟨prod μ ν⟩

/-- Any Radon coupling of measures supported on `Z` is supported on `Z ×ˢ Z`. -/
theorem toRadon_compl_prod_eq_zero {μ ν : RadonProbMeasure X} (ω : RadonCoupling μ ν)
    {Z : Set X} (hZ : @MeasurableSet X (borel X) Z) (hμ : μ.toMeasure Zᶜ = 0)
    (hν : ν.toMeasure Zᶜ = 0) :
    ω.toRadon.toMeasure (Z ×ˢ Z)ᶜ = 0 := by
  let _ : MeasurableSpace X := borel X
  let _ : MeasurableSpace (X × X) := borel (X × X)
  have : BorelSpace X := ⟨rfl⟩
  have : BorelSpace (X × X) := ⟨rfl⟩
  have hsub : (Z ×ˢ Z)ᶜ ⊆ (Prod.fst ⁻¹' Zᶜ) ∪ (Prod.snd ⁻¹' Zᶜ) := by
    intro p hp
    simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hp
    simpa [Set.mem_union, Set.mem_preimage] using hp
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [← Measure.map_apply continuous_fst.measurable hZ.compl, ω.fst_eq, hμ]
  · rw [← Measure.map_apply continuous_snd.measurable hZ.compl, ω.snd_eq, hν]

end RadonCoupling

end MeasureTheory

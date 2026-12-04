/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeasureTheory.WeightedPerimeter.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.BoundedVariation.OneDimensionalSet.Basic
import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.OneDim
import TauCeti.Analysis.BoundedVariation.Real
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# One-Dimensional Weighted Perimeter, Interval Evaluation, and Ray Localization

This module bridges `PaperLib.Geometry.MeasureTheory.weightedMeasure`,
`PaperLib.Geometry.MeasureTheory.weightedPerimeter`, and one-dimensional sets of locally finite
perimeter on open subsets of `ℝ`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Counting-measure evaluation and open-domain restriction**: identifies the zero-dimensional
   Euclidean Hausdorff measure on `ℝ` with `Measure.count`, expresses
   `PaperLib.Geometry.MeasureTheory.weightedPerimeter` as a counting integral or series over
   `TauCeti.reducedBoundary`, and proves
   `reducedBoundary volume Ω' s = reducedBoundary volume Ω s ∩ Ω'` whenever `Ω' ≤ Ω` and `s` has
   locally finite perimeter on `Ω`.
2. **Exact interval and multi-region formulas**: evaluates
   `PaperLib.Geometry.MeasureTheory.weightedMeasure` and
   `PaperLib.Geometry.MeasureTheory.weightedPerimeter` on bounded open intervals `Set.Ioo a b`,
   closed intervals
   `Set.Icc a b`, and finite strictly separated unions `⋃ i : Fin m, Set.Ioo (a i) (b i)`, and
   introduces `MeasureTheory.multiRegionWeightedPerimeter` for families of regions counting shared
   reduced-boundary points once.
3. **Ray localization**: for a null-measurable set `s ⊆ ℝ` with finite positive Lebesgue measure
   and finite Euclidean perimeter on an open ray `Set.Ioi c`, establishes finiteness of
   `reducedBoundary volume ⟨Ioi c, isOpen_Ioi⟩ s` and extracts the rightmost reduced-boundary point
   `b > c` beyond which `s` is Lebesgue-null and just below which `s` has full measure.

## Main definitions

* `MeasureTheory.multiRegionWeightedPerimeter`: total `ρ`-weighted perimeter of a family of
  regions on an open subset of `ℝ`, counting shared reduced-boundary points once.

## Main results

* `MeasureTheory.weightedPerimeter_eq_lintegral_count`,
  `MeasureTheory.weightedPerimeter_eq_tsum_of_hasLocallyFinitePerimeterOn`,
  `MeasureTheory.reducedBoundary_eq_inter_opens`: counting-measure evaluation and open-domain
  restriction of `TauCeti.reducedBoundary` on `ℝ`.
* `MeasureTheory.weightedMeasure_ofReal_Ioo`, `MeasureTheory.weightedMeasure_ofReal_Icc`,
  `MeasureTheory.weightedPerimeter_Ioo`, `MeasureTheory.weightedPerimeter_Ioo_top`,
  `MeasureTheory.weightedPerimeter_iUnion_Ioo`: exact weighted measure and perimeter formulas on
  intervals and finite separated unions of open intervals.
* `MeasureTheory.multiRegionWeightedPerimeter_def`,
  `MeasureTheory.multiRegionWeightedPerimeter_of_hasLocallyFinitePerimeterOn`,
  `MeasureTheory.multiRegionWeightedPerimeter_of_not_hasLocallyFinitePerimeterOn`,
  `MeasureTheory.multiRegionWeightedPerimeter_mono`,
  `MeasureTheory.multiRegionWeightedPerimeter_congr_ae`,
  `MeasureTheory.multiRegionWeightedPerimeter_unique`,
  `MeasureTheory.sum_le_multiRegionWeightedPerimeter`: structural API and lower bounds for
  `MeasureTheory.multiRegionWeightedPerimeter`.
* `MeasureTheory.finite_reducedBoundary_of_perimeter_lt_top_on`,
  `MeasureTheory.ae_empty_or_univ_of_disjoint_reducedBoundary_on`,
  `MeasureTheory.exists_max_reducedBoundary_of_Ioi`: reduced-boundary finiteness, local
  constancy away from the reduced boundary, and rightmost boundary localization on an open ray.

## References

* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, Cambridge, 2012, doi:10.1017/cbo9781139108133.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised
  Edition, Chapman and Hall/CRC, Boca Raton, FL, 2015, doi:10.1201/b18333.
* D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer, Cham, 2013, doi:10.1007/978-3-319-00227-9.

## Tags

weighted perimeter, reduced boundary, one-dimensional BV, interval perimeter, ray localization
-/

public section

open Filter MeasureTheory Metric Module PaperLib.Geometry.MeasureTheory Set TauCeti
  TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

private lemma euclideanHausdorffMeasure_real_zero_eq_count :
    (μHE[Module.finrank ℝ ℝ - 1] : Measure ℝ) = Measure.count := by
  rw [show Module.finrank ℝ ℝ - 1 = 0 by simp, Measure.euclideanHausdorffMeasure_zero,
    hausdorffMeasure_zero_eq_count]

private lemma setLIntegral_finset_count (s : Finset ℝ) (ρ : ℝ → ℝ≥0∞) :
    ∫⁻ x in (s : Set ℝ), ρ x ∂Measure.count = ∑ x ∈ s, ρ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, insert_eq, lintegral_union s.measurableSet
      (Set.disjoint_singleton_left.mpr ha), lintegral_singleton, Measure.count_singleton,
      mul_one, ih, Finset.sum_insert ha]

/-! ### 1. Counting-Measure Representation and Open-Domain Restriction -/

section CountingAndRestriction

/-- On `ℝ`, when `s` has locally finite perimeter on `Ω`,
`PaperLib.Geometry.MeasureTheory.weightedPerimeter ρ Ω s` equals
the counting-measure integral of `ρ` over `TauCeti.reducedBoundary volume Ω s`. -/
theorem weightedPerimeter_eq_lintegral_count {ρ : ℝ → ℝ≥0∞} {Ω : Opens ℝ} {s : Set ℝ}
    (hs : HasLocallyFinitePerimeterOn volume Ω s) :
    weightedPerimeter ρ Ω s =
      ∫⁻ x in reducedBoundary volume Ω s, ρ x ∂Measure.count := by
  rw [weightedPerimeter_of_hasLocallyFinitePerimeterOn hs,
    euclideanHausdorffMeasure_real_zero_eq_count]

/-- On `ℝ`, when `s` has locally finite perimeter on `Ω`,
`PaperLib.Geometry.MeasureTheory.weightedPerimeter ρ Ω s` equals
the `tsum` of `ρ` over `TauCeti.reducedBoundary volume Ω s`. -/
theorem weightedPerimeter_eq_tsum_of_hasLocallyFinitePerimeterOn {ρ : ℝ → ℝ≥0∞} {Ω : Opens ℝ}
    {s : Set ℝ} (hs : HasLocallyFinitePerimeterOn volume Ω s) :
    weightedPerimeter ρ Ω s = ∑' x : reducedBoundary volume Ω s, ρ x := by
  rw [weightedPerimeter_eq_lintegral_count hs,
    lintegral_countable ρ (countable_reducedBoundary_of_finrank_eq_one (Module.finrank_self ℝ) Ω s)]
  simp only [Measure.count_singleton, mul_one]

/-- Restricting a set `s` of locally finite perimeter on `Ω` to a smaller open domain `Ω' ≤ Ω`
intersects its reduced boundary in `ℝ` with `Ω'`. -/
theorem reducedBoundary_eq_inter_opens {Ω' Ω : Opens ℝ} (h : Ω' ≤ Ω) {s : Set ℝ}
    (hs : HasLocallyFinitePerimeterOn volume Ω s) :
    reducedBoundary volume Ω' s = reducedBoundary volume Ω s ∩ (Ω' : Set ℝ) := by
  classical
  have hmeas := restrict_reducedBoundary_mono h hs
  rw [euclideanHausdorffMeasure_real_zero_eq_count] at hmeas
  ext x
  have hx := congrArg (fun ν : Measure ℝ ↦ ν {x}) hmeas
  rw [Measure.restrict_apply (measurableSet_singleton x),
    Measure.restrict_apply (measurableSet_singleton x),
    Measure.restrict_apply ((measurableSet_singleton x).inter Ω'.isOpen.measurableSet)] at hx
  have h1 : ∀ t : Set ℝ, x ∈ t → Measure.count ({x} ∩ t) = 1 := fun t hxt ↦ by
    rw [show {x} ∩ t = {x} by ext y; simp [hxt], Measure.count_singleton]
  have h0 : ∀ t : Set ℝ, x ∉ t → Measure.count ({x} ∩ t) = 0 := fun t hxt ↦ by
    rw [show {x} ∩ t = ∅ by ext y; simp [hxt], measure_empty]
  rw [inter_assoc, inter_comm (Ω' : Set ℝ)] at hx
  by_cases hL : x ∈ reducedBoundary volume Ω' s <;>
    by_cases hR : x ∈ reducedBoundary volume Ω s ∩ (Ω' : Set ℝ)
  · simp [hL, hR]
  · rw [h1 _ hL, h0 _ hR] at hx
    norm_num at hx
  · rw [h0 _ hL, h1 _ hR] at hx
    norm_num at hx
  · simp [hL, hR]

end CountingAndRestriction

/-! ### 2. Exact Interval and Multi-Interval Evaluations -/

section IntervalEvaluation

/-- Evaluating `PaperLib.Geometry.MeasureTheory.weightedMeasure` of a nonnegative integrable
density on `Set.Ioo a b`. -/
theorem weightedMeasure_ofReal_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_nn : ∀ x ∈ Ioo a b, 0 ≤ f x) (hf_int : IntegrableOn f (Ioo a b) volume) :
    weightedMeasure (fun x ↦ ENNReal.ofReal (f x)) (Ioo a b) =
      ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [weightedMeasure_apply _ measurableSet_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal hf_int ((ae_restrict_mem measurableSet_Ioo).mono hf_nn),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]

/-- Evaluating `PaperLib.Geometry.MeasureTheory.weightedMeasure` of a nonnegative integrable
density on `Set.Icc a b`. -/
theorem weightedMeasure_ofReal_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_nn : ∀ x ∈ Ioo a b, 0 ≤ f x) (hf_int : IntegrableOn f (Ioo a b) volume) :
    weightedMeasure (fun x ↦ ENNReal.ofReal (f x)) (Icc a b) =
      ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [weightedMeasure_apply _ measurableSet_Icc,
    setLIntegral_congr (Ioo_ae_eq_Icc (a := a) (b := b)).symm,
    ← weightedMeasure_apply _ measurableSet_Ioo, weightedMeasure_ofReal_Ioo hab hf_nn hf_int]

private lemma hasLocallyFinitePerimeterOn_iUnion_Ioo {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j) :
    HasLocallyFinitePerimeterOn volume (⊤ : Opens ℝ) (⋃ i : Fin m, Ioo (a i) (b i)) := by
  refine HasLocallyFinitePerimeterOn.of_perimeter_ne_top ?_ ?_
  · exact (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo).nullMeasurableSet
  · rw [perimeter_iUnion_Ioo hab hba]
    exact (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.natCast_lt_top m)).ne

/-- Exact `PaperLib.Geometry.MeasureTheory.weightedPerimeter` of a bounded open interval
`Set.Ioo a b` on any open set `Ω : Opens ℝ`. -/
theorem weightedPerimeter_Ioo (ρ : ℝ → ℝ≥0∞) (Ω : Opens ℝ) {a b : ℝ} (hab : a < b) :
    weightedPerimeter ρ Ω (Ioo a b) =
      (by classical exact if a ∈ (Ω : Set ℝ) then ρ a else 0) +
      (by classical exact if b ∈ (Ω : Set ℝ) then ρ b else 0) := by
  classical
  have htop : HasLocallyFinitePerimeterOn volume (⊤ : Opens ℝ) (Ioo a b) := by
    refine HasLocallyFinitePerimeterOn.of_perimeter_ne_top measurableSet_Ioo.nullMeasurableSet ?_
    rw [TauCeti.Real.perimeter_Ioo hab]
    exact ENNReal.ofNat_ne_top
  have hrb_top : reducedBoundary volume (⊤ : Opens ℝ) (Ioo a b) = {a, b} := by
    have h1 := reducedBoundary_iUnion_Ioo (m := 1) (a := fun _ ↦ a) (b := fun _ ↦ b)
      (fun _ ↦ hab) (fun i j hij ↦ absurd hij (by omega))
    have hU : (⋃ _ : Fin 1, Ioo a b) = Ioo a b := iUnion_const _
    rw [hU] at h1
    rw [h1]
    ext x
    simp [or_comm]
  have hrb : reducedBoundary volume Ω (Ioo a b) = ({a, b} : Set ℝ) ∩ (Ω : Set ℝ) := by
    rw [reducedBoundary_eq_inter_opens (le_top : Ω ≤ ⊤) htop, hrb_top]
  rw [weightedPerimeter_eq_lintegral_count (htop.mono_opens le_top), hrb]
  have hdisj : Disjoint ({a} ∩ (Ω : Set ℝ)) ({b} ∩ (Ω : Set ℝ)) := by
    rw [Set.disjoint_left]
    intro x hxa hxb
    exact hab.ne ((mem_singleton_iff.mp hxa.1).symm.trans (mem_singleton_iff.mp hxb.1))
  have hinter : ({a, b} : Set ℝ) ∩ (Ω : Set ℝ) =
      ({a} ∩ (Ω : Set ℝ)) ∪ ({b} ∩ (Ω : Set ℝ)) := by
    ext x; simp [or_and_right]
  rw [hinter, lintegral_union ((measurableSet_singleton b).inter Ω.isOpen.measurableSet) hdisj]
  have hpt : ∀ c : ℝ, ∫⁻ x in ({c} ∩ (Ω : Set ℝ)), ρ x ∂Measure.count =
      if c ∈ (Ω : Set ℝ) then ρ c else 0 := fun c ↦ by
    by_cases hc : c ∈ (Ω : Set ℝ)
    · simp only [hc, ↓reduceIte, show ({c} ∩ (Ω : Set ℝ)) = {c} by ext x; simp [hc],
        lintegral_singleton, Measure.count_singleton, mul_one]
    · simp only [hc, ↓reduceIte, show ({c} ∩ (Ω : Set ℝ)) = ∅ by ext x; simp [hc],
        Measure.restrict_empty, lintegral_zero_measure]
  rw [hpt a, hpt b]

/-- Exact global `PaperLib.Geometry.MeasureTheory.weightedPerimeter` of a bounded open interval
`Set.Ioo a b`. -/
theorem weightedPerimeter_Ioo_top (ρ : ℝ → ℝ≥0∞) {a b : ℝ} (hab : a < b) :
    weightedPerimeter ρ (⊤ : Opens ℝ) (Ioo a b) = ρ a + ρ b := by
  simp [weightedPerimeter_Ioo ρ ⊤ hab]

/-- Exact global `PaperLib.Geometry.MeasureTheory.weightedPerimeter` of a strictly separated finite
union of open intervals `⋃ i : Fin m, Set.Ioo (a i) (b i)`. -/
theorem weightedPerimeter_iUnion_Ioo (ρ : ℝ → ℝ≥0∞) {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j) :
    weightedPerimeter ρ (⊤ : Opens ℝ) (⋃ i : Fin m, Ioo (a i) (b i)) =
      ∑ i : Fin m, (ρ (a i) + ρ (b i)) := by
  have hs := hasLocallyFinitePerimeterOn_iUnion_Ioo hab hba
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd hij ((hab i).trans (hba i j h)).ne
    · rfl
    · exact absurd hij.symm ((hab j).trans (hba j i h)).ne
  have hb_inj : Function.Injective b := fun i j hij ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd hij ((hba i j h).trans (hab j)).ne
    · rfl
    · exact absurd hij.symm ((hba j i h).trans (hab i)).ne
  rw [weightedPerimeter_eq_lintegral_count hs, reducedBoundary_iUnion_Ioo hab hba,
    lintegral_union (Set.finite_range b).measurableSet (disjoint_range_iUnion_Ioo hab hba)]
  have hsum_range : ∀ f : Fin m → ℝ, Function.Injective f →
      ∫⁻ x in Set.range f, ρ x ∂Measure.count = ∑ i : Fin m, ρ (f i) := fun f hf ↦ by
    classical
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, setLIntegral_finset_count]
    exact Finset.sum_image fun i _ j _ h ↦ hf h
  rw [hsum_range a ha_inj, hsum_range b hb_inj, Finset.sum_add_distrib]

end IntervalEvaluation

/-! ### 3. Multi-Region Weighted Perimeter -/

section MultiRegion

/-- Total `ρ`-weighted perimeter of a family of regions `R : ι → Set ℝ` on an open set `Ω`,
counting shared points in `⋃ i, TauCeti.reducedBoundary volume Ω (R i)` once whenever every region
has locally finite perimeter on `Ω`, and returning `⊤` otherwise. -/
noncomputable def multiRegionWeightedPerimeter (ρ : ℝ → ℝ≥0∞) (Ω : Opens ℝ) {ι : Type*}
    (R : ι → Set ℝ) : ℝ≥0∞ := by
  classical
  exact if ∀ i, HasLocallyFinitePerimeterOn volume Ω (R i) then
    ∫⁻ x in ⋃ i, reducedBoundary volume Ω (R i), ρ x ∂Measure.count
  else ⊤

/-- Unfolding definition of `MeasureTheory.multiRegionWeightedPerimeter`. -/
theorem multiRegionWeightedPerimeter_def (ρ : ℝ → ℝ≥0∞) (Ω : Opens ℝ) {ι : Type*}
    (R : ι → Set ℝ) :
    multiRegionWeightedPerimeter ρ Ω R = by
      classical
      exact if ∀ i, HasLocallyFinitePerimeterOn volume Ω (R i) then
        ∫⁻ x in ⋃ i, reducedBoundary volume Ω (R i), ρ x ∂Measure.count
      else ⊤ := by
  rw [multiRegionWeightedPerimeter]

/-- Evaluation of `MeasureTheory.multiRegionWeightedPerimeter` when all regions have locally
finite perimeter on `Ω`. -/
theorem multiRegionWeightedPerimeter_of_hasLocallyFinitePerimeterOn {ρ : ℝ → ℝ≥0∞}
    {Ω : Opens ℝ} {ι : Type*} {R : ι → Set ℝ}
    (hR : ∀ i, HasLocallyFinitePerimeterOn volume Ω (R i)) :
    multiRegionWeightedPerimeter ρ Ω R =
      ∫⁻ x in ⋃ i, reducedBoundary volume Ω (R i), ρ x ∂Measure.count := by
  rw [multiRegionWeightedPerimeter_def]
  split_ifs
  rfl

/-- Value of `MeasureTheory.multiRegionWeightedPerimeter` when some region lacks locally finite
perimeter on `Ω`. -/
theorem multiRegionWeightedPerimeter_of_not_hasLocallyFinitePerimeterOn {ρ : ℝ → ℝ≥0∞}
    {Ω : Opens ℝ} {ι : Type*} {R : ι → Set ℝ}
    (hR : ¬ ∀ i, HasLocallyFinitePerimeterOn volume Ω (R i)) :
    multiRegionWeightedPerimeter ρ Ω R = ⊤ := by
  rw [multiRegionWeightedPerimeter_def]
  split_ifs
  rfl

/-- Domain monotonicity of `MeasureTheory.multiRegionWeightedPerimeter`. -/
theorem multiRegionWeightedPerimeter_mono (ρ : ℝ → ℝ≥0∞) {Ω' Ω : Opens ℝ} (h : Ω' ≤ Ω)
    {ι : Type*} (R : ι → Set ℝ) :
    multiRegionWeightedPerimeter ρ Ω' R ≤ multiRegionWeightedPerimeter ρ Ω R := by
  by_cases hR : ∀ i, HasLocallyFinitePerimeterOn volume Ω (R i)
  · have hR' : ∀ i, HasLocallyFinitePerimeterOn volume Ω' (R i) := fun i ↦ (hR i).mono_opens h
    rw [multiRegionWeightedPerimeter_of_hasLocallyFinitePerimeterOn hR',
      multiRegionWeightedPerimeter_of_hasLocallyFinitePerimeterOn hR]
    refine lintegral_mono_set (iUnion_subset fun i ↦ ?_)
    rw [reducedBoundary_eq_inter_opens h (hR i)]
    exact inter_subset_left.trans (subset_iUnion (fun j ↦ reducedBoundary volume Ω (R j)) i)
  · rw [multiRegionWeightedPerimeter_of_not_hasLocallyFinitePerimeterOn hR]
    exact le_top

/-- Congruence of `MeasureTheory.multiRegionWeightedPerimeter` under `volume.restrict Ω`-a.e.
equality of each region. -/
theorem multiRegionWeightedPerimeter_congr_ae (ρ : ℝ → ℝ≥0∞) (Ω : Opens ℝ) {ι : Type*}
    {R₁ R₂ : ι → Set ℝ} (h : ∀ i, R₁ i =ᵐ[volume.restrict Ω] R₂ i) :
    multiRegionWeightedPerimeter ρ Ω R₁ = multiRegionWeightedPerimeter ρ Ω R₂ := by
  by_cases h1 : ∀ i, HasLocallyFinitePerimeterOn volume Ω (R₁ i)
  · have h2 : ∀ i, HasLocallyFinitePerimeterOn volume Ω (R₂ i) :=
      fun i ↦ (h1 i).congr_ae (h i)
    rw [multiRegionWeightedPerimeter_of_hasLocallyFinitePerimeterOn h1,
      multiRegionWeightedPerimeter_of_hasLocallyFinitePerimeterOn h2,
      iUnion_congr fun i ↦ reducedBoundary_congr_ae (h i)]
  · have h2 : ¬ ∀ i, HasLocallyFinitePerimeterOn volume Ω (R₂ i) :=
      fun hc ↦ h1 fun i ↦ (hc i).congr_ae (h i).symm
    rw [multiRegionWeightedPerimeter_of_not_hasLocallyFinitePerimeterOn h1,
      multiRegionWeightedPerimeter_of_not_hasLocallyFinitePerimeterOn h2]

/-- For a single region (`Unit → Set ℝ`), `MeasureTheory.multiRegionWeightedPerimeter`
coincides with `PaperLib.Geometry.MeasureTheory.weightedPerimeter`. -/
@[simp] theorem multiRegionWeightedPerimeter_unique (ρ : ℝ → ℝ≥0∞) (Ω : Opens ℝ) (s : Set ℝ) :
    multiRegionWeightedPerimeter ρ Ω (fun _ : Unit ↦ s) = weightedPerimeter ρ Ω s := by
  by_cases hs : HasLocallyFinitePerimeterOn volume Ω s
  · rw [multiRegionWeightedPerimeter_of_hasLocallyFinitePerimeterOn (fun _ ↦ hs),
      weightedPerimeter_eq_lintegral_count hs, iUnion_const]
  · rw [multiRegionWeightedPerimeter_of_not_hasLocallyFinitePerimeterOn fun h ↦ hs (h ()),
      weightedPerimeter_of_not_hasLocallyFinitePerimeterOn hs]

/-- A lower bound on `MeasureTheory.multiRegionWeightedPerimeter` by any `Finset` of points in
`⋃ i, TauCeti.reducedBoundary volume Ω (R i)`. -/
theorem sum_le_multiRegionWeightedPerimeter {ρ : ℝ → ℝ≥0∞} {Ω : Opens ℝ} {ι : Type*}
    {R : ι → Set ℝ} (hR : ∀ i, HasLocallyFinitePerimeterOn volume Ω (R i)) {B : Finset ℝ}
    (hB : ∀ x ∈ B, x ∈ ⋃ i, reducedBoundary volume Ω (R i)) :
    ∑ x ∈ B, ρ x ≤ multiRegionWeightedPerimeter ρ Ω R := by
  rw [multiRegionWeightedPerimeter_of_hasLocallyFinitePerimeterOn hR,
    ← setLIntegral_finset_count B ρ]
  exact lintegral_mono_set fun x hx ↦ hB x hx

end MultiRegion

/-! ### 4. Ray Localization for 1D Sets of Finite Perimeter -/

section RayLocalization

private lemma locallyIntegrableOn_indicator_one {Ω : Opens ℝ} {s : Set ℝ}
    (hsm : NullMeasurableSet s (volume.restrict Ω)) :
    LocallyIntegrableOn (s.indicator (1 : ℝ → ℝ)) Ω volume :=
  locallyIntegrableOn_indicator_const hsm 1

private lemma compact_totalVariationOn_ne_top_of_perimeter_lt_top {Ω : Opens ℝ} {s : Set ℝ}
    (hP : perimeter volume Ω s < ⊤) :
    ∀ K, IsCompact K → K ⊆ (Ω : Set ℝ) →
      ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ totalVariationOn volume U (s.indicator 1) ≠ ∞ :=
  fun K _ hK ↦ ⟨Ω, hK, by rwa [← perimeter_def, ← lt_top_iff_ne_top]⟩

private lemma map_variationMeasure_real_eq_count_restrict (Ω : Opens ℝ) (s : Set ℝ) :
    Measure.map (Subtype.val : Ω → ℝ) (variationMeasure volume Ω (s.indicator 1)) =
      Measure.count.restrict (reducedBoundary volume Ω s) := by
  simpa [euclideanHausdorffMeasure_real_zero_eq_count] using
    map_variationMeasure_eq_restrict_of_finrank_eq_one (Module.finrank_self ℝ) Ω s

private lemma volume_compl_inter_Ioi_ne_zero_of_lt_top {s : Set ℝ} {b : ℝ}
    (hs_fin : volume (s ∩ Ioi b) < ⊤) :
    volume (sᶜ ∩ Ioi b) ≠ 0 := by
  intro hc0
  have hcov : Ioi b ⊆ (s ∩ Ioi b) ∪ (sᶜ ∩ Ioi b) := fun x hx ↦ by
    by_cases hsx : x ∈ s
    · exact Or.inl ⟨hsx, hx⟩
    · exact Or.inr ⟨hsx, hx⟩
  have htop : volume (Ioi b) < ⊤ := (measure_mono hcov).trans_lt
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨hs_fin, by change volume (sᶜ ∩ Ioi b) = 0 at hc0; simp [hc0]⟩))
  exact lt_irrefl ⊤ (Real.volume_Ioi ▸ htop)

/-- On any open set `Ω : Opens ℝ`, a null-measurable set `s` with finite Euclidean perimeter on
`Ω` has finite reduced boundary and
`perimeter volume Ω s = Measure.count (reducedBoundary volume Ω s)`. -/
theorem finite_reducedBoundary_of_perimeter_lt_top_on {Ω : Opens ℝ} {s : Set ℝ}
    (hsm : NullMeasurableSet s (volume.restrict Ω)) (hP : perimeter volume Ω s < ⊤) :
    (reducedBoundary volume Ω s).Finite ∧
      perimeter volume Ω s = Measure.count (reducedBoundary volume Ω s) := by
  have heval := congrArg (fun ν : Measure ℝ ↦ ν Set.univ)
    (map_variationMeasure_real_eq_count_restrict Ω s)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
    variationMeasure_univ (locallyIntegrableOn_indicator_one hsm)
      (compact_totalVariationOn_ne_top_of_perimeter_lt_top hP),
    ← perimeter_def, Measure.restrict_apply_univ] at heval
  exact ⟨Measure.count_apply_lt_top.mp (heval ▸ hP), heval⟩

/-- On any open set `Ω : Opens ℝ`, if `s` has finite perimeter on `Ω` and `V ≤ Ω` is an open
order-connected subset disjoint from `TauCeti.reducedBoundary volume Ω s`, then either `s ∩ V` or
`sᶜ ∩ V` is Lebesgue-null. -/
theorem ae_empty_or_univ_of_disjoint_reducedBoundary_on {Ω : Opens ℝ} {s : Set ℝ}
    (hsm : NullMeasurableSet s (volume.restrict Ω)) (hP : perimeter volume Ω s < ⊤)
    {V : Opens ℝ} (hVΩ : V ≤ Ω) (hV_conn : (V : Set ℝ).OrdConnected)
    (hV_disj : Disjoint (V : Set ℝ) (reducedBoundary volume Ω s)) :
    volume (s ∩ V) = 0 ∨ volume (sᶜ ∩ V) = 0 := by
  -- Step 1: Disjointness from the reduced boundary forces zero total variation on `V`.
  have hV_tv : totalVariationOn volume V (s.indicator 1) = 0 := by
    rw [← variationMeasure_preimage_coe (locallyIntegrableOn_indicator_one hsm)
      (compact_totalVariationOn_ne_top_of_perimeter_lt_top hP) hVΩ]
    have heval := congrArg (fun ν : Measure ℝ ↦ ν (V : Set ℝ))
      (map_variationMeasure_real_eq_count_restrict Ω s)
    rw [Measure.map_apply measurable_subtype_coe V.isOpen.measurableSet,
      Measure.restrict_apply V.isOpen.measurableSet, hV_disj.inter_eq, measure_empty] at heval
    exact heval
  -- Step 2: Replace `s` by a measurable `volume.restrict Ω`-a.e. representative `t`.
  let t : Set ℝ := toMeasurable (volume.restrict Ω) s
  have ht_meas : MeasurableSet t := measurableSet_toMeasurable _ _
  have hstV : s =ᵐ[volume.restrict V] t :=
    ae_restrict_of_ae_restrict_of_subset hVΩ hsm.toMeasurable_ae_eq.symm
  have ht_tv : totalVariationOn volume V (t.indicator 1) = 0 := by
    rwa [totalVariationOn_congr_ae (indicator_ae_eq_of_ae_eq_set hstV.symm)]
  have hmes_eq : ∀ A B : Set ℝ, A =ᵐ[volume.restrict V] B →
      volume (A ∩ V) = volume (B ∩ V) := fun A B hAB ↦ by
    rw [← Measure.restrict_apply' V.isOpen.measurableSet,
      ← Measure.restrict_apply' V.isOpen.measurableSet]
    exact measure_congr hAB
  -- Step 3: If both `t ∩ V` and `tᶜ ∩ V` had positive measure, Lebesgue points give variation ≥ 1.
  by_contra hboth
  push Not at hboth
  have ht1 : volume (t ∩ V) ≠ 0 := by
    rw [← hmes_eq s t hstV]; exact hboth.1
  have ht2 : volume (tᶜ ∩ V) ≠ 0 := by
    rw [← hmes_eq sᶜ tᶜ hstV.compl]; exact hboth.2
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume
    (f := t.indicator (1 : ℝ → ℝ)) ((locallyIntegrable_const 1).indicator ht_meas)
  obtain ⟨y₁, ⟨hy₁t, hy₁V⟩, hy₁L⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae ht1 (ae_restrict_of_ae hleb)
  obtain ⟨y₂, ⟨hy₂tc, hy₂V⟩, hy₂L⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae ht2 (ae_restrict_of_ae hleb)
  have hp_mono : Monotone ![min y₁ y₂, max y₁ y₂] :=
    Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i; exact min_le_max
  have hp_leb (i : Fin 2) : Tendsto (fun ρ ↦ ⨍ z in closedBall (![min y₁ y₂, max y₁ y₂] i) ρ,
      ‖t.indicator (1 : ℝ → ℝ) z - t.indicator 1 (![min y₁ y₂, max y₁ y₂] i)‖)
      (𝓝[>] 0) (𝓝 0) := by
    fin_cases i
    · rcases min_choice y₁ y₂ with h | h <;> simpa [h]
    · rcases max_choice y₁ y₂ with h | h <;> simpa [h]
  have hle := TauCeti.Real.ofReal_sum_abs_sub_le_totalVariationOn
    (((locallyIntegrable_const 1).indicator ht_meas).locallyIntegrableOn _) hp_mono
    (hV_conn.out (min_rec' (· ∈ (V : Set ℝ)) hy₁V hy₂V) (max_rec' (· ∈ (V : Set ℝ)) hy₁V hy₂V))
    hp_leb
  rw [Fin.sum_univ_one] at hle
  have hdiff : |t.indicator (1 : ℝ → ℝ) (![min y₁ y₂, max y₁ y₂] 1) -
      t.indicator 1 (![min y₁ y₂, max y₁ y₂] 0)| = 1 := by
    rcases le_total y₁ y₂ with h12 | h21
    · simp [min_eq_left h12, max_eq_right h12, hy₁t, show y₂ ∉ t from hy₂tc]
    · simp [min_eq_right h21, max_eq_left h21, hy₁t, show y₂ ∉ t from hy₂tc]
  rw [Fin.succ_zero_eq_one, Fin.castSucc_zero, hdiff, ENNReal.ofReal_one] at hle
  change (1 : ℝ≥0∞) ≤ totalVariationOn volume V (t.indicator 1) at hle
  rw [ht_tv] at hle
  exact one_ne_zero (le_bot_iff.mp hle)

/-- **Rightmost boundary point on an open ray.** If `s ⊆ ℝ` has positive finite Lebesgue measure
and finite Euclidean perimeter on `Set.Ioi c`, then there exists `b > c` in
`TauCeti.reducedBoundary volume ⟨Set.Ioi c, isOpen_Ioi⟩ s` such that `s ∩ Set.Ioi b` is
Lebesgue-null and `s` fills `Set.Ioo (b - δ) b` almost everywhere for some `δ > 0`. -/
theorem exists_max_reducedBoundary_of_Ioi {s : Set ℝ} {c : ℝ}
    (hsm : NullMeasurableSet s (volume.restrict (Ioi c)))
    (hs_pos : 0 < volume (s ∩ Ioi c)) (hs_fin : volume (s ∩ Ioi c) < ⊤)
    (hP : perimeter volume ⟨Ioi c, isOpen_Ioi⟩ s < ⊤) :
    ∃ b > c, b ∈ reducedBoundary volume ⟨Ioi c, isOpen_Ioi⟩ s ∧
      volume (s ∩ Ioi b) = 0 ∧
      ∃ δ > 0, c ≤ b - δ ∧ volume (sᶜ ∩ Ioo (b - δ) b) = 0 := by
  classical
  -- Step 1: The reduced boundary in `Ioi c` is finite and nonempty.
  let Ω : Opens ℝ := ⟨Ioi c, isOpen_Ioi⟩
  obtain ⟨hRfin, _⟩ := finite_reducedBoundary_of_perimeter_lt_top_on hsm hP
  let R := hRfin.toFinset
  have hR_ne : R.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hdisj : Disjoint (Ω : Set ℝ) (reducedBoundary volume Ω s) := by
      rw [Set.disjoint_right]
      intro x hx
      have hxR : x ∈ R := hRfin.mem_toFinset.mpr hx
      rw [hne] at hxR
      exact False.elim (Finset.notMem_empty _ hxR)
    rcases ae_empty_or_univ_of_disjoint_reducedBoundary_on hsm hP le_rfl ordConnected_Ioi hdisj
      with h0 | hc0
    · exact hs_pos.ne' h0
    · exact volume_compl_inter_Ioi_ne_zero_of_lt_top hs_fin hc0
  -- Step 2: Take the rightmost boundary point `b`; `s` is Lebesgue-null on `Ioi b`.
  let b := R.max' hR_ne
  have hb_mem : b ∈ reducedBoundary volume Ω s := hRfin.mem_toFinset.mp (Finset.max'_mem R hR_ne)
  have hbc : c < b := reducedBoundary_subset hb_mem
  have hb_null : volume (s ∩ Ioi b) = 0 := by
    let V : Opens ℝ := ⟨Ioi b, isOpen_Ioi⟩
    have hVΩ : V ≤ Ω := fun _ hx ↦ hbc.trans hx
    have hdisj : Disjoint (V : Set ℝ) (reducedBoundary volume Ω s) := by
      rw [Set.disjoint_right]
      intro x hx hxb
      exact not_le_of_gt hxb (Finset.le_max' R x (hRfin.mem_toFinset.mpr hx))
    rcases ae_empty_or_univ_of_disjoint_reducedBoundary_on hsm hP hVΩ ordConnected_Ioi hdisj
      with h0 | hc0
    · exact h0
    · exact absurd hc0 (volume_compl_inter_Ioi_ne_zero_of_lt_top
        ((measure_mono (inter_subset_inter_right s hVΩ)).trans_lt hs_fin))
  -- Step 3: Isolate a left collar `(b - δ, b)` disjoint from the reduced boundary, where `s`
  -- must be conull by ball density positivity at `b`.
  let Rlt := R.filter (· < b)
  let a : ℝ := if h : Rlt.Nonempty then max c (Rlt.max' h) else c
  have hab : a < b := by
    dsimp [a]
    split_ifs with hlt
    · exact max_lt hbc ((Finset.mem_filter.mp (Finset.max'_mem Rlt hlt)).2)
    · exact hbc
  have hca : c ≤ a := by
    dsimp [a]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  let δ := min (b - a) 1
  have hδ : 0 < δ := lt_min (sub_pos.mpr hab) one_pos
  have hcδ : c ≤ b - δ := le_trans hca (by linarith [min_le_left (b - a) 1])
  let W : Opens ℝ := ⟨Ioo (b - δ) b, isOpen_Ioo⟩
  have hWΩ : W ≤ Ω := fun x hx ↦ lt_of_le_of_lt hcδ hx.1
  have hW_disj : Disjoint (W : Set ℝ) (reducedBoundary volume Ω s) := by
    rw [Set.disjoint_left]
    intro x hxW hxR
    have hxb : x < b := hxW.2
    have hx_mem : x ∈ Rlt := Finset.mem_filter.mpr ⟨hRfin.mem_toFinset.mpr hxR, hxb⟩
    have hne : Rlt.Nonempty := ⟨x, hx_mem⟩
    have hxa : x ≤ a := by
      dsimp [a]
      split_ifs
      exact le_trans (Finset.le_max' Rlt x hx_mem) (le_max_right _ _)
    linarith [hxW.1, min_le_left (b - a) 1]
  have hW_full : volume (sᶜ ∩ Ioo (b - δ) b) = 0 := by
    rcases ae_empty_or_univ_of_disjoint_reducedBoundary_on hsm hP hWΩ ordConnected_Ioo hW_disj
      with h0 | hc0
    · exfalso
      have hpos := measure_inter_ball_pos hb_mem (r := δ) hδ
      have hball : s ∩ ball b δ ⊆ (s ∩ Ioo (b - δ) b) ∪ {b} ∪ (s ∩ Ioi b) := by
        intro x ⟨hxs, hxB⟩
        rw [Real.ball_eq_Ioo] at hxB
        rcases lt_trichotomy x b with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨hxs, hxB.1, hlt⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨hxs, hgt⟩
      have hzero : volume (s ∩ ball b δ) = 0 :=
        measure_mono_null hball (measure_union_null (measure_union_null h0 (measure_singleton b))
          hb_null)
      exact hpos.ne' hzero
    · exact hc0
  exact ⟨b, hbc, hb_mem, hb_null, δ, hδ, hcδ, hW_full⟩

end RayLocalization

end MeasureTheory

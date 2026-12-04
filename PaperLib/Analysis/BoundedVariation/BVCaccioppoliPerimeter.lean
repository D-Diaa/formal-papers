/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.BoundedVariation.Capacity
public import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.QuantitativeIsoperimetric
public import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
public import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.Rectifiability
public import TauCeti.Analysis.BoundedVariation.Ball
public import TauCeti.Analysis.BoundedVariation.Compactness
public import TauCeti.Analysis.BoundedVariation.Isometry
public import TauCeti.Analysis.BoundedVariation.Isoperimetric
public import TauCeti.Analysis.BoundedVariation.LebesgueDecomposition
public import TauCeti.Analysis.BoundedVariation.OneDimensional.Cantor
public import TauCeti.Analysis.BoundedVariation.RelativeIsoperimetric
public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.Analysis.BoundedVariation.Submodularity

import PaperLib.Analysis.SobolevSymmetrization.PolyaSzego
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Functions of Bounded Variation, Caccioppoli Sets, SBV, and Quantitative Isoperimetry

This module develops reusable geometric measure theory for functions of bounded variation
`TauCeti.BV`, special functions of bounded variation (`PaperLib.MeasureTheory.MemSBV`,
`PaperLib.MeasureTheory.SBV`), globally finite-perimeter Caccioppoli sets
(`PaperLib.MeasureTheory.HasFinitePerimeterOn`), De Giorgi's reduced boundary and Gauss–Green
theorem, coordinate-free quantitative isoperimetric stability
(`PaperLib.MeasureTheory.isoperimetricDeficit`), and Maz'ya's Sobolev–capacity inequality:

1. **Caccioppoli sets of finite perimeter (`HasFinitePerimeterOn`)**: set-algebraic permanence
   (empty, whole space, complement, finite union, intersection, and set difference via perimeter
   submodularity), inclusion into
   `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn`, characteristic-function
   embedding into `TauCeti.BV` (`HasFinitePerimeterOn.bvIndicator`), De Giorgi reduced-boundary
   Hausdorff measure identity and Gauss–Green divergence formula, sequential `L¹_loc` compactness,
   non-degenerate Euclidean ball witnesses, and the harmonic alternating-intervals counterexample.
2. **Ambrosio–Fusco–Pallara special functions of bounded variation (`MemSBV`, `SBV`)**: canonical
   characterization of vanishing Cantor derivative via concentration of the singular variation
   measure `(TauCeti.variationMeasure volume Ω u).singularPart (volume.comap Subtype.val)` on a
   countably `(finrank ℝ E - 1)`-rectifiable set, linear-space closure (`sbvSubmodule`, `SBV`),
   unconditional embeddings of Sobolev `W^{1,1}` functions and finite-measure Caccioppoli
   indicators into `SBV`, and the strictness witness proving that the Cantor–Vitali staircase lies
   in `BV((0, 1)) \ SBV((0, 1))`.
3. **Coordinate-free isoperimetric deficit, Fusco–Maggi–Pratelli stability, and Maz'ya capacity**:
   scale-invariant `isoperimetricDeficit` on arbitrary finite-dimensional real inner product spaces
   `E`, nonnegativity, vanishing on Euclidean balls, coordinate-free transfer of the quantitative
   isoperimetric inequality `fraenkelAsymmetry volume s ^ 2 ≤ fmpIsoperimetricConst d * δ(s)`, and
   Maz'ya's isocapacitary inequality `volume A ^ ((n - 2) / n) ≤ C_S^2 * eEuclideanCapacity n A` in
   dimensions `n ≥ 3`.

## Main declarations

* `PaperLib.MeasureTheory.HasFinitePerimeterOn`: null-measurable sets `s` on `Ω` with
  `perimeter μ Ω s < ∞`.
* `PaperLib.MeasureTheory.HasFinitePerimeterOn.bvIndicator`: canonical element of `TauCeti.BV μ Ω`
  attached to a finite-measure Caccioppoli set.
* `PaperLib.MeasureTheory.HasFinitePerimeterOn.gaussGreen_divergence`: generalized Gauss–Green
  theorem over De Giorgi's reduced boundary `TauCeti.reducedBoundary` with finite `ℋ^{d-1}` measure.
* `PaperLib.MeasureTheory.MemSBV`, `PaperLib.MeasureTheory.sbvSubmodule`,
  `PaperLib.MeasureTheory.SBV`: special functions of bounded variation on an open domain `Ω ⊆ E`.
* `PaperLib.MeasureTheory.memSBV_of_hasWeakFDerivOn`,
  `PaperLib.MeasureTheory.HasFinitePerimeterOn.memSBV_indicator`,
  `PaperLib.MeasureTheory.memBV_and_not_memSBV_cantorFunction_Ioo`: `W^{1,1}` and Caccioppoli
  inclusions into `SBV` and strictness of `SBV(Ω) ⊂ BV(Ω)`.
* `PaperLib.MeasureTheory.isoperimetricDeficit`,
  `PaperLib.MeasureTheory.fraenkelAsymmetry_sq_le_fmpIsoperimetricConst_mul_isoperimetricDeficit`:
  coordinate-free quantitative isoperimetric inequality.
* `PaperLib.MeasureTheory.volume_rpow_le_mul_eEuclideanCapacity`: Maz'ya's isocapacitary inequality
  for `n ≥ 3`.

## Source correspondence

- Literature: L. Ambrosio, N. Fusco, and D. Pallara, *Functions of Bounded Variation and Free
  Discontinuity Problems*, Oxford Mathematical Monographs, 2000, Chapters 3–4; F. Maggi, *Sets of
  Finite Perimeter and Geometric Variational Problems*, Cambridge University Press, 2012,
  Chapters 12–15 & 19–20; V. Maz'ya, *Sobolev Spaces*, 2nd ed., Springer, 2011, Section 2.2.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace PaperLib.MeasureTheory

open PaperLib.Geometry.MeasureTheory

/-! ### Caccioppoli sets of globally finite perimeter -/

section CaccioppoliSets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- A set `s ⊆ E` has *finite perimeter* (is a global Caccioppoli set) on an open domain
`Ω : Opens E` with respect to `μ` if `s` is `μ.restrict Ω`-null-measurable and its distributional
perimeter `TauCeti.perimeter μ Ω s` is finite. -/
def HasFinitePerimeterOn (μ : Measure E) (Ω : Opens E) (s : Set E) : Prop :=
  NullMeasurableSet s (μ.restrict Ω) ∧ TauCeti.perimeter μ Ω s < ∞

/-- Definitional unfolding of `HasFinitePerimeterOn`. -/
theorem hasFinitePerimeterOn_def (μ : Measure E) (Ω : Opens E) (s : Set E) :
    HasFinitePerimeterOn μ Ω s =
      (NullMeasurableSet s (μ.restrict Ω) ∧ TauCeti.perimeter μ Ω s < ∞) := by
  rfl

/-- Characterization of `HasFinitePerimeterOn`. -/
@[simp]
theorem hasFinitePerimeterOn_iff {μ : Measure E} {Ω : Opens E} {s : Set E} :
    HasFinitePerimeterOn μ Ω s ↔
      NullMeasurableSet s (μ.restrict Ω) ∧ TauCeti.perimeter μ Ω s < ∞ :=
  Iff.rfl

/-- A set of finite perimeter on `Ω` is null-measurable with respect to `μ.restrict Ω`. -/
theorem HasFinitePerimeterOn.nullMeasurableSet_restrict {μ : Measure E} {Ω : Opens E} {s : Set E}
    (hs : HasFinitePerimeterOn μ Ω s) : NullMeasurableSet s (μ.restrict Ω) :=
  hs.1

/-- A set of finite perimeter on `Ω` satisfies `TauCeti.perimeter μ Ω s < ∞`. -/
theorem HasFinitePerimeterOn.perimeter_lt_top {μ : Measure E} {Ω : Opens E} {s : Set E}
    (hs : HasFinitePerimeterOn μ Ω s) : TauCeti.perimeter μ Ω s < ∞ :=
  hs.2

/-- Non-infinite perimeter form of `HasFinitePerimeterOn`. -/
theorem HasFinitePerimeterOn.perimeter_ne_top {μ : Measure E} {Ω : Opens E} {s : Set E}
    (hs : HasFinitePerimeterOn μ Ω s) : TauCeti.perimeter μ Ω s ≠ ∞ :=
  hs.2.ne

/-- Every set of finite perimeter on `Ω` has locally finite perimeter on `Ω` when `μ` is locally
finite. -/
theorem HasFinitePerimeterOn.hasLocallyFinitePerimeterOn {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {Ω : Opens E} {s : Set E} (hs : HasFinitePerimeterOn μ Ω s) :
    HasLocallyFinitePerimeterOn μ Ω s :=
  HasLocallyFinitePerimeterOn.of_perimeter_ne_top hs.1 hs.perimeter_ne_top

/-- The empty set has finite perimeter on any open domain `Ω`. -/
theorem HasFinitePerimeterOn.empty (μ : Measure E) (Ω : Opens E) :
    HasFinitePerimeterOn μ Ω (∅ : Set E) := by
  refine ⟨MeasurableSet.empty.nullMeasurableSet, ?_⟩
  rw [TauCeti.perimeter_empty]
  exact ENNReal.zero_lt_top

/-- The ambient space `Set.univ` has finite perimeter on any open domain `Ω`. -/
theorem HasFinitePerimeterOn.univ [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω : Opens E) : HasFinitePerimeterOn μ Ω (Set.univ : Set E) := by
  refine ⟨MeasurableSet.univ.nullMeasurableSet, ?_⟩
  rw [TauCeti.perimeter_univ]
  exact ENNReal.zero_lt_top

/-- Complement stability of `HasFinitePerimeterOn` for additive Haar measures. -/
theorem HasFinitePerimeterOn.compl [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {s : Set E} (hs : HasFinitePerimeterOn μ Ω s) :
    HasFinitePerimeterOn μ Ω sᶜ := by
  refine ⟨hs.1.compl, ?_⟩
  rw [TauCeti.perimeter_compl]
  exact hs.2

/-- Complement invariance of `HasFinitePerimeterOn` for additive Haar measures. -/
theorem hasFinitePerimeterOn_compl_iff [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {s : Set E} :
    HasFinitePerimeterOn μ Ω sᶜ ↔ HasFinitePerimeterOn μ Ω s :=
  ⟨fun h ↦ compl_compl s ▸ h.compl, fun h ↦ h.compl⟩

/-- Restriction monotonicity of `HasFinitePerimeterOn` on smaller open sets `Ω' ≤ Ω`. -/
theorem HasFinitePerimeterOn.mono_opens {μ : Measure E} {Ω Ω' : Opens E} {s : Set E}
    (hs : HasFinitePerimeterOn μ Ω s) (h : Ω' ≤ Ω) :
    HasFinitePerimeterOn μ Ω' s :=
  ⟨hs.1.mono_ac (Measure.restrict_mono h le_rfl).absolutelyContinuous,
    (TauCeti.perimeter_mono h).trans_lt hs.2⟩

/-- Almost-everywhere congruence of `HasFinitePerimeterOn` on `Ω`. -/
theorem HasFinitePerimeterOn.congr_ae {μ : Measure E} {Ω : Opens E} {s t : Set E}
    (hs : HasFinitePerimeterOn μ Ω s) (hst : s =ᵐ[μ.restrict Ω] t) :
    HasFinitePerimeterOn μ Ω t :=
  ⟨hs.1.congr hst, (TauCeti.perimeter_congr_ae hst).symm ▸ hs.2⟩

/-- Submodularity of Caccioppoli perimeter on finite-perimeter sets. -/
theorem HasFinitePerimeterOn.perimeter_union_add_perimeter_inter_le [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {s t : Set E}
    (hs : HasFinitePerimeterOn μ Ω s) (ht : HasFinitePerimeterOn μ Ω t) :
    TauCeti.perimeter μ Ω (s ∪ t) + TauCeti.perimeter μ Ω (s ∩ t) ≤
      TauCeti.perimeter μ Ω s + TauCeti.perimeter μ Ω t :=
  TauCeti.perimeter_union_add_perimeter_inter_le hs.1 ht.1

/-- Finite-union closure of `HasFinitePerimeterOn`. -/
theorem HasFinitePerimeterOn.union [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {s t : Set E} (hs : HasFinitePerimeterOn μ Ω s)
    (ht : HasFinitePerimeterOn μ Ω t) :
    HasFinitePerimeterOn μ Ω (s ∪ t) :=
  ⟨hs.1.union ht.1, (TauCeti.perimeter_union_le hs.1 ht.1).trans_lt (ENNReal.add_lt_top.2
    ⟨hs.2, ht.2⟩)⟩

/-- Finite-intersection closure of `HasFinitePerimeterOn`. -/
theorem HasFinitePerimeterOn.inter [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {s t : Set E} (hs : HasFinitePerimeterOn μ Ω s)
    (ht : HasFinitePerimeterOn μ Ω t) :
    HasFinitePerimeterOn μ Ω (s ∩ t) :=
  ⟨hs.1.inter ht.1, (TauCeti.perimeter_inter_le hs.1 ht.1).trans_lt (ENNReal.add_lt_top.2
    ⟨hs.2, ht.2⟩)⟩

/-- Set-difference closure of `HasFinitePerimeterOn`. -/
theorem HasFinitePerimeterOn.sdiff [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {s t : Set E} (hs : HasFinitePerimeterOn μ Ω s)
    (ht : HasFinitePerimeterOn μ Ω t) :
    HasFinitePerimeterOn μ Ω (s \ t) :=
  ⟨hs.1.diff ht.1, (TauCeti.perimeter_diff_le hs.1 ht.1).trans_lt (ENNReal.add_lt_top.2
    ⟨hs.2, ht.2⟩)⟩

/-- The indicator function `s.indicator 1` of a finite-perimeter set `s` with `μ (s ∩ Ω) < ∞`
belongs to `TauCeti.MemBV μ Ω`. -/
theorem HasFinitePerimeterOn.memBV_indicator [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E}
    {s : Set E} (hs : HasFinitePerimeterOn μ Ω s) (hfin : μ (s ∩ Ω) < ∞) :
    TauCeti.MemBV μ Ω (s.indicator 1) := by
  rw [TauCeti.memBV_iff, ← TauCeti.perimeter_def]
  refine ⟨⟨aestronglyMeasurable_const.indicator₀ hs.1, ?_⟩, hs.2⟩
  have hnorm : (fun x ↦ ‖s.indicator (1 : E → ℝ) x‖ₑ) = s.indicator 1 := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [HasFiniteIntegral, hnorm, lintegral_indicator_one₀ hs.1,
    Measure.restrict_apply' Ω.isOpen.measurableSet]
  exact hfin

/-- Canonical element of `TauCeti.BV μ Ω` defined by the indicator `s.indicator 1` of a Caccioppoli
set `s` with `μ (s ∩ Ω) < ∞`. -/
def HasFinitePerimeterOn.bvIndicator [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E}
    {s : Set E} (hs : HasFinitePerimeterOn μ Ω s) (hfin : μ (s ∩ Ω) < ∞) :
    TauCeti.BV μ Ω :=
  TauCeti.BV.ofFunction (s.indicator 1) (hs.memBV_indicator hfin)

/-- Definitional unfolding of `HasFinitePerimeterOn.bvIndicator`. -/
theorem HasFinitePerimeterOn.bvIndicator_def [OpensMeasurableSpace E] {μ : Measure E}
    {Ω : Opens E} {s : Set E} (hs : HasFinitePerimeterOn μ Ω s) (hfin : μ (s ∩ Ω) < ∞) :
    hs.bvIndicator hfin = TauCeti.BV.ofFunction (s.indicator 1) (hs.memBV_indicator hfin) := by
  rfl

/-- Almost-everywhere coercion of `HasFinitePerimeterOn.bvIndicator` on `Ω`. -/
theorem HasFinitePerimeterOn.toL1_bvIndicator [OpensMeasurableSpace E] {μ : Measure E}
    {Ω : Opens E} {s : Set E} (hs : HasFinitePerimeterOn μ Ω s) (hfin : μ (s ∩ Ω) < ∞) :
    (hs.bvIndicator hfin : E → ℝ) =ᵐ[μ.restrict Ω] s.indicator 1 :=
  TauCeti.BV.coeFn_ofFunction (s.indicator 1) (hs.memBV_indicator hfin)

/-- The total variation of `HasFinitePerimeterOn.bvIndicator` equals `TauCeti.perimeter μ Ω s`. -/
@[simp]
theorem HasFinitePerimeterOn.totalVariationOn_bvIndicator [OpensMeasurableSpace E] {μ : Measure E}
    {Ω : Opens E} {s : Set E} (hs : HasFinitePerimeterOn μ Ω s) (hfin : μ (s ∩ Ω) < ∞) :
    TauCeti.totalVariationOn μ Ω (hs.bvIndicator hfin) = TauCeti.perimeter μ Ω s := by
  rw [bvIndicator_def, TauCeti.BV.totalVariationOn_ofFunction, TauCeti.perimeter_def]

/-- De Giorgi's reduced-boundary Hausdorff measure identity for sets of globally finite perimeter:
`perimeter volume Ω s = μHE[finrank ℝ E - 1] (reducedBoundary volume Ω s)`. -/
theorem HasFinitePerimeterOn.euclideanHausdorffMeasure_reducedBoundary_eq [BorelSpace E]
    {Ω : Opens E} {s : Set E} (hs : HasFinitePerimeterOn volume Ω s) :
    TauCeti.perimeter volume Ω s =
      μHE[Module.finrank ℝ E - 1] (TauCeti.reducedBoundary volume Ω s) :=
  hs.hasLocallyFinitePerimeterOn.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary

/-- Finiteness of the `(d - 1)`-dimensional Euclidean Hausdorff measure of the reduced boundary
`TauCeti.reducedBoundary volume Ω s` for any global Caccioppoli set `s` on `Ω`. -/
theorem HasFinitePerimeterOn.euclideanHausdorffMeasure_reducedBoundary_lt_top [BorelSpace E]
    {Ω : Opens E} {s : Set E} (hs : HasFinitePerimeterOn volume Ω s) :
    μHE[Module.finrank ℝ E - 1] (TauCeti.reducedBoundary volume Ω s) < ∞ :=
  hs.euclideanHausdorffMeasure_reducedBoundary_eq ▸ hs.2

/-- De Giorgi's generalized Gauss–Green theorem for sets of globally finite perimeter `s` on `Ω`
and compactly supported `C¹` vector fields `φ : E → E` with `tsupport φ ⊆ Ω`. -/
theorem HasFinitePerimeterOn.gaussGreen_divergence [BorelSpace E] {Ω : Opens E} {s : Set E}
    (hs : HasFinitePerimeterOn volume Ω s) {φ : E → E} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) :
    ∫ x in s, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) ∂volume =
      ∫ x in TauCeti.reducedBoundary volume Ω s,
        ⟪φ x, TauCeti.outerNormal volume Ω s x⟫ ∂μHE[Module.finrank ℝ E - 1] :=
  hs.hasLocallyFinitePerimeterOn.integral_trace_fderiv_eq_integral_inner_outerNormal hφ hc hsupp

/-- Caccioppoli `L¹_loc` sequential compactness for sequences of sets with uniformly bounded
perimeter on `Ω`. -/
theorem exists_subseq_L1_loc_of_hasFinitePerimeterOn_le [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} {s : ℕ → Set E} {M : ℝ≥0}
    (hs : ∀ n, NullMeasurableSet (s n) μ)
    (hP : ∀ n, HasFinitePerimeterOn μ Ω (s n) ∧ TauCeti.perimeter μ Ω (s n) ≤ M) :
    ∃ t : Set E, MeasurableSet t ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ K : Set E, IsCompact K → K ⊆ Ω →
        Tendsto (fun k ↦ μ (symmDiff (s (φ k)) t ∩ K)) atTop (𝓝 0) := by
  refine TauCeti.exists_subseq_tendsto_measure_symmDiff_inter_of_perimeter_le hs ?_
  intro K _ hKΩ
  exact ⟨Ω, hKΩ, le_rfl, M, fun n ↦ (hP n).2⟩

/-- Every open Euclidean ball `Metric.ball c r` (`r > 0`) in a finite-dimensional real inner
product space has globally finite perimeter on `⊤ : Opens E`. -/
theorem hasFinitePerimeterOn_ball [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (c : E)
    {r : ℝ} (hr : 0 < r) :
    HasFinitePerimeterOn μ (⊤ : Opens E) (Metric.ball c r) := by
  refine ⟨isOpen_ball.measurableSet.nullMeasurableSet, ?_⟩
  rw [TauCeti.perimeter_ball hr]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top
    ENNReal.ofReal_lt_top) measure_ball_lt_top

/-- Sharpness counterexample: the bounded open union
`PaperLib.Geometry.MeasureTheory.harmonicAlternatingIntervals` ⊆ (0, 1) does not have globally
finite perimeter on `ℝ`. -/
theorem not_hasFinitePerimeterOn_harmonicAlternatingIntervals :
    ¬ HasFinitePerimeterOn volume (⊤ : Opens ℝ) harmonicAlternatingIntervals := by
  intro h
  exact not_hasLocallyFinitePerimeterOn_harmonicAlternatingIntervals
    h.hasLocallyFinitePerimeterOn

end CaccioppoliSets

/-! ### Ambrosio–Fusco–Pallara special functions of bounded variation (`SBV`) -/

section SpecialBoundedVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma sigmaFinite_comap_volume_opens (Ω : Opens E) :
    SigmaFinite (volume.comap ((↑) : Ω → E)) := by
  have hme : MeasurableEmbedding ((↑) : Ω → E) :=
    MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
  refine ⟨⟨{
    set := fun n ↦ ((↑) : Ω → E) ⁻¹' spanningSets (volume : Measure E) n
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      rw [hme.comap_apply]
      exact (measure_mono (Set.image_preimage_subset _ _)).trans_lt
        (measure_spanningSets_lt_top volume n)
    spanning := by
      rw [← Set.preimage_iUnion, iUnion_spanningSets, Set.preimage_univ] }⟩⟩

private lemma variationMeasure_le_of_forall_opens_le {Ω : Opens E} {u : E → ℝ}
    {η : Measure Ω} [IsFiniteMeasure η]
    (hle : ∀ U : Opens E, U ≤ Ω →
      TauCeti.variationMeasure volume Ω u (((↑) : Ω → E) ⁻¹' (U : Set E)) ≤
        η (((↑) : Ω → E) ⁻¹' (U : Set E)))
    (A : Set Ω) :
    TauCeti.variationMeasure volume Ω u A ≤ η A := by
  rw [Set.measure_eq_iInf_isOpen A η]
  refine le_iInf fun W ↦ le_iInf fun hAW ↦ le_iInf fun hW ↦ ?_
  let U : Opens E := ⟨((↑) : Ω → E) '' W, Ω.isOpen.isOpenMap_subtype_val W hW⟩
  have hUΩ : U ≤ Ω := Subtype.coe_image_subset (Ω : Set E) W
  have hpre : ((↑) : Ω → E) ⁻¹' (U : Set E) = W := Set.preimage_image_eq W Subtype.val_injective
  exact (measure_mono hAW).trans (hpre ▸ hle U hUΩ)

private lemma variationMeasure_add_le_of_memBV {Ω : Opens E} {u v : E → ℝ}
    (hu : TauCeti.MemBV volume Ω u) (hv : TauCeti.MemBV volume Ω v) (A : Set Ω) :
    TauCeti.variationMeasure volume Ω (u + v) A ≤
      (TauCeti.variationMeasure volume Ω u + TauCeti.variationMeasure volume Ω v) A := by
  have huv := hu.add hv
  have hfin_u : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn volume U u ≠ ∞ :=
    fun _ _ hKΩ ↦ ⟨Ω, hKΩ, hu.totalVariationOn_lt_top.ne⟩
  have hfin_v : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn volume U v ≠ ∞ :=
    fun _ _ hKΩ ↦ ⟨Ω, hKΩ, hv.totalVariationOn_lt_top.ne⟩
  have hfin_uv : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn volume U (u + v) ≠ ∞ :=
    fun _ _ hKΩ ↦ ⟨Ω, hKΩ, huv.totalVariationOn_lt_top.ne⟩
  have : IsFiniteMeasure (TauCeti.variationMeasure volume Ω u) :=
    ⟨by rw [TauCeti.variationMeasure_univ hu.integrableOn.locallyIntegrableOn hfin_u]
        exact hu.totalVariationOn_lt_top⟩
  have : IsFiniteMeasure (TauCeti.variationMeasure volume Ω v) :=
    ⟨by rw [TauCeti.variationMeasure_univ hv.integrableOn.locallyIntegrableOn hfin_v]
        exact hv.totalVariationOn_lt_top⟩
  refine variationMeasure_le_of_forall_opens_le (fun U hUΩ ↦ ?_) A
  rw [add_apply,
    TauCeti.variationMeasure_preimage_coe huv.integrableOn.locallyIntegrableOn hfin_uv hUΩ,
    TauCeti.variationMeasure_preimage_coe hu.integrableOn.locallyIntegrableOn hfin_u hUΩ,
    TauCeti.variationMeasure_preimage_coe hv.integrableOn.locallyIntegrableOn hfin_v hUΩ]
  exact TauCeti.totalVariationOn_add_le (hu.mono hUΩ).integrableOn.locallyIntegrableOn

private lemma variationMeasure_smul_eq_of_memBV {Ω : Opens E} {u : E → ℝ}
    (hu : TauCeti.MemBV volume Ω u) (c : ℝ) :
    TauCeti.variationMeasure volume Ω (c • u) =
      ‖c‖ₑ • TauCeti.variationMeasure volume Ω u := by
  have hcu := hu.smul c
  have hfin_u : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn volume U u ≠ ∞ :=
    fun _ _ hKΩ ↦ ⟨Ω, hKΩ, hu.totalVariationOn_lt_top.ne⟩
  have hfin_cu : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn volume U (c • u) ≠ ∞ :=
    fun _ _ hKΩ ↦ ⟨Ω, hKΩ, hcu.totalVariationOn_lt_top.ne⟩
  have : IsFiniteMeasure (TauCeti.variationMeasure volume Ω u) :=
    ⟨by rw [TauCeti.variationMeasure_univ hu.integrableOn.locallyIntegrableOn hfin_u]
        exact hu.totalVariationOn_lt_top⟩
  have : IsFiniteMeasure (‖c‖ₑ • TauCeti.variationMeasure volume Ω u) :=
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (eNorm_lt_top) (measure_lt_top _ _)⟩
  refine (TauCeti.eq_variationMeasure hcu.integrableOn.locallyIntegrableOn hfin_cu ?_).symm
  intro U hUΩ
  rw [smul_apply, smul_eq_mul,
    TauCeti.variationMeasure_preimage_coe hu.integrableOn.locallyIntegrableOn hfin_u hUΩ,
    TauCeti.totalVariationOn_smul]

private lemma singularPart_eq_zero_of_le_add {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ μ₃ ν : Measure α} [SigmaFinite μ₂] [SigmaFinite μ₃] [SigmaFinite ν]
    (hle : ∀ A : Set α, μ₁ A ≤ μ₂ A + μ₃ A) {C : Set α}
    (h₂ : μ₂.singularPart ν C = 0) (h₃ : μ₃.singularPart ν C = 0) :
    μ₁.singularPart ν C = 0 := by
  have hperp := Measure.mutuallySingular_singularPart μ₁ ν
  let N := hperp.nullSet
  have hμ₁N : μ₁.singularPart ν N = 0 := hperp.measure_nullSet
  have hνNc : ν Nᶜ = 0 := hperp.measure_compl_nullSet
  have hsplit : C ⊆ (C ∩ N) ∪ (C ∩ Nᶜ) := fun x hx ↦ by
    by_cases hxN : x ∈ N
    · exact Or.inl ⟨hx, hxN⟩
    · exact Or.inr ⟨hx, hxN⟩
  refine nonpos_iff_eq_zero.mp ((measure_mono hsplit).trans ((measure_union_le _ _).trans ?_))
  have hleft : μ₁.singularPart ν (C ∩ N) = 0 :=
    nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_right).trans hμ₁N.le)
  have hright : μ₁.singularPart ν (C ∩ Nᶜ) = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    calc
      μ₁.singularPart ν (C ∩ Nᶜ) ≤ μ₁ (C ∩ Nᶜ) := Measure.singularPart_le μ₁ ν (C ∩ Nᶜ)
      _ ≤ μ₂ (C ∩ Nᶜ) + μ₃ (C ∩ Nᶜ) := hle (C ∩ Nᶜ)
      _ = 0 := by
        have h20 : μ₂ (C ∩ Nᶜ) = 0 := by
          have hdec := congrArg (fun m : Measure α ↦ m (C ∩ Nᶜ))
            (Measure.haveLebesgueDecomposition_add μ₂ ν)
          rw [add_apply] at hdec
          have hs : μ₂.singularPart ν (C ∩ Nᶜ) = 0 :=
            nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_left).trans h₂.le)
          have hac : (ν.withDensity (μ₂.rnDeriv ν)) (C ∩ Nᶜ) = 0 :=
            nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_right).trans
              (withDensity_absolutelyContinuous ν (μ₂.rnDeriv ν) hνNc).le)
          simpa [hs, hac] using hdec
        have h30 : μ₃ (C ∩ Nᶜ) = 0 := by
          have hdec := congrArg (fun m : Measure α ↦ m (C ∩ Nᶜ))
            (Measure.haveLebesgueDecomposition_add μ₃ ν)
          rw [add_apply] at hdec
          have hs : μ₃.singularPart ν (C ∩ Nᶜ) = 0 :=
            nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_left).trans h₃.le)
          have hac : (ν.withDensity (μ₃.rnDeriv ν)) (C ∩ Nᶜ) = 0 :=
            nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_right).trans
              (withDensity_absolutelyContinuous ν (μ₃.rnDeriv ν) hνNc).le)
          simpa [hs, hac] using hdec
        simp [h20, h30]
  simp [hleft, hright]

/-- A function `u : E → ℝ` is a *special function of bounded variation* (`SBV`) on an open domain
`Ω : Opens E` (Ambrosio–Fusco–Pallara, Definition 4.1 & Proposition 4.2) if `u ∈ BV(Ω)` and the
Lebesgue-singular part of its total-variation Radon measure `|Du|` on `Ω` is concentrated on a
countably `(finrank ℝ E - 1)`-rectifiable subset of `E` (equivalently, its Cantor derivative
vanishes identically). -/
def MemSBV (Ω : Opens E) (u : E → ℝ) : Prop :=
  TauCeti.MemBV volume Ω u ∧
    ∃ S : Set E, TauCeti.CountablyRectifiable (Module.finrank ℝ E - 1) S ∧
      (TauCeti.variationMeasure volume Ω u).singularPart
        (volume.comap ((↑) : Ω → E)) (((↑) : Ω → E) ⁻¹' S)ᶜ = 0

/-- Definitional unfolding of `MemSBV`. -/
theorem memSBV_def (Ω : Opens E) (u : E → ℝ) :
    MemSBV Ω u =
      (TauCeti.MemBV volume Ω u ∧
        ∃ S : Set E, TauCeti.CountablyRectifiable (Module.finrank ℝ E - 1) S ∧
          (TauCeti.variationMeasure volume Ω u).singularPart
            (volume.comap ((↑) : Ω → E)) (((↑) : Ω → E) ⁻¹' S)ᶜ = 0) := by
  rfl

/-- Characterization of `MemSBV`. -/
theorem memSBV_iff {Ω : Opens E} {u : E → ℝ} :
    MemSBV Ω u ↔
      TauCeti.MemBV volume Ω u ∧
        ∃ S : Set E, TauCeti.CountablyRectifiable (Module.finrank ℝ E - 1) S ∧
          (TauCeti.variationMeasure volume Ω u).singularPart
            (volume.comap ((↑) : Ω → E)) (((↑) : Ω → E) ⁻¹' S)ᶜ = 0 :=
  Iff.rfl

/-- Every `MemSBV` function belongs to `TauCeti.MemBV volume Ω`. -/
theorem MemSBV.memBV {Ω : Opens E} {u : E → ℝ} (hu : MemSBV Ω u) :
    TauCeti.MemBV volume Ω u :=
  hu.1

/-- Extraction of the countably `(finrank ℝ E - 1)`-rectifiable carrier supporting the singular
variation measure of `u ∈ SBV(Ω)`. -/
theorem MemSBV.exists_countablyRectifiable_singularPart_eq_zero {Ω : Opens E} {u : E → ℝ}
    (hu : MemSBV Ω u) :
    ∃ S : Set E, TauCeti.CountablyRectifiable (Module.finrank ℝ E - 1) S ∧
      (TauCeti.variationMeasure volume Ω u).singularPart
        (volume.comap ((↑) : Ω → E)) (((↑) : Ω → E) ⁻¹' S)ᶜ = 0 :=
  hu.2

/-- Almost-everywhere congruence of `MemSBV` on `Ω`. -/
theorem memSBV_congr_ae {Ω : Opens E} {u v : E → ℝ} (huv : u =ᵐ[volume.restrict Ω] v) :
    MemSBV Ω u ↔ MemSBV Ω v := by
  simp only [memSBV_iff, TauCeti.memBV_congr_ae huv, TauCeti.variationMeasure_congr_ae huv]

/-- The zero function belongs to `MemSBV Ω`. -/
theorem MemSBV.zero (Ω : Opens E) : MemSBV Ω (0 : E → ℝ) := by
  refine ⟨TauCeti.MemBV.zero, ∅, TauCeti.CountablyRectifiable.empty, ?_⟩
  have h0 : TauCeti.variationMeasure volume Ω (0 : E → ℝ) = 0 := by
    have hfin : ∀ K, IsCompact K → K ⊆ Ω →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn volume U (0 : E → ℝ) ≠ ∞ :=
      fun _ _ hKΩ ↦ ⟨Ω, hKΩ, TauCeti.MemBV.zero.totalVariationOn_lt_top.ne⟩
    have huniv : TauCeti.variationMeasure volume Ω (0 : E → ℝ) Set.univ = 0 := by
      rw [TauCeti.variationMeasure_univ TauCeti.MemBV.zero.integrableOn.locallyIntegrableOn hfin]
      exact TauCeti.totalVariationOn_const 0
    exact Measure.measure_univ_eq_zero.mp huniv
  simp [h0]

/-- Scalar multiplication preserves `MemSBV Ω`. -/
theorem MemSBV.smul {Ω : Opens E} {u : E → ℝ} (hu : MemSBV Ω u) (c : ℝ) :
    MemSBV Ω (c • u) := by
  obtain ⟨hbu, S, hS, hsing⟩ := hu
  refine ⟨hbu.smul c, S, hS, ?_⟩
  have : SigmaFinite (volume.comap ((↑) : Ω → E)) := sigmaFinite_comap_volume_opens Ω
  have hfin_u : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn volume U u ≠ ∞ :=
    fun _ _ hKΩ ↦ ⟨Ω, hKΩ, hbu.totalVariationOn_lt_top.ne⟩
  have : IsFiniteMeasure (TauCeti.variationMeasure volume Ω u) :=
    ⟨by rw [TauCeti.variationMeasure_univ hbu.integrableOn.locallyIntegrableOn hfin_u]
        exact hbu.totalVariationOn_lt_top⟩
  by_cases hc : c = 0
  · subst hc
    have h0 : TauCeti.variationMeasure volume Ω (0 : E → ℝ) = 0 := by
      rw [← Measure.measure_univ_eq_zero,
        TauCeti.variationMeasure_univ TauCeti.MemBV.zero.integrableOn.locallyIntegrableOn
          (fun _ _ hKΩ ↦ ⟨Ω, hKΩ, TauCeti.MemBV.zero.totalVariationOn_lt_top.ne⟩)]
      exact TauCeti.totalVariationOn_const 0
    rw [zero_smul, h0]
    simp
  · have hsmul : TauCeti.variationMeasure volume Ω (c • u) =
        ‖c‖₊ • TauCeti.variationMeasure volume Ω u := by
      rw [variationMeasure_smul_eq_of_memBV hbu c]
      rfl
    rw [hsmul, Measure.singularPart_smul, smul_apply, hsing, smul_zero]

/-- Negation preserves `MemSBV Ω`. -/
theorem MemSBV.neg {Ω : Opens E} {u : E → ℝ} (hu : MemSBV Ω u) :
    MemSBV Ω (-u) := by
  simpa [neg_one_smul] using hu.smul (-1 : ℝ)

/-- Addition preserves `MemSBV Ω`. -/
theorem MemSBV.add {Ω : Opens E} {u v : E → ℝ} (hu : MemSBV Ω u) (hv : MemSBV Ω v) :
    MemSBV Ω (u + v) := by
  obtain ⟨hbu, Su, hSu, hsing_u⟩ := hu
  obtain ⟨hbv, Sv, hSv, hsing_v⟩ := hv
  refine ⟨hbu.add hbv, Su ∪ Sv, hSu.union hSv, ?_⟩
  have : SigmaFinite (volume.comap ((↑) : Ω → E)) := sigmaFinite_comap_volume_opens Ω
  have hfin_u : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn volume U u ≠ ∞ :=
    fun _ _ hKΩ ↦ ⟨Ω, hKΩ, hbu.totalVariationOn_lt_top.ne⟩
  have hfin_v : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn volume U v ≠ ∞ :=
    fun _ _ hKΩ ↦ ⟨Ω, hKΩ, hbv.totalVariationOn_lt_top.ne⟩
  have : IsFiniteMeasure (TauCeti.variationMeasure volume Ω u) :=
    ⟨by rw [TauCeti.variationMeasure_univ hbu.integrableOn.locallyIntegrableOn hfin_u]
        exact hbu.totalVariationOn_lt_top⟩
  have : IsFiniteMeasure (TauCeti.variationMeasure volume Ω v) :=
    ⟨by rw [TauCeti.variationMeasure_univ hbv.integrableOn.locallyIntegrableOn hfin_v]
        exact hbv.totalVariationOn_lt_top⟩
  have hsub_u : (((↑) : Ω → E) ⁻¹' (Su ∪ Sv))ᶜ ⊆ (((↑) : Ω → E) ⁻¹' Su)ᶜ :=
    Set.compl_subset_compl.mpr (Set.preimage_mono Set.subset_union_left)
  have hsub_v : (((↑) : Ω → E) ⁻¹' (Su ∪ Sv))ᶜ ⊆ (((↑) : Ω → E) ⁻¹' Sv)ᶜ :=
    Set.compl_subset_compl.mpr (Set.preimage_mono Set.subset_union_right)
  exact singularPart_eq_zero_of_le_add (variationMeasure_add_le_of_memBV hbu hbv)
    (nonpos_iff_eq_zero.mp ((measure_mono hsub_u).trans hsing_u.le))
    (nonpos_iff_eq_zero.mp ((measure_mono hsub_v).trans hsing_v.le))

/-- Subtraction preserves `MemSBV Ω`. -/
theorem MemSBV.sub {Ω : Opens E} {u v : E → ℝ} (hu : MemSBV Ω u) (hv : MemSBV Ω v) :
    MemSBV Ω (u - v) := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

/-- The `ℝ`-submodule of `TauCeti.BV volume Ω` consisting of special functions of bounded
variation on `Ω`. -/
def sbvSubmodule (Ω : Opens E) : Submodule ℝ (TauCeti.BV volume Ω) where
  carrier := {u : TauCeti.BV volume Ω | MemSBV Ω u}
  zero_mem' := (memSBV_congr_ae TauCeti.BV.coeFn_zero).2 (MemSBV.zero Ω)
  add_mem' {u v} hu hv := (memSBV_congr_ae (TauCeti.BV.coeFn_add u v)).2 (hu.add hv)
  smul_mem' c {u} hu := (memSBV_congr_ae (TauCeti.BV.coeFn_smul c u)).2 (hu.smul c)

/-- Membership in `sbvSubmodule Ω` coincides with `MemSBV Ω`. -/
@[simp]
theorem mem_sbvSubmodule {Ω : Opens E} {u : TauCeti.BV volume Ω} :
    u ∈ sbvSubmodule Ω ↔ MemSBV Ω u :=
  Iff.rfl

/-- The vector space `SBV(Ω)` of equivalence classes of special functions of bounded variation on
an open domain `Ω : Opens E`. -/
structure SBV (Ω : Opens E) where
  /-- Underlying `sbvSubmodule` element in `TauCeti.BV volume Ω`. -/
  toSubmodule : sbvSubmodule Ω

/-- Canonical linear projection from `SBV Ω` to `TauCeti.BV volume Ω`. -/
def SBV.toBV {Ω : Opens E} (u : SBV Ω) : TauCeti.BV volume Ω :=
  u.toSubmodule.1

instance SBV.instCoeOutBV (Ω : Opens E) : CoeOut (SBV Ω) (TauCeti.BV volume Ω) :=
  ⟨SBV.toBV⟩

instance SBV.instCoeFun (Ω : Opens E) : CoeFun (SBV Ω) (fun _ ↦ E → ℝ) :=
  ⟨fun u ↦ (u.toBV : E → ℝ)⟩

/-- Almost-everywhere extensionality on `Ω` for `SBV Ω`. -/
@[ext]
theorem SBV.ext {Ω : Opens E} {u v : SBV Ω} (h : (u : E → ℝ) =ᵐ[volume.restrict Ω] v) :
    u = v := by
  cases u with | mk u =>
  cases v with | mk v =>
  congr 1
  exact Subtype.ext (TauCeti.BV.ext h)

/-- Every element of `SBV Ω` satisfies `MemSBV Ω`. -/
theorem SBV.memSBV {Ω : Opens E} (u : SBV Ω) : MemSBV Ω u :=
  u.toSubmodule.2

/-- Construct an element of `SBV Ω` from a representative function `u : E → ℝ` satisfying
`MemSBV Ω u`. -/
def SBV.ofFunction {Ω : Opens E} (u : E → ℝ) (hu : MemSBV Ω u) : SBV Ω :=
  ⟨⟨TauCeti.BV.ofFunction u hu.memBV,
    (memSBV_congr_ae (TauCeti.BV.coeFn_ofFunction u hu.memBV)).2 hu⟩⟩

/-- Projecting `SBV.ofFunction u hu` to `TauCeti.BV` recovers `TauCeti.BV.ofFunction u hu.memBV`. -/
@[simp]
theorem SBV.toBV_ofFunction {Ω : Opens E} (u : E → ℝ) (hu : MemSBV Ω u) :
    (SBV.ofFunction u hu).toBV = TauCeti.BV.ofFunction u hu.memBV := by
  rfl

/-- Zero element of `SBV Ω`. -/
instance SBV.instZero (Ω : Opens E) : Zero (SBV Ω) := ⟨⟨0⟩⟩

/-- Addition on `SBV Ω`. -/
instance SBV.instAdd (Ω : Opens E) : Add (SBV Ω) := ⟨fun u v ↦ ⟨u.1 + v.1⟩⟩

/-- Negation on `SBV Ω`. -/
instance SBV.instNeg (Ω : Opens E) : Neg (SBV Ω) := ⟨fun u ↦ ⟨-u.1⟩⟩

/-- Subtraction on `SBV Ω`. -/
instance SBV.instSub (Ω : Opens E) : Sub (SBV Ω) := ⟨fun u v ↦ ⟨u.1 - v.1⟩⟩

/-- Natural-number scalar multiplication on `SBV Ω`. -/
instance SBV.instSMulNat (Ω : Opens E) : SMul ℕ (SBV Ω) := ⟨fun n u ↦ ⟨n • u.1⟩⟩

/-- Integer scalar multiplication on `SBV Ω`. -/
instance SBV.instSMulInt (Ω : Opens E) : SMul ℤ (SBV Ω) := ⟨fun n u ↦ ⟨n • u.1⟩⟩

/-- Real scalar multiplication on `SBV Ω`. -/
instance SBV.instSMulReal (Ω : Opens E) : SMul ℝ (SBV Ω) := ⟨fun c u ↦ ⟨c • u.1⟩⟩

/-- Additive commutative group structure on `SBV Ω` induced by `sbvSubmodule Ω`. -/
instance SBV.instAddCommGroup (Ω : Opens E) : AddCommGroup (SBV Ω) :=
  Function.Injective.addCommGroup SBV.toSubmodule
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector-space structure on `SBV Ω` induced by `sbvSubmodule Ω`. -/
instance SBV.instModule (Ω : Opens E) : Module ℝ (SBV Ω) :=
  Function.Injective.module ℝ
    { toFun := SBV.toSubmodule, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl) (fun _ _ ↦ rfl)

/-- Every Sobolev function `u ∈ W^{1,1}(Ω)` (`IntegrableOn u Ω volume`,
`HasWeakFDerivOn volume Ω u G`, `IntegrableOn G Ω volume`) belongs to `MemSBV Ω` because its
distributional variation measure is absolutely continuous with respect to Lebesgue measure. -/
theorem memSBV_of_hasWeakFDerivOn {Ω : Opens E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}
    (hu_int : IntegrableOn u Ω volume) (hG_int : IntegrableOn G Ω volume)
    (hw : TauCeti.HasWeakFDerivOn volume Ω u G) :
    MemSBV Ω u := by
  have htv_lt : TauCeti.totalVariationOn volume Ω u < ∞ :=
    (hw.totalVariationOn_lt_top_iff_integrableOn).2 hG_int
  have hbu : TauCeti.MemBV volume Ω u := TauCeti.memBV_iff.2 ⟨hu_int, htv_lt⟩
  refine ⟨hbu, ∅, TauCeti.CountablyRectifiable.empty, ?_⟩
  let ν : Measure Ω := volume.comap ((↑) : Ω → E)
  have : SigmaFinite ν := sigmaFinite_comap_volume_opens Ω
  let η : Measure Ω := ν.withDensity (fun x : Ω ↦ ‖G x‖ₑ)
  have hme : MeasurableEmbedding ((↑) : Ω → E) :=
    MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
  have hη_univ : η Set.univ < ∞ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← hme.lintegral_map (fun y ↦ ‖G y‖ₑ), hme.map_comap, Subtype.range_coe]
    exact hG_int.2
  have : IsFiniteMeasure η := ⟨hη_univ⟩
  have hfin_u : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn volume U u ≠ ∞ :=
    fun _ _ hKΩ ↦ ⟨Ω, hKΩ, htv_lt.ne⟩
  have hle : ∀ A : Set Ω, TauCeti.variationMeasure volume Ω u A ≤ η A + (0 : Measure Ω) A := by
    intro A
    rw [show (0 : Measure Ω) A = 0 from rfl, add_zero]
    refine variationMeasure_le_of_forall_opens_le (fun U hUΩ ↦ ?_) A
    rw [TauCeti.variationMeasure_preimage_coe hu_int.locallyIntegrableOn hfin_u hUΩ,
      withDensity_apply _ (U.isOpen.measurableSet.preimage measurable_subtype_coe)]
    have hrhs : ∫⁻ x in ((↑) : Ω → E) ⁻¹' (U : Set E), ‖G x‖ₑ ∂ν = ∫⁻ y in U, ‖G y‖ₑ ∂volume := by
      rw [← lintegral_indicator (U.isOpen.measurableSet.preimage measurable_subtype_coe),
        show (fun x : Ω ↦ (((↑) : Ω → E) ⁻¹' (U : Set E)).indicator (fun z : Ω ↦ ‖G z‖ₑ) x) =
            (fun x : Ω ↦ (U : Set E).indicator (fun z : E ↦ ‖G z‖ₑ) (x : E)) by
          ext x; by_cases hx : (x : E) ∈ (U : Set E) <;> simp [hx],
        ← hme.lintegral_map (fun y : E ↦ (U : Set E).indicator (fun z : E ↦ ‖G z‖ₑ) y),
        hme.map_comap, Subtype.range_coe, lintegral_indicator U.isOpen.measurableSet,
        Measure.restrict_restrict U.isOpen.measurableSet,
        Set.inter_eq_self_of_subset_left hUΩ]
    rw [hrhs]
    exact (hw.mono hUΩ).totalVariationOn_le_setLIntegral_enorm
  have hη_sing : η.singularPart ν (((↑) : Ω → E) ⁻¹' (∅ : Set E))ᶜ = 0 := by
    rw [Measure.singularPart_eq_zero_of_ac (withDensity_absolutelyContinuous ν _)]
    simp
  exact singularPart_eq_zero_of_le_add hle hη_sing (by simp)

/-- The indicator `s.indicator 1` of any finite-perimeter Caccioppoli set `s` with
`volume (s ∩ Ω) < ∞` belongs to `MemSBV Ω`, with jump set supported on De Giorgi's reduced boundary
`TauCeti.reducedBoundary volume Ω s`. -/
theorem HasFinitePerimeterOn.memSBV_indicator {Ω : Opens E} {s : Set E}
    (hs : HasFinitePerimeterOn volume Ω s) (hfin : volume (s ∩ Ω) < ∞) :
    MemSBV Ω (s.indicator 1) := by
  refine ⟨hs.memBV_indicator hfin, TauCeti.reducedBoundary volume Ω s,
    TauCeti.countablyRectifiable_reducedBoundary Ω s, ?_⟩
  have hzero : TauCeti.variationMeasure volume Ω (s.indicator 1)
      (((↑) : Ω → E) ⁻¹' TauCeti.reducedBoundary volume Ω s)ᶜ = 0 :=
    TauCeti.ae_mem_reducedBoundary
  exact nonpos_iff_eq_zero.mp ((Measure.singularPart_le _ _ _).trans hzero.le)

private lemma countable_of_countablyRectifiable_zero {S : Set ℝ}
    (hS : TauCeti.CountablyRectifiable 0 S) : S.Countable := by
  rw [TauCeti.countablyRectifiable_iff] at hS
  obtain ⟨A, f, _, hnull⟩ := hS
  have hunion_cnt : (⋃ i, Set.range (f i)).Countable :=
    Set.countable_iUnion fun i ↦ Set.countable_range (f i)
  have hdiff_empty : S \ ⋃ i, Set.range (f i) = ∅ := by
    by_contra hne
    have h1 : (1 : ℝ≥0∞) ≤ μHE[0] (S \ ⋃ i, Set.range (f i)) := by
      rw [Measure.euclideanHausdorffMeasure_zero]
      exact Measure.one_le_hausdorffMeasure_zero_of_nonempty (Set.nonempty_iff_ne_empty.2 hne)
    rw [hnull] at h1
    exact absurd h1 (by simp)
  exact hunion_cnt.mono fun x hx ↦
    by_contra fun hx' ↦ Set.notMem_empty x (hdiff_empty ▸ ⟨hx, hx'⟩)

/-- **Strictness of `SBV((0, 1)) ⊂ BV((0, 1))`**: the classical Cantor–Vitali staircase
`TauCeti.cantorFunction` belongs to `TauCeti.MemBV` on `(0, 1)` with total variation `1`, yet does
not belong to `MemSBV` because its variation measure is atomless and purely Cantor-singular. -/
theorem memBV_and_not_memSBV_cantorFunction_Ioo :
    let Ω : Opens ℝ := ⟨Set.Ioo 0 1, isOpen_Ioo⟩
    TauCeti.MemBV volume Ω TauCeti.cantorFunction ∧ ¬ MemSBV Ω TauCeti.cantorFunction := by
  intro Ω
  have hbv : TauCeti.MemBV volume Ω TauCeti.cantorFunction :=
    TauCeti.memBV_cantorFunction Ω (by simp [Ω])
  refine ⟨hbv, fun hsbv ↦ ?_⟩
  obtain ⟨_, S, hS_rect, hsing_compl⟩ := hsbv
  have hS_cnt : S.Countable := by
    have hdim : Module.finrank ℝ ℝ - 1 = 0 := by simp
    exact countable_of_countablyRectifiable_zero (hdim ▸ hS_rect)
  let ν : Measure Ω := volume.comap ((↑) : Ω → ℝ)
  let μc : Measure Ω := TauCeti.variationMeasure volume Ω TauCeti.cantorFunction
  have : SigmaFinite ν := sigmaFinite_comap_volume_opens Ω
  have hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
        TauCeti.totalVariationOn volume U TauCeti.cantorFunction ≠ ∞ :=
    fun _ _ hKΩ ↦ ⟨Ω, hKΩ, hbv.totalVariationOn_lt_top.ne⟩
  have : IsFiniteMeasure μc :=
    ⟨by rw [TauCeti.variationMeasure_univ hbv.integrableOn.locallyIntegrableOn hfin]
        exact hbv.totalVariationOn_lt_top⟩
  have hsing_eq : μc.singularPart ν = μc :=
    Measure.singularPart_eq_self.2 (TauCeti.mutuallySingular_variationMeasure_cantorFunction Ω)
  have hpre_cnt : (((↑) : Ω → ℝ) ⁻¹' S).Countable := hS_cnt.preimage Subtype.val_injective
  have hμ_pre : μc (((↑) : Ω → ℝ) ⁻¹' S) = 0 := by
    have hb : μc (⋃ x ∈ ((↑) : Ω → ℝ) ⁻¹' S, ({x} : Set Ω)) = 0 :=
      (measure_biUnion_null_iff hpre_cnt).2 fun x _ ↦
        TauCeti.variationMeasure_cantorFunction_singleton Ω x
    have hpre_eq : ((↑) : Ω → ℝ) ⁻¹' S = ⋃ x ∈ ((↑) : Ω → ℝ) ⁻¹' S, ({x} : Set Ω) := by
      ext y; simp
    rw [hpre_eq]
    exact hb
  have hμ_compl : μc (((↑) : Ω → ℝ) ⁻¹' S)ᶜ = 0 := hsing_eq ▸ hsing_compl
  have huniv_zero : μc Set.univ = 0 := by
    rw [← Set.union_compl_self (((↑) : Ω → ℝ) ⁻¹' S)]
    exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by simp [hμ_pre, hμ_compl]))
  have huniv_one : μc Set.univ = 1 := by
    rw [TauCeti.variationMeasure_univ hbv.integrableOn.locallyIntegrableOn hfin]
    exact TauCeti.totalVariationOn_Ioo_cantorFunction
  exact zero_ne_one (huniv_zero.symm.trans huniv_one)

end SpecialBoundedVariation

/-! ### Coordinate-free quantitative isoperimetric inequality & Maz'ya capacity bound -/

section QuantitativeIsoperimetryAndCapacity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The scale-invariant *isoperimetric deficit* `δ(s)` of a subset `s ⊆ E` in a finite-dimensional
real inner product space `E`, defined as
`(perimeter volume ⊤ s).toReal / (d * |B_1|^(1/d) * |s|^((d-1)/d)) - 1` when `0 < |s| < ∞` and
`perimeter volume ⊤ s < ∞`, and `0` in degenerate infinite or zero-volume regimes. -/
def isoperimetricDeficit (s : Set E) : ℝ :=
  if volume s = 0 ∨ volume s = ∞ ∨ TauCeti.perimeter volume ⊤ s = ∞ then 0
  else
    (TauCeti.perimeter volume ⊤ s).toReal /
      ((Module.finrank ℝ E : ℝ) *
        volume.real (Metric.ball (0 : E) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹) *
        (volume.real s) ^ (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ))) - 1

/-- Definitional unfolding of `isoperimetricDeficit`. -/
theorem isoperimetricDeficit_def (s : Set E) :
    isoperimetricDeficit s =
      if volume s = 0 ∨ volume s = ∞ ∨ TauCeti.perimeter volume ⊤ s = ∞ then 0
      else
        (TauCeti.perimeter volume ⊤ s).toReal /
          ((Module.finrank ℝ E : ℝ) *
            volume.real (Metric.ball (0 : E) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹) *
            (volume.real s) ^ (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ))) - 1 := by
  rfl

/-- Degenerate zero-volume vanishing of `isoperimetricDeficit`. -/
@[simp]
theorem isoperimetricDeficit_of_measure_zero {s : Set E} (hs : volume s = 0) :
    isoperimetricDeficit s = 0 := by
  simp [isoperimetricDeficit, hs]

/-- Degenerate infinite-volume vanishing of `isoperimetricDeficit`. -/
@[simp]
theorem isoperimetricDeficit_of_measure_top {s : Set E} (hs : volume s = ∞) :
    isoperimetricDeficit s = 0 := by
  simp [isoperimetricDeficit, hs]

/-- Degenerate infinite-perimeter vanishing of `isoperimetricDeficit`. -/
@[simp]
theorem isoperimetricDeficit_of_perimeter_top {s : Set E}
    (hs : TauCeti.perimeter volume ⊤ s = ∞) :
    isoperimetricDeficit s = 0 := by
  simp [isoperimetricDeficit, hs]

/-- Nonnegativity of `isoperimetricDeficit s` for every null-measurable set `s ⊆ E` in dimension
`finrank ℝ E ≥ 1`, as a direct consequence of the Euclidean isoperimetric inequality. -/
theorem isoperimetricDeficit_nonneg (hdim : 1 ≤ Module.finrank ℝ E) {s : Set E}
    (hs : NullMeasurableSet s volume) :
    0 ≤ isoperimetricDeficit s := by
  rw [isoperimetricDeficit_def]
  split_ifs with hdeg
  · exact le_rfl
  · push Not at hdeg
    rcases hdeg with ⟨hs0, hsfin, hPfin⟩
    have : Nontrivial E :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (Nat.pos_of_ne_zero (by omega))
    have hd_pos : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hdim
    have hball_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
    have hs_pos : 0 < volume.real s := ENNReal.toReal_pos hs0 hsfin
    have hden_pos : 0 < (Module.finrank ℝ E : ℝ) *
        volume.real (Metric.ball (0 : E) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹) *
        (volume.real s) ^ (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) := by
      positivity
    have hiso := NullMeasurableSet.mul_volume_real_rpow_mul_le_perimeter_toReal hs hsfin hs0 hPfin
    have hexp : 1 - (Module.finrank ℝ E : ℝ)⁻¹ =
        ((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ) := by
      field_simp [hd_pos.ne']
    rw [hexp] at hiso
    rw [sub_nonneg, one_le_div hden_pos]
    exact hiso

/-- Every open ball `Metric.ball c r` (`r > 0`) in dimension `finrank ℝ E ≥ 1` achieves exact
zero isoperimetric deficit `isoperimetricDeficit (Metric.ball c r) = 0`. -/
@[simp]
theorem isoperimetricDeficit_ball (hdim : 1 ≤ Module.finrank ℝ E) (c : E) {r : ℝ} (hr : 0 < r) :
    isoperimetricDeficit (Metric.ball c r) = 0 := by
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (Nat.pos_of_ne_zero (by omega))
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hdim
  have hb0 : volume (Metric.ball c r) ≠ 0 := (measure_ball_pos volume c hr).ne'
  have hbfin : volume (Metric.ball c r) ≠ ∞ := measure_ball_lt_top.ne
  have hPfin : TauCeti.perimeter volume (⊤ : Opens E) (Metric.ball c r) ≠ ∞ :=
    (hasFinitePerimeterOn_ball volume c hr).perimeter_ne_top
  rw [isoperimetricDeficit_def]
  split_ifs with hdeg
  · rfl
  · have hvol_ball : volume.real (Metric.ball c r) =
        r ^ Module.finrank ℝ E * volume.real (Metric.ball (0 : E) 1) := by
      rw [measureReal_def, measureReal_def, volume.addHaar_ball c hr.le,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    have hper_ball : (TauCeti.perimeter volume (⊤ : Opens E) (Metric.ball c r)).toReal =
        (Module.finrank ℝ E : ℝ) * r ^ (Module.finrank ℝ E - 1) *
          volume.real (Metric.ball (0 : E) 1) := by
      rw [TauCeti.perimeter_ball hr, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (pow_nonneg hr.le _), measureReal_def]
    have hunit_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
    have hden_eq : (Module.finrank ℝ E : ℝ) *
        volume.real (Metric.ball (0 : E) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹) *
        (volume.real (Metric.ball c r)) ^
          (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) =
        (Module.finrank ℝ E : ℝ) * r ^ (Module.finrank ℝ E - 1) *
          volume.real (Metric.ball (0 : E) 1) := by
      have hrpow_r : (r ^ Module.finrank ℝ E) ^
          (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) =
          r ^ (Module.finrank ℝ E - 1) := by
        rw [← Real.rpow_natCast r (Module.finrank ℝ E), ← Real.rpow_mul hr.le,
          mul_div_cancel₀ _ hd_pos.ne',
          show (Module.finrank ℝ E : ℝ) - 1 = ((Module.finrank ℝ E - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub hdim, Nat.cast_one],
          Real.rpow_natCast]
      have hu : volume.real (Metric.ball (0 : E) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹) *
          volume.real (Metric.ball (0 : E) 1) ^
            (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) =
          volume.real (Metric.ball (0 : E) 1) := by
        rw [← Real.rpow_add hunit_pos,
          show (Module.finrank ℝ E : ℝ)⁻¹ +
              ((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ) = 1 by
            field_simp [hd_pos.ne']; ring,
          Real.rpow_one]
      rw [hvol_ball, Real.mul_rpow (pow_nonneg hr.le _) hunit_pos.le, hrpow_r]
      calc
        (Module.finrank ℝ E : ℝ) *
            volume.real (Metric.ball (0 : E) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹) *
            (r ^ (Module.finrank ℝ E - 1) *
              volume.real (Metric.ball (0 : E) 1) ^
                (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)))
          = (Module.finrank ℝ E : ℝ) * r ^ (Module.finrank ℝ E - 1) *
              (volume.real (Metric.ball (0 : E) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹) *
                volume.real (Metric.ball (0 : E) 1) ^
                  (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ))) := by ring
        _ = (Module.finrank ℝ E : ℝ) * r ^ (Module.finrank ℝ E - 1) *
              volume.real (Metric.ball (0 : E) 1) := by rw [hu]
    rw [hper_ball, hden_eq, div_self (by positivity), sub_self]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma image_eq_preimage_symm_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (t : Set E) :
    e '' t = e.symm ⁻¹' t := by
  ext y
  simp only [Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (e.symm_apply_apply x).symm ▸ hx,
    fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

private lemma volume_image_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (t : Set E) :
    volume (e '' t) = volume t := by
  rw [image_eq_preimage_symm_linearIsometryEquiv e t]
  exact e.symm.measurePreserving.measure_preimage_emb e.symm.toHomeomorph.measurableEmbedding t

private lemma fraenkelAsymmetry_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (s : Set E) :
    fraenkelAsymmetry volume (e '' s) = fraenkelAsymmetry volume s := by
  have hvol_s : volume (e '' s) = volume s := volume_image_linearIsometryEquiv e s
  have hball1 : volume (Metric.ball (0 : F) 1) = volume (Metric.ball (0 : E) 1) := by
    have himg : e '' Metric.ball (0 : E) 1 = Metric.ball (0 : F) 1 := by
      simp
    rw [← himg]
    exact volume_image_linearIsometryEquiv e (Metric.ball (0 : E) 1)
  have hrad : TauCeti.symmetrizedRadius volume (e '' s) = TauCeti.symmetrizedRadius volume s := by
    have hdim : Module.finrank ℝ F = Module.finrank ℝ E := e.toLinearEquiv.finrank_eq.symm
    rw [TauCeti.symmetrizedRadius_def, TauCeti.symmetrizedRadius_def, hdim, measureReal_def,
      measureReal_def, measureReal_def, measureReal_def, hvol_s, hball1]
  rw [fraenkelAsymmetry_def, fraenkelAsymmetry_def, hvol_s]
  split_ifs with hdeg
  · rfl
  · congr 1
    ext val
    simp only [Set.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨e.symm y, ?_⟩
      congr 1
      · have hball : Metric.ball y (TauCeti.symmetrizedRadius volume (e '' s)) =
            e '' Metric.ball (e.symm y) (TauCeti.symmetrizedRadius volume s) := by
          have hb : e '' Metric.ball (e.symm y) (TauCeti.symmetrizedRadius volume s) =
              Metric.ball (e (e.symm y)) (TauCeti.symmetrizedRadius volume s) :=
            e.toIsometryEquiv.image_ball (e.symm y) (TauCeti.symmetrizedRadius volume s)
          rw [e.apply_symm_apply] at hb
          rw [hrad]
          exact hb.symm
        have hsd : symmDiff (e '' s) (e '' Metric.ball (e.symm y)
            (TauCeti.symmetrizedRadius volume s)) =
            e '' symmDiff s (Metric.ball (e.symm y) (TauCeti.symmetrizedRadius volume s)) := by
          ext z
          simp only [Set.mem_symmDiff, image_eq_preimage_symm_linearIsometryEquiv,
            Set.mem_preimage]
        rw [hball, hsd, measureReal_def, measureReal_def, volume_image_linearIsometryEquiv]
      · rw [measureReal_def, measureReal_def, hvol_s]
    · rintro ⟨x, rfl⟩
      refine ⟨e x, ?_⟩
      congr 1
      · have hball : Metric.ball (e x) (TauCeti.symmetrizedRadius volume (e '' s)) =
            e '' Metric.ball x (TauCeti.symmetrizedRadius volume s) := by
          rw [hrad]
          exact (e.toIsometryEquiv.image_ball x (TauCeti.symmetrizedRadius volume s)).symm
        have hsd : symmDiff (e '' s) (e '' Metric.ball x (TauCeti.symmetrizedRadius volume s)) =
            e '' symmDiff s (Metric.ball x (TauCeti.symmetrizedRadius volume s)) := by
          ext z
          simp only [Set.mem_symmDiff, image_eq_preimage_symm_linearIsometryEquiv,
            Set.mem_preimage]
        rw [hball, hsd, measureReal_def, measureReal_def, volume_image_linearIsometryEquiv]
      · rw [measureReal_def, measureReal_def, hvol_s]

/-- **Coordinate-free Fusco–Maggi–Pratelli Quantitative Isoperimetric Inequality** on any
finite-dimensional real inner product space `E` of dimension `finrank ℝ E ≥ 2`: for every
null-measurable set `s ⊆ E` with finite volume and finite perimeter,
`fraenkelAsymmetry volume s ^ 2 ≤ fmpIsoperimetricConst (finrank ℝ E) * isoperimetricDeficit s`. -/
theorem fraenkelAsymmetry_sq_le_fmpIsoperimetricConst_mul_isoperimetricDeficit
    (hdim : 2 ≤ Module.finrank ℝ E) {s : Set E} (hs : NullMeasurableSet s volume)
    (hfin : volume s ≠ ∞) (hP : TauCeti.perimeter volume (⊤ : Opens E) s ≠ ∞) :
    fraenkelAsymmetry volume s ^ 2 ≤
      fmpIsoperimetricConst (Module.finrank ℝ E) * isoperimetricDeficit s := by
  by_cases hs0 : volume s = 0
  · simp [fraenkelAsymmetry_of_measure_zero hs0, isoperimetricDeficit_of_measure_zero hs0]
  set n := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ E).repr
  have hvol_img : volume (e '' s) = volume s := volume_image_linearIsometryEquiv e s
  have hvol_ball : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      volume (Metric.ball (0 : E) 1) := by
    have himg : e '' Metric.ball (0 : E) 1 = Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simp
    rw [← himg]
    exact volume_image_linearIsometryEquiv e (Metric.ball (0 : E) 1)
  have hper_img : TauCeti.perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (e '' s) =
      TauCeti.perimeter volume (⊤ : Opens E) s :=
    e.perimeter_image e.measurePreserving (mapsTo_univ _ _) (mapsTo_univ _ _)
  have hs_img : NullMeasurableSet (e '' s) volume := by
    rw [image_eq_preimage_symm_linearIsometryEquiv e s]
    exact hs.preimage e.symm.measurePreserving.quasiMeasurePreserving
  have hfmp := (quantitativeIsoperimetricFMP hdim).mul_one_add_sq_div_le_perimeter_toReal
    hs_img (hvol_img ▸ hfin) (hper_img ▸ hP)
  rw [fraenkelAsymmetry_linearIsometryEquiv e s, hper_img] at hfmp
  have hvr_s : volume.real (e '' s) = volume.real s := by
    rw [measureReal_def, measureReal_def, hvol_img]
  have hvr_b : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      volume.real (Metric.ball (0 : E) 1) := by
    rw [measureReal_def, measureReal_def, hvol_ball]
  rw [hvr_s, hvr_b] at hfmp
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (M := E)
      (Nat.pos_of_ne_zero (show Module.finrank ℝ E ≠ 0 by omega))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hunit_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hs_pos : 0 < volume.real s := ENNReal.toReal_pos hs0 hfin
  set D : ℝ := (n : ℝ) * volume.real (Metric.ball (0 : E) 1) ^ ((n : ℝ)⁻¹) *
    (volume.real s) ^ (((n : ℝ) - 1) / (n : ℝ))
  have hD_pos : 0 < D := by positivity
  have hc_pos : 0 < fmpIsoperimetricConst n := fmpIsoperimetricConst_pos hdim
  rw [isoperimetricDeficit_def]
  split_ifs with hdeg
  · exfalso; tauto
  · change fraenkelAsymmetry volume s ^ 2 ≤
      fmpIsoperimetricConst n *
        ((TauCeti.perimeter volume (⊤ : Opens E) s).toReal / D - 1)
    have hdiv : 1 + fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n ≤
        (TauCeti.perimeter volume (⊤ : Opens E) s).toReal / D :=
      (le_div_iff₀' hD_pos).2 hfmp
    have hsub : fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n ≤
        (TauCeti.perimeter volume (⊤ : Opens E) s).toReal / D - 1 := by linarith
    exact (div_le_iff₀' hc_pos).1 hsub

/-- **Maz'ya's Isocapacitary Inequality** in Euclidean space `ℝ^n` (`n ≥ 3`): for every subset
`A ⊆ EuclideanSpace ℝ (Fin n)`, the `((n - 2) / n)`-th power of Lebesgue outer measure is bounded
by the squared critical Gagliardo–Nirenberg–Sobolev constant times the variational `2`-capacity
`PaperLib.eEuclideanCapacity n hn A`. -/
theorem volume_rpow_le_mul_eEuclideanCapacity {n : ℕ} (hn : 3 ≤ n)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    volume A ^ (((n : ℝ) - 2) / (n : ℝ)) ≤
      ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclideanSpace ℝ (Fin n))) 2 : ℝ≥0∞) ^ 2) *
        PaperLib.eEuclideanCapacity n hn A := by
  let C : ℝ≥0∞ :=
    (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclideanSpace ℝ (Fin n))) 2 : ℝ≥0∞) ^ 2
  have hC_ne_top : C ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hbound : ∀ B : Set (EuclideanSpace ℝ (Fin n)),
      ∀ f G, PaperLib.IsCapacityAdmissible n hn f G → B ⊆ interior {x | 1 ≤ f x} →
        volume B ^ (((n : ℝ) - 2) / (n : ℝ)) ≤ C * ∫⁻ x, ‖G x‖ₑ ^ 2 ∂volume := by
    intro B f G hf hB
    have hf_iff := (PaperLib.isCapacityAdmissible_def n hn f G).1 hf
    rcases hf_iff with ⟨_, hf_memLp, _, hG_memLp⟩
    let U := interior {x : EuclideanSpace ℝ (Fin n) | 1 ≤ f x}
    let pstar : ℝ≥0∞ := ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2))
    have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hpstar_pos : 0 < 2 * (n : ℝ) / ((n : ℝ) - 2) := by positivity
    have hpstar_ne0 : pstar ≠ 0 := (ENNReal.ofReal_pos.2 hpstar_pos).ne'
    have hpstar_top : pstar ≠ ∞ := ENNReal.ofReal_ne_top
    have hind_le : eLpNorm (U.indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))) pstar volume ≤
        eLpNorm f pstar volume := by
      refine eLpNorm_mono_ae
        (aestronglyMeasurable_const.indicator isOpen_interior.measurableSet)
        (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ U
      · have h1 : 1 ≤ f x := interior_subset hx
        simp [hx, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans h1), h1]
      · simp [hx]
    have hind_eq : eLpNorm (U.indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))) pstar volume =
        volume U ^ (1 / pstar.toReal) := by
      rw [eLpNorm_indicator_const₀ isOpen_interior.measurableSet.nullMeasurableSet hpstar_ne0
        hpstar_top]
      simp [U]
    have hgns := PaperLib.eLpNorm_le_mul_eLpNorm_of_isCapacityAdmissible hn hf
    have hsq : (volume U ^ (1 / pstar.toReal)) ^ (2 : ℝ) ≤
        C * (eLpNorm G 2 volume) ^ (2 : ℝ) := by
      have h1 : volume U ^ (1 / pstar.toReal) ≤
          (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclideanSpace ℝ (Fin n))) 2 :
            ℝ≥0∞) * eLpNorm G 2 volume := hind_eq ▸ hind_le.trans hgns
      calc
        (volume U ^ (1 / pstar.toReal)) ^ (2 : ℝ)
          ≤ ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclideanSpace ℝ (Fin n))) 2 :
              ℝ≥0∞) * eLpNorm G 2 volume) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow h1 zero_le_two
        _ = C * (eLpNorm G 2 volume) ^ (2 : ℝ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
            simp [C]
    have hexp_u : (volume U ^ (1 / pstar.toReal)) ^ (2 : ℝ) =
        volume U ^ (((n : ℝ) - 2) / (n : ℝ)) := by
      rw [← ENNReal.rpow_mul, ENNReal.toReal_ofReal hpstar_pos.le]
      congr 1
      field_simp [hn2.ne']
    have hG_sq : (eLpNorm G 2 volume) ^ (2 : ℝ) = ∫⁻ x, ‖G x‖ₑ ^ 2 ∂volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hG_memLp.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
      refine lintegral_congr fun x ↦ by norm_cast
    have hBU : volume B ^ (((n : ℝ) - 2) / (n : ℝ)) ≤
        volume U ^ (((n : ℝ) - 2) / (n : ℝ)) :=
      ENNReal.rpow_le_rpow (measure_mono hB) (by positivity)
    exact hBU.trans (hexp_u ▸ hG_sq ▸ hsq)
  have hC0 : C ≠ 0 := by
    intro hzero
    have hcap_lt := PaperLib.eEuclideanCapacity_ball_lt_top n hn
    rw [PaperLib.eEuclideanCapacity_def] at hcap_lt
    obtain ⟨f, hf_lt⟩ := iInf_lt_iff.1 hcap_lt
    obtain ⟨G, hG_lt⟩ := iInf_lt_iff.1 hf_lt
    obtain ⟨hf_adm, hB_lt⟩ := iInf_lt_iff.1 hG_lt
    obtain ⟨hB_sub, _⟩ := iInf_lt_iff.1 hB_lt
    have hb := hbound (Metric.ball 0 1) f G hf_adm hB_sub
    rw [hzero, zero_mul] at hb
    have hn_exp : (0 : ℝ) < ((n : ℝ) - 2) / (n : ℝ) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact div_pos (by linarith) (by linarith)
    have hpos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^
        (((n : ℝ) - 2) / (n : ℝ)) :=
      ENNReal.rpow_pos_of_nonneg (measure_ball_pos volume 0 one_pos) hn_exp.le
    exact hpos.not_ge hb
  rw [mul_comm C (PaperLib.eEuclideanCapacity n hn A),
    ← ENNReal.div_le_iff_le_mul (.inl hC0) (.inl hC_ne_top)]
  refine PaperLib.le_eEuclideanCapacity fun f G hf hA ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (.inl hC0) (.inl hC_ne_top), mul_comm _ C]
  exact hbound A f G hf hA

/-- Every subset `A ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 3`) of strictly positive Lebesgue measure has
strictly positive Euclidean `2`-capacity `0 < PaperLib.eEuclideanCapacity n hn A`. -/
theorem eEuclideanCapacity_pos_of_volume_pos {n : ℕ} (hn : 3 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : 0 < volume A) :
    0 < PaperLib.eEuclideanCapacity n hn A := by
  have hn2 : (0 : ℝ) < ((n : ℝ) - 2) / (n : ℝ) := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos (by linarith) (by linarith)
  have hlhs : 0 < volume A ^ (((n : ℝ) - 2) / (n : ℝ)) :=
    ENNReal.rpow_pos_of_nonneg hA hn2.le
  have hle := volume_rpow_le_mul_eEuclideanCapacity hn A
  by_contra hcap
  push Not at hcap
  rw [nonpos_iff_eq_zero] at hcap
  rw [hcap, mul_zero] at hle
  exact hlhs.not_ge hle

end QuantitativeIsoperimetryAndCapacity

end PaperLib.MeasureTheory

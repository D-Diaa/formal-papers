module

public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure

import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.BoundedVariation.Submodularity
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Weighted Perimeter, Radial Exponential Weights, and Distributional Duality

This module develops core geometric measure theory infrastructure for density-weighted volume and
weighted perimeter on finite-dimensional real inner-product spaces:

1. **Weighted measure, weighted perimeter, and radial exponential weights**
   (`PaperLib.Geometry.MeasureTheory.weightedMeasure`,
   `PaperLib.Geometry.MeasureTheory.weightedPerimeter`,
   `PaperLib.Geometry.MeasureTheory.radialExpWeight`,
   `PaperLib.Geometry.MeasureTheory.radialWeightedMeasure`,
   `PaperLib.Geometry.MeasureTheory.radialWeightedPerimeter`):
   definitional `_def` and `@[simp]` evaluation APIs, congruence up to local null sets and domain
   intersections, domain and weight monotonicity, constant-weight scaling, countable union
   subadditivity for lower semicontinuous weights, ball positivity, bounded finiteness, and radial
   lower bounds.
2. **Even radial `C¹` regularity, distributional supremum, and lower semicontinuity**
   (`PaperLib.Geometry.MeasureTheory.deriv_zero_of_even`,
   `PaperLib.Geometry.MeasureTheory.ContDiff.comp_norm_of_even`,
   `PaperLib.Geometry.MeasureTheory.ContDiff.exp_comp_norm_of_even`,
   `PaperLib.Geometry.MeasureTheory.weightedPerimeter_eq_iSup_div_of_contDiffOn`,
   `PaperLib.Geometry.MeasureTheory.weightedPerimeter_le_liminf`).

## Main declarations

- `PaperLib.Geometry.MeasureTheory.weightedMeasure`,
  `PaperLib.Geometry.MeasureTheory.weightedPerimeter`,
  `PaperLib.Geometry.MeasureTheory.radialExpWeight`,
  `PaperLib.Geometry.MeasureTheory.radialWeightedMeasure`,
  `PaperLib.Geometry.MeasureTheory.radialWeightedPerimeter`
- `PaperLib.Geometry.MeasureTheory.weightedPerimeter_const_eq_mul_perimeter`,
  `PaperLib.Geometry.MeasureTheory.weightedPerimeter_one_eq_perimeter`,
  `PaperLib.Geometry.MeasureTheory.weightedPerimeter_iUnion_le`
- `PaperLib.Geometry.MeasureTheory.deriv_zero_of_even`,
  `PaperLib.Geometry.MeasureTheory.ContDiff.comp_norm_of_even`,
  `PaperLib.Geometry.MeasureTheory.ContDiff.exp_comp_norm_of_even`,
  `PaperLib.Geometry.MeasureTheory.weightedPerimeter_eq_iSup_div_of_contDiffOn`,
  `PaperLib.Geometry.MeasureTheory.weightedPerimeter_le_liminf`

-:
  - `\label{def:wp-basic-weighted}`:
    `PaperLib.Geometry.MeasureTheory.weightedMeasure`,
    `PaperLib.Geometry.MeasureTheory.weightedPerimeter`.
  - `\label{def:wp-basic-radial}`:
    `PaperLib.Geometry.MeasureTheory.radialExpWeight`,
    `PaperLib.Geometry.MeasureTheory.radialWeightedMeasure`,
    `PaperLib.Geometry.MeasureTheory.radialWeightedPerimeter`.
  - `\label{thm:wp-basic-union-subadditivity}`, `\label{lem:wp-basic-even-c1}`,
    `\label{thm:wp-basic-duality}`, `\label{thm:wp-basic-lsc}`:
    `PaperLib.Geometry.MeasureTheory.weightedPerimeter_iUnion_le`,
    `PaperLib.Geometry.MeasureTheory.ContDiff.comp_norm_of_even`,
    `PaperLib.Geometry.MeasureTheory.ContDiff.exp_comp_norm_of_even`,
    `PaperLib.Geometry.MeasureTheory.weightedPerimeter_eq_iSup_div_of_contDiffOn`,
    `PaperLib.Geometry.MeasureTheory.weightedPerimeter_le_liminf`.

## References

- F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, Cambridge, 2012, `doi:10.1017/cbo9781139108133`.
- D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer, Cham, 2013, `doi:10.1007/978-3-319-00227-9`.
- M. Ledoux, *The Concentration of Measure Phenomenon*, Mathematical Surveys and Monographs
  **89**, American Mathematical Society, Providence, RI, 2005, `doi:10.1090/surv/089`.
- G. R. Chambers, *Proof of the Log-Convex Density Conjecture*, J. Eur. Math. Soc. (JEMS) **21**
  (2019), 2301–2332, `doi:10.4171/jems/885`.
-/

public section

noncomputable section

open Set Filter Metric Module MeasureTheory TopologicalSpace TestFunction
open scoped ENNReal NNReal Topology RealInnerProductSpace Distributions symmDiff Convolution

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

/-! ### 1. Weighted Measure, Weighted Perimeter, and Radial Exponential Weights -/

section BasicDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Lebesgue measure on `E` weighted by a nonnegative extended-real density `ρ`. -/
@[expose] def weightedMeasure (ρ : E → ℝ≥0∞) : Measure E :=
  (volume : Measure E).withDensity ρ

/-- Unfolding lemma for `PaperLib.Geometry.MeasureTheory.weightedMeasure`. -/
theorem weightedMeasure_def (ρ : E → ℝ≥0∞) :
    weightedMeasure ρ = (volume : Measure E).withDensity ρ := rfl

/-- Evaluation of `PaperLib.Geometry.MeasureTheory.weightedMeasure` on a measurable set. -/
@[simp] theorem weightedMeasure_apply (ρ : E → ℝ≥0∞) {s : Set E} (hs : MeasurableSet s) :
    weightedMeasure ρ s = ∫⁻ x in s, ρ x :=
  withDensity_apply ρ hs

/-- The `ρ`-weighted perimeter of `s` in `Ω`, equal to the `(n - 1)`-dimensional Hausdorff integral
of `ρ` over `TauCeti.reducedBoundary volume Ω s` when `s` has locally finite perimeter in `Ω` and
`⊤` otherwise. -/
@[expose] def weightedPerimeter (ρ : E → ℝ≥0∞) (Ω : Opens E) (s : Set E) : ℝ≥0∞ := by
  classical
  exact if HasLocallyFinitePerimeterOn volume Ω s then
    ∫⁻ x in reducedBoundary volume Ω s, ρ x ∂μHE[finrank ℝ E - 1]
  else ⊤

/-- Unfolding lemma for `PaperLib.Geometry.MeasureTheory.weightedPerimeter`. -/
theorem weightedPerimeter_def (ρ : E → ℝ≥0∞) (Ω : Opens E) (s : Set E) :
    weightedPerimeter ρ Ω s = by
      classical
      exact if HasLocallyFinitePerimeterOn volume Ω s then
        ∫⁻ x in reducedBoundary volume Ω s, ρ x ∂μHE[finrank ℝ E - 1]
      else ⊤ := rfl

/-- Value of `PaperLib.Geometry.MeasureTheory.weightedPerimeter` for sets of locally finite
perimeter in `Ω`. -/
theorem weightedPerimeter_of_hasLocallyFinitePerimeterOn {ρ : E → ℝ≥0∞} {Ω : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume Ω s) :
    weightedPerimeter ρ Ω s =
      ∫⁻ x in reducedBoundary volume Ω s, ρ x ∂μHE[finrank ℝ E - 1] := by
  classical
  rw [weightedPerimeter_def, ite_eq_left_iff.mpr fun h ↦ (h hs).elim]

/-- Value of `PaperLib.Geometry.MeasureTheory.weightedPerimeter` when `s` fails to have locally
finite perimeter in `Ω`. -/
theorem weightedPerimeter_of_not_hasLocallyFinitePerimeterOn {ρ : E → ℝ≥0∞} {Ω : Opens E}
    {s : Set E} (hs : ¬ HasLocallyFinitePerimeterOn volume Ω s) :
    weightedPerimeter ρ Ω s = ⊤ := by
  classical
  rw [weightedPerimeter_def, ite_eq_right_iff.mpr fun h ↦ (hs h).elim]

private lemma reducedBoundary_empty_eq (Ω : Opens E) :
    reducedBoundary (volume : Measure E) Ω (∅ : Set E) = ∅ := by
  ext x; simp only [mem_empty_iff_false, iff_false]
  exact fun hx ↦ perimeter_ball_ne_zero hx one_pos (by simp)

/-- The empty set has zero weighted perimeter. -/
@[simp] theorem weightedPerimeter_empty (ρ : E → ℝ≥0∞) (Ω : Opens E) :
    weightedPerimeter ρ Ω ∅ = 0 := by
  rw [weightedPerimeter_of_hasLocallyFinitePerimeterOn HasLocallyFinitePerimeterOn.empty,
    reducedBoundary_empty_eq, Measure.restrict_empty, lintegral_zero_measure]

/-- Complements have identical weighted perimeter. -/
@[simp] theorem weightedPerimeter_compl (ρ : E → ℝ≥0∞) (Ω : Opens E) (s : Set E) :
    weightedPerimeter ρ Ω sᶜ = weightedPerimeter ρ Ω s := by
  by_cases hs : HasLocallyFinitePerimeterOn volume Ω s
  · rw [weightedPerimeter_of_hasLocallyFinitePerimeterOn hs.compl,
      weightedPerimeter_of_hasLocallyFinitePerimeterOn hs, reducedBoundary_compl]
  · rw [weightedPerimeter_of_not_hasLocallyFinitePerimeterOn fun hc ↦ hs (by simpa using hc.compl),
      weightedPerimeter_of_not_hasLocallyFinitePerimeterOn hs]

/-- The whole space has zero weighted perimeter. -/
@[simp] theorem weightedPerimeter_univ (ρ : E → ℝ≥0∞) (Ω : Opens E) :
    weightedPerimeter ρ Ω univ = 0 := by
  rw [← compl_empty, weightedPerimeter_compl, weightedPerimeter_empty]

/-- Modifying `s` on a `volume.restrict Ω`-null set preserves
`PaperLib.Geometry.MeasureTheory.weightedPerimeter`. -/
theorem weightedPerimeter_congr_ae {ρ : E → ℝ≥0∞} {Ω : Opens E} {s t : Set E}
    (hst : s =ᵐ[volume.restrict Ω] t) :
    weightedPerimeter ρ Ω s = weightedPerimeter ρ Ω t := by
  by_cases hs : HasLocallyFinitePerimeterOn volume Ω s
  · rw [weightedPerimeter_of_hasLocallyFinitePerimeterOn hs,
      weightedPerimeter_of_hasLocallyFinitePerimeterOn (hs.congr_ae hst),
      reducedBoundary_congr_ae hst]
  · rw [weightedPerimeter_of_not_hasLocallyFinitePerimeterOn hs,
      weightedPerimeter_of_not_hasLocallyFinitePerimeterOn fun ht ↦ hs (ht.congr_ae hst.symm)]

/-- Intersecting `s` with `Ω` does not change
`PaperLib.Geometry.MeasureTheory.weightedPerimeter`. -/
theorem weightedPerimeter_inter_opens (ρ : E → ℝ≥0∞) (Ω : Opens E) (s : Set E) :
    weightedPerimeter ρ Ω (s ∩ Ω) = weightedPerimeter ρ Ω s :=
  weightedPerimeter_congr_ae <| (ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx ↦
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩

/-- Pointwise monotonicity of `PaperLib.Geometry.MeasureTheory.weightedPerimeter` in the weight
`ρ`. -/
theorem weightedPerimeter_mono_weight {ρ₁ ρ₂ : E → ℝ≥0∞} (hρ : ρ₁ ≤ ρ₂) (Ω : Opens E) (s : Set E) :
    weightedPerimeter ρ₁ Ω s ≤ weightedPerimeter ρ₂ Ω s := by
  by_cases hs : HasLocallyFinitePerimeterOn volume Ω s
  · rw [weightedPerimeter_of_hasLocallyFinitePerimeterOn hs,
      weightedPerimeter_of_hasLocallyFinitePerimeterOn hs]
    exact lintegral_mono hρ
  · simp [weightedPerimeter_of_not_hasLocallyFinitePerimeterOn hs]

/-- Restriction of Hausdorff measure on the reduced boundary to a smaller open domain. -/
theorem restrict_reducedBoundary_mono {Ω' Ω : Opens E} (h : Ω' ≤ Ω) {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume Ω s) :
    μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω' s) =
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)).restrict Ω' := by
  rw [← map_variationMeasure_eq_restrict_reducedBoundary Ω' s,
    ← map_variationMeasure_eq_restrict_reducedBoundary Ω s]
  have hcomp : ((↑) : Ω' → E) = ((↑) : Ω → E) ∘ inclusion (SetLike.coe_subset_coe.2 h) := rfl
  rw [hcomp, ← Measure.map_map measurable_subtype_coe (continuous_inclusion _).measurable,
    map_inclusion_variationMeasure hs.locallyIntegrableOn
      (fun _ ↦ hs.exists_opens_totalVariationOn_ne_top) h]
  set lam := variationMeasure volume Ω (s.indicator 1)
  ext A hA
  rw [Measure.map_apply measurable_subtype_coe hA,
    Measure.restrict_apply' (Ω'.isOpen.measurableSet.preimage measurable_subtype_coe),
    Measure.restrict_apply' Ω'.isOpen.measurableSet,
    Measure.map_apply measurable_subtype_coe (hA.inter Ω'.isOpen.measurableSet)]
  congr 1

/-- Domain monotonicity of `PaperLib.Geometry.MeasureTheory.weightedPerimeter`. -/
theorem weightedPerimeter_mono {ρ : E → ℝ≥0∞} {Ω' Ω : Opens E} (h : Ω' ≤ Ω) (s : Set E) :
    weightedPerimeter ρ Ω' s ≤ weightedPerimeter ρ Ω s := by
  by_cases hs : HasLocallyFinitePerimeterOn volume Ω s
  · rw [weightedPerimeter_of_hasLocallyFinitePerimeterOn (hs.mono_opens h),
      weightedPerimeter_of_hasLocallyFinitePerimeterOn hs, restrict_reducedBoundary_mono h hs]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  · simp [weightedPerimeter_of_not_hasLocallyFinitePerimeterOn hs]

private lemma perimeter_eq_top_of_not_hasLocallyFinitePerimeterOn {Ω : Opens E} {s : Set E}
    (hsm : NullMeasurableSet (s ∩ Ω) volume) (hs : ¬ HasLocallyFinitePerimeterOn volume Ω s) :
    perimeter volume Ω s = ⊤ := by
  by_contra hne
  exact hs (HasLocallyFinitePerimeterOn.of_perimeter_ne_top
    ((nullMeasurableSet_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hsm)
    hne)

/-- Constant positive weights scale Euclidean perimeter multiplicatively. -/
theorem weightedPerimeter_const_eq_mul_perimeter {Ω : Opens E} {s : Set E}
    (hsm : NullMeasurableSet (s ∩ Ω) volume) {c : ℝ} (hc : 0 < c) :
    weightedPerimeter (fun _ ↦ ENNReal.ofReal c) Ω s =
      ENNReal.ofReal c * perimeter volume Ω s := by
  by_cases hs : HasLocallyFinitePerimeterOn volume Ω s
  · rw [weightedPerimeter_of_hasLocallyFinitePerimeterOn hs, setLIntegral_const,
      hs.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary]
  · rw [weightedPerimeter_of_not_hasLocallyFinitePerimeterOn hs,
      perimeter_eq_top_of_not_hasLocallyFinitePerimeterOn hsm hs,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']

/-- Unit weight recovers Euclidean perimeter on sets null-measurable in `Ω`. -/
theorem weightedPerimeter_one_eq_perimeter {Ω : Opens E} {s : Set E}
    (hsm : NullMeasurableSet (s ∩ Ω) volume) :
    weightedPerimeter 1 Ω s = perimeter volume Ω s := by
  rw [(show (1 : E → ℝ≥0∞) = fun _ ↦ ENNReal.ofReal 1 by ext; simp),
    weightedPerimeter_const_eq_mul_perimeter hsm one_pos, ENNReal.ofReal_one, one_mul]

private lemma restrict_reducedBoundary_apply_open {Ω : Opens E} {t : Set E}
    (ht : HasLocallyFinitePerimeterOn volume Ω t) {U : Set E} (hU : IsOpen U) :
    (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω t)) U =
      perimeter volume ⟨U ∩ Ω, hU.inter Ω.isOpen⟩ t := by
  let W : Opens E := ⟨U ∩ Ω, hU.inter Ω.isOpen⟩
  have hW : W ≤ Ω := inter_subset_right
  have hsub : reducedBoundary volume Ω t ∩ U = reducedBoundary volume Ω t ∩ W := by
    ext x
    exact ⟨fun ⟨hR, hUx⟩ ↦ ⟨hR, hUx, reducedBoundary_subset hR⟩, fun ⟨hR, hUx, _⟩ ↦ ⟨hR, hUx⟩⟩
  have h1 := congrArg (fun ν : Measure E ↦ ν univ) (restrict_reducedBoundary_mono hW ht)
  simp only [Measure.restrict_apply_univ] at h1
  rw [Measure.restrict_apply hU.measurableSet, inter_comm, hsub, inter_comm,
    ← Measure.restrict_apply W.isOpen.measurableSet, ← h1,
    (ht.mono_opens hW).perimeter_eq_euclideanHausdorffMeasure_reducedBoundary]

/-- Finite unions preserve `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn`. -/
theorem HasLocallyFinitePerimeterOn.union {Ω : Opens E} {s₁ s₂ : Set E}
    (hs₁ : HasLocallyFinitePerimeterOn volume Ω s₁)
    (hs₂ : HasLocallyFinitePerimeterOn volume Ω s₂) :
    HasLocallyFinitePerimeterOn volume Ω (s₁ ∪ s₂) := by
  refine ⟨locallyIntegrableOn_indicator_const
    (hs₁.nullMeasurableSet_restrict.union hs₂.nullMeasurableSet_restrict) 1, fun K hK hKΩ ↦ ?_⟩
  obtain ⟨U₁, hKU₁, hU₁⟩ := hs₁.exists_opens_totalVariationOn_ne_top hK hKΩ
  obtain ⟨U₂, hKU₂, hU₂⟩ := hs₂.exists_opens_totalVariationOn_ne_top hK hKΩ
  let V : Opens E := U₁ ⊓ U₂ ⊓ Ω
  refine ⟨V, subset_inter (subset_inter hKU₁ hKU₂) hKΩ, ?_⟩
  rw [← perimeter_def]
  have hp₁ : perimeter volume V s₁ ≠ ∞ := by
    rw [perimeter_def]
    exact ne_top_of_le_ne_top hU₁ (totalVariationOn_mono (inf_le_left.trans inf_le_left))
  have hp₂ : perimeter volume V s₂ ≠ ∞ := by
    rw [perimeter_def]
    exact ne_top_of_le_ne_top hU₂ (totalVariationOn_mono (inf_le_left.trans inf_le_right))
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hp₁, hp₂⟩)
    (perimeter_union_le (hs₁.mono_opens inf_le_right).nullMeasurableSet_restrict
      (hs₂.mono_opens inf_le_right).nullMeasurableSet_restrict)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma lintegral_ennreal_eq_lintegral_meas_lt (μ : Measure E) {ρ : E → ℝ≥0∞}
    (hρ : Measurable ρ) :
    ∫⁻ x, ρ x ∂μ = ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < ρ x} := by
  have hsup : ρ = fun x ↦ ⨆ k : ℕ, min (ρ x) (k : ℝ≥0∞) := by
    ext x; refine le_antisymm ?_ (iSup_le fun _ ↦ min_le_left _ _)
    rcases eq_or_ne (ρ x) ∞ with hx | hx
    · rw [hx]; refine le_of_forall_lt fun c hc ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_gt c.toReal
      refine lt_of_lt_of_le ?_ (le_iSup (fun k : ℕ ↦ min ∞ (k : ℝ≥0∞)) k)
      rw [min_top_left, ← ENNReal.ofReal_toReal hc.ne, ← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hk)).mpr hk
    · obtain ⟨k, hk⟩ := exists_nat_gt (ρ x).toReal
      exact le_iSup_of_le k (min_eq_left <| (ENNReal.ofReal_toReal hx).symm.trans_le <|
        ENNReal.ofReal_natCast k ▸ ENNReal.ofReal_le_ofReal hk.le).ge
  have hmono_k : Monotone (fun (k : ℕ) x ↦ min (ρ x) (k : ℝ≥0∞)) :=
    fun _ _ hab x ↦ min_le_min_left _ (Nat.cast_le.mpr hab)
  have hstep (k : ℕ) : ∫⁻ x, min (ρ x) (k : ℝ≥0∞) ∂μ =
      ∫⁻ t in Ioi (0 : ℝ), μ {x | t < (min (ρ x) (k : ℝ≥0∞)).toReal} := by
    rw [show (fun x ↦ min (ρ x) (k : ℝ≥0∞)) =
      fun x ↦ ENNReal.ofReal (min (ρ x) (k : ℝ≥0∞)).toReal from funext fun _ ↦
        (ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top k)).ne).symm]
    exact lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (hρ.min measurable_const).ennreal_toReal.aemeasurable
  have hm_set (k : ℕ) {t : ℝ} (ht : 0 < t) :
      {x | t < (min (ρ x) (k : ℝ≥0∞)).toReal} =
        if t < k then {x | ENNReal.ofReal t < ρ x} else ∅ := by
    split_ifs with htk
    · ext x; change t < (min (ρ x) (k : ℝ≥0∞)).toReal ↔ ENNReal.ofReal t < ρ x
      rw [← ENNReal.ofReal_lt_iff_lt_toReal ht.le
        ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top k)).ne, lt_min_iff]
      exact and_iff_left (ENNReal.ofReal_natCast k ▸
        (ENNReal.ofReal_lt_ofReal_iff (ht.trans htk)).mpr htk)
    · ext x; simp only [mem_empty_iff_false, iff_false]
      exact not_lt.mpr <| (ENNReal.toReal_mono (ENNReal.natCast_ne_top k)
        (min_le_right _ _)).trans (by simpa using not_lt.mp htk)
  conv_lhs => rw [hsup]
  rw [lintegral_iSup (fun _ ↦ hρ.min measurable_const) hmono_k]
  simp_rw [hstep]
  rw [← lintegral_iSup
    (fun _ ↦ Antitone.measurable fun _ _ hab ↦ measure_mono fun _ hx ↦ hab.trans_lt hx)
    (fun _ b hab _ ↦ measure_mono fun x hx ↦ lt_of_lt_of_le hx <| ENNReal.toReal_mono
      ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top b)).ne (hmono_k hab x))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ le_antisymm
    (iSup_le fun k ↦ by rw [hm_set k ht]; split_ifs <;> simp) ?_
  obtain ⟨k, hk⟩ := exists_nat_gt t
  exact le_iSup_of_le k (by rw [hm_set k ht, ite_eq_left_iff.mpr fun h ↦ (h hk).elim])

/-- Countable subadditivity of `PaperLib.Geometry.MeasureTheory.weightedPerimeter` for lower
semicontinuous weights. -/
theorem weightedPerimeter_iUnion_le {ρ : E → ℝ≥0∞} (hρ : LowerSemicontinuous ρ) {Ω : Opens E}
    {s : ℕ → Set E} (hs : ∀ i, HasLocallyFinitePerimeterOn volume Ω (s i))
    (hu : HasLocallyFinitePerimeterOn volume Ω (⋃ i, s i)) :
    weightedPerimeter ρ Ω (⋃ i, s i) ≤ ∑' i, weightedPerimeter ρ Ω (s i) := by
  let F : ℕ → Set E := fun N ↦ ⋃ i ∈ Finset.range N, s i
  have hF_perim : ∀ N : ℕ, HasLocallyFinitePerimeterOn volume Ω (F N) := fun N ↦ by
    induction N with
    | zero => simpa [F] using HasLocallyFinitePerimeterOn.empty (μ := volume) (Ω := Ω)
    | succ N ih =>
      exact (show F (N + 1) = F N ∪ s N by ext; simp [F, le_iff_lt_or_eq, or_comm]) ▸
        ih.union (hs N)
  have hopen_fin : ∀ (N : ℕ) {U : Set E}, IsOpen U →
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω (F N))) U ≤
        ∑ i ∈ Finset.range N,
          (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω (s i))) U := fun N ↦ by
    induction N with
    | zero => intro U _; simp [F, reducedBoundary_empty_eq]
    | succ N ih =>
      intro U hU
      rw [show F (N + 1) = F N ∪ s N by ext; simp [F, le_iff_lt_or_eq, or_comm],
        Finset.sum_range_succ, restrict_reducedBoundary_apply_open ((hF_perim N).union (hs N)) hU,
        restrict_reducedBoundary_apply_open (hs N) hU]
      exact (perimeter_union_le
        ((hF_perim N).mono_opens inter_subset_right).nullMeasurableSet_restrict
        ((hs N).mono_opens inter_subset_right).nullMeasurableSet_restrict).trans <|
        restrict_reducedBoundary_apply_open (hF_perim N) hU ▸ add_le_add (ih hU) le_rfl
  have hopen_tsum (U : Set E) (hU : IsOpen U) :
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω (⋃ i, s i))) U ≤
        ∑' i, (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω (s i))) U := by
    let W : Opens E := ⟨U ∩ Ω, hU.inter Ω.isOpen⟩
    have hW : (W : Set E) ⊆ Ω := inter_subset_right
    rw [restrict_reducedBoundary_apply_open hu hU,
      perimeter_congr_of_inter_eq (t := (⋃ i, s i) ∩ Ω)
        (by rw [inter_assoc, inter_eq_right.mpr hW])]
    refine (perimeter_le_liminf (Eventually.of_forall fun N ↦ (hF_perim N).nullMeasurableSet_inter)
      hu.nullMeasurableSet_inter fun K hK _ ↦ ?_).trans
      (liminf_le_of_frequently_le' <| Frequently.of_forall (f := (atTop : Filter ℕ)) fun N ↦ ?_)
    · have hsymm (N : ℕ) : ((F N ∩ (Ω : Set E)) ∆ ((⋃ i, s i) ∩ Ω)) ∩ K =
          (((⋃ i, s i) ∩ Ω) \ (F N ∩ Ω)) ∩ K := by
        congr 1; rw [symmDiff_comm, symmDiff_of_ge
          (inter_subset_inter_left _ (iUnion₂_subset fun i _ ↦ subset_iUnion s i))]
      simp_rw [hsymm]
      have hanti : Antitone (fun N : ℕ ↦ (((⋃ i, s i) ∩ (Ω : Set E)) \ (F N ∩ Ω)) ∩ K) :=
        fun _ _ hmn _ ⟨⟨hxU, hxm⟩, hxK⟩ ↦ ⟨⟨hxU, fun hxn ↦ hxm ⟨let ⟨i, hi⟩ := mem_iUnion.mp hxn.1
          let ⟨him, hxs⟩ := mem_iUnion.mp hi
          mem_biUnion (Finset.mem_range.mpr ((Finset.mem_range.mp him).trans_le hmn)) hxs,
          hxn.2⟩⟩, hxK⟩
      have hempty : (⋂ N : ℕ, (((⋃ i, s i) ∩ (Ω : Set E)) \ (F N ∩ Ω)) ∩ K) = ∅ := by
        ext x; simp only [mem_iInter, mem_inter_iff, Set.mem_sdiff, mem_empty_iff_false, iff_false,
          not_forall]
        by_cases hx : x ∈ (⋃ i, s i) ∩ (Ω : Set E) ∧ x ∈ K
        · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx.1.1
          exact ⟨i + 1, fun h ↦ h.1.2 ⟨mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self i)) hxi,
            hx.1.2⟩⟩
        · exact ⟨0, fun h ↦ hx ⟨h.1.1, h.2⟩⟩
      have htend := tendsto_measure_iInter_atTop (μ := (volume : Measure E))
        (fun N ↦ (hu.nullMeasurableSet_inter.diff (hF_perim N).nullMeasurableSet_inter).inter
          hK.isClosed.measurableSet.nullMeasurableSet) hanti
        ⟨0, ((measure_mono inter_subset_right).trans_lt hK.measure_lt_top).ne⟩
      rwa [hempty, measure_empty] at htend
    · rw [perimeter_congr_of_inter_eq (t := F N) (by rw [inter_assoc, inter_eq_right.mpr hW]),
        ← restrict_reducedBoundary_apply_open (hF_perim N) hU]
      exact (hopen_fin N hU).trans (sum_le_tsum (Finset.range N))
  rw [weightedPerimeter_of_hasLocallyFinitePerimeterOn hu,
    lintegral_ennreal_eq_lintegral_meas_lt _ hρ.measurable]
  simp_rw [show ∀ i, weightedPerimeter ρ Ω (s i) = ∫⁻ t in Ioi (0 : ℝ),
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω (s i))) {x | ENNReal.ofReal t < ρ x}
    from fun i ↦ by rw [weightedPerimeter_of_hasLocallyFinitePerimeterOn (hs i),
      lintegral_ennreal_eq_lintegral_meas_lt _ hρ.measurable]]
  rw [← lintegral_tsum fun i ↦ (Antitone.measurable fun _ _ hab ↦ measure_mono fun _ hx ↦
      (ENNReal.ofReal_le_ofReal hab).trans_lt hx).aemeasurable]
  exact setLIntegral_mono' measurableSet_Ioi fun t _ ↦ hopen_tsum _ (hρ.isOpen_preimage _)

/-- Radial exponential density `x ↦ exp (w ‖x‖)` valued in `ℝ≥0∞`. -/
@[expose] def radialExpWeight (w : ℝ → ℝ) (x : E) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (w ‖x‖))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Unfolding lemma for `PaperLib.Geometry.MeasureTheory.radialExpWeight`. -/
theorem radialExpWeight_def (w : ℝ → ℝ) (x : E) :
    radialExpWeight w x = ENNReal.ofReal (Real.exp (w ‖x‖)) := rfl

/-- Lebesgue measure weighted by `PaperLib.Geometry.MeasureTheory.radialExpWeight w`. -/
@[expose] def radialWeightedMeasure (w : ℝ → ℝ) : Measure E := weightedMeasure (radialExpWeight w)

/-- Unfolding lemma for `PaperLib.Geometry.MeasureTheory.radialWeightedMeasure`. -/
theorem radialWeightedMeasure_def (w : ℝ → ℝ) :
    radialWeightedMeasure (E := E) w = weightedMeasure (radialExpWeight w) := rfl

/-- Perimeter weighted by `PaperLib.Geometry.MeasureTheory.radialExpWeight w`. -/
@[expose] def radialWeightedPerimeter (w : ℝ → ℝ) (Ω : Opens E) (s : Set E) : ℝ≥0∞ :=
  weightedPerimeter (radialExpWeight w) Ω s

/-- Unfolding lemma for `PaperLib.Geometry.MeasureTheory.radialWeightedPerimeter`. -/
theorem radialWeightedPerimeter_def (w : ℝ → ℝ) (Ω : Opens E) (s : Set E) :
    radialWeightedPerimeter (E := E) w Ω s = weightedPerimeter (radialExpWeight w) Ω s := rfl

@[simp] theorem radialWeightedPerimeter_empty (w : ℝ → ℝ) (Ω : Opens E) :
    radialWeightedPerimeter (E := E) w Ω ∅ = 0 := weightedPerimeter_empty _ _

@[simp] theorem radialWeightedPerimeter_univ (w : ℝ → ℝ) (Ω : Opens E) :
    radialWeightedPerimeter (E := E) w Ω univ = 0 := weightedPerimeter_univ _ _

@[simp] theorem radialWeightedPerimeter_compl (w : ℝ → ℝ) (Ω : Opens E) (s : Set E) :
    radialWeightedPerimeter w Ω sᶜ = radialWeightedPerimeter w Ω s :=
  weightedPerimeter_compl _ _ _

/-- Positivity of `PaperLib.Geometry.MeasureTheory.radialWeightedMeasure` on positive-radius balls
for continuous `w`. -/
theorem radialWeightedMeasure_ball_pos {w : ℝ → ℝ} (hw : Continuous w) (c : E)
    {r : ℝ} (hr : 0 < r) : 0 < radialWeightedMeasure w (ball c r) := by
  obtain ⟨m, _, hm⟩ := (isCompact_closedBall c r).exists_isMinOn ⟨c, mem_closedBall_self hr.le⟩
    (hw.comp continuous_norm).continuousOn
  rw [radialWeightedMeasure_def, weightedMeasure_apply _ measurableSet_ball]
  refine (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos (w ‖m‖))).ne'
    (measure_ball_pos volume c hr).ne').trans_le ?_
  rw [← setLIntegral_const (c := ENNReal.ofReal (Real.exp (w ‖m‖)))]
  exact setLIntegral_mono
    (Real.continuous_exp.comp (hw.comp continuous_norm)).measurable.ennreal_ofReal
    fun _ hx ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hm (ball_subset_closedBall hx)))

/-- Bounded sets have finite `PaperLib.Geometry.MeasureTheory.radialWeightedMeasure` when `w` is
continuous. -/
theorem radialWeightedMeasure_lt_top_of_isBounded {w : ℝ → ℝ} (hw : Continuous w) {s : Set E}
    (hs : Bornology.IsBounded s) : radialWeightedMeasure w s < ⊤ := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  refine (measure_mono (hR.trans (closedBall_subset_closedBall (le_max_left R 0)))).trans_lt ?_
  obtain ⟨M, _, hM⟩ := (isCompact_closedBall (0 : E) (max R 0)).exists_isMaxOn
    ⟨0, mem_closedBall_self (le_max_right _ _)⟩ (hw.comp continuous_norm).continuousOn
  rw [radialWeightedMeasure_def, weightedMeasure_apply _ isClosed_closedBall.measurableSet]
  exact (setLIntegral_mono' isClosed_closedBall.measurableSet fun _ hx ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hM hx))).trans_lt
    (setLIntegral_const _ _ ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top)

/-- When `w` is continuous, `PaperLib.Geometry.MeasureTheory.radialWeightedMeasure w` is finite on
compact sets. -/
theorem isFiniteMeasureOnCompacts_radialWeightedMeasure {w : ℝ → ℝ} (hw : Continuous w) :
    IsFiniteMeasureOnCompacts (radialWeightedMeasure (E := E) w) :=
  ⟨fun _ hK ↦ radialWeightedMeasure_lt_top_of_isBounded hw hK.isBounded⟩

/-- Lower bound comparing `PaperLib.Geometry.MeasureTheory.radialWeightedPerimeter` to Euclidean
perimeter when `w 0` is a minimum of `w` on `[0, ∞)`. -/
theorem mul_perimeter_le_radialWeightedPerimeter {w : ℝ → ℝ} {Ω : Opens E} {s : Set E}
    (hsm : NullMeasurableSet (s ∩ Ω) volume) (hw : ∀ t ≥ 0, w 0 ≤ w t) :
    ENNReal.ofReal (Real.exp (w 0)) * perimeter volume Ω s ≤ radialWeightedPerimeter w Ω s := by
  rw [← weightedPerimeter_const_eq_mul_perimeter hsm (Real.exp_pos (w 0)),
    radialWeightedPerimeter_def]
  exact weightedPerimeter_mono_weight
    (fun x ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hw ‖x‖ (norm_nonneg x)))) Ω s

/-- A set with finite `PaperLib.Geometry.MeasureTheory.weightedPerimeter` has locally finite
Euclidean perimeter in `Ω`. -/
theorem hasLocallyFinitePerimeterOn_of_weightedPerimeter_ne_top {ρ : E → ℝ≥0∞} {Ω : Opens E}
    {s : Set E} (hs : weightedPerimeter ρ Ω s ≠ ⊤) :
    HasLocallyFinitePerimeterOn volume Ω s := by
  by_contra h
  exact hs (weightedPerimeter_of_not_hasLocallyFinitePerimeterOn h)

/-- Modifying `s` outside `Ω` preserves `PaperLib.Geometry.MeasureTheory.weightedPerimeter`. -/
theorem weightedPerimeter_congr_of_inter_eq (ρ : E → ℝ≥0∞) {Ω : Opens E} {s t : Set E}
    (hst : s ∩ Ω = t ∩ Ω) : weightedPerimeter ρ Ω s = weightedPerimeter ρ Ω t := by
  rw [← weightedPerimeter_inter_opens ρ Ω s, ← weightedPerimeter_inter_opens ρ Ω t, hst]

/-- Weights agreeing on `Ω` induce identical
`PaperLib.Geometry.MeasureTheory.weightedPerimeter`. -/
theorem weightedPerimeter_congr_weight_of_eqOn {ρ₁ ρ₂ : E → ℝ≥0∞} {Ω : Opens E}
    (hρ : EqOn ρ₁ ρ₂ Ω) (s : Set E) : weightedPerimeter ρ₁ Ω s = weightedPerimeter ρ₂ Ω s := by
  by_cases hs : HasLocallyFinitePerimeterOn volume Ω s
  · rw [weightedPerimeter_of_hasLocallyFinitePerimeterOn hs,
      weightedPerimeter_of_hasLocallyFinitePerimeterOn hs]
    exact setLIntegral_congr_fun measurableSet_reducedBoundary_measurability fun _ hx ↦
      hρ (reducedBoundary_subset hx)
  · simp [weightedPerimeter_of_not_hasLocallyFinitePerimeterOn hs]

/-- Pointwise monotonicity of `PaperLib.Geometry.MeasureTheory.weightedMeasure` in the weight. -/
theorem weightedMeasure_mono_weight {ρ₁ ρ₂ : E → ℝ≥0∞} (hρ : ρ₁ ≤ ρ₂) (s : Set E) :
    weightedMeasure (E := E) ρ₁ s ≤ weightedMeasure ρ₂ s := by
  simp only [weightedMeasure_def]; exact withDensity_mono (Eventually.of_forall hρ) s

/-- Weights agreeing on a measurable set `s` induce identical
`PaperLib.Geometry.MeasureTheory.weightedMeasure` on `s`. -/
theorem weightedMeasure_congr_of_eqOn {ρ₁ ρ₂ : E → ℝ≥0∞} {s : Set E} (hs : MeasurableSet s)
    (hρ : EqOn ρ₁ ρ₂ s) : weightedMeasure (E := E) ρ₁ s = weightedMeasure ρ₂ s := by
  rw [weightedMeasure_apply _ hs, weightedMeasure_apply _ hs]
  exact setLIntegral_congr_fun hs hρ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Strict positivity of `PaperLib.Geometry.MeasureTheory.radialExpWeight`. -/
@[simp] theorem radialExpWeight_pos (w : ℝ → ℝ) (x : E) : 0 < radialExpWeight w x :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Finiteness of `PaperLib.Geometry.MeasureTheory.radialExpWeight`. -/
@[simp] theorem radialExpWeight_ne_top (w : ℝ → ℝ) (x : E) : radialExpWeight w x ≠ ⊤ :=
  ENNReal.ofReal_ne_top

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Measurability of `PaperLib.Geometry.MeasureTheory.radialExpWeight w` when `w` is
measurable. -/
theorem measurable_radialExpWeight {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable (radialExpWeight (E := E) w) :=
  (Real.continuous_exp.measurable.comp (hw.comp continuous_norm.measurable)).ennreal_ofReal

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Continuity of `PaperLib.Geometry.MeasureTheory.radialExpWeight w` when `w` is continuous. -/
theorem continuous_radialExpWeight {w : ℝ → ℝ} (hw : Continuous w) :
    Continuous (radialExpWeight (E := E) w) :=
  ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (hw.comp continuous_norm))

/-- Evaluation of `PaperLib.Geometry.MeasureTheory.radialWeightedMeasure` on a measurable set. -/
@[simp] theorem radialWeightedMeasure_apply (w : ℝ → ℝ) {s : Set E} (hs : MeasurableSet s) :
    radialWeightedMeasure w s = ∫⁻ x in s, radialExpWeight w x :=
  weightedMeasure_apply _ hs

/-- A measurable set has zero `PaperLib.Geometry.MeasureTheory.radialWeightedMeasure` iff it has
zero Lebesgue measure. -/
theorem radialWeightedMeasure_eq_zero_iff {w : ℝ → ℝ} (hw : Measurable w) {s : Set E}
    (hs : MeasurableSet s) : radialWeightedMeasure w s = 0 ↔ volume s = 0 := by
  rw [radialWeightedMeasure_apply w hs, lintegral_eq_zero_iff (measurable_radialExpWeight hw),
    EventuallyEq, ae_iff, Measure.restrict_apply' hs,
    show {a | ¬radialExpWeight w a = (0 : E → ℝ≥0∞) a} ∩ s = s from
      inter_eq_right.mpr fun x _ ↦ (radialExpWeight_pos w x).ne']

/-- Radial exponents agreeing on `‖·‖ '' s` induce equal
`PaperLib.Geometry.MeasureTheory.radialWeightedMeasure` on `s`. -/
theorem radialWeightedMeasure_congr_of_eqOn {w₁ w₂ : ℝ → ℝ} {s : Set E} (hs : MeasurableSet s)
    (hw : ∀ x ∈ s, w₁ ‖x‖ = w₂ ‖x‖) :
    radialWeightedMeasure w₁ s = radialWeightedMeasure w₂ s :=
  weightedMeasure_congr_of_eqOn hs fun x hx ↦ by simp only [radialExpWeight_def, hw x hx]

/-- Monotonicity of `PaperLib.Geometry.MeasureTheory.radialWeightedMeasure` in the exponent `w`. -/
theorem radialWeightedMeasure_mono_weight {w₁ w₂ : ℝ → ℝ} (hw : ∀ t ≥ 0, w₁ t ≤ w₂ t) (s : Set E) :
    radialWeightedMeasure (E := E) w₁ s ≤ radialWeightedMeasure w₂ s :=
  weightedMeasure_mono_weight
    (fun x ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hw ‖x‖ (norm_nonneg x)))) s

/-- Value of `PaperLib.Geometry.MeasureTheory.radialWeightedPerimeter` for sets of locally finite
perimeter in `Ω`. -/
theorem radialWeightedPerimeter_of_hasLocallyFinitePerimeterOn {w : ℝ → ℝ} {Ω : Opens E}
    {s : Set E} (hs : HasLocallyFinitePerimeterOn volume Ω s) :
    radialWeightedPerimeter w Ω s =
      ∫⁻ x in reducedBoundary volume Ω s, radialExpWeight w x ∂μHE[finrank ℝ E - 1] :=
  weightedPerimeter_of_hasLocallyFinitePerimeterOn hs

/-- A set with finite `PaperLib.Geometry.MeasureTheory.radialWeightedPerimeter` has locally finite
perimeter in `Ω`. -/
theorem hasLocallyFinitePerimeterOn_of_radialWeightedPerimeter_ne_top {w : ℝ → ℝ} {Ω : Opens E}
    {s : Set E} (hs : radialWeightedPerimeter w Ω s ≠ ⊤) :
    HasLocallyFinitePerimeterOn volume Ω s :=
  hasLocallyFinitePerimeterOn_of_weightedPerimeter_ne_top hs

/-- Modifying `s` on a `volume.restrict Ω`-null set preserves
`PaperLib.Geometry.MeasureTheory.radialWeightedPerimeter`. -/
theorem radialWeightedPerimeter_congr_ae {w : ℝ → ℝ} {Ω : Opens E} {s t : Set E}
    (hst : s =ᵐ[volume.restrict Ω] t) :
    radialWeightedPerimeter w Ω s = radialWeightedPerimeter w Ω t :=
  weightedPerimeter_congr_ae hst

/-- Domain monotonicity of `PaperLib.Geometry.MeasureTheory.radialWeightedPerimeter`. -/
theorem radialWeightedPerimeter_mono {w : ℝ → ℝ} {Ω' Ω : Opens E} (h : Ω' ≤ Ω) (s : Set E) :
    radialWeightedPerimeter w Ω' s ≤ radialWeightedPerimeter w Ω s :=
  weightedPerimeter_mono h s

/-- Radial exponents agreeing on `Ω` induce equal
`PaperLib.Geometry.MeasureTheory.radialWeightedPerimeter`. -/
theorem radialWeightedPerimeter_congr_weight_of_eqOn {w₁ w₂ : ℝ → ℝ} {Ω : Opens E}
    (hw : ∀ x ∈ Ω, w₁ ‖x‖ = w₂ ‖x‖) (s : Set E) :
    radialWeightedPerimeter w₁ Ω s = radialWeightedPerimeter w₂ Ω s :=
  weightedPerimeter_congr_weight_of_eqOn (fun x hx ↦ by simp only [radialExpWeight_def, hw x hx]) s

/-- Constant exponent `w ≡ c` scales Euclidean perimeter by `exp c`. -/
theorem radialWeightedPerimeter_const_eq_mul_perimeter (c : ℝ) {Ω : Opens E} {s : Set E}
    (hsm : NullMeasurableSet (s ∩ Ω) volume) :
    radialWeightedPerimeter (fun _ ↦ c) Ω s =
      ENNReal.ofReal (Real.exp c) * perimeter volume Ω s :=
  weightedPerimeter_const_eq_mul_perimeter hsm (Real.exp_pos c)

end BasicDefinitions

/-! ### 2. Even Radial `C¹` Regularity, Distributional Supremum, and Lower Semicontinuity -/

section DistributionalCharacterization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An even real function differentiable at `0` has vanishing derivative at `0`. -/
theorem deriv_zero_of_even {w : ℝ → ℝ} (hw : DifferentiableAt ℝ w 0) (heven : Function.Even w) :
    deriv w 0 = 0 := by
  have hd : HasDerivAt w (deriv w 0) (-0) := by simpa only [neg_zero] using hw.hasDerivAt
  have hneg := (hd.comp (0 : ℝ) (hasDerivAt_neg 0)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (heven t).symm)
  simp only [mul_neg, mul_one] at hneg
  linarith [hw.hasDerivAt.unique hneg]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Composition of a `C¹` even function `w : ℝ → ℝ` with `x ↦ ‖x‖` is `C¹` on `E`. -/
theorem ContDiff.comp_norm_of_even {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (heven : Function.Even w) :
    ContDiff ℝ 1 (fun x : E ↦ w ‖x‖) := by
  classical
  have hd0 : deriv w 0 = 0 :=
    deriv_zero_of_even (hw.differentiable one_ne_zero).differentiableAt heven
  let G : E → (E →L[ℝ] ℝ) := fun x ↦ if x = 0 then 0 else (deriv w ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x
  have hG0 : G 0 = 0 := by simp [G]
  have hG_ne {x : E} (hx : x ≠ 0) : G x = (deriv w ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x := by simp [G, hx]
  have hfderiv (x : E) : HasFDerivAt (fun y : E ↦ w ‖y‖) (G x) x := by
    by_cases hx : x = 0
    · subst hx; rw [hG0, hasFDerivAt_iff_isLittleO_nhds_zero]
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      have hw0 := hasDerivAt_iff_isLittleO_nhds_zero.mp
        ((hw.differentiable one_ne_zero).differentiableAt (x := 0)).hasDerivAt
      rw [hd0] at hw0
      obtain ⟨δ, hδ, hδw⟩ := Metric.mem_nhds_iff.mp (Asymptotics.isLittleO_iff.mp hw0 hc)
      filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with y hy
      simpa [sub_zero] using hδw (a := ‖y‖) (by simpa [Real.dist_eq, abs_norm] using hy)
    · rw [hG_ne hx]
      exact (((hw.differentiable one_ne_zero).differentiableAt).hasDerivAt.comp_hasFDerivAt x
        (hasFDerivAt_norm_of_ne hx)).congr_fderiv (by ext; simp; ring)
  refine contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hfderiv x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun y : E ↦ w ‖y‖) = G from funext fun x ↦ (hfderiv x).fderiv]
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x = 0
  · subst hx; rw [Metric.continuousAt_iff]; intro ε hε
    have hcont_dw : ContinuousAt (deriv w) 0 := (hw.continuous_deriv le_rfl).continuousAt
    obtain ⟨δ, hδ, hδ_dw⟩ := Metric.continuousAt_iff.mp hcont_dw ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    by_cases hy0 : y = 0
    · simp [G, hy0, hε]
    · rw [hG_ne hy0, hG0, dist_zero_right]
      refine lt_of_le_of_lt ?_
        (by simpa [hd0, Real.dist_eq] using
          hδ_dw (x := ‖y‖) (by simpa [Real.dist_eq, abs_norm] using hy))
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_norm]
      calc |deriv w ‖y‖| * ‖y‖⁻¹ * ‖innerSL ℝ y‖
          ≤ |deriv w ‖y‖| * ‖y‖⁻¹ * ‖y‖ := by
            gcongr; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y)
              fun v ↦ by simpa [mul_comm] using abs_real_inner_le_norm y v
        _ = |deriv w ‖y‖| := by rw [mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0), mul_one]
  · refine ContinuousAt.congr ?_ ((eventually_ne_nhds hx).mono fun y hy ↦ (hG_ne hy).symm)
    exact ((((hw.continuous_deriv le_rfl).continuousAt.comp continuous_norm.continuousAt).mul
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx))).smul
      (innerSL ℝ).continuous.continuousAt)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Composition `x ↦ exp (w ‖x‖)` is `C¹` on `E` whenever `w` is `C¹` and even. -/
theorem ContDiff.exp_comp_norm_of_even {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (heven : Function.Even w) :
    ContDiff ℝ 1 (fun x : E ↦ Real.exp (w ‖x‖)) :=
  Real.contDiff_exp.comp (ContDiff.comp_norm_of_even hw heven)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma contDiff_smul_of_tsupport_subset {ρ : E → ℝ} {Ω : Opens E}
    (hρ : ContDiffOn ℝ 1 ρ Ω) {X : E → E} (hX : ContDiff ℝ 1 X) (hsupp : tsupport X ⊆ Ω) :
    ContDiff ℝ 1 (fun y ↦ ρ y • X y) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : x ∈ (Ω : Set E)
  · exact (hρ.contDiffAt (Ω.isOpen.mem_nhds hx)).smul hX.contDiffAt
  · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq <|
      (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hsupp h)).mono fun _ hy ↦ by
        rw [Pi.zero_apply] at hy; simp [hy]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma contDiff_inv_smul_of_tsupport_subset {ρ : E → ℝ} {Ω : Opens E}
    (hρ : ContDiffOn ℝ 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) {X : E → E} (hX : ContDiff ℝ 1 X)
    (hsupp : tsupport X ⊆ Ω) : ContDiff ℝ 1 (fun y ↦ (ρ y)⁻¹ • X y) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : x ∈ (Ω : Set E)
  · exact ((hρ.contDiffAt (Ω.isOpen.mem_nhds hx)).inv (hρ_pos x hx).ne').smul hX.contDiffAt
  · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq <|
      (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hsupp h)).mono fun _ hy ↦ by
        rw [Pi.zero_apply] at hy; simp [hy]

private lemma approx_unit_ball_testFunction (Ω : Opens E) {U : Set E} (hU : IsOpen U)
    (ν : Measure E) {K : Set E} (hK : IsCompact K) (hKW : K ⊆ (Ω : Set E) ∩ U) (hνK : ν K ≠ ⊤)
    {η : E → E} (hη_meas : AEStronglyMeasurable η (ν.restrict K))
    (hη_le : ∀ᵐ x ∂(ν.restrict K), ‖η x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ ω : 𝓓(Ω, E), tsupport ω ⊆ U ∧ (∀ x, ‖ω x‖ ≤ 1) ∧ ∫ x in K, ‖η x - ω x‖ ∂ν ≤ ε := by
  have : IsFiniteMeasure (ν.restrict K) := isFiniteMeasure_restrict.mpr hνK
  have hη_intK : Integrable η (ν.restrict K) :=
    ⟨hη_meas, .restrict_of_bounded (C := 1) hνK.lt_top hη_le⟩
  obtain ⟨g₀, _, hg₀_err, hg₀_cont, hg₀_int⟩ :=
    Integrable.exists_hasCompactSupport_integral_sub_le hη_intK (ε := ε / 4) (by positivity)
  obtain ⟨ψ, hψ01, hψ1, hψW⟩ := exists_cutoff_tsupport_subset (Ω := Ω) (n := ⊤)
    hK (Ω.isOpen.inter hU) hKW inter_subset_left
  let f : E → E := fun x ↦ ψ x • radialRetraction 1 (g₀ x)
  have hf_cont : Continuous f := ψ.continuous.smul
    (Continuous.radialRetraction continuous_const (fun _ ↦ zero_le_one) hg₀_cont)
  have hf_norm (x : E) : ‖f x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (hψ01 x).1, norm_radialRetraction zero_le_one]
    exact (mul_le_mul (hψ01 x).2 (min_le_right _ _) (by positivity) zero_le_one).trans_eq
      (one_mul 1)
  have hf_intK : IntegrableOn f K ν :=
    ⟨hf_cont.aestronglyMeasurable, .restrict_of_bounded (C := 1) hνK.lt_top (ae_of_all _ hf_norm)⟩
  have hf_err : ∫ x in K, ‖η x - f x‖ ∂ν ≤ ε / 2 := by
    have hpt : ∀ᵐ x ∂(ν.restrict K), ‖η x - f x‖ ≤ 2 * ‖η x - g₀ x‖ := by
      filter_upwards [hη_le, ae_restrict_mem hK.measurableSet] with x hx1 hxK
      calc ‖η x - f x‖ = dist (radialRetraction 1 (η x)) (radialRetraction 1 (g₀ x)) := by
            rw [show f x = radialRetraction 1 (g₀ x) by simp [f, hψ1.self_of_nhdsSet x hxK],
              radialRetraction_of_norm_le hx1, dist_eq_norm]
        _ ≤ (2 : ℝ≥0) * dist (η x) (g₀ x) :=
            (lipschitzWith_radialRetraction zero_le_one).dist_le_mul _ _
        _ = 2 * ‖η x - g₀ x‖ := by simp [dist_eq_norm]
    exact ((integral_mono_ae (hη_intK.sub hf_intK).norm
      ((hη_intK.sub hg₀_int).norm.const_mul 2) hpt).trans_eq (integral_const_mul 2 _)).trans
      (by simpa only [Pi.sub_apply] using
        (mul_le_mul_of_nonneg_left hg₀_err zero_le_two).trans_eq (by ring))
  obtain ⟨δ, hδ, hδW⟩ := ψ.hasCompactSupport.isCompact.exists_cthickening_subset_open
    (Ω.isOpen.inter hU) hψW
  let M_wt : ℝ := (ν K).toReal + 1
  have hM_pos : 0 < M_wt := by positivity
  obtain ⟨η_u, hη_u, hfη⟩ := Metric.uniformContinuous_iff.mp
    (ψ.hasCompactSupport.smul_right.uniformContinuous_of_continuous hf_cont)
    (ε / (2 * M_wt)) (div_pos hε (by positivity))
  let rad := min η_u δ
  have hrad : 0 < rad := lt_min hη_u hδ
  let β : ContDiffBump (0 : E) := ⟨rad / 2, rad, half_pos hrad, half_lt_self hrad⟩
  let g := β.normed Measure.addHaar ⋆[ContinuousLinearMap.lsmul ℝ ℝ, Measure.addHaar] f
  have hgs : tsupport g ⊆ cthickening δ (tsupport ψ) :=
    (closure_mono ((support_convolution_subset _).trans (by
      rw [β.support_normed_eq, ← ball_add_zero]
      exact add_subset_add_left ((subset_tsupport f).trans (tsupport_smul_subset_left _ _))))).trans
      ((closure_thickening_subset_cthickening _ _).trans (cthickening_mono (min_le_right _ _) _))
  let ω : 𝓓(Ω, E) := ⟨g, β.hasCompactSupport_normed.contDiff_convolution_left _ β.contDiff_normed
    hf_cont.locallyIntegrable, ψ.hasCompactSupport.isCompact.cthickening.of_isClosed_subset
    (isClosed_tsupport _) hgs, hgs.trans (hδW.trans inter_subset_left)⟩
  have hω_coe : (ω : E → E) = g := TestFunction.coe_mk
  have hω_norm (x : E) : ‖ω x‖ ≤ 1 := by
    simpa [hω_coe] using norm_convolution_lsmul_le_of_forall_norm_le β.support_normed_eq.subset
      β.nonneg_normed β.integral_normed fun y _ ↦ hf_norm y
  have hω_dist (x : E) : ‖f x - ω x‖ ≤ ε / (2 * M_wt) := by
    rw [norm_sub_rev, ← dist_eq_norm, hω_coe]
    exact β.dist_normed_convolution_le hf_cont.aestronglyMeasurable fun y hy ↦
      (hfη ((mem_ball.mp hy).trans_le (min_le_left _ _))).le
  have hω_intK : IntegrableOn ω K ν :=
    ⟨ω.continuous.aestronglyMeasurable,
      .restrict_of_bounded (C := 1) hνK.lt_top (ae_of_all _ hω_norm)⟩
  refine ⟨ω, (hω_coe ▸ hgs).trans (hδW.trans inter_subset_right), hω_norm, ?_⟩
  calc ∫ x in K, ‖η x - ω x‖ ∂ν
      ≤ (∫ x in K, ‖η x - f x‖ ∂ν) + ∫ x in K, ‖f x - ω x‖ ∂ν :=
          (integral_mono (hη_intK.sub hω_intK).norm
            ((hη_intK.sub hf_intK).norm.add (hf_intK.sub hω_intK).norm) fun x ↦ by
            simpa using norm_sub_le_norm_sub_add_norm_sub (η x) (f x) (ω x)).trans_eq
            (integral_add (hη_intK.sub hf_intK).norm (hf_intK.sub hω_intK).norm)
    _ ≤ ε / 2 + ν.real K * (ε / (2 * M_wt)) := by
          gcongr
          exact (integral_mono (hf_intK.sub hω_intK).norm (integrableOn_const hνK)
            hω_dist).trans_eq (by simp [smul_eq_mul])
    _ ≤ ε / 2 + M_wt * (ε / (2 * M_wt)) := by gcongr; dsimp [M_wt, Measure.real]; linarith
    _ = ε := by field_simp [hM_pos.ne']; ring

/-- **Distributional characterization of weighted perimeter.** For a strictly positive `C¹` weight
`ρ` on `Ω` and a set `s` with `NullMeasurableSet (s ∩ Ω) volume`, the weighted perimeter of `s` in
`Ω` equals the supremum of `∫_s div (ρ • X)` over compactly supported `C¹` vector fields `X` in `Ω`
with `‖X‖ ≤ 1`. -/
theorem weightedPerimeter_eq_iSup_div_of_contDiffOn {ρ : E → ℝ} {Ω : Opens E}
    (hρ : ContDiffOn ℝ 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) {s : Set E}
    (hsm : NullMeasurableSet (s ∩ Ω) volume) :
    weightedPerimeter (fun x ↦ ENNReal.ofReal (ρ x)) Ω s =
      ⨆ (X : E → E) (_ : ContDiff ℝ 1 X) (_ : HasCompactSupport X) (_ : tsupport X ⊆ Ω)
        (_ : ∀ x, ‖X x‖ ≤ 1),
        ENNReal.ofReal
          (∫ x in s, LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ρ y • X y) x : E →ₗ[ℝ] E)) := by
  have hoff_div {X : E → E} (hsupp : tsupport X ⊆ Ω) {x : E} (hx : x ∉ (Ω : Set E)) :
      LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ρ y • X y) x : E →ₗ[ℝ] E) = 0 := by
    have h0 : (fun y ↦ ρ y • X y) =ᶠ[𝓝 x] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hsupp h)).mono fun _ hy ↦ by simp [hy]
    simp [h0.fderiv_eq]
  have hisup_congr :
      (⨆ (X : E → E) (_ : ContDiff ℝ 1 X) (_ : HasCompactSupport X) (_ : tsupport X ⊆ Ω)
        (_ : ∀ x, ‖X x‖ ≤ 1),
        ENNReal.ofReal
          (∫ x in s, LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ρ y • X y) x : E →ₗ[ℝ] E))) =
      ⨆ (X : E → E) (_ : ContDiff ℝ 1 X) (_ : HasCompactSupport X) (_ : tsupport X ⊆ Ω)
        (_ : ∀ x, ‖X x‖ ≤ 1),
        ENNReal.ofReal
          (∫ x in s ∩ Ω, LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ρ y • X y) x : E →ₗ[ℝ] E)) :=
    iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun hsupp ↦
      iSup_congr fun _ ↦ congrArg ENNReal.ofReal <| by
        rw [inter_comm s (Ω : Set E), ← Measure.restrict_restrict Ω.isOpen.measurableSet]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ ↦ hoff_div hsupp)).symm
  by_cases hs : HasLocallyFinitePerimeterOn volume Ω s
  · refine le_antisymm ?_ ?_
    · rw [weightedPerimeter_of_hasLocallyFinitePerimeterOn hs]
      have := Ω.isOpen.locallyCompactSpace
      let KΩ := CompactExhaustion.choice Ω
      let K : ℕ → Set E := fun k ↦ ((↑) : Ω → E) '' KΩ k
      have hK_comp (k : ℕ) : IsCompact (K k) := (KΩ.isCompact k).image continuous_subtype_val
      have hK_sub (k : ℕ) : K k ⊆ Ω := Subtype.coe_image_subset _ _
      have hK_union : (⋃ k : ℕ, K k) = Ω := by
        ext x; refine ⟨by rintro ⟨_, ⟨k, rfl⟩, y, _, rfl⟩; exact y.2, fun hx ↦ ?_⟩
        obtain ⟨k, hk⟩ := mem_iUnion.mp (KΩ.iUnion_eq ▸ mem_univ (⟨x, hx⟩ : Ω))
        exact mem_iUnion.mpr ⟨k, ⟨x, hx⟩, hk, rfl⟩
      have hsup_K : ∫⁻ x in reducedBoundary volume Ω s, ENNReal.ofReal (ρ x) ∂μHE[finrank ℝ E - 1] =
          ⨆ k : ℕ, ∫⁻ x in reducedBoundary volume Ω s ∩ K k,
            ENNReal.ofReal (ρ x) ∂μHE[finrank ℝ E - 1] := by
        have hU_eq : reducedBoundary volume Ω s = ⋃ k, reducedBoundary volume Ω s ∩ K k := by
          rw [← inter_iUnion, hK_union, inter_eq_left.mpr reducedBoundary_subset]
        let ρ₀ : E → ℝ≥0∞ := (Ω : Set E).indicator (fun x ↦ ENNReal.ofReal (ρ x))
        have hρ₀_meas : Measurable ρ₀ := by
          classical
          have hrc : Continuous fun y : Ω ↦ ENNReal.ofReal (ρ y) :=
            ENNReal.continuous_ofReal.comp
              (continuousOn_iff_continuous_domRestrict.mp hρ.continuousOn)
          refine fun A hA ↦ ?_
          have hpre : ρ₀ ⁻¹' A =
              ((↑) : Ω → E) '' ((fun y : Ω ↦ ENNReal.ofReal (ρ y)) ⁻¹' A) ∪
                if (0 : ℝ≥0∞) ∈ A then (Ω : Set E)ᶜ else ∅ := by
            ext x; constructor
            · intro hx
              by_cases hxΩ : x ∈ (Ω : Set E)
              · exact Or.inl ⟨⟨x, hxΩ⟩, by simpa [ρ₀, indicator_of_mem hxΩ] using hx, rfl⟩
              · refine Or.inr ?_
                have h0 : (0 : ℝ≥0∞) ∈ A := by simpa [ρ₀, indicator_of_notMem hxΩ] using hx
                simp [h0, hxΩ]
            · rintro (⟨y, hy, rfl⟩ | h)
              · simpa [ρ₀, indicator_of_mem y.2] using hy
              · by_cases h0 : (0 : ℝ≥0∞) ∈ A
                · simp only [h0, ↓reduceIte, mem_compl_iff, SetLike.mem_coe] at h
                  simpa [ρ₀, indicator_of_notMem h] using h0
                · simp [h0] at h
          rw [hpre]
          refine ((MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).measurableSet_image.mpr
            (hA.preimage hrc.measurable)).union ?_
          by_cases h0 : (0 : ℝ≥0∞) ∈ A
          · simp [h0, Ω.isOpen.measurableSet.compl]
          · simp [h0]
        have hcongr_rb :
            ∫⁻ x in reducedBoundary volume Ω s, ENNReal.ofReal (ρ x) ∂μHE[finrank ℝ E - 1] =
              ∫⁻ x in reducedBoundary volume Ω s, ρ₀ x ∂μHE[finrank ℝ E - 1] :=
          setLIntegral_congr_fun measurableSet_reducedBoundary_measurability fun x hx ↦
            (indicator_of_mem (reducedBoundary_subset hx) (fun y ↦ ENNReal.ofReal (ρ y))).symm
        have hcongr_k (k : ℕ) :
            ∫⁻ x in reducedBoundary volume Ω s ∩ K k, ENNReal.ofReal (ρ x) ∂μHE[finrank ℝ E - 1] =
              ∫⁻ x in reducedBoundary volume Ω s ∩ K k, ρ₀ x ∂μHE[finrank ℝ E - 1] :=
          setLIntegral_congr_fun
            (measurableSet_reducedBoundary_measurability.inter (hK_comp k).isClosed.measurableSet)
            fun x hx ↦ (indicator_of_mem (hK_sub k hx.2) (fun y ↦ ENNReal.ofReal (ρ y))).symm
        rw [hcongr_rb]; simp_rw [hcongr_k]
        rw [← lintegral_indicator measurableSet_reducedBoundary_measurability]
        simp_rw [← lintegral_indicator
          (measurableSet_reducedBoundary_measurability.inter (hK_comp _).isClosed.measurableSet)]
        have hind_eq (x : E) : (reducedBoundary volume Ω s).indicator ρ₀ x =
            ⨆ k : ℕ, (reducedBoundary volume Ω s ∩ K k).indicator ρ₀ x := by
          by_cases hx : x ∈ reducedBoundary volume Ω s
          · obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp (hU_eq ▸ hx)
            refine le_antisymm ?_ (iSup_le fun k ↦ indicator_le_indicator_of_subset
              inter_subset_left (zero_le : 0 ≤ ρ₀) x)
            rw [indicator_of_mem hx]
            exact le_iSup_of_le k₀ (by rw [indicator_of_mem hk₀])
          · simp [hx]
        simp_rw [hind_eq]
        exact lintegral_iSup
          (fun k ↦ hρ₀_meas.indicator (measurableSet_reducedBoundary_measurability.inter
            (hK_comp k).isClosed.measurableSet))
          (fun _ _ hij x ↦ indicator_le_indicator_of_subset
            (inter_subset_inter_right _ (image_mono (KΩ.subset hij))) (zero_le : 0 ≤ ρ₀) x)
      rw [hsup_K]; refine iSup_le fun k ↦ ?_
      set K₀ := K k
      have hK₀_comp : IsCompact K₀ := hK_comp k
      have hK₀_sub : K₀ ⊆ Ω := hK_sub k
      obtain ⟨W₀, hW₀_open, hKW₀, hclW₀_sub, hclW₀_comp⟩ :=
        exists_open_between_and_isCompact_closure hK₀_comp Ω.isOpen hK₀_sub
      by_cases hK₀_ne : K₀.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hK₀_ne
        obtain ⟨zM, _, hzM⟩ := hclW₀_comp.exists_isMaxOn
          ⟨x₀, hKW₀.trans subset_closure hx₀⟩ (hρ.continuousOn.mono hclW₀_sub)
        set Bρ : ℝ := ρ zM
        set μR := μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)
        have hμR_cl : μR (closure W₀) < ∞ := by
          rw [Measure.restrict_apply hclW₀_comp.isClosed.measurableSet, inter_comm]
          exact euclideanHausdorffMeasure_reducedBoundary_inter_lt_top s hclW₀_comp hclW₀_sub
        have hρ_int_cl : IntegrableOn ρ (closure W₀) μR :=
          ⟨(hρ.continuousOn.mono hclW₀_sub).aestronglyMeasurable hclW₀_comp.isClosed.measurableSet,
            .restrict_of_bounded (C := Bρ) hμR_cl
              (ae_restrict_of_forall_mem hclW₀_comp.isClosed.measurableSet fun y hy ↦ by
                rw [Real.norm_eq_abs, abs_of_pos (hρ_pos y (hclW₀_sub hy))]; exact hzM hy)⟩
        have hρ_int_K : IntegrableOn ρ K₀ μR := hρ_int_cl.mono_set (hKW₀.trans subset_closure)
        let ν₀ : Measure E :=
          (μR.restrict (closure W₀)).withDensity (fun y ↦ ENNReal.ofReal (ρ y))
        have hν₀_univ : ν₀ univ ≠ ⊤ := by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          refine ne_top_of_le_ne_top hρ_int_cl.2.ne (lintegral_mono fun y ↦ ?_)
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
        have : IsFiniteMeasure ν₀ := ⟨hν₀_univ.lt_top⟩
        have : ν₀.OuterRegular := inferInstance
        have hlhs_eq : ∫⁻ x in reducedBoundary volume Ω s ∩ K₀,
            ENNReal.ofReal (ρ x) ∂μHE[finrank ℝ E - 1] = ENNReal.ofReal (∫ x in K₀, ρ x ∂μR) := by
          have hmeas_eq : μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s ∩ K₀) =
              μR.restrict K₀ := by
            rw [Measure.restrict_restrict hK₀_comp.isClosed.measurableSet, inter_comm]
          rw [hmeas_eq]
          exact (ofReal_integral_eq_lintegral_ofReal hρ_int_K
            (ae_restrict_of_forall_mem hK₀_comp.isClosed.measurableSet fun y hy ↦
              (hρ_pos y (hK₀_sub hy)).le)).symm
        rw [hlhs_eq]
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have hε2 : (0 : ℝ≥0) < ε / 2 := half_pos hε
        obtain ⟨V₀, hKV₀, hV₀_open, hV₀_lt⟩ := K₀.exists_isOpen_lt_of_lt (ν₀ K₀ + (ε / 2 : ℝ≥0))
          (ENNReal.lt_add_right (measure_ne_top ν₀ K₀) (ENNReal.coe_pos.mpr hε2).ne')
        let V : Set E := V₀ ∩ W₀
        have hV_open : IsOpen V := hV₀_open.inter hW₀_open
        have hKV : K₀ ⊆ V := subset_inter hKV₀ hKW₀
        have hVcl : V ⊆ closure W₀ := inter_subset_right.trans subset_closure
        have hVΩ : V ⊆ Ω := hVcl.trans hclW₀_sub
        have hν_VK_lt : ν₀ (V \ K₀) < (ε / 2 : ℝ≥0) := by
          have hadd : ν₀ V₀ = ν₀ K₀ + ν₀ (V₀ \ K₀) := by
            rw [← measure_union disjoint_sdiff_self_right
              (hV₀_open.measurableSet.diff hK₀_comp.isClosed.measurableSet),
              union_sdiff_self, union_eq_right.mpr hKV₀]
          rw [hadd] at hV₀_lt
          exact (measure_mono (sdiff_le_sdiff_right inter_subset_left)).trans_lt
            ((ENNReal.add_lt_add_iff_left (measure_ne_top ν₀ K₀)).mp hV₀_lt)
        let η : E → E := outerNormalBorel volume Ω s
        have hη_le_all (x : E) : ‖η x‖ ≤ 1 := by
          dsimp only [η]
          by_cases hx : x ∈ reducedBoundary volume Ω s
          · rw [outerNormalBorel_of_mem hx, norm_outerNormal hx]
          · simp [outerNormalBorel_of_notMem hx]
        obtain ⟨ω, hωV, hω1, hω_err⟩ := approx_unit_ball_testFunction Ω hV_open ν₀ hK₀_comp
          (subset_inter hK₀_sub hKV) (measure_ne_top ν₀ K₀)
          measurable_outerNormalBorel.aestronglyMeasurable (ae_of_all _ hη_le_all)
          (ε := ((ε / 2 : ℝ≥0) : ℝ)) (NNReal.coe_pos.mpr hε2)
        have hX_diff : ContDiff ℝ 1 (ω : E → E) := ω.contDiff.of_le (by simp)
        have hGG := hs.integral_trace_fderiv_eq_integral_inner_outerNormal
          (contDiff_smul_of_tsupport_subset hρ hX_diff ω.tsupport_subset)
          ω.hasCompactSupport.smul_left ((tsupport_smul_subset_right _ _).trans ω.tsupport_subset)
        have hint_pair_V : IntegrableOn (fun y ↦ ρ y * ⟪ω y, outerNormal volume Ω s y⟫) V μR := by
          refine (hρ_int_cl.mono_set hVcl).norm.mono' ?_ ?_
          · refine ((hρ.continuousOn.mono hVΩ).aestronglyMeasurable hV_open.measurableSet).mul ?_
            refine ((continuous_inner.measurable.comp (ω.continuous.measurable.prodMk
              (measurable_outerNormalBorel (μ := volume) (Ω := Ω) (s := s)))).aestronglyMeasurable
              ).congr ?_
            rw [Measure.restrict_restrict hV_open.measurableSet]
            exact ae_restrict_of_forall_mem
              (hV_open.measurableSet.inter measurableSet_reducedBoundary_measurability)
              fun y hy ↦ by simp [outerNormalBorel_of_mem hy.2]
          · rw [Measure.restrict_restrict hV_open.measurableSet]
            refine ae_restrict_of_forall_mem
              (hV_open.measurableSet.inter measurableSet_reducedBoundary_measurability)
              fun y hy ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _)
              ((abs_real_inner_le_norm _ _).trans
                (by rw [norm_outerNormal hy.2, mul_one]; exact hω1 y))
        have hGG_split : ∫ y in reducedBoundary volume Ω s,
            ⟪ρ y • (ω y : E), outerNormal volume Ω s y⟫ ∂μHE[finrank ℝ E - 1] =
            (∫ y in K₀, ρ y * ⟪ω y, outerNormal volume Ω s y⟫ ∂μR) +
            ∫ y in V \ K₀, ρ y * ⟪ω y, outerNormal volume Ω s y⟫ ∂μR := by
          have hoff (y : E) (hy : y ∉ V) : ⟪ρ y • (ω y : E), outerNormal volume Ω s y⟫ = 0 := by
            simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hωV h)]
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
            setIntegral_congr_fun hV_open.measurableSet fun y _ ↦ real_inner_smul_left _ _ _,
            ← setIntegral_union disjoint_sdiff_self_right
              (hV_open.measurableSet.diff hK₀_comp.isClosed.measurableSet)
              (hint_pair_V.mono_set hKV) (hint_pair_V.mono_set sdiff_subset),
            union_sdiff_self, union_eq_right.mpr hKV]
        have hdiff_K : ∫ y in K₀, ρ y ∂μR -
            ∫ y in K₀, ρ y * ⟪ω y, outerNormal volume Ω s y⟫ ∂μR ≤ ((ε / 2 : ℝ≥0) : ℝ) := by
          rw [← integral_sub hρ_int_K (hint_pair_V.mono_set hKV)]
          have hρ_ae_meas : AEMeasurable (fun y ↦ ENNReal.ofReal (ρ y))
              (μR.restrict (closure W₀)) :=
            ((hρ.continuousOn.mono hclW₀_sub).aestronglyMeasurable
              hclW₀_comp.isClosed.measurableSet).aemeasurable.ennreal_ofReal
          have hK₀_eq : (μR.restrict (closure W₀)).restrict K₀ = μR.restrict K₀ := by
            rw [Measure.restrict_restrict hK₀_comp.isClosed.measurableSet,
              inter_eq_left.mpr (hKW₀.trans subset_closure)]
          have hw_eq : ∫ y in K₀, ‖η y - ω y‖ ∂ν₀ = ∫ y in K₀, ρ y * ‖η y - ω y‖ ∂μR := by
            dsimp only [ν₀]
            rw [restrict_withDensity hK₀_comp.isClosed.measurableSet, hK₀_eq,
              integral_withDensity_eq_integral_toReal_smul₀
                (hρ_ae_meas.mono_measure (hK₀_eq ▸ Measure.restrict_le_self))
                (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
            refine setIntegral_congr_fun hK₀_comp.isClosed.measurableSet fun y hy ↦ ?_
            rw [ENNReal.toReal_ofReal (hρ_pos y (hK₀_sub hy)).le, smul_eq_mul]
          have hint_rhs : IntegrableOn (fun y ↦ ρ y * ‖η y - ω y‖) K₀ μR := by
            refine (hρ_int_K.const_mul 2).mono' ?_ ?_
            · exact hρ_int_K.aestronglyMeasurable.mul
                (measurable_outerNormalBorel.sub ω.continuous.measurable).norm.aestronglyMeasurable
            · refine ae_restrict_of_forall_mem hK₀_comp.isClosed.measurableSet fun y hy ↦ ?_
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hρ_pos y (hK₀_sub hy)), abs_norm,
                mul_comm 2]
              exact mul_le_mul_of_nonneg_left
                ((norm_sub_le _ _).trans (by linarith [hη_le_all y, hω1 y]))
                (hρ_pos y (hK₀_sub hy)).le
          refine (integral_mono_ae (hρ_int_K.sub (hint_pair_V.mono_set hKV)) hint_rhs ?_).trans
            (hw_eq.symm.trans_le hω_err)
          rw [Measure.restrict_restrict hK₀_comp.isClosed.measurableSet]
          refine ae_restrict_of_forall_mem
            (hK₀_comp.isClosed.measurableSet.inter measurableSet_reducedBoundary_measurability)
            fun y hy ↦ ?_
          have h1 : 1 - ⟪(ω y : E), outerNormal volume Ω s y⟫ ≤ ‖η y - ω y‖ := by
            dsimp only [η]; rw [outerNormalBorel_of_mem hy.2]
            have heq : 1 - ⟪(ω y : E), outerNormal volume Ω s y⟫ =
                ⟪outerNormal volume Ω s y - ω y, outerNormal volume Ω s y⟫ := by
              rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_outerNormal hy.2, one_pow]
            rw [heq]
            exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
              (by rw [norm_outerNormal hy.2, mul_one]))
          calc ρ y - ρ y * ⟪ω y, outerNormal volume Ω s y⟫
              = ρ y * (1 - ⟪ω y, outerNormal volume Ω s y⟫) := by ring
            _ ≤ ρ y * ‖η y - ω y‖ := mul_le_mul_of_nonneg_left h1 (hρ_pos y (hK₀_sub hy.1)).le
        have htail_le : |∫ y in V \ K₀, ρ y * ⟪ω y, outerNormal volume Ω s y⟫ ∂μR| ≤
            ((ε / 2 : ℝ≥0) : ℝ) := by
          have hmeas_VK : MeasurableSet (V \ K₀) :=
            hV_open.measurableSet.diff hK₀_comp.isClosed.measurableSet
          have hν_eq : ν₀ (V \ K₀) = ∫⁻ a in V \ K₀, ENNReal.ofReal (ρ a) ∂μR := by
            dsimp only [ν₀]
            rw [withDensity_apply _ hmeas_VK,
              show (μR.restrict (closure W₀)).restrict (V \ K₀) = μR.restrict (V \ K₀) by
                rw [Measure.restrict_restrict hmeas_VK,
                  inter_eq_left.mpr (sdiff_subset.trans hVcl)]]
          have hen : ‖∫ y in V \ K₀, ρ y * ⟪ω y, outerNormal volume Ω s y⟫ ∂μR‖ₑ ≤
              ν₀ (V \ K₀) := by
            rw [hν_eq]
            refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
            rw [Measure.restrict_restrict hmeas_VK]
            refine setLIntegral_mono'
              (hmeas_VK.inter measurableSet_reducedBoundary_measurability) fun y hy ↦ ?_
            rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hρ_pos y (hVΩ hy.1.1))]
            exact mul_le_of_le_one_right (hρ_pos y (hVΩ hy.1.1)).le
              ((abs_real_inner_le_norm _ _).trans
                (by rw [norm_outerNormal hy.2, mul_one]; exact hω1 y))
          have hlt := hen.trans_lt hν_VK_lt
          rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_coe_nnreal] at hlt
          exact (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)).mp hlt.le
        have hhalf : ((ε / 2 : ℝ≥0) : ℝ) + ((ε / 2 : ℝ≥0) : ℝ) = (ε : ℝ) := by push_cast; ring
        have hmain_real : ∫ x in K₀, ρ x ∂μR ≤
            (∫ x in s, LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ρ y • (ω y : E)) x : E →ₗ[ℝ] E)) +
              (ε : ℝ) := by
          have ht := neg_le_of_abs_le htail_le
          rw [hGG, hGG_split]
          linarith [hdiff_K, ht, hhalf]
        have hsup_le : ENNReal.ofReal
            (∫ x in s, LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ρ y • (ω y : E)) x : E →ₗ[ℝ] E)) ≤
            ⨆ (X : E → E) (_ : ContDiff ℝ 1 X) (_ : HasCompactSupport X) (_ : tsupport X ⊆ Ω)
              (_ : ∀ x, ‖X x‖ ≤ 1),
              ENNReal.ofReal
                (∫ x in s, LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ρ y • X y) x : E →ₗ[ℝ] E)) :=
          le_iSup_of_le (ω : E → E) <| le_iSup_of_le hX_diff <|
            le_iSup_of_le ω.hasCompactSupport <| le_iSup_of_le ω.tsupport_subset <|
            le_iSup_of_le hω1 le_rfl
        have hadd_le : ENNReal.ofReal
            ((∫ x in s, LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ρ y • (ω y : E)) x : E →ₗ[ℝ] E)) +
              (ε : ℝ)) ≤
            ENNReal.ofReal
              (∫ x in s, LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ρ y • (ω y : E)) x : E →ₗ[ℝ] E)) +
              (ε : ℝ≥0∞) := by
          have h1 := ENNReal.ofReal_add_le
            (p := ∫ x in s, LinearMap.trace ℝ E
              (fderiv ℝ (fun y ↦ ρ y • (ω y : E)) x : E →ₗ[ℝ] E))
            (q := (ε : ℝ))
          rwa [ENNReal.ofReal_coe_nnreal] at h1
        exact (ENNReal.ofReal_le_ofReal hmain_real).trans
          (hadd_le.trans (add_le_add_left hsup_le _))
      · rw [not_nonempty_iff_eq_empty.mp hK₀_ne, inter_empty, Measure.restrict_empty,
          lintegral_zero_measure]
        exact bot_le
    · refine iSup_le fun X ↦ iSup_le fun hX ↦ iSup_le fun hcX ↦ iSup_le fun hsuppX ↦
        iSup_le fun hnormX ↦ ?_
      rw [hs.integral_trace_fderiv_eq_integral_inner_outerNormal
        (contDiff_smul_of_tsupport_subset hρ hX hsuppX) hcX.smul_left
        ((tsupport_smul_subset_right _ _).trans hsuppX),
        weightedPerimeter_of_hasLocallyFinitePerimeterOn hs]
      refine (Real.ofReal_le_eNorm _).trans ((eNorm_integral_le_lintegral_eNorm _).trans ?_)
      refine setLIntegral_mono' measurableSet_reducedBoundary_measurability fun y hy ↦ ?_
      rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
      calc ‖⟪ρ y • X y, outerNormal volume Ω s y⟫‖
          ≤ ‖ρ y • X y‖ * ‖outerNormal volume Ω s y‖ := norm_inner_le_norm _ _
        _ = ρ y * ‖X y‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos y (reducedBoundary_subset hy)),
              norm_outerNormal hy, mul_one]
        _ ≤ ρ y := mul_le_of_le_one_right (hρ_pos y (reducedBoundary_subset hy)).le (hnormX y)
  · rw [weightedPerimeter_of_not_hasLocallyFinitePerimeterOn hs, hisup_congr, eq_comm, eq_top_iff]
    by_contra hlt_top; rw [not_le] at hlt_top
    have hres : NullMeasurableSet s (volume.restrict Ω) :=
      (nullMeasurableSet_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hsm
    refine hs ⟨locallyIntegrableOn_indicator_const hres 1, fun K hK hKΩ ↦ ?_⟩
    obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
    let U : Opens E := ⟨thickening δ K, isOpen_thickening⟩
    refine ⟨U, self_subset_thickening hδ K, ?_⟩
    by_cases hK_ne : K.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hK_ne
      obtain ⟨z₀, hz₀_mem, hz₀⟩ := hK.cthickening.exists_isMinOn
        ⟨x₀, self_subset_cthickening K hx₀⟩ (hρ.continuousOn.mono hδΩ)
      have hm_pos : 0 < ρ z₀ := hρ_pos z₀ (hδΩ hz₀_mem)
      have hU_perim : perimeter volume U s = perimeter volume U (s ∩ Ω) :=
        perimeter_congr_of_inter_eq <| by
          change s ∩ thickening δ K = s ∩ Ω ∩ thickening δ K
          rw [inter_assoc, inter_eq_right.mpr ((thickening_subset_cthickening δ K).trans hδΩ)]
      rw [← perimeter_def, hU_perim, perimeter_eq_iSup hsm]
      have hle_sup : ENNReal.ofReal (ρ z₀) *
          (⨆ (φ : 𝓓(U, E)) (_ : ∀ x, ‖φ x‖ ≤ 1),
            ENNReal.ofReal (∫ x in s ∩ Ω, divergenceCLM φ x)) ≤
          ⨆ (X : E → E) (_ : ContDiff ℝ 1 X) (_ : HasCompactSupport X) (_ : tsupport X ⊆ Ω)
            (_ : ∀ x, ‖X x‖ ≤ 1),
            ENNReal.ofReal
              (∫ x in s ∩ Ω,
                LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ρ y • X y) x : E →ₗ[ℝ] E)) := by
        rw [ENNReal.mul_iSup]; refine iSup_le fun φ ↦ ?_
        rw [ENNReal.mul_iSup]; refine iSup_le fun hφ ↦ ?_
        let X : E → E := fun y ↦ (ρ z₀ * (ρ y)⁻¹) • φ y
        have hsuppφ_cl : tsupport (φ : E → E) ⊆ cthickening δ K :=
          φ.tsupport_subset.trans (thickening_subset_cthickening δ K)
        have hsuppφ_Ω : tsupport (φ : E → E) ⊆ Ω := hsuppφ_cl.trans hδΩ
        have hX_diff : ContDiff ℝ 1 X := by
          simpa [X, mul_smul] using (contDiff_inv_smul_of_tsupport_subset hρ hρ_pos
            (φ.contDiff.of_le (by simp)) hsuppφ_Ω).const_smul (ρ z₀)
        have hX_norm (y : E) : ‖X y‖ ≤ 1 := by
          by_cases hy : y ∈ tsupport (φ : E → E)
          · have hy_pos : 0 < ρ y := hρ_pos y (hsuppφ_Ω hy)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hm_pos (inv_pos.mpr hy_pos))]
            exact (mul_le_mul (mul_le_mul_of_nonneg_right (hz₀ (hsuppφ_cl hy))
              (inv_nonneg.mpr hy_pos.le)) (hφ y) (norm_nonneg _) (by positivity)).trans_eq
              (by rw [mul_inv_cancel₀ hy_pos.ne', mul_one])
          · simp [X, image_eq_zero_of_notMem_tsupport hy]
        have hρX_eq : (fun y ↦ ρ y • X y) = fun y ↦ ρ z₀ • (φ y : E) := by
          ext y; by_cases hy : y ∈ tsupport (φ : E → E)
          · simp [X, smul_smul, mul_left_comm (ρ y),
              mul_inv_cancel₀ (hρ_pos y (hsuppφ_Ω hy)).ne']
          · simp [X, image_eq_zero_of_notMem_tsupport hy]
        have hdiv_smul (x : E) :
            LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ρ z₀ • (φ y : E)) x : E →ₗ[ℝ] E) =
              ρ z₀ * divergenceCLM φ x := by
          change LinearMap.trace ℝ E (fderiv ℝ (ρ z₀ • (φ : E → E)) x : E →ₗ[ℝ] E) = _
          rw [fderiv_const_smul ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero x),
            divergenceCLM_apply]; simp
        have hint_eq : ENNReal.ofReal (ρ z₀) * ENNReal.ofReal (∫ x in s ∩ Ω, divergenceCLM φ x) =
            ENNReal.ofReal (∫ x in s ∩ Ω,
              LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ρ y • X y) x : E →ₗ[ℝ] E)) := by
          rw [← ENNReal.ofReal_mul hm_pos.le, hρX_eq]
          simp_rw [hdiv_smul, integral_const_mul]
        rw [hint_eq]
        exact le_iSup_of_le X <| le_iSup_of_le hX_diff <|
          le_iSup_of_le φ.hasCompactSupport.smul_left <|
          le_iSup_of_le ((tsupport_smul_subset_right _ _).trans hsuppφ_Ω) <|
          le_iSup_of_le hX_norm le_rfl
      intro htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hm_pos).ne', top_le_iff] at hle_sup
      exact hlt_top.ne hle_sup
    · have hempty : U = ⊥ := Opens.ext (by simp [U, not_nonempty_iff_eq_empty.mp hK_ne])
      rw [← perimeter_def, hempty, perimeter_congr_of_inter_eq (t := ∅) (by simp), perimeter_empty]
      exact ENNReal.zero_ne_top

/-- **Lower semicontinuity of weighted perimeter** under local convergence in measure on `Ω`. -/
theorem weightedPerimeter_le_liminf {ι : Type*} {l : Filter ι} {ρ : E → ℝ} {Ω : Opens E}
    (hρ : ContDiffOn ℝ 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) {s : ι → Set E} {s₀ : Set E}
    (hs : ∀ᶠ i in l, NullMeasurableSet (s i ∩ Ω) volume)
    (hs₀ : NullMeasurableSet (s₀ ∩ Ω) volume)
    (hconv : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun i ↦ volume (((s i ∩ Ω) ∆ (s₀ ∩ Ω)) ∩ K)) l (𝓝 0)) :
    weightedPerimeter (fun x ↦ ENNReal.ofReal (ρ x)) Ω s₀ ≤
      liminf (fun i ↦ weightedPerimeter (fun x ↦ ENNReal.ofReal (ρ x)) Ω (s i)) l := by
  rcases eq_or_ne l ⊥ with rfl | hl
  · simp
  have : l.NeBot := ⟨hl⟩
  rw [weightedPerimeter_eq_iSup_div_of_contDiffOn hρ hρ_pos hs₀]
  refine iSup_le fun X ↦ iSup_le fun hX ↦ iSup_le fun hcX ↦ iSup_le fun hsuppX ↦
    iSup_le fun hnormX ↦ ?_
  set φ : E → E := fun y ↦ ρ y • X y
  have hφ_diff : ContDiff ℝ 1 φ := contDiff_smul_of_tsupport_subset hρ hX hsuppX
  have hφ_supp : HasCompactSupport φ := hcX.smul_left
  have hφ_tsupp : tsupport φ ⊆ Ω := (tsupport_smul_subset_right _ _).trans hsuppX
  set divφ : E → ℝ := fun x ↦ LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E)
  have hdiv_cont : Continuous divφ := by
    have heq : divφ = fun x ↦ traceCLM ℝ E (fderiv ℝ φ x) := funext fun x ↦ (traceCLM_apply _).symm
    exact heq ▸ (traceCLM ℝ E).continuous.comp (hφ_diff.continuous_fderiv one_ne_zero)
  have hdiv_tsupp : tsupport divφ ⊆ tsupport φ :=
    closure_minimal (fun x hx ↦ of_not_not fun hx_not ↦
      hx (by simp [divφ, (notMem_tsupport_iff_eventuallyEq.mp hx_not).fderiv_eq]))
      (isClosed_tsupport φ)
  have hdiv_supp : HasCompactSupport divφ :=
    hφ_supp.isCompact.of_isClosed_subset (isClosed_tsupport divφ) hdiv_tsupp
  obtain ⟨B, hB⟩ := hdiv_supp.exists_bound_of_continuous hdiv_cont
  set B' : ℝ := max B 0
  have hB'_ge (x : E) : ‖divφ x‖ ≤ B' := (hB x).trans (le_max_left B 0)
  have hint_t {t : Set E} (ht : NullMeasurableSet (t ∩ Ω) volume) :
      ∫ x in t, divφ x = ∫ x, divφ x * (t ∩ Ω).indicator 1 x := by
    have hoff (x : E) (hx : x ∉ (Ω : Set E)) : divφ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφ_tsupp (hdiv_tsupp h))
    have h1 : ∫ x in t, divφ x = ∫ x in (Ω : Set E), divφ x ∂(volume.restrict t) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hoff).symm
    rw [h1, Measure.restrict_restrict Ω.isOpen.measurableSet, inter_comm, ← integral_indicator₀ ht]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ t ∩ Ω <;> simp [hx])
  have hbnd_ind {t : Set E} : ∀ᵐ x : E, ‖(t ∩ Ω).indicator (1 : E → ℝ) x‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun x ↦ by by_cases hx : x ∈ t ∩ Ω <;> simp [hx]
  have htend : Tendsto (fun i ↦ ENNReal.ofReal (∫ x in s i, divφ x)) l
      (𝓝 (ENNReal.ofReal (∫ x in s₀, divφ x))) := by
    refine ENNReal.tendsto_ofReal (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
    have hvol0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (hconv (tsupport divφ) hdiv_supp.isCompact (hdiv_tsupp.trans hφ_tsupp))
    rw [ENNReal.toReal_zero] at hvol0
    have hmul0 : Tendsto (fun i ↦ B' * (volume (((s i ∩ Ω) ∆ (s₀ ∩ Ω)) ∩ tsupport divφ)).toReal)
        l (𝓝 0) := by simpa using tendsto_const_nhds.mul hvol0
    filter_upwards [hs, hmul0.eventually (Iio_mem_nhds hε)] with i hsi hBε
    have hd_nm : NullMeasurableSet (((s i ∩ Ω) ∆ (s₀ ∩ Ω)) ∩ tsupport divφ) volume :=
      (hsi.symmDiff hs₀).inter hdiv_supp.isCompact.isClosed.measurableSet.nullMeasurableSet
    rw [Real.dist_eq, hint_t hsi, hint_t hs₀, ← integral_sub
      ((hdiv_cont.integrable_of_hasCompactSupport hdiv_supp).mul_bdd
        (aestronglyMeasurable_one.indicator₀ hsi) hbnd_ind)
      ((hdiv_cont.integrable_of_hasCompactSupport hdiv_supp).mul_bdd
        (aestronglyMeasurable_one.indicator₀ hs₀) hbnd_ind)]
    refine lt_of_le_of_lt ?_ hBε
    rw [← Real.norm_eq_abs]
    calc ‖∫ x, (divφ x * (s i ∩ Ω).indicator 1 x - divφ x * (s₀ ∩ Ω).indicator 1 x)‖
        ≤ ∫ x, ‖divφ x * (s i ∩ Ω).indicator 1 x - divφ x * (s₀ ∩ Ω).indicator 1 x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, B' * (((s i ∩ Ω) ∆ (s₀ ∩ Ω)) ∩ tsupport divφ).indicator (fun _ ↦ (1 : ℝ)) x := by
          refine integral_mono_ae
            (((hdiv_cont.integrable_of_hasCompactSupport hdiv_supp).mul_bdd
              (aestronglyMeasurable_one.indicator₀ hsi) hbnd_ind).sub
              ((hdiv_cont.integrable_of_hasCompactSupport hdiv_supp).mul_bdd
                (aestronglyMeasurable_one.indicator₀ hs₀) hbnd_ind)).norm
            (((integrableOn_const hdiv_supp.isCompact.measure_lt_top.ne).mono_set
              inter_subset_right).integrable_indicator₀ hd_nm |>.const_mul B')
            (Eventually.of_forall fun x ↦ ?_)
          by_cases hxK : x ∈ tsupport divφ
          · dsimp only
            by_cases h₁ : x ∈ s i ∩ Ω <;> by_cases h₂ : x ∈ s₀ ∩ Ω
            · simp [mem_symmDiff, h₁, h₂]
            · have hmem : x ∈ ((s i ∩ Ω) ∆ (s₀ ∩ Ω)) ∩ tsupport divφ := ⟨Or.inl ⟨h₁, h₂⟩, hxK⟩
              rw [indicator_of_mem h₁, indicator_of_notMem h₂, indicator_of_mem hmem]
              simpa using hB'_ge x
            · have hmem : x ∈ ((s i ∩ Ω) ∆ (s₀ ∩ Ω)) ∩ tsupport divφ := ⟨Or.inr ⟨h₂, h₁⟩, hxK⟩
              rw [indicator_of_notMem h₁, indicator_of_mem h₂, indicator_of_mem hmem]
              simpa using hB'_ge x
            · simp [mem_symmDiff, h₁, h₂]
          · simp [image_eq_zero_of_notMem_tsupport hxK, hxK]
      _ = B' * (volume (((s i ∩ Ω) ∆ (s₀ ∩ Ω)) ∩ tsupport divφ)).toReal := by
          rw [integral_const_mul, integral_indicator₀ hd_nm, setIntegral_const, smul_eq_mul,
            mul_one, measureReal_def]
  rw [← htend.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hs] with i hsi
  rw [weightedPerimeter_eq_iSup_div_of_contDiffOn hρ hρ_pos hsi]
  exact le_iSup_of_le X <| le_iSup_of_le hX <| le_iSup_of_le hcX <|
    le_iSup_of_le hsuppX <| le_iSup_of_le hnormX le_rfl

end DistributionalCharacterization

end PaperLib.Geometry.MeasureTheory

module

public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic
public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.BoundedVariation.HalfSpace
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Generalized Inner Unit Normal and Directional Variation

This module develops the generalized inner unit normal `MeasureTheory.innerNormal`, its Borel
zero-extension `MeasureTheory.innerNormalBorel`, the directional variation functional
`MeasureTheory.directionalVariation`, its Hausdorff reduced-boundary representation, scalar
test-function variational duality, translation invariance and `ContinuousLinearEquiv`
covariance, and strict positivity and coercivity on finite-volume sets of positive volume
and finite perimeter.

## Main declarations

- `MeasureTheory.innerNormal`, `MeasureTheory.innerNormalBorel`, `MeasureTheory.norm_innerNormal`,
  `MeasureTheory.innerNormal_congr_ae`, `MeasureTheory.innerNormal_compl`,
  `MeasureTheory.measurable_innerNormalBorel`,
  `MeasureTheory.integral_trace_fderiv_eq_neg_innerNormal`:
  generalized inner unit normal `ν_s = -ν^{out}_s` and its Borel zero-extension on
  `TauCeti.reducedBoundary`.
- `MeasureTheory.directionalVariation`,
  `MeasureTheory.directionalVariation_indicator_eq_lintegral_reducedBoundary`,
  `MeasureTheory.toReal_directionalVariation_indicator_eq_integral_reducedBoundary`: directional
  variation functional `Φ_u(z; Ω) = ∫ |⟪z, σ_u⟫| d|Du|` and its Hausdorff boundary integral
  representation for sets of locally finite perimeter.
- `MeasureTheory.directionalVariation_eq_iSup`, `MeasureTheory.directionalVariation_add_le`,
  `MeasureTheory.abs_toReal_directionalVariation_sub_le`: scalar test-function variational duality
  and seminorm / Lipschitz bounds.
- `MeasureTheory.perimeter_image_continuousLinearEquiv_lt_top`,
  `MeasureTheory.directionalVariation_indicator_vadd`,
  `MeasureTheory.directionalVariation_indicator_image_continuousLinearEquiv`: translation invariance
  and `ContinuousLinearEquiv` determinant-inverse covariance.
- `MeasureTheory.directionalVariation_indicator_pos`,
  `MeasureTheory.exists_pos_mul_norm_le_toReal_directionalVariation`,
  `MeasureTheory.exists_pos_bounds_toReal_directionalVariation`: strict positivity and two-sided
  coercivity on finite-volume null-measurable sets of positive volume and finite perimeter.
-/

@[expose] public section

noncomputable section

open MeasureTheory TauCeti TopologicalSpace TestFunction Set Filter Metric Module LineDeriv
open PaperLib.Geometry.MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace Distributions
open scoped Pointwise

namespace MeasureTheory

/-! ### 1. Generalized Inner Unit Normal -/

section InnerNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {s t : Set E} {x : E}

/-- The **measure-theoretic (generalized) inner unit normal** `ν^s x` of `s` in `Ω`,
defined as `-TauCeti.outerNormal μ Ω s x`. -/
def innerNormal (μ : Measure E) (Ω : Opens E) (s : Set E) (x : E) : E := -outerNormal μ Ω s x

/-- Unfolding lemma for `MeasureTheory.innerNormal`. -/
theorem innerNormal_def (μ : Measure E) (Ω : Opens E) (s : Set E) (x : E) :
    innerNormal μ Ω s x = -outerNormal μ Ω s x := rfl

/-- Expression for `TauCeti.outerNormal` via `MeasureTheory.innerNormal`. -/
theorem outerNormal_eq_neg_innerNormal (μ : Measure E) (Ω : Opens E) (s : Set E) (x : E) :
    outerNormal μ Ω s x = -innerNormal μ Ω s x := by rw [innerNormal_def, neg_neg]

/-- The inner unit normal has Euclidean norm `1` on `TauCeti.reducedBoundary`. -/
@[simp]
theorem norm_innerNormal (hx : x ∈ reducedBoundary μ Ω s) : ‖innerNormal μ Ω s x‖ = 1 := by
  rw [innerNormal_def, norm_neg, norm_outerNormal hx]

/-- Two sets agreeing a.e. on `Ω` have identical generalized inner normals. -/
theorem innerNormal_congr_ae (h : s =ᵐ[μ.restrict Ω] t) :
    innerNormal μ Ω s = innerNormal μ Ω t := by
  ext y; rw [innerNormal_def, innerNormal_def, outerNormal_congr_ae h]

/-- On `TauCeti.reducedBoundary`, the complement has the negated generalized inner normal. -/
theorem innerNormal_compl [μ.IsAddHaarMeasure] (hx : x ∈ reducedBoundary μ Ω s) :
    innerNormal μ Ω sᶜ x = -innerNormal μ Ω s x := by
  rw [innerNormal_def, innerNormal_def, outerNormal_compl hx]

/-- The generalized inner normal equals `TauCeti.polarDensity` a.e. wrt
`TauCeti.variationMeasure`. -/
theorem ae_innerNormal_eq :
    ∀ᵐ y : Ω ∂variationMeasure μ Ω (s.indicator 1),
      innerNormal μ Ω s y = polarDensity μ Ω (s.indicator 1) y :=
  ae_outerNormal_eq.mono fun _ hy ↦ by rw [innerNormal_def, hy, neg_neg]

/-- **Integration by parts with the generalized inner normal** against `C¹` vector fields. -/
theorem integral_trace_fderiv_mul_indicator_eq_neg_innerNormal
    (hu : LocallyIntegrableOn (s.indicator (1 : E → ℝ)) Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (s.indicator 1) ≠ ∞)
    {φ : E → E} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    ∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) * s.indicator 1 x ∂μ =
      -∫ y, ⟪φ y, innerNormal μ Ω s y⟫ ∂variationMeasure μ Ω (s.indicator 1) := by
  rw [integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal hu hfin hφ hc hs,
    ← integral_neg]
  exact integral_congr_ae (ae_outerNormal_eq.mp (ae_innerNormal_eq.mono fun _ hi ho ↦ by
    simp only [ho, hi, inner_neg_right]))

/-- **De Giorgi–Gauss–Green formula with inner unit normal.** -/
theorem integral_trace_fderiv_eq_neg_innerNormal
    (hs : HasLocallyFinitePerimeterOn volume Ω s) {φ : E → E}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) :
    ∫ x in s, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) =
      -∫ y in reducedBoundary volume Ω s,
        ⟪φ y, innerNormal volume Ω s y⟫ ∂μHE[finrank ℝ E - 1] := by
  rw [hs.integral_trace_fderiv_eq_integral_inner_outerNormal hφ hc hsupp, ← integral_neg]
  exact setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun _ _ ↦ by
    rw [innerNormal_def, inner_neg_right, neg_neg]


/-- Borel measurable modification `(reducedBoundary μ Ω s).indicator (innerNormal μ Ω s)`. -/
def innerNormalBorel (μ : Measure E) (Ω : Opens E) (s : Set E) : E → E :=
  (reducedBoundary μ Ω s).indicator (innerNormal μ Ω s)

/-- Unfolding lemma for `MeasureTheory.innerNormalBorel`. -/
theorem innerNormalBorel_def (μ : Measure E) (Ω : Opens E) (s : Set E) :
    innerNormalBorel μ Ω s = (reducedBoundary μ Ω s).indicator (innerNormal μ Ω s) := rfl

/-- `MeasureTheory.innerNormalBorel` is the negation of `TauCeti.outerNormalBorel`. -/
theorem innerNormalBorel_eq_neg_outerNormalBorel (μ : Measure E) (Ω : Opens E) (s : Set E) :
    innerNormalBorel μ Ω s = -outerNormalBorel μ Ω s := by
  ext y; by_cases hy : y ∈ reducedBoundary μ Ω s
  · rw [innerNormalBorel_def, Pi.neg_apply, outerNormalBorel_of_mem hy, indicator_of_mem hy,
      innerNormal_def]
  · rw [innerNormalBorel_def, Pi.neg_apply, outerNormalBorel_of_notMem hy, indicator_of_notMem hy,
      neg_zero]

@[simp, grind =]
theorem innerNormalBorel_of_mem (hx : x ∈ reducedBoundary μ Ω s) :
    innerNormalBorel μ Ω s x = innerNormal μ Ω s x := indicator_of_mem hx _

@[simp, grind =]
theorem innerNormalBorel_of_notMem (hx : x ∉ reducedBoundary μ Ω s) :
    innerNormalBorel μ Ω s x = 0 := indicator_of_notMem hx _

/-- Borel measurability of `MeasureTheory.innerNormal` restricted to `TauCeti.reducedBoundary`. -/
theorem measurable_restrict_innerNormal :
    Measurable ((reducedBoundary μ Ω s).domRestrict (innerNormal μ Ω s)) := by
  have heq : (reducedBoundary μ Ω s).domRestrict (innerNormal μ Ω s) =
      fun y ↦ -((reducedBoundary μ Ω s).domRestrict (outerNormal μ Ω s) y) := by
    ext y; simp [Set.domRestrict_apply, innerNormal_def]
  rw [heq]; exact measurable_restrict_outerNormal.neg

/-- `MeasureTheory.innerNormalBorel` is Borel measurable on `E`. -/
@[fun_prop]
theorem measurable_innerNormalBorel : Measurable (innerNormalBorel μ Ω s) := by
  rw [innerNormalBorel_eq_neg_outerNormalBorel]; exact measurable_outerNormalBorel.neg

/-- Pointwise norm bound `‖innerNormalBorel μ Ω s y‖ ≤ 1` everywhere on `E`. -/
theorem norm_innerNormalBorel_le_one (μ : Measure E) (Ω : Opens E) (s : Set E) (y : E) :
    ‖innerNormalBorel μ Ω s y‖ ≤ 1 := by
  by_cases hy : y ∈ reducedBoundary μ Ω s
  · rw [innerNormalBorel_of_mem hy, norm_innerNormal hy]
  · rw [innerNormalBorel_of_notMem hy, norm_zero]; exact zero_le_one

/-- `MeasureTheory.innerNormalBorel` agrees `|Dχ_s|`-a.e. on `Ω` with `TauCeti.polarDensity`. -/
theorem ae_innerNormalBorel_eq_polarDensity :
    ∀ᵐ y : Ω ∂variationMeasure μ Ω (s.indicator 1),
      innerNormalBorel μ Ω s y = polarDensity μ Ω (s.indicator 1) y := by
  filter_upwards [ae_mem_reducedBoundary, ae_innerNormal_eq] with y hy hν
  rw [innerNormalBorel_of_mem hy, hν]

/-- `MeasureTheory.innerNormalBorel` has norm `1` a.e. wrt `μHE[n - 1].restrict ∂*s`. -/
theorem ae_norm_innerNormalBorel_eq_one_restrict_reducedBoundary (Ω : Opens E) (s : Set E) :
    ∀ᵐ y ∂(μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)),
      ‖innerNormalBorel volume Ω s y‖ = 1 :=
  (ae_restrict_iff' measurableSet_reducedBoundary_measurability).mpr
    (Eventually.of_forall fun _ hy ↦ by rw [innerNormalBorel_of_mem hy, norm_innerNormal hy])

end InnerNormal

/-! ### 2. Directional Variation Functional -/

section DirectionalVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {u v : E → ℝ} {s t : Set E}

/-- The **directional variation** of `u : E → ℝ` on `Ω` along `z : E`, relative to `μ`:
`Φ_u(z; Ω) = ∫ |⟪z, σ_u x⟫| d|Du|(x)` in `ℝ≥0∞`. -/
def directionalVariation (μ : Measure E) (Ω : Opens E) (u : E → ℝ) (z : E) : ℝ≥0∞ :=
  ∫⁻ x : Ω, ENNReal.ofReal |⟪z, polarDensity μ Ω u x⟫| ∂variationMeasure μ Ω u

/-- Unfolding lemma for `MeasureTheory.directionalVariation`. -/
theorem directionalVariation_def (μ : Measure E) (Ω : Opens E) (u : E → ℝ) (z : E) :
    directionalVariation μ Ω u z =
      ∫⁻ x : Ω, ENNReal.ofReal |⟪z, polarDensity μ Ω u x⟫| ∂variationMeasure μ Ω u := rfl

/-- **Hausdorff boundary representation of directional perimeter.** -/
theorem directionalVariation_indicator_eq_lintegral_reducedBoundary
    (Ω : Opens E) (s : Set E) (z : E) :
    directionalVariation volume Ω (s.indicator 1) z =
      ∫⁻ x in reducedBoundary volume Ω s,
        ENNReal.ofReal |⟪z, innerNormal volume Ω s x⟫| ∂μHE[finrank ℝ E - 1] := by
  rw [directionalVariation_def]
  have h1 : (∫⁻ x : Ω, ENNReal.ofReal |⟪z, polarDensity volume Ω (s.indicator 1) x⟫|
      ∂variationMeasure volume Ω (s.indicator 1)) =
      ∫⁻ x : Ω, ENNReal.ofReal |⟪z, innerNormalBorel volume Ω s x⟫|
        ∂variationMeasure volume Ω (s.indicator 1) :=
    lintegral_congr_ae (ae_innerNormalBorel_eq_polarDensity.mono fun _ hx ↦
      congrArg (fun v ↦ ENNReal.ofReal |⟪z, v⟫|) hx.symm)
  have hm : Measurable (fun y : E ↦ ENNReal.ofReal |⟪z, innerNormalBorel volume Ω s y⟫|) :=
    (((continuous_const (y := z)).inner continuous_id).abs.measurable.comp
      measurable_innerNormalBorel).ennreal_ofReal
  rw [h1, ← lintegral_map hm continuous_subtype_val.measurable,
    map_variationMeasure_eq_restrict_reducedBoundary]
  exact setLIntegral_congr_fun measurableSet_reducedBoundary_measurability fun _ hy ↦
    congrArg (fun v ↦ ENNReal.ofReal |⟪z, v⟫|) (innerNormalBorel_of_mem hy)

/-- Pointwise norm bound: `directionalVariation μ Ω u z ≤ ‖z‖ₑ * totalVariationOn μ Ω u`. -/
theorem directionalVariation_le_norm_mul_totalVariationOn (μ : Measure E) (Ω : Opens E)
    (u : E → ℝ) (z : E) :
    directionalVariation μ Ω u z ≤ ‖z‖ₑ * totalVariationOn μ Ω u := by
  rw [directionalVariation_def]
  by_cases h : LocallyIntegrableOn u Ω μ ∧
      ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞
  · calc ∫⁻ x : Ω, ENNReal.ofReal |⟪z, polarDensity μ Ω u x⟫| ∂variationMeasure μ Ω u
        ≤ ∫⁻ _ : Ω, ‖z‖ₑ ∂variationMeasure μ Ω u :=
          lintegral_mono_ae ((ae_norm_polarDensity_eq_one h.1 h.2).mono fun x hx ↦ by
            rw [← Real.eNorm_eq_ofReal_abs, eNorm_le_iff_norm_le, Real.norm_eq_abs]
            exact (abs_real_inner_le_norm z _).trans_eq (by rw [hx, mul_one]))
      _ = ‖z‖ₑ * totalVariationOn μ Ω u := by rw [lintegral_const, variationMeasure_univ h.1 h.2]
  · rw [variationMeasure_eq_zero_of_not h, lintegral_zero_measure]; exact bot_le

/-- If `totalVariationOn μ Ω u ≠ ∞`, then `directionalVariation μ Ω u z ≠ ∞`. -/
theorem directionalVariation_ne_top_of_totalVariationOn_ne_top
    (h : totalVariationOn μ Ω u ≠ ∞) (z : E) : directionalVariation μ Ω u z ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top eNorm_ne_top h)
    (directionalVariation_le_norm_mul_totalVariationOn μ Ω u z)

/-- **Real-valued boundary integral representation** for finite-perimeter sets. -/
theorem toReal_directionalVariation_indicator_eq_integral_reducedBoundary
    (hP : perimeter volume Ω s ≠ ⊤) (z : E) :
    (directionalVariation volume Ω (s.indicator 1) z).toReal =
      ∫ x in reducedBoundary volume Ω s,
        |⟪z, innerNormal volume Ω s x⟫| ∂μHE[finrank ℝ E - 1] := by
  by_cases hs : HasLocallyFinitePerimeterOn volume Ω s
  · have hμfin : μHE[finrank ℝ E - 1] (reducedBoundary volume Ω s) < ∞ := by
      rw [← hs.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary]; exact hP.lt_top
    have hint : IntegrableOn (fun x : E ↦ |⟪z, innerNormal volume Ω s x⟫|)
        (reducedBoundary volume Ω s) μHE[finrank ℝ E - 1] :=
      (Measure.integrableOn_of_bounded hμfin.ne
        ((((continuous_const (y := z)).inner continuous_id).abs.measurable.comp
          measurable_innerNormalBorel).aestronglyMeasurable) (M := ‖z‖)
        (Eventually.of_forall fun x ↦ by
          change |(|⟪z, innerNormalBorel volume Ω s x⟫|)| ≤ ‖z‖; rw [abs_abs]
          exact (abs_real_inner_le_norm z _).trans (mul_le_of_le_one_right (norm_nonneg z)
            (norm_innerNormalBorel_le_one volume Ω s x)))).congr_fun
        (fun _ hy ↦ congrArg (fun v ↦ |⟪z, v⟫|) (innerNormalBorel_of_mem hy))
        measurableSet_reducedBoundary_measurability
    rw [directionalVariation_indicator_eq_lintegral_reducedBoundary,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_reducedBoundary_measurability
        fun _ _ ↦ abs_nonneg _)]
  · simp [directionalVariation_def, variationMeasure_eq_zero_of_not hs,
      reducedBoundary_eq_empty_of_not hs]

@[simp]
theorem directionalVariation_zero (μ : Measure E) (Ω : Opens E) (z : E) :
    directionalVariation μ Ω 0 z = 0 := by
  rw [directionalVariation_def]
  by_cases h : LocallyIntegrableOn (0 : E → ℝ) Ω μ ∧ ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (0 : E → ℝ) ≠ ∞
  · have h0 : variationMeasure μ Ω 0 = 0 := by
      rw [← Measure.measure_univ_eq_zero, variationMeasure_univ h.1 h.2, totalVariationOn_zero]
    simp [h0]
  · simp [variationMeasure_eq_zero_of_not h]

@[simp]
theorem directionalVariation_dir_zero (μ : Measure E) (Ω : Opens E) (u : E → ℝ) :
    directionalVariation μ Ω u 0 = 0 := by simp [directionalVariation_def]

@[simp]
theorem directionalVariation_neg_dir (μ : Measure E) (Ω : Opens E) (u : E → ℝ) (z : E) :
    directionalVariation μ Ω u (-z) = directionalVariation μ Ω u z := by
  simp [directionalVariation_def]

/-- Positive homogeneity in the direction `z`: `Φ_u(c • z; Ω) = |c| Φ_u(z; Ω)`. -/
theorem directionalVariation_smul_dir (μ : Measure E) (Ω : Opens E) (u : E → ℝ) (c : ℝ) (z : E) :
    directionalVariation μ Ω u (c • z) = ‖c‖ₑ * directionalVariation μ Ω u z := by
  rw [directionalVariation_def, directionalVariation_def]
  have hm : AEMeasurable (fun x : Ω ↦ ENNReal.ofReal |⟪z, polarDensity μ Ω u x⟫|)
      (variationMeasure μ Ω u) :=
    (((continuous_const (y := z)).inner continuous_id).abs.measurable.comp
      measurable_polarDensity).ennreal_ofReal.aemeasurable
  rw [← lintegral_const_mul'' ‖c‖ₑ hm]
  refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_smul_left, abs_mul, ENNReal.ofReal_mul (abs_nonneg c), ← Real.eNorm_eq_ofReal_abs]

/-- Subadditivity in the direction `z`: `Φ_u(z + w; Ω) ≤ Φ_u(z; Ω) + Φ_u(w; Ω)`. -/
theorem directionalVariation_add_dir_le (μ : Measure E) (Ω : Opens E) (u : E → ℝ) (z w : E) :
    directionalVariation μ Ω u (z + w) ≤
      directionalVariation μ Ω u z + directionalVariation μ Ω u w := by
  simp_rw [directionalVariation_def]
  have hm (v : E) : Measurable (fun x : Ω ↦ ENNReal.ofReal |⟪v, polarDensity μ Ω u x⟫|) :=
    (((continuous_const (y := v)).inner continuous_id).abs.measurable.comp
      measurable_polarDensity).ennreal_ofReal
  rw [← lintegral_add_left (hm z)]
  exact lintegral_mono fun x ↦ by
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), inner_add_left]
    exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)

/-- **Lipschitz continuity in the direction argument.** -/
theorem abs_toReal_directionalVariation_sub_le (h : totalVariationOn μ Ω u ≠ ∞) (z w : E) :
    |(directionalVariation μ Ω u z).toReal - (directionalVariation μ Ω u w).toReal| ≤
      (totalVariationOn μ Ω u).toReal * ‖z - w‖ := by
  have hsub (a b : E) : (directionalVariation μ Ω u a).toReal -
      (directionalVariation μ Ω u b).toReal ≤ (directionalVariation μ Ω u (a - b)).toReal := by
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨directionalVariation_ne_top_of_totalVariationOn_ne_top h _,
       directionalVariation_ne_top_of_totalVariationOn_ne_top h _⟩)
      (by simpa [sub_add_cancel] using directionalVariation_add_dir_le μ Ω u (a - b) b)
    rw [ENNReal.toReal_add (directionalVariation_ne_top_of_totalVariationOn_ne_top h _)
      (directionalVariation_ne_top_of_totalVariationOn_ne_top h _)] at hto; linarith
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top h)
    (directionalVariation_le_norm_mul_totalVariationOn μ Ω u (z - w))
  rw [ENNReal.toReal_mul, toReal_eNorm, mul_comm] at h1
  refine (abs_sub_le_iff.mpr ⟨hsub z w, ?_⟩).trans h1
  have hneg : directionalVariation μ Ω u (w - z) = directionalVariation μ Ω u (z - w) := by
    rw [show w - z = -(z - w) by abel, directionalVariation_neg_dir]
  rw [← hneg]; exact hsub w z

/-- **Locality.** The directional variation on `Ω` depends only on `u` a.e. on `Ω`. -/
theorem directionalVariation_congr_ae (h : u =ᵐ[μ.restrict Ω] v) (z : E) :
    directionalVariation μ Ω u z = directionalVariation μ Ω v z := by
  rw [directionalVariation_def, directionalVariation_def, ← variationMeasure_congr_ae h]
  exact lintegral_congr_ae ((polarDensity_congr_ae h).mono fun _ hx ↦
    congrArg (fun w ↦ ENNReal.ofReal |⟪z, w⟫|) hx)

/-- **Locality for set indicators.** -/
theorem directionalVariation_indicator_congr_ae (h : s =ᵐ[μ.restrict Ω] t) (z : E) :
    directionalVariation μ Ω (s.indicator 1) z = directionalVariation μ Ω (t.indicator 1) z :=
  directionalVariation_congr_ae (indicator_ae_eq_of_ae_eq_set h) z

/-- **Absolute homogeneity in the function argument**: `Φ_{c • u}(z; Ω) = |c| Φ_u(z; Ω)`. -/
theorem directionalVariation_smul (μ : Measure E) (Ω : Opens E) (c : ℝ) (u : E → ℝ) (z : E) :
    directionalVariation μ Ω (c • u) z = ‖c‖ₑ * directionalVariation μ Ω u z := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hiff : (LocallyIntegrableOn (c • u) Ω μ ∧ ∀ K, IsCompact K → K ⊆ Ω →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (c • u) ≠ ∞) ↔
      (LocallyIntegrableOn u Ω μ ∧ ∀ K, IsCompact K → K ⊆ Ω →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞) := by
    refine and_congr ⟨fun h ↦ by simpa [smul_smul, hc] using h.smul c⁻¹, fun h ↦ h.smul c⟩ ?_
    simp only [totalVariationOn_smul c, ENNReal.mul_eq_top, ne_eq, eNorm_ne_top,
      eNorm_eq_zero, hc, not_false_eq_true, true_and, false_and, or_false]
  by_cases hu : LocallyIntegrableOn u Ω μ ∧ ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞
  · have hcu := hiff.mpr hu; have := Ω.isOpen.locallyCompactSpace
    have hvm : variationMeasure μ Ω (c • u) = ‖c‖₊ • variationMeasure μ Ω u := by
      refine (eq_variationMeasure hcu.1 hcu.2 (ν := ‖c‖₊ • variationMeasure μ Ω u)
        fun U hU ↦ ?_).symm
      rw [smul_apply, variationMeasure_preimage_coe hu.1 hu.2 hU, totalVariationOn_smul c,
        ENNReal.smul_def, smul_eq_mul, ← eNorm_eq_nnNorm]
    let sgn : ℝ := if 0 < c then 1 else -1
    have hsgn_mul : (‖c‖ : ℝ) * sgn = c := by
      rcases lt_or_gt_of_ne hc with hlt | hgt
      · simp [sgn, hlt.not_gt, Real.norm_of_nonpos hlt.le]
      · simp [sgn, hgt, Real.norm_of_nonneg hgt.le]
    have hae : (fun x : Ω ↦ sgn • polarDensity μ Ω u x) =ᵐ[variationMeasure μ Ω (c • u)]
        polarDensity μ Ω (c • u) := by
      refine ae_eq_polarDensity hcu.1 hcu.2 (by
        rw [hvm, ← locallyIntegrableOn_univ]
        exact ((locallyIntegrable_polarDensity.smul sgn).locallyIntegrableOn
          (s := univ)).smul_measure ENNReal.coe_ne_top) fun φ ↦ ?_
      have hpair : ∫ x, divergenceCLM φ x * (c • u) x ∂μ = c * ∫ x, divergenceCLM φ x * u x ∂μ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [smul_eq_mul]; ring)
      rw [hpair, integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hu.1 hu.2 φ, hvm,
        integral_smul_nnreal_measure]
      simp_rw [inner_smul_right, integral_const_mul, NNReal.smul_def, smul_eq_mul]
      change c * -∫ (x : Ω), ⟪φ x, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u =
        -(‖c‖ * (sgn * ∫ (x : Ω), ⟪φ x, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u))
      conv_lhs => rw [← hsgn_mul]
      ring
    rw [directionalVariation_def, directionalVariation_def, hvm,
      lintegral_smul_measure (R := ℝ≥0) (‖c‖₊), ENNReal.smul_def, smul_eq_mul, ← eNorm_eq_nnNorm]
    congr 1
    refine lintegral_congr_ae (((Measure.ae_smul_measure_iff
      (nnNorm_ne_zero_iff.mpr hc)).mp (hvm ▸ hae)).mono fun x hx ↦ ?_)
    refine congrArg ENNReal.ofReal ?_; rw [← hx, inner_smul_right]
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · simp [sgn, hlt.not_gt]
    · simp [sgn, hgt]
  · rw [directionalVariation_def, directionalVariation_def,
      variationMeasure_eq_zero_of_not hu, variationMeasure_eq_zero_of_not (mt hiff.mp hu),
      lintegral_zero_measure, lintegral_zero_measure, mul_zero]

@[simp]
theorem directionalVariation_neg (μ : Measure E) (Ω : Opens E) (u : E → ℝ) (z : E) :
    directionalVariation μ Ω (-u) z = directionalVariation μ Ω u z := by
  have hneg : (-u : E → ℝ) = (-1 : ℝ) • u := by ext x; simp
  rw [hneg, directionalVariation_smul]; simp only [eNorm_neg, eNorm_one, one_mul]

@[simp]
theorem directionalVariation_indicator_compl (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω : Opens E) (s : Set E) (z : E) :
    directionalVariation μ Ω (sᶜ.indicator 1) z = directionalVariation μ Ω (s.indicator 1) z := by
  have hc : sᶜ.indicator (1 : E → ℝ) = fun x ↦ 1 - s.indicator 1 x := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [directionalVariation_def, directionalVariation_def, hc, variationMeasure_const_sub]
  exact lintegral_congr_ae ((polarDensity_const_sub (μ := μ) (Ω := Ω) (u := s.indicator 1) 1).mono
    fun _ hx ↦ by
      refine congrArg ENNReal.ofReal ?_; rw [hx, Pi.neg_apply, inner_neg_right, abs_neg])

end DirectionalVariation

/-! ### 3. Scalar Test-Function Variational Duality -/

section Duality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {u v : E → ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Rewrites a set integral over `Ω` against `lineDeriv ℝ (φ : E → ℝ) · z` as a full-space
integral with the factors commuted. -/
theorem setIntegral_opens_mul_lineDeriv_eq_integral (u : E → ℝ) (φ : 𝓓(Ω, ℝ)) (z : E) :
    ∫ x in Ω, u x * lineDeriv ℝ (φ : E → ℝ) x z ∂μ =
      ∫ x, lineDeriv ℝ (φ : E → ℝ) x z * u x ∂μ := by
  have hoff : ∀ x ∉ (Ω : Set E), u x * lineDeriv ℝ (φ : E → ℝ) x z = 0 := fun x hx ↦ by
    have h0 : (φ : E → ℝ) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (φ.tsupport_subset h)
    simp [(((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq h0).hasLineDerivAt z).lineDeriv]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hoff]; congr 1 with x; exact mul_comm _ _

private lemma lintegral_set_le_iSup_ofReal_integral_lineDeriv
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞)
    (z : E) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∫⁻ x in ((↑) : Ω → E) ⁻¹' K,
        ENNReal.ofReal |⟪z, polarDensity μ Ω u x⟫| ∂variationMeasure μ Ω u ≤
      ⨆ (φ : 𝓓(Ω, ℝ)) (_ : ∀ x, ‖φ x‖ ≤ 1),
        ENNReal.ofReal (∫ x in Ω, u x * lineDeriv ℝ (φ : E → ℝ) x z ∂μ) := by
  have := Ω.isOpen.locallyCompactSpace
  set lam := variationMeasure μ Ω u; set σ := polarDensity μ Ω u
  set K' : Set Ω := ((↑) : Ω → E) ⁻¹' K
  have hK' : IsCompact K' :=
    Ω.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hK (by simpa using hKΩ)
  let g0 : Ω → ℝ := fun x ↦ if 0 < ⟪z, σ x⟫ then (-1 : ℝ) else if ⟪z, σ x⟫ < 0 then 1 else 0
  let g : Ω → ℝ := K'.indicator g0
  have hg0_meas : Measurable g0 := by
    have hm : Measurable (fun x : Ω ↦ ⟪z, σ x⟫) :=
      ((continuous_const (y := z)).inner continuous_id).measurable.comp measurable_polarDensity
    exact Measurable.ite (measurableSet_lt measurable_const hm) measurable_const
      (Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const)
  have hg_bound (x : Ω) : |g x| ≤ 1 := by
    by_cases hx : x ∈ K' <;> simp [g, g0, hx]; split_ifs <;> norm_num
  have hg_int : Integrable g lam := (integrable_indicator_iff hK'.isClosed.measurableSet).mpr
    (Measure.integrableOn_of_bounded hK'.measure_lt_top.ne hg0_meas.aestronglyMeasurable
      (M := 1) (Eventually.of_forall fun x ↦ by simp only [g0]; split_ifs <;> norm_num))
  have hint_eq : ∫ x in K', |⟪z, σ x⟫| ∂lam = -∫ x : Ω, g x * ⟪z, σ x⟫ ∂lam := by
    rw [← integral_neg, ← integral_indicator hK'.isClosed.measurableSet]
    congr 1 with x; by_cases hx : x ∈ K'
    · simp only [g, g0, indicator_of_mem hx]
      rcases lt_trichotomy ⟪z, σ x⟫ 0 with hlt | heq | hgt
      · simp [hlt, lt_asymm hlt, abs_of_neg hlt]
      · simp [heq]
      · simp [hgt, abs_of_pos hgt]
    · simp [g, hx]
  have hint_abs : IntegrableOn (fun x : Ω ↦ |⟪z, σ x⟫|) K' lam :=
    Measure.integrableOn_of_bounded hK'.measure_lt_top.ne
      (((continuous_const (y := z)).inner continuous_id).abs.measurable.comp
        measurable_polarDensity).aestronglyMeasurable (M := ‖z‖)
      (ae_restrict_of_ae ((ae_norm_polarDensity_eq_one hu hfin).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_real_inner_le_norm z _).trans_eq (by rw [hx, mul_one])))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  have happrox : ∀ ε > 0, ENNReal.ofReal (∫ x in K', |⟪z, σ x⟫| ∂lam - ε) ≤
      ⨆ (φ : 𝓓(Ω, ℝ)) (_ : ∀ x, ‖φ x‖ ≤ 1),
        ENNReal.ofReal (∫ x in Ω, u x * lineDeriv ℝ (φ : E → ℝ) x z ∂μ) := by
    intro ε hε; let ε' : ℝ := ε / (2 * (‖z‖ + 1))
    obtain ⟨h, hh_supp, hh_int_le, hh_cont, hh_int⟩ :=
      hg_int.exists_hasCompactSupport_integral_sub_le (by positivity : 0 < ε')
    let h₁ : Ω → ℝ := fun x ↦ max (-1) (min 1 (h x))
    have hh₁_abs (x : Ω) : |h₁ x| ≤ 1 :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hh₁_csupp : HasCompactSupport h₁ := hh_supp.of_isClosed_subset (isClosed_tsupport _)
      (closure_mono fun x hx ↦ by
        by_contra h0; simp only [Function.mem_support, ne_eq, not_not] at h0
        exact hx (by simp [h₁, h0]))
    have hh₁_diff (x : Ω) : |g x - h₁ x| ≤ |g x - h x| := by
      have hgx := abs_le.mp (hg_bound x); dsimp only [h₁]
      rcases le_total (h x) (-1) with hle1 | hge1
      · rw [min_eq_right (hle1.trans (by norm_num)), max_eq_left hle1,
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rcases le_total (h x) 1 with hle2 | hge2
        · rw [min_eq_right hle2, max_eq_right hge1]
        · rw [min_eq_left hge2, max_eq_right (by norm_num),
            abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    let L : Set E := ((↑) : Ω → E) '' tsupport h₁
    have hL : IsCompact L := hh₁_csupp.isCompact.image continuous_subtype_val
    obtain ⟨δ, hδ, hδΩ⟩ := hL.exists_cthickening_subset_open Ω.isOpen (Subtype.coe_image_subset _ _)
    let M' : Set Ω := ((↑) : Ω → E) ⁻¹' cthickening δ L
    have hM' : IsCompact M' := Ω.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage'
      hL.cthickening (by simpa using hδΩ)
    let h₂ : E → ℝ := Subtype.val.extend h₁ 0
    have hh₂_cont : Continuous h₂ := hh₁_csupp.continuous_extend_zero Ω.isOpen
      (continuous_const.max (continuous_const.min hh_cont))
    have hh₂_tsupp : tsupport h₂ ⊆ L := hh₁_csupp.tsupport_extend_zero_subset continuous_subtype_val
    have hh₂_abs (x : E) : |h₂ x| ≤ 1 := by
      by_cases hx : ∃ y : Ω, (y : E) = x
      · rcases hx with ⟨y, rfl⟩; simpa [h₂, Subtype.val_injective.extend_apply] using hh₁_abs y
      · rw [show h₂ x = 0 from Function.extend_apply' _ _ _ hx]; simp
    let η : ℝ := min (1 / 2) (ε / (4 * (‖z‖ + 1) * (lam.real M' + 1)))
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    obtain ⟨ψ, hψM, hψ_dist⟩ := (hh₂_cont.const_smul (1 - η)).exists_testFunction_dist_le hL
      ((tsupport_smul_subset_right (fun _ ↦ (1 - η)) h₂).trans hh₂_tsupp) hδ hδΩ hη_pos
    have hψ_norm (x : E) : ‖ψ x‖ ≤ 1 := by
      have hd := abs_le.mp ((Real.dist_eq _ _).symm ▸ hψ_dist x)
      have h1η : 0 ≤ 1 - η := by
        have hle : η ≤ 1 / 2 := min_le_left _ _
        linarith
      have hm := abs_le.mp (show |(1 - η) * h₂ x| ≤ 1 - η by
        rw [abs_mul, abs_of_nonneg h1η]; exact mul_le_of_le_one_right h1η (hh₂_abs x))
      rw [Real.norm_eq_abs, abs_le]
      change -η ≤ ψ x - (1 - η) * h₂ x ∧ ψ x - (1 - η) * h₂ x ≤ η at hd
      exact ⟨by linarith [hd.1, hm.1], by linarith [hd.2, hm.2]⟩
    have hψ_diff (x : Ω) : |ψ x - h₁ x| ≤ M'.indicator (fun _ ↦ 2 * η) x := by
      have h2x : h₂ x = h₁ x := Subtype.val_injective.extend_apply h₁ 0 x
      by_cases hxM : x ∈ M'
      · rw [indicator_of_mem hxM]
        have hd := (Real.dist_eq _ _).symm ▸ hψ_dist x
        change |ψ x - (1 - η) * h₂ x| ≤ η at hd
        calc |ψ x - h₁ x| = |(ψ x - (1 - η) * h₂ x) - η * h₂ x| := by rw [h2x]; ring_nf
          _ ≤ η + η * |h₂ x| := (abs_sub _ _).trans
              (add_le_add hd (by rw [abs_mul, abs_of_nonneg hη_pos.le]))
          _ ≤ 2 * η := by nlinarith [hh₂_abs x]
      · rw [indicator_of_notMem hxM]
        have hxM' : (x : E) ∉ cthickening δ L := hxM
        have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxM' (hψM hm)
        have hh₂0 : h₂ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          hxM' (self_subset_cthickening L (hh₂_tsupp hm))
        simp [hψ0, show h₁ x = 0 from h2x ▸ hh₂0]
    have hψ_int : Integrable (fun x : Ω ↦ ψ x * ⟪z, σ x⟫) lam := by
      have hsm := integrable_inner_polarDensity (μ := μ) (Ω := Ω) (u := u)
        (f := fun y ↦ ψ y • z) (ψ.continuous.smul continuous_const)
        ψ.hasCompactSupport.smul_right ((tsupport_smul_subset_left _ _).trans ψ.tsupport_subset)
      exact hsm.congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [real_inner_smul_left, real_inner_comm])
    have hg_σ_int : Integrable (fun x : Ω ↦ g x * ⟪z, σ x⟫) lam :=
      (integrableOn_iff_integrable_of_support_subset (s := K') fun x hx ↦ by
        by_contra hxK; exact hx (by simp [g, hxK])).mp <| Measure.integrableOn_of_bounded
          hK'.measure_lt_top.ne ((hg0_meas.indicator hK'.isClosed.measurableSet).mul
            (((continuous_const (y := z)).inner continuous_id).measurable.comp
              measurable_polarDensity)).aestronglyMeasurable (M := ‖z‖) <|
          (ae_restrict_of_ae (ae_norm_polarDensity_eq_one hu hfin)).mono fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (hg_bound x) (abs_real_inner_le_norm z _)
              (abs_nonneg _) zero_le_one).trans_eq (by rw [hx, mul_one, one_mul])
    have herr : |∫ x : Ω, ψ x * ⟪z, σ x⟫ ∂lam - ∫ x : Ω, g x * ⟪z, σ x⟫ ∂lam| ≤ ε := by
      have hKM_int : IntegrableOn (fun x : Ω ↦ ‖z‖ * (M'.indicator (fun _ ↦ 2 * η) x + ‖g x - h x‖))
          (K' ∪ M') lam :=
        (((integrable_indicator_iff hM'.isClosed.measurableSet).mpr
          (integrableOn_const hM'.measure_lt_top.ne)).add (hg_int.sub hh_int).norm |>.const_mul
          ‖z‖).integrableOn
      rw [← integral_sub hψ_int hg_σ_int,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K' ∪ M') fun x hx ↦ by
          have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (Or.inr (hψM hm))
          have hg0 : g x = 0 := by simp [g, show x ∉ K' from fun hk ↦ hx (Or.inl hk)]
          simp [hψ0, hg0]]
      calc |∫ x in K' ∪ M', (ψ x * ⟪z, σ x⟫ - g x * ⟪z, σ x⟫) ∂lam|
          ≤ ∫ x in K' ∪ M', |ψ x * ⟪z, σ x⟫ - g x * ⟪z, σ x⟫| ∂lam := abs_integral_le_integral_abs
        _ ≤ ∫ x in K' ∪ M', ‖z‖ * (M'.indicator (fun _ ↦ 2 * η) x + ‖g x - h x‖) ∂lam := by
            refine setIntegral_mono_on_ae (hψ_int.sub hg_σ_int).integrableOn.abs hKM_int
              (hK'.union hM').isClosed.measurableSet ?_
            filter_upwards [ae_norm_polarDensity_eq_one hu hfin] with x hx _
            rw [← sub_mul, abs_mul, mul_comm |ψ x - g x|]
            refine mul_le_mul ((abs_real_inner_le_norm z _).trans_eq (by rw [hx, mul_one])) ?_
              (abs_nonneg _) (norm_nonneg z)
            calc |ψ x - g x| ≤ |ψ x - h₁ x| + |h₁ x - g x| := abs_sub_le _ _ _
              _ ≤ M'.indicator (fun _ ↦ 2 * η) x + ‖g x - h x‖ := by
                  rw [abs_sub_comm (h₁ x) (g x), Real.norm_eq_abs]
                  exact add_le_add (hψ_diff x) (hh₁_diff x)
        _ ≤ ‖z‖ * (2 * η * lam.real M' + ε') := by
            have hi1 : IntegrableOn (M'.indicator fun _ ↦ 2 * η) (K' ∪ M') lam :=
              ((integrable_indicator_iff hM'.isClosed.measurableSet).mpr
                (integrableOn_const hM'.measure_lt_top.ne)).integrableOn
            have hi2 : IntegrableOn (fun x : Ω ↦ ‖g x - h x‖) (K' ∪ M') lam :=
              (hg_int.sub hh_int).norm.integrableOn
            rw [integral_const_mul, integral_add hi1 hi2]
            gcongr
            · rw [setIntegral_indicator hM'.isClosed.measurableSet,
                inter_eq_right.mpr subset_union_right, setIntegral_const, smul_eq_mul,
                mul_comm (lam.real M')]
            · exact (setIntegral_mono_set (hg_int.sub hh_int).norm.integrableOn
                (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (subset_univ _).eventuallySubset).trans_eq
                setIntegral_univ |>.trans hh_int_le
        _ ≤ ε := by
            have hη_le : η ≤ ε / (4 * (‖z‖ + 1) * (lam.real M' + 1)) := min_le_right _ _
            have h1 : ‖z‖ * (2 * η * lam.real M') ≤ ε / 2 := by
              have hden : 0 < 4 * (‖z‖ + 1) * (lam.real M' + 1) := by positivity
              calc ‖z‖ * (2 * η * lam.real M')
                  ≤ (‖z‖ + 1) * (2 * (ε / (4 * (‖z‖ + 1) * (lam.real M' + 1))) *
                      (lam.real M' + 1)) := by
                      refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
                      refine mul_le_mul ?_ (by linarith) ENNReal.toReal_nonneg (by positivity)
                      exact mul_le_mul_of_nonneg_left hη_le (by norm_num)
                _ = ε / 2 := by
                      have h4 : (4 : ℝ) = 2 * 2 := by norm_num
                      rw [h4]; field_simp
            have h2 : ‖z‖ * ε' ≤ ε / 2 := by
              calc ‖z‖ * ε' ≤ (‖z‖ + 1) * ε' := by gcongr; linarith
                _ = ε / 2 := by dsimp [ε']; field_simp
            nlinarith
    have hsub_le : ∫ x in K', |⟪z, σ x⟫| ∂lam - ε ≤
        ∫ x in Ω, u x * lineDeriv ℝ (ψ : E → ℝ) x z ∂μ := by
      rw [setIntegral_opens_mul_lineDeriv_eq_integral,
        integral_lineDeriv_mul_eq_neg_integral_mul_inner_polarDensity hu hfin ψ z, hint_eq]
      change -∫ x : Ω, g x * ⟪z, σ x⟫ ∂lam - ε ≤ -∫ x : Ω, ψ x * ⟪z, σ x⟫ ∂lam
      linarith [(abs_le.mp herr).2]
    exact (ENNReal.ofReal_le_ofReal hsub_le).trans <|
      le_iSup₂ (f := fun (φ : 𝓓(Ω, ℝ)) (_ : ∀ x, ‖φ x‖ ≤ 1) ↦
        ENNReal.ofReal (∫ x in Ω, u x * lineDeriv ℝ (φ : E → ℝ) x z ∂μ)) ψ hψ_norm
  rw [← sub_zero (∫ x in K', |⟪z, σ x⟫| ∂lam)]
  have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [one_div] using h1
  exact le_of_tendsto (ENNReal.tendsto_ofReal (tendsto_const_nhds.sub ht0))
    (Eventually.of_forall fun n ↦ happrox ((n : ℝ) + 1)⁻¹ (by positivity))

/-- **Scalar test-function duality for directional variation.** -/
theorem directionalVariation_eq_iSup (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞) (z : E) :
    directionalVariation μ Ω u z =
      ⨆ (φ : 𝓓(Ω, ℝ)) (_ : ∀ x, ‖φ x‖ ≤ 1),
        ENNReal.ofReal (∫ x in Ω, u x * lineDeriv ℝ (φ : E → ℝ) x z ∂μ) := by
  refine le_antisymm ?_ (iSup₂_le fun φ hφ ↦ ?_)
  · obtain ⟨C, hCc, hCΩ, hCU, hCm⟩ := Ω.isOpen.exists_iUnion_isClosed
    have hKm : Monotone fun n : ℕ ↦ C n ∩ closedBall (0 : E) n := fun _ _ hmn ↦
      inter_subset_inter (hCm hmn) (closedBall_subset_closedBall (by exact_mod_cast hmn))
    have hKU : ⋃ n : ℕ, C n ∩ closedBall (0 : E) n = Ω := by
      refine Subset.antisymm (iUnion_subset fun n ↦ inter_subset_left.trans (hCΩ n)) fun x hx ↦ ?_
      rw [← hCU, mem_iUnion] at hx; obtain ⟨m, hm⟩ := hx; obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
      exact mem_iUnion.mpr ⟨max m k, hCm (le_max_left m k) hm,
        mem_closedBall_zero_iff.mpr (hk.trans (by exact_mod_cast le_max_right m k))⟩
    have hKm' : Monotone fun n : ℕ ↦ ((↑) : Ω → E) ⁻¹' (C n ∩ closedBall (0 : E) n) :=
      fun _ _ hmn ↦ preimage_mono (hKm hmn)
    have hKU' : ⋃ n : ℕ, ((↑) : Ω → E) ⁻¹' (C n ∩ closedBall (0 : E) n) = univ := by
      rw [← preimage_iUnion, hKU, Subtype.coe_preimage_self]
    rw [directionalVariation_def, ← setLIntegral_univ, ← hKU',
      setLIntegral_iUnion_of_directed _ hKm'.directed_le]
    exact iSup_le fun n ↦ lintegral_set_le_iSup_ofReal_integral_lineDeriv hu hfin z
      ((isCompact_closedBall 0 _).inter_left (hCc n)) (inter_subset_left.trans (hCΩ n))
  · rw [setIntegral_opens_mul_lineDeriv_eq_integral,
      integral_lineDeriv_mul_eq_neg_integral_mul_inner_polarDensity hu hfin φ z,
      directionalVariation_def]
    calc ENNReal.ofReal (-∫ x : Ω, φ x * ⟪z, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u)
        ≤ ‖∫ x : Ω, φ x * ⟪z, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u‖ₑ := by
          simpa only [eNorm_neg] using
            Real.ofReal_le_eNorm (-∫ x : Ω, φ x * ⟪z, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u)
      _ ≤ ∫⁻ x : Ω, ‖φ x * ⟪z, polarDensity μ Ω u x⟫‖ₑ ∂variationMeasure μ Ω u :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x : Ω, ENNReal.ofReal |⟪z, polarDensity μ Ω u x⟫| ∂variationMeasure μ Ω u :=
          lintegral_mono fun x ↦ by
            rw [Real.eNorm_eq_ofReal_abs, abs_mul]
            exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _)
              (by simpa [Real.norm_eq_abs] using hφ x))

/-- Scalar test-function duality when `totalVariationOn μ Ω u ≠ ∞`. -/
theorem directionalVariation_eq_iSup_of_totalVariationOn_ne_top
    (hu : LocallyIntegrableOn u Ω μ) (hfin : totalVariationOn μ Ω u ≠ ∞) (z : E) :
    directionalVariation μ Ω u z =
      ⨆ (φ : 𝓓(Ω, ℝ)) (_ : ∀ x, ‖φ x‖ ≤ 1),
        ENNReal.ofReal (∫ x in Ω, u x * lineDeriv ℝ (φ : E → ℝ) x z ∂μ) :=
  directionalVariation_eq_iSup hu (fun _ _ hKΩ ↦ ⟨Ω, hKΩ, hfin⟩) z

/-- **Subadditivity in the function argument.** -/
theorem directionalVariation_add_le [OpensMeasurableSpace E]
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin_u : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞)
    (hv : LocallyIntegrableOn v Ω μ)
    (hfin_v : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U v ≠ ∞)
    (z : E) :
    directionalVariation μ Ω (u + v) z ≤
      directionalVariation μ Ω u z + directionalVariation μ Ω v z := by
  have hfin_uv : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (u + v) ≠ ∞ := by
    intro K hK hKΩ
    obtain ⟨U₁, hKU₁, hU₁⟩ := hfin_u K hK hKΩ; obtain ⟨U₂, hKU₂, hU₂⟩ := hfin_v K hK hKΩ
    refine ⟨(U₁ ⊓ U₂) ⊓ Ω, subset_inter (subset_inter hKU₁ hKU₂) hKΩ, ?_⟩
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ne_top_of_le_ne_top hU₁ (totalVariationOn_mono (Ω' := (U₁ ⊓ U₂) ⊓ Ω) (Ω := U₁)
        (inf_le_left.trans inf_le_left)),
       ne_top_of_le_ne_top hU₂ (totalVariationOn_mono (Ω' := (U₁ ⊓ U₂) ⊓ Ω) (Ω := U₂)
        (inf_le_left.trans inf_le_right))⟩)
      (totalVariationOn_add_le (hu.mono_set inf_le_right))
  rw [directionalVariation_eq_iSup (hu.add hv) hfin_uv,
    directionalVariation_eq_iSup hu hfin_u, directionalVariation_eq_iSup hv hfin_v]
  refine iSup₂_le fun φ hφ ↦ ?_
  have hiu : Integrable (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x z * u x) μ := by
    simpa [lineDerivOp_apply] using TestFunction.integrable_smul (∂_{z} φ) hu
  have hiv : Integrable (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x z * v x) μ := by
    simpa [lineDerivOp_apply] using TestFunction.integrable_smul (∂_{z} φ) hv
  rw [setIntegral_opens_mul_lineDeriv_eq_integral,
    show (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x z * (u + v) x) =
      fun x ↦ lineDeriv ℝ (φ : E → ℝ) x z * u x + lineDeriv ℝ (φ : E → ℝ) x z * v x by
        ext x; simp [mul_add],
    integral_add hiu hiv, ← setIntegral_opens_mul_lineDeriv_eq_integral u φ z,
    ← setIntegral_opens_mul_lineDeriv_eq_integral v φ z]
  exact ENNReal.ofReal_add_le.trans (add_le_add
    (le_iSup₂ (f := fun (φ : 𝓓(Ω, ℝ)) (_ : ∀ x, ‖φ x‖ ≤ 1) ↦
      ENNReal.ofReal (∫ x in Ω, u x * lineDeriv ℝ (φ : E → ℝ) x z ∂μ)) φ hφ)
    (le_iSup₂ (f := fun (φ : 𝓓(Ω, ℝ)) (_ : ∀ x, ‖φ x‖ ≤ 1) ↦
      ENNReal.ofReal (∫ x in Ω, v x * lineDeriv ℝ (φ : E → ℝ) x z ∂μ)) φ hφ))

end Duality

/-! ### 4. Translation Invariance and `ContinuousLinearEquiv` Covariance -/

section Covariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma map_symm_volume_eq_smul (L : E ≃L[ℝ] E) :
    Measure.map (L.symm : E → E) volume =
      ENNReal.ofReal |LinearMap.det (L : E →ₗ[ℝ] E)| • (volume : Measure E) := by
  have hdet_symm : LinearMap.det (L.symm : E →ₗ[ℝ] E) ≠ 0 :=
    ((L.symm : E ≃ₗ[ℝ] E).isUnit_det').ne_zero
  change Measure.map ((L.symm : E →ₗ[ℝ] E)) volume = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_symm]
  congr 2
  have hinv : LinearMap.det (L.symm : E →ₗ[ℝ] E) = (LinearMap.det (L : E →ₗ[ℝ] E))⁻¹ := by
    simpa using LinearEquiv.det_coe_symm (L : E ≃ₗ[ℝ] E)
  rw [hinv, inv_inv]

private lemma totalVariationOn_comp_symm_cle_le (L : E ≃L[ℝ] E) (U : Opens E) (u : E → ℝ) :
    totalVariationOn volume U (u ∘ L.symm) ≤
      ENNReal.ofReal (|LinearMap.det (L : E →ₗ[ℝ] E)| * ‖(L.symm : E →L[ℝ] E)‖) *
        totalVariationOn volume (Opens.comap (L : C(E, E)) U) u := by
  refine totalVariationOn_le_iff.mpr fun ψ hψ ↦ ?_
  let V : Opens E := Opens.comap (L : C(E, E)) U
  have hUV : MapsTo (L.symm : E → E) U V := fun y hy ↦ by simpa [V, Opens.mem_comap] using hy
  have hVU : MapsTo (L : E → E) V U := fun x hx ↦ Opens.mem_comap.mp hx
  let φ : 𝓓(V, E) := postcompCLM (L.symm : E →L[ℝ] E) (L.symm.transportTestFunction hUV ψ)
  have hψ_eq : ψ = postcompCLM (L : E →L[ℝ] E) (L.transportTestFunction hVU φ) := by ext y; simp [φ]
  have hdiv (y : E) : divergenceCLM ψ y = divergenceCLM φ (L.symm y) := by
    conv_lhs => rw [hψ_eq]
    rw [ContinuousLinearEquiv.divergenceCLM_postcompCLM_transportTestFunction]; simp
  have hpair : ∫ y, divergenceCLM ψ y * (u ∘ L.symm) y ∂volume =
      |LinearMap.det (L : E →ₗ[ℝ] E)| * ∫ x, divergenceCLM φ x * u x ∂volume := by
    have heq : (fun y ↦ divergenceCLM ψ y * (u ∘ L.symm) y) =
        fun y ↦ (fun x ↦ divergenceCLM φ x * u x) (L.symm.toHomeomorph.toMeasurableEquiv y) := by
      ext y; simp [hdiv]
    rw [heq, ← integral_map_equiv L.symm.toHomeomorph.toMeasurableEquiv
      (fun x ↦ divergenceCLM φ x * u x)]
    change ∫ x, divergenceCLM φ x * u x ∂Measure.map (L.symm : E → E) volume = _
    rw [map_symm_volume_eq_smul L, integral_smul_measure,
      ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  have hφ_bound (x : E) : ‖φ x‖ ≤ ‖(L.symm : E →L[ℝ] E)‖ := by
    simp only [φ, postcompCLM_apply, Function.comp_apply,
      ContinuousLinearEquiv.transportTestFunction_apply, ContinuousLinearEquiv.symm_symm]
    exact ((L.symm : E →L[ℝ] E).le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hψ (L x)))
  rw [hpair, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
  exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
    (ofReal_abs_integral_le_ofReal_mul_totalVariationOn φ hφ_bound)) _

/-- **Linear covariance bound on perimeter.** -/
theorem perimeter_image_continuousLinearEquiv_le (L : E ≃L[ℝ] E) (s : Set E) :
    perimeter volume ⊤ (L '' s) ≤
      ENNReal.ofReal (|LinearMap.det (L : E →ₗ[ℝ] E)| * ‖(L.symm : E →L[ℝ] E)‖) *
        perimeter volume ⊤ s := by
  have hind : (L '' s).indicator (1 : E → ℝ) = s.indicator 1 ∘ L.symm := by
    ext y; simp only [L.image_eq_preimage_symm, Function.comp_apply]; rfl
  rw [perimeter_def, perimeter_def, hind]
  simpa using totalVariationOn_comp_symm_cle_le L ⊤ (s.indicator 1)

/-- **Finiteness of perimeter under `ContinuousLinearEquiv`.** -/
theorem perimeter_image_continuousLinearEquiv_lt_top (L : E ≃L[ℝ] E) {s : Set E}
    (hs : perimeter volume ⊤ s ≠ ⊤) : perimeter volume ⊤ (L '' s) < ⊤ :=
  (perimeter_image_continuousLinearEquiv_le L s).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs.lt_top)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma iSup_testFunction_eq_mul_of_bij {μ' μ : Measure E} {u' u : E → ℝ} {z' z : E}
    {c : ℝ} (hc : 0 < c) (Φ Ψ : 𝓓((⊤ : Opens E), ℝ) → 𝓓((⊤ : Opens E), ℝ))
    (hΦ_norm : ∀ ψ, (∀ x, ‖ψ x‖ ≤ 1) → ∀ x, ‖Φ ψ x‖ ≤ 1)
    (hΨ_norm : ∀ φ, (∀ x, ‖φ x‖ ≤ 1) → ∀ x, ‖Ψ φ x‖ ≤ 1)
    (hΦΨ : ∀ φ, Φ (Ψ φ) = φ)
    (hpair : ∀ ψ : 𝓓((⊤ : Opens E), ℝ),
      (∫ y in ((⊤ : Opens E) : Set E), u' y * lineDeriv ℝ (ψ : E → ℝ) y z' ∂μ') =
        c * ∫ x in ((⊤ : Opens E) : Set E), u x * lineDeriv ℝ (Φ ψ : E → ℝ) x z ∂μ) :
    (⨆ (ψ : 𝓓((⊤ : Opens E), ℝ)) (_ : ∀ y, ‖ψ y‖ ≤ 1),
      ENNReal.ofReal (∫ y in ((⊤ : Opens E) : Set E), u' y * lineDeriv ℝ (ψ : E → ℝ) y z' ∂μ')) =
    ENNReal.ofReal c * ⨆ (φ : 𝓓((⊤ : Opens E), ℝ)) (_ : ∀ x, ‖φ x‖ ≤ 1),
      ENNReal.ofReal (∫ x in ((⊤ : Opens E) : Set E), u x * lineDeriv ℝ (φ : E → ℝ) x z ∂μ) := by
  rw [ENNReal.mul_iSup]; simp_rw [ENNReal.mul_iSup]
  refine le_antisymm (iSup₂_le fun ψ hψ ↦ ?_) (iSup₂_le fun φ hφ ↦ ?_)
  · rw [hpair ψ, ENNReal.ofReal_mul hc.le]
    exact le_iSup₂ (f := fun (χ : 𝓓((⊤ : Opens E), ℝ)) (_ : ∀ x, ‖χ x‖ ≤ 1) ↦ ENNReal.ofReal c *
      ENNReal.ofReal (∫ x in ((⊤ : Opens E) : Set E), u x * lineDeriv ℝ (χ : E → ℝ) x z ∂μ))
      (Φ ψ) (hΦ_norm ψ hψ)
  · have hmul : ENNReal.ofReal c * ENNReal.ofReal (∫ x in ((⊤ : Opens E) : Set E),
        u x * lineDeriv ℝ (φ : E → ℝ) x z ∂μ) = ENNReal.ofReal (∫ y in ((⊤ : Opens E) : Set E),
          u' y * lineDeriv ℝ (Ψ φ : E → ℝ) y z' ∂μ') := by
      rw [hpair (Ψ φ), hΦΨ φ, ← ENNReal.ofReal_mul hc.le]
    rw [hmul]
    exact le_iSup₂ (f := fun (χ : 𝓓((⊤ : Opens E), ℝ)) (_ : ∀ y, ‖χ y‖ ≤ 1) ↦
      ENNReal.ofReal (∫ y in ((⊤ : Opens E) : Set E), u' y * lineDeriv ℝ (χ : E → ℝ) y z' ∂μ'))
      (Ψ φ) (hΨ_norm φ hφ)

/-- **Translation invariance of directional variation.** -/
theorem directionalVariation_comp_add_right {μ : Measure E} [μ.IsAddRightInvariant]
    (h : E) (u : E → ℝ) (z : E) :
    directionalVariation μ ⊤ (fun x ↦ u (x + h)) z = directionalVariation μ ⊤ u z := by
  have hloc : LocallyIntegrableOn (fun x ↦ u (x + h)) (⊤ : Opens E) μ ↔
      LocallyIntegrableOn u (⊤ : Opens E) μ :=
    ⟨fun hu ↦ by simpa [sub_eq_add_neg] using
        hu.comp_add_right_of_mapsTo (V := ((⊤ : Opens E) : Set E)) (h := -h) (mapsTo_univ _ _),
      fun hu ↦ hu.comp_add_right_of_mapsTo (mapsTo_univ _ _)⟩
  have hfin_iff : (∀ K, IsCompact K → K ⊆ ((⊤ : Opens E) : Set E) →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (fun x ↦ u (x + h)) ≠ ∞) ↔
      (∀ K, IsCompact K → K ⊆ ((⊤ : Opens E) : Set E) →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞) := by
    refine ⟨fun hf K hK _ ↦ ?_, fun hf K hK _ ↦ ?_⟩
    · obtain ⟨U, hKU, hU⟩ := hf ((· - h) '' K) (hK.image (by fun_prop)) (subset_univ _)
      refine ⟨Opens.comap (ContinuousMap.addRight (-h)) U, fun y hy ↦ Opens.mem_comap.mpr
        (by simpa [sub_eq_add_neg] using hKU (mem_image_of_mem _ hy)), ?_⟩
      have htv := totalVariationOn_comap_add_right (μ := μ) (Ω := U) (h := -h)
        (u := fun x ↦ u (x + h))
      rw [show (fun x ↦ u (x + -h + h)) = u by ext; simp] at htv; rwa [htv]
    · obtain ⟨U, hKU, hU⟩ := hf ((· + h) '' K) (hK.image (by fun_prop)) (subset_univ _)
      exact ⟨Opens.comap (ContinuousMap.addRight h) U,
        fun x hx ↦ Opens.mem_comap.mpr (hKU (mem_image_of_mem _ hx)),
        by rwa [totalVariationOn_comap_add_right]⟩
  by_cases hu : LocallyIntegrableOn u (⊤ : Opens E) μ ∧
      ∀ K, IsCompact K → K ⊆ ((⊤ : Opens E) : Set E) →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞
  · rw [directionalVariation_eq_iSup (hloc.mpr hu.1) (hfin_iff.mpr hu.2),
      directionalVariation_eq_iSup hu.1 hu.2]
    let Φ : 𝓓((⊤ : Opens E), ℝ) → 𝓓((⊤ : Opens E), ℝ) :=
      translateTestFunction (V := (⊤ : Opens E)) (Omega := (⊤ : Opens E)) (h := h)
        (mapsTo_univ _ _)
    let Ψ : 𝓓((⊤ : Opens E), ℝ) → 𝓓((⊤ : Opens E), ℝ) :=
      translateTestFunction (V := (⊤ : Opens E)) (Omega := (⊤ : Opens E)) (h := -h)
        (mapsTo_univ _ _)
    simpa using iSup_testFunction_eq_mul_of_bij (μ' := μ) (μ := μ) (u' := fun x ↦ u (x + h))
      (u := u) (z' := z) (z := z) one_pos Φ Ψ
      (fun ψ hψ y ↦ by simpa [Φ] using hψ (y - h))
      (fun φ hφ x ↦ by simpa [Ψ, sub_eq_add_neg] using hφ (x + h))
      (fun φ ↦ by ext y; simp [Φ, Ψ])
      (fun ψ ↦ by
        rw [setIntegral_opens_mul_lineDeriv_eq_integral,
          setIntegral_opens_mul_lineDeriv_eq_integral, one_mul]
        simp_rw [Φ, lineDeriv_translateTestFunction]
        simpa only [add_sub_cancel_right] using
          integral_add_right_eq_self (μ := μ) (fun y ↦ lineDeriv ℝ (ψ : E → ℝ) (y - h) z * u y) h)
  · have hnot : ¬ (LocallyIntegrableOn (fun x ↦ u (x + h)) (⊤ : Opens E) μ ∧
        ∀ K, IsCompact K → K ⊆ ((⊤ : Opens E) : Set E) →
          ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (fun x ↦ u (x + h)) ≠ ∞) :=
      fun h' ↦ hu ⟨hloc.mp h'.1, hfin_iff.mp h'.2⟩
    rw [directionalVariation_def, directionalVariation_def,
      variationMeasure_eq_zero_of_not hnot, variationMeasure_eq_zero_of_not hu,
      lintegral_zero_measure, lintegral_zero_measure]

/-- **Translation invariance of directional perimeter.** -/
theorem directionalVariation_indicator_vadd {μ : Measure E} [μ.IsAddRightInvariant]
    (v : E) (s : Set E) (z : E) :
    directionalVariation μ ⊤ ((v +ᵥ s).indicator 1) z =
      directionalVariation μ ⊤ (s.indicator 1) z := by
  have hind : (v +ᵥ s).indicator (1 : E → ℝ) = fun x ↦ s.indicator 1 (x + (-v)) := by
    ext x
    have hmem : x ∈ v +ᵥ s ↔ x + -v ∈ s := by
      rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm]
    by_cases hx : x ∈ v +ᵥ s
    · rw [indicator_of_mem hx, indicator_of_mem (hmem.mp hx)]; rfl
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun h ↦ hx (hmem.mpr h))]
  rw [hind]; exact directionalVariation_comp_add_right (-v) (s.indicator 1) z

/-- **`ContinuousLinearEquiv` covariance of directional variation.** -/
theorem directionalVariation_comp_continuousLinearEquiv (L : E ≃L[ℝ] E) (u : E → ℝ) (z : E) :
    directionalVariation volume ⊤ (u ∘ L.symm) z =
      ENNReal.ofReal |LinearMap.det (L : E →ₗ[ℝ] E)| *
        directionalVariation volume ⊤ u (L.symm z) := by
  have hloc_one (M : E ≃L[ℝ] E) {w : E → ℝ} (hw : LocallyIntegrableOn w (⊤ : Opens E) volume) :
      LocallyIntegrableOn (w ∘ M.symm) (⊤ : Opens E) volume := by
    rw [Opens.coe_top, locallyIntegrableOn_univ] at hw ⊢
    refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
    have hsmul : IntegrableOn w (M.symm '' K) (Measure.map (M.symm : E → E) volume) := by
      rw [map_symm_volume_eq_smul M, IntegrableOn, Measure.restrict_smul]
      exact (hw.integrableOn_isCompact (hK.image M.symm.continuous)).smul_measure
        ENNReal.ofReal_ne_top
    have hemb := M.symm.toHomeomorph.measurableEmbedding
    have hpre : (M.symm : E → E) ⁻¹' (M.symm '' K) = K := preimage_image_eq K M.symm.injective
    change IntegrableOn w (M.symm '' K) (Measure.map M.symm.toHomeomorph volume) at hsmul
    rw [hemb.integrableOn_map_iff] at hsmul
    change IntegrableOn (w ∘ M.symm) ((M.symm : E → E) ⁻¹' (M.symm '' K)) volume at hsmul
    rwa [hpre] at hsmul
  have hloc : LocallyIntegrableOn (u ∘ L.symm) (⊤ : Opens E) volume ↔
      LocallyIntegrableOn u (⊤ : Opens E) volume :=
    ⟨fun h ↦ by simpa [Function.comp_def] using hloc_one L.symm h, hloc_one L⟩
  have hfin_one (M : E ≃L[ℝ] E) {w : E → ℝ}
      (hf : ∀ K, IsCompact K → K ⊆ ((⊤ : Opens E) : Set E) →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn volume U w ≠ ∞) :
      ∀ K, IsCompact K → K ⊆ ((⊤ : Opens E) : Set E) →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn volume U (w ∘ M.symm) ≠ ∞ := by
    intro K hK _
    obtain ⟨V, hKV, hV⟩ := hf (M.symm '' K) (hK.image M.symm.continuous) (subset_univ _)
    let U : Opens E := Opens.comap (M.symm : C(E, E)) V
    refine ⟨U, fun x hx ↦ Opens.mem_comap.mpr (hKV (mem_image_of_mem _ hx)), ?_⟩
    have hcomap : Opens.comap (M : C(E, E)) U = V := by ext y; simp [U]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV)
      (by simpa only [hcomap] using totalVariationOn_comp_symm_cle_le M U w)
  have hfin_iff : (∀ K, IsCompact K → K ⊆ ((⊤ : Opens E) : Set E) →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn volume U (u ∘ L.symm) ≠ ∞) ↔
      (∀ K, IsCompact K → K ⊆ ((⊤ : Opens E) : Set E) →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn volume U u ≠ ∞) :=
    ⟨fun hf ↦ by simpa [Function.comp_def] using hfin_one L.symm hf, hfin_one L⟩
  by_cases hu : LocallyIntegrableOn u (⊤ : Opens E) volume ∧
      ∀ K, IsCompact K → K ⊆ ((⊤ : Opens E) : Set E) →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn volume U u ≠ ∞
  · rw [directionalVariation_eq_iSup (hloc.mpr hu.1) (hfin_iff.mpr hu.2),
      directionalVariation_eq_iSup hu.1 hu.2]
    have hdet : 0 < |LinearMap.det (L : E →ₗ[ℝ] E)| :=
      abs_pos.mpr ((L : E ≃ₗ[ℝ] E).isUnit_det').ne_zero
    refine iSup_testFunction_eq_mul_of_bij (μ' := volume) (μ := volume) (u' := u ∘ L.symm)
      (u := u) (z' := z) (z := L.symm z) hdet
      (fun ψ ↦ L.symm.transportTestFunction (Ω := (⊤ : Opens E)) (V := (⊤ : Opens E))
        (mapsTo_univ _ _) ψ)
      (fun φ ↦ L.transportTestFunction (Ω := (⊤ : Opens E)) (V := (⊤ : Opens E))
        (mapsTo_univ _ _) φ)
      (fun ψ hψ x ↦ by simpa using hψ (L x)) (fun φ hφ y ↦ by simpa using hφ (L.symm y))
      (fun φ ↦ by ext x; simp) fun ψ ↦ ?_
    let φ : 𝓓((⊤ : Opens E), ℝ) :=
      L.symm.transportTestFunction (Ω := (⊤ : Opens E)) (V := (⊤ : Opens E)) (mapsTo_univ _ _) ψ
    have hld (x : E) : lineDeriv ℝ (φ : E → ℝ) x (L.symm z) = lineDeriv ℝ (ψ : E → ℝ) (L x) z := by
      rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
        (ψ.contDiff.differentiable (by simp) (L x)).lineDeriv_eq_fderiv,
        ContinuousLinearEquiv.fderiv_transportTestFunction]; simp
    have heq : (fun y ↦ lineDeriv ℝ (ψ : E → ℝ) y z * (u ∘ L.symm) y) =
        fun y ↦ (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x (L.symm z) * u x)
          (L.symm.toHomeomorph.toMeasurableEquiv y) := by ext y; simp [hld (L.symm y)]
    rw [setIntegral_opens_mul_lineDeriv_eq_integral, heq,
      ← integral_map_equiv L.symm.toHomeomorph.toMeasurableEquiv
        (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x (L.symm z) * u x)]
    change ∫ x, lineDeriv ℝ (φ : E → ℝ) x (L.symm z) * u x ∂Measure.map (L.symm : E → E) volume = _
    rw [map_symm_volume_eq_smul L, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
      smul_eq_mul, setIntegral_opens_mul_lineDeriv_eq_integral]
  · have hnot : ¬ (LocallyIntegrableOn (u ∘ L.symm) (⊤ : Opens E) volume ∧
        ∀ K, IsCompact K → K ⊆ ((⊤ : Opens E) : Set E) →
          ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn volume U (u ∘ L.symm) ≠ ∞) :=
      fun h' ↦ hu ⟨hloc.mp h'.1, hfin_iff.mp h'.2⟩
    rw [directionalVariation_def, directionalVariation_def,
      variationMeasure_eq_zero_of_not hnot, variationMeasure_eq_zero_of_not hu,
      lintegral_zero_measure, lintegral_zero_measure, mul_zero]

/-- **`ContinuousLinearEquiv` covariance of directional perimeter.** -/
theorem directionalVariation_indicator_image_continuousLinearEquiv
    (L : E ≃L[ℝ] E) (s : Set E) (z : E) :
    directionalVariation volume ⊤ ((L '' s).indicator 1) z =
      ENNReal.ofReal |LinearMap.det (L : E →ₗ[ℝ] E)| *
        directionalVariation volume ⊤ (s.indicator 1) (L.symm z) := by
  have hind : (L '' s).indicator (1 : E → ℝ) = s.indicator 1 ∘ L.symm := by
    ext y; simp only [L.image_eq_preimage_symm, Function.comp_apply]; rfl
  rw [hind]; exact directionalVariation_comp_continuousLinearEquiv L (s.indicator 1) z

end Covariance

/-! ### 5. Strict Positivity on Finite-Volume Sets of Positive Volume -/

section StrictPositivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Strict positivity of directional perimeter** on finite-volume sets of positive volume. -/
theorem directionalVariation_indicator_pos {s : Set E}
    (hs : NullMeasurableSet s volume) (hs0 : 0 < volume s) (hstop : volume s < ⊤)
    (hP : perimeter volume ⊤ s < ⊤) {z : E} (hz : z ≠ 0) :
    0 < directionalVariation volume ⊤ (s.indicator 1) z := by
  by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
  have hlfp : HasLocallyFinitePerimeterOn volume ⊤ s :=
    HasLocallyFinitePerimeterOn.of_perimeter_ne_top (by simpa using hs) hP.ne
  set lam := variationMeasure volume ⊤ (s.indicator 1)
  set σ := polarDensity volume ⊤ (s.indicator 1)
  have hm : Measurable (fun x : (⊤ : Opens E) ↦ ENNReal.ofReal |⟪z, σ x⟫|) :=
    (((continuous_const (y := z)).inner continuous_id).abs.measurable.comp
      measurable_polarDensity).ennreal_ofReal
  have hae0 : ∀ᵐ x : (⊤ : Opens E) ∂lam, ⟪z, σ x⟫ = 0 := by
    filter_upwards [(lintegral_eq_zero_iff hm).mp (by simpa [directionalVariation_def] using h0)]
      with x hx; simpa [ENNReal.ofReal_eq_zero] using hx
  have hstep (t : ℝ) : ∀ᵐ x ∂volume, x + t • z ∈ s → x ∈ s := by
    have H : ∀ φ : 𝓓((⊤ : Opens E), ℝ), (∀ x, 0 ≤ φ x) →
        ∫ x, lineDeriv ℝ (φ : E → ℝ) x ((-t) • z) * s.indicator 1 x ∂volume ≤ 0 := fun φ _ ↦ by
      rw [integral_lineDeriv_mul_eq_neg_integral_mul_inner_polarDensity hlfp.1 (fun _ ↦ hlfp.2 _)]
      have hzero : (fun x : (⊤ : Opens E) ↦ φ x * ⟪(-t) • z, σ x⟫) =ᵐ[lam] 0 :=
        hae0.mono fun x hx ↦ by
          change φ x * ⟪(-t) • z, σ x⟫ = 0
          rw [real_inner_smul_left, hx, mul_zero, mul_zero]
      rw [integral_eq_zero_of_ae hzero, neg_zero]
    have hle := ae_le_comp_add_of_forall_integral_lineDeriv_mul_nonpos (μ := volume)
      hlfp.1 (V := ⊤) (Ω := ⊤) (h := (-t) • z) (fun _ _ ↦ mapsTo_univ _ _) H
    rw [Opens.coe_top, Measure.restrict_univ] at hle
    filter_upwards [(measurePreserving_add_right (volume : Measure E)
      (t • z)).quasiMeasurePreserving.ae hle] with x hx hmem
    rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at hx
    by_contra hnot; simp only [indicator_of_mem hmem, indicator_of_notMem hnot, Pi.one_apply] at hx
    exact zero_lt_one.not_ge hx
  have hlim : Tendsto (fun n : ℕ ↦ volume (s ∩ ball (0 : E) n)) atTop (𝓝 (volume s)) := by
    have hmono : Monotone fun n : ℕ ↦ s ∩ ball (0 : E) n := fun _ _ hmn ↦
      inter_subset_inter_right s (ball_subset_ball (by exact_mod_cast hmn))
    have hunion : (⋃ n : ℕ, s ∩ ball (0 : E) n) = s := by
      rw [← inter_iUnion, iUnion_ball_nat, inter_univ]
    have ht := tendsto_measure_iUnion_atTop (μ := volume) hmono
    rwa [hunion] at ht
  obtain ⟨R, hR⟩ := ((tendsto_order.1 hlim).1 _ (ENNReal.half_lt_self hs0.ne' hstop.ne)).exists
  let t : ℝ := (2 * (R : ℝ) + 1) / ‖z‖; let h : E := t • z
  have hh_norm : ‖h‖ = 2 * (R : ℝ) + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_pos_iff.mpr hz).ne']
  let A : Set E := s ∩ ball (0 : E) R; let B : Set E := (· + h) ⁻¹' A
  have hBdiff : volume (B \ s) = 0 :=
    measure_mono_null (fun x hx ↦ show ¬(x + t • z ∈ s → x ∈ s) from
      fun himp ↦ hx.2 (himp hx.1.1)) (ae_iff.mp (hstep t))
  have hBinter : volume (B ∩ s) = volume A := by
    have hadd := measure_inter_add_sdiff₀ B hs (μ := volume)
    rwa [hBdiff, add_zero, show volume B = volume A from
      measure_preimage_add_right volume h A] at hadd
  have hdisj : Disjoint A (B ∩ s) := Set.disjoint_left.mpr fun x hxA hxBs ↦ by
    have hxR : ‖x‖ < R := by simpa [A, mem_ball, dist_eq_norm] using hxA.2
    have hxhR : ‖x + h‖ < R := by simpa [B, A, mem_ball, dist_eq_norm] using hxBs.1.2
    linarith [norm_sub_le (x + h) x, show ‖(x + h) - x‖ = ‖h‖ by simp]
  have hsum : volume A + volume (B ∩ s) ≤ volume s := by
    have hBsm : NullMeasurableSet (B ∩ s) volume := by
      have hA_sm : NullMeasurableSet A volume :=
        hs.inter measurableSet_ball.nullMeasurableSet
      exact (hA_sm.preimage (measurePreserving_add_right volume h).quasiMeasurePreserving).inter hs
    rw [← measure_union₀ hBsm hdisj.aedisjoint]
    exact measure_mono (union_subset inter_subset_left inter_subset_right)
  rw [hBinter, ← two_mul] at hsum
  have hlt2 : volume s < 2 * volume A := by
    have ht0 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    rw [mul_comm]
    exact (ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ht0)).mp hR
  exact (hlt2.trans_le hsum).false

/-- **Coercivity of directional perimeter.** -/
theorem exists_pos_mul_norm_le_toReal_directionalVariation {s : Set E}
    (hs : NullMeasurableSet s volume) (hs0 : 0 < volume s) (hstop : volume s < ⊤)
    (hP : perimeter volume ⊤ s < ⊤) :
    ∃ c > 0, ∀ z : E,
      c * ‖z‖ ≤ (directionalVariation volume ⊤ (s.indicator 1) z).toReal := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exact ⟨1, one_pos, fun z ↦ by simp [Subsingleton.elim z 0]⟩
  · let Φ : E → ℝ := fun z ↦ (directionalVariation volume ⊤ (s.indicator 1) z).toReal
    have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun z ↦
      Metric.tendsto_nhds.mpr fun ε hε ↦ by
        filter_upwards [Metric.ball_mem_nhds z (by positivity :
          0 < ε / ((perimeter volume ⊤ s).toReal + 1))] with w hw
        rw [Real.dist_eq]
        have hlip := abs_toReal_directionalVariation_sub_le (μ := volume) (Ω := ⊤)
          (u := s.indicator 1) (by simpa [perimeter_def] using hP.ne) w z
        rw [← perimeter_def] at hlip
        have hdw : ‖w - z‖ < ε / ((perimeter volume ⊤ s).toReal + 1) := by
          simpa [dist_eq_norm] using hw
        calc |Φ w - Φ z| ≤ (perimeter volume ⊤ s).toReal * ‖w - z‖ := hlip
          _ ≤ (perimeter volume ⊤ s).toReal * (ε / ((perimeter volume ⊤ s).toReal + 1)) :=
              mul_le_mul_of_nonneg_left hdw.le ENNReal.toReal_nonneg
          _ < ε := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
              nlinarith [ENNReal.toReal_nonneg (a := perimeter volume ⊤ s)]
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hΦ_cont.continuousOn
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
      have h1 : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀; simp [h0] at h1
    refine ⟨Φ u₀, ENNReal.toReal_pos
      (directionalVariation_indicator_pos hs hs0 hstop hP hu₀_ne).ne'
      (directionalVariation_ne_top_of_totalVariationOn_ne_top
        (by simpa [perimeter_def] using hP.ne) u₀), fun z ↦ ?_⟩
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have hmin_z : Φ u₀ ≤ Φ (‖z‖⁻¹ • z) :=
        hmin (by simp [norm_smul, norm_ne_zero_iff.mpr hz])
      have hscale : Φ (‖z‖⁻¹ • z) = ‖z‖⁻¹ * Φ z := by
        dsimp only [Φ]
        rw [directionalVariation_smul_dir, ENNReal.toReal_mul, toReal_eNorm, norm_inv, norm_norm]
      rw [hscale] at hmin_z; rw [mul_comm]
      exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hz)).mp hmin_z

/-- **Two-sided norm equivalence for directional perimeter.** -/
theorem exists_pos_bounds_toReal_directionalVariation {s : Set E}
    (hs : NullMeasurableSet s volume) (hs0 : 0 < volume s) (hstop : volume s < ⊤)
    (hP : perimeter volume ⊤ s < ⊤) :
    ∃ c₁ > 0, ∃ c₂ > 0, c₁ ≤ c₂ ∧ ∀ z : E,
      c₁ * ‖z‖ ≤ (directionalVariation volume ⊤ (s.indicator 1) z).toReal ∧
      (directionalVariation volume ⊤ (s.indicator 1) z).toReal ≤ c₂ * ‖z‖ := by
  obtain ⟨c₁, hc₁, hc₁_le⟩ := exists_pos_mul_norm_le_toReal_directionalVariation hs hs0 hstop hP
  refine ⟨c₁, hc₁, max (perimeter volume ⊤ s).toReal c₁, lt_max_of_lt_right hc₁,
    le_max_right _ _, fun z ↦ ⟨hc₁_le z, ?_⟩⟩
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top
    (by simpa [perimeter_def] using hP.ne))
    (directionalVariation_le_norm_mul_totalVariationOn volume ⊤ (s.indicator 1) z)
  rw [ENNReal.toReal_mul, toReal_eNorm, ← perimeter_def] at h1
  exact h1.trans (by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z))

end StrictPositivity

end MeasureTheory

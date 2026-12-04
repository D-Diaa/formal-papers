/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_2.ComplexRadon
public import PaperLib.MeasureTheory.Integral.PettisLCS
public import PaperLib.MeasureTheory.Integral.PettisComplexMeasure
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_2.PettisMeasurability
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.VectorMeasure.Integral

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Vector-Valued Measurable and Integrable Functions: Radon, Pettis, and Bochner

This module assembles the foundational theory of complex Radon measures, weak measurability,
weak integrability, and Pettis integration in Hausdorff locally convex topological vector spaces
over `[RCLike 𝕜]` (in particular `ℂ`), together with the comparison between Bochner and Pettis
integration in Banach spaces and the non-normability of infinite-dimensional nuclear spaces.

The supporting modules provide:
- `PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_2.ComplexRadon`: signed and complex Radon
  measures, total-variation regularity equivalence (`isRadon_iff_regular_variation`), total
  variation norm on complex Radon measures (`VectorMeasure.regularSubmodule`), automatic regularity
  on second-countable locally compact Hausdorff spaces, finite positive measures as complex
  measures, and complex scalar integration.
- `PaperLib.MeasureTheory.Integral.PettisLCS` and
  `PaperLib.MeasureTheory.Integral.PettisComplexMeasure`: canonical evaluation map
  `PaperLib.LocallyConvex.evalInAlgebraicBidual` (`ι_E : E → (E')*`), injectivity on Hausdorff
  locally convex `𝕜`-spaces, and positive- and complex-measure weak measurability, weak
  integrability, weak integral in `(E')*`, Pettis integrability, and Pettis integral.
- `PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_2.PettisMeasurability`: Pettis' separable
  measurability theorem over `[RCLike 𝕜]`, non-normability of infinite-dimensional Hausdorff
  nuclear spaces (with the rapidly decreasing `ℓ¹`-Köthe space witness), and the `ℓ²(ℕ, ℂ)`
  weak-vs-strong integrability sharpness counterexample.

This module bridges the supporting modules and proves:
1. **Complex-to-positive comparison**: for a finite positive measure `ν` viewed as a complex
   measure `ν.toComplexMeasure`, weak measurability, weak integrability, the weak integral in
   `(E')*`, Pettis integrability, and the Pettis integral coincide identically with the
   positive-measure notions.
2. **Bochner-to-Pettis comparison**: every Bochner integrable function `f : X → E` into a Banach
   space `E` over `[RCLike 𝕜]` (for positive measures) or `ℂ` (for complex measures, via the
   vector-measure integral `∫ᵛ x, f x ∂[(ContinuousLinearMap.lsmul ℝ ℂ).flip; μ]`) is Pettis
   integrable with the same integral value.
3. **Pettis-to-Bochner coincidence on separable Banach spaces**: by Pettis' separable measurability
   theorem, a weakly measurable function `f : X → E` into a separable Banach space `E` is Bochner
   integrable if and only if it has finite integral `∫⁻ x, ‖f x‖ₑ ∂μ < ∞`, in which case its
   Bochner and Pettis integrals agree; in particular, every continuous compactly supported
   function into a Banach space on a space with a finite-on-compacts Borel measure is both Bochner
   and Pettis integrable with matching integrals.

## Main declarations

- `PaperLib.MeasureTheory.isComplexWeaklyMeasurable_toComplexMeasure_iff`,
  `PaperLib.MeasureTheory.isComplexWeaklyIntegrable_toComplexMeasure_iff`,
  `PaperLib.MeasureTheory.complexWeakIntegralDual_toComplexMeasure`,
  `PaperLib.MeasureTheory.hasComplexPettisIntegral_toComplexMeasure_iff`,
  `PaperLib.MeasureTheory.isComplexPettisIntegrable_toComplexMeasure_iff`,
  `PaperLib.MeasureTheory.complexPettisIntegral_toComplexMeasure`
- `PaperLib.MeasureTheory.Integrable.isLCSWeaklyMeasurable`,
  `PaperLib.MeasureTheory.Integrable.isLCSWeaklyIntegrable`,
  `PaperLib.MeasureTheory.Integrable.weakIntegralDual_apply`,
  `PaperLib.MeasureTheory.Integrable.hasLCSPettisIntegral`,
  `PaperLib.MeasureTheory.Integrable.isLCSPettisIntegrable`,
  `PaperLib.MeasureTheory.lcsPettisIntegral_eq_integral`
- `PaperLib.MeasureTheory.VectorMeasure.complexBochnerIntegral`,
  `PaperLib.MeasureTheory.VectorMeasure.Integrable.isComplexWeaklyMeasurable`,
  `PaperLib.MeasureTheory.VectorMeasure.Integrable.isComplexWeaklyIntegrable`,
  `PaperLib.MeasureTheory.VectorMeasure.Integrable.hasComplexPettisIntegral`,
  `PaperLib.MeasureTheory.VectorMeasure.Integrable.isComplexPettisIntegrable`,
  `PaperLib.MeasureTheory.complexPettisIntegral_eq_complexBochnerIntegral`,
  `PaperLib.MeasureTheory.VectorMeasure.complexBochnerIntegral_toComplexMeasure`
- `PaperLib.MeasureTheory.isLCSWeaklyMeasurable_iff_aestronglyMeasurable_of_separableSpace`,
  `PaperLib.MeasureTheory.isLCSWeaklyMeasurable_iff_aestronglyMeasurable_of_isAESeparablyValued`,
  `PaperLib.MeasureTheory.integrable_iff_isLCSWeaklyMeasurable_and_hasFiniteIntegral`,
  `PaperLib.MeasureTheory.IsLCSWeaklyMeasurable.integrable_and_lcsPettisIntegral_eq_integral`,
  `Continuous.integrable_and_lcsPettisIntegral_eq_integral_of_hasFiniteIntegral`
  (`..._of_hasCompactSupport`, `..._complexPettisIntegral_eq_of_hasFiniteIntegral`,
  `..._of_hasCompactSupport`)
- `PaperLib.MeasureTheory.isLCSPettisIntegrable_harmonicLpTwoSeq_count`,
  `PaperLib.MeasureTheory.lcsPettisIntegral_harmonicLpTwoSeq_count`

## References

- G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed., Wiley, 1999.
- J. Diestel and J. J. Uhl, *Vector Measures*, Mathematical Surveys 15, AMS, 1977.
- F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967.
- S. Lang, *Real and Functional Analysis*, 3rd ed., Springer, 1993.
-/

public section

noncomputable section

open Filter Set TopologicalSpace _root_.MeasureTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Complex-to-positive comparison for finite positive measures -/

section ToComplexMeasureComparison

variable {X E : Type*} [MeasurableSpace X]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- For a finite positive measure `ν`, weak measurability with respect to `ν.toComplexMeasure`
coincides with weak measurability with respect to `ν`. -/
theorem isComplexWeaklyMeasurable_toComplexMeasure_iff {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → E} :
    IsComplexWeaklyMeasurable f ν.toComplexMeasure ↔ IsLCSWeaklyMeasurable ℂ f ν := by
  rw [isComplexWeaklyMeasurable_iff, Measure.variation_toComplexMeasure]

/-- For a finite positive measure `ν`, weak integrability with respect to `ν.toComplexMeasure`
coincides with weak integrability with respect to `ν`. -/
theorem isComplexWeaklyIntegrable_toComplexMeasure_iff {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → E} :
    IsComplexWeaklyIntegrable f ν.toComplexMeasure ↔ IsLCSWeaklyIntegrable ℂ f ν := by
  rw [isComplexWeaklyIntegrable_iff_isLCSWeaklyIntegrable_variation,
    Measure.variation_toComplexMeasure]

/-- For a finite positive measure `ν`, the complex weak integral in `(E')*` against
`ν.toComplexMeasure` coincides with the positive-measure weak integral against `ν`. -/
@[simp]
theorem complexWeakIntegralDual_toComplexMeasure (ν : Measure X) [IsFiniteMeasure ν] (f : X → E) :
    complexWeakIntegralDual f ν.toComplexMeasure = weakIntegralDual ℂ f ν := by
  by_cases hf : IsLCSWeaklyIntegrable ℂ f ν
  · have hfc : IsComplexWeaklyIntegrable f ν.toComplexMeasure :=
      isComplexWeaklyIntegrable_toComplexMeasure_iff.mpr hf
    ext φ
    rw [complexWeakIntegralDual_apply hfc φ, weakIntegralDual_apply hf φ]
    exact ComplexMeasure.scalarIntegral_toComplexMeasure ν (fun x ↦ φ (f x))
  · have hfc : ¬ IsComplexWeaklyIntegrable f ν.toComplexMeasure := by
      rwa [isComplexWeaklyIntegrable_toComplexMeasure_iff]
    rw [complexWeakIntegralDual_eq_zero_of_not hfc, weakIntegralDual_eq_zero_of_not hf]

/-- For a finite positive measure `ν`, existence of a whole-space Pettis integral with respect to
`ν.toComplexMeasure` coincides with existence of a whole-space Pettis integral with respect to
`ν`. -/
theorem hasComplexPettisIntegral_toComplexMeasure_iff {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → E} :
    HasComplexPettisIntegral f ν.toComplexMeasure ↔ HasLCSPettisIntegral ℂ f ν := by
  rw [hasComplexPettisIntegral_iff, hasLCSPettisIntegral_iff,
    isComplexWeaklyIntegrable_toComplexMeasure_iff, complexWeakIntegralDual_toComplexMeasure]

/-- For a finite positive measure `ν`, Pettis integrability with respect to `ν.toComplexMeasure`
coincides with Pettis integrability with respect to `ν`. -/
theorem isComplexPettisIntegrable_toComplexMeasure_iff {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → E} :
    IsComplexPettisIntegrable f ν.toComplexMeasure ↔ IsLCSPettisIntegrable ℂ f ν := by
  rw [isComplexPettisIntegrable_iff, isLCSPettisIntegrable_iff]
  exact forall₂_congr fun _ _ ↦ hasComplexPettisIntegral_toComplexMeasure_iff

/-- For a finite positive measure `ν` and a space `E` with separating continuous dual, the complex
Pettis integral against `ν.toComplexMeasure` coincides with the positive-measure Pettis integral
against `ν`. -/
@[simp]
theorem complexPettisIntegral_toComplexMeasure [SeparatingDual ℂ E] (ν : Measure X)
    [IsFiniteMeasure ν] (f : X → E) :
    complexPettisIntegral f ν.toComplexMeasure = lcsPettisIntegral ℂ f ν := by
  by_cases hf : HasLCSPettisIntegral ℂ f ν
  · have hfc : HasComplexPettisIntegral f ν.toComplexMeasure :=
      hasComplexPettisIntegral_toComplexMeasure_iff.mpr hf
    refine (eq_lcsPettisIntegral_of_forall_apply_eq hf.isLCSWeaklyIntegrable fun φ ↦ ?_)
    rw [apply_complexPettisIntegral hfc φ]
    exact ComplexMeasure.scalarIntegral_toComplexMeasure ν (fun x ↦ φ (f x))
  · have hfc : ¬ HasComplexPettisIntegral f ν.toComplexMeasure := by
      rwa [hasComplexPettisIntegral_toComplexMeasure_iff]
    rw [complexPettisIntegral_eq_zero_of_not hfc, lcsPettisIntegral_eq_zero_of_not hf]

end ToComplexMeasureComparison

/-! ### Bochner-to-Pettis comparison for positive measures -/

section BochnerToPettisPositive

variable {𝕜 X E : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Every Bochner integrable function into a normed `𝕜`-space is weakly measurable. -/
theorem Integrable.isLCSWeaklyMeasurable {f : X → E} (hf : Integrable f μ) :
    IsLCSWeaklyMeasurable 𝕜 f μ := fun φ ↦
  (φ.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable).aemeasurable

/-- Every Bochner integrable function into a normed `𝕜`-space is weakly integrable. -/
theorem Integrable.isLCSWeaklyIntegrable {f : X → E} (hf : Integrable f μ) :
    IsLCSWeaklyIntegrable 𝕜 f μ :=
  fun φ ↦ φ.integrable_comp hf

/-- For a Bochner integrable function into a Banach space `E` over `[RCLike 𝕜]`, evaluating the
weak integral functional `weakIntegralDual 𝕜 f μ` at `φ ∈ E'` gives `φ (∫ x, f x ∂μ)`. -/
theorem Integrable.weakIntegralDual_apply [NormedSpace ℝ E] [CompleteSpace E] {f : X → E}
    (hf : Integrable f μ) (φ : StrongDual 𝕜 E) :
    weakIntegralDual 𝕜 f μ φ = φ (∫ x, f x ∂μ) := by
  rw [PaperLib.MeasureTheory.weakIntegralDual_apply (Integrable.isLCSWeaklyIntegrable hf) φ]
  exact φ.integral_comp_comm hf

/-- Every Bochner integrable function into a Banach space `E` over `[RCLike 𝕜]` has a whole-space
Pettis integral. -/
theorem Integrable.hasLCSPettisIntegral [NormedSpace ℝ E] [CompleteSpace E] {f : X → E}
    (hf : Integrable f μ) : HasLCSPettisIntegral 𝕜 f μ := by
  rw [hasLCSPettisIntegral_iff_exists]
  exact ⟨Integrable.isLCSWeaklyIntegrable hf, ∫ x, f x ∂μ,
    fun φ ↦ (φ.integral_comp_comm hf).symm⟩

/-- Every Bochner integrable function into a Banach space `E` over `[RCLike 𝕜]` is Pettis
integrable. -/
theorem Integrable.isLCSPettisIntegrable [NormedSpace ℝ E] [CompleteSpace E] {f : X → E}
    (hf : Integrable f μ) : IsLCSPettisIntegrable 𝕜 f μ :=
  fun _ hs ↦ Integrable.hasLCSPettisIntegral (hf.indicator hs)

/-- For a Bochner integrable function into a Banach space `E` over `[RCLike 𝕜]`, the Pettis
integral coincides with the Bochner integral. -/
@[simp, grind =]
theorem lcsPettisIntegral_eq_integral [NormedSpace ℝ E] [CompleteSpace E] {f : X → E}
    (hf : Integrable f μ) : lcsPettisIntegral 𝕜 f μ = ∫ x, f x ∂μ :=
  (eq_lcsPettisIntegral_of_forall_apply_eq (Integrable.isLCSWeaklyIntegrable hf)
    fun φ ↦ (φ.integral_comp_comm hf).symm).symm

end BochnerToPettisPositive

/-! ### Bochner-to-Pettis comparison for complex measures -/

section BochnerToPettisComplex

variable {X E : Type*} [MeasurableSpace X] {μ : ComplexMeasure X}
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Bochner-type vector-measure integral of a function `f : X → E` into a complex normed space
against a complex measure `μ`, using the bilinear scalar-multiplication pairing `(v, c) ↦ c • v`.
This agrees with `∫ x, f x ∂ν` when `μ = ν.toComplexMeasure`. -/
@[expose]
def VectorMeasure.complexBochnerIntegral [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (μ : ComplexMeasure X) (f : X → E) : E :=
  ∫ᵛ x, f x ∂[(ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] E →L[ℝ] E).flip; μ]

/-- Definitional formula for `VectorMeasure.complexBochnerIntegral`. -/
theorem VectorMeasure.complexBochnerIntegral_def [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (μ : ComplexMeasure X) (f : X → E) :
    VectorMeasure.complexBochnerIntegral μ f =
      ∫ᵛ x, f x ∂[(ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] E →L[ℝ] E).flip; μ] :=
  rfl

/-- Applying a continuous `ℂ`-linear functional `φ : StrongDual ℂ E` commutes with the complex
vector-measure Bochner integral `VectorMeasure.complexBochnerIntegral`. -/
theorem VectorMeasure.apply_complexBochnerIntegral [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [CompleteSpace E] {f : X → E} (hf : μ.Integrable f) (φ : StrongDual ℂ E) :
    φ (VectorMeasure.complexBochnerIntegral μ f) = μ.scalarIntegral (fun x ↦ φ (f x)) := by
  let φℝ : E →L[ℝ] ℂ := φ.restrictScalars ℝ
  have hcomp :
      ((ContinuousLinearMap.compL ℝ ℂ E ℂ φℝ).comp
        (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] E →L[ℝ] E).flip) =
        (ContinuousLinearMap.mul ℝ ℂ).comp φℝ := by
    ext v c
    change φ (c • v) = φ v * c
    rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]
  rw [VectorMeasure.complexBochnerIntegral_def, ComplexMeasure.scalarIntegral_def]
  change φℝ (∫ᵛ x, f x ∂[(ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] E →L[ℝ] E).flip; μ]) =
    ∫ᵛ x, φℝ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
  rw [_root_.MeasureTheory.VectorMeasure.continuousLinearMap_apply_integral hf,
    _root_.MeasureTheory.VectorMeasure.integral_continuousLinearMap_comp hf, hcomp]

/-- Every function integrable against the variation of a complex measure `μ` is weakly measurable
with respect to `μ`. -/
theorem VectorMeasure.Integrable.isComplexWeaklyMeasurable {f : X → E} (hf : μ.Integrable f) :
    IsComplexWeaklyMeasurable f μ :=
  (PaperLib.MeasureTheory.Integrable.isLCSWeaklyMeasurable (𝕜 := ℂ) hf)

/-- Every function integrable against the variation of a complex measure `μ` is weakly integrable
with respect to `μ`. -/
theorem VectorMeasure.Integrable.isComplexWeaklyIntegrable {f : X → E} (hf : μ.Integrable f) :
    IsComplexWeaklyIntegrable f μ :=
  isComplexWeaklyIntegrable_iff_isLCSWeaklyIntegrable_variation.mpr
    (PaperLib.MeasureTheory.Integrable.isLCSWeaklyIntegrable (𝕜 := ℂ) hf)

/-- Every function integrable against the variation of a complex measure `μ` into a complex Banach
space `E` has a whole-space Pettis integral with respect to `μ`. -/
theorem VectorMeasure.Integrable.hasComplexPettisIntegral [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [CompleteSpace E] {f : X → E} (hf : μ.Integrable f) :
    HasComplexPettisIntegral f μ := by
  rw [hasComplexPettisIntegral_iff_exists]
  exact ⟨VectorMeasure.Integrable.isComplexWeaklyIntegrable hf,
    VectorMeasure.complexBochnerIntegral μ f,
    fun φ ↦ VectorMeasure.apply_complexBochnerIntegral hf φ⟩

/-- Every function integrable against the variation of a complex measure `μ` into a complex Banach
space `E` is Pettis integrable with respect to `μ`. -/
theorem VectorMeasure.Integrable.isComplexPettisIntegrable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [CompleteSpace E] {f : X → E} (hf : μ.Integrable f) :
    IsComplexPettisIntegrable f μ :=
  fun _ hs ↦ VectorMeasure.Integrable.hasComplexPettisIntegral (hf.indicator hs)

/-- For a function integrable against the variation of a complex measure `μ` into a complex Banach
space `E`, the complex Pettis integral coincides with the complex vector-measure Bochner
integral. -/
@[simp, grind =]
theorem complexPettisIntegral_eq_complexBochnerIntegral [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [CompleteSpace E] {f : X → E} (hf : μ.Integrable f) :
    complexPettisIntegral f μ = VectorMeasure.complexBochnerIntegral μ f :=
  (eq_complexPettisIntegral_of_forall_apply_eq
    (VectorMeasure.Integrable.isComplexWeaklyIntegrable hf)
    fun φ ↦ VectorMeasure.apply_complexBochnerIntegral hf φ).symm

/-- For a finite positive measure `ν` viewed as a complex measure `ν.toComplexMeasure`,
`VectorMeasure.complexBochnerIntegral` coincides with the standard Bochner integral `∫ x, f x ∂ν`
on every Bochner integrable function into a complex Banach space. -/
theorem VectorMeasure.complexBochnerIntegral_toComplexMeasure [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E] (ν : Measure X) [IsFiniteMeasure ν] {f : X → E}
    (hf : Integrable f ν) :
    VectorMeasure.complexBochnerIntegral ν.toComplexMeasure f = ∫ x, f x ∂ν := by
  have hfc : ν.toComplexMeasure.Integrable f :=
    (Measure.integrable_toComplexMeasure_iff ν).mpr hf
  calc
    VectorMeasure.complexBochnerIntegral ν.toComplexMeasure f
      = complexPettisIntegral f ν.toComplexMeasure :=
        (complexPettisIntegral_eq_complexBochnerIntegral hfc).symm
    _ = lcsPettisIntegral ℂ f ν :=
        complexPettisIntegral_toComplexMeasure ν f
    _ = ∫ x, f x ∂ν :=
        lcsPettisIntegral_eq_integral hf

end BochnerToPettisComplex

/-! ### Pettis-to-Bochner coincidence on separable Banach spaces -/

section SeparableBanachCoincidence

variable {𝕜 X E : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Pettis' separable measurability bridge**: for an a.e. separably valued map `f : X → E` into a
normed `𝕜`-space, LCS weak measurability is equivalent to `μ`-a.e. strong measurability. -/
theorem isLCSWeaklyMeasurable_iff_aestronglyMeasurable_of_isAESeparablyValued {f : X → E}
    (hsep : IsAESeparablyValued f μ) :
    IsLCSWeaklyMeasurable 𝕜 f μ ↔ AEStronglyMeasurable f μ := by
  rw [aestronglyMeasurable_iff_isAESeparablyValued_and_forall_aemeasurable (𝕜 := 𝕜),
    isLCSWeaklyMeasurable_iff, and_iff_right hsep]

/-- **Pettis' separable measurability bridge**: into a separable normed `𝕜`-space `E`, LCS weak
measurability is equivalent to `μ`-a.e. strong measurability. -/
theorem isLCSWeaklyMeasurable_iff_aestronglyMeasurable_of_separableSpace [SeparableSpace E]
    {f : X → E} :
    IsLCSWeaklyMeasurable 𝕜 f μ ↔ AEStronglyMeasurable f μ :=
  (aestronglyMeasurable_iff_forall_aemeasurable_of_separableSpace (𝕜 := 𝕜)).symm

/-- Into a separable normed `𝕜`-space `E`, Bochner integrability is equivalent to LCS weak
measurability together with finite upper norm integral `∫⁻ x, ‖f x‖ₑ ∂μ < ∞`. -/
theorem integrable_iff_isLCSWeaklyMeasurable_and_hasFiniteIntegral [SeparableSpace E] {f : X → E} :
    Integrable f μ ↔ IsLCSWeaklyMeasurable 𝕜 f μ ∧ HasFiniteIntegral f μ :=
  integrable_iff_forall_aemeasurable_and_hasFiniteIntegral (𝕜 := 𝕜)

/-- Into a separable Banach space `E` over `[RCLike 𝕜]`, every weakly measurable map with
`HasFiniteIntegral f μ` is both Bochner and Pettis integrable, and the two integrals coincide. -/
theorem IsLCSWeaklyMeasurable.integrable_and_lcsPettisIntegral_eq_integral [NormedSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E] {f : X → E} (hwm : IsLCSWeaklyMeasurable 𝕜 f μ)
    (hfin : HasFiniteIntegral f μ) :
    Integrable f μ ∧ IsLCSPettisIntegrable 𝕜 f μ ∧ lcsPettisIntegral 𝕜 f μ = ∫ x, f x ∂μ := by
  have hint : Integrable f μ :=
    integrable_iff_isLCSWeaklyMeasurable_and_hasFiniteIntegral.mpr ⟨hwm, hfin⟩
  exact ⟨hint, Integrable.isLCSPettisIntegrable hint, lcsPettisIntegral_eq_integral hint⟩

/-- Every continuous function into a separable Banach space `E` over `[RCLike 𝕜]` on a topological
measure space with open sets measurable and `HasFiniteIntegral f μ` is both Bochner and Pettis
integrable, with matching integrals. -/
theorem Continuous.integrable_and_lcsPettisIntegral_eq_integral_of_hasFiniteIntegral
    [TopologicalSpace X] [OpensMeasurableSpace X] [NormedSpace ℝ E] [CompleteSpace E]
    [SeparableSpace E] {f : X → E} (hf : Continuous f) (hfin : HasFiniteIntegral f μ) :
    Integrable f μ ∧ IsLCSPettisIntegrable 𝕜 f μ ∧ lcsPettisIntegral 𝕜 f μ = ∫ x, f x ∂μ :=
  (PaperLib.MeasureTheory.Continuous.isLCSWeaklyMeasurable (𝕜 := 𝕜) hf
    μ).integrable_and_lcsPettisIntegral_eq_integral hfin

/-- Every continuous compactly supported function into a Banach space `E` over `[RCLike 𝕜]` on a
space with a finite-on-compacts Borel measure (in particular any Radon measure on a locally compact
Hausdorff space) is both Bochner and Pettis integrable, with matching integrals. -/
theorem Continuous.integrable_and_lcsPettisIntegral_eq_integral_of_hasCompactSupport
    [TopologicalSpace X] [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]
    [NormedSpace ℝ E] [CompleteSpace E] {f : X → E}
    (hf : Continuous f) (hcf : HasCompactSupport f) :
    Integrable f μ ∧ IsLCSPettisIntegrable 𝕜 f μ ∧ lcsPettisIntegral 𝕜 f μ = ∫ x, f x ∂μ := by
  have hint : Integrable f μ := hf.integrable_of_hasCompactSupport hcf
  exact ⟨hint, Integrable.isLCSPettisIntegrable hint, lcsPettisIntegral_eq_integral hint⟩

/-- Every continuous function into a separable complex Banach space `E` with
`HasFiniteIntegral f μ.variation` (against a complex Borel measure `μ`) is both complex-Bochner and
complex-Pettis integrable, and the two integrals coincide. -/
theorem Continuous.integrable_and_complexPettisIntegral_eq_of_hasFiniteIntegral
    {E' : Type*} [TopologicalSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedSpace ℝ E'] [IsScalarTower ℝ ℂ E']
    [CompleteSpace E'] [SeparableSpace E'] {μ : ComplexMeasure X} {f : X → E'}
    (hf : Continuous f) (hfin : HasFiniteIntegral f μ.variation) :
    μ.Integrable f ∧ IsComplexPettisIntegrable f μ ∧
      complexPettisIntegral f μ = VectorMeasure.complexBochnerIntegral μ f := by
  have hwm : IsLCSWeaklyMeasurable ℂ f μ.variation :=
    PaperLib.MeasureTheory.Continuous.isLCSWeaklyMeasurable (𝕜 := ℂ) hf μ.variation
  have hint : μ.Integrable f :=
    integrable_iff_isLCSWeaklyMeasurable_and_hasFiniteIntegral.mpr ⟨hwm, hfin⟩
  exact ⟨hint, VectorMeasure.Integrable.isComplexPettisIntegrable hint,
    complexPettisIntegral_eq_complexBochnerIntegral hint⟩

/-- Every continuous compactly supported function into a complex Banach space `E'` against a
complex Borel measure `μ` (whose variation is finite, hence finite on compacts) is both
complex-Bochner and complex-Pettis integrable, with matching integrals. -/
theorem Continuous.integrable_and_complexPettisIntegral_eq_of_hasCompactSupport
    {E' : Type*} [TopologicalSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedSpace ℝ E'] [IsScalarTower ℝ ℂ E']
    [CompleteSpace E'] {μ : ComplexMeasure X} {f : X → E'}
    (hf : Continuous f) (hcf : HasCompactSupport f) :
    μ.Integrable f ∧ IsComplexPettisIntegrable f μ ∧
      complexPettisIntegral f μ = VectorMeasure.complexBochnerIntegral μ f := by
  have hint : μ.Integrable f := hf.integrable_of_hasCompactSupport hcf
  exact ⟨hint, VectorMeasure.Integrable.isComplexPettisIntegrable hint,
    complexPettisIntegral_eq_complexBochnerIntegral hint⟩

end SeparableBanachCoincidence

/-! ### Sharpness and non-vacuity witnesses -/

section Witnesses

/-- On the discrete locally compact second-countable space `ℕ` with counting measure, the sequence
`harmonicLpTwoSeq : ℕ → lp (fun _ : ℕ ↦ ℂ) 2` is Pettis integrable. -/
theorem isLCSPettisIntegrable_harmonicLpTwoSeq_count :
    IsLCSPettisIntegrable ℂ harmonicLpTwoSeq Measure.count := by
  classical
  intro s hs
  let limit_s : lp (fun _ : ℕ ↦ ℂ) 2 :=
    ⟨fun n ↦ if n ∈ s then ((n : ℂ) + 1)⁻¹ else 0, by
      refine harmonicLpTwoLimit.2.mono' fun n ↦ ?_
      split_ifs <;> simp [harmonicLpTwoLimit_apply]⟩
  have hsum_s : HasSum (s.indicator harmonicLpTwoSeq) limit_s := by
    have h := lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) limit_s
    refine h.congr_fun fun n ↦ ?_
    ext m
    by_cases hmn : m = n
    · subst hmn
      by_cases hns : m ∈ s <;> simp [harmonicLpTwoSeq, limit_s, hns]
    · by_cases hns : n ∈ s <;> simp [harmonicLpTwoSeq, limit_s, hns, Pi.single_eq_of_ne hmn]
  have hwi : IsLCSWeaklyIntegrable ℂ (s.indicator harmonicLpTwoSeq) Measure.count :=
    (isLCSWeaklyIntegrable_iff.mpr integrable_apply_harmonicLpTwoSeq_count).indicator hs
  refine hasLCSPettisIntegral_iff_exists.mpr ⟨hwi, limit_s, fun φ ↦ ?_⟩
  rw [integral_countable (hwi φ)]
  have hreal : ∀ n : ℕ, (Measure.count : Measure ℕ).real {n} = 1 := fun n ↦ by
    rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one]
  simp_rw [hreal, one_smul]
  exact (φ.hasSum hsum_s).tsum_eq.symm

/-- The Pettis integral of `harmonicLpTwoSeq` against counting measure on `ℕ` is
`harmonicLpTwoLimit`. -/
theorem lcsPettisIntegral_harmonicLpTwoSeq_count :
    lcsPettisIntegral ℂ harmonicLpTwoSeq Measure.count = harmonicLpTwoLimit := by
  have hwi : IsLCSWeaklyIntegrable ℂ harmonicLpTwoSeq Measure.count :=
    isLCSWeaklyIntegrable_iff.mpr integrable_apply_harmonicLpTwoSeq_count
  exact (eq_lcsPettisIntegral_of_forall_apply_eq hwi
    fun φ ↦ (integral_apply_harmonicLpTwoSeq_count φ).symm).symm

/-- **Sharpness witness (Pettis vs. Bochner on a separable Hilbert space)**: on the locally compact
second-countable Radon space `(ℕ, Measure.count)`, `harmonicLpTwoSeq` is continuous and valued in
the separable complex Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2`, is Pettis integrable with nonzero
Pettis integral `harmonicLpTwoLimit`, yet is not Bochner integrable. Thus continuous + weakly
integrable into a separable Banach space does not automatically imply Bochner integrability
without `HasFiniteIntegral`. -/
private theorem harmonicLpTwoSeq_pettis_not_bochner_witness :
    Continuous harmonicLpTwoSeq ∧
      IsLCSPettisIntegrable ℂ harmonicLpTwoSeq Measure.count ∧
      lcsPettisIntegral ℂ harmonicLpTwoSeq Measure.count = harmonicLpTwoLimit ∧
      harmonicLpTwoLimit ≠ 0 ∧
      ¬ Integrable harmonicLpTwoSeq Measure.count :=
  ⟨continuous_of_discreteTopology, isLCSPettisIntegrable_harmonicLpTwoSeq_count,
    lcsPettisIntegral_harmonicLpTwoSeq_count, harmonicLpTwoLimit_ne_zero,
    not_integrable_harmonicLpTwoSeq_count⟩

/-- **Non-vacuity witness in an infinite-dimensional non-normable nuclear Fréchet space**: the
rapidly decreasing `ℓ¹`-Köthe space `s(ℂ) = KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
rapidlyDecreasingMatrix` is nuclear, Fréchet, infinite-dimensional, and non-normable, and the
constant function with value `e₀` integrates against the complex Radon measure
`ComplexMeasure.diracSumWitness = i · δ₀ + δ₁` on `ℝ` to `(1 + i) • e₀ ≠ 0`. -/
private theorem rapidlyDecreasing_complexPettis_witness :
    let E := KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix
    let e₀ : E := KoetheSpace.single ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix 0
    IsNuclearSpace ℂ E ∧
      IsFrechetSpace ℂ E ∧
      ¬ IsNormableSpace ℂ E ∧
      ComplexMeasure.diracSumWitness.IsRadon ∧
      IsComplexPettisIntegrable (fun _ : ℝ ↦ e₀) ComplexMeasure.diracSumWitness ∧
      complexPettisIntegral (fun _ : ℝ ↦ e₀) ComplexMeasure.diracSumWitness =
        (1 + Complex.I : ℂ) • e₀ ∧
      (1 + Complex.I : ℂ) • e₀ ≠ 0 := by
  intro E e₀
  obtain ⟨-, hnuc, hfr, -⟩ :=
    KoetheSpace.isNuclearSpace_rapidlyDecreasing ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
  have hnonnorm : ¬ IsNormableSpace ℂ E :=
    KoetheSpace.not_isNormableSpace_rapidlyDecreasing ℂ
  have hrad : ComplexMeasure.diracSumWitness.IsRadon :=
    ComplexMeasure.isRadon_diracSumWitness
  have hpettis : IsComplexPettisIntegrable (fun _ : ℝ ↦ e₀) ComplexMeasure.diracSumWitness :=
    isComplexPettisIntegrable_const e₀ ComplexMeasure.diracSumWitness
  have hmu_univ : ComplexMeasure.diracSumWitness Set.univ = 1 + Complex.I := by
    rw [ComplexMeasure.diracSumWitness_def, add_apply, smul_apply,
      _root_.MeasureTheory.VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ _),
      _root_.MeasureTheory.VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ _)]
    simp [add_comm]
  have hsep : SeparatingDual ℂ E := by
    have : T2Space E := hfr.t2Space
    have : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup ℂ E
    have : LocallyConvexSpace ℝ E :=
      (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
    exact PaperLib.LocallyConvex.separatingDual_of_locallyConvex
  have hval :
      complexPettisIntegral (fun _ : ℝ ↦ e₀) ComplexMeasure.diracSumWitness =
        (1 + Complex.I : ℂ) • e₀ := by
    rw [complexPettisIntegral_const e₀ ComplexMeasure.diracSumWitness, hmu_univ]
  have hne : (1 + Complex.I : ℂ) • e₀ ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun z : E ↦ z 0) h0
    have h1I : (1 + Complex.I : ℂ) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
    change (1 + Complex.I : ℂ) * e₀ 0 = 0 at hcoord
    rw [KoetheSpace.single_apply_self, mul_one] at hcoord
    exact h1I hcoord
  exact ⟨hnuc, hfr, hnonnorm, hrad, hpettis, hval, hne⟩

/-- **Non-vacuity witness for Bochner–Pettis coincidence against a complex Radon measure**: the
constant vector `lp.single 2 0 (1 : ℂ)` in `lp (fun _ : ℕ ↦ ℂ) 2` integrated against
`ComplexMeasure.intervalDensityWitness = (1 + i) · λ|_{[0,1]}` is both complex-Bochner and
complex-Pettis integrable, with common integral `(1 + i) • lp.single 2 0 1 ≠ 0`. -/
private theorem intervalDensity_bochner_pettis_witness :
    let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
    ComplexMeasure.intervalDensityWitness.IsRadon ∧
      ComplexMeasure.intervalDensityWitness.Integrable (fun _ : ℝ ↦ e₀) ∧
      IsComplexPettisIntegrable (fun _ : ℝ ↦ e₀) ComplexMeasure.intervalDensityWitness ∧
      complexPettisIntegral (fun _ : ℝ ↦ e₀) ComplexMeasure.intervalDensityWitness =
        VectorMeasure.complexBochnerIntegral ComplexMeasure.intervalDensityWitness
          (fun _ : ℝ ↦ e₀) ∧
      complexPettisIntegral (fun _ : ℝ ↦ e₀) ComplexMeasure.intervalDensityWitness =
        (1 + Complex.I : ℂ) • e₀ ∧
      (1 + Complex.I : ℂ) • e₀ ≠ 0 := by
  intro e₀
  have hrad : ComplexMeasure.intervalDensityWitness.IsRadon :=
    ComplexMeasure.isRadon_intervalDensityWitness
  have hint : ComplexMeasure.intervalDensityWitness.Integrable (fun _ : ℝ ↦ e₀) :=
    integrable_const e₀
  have hpettis : IsComplexPettisIntegrable (fun _ : ℝ ↦ e₀)
      ComplexMeasure.intervalDensityWitness :=
    VectorMeasure.Integrable.isComplexPettisIntegrable hint
  have heq_boch :
      complexPettisIntegral (fun _ : ℝ ↦ e₀) ComplexMeasure.intervalDensityWitness =
        VectorMeasure.complexBochnerIntegral ComplexMeasure.intervalDensityWitness
          (fun _ : ℝ ↦ e₀) :=
    complexPettisIntegral_eq_complexBochnerIntegral hint
  have hmu_univ : ComplexMeasure.intervalDensityWitness Set.univ = 1 + Complex.I := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Icc]⟩
    rw [ComplexMeasure.intervalDensityWitness_def,
      withDensityᵥ_apply (integrable_const _) MeasurableSet.univ]
    simp
  have hval :
      complexPettisIntegral (fun _ : ℝ ↦ e₀) ComplexMeasure.intervalDensityWitness =
        (1 + Complex.I : ℂ) • e₀ := by
    rw [complexPettisIntegral_const e₀ ComplexMeasure.intervalDensityWitness, hmu_univ]
  have hne : (1 + Complex.I : ℂ) • e₀ ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z 0) h0
    have h1I : (1 + Complex.I : ℂ) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
    simp [e₀, h1I] at hcoord
  exact ⟨hrad, hint, hpettis, heq_boch, hval, hne⟩

end Witnesses

end PaperLib.MeasureTheory

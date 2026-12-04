/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.VectorMeasure.Variation.Regular
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Complex Radon measures, total variation norm, and scalar integration

A signed Borel measure `σ` is called Radon (`MeasureTheory.SignedMeasure.IsRadon`) when the
positive and negative parts of its Jordan decomposition are regular measures. On an `R₁` Borel
space this coincides with regularity of `σ.variation` (equivalently `σ.totalVariation`).

A complex Borel measure `μ` is called Radon (`MeasureTheory.ComplexMeasure.IsRadon`) when both
`μ.re` and `μ.im` are signed Radon measures. On an `R₁` Borel space this coincides with
regularity of `μ.variation` and therefore with membership in `VectorMeasure.regularSubmodule X ℂ`.
In particular, complex Radon measures form a `ℂ`-linear subspace containing all complex Dirac
measures, and on a second-countable locally compact Hausdorff space every finite-on-compacts
Borel measure (hence every signed or complex Borel measure) is automatically Radon.

We also provide the total variation norm `MeasureTheory.ComplexMeasure.totalVariationNorm`, the
embedding `MeasureTheory.Measure.toComplexMeasure` of finite positive measures as complex
measures, the complex scalar integral `MeasureTheory.ComplexMeasure.scalarIntegral`, and concrete
non-vacuity witnesses on `ℝ` (`MeasureTheory.ComplexMeasure.diracSumWitness` and
`MeasureTheory.ComplexMeasure.intervalDensityWitness`).

## Main declarations

* `MeasureTheory.SignedMeasure.IsRadon`,
  `MeasureTheory.SignedMeasure.isRadon_iff_regular_variation`,
  `MeasureTheory.SignedMeasure.isRadon_iff_regular_totalVariation`: signed Radon measures and their
  variation characterization.
* `MeasureTheory.ComplexMeasure.IsRadon`,
  `MeasureTheory.ComplexMeasure.isRadon_iff_regular_variation`,
  `MeasureTheory.ComplexMeasure.isRadon_iff_mem_regularSubmodule`: complex Radon measures and
  identification with `VectorMeasure.regularSubmodule X ℂ`.
* `MeasureTheory.ComplexMeasure.totalVariationNorm`: total variation norm `‖μ‖ = |μ|(X)` on complex
  measures and its normed-space inequalities.
* `MeasureTheory.Measure.regular_of_locallyCompact_secondCountable`,
  `MeasureTheory.SignedMeasure.isRadon_of_locallyCompact_secondCountable`,
  `MeasureTheory.ComplexMeasure.isRadon_of_locallyCompact_secondCountable`,
  `MeasureTheory.ComplexMeasure.mem_regularSubmodule_of_locallyCompact_secondCountable`: automatic
  regularity on second-countable locally compact Hausdorff spaces.
* `MeasureTheory.Measure.toComplexMeasure`: canonical embedding of a finite positive measure as a
  complex measure.
* `MeasureTheory.ComplexMeasure.scalarIntegral`: integration of `ℂ`-valued functions against a
  complex measure via `ContinuousLinearMap.mul ℝ ℂ`.
* `MeasureTheory.ComplexMeasure.diracSumWitness`,
  `MeasureTheory.ComplexMeasure.intervalDensityWitness`: concrete nontrivial complex Radon
  measures on `ℝ` with computed total variation norms.

## Source correspondence

Standard complex Radon measure foundations (G. B. Folland, *Real Analysis: Modern Techniques and
Their Applications*, 2nd ed., Wiley, 1999).
-/

@[expose] public section

noncomputable section

open Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Signed Radon measures -/

namespace SignedMeasure

section Def

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- A signed measure is Radon when both the positive and negative parts of its Jordan
decomposition are regular measures. -/
def IsRadon (σ : SignedMeasure X) : Prop :=
  σ.toJordanDecomposition.posPart.Regular ∧ σ.toJordanDecomposition.negPart.Regular

@[simp, grind =]
theorem isRadon_iff (σ : SignedMeasure X) :
    σ.IsRadon ↔
      σ.toJordanDecomposition.posPart.Regular ∧ σ.toJordanDecomposition.negPart.Regular :=
  Iff.rfl

end Def

section Regularity

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [R1Space X]

/-- On an `R₁` Borel space, a signed measure is Radon if and only if its variation is a regular
measure. -/
theorem isRadon_iff_regular_variation (σ : SignedMeasure X) :
    σ.IsRadon ↔ σ.variation.Regular := by
  rw [isRadon_iff, ← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation]
  set μp := σ.toJordanDecomposition.posPart
  set μn := σ.toJordanDecomposition.negPart
  constructor
  · rintro ⟨hp, hn⟩
    have : Measure.OuterRegular (μp + μn) := Measure.OuterRegular.add
    exact ⟨Measure.InnerRegularWRT.add (fun _ _ ↦ IsCompact.union)
      Measure.Regular.innerRegular Measure.Regular.innerRegular⟩
  · intro hreg
    have hp : μp ≪ μp + μn := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
    have hn : μn ≪ μp + μn := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
    exact ⟨hp.regular, hn.regular⟩

/-- On an `R₁` Borel space, a signed measure is Radon if and only if its Hahn–Jordan total
variation is a regular measure. -/
theorem isRadon_iff_regular_totalVariation (σ : SignedMeasure X) :
    σ.IsRadon ↔ σ.totalVariation.Regular := by
  rw [SignedMeasure.totalVariation_eq_variation, isRadon_iff_regular_variation]

end Regularity

end SignedMeasure

/-! ### Complex Radon measures -/

namespace ComplexMeasure

section Def

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- A complex measure is Radon when both its real and imaginary parts are signed Radon
measures. -/
def IsRadon (μ : ComplexMeasure X) : Prop :=
  μ.re.IsRadon ∧ μ.im.IsRadon

@[simp, grind =]
theorem isRadon_iff (μ : ComplexMeasure X) :
    μ.IsRadon ↔ μ.re.IsRadon ∧ μ.im.IsRadon :=
  Iff.rfl

end Def

section Regularity

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [R1Space X]

/-- On an `R₁` Borel space, a complex measure is Radon if and only if its variation is a regular
measure. -/
theorem isRadon_iff_regular_variation (μ : ComplexMeasure X) :
    μ.IsRadon ↔ μ.variation.Regular := by
  rw [isRadon_iff, SignedMeasure.isRadon_iff_regular_variation,
    SignedMeasure.isRadon_iff_regular_variation]
  constructor
  · rintro ⟨hre, him⟩
    have hre' : (VectorMeasure.scalarMeasureOfReal μ.re : ComplexMeasure X).variation.Regular := by
      rwa [VectorMeasure.variation_scalarMeasureOfReal]
    have him' : (VectorMeasure.scalarMeasureOfReal μ.im : ComplexMeasure X).variation.Regular := by
      rwa [VectorMeasure.variation_scalarMeasureOfReal]
    have hI :
        (Complex.I • (VectorMeasure.scalarMeasureOfReal μ.im : ComplexMeasure X)).variation.Regular
          :=
      VectorMeasure.regular_variation_smul
    have hsum := VectorMeasure.regular_variation_add
      (μ := (VectorMeasure.scalarMeasureOfReal μ.re : ComplexMeasure X))
      (ν := Complex.I • (VectorMeasure.scalarMeasureOfReal μ.im : ComplexMeasure X))
    have hrec :
        (VectorMeasure.scalarMeasureOfReal μ.re : ComplexMeasure X) +
          Complex.I • (VectorMeasure.scalarMeasureOfReal μ.im : ComplexMeasure X) = μ := by
      simpa [VectorMeasure.scalarMeasureRealPart_eq_re, VectorMeasure.scalarMeasureImagPart_eq_im]
        using VectorMeasure.scalarMeasureOfReal_realPart_add_I_smul_imagPart (𝕜 := ℂ) μ
    rwa [hrec] at hsum
  · intro hreg
    have hre_le : μ.re.variation ≤ μ.variation := by
      simpa [VectorMeasure.scalarMeasureRealPart_eq_re] using
        VectorMeasure.variation_scalarMeasureRealPart_le (𝕜 := ℂ) μ
    have him_le : μ.im.variation ≤ μ.variation := by
      simpa [VectorMeasure.scalarMeasureImagPart_eq_im] using
        VectorMeasure.variation_scalarMeasureImagPart_le (𝕜 := ℂ) μ
    exact ⟨(Measure.absolutelyContinuous_of_le hre_le).regular,
      (Measure.absolutelyContinuous_of_le him_le).regular⟩

/-- On an `R₁` Borel space, a complex measure is Radon if and only if it belongs to
`VectorMeasure.regularSubmodule X ℂ`. -/
theorem isRadon_iff_mem_regularSubmodule (μ : ComplexMeasure X) :
    μ.IsRadon ↔ μ ∈ VectorMeasure.regularSubmodule X ℂ := by
  rw [VectorMeasure.mem_regularSubmodule, isRadon_iff_regular_variation]

/-- The zero complex measure is Radon. -/
theorem isRadon_zero : (0 : ComplexMeasure X).IsRadon := by
  rw [isRadon_iff_mem_regularSubmodule]
  exact Submodule.zero_mem _

/-- The sum of two complex Radon measures is Radon. -/
theorem IsRadon.add {μ ν : ComplexMeasure X} (hμ : μ.IsRadon) (hν : ν.IsRadon) :
    (μ + ν).IsRadon := by
  rw [isRadon_iff_mem_regularSubmodule] at hμ hν ⊢
  exact Submodule.add_mem _ hμ hν

/-- The negation of a complex Radon measure is Radon. -/
theorem IsRadon.neg {μ : ComplexMeasure X} (hμ : μ.IsRadon) : (-μ).IsRadon := by
  rw [isRadon_iff_mem_regularSubmodule] at hμ ⊢
  exact Submodule.neg_mem _ hμ

/-- The difference of two complex Radon measures is Radon. -/
theorem IsRadon.sub {μ ν : ComplexMeasure X} (hμ : μ.IsRadon) (hν : ν.IsRadon) :
    (μ - ν).IsRadon := by
  rw [isRadon_iff_mem_regularSubmodule] at hμ hν ⊢
  exact Submodule.sub_mem _ hμ hν

/-- A complex scalar multiple of a complex Radon measure is Radon. -/
theorem IsRadon.smul {μ : ComplexMeasure X} (c : ℂ) (hμ : μ.IsRadon) : (c • μ).IsRadon := by
  rw [isRadon_iff_mem_regularSubmodule] at hμ ⊢
  exact Submodule.smul_mem _ c hμ

/-- Every complex Dirac measure `c • δₓ` is Radon on an `R₁` Borel space. -/
theorem isRadon_dirac (x : X) (c : ℂ) : IsRadon (VectorMeasure.dirac x c) := by
  rw [isRadon_iff_regular_variation, VectorMeasure.variation_dirac, eNorm_eq_nnNorm,
    Measure.coe_nnreal_smul]
  infer_instance

end Regularity

/-! ### Total variation norm -/

section TotalVariationNorm

variable {X : Type*} [MeasurableSpace X]

/-- The total variation norm `|μ|(X)` of a complex measure. -/
def totalVariationNorm (μ : ComplexMeasure X) : ℝ :=
  μ.variation.real univ

/-- Definitional equation for `ComplexMeasure.totalVariationNorm`. -/
theorem totalVariationNorm_def (μ : ComplexMeasure X) :
    μ.totalVariationNorm = μ.variation.real univ :=
  rfl

/-- The total variation norm is nonnegative. -/
theorem totalVariationNorm_nonneg (μ : ComplexMeasure X) : 0 ≤ μ.totalVariationNorm :=
  measureReal_nonneg

@[simp]
theorem totalVariationNorm_zero : (0 : ComplexMeasure X).totalVariationNorm = 0 := by
  simp [totalVariationNorm_def]

/-- A complex measure has zero total variation norm if and only if it is the zero measure. -/
theorem totalVariationNorm_eq_zero_iff (μ : ComplexMeasure X) :
    μ.totalVariationNorm = 0 ↔ μ = 0 := by
  rw [totalVariationNorm_def, measureReal_eq_zero_iff, Measure.measure_univ_eq_zero,
    VectorMeasure.variation_eq_zero]

@[simp]
theorem totalVariationNorm_neg (μ : ComplexMeasure X) :
    (-μ).totalVariationNorm = μ.totalVariationNorm := by
  simp [totalVariationNorm_def]

@[simp]
theorem totalVariationNorm_smul (c : ℂ) (μ : ComplexMeasure X) :
    (c • μ).totalVariationNorm = ‖c‖ * μ.totalVariationNorm := by
  simp [totalVariationNorm_def, VectorMeasure.variation_smul, measureReal_def, ENNReal.toReal_mul]

/-- Triangle inequality for the total variation norm. -/
theorem totalVariationNorm_add_le (μ ν : ComplexMeasure X) :
    (μ + ν).totalVariationNorm ≤ μ.totalVariationNorm + ν.totalVariationNorm := by
  simp only [totalVariationNorm_def, measureReal_def]
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← add_apply]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (VectorMeasure.variation_add_le univ)

/-- Subadditivity of the total variation norm under subtraction. -/
theorem totalVariationNorm_sub_le (μ ν : ComplexMeasure X) :
    (μ - ν).totalVariationNorm ≤ μ.totalVariationNorm + ν.totalVariationNorm := by
  rw [sub_eq_add_neg, ← totalVariationNorm_neg ν]
  exact totalVariationNorm_add_le μ (-ν)

/-- The value of a complex measure on any set is bounded in norm by its total variation norm. -/
theorem norm_apply_le_totalVariationNorm (μ : ComplexMeasure X) (s : Set X) :
    ‖μ s‖ ≤ μ.totalVariationNorm :=
  (VectorMeasure.norm_measure_le_variation).trans (measureReal_mono (subset_univ s))

/-- The norm on `VectorMeasure.regularSubmodule X ℂ` coincides with `totalVariationNorm`. -/
theorem norm_regularSubmodule_eq_totalVariationNorm [TopologicalSpace X] [BorelSpace X] [R1Space X]
    (μ : VectorMeasure.regularSubmodule X ℂ) :
    ‖μ‖ = totalVariationNorm (μ : ComplexMeasure X) :=
  VectorMeasure.regularSubmodule.norm_def μ

end TotalVariationNorm

end ComplexMeasure

/-! ### Automatic regularity on second-countable locally compact Hausdorff spaces -/

section AutomaticRegularity

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- Every positive Borel measure finite on compact sets on a second-countable locally compact
Hausdorff space is regular. -/
theorem Measure.regular_of_locallyCompact_secondCountable (ν : Measure X)
    [IsFiniteMeasureOnCompacts ν] : ν.Regular := by
  have : SigmaCompactSpace X := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : TopologicalSpace.PseudoMetrizableSpace X :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology X
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν

/-- Every signed Borel measure on a second-countable locally compact Hausdorff space is Radon. -/
theorem SignedMeasure.isRadon_of_locallyCompact_secondCountable (σ : SignedMeasure X) :
    σ.IsRadon :=
  ⟨Measure.regular_of_locallyCompact_secondCountable _,
    Measure.regular_of_locallyCompact_secondCountable _⟩

/-- Every complex Borel measure on a second-countable locally compact Hausdorff space is Radon. -/
theorem ComplexMeasure.isRadon_of_locallyCompact_secondCountable (μ : ComplexMeasure X) :
    μ.IsRadon :=
  ⟨SignedMeasure.isRadon_of_locallyCompact_secondCountable μ.re,
    SignedMeasure.isRadon_of_locallyCompact_secondCountable μ.im⟩

/-- Every complex Borel measure on a second-countable locally compact Hausdorff space belongs to
`VectorMeasure.regularSubmodule X ℂ`. -/
theorem ComplexMeasure.mem_regularSubmodule_of_locallyCompact_secondCountable
    (μ : ComplexMeasure X) :
    μ ∈ VectorMeasure.regularSubmodule X ℂ :=
  (ComplexMeasure.isRadon_iff_mem_regularSubmodule μ).1
    (ComplexMeasure.isRadon_of_locallyCompact_secondCountable μ)

end AutomaticRegularity

/-! ### Positive finite measures as complex measures -/

namespace Measure

section ToComplexMeasure

variable {X : Type*} [MeasurableSpace X]

/-- A finite positive measure regarded as a complex measure via the real-to-complex embedding. -/
def toComplexMeasure (ν : Measure X) [IsFiniteMeasure ν] : ComplexMeasure X :=
  VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure

/-- Definitional equation for `Measure.toComplexMeasure`. -/
theorem toComplexMeasure_def (ν : Measure X) [IsFiniteMeasure ν] :
    ν.toComplexMeasure = VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure :=
  rfl

@[simp]
theorem toComplexMeasure_apply (ν : Measure X) [IsFiniteMeasure ν] {s : Set X}
    (hs : MeasurableSet s) :
    ν.toComplexMeasure s = (ν.real s : ℂ) := by
  rw [toComplexMeasure_def, VectorMeasure.scalarMeasureOfReal_apply,
    Measure.toSignedMeasure_apply_measurable hs]
  rfl

theorem re_toComplexMeasure (ν : Measure X) [IsFiniteMeasure ν] :
    ν.toComplexMeasure.re = ν.toSignedMeasure := by
  rw [toComplexMeasure_def, ← VectorMeasure.scalarMeasureRealPart_eq_re]
  exact VectorMeasure.scalarMeasureRealPart_scalarMeasureOfReal ν.toSignedMeasure

theorem im_toComplexMeasure (ν : Measure X) [IsFiniteMeasure ν] :
    ν.toComplexMeasure.im = 0 := by
  rw [toComplexMeasure_def, ← VectorMeasure.scalarMeasureImagPart_eq_im]
  exact VectorMeasure.scalarMeasureImagPart_scalarMeasureOfReal ν.toSignedMeasure

@[simp]
theorem variation_toComplexMeasure (ν : Measure X) [IsFiniteMeasure ν] :
    ν.toComplexMeasure.variation = ν := by
  rw [toComplexMeasure_def, VectorMeasure.variation_scalarMeasureOfReal,
    Measure.variation_toSignedMeasure]

@[simp]
theorem integrable_toComplexMeasure_iff {V : Type*} [NormedAddCommGroup V] (ν : Measure X)
    [IsFiniteMeasure ν] {f : X → V} :
    ν.toComplexMeasure.Integrable f ↔ Integrable f ν := by
  rw [VectorMeasure.Integrable, variation_toComplexMeasure]

/-- On an `R₁` Borel space, a finite positive measure is regular if and only if its associated
complex measure is Radon. -/
theorem isRadon_toComplexMeasure_iff [TopologicalSpace X] [BorelSpace X] [R1Space X]
    (ν : Measure X) [IsFiniteMeasure ν] :
    ν.toComplexMeasure.IsRadon ↔ ν.Regular := by
  rw [ComplexMeasure.isRadon_iff_regular_variation, variation_toComplexMeasure]

end ToComplexMeasure

end Measure

/-! ### Complex scalar integral -/

namespace ComplexMeasure

section ScalarIntegral

variable {X : Type*} [MeasurableSpace X]

/-- The integral of a complex-valued function against a complex measure, using multiplication on
`ℂ` as the bilinear pairing. -/
def scalarIntegral (μ : ComplexMeasure X) (g : X → ℂ) : ℂ :=
  ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

/-- Definitional equation for `ComplexMeasure.scalarIntegral`. -/
theorem scalarIntegral_def (μ : ComplexMeasure X) (g : X → ℂ) :
    μ.scalarIntegral g = ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
  rfl

@[simp]
theorem scalarIntegral_zero (μ : ComplexMeasure X) : μ.scalarIntegral 0 = 0 := by
  rw [scalarIntegral_def]
  exact VectorMeasure.integral_zero

/-- Additivity of the complex scalar integral in the integrand. -/
theorem scalarIntegral_add (μ : ComplexMeasure X) {f g : X → ℂ} (hf : μ.Integrable f)
    (hg : μ.Integrable g) :
    μ.scalarIntegral (fun x ↦ f x + g x) = μ.scalarIntegral f + μ.scalarIntegral g := by
  rw [scalarIntegral_def, scalarIntegral_def, scalarIntegral_def]
  exact VectorMeasure.integral_fun_add hf hg

/-- Complex homogeneity of the complex scalar integral in the integrand. -/
theorem scalarIntegral_const_mul (μ : ComplexMeasure X) (c : ℂ) (g : X → ℂ) :
    μ.scalarIntegral (fun x ↦ c * g x) = c * μ.scalarIntegral g := by
  rw [scalarIntegral_def, scalarIntegral_def]
  exact VectorMeasure.integral_const_mul μ c g

/-- Negation property of the complex scalar integral in the integrand. -/
theorem scalarIntegral_neg (μ : ComplexMeasure X) (g : X → ℂ) :
    μ.scalarIntegral (fun x ↦ -g x) = -μ.scalarIntegral g := by
  rw [scalarIntegral_def, scalarIntegral_def]
  exact VectorMeasure.integral_fun_neg μ (ContinuousLinearMap.mul ℝ ℂ) g

/-- Subtractivity of the complex scalar integral in the integrand. -/
theorem scalarIntegral_sub (μ : ComplexMeasure X) {f g : X → ℂ} (hf : μ.Integrable f)
    (hg : μ.Integrable g) :
    μ.scalarIntegral (fun x ↦ f x - g x) = μ.scalarIntegral f - μ.scalarIntegral g := by
  rw [scalarIntegral_def, scalarIntegral_def, scalarIntegral_def]
  exact VectorMeasure.integral_fun_sub hf hg

@[simp]
theorem scalarIntegral_smul_measure (c : ℂ) (μ : ComplexMeasure X) (g : X → ℂ) :
    (c • μ).scalarIntegral g = c * μ.scalarIntegral g := by
  rw [scalarIntegral_def, scalarIntegral_def]
  exact VectorMeasure.integral_smul_vectorMeasure_mul μ c g

/-- Additivity of the complex scalar integral in the complex measure. -/
theorem scalarIntegral_add_measure {μ ν : ComplexMeasure X} {g : X → ℂ} (hμ : μ.Integrable g)
    (hν : ν.Integrable g) :
    (μ + ν).scalarIntegral g = μ.scalarIntegral g + ν.scalarIntegral g := by
  rw [scalarIntegral_def, scalarIntegral_def, scalarIntegral_def]
  exact VectorMeasure.integral_add_vectorMeasure hμ hν

/-- Functions agreeing almost everywhere with respect to `μ.variation` have the same complex
scalar integral. -/
theorem scalarIntegral_congr_ae (μ : ComplexMeasure X) {f g : X → ℂ} (h : f =ᵐ[μ.variation] g) :
    μ.scalarIntegral f = μ.scalarIntegral g := by
  rw [scalarIntegral_def, scalarIntegral_def]
  exact VectorMeasure.integral_congr_ae h

/-- The triangle inequality for the complex scalar integral: `‖∫ g dμ‖ ≤ ∫ ‖g‖ d|μ|`. -/
theorem norm_scalarIntegral_le_integral_norm (μ : ComplexMeasure X) (g : X → ℂ) :
    ‖μ.scalarIntegral g‖ ≤ ∫ x, ‖g x‖ ∂μ.variation := by
  rw [scalarIntegral_def]
  refine VectorMeasure.norm_integral_le_integral_norm.trans ?_
  exact mul_le_of_le_one_left (integral_nonneg fun _ ↦ norm_nonneg _)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)

/-- Integrating against a complex Dirac measure `c • δₓ` evaluates the integrand at `x` and
multiplies by `c`. -/
@[simp]
theorem scalarIntegral_dirac [MeasurableSingletonClass X] (x : X) (c : ℂ) (g : X → ℂ) :
    scalarIntegral (VectorMeasure.dirac x c) g = g x * c := by
  rw [scalarIntegral_def, VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply']

/-- Integrating a complex-valued function against `ν.toComplexMeasure` coincides with the Bochner
integral against `ν`. -/
@[simp]
theorem scalarIntegral_toComplexMeasure (ν : Measure X) [IsFiniteMeasure ν] (g : X → ℂ) :
    ν.toComplexMeasure.scalarIntegral g = ∫ x, g x ∂ν := by
  have heq : ν.toComplexMeasure = ν.withDensityᵥ (fun _ ↦ (1 : ℂ)) := by
    ext s hs
    rw [Measure.toComplexMeasure_apply ν hs, withDensityᵥ_one_apply hs]
    rfl
  rw [scalarIntegral_def, heq, VectorMeasure.integral_mul_withDensityᵥ_one]

end ScalarIntegral

/-! ### Concrete non-vacuity witnesses on `ℝ` -/

section Witnesses

/-- A nontrivial complex Radon measure on `ℝ` supported on `{0, 1}`: `i δ₀ + δ₁`. -/
def diracSumWitness : ComplexMeasure ℝ :=
  Complex.I • VectorMeasure.dirac 0 1 + VectorMeasure.dirac 1 1

/-- Definitional equation for `ComplexMeasure.diracSumWitness`. -/
theorem diracSumWitness_def :
    diracSumWitness = Complex.I • VectorMeasure.dirac 0 1 + VectorMeasure.dirac 1 1 :=
  rfl

/-- `diracSumWitness` is a complex Radon measure. -/
theorem isRadon_diracSumWitness : diracSumWitness.IsRadon :=
  isRadon_of_locallyCompact_secondCountable diracSumWitness

/-- The total variation norm of `i δ₀ + δ₁` is `2`. -/
theorem totalVariationNorm_diracSumWitness : diracSumWitness.totalVariationNorm = 2 := by
  have hle : diracSumWitness.totalVariationNorm ≤ 2 := by
    refine (totalVariationNorm_add_le _ _).trans ?_
    rw [totalVariationNorm_smul, Complex.norm_I, one_mul, totalVariationNorm_def,
      totalVariationNorm_def, VectorMeasure.variation_dirac, VectorMeasure.variation_dirac,
      eNorm_one, one_smul]
    norm_num [measureReal_def]
  have hge : (2 : ℝ) ≤ diracSumWitness.totalVariationNorm := by
    have hsplit :
        ({(0 : ℝ)} : Set ℝ) ∪ ({(1 : ℝ)} : Set ℝ) ⊆ univ := subset_univ _
    have hdisj : Disjoint ({(0 : ℝ)} : Set ℝ) ({(1 : ℝ)} : Set ℝ) :=
      disjoint_singleton.2 (by norm_num)
    have hval0 : ‖diracSumWitness {(0 : ℝ)}‖ = 1 := by
      rw [diracSumWitness_def, add_apply, smul_apply,
        VectorMeasure.dirac_apply_of_mem (measurableSet_singleton _) (mem_singleton _),
        VectorMeasure.dirac_apply_of_notMem (by simp)]
      simp
    have hval1 : ‖diracSumWitness {(1 : ℝ)}‖ = 1 := by
      rw [diracSumWitness_def, add_apply, smul_apply,
        VectorMeasure.dirac_apply_of_notMem (by simp),
        VectorMeasure.dirac_apply_of_mem (measurableSet_singleton _) (mem_singleton _)]
      simp
    have h0 : 1 ≤ diracSumWitness.variation.real {(0 : ℝ)} :=
      hval0.symm.trans_le
        (VectorMeasure.norm_measure_le_variation (μ := diracSumWitness) (E := {(0 : ℝ)}))
    have h1 : 1 ≤ diracSumWitness.variation.real {(1 : ℝ)} :=
      hval1.symm.trans_le
        (VectorMeasure.norm_measure_le_variation (μ := diracSumWitness) (E := {(1 : ℝ)}))
    calc (2 : ℝ) = 1 + 1 := by norm_num
      _ ≤ diracSumWitness.variation.real {(0 : ℝ)} + diracSumWitness.variation.real {(1 : ℝ)} :=
        add_le_add h0 h1
      _ = diracSumWitness.variation.real ({(0 : ℝ)} ∪ {(1 : ℝ)}) := by
        rw [measureReal_union hdisj (measurableSet_singleton _)]
      _ ≤ diracSumWitness.totalVariationNorm := by
        rw [totalVariationNorm_def]
        exact measureReal_mono hsplit
  exact le_antisymm hle hge

/-- `diracSumWitness` is nonzero. -/
theorem diracSumWitness_ne_zero : diracSumWitness ≠ 0 := by
  intro h
  have := totalVariationNorm_diracSumWitness
  rw [h, totalVariationNorm_zero] at this
  norm_num at this

/-- A nontrivial absolutely continuous complex Radon measure on `ℝ`: `(1 + i) dx` on `[0, 1]`. -/
def intervalDensityWitness : ComplexMeasure ℝ :=
  (volume.restrict (Icc (0 : ℝ) 1)).withDensityᵥ (fun _ ↦ (1 + Complex.I : ℂ))

/-- Definitional equation for `ComplexMeasure.intervalDensityWitness`. -/
theorem intervalDensityWitness_def :
    intervalDensityWitness =
      (volume.restrict (Icc (0 : ℝ) 1)).withDensityᵥ (fun _ ↦ (1 + Complex.I : ℂ)) :=
  rfl

/-- `intervalDensityWitness` is a complex Radon measure. -/
theorem isRadon_intervalDensityWitness : intervalDensityWitness.IsRadon :=
  isRadon_of_locallyCompact_secondCountable intervalDensityWitness

/-- The total variation norm of `(1 + i) dx|_{[0, 1]}` is `√2`. -/
theorem totalVariationNorm_intervalDensityWitness :
    intervalDensityWitness.totalVariationNorm = Real.sqrt 2 := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hint : Integrable (fun _ : ℝ ↦ (1 + Complex.I : ℂ)) (volume.restrict (Icc (0 : ℝ) 1)) :=
    integrable_const _
  have hnorm : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    norm_num
  rw [totalVariationNorm_def, intervalDensityWitness_def, Measure.variation_withDensityᵥ hint,
    measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num [hnorm, toReal_eNorm]

/-- `intervalDensityWitness` is nonzero. -/
theorem intervalDensityWitness_ne_zero : intervalDensityWitness ≠ 0 := by
  intro h
  have := totalVariationNorm_intervalDensityWitness
  rw [h, totalVariationNorm_zero] at this
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  linarith

end Witnesses

end ComplexMeasure

end MeasureTheory

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.TopologicalSemihypergroup.ConeTopology
public import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-!
# Complex decomposition and positive-continuous extensions on regular Borel measures

Let `X`, `Y`, `Z` be locally compact Hausdorff spaces with their Borel σ-algebras. Denote by
`M(X) := MeasureTheory.VectorMeasure.regularSubmodule X ℂ` the space of complex regular Borel
measures on `X`, and by `M⁺(X) := PaperLib.MeasureTheory.RegularPosMeasure X` its cone of finite
nonnegative regular Borel measures equipped with the cone topology.

Every `μ : RegularPosMeasure X` embeds canonically into `M(X)` via `toComplexMeasure`, and every
`μ : M(X)` decomposes into four positive regular measures `(μ₁ - μ₂) + I • (μ₃ - μ₄)` via the real
and imaginary parts and their Jordan decompositions. Consequently, every `ℝ≥0`-linear map
`T : M⁺(X) →ₗ[ℝ≥0] M⁺(Y)` extends uniquely to a `ℂ`-linear map `M(X) →ₗ[ℂ] M(Y)`, and every
`ℝ≥0`-bilinear map `B : M⁺(X) →ₗ[ℝ≥0] M⁺(Y) →ₗ[ℝ≥0] M⁺(Z)` extends uniquely to a `ℂ`-bilinear map
`M(X) →ₗ[ℂ] M(Y) →ₗ[ℂ] M(Z)`. When `T` or `B` is continuous in the cone topology, its extension is
**positive continuous**, and by density of finite Dirac combinations and Hausdorffness of the cone
topology, any two positive-continuous linear (or bilinear) maps agreeing on Dirac measures are
equal.

## Main declarations

* `PaperLib.MeasureTheory.RegularPosMeasure.toComplexMeasure`: canonical injective embedding
  `M⁺(X) ↪ M(X)`.
* `PaperLib.MeasureTheory.RegularPosMeasure.realPosPart`, `realNegPart`, `imagPosPart`,
  `imagNegPart`, `complexDecomp_eq`, `complexDecomp`: canonical complex Jordan decomposition in
  `M(X)`.
* `PaperLib.MeasureTheory.IsPosContinuousLinear`, `PaperLib.MeasureTheory.IsPosContinuousBilinear`:
  positive continuity predicates for `ℂ`-linear and `ℂ`-bilinear maps on `M(X)`.
* `PaperLib.MeasureTheory.RegularPosMeasure.extendLinear`,
  `PaperLib.MeasureTheory.RegularPosMeasure.extendBilinear`: canonical `ℂ`-linear and `ℂ`-bilinear
  extensions from `M⁺(X)` to `M(X)`.
* `PaperLib.MeasureTheory.ext_of_dirac_of_isPosContinuousLinear`,
  `PaperLib.MeasureTheory.ext_of_dirac_of_isPosContinuousBilinear`: uniqueness of
  positive-continuous linear and bilinear maps determined by their values on Dirac measures.
* `PaperLib.MeasureTheory.mapComplexMeasure`: pushforward `M(X) →ₗ[ℂ] M(Y)` along a continuous map
  `C(X, Y)`.

## References

* R. I. Jewett, *Spaces with an abstract convolution of measures*, Adv. Math. 18 (1975), 1–101,
  §2.2.
-/

public section

noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Embedding into complex regular Borel measures and complex decomposition -/

namespace RegularPosMeasure

section ComplexEmbedding

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [R1Space X]

/-- Canonical embedding `M⁺(X) ↪ M(X)` sending a finite regular Borel measure to the corresponding
complex regular Borel measure. -/
@[expose]
def toComplexMeasure (μ : RegularPosMeasure X) : VectorMeasure.regularSubmodule X ℂ :=
  ⟨VectorMeasure.scalarMeasureOfReal μ.toMeasure.toSignedMeasure, by
    rw [VectorMeasure.mem_regularSubmodule, VectorMeasure.variation_scalarMeasureOfReal,
      Measure.variation_toSignedMeasure]
    exact μ.regular⟩

theorem toComplexMeasure_apply (μ : RegularPosMeasure X) (s : Set X) :
    ((μ.toComplexMeasure : VectorMeasure X ℂ) s) = (μ.toMeasure.toSignedMeasure s : ℂ) :=
  VectorMeasure.scalarMeasureOfReal_apply μ.toMeasure.toSignedMeasure s

@[simp]
theorem toComplexMeasure_zero : (0 : RegularPosMeasure X).toComplexMeasure = 0 := by
  ext s
  simp [toComplexMeasure_apply]

@[simp]
theorem toComplexMeasure_add (μ ν : RegularPosMeasure X) :
    (μ + ν).toComplexMeasure = μ.toComplexMeasure + ν.toComplexMeasure := by
  ext s
  simp [toComplexMeasure_apply, Measure.toSignedMeasure_add]

@[simp]
theorem toComplexMeasure_smul (c : ℝ≥0) (μ : RegularPosMeasure X) :
    (c • μ).toComplexMeasure = (c : ℂ) • μ.toComplexMeasure := by
  ext s hs
  rw [toComplexMeasure_apply, Submodule.coe_smul, smul_apply, toComplexMeasure_apply,
    Measure.toSignedMeasure_apply_measurable hs, Measure.toSignedMeasure_apply_measurable hs,
    toMeasure_smul]
  change (ENNReal.toReal (((c : ℝ≥0∞) • μ.toMeasure) s) : ℂ) =
    (c : ℂ) * (μ.toMeasure.real s : ℂ)
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, Complex.ofReal_mul]
  simp [measureReal_def]

@[simp]
theorem toComplexMeasure_sum {ι : Type*} (s : Finset ι) (f : ι → RegularPosMeasure X) :
    (∑ i ∈ s, f i).toComplexMeasure = ∑ i ∈ s, (f i).toComplexMeasure := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp]
theorem toComplexMeasure_dirac (x : X) :
    (dirac x).toComplexMeasure = VectorMeasure.regularSubmodule.dirac x := by
  ext s hs
  rw [toComplexMeasure_apply, VectorMeasure.regularSubmodule.coe_dirac,
    Measure.toSignedMeasure_apply_measurable hs]
  by_cases hx : x ∈ s
  · rw [VectorMeasure.dirac_apply_of_mem hs hx]
    simp [Measure.dirac_apply' x hs, hx, measureReal_def]
  · rw [VectorMeasure.dirac_apply_of_notMem hx]
    simp [Measure.dirac_apply' x hs, hx, measureReal_def]

/-- The embedding `M⁺(X) ↪ M(X)` is injective. -/
theorem toComplexMeasure_injective : Function.Injective (toComplexMeasure (X := X)) := by
  intro μ ν h
  ext s hs
  have h' := congrArg (fun ρ : VectorMeasure.regularSubmodule X ℂ ↦
    ((ρ : VectorMeasure X ℂ) s).re) h
  simp only [toComplexMeasure_apply, Complex.ofReal_re,
    Measure.toSignedMeasure_apply_measurable hs, measureReal_def] at h'
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h'

/-- Integrating a real function against `μ.toComplexMeasure` coincides with its Bochner integral
against `μ.toMeasure`. -/
theorem integral_ofReal_toComplexMeasure (μ : RegularPosMeasure X) (f : X → ℝ) :
    ∫ᵛ x, (f x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; (μ.toComplexMeasure : VectorMeasure X ℂ)] =
      (∫ x, f x ∂μ.toMeasure : ℝ) := by
  have h1 := VectorMeasure.integral_ofReal_scalarMeasureOfReal (𝕜 := ℂ)
    (σ := μ.toMeasure.toSignedMeasure) (f := f)
  rw [VectorMeasure.integral_mul_toSignedMeasure] at h1
  exact h1

/-- Positive part of the real part of a regular complex Borel measure. -/
@[expose]
def realPosPart (μ : VectorMeasure.regularSubmodule X ℂ) : RegularPosMeasure X :=
  let σ : SignedMeasure X := VectorMeasure.scalarMeasureRealPart (μ : VectorMeasure X ℂ)
  have : σ.variation.Regular :=
    (Measure.absolutelyContinuous_of_le
      (VectorMeasure.variation_scalarMeasureRealPart_le _)).regular
  have hv : σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart = σ.variation :=
    SignedMeasure.totalVariation_eq_variation σ
  have hreg : σ.toJordanDecomposition.posPart.Regular :=
    (Measure.absolutelyContinuous_of_le (hv ▸ Measure.le_add_right le_rfl)).regular
  ⟨σ.toJordanDecomposition.posPart, inferInstance, hreg⟩

/-- Negative part of the real part of a regular complex Borel measure. -/
@[expose]
def realNegPart (μ : VectorMeasure.regularSubmodule X ℂ) : RegularPosMeasure X :=
  let σ : SignedMeasure X := VectorMeasure.scalarMeasureRealPart (μ : VectorMeasure X ℂ)
  have : σ.variation.Regular :=
    (Measure.absolutelyContinuous_of_le
      (VectorMeasure.variation_scalarMeasureRealPart_le _)).regular
  have hv : σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart = σ.variation :=
    SignedMeasure.totalVariation_eq_variation σ
  have hreg : σ.toJordanDecomposition.negPart.Regular :=
    (Measure.absolutelyContinuous_of_le (hv ▸ Measure.le_add_left le_rfl)).regular
  ⟨σ.toJordanDecomposition.negPart, inferInstance, hreg⟩

/-- Positive part of the imaginary part of a regular complex Borel measure. -/
@[expose]
def imagPosPart (μ : VectorMeasure.regularSubmodule X ℂ) : RegularPosMeasure X :=
  let σ : SignedMeasure X := VectorMeasure.scalarMeasureImagPart (μ : VectorMeasure X ℂ)
  have : σ.variation.Regular :=
    (Measure.absolutelyContinuous_of_le
      (VectorMeasure.variation_scalarMeasureImagPart_le _)).regular
  have hv : σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart = σ.variation :=
    SignedMeasure.totalVariation_eq_variation σ
  have hreg : σ.toJordanDecomposition.posPart.Regular :=
    (Measure.absolutelyContinuous_of_le (hv ▸ Measure.le_add_right le_rfl)).regular
  ⟨σ.toJordanDecomposition.posPart, inferInstance, hreg⟩

/-- Negative part of the imaginary part of a regular complex Borel measure. -/
@[expose]
def imagNegPart (μ : VectorMeasure.regularSubmodule X ℂ) : RegularPosMeasure X :=
  let σ : SignedMeasure X := VectorMeasure.scalarMeasureImagPart (μ : VectorMeasure X ℂ)
  have : σ.variation.Regular :=
    (Measure.absolutelyContinuous_of_le
      (VectorMeasure.variation_scalarMeasureImagPart_le _)).regular
  have hv : σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart = σ.variation :=
    SignedMeasure.totalVariation_eq_variation σ
  have hreg : σ.toJordanDecomposition.negPart.Regular :=
    (Measure.absolutelyContinuous_of_le (hv ▸ Measure.le_add_left le_rfl)).regular
  ⟨σ.toJordanDecomposition.negPart, inferInstance, hreg⟩

/-- **Canonical complex Jordan decomposition.** Every regular complex Borel measure decomposes as
`(μ₁ - μ₂) + I • (μ₃ - μ₄)` with `μ₁, μ₂, μ₃, μ₄ : RegularPosMeasure X`. -/
theorem complexDecomp_eq (μ : VectorMeasure.regularSubmodule X ℂ) :
    μ = (realPosPart μ).toComplexMeasure - (realNegPart μ).toComplexMeasure +
      Complex.I • ((imagPosPart μ).toComplexMeasure - (imagNegPart μ).toComplexMeasure) := by
  ext s
  have hre :=
    (VectorMeasure.scalarMeasureRealPart
      (μ : VectorMeasure X ℂ)).toSignedMeasure_toJordanDecomposition
  have him :=
    (VectorMeasure.scalarMeasureImagPart
      (μ : VectorMeasure X ℂ)).toSignedMeasure_toJordanDecomposition
  have hfull :=
    VectorMeasure.scalarMeasureOfReal_realPart_add_I_smul_imagPart (μ : VectorMeasure X ℂ)
  change VectorMeasure.scalarMeasureOfReal
      (VectorMeasure.scalarMeasureRealPart (μ : VectorMeasure X ℂ)) +
      RCLike.I • VectorMeasure.scalarMeasureOfReal
        (VectorMeasure.scalarMeasureImagPart (μ : VectorMeasure X ℂ)) =
      (μ : VectorMeasure X ℂ) at hfull
  rw [← hre, ← him] at hfull
  have hfull_s := congrArg (fun ρ : VectorMeasure X ℂ ↦ ρ s) hfull
  simpa [realPosPart, realNegPart, imagPosPart, imagNegPart, toComplexMeasure,
    JordanDecomposition.toSignedMeasure, map_sub] using hfull_s.symm

/-- Existential form of the complex Jordan decomposition in `M(X)`. -/
theorem complexDecomp (μ : VectorMeasure.regularSubmodule X ℂ) :
    ∃ μ₁ μ₂ μ₃ μ₄ : RegularPosMeasure X,
      μ = μ₁.toComplexMeasure - μ₂.toComplexMeasure +
        Complex.I • (μ₃.toComplexMeasure - μ₄.toComplexMeasure) :=
  ⟨realPosPart μ, realNegPart μ, imagPosPart μ, imagNegPart μ, complexDecomp_eq μ⟩

end ComplexEmbedding

end RegularPosMeasure

/-! ### Positive-continuous linear and bilinear maps and canonical extensions -/

section Extensions

variable {X Y Z : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [R1Space X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [R1Space Y]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [R1Space Z]

/-- A `ℂ`-linear map `Γ : M(X) →ₗ[ℂ] M(Y)` is **positive continuous** if it maps `M⁺(X)` into
`M⁺(Y)` and the induced map `M⁺(X) → M⁺(Y)` is continuous in the cone topology. -/
@[expose]
def IsPosContinuousLinear
    (Γ : VectorMeasure.regularSubmodule X ℂ →ₗ[ℂ] VectorMeasure.regularSubmodule Y ℂ) : Prop :=
  ∃ Γpos : RegularPosMeasure X → RegularPosMeasure Y,
    (∀ μ, Γ μ.toComplexMeasure = (Γpos μ).toComplexMeasure) ∧ Continuous Γpos

/-- A `ℂ`-bilinear map `Ψ : M(X) →ₗ[ℂ] M(Y) →ₗ[ℂ] M(Z)` is **positive continuous** if it maps
`M⁺(X) × M⁺(Y)` into `M⁺(Z)` and the induced map `M⁺(X) × M⁺(Y) → M⁺(Z)` is jointly continuous in
the cone topology. -/
@[expose]
def IsPosContinuousBilinear
    (Ψ : VectorMeasure.regularSubmodule X ℂ →ₗ[ℂ]
      VectorMeasure.regularSubmodule Y ℂ →ₗ[ℂ] VectorMeasure.regularSubmodule Z ℂ) : Prop :=
  ∃ Ψpos : RegularPosMeasure X → RegularPosMeasure Y → RegularPosMeasure Z,
    (∀ μ ν, Ψ μ.toComplexMeasure ν.toComplexMeasure = (Ψpos μ ν).toComplexMeasure) ∧
    Continuous (Function.uncurry Ψpos)

/-- Helper: universal property of the complex decomposition for any additive map `f : M⁺(X) → M`
into a `ℂ`-vector space `M`. -/
private theorem eq_of_toComplexMeasure_decomp_eq {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : RegularPosMeasure X → M) (hf_add : ∀ a b, f (a + b) = f a + f b)
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : RegularPosMeasure X}
    (h : a₁.toComplexMeasure - a₂.toComplexMeasure +
          Complex.I • (a₃.toComplexMeasure - a₄.toComplexMeasure) =
        b₁.toComplexMeasure - b₂.toComplexMeasure +
          Complex.I • (b₃.toComplexMeasure - b₄.toComplexMeasure)) :
    f a₁ - f a₂ + Complex.I • (f a₃ - f a₄) = f b₁ - f b₂ + Complex.I • (f b₃ - f b₄) := by
  have hre : a₁ + b₂ = b₁ + a₂ := by
    apply RegularPosMeasure.toComplexMeasure_injective
    ext s
    have hs := congrArg (fun ρ : VectorMeasure.regularSubmodule X ℂ ↦
      ((ρ : VectorMeasure X ℂ) s).re) h
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, add_apply, sub_apply,
      smul_apply, smul_eq_mul, RegularPosMeasure.toComplexMeasure_apply, Complex.add_re,
      Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul,
      one_mul, Complex.sub_im, Complex.ofReal_im, sub_self, add_zero] at hs
    apply Complex.ext
    · simp only [RegularPosMeasure.toComplexMeasure_add, Submodule.coe_add, add_apply,
        RegularPosMeasure.toComplexMeasure_apply, Complex.add_re, Complex.ofReal_re]
      linarith
    · simp [RegularPosMeasure.toComplexMeasure_add, RegularPosMeasure.toComplexMeasure_apply]
  have him : a₃ + b₄ = b₃ + a₄ := by
    apply RegularPosMeasure.toComplexMeasure_injective
    ext s
    have hs := congrArg (fun ρ : VectorMeasure.regularSubmodule X ℂ ↦
      ((ρ : VectorMeasure X ℂ) s).im) h
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, add_apply, sub_apply,
      smul_apply, smul_eq_mul, RegularPosMeasure.toComplexMeasure_apply, Complex.add_im,
      Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, sub_self,
      Complex.sub_re, Complex.ofReal_re, mul_zero, one_mul, zero_add] at hs
    apply Complex.ext
    · simp only [RegularPosMeasure.toComplexMeasure_add, Submodule.coe_add, add_apply,
        RegularPosMeasure.toComplexMeasure_apply, Complex.add_re, Complex.ofReal_re]
      linarith
    · simp [RegularPosMeasure.toComplexMeasure_add, RegularPosMeasure.toComplexMeasure_apply]
  have h1 : f a₁ + f b₂ = f b₁ + f a₂ := by rw [← hf_add, ← hf_add, hre]
  have h2 : f a₃ + f b₄ = f b₃ + f a₄ := by rw [← hf_add, ← hf_add, him]
  rw [sub_eq_sub_iff_add_eq_add.mpr h1, sub_eq_sub_iff_add_eq_add.mpr h2]

/-- Algebraic identity for multiplying a complex decomposition `(p₁ - p₂) + I • (p₃ - p₄)` by a
complex scalar `c = (r₁ - r₂) + I * (r₃ - r₄)` in any `ℂ`-module. -/
private theorem complex_smul_decomp_identity {M : Type*} [AddCommGroup M] [Module ℂ M]
    (c : ℂ) (x₁ x₂ x₃ x₄ : M) :
    let r₁ : ℝ≥0 := c.re.toNNReal
    let r₂ : ℝ≥0 := (-c.re).toNNReal
    let r₃ : ℝ≥0 := c.im.toNNReal
    let r₄ : ℝ≥0 := (-c.im).toNNReal
    c • (x₁ - x₂ + Complex.I • (x₃ - x₄)) =
      ((r₁ : ℂ) • x₁ + (r₂ : ℂ) • x₂ + (r₄ : ℂ) • x₃ + (r₃ : ℂ) • x₄) -
        ((r₁ : ℂ) • x₂ + (r₂ : ℂ) • x₁ + (r₃ : ℂ) • x₃ + (r₄ : ℂ) • x₄) +
        Complex.I • (((r₃ : ℂ) • x₁ + (r₄ : ℂ) • x₂ + (r₁ : ℂ) • x₃ + (r₂ : ℂ) • x₄) -
          ((r₄ : ℂ) • x₁ + (r₃ : ℂ) • x₂ + (r₂ : ℂ) • x₃ + (r₁ : ℂ) • x₄)) := by
  intro r₁ r₂ r₃ r₄
  have hc : c = ((r₁ : ℂ) - (r₂ : ℂ)) + Complex.I * ((r₃ : ℂ) - (r₄ : ℂ)) := by
    apply Complex.ext
    · simp [r₁, r₂, r₃, r₄, Real.coe_toNNReal', max_zero_sub_max_neg_zero_eq_self]
    · simp [r₁, r₂, r₃, r₄, Real.coe_toNNReal', max_zero_sub_max_neg_zero_eq_self]
  have h1 : ∀ x : M, c • x =
      ((r₁ : ℂ) • x - (r₂ : ℂ) • x) + Complex.I • ((r₃ : ℂ) • x - (r₄ : ℂ) • x) := fun x ↦ by
    conv_lhs => rw [hc]
    rw [add_smul, sub_smul, mul_smul, sub_smul]
  have h2 : ∀ x : M, c • (Complex.I • x) =
      ((r₄ : ℂ) • x - (r₃ : ℂ) • x) + Complex.I • ((r₁ : ℂ) • x - (r₂ : ℂ) • x) := fun x ↦ by
    rw [← mul_smul, hc]
    have hcoeff : (((r₁ : ℂ) - (r₂ : ℂ)) + Complex.I * ((r₃ : ℂ) - (r₄ : ℂ))) * Complex.I =
        ((r₄ : ℂ) - (r₃ : ℂ)) + Complex.I * ((r₁ : ℂ) - (r₂ : ℂ)) := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination ((r₃ : ℂ) - (r₄ : ℂ)) * hI2
    rw [hcoeff, add_smul, sub_smul, mul_smul, sub_smul]
  have h3 : c • (Complex.I • (x₃ - x₄)) =
      c • (Complex.I • x₃) - c • (Complex.I • x₄) := by
    rw [smul_sub, smul_sub]
  rw [smul_add, smul_sub, h1 x₁, h1 x₂, h3, h2 x₃, h2 x₄]
  simp only [smul_add, smul_sub]
  abel

/-- Universal `ℂ`-linear extension of any `ℝ≥0`-linear map `f : M⁺(X) → M` into a `ℂ`-vector space
`M`. -/
@[expose]
def RegularPosMeasure.extendToModule {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : RegularPosMeasure X → M) (hf_add : ∀ a b, f (a + b) = f a + f b)
    (hf_smul : ∀ (r : ℝ≥0) (a : RegularPosMeasure X), f (r • a) = (r : ℂ) • f a) :
    VectorMeasure.regularSubmodule X ℂ →ₗ[ℂ] M where
  toFun μ :=
    f (RegularPosMeasure.realPosPart μ) - f (RegularPosMeasure.realNegPart μ) +
      Complex.I • (f (RegularPosMeasure.imagPosPart μ) - f (RegularPosMeasure.imagNegPart μ))
  map_add' μ ν := by
    have hsum :
        (RegularPosMeasure.realPosPart (μ + ν)).toComplexMeasure -
          (RegularPosMeasure.realNegPart (μ + ν)).toComplexMeasure +
          Complex.I • ((RegularPosMeasure.imagPosPart (μ + ν)).toComplexMeasure -
            (RegularPosMeasure.imagNegPart (μ + ν)).toComplexMeasure) =
        (RegularPosMeasure.realPosPart μ + RegularPosMeasure.realPosPart ν).toComplexMeasure -
          (RegularPosMeasure.realNegPart μ + RegularPosMeasure.realNegPart ν).toComplexMeasure +
          Complex.I •
            ((RegularPosMeasure.imagPosPart μ +
                RegularPosMeasure.imagPosPart ν).toComplexMeasure -
              (RegularPosMeasure.imagNegPart μ +
                RegularPosMeasure.imagNegPart ν).toComplexMeasure) := by
      rw [← RegularPosMeasure.complexDecomp_eq (μ + ν)]
      conv_lhs => rw [RegularPosMeasure.complexDecomp_eq μ, RegularPosMeasure.complexDecomp_eq ν]
      simp only [RegularPosMeasure.toComplexMeasure_add, smul_sub, smul_add]
      abel
    rw [eq_of_toComplexMeasure_decomp_eq f hf_add hsum]
    simp only [hf_add, smul_sub, smul_add]
    abel
  map_smul' c μ := by
    let r₁ : ℝ≥0 := c.re.toNNReal
    let r₂ : ℝ≥0 := (-c.re).toNNReal
    let r₃ : ℝ≥0 := c.im.toNNReal
    let r₄ : ℝ≥0 := (-c.im).toNNReal
    let p₁ := RegularPosMeasure.realPosPart μ
    let p₂ := RegularPosMeasure.realNegPart μ
    let p₃ := RegularPosMeasure.imagPosPart μ
    let p₄ := RegularPosMeasure.imagNegPart μ
    let q₁ : RegularPosMeasure X := r₁ • p₁ + r₂ • p₂ + r₄ • p₃ + r₃ • p₄
    let q₂ : RegularPosMeasure X := r₁ • p₂ + r₂ • p₁ + r₃ • p₃ + r₄ • p₄
    let q₃ : RegularPosMeasure X := r₃ • p₁ + r₄ • p₂ + r₁ • p₃ + r₂ • p₄
    let q₄ : RegularPosMeasure X := r₄ • p₁ + r₃ • p₂ + r₂ • p₃ + r₁ • p₄
    have hsmul :
        (RegularPosMeasure.realPosPart (c • μ)).toComplexMeasure -
          (RegularPosMeasure.realNegPart (c • μ)).toComplexMeasure +
          Complex.I • ((RegularPosMeasure.imagPosPart (c • μ)).toComplexMeasure -
            (RegularPosMeasure.imagNegPart (c • μ)).toComplexMeasure) =
        q₁.toComplexMeasure - q₂.toComplexMeasure +
          Complex.I • (q₃.toComplexMeasure - q₄.toComplexMeasure) := by
      rw [← RegularPosMeasure.complexDecomp_eq (c • μ)]
      conv_lhs => rw [RegularPosMeasure.complexDecomp_eq μ]
      simpa only [q₁, q₂, q₃, q₄, RegularPosMeasure.toComplexMeasure_add,
        RegularPosMeasure.toComplexMeasure_smul, p₁, p₂, p₃, p₄] using
        complex_smul_decomp_identity c p₁.toComplexMeasure p₂.toComplexMeasure
          p₃.toComplexMeasure p₄.toComplexMeasure
    rw [eq_of_toComplexMeasure_decomp_eq f hf_add hsmul, RingHom.id_apply]
    simpa only [q₁, q₂, q₃, q₄, hf_add, hf_smul, p₁, p₂, p₃, p₄] using
      (complex_smul_decomp_identity c (f p₁) (f p₂) (f p₃) (f p₄)).symm

@[simp]
theorem RegularPosMeasure.extendToModule_toComplexMeasure {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : RegularPosMeasure X → M) (hf_add : ∀ a b, f (a + b) = f a + f b)
    (hf_smul : ∀ (r : ℝ≥0) (a : RegularPosMeasure X), f (r • a) = (r : ℂ) • f a)
    (μ : RegularPosMeasure X) :
    RegularPosMeasure.extendToModule f hf_add hf_smul μ.toComplexMeasure = f μ := by
  have hf0 : f 0 = 0 := by
    have h := hf_smul 0 0
    simpa using h
  have h :
      (RegularPosMeasure.realPosPart μ.toComplexMeasure).toComplexMeasure -
        (RegularPosMeasure.realNegPart μ.toComplexMeasure).toComplexMeasure +
        Complex.I • ((RegularPosMeasure.imagPosPart μ.toComplexMeasure).toComplexMeasure -
          (RegularPosMeasure.imagNegPart μ.toComplexMeasure).toComplexMeasure) =
      μ.toComplexMeasure - (0 : RegularPosMeasure X).toComplexMeasure +
        Complex.I • ((0 : RegularPosMeasure X).toComplexMeasure -
          (0 : RegularPosMeasure X).toComplexMeasure) := by
    rw [← RegularPosMeasure.complexDecomp_eq]
    simp
  have heq := eq_of_toComplexMeasure_decomp_eq f hf_add h
  simpa [RegularPosMeasure.extendToModule, hf0] using heq

/-- Canonical `ℂ`-linear extension of an `ℝ≥0`-linear map `T : M⁺(X) →ₗ[ℝ≥0] M⁺(Y)` to
`M(X) →ₗ[ℂ] M(Y)`. -/
@[expose]
def RegularPosMeasure.extendLinear (T : RegularPosMeasure X →ₗ[ℝ≥0] RegularPosMeasure Y) :
    VectorMeasure.regularSubmodule X ℂ →ₗ[ℂ] VectorMeasure.regularSubmodule Y ℂ :=
  RegularPosMeasure.extendToModule (fun μ ↦ (T μ).toComplexMeasure)
    (fun a b ↦ by rw [LinearMap.map_add, RegularPosMeasure.toComplexMeasure_add])
    (fun r a ↦ by rw [LinearMap.map_smul, RegularPosMeasure.toComplexMeasure_smul])

@[simp]
theorem RegularPosMeasure.extendLinear_toComplexMeasure
    (T : RegularPosMeasure X →ₗ[ℝ≥0] RegularPosMeasure Y) (μ : RegularPosMeasure X) :
    RegularPosMeasure.extendLinear T μ.toComplexMeasure = (T μ).toComplexMeasure :=
  RegularPosMeasure.extendToModule_toComplexMeasure _ _ _ μ

@[simp]
theorem RegularPosMeasure.extendLinear_dirac
    (T : RegularPosMeasure X →ₗ[ℝ≥0] RegularPosMeasure Y) (x : X) :
    RegularPosMeasure.extendLinear T (VectorMeasure.regularSubmodule.dirac x) =
      (T (RegularPosMeasure.dirac x)).toComplexMeasure := by
  rw [← RegularPosMeasure.toComplexMeasure_dirac, RegularPosMeasure.extendLinear_toComplexMeasure]

/-- If `T : M⁺(X) →ₗ[ℝ≥0] M⁺(Y)` is continuous in the cone topology, then its canonical extension
`extendLinear T` is positive continuous. -/
theorem isPosContinuousLinear_extendLinear
    (T : RegularPosMeasure X →ₗ[ℝ≥0] RegularPosMeasure Y) (hT : Continuous T) :
    IsPosContinuousLinear (RegularPosMeasure.extendLinear T) :=
  ⟨T, RegularPosMeasure.extendLinear_toComplexMeasure T, hT⟩

/-- Two `ℂ`-linear maps `M(X) →ₗ[ℂ] M(Y)` agreeing on all `μ.toComplexMeasure` are equal. -/
theorem ext_of_toComplexMeasure_linear
    {Γ₁ Γ₂ : VectorMeasure.regularSubmodule X ℂ →ₗ[ℂ] VectorMeasure.regularSubmodule Y ℂ}
    (h : ∀ μ : RegularPosMeasure X, Γ₁ μ.toComplexMeasure = Γ₂ μ.toComplexMeasure) :
    Γ₁ = Γ₂ := by
  ext μ
  rw [RegularPosMeasure.complexDecomp_eq μ]
  simp only [map_add, map_sub, map_smul, h]

/-- Uniqueness of positive-continuous linear maps: two positive-continuous `ℂ`-linear maps
`M(X) →ₗ[ℂ] M(Y)` that agree on all Dirac measures are equal. -/
theorem ext_of_dirac_of_isPosContinuousLinear [T2Space X]
    [T2Space Y] [LocallyCompactSpace Y]
    {Γ₁ Γ₂ : VectorMeasure.regularSubmodule X ℂ →ₗ[ℂ] VectorMeasure.regularSubmodule Y ℂ}
    (h₁ : IsPosContinuousLinear Γ₁) (h₂ : IsPosContinuousLinear Γ₂)
    (hdirac : ∀ x : X,
      Γ₁ (VectorMeasure.regularSubmodule.dirac x) =
        Γ₂ (VectorMeasure.regularSubmodule.dirac x)) :
    Γ₁ = Γ₂ := by
  obtain ⟨G₁, hG₁, hG₁c⟩ := h₁
  obtain ⟨G₂, hG₂, hG₂c⟩ := h₂
  have hG_eq : G₁ = G₂ := by
    refine Continuous.ext_on RegularPosMeasure.dense_diracCombinations hG₁c hG₂c ?_
    rintro μ ⟨s, c, rfl⟩
    apply RegularPosMeasure.toComplexMeasure_injective
    rw [← hG₁, ← hG₂, RegularPosMeasure.toComplexMeasure_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [RegularPosMeasure.toComplexMeasure_smul, map_smul, map_smul,
      RegularPosMeasure.toComplexMeasure_dirac, hdirac x]
  exact ext_of_toComplexMeasure_linear fun μ ↦ by rw [hG₁, hG₂, hG_eq]

/-- Canonical `ℂ`-bilinear extension of an `ℝ≥0`-bilinear map
`B : M⁺(X) →ₗ[ℝ≥0] M⁺(Y) →ₗ[ℝ≥0] M⁺(Z)` to `M(X) →ₗ[ℂ] M(Y) →ₗ[ℂ] M(Z)`. -/
@[expose]
def RegularPosMeasure.extendBilinear
    (B : RegularPosMeasure X →ₗ[ℝ≥0] RegularPosMeasure Y →ₗ[ℝ≥0] RegularPosMeasure Z) :
    VectorMeasure.regularSubmodule X ℂ →ₗ[ℂ]
      VectorMeasure.regularSubmodule Y ℂ →ₗ[ℂ] VectorMeasure.regularSubmodule Z ℂ :=
  RegularPosMeasure.extendToModule (fun μ ↦ RegularPosMeasure.extendLinear (B μ))
    (fun a b ↦ ext_of_toComplexMeasure_linear fun σ ↦ by
      simp only [LinearMap.add_apply, RegularPosMeasure.extendLinear_toComplexMeasure,
        ← RegularPosMeasure.toComplexMeasure_add]
      rw [LinearMap.map_add, LinearMap.add_apply])
    (fun r a ↦ ext_of_toComplexMeasure_linear fun σ ↦ by
      simp only [LinearMap.smul_apply, RegularPosMeasure.extendLinear_toComplexMeasure,
        ← RegularPosMeasure.toComplexMeasure_smul]
      rw [LinearMap.map_smul, LinearMap.smul_apply])

@[simp]
theorem RegularPosMeasure.extendBilinear_toComplexMeasure
    (B : RegularPosMeasure X →ₗ[ℝ≥0] RegularPosMeasure Y →ₗ[ℝ≥0] RegularPosMeasure Z)
    (μ : RegularPosMeasure X) (ν : RegularPosMeasure Y) :
    RegularPosMeasure.extendBilinear B μ.toComplexMeasure ν.toComplexMeasure =
      (B μ ν).toComplexMeasure := by
  simp [RegularPosMeasure.extendBilinear, RegularPosMeasure.extendLinear_toComplexMeasure]

@[simp]
theorem RegularPosMeasure.extendBilinear_dirac
    (B : RegularPosMeasure X →ₗ[ℝ≥0] RegularPosMeasure Y →ₗ[ℝ≥0] RegularPosMeasure Z)
    (x : X) (y : Y) :
    RegularPosMeasure.extendBilinear B (VectorMeasure.regularSubmodule.dirac x)
      (VectorMeasure.regularSubmodule.dirac y) =
      (B (RegularPosMeasure.dirac x) (RegularPosMeasure.dirac y)).toComplexMeasure := by
  rw [← RegularPosMeasure.toComplexMeasure_dirac, ← RegularPosMeasure.toComplexMeasure_dirac,
    RegularPosMeasure.extendBilinear_toComplexMeasure]

/-- If `B : M⁺(X) →ₗ[ℝ≥0] M⁺(Y) →ₗ[ℝ≥0] M⁺(Z)` is jointly continuous in the cone topology, then
`extendBilinear B` is positive continuous. -/
theorem isPosContinuousBilinear_extendBilinear
    (B : RegularPosMeasure X →ₗ[ℝ≥0] RegularPosMeasure Y →ₗ[ℝ≥0] RegularPosMeasure Z)
    (hB : Continuous (Function.uncurry fun μ ν ↦ B μ ν)) :
    IsPosContinuousBilinear (RegularPosMeasure.extendBilinear B) :=
  ⟨fun μ ν ↦ B μ ν, RegularPosMeasure.extendBilinear_toComplexMeasure B, hB⟩

/-- Two `ℂ`-bilinear maps `M(X) →ₗ[ℂ] M(Y) →ₗ[ℂ] M(Z)` agreeing on all pairs of positive regular
measures are equal. -/
theorem ext_of_toComplexMeasure_bilinear
    {Ψ₁ Ψ₂ : VectorMeasure.regularSubmodule X ℂ →ₗ[ℂ]
      VectorMeasure.regularSubmodule Y ℂ →ₗ[ℂ] VectorMeasure.regularSubmodule Z ℂ}
    (h : ∀ (μ : RegularPosMeasure X) (ν : RegularPosMeasure Y),
      Ψ₁ μ.toComplexMeasure ν.toComplexMeasure = Ψ₂ μ.toComplexMeasure ν.toComplexMeasure) :
    Ψ₁ = Ψ₂ := by
  ext μ ν
  rw [RegularPosMeasure.complexDecomp_eq μ]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply]
  have heq : ∀ a : RegularPosMeasure X,
      Ψ₁ a.toComplexMeasure ν = Ψ₂ a.toComplexMeasure ν := fun a ↦
    LinearMap.congr_fun (ext_of_toComplexMeasure_linear fun b ↦ h a b) ν
  simp only [heq]

/-- Uniqueness of positive-continuous bilinear maps: two positive-continuous `ℂ`-bilinear maps
`M(X) →ₗ[ℂ] M(Y) →ₗ[ℂ] M(Z)` that agree on all pairs of Dirac measures are equal. -/
theorem ext_of_dirac_of_isPosContinuousBilinear [T2Space X]
    [T2Space Y] [T2Space Z] [LocallyCompactSpace Z]
    {Ψ₁ Ψ₂ : VectorMeasure.regularSubmodule X ℂ →ₗ[ℂ]
      VectorMeasure.regularSubmodule Y ℂ →ₗ[ℂ] VectorMeasure.regularSubmodule Z ℂ}
    (h₁ : IsPosContinuousBilinear Ψ₁) (h₂ : IsPosContinuousBilinear Ψ₂)
    (hdirac : ∀ (x : X) (y : Y),
      Ψ₁ (VectorMeasure.regularSubmodule.dirac x) (VectorMeasure.regularSubmodule.dirac y) =
        Ψ₂ (VectorMeasure.regularSubmodule.dirac x) (VectorMeasure.regularSubmodule.dirac y)) :
    Ψ₁ = Ψ₂ := by
  obtain ⟨P₁, hP₁, hP₁c⟩ := h₁
  obtain ⟨P₂, hP₂, hP₂c⟩ := h₂
  have hP_eq : Function.uncurry P₁ = Function.uncurry P₂ := by
    refine Continuous.ext_on
      (RegularPosMeasure.dense_diracCombinations.prod RegularPosMeasure.dense_diracCombinations)
      hP₁c hP₂c ?_
    rintro ⟨μ, ν⟩ ⟨⟨s, c, rfl⟩, ⟨t, d, rfl⟩⟩
    apply RegularPosMeasure.toComplexMeasure_injective
    change (P₁ (∑ x ∈ s, c x • RegularPosMeasure.dirac x)
        (∑ y ∈ t, d y • RegularPosMeasure.dirac y)).toComplexMeasure =
      (P₂ (∑ x ∈ s, c x • RegularPosMeasure.dirac x)
        (∑ y ∈ t, d y • RegularPosMeasure.dirac y)).toComplexMeasure
    rw [← hP₁, ← hP₂, RegularPosMeasure.toComplexMeasure_sum,
      RegularPosMeasure.toComplexMeasure_sum]
    have hsum1 :
        Ψ₁ (∑ x ∈ s, (c x • RegularPosMeasure.dirac x).toComplexMeasure)
          (∑ y ∈ t, (d y • RegularPosMeasure.dirac y).toComplexMeasure) =
        ∑ x ∈ s, Ψ₁ (c x • RegularPosMeasure.dirac x).toComplexMeasure
          (∑ y ∈ t, (d y • RegularPosMeasure.dirac y).toComplexMeasure) := by
      have h := LinearMap.congr_fun
        (map_sum Ψ₁ (fun x ↦ (c x • RegularPosMeasure.dirac x).toComplexMeasure) s)
        (∑ y ∈ t, (d y • RegularPosMeasure.dirac y).toComplexMeasure)
      simpa only [LinearMap.sum_apply] using h
    have hsum2 :
        Ψ₂ (∑ x ∈ s, (c x • RegularPosMeasure.dirac x).toComplexMeasure)
          (∑ y ∈ t, (d y • RegularPosMeasure.dirac y).toComplexMeasure) =
        ∑ x ∈ s, Ψ₂ (c x • RegularPosMeasure.dirac x).toComplexMeasure
          (∑ y ∈ t, (d y • RegularPosMeasure.dirac y).toComplexMeasure) := by
      have h := LinearMap.congr_fun
        (map_sum Ψ₂ (fun x ↦ (c x • RegularPosMeasure.dirac x).toComplexMeasure) s)
        (∑ y ∈ t, (d y • RegularPosMeasure.dirac y).toComplexMeasure)
      simpa only [LinearMap.sum_apply] using h
    rw [hsum1, hsum2]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [RegularPosMeasure.toComplexMeasure_smul, map_smul, map_smul]
    simp only [LinearMap.smul_apply]
    congr 1
    rw [map_sum (Ψ₁ (RegularPosMeasure.dirac x).toComplexMeasure) _ t,
      map_sum (Ψ₂ (RegularPosMeasure.dirac x).toComplexMeasure) _ t]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [RegularPosMeasure.toComplexMeasure_smul,
      map_smul (Ψ₁ _) (d y : ℂ) (RegularPosMeasure.dirac y).toComplexMeasure,
      map_smul (Ψ₂ _) (d y : ℂ) (RegularPosMeasure.dirac y).toComplexMeasure]
    simp only [RegularPosMeasure.toComplexMeasure_dirac, hdirac x y]
  exact ext_of_toComplexMeasure_bilinear fun μ ν ↦ by
    rw [hP₁, hP₂]
    exact congrArg RegularPosMeasure.toComplexMeasure (congrFun hP_eq (μ, ν))

/-- Pushforward of complex regular Borel measures along a continuous map `φ : C(X, Y)`, defined as
the canonical `ℂ`-linear extension of `RegularPosMeasure.mapLinear φ`. -/
@[expose]
def mapComplexMeasure (φ : C(X, Y)) :
    VectorMeasure.regularSubmodule X ℂ →ₗ[ℂ] VectorMeasure.regularSubmodule Y ℂ :=
  RegularPosMeasure.extendLinear (RegularPosMeasure.mapLinear φ)

@[simp]
theorem mapComplexMeasure_toComplexMeasure (φ : C(X, Y)) (μ : RegularPosMeasure X) :
    mapComplexMeasure φ μ.toComplexMeasure = (μ.map φ).toComplexMeasure :=
  RegularPosMeasure.extendLinear_toComplexMeasure (RegularPosMeasure.mapLinear φ) μ

@[simp]
theorem mapComplexMeasure_dirac (φ : C(X, Y)) (x : X) :
    mapComplexMeasure φ (VectorMeasure.regularSubmodule.dirac x) =
      VectorMeasure.regularSubmodule.dirac (φ x) := by
  rw [← RegularPosMeasure.toComplexMeasure_dirac, mapComplexMeasure_toComplexMeasure,
    RegularPosMeasure.map_dirac, RegularPosMeasure.toComplexMeasure_dirac]

/-- Pushforward of complex regular Borel measures along a continuous map is positive continuous. -/
theorem isPosContinuousLinear_mapComplexMeasure [T2Space X] [LocallyCompactSpace X] (φ : C(X, Y)) :
    IsPosContinuousLinear (mapComplexMeasure φ) :=
  isPosContinuousLinear_extendLinear (RegularPosMeasure.mapLinear φ)
    (RegularPosMeasure.continuous_map φ)

end Extensions

end PaperLib.MeasureTheory

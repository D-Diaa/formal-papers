/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import Mathlib.Basic.Real.Basic
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Measure Convolution Banach Algebra and Fourier–Stieltjes Transforms

Constructs convolution on finite signed and complex Borel measures over a measurable additive
monoid `G`, proves Fubini pairing via `VectorMeasure.scalarRNDeriv` and total-variation
submultiplicativity, packages the unital Banach algebra `ConvMeasureAlgebra G` (`NormedCommRing`
on `[AddCommMonoid G]`) under the total-variation norm, and develops `fourierStieltjesReal` on `ℝ`
with multiplicativity and uniqueness, proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.signedMeasureConv`, `MeasureTheory.complexMeasureConv`,
  `MeasureTheory.integral_complexMeasureConv`, `MeasureTheory.variation_complexMeasureConv_le`.
* `MeasureTheory.ConvMeasureAlgebra`, `MeasureTheory.ConvMeasureAlgebra.instNormedRing`,
  `MeasureTheory.ConvMeasureAlgebra.instNormedCommRing`,
  `MeasureTheory.ConvMeasureAlgebra.instCompleteSpace`.
* `MeasureTheory.fourierStieltjesReal`, `MeasureTheory.ConvMeasureAlgebra.fourierStieltjesAlgHom`,
  `MeasureTheory.fourierStieltjesReal_conv`, `MeasureTheory.eq_of_fourierStieltjesReal_eq`.
-/

@[expose] public section

noncomputable section

open Complex Filter Set TopologicalSpace Topology
open scoped MeasureTheory ENNReal NNReal Topology ComplexConjugate

namespace MeasureTheory

/-! ### 1. Convolution of signed and complex measures, Fubini pairing, and variation bound -/

section MeasureConvolution

section Helpers
variable {G : Type*} [MeasurableSpace G]
private lemma toSignedMeasure_jd (σ : SignedMeasure G) :
    σ.toJordanDecomposition.posPart.toSignedMeasure -
      σ.toJordanDecomposition.negPart.toSignedMeasure = σ :=
  σ.toSignedMeasure_toJordanDecomposition

private lemma complexMeasure_eq_iff {μ ν : ComplexMeasure G} :
    μ = ν ↔ μ.re = ν.re ∧ μ.im = ν.im :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ by
    rw [← μ.toComplexMeasure_to_signedMeasure, ← ν.toComplexMeasure_to_signedMeasure, h1, h2]⟩

private lemma smul_toSignedMeasure_dirac (z : G) (r : ℝ) :
    VectorMeasure.dirac z r = r • (Measure.dirac z).toSignedMeasure := by
  ext s hs; by_cases hz : z ∈ s <;> simp [Measure.toSignedMeasure_apply_measurable hs,
    measureReal_def, Measure.dirac_apply' _ hs, hs, hz]

private lemma re_smul_complex (c : ℂ) (μ : ComplexMeasure G) :
    (c • μ).re = c.re • μ.re - c.im • μ.im := VectorMeasure.ext fun s _ ↦ Complex.mul_re c (μ s)

private lemma im_smul_complex (c : ℂ) (μ : ComplexMeasure G) :
    (c • μ).im = c.re • μ.im + c.im • μ.re := VectorMeasure.ext fun s _ ↦ Complex.mul_im c (μ s)

private lemma toSignedMeasure_add_jd (σ₁ σ₂ : SignedMeasure G) : σ₁ + σ₂ =
    (σ₁.toJordanDecomposition.posPart + σ₂.toJordanDecomposition.posPart).toSignedMeasure -
    (σ₁.toJordanDecomposition.negPart + σ₂.toJordanDecomposition.negPart).toSignedMeasure := by
  simp only [Measure.toSignedMeasure_add]
  conv_lhs => rw [← toSignedMeasure_jd σ₁, ← toSignedMeasure_jd σ₂]
  abel

private lemma toSignedMeasure_nnreal_smul (c : ℝ≥0) (σ : SignedMeasure G) : (c : ℝ) • σ =
    (c • σ.toJordanDecomposition.posPart).toSignedMeasure -
    (c • σ.toJordanDecomposition.negPart).toSignedMeasure := by
  conv_lhs => rw [← toSignedMeasure_jd σ]
  rw [← NNReal.smul_def, smul_sub, ← Measure.toSignedMeasure_smul, ← Measure.toSignedMeasure_smul]

private lemma dirac_complex_one_parts (z : G) :
    ComplexMeasure.re (VectorMeasure.dirac z (1 : ℂ)) = (Measure.dirac z).toSignedMeasure ∧
      ComplexMeasure.im (VectorMeasure.dirac z (1 : ℂ)) = 0 := by
  refine ⟨VectorMeasure.ext fun s hs ↦ ?_, VectorMeasure.ext fun s hs ↦ ?_⟩
  · change ((VectorMeasure.dirac z (1 : ℂ)) s).re = _
    rw [Measure.toSignedMeasure_apply_measurable hs, measureReal_def, Measure.dirac_apply' _ hs]
    by_cases hz : z ∈ s <;> simp [hs, hz]
  · change ((VectorMeasure.dirac z (1 : ℂ)) s).im = 0; by_cases hz : z ∈ s <;> simp [hs, hz]
end Helpers

variable {G : Type*} [MeasurableSpace G] [AddMonoid G]

/-- Convolution of two finite signed Borel measures via Hahn–Jordan parts and `Measure.conv`. -/
def signedMeasureConv (σ τ : SignedMeasure G) : SignedMeasure G :=
  (σ.toJordanDecomposition.posPart.conv τ.toJordanDecomposition.posPart +
    σ.toJordanDecomposition.negPart.conv τ.toJordanDecomposition.negPart).toSignedMeasure -
  (σ.toJordanDecomposition.posPart.conv τ.toJordanDecomposition.negPart +
    σ.toJordanDecomposition.negPart.conv τ.toJordanDecomposition.posPart).toSignedMeasure

theorem signedMeasureConv_def (σ τ : SignedMeasure G) :
    signedMeasureConv σ τ =
      (σ.toJordanDecomposition.posPart.conv τ.toJordanDecomposition.posPart +
        σ.toJordanDecomposition.negPart.conv τ.toJordanDecomposition.negPart).toSignedMeasure -
      (σ.toJordanDecomposition.posPart.conv τ.toJordanDecomposition.negPart +
        σ.toJordanDecomposition.negPart.conv τ.toJordanDecomposition.posPart).toSignedMeasure :=
  rfl

/-- Convolution of two finite complex Borel measures via real and imaginary signed parts. -/
def complexMeasureConv (μ ν : ComplexMeasure G) : ComplexMeasure G :=
  SignedMeasure.toComplexMeasure
    (signedMeasureConv μ.re ν.re - signedMeasureConv μ.im ν.im)
    (signedMeasureConv μ.re ν.im + signedMeasureConv μ.im ν.re)

theorem complexMeasureConv_def (μ ν : ComplexMeasure G) :
    complexMeasureConv μ ν = SignedMeasure.toComplexMeasure
      (signedMeasureConv μ.re ν.re - signedMeasureConv μ.im ν.im)
      (signedMeasureConv μ.re ν.im + signedMeasureConv μ.im ν.re) := rfl

@[simp] theorem complexMeasureConv_re (μ ν : ComplexMeasure G) :
    (complexMeasureConv μ ν).re = signedMeasureConv μ.re ν.re - signedMeasureConv μ.im ν.im := rfl

@[simp] theorem complexMeasureConv_im (μ ν : ComplexMeasure G) :
    (complexMeasureConv μ ν).im = signedMeasureConv μ.re ν.im + signedMeasureConv μ.im ν.re := rfl

variable [MeasurableAdd₂ G]

/-- Representation independence of `signedMeasureConv` for differences of finite measures. -/
theorem signedMeasureConv_eq_of_sub {σ τ : SignedMeasure G}
    {ρ₁ ρ₂ η₁ η₂ : Measure G} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    [IsFiniteMeasure η₁] [IsFiniteMeasure η₂]
    (hσ : σ = ρ₁.toSignedMeasure - ρ₂.toSignedMeasure)
    (hτ : τ = η₁.toSignedMeasure - η₂.toSignedMeasure) :
    signedMeasureConv σ τ =
      (ρ₁.conv η₁ + ρ₂.conv η₂).toSignedMeasure -
        (ρ₁.conv η₂ + ρ₂.conv η₁).toSignedMeasure := by
  set sp := σ.toJordanDecomposition.posPart; set sn := σ.toJordanDecomposition.negPart
  set tp := τ.toJordanDecomposition.posPart; set tn := τ.toJordanDecomposition.negPart
  have h1 : sp + ρ₂ = sn + ρ₁ := by
    rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff, Measure.toSignedMeasure_add,
      Measure.toSignedMeasure_add, eq_add_of_sub_eq ((toSignedMeasure_jd σ).trans hσ)]; abel
  have h2 : tp + η₂ = tn + η₁ := by
    rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff, Measure.toSignedMeasure_add,
      Measure.toSignedMeasure_add, eq_add_of_sub_eq ((toSignedMeasure_jd τ).trans hτ)]; abel
  have hL (η : Measure G) [IsFiniteMeasure η] : (sp.conv η).toSignedMeasure -
      (sn.conv η).toSignedMeasure = (ρ₁.conv η).toSignedMeasure - (ρ₂.conv η).toSignedMeasure :=
    sub_eq_sub_iff_add_eq_add.mpr <| by
      have heq := Measure.toSignedMeasure_congr (congrArg (·.conv η) h1)
      simp only [Measure.add_conv, Measure.toSignedMeasure_add] at heq
      exact heq.trans (add_comm _ _)
  have hR (ρ : Measure G) [IsFiniteMeasure ρ] : (ρ.conv tp).toSignedMeasure -
      (ρ.conv tn).toSignedMeasure = (ρ.conv η₁).toSignedMeasure - (ρ.conv η₂).toSignedMeasure :=
    sub_eq_sub_iff_add_eq_add.mpr <| by
      have heq := Measure.toSignedMeasure_congr (congrArg (ρ.conv ·) h2)
      simp only [Measure.conv_add, Measure.toSignedMeasure_add] at heq
      exact heq.trans (add_comm _ _)
  simp only [signedMeasureConv_def, Measure.toSignedMeasure_add]
  have hA : ((sp.conv tp).toSignedMeasure + (sn.conv tn).toSignedMeasure) -
      ((sp.conv tn).toSignedMeasure + (sn.conv tp).toSignedMeasure) =
      ((sp.conv tp).toSignedMeasure - (sn.conv tp).toSignedMeasure) -
      ((sp.conv tn).toSignedMeasure - (sn.conv tn).toSignedMeasure) := by abel
  rw [hA, hL tp, hL tn, show ((ρ₁.conv tp).toSignedMeasure - (ρ₂.conv tp).toSignedMeasure) -
      ((ρ₁.conv tn).toSignedMeasure - (ρ₂.conv tn).toSignedMeasure) =
      ((ρ₁.conv tp).toSignedMeasure - (ρ₁.conv tn).toSignedMeasure) -
      ((ρ₂.conv tp).toSignedMeasure - (ρ₂.conv tn).toSignedMeasure) by abel, hR ρ₁, hR ρ₂]
  abel

@[simp] theorem signedMeasureConv_toSignedMeasure (ρ₁ ρ₂ : Measure G) [IsFiniteMeasure ρ₁]
    [IsFiniteMeasure ρ₂] :
    signedMeasureConv ρ₁.toSignedMeasure ρ₂.toSignedMeasure = (ρ₁.conv ρ₂).toSignedMeasure := by
  simpa using signedMeasureConv_eq_of_sub (ρ₁ := ρ₁) (ρ₂ := 0) (η₁ := ρ₂) (η₂ := 0)
    (by simp) (by simp)

@[simp] theorem signedMeasureConv_zero_left (τ : SignedMeasure G) : signedMeasureConv 0 τ = 0 := by
  simpa using signedMeasureConv_eq_of_sub (ρ₁ := 0) (ρ₂ := 0) (by simp) (toSignedMeasure_jd τ).symm

@[simp] theorem signedMeasureConv_zero_right (σ : SignedMeasure G) : signedMeasureConv σ 0 = 0 := by
  simpa using signedMeasureConv_eq_of_sub (η₁ := 0) (η₂ := 0) (toSignedMeasure_jd σ).symm (by simp)

@[simp] theorem signedMeasureConv_neg_left (σ τ : SignedMeasure G) :
    signedMeasureConv (-σ) τ = -signedMeasureConv σ τ := by
  rw [signedMeasureConv_eq_of_sub (by rw [← neg_sub, toSignedMeasure_jd])
    (toSignedMeasure_jd τ).symm, signedMeasureConv_def]
  simp only [Measure.toSignedMeasure_add]; abel

@[simp] theorem signedMeasureConv_neg_right (σ τ : SignedMeasure G) :
    signedMeasureConv σ (-τ) = -signedMeasureConv σ τ := by
  rw [signedMeasureConv_eq_of_sub (toSignedMeasure_jd σ).symm
    (by rw [← neg_sub, toSignedMeasure_jd]), signedMeasureConv_def]
  simp only [Measure.toSignedMeasure_add]; abel

theorem signedMeasureConv_add_left (σ₁ σ₂ τ : SignedMeasure G) :
    signedMeasureConv (σ₁ + σ₂) τ = signedMeasureConv σ₁ τ + signedMeasureConv σ₂ τ := by
  rw [signedMeasureConv_eq_of_sub (toSignedMeasure_add_jd σ₁ σ₂) (toSignedMeasure_jd τ).symm]
  simp only [Measure.add_conv, Measure.toSignedMeasure_add, signedMeasureConv_def]; abel

theorem signedMeasureConv_add_right (σ τ₁ τ₂ : SignedMeasure G) :
    signedMeasureConv σ (τ₁ + τ₂) = signedMeasureConv σ τ₁ + signedMeasureConv σ τ₂ := by
  rw [signedMeasureConv_eq_of_sub (toSignedMeasure_jd σ).symm (toSignedMeasure_add_jd τ₁ τ₂)]
  simp only [Measure.conv_add, Measure.toSignedMeasure_add, signedMeasureConv_def]; abel

theorem signedMeasureConv_sub_left (σ₁ σ₂ τ : SignedMeasure G) :
    signedMeasureConv (σ₁ - σ₂) τ = signedMeasureConv σ₁ τ - signedMeasureConv σ₂ τ := by
  rw [sub_eq_add_neg, signedMeasureConv_add_left, signedMeasureConv_neg_left, ← sub_eq_add_neg]

theorem signedMeasureConv_sub_right (σ τ₁ τ₂ : SignedMeasure G) :
    signedMeasureConv σ (τ₁ - τ₂) = signedMeasureConv σ τ₁ - signedMeasureConv σ τ₂ := by
  rw [sub_eq_add_neg, signedMeasureConv_add_right, signedMeasureConv_neg_right, ← sub_eq_add_neg]

@[simp] theorem signedMeasureConv_smul_left (c : ℝ) (σ τ : SignedMeasure G) :
    signedMeasureConv (c • σ) τ = c • signedMeasureConv σ τ := by
  have hnn (k : ℝ≥0) : signedMeasureConv ((k : ℝ) • σ) τ = (k : ℝ) • signedMeasureConv σ τ := by
    have hc (ρ η : Measure G) [IsFiniteMeasure η] : (k • ρ).conv η = k • (ρ.conv η) :=
      Measure.conv_smul_left ρ η (k : ℝ≥0∞)
    rw [signedMeasureConv_eq_of_sub (toSignedMeasure_nnreal_smul k σ) (toSignedMeasure_jd τ).symm]
    simp only [hc, ← smul_add, Measure.toSignedMeasure_smul, ← smul_sub, signedMeasureConv_def,
      NNReal.smul_def]
  by_cases hc : 0 ≤ c
  · lift c to ℝ≥0 using hc; exact hnn c
  · lift -c to ℝ≥0 using (by linarith) with k hk
    rw [show c = -(k : ℝ) by linarith, neg_smul, signedMeasureConv_neg_left, hnn k, neg_smul]

@[simp] theorem signedMeasureConv_smul_right (c : ℝ) (σ τ : SignedMeasure G) :
    signedMeasureConv σ (c • τ) = c • signedMeasureConv σ τ := by
  have hnn (k : ℝ≥0) : signedMeasureConv σ ((k : ℝ) • τ) = (k : ℝ) • signedMeasureConv σ τ := by
    have hc (ρ η : Measure G) [IsFiniteMeasure η] : ρ.conv (k • η) = k • (ρ.conv η) :=
      Measure.conv_smul_right ρ η (k : ℝ≥0∞)
    rw [signedMeasureConv_eq_of_sub (toSignedMeasure_jd σ).symm (toSignedMeasure_nnreal_smul k τ)]
    simp only [hc, ← smul_add, Measure.toSignedMeasure_smul, ← smul_sub, signedMeasureConv_def,
      NNReal.smul_def]
  by_cases hc : 0 ≤ c
  · lift c to ℝ≥0 using hc; exact hnn c
  · lift -c to ℝ≥0 using (by linarith) with k hk
    rw [show c = -(k : ℝ) by linarith, neg_smul, signedMeasureConv_neg_right, hnn k, neg_smul]

theorem signedMeasureConv_assoc (σ₁ σ₂ σ₃ : SignedMeasure G) :
    signedMeasureConv (signedMeasureConv σ₁ σ₂) σ₃ =
      signedMeasureConv σ₁ (signedMeasureConv σ₂ σ₃) := by
  conv_lhs => rw [← toSignedMeasure_jd σ₁, ← toSignedMeasure_jd σ₂, ← toSignedMeasure_jd σ₃]
  conv_rhs => rw [← toSignedMeasure_jd σ₁, ← toSignedMeasure_jd σ₂, ← toSignedMeasure_jd σ₃]
  simp only [signedMeasureConv_sub_left, signedMeasureConv_sub_right,
    signedMeasureConv_toSignedMeasure, Measure.conv_assoc]

theorem signedMeasureConv_comm {H : Type*} [MeasurableSpace H] [AddCommMonoid H]
    [MeasurableAdd₂ H] (σ τ : SignedMeasure H) :
    signedMeasureConv σ τ = signedMeasureConv τ σ := by
  simp only [signedMeasureConv_def]; congr 1
  · exact Measure.toSignedMeasure_congr (by simp only [Measure.conv_comm])
  · exact Measure.toSignedMeasure_congr (by simp only [Measure.conv_comm, add_comm])

@[simp] theorem signedMeasureConv_dirac_zero_left (σ : SignedMeasure G) :
    signedMeasureConv (VectorMeasure.dirac 0 1) σ = σ := by
  rw [smul_toSignedMeasure_dirac 0 1, one_smul]; conv_lhs => rw [← toSignedMeasure_jd σ]
  rw [signedMeasureConv_sub_right, signedMeasureConv_toSignedMeasure,
    signedMeasureConv_toSignedMeasure, Measure.toSignedMeasure_congr (Measure.dirac_zero_conv _),
    Measure.toSignedMeasure_congr (Measure.dirac_zero_conv _), toSignedMeasure_jd]

@[simp] theorem signedMeasureConv_dirac_zero_right (σ : SignedMeasure G) :
    signedMeasureConv σ (VectorMeasure.dirac 0 1) = σ := by
  rw [smul_toSignedMeasure_dirac 0 1, one_smul]; conv_lhs => rw [← toSignedMeasure_jd σ]
  rw [signedMeasureConv_sub_left, signedMeasureConv_toSignedMeasure,
    signedMeasureConv_toSignedMeasure, Measure.toSignedMeasure_congr (Measure.conv_dirac_zero _),
    Measure.toSignedMeasure_congr (Measure.conv_dirac_zero _), toSignedMeasure_jd]

@[simp] theorem signedMeasureConv_dirac_dirac (x y : G) (a b : ℝ) :
    signedMeasureConv (VectorMeasure.dirac x a) (VectorMeasure.dirac y b) =
      VectorMeasure.dirac (x + y) (a * b) := by
  rw [smul_toSignedMeasure_dirac x a, smul_toSignedMeasure_dirac y b,
    smul_toSignedMeasure_dirac (x + y) (a * b), signedMeasureConv_smul_left,
    signedMeasureConv_smul_right, signedMeasureConv_toSignedMeasure,
    Measure.toSignedMeasure_congr (Measure.dirac_conv_dirac x y), smul_smul]

@[simp] theorem complexMeasureConv_zero_left (ν : ComplexMeasure G) :
    complexMeasureConv 0 ν = 0 := complexMeasure_eq_iff.mpr
  ⟨by simp only [complexMeasureConv_re, map_zero, signedMeasureConv_zero_left, sub_zero],
   by simp only [complexMeasureConv_im, map_zero, signedMeasureConv_zero_left, add_zero]⟩

@[simp] theorem complexMeasureConv_zero_right (μ : ComplexMeasure G) :
    complexMeasureConv μ 0 = 0 := complexMeasure_eq_iff.mpr
  ⟨by simp only [complexMeasureConv_re, map_zero, signedMeasureConv_zero_right, sub_zero],
   by simp only [complexMeasureConv_im, map_zero, signedMeasureConv_zero_right, add_zero]⟩

@[simp] theorem complexMeasureConv_neg_left (μ ν : ComplexMeasure G) :
    complexMeasureConv (-μ) ν = -complexMeasureConv μ ν := by
  rw [complexMeasure_eq_iff]; simp only [complexMeasureConv_re, complexMeasureConv_im, map_neg,
    signedMeasureConv_neg_left]; constructor <;> abel

@[simp] theorem complexMeasureConv_neg_right (μ ν : ComplexMeasure G) :
    complexMeasureConv μ (-ν) = -complexMeasureConv μ ν := by
  rw [complexMeasure_eq_iff]; simp only [complexMeasureConv_re, complexMeasureConv_im, map_neg,
    signedMeasureConv_neg_right]; constructor <;> abel

theorem complexMeasureConv_add_left (μ₁ μ₂ ν : ComplexMeasure G) :
    complexMeasureConv (μ₁ + μ₂) ν = complexMeasureConv μ₁ ν + complexMeasureConv μ₂ ν := by
  rw [complexMeasure_eq_iff]; simp only [complexMeasureConv_re, complexMeasureConv_im, map_add,
    signedMeasureConv_add_left]; constructor <;> abel

theorem complexMeasureConv_add_right (μ ν₁ ν₂ : ComplexMeasure G) :
    complexMeasureConv μ (ν₁ + ν₂) = complexMeasureConv μ ν₁ + complexMeasureConv μ ν₂ := by
  rw [complexMeasure_eq_iff]; simp only [complexMeasureConv_re, complexMeasureConv_im, map_add,
    signedMeasureConv_add_right]; constructor <;> abel

theorem complexMeasureConv_sub_left (μ₁ μ₂ ν : ComplexMeasure G) :
    complexMeasureConv (μ₁ - μ₂) ν = complexMeasureConv μ₁ ν - complexMeasureConv μ₂ ν := by
  rw [sub_eq_add_neg, complexMeasureConv_add_left, complexMeasureConv_neg_left, ← sub_eq_add_neg]

theorem complexMeasureConv_sub_right (μ ν₁ ν₂ : ComplexMeasure G) :
    complexMeasureConv μ (ν₁ - ν₂) = complexMeasureConv μ ν₁ - complexMeasureConv μ ν₂ := by
  rw [sub_eq_add_neg, complexMeasureConv_add_right, complexMeasureConv_neg_right,
    ← sub_eq_add_neg]

@[simp] theorem complexMeasureConv_smul_left (c : ℂ) (μ ν : ComplexMeasure G) :
    complexMeasureConv (c • μ) ν = c • complexMeasureConv μ ν := by
  rw [complexMeasure_eq_iff, re_smul_complex, im_smul_complex]
  simp only [complexMeasureConv_re, complexMeasureConv_im, re_smul_complex, im_smul_complex,
    signedMeasureConv_sub_left, signedMeasureConv_add_left, signedMeasureConv_smul_left]
  constructor <;> module

@[simp] theorem complexMeasureConv_smul_right (c : ℂ) (μ ν : ComplexMeasure G) :
    complexMeasureConv μ (c • ν) = c • complexMeasureConv μ ν := by
  rw [complexMeasure_eq_iff, re_smul_complex, im_smul_complex]
  simp only [complexMeasureConv_re, complexMeasureConv_im, re_smul_complex, im_smul_complex,
    signedMeasureConv_sub_right, signedMeasureConv_add_right, signedMeasureConv_smul_right]
  constructor <;> module

theorem complexMeasureConv_assoc (μ₁ μ₂ μ₃ : ComplexMeasure G) :
    complexMeasureConv (complexMeasureConv μ₁ μ₂) μ₃ =
      complexMeasureConv μ₁ (complexMeasureConv μ₂ μ₃) := by
  rw [complexMeasure_eq_iff]
  simp only [complexMeasureConv_re, complexMeasureConv_im, signedMeasureConv_sub_left,
    signedMeasureConv_add_left, signedMeasureConv_sub_right, signedMeasureConv_add_right,
    signedMeasureConv_assoc]; constructor <;> abel

theorem complexMeasureConv_comm {H : Type*} [MeasurableSpace H] [AddCommMonoid H]
    [MeasurableAdd₂ H] (μ ν : ComplexMeasure H) :
    complexMeasureConv μ ν = complexMeasureConv ν μ :=
  complexMeasure_eq_iff.mpr ⟨by simp only [complexMeasureConv_re, signedMeasureConv_comm],
    by simp only [complexMeasureConv_im, signedMeasureConv_comm, add_comm]⟩

@[simp] theorem complexMeasureConv_dirac_zero_left (μ : ComplexMeasure G) :
    complexMeasureConv (VectorMeasure.dirac 0 1) μ = μ := by
  rw [complexMeasure_eq_iff, complexMeasureConv_re, complexMeasureConv_im,
    (dirac_complex_one_parts 0).1, (dirac_complex_one_parts 0).2,
    show (Measure.dirac (0 : G)).toSignedMeasure = VectorMeasure.dirac 0 1 by
      rw [smul_toSignedMeasure_dirac 0 1, one_smul]]; simp

@[simp] theorem complexMeasureConv_dirac_zero_right (μ : ComplexMeasure G) :
    complexMeasureConv μ (VectorMeasure.dirac 0 1) = μ := by
  rw [complexMeasure_eq_iff, complexMeasureConv_re, complexMeasureConv_im,
    (dirac_complex_one_parts 0).1, (dirac_complex_one_parts 0).2,
    show (Measure.dirac (0 : G)).toSignedMeasure = VectorMeasure.dirac 0 1 by
      rw [smul_toSignedMeasure_dirac 0 1, one_smul]]; simp

@[simp] theorem complexMeasureConv_dirac_dirac (x y : G) (c d : ℂ) :
    complexMeasureConv (VectorMeasure.dirac x c) (VectorMeasure.dirac y d) =
      VectorMeasure.dirac (x + y) (c * d) := by
  have hsm (z : G) (w : ℂ) : VectorMeasure.dirac z w = w • VectorMeasure.dirac z (1 : ℂ) :=
    VectorMeasure.ext fun s hs ↦ by by_cases hz : z ∈ s <;> simp [hs, hz]
  rw [hsm x c, hsm y d, hsm (x + y) (c * d), complexMeasureConv_smul_left,
    complexMeasureConv_smul_right, smul_smul]; congr 1
  rw [complexMeasure_eq_iff, complexMeasureConv_re, complexMeasureConv_im,
    (dirac_complex_one_parts x).1, (dirac_complex_one_parts x).2,
    (dirac_complex_one_parts y).1, (dirac_complex_one_parts y).2,
    (dirac_complex_one_parts (x + y)).1, (dirac_complex_one_parts (x + y)).2,
    signedMeasureConv_toSignedMeasure, signedMeasureConv_zero_left, signedMeasureConv_zero_right,
    signedMeasureConv_zero_left, sub_zero, add_zero,
    Measure.toSignedMeasure_congr (Measure.dirac_conv_dirac x y)]
  exact ⟨rfl, rfl⟩

/-! #### Fubini pairing identity and total-variation submultiplicativity -/

private lemma integrable_ind_mul_prod {α : Type*} [NormedRing α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α] {ρ₁ ρ₂ : Measure G}
    {s : Set G} (hs : MeasurableSet s) {a b : G → α} (ha : Measurable a)
    (hai : Integrable a ρ₁) (hb : Measurable b) (hbi : Integrable b ρ₂) [NormMulClass α]
    [MeasurableMul₂ α] :
    Integrable (fun p : G × G ↦ s.indicator (1 : G → α) (p.1 + p.2) * (a p.1 * b p.2))
      (ρ₁.prod ρ₂) := by
  classical
  refine (hai.mul_prod hbi).norm.mono' (((measurable_one.indicator hs).comp measurable_add).mul
    ((ha.comp measurable_fst).mul (hb.comp measurable_snd))).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [Set.indicator_apply]; split_ifs
  · simp [norm_mul]
  · simp only [zero_mul, norm_zero, norm_mul]; positivity

private lemma signedMeasureConv_withDensityᵥ_apply {ρ₁ ρ₂ : Measure G}
    [IsFiniteMeasure ρ₂] {g h : G → ℝ}
    (hg : Measurable g) (hgi : Integrable g ρ₁) (hh : Measurable h) (hhi : Integrable h ρ₂)
    {s : Set G} (hs : MeasurableSet s) :
    signedMeasureConv (ρ₁.withDensityᵥ g) (ρ₂.withDensityᵥ h) s =
      ∫ p : G × G, s.indicator 1 (p.1 + p.2) * (g p.1 * h p.2) ∂(ρ₁.prod ρ₂) := by
  have hreal {u v : G → ℝ} (hu : Measurable u) (hui : Integrable u ρ₁)
      (hv : Measurable v) (hvi : Integrable v ρ₂) :
      ((ρ₁.withDensity (fun x ↦ ENNReal.ofReal (u x))).conv
          (ρ₂.withDensity (fun y ↦ ENNReal.ofReal (v y)))).real s = ∫ p : G × G,
        s.indicator 1 (p.1 + p.2) * (max (u p.1) 0 * max (v p.2) 0) ∂(ρ₁.prod ρ₂) := by
    let a := fun x ↦ ENNReal.ofReal (u x); let b := fun y ↦ ENNReal.ofReal (v y)
    have hfin {w : G → ℝ} {ρ : Measure G} (hwi : Integrable w ρ) :
        ∫⁻ x, ENNReal.ofReal (w x) ∂ρ < ∞ :=
      (lintegral_mono fun x ↦ by
        simpa [Real.eNorm_eq_ofReal_abs] using
          ENNReal.ofReal_le_ofReal (le_abs_self (w x))).trans_lt hwi.2
    have := isFiniteMeasure_withDensity (hfin hui).ne
    have := isFiniteMeasure_withDensity (hfin hvi).ne
    have hwd : ((ρ₁.withDensity a).conv (ρ₂.withDensity b)) s =
        ∫⁻ p : G × G, s.indicator 1 (p.1 + p.2) * (a p.1 * b p.2) ∂(ρ₁.prod ρ₂) := by
      rw [← lintegral_indicator_one hs, Measure.lintegral_conv (measurable_one.indicator hs)]
      have hinner (x : G) : ∫⁻ y, s.indicator 1 (x + y) ∂(ρ₂.withDensity b) =
          ∫⁻ y, s.indicator 1 (x + y) * b y ∂ρ₂ := by
        rw [lintegral_withDensity_eq_lintegral_mul₀ (g := fun y ↦ s.indicator 1 (x + y))
          hv.ennreal_ofReal.aemeasurable
          ((measurable_one.indicator hs).comp (measurable_const_add x)).aemeasurable]
        exact lintegral_congr fun y ↦ mul_comm _ _
      simp_rw [hinner]
      rw [lintegral_withDensity_eq_lintegral_mul₀
        (g := fun x ↦ ∫⁻ y, s.indicator 1 (x + y) * b y ∂ρ₂) hu.ennreal_ofReal.aemeasurable
        (((measurable_one.indicator hs).comp measurable_add).mul
          (hv.ennreal_ofReal.comp measurable_snd)).lintegral_prod_right'.aemeasurable]
      refine (lintegral_congr fun x ↦ ?_).trans (lintegral_prod _
        (((measurable_one.indicator hs).comp measurable_add).mul
          ((hu.ennreal_ofReal.comp measurable_fst).mul
            (hv.ennreal_ofReal.comp measurable_snd))).aemeasurable).symm
      dsimp only [Pi.mul_apply, Function.comp_apply]
      rw [← lintegral_const_mul (a x) (f := fun y ↦ s.indicator 1 (x + y) * b y)
        (((measurable_one.indicator hs).comp (measurable_const_add x)).mul hv.ennreal_ofReal)]
      exact lintegral_congr fun y ↦ by ring
    rw [measureReal_def, hwd, integral_eq_lintegral_of_nonneg_ae
      (f := fun p : G × G ↦ s.indicator 1 (p.1 + p.2) * (max (u p.1) 0 * max (v p.2) 0))
      (ae_of_all _ fun p ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (mul_nonneg (le_max_right _ _) (le_max_right _ _)))
      (integrable_ind_mul_prod hs (hu.max measurable_const) hui.pos_part
        (hv.max measurable_const) hvi.pos_part).1]
    congr 1; exact lintegral_congr fun p ↦ by
      by_cases hp : p.1 + p.2 ∈ s <;> simp [a, b, hp, ENNReal.ofReal_mul (le_max_right (u p.1) 0)]
  have := isFiniteMeasure_withDensity_ofReal hgi.2
  have := isFiniteMeasure_withDensity_ofReal hgi.neg.2
  have := isFiniteMeasure_withDensity_ofReal hhi.2
  have := isFiniteMeasure_withDensity_ofReal hhi.neg.2
  rw [signedMeasureConv_eq_of_sub
    (withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hgi)
    (withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hhi)]
  have hn1 : (fun x ↦ ENNReal.ofReal (-g x)) = fun x ↦ ENNReal.ofReal ((-g) x) := rfl
  have hn2 : (fun y ↦ ENNReal.ofReal (-h y)) = fun y ↦ ENNReal.ofReal ((-h) y) := rfl
  simp only [sub_apply, Measure.toSignedMeasure_apply_measurable hs,
    measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _), hn1, hn2,
    hreal hg hgi hh hhi, hreal hg.neg hgi.neg hh.neg hhi.neg,
    hreal hg hgi hh.neg hhi.neg, hreal hg.neg hgi.neg hh hhi]
  have hp {u v : G → ℝ} (hu : Measurable u) (hui : Integrable u ρ₁)
      (hv : Measurable v) (hvi : Integrable v ρ₂) :=
    integrable_ind_mul_prod hs (hu.max measurable_const) hui.pos_part
      (hv.max measurable_const) hvi.pos_part
  have h12 : Integrable (fun p : G × G ↦
      s.indicator 1 (p.1 + p.2) * (max (g p.1) 0 * max (h p.2) 0) +
      s.indicator 1 (p.1 + p.2) * (max ((-g) p.1) 0 * max ((-h) p.2) 0)) (ρ₁.prod ρ₂) :=
    Integrable.add (hp hg hgi hh hhi) (hp hg.neg hgi.neg hh.neg hhi.neg)
  have h34 : Integrable (fun p : G × G ↦
      s.indicator 1 (p.1 + p.2) * (max (g p.1) 0 * max ((-h) p.2) 0) +
      s.indicator 1 (p.1 + p.2) * (max ((-g) p.1) 0 * max (h p.2) 0)) (ρ₁.prod ρ₂) :=
    Integrable.add (hp hg hgi hh.neg hhi.neg) (hp hg.neg hgi.neg hh hhi)
  rw [← integral_add (hp hg hgi hh hhi) (hp hg.neg hgi.neg hh.neg hhi.neg),
    ← integral_add (hp hg hgi hh.neg hhi.neg) (hp hg.neg hgi.neg hh hhi), ← integral_sub h12 h34]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only [Pi.neg_apply]
  rcases le_total (g p.1) 0 with hg0 | hg0 <;> rcases le_total (h p.2) 0 with hh0 | hh0 <;>
    simp [hg0, hh0]

/-- Exact set-measure Fubini representation for `complexMeasureConv μ ν` in terms of
`VectorMeasure.scalarRNDeriv`. -/
theorem complexMeasureConv_apply (μ ν : ComplexMeasure G) {s : Set G} (hs : MeasurableSet s) :
    complexMeasureConv μ ν s =
      ∫ p : G × G, s.indicator (1 : G → ℂ) (p.1 + p.2) *
        (VectorMeasure.scalarRNDeriv μ μ.variation p.1 *
          VectorMeasure.scalarRNDeriv ν ν.variation p.2) ∂(μ.variation.prod ν.variation) := by
  have hwd_re (η : ComplexMeasure G) := (SignedMeasure.withDensityᵥ_rnDeriv_eq_of_variation η.re
    η.variation (Measure.absolutelyContinuous_of_le (by
      simpa [VectorMeasure.scalarMeasureRealPart_eq_re] using
        VectorMeasure.variation_scalarMeasureRealPart_le η))).symm
  have hwd_im (η : ComplexMeasure G) := (SignedMeasure.withDensityᵥ_rnDeriv_eq_of_variation η.im
    η.variation (Measure.absolutelyContinuous_of_le (by
      simpa [VectorMeasure.scalarMeasureImagPart_eq_im] using
        VectorMeasure.variation_scalarMeasureImagPart_le η))).symm
  have hint_c := integrable_ind_mul_prod hs (VectorMeasure.measurable_scalarRNDeriv μ μ.variation)
    (VectorMeasure.integrable_scalarRNDeriv μ μ.variation)
    (VectorMeasure.measurable_scalarRNDeriv ν ν.variation)
    (VectorMeasure.integrable_scalarRNDeriv ν ν.variation)
  have hrn (η : ComplexMeasure G) (z : G) :
      (VectorMeasure.scalarRNDeriv η η.variation z).re = η.re.rnDeriv η.variation z ∧
      (VectorMeasure.scalarRNDeriv η η.variation z).im = η.im.rnDeriv η.variation z := by
    simp [VectorMeasure.scalarRNDeriv_def, VectorMeasure.scalarMeasureRealPart_eq_re,
      VectorMeasure.scalarMeasureImagPart_eq_im]
  have hind (z : G) : (s.indicator (1 : G → ℂ) z).re = s.indicator 1 z ∧
      (s.indicator (1 : G → ℂ) z).im = 0 := by by_cases hz : z ∈ s <;> simp [hz]
  have hsw {σ τ : SignedMeasure G} (hσ : σ = μ.variation.withDensityᵥ (σ.rnDeriv μ.variation))
      (hτ : τ = ν.variation.withDensityᵥ (τ.rnDeriv ν.variation)) :
      signedMeasureConv σ τ s = ∫ p : G × G, s.indicator 1 (p.1 + p.2) *
        (σ.rnDeriv μ.variation p.1 * τ.rnDeriv ν.variation p.2)
          ∂(μ.variation.prod ν.variation) := by
    conv_lhs => rw [hσ, hτ]
    exact signedMeasureConv_withDensityᵥ_apply (SignedMeasure.measurable_rnDeriv _ _)
      (SignedMeasure.integrable_rnDeriv _ _) (SignedMeasure.measurable_rnDeriv _ _)
      (SignedMeasure.integrable_rnDeriv _ _) hs
  have hpi (σ τ : SignedMeasure G) := integrable_ind_mul_prod hs
    (SignedMeasure.measurable_rnDeriv σ μ.variation)
    (SignedMeasure.integrable_rnDeriv σ μ.variation)
    (SignedMeasure.measurable_rnDeriv τ ν.variation)
    (SignedMeasure.integrable_rnDeriv τ ν.variation)
  have hre := Complex.reCLM.integral_comp_comm hint_c
  have him := Complex.imCLM.integral_comp_comm hint_c
  simp only [Complex.reCLM_apply] at hre; simp only [Complex.imCLM_apply] at him
  refine Complex.ext ?_ ?_
  · rw [complexMeasureConv_def, SignedMeasure.toComplexMeasure_apply, sub_apply,
      hsw (hwd_re μ) (hwd_re ν), hsw (hwd_im μ) (hwd_im ν),
      ← integral_sub (hpi μ.re ν.re) (hpi μ.im ν.im), ← hre]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      dsimp only; simp only [Complex.mul_re, (hind (p.1 + p.2)).1, (hind (p.1 + p.2)).2,
        (hrn μ p.1).1, (hrn μ p.1).2, (hrn ν p.2).1, (hrn ν p.2).2]; ring)
  · rw [complexMeasureConv_def, SignedMeasure.toComplexMeasure_apply, add_apply,
      hsw (hwd_re μ) (hwd_im ν), hsw (hwd_im μ) (hwd_re ν),
      ← integral_add (hpi μ.re ν.im) (hpi μ.im ν.re), ← him]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      dsimp only; simp only [Complex.mul_im, (hind (p.1 + p.2)).1, (hind (p.1 + p.2)).2,
        (hrn μ p.1).1, (hrn μ p.1).2, (hrn ν p.2).1, (hrn ν p.2).2]; ring)

omit [AddMonoid G] [MeasurableAdd₂ G] in
private lemma ae_prod_norm_scalarRNDeriv_eq_one (μ ν : ComplexMeasure G) :
    ∀ᵐ p : G × G ∂(μ.variation.prod ν.variation),
      ‖VectorMeasure.scalarRNDeriv μ μ.variation p.1 *
        VectorMeasure.scalarRNDeriv ν ν.variation p.2‖ = 1 := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ.variation) (ν := ν.variation)).ae
      (VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one μ),
    (Measure.quasiMeasurePreserving_snd (μ := μ.variation) (ν := ν.variation)).ae
      (VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one ν)] with p hp1 hp2
  rw [norm_mul, hp1, hp2, mul_one]

/-- Total-variation measure dominance
`(complexMeasureConv μ ν).variation ≤ μ.variation.conv ν.variation`. -/
theorem variation_complexMeasureConv_le_conv (μ ν : ComplexMeasure G) :
    (complexMeasureConv μ ν).variation ≤ μ.variation.conv ν.variation := by
  refine VectorMeasure.variation_le_of_forall_eNorm_le fun s hs ↦ ?_
  rw [complexMeasureConv_apply μ ν hs]; refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_indicator_one hs, Measure.conv,
    lintegral_map (measurable_one.indicator hs) measurable_add]
  refine lintegral_mono_ae ?_; filter_upwards [ae_prod_norm_scalarRNDeriv_eq_one μ ν] with p hp
  rw [eNorm_mul, ← ofReal_norm (VectorMeasure.scalarRNDeriv μ _ _ * _), hp,
    ENNReal.ofReal_one, mul_one]
  by_cases hmem : p.1 + p.2 ∈ s <;> simp [hmem]

private lemma integrable_comp_add_mul_rnDeriv (μ ν : ComplexMeasure G) {g : G → ℂ}
    (hg : Integrable g (μ.variation.conv ν.variation)) :
    Integrable (fun p : G × G ↦ g (p.1 + p.2) *
      (VectorMeasure.scalarRNDeriv ν ν.variation p.2 *
        VectorMeasure.scalarRNDeriv μ μ.variation p.1)) (μ.variation.prod ν.variation) := by
  have hgm := (integrable_map_measure hg.1 measurable_add.aemeasurable).mp hg
  refine hgm.norm.mono' (hgm.1.mul (((VectorMeasure.measurable_scalarRNDeriv ν ν.variation).comp
    measurable_snd).mul ((VectorMeasure.measurable_scalarRNDeriv μ μ.variation).comp
    measurable_fst)).aestronglyMeasurable) ?_
  filter_upwards [ae_prod_norm_scalarRNDeriv_eq_one μ ν] with p hp
  rw [norm_mul, mul_comm (VectorMeasure.scalarRNDeriv ν ν.variation p.2), hp, mul_one]
  exact le_rfl

private lemma integral_complexMeasureConv_prod (μ ν : ComplexMeasure G) {f : G → ℂ}
    (hf : Integrable f (μ.variation.conv ν.variation)) :
    ∫ᵛ z, f z ∂[ContinuousLinearMap.mul ℝ ℂ; complexMeasureConv μ ν] =
      ∫ p : G × G, f (p.1 + p.2) * (VectorMeasure.scalarRNDeriv ν ν.variation p.2 *
        VectorMeasure.scalarRNDeriv μ μ.variation p.1) ∂(μ.variation.prod ν.variation) := by
  let u := VectorMeasure.scalarRNDeriv μ μ.variation
  let v := VectorMeasure.scalarRNDeriv ν ν.variation
  let ρ : Measure G := μ.variation.conv ν.variation
  have hle := variation_complexMeasureConv_le_conv μ ν
  have hqmp : QuasiMeasurePreserving (fun p : G × G ↦ p.1 + p.2)
      (μ.variation.prod ν.variation) ρ :=
    ⟨measurable_add.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
  refine Integrable.induction (μ := ρ) (P := fun g ↦
    ∫ᵛ z, g z ∂[ContinuousLinearMap.mul ℝ ℂ; complexMeasureConv μ ν] =
      ∫ p : G × G, g (p.1 + p.2) * (v p.2 * u p.1) ∂(μ.variation.prod ν.variation))
    ?_ ?_ ?_ ?_ hf
  · intro c s hs _; rw [VectorMeasure.integral_indicator_const c hs,
      ContinuousLinearMap.mul_apply', complexMeasureConv_apply μ ν hs, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      by_cases hp : p.1 + p.2 ∈ s <;> simp [hp, u, v, mul_comm])
  · intro f₁ f₂ _ hf₁ hf₂ h₁ h₂; simp only [Pi.add_apply, add_mul]
    rw [VectorMeasure.integral_fun_add (hf₁.mono_measure hle) (hf₂.mono_measure hle),
      h₁, h₂, integral_add (integrable_comp_add_mul_rnDeriv μ ν hf₁)
        (integrable_comp_add_mul_rnDeriv μ ν hf₂)]
  · refine isClosed_eq
      ((LipschitzWith.of_dist_le_mul (K := 1) fun g₁ g₂ ↦ ?_).continuous)
      ((LipschitzWith.of_dist_le_mul (K := 1) fun g₁ g₂ ↦ ?_).continuous)
    · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← VectorMeasure.integral_sub
        ((L1.integrable_coeFn g₁).mono_measure hle) ((L1.integrable_coeFn g₂).mono_measure hle),
        L1.norm_eq_integral_norm]
      refine VectorMeasure.norm_integral_le_integral_norm.trans ?_
      rw [ContinuousLinearMap.opNorm_mul, one_mul]
      refine (integral_congr_ae ?_).trans_le (integral_mono_measure hle
        (ae_of_all _ fun _ ↦ norm_nonneg _) (L1.integrable_coeFn (g₁ - g₂)).norm)
      filter_upwards [(Measure.absolutelyContinuous_of_le hle).ae_eq (Lp.coeFn_sub g₁ g₂)]
        with z hz; rw [hz, Pi.sub_apply]
    · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
        ← integral_sub (integrable_comp_add_mul_rnDeriv μ ν (L1.integrable_coeFn g₁))
          (integrable_comp_add_mul_rnDeriv μ ν (L1.integrable_coeFn g₂)),
        L1.norm_eq_integral_norm]
      have hmap : ∫ z, ‖(g₁ - g₂ : Lp ℂ 1 ρ) z‖ ∂ρ =
          ∫ p : G × G, ‖(g₁ - g₂ : Lp ℂ 1 ρ) (p.1 + p.2)‖ ∂(μ.variation.prod ν.variation) :=
        integral_map (μ := μ.variation.prod ν.variation) (φ := fun p : G × G ↦ p.1 + p.2)
          measurable_add.aemeasurable (Lp.aestronglyMeasurable (g₁ - g₂)).norm
      rw [hmap]; refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
      filter_upwards [ae_prod_norm_scalarRNDeriv_eq_one μ ν,
        hqmp.ae_eq_comp (Lp.coeFn_sub g₁ g₂)] with p hp hs
      dsimp only [Function.comp_apply, Pi.sub_apply] at hs
      rw [← sub_mul, norm_mul,
        show ‖v p.2 * u p.1‖ = 1 by simpa [u, v, mul_comm] using hp, mul_one, hs]
  · intro f₁ f₂ hae _ h₁
    rw [← VectorMeasure.integral_congr_ae ((Measure.absolutelyContinuous_of_le hle).ae_eq hae),
      h₁]
    refine integral_congr_ae ?_; filter_upwards [hqmp.ae_eq_comp hae] with p hp
    dsimp only [Function.comp_apply] at hp; rw [hp]

/-- **Fubini integration identity for complex measure convolution**. -/
theorem integral_complexMeasureConv (μ ν : ComplexMeasure G) {f : G → ℂ}
    (hf : Integrable f (μ.variation.conv ν.variation)) :
    ∫ᵛ z, f z ∂[ContinuousLinearMap.mul ℝ ℂ; complexMeasureConv μ ν] =
      ∫ x, (∫ y, f (x + y) * VectorMeasure.scalarRNDeriv ν ν.variation y ∂ν.variation) *
        VectorMeasure.scalarRNDeriv μ μ.variation x ∂μ.variation := by
  rw [integral_complexMeasureConv_prod μ ν hf,
    integral_prod _ (integrable_comp_add_mul_rnDeriv μ ν hf)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp_rw [← integral_mul_const]; exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)

omit [AddMonoid G] [MeasurableAdd₂ G] in
/-- Pairing `μ` with `star (VectorMeasure.scalarRNDeriv μ μ.variation)` recovers
`μ.variation.real Set.univ`. -/
theorem integral_conj_scalarRNDeriv_eq_variation (μ : ComplexMeasure G) :
    ∫ᵛ z, star (VectorMeasure.scalarRNDeriv μ μ.variation z) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
      (μ.variation.real Set.univ : ℂ) := by
  let u := VectorMeasure.scalarRNDeriv μ μ.variation
  have hμ := (VectorMeasure.withDensityᵥ_scalarRNDeriv μ μ.variation
    Measure.AbsolutelyContinuous.rfl).symm
  have heq : ∫ᵛ z, star (u z) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
      ∫ᵛ z, star (u z) ∂[ContinuousLinearMap.mul ℝ ℂ; μ.variation.withDensityᵥ u] := by rw [← hμ]
  rw [heq, VectorMeasure.integral_mul_withDensityᵥ
    (VectorMeasure.integrable_scalarRNDeriv μ μ.variation)]
  refine (integral_congr_ae (g := fun _ : G ↦ (1 : ℂ)) ?_).trans
    (by rw [integral_const, Complex.real_smul, mul_one])
  filter_upwards [VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one μ] with z hz
  rw [RCLike.star_def, RCLike.conj_mul, hz]; norm_num

/-- Total-variation submultiplicativity for complex measure convolution. -/
theorem variation_complexMeasureConv_le (μ ν : ComplexMeasure G) :
    (complexMeasureConv μ ν).variation.real Set.univ ≤
      μ.variation.real Set.univ * ν.variation.real Set.univ := by
  let η := complexMeasureConv μ ν; let u := VectorMeasure.scalarRNDeriv η η.variation
  let f : G → ℂ := fun z ↦ if ‖u z‖ ≤ 1 then star (u z) else 0
  have hf_meas : Measurable f := Measurable.ite
    (measurableSet_le (VectorMeasure.measurable_scalarRNDeriv η η.variation).norm
      measurable_const)
    (continuous_star.measurable.comp (VectorMeasure.measurable_scalarRNDeriv η η.variation))
    measurable_zero
  have hf_bd (z : G) : ‖f z‖ ≤ 1 := by
    dsimp only [f]; split_ifs with hz
    · simpa [norm_star] using hz
    · simp
  have hf_int : Integrable f (μ.variation.conv ν.variation) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ hf_bd)
  have hpair : (η.variation.real Set.univ : ℂ) = ∫ᵛ z, f z ∂[ContinuousLinearMap.mul ℝ ℂ; η] := by
    rw [← integral_conj_scalarRNDeriv_eq_variation η]; refine VectorMeasure.integral_congr_ae ?_
    filter_upwards [VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one η] with z hz
    dsimp only [f]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hz.le hnot]
  rw [show η.variation.real Set.univ = ‖(η.variation.real Set.univ : ℂ)‖ from
      by rw [Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg],
    hpair, integral_complexMeasureConv_prod μ ν hf_int]
  refine (norm_integral_le_integral_norm _).trans <| (integral_mono_ae
      (integrable_comp_add_mul_rnDeriv μ ν hf_int).norm (integrable_const 1) ?_).trans_eq ?_
  · filter_upwards [ae_prod_norm_scalarRNDeriv_eq_one μ ν] with p hp
    rw [norm_mul, mul_comm (VectorMeasure.scalarRNDeriv ν ν.variation p.2), hp, mul_one]
    exact hf_bd _
  · rw [integral_const, smul_eq_mul, mul_one, measureReal_def, ← Set.univ_prod_univ,
      Measure.prod_prod, ENNReal.toReal_mul, measureReal_def, measureReal_def]

end MeasureConvolution

/-! ### 2. The unital commutative Banach algebra `ConvMeasureAlgebra G` -/

/-- The convolution Banach algebra `ConvMeasureAlgebra G` of finite complex Borel measures on `G`,
equipped with norm `‖a‖ = a.toMeasure.variation.real Set.univ`. -/
@[ext]
structure ConvMeasureAlgebra (G : Type*) [MeasurableSpace G] [AddMonoid G] where
  /-- Wrap a complex Borel measure as an element of `ConvMeasureAlgebra G`. -/
  toConv ::
  /-- The underlying complex Borel measure. -/
  toMeasure : ComplexMeasure G

namespace ConvMeasureAlgebra

section Basic
variable {G : Type*} [MeasurableSpace G] [AddMonoid G]

@[simp] theorem toMeasure_toConv (μ : ComplexMeasure G) : (toConv μ).toMeasure = μ := rfl

@[simp] theorem toConv_toMeasure (a : ConvMeasureAlgebra G) : toConv a.toMeasure = a := rfl

theorem toMeasure_injective :
    Function.Injective (toMeasure : ConvMeasureAlgebra G → ComplexMeasure G) :=
  fun _ _ ↦ ConvMeasureAlgebra.ext

variable (G) in
/-- Equivalence between `ConvMeasureAlgebra G` and `ComplexMeasure G`. -/
def equiv : ConvMeasureAlgebra G ≃ ComplexMeasure G :=
  ⟨toMeasure, toConv, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem equiv_apply (a : ConvMeasureAlgebra G) : equiv G a = a.toMeasure := rfl

@[simp] theorem equiv_symm_apply (μ : ComplexMeasure G) : (equiv G).symm μ = toConv μ := rfl

instance instAddCommGroup : AddCommGroup (ConvMeasureAlgebra G) := (equiv G).addCommGroup

instance instModule : Module ℂ (ConvMeasureAlgebra G) :=
  ({ equiv G with map_add' := fun _ _ ↦ rfl } : ConvMeasureAlgebra G ≃+ ComplexMeasure G).module ℂ

@[simp] theorem toMeasure_zero : (0 : ConvMeasureAlgebra G).toMeasure = 0 := rfl

@[simp] theorem toMeasure_add (a b : ConvMeasureAlgebra G) :
    (a + b).toMeasure = a.toMeasure + b.toMeasure := rfl

@[simp] theorem toMeasure_neg (a : ConvMeasureAlgebra G) : (-a).toMeasure = -a.toMeasure := rfl

@[simp] theorem toMeasure_sub (a b : ConvMeasureAlgebra G) :
    (a - b).toMeasure = a.toMeasure - b.toMeasure := rfl

@[simp] theorem toMeasure_smul (c : ℂ) (a : ConvMeasureAlgebra G) :
    (c • a).toMeasure = c • a.toMeasure := rfl

/-- Total-variation norm `‖a‖ = a.toMeasure.variation.real Set.univ` on `ConvMeasureAlgebra G`. -/
instance instNorm : Norm (ConvMeasureAlgebra G) := ⟨fun a ↦ a.toMeasure.variation.real Set.univ⟩

theorem norm_def (a : ConvMeasureAlgebra G) : ‖a‖ = a.toMeasure.variation.real Set.univ := rfl

/-- `NormedSpace.Core` witness equipping `ConvMeasureAlgebra G` with the total-variation norm. -/
theorem normedSpaceCore : NormedSpace.Core ℂ (ConvMeasureAlgebra G) where
  norm_nonneg _ := measureReal_nonneg
  norm_smul c a := by simp [norm_def, VectorMeasure.variation_smul, measureReal_def]
  norm_triangle a b := by
    simp only [norm_def, toMeasure_add, measureReal_def]
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← add_apply]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (VectorMeasure.variation_add_le Set.univ)
  norm_eq_zero_iff a := by
    rw [norm_def, measureReal_eq_zero_iff, Measure.measure_univ_eq_zero,
      VectorMeasure.variation_eq_zero, ← toMeasure_zero]; exact toMeasure_injective.eq_iff

instance instNormedAddCommGroup : NormedAddCommGroup (ConvMeasureAlgebra G) :=
  .ofCore normedSpaceCore

instance instNormedSpace : NormedSpace ℂ (ConvMeasureAlgebra G) := .ofCore normedSpaceCore

variable (G) in
/-- Isometric equivalence with `VectorMeasure.boundedVariationSubmodule G ℂ`. -/
def isometryEquivBoundedVariation :
    ConvMeasureAlgebra G ≃ᵢ VectorMeasure.boundedVariationSubmodule G ℂ where
  toFun a := ⟨a.toMeasure, VectorMeasure.mem_boundedVariationSubmodule.mpr inferInstance⟩
  invFun μ := toConv μ.1
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by simp [dist_eq_norm, norm_def]; rfl

instance instCompleteSpace : CompleteSpace (ConvMeasureAlgebra G) :=
  (isometryEquivBoundedVariation G).completeSpace_iff.mpr inferInstance

/-- Point-mass element `c δ_x` in `ConvMeasureAlgebra G`. -/
def dirac (x : G) (c : ℂ) : ConvMeasureAlgebra G := toConv (VectorMeasure.dirac x c)

@[simp] theorem toMeasure_dirac (x : G) (c : ℂ) :
    (dirac x c).toMeasure = VectorMeasure.dirac x c := rfl

@[simp] theorem norm_dirac (x : G) (c : ℂ) : ‖dirac x c‖ = ‖c‖ := by
  rw [norm_def, toMeasure_dirac, VectorMeasure.variation_dirac, measureReal_def,
    smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ x), smul_eq_mul, mul_one, toReal_eNorm]

@[simp] theorem dirac_add (x : G) (c d : ℂ) : dirac x (c + d) = dirac x c + dirac x d := by
  ext s hs; by_cases hx : x ∈ s <;> simp [hs, hx]

@[simp] theorem dirac_smul (x : G) (r c : ℂ) : dirac x (r * c) = r • dirac x c := by
  ext s hs; by_cases hx : x ∈ s <;> simp [hs, hx]

instance instOne : One (ConvMeasureAlgebra G) := ⟨dirac 0 1⟩

theorem one_def : (1 : ConvMeasureAlgebra G) = dirac 0 1 := rfl

@[simp] theorem toMeasure_one :
    (1 : ConvMeasureAlgebra G).toMeasure = VectorMeasure.dirac 0 1 := rfl

instance instNormOneClass : NormOneClass (ConvMeasureAlgebra G) where
  norm_one := by rw [one_def, norm_dirac, norm_one]
end Basic

section Algebra
variable {G : Type*} [MeasurableSpace G] [AddMonoid G] [MeasurableAdd₂ G]
instance instMul : Mul (ConvMeasureAlgebra G) :=
  ⟨fun a b ↦ toConv (complexMeasureConv a.toMeasure b.toMeasure)⟩

omit [MeasurableAdd₂ G] in
@[simp] theorem toMeasure_mul (a b : ConvMeasureAlgebra G) :
    (a * b).toMeasure = complexMeasureConv a.toMeasure b.toMeasure := rfl

theorem norm_mul_le (a b : ConvMeasureAlgebra G) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ :=
  variation_complexMeasureConv_le a.toMeasure b.toMeasure

@[simp] theorem dirac_mul_dirac (x y : G) (c d : ℂ) :
    dirac x c * dirac y d = dirac (x + y) (c * d) :=
  toMeasure_injective (complexMeasureConv_dirac_dirac x y c d)

instance instNormedRing : NormedRing (ConvMeasureAlgebra G) where
  __ := instNormedAddCommGroup; __ := instMul; __ := instOne
  mul_assoc _ _ _ := toMeasure_injective (complexMeasureConv_assoc _ _ _)
  one_mul _ := toMeasure_injective (complexMeasureConv_dirac_zero_left _)
  mul_one _ := toMeasure_injective (complexMeasureConv_dirac_zero_right _)
  left_distrib _ _ _ := toMeasure_injective (complexMeasureConv_add_right _ _ _)
  right_distrib _ _ _ := toMeasure_injective (complexMeasureConv_add_left _ _ _)
  zero_mul _ := toMeasure_injective (complexMeasureConv_zero_left _)
  mul_zero _ := toMeasure_injective (complexMeasureConv_zero_right _)
  dist_eq := dist_eq_norm_neg_add; norm_mul_le := norm_mul_le

instance instNormedAlgebra : NormedAlgebra ℂ (ConvMeasureAlgebra G) :=
  { Algebra.ofModule (fun c _ _ ↦ toMeasure_injective (complexMeasureConv_smul_left c _ _))
      (fun c _ _ ↦ toMeasure_injective (complexMeasureConv_smul_right c _ _)) with
    norm_smul_le := norm_smul_le }

@[simp] theorem algebraMap_eq_dirac (c : ℂ) :
    algebraMap ℂ (ConvMeasureAlgebra G) c = dirac 0 c := by
  rw [Algebra.algebraMap_eq_smul_one]; exact toMeasure_injective (by
    rw [toMeasure_smul, toMeasure_one, toMeasure_dirac]
    ext s hs; by_cases h0 : (0 : G) ∈ s <;> simp [hs, h0])
end Algebra

section CommAlgebra
variable {G : Type*} [MeasurableSpace G] [AddCommMonoid G] [MeasurableAdd₂ G]
instance instNormedCommRing : NormedCommRing (ConvMeasureAlgebra G) where
  __ := instNormedRing; mul_comm _ _ := toMeasure_injective (complexMeasureConv_comm _ _)
end CommAlgebra

end ConvMeasureAlgebra

/-! ### 3. Fourier–Stieltjes transform on `ComplexMeasure ℝ` and `ConvMeasureAlgebra ℝ` -/

section FourierStieltjes

/-- Fourier–Stieltjes transform of a finite complex Borel measure `μ` on `ℝ`. -/
def fourierStieltjesReal (μ : ComplexMeasure ℝ) (t : ℝ) : ℂ :=
  ∫ᵛ x, Complex.exp ((t * x : ℝ) * Complex.I) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

theorem fourierStieltjesReal_def (μ : ComplexMeasure ℝ) :
    fourierStieltjesReal μ = fun t : ℝ ↦
      ∫ᵛ x, Complex.exp ((t * x : ℝ) * Complex.I) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := rfl

@[grind =] theorem fourierStieltjesReal_apply (μ : ComplexMeasure ℝ) (t : ℝ) :
    fourierStieltjesReal μ t =
      ∫ᵛ x, Complex.exp ((t * x : ℝ) * Complex.I) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := rfl

private lemma integrable_cexp_mul_I (ρ : Measure ℝ) [IsFiniteMeasure ρ] (t : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp ((t * x : ℝ) * Complex.I)) ρ :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])

@[simp] theorem fourierStieltjesReal_zero (t : ℝ) : fourierStieltjesReal 0 t = 0 := by
  rw [fourierStieltjesReal_apply, VectorMeasure.integral_zero_vectorMeasure]

@[simp] theorem fourierStieltjesReal_neg (μ : ComplexMeasure ℝ) (t : ℝ) :
    fourierStieltjesReal (-μ) t = -fourierStieltjesReal μ t := by
  simp only [fourierStieltjesReal_apply, VectorMeasure.integral_neg_vectorMeasure]

theorem fourierStieltjesReal_add (μ ν : ComplexMeasure ℝ) (t : ℝ) :
    fourierStieltjesReal (μ + ν) t = fourierStieltjesReal μ t + fourierStieltjesReal ν t :=
  VectorMeasure.integral_add_vectorMeasure
    (integrable_cexp_mul_I μ.variation t) (integrable_cexp_mul_I ν.variation t)

theorem fourierStieltjesReal_sub (μ ν : ComplexMeasure ℝ) (t : ℝ) :
    fourierStieltjesReal (μ - ν) t = fourierStieltjesReal μ t - fourierStieltjesReal ν t :=
  VectorMeasure.integral_sub_vectorMeasure
    (integrable_cexp_mul_I μ.variation t) (integrable_cexp_mul_I ν.variation t)

@[simp] theorem fourierStieltjesReal_smul (c : ℂ) (μ : ComplexMeasure ℝ) (t : ℝ) :
    fourierStieltjesReal (c • μ) t = c * fourierStieltjesReal μ t :=
  VectorMeasure.integral_smul_vectorMeasure_mul μ c _

@[simp] theorem fourierStieltjesReal_zero_arg (μ : ComplexMeasure ℝ) :
    fourierStieltjesReal μ 0 = μ Set.univ := by
  rw [fourierStieltjesReal_apply]; simp [VectorMeasure.integral_const]

@[simp] theorem fourierStieltjesReal_dirac (x : ℝ) (c : ℂ) (t : ℝ) :
    fourierStieltjesReal (VectorMeasure.dirac x c) t =
      c * Complex.exp ((t * x : ℝ) * Complex.I) := by
  rw [fourierStieltjesReal_apply, VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply',
    mul_comm]

/-- Convolution theorem for the Fourier–Stieltjes transform on `ℝ`. -/
@[simp] theorem fourierStieltjesReal_conv (μ ν : ComplexMeasure ℝ) (t : ℝ) :
    fourierStieltjesReal (complexMeasureConv μ ν) t =
      fourierStieltjesReal μ t * fourierStieltjesReal ν t := by
  rw [fourierStieltjesReal_apply,
    integral_complexMeasureConv μ ν (integrable_cexp_mul_I (μ.variation.conv ν.variation) t)]
  have hwd (η : ComplexMeasure ℝ) : ∫ z, Complex.exp ((t * z : ℝ) * Complex.I) *
      VectorMeasure.scalarRNDeriv η η.variation z ∂η.variation = fourierStieltjesReal η t := by
    conv_rhs => rw [fourierStieltjesReal_apply,
      ← VectorMeasure.withDensityᵥ_scalarRNDeriv η η.variation Measure.AbsolutelyContinuous.rfl,
      VectorMeasure.integral_mul_withDensityᵥ
        (VectorMeasure.integrable_scalarRNDeriv η η.variation)]
  have hint_nu (x : ℝ) : ∫ y, Complex.exp ((t * (x + y) : ℝ) * Complex.I) *
      VectorMeasure.scalarRNDeriv ν ν.variation y ∂ν.variation =
      Complex.exp ((t * x : ℝ) * Complex.I) * fourierStieltjesReal ν t := by
    rw [← hwd ν, ← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hint_nu]; rw [← hwd μ, ← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

/-- Uniform total-variation bound for `fourierStieltjesReal μ`. -/
theorem norm_fourierStieltjesReal_le (μ : ComplexMeasure ℝ) (t : ℝ) :
    ‖fourierStieltjesReal μ t‖ ≤ μ.variation.real Set.univ := by
  simpa [fourierStieltjesReal_apply, ContinuousLinearMap.opNorm_mul] using
    VectorMeasure.norm_integral_le_of_norm_le_const (μ := μ) (B := ContinuousLinearMap.mul ℝ ℂ)
      (f := fun x : ℝ ↦ Complex.exp ((t * x : ℝ) * Complex.I)) (C := 1)
      (ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])

/-- Continuity of `fourierStieltjesReal μ` on `ℝ`. -/
theorem continuous_fourierStieltjesReal (μ : ComplexMeasure ℝ) :
    Continuous (fourierStieltjesReal μ) :=
  VectorMeasure.continuous_of_dominated (μ := μ) (B := ContinuousLinearMap.mul ℝ ℂ)
    (bound := fun _ ↦ (1 : ℝ)) (fun _ ↦ (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp ((_ * x : ℝ) * Complex.I)).aestronglyMeasurable)
    (fun _ ↦ ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    (integrable_const 1) (ae_of_all _ fun _ ↦ by fun_prop)

/-- Agreement of `fourierStieltjesReal` with `charFun` for nonnegative finite Borel measures. -/
@[simp] theorem fourierStieltjesReal_toSignedMeasure_toComplexMeasure (ρ : Measure ℝ)
    [IsFiniteMeasure ρ] (t : ℝ) :
    fourierStieltjesReal (ρ.toSignedMeasure.toComplexMeasure 0) t = charFun ρ t := by
  have hwd : ρ.toSignedMeasure.toComplexMeasure 0 = ρ.withDensityᵥ (fun _ ↦ (1 : ℂ)) := by
    ext s hs; simp [SignedMeasure.toComplexMeasure_apply,
      Measure.toSignedMeasure_apply_measurable hs, withDensityᵥ_one_apply hs, Complex.ext_iff]
  rw [fourierStieltjesReal_apply, hwd, VectorMeasure.integral_mul_withDensityᵥ_one,
    charFun_apply_real]; exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [mul_comm])

/-- **Uniqueness of finite complex Borel measures on `ℝ` via `fourierStieltjesReal`.** -/
theorem eq_of_fourierStieltjesReal_eq {μ ν : ComplexMeasure ℝ}
    (h : fourierStieltjesReal μ = fourierStieltjesReal ν) : μ = ν := by
  have hsub (σ : SignedMeasure ℝ) (t : ℝ) : fourierStieltjesReal (σ.toComplexMeasure 0) t =
      charFun σ.toJordanDecomposition.posPart t - charFun σ.toJordanDecomposition.negPart t := by
    have hsplit : σ.toComplexMeasure 0 =
        σ.toJordanDecomposition.posPart.toSignedMeasure.toComplexMeasure 0 -
          σ.toJordanDecomposition.negPart.toSignedMeasure.toComplexMeasure 0 := by
      ext s hs; simp [SignedMeasure.toComplexMeasure_apply,
        SignedMeasure.apply_eq_posPart_real_sub_negPart_real σ hs,
        Measure.toSignedMeasure_apply_measurable hs, Complex.ext_iff]
    rw [hsplit, fourierStieltjesReal_sub, fourierStieltjesReal_toSignedMeasure_toComplexMeasure,
      fourierStieltjesReal_toSignedMeasure_toComplexMeasure]
  have hreim (η : ComplexMeasure ℝ) (t : ℝ) : fourierStieltjesReal η t =
      fourierStieltjesReal (η.re.toComplexMeasure 0) t +
        Complex.I * fourierStieltjesReal (η.im.toComplexMeasure 0) t := by
    have hrec : η.re.toComplexMeasure 0 + Complex.I • η.im.toComplexMeasure 0 = η :=
      complexMeasure_eq_iff.mpr
        ⟨by rw [map_add, re_smul_complex, SignedMeasure.re_toComplexMeasure,
            SignedMeasure.re_toComplexMeasure, SignedMeasure.im_toComplexMeasure]; simp,
         by rw [map_add, im_smul_complex, SignedMeasure.im_toComplexMeasure,
            SignedMeasure.re_toComplexMeasure, SignedMeasure.im_toComplexMeasure]; simp⟩
    conv_lhs => rw [← hrec]
    rw [fourierStieltjesReal_add, fourierStieltjesReal_smul]
  have hneg (σ : SignedMeasure ℝ) (t : ℝ) : fourierStieltjesReal (σ.toComplexMeasure 0) (-t) =
      star (fourierStieltjesReal (σ.toComplexMeasure 0) t) := by
    simp only [hsub, charFun_neg, star_sub, Complex.star_def]
  have hsgn {σ τ : SignedMeasure ℝ} (he : fourierStieltjesReal (σ.toComplexMeasure 0) =
      fourierStieltjesReal (τ.toComplexMeasure 0)) : σ = τ := by
    set jσ := σ.toJordanDecomposition; set jτ := τ.toJordanDecomposition
    have hchar : charFun (jσ.posPart + jτ.negPart) = charFun (jτ.posPart + jσ.negPart) := by
      ext t; have ht := congrFun he t; rw [hsub σ t, hsub τ t] at ht
      have hadd (ρ₁ ρ₂ : Measure ℝ) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
          charFun (ρ₁ + ρ₂) t = charFun ρ₁ t + charFun ρ₂ t := by
        simp only [charFun_apply_real]
        exact integral_add_measure
          (by simpa [Complex.ofReal_mul] using integrable_cexp_mul_I ρ₁ t)
          (by simpa [Complex.ofReal_mul] using integrable_cexp_mul_I ρ₂ t)
      rw [hadd, hadd]; exact sub_eq_sub_iff_add_eq_add.mp ht
    have hsm := Measure.toSignedMeasure_congr (Measure.ext_of_charFun hchar)
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add] at hsm
    rw [← toSignedMeasure_jd σ, ← toSignedMeasure_jd τ]; exact sub_eq_sub_iff_add_eq_add.mpr hsm
  have hre_f (η : ComplexMeasure ℝ) (t : ℝ) : fourierStieltjesReal (η.re.toComplexMeasure 0) t =
      (fourierStieltjesReal η t + star (fourierStieltjesReal η (-t))) / 2 := by
    rw [hreim η t, hreim η (-t), hneg, hneg]
    simp only [Complex.star_def, map_add, map_mul, starRingEnd_self_apply, Complex.conj_I]; ring
  have him_f (η : ComplexMeasure ℝ) (t : ℝ) : fourierStieltjesReal (η.im.toComplexMeasure 0) t =
      (fourierStieltjesReal η t - star (fourierStieltjesReal η (-t))) / (2 * Complex.I) := by
    rw [hreim η t, hreim η (-t), hneg, hneg]
    simp only [Complex.star_def, map_add, map_mul, starRingEnd_self_apply, Complex.conj_I]
    field_simp [show (2 : ℂ) * Complex.I ≠ 0 by simp]; ring
  exact complexMeasure_eq_iff.mpr
    ⟨hsgn (funext fun t ↦ by rw [hre_f μ t, hre_f ν t, h]),
     hsgn (funext fun t ↦ by rw [him_f μ t, him_f ν t, h])⟩

namespace ConvMeasureAlgebra
/-- Unital `ℂ`-algebra character `ConvMeasureAlgebra ℝ →ₐ[ℂ] ℂ` at frequency `t : ℝ`. -/
def fourierStieltjesAlgHom (t : ℝ) : ConvMeasureAlgebra ℝ →ₐ[ℂ] ℂ where
  toFun a := fourierStieltjesReal a.toMeasure t
  map_one' := by rw [toMeasure_one, fourierStieltjesReal_dirac]; simp
  map_mul' a b := fourierStieltjesReal_conv a.toMeasure b.toMeasure t
  map_zero' := fourierStieltjesReal_zero t
  map_add' a b := fourierStieltjesReal_add a.toMeasure b.toMeasure t
  commutes' _ := by simp

@[simp] theorem fourierStieltjesAlgHom_apply (t : ℝ) (a : ConvMeasureAlgebra ℝ) :
    fourierStieltjesAlgHom t a = fourierStieltjesReal a.toMeasure t := rfl

theorem norm_fourierStieltjesAlgHom_le (t : ℝ) (a : ConvMeasureAlgebra ℝ) :
    ‖fourierStieltjesAlgHom t a‖ ≤ ‖a‖ := norm_fourierStieltjesReal_le a.toMeasure t

theorem eq_of_fourierStieltjesAlgHom_eq {a b : ConvMeasureAlgebra ℝ}
    (h : ∀ t : ℝ, fourierStieltjesAlgHom t a = fourierStieltjesAlgHom t b) : a = b :=
  toMeasure_injective (eq_of_fourierStieltjesReal_eq (funext h))
end ConvMeasureAlgebra

end FourierStieltjes

end MeasureTheory

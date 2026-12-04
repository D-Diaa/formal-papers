module

public import TauCeti.Analysis.Distribution.BumpComp
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.Constancy.Basic
public import PaperLib.Analysis.Distribution.Homogeneous.Dilation
public import TauCeti.Analysis.Distribution.SmulLeft
public import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Interoperability Bridge: Complex/Sesquilinear Pairings, Bump Cutoffs, Constancy, and Dilations

This module provides a unified bridge between complex/sesquilinear distributional pairings,
smooth bump cutoffs and partition-of-unity localization, interval bump-reparametrization vanishing,
basis-derivative distributional constancy, and dilation/reflection pullback adjoint formulas, under
standard Lean axioms.

## Main declarations

1. **Complex Conjugation & Sesquilinear Distributional Pairing**:
   * `Analysis.DistributionInterop.conjDistribution`,
     `Analysis.DistributionInterop.conjTestFunction`
   * `Analysis.DistributionInterop.sesquilinearPairing`
   * `Analysis.DistributionInterop.complexPairing_sesquilinear_continuity`,
     `Analysis.DistributionInterop.continuous_sesquilinearPairing`
2. **Smooth Bump Cutoffs, Partition-of-Unity Localization & BumpComp Bridge**:
   * `Analysis.DistributionInterop.bumpCutoff_localization_support_subset`,
     `Analysis.DistributionInterop.dsupport_smulLeftCLM_cutoff_subset`
   * `Analysis.DistributionInterop.exists_bumpCutoff_localization_pairing_eq`
   * `Analysis.DistributionInterop.complexPairing_sum_subordinate`,
     `Analysis.DistributionInterop.sesquilinearPairing_sum_subordinate`
   * `Analysis.DistributionInterop.complex_eq_zero_of_forall_intervalIntegral_mul_contDiffBump_comp`
   * `Analysis.DistributionInterop.ofFun_complexPairing_eq_zero_of_bumpComp_vanishing`
3. **Distributional Constancy Bridge**:
   * `Analysis.DistributionInterop.lineDerivOp_add_dir`,
     `Analysis.DistributionInterop.lineDerivOp_smul_dir`,
     `Analysis.DistributionInterop.lineDerivOp_sum_dir`
   * `Analysis.DistributionInterop.distributionalConstancy_of_zeroGrad_bridge`
   * `Analysis.DistributionInterop.complexPairing_const_iff_forall_basis_deriv_eq_zero`,
     `Analysis.DistributionInterop.sesquilinearPairing_const_iff_forall_basis_deriv_eq_zero`,
     `Analysis.DistributionInterop.existsUnique_sub_const_of_basis_deriv_eq`,
     `Analysis.DistributionInterop.conjDistribution_const_iff`
4. **Dilation & Reflection Pullback Adjoint Formulas**:
   * `Analysis.DistributionInterop.complexPairing_dilateCLM`,
     `Analysis.DistributionInterop.sesquilinearPairing_dilateCLM`
   * `Analysis.DistributionInterop.dilationPullback_complexPairing_jacobian`,
     `Analysis.DistributionInterop.sesquilinearPairing_homothetyPullbackCLM`
   * `Analysis.DistributionInterop.complexPairing_reflectCLM`,
     `Analysis.DistributionInterop.sesquilinearPairing_reflectCLM`,
     `Analysis.DistributionInterop.complexPairing_evenPart`,
     `Analysis.DistributionInterop.complexPairing_oddPart`,
     `Analysis.DistributionInterop.complexPairing_homothetyPullbackCLM_ofFun`,
     `Analysis.DistributionInterop.homothetyPullbackCLM_ofFun_const`
5. **Non-Vacuity & Separation Witnesses**:
   * `Analysis.DistributionInterop.exists_sesquilinearPairing_ne_complexPairing_witness`,
     `Analysis.DistributionInterop.exists_distributionalConstancy_of_zeroGrad_witness`,
     `Analysis.DistributionInterop.exists_bumpCutoff_strict_support_witness`,
     `Analysis.DistributionInterop.exists_dilationPullback_jacobian_witness`
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open Distribution TestFunction LineDeriv
open scoped Distributions Topology

namespace Analysis.DistributionInterop

/-! ### 1. Complex Conjugation & Sesquilinear Distributional Pairing -/

section ConjugationAndSesquilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} {n : ℕ∞}

private lemma complexPairing_zero (φ : 𝓓^{n}(Ω, ℂ)) :
    (0 : 𝓓'^{n}(Ω, ℂ)).complexPairing φ = 0 := by
  simp [Distribution.complexPairing_apply]

private lemma complexPairing_sub (T S : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(Ω, ℂ)) :
    (T - S).complexPairing φ = T.complexPairing φ - S.complexPairing φ := by
  simp [Distribution.complexPairing_apply]
  ring

/-- Pointwise complex conjugation of a complex-valued distribution `T : 𝓓'^{n}(Ω, ℂ)`. -/
def conjDistribution (T : 𝓓'^{n}(Ω, ℂ)) : 𝓓'^{n}(Ω, ℂ) :=
  Distribution.mapCLM Complex.conjCLE.toContinuousLinearMap T

/-- Definitional unfolding of `conjDistribution`. -/
theorem conjDistribution_def (T : 𝓓'^{n}(Ω, ℂ)) :
    conjDistribution T = Distribution.mapCLM Complex.conjCLE.toContinuousLinearMap T := by
  exact rfl

/-- Evaluation of `conjDistribution T` on a real test function `φ` is `star (T φ)`. -/
@[simp, grind =]
theorem conjDistribution_apply (T : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(Ω, ℝ)) :
    conjDistribution T φ = star (T φ) := by
  rw [conjDistribution_def, Distribution.mapCLM_apply]
  rfl

/-- Pointwise complex conjugation of a complex-valued test function `φ : 𝓓^{n}(Ω, ℂ)`. -/
def conjTestFunction (φ : 𝓓^{n}(Ω, ℂ)) : 𝓓^{n}(Ω, ℂ) :=
  TestFunction.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap φ

/-- Definitional unfolding of `conjTestFunction`. -/
theorem conjTestFunction_def (φ : 𝓓^{n}(Ω, ℂ)) :
    conjTestFunction φ =
      TestFunction.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap φ := by
  exact rfl

/-- Pointwise evaluation of `conjTestFunction φ` at `x` is `star (φ x)`. -/
@[simp, grind =]
theorem conjTestFunction_apply (φ : 𝓓^{n}(Ω, ℂ)) (x : E) :
    conjTestFunction φ x = star (φ x) := by
  rw [conjTestFunction_def, TestFunction.postcompCLM_apply]
  rfl

/-- Complex conjugation on distributions is an involution. -/
@[simp]
theorem conjDistribution_conjDistribution (T : 𝓓'^{n}(Ω, ℂ)) :
    conjDistribution (conjDistribution T) = T := by
  rw [conjDistribution_def, conjDistribution_def, Distribution.mapCLM_conj_mapCLM_conj]

/-- Complex conjugation on test functions is an involution. -/
@[simp]
theorem conjTestFunction_conjTestFunction (φ : 𝓓^{n}(Ω, ℂ)) :
    conjTestFunction (conjTestFunction φ) = φ := by
  rw [conjTestFunction_def, conjTestFunction_def, TestFunction.postcompCLM_conj_postcompCLM_conj]

/-- Complex conjugation sends `0` to `0` on test functions. -/
@[simp]
theorem conjTestFunction_zero : conjTestFunction (0 : 𝓓^{n}(Ω, ℂ)) = 0 := by
  ext x; simp

/-- Complex conjugation on test functions is additive. -/
@[simp]
theorem conjTestFunction_add (φ ψ : 𝓓^{n}(Ω, ℂ)) :
    conjTestFunction (φ + ψ) = conjTestFunction φ + conjTestFunction ψ := by
  ext x; simp

/-- Complex conjugation on test functions commutes with negation. -/
@[simp]
theorem conjTestFunction_neg (φ : 𝓓^{n}(Ω, ℂ)) :
    conjTestFunction (-φ) = -conjTestFunction φ := by
  ext x; simp

/-- Complex conjugation on test functions commutes with subtraction. -/
@[simp]
theorem conjTestFunction_sub (φ ψ : 𝓓^{n}(Ω, ℂ)) :
    conjTestFunction (φ - ψ) = conjTestFunction φ - conjTestFunction ψ := by
  ext x; simp

/-- Complex conjugation on test functions is `ℝ`-linear. -/
@[simp]
theorem conjTestFunction_smul_real (c : ℝ) (φ : 𝓓^{n}(Ω, ℂ)) :
    conjTestFunction (c • φ) = c • conjTestFunction φ := by
  ext x; simp [Complex.real_smul]

/-- Complex conjugation on test functions is `ℂ`-conjugate-linear. -/
@[simp]
theorem conjTestFunction_smul (c : ℂ) (φ : 𝓓^{n}(Ω, ℂ)) :
    conjTestFunction (c • φ) = star c • conjTestFunction φ := by
  ext x; simp [star_mul']

/-- Complex conjugation on test functions preserves finite sums. -/
theorem conjTestFunction_sum {ι : Type*} (s : Finset ι) (f : ι → 𝓓^{n}(Ω, ℂ)) :
    conjTestFunction (∑ i ∈ s, f i) = ∑ i ∈ s, conjTestFunction (f i) := by
  rw [conjTestFunction_def, map_sum]
  rfl

/-- Real-valued test functions embedded into `𝓓^{n}(Ω, ℂ)` are fixed by `conjTestFunction`. -/
@[simp]
theorem conjTestFunction_postcompCLM_ofRealCLM (φ : 𝓓^{n}(Ω, ℝ)) :
    conjTestFunction (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) =
      TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ := by
  ext x; simp

/-- `conjTestFunction` is continuous in the test-function topology for every order `n`. -/
theorem continuous_conjTestFunction :
    Continuous (conjTestFunction : 𝓓^{n}(Ω, ℂ) → 𝓓^{n}(Ω, ℂ)) :=
  (TestFunction.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap).continuous

/-- Complex conjugation sends `0` to `0` on distributions. -/
@[simp]
theorem conjDistribution_zero : conjDistribution (0 : 𝓓'^{n}(Ω, ℂ)) = 0 := by
  ext φ; simp

/-- Complex conjugation on distributions is additive. -/
@[simp]
theorem conjDistribution_add (T S : 𝓓'^{n}(Ω, ℂ)) :
    conjDistribution (T + S) = conjDistribution T + conjDistribution S := by
  ext φ; simp

/-- Complex conjugation on distributions commutes with negation. -/
@[simp]
theorem conjDistribution_neg (T : 𝓓'^{n}(Ω, ℂ)) :
    conjDistribution (-T) = -conjDistribution T := by
  ext φ; simp

/-- Complex conjugation on distributions commutes with subtraction. -/
@[simp]
theorem conjDistribution_sub (T S : 𝓓'^{n}(Ω, ℂ)) :
    conjDistribution (T - S) = conjDistribution T - conjDistribution S := by
  ext φ; simp

/-- Complex conjugation on distributions is `ℝ`-linear. -/
@[simp]
theorem conjDistribution_smul_real (c : ℝ) (T : 𝓓'^{n}(Ω, ℂ)) :
    conjDistribution (c • T) = c • conjDistribution T := by
  ext φ; simp [Complex.real_smul]

/-- Complex conjugation on distributions is `ℂ`-conjugate-linear. -/
@[simp]
theorem conjDistribution_smul (c : ℂ) (T : 𝓓'^{n}(Ω, ℂ)) :
    conjDistribution (c • T) = star c • conjDistribution T := by
  ext φ; simp [star_mul']

/-- `conjDistribution` is continuous in the distributional topology for every order `n`. -/
theorem continuous_conjDistribution :
    Continuous (conjDistribution : 𝓓'^{n}(Ω, ℂ) → 𝓓'^{n}(Ω, ℂ)) :=
  (Distribution.mapCLM Complex.conjCLE.toContinuousLinearMap).continuous

/-- Directional differentiation commutes with `conjTestFunction`. -/
@[simp]
theorem lineDerivOp_conjTestFunction (φ : 𝓓(Ω, ℂ)) (v : E) :
    ∂_{v} (conjTestFunction φ) = conjTestFunction (∂_{v} φ) := by
  rw [conjTestFunction_def, TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,
    TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_postcompCLM,
    ← conjTestFunction_def]

/-- Directional differentiation commutes with `conjDistribution`. -/
@[simp]
theorem lineDerivOp_conjDistribution (T : 𝓓'(Ω, ℂ)) (v : E) :
    ∂_{v} (conjDistribution T) = conjDistribution (∂_{v} T) := by
  ext φ
  simp

/-- Smooth scalar multiplication commutes with `conjTestFunction`. -/
@[simp]
theorem smulLeftCLM_conjTestFunction {g : E → ℝ} (hg : ContDiff ℝ n g) (φ : 𝓓^{n}(Ω, ℂ)) :
    TestFunction.smulLeftCLM hg (conjTestFunction φ) =
      conjTestFunction (TestFunction.smulLeftCLM hg φ) := by
  ext x
  simp [Complex.real_smul]

/-- Smooth scalar multiplication commutes with `conjDistribution`. -/
@[simp]
theorem smulLeftCLM_conjDistribution {g : E → ℝ} (hg : ContDiff ℝ n g) (T : 𝓓'^{n}(Ω, ℂ)) :
    Distribution.smulLeftCLM hg (conjDistribution T) =
      conjDistribution (Distribution.smulLeftCLM hg T) := by
  ext φ
  simp

/-- Conjugating a regular distribution conjugates its representing locally integrable function. -/
theorem conjDistribution_ofFun [MeasurableSpace E] [OpensMeasurableSpace E] {f : E → ℂ}
    {μ : Measure E} (hf : LocallyIntegrableOn f Ω μ) :
    conjDistribution (Distribution.ofFun Ω f μ n) =
      Distribution.ofFun Ω (fun x ↦ star (f x)) μ n := by
  have hfconj : LocallyIntegrableOn (fun x ↦ star (f x)) Ω μ :=
    Complex.conjCLE.toContinuousLinearMap.locallyIntegrableOn_comp hf
  ext φ
  rw [conjDistribution_apply, Distribution.ofFun_apply hf, Distribution.ofFun_apply hfconj]
  change (Complex.conjCLE.toContinuousLinearMap) (∫ x, φ x • f x ∂μ) =
    ∫ x, φ x • Complex.conjCLE (f x) ∂μ
  rw [← ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap
    (φ.integrable_smul hf)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [Complex.real_smul]

/-- Conjugation preserves the topological support of a test function. -/
@[simp]
theorem tsupport_conjTestFunction (φ : 𝓓^{n}(Ω, ℂ)) :
    tsupport (conjTestFunction φ : E → ℂ) = tsupport (φ : E → ℂ) := by
  have hsupp : Function.support (conjTestFunction φ : E → ℂ) = Function.support (φ : E → ℂ) := by
    ext x
    simp [Function.mem_support]
  simp only [tsupport, hsupp]

/-- Conjugation preserves the distributional support. -/
@[simp]
theorem dsupport_conjDistribution (T : 𝓓'^{n}(Ω, ℂ)) :
    dsupport (conjDistribution T) = dsupport T := by
  refine subset_antisymm ?_ ?_
  · refine Distribution.dsupport_subset_dsupport fun s _ hs φ hφ ↦ ?_
    have h0 := hs φ hφ
    simpa [conjDistribution_apply] using h0
  · refine Distribution.dsupport_subset_dsupport fun s _ hs φ hφ ↦ ?_
    have h0 := hs φ hφ
    simpa [conjDistribution_apply] using h0

/-- Conjugation identity for complex pairings: `(conjDistribution T).complexPairing φ` equals
`star (T.complexPairing (conjTestFunction φ))`. -/
theorem complexPairing_conjDistribution (T : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(Ω, ℂ)) :
    (conjDistribution T).complexPairing φ = star (T.complexPairing (conjTestFunction φ)) := by
  have hre : TestFunction.postcompCLM (𝕜 := ℝ) reCLM (conjTestFunction φ) =
      TestFunction.postcompCLM (𝕜 := ℝ) reCLM φ := by
    ext x; simp
  have him : TestFunction.postcompCLM (𝕜 := ℝ) imCLM (conjTestFunction φ) =
      -(TestFunction.postcompCLM (𝕜 := ℝ) imCLM φ) := by
    ext x; simp
  rw [Distribution.complexPairing_apply, Distribution.complexPairing_apply, hre, him, map_neg]
  simp [conjDistribution_apply, star_add, star_mul']

/-- Dual conjugation identity for complex pairings: `star (T.complexPairing φ)` equals
`(conjDistribution T).complexPairing (conjTestFunction φ)`. -/
theorem star_complexPairing (T : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(Ω, ℂ)) :
    star (T.complexPairing φ) = (conjDistribution T).complexPairing (conjTestFunction φ) := by
  rw [complexPairing_conjDistribution, conjTestFunction_conjTestFunction]

/-- The sesquilinear distributional pairing of a complex distribution `T` with a complex test
function `φ`, defined to be `ℂ`-linear in `T` and `ℂ`-conjugate-linear in `φ`:
`sesquilinearPairing T φ = T.complexPairing (conjTestFunction φ)`. -/
def sesquilinearPairing (T : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(Ω, ℂ)) : ℂ :=
  T.complexPairing (conjTestFunction φ)

/-- Definitional unfolding of `sesquilinearPairing`. -/
theorem sesquilinearPairing_def (T : 𝓓'^{n}(Ω, ℂ)) :
    sesquilinearPairing T = fun φ ↦ T.complexPairing (conjTestFunction φ) := by
  exact rfl

/-- Evaluation of `sesquilinearPairing` in terms of `Distribution.complexPairing` and
`conjTestFunction`. -/
theorem sesquilinearPairing_apply (T : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(Ω, ℂ)) :
    sesquilinearPairing T φ = T.complexPairing (conjTestFunction φ) := by
  exact rfl

/-- Left zero vanishes in `sesquilinearPairing`. -/
@[simp]
theorem sesquilinearPairing_zero_left (φ : 𝓓^{n}(Ω, ℂ)) :
    sesquilinearPairing (0 : 𝓓'^{n}(Ω, ℂ)) φ = 0 := by
  rw [sesquilinearPairing_apply, complexPairing_zero]

/-- Right zero vanishes in `sesquilinearPairing`. -/
@[simp]
theorem sesquilinearPairing_zero_right (T : 𝓓'^{n}(Ω, ℂ)) :
    sesquilinearPairing T (0 : 𝓓^{n}(Ω, ℂ)) = 0 := by
  rw [sesquilinearPairing_apply, conjTestFunction_zero, map_zero]

/-- `sesquilinearPairing` is additive in the distribution slot. -/
@[simp]
theorem sesquilinearPairing_add_left (T S : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(Ω, ℂ)) :
    sesquilinearPairing (T + S) φ = sesquilinearPairing T φ + sesquilinearPairing S φ := by
  simp [sesquilinearPairing_apply]

/-- `sesquilinearPairing` is additive in the test-function slot. -/
@[simp]
theorem sesquilinearPairing_add_right (T : 𝓓'^{n}(Ω, ℂ)) (φ ψ : 𝓓^{n}(Ω, ℂ)) :
    sesquilinearPairing T (φ + ψ) = sesquilinearPairing T φ + sesquilinearPairing T ψ := by
  simp [sesquilinearPairing_apply]

/-- `sesquilinearPairing` preserves finite sums in the test-function slot. -/
theorem sesquilinearPairing_sum_right {ι : Type*} (T : 𝓓'^{n}(Ω, ℂ)) (s : Finset ι)
    (f : ι → 𝓓^{n}(Ω, ℂ)) :
    sesquilinearPairing T (∑ i ∈ s, f i) = ∑ i ∈ s, sesquilinearPairing T (f i) := by
  simp [sesquilinearPairing_apply, conjTestFunction_sum, map_sum]

/-- `sesquilinearPairing` is `ℂ`-linear in the distribution slot. -/
@[simp]
theorem sesquilinearPairing_smul_left (c : ℂ) (T : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(Ω, ℂ)) :
    sesquilinearPairing (c • T) φ = c * sesquilinearPairing T φ := by
  simp [sesquilinearPairing_apply]

/-- `sesquilinearPairing` is `ℂ`-conjugate-linear in the test-function slot. -/
@[simp]
theorem sesquilinearPairing_smul_right (c : ℂ) (T : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(Ω, ℂ)) :
    sesquilinearPairing T (c • φ) = star c * sesquilinearPairing T φ := by
  simp [sesquilinearPairing_apply]

/-- `sesquilinearPairing` is `ℝ`-linear in the test-function slot. -/
@[simp]
theorem sesquilinearPairing_smul_real_right (c : ℝ) (T : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(Ω, ℂ)) :
    sesquilinearPairing T (c • φ) = (c : ℂ) * sesquilinearPairing T φ := by
  simp [sesquilinearPairing_apply, Complex.real_smul]

/-- Negating the distribution negates `sesquilinearPairing`. -/
@[simp]
theorem sesquilinearPairing_neg_left (T : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(Ω, ℂ)) :
    sesquilinearPairing (-T) φ = -sesquilinearPairing T φ := by
  have h : (-T : 𝓓'^{n}(Ω, ℂ)) = (-1 : ℂ) • T := by ext ψ; simp
  rw [h, sesquilinearPairing_smul_left, neg_one_mul]

/-- Negating the test function negates `sesquilinearPairing`. -/
@[simp]
theorem sesquilinearPairing_neg_right (T : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(Ω, ℂ)) :
    sesquilinearPairing T (-φ) = -sesquilinearPairing T φ := by
  simp [sesquilinearPairing_apply]

/-- Conjugation symmetry between `sesquilinearPairing` and `Distribution.complexPairing`. -/
@[simp]
theorem sesquilinearPairing_conjDistribution (T : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(Ω, ℂ)) :
    sesquilinearPairing (conjDistribution T) φ = star (T.complexPairing φ) := by
  rw [sesquilinearPairing_apply, ← star_complexPairing]

/-- Conjugating `sesquilinearPairing T φ` switches `T` to `conjDistribution T` in `complexPairing`.
-/
theorem star_sesquilinearPairing (T : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(Ω, ℂ)) :
    star (sesquilinearPairing T φ) = (conjDistribution T).complexPairing φ := by
  rw [sesquilinearPairing_apply, complexPairing_conjDistribution]

/-- On real test functions embedded in `𝓓^{n}(Ω, ℂ)`, `sesquilinearPairing` agrees with `T`. -/
@[simp]
theorem sesquilinearPairing_ofReal (T : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(Ω, ℝ)) :
    sesquilinearPairing T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) = T φ := by
  simp [sesquilinearPairing_apply]

/-- Integration by parts for `sesquilinearPairing` along a directional derivative. -/
theorem sesquilinearPairing_lineDerivOp (T : 𝓓'(Ω, ℂ)) (v : E) (φ : 𝓓(Ω, ℂ)) :
    sesquilinearPairing (∂_{v} T) φ = -sesquilinearPairing T (∂_{v} φ) := by
  rw [sesquilinearPairing_apply, Distribution.complexPairing_lineDerivOp,
    lineDerivOp_conjTestFunction, sesquilinearPairing_apply]

/-- Smooth scalar multiplication transfers across `sesquilinearPairing` for real multipliers. -/
@[simp]
theorem sesquilinearPairing_smulLeftCLM {g : E → ℝ} (hg : ContDiff ℝ n g) (T : 𝓓'^{n}(Ω, ℂ))
    (φ : 𝓓^{n}(Ω, ℂ)) :
    sesquilinearPairing (Distribution.smulLeftCLM hg T) φ =
      sesquilinearPairing T (TestFunction.smulLeftCLM hg φ) := by
  simp_rw [sesquilinearPairing_apply]
  rw [Distribution.complexPairing_smulLeftCLM, smulLeftCLM_conjTestFunction]

/-- On a locally integrable complex function `f`, `sesquilinearPairing` integrates `star φ * f`. -/
theorem sesquilinearPairing_ofFun [MeasurableSpace E] [OpensMeasurableSpace E] {f : E → ℂ}
    {μ : Measure E} (hf : LocallyIntegrableOn f Ω μ) (φ : 𝓓^{n}(Ω, ℂ)) :
    sesquilinearPairing (Distribution.ofFun Ω f μ n) φ = ∫ x, star (φ x) * f x ∂μ := by
  rw [sesquilinearPairing_apply, Distribution.complexPairing_ofFun hf]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp

section FiniteDimSesquilinear

variable [FiniteDimensional ℝ E]

/-- `sesquilinearPairing` depends only on the germ of `φ` along `dsupport T`. -/
theorem sesquilinearPairing_eq_of_eventuallyEq (T : 𝓓'^{n}(Ω, ℂ)) {φ ψ : 𝓓^{n}(Ω, ℂ)}
    (h : (φ : E → ℂ) =ᶠ[𝓝ˢ (dsupport T)] ψ) :
    sesquilinearPairing T φ = sesquilinearPairing T ψ := by
  rw [sesquilinearPairing_apply, sesquilinearPairing_apply]
  refine Distribution.complexPairing_eq_of_eventuallyEq T ?_
  filter_upwards [h] with x hx
  simp [hx]

/-- `sesquilinearPairing T φ` vanishes whenever `tsupport φ` is disjoint from `dsupport T`. -/
theorem sesquilinearPairing_eq_zero_of_disjoint_dsupport (T : 𝓓'^{n}(Ω, ℂ)) {φ : 𝓓^{n}(Ω, ℂ)}
    (h : Disjoint (tsupport (φ : E → ℂ)) (dsupport T)) :
    sesquilinearPairing T φ = 0 := by
  have hgerm : (φ : E → ℂ) =ᶠ[𝓝ˢ (dsupport T)] ((0 : 𝓓^{n}(Ω, ℂ)) : E → ℂ) := by
    filter_upwards [((isClosed_tsupport _).isOpen_compl.mem_nhdsSet.2
      h.symm.subset_compl_right)] with x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  simpa using sesquilinearPairing_eq_of_eventuallyEq T hgerm

end FiniteDimSesquilinear

/-- Continuity of `sesquilinearPairing T` in the test-function topology for arbitrary order
`n : ℕ∞`. -/
theorem continuous_sesquilinearPairing (T : 𝓓'^{n}(Ω, ℂ)) :
    Continuous (fun φ : 𝓓^{n}(Ω, ℂ) ↦ sesquilinearPairing T φ) :=
  T.complexPairing.continuous.comp continuous_conjTestFunction

/-- Local finite-order seminorm bound for `sesquilinearPairing T` on every compact `K ⊆ Ω`. -/
theorem exists_norm_sesquilinearPairing_le (T : 𝓓'(Ω, ℂ)) {K : Compacts E}
    (hK : (K : Set E) ⊆ Ω) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ φ : 𝓓(Ω, ℂ), tsupport (φ : E → ℂ) ⊆ K → ∀ M : ℝ, 0 ≤ M →
        (∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i (φ : E → ℂ) x‖ ≤ M) →
        ‖sesquilinearPairing T φ‖ ≤ C * M := by
  obtain ⟨N, C, hC, hT⟩ := T.exists_norm_complexPairing_le hK
  refine ⟨N, C, hC, fun φ hφ M hM hφM ↦ ?_⟩
  rw [sesquilinearPairing_apply]
  refine hT (conjTestFunction φ) ((tsupport_conjTestFunction φ).symm ▸ hφ) M hM fun i hi x ↦ ?_
  have hnorm : ‖(Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp
  have hcoe : (conjTestFunction φ : E → ℂ) =
      Complex.conjCLE.toContinuousLinearMap ∘ (φ : E → ℂ) := rfl
  rw [hcoe]
  calc ‖iteratedFDeriv ℝ i (Complex.conjCLE.toContinuousLinearMap ∘ (φ : E → ℂ)) x‖
      ≤ ‖(Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ)‖ *
          ‖iteratedFDeriv ℝ i (φ : E → ℂ) x‖ :=
        Complex.conjCLE.toContinuousLinearMap.norm_iteratedFDeriv_comp_left
          φ.contDiff.contDiffAt (by exact_mod_cast le_top)
    _ ≤ 1 * M := mul_le_mul hnorm (hφM i hi x) (norm_nonneg _) zero_le_one
    _ = M := one_mul M

/-- Full continuity, conjugation symmetry, conjugate-linearity, and compact finite-order seminorm
estimate for `sesquilinearPairing`. -/
theorem complexPairing_sesquilinear_continuity (T : 𝓓'(Ω, ℂ)) :
    Continuous (fun φ : 𝓓(Ω, ℂ) ↦ sesquilinearPairing T φ) ∧
      (∀ φ : 𝓓(Ω, ℂ), star (sesquilinearPairing T φ) = (conjDistribution T).complexPairing φ) ∧
      (∀ (c : ℂ) (φ ψ : 𝓓(Ω, ℂ)),
        sesquilinearPairing T (c • φ + ψ) =
          star c * sesquilinearPairing T φ + sesquilinearPairing T ψ) ∧
      (∀ K : Set E, IsCompact K → K ⊆ Ω →
        ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
          ∀ φ : 𝓓(Ω, ℂ), tsupport (φ : E → ℂ) ⊆ K → ∀ M : ℝ, 0 ≤ M →
            (∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i (φ : E → ℂ) x‖ ≤ M) →
            ‖sesquilinearPairing T φ‖ ≤ C * M) := by
  refine ⟨continuous_sesquilinearPairing T, fun φ ↦ star_sesquilinearPairing T φ,
    fun c φ ψ ↦ ?_, fun K hK hKΩ ↦ ?_⟩
  · simp
  · exact exists_norm_sesquilinearPairing_le T (K := ⟨K, hK⟩) hKΩ

end ConjugationAndSesquilinear

/-! ### 2. Smooth Bump Cutoffs, Partition-of-Unity Localization & BumpComp Bridge -/

section BumpCutoffAndLocalization

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω U : Opens E} {n : ℕ∞}

/-- Support localization for smooth bump cutoff `TestFunction.cutoffCLM`:
`tsupport (cutoffCLM ... φ)` lies in `tsupport χ ∩ tsupport φ` and inside the open set `U`. -/
theorem bumpCutoff_localization_support_subset {χ : E → ℝ} (hχ : ContDiff ℝ n χ)
    (hχU : tsupport χ ∩ Ω ⊆ U) (φ : 𝓓^{n}(Ω, F)) :
    tsupport (TestFunction.cutoffCLM hχ hχU φ : E → F) ⊆ tsupport χ ∩ tsupport (φ : E → F) ∧
      tsupport (TestFunction.cutoffCLM hχ hχU φ : E → F) ⊆ U := by
  have hcoe : (TestFunction.cutoffCLM hχ hχU φ : E → F) = fun x ↦ χ x • φ x :=
    funext (TestFunction.cutoffCLM_apply hχ hχU φ)
  refine ⟨?_, (TestFunction.cutoffCLM hχ hχU φ).tsupport_subset⟩
  rw [hcoe]
  exact subset_inter (tsupport_smul_subset_left _ _) (tsupport_smul_subset_right _ _)

/-- Dual distributional support localization for `Distribution.smulLeftCLM`:
`dsupport (Distribution.smulLeftCLM hχ T) ⊆ tsupport χ ∩ dsupport T`. -/
theorem dsupport_smulLeftCLM_cutoff_subset {G : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
    {χ : E → ℝ} (hχ : ContDiff ℝ n χ) (T : 𝓓'^{n}(Ω, G)) :
    dsupport (Distribution.smulLeftCLM hχ T) ⊆ tsupport χ ∩ dsupport T :=
  Distribution.dsupport_smulLeftCLM_subset_inter hχ T

section FiniteDimLocalization

variable [FiniteDimensional ℝ E]

/-- Given compact `K ⊆ W ⊆ Ω` (`W` open) containing `dsupport T`, there exists a smooth cutoff test
function `χ : 𝓓^{n}(Ω, ℝ)` equal to `1` near `K` and supported in `W` such that multiplying `T`
by `χ` fixes `T` and both `complexPairing` and `sesquilinearPairing` against `T`. -/
theorem exists_bumpCutoff_localization_pairing_eq {K W : Set E} (hK : IsCompact K)
    (hW : IsOpen W) (hKW : K ⊆ W) (hWΩ : W ⊆ Ω) (T : 𝓓'^{n}(Ω, ℂ)) (hTK : dsupport T ⊆ K) :
    ∃ χ : 𝓓^{n}(Ω, ℝ),
      (∀ x, χ x ∈ Set.Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧
      tsupport (χ : E → ℝ) ⊆ W ∧
      Distribution.smulLeftCLM χ.contDiff T = T ∧
      (∀ φ : 𝓓^{n}(Ω, ℂ),
        T.complexPairing φ = T.complexPairing (TestFunction.smulLeftCLM χ.contDiff φ)) ∧
      (∀ φ : 𝓓^{n}(Ω, ℂ),
        sesquilinearPairing T φ =
          sesquilinearPairing T (TestFunction.smulLeftCLM χ.contDiff φ)) := by
  obtain ⟨χ, hχ01, hχ1, hχW⟩ :=
    TestFunction.exists_cutoff_tsupport_subset (n := n) hK hW hKW hWΩ
  have hχT : ∀ᶠ x in 𝓝ˢ (dsupport T), χ x = 1 := hχ1.filter_mono (nhdsSet_mono hTK)
  have hsmul : Distribution.smulLeftCLM χ.contDiff T = T := by
    ext ψ
    rw [Distribution.smulLeftCLM_apply]
    refine Distribution.map_eq_map_of_eventuallyEq T ?_
    filter_upwards [hχT] with x hx
    simp [hx]
  refine ⟨χ, hχ01, hχ1, hχW, hsmul, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · rw [← Distribution.complexPairing_smulLeftCLM χ.contDiff T φ, hsmul]
  · simp_rw [sesquilinearPairing_apply]
    rw [← smulLeftCLM_conjTestFunction χ.contDiff φ,
      ← Distribution.complexPairing_smulLeftCLM χ.contDiff T (conjTestFunction φ), hsmul]

/-- Finite partition-of-unity decomposition for `Distribution.complexPairing` over an open cover
of `tsupport φ`. -/
theorem complexPairing_sum_subordinate (T : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(Ω, ℂ)) {ι : Type*}
    (U : ι → Set E) (hU : ∀ i, IsOpen (U i)) (hcover : tsupport (φ : E → ℂ) ⊆ ⋃ i, U i) :
    ∃ (s : Finset ι) (ψ : s → 𝓓^{n}(Ω, ℂ)),
      (∀ i, tsupport (ψ i : E → ℂ) ⊆ U i) ∧
      ∑ i, ψ i = φ ∧
      (∀ i x, ‖ψ i x‖ ≤ ‖φ x‖) ∧
      T.complexPairing φ = ∑ i, T.complexPairing (ψ i) := by
  obtain ⟨s, ψ, hψ, hsum, hnorm⟩ := TestFunction.exists_sum_subordinate φ U hU hcover
  refine ⟨s, ψ, hψ, hsum, hnorm, ?_⟩
  rw [← hsum, map_sum]

/-- Finite partition-of-unity decomposition for `sesquilinearPairing` over an open cover of
`tsupport φ`. -/
theorem sesquilinearPairing_sum_subordinate (T : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(Ω, ℂ)) {ι : Type*}
    (U : ι → Set E) (hU : ∀ i, IsOpen (U i)) (hcover : tsupport (φ : E → ℂ) ⊆ ⋃ i, U i) :
    ∃ (s : Finset ι) (ψ : s → 𝓓^{n}(Ω, ℂ)),
      (∀ i, tsupport (ψ i : E → ℂ) ⊆ U i) ∧
      ∑ i, ψ i = φ ∧
      (∀ i x, ‖ψ i x‖ ≤ ‖φ x‖) ∧
      sesquilinearPairing T φ = ∑ i, sesquilinearPairing T (ψ i) := by
  obtain ⟨s, ψ, hψ, hsum, hnorm⟩ := TestFunction.exists_sum_subordinate φ U hU hcover
  refine ⟨s, ψ, hψ, hsum, hnorm, ?_⟩
  rw [← hsum, sesquilinearPairing_sum_right]

end FiniteDimLocalization

/-- Complex-valued extension of `TauCeti.eq_zero_of_forall_intervalIntegral_mul_contDiffBump_comp`:
if `g : ℝ → ℂ` and `F : ℝ → ℝ` are continuous on `[a, T]` with `F` strictly antitone there, and
`∫ σ in a..T, g σ * (ψ (F σ) : ℂ) = 0` for every `ψ : ContDiffBump (F σ₀)`, then `g σ₀ = 0` for
`σ₀ ∈ (a, T)`. -/
theorem complex_eq_zero_of_forall_intervalIntegral_mul_contDiffBump_comp
    {g : ℝ → ℂ} {F : ℝ → ℝ} {a T σ₀ : ℝ}
    (hg : ContinuousOn g (Icc a T)) (hF : ContinuousOn F (Icc a T))
    (hFa : StrictAntiOn F (Icc a T)) (hσ : σ₀ ∈ Ioo a T)
    (h : ∀ ψ : ContDiffBump (F σ₀), ∫ σ in a..T, g σ * (ψ (F σ) : ℂ) = 0) :
    g σ₀ = 0 := by
  have hre_cont : ContinuousOn (fun σ ↦ (g σ).re) (Icc a T) :=
    Complex.continuous_re.comp_continuousOn hg
  have him_cont : ContinuousOn (fun σ ↦ (g σ).im) (Icc a T) :=
    Complex.continuous_im.comp_continuousOn hg
  have haT : a ≤ T := (hσ.1.trans hσ.2).le
  have hint (ψ : ContDiffBump (F σ₀)) :
      IntervalIntegrable (fun σ ↦ g σ * (ψ (F σ) : ℂ)) volume a T := by
    refine ContinuousOn.intervalIntegrable (a := a) (b := T) ?_
    rw [Set.uIcc_of_le haT]
    exact hg.mul (Complex.continuous_ofReal.comp_continuousOn
      (ψ.continuous.comp_continuousOn hF))
  have hre : (g σ₀).re = 0 := by
    refine hre_cont.eq_zero_of_forall_intervalIntegral_mul_contDiffBump_comp hF
      (fun σ hσ' hEq ↦ hFa.injOn hσ' (Ioo_subset_Icc_self hσ) hEq) (hσ.1.trans hσ.2)
      (Ioo_subset_Icc_self hσ) fun ψ ↦ ?_
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm (hint ψ)
    have h0 : Complex.reCLM (∫ σ in a..T, g σ * (ψ (F σ) : ℂ)) = 0 := by simp [h ψ]
    rw [← hcomm] at h0
    simpa [Complex.reCLM_apply] using h0
  have him : (g σ₀).im = 0 := by
    refine him_cont.eq_zero_of_forall_intervalIntegral_mul_contDiffBump_comp hF
      (fun σ hσ' hEq ↦ hFa.injOn hσ' (Ioo_subset_Icc_self hσ) hEq) (hσ.1.trans hσ.2)
      (Ioo_subset_Icc_self hσ) fun ψ ↦ ?_
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm (hint ψ)
    have h0 : Complex.imCLM (∫ σ in a..T, g σ * (ψ (F σ) : ℂ)) = 0 := by simp [h ψ]
    rw [← hcomm] at h0
    simpa [Complex.imCLM_apply] using h0
  exact Complex.ext hre him

/-- Vanishing of a continuous complex function `g` tested against `ContDiffBump` reparametrizations
implies that `g` vanishes on `(a, T)` and its regular distribution
`Distribution.ofFun ⟨Ioo a T, isOpen_Ioo⟩ g volume n` vanishes identically along with both its
`complexPairing` and `sesquilinearPairing`. -/
theorem ofFun_complexPairing_eq_zero_of_bumpComp_vanishing
    {g : ℝ → ℂ} {F : ℝ → ℝ} {a T : ℝ} {n : ℕ∞}
    (hg : ContinuousOn g (Icc a T)) (hF : ContinuousOn F (Icc a T))
    (hFa : StrictAntiOn F (Icc a T))
    (h : ∀ σ₀ ∈ Ioo a T, ∀ ψ : ContDiffBump (F σ₀),
      ∫ σ in a..T, g σ * (ψ (F σ) : ℂ) = 0) :
    (∀ σ ∈ Ioo a T, g σ = 0) ∧
      Distribution.ofFun ⟨Ioo a T, isOpen_Ioo⟩ g volume n = 0 ∧
      (∀ φ : 𝓓^{n}(⟨Ioo a T, isOpen_Ioo⟩, ℂ),
        (Distribution.ofFun ⟨Ioo a T, isOpen_Ioo⟩ g volume n).complexPairing φ = 0) ∧
      (∀ φ : 𝓓^{n}(⟨Ioo a T, isOpen_Ioo⟩, ℂ),
        sesquilinearPairing (Distribution.ofFun ⟨Ioo a T, isOpen_Ioo⟩ g volume n) φ = 0) := by
  have hzero : ∀ σ ∈ Ioo a T, g σ = 0 := fun σ hσ ↦
    complex_eq_zero_of_forall_intervalIntegral_mul_contDiffBump_comp hg hF hFa hσ (h σ hσ)
  have hae : g =ᵐ[volume.restrict (Ioo a T)] (0 : ℝ → ℂ) :=
    ae_restrict_of_forall_mem isOpen_Ioo.measurableSet fun σ hσ ↦ hzero σ hσ
  have hdist : Distribution.ofFun ⟨Ioo a T, isOpen_Ioo⟩ g volume n = 0 := by
    rw [Distribution.ofFun_congr_ae hae, Distribution.ofFun_zero]
  refine ⟨hzero, hdist, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · rw [hdist]
    simp [Distribution.complexPairing_apply]
  · rw [hdist, sesquilinearPairing_zero_left]

end BumpCutoffAndLocalization

/-! ### 3. Distributional Constancy Bridge -/

section ConstancyBridge

section DirectionLinearity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] {Ω : Opens E}

/-- Directional distributional derivative is additive in the direction vector. -/
theorem lineDerivOp_add_dir (T : 𝓓'(Ω, F)) (v w : E) :
    ∂_{v + w} T = ∂_{v} T + ∂_{w} T :=
  LineDeriv.lineDerivOp_left_add v w T

/-- Directional distributional derivative is `ℝ`-homogeneous in the direction vector. -/
theorem lineDerivOp_smul_dir (T : 𝓓'(Ω, F)) (c : ℝ) (v : E) :
    ∂_{c • v} T = c • ∂_{v} T :=
  LineDeriv.lineDerivOp_left_smul c v T

/-- Directional distributional derivative commutes with finite sums of direction vectors. -/
theorem lineDerivOp_sum_dir {ι : Type*} (s : Finset ι) (T : 𝓓'(Ω, F)) (v : ι → E) :
    ∂_{∑ i ∈ s, v i} T = ∑ i ∈ s, ∂_{v i} T := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lineDerivOp_add_dir, ih]

/-- Directional distributional derivative commutes with finite linear combinations of direction
vectors. -/
theorem lineDerivOp_sum_smul_dir {ι : Type*} (s : Finset ι) (T : 𝓓'(Ω, F)) (c : ι → ℝ)
    (v : ι → E) :
    ∂_{∑ i ∈ s, c i • v i} T = ∑ i ∈ s, c i • ∂_{v i} T := by
  rw [lineDerivOp_sum_dir]
  refine Finset.sum_congr rfl fun i _ ↦ lineDerivOp_smul_dir T (c i) (v i)

/-- On a space with finite basis `b`, vanishing of all coordinate derivatives `∂_{b i} T` is
equivalent to vanishing of all directional derivatives `∂_{v} T`. -/
theorem forall_basis_lineDerivOp_eq_zero_iff {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ E) (T : 𝓓'(Ω, F)) :
    (∀ i : ι, ∂_{b i} T = 0) ↔ (∀ v : E, ∂_{v} T = 0) := by
  let _ := Fintype.ofFinite ι
  refine ⟨fun h v ↦ ?_, fun h i ↦ h (b i)⟩
  rw [← b.sum_repr v, lineDerivOp_sum_smul_dir]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [h i, smul_zero]

end DirectionLinearity

section ConstancyRegular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {Ω : Opens E}

/-- Complex pairing of a constant regular distribution integrates `φ` against `c`. -/
theorem complexPairing_ofFun_const {n : ℕ∞} (μ : Measure E) [IsLocallyFiniteMeasure μ]
    (c : ℂ) (φ : 𝓓^{n}(Ω, ℂ)) :
    (Distribution.ofFun Ω (fun _ ↦ c) μ n).complexPairing φ = c * ∫ x, φ x ∂μ := by
  rw [Distribution.complexPairing_ofFun (locallyIntegrableOn_const c) φ]
  simp [mul_comm, integral_const_mul]

/-- Sesquilinear pairing of a constant regular distribution integrates `star φ` against `c`. -/
theorem sesquilinearPairing_ofFun_const {n : ℕ∞} (μ : Measure E) [IsLocallyFiniteMeasure μ]
    (c : ℂ) (φ : 𝓓^{n}(Ω, ℂ)) :
    sesquilinearPairing (Distribution.ofFun Ω (fun _ ↦ c) μ n) φ = c * star (∫ x, φ x ∂μ) := by
  rw [sesquilinearPairing_apply, complexPairing_ofFun_const]
  congr 1
  have hcoe : (fun x ↦ (conjTestFunction φ : E → ℂ) x) =
      fun x ↦ Complex.conjCLE.toContinuousLinearMap (φ x) :=
    funext fun x ↦ conjTestFunction_apply φ x
  rw [hcoe]
  exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)

/-- Conjugation characterization for constant regular distributions at arbitrary order `n`:
`conjDistribution T = ofFun Ω (fun _ ↦ c) μ n` if and only if
`T = ofFun Ω (fun _ ↦ star c) μ n`. -/
theorem conjDistribution_eq_ofFun_const_iff {n : ℕ∞} (T : 𝓓'^{n}(Ω, ℂ)) (μ : Measure E)
    [IsLocallyFiniteMeasure μ] (c : ℂ) :
    conjDistribution T = Distribution.ofFun Ω (fun _ ↦ c) μ n ↔
      T = Distribution.ofFun Ω (fun _ ↦ star c) μ n := by
  have hc : conjDistribution (Distribution.ofFun Ω (fun _ ↦ star c) μ n) =
      Distribution.ofFun Ω (fun _ ↦ c) μ n := by
    rw [conjDistribution_ofFun (locallyIntegrableOn_const _)]
    simp
  constructor
  · intro h
    rw [← conjDistribution_conjDistribution T, h,
      conjDistribution_ofFun (locallyIntegrableOn_const c)]
  · intro h
    rw [h, hc]

/-- `conjDistribution T` is uniquely represented by a constant distribution if and only if `T` is
uniquely represented by a constant distribution. -/
theorem conjDistribution_const_iff {n : ℕ∞} (T : 𝓓'^{n}(Ω, ℂ)) (μ : Measure E)
    [IsLocallyFiniteMeasure μ] :
    (∃! c : ℂ, conjDistribution T = Distribution.ofFun Ω (fun _ ↦ c) μ n) ↔
      ∃! c : ℂ, T = Distribution.ofFun Ω (fun _ ↦ c) μ n := by
  constructor
  · rintro ⟨c, hc, hu⟩
    refine ⟨star c, (conjDistribution_eq_ofFun_const_iff T μ c).mp hc, fun d hd ↦ ?_⟩
    have hd' : conjDistribution T = Distribution.ofFun Ω (fun _ ↦ star d) μ n := by
      rw [conjDistribution_eq_ofFun_const_iff, star_star]
      exact hd
    rw [← star_star d, hu (star d) hd']
  · rintro ⟨c, hc, hu⟩
    refine ⟨star c, ?_, fun d hd ↦ ?_⟩
    · dsimp only
      rw [conjDistribution_eq_ofFun_const_iff, star_star]
      exact hc
    · rw [← star_star d, hu (star d) ((conjDistribution_eq_ofFun_const_iff T μ d).mp hd)]

end ConstancyRegular

section ConstancyBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}

/-- Vanishing of all basis derivatives of a complex distribution is equivalent to vanishing of all
`complexPairing` values against basis derivatives of test functions. -/
theorem forall_basis_deriv_complexPairing_eq_zero_iff {ι : Type*} (b : Module.Basis ι ℝ E)
    (T : 𝓓'(Ω, ℂ)) :
    (∀ i : ι, ∂_{b i} T = 0) ↔
      ∀ (i : ι) (φ : 𝓓(Ω, ℂ)), T.complexPairing (∂_{b i} φ) = 0 := by
  refine ⟨fun h i φ ↦ ?_, fun h i ↦ ?_⟩
  · have h0 := congrArg (fun S : 𝓓'(Ω, ℂ) ↦ S.complexPairing φ) (h i)
    rw [Distribution.complexPairing_lineDerivOp, complexPairing_zero] at h0
    exact neg_eq_zero.mp h0
  · ext ψ
    have h0 := h i (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ)
    rw [Distribution.lineDerivOp_apply_apply, map_neg,
      ← Distribution.complexPairing_postcompCLM_ofRealCLM T,
      TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, ← TestFunction.lineDerivCLM_postcompCLM,
      ← TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, h0, neg_zero, zero_apply]

/-- Vanishing of all basis derivatives of a complex distribution is equivalent to vanishing of all
`sesquilinearPairing` values against basis derivatives of test functions. -/
theorem forall_basis_deriv_sesquilinearPairing_eq_zero_iff {ι : Type*} (b : Module.Basis ι ℝ E)
    (T : 𝓓'(Ω, ℂ)) :
    (∀ i : ι, ∂_{b i} T = 0) ↔
      ∀ (i : ι) (φ : 𝓓(Ω, ℂ)), sesquilinearPairing T (∂_{b i} φ) = 0 := by
  rw [forall_basis_deriv_complexPairing_eq_zero_iff b T]
  refine ⟨fun h i φ ↦ ?_, fun h i φ ↦ ?_⟩
  · rw [sesquilinearPairing_apply, ← lineDerivOp_conjTestFunction]
    exact h i (conjTestFunction φ)
  · have h' := h i (conjTestFunction φ)
    rw [sesquilinearPairing_apply, ← lineDerivOp_conjTestFunction,
      conjTestFunction_conjTestFunction] at h'
    exact h'

end ConstancyBasis

section ConstancyTheorems

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E}

/-- **Distributional constancy bridge from vanishing basis derivatives.** On a connected nonempty
open subset `Ω` of a finite-dimensional real normed space with additive Haar measure `μ`, a
Banach-valued distribution has vanishing directional derivatives along a finite basis `b` if and
only if it is integration against a unique constant. -/
theorem distributionalConstancy_of_zeroGrad_bridge {ι : Type*} (b : Module.Basis ι ℝ E)
    (T : 𝓓'(Ω, F)) (μ : Measure E) [μ.IsAddHaarMeasure] (hΩ : IsConnected (Ω : Set E)) :
    (∀ i : ι, ∂_{b i} T = 0) ↔ ∃! c : F, T = Distribution.ofFun Ω (fun _ ↦ c) μ ⊤ := by
  have : Finite ι := (FiniteDimensional.fintypeBasisIndex b).finite
  exact (forall_basis_lineDerivOp_eq_zero_iff b T).trans (T.forall_lineDerivOp_eq_zero_iff μ hΩ)

/-- Complex-pairing characterization of distributional constancy: `T.complexPairing φ = c * ∫ φ`
for a unique `c : ℂ` if and only if all basis derivatives of `T` vanish. -/
theorem complexPairing_const_iff_forall_basis_deriv_eq_zero {ι : Type*} (b : Module.Basis ι ℝ E)
    (T : 𝓓'(Ω, ℂ)) (μ : Measure E) [μ.IsAddHaarMeasure] (hΩ : IsConnected (Ω : Set E)) :
    (∃! c : ℂ, ∀ φ : 𝓓(Ω, ℂ), T.complexPairing φ = c * ∫ x, φ x ∂μ) ↔
      (∀ i : ι, ∂_{b i} T = 0) := by
  have heq (c : ℂ) :
      (∀ φ : 𝓓(Ω, ℂ), T.complexPairing φ = c * ∫ x, φ x ∂μ) ↔
        T = Distribution.ofFun Ω (fun _ ↦ c) μ ⊤ := by
    refine ⟨fun h ↦ ?_, fun h φ ↦ ?_⟩
    · ext ψ
      have hψ := h (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ)
      rw [Distribution.complexPairing_postcompCLM_ofRealCLM] at hψ
      have hcomm : ∫ x, (ψ x : ℂ) ∂μ = ((∫ x, ψ x ∂μ : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm
          (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)
      have hcoe : (fun x ↦ (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ : E → ℂ) x) =
          fun x ↦ (ψ x : ℂ) :=
        funext fun _ ↦ rfl
      rw [hcoe, hcomm] at hψ
      rw [hψ, Distribution.ofFun_apply (locallyIntegrableOn_const c), integral_smul_const,
        Complex.real_smul, mul_comm]
    · rw [h, complexPairing_ofFun_const]
  constructor
  · rintro ⟨c, hc, hu⟩
    rw [distributionalConstancy_of_zeroGrad_bridge b T μ hΩ]
    exact ⟨c, (heq c).mp hc, fun c' hc' ↦ hu c' ((heq c').mpr hc')⟩
  · intro h
    obtain ⟨c, hc, hu⟩ := (distributionalConstancy_of_zeroGrad_bridge b T μ hΩ).mp h
    exact ⟨c, (heq c).mpr hc, fun c' hc' ↦ hu c' ((heq c').mp hc')⟩

/-- Sesquilinear-pairing characterization of distributional constancy:
`sesquilinearPairing T φ = c * star (∫ φ)` for a unique `c : ℂ` if and only if all basis
derivatives of `T` vanish. -/
theorem sesquilinearPairing_const_iff_forall_basis_deriv_eq_zero {ι : Type*}
    (b : Module.Basis ι ℝ E) (T : 𝓓'(Ω, ℂ)) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hΩ : IsConnected (Ω : Set E)) :
    (∃! c : ℂ, ∀ φ : 𝓓(Ω, ℂ), sesquilinearPairing T φ = c * star (∫ x, φ x ∂μ)) ↔
      (∀ i : ι, ∂_{b i} T = 0) := by
  rw [← complexPairing_const_iff_forall_basis_deriv_eq_zero b T μ hΩ]
  have heq (c : ℂ) :
      (∀ φ : 𝓓(Ω, ℂ), sesquilinearPairing T φ = c * star (∫ x, φ x ∂μ)) ↔
        (∀ φ : 𝓓(Ω, ℂ), T.complexPairing φ = c * ∫ x, φ x ∂μ) := by
    have hconj_int (φ : 𝓓(Ω, ℂ)) :
        ∫ x, (conjTestFunction φ : E → ℂ) x ∂μ = star (∫ x, φ x ∂μ) := by
      have hcoe : (fun x ↦ (conjTestFunction φ : E → ℂ) x) =
          fun x ↦ Complex.conjCLE.toContinuousLinearMap (φ x) :=
        funext fun x ↦ conjTestFunction_apply φ x
      rw [hcoe]
      exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    refine ⟨fun h φ ↦ ?_, fun h φ ↦ ?_⟩
    · have h' := h (conjTestFunction φ)
      rw [sesquilinearPairing_apply, conjTestFunction_conjTestFunction, hconj_int φ,
        star_star] at h'
      exact h'
    · rw [sesquilinearPairing_apply, h (conjTestFunction φ), hconj_int φ]
  constructor <;> rintro ⟨c, hc, hu⟩
  · exact ⟨c, (heq c).mp hc, fun c' hc' ↦ hu c' ((heq c').mpr hc')⟩
  · exact ⟨c, (heq c).mpr hc, fun c' hc' ↦ hu c' ((heq c').mp hc')⟩

/-- Two Banach-valued distributions with the same basis derivatives on a connected nonempty open
domain differ by integration against a unique constant. -/
theorem existsUnique_sub_const_of_basis_deriv_eq {ι : Type*} (b : Module.Basis ι ℝ E)
    (T S : 𝓓'(Ω, F)) (μ : Measure E) [μ.IsAddHaarMeasure] (hΩ : IsConnected (Ω : Set E))
    (hTS : ∀ i : ι, ∂_{b i} T = ∂_{b i} S) :
    ∃! c : F, T - S = Distribution.ofFun Ω (fun _ ↦ c) μ ⊤ := by
  refine (distributionalConstancy_of_zeroGrad_bridge b (T - S) μ hΩ).mp fun i ↦ ?_
  simpa only [Distribution.lineDerivOp_eq_lineDerivCLM, map_sub, sub_eq_zero] using hTS i

end ConstancyTheorems

end ConstancyBridge

/-! ### 4. Dilation & Reflection Pullback Adjoint Formulas -/

section DilationAndReflectionPairings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V Ω : Opens E} {n : ℕ∞} {r : ℝ}

/-- Real scalar multiplication on `T` pulls out of `complexPairing` as multiplication by `(c : ℂ)`.
-/
theorem complexPairing_real_smul (c : ℝ) (T : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(Ω, ℂ)) :
    (c • T).complexPairing φ = (c : ℂ) * T.complexPairing φ := by
  simp [Distribution.complexPairing_apply, Complex.real_smul]
  ring

/-- Test-function dilation commutes with postcomposition by any continuous `ℝ`-linear map. -/
theorem postcompCLM_dilateCLM {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (hr : r ≠ 0)
    (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω) (L : F →L[ℝ] G) (φ : 𝓓^{n}(V, F)) :
    TestFunction.postcompCLM (𝕜 := ℝ) L (TestFunction.dilateCLM hr hVO φ) =
      TestFunction.dilateCLM hr hVO (TestFunction.postcompCLM (𝕜 := ℝ) L φ) := by
  ext x
  simp

/-- Test-function dilation commutes with `conjTestFunction`. -/
@[simp]
theorem conjTestFunction_dilateCLM (hr : r ≠ 0)
    (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω) (φ : 𝓓^{n}(V, ℂ)) :
    conjTestFunction (TestFunction.dilateCLM hr hVO φ) =
      TestFunction.dilateCLM hr hVO (conjTestFunction φ) :=
  postcompCLM_dilateCLM hr hVO Complex.conjCLE.toContinuousLinearMap φ

/-- Test-function reflection commutes with postcomposition by any continuous `ℝ`-linear map. -/
theorem postcompCLM_reflectCLM {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω)
    (L : F →L[ℝ] G) (φ : 𝓓^{n}(Ω, F)) :
    TestFunction.postcompCLM (𝕜 := ℝ) L (TestFunction.reflectCLM hΩ φ) =
      TestFunction.reflectCLM hΩ (TestFunction.postcompCLM (𝕜 := ℝ) L φ) := by
  ext x
  simp

/-- Test-function reflection commutes with `conjTestFunction`. -/
@[simp]
theorem conjTestFunction_reflectCLM (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (φ : 𝓓^{n}(Ω, ℂ)) :
    conjTestFunction (TestFunction.reflectCLM hΩ φ) =
      TestFunction.reflectCLM hΩ (conjTestFunction φ) :=
  postcompCLM_reflectCLM hΩ Complex.conjCLE.toContinuousLinearMap φ

/-- Adjoint formula for `Distribution.dilateCLM` on `complexPairing` for arbitrary order `n : ℕ∞`.
-/
theorem complexPairing_dilateCLM (hr : r ≠ 0) (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω)
    (T : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(V, ℂ)) :
    (Distribution.dilateCLM hr hVO T).complexPairing φ =
      T.complexPairing (TestFunction.dilateCLM hr hVO φ) := by
  simp only [Distribution.complexPairing_apply, Distribution.dilateCLM_apply,
    postcompCLM_dilateCLM]

/-- Adjoint formula for `Distribution.dilateCLM` on `sesquilinearPairing` for arbitrary `n : ℕ∞`. -/
theorem sesquilinearPairing_dilateCLM (hr : r ≠ 0) (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω)
    (T : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(V, ℂ)) :
    sesquilinearPairing (Distribution.dilateCLM hr hVO T) φ =
      sesquilinearPairing T (TestFunction.dilateCLM hr hVO φ) := by
  rw [sesquilinearPairing_apply, complexPairing_dilateCLM, ← conjTestFunction_dilateCLM,
    sesquilinearPairing_apply]

/-- Jacobian adjoint formula for geometric homothety pullback `Distribution.homothetyPullbackCLM`
on `complexPairing` for arbitrary order `n : ℕ∞`. -/
theorem dilationPullback_complexPairing_jacobian (hr : 0 < r)
    (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω) (T : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(V, ℂ)) :
    (Distribution.homothetyPullbackCLM hr hVO T).complexPairing φ =
      ((r ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) *
        T.complexPairing (TestFunction.dilateCLM hr.ne' hVO φ) := by
  rw [Distribution.homothetyPullbackCLM_def, smul_apply, complexPairing_real_smul,
    complexPairing_dilateCLM]

/-- Jacobian adjoint formula for `Distribution.homothetyPullbackCLM` on `sesquilinearPairing`. -/
theorem sesquilinearPairing_homothetyPullbackCLM (hr : 0 < r)
    (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω) (T : 𝓓'^{n}(Ω, ℂ)) (φ : 𝓓^{n}(V, ℂ)) :
    sesquilinearPairing (Distribution.homothetyPullbackCLM hr hVO T) φ =
      ((r ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) *
        sesquilinearPairing T (TestFunction.dilateCLM hr.ne' hVO φ) := by
  rw [sesquilinearPairing_apply, dilationPullback_complexPairing_jacobian,
    ← conjTestFunction_dilateCLM, sesquilinearPairing_apply]

/-- Adjoint formula for `Distribution.reflectCLM` on `complexPairing` for arbitrary `n : ℕ∞`. -/
theorem complexPairing_reflectCLM (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (T : 𝓓'^{n}(Ω, ℂ))
    (φ : 𝓓^{n}(Ω, ℂ)) :
    (Distribution.reflectCLM hΩ T).complexPairing φ =
      T.complexPairing (TestFunction.reflectCLM hΩ φ) := by
  simp only [Distribution.complexPairing_apply, Distribution.reflectCLM_apply,
    postcompCLM_reflectCLM]

/-- Adjoint formula for `Distribution.reflectCLM` on `sesquilinearPairing` for arbitrary `n : ℕ∞`.
-/
theorem sesquilinearPairing_reflectCLM (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (T : 𝓓'^{n}(Ω, ℂ))
    (φ : 𝓓^{n}(Ω, ℂ)) :
    sesquilinearPairing (Distribution.reflectCLM hΩ T) φ =
      sesquilinearPairing T (TestFunction.reflectCLM hΩ φ) := by
  rw [sesquilinearPairing_apply, complexPairing_reflectCLM, ← conjTestFunction_reflectCLM,
    sesquilinearPairing_apply]

/-- Complex pairing of `Distribution.evenPart`. -/
theorem complexPairing_evenPart (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (T : 𝓓'^{n}(Ω, ℂ))
    (φ : 𝓓^{n}(Ω, ℂ)) :
    (Distribution.evenPart hΩ T).complexPairing φ =
      (2⁻¹ : ℂ) * (T.complexPairing φ + T.complexPairing (TestFunction.reflectCLM hΩ φ)) := by
  rw [Distribution.evenPart_apply, complexPairing_real_smul, Distribution.complexPairing_add,
    complexPairing_reflectCLM]
  norm_num

/-- Complex pairing of `Distribution.oddPart`. -/
theorem complexPairing_oddPart (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (T : 𝓓'^{n}(Ω, ℂ))
    (φ : 𝓓^{n}(Ω, ℂ)) :
    (Distribution.oddPart hΩ T).complexPairing φ =
      (2⁻¹ : ℂ) * (T.complexPairing φ - T.complexPairing (TestFunction.reflectCLM hΩ φ)) := by
  rw [Distribution.oddPart_apply, complexPairing_real_smul, complexPairing_sub,
    complexPairing_reflectCLM]
  norm_num

/-- Sesquilinear pairing of `Distribution.evenPart`. -/
theorem sesquilinearPairing_evenPart (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (T : 𝓓'^{n}(Ω, ℂ))
    (φ : 𝓓^{n}(Ω, ℂ)) :
    sesquilinearPairing (Distribution.evenPart hΩ T) φ =
      (2⁻¹ : ℂ) *
        (sesquilinearPairing T φ + sesquilinearPairing T (TestFunction.reflectCLM hΩ φ)) := by
  rw [sesquilinearPairing_apply, complexPairing_evenPart, ← conjTestFunction_reflectCLM]
  rfl

/-- Sesquilinear pairing of `Distribution.oddPart`. -/
theorem sesquilinearPairing_oddPart (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (T : 𝓓'^{n}(Ω, ℂ))
    (φ : 𝓓^{n}(Ω, ℂ)) :
    sesquilinearPairing (Distribution.oddPart hΩ T) φ =
      (2⁻¹ : ℂ) *
        (sesquilinearPairing T φ - sesquilinearPairing T (TestFunction.reflectCLM hΩ φ)) := by
  rw [sesquilinearPairing_apply, complexPairing_oddPart, ← conjTestFunction_reflectCLM]
  rfl

section HaarDilation

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Geometric homothety pullback of a regular distribution `ofFun Ω f μ n` is
`ofFun V (f ∘ (r • ·)) μ n`. -/
theorem homothetyPullbackCLM_ofFun {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hr : 0 < r) (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω) (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → F} (hf : LocallyIntegrableOn f Ω μ) :
    Distribution.homothetyPullbackCLM hr hVO (Distribution.ofFun Ω f μ n) =
      Distribution.ofFun V (fun x ↦ f (r • x)) μ n := by
  rw [Distribution.homothetyPullbackCLM_eq_compCLMOfContinuousLinearEquiv hr hVO]
  have hmap : Set.MapsTo
      ((Units.mk0 r hr.ne') • ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) V Ω :=
    hVO.congr fun _ _ ↦ by simp
  simpa using Distribution.compCLMOfContinuousLinearEquiv_ofFun
    ((Units.mk0 r hr.ne') • ContinuousLinearEquiv.refl ℝ E) hmap μ hf

/-- Complex pairing of the homothety pullback of a regular distribution integrates against the
dilated function `f (r • x)`. -/
theorem complexPairing_homothetyPullbackCLM_ofFun (hr : 0 < r)
    (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω) (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℂ} (hf : LocallyIntegrableOn f Ω μ) (φ : 𝓓^{n}(V, ℂ)) :
    (Distribution.homothetyPullbackCLM hr hVO (Distribution.ofFun Ω f μ n)).complexPairing φ =
      ∫ x, φ x * f (r • x) ∂μ := by
  have hcomp : LocallyIntegrableOn (fun x ↦ f (r • x)) V μ := by
    have hmap : Set.MapsTo
        ((Units.mk0 r hr.ne') • ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) V Ω :=
      hVO.congr fun _ _ ↦ by simp
    simpa using hf.comp_continuousLinearEquiv_of_mapsTo
      ((Units.mk0 r hr.ne') • ContinuousLinearEquiv.refl ℝ E) hmap
  rw [homothetyPullbackCLM_ofFun hr hVO μ hf, Distribution.complexPairing_ofFun hcomp φ]

/-- Sesquilinear pairing of the homothety pullback of a regular distribution integrates against the
dilated function `f (r • x)`. -/
theorem sesquilinearPairing_homothetyPullbackCLM_ofFun (hr : 0 < r)
    (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω) (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℂ} (hf : LocallyIntegrableOn f Ω μ) (φ : 𝓓^{n}(V, ℂ)) :
    sesquilinearPairing
        (Distribution.homothetyPullbackCLM hr hVO (Distribution.ofFun Ω f μ n)) φ =
      ∫ x, star (φ x) * f (r • x) ∂μ := by
  have hcomp : LocallyIntegrableOn (fun x ↦ f (r • x)) V μ := by
    have hmap : Set.MapsTo
        ((Units.mk0 r hr.ne') • ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) V Ω :=
      hVO.congr fun _ _ ↦ by simp
    simpa using hf.comp_continuousLinearEquiv_of_mapsTo
      ((Units.mk0 r hr.ne') • ContinuousLinearEquiv.refl ℝ E) hmap
  rw [homothetyPullbackCLM_ofFun hr hVO μ hf, sesquilinearPairing_ofFun hcomp φ]

/-- Constant regular distributions are invariant under geometric homothety pullback. -/
theorem homothetyPullbackCLM_ofFun_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hr : 0 < r) (hVO : Set.MapsTo (fun x : E ↦ r • x) V Ω) (μ : Measure E)
    [μ.IsAddHaarMeasure] (c : F) :
    Distribution.homothetyPullbackCLM hr hVO (Distribution.ofFun Ω (fun _ ↦ c) μ n) =
      Distribution.ofFun V (fun _ ↦ c) μ n :=
  homothetyPullbackCLM_ofFun hr hVO μ (locallyIntegrableOn_const c)

end HaarDilation

end DilationAndReflectionPairings

/-! ### 5. Non-Vacuity & Separation Witnesses -/

section Witnesses

private noncomputable def unitBumpAtZero : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two

private noncomputable def realTestAtZero : 𝓓((⊤ : Opens ℝ), ℝ) :=
  ⟨unitBumpAtZero, unitBumpAtZero.contDiff, unitBumpAtZero.hasCompactSupport, Set.subset_univ _⟩

private lemma realTestAtZero_apply_zero : realTestAtZero 0 = 1 :=
  unitBumpAtZero.one_of_mem_closedBall (by simp [unitBumpAtZero])

private noncomputable def complexTestAtZero : 𝓓((⊤ : Opens ℝ), ℂ) :=
  TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM realTestAtZero

private lemma complexTestAtZero_apply_zero : complexTestAtZero 0 = 1 := by
  simp [complexTestAtZero, realTestAtZero_apply_zero]

private noncomputable def complexDeltaZero : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  Distribution.mapCLM Complex.ofRealCLM (Distribution.delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ))

/-- Non-vacuity and separation witness for `conjDistribution` and `sesquilinearPairing` vs
`Distribution.complexPairing` on `(⊤ : Opens ℝ)`: `sesquilinearPairing` sends `I • φ` to `-I` while
`complexPairing` sends `I • φ` to `I`, and `conjDistribution (I • δ₀) = -(I • δ₀) ≠ I • δ₀`. -/
theorem exists_sesquilinearPairing_ne_complexPairing_witness :
    ∃ (T : 𝓓'((⊤ : Opens ℝ), ℂ)) (φ : 𝓓((⊤ : Opens ℝ), ℂ)),
      T ≠ 0 ∧
      φ ≠ 0 ∧
      sesquilinearPairing T φ ≠ T.complexPairing φ ∧
      conjDistribution (Complex.I • T) ≠ Complex.I • T ∧
      conjDistribution (conjDistribution (Complex.I • T)) = Complex.I • T := by
  refine ⟨complexDeltaZero, Complex.I • complexTestAtZero, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun S : 𝓓'((⊤ : Opens ℝ), ℂ) ↦ S realTestAtZero) h0
    simp [complexDeltaZero, realTestAtZero_apply_zero] at h1
  · intro h0
    have h1 := congrArg (fun ψ : 𝓓((⊤ : Opens ℝ), ℂ) ↦ ψ 0) h0
    simp [complexTestAtZero_apply_zero] at h1
  · have hc : complexDeltaZero.complexPairing (Complex.I • complexTestAtZero) = Complex.I := by
      rw [map_smul, complexDeltaZero, Distribution.complexPairing_mapCLM_ofRealCLM_delta,
        complexTestAtZero_apply_zero, smul_eq_mul, mul_one]
    have hs : sesquilinearPairing complexDeltaZero (Complex.I • complexTestAtZero) =
      -Complex.I := by
      rw [sesquilinearPairing_smul_right, sesquilinearPairing_apply, complexDeltaZero]
      dsimp only [complexTestAtZero]
      rw [conjTestFunction_postcompCLM_ofRealCLM,
        Distribution.complexPairing_mapCLM_ofRealCLM_delta]
      simp [realTestAtZero_apply_zero]
    rw [hc, hs]
    intro h
    have him := congrArg Complex.im h
    norm_num at him
  · intro h
    have h1 := congrArg (fun S : 𝓓'((⊤ : Opens ℝ), ℂ) ↦ S realTestAtZero) h
    rw [conjDistribution_apply, smul_apply, complexDeltaZero,
      Distribution.mapCLM_apply, Distribution.delta_apply, Complex.ofRealCLM_apply,
      realTestAtZero_apply_zero, Complex.ofReal_one, smul_eq_mul, mul_one] at h1
    have him := congrArg Complex.im h1
    norm_num at him
  · exact conjDistribution_conjDistribution _

/-- Non-vacuity witness for `distributionalConstancy_of_zeroGrad_bridge` on `(⊤ : Opens ℝ)`:
a nontrivial constant distribution with vanishing basis derivative and unique constant `I`. -/
theorem exists_distributionalConstancy_of_zeroGrad_witness :
    ∃ (b : Module.Basis Unit ℝ ℝ) (T : 𝓓'((⊤ : Opens ℝ), ℂ)),
      T ≠ 0 ∧
      (∀ i : Unit, ∂_{b i} T = 0) ∧
      ∃! c : ℂ, T = Distribution.ofFun (⊤ : Opens ℝ) (fun _ ↦ c) volume ⊤ := by
  let b : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  let T : 𝓓'((⊤ : Opens ℝ), ℂ) := Distribution.ofFun (⊤ : Opens ℝ) (fun _ ↦ Complex.I) volume ⊤
  refine ⟨b, T, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨φ, -, -, hφint⟩ := TestFunction.exists_nonneg_integral_eq_one
      (μ := (volume : Measure ℝ)) (n := (⊤ : ℕ∞)) (⊤ : Opens ℝ).isOpen
      ⟨0, trivial⟩ Set.Subset.rfl
    have h1 := congrArg (fun S : 𝓓'((⊤ : Opens ℝ), ℂ) ↦ S φ) h0
    have hcomm : ∫ x : ℝ, (φ x : ℂ) = ((∫ x : ℝ, φ x : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm
        (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    simp only [T, Distribution.ofFun_apply (locallyIntegrableOn_const Complex.I),
      zero_apply, Complex.real_smul] at h1
    rw [integral_mul_const, hcomm, hφint] at h1
    norm_num at h1
  · intro i
    exact Distribution.lineDerivOp_ofFun_const volume Complex.I (b i)
  · exact (distributionalConstancy_of_zeroGrad_bridge b T volume isConnected_univ).mp fun i ↦
      Distribution.lineDerivOp_ofFun_const volume Complex.I (b i)

/-- Non-vacuity and strict support-shrinkage witness for `bumpCutoff_localization_support_subset`:
cutting off `complexTestAtZero` (which is positive at `3/2`) by a smaller bump supported in
`closedBall 0 1 ⊆ (-2, 2)` strictly shrinks topological support while fixing the value at `0`. -/
theorem exists_bumpCutoff_strict_support_witness :
    ∃ (U : Opens ℝ) (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
      (hχU : tsupport χ ∩ (⊤ : Opens ℝ) ⊆ U) (φ : 𝓓((⊤ : Opens ℝ), ℂ)),
      tsupport (TestFunction.cutoffCLM hχ hχU φ : ℝ → ℂ) ⊆ tsupport χ ∩ tsupport (φ : ℝ → ℂ) ∧
      tsupport (TestFunction.cutoffCLM hχ hχU φ : ℝ → ℂ) ⊆ U ∧
      TestFunction.cutoffCLM hχ hχU φ 0 = 1 ∧
      ((3 / 2 : ℝ) ∈ tsupport (φ : ℝ → ℂ) ∧
        (3 / 2 : ℝ) ∉ tsupport (TestFunction.cutoffCLM hχ hχU φ : ℝ → ℂ)) := by
  let U : Opens ℝ := ⟨Set.Ioo (-2 : ℝ) 2, isOpen_Ioo⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb_supp : tsupport (b : ℝ → ℝ) ⊆ closedBall 0 1 := b.tsupport_eq.subset
  have hχU : tsupport (b : ℝ → ℝ) ∩ (⊤ : Opens ℝ) ⊆ U := by
    intro x hx
    have hxb : x ∈ closedBall (0 : ℝ) 1 := hb_supp hx.1
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hxb
    exact ⟨by linarith, by linarith⟩
  refine ⟨U, b, b.contDiff, hχU, complexTestAtZero, ?_, ?_, ?_, ?_⟩
  · exact (bumpCutoff_localization_support_subset b.contDiff hχU complexTestAtZero).1
  · exact (bumpCutoff_localization_support_subset b.contDiff hχU complexTestAtZero).2
  · rw [TestFunction.cutoffCLM_apply]
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
    simp [hb0, complexTestAtZero_apply_zero]
  · refine ⟨?_, ?_⟩
    · apply subset_tsupport
      have hmem : (3 / 2 : ℝ) ∈ Metric.ball (0 : ℝ) unitBumpAtZero.rOut := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
        norm_num [unitBumpAtZero]
      have hpos : 0 < unitBumpAtZero (3 / 2 : ℝ) := unitBumpAtZero.pos_of_mem_ball hmem
      simp [complexTestAtZero, realTestAtZero, hpos.ne']
    · intro hmem
      have h1 : (3 / 2 : ℝ) ∈ closedBall (0 : ℝ) 1 :=
        hb_supp ((bumpCutoff_localization_support_subset b.contDiff hχU complexTestAtZero).1 hmem).1
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      norm_num at h1

/-- Non-vacuity witness for `dilationPullback_complexPairing_jacobian`: for `r = 2` on `ℝ`,
`homothetyPullbackCLM` scales `complexPairing` by the nontrivial Jacobian factor `2⁻¹ ≠ 1`. -/
theorem exists_dilationPullback_jacobian_witness :
    ∃ (r : ℝ) (hr : 0 < r) (hVO : Set.MapsTo (fun x : ℝ ↦ r • x) (⊤ : Opens ℝ) (⊤ : Opens ℝ))
      (T : 𝓓'((⊤ : Opens ℝ), ℂ)) (φ : 𝓓((⊤ : Opens ℝ), ℂ)),
      (Distribution.homothetyPullbackCLM hr hVO T).complexPairing φ =
        ((r ^ (-(Module.finrank ℝ ℝ : ℝ)) : ℝ) : ℂ) *
          T.complexPairing (TestFunction.dilateCLM hr.ne' hVO φ) ∧
      (Distribution.homothetyPullbackCLM hr hVO T).complexPairing φ = (2⁻¹ : ℂ) ∧
      (Distribution.homothetyPullbackCLM hr hVO T).complexPairing φ ≠ T.complexPairing φ := by
  have hVO : Set.MapsTo (fun x : ℝ ↦ (2 : ℝ) • x) (⊤ : Opens ℝ) (⊤ : Opens ℝ) := fun _ _ ↦ trivial
  have hval : (Distribution.homothetyPullbackCLM (by norm_num : (0 : ℝ) < 2) hVO
      complexDeltaZero).complexPairing complexTestAtZero = (2⁻¹ : ℂ) := by
    rw [dilationPullback_complexPairing_jacobian (by norm_num) hVO, Module.finrank_self,
      Nat.cast_one, Real.rpow_neg_one, complexDeltaZero,
      Distribution.complexPairing_mapCLM_ofRealCLM_delta, TestFunction.dilateCLM_apply, smul_zero,
      complexTestAtZero_apply_zero, mul_one]
    push_cast
    rfl
  refine ⟨2, by norm_num, hVO, complexDeltaZero, complexTestAtZero, ?_, hval, ?_⟩
  · exact dilationPullback_complexPairing_jacobian (by norm_num) hVO complexDeltaZero
      complexTestAtZero
  · rw [hval, complexDeltaZero, Distribution.complexPairing_mapCLM_ofRealCLM_delta,
      complexTestAtZero_apply_zero]
    norm_num

end Witnesses

end Analysis.DistributionInterop

end

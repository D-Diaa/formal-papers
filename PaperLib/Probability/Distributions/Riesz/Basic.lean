module

public import PaperLib.Probability.Distributions.Riesz.ConeIntegral
public import TauCeti.Probability.Distributions.Wishart.CharFun
public import TauCeti.Probability.Distributions.Wishart.Nonsingular
public import TauCeti.Probability.Moments.ComplexMGF

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.InvSub
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Wishart.Congruence

/-!
# Type I and Type II Real Symmetric Riesz Probability Measures

This module defines the Type I and Type II real symmetric Riesz densities and probability measures
on `selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)` against `TauCeti.symmetricLebesgue m`,
establishes exact bridges to `TauCeti.Probability.nonsingularWishartMeasure` at zero weight, and
derives closed-form real moment-generating functions and complex characteristic functions.

## Main definitions

* `ProbabilityTheory.rieszTypeIPDFReal`, `ProbabilityTheory.rieszTypeIPDF`,
  `ProbabilityTheory.rieszTypeIMeasure`: Type I Riesz density and probability measure with weight
  $q_\kappa(A)$ and normalizing constant $\Gamma_m^1(a, \kappa) \det(S)^a q_\kappa(S)$.
* `ProbabilityTheory.rieszTypeIIPDFReal`, `ProbabilityTheory.rieszTypeIIPDF`,
  `ProbabilityTheory.rieszTypeIIMeasure`: Type II Riesz density and probability measure with weight
  $q_\kappa(A^{-1})$ and normalizing constant $\Gamma_m^1(a, -\kappa) \det(S)^a q_\kappa(S^{-1})$.

## Main results

* `ProbabilityTheory.isProbabilityMeasure_rieszTypeIMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_rieszTypeIIMeasure`,
  `ProbabilityTheory.ae_posDef_rieszTypeIMeasure`,
  `ProbabilityTheory.ae_posDef_rieszTypeIIMeasure`: normalization and cone support.
* `ProbabilityTheory.rieszTypeIMeasure_zero_eq_rieszTypeIIMeasure_zero`,
  `ProbabilityTheory.map_two_smul_rieszTypeIMeasure_zero`,
  `ProbabilityTheory.map_two_smul_rieszTypeIIMeasure_zero`: zero-weight coincidence and pushforward
  bridge to `TauCeti.Probability.nonsingularWishartMeasure (2 * a) S`.
* `ProbabilityTheory.mem_integrableExpSet_trace_mul_rieszTypeIMeasure`,
  `ProbabilityTheory.mgf_trace_mul_rieszTypeIMeasure`,
  `ProbabilityTheory.mgf_trace_mul_rieszTypeIMeasure_inv_sub`,
  `ProbabilityTheory.mem_integrableExpSet_trace_mul_rieszTypeIIMeasure`,
  `ProbabilityTheory.mgf_trace_mul_rieszTypeIIMeasure`,
  `ProbabilityTheory.mgf_trace_mul_rieszTypeIIMeasure_inv_sub`: real moment-generating functions.
* `ProbabilityTheory.isHermitian_transpose_mul_mul`,
  `ProbabilityTheory.charFun_rieszTypeIMeasure_int`,
  `ProbabilityTheory.charFun_rieszTypeIIMeasure_int`,
  `ProbabilityTheory.charFun_rieszTypeIMeasure_int_of_int_shape`: complex characteristic functions
  for integer weights via analytic continuation of the MGF.
* `ProbabilityTheory.rieszTypeIPDFReal_fin_one_of_posDef`,
  `ProbabilityTheory.rieszTypeI_finTwo_witness`, `ProbabilityTheory.rieszTypeII_finTwo_witness`,
  `ProbabilityTheory.rieszTypeIMeasure_not_posDef_witness`: concrete `Fin 1` and `Fin 2` witnesses.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Real Set TauCeti
open scoped ComplexOrder ENNReal Matrix

namespace ProbabilityTheory

/-! ### Section 1: Type I and Type II Riesz densities and probability measures -/

section DensitiesAndMeasures

variable {m : ℕ} {a : ℝ} {κ : Fin m → ℝ} {S : Matrix (Fin m) (Fin m) ℝ}

private theorem measurable_posDef_riesz_density (a : ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    {g : Matrix (Fin m) (Fin m) ℝ → ℝ} (hg : Measurable g) (c : ℝ) :
    Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
      Set.indicator {B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
          (B : Matrix (Fin m) (Fin m) ℝ).PosDef}
        (fun B ↦ (B : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
          g (B : Matrix (Fin m) (Fin m) ℝ) *
          Real.exp (-(S⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ)).trace) / c) A := by
  have hcoe : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
      (A : Matrix (Fin m) (Fin m) ℝ) := measurable_subtype_coe
  have hdet : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
      (A : Matrix (Fin m) (Fin m) ℝ).det :=
    (Continuous.matrix_det continuous_id).measurable.comp hcoe
  have htr : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
      (S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (hcoe.eval_matrix (i := k) (j := i))
  refine Measurable.indicator ?_ (measurableSet_posDefMatrix m)
  exact (((hdet.pow_const _).mul (hg.comp hcoe)).mul (Real.measurable_exp.comp htr.neg)).div_const c

private theorem isProb_withDensity_posDef
    {f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) → ℝ≥0∞}
    {g : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hzero : ∀ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
      ¬(A : Matrix (Fin m) (Fin m) ℝ).PosDef → f A = 0)
    (hpos : ∀ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
      (A : Matrix (Fin m) (Fin m) ℝ).PosDef → f A = ENNReal.ofReal (g A / c))
    (hint : ∫⁻ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef}, ENNReal.ofReal (g A) ∂symmetricLebesgue m =
      ENNReal.ofReal c) :
    IsProbabilityMeasure ((symmetricLebesgue m).withDensity f) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← lintegral_add_compl _ (measurableSet_posDefMatrix m),
    setLIntegral_eq_zero (measurableSet_posDefMatrix m).compl hzero, add_zero]
  have hpt : ∀ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
      (A : Matrix (Fin m) (Fin m) ℝ).PosDef →
      f A = ENNReal.ofReal c⁻¹ * ENNReal.ofReal (g A) := fun A hA ↦ by
    rw [hpos A hA, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), div_eq_inv_mul]
  rw [setLIntegral_congr_fun (measurableSet_posDefMatrix m) hpt,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hint,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]

/-- Real-valued Type I Riesz density on `selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)`,
supported on the positive-definite cone and zero outside. -/
def rieszTypeIPDFReal (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) : ℝ :=
  Set.indicator {B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
      (B : Matrix (Fin m) (Fin m) ℝ).PosDef}
    (fun B ↦ (B : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
        Matrix.realGeneralizedPower κ (B : Matrix (Fin m) (Fin m) ℝ) *
        Real.exp (-(S⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ)).trace) /
      (Real.genMultivariateGamma 1 a κ * S.det ^ a * Matrix.realGeneralizedPower κ S)) A

theorem rieszTypeIPDFReal_def (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    rieszTypeIPDFReal a κ S A =
      Set.indicator {B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
          (B : Matrix (Fin m) (Fin m) ℝ).PosDef}
        (fun B ↦ (B : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
            Matrix.realGeneralizedPower κ (B : Matrix (Fin m) (Fin m) ℝ) *
            Real.exp (-(S⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ)).trace) /
          (Real.genMultivariateGamma 1 a κ * S.det ^ a * Matrix.realGeneralizedPower κ S)) A := rfl

@[simp]
theorem rieszTypeIPDFReal_of_posDef (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)}
    (hA : (A : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    rieszTypeIPDFReal a κ S A =
      (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
          Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ) *
          Real.exp (-(S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace) /
        (Real.genMultivariateGamma 1 a κ * S.det ^ a * Matrix.realGeneralizedPower κ S) :=
  Set.indicator_of_mem hA _

@[simp]
theorem rieszTypeIPDFReal_of_not_posDef (a : ℝ) (κ : Fin m → ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)}
    (hA : ¬(A : Matrix (Fin m) (Fin m) ℝ).PosDef) : rieszTypeIPDFReal a κ S A = 0 :=
  Set.indicator_of_notMem hA _

private theorem rieszTypeI_const_pos (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i) :
    0 < Real.genMultivariateGamma 1 a κ * S.det ^ a * Matrix.realGeneralizedPower κ S :=
  mul_pos (mul_pos (Real.genMultivariateGamma_pos fun i ↦ by linarith [h i])
    (Real.rpow_pos_of_pos hS.det_pos a)) (hS.realGeneralizedPower_pos κ)

/-- Nonnegativity of `rieszTypeIPDFReal` on the entire symmetric matrix space under valid scale
and shape parameters. -/
theorem rieszTypeIPDFReal_nonneg (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    0 ≤ rieszTypeIPDFReal a κ S A := by
  by_cases hA : (A : Matrix (Fin m) (Fin m) ℝ).PosDef
  · rw [rieszTypeIPDFReal_of_posDef a κ S hA]
    exact div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hA.det_pos.le _)
      (hA.realGeneralizedPower_pos κ).le) (Real.exp_nonneg _)) (rieszTypeI_const_pos hS h).le
  · simp [hA]

/-- Strict positivity characterization of `rieszTypeIPDFReal`: under valid parameters, the density
is strictly positive if and only if `A` is positive definite. -/
theorem rieszTypeIPDFReal_pos_iff (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i)
    {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)} :
    0 < rieszTypeIPDFReal a κ S A ↔ (A : Matrix (Fin m) (Fin m) ℝ).PosDef := by
  refine ⟨fun hpos ↦ ?_, fun hA ↦ ?_⟩
  · by_contra hA; simp [hA] at hpos
  · rw [rieszTypeIPDFReal_of_posDef a κ S hA]
    exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hA.det_pos _)
      (hA.realGeneralizedPower_pos κ)) (Real.exp_pos _)) (rieszTypeI_const_pos hS h)

/-- `ℝ≥0∞`-valued Type I Riesz density. -/
def rieszTypeIPDF (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (rieszTypeIPDFReal a κ S A)

theorem rieszTypeIPDF_def (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    rieszTypeIPDF a κ S A = ENNReal.ofReal (rieszTypeIPDFReal a κ S A) := rfl

@[simp]
theorem rieszTypeIPDF_of_posDef (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)}
    (hA : (A : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    rieszTypeIPDF a κ S A = ENNReal.ofReal
      ((A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
          Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ) *
          Real.exp (-(S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace) /
        (Real.genMultivariateGamma 1 a κ * S.det ^ a * Matrix.realGeneralizedPower κ S)) := by
  rw [rieszTypeIPDF_def, rieszTypeIPDFReal_of_posDef a κ S hA]

@[simp]
theorem rieszTypeIPDF_of_not_posDef (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)}
    (hA : ¬(A : Matrix (Fin m) (Fin m) ℝ).PosDef) : rieszTypeIPDF a κ S A = 0 := by
  simp [rieszTypeIPDF_def, hA]

theorem rieszTypeIPDF_pos_iff (hS : S.PosDef) (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i)
    {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)} :
    0 < rieszTypeIPDF a κ S A ↔ (A : Matrix (Fin m) (Fin m) ℝ).PosDef := by
  rw [rieszTypeIPDF_def, ENNReal.ofReal_pos]; exact rieszTypeIPDFReal_pos_iff hS h

@[simp]
theorem rieszTypeIPDF_ne_top (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    rieszTypeIPDF a κ S A ≠ ⊤ := ENNReal.ofReal_ne_top

/-- Conversion from the `ℝ≥0∞`-valued Type I Riesz density back to `rieszTypeIPDFReal`. -/
theorem toReal_rieszTypeIPDF (hS : S.PosDef) (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    (rieszTypeIPDF a κ S A).toReal = rieszTypeIPDFReal a κ S A :=
  ENNReal.toReal_ofReal (rieszTypeIPDFReal_nonneg hS h A)

/-- Borel measurability of the real-valued Type I Riesz density. -/
@[fun_prop]
theorem measurable_rieszTypeIPDFReal (a : ℝ) (κ : Fin m → ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) : Measurable (rieszTypeIPDFReal a κ S) :=
  measurable_posDef_riesz_density a S (Matrix.measurable_realGeneralizedPower κ) _

/-- Borel measurability of the `ℝ≥0∞`-valued Type I Riesz density. -/
@[fun_prop]
theorem measurable_rieszTypeIPDF (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ) :
    Measurable (rieszTypeIPDF a κ S) :=
  (measurable_rieszTypeIPDFReal a κ S).ennreal_ofReal

/-- **Type I Riesz probability measure** of shape `a`, weight `κ`, and positive-definite scale `S`
on `selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)`. Set to `0` outside the valid parameter
domain `S.PosDef ∧ ∀ i, (i : ℕ) / 2 < a + κ i`. -/
def rieszTypeIMeasure (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ) :
    Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :=
  @ite _ (S.PosDef ∧ ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i) (Classical.propDecidable _)
    ((symmetricLebesgue m).withDensity (rieszTypeIPDF a κ S)) 0

theorem rieszTypeIMeasure_def (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ) :
    rieszTypeIMeasure a κ S =
      @ite _ (S.PosDef ∧ ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i) (Classical.propDecidable _)
        ((symmetricLebesgue m).withDensity (rieszTypeIPDF a κ S)) 0 := rfl

/-- On the valid parameter domain, `rieszTypeIMeasure a κ S` is `symmetricLebesgue m` weighted
by `rieszTypeIPDF a κ S`. -/
theorem rieszTypeIMeasure_of_valid (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i) :
    rieszTypeIMeasure a κ S = (symmetricLebesgue m).withDensity (rieszTypeIPDF a κ S) := by
  classical rw [rieszTypeIMeasure, ite_eq_left ⟨hS, h⟩]

@[simp]
theorem rieszTypeIMeasure_of_not_posDef (a : ℝ) (κ : Fin m → ℝ) (hS : ¬S.PosDef) :
    rieszTypeIMeasure a κ S = 0 := by
  classical rw [rieszTypeIMeasure, ite_eq_right fun hv ↦ hS hv.1]

/-- Under `S.PosDef` and `∀ i, (i : ℕ) / 2 < a + κ i`, `rieszTypeIMeasure a κ S` is a
probability measure. -/
theorem isProbabilityMeasure_rieszTypeIMeasure (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i) :
    IsProbabilityMeasure (rieszTypeIMeasure a κ S) := by
  rw [rieszTypeIMeasure_of_valid hS h]
  exact isProb_withDensity_posDef (rieszTypeI_const_pos hS h)
    (fun A hA ↦ rieszTypeIPDF_of_not_posDef a κ S hA)
    (fun A hA ↦ rieszTypeIPDF_of_posDef a κ S hA)
    (lintegral_posDef_rieszTypeI_scale_eq hS h)

/-- Almost every sample matrix under `rieszTypeIMeasure a κ S` is positive definite. -/
theorem ae_posDef_rieszTypeIMeasure (a : ℝ) (κ : Fin m → ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) :
    ∀ᵐ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ∂rieszTypeIMeasure a κ S,
      (A : Matrix (Fin m) (Fin m) ℝ).PosDef := by
  rw [ae_iff]
  by_cases hv : S.PosDef ∧ ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i
  · rw [rieszTypeIMeasure_of_valid hv.1 hv.2]
    change ((symmetricLebesgue m).withDensity (rieszTypeIPDF a κ S))
      {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef}ᶜ = 0
    rw [withDensity_apply _ (measurableSet_posDefMatrix m).compl]
    exact setLIntegral_eq_zero (measurableSet_posDefMatrix m).compl
      fun A hA ↦ rieszTypeIPDF_of_not_posDef a κ S hA
  · classical rw [rieszTypeIMeasure, ite_eq_right hv]; simp

/-- Real-valued Type II Riesz density on `selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)`,
supported on the positive-definite cone and zero outside. -/
def rieszTypeIIPDFReal (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) : ℝ :=
  Set.indicator {B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
      (B : Matrix (Fin m) (Fin m) ℝ).PosDef}
    (fun B ↦ (B : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
        Matrix.realGeneralizedPower κ (B : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
        Real.exp (-(S⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ)).trace) /
      (Real.negGenMultivariateGamma 1 a κ * S.det ^ a * Matrix.realGeneralizedPower κ S⁻¹)) A

theorem rieszTypeIIPDFReal_def (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    rieszTypeIIPDFReal a κ S A =
      Set.indicator {B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
          (B : Matrix (Fin m) (Fin m) ℝ).PosDef}
        (fun B ↦ (B : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
            Matrix.realGeneralizedPower κ (B : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
            Real.exp (-(S⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ)).trace) /
          (Real.negGenMultivariateGamma 1 a κ * S.det ^ a *
            Matrix.realGeneralizedPower κ S⁻¹)) A := rfl

@[simp]
theorem rieszTypeIIPDFReal_of_posDef (a : ℝ) (κ : Fin m → ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)}
    (hA : (A : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    rieszTypeIIPDFReal a κ S A =
      (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
          Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
          Real.exp (-(S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace) /
        (Real.negGenMultivariateGamma 1 a κ * S.det ^ a * Matrix.realGeneralizedPower κ S⁻¹) :=
  Set.indicator_of_mem hA _

@[simp]
theorem rieszTypeIIPDFReal_of_not_posDef (a : ℝ) (κ : Fin m → ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)}
    (hA : ¬(A : Matrix (Fin m) (Fin m) ℝ).PosDef) : rieszTypeIIPDFReal a κ S A = 0 :=
  Set.indicator_of_notMem hA _

private theorem rieszTypeII_const_pos (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - κ i) :
    0 < Real.negGenMultivariateGamma 1 a κ * S.det ^ a *
      Matrix.realGeneralizedPower κ S⁻¹ := by
  have hΓ : 0 < Real.negGenMultivariateGamma 1 a κ := by
    rw [Real.negGenMultivariateGamma_eq_genMultivariateGamma_rev]
    exact Real.genMultivariateGamma_pos fun j ↦ by
      have hj := h j.rev; rw [Fin.rev_rev] at hj; linarith
  exact mul_pos (mul_pos hΓ (Real.rpow_pos_of_pos hS.det_pos a))
    (hS.inv.realGeneralizedPower_pos κ)

/-- Nonnegativity of `rieszTypeIIPDFReal` on the entire symmetric matrix space under valid scale
and shape parameters. -/
theorem rieszTypeIIPDFReal_nonneg (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - κ i)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    0 ≤ rieszTypeIIPDFReal a κ S A := by
  by_cases hA : (A : Matrix (Fin m) (Fin m) ℝ).PosDef
  · rw [rieszTypeIIPDFReal_of_posDef a κ S hA]
    exact div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hA.det_pos.le _)
      (hA.inv.realGeneralizedPower_pos κ).le) (Real.exp_nonneg _))
      (rieszTypeII_const_pos hS h).le
  · simp [hA]

/-- Strict positivity characterization of `rieszTypeIIPDFReal`: under valid parameters, the
density is strictly positive if and only if `A` is positive definite. -/
theorem rieszTypeIIPDFReal_pos_iff (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - κ i)
    {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)} :
    0 < rieszTypeIIPDFReal a κ S A ↔ (A : Matrix (Fin m) (Fin m) ℝ).PosDef := by
  refine ⟨fun hpos ↦ ?_, fun hA ↦ ?_⟩
  · by_contra hA; simp [hA] at hpos
  · rw [rieszTypeIIPDFReal_of_posDef a κ S hA]
    exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hA.det_pos _)
      (hA.inv.realGeneralizedPower_pos κ)) (Real.exp_pos _)) (rieszTypeII_const_pos hS h)

/-- `ℝ≥0∞`-valued Type II Riesz density. -/
def rieszTypeIIPDF (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (rieszTypeIIPDFReal a κ S A)

theorem rieszTypeIIPDF_def (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    rieszTypeIIPDF a κ S A = ENNReal.ofReal (rieszTypeIIPDFReal a κ S A) := rfl

@[simp]
theorem rieszTypeIIPDF_of_posDef (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)}
    (hA : (A : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    rieszTypeIIPDF a κ S A = ENNReal.ofReal
      ((A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
          Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
          Real.exp (-(S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace) /
        (Real.negGenMultivariateGamma 1 a κ * S.det ^ a *
          Matrix.realGeneralizedPower κ S⁻¹)) := by
  rw [rieszTypeIIPDF_def, rieszTypeIIPDFReal_of_posDef a κ S hA]

@[simp]
theorem rieszTypeIIPDF_of_not_posDef (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)}
    (hA : ¬(A : Matrix (Fin m) (Fin m) ℝ).PosDef) : rieszTypeIIPDF a κ S A = 0 := by
  simp [rieszTypeIIPDF_def, hA]

theorem rieszTypeIIPDF_pos_iff (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - κ i)
    {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)} :
    0 < rieszTypeIIPDF a κ S A ↔ (A : Matrix (Fin m) (Fin m) ℝ).PosDef := by
  rw [rieszTypeIIPDF_def, ENNReal.ofReal_pos]; exact rieszTypeIIPDFReal_pos_iff hS h

@[simp]
theorem rieszTypeIIPDF_ne_top (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    rieszTypeIIPDF a κ S A ≠ ⊤ := ENNReal.ofReal_ne_top

/-- Conversion from the `ℝ≥0∞`-valued Type II Riesz density back to `rieszTypeIIPDFReal`. -/
theorem toReal_rieszTypeIIPDF (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - κ i)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    (rieszTypeIIPDF a κ S A).toReal = rieszTypeIIPDFReal a κ S A :=
  ENNReal.toReal_ofReal (rieszTypeIIPDFReal_nonneg hS h A)

/-- Borel measurability of the real-valued Type II Riesz density. -/
@[fun_prop]
theorem measurable_rieszTypeIIPDFReal (a : ℝ) (κ : Fin m → ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) : Measurable (rieszTypeIIPDFReal a κ S) :=
  measurable_posDef_riesz_density a S
    ((Matrix.measurable_realGeneralizedPower κ).comp TauCeti.measurable_matrix_inv) _

/-- Borel measurability of the `ℝ≥0∞`-valued Type II Riesz density. -/
@[fun_prop]
theorem measurable_rieszTypeIIPDF (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ) :
    Measurable (rieszTypeIIPDF a κ S) :=
  (measurable_rieszTypeIIPDFReal a κ S).ennreal_ofReal

/-- **Type II Riesz probability measure** of shape `a`, weight `κ`, and positive-definite scale `S`
on `selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)`. Set to `0` outside the valid parameter
domain `S.PosDef ∧ ∀ i, (i.rev : ℕ) / 2 < a - κ i`. -/
def rieszTypeIIMeasure (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ) :
    Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :=
  @ite _ (S.PosDef ∧ ∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - κ i) (Classical.propDecidable _)
    ((symmetricLebesgue m).withDensity (rieszTypeIIPDF a κ S)) 0

theorem rieszTypeIIMeasure_def (a : ℝ) (κ : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ) :
    rieszTypeIIMeasure a κ S =
      @ite _ (S.PosDef ∧ ∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - κ i) (Classical.propDecidable _)
        ((symmetricLebesgue m).withDensity (rieszTypeIIPDF a κ S)) 0 := rfl

/-- On the valid parameter domain, `rieszTypeIIMeasure a κ S` is `symmetricLebesgue m` weighted
by `rieszTypeIIPDF a κ S`. -/
theorem rieszTypeIIMeasure_of_valid (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - κ i) :
    rieszTypeIIMeasure a κ S = (symmetricLebesgue m).withDensity (rieszTypeIIPDF a κ S) := by
  classical rw [rieszTypeIIMeasure, ite_eq_left ⟨hS, h⟩]

@[simp]
theorem rieszTypeIIMeasure_of_not_posDef (a : ℝ) (κ : Fin m → ℝ) (hS : ¬S.PosDef) :
    rieszTypeIIMeasure a κ S = 0 := by
  classical rw [rieszTypeIIMeasure, ite_eq_right fun hv ↦ hS hv.1]

/-- Under `S.PosDef` and `∀ i, (i.rev : ℕ) / 2 < a - κ i`, `rieszTypeIIMeasure a κ S` is a
probability measure. -/
theorem isProbabilityMeasure_rieszTypeIIMeasure (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - κ i) :
    IsProbabilityMeasure (rieszTypeIIMeasure a κ S) := by
  rw [rieszTypeIIMeasure_of_valid hS h]
  exact isProb_withDensity_posDef (rieszTypeII_const_pos hS h)
    (fun A hA ↦ rieszTypeIIPDF_of_not_posDef a κ S hA)
    (fun A hA ↦ rieszTypeIIPDF_of_posDef a κ S hA)
    (lintegral_posDef_rieszTypeII_scale_eq hS h)

/-- Almost every sample matrix under `rieszTypeIIMeasure a κ S` is positive definite. -/
theorem ae_posDef_rieszTypeIIMeasure (a : ℝ) (κ : Fin m → ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) :
    ∀ᵐ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ∂rieszTypeIIMeasure a κ S,
      (A : Matrix (Fin m) (Fin m) ℝ).PosDef := by
  rw [ae_iff]
  by_cases hv : S.PosDef ∧ ∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - κ i
  · rw [rieszTypeIIMeasure_of_valid hv.1 hv.2]
    change ((symmetricLebesgue m).withDensity (rieszTypeIIPDF a κ S))
      {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef}ᶜ = 0
    rw [withDensity_apply _ (measurableSet_posDefMatrix m).compl]
    exact setLIntegral_eq_zero (measurableSet_posDefMatrix m).compl
      fun A hA ↦ rieszTypeIIPDF_of_not_posDef a κ S hA
  · classical rw [rieszTypeIIMeasure, ite_eq_right hv]; simp

end DensitiesAndMeasures

/-! ### Section 2: Exact zero-weight and Wishart bridges -/

section WishartBridge

variable {m : ℕ} {a : ℝ} {S : Matrix (Fin m) (Fin m) ℝ}

/-- At zero weight `κ = 0`, the Type I and Type II Riesz probability measures coincide
unconditionally. -/
theorem rieszTypeIMeasure_zero_eq_rieszTypeIIMeasure_zero (a : ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) :
    rieszTypeIMeasure a 0 S = rieszTypeIIMeasure a 0 S := by
  have hpdf : rieszTypeIPDF a 0 S = rieszTypeIIPDF a 0 S := by
    funext A
    simp only [rieszTypeIPDF_def, rieszTypeIIPDF_def, rieszTypeIPDFReal_def, rieszTypeIIPDFReal_def,
      Matrix.realGeneralizedPower_zero, Real.genMultivariateGamma_zero_weight,
      Real.negGenMultivariateGamma_zero_weight]
  have hcond : (∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + (0 : Fin m → ℝ) i) ↔
      (∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - (0 : Fin m → ℝ) i) := by
    simp only [Pi.zero_apply, add_zero, sub_zero]
    exact ⟨fun h i ↦ h i.rev, fun h i ↦ by simpa using h i.rev⟩
  classical
  simp only [rieszTypeIMeasure_def, rieszTypeIIMeasure_def, hpdf, hcond]
  split_ifs <;> rfl

/-- **Exact Wishart bridge for Type I Riesz at zero weight**: pushing forward
`rieszTypeIMeasure a 0 S` by `A ↦ (2 : ℝ) • A` yields
`TauCeti.Probability.nonsingularWishartMeasure (2 * a) S`. -/
theorem map_two_smul_rieszTypeIMeasure_zero (hS : S.PosDef) (ha : ((m : ℝ) - 1) / 2 < a) :
    (rieszTypeIMeasure a 0 S).map
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦ (2 : ℝ) • A) =
      TauCeti.Probability.nonsingularWishartMeasure (2 * a) S := by
  have hvalid : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + (0 : Fin m → ℝ) i := fun i ↦ by
    have hlt : ((i : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.isLt
    simp only [Pi.zero_apply, add_zero]; linarith
  set Cmat : Matrix (Fin m) (Fin m) ℝ := √2 • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hCdet : Cmat.det = √2 ^ m := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hCdet_pos : 0 < Cmat.det := by rw [hCdet]; positivity
  set C : Matrix.GeneralLinearGroup (Fin m) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Cmat hCdet_pos.ne'
  have hCfun : (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦ (2 : ℝ) • A) =
      ⇑(Matrix.GeneralLinearGroup.symmetricCongruence C) := by
    funext A; apply Subtype.ext
    rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply]
    change (2 : ℝ) • (A : Matrix (Fin m) (Fin m) ℝ) =
      (√2 • 1) * (A : Matrix (Fin m) (Fin m) ℝ) * (√2 • 1)ᵀ
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, Real.mul_self_sqrt (by norm_num)]
  have hCinv : ∀ B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
      ((Matrix.GeneralLinearGroup.symmetricCongruence C⁻¹ B :
          selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) : Matrix (Fin m) (Fin m) ℝ) =
        (2 : ℝ)⁻¹ • (B : Matrix (Fin m) (Fin m) ℝ) := fun B ↦ by
    have hinv : ((C⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) =
        (√2)⁻¹ • 1 := by
      rw [Matrix.coe_units_inv]
      refine Matrix.inv_eq_right_inv ?_
      change (√2 • (1 : Matrix (Fin m) (Fin m) ℝ)) * ((√2)⁻¹ • 1) = 1
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ (Real.sqrt_pos.2 two_pos).ne', one_smul]
    rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply, hinv, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hmap := Measure.map_affine_withDensity (symmetricLebesgue m)
    (Matrix.GeneralLinearGroup.symmetricCongruence C) 0 (rieszTypeIPDF a 0 S)
  rw [show (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
        (0 : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) +
          Matrix.GeneralLinearGroup.symmetricCongruence C A) =
      ⇑(Matrix.GeneralLinearGroup.symmetricCongruence C) from funext fun _ ↦ zero_add _] at hmap
  rw [rieszTypeIMeasure_of_valid hS hvalid,
    TauCeti.Probability.nonsingularWishartMeasure_of_posDef hS (by linarith), hCfun, hmap]
  refine congrArg _ (funext fun B ↦ ?_)
  simp only [sub_zero, Matrix.GeneralLinearGroup.symmetricCongruence_symm,
    Matrix.GeneralLinearGroup.det_symmetricCongruence]
  by_cases hB : (B : Matrix (Fin m) (Fin m) ℝ).PosDef
  · have hB' : ((Matrix.GeneralLinearGroup.symmetricCongruence C⁻¹ B :
          selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
        Matrix (Fin m) (Fin m) ℝ).PosDef := by rw [hCinv B]; exact hB.smul (by norm_num)
    rw [rieszTypeIPDF_of_posDef a 0 S hB',
      TauCeti.Probability.nonsingularWishartPDF_of_posDef (2 * a) S hB,
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    refine congrArg ENNReal.ofReal ?_
    rw [hCinv B, Matrix.realGeneralizedPower_zero, Matrix.realGeneralizedPower_zero,
      Real.genMultivariateGamma_zero_weight, Real.betaMultivariateGamma_one_eq_multivariateGamma,
      Matrix.det_smul, Fintype.card_fin, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Real.mul_rpow (pow_nonneg (by norm_num) m) hB.det_pos.le]
    have habs : |((C : Matrix (Fin m) (Fin m) ℝ).det ^ (m + 1))⁻¹| =
        (2 : ℝ) ^ (-((m : ℝ) * ((m : ℝ) + 1) / 2)) := by
      have hd : (C : Matrix (Fin m) (Fin m) ℝ).det = √2 ^ m := hCdet
      rw [hd, abs_inv, abs_of_pos (by positivity), Real.sqrt_eq_rpow,
        ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)) m, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_natCast _ (m + 1), ← Real.rpow_mul two_pos.le, ← Real.rpow_neg two_pos.le]
      congr 1; push_cast; ring
    have hinvpow : (((2 : ℝ)⁻¹ ^ m) ^ (a - ((m : ℝ) + 1) / 2)) =
        (2 : ℝ) ^ (-(m : ℝ) * (a - ((m : ℝ) + 1) / 2)) := by
      rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) m, ← Real.rpow_neg_one (2 : ℝ),
        ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le]; congr 1; ring
    have h2combine : (2 : ℝ) ^ (-((m : ℝ) * ((m : ℝ) + 1) / 2)) *
        (2 : ℝ) ^ (-(m : ℝ) * (a - ((m : ℝ) + 1) / 2)) =
        ((2 : ℝ) ^ (2 * a * (m : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_neg two_pos.le]; congr 1; ring
    rw [habs, hinvpow, show 2 * a / 2 = a by ring,
      show (2 * a - (m : ℝ) - 1) / 2 = a - ((m : ℝ) + 1) / 2 by ring,
      show -((2 : ℝ)⁻¹ * (S⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ)).trace) =
        -(S⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ)).trace / 2 by ring, mul_one, mul_one]
    calc (2 : ℝ) ^ (-((m : ℝ) * ((m : ℝ) + 1) / 2)) *
            ((2 : ℝ) ^ (-(m : ℝ) * (a - ((m : ℝ) + 1) / 2)) *
              (B : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
              Real.exp (-(S⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ)).trace / 2) /
              (multivariateGamma m a * S.det ^ a))
        = ((2 : ℝ) ^ (-((m : ℝ) * ((m : ℝ) + 1) / 2)) *
            (2 : ℝ) ^ (-(m : ℝ) * (a - ((m : ℝ) + 1) / 2))) *
          ((B : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
            Real.exp (-(S⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ)).trace / 2) /
            (multivariateGamma m a * S.det ^ a)) := by ring
      _ = _ := by rw [h2combine]; ring
  · have hB' : ¬((Matrix.GeneralLinearGroup.symmetricCongruence C⁻¹ B :
          selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
        Matrix (Fin m) (Fin m) ℝ).PosDef := fun h ↦ by
      rw [hCinv B] at h
      have h2 := h.smul (by norm_num : (0 : ℝ) < 2)
      rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul] at h2
      exact hB h2
    rw [rieszTypeIPDF_of_not_posDef a 0 S hB',
      TauCeti.Probability.nonsingularWishartPDF_of_not_posDef (2 * a) S hB, mul_zero]

/-- **Exact Wishart bridge for Type II Riesz at zero weight**: pushing forward
`rieszTypeIIMeasure a 0 S` by `A ↦ (2 : ℝ) • A` yields
`TauCeti.Probability.nonsingularWishartMeasure (2 * a) S`. -/
theorem map_two_smul_rieszTypeIIMeasure_zero (hS : S.PosDef) (ha : ((m : ℝ) - 1) / 2 < a) :
    (rieszTypeIIMeasure a 0 S).map
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦ (2 : ℝ) • A) =
      TauCeti.Probability.nonsingularWishartMeasure (2 * a) S := by
  rw [← rieszTypeIMeasure_zero_eq_rieszTypeIIMeasure_zero]
  exact map_two_smul_rieszTypeIMeasure_zero hS ha

end WishartBridge

/-! ### Section 3: Real moment-generating functions -/

section RealMGF

variable {m : ℕ} {a : ℝ} {κ : Fin m → ℝ} {S : Matrix (Fin m) (Fin m) ℝ}
  {Θ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)} {t : ℝ}

/-- The congruence sandwich `Fᵀ * Θ * F` of a symmetric matrix `Θ` is Hermitian. -/
theorem isHermitian_transpose_mul_mul (F : Matrix (Fin m) (Fin m) ℝ)
    (Θ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    (Fᵀ * (Θ : Matrix (Fin m) (Fin m) ℝ) * F).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    show (Θ : Matrix (Fin m) (Fin m) ℝ)ᵀ = (Θ : Matrix (Fin m) (Fin m) ℝ) from
      (selfAdjoint.isHermitian_coe Θ).eq, Matrix.mul_assoc]

private theorem inv_sub_eq_inv_transpose_mul_pencil_mul_inv
    {F : Matrix (Fin m) (Fin m) ℝ} (hFdet : IsUnit F.det) (hF : F * Fᵀ = S)
    (Θ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    S⁻¹ - t • Θ = (F⁻¹)ᵀ * (1 - t • (Fᵀ * Θ * F)) * F⁻¹ := by
  have hSinv : S⁻¹ = (F⁻¹)ᵀ * F⁻¹ := by
    rw [← hF, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  rw [hSinv, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
  congr 1; congr 1; symm
  calc (F⁻¹)ᵀ * (Fᵀ * Θ * F) * F⁻¹
      = ((F⁻¹)ᵀ * Fᵀ) * Θ * (F * F⁻¹) := by simp only [Matrix.mul_assoc]
    _ = (F * F⁻¹)ᵀ * Θ * (F * F⁻¹) := by rw [Matrix.transpose_mul]
    _ = Θ := by rw [Matrix.mul_nonsing_inv F hFdet, Matrix.transpose_one, Matrix.one_mul,
        Matrix.mul_one]

private theorem posDef_inv_sub_iff_posDef_pencil
    {F : Matrix (Fin m) (Fin m) ℝ} (hFdet : IsUnit F.det) (hF : F * Fᵀ = S)
    (Θ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    (S⁻¹ - t • Θ).PosDef ↔ (1 - t • (Fᵀ * Θ * F)).PosDef := by
  rw [inv_sub_eq_inv_transpose_mul_pencil_mul_inv hFdet hF Θ t]
  have hFinv_unit : IsUnit (F⁻¹)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, Matrix.det_nonsing_inv]
    exact hFdet.ringInverse
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.IsUnit.posDef_star_right_conjugate_iff hFinv_unit (x := 1 - t • (Fᵀ * Θ * F))

private theorem inv_inv_sub_eq_conj_pencil_inv
    {F : Matrix (Fin m) (Fin m) ℝ} (hFdet : IsUnit F.det) (hF : F * Fᵀ = S)
    (Θ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    (S⁻¹ - t • Θ)⁻¹ = F * (1 - t • (Fᵀ * Θ * F))⁻¹ * Fᵀ := by
  rw [inv_sub_eq_inv_transpose_mul_pencil_mul_inv hFdet hF Θ t,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hFdet,
    ← Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv _ hFdet]
  simp only [Matrix.mul_assoc]

private theorem det_one_sub_smul_pencil_eq {F : Matrix (Fin m) (Fin m) ℝ} (hF : F * Fᵀ = S)
    (Θ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    (1 - t • (Fᵀ * Θ * F)).det = (1 - t • (Θ * S)).det := by
  have h := Matrix.det_one_sub_smul_transpose_mul_mul t Θ F (1 : Matrix (Fin m) (Fin m) ℝ)
  simpa only [Matrix.mul_one, Matrix.one_mul, hF] using h

private theorem riesz_mul_exp_tilt (a t : ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (Θ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ))
    {f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) → ℝ}
    {g : Matrix (Fin m) (Fin m) ℝ → ℝ} {c : ℝ}
    (hpos : ∀ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
      (A : Matrix (Fin m) (Fin m) ℝ).PosDef →
      f A = (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
        g (A : Matrix (Fin m) (Fin m) ℝ) *
        Real.exp (-(S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace) / c)
    (hzero : ∀ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
      ¬(A : Matrix (Fin m) (Fin m) ℝ).PosDef → f A = 0) :
    (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
        f A * Real.exp (t * ((Θ : Matrix (Fin m) (Fin m) ℝ) *
          (A : Matrix (Fin m) (Fin m) ℝ)).trace)) =
      Set.indicator {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
          (A : Matrix (Fin m) (Fin m) ℝ).PosDef}
        fun A ↦ c⁻¹ * ((A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
          g (A : Matrix (Fin m) (Fin m) ℝ) *
          Real.exp (-((S⁻¹ - t • (Θ : Matrix (Fin m) (Fin m) ℝ)) *
            (A : Matrix (Fin m) (Fin m) ℝ)).trace)) := by
  funext A
  by_cases hA : (A : Matrix (Fin m) (Fin m) ℝ).PosDef
  · have hsplit : -((S⁻¹ - t • (Θ : Matrix (Fin m) (Fin m) ℝ)) *
        (A : Matrix (Fin m) (Fin m) ℝ)).trace =
        -(S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace +
          t * ((Θ : Matrix (Fin m) (Fin m) ℝ) * (A : Matrix (Fin m) (Fin m) ℝ)).trace := by
      rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring
    rw [Set.indicator_of_mem (s := {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef}) hA, hpos A hA, hsplit, Real.exp_add]; ring
  · rw [Set.indicator_of_notMem (s := {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef}) hA, hzero A hA, zero_mul]

/-- Exponential integrability of `A ↦ trace (Θ * A)` under `rieszTypeIMeasure a κ S` whenever
`S⁻¹ - t • Θ` is positive definite. -/
theorem mem_integrableExpSet_trace_mul_rieszTypeIMeasure (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i)
    (ht : (S⁻¹ - t • (Θ : Matrix (Fin m) (Fin m) ℝ)).PosDef) :
    t ∈ integrableExpSet (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
        ((Θ : Matrix (Fin m) (Fin m) ℝ) * (A : Matrix (Fin m) (Fin m) ℝ)).trace)
      (rieszTypeIMeasure a κ S) := by
  rw [integrableExpSet, Set.mem_ofPred_eq, rieszTypeIMeasure_of_valid hS h,
    integrable_withDensity_iff_integrable_smul' (measurable_rieszTypeIPDF a κ S)
      (.of_forall fun A ↦ (rieszTypeIPDF_ne_top a κ S A).lt_top)]
  simp only [smul_eq_mul, toReal_rieszTypeIPDF hS h]
  rw [riesz_mul_exp_tilt a t S Θ (fun _ ↦ rieszTypeIPDFReal_of_posDef a κ S)
      (fun _ ↦ rieszTypeIPDFReal_of_not_posDef a κ S),
    integrable_indicator_iff (measurableSet_posDefMatrix m)]
  have hint := integrableOn_posDef_rieszTypeI_scale ht.inv h
  rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 ht.det_pos.ne')] at hint
  exact hint.const_mul _

/-- **Real moment-generating function of the Type I Riesz law** in scale-pencil form
`(1 - t • (Θ * S)).det ^ (-a) * (q_κ((S⁻¹ - t • Θ)⁻¹) / q_κ(S))`. -/
theorem mgf_trace_mul_rieszTypeIMeasure_inv_sub (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i)
    (ht : (S⁻¹ - t • (Θ : Matrix (Fin m) (Fin m) ℝ)).PosDef) :
    mgf (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
        ((Θ : Matrix (Fin m) (Fin m) ℝ) * (A : Matrix (Fin m) (Fin m) ℝ)).trace)
      (rieszTypeIMeasure a κ S) t =
      (1 - t • ((Θ : Matrix (Fin m) (Fin m) ℝ) * S)).det ^ (-a) *
        (Matrix.realGeneralizedPower κ (S⁻¹ - t • (Θ : Matrix (Fin m) (Fin m) ℝ))⁻¹ /
          Matrix.realGeneralizedPower κ S) := by
  have hpencil : (1 - t • ((Θ : Matrix (Fin m) (Fin m) ℝ) * S)).det =
      S.det * (S⁻¹ - t • (Θ : Matrix (Fin m) (Fin m) ℝ)).det := by
    rw [Matrix.det_mul_det_inv_sub (isUnit_iff_ne_zero.2 hS.det_pos.ne'), Matrix.smul_mul]
  rw [mgf, rieszTypeIMeasure_of_valid hS h,
    integral_withDensity_eq_integral_toReal_smul (measurable_rieszTypeIPDF a κ S)
      (.of_forall fun A ↦ (rieszTypeIPDF_ne_top a κ S A).lt_top)]
  simp only [smul_eq_mul, toReal_rieszTypeIPDF hS h]
  rw [riesz_mul_exp_tilt a t S Θ (fun _ ↦ rieszTypeIPDFReal_of_posDef a κ S)
      (fun _ ↦ rieszTypeIPDFReal_of_not_posDef a κ S),
    integral_indicator (measurableSet_posDefMatrix m), integral_const_mul]
  have hint := integral_posDef_rieszTypeI_scale_eq ht.inv h
  rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 ht.det_pos.ne')] at hint
  rw [hint, hpencil, Real.rpow_neg (mul_pos hS.det_pos ht.det_pos).le,
    Real.mul_rpow hS.det_pos.le ht.det_pos.le, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    Real.inv_rpow ht.det_pos.le]
  have hΓ : Real.genMultivariateGamma 1 a κ ≠ 0 :=
    (Real.genMultivariateGamma_pos fun i ↦ by linarith [h i]).ne'
  have hSd : S.det ^ a ≠ 0 := (Real.rpow_pos_of_pos hS.det_pos a).ne'
  have hqS : Matrix.realGeneralizedPower κ S ≠ 0 := (hS.realGeneralizedPower_pos κ).ne'
  have htd : (S⁻¹ - t • (Θ : Matrix (Fin m) (Fin m) ℝ)).det ^ a ≠ 0 :=
    (Real.rpow_pos_of_pos ht.det_pos a).ne'
  field_simp

/-- **Real moment-generating function of the Type I Riesz law** in lower-Cholesky sandwich form
`Lᵀ * Θ * L`, where `L = (TauCeti.cholesky ⟨⟨S, _⟩, hS⟩).1`. -/
theorem mgf_trace_mul_rieszTypeIMeasure (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i)
    (ht : let L := (cholesky ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.1 hS.1⟩, hS⟩).1
      (1 - t • (Lᵀ * (Θ : Matrix (Fin m) (Fin m) ℝ) * L)).PosDef) :
    let L := (cholesky ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.1 hS.1⟩, hS⟩).1
    mgf (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
        ((Θ : Matrix (Fin m) (Fin m) ℝ) * (A : Matrix (Fin m) (Fin m) ℝ)).trace)
      (rieszTypeIMeasure a κ S) t =
      (1 - t • (Lᵀ * (Θ : Matrix (Fin m) (Fin m) ℝ) * L)).det ^ (-a) *
        Matrix.realGeneralizedPower κ
          (1 - t • (Lᵀ * (Θ : Matrix (Fin m) (Fin m) ℝ) * L))⁻¹ := by
  let P : PosDefMatrix m := ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.1 hS.1⟩, hS⟩
  set L : Matrix (Fin m) (Fin m) ℝ := (cholesky P).1
  have hL_tri : L.IsLowerTriangular := (cholesky P).2.1
  have hL_mul : L * Lᵀ = S := cholesky_mul_transpose P
  have hL_det : IsUnit L.det := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ ((cholesky P).2.2 i).ne'
  have ht' : (S⁻¹ - t • (Θ : Matrix (Fin m) (Fin m) ℝ)).PosDef :=
    (posDef_inv_sub_iff_posDef_pencil hL_det hL_mul (Θ : Matrix (Fin m) (Fin m) ℝ) t).2 ht
  rw [mgf_trace_mul_rieszTypeIMeasure_inv_sub hS h ht',
    ← det_one_sub_smul_pencil_eq hL_mul (Θ : Matrix (Fin m) (Fin m) ℝ) t,
    inv_inv_sub_eq_conj_pencil_inv hL_det hL_mul (Θ : Matrix (Fin m) (Fin m) ℝ) t,
    Matrix.realGeneralizedPower_conj_of_isLowerTriangular κ hL_tri ht.inv, hL_mul,
    mul_div_cancel_left₀ _ (hS.realGeneralizedPower_pos κ).ne']

/-- Exponential integrability of `A ↦ trace (Θ * A)` under `rieszTypeIIMeasure a κ S` whenever
`S⁻¹ - t • Θ` is positive definite. -/
theorem mem_integrableExpSet_trace_mul_rieszTypeIIMeasure (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - κ i)
    (ht : (S⁻¹ - t • (Θ : Matrix (Fin m) (Fin m) ℝ)).PosDef) :
    t ∈ integrableExpSet (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
        ((Θ : Matrix (Fin m) (Fin m) ℝ) * (A : Matrix (Fin m) (Fin m) ℝ)).trace)
      (rieszTypeIIMeasure a κ S) := by
  rw [integrableExpSet, Set.mem_ofPred_eq, rieszTypeIIMeasure_of_valid hS h,
    integrable_withDensity_iff_integrable_smul' (measurable_rieszTypeIIPDF a κ S)
      (.of_forall fun A ↦ (rieszTypeIIPDF_ne_top a κ S A).lt_top)]
  simp only [smul_eq_mul, toReal_rieszTypeIIPDF hS h]
  rw [riesz_mul_exp_tilt a t S Θ (g := fun A ↦ Matrix.realGeneralizedPower κ A⁻¹)
      (fun _ ↦ rieszTypeIIPDFReal_of_posDef a κ S)
      (fun _ ↦ rieszTypeIIPDFReal_of_not_posDef a κ S),
    integrable_indicator_iff (measurableSet_posDefMatrix m)]
  have hint := integrableOn_posDef_rieszTypeII_scale ht.inv h
  rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 ht.det_pos.ne')] at hint
  exact hint.const_mul _

/-- **Real moment-generating function of the Type II Riesz law** in scale-pencil form
`(1 - t • (Θ * S)).det ^ (-a) * (q_κ(S⁻¹ - t • Θ) / q_κ(S⁻¹))`. -/
theorem mgf_trace_mul_rieszTypeIIMeasure_inv_sub (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - κ i)
    (ht : (S⁻¹ - t • (Θ : Matrix (Fin m) (Fin m) ℝ)).PosDef) :
    mgf (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
        ((Θ : Matrix (Fin m) (Fin m) ℝ) * (A : Matrix (Fin m) (Fin m) ℝ)).trace)
      (rieszTypeIIMeasure a κ S) t =
      (1 - t • ((Θ : Matrix (Fin m) (Fin m) ℝ) * S)).det ^ (-a) *
        (Matrix.realGeneralizedPower κ (S⁻¹ - t • (Θ : Matrix (Fin m) (Fin m) ℝ)) /
          Matrix.realGeneralizedPower κ S⁻¹) := by
  have hpencil : (1 - t • ((Θ : Matrix (Fin m) (Fin m) ℝ) * S)).det =
      S.det * (S⁻¹ - t • (Θ : Matrix (Fin m) (Fin m) ℝ)).det := by
    rw [Matrix.det_mul_det_inv_sub (isUnit_iff_ne_zero.2 hS.det_pos.ne'), Matrix.smul_mul]
  rw [mgf, rieszTypeIIMeasure_of_valid hS h,
    integral_withDensity_eq_integral_toReal_smul (measurable_rieszTypeIIPDF a κ S)
      (.of_forall fun A ↦ (rieszTypeIIPDF_ne_top a κ S A).lt_top)]
  simp only [smul_eq_mul, toReal_rieszTypeIIPDF hS h]
  rw [riesz_mul_exp_tilt a t S Θ (g := fun A ↦ Matrix.realGeneralizedPower κ A⁻¹)
      (fun _ ↦ rieszTypeIIPDFReal_of_posDef a κ S)
      (fun _ ↦ rieszTypeIIPDFReal_of_not_posDef a κ S),
    integral_indicator (measurableSet_posDefMatrix m), integral_const_mul]
  have hint := integral_posDef_rieszTypeII_scale_eq ht.inv h
  rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 ht.det_pos.ne')] at hint
  rw [hint, hpencil, Real.rpow_neg (mul_pos hS.det_pos ht.det_pos).le,
    Real.mul_rpow hS.det_pos.le ht.det_pos.le, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    Real.inv_rpow ht.det_pos.le]
  have hΓ : Real.negGenMultivariateGamma 1 a κ ≠ 0 := by
    rw [Real.negGenMultivariateGamma_eq_genMultivariateGamma_rev]
    exact (Real.genMultivariateGamma_pos fun j ↦ by
      have hj := h j.rev; rw [Fin.rev_rev] at hj; linarith).ne'
  have hSd : S.det ^ a ≠ 0 := (Real.rpow_pos_of_pos hS.det_pos a).ne'
  have hqS : Matrix.realGeneralizedPower κ S⁻¹ ≠ 0 := (hS.inv.realGeneralizedPower_pos κ).ne'
  have htd : (S⁻¹ - t • (Θ : Matrix (Fin m) (Fin m) ℝ)).det ^ a ≠ 0 :=
    (Real.rpow_pos_of_pos ht.det_pos a).ne'
  field_simp

/-- **Real moment-generating function of the Type II Riesz law** in upper-Cholesky sandwich form
`Uᵀ * Θ * U`, where `U = upperCholesky ⟨⟨S, _⟩, hS⟩`. -/
theorem mgf_trace_mul_rieszTypeIIMeasure (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - κ i)
    (ht : let U := upperCholesky ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.1 hS.1⟩, hS⟩
      (1 - t • (Uᵀ * (Θ : Matrix (Fin m) (Fin m) ℝ) * U)).PosDef) :
    let U := upperCholesky ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.1 hS.1⟩, hS⟩
    mgf (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
        ((Θ : Matrix (Fin m) (Fin m) ℝ) * (A : Matrix (Fin m) (Fin m) ℝ)).trace)
      (rieszTypeIIMeasure a κ S) t =
      (1 - t • (Uᵀ * (Θ : Matrix (Fin m) (Fin m) ℝ) * U)).det ^ (-a) *
        Matrix.realGeneralizedPower κ
          (1 - t • (Uᵀ * (Θ : Matrix (Fin m) (Fin m) ℝ) * U)) := by
  let P : PosDefMatrix m := ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.1 hS.1⟩, hS⟩
  set U : Matrix (Fin m) (Fin m) ℝ := upperCholesky P
  have hU_tri : U.IsUpperTriangular := isUpperTriangular_upperCholesky P
  have hU_mul : U * Uᵀ = S := upperCholesky_mul_transpose P
  have hU_det : IsUnit U.det := isUnit_iff_ne_zero.2 (det_upperCholesky_ne_zero P)
  have ht' : (S⁻¹ - t • (Θ : Matrix (Fin m) (Fin m) ℝ)).PosDef :=
    (posDef_inv_sub_iff_posDef_pencil hU_det hU_mul (Θ : Matrix (Fin m) (Fin m) ℝ) t).2 ht
  have hq : Matrix.realGeneralizedPower κ (S⁻¹ - t • (Θ : Matrix (Fin m) (Fin m) ℝ)) =
      Matrix.realGeneralizedPower κ S⁻¹ *
        Matrix.realGeneralizedPower κ (1 - t • (Uᵀ * (Θ : Matrix (Fin m) (Fin m) ℝ) * U)) := by
    have hinv_eq : (U * (1 - t • (Uᵀ * (Θ : Matrix (Fin m) (Fin m) ℝ) * U))⁻¹ * Uᵀ)⁻¹ =
        S⁻¹ - t • (Θ : Matrix (Fin m) (Fin m) ℝ) := by
      rw [← inv_inv_sub_eq_conj_pencil_inv hU_det hU_mul (Θ : Matrix (Fin m) (Fin m) ℝ) t,
        Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 ht'.det_pos.ne')]
    rw [← hinv_eq, Matrix.realGeneralizedPower_inv_conj_of_isUpperTriangular κ hU_tri hU_det ht.inv,
      hU_mul, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 ht.det_pos.ne')]
  rw [mgf_trace_mul_rieszTypeIIMeasure_inv_sub hS h ht',
    ← det_one_sub_smul_pencil_eq hU_mul (Θ : Matrix (Fin m) (Fin m) ℝ) t, hq,
    mul_div_cancel_left₀ _ (hS.inv.realGeneralizedPower_pos κ).ne']

end RealMGF

/-! ### Section 4: Complex characteristic functions via analytic continuation -/

section CharFun

variable {m : ℕ}

private theorem det_ne_zero_of_re_quad_pos {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : ∀ v : Fin m → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (M *ᵥ v)).re) : M.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := hM v hv0
  rw [hMv, dotProduct_zero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

private theorem re_quad_pos_leadingPrincipalSubmatrix {p : ℕ} (hp : p ≤ m)
    {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : ∀ v : Fin m → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (M *ᵥ v)).re) :
    ∀ x : Fin p → ℂ, x ≠ 0 →
      0 < (star x ⬝ᵥ (M.leadingPrincipalSubmatrix hp *ᵥ x)).re := by
  intro x hx
  let v : Fin m → ℂ := fun i ↦ if h : i.val < p then x ⟨i.val, h⟩ else 0
  have hv : v ≠ 0 := fun hv0 ↦ hx <| funext fun i ↦ by
    have hi := congrFun hv0 (Fin.castLE hp i); simpa [v, i.isLt] using hi
  have hquad : star v ⬝ᵥ (M *ᵥ v) = star x ⬝ᵥ (M.leadingPrincipalSubmatrix hp *ᵥ x) := by
    have hsum : ∀ f : Fin m → ℂ, (∀ i : Fin m, ¬i.val < p → f i = 0) →
        ∑ i : Fin m, f i = ∑ i : Fin p, f (Fin.castLE hp i) := fun f hf ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hp)))
        fun i _ hi ↦ hf i fun hlt ↦ hi (Finset.mem_image.2
          ⟨⟨i.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩),
        Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hp h]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [hsum _ fun i hi ↦ by simp [v, hi]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [v, Fin.val_castLE, i.isLt, ↓reduceDIte]; congr 1
    rw [hsum _ fun j hj ↦ by simp [hj]]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt, Matrix.leadingPrincipalSubmatrix_apply]
  rw [← hquad]; exact hM v hv

private theorem re_quad_pos_inv {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : ∀ v : Fin m → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (M *ᵥ v)).re) :
    ∀ w : Fin m → ℂ, w ≠ 0 → 0 < (star w ⬝ᵥ (M⁻¹ *ᵥ w)).re := by
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.2 (det_ne_zero_of_re_quad_pos hM)
  intro w hw
  set v : Fin m → ℂ := M⁻¹ *ᵥ w
  have hMv : M *ᵥ v = w := by
    dsimp only [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  have hv : v ≠ 0 := fun hv0 ↦ hw (by rw [← hMv, hv0, Matrix.mulVec_zero])
  have hconj : star w ⬝ᵥ v = star (star v ⬝ᵥ w) := by
    simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [show star w ⬝ᵥ (M⁻¹ *ᵥ w) = star w ⬝ᵥ v from rfl, hconj, Complex.star_def,
    Complex.conj_re, ← hMv]
  exact hM v hv

private theorem re_quad_pos_one_sub_smul_map {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsHermitian) {z : ℂ} (hz : (1 - z.re • B).PosDef) :
    ∀ v : Fin m → ℂ, v ≠ 0 →
      0 < (star v ⬝ᵥ ((1 - z • B.map Complex.ofReal) *ᵥ v)).re := by
  have hreal : ∀ v : Fin m → ℂ, (star v ⬝ᵥ (B.map Complex.ofReal *ᵥ v)).im = 0 := fun v ↦ by
    have hconj : star (star v ⬝ᵥ (B.map Complex.ofReal *ᵥ v)) =
        star v ⬝ᵥ (B.map Complex.ofReal *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
        Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : B j i = B i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB.eq i) j
      rw [hij]; ring
    have h2 := congrArg Complex.im hconj
    rw [Complex.star_def, Complex.conj_im] at h2; linarith
  intro v hv
  have hre : (star v ⬝ᵥ ((1 - z • B.map Complex.ofReal) *ᵥ v)).re =
      (star v ⬝ᵥ (((1 - z.re • B).map Complex.ofReal) *ᵥ v)).re := by
    have hmap : (1 - z.re • B).map Complex.ofReal = 1 - (z.re : ℂ) • B.map Complex.ofReal := by
      ext i j; simp [Matrix.one_apply, apply_ite]
    rw [hmap, Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub,
      Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, Complex.sub_re, Complex.sub_re, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, hreal v]; ring
  rw [hre]
  have hre_split : (star v ⬝ᵥ (((1 - z.re • B).map Complex.ofReal) *ᵥ v)).re =
      (fun i ↦ (v i).re) ⬝ᵥ ((1 - z.re • B) *ᵥ (fun i ↦ (v i).re)) +
        (fun i ↦ (v i).im) ⬝ᵥ ((1 - z.re • B) *ᵥ (fun i ↦ (v i).im)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Complex.re_sum,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Matrix.map_apply, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero,
      neg_mul, sub_neg_eq_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [hre_split]
  have hpos_of_ne : ∀ w : Fin m → ℝ, w ≠ 0 → 0 < w ⬝ᵥ ((1 - z.re • B) *ᵥ w) := fun w hw ↦ by
    simpa [star_trivial] using hz.dotProduct_mulVec_pos hw
  have hnonneg : ∀ w : Fin m → ℝ, 0 ≤ w ⬝ᵥ ((1 - z.re • B) *ᵥ w) := fun w ↦ by
    by_cases h0 : w = 0
    · simp [h0]
    · exact (hpos_of_ne w h0).le
  by_cases hr : (fun i ↦ (v i).re) = 0
  · have hi : (fun i ↦ (v i).im) ≠ 0 := fun hi0 ↦ hv <| funext fun i ↦
      Complex.ext (congrFun hr i) (congrFun hi0 i)
    linarith [hnonneg (fun i ↦ (v i).re), hpos_of_ne (fun i ↦ (v i).im) hi]
  · linarith [hpos_of_ne (fun i ↦ (v i).re) hr, hnonneg (fun i ↦ (v i).im)]

private theorem analyticOnNhd_det_of_entries {n : ℕ} {s : Set ℂ}
    {M : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ M z i j) s) :
    AnalyticOnNhd ℂ (fun z ↦ (M z).det) s := by
  have hfun : (fun z ↦ (M z).det) =
      fun z ↦ ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M z (σ i) i := by
    funext z; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  exact Finset.analyticOnNhd_fun_sum _ fun σ _ ↦
    analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_prod _ fun i _ ↦ hM (σ i) i)

private theorem analyticOnNhd_inv_entry_of_entries {n : ℕ} {s : Set ℂ}
    {M : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ M z i j) s)
    (hdet : ∀ z ∈ s, (M z).det ≠ 0) (i j : Fin n) :
    AnalyticOnNhd ℂ (fun z ↦ (M z)⁻¹ i j) s := by
  have hfun : (fun z ↦ (M z)⁻¹ i j) = fun z ↦ (M z).det⁻¹ * (M z).adjugate i j := by
    funext z; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hfun]
  refine ((analyticOnNhd_det_of_entries hM).inv hdet).mul ?_
  have hadj : (fun z ↦ (M z).adjugate i j) =
      fun z ↦ (Matrix.updateRow (M z) j (Pi.single i 1)).det := by
    funext z; exact Matrix.adjugate_apply (M z) i j
  rw [hadj]
  refine analyticOnNhd_det_of_entries fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr
    have : (fun z ↦ Matrix.updateRow (M z) r (Pi.single i (1 : ℂ)) r c) =
        fun _ ↦ (Pi.single i (1 : ℂ) : Fin n → ℂ) c := by funext z; simp
    rw [this]; exact analyticOnNhd_const
  · have : (fun z ↦ Matrix.updateRow (M z) j (Pi.single i (1 : ℂ)) r c) =
        fun z ↦ M z r c := by funext z; simp [hr]
    rw [this]; exact hM r c

private theorem analyticOnNhd_intGeneralizedPower_of_entries {s : Set ℂ}
    {M : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hM : ∀ i j : Fin m, AnalyticOnNhd ℂ (fun z ↦ M z i j) s)
    (hmin : ∀ z ∈ s, ∀ i : Fin m,
      (M z).leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt) ≠ 0)
    (κ : Fin m → ℤ) :
    AnalyticOnNhd ℂ (fun z ↦ Matrix.intGeneralizedPower κ (M z)) s := by
  have hfun : (fun z ↦ Matrix.intGeneralizedPower κ (M z)) =
      fun z ↦ ∏ i : Fin m, ((M z).leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) ^
        Matrix.weightDiff κ i := rfl
  rw [hfun]
  refine Finset.analyticOnNhd_fun_prod _ fun i _ ↦ ?_
  have hmi : AnalyticOnNhd ℂ
      (fun z ↦ (M z).leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) s :=
    analyticOnNhd_det_of_entries fun r c ↦ hM _ _
  have hmi_ne : ∀ z ∈ s, (M z).leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt) ≠ 0 :=
    fun z hz ↦ hmin z hz i
  cases Matrix.weightDiff κ i with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using
      (show AnalyticOnNhd ℂ (fun z ↦ ((M z).leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) ^ k) s
        from hmi.pow k)
  | negSucc k =>
    simpa only [zpow_negSucc] using
      (show AnalyticOnNhd ℂ
        (fun z ↦ (((M z).leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) ^ (k + 1))⁻¹) s from
        (hmi.pow (k + 1)).inv fun z hz ↦ pow_ne_zero _ (hmi_ne z hz))

private theorem isOpen_pencil_domain (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.IsHermitian) :
    IsOpen {t : ℝ | (1 - t • B).PosDef} := by
  simp_rw [hB.posDef_one_sub_smul_iff]
  simpa only [Set.ofPred_forall] using isOpen_iInter_of_finite fun j ↦
    isOpen_lt (by fun_prop : Continuous fun t : ℝ ↦ t * hB.eigenvalues j) continuous_const

private theorem convex_pencil_domain (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.IsHermitian) :
    Convex ℝ {t : ℝ | (1 - t • B).PosDef} := by
  simp_rw [hB.posDef_one_sub_smul_iff]
  refine convex_iff_forall_pos.2 fun x hx y hy c d hc hd hcd ↦ ?_
  simp only [Set.mem_ofPred_eq, smul_eq_mul] at hx hy ⊢
  exact fun j ↦ by nlinarith [hx j, hy j]

private theorem exp_neg_a_sum_log_eq_rpow (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.IsHermitian)
    (a : ℝ) {t : ℝ} (ht : (1 - t • B).PosDef) :
    cexp (-(a : ℂ) * ∑ j, Complex.log (1 - (t : ℂ) * (hB.eigenvalues j : ℂ))) =
      (((1 - t • B).det ^ (-a) : ℝ) : ℂ) := by
  have hlt : ∀ j, 0 < 1 - t * hB.eigenvalues j := fun j ↦
    sub_pos.mpr ((hB.posDef_one_sub_smul_iff t).1 ht j)
  have hdet := hB.det_one_sub_smul t
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet
  rw [hdet, ← Real.finsetProd_rpow _ _ (fun j _ ↦ (hlt j).le), Complex.ofReal_prod,
    Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_cpow (hlt j).le, Complex.cpow_def_of_ne_zero (mod_cast (hlt j).ne')]
  push_cast; congr 1; ring

private theorem analyticOnNhd_exp_neg_a_sum_log (B : Matrix (Fin m) (Fin m) ℝ)
    (hB : B.IsHermitian) (a : ℝ) :
    AnalyticOnNhd ℂ
      (fun z : ℂ ↦ cexp (-(a : ℂ) * ∑ j, Complex.log (1 - z * (hB.eigenvalues j : ℂ))))
      {z : ℂ | z.re ∈ {t : ℝ | (1 - t • B).PosDef}} := by
  refine .cexp (analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_sum _ fun j _ ↦
    AnalyticOnNhd.clog (by fun_prop) fun z hz ↦ Complex.mem_slitPlane_iff.2 (.inl ?_)))
  have hj := (hB.posDef_one_sub_smul_iff z.re).1 hz j
  simpa using sub_pos.mpr hj

private theorem complex_ofReal_intGeneralizedPower {A : Matrix (Fin m) (Fin m) ℝ}
    (κ : Fin m → ℤ) :
    Matrix.intGeneralizedPower κ (A.map Complex.ofReal) =
      ((Matrix.intGeneralizedPower κ A : ℝ) : ℂ) := by
  rw [Matrix.intGeneralizedPower_def, Matrix.intGeneralizedPower_def, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmap : (A.map Complex.ofReal).leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt) =
      ((A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt) : ℝ) : ℂ) :=
    Matrix.leadingPrincipalMinor_map Complex.ofRealHom A (Nat.succ_le_of_lt i.isLt)
  rw [hmap, Complex.ofReal_zpow]

private theorem map_ofReal_mul (A B : Matrix (Fin m) (Fin m) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private theorem map_ofReal_inv {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.det ≠ 0) :
    (A.map Complex.ofReal)⁻¹ = (A⁻¹).map Complex.ofReal := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← map_ofReal_mul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hA)]
  ext i j; simp [Matrix.one_apply, apply_ite]

/-- **Exact complex characteristic function of the Type I Riesz law** for integer weights
`κ : Fin m → ℤ`, in lower-Cholesky sandwich coordinates `B = Lᵀ * Θ * L`. -/
theorem charFun_rieszTypeIMeasure_int {a : ℝ} {κ : Fin m → ℤ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + (κ i : ℝ))
    (Θ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    let L := (cholesky ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.1 hS.1⟩, hS⟩).1
    let B := Lᵀ * (Θ : Matrix (Fin m) (Fin m) ℝ) * L
    charFun (rieszTypeIMeasure a (fun i ↦ (κ i : ℝ)) S) Θ =
      cexp (-(a : ℂ) * ∑ j,
          Complex.log (1 - Complex.I *
            ((isHermitian_transpose_mul_mul L Θ).eigenvalues j : ℂ))) *
        Matrix.intGeneralizedPower κ (1 - Complex.I • B.map Complex.ofReal)⁻¹ := by
  let P : PosDefMatrix m := ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.1 hS.1⟩, hS⟩
  set L : Matrix (Fin m) (Fin m) ℝ := (cholesky P).1
  set B : Matrix (Fin m) (Fin m) ℝ := Lᵀ * (Θ : Matrix (Fin m) (Fin m) ℝ) * L
  have hB : B.IsHermitian := isHermitian_transpose_mul_mul L Θ
  have hL_mul : L * Lᵀ = S := cholesky_mul_transpose P
  have hL_det : IsUnit L.det := by
    rw [Matrix.det_of_isLowerTriangular L (cholesky P).2.1, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ ((cholesky P).2.2 i).ne'
  set s : Set ℝ := {t : ℝ | (1 - t • B).PosDef}
  let M : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ 1 - z • B.map Complex.ofReal
  have hM_ent : ∀ i j : Fin m, AnalyticOnNhd ℂ (fun z ↦ M z i j) {z : ℂ | z.re ∈ s} :=
    fun i j ↦ by
      simp only [M, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact analyticOnNhd_const.sub (analyticOnNhd_id.mul analyticOnNhd_const)
  have hM_quad : ∀ z ∈ {z : ℂ | z.re ∈ s},
      ∀ v : Fin m → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (M z *ᵥ v)).re :=
    fun z hz ↦ re_quad_pos_one_sub_smul_map hB hz
  have hMinv_ent : ∀ i j : Fin m, AnalyticOnNhd ℂ (fun z ↦ (M z)⁻¹ i j) {z : ℂ | z.re ∈ s} :=
    fun i j ↦ analyticOnNhd_inv_entry_of_entries hM_ent
      (fun z hz ↦ det_ne_zero_of_re_quad_pos (hM_quad z hz)) i j
  have hMinv_min : ∀ z ∈ {z : ℂ | z.re ∈ s}, ∀ i : Fin m,
      ((M z)⁻¹).leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt) ≠ 0 := fun z hz i ↦
    det_ne_zero_of_re_quad_pos (re_quad_pos_leadingPrincipalSubmatrix (Nat.succ_le_of_lt i.isLt)
      (re_quad_pos_inv (hM_quad z hz)))
  have hg_an : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ cexp (-(a : ℂ) * ∑ j, Complex.log (1 - z * (hB.eigenvalues j : ℂ))) *
        Matrix.intGeneralizedPower κ (M z)⁻¹) {z : ℂ | z.re ∈ s} :=
    (analyticOnNhd_exp_neg_a_sum_log B hB a).mul
      (analyticOnNhd_intGeneralizedPower_of_entries hMinv_ent hMinv_min κ)
  have hsub : s ⊆ integrableExpSet
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
        ((Θ : Matrix (Fin m) (Fin m) ℝ) * (A : Matrix (Fin m) (Fin m) ℝ)).trace)
      (rieszTypeIMeasure a (fun i ↦ (κ i : ℝ)) S) := fun t ht ↦
    mem_integrableExpSet_trace_mul_rieszTypeIMeasure hS h
      ((posDef_inv_sub_iff_posDef_pencil hL_det hL_mul (Θ : Matrix (Fin m) (Fin m) ℝ) t).2 ht)
  have hagree : ∀ t ∈ s,
      cexp (-(a : ℂ) * ∑ j, Complex.log (1 - (t : ℂ) * (hB.eigenvalues j : ℂ))) *
          Matrix.intGeneralizedPower κ (M (t : ℂ))⁻¹ =
        (mgf (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
            ((Θ : Matrix (Fin m) (Fin m) ℝ) * (A : Matrix (Fin m) (Fin m) ℝ)).trace)
          (rieszTypeIMeasure a (fun i ↦ (κ i : ℝ)) S) t : ℂ) := fun t ht ↦ by
    have hMt : M (t : ℂ) = (1 - t • B).map Complex.ofReal := by
      ext i j; simp [M, Matrix.one_apply, apply_ite]
    rw [mgf_trace_mul_rieszTypeIMeasure hS h ht, Matrix.realGeneralizedPower_intCast,
      Complex.ofReal_mul, exp_neg_a_sum_log_eq_rpow B hB a ht, hMt,
      map_ofReal_inv ht.det_pos.ne', complex_ofReal_intGeneralizedPower]
  have hI_mem : Complex.I ∈ {z : ℂ | z.re ∈ s} := by
    change (1 - (0 : ℝ) • B).PosDef; simp [Matrix.PosDef.one]
  rw [selfAdjoint.charFun_eq_complexMGF_trace_mul]
  exact TauCeti.eqOn_complexMGF_of_eqOn_mgf (isOpen_pencil_domain B hB)
    (convex_pencil_domain B hB) hsub hg_an hagree hI_mem

/-- **Exact complex characteristic function of the Type II Riesz law** for integer weights
`κ : Fin m → ℤ`, in upper-Cholesky sandwich coordinates `B = Uᵀ * Θ * U`. -/
theorem charFun_rieszTypeIIMeasure_int {a : ℝ} {κ : Fin m → ℤ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - (κ i : ℝ))
    (Θ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    let U := upperCholesky ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.1 hS.1⟩, hS⟩
    let B := Uᵀ * (Θ : Matrix (Fin m) (Fin m) ℝ) * U
    charFun (rieszTypeIIMeasure a (fun i ↦ (κ i : ℝ)) S) Θ =
      cexp (-(a : ℂ) * ∑ j,
          Complex.log (1 - Complex.I *
            ((isHermitian_transpose_mul_mul U Θ).eigenvalues j : ℂ))) *
        Matrix.intGeneralizedPower κ (1 - Complex.I • B.map Complex.ofReal) := by
  let P : PosDefMatrix m := ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.1 hS.1⟩, hS⟩
  set U : Matrix (Fin m) (Fin m) ℝ := upperCholesky P
  set B : Matrix (Fin m) (Fin m) ℝ := Uᵀ * (Θ : Matrix (Fin m) (Fin m) ℝ) * U
  have hB : B.IsHermitian := isHermitian_transpose_mul_mul U Θ
  have hU_mul : U * Uᵀ = S := upperCholesky_mul_transpose P
  have hU_det : IsUnit U.det := isUnit_iff_ne_zero.2 (det_upperCholesky_ne_zero P)
  set s : Set ℝ := {t : ℝ | (1 - t • B).PosDef}
  let M : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ 1 - z • B.map Complex.ofReal
  have hM_ent : ∀ i j : Fin m, AnalyticOnNhd ℂ (fun z ↦ M z i j) {z : ℂ | z.re ∈ s} :=
    fun i j ↦ by
      simp only [M, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact analyticOnNhd_const.sub (analyticOnNhd_id.mul analyticOnNhd_const)
  have hM_quad : ∀ z ∈ {z : ℂ | z.re ∈ s},
      ∀ v : Fin m → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (M z *ᵥ v)).re :=
    fun z hz ↦ re_quad_pos_one_sub_smul_map hB hz
  have hM_min : ∀ z ∈ {z : ℂ | z.re ∈ s}, ∀ i : Fin m,
      (M z).leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt) ≠ 0 := fun z hz i ↦
    det_ne_zero_of_re_quad_pos (re_quad_pos_leadingPrincipalSubmatrix (Nat.succ_le_of_lt i.isLt)
      (hM_quad z hz))
  have hg_an : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ cexp (-(a : ℂ) * ∑ j, Complex.log (1 - z * (hB.eigenvalues j : ℂ))) *
        Matrix.intGeneralizedPower κ (M z)) {z : ℂ | z.re ∈ s} :=
    (analyticOnNhd_exp_neg_a_sum_log B hB a).mul
      (analyticOnNhd_intGeneralizedPower_of_entries hM_ent hM_min κ)
  have hsub : s ⊆ integrableExpSet
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
        ((Θ : Matrix (Fin m) (Fin m) ℝ) * (A : Matrix (Fin m) (Fin m) ℝ)).trace)
      (rieszTypeIIMeasure a (fun i ↦ (κ i : ℝ)) S) := fun t ht ↦
    mem_integrableExpSet_trace_mul_rieszTypeIIMeasure hS h
      ((posDef_inv_sub_iff_posDef_pencil hU_det hU_mul (Θ : Matrix (Fin m) (Fin m) ℝ) t).2 ht)
  have hagree : ∀ t ∈ s,
      cexp (-(a : ℂ) * ∑ j, Complex.log (1 - (t : ℂ) * (hB.eigenvalues j : ℂ))) *
          Matrix.intGeneralizedPower κ (M (t : ℂ)) =
        (mgf (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
            ((Θ : Matrix (Fin m) (Fin m) ℝ) * (A : Matrix (Fin m) (Fin m) ℝ)).trace)
          (rieszTypeIIMeasure a (fun i ↦ (κ i : ℝ)) S) t : ℂ) := fun t ht ↦ by
    have hMt : M (t : ℂ) = (1 - t • B).map Complex.ofReal := by
      ext i j; simp [M, Matrix.one_apply, apply_ite]
    rw [mgf_trace_mul_rieszTypeIIMeasure hS h ht, Matrix.realGeneralizedPower_intCast,
      Complex.ofReal_mul, exp_neg_a_sum_log_eq_rpow B hB a ht, hMt,
      complex_ofReal_intGeneralizedPower]
  have hI_mem : Complex.I ∈ {z : ℂ | z.re ∈ s} := by
    change (1 - (0 : ℝ) • B).PosDef; simp [Matrix.PosDef.one]
  rw [selfAdjoint.charFun_eq_complexMGF_trace_mul]
  exact TauCeti.eqOn_complexMGF_of_eqOn_mgf (isOpen_pencil_domain B hB)
    (convex_pencil_domain B hB) hsub hg_an hagree hI_mem

/-- For an integer shape parameter `n : ℤ`, the Type I Riesz characteristic function collapses
cleanly to a single `Matrix.intGeneralizedPower` with shifted weight `fun i ↦ κ i + n`. -/
theorem charFun_rieszTypeIMeasure_int_of_int_shape {n : ℤ} {κ : Fin m → ℤ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < (n : ℝ) + (κ i : ℝ))
    (Θ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    let L := (cholesky ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.1 hS.1⟩, hS⟩).1
    let B := Lᵀ * (Θ : Matrix (Fin m) (Fin m) ℝ) * L
    charFun (rieszTypeIMeasure (n : ℝ) (fun i ↦ (κ i : ℝ)) S) Θ =
      Matrix.intGeneralizedPower (fun i ↦ κ i + n) (1 - Complex.I • B.map Complex.ofReal)⁻¹ := by
  intro L B
  have hB : B.IsHermitian := isHermitian_transpose_mul_mul L Θ
  have hM_det : (1 - Complex.I • B.map Complex.ofReal).det ≠ 0 :=
    det_ne_zero_of_re_quad_pos (re_quad_pos_one_sub_smul_map hB
      (by simp [Matrix.PosDef.one] : (1 - Complex.I.re • B).PosDef))
  have hMinv_det : ((1 - Complex.I • B.map Complex.ofReal)⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hM_det
  have hdet_prod : (1 - Complex.I • B.map Complex.ofReal).det =
      ∏ j : Fin m, (1 - Complex.I * (hB.eigenvalues j : ℂ)) := by
    let Uc : Matrix (Fin m) (Fin m) ℂ :=
      (hB.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal
    have hU : B.map Complex.ofReal =
        Uc * Matrix.diagonal (fun j ↦ (hB.eigenvalues j : ℂ)) * Ucᵀ := by
      have hspec := hB.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      calc B.map Complex.ofReal
          = ((hB.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
              Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) *
              star (hB.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)).map Complex.ofReal :=
            congrArg (Matrix.map · Complex.ofReal) hspec
        _ = Uc * (Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues)).map Complex.ofReal *
              (star (hB.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)).map Complex.ofReal := by
            rw [map_ofReal_mul, map_ofReal_mul]
        _ = Uc * Matrix.diagonal (fun j ↦ (hB.eigenvalues j : ℂ)) * Ucᵀ := by
            congr 1
            · congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
    have hUorth : Uc * Ucᵀ = 1 := by
      have h1 : (hB.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
          (hB.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 := by
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.mul_star_self_of_mem hB.eigenvectorUnitary.2
      have h2 := congrArg (Matrix.map · Complex.ofReal) h1
      rw [map_ofReal_mul] at h2
      calc Uc * Ucᵀ
          = (hB.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal *
              ((hB.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ).map Complex.ofReal := rfl
        _ = (1 : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal := h2
        _ = 1 := by ext i j; simp [Matrix.one_apply, apply_ite]
    have hfac : 1 - Complex.I • B.map Complex.ofReal =
        Uc * Matrix.diagonal (fun j ↦ 1 - Complex.I * (hB.eigenvalues j : ℂ)) * Ucᵀ := by
      rw [hU]
      have hdiag : Matrix.diagonal (fun j : Fin m ↦ 1 - Complex.I * (hB.eigenvalues j : ℂ)) =
          1 - Complex.I • Matrix.diagonal (fun j : Fin m ↦ (hB.eigenvalues j : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUorth, Matrix.mul_smul,
        Matrix.smul_mul]
    rw [hfac, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUorth,
      Matrix.det_one, one_mul, Matrix.det_diagonal]
  have hexp_eq : cexp (-((n : ℝ) : ℂ) * ∑ j,
      Complex.log (1 - Complex.I * (hB.eigenvalues j : ℂ))) =
      ((1 - Complex.I • B.map Complex.ofReal)⁻¹).det ^ n := by
    rw [Complex.ofReal_intCast, Finset.mul_sum, Complex.exp_sum, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', inv_zpow, ← zpow_neg, hdet_prod, ← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hne : (1 - Complex.I * (hB.eigenvalues j : ℂ)) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre
    rw [show -(n : ℂ) * Complex.log (1 - Complex.I * (hB.eigenvalues j : ℂ)) =
        ((-n : ℤ) : ℂ) * Complex.log (1 - Complex.I * (hB.eigenvalues j : ℂ)) by push_cast; ring,
      Complex.exp_int_mul, Complex.exp_log hne]
  rw [charFun_rieszTypeIMeasure_int hS h Θ, hexp_eq,
    Matrix.intGeneralizedPower_add_const κ n hMinv_det]

end CharFun

/-! ### Section 5: Concrete `Fin 1` and `Fin 2` witnesses -/

section Witnesses

/-- In dimension `m = 1`, for positive-definite scale `S` and argument `A`, the Type I Riesz
density specializes to the scalar Gamma density with shape `a + κ 0` and scale `S 0 0`. -/
theorem rieszTypeIPDFReal_fin_one_of_posDef (a : ℝ) (κ : Fin 1 → ℝ)
    {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : S.PosDef)
    {A : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ)}
    (hA : (A : Matrix (Fin 1) (Fin 1) ℝ).PosDef) :
    rieszTypeIPDFReal a κ S A =
      ((A : Matrix (Fin 1) (Fin 1) ℝ) 0 0) ^ (a + κ 0 - 1) *
          Real.exp (-((S 0 0)⁻¹ * (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0)) /
        (Real.Gamma (a + κ 0) * (S 0 0) ^ (a + κ 0)) := by
  have hA0 : 0 < (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
    have h := hA.det_pos; rwa [Matrix.det_fin_one] at h
  have hS0 : 0 < S 0 0 := by
    have h := hS.det_pos; rwa [Matrix.det_fin_one] at h
  have hS_inv : S⁻¹ 0 0 = (S 0 0)⁻¹ := by
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_one, Matrix.det_fin_one,
      Ring.inverse_eq_inv', Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rw [rieszTypeIPDFReal_of_posDef a κ S hA, Matrix.det_fin_one, Matrix.det_fin_one,
    Matrix.realGeneralizedPower_fin_one, Matrix.realGeneralizedPower_fin_one,
    Real.genMultivariateGamma_def, Fin.prod_univ_one, Matrix.trace_fin_one, Matrix.mul_apply,
    Fin.sum_univ_one, hS_inv]
  simp only [Nat.cast_one, Fin.val_zero, Nat.cast_zero, zero_mul, zero_div, sub_zero, sub_self,
    Real.rpow_zero, one_mul]
  rw [← Real.rpow_add hA0, show a - (1 + 1) / 2 + κ 0 = a + κ 0 - 1 by ring, mul_assoc,
    ← Real.rpow_add hS0]

/-- Concrete nontrivial `Fin 2` witness for the Type I Riesz probability measure at
`a = 2`, `κ = ![1, 0]`, `S = 1`, verifying normalization and strictly positive density at `1`. -/
theorem rieszTypeI_finTwo_witness :
    let a : ℝ := 2
    let κ : Fin 2 → ℝ := ![1, 0]
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let I₂ : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨1, Matrix.isHermitian_iff_isSelfAdjoint.1 Matrix.PosDef.one.1⟩
    IsProbabilityMeasure (rieszTypeIMeasure a κ S) ∧ 0 < rieszTypeIPDFReal a κ S I₂ := by
  intro a κ S I₂
  have hS : S.PosDef := Matrix.PosDef.one
  have h : ∀ i : Fin 2, ((i : ℕ) : ℝ) / 2 < a + κ i := fun i ↦ by
    fin_cases i <;> simp [a, κ] <;> norm_num
  exact ⟨isProbabilityMeasure_rieszTypeIMeasure hS h,
    (rieszTypeIPDFReal_pos_iff hS h).2 Matrix.PosDef.one⟩

/-- Concrete nontrivial `Fin 2` witness for the Type II Riesz probability measure at
`a = 2`, `κ = ![1, 0]`, `S = 1`, verifying normalization and strictly positive density at `1`. -/
theorem rieszTypeII_finTwo_witness :
    let a : ℝ := 2
    let κ : Fin 2 → ℝ := ![1, 0]
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let I₂ : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨1, Matrix.isHermitian_iff_isSelfAdjoint.1 Matrix.PosDef.one.1⟩
    IsProbabilityMeasure (rieszTypeIIMeasure a κ S) ∧ 0 < rieszTypeIIPDFReal a κ S I₂ := by
  intro a κ S I₂
  have hS : S.PosDef := Matrix.PosDef.one
  have h : ∀ i : Fin 2, ((i.rev : ℕ) : ℝ) / 2 < a - κ i := fun i ↦ by
    fin_cases i <;> simp [a, κ]; norm_num
  exact ⟨isProbabilityMeasure_rieszTypeIIMeasure hS h,
    (rieszTypeIIPDFReal_pos_iff hS h).2 Matrix.PosDef.one⟩

/-- Concrete negative witness: at the non-positive-definite scale `0 : Matrix (Fin 2) (Fin 2) ℝ`,
both Riesz measures vanish, and both densities vanish at the non-positive-definite argument `0`. -/
theorem rieszTypeIMeasure_not_posDef_witness :
    let κ : Fin 2 → ℝ := ![1, 0]
    rieszTypeIMeasure 2 κ (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      rieszTypeIIMeasure 2 κ (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      rieszTypeIPDFReal 2 κ (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 = 0 ∧
      rieszTypeIIPDFReal 2 κ (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 = 0 := by
  intro κ
  have h0 : ¬(0 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := fun h ↦ by
    have := h.det_pos; simp at this
  exact ⟨rieszTypeIMeasure_of_not_posDef 2 κ h0, rieszTypeIIMeasure_of_not_posDef 2 κ h0,
    rieszTypeIPDFReal_of_not_posDef 2 κ 1 h0, rieszTypeIIPDFReal_of_not_posDef 2 κ 1 h0⟩

end Witnesses

end ProbabilityTheory

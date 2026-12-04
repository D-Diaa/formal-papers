/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.GueHeatSemigroup
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.MeasurableSpace

import PaperLib.Probability.RandomMatrixUniversality.HCIZ
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Frobenius Geometry, Coordinate Lebesgue Measure, and Gaussian Integrals on Hermitian Matrices

Frobenius normed and inner-product structures, coordinate Lebesgue measure, Gaussian integration,
unitary conjugation invariance, and almost-sure simple spectrum on
`selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)`.

The Frobenius norm and inner product on `selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)` are
registered as scoped instances in `HermitianMatrix.Frobenius` (`open scoped
HermitianMatrix.Frobenius`), matching `Matrix.Norms.Frobenius` in
`TauCeti.Analysis.Matrix.Frobenius`.

## Main declarations

* `HermitianMatrix.hermitianMatrixNormedAddCommGroup`,
  `HermitianMatrix.hermitianMatrixInnerProductSpace`: scoped Frobenius normed and real
  inner-product space structures (`HermitianMatrix.Frobenius`).
* `selfAdjoint.hermitian_coe_inner`, `selfAdjoint.hermitian_inner_eq_trace_mul_re`,
  `selfAdjoint.hermitian_trace_mul_eq_ofReal_inner`: inner-product and trace-pairing identities.
* `HermitianMatrix.hermitianCoordinates`, `HermitianMatrix.hermitianCoordinatesMeasurableEquiv`,
  `HermitianMatrix.hermitianBasis`, `HermitianMatrix.hermitianLebesgue`,
  `HermitianMatrix.volume_hermitianMatrix_eq_smul_hermitianLebesgue`: coordinate equivalence,
  Lebesgue measure, Frobenius volume factor `2 ^ (N * (N - 1) / 2)`, and `N = 0, 1` cases.
* `HermitianMatrix.integral_exp_hermitianLebesgue`,
  `HermitianMatrix.integral_entry_mul_exp_hermitianLebesgue`: Gaussian normalization and
  propagator on Hermitian matrices.
* `HermitianMatrix.hermitianConjLinearIsometry`, `HermitianMatrix.measurePreserving_hermitianConj`,
  `HermitianMatrix.hermitianDiag`, `HermitianMatrix.ae_charpoly_discr_ne_zero_hermitianLebesgue`,
  `HermitianMatrix.ae_injective_eigenvalues₀_hermitianLebesgue`: unitary conjugation invariance
  and almost-sure distinct eigenvalues under `hermitianLebesgue`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Matrix Module ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal Matrix RealInnerProductSpace Topology

/-! ### Section 1: Frobenius norm and inner-product space on Hermitian matrices -/

namespace HermitianMatrix

private lemma isHermitian_coe {N : ℕ}
    (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    (A : Matrix (Fin N) (Fin N) ℂ).IsHermitian :=
  A.2

section Instances

variable {N : ℕ}

/-- The complex Hermitian subspace carries the Frobenius norm induced from ambient matrices, with
its uniformity aligned definitionally to the subtype uniformity. -/
@[expose, instance_reducible]
def hermitianMatrixNormedAddCommGroup :
    NormedAddCommGroup (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :=
  open scoped Matrix.Norms.Frobenius in
  let base : NormedAddCommGroup (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :=
    Submodule.normedAddCommGroup _
  { base with toMetricSpace := base.toMetricSpace.replaceUniformity rfl }

namespace Frobenius
attribute [scoped instance] HermitianMatrix.hermitianMatrixNormedAddCommGroup
end Frobenius

open scoped HermitianMatrix.Frobenius

/-- The complex Hermitian subspace carries the real Frobenius inner product
`⟪A, B⟫ = Tr(A * B).re`. -/
@[expose, instance_reducible]
def hermitianMatrixInnerProductSpace :
    InnerProductSpace ℝ (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :=
  { __ :=
      (inferInstance : Module ℝ (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)))
    norm_smul_le r A := by
      let _ : NormedAddCommGroup (Matrix (Fin N) (Fin N) ℂ) :=
        Matrix.frobeniusNormedAddCommGroup
      let _ : NormedSpace ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.frobeniusNormedSpace
      exact norm_smul_le r (A : Matrix (Fin N) (Fin N) ℂ)
    inner A B :=
      ∑ i, ∑ j, ⟪(A : Matrix (Fin N) (Fin N) ℂ) i j, (B : Matrix (Fin N) (Fin N) ℂ) i j⟫
    norm_sq_eq_re_inner A := by
      let _ : NormedAddCommGroup (Matrix (Fin N) (Fin N) ℂ) :=
        Matrix.frobeniusNormedAddCommGroup
      let _ : InnerProductSpace ℝ (Matrix (Fin N) (Fin N) ℂ) :=
        Matrix.frobeniusInnerProductSpace
      rw [← Matrix.frobenius_inner_def (𝕜 := ℝ)]
      exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ)
        (A : Matrix (Fin N) (Fin N) ℂ)
    conj_inner_symm A B := by
      let _ : NormedAddCommGroup (Matrix (Fin N) (Fin N) ℂ) :=
        Matrix.frobeniusNormedAddCommGroup
      let _ : InnerProductSpace ℝ (Matrix (Fin N) (Fin N) ℂ) :=
        Matrix.frobeniusInnerProductSpace
      rw [← Matrix.frobenius_inner_def (𝕜 := ℝ), ← Matrix.frobenius_inner_def (𝕜 := ℝ)]
      exact InnerProductSpace.conj_inner_symm (𝕜 := ℝ)
        (A : Matrix (Fin N) (Fin N) ℂ) ↑B
    add_left A B C := by
      let _ : NormedAddCommGroup (Matrix (Fin N) (Fin N) ℂ) :=
        Matrix.frobeniusNormedAddCommGroup
      let _ : InnerProductSpace ℝ (Matrix (Fin N) (Fin N) ℂ) :=
        Matrix.frobeniusInnerProductSpace
      rw [← Matrix.frobenius_inner_def (𝕜 := ℝ), ← Matrix.frobenius_inner_def (𝕜 := ℝ),
        ← Matrix.frobenius_inner_def (𝕜 := ℝ), Submodule.coe_add]
      exact InnerProductSpace.add_left (𝕜 := ℝ)
        (A : Matrix (Fin N) (Fin N) ℂ) ↑B ↑C
    smul_left A B r := by
      let _ : NormedAddCommGroup (Matrix (Fin N) (Fin N) ℂ) :=
        Matrix.frobeniusNormedAddCommGroup
      let _ : InnerProductSpace ℝ (Matrix (Fin N) (Fin N) ℂ) :=
        Matrix.frobeniusInnerProductSpace
      rw [SetLike.val_smul, ← Matrix.frobenius_inner_def (𝕜 := ℝ),
        ← Matrix.frobenius_inner_def (𝕜 := ℝ)]
      exact Matrix.frobenius_inner_smul_left r
        (A : Matrix (Fin N) (Fin N) ℂ) ↑B }

namespace Frobenius
attribute [scoped instance] HermitianMatrix.hermitianMatrixInnerProductSpace

/-- Uniform additive group structure induced by the Frobenius norm on Hermitian matrices. -/
scoped instance hermitianMatrixIsUniformAddGroup :
    IsUniformAddGroup (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :=
  SeminormedAddCommGroup.to_isUniformAddGroup

/-- Second-countability of complex Hermitian matrices under the Frobenius topology. -/
scoped instance hermitianMatrixSecondCountableTopology :
    SecondCountableTopology (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :=
  secondCountable_of_proper

/-- Completeness of complex Hermitian matrices under the Frobenius metric. -/
scoped instance hermitianMatrixCompleteSpace :
    CompleteSpace (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :=
  FiniteDimensional.completeSpace ℝ _

/-- Continuous `ENorm` induced by the Frobenius norm on complex Hermitian matrices. -/
scoped instance hermitianMatrixContinuousENorm :
    ContinuousENorm (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :=
  ESeminormedAddMonoid.toContinuousENorm

/-- Borel measurable structure on complex Hermitian matrices. -/
scoped instance hermitianMatrixBorelSpace :
    BorelSpace (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :=
  Subtype.borelSpace _

end Frobenius

end Instances

end HermitianMatrix

namespace selfAdjoint

open scoped HermitianMatrix.Frobenius

/-- The real inner product on complex Hermitian matrices is the ambient Frobenius inner product. -/
theorem hermitian_coe_inner {N : ℕ}
    (A B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    ⟪A, B⟫ = ∑ i, ∑ j,
      ⟪(A : Matrix (Fin N) (Fin N) ℂ) i j, (B : Matrix (Fin N) (Fin N) ℂ) i j⟫ := rfl

/-- On complex Hermitian matrices, the real Frobenius inner product equals `Tr(A * B).re`. -/
theorem hermitian_inner_eq_trace_mul_re {N : ℕ}
    (A B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    ⟪A, B⟫ = ((A : Matrix (Fin N) (Fin N) ℂ) * (B : Matrix (Fin N) (Fin N) ℂ)).trace.re := by
  rw [hermitian_coe_inner]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hA : star ((A : Matrix (Fin N) (Fin N) ℂ) i j) =
      (A : Matrix (Fin N) (Fin N) ℂ) j i := by
    have hHerm : (A : Matrix (Fin N) (Fin N) ℂ).IsHermitian := A.2
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHerm.eq j) i
  rw [Complex.inner, mul_comm, ← Complex.star_def, hA]

/-- The trace pairing of two complex Hermitian matrices equals their coerced real inner product. -/
theorem hermitian_trace_mul_eq_ofReal_inner {N : ℕ}
    (A B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    ((A : Matrix (Fin N) (Fin N) ℂ) * (B : Matrix (Fin N) (Fin N) ℂ)).trace =
      (⟪A, B⟫ : ℂ) := by
  rw [hermitian_inner_eq_trace_mul_re]
  have hA : (A : Matrix (Fin N) (Fin N) ℂ).IsHermitian := A.2
  have hB : (B : Matrix (Fin N) (Fin N) ℂ).IsHermitian := B.2
  exact (ProbabilityTheory.ofReal_trace_hermitian_mul_re hA hB).symm

end selfAdjoint

namespace HermitianMatrix.Frobenius
attribute [scoped simp] selfAdjoint.hermitian_coe_inner
end HermitianMatrix.Frobenius

/-! ### Section 2: Coordinates, Hermitian Lebesgue measure, and Gaussian integration -/

namespace HermitianMatrix

open scoped HermitianMatrix.Frobenius

section Coordinates

variable (N : ℕ)

/-- Continuous linear equivalence identifying `N × N` complex Hermitian matrices with
`Fin N × Fin N → ℝ` via real diagonal entries and upper/lower real/imaginary off-diagonal parts. -/
@[expose]
def hermitianCoordinates :
    selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ≃L[ℝ] (Fin N × Fin N → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun A p :=
        if p.1 = p.2 then ((A : Matrix (Fin N) (Fin N) ℂ) p.1 p.1).re
        else if p.1 < p.2 then ((A : Matrix (Fin N) (Fin N) ℂ) p.1 p.2).re
        else ((A : Matrix (Fin N) (Fin N) ℂ) p.2 p.1).im
      map_add' A B := by
        ext ⟨i, j⟩
        simp only [Submodule.coe_add, Matrix.add_apply, Complex.add_re, Complex.add_im,
          Pi.add_apply]
        split_ifs <;> rfl
      map_smul' c A := by
        ext ⟨i, j⟩
        simp only [SetLike.val_smul, Matrix.smul_apply, Complex.real_smul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im,
          RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp
      invFun x :=
        ⟨Matrix.of fun i j ↦ if i = j then (x (i, i) : ℂ)
            else if i < j then (x (i, j) : ℂ) + Complex.I * (x (j, i) : ℂ)
            else (x (j, i) : ℂ) - Complex.I * (x (i, j) : ℂ), by
          ext i j; simp only [Matrix.of_apply]
          rcases lt_trichotomy i j with h | rfl | h <;>
            [simp [h, h.ne, h.ne', h.not_gt, sub_eq_add_neg]; simp;
             simp [h, h.ne, h.ne', h.not_gt, sub_eq_add_neg]]⟩
      left_inv A := by
        refine Subtype.ext ?_; ext i j; simp only [Matrix.of_apply]
        have hA := (isHermitian_coe A).apply
        rcases lt_trichotomy i j with h | rfl | h
        · simp only [h, h.ne, h.ne', h.not_gt, ↓reduceIte]
          rw [mul_comm Complex.I, Complex.re_add_im]
        · have him : ((A : Matrix (Fin N) (Fin N) ℂ) i i).im = 0 := by
            have := congrArg Complex.im (hA i i)
            simp only [Complex.star_def, Complex.conj_im] at this; linarith
          simp [Complex.ext_iff, him]
        · simp only [h, h.ne, h.ne', h.not_gt, ↓reduceIte]
          calc (((A : Matrix (Fin N) (Fin N) ℂ) j i).re : ℂ) -
                Complex.I * (((A : Matrix (Fin N) (Fin N) ℂ) j i).im : ℂ)
              = star ((A : Matrix (Fin N) (Fin N) ℂ) j i) := by
                  apply Complex.ext <;> simp [sub_eq_add_neg]
            _ = (A : Matrix (Fin N) (Fin N) ℂ) i j := hA i j
      right_inv x := by
        ext ⟨i, j⟩; simp only [Matrix.of_apply]
        rcases lt_trichotomy i j with h | rfl | h <;>
          [simp [h, h.ne]; simp; simp [h, h.ne, h.ne', h.not_gt]] }

/-- Coordinate formula for `hermitianCoordinates N A (i, j)`. -/
@[simp]
theorem hermitianCoordinates_apply (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ))
    (p : Fin N × Fin N) :
    hermitianCoordinates N A p =
      if p.1 = p.2 then ((A : Matrix (Fin N) (Fin N) ℂ) p.1 p.1).re
      else if p.1 < p.2 then ((A : Matrix (Fin N) (Fin N) ℂ) p.1 p.2).re
      else ((A : Matrix (Fin N) (Fin N) ℂ) p.2 p.1).im := rfl

/-- Entrywise formula for `(hermitianCoordinates N).symm x`. -/
@[simp]
theorem coe_hermitianCoordinates_symm_apply (x : Fin N × Fin N → ℝ) (i j : Fin N) :
    ((hermitianCoordinates N).symm x : Matrix (Fin N) (Fin N) ℂ) i j =
      if i = j then (x (i, i) : ℂ)
      else if i < j then (x (i, j) : ℂ) + Complex.I * (x (j, i) : ℂ)
      else (x (j, i) : ℂ) - Complex.I * (x (i, j) : ℂ) := rfl

/-- Measurable equivalence induced by `HermitianMatrix.hermitianCoordinates`. -/
@[expose]
def hermitianCoordinatesMeasurableEquiv :
    selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ≃ᵐ (Fin N × Fin N → ℝ) :=
  (hermitianCoordinates N).toHomeomorph.toMeasurableEquiv

/-- Coercion of `hermitianCoordinatesMeasurableEquiv` agrees with `hermitianCoordinates`. -/
@[simp]
theorem hermitianCoordinatesMeasurableEquiv_coe :
    (hermitianCoordinatesMeasurableEquiv N : _ → Fin N × Fin N → ℝ) =
      hermitianCoordinates N := rfl

/-- Inverse coercion of `hermitianCoordinatesMeasurableEquiv` agrees with `.symm`. -/
@[simp]
theorem hermitianCoordinatesMeasurableEquiv_symm_coe :
    ((hermitianCoordinatesMeasurableEquiv N).symm : (Fin N × Fin N → ℝ) → _) =
      (hermitianCoordinates N).symm := rfl

/-- The real dimension of `N × N` complex Hermitian matrices is `N ^ 2`. -/
theorem finrank_hermitianMatrix :
    Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) = N ^ 2 := by
  rw [(hermitianCoordinates N).toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_fin, sq]

/-- Coordinate basis of `N × N` complex Hermitian matrices dual to `hermitianCoordinates`. -/
def hermitianBasis :
    Basis (Fin N × Fin N) ℝ (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :=
  (Pi.basisFun ℝ (Fin N × Fin N)).map (hermitianCoordinates N).symm.toLinearEquiv

/-- Explicit coordinate basis matrix `hermitianBasis N p`. -/
theorem hermitianBasis_apply (p : Fin N × Fin N) :
    hermitianBasis N p = (hermitianCoordinates N).symm (Pi.single p 1) := by
  simp [hermitianBasis]

/-- Basis representation along `hermitianBasis` equals `hermitianCoordinates`. -/
@[simp]
theorem hermitianBasis_repr (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ))
    (p : Fin N × Fin N) : (hermitianBasis N).repr A p = hermitianCoordinates N A p := by
  simp [hermitianBasis]

/-- Coordinate Lebesgue measure on `N × N` complex Hermitian matrices. -/
@[expose]
def hermitianLebesgue : Measure (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :=
  (volume : Measure (Fin N × Fin N → ℝ)).map (hermitianCoordinates N).symm

/-- Definitional expansion of `HermitianMatrix.hermitianLebesgue`. -/
theorem hermitianLebesgue_def :
    hermitianLebesgue N =
      (volume : Measure (Fin N × Fin N → ℝ)).map (hermitianCoordinates N).symm := rfl

/-- `(hermitianCoordinates N).symm` preserves Lebesgue measure to `hermitianLebesgue N`. -/
theorem measurePreserving_hermitianCoordinates_symm :
    MeasurePreserving (hermitianCoordinates N).symm volume (hermitianLebesgue N) :=
  ⟨(hermitianCoordinates N).symm.continuous.measurable, rfl⟩

/-- `hermitianCoordinates N` preserves `hermitianLebesgue N` to product Lebesgue measure. -/
theorem measurePreserving_hermitianCoordinates :
    MeasurePreserving (hermitianCoordinates N) (hermitianLebesgue N) volume := by
  have h := measurePreserving_hermitianCoordinates_symm N
  rw [← hermitianCoordinatesMeasurableEquiv_symm_coe] at h
  have h' := h.symm (hermitianCoordinatesMeasurableEquiv N).symm
  rwa [MeasurableEquiv.symm_symm, hermitianCoordinatesMeasurableEquiv_coe] at h'

/-- `hermitianLebesgue N` is an additive Haar measure on complex Hermitian matrices. -/
instance hermitianLebesgueIsAddHaarMeasure : (hermitianLebesgue N).IsAddHaarMeasure :=
  ContinuousLinearEquiv.isAddHaarMeasure_map (hermitianCoordinates N).symm volume

private theorem hermitian_inner_eq_sum_coordinates {N : ℕ}
    (A B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    ⟪A, B⟫ = ∑ p : Fin N × Fin N,
      (if p.1 = p.2 then (1 : ℝ) else 2) *
        hermitianCoordinates N A p * hermitianCoordinates N B p := by
  rw [selfAdjoint.hermitian_inner_eq_trace_mul_re]
  conv_lhs => rw [← (hermitianCoordinates N).symm_apply_apply A,
    ← (hermitianCoordinates N).symm_apply_apply B]
  set x := hermitianCoordinates N A; set y := hermitianCoordinates N B
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
    coe_hermitianCoordinates_symm_apply]
  have hpair (i j : Fin N) :
      ((if i = j then (x (i, i) : ℂ) else if i < j then (x (i, j) : ℂ) + Complex.I * (x (j, i) : ℂ)
          else (x (j, i) : ℂ) - Complex.I * (x (i, j) : ℂ)) *
        (if j = i then (y (j, j) : ℂ) else if j < i then (y (j, i) : ℂ) + Complex.I * (y (i, j) : ℂ)
          else (y (i, j) : ℂ) - Complex.I * (y (j, i) : ℂ))).re =
      if i = j then x (i, i) * y (i, i) else x (i, j) * y (i, j) + x (j, i) * y (j, i) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.ne', h.not_gt]
    · simp
    · simp [h, h.ne, h.ne', h.not_gt]; ring
  simp_rw [hpair, Fintype.sum_prod_type]
  have hswap : (∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else x (j, i) * y (j, i)) =
      ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else x (i, j) * y (i, j) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by simp [eq_comm]
  calc ∑ i, ∑ j, (if i = j then x (i, i) * y (i, i)
        else x (i, j) * y (i, j) + x (j, i) * y (j, i))
      = (∑ i, ∑ j, if i = j then x (i, i) * y (i, i) else x (i, j) * y (i, j)) +
          ∑ i, ∑ j, if i = j then 0 else x (j, i) * y (j, i) := by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          by_cases h : i = j <;> simp [h]
    _ = ∑ i, ∑ j, (if i = j then (1 : ℝ) else 2) * x (i, j) * y (i, j) := by
        rw [hswap]; simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          by_cases h : i = j
          · simp [h]
          · simp [h]; ring

private theorem norm_sq_hermitian_eq_sum_coordinates {N : ℕ}
    (M : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    ((M : Matrix (Fin N) (Fin N) ℂ) ^ 2).trace.re =
      ∑ p : Fin N × Fin N,
        (if p.1 = p.2 then (1 : ℝ) else 2) * hermitianCoordinates N M p ^ 2 := by
  have h := hermitian_inner_eq_sum_coordinates M M
  rw [selfAdjoint.hermitian_inner_eq_trace_mul_re, ← pow_two] at h
  simpa only [← pow_two, mul_assoc] using h

private def hermScale (p : Fin N × Fin N) : ℝˣ :=
  if p.1 = p.2 then 1 else Units.mk0 (Real.sqrt 2)⁻¹ (by positivity)

private theorem hermScale_coe (p : Fin N × Fin N) :
    ((hermScale N p : ℝˣ) : ℝ) = if p.1 = p.2 then 1 else (Real.sqrt 2)⁻¹ := by
  rw [hermScale]; split <;> simp

private theorem orthonormal_hermScaled :
    Orthonormal ℝ ⇑((hermitianBasis N).unitsSMul (hermScale N)) := by
  rw [orthonormal_iff_ite]; intro p q
  rw [Basis.unitsSMul_apply, Basis.unitsSMul_apply, Units.smul_def, Units.smul_def,
    real_inner_smul_left, real_inner_smul_right, hermitian_inner_eq_sum_coordinates]
  simp only [hermitianBasis_apply, ContinuousLinearEquiv.apply_symm_apply, Pi.single_apply]
  rw [Finset.sum_eq_single p (fun r _ hrp ↦ by simp [hrp])
    (fun h ↦ absurd (Finset.mem_univ p) h)]
  by_cases hpq : p = q
  · subst hpq; by_cases hd : p.1 = p.2
    · simp [hermScale_coe, hd]
    · simp only [hermScale_coe, hd, ite_false, ite_true, mul_one]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num), inv_mul_cancel₀ two_ne_zero]
  · simp [hpq]

private theorem card_hermitianDiag :
    (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2).card = N := by
  have e : Fin N ≃ {p : Fin N × Fin N // p.1 = p.2} :=
    ⟨fun i ↦ ⟨(i, i), rfl⟩, fun p ↦ p.1.1, fun _ ↦ rfl, fun p ↦ Subtype.ext (Prod.ext rfl p.2)⟩
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]

private theorem card_hermitianOffDiag :
    (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card = N * N - N := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N × Fin N))) (fun p ↦ p.1 = p.2)
  rw [card_hermitianDiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hpart
  exact Nat.eq_sub_of_add_eq' hpart

/-- The Frobenius volume of `N × N` complex Hermitian matrices equals
`2 ^ (N * (N - 1) / 2) • hermitianLebesgue N`. -/
theorem volume_hermitianMatrix_eq_smul_hermitianLebesgue :
    (volume : Measure (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ))) =
      ENNReal.ofReal (Real.rpow 2 ((N : ℝ) * ((N : ℝ) - 1) / 2)) • hermitianLebesgue N := by
  have hleb : hermitianLebesgue N = (hermitianBasis N).addHaar := by
    have hb : (Pi.basisFun ℝ (Fin N × Fin N)).map (hermitianCoordinates N).symm.toLinearEquiv =
        hermitianBasis N := Basis.eq_of_apply_eq fun p ↦ by simp [hermitianBasis_apply]
    rw [hermitianLebesgue, ← Module.Basis.addHaar_basisFun, Basis.map_addHaar, hb]
  rw [hleb, Basis.addHaar_def]
  have hadd : ((hermitianBasis N).unitsSMul (hermScale N)).addHaar = volume := by
    rw [← Basis.toBasis_toOrthonormalBasis _ (orthonormal_hermScaled N),
      OrthonormalBasis.addHaar_eq_volume]
  have hprod : (((∏ p, hermScale N p)⁻¹ : ℝˣ) : ℝ) =
      Real.rpow 2 ((N : ℝ) * ((N : ℝ) - 1) / 2) := by
    set M : ℕ := N * N - N with hM
    have hp : ((∏ p, hermScale N p : ℝˣ) : ℝ) = (Real.sqrt 2)⁻¹ ^ M := by
      rw [← Units.coeHom_apply, map_prod]; simp only [Units.coeHom_apply, hermScale_coe]
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
        card_hermitianOffDiag]
    have hMr : (M : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
      have hle : N ≤ N * N := by nlinarith
      rw [hM, Nat.cast_sub hle, Nat.cast_mul]; ring
    rw [Units.val_inv_eq_inv_val, hp, inv_pow, inv_inv, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) M, ← Real.rpow_mul (by norm_num), hMr]
    congr 1; ring
  have hvol :
      (volume : Measure (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)))
        (hermitianBasis N).parallelepiped =
        ENNReal.ofReal (Real.rpow 2 ((N : ℝ) * ((N : ℝ) - 1) / 2)) := by
    rw [Basis.coe_parallelepiped, ← hadd, Measure.addHaar_parallelepiped, Basis.det_unitsSMul]
    simp only [_root_.smul_apply, Module.Basis.det_self, smul_eq_mul, mul_one, hprod]
    exact congrArg ENNReal.ofReal (abs_of_nonneg (Real.rpow_nonneg (by norm_num) _))
  rw [← hvol]; exact Measure.addHaarMeasure_unique _ _

/-- In dimension zero, `hermitianLebesgue 0` is the Dirac measure at `0`. -/
@[simp]
theorem hermitianLebesgue_zero : hermitianLebesgue 0 = Measure.dirac 0 := by
  have : IsEmpty (Fin 0 × Fin 0) := ⟨fun p ↦ p.1.elim0⟩
  rw [hermitianLebesgue, volume_pi, Measure.pi_of_empty _ 0, Measure.map_dirac, map_zero]

/-- Identification of `1 × 1` complex Hermitian matrices with `ℝ`. -/
@[expose]
def hermitianFinOneEquiv : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℂ) ≃L[ℝ] ℝ :=
  let _ : Unique (Fin 1 × Fin 1) :=
    ⟨⟨(0, 0)⟩, fun _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  (hermitianCoordinates 1).trans (ContinuousLinearEquiv.funUnique (Fin 1 × Fin 1) ℝ ℝ)

/-- Evaluation of `hermitianFinOneEquiv` extracts the `(0, 0)` real diagonal entry. -/
@[simp]
theorem hermitianFinOneEquiv_apply (A : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℂ)) :
    hermitianFinOneEquiv A = ((A : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re := rfl

/-- `hermitianFinOneEquiv` preserves `hermitianLebesgue 1` to real Lebesgue measure. -/
theorem measurePreserving_hermitianFinOneEquiv :
    MeasurePreserving hermitianFinOneEquiv (hermitianLebesgue 1) volume := by
  let _ : Unique (Fin 1 × Fin 1) :=
    ⟨⟨(0, 0)⟩, fun _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have h : (hermitianFinOneEquiv : _ → ℝ) =
      MeasurableEquiv.funUnique (Fin 1 × Fin 1) ℝ ∘ hermitianCoordinates 1 := rfl
  rw [h]; exact (volume_preserving_funUnique _ ℝ).comp (measurePreserving_hermitianCoordinates 1)

end Coordinates

section GaussianIntegrals

private def hermGaussWeight (N : ℕ) (α : ℝ) (p : Fin N × Fin N) : ℝ :=
  if p.1 = p.2 then α / 2 else α

private lemma hermGaussWeight_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (p : Fin N × Fin N) :
    0 < hermGaussWeight N α p := by dsimp only [hermGaussWeight]; split_ifs <;> positivity

private lemma exp_hermitian_trace_sq_eq_prod {N : ℕ} (α : ℝ) (x : Fin N × Fin N → ℝ) :
    Real.exp (-(α / 2) *
        (((hermitianCoordinates N).symm x : Matrix (Fin N) (Fin N) ℂ) ^ 2).trace.re) =
      ∏ p : Fin N × Fin N, Real.exp (-hermGaussWeight N α p * x p ^ 2) := by
  rw [norm_sq_hermitian_eq_sum_coordinates]
  simp only [ContinuousLinearEquiv.apply_symm_apply, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  dsimp only [hermGaussWeight]; split_ifs <;> ring_nf

private lemma prod_integral_gaussian_hermWeight (N : ℕ) {α : ℝ} (hα : 0 < α) :
    (∏ p : Fin N × Fin N, ∫ t : ℝ, Real.exp (-hermGaussWeight N α p * t ^ 2)) =
      2 ^ ((N : ℝ) / 2) * (Real.pi / α) ^ (((N : ℝ) ^ 2) / 2) := by
  simp_rw [integral_gaussian]
  have hsplit : (∏ p : Fin N × Fin N, √(Real.pi / hermGaussWeight N α p)) =
      (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2), √(2 * (Real.pi / α))) *
      (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2), √(Real.pi / α)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun p : Fin N × Fin N ↦ p.1 = p.2)]
    congr 1
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [hermGaussWeight, ite_eq_left (Finset.mem_filter.mp hp).2,
        show Real.pi / (α / 2) = 2 * (Real.pi / α) by ring]
    · exact Finset.prod_congr rfl fun p hp ↦ by
        simp [hermGaussWeight, (Finset.mem_filter.mp hp).2]
  rw [hsplit, Finset.prod_const, Finset.prod_const, card_hermitianDiag, card_hermitianOffDiag]
  simp_rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow, Real.sqrt_eq_rpow]
  have hle : N ≤ N * N := by nlinarith
  rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hle, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((Real.pi / α) ^ (1 / 2 : ℝ)),
    ← Real.rpow_mul (div_nonneg Real.pi_pos.le hα.le)]
  push_cast; congr 1 <;> congr 1 <;> ring

/-- Gaussian integral normalization on `hermitianLebesgue N`. -/
theorem integral_exp_hermitianLebesgue {N : ℕ} {α : ℝ} (hα : 0 < α) :
    ∫ M, Real.exp (-(α / 2) * ((M : Matrix (Fin N) (Fin N) ℂ) ^ 2).trace.re)
        ∂hermitianLebesgue N =
      2 ^ ((N : ℝ) / 2) * (Real.pi / α) ^ (((N : ℝ) ^ 2) / 2) := by
  let g : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℝ :=
    fun M ↦ Real.exp (-(α / 2) * ((M : Matrix (Fin N) (Fin N) ℂ) ^ 2).trace.re)
  rw [← (measurePreserving_hermitianCoordinates_symm N).integral_comp
    (hermitianCoordinates N).symm.toHomeomorph.measurableEmbedding g]
  dsimp only [g, ContinuousLinearEquiv.coe_toHomeomorph]
  simp_rw [exp_hermitian_trace_sq_eq_prod]
  rw [integral_fintype_prod_volume_eq_prod
    (f := fun p t ↦ Real.exp (-hermGaussWeight N α p * t ^ 2))]
  exact prod_integral_gaussian_hermWeight N hα

/-- Specialization of `integral_exp_hermitianLebesgue` at `α = N` for `1 ≤ N`. -/
theorem integral_exp_hermitianLebesgue_self {N : ℕ} (hN : 1 ≤ N) :
    ∫ M, Real.exp (-((N : ℝ) / 2) * ((M : Matrix (Fin N) (Fin N) ℂ) ^ 2).trace.re)
        ∂hermitianLebesgue N =
      2 ^ ((N : ℝ) / 2) * (Real.pi / N) ^ (((N : ℝ) ^ 2) / 2) :=
  integral_exp_hermitianLebesgue (Nat.cast_pos.mpr hN)

/-- In dimension zero, the Gaussian integral on `hermitianLebesgue 0` equals `1` for all `α`. -/
theorem integral_exp_hermitianLebesgue_zero (α : ℝ) :
    ∫ M, Real.exp (-(α / 2) * ((M : Matrix (Fin 0) (Fin 0) ℂ) ^ 2).trace.re)
        ∂hermitianLebesgue 0 = 1 := by
  simp

private lemma integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ t : ℝ, t ^ 2 * Real.exp (-b * t ^ 2) = (2 * b)⁻¹ * ∫ t : ℝ, Real.exp (-b * t ^ 2) := by
  let v : NNReal := ⟨(2 * b)⁻¹, by positivity⟩
  have hv_ne : v ≠ 0 := fun h ↦ inv_ne_zero (by positivity) (congrArg NNReal.toReal h)
  have hpdf (t : ℝ) :
      gaussianPDFReal 0 v t = (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-b * t ^ 2) := by
    rw [gaussianPDFReal_def]; have hv : (v : ℝ) = (2 * b)⁻¹ := rfl
    rw [hv]; simp only [sub_zero]; congr 2; field_simp [hb.ne']
  have hm := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v 1
  simp only [sub_zero, mul_one, pow_one, Nat.reduceSub] at hm
  rw [integral_gaussianReal_eq_integral_smul hv_ne] at hm
  simp_rw [smul_eq_mul, hpdf, mul_assoc, integral_const_mul, mul_comm (Real.exp _)] at hm
  have hc_pos : 0 < √(2 * Real.pi * (v : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  rw [← mul_assoc 2 Real.pi (v : ℝ)] at hm
  have hm' := congrArg (√(2 * Real.pi * (v : ℝ)) * ·) hm
  rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hm'
  rw [hm', integral_gaussian, show (v : ℝ) = (2 * b)⁻¹ from rfl,
    show 2 * Real.pi * (2 * b)⁻¹ = Real.pi / b by field_simp [hb.ne']]
  norm_num [mul_comm]

private lemma integral_coord_mul_coord_hermGauss {N : ℕ} {α : ℝ} (hα : 0 < α)
    (p q : Fin N × Fin N) :
    ∫ x : Fin N × Fin N → ℝ,
        ((x p : ℂ) * (x q : ℂ)) *
          ((∏ r : Fin N × Fin N, Real.exp (-hermGaussWeight N α r * x r ^ 2) : ℝ) : ℂ) =
      (if p = q then (((2 * hermGaussWeight N α p)⁻¹ : ℝ) : ℂ) else 0) *
        ((2 ^ ((N : ℝ) / 2) * (Real.pi / α) ^ (((N : ℝ) ^ 2) / 2) : ℝ) : ℂ) := by
  have hw := hermGaussWeight_pos (N := N) hα
  let F (r : Fin N × Fin N) (t : ℝ) : ℂ :=
    (((if r = p then t else 1) * (if r = q then t else 1) *
      Real.exp (-hermGaussWeight N α r * t ^ 2) : ℝ) : ℂ)
  have hfac (x : Fin N × Fin N → ℝ) :
      ((x p : ℂ) * (x q : ℂ)) * ((∏ r : Fin N × Fin N,
          Real.exp (-hermGaussWeight N α r * x r ^ 2) : ℝ) : ℂ) =
        ∏ r : Fin N × Fin N, F r (x r) := by
    simp only [F, Complex.ofReal_mul, Complex.ofReal_prod, Finset.prod_mul_distrib,
      apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_one, Finset.prod_ite_eq',
      ite_eq_left (Finset.mem_univ p), ite_eq_left (Finset.mem_univ q)]
  simp_rw [hfac]; rw [integral_fintype_prod_volume_eq_prod (f := F)]
  by_cases hpq : p = q
  · subst hpq
    have hterm (r : Fin N × Fin N) : (∫ t : ℝ, F r t) =
        (if r = p then (((2 * hermGaussWeight N α p)⁻¹ : ℝ) : ℂ) else 1) *
          ((∫ t : ℝ, Real.exp (-hermGaussWeight N α r * t ^ 2) : ℝ) : ℂ) := by
      by_cases hrp : r = p
      · subst hrp; simp only [F, ↓reduceIte, ← sq]
        rw [integral_complex_ofReal, integral_sq_mul_exp_neg_mul_sq (hw r), Complex.ofReal_mul]
      · simp only [F, ite_eq_right hrp, mul_one, one_mul]; rw [integral_complex_ofReal]
    simp_rw [hterm, Finset.prod_mul_distrib, ← Complex.ofReal_prod,
      prod_integral_gaussian_hermWeight N hα]; simp
  · have hzp : (∫ t : ℝ, F p t) = 0 := by
      have hodd : ∫ t : ℝ, t * Real.exp (-hermGaussWeight N α p * t ^ 2) = 0 := by
        have hneg : ∫ t : ℝ, t * Real.exp (-hermGaussWeight N α p * t ^ 2) =
            -∫ t : ℝ, t * Real.exp (-hermGaussWeight N α p * t ^ 2) := by
          rw [← integral_neg]; conv_lhs => rw [← integral_neg_eq_self]
          exact integral_congr_ae (ae_of_all _ fun t ↦ by simp)
        linarith
      have hFn (t : ℝ) : F p t = ((t * Real.exp (-hermGaussWeight N α p * t ^ 2) : ℝ) : ℂ) := by
        simp [F, hpq]
      simp_rw [hFn, integral_complex_ofReal, hodd, Complex.ofReal_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ p) hzp]; simp [hpq]

private lemma integrable_abs_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ m * Real.exp (-b * t ^ 2)) volume := by
  have hIoi := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (m : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) m])
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hIoi.congr_fun (fun t ht ↦ by simp [abs_of_pos ht, Real.rpow_natCast])
    measurableSet_Ioi⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [Function.comp_def, neg_sq, abs_neg, neg_preimage, neg_Iio, neg_zero]
  exact hIoi.congr_fun (fun t ht ↦ by simp [abs_of_pos ht, Real.rpow_natCast]) measurableSet_Ioi

/-- **Gaussian Hermitian propagator**:
`∫ M, M_{ij} M_{kl} exp(-(α/2) Tr(M^2)) ∂hermitianLebesgue N = δ_{il} δ_{jk} α⁻¹ Z_N(α)`. -/
theorem integral_entry_mul_exp_hermitianLebesgue {N : ℕ} {α : ℝ} (hα : 0 < α) (i j k l : Fin N) :
    ∫ M, ((M : Matrix (Fin N) (Fin N) ℂ) i j) * ((M : Matrix (Fin N) (Fin N) ℂ) k l) *
          ((Real.exp (-(α / 2) *
            ((M : Matrix (Fin N) (Fin N) ℂ) ^ 2).trace.re) : ℝ) : ℂ)
        ∂hermitianLebesgue N =
      (if i = l ∧ j = k then ((α : ℂ))⁻¹ else 0) *
        ((2 ^ ((N : ℝ) / 2) * (Real.pi / α) ^ (((N : ℝ) ^ 2) / 2) : ℝ) : ℂ) := by
  let g : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ := fun M ↦
    ((M : Matrix (Fin N) (Fin N) ℂ) i j) * ((M : Matrix (Fin N) (Fin N) ℂ) k l) *
    ((Real.exp (-(α / 2) * ((M : Matrix (Fin N) (Fin N) ℂ) ^ 2).trace.re) : ℝ) : ℂ)
  rw [← (measurePreserving_hermitianCoordinates_symm N).integral_comp
    (hermitianCoordinates N).symm.toHomeomorph.measurableEmbedding g]
  dsimp only [g, ContinuousLinearEquiv.coe_toHomeomorph]; simp_rw [exp_hermitian_trace_sq_eq_prod]
  let Z : ℂ := ((2 ^ ((N : ℝ) / 2) * (Real.pi / α) ^ (((N : ℝ) ^ 2) / 2) : ℝ) : ℂ)
  let G (x : Fin N × Fin N → ℝ) : ℂ :=
    ((∏ r : Fin N × Fin N, Real.exp (-hermGaussWeight N α r * x r ^ 2) : ℝ) : ℂ)
  let c₁ (a b : Fin N) : ℂ := if a = b then 1 else if a < b then 1 else -Complex.I
  let c₂ (a b : Fin N) : ℂ := if a = b then 0 else if a < b then Complex.I else 1
  have hent (a b : Fin N) (x : Fin N × Fin N → ℝ) :
      ((hermitianCoordinates N).symm x : Matrix (Fin N) (Fin N) ℂ) a b =
        c₁ a b * (x (a, b) : ℂ) + c₂ a b * (x (b, a) : ℂ) := by
    rcases lt_trichotomy a b with h | rfl | h
    · simp [c₁, c₂, h, h.ne]
    · simp [c₁, c₂]
    · simp [c₁, c₂, h.ne', h.not_gt]; ring
  have hG_int (p q : Fin N × Fin N) :
      Integrable (fun x : Fin N × Fin N → ℝ ↦ ((x p : ℂ) * (x q : ℂ)) * G x) volume := by
    refine Integrable.mono (g := fun x ↦ ∏ r : Fin N × Fin N, (if r = p then |x r| else 1) *
        (if r = q then |x r| else 1) * Real.exp (-hermGaussWeight N α r * x r ^ 2))
      (Integrable.fintype_prod (f := fun r t ↦ (if r = p then |t| else 1) *
          (if r = q then |t| else 1) * Real.exp (-hermGaussWeight N α r * t ^ 2)) fun r ↦ by
        by_cases hrp : r = p <;> by_cases hrq : r = q
        · subst hrp; subst hrq
          simpa [sq] using integrable_abs_pow_mul_exp_neg_mul_sq (hermGaussWeight_pos hα r) 2
        · subst hrp
          simpa [hrq] using integrable_abs_pow_mul_exp_neg_mul_sq (hermGaussWeight_pos hα r) 1
        · subst hrq
          simpa [hrp] using integrable_abs_pow_mul_exp_neg_mul_sq (hermGaussWeight_pos hα r) 1
        · simpa [hrp, hrq] using integrable_exp_neg_mul_sq (hermGaussWeight_pos hα r))
      (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun r _ ↦ by positivity), norm_mul,
      Complex.norm_real, Complex.norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Finset.prod_nonneg fun r _ ↦ (Real.exp_pos _).le),
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ p), ite_eq_left (Finset.mem_univ q)]
  let f1 (x : Fin N × Fin N → ℝ) : ℂ :=
    (c₁ i j * c₁ k l) * (((x (i, j) : ℂ) * (x (k, l) : ℂ)) * G x)
  let f2 (x : Fin N × Fin N → ℝ) : ℂ :=
    (c₁ i j * c₂ k l) * (((x (i, j) : ℂ) * (x (l, k) : ℂ)) * G x)
  let f3 (x : Fin N × Fin N → ℝ) : ℂ :=
    (c₂ i j * c₁ k l) * (((x (j, i) : ℂ) * (x (k, l) : ℂ)) * G x)
  let f4 (x : Fin N × Fin N → ℝ) : ℂ :=
    (c₂ i j * c₂ k l) * (((x (j, i) : ℂ) * (x (l, k) : ℂ)) * G x)
  have hf1 : Integrable f1 volume := (hG_int (i, j) (k, l)).const_mul _
  have hf2 : Integrable f2 volume := (hG_int (i, j) (l, k)).const_mul _
  have hf3 : Integrable f3 volume := (hG_int (j, i) (k, l)).const_mul _
  have hf4 : Integrable f4 volume := (hG_int (j, i) (l, k)).const_mul _
  have hf12 : Integrable (fun x ↦ f1 x + f2 x) volume := hf1.add hf2
  have hf34 : Integrable (fun x ↦ f3 x + f4 x) volume := hf3.add hf4
  have hexpand :
      ∫ x : Fin N × Fin N → ℝ,
          ((hermitianCoordinates N).symm x : Matrix (Fin N) (Fin N) ℂ) i j *
            ((hermitianCoordinates N).symm x : Matrix (Fin N) (Fin N) ℂ) k l * G x =
        ∫ x : Fin N × Fin N → ℝ, ((f1 x + f2 x) + (f3 x + f4 x)) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [f1, f2, f3, f4]
    rw [hent i j x, hent k l x]
    ring
  rw [hexpand, integral_add hf12 hf34, integral_add hf1 hf2,
    integral_add hf3 hf4]
  dsimp only [f1, f2, f3, f4, G]
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  simp_rw [integral_coord_mul_coord_hermGauss hα]
  let w (p q : Fin N × Fin N) : ℂ :=
    if p = q then (((2 * hermGaussWeight N α p)⁻¹ : ℝ) : ℂ) else 0
  suffices hcoef : c₁ i j * c₁ k l * w (i, j) (k, l) + c₁ i j * c₂ k l * w (i, j) (l, k) +
      c₂ i j * c₁ k l * w (j, i) (k, l) + c₂ i j * c₂ k l * w (j, i) (l, k) =
      if i = l ∧ j = k then ((α : ℂ))⁻¹ else 0 by
    calc _ = (c₁ i j * c₁ k l * w (i, j) (k, l) + c₁ i j * c₂ k l * w (i, j) (l, k) +
          c₂ i j * c₁ k l * w (j, i) (k, l) + c₂ i j * c₂ k l * w (j, i) (l, k)) * Z := by ring
      _ = _ := by rw [hcoef]
  rcases eq_or_ne i j with rfl | hij <;> rcases eq_or_ne k l with rfl | hkl
  · by_cases hik : i = k
    · subst hik; simp [c₁, c₂, w, hermGaussWeight]; field_simp [hα.ne']
    · simp [w, hik]
  · have h1 : ¬(i = k ∧ i = l) := fun ⟨rfl, rfl⟩ ↦ hkl rfl
    have h2 : ¬(i = l ∧ i = k) := fun ⟨rfl, rfl⟩ ↦ hkl rfl
    simp [w, h1, h2]
  · have h1 : ¬(i = k ∧ j = k) := fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)
    have h2 : ¬(j = k ∧ i = k) := fun ⟨h1, h2⟩ ↦ hij (h2.trans h1.symm)
    simp [w, h1, h2]
  · by_cases h1 : i = l ∧ j = k
    · obtain ⟨rfl, rfl⟩ := h1
      have hne : (i, j) ≠ (j, i) := fun h ↦ hij (Prod.ext_iff.mp h).1
      rcases lt_or_gt_of_ne hij with h | h <;>
        simp [c₁, c₂, w, h, h.ne, h.ne', h.not_gt, hne, hne.symm, hermGaussWeight,
          Complex.I_mul_I] <;> field_simp [hα.ne'] <;> ring
    · by_cases h2 : i = k ∧ j = l
      · obtain ⟨rfl, rfl⟩ := h2
        have hne : (i, j) ≠ (j, i) := fun h ↦ hij (Prod.ext_iff.mp h).1
        have hw_symm : hermGaussWeight N α (j, i) = hermGaussWeight N α (i, j) := by
          simp [hermGaussWeight, hij, hij.symm]
        have hsq : c₁ i j ^ 2 + c₂ i j ^ 2 = 0 := by
          rcases lt_or_gt_of_ne hij with h | h <;>
            simp [c₁, c₂, h, h.ne, h.ne', h.not_gt, Complex.I_sq]
        simp only [w, hne, hne.symm, ↓reduceIte, mul_zero, add_zero, h1, hw_symm]
        linear_combination (((2 * hermGaussWeight N α (i, j))⁻¹ : ℝ) : ℂ) * hsq
      · have p1 : (i, j) ≠ (k, l) := fun h ↦ h2 ⟨(Prod.ext_iff.mp h).1, (Prod.ext_iff.mp h).2⟩
        have p2 : (i, j) ≠ (l, k) := fun h ↦ h1 ⟨(Prod.ext_iff.mp h).1, (Prod.ext_iff.mp h).2⟩
        have p3 : (j, i) ≠ (k, l) := fun h ↦ h1 ⟨(Prod.ext_iff.mp h).2, (Prod.ext_iff.mp h).1⟩
        have p4 : (j, i) ≠ (l, k) := fun h ↦ h2 ⟨(Prod.ext_iff.mp h).2, (Prod.ext_iff.mp h).1⟩
        simp [w, h1, p1, p2, p3, p4]

end GaussianIntegrals

/-! ### Section 3: Unitary conjugation invariance and almost-sure simple spectrum -/

section UnitaryAndSpectrum

/-- Unitary conjugation `M ↦ U * M * Uᴴ` on `N × N` complex Hermitian matrices. -/
@[expose]
def hermitianConjLinearIsometry {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ≃ₗᵢ[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) where
  toFun M := ⟨(U : Matrix (Fin N) (Fin N) ℂ) * (M : Matrix (Fin N) (Fin N) ℂ) *
      (U : Matrix (Fin N) (Fin N) ℂ)ᴴ, by
    change Matrix.IsHermitian _
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (isHermitian_coe M).eq, Matrix.mul_assoc]⟩
  invFun M := ⟨(U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (M : Matrix (Fin N) (Fin N) ℂ) *
      (U : Matrix (Fin N) (Fin N) ℂ), by
    change Matrix.IsHermitian _
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (isHermitian_coe M).eq, Matrix.mul_assoc]⟩
  map_add' _ _ := Subtype.ext <| by simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := Subtype.ext <| by
    simp only [SetLike.val_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  left_inv M := Subtype.ext <| by
    have hU : (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
    calc (U : Matrix (Fin N) (Fin N) ℂ)ᴴ *
          ((U : Matrix (Fin N) (Fin N) ℂ) * (M : Matrix (Fin N) (Fin N) ℂ) *
            (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) * (U : Matrix (Fin N) (Fin N) ℂ)
        = ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ)) *
            (M : Matrix (Fin N) (Fin N) ℂ) *
            ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ)) := by
            simp only [Matrix.mul_assoc]
      _ = M := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  right_inv M := Subtype.ext <| by
    have hU : (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
    calc (U : Matrix (Fin N) (Fin N) ℂ) *
          ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (M : Matrix (Fin N) (Fin N) ℂ) *
            (U : Matrix (Fin N) (Fin N) ℂ)) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ
        = ((U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) *
            (M : Matrix (Fin N) (Fin N) ℂ) *
            ((U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = M := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  norm_map' M := by
    let _ : NormedAddCommGroup (Matrix (Fin N) (Fin N) ℂ) := Matrix.frobeniusNormedAddCommGroup
    change ‖(U : Matrix (Fin N) (Fin N) ℂ) * (M : Matrix (Fin N) (Fin N) ℂ) *
      (U : Matrix (Fin N) (Fin N) ℂ)ᴴ‖ = ‖(M : Matrix (Fin N) (Fin N) ℂ)‖
    have hsq := Matrix.frobenius_norm_sq_conj_unitary
      (U : Matrix (Fin N) (Fin N) ℂ)ᴴ (M : Matrix (Fin N) (Fin N) ℂ) (U⁻¹).2
    rw [Matrix.conjTranspose_conjTranspose] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coercion formula for unitary conjugation `hermitianConjLinearIsometry U M`. -/
@[simp]
theorem coe_hermitianConjLinearIsometry {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (M : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    ((hermitianConjLinearIsometry U M :
        selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ) =
      (U : Matrix (Fin N) (Fin N) ℂ) * (M : Matrix (Fin N) (Fin N) ℂ) *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := rfl

/-- Unitary conjugation preserves `hermitianLebesgue N`. -/
theorem measurePreserving_hermitianConj {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    MeasurePreserving (hermitianConjLinearIsometry U) (hermitianLebesgue N)
      (hermitianLebesgue N) := by
  refine ⟨(hermitianConjLinearIsometry U).continuous.measurable, ?_⟩
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.rpow 2 ((N : ℝ) * ((N : ℝ) - 1) / 2))
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos _)).ne'
  have hvol : (volume : Measure (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ))).map
      (hermitianConjLinearIsometry U) = volume :=
    (hermitianConjLinearIsometry U).measurePreserving.map_eq
  rw [volume_hermitianMatrix_eq_smul_hermitianLebesgue,
    Measure.map_smul (c := c) (hermitianConjLinearIsometry U).continuous.aemeasurable] at hvol
  ext s _; exact (ENNReal.mul_right_inj hc0 ENNReal.ofReal_ne_top).mp
    (by simpa [c] using congrArg (· s) hvol)

/-- Real diagonal Hermitian matrix `diag(a)`. -/
@[expose]
def hermitianDiag {N : ℕ} (a : Fin N → ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) :=
  ⟨Matrix.diagonal fun i ↦ (a i : ℂ), ProbabilityTheory.isHermitian_diag_ofReal a⟩

/-- Ambient complex matrix coercion of `hermitianDiag a`. -/
@[simp]
theorem coe_hermitianDiag {N : ℕ} (a : Fin N → ℝ) :
    ((hermitianDiag a : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
        Matrix (Fin N) (Fin N) ℂ) =
      Matrix.diagonal fun i ↦ (a i : ℂ) := rfl

private def coordMatPoly (N : ℕ) (i j : Fin N) : MvPolynomial (Fin N × Fin N) ℂ :=
  if i = j then MvPolynomial.X (i, i)
  else if i < j then MvPolynomial.X (i, j) + MvPolynomial.C Complex.I * MvPolynomial.X (j, i)
  else MvPolynomial.X (j, i) - MvPolynomial.C Complex.I * MvPolynomial.X (i, j)

private def hermDiscrPoly (N : ℕ) : MvPolynomial (Fin N × Fin N) ℂ :=
  Polynomial.discr (Matrix.of fun i j ↦ coordMatPoly N i j).charpoly

private def partMvPoly {ι : Type*} (L : ℂ →L[ℝ] ℝ) (P : MvPolynomial ι ℂ) : MvPolynomial ι ℝ :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (L (P.coeff m))

private lemma eval_partMvPoly {ι : Type*} (L : ℂ →L[ℝ] ℝ)
    (hL_mul : ∀ (z : ℂ) (r : ℝ), L (z * (r : ℂ)) = L z * r) (P : MvPolynomial ι ℂ)
    (g : ι → ℝ) :
    MvPolynomial.eval g (partMvPoly L P) = L (MvPolynomial.eval (fun p ↦ (g p : ℂ)) P) := by
  rw [partMvPoly, map_sum, MvPolynomial.eval_eq, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [MvPolynomial.eval_monomial]
  have hprod : (∏ i ∈ m.support, (g i : ℂ) ^ m i) = ((m.prod fun n e ↦ g n ^ e : ℝ) : ℂ) := by
    rw [Finsupp.prod]; push_cast; rfl
  rw [hprod, hL_mul]

private lemma eval_hermDiscrPoly {N : ℕ} (x : Fin N × Fin N → ℝ) :
    MvPolynomial.eval (fun p ↦ (x p : ℂ)) (hermDiscrPoly N) =
      (((hermitianCoordinates N).symm x : Matrix (Fin N) (Fin N) ℂ)).charpoly.discr := by
  let ev : MvPolynomial (Fin N × Fin N) ℂ →+* ℂ := MvPolynomial.eval (fun p ↦ (x p : ℂ))
  have hmap : (Matrix.of fun i j ↦ coordMatPoly N i j).map ev =
      ((hermitianCoordinates N).symm x : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j; simp only [Matrix.map_apply, coe_hermitianCoordinates_symm_apply, Matrix.of_apply,
      coordMatPoly, ev]; split_ifs <;> simp
  have hchar : (Matrix.of fun i j ↦ coordMatPoly N i j).charpoly.map ev =
      (((hermitianCoordinates N).symm x : Matrix (Fin N) (Fin N) ℂ)).charpoly := by
    rw [← Matrix.charpoly_map, hmap]
  rw [hermDiscrPoly, ← hchar,
    ← (Matrix.charpoly_monic (Matrix.of fun i j ↦ coordMatPoly N i j)).discr_map ev]

/-- For almost every `N × N` Hermitian matrix under `hermitianLebesgue N`, the characteristic
polynomial discriminant is nonzero. -/
theorem ae_charpoly_discr_ne_zero_hermitianLebesgue (N : ℕ) :
    ∀ᵐ (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ∂hermitianLebesgue N,
      ((B : Matrix (Fin N) (Fin N) ℂ)).charpoly.discr ≠ 0 := by
  let x₀ : Fin N × Fin N → ℝ := fun p ↦ if p.1 = p.2 then (p.1 : ℝ) else 0
  have hP_ne : MvPolynomial.eval (fun p ↦ (x₀ p : ℂ)) (hermDiscrPoly N) ≠ 0 := by
    rw [eval_hermDiscrPoly]
    have hdiag : ((hermitianCoordinates N).symm x₀ : Matrix (Fin N) (Fin N) ℂ) =
        Matrix.diagonal fun i : Fin N ↦ (i : ℂ) := by
      ext i j; simp only [coe_hermitianCoordinates_symm_apply, x₀, Matrix.diagonal_apply]
      rcases lt_trichotomy i j with h | rfl | h <;>
        [simp [h, h.ne, h.ne']; simp; simp [h.ne, h.ne', h.not_gt]]
    rw [hdiag, Matrix.charpoly_diagonal, Polynomial.discr_prod_X_sub_C]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    exact pow_ne_zero 2 (sub_ne_zero.mpr fun heq ↦
      (Finset.mem_Ioi.mp hj).ne' (Fin.ext (Nat.cast_injective heq).symm))
  have hre_or_im : partMvPoly Complex.reCLM (hermDiscrPoly N) ≠ 0 ∨
      partMvPoly Complex.imCLM (hermDiscrPoly N) ≠ 0 := by
    by_contra h; push Not at h; apply hP_ne; apply Complex.ext
    · change Complex.reCLM _ = 0
      rw [← eval_partMvPoly Complex.reCLM Complex.re_mul_ofReal (hermDiscrPoly N) x₀, h.1, map_zero]
    · change Complex.imCLM _ = 0
      rw [← eval_partMvPoly Complex.imCLM Complex.im_mul_ofReal (hermDiscrPoly N) x₀, h.2, map_zero]
  have hnull_x : volume {x : Fin N × Fin N → ℝ |
      (((hermitianCoordinates N).symm x : Matrix (Fin N) (Fin N) ℂ)).charpoly.discr = 0} = 0 := by
    rcases hre_or_im with hre | him
    · refine measure_mono_null (fun x hx ↦ ?_) (MvPolynomial.volume_setOfPred_eval_eq_zero _ hre)
      simp only [mem_ofPred_eq] at hx ⊢
      rw [eval_partMvPoly Complex.reCLM Complex.re_mul_ofReal, eval_hermDiscrPoly, hx, map_zero]
    · refine measure_mono_null (fun x hx ↦ ?_) (MvPolynomial.volume_setOfPred_eval_eq_zero _ him)
      simp only [mem_ofPred_eq] at hx ⊢
      rw [eval_partMvPoly Complex.imCLM Complex.im_mul_ofReal, eval_hermDiscrPoly, hx, map_zero]
  have hmeas_discr : Measurable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
      ((B : Matrix (Fin N) (Fin N) ℂ)).charpoly.discr) := by
    have heq : (fun B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
          ((B : Matrix (Fin N) (Fin N) ℂ)).charpoly.discr) = fun B ↦
        Complex.ofReal (MvPolynomial.eval (hermitianCoordinates N B)
          (partMvPoly Complex.reCLM (hermDiscrPoly N))) +
        Complex.I * Complex.ofReal (MvPolynomial.eval (hermitianCoordinates N B)
          (partMvPoly Complex.imCLM (hermDiscrPoly N))) := by
      ext B; have hsym := (hermitianCoordinates N).symm_apply_apply B
      rw [eval_partMvPoly Complex.reCLM Complex.re_mul_ofReal,
        eval_partMvPoly Complex.imCLM Complex.im_mul_ofReal, eval_hermDiscrPoly, hsym]
      apply Complex.ext <;> simp
    rw [heq]
    have hm1 := (MvPolynomial.measurable_eval
      (partMvPoly Complex.reCLM (hermDiscrPoly N))).comp
        (hermitianCoordinates N).continuous.measurable
    have hm2 := (MvPolynomial.measurable_eval
      (partMvPoly Complex.imCLM (hermDiscrPoly N))).comp
        (hermitianCoordinates N).continuous.measurable
    exact (Complex.continuous_ofReal.measurable.comp hm1).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm2))
  have hae_x : ∀ᵐ x ∂(volume : Measure (Fin N × Fin N → ℝ)),
      (((hermitianCoordinates N).symm x : Matrix (Fin N) (Fin N) ℂ)).charpoly.discr ≠ 0 :=
    compl_mem_ae_iff.mpr (by simpa [Set.compl_ofPred] using hnull_x)
  have hmeas_set : MeasurableSet
      {B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) |
        ((B : Matrix (Fin N) (Fin N) ℂ)).charpoly.discr ≠ 0} :=
    (hmeas_discr (measurableSet_singleton 0)).compl
  exact (ae_map_iff (hermitianCoordinates N).symm.continuous.measurable.aemeasurable
    hmeas_set).mpr hae_x

/-- For almost every `N × N` Hermitian matrix under `hermitianLebesgue N`, its ordered real
eigenvalues `eigenvalues₀` are strictly distinct (`Function.Injective`). -/
theorem ae_injective_eigenvalues₀_hermitianLebesgue (N : ℕ) :
    ∀ᵐ (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ∂hermitianLebesgue N,
      Function.Injective
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr B.2).eigenvalues₀ := by
  filter_upwards [ae_charpoly_discr_ne_zero_hermitianLebesgue N] with B hB
  let hA : (B : Matrix (Fin N) (Fin N) ℂ).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr B.2
  have hprod : (B : Matrix (Fin N) (Fin N) ℂ).charpoly =
      ∏ i : Fin (Fintype.card (Fin N)), (Polynomial.X - Polynomial.C (hA.eigenvalues₀ i : ℂ)) := by
    have h1 := (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
      (Matrix.charpoly_monic (B : Matrix (Fin N) (Fin N) ℂ))
      IsAlgClosed.card_roots_eq_natDegree).symm
    rw [hA.roots_charpoly_eq_eigenvalues₀] at h1
    rw [h1, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [hprod, Polynomial.discr_prod_X_sub_C] at hB
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso; exact (Finset.prod_ne_zero_iff.mp ((Finset.prod_ne_zero_iff.mp hB) i
      (Finset.mem_univ i))) j (Finset.mem_Ioi.mpr hlt)
      (by rw [hij, sub_self, zero_pow two_ne_zero])
  · rfl
  · exfalso; exact (Finset.prod_ne_zero_iff.mp ((Finset.prod_ne_zero_iff.mp hB) j
      (Finset.mem_univ j))) i (Finset.mem_Ioi.mpr hgt)
      (by rw [hij, sub_self, zero_pow two_ne_zero])

end UnitaryAndSpectrum

end HermitianMatrix

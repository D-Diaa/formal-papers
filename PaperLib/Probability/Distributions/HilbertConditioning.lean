/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.HilbertGaussian
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Finite-Rank Linear-Functional Conditioning of Hilbert-Space Gaussian Measures

This module develops finite-rank linear-functional conditioning for Borel Gaussian measures
`ProbabilityTheory.hilbertGaussian m C` on separable real Hilbert spaces `H`. Given a finite
family `L : κ → StrongDual ℝ H` of continuous linear observation functionals, a prior covariance
operator `C : H →L[ℝ] H`, and an observation-noise covariance matrix `R : Matrix κ κ ℝ`:

1. **Riesz representatives, observation map, and Gram matrix**: `hilbertObsRep L i` is the Riesz
   representative of `L i`, `hilbertObsMap C L` sends `α : κ → ℝ` to
   `∑ i, α i • C (hilbertObsRep L i)`, and `hilbertObsGram C L` is the observation covariance
   matrix `G_{i j} = L i (C (hilbertObsRep L j))`, which is symmetric whenever `C` is symmetric
   and positive semidefinite whenever `C` is positive.
2. **Conditional covariance operator**: `hilbertCondCovOp C L R` subtracts the finite-rank
   Moore–Penrose Schur update built from `(hilbertObsGram C L + R).covariancePseudoInverse` from
   `C`. It is self-adjoint, positive when `C.IsPositive` and `R.PosSemidef`, trace-class when `C`
   is trace-class, and recovers the ordinary inverse when `hilbertObsGram C L + R` is positive
   definite.
3. **Conditional mean, measure, Markov kernel, and disintegration**: `hilbertCondMean m C L R g`,
   `hilbertCondMeasure m C L R g` (`hilbertGaussian (hilbertCondMean m C L R g)
   (hilbertCondCovOp C L R)`), and the Markov kernel `hilbertCondKernel m C L R` identify the
   regular conditional distribution `condDistrib` of `X ~ hilbertGaussian m C` given
   `Y = (L i X + ε i)_i` (both with independent noise `ε ~ multivariateGaussian 0 R` and noiseless
   `R = 0`), establish posterior residual independence, and validate prior-plus-noise sampling.
4. **Infinite-dimensional and sharpness witnesses**: an explicit infinite-dimensional witness on
   `ℓ²(ℕ, ℝ)` with `hilbertBasisDiagCLM` and eigenvalues `(n + 1 : ℝ)⁻¹ ^ 2`, and a sharpness
   witness on `ℓ²(ℕ, ℝ)` showing `hilbertCondCovOp` fails `IsPositive` when `R` is not positive
   semidefinite.

## Main declarations

- `ProbabilityTheory.hilbertObsRep`, `ProbabilityTheory.hilbertObsMap`,
  `ProbabilityTheory.hilbertObsGram`, `ProbabilityTheory.isSymm_hilbertObsGram`,
  `ProbabilityTheory.posSemidef_hilbertObsGram`.
- `ProbabilityTheory.hilbertCondCovOp`, `ProbabilityTheory.inner_hilbertCondCovOp`,
  `ProbabilityTheory.hilbertCondCovOp_eq_inv_of_posDef`,
  `ProbabilityTheory.isSymmetric_hilbertCondCovOp`,
  `ProbabilityTheory.isSelfAdjoint_hilbertCondCovOp`,
  `ProbabilityTheory.isPositive_hilbertCondCovOp`,
  `ProbabilityTheory.hilbertCondCovOp_mem_traceClass`,
  `ProbabilityTheory.nuclearENorm_hilbertCondCovOp_lt_top`.
- `ProbabilityTheory.hilbertCondMean`, `ProbabilityTheory.hilbertCondMeasure`,
  `ProbabilityTheory.instIsGaussianHilbertCondMeasure`,
  `ProbabilityTheory.integral_hilbertCondMeasure`,
  `ProbabilityTheory.centeredCovarianceOperator_hilbertCondMeasure`,
  `ProbabilityTheory.hilbertCondKernel`.
- `ProbabilityTheory.indepFun_hilbertCondResidual`,
  `ProbabilityTheory.indepFun_hilbertCondResidual_hilbertGaussian`,
  `ProbabilityTheory.hasLaw_hilbertCondSample`,
  `ProbabilityTheory.hasLaw_hilbertCondSample_prod`,
  `ProbabilityTheory.map_hilbertCondSample_prod`,
  `ProbabilityTheory.condDistrib_hilbertGaussian_add_noise`,
  `ProbabilityTheory.condDistrib_hilbertGaussian`.
- `ProbabilityTheory.exists_hilbertCondMeasure_l2Nat`,
  `ProbabilityTheory.exists_not_isPositive_hilbertCondCovOp_neg_noise`.
-/

public section

open Filter Finset MeasureTheory InnerProductSpace ContinuousLinearMap Complex
open scoped ENNReal NNReal Topology RealInnerProductSpace lp ProbabilityTheory MatrixOrder
  Matrix

namespace ProbabilityTheory

/-! ### Observation Riesz representatives, observation map, and Gram matrix -/

section HilbertObsRep

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Riesz representative in `H` of the `i`-th continuous linear observation functional `L i`. -/
noncomputable def hilbertObsRep (L : κ → StrongDual ℝ H) (i : κ) : H :=
  (InnerProductSpace.toDual ℝ H).symm (L i)

theorem hilbertObsRep_def (L : κ → StrongDual ℝ H) (i : κ) :
    hilbertObsRep L i = (InnerProductSpace.toDual ℝ H).symm (L i) := (rfl)

/-- Fundamental inner-product identity `⟪hilbertObsRep L i, x⟫_ℝ = L i x`. -/
@[simp, grind =]
theorem inner_hilbertObsRep (L : κ → StrongDual ℝ H) (i : κ) (x : H) :
    ⟪hilbertObsRep L i, x⟫_ℝ = L i x :=
  InnerProductSpace.toDual_symm_apply

end HilbertObsRep

section HilbertObsMapAndGram

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Finite-rank observation map `(κ → ℝ) →L[ℝ] H` sending
`α ↦ ∑ i, α i • C (hilbertObsRep L i)`. -/
noncomputable def hilbertObsMap [Fintype κ] (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H) :
    (κ → ℝ) →L[ℝ] H :=
  ∑ i : κ, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) i).smulRight
    (C (hilbertObsRep L i))

theorem hilbertObsMap_def [Fintype κ] (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H) :
    hilbertObsMap C L =
      ∑ i : κ, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) i).smulRight
        (C (hilbertObsRep L i)) := (rfl)

/-- Pointwise evaluation of `hilbertObsMap C L`. -/
@[simp, grind =]
theorem hilbertObsMap_apply [Fintype κ] (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H)
    (α : κ → ℝ) :
    hilbertObsMap C L α = ∑ i : κ, α i • C (hilbertObsRep L i) := by
  simp [hilbertObsMap_def]

/-- Observation Gram matrix `G_{i j} = L i (C (hilbertObsRep L j))` of finite-rank linear
functionals under a bounded operator `C : H →L[ℝ] H`. -/
noncomputable def hilbertObsGram (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦ L i (C (hilbertObsRep L j))

theorem hilbertObsGram_def (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H) :
    hilbertObsGram C L = Matrix.of fun i j ↦ L i (C (hilbertObsRep L j)) := (rfl)

/-- Entrywise evaluation of `hilbertObsGram C L`. -/
@[simp, grind =]
theorem hilbertObsGram_apply (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H) (i j : κ) :
    hilbertObsGram C L i j = L i (C (hilbertObsRep L j)) := (rfl)

/-- Symmetry of the observation Gram matrix when `C` is symmetric. -/
theorem isSymm_hilbertObsGram {C : H →L[ℝ] H} (L : κ → StrongDual ℝ H)
    (hC : (C : H →ₗ[ℝ] H).IsSymmetric) : (hilbertObsGram C L).IsSymm := by
  ext i j
  calc (hilbertObsGram C L)ᵀ i j = ⟪hilbertObsRep L j, C (hilbertObsRep L i)⟫_ℝ := by simp
    _ = ⟪C (hilbertObsRep L i), hilbertObsRep L j⟫_ℝ := real_inner_comm _ _
    _ = ⟪hilbertObsRep L i, C (hilbertObsRep L j)⟫_ℝ := hC _ _
    _ = hilbertObsGram C L i j := by simp

/-- Positive semidefiniteness of the observation Gram matrix when `C` is positive. -/
theorem posSemidef_hilbertObsGram {C : H →L[ℝ] H} (L : κ → StrongDual ℝ H)
    (hC : C.IsPositive) : (hilbertObsGram C L).PosSemidef := by
  refine ⟨Matrix.isHermitian_iff_isSymm.2 (isSymm_hilbertObsGram L hC.isSymmetric), fun x ↦ ?_⟩
  let u : H := ∑ i ∈ x.support, x i • hilbertObsRep L i
  have hquad :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * hilbertObsGram C L i j * xj) =
        ⟪u, C u⟫_ℝ := by
    simp only [Finsupp.sum, u, inner_sum, map_sum, sum_inner, inner_smul_left, inner_smul_right,
      map_smul, RCLike.conj_to_real, star_trivial, hilbertObsGram_apply, ← inner_hilbertObsRep,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]
  exact hC.inner_nonneg_right u

end HilbertObsMapAndGram

/-! ### Conditional covariance operator and conditional mean -/

section HilbertCondCovOpHelpers

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Fintype κ]

private theorem inner_operator_sum_hilbertObsRep {C : H →L[ℝ] H}
    (hC : (C : H →ₗ[ℝ] H).IsSymmetric) (L : κ → StrongDual ℝ H) (x : H) (α : κ → ℝ) :
    ⟪C x, ∑ i : κ, α i • hilbertObsRep L i⟫_ℝ = α ⬝ᵥ fun i ↦ ⟪C (hilbertObsRep L i), x⟫_ℝ := by
  simp only [inner_sum, inner_smul_right, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ⟪C x, hilbertObsRep L i⟫_ℝ = ⟪C (hilbertObsRep L i), x⟫_ℝ :=
    (hC x (hilbertObsRep L i)).trans (real_inner_comm _ _)
  rw [h1, mul_comm]

private theorem inner_sum_hilbertObsRep_left {C : H →L[ℝ] H} (L : κ → StrongDual ℝ H)
    (α : κ → ℝ) (y : H) :
    ⟪C (∑ i : κ, α i • hilbertObsRep L i), y⟫_ℝ = α ⬝ᵥ fun i ↦ ⟪C (hilbertObsRep L i), y⟫_ℝ := by
  simp only [map_sum, map_smul, sum_inner, inner_smul_left, RCLike.conj_to_real, dotProduct]

private theorem inner_sum_hilbertObsRep_operator_sum {C : H →L[ℝ] H}
    (hC : (C : H →ₗ[ℝ] H).IsSymmetric) (L : κ → StrongDual ℝ H) (α β : κ → ℝ) :
    ⟪C (∑ i : κ, α i • hilbertObsRep L i), ∑ j : κ, β j • hilbertObsRep L j⟫_ℝ =
      α ⬝ᵥ (hilbertObsGram C L *ᵥ β) := by
  rw [map_sum, sum_inner]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, inner_smul_left, RCLike.conj_to_real, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right]
  have hij : ⟪C (hilbertObsRep L i), hilbertObsRep L j⟫_ℝ = hilbertObsGram C L i j :=
    (hC (hilbertObsRep L i) (hilbertObsRep L j)).trans (by simp)
  rw [hij]; ring

private theorem dotProduct_mulVec_covariancePseudoInverse_mul_self [DecidableEq κ]
    (S : Matrix κ κ ℝ) (v w : κ → ℝ) :
    (S.covariancePseudoInverse *ᵥ v) ⬝ᵥ (S *ᵥ (S.covariancePseudoInverse *ᵥ w)) =
      (S.covariancePseudoInverse *ᵥ w) ⬝ᵥ v := by
  let P := S.covariancePseudoInverse
  have hPT : Pᵀ = P := (Matrix.posSemidef_covariancePseudoInverse S).isHermitian.isSymm.eq
  calc (P *ᵥ v) ⬝ᵥ (S *ᵥ (P *ᵥ w))
      = (S *ᵥ (P *ᵥ w)) ⬝ᵥ (P *ᵥ v) := dotProduct_comm _ _
    _ = ((S *ᵥ (P *ᵥ w)) ᵥ* P) ⬝ᵥ v := Matrix.dotProduct_mulVec _ P v
    _ = (Pᵀ *ᵥ (S *ᵥ (P *ᵥ w))) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = ((P * S * P) *ᵥ w) ⬝ᵥ v := by rw [hPT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = (P *ᵥ w) ⬝ᵥ v := by rw [Matrix.covariancePseudoInverse_mul_self_mul S]

private theorem dotProduct_mulVec_covariancePseudoInverse_comm [DecidableEq κ]
    (S : Matrix κ κ ℝ) (v w : κ → ℝ) :
    (S.covariancePseudoInverse *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (S.covariancePseudoInverse *ᵥ w) := by
  let P := S.covariancePseudoInverse
  have hPT : Pᵀ = P := (Matrix.posSemidef_covariancePseudoInverse S).isHermitian.isSymm.eq
  calc (P *ᵥ v) ⬝ᵥ w = w ⬝ᵥ (P *ᵥ v) := dotProduct_comm _ _
    _ = (w ᵥ* P) ⬝ᵥ v := Matrix.dotProduct_mulVec _ P v
    _ = (Pᵀ *ᵥ w) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = (P *ᵥ w) ⬝ᵥ v := by rw [hPT]
    _ = v ⬝ᵥ (P *ᵥ w) := dotProduct_comm _ _

end HilbertCondCovOpHelpers

section HilbertCondCovOp

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Fintype κ] [DecidableEq κ]

/-- Conditional covariance operator `hilbertCondCovOp C L R : H →L[ℝ] H` obtained by subtracting
the finite-rank generalized Schur update built from
`(hilbertObsGram C L + R).covariancePseudoInverse` from `C`. -/
noncomputable def hilbertCondCovOp (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H)
    (R : Matrix κ κ ℝ) : H →L[ℝ] H :=
  C - ∑ i : κ, ∑ j : κ, (hilbertObsGram C L + R).covariancePseudoInverse i j •
    ((innerSL ℝ (C (hilbertObsRep L j))).smulRight (C (hilbertObsRep L i)))

theorem hilbertCondCovOp_def (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H) (R : Matrix κ κ ℝ) :
    hilbertCondCovOp C L R =
      C - ∑ i : κ, ∑ j : κ, (hilbertObsGram C L + R).covariancePseudoInverse i j •
        ((innerSL ℝ (C (hilbertObsRep L j))).smulRight (C (hilbertObsRep L i))) := (rfl)

/-- Pointwise evaluation of `hilbertCondCovOp C L R`. -/
@[simp, grind =]
theorem hilbertCondCovOp_apply (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H) (R : Matrix κ κ ℝ)
    (x : H) :
    hilbertCondCovOp C L R x =
      C x - hilbertObsMap C L
        ((hilbertObsGram C L + R).covariancePseudoInverse *ᵥ
          fun j ↦ ⟪C (hilbertObsRep L j), x⟫_ℝ) := by
  rw [hilbertCondCovOp_def, sub_apply, sum_apply, hilbertObsMap_apply]
  congr 1
  simp only [sum_apply, smul_apply, smulRight_apply, innerSL_apply_apply, Matrix.mulVec,
    dotProduct, Finset.sum_smul, smul_smul]

/-- Bilinear-form evaluation of `hilbertCondCovOp C L R`. -/
theorem inner_hilbertCondCovOp (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H) (R : Matrix κ κ ℝ)
    (x y : H) :
    ⟪hilbertCondCovOp C L R x, y⟫_ℝ =
      ⟪C x, y⟫_ℝ - (fun j ↦ ⟪C (hilbertObsRep L j), x⟫_ℝ) ⬝ᵥ
        ((hilbertObsGram C L + R).covariancePseudoInverse *ᵥ
          (fun i ↦ ⟪C (hilbertObsRep L i), y⟫_ℝ)) := by
  rw [hilbertCondCovOp_apply, inner_sub_left, hilbertObsMap_apply, sum_inner]
  congr 1
  rw [← dotProduct_mulVec_covariancePseudoInverse_comm]
  simp only [inner_smul_left, RCLike.conj_to_real, dotProduct]

/-- When `hilbertObsGram C L + R` is positive definite, `hilbertCondCovOp C L R` reduces to the
ordinary-inverse Schur complement formula. -/
theorem hilbertCondCovOp_eq_inv_of_posDef (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H)
    {R : Matrix κ κ ℝ} (hS : (hilbertObsGram C L + R).PosDef) :
    hilbertCondCovOp C L R =
      C - ∑ i : κ, ∑ j : κ, (hilbertObsGram C L + R)⁻¹ i j •
        ((innerSL ℝ (C (hilbertObsRep L j))).smulRight (C (hilbertObsRep L i))) := by
  rw [hilbertCondCovOp_def, Matrix.covariancePseudoInverse_of_posDef hS]

/-- `hilbertCondCovOp C L R` is symmetric whenever `C` is symmetric. -/
theorem isSymmetric_hilbertCondCovOp {C : H →L[ℝ] H} (L : κ → StrongDual ℝ H) (R : Matrix κ κ ℝ)
    (hC : (C : H →ₗ[ℝ] H).IsSymmetric) :
    (hilbertCondCovOp C L R : H →ₗ[ℝ] H).IsSymmetric := fun x y ↦ by
  change ⟪hilbertCondCovOp C L R x, y⟫_ℝ = ⟪x, hilbertCondCovOp C L R y⟫_ℝ
  rw [inner_hilbertCondCovOp]
  nth_rw 2 [real_inner_comm]
  rw [inner_hilbertCondCovOp,
    show ⟪C x, y⟫_ℝ = ⟪C y, x⟫_ℝ from (hC x y).trans (real_inner_comm _ _),
    ← dotProduct_mulVec_covariancePseudoInverse_comm, dotProduct_comm]

/-- `hilbertCondCovOp C L R` is self-adjoint whenever `C` is self-adjoint. -/
theorem isSelfAdjoint_hilbertCondCovOp {C : H →L[ℝ] H} (L : κ → StrongDual ℝ H)
    (R : Matrix κ κ ℝ) (hC : IsSelfAdjoint C) : IsSelfAdjoint (hilbertCondCovOp C L R) :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2
    (isSymmetric_hilbertCondCovOp L R ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).1 hC))

/-- **Positivity of the conditional covariance operator.** Whenever `C : H →L[ℝ] H` is positive
and `R : Matrix κ κ ℝ` is positive semidefinite, `hilbertCondCovOp C L R` is positive. -/
theorem isPositive_hilbertCondCovOp {C : H →L[ℝ] H} (L : κ → StrongDual ℝ H) {R : Matrix κ κ ℝ}
    (hC : C.IsPositive) (hR : R.PosSemidef) : (hilbertCondCovOp C L R).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨isSymmetric_hilbertCondCovOp L R hC.isSymmetric, fun x ↦ ?_⟩
  let S : Matrix κ κ ℝ := hilbertObsGram C L + R
  let v : κ → ℝ := fun j ↦ ⟪C (hilbertObsRep L j), x⟫_ℝ
  let α : κ → ℝ := S.covariancePseudoInverse *ᵥ v
  let u : H := ∑ i : κ, α i • hilbertObsRep L i
  let y : H := x - u
  have hP_quad : α ⬝ᵥ (S *ᵥ α) = v ⬝ᵥ α :=
    (dotProduct_mulVec_covariancePseudoInverse_mul_self S v v).trans (dotProduct_comm _ _)
  have hS_split : α ⬝ᵥ (S *ᵥ α) = α ⬝ᵥ (hilbertObsGram C L *ᵥ α) + α ⬝ᵥ (R *ᵥ α) := by
    simp [S, Matrix.add_mulVec, dotProduct_add]
  have hCyy : ⟪C y, y⟫_ℝ = ⟪C x, x⟫_ℝ - 2 * (v ⬝ᵥ α) + α ⬝ᵥ (hilbertObsGram C L *ᵥ α) := by
    dsimp only [y, u]
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_operator_sum_hilbertObsRep hC.isSymmetric L x α,
      inner_sum_hilbertObsRep_left L α x,
      inner_sum_hilbertObsRep_operator_sum hC.isSymmetric L α α, dotProduct_comm α v]
    change ⟪C x, x⟫_ℝ - v ⬝ᵥ α - (v ⬝ᵥ α - α ⬝ᵥ (hilbertObsGram C L *ᵥ α)) = _
    ring
  have hCy_y : ⟪C y, y⟫_ℝ + α ⬝ᵥ (R *ᵥ α) = ⟪hilbertCondCovOp C L R x, x⟫_ℝ := by
    rw [inner_hilbertCondCovOp]
    change ⟪C y, y⟫_ℝ + α ⬝ᵥ (R *ᵥ α) = ⟪C x, x⟫_ℝ - v ⬝ᵥ α
    linarith
  rw [← hCy_y]
  exact add_nonneg (hC.inner_nonneg_left y)
    (by simpa [star_trivial] using hR.dotProduct_mulVec_nonneg α)

/-- Trace-class membership of the conditional covariance operator whenever `C` is trace-class. -/
theorem hilbertCondCovOp_mem_traceClass {C : H →L[ℝ] H} (L : κ → StrongDual ℝ H)
    (R : Matrix κ κ ℝ)
    (hC : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    hilbertCondCovOp C L R ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
  rw [hilbertCondCovOp_def]
  refine Submodule.sub_mem _ hC (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ ?_)
  simpa only [InnerProductSpace.rankOne_def] using
    ContinuousLinearMap.rankOne_mem_traceClass (C (hilbertObsRep L i)) (C (hilbertObsRep L j))

/-- Finiteness of the singular-value nuclear gauge of `hilbertCondCovOp C L R` when `C` is
trace-class. -/
theorem nuclearENorm_hilbertCondCovOp_lt_top {C : H →L[ℝ] H} (L : κ → StrongDual ℝ H)
    (R : Matrix κ κ ℝ)
    (hC : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    (hilbertCondCovOp C L R).nuclearENorm < ∞ := by
  have hmem := hilbertCondCovOp_mem_traceClass L R hC
  rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass] at hmem

/-- Conditional mean `m_{L, R}(g)` of a Hilbert-space Gaussian prior `N(m, C)` given linear
observations `L_i(X) + ε_i = g_i` with noise covariance `R`. -/
noncomputable def hilbertCondMean (m : H) (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H)
    (R : Matrix κ κ ℝ) (g : κ → ℝ) : H :=
  m + hilbertObsMap C L
    ((hilbertObsGram C L + R).covariancePseudoInverse *ᵥ fun i ↦ g i - L i m)

theorem hilbertCondMean_def (m : H) (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H)
    (R : Matrix κ κ ℝ) (g : κ → ℝ) :
    hilbertCondMean m C L R g =
      m + hilbertObsMap C L
        ((hilbertObsGram C L + R).covariancePseudoInverse *ᵥ fun i ↦ g i - L i m) := (rfl)

/-- At the prior mean observation `i ↦ L i m`, the conditional mean equals `m`. -/
@[simp]
theorem hilbertCondMean_apply_eval (m : H) (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H)
    (R : Matrix κ κ ℝ) :
    hilbertCondMean m C L R (fun i ↦ L i m) = m := by
  rw [hilbertCondMean_def,
    show (fun i : κ ↦ L i m - L i m) = 0 from funext fun _ ↦ sub_self _,
    Matrix.mulVec_zero, map_zero, add_zero]

/-- When `hilbertObsGram C L + R` is positive definite, `hilbertCondMean` uses the ordinary
matrix inverse. -/
theorem hilbertCondMean_eq_inv_of_posDef (m : H) (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H)
    {R : Matrix κ κ ℝ} (hS : (hilbertObsGram C L + R).PosDef) (g : κ → ℝ) :
    hilbertCondMean m C L R g =
      m + hilbertObsMap C L ((hilbertObsGram C L + R)⁻¹ *ᵥ fun i ↦ g i - L i m) := by
  rw [hilbertCondMean_def, Matrix.covariancePseudoInverse_of_posDef hS]

@[fun_prop]
private theorem continuous_hilbertCondMean (m : H) (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H)
    (R : Matrix κ κ ℝ) : Continuous (hilbertCondMean m C L R) := by
  have hfun : hilbertCondMean m C L R = fun g : κ → ℝ ↦
      m + ∑ i : κ, (((hilbertObsGram C L + R).covariancePseudoInverse *ᵥ
        fun j ↦ g j - L j m) i) • C (hilbertObsRep L i) := by
    ext g; simp [hilbertCondMean_def]
  rw [hfun]
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

end HilbertCondCovOp

/-! ### Conditional Gaussian measure and Markov kernel -/

section HilbertCondMeasure

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [Fintype κ] [DecidableEq κ]

/-- Translating a centered Hilbert-space Gaussian measure `hilbertGaussian 0 C` by `m` yields
`hilbertGaussian m C` unconditionally. -/
theorem hilbertGaussian_eq_map_const_add (m : H) (C : H →L[ℝ] H) :
    hilbertGaussian m C = (hilbertGaussian 0 C).map (fun w ↦ m + w) := by
  by_cases h : C.IsPositive ∧ C.nuclearENorm < ∞
  · have htc :
        C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
      rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass]
      exact h.2
    refine IsGaussian.ext_centeredCovarianceOperator ?_ ?_
    · rw [integral_id_hilbertGaussian]
      change m = ∫ x, x ∂(hilbertGaussian 0 C).map (fun w ↦ m + w)
      rw [integral_map (by fun_prop) (by fun_prop)]
      change m = ∫ w, m + id w ∂hilbertGaussian 0 C
      rw [integral_add (integrable_const m) IsGaussian.integrable_id,
        integral_const, probReal_univ, one_smul, integral_id_hilbertGaussian, add_zero]
    · rw [centeredCovarianceOperator_hilbertGaussian m h.1 htc]
      calc C = centeredCovarianceOperator (hilbertGaussian 0 C) :=
          (centeredCovarianceOperator_hilbertGaussian 0 h.1 htc).symm
        _ = centeredCovarianceOperator ((hilbertGaussian 0 C).map (fun w ↦ m + w)) := by
          rw [centeredCovarianceOperator_eq_iff, covarianceBilin_map_const_add]
  · rw [hilbertGaussian_of_not m h, hilbertGaussian_of_not 0 h,
      Measure.map_dirac' (by fun_prop), add_zero]

/-- Conditional Gaussian Borel probability measure on `H` with mean `hilbertCondMean m C L R g`
and covariance operator `hilbertCondCovOp C L R`. -/
noncomputable def hilbertCondMeasure (m : H) (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H)
    (R : Matrix κ κ ℝ) (g : κ → ℝ) : Measure H :=
  hilbertGaussian (hilbertCondMean m C L R g) (hilbertCondCovOp C L R)

theorem hilbertCondMeasure_def (m : H) (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H)
    (R : Matrix κ κ ℝ) (g : κ → ℝ) :
    hilbertCondMeasure m C L R g =
      hilbertGaussian (hilbertCondMean m C L R g) (hilbertCondCovOp C L R) := (rfl)

/-- `hilbertCondMeasure m C L R g` is a Gaussian Borel probability measure unconditionally. -/
instance instIsGaussianHilbertCondMeasure (m : H) (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H)
    (R : Matrix κ κ ℝ) (g : κ → ℝ) : IsGaussian (hilbertCondMeasure m C L R g) := by
  rw [hilbertCondMeasure_def]; infer_instance

/-- The Bochner mean of `hilbertCondMeasure m C L R g` equals `hilbertCondMean m C L R g`. -/
@[simp, grind =]
theorem integral_hilbertCondMeasure (m : H) (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H)
    (R : Matrix κ κ ℝ) (g : κ → ℝ) :
    ∫ x, x ∂hilbertCondMeasure m C L R g = hilbertCondMean m C L R g := by
  rw [hilbertCondMeasure_def, integral_hilbertGaussian]

/-- The centered covariance operator of `hilbertCondMeasure m C L R g` equals
`hilbertCondCovOp C L R` whenever `C` is positive trace-class and `R` is positive semidefinite. -/
@[simp, grind =]
theorem centeredCovarianceOperator_hilbertCondMeasure (m : H) {C : H →L[ℝ] H}
    (L : κ → StrongDual ℝ H) {R : Matrix κ κ ℝ} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hR : R.PosSemidef) (g : κ → ℝ) :
    centeredCovarianceOperator (hilbertCondMeasure m C L R g) = hilbertCondCovOp C L R := by
  rw [hilbertCondMeasure_def]
  exact centeredCovarianceOperator_hilbertGaussian _
    (isPositive_hilbertCondCovOp L hC_pos hR) (hilbertCondCovOp_mem_traceClass L R hC_tc)

/-- Measurability of the conditional Gaussian measure `g ↦ hilbertCondMeasure m C L R g`. -/
theorem measurable_hilbertCondMeasure (m : H) (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H)
    (R : Matrix κ κ ℝ) : Measurable (fun g : κ → ℝ ↦ hilbertCondMeasure m C L R g) := by
  rw [Measure.measurable_measure]
  intro s hs
  have hmeq (g : κ → ℝ) : hilbertCondMeasure m C L R g s =
      (hilbertGaussian 0 (hilbertCondCovOp C L R))
        (Prod.mk g ⁻¹' {q : (κ → ℝ) × H | hilbertCondMean m C L R q.1 + q.2 ∈ s}) := by
    rw [hilbertCondMeasure_def,
      hilbertGaussian_eq_map_const_add (hilbertCondMean m C L R g) (hilbertCondCovOp C L R),
      Measure.map_apply (by fun_prop) hs]
    rfl
  simp_rw [hmeq]
  exact measurable_measure_prodMk_left (hs.preimage (by fun_prop))

/-- Conditional Gaussian Markov kernel `(κ → ℝ) ↝ H` evaluating to
`hilbertCondMeasure m C L R g` at every observation vector `g : κ → ℝ`. -/
noncomputable def hilbertCondKernel (m : H) (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H)
    (R : Matrix κ κ ℝ) : Kernel (κ → ℝ) H where
  toFun g := hilbertCondMeasure m C L R g
  measurable' := measurable_hilbertCondMeasure m C L R

theorem hilbertCondKernel_def (m : H) (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H)
    (R : Matrix κ κ ℝ) :
    hilbertCondKernel m C L R =
      ⟨fun g ↦ hilbertCondMeasure m C L R g, measurable_hilbertCondMeasure m C L R⟩ := (rfl)

/-- Pointwise evaluation of `hilbertCondKernel m C L R`. -/
@[simp, grind =]
theorem hilbertCondKernel_apply (m : H) (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H)
    (R : Matrix κ κ ℝ) (g : κ → ℝ) :
    hilbertCondKernel m C L R g = hilbertCondMeasure m C L R g := (rfl)

/-- `hilbertCondKernel m C L R` is a Markov kernel unconditionally. -/
instance instIsMarkovKernelHilbertCondKernel (m : H) (C : H →L[ℝ] H)
    (L : κ → StrongDual ℝ H) (R : Matrix κ κ ℝ) :
    IsMarkovKernel (hilbertCondKernel m C L R) where
  isProbabilityMeasure g := by rw [hilbertCondKernel_apply]; infer_instance

end HilbertCondMeasure

/-! ### Posterior residual independence, disintegration, and prior-plus-noise sampling -/

section DisintegrationHelpers

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def obsPiCLM (L : κ → StrongDual ℝ H) : H →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi L

private noncomputable def obsNoiseEucCLM (L : κ → StrongDual ℝ H) :
    H × EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ↦ ℝ)).symm.toContinuousLinearMap ∘L
    (obsPiCLM L ∘L ContinuousLinearMap.fst ℝ H (EuclideanSpace ℝ κ) +
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ↦ ℝ)).toContinuousLinearMap ∘L
        ContinuousLinearMap.snd ℝ H (EuclideanSpace ℝ κ))

private theorem obsNoiseEucCLM_apply (L : κ → StrongDual ℝ H) (z : H)
    (e : EuclideanSpace ℝ κ) :
    obsNoiseEucCLM L (z, e) = WithLp.toLp 2 (fun i ↦ L i z + e i) := rfl

private theorem inner_obsNoiseEucCLM_eq [CompleteSpace H] [Fintype κ] (L : κ → StrongDual ℝ H)
    (α : EuclideanSpace ℝ κ) (z : H) (e : EuclideanSpace ℝ κ) :
    ⟪α, obsNoiseEucCLM L (z, e)⟫_ℝ =
      ⟪∑ i : κ, α i • hilbertObsRep L i, z⟫_ℝ + ⟪α, e⟫_ℝ := by
  simp only [obsNoiseEucCLM_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    sum_inner, inner_smul_left, inner_hilbertObsRep]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem cov_sub_add_indepFun' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [MeasurableSpace E₁] [OpensMeasurableSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [MeasurableSpace E₂] [OpensMeasurableSpace E₂] {Z : Ω → E₁} {ε : Ω → E₂}
    (hZε : IndepFun Z ε P) (fA fB : E₁ →L[ℝ] ℝ) (gA gB : E₂ →L[ℝ] ℝ)
    (mA₁ : MemLp (fun ω ↦ fA (Z ω)) 2 P) (mA₂ : MemLp (fun ω ↦ gA (ε ω)) 2 P)
    (mB₁ : MemLp (fun ω ↦ fB (Z ω)) 2 P) (mB₂ : MemLp (fun ω ↦ gB (ε ω)) 2 P) :
    cov[fun ω ↦ fA (Z ω) - gA (ε ω), fun ω ↦ fB (Z ω) + gB (ε ω); P] =
      cov[fun ω ↦ fA (Z ω), fun ω ↦ fB (Z ω); P] -
        cov[fun ω ↦ gA (ε ω), fun ω ↦ gB (ε ω); P] := by
  have hc1 : cov[fun ω ↦ fA (Z ω), fun ω ↦ gB (ε ω); P] = 0 :=
    (hZε.comp fA.continuous.measurable gB.continuous.measurable).covariance_eq_zero mA₁ mB₂
  have hc2 : cov[fun ω ↦ gA (ε ω), fun ω ↦ fB (Z ω); P] = 0 :=
    (hZε.symm.comp gA.continuous.measurable fB.continuous.measurable).covariance_eq_zero mA₂ mB₁
  change cov[(fun ω ↦ fA (Z ω)) - (fun ω ↦ gA (ε ω)),
    (fun ω ↦ fB (Z ω)) + (fun ω ↦ gB (ε ω)); P] = _
  rw [covariance_sub_left mA₁ mA₂ (mB₁.add mB₂),
    covariance_add_right mA₁ mB₁ mB₂, covariance_add_right mA₂ mB₁ mB₂, hc1, hc2]
  ring

private theorem cov_sub_sub_indepFun' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [MeasurableSpace E₁] [OpensMeasurableSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [MeasurableSpace E₂] [OpensMeasurableSpace E₂] {Z : Ω → E₁} {ε : Ω → E₂}
    (hZε : IndepFun Z ε P) (fA fB : E₁ →L[ℝ] ℝ) (gA gB : E₂ →L[ℝ] ℝ)
    (mA₁ : MemLp (fun ω ↦ fA (Z ω)) 2 P) (mA₂ : MemLp (fun ω ↦ gA (ε ω)) 2 P)
    (mB₁ : MemLp (fun ω ↦ fB (Z ω)) 2 P) (mB₂ : MemLp (fun ω ↦ gB (ε ω)) 2 P) :
    cov[fun ω ↦ fA (Z ω) - gA (ε ω), fun ω ↦ fB (Z ω) - gB (ε ω); P] =
      cov[fun ω ↦ fA (Z ω), fun ω ↦ fB (Z ω); P] +
        cov[fun ω ↦ gA (ε ω), fun ω ↦ gB (ε ω); P] := by
  have hc1 : cov[fun ω ↦ fA (Z ω), fun ω ↦ gB (ε ω); P] = 0 :=
    (hZε.comp fA.continuous.measurable gB.continuous.measurable).covariance_eq_zero mA₁ mB₂
  have hc2 : cov[fun ω ↦ gA (ε ω), fun ω ↦ fB (Z ω); P] = 0 :=
    (hZε.symm.comp gA.continuous.measurable fB.continuous.measurable).covariance_eq_zero mA₂ mB₁
  change cov[(fun ω ↦ fA (Z ω)) - (fun ω ↦ gA (ε ω)),
    (fun ω ↦ fB (Z ω)) - (fun ω ↦ gB (ε ω)); P] = _
  rw [covariance_sub_sub mA₁ mA₂ mB₁ mB₂, hc1, hc2]
  ring

end DisintegrationHelpers

section DisintegrationAndSampling

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Fintype κ] [DecidableEq κ]

private theorem hilbertObsGram_add_mul_covariancePseudoInverse_mulVec_eq
    {C : H →L[ℝ] H} (L : κ → StrongDual ℝ H) {R : Matrix κ κ ℝ}
    (hC : C.IsPositive) (hR : R.PosSemidef) (x : H) :
    (hilbertObsGram C L + R) *ᵥ
        ((hilbertObsGram C L + R).covariancePseudoInverse *ᵥ
          fun j ↦ ⟪C (hilbertObsRep L j), x⟫_ℝ) =
      fun j ↦ ⟪C (hilbertObsRep L j), x⟫_ℝ := by
  let S : Matrix κ κ ℝ := hilbertObsGram C L + R
  let P : Matrix κ κ ℝ := S.covariancePseudoInverse
  let v : κ → ℝ := fun j ↦ ⟪C (hilbertObsRep L j), x⟫_ℝ
  let B : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℝ :=
    Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ ⟪C x, x⟫_ℝ)
      (Matrix.of fun (_ : Unit) j ↦ v j) (Matrix.of fun i (_ : Unit) ↦ v i) S
  have hS_symm : S.IsSymm :=
    (isSymm_hilbertObsGram L hC.isSymmetric).add (Matrix.isHermitian_iff_isSymm.1 hR.isHermitian)
  have hB_herm : B.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext (i | i) (j | j) <;> simp only [B, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply]
    exact hS_symm.apply i j
  have hB_psd : B.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hB_herm fun z ↦ ?_
    let t : ℝ := z (Sum.inl ())
    let γ : κ → ℝ := fun i ↦ z (Sum.inr i)
    let w : H := t • x + ∑ i : κ, γ i • hilbertObsRep L i
    have hS_split : γ ⬝ᵥ (S *ᵥ γ) = γ ⬝ᵥ (hilbertObsGram C L *ᵥ γ) + γ ⬝ᵥ (R *ᵥ γ) := by
      simp [S, Matrix.add_mulVec, dotProduct_add]
    have hCww : ⟪C w, w⟫_ℝ = t ^ 2 * ⟪C x, x⟫_ℝ + 2 * t * (γ ⬝ᵥ v) +
        γ ⬝ᵥ (hilbertObsGram C L *ᵥ γ) := by
      simp only [w, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real]
      rw [inner_operator_sum_hilbertObsRep hC.isSymmetric L x γ,
        inner_sum_hilbertObsRep_left L γ x,
        inner_sum_hilbertObsRep_operator_sum hC.isSymmetric L γ γ]
      dsimp only [v]; ring
    have hquad : star z ⬝ᵥ (B *ᵥ z) =
        t ^ 2 * ⟪C x, x⟫_ℝ + 2 * t * (γ ⬝ᵥ v) + γ ⬝ᵥ (S *ᵥ γ) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, star_trivial, B, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, t, γ, mul_add, Finset.mul_sum]
      have hs1 : (∑ i : κ, z (Sum.inl default) * (v i * z (Sum.inr i))) =
          z (Sum.inl ()) * ∑ i : κ, z (Sum.inr i) * v i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hs2 : (∑ i : κ, z (Sum.inr i) * (v i * z (Sum.inl default))) =
          z (Sum.inl ()) * ∑ i : κ, z (Sum.inr i) * v i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hs3 : (∑ i : κ, (z (Sum.inr i) * (v i * z (Sum.inl default)) +
          ∑ j : κ, z (Sum.inr i) * (S i j * z (Sum.inr j)))) =
          (∑ i : κ, z (Sum.inr i) * (v i * z (Sum.inl default))) +
            ∑ i : κ, ∑ j : κ, z (Sum.inr i) * (S i j * z (Sum.inr j)) :=
        Finset.sum_add_distrib
      have hs4 : (∑ i : κ, 2 * z (Sum.inl ()) * (z (Sum.inr i) * v i)) =
          2 * z (Sum.inl ()) * ∑ i : κ, z (Sum.inr i) * v i :=
        (Finset.mul_sum _ _ _).symm
      rw [hs1, hs3, hs2, hs4]
      ring
    have hCw : ⟪C w, w⟫_ℝ + γ ⬝ᵥ (R *ᵥ γ) = star z ⬝ᵥ (B *ᵥ z) := by linarith
    rw [← hCw]
    exact add_nonneg (hC.inner_nonneg_left w)
      (by simpa [star_trivial] using hR.dotProduct_mulVec_nonneg γ)
  have hblock := hB_psd.toBlocks₁₂_mul_covariancePseudoInverse_mul
  rw [Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₂] at hblock
  have hPsym : P.IsHermitian := (Matrix.posSemidef_covariancePseudoInverse S).isHermitian
  ext j
  have hj := congrFun (congrFun hblock ()) j
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul] at hj
  calc (S *ᵥ (P *ᵥ v)) j = ∑ k : κ, S j k * ∑ i : κ, P k i * v i := rfl
    _ = ∑ k : κ, ∑ i : κ, v i * P i k * S k j := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hSjk : S j k = S k j := hS_symm.apply k j
        have hPki : P k i = P i k := by simpa [star_trivial] using hPsym.apply i k
        rw [hSjk, hPki]; ring
    _ = v j := hj

private noncomputable def condResidualCLM (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H)
    (R : Matrix κ κ ℝ) : H × EuclideanSpace ℝ κ →L[ℝ] H :=
  ContinuousLinearMap.fst ℝ H (EuclideanSpace ℝ κ) -
    hilbertObsMap C L ∘L
      ((hilbertObsGram C L + R).covariancePseudoInverse.mulVecLin.toContinuousLinearMap ∘L
        (obsPiCLM L ∘L ContinuousLinearMap.fst ℝ H (EuclideanSpace ℝ κ) +
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ↦ ℝ)).toContinuousLinearMap ∘L
            ContinuousLinearMap.snd ℝ H (EuclideanSpace ℝ κ)))

private theorem condResidualCLM_apply (C : H →L[ℝ] H) (L : κ → StrongDual ℝ H)
    (R : Matrix κ κ ℝ) (z : H) (e : EuclideanSpace ℝ κ) :
    condResidualCLM C L R (z, e) =
      z - hilbertObsMap C L
        ((hilbertObsGram C L + R).covariancePseudoInverse *ᵥ fun i ↦ L i z + e i) := rfl

private theorem inner_condResidualCLM_eq {C : H →L[ℝ] H} (L : κ → StrongDual ℝ H)
    (R : Matrix κ κ ℝ) (x z : H) (e : EuclideanSpace ℝ κ) :
    let v : κ → ℝ := fun j ↦ ⟪C (hilbertObsRep L j), x⟫_ℝ
    let β : κ → ℝ := (hilbertObsGram C L + R).covariancePseudoInverse *ᵥ v
    ⟪x, condResidualCLM C L R (z, e)⟫_ℝ =
      ⟪x - ∑ i : κ, β i • hilbertObsRep L i, z⟫_ℝ - ⟪WithLp.toLp 2 β, e⟫_ℝ := by
  intro v β
  rw [condResidualCLM_apply, inner_sub_right, hilbertObsMap_apply, inner_sum]
  simp_rw [inner_smul_right]
  rw [show (∑ i : κ, ((hilbertObsGram C L + R).covariancePseudoInverse *ᵥ
        fun j ↦ L j z + e j) i * ⟪x, C (hilbertObsRep L i)⟫_ℝ) =
      ∑ i : κ, ((hilbertObsGram C L + R).covariancePseudoInverse *ᵥ
        fun j ↦ L j z + e j) i * v i from
    Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]]
  have hdot : (∑ j : κ, ((hilbertObsGram C L + R).covariancePseudoInverse *ᵥ
      fun i ↦ L i z + e i) j * v j) = ∑ i : κ, β i * (L i z + e i) := by
    have hcomm := dotProduct_mulVec_covariancePseudoInverse_comm (hilbertObsGram C L + R)
      (fun i ↦ L i z + e i) v
    rw [dotProduct_comm] at hcomm
    simpa only [dotProduct, mul_comm] using hcomm
  rw [hdot, inner_sub_left, sum_inner]
  simp only [inner_smul_left, inner_hilbertObsRep, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [← sub_sub]
  congr 1; congr 1
  ext i; exact mul_comm _ _

variable [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

private theorem cov_inner_hilbertGaussian_zero {C : H →L[ℝ] H}
    (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → H}
    (hZ : HasLaw Z (hilbertGaussian 0 C) P) (a b : H) :
    cov[fun ω ↦ ⟪a, Z ω⟫_ℝ, fun ω ↦ ⟪b, Z ω⟫_ℝ; P] = ⟪C a, b⟫_ℝ := by
  have h1 : cov[fun ω ↦ ⟪a, Z ω⟫_ℝ, fun ω ↦ ⟪b, Z ω⟫_ℝ; P] =
      cov[fun z : H ↦ ⟪a, z⟫_ℝ, fun z : H ↦ ⟪b, z⟫_ℝ; hilbertGaussian 0 C] := by
    rw [← hZ.map_eq, covariance_map_fun]
    · exact (continuous_const.inner continuous_id).measurable.aestronglyMeasurable
    · exact (continuous_const.inner continuous_id).measurable.aestronglyMeasurable
    · exact hZ.aemeasurable
  rw [h1, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    ← inner_centeredCovarianceOperator,
    centeredCovarianceOperator_hilbertGaussian 0 hC_pos hC_tc]

private theorem cov_inner_multivariateGaussian_zero {R : Matrix κ κ ℝ} (hR : R.PosSemidef)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → EuclideanSpace ℝ κ}
    (hε : HasLaw ε (multivariateGaussian 0 R) P) (α β : EuclideanSpace ℝ κ) :
    cov[fun ω ↦ ⟪α, ε ω⟫_ℝ, fun ω ↦ ⟪β, ε ω⟫_ℝ; P] = α.ofLp ⬝ᵥ (R *ᵥ β.ofLp) := by
  have h1 : cov[fun ω ↦ ⟪α, ε ω⟫_ℝ, fun ω ↦ ⟪β, ε ω⟫_ℝ; P] =
      cov[fun e : EuclideanSpace ℝ κ ↦ ⟪α, e⟫_ℝ,
        fun e : EuclideanSpace ℝ κ ↦ ⟪β, e⟫_ℝ; multivariateGaussian 0 R] := by
    rw [← hε.map_eq, covariance_map_fun]
    · exact (continuous_const.inner continuous_id).measurable.aestronglyMeasurable
    · exact (continuous_const.inner continuous_id).measurable.aestronglyMeasurable
    · exact hε.aemeasurable
  rw [h1, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_multivariateGaussian hR]

private theorem cov_condResidualCLM_obsNoiseEucCLM_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {C : H →L[ℝ] H}
    (L : κ → StrongDual ℝ H) {R : Matrix κ κ ℝ} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hR : R.PosSemidef) {Z : Ω → H} {ε : Ω → EuclideanSpace ℝ κ}
    (hZ : HasLaw Z (hilbertGaussian 0 C) P) (hε : HasLaw ε (multivariateGaussian 0 R) P)
    (hZε : IndepFun Z ε P) (x : H) (α : EuclideanSpace ℝ κ) :
    cov[fun ω ↦ ⟪x, condResidualCLM C L R (Z ω, ε ω)⟫_ℝ,
      fun ω ↦ ⟪α, obsNoiseEucCLM L (Z ω, ε ω)⟫_ℝ; P] = 0 := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let v : κ → ℝ := fun j ↦ ⟪C (hilbertObsRep L j), x⟫_ℝ
  let β : κ → ℝ := (hilbertObsGram C L + R).covariancePseudoInverse *ᵥ v
  let u : H := ∑ i : κ, β i • hilbertObsRep L i
  let w : H := ∑ i : κ, α i • hilbertObsRep L i
  have h1 : (fun ω ↦ ⟪x, condResidualCLM C L R (Z ω, ε ω)⟫_ℝ) =
      fun ω ↦ ⟪x - u, Z ω⟫_ℝ - ⟪WithLp.toLp 2 β, ε ω⟫_ℝ := by
    ext ω; exact inner_condResidualCLM_eq L R x (Z ω) (ε ω)
  have h2 : (fun ω ↦ ⟪α, obsNoiseEucCLM L (Z ω, ε ω)⟫_ℝ) =
      fun ω ↦ ⟪w, Z ω⟫_ℝ + ⟪α, ε ω⟫_ℝ := by
    ext ω; exact inner_obsNoiseEucCLM_eq L α (Z ω) (ε ω)
  rw [h1, h2]
  have hcov := cov_sub_add_indepFun' hZε
    (innerSL ℝ (x - u)) (innerSL ℝ w) (innerSL ℝ (WithLp.toLp 2 β)) (innerSL ℝ α)
    (hZ.hasGaussianLaw.map_fun (innerSL ℝ (x - u))).memLp_two
    (hε.hasGaussianLaw.map_fun (innerSL ℝ (WithLp.toLp 2 β))).memLp_two
    (hZ.hasGaussianLaw.map_fun (innerSL ℝ w)).memLp_two
    (hε.hasGaussianLaw.map_fun (innerSL ℝ α)).memLp_two
  simp only [innerSL_apply_apply] at hcov
  rw [hcov, cov_inner_hilbertGaussian_zero hC_pos hC_tc hZ,
    cov_inner_multivariateGaussian_zero hR hε]
  have hCxw : ⟪C x, w⟫_ℝ = α.ofLp ⬝ᵥ v :=
    inner_operator_sum_hilbertObsRep hC_pos.isSymmetric L x α.ofLp
  have hCuw : ⟪C u, w⟫_ℝ = α.ofLp ⬝ᵥ (hilbertObsGram C L *ᵥ β) := by
    have huw : ⟪C u, w⟫_ℝ = ⟪C w, u⟫_ℝ := (hC_pos.isSymmetric u w).trans (real_inner_comm _ _)
    rw [huw]
    exact inner_sum_hilbertObsRep_operator_sum hC_pos.isSymmetric L α.ofLp β
  have hRsym : (WithLp.toLp 2 β).ofLp ⬝ᵥ (R *ᵥ α.ofLp) = α.ofLp ⬝ᵥ (R *ᵥ β) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hRij : R j i = R i j := by simpa [star_trivial] using hR.isHermitian.apply i j
    rw [hRij]; ring
  rw [map_sub, inner_sub_left, hCxw, hCuw, hRsym,
    show α.ofLp ⬝ᵥ v - α.ofLp ⬝ᵥ (hilbertObsGram C L *ᵥ β) - α.ofLp ⬝ᵥ (R *ᵥ β) =
      α.ofLp ⬝ᵥ (v - (hilbertObsGram C L + R) *ᵥ β) by
      simp [Matrix.add_mulVec, dotProduct_sub, dotProduct_add]; ring,
    hilbertObsGram_add_mul_covariancePseudoInverse_mulVec_eq L hC_pos hR x, sub_self,
    dotProduct_zero]

private theorem cov_condResidualCLM_condResidualCLM
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {C : H →L[ℝ] H}
    (L : κ → StrongDual ℝ H) {R : Matrix κ κ ℝ} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hR : R.PosSemidef) {Z : Ω → H} {ε : Ω → EuclideanSpace ℝ κ}
    (hZ : HasLaw Z (hilbertGaussian 0 C) P) (hε : HasLaw ε (multivariateGaussian 0 R) P)
    (hZε : IndepFun Z ε P) (x y : H) :
    cov[fun ω ↦ ⟪x, condResidualCLM C L R (Z ω, ε ω)⟫_ℝ,
      fun ω ↦ ⟪y, condResidualCLM C L R (Z ω, ε ω)⟫_ℝ; P] =
      ⟪hilbertCondCovOp C L R x, y⟫_ℝ := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let S : Matrix κ κ ℝ := hilbertObsGram C L + R
  let v_x : κ → ℝ := fun j ↦ ⟪C (hilbertObsRep L j), x⟫_ℝ
  let v_y : κ → ℝ := fun j ↦ ⟪C (hilbertObsRep L j), y⟫_ℝ
  let β_x : κ → ℝ := S.covariancePseudoInverse *ᵥ v_x
  let β_y : κ → ℝ := S.covariancePseudoInverse *ᵥ v_y
  let u_x : H := ∑ i : κ, β_x i • hilbertObsRep L i
  let u_y : H := ∑ i : κ, β_y i • hilbertObsRep L i
  have h1 : (fun ω ↦ ⟪x, condResidualCLM C L R (Z ω, ε ω)⟫_ℝ) =
      fun ω ↦ ⟪x - u_x, Z ω⟫_ℝ - ⟪WithLp.toLp 2 β_x, ε ω⟫_ℝ := by
    ext ω; exact inner_condResidualCLM_eq L R x (Z ω) (ε ω)
  have h2 : (fun ω ↦ ⟪y, condResidualCLM C L R (Z ω, ε ω)⟫_ℝ) =
      fun ω ↦ ⟪y - u_y, Z ω⟫_ℝ - ⟪WithLp.toLp 2 β_y, ε ω⟫_ℝ := by
    ext ω; exact inner_condResidualCLM_eq L R y (Z ω) (ε ω)
  rw [h1, h2]
  have hcov := cov_sub_sub_indepFun' hZε
    (innerSL ℝ (x - u_x)) (innerSL ℝ (y - u_y))
    (innerSL ℝ (WithLp.toLp 2 β_x)) (innerSL ℝ (WithLp.toLp 2 β_y))
    (hZ.hasGaussianLaw.map_fun (innerSL ℝ (x - u_x))).memLp_two
    (hε.hasGaussianLaw.map_fun (innerSL ℝ (WithLp.toLp 2 β_x))).memLp_two
    (hZ.hasGaussianLaw.map_fun (innerSL ℝ (y - u_y))).memLp_two
    (hε.hasGaussianLaw.map_fun (innerSL ℝ (WithLp.toLp 2 β_y))).memLp_two
  simp only [innerSL_apply_apply] at hcov
  rw [hcov, cov_inner_hilbertGaussian_zero hC_pos hC_tc hZ,
    cov_inner_multivariateGaussian_zero hR hε]
  have hP_quad : β_x ⬝ᵥ (S *ᵥ β_y) = β_y ⬝ᵥ v_x :=
    dotProduct_mulVec_covariancePseudoInverse_mul_self S v_x v_y
  have hS_split : β_x ⬝ᵥ (S *ᵥ β_y) = β_x ⬝ᵥ (hilbertObsGram C L *ᵥ β_y) + β_x ⬝ᵥ (R *ᵥ β_y) := by
    simp [S, Matrix.add_mulVec, dotProduct_add]
  have hbx_vy : β_x ⬝ᵥ v_y = v_x ⬝ᵥ β_y :=
    dotProduct_mulVec_covariancePseudoInverse_comm S v_x v_y
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_operator_sum_hilbertObsRep hC_pos.isSymmetric L x β_y,
    inner_sum_hilbertObsRep_left L β_x y,
    inner_sum_hilbertObsRep_operator_sum hC_pos.isSymmetric L β_x β_y,
    inner_hilbertCondCovOp]
  change ⟪C x, y⟫_ℝ - β_y ⬝ᵥ v_x - (β_x ⬝ᵥ v_y - β_x ⬝ᵥ (hilbertObsGram C L *ᵥ β_y)) +
      β_x ⬝ᵥ (R *ᵥ β_y) = ⟪C x, y⟫_ℝ - v_x ⬝ᵥ β_y
  linarith

private theorem integral_prod_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C : H →L[ℝ] H} {R : Matrix κ κ ℝ} {Z : Ω → H} {ε : Ω → EuclideanSpace ℝ κ}
    (hZ : HasLaw Z (hilbertGaussian 0 C) P) (hε : HasLaw ε (multivariateGaussian 0 R) P)
    (hint : Integrable (fun ω ↦ (Z ω, ε ω)) P) :
    ∫ ω, (Z ω, ε ω) ∂P = (0, 0) := by
  have h1 := ((ContinuousLinearMap.fst ℝ H (EuclideanSpace ℝ κ)).integral_comp_comm hint).symm
  have h2 := ((ContinuousLinearMap.snd ℝ H (EuclideanSpace ℝ κ)).integral_comp_comm hint).symm
  exact Prod.ext (h1.trans (hZ.integral_eq.trans (integral_hilbertGaussian 0 C)))
    (h2.trans (hε.integral_eq.trans integral_id_multivariateGaussian))

private theorem hasLaw_condResidualCLM
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {C : H →L[ℝ] H}
    (L : κ → StrongDual ℝ H) {R : Matrix κ κ ℝ} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hR : R.PosSemidef) {Z : Ω → H} {ε : Ω → EuclideanSpace ℝ κ}
    (hZ : HasLaw Z (hilbertGaussian 0 C) P) (hε : HasLaw ε (multivariateGaussian 0 R) P)
    (hZε : IndepFun Z ε P) :
    HasLaw (fun ω ↦ condResidualCLM C L R (Z ω, ε ω))
      (hilbertGaussian 0 (hilbertCondCovOp C L R)) P := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hpair_gauss : HasGaussianLaw (fun ω ↦ (Z ω, ε ω)) P :=
    hZε.hasGaussianLaw hZ.hasGaussianLaw hε.hasGaussianLaw
  have hW_gauss : HasGaussianLaw (fun ω ↦ condResidualCLM C L R (Z ω, ε ω)) P :=
    hpair_gauss.map_fun (condResidualCLM C L R)
  have hW_isGauss : IsGaussian (P.map fun ω ↦ condResidualCLM C L R (Z ω, ε ω)) :=
    hW_gauss.isGaussian_map
  refine ⟨hW_gauss.aemeasurable, IsGaussian.ext_centeredCovarianceOperator ?_ ?_⟩
  · rw [integral_id_hilbertGaussian]
    change ∫ x, x ∂(P.map fun ω ↦ condResidualCLM C L R (Z ω, ε ω)) = 0
    rw [integral_map hW_gauss.aemeasurable (by fun_prop),
      (condResidualCLM C L R).integral_comp_comm hpair_gauss.integrable,
      integral_prod_eq_zero hZ hε hpair_gauss.integrable]
    exact map_zero (condResidualCLM C L R)
  · rw [centeredCovarianceOperator_hilbertGaussian 0 (isPositive_hilbertCondCovOp L hC_pos hR)
      (hilbertCondCovOp_mem_traceClass L R hC_tc)]
    ext x; refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_centeredCovarianceOperator, covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covariance_map_fun (by fun_prop) (by fun_prop) hW_gauss.aemeasurable]
    exact cov_condResidualCLM_condResidualCLM L hC_pos hC_tc hR hZ hε hZε x y

/-- **Independence of the posterior residual and noisy linear observations.** For independent
`Z ~ hilbertGaussian 0 C` and `ε ~ multivariateGaussian 0 R`, the posterior residual
`Z - hilbertObsMap C L ((hilbertObsGram C L + R).covariancePseudoInverse *ᵥ (L · Z + ε ·))` is
independent of the observation vector `i ↦ L i Z + ε i`. -/
theorem indepFun_hilbertCondResidual
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {C : H →L[ℝ] H}
    (L : κ → StrongDual ℝ H) {R : Matrix κ κ ℝ} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hR : R.PosSemidef) {Z : Ω → H} {ε : Ω → EuclideanSpace ℝ κ}
    (hZ : HasLaw Z (hilbertGaussian 0 C) P) (hε : HasLaw ε (multivariateGaussian 0 R) P)
    (hZε : IndepFun Z ε P) :
    IndepFun
      (fun ω ↦ Z ω - hilbertObsMap C L
        ((hilbertObsGram C L + R).covariancePseudoInverse *ᵥ fun i ↦ L i (Z ω) + ε ω i))
      (fun ω i ↦ L i (Z ω) + ε ω i) P := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hpair_gauss : HasGaussianLaw (fun ω ↦ (Z ω, ε ω)) P :=
    hZε.hasGaussianLaw hZ.hasGaussianLaw hε.hasGaussianLaw
  have hWY_gauss : HasGaussianLaw
      (fun ω ↦ (condResidualCLM C L R (Z ω, ε ω), obsNoiseEucCLM L (Z ω, ε ω))) P :=
    hpair_gauss.map_fun ((condResidualCLM C L R).prod (obsNoiseEucCLM L))
  have hindep_euc : IndepFun (fun ω ↦ condResidualCLM C L R (Z ω, ε ω))
      (fun ω ↦ obsNoiseEucCLM L (Z ω, ε ω)) P :=
    hWY_gauss.indepFun_of_covariance_inner fun x α ↦
      cov_condResidualCLM_obsNoiseEucCLM_eq_zero L hC_pos hC_tc hR hZ hε hZε x α
  exact hindep_euc.comp measurable_id
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ↦ ℝ)).continuous.measurable

/-- **Prior-plus-noise sampling theorem.** For independent `Z ~ hilbertGaussian 0 C` and
`ε ~ multivariateGaussian 0 R`, adding the posterior residual
`Z - hilbertObsMap C L ((hilbertObsGram C L + R).covariancePseudoInverse *ᵥ (L · Z + ε ·))` to
`hilbertCondMean m C L R g` yields a random variable with law `hilbertCondMeasure m C L R g`. -/
theorem hasLaw_hilbertCondSample
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (m : H) {C : H →L[ℝ] H}
    (L : κ → StrongDual ℝ H) {R : Matrix κ κ ℝ} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hR : R.PosSemidef) (g : κ → ℝ) {Z : Ω → H} {ε : Ω → EuclideanSpace ℝ κ}
    (hZ : HasLaw Z (hilbertGaussian 0 C) P) (hε : HasLaw ε (multivariateGaussian 0 R) P)
    (hZε : IndepFun Z ε P) :
    HasLaw
      (fun ω ↦ hilbertCondMean m C L R g + (Z ω - hilbertObsMap C L
        ((hilbertObsGram C L + R).covariancePseudoInverse *ᵥ fun i ↦ L i (Z ω) + ε ω i)))
      (hilbertCondMeasure m C L R g) P := by
  have hW := hasLaw_condResidualCLM L hC_pos hC_tc hR hZ hε hZε
  refine ⟨by fun_prop, ?_⟩
  have hcomp : (fun ω ↦ hilbertCondMean m C L R g + condResidualCLM C L R (Z ω, ε ω)) =
      (fun w : H ↦ hilbertCondMean m C L R g + w) ∘
        fun ω ↦ condResidualCLM C L R (Z ω, ε ω) := rfl
  change P.map (fun ω ↦ hilbertCondMean m C L R g + condResidualCLM C L R (Z ω, ε ω)) = _
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hW.aemeasurable, hW.map_eq,
    ← hilbertGaussian_eq_map_const_add, hilbertCondMeasure_def]

/-- Product-measure form of the prior-plus-noise sampling theorem on
`(hilbertGaussian 0 C).prod (multivariateGaussian 0 R)`. -/
theorem hasLaw_hilbertCondSample_prod (m : H) {C : H →L[ℝ] H}
    (L : κ → StrongDual ℝ H) {R : Matrix κ κ ℝ} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hR : R.PosSemidef) (g : κ → ℝ) :
    HasLaw
      (fun q : H × EuclideanSpace ℝ κ ↦ hilbertCondMean m C L R g + (q.1 - hilbertObsMap C L
        ((hilbertObsGram C L + R).covariancePseudoInverse *ᵥ fun i ↦ L i q.1 + q.2 i)))
      (hilbertCondMeasure m C L R g)
      ((hilbertGaussian 0 C).prod (multivariateGaussian 0 R)) :=
  hasLaw_hilbertCondSample m L hC_pos hC_tc hR g measurePreserving_fst.hasLaw
    measurePreserving_snd.hasLaw
    ((indepFun_iff_hasLaw_prodMk_prod measurePreserving_fst.hasLaw
      measurePreserving_snd.hasLaw).2 HasLaw.id)

/-- Pushforward equality for prior-plus-noise sampling on
`(hilbertGaussian 0 C).prod (multivariateGaussian 0 R)`. -/
theorem map_hilbertCondSample_prod (m : H) {C : H →L[ℝ] H}
    (L : κ → StrongDual ℝ H) {R : Matrix κ κ ℝ} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hR : R.PosSemidef) (g : κ → ℝ) :
    ((hilbertGaussian 0 C).prod (multivariateGaussian 0 R)).map
        (fun q : H × EuclideanSpace ℝ κ ↦ hilbertCondMean m C L R g + (q.1 - hilbertObsMap C L
          ((hilbertObsGram C L + R).covariancePseudoInverse *ᵥ fun i ↦ L i q.1 + q.2 i))) =
      hilbertCondMeasure m C L R g :=
  (hasLaw_hilbertCondSample_prod m L hC_pos hC_tc hR g).map_eq

/-- Joint-law disintegration for noisy observations `Y_i = L_i(m + Z) + ε_i` as a composition
product `(P.map Y) ⊗ₘ hilbertCondKernel m C L R`. -/
theorem map_obs_add_noise_eq_compProd
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (m : H) {C : H →L[ℝ] H}
    (L : κ → StrongDual ℝ H) {R : Matrix κ κ ℝ} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hR : R.PosSemidef) {Z : Ω → H} {ε : Ω → EuclideanSpace ℝ κ}
    (hZ : HasLaw Z (hilbertGaussian 0 C) P) (hε : HasLaw ε (multivariateGaussian 0 R) P)
    (hZε : IndepFun Z ε P) :
    P.map (fun ω ↦ ((fun i ↦ L i (m + Z ω) + ε ω i), m + Z ω)) =
      (P.map fun ω i ↦ L i (m + Z ω) + ε ω i) ⊗ₘ hilbertCondKernel m C L R := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let Y₀ : Ω → κ → ℝ := fun ω i ↦ L i (Z ω) + ε ω i
  let Y : Ω → κ → ℝ := fun ω i ↦ L i (m + Z ω) + ε ω i
  let W : Ω → H := fun ω ↦ condResidualCLM C L R (Z ω, ε ω)
  have hY_eq (ω : Ω) : Y ω = fun i ↦ L i m + Y₀ ω i := by
    ext i; simp only [Y, Y₀, map_add]; ring
  have hX_eq (ω : Ω) : m + Z ω = hilbertCondMean m C L R (Y ω) + W ω := by
    have hdiff : (fun i ↦ Y ω i - L i m) = Y₀ ω := by
      ext i; simp only [hY_eq]; ring
    simp only [W, condResidualCLM_apply, hilbertCondMean_def, hdiff]
    abel
  have hindep_WY : IndepFun W Y P := by
    have h0 := indepFun_hilbertCondResidual L hC_pos hC_tc hR hZ hε hZε
    have hm : Measurable (fun y : κ → ℝ ↦ fun i ↦ L i m + y i) :=
      measurable_pi_iff.2 fun i ↦ measurable_const.add (measurable_pi_apply i)
    exact (h0.comp measurable_id hm).congr
      Filter.EventuallyEq.rfl (ae_of_all _ fun ω ↦ (hY_eq ω).symm)
  have hW_law : HasLaw W (hilbertGaussian 0 (hilbertCondCovOp C L R)) P :=
    hasLaw_condResidualCLM L hC_pos hC_tc hR hZ hε hZε
  have hY_meas : AEMeasurable Y P := by
    rw [show Y = fun ω ↦ (fun i ↦ L i m + Y₀ ω i) from funext hY_eq]
    have hY₀_meas : AEMeasurable Y₀ P :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ↦ ℝ)).continuous.measurable.comp_aemeasurable
        ((obsNoiseEucCLM L).continuous.measurable.comp_aemeasurable
          (hZ.aemeasurable.prodMk hε.aemeasurable))
    exact (measurable_pi_iff.2 fun i ↦
      measurable_const.add (measurable_pi_apply i)).comp_aemeasurable hY₀_meas
  have hY_law : HasLaw Y (P.map Y) P := ⟨hY_meas, rfl⟩
  have hpair_prod : P.map (fun ω ↦ (Y ω, W ω)) =
      (P.map Y).prod (hilbertGaussian 0 (hilbertCondCovOp C L R)) :=
    (hindep_WY.symm.hasLaw_prod hY_law hW_law).map_eq
  let φ : (κ → ℝ) × H → (κ → ℝ) × H := fun q ↦ (q.1, hilbertCondMean m C L R q.1 + q.2)
  have hφ_meas : Measurable φ := by fun_prop
  have hmap_lhs : P.map (fun ω ↦ (Y ω, m + Z ω)) = (P.map (fun ω ↦ (Y ω, W ω))).map φ := by
    rw [AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable
      (hY_meas.prodMk hW_law.aemeasurable)]
    congr 1; funext ω; simp only [Function.comp_apply, φ, hX_eq ω]
  rw [hmap_lhs, hpair_prod]
  ext s hs
  rw [Measure.map_apply hφ_meas hs, Measure.prod_apply (hs.preimage hφ_meas),
    Measure.compProd_apply hs]
  congr with y
  rw [hilbertCondKernel_apply, hilbertCondMeasure_def,
    hilbertGaussian_eq_map_const_add (hilbertCondMean m C L R y) (hilbertCondCovOp C L R),
    Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

/-- **Regular conditional distribution for noisy linear-functional observations.** For independent
`Z ~ hilbertGaussian 0 C` and `ε ~ multivariateGaussian 0 R`, the regular conditional distribution
of `m + Z` given `i ↦ L i (m + Z) + ε i` is almost everywhere `hilbertCondKernel m C L R`. -/
theorem condDistrib_hilbertGaussian_add_noise
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (m : H) {C : H →L[ℝ] H}
    (L : κ → StrongDual ℝ H) {R : Matrix κ κ ℝ} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hR : R.PosSemidef) {Z : Ω → H} {ε : Ω → EuclideanSpace ℝ κ}
    (hZ : HasLaw Z (hilbertGaussian 0 C) P) (hε : HasLaw ε (multivariateGaussian 0 R) P)
    (hZε : IndepFun Z ε P) :
    condDistrib (fun ω ↦ m + Z ω) (fun ω i ↦ L i (m + Z ω) + ε ω i) P =ᵐ[
      P.map fun ω i ↦ L i (m + Z ω) + ε ω i] hilbertCondKernel m C L R := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hZ_meas : AEMeasurable (fun ω ↦ m + Z ω) P :=
    measurable_const_add m |>.comp_aemeasurable hZ.aemeasurable
  have hY_meas : AEMeasurable (fun ω i ↦ L i (m + Z ω) + ε ω i) P := by
    refine aemeasurable_pi_iff.2 fun i ↦ ?_
    have hi1 : AEMeasurable (fun ω ↦ L i (m + Z ω)) P :=
      (L i).continuous.measurable.comp_aemeasurable hZ_meas
    have hi2 : AEMeasurable (fun ω ↦ ε ω i) P :=
      ((measurable_pi_apply i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ↦ ℝ)).continuous.measurable).comp_aemeasurable
        hε.aemeasurable
    exact hi1.add hi2
  exact condDistrib_ae_eq_of_measure_eq_compProd hY_meas hZ_meas
    (map_obs_add_noise_eq_compProd m L hC_pos hC_tc hR hZ hε hZε)

private theorem hasLaw_sub_hilbertGaussian (m : H) (C : H →L[ℝ] H) :
    HasLaw (fun x : H ↦ x - m) (hilbertGaussian 0 C) (hilbertGaussian m C) := by
  refine ⟨by fun_prop, ?_⟩
  nth_rw 1 [hilbertGaussian_eq_map_const_add m C]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

/-- **Posterior residual independence for noiseless observations (`R = 0`).** Under
`hilbertGaussian m C`, the posterior residual `x ↦ x - hilbertCondMean m C L 0 (fun i ↦ L i x)`
is independent of the observation vector `x ↦ (fun i ↦ L i x)`. -/
theorem indepFun_hilbertCondResidual_hilbertGaussian (m : H) {C : H →L[ℝ] H}
    (L : κ → StrongDual ℝ H) (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    IndepFun (fun x : H ↦ x - hilbertCondMean m C L 0 (fun i ↦ L i x))
      (fun x i ↦ L i x) (hilbertGaussian m C) := by
  have hZ := hasLaw_sub_hilbertGaussian m C
  have hε : HasLaw (fun _ : H ↦ (0 : EuclideanSpace ℝ κ))
      (multivariateGaussian 0 (0 : Matrix κ κ ℝ)) (hilbertGaussian m C) :=
    ⟨by fun_prop, by simp [Measure.map_const, TauCeti.Probability.multivariateGaussian_zero_right]⟩
  have h0 := indepFun_hilbertCondResidual L hC_pos hC_tc Matrix.PosSemidef.zero hZ hε
    (indepFun_const_right _ _)
  have h1 := h0.comp measurable_id
    (measurable_pi_iff.2 fun i ↦ measurable_const.add (measurable_pi_apply i) :
      Measurable fun y : κ → ℝ ↦ fun i ↦ L i m + y i)
  refine h1.congr (ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · dsimp only [Function.comp_apply, id_eq]
    have hdiff : (fun i ↦ L i (x - m) + WithLp.ofLp (0 : EuclideanSpace ℝ κ) i) =
        fun i ↦ L i x - L i m := by
      ext i; simp [map_sub]
    rw [hilbertCondMean_def, add_zero, hdiff]; abel
  · ext i; simp only [Function.comp_apply, PiLp.zero_apply, add_zero, map_sub]; ring

/-- Joint-law disintegration for noiseless observations `x ↦ (fun i ↦ L i x)` under
`hilbertGaussian m C`. -/
theorem map_obs_id_hilbertGaussian_eq_compProd (m : H) {C : H →L[ℝ] H}
    (L : κ → StrongDual ℝ H) (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    (hilbertGaussian m C).map (fun x : H ↦ ((fun i ↦ L i x), x)) =
      ((hilbertGaussian m C).map fun x i ↦ L i x) ⊗ₘ hilbertCondKernel m C L 0 := by
  have hZ := hasLaw_sub_hilbertGaussian m C
  have hε : HasLaw (fun _ : H ↦ (0 : EuclideanSpace ℝ κ))
      (multivariateGaussian 0 (0 : Matrix κ κ ℝ)) (hilbertGaussian m C) :=
    ⟨by fun_prop, by simp [Measure.map_const, TauCeti.Probability.multivariateGaussian_zero_right]⟩
  simpa [add_sub_cancel] using map_obs_add_noise_eq_compProd m L hC_pos hC_tc
    Matrix.PosSemidef.zero hZ hε (indepFun_const_right _ _)

/-- **Regular conditional distribution for noiseless linear-functional conditioning.** For a
Hilbert-space Gaussian measure `hilbertGaussian m C`, the regular conditional distribution of the
state given the finite-rank linear observation `x ↦ (fun i ↦ L i x)` agrees almost everywhere with
`hilbertCondKernel m C L 0`. -/
theorem condDistrib_hilbertGaussian (m : H) {C : H →L[ℝ] H} (L : κ → StrongDual ℝ H)
    (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    condDistrib (id : H → H) (fun x : H ↦ fun i ↦ L i x) (hilbertGaussian m C) =ᵐ[
      (hilbertGaussian m C).map fun x i ↦ L i x] hilbertCondKernel m C L 0 := by
  have hX : Measurable (fun x : H ↦ fun i ↦ L i x) :=
    measurable_pi_iff.2 fun i ↦ (L i).continuous.measurable
  exact condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable measurable_id.aemeasurable
    (map_obs_id_hilbertGaussian_eq_compProd m L hC_pos hC_tc)

/-- Marginal multivariate Gaussian law of the noisy linear observation vector
`WithLp.toLp 2 (fun i ↦ L i (m + Z) + ε i)`. -/
theorem hasLaw_obs_hilbertGaussian_add_noise
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (m : H) {C : H →L[ℝ] H}
    (L : κ → StrongDual ℝ H) {R : Matrix κ κ ℝ} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hR : R.PosSemidef) {Z : Ω → H} {ε : Ω → EuclideanSpace ℝ κ}
    (hZ : HasLaw Z (hilbertGaussian 0 C) P) (hε : HasLaw ε (multivariateGaussian 0 R) P)
    (hZε : IndepFun Z ε P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ L i (m + Z ω) + ε ω i))
      (multivariateGaussian (WithLp.toLp 2 (fun i ↦ L i m)) (hilbertObsGram C L + R)) P := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let Y_euc : Ω → EuclideanSpace ℝ κ := fun ω ↦ WithLp.toLp 2 (fun i ↦ L i (m + Z ω) + ε ω i)
  have hY_eq : Y_euc = fun ω ↦ WithLp.toLp 2 (fun i ↦ L i m) + obsNoiseEucCLM L (Z ω, ε ω) := by
    ext ω i; simp [Y_euc, obsNoiseEucCLM_apply, map_add]; ring
  have hpair_gauss : HasGaussianLaw (fun ω ↦ (Z ω, ε ω)) P :=
    hZε.hasGaussianLaw hZ.hasGaussianLaw hε.hasGaussianLaw
  have hY0_gauss : HasGaussianLaw (fun ω ↦ obsNoiseEucCLM L (Z ω, ε ω)) P :=
    hpair_gauss.map_fun (obsNoiseEucCLM L)
  have hY_meas : AEMeasurable Y_euc P := by
    rw [hY_eq]; exact (measurable_const_add _).comp_aemeasurable hY0_gauss.aemeasurable
  have hY_isGauss : IsGaussian (P.map Y_euc) := by
    rw [hY_eq]
    have hcomp : (fun ω ↦ WithLp.toLp 2 (fun i ↦ L i m) + obsNoiseEucCLM L (Z ω, ε ω)) =
        (fun y ↦ WithLp.toLp 2 (fun i ↦ L i m) + y) ∘
          fun ω ↦ obsNoiseEucCLM L (Z ω, ε ω) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY0_gauss.aemeasurable]
    have := hY0_gauss.isGaussian_map
    infer_instance
  refine ⟨hY_meas, IsGaussian.ext ?_ ?_⟩
  · change ∫ x, x ∂P.map Y_euc =
      ∫ x, x ∂multivariateGaussian (WithLp.toLp 2 fun i ↦ L i m) (hilbertObsGram C L + R)
    rw [integral_id_multivariateGaussian, hY_eq]
    have hcomp : (fun ω ↦ WithLp.toLp 2 (fun i ↦ L i m) + obsNoiseEucCLM L (Z ω, ε ω)) =
        (fun y ↦ WithLp.toLp 2 (fun i ↦ L i m) + y) ∘
          fun ω ↦ obsNoiseEucCLM L (Z ω, ε ω) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY0_gauss.aemeasurable]
    have hmap_add : ∫ x : EuclideanSpace ℝ κ, x ∂((P.map fun ω ↦ obsNoiseEucCLM L (Z ω, ε ω)).map
        fun y ↦ WithLp.toLp 2 (fun i ↦ L i m) + y) =
        ∫ y : EuclideanSpace ℝ κ, WithLp.toLp 2 (fun i ↦ L i m) + y ∂
          (P.map fun ω ↦ obsNoiseEucCLM L (Z ω, ε ω)) :=
      integral_map (by fun_prop) (by fun_prop)
    rw [hmap_add, integral_map hY0_gauss.aemeasurable (by fun_prop),
      integral_add (integrable_const _) hY0_gauss.integrable]
    have hmean0 : ∫ ω, obsNoiseEucCLM L (Z ω, ε ω) ∂P = 0 := by
      rw [(obsNoiseEucCLM L).integral_comp_comm hpair_gauss.integrable,
        integral_prod_eq_zero hZ hε hpair_gauss.integrable]
      exact map_zero (obsNoiseEucCLM L)
    rw [hmean0, integral_const, probReal_univ, one_smul, add_zero]
  · have hS : (hilbertObsGram C L + R).PosSemidef :=
      (posSemidef_hilbertObsGram L hC_pos).add hR
    ext α β
    rw [covarianceBilin_multivariateGaussian hS,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covariance_map_fun (by fun_prop) (by fun_prop) hY_meas]
    have hinner (γ : EuclideanSpace ℝ κ) (ω : Ω) :
        ⟪γ, Y_euc ω⟫_ℝ = ⟪γ, WithLp.toLp 2 (fun i ↦ L i m)⟫_ℝ +
          (⟪∑ i : κ, γ i • hilbertObsRep L i, Z ω⟫_ℝ + ⟪γ, ε ω⟫_ℝ) := by
      rw [hY_eq, inner_add_right, inner_obsNoiseEucCLM_eq]
    have hc1 (ω_x ω_y : EuclideanSpace ℝ κ) :
        cov[fun ω ↦ ⟪ω_x, Y_euc ω⟫_ℝ, fun ω ↦ ⟪ω_y, Y_euc ω⟫_ℝ; P] =
          cov[fun ω ↦ ⟪∑ i : κ, ω_x i • hilbertObsRep L i, Z ω⟫_ℝ,
            fun ω ↦ ⟪∑ i : κ, ω_y i • hilbertObsRep L i, Z ω⟫_ℝ; P] +
          cov[fun ω ↦ ⟪ω_x, ε ω⟫_ℝ, fun ω ↦ ⟪ω_y, ε ω⟫_ℝ; P] := by
      let w_x := ∑ i : κ, ω_x i • hilbertObsRep L i
      let w_y := ∑ i : κ, ω_y i • hilbertObsRep L i
      have hfx : (fun ω ↦ ⟪ω_x, Y_euc ω⟫_ℝ) =
          fun ω ↦ ⟪ω_x, WithLp.toLp 2 (fun i ↦ L i m)⟫_ℝ + (⟪w_x, Z ω⟫_ℝ + ⟪ω_x, ε ω⟫_ℝ) :=
        funext (hinner ω_x)
      have hfy : (fun ω ↦ ⟪ω_y, Y_euc ω⟫_ℝ) =
          fun ω ↦ ⟪ω_y, WithLp.toLp 2 (fun i ↦ L i m)⟫_ℝ + (⟪w_y, Z ω⟫_ℝ + ⟪ω_y, ε ω⟫_ℝ) :=
        funext (hinner ω_y)
      have mZ1 : MemLp (fun ω ↦ ⟪w_x, Z ω⟫_ℝ) 2 P :=
        (hZ.hasGaussianLaw.map_fun (innerSL ℝ w_x)).memLp_two
      have mZ2 : MemLp (fun ω ↦ ⟪w_y, Z ω⟫_ℝ) 2 P :=
        (hZ.hasGaussianLaw.map_fun (innerSL ℝ w_y)).memLp_two
      have mE1 : MemLp (fun ω ↦ ⟪ω_x, ε ω⟫_ℝ) 2 P :=
        (hε.hasGaussianLaw.map_fun (innerSL ℝ ω_x)).memLp_two
      have mE2 : MemLp (fun ω ↦ ⟪ω_y, ε ω⟫_ℝ) 2 P :=
        (hε.hasGaussianLaw.map_fun (innerSL ℝ ω_y)).memLp_two
      have hcZE : cov[fun ω ↦ ⟪w_x, Z ω⟫_ℝ, fun ω ↦ ⟪ω_y, ε ω⟫_ℝ; P] = 0 :=
        (hZε.comp (innerSL ℝ w_x).continuous.measurable
          (innerSL ℝ ω_y).continuous.measurable).covariance_eq_zero mZ1 mE2
      have hcEZ : cov[fun ω ↦ ⟪ω_x, ε ω⟫_ℝ, fun ω ↦ ⟪w_y, Z ω⟫_ℝ; P] = 0 :=
        (hZε.symm.comp (innerSL ℝ ω_x).continuous.measurable
          (innerSL ℝ w_y).continuous.measurable).covariance_eq_zero mE1 mZ2
      have hZx : Integrable (fun ω ↦ ⟪w_x, Z ω⟫_ℝ + ⟪ω_x, ε ω⟫_ℝ) P :=
        (mZ1.add mE1).integrable one_le_two
      have hZy : Integrable (fun ω ↦ ⟪w_y, Z ω⟫_ℝ + ⟪ω_y, ε ω⟫_ℝ) P :=
        (mZ2.add mE2).integrable one_le_two
      rw [hfx, hfy, covariance_const_add_left hZx, covariance_const_add_right hZy]
      change cov[(fun ω ↦ ⟪w_x, Z ω⟫_ℝ) + (fun ω ↦ ⟪ω_x, ε ω⟫_ℝ),
        (fun ω ↦ ⟪w_y, Z ω⟫_ℝ) + (fun ω ↦ ⟪ω_y, ε ω⟫_ℝ); P] = _
      rw [covariance_add_left mZ1 mE1 (mZ2.add mE2),
        covariance_add_right mZ1 mZ2 mE2, covariance_add_right mE1 mZ2 mE2, hcZE, hcEZ]
      ring
    rw [hc1 α β, cov_inner_hilbertGaussian_zero hC_pos hC_tc hZ,
      cov_inner_multivariateGaussian_zero hR hε,
      inner_sum_hilbertObsRep_operator_sum hC_pos.isSymmetric L α.ofLp β.ofLp]
    simp only [Matrix.add_mulVec, dotProduct_add]

/-- Marginal multivariate Gaussian law of the noiseless observation vector
`x ↦ WithLp.toLp 2 (fun i ↦ L i x)` under `hilbertGaussian m C`. -/
theorem map_obs_hilbertGaussian (m : H) {C : H →L[ℝ] H} (L : κ → StrongDual ℝ H)
    (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    (hilbertGaussian m C).map (fun x : H ↦ WithLp.toLp 2 (fun i ↦ L i x)) =
      multivariateGaussian (WithLp.toLp 2 (fun i ↦ L i m)) (hilbertObsGram C L) := by
  have hZ := hasLaw_sub_hilbertGaussian m C
  have hε : HasLaw (fun _ : H ↦ (0 : EuclideanSpace ℝ κ))
      (multivariateGaussian 0 (0 : Matrix κ κ ℝ)) (hilbertGaussian m C) :=
    ⟨by fun_prop, by simp [Measure.map_const, TauCeti.Probability.multivariateGaussian_zero_right]⟩
  have h := (hasLaw_obs_hilbertGaussian_add_noise m L hC_pos hC_tc Matrix.PosSemidef.zero
    hZ hε (indepFun_const_right _ _)).map_eq
  simpa [add_sub_cancel] using h

end DisintegrationAndSampling

/-! ### Positive witness on `ℓ²(ℕ, ℝ)` and negative sharpness witness -/

section Witnesses

private theorem summable_inv_succ_sq :
    Summable fun n : ℕ ↦ |((n : ℝ) + 1)⁻¹ ^ 2| := by
  have h1 : Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℕ) : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.2 (by norm_num)
  have h2 : Summable fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / ((n : ℕ) : ℝ) ^ 2) 1).2 h1
  refine h2.congr fun n ↦ ?_
  rw [abs_of_nonneg (by positivity)]
  push_cast
  rw [one_div, inv_pow]

private noncomputable def l2WitnessBasis : HilbertBasis ℕ ℝ ℓ^2(ℕ, ℝ) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ^2(ℕ, ℝ))

private noncomputable def l2WitnessSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹ ^ 2

private noncomputable def l2WitnessCov : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) :=
  hilbertBasisDiagCLM l2WitnessBasis l2WitnessSeq

private noncomputable def l2WitnessObs : Fin 1 → StrongDual ℝ ℓ^2(ℕ, ℝ) :=
  fun _ ↦ innerSL ℝ (l2WitnessBasis 0)

private theorem l2Witness_properties :
    l2WitnessCov.IsPositive ∧
    l2WitnessCov ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule ∧
    (∀ x : ℓ^2(ℕ, ℝ), l2WitnessObs 0 x = x 0) ∧
    hilbertObsRep l2WitnessObs 0 = l2WitnessBasis 0 ∧
    l2WitnessCov (l2WitnessBasis 0) = l2WitnessBasis 0 ∧
    l2WitnessCov (l2WitnessBasis 1) = (4⁻¹ : ℝ) • l2WitnessBasis 1 ∧
    hilbertObsGram l2WitnessCov l2WitnessObs = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hsum : Summable fun n : ℕ ↦ |l2WitnessSeq n| := summable_inv_succ_sq
  have hbdd : Memℓp l2WitnessSeq ∞ := by
    rw [memℓp_infty_iff]; refine ⟨∑' n, |l2WitnessSeq n|, ?_⟩; rintro _ ⟨n, rfl⟩
    simpa only [Real.norm_eq_abs] using hsum.le_tsum n fun _ _ ↦ abs_nonneg _
  have hpos : l2WitnessCov.IsPositive :=
    isPositive_hilbertBasisDiagCLM l2WitnessBasis fun _ ↦ by dsimp [l2WitnessSeq]; positivity
  have htc : l2WitnessCov ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule :=
    hilbertBasisDiagCLM_mem_traceClass l2WitnessBasis hsum
  have hobs (x : ℓ^2(ℕ, ℝ)) : l2WitnessObs 0 x = x 0 := by
    change ⟪l2WitnessBasis 0, x⟫_ℝ = x 0
    rw [← l2WitnessBasis.repr_apply_apply]; rfl
  have hrep : hilbertObsRep l2WitnessObs 0 = l2WitnessBasis 0 := by
    refine ext_inner_right ℝ fun x ↦ ?_
    rw [inner_hilbertObsRep]; rfl
  have hCb0 : l2WitnessCov (l2WitnessBasis 0) = l2WitnessBasis 0 := by
    rw [l2WitnessCov, hilbertBasisDiagCLM_apply_basis l2WitnessBasis hbdd 0]
    simp [l2WitnessSeq]
  have hCb1 : l2WitnessCov (l2WitnessBasis 1) = (4⁻¹ : ℝ) • l2WitnessBasis 1 := by
    rw [l2WitnessCov, hilbertBasisDiagCLM_apply_basis l2WitnessBasis hbdd 1]
    norm_num [l2WitnessSeq]
  have hgram : hilbertObsGram l2WitnessCov l2WitnessObs = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, hilbertObsGram_apply, hrep, hCb0]
    simp [l2WitnessObs, l2WitnessBasis.orthonormal.1 0]
  exact ⟨hpos, htc, hobs, hrep, hCb0, hCb1, hgram⟩

/-- **Positive infinite-dimensional conditioning witness on `ℓ²(ℕ, ℝ)`.** Using the diagonal
trace-class covariance operator `C = hilbertBasisDiagCLM b (fun n ↦ (n + 1)⁻¹ ^ 2)` on `ℓ²(ℕ, ℝ)`
and observing the first coordinate `L 0 x = x 0` without noise (`R = 0`), the conditional
covariance operator `hilbertCondCovOp C L 0` is positive and trace-class, collapses the observed
mode `lp.single 2 0 1` to `0`, preserves `lp.single 2 1 1` with eigenvalue `4⁻¹`, and
`hilbertCondMeasure` has mean `2 • lp.single 2 0 1` and centered covariance
`hilbertCondCovOp C L 0`. -/
theorem exists_hilbertCondMeasure_l2Nat :
    let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    have : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    ∃ (C : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) (L : Fin 1 → StrongDual ℝ ℓ^2(ℕ, ℝ)),
      C.IsPositive ∧
      C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule ∧
      (∀ x : ℓ^2(ℕ, ℝ), L 0 x = x 0) ∧
      (hilbertCondCovOp C L 0).IsPositive ∧
      hilbertCondCovOp C L 0 ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule ∧
      hilbertCondCovOp C L 0 (lp.single 2 0 (1 : ℝ) : ℓ^2(ℕ, ℝ)) = 0 ∧
      hilbertCondCovOp C L 0 (lp.single 2 1 (1 : ℝ) : ℓ^2(ℕ, ℝ)) =
        (4⁻¹ : ℝ) • (lp.single 2 1 (1 : ℝ) : ℓ^2(ℕ, ℝ)) ∧
      ∫ x, x ∂hilbertCondMeasure 0 C L 0 (fun _ ↦ 2) =
        (2 : ℝ) • (lp.single 2 0 (1 : ℝ) : ℓ^2(ℕ, ℝ)) ∧
      centeredCovarianceOperator (hilbertCondMeasure 0 C L 0 (fun _ ↦ 2)) =
        hilbertCondCovOp C L 0 := by
  let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
  have : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
  obtain ⟨hC_pos, hC_tc, hobs, hrep, hCb0, hCb1, hgram⟩ := l2Witness_properties
  have hb0 : l2WitnessBasis 0 = (lp.single 2 0 (1 : ℝ) : ℓ^2(ℕ, ℝ)) := by
    ext k; change (l2WitnessBasis.repr (l2WitnessBasis 0)) k = _
    simpa [lp.single_apply] using
      congrArg (fun x : ℓ^2(ℕ, ℝ) ↦ x k) (l2WitnessBasis.repr_self 0)
  have hb1 : l2WitnessBasis 1 = (lp.single 2 1 (1 : ℝ) : ℓ^2(ℕ, ℝ)) := by
    ext k; change (l2WitnessBasis.repr (l2WitnessBasis 1)) k = _
    simpa [lp.single_apply] using
      congrArg (fun x : ℓ^2(ℕ, ℝ) ↦ x k) (l2WitnessBasis.repr_self 1)
  have hP : (hilbertObsGram l2WitnessCov l2WitnessObs +
      (0 : Matrix (Fin 1) (Fin 1) ℝ)).covariancePseudoInverse = 1 := by
    rw [hgram, add_zero, Matrix.covariancePseudoInverse_of_posDef Matrix.PosDef.one, inv_one]
  refine ⟨l2WitnessCov, l2WitnessObs, hC_pos, hC_tc, hobs,
    isPositive_hilbertCondCovOp l2WitnessObs hC_pos Matrix.PosSemidef.zero,
    hilbertCondCovOp_mem_traceClass l2WitnessObs 0 hC_tc, ?_, ?_, ?_,
    centeredCovarianceOperator_hilbertCondMeasure 0 l2WitnessObs hC_pos hC_tc
      Matrix.PosSemidef.zero _⟩
  · rw [← hb0, hilbertCondCovOp_apply, hilbertObsMap_apply, hP]
    have h00 : ⟪l2WitnessBasis 0, l2WitnessBasis 0⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, l2WitnessBasis.orthonormal.1 0, one_pow]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hrep, hCb0,
      Matrix.one_mulVec, h00, one_smul, sub_self]
  · rw [← hb1, hilbertCondCovOp_apply, hilbertObsMap_apply, hP]
    have h01 : ⟪l2WitnessBasis 0, l2WitnessBasis 1⟫_ℝ = 0 :=
      l2WitnessBasis.orthonormal.2 (by decide)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hrep, hCb0, hCb1,
      Matrix.one_mulVec, h01, zero_smul, sub_zero]
  · rw [← hb0, integral_hilbertCondMeasure, hilbertCondMean_def, hilbertObsMap_apply, hP]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hrep, hCb0,
      Matrix.one_mulVec, map_zero, sub_zero, zero_add]

/-- **Sharpness witness for noise positive semidefiniteness.** On `ℓ²(ℕ, ℝ)` with the positive
trace-class diagonal covariance `C = hilbertBasisDiagCLM b (fun n ↦ (n + 1)⁻¹ ^ 2)` and
observation `L 0 x = x 0`, choosing `R = -(2⁻¹ : ℝ) • hilbertObsGram C L` satisfies
`(hilbertObsGram C L + R).PosDef` and `¬ R.PosSemidef`, and causes `hilbertCondCovOp C L R` to
fail `ContinuousLinearMap.IsPositive` (`⟪hilbertCondCovOp C L R (b 0), b 0⟫_ℝ = -1 < 0`). -/
theorem exists_not_isPositive_hilbertCondCovOp_neg_noise :
    ∃ (C : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) (L : Fin 1 → StrongDual ℝ ℓ^2(ℕ, ℝ))
      (R : Matrix (Fin 1) (Fin 1) ℝ),
      C.IsPositive ∧
      C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule ∧
      (∀ x : ℓ^2(ℕ, ℝ), L 0 x = x 0) ∧
      ¬ R.PosSemidef ∧
      (hilbertObsGram C L + R).PosDef ∧
      ¬ (hilbertCondCovOp C L R).IsPositive := by
  obtain ⟨hC_pos, hC_tc, hobs, hrep, hCb0, _, hgram⟩ := l2Witness_properties
  let R : Matrix (Fin 1) (Fin 1) ℝ := (-(2⁻¹ : ℝ)) • hilbertObsGram l2WitnessCov l2WitnessObs
  have hS : hilbertObsGram l2WitnessCov l2WitnessObs + R =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp only [R, hgram]; ext i j; simp; ring
  have hR_not_psd : ¬ R.PosSemidef := fun hR ↦ by
    have h0 := hR.diag_nonneg (i := 0)
    simp only [R, hgram, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
    linarith
  have hS_posDef : (hilbertObsGram l2WitnessCov l2WitnessObs + R).PosDef := by
    rw [hS]; exact Matrix.PosDef.one.smul (by norm_num)
  have hP : (hilbertObsGram l2WitnessCov l2WitnessObs + R).covariancePseudoInverse =
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hS, Matrix.covariancePseudoInverse_smul _ (by norm_num),
      Matrix.covariancePseudoInverse_of_posDef Matrix.PosDef.one, inv_one]
    norm_num
  refine ⟨l2WitnessCov, l2WitnessObs, R, hC_pos, hC_tc, hobs, hR_not_psd, hS_posDef,
    fun hpos ↦ ?_⟩
  have hnn := hpos.inner_nonneg_left (l2WitnessBasis 0)
  have h00 : ⟪l2WitnessBasis 0, l2WitnessBasis 0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, l2WitnessBasis.orthonormal.1 0, one_pow]
  rw [inner_hilbertCondCovOp] at hnn
  simp only [Finset.univ_unique, Fin.default_eq_zero, hrep, hCb0, hP, h00,
    dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Finset.sum_singleton, ite_true, mul_one] at hnn
  linarith

end Witnesses

end ProbabilityTheory

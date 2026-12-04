/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SymmetricRankRIP
public import PaperLib.Probability.Concentration.JohnsonLindenstrauss
public import PaperLib.Probability.RandomMatrixUniversality.GOETridiagonal
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Symmetric Matrix Sensing, Factorized Gradient Flow, and GOE Rank-One Independence

Deterministic and probabilistic foundations for symmetric low-rank matrix sensing under GOE
measurements:

1. **Measurement & virtual projection operators**: `Matrix.SymmFrobenius.measurementOp`,
   `Matrix.SymmFrobenius.virtualMeasurementOp`, Hilbert adjoints, orthogonal projection
   decoupling identities, and Borel structure on `Matrix.SymmFrobenius n`.
2. **Factorized loss, gradient, and GD step**: `Matrix.symmFactorOf`,
   `Matrix.factorizedSensingLoss`, `Matrix.factorizedSensingGrad`, Fréchet/Frobenius gradient
   identities, and `Matrix.factorizedGDNext` updates.
3. **Real GOE ensemble, laws, and unbiasedness**: `ProbabilityTheory.goeSymmMatrix`,
   `ProbabilityTheory.goeSampleMeasure`, `ProbabilityTheory.goeSampleMatrices`, Gaussian linear
   marginals, $\chi^2_m$ norm-squared law, and second-moment / adjoint unbiasedness.
4. **Orthogonal-invariance rank-1 independence**: Householder conjugation invariance proving
   independence of `⟪outerSelf w, G⟫` and `rankOneProjCompl w G`, joint independence across i.i.d.
   GOE samples, and virtual measurement decoupling.
5. **Abstract GOE model & witnesses**: `ProbabilityTheory.IsGOEMeasurementModel`, law/unbiasedness/
   rank-1 transfer theorems, and explicit `Fin 2` (`m = 3` and `m = 1`) witnesses.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Symmetric Linear Measurement & Virtual Projection Operators -/

namespace Matrix

namespace SymmFrobenius

namespace Borel

/-- Borel measurable space on `Matrix.SymmFrobenius n` induced by its Frobenius norm topology,
scoped to `Matrix.SymmFrobenius.Borel`. -/
noncomputable scoped instance instMeasurableSpace {n : Type*} [Fintype n] :
    MeasurableSpace (SymmFrobenius n) :=
  borel (SymmFrobenius n)

/-- `Matrix.SymmFrobenius n` is a Borel space with respect to its Frobenius norm topology,
scoped to `Matrix.SymmFrobenius.Borel`. -/
scoped instance instBorelSpace {n : Type*} [Fintype n] : BorelSpace (SymmFrobenius n) := ⟨rfl⟩

end Borel

section MeasurementOperators

variable {n : Type*} [Fintype n]

/-- Scaled symmetric Frobenius measurement operator
`X ↦ (m⁻¹/² ⟪A i, X⟫_ℝ)_{i : Fin m}` from `Matrix.SymmFrobenius n` to
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def measurementOp (m : ℕ) (A : Fin m → SymmFrobenius n) :
    SymmFrobenius n →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun X := WithLp.toLp 2 fun i : Fin m ↦ (1 / Real.sqrt (m : ℝ)) * ⟪A i, X⟫_ℝ
  map_add' X Y := by ext i; simp [inner_add_right, mul_add]
  map_smul' c X := by ext i; simp [real_inner_smul_right]; ring

/-- Definitional expansion of `Matrix.SymmFrobenius.measurementOp`. -/
theorem measurementOp_def (m : ℕ) (A : Fin m → SymmFrobenius n) (X : SymmFrobenius n) :
    measurementOp m A X =
      WithLp.toLp 2 fun i : Fin m ↦ (1 / Real.sqrt (m : ℝ)) * ⟪A i, X⟫_ℝ := by rfl

/-- Coordinate evaluation of `Matrix.SymmFrobenius.measurementOp`. -/
@[simp, grind =]
theorem measurementOp_apply (m : ℕ) (A : Fin m → SymmFrobenius n) (X : SymmFrobenius n)
    (i : Fin m) :
    (measurementOp m A X).ofLp i = (1 / Real.sqrt (m : ℝ)) * ⟪A i, X⟫_ℝ := by rfl

/-- Explicit formula for the Hilbert adjoint of `Matrix.SymmFrobenius.measurementOp`. -/
theorem measurementOp_adjoint_apply (m : ℕ) (A : Fin m → SymmFrobenius n)
    (y : EuclideanSpace ℝ (Fin m)) :
    (measurementOp m A).adjoint y = (1 / Real.sqrt (m : ℝ)) • ∑ i : Fin m, y.ofLp i • A i := by
  refine ext_inner_right ℝ fun X ↦ ?_
  rw [LinearMap.adjoint_inner_left, PiLp.inner_apply]
  simp only [measurementOp_apply, RCLike.inner_apply, conj_trivial]
  rw [real_inner_smul_left, sum_inner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]; ring

/-- Adjoint-operator composition formula for `Matrix.SymmFrobenius.measurementOp`. -/
theorem measurementOp_adjoint_comp_apply (m : ℕ) (A : Fin m → SymmFrobenius n)
    (X : SymmFrobenius n) :
    (measurementOp m A).adjoint (measurementOp m A X) =
      (1 / (m : ℝ)) • ∑ i : Fin m, ⟪A i, X⟫_ℝ • A i := by
  rw [measurementOp_adjoint_apply]
  simp_rw [measurementOp_apply, ← smul_smul, ← Finset.smul_sum, smul_smul]
  congr 1; rw [one_div, one_div, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m)]

/-- Virtual projected measurement operator augmenting the `m` measurements projected onto
`(w wᵀ)⊥` with an `(m + 1)`-th exact measurement along `outerSelf w`. -/
noncomputable def virtualMeasurementOp (m : ℕ) (w : EuclideanSpace ℝ n)
    (A : Fin m → SymmFrobenius n) :
    SymmFrobenius n →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun Z := WithLp.toLp 2 (Fin.snoc
    (fun i : Fin m ↦ (1 / Real.sqrt (m : ℝ)) * ⟪rankOneProjCompl w (A i), Z⟫_ℝ)
    ⟪outerSelf w, Z⟫_ℝ)
  map_add' X Y := by
    ext j; refine Fin.lastCases (by simp [inner_add_right]) (fun i ↦ ?_) j
    simp [inner_add_right, mul_add]
  map_smul' c X := by
    ext j; refine Fin.lastCases (by simp [real_inner_smul_right]) (fun i ↦ ?_) j
    simp [real_inner_smul_right]; ring

/-- Definitional expansion of `Matrix.SymmFrobenius.virtualMeasurementOp`. -/
theorem virtualMeasurementOp_def (m : ℕ) (w : EuclideanSpace ℝ n)
    (A : Fin m → SymmFrobenius n) (Z : SymmFrobenius n) :
    virtualMeasurementOp m w A Z = WithLp.toLp 2 (Fin.snoc
      (fun i : Fin m ↦ (1 / Real.sqrt (m : ℝ)) * ⟪rankOneProjCompl w (A i), Z⟫_ℝ)
      ⟪outerSelf w, Z⟫_ℝ) := by rfl

/-- First `m` coordinates of `Matrix.SymmFrobenius.virtualMeasurementOp`. -/
@[simp, grind =]
theorem virtualMeasurementOp_apply_castSucc (m : ℕ) (w : EuclideanSpace ℝ n)
    (A : Fin m → SymmFrobenius n) (Z : SymmFrobenius n) (i : Fin m) :
    (virtualMeasurementOp m w A Z).ofLp i.castSucc =
      (1 / Real.sqrt (m : ℝ)) * ⟪rankOneProjCompl w (A i), Z⟫_ℝ := by
  simp [virtualMeasurementOp_def]

/-- Last coordinate of `Matrix.SymmFrobenius.virtualMeasurementOp`. -/
@[simp, grind =]
theorem virtualMeasurementOp_apply_last (m : ℕ) (w : EuclideanSpace ℝ n)
    (A : Fin m → SymmFrobenius n) (Z : SymmFrobenius n) :
    (virtualMeasurementOp m w A Z).ofLp (Fin.last m) = ⟪outerSelf w, Z⟫_ℝ := by
  simp [virtualMeasurementOp_def]

/-- Replacing `A i` by `rankOneProjCompl w (A i)` leaves `virtualMeasurementOp m w A` unchanged
when `‖w‖ = 1`. -/
theorem virtualMeasurementOp_rankOneProjCompl {m : ℕ} {w : EuclideanSpace ℝ n} (hw : ‖w‖ = 1)
    (A : Fin m → SymmFrobenius n) :
    virtualMeasurementOp m w (fun i ↦ rankOneProjCompl w (A i)) =
      virtualMeasurementOp m w A := by
  ext Z j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [virtualMeasurementOp_apply_last, virtualMeasurementOp_apply_last]
  · rw [virtualMeasurementOp_apply_castSucc, virtualMeasurementOp_apply_castSucc,
      rankOneProjCompl_idem hw]

/-- Explicit formula for the Hilbert adjoint of `Matrix.SymmFrobenius.virtualMeasurementOp`. -/
theorem virtualMeasurementOp_adjoint_apply (m : ℕ) (w : EuclideanSpace ℝ n)
    (A : Fin m → SymmFrobenius n) (η : EuclideanSpace ℝ (Fin (m + 1))) :
    (virtualMeasurementOp m w A).adjoint η =
      (1 / Real.sqrt (m : ℝ)) • ∑ i : Fin m, η.ofLp i.castSucc • rankOneProjCompl w (A i) +
        η.ofLp (Fin.last m) • outerSelf w := by
  refine ext_inner_right ℝ fun Z ↦ ?_
  rw [LinearMap.adjoint_inner_left, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [virtualMeasurementOp_apply_castSucc, virtualMeasurementOp_apply_last,
    RCLike.inner_apply, conj_trivial]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, sum_inner]
  congr 1
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]; ring
  · rw [mul_comm]

/-- Evaluating the adjoint of `virtualMeasurementOp` on a vector padded by `0` in the last slot
recovers `rankOneProjCompl w ((measurementOp m A).adjoint ξ)`. -/
theorem virtualMeasurementOp_adjoint_snoc_zero (m : ℕ) (w : EuclideanSpace ℝ n)
    (A : Fin m → SymmFrobenius n) (ξ : EuclideanSpace ℝ (Fin m)) :
    (virtualMeasurementOp m w A).adjoint (WithLp.toLp 2 (Fin.snoc ξ.ofLp 0)) =
      rankOneProjCompl w ((measurementOp m A).adjoint ξ) := by
  rw [virtualMeasurementOp_adjoint_apply, measurementOp_adjoint_apply]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero, map_smul, map_sum]

/-- Difference between the zero-padded `virtualMeasurementOp` adjoint and
`(measurementOp m A).adjoint` along `outerSelf w`. -/
theorem virtualMeasurementOp_adjoint_snoc_zero_sub (m : ℕ) (w : EuclideanSpace ℝ n)
    (A : Fin m → SymmFrobenius n) (ξ : EuclideanSpace ℝ (Fin m)) :
    (virtualMeasurementOp m w A).adjoint (WithLp.toLp 2 (Fin.snoc ξ.ofLp 0)) -
        (measurementOp m A).adjoint ξ =
      -⟪ξ, measurementOp m A (outerSelf w)⟫_ℝ • outerSelf w := by
  rw [virtualMeasurementOp_adjoint_snoc_zero, rankOneProjCompl_apply, rankOneProj_apply,
    sub_sub_cancel_left, ← neg_smul, LinearMap.adjoint_inner_right, real_inner_comm]

/-- On `rankOneProj w Z`, `(virtualMeasurementOp m w A).adjoint ∘ (virtualMeasurementOp m w A)`
acts as the identity when `‖w‖ = 1`. -/
theorem virtualMeasurementOp_adjoint_comp_rankOneProj {m : ℕ} {w : EuclideanSpace ℝ n}
    (hw : ‖w‖ = 1) (A : Fin m → SymmFrobenius n) (Z : SymmFrobenius n) :
    (virtualMeasurementOp m w A).adjoint (virtualMeasurementOp m w A (rankOneProj w Z)) =
      rankOneProj w Z := by
  rw [virtualMeasurementOp_adjoint_apply]
  have hcast : ∀ i : Fin m,
      (virtualMeasurementOp m w A (rankOneProj w Z)).ofLp i.castSucc = 0 := fun i ↦ by
    rw [virtualMeasurementOp_apply_castSucc, real_inner_comm,
      inner_rankOneProj_rankOneProjCompl hw Z (A i), mul_zero]
  have hlast : (virtualMeasurementOp m w A (rankOneProj w Z)).ofLp (Fin.last m) =
      ⟪outerSelf w, Z⟫_ℝ := by
    rw [virtualMeasurementOp_apply_last, rankOneProj_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_outerSelf, hw]
    simp
  simp_rw [hcast, hlast]
  simp [rankOneProj_apply]

/-- Action of `(virtualMeasurementOp m w A).adjoint ∘ (virtualMeasurementOp m w A)` on
`rankOneProjCompl w Z` when `‖w‖ = 1`. -/
theorem virtualMeasurementOp_adjoint_comp_rankOneProjCompl {m : ℕ} {w : EuclideanSpace ℝ n}
    (hw : ‖w‖ = 1) (A : Fin m → SymmFrobenius n) (Z : SymmFrobenius n) :
    (virtualMeasurementOp m w A).adjoint (virtualMeasurementOp m w A (rankOneProjCompl w Z)) =
      (measurementOp m A).adjoint (measurementOp m A (rankOneProjCompl w Z)) -
        ⟪measurementOp m A (outerSelf w), measurementOp m A (rankOneProjCompl w Z)⟫_ℝ •
          outerSelf w := by
  have hv : virtualMeasurementOp m w A (rankOneProjCompl w Z) =
      WithLp.toLp 2 (Fin.snoc (measurementOp m A (rankOneProjCompl w Z)).ofLp 0) := by
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.snoc_last, virtualMeasurementOp_apply_last,
        inner_outerSelf_rankOneProjCompl hw Z]
    · simp only [Fin.snoc_castSucc, virtualMeasurementOp_apply_castSucc, measurementOp_apply]
      rw [inner_rankOneProjCompl_self, rankOneProjCompl_idem hw]
  have hsub := virtualMeasurementOp_adjoint_snoc_zero_sub m w A
    (measurementOp m A (rankOneProjCompl w Z))
  rw [real_inner_comm] at hsub
  rw [hv, ← sub_add_cancel ((virtualMeasurementOp m w A).adjoint
      (WithLp.toLp 2 (Fin.snoc (measurementOp m A (rankOneProjCompl w Z)).ofLp 0)))
    ((measurementOp m A).adjoint (measurementOp m A (rankOneProjCompl w Z))),
    hsub, neg_smul, add_comm, ← sub_eq_add_neg]

/-- General expansion of `(virtualMeasurementOp m w A).adjoint (virtualMeasurementOp m w A Z)`. -/
theorem virtualMeasurementOp_adjoint_comp_apply (m : ℕ) (w : EuclideanSpace ℝ n)
    (A : Fin m → SymmFrobenius n) (Z : SymmFrobenius n) :
    (virtualMeasurementOp m w A).adjoint (virtualMeasurementOp m w A Z) =
      (1 / (m : ℝ)) • ∑ i : Fin m, ⟪rankOneProjCompl w (A i), Z⟫_ℝ • rankOneProjCompl w (A i) +
        ⟪outerSelf w, Z⟫_ℝ • outerSelf w := by
  rw [virtualMeasurementOp_adjoint_apply]
  simp_rw [virtualMeasurementOp_apply_castSucc, virtualMeasurementOp_apply_last, ← smul_smul,
    ← Finset.smul_sum, smul_smul]
  congr 2; rw [one_div, one_div, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m)]

/-- Orthogonal-decomposition formula for `(virtualMeasurementOp m w A).adjoint` composed with
`virtualMeasurementOp m w A` when `‖w‖ = 1`. -/
theorem virtualMeasurementOp_adjoint_comp_eq_of_norm_eq_one {m : ℕ} {w : EuclideanSpace ℝ n}
    (hw : ‖w‖ = 1) (A : Fin m → SymmFrobenius n) (Z : SymmFrobenius n) :
    (virtualMeasurementOp m w A).adjoint (virtualMeasurementOp m w A Z) =
      rankOneProj w Z +
        ((measurementOp m A).adjoint (measurementOp m A (rankOneProjCompl w Z)) -
          ⟪measurementOp m A (outerSelf w), measurementOp m A (rankOneProjCompl w Z)⟫_ℝ •
            outerSelf w) := by
  conv_lhs => rw [← rankOneProj_add_rankOneProjCompl w Z, map_add, map_add]
  rw [virtualMeasurementOp_adjoint_comp_rankOneProj hw A Z,
    virtualMeasurementOp_adjoint_comp_rankOneProjCompl hw A Z]

end MeasurementOperators

end SymmFrobenius

/-! ### 2. Factorized Symmetric Sensing Loss, Gradient, and GD Step -/

section FactorizedSensing

/-- Symmetric factor matrix `U * Uᵀ` bundled in `Matrix.SymmFrobenius n`. -/
def symmFactorOf {n p : Type*} [Fintype p] (U : Matrix n p ℝ) : SymmFrobenius n :=
  SymmFrobenius.ofIsSymm (U * Uᵀ)
    (by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose])

/-- Definitional expansion of `Matrix.symmFactorOf`. -/
theorem symmFactorOf_def {n p : Type*} [Fintype p] (U : Matrix n p ℝ) :
    symmFactorOf U = SymmFrobenius.ofIsSymm (U * Uᵀ)
      (by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]) := by rfl

/-- Underlying matrix of `Matrix.symmFactorOf U` is `U * Uᵀ`. -/
@[simp, grind =]
theorem toMatrix_symmFactorOf {n p : Type*} [Fintype p] (U : Matrix n p ℝ) :
    (symmFactorOf U).toMatrix = U * Uᵀ := by rfl

/-- Rank of `Matrix.symmFactorOf U` is at most `Fintype.card p`. -/
theorem rank_symmFactorOf_le {n p : Type*} [Fintype n] [Fintype p] (U : Matrix n p ℝ) :
    (symmFactorOf U).toMatrix.rank ≤ Fintype.card p :=
  (toMatrix_symmFactorOf U ▸ Matrix.rank_mul_le_right U Uᵀ).trans Uᵀ.rank_le_card_height

/-- Factorized symmetric matrix sensing loss `(1 / 4) * ‖y - A (U * Uᵀ)‖²`. -/
noncomputable def factorizedSensingLoss {n p E : Type*} [Fintype p]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : SymmFrobenius n →ₗ[ℝ] E) (y : E) (U : Matrix n p ℝ) : ℝ :=
  (1 / 4 : ℝ) * ‖y - A (symmFactorOf U)‖ ^ 2

/-- Definitional expansion of `Matrix.factorizedSensingLoss`. -/
theorem factorizedSensingLoss_def {n p E : Type*} [Fintype p]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : SymmFrobenius n →ₗ[ℝ] E) (y : E) (U : Matrix n p ℝ) :
    factorizedSensingLoss A y U = (1 / 4 : ℝ) * ‖y - A (symmFactorOf U)‖ ^ 2 := by rfl

/-- Nonnegativity of `Matrix.factorizedSensingLoss`. -/
theorem factorizedSensingLoss_nonneg {n p E : Type*} [Fintype p]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : SymmFrobenius n →ₗ[ℝ] E) (y : E) (U : Matrix n p ℝ) :
    0 ≤ factorizedSensingLoss A y U := by
  rw [factorizedSensingLoss_def]; positivity

/-- Vanishing characterization of `Matrix.factorizedSensingLoss`. -/
theorem factorizedSensingLoss_eq_zero_iff {n p E : Type*} [Fintype p]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : SymmFrobenius n →ₗ[ℝ] E) (y : E) (U : Matrix n p ℝ) :
    factorizedSensingLoss A y U = 0 ↔ A (symmFactorOf U) = y := by
  rw [factorizedSensingLoss_def, mul_eq_zero]; norm_num; rw [sub_eq_zero, eq_comm]

/-- Frobenius gradient `-((A.adjoint (y - A (U * Uᵀ))).toMatrix * U)` of `factorizedSensingLoss`. -/
noncomputable def factorizedSensingGrad {n p E : Type*} [Fintype n] [Fintype p]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : SymmFrobenius n →ₗ[ℝ] E) (y : E) (U : Matrix n p ℝ) : Matrix n p ℝ :=
  -((A.adjoint (y - A (symmFactorOf U))).toMatrix * U)

/-- Definitional expansion of `Matrix.factorizedSensingGrad`. -/
theorem factorizedSensingGrad_def {n p E : Type*} [Fintype n] [Fintype p]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : SymmFrobenius n →ₗ[ℝ] E) (y : E) (U : Matrix n p ℝ) :
    factorizedSensingGrad A y U =
      -((A.adjoint (y - A (symmFactorOf U))).toMatrix * U) := by rfl

section FactorizedCalculus

open scoped Matrix.Norms.Frobenius Topology

private lemma symm_factorTangent {n p : Type*} [Fintype p] (U H : Matrix n p ℝ) :
    (H * Uᵀ + U * Hᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose, add_comm]

private lemma inner_symm_factorTangent {n p : Type*} [Fintype n] [Fintype p]
    (M : SymmFrobenius n) (U H : Matrix n p ℝ) :
    ⟪M, SymmFrobenius.ofIsSymm (H * Uᵀ + U * Hᵀ) (symm_factorTangent U H)⟫_ℝ =
      2 * ⟪M.toMatrix * U, H⟫_ℝ := by
  rw [SymmFrobenius.inner_eq_trace_mul, SymmFrobenius.toMatrix_ofIsSymm,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  have hM : M.toMatrixᵀ = M.toMatrix := M.transpose_toMatrix
  have h1 : (M.toMatrix * (H * Uᵀ)).trace = ((M.toMatrix * U)ᵀ * H).trace := by
    rw [Matrix.transpose_mul, hM, ← Matrix.mul_assoc, Matrix.trace_mul_comm (M.toMatrix * H) Uᵀ,
      Matrix.mul_assoc]
  have h2 : (M.toMatrix * (U * Hᵀ)).trace = ((M.toMatrix * U)ᵀ * H).trace := by
    calc (M.toMatrix * (U * Hᵀ)).trace
        = ((M.toMatrix * (U * Hᵀ))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (H * (Uᵀ * M.toMatrix)).trace := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM,
          Matrix.mul_assoc]
      _ = (Uᵀ * M.toMatrix * H).trace := Matrix.trace_mul_comm H (Uᵀ * M.toMatrix)
      _ = ((M.toMatrix * U)ᵀ * H).trace := by rw [Matrix.transpose_mul, hM]
  rw [Matrix.mul_add, Matrix.trace_add, h1, h2, two_mul]

/-- Gradient of `Matrix.factorizedSensingLoss A y` with respect to the Frobenius inner product on
`Matrix n p ℝ`. -/
theorem hasGradientAt_factorizedSensingLoss {n p E : Type*} [Fintype n] [Fintype p]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : SymmFrobenius n →ₗ[ℝ] E) (y : E) (U : Matrix n p ℝ) :
    HasGradientAt (factorizedSensingLoss A y) (factorizedSensingGrad A y U) U := by
  rw [hasGradientAt_iff_hasFDerivAt,
    @hasFDerivAt_iff_isLittleO_nhds_zero ℝ _ (Matrix n p ℝ) _
      Matrix.frobeniusInnerProductSpace.toNormedSpace]
  let R : E := y - A (symmFactorOf U)
  let T : Matrix n p ℝ → SymmFrobenius n := fun H ↦
    SymmFrobenius.ofIsSymm (H * Uᵀ + U * Hᵀ) (symm_factorTangent U H)
  have hident (H : Matrix n p ℝ) :
      factorizedSensingLoss A y (U + H) - factorizedSensingLoss A y U -
          (InnerProductSpace.toDual ℝ (Matrix n p ℝ) (factorizedSensingGrad A y U)) H =
        (1 / 4 : ℝ) * ‖A (T H) + A (symmFactorOf H)‖ ^ 2 -
          (1 / 2 : ℝ) * ⟪R, A (symmFactorOf H)⟫_ℝ := by
    have hfac : symmFactorOf (U + H) = symmFactorOf U + T H + symmFactorOf H :=
      SymmFrobenius.toMatrix_injective <| by
        simp only [map_add, toMatrix_symmFactorOf, T, SymmFrobenius.toMatrix_ofIsSymm,
          Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
        abel
    have hgrad : (InnerProductSpace.toDual ℝ (Matrix n p ℝ) (factorizedSensingGrad A y U)) H =
        -(1 / 2 : ℝ) * ⟪R, A (T H)⟫_ℝ := by
      rw [InnerProductSpace.toDual_apply_apply, factorizedSensingGrad_def, inner_neg_left,
        ← LinearMap.adjoint_inner_left]
      have h2 := inner_symm_factorTangent (A.adjoint R) U H
      dsimp only [T]; linarith
    rw [factorizedSensingLoss_def, factorizedSensingLoss_def, hfac, map_add, map_add,
      show y - (A (symmFactorOf U) + A (T H) + A (symmFactorOf H)) =
        R - (A (T H) + A (symmFactorOf H)) by dsimp only [R]; abel,
      norm_sub_sq_real, inner_add_right, hgrad]
    ring
  let A_op : ℝ := ‖A.toContinuousLinearMap‖
  let C : ℝ := (1 / 4 : ℝ) * (A_op * (2 * ‖U‖ + 1)) ^ 2 + (1 / 2 : ℝ) * ‖R‖ * A_op
  have hbound : ∀ᶠ H in 𝓝 (0 : Matrix n p ℝ),
      ‖factorizedSensingLoss A y (U + H) - factorizedSensingLoss A y U -
          (InnerProductSpace.toDual ℝ (Matrix n p ℝ) (factorizedSensingGrad A y U)) H‖ ≤
        C * (‖H‖ * ‖H‖) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : Matrix n p ℝ) zero_lt_one] with H hH
    have hH1 : ‖H‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hH
    have hT : ‖T H‖ ≤ 2 * ‖U‖ * ‖H‖ := by
      rw [← SymmFrobenius.norm_toMatrix]; dsimp only [T]; rw [SymmFrobenius.toMatrix_ofIsSymm]
      calc ‖H * Uᵀ + U * Hᵀ‖ ≤ ‖H * Uᵀ‖ + ‖U * Hᵀ‖ := norm_add_le _ _
        _ ≤ ‖H‖ * ‖Uᵀ‖ + ‖U‖ * ‖Hᵀ‖ :=
          add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
        _ = 2 * ‖U‖ * ‖H‖ := by
          rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose]; ring
    have hQ : ‖symmFactorOf H‖ ≤ ‖H‖ * ‖H‖ := by
      rw [← SymmFrobenius.norm_toMatrix, toMatrix_symmFactorOf]
      exact (Matrix.frobenius_norm_mul H Hᵀ).trans_eq (by rw [Matrix.frobenius_norm_transpose])
    have hAT := (A.toContinuousLinearMap.le_opNorm (T H)).trans
      (mul_le_mul_of_nonneg_left hT (norm_nonneg _))
    have hAQ := (A.toContinuousLinearMap.le_opNorm (symmFactorOf H)).trans
      (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))
    have hDQ : ‖A (T H) + A (symmFactorOf H)‖ ≤ A_op * (2 * ‖U‖ + 1) * ‖H‖ := by
      have hHH : ‖H‖ * ‖H‖ ≤ 1 * ‖H‖ := mul_le_mul_of_nonneg_right hH1 (norm_nonneg H)
      calc ‖A (T H) + A (symmFactorOf H)‖ ≤ ‖A (T H)‖ + ‖A (symmFactorOf H)‖ := norm_add_le _ _
        _ ≤ A_op * (2 * ‖U‖ * ‖H‖) + A_op * (1 * ‖H‖) :=
          add_le_add hAT (hAQ.trans (mul_le_mul_of_nonneg_left hHH (norm_nonneg _)))
        _ = A_op * (2 * ‖U‖ + 1) * ‖H‖ := by ring
    have hDQ2 : ‖A (T H) + A (symmFactorOf H)‖ ^ 2 ≤
        (A_op * (2 * ‖U‖ + 1)) ^ 2 * (‖H‖ * ‖H‖) :=
      (pow_le_pow_left₀ (norm_nonneg _) hDQ 2).trans_eq (by ring)
    have hRQ : |⟪R, A (symmFactorOf H)⟫_ℝ| ≤ ‖R‖ * A_op * (‖H‖ * ‖H‖) :=
      (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_left hAQ (norm_nonneg _)).trans_eq (by ring)
    rw [hident H]
    calc ‖(1 / 4 : ℝ) * ‖A (T H) + A (symmFactorOf H)‖ ^ 2 -
            (1 / 2 : ℝ) * ⟪R, A (symmFactorOf H)⟫_ℝ‖
        ≤ ‖(1 / 4 : ℝ) * ‖A (T H) + A (symmFactorOf H)‖ ^ 2‖ +
            ‖(1 / 2 : ℝ) * ⟪R, A (symmFactorOf H)⟫_ℝ‖ := norm_sub_le _ _
      _ = (1 / 4 : ℝ) * ‖A (T H) + A (symmFactorOf H)‖ ^ 2 +
            (1 / 2 : ℝ) * |⟪R, A (symmFactorOf H)⟫_ℝ| := by
          rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 4 : ℝ) * ((A_op * (2 * ‖U‖ + 1)) ^ 2 * (‖H‖ * ‖H‖)) +
            (1 / 2 : ℝ) * (‖R‖ * A_op * (‖H‖ * ‖H‖)) := by gcongr
      _ = C * (‖H‖ * ‖H‖) := by dsimp only [C]; ring
  rw [Asymptotics.isLittleO_iff]; intro c hc
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hC1 : 0 < C + 1 := add_pos_of_nonneg_of_pos hC0 zero_lt_one
  filter_upwards [hbound, Metric.closedBall_mem_nhds (0 : Matrix n p ℝ)
    (lt_min zero_lt_one (div_pos hc hC1))] with H hH hHδ
  have hH_le : ‖H‖ ≤ c / (C + 1) :=
    ((by simpa [Metric.mem_closedBall, dist_zero_right] using hHδ :
      ‖H‖ ≤ 1 ∧ ‖H‖ ≤ c / (C + 1))).2
  calc ‖factorizedSensingLoss A y (U + H) - factorizedSensingLoss A y U -
          (InnerProductSpace.toDual ℝ (Matrix n p ℝ) (factorizedSensingGrad A y U)) H‖
      ≤ C * (‖H‖ * ‖H‖) := hH
    _ ≤ C * (c / (C + 1) * ‖H‖) := by gcongr
    _ = (C / (C + 1)) * (c * ‖H‖) := by ring
    _ ≤ 1 * (c * ‖H‖) := by gcongr; exact (div_le_one hC1).mpr (by linarith)
    _ = c * ‖H‖ := one_mul _

/-- Fréchet derivative of `Matrix.factorizedSensingLoss A y` with respect to the Frobenius inner
product on `Matrix n p ℝ`. -/
theorem hasFDerivAt_factorizedSensingLoss {n p E : Type*} [Fintype n] [Fintype p]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : SymmFrobenius n →ₗ[ℝ] E) (y : E) (U : Matrix n p ℝ) :
    @HasFDerivAt ℝ _ (Matrix n p ℝ) _ Matrix.frobeniusInnerProductSpace.toModule _ ℝ _ _ _
      (factorizedSensingLoss A y)
      (InnerProductSpace.toDual ℝ (Matrix n p ℝ) (factorizedSensingGrad A y U)) U :=
  (hasGradientAt_factorizedSensingLoss A y U).hasFDerivAt

end FactorizedCalculus

/-- One gradient descent step of step size `μ` for `Matrix.factorizedSensingLoss A y`. -/
noncomputable def factorizedGDNext {n p E : Type*} [Fintype n] [Fintype p]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : SymmFrobenius n →ₗ[ℝ] E) (y : E) (μ : ℝ) (U : Matrix n p ℝ) : Matrix n p ℝ :=
  U - μ • factorizedSensingGrad A y U

/-- Definitional expansion of `Matrix.factorizedGDNext`. -/
theorem factorizedGDNext_def {n p E : Type*} [Fintype n] [Fintype p]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : SymmFrobenius n →ₗ[ℝ] E) (y : E) (μ : ℝ) (U : Matrix n p ℝ) :
    factorizedGDNext A y μ U = U - μ • factorizedSensingGrad A y U := by rfl

/-- Expanded formula for `Matrix.factorizedGDNext`. -/
theorem factorizedGDNext_eq {n p E : Type*} [Fintype n] [Fintype p]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : SymmFrobenius n →ₗ[ℝ] E) (y : E) (μ : ℝ) (U : Matrix n p ℝ) :
    factorizedGDNext A y μ U = U + μ • ((A.adjoint (y - A (symmFactorOf U))).toMatrix * U) := by
  rw [factorizedGDNext_def, factorizedSensingGrad_def, smul_neg, sub_neg_eq_add]

/-- Noiseless gradient descent update when `y = A X₀`. -/
theorem factorizedGDNext_noiseless {n p E : Type*} [Fintype n] [Fintype p]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : SymmFrobenius n →ₗ[ℝ] E) (X₀ : SymmFrobenius n) (μ : ℝ) (U : Matrix n p ℝ) :
    factorizedGDNext A (A X₀) μ U =
      U + μ • ((A.adjoint (A (X₀ - symmFactorOf U))).toMatrix * U) := by
  rw [factorizedGDNext_eq, ← map_sub]

/-- Noisy gradient descent update when `y = A X₀ + ε`. -/
theorem factorizedGDNext_noisy {n p E : Type*} [Fintype n] [Fintype p]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : SymmFrobenius n →ₗ[ℝ] E) (X₀ : SymmFrobenius n) (ε : E) (μ : ℝ)
    (U : Matrix n p ℝ) :
    factorizedGDNext A (A X₀ + ε) μ U =
      U + μ • ((A.adjoint (A (X₀ - symmFactorOf U)) + A.adjoint ε).toMatrix * U) := by
  rw [factorizedGDNext_eq, add_sub_right_comm, ← map_sub, map_add]

/-- Gradient descent update specialized to `SymmFrobenius.measurementOp m A`. -/
theorem factorizedGDNext_measurementOp {n p : Type*} [Fintype n] [Fintype p] (m : ℕ)
    (A : Fin m → SymmFrobenius n) (y : EuclideanSpace ℝ (Fin m)) (μ : ℝ)
    (U : Matrix n p ℝ) :
    factorizedGDNext (SymmFrobenius.measurementOp m A) y μ U =
      U + μ • (((1 / Real.sqrt (m : ℝ)) •
        ∑ i : Fin m,
          (y.ofLp i - (1 / Real.sqrt (m : ℝ)) * ⟪A i, symmFactorOf U⟫_ℝ) • A i).toMatrix *
        U) := by
  rw [factorizedGDNext_eq, SymmFrobenius.measurementOp_adjoint_apply]
  simp

end FactorizedSensing

end Matrix

open scoped Matrix.SymmFrobenius.Borel

/-! ### 3. Real GOE Symmetric Ensemble, Gaussian Laws, and Unbiasedness -/

namespace ProbabilityTheory

open scoped Matrix

section GOELaws

open scoped Matrix.Norms.Frobenius in
private lemma continuous_symmetrizeMap (N : ℕ) :
    Continuous (Matrix.symmetrizeMap (n := Fin N)) :=
  Matrix.symmetrizeMap.continuous_of_finiteDimensional

/-- Real GOE random matrix bundled in `Matrix.SymmFrobenius (Fin N)`. -/
noncomputable def goeSymmMatrix (N : ℕ) (g : Fin N × Fin N → ℝ) :
    Matrix.SymmFrobenius (Fin N) :=
  Matrix.SymmFrobenius.ofIsSymm (goeRealMatrix N g) (goeRealMatrix_transpose N g)

/-- Definitional expansion of `ProbabilityTheory.goeSymmMatrix`. -/
theorem goeSymmMatrix_def (N : ℕ) (g : Fin N × Fin N → ℝ) :
    goeSymmMatrix N g =
      Matrix.SymmFrobenius.ofIsSymm (goeRealMatrix N g) (goeRealMatrix_transpose N g) := by rfl

/-- Underlying matrix of `ProbabilityTheory.goeSymmMatrix N g` is `goeRealMatrix N g`. -/
@[simp, grind =]
theorem toMatrix_goeSymmMatrix (N : ℕ) (g : Fin N × Fin N → ℝ) :
    (goeSymmMatrix N g).toMatrix = goeRealMatrix N g := by rfl

/-- `ProbabilityTheory.goeSymmMatrix N` is measurable. -/
@[fun_prop]
theorem measurable_goeSymmMatrix (N : ℕ) : Measurable (goeSymmMatrix N) := by
  have heq : goeSymmMatrix N = Matrix.symmetrizeMap ∘ goeRealMatrix N := by
    funext g; apply Matrix.SymmFrobenius.toMatrix_injective
    rw [Function.comp_apply, toMatrix_goeSymmMatrix, Matrix.symmetrizeMap_apply,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, goeRealMatrix_transpose, ← two_smul ℝ, smul_smul]
    norm_num
  rw [heq]
  exact (continuous_symmetrizeMap N).measurable.comp (measurable_goeRealMatrix N)

/-- Product probability measure of `m` i.i.d. GOE sample inputs in dimension `N`. -/
noncomputable def goeSampleMeasure (m N : ℕ) : Measure (Fin m → Fin N × Fin N → ℝ) :=
  Measure.pi fun _ : Fin m ↦ gaussianMatrixMeasure N

/-- Definitional expansion of `ProbabilityTheory.goeSampleMeasure`. -/
theorem goeSampleMeasure_def (m N : ℕ) :
    goeSampleMeasure m N = Measure.pi fun _ : Fin m ↦ gaussianMatrixMeasure N := by rfl

/-- `ProbabilityTheory.goeSampleMeasure m N` is a probability measure. -/
instance isProbabilityMeasure_goeSampleMeasure (m N : ℕ) :
    IsProbabilityMeasure (goeSampleMeasure m N) :=
  goeSampleMeasure_def m N ▸ inferInstance

/-- Family of `m` i.i.d. GOE random symmetric matrices `goeSymmMatrix N (ω i)`. -/
noncomputable def goeSampleMatrices (m N : ℕ) (ω : Fin m → Fin N × Fin N → ℝ)
    (i : Fin m) : Matrix.SymmFrobenius (Fin N) :=
  goeSymmMatrix N (ω i)

/-- Definitional expansion of `ProbabilityTheory.goeSampleMatrices`. -/
theorem goeSampleMatrices_def (m N : ℕ) (ω : Fin m → Fin N × Fin N → ℝ) (i : Fin m) :
    goeSampleMatrices m N ω i = goeSymmMatrix N (ω i) := by rfl

/-- Evaluation of `ProbabilityTheory.goeSampleMatrices`. -/
@[simp, grind =]
theorem goeSampleMatrices_apply (m N : ℕ) (ω : Fin m → Fin N × Fin N → ℝ) (i : Fin m) :
    goeSampleMatrices m N ω i = goeSymmMatrix N (ω i) := by rfl

/-- Measurability of `goeSampleMatrices m N · i` for each `i : Fin m`. -/
@[fun_prop]
theorem measurable_goeSampleMatrices (m N : ℕ) (i : Fin m) :
    Measurable (fun ω ↦ goeSampleMatrices m N ω i) :=
  (measurable_goeSymmMatrix N).comp (measurable_pi_apply i)

private lemma sum_prod_symm_eq {N : ℕ} (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ p : Fin N × Fin N, f p.1 p.2 =
      ∑ p : Fin N × Fin N, if p.1 = p.2 then f p.1 p.1
        else if p.1 < p.2 then 2 * f p.1 p.2 else 0 := by
  rw [Fintype.sum_prod_type]
  have h1 (i j : Fin N) : f i j = (if i = j then f i i else 0) +
      (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h.ne, h, h.not_gt]
    · simp
    · simp [h.ne', h.not_gt, h]
  have h1' : (∑ i : Fin N, ∑ j : Fin N, f i j) =
      ∑ i : Fin N, ∑ j : Fin N, ((if i = j then f i i else 0) +
        (if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h1 i j
  have h2 : (∑ i : Fin N, ∑ j : Fin N, if j < i then f i j else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by simp [hf b a]
  have h3 : ∑ i : Fin N, ∑ j : Fin N, f i j =
      (∑ i : Fin N, ∑ j : Fin N, if i = j then f i i else 0) +
        2 * ∑ i : Fin N, ∑ j : Fin N, if i < j then f i j else 0 := by
    rw [h1']; simp_rw [Finset.sum_add_distrib, h2]; ring
  rw [h3, Fintype.sum_prod_type, Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h.ne, h]
  · simp
  · simp [h.ne', h.not_gt]

private lemma inner_goeSymmMatrix_eq_sum_pi {N : ℕ} (X : Matrix.SymmFrobenius (Fin N))
    (g : Fin N × Fin N → ℝ) :
    ⟪X, goeSymmMatrix N g⟫_ℝ =
      ∑ p : Fin N × Fin N, g p *
        (if p.1 = p.2 then X.toMatrix p.1 p.1
          else if p.1 < p.2 then Real.sqrt 2 * X.toMatrix p.1 p.2 else 0) := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, toMatrix_goeSymmMatrix, ← Fintype.sum_prod_type',
    sum_prod_symm_eq (fun i j ↦ X.toMatrix i j * goeRealMatrix N g i j) fun i j ↦ by
      conv_lhs => rw [X.toMatrix_apply_comm, ← goeRealMatrix_transpose N g, Matrix.transpose_apply]]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.ne, ↓reduceIte, hij, goeRealMatrix_apply_of_lt _ hij]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hs2]; rw [Real.sq_sqrt zero_le_two]; ring
  · simp [mul_comm]
  · simp [hji.ne', hji.not_gt]

private lemma norm_sq_goeCoeffVec {N : ℕ} (X : Matrix.SymmFrobenius (Fin N)) :
    ‖(WithLp.toLp 2 fun p : Fin N × Fin N ↦
      if p.1 = p.2 then X.toMatrix p.1 p.1
      else if p.1 < p.2 then Real.sqrt 2 * X.toMatrix p.1 p.2 else 0 :
      EuclideanSpace ℝ (Fin N × Fin N))‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Matrix.SymmFrobenius.norm_sq_eq_sum_sq,
    ← Fintype.sum_prod_type',
    sum_prod_symm_eq (fun i j ↦ X.toMatrix i j ^ 2) (fun i j ↦ by rw [X.toMatrix_apply_comm])]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij.ne, hij, mul_pow, Real.sq_sqrt zero_le_two]
  · simp
  · simp [hji.ne', hji.not_gt]

/-- For any fixed `X : Matrix.SymmFrobenius (Fin N)`, `g ↦ ⟪X, goeSymmMatrix N g⟫_ℝ` has law
`N(0, ‖X‖_F²)` under `gaussianMatrixMeasure N`. -/
theorem hasLaw_inner_goeSymmMatrix {N : ℕ} (X : Matrix.SymmFrobenius (Fin N)) :
    HasLaw (fun g ↦ ⟪X, goeSymmMatrix N g⟫_ℝ) (gaussianReal 0 (‖X‖₊ ^ 2))
      (gaussianMatrixMeasure N) := by
  let v : EuclideanSpace ℝ (Fin N × Fin N) := WithLp.toLp 2 fun p : Fin N × Fin N ↦
    if p.1 = p.2 then X.toMatrix p.1 p.1
    else if p.1 < p.2 then Real.sqrt 2 * X.toMatrix p.1 p.2 else 0
  have hv_norm : ‖v‖₊ ^ 2 = ‖X‖₊ ^ 2 := by
    apply NNReal.coe_injective; push_cast; exact norm_sq_goeCoeffVec X
  have hlaw := hasLaw_dotProduct_pi_gaussianReal v
  rw [hv_norm, ← gaussianMatrixMeasure_def N] at hlaw
  exact hlaw.congr (.of_forall fun g ↦ inner_goeSymmMatrix_eq_sum_pi X g)

/-- Each rescaled coordinate `Real.sqrt m * (measurementOp m (goeSampleMatrices m N ω) X).ofLp i`
has law `N(0, ‖X‖_F²)` under `goeSampleMeasure m N`. -/
theorem hasLaw_sqrt_mul_measurementOp_eval_goeSampleMeasure {m N : ℕ}
    (X : Matrix.SymmFrobenius (Fin N)) (i : Fin m) :
    HasLaw (fun ω ↦ Real.sqrt (m : ℝ) *
        (Matrix.SymmFrobenius.measurementOp m (goeSampleMatrices m N ω) X).ofLp i)
      (gaussianReal 0 (‖X‖₊ ^ 2)) (goeSampleMeasure m N) := by
  have hsqrt_ne : Real.sqrt (m : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fin.pos i))).ne'
  have heq : (fun ω ↦ Real.sqrt (m : ℝ) *
        (Matrix.SymmFrobenius.measurementOp m (goeSampleMatrices m N ω) X).ofLp i) =
      (fun g ↦ ⟪X, goeSymmMatrix N g⟫_ℝ) ∘ (fun ω : Fin m → Fin N × Fin N → ℝ ↦ ω i) := by
    funext ω
    simp only [Function.comp_apply, Matrix.SymmFrobenius.measurementOp_apply,
      goeSampleMatrices_apply, real_inner_comm X]
    field_simp [hsqrt_ne]
  rw [heq]
  exact (hasLaw_inner_goeSymmMatrix X).comp ⟨(measurable_pi_apply i).aemeasurable,
    (measurePreserving_eval (fun _ : Fin m ↦ gaussianMatrixMeasure N) i).map_eq⟩

/-- The `m` components `goeSampleMatrices m N · i` are mutually independent under
`goeSampleMeasure m N`. -/
theorem iIndepFun_goeSampleMatrices (m N : ℕ) :
    iIndepFun (fun i ω ↦ goeSampleMatrices m N ω i) (goeSampleMeasure m N) := by
  have hpi : iIndepFun (fun (i : Fin m) (ω : Fin m → Fin N × Fin N → ℝ) ↦ ω i)
      (goeSampleMeasure m N) :=
    iIndepFun_pi (X := fun _ ↦ (id : (Fin N × Fin N → ℝ) → Fin N × Fin N → ℝ))
      fun _ ↦ aemeasurable_id
  simpa [Function.comp_def] using
    hpi.comp (fun _ ↦ goeSymmMatrix N) (fun _ ↦ measurable_goeSymmMatrix N)

/-- The `m` coordinates `(measurementOp m (goeSampleMatrices m N ω) X).ofLp i` are mutually
independent under `goeSampleMeasure m N`. -/
theorem iIndepFun_measurementOp_eval_goeSampleMeasure {m N : ℕ}
    (X : Matrix.SymmFrobenius (Fin N)) :
    iIndepFun (fun (i : Fin m) (ω : Fin m → Fin N × Fin N → ℝ) ↦
        (Matrix.SymmFrobenius.measurementOp m (goeSampleMatrices m N ω) X).ofLp i)
      (goeSampleMeasure m N) := by
  have hmeas : ∀ _ : Fin m, Measurable (fun G : Matrix.SymmFrobenius (Fin N) ↦
      (1 / Real.sqrt (m : ℝ)) * ⟪G, X⟫_ℝ) := fun _ ↦
    measurable_const.mul (continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable
  simpa [Function.comp_def, Matrix.SymmFrobenius.measurementOp_apply] using
    (iIndepFun_goeSampleMatrices m N).comp
      (fun _ G ↦ (1 / Real.sqrt (m : ℝ)) * ⟪G, X⟫_ℝ) hmeas

/-- For `0 < m` and unit `X` (`‖X‖ = 1`), `(m : ℝ) * ‖measurementOp m (goeSampleMatrices m N ω) X‖²`
has the chi-squared law `chiSquaredMeasure m`. -/
theorem hasLaw_m_mul_norm_sq_measurementOp_goeSampleMeasure {m N : ℕ} (hm : 0 < m)
    {X : Matrix.SymmFrobenius (Fin N)} (hX : ‖X‖ = 1) :
    HasLaw (fun ω ↦ (m : ℝ) *
        ‖Matrix.SymmFrobenius.measurementOp m (goeSampleMatrices m N ω) X‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure m) (goeSampleMeasure m N) := by
  let Z : Fin m → (Fin m → Fin N × Fin N → ℝ) → ℝ := fun i ω ↦
    Real.sqrt (m : ℝ) * (Matrix.SymmFrobenius.measurementOp m (goeSampleMatrices m N ω) X).ofLp i
  have hindep : iIndepFun Z (goeSampleMeasure m N) := by
    simpa [Function.comp_def, Z] using (iIndepFun_measurementOp_eval_goeSampleMeasure X).comp
      (fun _ x ↦ Real.sqrt (m : ℝ) * x) fun _ ↦ measurable_const.mul measurable_id
  have hlaw : ∀ i : Fin m, HasLaw (Z i) (gaussianReal 0 1) (goeSampleMeasure m N) := fun i ↦ by
    have h1 : ‖X‖₊ ^ 2 = (1 : ℝ≥0) := by apply NNReal.coe_injective; simp [coe_nnNorm, hX]
    simpa [Z, h1] using hasLaw_sqrt_mul_measurementOp_eval_goeSampleMeasure X i
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw
  rw [Fintype.card_fin] at hsum
  refine hsum.congr (.of_forall fun ω ↦ ?_)
  dsimp only
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Z, mul_pow, Real.sq_sqrt hm_pos.le]

/-- Second moment of `g ↦ ⟪X, goeSymmMatrix N g⟫_ℝ` equals `‖X‖²`. -/
theorem integral_inner_sq_goeSymmMatrix {N : ℕ} (X : Matrix.SymmFrobenius (Fin N)) :
    ∫ g, ⟪X, goeSymmMatrix N g⟫_ℝ ^ 2 ∂gaussianMatrixMeasure N = ‖X‖ ^ 2 := by
  have hcomp := (hasLaw_inner_goeSymmMatrix X).integral_comp (f := fun x : ℝ ↦ x ^ 2)
    (measurable_id.pow_const 2).aestronglyMeasurable
  simp only [Function.comp_apply] at hcomp
  rw [hcomp, TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero]
  simp [coe_nnNorm]

/-- Covariance identity `E[⟪X, G⟫ * ⟪Y, G⟫] = ⟪X, Y⟫` for `goeSymmMatrix N`. -/
theorem integral_inner_mul_inner_goeSymmMatrix {N : ℕ}
    (X Y : Matrix.SymmFrobenius (Fin N)) :
    ∫ g, ⟪X, goeSymmMatrix N g⟫_ℝ * ⟪Y, goeSymmMatrix N g⟫_ℝ ∂gaussianMatrixMeasure N =
      ⟪X, Y⟫_ℝ := by
  have hint_sq (Z : Matrix.SymmFrobenius (Fin N)) :
      Integrable (fun g ↦ ⟪Z, goeSymmMatrix N g⟫_ℝ ^ 2) (gaussianMatrixMeasure N) :=
    ((hasLaw_inner_goeSymmMatrix Z).memLp (memLp_id_gaussianReal 2)).integrable_sq
  have hpol : (fun g ↦ 4 * (⟪X, goeSymmMatrix N g⟫_ℝ * ⟪Y, goeSymmMatrix N g⟫_ℝ)) =
      fun g ↦ ⟪X + Y, goeSymmMatrix N g⟫_ℝ ^ 2 - ⟪X - Y, goeSymmMatrix N g⟫_ℝ ^ 2 := by
    funext g; rw [inner_add_left, inner_sub_left]; ring
  have h4 : 4 * ∫ g, ⟪X, goeSymmMatrix N g⟫_ℝ * ⟪Y, goeSymmMatrix N g⟫_ℝ
      ∂gaussianMatrixMeasure N = 4 * ⟪X, Y⟫_ℝ := by
    rw [← integral_const_mul, hpol, integral_sub (hint_sq (X + Y)) (hint_sq (X - Y)),
      integral_inner_sq_goeSymmMatrix, integral_inner_sq_goeSymmMatrix,
      norm_add_sq_real, norm_sub_sq_real]
    ring
  linarith

private lemma integrable_goeSymmMatrix_sq {N : ℕ} :
    Integrable (fun g ↦ ‖goeSymmMatrix N g‖ ^ 2) (gaussianMatrixMeasure N) := by
  have hsq : (fun g ↦ ‖goeSymmMatrix N g‖ ^ 2) =
      fun g ↦ ∑ i : Fin N, ∑ j : Fin N, (goeRealMatrix N g i j) ^ 2 := by
    funext g; rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, toMatrix_goeSymmMatrix]
  rw [hsq]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp_rw [goeRealMatrix_apply_of_lt _ hij, div_pow, Real.sq_sqrt zero_le_two]
    exact (((hasLaw_eval_gaussianMatrixMeasure N (i, j)).memLp
      (memLp_id_gaussianReal 2)).integrable_sq).div_const 2
  · simp_rw [goeRealMatrix_apply_self _ i]
    exact ((hasLaw_eval_gaussianMatrixMeasure N (i, i)).memLp
      (memLp_id_gaussianReal 2)).integrable_sq
  · simp_rw [goeRealMatrix_apply_of_gt _ hji, div_pow, Real.sq_sqrt zero_le_two]
    exact (((hasLaw_eval_gaussianMatrixMeasure N (j, i)).memLp
      (memLp_id_gaussianReal 2)).integrable_sq).div_const 2

/-- Unbiasedness of `A^* ∘ A` for `goeSampleMatrices m N` when `0 < m`. -/
theorem integral_adjoint_comp_measurementOp_goeSymmMatrix {m N : ℕ} (hm : 0 < m)
    (X : Matrix.SymmFrobenius (Fin N)) :
    ∫ ω, (Matrix.SymmFrobenius.measurementOp m (goeSampleMatrices m N ω)).adjoint
        (Matrix.SymmFrobenius.measurementOp m (goeSampleMatrices m N ω) X)
      ∂goeSampleMeasure m N = X := by
  have heval (i : Fin m) : MeasurePreserving (fun ω : Fin m → Fin N × Fin N → ℝ ↦ ω i)
      (goeSampleMeasure m N) (gaussianMatrixMeasure N) :=
    measurePreserving_eval (fun _ : Fin m ↦ gaussianMatrixMeasure N) i
  have hint_term (i : Fin m) :
      Integrable (fun ω ↦ ⟪goeSampleMatrices m N ω i, X⟫_ℝ • goeSampleMatrices m N ω i)
        (goeSampleMeasure m N) := by
    have hcont : Continuous fun G : Matrix.SymmFrobenius (Fin N) ↦ ⟪G, X⟫_ℝ • G :=
      ((continuous_id (X := Matrix.SymmFrobenius (Fin N))).inner (𝕜 := ℝ)
        (continuous_const (y := X))).smul continuous_id
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ ⟪goeSampleMatrices m N ω i, X⟫_ℝ • goeSampleMatrices m N ω i)
        (goeSampleMeasure m N) :=
      hcont.aestronglyMeasurable.comp_measurable (measurable_goeSampleMatrices m N i)
    have hsq : Integrable (fun ω ↦ ‖goeSampleMatrices m N ω i‖ ^ 2) (goeSampleMeasure m N) :=
      (heval i).integrable_comp_of_integrable integrable_goeSymmMatrix_sq
    refine (hsq.const_mul ‖X‖).mono' hmeas (.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪goeSampleMatrices m N ω i, X⟫_ℝ| * ‖goeSampleMatrices m N ω i‖
        ≤ (‖goeSampleMatrices m N ω i‖ * ‖X‖) * ‖goeSampleMatrices m N ω i‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ = ‖X‖ * ‖goeSampleMatrices m N ω i‖ ^ 2 := by ring
  refine ext_inner_right ℝ fun Y ↦ ?_
  have hint_all : Integrable
      (fun ω ↦ (Matrix.SymmFrobenius.measurementOp m (goeSampleMatrices m N ω)).adjoint
        (Matrix.SymmFrobenius.measurementOp m (goeSampleMatrices m N ω) X))
      (goeSampleMeasure m N) := by
    simp_rw [Matrix.SymmFrobenius.measurementOp_adjoint_comp_apply]
    exact (integrable_finsetSum _ fun i _ ↦ hint_term i).smul (1 / (m : ℝ))
  conv_lhs => rw [real_inner_comm]
  change (innerSL ℝ Y) _ = _
  rw [← (innerSL ℝ Y).integral_comp_comm hint_all]
  simp_rw [innerSL_apply_apply, Matrix.SymmFrobenius.measurementOp_adjoint_comp_apply,
    real_inner_smul_right, inner_sum, real_inner_smul_right]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ ?_]
  · have hterm (i : Fin m) :
        ∫ ω, ⟪goeSampleMatrices m N ω i, X⟫_ℝ * ⟪Y, goeSampleMatrices m N ω i⟫_ℝ
          ∂goeSampleMeasure m N = ⟪X, Y⟫_ℝ := by
      have hlaw_i : HasLaw (fun ω : Fin m → Fin N × Fin N → ℝ ↦ ω i)
          (gaussianMatrixMeasure N) (goeSampleMeasure m N) :=
        ⟨(measurable_pi_apply i).aemeasurable, (heval i).map_eq⟩
      have hmeas_f : AEStronglyMeasurable
          (fun g ↦ ⟪X, goeSymmMatrix N g⟫_ℝ * ⟪Y, goeSymmMatrix N g⟫_ℝ)
          (gaussianMatrixMeasure N) :=
        (((continuous_const (y := X)).inner (𝕜 := ℝ) continuous_id).mul
          ((continuous_const (y := Y)).inner (𝕜 := ℝ)
            continuous_id)).aestronglyMeasurable.comp_measurable (measurable_goeSymmMatrix N)
      have hmp := hlaw_i.integral_comp hmeas_f
      simp_rw [goeSampleMatrices_apply, real_inner_comm X]
      exact hmp.trans (integral_inner_mul_inner_goeSymmMatrix X Y)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hm_ne]
  · simpa [innerSL_apply_apply, real_inner_smul_right] using
      (innerSL ℝ Y).integrable_comp (hint_term i)

end GOELaws

/-! ### 4. Orthogonal-Invariance Rank-1 Independence -/

section RankOneIndependence

open scoped Matrix

private lemma indepFun_of_map_eq {Ω₁ Ω₂ α β γ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [hμ₁ : IsProbabilityMeasure μ₁]
    [hμ₂ : IsProbabilityMeasure μ₂] {Z₁ : Ω₁ → γ} {Z₂ : Ω₂ → γ} {φ₁ : γ → α} {φ₂ : γ → β}
    (hZ₁ : AEMeasurable Z₁ μ₁) (hZ₂ : AEMeasurable Z₂ μ₂) (hφ₁ : Measurable φ₁)
    (hφ₂ : Measurable φ₂) (hmap : μ₁.map Z₁ = μ₂.map Z₂)
    (hind : IndepFun (φ₁ ∘ Z₁) (φ₂ ∘ Z₁) μ₁) :
    IndepFun (φ₁ ∘ Z₂) (φ₂ ∘ Z₂) μ₂ := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hφ₁.aemeasurable.comp_aemeasurable hZ₂)
    (hφ₂.aemeasurable.comp_aemeasurable hZ₂)]
  rw [indepFun_iff_map_prod_eq_prod_map_map (hφ₁.aemeasurable.comp_aemeasurable hZ₁)
    (hφ₂.aemeasurable.comp_aemeasurable hZ₁)] at hind
  have hprod : μ₁.map (fun ω ↦ ((φ₁ ∘ Z₁) ω, (φ₂ ∘ Z₁) ω)) =
      μ₂.map (fun ω ↦ ((φ₁ ∘ Z₂) ω, (φ₂ ∘ Z₂) ω)) := by
    change μ₁.map ((fun z ↦ (φ₁ z, φ₂ z)) ∘ Z₁) = μ₂.map ((fun z ↦ (φ₁ z, φ₂ z)) ∘ Z₂)
    rw [← (hφ₁.prodMk hφ₂).aemeasurable.map_map_of_aemeasurable hZ₁,
      ← (hφ₁.prodMk hφ₂).aemeasurable.map_map_of_aemeasurable hZ₂, hmap]
  have hf : μ₁.map (φ₁ ∘ Z₁) = μ₂.map (φ₁ ∘ Z₂) := by
    rw [← hφ₁.aemeasurable.map_map_of_aemeasurable hZ₁,
      ← hφ₁.aemeasurable.map_map_of_aemeasurable hZ₂, hmap]
  have hg : μ₁.map (φ₂ ∘ Z₁) = μ₂.map (φ₂ ∘ Z₂) := by
    rw [← hφ₂.aemeasurable.map_map_of_aemeasurable hZ₁,
      ← hφ₂.aemeasurable.map_map_of_aemeasurable hZ₂, hmap]
  rwa [← hprod, ← hf, ← hg]

open scoped Matrix.Norms.Frobenius in
private lemma continuous_symmetrizeMap_rank (N : ℕ) :
    Continuous (Matrix.symmetrizeMap (n := Fin N)) :=
  Matrix.symmetrizeMap.continuous_of_finiteDimensional

private lemma measurable_conj_matrix {α : Type*} [MeasurableSpace α] {m : ℕ}
    (Q : Matrix (Fin m) (Fin m) ℝ) {M : α → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j, Measurable fun a ↦ M a i j) :
    Measurable fun a ↦ Q * M a * Qᵀ := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_sum _ fun k _ ↦
    (Finset.measurable_sum _ fun l _ ↦ measurable_const.mul (hM l k)).mul measurable_const

/-- **Rank-one independence for a single GOE matrix**: for any unit vector `w`, the rank-one
projection coefficient `⟪outerSelf w, goeSymmMatrix N g⟫_ℝ` is independent of the orthogonal
complement `rankOneProjCompl w (goeSymmMatrix N g)` under `gaussianMatrixMeasure N`. -/
theorem indepFun_inner_outerSelf_rankOneProjCompl_goeSymmMatrix {N : ℕ}
    {w : EuclideanSpace ℝ (Fin N)} (hw : ‖w‖ = 1) :
    IndepFun (fun g ↦ ⟪Matrix.SymmFrobenius.outerSelf w, goeSymmMatrix N g⟫_ℝ)
      (fun g ↦ Matrix.SymmFrobenius.rankOneProjCompl w (goeSymmMatrix N g))
      (gaussianMatrixMeasure N) := by
  classical
  cases N with
  | zero => exact absurd hw (by simp [Subsingleton.elim w 0])
  | succ n =>
    let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := householderMatrix w.ofLp
    have hQ_symm : Qᵀ = Q := householderMatrix_transpose w.ofLp
    have hQw : Q *ᵥ w.ofLp = Pi.single 0 1 := by
      have h := householderMatrix_mulVec_self w.ofLp
      have hnorm : ‖(WithLp.toLp 2 w.ofLp : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by
        simpa using hw
      rwa [hnorm, one_smul] at h
    let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
    have he₀_ofLp : e₀.ofLp = Pi.single 0 1 := by
      ext i; simp [e₀, PiLp.single_apply, Pi.single_apply]
    have hw_entry (a : Fin (n + 1)) : w.ofLp a = Q a 0 := by
      have hQe₀ : Q *ᵥ e₀.ofLp = w.ofLp := by
        rw [he₀_ofLp, ← hQw, Matrix.mulVec_mulVec, householderMatrix_mul_self w.ofLp,
          Matrix.one_mulVec]
      rw [← hQe₀, he₀_ofLp]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    let B : (Fin (n + 1) × Fin (n + 1) → ℝ) → Matrix.SymmFrobenius (Fin (n + 1)) := fun g ↦
      Matrix.symmetrizeMap (Q * goeRealMatrix (n + 1) g * Qᵀ)
    have hB_toMatrix (g : Fin (n + 1) × Fin (n + 1) → ℝ) :
        (B g).toMatrix = Q * goeRealMatrix (n + 1) g * Qᵀ := by
      have hsymm : (Q * goeRealMatrix (n + 1) g * Qᵀ)ᵀ = Q * goeRealMatrix (n + 1) g * Qᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          goeRealMatrix_transpose, Matrix.mul_assoc]
      dsimp only [B]
      rw [Matrix.symmetrizeMap_apply, Matrix.SymmFrobenius.toMatrix_ofIsSymm, hsymm, ← two_smul ℝ,
        smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    have hconj_meas : Measurable (fun g : Fin (n + 1) × Fin (n + 1) → ℝ ↦
        Q * goeRealMatrix (n + 1) g * Qᵀ) :=
      measurable_conj_matrix Q fun i j ↦
        (measurable_pi_apply j).comp
          ((measurable_pi_apply i).comp (measurable_goeRealMatrix (n + 1)))
    have hB_meas : Measurable B :=
      (continuous_symmetrizeMap_rank (n + 1)).measurable.comp hconj_meas
    have hmap_eq : (gaussianMatrixMeasure (n + 1)).map B =
        (gaussianMatrixMeasure (n + 1)).map (goeSymmMatrix (n + 1)) := by
      have hcoe : goeSymmMatrix (n + 1) = Matrix.symmetrizeMap ∘ goeRealMatrix (n + 1) := by
        funext g; apply Matrix.SymmFrobenius.toMatrix_injective
        rw [Function.comp_apply, toMatrix_goeSymmMatrix, Matrix.symmetrizeMap_apply,
          Matrix.SymmFrobenius.toMatrix_ofIsSymm, goeRealMatrix_transpose, ← two_smul ℝ,
          smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      change (gaussianMatrixMeasure (n + 1)).map
          (Matrix.symmetrizeMap ∘ fun g ↦ Q * goeRealMatrix (n + 1) g * Qᵀ) = _
      rw [hcoe, ← Measure.map_map (continuous_symmetrizeMap_rank (n + 1)).measurable hconj_meas,
        ← Measure.map_map (continuous_symmetrizeMap_rank (n + 1)).measurable
          (measurable_goeRealMatrix (n + 1)),
        map_conj_goeRealMatrix (n + 1) (householderMatrix_mem_orthogonalGroup w.ofLp)]
    have hinnerB (g : Fin (n + 1) × Fin (n + 1) → ℝ) :
        ⟪Matrix.SymmFrobenius.outerSelf w, B g⟫_ℝ = g (0, 0) := by
      rw [Matrix.SymmFrobenius.inner_outerSelf_left, hB_toMatrix, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ_symm, hQw, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hQ_symm, hQw]
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    let C : (Fin (n + 1) × Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      fun g ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else goeRealMatrix (n + 1) g i j
    have hcomplB (g : Fin (n + 1) × Fin (n + 1) → ℝ) :
        Matrix.SymmFrobenius.rankOneProjCompl w (B g) = Matrix.symmetrizeMap (Q * C g * Qᵀ) := by
      apply Matrix.SymmFrobenius.toMatrix_injective
      have hC_symm : (C g)ᵀ = C g := by
        ext i j; simp only [C, Matrix.transpose_apply, Matrix.of_apply]
        by_cases h : i = 0 ∧ j = 0
        · simp [h.1, h.2]
        · have h' : ¬ (j = 0 ∧ i = 0) := fun ⟨hj, hi⟩ ↦ h ⟨hi, hj⟩
          simp only [h, h', ↓reduceIte]
          simpa [Matrix.transpose_apply] using
            congr_fun (congr_fun (goeRealMatrix_transpose (n + 1) g) i) j
      have hQCQ_symm : (Q * C g * Qᵀ)ᵀ = Q * C g * Qᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hC_symm,
          Matrix.mul_assoc]
      rw [Matrix.SymmFrobenius.rankOneProjCompl_apply, Matrix.SymmFrobenius.rankOneProj_apply,
        map_sub, map_smul, hB_toMatrix, hinnerB, Matrix.symmetrizeMap_apply,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, hQCQ_symm, ← two_smul ℝ, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]
      ext a b
      have hsub : goeRealMatrix (n + 1) g - C g =
          Matrix.of fun k l ↦ if k = 0 ∧ l = 0 then g (0, 0) else 0 := by
        ext k l; simp only [Matrix.sub_apply, C, Matrix.of_apply]
        by_cases h : k = 0 ∧ l = 0 <;> simp [h, goeRealMatrix_apply_self]
      have hdiff : (Q * (goeRealMatrix (n + 1) g - C g) * Qᵀ) a b =
          g (0, 0) * (w.ofLp a * w.ofLp b) := by
        rw [hsub]; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, hw_entry]
        have hinner (k : Fin (n + 1)) :
            (∑ l : Fin (n + 1), Q a l * (if l = 0 ∧ k = 0 then g (0, 0) else 0)) =
              if k = 0 then Q a 0 * g (0, 0) else 0 := by
          by_cases hk : k = 0
          · subst hk; simp [Finset.sum_ite_eq']
          · simp [hk]
        simp_rw [hinner]
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      have hlin : (Q * C g * Qᵀ) a b = (Q * goeRealMatrix (n + 1) g * Qᵀ) a b -
          (Q * (goeRealMatrix (n + 1) g - C g) * Qᵀ) a b := by
        rw [show Q * C g * Qᵀ = Q * goeRealMatrix (n + 1) g * Qᵀ -
          Q * (goeRealMatrix (n + 1) g - C g) * Qᵀ by rw [← Matrix.sub_mul, ← Matrix.mul_sub,
            sub_sub_cancel], Matrix.sub_apply]
      rw [hlin, hdiff, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.SymmFrobenius.toMatrix_outerSelf_apply, smul_eq_mul]
    let S₀ : Finset (Fin (n + 1) × Fin (n + 1)) := {(0, 0)}
    let T₀ : Finset (Fin (n + 1) × Fin (n + 1)) := Finset.univ.erase (0, 0)
    have hind_fin := (iIndepFun_eval_gaussianMatrixMeasure (n + 1)).indepFun_finset S₀ T₀
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _))
      (fun i ↦ measurable_pi_apply i)
    let extendT : (T₀ → ℝ) → (Fin (n + 1) × Fin (n + 1) → ℝ) := fun h p ↦
      if hp : p ∈ T₀ then h ⟨p, hp⟩ else 0
    have hC_ext (g : Fin (n + 1) × Fin (n + 1) → ℝ) : C g = C (extendT (fun p : T₀ ↦ g p.1)) := by
      ext i j; simp only [C, Matrix.of_apply]
      by_cases h0 : i = 0 ∧ j = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        rcases lt_trichotomy i j with hij | rfl | hji
        · have hp : (i, j) ∈ T₀ := Finset.mem_erase.mpr
            ⟨fun h ↦ hij.ne ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm), Finset.mem_univ _⟩
          simp [goeRealMatrix_apply_of_lt _ hij, extendT, hp]
        · have hp : (i, i) ∈ T₀ := Finset.mem_erase.mpr
            ⟨fun h ↦ h0 ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).1⟩, Finset.mem_univ _⟩
          simp [goeRealMatrix_apply_self, extendT, hp]
        · have hp : (j, i) ∈ T₀ := Finset.mem_erase.mpr
            ⟨fun h ↦ hji.ne ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm), Finset.mem_univ _⟩
          simp [goeRealMatrix_apply_of_gt _ hji, extendT, hp]
    let ψ₁ : (S₀ → ℝ) → ℝ := fun h ↦ h ⟨(0, 0), Finset.mem_singleton_self _⟩
    let ψ₂ : (T₀ → ℝ) → Matrix.SymmFrobenius (Fin (n + 1)) := fun h ↦
      Matrix.symmetrizeMap (Q * C (extendT h) * Qᵀ)
    have hψ₁ : Measurable ψ₁ := measurable_pi_apply _
    have hψ₂ : Measurable ψ₂ :=
      (continuous_symmetrizeMap_rank (n + 1)).measurable.comp <|
        measurable_conj_matrix Q fun i j ↦ by
          by_cases h0 : i = 0 ∧ j = 0
          · simp [C, h0, measurable_const]
          · simp only [C, Matrix.of_apply, h0, ↓reduceIte]
            refine (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
              ((measurable_goeRealMatrix (n + 1)).comp (Measurable.of_eval fun p ↦ ?_)))
            by_cases hp : p ∈ T₀
            · simpa [extendT, hp] using measurable_pi_apply (X := fun _ : T₀ ↦ ℝ) ⟨p, hp⟩
            · simp [extendT, hp, measurable_const]
    have hind_B : IndepFun (fun g ↦ ⟪Matrix.SymmFrobenius.outerSelf w, B g⟫_ℝ)
        (fun g ↦ Matrix.SymmFrobenius.rankOneProjCompl w (B g))
        (gaussianMatrixMeasure (n + 1)) :=
      (hind_fin.comp hψ₁ hψ₂).congr
        (.of_forall fun g ↦ by simp [ψ₁, hinnerB])
        (.of_forall fun g ↦ by simp [ψ₂, ← hC_ext, hcomplB])
    exact indepFun_of_map_eq hB_meas.aemeasurable (measurable_goeSymmMatrix (n + 1)).aemeasurable
      (continuous_const.inner continuous_id).measurable
      (Matrix.SymmFrobenius.rankOneProjCompl w).continuous_of_finiteDimensional.measurable
      hmap_eq hind_B

/-- **Joint rank-one independence across `m` i.i.d. GOE sample matrices**: the vector of `m`
rank-one projection scalars `i ↦ ⟪outerSelf w, goeSampleMatrices m N ω i⟫_ℝ` is jointly
independent of the entire family of orthogonal complements
`i ↦ rankOneProjCompl w (goeSampleMatrices m N ω i)` under `goeSampleMeasure m N`. -/
theorem indepFun_pi_inner_outerSelf_rankOneProjCompl_goeSampleMeasure {m N : ℕ}
    {w : EuclideanSpace ℝ (Fin N)} (hw : ‖w‖ = 1) :
    IndepFun
      (fun ω i ↦ ⟪Matrix.SymmFrobenius.outerSelf w, goeSampleMatrices m N ω i⟫_ℝ)
      (fun ω i ↦ Matrix.SymmFrobenius.rankOneProjCompl w (goeSampleMatrices m N ω i))
      (goeSampleMeasure m N) := by
  let U : Fin m → (Fin m → Fin N × Fin N → ℝ) → ℝ :=
    fun i ω ↦ ⟪Matrix.SymmFrobenius.outerSelf w, goeSampleMatrices m N ω i⟫_ℝ
  let V : Fin m → (Fin m → Fin N × Fin N → ℝ) → Matrix.SymmFrobenius (Fin N) :=
    fun i ω ↦ Matrix.SymmFrobenius.rankOneProjCompl w (goeSampleMatrices m N ω i)
  have hU_meas (i : Fin m) : Measurable (U i) :=
    (continuous_const.inner continuous_id).measurable.comp (measurable_goeSampleMatrices m N i)
  have hV_meas (i : Fin m) : Measurable (V i) :=
    (Matrix.SymmFrobenius.rankOneProjCompl w).continuous_of_finiteDimensional.measurable.comp
      (measurable_goeSampleMatrices m N i)
  refine pi_indepFun_pi_of_prod_bcf (fun i ↦ (hU_meas i).aemeasurable)
    (fun i ↦ (hV_meas i).aemeasurable) fun f g ↦ ?_
  have hU_ind : iIndepFun (fun i ω ↦ f i (U i ω)) (goeSampleMeasure m N) :=
    (iIndepFun_goeSampleMatrices m N).comp
      (fun i G ↦ f i ⟪Matrix.SymmFrobenius.outerSelf w, G⟫_ℝ) fun i ↦
        (f i).continuous.measurable.comp (continuous_const.inner continuous_id).measurable
  have hV_ind : iIndepFun (fun i ω ↦ g i (V i ω)) (goeSampleMeasure m N) :=
    (iIndepFun_goeSampleMatrices m N).comp
      (fun i G ↦ g i (Matrix.SymmFrobenius.rankOneProjCompl w G)) fun i ↦
        (g i).continuous.measurable.comp
          (Matrix.SymmFrobenius.rankOneProjCompl w).continuous_of_finiteDimensional.measurable
  have hUV_ind : iIndepFun (fun i ω ↦ f i (U i ω) * g i (V i ω)) (goeSampleMeasure m N) :=
    (iIndepFun_goeSampleMatrices m N).comp
      (fun i G ↦ f i ⟪Matrix.SymmFrobenius.outerSelf w, G⟫_ℝ *
        g i (Matrix.SymmFrobenius.rankOneProjCompl w G)) fun i ↦
        ((f i).continuous.measurable.comp (continuous_const.inner continuous_id).measurable).mul
          ((g i).continuous.measurable.comp
            (Matrix.SymmFrobenius.rankOneProjCompl w).continuous_of_finiteDimensional.measurable)
  have hpair (i : Fin m) :
      ∫ ω, f i (U i ω) * g i (V i ω) ∂goeSampleMeasure m N =
        (∫ ω, f i (U i ω) ∂goeSampleMeasure m N) *
          (∫ ω, g i (V i ω) ∂goeSampleMeasure m N) := by
    have heval := measurePreserving_eval (fun _ : Fin m ↦ gaussianMatrixMeasure N) i
    have hind_i : IndepFun (fun ω ↦ f i (U i ω)) (fun ω ↦ g i (V i ω))
        (goeSampleMeasure m N) :=
      indepFun_of_map_eq measurable_id.aemeasurable heval.measurable.aemeasurable
        ((f i).continuous.measurable.comp
          ((continuous_const.inner continuous_id).measurable.comp (measurable_goeSymmMatrix N)))
        ((g i).continuous.measurable.comp
          ((Matrix.SymmFrobenius.rankOneProjCompl w).continuous_of_finiteDimensional.measurable.comp
            (measurable_goeSymmMatrix N)))
        (by rw [Measure.map_id, goeSampleMeasure_def, heval.map_eq])
        ((indepFun_inner_outerSelf_rankOneProjCompl_goeSymmMatrix hw).comp
          (f i).continuous.measurable (g i).continuous.measurable)
    exact hind_i.integral_fun_mul_eq_mul_integral
      ((f i).continuous.measurable.comp (hU_meas i)).aestronglyMeasurable
      ((g i).continuous.measurable.comp (hV_meas i)).aestronglyMeasurable
  have hprod_lhs :
      (goeSampleMeasure m N)[(∏ s, f s ∘ U s) * (∏ t, g t ∘ V t)] =
        ∫ ω, ∏ i : Fin m, (f i (U i ω) * g i (V i ω)) ∂goeSampleMeasure m N :=
    integral_congr_ae (.of_forall fun ω ↦ by simp [Finset.prod_mul_distrib])
  have hprod_rhs :
      (goeSampleMeasure m N)[∏ s, f s ∘ U s] * (goeSampleMeasure m N)[∏ t, g t ∘ V t] =
        (∏ i : Fin m, ∫ ω, f i (U i ω) ∂goeSampleMeasure m N) *
          (∏ i : Fin m, ∫ ω, g i (V i ω) ∂goeSampleMeasure m N) := by
    simpa [Function.comp_def] using congrArg₂ (· * ·)
      (hU_ind.integral_fun_prod_eq_prod_integral fun i ↦
        ((f i).continuous.measurable.comp (hU_meas i)).aestronglyMeasurable)
      (hV_ind.integral_fun_prod_eq_prod_integral fun i ↦
        ((g i).continuous.measurable.comp (hV_meas i)).aestronglyMeasurable)
  rw [hprod_lhs, hprod_rhs, ← Finset.prod_mul_distrib,
    hUV_ind.integral_fun_prod_eq_prod_integral fun i ↦
      (((f i).continuous.measurable.comp (hU_meas i)).mul
        ((g i).continuous.measurable.comp (hV_meas i))).aestronglyMeasurable]
  exact Finset.prod_congr rfl fun i _ ↦ by simpa using hpair i

/-- General measurable post-composition corollary of rank-1 independence under
`goeSampleMeasure m N`: any measurable functions of the rank-1 projection scalars and of the
orthogonal-complement matrices are mutually independent. -/
theorem indepFun_pi_inner_outerSelf_comp_rankOneProjCompl_goeSampleMeasure
    {m N : ℕ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {w : EuclideanSpace ℝ (Fin N)} (hw : ‖w‖ = 1)
    {G : (Fin m → ℝ) → α} {F : (Fin m → Matrix.SymmFrobenius (Fin N)) → β}
    (hG : Measurable G) (hF : Measurable F) :
    IndepFun
      (fun ω ↦ G (fun i ↦ ⟪Matrix.SymmFrobenius.outerSelf w, goeSampleMatrices m N ω i⟫_ℝ))
      (fun ω ↦ F (fun i ↦ Matrix.SymmFrobenius.rankOneProjCompl w (goeSampleMatrices m N ω i)))
      (goeSampleMeasure m N) :=
  (indepFun_pi_inner_outerSelf_rankOneProjCompl_goeSampleMeasure hw).comp hG hF

/-- **Virtual measurement operator rank-1 independence**: under `goeSampleMeasure m N`, the vector
of rank-one projection scalars `i ↦ ⟪outerSelf w, goeSampleMatrices m N ω i⟫_ℝ` is independent of
`virtualMeasurementOp m w (goeSampleMatrices m N ω) Z` for any `Z : Matrix.SymmFrobenius (Fin N)`.
-/
theorem indepFun_pi_inner_outerSelf_virtualMeasurementOp_goeSampleMeasure {m N : ℕ}
    {w : EuclideanSpace ℝ (Fin N)} (hw : ‖w‖ = 1) (Z : Matrix.SymmFrobenius (Fin N)) :
    IndepFun
      (fun ω i ↦ ⟪Matrix.SymmFrobenius.outerSelf w, goeSampleMatrices m N ω i⟫_ℝ)
      (fun ω ↦ Matrix.SymmFrobenius.virtualMeasurementOp m w (goeSampleMatrices m N ω) Z)
      (goeSampleMeasure m N) := by
  let F : (Fin m → Matrix.SymmFrobenius (Fin N)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun B ↦ Matrix.SymmFrobenius.virtualMeasurementOp m w B Z
  have hF : Measurable F := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).measurable.comp <|
      Measurable.of_eval fun j ↦ Fin.lastCases (by simp [measurable_const]) (fun i ↦ ?_) j
    simp only [Fin.snoc_castSucc]
    exact (((Matrix.SymmFrobenius.rankOneProjCompl w).continuous_of_finiteDimensional.inner
      (𝕜 := ℝ) (continuous_const (y := Z))).measurable.comp
      (measurable_pi_apply (X := fun _ : Fin m ↦ Matrix.SymmFrobenius (Fin N)) i)).const_mul _
  have hcongr : (fun ω ↦ F (fun i ↦ Matrix.SymmFrobenius.rankOneProjCompl w
        (goeSampleMatrices m N ω i))) =
      fun ω ↦ Matrix.SymmFrobenius.virtualMeasurementOp m w (goeSampleMatrices m N ω) Z := by
    funext ω
    exact LinearMap.congr_fun (Matrix.SymmFrobenius.virtualMeasurementOp_rankOneProjCompl hw _) Z
  rw [← hcongr]
  exact indepFun_pi_inner_outerSelf_comp_rankOneProjCompl_goeSampleMeasure hw measurable_id hF

end RankOneIndependence

/-! ### 5. Abstract GOE Measurement Model -/

section AbstractGOEModel

open scoped Matrix

/-- Abstract real GOE measurement model: `m` mutually independent symmetric `d × d` measurement
matrices `A i` on `(Ω, P)`, each having the same distribution as `goeSymmMatrix d` under
`gaussianMatrixMeasure d`. -/
def IsGOEMeasurementModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m d : ℕ}
    (A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)) : Prop :=
  iIndepFun (fun i ω ↦ A i ω) P ∧
    ∀ i : Fin m, HasLaw (A i) ((gaussianMatrixMeasure d).map (goeSymmMatrix d)) P

/-- Definitional expansion of `ProbabilityTheory.IsGOEMeasurementModel`. -/
theorem isGOEMeasurementModel_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m d : ℕ}
    (A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)) :
    IsGOEMeasurementModel P A =
      (iIndepFun (fun i ω ↦ A i ω) P ∧
        ∀ i : Fin m, HasLaw (A i) ((gaussianMatrixMeasure d).map (goeSymmMatrix d)) P) := by rfl

/-- Characterization of `ProbabilityTheory.IsGOEMeasurementModel`. -/
@[simp]
theorem isGOEMeasurementModel_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m d : ℕ}
    {A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)} :
    IsGOEMeasurementModel P A ↔
      iIndepFun (fun i ω ↦ A i ω) P ∧
        ∀ i : Fin m, HasLaw (A i) ((gaussianMatrixMeasure d).map (goeSymmMatrix d)) P := by rfl

/-- Every `ProbabilityTheory.IsGOEMeasurementModel` induces a probability measure `P`. -/
theorem IsGOEMeasurementModel.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} {A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)}
    (h : IsGOEMeasurementModel P A) : IsProbabilityMeasure P :=
  h.1.isProbabilityMeasure

/-- Coordinate measurability (`AEMeasurable`) for an abstract GOE measurement model. -/
theorem IsGOEMeasurementModel.aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} {A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)}
    (h : IsGOEMeasurementModel P A) (i : Fin m) : AEMeasurable (A i) P :=
  (h.2 i).aemeasurable

/-- Canonical `goeSampleMatrices m N` under `goeSampleMeasure m N` satisfies
`IsGOEMeasurementModel`. -/
theorem isGOEMeasurementModel_goeSampleMatrices (m N : ℕ) :
    IsGOEMeasurementModel (goeSampleMeasure m N) (fun i ω ↦ goeSampleMatrices m N ω i) := by
  refine ⟨iIndepFun_goeSampleMatrices m N, fun i ↦ ?_⟩
  have heval : MeasurePreserving (fun ω : Fin m → Fin N × Fin N → ℝ ↦ ω i)
      (goeSampleMeasure m N) (gaussianMatrixMeasure N) :=
    measurePreserving_eval (fun _ : Fin m ↦ gaussianMatrixMeasure N) i
  exact ⟨(measurable_goeSampleMatrices m N i).aemeasurable, by
    change (goeSampleMeasure m N).map (goeSymmMatrix N ∘ fun ω ↦ ω i) = _
    rw [← Measure.map_map (measurable_goeSymmMatrix N) heval.measurable, heval.map_eq]⟩

/-- Joint `Fin m` product law of `A` under `IsGOEMeasurementModel P A` matches that of
`goeSampleMatrices m d` under `goeSampleMeasure m d`. -/
theorem IsGOEMeasurementModel.hasLaw_pi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} {A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)}
    (h : IsGOEMeasurementModel P A) :
    HasLaw (fun ω i ↦ A i ω) ((goeSampleMeasure m d).map (goeSampleMatrices m d)) P := by
  have hpiA := h.1.hasLaw_pi h.2
  have hcanon := isGOEMeasurementModel_goeSampleMatrices m d
  rwa [← (hcanon.1.hasLaw_pi hcanon.2).map_eq] at hpiA

private lemma hasLaw_goeSymmMatrix_self (d : ℕ) :
    HasLaw (goeSymmMatrix d) ((gaussianMatrixMeasure d).map (goeSymmMatrix d))
      (gaussianMatrixMeasure d) :=
  ⟨(measurable_goeSymmMatrix d).aemeasurable, rfl⟩

private lemma hasLaw_goeSampleMatrices_self (m d : ℕ) :
    HasLaw (goeSampleMatrices m d) ((goeSampleMeasure m d).map (goeSampleMatrices m d))
      (goeSampleMeasure m d) :=
  ⟨(Measurable.of_eval (measurable_goeSampleMatrices m d)).aemeasurable, rfl⟩

/-- Marginal Gaussian law `N(0, ‖X‖_F²)` for `⟪X, A i ω⟫_ℝ` under `IsGOEMeasurementModel`. -/
theorem IsGOEMeasurementModel.hasLaw_inner {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} {A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)}
    (h : IsGOEMeasurementModel P A) (X : Matrix.SymmFrobenius (Fin d)) (i : Fin m) :
    HasLaw (fun ω ↦ ⟪X, A i ω⟫_ℝ) (gaussianReal 0 (‖X‖₊ ^ 2)) P :=
  HasLaw.comp_of_hasLaw_comp (f := fun G ↦ ⟪X, G⟫_ℝ)
    (continuous_const.inner continuous_id).measurable.aemeasurable
    (hasLaw_goeSymmMatrix_self d) (h.2 i) (hasLaw_inner_goeSymmMatrix X)

/-- Marginal Gaussian law for `Real.sqrt m * (measurementOp m (fun j ↦ A j ω) X).ofLp i` under
`IsGOEMeasurementModel`. -/
theorem IsGOEMeasurementModel.hasLaw_sqrt_mul_measurementOp_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} {A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)}
    (h : IsGOEMeasurementModel P A) (X : Matrix.SymmFrobenius (Fin d)) (i : Fin m) :
    HasLaw (fun ω ↦ Real.sqrt (m : ℝ) *
        (Matrix.SymmFrobenius.measurementOp m (fun j ↦ A j ω) X).ofLp i)
      (gaussianReal 0 (‖X‖₊ ^ 2)) P := by
  have hsqrt_ne : Real.sqrt (m : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fin.pos i))).ne'
  refine (h.hasLaw_inner X i).congr (.of_forall fun ω ↦ ?_)
  simp only [Matrix.SymmFrobenius.measurementOp_apply, real_inner_comm X]
  field_simp [hsqrt_ne]

/-- Mutual independence of the `m` measurement coordinates under `IsGOEMeasurementModel`. -/
theorem IsGOEMeasurementModel.iIndepFun_measurementOp_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} {A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)}
    (h : IsGOEMeasurementModel P A) (X : Matrix.SymmFrobenius (Fin d)) :
    iIndepFun (fun (i : Fin m) (ω : Ω) ↦
        (Matrix.SymmFrobenius.measurementOp m (fun j ↦ A j ω) X).ofLp i) P := by
  have hmeas : ∀ _ : Fin m, Measurable (fun G : Matrix.SymmFrobenius (Fin d) ↦
      (1 / Real.sqrt (m : ℝ)) * ⟪G, X⟫_ℝ) := fun _ ↦
    measurable_const.mul (continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable
  simpa [Function.comp_def, Matrix.SymmFrobenius.measurementOp_apply] using
    h.1.comp (fun _ G ↦ (1 / Real.sqrt (m : ℝ)) * ⟪G, X⟫_ℝ) hmeas

/-- Chi-squared law of `(m : ℝ) * ‖measurementOp m (fun j ↦ A j ω) X‖²` for unit `X` (`‖X‖ = 1`)
and `0 < m` under `IsGOEMeasurementModel`. -/
theorem IsGOEMeasurementModel.hasLaw_m_mul_norm_sq_measurementOp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} {A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)}
    (h : IsGOEMeasurementModel P A) (hm : 0 < m) {X : Matrix.SymmFrobenius (Fin d)}
    (hX : ‖X‖ = 1) :
    HasLaw (fun ω ↦ (m : ℝ) *
        ‖Matrix.SymmFrobenius.measurementOp m (fun j ↦ A j ω) X‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure m) P := by
  have hf : Measurable (fun B : Fin m → Matrix.SymmFrobenius (Fin d) ↦
      (m : ℝ) * ‖Matrix.SymmFrobenius.measurementOp m B X‖ ^ 2) := by
    have hvec : Measurable (fun B : Fin m → Matrix.SymmFrobenius (Fin d) ↦
        Matrix.SymmFrobenius.measurementOp m B X) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp <|
        Measurable.of_eval fun i ↦ measurable_const.mul
          ((continuous_id.inner (continuous_const (y := X))).measurable.comp
            (measurable_pi_apply (X := fun _ : Fin m ↦ Matrix.SymmFrobenius (Fin d)) i))
    exact measurable_const.mul ((continuous_norm.measurable.comp hvec).pow_const 2)
  exact HasLaw.comp_of_hasLaw_comp
    (f := fun B : Fin m → Matrix.SymmFrobenius (Fin d) ↦
      (m : ℝ) * ‖Matrix.SymmFrobenius.measurementOp m B X‖ ^ 2)
    hf.aemeasurable (hasLaw_goeSampleMatrices_self m d) h.hasLaw_pi
    (hasLaw_m_mul_norm_sq_measurementOp_goeSampleMeasure hm hX)

/-- Second moment `E[⟪X, A i ω⟫²] = ‖X‖²` under `IsGOEMeasurementModel`. -/
theorem IsGOEMeasurementModel.integral_inner_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} {A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)}
    (h : IsGOEMeasurementModel P A) (X : Matrix.SymmFrobenius (Fin d)) (i : Fin m) :
    ∫ ω, ⟪X, A i ω⟫_ℝ ^ 2 ∂P = ‖X‖ ^ 2 := by
  have hcomp := (h.hasLaw_inner X i).integral_comp (f := fun x : ℝ ↦ x ^ 2)
    (measurable_id.pow_const 2).aestronglyMeasurable
  simp only [Function.comp_apply] at hcomp
  rw [hcomp, TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero]
  simp [coe_nnNorm]

/-- Covariance identity `E[⟪X, A i ω⟫ * ⟪Y, A i ω⟫] = ⟪X, Y⟫` under `IsGOEMeasurementModel`. -/
theorem IsGOEMeasurementModel.integral_inner_mul_inner {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} {A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)}
    (h : IsGOEMeasurementModel P A) (X Y : Matrix.SymmFrobenius (Fin d)) (i : Fin m) :
    ∫ ω, ⟪X, A i ω⟫_ℝ * ⟪Y, A i ω⟫_ℝ ∂P = ⟪X, Y⟫_ℝ := by
  have hint_sq (Z : Matrix.SymmFrobenius (Fin d)) :
      Integrable (fun ω ↦ ⟪Z, A i ω⟫_ℝ ^ 2) P :=
    ((h.hasLaw_inner Z i).memLp (memLp_id_gaussianReal 2)).integrable_sq
  have hpol : (fun ω ↦ 4 * (⟪X, A i ω⟫_ℝ * ⟪Y, A i ω⟫_ℝ)) =
      fun ω ↦ ⟪X + Y, A i ω⟫_ℝ ^ 2 - ⟪X - Y, A i ω⟫_ℝ ^ 2 := by
    funext ω; rw [inner_add_left, inner_sub_left]; ring
  have h4 : 4 * ∫ ω, ⟪X, A i ω⟫_ℝ * ⟪Y, A i ω⟫_ℝ ∂P = 4 * ⟪X, Y⟫_ℝ := by
    rw [← integral_const_mul, hpol, integral_sub (hint_sq (X + Y)) (hint_sq (X - Y)),
      h.integral_inner_sq (X + Y) i, h.integral_inner_sq (X - Y) i,
      norm_add_sq_real, norm_sub_sq_real]
    ring
  linarith

/-- Unbiasedness of `A^* ∘ A` for `0 < m` under `IsGOEMeasurementModel`. -/
theorem IsGOEMeasurementModel.integral_adjoint_comp_measurementOp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m d : ℕ} {A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)}
    (h : IsGOEMeasurementModel P A) (hm : 0 < m) (X : Matrix.SymmFrobenius (Fin d)) :
    ∫ ω, (Matrix.SymmFrobenius.measurementOp m (fun j ↦ A j ω)).adjoint
        (Matrix.SymmFrobenius.measurementOp m (fun j ↦ A j ω) X) ∂P = X := by
  let F : (Fin m → Matrix.SymmFrobenius (Fin d)) → Matrix.SymmFrobenius (Fin d) :=
    fun B ↦ (1 / (m : ℝ)) • ∑ i : Fin m, ⟪B i, X⟫_ℝ • B i
  have hF_meas : Measurable F :=
    (Finset.measurable_sum _ fun i _ ↦
      (((continuous_id (X := Matrix.SymmFrobenius (Fin d))).inner (𝕜 := ℝ)
          (continuous_const (y := X))).smul continuous_id).measurable.comp
        (measurable_pi_apply i)).const_smul (1 / (m : ℝ))
  have heq : (fun ω ↦ (Matrix.SymmFrobenius.measurementOp m (fun j ↦ A j ω)).adjoint
        (Matrix.SymmFrobenius.measurementOp m (fun j ↦ A j ω) X)) = F ∘ (fun ω i ↦ A i ω) := by
    funext ω; simp [F, Matrix.SymmFrobenius.measurementOp_adjoint_comp_apply]
  have heq0 : (fun ω ↦ (Matrix.SymmFrobenius.measurementOp m (goeSampleMatrices m d ω)).adjoint
        (Matrix.SymmFrobenius.measurementOp m (goeSampleMatrices m d ω) X)) =
      F ∘ goeSampleMatrices m d := by
    funext ω; simp [F, Matrix.SymmFrobenius.measurementOp_adjoint_comp_apply]
  rw [heq, h.hasLaw_pi.integral_comp hF_meas.aestronglyMeasurable,
    ← (hasLaw_goeSampleMatrices_self m d).integral_comp hF_meas.aestronglyMeasurable, ← heq0]
  exact integral_adjoint_comp_measurementOp_goeSymmMatrix hm X

/-- Single-measurement rank-one independence transferred to `IsGOEMeasurementModel`. -/
theorem IsGOEMeasurementModel.indepFun_inner_outerSelf_rankOneProjCompl
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m d : ℕ}
    {A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)} (h : IsGOEMeasurementModel P A)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) (i : Fin m) :
    IndepFun (fun ω ↦ ⟪Matrix.SymmFrobenius.outerSelf w, A i ω⟫_ℝ)
      (fun ω ↦ Matrix.SymmFrobenius.rankOneProjCompl w (A i ω)) P :=
  indepFun_of_map_eq (hμ₂ := h.isProbabilityMeasure)
    (measurable_goeSymmMatrix d).aemeasurable (h.aemeasurable i)
    (continuous_const.inner continuous_id).measurable
    (Matrix.SymmFrobenius.rankOneProjCompl w).continuous_of_finiteDimensional.measurable
    (h.2 i).map_eq.symm (indepFun_inner_outerSelf_rankOneProjCompl_goeSymmMatrix hw)

/-- Joint `Fin m` rank-one independence transferred to `IsGOEMeasurementModel`. -/
theorem IsGOEMeasurementModel.indepFun_pi_inner_outerSelf_rankOneProjCompl
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m d : ℕ}
    {A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)} (h : IsGOEMeasurementModel P A)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) :
    IndepFun (fun ω i ↦ ⟪Matrix.SymmFrobenius.outerSelf w, A i ω⟫_ℝ)
      (fun ω i ↦ Matrix.SymmFrobenius.rankOneProjCompl w (A i ω)) P :=
  indepFun_of_map_eq (hμ₂ := h.isProbabilityMeasure)
    (hasLaw_goeSampleMatrices_self m d).aemeasurable h.hasLaw_pi.aemeasurable
    (Measurable.of_eval fun i ↦
      (continuous_const.inner continuous_id).measurable.comp (measurable_pi_apply i))
    (Measurable.of_eval fun i ↦
      (Matrix.SymmFrobenius.rankOneProjCompl w).continuous_of_finiteDimensional.measurable.comp
        (measurable_pi_apply i))
    h.hasLaw_pi.map_eq.symm
    (indepFun_pi_inner_outerSelf_rankOneProjCompl_goeSampleMeasure hw)

/-- General measurable post-composition of rank-one independence under `IsGOEMeasurementModel`. -/
theorem IsGOEMeasurementModel.indepFun_pi_inner_outerSelf_comp_rankOneProjCompl
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m d : ℕ}
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)} (h : IsGOEMeasurementModel P A)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1)
    {G : (Fin m → ℝ) → α} {F : (Fin m → Matrix.SymmFrobenius (Fin d)) → β}
    (hG : Measurable G) (hF : Measurable F) :
    IndepFun (fun ω ↦ G (fun i ↦ ⟪Matrix.SymmFrobenius.outerSelf w, A i ω⟫_ℝ))
      (fun ω ↦ F (fun i ↦ Matrix.SymmFrobenius.rankOneProjCompl w (A i ω))) P :=
  (h.indepFun_pi_inner_outerSelf_rankOneProjCompl hw).comp hG hF

/-- Virtual measurement operator rank-1 independence transferred to `IsGOEMeasurementModel`. -/
theorem IsGOEMeasurementModel.indepFun_pi_inner_outerSelf_virtualMeasurementOp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m d : ℕ}
    {A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)} (h : IsGOEMeasurementModel P A)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) (Z : Matrix.SymmFrobenius (Fin d)) :
    IndepFun (fun ω i ↦ ⟪Matrix.SymmFrobenius.outerSelf w, A i ω⟫_ℝ)
      (fun ω ↦ Matrix.SymmFrobenius.virtualMeasurementOp m w (fun j ↦ A j ω) Z) P := by
  let F : (Fin m → Matrix.SymmFrobenius (Fin d)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun B ↦ Matrix.SymmFrobenius.virtualMeasurementOp m w B Z
  have hF : Measurable F := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).measurable.comp <|
      Measurable.of_eval fun j ↦ Fin.lastCases (by simp [measurable_const]) (fun i ↦ ?_) j
    simp only [Fin.snoc_castSucc]
    exact (((Matrix.SymmFrobenius.rankOneProjCompl w).continuous_of_finiteDimensional.inner
      (𝕜 := ℝ) (continuous_const (y := Z))).measurable.comp
      (measurable_pi_apply (X := fun _ : Fin m ↦ Matrix.SymmFrobenius (Fin d)) i)).const_mul _
  have hcongr : (fun ω ↦ F (fun i ↦ Matrix.SymmFrobenius.rankOneProjCompl w (A i ω))) =
      fun ω ↦ Matrix.SymmFrobenius.virtualMeasurementOp m w (fun j ↦ A j ω) Z := by
    funext ω
    exact LinearMap.congr_fun (Matrix.SymmFrobenius.virtualMeasurementOp_rankOneProjCompl hw _) Z
  rw [← hcongr]
  exact h.indepFun_pi_inner_outerSelf_comp_rankOneProjCompl hw measurable_id hF

end AbstractGOEModel

/-! ### 6. Concrete Nontrivial Witnesses -/

section Witnesses

private lemma norm_single_zero_fin_two_witness :
    ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

/-- Concrete `Fin 2`, `m = 3` GOE sample witness verifying `IsGOEMeasurementModel`, exact
unbiasedness of `A^* ∘ A` on `outerSelf e₀`, and joint rank-one independence. -/
theorem goeSample_fin_two_three_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let X₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.outerSelf e₀
    IsGOEMeasurementModel (goeSampleMeasure 3 2) (fun i ω ↦ goeSampleMatrices 3 2 ω i) ∧
      (∫ ω, (Matrix.SymmFrobenius.measurementOp 3 (goeSampleMatrices 3 2 ω)).adjoint
          (Matrix.SymmFrobenius.measurementOp 3 (goeSampleMatrices 3 2 ω) X₀)
        ∂goeSampleMeasure 3 2 = X₀) ∧
      IndepFun
        (fun ω i ↦ ⟪Matrix.SymmFrobenius.outerSelf e₀, goeSampleMatrices 3 2 ω i⟫_ℝ)
        (fun ω i ↦ Matrix.SymmFrobenius.rankOneProjCompl e₀ (goeSampleMatrices 3 2 ω i))
        (goeSampleMeasure 3 2) := by
  dsimp only
  exact ⟨isGOEMeasurementModel_goeSampleMatrices 3 2,
    integral_adjoint_comp_measurementOp_goeSymmMatrix (by norm_num : 0 < 3) _,
    indepFun_pi_inner_outerSelf_rankOneProjCompl_goeSampleMeasure norm_single_zero_fin_two_witness⟩

open scoped Matrix.Norms.Frobenius in
/-- Concrete `Fin 2`, `m = 1` witness verifying `Matrix.hasGradientAt_factorizedSensingLoss` with
`y ≠ A (symmFactorOf U)` and a nonzero Frobenius gradient at `U = 1`. -/
theorem factorizedSensing_fin_two_one_witness :
    ∃ (A : Matrix.SymmFrobenius (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      (y : EuclideanSpace ℝ (Fin 1)) (U : Matrix (Fin 2) (Fin 2) ℝ),
      y ≠ A (Matrix.symmFactorOf U) ∧
        HasGradientAt (Matrix.factorizedSensingLoss A y) (Matrix.factorizedSensingGrad A y U) U ∧
        Matrix.factorizedSensingGrad A y U ≠ 0 := by
  let I₂ : Matrix.SymmFrobenius (Fin 2) :=
    Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one
  let A : Matrix.SymmFrobenius (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    Matrix.SymmFrobenius.measurementOp 1 (fun _ ↦ I₂)
  let y : EuclideanSpace ℝ (Fin 1) := 0
  let U : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hI₂_inner : ⟪I₂, Matrix.symmFactorOf U⟫_ℝ = 2 := by
    rw [Matrix.SymmFrobenius.inner_eq_sum, Matrix.toMatrix_symmFactorOf]
    simp [I₂, U, Fin.sum_univ_two]; norm_num
  have hA1 : A (Matrix.symmFactorOf U) = WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)) := by
    ext i; simp [A, hI₂_inner]
  have hy_ne : y ≠ A (Matrix.symmFactorOf U) := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    rw [hA1] at h0; simp [y] at h0
  have hgrad_ne : Matrix.factorizedSensingGrad A y U ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    have hy0 : (y - A (Matrix.symmFactorOf U)).ofLp 0 = -2 := by
      rw [WithLp.ofLp_sub, hA1]; simp [y]
    rw [Matrix.factorizedSensingGrad_def, Matrix.SymmFrobenius.measurementOp_adjoint_apply,
      Fin.sum_univ_one, hy0] at h00
    dsimp only [U] at h00
    simp [I₂] at h00
  exact ⟨A, y, U, hy_ne, Matrix.hasGradientAt_factorizedSensingLoss A y U, hgrad_ne⟩

end Witnesses

end ProbabilityTheory

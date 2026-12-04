/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.Hermitian

/-!
# Self-Adjoint Positive-Semidefinite Operators and Quadratic Seminorms

Degenerate-metric operator theory on real inner product spaces for primal--dual operator splitting
(Lu–Yang, *On a Unified and Simplified Proof for the Ergodic Convergence Rates of PPM, PDHG and
ADMM*). Develops self-adjoint positive-semidefinite bounded linear operators without assuming
completeness or strict positive definiteness, their quadratic seminorms, degenerate Cauchy--Schwarz,
triangle inequality, Loewner monotonicity, the three-point polarization identity, the symmetric PDHG
and degenerate three-block ADMM operators (together with sharpness of the PDHG step-size bound),
the Euclidean matrix bridge, and nontrivial `EuclideanSpace ℝ (Fin 2)` benchmarks.

## Main declarations

- `PaperLib.Optimization.IsSelfAdjointPSD`, `PaperLib.Optimization.isSelfAdjointPSD_def`,
  `PaperLib.Optimization.isSelfAdjointPSD_iff`, `PaperLib.Optimization.isSelfAdjointPSD_zero`,
  `PaperLib.Optimization.isSelfAdjointPSD_id`, `PaperLib.Optimization.IsSelfAdjointPSD.smul`,
  `PaperLib.Optimization.IsSelfAdjointPSD.add`: self-adjoint positive-semidefinite continuous linear
  operators on real inner product spaces and their convex-cone closure.
- `PaperLib.Optimization.psdNormSq`, `PaperLib.Optimization.psdSeminorm`,
  `PaperLib.Optimization.IsSelfAdjointPSD.abs_inner_le`,
  `PaperLib.Optimization.IsSelfAdjointPSD.psdSeminorm_add_le`,
  `PaperLib.Optimization.psdNormSq_le_of_sub_isSelfAdjointPSD`,
  `PaperLib.Optimization.inner_sub_eq_half_psdNormSq_of_isSymmetric`,
  `PaperLib.Optimization.IsSelfAdjointPSD.inner_sub_eq_half_psdNormSq`,
  `PaperLib.Optimization.IsSelfAdjointPSD.inner_sub_le_half_psdNormSq`: quadratic forms, seminorm
  inequalities, Loewner order monotonicity, and three-point polarization.
- `PaperLib.Optimization.symmBlockOp`, `PaperLib.Optimization.isSymmetric_symmBlockOp`,
  `PaperLib.Optimization.isSelfAdjointPSD_symmBlockOp`,
  `PaperLib.Optimization.isSelfAdjointPSD_symmBlockOp_inv`,
  `PaperLib.Optimization.sub_symmBlockOp_eq`,
  `PaperLib.Optimization.isSelfAdjointPSD_symmBlockOp_sub_smul_id`,
  `PaperLib.Optimization.not_isSelfAdjointPSD_symmBlockOp_of_lt`: symmetric PDHG block operator and
  sharp threshold `‖A‖ ≤ α`.
- `PaperLib.Optimization.admmBlockOp`, `PaperLib.Optimization.psdNormSq_admmBlockOp_eq`,
  `PaperLib.Optimization.isSelfAdjointPSD_admmBlockOp`: degenerate three-block ADMM operator and
  exact squared residual identity.
- `PaperLib.Optimization.rectToEuclideanCLM`,
  `PaperLib.Optimization.rectToEuclideanCLM_eq_toEuclideanCLM`,
  `PaperLib.Optimization.norm_rectToEuclideanCLM`,
  `PaperLib.Optimization.inner_rectToEuclideanCLM_eq_transpose`,
  `PaperLib.Optimization.psdNormSq_toEuclideanCLM`,
  `PaperLib.Optimization.psdNormSq_rectToEuclideanCLM`,
  `PaperLib.Optimization.posSemidef_iff_isSelfAdjointPSD_toEuclideanCLM`,
  `PaperLib.Optimization.posSemidef_iff_isSelfAdjointPSD_rectToEuclideanCLM`: Euclidean matrix
  bridges.
- `PaperLib.Optimization.exists_degenerate_isSelfAdjointPSD_fin2`,
  `PaperLib.Optimization.exists_not_isSelfAdjointPSD_symmBlockOp_fin2`: `EuclideanSpace ℝ (Fin 2)`
  degeneracy and threshold-sharpness benchmarks.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace PaperLib.Optimization

/-! ### Self-Adjoint Positive-Semidefinite Operators and Quadratic Seminorms -/

section Seminorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A continuous linear operator `P : H →L[ℝ] H` on a real inner product space is self-adjoint
positive-semidefinite if `P.toLinearMap` is symmetric (`⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ`) and its
quadratic form is nonnegative everywhere (`0 ≤ ⟪z, P z⟫_ℝ`). -/
@[expose] def IsSelfAdjointPSD (P : H →L[ℝ] H) : Prop :=
  P.toLinearMap.IsSymmetric ∧ ∀ z : H, 0 ≤ ⟪z, P z⟫_ℝ

/-- Definitional unfolding of `IsSelfAdjointPSD`. -/
theorem isSelfAdjointPSD_def (P : H →L[ℝ] H) :
    IsSelfAdjointPSD P = (P.toLinearMap.IsSymmetric ∧ ∀ z : H, 0 ≤ ⟪z, P z⟫_ℝ) :=
  rfl

/-- Equivalence characterization of `IsSelfAdjointPSD`. -/
@[grind =]
theorem isSelfAdjointPSD_iff {P : H →L[ℝ] H} :
    IsSelfAdjointPSD P ↔ P.toLinearMap.IsSymmetric ∧ ∀ z : H, 0 ≤ ⟪z, P z⟫_ℝ :=
  Iff.rfl

/-- Symmetry of the underlying linear map of a self-adjoint positive-semidefinite operator. -/
theorem IsSelfAdjointPSD.isSymmetric {P : H →L[ℝ] H} (hP : IsSelfAdjointPSD P) :
    P.toLinearMap.IsSymmetric :=
  hP.1

/-- Nonnegativity of the quadratic form of a self-adjoint positive-semidefinite operator. -/
theorem IsSelfAdjointPSD.inner_nonneg {P : H →L[ℝ] H} (hP : IsSelfAdjointPSD P) (z : H) :
    0 ≤ ⟪z, P z⟫_ℝ :=
  hP.2 z

/-- Symmetry identity `⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ` for a self-adjoint PSD operator. -/
theorem IsSelfAdjointPSD.inner_symm {P : H →L[ℝ] H} (hP : IsSelfAdjointPSD P) (u v : H) :
    ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ :=
  hP.1 u v

/-- Commutativity `⟪v, P u⟫_ℝ = ⟪u, P v⟫_ℝ` for a self-adjoint PSD operator. -/
theorem IsSelfAdjointPSD.inner_comm {P : H →L[ℝ] H} (hP : IsSelfAdjointPSD P) (u v : H) :
    ⟪v, P u⟫_ℝ = ⟪u, P v⟫_ℝ := by
  rw [real_inner_comm, hP.inner_symm]

/-- The zero operator is self-adjoint positive-semidefinite. -/
theorem isSelfAdjointPSD_zero : IsSelfAdjointPSD (0 : H →L[ℝ] H) :=
  ⟨fun _ _ ↦ by simp, fun _ ↦ by simp⟩

/-- The identity operator on a real inner product space is self-adjoint positive-semidefinite. -/
theorem isSelfAdjointPSD_id : IsSelfAdjointPSD (ContinuousLinearMap.id ℝ H) :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ real_inner_self_nonneg⟩

/-- Nonnegative scalar multiples of self-adjoint positive-semidefinite operators are self-adjoint
positive-semidefinite. -/
theorem IsSelfAdjointPSD.smul {P : H →L[ℝ] H} (hP : IsSelfAdjointPSD P) {c : ℝ} (hc : 0 ≤ c) :
    IsSelfAdjointPSD (c • P) := by
  refine ⟨fun u v ↦ ?_, fun z ↦ ?_⟩
  · change ⟪(c • P) u, v⟫_ℝ = ⟪u, (c • P) v⟫_ℝ
    rw [smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right, hP.inner_symm]
  · rw [smul_apply, real_inner_smul_right]
    exact mul_nonneg hc (hP.inner_nonneg z)

/-- The sum of two self-adjoint positive-semidefinite operators is self-adjoint
positive-semidefinite. -/
theorem IsSelfAdjointPSD.add {P₁ P₂ : H →L[ℝ] H} (hP₁ : IsSelfAdjointPSD P₁)
    (hP₂ : IsSelfAdjointPSD P₂) : IsSelfAdjointPSD (P₁ + P₂) := by
  refine ⟨fun u v ↦ ?_, fun z ↦ ?_⟩
  · change ⟪(P₁ + P₂) u, v⟫_ℝ = ⟪u, (P₁ + P₂) v⟫_ℝ
    rw [add_apply, add_apply, inner_add_left, inner_add_right, hP₁.inner_symm, hP₂.inner_symm]
  · rw [add_apply, inner_add_right]
    exact add_nonneg (hP₁.inner_nonneg z) (hP₂.inner_nonneg z)

/-- The quadratic form `q_P(z) = ⟪z, P z⟫_ℝ` associated to a continuous linear operator `P`. -/
@[expose] noncomputable def psdNormSq (P : H →L[ℝ] H) (z : H) : ℝ :=
  ⟪z, P z⟫_ℝ

/-- Definitional unfolding of `psdNormSq`. -/
theorem psdNormSq_def (P : H →L[ℝ] H) (z : H) : psdNormSq P z = ⟪z, P z⟫_ℝ :=
  rfl

@[simp, grind =]
theorem psdNormSq_zero (P : H →L[ℝ] H) : psdNormSq P 0 = 0 := by
  simp [psdNormSq_def]

@[simp, grind =]
theorem psdNormSq_neg (P : H →L[ℝ] H) (z : H) : psdNormSq P (-z) = psdNormSq P z := by
  simp [psdNormSq_def]

@[simp]
theorem psdNormSq_smul (P : H →L[ℝ] H) (c : ℝ) (z : H) :
    psdNormSq P (c • z) = c ^ 2 * psdNormSq P z := by
  rw [psdNormSq_def, psdNormSq_def, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The quadratic form of a self-adjoint positive-semidefinite operator is nonnegative everywhere.
-/
theorem IsSelfAdjointPSD.psdNormSq_nonneg {P : H →L[ℝ] H} (hP : IsSelfAdjointPSD P) (z : H) :
    0 ≤ psdNormSq P z :=
  hP.inner_nonneg z

/-- Symmetry of `psdNormSq P (a - b)` for any continuous linear operator `P`. -/
theorem psdNormSq_sub_comm (P : H →L[ℝ] H) (a b : H) :
    psdNormSq P (a - b) = psdNormSq P (b - a) := by
  rw [← neg_sub b a, psdNormSq_neg]

/-- Expansion of `psdNormSq P (u + v)` for a symmetric operator `P`. -/
private theorem psdNormSq_add_of_isSymmetric {P : H →L[ℝ] H} (hP : P.toLinearMap.IsSymmetric)
    (u v : H) :
    psdNormSq P (u + v) = psdNormSq P u + 2 * ⟪u, P v⟫_ℝ + psdNormSq P v := by
  rw [psdNormSq_def, psdNormSq_def, psdNormSq_def, map_add, inner_add_left, inner_add_right,
    inner_add_right]
  have hsym : ⟪v, P u⟫_ℝ = ⟪u, P v⟫_ℝ := by
    rw [real_inner_comm]
    exact hP u v
  rw [hsym]
  ring

/-- The quadratic seminorm `‖z‖_P = √⟪z, P z⟫_ℝ` associated to a continuous linear operator `P`. -/
@[expose] noncomputable def psdSeminorm (P : H →L[ℝ] H) (z : H) : ℝ :=
  Real.sqrt ⟪z, P z⟫_ℝ

/-- Definitional unfolding of `psdSeminorm`. -/
theorem psdSeminorm_def (P : H →L[ℝ] H) (z : H) : psdSeminorm P z = Real.sqrt ⟪z, P z⟫_ℝ :=
  rfl

@[simp]
theorem psdSeminorm_zero (P : H →L[ℝ] H) : psdSeminorm P 0 = 0 := by
  simp [psdSeminorm_def]

@[simp]
theorem psdSeminorm_neg (P : H →L[ℝ] H) (z : H) : psdSeminorm P (-z) = psdSeminorm P z := by
  simp [psdSeminorm_def]

@[simp]
theorem psdSeminorm_smul (P : H →L[ℝ] H) (c : ℝ) (z : H) :
    psdSeminorm P (c • z) = |c| * psdSeminorm P z := by
  rw [psdSeminorm_def, psdSeminorm_def, ← psdNormSq_def, ← psdNormSq_def, psdNormSq_smul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- `psdSeminorm P z` is always nonnegative. -/
theorem psdSeminorm_nonneg (P : H →L[ℝ] H) (z : H) : 0 ≤ psdSeminorm P z :=
  Real.sqrt_nonneg _

/-- For a self-adjoint PSD operator `P`, `psdSeminorm P z ^ 2 = psdNormSq P z`. -/
theorem IsSelfAdjointPSD.psdSeminorm_sq {P : H →L[ℝ] H} (hP : IsSelfAdjointPSD P) (z : H) :
    psdSeminorm P z ^ 2 = psdNormSq P z :=
  Real.sq_sqrt (hP.inner_nonneg z)

/-- **Degenerate Cauchy--Schwarz inequality**: for any self-adjoint positive-semidefinite operator
`P : H →L[ℝ] H` and all `u, v : H`, `|⟪u, P v⟫_ℝ| ≤ psdSeminorm P u * psdSeminorm P v`, including
when `psdNormSq P v = 0`. -/
theorem IsSelfAdjointPSD.abs_inner_le {P : H →L[ℝ] H} (hP : IsSelfAdjointPSD P) (u v : H) :
    |⟪u, P v⟫_ℝ| ≤ psdSeminorm P u * psdSeminorm P v := by
  have hdisc : ⟪u, P v⟫_ℝ ^ 2 ≤ psdNormSq P u * psdNormSq P v := by
    by_cases hv : psdNormSq P v = 0
    · have huv : ⟪u, P v⟫_ℝ = 0 := by
        by_contra hne
        let t : ℝ := -(psdNormSq P u + 1) / (2 * ⟪u, P v⟫_ℝ)
        have h0 : 0 ≤ psdNormSq P (u + t • v) := hP.psdNormSq_nonneg (u + t • v)
        rw [psdNormSq_add_of_isSymmetric hP.isSymmetric, map_smul, real_inner_smul_right,
          psdNormSq_smul, hv, mul_zero, add_zero] at h0
        have hsimp : 2 * (t * ⟪u, P v⟫_ℝ) = -(psdNormSq P u + 1) := by
          dsimp only [t]
          field_simp [hne]
        linarith
      rw [huv, sq, mul_zero]
      exact mul_nonneg (hP.psdNormSq_nonneg u) (hP.psdNormSq_nonneg v)
    · have hv_pos : 0 < psdNormSq P v := lt_of_le_of_ne (hP.psdNormSq_nonneg v) (Ne.symm hv)
      let t : ℝ := -⟪u, P v⟫_ℝ / psdNormSq P v
      have h0 : 0 ≤ psdNormSq P (u + t • v) := hP.psdNormSq_nonneg (u + t • v)
      rw [psdNormSq_add_of_isSymmetric hP.isSymmetric, map_smul, real_inner_smul_right,
        psdNormSq_smul] at h0
      have hmul := mul_nonneg h0 hv_pos.le
      have hsimp : (psdNormSq P u + 2 * (t * ⟪u, P v⟫_ℝ) + t ^ 2 * psdNormSq P v) *
          psdNormSq P v = psdNormSq P u * psdNormSq P v - ⟪u, P v⟫_ℝ ^ 2 := by
        dsimp only [t]
        field_simp [hv]
        ring
      linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (psdSeminorm_nonneg P u)
    (psdSeminorm_nonneg P v)), mul_pow, hP.psdSeminorm_sq u, hP.psdSeminorm_sq v]
  exact Real.sqrt_le_sqrt hdisc

/-- **Seminorm triangle inequality**: for a self-adjoint positive-semidefinite operator `P`,
`psdSeminorm P (u + v) ≤ psdSeminorm P u + psdSeminorm P v`. -/
theorem IsSelfAdjointPSD.psdSeminorm_add_le {P : H →L[ℝ] H} (hP : IsSelfAdjointPSD P)
    (u v : H) : psdSeminorm P (u + v) ≤ psdSeminorm P u + psdSeminorm P v := by
  have hsq : psdSeminorm P (u + v) ^ 2 ≤ (psdSeminorm P u + psdSeminorm P v) ^ 2 := by
    rw [hP.psdSeminorm_sq, psdNormSq_add_of_isSymmetric hP.isSymmetric,
      ← hP.psdSeminorm_sq u, ← hP.psdSeminorm_sq v]
    have hcs := (le_abs_self ⟪u, P v⟫_ℝ).trans (hP.abs_inner_le u v)
    linarith [sq_nonneg (psdSeminorm P u), sq_nonneg (psdSeminorm P v)]
  exact (sq_le_sq₀ (psdSeminorm_nonneg P _)
    (add_nonneg (psdSeminorm_nonneg P u) (psdSeminorm_nonneg P v))).mp hsq

/-- **Loewner order monotonicity**: if `P - E` is self-adjoint positive-semidefinite, then
`psdNormSq E z ≤ psdNormSq P z` for all `z : H`. -/
theorem psdNormSq_le_of_sub_isSelfAdjointPSD {P E : H →L[ℝ] H} (hPE : IsSelfAdjointPSD (P - E))
    (z : H) : psdNormSq E z ≤ psdNormSq P z := by
  have h0 : 0 ≤ ⟪z, (P - E) z⟫_ℝ := hPE.inner_nonneg z
  rw [sub_apply, inner_sub_right] at h0
  rw [psdNormSq_def, psdNormSq_def]
  linarith

/-- **Three-point polarization identity** (symmetric form): for any symmetric operator
`P : H →L[ℝ] H` and all `a, b, c : H`, `⟪P (a - b), b - c⟫_ℝ` equals
`(1 / 2) * psdNormSq P (a - c) - (1 / 2) * psdNormSq P (b - c) - (1 / 2) * psdNormSq P (a - b)`.
-/
theorem inner_sub_eq_half_psdNormSq_of_isSymmetric {P : H →L[ℝ] H} (hP : P.toLinearMap.IsSymmetric)
    (a b c : H) :
    ⟪P (a - b), b - c⟫_ℝ =
      (1 / 2 : ℝ) * psdNormSq P (a - c) - (1 / 2 : ℝ) * psdNormSq P (b - c) -
        (1 / 2 : ℝ) * psdNormSq P (a - b) := by
  have hsum : (a - b) + (b - c) = a - c := sub_add_sub_cancel a b c
  have hexp := psdNormSq_add_of_isSymmetric hP (a - b) (b - c)
  have hsym : ⟪P (a - b), b - c⟫_ℝ = ⟪a - b, P (b - c)⟫_ℝ := hP (a - b) (b - c)
  rw [hsum, ← hsym] at hexp
  linarith

/-- **Three-point polarization identity** for a self-adjoint positive-semidefinite operator `P`. -/
theorem IsSelfAdjointPSD.inner_sub_eq_half_psdNormSq {P : H →L[ℝ] H} (hP : IsSelfAdjointPSD P)
    (a b c : H) :
    ⟪P (a - b), b - c⟫_ℝ =
      (1 / 2 : ℝ) * psdNormSq P (a - c) - (1 / 2 : ℝ) * psdNormSq P (b - c) -
        (1 / 2 : ℝ) * psdNormSq P (a - b) :=
  inner_sub_eq_half_psdNormSq_of_isSymmetric hP.isSymmetric a b c

/-- **Three-point descent inequality**: for a self-adjoint positive-semidefinite operator `P`,
`⟪P (a - b), b - c⟫_ℝ ≤ (1 / 2) * psdNormSq P (a - c) - (1 / 2) * psdNormSq P (b - c)`. -/
theorem IsSelfAdjointPSD.inner_sub_le_half_psdNormSq {P : H →L[ℝ] H} (hP : IsSelfAdjointPSD P)
    (a b c : H) :
    ⟪P (a - b), b - c⟫_ℝ ≤
      (1 / 2 : ℝ) * psdNormSq P (a - c) - (1 / 2 : ℝ) * psdNormSq P (b - c) := by
  have h := hP.inner_sub_eq_half_psdNormSq a b c
  have hnonneg : 0 ≤ psdNormSq P (a - b) := hP.psdNormSq_nonneg (a - b)
  linarith

end Seminorm

/-! ### Symmetric PDHG Block Operator and Threshold Sharpness -/

section SymmBlock

variable {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]

/-- Symmetric block operator `[[α I, A*], [A, α I]]` on the `L²` product `WithLp 2 (X × Λ)`,
mapping `(x, λ)` to `(α x + A* λ, A x + α λ)`. -/
@[expose] def symmBlockOp (α : ℝ) (A : X →L[ℝ] Λ) (A_adj : Λ →L[ℝ] X) :
    WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X Λ).symm.toContinuousLinearMap.comp
    (((α • ContinuousLinearMap.fst ℝ X Λ + A_adj.comp (ContinuousLinearMap.snd ℝ X Λ)).prod
      (A.comp (ContinuousLinearMap.fst ℝ X Λ) + α • ContinuousLinearMap.snd ℝ X Λ)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Λ).toContinuousLinearMap)

/-- Definitional unfolding of `symmBlockOp`. -/
theorem symmBlockOp_def (α : ℝ) (A : X →L[ℝ] Λ) (A_adj : Λ →L[ℝ] X) :
    symmBlockOp α A A_adj =
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Λ).symm.toContinuousLinearMap.comp
        (((α • ContinuousLinearMap.fst ℝ X Λ + A_adj.comp (ContinuousLinearMap.snd ℝ X Λ)).prod
          (A.comp (ContinuousLinearMap.fst ℝ X Λ) + α • ContinuousLinearMap.snd ℝ X Λ)).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ X Λ).toContinuousLinearMap) :=
  rfl

@[simp, grind =]
theorem symmBlockOp_apply (α : ℝ) (A : X →L[ℝ] Λ) (A_adj : Λ →L[ℝ] X)
    (z : WithLp 2 (X × Λ)) :
    symmBlockOp α A A_adj z =
      WithLp.toLp 2 (α • z.ofLp.1 + A_adj z.ofLp.2, A z.ofLp.1 + α • z.ofLp.2) :=
  rfl

/-- Symmetry of `symmBlockOp α A A_adj` under the adjoint pairing `⟪A x, λ⟫_ℝ = ⟪x, A* λ⟫_ℝ`. -/
theorem isSymmetric_symmBlockOp (α : ℝ) {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ) :
    (symmBlockOp α A A_adj).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪symmBlockOp α A A_adj u, v⟫_ℝ = ⟪u, symmBlockOp α A A_adj v⟫_ℝ
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, symmBlockOp_apply, symmBlockOp_apply,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  have h1 : ⟪A_adj u.ofLp.2, v.ofLp.1⟫_ℝ = ⟪u.ofLp.2, A v.ofLp.1⟫_ℝ := by
    rw [real_inner_comm, ← h_adj v.ofLp.1 u.ofLp.2, real_inner_comm]
  have h2 : ⟪A u.ofLp.1, v.ofLp.2⟫_ℝ = ⟪u.ofLp.1, A_adj v.ofLp.2⟫_ℝ := h_adj _ _
  have h3 : ⟪u.ofLp.1, v.ofLp.1⟫_ℝ = ⟪v.ofLp.1, u.ofLp.1⟫_ℝ := real_inner_comm _ _
  have h4 : ⟪u.ofLp.2, v.ofLp.2⟫_ℝ = ⟪v.ofLp.2, u.ofLp.2⟫_ℝ := real_inner_comm _ _
  rw [h1, h2]
  ring

/-- Quadratic form of `symmBlockOp α A A_adj` under the adjoint relation. -/
private theorem psdNormSq_symmBlockOp_eq (α : ℝ) {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ) (z : WithLp 2 (X × Λ)) :
    psdNormSq (symmBlockOp α A A_adj) z =
      α * ‖z.ofLp.1‖ ^ 2 + 2 * ⟪A z.ofLp.1, z.ofLp.2⟫_ℝ + α * ‖z.ofLp.2‖ ^ 2 := by
  rw [psdNormSq_def, WithLp.prod_inner_apply, symmBlockOp_apply, WithLp.ofLp_toLp,
    inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← h_adj z.ofLp.1 z.ofLp.2,
    real_inner_comm z.ofLp.2 (A z.ofLp.1)]
  ring

/-- The symmetric PDHG block operator `symmBlockOp α A A_adj` is self-adjoint positive-semidefinite
whenever `‖A‖ ≤ α`. -/
theorem isSelfAdjointPSD_symmBlockOp {α : ℝ} {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ) (hα : ‖A‖ ≤ α) :
    IsSelfAdjointPSD (symmBlockOp α A A_adj) := by
  refine ⟨isSymmetric_symmBlockOp α h_adj, fun z ↦ ?_⟩
  change 0 ≤ psdNormSq (symmBlockOp α A A_adj) z
  rw [psdNormSq_symmBlockOp_eq α h_adj]
  have hcs : |⟪A z.ofLp.1, z.ofLp.2⟫_ℝ| ≤ ‖A z.ofLp.1‖ * ‖z.ofLp.2‖ :=
    abs_real_inner_le_norm _ _
  have hop : ‖A z.ofLp.1‖ * ‖z.ofLp.2‖ ≤ ‖A‖ * ‖z.ofLp.1‖ * ‖z.ofLp.2‖ :=
    mul_le_mul_of_nonneg_right (A.le_opNorm z.ofLp.1) (norm_nonneg (z.ofLp.2 : Λ))
  have h2ab : 2 * (‖z.ofLp.1‖ * ‖z.ofLp.2‖) ≤ ‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2 := by
    nlinarith [sq_nonneg (‖z.ofLp.1‖ - ‖z.ofLp.2‖)]
  have hnorm_nonneg : 0 ≤ ‖(z.ofLp.1 : X)‖ ^ 2 + ‖(z.ofLp.2 : Λ)‖ ^ 2 :=
    add_nonneg (sq_nonneg ‖(z.ofLp.1 : X)‖) (sq_nonneg ‖(z.ofLp.2 : Λ)‖)
  have hbound : 2 * |⟪A z.ofLp.1, z.ofLp.2⟫_ℝ| ≤ α * (‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2) := by
    calc 2 * |⟪A z.ofLp.1, z.ofLp.2⟫_ℝ|
        ≤ 2 * (‖A‖ * ‖z.ofLp.1‖ * ‖z.ofLp.2‖) := by linarith
      _ = ‖A‖ * (2 * (‖z.ofLp.1‖ * ‖z.ofLp.2‖)) := by ring
      _ ≤ ‖A‖ * (‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2ab (norm_nonneg A)
      _ ≤ α * (‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hα hnorm_nonneg
  linarith [neg_abs_le ⟪A z.ofLp.1, z.ofLp.2⟫_ℝ]

/-- PDHG step-size form: `symmBlockOp (1 / η) A A_adj` is self-adjoint positive-semidefinite when
`0 < η` and `η * ‖A‖ ≤ 1`. -/
theorem isSelfAdjointPSD_symmBlockOp_inv {η : ℝ} {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ) (hη : 0 < η) (hstep : η * ‖A‖ ≤ 1) :
    IsSelfAdjointPSD (symmBlockOp (1 / η) A A_adj) :=
  isSelfAdjointPSD_symmBlockOp h_adj ((le_div_iff₀ hη).mpr (by linarith))

/-- Shifting `symmBlockOp α A A_adj` by `β • I` shifts the diagonal scalar from `α` to `α - β`. -/
theorem sub_symmBlockOp_eq (α β : ℝ) (A : X →L[ℝ] Λ) (A_adj : Λ →L[ℝ] X) :
    symmBlockOp α A A_adj - β • ContinuousLinearMap.id ℝ (WithLp 2 (X × Λ)) =
      symmBlockOp (α - β) A A_adj := by
  apply ContinuousLinearMap.ext
  intro z
  apply WithLp.ofLp_injective 2
  ext <;> simp [sub_smul] <;> abel

/-- Linearized PDHG Loewner condition: `symmBlockOp (1 / η) A A_adj - L • I` is self-adjoint
positive-semidefinite whenever `0 < η` and `η * (L + ‖A‖) ≤ 1`. -/
theorem isSelfAdjointPSD_symmBlockOp_sub_smul_id {η L : ℝ} {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ) (hη : 0 < η)
    (hstep : η * (L + ‖A‖) ≤ 1) :
    IsSelfAdjointPSD (symmBlockOp (1 / η) A A_adj - L • ContinuousLinearMap.id ℝ _) := by
  rw [sub_symmBlockOp_eq]
  refine isSelfAdjointPSD_symmBlockOp h_adj ?_
  have h1 : ‖A‖ + L ≤ 1 / η := (le_div_iff₀ hη).mpr (by linarith)
  linarith

/-- **Sharpness of the PDHG step-size threshold**: if `0 ≤ α` and `α < ‖A‖`, then
`symmBlockOp α A A_adj` is not self-adjoint positive-semidefinite. -/
theorem not_isSelfAdjointPSD_symmBlockOp_of_lt {α : ℝ} {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ) (hα₀ : 0 ≤ α) (hα : α < ‖A‖) :
    ¬ IsSelfAdjointPSD (symmBlockOp α A A_adj) := by
  intro hPSD
  have hex : ∃ x : X, α * ‖x‖ < ‖A x‖ := by
    by_contra hforall
    push Not at hforall
    exact (A.opNorm_le_bound hα₀ hforall).not_gt hα
  obtain ⟨x, hx⟩ := hex
  have hAx_pos : 0 < ‖A x‖ := lt_of_le_of_lt (mul_nonneg hα₀ (norm_nonneg x)) hx
  have hx_pos : 0 < ‖x‖ := by
    by_contra hx0
    have hxz : x = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hx0) (norm_nonneg x))
    simp [hxz] at hx
  let lam : Λ := -((‖x‖ / ‖A x‖) • A x)
  have hquad := hPSD.psdNormSq_nonneg (WithLp.toLp 2 (x, lam))
  rw [psdNormSq_symmBlockOp_eq α h_adj, WithLp.ofLp_toLp] at hquad
  have hlam_norm : ‖lam‖ = ‖x‖ := by
    simp only [lam, norm_neg, norm_smul,
      Real.norm_of_nonneg (div_nonneg (norm_nonneg x) hAx_pos.le)]
    field_simp [hAx_pos.ne']
  have hinner : ⟪A x, lam⟫_ℝ = -(‖x‖ * ‖A x‖) := by
    simp only [lam, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hAx_pos.ne']
  rw [hlam_norm, hinner] at hquad
  have hneg : 2 * ‖x‖ * (α * ‖x‖ - ‖A x‖) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hx)
  linarith

end SymmBlock

/-! ### Degenerate Three-Block ADMM Operator -/

section AdmmBlock

variable {Y X Λ : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]

/-- Degenerate three-block ADMM operator on `WithLp 2 (Y × WithLp 2 (X × Λ))`, representing
`[[0, 0, 0], [0, η A* A, -A*], [0, -A, (1/η) I]]`. -/
@[expose] noncomputable def admmBlockOp (η : ℝ) (A : X →L[ℝ] Λ) (A_adj : Λ →L[ℝ] X) :
    WithLp 2 (Y × WithLp 2 (X × Λ)) →L[ℝ] WithLp 2 (Y × WithLp 2 (X × Λ)) :=
  let eOut := WithLp.prodContinuousLinearEquiv 2 ℝ Y (WithLp 2 (X × Λ))
  let eIn := WithLp.prodContinuousLinearEquiv 2 ℝ X Λ
  let sndXL := ContinuousLinearMap.snd ℝ Y (WithLp 2 (X × Λ))
  let xComp := (ContinuousLinearMap.fst ℝ X Λ).comp (eIn.toContinuousLinearMap.comp sndXL)
  let lComp := (ContinuousLinearMap.snd ℝ X Λ).comp (eIn.toContinuousLinearMap.comp sndXL)
  let innerBlock : Y × WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ) :=
    eIn.symm.toContinuousLinearMap.comp
      ((η • A_adj.comp (A.comp xComp) - A_adj.comp lComp).prod
        (-(A.comp xComp) + (1 / η) • lComp))
  eOut.symm.toContinuousLinearMap.comp
    (((0 : Y × WithLp 2 (X × Λ) →L[ℝ] Y).prod innerBlock).comp eOut.toContinuousLinearMap)

/-- Definitional unfolding of `admmBlockOp`. -/
theorem admmBlockOp_def (η : ℝ) (A : X →L[ℝ] Λ) (A_adj : Λ →L[ℝ] X) :
    admmBlockOp (Y := Y) η A A_adj =
      (WithLp.prodContinuousLinearEquiv 2 ℝ Y (WithLp 2 (X × Λ))).symm.toContinuousLinearMap.comp
        (((0 : Y × WithLp 2 (X × Λ) →L[ℝ] Y).prod
          ((WithLp.prodContinuousLinearEquiv 2 ℝ X Λ).symm.toContinuousLinearMap.comp
            ((η • A_adj.comp (A.comp ((ContinuousLinearMap.fst ℝ X Λ).comp
                ((WithLp.prodContinuousLinearEquiv 2 ℝ X Λ).toContinuousLinearMap.comp
                  (ContinuousLinearMap.snd ℝ Y (WithLp 2 (X × Λ)))))) -
              A_adj.comp ((ContinuousLinearMap.snd ℝ X Λ).comp
                ((WithLp.prodContinuousLinearEquiv 2 ℝ X Λ).toContinuousLinearMap.comp
                  (ContinuousLinearMap.snd ℝ Y (WithLp 2 (X × Λ)))))).prod
              (-(A.comp ((ContinuousLinearMap.fst ℝ X Λ).comp
                  ((WithLp.prodContinuousLinearEquiv 2 ℝ X Λ).toContinuousLinearMap.comp
                    (ContinuousLinearMap.snd ℝ Y (WithLp 2 (X × Λ)))))) +
                (1 / η) • ((ContinuousLinearMap.snd ℝ X Λ).comp
                  ((WithLp.prodContinuousLinearEquiv 2 ℝ X Λ).toContinuousLinearMap.comp
                    (ContinuousLinearMap.snd ℝ Y (WithLp 2 (X × Λ))))))))).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ Y (WithLp 2 (X × Λ))).toContinuousLinearMap) :=
  rfl

@[simp, grind =]
theorem admmBlockOp_apply (η : ℝ) (A : X →L[ℝ] Λ) (A_adj : Λ →L[ℝ] X)
    (z : WithLp 2 (Y × WithLp 2 (X × Λ))) :
    admmBlockOp η A A_adj z =
      WithLp.toLp 2
        ((0 : Y), WithLp.toLp 2
          (η • A_adj (A z.ofLp.2.ofLp.1) - A_adj z.ofLp.2.ofLp.2,
            -A z.ofLp.2.ofLp.1 + (1 / η) • z.ofLp.2.ofLp.2)) :=
  rfl

/-- Symmetry of the three-block ADMM operator under the adjoint pairing
`⟪A x, λ⟫_ℝ = ⟪x, A* λ⟫_ℝ`. -/
theorem isSymmetric_admmBlockOp (η : ℝ) {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ) :
    (admmBlockOp (Y := Y) η A A_adj).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪admmBlockOp η A A_adj u, v⟫_ℝ = ⟪u, admmBlockOp η A A_adj v⟫_ℝ
  simp only [WithLp.prod_inner_apply, admmBlockOp_apply, inner_zero_left, inner_zero_right,
    zero_add, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right]
  have hAA : ⟪A_adj (A u.ofLp.2.ofLp.1), v.ofLp.2.ofLp.1⟫_ℝ =
      ⟪u.ofLp.2.ofLp.1, A_adj (A v.ofLp.2.ofLp.1)⟫_ℝ := by
    calc ⟪A_adj (A u.ofLp.2.ofLp.1), v.ofLp.2.ofLp.1⟫_ℝ
        = ⟪v.ofLp.2.ofLp.1, A_adj (A u.ofLp.2.ofLp.1)⟫_ℝ := real_inner_comm _ _
      _ = ⟪A v.ofLp.2.ofLp.1, A u.ofLp.2.ofLp.1⟫_ℝ := (h_adj _ _).symm
      _ = ⟪A u.ofLp.2.ofLp.1, A v.ofLp.2.ofLp.1⟫_ℝ := real_inner_comm _ _
      _ = ⟪u.ofLp.2.ofLp.1, A_adj (A v.ofLp.2.ofLp.1)⟫_ℝ := h_adj _ _
  have h1 : ⟪A_adj u.ofLp.2.ofLp.2, v.ofLp.2.ofLp.1⟫_ℝ =
      ⟪u.ofLp.2.ofLp.2, A v.ofLp.2.ofLp.1⟫_ℝ := by
    rw [real_inner_comm, ← h_adj v.ofLp.2.ofLp.1 u.ofLp.2.ofLp.2, real_inner_comm]
  have h2 : ⟪A u.ofLp.2.ofLp.1, v.ofLp.2.ofLp.2⟫_ℝ =
      ⟪u.ofLp.2.ofLp.1, A_adj v.ofLp.2.ofLp.2⟫_ℝ := h_adj _ _
  have h3 : ⟪u.ofLp.2.ofLp.2, v.ofLp.2.ofLp.2⟫_ℝ =
      ⟪v.ofLp.2.ofLp.2, u.ofLp.2.ofLp.2⟫_ℝ := real_inner_comm _ _
  rw [hAA, h1, h2, h3]
  ring

/-- **Exact square identity for ADMM**: for `0 < η` and
`h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ`,
`psdNormSq (admmBlockOp η A A_adj) z = ‖√η • A z.ofLp.2.ofLp.1 - (√η)⁻¹ • z.ofLp.2.ofLp.2‖ ^ 2`.
-/
theorem psdNormSq_admmBlockOp_eq {η : ℝ} (hη : 0 < η) {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    (z : WithLp 2 (Y × WithLp 2 (X × Λ))) :
    psdNormSq (admmBlockOp η A A_adj) z =
      ‖Real.sqrt η • A z.ofLp.2.ofLp.1 - (Real.sqrt η)⁻¹ • z.ofLp.2.ofLp.2‖ ^ 2 := by
  have hsq : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη.le
  have hinv_sq : (Real.sqrt η)⁻¹ * (Real.sqrt η)⁻¹ = 1 / η := by
    rw [← mul_inv, hsq, one_div]
  have hcross : Real.sqrt η * (Real.sqrt η)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hη)
  rw [psdNormSq_def, WithLp.prod_inner_apply, admmBlockOp_apply, WithLp.ofLp_toLp,
    inner_zero_right, zero_add, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
    inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_neg_right, ← h_adj z.ofLp.2.ofLp.1 (A z.ofLp.2.ofLp.1),
    ← h_adj z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2, real_inner_comm z.ofLp.2.ofLp.2 (A z.ofLp.2.ofLp.1),
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq (Real.sqrt η • A z.ofLp.2.ofLp.1 -
      (Real.sqrt η)⁻¹ • z.ofLp.2.ofLp.2),
    inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm z.ofLp.2.ofLp.2 (A z.ofLp.2.ofLp.1),
    real_inner_comm (A z.ofLp.2.ofLp.1) z.ofLp.2.ofLp.2]
  have h1 : Real.sqrt η * (Real.sqrt η * ‖A z.ofLp.2.ofLp.1‖ ^ 2) =
      η * ‖A z.ofLp.2.ofLp.1‖ ^ 2 := by
    rw [← mul_assoc, hsq]
  have h2 : Real.sqrt η * ((Real.sqrt η)⁻¹ * ⟪A z.ofLp.2.ofLp.1, z.ofLp.2.ofLp.2⟫_ℝ) =
      ⟪A z.ofLp.2.ofLp.1, z.ofLp.2.ofLp.2⟫_ℝ := by
    rw [← mul_assoc, hcross, one_mul]
  have h3 : (Real.sqrt η)⁻¹ * (Real.sqrt η * ⟪A z.ofLp.2.ofLp.1, z.ofLp.2.ofLp.2⟫_ℝ) =
      ⟪A z.ofLp.2.ofLp.1, z.ofLp.2.ofLp.2⟫_ℝ := by
    rw [← mul_assoc, mul_comm (Real.sqrt η)⁻¹, hcross, one_mul]
  have h4 : (Real.sqrt η)⁻¹ * ((Real.sqrt η)⁻¹ * ‖z.ofLp.2.ofLp.2‖ ^ 2) =
      1 / η * ‖z.ofLp.2.ofLp.2‖ ^ 2 := by
    rw [← mul_assoc, hinv_sq]
  rw [h1, h2, h3, h4]
  ring

/-- The degenerate three-block ADMM operator `admmBlockOp η A A_adj` is self-adjoint
positive-semidefinite for every `η > 0` whenever `h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ`.
-/
theorem isSelfAdjointPSD_admmBlockOp {η : ℝ} (hη : 0 < η) {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ) :
    IsSelfAdjointPSD (admmBlockOp (Y := Y) η A A_adj) := by
  refine ⟨isSymmetric_admmBlockOp η h_adj, fun z ↦ ?_⟩
  change 0 ≤ psdNormSq (admmBlockOp η A A_adj) z
  rw [psdNormSq_admmBlockOp_eq hη h_adj]
  exact sq_nonneg _

end AdmmBlock

/-! ### Euclidean Matrix Bridge -/

section MatrixBridge

/-- Continuous linear operator `EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m` induced by a
rectangular real matrix `M : Matrix m n ℝ`. (For square matrices `P : Matrix n n ℝ`, Mathlib's
`Matrix.toEuclideanCLM (𝕜 := ℝ) P` provides the `StarAlgEquiv` version.) -/
@[expose] noncomputable def rectToEuclideanCLM {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

/-- Definitional unfolding of `PaperLib.Optimization.rectToEuclideanCLM`. -/
theorem rectToEuclideanCLM_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) :
    rectToEuclideanCLM M = (Matrix.toEuclideanLin M).toContinuousLinearMap :=
  rfl

@[simp, grind =]
theorem rectToEuclideanCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    rectToEuclideanCLM M x = Matrix.toEuclideanLin M x :=
  rfl

/-- For square matrices `P : Matrix n n ℝ`, `rectToEuclideanCLM P` coincides with Mathlib's
`Matrix.toEuclideanCLM (𝕜 := ℝ) P`. -/
theorem rectToEuclideanCLM_eq_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) :
    rectToEuclideanCLM P = Matrix.toEuclideanCLM (𝕜 := ℝ) P :=
  rfl

/-- The operator norm of `rectToEuclideanCLM M` equals the `L²` operator norm `‖M‖` under
`Matrix.Norms.L2Operator`. -/
theorem norm_rectToEuclideanCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : ‖rectToEuclideanCLM M‖ = ‖M‖ :=
  (Matrix.l2_opNorm_def M).symm

/-- Transpose adjoint identity for rectangular matrices on Euclidean space:
`⟪rectToEuclideanCLM M x, lam⟫_ℝ = ⟪x, rectToEuclideanCLM Mᵀ lam⟫_ℝ`. -/
theorem inner_rectToEuclideanCLM_eq_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n)
    (lam : EuclideanSpace ℝ m) :
    ⟪rectToEuclideanCLM M x, lam⟫_ℝ = ⟪x, rectToEuclideanCLM Mᵀ lam⟫_ℝ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  calc ⟪rectToEuclideanCLM M x, lam⟫_ℝ
      = ⟪Matrix.toEuclideanLin M x, lam⟫_ℝ := rfl
    _ = ⟪x, (Matrix.toEuclideanLin M).adjoint lam⟫_ℝ := (LinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪x, Matrix.toEuclideanLin Mᵀ lam⟫_ℝ := by rw [← hadj]
    _ = ⟪x, rectToEuclideanCLM Mᵀ lam⟫_ℝ := rfl

/-- The quadratic form `psdNormSq (Matrix.toEuclideanCLM (𝕜 := ℝ) P) z` equals the coordinate
dot-product form `z.ofLp ⬝ᵥ P *ᵥ z.ofLp`. -/
theorem psdNormSq_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℝ)
    (z : EuclideanSpace ℝ n) :
    psdNormSq (Matrix.toEuclideanCLM (𝕜 := ℝ) P) z = z.ofLp ⬝ᵥ P *ᵥ z.ofLp := by
  rw [psdNormSq_def, Matrix.inner_toEuclideanCLM]

/-- The quadratic form `psdNormSq (rectToEuclideanCLM P) z` equals `z.ofLp ⬝ᵥ P *ᵥ z.ofLp`. -/
theorem psdNormSq_rectToEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℝ)
    (z : EuclideanSpace ℝ n) :
    psdNormSq (rectToEuclideanCLM P) z = z.ofLp ⬝ᵥ P *ᵥ z.ofLp := by
  rw [rectToEuclideanCLM_eq_toEuclideanCLM, psdNormSq_toEuclideanCLM]

/-- A real square matrix `P : Matrix n n ℝ` is positive semidefinite if and only if
`Matrix.toEuclideanCLM (𝕜 := ℝ) P` is self-adjoint positive-semidefinite. -/
theorem posSemidef_iff_isSelfAdjointPSD_toEuclideanCLM {n : Type*} [Fintype n]
    [DecidableEq n] {P : Matrix n n ℝ} :
    P.PosSemidef ↔ IsSelfAdjointPSD (Matrix.toEuclideanCLM (𝕜 := ℝ) P) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, isSelfAdjointPSD_iff,
    ← Matrix.isSymmetric_toEuclideanLin_iff, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  constructor
  · rintro ⟨hSym, hPos⟩
    refine ⟨hSym, fun z ↦ ?_⟩
    rw [Matrix.inner_toEuclideanCLM]
    simpa only [star_trivial] using hPos z.ofLp
  · rintro ⟨hSym, hPos⟩
    refine ⟨hSym, fun x ↦ ?_⟩
    have hz := hPos (WithLp.toLp 2 x)
    rw [Matrix.inner_toEuclideanCLM, WithLp.ofLp_toLp] at hz
    simpa only [star_trivial] using hz

/-- A real square matrix `P : Matrix n n ℝ` is positive semidefinite if and only if
`rectToEuclideanCLM P` is self-adjoint positive-semidefinite. -/
theorem posSemidef_iff_isSelfAdjointPSD_rectToEuclideanCLM {n : Type*} [Fintype n]
    [DecidableEq n] {P : Matrix n n ℝ} :
    P.PosSemidef ↔ IsSelfAdjointPSD (rectToEuclideanCLM P) := by
  rw [rectToEuclideanCLM_eq_toEuclideanCLM]
  exact posSemidef_iff_isSelfAdjointPSD_toEuclideanCLM

end MatrixBridge

/-! ### Finite-Dimensional `Fin 2` Benchmarks -/

section Benchmarks

/-- **Degenerate PSD seminorm witness on `EuclideanSpace ℝ (Fin 2)`**: the diagonal projection
`diag(1, 0)` induces a nonzero self-adjoint positive-semidefinite operator whose seminorm vanishes
on the nonzero vector `(0, 1)`. -/
theorem exists_degenerate_isSelfAdjointPSD_fin2 :
    ∃ P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsSelfAdjointPSD P ∧ P ≠ 0 ∧
        ∃ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 ∧ psdSeminorm P z = 0 := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let P := Matrix.toEuclideanCLM (𝕜 := ℝ) D
  have hD : D.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      interval_cases i <;> interval_cases j <;> simp [D]
    · simp only [D, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, star_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hx0 : 0 ≤ x 0 * (1 * x 0) := by
        rw [one_mul]
        exact mul_self_nonneg (x 0)
      have hx1 : x 1 * (0 * x 1) = 0 := by ring
      linarith
  have hPSD : IsSelfAdjointPSD P := posSemidef_iff_isSelfAdjointPSD_toEuclideanCLM.mp hD
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hPne : P ≠ 0 := by
    intro h0
    have happly : P e₀ = 0 := by simp [h0]
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) happly
    simp [P, D, e₀, Matrix.mulVec_diagonal] at hcoord
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0
    simp [e₁] at hcoord
  have he₁_zero : psdSeminorm P e₁ = 0 := by
    rw [psdSeminorm_def, ← psdNormSq_def, psdNormSq_toEuclideanCLM]
    have hdot : e₁.ofLp ⬝ᵥ D *ᵥ e₁.ofLp = 0 := by
      simp [e₁, D, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
    rw [hdot, Real.sqrt_zero]
  exact ⟨P, hPSD, hPne, e₁, he₁_ne, he₁_zero⟩

/-- **Threshold sharpness witness on `EuclideanSpace ℝ (Fin 2)`**: for `A = id` (with `‖A‖ = 1`),
the symmetric PDHG block operator `symmBlockOp α A A` fails to be self-adjoint PSD at `α = 1 / 2`
while becoming self-adjoint PSD at `α = 1`. -/
theorem exists_not_isSelfAdjointPSD_symmBlockOp_fin2 :
    ∃ A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A lam⟫_ℝ) ∧
        ¬ IsSelfAdjointPSD (symmBlockOp (1 / 2 : ℝ) A A) ∧
        IsSelfAdjointPSD (symmBlockOp (1 : ℝ) A A) := by
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hadj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A lam⟫_ℝ := fun _ _ ↦ rfl
  have hnorm : ‖A‖ = 1 := ContinuousLinearMap.norm_id
  have hnot : ¬ IsSelfAdjointPSD (symmBlockOp (1 / 2 : ℝ) A A) :=
    not_isSelfAdjointPSD_symmBlockOp_of_lt hadj (by norm_num) (by rw [hnorm]; norm_num)
  have hok : IsSelfAdjointPSD (symmBlockOp (1 : ℝ) A A) :=
    isSelfAdjointPSD_symmBlockOp hadj (by rw [hnorm])
  exact ⟨A, hadj, hnot, hok⟩

end Benchmarks

end PaperLib.Optimization

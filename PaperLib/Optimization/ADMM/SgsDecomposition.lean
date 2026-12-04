/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.SubspaceGradientDescent
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Symmetric Gauss–Seidel Block Decomposition, Multi-Block KKT Theory, and Rank-One Inversion

This module develops the operator-theoretic, variational, and matrix-algebraic foundations of the
symmetric Gauss–Seidel based alternating direction method of multipliers (`sGS-ADMM`):

1. **Finite-Dimensional SPD Inversion and Coercivity**: bounded inverse `spdInv` of a symmetric
   positive definite operator on a finite-dimensional real inner product space, preserving `IsSPD`
   and guaranteeing quadratic coercivity.
2. **Symmetric Gauss–Seidel (sGS) Block Schur-Complement Decomposition** on finite-dimensional
   real inner product spaces `X₁, X₂`: given `IsSPD Q₁₁`, `IsSPD Q₂₂`, and `Q₁₂ : X₂ →L[ℝ] X₁`,
   the 3-step backward–forward sweep `x̂₁ → x₂⁺ → x₁⁺` is equivalent to solving the proximal
   majorized system `(Q + S) x⁺ = r + S xᵏ` where `S = blockOp 0 0 0 (Q₁₂† Q₁₁⁻¹ Q₁₂)` is
   self-adjoint positive semidefinite, and `Q + S` admits an exact block Cholesky factorization
   guaranteeing strict positive definiteness even when `Q` itself is singular.
3. **Multi-Block `sGS-ADMM` Primal–Dual KKT and Saddle-Point Theory**: primal composite objective,
   augmented Lagrangian, Lagrange dual objective, weak duality, strong duality, primal/dual
   optimality from KKT, and full equivalence between augmented-Lagrangian saddle points and KKT
   solutions.
4. **Rank-One Sherman–Morrison–Woodbury Matrix Inverse Formula**: explicit two-sided inverse
   of `a • 1 + b • vecMulVec v v` over any field, specialized to the Laplacian-Gram system
   `I + σ (2 n I - 2 e eᵀ)`.

## Main declarations

* **SPD inversion & coercivity**: `Optimization.spdEquiv`, `Optimization.spdInv`,
  `Optimization.apply_spdInv`, `Optimization.spdInv_apply`, `Optimization.isSPD_spdInv`,
  `Optimization.IsSPD.exists_coercive`.
* **Block operators & sGS decomposition**: `Optimization.blockOp`, `Optimization.blockQuadOp`,
  `Optimization.sgsProxOp`, `Optimization.isSelfAdjoint_sgsProxOp`,
  `Optimization.inner_sgsProxOp_nonneg`, `Optimization.sgsUpperFactor`,
  `Optimization.sgsLowerFactor`, `Optimization.sgsDiagFactor`,
  `Optimization.blockQuadOp_add_sgsProxOp_eq_cholesky`,
  `Optimization.isSPD_blockQuadOp_add_sgsProxOp`,
  `Optimization.exists_coercive_blockQuadOp_add_sgsProxOp`, `Optimization.sgsSweepHat`,
  `Optimization.sgsSweepX₂`, `Optimization.sgsSweepX₁`, `Optimization.sgsSweep`,
  `Optimization.sgsSweep_decomposition`, `Optimization.isMinOn_sgsMajorizedQuad_iff`,
  `Optimization.isMinOn_sgsSweepHat_iff`, `Optimization.isMinOn_sgsSweepX₂_iff`,
  `Optimization.isMinOn_sgsSweepX₁_iff`.
* **Multi-block `sGS-ADMM` KKT & duality**: `Optimization.sgsAdmmPrimalObj`,
  `Optimization.sgsAdmmAugLag`, `Optimization.sgsAdmmDualObj`, `Optimization.IsSgsAdmmKKT`,
  `Optimization.IsSgsAdmmSaddlePoint`, `Optimization.sgsAdmmDualObj_le_primalObj`,
  `Optimization.IsSgsAdmmKKT.primal_optimal`, `Optimization.IsSgsAdmmKKT.dual_optimal`,
  `Optimization.IsSgsAdmmKKT.strong_duality`, `Optimization.isSgsAdmmSaddlePoint_iff_kkt`.
* **Rank-one Sherman–Morrison–Woodbury inverse**:
  `Optimization.smul_one_add_smul_vecMulVec_mul_inv`,
  `Optimization.inv_mul_smul_one_add_smul_vecMulVec`,
  `Optimization.isUnit_smul_one_add_smul_vecMulVec`,
  `Optimization.inv_smul_one_add_smul_vecMulVec`,
  `Optimization.one_add_smul_laplacianGram_eq`, `Optimization.laplacianGram_mul_inv_eq_one`,
  `Optimization.inv_mul_laplacianGram_eq_one`, `Optimization.isUnit_one_add_smul_laplacianGram`,
  `Optimization.inv_one_add_smul_laplacianGram`.
-/

@[expose] public section
noncomputable section

open Matrix Set
open scoped RealInnerProductSpace

namespace Optimization

/-! ### 1. Finite-dimensional SPD inversion and coercivity -/

section SpdInversion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Continuous linear equivalence induced by a finite-dimensional SPD operator `Q : H →L[ℝ] H`. -/
def spdEquiv {Q : H →L[ℝ] H} (hQ : IsSPD Q) : H ≃L[ℝ] H :=
  (LinearEquiv.ofBijective Q.toLinearMap
    ⟨hQ.injective, LinearMap.injective_iff_surjective.mp hQ.injective⟩).toContinuousLinearEquiv

theorem spdEquiv_def {Q : H →L[ℝ] H} (hQ : IsSPD Q) :
    spdEquiv hQ = (LinearEquiv.ofBijective Q.toLinearMap
      ⟨hQ.injective, LinearMap.injective_iff_surjective.mp hQ.injective⟩).toContinuousLinearEquiv :=
  rfl

@[simp, grind =]
theorem spdEquiv_apply {Q : H →L[ℝ] H} (hQ : IsSPD Q) (x : H) : spdEquiv hQ x = Q x := rfl

/-- Totalized inverse of a finite-dimensional SPD operator `Q : H →L[ℝ] H` (returns `0` when
`Q` is not SPD). -/
def spdInv (Q : H →L[ℝ] H) : H →L[ℝ] H := by
  classical exact if h : IsSPD Q then (spdEquiv h).symm.toContinuousLinearMap else 0

theorem spdInv_def (Q : H →L[ℝ] H) :
    spdInv Q = @dite (H →L[ℝ] H) (IsSPD Q) (Classical.propDecidable _)
      (fun h ↦ (spdEquiv h).symm.toContinuousLinearMap) (fun _ ↦ 0) :=
  rfl

/-- Right-inverse property `Q (spdInv Q x) = x` when `Q` is SPD. -/
@[simp, grind =]
theorem apply_spdInv {Q : H →L[ℝ] H} (hQ : IsSPD Q) (x : H) : Q (spdInv Q x) = x := by
  simp only [spdInv_def, hQ, ↓reduceDIte]
  exact (spdEquiv hQ).apply_symm_apply x

/-- Left-inverse property `spdInv Q (Q x) = x` when `Q` is SPD. -/
@[simp, grind =]
theorem spdInv_apply {Q : H →L[ℝ] H} (hQ : IsSPD Q) (x : H) : spdInv Q (Q x) = x := by
  simp only [spdInv_def, hQ, ↓reduceDIte]
  exact (spdEquiv hQ).symm_apply_apply x

/-- Operator right-inverse composition `Q.comp (spdInv Q) = id` when `Q` is SPD. -/
theorem comp_spdInv {Q : H →L[ℝ] H} (hQ : IsSPD Q) :
    Q.comp (spdInv Q) = ContinuousLinearMap.id ℝ H := by
  ext x; exact apply_spdInv hQ x

/-- Operator left-inverse composition `(spdInv Q).comp Q = id` when `Q` is SPD. -/
theorem spdInv_comp {Q : H →L[ℝ] H} (hQ : IsSPD Q) :
    (spdInv Q).comp Q = ContinuousLinearMap.id ℝ H := by
  ext x; exact spdInv_apply hQ x

/-- The inverse of a finite-dimensional SPD operator is again SPD. -/
theorem isSPD_spdInv {Q : H →L[ℝ] H} (hQ : IsSPD Q) : IsSPD (spdInv Q) := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    calc ⟪spdInv Q u, v⟫ = ⟪spdInv Q u, Q (spdInv Q v)⟫ := by rw [apply_spdInv hQ]
      _ = ⟪Q (spdInv Q u), spdInv Q v⟫ := hQ.inner_symm _ _
      _ = ⟪u, spdInv Q v⟫ := by rw [apply_spdInv hQ]
  · have hinv : spdInv Q x ≠ 0 := fun h0 ↦ hx (by rw [← apply_spdInv hQ x, h0, map_zero])
    calc 0 < ⟪spdInv Q x, Q (spdInv Q x)⟫ := hQ.inner_pos hinv
      _ = ⟪spdInv Q x, x⟫ := by rw [apply_spdInv hQ]
      _ = ⟪x, spdInv Q x⟫ := real_inner_comm _ _

/-- **Finite-dimensional coercivity of SPD operators**: every SPD operator `Q` on a
finite-dimensional real inner product space satisfies `c * ‖x‖ ^ 2 ≤ ⟪x, Q x⟫` for some
`c > 0`. -/
theorem IsSPD.exists_coercive {Q : H →L[ℝ] H} (hQ : IsSPD Q) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪x, Q x⟫ := by
  by_cases hnt : Nontrivial H
  · have hne : (Metric.sphere (0 : H) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    have hcont : Continuous (fun x : H ↦ ⟪x, Q x⟫) := continuous_id.inner Q.continuous
    obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : H) 1).exists_isMinOn hne hcont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hx₀; norm_num at hx₀
    refine ⟨⟪x₀, Q x₀⟫, hQ.inner_pos hx₀_ne, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : H) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hnorm.ne']
      have hle : ⟪x₀, Q x₀⟫ ≤ ⟪‖x‖⁻¹ • x, Q (‖x‖⁻¹ • x)⟫ := hmin hu
      rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)
      have hsimp : ‖x‖⁻¹ * (‖x‖⁻¹ * ⟪x, Q x⟫) * ‖x‖ ^ 2 = ⟪x, Q x⟫ := by
        field_simp [hnorm.ne']
      rwa [hsimp] at hmul
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Subsingleton.elim x 0]; simp

end SpdInversion

/-! ### 2. Block operators and Symmetric Gauss–Seidel Schur-complement decomposition -/

section BlockOperators

variable {X₁ X₂ : Type*}
  [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂]

/-- `2 × 2` block continuous linear operator on `WithLp 2 (X₁ × X₂)` mapping
`(x₁, x₂) ↦ (A x₁ + B x₂, C x₁ + D x₂)`. -/
def blockOp (A : X₁ →L[ℝ] X₁) (B : X₂ →L[ℝ] X₁) (C : X₁ →L[ℝ] X₂) (D : X₂ →L[ℝ] X₂) :
    WithLp 2 (X₁ × X₂) →L[ℝ] WithLp 2 (X₁ × X₂) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ X₁ X₂
  e.symm.toContinuousLinearMap.comp
    (((A.comp (ContinuousLinearMap.fst ℝ X₁ X₂) + B.comp (ContinuousLinearMap.snd ℝ X₁ X₂)).prod
      (C.comp (ContinuousLinearMap.fst ℝ X₁ X₂) + D.comp (ContinuousLinearMap.snd ℝ X₁ X₂))).comp
      e.toContinuousLinearMap)

theorem blockOp_def (A : X₁ →L[ℝ] X₁) (B : X₂ →L[ℝ] X₁) (C : X₁ →L[ℝ] X₂) (D : X₂ →L[ℝ] X₂) :
    blockOp A B C D =
      (WithLp.prodContinuousLinearEquiv 2 ℝ X₁ X₂).symm.toContinuousLinearMap.comp
        (((A.comp (ContinuousLinearMap.fst ℝ X₁ X₂) +
            B.comp (ContinuousLinearMap.snd ℝ X₁ X₂)).prod
          (C.comp (ContinuousLinearMap.fst ℝ X₁ X₂) +
            D.comp (ContinuousLinearMap.snd ℝ X₁ X₂))).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ X₁ X₂).toContinuousLinearMap) :=
  rfl

@[simp, grind =]
theorem blockOp_apply_fst (A : X₁ →L[ℝ] X₁) (B : X₂ →L[ℝ] X₁) (C : X₁ →L[ℝ] X₂)
    (D : X₂ →L[ℝ] X₂) (u : WithLp 2 (X₁ × X₂)) :
    (blockOp A B C D u).fst = A u.fst + B u.snd :=
  rfl

@[simp, grind =]
theorem blockOp_apply_snd (A : X₁ →L[ℝ] X₁) (B : X₂ →L[ℝ] X₁) (C : X₁ →L[ℝ] X₂)
    (D : X₂ →L[ℝ] X₂) (u : WithLp 2 (X₁ × X₂)) :
    (blockOp A B C D u).snd = C u.fst + D u.snd :=
  rfl

/-- Addition of `2 × 2` block operators is entrywise. -/
theorem blockOp_add (A₁ A₂ : X₁ →L[ℝ] X₁) (B₁ B₂ : X₂ →L[ℝ] X₁)
    (C₁ C₂ : X₁ →L[ℝ] X₂) (D₁ D₂ : X₂ →L[ℝ] X₂) :
    blockOp A₁ B₁ C₁ D₁ + blockOp A₂ B₂ C₂ D₂ =
      blockOp (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext u
  apply WithLp.ofLp_injective 2
  ext
  · simp only [add_apply, WithLp.ofLp_add, Prod.fst_add, WithLp.ofLp_fst, blockOp_apply_fst]
    abel
  · simp only [add_apply, WithLp.ofLp_add, Prod.snd_add, WithLp.ofLp_snd, blockOp_apply_snd]
    abel

/-- Composition of `2 × 2` block operators follows block matrix multiplication. -/
theorem blockOp_comp (A₁ A₂ : X₁ →L[ℝ] X₁) (B₁ B₂ : X₂ →L[ℝ] X₁)
    (C₁ C₂ : X₁ →L[ℝ] X₂) (D₁ D₂ : X₂ →L[ℝ] X₂) :
    (blockOp A₁ B₁ C₁ D₁).comp (blockOp A₂ B₂ C₂ D₂) =
      blockOp (A₁.comp A₂ + B₁.comp C₂) (A₁.comp B₂ + B₁.comp D₂)
        (C₁.comp A₂ + D₁.comp C₂) (C₁.comp B₂ + D₁.comp D₂) := by
  ext u
  apply WithLp.ofLp_injective 2
  ext
  · simp only [ContinuousLinearMap.comp_apply, WithLp.ofLp_fst, blockOp_apply_fst,
      blockOp_apply_snd, add_apply, map_add]
    abel
  · simp only [ContinuousLinearMap.comp_apply, WithLp.ofLp_snd, blockOp_apply_fst,
      blockOp_apply_snd, add_apply, map_add]
    abel

/-- Block-diagonal Cholesky factor `[[Q₁₁, 0], [0, Q₂₂]]`. -/
def sgsDiagFactor (Q₁₁ : X₁ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) :
    WithLp 2 (X₁ × X₂) →L[ℝ] WithLp 2 (X₁ × X₂) :=
  blockOp Q₁₁ 0 0 Q₂₂

theorem sgsDiagFactor_def (Q₁₁ : X₁ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) :
    sgsDiagFactor Q₁₁ Q₂₂ = blockOp Q₁₁ 0 0 Q₂₂ :=
  rfl

end BlockOperators

section SgsDecomposition

variable {X₁ X₂ : Type*}
  [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [FiniteDimensional ℝ X₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [FiniteDimensional ℝ X₂]

/-- Adjoint of a `2 × 2` block operator on `WithLp 2 (X₁ × X₂)`. -/
theorem adjoint_blockOp (A : X₁ →L[ℝ] X₁) (B : X₂ →L[ℝ] X₁) (C : X₁ →L[ℝ] X₂) (D : X₂ →L[ℝ] X₂) :
    (blockOp A B C D).adjoint = blockOp A.adjoint C.adjoint B.adjoint D.adjoint := by
  ext u
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, blockOp_apply_fst,
    blockOp_apply_snd, inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_right]
  ring

/-- Symmetric `2 × 2` block quadratic operator `[[Q₁₁, Q₁₂], [Q₁₂†, Q₂₂]]` on
`WithLp 2 (X₁ × X₂)`. -/
def blockQuadOp (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) :
    WithLp 2 (X₁ × X₂) →L[ℝ] WithLp 2 (X₁ × X₂) :=
  blockOp Q₁₁ Q₁₂ Q₁₂.adjoint Q₂₂

theorem blockQuadOp_def (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) :
    blockQuadOp Q₁₁ Q₁₂ Q₂₂ = blockOp Q₁₁ Q₁₂ Q₁₂.adjoint Q₂₂ :=
  rfl

@[simp, grind =]
theorem blockQuadOp_apply_fst (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂)
    (u : WithLp 2 (X₁ × X₂)) :
    (blockQuadOp Q₁₁ Q₁₂ Q₂₂ u).fst = Q₁₁ u.fst + Q₁₂ u.snd :=
  rfl

@[simp, grind =]
theorem blockQuadOp_apply_snd (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂)
    (u : WithLp 2 (X₁ × X₂)) :
    (blockQuadOp Q₁₁ Q₁₂ Q₂₂ u).snd = Q₁₂.adjoint u.fst + Q₂₂ u.snd :=
  rfl

/-- `blockQuadOp Q₁₁ Q₁₂ Q₂₂` is self-adjoint whenever `Q₁₁` and `Q₂₂` are self-adjoint. -/
theorem isSelfAdjoint_blockQuadOp {Q₁₁ : X₁ →L[ℝ] X₁} (hQ₁₁ : IsSelfAdjoint Q₁₁)
    (Q₁₂ : X₂ →L[ℝ] X₁) {Q₂₂ : X₂ →L[ℝ] X₂} (hQ₂₂ : IsSelfAdjoint Q₂₂) :
    IsSelfAdjoint (blockQuadOp Q₁₁ Q₁₂ Q₂₂) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', blockQuadOp_def, adjoint_blockOp,
    hQ₁₁.adjoint_eq, hQ₂₂.adjoint_eq, ContinuousLinearMap.adjoint_adjoint]

/-- The symmetric Gauss–Seidel proximal operator `S = [[0, 0], [0, Q₁₂† Q₁₁⁻¹ Q₁₂]]` on
`WithLp 2 (X₁ × X₂)`. -/
def sgsProxOp (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) :
    WithLp 2 (X₁ × X₂) →L[ℝ] WithLp 2 (X₁ × X₂) :=
  blockOp 0 0 0 (Q₁₂.adjoint.comp ((spdInv Q₁₁).comp Q₁₂))

theorem sgsProxOp_def (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) :
    sgsProxOp Q₁₁ Q₁₂ = blockOp 0 0 0 (Q₁₂.adjoint.comp ((spdInv Q₁₁).comp Q₁₂)) :=
  rfl

@[simp, grind =]
theorem sgsProxOp_apply_fst (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁)
    (u : WithLp 2 (X₁ × X₂)) :
    (sgsProxOp Q₁₁ Q₁₂ u).fst = 0 := by
  rw [sgsProxOp_def, blockOp_apply_fst]; simp

@[simp, grind =]
theorem sgsProxOp_apply_snd (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁)
    (u : WithLp 2 (X₁ × X₂)) :
    (sgsProxOp Q₁₁ Q₁₂ u).snd = Q₁₂.adjoint (spdInv Q₁₁ (Q₁₂ u.snd)) := by
  rw [sgsProxOp_def, blockOp_apply_snd]; simp

/-- `sgsProxOp Q₁₁ Q₁₂` is self-adjoint whenever `Q₁₁` is SPD. -/
theorem isSelfAdjoint_sgsProxOp {Q₁₁ : X₁ →L[ℝ] X₁} (hQ₁₁ : IsSPD Q₁₁) (Q₁₂ : X₂ →L[ℝ] X₁) :
    IsSelfAdjoint (sgsProxOp Q₁₁ Q₁₂) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', sgsProxOp_def, adjoint_blockOp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, (isSPD_spdInv hQ₁₁).isSelfAdjoint.adjoint_eq,
    ContinuousLinearMap.comp_assoc, map_zero, map_zero, map_zero]

/-- Quadratic form of `sgsProxOp`: `⟪u, S u⟫ = ⟪Q₁₂ u₂, Q₁₁⁻¹ (Q₁₂ u₂)⟫`. -/
theorem inner_sgsProxOp_eq (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) (u : WithLp 2 (X₁ × X₂)) :
    ⟪u, sgsProxOp Q₁₁ Q₁₂ u⟫ = ⟪Q₁₂ (WithLp.ofLp u).2, spdInv Q₁₁ (Q₁₂ (WithLp.ofLp u).2)⟫ := by
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, sgsProxOp_apply_fst,
    sgsProxOp_apply_snd, inner_zero_right, zero_add, ContinuousLinearMap.adjoint_inner_right]

/-- `sgsProxOp Q₁₁ Q₁₂` is positive semidefinite whenever `Q₁₁` is SPD. -/
theorem inner_sgsProxOp_nonneg {Q₁₁ : X₁ →L[ℝ] X₁} (hQ₁₁ : IsSPD Q₁₁) (Q₁₂ : X₂ →L[ℝ] X₁)
    (u : WithLp 2 (X₁ × X₂)) : 0 ≤ ⟪u, sgsProxOp Q₁₁ Q₁₂ u⟫ := by
  rw [inner_sgsProxOp_eq]
  exact (isSPD_spdInv hQ₁₁).inner_nonneg _

omit [FiniteDimensional ℝ X₂] in
/-- Upper unit block-triangular Cholesky factor `[[I, Q₁₁⁻¹ Q₁₂], [0, I]]`. -/
def sgsUpperFactor (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) :
    WithLp 2 (X₁ × X₂) →L[ℝ] WithLp 2 (X₁ × X₂) :=
  blockOp (ContinuousLinearMap.id ℝ X₁) ((spdInv Q₁₁).comp Q₁₂) 0 (ContinuousLinearMap.id ℝ X₂)

omit [FiniteDimensional ℝ X₂] in
theorem sgsUpperFactor_def (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) :
    sgsUpperFactor Q₁₁ Q₁₂ =
      blockOp (ContinuousLinearMap.id ℝ X₁) ((spdInv Q₁₁).comp Q₁₂) 0
        (ContinuousLinearMap.id ℝ X₂) :=
  rfl

/-- Lower unit block-triangular Cholesky factor `[[I, 0], [Q₁₂† Q₁₁⁻¹, I]]`. -/
def sgsLowerFactor (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) :
    WithLp 2 (X₁ × X₂) →L[ℝ] WithLp 2 (X₁ × X₂) :=
  blockOp (ContinuousLinearMap.id ℝ X₁) 0 (Q₁₂.adjoint.comp (spdInv Q₁₁))
    (ContinuousLinearMap.id ℝ X₂)

theorem sgsLowerFactor_def (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) :
    sgsLowerFactor Q₁₁ Q₁₂ =
      blockOp (ContinuousLinearMap.id ℝ X₁) 0 (Q₁₂.adjoint.comp (spdInv Q₁₁))
        (ContinuousLinearMap.id ℝ X₂) :=
  rfl

/-- The adjoint of `sgsUpperFactor Q₁₁ Q₁₂` is `sgsLowerFactor Q₁₁ Q₁₂` when `Q₁₁` is SPD. -/
theorem adjoint_sgsUpperFactor {Q₁₁ : X₁ →L[ℝ] X₁} (hQ₁₁ : IsSPD Q₁₁) (Q₁₂ : X₂ →L[ℝ] X₁) :
    (sgsUpperFactor Q₁₁ Q₁₂).adjoint = sgsLowerFactor Q₁₁ Q₁₂ := by
  rw [sgsUpperFactor_def, sgsLowerFactor_def, adjoint_blockOp, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.adjoint_id, map_zero, ContinuousLinearMap.adjoint_comp,
    (isSPD_spdInv hQ₁₁).isSelfAdjoint.adjoint_eq]

/-- **Block Cholesky factorization**: `Q + S = L D U`, where
`L = [[I, 0], [Q₁₂† Q₁₁⁻¹, I]]`, `D = [[Q₁₁, 0], [0, Q₂₂]]`, and
`U = [[I, Q₁₁⁻¹ Q₁₂], [0, I]] = L†`. -/
theorem blockQuadOp_add_sgsProxOp_eq_cholesky {Q₁₁ : X₁ →L[ℝ] X₁} (hQ₁₁ : IsSPD Q₁₁)
    (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) :
    blockQuadOp Q₁₁ Q₁₂ Q₂₂ + sgsProxOp Q₁₁ Q₁₂ =
      (sgsLowerFactor Q₁₁ Q₁₂).comp
        ((sgsDiagFactor Q₁₁ Q₂₂).comp (sgsUpperFactor Q₁₁ Q₁₂)) := by
  rw [blockQuadOp_def, sgsProxOp_def, blockOp_add, sgsLowerFactor_def, sgsDiagFactor_def,
    sgsUpperFactor_def, blockOp_comp, blockOp_comp]
  have h1 : Q₁₁.comp ((spdInv Q₁₁).comp Q₁₂) = Q₁₂ := by
    rw [← ContinuousLinearMap.comp_assoc, comp_spdInv hQ₁₁, ContinuousLinearMap.id_comp]
  have h2 : (Q₁₂.adjoint.comp (spdInv Q₁₁)).comp Q₁₁ = Q₁₂.adjoint := by
    rw [ContinuousLinearMap.comp_assoc, spdInv_comp hQ₁₁, ContinuousLinearMap.comp_id]
  simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero, zero_add, h1, h2]
  congr 1
  rw [add_comm, ContinuousLinearMap.comp_assoc]

/-- Quadratic form expansion via the block Cholesky factorization. -/
theorem inner_blockQuadOp_add_sgsProxOp {Q₁₁ : X₁ →L[ℝ] X₁} (hQ₁₁ : IsSPD Q₁₁)
    (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (u : WithLp 2 (X₁ × X₂)) :
    ⟪u, (blockQuadOp Q₁₁ Q₁₂ Q₂₂ + sgsProxOp Q₁₁ Q₁₂) u⟫ =
      ⟪(WithLp.ofLp u).1 + spdInv Q₁₁ (Q₁₂ (WithLp.ofLp u).2),
        Q₁₁ ((WithLp.ofLp u).1 + spdInv Q₁₁ (Q₁₂ (WithLp.ofLp u).2))⟫ +
      ⟪(WithLp.ofLp u).2, Q₂₂ (WithLp.ofLp u).2⟫ := by
  rw [blockQuadOp_add_sgsProxOp_eq_cholesky hQ₁₁ Q₁₂ Q₂₂, ← adjoint_sgsUpperFactor hQ₁₁ Q₁₂,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply]
  simp only [sgsUpperFactor_def, sgsDiagFactor_def, WithLp.ofLp_fst, WithLp.ofLp_snd,
    blockOp_apply_fst, blockOp_apply_snd, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, zero_apply, zero_add, add_zero]

/-- **Block Cholesky Strict Positive Definiteness**: whenever `Q₁₁` and `Q₂₂` are SPD,
`Q + sgsProxOp Q₁₁ Q₁₂` is SPD even if `Q` itself is merely positive semidefinite or singular. -/
theorem isSPD_blockQuadOp_add_sgsProxOp {Q₁₁ : X₁ →L[ℝ] X₁} (hQ₁₁ : IsSPD Q₁₁)
    (Q₁₂ : X₂ →L[ℝ] X₁) {Q₂₂ : X₂ →L[ℝ] X₂} (hQ₂₂ : IsSPD Q₂₂) :
    IsSPD (blockQuadOp Q₁₁ Q₁₂ Q₂₂ + sgsProxOp Q₁₁ Q₁₂) := by
  refine ⟨(isSelfAdjoint_blockQuadOp hQ₁₁.isSelfAdjoint Q₁₂ hQ₂₂.isSelfAdjoint).add
    (isSelfAdjoint_sgsProxOp hQ₁₁ Q₁₂), fun u hu ↦ ?_⟩
  rw [inner_blockQuadOp_add_sgsProxOp hQ₁₁ Q₁₂ Q₂₂ u]
  by_cases hu₂ : (WithLp.ofLp u).2 = 0
  · have hu₁ : (WithLp.ofLp u).1 ≠ 0 := fun h1 ↦ hu (by
      apply WithLp.ofLp_injective 2; exact Prod.ext h1 hu₂)
    rw [hu₂, map_zero, map_zero, add_zero, map_zero, inner_zero_right, add_zero]
    exact hQ₁₁.inner_pos hu₁
  · linarith [hQ₁₁.inner_nonneg ((WithLp.ofLp u).1 + spdInv Q₁₁ (Q₁₂ (WithLp.ofLp u).2)),
      hQ₂₂.inner_pos hu₂]

/-- Coercivity of `Q + sgsProxOp Q₁₁ Q₁₂` whenever `Q₁₁` and `Q₂₂` are SPD. -/
theorem exists_coercive_blockQuadOp_add_sgsProxOp {Q₁₁ : X₁ →L[ℝ] X₁} (hQ₁₁ : IsSPD Q₁₁)
    (Q₁₂ : X₂ →L[ℝ] X₁) {Q₂₂ : X₂ →L[ℝ] X₂} (hQ₂₂ : IsSPD Q₂₂) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : WithLp 2 (X₁ × X₂),
      c * ‖u‖ ^ 2 ≤ ⟪u, (blockQuadOp Q₁₁ Q₁₂ Q₂₂ + sgsProxOp Q₁₁ Q₁₂) u⟫ :=
  (isSPD_blockQuadOp_add_sgsProxOp hQ₁₁ Q₁₂ hQ₂₂).exists_coercive

omit [FiniteDimensional ℝ X₂] in
/-- Step 1 (backward half-sweep) of the 3-step sGS update:
`x̂₁ = Q₁₁⁻¹ (r₁ - Q₁₂ x₂ᵏ)`. -/
def sgsSweepHat (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) (r₁ : X₁) (x₂k : X₂) : X₁ :=
  spdInv Q₁₁ (r₁ - Q₁₂ x₂k)

omit [FiniteDimensional ℝ X₂] in
theorem sgsSweepHat_def (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) (r₁ : X₁) (x₂k : X₂) :
    sgsSweepHat Q₁₁ Q₁₂ r₁ x₂k = spdInv Q₁₁ (r₁ - Q₁₂ x₂k) :=
  rfl

/-- Step 2 (middle block update) of the 3-step sGS update:
`x₂⁺ = Q₂₂⁻¹ (r₂ - Q₁₂† x̂₁)`. -/
def sgsSweepX₂ (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂)
    (r₁ : X₁) (r₂ : X₂) (x₂k : X₂) : X₂ :=
  spdInv Q₂₂ (r₂ - Q₁₂.adjoint (sgsSweepHat Q₁₁ Q₁₂ r₁ x₂k))

theorem sgsSweepX₂_def (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂)
    (r₁ : X₁) (r₂ : X₂) (x₂k : X₂) :
    sgsSweepX₂ Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k =
      spdInv Q₂₂ (r₂ - Q₁₂.adjoint (sgsSweepHat Q₁₁ Q₁₂ r₁ x₂k)) :=
  rfl

/-- Step 3 (forward half-sweep) of the 3-step sGS update:
`x₁⁺ = Q₁₁⁻¹ (r₁ - Q₁₂ x₂⁺)`. -/
def sgsSweepX₁ (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂)
    (r₁ : X₁) (r₂ : X₂) (x₂k : X₂) : X₁ :=
  spdInv Q₁₁ (r₁ - Q₁₂ (sgsSweepX₂ Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k))

theorem sgsSweepX₁_def (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂)
    (r₁ : X₁) (r₂ : X₂) (x₂k : X₂) :
    sgsSweepX₁ Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k =
      spdInv Q₁₁ (r₁ - Q₁₂ (sgsSweepX₂ Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k)) :=
  rfl

/-- Combined 3-step backward–forward Symmetric Gauss–Seidel sweep output `(x₁⁺, x₂⁺)` in
`WithLp 2 (X₁ × X₂)`. -/
def sgsSweep (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂)
    (r₁ : X₁) (r₂ : X₂) (x₂k : X₂) : WithLp 2 (X₁ × X₂) :=
  WithLp.toLp 2 (sgsSweepX₁ Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k, sgsSweepX₂ Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k)

theorem sgsSweep_def (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂)
    (r₁ : X₁) (r₂ : X₂) (x₂k : X₂) :
    sgsSweep Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k =
      WithLp.toLp 2 (sgsSweepX₁ Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k, sgsSweepX₂ Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k) :=
  rfl

@[simp, grind =]
theorem sgsSweep_fst (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂)
    (r₁ : X₁) (r₂ : X₂) (x₂k : X₂) :
    (sgsSweep Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k).fst = sgsSweepX₁ Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k :=
  rfl

@[simp, grind =]
theorem sgsSweep_snd (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂)
    (r₁ : X₁) (r₂ : X₂) (x₂k : X₂) :
    (sgsSweep Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k).snd = sgsSweepX₂ Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k :=
  rfl

/-- **sGS Block Schur-Complement Decomposition Identity (Li–Sun–Toh)**: the 3-step sweep
`x⁺ = sgsSweep Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂ᵏ` satisfies
`Q x⁺ + sgsProxOp Q₁₁ Q₁₂ (x⁺ - xᵏ) = (r₁, r₂)` for every `x₁ᵏ : X₁`. -/
theorem sgsSweep_decomposition {Q₁₁ : X₁ →L[ℝ] X₁} (hQ₁₁ : IsSPD Q₁₁)
    (Q₁₂ : X₂ →L[ℝ] X₁) {Q₂₂ : X₂ →L[ℝ] X₂} (hQ₂₂ : IsSPD Q₂₂)
    (r₁ : X₁) (r₂ : X₂) (x₁k : X₁) (x₂k : X₂) :
    blockQuadOp Q₁₁ Q₁₂ Q₂₂ (sgsSweep Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k) +
        sgsProxOp Q₁₁ Q₁₂ (sgsSweep Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k - WithLp.toLp 2 (x₁k, x₂k)) =
      WithLp.toLp 2 (r₁, r₂) := by
  set xHat := sgsSweepHat Q₁₁ Q₁₂ r₁ x₂k
  set x₂' := sgsSweepX₂ Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k
  set x₁' := sgsSweepX₁ Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k
  have h0 : Q₁₁ xHat = r₁ - Q₁₂ x₂k := apply_spdInv hQ₁₁ _
  have h1 : Q₁₁ x₁' = r₁ - Q₁₂ x₂' := apply_spdInv hQ₁₁ _
  have h2 : Q₂₂ x₂' = r₂ - Q₁₂.adjoint xHat := apply_spdInv hQ₂₂ _
  have hhat : xHat = x₁' + spdInv Q₁₁ (Q₁₂ (x₂' - x₂k)) := by
    apply hQ₁₁.injective
    rw [h0, map_add, h1, apply_spdInv hQ₁₁, map_sub]
    abel
  apply WithLp.ofLp_injective 2
  ext
  · simp only [WithLp.ofLp_add, Prod.fst_add, WithLp.ofLp_fst, blockQuadOp_apply_fst,
      sgsSweep_fst, sgsSweep_snd, sgsProxOp_apply_fst, add_zero]
    rw [h1]; abel
  · simp only [WithLp.ofLp_add, Prod.snd_add, WithLp.ofLp_snd, blockQuadOp_apply_snd,
      sgsSweep_fst, sgsSweep_snd, sgsProxOp_apply_snd]
    change Q₁₂.adjoint x₁' + Q₂₂ x₂' + Q₁₂.adjoint (spdInv Q₁₁ (Q₁₂ (x₂' - x₂k))) = r₂
    rw [h2, hhat, map_add]; abel

/-- **Proximal-majorized quadratic optimality characterization of the sGS sweep**:
`u = sgsSweep Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂ᵏ` if and only if `u` globally minimizes
`v ↦ quadraticEnergy Q r v + (1 / 2) * ⟪v - xᵏ, S (v - xᵏ)⟫`. -/
theorem isMinOn_sgsMajorizedQuad_iff {Q₁₁ : X₁ →L[ℝ] X₁} (hQ₁₁ : IsSPD Q₁₁)
    (Q₁₂ : X₂ →L[ℝ] X₁) {Q₂₂ : X₂ →L[ℝ] X₂} (hQ₂₂ : IsSPD Q₂₂)
    (r₁ : X₁) (r₂ : X₂) (x₁k : X₁) (x₂k : X₂) (u : WithLp 2 (X₁ × X₂)) :
    IsMinOn (fun v : WithLp 2 (X₁ × X₂) ↦
        quadraticEnergy (blockQuadOp Q₁₁ Q₁₂ Q₂₂) (WithLp.toLp 2 (r₁, r₂)) v +
          (1 / 2 : ℝ) * ⟪v - WithLp.toLp 2 (x₁k, x₂k),
            sgsProxOp Q₁₁ Q₁₂ (v - WithLp.toLp 2 (x₁k, x₂k))⟫)
        Set.univ u ↔
      u = sgsSweep Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k := by
  set Q := blockQuadOp Q₁₁ Q₁₂ Q₂₂
  set S := sgsProxOp Q₁₁ Q₁₂
  set r := WithLp.toLp 2 (r₁, r₂)
  set xk := WithLp.toLp 2 (x₁k, x₂k)
  have hS : IsSelfAdjoint S := isSelfAdjoint_sgsProxOp hQ₁₁ Q₁₂
  have hQS : IsSPD (Q + S) := isSPD_blockQuadOp_add_sgsProxOp hQ₁₁ Q₁₂ hQ₂₂
  have hrewrite : ∀ v : WithLp 2 (X₁ × X₂),
      quadraticEnergy Q r v + (1 / 2 : ℝ) * ⟪v - xk, S (v - xk)⟫ =
        quadraticEnergy (Q + S) (r + S xk) v + (1 / 2 : ℝ) * ⟪xk, S xk⟫ := fun v ↦ by
    have hsymm : ⟪xk, S v⟫ = ⟪v, S xk⟫ := by
      rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right, hS.adjoint_eq,
        real_inner_comm]
    simp only [quadraticEnergy_def, add_apply, map_sub, inner_add_right,
      inner_sub_left, inner_sub_right]
    rw [hsymm]; ring
  have hmin_iff : IsMinOn (fun v ↦ quadraticEnergy Q r v + (1 / 2 : ℝ) * ⟪v - xk, S (v - xk)⟫)
      Set.univ u ↔ IsMinOn (quadraticEnergy (Q + S) (r + S xk)) Set.univ u := by
    simp only [isMinOn_univ_iff, hrewrite]
    exact ⟨fun h v ↦ by linarith [h v], fun h v ↦ by linarith [h v]⟩
  rw [hmin_iff, isMinOn_quadraticEnergy_iff_eq hQS]
  have hdecomp : (Q + S) (sgsSweep Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k) = r + S xk := by
    have h := sgsSweep_decomposition hQ₁₁ Q₁₂ hQ₂₂ r₁ r₂ x₁k x₂k
    change Q (sgsSweep Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k) + S (sgsSweep Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k - xk) = r at h
    rw [map_sub] at h
    rw [add_apply]
    exact eq_add_of_sub_eq (by rw [← h]; abel)
  exact ⟨fun h ↦ hQS.injective (h.trans hdecomp.symm), fun h ↦ h ▸ hdecomp⟩

/-- Step 1 (`sgsSweepHat`) uniquely minimizes the block quadratic in `x₁` holding `x₂ = x₂ᵏ`. -/
theorem isMinOn_sgsSweepHat_iff {Q₁₁ : X₁ →L[ℝ] X₁} (hQ₁₁ : IsSPD Q₁₁)
    (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (r₁ : X₁) (r₂ : X₂) (x₂k : X₂) (x₁ : X₁) :
    IsMinOn (fun v₁ : X₁ ↦
        quadraticEnergy (blockQuadOp Q₁₁ Q₁₂ Q₂₂) (WithLp.toLp 2 (r₁, r₂))
          (WithLp.toLp 2 (v₁, x₂k)))
        Set.univ x₁ ↔
      x₁ = sgsSweepHat Q₁₁ Q₁₂ r₁ x₂k := by
  have hrew : ∀ v₁ : X₁,
      quadraticEnergy (blockQuadOp Q₁₁ Q₁₂ Q₂₂) (WithLp.toLp 2 (r₁, r₂))
          (WithLp.toLp 2 (v₁, x₂k)) =
        quadraticEnergy Q₁₁ (r₁ - Q₁₂ x₂k) v₁ + quadraticEnergy Q₂₂ r₂ x₂k := fun v₁ ↦ by
    simp only [quadraticEnergy_def, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
      blockQuadOp_apply_fst, blockQuadOp_apply_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      inner_add_right, inner_sub_right]
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm (Q₁₂ x₂k) v₁]
    ring
  have hiff : IsMinOn (fun v₁ : X₁ ↦
      quadraticEnergy (blockQuadOp Q₁₁ Q₁₂ Q₂₂) (WithLp.toLp 2 (r₁, r₂))
        (WithLp.toLp 2 (v₁, x₂k)))
      Set.univ x₁ ↔ IsMinOn (quadraticEnergy Q₁₁ (r₁ - Q₁₂ x₂k)) Set.univ x₁ := by
    simp only [isMinOn_univ_iff, hrew]
    exact ⟨fun h v ↦ by linarith [h v], fun h v ↦ by linarith [h v]⟩
  rw [hiff, isMinOn_quadraticEnergy_iff_eq hQ₁₁]
  exact ⟨fun h ↦ by rw [sgsSweepHat_def, ← h, spdInv_apply hQ₁₁],
    fun h ↦ by rw [h, sgsSweepHat_def, apply_spdInv hQ₁₁]⟩

/-- Step 2 (`sgsSweepX₂`) uniquely minimizes the block quadratic in `x₂` holding `x₁ = x̂₁`. -/
theorem isMinOn_sgsSweepX₂_iff (Q₁₁ : X₁ →L[ℝ] X₁) (Q₁₂ : X₂ →L[ℝ] X₁)
    {Q₂₂ : X₂ →L[ℝ] X₂} (hQ₂₂ : IsSPD Q₂₂) (r₁ : X₁) (r₂ : X₂) (x₂k x₂ : X₂) :
    IsMinOn (fun v₂ : X₂ ↦
        quadraticEnergy (blockQuadOp Q₁₁ Q₁₂ Q₂₂) (WithLp.toLp 2 (r₁, r₂))
          (WithLp.toLp 2 (sgsSweepHat Q₁₁ Q₁₂ r₁ x₂k, v₂)))
        Set.univ x₂ ↔
      x₂ = sgsSweepX₂ Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k := by
  set xHat := sgsSweepHat Q₁₁ Q₁₂ r₁ x₂k
  have hrew : ∀ v₂ : X₂,
      quadraticEnergy (blockQuadOp Q₁₁ Q₁₂ Q₂₂) (WithLp.toLp 2 (r₁, r₂))
          (WithLp.toLp 2 (xHat, v₂)) =
        quadraticEnergy Q₂₂ (r₂ - Q₁₂.adjoint xHat) v₂ + quadraticEnergy Q₁₁ r₁ xHat := fun v₂ ↦ by
    simp only [quadraticEnergy_def, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
      blockQuadOp_apply_fst, blockQuadOp_apply_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      inner_add_right, inner_sub_right]
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm (Q₁₂ v₂) xHat]
    ring
  have hiff : IsMinOn (fun v₂ : X₂ ↦
      quadraticEnergy (blockQuadOp Q₁₁ Q₁₂ Q₂₂) (WithLp.toLp 2 (r₁, r₂))
        (WithLp.toLp 2 (xHat, v₂)))
      Set.univ x₂ ↔ IsMinOn (quadraticEnergy Q₂₂ (r₂ - Q₁₂.adjoint xHat)) Set.univ x₂ := by
    simp only [isMinOn_univ_iff, hrew]
    exact ⟨fun h v ↦ by linarith [h v], fun h v ↦ by linarith [h v]⟩
  rw [hiff, isMinOn_quadraticEnergy_iff_eq hQ₂₂]
  exact ⟨fun h ↦ by rw [sgsSweepX₂_def, ← h, spdInv_apply hQ₂₂],
    fun h ↦ by rw [h, sgsSweepX₂_def, apply_spdInv hQ₂₂]⟩

/-- Step 3 (`sgsSweepX₁`) uniquely minimizes the block quadratic in `x₁` holding `x₂ = x₂⁺`. -/
theorem isMinOn_sgsSweepX₁_iff {Q₁₁ : X₁ →L[ℝ] X₁} (hQ₁₁ : IsSPD Q₁₁)
    (Q₁₂ : X₂ →L[ℝ] X₁) (Q₂₂ : X₂ →L[ℝ] X₂) (r₁ : X₁) (r₂ : X₂) (x₂k : X₂) (x₁ : X₁) :
    IsMinOn (fun v₁ : X₁ ↦
        quadraticEnergy (blockQuadOp Q₁₁ Q₁₂ Q₂₂) (WithLp.toLp 2 (r₁, r₂))
          (WithLp.toLp 2 (v₁, sgsSweepX₂ Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k)))
        Set.univ x₁ ↔
      x₁ = sgsSweepX₁ Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k :=
  isMinOn_sgsSweepHat_iff hQ₁₁ Q₁₂ Q₂₂ r₁ r₂ (sgsSweepX₂ Q₁₁ Q₁₂ Q₂₂ r₁ r₂ x₂k) x₁

end SgsDecomposition

/-! ### 3. Multi-block `sGS-ADMM`: KKT optimality, duality, and saddle points -/

section SgsAdmmTheory

variable {X₁ X₂ Y : Type*}
  [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [FiniteDimensional ℝ X₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [FiniteDimensional ℝ X₂]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private lemma eq_zero_of_linear_quad_nonneg {H : Type*} [NormedAddCommGroup H]
    {g : H} {C : ℝ} (h : ∀ ε : ℝ, 0 ≤ ε * ‖g‖ ^ 2 + ε ^ 2 * C) :
    g = 0 := by
  by_contra hg
  have ha : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  let t : ℝ := ‖g‖ ^ 2 / (2 * (|C| + 1))
  have ht : 0 < t := div_pos ha (by positivity)
  have hneg := h (-t)
  have hle : ‖g‖ ^ 2 ≤ t * C := by
    have h1 : 0 ≤ t * (-(‖g‖ ^ 2) + t * C) := by linear_combination hneg
    linarith [nonneg_of_mul_nonneg_right h1 ht]
  have htc : t * C ≤ t * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) ht.le
  have hmul : 2 * (|C| + 1) * (t * |C|) = ‖g‖ ^ 2 * |C| := by dsimp only [t]; field_simp
  nlinarith [abs_nonneg C]

private lemma quad_taylor_diff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {M : H →L[ℝ] H} (hM : IsSelfAdjoint M) (b u v : H) :
    ((1 / 2 : ℝ) * ⟪v, M v⟫ - ⟪b, v⟫) - ((1 / 2 : ℝ) * ⟪u, M u⟫ - ⟪b, u⟫) =
      ⟪M u - b, v - u⟫ + (1 / 2 : ℝ) * ⟪v - u, M (v - u)⟫ := by
  have hv : v = u + (v - u) := by abel
  have h1 : ⟪v - u, M u⟫ = ⟪M u, v - u⟫ := real_inner_comm (M u) (v - u)
  have h2 : ⟪u, M (v - u)⟫ = ⟪M u, v - u⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hM.adjoint_eq]
  have hexp : ⟪v, M v⟫ = ⟪u, M u⟫ + 2 * ⟪M u, v - u⟫ + ⟪v - u, M (v - u)⟫ := by
    conv_lhs => rw [hv]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, h1, h2]; ring
  have hb : ⟪b, v⟫ = ⟪b, u⟫ + ⟪b, v - u⟫ := by
    conv_lhs => rw [hv]; rw [inner_add_right]
  have hsub : ⟪M u - b, v - u⟫ = ⟪M u, v - u⟫ - ⟪b, v - u⟫ := inner_sub_left _ _ _
  linarith

/-- Primal composite objective for the 2-block quadratic + nonsmooth problem:
`(1/2)⟪x₁, M₁ x₁⟫ - ⟪b₁, x₁⟫ + c₁ + (1/2)⟪x₂, M₂ x₂⟫ - ⟪b₂, x₂⟫ + c₂ + g(y)`. -/
def sgsAdmmPrimalObj (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂) (b₁ : X₁) (b₂ : X₂)
    (c₁ c₂ : ℝ) (g : Y → EReal) (x₁ : X₁) (x₂ : X₂) (y : Y) : EReal :=
  (((1 / 2 : ℝ) * ⟪x₁, M₁ x₁⟫ - ⟪b₁, x₁⟫ + c₁ +
      ((1 / 2 : ℝ) * ⟪x₂, M₂ x₂⟫ - ⟪b₂, x₂⟫ + c₂) : ℝ) : EReal) + g y

omit [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] in
theorem sgsAdmmPrimalObj_def (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂) (b₁ : X₁) (b₂ : X₂)
    (c₁ c₂ : ℝ) (g : Y → EReal) (x₁ : X₁) (x₂ : X₂) (y : Y) :
    sgsAdmmPrimalObj M₁ M₂ b₁ b₂ c₁ c₂ g x₁ x₂ y =
      (((1 / 2 : ℝ) * ⟪x₁, M₁ x₁⟫ - ⟪b₁, x₁⟫ + c₁ +
          ((1 / 2 : ℝ) * ⟪x₂, M₂ x₂⟫ - ⟪b₂, x₂⟫ + c₂) : ℝ) : EReal) + g y :=
  rfl

/-- Augmented Lagrangian `ℒ̂_σ(x₁, x₂, y; z)` for the split constraint `A₁ x₁ + A₂ x₂ - y = 0`. -/
def sgsAdmmAugLag (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂) (b₁ : X₁) (b₂ : X₂) (c₁ c₂ : ℝ)
    (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (g : Y → EReal) (σ : ℝ)
    (x₁ : X₁) (x₂ : X₂) (y z : Y) : EReal :=
  sgsAdmmPrimalObj M₁ M₂ b₁ b₂ c₁ c₂ g x₁ x₂ y +
    ((-⟪z, A₁ x₁ + A₂ x₂ - y⟫ + (σ / 2) * ‖A₁ x₁ + A₂ x₂ - y‖ ^ 2 : ℝ) : EReal)

omit [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂] [FiniteDimensional ℝ Y] in
theorem sgsAdmmAugLag_def (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂) (b₁ : X₁) (b₂ : X₂) (c₁ c₂ : ℝ)
    (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (g : Y → EReal) (σ : ℝ)
    (x₁ : X₁) (x₂ : X₂) (y z : Y) :
    sgsAdmmAugLag M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g σ x₁ x₂ y z =
      sgsAdmmPrimalObj M₁ M₂ b₁ b₂ c₁ c₂ g x₁ x₂ y +
        ((-⟪z, A₁ x₁ + A₂ x₂ - y⟫ + (σ / 2) * ‖A₁ x₁ + A₂ x₂ - y‖ ^ 2 : ℝ) : EReal) :=
  rfl

/-- Lagrangian dual objective `d(z) = inf_{x₁, x₂, y} { f(x₁, x₂) + g(y) - ⟪z, A₁ x₁ + A₂ x₂ - y⟫ }`
associated with the split problem. -/
def sgsAdmmDualObj (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂) (b₁ : X₁) (b₂ : X₂) (c₁ c₂ : ℝ)
    (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (g : Y → EReal) (z : Y) : EReal :=
  ⨅ p : X₁ × X₂ × Y,
    (sgsAdmmPrimalObj M₁ M₂ b₁ b₂ c₁ c₂ g p.1 p.2.1 p.2.2 +
      ((-⟪z, A₁ p.1 + A₂ p.2.1 - p.2.2⟫ : ℝ) : EReal))

omit [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂] [FiniteDimensional ℝ Y] in
theorem sgsAdmmDualObj_def (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂) (b₁ : X₁) (b₂ : X₂) (c₁ c₂ : ℝ)
    (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (g : Y → EReal) (z : Y) :
    sgsAdmmDualObj M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g z =
      ⨅ p : X₁ × X₂ × Y,
        (sgsAdmmPrimalObj M₁ M₂ b₁ b₂ c₁ c₂ g p.1 p.2.1 p.2.2 +
          ((-⟪z, A₁ p.1 + A₂ p.2.1 - p.2.2⟫ : ℝ) : EReal)) :=
  rfl

/-- KKT optimality system for the multi-block split problem:
`A₁ x₁ + A₂ x₂ - y = 0`, `M₁ x₁ - b₁ - A₁† z = 0`, `M₂ x₂ - b₂ - A₂† z = 0`, and
`-z ∈ ∂g(y)`. -/
def IsSgsAdmmKKT (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂) (b₁ : X₁) (b₂ : X₂)
    (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (g : Y → EReal) (x₁ : X₁) (x₂ : X₂) (y z : Y) : Prop :=
  A₁ x₁ + A₂ x₂ - y = 0 ∧
    M₁ x₁ - b₁ - A₁.adjoint z = 0 ∧
    M₂ x₂ - b₂ - A₂.adjoint z = 0 ∧
    -z ∈ TauCeti.subdifferential (innerₗ Y) g y

theorem isSgsAdmmKKT_def (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂) (b₁ : X₁) (b₂ : X₂)
    (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (g : Y → EReal) (x₁ : X₁) (x₂ : X₂) (y z : Y) :
    IsSgsAdmmKKT M₁ M₂ b₁ b₂ A₁ A₂ g x₁ x₂ y z ↔
      A₁ x₁ + A₂ x₂ - y = 0 ∧
        M₁ x₁ - b₁ - A₁.adjoint z = 0 ∧
        M₂ x₂ - b₂ - A₂.adjoint z = 0 ∧
        -z ∈ TauCeti.subdifferential (innerₗ Y) g y :=
  Iff.rfl

@[simp, grind =]
theorem isSgsAdmmKKT_iff {M₁ : X₁ →L[ℝ] X₁} {M₂ : X₂ →L[ℝ] X₂} {b₁ : X₁} {b₂ : X₂}
    {A₁ : X₁ →L[ℝ] Y} {A₂ : X₂ →L[ℝ] Y} {g : Y → EReal} {x₁ : X₁} {x₂ : X₂} {y z : Y} :
    IsSgsAdmmKKT M₁ M₂ b₁ b₂ A₁ A₂ g x₁ x₂ y z ↔
      A₁ x₁ + A₂ x₂ - y = 0 ∧
        M₁ x₁ - b₁ - A₁.adjoint z = 0 ∧
        M₂ x₂ - b₂ - A₂.adjoint z = 0 ∧
        -z ∈ TauCeti.subdifferential (innerₗ Y) g y :=
  Iff.rfl

/-- Augmented-Lagrangian saddle-point predicate for `(x₁, x₂, y; z)`. -/
def IsSgsAdmmSaddlePoint (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂) (b₁ : X₁) (b₂ : X₂) (c₁ c₂ : ℝ)
    (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (g : Y → EReal) (σ : ℝ)
    (x₁ : X₁) (x₂ : X₂) (y z : Y) : Prop :=
  g y ≠ ⊥ ∧ g y ≠ ⊤ ∧
    (∀ z', sgsAdmmAugLag M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g σ x₁ x₂ y z' ≤
      sgsAdmmAugLag M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g σ x₁ x₂ y z) ∧
    (∀ x₁' x₂' y', sgsAdmmAugLag M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g σ x₁ x₂ y z ≤
      sgsAdmmAugLag M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g σ x₁' x₂' y' z)

omit [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂] [FiniteDimensional ℝ Y] in
theorem isSgsAdmmSaddlePoint_def (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂) (b₁ : X₁) (b₂ : X₂)
    (c₁ c₂ : ℝ) (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (g : Y → EReal) (σ : ℝ)
    (x₁ : X₁) (x₂ : X₂) (y z : Y) :
    IsSgsAdmmSaddlePoint M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g σ x₁ x₂ y z ↔
      g y ≠ ⊥ ∧ g y ≠ ⊤ ∧
        (∀ z', sgsAdmmAugLag M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g σ x₁ x₂ y z' ≤
          sgsAdmmAugLag M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g σ x₁ x₂ y z) ∧
        (∀ x₁' x₂' y', sgsAdmmAugLag M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g σ x₁ x₂ y z ≤
          sgsAdmmAugLag M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g σ x₁' x₂' y' z) :=
  Iff.rfl

omit [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂] [FiniteDimensional ℝ Y] in
/-- **Weak duality**: for any feasible `(x₁, x₂, y)` and any dual variable `z`,
`sgsAdmmDualObj ... z ≤ sgsAdmmPrimalObj ... x₁ x₂ y`. -/
theorem sgsAdmmDualObj_le_primalObj (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂) (b₁ : X₁) (b₂ : X₂)
    (c₁ c₂ : ℝ) (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (g : Y → EReal)
    {x₁ : X₁} {x₂ : X₂} {y : Y} (hfeas : A₁ x₁ + A₂ x₂ - y = 0) (z : Y) :
    sgsAdmmDualObj M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g z ≤
      sgsAdmmPrimalObj M₁ M₂ b₁ b₂ c₁ c₂ g x₁ x₂ y := by
  refine (iInf_le _ (x₁, x₂, y)).trans_eq ?_
  rw [hfeas, inner_zero_right, neg_zero, EReal.coe_zero, add_zero]

private lemma kkt_le_augLag {M₁ : X₁ →L[ℝ] X₁} {M₂ : X₂ →L[ℝ] X₂} {b₁ : X₁} {b₂ : X₂}
    {c₁ c₂ : ℝ} {A₁ : X₁ →L[ℝ] Y} {A₂ : X₂ →L[ℝ] Y} {g : Y → EReal} {σ : ℝ}
    (hM₁ : IsSelfAdjoint M₁) (hM₁_psd : ∀ u, 0 ≤ ⟪u, M₁ u⟫)
    (hM₂ : IsSelfAdjoint M₂) (hM₂_psd : ∀ u, 0 ≤ ⟪u, M₂ u⟫) (hσ : 0 ≤ σ)
    {x₁ : X₁} {x₂ : X₂} {y z : Y}
    (hkkt : IsSgsAdmmKKT M₁ M₂ b₁ b₂ A₁ A₂ g x₁ x₂ y z) (x₁' : X₁) (x₂' : X₂) (y' : Y) :
    sgsAdmmPrimalObj M₁ M₂ b₁ b₂ c₁ c₂ g x₁ x₂ y ≤
      sgsAdmmAugLag M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g σ x₁' x₂' y' z := by
  obtain ⟨hfeas, hx₁, hx₂, hsub⟩ := hkkt
  have hy_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ Y) hsub
  have hy_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hsub
  have hgy : g y = ((g y).toReal : EReal) := (EReal.coe_toReal hy_top hy_bot).symm
  rw [sgsAdmmPrimalObj_def, sgsAdmmAugLag_def, sgsAdmmPrimalObj_def]
  induction hgy' : g y' using EReal.rec with
  | bot => exact (TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ Y) hsub y' hgy').elim
  | top => rw [EReal.coe_add_top, EReal.top_add_coe]; exact le_top
  | coe gy' =>
    have hsub' := TauCeti.add_le_of_mem_subdifferential (innerₗ Y) hsub y'
    rw [hgy, hgy', innerₗ_apply_apply, inner_neg_right, ← EReal.coe_add, EReal.coe_le_coe_iff]
      at hsub'
    rw [hgy, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have ht₁ := quad_taylor_diff hM₁ b₁ x₁ x₁'
    have ht₂ := quad_taylor_diff hM₂ b₂ x₂ x₂'
    have h1 : ⟪M₁ x₁ - b₁, x₁' - x₁⟫ = ⟪z, A₁ (x₁' - x₁)⟫ := by
      rw [show M₁ x₁ - b₁ = A₁.adjoint z from sub_eq_zero.mp hx₁,
        ContinuousLinearMap.adjoint_inner_left]
    have h2 : ⟪M₂ x₂ - b₂, x₂' - x₂⟫ = ⟪z, A₂ (x₂' - x₂)⟫ := by
      rw [show M₂ x₂ - b₂ = A₂.adjoint z from sub_eq_zero.mp hx₂,
        ContinuousLinearMap.adjoint_inner_left]
    have hsum : ⟪z, A₁ (x₁' - x₁)⟫ + ⟪z, A₂ (x₂' - x₂)⟫ - ⟪y' - y, z⟫ -
        ⟪z, A₁ x₁' + A₂ x₂' - y'⟫ = 0 := by
      rw [show ⟪y' - y, z⟫ = ⟪z, y' - y⟫ from real_inner_comm z (y' - y),
        ← inner_add_right, ← inner_sub_right, ← inner_sub_right,
        map_sub, map_sub, show A₁ x₁' - A₁ x₁ + (A₂ x₂' - A₂ x₂) - (y' - y) -
          (A₁ x₁' + A₂ x₂' - y') = -(A₁ x₁ + A₂ x₂ - y) by abel, hfeas, neg_zero, inner_zero_right]
    nlinarith [hM₁_psd (x₁' - x₁), hM₂_psd (x₂' - x₂),
      mul_nonneg (div_nonneg hσ zero_le_two) (sq_nonneg ‖A₁ x₁' + A₂ x₂' - y'‖)]

/-- Every KKT point `(x₁, x₂, y, z)` achieves **strong duality**
`sgsAdmmDualObj ... z = sgsAdmmPrimalObj ... x₁ x₂ y`. -/
theorem IsSgsAdmmKKT.strong_duality {M₁ : X₁ →L[ℝ] X₁} {M₂ : X₂ →L[ℝ] X₂} {b₁ : X₁} {b₂ : X₂}
    (c₁ c₂ : ℝ) {A₁ : X₁ →L[ℝ] Y} {A₂ : X₂ →L[ℝ] Y} {g : Y → EReal}
    (hM₁ : IsSelfAdjoint M₁) (hM₁_psd : ∀ u, 0 ≤ ⟪u, M₁ u⟫)
    (hM₂ : IsSelfAdjoint M₂) (hM₂_psd : ∀ u, 0 ≤ ⟪u, M₂ u⟫)
    {x₁ : X₁} {x₂ : X₂} {y z : Y} (hkkt : IsSgsAdmmKKT M₁ M₂ b₁ b₂ A₁ A₂ g x₁ x₂ y z) :
    sgsAdmmDualObj M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g z =
      sgsAdmmPrimalObj M₁ M₂ b₁ b₂ c₁ c₂ g x₁ x₂ y := by
  refine le_antisymm (sgsAdmmDualObj_le_primalObj M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g hkkt.1 z) ?_
  refine le_iInf fun p ↦ ?_
  simpa only [sgsAdmmAugLag_def, zero_div, zero_mul, add_zero] using
    kkt_le_augLag (c₁ := c₁) (c₂ := c₂) (σ := 0) hM₁ hM₁_psd hM₂ hM₂_psd le_rfl hkkt p.1 p.2.1 p.2.2

/-- Every KKT point yields a **global optimal solution** of the constrained primal problem. -/
theorem IsSgsAdmmKKT.primal_optimal {M₁ : X₁ →L[ℝ] X₁} {M₂ : X₂ →L[ℝ] X₂} {b₁ : X₁} {b₂ : X₂}
    (c₁ c₂ : ℝ) {A₁ : X₁ →L[ℝ] Y} {A₂ : X₂ →L[ℝ] Y} {g : Y → EReal}
    (hM₁ : IsSelfAdjoint M₁) (hM₁_psd : ∀ u, 0 ≤ ⟪u, M₁ u⟫)
    (hM₂ : IsSelfAdjoint M₂) (hM₂_psd : ∀ u, 0 ≤ ⟪u, M₂ u⟫)
    {x₁ : X₁} {x₂ : X₂} {y z : Y} (hkkt : IsSgsAdmmKKT M₁ M₂ b₁ b₂ A₁ A₂ g x₁ x₂ y z)
    {x₁' : X₁} {x₂' : X₂} {y' : Y} (hfeas' : A₁ x₁' + A₂ x₂' - y' = 0) :
    sgsAdmmPrimalObj M₁ M₂ b₁ b₂ c₁ c₂ g x₁ x₂ y ≤
      sgsAdmmPrimalObj M₁ M₂ b₁ b₂ c₁ c₂ g x₁' x₂' y' :=
  (hkkt.strong_duality c₁ c₂ hM₁ hM₁_psd hM₂ hM₂_psd).symm.trans_le
    (sgsAdmmDualObj_le_primalObj M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g hfeas' z)

/-- Every KKT point yields a **global optimal solution** of the Lagrangian dual problem. -/
theorem IsSgsAdmmKKT.dual_optimal {M₁ : X₁ →L[ℝ] X₁} {M₂ : X₂ →L[ℝ] X₂} {b₁ : X₁} {b₂ : X₂}
    (c₁ c₂ : ℝ) {A₁ : X₁ →L[ℝ] Y} {A₂ : X₂ →L[ℝ] Y} {g : Y → EReal}
    (hM₁ : IsSelfAdjoint M₁) (hM₁_psd : ∀ u, 0 ≤ ⟪u, M₁ u⟫)
    (hM₂ : IsSelfAdjoint M₂) (hM₂_psd : ∀ u, 0 ≤ ⟪u, M₂ u⟫)
    {x₁ : X₁} {x₂ : X₂} {y z : Y} (hkkt : IsSgsAdmmKKT M₁ M₂ b₁ b₂ A₁ A₂ g x₁ x₂ y z) (z' : Y) :
    sgsAdmmDualObj M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g z' ≤
      sgsAdmmDualObj M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g z :=
  (sgsAdmmDualObj_le_primalObj M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g hkkt.1 z').trans_eq
    (hkkt.strong_duality c₁ c₂ hM₁ hM₁_psd hM₂ hM₂_psd).symm

private lemma block_stationarity_of_augLag_min {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M : H →L[ℝ] H} (hM : IsSelfAdjoint M)
    {A : H →L[ℝ] Y} {b x : H} {z : Y} {σ : ℝ}
    (hmin : ∀ ε : ℝ,
      (1 / 2 : ℝ) * ⟪x, M x⟫ - ⟪b, x⟫ ≤
        (1 / 2 : ℝ) * ⟪x + ε • (M x - b - A.adjoint z), M (x + ε • (M x - b - A.adjoint z))⟫ -
          ⟪b, x + ε • (M x - b - A.adjoint z)⟫ -
          ε * ⟪z, A (M x - b - A.adjoint z)⟫ +
          (σ / 2) * (ε ^ 2 * ‖A (M x - b - A.adjoint z)‖ ^ 2)) :
    M x - b - A.adjoint z = 0 := by
  set d := M x - b - A.adjoint z
  refine eq_zero_of_linear_quad_nonneg (C := (1 / 2) * (⟪d, M d⟫ + σ * ‖A d‖ ^ 2)) fun ε ↦ ?_
  have hle := hmin ε
  have ht := quad_taylor_diff hM b x (x + ε • d)
  rw [add_sub_cancel_left, map_smul, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right] at ht
  have hadj : ⟪z, A d⟫ = ⟪A.adjoint z, d⟫ := (ContinuousLinearMap.adjoint_inner_left A d z).symm
  have hd : ‖d‖ ^ 2 = ⟪M x - b, d⟫ - ⟪A.adjoint z, d⟫ := by
    rw [← real_inner_self_eq_norm_sq, show d = (M x - b) - A.adjoint z from rfl, inner_sub_left]
  have hlin : ε * ‖d‖ ^ 2 = ε * ⟪M x - b, d⟫ - ε * ⟪z, A d⟫ := by rw [hd, hadj]; ring
  have hq : ε * (ε * ⟪d, M d⟫) = ε ^ 2 * ⟪d, M d⟫ := by ring
  linarith

/-- **Saddle-point ↔ KKT equivalence** for `sgsAdmmAugLag` when `M₁, M₂` are self-adjoint PSD,
`g` avoids `⊥` with convex epigraph, and `0 ≤ σ`. -/
theorem isSgsAdmmSaddlePoint_iff_kkt {M₁ : X₁ →L[ℝ] X₁} {M₂ : X₂ →L[ℝ] X₂} {b₁ : X₁} {b₂ : X₂}
    {c₁ c₂ : ℝ} {A₁ : X₁ →L[ℝ] Y} {A₂ : X₂ →L[ℝ] Y} {g : Y → EReal} {σ : ℝ}
    (hM₁ : IsSelfAdjoint M₁) (hM₁_psd : ∀ u, 0 ≤ ⟪u, M₁ u⟫)
    (hM₂ : IsSelfAdjoint M₂) (hM₂_psd : ∀ u, 0 ≤ ⟪u, M₂ u⟫)
    (hbot : ∀ w, g w ≠ ⊥) (hconv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2}) (hσ : 0 ≤ σ)
    (x₁ : X₁) (x₂ : X₂) (y z : Y) :
    IsSgsAdmmSaddlePoint M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g σ x₁ x₂ y z ↔
      IsSgsAdmmKKT M₁ M₂ b₁ b₂ A₁ A₂ g x₁ x₂ y z := by
  constructor
  · rintro ⟨hy_bot, hy_top, hdual, hprim⟩
    have hgy : g y = ((g y).toReal : EReal) := (EReal.coe_toReal hy_top hy_bot).symm
    have hfeas : A₁ x₁ + A₂ x₂ - y = 0 := by
      set r := A₁ x₁ + A₂ x₂ - y
      have hle := hdual (z - r)
      rw [sgsAdmmAugLag_def, sgsAdmmAugLag_def, sgsAdmmPrimalObj_def, hgy] at hle
      repeat rw [← EReal.coe_add] at hle
      rw [EReal.coe_le_coe_iff, inner_sub_left, real_inner_self_eq_norm_sq] at hle
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg r])
    have hx₁ : M₁ x₁ - b₁ - A₁.adjoint z = 0 := by
      refine block_stationarity_of_augLag_min (σ := σ) hM₁ fun ε ↦ ?_
      set d := M₁ x₁ - b₁ - A₁.adjoint z
      have hle := hprim (x₁ + ε • d) x₂ y
      rw [sgsAdmmAugLag_def, sgsAdmmAugLag_def, sgsAdmmPrimalObj_def, sgsAdmmPrimalObj_def, hgy]
        at hle
      repeat rw [← EReal.coe_add] at hle
      have hres : A₁ (x₁ + ε • d) + A₂ x₂ - y = ε • A₁ d := by
        rw [map_add, map_smul,
          show A₁ x₁ + ε • A₁ d + A₂ x₂ - y = (A₁ x₁ + A₂ x₂ - y) + ε • A₁ d by abel,
          hfeas, zero_add]
      rw [EReal.coe_le_coe_iff, hfeas, inner_zero_right, norm_zero, hres,
        real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hle
      linarith
    have hx₂ : M₂ x₂ - b₂ - A₂.adjoint z = 0 := by
      refine block_stationarity_of_augLag_min (σ := σ) hM₂ fun ε ↦ ?_
      set d := M₂ x₂ - b₂ - A₂.adjoint z
      have hle := hprim x₁ (x₂ + ε • d) y
      rw [sgsAdmmAugLag_def, sgsAdmmAugLag_def, sgsAdmmPrimalObj_def, sgsAdmmPrimalObj_def, hgy]
        at hle
      repeat rw [← EReal.coe_add] at hle
      have hres : A₁ x₁ + A₂ (x₂ + ε • d) - y = ε • A₂ d := by
        rw [map_add, map_smul,
          show A₁ x₁ + (A₂ x₂ + ε • A₂ d) - y = (A₁ x₁ + A₂ x₂ - y) + ε • A₂ d by abel,
          hfeas, zero_add]
      rw [EReal.coe_le_coe_iff, hfeas, inner_zero_right, norm_zero, hres,
        real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hle
      linarith
    have hsub : -z ∈ TauCeti.subdifferential (innerₗ Y) g y := by
      rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ Y) hbot hy_top]
      intro w hw_top
      rw [innerₗ_apply_apply, inner_neg_right]
      by_contra! hlt
      set gy := (g y).toReal
      set δ := gy - ⟪w - y, z⟫ - (g w).toReal
      set C := (σ / 2) * ‖w - y‖ ^ 2 + 1
      have hC : 0 < C := by positivity
      set θ := min (1 / 2 : ℝ) (δ / (2 * C))
      have hθ : 0 < θ := lt_min (by positivity) (div_pos (sub_pos.mpr hlt) (by positivity))
      set yθ := (1 - θ) • y + θ • w
      have hj : g yθ ≤ (((1 - θ) * gy + θ * (g w).toReal : ℝ) : EReal) := by
        have hgw : g w = ((g w).toReal : EReal) := (EReal.coe_toReal hw_top (hbot w)).symm
        have hm1 : (y, gy) ∈ {p : Y × ℝ | g p.1 ≤ p.2} := le_of_eq hgy
        have hm2 : (w, (g w).toReal) ∈ {p : Y × ℝ | g p.1 ≤ p.2} := le_of_eq hgw
        simpa only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using
          hconv hm1 hm2 (sub_nonneg.mpr ((min_le_left _ _).trans (by norm_num))) hθ.le
            (sub_add_cancel 1 θ)
      have hle : sgsAdmmAugLag M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g σ x₁ x₂ y z ≤
          ((((1 / 2 : ℝ) * ⟪x₁, M₁ x₁⟫ - ⟪b₁, x₁⟫ + c₁ +
            ((1 / 2 : ℝ) * ⟪x₂, M₂ x₂⟫ - ⟪b₂, x₂⟫ + c₂) : ℝ) : EReal) +
            (((1 - θ) * gy + θ * (g w).toReal : ℝ) : EReal)) +
            ((-⟪z, A₁ x₁ + A₂ x₂ - yθ⟫ + (σ / 2) * ‖A₁ x₁ + A₂ x₂ - yθ‖ ^ 2 : ℝ) : EReal) :=
        (hprim x₁ x₂ yθ).trans (by
          rw [sgsAdmmAugLag_def, sgsAdmmPrimalObj_def]; gcongr)
      rw [sgsAdmmAugLag_def, sgsAdmmPrimalObj_def, hgy, hfeas, inner_zero_right, norm_zero,
        show A₁ x₁ + A₂ x₂ - yθ = -(θ • (w - y)) by
          have hy1 : A₁ x₁ + A₂ x₂ = y := sub_eq_zero.mp hfeas
          dsimp only [yθ]; rw [hy1]; module,
        inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, mul_pow,
        Real.norm_of_nonneg hθ.le] at hle
      repeat rw [← EReal.coe_add] at hle
      rw [EReal.coe_le_coe_iff, real_inner_comm (w - y) z] at hle
      have hδ_le : δ ≤ θ * C :=
        le_of_mul_le_mul_left (by dsimp only [δ, C]; nlinarith [sq_nonneg θ]) hθ
      have hθC : θ * C ≤ δ / 2 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le).trans_eq (by field_simp [hC.ne'])
      linarith
    exact ⟨hfeas, hx₁, hx₂, hsub⟩
  · intro hkkt
    refine ⟨TauCeti.ne_bot_of_mem_subdifferential (innerₗ Y) hkkt.2.2.2,
      TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hkkt.2.2.2,
      fun z' ↦ by simp only [sgsAdmmAugLag_def, hkkt.1, inner_zero_right, norm_zero, le_rfl],
      fun x₁' x₂' y' ↦ ?_⟩
    simpa only [sgsAdmmAugLag_def, hkkt.1, inner_zero_right, neg_zero, norm_zero, sq, mul_zero,
      add_zero, EReal.coe_zero] using
      kkt_le_augLag (c₁ := c₁) (c₂ := c₂) hM₁ hM₁_psd hM₂ hM₂_psd hσ hkkt x₁' x₂' y'


end SgsAdmmTheory

/-! ### 4. Rank-one Sherman–Morrison–Woodbury matrix inverse formula -/

section RankOneWoodbury

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma vecMulVec_mul_vecMulVec {K : Type*} [CommRing K] (v : n → K) :
    Matrix.vecMulVec v v * Matrix.vecMulVec v v = (v ⬝ᵥ v) • Matrix.vecMulVec v v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Right inverse identity for the rank-one Sherman–Morrison–Woodbury formula:
`(a • 1 + b • v vᵀ) * ((1 / a) • (1 - (b / (a + b (v ⬝ᵥ v))) • v vᵀ)) = 1`. -/
theorem smul_one_add_smul_vecMulVec_mul_inv {K : Type*} [Field K] (a b : K) (v : n → K)
    (ha : a ≠ 0) (hden : a + b * (v ⬝ᵥ v) ≠ 0) :
    (a • (1 : Matrix n n K) + b • Matrix.vecMulVec v v) *
      ((1 / a) • ((1 : Matrix n n K) - (b / (a + b * (v ⬝ᵥ v))) • Matrix.vecMulVec v v)) = 1 := by
  set V := Matrix.vecMulVec v v
  set d := a + b * (v ⬝ᵥ v)
  have hVV : V * V = (v ⬝ᵥ v) • V := vecMulVec_mul_vecMulVec v
  have h1 : (a • (1 : Matrix n n K) + b • V) * ((1 : Matrix n n K) - (b / d) • V) =
      a • (1 : Matrix n n K) + (b - a * (b / d) - b * (b / d) * (v ⬝ᵥ v)) • V := by
    simp only [add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      hVV, smul_smul]
    module
  have hcoeff : b - a * (b / d) - b * (b / d) * (v ⬝ᵥ v) = 0 := by
    have h2 : b - a * (b / d) - b * (b / d) * (v ⬝ᵥ v) =
        b * (d - (a + b * (v ⬝ᵥ v))) / d := by field_simp [hden]; ring
    rw [h2, sub_self, mul_zero, zero_div]
  rw [Matrix.mul_smul, h1, hcoeff, zero_smul, add_zero, smul_smul, one_div_mul_cancel ha, one_smul]

/-- Left inverse identity for the rank-one Sherman–Morrison–Woodbury formula:
`((1 / a) • (1 - (b / (a + b (v ⬝ᵥ v))) • v vᵀ)) * (a • 1 + b • v vᵀ) = 1`. -/
theorem inv_mul_smul_one_add_smul_vecMulVec {K : Type*} [Field K] (a b : K) (v : n → K)
    (ha : a ≠ 0) (hden : a + b * (v ⬝ᵥ v) ≠ 0) :
    ((1 / a) • ((1 : Matrix n n K) - (b / (a + b * (v ⬝ᵥ v))) • Matrix.vecMulVec v v)) *
      (a • (1 : Matrix n n K) + b • Matrix.vecMulVec v v) = 1 := by
  set V := Matrix.vecMulVec v v
  set d := a + b * (v ⬝ᵥ v)
  have hVV : V * V = (v ⬝ᵥ v) • V := vecMulVec_mul_vecMulVec v
  have h1 : ((1 : Matrix n n K) - (b / d) • V) * (a • (1 : Matrix n n K) + b • V) =
      a • (1 : Matrix n n K) + (b - (b / d) * a - (b / d) * b * (v ⬝ᵥ v)) • V := by
    simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      hVV, smul_smul]
    module
  have hcoeff : b - (b / d) * a - (b / d) * b * (v ⬝ᵥ v) = 0 := by
    have h2 : b - (b / d) * a - (b / d) * b * (v ⬝ᵥ v) =
        b * (d - (a + b * (v ⬝ᵥ v))) / d := by field_simp [hden]; ring
    rw [h2, sub_self, mul_zero, zero_div]
  rw [Matrix.smul_mul, h1, hcoeff, zero_smul, add_zero, smul_smul, one_div_mul_cancel ha, one_smul]

/-- Invertibility (`IsUnit`) of `a • 1 + b • v vᵀ` whenever `a ≠ 0` and `a + b (v ⬝ᵥ v) ≠ 0`. -/
theorem isUnit_smul_one_add_smul_vecMulVec {K : Type*} [Field K] (a b : K) (v : n → K)
    (ha : a ≠ 0) (hden : a + b * (v ⬝ᵥ v) ≠ 0) :
    IsUnit (a • (1 : Matrix n n K) + b • Matrix.vecMulVec v v) :=
  isUnit_iff_exists.mpr ⟨_, smul_one_add_smul_vecMulVec_mul_inv a b v ha hden,
    inv_mul_smul_one_add_smul_vecMulVec a b v ha hden⟩

/-- Explicit matrix inverse `(a • 1 + b • v vᵀ)⁻¹ = (1/a)(1 - (b/(a + b(v ⬝ᵥ v))) v vᵀ)`. -/
theorem inv_smul_one_add_smul_vecMulVec {K : Type*} [Field K] (a b : K) (v : n → K)
    (ha : a ≠ 0) (hden : a + b * (v ⬝ᵥ v) ≠ 0) :
    (a • (1 : Matrix n n K) + b • Matrix.vecMulVec v v)⁻¹ =
      (1 / a) • ((1 : Matrix n n K) - (b / (a + b * (v ⬝ᵥ v))) • Matrix.vecMulVec v v) :=
  Matrix.inv_eq_right_inv (smul_one_add_smul_vecMulVec_mul_inv a b v ha hden)

/-- Algebraic rewrite of the Laplacian-Gram system `I + σ (2 n I - 2 e eᵀ)` into the rank-one
form `(1 + 2 σ n) I + (-2 σ) e eᵀ`. -/
theorem one_add_smul_laplacianGram_eq (σ : ℝ) :
    (1 : Matrix n n ℝ) +
        σ • ((2 * (Fintype.card n : ℝ)) • (1 : Matrix n n ℝ) -
          (2 : ℝ) • Matrix.vecMulVec (1 : n → ℝ) 1) =
      (1 + 2 * σ * Fintype.card n) • (1 : Matrix n n ℝ) +
        (-2 * σ) • Matrix.vecMulVec (1 : n → ℝ) 1 := by
  rw [smul_sub, smul_smul, smul_smul, add_smul, one_smul, sub_eq_add_neg, ← neg_smul, add_assoc]
  rw [show σ * (2 * (Fintype.card n : ℝ)) = 2 * σ * Fintype.card n by ring,
    show -(σ * 2) = -2 * σ by ring]

/-- Right inverse identity for the Laplacian-Gram system:
`(I + σ (2 n I - 2 e eᵀ)) * ((1 / (1 + 2 σ n)) • (I + 2 σ e eᵀ)) = I`. -/
theorem laplacianGram_mul_inv_eq_one {σ : ℝ} (hσ : 1 + 2 * σ * Fintype.card n ≠ 0) :
    ((1 : Matrix n n ℝ) +
        σ • ((2 * (Fintype.card n : ℝ)) • (1 : Matrix n n ℝ) -
          (2 : ℝ) • Matrix.vecMulVec (1 : n → ℝ) 1)) *
      ((1 / (1 + 2 * σ * Fintype.card n)) •
        ((1 : Matrix n n ℝ) + (2 * σ) • Matrix.vecMulVec (1 : n → ℝ) 1)) = 1 := by
  rw [one_add_smul_laplacianGram_eq]
  have hden : 1 + 2 * σ * Fintype.card n + (-2 * σ) * ((1 : n → ℝ) ⬝ᵥ 1) = 1 := by
    simp only [dotProduct, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h := smul_one_add_smul_vecMulVec_mul_inv (1 + 2 * σ * Fintype.card n) (-2 * σ) (1 : n → ℝ)
    hσ (by rw [hden]; exact one_ne_zero)
  have hsub : (1 : Matrix n n ℝ) - (-2 * σ) • Matrix.vecMulVec (1 : n → ℝ) 1 =
      (1 : Matrix n n ℝ) + (2 * σ) • Matrix.vecMulVec (1 : n → ℝ) 1 := by
    rw [show (-2 * σ : ℝ) = -(2 * σ) by ring, neg_smul, sub_neg_eq_add]
  rwa [hden, div_one, hsub] at h

/-- Left inverse identity for the Laplacian-Gram system:
`((1 / (1 + 2 σ n)) • (I + 2 σ e eᵀ)) * (I + σ (2 n I - 2 e eᵀ)) = I`. -/
theorem inv_mul_laplacianGram_eq_one {σ : ℝ} (hσ : 1 + 2 * σ * Fintype.card n ≠ 0) :
    ((1 / (1 + 2 * σ * Fintype.card n)) •
        ((1 : Matrix n n ℝ) + (2 * σ) • Matrix.vecMulVec (1 : n → ℝ) 1)) *
      ((1 : Matrix n n ℝ) +
        σ • ((2 * (Fintype.card n : ℝ)) • (1 : Matrix n n ℝ) -
          (2 : ℝ) • Matrix.vecMulVec (1 : n → ℝ) 1)) = 1 := by
  rw [one_add_smul_laplacianGram_eq]
  have hden : 1 + 2 * σ * Fintype.card n + (-2 * σ) * ((1 : n → ℝ) ⬝ᵥ 1) = 1 := by
    simp only [dotProduct, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h := inv_mul_smul_one_add_smul_vecMulVec (1 + 2 * σ * Fintype.card n) (-2 * σ) (1 : n → ℝ)
    hσ (by rw [hden]; exact one_ne_zero)
  have hsub : (1 : Matrix n n ℝ) - (-2 * σ) • Matrix.vecMulVec (1 : n → ℝ) 1 =
      (1 : Matrix n n ℝ) + (2 * σ) • Matrix.vecMulVec (1 : n → ℝ) 1 := by
    rw [show (-2 * σ : ℝ) = -(2 * σ) by ring, neg_smul, sub_neg_eq_add]
  rwa [hden, div_one, hsub] at h

/-- Invertibility of `I + σ (2 n I - 2 e eᵀ)` whenever `0 ≤ σ`. -/
theorem isUnit_one_add_smul_laplacianGram {σ : ℝ} (hσ : 0 ≤ σ) :
    IsUnit ((1 : Matrix n n ℝ) +
      σ • ((2 * (Fintype.card n : ℝ)) • (1 : Matrix n n ℝ) -
        (2 : ℝ) • Matrix.vecMulVec (1 : n → ℝ) 1)) := by
  have hne : 1 + 2 * σ * Fintype.card n ≠ 0 := by positivity
  exact isUnit_iff_exists.mpr
    ⟨_, laplacianGram_mul_inv_eq_one hne, inv_mul_laplacianGram_eq_one hne⟩

/-- Closed-form inverse `(I + σ (2 n I - 2 e eᵀ))⁻¹ = (1 / (1 + 2 σ n)) • (I + 2 σ e eᵀ)`
for any `σ ≥ 0`. -/
theorem inv_one_add_smul_laplacianGram {σ : ℝ} (hσ : 0 ≤ σ) :
    ((1 : Matrix n n ℝ) +
        σ • ((2 * (Fintype.card n : ℝ)) • (1 : Matrix n n ℝ) -
          (2 : ℝ) • Matrix.vecMulVec (1 : n → ℝ) 1))⁻¹ =
      (1 / (1 + 2 * σ * Fintype.card n)) •
        ((1 : Matrix n n ℝ) + (2 * σ) • Matrix.vecMulVec (1 : n → ℝ) 1) :=
  Matrix.inv_eq_right_inv (laplacianGram_mul_inv_eq_one (by positivity))

end RankOneWoodbury

end Optimization

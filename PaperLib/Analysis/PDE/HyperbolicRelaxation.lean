/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SimilarityNorm
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Symmetrizable Hyperbolicity and Structural Stability of Relaxation Systems

Foundational theory for first-order quasilinear hyperbolic systems with relaxation source terms
$U_t + A(U) U_x = Q(U)$ on state spaces $\mathcal{G} \subseteq \mathbb{R}^n$:

1. **Symmetrizable real matrices (`PaperLib.Matrix.IsPosDefSymmetrizable`)**: existence of a
   symmetric positive definite matrix $A_0$ such that $A_0 A$ is symmetric
   ($A_0 A = A^{\mathsf{T}} A_0$), the equivalence
   `PaperLib.Matrix.isSymmetrizable_iff_isRealDiagonalizable` with real diagonalizability
   `Matrix.IsRealDiagonalizable`, and explicit diagonal symmetrizers
   `PaperLib.Matrix.tridiagSymmetrizer` for tridiagonal matrices whose opposing off-diagonal
   entries share strict sign.
2. **Hyperbolic relaxation systems and Yong's structural stability condition**: equilibrium
   manifolds `PaperLib.PDE.equilibriumManifold`, pointwise/global hyperbolicity and
   symmetrizability (`PaperLib.PDE.IsHyperbolicAt`, `PaperLib.PDE.IsGloballyHyperbolic`,
   `PaperLib.PDE.IsSymmetrizableAt`, `PaperLib.PDE.IsGloballySymmetrizable`), Yong's (1999)
   structural stability condition (`PaperLib.PDE.HasStructuralStabilityRank`,
   `PaperLib.PDE.SatisfiesStructuralStability`), the scalar-matrix stability criterion
   `PaperLib.PDE.hasStructuralStabilityRank_of_blockDiag`, and private non-vacuity and sharpness
   witnesses on `Fin 2`.

## Main declarations

* `PaperLib.Matrix.IsPosDefSymmetrizable`, `PaperLib.Matrix.isSymmetrizable_def`,
  `PaperLib.Matrix.isPosDefSymmetrizable_iff`,
  `PaperLib.Matrix.isSymmetrizable_iff_exists_posDef_mul_eq_transpose_mul`,
  `PaperLib.Matrix.IsSymm.isPosDefSymmetrizable`,
  `PaperLib.Matrix.isSymmetrizable_diagonal`,
  `PaperLib.Matrix.IsPosDefSymmetrizable.isRealDiagonalizable`,
  `PaperLib.Matrix.IsRealDiagonalizable.isSymmetrizable`,
  `PaperLib.Matrix.isSymmetrizable_iff_isRealDiagonalizable`
* `PaperLib.Matrix.tridiagSymmetrizerWeights`, `PaperLib.Matrix.tridiagSymmetrizer`,
  `PaperLib.Matrix.tridiagSymmetrizerWeights_zero`,
  `PaperLib.Matrix.tridiagSymmetrizerWeights_succ`,
  `PaperLib.Matrix.tridiagSymmetrizerWeights_pos`,
  `PaperLib.Matrix.posDef_tridiagSymmetrizer`,
  `PaperLib.Matrix.isSymm_tridiagSymmetrizer_mul`,
  `PaperLib.Matrix.isSymmetrizable_of_tridiag_pos_offdiag`,
  `PaperLib.Matrix.isRealDiagonalizable_of_tridiag_pos_offdiag`
* `PaperLib.PDE.equilibriumManifold`, `PaperLib.PDE.sourceJacobian`,
  `PaperLib.PDE.IsHyperbolicAt`, `PaperLib.PDE.IsGloballyHyperbolic`,
  `PaperLib.PDE.IsSymmetrizableAt`, `PaperLib.PDE.IsGloballySymmetrizable`,
  `PaperLib.PDE.isGloballySymmetrizable_iff_isGloballyHyperbolic`,
  `PaperLib.PDE.blockDiagZero`, `PaperLib.PDE.HasStructuralStabilityRank`,
  `PaperLib.PDE.SatisfiesStructuralStability`,
  `PaperLib.PDE.hasStructuralStabilityRank_of_blockDiag`
-/

public section

noncomputable section

open scoped Matrix MatrixOrder

/-! ### 1. Symmetrizable Real Matrices and Real Diagonalizability -/

namespace PaperLib.Matrix

open _root_.Matrix

section Symmetrizable

variable {n : Type*} [Fintype n]

/-- A real square matrix `A` is *positive-definite symmetrizable* if there exists a symmetric
positive definite matrix `A₀` such that `A₀ * A` is symmetric. -/
def IsPosDefSymmetrizable (A : _root_.Matrix n n ℝ) : Prop :=
  ∃ A₀ : _root_.Matrix n n ℝ, A₀.PosDef ∧ (A₀ * A).IsSymm

/-- Definitional unfolding of `PaperLib.Matrix.IsPosDefSymmetrizable`. -/
theorem isSymmetrizable_def (A : _root_.Matrix n n ℝ) :
    IsPosDefSymmetrizable A = ∃ A₀ : _root_.Matrix n n ℝ, A₀.PosDef ∧ (A₀ * A).IsSymm := by rfl

/-- Characterization of `PaperLib.Matrix.IsPosDefSymmetrizable`. -/
@[grind =]
theorem isPosDefSymmetrizable_iff {A : _root_.Matrix n n ℝ} :
    IsPosDefSymmetrizable A ↔ ∃ A₀ : _root_.Matrix n n ℝ, A₀.PosDef ∧ (A₀ * A).IsSymm := by
  exact Iff.rfl

/-- Characterization of `PaperLib.Matrix.IsPosDefSymmetrizable` in terms of
`A₀ * A = Aᵀ * A₀`. -/
theorem isSymmetrizable_iff_exists_posDef_mul_eq_transpose_mul {A : _root_.Matrix n n ℝ} :
    IsPosDefSymmetrizable A ↔ ∃ A₀ : _root_.Matrix n n ℝ, A₀.PosDef ∧ A₀ * A = Aᵀ * A₀ := by
  refine exists_congr fun A₀ ↦ and_congr_right fun hA₀ ↦ ?_
  have hA₀T : A₀ᵀ = A₀ := hA₀.isHermitian.isSymm.eq
  rw [IsSymm, transpose_mul, hA₀T, eq_comm]

/-- Every real symmetric matrix is positive-definite symmetrizable (with symmetrizer `1`). -/
theorem IsSymm.isPosDefSymmetrizable {A : _root_.Matrix n n ℝ} (hA : A.IsSymm) :
    IsPosDefSymmetrizable A := by
  classical
  exact ⟨1, PosDef.one, by simpa using hA⟩

variable [DecidableEq n]

/-- Every real diagonal matrix is positive-definite symmetrizable. -/
theorem isSymmetrizable_diagonal (d : n → ℝ) : IsPosDefSymmetrizable (diagonal d) :=
  IsSymm.isPosDefSymmetrizable (isSymm_diagonal d)

/-- Every positive-definite symmetrizable real matrix is real diagonalizable. -/
theorem IsPosDefSymmetrizable.isRealDiagonalizable {A : _root_.Matrix n n ℝ}
    (hA : IsPosDefSymmetrizable A) :
    A.IsRealDiagonalizable := by
  obtain ⟨A₀, hA₀, hsym⟩ := hA
  let B : _root_.Matrix n n ℝ := CFC.sqrt A₀
  have hB_pos : B.PosDef := by
    have hB_unit : IsUnit B := hA₀.isStrictlyPositive.isUnit_cfcSqrt A₀
    exact (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A₀)).posDef_iff_isUnit.mpr hB_unit
  have hB_det : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB_pos.isUnit
  have hB_sym : Bᵀ = B := hB_pos.isHermitian.isSymm.eq
  have hB_inv_sym : (B⁻¹)ᵀ = B⁻¹ := by rw [transpose_nonsing_inv, hB_sym]
  have hB_sq : B * B = A₀ := CFC.sqrt_mul_sqrt_self A₀ hA₀.posSemidef.nonneg
  have hBA₀ : B * A₀⁻¹ = B⁻¹ := by
    calc B * A₀⁻¹ = B * (B * B)⁻¹ := by rw [hB_sq]
      _ = B * (B⁻¹ * B⁻¹) := by rw [_root_.Matrix.mul_inv_rev]
      _ = (B * B⁻¹) * B⁻¹ := by simp only [_root_.Matrix.mul_assoc]
      _ = B⁻¹ := by rw [mul_nonsing_inv B hB_det, _root_.Matrix.one_mul]
  let S : _root_.Matrix n n ℝ := B * A * B⁻¹
  have hS_eq : S = B⁻¹ * (A₀ * A) * B⁻¹ := by
    have hA₀_det : IsUnit A₀.det := (isUnit_iff_isUnit_det A₀).mp hA₀.isUnit
    dsimp only [S]
    calc B * A * B⁻¹ = B * (A₀⁻¹ * (A₀ * A)) * B⁻¹ := by
          rw [← _root_.Matrix.mul_assoc A₀⁻¹ A₀ A, nonsing_inv_mul A₀ hA₀_det,
            _root_.Matrix.one_mul]
      _ = (B * A₀⁻¹) * (A₀ * A) * B⁻¹ := by simp only [_root_.Matrix.mul_assoc]
      _ = B⁻¹ * (A₀ * A) * B⁻¹ := by rw [hBA₀]
  have hS_herm : S.IsHermitian := by
    rw [isHermitian_iff_isSymm, hS_eq, IsSymm, transpose_mul, transpose_mul, hB_inv_sym, hsym.eq]
    simp only [_root_.Matrix.mul_assoc]
  let U : _root_.Matrix n n ℝ := (hS_herm.eigenvectorUnitary : _root_.Matrix n n ℝ)
  have hU_unit : IsUnit U := by
    refine ⟨⟨U, Uᴴ, Unitary.coe_mul_star_self hS_herm.eigenvectorUnitary, ?_⟩, rfl⟩
    simpa only [U, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hS_herm.eigenvectorUnitary
  have hU_det : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hU_unit
  have hU_diag : U⁻¹ * S * U = diagonal hS_herm.eigenvalues := by
    have hspec := hS_herm.conjStarAlgAut_star_eigenvectorUnitary
    have hU_inv : U⁻¹ = (hS_herm.eigenvectorUnitary : _root_.Matrix n n ℝ)ᴴ := by
      refine _root_.Matrix.inv_eq_left_inv ?_
      simpa only [U, star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hS_herm.eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hspec
    simpa only [U, star_eq_conjTranspose, ← hU_inv, RCLike.ofReal_real_eq_id, Function.comp_def,
      id_eq, _root_.Matrix.mul_assoc] using hspec
  let V : _root_.Matrix n n ℝ := B⁻¹ * U
  have hV_det : IsUnit V.det := by
    rw [det_mul, det_nonsing_inv]
    exact hB_det.ringInverse.mul hU_det
  refine ⟨V, hS_herm.eigenvalues, hV_det, ?_⟩
  have hV_inv : V⁻¹ = U⁻¹ * B := by
    rw [_root_.Matrix.mul_inv_rev, nonsing_inv_nonsing_inv B hB_det]
  calc V⁻¹ * A * V = (U⁻¹ * B) * A * (B⁻¹ * U) := by rw [hV_inv]
    _ = U⁻¹ * (B * A * B⁻¹) * U := by simp only [_root_.Matrix.mul_assoc]
    _ = diagonal hS_herm.eigenvalues := hU_diag

/-- Every real-diagonalizable matrix is positive-definite symmetrizable. -/
theorem IsRealDiagonalizable.isSymmetrizable {A : _root_.Matrix n n ℝ}
    (hA : A.IsRealDiagonalizable) :
    IsPosDefSymmetrizable A := by
  obtain ⟨V, d, hV, hdiag⟩ := hA
  let P : _root_.Matrix n n ℝ := V⁻¹
  have hP_unit : IsUnit P := by
    rw [isUnit_iff_isUnit_det, det_nonsing_inv]
    exact hV.ringInverse
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP_unit
  have hPA : P * A * P⁻¹ = diagonal d := by
    simpa only [P, nonsing_inv_nonsing_inv V hV] using hdiag
  refine ⟨Pᵀ * P, ?_, ?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial] using
      PosDef.conjTranspose_mul_self P (mulVec_injective_iff_isUnit.mpr hP_unit)
  · have hA_eq : A = P⁻¹ * diagonal d * P := by
      calc A = (P⁻¹ * P) * A * (P⁻¹ * P) := by
            rw [nonsing_inv_mul P hP_det, _root_.Matrix.one_mul, _root_.Matrix.mul_one]
        _ = P⁻¹ * (P * A * P⁻¹) * P := by simp only [_root_.Matrix.mul_assoc]
        _ = P⁻¹ * diagonal d * P := by rw [hPA]
    have hmul : Pᵀ * P * A = Pᵀ * diagonal d * P := by
      calc Pᵀ * P * A = Pᵀ * (P * (P⁻¹ * diagonal d * P)) := by
            rw [hA_eq, _root_.Matrix.mul_assoc]
        _ = Pᵀ * ((P * P⁻¹) * diagonal d * P) := by simp only [_root_.Matrix.mul_assoc]
        _ = Pᵀ * diagonal d * P := by
            rw [mul_nonsing_inv P hP_det, _root_.Matrix.one_mul, _root_.Matrix.mul_assoc]
    rw [hmul, IsSymm, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
      _root_.Matrix.mul_assoc]

/-- **Equivalence of symmetrizability and real diagonalizability**: a finite real square matrix
admits a symmetric positive definite symmetrizer if and only if it is real diagonalizable. -/
theorem isSymmetrizable_iff_isRealDiagonalizable {A : _root_.Matrix n n ℝ} :
    IsPosDefSymmetrizable A ↔ A.IsRealDiagonalizable :=
  ⟨IsPosDefSymmetrizable.isRealDiagonalizable, IsRealDiagonalizable.isSymmetrizable⟩

end Symmetrizable

section TridiagonalSymmetrizer

/-- Recursive diagonal weights for symmetrizing a tridiagonal matrix
`A : Matrix (Fin N) (Fin N) ℝ`: `w₀ = 1` and `w_{k+1} = w_k * (A_{k, k+1} / A_{k+1, k})`. -/
def tridiagSymmetrizerWeights {N : ℕ} (A : _root_.Matrix (Fin N) (Fin N) ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    if hk : k + 1 < N then
      tridiagSymmetrizerWeights A k *
        (A ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ / A ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩)
    else 1

@[simp, grind =]
theorem tridiagSymmetrizerWeights_zero {N : ℕ} (A : _root_.Matrix (Fin N) (Fin N) ℝ) :
    tridiagSymmetrizerWeights A 0 = 1 := by rfl

theorem tridiagSymmetrizerWeights_succ {N : ℕ} (A : _root_.Matrix (Fin N) (Fin N) ℝ)
    {k : ℕ} (hk : k + 1 < N) :
    tridiagSymmetrizerWeights A (k + 1) =
      tridiagSymmetrizerWeights A k *
        (A ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ / A ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  simp [tridiagSymmetrizerWeights, hk]

/-- When every opposing off-diagonal product `A_{k, k+1} * A_{k+1, k}` is strictly positive, all
recursive symmetrizer weights `tridiagSymmetrizerWeights A k` are strictly positive. -/
theorem tridiagSymmetrizerWeights_pos {N : ℕ} {A : _root_.Matrix (Fin N) (Fin N) ℝ}
    (hoff : ∀ (k : ℕ) (hk : k + 1 < N),
      0 < A ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ * A ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩)
    (k : ℕ) : 0 < tridiagSymmetrizerWeights A k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k + 1 < N
    · rw [tridiagSymmetrizerWeights_succ A hk]
      have hprod := hoff k hk
      have hdiv : 0 < A ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ /
          A ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ := by
        rcases mul_pos_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_pos h1 h2
        · exact div_pos_of_neg_of_neg h1 h2
      exact mul_pos ih hdiv
    · simp [tridiagSymmetrizerWeights, hk]

/-- Explicit diagonal symmetrizer matrix `diag(w_0, ..., w_{N-1})` for a tridiagonal matrix. -/
def tridiagSymmetrizer {N : ℕ} (A : _root_.Matrix (Fin N) (Fin N) ℝ) :
    _root_.Matrix (Fin N) (Fin N) ℝ :=
  diagonal fun i : Fin N ↦ tridiagSymmetrizerWeights A i.1

theorem tridiagSymmetrizer_def {N : ℕ} (A : _root_.Matrix (Fin N) (Fin N) ℝ) :
    tridiagSymmetrizer A = diagonal fun i : Fin N ↦ tridiagSymmetrizerWeights A i.1 := by rfl

@[simp, grind =]
theorem tridiagSymmetrizer_apply {N : ℕ} (A : _root_.Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    tridiagSymmetrizer A i j = if i = j then tridiagSymmetrizerWeights A i.1 else 0 :=
  diagonal_apply _ i j

/-- `tridiagSymmetrizer A` is symmetric positive definite whenever `A_{k, k+1} * A_{k+1, k} > 0`
for all adjacent indices `k + 1 < N`. -/
theorem posDef_tridiagSymmetrizer {N : ℕ} {A : _root_.Matrix (Fin N) (Fin N) ℝ}
    (hoff : ∀ (k : ℕ) (hk : k + 1 < N),
      0 < A ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ * A ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩) :
    (tridiagSymmetrizer A).PosDef :=
  PosDef.diagonal fun i ↦ tridiagSymmetrizerWeights_pos hoff i.1

/-- For a tridiagonal matrix `A` with strictly positive adjacent off-diagonal products
`A_{k, k+1} * A_{k+1, k} > 0`, `tridiagSymmetrizer A * A` is symmetric. -/
theorem isSymm_tridiagSymmetrizer_mul {N : ℕ} {A : _root_.Matrix (Fin N) (Fin N) ℝ}
    (htri : ∀ i j : Fin N, i ≠ j → i.1 + 1 ≠ j.1 → j.1 + 1 ≠ i.1 → A i j = 0)
    (hoff : ∀ (k : ℕ) (hk : k + 1 < N),
      0 < A ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ * A ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩) :
    (tridiagSymmetrizer A * A).IsSymm := by
  ext i j
  rw [transpose_apply, tridiagSymmetrizer_def, diagonal_mul, diagonal_mul]
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · by_cases h1 : i.1 + 1 = j.1
    · have hjk : i.1 + 1 < N := h1 ▸ j.2
      have hne : A ⟨i.1 + 1, hjk⟩ ⟨i.1, Nat.lt_of_succ_lt hjk⟩ ≠ 0 := fun h0 ↦ by
        have hpos := hoff i.1 hjk
        rw [h0, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      have hji_eq : j = ⟨i.1 + 1, hjk⟩ := Fin.ext h1.symm
      have hi_eq : i = ⟨i.1, Nat.lt_of_succ_lt hjk⟩ := by rfl
      rw [hji_eq, tridiagSymmetrizerWeights_succ A hjk, ← hi_eq]
      field_simp [hne]
    · by_cases h2 : j.1 + 1 = i.1
      · have hik : j.1 + 1 < N := h2 ▸ i.2
        have hne : A ⟨j.1 + 1, hik⟩ ⟨j.1, Nat.lt_of_succ_lt hik⟩ ≠ 0 := fun h0 ↦ by
          have hpos := hoff j.1 hik
          rw [h0, mul_zero] at hpos
          exact lt_irrefl 0 hpos
        have hij_eq : i = ⟨j.1 + 1, hik⟩ := Fin.ext h2.symm
        have hj_eq : j = ⟨j.1, Nat.lt_of_succ_lt hik⟩ := by rfl
        rw [hij_eq, tridiagSymmetrizerWeights_succ A hik, ← hj_eq]
        field_simp [hne]
      · rw [htri j i hij.symm h2 h1, htri i j hij h1 h2, mul_zero, mul_zero]

/-- Every tridiagonal real matrix whose opposing off-diagonal entries share strict sign
(`A_{k, k+1} * A_{k+1, k} > 0`) is positive-definite symmetrizable. -/
theorem isSymmetrizable_of_tridiag_pos_offdiag {N : ℕ} {A : _root_.Matrix (Fin N) (Fin N) ℝ}
    (htri : ∀ i j : Fin N, i ≠ j → i.1 + 1 ≠ j.1 → j.1 + 1 ≠ i.1 → A i j = 0)
    (hoff : ∀ (k : ℕ) (hk : k + 1 < N),
      0 < A ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ * A ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩) :
    IsPosDefSymmetrizable A :=
  ⟨tridiagSymmetrizer A, posDef_tridiagSymmetrizer hoff, isSymm_tridiagSymmetrizer_mul htri hoff⟩

/-- Every tridiagonal real matrix whose opposing off-diagonal entries share strict sign
(`A_{k, k+1} * A_{k+1, k} > 0`) is real diagonalizable. -/
theorem isRealDiagonalizable_of_tridiag_pos_offdiag {N : ℕ} {A : _root_.Matrix (Fin N) (Fin N) ℝ}
    (htri : ∀ i j : Fin N, i ≠ j → i.1 + 1 ≠ j.1 → j.1 + 1 ≠ i.1 → A i j = 0)
    (hoff : ∀ (k : ℕ) (hk : k + 1 < N),
      0 < A ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ * A ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩) :
    A.IsRealDiagonalizable :=
  (isSymmetrizable_of_tridiag_pos_offdiag htri hoff).isRealDiagonalizable

end TridiagonalSymmetrizer

section MatrixWitness

private theorem isSymmetrizable_fin_two_witness :
    IsPosDefSymmetrizable (diagonal ![(1 : ℝ), 2]) ∧
      ¬ IsPosDefSymmetrizable (jordanBlockTwo 1) ∧
      ¬ IsPosDefSymmetrizable (realModalBlock 0 1) := by
  refine ⟨isSymmetrizable_diagonal _, ?_, ?_⟩
  · intro h
    exact not_isRealDiagonalizable_jordanBlockTwo 1 h.isRealDiagonalizable
  · intro h
    have hdiag := h.isRealDiagonalizable
    have hnot : ¬ (realModalBlock 0 1).IsRealDiagonalizable := by
      rw [isRealDiagonalizable_iff]
      rintro ⟨V, d, hV, hmul⟩
      let M : _root_.Matrix (Fin 2) (Fin 2) ℝ := realModalBlock 0 1
      have hsq : M * M = -1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [M, _root_.Matrix.mul_apply, Fin.sum_univ_two]
      have hV_mul : V⁻¹ * (M * M) * V = diagonal (fun i ↦ d i ^ 2) := by
        calc V⁻¹ * (M * M) * V
            = (V⁻¹ * M * V) * (V⁻¹ * M * V) := by
                simp only [_root_.Matrix.mul_assoc]
                rw [← _root_.Matrix.mul_assoc V (V⁻¹) _, mul_nonsing_inv V hV,
                  _root_.Matrix.one_mul]
          _ = diagonal d * diagonal d := by rw [hmul]
          _ = diagonal (fun i ↦ d i ^ 2) := by rw [diagonal_mul_diagonal]; congr 1; ext i; ring
      have hneg : V⁻¹ * (-1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) * V = -1 := by
        rw [_root_.Matrix.mul_neg, _root_.Matrix.neg_mul, _root_.Matrix.mul_one,
          nonsing_inv_mul V hV]
      rw [hsq, hneg] at hV_mul
      have h00 := congrFun (congrFun hV_mul 0) 0
      simp only [_root_.Matrix.neg_apply, _root_.Matrix.one_apply_eq, diagonal_apply_eq] at h00
      linarith [sq_nonneg (d 0)]
    exact hnot hdiag

end MatrixWitness

end PaperLib.Matrix

/-! ### 2. First-Order Quasilinear Systems and Yong's Structural Stability Condition -/

namespace PaperLib.PDE

section StructuralStability

variable {n : ℕ}

/-- The equilibrium manifold `ℰ = {U ∈ G | Q U = 0}` of a first-order relaxation system
`U_t + A(U) U_x = Q(U)`. -/
def equilibriumManifold (G : Set (Fin n → ℝ)) (Q : (Fin n → ℝ) → Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {U ∈ G | Q U = 0}

theorem equilibriumManifold_def (G : Set (Fin n → ℝ)) (Q : (Fin n → ℝ) → Fin n → ℝ) :
    equilibriumManifold G Q = {U ∈ G | Q U = 0} := by rfl

@[simp, grind =]
theorem mem_equilibriumManifold_iff {G : Set (Fin n → ℝ)} {Q : (Fin n → ℝ) → Fin n → ℝ}
    {U : Fin n → ℝ} : U ∈ equilibriumManifold G Q ↔ U ∈ G ∧ Q U = 0 := by exact Iff.rfl

/-- The Jacobian matrix `Q_U(U) = ∂Q/∂U` represented in the standard basis of `Fin n → ℝ` via
the Fréchet derivative `fderiv ℝ Q U`. -/
def sourceJacobian (Q : (Fin n → ℝ) → Fin n → ℝ) (U : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ Q U).toLinearMap

theorem sourceJacobian_def (Q : (Fin n → ℝ) → Fin n → ℝ) (U : Fin n → ℝ) :
    sourceJacobian Q U = LinearMap.toMatrix' (fderiv ℝ Q U).toLinearMap := by rfl

/-- Pointwise hyperbolicity at `U₀`: `A U₀` is real diagonalizable. -/
def IsHyperbolicAt (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (U₀ : Fin n → ℝ) : Prop :=
  (A U₀).IsRealDiagonalizable

theorem isHyperbolicAt_def (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (U₀ : Fin n → ℝ) :
    IsHyperbolicAt A U₀ = (A U₀).IsRealDiagonalizable := by rfl

@[simp, grind =]
theorem isHyperbolicAt_iff {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U₀ : Fin n → ℝ} :
    IsHyperbolicAt A U₀ ↔ (A U₀).IsRealDiagonalizable := by exact Iff.rfl

/-- Global hyperbolicity of `U_t + A(U) U_x = Q(U)` on state space `G`: `A(U)` is real
diagonalizable at every `U ∈ G`. -/
def IsGloballyHyperbolic (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (G : Set (Fin n → ℝ)) :
    Prop :=
  ∀ U ∈ G, IsHyperbolicAt A U

theorem isGloballyHyperbolic_def (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (G : Set (Fin n → ℝ)) :
    IsGloballyHyperbolic A G = ∀ U ∈ G, IsHyperbolicAt A U := by rfl

@[grind =]
theorem isGloballyHyperbolic_iff {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {G : Set (Fin n → ℝ)} :
    IsGloballyHyperbolic A G ↔ ∀ U ∈ G, (A U).IsRealDiagonalizable := by exact Iff.rfl

/-- Pointwise symmetrizable hyperbolicity at `U₀`: `A U₀` admits a symmetric positive definite
symmetrizer. -/
def IsSymmetrizableAt (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (U₀ : Fin n → ℝ) : Prop :=
  PaperLib.Matrix.IsPosDefSymmetrizable (A U₀)

theorem isSymmetrizableAt_def (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (U₀ : Fin n → ℝ) :
    IsSymmetrizableAt A U₀ = PaperLib.Matrix.IsPosDefSymmetrizable (A U₀) := by rfl

@[simp, grind =]
theorem isSymmetrizableAt_iff {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U₀ : Fin n → ℝ} :
    IsSymmetrizableAt A U₀ ↔ PaperLib.Matrix.IsPosDefSymmetrizable (A U₀) := by exact Iff.rfl

/-- Global symmetrizable hyperbolicity of `U_t + A(U) U_x = Q(U)` on state space `G`. -/
def IsGloballySymmetrizable (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (G : Set (Fin n → ℝ)) : Prop :=
  ∀ U ∈ G, IsSymmetrizableAt A U

theorem isGloballySymmetrizable_def (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (G : Set (Fin n → ℝ)) :
    IsGloballySymmetrizable A G = ∀ U ∈ G, IsSymmetrizableAt A U := by rfl

@[grind =]
theorem isGloballySymmetrizable_iff {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {G : Set (Fin n → ℝ)} :
    IsGloballySymmetrizable A G ↔ ∀ U ∈ G, PaperLib.Matrix.IsPosDefSymmetrizable (A U) := by
  exact Iff.rfl

/-- Symmetrizable hyperbolicity is necessary and sufficient for hyperbolicity of `U_t + A(U) U_x =
Q(U)` on any state space `G`. -/
theorem isGloballySymmetrizable_iff_isGloballyHyperbolic
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {G : Set (Fin n → ℝ)} :
    IsGloballySymmetrizable A G ↔ IsGloballyHyperbolic A G :=
  forall₂_congr fun _ _ ↦ PaperLib.Matrix.isSymmetrizable_iff_isRealDiagonalizable

/-- Block-diagonal matrix `diag(0_{(n - r) × (n - r)}, S)` embedded in `Matrix (Fin n) (Fin n) ℝ`
for `r ≤ n`. -/
def blockDiagZero {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) (hr : r ≤ n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦
    if hi : n - r ≤ i.1 then
      if hj : n - r ≤ j.1 then
        S ⟨i.1 - (n - r), by omega⟩ ⟨j.1 - (n - r), by omega⟩
      else 0
    else 0

theorem blockDiagZero_def {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) (hr : r ≤ n) :
    blockDiagZero S hr = fun i j ↦
      if hi : n - r ≤ i.1 then
        if hj : n - r ≤ j.1 then
          S ⟨i.1 - (n - r), by omega⟩ ⟨j.1 - (n - r), by omega⟩
        else 0
      else 0 := by rfl

@[simp, grind =]
theorem blockDiagZero_apply {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) (hr : r ≤ n) (i j : Fin n) :
    blockDiagZero S hr i j =
      if hi : n - r ≤ i.1 then
        if hj : n - r ≤ j.1 then
          S ⟨i.1 - (n - r), by omega⟩ ⟨j.1 - (n - r), by omega⟩
        else 0
      else 0 := by rfl

@[simp]
theorem blockDiagZero_zero {r : ℕ} (hr : r ≤ n) :
    blockDiagZero (0 : Matrix (Fin r) (Fin r) ℝ) hr = 0 := by
  ext i j; simp [blockDiagZero_apply]

@[simp]
theorem blockDiagZero_transpose {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) (hr : r ≤ n) :
    (blockDiagZero S hr)ᵀ = blockDiagZero Sᵀ hr := by
  ext i j
  rw [Matrix.transpose_apply, blockDiagZero_apply, blockDiagZero_apply]
  by_cases hi : n - r ≤ i.1 <;> by_cases hj : n - r ≤ j.1 <;> simp [hi, hj]

/-- **Yong's structural stability condition** at fixed relaxation rank `r ≤ n` for the 1D
quasilinear relaxation system `U_t + A(U) U_x = Q(U)` on state space `G`:
(i) block diagonalizability of `Q_U(U)` on `ℰ = {U ∈ G | Q(U) = 0}` with invertible `S(U)` of
size `r × r`, (ii) symmetrizable hyperbolicity on `G` via `A₀(U)` SPD, and (iii) dissipative
coupling `A₀(U) Q_U(U) + Q_U(U)ᵀ A₀(U) ≤ - P(U)ᵀ diag(0, I_r) P(U)` on `ℰ`. -/
def HasStructuralStabilityRank (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Q : (Fin n → ℝ) → Fin n → ℝ) (G : Set (Fin n → ℝ)) (r : ℕ) : Prop :=
  ∃ hr : r ≤ n,
    ∃ (A₀ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
      (∀ U ∈ G, (A₀ U).PosDef ∧ A₀ U * A U = (A U)ᵀ * A₀ U) ∧
      ∃ (P : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
        (S : (Fin n → ℝ) → Matrix (Fin r) (Fin r) ℝ),
        ∀ U ∈ equilibriumManifold G Q,
          IsUnit (P U).det ∧ IsUnit (S U).det ∧
          P U * sourceJacobian Q U = blockDiagZero (S U) hr * P U ∧
          A₀ U * sourceJacobian Q U + (sourceJacobian Q U)ᵀ * A₀ U ≤
            -((P U)ᵀ * blockDiagZero (1 : Matrix (Fin r) (Fin r) ℝ) hr * P U)

theorem hasStructuralStabilityRank_def (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Q : (Fin n → ℝ) → Fin n → ℝ) (G : Set (Fin n → ℝ)) (r : ℕ) :
    HasStructuralStabilityRank A Q G r ↔
      ∃ hr : r ≤ n,
        ∃ (A₀ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
          (∀ U ∈ G, (A₀ U).PosDef ∧ A₀ U * A U = (A U)ᵀ * A₀ U) ∧
          ∃ (P : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
            (S : (Fin n → ℝ) → Matrix (Fin r) (Fin r) ℝ),
            ∀ U ∈ equilibriumManifold G Q,
              IsUnit (P U).det ∧ IsUnit (S U).det ∧
              P U * sourceJacobian Q U = blockDiagZero (S U) hr * P U ∧
              A₀ U * sourceJacobian Q U + (sourceJacobian Q U)ᵀ * A₀ U ≤
                -((P U)ᵀ * blockDiagZero (1 : Matrix (Fin r) (Fin r) ℝ) hr * P U) := by
  exact Iff.rfl

/-- A 1D quasilinear relaxation system `U_t + A(U) U_x = Q(U)` satisfies **Yong's structural
stability condition** on `G` if `HasStructuralStabilityRank A Q G r` holds for some `r ≤ n`. -/
def SatisfiesStructuralStability (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Q : (Fin n → ℝ) → Fin n → ℝ) (G : Set (Fin n → ℝ)) : Prop :=
  ∃ r : ℕ, HasStructuralStabilityRank A Q G r

theorem satisfiesStructuralStability_def (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Q : (Fin n → ℝ) → Fin n → ℝ) (G : Set (Fin n → ℝ)) :
    SatisfiesStructuralStability A Q G ↔ ∃ r : ℕ, HasStructuralStabilityRank A Q G r := by
  exact Iff.rfl

/-- Every system satisfying Yong's structural stability condition on `G` is globally
symmetrizable hyperbolic (and hence globally hyperbolic) on `G`. -/
theorem SatisfiesStructuralStability.isGloballySymmetrizable
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Q : (Fin n → ℝ) → Fin n → ℝ}
    {G : Set (Fin n → ℝ)} (h : SatisfiesStructuralStability A Q G) :
    IsGloballySymmetrizable A G := by
  obtain ⟨r, hr, A₀, hA₀, _⟩ := h
  intro U hU
  exact PaperLib.Matrix.isSymmetrizable_iff_exists_posDef_mul_eq_transpose_mul.mpr
    ⟨A₀ U, hA₀ U hU⟩

/-- Scalar-matrix stability criterion (`P(U) = c(U) I_n` with `c(U) > 0`): if `A₀(U)` symmetrizes
`A(U)` on `G`, `Q_U(U)` already has block-diagonal form `blockDiagZero (S U) hr` on `ℰ` with
`S(U)` invertible, and `-(A₀ Q_U + Q_Uᵀ A₀) - c(U)² blockDiagZero 1 hr` is positive
semidefinite on `ℰ`, then `HasStructuralStabilityRank A Q G r` holds. -/
theorem hasStructuralStabilityRank_of_blockDiag
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Q : (Fin n → ℝ) → Fin n → ℝ}
    {G : Set (Fin n → ℝ)} {r : ℕ} (hr : r ≤ n)
    (A₀ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hA₀ : ∀ U ∈ G, (A₀ U).PosDef ∧ A₀ U * A U = (A U)ᵀ * A₀ U)
    (S : (Fin n → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (c : (Fin n → ℝ) → ℝ)
    (hE : ∀ U ∈ equilibriumManifold G Q,
      0 < c U ∧ IsUnit (S U).det ∧
      sourceJacobian Q U = blockDiagZero (S U) hr ∧
      (c U ^ 2 • blockDiagZero (1 : Matrix (Fin r) (Fin r) ℝ) hr) ≤
        -(A₀ U * sourceJacobian Q U + (sourceJacobian Q U)ᵀ * A₀ U)) :
    HasStructuralStabilityRank A Q G r := by
  refine ⟨hr, A₀, hA₀, fun U ↦ c U • (1 : Matrix (Fin n) (Fin n) ℝ), S, fun U hU ↦ ?_⟩
  obtain ⟨hc, hS, hQ_eq, hdiss⟩ := hE U hU
  refine ⟨?_, hS, ?_, ?_⟩
  · rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact (pow_ne_zero n hc.ne').isUnit
  · rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, hQ_eq]
  · have hP_sq : (c U • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ *
        blockDiagZero (1 : Matrix (Fin r) (Fin r) ℝ) hr *
        (c U • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        c U ^ 2 • blockDiagZero (1 : Matrix (Fin r) (Fin r) ℝ) hr := by
      rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]
    rw [hP_sq]
    exact neg_le_neg_iff.mp (by simpa only [neg_neg] using hdiss)

end StructuralStability

section RelaxationWitness

private lemma fderiv_damped2 (s : ℝ) (U : Fin 2 → ℝ) :
    fderiv ℝ (fun V : Fin 2 → ℝ ↦ ![0, s * V 1]) U =
      (Matrix.toLin' (Matrix.diagonal ![0, s])).toContinuousLinearMap := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (Matrix.toLin' (Matrix.diagonal ![0, s])).toContinuousLinearMap
  have hL : (fun V : Fin 2 → ℝ ↦ ![0, s * V 1]) = L := by
    ext V i
    fin_cases i <;> simp [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hL]
  exact L.hasFDerivAt.fderiv

private lemma sourceJacobian_damped2 (s : ℝ) (U : Fin 2 → ℝ) :
    sourceJacobian (fun V : Fin 2 → ℝ ↦ ![0, s * V 1]) U = Matrix.diagonal ![0, s] := by
  rw [sourceJacobian_def, fderiv_damped2]
  simp

private lemma posSemidef_blockDiagZero_one {n r : ℕ} (hr : r ≤ n) :
    (blockDiagZero (1 : Matrix (Fin r) (Fin r) ℝ) hr).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, blockDiagZero_transpose, Matrix.transpose_one]
  · simp only [star_trivial, dotProduct, Matrix.mulVec]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hi : n - r ≤ i.1
    · have hsum : (∑ j : Fin n, blockDiagZero (1 : Matrix (Fin r) (Fin r) ℝ) hr i j * x j) =
          x i := by
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hji
          by_cases hj : n - r ≤ j.1
          · simp [hi, hj, Fin.ext_iff, show i.1 - (n - r) ≠ j.1 - (n - r) by omega]
          · simp [hi, hj]
        · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
      rw [hsum]; exact mul_self_nonneg _
    · have hsum : (∑ j : Fin n, blockDiagZero (1 : Matrix (Fin r) (Fin r) ℝ) hr i j * x j) =
          0 := Finset.sum_eq_zero fun j _ ↦ by simp [hi]
      rw [hsum, mul_zero]

private theorem structuralStability_fin_two_witness :
    HasStructuralStabilityRank (fun _ : Fin 2 → ℝ ↦ Matrix.diagonal ![1, 2])
      (fun V : Fin 2 → ℝ ↦ ![0, -V 1]) Set.univ 1 ∧
    ¬ SatisfiesStructuralStability (fun _ : Fin 2 → ℝ ↦ Matrix.diagonal ![1, 2])
      (fun V : Fin 2 → ℝ ↦ ![0, V 1]) Set.univ := by
  constructor
  · refine hasStructuralStabilityRank_of_blockDiag (by decide) (fun _ ↦ 1)
      (fun _ _ ↦ ⟨Matrix.PosDef.one, by simp [Matrix.diagonal_transpose]⟩)
      (fun _ ↦ Matrix.diagonal ![-1]) (fun _ ↦ 1) fun U _ ↦ ?_
    have hQ : sourceJacobian (fun V : Fin 2 → ℝ ↦ ![0, -V 1]) U =
        Matrix.diagonal ![0, (-1 : ℝ)] := by
      simpa [neg_mul, one_mul] using sourceJacobian_damped2 (-1) U
    refine ⟨one_pos, by simp, ?_, ?_⟩
    · rw [hQ]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · rw [hQ, one_pow, one_smul, Matrix.one_mul, Matrix.diagonal_transpose, Matrix.mul_one,
        Matrix.le_iff]
      have hdiff : -(Matrix.diagonal ![0, (-1 : ℝ)] + Matrix.diagonal ![0, (-1 : ℝ)]) -
          blockDiagZero (1 : Matrix (Fin 1) (Fin 1) ℝ) (by decide) =
          Matrix.diagonal ![0, (1 : ℝ)] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [blockDiagZero_apply]
      rw [hdiff, Matrix.posSemidef_diagonal_iff]
      intro i; fin_cases i <;> norm_num
  · rintro ⟨r, hr, A₀, hA₀, P, S, hE⟩
    have h0 : (0 : Fin 2 → ℝ) ∈
        equilibriumManifold Set.univ (fun V : Fin 2 → ℝ ↦ ![0, V 1]) := by
      refine ⟨Set.mem_univ _, ?_⟩
      ext i; fin_cases i <;> simp
    obtain ⟨_, _, _, hdiss⟩ := hE 0 h0
    have hQ : sourceJacobian (fun V : Fin 2 → ℝ ↦ ![0, V 1]) 0 =
        Matrix.diagonal ![0, (1 : ℝ)] := by
      simpa [one_mul] using sourceJacobian_damped2 1 0
    have hA₀_pos : 0 < A₀ 0 1 1 := (hA₀ 0 (Set.mem_univ _)).1.diag_pos (i := (1 : Fin 2))
    have hneg_psd : (-(A₀ 0 * sourceJacobian (fun V : Fin 2 → ℝ ↦ ![0, V 1]) 0 +
        (sourceJacobian (fun V : Fin 2 → ℝ ↦ ![0, V 1]) 0)ᵀ * A₀ 0 +
        (P 0)ᵀ * blockDiagZero (1 : Matrix (Fin r) (Fin r) ℝ) hr * P 0)).PosSemidef := by
      have hle := Matrix.le_iff.mp hdiss
      simpa [sub_eq_add_neg, neg_add, add_assoc] using hle
    have hdiag_nn := hneg_psd.diag_nonneg (i := (1 : Fin 2))
    rw [hQ] at hdiag_nn
    have hPblock : 0 ≤ ((P 0)ᵀ * blockDiagZero (1 : Matrix (Fin r) (Fin r) ℝ) hr * P 0) 1 1 := by
      have hconj := (posSemidef_blockDiagZero_one hr).conjTranspose_mul_mul_same (P 0)
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        hconj.diag_nonneg (i := (1 : Fin 2))
    have hprod_diag : (A₀ 0 * Matrix.diagonal ![0, (1 : ℝ)]) 1 1 = A₀ 0 1 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hprodT_diag : ((Matrix.diagonal ![0, (1 : ℝ)])ᵀ * A₀ 0) 1 1 = A₀ 0 1 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.neg_apply, Matrix.add_apply] at hdiag_nn
    rw [hprod_diag, hprodT_diag] at hdiag_nn
    linarith

end RelaxationWitness

end PaperLib.PDE

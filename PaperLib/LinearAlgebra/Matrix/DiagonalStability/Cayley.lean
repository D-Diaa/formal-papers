module

public import PaperLib.Analysis.Complex.UnitDiskStability
public import PaperLib.LinearAlgebra.Matrix.DiagonalStability.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef

/-!
# Continuous-Time Diagonal Stability, Cayley Transform, and Rank-One Criteria

Continuous-time diagonal stability (CTDS) for real square matrices on finite index types, the
bilinear (Cayley) transform equivalence between discrete-time and continuous-time diagonal
stability, the symmetric rank-two positive-definiteness criterion, and the Simpson-Porco and
Monshizadeh rank-one CTDS criterion, proved under standard Lean axioms.

## Main declarations

* `Matrix.IsContinuousDiagStable`, `Matrix.isContinuousDiagStable_def`,
  `Matrix.isContinuousDiagStable_iff`, `Matrix.isContinuousDiagStable_iff_exists_pos_vec`,
  `Matrix.isContinuousDiagStable_transpose_iff`,
  `Matrix.isContinuousDiagStable_posDiagMatrix_mul_mul_posDiagMatrix_iff`,
  `Matrix.isContinuousDiagStable_nonsingularDiagonal_conj_iff`.
* `Matrix.IsSchurStable.isUnit_sub_one` (complementing `Matrix.IsSchurStable.isUnit_one_sub` from
  `PaperLib.Analysis.Complex.UnitDiskStability`), `Matrix.bilinearTransform`,
  `Matrix.bilinearTransform_def`, `Matrix.bilinearTransform_apply`,
  `Matrix.conj_bilinearTransform_lyapunov_eq_add`,
  `Matrix.conj_bilinearTransform_lyapunov_eq_two_smul_stein`,
  `Matrix.posDef_neg_bilinearTransform_lyapunov_iff`,
  `Matrix.isDiscreteDiagStable_iff_isContinuousDiagStable_bilinearTransform`.
* `Matrix.posDef_one_sub_vecMulVec_add_transpose_iff`,
  `Matrix.isContinuousDiagStable_neg_diagonal_add_vecMulVec_iff`.
* `Matrix.exists_isContinuousDiagStable_neg_diagonal_add_vecMulVec_fin_two`,
  `Matrix.exists_not_isContinuousDiagStable_neg_diagonal_add_vecMulVec_fin_two`.
-/

public section

open Filter WithLp
open scoped Matrix MatrixOrder Topology

namespace Matrix

open PaperLib.Matrix (IsPosDiagMatrix isPosDiagMatrix_diagonal_iff isPosDiagMatrix_iff)

variable {ι : Type*}

/-! ### Continuous-Time Diagonal Stability (CTDS) -/

/-- A real square matrix $B$ is continuous-time diagonally stable (CTDS) if there exists a positive
diagonal matrix $D$ such that $-(D B + B^\top D)$ is positive definite. -/
def IsContinuousDiagStable [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) : Prop :=
  ∃ D : Matrix ι ι ℝ, IsPosDiagMatrix D ∧ (-(D * B + Bᵀ * D)).PosDef

/-- Definitional unfolding of `Matrix.IsContinuousDiagStable`. -/
theorem isContinuousDiagStable_def [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    B.IsContinuousDiagStable =
      (∃ D : Matrix ι ι ℝ, IsPosDiagMatrix D ∧ (-(D * B + Bᵀ * D)).PosDef) := by rfl

/-- Characterization of `Matrix.IsContinuousDiagStable` as an equivalence. -/
@[grind =]
theorem isContinuousDiagStable_iff [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ} :
    B.IsContinuousDiagStable ↔
      ∃ D : Matrix ι ι ℝ, IsPosDiagMatrix D ∧ (-(D * B + Bᵀ * D)).PosDef := by rfl

/-- Coordinate-vector characterization of continuous-time diagonal stability. -/
theorem isContinuousDiagStable_iff_exists_pos_vec [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) :
    B.IsContinuousDiagStable ↔
      ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ (-(diagonal d * B + Bᵀ * diagonal d)).PosDef := by
  refine ⟨fun ⟨D, hD, hpos⟩ ↦ ?_, fun ⟨d, hd, hpos⟩ ↦
    ⟨diagonal d, isPosDiagMatrix_iff.mpr ⟨d, hd, rfl⟩, hpos⟩⟩
  rcases isPosDiagMatrix_iff.mp hD with ⟨d, hd, rfl⟩
  exact ⟨d, hd, hpos⟩

/-- A real square matrix is continuous-time diagonally stable if and only if its transpose is. -/
@[simp]
theorem isContinuousDiagStable_transpose_iff [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    Bᵀ.IsContinuousDiagStable ↔ B.IsContinuousDiagStable := by
  suffices ∀ M : Matrix ι ι ℝ, M.IsContinuousDiagStable → Mᵀ.IsContinuousDiagStable from
    ⟨fun h ↦ by simpa using this Bᵀ h, this B⟩
  intro M ⟨D, hD, hpos⟩
  have hDi : IsPosDiagMatrix D⁻¹ := IsPosDiagMatrix.inv hD
  refine ⟨D⁻¹, hDi, ?_⟩
  have huD : IsUnit D.det := (isUnit_iff_isUnit_det D).mp (IsPosDiagMatrix.isUnit hD)
  have hDDi : D * D⁻¹ = 1 := mul_nonsing_inv D huD
  have hDiD : D⁻¹ * D = 1 := nonsing_inv_mul D huD
  have hconj : -(D⁻¹ * Mᵀ + (Mᵀ)ᵀ * D⁻¹) = star D⁻¹ * (-(D * M + Mᵀ * D)) * D⁻¹ := by
    rw [show star D⁻¹ = D⁻¹ from IsPosDiagMatrix.isHermitian hDi, transpose_transpose]
    calc
      -(D⁻¹ * Mᵀ + M * D⁻¹) = -(D⁻¹ * (Mᵀ * (D * D⁻¹)) + (D⁻¹ * D) * M * D⁻¹) := by
        rw [hDDi, hDiD, mul_one, one_mul]
      _ = D⁻¹ * (-(D * M + Mᵀ * D)) * D⁻¹ := by
        simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_comm]
  rwa [hconj, Matrix.IsUnit.posDef_star_left_conjugate_iff (IsPosDiagMatrix.isUnit hDi)]

/-- Continuous-time diagonal stability is invariant under left and right multiplication by positive
diagonal matrices: $D_1 B D_2$ is CTDS if and only if $B$ is CTDS. -/
theorem isContinuousDiagStable_posDiagMatrix_mul_mul_posDiagMatrix_iff [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) {D₁ D₂ : Matrix ι ι ℝ}
    (h₁ : IsPosDiagMatrix D₁) (h₂ : IsPosDiagMatrix D₂) :
    (D₁ * B * D₂).IsContinuousDiagStable ↔ B.IsContinuousDiagStable := by
  have hforward : ∀ (M : Matrix ι ι ℝ) {E₁ E₂ : Matrix ι ι ℝ},
      IsPosDiagMatrix E₁ → IsPosDiagMatrix E₂ → M.IsContinuousDiagStable →
        (E₁ * M * E₂).IsContinuousDiagStable := by
    intro M E₁ E₂ hE₁ hE₂ ⟨D, hD, hpos⟩
    rcases isPosDiagMatrix_iff.mp hE₁ with ⟨e₁, he₁, rfl⟩
    rcases isPosDiagMatrix_iff.mp hE₂ with ⟨e₂, he₂, rfl⟩
    rcases isPosDiagMatrix_iff.mp hD with ⟨d, hd, rfl⟩
    let d' : ι → ℝ := fun i ↦ (e₁ i)⁻¹ * d i * e₂ i
    have hd' : ∀ i, 0 < d' i := fun i ↦ mul_pos (mul_pos (inv_pos.mpr (he₁ i)) (hd i)) (he₂ i)
    refine ⟨diagonal d', isPosDiagMatrix_diagonal_iff.mpr hd', ?_⟩
    have hcomm₁ : diagonal d' * diagonal e₁ = diagonal e₂ * diagonal d := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext i; dsimp [d']
      have h1 : (e₁ i)⁻¹ * d i * e₂ i * e₁ i = ((e₁ i)⁻¹ * e₁ i) * (e₂ i * d i) := by ring
      rw [h1, inv_mul_cancel₀ (he₁ i).ne', one_mul]
    have hcomm₂ : diagonal e₁ * diagonal d' = diagonal d * diagonal e₂ := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext i; dsimp [d']
      have h1 : e₁ i * ((e₁ i)⁻¹ * d i * e₂ i) = (e₁ i * (e₁ i)⁻¹) * (d i * e₂ i) := by ring
      rw [h1, mul_inv_cancel₀ (he₁ i).ne', one_mul]
    have hconj : -(diagonal d' * (diagonal e₁ * M * diagonal e₂) +
          (diagonal e₁ * M * diagonal e₂)ᵀ * diagonal d') =
        star (diagonal e₂) * (-(diagonal d * M + Mᵀ * diagonal d)) * diagonal e₂ := by
      have hstar : star (diagonal e₂) = diagonal e₂ := diagonal_transpose e₂
      rw [hstar, transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose]
      calc
        -(diagonal d' * (diagonal e₁ * M * diagonal e₂) +
            diagonal e₂ * (Mᵀ * diagonal e₁) * diagonal d')
          = -((diagonal d' * diagonal e₁) * M * diagonal e₂ +
              diagonal e₂ * Mᵀ * (diagonal e₁ * diagonal d')) := by
          simp only [Matrix.mul_assoc]
        _ = diagonal e₂ * (-(diagonal d * M + Mᵀ * diagonal d)) * diagonal e₂ := by
          rw [hcomm₁, hcomm₂]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
            Matrix.mul_assoc]
    have hE₂' : IsPosDiagMatrix (diagonal e₂) := isPosDiagMatrix_diagonal_iff.mpr he₂
    rwa [hconj, Matrix.IsUnit.posDef_star_left_conjugate_iff (IsPosDiagMatrix.isUnit hE₂')]
  refine ⟨fun h ↦ ?_, hforward B h₁ h₂⟩
  have h' := hforward (D₁ * B * D₂) (IsPosDiagMatrix.inv h₁) (IsPosDiagMatrix.inv h₂) h
  have hu₁ : IsUnit D₁.det := (isUnit_iff_isUnit_det D₁).mp (IsPosDiagMatrix.isUnit h₁)
  have hu₂ : IsUnit D₂.det := (isUnit_iff_isUnit_det D₂).mp (IsPosDiagMatrix.isUnit h₂)
  have hD₁ : D₁⁻¹ * D₁ = 1 := nonsing_inv_mul D₁ hu₁
  have hD₂ : D₂ * D₂⁻¹ = 1 := mul_nonsing_inv D₂ hu₂
  have hEq : D₁⁻¹ * (D₁ * B * D₂) * D₂⁻¹ = B := by
    calc
      D₁⁻¹ * (D₁ * B * D₂) * D₂⁻¹ = (D₁⁻¹ * D₁) * B * (D₂ * D₂⁻¹) := by simp [Matrix.mul_assoc]
      _ = B := by rw [hD₁, hD₂, one_mul, mul_one]
  rwa [hEq] at h'

/-- Continuous-time diagonal stability is invariant under congruence by any nonsingular diagonal
matrix $\Omega$: $\Omega B \Omega$ is CTDS if and only if $B$ is CTDS. -/
theorem isContinuousDiagStable_nonsingularDiagonal_conj_iff [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) {Ω : Matrix ι ι ℝ} (hΩ : Ω.IsNonsingularDiagonal) :
    (Ω * B * Ω).IsContinuousDiagStable ↔ B.IsContinuousDiagStable := by
  rcases isNonsingularDiagonal_iff.mp hΩ with ⟨ω, hω, rfl⟩
  rw [isContinuousDiagStable_iff_exists_pos_vec, isContinuousDiagStable_iff_exists_pos_vec]
  refine exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
  have hcomm : diagonal d * diagonal ω = diagonal ω * diagonal d := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm (d i) (ω i)
  have hconj : -(diagonal d * (diagonal ω * B * diagonal ω) +
        (diagonal ω * B * diagonal ω)ᵀ * diagonal d) =
      star (diagonal ω) * (-(diagonal d * B + Bᵀ * diagonal d)) * diagonal ω := by
    have hstar : star (diagonal ω) = diagonal ω := diagonal_transpose ω
    rw [hstar, transpose_mul, transpose_mul, diagonal_transpose]
    have h1 : diagonal d * (diagonal ω * B * diagonal ω) =
        diagonal ω * (diagonal d * B) * diagonal ω := by
      calc
        diagonal d * (diagonal ω * B * diagonal ω) =
            (diagonal d * diagonal ω) * B * diagonal ω := by simp only [Matrix.mul_assoc]
        _ = diagonal ω * (diagonal d * B) * diagonal ω := by
          rw [hcomm]; simp only [Matrix.mul_assoc]
    have h2 : diagonal ω * (Bᵀ * diagonal ω) * diagonal d =
        diagonal ω * (Bᵀ * diagonal d) * diagonal ω := by
      calc
        diagonal ω * (Bᵀ * diagonal ω) * diagonal d =
            diagonal ω * Bᵀ * (diagonal ω * diagonal d) := by simp only [Matrix.mul_assoc]
        _ = diagonal ω * (Bᵀ * diagonal d) * diagonal ω := by
          rw [← hcomm]; simp only [Matrix.mul_assoc]
    rw [h1, h2]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hΩ' : (diagonal ω).IsNonsingularDiagonal := (isNonsingularDiagonal_diagonal_iff ω).mpr hω
  rw [hconj, Matrix.IsUnit.posDef_star_left_conjugate_iff hΩ'.isUnit]

/-! ### Invertibility of $A - I$ and the Bilinear (Cayley) Transform -/

/-- If $A$ is Schur stable, then $A - I$ is invertible. -/
theorem IsSchurStable.isUnit_sub_one [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSchurStable) : IsUnit (A - 1) := by
  rw [← neg_sub, IsUnit.neg_iff]
  exact hA.isUnit_one_sub

/-- The bilinear (Cayley) transform $\tilde{A} = (A + I)(A - I)^{-1}$ mapping discrete-time
stability to continuous-time stability when $A - I$ is invertible. -/
noncomputable def bilinearTransform [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  (A + 1) * (A - 1)⁻¹

/-- Definitional unfolding of `Matrix.bilinearTransform`. -/
theorem bilinearTransform_def [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    bilinearTransform A = (A + 1) * (A - 1)⁻¹ := by rfl

/-- Entrywise evaluation of `Matrix.bilinearTransform`. -/
@[simp, grind =]
theorem bilinearTransform_apply [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (i j : ι) :
    bilinearTransform A i j = ((A + 1) * (A - 1)⁻¹) i j := by rfl

/-- First Cayley–Lyapunov algebraic identity:
$(A - I)^\top (P \tilde{A} + \tilde{A}^\top P) (A - I) =
(A^\top - I) P (A + I) + (A^\top + I) P (A - I)$ whenever $A - I$ is invertible. -/
theorem conj_bilinearTransform_lyapunov_eq_add [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit (A - 1)) (P : Matrix ι ι ℝ) :
    (A - 1)ᵀ * (P * bilinearTransform A + (bilinearTransform A)ᵀ * P) * (A - 1) =
      (Aᵀ - 1) * P * (A + 1) + (Aᵀ + 1) * P * (A - 1) := by
  have hu : IsUnit (A - 1).det := (isUnit_iff_isUnit_det (A - 1)).mp hA
  have hinv_mul : (A - 1)⁻¹ * (A - 1) = 1 := nonsing_inv_mul (A - 1) hu
  have hT_mul : (A - 1)ᵀ * ((A - 1)⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, hinv_mul, transpose_one]
  rw [bilinearTransform_def, transpose_mul, Matrix.mul_add, Matrix.add_mul]
  have h1 : (A - 1)ᵀ * (P * ((A + 1) * (A - 1)⁻¹)) * (A - 1) = (Aᵀ - 1) * P * (A + 1) := by
    calc
      (A - 1)ᵀ * (P * ((A + 1) * (A - 1)⁻¹)) * (A - 1) =
          (A - 1)ᵀ * P * (A + 1) * ((A - 1)⁻¹ * (A - 1)) := by simp [Matrix.mul_assoc]
      _ = (Aᵀ - 1) * P * (A + 1) := by rw [hinv_mul, mul_one, transpose_sub, transpose_one]
  have h2 : (A - 1)ᵀ * (((A - 1)⁻¹)ᵀ * (A + 1)ᵀ * P) * (A - 1) = (Aᵀ + 1) * P * (A - 1) := by
    calc
      (A - 1)ᵀ * (((A - 1)⁻¹)ᵀ * (A + 1)ᵀ * P) * (A - 1) =
          ((A - 1)ᵀ * ((A - 1)⁻¹)ᵀ) * (A + 1)ᵀ * P * (A - 1) := by simp [Matrix.mul_assoc]
      _ = (Aᵀ + 1) * P * (A - 1) := by rw [hT_mul, one_mul, transpose_add, transpose_one]
  rw [h1, h2]

/-- Second Cayley–Lyapunov algebraic identity:
$(A - I)^\top (P \tilde{A} + \tilde{A}^\top P) (A - I) = 2 (A^\top P A - P)$ whenever
$A - I$ is invertible. -/
theorem conj_bilinearTransform_lyapunov_eq_two_smul_stein [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit (A - 1)) (P : Matrix ι ι ℝ) :
    (A - 1)ᵀ * (P * bilinearTransform A + (bilinearTransform A)ᵀ * P) * (A - 1) =
      (2 : ℝ) • (Aᵀ * P * A - P) := by
  rw [conj_bilinearTransform_lyapunov_eq_add hA P, two_smul]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one]
  abel

/-- Equivalence between the continuous-time Lyapunov inequality for $\tilde{A}$ and Stein's
discrete-time Lyapunov inequality for $A$: $-(P \tilde{A} + \tilde{A}^\top P) \succ 0 \iff
P - A^\top P A \succ 0$ whenever $A - I$ is invertible. -/
theorem posDef_neg_bilinearTransform_lyapunov_iff [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit (A - 1)) (P : Matrix ι ι ℝ) :
    (-(P * bilinearTransform A + (bilinearTransform A)ᵀ * P)).PosDef ↔
      (P - Aᵀ * P * A).PosDef := by
  rw [← Matrix.IsUnit.posDef_star_left_conjugate_iff hA]
  have hstar : star (A - 1) = (A - 1)ᵀ := rfl
  have hconj : star (A - 1) * (-(P * bilinearTransform A + (bilinearTransform A)ᵀ * P)) *
        (A - 1) =
      (2 : ℝ) • (P - Aᵀ * P * A) := by
    rw [hstar, Matrix.mul_neg, Matrix.neg_mul,
      conj_bilinearTransform_lyapunov_eq_two_smul_stein hA P, ← smul_neg, neg_sub]
  rw [hconj]
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul (by norm_num : (0 : ℝ) < 2)⟩
  have hhalf := h.smul (by norm_num : (0 : ℝ) < 2⁻¹)
  simpa [smul_smul] using hhalf

/-- Bilinear (Cayley) transform equivalence between discrete-time and continuous-time diagonal
stability: whenever $A - I$ is invertible, $A$ is DTDS if and only if
$\tilde{A} = (A + I)(A - I)^{-1}$ is CTDS. -/
theorem isDiscreteDiagStable_iff_isContinuousDiagStable_bilinearTransform
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : IsUnit (A - 1)) :
    A.IsDiscreteDiagStable ↔ (bilinearTransform A).IsContinuousDiagStable := by
  rw [isDiscreteDiagStable_iff, isContinuousDiagStable_iff]
  exact exists_congr fun D ↦ and_congr_right fun _ ↦
    (posDef_neg_bilinearTransform_lyapunov_iff hA D).symm

/-! ### Symmetric Rank-Two PD Criterion and Rank-One CTDS Theorem -/

private theorem two_mul_max_zero_eq_add_abs (z : ℝ) : 2 * max z 0 = z + |z| := by
  rcases le_total 0 z with hz | hz
  · rw [max_eq_left hz, abs_of_nonneg hz]; ring
  · rw [max_eq_right hz, abs_of_nonpos hz]; ring

private theorem norm_toLp_sq_eq_dotProduct_self [Fintype ι] (x : ι → ℝ) :
    ‖toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

private theorem dotProduct_self_pos_of_ne_zero [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  classical
  simpa using (PosDef.one : (1 : Matrix ι ι ℝ).PosDef).dotProduct_mulVec_pos hx

private theorem sq_dotProduct_le [Fintype ι] (x y : ι → ℝ) :
    (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  have hid : 2 * ((x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y) ^ 2) =
      ∑ i : ι, ∑ j : ι, (x i * y j - x j * y i) ^ 2 := by
    have h1 : ∑ i : ι, ∑ j : ι, (x i * y j - x j * y i) ^ 2 =
        ∑ i : ι, ∑ j : ι, ((x i * x i) * (y j * y j) -
          2 * (x i * y i) * (x j * y j) + (x j * x j) * (y i * y i)) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1]; simp only [dotProduct, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  have hnonneg : 0 ≤ ∑ i : ι, ∑ j : ι, (x i * y j - x j * y i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  linarith

private theorem sum_abs_mul_le_norm_mul_norm [Fintype ι] (a b : ι → ℝ) :
    ∑ i : ι, |a i * b i| ≤ ‖toLp 2 a‖ * ‖toLp 2 b‖ := by
  let aAbs : ι → ℝ := fun i ↦ |a i|
  let bAbs : ι → ℝ := fun i ↦ |b i|
  have hsum_eq : ∑ i : ι, |a i * b i| = aAbs ⬝ᵥ bAbs := by
    simp [aAbs, bAbs, dotProduct, abs_mul]
  have ha_sq : aAbs ⬝ᵥ aAbs = ‖toLp 2 a‖ ^ 2 := by
    rw [norm_toLp_sq_eq_dotProduct_self]
    simp only [aAbs, dotProduct, ← sq, sq_abs]
  have hb_sq : bAbs ⬝ᵥ bAbs = ‖toLp 2 b‖ ^ 2 := by
    rw [norm_toLp_sq_eq_dotProduct_self]
    simp only [bAbs, dotProduct, ← sq, sq_abs]
  have hCS := sq_dotProduct_le aAbs bAbs
  rw [ha_sq, hb_sq, ← mul_pow] at hCS
  have _hnonneg : 0 ≤ aAbs ⬝ᵥ bAbs :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hnorm_nonneg : 0 ≤ ‖toLp 2 a‖ * ‖toLp 2 b‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [hsum_eq]
  nlinarith [sq_le_sq.mp hCS]

/-- Symmetric rank-two perturbation positive-definiteness criterion:
$I - (a b^\top + b a^\top) \succ 0 \iff a^\top b + \|a\|_2 \|b\|_2 < 1$. -/
theorem posDef_one_sub_vecMulVec_add_transpose_iff [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) :
    (1 - (vecMulVec a b + vecMulVec b a)).PosDef ↔
      a ⬝ᵥ b + ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ < 1 := by
  let M : Matrix ι ι ℝ := 1 - (vecMulVec a b + vecMulVec b a)
  let α : ℝ := ‖toLp 2 a‖
  let β : ℝ := ‖toLp 2 b‖
  have hα_nonneg : 0 ≤ α := norm_nonneg _
  have hβ_nonneg : 0 ≤ β := norm_nonneg _
  have hα_sq : a ⬝ᵥ a = α ^ 2 := (norm_toLp_sq_eq_dotProduct_self a).symm
  have hβ_sq : b ⬝ᵥ b = β ^ 2 := (norm_toLp_sq_eq_dotProduct_self b).symm
  have hM_symm : M.IsHermitian := by
    ext i j
    simp [M, Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, mul_comm, add_comm]
  have hM_quad : ∀ x : ι → ℝ, x ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ x - 2 * (a ⬝ᵥ x) * (b ⬝ᵥ x) := fun x ↦ by
    have hab : ∀ u v : ι → ℝ, x ⬝ᵥ (vecMulVec u v *ᵥ x) = (u ⬝ᵥ x) * (v ⬝ᵥ x) := fun u v ↦ by
      simp [vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm, mul_comm]
    simp only [M, sub_mulVec, add_mulVec, one_mulVec, dotProduct_sub, dotProduct_add, hab]
    ring
  let p : ι → ℝ := β • a + α • b
  let q : ι → ℝ := β • a - α • b
  have hp_dot : ∀ x : ι → ℝ, p ⬝ᵥ x = β * (a ⬝ᵥ x) + α * (b ⬝ᵥ x) := fun x ↦ by
    simp [p, add_dotProduct, smul_dotProduct]
  have hq_dot : ∀ x : ι → ℝ, q ⬝ᵥ x = β * (a ⬝ᵥ x) - α * (b ⬝ᵥ x) := fun x ↦ by
    simp [q, sub_dotProduct, smul_dotProduct]
  have hpq_diff : ∀ x : ι → ℝ,
      (p ⬝ᵥ x) ^ 2 - (q ⬝ᵥ x) ^ 2 = 4 * α * β * (a ⬝ᵥ x) * (b ⬝ᵥ x) := fun x ↦ by
    rw [hp_dot x, hq_dot x]; ring
  have hpp : p ⬝ᵥ p = 2 * α * β * (a ⬝ᵥ b + α * β) := by
    rw [hp_dot p]
    simp only [p, dotProduct_add, dotProduct_smul, smul_eq_mul, hα_sq, hβ_sq, dotProduct_comm b a]
    ring
  have hqp : q ⬝ᵥ p = 0 := by
    rw [hq_dot p]
    simp only [p, dotProduct_add, dotProduct_smul, smul_eq_mul, hα_sq, hβ_sq, dotProduct_comm b a]
    ring
  refine ⟨fun hPos ↦ ?_, fun hlt ↦ ?_⟩
  · by_cases hα0 : α = 0
    · have ha0 : a = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hα0)
      simp [ha0]
    · by_cases hβ0 : β = 0
      · have hb0 : b = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hβ0)
        simp [hb0]
      · have _hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg (Ne.symm hα0)
        have _hβ_pos : 0 < β := lt_of_le_of_ne hβ_nonneg (Ne.symm hβ0)
        have hαβ_pos : 0 < 2 * α * β := by positivity
        by_cases hp0 : p = 0
        · have hpp0 : p ⬝ᵥ p = 0 := by simp [hp0]
          rw [hpp] at hpp0
          have hsum0 : a ⬝ᵥ b + α * β = 0 := (mul_eq_zero.mp hpp0).resolve_left hαβ_pos.ne'
          change a ⬝ᵥ b + α * β < 1
          linarith
        · have hpp_pos : 0 < p ⬝ᵥ p := dotProduct_self_pos_of_ne_zero hp0
          have hMp_pos : 0 < p ⬝ᵥ (M *ᵥ p) := by simpa using hPos.dotProduct_mulVec_pos hp0
          rw [hM_quad p] at hMp_pos
          have hid := hpq_diff p
          rw [hqp] at hid
          have h1 : 4 * α * β * (a ⬝ᵥ p) * (b ⬝ᵥ p) =
              2 * α * β * (a ⬝ᵥ b + α * β) * (p ⬝ᵥ p) := by
            calc
              4 * α * β * (a ⬝ᵥ p) * (b ⬝ᵥ p) = (p ⬝ᵥ p) ^ 2 := by linarith
              _ = 2 * α * β * (a ⬝ᵥ b + α * β) * (p ⬝ᵥ p) := by rw [sq, hpp]
          have h2 : 4 * α * β * (a ⬝ᵥ p) * (b ⬝ᵥ p) < 2 * α * β * (p ⬝ᵥ p) := by nlinarith
          rw [h1] at h2
          change a ⬝ᵥ b + α * β < 1
          nlinarith
  · change a ⬝ᵥ b + α * β < 1 at hlt
    refine PosDef.of_dotProduct_mulVec_pos hM_symm fun x hx ↦ ?_
    rw [star_trivial, hM_quad x]
    have hxx_pos : 0 < x ⬝ᵥ x := dotProduct_self_pos_of_ne_zero hx
    by_cases hα0 : α = 0
    · have ha0 : a = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hα0)
      simp [ha0, hxx_pos]
    · by_cases hβ0 : β = 0
      · have hb0 : b = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hβ0)
        simp [hb0, hxx_pos]
      · have _hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg (Ne.symm hα0)
        have _hβ_pos : 0 < β := lt_of_le_of_ne hβ_nonneg (Ne.symm hβ0)
        have hαβ_pos : 0 < 2 * α * β := by positivity
        have hCS := sq_dotProduct_le p x
        rw [hpp] at hCS
        have hle1 : 4 * α * β * (a ⬝ᵥ x) * (b ⬝ᵥ x) ≤ (p ⬝ᵥ x) ^ 2 := by
          linarith [hpq_diff x, sq_nonneg (q ⬝ᵥ x)]
        have hlt2 : 2 * α * β * (a ⬝ᵥ b + α * β) * (x ⬝ᵥ x) < 2 * α * β * (x ⬝ᵥ x) := by
          simpa using mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hαβ_pos) hxx_pos
        nlinarith

/-- Simpson-Porco and Monshizadeh's rank-one continuous-time diagonal stability criterion:
for $S = \mathrm{diag}(s)$ with $s_i > 0$ for all $i$ and $u, v \in \mathbb{R}^\iota$, the matrix
$-S + u v^\top$ is CTDS if and only if $\sum_i \frac{1}{s_i} \max(u_i v_i, 0) < 1$. -/
theorem isContinuousDiagStable_neg_diagonal_add_vecMulVec_iff [Fintype ι] [DecidableEq ι]
    {s : ι → ℝ} (hs : ∀ i, 0 < s i) (u v : ι → ℝ) :
    (-diagonal s + vecMulVec u v).IsContinuousDiagStable ↔
      ∑ i : ι, (1 / s i) * max (u i * v i) 0 < 1 := by
  let B : Matrix ι ι ℝ := -diagonal s + vecMulVec u v
  let w (d : ι → ℝ) : ι → ℝ := fun i ↦ (Real.sqrt (2 * d i * s i))⁻¹
  let a (d : ι → ℝ) : ι → ℝ := fun i ↦ w d i * d i * u i
  let b (d : ι → ℝ) : ι → ℝ := fun i ↦ w d i * v i
  have hw_sq : ∀ (d : ι → ℝ), (∀ i, 0 < d i) → ∀ i,
      w d i * w d i = (2 * d i * s i)⁻¹ := fun d hd i ↦ by
    have h2ds : 0 ≤ 2 * d i * s i := mul_nonneg (mul_nonneg zero_le_two (hd i).le) (hs i).le
    dsimp [w]
    rw [← mul_inv, Real.mul_self_sqrt h2ds]
  have hconj_eq : ∀ (d : ι → ℝ), (∀ i, 0 < d i) →
      star (diagonal (w d)) * (-(diagonal d * B + Bᵀ * diagonal d)) * diagonal (w d) =
        1 - (vecMulVec (a d) (b d) + vecMulVec (b d) (a d)) := by
    intro d hd
    have hstar : star (diagonal (w d)) = diagonal (w d) := diagonal_transpose (w d)
    rw [hstar]
    ext i j
    simp only [B, a, b, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_add, Matrix.transpose_neg,
      Matrix.diagonal_transpose, Matrix.transpose_vecMulVec, Matrix.vecMulVec_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hds_ne : 2 * d i * s i ≠ 0 :=
        (mul_pos (mul_pos zero_lt_two (hd i)) (hs i)).ne'
      have hdiag_one : w d i * (2 * d i * s i) * w d i = 1 := by
        calc
          w d i * (2 * d i * s i) * w d i = (w d i * w d i) * (2 * d i * s i) := by ring
          _ = 1 := by rw [hw_sq d hd i, inv_mul_cancel₀ hds_ne]
      linarith
    · simp only [hij, ↓reduceIte]; ring
  have hab_entry : ∀ (d : ι → ℝ), (∀ i, 0 < d i) → ∀ i,
      a d i * b d i = (u i * v i) / (2 * s i) := fun d hd i ↦ by
    have hdi : d i ≠ 0 := (hd i).ne'
    have hsi : s i ≠ 0 := (hs i).ne'
    calc
      a d i * b d i = (w d i * w d i) * d i * (u i * v i) := by dsimp [a, b]; ring
      _ = (2 * d i * s i)⁻¹ * d i * (u i * v i) := by rw [hw_sq d hd i]
      _ = (u i * v i) / (2 * s i) := by field_simp [hdi, hsi]
  have hmax_term : ∀ i : ι,
      (1 / s i) * max (u i * v i) 0 = (u i * v i) / (2 * s i) + |u i * v i| / (2 * s i) := by
    intro i
    have h2 := two_mul_max_zero_eq_add_abs (u i * v i)
    have hsi : s i ≠ 0 := (hs i).ne'
    calc
      (1 / s i) * max (u i * v i) 0 = (2 * max (u i * v i) 0) / (2 * s i) := by field_simp [hsi]
      _ = (u i * v i) / (2 * s i) + |u i * v i| / (2 * s i) := by rw [h2, add_div]
  rw [isContinuousDiagStable_iff_exists_pos_vec]
  refine ⟨fun ⟨d, hd, hPos⟩ ↦ ?_, fun hsum ↦ ?_⟩
  · have hw_ne : ∀ i, w d i ≠ 0 := fun i ↦
      inv_ne_zero (Real.sqrt_ne_zero'.mpr (mul_pos (mul_pos zero_lt_two (hd i)) (hs i)))
    have hW : (diagonal (w d)).IsNonsingularDiagonal :=
      (isNonsingularDiagonal_diagonal_iff (w d)).mpr hw_ne
    have hPos' : (1 - (vecMulVec (a d) (b d) + vecMulVec (b d) (a d))).PosDef := by
      rw [← hconj_eq d hd, Matrix.IsUnit.posDef_star_left_conjugate_iff hW.isUnit]
      exact hPos
    have hlt := (posDef_one_sub_vecMulVec_add_transpose_iff (a d) (b d)).mp hPos'
    have hCS := sum_abs_mul_le_norm_mul_norm (a d) (b d)
    have hsum_eq : ∑ i : ι, (1 / s i) * max (u i * v i) 0 =
        a d ⬝ᵥ b d + ∑ i : ι, |a d i * b d i| := by
      simp only [dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h2s_pos : 0 < 2 * s i := mul_pos zero_lt_two (hs i)
      rw [hmax_term i, hab_entry d hd i, abs_div, abs_of_pos h2s_pos]
    linarith
  · let p : ι → ℝ := fun i ↦ |u i| / Real.sqrt (2 * s i)
    let q : ι → ℝ := fun i ↦ |v i| / Real.sqrt (2 * s i)
    have hp_nonneg : ∀ i, 0 ≤ p i := fun i ↦ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have hq_nonneg : ∀ i, 0 ≤ q i := fun i ↦ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have hp_sq : ∀ i, p i ^ 2 = u i ^ 2 / (2 * s i) := fun i ↦ by
      have h2s : 0 ≤ 2 * s i := mul_nonneg zero_le_two (hs i).le
      dsimp [p]
      rw [div_pow, sq_abs, Real.sq_sqrt h2s]
    have hq_sq : ∀ i, q i ^ 2 = v i ^ 2 / (2 * s i) := fun i ↦ by
      have h2s : 0 ≤ 2 * s i := mul_nonneg zero_le_two (hs i).le
      dsimp [q]
      rw [div_pow, sq_abs, Real.sq_sqrt h2s]
    have hpq : ∀ i, p i * q i = |u i * v i| / (2 * s i) := fun i ↦ by
      have h2s : 0 ≤ 2 * s i := mul_nonneg zero_le_two (hs i).le
      dsimp [p, q]
      rw [div_mul_div_comm, ← abs_mul, Real.mul_self_sqrt h2s]
    let C : ℝ := (∑ i : ι, (p i + q i)) + 1
    have hC_pos : 0 < C := by
      have : 0 ≤ ∑ i : ι, (p i + q i) :=
        Finset.sum_nonneg fun i _ ↦ add_nonneg (hp_nonneg i) (hq_nonneg i)
      dsimp [C]; linarith
    let η : ℝ := (1 - ∑ i : ι, (1 / s i) * max (u i * v i) 0) / (2 * C)
    have hη_pos : 0 < η := div_pos (sub_pos.mpr hsum) (by positivity)
    let d : ι → ℝ := fun i ↦ (q i + η) / (p i + η)
    have hd_pos : ∀ i, 0 < d i := fun i ↦
      div_pos (add_pos_of_nonneg_of_pos (hq_nonneg i) hη_pos)
        (add_pos_of_nonneg_of_pos (hp_nonneg i) hη_pos)
    refine ⟨d, hd_pos, ?_⟩
    have hw_ne : ∀ i, w d i ≠ 0 := fun i ↦
      inv_ne_zero (Real.sqrt_ne_zero'.mpr (mul_pos (mul_pos zero_lt_two (hd_pos i)) (hs i)))
    have hW : (diagonal (w d)).IsNonsingularDiagonal :=
      (isNonsingularDiagonal_diagonal_iff (w d)).mpr hw_ne
    rw [← Matrix.IsUnit.posDef_star_left_conjugate_iff hW.isUnit, hconj_eq d hd_pos,
      posDef_one_sub_vecMulVec_add_transpose_iff]
    have ha_sq_le : ∀ i, a d i ^ 2 ≤ p i * q i + η * (p i + q i) := fun i ↦ by
      have hdi : d i ≠ 0 := (hd_pos i).ne'
      have hsi : s i ≠ 0 := (hs i).ne'
      have ha_eq : a d i ^ 2 = d i * p i ^ 2 := by
        calc
          a d i ^ 2 = (w d i * w d i) * d i ^ 2 * u i ^ 2 := by dsimp [a]; ring
          _ = (2 * d i * s i)⁻¹ * d i ^ 2 * u i ^ 2 := by rw [hw_sq d hd_pos i]
          _ = d i * (u i ^ 2 / (2 * s i)) := by field_simp [hdi, hsi]
          _ = d i * p i ^ 2 := by rw [hp_sq i]
      have hpη_pos : 0 < p i + η := add_pos_of_nonneg_of_pos (hp_nonneg i) hη_pos
      have hle1 : d i * p i ^ 2 ≤ p i * q i + η * p i := by
        dsimp [d]
        rw [div_mul_eq_mul_div, div_le_iff₀ hpη_pos]
        have _hid : (p i * q i + η * p i) * (p i + η) - (q i + η) * p i ^ 2 =
            η * (q i + η) * p i := by ring
        have hnn : 0 ≤ η * (q i + η) * p i :=
          mul_nonneg (mul_nonneg hη_pos.le (by linarith [hq_nonneg i])) (hp_nonneg i)
        linarith
      have hle2 : p i * q i + η * p i ≤ p i * q i + η * (p i + q i) := by
        nlinarith [hq_nonneg i]
      exact ha_eq ▸ hle1.trans hle2
    have hb_sq_le : ∀ i, b d i ^ 2 ≤ p i * q i + η * (p i + q i) := fun i ↦ by
      have hdi : d i ≠ 0 := (hd_pos i).ne'
      have hsi : s i ≠ 0 := (hs i).ne'
      have hb_eq : b d i ^ 2 = (d i)⁻¹ * q i ^ 2 := by
        calc
          b d i ^ 2 = (w d i * w d i) * v i ^ 2 := by dsimp [b]; ring
          _ = (2 * d i * s i)⁻¹ * v i ^ 2 := by rw [hw_sq d hd_pos i]
          _ = (d i)⁻¹ * (v i ^ 2 / (2 * s i)) := by field_simp [hdi, hsi]
          _ = (d i)⁻¹ * q i ^ 2 := by rw [hq_sq i]
      have hqη_pos : 0 < q i + η := add_pos_of_nonneg_of_pos (hq_nonneg i) hη_pos
      have hle1 : (d i)⁻¹ * q i ^ 2 ≤ p i * q i + η * q i := by
        dsimp [d]
        rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ hqη_pos]
        have _hid : (p i * q i + η * q i) * (q i + η) - (p i + η) * q i ^ 2 =
            η * (p i + η) * q i := by ring
        have hnn : 0 ≤ η * (p i + η) * q i :=
          mul_nonneg (mul_nonneg hη_pos.le (by linarith [hp_nonneg i])) (hq_nonneg i)
        linarith
      have hle2 : p i * q i + η * q i ≤ p i * q i + η * (p i + q i) := by
        nlinarith [hp_nonneg i]
      exact hb_eq ▸ hle1.trans hle2
    let Bnd : ℝ := (∑ i : ι, p i * q i) + η * C
    have hBnd_pos : 0 ≤ Bnd := by
      have : 0 ≤ ∑ i : ι, p i * q i :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_nonneg i) (hq_nonneg i)
      dsimp [Bnd]; positivity
    have hnorm_a_sq : ‖toLp 2 (a d)‖ ^ 2 ≤ Bnd := by
      rw [norm_toLp_sq_eq_dotProduct_self]
      calc
        a d ⬝ᵥ a d = ∑ i : ι, a d i ^ 2 := by simp [dotProduct, sq]
        _ ≤ ∑ i : ι, (p i * q i + η * (p i + q i)) := Finset.sum_le_sum fun i _ ↦ ha_sq_le i
        _ = (∑ i : ι, p i * q i) + η * ∑ i : ι, (p i + q i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ Bnd := by dsimp [Bnd, C]; linarith
    have hnorm_b_sq : ‖toLp 2 (b d)‖ ^ 2 ≤ Bnd := by
      rw [norm_toLp_sq_eq_dotProduct_self]
      calc
        b d ⬝ᵥ b d = ∑ i : ι, b d i ^ 2 := by simp [dotProduct, sq]
        _ ≤ ∑ i : ι, (p i * q i + η * (p i + q i)) := Finset.sum_le_sum fun i _ ↦ hb_sq_le i
        _ = (∑ i : ι, p i * q i) + η * ∑ i : ι, (p i + q i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ Bnd := by dsimp [Bnd, C]; linarith
    have hprod_le : ‖toLp 2 (a d)‖ * ‖toLp 2 (b d)‖ ≤ Bnd := by
      have hmul_sq : (‖toLp 2 (a d)‖ * ‖toLp 2 (b d)‖) ^ 2 ≤ Bnd ^ 2 := by
        rw [mul_pow, sq Bnd]
        exact mul_le_mul hnorm_a_sq hnorm_b_sq (sq_nonneg _) hBnd_pos
      have _hnn : 0 ≤ ‖toLp 2 (a d)‖ * ‖toLp 2 (b d)‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith [sq_le_sq.mp hmul_sq]
    have hdot_add : a d ⬝ᵥ b d + ∑ i : ι, p i * q i =
        ∑ i : ι, (1 / s i) * max (u i * v i) 0 := by
      simp only [dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hab_entry d hd_pos i, hpq i, hmax_term i]
    have hηC : η * C = (1 - ∑ i : ι, (1 / s i) * max (u i * v i) 0) / 2 := by
      dsimp [η]
      field_simp [hC_pos.ne']
    dsimp [Bnd] at hprod_le
    linarith

/-! ### Non-Degenerate $2 \times 2$ Witnesses -/

/-- Non-degenerate $2 \times 2$ witness for the rank-one CTDS criterion with strictly positive
diagonal entries and mixed-sign nonzero rank-one factors. -/
theorem exists_isContinuousDiagStable_neg_diagonal_add_vecMulVec_fin_two :
    ∃ (s u v : Fin 2 → ℝ),
      (∀ i, 0 < s i) ∧ (∀ i, u i ≠ 0) ∧ (∀ i, v i ≠ 0) ∧
      0 < u 0 * v 0 ∧ u 1 * v 1 < 0 ∧
      (-diagonal s + vecMulVec u v).IsContinuousDiagStable := by
  let s : Fin 2 → ℝ := ![2, 3]
  let u : Fin 2 → ℝ := ![1, 2]
  let v : Fin 2 → ℝ := ![1, -2]
  have hs : ∀ i : Fin 2, 0 < s i := fun i ↦ by fin_cases i <;> norm_num [s]
  refine ⟨s, u, v, hs, fun i ↦ by fin_cases i <;> norm_num [u],
    fun i ↦ by fin_cases i <;> norm_num [v], by norm_num [u, v], by norm_num [u, v], ?_⟩
  rw [isContinuousDiagStable_neg_diagonal_add_vecMulVec_iff hs]
  simp [s, u, v, Fin.sum_univ_two]
  norm_num

/-- Non-degenerate $2 \times 2$ sharpness witness for the rank-one CTDS criterion where the
threshold sum equals $1$ (in particular $\ge 1$) and continuous-time diagonal stability fails. -/
theorem exists_not_isContinuousDiagStable_neg_diagonal_add_vecMulVec_fin_two :
    ∃ (s u v : Fin 2 → ℝ),
      (∀ i, 0 < s i) ∧ (∀ i, u i ≠ 0) ∧ (∀ i, v i ≠ 0) ∧
      1 ≤ ∑ i : Fin 2, (1 / s i) * max (u i * v i) 0 ∧
      ¬ (-diagonal s + vecMulVec u v).IsContinuousDiagStable := by
  let s : Fin 2 → ℝ := ![2, 3]
  let u : Fin 2 → ℝ := ![1, 1]
  let v : Fin 2 → ℝ := ![1, 3 / 2]
  have hs : ∀ i : Fin 2, 0 < s i := fun i ↦ by fin_cases i <;> norm_num [s]
  have hsum : ∑ i : Fin 2, (1 / s i) * max (u i * v i) 0 = 1 := by
    simp [s, u, v, Fin.sum_univ_two]
    norm_num
  refine ⟨s, u, v, hs, fun i ↦ by fin_cases i <;> norm_num [u],
    fun i ↦ by fin_cases i <;> norm_num [v], hsum.ge, ?_⟩
  rw [isContinuousDiagStable_neg_diagonal_add_vecMulVec_iff hs, hsum]
  exact lt_irrefl 1

end Matrix

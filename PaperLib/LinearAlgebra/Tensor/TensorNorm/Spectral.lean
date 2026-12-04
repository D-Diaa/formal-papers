module

public import PaperLib.LinearAlgebra.Tensor.TensorNorm.Basic
public import PaperLib.LinearAlgebra.StructuredTensor.Gershgorin
public import PaperLib.LinearAlgebra.StructuredTensor.MaxEigenvalue
public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import Mathlib.Analysis.Convex.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Mul

/-!
# Spectral Theory of Induced Euclidean `2`-Norms and Symmetric Higher-Order Power Iteration

Spectral theory for induced Euclidean `2`-norms of `(1, m)`-tensors
`PaperLib.TensorNorm.Tensor1M d m n ℝ`, tensor squaring and symmetrization, variational
Z-eigenvalue characterization, orthogonal/unitary invariance, partial-symmetry power-iteration
identities, and monotone ascent of symmetric higher-order power iteration on convex unit-ball
forms.

## Main declarations

* `PaperLib.TensorNorm.Tensor1M.e2`, `PaperLib.TensorNorm.Tensor1M.l2Norm`,
  `PaperLib.TensorNorm.Tensor1M.l2Norm_eq_sSup`,
  `PaperLib.TensorNorm.Tensor1M.l2Norm_eq_sSup_sphere`,
  `PaperLib.TensorNorm.Tensor1M.exists_dot_eq_one_l2Norm`,
  `PaperLib.TensorNorm.Tensor1M.l2Norm_eq_zero_iff`: Euclidean coordinate bridge
  `(Fin k → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k)` and induced `2`-norm on `Tensor1M d m n ℝ`.
* `PaperLib.TensorNorm.Tensor1M.square`, `PaperLib.TensorNorm.Tensor1M.symmSquare`: tensor square
  `B.square : CubicTensor (2 * m) n R` and symmetrized square
  `B.symmSquare : CubicTensor (2 * m) n ℝ` (via `CubicTensor.symmetrize` from
  `PaperLib.LinearAlgebra.StructuredTensor.Gershgorin`) preserving
  `homogForm x = ‖e2 d (B.contractVec x)‖^2`.
* `PaperLib.CubicTensor.isZEigenpair_neg`, `PaperLib.CubicTensor.isZEigenvalue_neg`,
  `PaperLib.CubicTensor.maxZEigenvalue_nonneg_of_homogForm_nonneg`: negation symmetry and
  nonnegativity for `CubicTensor.maxZEigenvalue`.
* `PaperLib.TensorNorm.Tensor1M.vecContract_square`,
  `PaperLib.TensorNorm.Tensor1M.vecContract_symmSquare`,
  `PaperLib.TensorNorm.Tensor1M.vecContract_symmSquare_eq_square`: partial-symmetry contraction
  identities
  `(B.symmSquare).vecContract x = (B.square).vecContract x = (B.contractMat x)ᵀ *ᵥ B.contractVec x`.
* `PaperLib.TensorNorm.Tensor1M.l2Norm_sq_eq_maxZEigenvalue`,
  `PaperLib.TensorNorm.Tensor1M.l2Norm_eq_sqrt_maxZEigenvalue`,
  `PaperLib.TensorNorm.Tensor1M.isZEigenpair_symmSquare_norm_eq`,
  `PaperLib.TensorNorm.Tensor1M.l2Norm_eq_norm_contractVec_of_maxZEigenpair`,
  `PaperLib.TensorNorm.Tensor1M.l2Norm_postMulMatrix_unitary`,
  `PaperLib.TensorNorm.Tensor1M.l2Norm_allModeCovProd_unitary`,
  `PaperLib.TensorNorm.Tensor1M.l2Norm_unitary_invariant`: variational Z-eigenvalue formula for
  `B.l2Norm`, Z-eigenpair norm identities, and left/right unitary invariance.
* `PaperLib.CubicTensor.powerIterStep`, `PaperLib.CubicTensor.powerIterSeq`,
  `PaperLib.CubicTensor.homogForm_le_homogForm_powerIterStep`,
  `PaperLib.CubicTensor.homogForm_powerIterSeq_monotone`: symmetric higher-order power iteration
  and monotone ascent on convex unit-ball forms.
* `Fin 2` non-vacuity and sharpness witnesses on `PaperLib.TensorNorm.Tensor1M.symmWitness`
  (`l2Norm = √2`, convex unit-ball form) and `PaperLib.TensorNorm.Tensor1M.offDiagTensor`
  (`B⁰ = [[0, 1], [1, 0]]`, non-convex unit-ball form with period-2 power-iteration cycle).
-/

public section

open scoped Matrix InnerProductSpace
open PaperLib.TensorNorm

/-! ### Section 1: Euclidean coordinate bridge and induced `2`-norm on `Tensor1M` -/

namespace PaperLib.TensorNorm

namespace Tensor1M

section EuclideanBridge

/-- Canonical real linear equivalence between `(Fin k → ℝ)` and `EuclideanSpace ℝ (Fin k)`. -/
def e2 (k : ℕ) : (Fin k → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
  (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm

/-- Definitional formula for `Tensor1M.e2`. -/
theorem e2_def (k : ℕ) : e2 k = (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm := by rfl

/-- Coordinate evaluation of `Tensor1M.e2`. -/
@[simp] theorem e2_apply (k : ℕ) (x : Fin k → ℝ) (i : Fin k) : e2 k x i = x i := by rfl

/-- Inverse coordinate evaluation of `Tensor1M.e2`. -/
@[simp] theorem e2_symm_apply (k : ℕ) (y : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    (e2 k).symm y i = y i := by rfl

/-- Squared Euclidean norm in `EuclideanSpace ℝ (Fin k)` equals the Euclidean self dot product. -/
theorem norm_e2_sq (k : ℕ) (x : Fin k → ℝ) : ‖e2 k x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

/-- Real inner product in `EuclideanSpace ℝ (Fin k)` equals the Euclidean dot product. -/
theorem inner_e2 (k : ℕ) (x y : Fin k → ℝ) : ⟪e2 k x, e2 k y⟫_ℝ = x ⬝ᵥ y := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- Unit Euclidean norm characterization via dot products. -/
theorem norm_e2_eq_one_iff (k : ℕ) (x : Fin k → ℝ) : ‖e2 k x‖ = 1 ↔ x ⬝ᵥ x = 1 := by
  rw [← norm_e2_sq k x]
  constructor
  · intro h; rw [h, one_pow]
  · intro h
    have hsq : ‖e2 k x‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa using h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Closed unit ball characterization via dot products. -/
theorem norm_e2_le_one_iff (k : ℕ) (x : Fin k → ℝ) : ‖e2 k x‖ ≤ 1 ↔ x ⬝ᵥ x ≤ 1 := by
  rw [← norm_e2_sq k x]
  constructor
  · intro h; simpa using pow_le_pow_left₀ (norm_nonneg _) h 2
  · intro h
    have hsq : ‖e2 k x‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa using h
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq

end EuclideanBridge

section L2Norm

variable {d m n : ℕ}

/-- Induced Euclidean `2`-norm `sup_{‖x‖₂ ≤ 1} ‖B x^m‖₂` of a real `(1, m)`-tensor `B`. -/
noncomputable def l2Norm (B : Tensor1M d m n ℝ) : ℝ := B.inducedNorm (e2 d) (e2 n)

/-- Definitional formula for `Tensor1M.l2Norm`. -/
theorem l2Norm_def (B : Tensor1M d m n ℝ) : B.l2Norm = B.inducedNorm (e2 d) (e2 n) := by rfl

/-- `Tensor1M.l2Norm` is nonnegative. -/
theorem l2Norm_nonneg (B : Tensor1M d m n ℝ) : 0 ≤ B.l2Norm := by
  rw [l2Norm_def]; exact inducedNorm_nonneg (e2 d) (e2 n) B

/-- Homogeneous Euclidean bound `‖e2 d (B.contractVec x)‖ ≤ B.l2Norm * ‖e2 n x‖ ^ m`. -/
theorem norm_contractVec_le_l2Norm (B : Tensor1M d m n ℝ) (x : Fin n → ℝ) :
    ‖e2 d (B.contractVec x)‖ ≤ B.l2Norm * ‖e2 n x‖ ^ m := by
  rw [l2Norm_def]; exact norm_contractVec_le_inducedNorm (e2 d) (e2 n) B x

/-- Unit-ball Euclidean bound: if `‖e2 n x‖ ≤ 1`, then `‖e2 d (B.contractVec x)‖ ≤ B.l2Norm`. -/
theorem norm_contractVec_le_l2Norm_of_norm_le_one (B : Tensor1M d m n ℝ) {x : Fin n → ℝ}
    (hx : ‖e2 n x‖ ≤ 1) : ‖e2 d (B.contractVec x)‖ ≤ B.l2Norm := by
  rw [l2Norm_def]; exact norm_contractVec_le_inducedNorm_of_norm_le_one (e2 d) (e2 n) B hx

/-- Unit-ball supremum formula for `Tensor1M.l2Norm`. -/
theorem l2Norm_eq_sSup (B : Tensor1M d m n ℝ) :
    B.l2Norm = sSup { ‖e2 d (B.contractVec x)‖ | (x : Fin n → ℝ) (_ : ‖e2 n x‖ ≤ 1) } := by
  rw [l2Norm_def]; exact inducedNorm_eq_sSup (e2 d) (e2 n) B

/-- Unit-sphere supremum formula for `Tensor1M.l2Norm` when `0 < m` and `0 < n`. -/
theorem l2Norm_eq_sSup_sphere (hm : 0 < m) (hn : 0 < n) (B : Tensor1M d m n ℝ) :
    B.l2Norm = sSup { ‖e2 d (B.contractVec x)‖ | (x : Fin n → ℝ) (_ : ‖e2 n x‖ = 1) } := by
  rw [l2Norm_def]; exact inducedNorm_eq_sSup_sphere (e2 d) (e2 n) B hm hn

/-- Sphere attainment for `Tensor1M.l2Norm`: when `0 < m` and `0 < n`, there exists `x` with
`x ⬝ᵥ x = 1` attaining `‖e2 d (B.contractVec x)‖ = B.l2Norm`. -/
theorem exists_dot_eq_one_l2Norm (hm : 0 < m) (hn : 0 < n) (B : Tensor1M d m n ℝ) :
    ∃ x : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ ‖e2 d (B.contractVec x)‖ = B.l2Norm := by
  obtain ⟨x, hx1, hx⟩ := exists_coord_norm_eq_one_inducedNorm (e2 d) (e2 n) B hm hn
  exact ⟨x, (norm_e2_eq_one_iff n x).mp hx1, hx⟩

/-- Definiteness of `Tensor1M.l2Norm` under covariant symmetry: `B.l2Norm = 0 ↔ B = 0`. -/
theorem l2Norm_eq_zero_iff {B : Tensor1M d m n ℝ} (hB : B.IsCovSymmetric) :
    B.l2Norm = 0 ↔ B = 0 := by
  rw [l2Norm_def]; exact inducedNorm_eq_zero_iff (e2 d) (e2 n) hB

/-- Positivity of `Tensor1M.l2Norm` on nonzero covariantly symmetric `(1, m)`-tensors. -/
theorem l2Norm_pos_iff {B : Tensor1M d m n ℝ} (hB : B.IsCovSymmetric) :
    0 < B.l2Norm ↔ B ≠ 0 := by
  rw [l2Norm_def]; exact inducedNorm_pos_iff (e2 d) (e2 n) hB

/-- The Euclidean `2`-norm of the zero `(1, m)`-tensor is zero. -/
@[simp] theorem l2Norm_zero : (0 : Tensor1M d m n ℝ).l2Norm = 0 := by
  rw [l2Norm_def]; exact inducedNorm_zero (e2 d) (e2 n)

/-- Triangle inequality for `Tensor1M.l2Norm`. -/
theorem l2Norm_add_le (B C : Tensor1M d m n ℝ) :
    (B + C).l2Norm ≤ B.l2Norm + C.l2Norm := by
  rw [l2Norm_def, l2Norm_def, l2Norm_def]; exact inducedNorm_add_le (e2 d) (e2 n) B C

/-- Positive homogeneity of `Tensor1M.l2Norm` under real scalar multiplication. -/
theorem l2Norm_smul (c : ℝ) (B : Tensor1M d m n ℝ) :
    (c • B).l2Norm = ‖c‖ * B.l2Norm := by
  rw [l2Norm_def, l2Norm_def]; exact inducedNorm_smul (e2 d) (e2 n) c B

/-- Negation invariance of `Tensor1M.l2Norm`. -/
@[simp] theorem l2Norm_neg (B : Tensor1M d m n ℝ) : (-B).l2Norm = B.l2Norm := by
  rw [l2Norm_def, l2Norm_def]; exact inducedNorm_neg (e2 d) (e2 n) B

/-- Subadditivity of `Tensor1M.l2Norm` on differences. -/
theorem l2Norm_sub_le (B C : Tensor1M d m n ℝ) :
    (B - C).l2Norm ≤ B.l2Norm + C.l2Norm := by
  rw [l2Norm_def, l2Norm_def, l2Norm_def]; exact inducedNorm_sub_le (e2 d) (e2 n) B C

/-- Reverse triangle inequality for `Tensor1M.l2Norm`. -/
theorem abs_l2Norm_sub_l2Norm_le (B C : Tensor1M d m n ℝ) :
    |B.l2Norm - C.l2Norm| ≤ (B - C).l2Norm := by
  rw [l2Norm_def, l2Norm_def, l2Norm_def]
  exact abs_inducedNorm_sub_inducedNorm_le (e2 d) (e2 n) B C

end L2Norm

end Tensor1M

end PaperLib.TensorNorm

/-! ### Section 2: Tensor squaring and symmetrization -/

namespace PaperLib.TensorNorm

namespace Tensor1M

private def splitIdxEquiv (m n : ℕ) :
    (Fin (2 * m) → Fin n) ≃ (Fin m → Fin n) × (Fin m → Fin n) where
  toFun idx := (fun a : Fin m ↦ idx ⟨a.1, by omega⟩, fun b : Fin m ↦ idx ⟨m + b.1, by omega⟩)
  invFun p k := if h : k.1 < m then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - m, by have _hk := k.isLt; omega⟩
  left_inv idx := by
    funext k; dsimp; split_ifs with h
    · rfl
    · congr 1; ext; dsimp; omega
  right_inv p := by
    ext a
    · simp [a.isLt]
    · have h : ¬ (m + a.1 < m) := by omega
      simp [h]

private def sumFinEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun
    | Sum.inl a => ⟨a.1, by omega⟩
    | Sum.inr b => ⟨m + b.1, by omega⟩
  invFun k :=
    if h : k.1 < m then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - m, by have _hk := k.isLt; omega⟩
  left_inv s := by
    rcases s with a | b
    · simp [a.isLt]
    · have h : ¬ (m + b.1 < m) := by omega
      simp [h]
  right_inv k := by
    dsimp; split_ifs with h
    · rfl
    · ext; dsimp; omega

private lemma prod_split_eq {m n : ℕ} {R : Type*} [CommSemiring R]
    (x : Fin n → R) (idx : Fin (2 * m) → Fin n) :
    ∏ k : Fin (2 * m), x (idx k) =
      (∏ a : Fin m, x (idx ⟨a.1, by omega⟩)) * (∏ b : Fin m, x (idx ⟨m + b.1, by omega⟩)) := by
  rw [← Equiv.prod_comp (sumFinEquiv m) (fun k ↦ x (idx k)), Fintype.prod_sum_type]
  rfl

/-- Tensor square `B.square : CubicTensor (2 * m) n R` obtained by contracting the contravariant
mode of `B` with itself and concatenating the prefix and suffix covariant modes. -/
def square {d m n : ℕ} {R : Type*} [CommSemiring R] (B : Tensor1M d m n R) :
    CubicTensor (2 * m) n R :=
  fun idx ↦
    ∑ α : Fin d,
      B α (fun a : Fin m ↦ idx ⟨a.1, by omega⟩) * B α (fun b : Fin m ↦ idx ⟨m + b.1, by omega⟩)

/-- Definitional formula for `Tensor1M.square`. -/
theorem square_def {d m n : ℕ} {R : Type*} [CommSemiring R] (B : Tensor1M d m n R) :
    B.square = fun idx ↦ ∑ α : Fin d,
      B α (fun a : Fin m ↦ idx ⟨a.1, by omega⟩) *
        B α (fun b : Fin m ↦ idx ⟨m + b.1, by omega⟩) := by rfl

/-- Entrywise coordinate formula for `Tensor1M.square`. -/
@[simp, grind =] theorem square_apply {d m n : ℕ} {R : Type*} [CommSemiring R]
    (B : Tensor1M d m n R) (idx : Fin (2 * m) → Fin n) :
    B.square idx = ∑ α : Fin d,
      B α (fun a : Fin m ↦ idx ⟨a.1, by omega⟩) *
        B α (fun b : Fin m ↦ idx ⟨m + b.1, by omega⟩) := by rfl

private lemma splitIdxEquiv_symm_left {m n : ℕ} (idx₁ idx₂ : Fin m → Fin n) (a : Fin m)
    (ha : a.1 < 2 * m) : (splitIdxEquiv m n).symm (idx₁, idx₂) ⟨a.1, ha⟩ = idx₁ a := by
  simp [splitIdxEquiv, a.isLt]

private lemma splitIdxEquiv_symm_right {m n : ℕ} (idx₁ idx₂ : Fin m → Fin n) (b : Fin m)
    (hb : m + b.1 < 2 * m) : (splitIdxEquiv m n).symm (idx₁, idx₂) ⟨m + b.1, hb⟩ = idx₂ b := by
  have hnot : ¬ (m + b.1 < m) := by omega
  simp [splitIdxEquiv, hnot]

/-- The homogeneous form of `B.square` equals `B.contractVec x ⬝ᵥ B.contractVec x`. -/
theorem homogForm_square {d m n : ℕ} {R : Type*} [CommSemiring R]
    (B : Tensor1M d m n R) (x : Fin n → R) :
    (B.square).homogForm x = B.contractVec x ⬝ᵥ B.contractVec x := by
  rw [CubicTensor.homogForm_def, dotProduct]
  simp_rw [square_apply, prod_split_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Equiv.sum_comp (splitIdxEquiv m n).symm, Fintype.sum_prod_type]
  have hterm (idx₁ idx₂ : Fin m → Fin n) :
      B α (fun a : Fin m ↦ (splitIdxEquiv m n).symm (idx₁, idx₂) ⟨a.1, by omega⟩) *
        B α (fun b : Fin m ↦ (splitIdxEquiv m n).symm (idx₁, idx₂) ⟨m + b.1, by omega⟩) *
        ((∏ a : Fin m, x ((splitIdxEquiv m n).symm (idx₁, idx₂) ⟨a.1, by omega⟩)) *
          ∏ b : Fin m, x ((splitIdxEquiv m n).symm (idx₁, idx₂) ⟨m + b.1, by omega⟩)) =
        (B α idx₁ * ∏ a : Fin m, x (idx₁ a)) * (B α idx₂ * ∏ b : Fin m, x (idx₂ b)) := by
    simp only [splitIdxEquiv_symm_left, splitIdxEquiv_symm_right]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← CubicTensor.homogForm_def,
    ← contractVec_apply]

/-- The homogeneous form of `B.square` equals `‖e2 d (B.contractVec x)‖ ^ 2`. -/
theorem homogForm_square_eq_norm_sq {d m n : ℕ} (B : Tensor1M d m n ℝ) (x : Fin n → ℝ) :
    (B.square).homogForm x = ‖e2 d (B.contractVec x)‖ ^ 2 := by
  rw [homogForm_square, norm_e2_sq]

/-- Tensor square of the zero `(1, m)`-tensor is zero. -/
@[simp, grind =] theorem square_zero_left {d m n : ℕ} {R : Type*} [CommSemiring R] :
    (0 : Tensor1M d m n R).square = 0 := by
  funext idx; simp [square_apply]

section SymmSquare

variable {d m n : ℕ}

/-- Symmetrized tensor square `B.symmSquare : CubicTensor (2 * m) n ℝ` of a real
`(1, m)`-tensor `B`. -/
noncomputable def symmSquare (B : Tensor1M d m n ℝ) : CubicTensor (2 * m) n ℝ := B.square.symmetrize

/-- Definitional formula for `Tensor1M.symmSquare`. -/
theorem symmSquare_def (B : Tensor1M d m n ℝ) : B.symmSquare = B.square.symmetrize := by rfl

/-- `B.symmSquare` is a symmetric order-`(2 * m)` cubic tensor. -/
theorem isSymmetric_symmSquare (B : Tensor1M d m n ℝ) : (B.symmSquare).IsSymmetric := by
  rw [symmSquare_def]; exact B.square.isSymmetric_symmetrize

/-- The homogeneous form of `B.symmSquare` equals `B.contractVec x ⬝ᵥ B.contractVec x`. -/
theorem homogForm_symmSquare (B : Tensor1M d m n ℝ) (x : Fin n → ℝ) :
    (B.symmSquare).homogForm x = B.contractVec x ⬝ᵥ B.contractVec x := by
  rw [symmSquare_def, CubicTensor.homogForm_symmetrize, homogForm_square]

/-- The homogeneous form of `B.symmSquare` equals `‖e2 d (B.contractVec x)‖ ^ 2`. -/
theorem homogForm_symmSquare_eq_norm_sq (B : Tensor1M d m n ℝ) (x : Fin n → ℝ) :
    (B.symmSquare).homogForm x = ‖e2 d (B.contractVec x)‖ ^ 2 := by
  rw [homogForm_symmSquare, norm_e2_sq]

/-- The homogeneous form of `B.symmSquare` is everywhere nonnegative. -/
theorem homogForm_symmSquare_nonneg (B : Tensor1M d m n ℝ) (x : Fin n → ℝ) :
    0 ≤ (B.symmSquare).homogForm x := by
  rw [homogForm_symmSquare_eq_norm_sq]; exact sq_nonneg _

/-- Symmetrized tensor square of the zero `(1, m)`-tensor is zero. -/
@[simp, grind =] theorem symmSquare_zero_left :
    (0 : Tensor1M d m n ℝ).symmSquare = 0 := by
  rw [symmSquare_def, square_zero_left, CubicTensor.symmetrize_zero]

end SymmSquare

end Tensor1M

end PaperLib.TensorNorm

/-! ### Section 3: Maximum Z-eigenvalue and Z-eigenpair existence -/

namespace PaperLib.CubicTensor

section MaxZEigenvalue

variable {m n : ℕ}

/-- Negating `A` negates the Z-eigenvalue in any Z-eigenpair. -/
theorem isZEigenpair_neg (A : _root_.CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    (-A).IsZEigenpair (-lam) x ↔ A.IsZEigenpair lam x := by
  rw [_root_.CubicTensor.isZEigenpair_iff, _root_.CubicTensor.isZEigenpair_iff,
    _root_.CubicTensor.vecContract_neg, neg_smul, neg_inj]

/-- Negating `A` negates Z-eigenvalues. -/
theorem isZEigenvalue_neg (A : _root_.CubicTensor m n ℝ) (lam : ℝ) :
    (-A).IsZEigenvalue (-lam) ↔ A.IsZEigenvalue lam := by
  simp only [_root_.CubicTensor.isZEigenvalue_iff, isZEigenpair_neg]

/-- Nonnegativity of `maxZEigenvalue` whenever `A.homogForm` is everywhere nonnegative. -/
theorem maxZEigenvalue_nonneg_of_homogForm_nonneg (hm : 0 < m) {A : _root_.CubicTensor m n ℝ}
    (hnn : ∀ x : Fin n → ℝ, 0 ≤ A.homogForm x) : 0 ≤ A.maxZEigenvalue := by
  rw [_root_.CubicTensor.maxZEigenvalue_def]
  by_cases hne : A.zEigenvalueSet.Nonempty
  · obtain ⟨lam, x, hx⟩ := hne
    have hlam_nn : 0 ≤ lam := by rw [← hx.homogForm_eq hm]; exact hnn x
    exact hlam_nn.trans (le_csSup (_root_.CubicTensor.zEigenvalueSet_bddAbove hm A) ⟨x, hx⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

end MaxZEigenvalue

end PaperLib.CubicTensor

/-! ### Section 4: Appendix A partial-symmetry contraction identities -/

namespace PaperLib.TensorNorm

namespace Tensor1M

section PartialSymmetry

private lemma prod_erase_zero_split {m n : ℕ} {R : Type*} [CommSemiring R] (hm : 0 < m)
    (x : Fin n → R) (idx : Fin (2 * m) → Fin n) :
    ∏ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (2 * m)), x (idx k) =
      (∏ a ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), x (idx ⟨a.1, by omega⟩)) *
        (∏ b : Fin m, x (idx ⟨m + b.1, by omega⟩)) := by
  let i0 : Fin m := ⟨0, hm⟩
  let j0 : Fin (2 * m) := ⟨0, by omega⟩
  let s1 : Finset (Fin m ⊕ Fin m) :=
    (Finset.univ.erase i0).map ⟨Sum.inl, Sum.inl_injective⟩
  let s2 : Finset (Fin m ⊕ Fin m) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rcases Finset.mem_map.mp hu1 with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hu2 with ⟨b, _, h⟩
    exact Sum.inl_ne_inr h.symm
  have hbij : ∏ u ∈ s1 ∪ s2, x (idx (sumFinEquiv m u)) =
      ∏ k ∈ Finset.univ.erase j0, x (idx k) := by
    refine Finset.prod_bij (fun u _ ↦ sumFinEquiv m u) (fun u hu ↦ ?_)
      (fun u _ v _ huv ↦ (sumFinEquiv m).injective huv) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      rcases Finset.mem_union.mp hu with hu1 | hu2
      · rcases Finset.mem_map.mp hu1 with ⟨a, ha, rfl⟩
        intro h
        have hv : a.1 = 0 := congrArg Fin.val h
        exact (Finset.mem_erase.mp ha).1 (Fin.ext hv)
      · rcases Finset.mem_map.mp hu2 with ⟨b, _, rfl⟩
        intro h
        have hv := congrArg Fin.val h
        change m + b.1 = 0 at hv
        omega
    · have hk0 : k.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      by_cases hlt : k.1 < m
      · refine ⟨Sum.inl ⟨k.1, hlt⟩, Finset.mem_union_left _ (Finset.mem_map.mpr
          ⟨⟨k.1, hlt⟩, Finset.mem_erase.mpr ⟨fun h ↦ hk0 (congrArg Fin.val h), Finset.mem_univ _⟩,
            rfl⟩), by ext; rfl⟩
      · refine ⟨Sum.inr ⟨k.1 - m, by have _hk' := k.isLt; omega⟩, Finset.mem_union_right _
          (Finset.mem_map.mpr
            ⟨⟨k.1 - m, by have _hk' := k.isLt; omega⟩, Finset.mem_univ _, rfl⟩),
          by ext; change m + (k.1 - m) = k.1; omega⟩
  rw [← hbij, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
  rfl

/-- Contraction of `B.square` along one vector yields `(B.contractMat x)ᵀ *ᵥ B.contractVec x`. -/
theorem vecContract_square {d m n : ℕ} {R : Type*} [CommSemiring R] (hm : 0 < m)
    (B : Tensor1M d m n R) (x : Fin n → R) :
    (B.square).vecContract x = (B.contractMat x)ᵀ *ᵥ B.contractVec x := by
  funext j
  have hm2 : 0 < 2 * m := by omega
  rw [CubicTensor.vecContract_apply_of_pos hm2, Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply, contractMat_apply, contractVec_apply,
    CubicTensor.vecContract_apply_of_pos hm, CubicTensor.homogForm_def]
  have hite (idx : Fin (2 * m) → Fin n) :
      (if idx ⟨0, hm2⟩ = j then
        B.square idx * ∏ k ∈ Finset.univ.erase (⟨0, hm2⟩ : Fin (2 * m)), x (idx k)
      else 0) =
        ∑ α : Fin d,
          (if idx ⟨0, hm2⟩ = j then
            B α (fun a : Fin m ↦ idx ⟨a.1, by omega⟩) *
              ∏ a ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), x (idx ⟨a.1, by omega⟩) else 0) *
          (B α (fun b : Fin m ↦ idx ⟨m + b.1, by omega⟩) *
            ∏ b : Fin m, x (idx ⟨m + b.1, by omega⟩)) := by
    rw [square_apply, prod_erase_zero_split hm x, Finset.sum_mul]
    by_cases hj : idx ⟨0, hm2⟩ = j
    · simp only [hj, ↓reduceIte]
      exact Finset.sum_congr rfl fun α _ ↦ by ring
    · simp only [hj, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  simp_rw [hite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Equiv.sum_comp (splitIdxEquiv m n).symm, Fintype.sum_prod_type]
  have h0 (idx₁ idx₂ : Fin m → Fin n) :
      (splitIdxEquiv m n).symm (idx₁, idx₂) ⟨0, hm2⟩ = idx₁ ⟨0, hm⟩ :=
    splitIdxEquiv_symm_left idx₁ idx₂ ⟨0, hm⟩ hm2
  have hpair (idx₁ idx₂ : Fin m → Fin n) :
      (if (splitIdxEquiv m n).symm (idx₁, idx₂) ⟨0, hm2⟩ = j then
        B α (fun a : Fin m ↦ (splitIdxEquiv m n).symm (idx₁, idx₂) ⟨a.1, by omega⟩) *
          ∏ a ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
            x ((splitIdxEquiv m n).symm (idx₁, idx₂) ⟨a.1, by omega⟩) else 0) *
      (B α (fun b : Fin m ↦ (splitIdxEquiv m n).symm (idx₁, idx₂) ⟨m + b.1, by omega⟩) *
        ∏ b : Fin m, x ((splitIdxEquiv m n).symm (idx₁, idx₂) ⟨m + b.1, by omega⟩)) =
      (if idx₁ ⟨0, hm⟩ = j then
        B α idx₁ * ∏ a ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), x (idx₁ a) else 0) *
      (B α idx₂ * ∏ b : Fin m, x (idx₂ b)) := by
    simp only [h0, splitIdxEquiv_symm_left, splitIdxEquiv_symm_right]
  simp_rw [hpair, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Partial-symmetry contraction identity for `B.symmSquare`: when `0 < m` and `B.IsCovSymmetric`,
`(B.symmSquare).vecContract x = (B.contractMat x)ᵀ *ᵥ B.contractVec x`. -/
theorem vecContract_symmSquare {d m n : ℕ} (hm : 0 < m) {B : Tensor1M d m n ℝ}
    (hB : B.IsCovSymmetric) (x : Fin n → ℝ) :
    (B.symmSquare).vecContract x = (B.contractMat x)ᵀ *ᵥ B.contractVec x := by
  have h1 : HasFDerivAt (B.symmSquare).homogForm ((B.symmSquare).homogFormFDeriv x) x :=
    (B.isSymmetric_symmSquare).hasFDerivAt_homogForm (by omega) x
  have hform : (B.symmSquare).homogForm = fun y ↦ ∑ α : Fin d, (B α).homogForm y ^ 2 := by
    funext y; rw [homogForm_symmSquare, dotProduct]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [contractVec_apply, sq]
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ)
    fun α (_ : α ∈ Finset.univ) ↦
      (((isCovSymmetric_iff B).mp hB α).hasFDerivAt_homogForm hm x).pow 2
  rw [← hform] at h2
  have heq := HasFDerivAt.unique h1 h2
  funext j
  have hv := DFunLike.congr_fun heq (Pi.single j (1 : ℝ))
  simp only [CubicTensor.homogFormFDeriv_apply, dotProduct_single, mul_one,
    FunLike.coe_sum, Finset.sum_apply, smul_apply, nsmul_eq_mul, smul_eq_mul] at hv
  rw [Matrix.mulVec, dotProduct]
  have hm2 : ((2 * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine mul_left_cancel₀ hm2 ?_
  calc ((2 * m : ℕ) : ℝ) * (B.symmSquare).vecContract x j
      = ∑ α : Fin d, 2 * (B α).homogForm x ^ (2 - 1) * ((m : ℝ) * (B α).vecContract x j) := hv
    _ = ((2 * m : ℕ) : ℝ) * ∑ α : Fin d, (B.contractMat x)ᵀ j α * B.contractVec x α := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp only [Matrix.transpose_apply, contractMat_apply, contractVec_apply,
          Nat.cast_mul, Nat.cast_ofNat]
        ring

/-- When `0 < m` and `B.IsCovSymmetric`, symmetrizing `B.square` leaves `vecContract` invariant:
`(B.symmSquare).vecContract x = (B.square).vecContract x`. -/
theorem vecContract_symmSquare_eq_square {d m n : ℕ} (hm : 0 < m) {B : Tensor1M d m n ℝ}
    (hB : B.IsCovSymmetric) (x : Fin n → ℝ) :
    (B.symmSquare).vecContract x = (B.square).vecContract x :=
  (vecContract_symmSquare hm hB x).trans (vecContract_square hm B x).symm

end PartialSymmetry

end Tensor1M

/-! ### Section 5: Variational `2`-norm characterization and unitary invariance -/

namespace Tensor1M

section VariationalAndUnitary

variable {d m n : ℕ}

/-- Variational Z-eigenvalue characterization of the squared Euclidean `2`-norm:
`B.l2Norm ^ 2 = (B.symmSquare).maxZEigenvalue` when `0 < m` and `0 < n`. -/
theorem l2Norm_sq_eq_maxZEigenvalue (hm : 0 < m) (hn : 0 < n) (B : Tensor1M d m n ℝ) :
    B.l2Norm ^ 2 = (B.symmSquare).maxZEigenvalue := by
  have hk : 1 ≤ 2 * m := by omega
  have hsymm : (B.symmSquare).IsSymmetric := B.isSymmetric_symmSquare
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx1, hxnorm⟩ := exists_dot_eq_one_l2Norm hm hn B
    rw [← hxnorm, ← homogForm_symmSquare_eq_norm_sq]
    exact CubicTensor.homogForm_le_maxZEigenvalue_of_mem_l2UnitSphere_pos hk hn hsymm
      ((CubicTensor.mem_l2UnitSphere_iff).mpr hx1)
  · rw [CubicTensor.maxZEigenvalue_eq_sSup_l2UnitSphere_pos hk hn hsymm]
    refine csSup_le ((CubicTensor.nonempty_l2UnitSphere hn).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [homogForm_symmSquare_eq_norm_sq]
    have hx_norm : ‖e2 n x‖ ≤ 1 :=
      (norm_e2_eq_one_iff n x).mpr ((CubicTensor.mem_l2UnitSphere_iff).mp hx) |>.le
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_contractVec_le_l2Norm_of_norm_le_one B hx_norm) 2

/-- Variational Z-eigenvalue characterization of `B.l2Norm`:
`B.l2Norm = Real.sqrt (B.symmSquare).maxZEigenvalue` when `0 < m` and `0 < n`. -/
theorem l2Norm_eq_sqrt_maxZEigenvalue (hm : 0 < m) (hn : 0 < n) (B : Tensor1M d m n ℝ) :
    B.l2Norm = Real.sqrt (B.symmSquare).maxZEigenvalue := by
  rw [← l2Norm_sq_eq_maxZEigenvalue hm hn B, Real.sqrt_sq (l2Norm_nonneg B)]

/-- For any Z-eigenpair `(lam, x)` of `B.symmSquare` with `0 < m` and `B.IsCovSymmetric`,
`lam = ‖e2 d (B.contractVec x)‖ ^ 2` and `lam = ‖e2 n ((B.symmSquare).vecContract x)‖`. -/
theorem isZEigenpair_symmSquare_norm_eq (hm : 0 < m) {B : Tensor1M d m n ℝ}
    (hB : B.IsCovSymmetric) {lam : ℝ} {x : Fin n → ℝ}
    (h : (B.symmSquare).IsZEigenpair lam x) :
    lam = ‖e2 d (B.contractVec x)‖ ^ 2 ∧ lam = ‖e2 n ((B.symmSquare).vecContract x)‖ := by
  have hlam : lam = ‖e2 d (B.contractVec x)‖ ^ 2 := by
    calc lam = lam * (x ⬝ᵥ x) := by rw [h.dotProduct_eq_one, mul_one]
      _ = x ⬝ᵥ (lam • x) := by rw [dotProduct_smul, smul_eq_mul]
      _ = x ⬝ᵥ (B.symmSquare).vecContract x := by rw [h.vecContract_eq]
      _ = x ⬝ᵥ ((B.contractMat x)ᵀ *ᵥ B.contractVec x) := by
          rw [vecContract_symmSquare hm hB x]
      _ = (B.contractMat x *ᵥ x) ⬝ᵥ B.contractVec x := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = B.contractVec x ⬝ᵥ B.contractVec x := by rw [contractMat_mulVec hm B x]
      _ = ‖e2 d (B.contractVec x)‖ ^ 2 := (norm_e2_sq d (B.contractVec x)).symm
  refine ⟨hlam, ?_⟩
  have hlam_nn : 0 ≤ lam := hlam ▸ sq_nonneg _
  have hx_norm : ‖e2 n x‖ = 1 := (norm_e2_eq_one_iff n x).mpr h.dotProduct_eq_one
  rw [h.vecContract_eq, map_smul, norm_smul, Real.norm_of_nonneg hlam_nn, hx_norm, mul_one]

/-- Any unit vector `x` attaining `(B.symmSquare).maxZEigenvalue` as a Z-eigenpair satisfies
`B.l2Norm = ‖e2 d (B.contractVec x)‖`. -/
theorem l2Norm_eq_norm_contractVec_of_maxZEigenpair (hm : 0 < m) (B : Tensor1M d m n ℝ)
    {x : Fin n → ℝ} (hx : x ∈ CubicTensor.l2UnitSphere n)
    (heig : (B.symmSquare).IsZEigenpair (B.symmSquare).maxZEigenvalue x) :
    B.l2Norm = ‖e2 d (B.contractVec x)‖ := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; simp [CubicTensor.mem_l2UnitSphere_iff] at hx
  have hsq : B.l2Norm ^ 2 = ‖e2 d (B.contractVec x)‖ ^ 2 := by
    rw [l2Norm_sq_eq_maxZEigenvalue hm hn B, ← heig.homogForm_eq (by omega : 0 < 2 * m),
      homogForm_symmSquare_eq_norm_sq]
  exact (sq_eq_sq₀ (l2Norm_nonneg B) (norm_nonneg _)).mp hsq

private lemma dotProduct_mulVec_unitary {k : ℕ} (U : Matrix.unitaryGroup (Fin k) ℝ)
    (y : Fin k → ℝ) : (U.1 *ᵥ y) ⬝ᵥ (U.1 *ᵥ y) = y ⬝ᵥ y := by
  have hu : U.1ᵀ * U.1 = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp U.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  calc (U.1 *ᵥ y) ⬝ᵥ (U.1 *ᵥ y)
      = (U.1ᵀ *ᵥ (U.1 *ᵥ y)) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = ((U.1ᵀ * U.1) *ᵥ y) ⬝ᵥ y := by rw [Matrix.mulVec_mulVec]
    _ = y ⬝ᵥ y := by rw [hu, Matrix.one_mulVec]

private lemma dotProduct_transpose_mulVec_unitary {k : ℕ} (V : Matrix.unitaryGroup (Fin k) ℝ)
    (x : Fin k → ℝ) : (V.1ᵀ *ᵥ x) ⬝ᵥ (V.1ᵀ *ᵥ x) = x ⬝ᵥ x := by
  have hv : V.1 * V.1ᵀ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp V.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  calc (V.1ᵀ *ᵥ x) ⬝ᵥ (V.1ᵀ *ᵥ x)
      = (V.1 *ᵥ (V.1ᵀ *ᵥ x)) ⬝ᵥ x := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    _ = ((V.1 * V.1ᵀ) *ᵥ x) ⬝ᵥ x := by rw [Matrix.mulVec_mulVec]
    _ = x ⬝ᵥ x := by rw [hv, Matrix.one_mulVec]

/-- Left (contravariant) orthogonal/unitary invariance of `Tensor1M.l2Norm`. -/
theorem l2Norm_postMulMatrix_unitary (B : Tensor1M d m n ℝ)
    (U : Matrix.unitaryGroup (Fin d) ℝ) : (B.postMulMatrix U.1).l2Norm = B.l2Norm := by
  rw [l2Norm_eq_sSup, l2Norm_eq_sSup]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, contractVec_postMulMatrix]
  have hnorm (y : Fin d → ℝ) : ‖e2 d (U.1 *ᵥ y)‖ = ‖e2 d y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_e2_sq, norm_e2_sq, dotProduct_mulVec_unitary]
  simp_rw [hnorm]

/-- Right (covariant) orthogonal/unitary invariance of `Tensor1M.l2Norm`. -/
theorem l2Norm_allModeCovProd_unitary (B : Tensor1M d m n ℝ)
    (V : Matrix.unitaryGroup (Fin n) ℝ) : (B.allModeCovProd V.1).l2Norm = B.l2Norm := by
  have hv2 : V.1ᵀ * V.1 = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp V.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hnorm (x : Fin n → ℝ) : ‖e2 n (V.1ᵀ *ᵥ x)‖ = ‖e2 n x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_e2_sq, norm_e2_sq, dotProduct_transpose_mulVec_unitary]
  rw [l2Norm_eq_sSup, l2Norm_eq_sSup]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, contractVec_allModeCovProd]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨V.1ᵀ *ᵥ x, by rwa [hnorm], rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨V.1 *ᵥ z, ?_, ?_⟩
    · rw [← hnorm (V.1 *ᵥ z), Matrix.mulVec_mulVec, hv2, Matrix.one_mulVec]; exact hz
    · rw [Matrix.mulVec_mulVec, hv2, Matrix.one_mulVec]

/-- Simultaneous contravariant and covariant orthogonal/unitary invariance of `Tensor1M.l2Norm`. -/
theorem l2Norm_unitary_invariant (B : Tensor1M d m n ℝ)
    (U : Matrix.unitaryGroup (Fin d) ℝ) (V : Matrix.unitaryGroup (Fin n) ℝ) :
    ((B.postMulMatrix U.1).allModeCovProd V.1).l2Norm = B.l2Norm := by
  rw [l2Norm_allModeCovProd_unitary, l2Norm_postMulMatrix_unitary]

end VariationalAndUnitary

end Tensor1M

end PaperLib.TensorNorm

/-! ### Section 6: Symmetric higher-order power iteration and monotone ascent -/

namespace PaperLib.CubicTensor

section PowerIteration

/-- One step of unshifted symmetric higher-order power iteration on `Fin n → ℝ`, normalizing
`A.vecContract x` onto the Euclidean unit sphere when nonzero and fixing `x` otherwise. -/
noncomputable def powerIterStep {k n : ℕ} (A : _root_.CubicTensor k n ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  if A.vecContract x = 0 then x
  else (‖Tensor1M.e2 n (A.vecContract x)‖)⁻¹ • A.vecContract x

/-- Definitional formula for `PaperLib.CubicTensor.powerIterStep`. -/
theorem powerIterStep_def {k n : ℕ} (A : _root_.CubicTensor k n ℝ) (x : Fin n → ℝ) :
    powerIterStep A x = if A.vecContract x = 0 then x
      else (‖Tensor1M.e2 n (A.vecContract x)‖)⁻¹ • A.vecContract x := by rfl

/-- When `A.vecContract x = 0`, `powerIterStep` fixes `x`. -/
theorem powerIterStep_of_vecContract_eq_zero {k n : ℕ} {A : _root_.CubicTensor k n ℝ}
    {x : Fin n → ℝ} (h : A.vecContract x = 0) : powerIterStep A x = x := by
  rw [powerIterStep_def, ite_eq_left_iff]; exact fun hn ↦ absurd h hn

/-- When `A.vecContract x ≠ 0`, `powerIterStep` normalizes `A.vecContract x`. -/
theorem powerIterStep_of_vecContract_ne_zero {k n : ℕ} {A : _root_.CubicTensor k n ℝ}
    {x : Fin n → ℝ} (h : A.vecContract x ≠ 0) :
    powerIterStep A x = (‖Tensor1M.e2 n (A.vecContract x)‖)⁻¹ • A.vecContract x := by
  rw [powerIterStep_def, ite_eq_right_iff]; exact fun h0 ↦ absurd h0 h

/-- `powerIterStep` preserves membership in `l2UnitSphere n`. -/
theorem powerIterStep_mem_l2UnitSphere {k n : ℕ} (A : _root_.CubicTensor k n ℝ)
    {x : Fin n → ℝ} (hx : x ∈ _root_.CubicTensor.l2UnitSphere n) :
    powerIterStep A x ∈ _root_.CubicTensor.l2UnitSphere n := by
  by_cases h : A.vecContract x = 0
  · rw [powerIterStep_of_vecContract_eq_zero h]; exact hx
  · rw [powerIterStep_of_vecContract_ne_zero h, _root_.CubicTensor.mem_l2UnitSphere_iff,
      ← Tensor1M.norm_e2_sq, map_smul, norm_smul, norm_inv, norm_norm]
    have hne : ‖Tensor1M.e2 n (A.vecContract x)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr fun h0 ↦ h ((Tensor1M.e2 n).injective (by simpa using h0))
    rw [inv_mul_cancel₀ hne, one_pow]

/-- Sequence of iterates generated by `PaperLib.CubicTensor.powerIterStep` starting from `x₀`. -/
noncomputable def powerIterSeq {k n : ℕ} (A : _root_.CubicTensor k n ℝ) (x₀ : Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => powerIterStep A (powerIterSeq A x₀ t)

/-- Base case `t = 0` of `PaperLib.CubicTensor.powerIterSeq`. -/
@[simp] theorem powerIterSeq_zero {k n : ℕ} (A : _root_.CubicTensor k n ℝ) (x₀ : Fin n → ℝ) :
    powerIterSeq A x₀ 0 = x₀ := by rfl

/-- Recurrence step `t + 1` of `PaperLib.CubicTensor.powerIterSeq`. -/
@[simp] theorem powerIterSeq_succ {k n : ℕ} (A : _root_.CubicTensor k n ℝ) (x₀ : Fin n → ℝ)
    (t : ℕ) : powerIterSeq A x₀ (t + 1) = powerIterStep A (powerIterSeq A x₀ t) := by rfl

/-- Every iterate of `powerIterSeq` starting on `l2UnitSphere n` remains on `l2UnitSphere n`. -/
theorem powerIterSeq_mem_l2UnitSphere {k n : ℕ} (A : _root_.CubicTensor k n ℝ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ _root_.CubicTensor.l2UnitSphere n) (t : ℕ) :
    powerIterSeq A x₀ t ∈ _root_.CubicTensor.l2UnitSphere n := by
  induction t with
  | zero => exact hx₀
  | succ t ih => rw [powerIterSeq_succ]; exact powerIterStep_mem_l2UnitSphere A ih

/-- **Monotone ascent of symmetric higher-order power iteration**: for symmetric `A` of order
`k ≥ 2` whose homogeneous form is convex on the closed Euclidean unit ball `{y | y ⬝ᵥ y ≤ 1}`,
every step from `x ∈ l2UnitSphere n` satisfies
`A.homogForm x ≤ A.homogForm (powerIterStep A x)`. -/
theorem homogForm_le_homogForm_powerIterStep {k n : ℕ} (hk : 2 ≤ k)
    {A : _root_.CubicTensor k n ℝ} (hA : A.IsSymmetric)
    (hconv : ConvexOn ℝ {y : Fin n → ℝ | y ⬝ᵥ y ≤ 1} A.homogForm)
    {x : Fin n → ℝ} (hx : x ∈ _root_.CubicTensor.l2UnitSphere n) :
    A.homogForm x ≤ A.homogForm (powerIterStep A x) := by
  by_cases hg : A.vecContract x = 0
  · rw [powerIterStep_of_vecContract_eq_zero hg]
  · set y : Fin n → ℝ := powerIterStep A x
    have hy : y ∈ _root_.CubicTensor.l2UnitSphere n := powerIterStep_mem_l2UnitSphere A hx
    let S : Set (Fin n → ℝ) := {z : Fin n → ℝ | z ⬝ᵥ z ≤ 1}
    have hxS : x ∈ S := (_root_.CubicTensor.mem_l2UnitSphere_iff.mp hx).le
    have hyS : y ∈ S := (_root_.CubicTensor.mem_l2UnitSphere_iff.mp hy).le
    let γ : ℝ → (Fin n → ℝ) := fun t ↦ (1 - t) • x + t • y
    let φ : ℝ → ℝ := fun t ↦ A.homogForm (γ t)
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦
      hconv.1 hxS hyS (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hφ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ := by
      refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
      have hcomb : γ (a * t₁ + b * t₂) = a • γ t₁ + b • γ t₂ := by
        ext i
        simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -x i * hab
      simp only [φ, smul_eq_mul]
      rw [hcomb]
      exact hconv.2 (hγ_mem t₁ ht₁) (hγ_mem t₂ ht₂) ha hb hab
    have hγ_eq : γ = fun t : ℝ ↦ x + t • (y - x) := by
      ext t i; simp only [γ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hγ_deriv : HasDerivAt γ (y - x) 0 := by
      rw [hγ_eq]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hx_eq : γ 0 = x := by simp [γ]
    have hy_eq : γ 1 = y := by simp [γ]
    have hφ_deriv : HasDerivAt φ ((k : ℝ) * (A.vecContract x ⬝ᵥ (y - x))) 0 := by
      have hf := (hA.hasFDerivAt_homogForm (by omega : 1 ≤ k) (γ 0)).comp_hasDerivAt 0 hγ_deriv
      rw [hx_eq] at hf
      simpa [φ, Function.comp_def, _root_.CubicTensor.homogFormFDeriv_apply] using hf
    have hslope := hφ_conv.le_slope_of_hasDerivAt (by simp : (0 : ℝ) ∈ Set.Icc 0 1)
      (by simp : (1 : ℝ) ∈ Set.Icc 0 1) zero_lt_one hφ_deriv
    rw [slope_def_field, sub_zero, div_one] at hslope
    change (k : ℝ) * (A.vecContract x ⬝ᵥ (y - x)) ≤ A.homogForm (γ 1) - A.homogForm (γ 0)
      at hslope
    rw [hx_eq, hy_eq] at hslope
    set g : Fin n → ℝ := A.vecContract x
    have hgnorm : ‖Tensor1M.e2 n g‖ ≠ 0 :=
      norm_ne_zero_iff.mpr fun h0 ↦ hg ((Tensor1M.e2 n).injective (by simpa using h0))
    have hgy : g ⬝ᵥ y = ‖Tensor1M.e2 n g‖ := by
      rw [show y = (‖Tensor1M.e2 n g‖)⁻¹ • g from powerIterStep_of_vecContract_ne_zero hg,
        dotProduct_smul, smul_eq_mul, ← Tensor1M.norm_e2_sq n g, sq, ← mul_assoc,
        inv_mul_cancel₀ hgnorm, one_mul]
    have hgx : g ⬝ᵥ x ≤ ‖Tensor1M.e2 n g‖ := by
      rw [dotProduct_comm, ← Tensor1M.inner_e2 n x g]
      calc ⟪Tensor1M.e2 n x, Tensor1M.e2 n g⟫_ℝ
          ≤ ‖Tensor1M.e2 n x‖ * ‖Tensor1M.e2 n g‖ := real_inner_le_norm _ _
        _ = ‖Tensor1M.e2 n g‖ := by
            rw [(Tensor1M.norm_e2_eq_one_iff n x).mpr
              (_root_.CubicTensor.mem_l2UnitSphere_iff.mp hx), one_mul]
    have hdot_nn : 0 ≤ g ⬝ᵥ (y - x) := by
      rw [dotProduct_sub]; linarith
    have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith [mul_nonneg hk_nn hdot_nn]

/-- One-step monotonicity along `PaperLib.CubicTensor.powerIterSeq`. -/
theorem homogForm_powerIterSeq_succ_le {k n : ℕ} (hk : 2 ≤ k)
    {A : _root_.CubicTensor k n ℝ} (hA : A.IsSymmetric)
    (hconv : ConvexOn ℝ {y : Fin n → ℝ | y ⬝ᵥ y ≤ 1} A.homogForm)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ _root_.CubicTensor.l2UnitSphere n) (t : ℕ) :
    A.homogForm (powerIterSeq A x₀ t) ≤ A.homogForm (powerIterSeq A x₀ (t + 1)) := by
  rw [powerIterSeq_succ]
  exact homogForm_le_homogForm_powerIterStep hk hA hconv (powerIterSeq_mem_l2UnitSphere A hx₀ t)

/-- Monotone ascent of `A.homogForm` along `PaperLib.CubicTensor.powerIterSeq`: if `m ≤ N`, then
`A.homogForm (powerIterSeq A x₀ m) ≤ A.homogForm (powerIterSeq A x₀ N)`. -/
theorem homogForm_powerIterSeq_monotone {k n : ℕ} (hk : 2 ≤ k)
    {A : _root_.CubicTensor k n ℝ} (hA : A.IsSymmetric)
    (hconv : ConvexOn ℝ {y : Fin n → ℝ | y ⬝ᵥ y ≤ 1} A.homogForm)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ _root_.CubicTensor.l2UnitSphere n) {m N : ℕ} (hmN : m ≤ N) :
    A.homogForm (powerIterSeq A x₀ m) ≤ A.homogForm (powerIterSeq A x₀ N) := by
  induction hmN with
  | refl => exact le_rfl
  | @step N _ ih => exact ih.trans (homogForm_powerIterSeq_succ_le hk hA hconv hx₀ N)

end PowerIteration

end PaperLib.CubicTensor

namespace PaperLib.TensorNorm

namespace Tensor1M

/-- Monotone ascent of `‖e2 d (B.contractVec x)‖` under one power-iteration step of `B.symmSquare`
when `(B.symmSquare).homogForm` is convex on the closed Euclidean unit ball. -/
theorem norm_contractVec_le_powerIterStep {d m n : ℕ} (hm : 0 < m) (B : Tensor1M d m n ℝ)
    (hconv : ConvexOn ℝ {y : Fin n → ℝ | y ⬝ᵥ y ≤ 1} (B.symmSquare).homogForm)
    {x : Fin n → ℝ} (hx : x ∈ _root_.CubicTensor.l2UnitSphere n) :
    ‖e2 d (B.contractVec x)‖ ≤
      ‖e2 d (B.contractVec (PaperLib.CubicTensor.powerIterStep B.symmSquare x))‖ := by
  have hle := PaperLib.CubicTensor.homogForm_le_homogForm_powerIterStep (by omega)
    B.isSymmetric_symmSquare hconv hx
  rw [homogForm_symmSquare_eq_norm_sq, homogForm_symmSquare_eq_norm_sq] at hle
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

end Tensor1M

/-! ### Section 7: Concrete `Fin 2` non-vacuity and non-convex power-iteration witnesses -/

namespace Tensor1M

section Witnesses

private lemma sum_fin_two_pair' {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Fin 2) → α) :
    ∑ idx : Fin 2 → Fin 2, f idx = f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

/-- Explicit vector contraction formula for `Tensor1M.symmWitness`. -/
theorem symmWitness_contractVec (x : Fin 2 → ℝ) :
    symmWitness.contractVec x = ![x 0 ^ 2 + x 1 ^ 2, 2 * x 0 * x 1] := by
  funext i
  fin_cases i <;> simp only [contractVec_apply, symmWitness_apply]
  · dsimp
    rw [CubicTensor.identity_def, CubicTensor.homogForm_diagonal (by decide), Fin.sum_univ_two]
    simp
  · dsimp
    rw [CubicTensor.homogForm_def, sum_fin_two_pair']
    simp [Fin.prod_univ_two, CubicTensor.symmNonDiagWitness_apply]
    ring

/-- Explicit degree-4 homogeneous form of `symmWitness.symmSquare`. -/
theorem homogForm_symmSquare_symmWitness (x : Fin 2 → ℝ) :
    (symmWitness.symmSquare).homogForm x = (x 0 ^ 2 + x 1 ^ 2) ^ 2 + 4 * x 0 ^ 2 * x 1 ^ 2 := by
  rw [homogForm_symmSquare, symmWitness_contractVec, dotProduct, Fin.sum_univ_two]
  dsimp
  ring

/-- `(2, ![1 / √2, 1 / √2])` is a Z-eigenpair of `symmWitness.symmSquare`. -/
theorem isZEigenpair_symmSquare_symmWitness :
    (symmWitness.symmSquare).IsZEigenpair 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2] := by
  set u : Fin 2 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  have hdot : u ⬝ᵥ u = 1 := by
    rw [dotProduct, Fin.sum_univ_two]
    dsimp [u]
    field_simp [hne]; linarith [hsq]
  refine ⟨hdot, ?_⟩
  rw [vecContract_symmSquare (show 0 < 2 by decide) isCovSymmetric_symmWitness u]
  have hcv : symmWitness.contractVec u = ![1, 1] := by
    rw [symmWitness_contractVec]
    funext i; fin_cases i <;> dsimp [u]
    · field_simp [hne]; linarith [hsq]
    · field_simp [hne]; exact hsq.symm
  have hcm0 : symmWitness.contractMat u 0 = u := by
    rw [contractMat_two_row]
    funext j; fin_cases j <;> simp [u, sliceMatrix_apply, Matrix.mulVec, dotProduct]
  have hcm1 : symmWitness.contractMat u 1 = u := by
    rw [contractMat_two_row]
    funext j; fin_cases j <;>
      simp [u, sliceMatrix_apply, Matrix.mulVec, dotProduct, CubicTensor.symmNonDiagWitness_apply]
  funext j
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, hcm0, hcm1, hcv, Pi.smul_apply, smul_eq_mul]
  dsimp
  ring

/-- Maximum Z-eigenvalue of `symmWitness.symmSquare` is `2`. -/
theorem maxZEigenvalue_symmSquare_symmWitness :
    (symmWitness.symmSquare).maxZEigenvalue = 2 := by
  refine le_antisymm ?_ ?_
  · rw [CubicTensor.maxZEigenvalue_eq_sSup_l2UnitSphere_pos (by decide) (by decide)
      symmWitness.isSymmetric_symmSquare]
    refine csSup_le ((CubicTensor.nonempty_l2UnitSphere (by decide)).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [homogForm_symmSquare_symmWitness]
    have hdot : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_two, sq] using (CubicTensor.mem_l2UnitSphere_iff).mp hx
    nlinarith [sq_nonneg (x 0 ^ 2 - x 1 ^ 2)]
  · exact CubicTensor.le_maxZEigenvalue_of_isZEigenvalue (show 0 < 4 by decide)
      ⟨_, isZEigenpair_symmSquare_symmWitness⟩

/-- Exact induced Euclidean `2`-norm of `Tensor1M.symmWitness`: `symmWitness.l2Norm = √2`. -/
theorem l2Norm_symmWitness : symmWitness.l2Norm = Real.sqrt 2 := by
  rw [l2Norm_eq_sqrt_maxZEigenvalue (by decide) (by decide) symmWitness,
    maxZEigenvalue_symmSquare_symmWitness]

/-- `(symmWitness.symmSquare).homogForm` is convex on the closed Euclidean unit ball in `ℝ²`
(indeed on all of `ℝ²`), witnessing non-vacuity of
`CubicTensor.homogForm_le_homogForm_powerIterStep`. -/
theorem convexOn_homogForm_symmSquare_symmWitness :
    ConvexOn ℝ {y : Fin 2 → ℝ | y ⬝ᵥ y ≤ 1} (symmWitness.symmSquare).homogForm := by
  have hpow : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 4) :=
    (show Even 4 by decide).convexOn_pow
  have h1 : ConvexOn ℝ Set.univ (fun y : Fin 2 → ℝ ↦ (y 0 + y 1) ^ 4) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hlin : (a • x + b • y) 0 + (a • x + b • y) 1 = a * (x 0 + x 1) + b * (y 0 + y 1) := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simpa only [smul_eq_mul, ← hlin] using
      hpow.2 (Set.mem_univ (x 0 + x 1)) (Set.mem_univ (y 0 + y 1)) ha hb hab
  have h2 : ConvexOn ℝ Set.univ (fun y : Fin 2 → ℝ ↦ (y 0 - y 1) ^ 4) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hlin : (a • x + b • y) 0 - (a • x + b • y) 1 = a * (x 0 - x 1) + b * (y 0 - y 1) := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simpa only [smul_eq_mul, ← hlin] using
      hpow.2 (Set.mem_univ (x 0 - x 1)) (Set.mem_univ (y 0 - y 1)) ha hb hab
  have hsum : ConvexOn ℝ Set.univ
      (fun y : Fin 2 → ℝ ↦ (1 / 2 : ℝ) • ((y 0 + y 1) ^ 4 + (y 0 - y 1) ^ 4)) :=
    (h1.add h2).smul (by norm_num)
  have hconv_ball : Convex ℝ {y : Fin 2 → ℝ | y ⬝ᵥ y ≤ 1} := by
    have hpre : {y : Fin 2 → ℝ | y ⬝ᵥ y ≤ 1} = (e2 2).toLinearMap ⁻¹' Metric.closedBall 0 1 := by
      ext y; simp [Metric.mem_closedBall, dist_zero_right, norm_e2_le_one_iff]
    rw [hpre]
    exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).linear_preimage (e2 2).toLinearMap
  have hsub := hsum.subset (Set.subset_univ _) hconv_ball
  refine hsub.congr fun y _ ↦ ?_
  rw [homogForm_symmSquare_symmWitness]
  simp only [smul_eq_mul]
  ring

/-- Positive non-vacuity witness for a covariantly symmetric `(1, 2)`-tensor on `Fin 2` with
strictly positive `l2Norm`. -/
theorem exists_l2Norm_pos_two :
    ∃ B : Tensor1M 2 2 2 ℝ, B.IsCovSymmetric ∧ 0 < B.l2Norm :=
  ⟨symmWitness, isCovSymmetric_symmWitness, by rw [l2Norm_symmWitness]; positivity⟩

/-- Covariantly symmetric `(1, 2)`-tensor `B : Tensor1M 1 2 2 ℝ` with single slice
`B⁰ = [[0, 1], [1, 0]]`, whose symmetrized square has non-convex homogeneous form `4 x₀² x₁²`
and exhibits a period-2 cycle under unshifted higher-order power iteration. -/
def offDiagTensor : Tensor1M 1 2 2 ℝ := fun _ ↦ CubicTensor.symmNonDiagWitness

/-- Definitional formula for `Tensor1M.offDiagTensor`. -/
theorem offDiagTensor_def :
    offDiagTensor = fun (_ : Fin 1) ↦ CubicTensor.symmNonDiagWitness := by rfl

/-- Slice evaluation of `Tensor1M.offDiagTensor`. -/
@[simp, grind =] theorem offDiagTensor_apply (i : Fin 1) :
    offDiagTensor i = CubicTensor.symmNonDiagWitness := by rfl

/-- `offDiagTensor` is covariantly symmetric. -/
theorem isCovSymmetric_offDiagTensor : offDiagTensor.IsCovSymmetric := by
  rw [isCovSymmetric_iff]; intro _; exact CubicTensor.isSymmetric_symmNonDiagWitness

/-- Vector contraction of `offDiagTensor`: `offDiagTensor.contractVec x = ![2 * x 0 * x 1]`. -/
theorem offDiagTensor_contractVec (x : Fin 2 → ℝ) :
    offDiagTensor.contractVec x = ![2 * x 0 * x 1] := by
  funext i; fin_cases i
  rw [contractVec_apply, offDiagTensor_apply, CubicTensor.homogForm_def, sum_fin_two_pair']
  simp [Fin.prod_univ_two, CubicTensor.symmNonDiagWitness_apply]
  ring

/-- Homogeneous form of `offDiagTensor.symmSquare` is `4 * x 0 ^ 2 * x 1 ^ 2`. -/
theorem homogForm_symmSquare_offDiagTensor (x : Fin 2 → ℝ) :
    (offDiagTensor.symmSquare).homogForm x = 4 * x 0 ^ 2 * x 1 ^ 2 := by
  rw [homogForm_symmSquare, offDiagTensor_contractVec, dotProduct, Fin.sum_univ_one]
  dsimp
  ring

/-- `(offDiagTensor.symmSquare).homogForm` is NOT convex on the closed Euclidean unit ball
`{y : Fin 2 → ℝ | y ⬝ᵥ y ≤ 1}` (witnessed at `u = ![1, 0]` and `v = ![0, 1]`). -/
theorem not_convexOn_homogForm_symmSquare_offDiagTensor :
    ¬ ConvexOn ℝ {y : Fin 2 → ℝ | y ⬝ᵥ y ≤ 1} (offDiagTensor.symmSquare).homogForm := by
  intro hconv
  let u : Fin 2 → ℝ := ![1, 0]
  let v : Fin 2 → ℝ := ![0, 1]
  have hu : u ∈ {y : Fin 2 → ℝ | y ⬝ᵥ y ≤ 1} := by
    simp [u, dotProduct, Fin.sum_univ_two]
  have hv : v ∈ {y : Fin 2 → ℝ | y ⬝ᵥ y ≤ 1} := by
    simp [v, dotProduct, Fin.sum_univ_two]
  have hineq := hconv.2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = ![1 / 2, 1 / 2] := by
    funext i; fin_cases i <;> simp [u, v]
  rw [hmid, homogForm_symmSquare_offDiagTensor, homogForm_symmSquare_offDiagTensor,
    homogForm_symmSquare_offDiagTensor] at hineq
  norm_num [u, v] at hineq

/-- First point `![1 / √5, 2 / √5]` of the period-2 power-iteration cycle for
`offDiagTensor.symmSquare`. -/
noncomputable def offDiagCycle₀ : Fin 2 → ℝ := ![1 / Real.sqrt 5, 2 / Real.sqrt 5]

/-- Second point `![2 / √5, 1 / √5]` of the period-2 power-iteration cycle for
`offDiagTensor.symmSquare`. -/
noncomputable def offDiagCycle₁ : Fin 2 → ℝ := ![2 / Real.sqrt 5, 1 / Real.sqrt 5]

/-- `offDiagCycle₀` lies on `l2UnitSphere 2`. -/
theorem offDiagCycle₀_mem_l2UnitSphere : offDiagCycle₀ ∈ CubicTensor.l2UnitSphere 2 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 5 ≠ 0 := by positivity
  rw [CubicTensor.mem_l2UnitSphere_iff, dotProduct, Fin.sum_univ_two]
  dsimp [offDiagCycle₀]
  field_simp [hne]; linarith [hsq]

/-- The two points of the period-2 cycle are distinct. -/
theorem offDiagCycle₁_ne_offDiagCycle₀ : offDiagCycle₁ ≠ offDiagCycle₀ := by
  intro h
  have h0 := congrFun h 0
  dsimp [offDiagCycle₁, offDiagCycle₀] at h0
  have hne : Real.sqrt 5 ≠ 0 := by positivity
  field_simp [hne] at h0
  norm_num at h0

private lemma vecContract_symmSquare_offDiagTensor (x : Fin 2 → ℝ) :
    (offDiagTensor.symmSquare).vecContract x = ![2 * x 0 * x 1 ^ 2, 2 * x 0 ^ 2 * x 1] := by
  rw [vecContract_symmSquare (show 0 < 2 by decide) isCovSymmetric_offDiagTensor x,
    offDiagTensor_contractVec]
  have hrow0 : offDiagTensor.contractMat x 0 = ![x 1, x 0] := by
    rw [contractMat_two_row]
    funext j; fin_cases j <;>
      simp [offDiagTensor_apply, sliceMatrix_apply, Matrix.mulVec, dotProduct,
        CubicTensor.symmNonDiagWitness_apply]
  funext j; fin_cases j <;>
    (rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]; simp only [Matrix.transpose_apply, hrow0];
      dsimp; ring)

/-- One power-iteration step of `offDiagTensor.symmSquare` maps `offDiagCycle₀` to
`offDiagCycle₁`. -/
theorem powerIterStep_symmSquare_offDiagCycle₀ :
    PaperLib.CubicTensor.powerIterStep offDiagTensor.symmSquare offDiagCycle₀ = offDiagCycle₁ := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 5 ≠ 0 := by positivity
  have hvc : (offDiagTensor.symmSquare).vecContract offDiagCycle₀ =
      ![8 / (5 * Real.sqrt 5), 4 / (5 * Real.sqrt 5)] := by
    rw [vecContract_symmSquare_offDiagTensor]
    funext j; fin_cases j <;> (dsimp [offDiagCycle₀]; field_simp [hne]; linarith [hsq])
  have hvc_ne : (offDiagTensor.symmSquare).vecContract offDiagCycle₀ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (1 : Fin 2)
    rw [hvc] at h1
    dsimp at h1
    have hpos : (0 : ℝ) < 4 / (5 * Real.sqrt 5) := by positivity
    linarith
  have hnorm : ‖e2 2 ((offDiagTensor.symmSquare).vecContract offDiagCycle₀)‖ = 4 / 5 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [norm_e2_sq, hvc, dotProduct, Fin.sum_univ_two]
    dsimp
    field_simp [hne]
    nlinarith [hsq]
  rw [PaperLib.CubicTensor.powerIterStep_of_vecContract_ne_zero hvc_ne, hnorm, hvc]
  funext j; fin_cases j <;> dsimp [offDiagCycle₁]
  · field_simp [hne]; ring
  · field_simp [hne]

/-- One power-iteration step of `offDiagTensor.symmSquare` maps `offDiagCycle₁` back to
`offDiagCycle₀`. -/
theorem powerIterStep_symmSquare_offDiagCycle₁ :
    PaperLib.CubicTensor.powerIterStep offDiagTensor.symmSquare offDiagCycle₁ = offDiagCycle₀ := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 5 ≠ 0 := by positivity
  have hvc : (offDiagTensor.symmSquare).vecContract offDiagCycle₁ =
      ![4 / (5 * Real.sqrt 5), 8 / (5 * Real.sqrt 5)] := by
    rw [vecContract_symmSquare_offDiagTensor]
    funext j; fin_cases j <;> (dsimp [offDiagCycle₁]; field_simp [hne]; linarith [hsq])
  have hvc_ne : (offDiagTensor.symmSquare).vecContract offDiagCycle₁ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (0 : Fin 2)
    rw [hvc] at h1
    dsimp at h1
    have hpos : (0 : ℝ) < 4 / (5 * Real.sqrt 5) := by positivity
    linarith
  have hnorm : ‖e2 2 ((offDiagTensor.symmSquare).vecContract offDiagCycle₁)‖ = 4 / 5 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [norm_e2_sq, hvc, dotProduct, Fin.sum_univ_two]
    dsimp
    field_simp [hne]
    nlinarith [hsq]
  rw [PaperLib.CubicTensor.powerIterStep_of_vecContract_ne_zero hvc_ne, hnorm, hvc]
  funext j; fin_cases j <;> dsimp [offDiagCycle₀]
  · field_simp [hne]
  · field_simp [hne]; ring

/-- Even iterates of `offDiagTensor.symmSquare` starting at `offDiagCycle₀` equal
`offDiagCycle₀`. -/
theorem powerIterSeq_symmSquare_offDiagCycle₀_even (t : ℕ) :
    PaperLib.CubicTensor.powerIterSeq offDiagTensor.symmSquare offDiagCycle₀ (2 * t) =
      offDiagCycle₀ := by
  induction t with
  | zero => exact PaperLib.CubicTensor.powerIterSeq_zero _ _
  | succ t ih =>
    rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, PaperLib.CubicTensor.powerIterSeq_succ,
      PaperLib.CubicTensor.powerIterSeq_succ, ih, powerIterStep_symmSquare_offDiagCycle₀,
      powerIterStep_symmSquare_offDiagCycle₁]

/-- Odd iterates of `offDiagTensor.symmSquare` starting at `offDiagCycle₀` equal
`offDiagCycle₁`. -/
theorem powerIterSeq_symmSquare_offDiagCycle₀_odd (t : ℕ) :
    PaperLib.CubicTensor.powerIterSeq offDiagTensor.symmSquare offDiagCycle₀ (2 * t + 1) =
      offDiagCycle₁ := by
  rw [PaperLib.CubicTensor.powerIterSeq_succ, powerIterSeq_symmSquare_offDiagCycle₀_even,
    powerIterStep_symmSquare_offDiagCycle₀]

/-- Non-symmetric `(1, 2)`-tensor `B : Tensor1M 1 2 2 ℝ` with single slice
`CubicTensor.nonSymmWitness = [[0, 1], [0, 0]]`, witnessing sharpness of `IsCovSymmetric` in
`Tensor1M.vecContract_symmSquare_eq_square`. -/
def nonSymmSquareWitness : Tensor1M 1 2 2 ℝ := fun _ ↦ CubicTensor.nonSymmWitness

/-- Definitional formula for `Tensor1M.nonSymmSquareWitness`. -/
theorem nonSymmSquareWitness_def :
    nonSymmSquareWitness = fun (_ : Fin 1) ↦ CubicTensor.nonSymmWitness := by rfl

/-- Slice evaluation of `Tensor1M.nonSymmSquareWitness`. -/
@[simp, grind =] theorem nonSymmSquareWitness_apply (i : Fin 1) :
    nonSymmSquareWitness i = CubicTensor.nonSymmWitness := by rfl

/-- `nonSymmSquareWitness` is not covariantly symmetric. -/
theorem not_isCovSymmetric_nonSymmSquareWitness : ¬ nonSymmSquareWitness.IsCovSymmetric := by
  intro h; rw [isCovSymmetric_iff] at h; exact CubicTensor.not_isSymmetric_nonSymmWitness (h 0)

/-- Sharpness witness for `Tensor1M.vecContract_symmSquare_eq_square`: without `IsCovSymmetric`,
`(nonSymmSquareWitness.symmSquare).vecContract ![1, 1] ≠
(nonSymmSquareWitness.square).vecContract ![1, 1]`. -/
theorem vecContract_symmSquare_ne_square_nonSymmSquareWitness :
    (nonSymmSquareWitness.symmSquare).vecContract ![1, 1] ≠
      (nonSymmSquareWitness.square).vecContract ![1, 1] := by
  have hsq : (nonSymmSquareWitness.square).vecContract ![1, 1] = ![1, 0] := by
    rw [vecContract_square (show 0 < 2 by decide) nonSymmSquareWitness ![1, 1]]
    have hcv : nonSymmSquareWitness.contractVec ![1, 1] = ![1] := by
      funext i; fin_cases i
      rw [contractVec_apply, nonSymmSquareWitness_apply, CubicTensor.homogForm_def,
        sum_fin_two_pair']
      simp [Fin.prod_univ_two, CubicTensor.nonSymmWitness_apply]
    have hcm : nonSymmSquareWitness.contractMat ![1, 1] 0 = ![1, 0] := by
      rw [contractMat_two_row]
      funext j; fin_cases j <;>
        simp [nonSymmSquareWitness_apply, sliceMatrix_apply, Matrix.mulVec, dotProduct,
          CubicTensor.nonSymmWitness_apply]
    funext j; fin_cases j <;>
      (rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one];
        simp only [Matrix.transpose_apply, hcv, hcm]; dsimp; ring)
  have hform : (nonSymmSquareWitness.symmSquare).homogForm =
      fun y : Fin 2 → ℝ ↦ y 0 ^ 2 * y 1 ^ 2 := by
    funext y
    rw [homogForm_symmSquare, dotProduct, Fin.sum_univ_one]
    simp only [contractVec_apply, nonSymmSquareWitness_apply]
    rw [CubicTensor.homogForm_def, sum_fin_two_pair']
    simp [Fin.prod_univ_two, CubicTensor.nonSymmWitness_apply]
    ring
  have h1 : HasFDerivAt (nonSymmSquareWitness.symmSquare).homogForm
      ((nonSymmSquareWitness.symmSquare).homogFormFDeriv ![1, 1]) ![1, 1] :=
    (nonSymmSquareWitness.isSymmetric_symmSquare).hasFDerivAt_homogForm (by decide) ![1, 1]
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hp₀ : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0) p₀ ![1, 1] := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1) p₁ ![1, 1] := p₁.hasFDerivAt
  have h2 := (hp₀.pow 2).mul (hp₁.pow 2)
  change HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2 * y 1 ^ 2) _ ![1, 1] at h2
  rw [← hform] at h2
  have heq := HasFDerivAt.unique h1 h2
  have hv := DFunLike.congr_fun heq (Pi.single 1 (1 : ℝ))
  simp only [CubicTensor.homogFormFDeriv_apply, dotProduct_single, mul_one,
    add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, p₀, p₁, nsmul_eq_mul, smul_eq_mul] at hv
  dsimp at hv
  intro heq_vec
  have h1' := congrFun heq_vec (1 : Fin 2)
  rw [hsq] at h1'
  dsimp at h1'
  rw [h1'] at hv
  norm_num at hv

end Witnesses

end Tensor1M

end PaperLib.TensorNorm

namespace PaperLib.CubicTensor

section NonConvexDescentWitness

/-- Symmetric order-4 tensor `diagonal ![1, -2]` on `Fin 2`, whose homogeneous form `x₀⁴ - 2 x₁⁴`
is non-convex on the Euclidean unit ball and strictly decreases under `powerIterStep` at
`![1 / √2, 1 / √2]`. -/
def nonConvDescentWitness : _root_.CubicTensor 4 2 ℝ :=
  _root_.CubicTensor.diagonal (m := 4) ![(1 : ℝ), -2]

/-- Definitional formula for `PaperLib.CubicTensor.nonConvDescentWitness`. -/
theorem nonConvDescentWitness_def :
    nonConvDescentWitness = _root_.CubicTensor.diagonal (m := 4) ![(1 : ℝ), -2] := by rfl

/-- `nonConvDescentWitness` is symmetric. -/
theorem isSymmetric_nonConvDescentWitness : nonConvDescentWitness.IsSymmetric := by
  rw [nonConvDescentWitness_def]; exact (_root_.CubicTensor.isDiagonal_diagonal _).isSymmetric

/-- Strict decrease of `homogForm` under `powerIterStep` when convexity fails:
`nonConvDescentWitness.homogForm (powerIterStep nonConvDescentWitness x) <`
`nonConvDescentWitness.homogForm x` for `x = ![1 / √2, 1 / √2] ∈ l2UnitSphere 2`. -/
theorem homogForm_powerIterStep_lt_nonConvDescentWitness :
    let x : Fin 2 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    x ∈ _root_.CubicTensor.l2UnitSphere 2 ∧
      nonConvDescentWitness.homogForm (powerIterStep nonConvDescentWitness x) <
        nonConvDescentWitness.homogForm x := by
  intro x
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne5 : Real.sqrt 5 ≠ 0 := by positivity
  have hx_mem : x ∈ _root_.CubicTensor.l2UnitSphere 2 := by
    rw [_root_.CubicTensor.mem_l2UnitSphere_iff, dotProduct, Fin.sum_univ_two]
    dsimp [x]
    field_simp [hne2]; linarith [hsq2]
  have hvc : nonConvDescentWitness.vecContract x =
      ![1 / (2 * Real.sqrt 2), -1 / Real.sqrt 2] := by
    funext i
    rw [nonConvDescentWitness_def, _root_.CubicTensor.vecContract_diagonal (show 0 < 4 by decide)]
    fin_cases i <;> (dsimp [x]; field_simp [hne2]; linarith [hsq2])
  have hvc_ne : nonConvDescentWitness.vecContract x ≠ 0 := by
    intro h0
    have h0' := congrFun h0 (0 : Fin 2)
    rw [hvc] at h0'
    dsimp at h0'
    have hpos : (0 : ℝ) < 1 / (2 * Real.sqrt 2) := by positivity
    linarith
  have hnorm : ‖Tensor1M.e2 2 (nonConvDescentWitness.vecContract x)‖ =
      Real.sqrt 5 / (2 * Real.sqrt 2) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [Tensor1M.norm_e2_sq, hvc, dotProduct, Fin.sum_univ_two]
    dsimp
    field_simp [hne2]
    nlinarith [hsq2, hsq5]
  have hstep : powerIterStep nonConvDescentWitness x = ![1 / Real.sqrt 5, -2 / Real.sqrt 5] := by
    rw [powerIterStep_of_vecContract_ne_zero hvc_ne, hnorm, hvc]
    funext i; fin_cases i <;> (dsimp; field_simp [hne2, hne5])
  refine ⟨hx_mem, ?_⟩
  rw [hstep, nonConvDescentWitness_def,
    _root_.CubicTensor.homogForm_diagonal (show 0 < 4 by decide),
    _root_.CubicTensor.homogForm_diagonal (show 0 < 4 by decide),
    Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp [x]
  have hx_val : (1 : ℝ) * (1 / Real.sqrt 2) ^ 4 + (-2) * (1 / Real.sqrt 2) ^ 4 = -1 / 4 := by
    field_simp [hne2]
    rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hsq2]
    ring
  have hy_val : (1 : ℝ) * (1 / Real.sqrt 5) ^ 4 + (-2) * (-2 / Real.sqrt 5) ^ 4 = -31 / 25 := by
    field_simp [hne5]
    rw [show Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 by ring, hsq5]
    ring
  linarith

end NonConvexDescentWitness

end PaperLib.CubicTensor

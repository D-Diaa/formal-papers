module

public import PaperLib.Optimization.Control.Riccati.ContinuousFiniteHorizon
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Hamiltonian Shooting, Two-Point Boundary Matrices, and Riccati–Lyapunov Decoupling

Paper-independent algebraic and operator-norm foundations for Hamiltonian multiple shooting and
Riccati–Lyapunov decoupling in finite-horizon linear-quadratic optimal control on canonical
`Matrix` carriers:

1. **LQR Hamiltonian Matrix & Symplectic Exponential Flow**: `Matrix.lqrHamiltonianOfInv`,
   `Matrix.lqrHamiltonian`, infinitesimal symplecticity
   `Hᵀ * Matrix.J n R + Matrix.J n R * H = 0` for symmetric `R` and `Q`, and symplectic group
   membership `NormedSpace.exp H ∈ Matrix.symplecticGroup n ℝ` and
   `NormedSpace.exp (t • lqrHamiltonian A B R Q) ∈ Matrix.symplecticGroup n ℝ`.
2. **Two-Point Boundary Matrices & Operator Norms**: `Matrix.lqrBoundaryInitial`,
   `Matrix.lqrBoundaryTerminal`, their action on block vectors, and exact Euclidean operator-norm
   identities `‖lqrBoundaryInitial n ℝ‖ = 1` and
   `‖lqrBoundaryTerminal G‖ ^ 2 = 1 + ‖G‖ ^ 2` for nonempty index types.
3. **Subdiagonal Shift & Block Multiple-Shooting Matrix**: `Matrix.subdiagShiftMatrix`,
   `Matrix.lqrShootingMatrix`, exact Kronecker perturbation identity
   `lqrShootingMatrix m B₀ B_T Φ₁ - lqrShootingMatrix m B₀ B_T Φ₂ = -(S_m ⊗ₖ (Φ₁ - Φ₂))`,
   and exact Euclidean operator-norm identities `‖subdiagShiftMatrix m 𝕜‖ = 1` and
   `‖lqrShootingMatrix m B₀ B_T Φ₁ - lqrShootingMatrix m B₀ B_T Φ₂‖ = ‖Φ₁ - Φ₂‖` for `2 ≤ m`.
4. **Riccati–Lyapunov Decoupling Transformation**: `Matrix.riccatiLyapunovTransform`,
   `Matrix.riccatiLyapunovTransformInv`, triangular LDU-type factorizations, exact ring-level
   two-sided inverses without invertibility assumptions, Euclidean operator-norm bounds
   `≤ (1 + ‖W‖) * (1 + ‖P‖)`, and endpoint boundary-decoupling identities.
5. **Non-Vacuity & Sharpness Witnesses**: concrete `Fin 1` and `Fin 2` witnesses verifying the
   Hamiltonian flow, boundary norms, non-commutative Riccati–Lyapunov decoupling, and sharpness
   of `2 ≤ m` at `m = 1`.

## Main declarations

- `Matrix.lqrHamiltonianOfInv`, `Matrix.lqrHamiltonian`,
  `Matrix.isInfinitesimallySymplectic_lqrHamiltonianOfInv`,
  `Matrix.isInfinitesimallySymplectic_lqrHamiltonian`, `Matrix.exp_mem_symplecticGroup`,
  `Matrix.exp_smul_lqrHamiltonian_mem_symplecticGroup`.
- `Matrix.lqrBoundaryInitial`, `Matrix.lqrBoundaryTerminal`,
  `Matrix.l2_opNorm_lqrBoundaryInitial_le`, `Matrix.l2_opNorm_lqrBoundaryInitial`,
  `Matrix.l2_opNorm_lqrBoundaryTerminal_sq`.
- `Matrix.subdiagShiftMatrix`, `Matrix.l2_opNorm_subdiagShiftMatrix_le`,
  `Matrix.l2_opNorm_subdiagShiftMatrix`, `Matrix.lqrShootingMatrix`,
  `Matrix.lqrShootingMatrix_sub`, `Matrix.l2_opNorm_lqrShootingMatrix_sub`.
- `Matrix.riccatiLyapunovTransform`, `Matrix.riccatiLyapunovTransformInv`,
  `Matrix.riccatiLyapunovTransform_eq_mul`, `Matrix.riccatiLyapunovTransformInv_eq_mul`,
  `Matrix.riccatiLyapunovTransform_mul_inv`, `Matrix.inv_mul_riccatiLyapunovTransform`,
  `Matrix.l2_opNorm_riccatiLyapunovTransform_le`,
  `Matrix.l2_opNorm_riccatiLyapunovTransformInv_le`,
  `Matrix.lqrBoundaryInitial_mul_inv_add_lqrBoundaryTerminal_mul_inv`.
- `Matrix.hamiltonianShooting_fin1_witness`, `Matrix.subdiagShiftMatrix_one_sharpness`,
  `Matrix.riccatiLyapunovTransform_fin2_witness`.

## Axioms

Proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped Kronecker Matrix

namespace Matrix

/-! ### 1. LQR Hamiltonian Matrix and Infinitesimal Symplecticity -/

section LQRHamiltonian

/-- The `2n × 2n` LQR Hamiltonian matrix formed from `(A, B, R⁻¹, Q)`:
`fromBlocks A (-(B * RInv * Bᵀ)) (-Q) (-Aᵀ)`. -/
def lqrHamiltonianOfInv {n m R : Type*} [Ring R] [Fintype m] (A : Matrix n n R)
    (B : Matrix n m R) (RInv : Matrix m m R) (Q : Matrix n n R) :
    Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks A (-(B * RInv * Bᵀ)) (-Q) (-Aᵀ)

/-- Definitional formula for `Matrix.lqrHamiltonianOfInv`. -/
theorem lqrHamiltonianOfInv_def {n m R : Type*} [Ring R] [Fintype m] (A : Matrix n n R)
    (B : Matrix n m R) (RInv : Matrix m m R) (Q : Matrix n n R) :
    lqrHamiltonianOfInv A B RInv Q =
      Matrix.fromBlocks A (-(B * RInv * Bᵀ)) (-Q) (-Aᵀ) := by rfl

@[simp, grind =]
theorem lqrHamiltonianOfInv_apply {n m R : Type*} [Ring R] [Fintype m] (A : Matrix n n R)
    (B : Matrix n m R) (RInv : Matrix m m R) (Q : Matrix n n R) (i j : n ⊕ n) :
    lqrHamiltonianOfInv A B RInv Q i j =
      Matrix.fromBlocks A (-(B * RInv * Bᵀ)) (-Q) (-Aᵀ) i j := by rfl

@[simp, grind =]
theorem lqrHamiltonianOfInv_toBlocks₁₁ {n m R : Type*} [Ring R] [Fintype m] (A : Matrix n n R)
    (B : Matrix n m R) (RInv : Matrix m m R) (Q : Matrix n n R) :
    (lqrHamiltonianOfInv A B RInv Q).toBlocks₁₁ = A := by rfl

@[simp, grind =]
theorem lqrHamiltonianOfInv_toBlocks₁₂ {n m R : Type*} [Ring R] [Fintype m] (A : Matrix n n R)
    (B : Matrix n m R) (RInv : Matrix m m R) (Q : Matrix n n R) :
    (lqrHamiltonianOfInv A B RInv Q).toBlocks₁₂ = -(B * RInv * Bᵀ) := by rfl

@[simp, grind =]
theorem lqrHamiltonianOfInv_toBlocks₂₁ {n m R : Type*} [Ring R] [Fintype m] (A : Matrix n n R)
    (B : Matrix n m R) (RInv : Matrix m m R) (Q : Matrix n n R) :
    (lqrHamiltonianOfInv A B RInv Q).toBlocks₂₁ = -Q := by rfl

@[simp, grind =]
theorem lqrHamiltonianOfInv_toBlocks₂₂ {n m R : Type*} [Ring R] [Fintype m] (A : Matrix n n R)
    (B : Matrix n m R) (RInv : Matrix m m R) (Q : Matrix n n R) :
    (lqrHamiltonianOfInv A B RInv Q).toBlocks₂₂ = -Aᵀ := by rfl

/-- The `2n × 2n` LQR Hamiltonian matrix associated with `(A, B, R, Q)`, using `RMat⁻¹`. -/
noncomputable def lqrHamiltonian {n m R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (A : Matrix n n R) (B : Matrix n m R) (RMat : Matrix m m R) (Q : Matrix n n R) :
    Matrix (n ⊕ n) (n ⊕ n) R :=
  lqrHamiltonianOfInv A B RMat⁻¹ Q

/-- Definitional formula for `Matrix.lqrHamiltonian`. -/
theorem lqrHamiltonian_def {n m R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (A : Matrix n n R) (B : Matrix n m R) (RMat : Matrix m m R) (Q : Matrix n n R) :
    lqrHamiltonian A B RMat Q = lqrHamiltonianOfInv A B RMat⁻¹ Q := by rfl

@[simp, grind =]
theorem lqrHamiltonian_apply {n m R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (A : Matrix n n R) (B : Matrix n m R) (RMat : Matrix m m R) (Q : Matrix n n R)
    (i j : n ⊕ n) :
    lqrHamiltonian A B RMat Q i j =
      Matrix.fromBlocks A (-(B * RMat⁻¹ * Bᵀ)) (-Q) (-Aᵀ) i j := by rfl

@[simp, grind =]
theorem lqrHamiltonian_toBlocks₁₁ {n m R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (A : Matrix n n R) (B : Matrix n m R) (RMat : Matrix m m R) (Q : Matrix n n R) :
    (lqrHamiltonian A B RMat Q).toBlocks₁₁ = A := by rfl

@[simp, grind =]
theorem lqrHamiltonian_toBlocks₁₂ {n m R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (A : Matrix n n R) (B : Matrix n m R) (RMat : Matrix m m R) (Q : Matrix n n R) :
    (lqrHamiltonian A B RMat Q).toBlocks₁₂ = -(B * RMat⁻¹ * Bᵀ) := by rfl

@[simp, grind =]
theorem lqrHamiltonian_toBlocks₂₁ {n m R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (A : Matrix n n R) (B : Matrix n m R) (RMat : Matrix m m R) (Q : Matrix n n R) :
    (lqrHamiltonian A B RMat Q).toBlocks₂₁ = -Q := by rfl

@[simp, grind =]
theorem lqrHamiltonian_toBlocks₂₂ {n m R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (A : Matrix n n R) (B : Matrix n m R) (RMat : Matrix m m R) (Q : Matrix n n R) :
    (lqrHamiltonian A B RMat Q).toBlocks₂₂ = -Aᵀ := by rfl

/-- **Infinitesimal symplecticity of `Matrix.lqrHamiltonianOfInv`**: when `RInv` and `Q` are
symmetric, `Hᵀ * J + J * H = 0`. -/
theorem isInfinitesimallySymplectic_lqrHamiltonianOfInv {n m R : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] [Fintype m] (A : Matrix n n R) (B : Matrix n m R)
    {RInv : Matrix m m R} {Q : Matrix n n R} (hR : RInv.IsSymm) (hQ : Q.IsSymm) :
    (lqrHamiltonianOfInv A B RInv Q)ᵀ * Matrix.J n R +
      Matrix.J n R * lqrHamiltonianOfInv A B RInv Q = 0 := by
  have hS : (B * RInv * Bᵀ).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hR.eq, Matrix.mul_assoc]
  rw [lqrHamiltonianOfInv_def, Matrix.J, fromBlocks_transpose, transpose_neg, transpose_neg,
    transpose_neg, transpose_transpose, hQ.eq, hS.eq, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_add]
  simp [fromBlocks_zero]

/-- **Infinitesimal symplecticity of `Matrix.lqrHamiltonian`**: when `RMat` and `Q` are
symmetric, `(lqrHamiltonian A B RMat Q)ᵀ * J + J * lqrHamiltonian A B RMat Q = 0`. -/
theorem isInfinitesimallySymplectic_lqrHamiltonian {n m R : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (A : Matrix n n R)
    (B : Matrix n m R) {RMat : Matrix m m R} {Q : Matrix n n R}
    (hR : RMat.IsSymm) (hQ : Q.IsSymm) :
    (lqrHamiltonian A B RMat Q)ᵀ * Matrix.J n R +
      Matrix.J n R * lqrHamiltonian A B RMat Q = 0 :=
  isInfinitesimallySymplectic_lqrHamiltonianOfInv A B hR.inv hQ

/-- **Symplecticity of the matrix exponential of an infinitesimally symplectic matrix** over `ℝ`:
if `Hᵀ * J + J * H = 0`, then `NormedSpace.exp H ∈ Matrix.symplecticGroup n ℝ`. -/
theorem exp_mem_symplecticGroup {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hH : Hᵀ * Matrix.J n ℝ + Matrix.J n ℝ * H = 0) :
    NormedSpace.exp H ∈ Matrix.symplecticGroup n ℝ := by
  have hunitJ : IsUnit (Matrix.J n ℝ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_J n ℝ)
  have hT_eq : Hᵀ = (Matrix.J n ℝ)⁻¹ * (-H) * Matrix.J n ℝ := by
    have hmul : Hᵀ * Matrix.J n ℝ = -(Matrix.J n ℝ * H) := eq_neg_of_add_eq_zero_left hH
    calc
      Hᵀ = Hᵀ * (Matrix.J n ℝ * (-Matrix.J n ℝ)) := by
          rw [Matrix.mul_neg, Matrix.J_squared, neg_neg, Matrix.mul_one]
      _ = (Hᵀ * Matrix.J n ℝ) * (-Matrix.J n ℝ) := (Matrix.mul_assoc _ _ _).symm
      _ = (-(Matrix.J n ℝ * H)) * (-Matrix.J n ℝ) := by rw [hmul]
      _ = (Matrix.J n ℝ)⁻¹ * (-H) * Matrix.J n ℝ := by
          rw [Matrix.J_inv]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hexpT : (NormedSpace.exp H)ᵀ =
      (Matrix.J n ℝ)⁻¹ * (NormedSpace.exp H)⁻¹ * Matrix.J n ℝ := by
    rw [← Matrix.exp_transpose, hT_eq, Matrix.exp_conj' _ _ hunitJ, Matrix.exp_neg]
  rw [SymplecticGroup.mem_iff', hexpT]
  have hunitExp : IsUnit (NormedSpace.exp H).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp H)
  calc
    (Matrix.J n ℝ)⁻¹ * (NormedSpace.exp H)⁻¹ * Matrix.J n ℝ * Matrix.J n ℝ * NormedSpace.exp H
        = (Matrix.J n ℝ)⁻¹ * (NormedSpace.exp H)⁻¹ *
            (Matrix.J n ℝ * Matrix.J n ℝ) * NormedSpace.exp H := by noncomm_ring
    _ = (Matrix.J n ℝ)⁻¹ * (NormedSpace.exp H)⁻¹ * (-1) * NormedSpace.exp H := by
        rw [Matrix.J_squared]
    _ = -((Matrix.J n ℝ)⁻¹ * ((NormedSpace.exp H)⁻¹ * NormedSpace.exp H)) := by noncomm_ring
    _ = -((Matrix.J n ℝ)⁻¹ * 1) := by rw [Matrix.nonsing_inv_mul _ hunitExp]
    _ = Matrix.J n ℝ := by rw [Matrix.mul_one, Matrix.J_inv, neg_neg]

/-- **Symplectic Hamiltonian flow for LQR**: for any symmetric `RMat` and `Q` and any real
time `t`, `NormedSpace.exp (t • lqrHamiltonian A B RMat Q)` lies in `Matrix.symplecticGroup n ℝ`.
-/
theorem exp_smul_lqrHamiltonian_mem_symplecticGroup {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {RMat : Matrix m m ℝ} {Q : Matrix n n ℝ} (hR : RMat.IsSymm) (hQ : Q.IsSymm) (t : ℝ) :
    NormedSpace.exp (t • lqrHamiltonian A B RMat Q) ∈ Matrix.symplecticGroup n ℝ := by
  refine exp_mem_symplecticGroup ?_
  have hH := isInfinitesimallySymplectic_lqrHamiltonian A B hR hQ
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hH, smul_zero]

/-- **Symplectic Hamiltonian flow for LQR (inverse-weight form)**: for any symmetric `RInv` and
`Q` and any real `t`, `NormedSpace.exp (t • lqrHamiltonianOfInv A B RInv Q)` lies in
`Matrix.symplecticGroup n ℝ`. -/
theorem exp_smul_lqrHamiltonianOfInv_mem_symplecticGroup {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) {RInv : Matrix m m ℝ} {Q : Matrix n n ℝ}
    (hR : RInv.IsSymm) (hQ : Q.IsSymm) (t : ℝ) :
    NormedSpace.exp (t • lqrHamiltonianOfInv A B RInv Q) ∈ Matrix.symplecticGroup n ℝ := by
  refine exp_mem_symplecticGroup ?_
  have hH := isInfinitesimallySymplectic_lqrHamiltonianOfInv A B hR hQ
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hH, smul_zero]

end LQRHamiltonian

/-! ### 2. Two-Point Boundary Matrices and Euclidean Operator Norms -/

section BoundaryMatrices

/-- Initial two-point boundary matrix `B₀ = fromBlocks 1 0 0 0` selecting the initial state
component `x(t₀)` in the canonical `(x, p)` state–costate coordinates. -/
def lqrBoundaryInitial (n R : Type*) [Zero R] [One R] [DecidableEq n] :
    Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks 1 0 0 0

/-- Definitional formula for `Matrix.lqrBoundaryInitial`. -/
theorem lqrBoundaryInitial_def (n R : Type*) [Zero R] [One R] [DecidableEq n] :
    lqrBoundaryInitial n R = Matrix.fromBlocks 1 0 0 0 := by rfl

@[simp, grind =]
theorem lqrBoundaryInitial_apply (n R : Type*) [Zero R] [One R] [DecidableEq n]
    (i j : n ⊕ n) :
    lqrBoundaryInitial n R i j = Matrix.fromBlocks (1 : Matrix n n R) 0 0 0 i j := by rfl

@[simp, grind =]
theorem lqrBoundaryInitial_toBlocks₁₁ (n R : Type*) [Zero R] [One R] [DecidableEq n] :
    (lqrBoundaryInitial n R).toBlocks₁₁ = 1 := by rfl

@[simp, grind =]
theorem lqrBoundaryInitial_toBlocks₁₂ (n R : Type*) [Zero R] [One R] [DecidableEq n] :
    (lqrBoundaryInitial n R).toBlocks₁₂ = 0 := by rfl

@[simp, grind =]
theorem lqrBoundaryInitial_toBlocks₂₁ (n R : Type*) [Zero R] [One R] [DecidableEq n] :
    (lqrBoundaryInitial n R).toBlocks₂₁ = 0 := by rfl

@[simp, grind =]
theorem lqrBoundaryInitial_toBlocks₂₂ (n R : Type*) [Zero R] [One R] [DecidableEq n] :
    (lqrBoundaryInitial n R).toBlocks₂₂ = 0 := by rfl

/-- Action of `Matrix.lqrBoundaryInitial` on a block state–costate vector `Sum.elim v z`. -/
theorem lqrBoundaryInitial_mulVec {n R : Type*} [NonAssocSemiring R] [Fintype n] [DecidableEq n]
    (v z : n → R) :
    lqrBoundaryInitial n R *ᵥ Sum.elim v z = Sum.elim v (0 : n → R) := by
  rw [lqrBoundaryInitial_def, fromBlocks_mulVec]
  simp

/-- Terminal two-point boundary matrix `B_T = fromBlocks 0 0 (-G) 1` encoding the transversality
residual `p(T) - G x(T)` in the canonical `(x, p)` state–costate coordinates. -/
def lqrBoundaryTerminal {n R : Type*} [Zero R] [One R] [Neg R] [DecidableEq n]
    (G : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks 0 0 (-G) 1

/-- Definitional formula for `Matrix.lqrBoundaryTerminal`. -/
theorem lqrBoundaryTerminal_def {n R : Type*} [Zero R] [One R] [Neg R] [DecidableEq n]
    (G : Matrix n n R) :
    lqrBoundaryTerminal G = Matrix.fromBlocks 0 0 (-G) 1 := by rfl

@[simp, grind =]
theorem lqrBoundaryTerminal_apply {n R : Type*} [Zero R] [One R] [Neg R] [DecidableEq n]
    (G : Matrix n n R) (i j : n ⊕ n) :
    lqrBoundaryTerminal G i j = Matrix.fromBlocks 0 0 (-G) 1 i j := by rfl

@[simp, grind =]
theorem lqrBoundaryTerminal_toBlocks₁₁ {n R : Type*} [Zero R] [One R] [Neg R] [DecidableEq n]
    (G : Matrix n n R) :
    (lqrBoundaryTerminal G).toBlocks₁₁ = 0 := by rfl

@[simp, grind =]
theorem lqrBoundaryTerminal_toBlocks₁₂ {n R : Type*} [Zero R] [One R] [Neg R] [DecidableEq n]
    (G : Matrix n n R) :
    (lqrBoundaryTerminal G).toBlocks₁₂ = 0 := by rfl

@[simp, grind =]
theorem lqrBoundaryTerminal_toBlocks₂₁ {n R : Type*} [Zero R] [One R] [Neg R] [DecidableEq n]
    (G : Matrix n n R) :
    (lqrBoundaryTerminal G).toBlocks₂₁ = -G := by rfl

@[simp, grind =]
theorem lqrBoundaryTerminal_toBlocks₂₂ {n R : Type*} [Zero R] [One R] [Neg R] [DecidableEq n]
    (G : Matrix n n R) :
    (lqrBoundaryTerminal G).toBlocks₂₂ = 1 := by rfl

/-- Action of `Matrix.lqrBoundaryTerminal` on a block state–costate vector `Sum.elim v z`. -/
theorem lqrBoundaryTerminal_mulVec {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (G : Matrix n n R) (v z : n → R) :
    lqrBoundaryTerminal G *ᵥ Sum.elim v z = Sum.elim (0 : n → R) (z - G *ᵥ v) := by
  rw [lqrBoundaryTerminal_def, fromBlocks_mulVec]
  simp [sub_eq_neg_add, Matrix.neg_mulVec]

section BoundaryNorms

open scoped InnerProductSpace Matrix.Norms.L2Operator

private lemma l2_opNorm_fromBlocks_zero_zero_zero_right {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    ‖Matrix.fromBlocks (0 : Matrix n n ℝ) 0 0 M‖ = ‖M‖ := by
  refine le_antisymm ?_ ?_
  · rw [← l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg x))).mp ?_
    let xr : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ x.ofLp (Sum.inr j))
    have hnorm : ‖toEuclideanCLM (n := n ⊕ n) (𝕜 := ℝ) (fromBlocks 0 0 0 M) x‖ ^ 2 =
        ‖toEuclideanCLM (n := n) (𝕜 := ℝ) M xr‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanCLM, fromBlocks_mulVec,
        Fintype.sum_sum_type, Matrix.zero_mulVec, zero_add, add_zero, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, Real.norm_eq_abs, sq_abs]
      rfl
    have hxr : ‖xr‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hM := (toEuclideanCLM (n := n) (𝕜 := ℝ) M).le_opNorm xr
    rw [l2_opNorm_toEuclideanCLM] at hM
    calc
      ‖toEuclideanCLM (n := n ⊕ n) (𝕜 := ℝ) (fromBlocks 0 0 0 M) x‖ ^ 2
          = ‖toEuclideanCLM (n := n) (𝕜 := ℝ) M xr‖ ^ 2 := hnorm
      _ ≤ (‖M‖ * ‖xr‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hM 2
      _ = ‖M‖ ^ 2 * ‖xr‖ ^ 2 := mul_pow _ _ 2
      _ ≤ ‖M‖ ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hxr (sq_nonneg _)
      _ = (‖M‖ * ‖x‖) ^ 2 := (mul_pow _ _ 2).symm
  · rw [← l2_opNorm_toEuclideanCLM (n := n) M]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    let x : EuclideanSpace ℝ (n ⊕ n) := WithLp.toLp 2 (Sum.elim 0 y.ofLp)
    have hx : ‖x‖ = ‖y‖ := by
      refine (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg y)).mp ?_
      simp [x, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hmap : ‖toEuclideanCLM (n := n) (𝕜 := ℝ) M y‖ =
        ‖toEuclideanCLM (n := n ⊕ n) (𝕜 := ℝ) (fromBlocks 0 0 0 M) x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [x, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, fromBlocks_mulVec]
    rw [hmap, ← hx, ← l2_opNorm_toEuclideanCLM (n := n ⊕ n) (fromBlocks 0 0 0 M)]
    exact (toEuclideanCLM (n := n ⊕ n) (𝕜 := ℝ) (fromBlocks 0 0 0 M)).le_opNorm x

/-- The Euclidean operator norm of `Matrix.lqrBoundaryInitial n ℝ` is at most `1`. -/
theorem l2_opNorm_lqrBoundaryInitial_le {n : Type*} [Fintype n] [DecidableEq n] :
    ‖lqrBoundaryInitial n ℝ‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanCLM, lqrBoundaryInitial_def,
    fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For any nonempty finite index type `n`, `‖Matrix.lqrBoundaryInitial n ℝ‖ = 1`. -/
theorem l2_opNorm_lqrBoundaryInitial {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    ‖lqrBoundaryInitial n ℝ‖ = 1 := by
  refine le_antisymm l2_opNorm_lqrBoundaryInitial_le ?_
  let i₀ : n := Classical.arbitrary n
  simpa using Matrix.norm_apply_le_l2_opNorm (lqrBoundaryInitial n ℝ) (Sum.inl i₀) (Sum.inl i₀)

/-- Upper bound `‖Matrix.lqrBoundaryTerminal G‖ ^ 2 ≤ 1 + ‖G‖ ^ 2` holding for any finite `n`,
including empty `n`. -/
theorem l2_opNorm_lqrBoundaryTerminal_sq_le {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℝ) :
    ‖lqrBoundaryTerminal G‖ ^ 2 ≤ 1 + ‖G‖ ^ 2 := by
  let BT := lqrBoundaryTerminal G
  have hsq : ‖BT‖ ^ 2 = ‖BT * BTᵀ‖ := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (BTᴴ)
    rw [conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h
    rw [h, sq]
  have hprod : BT * BTᵀ = fromBlocks (0 : Matrix n n ℝ) 0 0 (G * Gᵀ + 1) := by
    rw [show BT = lqrBoundaryTerminal G from rfl, lqrBoundaryTerminal_def, fromBlocks_transpose,
      transpose_zero, transpose_one, fromBlocks_multiply]
    simp [transpose_neg]
  have hGGt : ‖G * Gᵀ‖ = ‖G‖ ^ 2 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (Gᴴ)
    rw [conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h
    rw [h, sq]
  rw [hsq, hprod, l2_opNorm_fromBlocks_zero_zero_zero_right]
  calc
    ‖G * Gᵀ + (1 : Matrix n n ℝ)‖ ≤ ‖G * Gᵀ‖ + ‖(1 : Matrix n n ℝ)‖ := norm_add_le _ _
    _ ≤ ‖G‖ ^ 2 + 1 := by rw [hGGt]; exact add_le_add_right Matrix.l2_opNorm_one_le _
    _ = 1 + ‖G‖ ^ 2 := add_comm _ _

/-- **Exact Euclidean operator norm of the terminal boundary matrix**: for any nonempty finite `n`
and `G : Matrix n n ℝ`, `‖lqrBoundaryTerminal G‖ ^ 2 = 1 + ‖G‖ ^ 2`. -/
theorem l2_opNorm_lqrBoundaryTerminal_sq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (G : Matrix n n ℝ) :
    ‖lqrBoundaryTerminal G‖ ^ 2 = 1 + ‖G‖ ^ 2 := by
  refine le_antisymm (l2_opNorm_lqrBoundaryTerminal_sq_le G) ?_
  let M : Matrix n n ℝ := G * Gᵀ + 1
  have hBT_sq : ‖lqrBoundaryTerminal G‖ ^ 2 = ‖M‖ := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self ((lqrBoundaryTerminal G)ᴴ)
    rw [conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h
    have hprod : lqrBoundaryTerminal G * (lqrBoundaryTerminal G)ᵀ = fromBlocks 0 0 0 M := by
      rw [lqrBoundaryTerminal_def, fromBlocks_transpose, transpose_zero, transpose_one,
        transpose_neg, fromBlocks_multiply]
      simp [M]
    rw [sq, ← h, hprod, l2_opNorm_fromBlocks_zero_zero_zero_right]
  rw [hBT_sq]
  have hquad : ∀ x : EuclideanSpace ℝ n,
      ‖toEuclideanCLM (n := n) (𝕜 := ℝ) Gᵀ x‖ ^ 2 + ‖x‖ ^ 2 ≤ ‖M‖ * ‖x‖ ^ 2 := by
    intro x
    have h1 : ⟪x, toEuclideanCLM (n := n) (𝕜 := ℝ) M x⟫_ℝ =
        ‖toEuclideanCLM (n := n) (𝕜 := ℝ) Gᵀ x‖ ^ 2 + ‖x‖ ^ 2 := by
      simp only [M, map_add, map_mul, map_one, add_apply,
        one_apply_eq_self, inner_add_right, mul_apply_eq_comp]
      have hadj : ⟪x, toEuclideanCLM (n := n) (𝕜 := ℝ) G
          (toEuclideanCLM (n := n) (𝕜 := ℝ) Gᵀ x)⟫_ℝ =
          ‖toEuclideanCLM (n := n) (𝕜 := ℝ) Gᵀ x‖ ^ 2 := by
        rw [← conjTranspose_eq_transpose_of_trivial, ← adjoint_toEuclideanCLM,
          ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
      rw [hadj, real_inner_self_eq_norm_sq]
    have h2 : ⟪x, toEuclideanCLM (n := n) (𝕜 := ℝ) M x⟫_ℝ ≤ ‖M‖ * ‖x‖ ^ 2 := by
      calc
        ⟪x, toEuclideanCLM (n := n) (𝕜 := ℝ) M x⟫_ℝ
            ≤ ‖x‖ * ‖toEuclideanCLM (n := n) (𝕜 := ℝ) M x‖ := real_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖M‖ * ‖x‖) := by
            gcongr
            simpa [l2_opNorm_toEuclideanCLM] using
              (toEuclideanCLM (n := n) (𝕜 := ℝ) M).le_opNorm x
        _ = ‖M‖ * ‖x‖ ^ 2 := by ring
    linarith
  have h1le : 1 ≤ ‖M‖ := by
    let i₀ : n := Classical.arbitrary n
    let x₀ : EuclideanSpace ℝ n := EuclideanSpace.single i₀ (1 : ℝ)
    have hx₀ : ‖x₀‖ = 1 := by simp [x₀]
    have hq := hquad x₀
    rw [hx₀, one_pow, mul_one] at hq
    linarith [sq_nonneg ‖toEuclideanCLM (n := n) (𝕜 := ℝ) Gᵀ x₀‖]
  have hGt : ‖Gᵀ‖ ≤ Real.sqrt (‖M‖ - 1) := by
    rw [← l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp ?_
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr h1le)]
    linarith [hquad x]
  have hGsq : ‖G‖ ^ 2 ≤ ‖M‖ - 1 := by
    have hG_eq : ‖G‖ = ‖Gᵀ‖ := by
      rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    rw [hG_eq]
    calc
      ‖Gᵀ‖ ^ 2 ≤ (Real.sqrt (‖M‖ - 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hGt 2
      _ = ‖M‖ - 1 := Real.sq_sqrt (sub_nonneg.mpr h1le)
  linarith

end BoundaryNorms

end BoundaryMatrices

/-! ### 3. Subdiagonal Shift Matrix and Block Multiple-Shooting Matrix -/

section ShootingMatrix

/-- The `m × m` strict subdiagonal shift matrix `S_m` with entries `1` at `(j + 1, j)` and `0`
elsewhere. -/
def subdiagShiftMatrix (m : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun (i j : Fin m) ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Definitional formula for `Matrix.subdiagShiftMatrix`. -/
theorem subdiagShiftMatrix_def (m : ℕ) (R : Type*) [Zero R] [One R] :
    subdiagShiftMatrix m R =
      Matrix.of fun (i j : Fin m) ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

@[simp, grind =]
theorem subdiagShiftMatrix_apply (m : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin m) :
    subdiagShiftMatrix m R i j = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- The `mα × mα` block multiple-shooting matrix with two-point boundary row `0` placing `B₀` at
`(0, 0)` and `B_T` at `(0, m - 1)` (added cleanly when `m = 1`), identity blocks on diagonal rows
`i ≥ 1`, and `-Φ` on subdiagonal blocks `(i, i - 1)`. -/
def lqrShootingMatrix {α R : Type*} [Add R] [Zero R] [One R] [Neg R] (m : ℕ) [DecidableEq α]
    (B₀ B_T Φ : Matrix α α R) : Matrix (Fin m × α) (Fin m × α) R :=
  Matrix.of fun (i, a) (j, b) ↦
    if (i : ℕ) = 0 then
      (if (j : ℕ) = 0 then B₀ a b else 0) + (if (j : ℕ) + 1 = m then B_T a b else 0)
    else if i = j then
      (1 : Matrix α α R) a b
    else if (i : ℕ) = (j : ℕ) + 1 then
      -Φ a b
    else
      0

/-- Definitional formula for `Matrix.lqrShootingMatrix`. -/
theorem lqrShootingMatrix_def {α R : Type*} [Add R] [Zero R] [One R] [Neg R] (m : ℕ)
    [DecidableEq α] (B₀ B_T Φ : Matrix α α R) :
    lqrShootingMatrix m B₀ B_T Φ =
      Matrix.of fun (i, a) (j, b) ↦
        if (i : ℕ) = 0 then
          (if (j : ℕ) = 0 then B₀ a b else 0) + (if (j : ℕ) + 1 = m then B_T a b else 0)
        else if i = j then
          (1 : Matrix α α R) a b
        else if (i : ℕ) = (j : ℕ) + 1 then
          -Φ a b
        else
          0 := by rfl

@[simp, grind =]
theorem lqrShootingMatrix_apply {α R : Type*} [Add R] [Zero R] [One R] [Neg R] (m : ℕ)
    [DecidableEq α] (B₀ B_T Φ : Matrix α α R) (i j : Fin m) (a b : α) :
    lqrShootingMatrix m B₀ B_T Φ (i, a) (j, b) =
      if (i : ℕ) = 0 then
        (if (j : ℕ) = 0 then B₀ a b else 0) + (if (j : ℕ) + 1 = m then B_T a b else 0)
      else if i = j then
        (1 : Matrix α α R) a b
      else if (i : ℕ) = (j : ℕ) + 1 then
        -Φ a b
      else
        0 := by rfl

/-- **Exact Kronecker perturbation identity for the block multiple-shooting matrix**: varying only
the transition matrix `Φ` changes `lqrShootingMatrix` by `-(subdiagShiftMatrix m R ⊗ₖ (Φ₁ - Φ₂))`.
-/
theorem lqrShootingMatrix_sub {α R : Type*} [Ring R] [DecidableEq α] (m : ℕ)
    (B₀ B_T Φ₁ Φ₂ : Matrix α α R) :
    lqrShootingMatrix m B₀ B_T Φ₁ - lqrShootingMatrix m B₀ B_T Φ₂ =
      -(subdiagShiftMatrix m R ⊗ₖ (Φ₁ - Φ₂)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.sub_apply, lqrShootingMatrix_apply, Matrix.neg_apply, Matrix.kronecker_apply,
    subdiagShiftMatrix_apply]
  by_cases hi0 : (i : ℕ) = 0
  · simp [hi0]
  · by_cases hij : i = j
    · subst hij
      simp [hi0]
    · by_cases hsub : (i : ℕ) = (j : ℕ) + 1
      · simp [hij, hsub]; abel
      · simp [hi0, hij, hsub]

section ShootingNorms

open scoped Matrix.Norms.L2Operator

private lemma subdiagShiftMatrix_mulVec_zero {k : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (x : Fin (k + 1) → 𝕜) :
    (subdiagShiftMatrix (k + 1) 𝕜 *ᵥ x) 0 = 0 := by
  simp [mulVec, dotProduct]

private lemma subdiagShiftMatrix_mulVec_succ {k : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (x : Fin (k + 1) → 𝕜) (j : Fin k) :
    (subdiagShiftMatrix (k + 1) 𝕜 *ᵥ x) j.succ = x j.castSucc := by
  rw [mulVec, dotProduct]
  have huniq : ∀ r : Fin (k + 1), r ≠ j.castSucc →
      subdiagShiftMatrix (k + 1) 𝕜 j.succ r * x r = 0 := by
    intro r hr
    have hne : (j : ℕ) ≠ (r : ℕ) := fun heq ↦ hr (Fin.ext heq.symm)
    simp [hne]
  rw [Finset.sum_eq_single j.castSucc (fun r _ hr ↦ huniq r hr) (by simp)]
  simp

/-- The Euclidean operator norm of `Matrix.subdiagShiftMatrix m 𝕜` is at most `1` for any `m` and
`𝕜 = ℝ` or `ℂ`. -/
theorem l2_opNorm_subdiagShiftMatrix_le {m : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    ‖subdiagShiftMatrix m 𝕜‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  cases m with
  | zero =>
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]
  | succ k =>
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    conv_rhs => rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanCLM, Fin.sum_univ_succ,
      subdiagShiftMatrix_mulVec_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, subdiagShiftMatrix_mulVec_succ]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Exact Euclidean operator norm of the subdiagonal shift matrix**: for `2 ≤ m` and `𝕜 = ℝ` or
`ℂ`, `‖Matrix.subdiagShiftMatrix m 𝕜‖ = 1`. -/
theorem l2_opNorm_subdiagShiftMatrix {m : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hm : 2 ≤ m) :
    ‖subdiagShiftMatrix m 𝕜‖ = 1 := by
  refine le_antisymm l2_opNorm_subdiagShiftMatrix_le ?_
  let i₁ : Fin m := ⟨1, hm⟩
  let j₀ : Fin m := ⟨0, by omega⟩
  simpa [i₁, j₀] using Matrix.norm_apply_le_l2_opNorm (subdiagShiftMatrix m 𝕜) i₁ j₀

/-- Upper bound on the Euclidean operator norm of `subdiagShiftMatrix m ℝ ⊗ₖ M` for all `m : ℕ`.
-/
theorem l2_opNorm_subdiagShiftMatrix_kronecker_le {α : Type*} [Fintype α] [DecidableEq α]
    (m : ℕ) (M : Matrix α α ℝ) :
    ‖subdiagShiftMatrix m ℝ ⊗ₖ M‖ ≤ ‖M‖ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  cases m with
  | zero =>
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]
  | succ k =>
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg x))).mp ?_
    have hmul_zero (a : α) :
        ((subdiagShiftMatrix (k + 1) ℝ ⊗ₖ M) *ᵥ x.ofLp) (0, a) = 0 := by
      simp [mulVec, dotProduct]
    have hmul_succ (j : Fin k) (a : α) :
        ((subdiagShiftMatrix (k + 1) ℝ ⊗ₖ M) *ᵥ x.ofLp) (j.succ, a) =
          (M *ᵥ fun b ↦ x.ofLp (j.castSucc, b)) a := by
      rw [mulVec, dotProduct, Fintype.sum_prod_type]
      have huniq : ∀ r : Fin (k + 1), r ≠ j.castSucc →
          ∑ b : α,
            (subdiagShiftMatrix (k + 1) ℝ ⊗ₖ M) (j.succ, a) (r, b) * x.ofLp (r, b) = 0 := by
        intro r hr
        have hne : (j : ℕ) ≠ (r : ℕ) := fun heq ↦ hr (Fin.ext heq.symm)
        simp [hne]
      rw [Finset.sum_eq_single j.castSucc (fun r _ hr ↦ huniq r hr) (by simp)]
      simp [mulVec, dotProduct]
    have hnorm_lhs :
        ‖toEuclideanCLM (n := Fin (k + 1) × α) (𝕜 := ℝ)
            (subdiagShiftMatrix (k + 1) ℝ ⊗ₖ M) x‖ ^ 2 =
          ∑ j : Fin k, ‖toEuclideanCLM (n := α) (𝕜 := ℝ) M
            (WithLp.toLp 2 (fun b ↦ x.ofLp (j.castSucc, b)))‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fin.sum_univ_succ, hmul_zero, hmul_succ]
    have hnorm_rhs :
        ∑ j : Fin k, ‖WithLp.toLp 2 (fun b ↦ x.ofLp (j.castSucc, b))‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      conv_rhs => rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
      simp only [EuclideanSpace.norm_sq_eq]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc
      ‖toEuclideanCLM (n := Fin (k + 1) × α) (𝕜 := ℝ)
          (subdiagShiftMatrix (k + 1) ℝ ⊗ₖ M) x‖ ^ 2
          = ∑ j : Fin k, ‖toEuclideanCLM (n := α) (𝕜 := ℝ) M
              (WithLp.toLp 2 (fun b ↦ x.ofLp (j.castSucc, b)))‖ ^ 2 := hnorm_lhs
      _ ≤ ∑ j : Fin k, ‖M‖ ^ 2 *
            ‖WithLp.toLp 2 (fun b ↦ x.ofLp (j.castSucc, b))‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h := (toEuclideanCLM (n := α) (𝕜 := ℝ) M).le_opNorm
            (WithLp.toLp 2 (fun b ↦ x.ofLp (j.castSucc, b)))
          rw [l2_opNorm_toEuclideanCLM] at h
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = ‖M‖ ^ 2 * ∑ j : Fin k, ‖WithLp.toLp 2 (fun b ↦ x.ofLp (j.castSucc, b))‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ ‖M‖ ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm_rhs (sq_nonneg _)
      _ = (‖M‖ * ‖x‖) ^ 2 := (mul_pow _ _ 2).symm

/-- **Isometry of Kronecker shifting for `2 ≤ m`**: `‖subdiagShiftMatrix m ℝ ⊗ₖ M‖ = ‖M‖`. -/
theorem l2_opNorm_subdiagShiftMatrix_kronecker {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : 2 ≤ m) (M : Matrix α α ℝ) :
    ‖subdiagShiftMatrix m ℝ ⊗ₖ M‖ = ‖M‖ := by
  refine le_antisymm (l2_opNorm_subdiagShiftMatrix_kronecker_le m M) ?_
  rw [← l2_opNorm_toEuclideanCLM (n := α) M]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  let j₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, hm⟩
  let x : EuclideanSpace ℝ (Fin m × α) :=
    WithLp.toLp 2 (fun p : Fin m × α ↦ if p.1 = j₀ then y.ofLp p.2 else 0)
  have hx : ‖x‖ = ‖y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg y)).mp ?_
    simp only [x, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have hmul (i : Fin m) (a : α) :
      ((subdiagShiftMatrix m ℝ ⊗ₖ M) *ᵥ x.ofLp) (i, a) =
        if i = i₁ then (M *ᵥ y.ofLp) a else 0 := by
    rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single j₀]
    · by_cases hi : i = i₁
      · subst hi; simp [i₁, j₀, x, mulVec, dotProduct]
      · have hne : (i : ℕ) ≠ (j₀ : ℕ) + 1 := fun h ↦ hi (Fin.ext h)
        simp [hi, hne]
    · intro j _ hj; simp [x, hj]
    · simp
  have hmap : ‖toEuclideanCLM (n := α) (𝕜 := ℝ) M y‖ =
      ‖toEuclideanCLM (n := Fin m × α) (𝕜 := ℝ) (subdiagShiftMatrix m ℝ ⊗ₖ M) x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanCLM, Fintype.sum_prod_type, hmul]
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  rw [hmap, ← hx, ← l2_opNorm_toEuclideanCLM (n := Fin m × α) (subdiagShiftMatrix m ℝ ⊗ₖ M)]
  exact (toEuclideanCLM (n := Fin m × α) (𝕜 := ℝ) (subdiagShiftMatrix m ℝ ⊗ₖ M)).le_opNorm x

/-- **Exact Euclidean operator norm of a multiple-shooting matrix perturbation**: for `2 ≤ m`,
varying only `Φ` changes `Matrix.lqrShootingMatrix` by `‖Φ₁ - Φ₂‖` in Euclidean operator norm.
-/
theorem l2_opNorm_lqrShootingMatrix_sub {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : 2 ≤ m) (B₀ B_T Φ₁ Φ₂ : Matrix α α ℝ) :
    ‖lqrShootingMatrix m B₀ B_T Φ₁ - lqrShootingMatrix m B₀ B_T Φ₂‖ = ‖Φ₁ - Φ₂‖ := by
  rw [lqrShootingMatrix_sub, norm_neg, l2_opNorm_subdiagShiftMatrix_kronecker hm]

end ShootingNorms

end ShootingMatrix

/-! ### 4. Riccati–Lyapunov Decoupling Transformation -/

section RiccatiLyapunovDecoupling

/-- The Riccati–Lyapunov decoupling transformation `S(W, P) = fromBlocks (1 - W * P) W (-P) 1`
mapping decoupled forward–backward coordinates to canonical state–costate coordinates. -/
def riccatiLyapunovTransform {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (W P : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks (1 - W * P) W (-P) 1

/-- Definitional formula for `Matrix.riccatiLyapunovTransform`. -/
theorem riccatiLyapunovTransform_def {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (W P : Matrix n n R) :
    riccatiLyapunovTransform W P = Matrix.fromBlocks (1 - W * P) W (-P) 1 := by rfl

@[simp, grind =]
theorem riccatiLyapunovTransform_apply {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (W P : Matrix n n R) (i j : n ⊕ n) :
    riccatiLyapunovTransform W P i j =
      Matrix.fromBlocks (1 - W * P) W (-P) 1 i j := by rfl

@[simp, grind =]
theorem riccatiLyapunovTransform_toBlocks₁₁ {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (W P : Matrix n n R) :
    (riccatiLyapunovTransform W P).toBlocks₁₁ = 1 - W * P := by rfl

@[simp, grind =]
theorem riccatiLyapunovTransform_toBlocks₁₂ {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (W P : Matrix n n R) :
    (riccatiLyapunovTransform W P).toBlocks₁₂ = W := by rfl

@[simp, grind =]
theorem riccatiLyapunovTransform_toBlocks₂₁ {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (W P : Matrix n n R) :
    (riccatiLyapunovTransform W P).toBlocks₂₁ = -P := by rfl

@[simp, grind =]
theorem riccatiLyapunovTransform_toBlocks₂₂ {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (W P : Matrix n n R) :
    (riccatiLyapunovTransform W P).toBlocks₂₂ = 1 := by rfl

/-- The exact ring-level inverse `S(W, P)⁻¹ = fromBlocks 1 (-W) P (1 - P * W)` of
`Matrix.riccatiLyapunovTransform W P`. -/
def riccatiLyapunovTransformInv {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (W P : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks 1 (-W) P (1 - P * W)

/-- Definitional formula for `Matrix.riccatiLyapunovTransformInv`. -/
theorem riccatiLyapunovTransformInv_def {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (W P : Matrix n n R) :
    riccatiLyapunovTransformInv W P = Matrix.fromBlocks 1 (-W) P (1 - P * W) := by rfl

@[simp, grind =]
theorem riccatiLyapunovTransformInv_apply {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (W P : Matrix n n R) (i j : n ⊕ n) :
    riccatiLyapunovTransformInv W P i j =
      Matrix.fromBlocks 1 (-W) P (1 - P * W) i j := by rfl

@[simp, grind =]
theorem riccatiLyapunovTransformInv_toBlocks₁₁ {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (W P : Matrix n n R) :
    (riccatiLyapunovTransformInv W P).toBlocks₁₁ = 1 := by rfl

@[simp, grind =]
theorem riccatiLyapunovTransformInv_toBlocks₁₂ {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (W P : Matrix n n R) :
    (riccatiLyapunovTransformInv W P).toBlocks₁₂ = -W := by rfl

@[simp, grind =]
theorem riccatiLyapunovTransformInv_toBlocks₂₁ {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (W P : Matrix n n R) :
    (riccatiLyapunovTransformInv W P).toBlocks₂₁ = P := by rfl

@[simp, grind =]
theorem riccatiLyapunovTransformInv_toBlocks₂₂ {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (W P : Matrix n n R) :
    (riccatiLyapunovTransformInv W P).toBlocks₂₂ = 1 - P * W := by rfl

/-- Triangular LDU-type factorization of `Matrix.riccatiLyapunovTransform`:
`riccatiLyapunovTransform W P = fromBlocks 1 W 0 1 * fromBlocks 1 0 (-P) 1`. -/
theorem riccatiLyapunovTransform_eq_mul {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (W P : Matrix n n R) :
    riccatiLyapunovTransform W P =
      Matrix.fromBlocks 1 W 0 1 * Matrix.fromBlocks 1 0 (-P) 1 := by
  rw [riccatiLyapunovTransform_def, fromBlocks_multiply]
  congr 1 <;> noncomm_ring

/-- Triangular LDU-type factorization of `Matrix.riccatiLyapunovTransformInv`:
`riccatiLyapunovTransformInv W P = fromBlocks 1 0 P 1 * fromBlocks 1 (-W) 0 1`. -/
theorem riccatiLyapunovTransformInv_eq_mul {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (W P : Matrix n n R) :
    riccatiLyapunovTransformInv W P =
      Matrix.fromBlocks 1 0 P 1 * Matrix.fromBlocks 1 (-W) 0 1 := by
  rw [riccatiLyapunovTransformInv_def, fromBlocks_multiply]
  congr 1 <;> noncomm_ring

/-- Right-inverse identity over an arbitrary ring `R` without invertibility assumptions. -/
theorem riccatiLyapunovTransform_mul_inv {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (W P : Matrix n n R) :
    riccatiLyapunovTransform W P * riccatiLyapunovTransformInv W P = 1 := by
  rw [riccatiLyapunovTransform_def, riccatiLyapunovTransformInv_def, fromBlocks_multiply,
    ← fromBlocks_one]
  congr 1 <;> noncomm_ring

/-- Left-inverse identity over an arbitrary ring `R` without invertibility assumptions. -/
theorem inv_mul_riccatiLyapunovTransform {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (W P : Matrix n n R) :
    riccatiLyapunovTransformInv W P * riccatiLyapunovTransform W P = 1 := by
  rw [riccatiLyapunovTransformInv_def, riccatiLyapunovTransform_def, fromBlocks_multiply,
    ← fromBlocks_one]
  congr 1 <;> noncomm_ring

/-- Invertibility of `Matrix.riccatiLyapunovTransform W P` over any ring `R`. -/
theorem isUnit_riccatiLyapunovTransform {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (W P : Matrix n n R) :
    IsUnit (riccatiLyapunovTransform W P) :=
  ⟨⟨riccatiLyapunovTransform W P, riccatiLyapunovTransformInv W P,
    riccatiLyapunovTransform_mul_inv W P, inv_mul_riccatiLyapunovTransform W P⟩, rfl⟩

/-- Explicit formula for `(Matrix.riccatiLyapunovTransform W P)⁻¹` over any commutative ring `R`.
-/
theorem riccatiLyapunovTransform_inv_eq {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (W P : Matrix n n R) :
    (riccatiLyapunovTransform W P)⁻¹ = riccatiLyapunovTransformInv W P :=
  Matrix.inv_eq_right_inv (riccatiLyapunovTransform_mul_inv W P)

/-- Matrix form of initial boundary decoupling at `W₀ = 0`:
`lqrBoundaryInitial n R * riccatiLyapunovTransformInv 0 P₀ = lqrBoundaryInitial n R`. -/
theorem lqrBoundaryInitial_mul_riccatiLyapunovTransformInv {n R : Type*} [Ring R] [Fintype n]
    [DecidableEq n] (P₀ : Matrix n n R) :
    lqrBoundaryInitial n R * riccatiLyapunovTransformInv (0 : Matrix n n R) P₀ =
      lqrBoundaryInitial n R := by
  rw [lqrBoundaryInitial_def, riccatiLyapunovTransformInv_def, fromBlocks_multiply]
  simp

/-- Matrix form of terminal boundary decoupling at `P_T = G`:
`lqrBoundaryTerminal G * riccatiLyapunovTransformInv W_T G = fromBlocks 0 0 0 1`. -/
theorem lqrBoundaryTerminal_mul_riccatiLyapunovTransformInv {n R : Type*} [Ring R] [Fintype n]
    [DecidableEq n] (W_T G : Matrix n n R) :
    lqrBoundaryTerminal G * riccatiLyapunovTransformInv W_T G = Matrix.fromBlocks 0 0 0 1 := by
  rw [lqrBoundaryTerminal_def, riccatiLyapunovTransformInv_def, fromBlocks_multiply]
  congr 1 <;> noncomm_ring

/-- **Endpoint boundary-decoupling identity**: with `W₀ = 0` at the initial point and `P_T = G`
at the terminal point, the two-point boundary linear functional decouples directly into
`Sum.elim v₀ z_T`. -/
theorem lqrBoundaryInitial_mul_inv_add_lqrBoundaryTerminal_mul_inv {n R : Type*} [Ring R]
    [Fintype n] [DecidableEq n] (P₀ W_T G : Matrix n n R) (v₀ z₀ v_T z_T : n → R) :
    (lqrBoundaryInitial n R * riccatiLyapunovTransformInv 0 P₀) *ᵥ Sum.elim v₀ z₀ +
        (lqrBoundaryTerminal G * riccatiLyapunovTransformInv W_T G) *ᵥ Sum.elim v_T z_T =
      Sum.elim v₀ z_T := by
  rw [lqrBoundaryInitial_mul_riccatiLyapunovTransformInv,
    lqrBoundaryTerminal_mul_riccatiLyapunovTransformInv, lqrBoundaryInitial_def,
    fromBlocks_mulVec, fromBlocks_mulVec]
  ext (i | i) <;> simp

/-- Vector-associative variant of
`Matrix.lqrBoundaryInitial_mul_inv_add_lqrBoundaryTerminal_mul_inv`. -/
theorem lqrBoundaryInitial_mulVec_inv_add_lqrBoundaryTerminal_mulVec_inv {n R : Type*} [Ring R]
    [Fintype n] [DecidableEq n] (P₀ W_T G : Matrix n n R) (v₀ z₀ v_T z_T : n → R) :
    lqrBoundaryInitial n R *ᵥ (riccatiLyapunovTransformInv 0 P₀ *ᵥ Sum.elim v₀ z₀) +
        lqrBoundaryTerminal G *ᵥ (riccatiLyapunovTransformInv W_T G *ᵥ Sum.elim v_T z_T) =
      Sum.elim v₀ z_T := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  exact lqrBoundaryInitial_mul_inv_add_lqrBoundaryTerminal_mul_inv P₀ W_T G v₀ z₀ v_T z_T

section DecouplingNorms

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_fromBlocks_zero_right_zero_zero_le {n : Type*} [Fintype n]
    [DecidableEq n] (B : Matrix n n ℝ) :
    ‖Matrix.fromBlocks (0 : Matrix n n ℝ) B (0 : Matrix n n ℝ) (0 : Matrix n n ℝ)‖ ≤ ‖B‖ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg B) (norm_nonneg x))).mp ?_
  let xr : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ x.ofLp (Sum.inr j))
  have hnorm : ‖toEuclideanCLM (n := n ⊕ n) (𝕜 := ℝ) (fromBlocks 0 B 0 0) x‖ ^ 2 =
      ‖toEuclideanCLM (n := n) (𝕜 := ℝ) B xr‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanCLM, fromBlocks_mulVec,
      Fintype.sum_sum_type, Matrix.zero_mulVec, zero_add, add_zero, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Real.norm_eq_abs, sq_abs]
    rfl
  have hxr : ‖xr‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hB := (toEuclideanCLM (n := n) (𝕜 := ℝ) B).le_opNorm xr
  rw [l2_opNorm_toEuclideanCLM] at hB
  calc
    ‖toEuclideanCLM (n := n ⊕ n) (𝕜 := ℝ) (fromBlocks 0 B 0 0) x‖ ^ 2
        = ‖toEuclideanCLM (n := n) (𝕜 := ℝ) B xr‖ ^ 2 := hnorm
    _ ≤ (‖B‖ * ‖xr‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB 2
    _ = ‖B‖ ^ 2 * ‖xr‖ ^ 2 := mul_pow _ _ 2
    _ ≤ ‖B‖ ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hxr (sq_nonneg _)
    _ = (‖B‖ * ‖x‖) ^ 2 := (mul_pow _ _ 2).symm

private lemma l2_opNorm_fromBlocks_zero_zero_left_zero_le {n : Type*} [Fintype n]
    [DecidableEq n] (C : Matrix n n ℝ) :
    ‖Matrix.fromBlocks (0 : Matrix n n ℝ) (0 : Matrix n n ℝ) C (0 : Matrix n n ℝ)‖ ≤ ‖C‖ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg C) (norm_nonneg x))).mp ?_
  let xl : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ x.ofLp (Sum.inl j))
  have hnorm : ‖toEuclideanCLM (n := n ⊕ n) (𝕜 := ℝ) (fromBlocks 0 0 C 0) x‖ ^ 2 =
      ‖toEuclideanCLM (n := n) (𝕜 := ℝ) C xl‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanCLM, fromBlocks_mulVec,
      Fintype.sum_sum_type, Matrix.zero_mulVec, zero_add, add_zero, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Real.norm_eq_abs, sq_abs]
    rfl
  have hxl : ‖xl‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hC := (toEuclideanCLM (n := n) (𝕜 := ℝ) C).le_opNorm xl
  rw [l2_opNorm_toEuclideanCLM] at hC
  calc
    ‖toEuclideanCLM (n := n ⊕ n) (𝕜 := ℝ) (fromBlocks 0 0 C 0) x‖ ^ 2
        = ‖toEuclideanCLM (n := n) (𝕜 := ℝ) C xl‖ ^ 2 := hnorm
    _ ≤ (‖C‖ * ‖xl‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hC 2
    _ = ‖C‖ ^ 2 * ‖xl‖ ^ 2 := mul_pow _ _ 2
    _ ≤ ‖C‖ ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hxl (sq_nonneg _)
    _ = (‖C‖ * ‖x‖) ^ 2 := (mul_pow _ _ 2).symm

private lemma l2_opNorm_fromBlocks_one_right_zero_one_le {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) :
    ‖Matrix.fromBlocks (1 : Matrix n n ℝ) B (0 : Matrix n n ℝ) (1 : Matrix n n ℝ)‖ ≤ 1 + ‖B‖ := by
  have heq : Matrix.fromBlocks (1 : Matrix n n ℝ) B 0 1 =
      (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) + Matrix.fromBlocks 0 B 0 0 := by
    rw [← fromBlocks_one, fromBlocks_add]; simp
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add Matrix.l2_opNorm_one_le
    (l2_opNorm_fromBlocks_zero_right_zero_zero_le B))

private lemma l2_opNorm_fromBlocks_one_zero_left_one_le {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ) :
    ‖Matrix.fromBlocks (1 : Matrix n n ℝ) (0 : Matrix n n ℝ) C (1 : Matrix n n ℝ)‖ ≤ 1 + ‖C‖ := by
  have heq : Matrix.fromBlocks (1 : Matrix n n ℝ) 0 C 1 =
      (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) + Matrix.fromBlocks 0 0 C 0 := by
    rw [← fromBlocks_one, fromBlocks_add]; simp
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add Matrix.l2_opNorm_one_le
    (l2_opNorm_fromBlocks_zero_zero_left_zero_le C))

/-- **Euclidean operator-norm bound for `Matrix.riccatiLyapunovTransform`**:
`‖riccatiLyapunovTransform W P‖ ≤ (1 + ‖W‖) * (1 + ‖P‖)`. -/
theorem l2_opNorm_riccatiLyapunovTransform_le {n : Type*} [Fintype n] [DecidableEq n]
    (W P : Matrix n n ℝ) :
    ‖riccatiLyapunovTransform W P‖ ≤ (1 + ‖W‖) * (1 + ‖P‖) := by
  rw [riccatiLyapunovTransform_eq_mul]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  have h1 := l2_opNorm_fromBlocks_one_right_zero_one_le W
  have h2 := l2_opNorm_fromBlocks_one_zero_left_one_le (-P)
  rw [norm_neg] at h2
  exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

/-- **Euclidean operator-norm bound for `Matrix.riccatiLyapunovTransformInv`**:
`‖riccatiLyapunovTransformInv W P‖ ≤ (1 + ‖W‖) * (1 + ‖P‖)`. -/
theorem l2_opNorm_riccatiLyapunovTransformInv_le {n : Type*} [Fintype n] [DecidableEq n]
    (W P : Matrix n n ℝ) :
    ‖riccatiLyapunovTransformInv W P‖ ≤ (1 + ‖W‖) * (1 + ‖P‖) := by
  rw [riccatiLyapunovTransformInv_eq_mul]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  have h1 := l2_opNorm_fromBlocks_one_zero_left_one_le P
  have h2 := l2_opNorm_fromBlocks_one_right_zero_one_le (-W)
  rw [norm_neg] at h2
  rw [mul_comm (1 + ‖W‖) (1 + ‖P‖)]
  exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

end DecouplingNorms

end RiccatiLyapunovDecoupling

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- **Concrete `Fin 1` Hamiltonian shooting non-vacuity witness**: for `A = B = R = Q = I₁`,
`H = lqrHamiltonian A B R Q` is nonzero and infinitesimally symplectic, `exp (t • H)` lies in
`symplecticGroup (Fin 1) ℝ`, `‖lqrBoundaryTerminal G‖ ^ 2 = 1 + ‖G‖ ^ 2 = 5` for `G = 2 • I₁`,
and the `m = 3` multiple-shooting perturbation norm equals `‖Φ₁ - Φ₂‖ = 2`. -/
theorem hamiltonianShooting_fin1_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let RMat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let H := lqrHamiltonian A B RMat Q
    let G : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let Φ₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let Φ₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      (-1 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    H ≠ 0 ∧ Hᵀ * Matrix.J (Fin 1) ℝ + Matrix.J (Fin 1) ℝ * H = 0 ∧
      (∀ t : ℝ, NormedSpace.exp (t • H) ∈ Matrix.symplecticGroup (Fin 1) ℝ) ∧
      ‖lqrBoundaryTerminal G‖ ^ 2 = 1 + ‖G‖ ^ 2 ∧ ‖lqrBoundaryTerminal G‖ ^ 2 = 5 ∧
      ‖lqrShootingMatrix 3 (lqrBoundaryInitial (Fin 1) ℝ) (lqrBoundaryTerminal G) Φ₁ -
        lqrShootingMatrix 3 (lqrBoundaryInitial (Fin 1) ℝ) (lqrBoundaryTerminal G) Φ₂‖ = 2 := by
  intro A B RMat Q H G Φ₁ Φ₂
  have hH_ne : H ≠ 0 := by
    intro h0
    have h00 := congr_fun₂ h0 (Sum.inl 0) (Sum.inl 0)
    simp [H, A] at h00
  have hH_symp : Hᵀ * Matrix.J (Fin 1) ℝ + Matrix.J (Fin 1) ℝ * H = 0 :=
    isInfinitesimallySymplectic_lqrHamiltonian A B isSymm_one isSymm_one
  have hexp : ∀ t : ℝ, NormedSpace.exp (t • H) ∈ Matrix.symplecticGroup (Fin 1) ℝ :=
    exp_smul_lqrHamiltonian_mem_symplecticGroup A B isSymm_one isSymm_one
  have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 :=
    le_antisymm Matrix.l2_opNorm_one_le
      (by simp)
  have hG_norm : ‖G‖ = 2 := by
    simp only [G, norm_smul, h1, Real.norm_ofNat, mul_one]
  have hBT_sq : ‖lqrBoundaryTerminal G‖ ^ 2 = 1 + ‖G‖ ^ 2 :=
    l2_opNorm_lqrBoundaryTerminal_sq G
  have hBT_val : ‖lqrBoundaryTerminal G‖ ^ 2 = 5 := by
    rw [hBT_sq, hG_norm]; norm_num
  have h1sum : ‖(1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)‖ = 1 :=
    le_antisymm Matrix.l2_opNorm_one_le (by
      simp)
  have hshoot :
      ‖lqrShootingMatrix 3 (lqrBoundaryInitial (Fin 1) ℝ) (lqrBoundaryTerminal G) Φ₁ -
        lqrShootingMatrix 3 (lqrBoundaryInitial (Fin 1) ℝ) (lqrBoundaryTerminal G) Φ₂‖ = 2 := by
    rw [l2_opNorm_lqrShootingMatrix_sub (by norm_num : 2 ≤ 3)]
    have hdiff : Φ₁ - Φ₂ = (2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
      simp only [Φ₁, Φ₂, sub_eq_add_neg, neg_smul, neg_neg, one_smul]
      rw [← two_smul ℝ (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)]
    rw [hdiff, norm_smul, h1sum, Real.norm_ofNat, mul_one]
  exact ⟨hH_ne, hH_symp, hexp, hBT_sq, hBT_val, hshoot⟩

/-- **Sharpness witness at `m = 1` for `Matrix.l2_opNorm_subdiagShiftMatrix` and
`Matrix.l2_opNorm_lqrShootingMatrix_sub`**: at `m = 1`, `subdiagShiftMatrix 1 ℝ = 0` with operator
norm `0 ≠ 1`, and the multiple-shooting matrix difference vanishes identically even for distinct
transition matrices `Φ₁ ≠ Φ₂`. -/
theorem subdiagShiftMatrix_one_sharpness :
    let B₀ := lqrBoundaryInitial (Fin 1) ℝ
    let B_T := lqrBoundaryTerminal (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let Φ₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let Φ₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 0
    subdiagShiftMatrix 1 ℝ = 0 ∧ ‖subdiagShiftMatrix 1 ℝ‖ = 0 ∧
      ‖subdiagShiftMatrix 1 ℝ‖ ≠ 1 ∧ Φ₁ ≠ Φ₂ ∧
      lqrShootingMatrix 1 B₀ B_T Φ₁ - lqrShootingMatrix 1 B₀ B_T Φ₂ = 0 ∧
      ‖lqrShootingMatrix 1 B₀ B_T Φ₁ - lqrShootingMatrix 1 B₀ B_T Φ₂‖ = 0 ∧
      ‖lqrShootingMatrix 1 B₀ B_T Φ₁ - lqrShootingMatrix 1 B₀ B_T Φ₂‖ ≠ ‖Φ₁ - Φ₂‖ := by
  intro B₀ B_T Φ₁ Φ₂
  have hS : subdiagShiftMatrix 1 ℝ = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp
  have hSnorm : ‖subdiagShiftMatrix 1 ℝ‖ = 0 := by rw [hS, norm_zero]
  have hΦ_ne : Φ₁ ≠ Φ₂ := by
    intro h
    have h00 := congr_fun₂ h (Sum.inl 0) (Sum.inl 0)
    simp [Φ₁, Φ₂] at h00
  have hdiff0 : lqrShootingMatrix 1 B₀ B_T Φ₁ - lqrShootingMatrix 1 B₀ B_T Φ₂ = 0 := by
    rw [lqrShootingMatrix_sub, hS, Matrix.zero_kronecker, neg_zero]
  have hdiff_norm :
      ‖lqrShootingMatrix 1 B₀ B_T Φ₁ - lqrShootingMatrix 1 B₀ B_T Φ₂‖ = 0 := by
    rw [hdiff0, norm_zero]
  have hΦnorm : ‖Φ₁ - Φ₂‖ = 1 := by
    rw [sub_zero]
    exact le_antisymm Matrix.l2_opNorm_one_le (by
      simp [Φ₁])
  exact ⟨hS, hSnorm, by rw [hSnorm]; norm_num, hΦ_ne, hdiff0, hdiff_norm,
    by rw [hdiff_norm, hΦnorm]; norm_num⟩

/-- **Non-commuting `Fin 2` Riccati–Lyapunov decoupling witness**: for non-commuting matrices
`W * P ≠ P * W`, `riccatiLyapunovTransform W P` and `riccatiLyapunovTransformInv W P` are exact
two-sided inverses satisfying the norm bound and endpoint boundary decoupling. -/
theorem riccatiLyapunovTransform_fin2_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
    let G : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let v₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else -1
    let z₀ : Fin 2 → ℝ := fun _ ↦ 2
    let v_T : Fin 2 → ℝ := fun _ ↦ 5
    let z_T : Fin 2 → ℝ := fun i ↦ if i = 0 then -4 else 7
    Nontrivial (Fin 2) ∧ W * P ≠ P * W ∧
      riccatiLyapunovTransform W P * riccatiLyapunovTransformInv W P = 1 ∧
      riccatiLyapunovTransformInv W P * riccatiLyapunovTransform W P = 1 ∧
      ‖riccatiLyapunovTransform W P‖ ≤ (1 + ‖W‖) * (1 + ‖P‖) ∧
      (lqrBoundaryInitial (Fin 2) ℝ * riccatiLyapunovTransformInv 0 P) *ᵥ Sum.elim v₀ z₀ +
        (lqrBoundaryTerminal G * riccatiLyapunovTransformInv W G) *ᵥ Sum.elim v_T z_T =
        Sum.elim v₀ z_T := by
  intro W P G v₀ z₀ v_T z_T
  have hnc : W * P ≠ P * W := by
    intro h
    have h01 := congr_fun₂ h 0 1
    simp [W, P, Matrix.mul_apply] at h01
  exact ⟨inferInstance, hnc, riccatiLyapunovTransform_mul_inv W P,
    inv_mul_riccatiLyapunovTransform W P, l2_opNorm_riccatiLyapunovTransform_le W P,
    lqrBoundaryInitial_mul_inv_add_lqrBoundaryTerminal_mul_inv P W G v₀ z₀ v_T z_T⟩

end Witnesses

end Matrix

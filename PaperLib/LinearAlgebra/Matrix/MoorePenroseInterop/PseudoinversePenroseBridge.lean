module

public import PaperLib.LinearAlgebra.Matrix.AdjugateGcd
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Moore–Penrose Pseudoinverse Interoperability and Adjugate–Denominator Bridge

This module establishes a cross-stack interoperability layer for Moore–Penrose pseudoinverses
across `Mathlib`, `TauCeti`, and `PaperLib`, proved entirely under standard Lean axioms:

1. **Cross-stack Penrose bridge**: equivalence between the four matrix Penrose equations,
   `Matrix.IsMoorePenroseInverse`, `Matrix.pinv`, and `TauCeti`'s SVD-based
   `LinearMap.IsMoorePenroseInverse` / `LinearMap.moorePenroseInverse` via
   `Matrix.toEuclideanLin`, together with uniqueness, involutivity, adjoint/conjugate-transpose,
   scalar multiplication, and unitary equivariance laws.
2. **Orthogonal range and coimage projections**: identification of `A ∘ₗ A.moorePenroseInverse`
   with the orthogonal projection onto `LinearMap.range A` and `A.moorePenroseInverse ∘ₗ A` with
   the orthogonal projection onto `(LinearMap.ker A)ᗮ`, plus range/kernel dualities and matrix
   counterparts.
3. **Minimum-norm least-squares optimality**: residual orthogonality, Pythagorean residual
   decomposition, equivalence with the normal equations `A† A x = A† y`, minimum-norm Pythagorean
   decomposition, and unique characterization of the minimum-norm least-squares solution.
4. **Invertible reduction and `AdjugateGcd` denominator bridge**: reduction of `A.pinv` and
   `A.toEuclideanLin.moorePenroseInverse` to `A⁻¹ = A.det⁻¹ • A.adjugate`, factorization of
   `(N.map Int.cast).pinv` for nonsingular integer matrices `N` via `N.adjugateGcd` and the
   primitive integer adjugate quotient `primitiveAdjugate N`, and equivalence between cyclic
   cokernel `(n → ℤ) ⧸ range N.mulVecLin` and primitivity of the scaled-pseudoinverse numerator.
5. **Full-column-rank and full-row-rank Gram formulas**: operator-level and matrix-level Gram
   formulas `A⁺ = (A† A)⁻¹ A†` and `A⁺ = A† (A A†)⁻¹`.
6. **Concrete non-degenerate witnesses**: explicit rank-1, rectangular `3 × 2` full-column-rank,
   and `2 × 2` integer matrices illustrating every bridge theorem.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace LinearAlgebra.MoorePenroseInterop

private theorem toEuclideanLin_mul_eq {𝕜 l m n : Type*} [RCLike 𝕜]
    [Finite l] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  let _ := Fintype.ofFinite l
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal (m := l) (n := n),
    Matrix.toEuclideanLin_eq_toLin_orthonormal (m := l) (n := m),
    Matrix.toEuclideanLin_eq_toLin_orthonormal (m := m) (n := n)]
  exact Matrix.toLin_mul (EuclideanSpace.basisFun n 𝕜).toBasis
    (EuclideanSpace.basisFun m 𝕜).toBasis (EuclideanSpace.basisFun l 𝕜).toBasis A B

private theorem toEuclideanLin_apply_ofLp {𝕜 m n : Type*} [RCLike 𝕜]
    [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := by
  let _ := Fintype.ofFinite m
  classical
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply]
  simp [EuclideanSpace.basisFun_apply, Pi.single_apply, Matrix.mulVec, dotProduct]

private theorem starProjection_congr_submodule {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {S T : Submodule 𝕜 E} [S.HasOrthogonalProjection] [T.HasOrthogonalProjection] (h : S = T) :
    (S.starProjection : E →ₗ[𝕜] E) = (T.starProjection : E →ₗ[𝕜] E) := by
  subst h
  congr!

private theorem adjugate_ne_zero_of_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {N : Matrix n n ℤ} (hN : N.det ≠ 0) : N.adjugate ≠ 0 := by
  intro hadj0
  have hmul : N * N.adjugate = N.det • (1 : Matrix n n ℤ) := Matrix.mul_adjugate N
  rw [hadj0, Matrix.mul_zero] at hmul
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hentry := congrFun (congrFun hmul i₀) i₀
  simp at hentry
  exact hN hentry.symm

/-! ### Section 1: Cross-stack Penrose bridge and algebraic laws -/

section PenroseBridge

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The four matrix Penrose equations hold for `(A, B)` if and only if `B.toEuclideanLin` is a
Moore–Penrose inverse of `A.toEuclideanLin`. -/
theorem satisfiesPenroseEquations_iff (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) :
    (A * B * A = A ∧ B * A * B = B ∧ (A * B).IsHermitian ∧ (B * A).IsHermitian) ↔
      A.toEuclideanLin.IsMoorePenroseInverse B.toEuclideanLin := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose h₁ h₂ h₃ h₄
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Matrix.toEuclideanLin.injective
      simpa [toEuclideanLin_mul_eq, LinearMap.comp_assoc] using h.comp_comp_self
    · apply Matrix.toEuclideanLin.injective
      simpa [toEuclideanLin_mul_eq, LinearMap.comp_assoc] using h.comp_comp_self'
    · rw [← Matrix.isSymmetric_toEuclideanLin_iff, toEuclideanLin_mul_eq]
      exact h.isSymmetric_comp
    · rw [← Matrix.isSymmetric_toEuclideanLin_iff, toEuclideanLin_mul_eq]
      exact h.isSymmetric_comp'

/-- `Matrix.IsMoorePenroseInverse` is equivalent to `LinearMap.IsMoorePenroseInverse` on the
associated Euclidean linear maps. -/
theorem isMoorePenroseInverse_matrix_iff_toEuclideanLin (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) :
    A.IsMoorePenroseInverse B ↔
      A.toEuclideanLin.IsMoorePenroseInverse B.toEuclideanLin := by
  rw [Matrix.isMoorePenroseInverse_iff, satisfiesPenroseEquations_iff]

/-- Equality with `Matrix.pinv` is equivalent to `LinearMap.IsMoorePenroseInverse` on
`toEuclideanLin`. -/
theorem eq_pinv_iff_isMoorePenroseInverse_toEuclideanLin (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) :
    B = A.pinv ↔ A.toEuclideanLin.IsMoorePenroseInverse B.toEuclideanLin := by
  rw [Matrix.eq_pinv_iff_isMoorePenroseInverse, isMoorePenroseInverse_matrix_iff_toEuclideanLin]

/-- Bridging `PaperLib`'s `Matrix.pinv` with `TauCeti`'s SVD-based
`LinearMap.moorePenroseInverse`: `(A.pinv).toEuclideanLin = (A.toEuclideanLin).moorePenroseInverse`.
-/
@[simp]
theorem toEuclideanLin_pinv_eq_moorePenroseInverse (A : Matrix m n 𝕜) :
    A.pinv.toEuclideanLin = A.toEuclideanLin.moorePenroseInverse := by
  have h : A.toEuclideanLin.IsMoorePenroseInverse A.pinv.toEuclideanLin :=
    (isMoorePenroseInverse_matrix_iff_toEuclideanLin A A.pinv).mp
      (Matrix.isMoorePenroseInverse_pinv A)
  exact (A.toEuclideanLin.isMoorePenroseInverse_iff_eq_moorePenroseInverse).mp h

/-- A matrix `B` satisfies `B.toEuclideanLin = A.toEuclideanLin.moorePenroseInverse` if and only
if `B = A.pinv`. -/
theorem toEuclideanLin_eq_moorePenroseInverse_iff (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) :
    B.toEuclideanLin = A.toEuclideanLin.moorePenroseInverse ↔ B = A.pinv := by
  rw [← toEuclideanLin_pinv_eq_moorePenroseInverse A, Matrix.toEuclideanLin.injective.eq_iff]

end PenroseBridge

section OperatorAlgebra

variable {𝕜 E F G D : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [NormedAddCommGroup D] [InnerProductSpace 𝕜 D] [FiniteDimensional 𝕜 D]

/-- The four operator-level Penrose equations for `LinearMap.moorePenroseInverse`. -/
theorem moorePenroseInverse_penrose_equations (A : E →ₗ[𝕜] F) :
    A ∘ₗ A.moorePenroseInverse ∘ₗ A = A ∧
      A.moorePenroseInverse ∘ₗ A ∘ₗ A.moorePenroseInverse = A.moorePenroseInverse ∧
      (A ∘ₗ A.moorePenroseInverse).IsSymmetric ∧
      (A.moorePenroseInverse ∘ₗ A).IsSymmetric := by
  have h := A.isMoorePenroseInverse_moorePenroseInverse
  exact ⟨h.comp_comp_self, h.comp_comp_self', h.isSymmetric_comp, h.isSymmetric_comp'⟩

/-- Existence and uniqueness of the operator Moore–Penrose inverse. -/
theorem existsUnique_isMoorePenroseInverse_linearMap (A : E →ₗ[𝕜] F) :
    ∃! B : F →ₗ[𝕜] E, A.IsMoorePenroseInverse B :=
  ⟨A.moorePenroseInverse, A.isMoorePenroseInverse_moorePenroseInverse,
    fun _ hB ↦ (A.isMoorePenroseInverse_iff_eq_moorePenroseInverse).mp hB⟩

/-- Involutivity of the operator Moore–Penrose inverse. -/
theorem moorePenroseInverse_involutive (A : E →ₗ[𝕜] F) :
    A.moorePenroseInverse.moorePenroseInverse = A :=
  A.moorePenroseInverse_moorePenroseInverse

/-- Adjoint equivariance of the operator Moore–Penrose inverse. -/
theorem moorePenroseInverse_adjoint_eq (A : E →ₗ[𝕜] F) :
    A.adjoint.moorePenroseInverse = A.moorePenroseInverse.adjoint :=
  A.moorePenroseInverse_adjoint

/-- Scalar multiplication law for `LinearMap.moorePenroseInverse`: `(c • A)⁺ = c⁻¹ • A⁺`. -/
theorem moorePenroseInverse_smul (c : 𝕜) (A : E →ₗ[𝕜] F) :
    (c • A).moorePenroseInverse = c⁻¹ • A.moorePenroseInverse := by
  by_cases hc : c = 0
  · subst hc
    simp [LinearMap.moorePenroseInverse_zero]
  · symm
    rw [← (c • A).isMoorePenroseInverse_iff_eq_moorePenroseInverse]
    have h := A.isMoorePenroseInverse_moorePenroseInverse
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext x
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul]
      rw [mul_inv_cancel₀ hc, one_mul, h.apply_apply_apply]
    · ext y
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul]
      rw [inv_mul_cancel₀ hc, one_mul, h.apply_apply_apply']
    · intro x y
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul,
        inv_mul_cancel₀ hc, one_smul]
      exact h.isSymmetric_comp x y
    · intro x y
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul,
        mul_inv_cancel₀ hc, one_smul]
      exact h.isSymmetric_comp' x y

/-- The left product `A⁺ A` equals `A† (A⁺)†`. -/
theorem moorePenroseInverse_comp_self_eq_adjoint (A : E →ₗ[𝕜] F) :
    A.moorePenroseInverse ∘ₗ A = A.adjoint ∘ₗ A.moorePenroseInverse.adjoint := by
  have hadj : (A.moorePenroseInverse ∘ₗ A).adjoint = A.moorePenroseInverse ∘ₗ A :=
    LinearMap.IsSymmetric.adjoint_eq A.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp'
  rw [LinearMap.adjoint_comp] at hadj
  exact hadj.symm

/-- The right product `A A⁺` equals `(A⁺)† A†`. -/
theorem self_comp_moorePenroseInverse_eq_adjoint (A : E →ₗ[𝕜] F) :
    A ∘ₗ A.moorePenroseInverse = A.moorePenroseInverse.adjoint ∘ₗ A.adjoint := by
  have hadj : (A ∘ₗ A.moorePenroseInverse).adjoint = A ∘ₗ A.moorePenroseInverse :=
    LinearMap.IsSymmetric.adjoint_eq A.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp
  rw [LinearMap.adjoint_comp] at hadj
  exact hadj.symm

/-- Unitary (linear isometry equivalence) equivariance of `LinearMap.moorePenroseInverse`. -/
theorem moorePenroseInverse_linearIsometryEquiv_comp
    (U : F ≃ₗᵢ[𝕜] G) (A : E →ₗ[𝕜] F) (V : D ≃ₗᵢ[𝕜] E) :
    (U.toLinearMap ∘ₗ A ∘ₗ V.toLinearMap).moorePenroseInverse =
      V.symm.toLinearMap ∘ₗ A.moorePenroseInverse ∘ₗ U.symm.toLinearMap := by
  symm
  rw [← (U.toLinearMap ∘ₗ A ∘ₗ V.toLinearMap).isMoorePenroseInverse_iff_eq_moorePenroseInverse]
  have h := A.isMoorePenroseInverse_moorePenroseInverse
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    simp [h.apply_apply_apply]
  · ext y
    simp [h.apply_apply_apply']
  · intro x y
    change ⟪U (A (V (V.symm (A.moorePenroseInverse (U.symm x))))), y⟫_𝕜 =
      ⟪x, U (A (V (V.symm (A.moorePenroseInverse (U.symm y)))))⟫_𝕜
    simp only [V.apply_symm_apply]
    rw [← U.symm.inner_map_map, U.symm_apply_apply]
    conv_rhs => rw [← U.symm.inner_map_map, U.symm_apply_apply]
    simpa [LinearMap.comp_apply] using h.isSymmetric_comp (U.symm x) (U.symm y)
  · intro x y
    change ⟪V.symm (A.moorePenroseInverse (U.symm (U (A (V x))))), y⟫_𝕜 =
      ⟪x, V.symm (A.moorePenroseInverse (U.symm (U (A (V y)))))⟫_𝕜
    simp only [U.symm_apply_apply]
    rw [← V.inner_map_map, V.apply_symm_apply]
    conv_rhs => rw [← V.inner_map_map, V.apply_symm_apply]
    simpa [LinearMap.comp_apply] using h.isSymmetric_comp' (V x) (V y)

end OperatorAlgebra

section MatrixAlgebra

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Scalar multiplication law for `Matrix.pinv`: `(c • A).pinv = c⁻¹ • A.pinv`. -/
theorem pinv_smul (c : 𝕜) (A : Matrix m n 𝕜) :
    (c • A).pinv = c⁻¹ • A.pinv := by
  classical
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_pinv_eq_moorePenroseInverse, map_smul, map_smul,
    moorePenroseInverse_smul, toEuclideanLin_pinv_eq_moorePenroseInverse]

/-- Involutivity of `Matrix.pinv`. -/
theorem pinv_involutive (A : Matrix m n 𝕜) : A.pinv.pinv = A :=
  Matrix.pinv_pinv A

/-- Conjugate-transpose equivariance of `Matrix.pinv`. -/
theorem pinv_conjTranspose_eq (A : Matrix m n 𝕜) : Aᴴ.pinv = A.pinvᴴ :=
  Matrix.pinv_conjTranspose A

/-- The left matrix product `A.pinv * A` equals `Aᴴ * A.pinvᴴ`. -/
theorem pinv_mul_self_eq_conjTranspose (A : Matrix m n 𝕜) :
    A.pinv * A = Aᴴ * A.pinvᴴ := by
  have h := (Matrix.isHermitian_pinv_mul A).eq
  simpa [Matrix.conjTranspose_mul] using h.symm

/-- The right matrix product `A * A.pinv` equals `A.pinvᴴ * Aᴴ`. -/
theorem self_mul_pinv_eq_conjTranspose (A : Matrix m n 𝕜) :
    A * A.pinv = A.pinvᴴ * Aᴴ := by
  have h := (Matrix.isHermitian_mul_pinv A).eq
  simpa [Matrix.conjTranspose_mul] using h.symm

/-- Unitary equivalence law for `Matrix.pinv`: `(U * A * V)⁺ = Vᴴ * A⁺ * Uᴴ`. -/
theorem pinv_unitary_mul_mul_unitary [DecidableEq m] [DecidableEq n]
    (U : Matrix.unitaryGroup m 𝕜) (A : Matrix m n 𝕜) (V : Matrix.unitaryGroup n 𝕜) :
    ((U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜)).pinv =
      (V : Matrix n n 𝕜)ᴴ * A.pinv * (U : Matrix m m 𝕜)ᴴ := by
  symm
  rw [Matrix.eq_pinv_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  have hU₂ : (U : Matrix m m 𝕜)ᴴ * (U : Matrix m m 𝕜) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hV₁ : (V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp V.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      (U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜) *
          ((V : Matrix n n 𝕜)ᴴ * A.pinv * (U : Matrix m m 𝕜)ᴴ) *
          ((U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜))
        = (U : Matrix m m 𝕜) * A * ((V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ) *
            A.pinv * ((U : Matrix m m 𝕜)ᴴ * (U : Matrix m m 𝕜)) * A * (V : Matrix n n 𝕜) := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix m m 𝕜) * (A * A.pinv * A) * (V : Matrix n n 𝕜) := by
          rw [hV₁, hU₂]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜) := by
          rw [Matrix.mul_pinv_mul_self]
  · calc
      (V : Matrix n n 𝕜)ᴴ * A.pinv * (U : Matrix m m 𝕜)ᴴ *
          ((U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜)) *
          ((V : Matrix n n 𝕜)ᴴ * A.pinv * (U : Matrix m m 𝕜)ᴴ)
        = (V : Matrix n n 𝕜)ᴴ * A.pinv * ((U : Matrix m m 𝕜)ᴴ * (U : Matrix m m 𝕜)) *
            A * ((V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ) * A.pinv * (U : Matrix m m 𝕜)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (V : Matrix n n 𝕜)ᴴ * (A.pinv * A * A.pinv) * (U : Matrix m m 𝕜)ᴴ := by
          rw [hU₂, hV₁]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (V : Matrix n n 𝕜)ᴴ * A.pinv * (U : Matrix m m 𝕜)ᴴ := by
          rw [Matrix.pinv_mul_self_mul_pinv]
  · have heq : (U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜) *
        ((V : Matrix n n 𝕜)ᴴ * A.pinv * (U : Matrix m m 𝕜)ᴴ) =
        (U : Matrix m m 𝕜) * (A * A.pinv) * (U : Matrix m m 𝕜)ᴴ := by
      calc
        (U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜) *
            ((V : Matrix n n 𝕜)ᴴ * A.pinv * (U : Matrix m m 𝕜)ᴴ)
          = (U : Matrix m m 𝕜) * A * ((V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ) *
              A.pinv * (U : Matrix m m 𝕜)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix m m 𝕜) * (A * A.pinv) * (U : Matrix m m 𝕜)ᴴ := by
              rw [hV₁]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [heq, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (Matrix.isHermitian_mul_pinv A).eq]
    simp only [Matrix.mul_assoc]
  · have heq : (V : Matrix n n 𝕜)ᴴ * A.pinv * (U : Matrix m m 𝕜)ᴴ *
        ((U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜)) =
        (V : Matrix n n 𝕜)ᴴ * (A.pinv * A) * (V : Matrix n n 𝕜) := by
      calc
        (V : Matrix n n 𝕜)ᴴ * A.pinv * (U : Matrix m m 𝕜)ᴴ *
            ((U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜))
          = (V : Matrix n n 𝕜)ᴴ * A.pinv * ((U : Matrix m m 𝕜)ᴴ * (U : Matrix m m 𝕜)) *
              A * (V : Matrix n n 𝕜) := by simp only [Matrix.mul_assoc]
        _ = (V : Matrix n n 𝕜)ᴴ * (A.pinv * A) * (V : Matrix n n 𝕜) := by
              rw [hU₂]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [heq, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (Matrix.isHermitian_pinv_mul A).eq]
    simp only [Matrix.mul_assoc]

end MatrixAlgebra

/-! ### Section 2: Orthogonal range and coimage projections -/

section OrthogonalProjections

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The composition `A ∘ₗ A.moorePenroseInverse` equals the orthogonal projection onto
`LinearMap.range A`. -/
theorem moorePenrose_range_orthogonalProj_eq (A : E →ₗ[𝕜] F) :
    A ∘ₗ A.moorePenroseInverse = ((LinearMap.range A).starProjection : F →ₗ[𝕜] F) := by
  have h := A.isMoorePenroseInverse_moorePenroseInverse
  ext y
  have hmem : A (A.moorePenroseInverse y) ∈ LinearMap.range A := ⟨A.moorePenroseInverse y, rfl⟩
  have horth : y - A (A.moorePenroseInverse y) ∈ (LinearMap.range A)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨x, rfl⟩
    rw [inner_sub_right]
    have hsym := h.isSymmetric_comp (A x) y
    simp only [LinearMap.comp_apply] at hsym
    rw [← hsym, h.apply_apply_apply, sub_self]
  have hproj := Submodule.starProjection_eq_self_iff.mpr hmem
  have hproj0 : (LinearMap.range A).starProjection (y - A (A.moorePenroseInverse y)) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff (LinearMap.range A)).mpr horth
  have hsub : (LinearMap.range A).starProjection y -
      (LinearMap.range A).starProjection (A (A.moorePenroseInverse y)) = 0 := by
    rw [← map_sub, hproj0]
  rw [hproj] at hsub
  simpa [LinearMap.comp_apply] using (sub_eq_zero.mp hsub).symm

/-- The range of `A.moorePenroseInverse` equals `(LinearMap.ker A)ᗮ`. -/
theorem range_moorePenroseInverse_eq_ker_orthogonal (A : E →ₗ[𝕜] F) :
    LinearMap.range A.moorePenroseInverse = (LinearMap.ker A)ᗮ := by
  have h := A.isMoorePenroseInverse_moorePenroseInverse
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [← h.apply_apply_apply' y]
    have hsym := h.isSymmetric_comp' x (A.moorePenroseInverse y)
    simp only [LinearMap.comp_apply] at hsym
    rw [← hsym, hx, map_zero, inner_zero_left]
  · intro x hx
    have hker : x - A.moorePenroseInverse (A x) ∈ LinearMap.ker A := by
      rw [LinearMap.mem_ker, map_sub, h.apply_apply_apply, sub_self]
    have hdiff_orth : x - A.moorePenroseInverse (A x) ∈ (LinearMap.ker A)ᗮ := by
      refine Submodule.sub_mem _ hx ?_
      rw [Submodule.mem_orthogonal]
      intro z hz
      rw [LinearMap.mem_ker] at hz
      have hsym := h.isSymmetric_comp' z x
      simp only [LinearMap.comp_apply] at hsym
      rw [← hsym, hz, map_zero, inner_zero_left]
    have hzero : x - A.moorePenroseInverse (A x) = 0 := by
      apply (Submodule.mem_bot 𝕜).mp
      rw [← Submodule.inf_orthogonal_eq_bot (LinearMap.ker A)]
      exact ⟨hker, hdiff_orth⟩
    exact ⟨A x, (sub_eq_zero.mp hzero).symm⟩

/-- The kernel of `A.moorePenroseInverse` equals `(LinearMap.range A)ᗮ`. -/
theorem ker_moorePenroseInverse_eq_range_orthogonal (A : E →ₗ[𝕜] F) :
    LinearMap.ker A.moorePenroseInverse = (LinearMap.range A)ᗮ := by
  have h := range_moorePenroseInverse_eq_ker_orthogonal A.moorePenroseInverse
  rw [A.moorePenroseInverse_moorePenroseInverse] at h
  have h2 := congrArg (fun S : Submodule 𝕜 F ↦ Sᗮ) h
  simpa [Submodule.orthogonal_orthogonal] using h2.symm

/-- The composition `A.moorePenroseInverse ∘ₗ A` equals the orthogonal projection onto
`(LinearMap.ker A)ᗮ`. -/
theorem moorePenrose_coimage_orthogonalProj_eq (A : E →ₗ[𝕜] F) :
    A.moorePenroseInverse ∘ₗ A = ((LinearMap.ker A)ᗮ.starProjection : E →ₗ[𝕜] E) := by
  have h := moorePenrose_range_orthogonalProj_eq A.moorePenroseInverse
  rw [A.moorePenroseInverse_moorePenroseInverse] at h
  exact h.trans (starProjection_congr_submodule (range_moorePenroseInverse_eq_ker_orthogonal A))

end OrthogonalProjections

section MatrixProjections

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Matrix version: `(A * A.pinv).toEuclideanLin` is the orthogonal projection onto
`LinearMap.range A.toEuclideanLin`. -/
theorem matrix_mul_pinv_toEuclideanLin_eq_starProjection [DecidableEq m] [DecidableEq n]
    (A : Matrix m n 𝕜) :
    (A * A.pinv).toEuclideanLin =
      ((LinearMap.range A.toEuclideanLin).starProjection :
        EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 m) := by
  rw [toEuclideanLin_mul_eq, toEuclideanLin_pinv_eq_moorePenroseInverse,
    moorePenrose_range_orthogonalProj_eq]

/-- Matrix version: `(A.pinv * A).toEuclideanLin` is the orthogonal projection onto
`(LinearMap.ker A.toEuclideanLin)ᗮ`. -/
theorem matrix_pinv_mul_toEuclideanLin_eq_starProjection [DecidableEq n] (A : Matrix m n 𝕜) :
    (A.pinv * A).toEuclideanLin =
      ((LinearMap.ker A.toEuclideanLin)ᗮ.starProjection :
        EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) := by
  classical
  rw [toEuclideanLin_mul_eq, toEuclideanLin_pinv_eq_moorePenroseInverse,
    moorePenrose_coimage_orthogonalProj_eq]

/-- Matrix range duality: `range A.pinv.toEuclideanLin = (ker A.toEuclideanLin)ᗮ`. -/
theorem range_toEuclideanLin_pinv [DecidableEq m] [DecidableEq n] (A : Matrix m n 𝕜) :
    LinearMap.range A.pinv.toEuclideanLin = (LinearMap.ker A.toEuclideanLin)ᗮ := by
  rw [toEuclideanLin_pinv_eq_moorePenroseInverse, range_moorePenroseInverse_eq_ker_orthogonal]

/-- Matrix kernel duality: `ker A.pinv.toEuclideanLin = (range A.toEuclideanLin)ᗮ`. -/
theorem ker_toEuclideanLin_pinv [DecidableEq m] [DecidableEq n] (A : Matrix m n 𝕜) :
    LinearMap.ker A.pinv.toEuclideanLin = (LinearMap.range A.toEuclideanLin)ᗮ := by
  rw [toEuclideanLin_pinv_eq_moorePenroseInverse, ker_moorePenroseInverse_eq_range_orthogonal]

end MatrixProjections

/-! ### Section 3: Minimum-norm least-squares optimality -/

section LeastSquares

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The least-squares residual `y - A (A.moorePenroseInverse y)` lies in `(LinearMap.range A)ᗮ`. -/
theorem moorePenrose_leastSquares_residual_mem_range_orthogonal (A : E →ₗ[𝕜] F) (y : F) :
    y - A (A.moorePenroseInverse y) ∈ (LinearMap.range A)ᗮ := by
  have hproj := LinearMap.congr_fun (moorePenrose_range_orthogonalProj_eq A) y
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at hproj
  rw [hproj]
  exact Submodule.sub_starProjection_mem_orthogonal y

/-- Residual orthogonality for the Moore–Penrose least-squares solution:
`⟪A x, y - A (A.moorePenroseInverse y)⟫_𝕜 = 0` for every `x : E`. -/
theorem moorePenrose_leastSquares_residual_orth (A : E →ₗ[𝕜] F) (y : F) :
    ∀ x : E, ⟪A x, y - A (A.moorePenroseInverse y)⟫_𝕜 = 0 := by
  intro x
  exact Submodule.inner_right_of_mem_orthogonal (K := LinearMap.range A) ⟨x, rfl⟩
    (moorePenrose_leastSquares_residual_mem_range_orthogonal A y)

/-- Pythagorean decomposition of the least-squares residual squared norm. -/
theorem moorePenrose_leastSquares_pythagorean (A : E →ₗ[𝕜] F) (y : F) (x : E) :
    ‖A x - y‖ ^ 2 =
      ‖A (A.moorePenroseInverse y) - y‖ ^ 2 + ‖A (x - A.moorePenroseInverse y)‖ ^ 2 := by
  have hdecomp : A x - y =
      (A (A.moorePenroseInverse y) - y) + A (x - A.moorePenroseInverse y) := by
    rw [map_sub]; abel
  have horth : ⟪A (A.moorePenroseInverse y) - y, A (x - A.moorePenroseInverse y)⟫_𝕜 = 0 := by
    have h2 : ⟪y - A (A.moorePenroseInverse y), A (x - A.moorePenroseInverse y)⟫_𝕜 = 0 :=
      inner_eq_zero_symm.mp
        (moorePenrose_leastSquares_residual_orth A y (x - A.moorePenroseInverse y))
    have h3 : A (A.moorePenroseInverse y) - y = -(y - A (A.moorePenroseInverse y)) := by abel
    rw [h3, inner_neg_left, h2, neg_zero]
  rw [hdecomp, @norm_add_sq 𝕜 _ _ _ _ (A (A.moorePenroseInverse y) - y)
    (A (x - A.moorePenroseInverse y)), horth, map_zero]
  ring

/-- Least-squares optimality: `A.moorePenroseInverse y` minimizes `‖A x - y‖`. -/
theorem moorePenrose_leastSquares_norm_le (A : E →ₗ[𝕜] F) (y : F) (x : E) :
    ‖A (A.moorePenroseInverse y) - y‖ ≤ ‖A x - y‖ := by
  have hpyth := moorePenrose_leastSquares_pythagorean A y x
  have hsq : ‖A (A.moorePenroseInverse y) - y‖ ^ 2 ≤ ‖A x - y‖ ^ 2 := by
    linarith [sq_nonneg ‖A (x - A.moorePenroseInverse y)‖]
  nlinarith [norm_nonneg (A (A.moorePenroseInverse y) - y), norm_nonneg (A x - y)]

/-- `A.moorePenroseInverse y` satisfies the normal equation `A† (A x) = A† y`. -/
theorem normal_eq_moorePenroseInverse (A : E →ₗ[𝕜] F) (y : F) :
    A.adjoint (A (A.moorePenroseInverse y)) = A.adjoint y := by
  apply sub_eq_zero.mp
  apply ext_inner_left 𝕜
  intro x
  rw [← map_sub, LinearMap.adjoint_inner_right, inner_zero_right]
  have hsub : A (A.moorePenroseInverse y) - y = -(y - A (A.moorePenroseInverse y)) := by abel
  rw [hsub, inner_neg_right, moorePenrose_leastSquares_residual_orth A y x, neg_zero]

/-- A vector `x` minimizes `‖A x - y‖` if and only if `A x = A (A.moorePenroseInverse y)`. -/
theorem leastSquares_iff_apply_eq (A : E →ₗ[𝕜] F) (y : F) (x : E) :
    (∀ z : E, ‖A x - y‖ ≤ ‖A z - y‖) ↔ A x = A (A.moorePenroseInverse y) := by
  constructor
  · intro hx
    have hpyth := moorePenrose_leastSquares_pythagorean A y x
    have hsq : ‖A x - y‖ ^ 2 ≤ ‖A (A.moorePenroseInverse y) - y‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hx (A.moorePenroseInverse y)) 2
    have hnorm0 : ‖A (x - A.moorePenroseInverse y)‖ = 0 := by
      nlinarith [norm_nonneg (A (x - A.moorePenroseInverse y))]
    have hsub0 : A (x - A.moorePenroseInverse y) = 0 := norm_eq_zero.mp hnorm0
    rw [map_sub] at hsub0
    exact sub_eq_zero.mp hsub0
  · intro heq z
    rw [heq]
    exact moorePenrose_leastSquares_norm_le A y z

/-- Equivalence between least-squares minimization and the normal equations `A† (A x) = A† y`. -/
theorem leastSquares_iff_normal_eq (A : E →ₗ[𝕜] F) (y : F) (x : E) :
    (∀ z : E, ‖A x - y‖ ≤ ‖A z - y‖) ↔ A.adjoint (A x) = A.adjoint y := by
  rw [leastSquares_iff_apply_eq]
  constructor
  · intro hx; rw [hx, normal_eq_moorePenroseInverse]
  · intro hnorm
    have hker : A.adjoint (A (x - A.moorePenroseInverse y)) = 0 := by
      rw [map_sub, map_sub, hnorm, normal_eq_moorePenroseInverse, sub_self]
    have hinner : ⟪A (x - A.moorePenroseInverse y), A (x - A.moorePenroseInverse y)⟫_𝕜 = 0 := by
      rw [← LinearMap.adjoint_inner_right, hker, inner_zero_right]
    have hsub0 : A (x - A.moorePenroseInverse y) = 0 := inner_self_eq_zero.mp hinner
    rw [map_sub] at hsub0
    exact sub_eq_zero.mp hsub0

/-- Minimum-norm Pythagorean identity for any least-squares minimizer `x`. -/
theorem moorePenrose_minNorm_pythagorean (A : E →ₗ[𝕜] F) {y : F} {x : E}
    (hx : ∀ z : E, ‖A x - y‖ ≤ ‖A z - y‖) :
    ‖x‖ ^ 2 = ‖A.moorePenroseInverse y‖ ^ 2 + ‖x - A.moorePenroseInverse y‖ ^ 2 := by
  have hker : x - A.moorePenroseInverse y ∈ LinearMap.ker A := by
    rw [LinearMap.mem_ker, map_sub, (leastSquares_iff_apply_eq A y x).mp hx, sub_self]
  have hmem : A.moorePenroseInverse y ∈ (LinearMap.ker A)ᗮ := by
    rw [← range_moorePenroseInverse_eq_ker_orthogonal]
    exact ⟨y, rfl⟩
  have horth : ⟪A.moorePenroseInverse y, x - A.moorePenroseInverse y⟫_𝕜 = 0 :=
    inner_eq_zero_symm.mp (Submodule.inner_right_of_mem_orthogonal hker hmem)
  have hdecomp : x = A.moorePenroseInverse y + (x - A.moorePenroseInverse y) := by abel
  conv_lhs => rw [hdecomp]
  rw [@norm_add_sq 𝕜 _ _ _ _ (A.moorePenroseInverse y) (x - A.moorePenroseInverse y),
    horth, map_zero]
  ring

/-- Every least-squares minimizer has norm at least `‖A.moorePenroseInverse y‖`. -/
theorem moorePenrose_minNorm_le (A : E →ₗ[𝕜] F) {y : F} {x : E}
    (hx : ∀ z : E, ‖A x - y‖ ≤ ‖A z - y‖) :
    ‖A.moorePenroseInverse y‖ ≤ ‖x‖ := by
  have hpyth := moorePenrose_minNorm_pythagorean A hx
  have hsq : ‖A.moorePenroseInverse y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [sq_nonneg ‖x - A.moorePenroseInverse y‖]
  nlinarith [norm_nonneg (A.moorePenroseInverse y), norm_nonneg x]

/-- Characterization of `A.moorePenroseInverse y` as the unique minimum-norm least-squares
solution. -/
theorem eq_moorePenroseInverse_iff_minNorm_leastSquares (A : E →ₗ[𝕜] F) (y : F) (x : E) :
    x = A.moorePenroseInverse y ↔
      (∀ z : E, ‖A x - y‖ ≤ ‖A z - y‖) ∧
        ∀ w : E, (∀ z : E, ‖A w - y‖ ≤ ‖A z - y‖) → ‖x‖ ≤ ‖w‖ := by
  constructor
  · rintro rfl
    exact ⟨fun z ↦ moorePenrose_leastSquares_norm_le A y z,
      fun _ hw ↦ moorePenrose_minNorm_le A hw⟩
  · rintro ⟨hx, hmin⟩
    have hle : ‖x‖ ≤ ‖A.moorePenroseInverse y‖ :=
      hmin (A.moorePenroseInverse y) (fun z ↦ moorePenrose_leastSquares_norm_le A y z)
    have hpyth := moorePenrose_minNorm_pythagorean A hx
    have hsq : ‖x‖ ^ 2 ≤ ‖A.moorePenroseInverse y‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hnorm0 : ‖x - A.moorePenroseInverse y‖ = 0 := by
      nlinarith [norm_nonneg (x - A.moorePenroseInverse y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Existence and uniqueness of the minimum-norm least-squares solution. -/
theorem existsUnique_minNorm_leastSquares (A : E →ₗ[𝕜] F) (y : F) :
    ∃! x : E, (∀ z : E, ‖A x - y‖ ≤ ‖A z - y‖) ∧
      ∀ w : E, (∀ z : E, ‖A w - y‖ ≤ ‖A z - y‖) → ‖x‖ ≤ ‖w‖ :=
  ⟨A.moorePenroseInverse y,
    (eq_moorePenroseInverse_iff_minNorm_leastSquares A y (A.moorePenroseInverse y)).mp rfl,
    fun x hx ↦ (eq_moorePenroseInverse_iff_minNorm_leastSquares A y x).mpr hx⟩

end LeastSquares

/-! ### Section 4: Invertible reduction, adjugate-over-determinant, and `AdjugateGcd` bridge -/

section InvertibleAndAdjugateGcd

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For an invertible square matrix `A` (`A.det ≠ 0`), `A.pinv = A⁻¹`. -/
theorem pinv_eq_inv_of_det_ne_zero {A : Matrix n n 𝕜} (hA : A.det ≠ 0) :
    A.pinv = A⁻¹ :=
  Matrix.IsUnit.pinv_eq_inv ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA))

/-- For an invertible square matrix `A` (`A.det ≠ 0`), `A.pinv = A.det⁻¹ • A.adjugate`. -/
theorem pinv_eq_det_inv_smul_adjugate {A : Matrix n n 𝕜} (hA : A.det ≠ 0) :
    A.pinv = A.det⁻¹ • A.adjugate := by
  rw [pinv_eq_inv_of_det_ne_zero hA, Matrix.inv_def]
  simp [Ring.inverse_eq_inv']

/-- For an invertible square matrix `A`, `(A.det⁻¹ • A.adjugate).toEuclideanLin` equals
`A.toEuclideanLin.moorePenroseInverse`. -/
theorem toEuclideanLin_det_inv_smul_adjugate_eq_moorePenrose {A : Matrix n n 𝕜} (hA : A.det ≠ 0) :
    (A.det⁻¹ • A.adjugate).toEuclideanLin = A.toEuclideanLin.moorePenroseInverse := by
  rw [← pinv_eq_det_inv_smul_adjugate hA, toEuclideanLin_pinv_eq_moorePenroseInverse]

/-- The primitive integer adjugate matrix obtained by dividing every entry of `N.adjugate` by
`N.adjugateGcd`. -/
@[expose]
def primitiveAdjugate (N : Matrix n n ℤ) : Matrix n n ℤ :=
  Matrix.of fun i j ↦ N.adjugate i j / (N.adjugateGcd : ℤ)

/-- Unfolding identity for `primitiveAdjugate`. -/
theorem primitiveAdjugate_def (N : Matrix n n ℤ) :
    primitiveAdjugate N = Matrix.of fun i j ↦ N.adjugate i j / (N.adjugateGcd : ℤ) :=
  rfl

/-- Entrywise evaluation of `primitiveAdjugate`. -/
@[simp]
theorem primitiveAdjugate_apply (N : Matrix n n ℤ) (i j : n) :
    primitiveAdjugate N i j = N.adjugate i j / (N.adjugateGcd : ℤ) :=
  rfl

/-- Multiplying `primitiveAdjugate N` by `N.adjugateGcd` recovers `N.adjugate` exactly. -/
theorem adjugateGcd_smul_primitiveAdjugate (N : Matrix n n ℤ) :
    (N.adjugateGcd : ℤ) • primitiveAdjugate N = N.adjugate := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, primitiveAdjugate_apply]
  exact Int.mul_ediv_cancel' (N.adjugateGcd_dvd_adjugate i j)

/-- A nonsingular integer matrix over a nonempty index type has strictly positive `adjugateGcd`. -/
theorem adjugateGcd_pos_of_det_ne_zero [Nonempty n] {N : Matrix n n ℤ} (hN : N.det ≠ 0) :
    0 < N.adjugateGcd := by
  by_contra hle
  have hzero : N.adjugateGcd = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hle)
  apply adjugate_ne_zero_of_det_ne_zero hN
  ext i j
  have hdvd : (0 : ℤ) ∣ N.adjugate i j := by
    simpa [hzero] using N.adjugateGcd_dvd_adjugate i j
  exact zero_dvd_iff.mp hdvd

/-- For a nonsingular integer matrix over a nonempty index type, `primitiveAdjugate N` is primitive:
the greatest common divisor of the absolute values of its entries equals `1`. -/
theorem gcd_primitiveAdjugate_eq_one [Nonempty n] {N : Matrix n n ℤ} (hN : N.det ≠ 0) :
    Finset.univ.gcd (fun p : n × n ↦ (primitiveAdjugate N p.1 p.2).natAbs) = 1 := by
  set g : ℕ := Finset.univ.gcd (fun p : n × n ↦ (primitiveAdjugate N p.1 p.2).natAbs)
  have hgdvd : N.adjugateGcd * g ∣ N.adjugateGcd := by
    rw [Matrix.dvd_adjugateGcd_iff]
    intro i j
    have h1 : g ∣ (primitiveAdjugate N i j).natAbs :=
      Finset.gcd_dvd (Finset.mem_univ (i, j))
    have h2 : (N.adjugate i j).natAbs = N.adjugateGcd * (primitiveAdjugate N i j).natAbs := by
      have hmul := congrFun (congrFun (adjugateGcd_smul_primitiveAdjugate N) i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at hmul
      rw [← hmul, Int.natAbs_mul, Int.natAbs_natCast]
    rw [h2]
    exact Nat.mul_dvd_mul_left N.adjugateGcd h1
  have hpos : 0 < N.adjugateGcd := adjugateGcd_pos_of_det_ne_zero hN
  have hle : N.adjugateGcd * g ≤ N.adjugateGcd := Nat.le_of_dvd hpos hgdvd
  have hg_le : g ≤ 1 := by nlinarith
  have hg_ne0 : g ≠ 0 := by
    intro hg0
    apply adjugate_ne_zero_of_det_ne_zero hN
    rw [← adjugateGcd_smul_primitiveAdjugate N]
    have hprim0 : primitiveAdjugate N = 0 := by
      ext i j
      have h1 : 0 ∣ (primitiveAdjugate N i j).natAbs := by
        rw [← hg0]
        exact Finset.gcd_dvd (Finset.mem_univ (i, j))
      exact Int.natAbs_eq_zero.mp (zero_dvd_iff.mp h1)
    rw [hprim0, smul_zero]
  omega

/-- For a nonsingular integer matrix `N`, the pseudoinverse of `N.map (Int.cast : ℤ → 𝕜)` equals
`(N.det : 𝕜)⁻¹ • N.adjugate.map Int.cast`. -/
theorem pinv_intCast_eq_det_inv_smul_adjugate {N : Matrix n n ℤ} (hN : N.det ≠ 0) :
    (N.map (Int.cast : ℤ → 𝕜)).pinv =
      ((N.det : 𝕜)⁻¹) • (N.adjugate.map (Int.cast : ℤ → 𝕜)) := by
  have hdet : (N.map (Int.cast : ℤ → 𝕜)).det = (N.det : 𝕜) := by
    simpa using ((Int.castRingHom 𝕜).map_det N).symm
  have hdet_ne : (N.map (Int.cast : ℤ → 𝕜)).det ≠ 0 := by
    rw [hdet]
    exact Int.cast_ne_zero.mpr hN
  have hadj : (N.map (Int.cast : ℤ → 𝕜)).adjugate = N.adjugate.map (Int.cast : ℤ → 𝕜) := by
    simpa using ((Int.castRingHom 𝕜).map_adjugate N).symm
  rw [pinv_eq_det_inv_smul_adjugate hdet_ne, hdet, hadj]

/-- Clearing the denominator by `N.det`: `(N.det : 𝕜) • (N.map Int.cast).pinv` is integral and
equals `N.adjugate.map Int.cast`. -/
theorem det_smul_pinv_intCast_eq_adjugate {N : Matrix n n ℤ} (hN : N.det ≠ 0) :
    (N.det : 𝕜) • (N.map (Int.cast : ℤ → 𝕜)).pinv =
      N.adjugate.map (Int.cast : ℤ → 𝕜) := by
  rw [pinv_intCast_eq_det_inv_smul_adjugate (𝕜 := 𝕜) hN, smul_smul,
    mul_inv_cancel₀ (Int.cast_ne_zero.mpr hN), one_smul]

/-- Every entry of the denominator-cleared pseudoinverse `(N.det : 𝕜) • (N.map Int.cast).pinv`
is an integer multiple of `(N.adjugateGcd : ℤ)` with quotient `primitiveAdjugate N i j`. -/
theorem adjugateGcd_dvd_det_smul_pinv_intCast {N : Matrix n n ℤ} (hN : N.det ≠ 0) (i j : n) :
    ((N.det : 𝕜) • (N.map (Int.cast : ℤ → 𝕜)).pinv) i j =
      (((N.adjugateGcd : ℤ) * primitiveAdjugate N i j : ℤ) : 𝕜) := by
  rw [det_smul_pinv_intCast_eq_adjugate (𝕜 := 𝕜) hN, Matrix.map_apply]
  have h := congrFun (congrFun (adjugateGcd_smul_primitiveAdjugate N) i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at h
  rw [h]

/-- Exact reduced factorization of `(N.map Int.cast).pinv` via `N.adjugateGcd / N.det` and the
primitive integer matrix `primitiveAdjugate N`. -/
theorem pinv_intCast_eq_adjugateGcd_div_det_smul_primitiveAdjugate
    {N : Matrix n n ℤ} (hN : N.det ≠ 0) :
    (N.map (Int.cast : ℤ → 𝕜)).pinv =
      ((N.adjugateGcd : 𝕜) / (N.det : 𝕜)) • (primitiveAdjugate N).map (Int.cast : ℤ → 𝕜) := by
  rw [pinv_intCast_eq_det_inv_smul_adjugate (𝕜 := 𝕜) hN]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have h := congrFun (congrFun (adjugateGcd_smul_primitiveAdjugate N) i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at h
  rw [← h, Int.cast_mul, Int.cast_natCast, div_eq_inv_mul, mul_assoc, mul_left_comm]

/-- Operator-level `AdjugateGcd` factorization bridging `primitiveAdjugate N` directly to
`TauCeti`'s `LinearMap.moorePenroseInverse`. -/
theorem toEuclideanLin_pinv_intCast_eq_moorePenrose {N : Matrix n n ℤ} (hN : N.det ≠ 0) :
    (((N.adjugateGcd : 𝕜) / (N.det : 𝕜)) •
        (primitiveAdjugate N).map (Int.cast : ℤ → 𝕜)).toEuclideanLin =
      (N.map (Int.cast : ℤ → 𝕜)).toEuclideanLin.moorePenroseInverse := by
  rw [← pinv_intCast_eq_adjugateGcd_div_det_smul_primitiveAdjugate (𝕜 := 𝕜) hN,
    toEuclideanLin_pinv_eq_moorePenroseInverse]

/-- The cokernel `(n → ℤ) ⧸ (LinearMap.range N.mulVecLin).toAddSubgroup` is cyclic if and only if
the adjugate matrix `N.adjugate` already coincides with `primitiveAdjugate N`. -/
theorem isAddCyclic_quotient_iff_primitiveAdjugate_eq_adjugate
    [Nonempty n] {N : Matrix n n ℤ} (hN : N.det ≠ 0) :
    IsAddCyclic ((n → ℤ) ⧸ (LinearMap.range N.mulVecLin).toAddSubgroup) ↔
      primitiveAdjugate N = N.adjugate := by
  rw [N.isAddCyclic_quotient_range_mulVecLin_iff_adjugateGcd_eq_one hN]
  constructor
  · intro h1
    ext i j
    simp [primitiveAdjugate_apply, h1]
  · intro hprim
    have hmul : (N.adjugateGcd : ℤ) • N.adjugate = N.adjugate := by
      simpa [hprim] using adjugateGcd_smul_primitiveAdjugate N
    have hne : ∃ i j : n, N.adjugate i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact adjugate_ne_zero_of_det_ne_zero hN (by ext i j; exact hall i j)
    rcases hne with ⟨i, j, hij⟩
    have hentry := congrFun (congrFun hmul i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hentry
    exact Int.ofNat.inj (mul_right_cancel₀ hij (by simpa using hentry))

/-- Cokernel cyclicity equivalence on the scaled pseudoinverse numerator: the integer cokernel
`(n → ℤ) ⧸ (LinearMap.range N.mulVecLin).toAddSubgroup` is cyclic if and only if the numerator
`(N.det : 𝕜) • (N.map Int.cast).pinv` already coincides with the primitive integer matrix
`(primitiveAdjugate N).map Int.cast` (equivalently `N.adjugateGcd = 1`). -/
theorem isAddCyclic_quotient_iff_det_smul_pinv_eq_primitiveAdjugate
    [Nonempty n] {N : Matrix n n ℤ} (hN : N.det ≠ 0) :
    IsAddCyclic ((n → ℤ) ⧸ (LinearMap.range N.mulVecLin).toAddSubgroup) ↔
      (N.det : 𝕜) • (N.map (Int.cast : ℤ → 𝕜)).pinv =
        (primitiveAdjugate N).map (Int.cast : ℤ → 𝕜) := by
  rw [isAddCyclic_quotient_iff_primitiveAdjugate_eq_adjugate hN,
    det_smul_pinv_intCast_eq_adjugate (𝕜 := 𝕜) hN]
  constructor
  · intro h; rw [h]
  · intro h
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.map_apply] at hij
    exact (Int.cast_injective hij).symm

end InvertibleAndAdjugateGcd

/-! ### Section 5: Full-column-rank and full-row-rank Gram formulas -/

section GramFormulas

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- If `A : E →ₗ[𝕜] F` is injective, then its Gram operator `A† ∘ₗ A` is bijective. -/
theorem bijective_adjoint_comp_of_injective {A : E →ₗ[𝕜] F} (hA : Function.Injective A) :
    Function.Bijective (A.adjoint ∘ₗ A) := by
  have hinj : Function.Injective (A.adjoint ∘ₗ A) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hinner : ⟪A x, A x⟫_𝕜 = 0 := by
      rw [← LinearMap.adjoint_inner_right]
      simp only [LinearMap.comp_apply] at hx
      rw [hx, inner_zero_right]
    exact hA (by rw [inner_self_eq_zero.mp hinner, map_zero])
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- If `A : E →ₗ[𝕜] F` is surjective, then its co-Gram operator `A ∘ₗ A†` is bijective. -/
theorem bijective_comp_adjoint_of_surjective {A : E →ₗ[𝕜] F} (hA : Function.Surjective A) :
    Function.Bijective (A ∘ₗ A.adjoint) := by
  have hinj_adj : Function.Injective A.adjoint := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, rfl⟩ := hA y
    have hinner : ⟪A x, A x⟫_𝕜 = 0 := by
      rw [← LinearMap.adjoint_inner_right, hy, inner_zero_right]
    exact inner_self_eq_zero.mp hinner
  have hinj : Function.Injective (A ∘ₗ A.adjoint) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hinner : ⟪A.adjoint y, A.adjoint y⟫_𝕜 = 0 := by
      rw [LinearMap.adjoint_inner_left]
      simp only [LinearMap.comp_apply] at hy
      rw [hy, inner_zero_right]
    exact hinj_adj (by rw [inner_self_eq_zero.mp hinner, map_zero])
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Operator-level full-column-rank Gram formula: for injective `A`,
`A⁺ = (A† ∘ₗ A)⁻¹ ∘ₗ A†`. -/
theorem moorePenroseInverse_eq_gram_inv_comp_adjoint {A : E →ₗ[𝕜] F} (hA : Function.Injective A) :
    A.moorePenroseInverse =
      (LinearEquiv.ofBijective (A.adjoint ∘ₗ A)
        (bijective_adjoint_comp_of_injective hA)).symm.toLinearMap ∘ₗ A.adjoint := by
  set e := LinearEquiv.ofBijective (A.adjoint ∘ₗ A) (bijective_adjoint_comp_of_injective hA)
  ext y
  apply e.injective
  have he : ∀ x : E, e x = A.adjoint (A x) := fun _ ↦ rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  rw [he, normal_eq_moorePenroseInverse]

/-- Operator-level full-row-rank Gram formula: for surjective `A`,
`A⁺ = A† ∘ₗ (A ∘ₗ A†)⁻¹`. -/
theorem moorePenroseInverse_eq_adjoint_comp_gram_inv {A : E →ₗ[𝕜] F} (hA : Function.Surjective A) :
    A.moorePenroseInverse =
      A.adjoint ∘ₗ
        (LinearEquiv.ofBijective (A ∘ₗ A.adjoint)
          (bijective_comp_adjoint_of_surjective hA)).symm.toLinearMap := by
  set e := LinearEquiv.ofBijective (A ∘ₗ A.adjoint) (bijective_comp_adjoint_of_surjective hA)
  have hcomp : A ∘ₗ (A.adjoint ∘ₗ e.symm.toLinearMap) = LinearMap.id := by
    ext y
    change A (A.adjoint (e.symm y)) = y
    exact e.apply_symm_apply y
  have h1 : A.moorePenroseInverse =
      A.moorePenroseInverse ∘ₗ (A ∘ₗ (A.adjoint ∘ₗ e.symm.toLinearMap)) := by
    rw [hcomp, LinearMap.comp_id]
  rw [h1, ← LinearMap.comp_assoc, moorePenroseInverse_comp_self_eq_adjoint]
  have h2 : A.moorePenroseInverse.adjoint ∘ₗ A.adjoint = LinearMap.id := by
    rw [← self_comp_moorePenroseInverse_eq_adjoint, A.comp_moorePenroseInverse_of_surjective hA]
  calc
    (A.adjoint ∘ₗ A.moorePenroseInverse.adjoint) ∘ₗ (A.adjoint ∘ₗ e.symm.toLinearMap)
      = A.adjoint ∘ₗ ((A.moorePenroseInverse.adjoint ∘ₗ A.adjoint) ∘ₗ e.symm.toLinearMap) := by
          simp only [LinearMap.comp_assoc]
    _ = A.adjoint ∘ₗ e.symm.toLinearMap := by
          rw [h2, LinearMap.id_comp]

end GramFormulas

section MatrixGramFormulas

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Matrix-level full-column-rank Gram formula: if `A.mulVec` is injective, then
`A.pinv = (Aᴴ * A)⁻¹ * Aᴴ`. -/
theorem pinv_eq_gram_inv_mul_conjTranspose_of_mulVec_injective [DecidableEq n]
    {A : Matrix m n 𝕜} (hA : Function.Injective A.mulVec) :
    A.pinv = (Aᴴ * A)⁻¹ * Aᴴ :=
  Matrix.pinv_eq_of_mulVec_injective hA

/-- Cross-stack full-column-rank Gram bridge to `LinearMap.moorePenroseInverse`. -/
theorem toEuclideanLin_gram_inv_mul_conjTranspose_eq_moorePenrose [DecidableEq m] [DecidableEq n]
    {A : Matrix m n 𝕜} (hA : Function.Injective A.mulVec) :
    ((Aᴴ * A)⁻¹ * Aᴴ).toEuclideanLin = A.toEuclideanLin.moorePenroseInverse := by
  rw [← pinv_eq_gram_inv_mul_conjTranspose_of_mulVec_injective hA,
    toEuclideanLin_pinv_eq_moorePenroseInverse]

/-- Matrix-level full-row-rank Gram formula: if `A.vecMul` is injective, then
`A.pinv = Aᴴ * (A * Aᴴ)⁻¹`. -/
theorem pinv_eq_conjTranspose_mul_gram_inv_of_vecMul_injective [DecidableEq m]
    {A : Matrix m n 𝕜} (hA : Function.Injective A.vecMul) :
    A.pinv = Aᴴ * (A * Aᴴ)⁻¹ :=
  Matrix.pinv_eq_of_vecMul_injective hA

/-- Cross-stack full-row-rank Gram bridge to `LinearMap.moorePenroseInverse`. -/
theorem toEuclideanLin_conjTranspose_mul_gram_inv_eq_moorePenrose [DecidableEq m] [DecidableEq n]
    {A : Matrix m n 𝕜} (hA : Function.Injective A.vecMul) :
    (Aᴴ * (A * Aᴴ)⁻¹).toEuclideanLin = A.toEuclideanLin.moorePenroseInverse := by
  rw [← pinv_eq_conjTranspose_mul_gram_inv_of_vecMul_injective hA,
    toEuclideanLin_pinv_eq_moorePenroseInverse]

end MatrixGramFormulas

/-! ### Section 6: Concrete non-degenerate witnesses -/

section Witnesses

/-- Concrete rank-1 `2 × 2` matrix witness: the pseudoinverse of `!![1, 1; 1, 1]` over `ℝ` is
`(1 / 4) • !![1, 1; 1, 1]`, matching both `Matrix.pinv` and `LinearMap.moorePenroseInverse`. -/
theorem witness_rankOne_pinv_and_moorePenrose :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 1, 1]
    A.pinv = (1 / 4 : ℝ) • A ∧
      ((1 / 4 : ℝ) • A).toEuclideanLin = A.toEuclideanLin.moorePenroseInverse ∧
      (A * A.pinv) = !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2] := by
  intro A
  have hpinv : A.pinv = (1 / 4 : ℝ) • A := by
    rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · rw [Matrix.IsHermitian]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [Matrix.IsHermitian]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hpinv, ?_, ?_⟩
  · rw [← hpinv, toEuclideanLin_pinv_eq_moorePenroseInverse]
  · rw [hpinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Concrete rank-1 orthogonal projection and residual orthogonality witness. -/
theorem witness_rankOne_residual_orth :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 1, 1]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    A.toEuclideanLin.moorePenroseInverse y = 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        ⟪A.toEuclideanLin x, y - A.toEuclideanLin (A.toEuclideanLin.moorePenroseInverse y)⟫_ℝ =
          0 := by
  intro A y
  have hpinv := (witness_rankOne_pinv_and_moorePenrose).1
  refine ⟨?_, moorePenrose_leastSquares_residual_orth A.toEuclideanLin y⟩
  rw [← toEuclideanLin_pinv_eq_moorePenroseInverse, hpinv]
  ext i
  change (((1 / 4 : ℝ) • A).toEuclideanLin y).ofLp i = 0
  rw [toEuclideanLin_apply_ofLp]
  fin_cases i <;> simp [A, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Concrete rectangular `3 × 2` full-column-rank witness verifying injectivity, Gram formula,
`Matrix.pinv`, `LinearMap.moorePenroseInverse`, and residual orthogonality. -/
theorem witness_rect_fullColumnRank :
    let A : Matrix (Fin 3) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 1; 1, 1]
    let B : Matrix (Fin 2) (Fin 3) ℝ := !![(2 / 3 : ℝ), -1 / 3, 1 / 3; -1 / 3, 2 / 3, 1 / 3]
    Function.Injective A.mulVec ∧
      A.pinv = B ∧
      B.toEuclideanLin = A.toEuclideanLin.moorePenroseInverse ∧
      ∀ y : EuclideanSpace ℝ (Fin 3), ∀ x : EuclideanSpace ℝ (Fin 2),
        ⟪A.toEuclideanLin x, y - A.toEuclideanLin (A.toEuclideanLin.moorePenroseInverse y)⟫_ℝ =
          0 := by
  intro A B
  have hinj : Function.Injective A.mulVec := by
    intro u v huv
    have h0 : u 0 = v 0 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun huv 0
    have h1 : u 1 = v 1 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun huv 1
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hpinv : A.pinv = B := by
    rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, B, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · rw [Matrix.IsHermitian]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · rw [Matrix.IsHermitian]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, B, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨hinj, hpinv, ?_, fun y ↦ moorePenrose_leastSquares_residual_orth A.toEuclideanLin y⟩
  rw [← hpinv, toEuclideanLin_pinv_eq_moorePenroseInverse]

/-- Concrete integer `2 × 2` witness with `adjugateGcd = 1` (cyclic cokernel, primitive numerator):
`N = !![2, 0; 0, 1]`. -/
theorem witness_int_adjugateGcd_one :
    let N : Matrix (Fin 2) (Fin 2) ℤ := !![(2 : ℤ), 0; 0, 1]
    N.det = 2 ∧
      N.adjugateGcd = 1 ∧
      IsAddCyclic ((Fin 2 → ℤ) ⧸ (LinearMap.range N.mulVecLin).toAddSubgroup) ∧
      primitiveAdjugate N = !![(1 : ℤ), 0; 0, 2] ∧
      (N.map (Int.cast : ℤ → ℝ)).pinv =
        (1 / 2 : ℝ) • (primitiveAdjugate N).map (Int.cast : ℤ → ℝ) := by
  intro N
  have hdet : N.det = 2 := by simp [N, Matrix.det_fin_two]
  have hdet_ne : N.det ≠ 0 := by omega
  have hgcd : N.adjugateGcd = 1 := by
    rw [Matrix.adjugateGcd_fin_two]
    decide
  have hcyc : IsAddCyclic ((Fin 2 → ℤ) ⧸ (LinearMap.range N.mulVecLin).toAddSubgroup) :=
    (N.isAddCyclic_quotient_range_mulVecLin_iff_adjugateGcd_eq_one hdet_ne).mpr hgcd
  have hprim : primitiveAdjugate N = !![(1 : ℤ), 0; 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [primitiveAdjugate_apply, N, Matrix.adjugate_fin_two, hgcd]
  have hpinv : (N.map (Int.cast : ℤ → ℝ)).pinv =
      (1 / 2 : ℝ) • (primitiveAdjugate N).map (Int.cast : ℤ → ℝ) := by
    have h := pinv_intCast_eq_adjugateGcd_div_det_smul_primitiveAdjugate (𝕜 := ℝ) hdet_ne
    simpa [hgcd, hdet] using h
  exact ⟨hdet, hgcd, hcyc, hprim, hpinv⟩

/-- Concrete integer `2 × 2` witness with `adjugateGcd = 2` (non-cyclic cokernel, non-trivial
denominator cancellation): `N = !![2, 0; 0, 2]`. -/
theorem witness_int_adjugateGcd_two :
    let N : Matrix (Fin 2) (Fin 2) ℤ := !![(2 : ℤ), 0; 0, 2]
    N.det = 4 ∧
      N.adjugateGcd = 2 ∧
      ¬ IsAddCyclic ((Fin 2 → ℤ) ⧸ (LinearMap.range N.mulVecLin).toAddSubgroup) ∧
      primitiveAdjugate N = !![(1 : ℤ), 0; 0, 1] ∧
      (N.map (Int.cast : ℤ → ℝ)).pinv =
        (1 / 2 : ℝ) • (primitiveAdjugate N).map (Int.cast : ℤ → ℝ) := by
  intro N
  have hdet : N.det = 4 := by simp [N, Matrix.det_fin_two]
  have hdet_ne : N.det ≠ 0 := by omega
  have hgcd : N.adjugateGcd = 2 := by
    rw [Matrix.adjugateGcd_fin_two]
    decide
  have hncyc : ¬ IsAddCyclic ((Fin 2 → ℤ) ⧸ (LinearMap.range N.mulVecLin).toAddSubgroup) := by
    rw [N.isAddCyclic_quotient_range_mulVecLin_iff_adjugateGcd_eq_one hdet_ne, hgcd]
    decide
  have hprim : primitiveAdjugate N = !![(1 : ℤ), 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [primitiveAdjugate_apply, N, Matrix.adjugate_fin_two, hgcd]
  have hpinv : (N.map (Int.cast : ℤ → ℝ)).pinv =
      (1 / 2 : ℝ) • (primitiveAdjugate N).map (Int.cast : ℤ → ℝ) := by
    have h := pinv_intCast_eq_adjugateGcd_div_det_smul_primitiveAdjugate (𝕜 := ℝ) hdet_ne
    have hfrac : ((N.adjugateGcd : ℝ) / (N.det : ℝ)) = (1 / 2 : ℝ) := by
      rw [hgcd, hdet]
      norm_num
    simpa [hfrac] using h
  exact ⟨hdet, hgcd, hncyc, hprim, hpinv⟩

end Witnesses

end LinearAlgebra.MoorePenroseInterop

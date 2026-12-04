module

public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Analysis.Matrix.Cholesky
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.LDL
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Unitary Tall SVD, Gram Reduction, Condition Squaring, and Positive-Definite Upper Cholesky

For finite matrices over an `RCLike` scalar field `𝕜` ($\mathbb{R}$ or $\mathbb{C}$), this module
lifts the operator singular value decomposition and Hermitian spectral theorem into reusable matrix
factorization, conditioning, and Cholesky uniqueness APIs:

1. **Tall/rectangular unitary SVD and Gram reduction**: lifts
   `LinearMap.exists_linearIsometryEquiv_eq_comp_toLin_comp` to arbitrary tall matrices over
   `n ⊕ m` and `m ⊕ n` index sums (`Matrix.exists_unitary_tall_svd`,
   `Matrix.exists_orthogonal_tall_svd`, `Matrix.exists_unitary_tall_svd_sum_comm`,
   `Matrix.exists_orthogonal_tall_svd_sum_comm`), paired with exact Gram-reduction identities
   (`Matrix.conjTranspose_mul_self_of_tall_svd`, `Matrix.fromRows_gram_eq_of_tall_svd`, and real
   counterparts).
2. **Positive-(semi)definite unitary spectral factorization**: packages Mathlib's Hermitian
   spectral theorem into direct unitary/orthogonal diagonalizations for `Matrix.PosSemidef` and
   `Matrix.PosDef`, together with determinant, inverse, and definiteness equivalences for
   `Q * diagonal d * Qᴴ`.
3. **Gram condition-number squaring**: proves `(Aᴴ * A).l2CondNumber = A.l2CondNumber ^ 2` and
   `(A * Aᴴ).l2CondNumber = A.l2CondNumber ^ 2` over `[RCLike 𝕜]` and `ℝ`, plus factor-equation and
   `Matrix.PosDef` invertibility-with-squaring corollaries.
4. **Upper-triangular positive-definite Cholesky uniqueness and inverse API**: proves uniqueness
   of upper-triangular positive-diagonal Gram factors
   (`Matrix.IsUpperTriangular.eq_of_conjTranspose_mul_self_eq`,
   `Matrix.IsUpperTriangular.eq_of_transpose_mul_self_eq`), `∃!` existence
   (`Matrix.PosDef.existsUnique_isUpperTriangular_conjTranspose_mul_self` and real specialization),
   canonical unique factor `Matrix.PosDef.choleskyUpper`, invertibility criteria, and inverse Gram
   factorization `S⁻¹ = R⁻¹ * (Rᴴ)⁻¹`.
5. **Non-vacuity and sharpness witnesses**: explicit `Fin 2` witnesses for tall SVD Gram reduction,
   strict normal-equation condition squaring, positive-definite upper Cholesky uniqueness and
   sign-flip non-uniqueness without diagonal positivity, and PD/PSD/indefinite separation.

## Main declarations

- `Matrix.exists_unitary_tall_svd`, `Matrix.exists_orthogonal_tall_svd`,
  `Matrix.exists_unitary_tall_svd_sum_comm`, `Matrix.exists_orthogonal_tall_svd_sum_comm`,
  `Matrix.conjTranspose_mul_self_of_tall_svd`, `Matrix.fromRows_gram_eq_of_tall_svd`,
  `Matrix.transpose_mul_self_of_tall_svd`, `Matrix.fromRows_transpose_mul_self_of_tall_svd`.
- `Matrix.PosSemidef.exists_unitary_mul_diagonal_mul_conjTranspose`,
  `Matrix.PosSemidef.exists_orthogonal_mul_diagonal_mul_transpose`,
  `Matrix.PosDef.exists_unitary_mul_diagonal_mul_conjTranspose`,
  `Matrix.PosDef.exists_orthogonal_mul_diagonal_mul_transpose`,
  `Matrix.det_unitary_mul_diagonal_mul_conjTranspose`,
  `Matrix.inv_unitary_mul_diagonal_mul_conjTranspose`,
  `Matrix.posDef_unitary_mul_diagonal_mul_conjTranspose_iff`,
  `Matrix.posSemidef_unitary_mul_diagonal_mul_conjTranspose_iff`.
- `Matrix.l2CondNumber_conjTranspose_mul_self`, `Matrix.l2CondNumber_mul_conjTranspose_self`,
  `Matrix.l2CondNumber_transpose_mul_self`, `Matrix.l2CondNumber_mul_transpose_self`,
  `Matrix.PosDef.l2CondNumber_eq_sq_and_isUnit_of_eq_mul_transpose`,
  `Matrix.PosDef.l2CondNumber_eq_sq_and_isUnit_of_eq_transpose_mul`.
- `Matrix.IsUpperTriangular.eq_one_of_conjTranspose_mul_self_eq_one`,
  `Matrix.IsUpperTriangular.eq_of_conjTranspose_mul_self_eq`,
  `Matrix.IsUpperTriangular.eq_of_transpose_mul_self_eq`,
  `Matrix.PosDef.existsUnique_isUpperTriangular_conjTranspose_mul_self`,
  `Matrix.PosDef.existsUnique_isUpperTriangular_transpose_mul_self`,
  `Matrix.PosDef.choleskyUpper`, `Matrix.IsUpperTriangular.isUnit_of_diag_ne_zero`,
  `Matrix.PosDef.isUnit_of_eq_conjTranspose_mul_self`,
  `Matrix.inv_eq_inv_mul_conjTranspose_inv_of_eq_conjTranspose_mul_self`.
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

/-! ### Tall/Rectangular Unitary SVD and Gram Reduction -/

section TallSVD

/-- Helper converting a real unitary matrix `U : unitaryGroup ι ℝ` to `orthogonalGroup ι ℝ`. -/
private def unitaryGroupToOrthogonalGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℝ) : orthogonalGroup ι ℝ :=
  ⟨U, (mem_orthogonalGroup_iff _ _).mpr <| by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_unitaryGroup_iff.mp U.property)⟩

/-- Helper converting `Q : orthogonalGroup ι ℝ` to `unitaryGroup ι ℝ`. -/
private def orthogonalGroupToUnitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : orthogonalGroup ι ℝ) : unitaryGroup ι ℝ :=
  ⟨Q, mem_unitaryGroup_iff.mpr <| by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      ((mem_orthogonalGroup_iff _ _).mp Q.property)⟩

/-- **Tall unitary singular value decomposition**: every tall matrix `A : Matrix (n ⊕ m) n 𝕜` over
an `RCLike` scalar field factors as `A = W * fromRows (diagonal σ) 0 * Vᴴ` with
`W : unitaryGroup (n ⊕ m) 𝕜`, `V : unitaryGroup n 𝕜`, and `∀ i, 0 ≤ σ i`. -/
theorem exists_unitary_tall_svd {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix (n ⊕ m) n 𝕜) :
    ∃ (W : unitaryGroup (n ⊕ m) 𝕜) (V : unitaryGroup n 𝕜) (σ : n → ℝ),
      (∀ i, 0 ≤ σ i) ∧
      A = (W : Matrix (n ⊕ m) (n ⊕ m) 𝕜) *
        fromRows (diagonal fun i ↦ (σ i : 𝕜)) 0 * (V : Matrix n n 𝕜)ᴴ := by
  let e_n : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let e_m : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let e_nm : n ⊕ m ≃ Fin (Fintype.card n + Fintype.card m) :=
    (e_n.sumCongr e_m).trans finSumFinEquiv
  let b₀_n := EuclideanSpace.basisFun n 𝕜
  let b₀_nm := EuclideanSpace.basisFun (n ⊕ m) 𝕜
  let b_n := b₀_n.reindex e_n
  let b_nm := b₀_nm.reindex e_nm
  obtain ⟨U, V₀, hA⟩ := (toEuclideanLin A).exists_linearIsometryEquiv_eq_comp_toLin_comp b_n b_nm
  let σ : n → ℝ := fun i ↦ (toEuclideanLin A).singularValues (e_n i)
  have hσ_nonneg : ∀ i, 0 ≤ σ i := fun i ↦ (toEuclideanLin A).singularValues_nonneg _
  have hD_eq :
      Matrix.toLin b_n.toBasis b_nm.toBasis
        (Matrix.of fun (j : Fin (Fintype.card n + Fintype.card m)) (i : Fin (Fintype.card n)) ↦
          if (j : ℕ) = i then ((toEuclideanLin A).singularValues i : 𝕜) else 0) =
      toEuclideanLin (fromRows (diagonal fun i ↦ (σ i : 𝕜)) (0 : Matrix m n 𝕜)) := by
    refine b₀_n.toBasis.ext fun i ↦ ?_
    have hbi : b₀_n.toBasis i = b_n (e_n i) := by simp [b_n]
    rw [hbi, Matrix.toLin_of_ite_val_eq_apply
      (d := fun k ↦ ((toEuclideanLin A).singularValues k : 𝕜))]
    have hlt : ((e_n i : Fin (Fintype.card n)) : ℕ) < Fintype.card n + Fintype.card m :=
      Nat.lt_of_lt_of_le (e_n i).isLt (Nat.le_add_right _ _)
    simp only [hlt, ↓reduceDIte]
    have hfin :
        (⟨(e_n i : ℕ), hlt⟩ : Fin (Fintype.card n + Fintype.card m)) = e_nm (Sum.inl i) := by
      ext
      simp [e_nm]
    rw [hfin]
    have hbnm : b_nm (e_nm (Sum.inl i)) = b₀_nm (Sum.inl i) := by simp [b_nm]
    rw [hbnm, ← hbi, toEuclideanLin_eq_toLin_orthonormal]
    change (((toEuclideanLin A).singularValues (e_n i) : ℝ) : 𝕜) • b₀_nm (Sum.inl i) =
      Matrix.toLin b₀_n.toBasis b₀_nm.toBasis
        (fromRows (diagonal fun i ↦ (σ i : 𝕜)) (0 : Matrix m n 𝕜)) (b₀_n.toBasis i)
    rw [Matrix.toLin_self]
    rw [Finset.sum_eq_single (Sum.inl i)]
    · simp [σ]
    · rintro (r | r) _ hr
      · have hri : r ≠ i := fun h ↦ hr (congrArg Sum.inl h)
        simp [diagonal_apply_ne _ hri]
      · simp
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hcU : (U : EuclideanSpace 𝕜 (n ⊕ m) →ₗ[𝕜] EuclideanSpace 𝕜 (n ⊕ m)) =
      U.toLinearEquiv.toLinearMap := by ext x; rfl
  have hcV : (V₀ : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) =
      V₀.toLinearEquiv.toLinearMap := by ext x; rfl
  rw [hD_eq, hcU, hcV] at hA
  let W : unitaryGroup (n ⊕ m) 𝕜 :=
    ⟨U.toMatrix b₀_nm.toBasis b₀_nm.toBasis, U.toMatrix_mem_unitaryGroup b₀_nm b₀_nm⟩
  let V₁ : unitaryGroup n 𝕜 :=
    ⟨V₀.toMatrix b₀_n.toBasis b₀_n.toBasis, V₀.toMatrix_mem_unitaryGroup b₀_n b₀_n⟩
  refine ⟨W, star V₁, σ, hσ_nonneg, ?_⟩
  have hVstar : ((star V₁ : unitaryGroup n 𝕜) : Matrix n n 𝕜)ᴴ =
      (V₁ : Matrix n n 𝕜) := by
    change ((V₁ : Matrix n n 𝕜)ᴴ)ᴴ = (V₁ : Matrix n n 𝕜)
    exact conjTranspose_conjTranspose _
  rw [hVstar]
  have hmat := congrArg (LinearMap.toMatrix b₀_n.toBasis b₀_nm.toBasis) hA
  simpa only [b₀_n, b₀_nm, W, V₁, toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_comp b₀_n.toBasis b₀_n.toBasis b₀_nm.toBasis,
    LinearMap.toMatrix_comp b₀_n.toBasis b₀_nm.toBasis b₀_nm.toBasis,
    LinearMap.toMatrix_toLin, Matrix.mul_assoc] using hmat

/-- **Real tall orthogonal singular value decomposition**: every tall real matrix
`A : Matrix (n ⊕ m) n ℝ` factors as `A = W * fromRows (diagonal σ) 0 * Vᵀ` with
`W : orthogonalGroup (n ⊕ m) ℝ`, `V : orthogonalGroup n ℝ`, and `∀ i, 0 ≤ σ i`. -/
theorem exists_orthogonal_tall_svd {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix (n ⊕ m) n ℝ) :
    ∃ (W : orthogonalGroup (n ⊕ m) ℝ) (V : orthogonalGroup n ℝ) (σ : n → ℝ),
      (∀ i, 0 ≤ σ i) ∧
      A = (W : Matrix (n ⊕ m) (n ⊕ m) ℝ) * fromRows (diagonal σ) 0 * (V : Matrix n n ℝ)ᵀ := by
  obtain ⟨W, V, σ, hσ, hA⟩ := exists_unitary_tall_svd A
  refine ⟨unitaryGroupToOrthogonalGroup W, unitaryGroupToOrthogonalGroup V, σ, hσ, ?_⟩
  simpa only [unitaryGroupToOrthogonalGroup, conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, id_eq] using hA

/-- **Row-swapped tall unitary singular value decomposition**: every matrix `A : Matrix (m ⊕ n) n 𝕜`
with the `m`-block on top and the `n`-block on the bottom factors as
`A = W * fromRows (diagonal σ) 0 * Vᴴ` with `Wᴴ * W = 1`, `W * Wᴴ = 1`, `V : unitaryGroup n 𝕜`,
and `∀ i, 0 ≤ σ i`. -/
theorem exists_unitary_tall_svd_sum_comm {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix (m ⊕ n) n 𝕜) :
    ∃ (W : Matrix (m ⊕ n) (n ⊕ m) 𝕜) (V : unitaryGroup n 𝕜) (σ : n → ℝ),
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ (∀ i, 0 ≤ σ i) ∧
      A = W * fromRows (diagonal fun i ↦ (σ i : 𝕜)) 0 * (V : Matrix n n 𝕜)ᴴ := by
  let A' : Matrix (n ⊕ m) n 𝕜 := A.submatrix (Equiv.sumComm n m) id
  obtain ⟨W₀, V, σ, hσ, hA'⟩ := exists_unitary_tall_svd A'
  let W : Matrix (m ⊕ n) (n ⊕ m) 𝕜 :=
    (W₀ : Matrix (n ⊕ m) (n ⊕ m) 𝕜).submatrix (Equiv.sumComm m n) id
  have hW₀_left : (W₀ : Matrix (n ⊕ m) (n ⊕ m) 𝕜)ᴴ * (W₀ : Matrix (n ⊕ m) (n ⊕ m) 𝕜) = 1 :=
    mem_unitaryGroup_iff'.mp W₀.property
  have hW₀_right : (W₀ : Matrix (n ⊕ m) (n ⊕ m) 𝕜) * (W₀ : Matrix (n ⊕ m) (n ⊕ m) 𝕜)ᴴ = 1 :=
    mem_unitaryGroup_iff.mp W₀.property
  have hW_left : Wᴴ * W = 1 := by
    ext i j
    have hmul : ((W₀ : Matrix (n ⊕ m) (n ⊕ m) 𝕜)ᴴ * (W₀ : Matrix (n ⊕ m) (n ⊕ m) 𝕜)) i j =
        (1 : Matrix (n ⊕ m) (n ⊕ m) 𝕜) i j := congrArg (fun M ↦ M i j) hW₀_left
    rw [← hmul]
    simp only [W, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
    exact (Equiv.sumComm m n).sum_comp
      (fun k ↦ star ((W₀ : Matrix (n ⊕ m) (n ⊕ m) 𝕜) k i) * (W₀ : Matrix (n ⊕ m) (n ⊕ m) 𝕜) k j)
  have hW_right : W * Wᴴ = 1 := by
    ext i j
    have hmul : ((W₀ : Matrix (n ⊕ m) (n ⊕ m) 𝕜) * (W₀ : Matrix (n ⊕ m) (n ⊕ m) 𝕜)ᴴ)
          (Equiv.sumComm m n i) (Equiv.sumComm m n j) =
        (1 : Matrix (n ⊕ m) (n ⊕ m) 𝕜) (Equiv.sumComm m n i) (Equiv.sumComm m n j) :=
      congrArg (fun M ↦ M (Equiv.sumComm m n i) (Equiv.sumComm m n j)) hW₀_right
    have hone : (1 : Matrix (n ⊕ m) (n ⊕ m) 𝕜) (Equiv.sumComm m n i) (Equiv.sumComm m n j) =
        (1 : Matrix (m ⊕ n) (m ⊕ n) 𝕜) i j := by
      simp only [Matrix.one_apply, Equiv.apply_eq_iff_eq]
    rw [← hone, ← hmul]
    simp only [W, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
  have hA : A = W * fromRows (diagonal fun i ↦ (σ i : 𝕜)) 0 * (V : Matrix n n 𝕜)ᴴ := by
    ext i j
    have hsub := congrArg (fun M : Matrix (n ⊕ m) n 𝕜 ↦ M (Equiv.sumComm m n i) j) hA'
    have hA_eq : A' (Equiv.sumComm m n i) j = A i j := by
      cases i <;> rfl
    rw [hA_eq] at hsub
    simpa only [W, Matrix.mul_assoc, Matrix.mul_apply, submatrix_apply, id_eq] using hsub
  exact ⟨W, V, σ, hW_left, hW_right, hσ, hA⟩

/-- **Real row-swapped tall orthogonal singular value decomposition**: every real matrix
`A : Matrix (m ⊕ n) n ℝ` factors as `A = W * fromRows (diagonal σ) 0 * Vᵀ` with `Wᵀ * W = 1`,
`W * Wᵀ = 1`, `V : orthogonalGroup n ℝ`, and `∀ i, 0 ≤ σ i`. -/
theorem exists_orthogonal_tall_svd_sum_comm {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix (m ⊕ n) n ℝ) :
    ∃ (W : Matrix (m ⊕ n) (n ⊕ m) ℝ) (V : orthogonalGroup n ℝ) (σ : n → ℝ),
      Wᵀ * W = 1 ∧ W * Wᵀ = 1 ∧ (∀ i, 0 ≤ σ i) ∧
      A = W * fromRows (diagonal σ) 0 * (V : Matrix n n ℝ)ᵀ := by
  obtain ⟨W, V, σ, hWl, hWr, hσ, hA⟩ := exists_unitary_tall_svd_sum_comm A
  refine ⟨W, unitaryGroupToOrthogonalGroup V, σ, ?_, ?_, hσ, ?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial] using hWl
  · simpa only [conjTranspose_eq_transpose_of_trivial] using hWr
  · simpa only [unitaryGroupToOrthogonalGroup, conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, id_eq] using hA

/-- **Gram reduction from a tall unitary SVD**: if `Wᴴ * W = 1` and
`A = W * fromRows (diagonal σ) 0 * Vᴴ`, then `Aᴴ * A = V * diagonal (σ ^ 2) * Vᴴ`. -/
theorem conjTranspose_mul_self_of_tall_svd {𝕜 r m n : Type*} [RCLike 𝕜]
    [Fintype r] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix r n 𝕜} {W : Matrix r (n ⊕ m) 𝕜} {V : Matrix n n 𝕜} {σ : n → ℝ}
    (hW : Wᴴ * W = 1) (hA : A = W * fromRows (diagonal fun i ↦ (σ i : 𝕜)) 0 * Vᴴ) :
    Aᴴ * A = V * diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : 𝕜)) * Vᴴ := by
  let D : Matrix n n 𝕜 := diagonal fun i ↦ (σ i : 𝕜)
  have hDD : Dᴴ * D = diagonal fun i ↦ ((σ i ^ 2 : ℝ) : 𝕜) := by
    simp only [D, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    simp [sq, RCLike.star_def]
  have hfrom : (fromRows D (0 : Matrix m n 𝕜))ᴴ * fromRows D (0 : Matrix m n 𝕜) =
      diagonal fun i ↦ ((σ i ^ 2 : ℝ) : 𝕜) := by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
      conjTranspose_zero, Matrix.zero_mul, add_zero, hDD]
  calc Aᴴ * A
      = V * ((fromRows D (0 : Matrix m n 𝕜))ᴴ * (Wᴴ * W) *
          fromRows D (0 : Matrix m n 𝕜)) * Vᴴ := by
        rw [hA, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
        simp only [D, Matrix.mul_assoc]
    _ = V * diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : 𝕜)) * Vᴴ := by
        rw [hW, Matrix.mul_one, hfrom]

/-- **Stacked-block Gram reduction from a tall unitary SVD**: if `Wᴴ * W = 1` and
`fromRows B₁ B₂ = W * fromRows (diagonal σ) 0 * Vᴴ`, then
`B₁ᴴ * B₁ + B₂ᴴ * B₂ = V * diagonal (σ ^ 2) * Vᴴ`. -/
theorem fromRows_gram_eq_of_tall_svd {𝕜 m₁ m₂ m n : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype m₂] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {B₁ : Matrix m₁ n 𝕜} {B₂ : Matrix m₂ n 𝕜} {W : Matrix (m₁ ⊕ m₂) (n ⊕ m) 𝕜}
    {V : Matrix n n 𝕜} {σ : n → ℝ} (hW : Wᴴ * W = 1)
    (hB : fromRows B₁ B₂ = W * fromRows (diagonal fun i ↦ (σ i : 𝕜)) 0 * Vᴴ) :
    B₁ᴴ * B₁ + B₂ᴴ * B₂ = V * diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : 𝕜)) * Vᴴ := by
  have hgram : (fromRows B₁ B₂)ᴴ * fromRows B₁ B₂ = B₁ᴴ * B₁ + B₂ᴴ * B₂ := by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  rw [← hgram]
  exact conjTranspose_mul_self_of_tall_svd hW hB

/-- **Real Gram reduction from a tall orthogonal SVD**: if `Wᵀ * W = 1` and
`A = W * fromRows (diagonal σ) 0 * Vᵀ`, then `Aᵀ * A = V * diagonal (σ ^ 2) * Vᵀ`. -/
theorem transpose_mul_self_of_tall_svd {r m n : Type*}
    [Fintype r] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix r n ℝ} {W : Matrix r (n ⊕ m) ℝ} {V : Matrix n n ℝ} {σ : n → ℝ}
    (hW : Wᵀ * W = 1) (hA : A = W * fromRows (diagonal σ) 0 * Vᵀ) :
    Aᵀ * A = V * diagonal (fun i ↦ σ i ^ 2) * Vᵀ := by
  have h := conjTranspose_mul_self_of_tall_svd (𝕜 := ℝ)
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hW)
    (by
      simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] using hA)
  simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] using h

/-- **Real stacked-block Gram reduction from a tall orthogonal SVD**: if `Wᵀ * W = 1` and
`fromRows B₁ B₂ = W * fromRows (diagonal σ) 0 * Vᵀ`, then
`B₁ᵀ * B₁ + B₂ᵀ * B₂ = V * diagonal (σ ^ 2) * Vᵀ`. -/
theorem fromRows_transpose_mul_self_of_tall_svd {m₁ m₂ m n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {B₁ : Matrix m₁ n ℝ} {B₂ : Matrix m₂ n ℝ} {W : Matrix (m₁ ⊕ m₂) (n ⊕ m) ℝ}
    {V : Matrix n n ℝ} {σ : n → ℝ} (hW : Wᵀ * W = 1)
    (hB : fromRows B₁ B₂ = W * fromRows (diagonal σ) 0 * Vᵀ) :
    B₁ᵀ * B₁ + B₂ᵀ * B₂ = V * diagonal (fun i ↦ σ i ^ 2) * Vᵀ := by
  have h := fromRows_gram_eq_of_tall_svd (𝕜 := ℝ)
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hW)
    (by
      simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] using hB)
  simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] using h

end TallSVD

/-! ### Positive-(Semi)Definite Spectral Unitary Factorization -/

section SpectralFactorization

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Every positive-semidefinite matrix `P` over an `RCLike` field admits a unitary spectral
factorization `P = Q * diagonal d * Qᴴ` with `Q : unitaryGroup n 𝕜` and `∀ i, 0 ≤ d i`. -/
theorem PosSemidef.exists_unitary_mul_diagonal_mul_conjTranspose {P : Matrix n n 𝕜}
    (hP : P.PosSemidef) :
    ∃ (Q : unitaryGroup n 𝕜) (d : n → ℝ), (∀ i, 0 ≤ d i) ∧
      P = (Q : Matrix n n 𝕜) * diagonal (fun i ↦ (d i : 𝕜)) * (Q : Matrix n n 𝕜)ᴴ := by
  refine ⟨hP.isHermitian.eigenvectorUnitary, hP.isHermitian.eigenvalues,
    hP.eigenvalues_nonneg, ?_⟩
  simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
    hP.isHermitian.spectral_theorem

/-- Every real positive-semidefinite matrix `P` admits an orthogonal spectral factorization
`P = Q * diagonal d * Qᵀ` with `Q : orthogonalGroup n ℝ` and `∀ i, 0 ≤ d i`. -/
theorem PosSemidef.exists_orthogonal_mul_diagonal_mul_transpose {P : Matrix n n ℝ}
    (hP : P.PosSemidef) :
    ∃ (Q : orthogonalGroup n ℝ) (d : n → ℝ), (∀ i, 0 ≤ d i) ∧
      P = (Q : Matrix n n ℝ) * diagonal d * (Q : Matrix n n ℝ)ᵀ := by
  obtain ⟨Q, d, hd, hPeq⟩ := hP.exists_unitary_mul_diagonal_mul_conjTranspose
  refine ⟨unitaryGroupToOrthogonalGroup Q, d, hd, ?_⟩
  simpa only [unitaryGroupToOrthogonalGroup, conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, id_eq] using hPeq

/-- Every positive-definite matrix `P` over an `RCLike` field admits a unitary spectral
factorization `P = Q * diagonal d * Qᴴ` with `Q : unitaryGroup n 𝕜` and `∀ i, 0 < d i`. -/
theorem PosDef.exists_unitary_mul_diagonal_mul_conjTranspose {P : Matrix n n 𝕜}
    (hP : P.PosDef) :
    ∃ (Q : unitaryGroup n 𝕜) (d : n → ℝ), (∀ i, 0 < d i) ∧
      P = (Q : Matrix n n 𝕜) * diagonal (fun i ↦ (d i : 𝕜)) * (Q : Matrix n n 𝕜)ᴴ := by
  refine ⟨hP.isHermitian.eigenvectorUnitary, hP.isHermitian.eigenvalues,
    hP.eigenvalues_pos, ?_⟩
  simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
    hP.isHermitian.spectral_theorem

/-- Every real positive-definite matrix `P` admits an orthogonal spectral factorization
`P = Q * diagonal d * Qᵀ` with `Q : orthogonalGroup n ℝ` and `∀ i, 0 < d i`. -/
theorem PosDef.exists_orthogonal_mul_diagonal_mul_transpose {P : Matrix n n ℝ}
    (hP : P.PosDef) :
    ∃ (Q : orthogonalGroup n ℝ) (d : n → ℝ), (∀ i, 0 < d i) ∧
      P = (Q : Matrix n n ℝ) * diagonal d * (Q : Matrix n n ℝ)ᵀ := by
  obtain ⟨Q, d, hd, hPeq⟩ := hP.exists_unitary_mul_diagonal_mul_conjTranspose
  refine ⟨unitaryGroupToOrthogonalGroup Q, d, hd, ?_⟩
  simpa only [unitaryGroupToOrthogonalGroup, conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, id_eq] using hPeq

/-- Determinant of a unitarily diagonalized matrix `Q * diagonal d * Qᴴ`. -/
theorem det_unitary_mul_diagonal_mul_conjTranspose (Q : unitaryGroup n 𝕜) (d : n → 𝕜) :
    ((Q : Matrix n n 𝕜) * diagonal d * (Q : Matrix n n 𝕜)ᴴ).det = ∏ i, d i := by
  have hQ : (Q : Matrix n n 𝕜)ᴴ * (Q : Matrix n n 𝕜) = 1 :=
    mem_unitaryGroup_iff'.mp Q.property
  rw [det_mul, mul_comm, ← det_mul, ← Matrix.mul_assoc, hQ, Matrix.one_mul, det_diagonal]

/-- Determinant of an orthogonally diagonalized real matrix `Q * diagonal d * Qᵀ`. -/
theorem det_orthogonal_mul_diagonal_mul_transpose (Q : orthogonalGroup n ℝ) (d : n → ℝ) :
    ((Q : Matrix n n ℝ) * diagonal d * (Q : Matrix n n ℝ)ᵀ).det = ∏ i, d i := by
  simpa only [orthogonalGroupToUnitaryGroup, conjTranspose_eq_transpose_of_trivial] using
    det_unitary_mul_diagonal_mul_conjTranspose (orthogonalGroupToUnitaryGroup Q) d

/-- Inverse of a unitarily diagonalized matrix `Q * diagonal d * Qᴴ` with nonzero diagonal entries
`d`. -/
theorem inv_unitary_mul_diagonal_mul_conjTranspose (Q : unitaryGroup n 𝕜) {d : n → 𝕜}
    (hd : ∀ i, d i ≠ 0) :
    ((Q : Matrix n n 𝕜) * diagonal d * (Q : Matrix n n 𝕜)ᴴ)⁻¹ =
      (Q : Matrix n n 𝕜) * diagonal (fun i ↦ (d i)⁻¹) * (Q : Matrix n n 𝕜)ᴴ := by
  have hQl : (Q : Matrix n n 𝕜)ᴴ * (Q : Matrix n n 𝕜) = 1 := mem_unitaryGroup_iff'.mp Q.property
  have hQr : (Q : Matrix n n 𝕜) * (Q : Matrix n n 𝕜)ᴴ = 1 := mem_unitaryGroup_iff.mp Q.property
  have hD : diagonal d * diagonal (fun i ↦ (d i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hd i)
  refine Matrix.inv_eq_right_inv ?_
  calc (Q : Matrix n n 𝕜) * diagonal d * (Q : Matrix n n 𝕜)ᴴ *
        ((Q : Matrix n n 𝕜) * diagonal (fun i ↦ (d i)⁻¹) * (Q : Matrix n n 𝕜)ᴴ)
      = (Q : Matrix n n 𝕜) * (diagonal d * ((Q : Matrix n n 𝕜)ᴴ * (Q : Matrix n n 𝕜)) *
          diagonal (fun i ↦ (d i)⁻¹)) * (Q : Matrix n n 𝕜)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hQl, Matrix.mul_one, hD, Matrix.mul_one, hQr]

/-- Inverse of an orthogonally diagonalized real matrix `Q * diagonal d * Qᵀ` with nonzero diagonal
entries `d`. -/
theorem inv_orthogonal_mul_diagonal_mul_transpose (Q : orthogonalGroup n ℝ) {d : n → ℝ}
    (hd : ∀ i, d i ≠ 0) :
    ((Q : Matrix n n ℝ) * diagonal d * (Q : Matrix n n ℝ)ᵀ)⁻¹ =
      (Q : Matrix n n ℝ) * diagonal (fun i ↦ (d i)⁻¹) * (Q : Matrix n n ℝ)ᵀ := by
  simpa only [orthogonalGroupToUnitaryGroup, conjTranspose_eq_transpose_of_trivial] using
    inv_unitary_mul_diagonal_mul_conjTranspose (orthogonalGroupToUnitaryGroup Q) hd

/-- Positive definiteness of `Q * diagonal d * Qᴴ` is equivalent to strict positivity of all real
diagonal entries `d`. -/
theorem posDef_unitary_mul_diagonal_mul_conjTranspose_iff (Q : unitaryGroup n 𝕜) (d : n → ℝ) :
    ((Q : Matrix n n 𝕜) * diagonal (fun i ↦ (d i : 𝕜)) * (Q : Matrix n n 𝕜)ᴴ).PosDef ↔
      ∀ i, 0 < d i := by
  simpa only [star_eq_conjTranspose, RCLike.ofReal_pos] using
    (Matrix.IsUnit.posDef_star_right_conjugate_iff (Unitary.isUnit_coe (U := Q))
      (x := diagonal (fun i ↦ (d i : 𝕜)))).trans posDef_diagonal_iff

/-- Over `ℝ`, positive definiteness of `Q * diagonal d * Qᵀ` is equivalent to `∀ i, 0 < d i`. -/
theorem posDef_orthogonal_mul_diagonal_mul_transpose_iff (Q : orthogonalGroup n ℝ) (d : n → ℝ) :
    ((Q : Matrix n n ℝ) * diagonal d * (Q : Matrix n n ℝ)ᵀ).PosDef ↔ ∀ i, 0 < d i := by
  simpa only [orthogonalGroupToUnitaryGroup, conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, id_eq] using
    posDef_unitary_mul_diagonal_mul_conjTranspose_iff (orthogonalGroupToUnitaryGroup Q) d

/-- Positive semidefiniteness of `Q * diagonal d * Qᴴ` is equivalent to nonnegativity of all real
diagonal entries `d`. -/
theorem posSemidef_unitary_mul_diagonal_mul_conjTranspose_iff (Q : unitaryGroup n 𝕜) (d : n → ℝ) :
    ((Q : Matrix n n 𝕜) * diagonal (fun i ↦ (d i : 𝕜)) * (Q : Matrix n n 𝕜)ᴴ).PosSemidef ↔
      ∀ i, 0 ≤ d i := by
  simpa only [star_eq_conjTranspose, RCLike.ofReal_nonneg] using
    (Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe (U := Q))
      (x := diagonal (fun i ↦ (d i : 𝕜)))).trans posSemidef_diagonal_iff

/-- Over `ℝ`, positive semidefiniteness of `Q * diagonal d * Qᵀ` is equivalent to
`∀ i, 0 ≤ d i`. -/
theorem posSemidef_orthogonal_mul_diagonal_mul_transpose_iff (Q : orthogonalGroup n ℝ) (d : n → ℝ) :
    ((Q : Matrix n n ℝ) * diagonal d * (Q : Matrix n n ℝ)ᵀ).PosSemidef ↔ ∀ i, 0 ≤ d i := by
  simpa only [orthogonalGroupToUnitaryGroup, conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, id_eq] using
    posSemidef_unitary_mul_diagonal_mul_conjTranspose_iff (orthogonalGroupToUnitaryGroup Q) d

end SpectralFactorization

/-! ### Gram Condition-Number Squaring -/

section GramConditioning

open scoped Matrix.Norms.L2Operator

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Gram condition-number squaring (left Gram)**: forming `Aᴴ * A` squares the Euclidean spectral
condition number: `(Aᴴ * A).l2CondNumber = A.l2CondNumber ^ 2`. -/
@[simp, grind =] theorem l2CondNumber_conjTranspose_mul_self (A : Matrix n n 𝕜) :
    (Aᴴ * A).l2CondNumber = A.l2CondNumber ^ 2 := by
  rw [l2CondNumber_def, l2CondNumber_def, Matrix.mul_inv_rev, ← conjTranspose_nonsing_inv,
    l2_opNorm_conjTranspose_mul_self_sq]
  have hinv : ‖A⁻¹ * (A⁻¹)ᴴ‖ = ‖A⁻¹‖ ^ 2 := by
    simpa only [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] using
      l2_opNorm_conjTranspose_mul_self_sq A⁻¹ᴴ
  rw [hinv, mul_pow]

/-- **Gram condition-number squaring (right Gram)**: forming `A * Aᴴ` squares the Euclidean
spectral condition number: `(A * Aᴴ).l2CondNumber = A.l2CondNumber ^ 2`. -/
@[simp, grind =] theorem l2CondNumber_mul_conjTranspose_self (A : Matrix n n 𝕜) :
    (A * Aᴴ).l2CondNumber = A.l2CondNumber ^ 2 := by
  simpa only [conjTranspose_conjTranspose, l2CondNumber_conjTranspose] using
    l2CondNumber_conjTranspose_mul_self Aᴴ

/-- Real specialization: `(Aᵀ * A).l2CondNumber = A.l2CondNumber ^ 2`. -/
@[simp, grind =] theorem l2CondNumber_transpose_mul_self (A : Matrix n n ℝ) :
    (Aᵀ * A).l2CondNumber = A.l2CondNumber ^ 2 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using l2CondNumber_conjTranspose_mul_self A

/-- Real specialization: `(A * Aᵀ).l2CondNumber = A.l2CondNumber ^ 2`. -/
@[simp, grind =] theorem l2CondNumber_mul_transpose_self (A : Matrix n n ℝ) :
    (A * Aᵀ).l2CondNumber = A.l2CondNumber ^ 2 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using l2CondNumber_mul_conjTranspose_self A

/-- If `P = Aᴴ * A`, then `P.l2CondNumber = A.l2CondNumber ^ 2`. -/
theorem l2CondNumber_eq_sq_of_eq_conjTranspose_mul_self {P A : Matrix n n 𝕜} (hP : P = Aᴴ * A) :
    P.l2CondNumber = A.l2CondNumber ^ 2 := by rw [hP, l2CondNumber_conjTranspose_mul_self]

/-- If `P = A * Aᴴ`, then `P.l2CondNumber = A.l2CondNumber ^ 2`. -/
theorem l2CondNumber_eq_sq_of_eq_mul_conjTranspose {P A : Matrix n n 𝕜} (hP : P = A * Aᴴ) :
    P.l2CondNumber = A.l2CondNumber ^ 2 := by rw [hP, l2CondNumber_mul_conjTranspose_self]

/-- Real specialization: if `P = Aᵀ * A`, then `P.l2CondNumber = A.l2CondNumber ^ 2`. -/
theorem l2CondNumber_eq_sq_of_eq_transpose_mul {P A : Matrix n n ℝ} (hP : P = Aᵀ * A) :
    P.l2CondNumber = A.l2CondNumber ^ 2 := by rw [hP, l2CondNumber_transpose_mul_self]

/-- Real specialization: if `P = A * Aᵀ`, then `P.l2CondNumber = A.l2CondNumber ^ 2`. -/
theorem l2CondNumber_eq_sq_of_eq_mul_transpose {P A : Matrix n n ℝ} (hP : P = A * Aᵀ) :
    P.l2CondNumber = A.l2CondNumber ^ 2 := by rw [hP, l2CondNumber_mul_transpose_self]

end GramConditioning

/-! ### Upper-Triangular Positive-Definite Cholesky Uniqueness and Inverse API -/

section UpperCholeskyUniqueness

/-- An upper-triangular matrix over a field with nonzero diagonal entries is invertible. -/
theorem IsUpperTriangular.isUnit_of_diag_ne_zero {K n : Type*} [Field K]
    [Fintype n] [LinearOrder n] {R : Matrix n n K} (hR : R.IsUpperTriangular)
    (hdiag : ∀ i, R i i ≠ 0) : IsUnit R := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hR, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i

/-- Any square factor `R` with `S = Rᴴ * R` for a positive-definite matrix `S` is invertible. -/
theorem PosDef.isUnit_of_eq_conjTranspose_mul_self {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {S R : Matrix n n 𝕜} (hS : S.PosDef) (hSR : S = Rᴴ * R) :
    IsUnit R := by
  have hdet : IsUnit (Rᴴ * R).det := hSR ▸ (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  rw [det_mul] at hdet
  exact (Matrix.isUnit_iff_isUnit_det R).mpr (isUnit_of_mul_isUnit_right hdet)

/-- Real specialization: any square factor `R` with `S = Rᵀ * R` for a positive-definite real
matrix `S` is invertible. -/
theorem PosDef.isUnit_of_eq_transpose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {S R : Matrix n n ℝ} (hS : S.PosDef) (hSR : S = Rᵀ * R) : IsUnit R :=
  hS.isUnit_of_eq_conjTranspose_mul_self
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hSR)

/-- Any square factor `L` with `S = L * Lᴴ` for a positive-definite matrix `S` is invertible. -/
theorem PosDef.isUnit_of_eq_mul_conjTranspose_self {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {S L : Matrix n n 𝕜} (hS : S.PosDef) (hSL : S = L * Lᴴ) :
    IsUnit L := by
  have hdet : IsUnit (L * Lᴴ).det := hSL ▸ (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  rw [det_mul] at hdet
  exact (Matrix.isUnit_iff_isUnit_det L).mpr (isUnit_of_mul_isUnit_left hdet)

/-- Real specialization: any square factor `L` with `S = L * Lᵀ` for a positive-definite real
matrix `S` is invertible. -/
theorem PosDef.isUnit_of_eq_mul_transpose_self {n : Type*} [Fintype n] [DecidableEq n]
    {S L : Matrix n n ℝ} (hS : S.PosDef) (hSL : S = L * Lᵀ) : IsUnit L :=
  hS.isUnit_of_eq_mul_conjTranspose_self
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hSL)

/-- For a real positive-definite matrix `P = L * Lᵀ`, the factor `L` is invertible and
`P.l2CondNumber = L.l2CondNumber ^ 2`. -/
theorem PosDef.l2CondNumber_eq_sq_and_isUnit_of_eq_mul_transpose {n : Type*} [Fintype n]
    [DecidableEq n] {P L : Matrix n n ℝ} (hP : P.PosDef) (hPL : P = L * Lᵀ) :
    P.l2CondNumber = L.l2CondNumber ^ 2 ∧ IsUnit L :=
  ⟨l2CondNumber_eq_sq_of_eq_mul_transpose hPL, hP.isUnit_of_eq_mul_transpose_self hPL⟩

/-- For a real positive-definite matrix `P = Rᵀ * R`, the factor `R` is invertible and
`P.l2CondNumber = R.l2CondNumber ^ 2`. -/
theorem PosDef.l2CondNumber_eq_sq_and_isUnit_of_eq_transpose_mul {n : Type*} [Fintype n]
    [DecidableEq n] {P R : Matrix n n ℝ} (hP : P.PosDef) (hPR : P = Rᵀ * R) :
    P.l2CondNumber = R.l2CondNumber ^ 2 ∧ IsUnit R :=
  ⟨l2CondNumber_eq_sq_of_eq_transpose_mul hPR, hP.isUnit_of_eq_transpose_mul_self hPR⟩

/-- Inverse Gram factorization: if `S = Rᴴ * R`, then `S⁻¹ = R⁻¹ * (Rᴴ)⁻¹`. -/
theorem inv_eq_inv_mul_conjTranspose_inv_of_eq_conjTranspose_mul_self {R₀ n : Type*}
    [CommRing R₀] [StarRing R₀] [Fintype n] [DecidableEq n] {S R : Matrix n n R₀}
    (hSR : S = Rᴴ * R) : S⁻¹ = R⁻¹ * (Rᴴ)⁻¹ := by rw [hSR, Matrix.mul_inv_rev]

/-- Inverse Gram factorization with conjugate transpose outside: if `S = Rᴴ * R`, then
`S⁻¹ = R⁻¹ * (R⁻¹)ᴴ`. -/
theorem inv_eq_inv_mul_conjTranspose_of_eq_conjTranspose_mul_self {R₀ n : Type*}
    [CommRing R₀] [StarRing R₀] [Fintype n] [DecidableEq n] {S R : Matrix n n R₀}
    (hSR : S = Rᴴ * R) : S⁻¹ = R⁻¹ * (R⁻¹)ᴴ := by
  rw [hSR, Matrix.mul_inv_rev, conjTranspose_nonsing_inv]

/-- Real inverse Gram factorization: if `S = Rᵀ * R`, then `S⁻¹ = R⁻¹ * (Rᵀ)⁻¹`. -/
theorem inv_eq_inv_mul_transpose_inv_of_eq_transpose_mul_self {R₀ n : Type*}
    [CommRing R₀] [Fintype n] [DecidableEq n] {S R : Matrix n n R₀} (hSR : S = Rᵀ * R) :
    S⁻¹ = R⁻¹ * (Rᵀ)⁻¹ := by rw [hSR, Matrix.mul_inv_rev]

/-- Real inverse Gram factorization with transpose outside: if `S = Rᵀ * R`, then
`S⁻¹ = R⁻¹ * (R⁻¹)ᵀ`. -/
theorem inv_eq_inv_mul_transpose_of_eq_transpose_mul_self {R₀ n : Type*}
    [CommRing R₀] [Fintype n] [DecidableEq n] {S R : Matrix n n R₀} (hSR : S = Rᵀ * R) :
    S⁻¹ = R⁻¹ * (R⁻¹)ᵀ := by rw [hSR, Matrix.mul_inv_rev, transpose_nonsing_inv]

/-- An upper-triangular unitary matrix over an `RCLike` scalar field with nonnegative diagonal
entries is the identity matrix. -/
theorem IsUpperTriangular.eq_one_of_conjTranspose_mul_self_eq_one {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [LinearOrder n] {Q : Matrix n n 𝕜} (hQ : Q.IsUpperTriangular)
    (hQnonneg : ∀ i, 0 ≤ Q i i) (hQunit : Qᴴ * Q = 1) : Q = 1 := by
  let _ : Invertible Q := invertibleOfLeftInverse Q Qᴴ hQunit
  have hQhtri : Qᴴ.IsUpperTriangular := by
    rw [← Matrix.inv_eq_left_inv hQunit]
    exact Matrix.blockTriangular_inv_of_blockTriangular hQ
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hzero : Qᴴ j i = 0 := hQhtri hij
    rw [conjTranspose_apply, star_eq_zero] at hzero
    rw [hzero, Matrix.one_apply_ne hij.ne]
  · obtain ⟨x, hx0, hx⟩ := RCLike.nonneg_iff_exists_ofReal.mp (hQnonneg i)
    have hii : Qᴴ i i * Q i i = 1 := by
      rw [← mul_apply_diag_of_isUpperTriangular hQhtri hQ i, hQunit, Matrix.one_apply_eq]
    rw [conjTranspose_apply, ← hx, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul,
      ← RCLike.ofReal_one, RCLike.ofReal_inj] at hii
    have hx1 : x = 1 := by nlinarith
    rw [Matrix.one_apply_eq, ← hx, hx1, RCLike.ofReal_one]
  · rw [hQ hij, Matrix.one_apply_ne hij.ne']

/-- **Uniqueness of upper-triangular Gram Cholesky factors over `ℝ` or `ℂ`**: if `R₁, R₂` are upper
triangular with positive diagonal entries and `R₁ᴴ * R₁ = R₂ᴴ * R₂`, then `R₁ = R₂`. -/
theorem IsUpperTriangular.eq_of_conjTranspose_mul_self_eq {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [LinearOrder n] {R₁ R₂ : Matrix n n 𝕜}
    (hR₁ : R₁.IsUpperTriangular) (hR₂ : R₂.IsUpperTriangular)
    (hR₁pos : ∀ i, 0 < R₁ i i) (hR₂pos : ∀ i, 0 < R₂ i i)
    (hgram : R₁ᴴ * R₁ = R₂ᴴ * R₂) : R₁ = R₂ := by
  have hR₁det : IsUnit R₁.det :=
    (Matrix.isUnit_iff_isUnit_det R₁).mp (hR₁.isUnit_of_diag_ne_zero fun i ↦ (hR₁pos i).ne')
  let _ : Invertible R₁ := Matrix.invertibleOfIsUnitDet R₁ hR₁det
  have hR₁inv : R₁⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hR₁
  let Q : Matrix n n 𝕜 := R₂ * R₁⁻¹
  have hQnonneg : ∀ i, 0 ≤ Q i i := fun i ↦ by
    obtain ⟨x₁, hx₁pos, hx₁⟩ := RCLike.pos_iff_exists_ofReal.mp (hR₁pos i)
    obtain ⟨x₂, hx₂pos, hx₂⟩ := RCLike.pos_iff_exists_ofReal.mp (hR₂pos i)
    have hR₁inv_eq : R₁⁻¹ i i = ((x₁⁻¹ : ℝ) : 𝕜) := by
      apply mul_right_cancel₀ (b := R₁ i i) (hR₁pos i).ne'
      rw [inv_apply_diag_mul_of_isUpperTriangular hR₁ i, ← hx₁, ← RCLike.ofReal_mul,
        inv_mul_cancel₀ hx₁pos.ne', RCLike.ofReal_one]
    rw [show Q i i = R₂ i i * R₁⁻¹ i i from mul_apply_diag_of_isUpperTriangular hR₂ hR₁inv i,
      ← hx₂, hR₁inv_eq, ← RCLike.ofReal_mul, RCLike.ofReal_nonneg]
    exact mul_nonneg hx₂pos.le (inv_nonneg.mpr hx₁pos.le)
  have hR₁h_left : (R₁⁻¹)ᴴ * R₁ᴴ = 1 := by
    rw [← conjTranspose_mul, Matrix.mul_nonsing_inv R₁ hR₁det, conjTranspose_one]
  have hQunit : Qᴴ * Q = 1 := by
    calc Qᴴ * Q
        = (R₁⁻¹)ᴴ * (R₂ᴴ * R₂) * R₁⁻¹ := by simp only [Q, conjTranspose_mul, Matrix.mul_assoc]
      _ = ((R₁⁻¹)ᴴ * R₁ᴴ) * (R₁ * R₁⁻¹) := by rw [← hgram]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hR₁h_left, Matrix.mul_nonsing_inv R₁ hR₁det, Matrix.one_mul]
  have hQone : R₂ * R₁⁻¹ = 1 :=
    IsUpperTriangular.eq_one_of_conjTranspose_mul_self_eq_one (hR₂.mul hR₁inv) hQnonneg hQunit
  calc R₁ = (R₂ * R₁⁻¹) * R₁ := by rw [hQone, Matrix.one_mul]
    _ = R₂ := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul R₁ hR₁det, Matrix.mul_one]

/-- **Uniqueness of upper-triangular real/ordered-field Gram Cholesky factors**: if `R₁, R₂` over
an ordered field are upper triangular with positive diagonal entries and `R₁ᵀ * R₁ = R₂ᵀ * R₂`,
then `R₁ = R₂`. -/
theorem IsUpperTriangular.eq_of_transpose_mul_self_eq {K n : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype n] [LinearOrder n] {R₁ R₂ : Matrix n n K}
    (hR₁ : R₁.IsUpperTriangular) (hR₂ : R₂.IsUpperTriangular)
    (hR₁pos : ∀ i, 0 < R₁ i i) (hR₂pos : ∀ i, 0 < R₂ i i)
    (hgram : R₁ᵀ * R₁ = R₂ᵀ * R₂) : R₁ = R₂ := by
  have hR₁T : R₁ᵀ.IsLowerTriangular := fun _ _ hij ↦ hR₁ hij
  have hR₂T : R₂ᵀ.IsLowerTriangular := fun _ _ hij ↦ hR₂ hij
  have hT : R₁ᵀ = R₂ᵀ := hR₁T.eq_of_mul_transpose_self_eq hR₂T hR₁pos hR₂pos
    (by simpa only [transpose_transpose] using hgram)
  simpa only [transpose_transpose] using congrArg transpose hT

/-- **Existence and uniqueness of the positive-definite upper Cholesky factor**: every
positive-definite matrix `S` over `ℝ` or `ℂ` admits a unique upper-triangular matrix `R` with
positive diagonal entries such that `Rᴴ * R = S`. -/
theorem PosDef.existsUnique_isUpperTriangular_conjTranspose_mul_self {𝕜 n : Type*} [RCLike 𝕜]
    [LinearOrder n] [Fintype n] {S : Matrix n n 𝕜} (hS : S.PosDef) :
    ∃! R : Matrix n n 𝕜, R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧ Rᴴ * R = S := by
  let _ : LocallyFiniteOrderBot n :=
    LocallyFiniteOrderBot.ofIic n (fun a ↦ Finset.univ.filter (· ≤ a)) (by simp)
  obtain ⟨R, hRtri, hRpos, hRgram⟩ := hS.exists_isUpperTriangular_conjTranspose_mul_self_eq
  refine ⟨R, ⟨hRtri, hRpos, hRgram⟩, ?_⟩
  rintro R' ⟨hR'tri, hR'pos, hR'gram⟩
  exact hR'tri.eq_of_conjTranspose_mul_self_eq hRtri hR'pos hRpos (hR'gram.trans hRgram.symm)

/-- **Real existence and uniqueness of the positive-definite upper Cholesky factor**: every real
positive-definite matrix `S` admits a unique upper-triangular matrix `R` with positive diagonal
entries such that `Rᵀ * R = S`. -/
theorem PosDef.existsUnique_isUpperTriangular_transpose_mul_self {n : Type*}
    [LinearOrder n] [Fintype n] {S : Matrix n n ℝ} (hS : S.PosDef) :
    ∃! R : Matrix n n ℝ, R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧ Rᵀ * R = S := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hS.existsUnique_isUpperTriangular_conjTranspose_mul_self

namespace PosDef

variable {𝕜 n : Type*} [RCLike 𝕜] [LinearOrder n] [Fintype n]

/-- The unique upper-triangular positive-diagonal Cholesky factor `R` of a positive-definite
matrix `S` satisfying `Rᴴ * R = S`. -/
noncomputable def choleskyUpper {S : Matrix n n 𝕜} (hS : S.PosDef) : Matrix n n 𝕜 :=
  hS.existsUnique_isUpperTriangular_conjTranspose_mul_self.choose

/-- Definitional expansion of `Matrix.PosDef.choleskyUpper`. -/
theorem choleskyUpper_def {S : Matrix n n 𝕜} (hS : S.PosDef) :
    hS.choleskyUpper = hS.existsUnique_isUpperTriangular_conjTranspose_mul_self.choose := by rfl

/-- `hS.choleskyUpper` is upper triangular. -/
theorem isUpperTriangular_choleskyUpper {S : Matrix n n 𝕜} (hS : S.PosDef) :
    hS.choleskyUpper.IsUpperTriangular :=
  hS.existsUnique_isUpperTriangular_conjTranspose_mul_self.choose_spec.1.1

/-- Every diagonal entry of `hS.choleskyUpper` is strictly positive. -/
theorem choleskyUpper_diag_pos {S : Matrix n n 𝕜} (hS : S.PosDef) (i : n) :
    0 < hS.choleskyUpper i i :=
  hS.existsUnique_isUpperTriangular_conjTranspose_mul_self.choose_spec.1.2.1 i

/-- Gram reconstruction `hS.choleskyUpperᴴ * hS.choleskyUpper = S`. -/
@[simp, grind =] theorem conjTranspose_choleskyUpper_mul_self {S : Matrix n n 𝕜}
    (hS : S.PosDef) : hS.choleskyUpperᴴ * hS.choleskyUpper = S :=
  hS.existsUnique_isUpperTriangular_conjTranspose_mul_self.choose_spec.1.2.2

/-- Real Gram reconstruction `hS.choleskyUpperᵀ * hS.choleskyUpper = S`. -/
@[simp, grind =] theorem transpose_choleskyUpper_mul_self {S : Matrix n n ℝ} (hS : S.PosDef) :
    hS.choleskyUpperᵀ * hS.choleskyUpper = S := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_choleskyUpper_mul_self

/-- Any upper-triangular positive-diagonal matrix `R` with `Rᴴ * R = S` equals
`hS.choleskyUpper`. -/
theorem eq_choleskyUpper_of_isUpperTriangular {S R : Matrix n n 𝕜} (hS : S.PosDef)
    (hR : R.IsUpperTriangular) (hRpos : ∀ i, 0 < R i i) (hRgram : Rᴴ * R = S) :
    R = hS.choleskyUpper :=
  hS.existsUnique_isUpperTriangular_conjTranspose_mul_self.choose_spec.2 R ⟨hR, hRpos, hRgram⟩

/-- `hS.choleskyUpper` is invertible. -/
theorem isUnit_choleskyUpper {S : Matrix n n 𝕜} (hS : S.PosDef) : IsUnit hS.choleskyUpper :=
  hS.isUpperTriangular_choleskyUpper.isUnit_of_diag_ne_zero fun i ↦
    (hS.choleskyUpper_diag_pos i).ne'

/-- Inverse formula `S⁻¹ = hS.choleskyUpper⁻¹ * hS.choleskyUpper⁻¹ᴴ`. -/
theorem inv_eq_choleskyUpper_inv_mul_conjTranspose {S : Matrix n n 𝕜} (hS : S.PosDef) :
    S⁻¹ = hS.choleskyUpper⁻¹ * hS.choleskyUpper⁻¹ᴴ :=
  inv_eq_inv_mul_conjTranspose_of_eq_conjTranspose_mul_self
    hS.conjTranspose_choleskyUpper_mul_self.symm

/-- Condition-number squaring for the canonical upper Cholesky factor:
`S.l2CondNumber = hS.choleskyUpper.l2CondNumber ^ 2`. -/
theorem l2CondNumber_eq_sq_choleskyUpper {S : Matrix n n 𝕜} (hS : S.PosDef) :
    S.l2CondNumber = hS.choleskyUpper.l2CondNumber ^ 2 :=
  l2CondNumber_eq_sq_of_eq_conjTranspose_mul_self hS.conjTranspose_choleskyUpper_mul_self.symm

end PosDef

end UpperCholeskyUniqueness

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- Non-vacuity witness for tall orthogonal SVD and stacked-block Gram reduction on
`(Fin 2 ⊕ Fin 2) × Fin 2`: stacking `diagonal ![3, 0]` and `diagonal ![4, 2]` yields a tall matrix
whose Gram matrix is `diagonal ![25, 4]`. -/
theorem tall_svd_gram_witness_fin_two :
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 0]
    let B₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 2]
    ∃ (W : orthogonalGroup (Fin 2 ⊕ Fin 2) ℝ) (V : orthogonalGroup (Fin 2) ℝ) (σ : Fin 2 → ℝ),
      (∀ i, 0 ≤ σ i) ∧
      fromRows B₁ B₂ = (W : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) *
        fromRows (diagonal σ) 0 * (V : Matrix (Fin 2) (Fin 2) ℝ)ᵀ ∧
      (V : Matrix (Fin 2) (Fin 2) ℝ) * diagonal (fun i ↦ σ i ^ 2) *
        (V : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = diagonal ![25, 4] := by
  dsimp only
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 0]
  let B₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 2]
  obtain ⟨W, V, σ, hσ, hsvd⟩ := exists_orthogonal_tall_svd (fromRows B₁ B₂)
  have hgram := fromRows_transpose_mul_self_of_tall_svd
    ((mem_orthogonalGroup_iff' _ _).mp W.property) hsvd
  have hsum : B₁ᵀ * B₁ + B₂ᵀ * B₂ = diagonal ![25, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₁, B₂] <;> norm_num
  exact ⟨W, V, σ, hσ, hsvd, hgram.symm.trans hsum⟩

/-- Non-vacuity witness on `Fin 2` for strict condition-number squaring: `A = diagonal ![2, 1]`
satisfies `IsUnit A`, `A.l2CondNumber = 2`, `(Aᵀ * A).l2CondNumber = 4`, and
`1 < A.l2CondNumber < (Aᵀ * A).l2CondNumber`. -/
theorem l2CondNumber_transpose_mul_self_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    IsUnit A ∧ A.l2CondNumber = 2 ∧ (Aᵀ * A).l2CondNumber = 4 ∧
      1 < A.l2CondNumber ∧ A.l2CondNumber < (Aᵀ * A).l2CondNumber := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  have hAunit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]; norm_num
  have hAinv : A⁻¹ = diagonal ![((2 : ℝ)⁻¹), 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hnormA : ‖A‖ = 2 := by
    rw [show A = diagonal ![2, 1] from rfl, l2_opNorm_diagonal, Pi.norm_def]
    have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ‖(![2, 1] : Fin 2 → ℝ) i‖₊) = 2 := by
      simp [Fin.univ_succ]
    rw [hsup]; norm_num
  have hnormAinv : ‖A⁻¹‖ = 1 := by
    rw [hAinv, l2_opNorm_diagonal, Pi.norm_def]
    have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ‖(![((2 : ℝ)⁻¹), 1] : Fin 2 → ℝ) i‖₊) = 1 := by
      simp [Fin.univ_succ]
    rw [hsup]; norm_num
  have hcond : A.l2CondNumber = 2 := by rw [l2CondNumber_def, hnormA, hnormAinv, mul_one]
  have hcondSq : (Aᵀ * A).l2CondNumber = 4 := by
    rw [l2CondNumber_transpose_mul_self, hcond]; norm_num
  exact ⟨hAunit, hcond, hcondSq, by linarith, by linarith⟩

/-- Explicit `Fin 2` positive-definite upper Cholesky uniqueness and inverse witness:
for `R = [[2, 1], [0, 2]]` and `S = Rᵀ * R`, `S.PosDef`, `hS.choleskyUpper = R`, and
`S⁻¹ = R⁻¹ * R⁻¹ᵀ`. -/
theorem posDef_choleskyUpper_witness_fin_two :
    let R : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 1 else
        if i = 1 ∧ j = 1 then 2 else 0
    let S : Matrix (Fin 2) (Fin 2) ℝ := Rᵀ * R
    ∃ hS : S.PosDef, hS.choleskyUpper = R ∧ S⁻¹ = R⁻¹ * (R⁻¹)ᵀ := by
  dsimp only
  let R : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 1 else
      if i = 1 ∧ j = 1 then 2 else 0
  have hRtri : R.IsUpperTriangular := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [R]
  have hRpos : ∀ i : Fin 2, 0 < R i i := fun i ↦ by fin_cases i <;> simp [R]
  have hS : (Rᵀ * R).PosDef := by
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
      (hRtri.isUnit_of_diag_ne_zero fun i ↦ (hRpos i).ne')
    simpa only [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).conjTranspose_mul_mul_same hinj
  refine ⟨hS, (hS.eq_choleskyUpper_of_isUpperTriangular hRtri hRpos (by simp)).symm,
    inv_eq_inv_mul_transpose_of_eq_transpose_mul_self rfl⟩

/-- Sharpness witness on `Fin 2`: without diagonal positivity, upper-triangular Cholesky factors of
a positive-definite matrix are not unique (`1` and `-1` share the same Gram matrix). -/
theorem exists_ne_isUpperTriangular_transpose_mul_self_eq_fin_two :
    ∃ R₁ R₂ : Matrix (Fin 2) (Fin 2) ℝ,
      R₁.IsUpperTriangular ∧ R₂.IsUpperTriangular ∧ R₁ᵀ * R₁ = R₂ᵀ * R₂ ∧ R₁ ≠ R₂ := by
  refine ⟨1, -1, blockTriangular_one, blockTriangular_one.neg, by simp, fun h ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  norm_num at h00

/-- Separation witness on `Fin 2` for `posDef_orthogonal_mul_diagonal_mul_transpose_iff` and
`posSemidef_orthogonal_mul_diagonal_mul_transpose_iff`: exhibits a PD, a PSD non-PD, and a
non-PSD orthogonally diagonalized real matrix. -/
theorem posDef_posSemidef_orthogonal_diag_separation_fin_two :
    (diagonal (![1, 2] : Fin 2 → ℝ)).PosDef ∧
      ((diagonal (![1, 0] : Fin 2 → ℝ)).PosSemidef ∧ ¬ (diagonal (![1, 0] : Fin 2 → ℝ)).PosDef) ∧
      ¬ (diagonal (![1, -1] : Fin 2 → ℝ)).PosSemidef := by
  let Q : orthogonalGroup (Fin 2) ℝ := 1
  have hQ (d : Fin 2 → ℝ) :
      (Q : Matrix (Fin 2) (Fin 2) ℝ) * diagonal d * (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
        diagonal d := by simp [Q]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [← hQ, posDef_orthogonal_mul_diagonal_mul_transpose_iff]; intro i; fin_cases i <;> norm_num
  · rw [← hQ, posSemidef_orthogonal_mul_diagonal_mul_transpose_iff]
    intro i; fin_cases i <;> norm_num
  · rw [← hQ, posDef_orthogonal_mul_diagonal_mul_transpose_iff]
    intro h; have h1 := h 1; norm_num at h1
  · rw [← hQ, posSemidef_orthogonal_mul_diagonal_mul_transpose_iff]
    intro h; have h1 := h 1; norm_num at h1

end Witnesses

end Matrix

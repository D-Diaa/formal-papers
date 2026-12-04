/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SchurMultiplier

import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Triangular Truncation Masks and the Angelos–Cowen–Narayan Bound

For square matrices over ordered finite index types, this module defines the lower-triangular
and strictly lower-triangular `{0, 1}` masks (`Matrix.lowerTriangularMask`,
`Matrix.strictLowerMask`), Hadamard truncations (`Matrix.lowerTriangularPart`,
`Matrix.strictLowerPart`), and the symmetric lower-triangular splitting `Matrix.symmLowerSplit`.
We establish block Schur-multiplier bounds, prove the Angelos–Cowen–Narayan (1992) `O(log n)`
logarithmic bound on `Fin m` and arbitrary `[Fintype α] [LinearOrder α]`, and verify concrete
`Fin 2` non-contractivity, attainment, and splitting examples, all unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Matrix.lowerTriangularMask`: lower-triangular `{0, 1}` mask matrix on `m` with entry `1` for
  `j ≤ i` and `0` otherwise.
- `Matrix.strictLowerMask`: strictly lower-triangular `{0, 1}` mask matrix on `m` with entry `1`
  for `j < i` and `0` otherwise.
- `Matrix.lowerTriangularPart`: Hadamard truncation `lowerTriangularMask m R ⊙ A`.
- `Matrix.strictLowerPart`: strictly lower-triangular Hadamard truncation `strictLowerMask m R ⊙ A`.
- `Matrix.symmLowerSplit`: symmetric lower-triangular splitting
  `A.strictLowerPart + (1 / 2 : 𝕜) • Matrix.diagonal A.diag`.

## Main results

- `Matrix.symmLowerSplit_add_transpose_of_isSymm` and
  `Matrix.eq_symmLowerSplit_of_isLowerTriangular_of_add_transpose`: existence and uniqueness of the
  symmetric lower-triangular splitting for symmetric matrices over a characteristic-zero division
  ring.
- `Matrix.schurMultiplierNorm_fromBlocks_diag`, `Matrix.schurMultiplierNorm_fromBlocks_lowerLeft`,
  and `Matrix.schurMultiplierNorm_fromBlocks_zero₁₂_le`: block-diagonal, off-diagonal, and block
  lower-triangular Schur-multiplier norm bounds.
- `Matrix.schurMultiplierNorm_lowerTriangularMask_le_clog`,
  `Matrix.schurMultiplierNorm_strictLowerMask_le_clog`, `PaperLib.Matrix.clog_two_add_one_le`,
  `Matrix.schurMultiplierNorm_lowerTriangularMask_le_log`,
  `Matrix.schurMultiplierNorm_strictLowerMask_le_log`, `Matrix.l2_opNorm_lowerTriangularPart_le`,
  `Matrix.l2_opNorm_strictLowerPart_le`, `Matrix.l2_opNorm_symmLowerSplit_le`, and their
  `*_of_linearOrder` generalizations (`Matrix.*` and
  `PaperLib.Matrix.schurMultiplierNorm_strictLowerMask_le_log_of_linearOrder`):
  Angelos–Cowen–Narayan logarithmic Schur-multiplier and spectral operator-norm bounds.
- `Matrix.one_lt_schurMultiplierNorm_lowerTriangularMask_fin_two`,
  `Matrix.schurMultiplierNorm_strictLowerMask_fin_two`, and `Matrix.triSplitWitnessMatrix_spec`:
  concrete `Fin 2` non-contractivity, attainment, and symmetric splitting examples.

## References

- J. R. Angelos, C. C. Cowen, and S. K. Narayan, *Triangular truncation and finding the norm of a
  Hadamard multiplier*, Linear Algebra Appl. **170** (1992), 117–135,
  `doi:10.1016/0024-3795(92)90414-6`.
- R. Bhatia, W. Kahan, and R.-C. Li, *Pinchings and norms of scaled triangular matrices*, Linear and
  Multilinear Algebra **50** (2002), no. 1, 15–21, `doi:10.1080/03081080290011674`.
- R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  `doi:10.1017/cbo9780511840371`.

## Tags

triangular truncation, Schur multiplier norm, Hadamard product, Angelos-Cowen-Narayan bound,
spectral norm
-/

public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

/-! ### Triangular Masks, Truncation Parts, and Symmetric Lower Splitting -/

section MasksAndSplitting

/-- Lower-triangular `{0, 1}` mask matrix on `m` with entry `1` when `j ≤ i` and `0` else. -/
@[expose] def lowerTriangularMask (m R : Type*) [LE m] [DecidableLE m] [Zero R] [One R] :
    Matrix m m R :=
  Matrix.of fun i j ↦ if j ≤ i then 1 else 0

/-- Definitional expansion of `Matrix.lowerTriangularMask`. -/
theorem lowerTriangularMask_def (m R : Type*) [LE m] [DecidableLE m] [Zero R] [One R] :
    lowerTriangularMask m R = Matrix.of fun i j ↦ if j ≤ i then (1 : R) else 0 := rfl

/-- Entrywise evaluation of `Matrix.lowerTriangularMask`. -/
@[simp, grind =] theorem lowerTriangularMask_apply {m R : Type*} [LE m] [DecidableLE m]
    [Zero R] [One R] (i j : m) : lowerTriangularMask m R i j = if j ≤ i then (1 : R) else 0 := rfl

/-- Over any preorder, `Matrix.lowerTriangularMask` is lower triangular. -/
theorem isLowerTriangular_lowerTriangularMask (m R : Type*) [Preorder m] [DecidableLE m]
    [Zero R] [One R] : (lowerTriangularMask m R).IsLowerTriangular := fun i j (hij : i < j) ↦ by
  simp [not_le_of_gt hij]

/-- Strictly lower-triangular `{0, 1}` mask matrix on `m` with entry `1` when `j < i` and `0`
else. -/
@[expose] def strictLowerMask (m R : Type*) [LT m] [DecidableLT m] [Zero R] [One R] :
    Matrix m m R :=
  Matrix.of fun i j ↦ if j < i then 1 else 0

/-- Definitional expansion of `Matrix.strictLowerMask`. -/
theorem strictLowerMask_def (m R : Type*) [LT m] [DecidableLT m] [Zero R] [One R] :
    strictLowerMask m R = Matrix.of fun i j ↦ if j < i then (1 : R) else 0 := rfl

/-- Entrywise evaluation of `Matrix.strictLowerMask`. -/
@[simp, grind =] theorem strictLowerMask_apply {m R : Type*} [LT m] [DecidableLT m]
    [Zero R] [One R] (i j : m) : strictLowerMask m R i j = if j < i then (1 : R) else 0 := rfl

/-- Over any preorder, `Matrix.strictLowerMask` is lower triangular. -/
theorem isLowerTriangular_strictLowerMask (m R : Type*) [Preorder m] [DecidableLT m]
    [Zero R] [One R] : (strictLowerMask m R).IsLowerTriangular := fun i j (hij : i < j) ↦ by
  simp [lt_asymm hij]

/-- Over a partial order, `lowerTriangularMask m R` splits as `strictLowerMask m R + 1`. -/
theorem lowerTriangularMask_eq_strictLowerMask_add_one (m R : Type*) [PartialOrder m]
    [DecidableEq m] [DecidableLE m] [DecidableLT m] [AddZeroClass R] [One R] :
    lowerTriangularMask m R = strictLowerMask m R + 1 := by
  ext i j
  by_cases hji : j < i
  · simp [hji, hji.le, hji.ne']
  · by_cases hij : i = j
    · subst hij; simp
    · have hnot : ¬ j ≤ i := fun h ↦ hji (lt_of_le_of_ne h (Ne.symm hij))
      simp [hji, hij, hnot]

/-- Lower-triangular truncation `lowerTriangularMask m R ⊙ A` of `A : Matrix m m R`. -/
@[expose] def lowerTriangularPart {m R : Type*} [LE m] [DecidableLE m] [MulZeroOneClass R]
    (A : Matrix m m R) : Matrix m m R := lowerTriangularMask m R ⊙ A

/-- Definitional expansion of `Matrix.lowerTriangularPart`. -/
theorem lowerTriangularPart_def {m R : Type*} [LE m] [DecidableLE m] [MulZeroOneClass R]
    (A : Matrix m m R) : A.lowerTriangularPart = lowerTriangularMask m R ⊙ A := rfl

/-- Entrywise evaluation of `Matrix.lowerTriangularPart`. -/
@[simp, grind =] theorem lowerTriangularPart_apply {m R : Type*} [LE m] [DecidableLE m]
    [MulZeroOneClass R] (A : Matrix m m R) (i j : m) :
    A.lowerTriangularPart i j = if j ≤ i then A i j else 0 := by
  by_cases h : j ≤ i <;> simp [lowerTriangularPart_def, h]

/-- Over any preorder, `A.lowerTriangularPart` is lower triangular. -/
theorem isLowerTriangular_lowerTriangularPart {m R : Type*} [Preorder m] [DecidableLE m]
    [MulZeroOneClass R] (A : Matrix m m R) : A.lowerTriangularPart.IsLowerTriangular :=
  fun i j (hij : i < j) ↦ by simp [not_le_of_gt hij]

/-- Strictly lower-triangular truncation `strictLowerMask m R ⊙ A` of `A : Matrix m m R`. -/
@[expose] def strictLowerPart {m R : Type*} [LT m] [DecidableLT m] [MulZeroOneClass R]
    (A : Matrix m m R) : Matrix m m R := strictLowerMask m R ⊙ A

/-- Definitional expansion of `Matrix.strictLowerPart`. -/
theorem strictLowerPart_def {m R : Type*} [LT m] [DecidableLT m] [MulZeroOneClass R]
    (A : Matrix m m R) : A.strictLowerPart = strictLowerMask m R ⊙ A := rfl

/-- Entrywise evaluation of `Matrix.strictLowerPart`. -/
@[simp, grind =] theorem strictLowerPart_apply {m R : Type*} [LT m] [DecidableLT m]
    [MulZeroOneClass R] (A : Matrix m m R) (i j : m) :
    A.strictLowerPart i j = if j < i then A i j else 0 := by
  by_cases h : j < i <;> simp [strictLowerPart_def, h]

/-- Over any preorder, `A.strictLowerPart` is lower triangular. -/
theorem isLowerTriangular_strictLowerPart {m R : Type*} [Preorder m] [DecidableLT m]
    [MulZeroOneClass R] (A : Matrix m m R) : A.strictLowerPart.IsLowerTriangular :=
  fun i j (hij : i < j) ↦ by simp [lt_asymm hij]

/-- Symmetric lower-triangular splitting `A.strictLowerPart + (1 / 2 : 𝕜) • Matrix.diagonal
A.diag`, keeping strictly subdiagonal entries intact and halving the diagonal. -/
@[expose] def symmLowerSplit {m 𝕜 : Type*} [LT m] [DecidableLT m] [DecidableEq m]
    [DivisionRing 𝕜] (A : Matrix m m 𝕜) : Matrix m m 𝕜 :=
  A.strictLowerPart + (1 / 2 : 𝕜) • Matrix.diagonal A.diag

/-- Definitional expansion of `Matrix.symmLowerSplit`. -/
theorem symmLowerSplit_def {m 𝕜 : Type*} [LT m] [DecidableLT m] [DecidableEq m] [DivisionRing 𝕜]
    (A : Matrix m m 𝕜) :
    A.symmLowerSplit = A.strictLowerPart + (1 / 2 : 𝕜) • Matrix.diagonal A.diag := rfl

/-- Entrywise evaluation of `Matrix.symmLowerSplit` over a preorder. -/
@[simp, grind =] theorem symmLowerSplit_apply {m 𝕜 : Type*} [Preorder m] [DecidableLT m]
    [DecidableEq m] [DivisionRing 𝕜] (A : Matrix m m 𝕜) (i j : m) :
    A.symmLowerSplit i j =
      if j < i then A i j else if i = j then (1 / 2 : 𝕜) * A i j else 0 := by
  rw [symmLowerSplit_def, Matrix.add_apply, strictLowerPart_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hji : j < i
  · simp [hji, hji.ne']
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hji, hij]

/-- Over any preorder, `A.symmLowerSplit` is lower triangular. -/
theorem isLowerTriangular_symmLowerSplit {m 𝕜 : Type*} [Preorder m] [DecidableLT m]
    [DecidableEq m] [DivisionRing 𝕜] (A : Matrix m m 𝕜) :
    A.symmLowerSplit.IsLowerTriangular := fun i j (hij : i < j) ↦ by
  simp [lt_asymm hij, hij.ne]

/-- For symmetric `A : Matrix m m 𝕜` over a linearly ordered index type and characteristic-zero
division ring, `A.symmLowerSplit + A.symmLowerSplitᵀ = A`. -/
theorem symmLowerSplit_add_transpose_of_isSymm {m 𝕜 : Type*} [LinearOrder m] [DivisionRing 𝕜]
    [CharZero 𝕜] {A : Matrix m m 𝕜} (hA : A.IsSymm) :
    A.symmLowerSplit + A.symmLowerSplitᵀ = A := by
  ext i j
  rw [Matrix.add_apply, Matrix.transpose_apply, symmLowerSplit_apply, symmLowerSplit_apply]
  rcases lt_trichotomy j i with hji | rfl | hij
  · simp [hji, hji.asymm, hji.ne]
  · simp only [lt_irrefl, ↓reduceIte, ← add_mul, add_halves, one_mul]
  · have hsym : A j i = A i j := (congrArg (fun M ↦ M j i) hA.eq).symm
    simp [hij, hij.asymm, hij.ne, hsym]

/-- Uniqueness of the symmetric lower-triangular splitting: if `L : Matrix m m 𝕜` is lower
triangular and satisfies `L + Lᵀ = A`, then `L = A.symmLowerSplit`. -/
theorem eq_symmLowerSplit_of_isLowerTriangular_of_add_transpose {m 𝕜 : Type*} [LinearOrder m]
    [DivisionRing 𝕜] [CharZero 𝕜] {A L : Matrix m m 𝕜} (hL : L.IsLowerTriangular)
    (hsum : L + Lᵀ = A) : L = A.symmLowerSplit := by
  ext i j
  have hij_sum : L i j + L j i = A i j := by
    simpa [Matrix.add_apply, Matrix.transpose_apply] using congrArg (fun M ↦ M i j) hsum
  rw [symmLowerSplit_apply]
  rcases lt_trichotomy j i with hji | rfl | hij
  · simp [hji, ← hij_sum, hL hji]
  · simp only [lt_irrefl, ↓reduceIte]
    have h2 : (2 : 𝕜) * L j j = A j j := by rw [two_mul]; exact hij_sum
    rw [one_div, ← h2, inv_mul_cancel_left₀ two_ne_zero]
  · simp [hij.asymm, hij.ne, hL hij]

end MasksAndSplitting

/-! ### Block Schur-Multiplier Bounds -/

section BlockSchur

private lemma l2_opNorm_le_of_forall {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : EuclideanSpace 𝕜 n, ‖A.toEuclideanLin y‖ ≤ c * ‖y‖) : ‖A‖ ≤ c :=
  l2_opNorm_def A ▸ ContinuousLinearMap.opNorm_le_bound _ hc h

private lemma l2_opNorm_toEuclideanLin_sq_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) {c : ℝ} (hc : ‖A‖ ≤ c) (y : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin y‖ ^ 2 ≤ c ^ 2 * ‖y‖ ^ 2 := by
  have hM : ‖A.toEuclideanLin y‖ ≤ c * ‖y‖ :=
    (A.l2_opNorm_mulVec y).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg y))
  calc
    ‖A.toEuclideanLin y‖ ^ 2 ≤ (c * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hM 2
    _ = c ^ 2 * ‖y‖ ^ 2 := mul_pow c ‖y‖ 2

private lemma fromBlocks_toEuclideanLin_inl {𝕜 m₁ m₂ n₁ n₂ : Type*} [RCLike 𝕜]
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ 𝕜) (C : Matrix m₂ n₁ 𝕜) (D : Matrix m₂ n₂ 𝕜)
    (y : EuclideanSpace 𝕜 (n₁ ⊕ n₂)) (i : m₁) :
    ((fromBlocks A (0 : Matrix m₁ n₂ 𝕜) C D).toEuclideanLin y).ofLp (Sum.inl i) =
      (A.toEuclideanLin (WithLp.toLp 2 (y.ofLp ∘ Sum.inl))).ofLp i := by
  simp [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type]

private lemma fromBlocks_toEuclideanLin_inr {𝕜 m₁ m₂ n₁ n₂ : Type*} [RCLike 𝕜]
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₁ n₂ 𝕜) (C : Matrix m₂ n₁ 𝕜) (D : Matrix m₂ n₂ 𝕜)
    (y : EuclideanSpace 𝕜 (n₁ ⊕ n₂)) (i : m₂) :
    ((fromBlocks A B C D).toEuclideanLin y).ofLp (Sum.inr i) =
      (C.toEuclideanLin (WithLp.toLp 2 (y.ofLp ∘ Sum.inl))).ofLp i +
        (D.toEuclideanLin (WithLp.toLp 2 (y.ofLp ∘ Sum.inr))).ofLp i := by
  simp [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type]

private lemma l2_opNorm_fromBlocks_diag_le {𝕜 m₁ m₂ n₁ n₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ 𝕜) (D : Matrix m₂ n₂ 𝕜) :
    ‖fromBlocks A (0 : Matrix m₁ n₂ 𝕜) (0 : Matrix m₂ n₁ 𝕜) D‖ ≤ max ‖A‖ ‖D‖ := by
  refine l2_opNorm_le_of_forall (le_max_of_le_left (norm_nonneg A)) fun y ↦ ?_
  let y₁ : EuclideanSpace 𝕜 n₁ := WithLp.toLp 2 (y.ofLp ∘ Sum.inl)
  let y₂ : EuclideanSpace 𝕜 n₂ := WithLp.toLp 2 (y.ofLp ∘ Sum.inr)
  have hy_sq : ‖y‖ ^ 2 = ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type]; rfl
  have hz_sq :
      ‖(fromBlocks A (0 : Matrix m₁ n₂ 𝕜) (0 : Matrix m₂ n₁ 𝕜) D).toEuclideanLin y‖ ^ 2 =
        ‖A.toEuclideanLin y₁‖ ^ 2 + ‖D.toEuclideanLin y₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ congrArg (‖·‖ ^ 2) ?_
    · exact fromBlocks_toEuclideanLin_inl A 0 D y i
    · simp [fromBlocks_toEuclideanLin_inr, y₂]
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (le_max_of_le_left (norm_nonneg A)) (norm_nonneg y))).mp ?_
  rw [hz_sq, mul_pow, hy_sq]
  have h1 := l2_opNorm_toEuclideanLin_sq_le A (le_max_left ‖A‖ ‖D‖) y₁
  have h2 := l2_opNorm_toEuclideanLin_sq_le D (le_max_right ‖A‖ ‖D‖) y₂
  nlinarith

private lemma l2_opNorm_fromBlocks_lowerLeft_le {𝕜 m₁ m₂ n₁ n₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (C : Matrix m₂ n₁ 𝕜) :
    ‖fromBlocks (0 : Matrix m₁ n₁ 𝕜) (0 : Matrix m₁ n₂ 𝕜) C (0 : Matrix m₂ n₂ 𝕜)‖ ≤ ‖C‖ := by
  refine l2_opNorm_le_of_forall (norm_nonneg C) fun y ↦ ?_
  let y₁ : EuclideanSpace 𝕜 n₁ := WithLp.toLp 2 (y.ofLp ∘ Sum.inl)
  have hy₁_le : ‖y₁‖ ≤ ‖y‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hz_eq : ‖(fromBlocks (0 : Matrix m₁ n₁ 𝕜) (0 : Matrix m₁ n₂ 𝕜) C
      (0 : Matrix m₂ n₂ 𝕜)).toEuclideanLin y‖ = ‖C.toEuclideanLin y₁‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
        Finset.sum_eq_zero (fun i _ ↦ by
          simp [fromBlocks_toEuclideanLin_inl (0 : Matrix m₁ n₁ 𝕜) C 0 y i]),
        zero_add]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (‖·‖ ^ 2) <| by
        simp [fromBlocks_toEuclideanLin_inr, y₁]
  exact hz_eq.symm ▸ (C.l2_opNorm_mulVec y₁).trans
    (mul_le_mul_of_nonneg_left hy₁_le (norm_nonneg C))

/-- Block-diagonal Schur multiplier upper bound:
`(fromBlocks A 0 0 D).schurMultiplierNorm ≤ max A.schurMultiplierNorm D.schurMultiplierNorm`. -/
theorem schurMultiplierNorm_fromBlocks_diag_le {𝕜 m₁ m₂ n₁ n₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ 𝕜) (D : Matrix m₂ n₂ 𝕜) :
    (fromBlocks A (0 : Matrix m₁ n₂ 𝕜) (0 : Matrix m₂ n₁ 𝕜) D).schurMultiplierNorm ≤
      max A.schurMultiplierNorm D.schurMultiplierNorm := by
  refine (schurMultiplierNorm_le_iff _).mpr fun B hB ↦ ?_
  have hhad : fromBlocks A (0 : Matrix m₁ n₂ 𝕜) (0 : Matrix m₂ n₁ 𝕜) D ⊙ B =
      fromBlocks (A ⊙ B.toBlocks₁₁) 0 0 (D ⊙ B.toBlocks₂₂) := by
    ext (i | i) (j | j) <;> simp [toBlocks₁₁, toBlocks₂₂]
  have hB11 := (l2_opNorm_submatrix_le B Sum.inl_injective Sum.inl_injective).trans hB
  have hB22 := (l2_opNorm_submatrix_le B Sum.inr_injective Sum.inr_injective).trans hB
  rw [hhad]
  exact (l2_opNorm_fromBlocks_diag_le _ _).trans (max_le_max
    (l2_opNorm_hadamard_le_schurMultiplierNorm hB11)
    (l2_opNorm_hadamard_le_schurMultiplierNorm hB22))

/-- Exact Schur multiplier norm of a block-diagonal matrix:
`(fromBlocks A 0 0 D).schurMultiplierNorm = max A.schurMultiplierNorm D.schurMultiplierNorm`. -/
theorem schurMultiplierNorm_fromBlocks_diag {𝕜 m₁ m₂ n₁ n₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ 𝕜) (D : Matrix m₂ n₂ 𝕜) :
    (fromBlocks A (0 : Matrix m₁ n₂ 𝕜) (0 : Matrix m₂ n₁ 𝕜) D).schurMultiplierNorm =
      max A.schurMultiplierNorm D.schurMultiplierNorm := by
  refine le_antisymm (schurMultiplierNorm_fromBlocks_diag_le A D) (max_le ?_ ?_)
  · exact schurMultiplierNorm_submatrix_le
      (fromBlocks A (0 : Matrix m₁ n₂ 𝕜) (0 : Matrix m₂ n₁ 𝕜) D) Sum.inl Sum.inl
  · exact schurMultiplierNorm_submatrix_le
      (fromBlocks A (0 : Matrix m₁ n₂ 𝕜) (0 : Matrix m₂ n₁ 𝕜) D) Sum.inr Sum.inr

/-- Lower-left off-diagonal block Schur multiplier upper bound:
`(fromBlocks 0 0 C 0).schurMultiplierNorm ≤ C.schurMultiplierNorm`. -/
theorem schurMultiplierNorm_fromBlocks_lowerLeft_le {𝕜 m₁ m₂ n₁ n₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (C : Matrix m₂ n₁ 𝕜) :
    (fromBlocks (0 : Matrix m₁ n₁ 𝕜) (0 : Matrix m₁ n₂ 𝕜) C
      (0 : Matrix m₂ n₂ 𝕜)).schurMultiplierNorm ≤ C.schurMultiplierNorm := by
  refine (schurMultiplierNorm_le_iff _).mpr fun B hB ↦ ?_
  have hhad : fromBlocks (0 : Matrix m₁ n₁ 𝕜) (0 : Matrix m₁ n₂ 𝕜) C (0 : Matrix m₂ n₂ 𝕜) ⊙ B =
      fromBlocks 0 0 (C ⊙ B.toBlocks₂₁) 0 := by ext (i | i) (j | j) <;> simp [toBlocks₂₁]
  have hB21 := (l2_opNorm_submatrix_le B Sum.inr_injective Sum.inl_injective).trans hB
  rw [hhad]
  exact (l2_opNorm_fromBlocks_lowerLeft_le _).trans (l2_opNorm_hadamard_le_schurMultiplierNorm hB21)

/-- Exact Schur multiplier norm of a lower-left off-diagonal block matrix:
`(fromBlocks 0 0 C 0).schurMultiplierNorm = C.schurMultiplierNorm`. -/
theorem schurMultiplierNorm_fromBlocks_lowerLeft {𝕜 m₁ m₂ n₁ n₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (C : Matrix m₂ n₁ 𝕜) :
    (fromBlocks (0 : Matrix m₁ n₁ 𝕜) (0 : Matrix m₁ n₂ 𝕜) C
      (0 : Matrix m₂ n₂ 𝕜)).schurMultiplierNorm = C.schurMultiplierNorm := by
  refine le_antisymm (schurMultiplierNorm_fromBlocks_lowerLeft_le C) ?_
  exact schurMultiplierNorm_submatrix_le
    (fromBlocks (0 : Matrix m₁ n₁ 𝕜) (0 : Matrix m₁ n₂ 𝕜) C (0 : Matrix m₂ n₂ 𝕜)) Sum.inr Sum.inl

/-- Block lower-triangular Schur multiplier bound:
`(fromBlocks A 0 C D).schurMultiplierNorm ≤ max A.schurMultiplierNorm D.schurMultiplierNorm +
C.schurMultiplierNorm`. -/
theorem schurMultiplierNorm_fromBlocks_zero₁₂_le {𝕜 m₁ m₂ n₁ n₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ 𝕜) (C : Matrix m₂ n₁ 𝕜) (D : Matrix m₂ n₂ 𝕜) :
    (fromBlocks A (0 : Matrix m₁ n₂ 𝕜) C D).schurMultiplierNorm ≤
      max A.schurMultiplierNorm D.schurMultiplierNorm + C.schurMultiplierNorm := by
  rw [show fromBlocks A (0 : Matrix m₁ n₂ 𝕜) C D = fromBlocks A 0 0 D + fromBlocks 0 0 C 0 by
    rw [fromBlocks_add, add_zero, zero_add, zero_add, add_zero]]
  exact (schurMultiplierNorm_add_le _ _).trans (add_le_add
    (schurMultiplierNorm_fromBlocks_diag_le A D) (schurMultiplierNorm_fromBlocks_lowerLeft_le C))

end BlockSchur

/-! ### Angelos–Cowen–Narayan Logarithmic Bound -/

section AngelosCowenNarayan

private lemma schurMultiplierNorm_submatrix_equiv {𝕜 m n m' n' : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq n']
    (A : Matrix m n 𝕜) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (A.submatrix e₁ e₂).schurMultiplierNorm = A.schurMultiplierNorm := by
  refine le_antisymm (schurMultiplierNorm_submatrix_le A e₁ e₂) ?_
  simpa only [show (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = A by ext; simp] using
    schurMultiplierNorm_submatrix_le (A.submatrix e₁ e₂) e₁.symm e₂.symm

private def splitHalfEquiv (m : ℕ) : Fin (m / 2) ⊕ Fin (m - m / 2) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' (Nat.div_le_self m 2)))

private lemma splitHalfEquiv_inl_val (m : ℕ) (i : Fin (m / 2)) :
    ((splitHalfEquiv m (Sum.inl i)) : ℕ) = i.val := rfl

private lemma splitHalfEquiv_inr_val (m : ℕ) (j : Fin (m - m / 2)) :
    ((splitHalfEquiv m (Sum.inr j)) : ℕ) = m / 2 + j.val := rfl

private lemma lowerTriangularMask_submatrix_splitHalfEquiv {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) :
    (lowerTriangularMask (Fin m) 𝕜).submatrix (splitHalfEquiv m) (splitHalfEquiv m) =
      fromBlocks (lowerTriangularMask (Fin (m / 2)) 𝕜) 0
        (Matrix.of fun _ _ ↦ (1 : 𝕜)) (lowerTriangularMask (Fin (m - m / 2)) 𝕜) := by
  ext (i | i) (j | j) <;>
    simp only [submatrix_apply, lowerTriangularMask_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Fin.le_def,
      splitHalfEquiv_inl_val, splitHalfEquiv_inr_val]
  · simp [show ¬ (m / 2 + j.val ≤ i.val) by omega]
  · simp [show j.val ≤ m / 2 + i.val by omega]
  · simp

private lemma strictLowerMask_submatrix_splitHalfEquiv {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) :
    (strictLowerMask (Fin m) 𝕜).submatrix (splitHalfEquiv m) (splitHalfEquiv m) =
      fromBlocks (strictLowerMask (Fin (m / 2)) 𝕜) 0
        (Matrix.of fun _ _ ↦ (1 : 𝕜)) (strictLowerMask (Fin (m - m / 2)) 𝕜) := by
  ext (i | i) (j | j) <;>
    simp only [submatrix_apply, strictLowerMask_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Fin.lt_def,
      splitHalfEquiv_inl_val, splitHalfEquiv_inr_val]
  · simp [show ¬ (m / 2 + j.val < i.val) by omega]
  · simp [show j.val < m / 2 + i.val by omega]
  · simp

private lemma schurMultiplierNorm_triRec_le_clog {𝕜 : Type*} [RCLike 𝕜]
    (M : ∀ n : ℕ, Matrix (Fin n) (Fin n) 𝕜) (c : ℝ)
    (h0 : (M 0).schurMultiplierNorm ≤ c) (h1 : (M 1).schurMultiplierNorm ≤ c)
    (hsplit : ∀ m : ℕ, 2 ≤ m →
      (M m).submatrix (splitHalfEquiv m) (splitHalfEquiv m) =
        fromBlocks (M (m / 2)) 0 (Matrix.of fun _ _ ↦ (1 : 𝕜)) (M (m - m / 2))) :
    ∀ m : ℕ, (M m).schurMultiplierNorm ≤ (Nat.clog 2 m : ℝ) + c := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    -- Step 1: Base cases `m = 0` and `m = 1` where `Nat.clog 2 m = 0`.
    rcases lt_trichotomy m 1 with hm0 | rfl | hm2
    · obtain rfl : m = 0 := by omega
      simpa using h0
    · simpa using h1
    -- Step 2: Dyadic block split along `k = m / 2` and strong induction step for `2 ≤ m`.
    · set k := m / 2
      have hk_lt : k < m := Nat.div_lt_self (by omega) (by norm_num)
      have hk_pos : 0 < k := Nat.div_pos hm2 (by norm_num)
      have hJ : (Matrix.of fun (_ : Fin (m - k)) (_ : Fin k) ↦ (1 : 𝕜)).schurMultiplierNorm = 1 :=
        @schurMultiplierNorm_of_const_one 𝕜 (Fin (m - k)) (Fin k) _ _ _ _
          (Fin.pos_iff_nonempty.mp (Nat.sub_pos_of_lt hk_lt)) (Fin.pos_iff_nonempty.mp hk_pos)
      have heq : (M m).schurMultiplierNorm =
          (fromBlocks (M k) 0 (Matrix.of fun _ _ ↦ (1 : 𝕜)) (M (m - k))).schurMultiplierNorm := by
        rw [← hsplit m hm2, schurMultiplierNorm_submatrix_equiv]
      have hle := heq ▸ schurMultiplierNorm_fromBlocks_zero₁₂_le
        (M k) (Matrix.of fun _ _ ↦ (1 : 𝕜)) (M (m - k))
      have hclog_mono : Nat.clog 2 k ≤ Nat.clog 2 (m - k) := Nat.clog_mono_right 2 (by omega)
      have hclog_step : Nat.clog 2 m = Nat.clog 2 (m - k) + 1 := by
        rw [Nat.clog_of_two_le (by norm_num) hm2]; congr 2; omega
      have hmax := max_le ((ih k hk_lt).trans (by gcongr))
        (ih (m - k) (Nat.sub_lt (by omega) hk_pos))
      rw [hclog_step]; push_cast; linarith [hle, hJ, hmax]

/-- **Angelos–Cowen–Narayan bound (dyadic ceiling-log form)** for lower-triangular masks on
`Fin m`: `(lowerTriangularMask (Fin m) 𝕜).schurMultiplierNorm ≤ (Nat.clog 2 m : ℝ) + 1`. -/
theorem schurMultiplierNorm_lowerTriangularMask_le_clog {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) :
    (lowerTriangularMask (Fin m) 𝕜).schurMultiplierNorm ≤ (Nat.clog 2 m : ℝ) + 1 := by
  refine schurMultiplierNorm_triRec_le_clog (fun n ↦ lowerTriangularMask (Fin n) 𝕜) 1 ?_ ?_
    (fun n _ ↦ lowerTriangularMask_submatrix_splitHalfEquiv n) m
  · rw [Subsingleton.elim (lowerTriangularMask (Fin 0) 𝕜) 0, schurMultiplierNorm_zero]
    exact zero_le_one
  · have h1 : lowerTriangularMask (Fin 1) 𝕜 = 1 := by ext i j; fin_cases i; fin_cases j; simp
    rw [h1, schurMultiplierNorm_one]

/-- **Angelos–Cowen–Narayan bound (dyadic ceiling-log form)** for strictly lower-triangular
masks on `Fin m`: `(strictLowerMask (Fin m) 𝕜).schurMultiplierNorm ≤ (Nat.clog 2 m : ℝ)`. -/
theorem schurMultiplierNorm_strictLowerMask_le_clog {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) :
    (strictLowerMask (Fin m) 𝕜).schurMultiplierNorm ≤ (Nat.clog 2 m : ℝ) := by
  refine (schurMultiplierNorm_triRec_le_clog (fun n ↦ strictLowerMask (Fin n) 𝕜) 0 ?_ ?_
    (fun n _ ↦ strictLowerMask_submatrix_splitHalfEquiv n) m).trans_eq (add_zero _)
  · rw [Subsingleton.elim (strictLowerMask (Fin 0) 𝕜) 0, schurMultiplierNorm_zero]
  · have h1 : strictLowerMask (Fin 1) 𝕜 = 0 := by ext i j; fin_cases i; fin_cases j; simp
    rw [h1, schurMultiplierNorm_zero]

private lemma one_le_log_div_log_two {m : ℕ} (hm : 2 ≤ m) : 1 ≤ Real.log m / Real.log 2 :=
  (one_le_div (Real.log_pos (by norm_num))).mpr
    (Real.log_le_log (by norm_num) (by exact_mod_cast hm))

private lemma half_smul_diagonal_diag_le {𝕜 α : Type*} [RCLike 𝕜] [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : 2 ≤ m) (A : Matrix α α 𝕜) :
    ‖(1 / 2 : 𝕜) • Matrix.diagonal A.diag‖ ≤ (1 / Real.log 2) * Real.log m * ‖A‖ := by
  have hdiag : ‖Matrix.diagonal A.diag‖ ≤ ‖A‖ := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun i ↦ norm_apply_le_l2_opNorm A i i
  have hhalf : ‖(1 / 2 : 𝕜)‖ = (1 / 2 : ℝ) := by norm_num
  have hlog : (1 / 2 : ℝ) ≤ (1 / Real.log 2) * Real.log m := by
    calc (1 / 2 : ℝ) ≤ 1 := by norm_num
      _ ≤ Real.log m / Real.log 2 := one_le_log_div_log_two hm
      _ = (1 / Real.log 2) * Real.log m := by ring
  rw [norm_smul, hhalf]
  exact (mul_le_mul_of_nonneg_left hdiag (by norm_num)).trans
    (mul_le_mul_of_nonneg_right hlog (norm_nonneg A))

/-- General finite linear-order **Angelos–Cowen–Narayan bound** (dyadic ceiling-log form) for
the lower-triangular mask. -/
theorem schurMultiplierNorm_lowerTriangularMask_le_clog_of_linearOrder {𝕜 α : Type*} [RCLike 𝕜]
    [Fintype α] [LinearOrder α] :
    (lowerTriangularMask α 𝕜).schurMultiplierNorm ≤ (Nat.clog 2 (Fintype.card α) : ℝ) + 1 := by
  let e : α ≃o Fin (Fintype.card α) := (Fintype.orderIsoFinOfCardEq α rfl).symm
  have heq : lowerTriangularMask α 𝕜 =
      (lowerTriangularMask (Fin (Fintype.card α)) 𝕜).submatrix e.toEquiv e.toEquiv := by
    ext i j; simp [e.le_iff_le]
  rw [heq, schurMultiplierNorm_submatrix_equiv]
  exact schurMultiplierNorm_lowerTriangularMask_le_clog (Fintype.card α)

/-- General finite linear-order **Angelos–Cowen–Narayan bound** (dyadic ceiling-log form) for
the strictly lower-triangular mask. -/
theorem schurMultiplierNorm_strictLowerMask_le_clog_of_linearOrder {𝕜 α : Type*} [RCLike 𝕜]
    [Fintype α] [LinearOrder α] :
    (strictLowerMask α 𝕜).schurMultiplierNorm ≤ (Nat.clog 2 (Fintype.card α) : ℝ) := by
  let e : α ≃o Fin (Fintype.card α) := (Fintype.orderIsoFinOfCardEq α rfl).symm
  have heq : strictLowerMask α 𝕜 =
      (strictLowerMask (Fin (Fintype.card α)) 𝕜).submatrix e.toEquiv e.toEquiv := by
    ext i j; simp [e.lt_iff_lt]
  rw [heq, schurMultiplierNorm_submatrix_equiv]
  exact schurMultiplierNorm_strictLowerMask_le_clog (Fintype.card α)

end AngelosCowenNarayan

end Matrix

section

open Matrix

namespace PaperLib.Matrix

/-- Elementary ceiling-logarithm bound: for every `m ≥ 2`,
`(Nat.clog 2 m : ℝ) + 1 ≤ (3 / Real.log 2) * Real.log m`. -/
theorem clog_two_add_one_le {m : ℕ} (hm : 2 ≤ m) :
    (Nat.clog 2 m : ℝ) + 1 ≤ (3 / Real.log 2) * Real.log m := by
  have hlog_lt : ((Nat.clog 2 m - 1 : ℕ) : ℝ) * Real.log 2 < Real.log m := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by positivity)
      (by exact_mod_cast Nat.pow_pred_clog_lt_self 2 (x := m) (by omega))
  have hdiv : ((Nat.clog 2 m - 1 : ℕ) : ℝ) < Real.log m / Real.log 2 :=
    (lt_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog_lt
  have hcast : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.clog_pos (by norm_num) (by omega)), Nat.cast_one]
  have h2 := one_le_log_div_log_two hm
  calc (Nat.clog 2 m : ℝ) + 1 ≤ Real.log m / Real.log 2 + 2 := by linarith
    _ ≤ Real.log m / Real.log 2 + 2 * (Real.log m / Real.log 2) := by linarith
    _ = (3 / Real.log 2) * Real.log m := by ring

/-- General finite linear-order **Angelos–Cowen–Narayan logarithmic bound** (`2 ≤ Fintype.card α`)
for the strictly lower-triangular mask. -/
theorem schurMultiplierNorm_strictLowerMask_le_log_of_linearOrder {𝕜 α : Type*} [RCLike 𝕜]
    [Fintype α] [LinearOrder α] (hα : 2 ≤ Fintype.card α) :
    (strictLowerMask α 𝕜).schurMultiplierNorm ≤ (3 / Real.log 2) * Real.log (Fintype.card α) :=
  schurMultiplierNorm_strictLowerMask_le_clog_of_linearOrder.trans
    ((le_add_of_nonneg_right zero_le_one).trans (clog_two_add_one_le hα))

end PaperLib.Matrix

end

namespace Matrix

section AngelosCowenNarayan

/-- General finite linear-order **Angelos–Cowen–Narayan logarithmic bound** (`2 ≤ Fintype.card α`)
for the lower-triangular mask. -/
theorem schurMultiplierNorm_lowerTriangularMask_le_log_of_linearOrder {𝕜 α : Type*} [RCLike 𝕜]
    [Fintype α] [LinearOrder α] (hα : 2 ≤ Fintype.card α) :
    (lowerTriangularMask α 𝕜).schurMultiplierNorm ≤ (3 / Real.log 2) * Real.log (Fintype.card α) :=
  schurMultiplierNorm_lowerTriangularMask_le_clog_of_linearOrder.trans
    (PaperLib.Matrix.clog_two_add_one_le hα)

/-- General finite linear-order **Angelos–Cowen–Narayan operator-norm bound** for
`A.lowerTriangularPart` when `2 ≤ Fintype.card α`. -/
theorem l2_opNorm_lowerTriangularPart_le_of_linearOrder {𝕜 α : Type*} [RCLike 𝕜] [Fintype α]
    [LinearOrder α] (hα : 2 ≤ Fintype.card α) (A : Matrix α α 𝕜) :
    ‖A.lowerTriangularPart‖ ≤ (3 / Real.log 2) * Real.log (Fintype.card α) * ‖A‖ := by
  rw [lowerTriangularPart_def]
  exact (l2_opNorm_hadamard_le_schurMultiplierNorm_mul _ A).trans (mul_le_mul_of_nonneg_right
    (schurMultiplierNorm_lowerTriangularMask_le_log_of_linearOrder hα) (norm_nonneg A))

/-- General finite linear-order **Angelos–Cowen–Narayan operator-norm bound** for
`A.strictLowerPart` when `2 ≤ Fintype.card α`. -/
theorem l2_opNorm_strictLowerPart_le_of_linearOrder {𝕜 α : Type*} [RCLike 𝕜] [Fintype α]
    [LinearOrder α] (hα : 2 ≤ Fintype.card α) (A : Matrix α α 𝕜) :
    ‖A.strictLowerPart‖ ≤ (3 / Real.log 2) * Real.log (Fintype.card α) * ‖A‖ := by
  rw [strictLowerPart_def]
  exact (l2_opNorm_hadamard_le_schurMultiplierNorm_mul _ A).trans (mul_le_mul_of_nonneg_right
    (PaperLib.Matrix.schurMultiplierNorm_strictLowerMask_le_log_of_linearOrder hα) (norm_nonneg A))

/-- General finite linear-order **Angelos–Cowen–Narayan operator-norm bound** for
`A.symmLowerSplit` when `2 ≤ Fintype.card α`. -/
theorem l2_opNorm_symmLowerSplit_le_of_linearOrder {𝕜 α : Type*} [RCLike 𝕜] [Fintype α]
    [LinearOrder α] (hα : 2 ≤ Fintype.card α) (A : Matrix α α 𝕜) :
    ‖A.symmLowerSplit‖ ≤ (4 / Real.log 2) * Real.log (Fintype.card α) * ‖A‖ := by
  rw [symmLowerSplit_def]
  calc ‖A.strictLowerPart + (1 / 2 : 𝕜) • Matrix.diagonal A.diag‖
      ≤ ‖A.strictLowerPart‖ + ‖(1 / 2 : 𝕜) • Matrix.diagonal A.diag‖ := norm_add_le _ _
    _ ≤ (3 / Real.log 2) * Real.log (Fintype.card α) * ‖A‖ +
          (1 / Real.log 2) * Real.log (Fintype.card α) * ‖A‖ :=
        add_le_add (l2_opNorm_strictLowerPart_le_of_linearOrder hα A)
          (half_smul_diagonal_diag_le hα A)
    _ = (4 / Real.log 2) * Real.log (Fintype.card α) * ‖A‖ := by ring

/-- **Angelos–Cowen–Narayan logarithmic bound** on `Fin m` (`2 ≤ m`):
`(lowerTriangularMask (Fin m) 𝕜).schurMultiplierNorm ≤ (3 / Real.log 2) * Real.log m`. -/
theorem schurMultiplierNorm_lowerTriangularMask_le_log {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (hm : 2 ≤ m) :
    (lowerTriangularMask (Fin m) 𝕜).schurMultiplierNorm ≤ (3 / Real.log 2) * Real.log m :=
  (schurMultiplierNorm_lowerTriangularMask_le_clog m).trans (PaperLib.Matrix.clog_two_add_one_le hm)

/-- Logarithmic bound on `Fin m` (`2 ≤ m`) for the strictly lower-triangular mask:
`(strictLowerMask (Fin m) 𝕜).schurMultiplierNorm ≤ (3 / Real.log 2) * Real.log m`. -/
theorem schurMultiplierNorm_strictLowerMask_le_log {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (hm : 2 ≤ m) :
    (strictLowerMask (Fin m) 𝕜).schurMultiplierNorm ≤ (3 / Real.log 2) * Real.log m :=
  (schurMultiplierNorm_strictLowerMask_le_clog m).trans
    ((le_add_of_nonneg_right zero_le_one).trans (PaperLib.Matrix.clog_two_add_one_le hm))

/-- **Angelos–Cowen–Narayan operator-norm bound** for lower-triangular truncation on `Fin m`. -/
theorem l2_opNorm_lowerTriangularPart_le {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (hm : 2 ≤ m)
    (A : Matrix (Fin m) (Fin m) 𝕜) :
    ‖A.lowerTriangularPart‖ ≤ (3 / Real.log 2) * Real.log m * ‖A‖ := by
  simpa only [Fintype.card_fin] using
    l2_opNorm_lowerTriangularPart_le_of_linearOrder ((Fintype.card_fin m).symm ▸ hm) A

/-- **Angelos–Cowen–Narayan operator-norm bound** for strictly lower-triangular truncation on
`Fin m`. -/
theorem l2_opNorm_strictLowerPart_le {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (hm : 2 ≤ m)
    (A : Matrix (Fin m) (Fin m) 𝕜) :
    ‖A.strictLowerPart‖ ≤ (3 / Real.log 2) * Real.log m * ‖A‖ := by
  simpa only [Fintype.card_fin] using
    l2_opNorm_strictLowerPart_le_of_linearOrder ((Fintype.card_fin m).symm ▸ hm) A

/-- **Angelos–Cowen–Narayan operator-norm bound** for `A.symmLowerSplit` on `Fin m`. -/
theorem l2_opNorm_symmLowerSplit_le {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (hm : 2 ≤ m)
    (A : Matrix (Fin m) (Fin m) 𝕜) :
    ‖A.symmLowerSplit‖ ≤ (4 / Real.log 2) * Real.log m * ‖A‖ := by
  simpa only [Fintype.card_fin] using
    l2_opNorm_symmLowerSplit_le_of_linearOrder ((Fintype.card_fin m).symm ▸ hm) A

end AngelosCowenNarayan

/-! ### Concrete `Fin 2` Witnesses -/

section Witnesses

/-- Non-contractivity witness on `Fin 2`:
`1 < (lowerTriangularMask (Fin 2) ℝ).schurMultiplierNorm`. -/
theorem one_lt_schurMultiplierNorm_lowerTriangularMask_fin_two :
    1 < (lowerTriangularMask (Fin 2) ℝ).schurMultiplierNorm := by
  have hlt := one_lt_schurMultiplierNorm_lowerTriangular_fin_two
  convert hlt using 2; ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Exact attainment witness on `Fin 2`: `(strictLowerMask (Fin 2) ℝ).schurMultiplierNorm = 1`,
attaining `Nat.clog 2 2 = 1`. -/
theorem schurMultiplierNorm_strictLowerMask_fin_two :
    (strictLowerMask (Fin 2) ℝ).schurMultiplierNorm = 1 := by
  refine le_antisymm ?_
    (by simpa only [strictLowerMask_apply, Fin.zero_lt_one, ↓reduceIte, norm_one] using
      norm_entry_le_schurMultiplierNorm (strictLowerMask (Fin 2) ℝ) 1 0)
  have h := schurMultiplierNorm_strictLowerMask_le_clog (𝕜 := ℝ) 2
  rwa [Nat.clog_eq_one (by norm_num : 2 ≤ 2) le_rfl, Nat.cast_one] at h

/-- Symmetric `2 × 2` real matrix `[[2, 3], [3, 4]]` witnessing the uniqueness, splitting identity,
and norm bound of `Matrix.symmLowerSplit`. -/
@[expose] def triSplitWitnessMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 3 | 1, 0 => 3 | 1, 1 => 4

/-- Definitional expansion of `Matrix.triSplitWitnessMatrix`. -/
theorem triSplitWitnessMatrix_def : triSplitWitnessMatrix =
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 3 | 1, 0 => 3 | 1, 1 => 4 := rfl

/-- Entrywise evaluation of `Matrix.triSplitWitnessMatrix`. -/
@[simp, grind =] theorem triSplitWitnessMatrix_apply (i j : Fin 2) :
    triSplitWitnessMatrix i j =
      match i, j with | 0, 0 => 2 | 0, 1 => 3 | 1, 0 => 3 | 1, 1 => 4 := rfl

/-- Concrete `Fin 2` witness for `Matrix.symmLowerSplit`: `triSplitWitnessMatrix` is symmetric,
its splitting is lower triangular and distinct from `lowerTriangularPart`, sums with its transpose
to `triSplitWitnessMatrix`, and satisfies the Angelos–Cowen–Narayan norm bound. -/
theorem triSplitWitnessMatrix_spec :
    triSplitWitnessMatrix.IsSymm ∧ triSplitWitnessMatrix.symmLowerSplit.IsLowerTriangular ∧
      triSplitWitnessMatrix.symmLowerSplit + triSplitWitnessMatrix.symmLowerSplitᵀ =
        triSplitWitnessMatrix ∧
      triSplitWitnessMatrix.symmLowerSplit ≠ triSplitWitnessMatrix.lowerTriangularPart ∧
      ‖triSplitWitnessMatrix.symmLowerSplit‖ ≤
        (4 / Real.log 2) * Real.log 2 * ‖triSplitWitnessMatrix‖ := by
  have hsymm : triSplitWitnessMatrix.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨hsymm, isLowerTriangular_symmLowerSplit _, symmLowerSplit_add_transpose_of_isSymm hsymm,
    fun heq ↦ by have h00 := congrArg (fun M ↦ M 0 0) heq; simp at h00,
    ?_⟩
  simpa only [Nat.cast_ofNat] using
    l2_opNorm_symmLowerSplit_le (by norm_num : 2 ≤ 2) triSplitWitnessMatrix

end Witnesses

end Matrix

module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.LinearAlgebra.Matrix.Triangular

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Orthogonality Levels, Augmented Householder Representations, and Polar Perturbation

Reusable backward-error tools for orthogonalization and least-squares inside `namespace Matrix`:

1. **Strictly upper triangular part (`Matrix.strictUpperPart`)**: extraction, algebraic/submatrix
   APIs, unitriangular invertibility of `1 + strictUpperPart A`, and symmetric unit-diagonal
   splitting `G = 1 + strictUpperPart G + (strictUpperPart G)ᵀ`.
2. **Orthogonality level (`Matrix.orthogonalityLevel`) and Barlow (2013) bounds**: Euclidean norm
   `‖strictUpperPart (Qᵀ * Q)‖`, prefix/tail monotonicity, orthonormality iff zero, inner-product
   bounds, and singular-value / Gram-inverse bounds for `orthogonalityLevel Q < 1 / 2`.
3. **Björck–Paige (1992) / Paige (2009) augmented Householder WY representation**: reflectors
   `Matrix.augHouseholder`, leading products `Matrix.augHouseholderProd`, `Matrix.paigeOrthMatrix`,
   `Matrix.augHouseholderProd_eq_fromBlocks`, Paige's norm bounds, and QR embedding.
4. **Polar-factor perturbation theorems** and concrete `Fin 2` witnesses.

## Main declarations

* `Matrix.strictUpperPart`, `Matrix.isUpperUnitriangular_one_add_strictUpperPart`,
  `Matrix.isUnit_one_add_strictUpperPart`, `Matrix.eq_one_add_strictUpperPart_add_transpose`.
* `Matrix.orthogonalityLevel`, `Matrix.l2_opNorm_submatrix_castLE_le`,
  `Matrix.l2_opNorm_submatrix_castLE_sq_le`, `Matrix.l2_opNorm_le_sqrt_card_mul_max_col`,
  `Matrix.orthogonalityLevel_submatrix_castLE_le`,
  `Matrix.orthogonalityLevel_eq_submatrix_castLE_of_orthonormal_tail`,
  `Matrix.orthogonalityLevel_eq_zero_iff`, `Matrix.abs_dotProduct_col_le_orthogonalityLevel`,
  `Matrix.norm_prefix_transpose_mulVec_col_le_orthogonalityLevel`,
  `Matrix.norm_transpose_mulVec_col_last_sub_single_le`,
  `Matrix.orthogonalityLevel_le_card_mul_of_abs_dotProduct_col_le`,
  `Matrix.l2_opNorm_le_sqrt_one_add_two_mul_orthogonalityLevel`,
  `Matrix.l2_opNorm_le_one_add_orthogonalityLevel`,
  `Matrix.singularValues_le_one_add_orthogonalityLevel`,
  `Matrix.sqrt_one_sub_two_mul_orthogonalityLevel_mul_le_norm`,
  `Matrix.sqrt_one_sub_two_mul_orthogonalityLevel_le_singularValues`,
  `Matrix.isUnit_gram_of_orthogonalityLevel_lt_half`,
  `Matrix.l2_opNorm_gram_inv_le_of_orthogonalityLevel_lt_half`,
  `Matrix.norm_le_inv_sqrt_mul_norm_toEuclideanLin`.
* `Matrix.augHouseholderVec`, `Matrix.augHouseholder`, `Matrix.augHouseholderProd`,
  `Matrix.paigeOrthMatrix`, `Matrix.augHouseholderProd_eq_fromBlocks`,
  `Matrix.l2_opNorm_paigeOrthMatrix_le_one`, `Matrix.paigeOrthMatrix_mulVec_single_zero`,
  `Matrix.div_orthogonalityLevel_le_l2_opNorm_paigeOrthMatrix`,
  `Matrix.l2_opNorm_paigeOrthMatrix_le_two_mul_orthogonalityLevel`,
  `Matrix.augHouseholderProd_mulVec_inl_zero_of_orthonormal`,
  `Matrix.augHouseholderProd_mul_fromRows_eq_of_orthonormal`.
* `Matrix.exists_isOrthonormalCols_polar_of_orthogonal_blocks`,
  `Matrix.exists_orthogonal_sub_le_of_orthogonalityLevel_lt_half`,
  `Matrix.augHouseholderWitnessFinTwo`, `Matrix.exists_augHouseholder_witness_fin_two`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Matrix

/-! ### 1. Strictly upper triangular part (`Matrix.strictUpperPart`) -/

section StrictUpperPart

/-- Strictly upper triangular part of a square `Fin l × Fin l` matrix (`(i : ℕ) < (j : ℕ)`). -/
def strictUpperPart {l : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin l) (Fin l) R) :
    Matrix (Fin l) (Fin l) R := of fun i j ↦ if (i : ℕ) < (j : ℕ) then A i j else 0

/-- Definitional formula for `Matrix.strictUpperPart`. -/
theorem strictUpperPart_def {l : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin l) (Fin l) R) :
    strictUpperPart A = of (fun (i j : Fin l) ↦ if (i : ℕ) < (j : ℕ) then A i j else 0) := rfl

@[simp, grind =] theorem strictUpperPart_apply {l : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin l) (Fin l) R) (i j : Fin l) :
    strictUpperPart A i j = if (i : ℕ) < (j : ℕ) then A i j else 0 := rfl

@[simp] theorem strictUpperPart_zero {l : ℕ} {R : Type*} [Zero R] :
    strictUpperPart (0 : Matrix (Fin l) (Fin l) R) = 0 := by ext i j; simp

@[simp] theorem strictUpperPart_one {l : ℕ} {R : Type*} [Zero R] [One R] :
    strictUpperPart (1 : Matrix (Fin l) (Fin l) R) = 0 := by
  ext i j; by_cases h : (i : ℕ) < (j : ℕ)
  · simp [h, one_apply_ne (Fin.ne_of_lt h)]
  · simp [h]

@[simp] theorem strictUpperPart_neg {l : ℕ} {R : Type*} [AddGroup R]
    (A : Matrix (Fin l) (Fin l) R) : strictUpperPart (-A) = -strictUpperPart A := by
  ext i j; by_cases h : (i : ℕ) < (j : ℕ) <;> simp [h]

@[simp] theorem strictUpperPart_add {l : ℕ} {R : Type*} [AddZeroClass R]
    (A B : Matrix (Fin l) (Fin l) R) :
    strictUpperPart (A + B) = strictUpperPart A + strictUpperPart B := by
  ext i j; by_cases h : (i : ℕ) < (j : ℕ) <;> simp [h]

@[simp] theorem strictUpperPart_sub {l : ℕ} {R : Type*} [AddGroup R]
    (A B : Matrix (Fin l) (Fin l) R) :
    strictUpperPart (A - B) = strictUpperPart A - strictUpperPart B := by
  ext i j; by_cases h : (i : ℕ) < (j : ℕ) <;> simp [h]

@[simp] theorem strictUpperPart_smul {l : ℕ} {S R : Type*} [Zero R] [SMulZeroClass S R]
    (c : S) (A : Matrix (Fin l) (Fin l) R) : strictUpperPart (c • A) = c • strictUpperPart A := by
  ext i j; by_cases h : (i : ℕ) < (j : ℕ) <;> simp [h]

/-- `strictUpperPart A` is upper triangular. -/
theorem isUpperTriangular_strictUpperPart {l : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin l) (Fin l) R) : (strictUpperPart A).IsUpperTriangular := fun i j hij ↦ by
  rw [strictUpperPart_apply, ite_eq_right (show ¬ (i : ℕ) < (j : ℕ) by
    have hlt : (j : ℕ) < (i : ℕ) := hij; omega)]

/-- Every diagonal entry of `strictUpperPart A` vanishes. -/
theorem strictUpperPart_diag {l : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin l) (Fin l) R) (i : Fin l) : strictUpperPart A i i = 0 := by simp

/-- Taking the strictly upper triangular part commutes with `Fin.castLE` restriction. -/
theorem strictUpperPart_submatrix_castLE {k l : ℕ} {R : Type*} [Zero R] (hkl : k ≤ l)
    (A : Matrix (Fin l) (Fin l) R) :
    strictUpperPart (A.submatrix (Fin.castLE hkl) (Fin.castLE hkl)) =
      (strictUpperPart A).submatrix (Fin.castLE hkl) (Fin.castLE hkl) := by ext i j; simp

/-- Adding the identity to `strictUpperPart A` yields an upper-unitriangular matrix. -/
theorem isUpperUnitriangular_one_add_strictUpperPart {l : ℕ} {R : Type*} [AddMonoidWithOne R]
    (A : Matrix (Fin l) (Fin l) R) : (1 + strictUpperPart A).IsUpperUnitriangular :=
  (isUpperUnitriangular_def _).mpr
    ⟨blockTriangular_one.add (isUpperTriangular_strictUpperPart A), fun _ ↦ by simp⟩

/-- Over any commutative ring, `1 + strictUpperPart A` is a unit (determinant `1`). -/
theorem isUnit_one_add_strictUpperPart {l : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin l) (Fin l) R) : IsUnit (1 + strictUpperPart A) :=
  (isUnit_iff_isUnit_det _).mpr (isUpperUnitriangular_one_add_strictUpperPart A).isUnit_det

/-- Every symmetric matrix with unit diagonal splits as
`G = 1 + strictUpperPart G + (strictUpperPart G)ᵀ`. -/
theorem eq_one_add_strictUpperPart_add_transpose {l : ℕ} {R : Type*} [AddCommMonoidWithOne R]
    {G : Matrix (Fin l) (Fin l) R} (hG : Gᵀ = G) (hdiag : ∀ i, G i i = 1) :
    G = 1 + strictUpperPart G + (strictUpperPart G)ᵀ := by
  ext i j
  change G i j = (1 : Matrix (Fin l) (Fin l) R) i j + strictUpperPart G i j +
    strictUpperPart G j i
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
  · simp [Fin.ne_of_lt hij, hij, show ¬ (j : ℕ) < (i : ℕ) by omega]
  · obtain rfl : i = j := Fin.ext hij; simp [hdiag i]
  · have hsym : G j i = G i j := congrFun (congrFun hG i) j
    simp [(Fin.ne_of_lt hij).symm, hij, show ¬ (i : ℕ) < (j : ℕ) by omega, hsym]

end StrictUpperPart

/-! ### 2. Unit-column orthogonality level and Barlow (2013) bounds -/

section OrthogonalityLevel

/-- The *orthogonality level* of `Q : Matrix (Fin m) (Fin k) ℝ`, defined as
`‖strictUpperPart (Qᵀ * Q)‖` in the Euclidean operator norm. -/
noncomputable def orthogonalityLevel {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  ‖strictUpperPart (Qᵀ * Q)‖

/-- Definitional formula for `Matrix.orthogonalityLevel`. -/
theorem orthogonalityLevel_def {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ) :
    orthogonalityLevel Q = ‖strictUpperPart (Qᵀ * Q)‖ := rfl

/-- The orthogonality level is always nonnegative. -/
theorem orthogonalityLevel_nonneg {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ) :
    0 ≤ orthogonalityLevel Q := norm_nonneg _

/-- Since `strictUpperPart 1 = 0`, `orthogonalityLevel Q = ‖strictUpperPart (1 - Qᵀ * Q)‖`. -/
theorem orthogonalityLevel_eq_norm_strictUpperPart_one_sub {m k : ℕ}
    (Q : Matrix (Fin m) (Fin k) ℝ) :
    orthogonalityLevel Q = ‖strictUpperPart (1 - Qᵀ * Q)‖ := by
  rw [orthogonalityLevel_def, strictUpperPart_sub, strictUpperPart_one, zero_sub, norm_neg]

private lemma l2_opNorm_le_bound {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℝ (Fin k), ‖toEuclideanLin A x‖ ≤ C * ‖x‖) : ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]; exact ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ h x

private lemma norm_toEuclideanLin_le_l2_opNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    ‖toEuclideanLin A x‖ ≤ ‖A‖ * ‖x‖ := A.l2_opNorm_mulVec x

private lemma l2_opNorm_transpose {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A

private lemma norm_sq_toEuclideanLin {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    ‖toEuclideanLin A x‖ ^ 2 = ⟪x, toEuclideanLin (Aᵀ * A) x⟫ := by
  classical
  have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin A (1 : Matrix ι ι ℝ) x
  have hone : toEuclideanLin (1 : Matrix ι ι ℝ) (toEuclideanLin A x) = toEuclideanLin A x := by
    ext i; simp [Matrix.toLpLin_apply]
  simp only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial, hone] at h1
  rwa [real_inner_self_eq_norm_sq] at h1

private lemma l2_opNorm_le_one_of_transpose_mul_self {m l : ℕ} {U : Matrix (Fin m) (Fin l) ℝ}
    (hU : Uᵀ * U = 1) : ‖U‖ ≤ 1 := by
  refine l2_opNorm_le_bound U zero_le_one fun x ↦ ?_; rw [one_mul]
  refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
  rw [norm_sq_toEuclideanLin, hU, show toEuclideanLin (1 : Matrix (Fin l) (Fin l) ℝ) x = x by
    ext i; simp, real_inner_self_eq_norm_sq]

private lemma l2_opNorm_mul_diagonal_mul_le {m l p : ℕ} {U : Matrix (Fin m) (Fin l) ℝ}
    {V : Matrix (Fin l) (Fin p) ℝ} {d : Fin l → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hd : ∀ k, |d k| ≤ C) : ‖U * diagonal d * V‖ ≤ C := by
  have hdiag : ‖diagonal d‖ ≤ C := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hC).mpr fun k ↦ by simpa [Real.norm_eq_abs] using hd k
  calc ‖U * diagonal d * V‖ ≤ (‖U‖ * ‖diagonal d‖) * ‖V‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (1 * C) * 1 := by gcongr
    _ = C := by ring

/-- `colEmbed hjk` embeds `Fin j` into `Fin k` for `j ≤ k`. -/
private def colEmbed {j k : ℕ} (hjk : j ≤ k) : Matrix (Fin k) (Fin j) ℝ :=
  of fun x s ↦ if x = Fin.castLE hjk s then 1 else 0

private lemma colEmbed_apply {j k : ℕ} (hjk : j ≤ k) (x : Fin k) (s : Fin j) :
    colEmbed hjk x s = if x = Fin.castLE hjk s then 1 else 0 := rfl

private lemma colEmbed_transpose_mul {j k : ℕ} (hjk : j ≤ k) :
    (colEmbed hjk)ᵀ * colEmbed hjk = 1 := by
  ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hjk a)]
  · simp [colEmbed_apply, (Fin.castLE_injective hjk).eq_iff, Matrix.one_apply]
  · intro x _ hx; simp [colEmbed_apply, hx]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma l2_opNorm_colEmbed_le_one {j k : ℕ} (hjk : j ≤ k) : ‖colEmbed hjk‖ ≤ 1 :=
  l2_opNorm_le_one_of_transpose_mul_self (colEmbed_transpose_mul hjk)

private lemma mul_colEmbed {m j k : ℕ} (hjk : j ≤ k) (Q : Matrix (Fin m) (Fin k) ℝ) :
    Q * colEmbed hjk = Q.submatrix id (Fin.castLE hjk) := by
  ext i s; rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hjk s)]
  · simp [colEmbed_apply]
  · intro x _ hx; simp [colEmbed_apply, hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Restricting columns via `Fin.castLE` does not increase the Euclidean operator norm. -/
theorem l2_opNorm_submatrix_castLE_le {m j k : ℕ} (hjk : j ≤ k) (Q : Matrix (Fin m) (Fin k) ℝ) :
    ‖Q.submatrix id (Fin.castLE hjk)‖ ≤ ‖Q‖ := by
  rw [← mul_colEmbed hjk Q]
  exact (Matrix.l2_opNorm_mul Q (colEmbed hjk)).trans
    (by simpa using mul_le_mul_of_nonneg_left (l2_opNorm_colEmbed_le_one hjk) (norm_nonneg Q))

/-- Restricting a square matrix to a leading principal submatrix via `Fin.castLE` does not increase
the Euclidean operator norm. -/
theorem l2_opNorm_submatrix_castLE_sq_le {j k : ℕ} (hjk : j ≤ k) (M : Matrix (Fin k) (Fin k) ℝ) :
    ‖M.submatrix (Fin.castLE hjk) (Fin.castLE hjk)‖ ≤ ‖M‖ := by
  rw [← show ((M.submatrix id (Fin.castLE hjk))ᵀ.submatrix id (Fin.castLE hjk))ᵀ =
      M.submatrix (Fin.castLE hjk) (Fin.castLE hjk) by ext a b; rfl, l2_opNorm_transpose]
  exact (l2_opNorm_submatrix_castLE_le hjk _).trans
    (by rw [l2_opNorm_transpose]; exact l2_opNorm_submatrix_castLE_le hjk M)

/-- If every column of `X : Matrix (Fin m) (Fin k) ℝ` has Euclidean norm at most `B` (`0 ≤ B`),
then `‖X‖ ≤ Real.sqrt k * B`. -/
theorem l2_opNorm_le_sqrt_card_mul_max_col {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hcol : ∀ j : Fin k, ‖WithLp.toLp 2 (X.col j)‖ ≤ B) :
    ‖X‖ ≤ Real.sqrt k * B := by
  refine l2_opNorm_le_bound X (by positivity) fun x ↦ ?_
  have hvec : toEuclideanLin X x = ∑ j : Fin k, x j • WithLp.toLp 2 (X.col j) := by
    ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]
  rw [hvec]
  calc ‖∑ j : Fin k, x j • WithLp.toLp 2 (X.col j)‖
      ≤ ∑ j : Fin k, ‖x j • WithLp.toLp 2 (X.col j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin k, |x j| * B := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hcol j) (abs_nonneg _)
    _ = (∑ j : Fin k, |x j|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ (Real.sqrt k * ‖x‖) * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB
          have hcs := Real.sum_mul_le_sqrt_mul_sqrt (s := Finset.univ)
            (f := fun _ : Fin k ↦ (1 : ℝ)) (g := fun j : Fin k ↦ |x j|)
          have h2 : ∑ j : Fin k, |x j| ^ 2 = ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs]
          have h1 : ∑ _j : Fin k, (1 : ℝ) ^ 2 = (k : ℝ) := by simp
          have h3 : ∑ j : Fin k, (1 : ℝ) * |x j| = ∑ j : Fin k, |x j| := by simp
          rw [h1, h2, h3, Real.sqrt_sq (norm_nonneg x)] at hcs; exact hcs
    _ = Real.sqrt k * B * ‖x‖ := by ring

/-- The orthogonality level is monotone under taking a leading-column prefix `Fin.castLE`. -/
theorem orthogonalityLevel_submatrix_castLE_le {m j k : ℕ} (hjk : j ≤ k)
    (Q : Matrix (Fin m) (Fin k) ℝ) :
    orthogonalityLevel (Q.submatrix id (Fin.castLE hjk)) ≤ orthogonalityLevel Q := by
  have hgram : (Q.submatrix id (Fin.castLE hjk))ᵀ * Q.submatrix id (Fin.castLE hjk) =
      (Qᵀ * Q).submatrix (Fin.castLE hjk) (Fin.castLE hjk) := by
    ext a b; simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [orthogonalityLevel_def, orthogonalityLevel_def, hgram, strictUpperPart_submatrix_castLE]
  exact l2_opNorm_submatrix_castLE_sq_le hjk (strictUpperPart (Qᵀ * Q))

/-- Extending a matrix on the right by columns that are mutually orthonormal and orthogonal to all
leading columns leaves `orthogonalityLevel` unchanged. -/
theorem orthogonalityLevel_eq_submatrix_castLE_of_orthonormal_tail {m k n : ℕ} (hkn : k ≤ n)
    (Q : Matrix (Fin m) (Fin n) ℝ)
    (htail : ∀ i j : Fin n, k ≤ (j : ℕ) → Q.col i ⬝ᵥ Q.col j = if i = j then 1 else 0) :
    orthogonalityLevel Q = orthogonalityLevel (Q.submatrix id (Fin.castLE hkn)) := by
  refine le_antisymm ?_ (orthogonalityLevel_submatrix_castLE_le hkn Q)
  set P : Matrix (Fin m) (Fin k) ℝ := Q.submatrix id (Fin.castLE hkn)
  have hdecomp : strictUpperPart (Qᵀ * Q) =
      colEmbed hkn * strictUpperPart (Pᵀ * P) * (colEmbed hkn)ᵀ := by
    ext a b
    have hrhs : (colEmbed hkn * strictUpperPart (Pᵀ * P) * (colEmbed hkn)ᵀ) a b =
        if ha : (a : ℕ) < k then
          if hb : (b : ℕ) < k then strictUpperPart (Pᵀ * P) ⟨a, ha⟩ ⟨b, hb⟩ else 0
        else 0 := by
      rw [Matrix.mul_apply]
      by_cases hb : (b : ℕ) < k
      · have hbeq : b = Fin.castLE hkn ⟨b, hb⟩ := Fin.ext rfl
        rw [Finset.sum_eq_single ⟨b, hb⟩ (fun s _ hs ↦ by
            have hne : b ≠ Fin.castLE hkn s := fun h ↦ hs (Fin.ext (congrArg Fin.val h).symm)
            simp [colEmbed_apply, hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        rw [Matrix.transpose_apply, colEmbed_apply, ite_eq_left hbeq, mul_one, Matrix.mul_apply]
        by_cases ha : (a : ℕ) < k
        · have haeq : a = Fin.castLE hkn ⟨a, ha⟩ := Fin.ext rfl
          rw [dite_eq_left ha, dite_eq_left hb,
            Finset.sum_eq_single ⟨a, ha⟩ (fun s _ hs ↦ by
              have hne : a ≠ Fin.castLE hkn s := fun h ↦ hs (Fin.ext (congrArg Fin.val h).symm)
              simp [colEmbed_apply, hne]) (fun h ↦ absurd (Finset.mem_univ _) h),
            colEmbed_apply, ite_eq_left haeq, one_mul]
        · rw [dite_eq_right ha]
          exact Finset.sum_eq_zero fun s _ ↦ by
            have hne : a ≠ Fin.castLE hkn s := fun h ↦ ha (h ▸ s.2)
            simp [colEmbed_apply, hne]
      · have h0 : ∑ s : Fin k, (colEmbed hkn * strictUpperPart (Pᵀ * P)) a s *
            (colEmbed hkn)ᵀ s b = 0 := Finset.sum_eq_zero fun s _ ↦ by
          have hne : b ≠ Fin.castLE hkn s := fun h ↦ hb (h ▸ s.2)
          simp [colEmbed_apply, hne]
        rw [h0]; split_ifs <;> rfl
    rw [hrhs]
    by_cases ha : (a : ℕ) < k <;> by_cases hb : (b : ℕ) < k
    · simp only [ha, hb, ↓reduceDIte, strictUpperPart_apply, Matrix.mul_apply,
        Matrix.transpose_apply, P, Matrix.submatrix_apply, id_eq, Fin.castLE_mk]
    · have hge : k ≤ (b : ℕ) := by omega
      simp only [ha, hb, ↓reduceDIte, strictUpperPart_apply]
      split_ifs with hab
      · have hdot : (Qᵀ * Q) a b = Q.col a ⬝ᵥ Q.col b := rfl
        rw [hdot, htail a b hge, ite_eq_right (Fin.ne_of_lt hab)]
      · rfl
    · simp [ha, show ¬ (a : ℕ) < (b : ℕ) by omega]
    · have hge : k ≤ (b : ℕ) := by omega
      simp only [ha, ↓reduceDIte, strictUpperPart_apply]
      split_ifs with hab
      · have hdot : (Qᵀ * Q) a b = Q.col a ⬝ᵥ Q.col b := rfl
        rw [hdot, htail a b hge, ite_eq_right (Fin.ne_of_lt hab)]
      · rfl
  rw [orthogonalityLevel_def, orthogonalityLevel_def, hdecomp]
  have h1 : ‖colEmbed hkn‖ ≤ 1 := l2_opNorm_colEmbed_le_one hkn
  have h2 : ‖(colEmbed hkn)ᵀ‖ ≤ 1 := by rw [l2_opNorm_transpose]; exact h1
  calc ‖colEmbed hkn * strictUpperPart (Pᵀ * P) * (colEmbed hkn)ᵀ‖
      ≤ (‖colEmbed hkn‖ * ‖strictUpperPart (Pᵀ * P)‖) * ‖(colEmbed hkn)ᵀ‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (1 * ‖strictUpperPart (Pᵀ * P)‖) * 1 := by gcongr
    _ = ‖strictUpperPart (Pᵀ * P)‖ := by ring

/-- A unit-column matrix has orthogonality level zero iff its columns are orthonormal. -/
theorem orthogonalityLevel_eq_zero_iff {m k : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ}
    (hunit : ∀ j : Fin k, Q.col j ⬝ᵥ Q.col j = 1) : orthogonalityLevel Q = 0 ↔ Qᵀ * Q = 1 := by
  constructor
  · intro h0; have hS : strictUpperPart (Qᵀ * Q) = 0 := norm_eq_zero.mp h0
    have hsym : (Qᵀ * Q)ᵀ = Qᵀ * Q := by simp [Matrix.transpose_mul]
    rw [eq_one_add_strictUpperPart_add_transpose hsym hunit, hS]; simp
  · intro horth; rw [orthogonalityLevel_def, horth, strictUpperPart_one, norm_zero]

/-- For `i < j`, `|Q.col i ⬝ᵥ Q.col j| ≤ orthogonalityLevel Q`. -/
theorem abs_dotProduct_col_le_orthogonalityLevel {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ)
    {i j : Fin k} (hij : i < j) : |Q.col i ⬝ᵥ Q.col j| ≤ orthogonalityLevel Q := by
  have hij' : (i : ℕ) < (j : ℕ) := hij
  simpa only [orthogonalityLevel_def, strictUpperPart_apply, hij', ↓reduceIte, Real.norm_eq_abs,
    Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.col_apply] using
    Matrix.norm_apply_le_l2_opNorm (strictUpperPart (Qᵀ * Q)) i j

/-- The Euclidean norm of the inner products of column `j` against any leading column prefix
of length `p ≤ j` is bounded by `orthogonalityLevel Q`. -/
theorem norm_prefix_transpose_mulVec_col_le_orthogonalityLevel {m k p : ℕ}
    (Q : Matrix (Fin m) (Fin k) ℝ) (j : Fin k) (hpj : p ≤ (j : ℕ)) :
    ‖WithLp.toLp 2 ((Q.submatrix id (Fin.castLE (by omega : p ≤ k)))ᵀ *ᵥ Q.col j)‖ ≤
      orthogonalityLevel Q := by
  have hp : p ≤ k := by omega
  let ej : EuclideanSpace ℝ (Fin k) := PiLp.single 2 j 1
  have hej : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
  have heq : WithLp.toLp 2 ((Q.submatrix id (Fin.castLE hp))ᵀ *ᵥ Q.col j) =
      toEuclideanLin ((colEmbed hp)ᵀ * strictUpperPart (Qᵀ * Q)) ej := by
    ext i
    have hilt : ((Fin.castLE hp i : Fin k) : ℕ) < (j : ℕ) := by simp only [Fin.val_castLE]; omega
    have hrhs : (toEuclideanLin ((colEmbed hp)ᵀ * strictUpperPart (Qᵀ * Q)) ej) i =
        ((colEmbed hp)ᵀ * strictUpperPart (Qᵀ * Q)) i j := by
      simp [ej, Matrix.toLpLin_apply, Matrix.mulVec_single, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.col_apply]
    rw [hrhs, Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hp i)
      (fun x _ hx ↦ by simp [colEmbed_apply, hx]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Matrix.transpose_apply, colEmbed_apply, ite_eq_left rfl, one_mul, strictUpperPart_apply,
      ite_eq_left hilt, Matrix.mul_apply]; rfl
  rw [heq]
  have h1 : ‖(colEmbed hp)ᵀ‖ ≤ 1 := by rw [l2_opNorm_transpose]; exact l2_opNorm_colEmbed_le_one hp
  calc ‖toEuclideanLin ((colEmbed hp)ᵀ * strictUpperPart (Qᵀ * Q)) ej‖
      ≤ ‖(colEmbed hp)ᵀ * strictUpperPart (Qᵀ * Q)‖ * ‖ej‖ := norm_toEuclideanLin_le_l2_opNorm _ ej
    _ ≤ (‖(colEmbed hp)ᵀ‖ * ‖strictUpperPart (Qᵀ * Q)‖) * 1 := by
        rw [hej]; exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) zero_le_one
    _ ≤ (1 * orthogonalityLevel Q) * 1 := by rw [orthogonalityLevel_def]; gcongr
    _ = orthogonalityLevel Q := by ring

/-- For a unit-column matrix `Q : Matrix (Fin m) (Fin (k + 1)) ℝ`,
`‖WithLp.toLp 2 (Qᵀ *ᵥ Q.col (Fin.last k) - Pi.single (Fin.last k) 1)‖ ≤ orthogonalityLevel Q`. -/
theorem norm_transpose_mulVec_col_last_sub_single_le {m k : ℕ}
    {Q : Matrix (Fin m) (Fin (k + 1)) ℝ} (hunit : ∀ j : Fin (k + 1), Q.col j ⬝ᵥ Q.col j = 1) :
    ‖WithLp.toLp 2 (Qᵀ *ᵥ Q.col (Fin.last k) - Pi.single (Fin.last k) 1)‖ ≤
      orthogonalityLevel Q := by
  let ej : EuclideanSpace ℝ (Fin (k + 1)) := PiLp.single 2 (Fin.last k) 1
  have hej : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
  let lhs : EuclideanSpace ℝ (Fin (k + 1)) :=
    WithLp.toLp 2 (Qᵀ *ᵥ Q.col (Fin.last k) - Pi.single (Fin.last k) (1 : ℝ))
  have heq : lhs = toEuclideanLin (strictUpperPart (Qᵀ * Q)) ej := by
    ext i
    have hlhs : lhs i = (∑ t : Fin m, Q t i * Q t (Fin.last k)) -
        (Pi.single (Fin.last k) (1 : ℝ) : Fin (k + 1) → ℝ) i := by
      simp [lhs, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.col_apply]
    have hrhs : (toEuclideanLin (strictUpperPart (Qᵀ * Q)) ej) i =
        (strictUpperPart (Qᵀ * Q)) i (Fin.last k) := by
      simp [ej, Matrix.toLpLin_apply, Matrix.mulVec_single]
    rw [hlhs, hrhs]; by_cases hi : i = Fin.last k
    · subst hi; have hdot : ∑ t : Fin m, Q t (Fin.last k) * Q t (Fin.last k) = 1 := hunit _
      simp [hdot]
    · have hlt : (i : ℕ) < (Fin.last k : ℕ) := by
        have hne : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h); simp only [Fin.val_last]; omega
      rw [Pi.single_eq_of_ne hi, sub_zero, strictUpperPart_apply, ite_eq_left hlt,
        Matrix.mul_apply]; rfl
  change ‖lhs‖ ≤ orthogonalityLevel Q; rw [heq]
  simpa [hej, orthogonalityLevel_def] using
    norm_toEuclideanLin_le_l2_opNorm (strictUpperPart (Qᵀ * Q)) ej

/-- Upper sandwich: if `|Q.col i ⬝ᵥ Q.col j| ≤ M` (`0 ≤ M`) for all `i < j`, then
`orthogonalityLevel Q ≤ k * M`. -/
theorem orthogonalityLevel_le_card_mul_of_abs_dotProduct_col_le {m k : ℕ}
    (Q : Matrix (Fin m) (Fin k) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hdot : ∀ i j : Fin k, i < j → |Q.col i ⬝ᵥ Q.col j| ≤ M) :
    orthogonalityLevel Q ≤ (k : ℝ) * M := by
  rw [orthogonalityLevel_def]
  have hcol : ∀ j : Fin k, ‖WithLp.toLp 2 ((strictUpperPart (Qᵀ * Q)).col j)‖ ≤
      Real.sqrt k * M := fun j ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    calc ∑ i : Fin k, ‖WithLp.toLp 2 ((strictUpperPart (Qᵀ * Q)).col j) i‖ ^ 2
        ≤ ∑ _i : Fin k, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          simp only [Matrix.col_apply, strictUpperPart_apply, Real.norm_eq_abs]
          split_ifs with hij
          · exact pow_le_pow_left₀ (abs_nonneg _) (hdot i j hij) 2
          · simp [sq_nonneg]
      _ = (k : ℝ) * M ^ 2 := by simp
  calc ‖strictUpperPart (Qᵀ * Q)‖
      ≤ Real.sqrt k * (Real.sqrt k * M) := l2_opNorm_le_sqrt_card_mul_max_col _ (by positivity) hcol
    _ = (Real.sqrt k * Real.sqrt k) * M := by ring
    _ = (k : ℝ) * M := by rw [Real.mul_self_sqrt (Nat.cast_nonneg k)]

private lemma sq_norm_toEuclideanLin_le_and_ge {m k : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ}
    (hunit : ∀ j : Fin k, Q.col j ⬝ᵥ Q.col j = 1) (x : EuclideanSpace ℝ (Fin k)) :
    (1 - 2 * orthogonalityLevel Q) * ‖x‖ ^ 2 ≤ ‖toEuclideanLin Q x‖ ^ 2 ∧
      ‖toEuclideanLin Q x‖ ^ 2 ≤ (1 + 2 * orthogonalityLevel Q) * ‖x‖ ^ 2 := by
  have hgram_norm : ‖Qᵀ * Q - 1‖ ≤ 2 * orthogonalityLevel Q := by
    have hsym : (Qᵀ * Q)ᵀ = Qᵀ * Q := by simp [Matrix.transpose_mul]
    have hsub : Qᵀ * Q - 1 = strictUpperPart (Qᵀ * Q) + (strictUpperPart (Qᵀ * Q))ᵀ := by
      conv_lhs => rw [eq_one_add_strictUpperPart_add_transpose hsym hunit]
      abel
    rw [hsub, orthogonalityLevel_def]
    calc ‖strictUpperPart (Qᵀ * Q) + (strictUpperPart (Qᵀ * Q))ᵀ‖
        ≤ ‖strictUpperPart (Qᵀ * Q)‖ + ‖(strictUpperPart (Qᵀ * Q))ᵀ‖ := norm_add_le _ _
      _ = 2 * ‖strictUpperPart (Qᵀ * Q)‖ := by rw [l2_opNorm_transpose]; ring
  have hdiff : ‖toEuclideanLin Q x‖ ^ 2 - ‖x‖ ^ 2 = ⟪x, toEuclideanLin (Qᵀ * Q - 1) x⟫ := by
    have hone : toEuclideanLin (1 : Matrix (Fin k) (Fin k) ℝ) x = x := by ext i; simp
    rw [norm_sq_toEuclideanLin, ← real_inner_self_eq_norm_sq, map_sub, LinearMap.sub_apply, hone,
      inner_sub_right]
  have habs : |‖toEuclideanLin Q x‖ ^ 2 - ‖x‖ ^ 2| ≤ 2 * orthogonalityLevel Q * ‖x‖ ^ 2 := by
    rw [hdiff]
    calc |⟪x, toEuclideanLin (Qᵀ * Q - 1) x⟫|
        ≤ ‖x‖ * ‖toEuclideanLin (Qᵀ * Q - 1) x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖Qᵀ * Q - 1‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_l2_opNorm _ x) (norm_nonneg x)
      _ = ‖Qᵀ * Q - 1‖ * ‖x‖ ^ 2 := by ring
      _ ≤ (2 * orthogonalityLevel Q) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hgram_norm (sq_nonneg _)
  have hpair := abs_le.mp habs
  constructor <;> linarith

/-- **Barlow (2013) upper operator-norm bound**: `‖Q‖ ≤ √(1 + 2 * orthogonalityLevel Q)`. -/
theorem l2_opNorm_le_sqrt_one_add_two_mul_orthogonalityLevel {m k : ℕ}
    {Q : Matrix (Fin m) (Fin k) ℝ} (hunit : ∀ j : Fin k, Q.col j ⬝ᵥ Q.col j = 1) :
    ‖Q‖ ≤ Real.sqrt (1 + 2 * orthogonalityLevel Q) := by
  have hpos : 0 ≤ 1 + 2 * orthogonalityLevel Q := by linarith [orthogonalityLevel_nonneg Q]
  refine l2_opNorm_le_bound Q (Real.sqrt_nonneg _) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt hpos]; exact (sq_norm_toEuclideanLin_le_and_ge hunit x).2

/-- **Barlow (2013) linear operator-norm bound**: `‖Q‖ ≤ 1 + orthogonalityLevel Q`. -/
theorem l2_opNorm_le_one_add_orthogonalityLevel {m k : ℕ}
    {Q : Matrix (Fin m) (Fin k) ℝ} (hunit : ∀ j : Fin k, Q.col j ⬝ᵥ Q.col j = 1) :
    ‖Q‖ ≤ 1 + orthogonalityLevel Q :=
  (l2_opNorm_le_sqrt_one_add_two_mul_orthogonalityLevel hunit).trans
    (Real.sqrt_le_iff.mpr ⟨by linarith [orthogonalityLevel_nonneg Q],
      by nlinarith [orthogonalityLevel_nonneg Q]⟩)

/-- Every singular value of a unit-column matrix `Q` is at most `1 + orthogonalityLevel Q`. -/
theorem singularValues_le_one_add_orthogonalityLevel {m k : ℕ}
    {Q : Matrix (Fin m) (Fin k) ℝ} (hunit : ∀ j : Fin k, Q.col j ⬝ᵥ Q.col j = 1) (i : ℕ) :
    (toEuclideanLin Q).singularValues i ≤ 1 + orthogonalityLevel Q := by
  have hμ : 0 ≤ 1 + orthogonalityLevel Q := by linarith [orthogonalityLevel_nonneg Q]
  by_cases hi : i < min m k
  · obtain ⟨D, hD⟩ := exists_orderedThinSVD Q
    have h0 : 0 < min m k := Nat.zero_lt_of_lt hi
    have hnorm : D.s ⟨0, h0⟩ = ‖Q‖ := by
      rw [hD.singularValues_zero_eq_l2_opNorm h0, Matrix.l2_opNorm_def]; rfl
    rw [(hD.singularValues_eq ⟨i, hi⟩).symm]
    exact (hD.2 (Nat.zero_le i)).trans
      (hnorm.le.trans (l2_opNorm_le_one_add_orthogonalityLevel hunit))
  · have hrank : Module.finrank ℝ (LinearMap.range (toEuclideanLin Q)) ≤ i := by
      have h1 : Q.rank ≤ m := by simpa using Q.rank_le_card_height
      have h2 : Q.rank ≤ k := by simpa using Q.rank_le_card_width
      rw [← Q.rank_eq_finrank_range_toEuclideanLin]; omega
    rw [(toEuclideanLin Q).singularValues_eq_zero_iff_le_finrank_range.mpr hrank]; exact hμ

/-- **Barlow (2013) lower coercivity bound**: for `orthogonalityLevel Q < 1 / 2`,
`√(1 - 2 * orthogonalityLevel Q) * ‖x‖ ≤ ‖toEuclideanLin Q x‖`. -/
theorem sqrt_one_sub_two_mul_orthogonalityLevel_mul_le_norm {m k : ℕ}
    {Q : Matrix (Fin m) (Fin k) ℝ} (hunit : ∀ j : Fin k, Q.col j ⬝ᵥ Q.col j = 1)
    (hμ : orthogonalityLevel Q < 1 / 2) (x : EuclideanSpace ℝ (Fin k)) :
    Real.sqrt (1 - 2 * orthogonalityLevel Q) * ‖x‖ ≤ ‖toEuclideanLin Q x‖ := by
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by linarith)]; exact (sq_norm_toEuclideanLin_le_and_ge hunit x).1

/-- **Barlow (2013) lower singular-value bound**: for `orthogonalityLevel Q < 1 / 2`,
every singular value indexed by `i : Fin k` is at least `√(1 - 2 * orthogonalityLevel Q)`. -/
theorem sqrt_one_sub_two_mul_orthogonalityLevel_le_singularValues {m k : ℕ}
    {Q : Matrix (Fin m) (Fin k) ℝ} (hunit : ∀ j : Fin k, Q.col j ⬝ᵥ Q.col j = 1)
    (hμ : orthogonalityLevel Q < 1 / 2) (i : Fin k) :
    Real.sqrt (1 - 2 * orthogonalityLevel Q) ≤ (toEuclideanLin Q).singularValues i := by
  have hinj : Function.Injective (toEuclideanLin Q) := fun x y hxy ↦ by
    have hle := sqrt_one_sub_two_mul_orthogonalityLevel_mul_le_norm hunit hμ (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hle (Real.sqrt_pos.mpr (by linarith)))
        (norm_nonneg _)))
  have hkm : k ≤ m := by
    have hr : Q.rank = k := by
      rw [Q.rank_eq_finrank_range_toEuclideanLin, LinearMap.finrank_range_of_inj hinj,
        finrank_euclideanSpace, Fintype.card_fin]
    have hm : Q.rank ≤ m := by simpa using Q.rank_le_card_height
    omega
  obtain ⟨D, hD⟩ := exists_orderedThinSVD Q
  let ik : Fin (min m k) := ⟨i.1, Nat.lt_min.2 ⟨lt_of_lt_of_le i.2 hkm, i.2⟩⟩
  rw [(hD.singularValues_eq ik).symm]
  let v : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun j ↦ D.V j ik)
  have hv_norm : ‖v‖ = 1 := (sq_eq_sq₀ (norm_nonneg v) zero_le_one).mp <| by
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    simpa only [v, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, dotProduct, ↓reduceIte, ← sq] using
      hD.1.dotProduct_col_V ik ik
  have hu_norm : ‖WithLp.toLp 2 (fun j ↦ D.U j ik)‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [EuclideanSpace.norm_sq_eq, one_pow]
      simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, dotProduct, ↓reduceIte, ← sq] using
        hD.1.dotProduct_col_U ik ik
  have hQv : toEuclideanLin Q v = D.s ik • WithLp.toLp 2 (fun j ↦ D.U j ik) := by
    ext j; simpa only [v, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul] using congrFun (hD.1.mulVec_col_V ik) j
  have hnorm_Qv : ‖toEuclideanLin Q v‖ = D.s ik := by
    rw [hQv, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (hD.1.2.2.1 ik)]
  simpa only [hv_norm, mul_one, hnorm_Qv] using
    sqrt_one_sub_two_mul_orthogonalityLevel_mul_le_norm hunit hμ v

/-- If a unit-column matrix `Q` has `orthogonalityLevel Q < 1 / 2`, then `Qᵀ * Q` is a unit. -/
theorem isUnit_gram_of_orthogonalityLevel_lt_half {m k : ℕ}
    {Q : Matrix (Fin m) (Fin k) ℝ} (hunit : ∀ j : Fin k, Q.col j ⬝ᵥ Q.col j = 1)
    (hμ : orthogonalityLevel Q < 1 / 2) : IsUnit (Qᵀ * Q) := by
  refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_; by_contra hnot
  obtain ⟨v, hv_ne, hv0⟩ :=
    Matrix.exists_mulVec_eq_zero_iff.mpr (by simpa [isUnit_iff_ne_zero] using hnot)
  let x : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h ↦ hv_ne (congrArg WithLp.ofLp h)
  have hGx : toEuclideanLin (Qᵀ * Q) x = 0 := by
    ext i; simpa [x, Matrix.toLpLin_apply] using congrFun hv0 i
  have hle := (sq_norm_toEuclideanLin_le_and_ge hunit x).1
  rw [norm_sq_toEuclideanLin, hGx, inner_zero_right] at hle
  linarith [mul_pos (show 0 < 1 - 2 * orthogonalityLevel Q by linarith)
    (pow_pos (norm_pos_iff.mpr hx_ne) 2)]

/-- **Barlow (2013) Gram-inverse operator-norm bound**: for `orthogonalityLevel Q < 1 / 2`,
`‖(Qᵀ * Q)⁻¹‖ ≤ (1 - 2 * orthogonalityLevel Q)⁻¹`. -/
theorem l2_opNorm_gram_inv_le_of_orthogonalityLevel_lt_half {m k : ℕ}
    {Q : Matrix (Fin m) (Fin k) ℝ} (hunit : ∀ j : Fin k, Q.col j ⬝ᵥ Q.col j = 1)
    (hμ : orthogonalityLevel Q < 1 / 2) : ‖(Qᵀ * Q)⁻¹‖ ≤ (1 - 2 * orthogonalityLevel Q)⁻¹ := by
  have h12 : 0 < 1 - 2 * orthogonalityLevel Q := by linarith
  have hdet : IsUnit (Qᵀ * Q).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gram_of_orthogonalityLevel_lt_half hunit hμ)
  refine l2_opNorm_le_bound _ (by positivity) fun y ↦ ?_
  set x : EuclideanSpace ℝ (Fin k) := toEuclideanLin (Qᵀ * Q)⁻¹ y
  have hGx : toEuclideanLin (Qᵀ * Q) x = y := by
    ext i; simp only [x, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hlow : (1 - 2 * orthogonalityLevel Q) * ‖x‖ ^ 2 ≤ ⟪x, y⟫ :=
    (sq_norm_toEuclideanLin_le_and_ge hunit x).1.trans_eq (by rw [norm_sq_toEuclideanLin, hGx])
  by_cases hx0 : ‖x‖ = 0
  · rw [hx0]; positivity
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    have hmul : (1 - 2 * orthogonalityLevel Q) * ‖x‖ ≤ ‖y‖ := by
      nlinarith [hlow, real_inner_le_norm x y]
    rw [← div_eq_inv_mul]; exact (le_div_iff₀' h12).mpr hmul

/-- Inverse-coercivity bound for `orthogonalityLevel Q < 1 / 2`. -/
theorem norm_le_inv_sqrt_mul_norm_toEuclideanLin {m k : ℕ}
    {Q : Matrix (Fin m) (Fin k) ℝ} (hunit : ∀ j : Fin k, Q.col j ⬝ᵥ Q.col j = 1)
    (hμ : orthogonalityLevel Q < 1 / 2) (x : EuclideanSpace ℝ (Fin k)) :
    ‖x‖ ≤ (Real.sqrt (1 - 2 * orthogonalityLevel Q))⁻¹ * ‖toEuclideanLin Q x‖ := by
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀' (Real.sqrt_pos.mpr (by linarith))).mpr
    (sqrt_one_sub_two_mul_orthogonalityLevel_mul_le_norm hunit hμ x)

end OrthogonalityLevel

/-! ### 3. Björck–Paige (1992) / Paige (2009) Augmented Householder WY Representation -/

section AugmentedHouseholder

/-- The `j`-th augmented Householder vector `v_j = (-e_j, q_j) ∈ ℝ^{l + r}`. -/
def augHouseholderVec {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ) (j : Fin l) :
    Fin l ⊕ Fin r → ℝ := Sum.elim (-(Pi.single j (1 : ℝ))) (Q.col j)

/-- Definitional formula for `Matrix.augHouseholderVec`. -/
theorem augHouseholderVec_def {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ) (j : Fin l) :
    augHouseholderVec Q j = Sum.elim (-(Pi.single j (1 : ℝ))) (Q.col j) := rfl

@[simp, grind =] theorem augHouseholderVec_inl {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ)
    (j i : Fin l) : augHouseholderVec Q j (Sum.inl i) = -((Pi.single j (1 : ℝ) : Fin l → ℝ) i) :=
  rfl

@[simp, grind =] theorem augHouseholderVec_inr {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ)
    (j : Fin l) (i : Fin r) : augHouseholderVec Q j (Sum.inr i) = Q i j := rfl

/-- The `j`-th augmented Householder reflection matrix `P_j = I - v_j v_jᵀ` on `Fin l ⊕ Fin r`. -/
def augHouseholder {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ) (j : Fin l) :
    Matrix (Fin l ⊕ Fin r) (Fin l ⊕ Fin r) ℝ :=
  1 - vecMulVec (augHouseholderVec Q j) (augHouseholderVec Q j)

/-- Definitional formula for `Matrix.augHouseholder`. -/
theorem augHouseholder_def {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ) (j : Fin l) :
    augHouseholder Q j = 1 - vecMulVec (augHouseholderVec Q j) (augHouseholderVec Q j) := rfl

/-- When column `j` of `Q` is a unit vector, `‖v_j‖₂² = 2`. -/
theorem augHouseholderVec_dotProduct_self {r l : ℕ} {Q : Matrix (Fin r) (Fin l) ℝ} {j : Fin l}
    (hj : Q.col j ⬝ᵥ Q.col j = 1) : augHouseholderVec Q j ⬝ᵥ augHouseholderVec Q j = 2 := by
  simp only [augHouseholderVec_def, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply, neg_mul_neg]
  have h1 : ∑ i : Fin l, (Pi.single j (1 : ℝ) : Fin l → ℝ) i *
      (Pi.single j (1 : ℝ) : Fin l → ℝ) i = 1 := by
    rw [Finset.sum_eq_single j (fun _ _ hij ↦ by simp [Pi.single_eq_of_ne hij])
      (fun h ↦ absurd (Finset.mem_univ j) h)]; simp
  have h2 : ∑ i : Fin r, Q.col j i * Q.col j i = 1 := hj
  rw [h1, h2]; norm_num

/-- When column `j` of `Q` is a unit vector, `augHouseholder Q j` coincides with the standard
Householder reflection `Matrix.householder (WithLp.toLp 2 (augHouseholderVec Q j))`. -/
theorem augHouseholder_eq_householder {r l : ℕ} {Q : Matrix (Fin r) (Fin l) ℝ} {j : Fin l}
    (hj : Q.col j ⬝ᵥ Q.col j = 1) :
    augHouseholder Q j = householder (WithLp.toLp 2 (augHouseholderVec Q j)) := by
  have hnorm_sq : ‖WithLp.toLp 2 (augHouseholderVec Q j)‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, dotProduct, ← sq] using
      augHouseholderVec_dotProduct_self hj
  have hne : WithLp.toLp 2 (augHouseholderVec Q j) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm_sq; norm_num at hnorm_sq
  rw [householder_of_ne_zero hne, hnorm_sq, div_self (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  simp [augHouseholder_def]

@[simp] theorem transpose_augHouseholder {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ) (j : Fin l) :
    (augHouseholder Q j)ᵀ = augHouseholder Q j := by
  ext a b; simp only [augHouseholder_def, transpose_sub, transpose_one, transpose_vecMulVec]

/-- When column `j` of `Q` is a unit vector, `augHouseholder Q j` is an involution. -/
theorem augHouseholder_mul_self {r l : ℕ} {Q : Matrix (Fin r) (Fin l) ℝ} {j : Fin l}
    (hj : Q.col j ⬝ᵥ Q.col j = 1) : augHouseholder Q j * augHouseholder Q j = 1 := by
  rw [augHouseholder_eq_householder hj, householder_mul_self]

/-- When column `j` of `Q` is a unit vector, `augHouseholder Q j ∈ unitaryGroup`. -/
theorem augHouseholder_mem_unitaryGroup {r l : ℕ} {Q : Matrix (Fin r) (Fin l) ℝ} {j : Fin l}
    (hj : Q.col j ⬝ᵥ Q.col j = 1) : augHouseholder Q j ∈ unitaryGroup (Fin l ⊕ Fin r) ℝ := by
  rw [augHouseholder_eq_householder hj]; exact householder_mem_unitaryGroup _

/-- When column `j` of `Q` is a unit vector, `‖augHouseholder Q j‖ ≤ 1`. -/
theorem l2_opNorm_augHouseholder_le_one {r l : ℕ} {Q : Matrix (Fin r) (Fin l) ℝ} {j : Fin l}
    (hj : Q.col j ⬝ᵥ Q.col j = 1) : ‖augHouseholder Q j‖ ≤ 1 := by
  have hsq : ‖augHouseholder Q j‖ * ‖augHouseholder Q j‖ =
      ‖(1 : Matrix (Fin l ⊕ Fin r) (Fin l ⊕ Fin r) ℝ)‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem (augHouseholder_mem_unitaryGroup hj)]
  nlinarith [norm_nonneg (augHouseholder Q j),
    (Matrix.l2_opNorm_one_le : ‖(1 : Matrix (Fin l ⊕ Fin r) (Fin l ⊕ Fin r) ℝ)‖ ≤ 1)]

/-- Leading product `P_0 P_1 ⋯ P_{p - 1}` of the first `p` augmented Householder reflections. -/
def augHouseholderProd {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ) :
    (p : ℕ) → p ≤ l → Matrix (Fin l ⊕ Fin r) (Fin l ⊕ Fin r) ℝ
  | 0, _ => 1
  | p + 1, hp => augHouseholderProd Q p (Nat.le_of_succ_le hp) * augHouseholder Q ⟨p, hp⟩

@[simp] theorem augHouseholderProd_zero {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ) :
    augHouseholderProd Q 0 (Nat.zero_le l) = 1 := rfl

theorem augHouseholderProd_succ {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ) {p : ℕ} (hp : p + 1 ≤ l) :
    augHouseholderProd Q (p + 1) hp =
      augHouseholderProd Q p (Nat.le_of_succ_le hp) * augHouseholder Q ⟨p, hp⟩ := rfl

/-- If the first `p` columns of `Q` are unit vectors, `augHouseholderProd Q p hp` is orthogonal. -/
theorem augHouseholderProd_mem_unitaryGroup {r l : ℕ} {Q : Matrix (Fin r) (Fin l) ℝ}
    {p : ℕ} (hp : p ≤ l) (hunit : ∀ j : Fin l, (j : ℕ) < p → Q.col j ⬝ᵥ Q.col j = 1) :
    augHouseholderProd Q p hp ∈ unitaryGroup (Fin l ⊕ Fin r) ℝ := by
  induction p with
  | zero => exact Submonoid.one_mem _
  | succ p ih =>
    rw [augHouseholderProd_succ]
    exact Submonoid.mul_mem _ (ih (Nat.le_of_succ_le hp) fun j hj ↦ hunit j (by omega))
      (augHouseholder_mem_unitaryGroup (hunit ⟨p, hp⟩ (Nat.lt_succ_self p)))

/-- If `x j = 0`, then `augHouseholder Q j` fixes `Sum.elim x 0`. -/
theorem augHouseholder_mulVec_inl_zero_of_ne {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ)
    (j : Fin l) {x : Fin l → ℝ} (hx : x j = 0) :
    augHouseholder Q j *ᵥ Sum.elim x 0 = Sum.elim x 0 := by
  have hdot : augHouseholderVec Q j ⬝ᵥ Sum.elim x 0 = 0 := by
    simp only [augHouseholderVec_def, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Pi.neg_apply]
    rw [Finset.sum_eq_single j (fun _ _ hij ↦ by simp [Pi.single_eq_of_ne hij])
      (fun h ↦ absurd (Finset.mem_univ j) h)]; simp [hx]
  rw [augHouseholder_def, sub_mulVec, one_mulVec, vecMulVec_mulVec, hdot]; ext a; simp

/-- If `x` is supported strictly before index `p`, then `augHouseholderProd Q q hq` agrees with
`augHouseholderProd Q p` on `Sum.elim x 0` for all `p ≤ q ≤ l`. -/
theorem augHouseholderProd_mulVec_of_support_lt {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ)
    {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ l) {x : Fin l → ℝ} (hx : ∀ i : Fin l, p ≤ (i : ℕ) → x i = 0) :
    augHouseholderProd Q q hq *ᵥ Sum.elim x 0 =
      augHouseholderProd Q p (hpq.trans hq) *ᵥ Sum.elim x 0 := by
  induction q with
  | zero => obtain rfl : p = 0 := Nat.eq_zero_of_le_zero hpq; rfl
  | succ q ih =>
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · rfl
    · rw [augHouseholderProd_succ, ← Matrix.mulVec_mulVec,
        augHouseholder_mulVec_inl_zero_of_ne Q ⟨q, hq⟩ (hx ⟨q, hq⟩ (Nat.le_of_lt_succ hlt))]
      exact ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hq)

/-- Paige's strictly upper triangular orthogonality matrix
`S = (I + U)⁻¹ U`, where `U = strictUpperPart (Qᵀ * Q)`. -/
noncomputable def paigeOrthMatrix {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ) :
    Matrix (Fin l) (Fin l) ℝ :=
  (1 + strictUpperPart (Qᵀ * Q))⁻¹ * strictUpperPart (Qᵀ * Q)

/-- Definitional formula for `Matrix.paigeOrthMatrix`. -/
theorem paigeOrthMatrix_def {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ) :
    paigeOrthMatrix Q = (1 + strictUpperPart (Qᵀ * Q))⁻¹ * strictUpperPart (Qᵀ * Q) := rfl

private lemma one_sub_paigeOrthMatrix {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ) :
    1 - paigeOrthMatrix Q = (1 + strictUpperPart (Qᵀ * Q))⁻¹ := by
  set U := strictUpperPart (Qᵀ * Q)
  have hmul : (1 + U)⁻¹ * (1 + U) = 1 :=
    Matrix.nonsing_inv_mul _ (isUpperUnitriangular_one_add_strictUpperPart _).isUnit_det
  rw [paigeOrthMatrix_def]
  calc 1 - (1 + U)⁻¹ * U = (1 + U)⁻¹ * (1 + U) - (1 + U)⁻¹ * U := by rw [hmul]
    _ = (1 + U)⁻¹ * (1 + U - U) := by rw [mul_sub]
    _ = (1 + U)⁻¹ := by simp

private lemma paigeOrthMatrix_mul_one_add {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ) :
    paigeOrthMatrix Q * (1 + strictUpperPart (Qᵀ * Q)) = strictUpperPart (Qᵀ * Q) := by
  set U := strictUpperPart (Qᵀ * Q)
  have hmul : (1 + U)⁻¹ * (1 + U) = 1 :=
    Matrix.nonsing_inv_mul _ (isUpperUnitriangular_one_add_strictUpperPart _).isUnit_det
  have hcomm : U * (1 + U) = (1 + U) * U := by rw [mul_add, add_mul, mul_one, one_mul]
  rw [paigeOrthMatrix_def, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hmul, Matrix.one_mul]

private def wyPrefixU {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ) (p : ℕ) :
    Matrix (Fin l) (Fin l) ℝ :=
  of fun a b : Fin l ↦ if (a : ℕ) < (b : ℕ) ∧ (b : ℕ) < p then (Qᵀ * Q) a b else 0

private def wyMask {l : ℕ} (p : ℕ) : Matrix (Fin l) (Fin l) ℝ :=
  diagonal fun i : Fin l ↦ if (i : ℕ) < p then (1 : ℝ) else 0

private def wyM {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ) :
    (p : ℕ) → p ≤ l → Matrix (Fin l) (Fin l) ℝ
  | 0, _ => 0
  | p + 1, hp =>
    let Mp := wyM Q p (Nat.le_of_succ_le hp)
    let E : Matrix (Fin l) (Fin l) ℝ := Matrix.single ⟨p, hp⟩ ⟨p, hp⟩ 1
    Mp + E - Mp * (Qᵀ * Q) * E

private lemma wyM_apply_eq_zero_of_le {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ) :
    ∀ (p : ℕ) (hp : p ≤ l) (a b : Fin l), p ≤ (b : ℕ) → wyM Q p hp a b = 0
  | 0, _, _, _, _ => rfl
  | p + 1, hp, a, b, hb => by
    let j : Fin l := ⟨p, hp⟩
    have hne : j ≠ b := fun h ↦ by have : p = (b : ℕ) := congrArg Fin.val h; omega
    have hprev : wyM Q p (Nat.le_of_succ_le hp) a b = 0 :=
      wyM_apply_eq_zero_of_le Q p (Nat.le_of_succ_le hp) a b (by omega)
    have hmul0 : (wyM Q p (Nat.le_of_succ_le hp) * (Qᵀ * Q) *
        Matrix.single j j (1 : ℝ)) a b = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [Matrix.single_apply_of_col_ne j k hne (1 : ℝ), mul_zero]
    change wyM Q p (Nat.le_of_succ_le hp) a b + Matrix.single j j (1 : ℝ) a b -
        (wyM Q p (Nat.le_of_succ_le hp) * (Qᵀ * Q) * Matrix.single j j (1 : ℝ)) a b = 0
    rw [hprev, hmul0, Matrix.single_apply_of_col_ne j a hne (1 : ℝ)]; norm_num

private lemma wyM_mul_single_eq_zero {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ)
    {p : ℕ} (hp : p + 1 ≤ l) :
    wyM Q p (Nat.le_of_succ_le hp) * Matrix.single ⟨p, hp⟩ ⟨p, hp⟩ (1 : ℝ) = 0 := by
  let j : Fin l := ⟨p, hp⟩
  ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : j = k
  · subst hk; rw [wyM_apply_eq_zero_of_le Q p _ a j le_rfl, zero_mul]
  · rw [Matrix.single_apply_of_row_ne hk j b (1 : ℝ), mul_zero]

private lemma augHouseholder_eq_fromBlocks {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ) (j : Fin l) :
    augHouseholder Q j =
      fromBlocks (1 - Matrix.single j j (1 : ℝ)) (Matrix.single j j (1 : ℝ) * Qᵀ)
        (Q * Matrix.single j j (1 : ℝ)) (1 - Q * Matrix.single j j (1 : ℝ) * Qᵀ) := by
  ext (a | a) (b | b)
  · change (1 : Matrix (Fin l ⊕ Fin r) (Fin l ⊕ Fin r) ℝ) (Sum.inl a) (Sum.inl b) -
        augHouseholderVec Q j (Sum.inl a) * augHouseholderVec Q j (Sum.inl b) =
      (1 : Matrix (Fin l) (Fin l) ℝ) a b - Matrix.single j j (1 : ℝ) a b
    have hone : (1 : Matrix (Fin l ⊕ Fin r) (Fin l ⊕ Fin r) ℝ) (Sum.inl a) (Sum.inl b) =
        (1 : Matrix (Fin l) (Fin l) ℝ) a b := by
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    rw [hone, augHouseholderVec_inl, augHouseholderVec_inl, neg_mul_neg]; congr 1
    by_cases haj : j = a <;> by_cases hbj : j = b
    · subst haj; subst hbj; simp
    · subst haj
      rw [Pi.single_eq_of_ne (Ne.symm hbj), mul_zero, Matrix.single_apply_of_col_ne j j hbj 1]
    · subst hbj
      rw [Pi.single_eq_of_ne (Ne.symm haj), zero_mul, Matrix.single_apply_of_row_ne haj j j 1]
    · rw [Pi.single_eq_of_ne (Ne.symm haj), zero_mul, Matrix.single_apply_of_row_ne haj j b 1]
  · change (1 : Matrix (Fin l ⊕ Fin r) (Fin l ⊕ Fin r) ℝ) (Sum.inl a) (Sum.inr b) -
        augHouseholderVec Q j (Sum.inl a) * augHouseholderVec Q j (Sum.inr b) =
      (Matrix.single j j (1 : ℝ) * Qᵀ) a b
    rw [one_apply_ne Sum.inl_ne_inr, zero_sub, augHouseholderVec_inl, augHouseholderVec_inr,
      neg_mul, neg_neg, Matrix.mul_apply, Finset.sum_eq_single j
        (fun k _ hk ↦ by rw [Matrix.single_apply_of_col_ne j a hk.symm 1, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
    by_cases haj : j = a
    · subst haj; simp
    · rw [Pi.single_eq_of_ne (Ne.symm haj), zero_mul, Matrix.single_apply_of_row_ne haj j j 1,
        zero_mul]
  · change (1 : Matrix (Fin l ⊕ Fin r) (Fin l ⊕ Fin r) ℝ) (Sum.inr a) (Sum.inl b) -
        augHouseholderVec Q j (Sum.inr a) * augHouseholderVec Q j (Sum.inl b) =
      (Q * Matrix.single j j (1 : ℝ)) a b
    rw [one_apply_ne Sum.inr_ne_inl, zero_sub, augHouseholderVec_inr, augHouseholderVec_inl,
      mul_neg, neg_neg, Matrix.mul_apply, Finset.sum_eq_single j
        (fun k _ hk ↦ by rw [Matrix.single_apply_of_row_ne hk.symm j b 1, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
    by_cases hbj : j = b
    · subst hbj; simp
    · rw [Pi.single_eq_of_ne (Ne.symm hbj), mul_zero, Matrix.single_apply_of_col_ne j j hbj 1,
        mul_zero]
  · change (1 : Matrix (Fin l ⊕ Fin r) (Fin l ⊕ Fin r) ℝ) (Sum.inr a) (Sum.inr b) -
        augHouseholderVec Q j (Sum.inr a) * augHouseholderVec Q j (Sum.inr b) =
      (1 : Matrix (Fin r) (Fin r) ℝ) a b - (Q * Matrix.single j j (1 : ℝ) * Qᵀ) a b
    have hone : (1 : Matrix (Fin l ⊕ Fin r) (Fin l ⊕ Fin r) ℝ) (Sum.inr a) (Sum.inr b) =
        (1 : Matrix (Fin r) (Fin r) ℝ) a b := by
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    rw [hone, augHouseholderVec_inr, augHouseholderVec_inr]; congr 1
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_apply, Finset.sum_eq_single j
        (fun k _ hk ↦ by rw [Matrix.single_apply_of_row_ne hk.symm j j 1, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ j) h)]; simp
    · intro k _ hk
      have h0 : (Q * Matrix.single j j (1 : ℝ)) a k = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun x _ ↦ by rw [Matrix.single_apply_of_col_ne j x hk.symm 1,
          mul_zero]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h

private lemma augHouseholderProd_eq_fromBlocks_wyM {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ)
    (p : ℕ) (hp : p ≤ l) :
    augHouseholderProd Q p hp =
      fromBlocks (1 - wyM Q p hp) (wyM Q p hp * Qᵀ) (Q * wyM Q p hp)
        (1 - Q * wyM Q p hp * Qᵀ) := by
  induction p with
  | zero =>
    simp only [augHouseholderProd_zero, wyM, sub_zero, Matrix.zero_mul, Matrix.mul_zero]
    rw [← Matrix.fromBlocks_one]
  | succ p ih =>
    set Mp := wyM Q p (Nat.le_of_succ_le hp)
    set E : Matrix (Fin l) (Fin l) ℝ := Matrix.single ⟨p, hp⟩ ⟨p, hp⟩ 1
    have hMpE : Mp * E = 0 := wyM_mul_single_eq_zero Q hp
    have hstep : wyM Q (p + 1) hp = Mp + E - Mp * (Qᵀ * Q) * E := rfl
    rw [augHouseholderProd_succ, ih (Nat.le_of_succ_le hp), augHouseholder_eq_fromBlocks Q ⟨p, hp⟩,
      fromBlocks_multiply]
    have h11 : (1 - Mp) * (1 - E) + (Mp * Qᵀ) * (Q * E) = 1 - wyM Q (p + 1) hp := by
      rw [hstep]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hMpE,
        Matrix.mul_assoc]; abel
    have h12 : (1 - Mp) * (E * Qᵀ) + (Mp * Qᵀ) * (1 - Q * E * Qᵀ) = wyM Q (p + 1) hp * Qᵀ := by
      rw [hstep]
      have h0 : Mp * (E * Qᵀ) = 0 := by rw [← Matrix.mul_assoc, hMpE, Matrix.zero_mul]
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        h0, Matrix.mul_assoc]; abel
    have h21 : (Q * Mp) * (1 - E) + (1 - Q * Mp * Qᵀ) * (Q * E) = Q * wyM Q (p + 1) hp := by
      rw [hstep]
      have h0 : Q * (Mp * E) = 0 := by rw [hMpE, Matrix.mul_zero]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc, h0]; abel
    have h22 : (Q * Mp) * (E * Qᵀ) + (1 - Q * Mp * Qᵀ) * (1 - Q * E * Qᵀ) =
        1 - Q * wyM Q (p + 1) hp * Qᵀ := by
      rw [hstep]
      have h0 : Q * (Mp * (E * Qᵀ)) = 0 := by
        rw [← Matrix.mul_assoc Mp E, hMpE, Matrix.zero_mul, Matrix.mul_zero]
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_assoc, h0]; abel
    rw [h11, h12, h21, h22]

private lemma wyM_mul_one_add_wyPrefixU {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ)
    (p : ℕ) (hp : p ≤ l) : wyM Q p hp * (1 + wyPrefixU Q p) = wyMask p := by
  induction p with
  | zero => ext a b; simp [wyM, wyMask]
  | succ p ih =>
    set j : Fin l := ⟨p, hp⟩; set Mp := wyM Q p (Nat.le_of_succ_le hp)
    have hMp_mask : Mp * wyMask p = Mp := by
      ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single b
        (fun k _ hk ↦ by simp [wyMask, diagonal_apply_ne _ hk])
        (fun h ↦ absurd (Finset.mem_univ b) h)]
      by_cases hbp : (b : ℕ) < p
      · simp [wyMask, hbp]
      · rw [wyMask, diagonal_apply_eq, ite_eq_right hbp, mul_zero,
          (wyM_apply_eq_zero_of_le Q p _ a b (by omega)).symm]
    have hUp_diff : wyPrefixU Q (p + 1) =
        wyPrefixU Q p + wyMask p * (Qᵀ * Q) * Matrix.single j j (1 : ℝ) := by
      ext a b
      have hterm : ((wyMask (l := l) p * (Qᵀ * Q) * Matrix.single j j (1 : ℝ)) :
          Matrix (Fin l) (Fin l) ℝ) a b = if (a : ℕ) < p ∧ b = j then (Qᵀ * Q) a b else 0 := by
        rw [Matrix.mul_apply]; by_cases hbj : b = j
        · subst hbj
          rw [Finset.sum_eq_single j
            (fun k _ hk ↦ by rw [Matrix.single_apply_of_row_ne hk.symm j j 1, mul_zero])
            (fun h ↦ absurd (Finset.mem_univ j) h), Matrix.single_apply_same, mul_one,
            Matrix.mul_apply, Finset.sum_eq_single a
              (fun k _ hk ↦ by simp [wyMask, diagonal_apply_ne _ hk.symm])
              (fun h ↦ absurd (Finset.mem_univ a) h)]
          by_cases hap : (a : ℕ) < p <;> simp [wyMask, hap]
        · rw [ite_eq_right (by intro h; exact hbj h.2)]
          exact Finset.sum_eq_zero fun k _ ↦ by
            rw [Matrix.single_apply_of_col_ne j k (Ne.symm hbj) 1, mul_zero]
      change wyPrefixU Q (p + 1) a b = wyPrefixU Q p a b +
        ((wyMask (l := l) p * (Qᵀ * Q) * Matrix.single j j (1 : ℝ)) :
          Matrix (Fin l) (Fin l) ℝ) a b
      rw [hterm]; simp only [wyPrefixU, of_apply]; by_cases hbj : b = j
      · subst hbj; have h1 : ¬ ((a : ℕ) < (j : ℕ) ∧ (j : ℕ) < p) := by simp [j]
        by_cases hap : (a : ℕ) < p
        · rw [ite_eq_left ⟨hap, Nat.lt_succ_self p⟩, ite_eq_right h1, ite_eq_left ⟨hap, rfl⟩,
            zero_add]
        · rw [ite_eq_right (fun h ↦ hap h.1), ite_eq_right h1, ite_eq_right (fun h ↦ hap h.1),
            add_zero]
      · have hbp : (b : ℕ) ≠ p := fun h ↦ hbj (Fin.ext h)
        have hiff : ((a : ℕ) < (b : ℕ) ∧ (b : ℕ) < p + 1) ↔
            ((a : ℕ) < (b : ℕ) ∧ (b : ℕ) < p) := by omega
        have hno : ¬ ((a : ℕ) < p ∧ b = j) := fun h ↦ hbj h.2
        have hr0 : (if (a : ℕ) < p ∧ b = j then (Qᵀ * Q) a b else 0) = 0 := ite_eq_right hno
        rw [hr0, add_zero]
        by_cases hcond : (a : ℕ) < (b : ℕ) ∧ (b : ℕ) < p
        · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
        · rw [ite_eq_right (fun h ↦ hcond (hiff.mp h)), ite_eq_right hcond]
    have hE_1Up1 : Matrix.single j j (1 : ℝ) * (1 + wyPrefixU Q (p + 1)) =
        Matrix.single j j (1 : ℝ) := by
      have hEU : Matrix.single j j (1 : ℝ) * wyPrefixU Q (p + 1) = 0 := by
        ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : j = k
        · subst hk
          rw [wyPrefixU, of_apply, ite_eq_right (show ¬ ((j : ℕ) < (b : ℕ) ∧ (b : ℕ) < p + 1) by
            have hjv : (j : ℕ) = p := rfl; omega), mul_zero]
        · rw [Matrix.single_apply_of_col_ne j a hk 1, zero_mul]
      rw [mul_add, Matrix.mul_one, hEU, add_zero]
    have hmask_add : wyMask (l := l) (p + 1) = wyMask p + Matrix.single j j (1 : ℝ) := by
      ext a b; change wyMask (l := l) (p + 1) a b = wyMask p a b + Matrix.single j j (1 : ℝ) a b
      by_cases hab : a = b
      · subst hab; by_cases hap : (a : ℕ) < p
        · have haj : j ≠ a := fun h ↦ by have : p = (a : ℕ) := congrArg Fin.val h; omega
          rw [wyMask, wyMask, diagonal_apply_eq, diagonal_apply_eq,
            ite_eq_left (by omega : (a : ℕ) < p + 1), ite_eq_left hap,
            Matrix.single_apply_of_row_ne haj j a 1, add_zero]
        · by_cases haj : j = a
          · subst haj; simp [wyMask, j]
          · have hbp : (a : ℕ) ≠ p := fun h ↦ haj (Fin.ext h.symm)
            rw [wyMask, wyMask, diagonal_apply_eq, diagonal_apply_eq,
              ite_eq_right (by omega : ¬ (a : ℕ) < p + 1), ite_eq_right hap,
              Matrix.single_apply_of_row_ne haj j a 1, add_zero]
      · rw [wyMask, wyMask, diagonal_apply_ne _ hab, diagonal_apply_ne _ hab]
        by_cases haj : j = a
        · subst haj; rw [Matrix.single_apply_of_col_ne j j hab 1, add_zero]
        · rw [Matrix.single_apply_of_row_ne haj j b 1, add_zero]
    have hMp1 : Mp * (1 + wyPrefixU Q (p + 1)) =
        wyMask p + Mp * (Qᵀ * Q) * Matrix.single j j (1 : ℝ) := by
      rw [hUp_diff, ← add_assoc, mul_add, ih (Nat.le_of_succ_le hp), ← Matrix.mul_assoc Mp,
        ← Matrix.mul_assoc Mp, hMp_mask]
    change (Mp + Matrix.single j j (1 : ℝ) - Mp * (Qᵀ * Q) * Matrix.single j j (1 : ℝ)) *
      (1 + wyPrefixU Q (p + 1)) = wyMask (p + 1)
    rw [sub_mul, add_mul, hMp1, hE_1Up1, Matrix.mul_assoc (Mp * (Qᵀ * Q)), hE_1Up1, hmask_add]; abel

/-- **Björck–Paige (1992) WY block representation**: for any real matrix
`Q : Matrix (Fin r) (Fin l) ℝ`, setting `S = paigeOrthMatrix Q`,
`augHouseholderProd Q l le_rfl = [[S, (1 - S) * Qᵀ], [Q * (1 - S), 1 - Q * (1 - S) * Qᵀ]]`. -/
theorem augHouseholderProd_eq_fromBlocks {r l : ℕ} (Q : Matrix (Fin r) (Fin l) ℝ) :
    augHouseholderProd Q l le_rfl =
      fromBlocks (paigeOrthMatrix Q) ((1 - paigeOrthMatrix Q) * Qᵀ)
        (Q * (1 - paigeOrthMatrix Q)) (1 - Q * (1 - paigeOrthMatrix Q) * Qᵀ) := by
  have hmask : wyMask (l := l) l = 1 := by
    ext a b; by_cases hab : a = b
    · subst hab; simp [wyMask]
    · simp [wyMask, hab]
  have hU : wyPrefixU Q l = strictUpperPart (Qᵀ * Q) := by
    ext a b; simp [wyPrefixU, strictUpperPart_apply]
  have hmul : wyM Q l le_rfl * (1 + strictUpperPart (Qᵀ * Q)) = 1 := by
    simpa [hmask, hU] using wyM_mul_one_add_wyPrefixU Q l le_rfl
  have hdet : IsUnit (1 + strictUpperPart (Qᵀ * Q)).det :=
    (isUpperUnitriangular_one_add_strictUpperPart _).isUnit_det
  have hMl : wyM Q l le_rfl = 1 - paigeOrthMatrix Q := by
    rw [one_sub_paigeOrthMatrix]
    calc wyM Q l le_rfl = wyM Q l le_rfl * ((1 + strictUpperPart (Qᵀ * Q)) *
            (1 + strictUpperPart (Qᵀ * Q))⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = (1 + strictUpperPart (Qᵀ * Q))⁻¹ := by
          rw [← Matrix.mul_assoc, hmul, Matrix.one_mul]
  simpa only [hMl, sub_sub_cancel] using augHouseholderProd_eq_fromBlocks_wyM Q l le_rfl

/-- **Paige (2009) upper bound `‖paigeOrthMatrix Q‖ ≤ 1`** for unit-column `Q`. -/
theorem l2_opNorm_paigeOrthMatrix_le_one {r l : ℕ} {Q : Matrix (Fin r) (Fin l) ℝ}
    (hunit : ∀ j : Fin l, Q.col j ⬝ᵥ Q.col j = 1) : ‖paigeOrthMatrix Q‖ ≤ 1 := by
  have hP := augHouseholderProd_eq_fromBlocks Q
  have hgram : (augHouseholderProd Q l le_rfl)ᵀ * augHouseholderProd Q l le_rfl = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.star_mul_self_of_mem (augHouseholderProd_mem_unitaryGroup le_rfl fun j _ ↦ hunit j)
  refine l2_opNorm_le_bound (paigeOrthMatrix Q) zero_le_one fun x ↦ ?_; rw [one_mul]
  let z : EuclideanSpace ℝ (Fin l ⊕ Fin r) := WithLp.toLp 2 (Sum.elim x.ofLp 0)
  have hz_norm : ‖z‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg x)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; simp [z]
  have hPz_norm : ‖toEuclideanLin (augHouseholderProd Q l le_rfl) z‖ = ‖z‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg z)).mp <| by
      rw [norm_sq_toEuclideanLin, hgram, show toEuclideanLin
        (1 : Matrix (Fin l ⊕ Fin r) (Fin l ⊕ Fin r) ℝ) z = z by ext i; simp,
        real_inner_self_eq_norm_sq]
  have hSx_le : ‖toEuclideanLin (paigeOrthMatrix Q) x‖ ≤
      ‖toEuclideanLin (augHouseholderProd Q l le_rfl) z‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have hsum1 :
          ∑ i : Fin l, ‖(toEuclideanLin (augHouseholderProd Q l le_rfl) z) (Sum.inl i)‖ ^ 2 =
            ∑ i : Fin l, ‖(toEuclideanLin (paigeOrthMatrix Q) x) i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [hP]; simp [z, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      rw [hsum1]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact hSx_le.trans_eq (hPz_norm.trans hz_norm)

/-- **Paige (2009) lower comparison**: `orthogonalityLevel Q / (1 + orthogonalityLevel Q) ≤
‖paigeOrthMatrix Q‖`. -/
theorem div_orthogonalityLevel_le_l2_opNorm_paigeOrthMatrix {r l : ℕ}
    (Q : Matrix (Fin r) (Fin l) ℝ) :
    orthogonalityLevel Q / (1 + orthogonalityLevel Q) ≤ ‖paigeOrthMatrix Q‖ := by
  rw [div_le_iff₀ (by linarith [orthogonalityLevel_nonneg Q])]
  have h1 : ‖(1 : Matrix (Fin l) (Fin l) ℝ) + strictUpperPart (Qᵀ * Q)‖ ≤
      1 + orthogonalityLevel Q :=
    (norm_add_le _ _).trans (add_le_add Matrix.l2_opNorm_one_le le_rfl)
  calc orthogonalityLevel Q = ‖paigeOrthMatrix Q * (1 + strictUpperPart (Qᵀ * Q))‖ := by
        rw [paigeOrthMatrix_mul_one_add, orthogonalityLevel_def]
    _ ≤ ‖paigeOrthMatrix Q‖ * ‖(1 : Matrix (Fin l) (Fin l) ℝ) + strictUpperPart (Qᵀ * Q)‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ ‖paigeOrthMatrix Q‖ * (1 + orthogonalityLevel Q) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

/-- **Paige (2009) upper comparison**: `‖paigeOrthMatrix Q‖ ≤ 2 * orthogonalityLevel Q`. -/
theorem l2_opNorm_paigeOrthMatrix_le_two_mul_orthogonalityLevel {r l : ℕ}
    {Q : Matrix (Fin r) (Fin l) ℝ} (hunit : ∀ j : Fin l, Q.col j ⬝ᵥ Q.col j = 1) :
    ‖paigeOrthMatrix Q‖ ≤ 2 * orthogonalityLevel Q := by
  have hS : paigeOrthMatrix Q = (1 - paigeOrthMatrix Q) * strictUpperPart (Qᵀ * Q) := by
    rw [one_sub_paigeOrthMatrix, paigeOrthMatrix_def]
  have h1S : ‖(1 : Matrix (Fin l) (Fin l) ℝ) - paigeOrthMatrix Q‖ ≤ 2 := by
    calc ‖(1 : Matrix (Fin l) (Fin l) ℝ) - paigeOrthMatrix Q‖
        ≤ ‖(1 : Matrix (Fin l) (Fin l) ℝ)‖ + ‖paigeOrthMatrix Q‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add Matrix.l2_opNorm_one_le (l2_opNorm_paigeOrthMatrix_le_one hunit)
      _ = 2 := by norm_num
  calc ‖paigeOrthMatrix Q‖ = ‖(1 - paigeOrthMatrix Q) * strictUpperPart (Qᵀ * Q)‖ :=
        congrArg norm hS
    _ ≤ ‖1 - paigeOrthMatrix Q‖ * ‖strictUpperPart (Qᵀ * Q)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 2 * orthogonalityLevel Q := mul_le_mul_of_nonneg_right h1S (orthogonalityLevel_nonneg Q)

/-- The first column of `paigeOrthMatrix Q` vanishes whenever `0 < l`. -/
theorem paigeOrthMatrix_mulVec_single_zero {r l : ℕ} (hl : 0 < l) (Q : Matrix (Fin r) (Fin l) ℝ) :
    paigeOrthMatrix Q *ᵥ Pi.single ⟨0, hl⟩ 1 = 0 := by
  rw [paigeOrthMatrix_def, ← Matrix.mulVec_mulVec, show strictUpperPart (Qᵀ * Q) *ᵥ
    Pi.single ⟨0, hl⟩ (1 : ℝ) = 0 by
      ext i; simp [Matrix.mulVec_single, Matrix.col_apply, strictUpperPart_apply],
    Matrix.mulVec_zero]

/-- **Exact-orthonormal MGS–Householder QR identity (vector form)**: if `Qᵀ * Q = 1` and
`C = Q * R`, then `augHouseholderProd Q l le_rfl` maps `(R y, 0)` to `(0, C y)`. -/
theorem augHouseholderProd_mulVec_inl_zero_of_orthonormal {r l n : ℕ}
    {Q : Matrix (Fin r) (Fin l) ℝ} {R : Matrix (Fin l) (Fin n) ℝ} {C : Matrix (Fin r) (Fin n) ℝ}
    (horth : Qᵀ * Q = 1) (hCR : C = Q * R) (y : Fin n → ℝ) :
    augHouseholderProd Q l le_rfl *ᵥ Sum.elim (R *ᵥ y) (0 : Fin r → ℝ) =
      Sum.elim (0 : Fin l → ℝ) (C *ᵥ y) := by
  have hS0 : paigeOrthMatrix Q = 0 := by
    rw [paigeOrthMatrix_def, horth, strictUpperPart_one, Matrix.mul_zero]
  rw [augHouseholderProd_eq_fromBlocks Q, hS0, sub_zero, Matrix.mul_one, Matrix.one_mul]
  ext (a | a)
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · simp only [Sum.elim_inr, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    simpa [Matrix.mulVec, dotProduct] using
      (congrFun (by rw [hCR, ← Matrix.mulVec_mulVec] : C *ᵥ y = Q *ᵥ (R *ᵥ y)) a).symm

/-- **Exact-orthonormal MGS–Householder QR identity (matrix form)**. -/
theorem augHouseholderProd_mul_fromRows_eq_of_orthonormal {r l n : ℕ}
    {Q : Matrix (Fin r) (Fin l) ℝ} {R : Matrix (Fin l) (Fin n) ℝ} {C : Matrix (Fin r) (Fin n) ℝ}
    (horth : Qᵀ * Q = 1) (hCR : C = Q * R) :
    augHouseholderProd Q l le_rfl *
        (of fun (a : Fin l ⊕ Fin r) (j : Fin n) ↦ Sum.elim (fun i ↦ R i j) (fun _ ↦ 0) a) =
      of fun (a : Fin l ⊕ Fin r) (j : Fin n) ↦ Sum.elim (fun _ ↦ 0) (fun i ↦ C i j) a := by
  ext a j
  let X : Matrix (Fin l ⊕ Fin r) (Fin n) ℝ := of fun a j ↦ Sum.elim (fun i ↦ R i j) (fun _ ↦ 0) a
  have hcol1 : X.col j = Sum.elim (R *ᵥ Pi.single j (1 : ℝ)) (0 : Fin r → ℝ) := by
    ext (b | b) <;> simp [X, Matrix.col_apply, Matrix.mulVec_single]
  have hcol2 : Sum.elim (0 : Fin l → ℝ) (C *ᵥ Pi.single j (1 : ℝ)) a =
      Sum.elim (fun _ ↦ 0) (fun i ↦ C i j) a := by cases a <;> simp [Matrix.mulVec_single]
  change (augHouseholderProd Q l le_rfl * X) a j = _
  rw [show (augHouseholderProd Q l le_rfl * X) a j = (augHouseholderProd Q l le_rfl *ᵥ X.col j) a by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply], hcol1,
    augHouseholderProd_mulVec_inl_zero_of_orthonormal horth hCR (Pi.single j (1 : ℝ)), hcol2,
    of_apply]

end AugmentedHouseholder

/-! ### 4. Nearest Orthonormal Matrix and Polar-Factor Perturbation Theorems -/

section PolarPerturbation

private lemma svd_mul_diagonal_sub {m l : ℕ} (U : Matrix (Fin m) (Fin l) ℝ)
    (V : Matrix (Fin l) (Fin l) ℝ) (a b : Fin l → ℝ) :
    U * diagonal a * V - U * diagonal b * V = U * diagonal (fun k ↦ a k - b k) * V := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← diagonal_sub]

private lemma fullSVD_eval_eq_mul_diagonal {m l : ℕ} (hlm : l ≤ m) (D : FullSVD m l) :
    let s : Fin l → ℝ := fun k ↦ D.s (Fin.cast (min_eq_right hlm).symm k)
    D.eval = D.U.submatrix id (Fin.castLE hlm) * diagonal s * D.Vᵀ := by
  intro s; rw [FullSVD.eval_def]; ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ ↦ congrArg (· * D.Vᵀ b j) ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hlm b)
    (fun k _ hk ↦ by simp [FullSVD.sigmaMatrix_apply, show (k : ℕ) ≠ (b : ℕ) from
      fun h ↦ hk (Fin.ext h)]) (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single b (fun k _ hk ↦ by simp [diagonal_apply_ne _ hk])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hidx : (⟨(Fin.castLE hlm b : ℕ), Nat.lt_min.2 ⟨(Fin.castLE hlm b).2, b.2⟩⟩ :
      Fin (min m l)) = Fin.cast (min_eq_right hlm).symm b := Fin.ext rfl
  simp only [FullSVD.sigmaMatrix_apply, Fin.val_castLE, ↓reduceDIte, Matrix.submatrix_apply, id_eq,
    diagonal_apply_eq, s]; congr 1

private lemma quad_form_orthogonal_diagonal {l : ℕ} {P₁₁ V : Matrix (Fin l) (Fin l) ℝ}
    {d : Fin l → ℝ} (hV : Vᵀ * V = 1) (hgram : P₁₁ᵀ * P₁₁ = V * diagonal d * Vᵀ) (k : Fin l) :
    ‖toEuclideanLin P₁₁ (WithLp.toLp 2 (V.col k))‖ ^ 2 = d k := by
  let vk : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (V.col k)
  have hVvk : Vᵀ *ᵥ V.col k = Pi.single k 1 := by
    ext a; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (congrFun hV a) k
  have hmul : (V * diagonal d * Vᵀ) *ᵥ V.col k = d k • V.col k := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVvk]
    have hd : diagonal d *ᵥ Pi.single k (1 : ℝ) = d k • Pi.single k 1 := by
      ext a; rw [mulVec_diagonal]
      by_cases hak : a = k
      · subst hak; simp
      · simp [Pi.single_eq_of_ne hak]
    rw [hd, Matrix.mulVec_smul, Matrix.mulVec_single]; ext a; simp [Matrix.col_apply]
  have hdot : V.col k ⬝ᵥ V.col k = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.col_apply] using
      congrFun (congrFun hV k) k
  rw [norm_sq_toEuclideanLin, hgram, ← coe_toEuclideanCLM_eq_toEuclideanLin]
  change ⟪vk, toEuclideanCLM (𝕜 := ℝ) (V * diagonal d * Vᵀ) vk⟫ = d k
  rw [Matrix.inner_toEuclideanCLM]
  change V.col k ⬝ᵥ ((V * diagonal d * Vᵀ) *ᵥ V.col k) = d k
  rw [hmul, dotProduct_smul, hdot, smul_eq_mul, mul_one]

private lemma l2_opNorm_horz_one_le_sqrt_two {l m : ℕ} {C : Matrix (Fin m) (Fin l) ℝ}
    (hC : ‖C‖ ≤ 1) :
    ‖(of fun i (j : Fin l ⊕ Fin m) ↦
        Sum.elim (C i) ((1 : Matrix (Fin m) (Fin m) ℝ) i) j)‖ ≤ Real.sqrt 2 := by
  let M : Matrix (Fin m) (Fin l ⊕ Fin m) ℝ :=
    of fun i j ↦ Sum.elim (C i) ((1 : Matrix (Fin m) (Fin m) ℝ) i) j
  refine (sq_le_sq₀ (norm_nonneg M) (Real.sqrt_nonneg 2)).mp ?_
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hMMt : M * Mᵀ = C * Cᵀ + 1 := by
    ext i j; change ∑ k : Fin l ⊕ Fin m, M i k * M j k = (C * Cᵀ) i j + (1 : Matrix _ _ ℝ) i j
    rw [Fintype.sum_sum_type]; congr 1
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [M, one_apply_ne hki.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    by_cases hij : i = j
    · subst hij; simp [M]
    · simp [M, one_apply_ne hij, one_apply_ne (Ne.symm hij)]
  have hsq : ‖M‖ ^ 2 = ‖M * Mᵀ‖ := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self Mᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      l2_opNorm_transpose] at h1; rw [sq, h1]
  rw [hsq, hMMt]
  calc ‖C * Cᵀ + 1‖ ≤ ‖C * Cᵀ‖ + ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ := norm_add_le _ _
    _ ≤ ‖C‖ * ‖Cᵀ‖ + 1 := add_le_add (Matrix.l2_opNorm_mul _ _) Matrix.l2_opNorm_one_le
    _ = ‖C‖ * ‖C‖ + 1 := by rw [l2_opNorm_transpose]
    _ ≤ 1 * 1 + 1 := by gcongr
    _ = 2 := by norm_num

/-- **Polar-factor perturbation for orthogonal block columns**: given `l ≤ m` and blocks
`P₁₁`, `P₂₁` with `P₁₁ᵀ * P₁₁ + P₂₁ᵀ * P₂₁ = 1`, yields orthonormal `Ubar` and `C` satisfying
`Ubar - P₂₁ = C * P₁₁`, `‖Ubar - P₂₁‖ ≤ ‖P₁₁‖ ^ 2`, `‖[C, I]‖ ≤ √2` (plus vector/matrix forms),
the `U` perturbation bound when `P₂₁ = U * (1 - P₁₁)`, and agreement on `ker P₁₁`. -/
theorem exists_isOrthonormalCols_polar_of_orthogonal_blocks {l m : ℕ} (hlm : l ≤ m)
    {P₁₁ : Matrix (Fin l) (Fin l) ℝ} {P₂₁ : Matrix (Fin m) (Fin l) ℝ}
    (horth : P₁₁ᵀ * P₁₁ + P₂₁ᵀ * P₂₁ = 1) :
    ∃ (Ubar C : Matrix (Fin m) (Fin l) ℝ),
      Ubarᵀ * Ubar = 1 ∧ Ubar - P₂₁ = C * P₁₁ ∧ ‖Ubar - P₂₁‖ ≤ ‖P₁₁‖ ^ 2 ∧
      ‖(of fun i (j : Fin l ⊕ Fin m) ↦
          Sum.elim (C i) ((1 : Matrix (Fin m) (Fin m) ℝ) i) j)‖ ≤ Real.sqrt 2 ∧
      (∀ (x₁ : Fin l → ℝ) (x₂ : Fin m → ℝ),
        ‖WithLp.toLp 2 (C *ᵥ x₁ + x₂)‖ ≤ Real.sqrt 2 * ‖WithLp.toLp 2 (Sum.elim x₁ x₂)‖) ∧
      (∀ {p : ℕ} (X₁ : Matrix (Fin l) (Fin p) ℝ) (X₂ : Matrix (Fin m) (Fin p) ℝ),
        ‖C * X₁ + X₂‖ ≤ Real.sqrt 2 * ‖of fun (a : Fin l ⊕ Fin m) j ↦
            Sum.elim (fun i ↦ X₁ i j) (fun i ↦ X₂ i j) a‖) ∧
      (∀ U : Matrix (Fin m) (Fin l) ℝ, P₂₁ = U * (1 - P₁₁) →
        ‖Ubar - U‖ ≤ ‖P₁₁‖ ^ 2 + ‖U‖ * ‖P₁₁‖) ∧
      (∀ v : Fin l → ℝ, P₁₁ *ᵥ v = 0 → Ubar *ᵥ v = P₂₁ *ᵥ v) := by
  obtain ⟨D, hD⟩ := exists_fullSVD P₂₁
  let s : Fin l → ℝ := fun k ↦ D.s (Fin.cast (min_eq_right hlm).symm k)
  let U₁ : Matrix (Fin m) (Fin l) ℝ := D.U.submatrix id (Fin.castLE hlm)
  let V : Matrix (Fin l) (Fin l) ℝ := D.V
  have hU_orth : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hD.1
  have hV_orth : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin l) ℝ).mp hD.2.1
  have hV_orth' : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin l) ℝ).mp hD.2.1
  have hU₁_orth : U₁ᵀ * U₁ = 1 := by
    ext a b; have h := congrFun (congrFun hU_orth (Fin.castLE hlm a)) (Fin.castLE hlm b)
    simp only [U₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] at h ⊢
    simpa only [(Fin.castLE_injective hlm).eq_iff] using h
  have hP₂₁_eq : P₂₁ = U₁ * diagonal s * Vᵀ := hD.2.2.2.2.trans (fullSVD_eval_eq_mul_diagonal hlm D)
  have hs_nonneg : ∀ k : Fin l, 0 ≤ s k := fun k ↦ hD.2.2.1 _
  have hP₁₁_gram : P₁₁ᵀ * P₁₁ = V * diagonal (fun k ↦ 1 - s k ^ 2) * Vᵀ := by
    have hP₂₁_gram : P₂₁ᵀ * P₂₁ = V * diagonal (fun k ↦ s k ^ 2) * Vᵀ := by
      rw [hP₂₁_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose]
      calc V * (diagonal s * U₁ᵀ) * (U₁ * diagonal s * Vᵀ)
          = V * diagonal s * (U₁ᵀ * U₁) * diagonal s * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = V * (diagonal s * diagonal s) * Vᵀ := by
            rw [hU₁_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = V * diagonal (fun k ↦ s k ^ 2) * Vᵀ := by
            rw [diagonal_mul_diagonal]; congr 3; funext k; exact (sq (s k)).symm
    have h1 : (1 : Matrix (Fin l) (Fin l) ℝ) = V * diagonal (fun _ ↦ (1 : ℝ)) * Vᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hV_orth']
    rw [eq_sub_of_add_eq horth, h1, hP₂₁_gram, svd_mul_diagonal_sub]
  have hquad_col : ∀ k : Fin l, ‖toEuclideanLin P₁₁ (WithLp.toLp 2 (V.col k))‖ ^ 2 = 1 - s k ^ 2 :=
    quad_form_orthogonal_diagonal hV_orth hP₁₁_gram
  have hs_le_one : ∀ k : Fin l, s k ≤ 1 := fun k ↦ by
    have hsq_le : s k ^ 2 ≤ 1 := by
      linarith [sq_nonneg ‖toEuclideanLin P₁₁ (WithLp.toLp 2 (V.col k))‖, hquad_col k]
    nlinarith [hs_nonneg k]
  have hone_sub_sq_le : ∀ k : Fin l, 1 - s k ^ 2 ≤ ‖P₁₁‖ ^ 2 := fun k ↦ by
    let vk : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (V.col k)
    have hvk_norm : ‖vk‖ = 1 := (sq_eq_sq₀ (norm_nonneg vk) zero_le_one).mp <| by
      rw [EuclideanSpace.norm_sq_eq, one_pow]
      simpa [vk, Matrix.mul_apply, Matrix.transpose_apply, Real.norm_eq_abs, sq_abs, ← sq] using
        congrFun (congrFun hV_orth k) k
    have hle := norm_toEuclideanLin_le_l2_opNorm P₁₁ vk
    rw [hvk_norm, mul_one] at hle; rw [← hquad_col k]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  let Ubar : Matrix (Fin m) (Fin l) ℝ := U₁ * Vᵀ
  let α : Fin l → ℝ := fun k ↦ (1 + s k)⁻¹
  let C : Matrix (Fin m) (Fin l) ℝ := U₁ * diagonal α * Vᵀ * P₁₁ᵀ
  have hUbar_orth : Ubarᵀ * Ubar = 1 := by
    calc Ubarᵀ * Ubar = V * (U₁ᵀ * U₁) * Vᵀ := by
          simp [Ubar, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hU₁_orth, Matrix.mul_one, hV_orth']
  have hUbar_sub : Ubar - P₂₁ = U₁ * diagonal (fun k ↦ 1 - s k) * Vᵀ := by
    rw [show Ubar = U₁ * diagonal (fun _ ↦ (1 : ℝ)) * Vᵀ by rw [Matrix.diagonal_one,
      Matrix.mul_one], hP₂₁_eq, svd_mul_diagonal_sub]
  have hCP₁₁ : Ubar - P₂₁ = C * P₁₁ := by
    have hdiag_eq : diagonal α * diagonal (fun k ↦ 1 - s k ^ 2) = diagonal (fun k ↦ 1 - s k) := by
      rw [diagonal_mul_diagonal]; congr 1; funext k
      have h1s : 1 + s k ≠ 0 := by linarith [hs_nonneg k]
      simp only [α]; field_simp [h1s]; ring
    calc Ubar - P₂₁ = U₁ * (diagonal α * diagonal (fun k ↦ 1 - s k ^ 2)) * Vᵀ := by
          rw [hUbar_sub, hdiag_eq]
      _ = (U₁ * diagonal α * Vᵀ) * (V * diagonal (fun k ↦ 1 - s k ^ 2) * Vᵀ) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᵀ V, hV_orth, Matrix.one_mul]
      _ = C * P₁₁ := by rw [← hP₁₁_gram]; simp only [C, Matrix.mul_assoc]
  have hU₁_norm : ‖U₁‖ ≤ 1 := l2_opNorm_le_one_of_transpose_mul_self hU₁_orth
  have hVt_norm : ‖Vᵀ‖ ≤ 1 := by
    rw [l2_opNorm_transpose]; exact l2_opNorm_le_one_of_transpose_mul_self hV_orth
  have hUbar_sub_norm : ‖Ubar - P₂₁‖ ≤ ‖P₁₁‖ ^ 2 := by
    rw [hUbar_sub]; refine l2_opNorm_mul_diagonal_mul_le (sq_nonneg _) hU₁_norm hVt_norm fun k ↦ ?_
    rw [abs_of_nonneg (by linarith [hs_le_one k])]
    exact (by nlinarith [hs_nonneg k, hs_le_one k] : 1 - s k ≤ 1 - s k ^ 2).trans (hone_sub_sq_le k)
  have hC_norm : ‖C‖ ≤ 1 := by
    have hCCt : C * Cᵀ = U₁ * diagonal (fun k ↦ (1 - s k) / (1 + s k)) * U₁ᵀ := by
      have hdiag2 : diagonal α * diagonal (fun k ↦ 1 - s k ^ 2) * diagonal α =
          diagonal (fun k ↦ (1 - s k) / (1 + s k)) := by
        rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext k
        have h1s : 1 + s k ≠ 0 := by linarith [hs_nonneg k]
        simp only [α]; field_simp [h1s]; ring
      have h1 : C * Cᵀ = U₁ * diagonal α * Vᵀ * (P₁₁ᵀ * P₁₁) * V * diagonal α * U₁ᵀ := by
        simp [C, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      rw [h1, hP₁₁_gram]
      calc U₁ * diagonal α * Vᵀ * (V * diagonal (fun k ↦ 1 - s k ^ 2) * Vᵀ) * V *
              diagonal α * U₁ᵀ
          = U₁ * diagonal α * (Vᵀ * V) * diagonal (fun k ↦ 1 - s k ^ 2) * (Vᵀ * V) *
              diagonal α * U₁ᵀ := by simp only [Matrix.mul_assoc]
        _ = U₁ * (diagonal α * diagonal (fun k ↦ 1 - s k ^ 2) * diagonal α) * U₁ᵀ := by
            rw [hV_orth, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U₁ * diagonal (fun k ↦ (1 - s k) / (1 + s k)) * U₁ᵀ := by rw [hdiag2]
    have hcs : ‖C * Cᵀ‖ = ‖C‖ * ‖C‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
        l2_opNorm_transpose] using Matrix.l2_opNorm_conjTranspose_mul_self Cᵀ
    have hCt_norm : ‖C‖ * ‖C‖ ≤ 1 := by
      rw [← hcs, hCCt]
      refine l2_opNorm_mul_diagonal_mul_le zero_le_one hU₁_norm
        (by rw [l2_opNorm_transpose]; exact hU₁_norm) fun k ↦ ?_
      have h1s : 0 < 1 + s k := by linarith [hs_nonneg k]
      rw [abs_of_nonneg (div_nonneg (by linarith [hs_le_one k]) h1s.le), div_le_one h1s]
      linarith [hs_nonneg k]
    nlinarith [norm_nonneg C]
  let M : Matrix (Fin m) (Fin l ⊕ Fin m) ℝ :=
    of fun i j ↦ Sum.elim (C i) ((1 : Matrix (Fin m) (Fin m) ℝ) i) j
  have hM_norm : ‖M‖ ≤ Real.sqrt 2 := l2_opNorm_horz_one_le_sqrt_two hC_norm
  refine ⟨Ubar, C, hUbar_orth, hCP₁₁, hUbar_sub_norm, hM_norm, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂
    have hMx : toEuclideanLin M (WithLp.toLp 2 (Sum.elim x₁ x₂)) =
        WithLp.toLp 2 (C *ᵥ x₁ + x₂) := by
      ext i; simp only [M, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply]; congr 1
      rw [Finset.sum_eq_single i (fun _ _ hki ↦ by simp [one_apply_ne hki.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
    rw [← hMx]; exact (norm_toEuclideanLin_le_l2_opNorm M _).trans
      (mul_le_mul_of_nonneg_right hM_norm (norm_nonneg _))
  · intro p X₁ X₂
    let X : Matrix (Fin l ⊕ Fin m) (Fin p) ℝ :=
      of fun a j ↦ Sum.elim (fun i ↦ X₁ i j) (fun i ↦ X₂ i j) a
    have hMX : M * X = C * X₁ + X₂ := by
      ext i j; simp only [M, X, Matrix.mul_apply, of_apply, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr]; congr 1
      rw [Finset.sum_eq_single i (fun _ _ hki ↦ by simp [one_apply_ne hki.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
    rw [← hMX]
    exact (Matrix.l2_opNorm_mul M X).trans (mul_le_mul_of_nonneg_right hM_norm (norm_nonneg X))
  · intro U hP₂₁
    rw [show Ubar - U = (Ubar - P₂₁) - U * P₁₁ by rw [hP₂₁, Matrix.mul_sub, Matrix.mul_one]; abel]
    exact (norm_sub_le _ _).trans (add_le_add hUbar_sub_norm (Matrix.l2_opNorm_mul U P₁₁))
  · intro v hv
    have hsub : (Ubar - P₂₁) *ᵥ v = 0 := by
      rw [hCP₁₁, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    rw [sub_mulVec] at hsub; exact sub_eq_zero.mp hsub

/-- **Nearest square orthogonal matrix controlled by `orthogonalityLevel`**: if `V` has unit
columns and `ν = orthogonalityLevel V < 1 / 2`, then there exists orthogonal `Vbar` with
`‖Vbar - V‖ ≤ 1 - √(1 - 2 * ν) ≤ ν + 2 * ν ^ 2`. -/
theorem exists_orthogonal_sub_le_of_orthogonalityLevel_lt_half {n : ℕ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hunit : ∀ j : Fin n, V.col j ⬝ᵥ V.col j = 1)
    (hν : orthogonalityLevel V < 1 / 2) :
    ∃ Vbar : Matrix (Fin n) (Fin n) ℝ,
      Vbarᵀ * Vbar = 1 ∧ Vbar * Vbarᵀ = 1 ∧
      ‖Vbar - V‖ ≤ 1 - Real.sqrt (1 - 2 * orthogonalityLevel V) ∧
      1 - Real.sqrt (1 - 2 * orthogonalityLevel V) ≤
        orthogonalityLevel V + 2 * orthogonalityLevel V ^ 2 := by
  set ν := orthogonalityLevel V; have hν_nonneg : 0 ≤ ν := orthogonalityLevel_nonneg V
  obtain ⟨D, hD⟩ := exists_fullSVD V
  let s : Fin n → ℝ := fun k ↦ D.s (Fin.cast (min_self n).symm k)
  let Vbar : Matrix (Fin n) (Fin n) ℝ := D.U * D.Vᵀ
  have hU_orth : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.1
  have hU_orth' : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hD.1
  have hV_orth : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1
  have hV_orth' : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hD.2.1
  have hVbar_orth : Vbarᵀ * Vbar = 1 := by
    calc Vbarᵀ * Vbar = D.V * (D.Uᵀ * D.U) * D.Vᵀ := by
          simp [Vbar, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hU_orth, Matrix.mul_one, hV_orth']
  have hVbar_orth' : Vbar * Vbarᵀ = 1 := by
    calc Vbar * Vbarᵀ = D.U * (D.Vᵀ * D.V) * D.Uᵀ := by
          simp [Vbar, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hV_orth, Matrix.mul_one, hU_orth']
  have hV_eq : V = D.U * diagonal s * D.Vᵀ := by
    have h := hD.2.2.2.2.trans (fullSVD_eval_eq_mul_diagonal (le_refl n) D)
    rw [show D.U.submatrix id (Fin.castLE (le_refl n)) = D.U by ext i j; rfl] at h; exact h
  have hdiff : Vbar - V = D.U * diagonal (fun k ↦ 1 - s k) * D.Vᵀ := by
    rw [show Vbar = D.U * diagonal (fun _ ↦ (1 : ℝ)) * D.Vᵀ by rw [Matrix.diagonal_one,
      Matrix.mul_one], hV_eq, svd_mul_diagonal_sub]
  have hs_bounds : ∀ k : Fin n,
      Real.sqrt (1 - 2 * ν) ≤ s k ∧ s k ≤ Real.sqrt (1 + 2 * ν) := fun k ↦ by
    have hsk : s k = (toEuclideanLin V).singularValues k := by
      simpa only [s, Fin.val_cast] using hD.singularValues_eq (Fin.cast (min_self n).symm k)
    refine ⟨by rw [hsk]; exact sqrt_one_sub_two_mul_orthogonalityLevel_le_singularValues hunit hν k,
      ?_⟩
    have h0 : 0 < min n n := by rw [min_self]; exact Nat.zero_lt_of_lt k.2
    have hnorm : D.s ⟨0, h0⟩ = ‖V‖ := by
      have hthin := hD.toOrderedThinSVD.singularValues_zero_eq_l2_opNorm h0
      rw [FullSVD.toThin_s] at hthin; rw [hthin, Matrix.l2_opNorm_def]; rfl
    exact (hD.2.2.2.1 (Nat.zero_le _)).trans
      (hnorm.le.trans (l2_opNorm_le_sqrt_one_add_two_mul_orthogonalityLevel hunit))
  have hsqrt_le : Real.sqrt (1 - 2 * ν) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
  have hgap : Real.sqrt (1 + 2 * ν) - 1 ≤ 1 - Real.sqrt (1 - 2 * ν) := by
    have hsum : Real.sqrt (1 + 2 * ν) + Real.sqrt (1 - 2 * ν) ≤ 2 := by
      refine (sq_le_sq₀ (by positivity) (by norm_num)).mp ?_
      have h1 : 0 ≤ 1 + 2 * ν := by linarith
      have h2 : 0 ≤ 1 - 2 * ν := by linarith
      have hprod : Real.sqrt (1 + 2 * ν) * Real.sqrt (1 - 2 * ν) ≤ 1 := by
        rw [← Real.sqrt_mul h1]; exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith⟩
      nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2]
    linarith
  have hnorm_bound : ‖Vbar - V‖ ≤ 1 - Real.sqrt (1 - 2 * ν) := by
    rw [hdiff]
    refine l2_opNorm_mul_diagonal_mul_le (by linarith)
      (l2_opNorm_le_one_of_transpose_mul_self hU_orth)
      (by rw [l2_opNorm_transpose]; exact l2_opNorm_le_one_of_transpose_mul_self hV_orth) fun k ↦ ?_
    rw [abs_le]; have ⟨hlo, hhi⟩ := hs_bounds k; constructor <;> linarith
  have hquad : 1 - Real.sqrt (1 - 2 * ν) ≤ ν + 2 * ν ^ 2 := by
    by_cases hsign : 1 - ν - 2 * ν ^ 2 ≤ 0
    · linarith [Real.sqrt_nonneg (1 - 2 * ν)]
    · have hsq : (1 - ν - 2 * ν ^ 2) ^ 2 ≤ 1 - 2 * ν := by
        have hfac : (1 - 2 * ν) - (1 - ν - 2 * ν ^ 2) ^ 2 = ν ^ 2 * (3 - 4 * ν - 4 * ν ^ 2) := by
          ring
        nlinarith [mul_nonneg (sq_nonneg ν) (show 0 ≤ 3 - 4 * ν - 4 * ν ^ 2 by nlinarith)]
      linarith [Real.le_sqrt_of_sq_le hsq]
  exact ⟨Vbar, hVbar_orth, hVbar_orth', hnorm_bound, hquad⟩

end PolarPerturbation

/-! ### 5. Concrete `Fin 2` Witnesses -/

section Witnesses

/-- Explicit `2 × 2` real matrix with unit columns `(1, 0)` and `(1 / 4, √15 / 4)`, witnessing
non-orthonormal unit columns with `orthogonalityLevel = 1 / 4 ∈ (0, 1 / 2)`. -/
noncomputable def augHouseholderWitnessFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  of fun i j ↦ match i, j with
    | 0, 0 => 1 | 1, 0 => 0 | 0, 1 => (1 : ℝ) / 4 | 1, 1 => Real.sqrt 15 / 4

/-- Definitional formula for `Matrix.augHouseholderWitnessFinTwo`. -/
theorem augHouseholderWitnessFinTwo_def :
    augHouseholderWitnessFinTwo = of (fun (i j : Fin 2) ↦ match i, j with
      | 0, 0 => 1 | 1, 0 => 0 | 0, 1 => (1 : ℝ) / 4 | 1, 1 => Real.sqrt 15 / 4) := rfl

/-- Concrete `Fin 2` witness satisfying unit columns, `0 < orthogonalityLevel Q < 1 / 2`,
the Björck–Paige WY block identity, and `0 < ‖paigeOrthMatrix Q‖ ≤ 2 * orthogonalityLevel Q`. -/
theorem exists_augHouseholder_witness_fin_two :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ j : Fin 2, Q.col j ⬝ᵥ Q.col j = 1) ∧ 0 < orthogonalityLevel Q ∧
      orthogonalityLevel Q < 1 / 2 ∧
      augHouseholderProd Q 2 le_rfl = fromBlocks (paigeOrthMatrix Q)
        ((1 - paigeOrthMatrix Q) * Qᵀ) (Q * (1 - paigeOrthMatrix Q))
        (1 - Q * (1 - paigeOrthMatrix Q) * Qᵀ) ∧
      0 < ‖paigeOrthMatrix Q‖ ∧ ‖paigeOrthMatrix Q‖ ≤ 2 * orthogonalityLevel Q := by
  let Q := augHouseholderWitnessFinTwo
  have hunit : ∀ j : Fin 2, Q.col j ⬝ᵥ Q.col j = 1 := fun j ↦ by
    fin_cases j
    · simp [Q, augHouseholderWitnessFinTwo, dotProduct, Fin.sum_univ_two]
    · simp only [Q, augHouseholderWitnessFinTwo, dotProduct, Fin.sum_univ_two, Matrix.col_apply,
        of_apply]
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
  have h01 : Q.col 0 ⬝ᵥ Q.col 1 = 1 / 4 := by
    simp [Q, augHouseholderWitnessFinTwo, dotProduct, Fin.sum_univ_two]
  have hS_norm : orthogonalityLevel Q = 1 / 4 := by
    refine le_antisymm ?_ (by
      have h := abs_dotProduct_col_le_orthogonalityLevel Q (show (0 : Fin 2) < 1 by decide)
      rw [h01] at h; norm_num at h; exact h)
    rw [orthogonalityLevel_def]; refine l2_opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hact : ∀ i : Fin 2, (toEuclideanLin (strictUpperPart (Qᵀ * Q)) x) i =
        if i = 0 then (1 / 4 : ℝ) * x 1 else 0 := fun i ↦ by
      fin_cases i
      · simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, strictUpperPart_apply, Fin.isValue, Fin.val_zero, lt_self_iff_false,
          ↓reduceIte, zero_mul, Fin.val_one, zero_lt_one, zero_add]
        exact congrArg (· * x 1) h01
      · simp [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, strictUpperPart_apply]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two, hact 0, hact 1]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, norm_mul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [sq_nonneg (x 0), show |(1 : ℝ) / 4| ^ 2 = (1 / 4) ^ 2 by norm_num]
  have hpaige_pos : 0 < ‖paigeOrthMatrix Q‖ := by
    have hlow := div_orthogonalityLevel_le_l2_opNorm_paigeOrthMatrix Q
    rw [hS_norm] at hlow; linarith
  exact ⟨Q, hunit, by rw [hS_norm]; norm_num, by rw [hS_norm]; norm_num,
    augHouseholderProd_eq_fromBlocks Q, hpaige_pos,
    l2_opNorm_paigeOrthMatrix_le_two_mul_orthogonalityLevel hunit⟩

end Witnesses

end Matrix

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Standard Maximal Parabolic, Levi, and Unipotent Radical Subgroups

Group-theoretic and matrix-block foundations for standard maximal parabolic subgroups of
$\mathrm{GL}_n(R)$ over an arbitrary commutative ring $R$ (Godement-Jacquet 1972, Lemma 12.5;
Bump 1997, Section 3.3). Partitioning $\{0, \dots, n - 1\}$ into the upper index block
$\{i < r\}$ and lower index block $\{r \le i\}$, we construct:

1. The upper-right nilpotent block embedding `upperRightEmbed` $N_{n, r}(B)$, its square-zero
   identity $N_{n, r}(B_1) N_{n, r}(B_2) = 0$, the upper-unitriangular matrix
   `maximalUnipotentMatrix` $U_{n, r}(B) = I_n + N_{n, r}(B)$ with determinant $1$ and additive
   homomorphism law $U_{n, r}(B_1 + B_2) = U_{n, r}(B_1) U_{n, r}(B_2)$, and its explicit unit
   lift `maximalUnipotentUnit` in $\mathrm{GL}_n(R)$.
2. The coordinate direct summand `standardSubmodule` $R^r \oplus 0 \subseteq R^n$, the standard
   maximal parabolic subgroup `maximalParabolicSubgroup` $P_{r, n-r}(R)$ characterized both by
   vanishing lower-left $(n - r) \times r$ block and by stabilization of `standardSubmodule`, the
   block-diagonal Levi subgroup `maximalLeviSubgroup` $M_{r, n-r}(R)$, and the unipotent radical
   `maximalUnipotentSubgroup` $U_{r, n-r}(R)$.
3. The multiplicative group isomorphism `maximalUnipotentMulEquiv` identifying $U_{r, n-r}(R)$
   with `Multiplicative (Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R)`, the bundled
   Levi retraction `maximalLeviProj`, normality of `maximalUnipotentInParabolic` inside
   $P_{r, n-r}(R)$, trivial intersection $M_{r, n-r}(R) \cap U_{r, n-r}(R) = \{1\}$, the exact
   semidirect product factorizations $P_{r, n-r}(R) = M_{r, n-r}(R) U_{r, n-r}(R) =
   U_{r, n-r}(R) M_{r, n-r}(R)$, and the sharp rank-range criterion $0 < r < n$ for non-triviality
   of $U_{r, n-r}(R)$.

## Main declarations

- `GodementJacquet.ParabolicRank.upperRightEmbed`,
  `GodementJacquet.ParabolicRank.upperRightEmbed_mul_upperRightEmbed`,
  `GodementJacquet.ParabolicRank.maximalUnipotentMatrix`,
  `GodementJacquet.ParabolicRank.maximalUnipotentMatrix_zero`,
  `GodementJacquet.ParabolicRank.maximalUnipotentMatrix_add_eq_mul`,
  `GodementJacquet.ParabolicRank.det_maximalUnipotentMatrix_eq_one`,
  `GodementJacquet.ParabolicRank.maximalUnipotentUnit`
- `GodementJacquet.ParabolicRank.standardSubmodule`,
  `GodementJacquet.ParabolicRank.maximalParabolicSubgroup`,
  `GodementJacquet.ParabolicRank.mem_maximalParabolicSubgroup_iff_mapsTo_standardSubmodule`,
  `GodementJacquet.ParabolicRank.maximalLeviSubgroup`,
  `GodementJacquet.ParabolicRank.maximalUnipotentSubgroup`,
  `GodementJacquet.ParabolicRank.maximalUnipotentSubgroup_le_maximalParabolicSubgroup`,
  `GodementJacquet.ParabolicRank.maximalUnipotentMulEquiv`
- `GodementJacquet.ParabolicRank.maximalLeviProj`,
  `GodementJacquet.ParabolicRank.maximalUnipotentInParabolic`,
  `GodementJacquet.ParabolicRank.normal_maximalUnipotentInParabolic`,
  `GodementJacquet.ParabolicRank.conj_mem_maximalUnipotentSubgroup`,
  `GodementJacquet.ParabolicRank.maximalLeviSubgroup_inf_maximalUnipotentSubgroup_eq_bot`,
  `GodementJacquet.ParabolicRank.levi_mul_unipotent_set_eq_parabolic`,
  `GodementJacquet.ParabolicRank.unipotent_mul_levi_set_eq_parabolic`,
  `GodementJacquet.ParabolicRank.maximalLeviSubgroup_sup_maximalUnipotentSubgroup`
- `GodementJacquet.ParabolicRank.subsingleton_maximalUnipotentSubgroup_zero`,
  `GodementJacquet.ParabolicRank.subsingleton_maximalUnipotentSubgroup_self`,
  `GodementJacquet.ParabolicRank.nontrivial_maximalUnipotentSubgroup_of_pos_of_lt`,
  `GodementJacquet.ParabolicRank.nontrivial_maximalUnipotentSubgroup_iff`
-/

public section

namespace PaperLib.GodementJacquet.ParabolicRank

open Finset Matrix
open scoped Pointwise

/-! ### Upper-right nilpotent embeddings and maximal unipotent matrices -/

section UnipotentMatrices

variable {R : Type*} [CommRing R]

/-- Embed an upper-right $r \times (n - r)$ block `B` into `Matrix (Fin n) (Fin n) R` on rows
`i.1 < r` and columns `r ≤ j.1`, with zeros elsewhere. -/
@[expose]
def upperRightEmbed (n r : ℕ)
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if hi : i.1 < r then
      if hj : r ≤ j.1 then B ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else 0

/-- Definitional unfolding of `upperRightEmbed`. -/
lemma upperRightEmbed_def (n r : ℕ)
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    upperRightEmbed n r B =
      Matrix.of fun i j ↦
        if hi : i.1 < r then
          if hj : r ≤ j.1 then B ⟨i, hi⟩ ⟨j, hj⟩ else 0
        else 0 :=
  rfl

/-- Entrywise evaluation of `upperRightEmbed`. -/
@[simp, grind =]
lemma upperRightEmbed_apply (n r : ℕ)
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) (i j : Fin n) :
    upperRightEmbed n r B i j =
      if hi : i.1 < r then
        if hj : r ≤ j.1 then B ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else 0 :=
  rfl

/-- Embedding the zero block yields the zero $n \times n$ matrix. -/
@[simp, grind =]
lemma upperRightEmbed_zero (n r : ℕ) :
    upperRightEmbed n r (0 : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) = 0 := by
  ext i j
  simp [upperRightEmbed_apply]

/-- `upperRightEmbed` preserves matrix addition. -/
@[simp, grind =]
lemma upperRightEmbed_add (n r : ℕ)
    (B₁ B₂ : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    upperRightEmbed n r (B₁ + B₂) = upperRightEmbed n r B₁ + upperRightEmbed n r B₂ := by
  ext i j
  by_cases hi : i.1 < r
  · by_cases hj : r ≤ j.1
    · simp [upperRightEmbed_apply, hi, hj]
    · simp [upperRightEmbed_apply, hi, hj]
  · simp [upperRightEmbed_apply, hi]

/-- `upperRightEmbed` commutes with matrix negation. -/
@[simp, grind =]
lemma upperRightEmbed_neg (n r : ℕ)
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    upperRightEmbed n r (-B) = -upperRightEmbed n r B := by
  ext i j
  by_cases hi : i.1 < r
  · by_cases hj : r ≤ j.1
    · simp [upperRightEmbed_apply, hi, hj]
    · simp [upperRightEmbed_apply, hi, hj]
  · simp [upperRightEmbed_apply, hi]

/-- `upperRightEmbed` is injective on $r \times (n - r)$ blocks. -/
theorem upperRightEmbed_injective (n r : ℕ) :
    Function.Injective
      (upperRightEmbed n r :
        Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R → Matrix (Fin n) (Fin n) R) := by
  intro B₁ B₂ hEq
  ext i j
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M i.1 j.1) hEq
  simpa [upperRightEmbed_apply, i.2, j.2] using hij

/-- An embedded upper-right block vanishes iff the block itself vanishes. -/
@[simp, grind =]
lemma upperRightEmbed_eq_zero_iff (n r : ℕ)
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    upperRightEmbed n r B = 0 ↔ B = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · apply upperRightEmbed_injective n r
    rw [h, upperRightEmbed_zero]
  · rw [h, upperRightEmbed_zero]

/-- Any product of two upper-right block matrices vanishes ($N(B_1) N(B_2) = 0$). -/
@[simp, grind =]
theorem upperRightEmbed_mul_upperRightEmbed (n r : ℕ)
    (B₁ B₂ : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    upperRightEmbed n r B₁ * upperRightEmbed n r B₂ = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k.1 < r
  · have hnot : ¬ r ≤ k.1 := not_le.mpr hk
    simp [upperRightEmbed_apply, hnot]
  · simp [upperRightEmbed_apply, hk]

/-- Every upper-right block matrix is upper triangular. -/
theorem isUpperTriangular_upperRightEmbed (n r : ℕ)
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    (upperRightEmbed n r B).IsUpperTriangular := by
  intro i j hij
  rw [upperRightEmbed_apply]
  by_cases hi : i.1 < r
  · have hj : ¬ r ≤ j.1 := by
      change j < i at hij
      omega
    simp [hi, hj]
  · simp [hi]

/-- Every diagonal entry of `upperRightEmbed n r B` vanishes. -/
@[grind =]
lemma upperRightEmbed_diag_apply (n r : ℕ)
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) (i : Fin n) :
    upperRightEmbed n r B i i = 0 := by
  rw [upperRightEmbed_apply]
  by_cases hi : i.1 < r
  · have hnot : ¬ r ≤ i.1 := not_le.mpr hi
    simp [hi, hnot]
  · simp [hi]

/-- Standard upper-right unipotent matrix $U(B) = I_n + N(B)$ associated to an
$r \times (n - r)$ block `B`. -/
@[expose]
def maximalUnipotentMatrix (n r : ℕ)
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    Matrix (Fin n) (Fin n) R :=
  1 + upperRightEmbed n r B

/-- Definitional unfolding of `maximalUnipotentMatrix`. -/
lemma maximalUnipotentMatrix_def (n r : ℕ)
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    maximalUnipotentMatrix n r B = 1 + upperRightEmbed n r B :=
  rfl

/-- Entrywise evaluation of `maximalUnipotentMatrix`. -/
@[simp, grind =]
lemma maximalUnipotentMatrix_apply (n r : ℕ)
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) (i j : Fin n) :
    maximalUnipotentMatrix n r B i j =
      (1 : Matrix (Fin n) (Fin n) R) i j + upperRightEmbed n r B i j :=
  rfl

/-- At the zero block, `maximalUnipotentMatrix` equals the identity matrix $I_n$. -/
@[simp, grind =]
theorem maximalUnipotentMatrix_zero (n r : ℕ) :
    maximalUnipotentMatrix n r
      (0 : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) = 1 := by
  rw [maximalUnipotentMatrix_def, upperRightEmbed_zero, add_zero]

/-- Block addition converts into matrix multiplication:
$U(B_1 + B_2) = U(B_1) U(B_2)$ via $N(B_1) N(B_2) = 0$. -/
theorem maximalUnipotentMatrix_add_eq_mul (n r : ℕ)
    (B₁ B₂ : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    maximalUnipotentMatrix n r (B₁ + B₂) =
      maximalUnipotentMatrix n r B₁ * maximalUnipotentMatrix n r B₂ := by
  rw [maximalUnipotentMatrix_def, maximalUnipotentMatrix_def, maximalUnipotentMatrix_def]
  rw [upperRightEmbed_add, mul_add, mul_one, add_mul, one_mul]
  rw [upperRightEmbed_mul_upperRightEmbed, add_zero, add_assoc]

/-- Right inverse identity $U(B) U(-B) = I_n$. -/
@[simp, grind =]
theorem maximalUnipotentMatrix_mul_neg (n r : ℕ)
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    maximalUnipotentMatrix n r B * maximalUnipotentMatrix n r (-B) = 1 := by
  rw [← maximalUnipotentMatrix_add_eq_mul, add_neg_cancel, maximalUnipotentMatrix_zero]

/-- Left inverse identity $U(-B) U(B) = I_n$. -/
@[simp, grind =]
theorem maximalUnipotentMatrix_neg_mul (n r : ℕ)
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    maximalUnipotentMatrix n r (-B) * maximalUnipotentMatrix n r B = 1 := by
  rw [← maximalUnipotentMatrix_add_eq_mul, neg_add_cancel, maximalUnipotentMatrix_zero]

/-- `maximalUnipotentMatrix` is injective on $r \times (n - r)$ blocks. -/
theorem maximalUnipotentMatrix_injective (n r : ℕ) :
    Function.Injective
      (maximalUnipotentMatrix n r :
        Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R → Matrix (Fin n) (Fin n) R) := by
  intro B₁ B₂ hEq
  rw [maximalUnipotentMatrix_def, maximalUnipotentMatrix_def, add_right_inj] at hEq
  exact upperRightEmbed_injective n r hEq

/-- Every matrix `maximalUnipotentMatrix n r B` is upper triangular. -/
theorem isUpperTriangular_maximalUnipotentMatrix (n r : ℕ)
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    (maximalUnipotentMatrix n r B).IsUpperTriangular := by
  exact Matrix.blockTriangular_one.add (isUpperTriangular_upperRightEmbed n r B)

/-- Every diagonal entry of `maximalUnipotentMatrix n r B` equals $1$. -/
@[grind =]
lemma maximalUnipotentMatrix_diag_apply (n r : ℕ)
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) (i : Fin n) :
    maximalUnipotentMatrix n r B i i = 1 := by
  rw [maximalUnipotentMatrix_apply, Matrix.one_apply_eq, upperRightEmbed_diag_apply, add_zero]

/-- Every matrix `maximalUnipotentMatrix n r B` is upper unitriangular and hence has
determinant $1$. -/
@[simp, grind =]
theorem det_maximalUnipotentMatrix_eq_one (n r : ℕ)
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    (maximalUnipotentMatrix n r B).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_maximalUnipotentMatrix n r B)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  exact maximalUnipotentMatrix_diag_apply n r B i

/-- Lift of `maximalUnipotentMatrix n r B` to an explicit invertible element of
$\mathrm{GL}_n(R)$ with inverse `maximalUnipotentMatrix n r (-B)`. -/
@[expose]
def maximalUnipotentUnit (n r : ℕ)
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    Matrix.GeneralLinearGroup (Fin n) R where
  val := maximalUnipotentMatrix n r B
  inv := maximalUnipotentMatrix n r (-B)
  val_inv := maximalUnipotentMatrix_mul_neg n r B
  inv_val := maximalUnipotentMatrix_neg_mul n r B

/-- Underlying matrix of `maximalUnipotentUnit`. -/
@[simp, grind =]
lemma val_maximalUnipotentUnit (n r : ℕ)
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    ((maximalUnipotentUnit n r B : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) = maximalUnipotentMatrix n r B :=
  rfl

/-- Underlying matrix of the inverse `(maximalUnipotentUnit n r B)⁻¹`. -/
@[simp, grind =]
lemma val_inv_maximalUnipotentUnit (n r : ℕ)
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    (((maximalUnipotentUnit n r B)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) = maximalUnipotentMatrix n r (-B) :=
  rfl

/-- The zero block maps to the identity element of $\mathrm{GL}_n(R)$. -/
@[simp, grind =]
theorem maximalUnipotentUnit_zero (n r : ℕ) :
    maximalUnipotentUnit n r
      (0 : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) = 1 := by
  ext i j
  simp [val_maximalUnipotentUnit]

/-- Addition of upper-right blocks corresponds to group multiplication in $\mathrm{GL}_n(R)$. -/
theorem maximalUnipotentUnit_add (n r : ℕ)
    (B₁ B₂ : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    maximalUnipotentUnit n r (B₁ + B₂) =
      maximalUnipotentUnit n r B₁ * maximalUnipotentUnit n r B₂ := by
  apply Units.ext
  exact maximalUnipotentMatrix_add_eq_mul n r B₁ B₂

/-- Negation of upper-right blocks corresponds to group inversion in $\mathrm{GL}_n(R)$. -/
@[simp, grind =]
theorem maximalUnipotentUnit_neg (n r : ℕ)
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    maximalUnipotentUnit n r (-B) = (maximalUnipotentUnit n r B)⁻¹ := by
  apply Units.ext
  rfl

/-- `maximalUnipotentUnit` is injective into $\mathrm{GL}_n(R)$. -/
theorem maximalUnipotentUnit_injective (n r : ℕ) :
    Function.Injective
      (maximalUnipotentUnit n r :
        Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R →
          Matrix.GeneralLinearGroup (Fin n) R) := by
  intro B₁ B₂ hEq
  apply maximalUnipotentMatrix_injective n r
  exact congrArg Units.val hEq

/-- Every `maximalUnipotentUnit` lies in the kernel of `Matrix.GeneralLinearGroup.det`. -/
@[simp, grind =]
theorem det_maximalUnipotentUnit (n r : ℕ)
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    Matrix.GeneralLinearGroup.det (maximalUnipotentUnit n r B) = 1 := by
  ext
  exact det_maximalUnipotentMatrix_eq_one n r B

end UnipotentMatrices

/-! ### Standard maximal parabolic, Levi, and unipotent subgroups over a commutative ring -/

section ParabolicLeviStructure

/-- Lower-left block vanishing is preserved under matrix multiplication. -/
private lemma lowerLeft_mul_eq_zero {n r : ℕ} {R : Type*} [CommRing R]
    {M₁ M₂ : Matrix (Fin n) (Fin n) R}
    (h₁ : ∀ i j : Fin n, r ≤ i.1 → j.1 < r → M₁ i j = 0)
    (h₂ : ∀ i j : Fin n, r ≤ i.1 → j.1 < r → M₂ i j = 0)
    (i j : Fin n) (hi : r ≤ i.1) (hj : j.1 < r) :
    (M₁ * M₂) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k.1 < r
  · rw [h₁ i k hi hk, zero_mul]
  · rw [h₂ k j (not_lt.mp hk) hj, mul_zero]

/-- Lower-left block vanishing is preserved under inversion in $\mathrm{GL}_n(R)$ over any
commutative ring $R$. -/
private lemma lowerLeft_inv_eq_zero {n r : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R)
    (hg : ∀ i j : Fin n, r ≤ i.1 → j.1 < r → (g : Matrix (Fin n) (Fin n) R) i j = 0) :
    ∀ i j : Fin n, r ≤ i.1 → j.1 < r →
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) i j = 0 := by
  let b : Fin n → Bool := fun k ↦ if r ≤ k.1 then true else false
  have hBT : (g : Matrix (Fin n) (Fin n) R).BlockTriangular b := by
    intro i j hij
    have hPair : ¬ r ≤ j.1 ∧ r ≤ i.1 := by
      simpa [b, Bool.lt_iff] using hij
    exact hg i j hPair.2 (not_le.mp hPair.1)
  let _ : Invertible (g : Matrix (Fin n) (Fin n) R) := g.invertible
  have hInvBT : (g : Matrix (Fin n) (Fin n) R)⁻¹.BlockTriangular b :=
    Matrix.blockTriangular_inv_of_blockTriangular hBT
  intro i j hi hj
  rw [Matrix.GeneralLinearGroup.coe_inv]
  apply hInvBT
  simp [b, hi, not_le.mpr hj]

/-- Upper-right block vanishing is preserved under inversion in $\mathrm{GL}_n(R)$ over any
commutative ring $R$. -/
private lemma upperRight_inv_eq_zero {n r : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R)
    (hg : ∀ i j : Fin n, i.1 < r → r ≤ j.1 → (g : Matrix (Fin n) (Fin n) R) i j = 0) :
    ∀ i j : Fin n, i.1 < r → r ≤ j.1 →
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) i j = 0 := by
  let b : Fin n → Bool := fun k ↦ if k.1 < r then true else false
  have hBT : (g : Matrix (Fin n) (Fin n) R).BlockTriangular b := by
    intro i j hij
    have hPair : ¬ j.1 < r ∧ i.1 < r := by
      simpa [b, Bool.lt_iff] using hij
    exact hg i j hPair.2 (not_lt.mp hPair.1)
  let _ : Invertible (g : Matrix (Fin n) (Fin n) R) := g.invertible
  have hInvBT : (g : Matrix (Fin n) (Fin n) R)⁻¹.BlockTriangular b :=
    Matrix.blockTriangular_inv_of_blockTriangular hBT
  intro i j hi hj
  rw [Matrix.GeneralLinearGroup.coe_inv]
  apply hInvBT
  simp [b, hi, not_lt.mpr hj]

/-- Standard coordinate direct summand $R^r \oplus 0 \subseteq R^n$ of vectors supported on
coordinates `i.1 < r`. -/
@[expose]
def standardSubmodule (n r : ℕ) (R : Type*) [CommRing R] : Submodule R (Fin n → R) where
  carrier := {v | ∀ i : Fin n, r ≤ i.1 → v i = 0}
  add_mem' {u v} hu hv i hi := by
    rw [Pi.add_apply, hu i hi, hv i hi, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c {v} hv i hi := by
    rw [Pi.smul_apply, hv i hi, smul_zero]

/-- Membership characterization for `standardSubmodule`. -/
@[grind =]
lemma mem_standardSubmodule_iff {n r : ℕ} {R : Type*} [CommRing R] {v : Fin n → R} :
    v ∈ standardSubmodule n r R ↔ ∀ i : Fin n, r ≤ i.1 → v i = 0 :=
  Iff.rfl

/-- `standardSubmodule n r R` coincides with the $R$-linear span of the first $\min(r, n)$
standard basis vectors $\{e_i \mid i.1 < r\}$. -/
theorem standardSubmodule_eq_span_single (n r : ℕ) (R : Type*) [CommRing R] :
    standardSubmodule n r R =
      Submodule.span R {Pi.single i (1 : R) | (i : Fin n) (_ : i.1 < r)} := by
  apply le_antisymm
  · intro v hv
    have hv_sum : v = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < r),
        v i • Pi.single i (1 : R) := by
      ext j
      rw [Finset.sum_apply]
      by_cases hj : j.1 < r
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [hij.symm]
        · intro hjmem
          exact False.elim (hjmem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
      · rw [hv j (not_lt.mp hj), eq_comm]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hij : j ≠ i := by
          intro hEq
          exact hj (hEq ▸ (Finset.mem_filter.mp hi).2)
        simp [hij]
    rw [hv_sum]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    refine Submodule.smul_mem _ (v i) ?_
    exact Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩ j hj
    have hij : j ≠ i := by
      intro hEq
      have _ : j.1 = i.1 := congrArg Fin.val hEq
      omega
    simp [hij]

/-- Standard maximal parabolic subgroup $P_{r, n-r}(R) \le \mathrm{GL}_n(R)$ of block
upper-triangular invertible matrices with vanishing lower-left $(n - r) \times r$ block
(`r ≤ i.1` and `j.1 < r`). -/
@[expose]
def maximalParabolicSubgroup (n r : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) where
  carrier := {g : Matrix.GeneralLinearGroup (Fin n) R |
    ∀ i j : Fin n, r ≤ i.1 → j.1 < r → (g : Matrix (Fin n) (Fin n) R) i j = 0}
  mul_mem' {a b} ha hb := by
    intro i j hi hj
    exact lowerLeft_mul_eq_zero ha hb i j hi hj
  one_mem' i j hi hj := by
    apply Matrix.one_apply_ne
    intro hEq
    have _ : i.1 = j.1 := congrArg Fin.val hEq
    omega
  inv_mem' {g} hg := by
    exact lowerLeft_inv_eq_zero g hg

/-- Carrier set of `maximalParabolicSubgroup`. -/
lemma maximalParabolicSubgroup_def (n r : ℕ) (R : Type*) [CommRing R] :
    (maximalParabolicSubgroup n r R : Set (Matrix.GeneralLinearGroup (Fin n) R)) =
      {g : Matrix.GeneralLinearGroup (Fin n) R |
        ∀ i j : Fin n, r ≤ i.1 → j.1 < r → (g : Matrix (Fin n) (Fin n) R) i j = 0} :=
  rfl

/-- Membership characterization for `maximalParabolicSubgroup`. -/
@[grind =]
lemma mem_maximalParabolicSubgroup_iff {n r : ℕ} {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin n) R} :
    g ∈ maximalParabolicSubgroup n r R ↔
      ∀ i j : Fin n, r ≤ i.1 → j.1 < r → (g : Matrix (Fin n) (Fin n) R) i j = 0 :=
  Iff.rfl

/-- Lower-left entries of `g⁻¹` vanish whenever `g ∈ maximalParabolicSubgroup n r R`. -/
theorem inv_apply_eq_zero_of_mem_maximalParabolicSubgroup {n r : ℕ} {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin n) R} (hg : g ∈ maximalParabolicSubgroup n r R)
    {i j : Fin n} (hi : r ≤ i.1) (hj : j.1 < r) :
    ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) i j = 0 :=
  (maximalParabolicSubgroup n r R).inv_mem hg i j hi hj

/-- Geometric characterization of $P_{r, n-r}(R)$: an element $g \in \mathrm{GL}_n(R)$ belongs to
`maximalParabolicSubgroup n r R` iff left multiplication `g.mulVecLin` maps `standardSubmodule`
into itself. -/
theorem mem_maximalParabolicSubgroup_iff_mapsTo_standardSubmodule {n r : ℕ} {R : Type*}
    [CommRing R] (g : Matrix.GeneralLinearGroup (Fin n) R) :
    g ∈ maximalParabolicSubgroup n r R ↔
      ∀ v ∈ standardSubmodule n r R,
        Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) R) v ∈ standardSubmodule n r R := by
  refine ⟨fun hg v hv i hi ↦ ?_, fun hStab i j hi hj ↦ ?_⟩
  · rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.1 < r
    · rw [hg i k hi hk, zero_mul]
    · rw [hv k (not_lt.mp hk), mul_zero]
  · have hjMem : Pi.single j (1 : R) ∈ standardSubmodule n r R := by
      intro k hk
      have hkj : k ≠ j := by
        intro hEq
        have _ : k.1 = j.1 := congrArg Fin.val hEq
        omega
      simp [hkj]
    have hImg := hStab (Pi.single j (1 : R)) hjMem i hi
    simpa [Matrix.mulVecLin_apply] using hImg

/-- Standard block-diagonal Levi subgroup $M_{r, n-r}(R) \le \mathrm{GL}_n(R)$ preserving both
coordinate blocks $\{i < r\}$ and $\{r \le i\}$. -/
@[expose]
def maximalLeviSubgroup (n r : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) where
  carrier := {g : Matrix.GeneralLinearGroup (Fin n) R |
    ∀ i j : Fin n, ¬ (i.1 < r ↔ j.1 < r) → (g : Matrix (Fin n) (Fin n) R) i j = 0}
  mul_mem' {a b} ha hb i j hij := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i.1 < r ↔ k.1 < r
    · have hkj : ¬ (k.1 < r ↔ j.1 < r) := fun h ↦ hij (hik.trans h)
      rw [hb k j hkj, mul_zero]
    · rw [ha i k hik, zero_mul]
  one_mem' i j hij := by
    apply Matrix.one_apply_ne
    intro hEq
    exact hij (by rw [hEq])
  inv_mem' {g} hg i j hij := by
    have hLL : ∀ a b : Fin n, r ≤ a.1 → b.1 < r → (g : Matrix (Fin n) (Fin n) R) a b = 0 := by
      intro a b ha hb
      apply hg a b
      omega
    have hUR : ∀ a b : Fin n, a.1 < r → r ≤ b.1 → (g : Matrix (Fin n) (Fin n) R) a b = 0 := by
      intro a b ha hb
      apply hg a b
      omega
    by_cases hi : i.1 < r
    · have hj : r ≤ j.1 := by omega
      exact upperRight_inv_eq_zero g hUR i j hi hj
    · have hj : j.1 < r := by omega
      exact lowerLeft_inv_eq_zero g hLL i j (not_lt.mp hi) hj

/-- Carrier set of `maximalLeviSubgroup`. -/
lemma maximalLeviSubgroup_def (n r : ℕ) (R : Type*) [CommRing R] :
    (maximalLeviSubgroup n r R : Set (Matrix.GeneralLinearGroup (Fin n) R)) =
      {g : Matrix.GeneralLinearGroup (Fin n) R |
        ∀ i j : Fin n, ¬ (i.1 < r ↔ j.1 < r) → (g : Matrix (Fin n) (Fin n) R) i j = 0} :=
  rfl

/-- Membership characterization for `maximalLeviSubgroup`. -/
@[grind =]
lemma mem_maximalLeviSubgroup_iff {n r : ℕ} {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin n) R} :
    g ∈ maximalLeviSubgroup n r R ↔
      ∀ i j : Fin n, ¬ (i.1 < r ↔ j.1 < r) → (g : Matrix (Fin n) (Fin n) R) i j = 0 :=
  Iff.rfl

/-- Off-diagonal block entries of `g⁻¹` vanish whenever `g ∈ maximalLeviSubgroup n r R`. -/
theorem inv_apply_eq_zero_of_mem_maximalLeviSubgroup {n r : ℕ} {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin n) R} (hg : g ∈ maximalLeviSubgroup n r R)
    {i j : Fin n} (hij : ¬ (i.1 < r ↔ j.1 < r)) :
    ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) i j = 0 :=
  (maximalLeviSubgroup n r R).inv_mem hg i j hij

/-- Inclusion $M_{r, n-r}(R) \le P_{r, n-r}(R)$ of the Levi subgroup into the maximal parabolic
subgroup. -/
theorem maximalLeviSubgroup_le_maximalParabolicSubgroup (n r : ℕ) (R : Type*) [CommRing R] :
    maximalLeviSubgroup n r R ≤ maximalParabolicSubgroup n r R := by
  intro g hg i j hi hj
  apply hg i j
  omega

/-- Diagonal-block identity condition is preserved under multiplication of block
upper-triangular matrices. -/
private lemma diagBlock_mul_eq_one {n r : ℕ} {R : Type*} [CommRing R]
    {M₁ M₂ : Matrix (Fin n) (Fin n) R}
    (hd₁ : ∀ i j : Fin n, (i.1 < r ↔ j.1 < r) → M₁ i j = (1 : Matrix (Fin n) (Fin n) R) i j)
    (hl₁ : ∀ i j : Fin n, r ≤ i.1 → j.1 < r → M₁ i j = 0)
    (hd₂ : ∀ i j : Fin n, (i.1 < r ↔ j.1 < r) → M₂ i j = (1 : Matrix (Fin n) (Fin n) R) i j)
    (hl₂ : ∀ i j : Fin n, r ≤ i.1 → j.1 < r → M₂ i j = 0)
    (i j : Fin n) (hij : i.1 < r ↔ j.1 < r) :
    (M₁ * M₂) i j = (1 : Matrix (Fin n) (Fin n) R) i j := by
  suffices ∑ k : Fin n, M₁ i k * M₂ k j =
      ∑ k : Fin n, (1 : Matrix (Fin n) (Fin n) R) i k * (1 : Matrix (Fin n) (Fin n) R) k j by
    rw [Matrix.mul_apply, this, ← Matrix.mul_apply, mul_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hik : i.1 < r ↔ k.1 < r
  · rw [hd₁ i k hik, hd₂ k j (hik.symm.trans hij)]
  · by_cases hi : i.1 < r
    · have hk : r ≤ k.1 := by omega
      have hj : j.1 < r := hij.mp hi
      have hkj : k ≠ j := by
        intro hEq
        have _ : k.1 = j.1 := congrArg Fin.val hEq
        omega
      rw [hl₂ k j hk hj, Matrix.one_apply_ne hkj, mul_zero, mul_zero]
    · have hk : k.1 < r := by omega
      have hik_ne : i ≠ k := by
        intro hEq
        have _ : i.1 = k.1 := congrArg Fin.val hEq
        omega
      rw [hl₁ i k (not_lt.mp hi) hk, Matrix.one_apply_ne hik_ne, zero_mul, zero_mul]

/-- Unipotent radical $U_{r, n-r}(R) \le \mathrm{GL}_n(R)$ of block upper-unitriangular matrices
acting as the identity on both diagonal blocks $\{i < r\}$ and $\{r \le i\}$. -/
@[expose]
def maximalUnipotentSubgroup (n r : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) where
  carrier := {u : Matrix.GeneralLinearGroup (Fin n) R |
    (∀ i j : Fin n, (i.1 < r ↔ j.1 < r) →
      (u : Matrix (Fin n) (Fin n) R) i j = (1 : Matrix (Fin n) (Fin n) R) i j) ∧
    ∀ i j : Fin n, r ≤ i.1 → j.1 < r → (u : Matrix (Fin n) (Fin n) R) i j = 0}
  mul_mem' {a b} ha hb := by
    exact ⟨diagBlock_mul_eq_one ha.1 ha.2 hb.1 hb.2, lowerLeft_mul_eq_zero ha.2 hb.2⟩
  one_mem' := by
    refine ⟨fun _ _ _ ↦ rfl, fun i j hi hj ↦ ?_⟩
    apply Matrix.one_apply_ne
    intro hEq
    have _ : i.1 = j.1 := congrArg Fin.val hEq
    omega
  inv_mem' {u} hu := by
    let B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R :=
      Matrix.of fun i j ↦ (u : Matrix (Fin n) (Fin n) R) i.1 j.1
    have huEq : u = maximalUnipotentUnit n r B := by
      ext i j
      rw [val_maximalUnipotentUnit, maximalUnipotentMatrix_apply, upperRightEmbed_apply]
      by_cases hi : i.1 < r
      · by_cases hj : r ≤ j.1
        · have hij : i ≠ j := by
            intro hEq
            have _ : i.1 = j.1 := congrArg Fin.val hEq
            omega
          simp [hi, hj, Matrix.one_apply_ne hij, B]
        · have hij : i.1 < r ↔ j.1 < r := by omega
          simp [hi, hj, hu.1 i j hij]
      · by_cases hj : j.1 < r
        · have hij : i ≠ j := by
            intro hEq
            have _ : i.1 = j.1 := congrArg Fin.val hEq
            omega
          simp [hi, Matrix.one_apply_ne hij, hu.2 i j (not_lt.mp hi) hj]
        · have hij : i.1 < r ↔ j.1 < r := by omega
          simp [hi, hu.1 i j hij]
    rw [huEq, ← maximalUnipotentUnit_neg]
    refine ⟨fun i j hij ↦ ?_, fun i j hi hj ↦ ?_⟩
    · rw [val_maximalUnipotentUnit, maximalUnipotentMatrix_apply, upperRightEmbed_apply]
      by_cases hi : i.1 < r
      · have hj : ¬ r ≤ j.1 := by omega
        simp [hi, hj]
      · simp [hi]
    · rw [val_maximalUnipotentUnit, maximalUnipotentMatrix_apply, upperRightEmbed_apply]
      have hni : ¬ i.1 < r := not_lt.mpr hi
      have hij : i ≠ j := by
        intro hEq
        have _ : i.1 = j.1 := congrArg Fin.val hEq
        omega
      simp [hni, Matrix.one_apply_ne hij]

/-- Carrier set of `maximalUnipotentSubgroup`. -/
lemma maximalUnipotentSubgroup_def (n r : ℕ) (R : Type*) [CommRing R] :
    (maximalUnipotentSubgroup n r R : Set (Matrix.GeneralLinearGroup (Fin n) R)) =
      {u : Matrix.GeneralLinearGroup (Fin n) R |
        (∀ i j : Fin n, (i.1 < r ↔ j.1 < r) →
          (u : Matrix (Fin n) (Fin n) R) i j = (1 : Matrix (Fin n) (Fin n) R) i j) ∧
        ∀ i j : Fin n, r ≤ i.1 → j.1 < r → (u : Matrix (Fin n) (Fin n) R) i j = 0} :=
  rfl

/-- Membership characterization for `maximalUnipotentSubgroup`. -/
@[grind =]
lemma mem_maximalUnipotentSubgroup_iff {n r : ℕ} {R : Type*} [CommRing R]
    {u : Matrix.GeneralLinearGroup (Fin n) R} :
    u ∈ maximalUnipotentSubgroup n r R ↔
      (∀ i j : Fin n, (i.1 < r ↔ j.1 < r) →
        (u : Matrix (Fin n) (Fin n) R) i j = (1 : Matrix (Fin n) (Fin n) R) i j) ∧
      ∀ i j : Fin n, r ≤ i.1 → j.1 < r → (u : Matrix (Fin n) (Fin n) R) i j = 0 :=
  Iff.rfl

/-- Every `maximalUnipotentUnit n r B` belongs to `maximalUnipotentSubgroup n r R`. -/
theorem maximalUnipotentUnit_mem_maximalUnipotentSubgroup (n r : ℕ) {R : Type*} [CommRing R]
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    maximalUnipotentUnit n r B ∈ maximalUnipotentSubgroup n r R := by
  refine ⟨fun i j hij ↦ ?_, fun i j hi hj ↦ ?_⟩
  · rw [val_maximalUnipotentUnit, maximalUnipotentMatrix_apply, upperRightEmbed_apply]
    by_cases hi : i.1 < r
    · have hj : ¬ r ≤ j.1 := by omega
      simp [hi, hj]
    · simp [hi]
  · rw [val_maximalUnipotentUnit, maximalUnipotentMatrix_apply, upperRightEmbed_apply]
    have hni : ¬ i.1 < r := not_lt.mpr hi
    have hij : i ≠ j := by
      intro hEq
      have _ : i.1 = j.1 := congrArg Fin.val hEq
      omega
    simp [hni, Matrix.one_apply_ne hij]

/-- An element of $\mathrm{GL}_n(R)$ lies in `maximalUnipotentSubgroup n r R` iff it equals
`maximalUnipotentUnit n r B` for some upper-right block `B`. -/
theorem mem_maximalUnipotentSubgroup_iff_exists_matrix {n r : ℕ} {R : Type*} [CommRing R]
    (u : Matrix.GeneralLinearGroup (Fin n) R) :
    u ∈ maximalUnipotentSubgroup n r R ↔
      ∃ B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R,
        maximalUnipotentUnit n r B = u := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · refine ⟨Matrix.of fun i j ↦ (u : Matrix (Fin n) (Fin n) R) i.1 j.1, ?_⟩
    ext i j
    rw [val_maximalUnipotentUnit, maximalUnipotentMatrix_apply, upperRightEmbed_apply]
    by_cases hi : i.1 < r
    · by_cases hj : r ≤ j.1
      · have hij : i ≠ j := by
          intro hEq
          have _ : i.1 = j.1 := congrArg Fin.val hEq
          omega
        simp [hi, hj, Matrix.one_apply_ne hij]
      · have hij : i.1 < r ↔ j.1 < r := by omega
        simp [hi, hj, hu.1 i j hij]
    · by_cases hj : j.1 < r
      · have hij : i ≠ j := by
          intro hEq
          have _ : i.1 = j.1 := congrArg Fin.val hEq
          omega
        simp [hi, Matrix.one_apply_ne hij, hu.2 i j (not_lt.mp hi) hj]
      · have hij : i.1 < r ↔ j.1 < r := by omega
        simp [hi, hu.1 i j hij]
  · rintro ⟨B, rfl⟩
    exact maximalUnipotentUnit_mem_maximalUnipotentSubgroup n r B

/-- Inclusion $U_{r, n-r}(R) \le P_{r, n-r}(R)$ of the unipotent radical into the maximal
parabolic subgroup. -/
theorem maximalUnipotentSubgroup_le_maximalParabolicSubgroup (n r : ℕ) (R : Type*) [CommRing R] :
    maximalUnipotentSubgroup n r R ≤ maximalParabolicSubgroup n r R :=
  fun _ hu ↦ hu.2

/-- Canonical group isomorphism between the additive matrix space of $r \times (n - r)$ blocks
(viewed multiplicatively via `Multiplicative`) and the unipotent radical $U_{r, n-r}(R)$. -/
@[expose]
def maximalUnipotentMulEquiv (n r : ℕ) (R : Type*) [CommRing R] :
    Multiplicative (Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) ≃*
      maximalUnipotentSubgroup n r R where
  toFun B :=
    ⟨maximalUnipotentUnit n r B.toAdd,
      maximalUnipotentUnit_mem_maximalUnipotentSubgroup n r B.toAdd⟩
  invFun u :=
    Multiplicative.ofAdd (Matrix.of fun i j ↦ (u.1 : Matrix (Fin n) (Fin n) R) i.1 j.1)
  left_inv B := by
    apply Multiplicative.toAdd.injective
    ext i j
    have hij : i.1 ≠ j.1 := by
      have _ := i.2
      have _ := j.2
      intro hEq
      have _ : i.1.1 = j.1.1 := congrArg Fin.val hEq
      omega
    simp [val_maximalUnipotentUnit, maximalUnipotentMatrix_apply, upperRightEmbed_apply, i.2, j.2,
      Matrix.one_apply_ne hij]
  right_inv u := by
    apply Subtype.ext
    ext i j
    rw [val_maximalUnipotentUnit, maximalUnipotentMatrix_apply, upperRightEmbed_apply]
    by_cases hi : i.1 < r
    · by_cases hj : r ≤ j.1
      · have hij : i ≠ j := by
          intro hEq
          have _ : i.1 = j.1 := congrArg Fin.val hEq
          omega
        simp [hi, hj, Matrix.one_apply_ne hij]
      · have hij : i.1 < r ↔ j.1 < r := by omega
        simp [hi, hj, u.2.1 i j hij]
    · by_cases hj : j.1 < r
      · have hij : i ≠ j := by
          intro hEq
          have _ : i.1 = j.1 := congrArg Fin.val hEq
          omega
        simp [hi, Matrix.one_apply_ne hij, u.2.2 i j (not_lt.mp hi) hj]
      · have hij : i.1 < r ↔ j.1 < r := by omega
        simp [hi, u.2.1 i j hij]
  map_mul' B₁ B₂ := by
    apply Subtype.ext
    change maximalUnipotentUnit n r (B₁.toAdd + B₂.toAdd) =
      maximalUnipotentUnit n r B₁.toAdd * maximalUnipotentUnit n r B₂.toAdd
    exact maximalUnipotentUnit_add n r B₁.toAdd B₂.toAdd

/-- Forward evaluation of `maximalUnipotentMulEquiv` in $\mathrm{GL}_n(R)$. -/
@[simp, grind =]
lemma maximalUnipotentMulEquiv_apply (n r : ℕ) {R : Type*} [CommRing R]
    (B : Multiplicative (Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R)) :
    (maximalUnipotentMulEquiv n r R B).1 = maximalUnipotentUnit n r B.toAdd :=
  rfl

/-- Inverse evaluation of `maximalUnipotentMulEquiv` extracting the upper-right block. -/
@[simp, grind =]
lemma maximalUnipotentMulEquiv_symm_apply (n r : ℕ) {R : Type*} [CommRing R]
    (u : maximalUnipotentSubgroup n r R)
    (i : {i : Fin n // i.1 < r}) (j : {j : Fin n // r ≤ j.1}) :
    ((maximalUnipotentMulEquiv n r R).symm u).toAdd i j =
      (u.1 : Matrix (Fin n) (Fin n) R) i.1 j.1 :=
  rfl

/-- Block-diagonal extraction is multiplicative on matrices with vanishing lower-left block. -/
private lemma leviDiagExtract_mul {n r : ℕ} {R : Type*} [CommRing R]
    {M₁ M₂ : Matrix (Fin n) (Fin n) R}
    (h₁ : ∀ i j : Fin n, r ≤ i.1 → j.1 < r → M₁ i j = 0)
    (h₂ : ∀ i j : Fin n, r ≤ i.1 → j.1 < r → M₂ i j = 0) :
    (Matrix.of fun i j : Fin n ↦ if (i.1 < r ↔ j.1 < r) then M₁ i j else 0) *
      (Matrix.of fun i j : Fin n ↦ if (i.1 < r ↔ j.1 < r) then M₂ i j else 0) =
      Matrix.of fun i j : Fin n ↦ if (i.1 < r ↔ j.1 < r) then (M₁ * M₂) i j else 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply]
  by_cases hij : i.1 < r ↔ j.1 < r
  · simp only [hij, ↓reduceIte, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hik : i.1 < r ↔ k.1 < r
    · have hkj : k.1 < r ↔ j.1 < r := hik.symm.trans hij
      simp [hik, hkj]
    · by_cases hi : i.1 < r
      · have hk : r ≤ k.1 := by omega
        have hj : j.1 < r := hij.mp hi
        simp [hik, h₂ k j hk hj]
      · have hk : k.1 < r := by omega
        simp [hik, h₁ i k (not_lt.mp hi) hk]
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i.1 < r ↔ k.1 < r
    · have hkj : ¬ (k.1 < r ↔ j.1 < r) := fun h ↦ hij (hik.trans h)
      simp [hik, hkj]
    · simp [hik]

/-- Block-diagonal extraction fixes the identity matrix $I_n$. -/
private lemma leviDiagExtract_one (n r : ℕ) (R : Type*) [CommRing R] :
    (Matrix.of fun i j : Fin n ↦
      if (i.1 < r ↔ j.1 < r) then (1 : Matrix (Fin n) (Fin n) R) i j else 0) = 1 := by
  ext i j
  by_cases hij : i.1 < r ↔ j.1 < r
  · simp [hij]
  · have hne : i ≠ j := by
      intro hEq
      exact hij (by rw [hEq])
    simp [hij, Matrix.one_apply_ne hne]

/-- Bundled block-diagonal Levi projection homomorphism
$\pi_{r, n-r} \colon P_{r, n-r}(R) \to M_{r, n-r}(R)$. -/
@[expose]
def maximalLeviProj (n r : ℕ) (R : Type*) [CommRing R] :
    maximalParabolicSubgroup n r R →* maximalLeviSubgroup n r R where
  toFun p :=
    ⟨{ val := Matrix.of fun i j ↦
         if (i.1 < r ↔ j.1 < r) then (p.1 : Matrix (Fin n) (Fin n) R) i j else 0
       inv := Matrix.of fun i j ↦
         if (i.1 < r ↔ j.1 < r) then ((p.1⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
           Matrix (Fin n) (Fin n) R) i j else 0
       val_inv := by
         rw [leviDiagExtract_mul p.2 ((maximalParabolicSubgroup n r R).inv_mem p.2)]
         rw [Units.mul_inv, leviDiagExtract_one]
       inv_val := by
         rw [leviDiagExtract_mul ((maximalParabolicSubgroup n r R).inv_mem p.2) p.2]
         rw [Units.inv_mul, leviDiagExtract_one] },
      fun i j hij ↦ by simp [hij]⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    exact leviDiagExtract_one n r R
  map_mul' p q := by
    apply Subtype.ext
    apply Units.ext
    exact (leviDiagExtract_mul p.2 q.2).symm

/-- Entrywise evaluation of `maximalLeviProj`. -/
@[simp, grind =]
lemma maximalLeviProj_val_apply {n r : ℕ} {R : Type*} [CommRing R]
    (p : maximalParabolicSubgroup n r R) (i j : Fin n) :
    ((maximalLeviProj n r R p).1 : Matrix (Fin n) (Fin n) R) i j =
      if (i.1 < r ↔ j.1 < r) then (p.1 : Matrix (Fin n) (Fin n) R) i j else 0 :=
  rfl

/-- `maximalLeviProj` retracts the inclusion $M_{r, n-r}(R) \hookrightarrow P_{r, n-r}(R)$. -/
@[simp, grind =]
theorem maximalLeviProj_inl {n r : ℕ} {R : Type*} [CommRing R]
    (m : maximalLeviSubgroup n r R) :
    maximalLeviProj n r R
      ⟨m.1, maximalLeviSubgroup_le_maximalParabolicSubgroup n r R m.2⟩ = m := by
  apply Subtype.ext
  ext i j
  rw [maximalLeviProj_val_apply]
  by_cases hij : i.1 < r ↔ j.1 < r
  · simp [hij]
  · simp [hij, m.2 i j hij]

/-- An element $p \in P_{r, n-r}(R)$ lies in the kernel of `maximalLeviProj` iff its underlying
unit belongs to $U_{r, n-r}(R)$. -/
@[simp, grind =]
theorem maximalLeviProj_eq_one_iff {n r : ℕ} {R : Type*} [CommRing R]
    (p : maximalParabolicSubgroup n r R) :
    maximalLeviProj n r R p = 1 ↔ p.1 ∈ maximalUnipotentSubgroup n r R := by
  rw [Subtype.ext_iff, Units.ext_iff]
  refine ⟨fun h ↦ ⟨fun i j hij ↦ ?_, p.2⟩, fun hu ↦ ?_⟩
  · have hijEq := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M i j) h
    simpa [maximalLeviProj_val_apply, hij] using hijEq
  · ext i j
    rw [maximalLeviProj_val_apply]
    by_cases hij : i.1 < r ↔ j.1 < r
    · simp [hij, hu.1 i j hij]
    · have hne : i ≠ j := by
        intro hEq
        exact hij (by rw [hEq])
      simp [hij, Matrix.one_apply_ne hne]

/-- Unipotent radical viewed as a subgroup of $P_{r, n-r}(R)$ via pullback along the subtype
inclusion. -/
@[expose]
def maximalUnipotentInParabolic (n r : ℕ) (R : Type*) [CommRing R] :
    Subgroup (maximalParabolicSubgroup n r R) :=
  (maximalUnipotentSubgroup n r R).comap (maximalParabolicSubgroup n r R).subtype

/-- Exactness at the kernel: $\ker(\pi_{r, n-r}) = U_{r, n-r}(R)$ inside $P_{r, n-r}(R)$. -/
theorem ker_maximalLeviProj (n r : ℕ) (R : Type*) [CommRing R] :
    (maximalLeviProj n r R).ker = maximalUnipotentInParabolic n r R := by
  ext p
  exact MonoidHom.mem_ker.trans (maximalLeviProj_eq_one_iff p)

/-- Normality $U_{r, n-r}(R) \trianglelefteq P_{r, n-r}(R)$ of the unipotent radical inside the
maximal parabolic subgroup. -/
@[expose]
instance normal_maximalUnipotentInParabolic (n r : ℕ) (R : Type*) [CommRing R] :
    (maximalUnipotentInParabolic n r R).Normal := by
  rw [← ker_maximalLeviProj]
  exact MonoidHom.normal_ker (maximalLeviProj n r R)

/-- Explicit conjugation stability in $\mathrm{GL}_n(R)$: if $p \in P_{r, n-r}(R)$ and
$u \in U_{r, n-r}(R)$, then $p u p^{-1} \in U_{r, n-r}(R)$. -/
theorem conj_mem_maximalUnipotentSubgroup {n r : ℕ} {R : Type*} [CommRing R]
    {p u : Matrix.GeneralLinearGroup (Fin n) R}
    (hp : p ∈ maximalParabolicSubgroup n r R)
    (hu : u ∈ maximalUnipotentSubgroup n r R) :
    p * u * p⁻¹ ∈ maximalUnipotentSubgroup n r R := by
  let pP : maximalParabolicSubgroup n r R := ⟨p, hp⟩
  let uP : maximalParabolicSubgroup n r R :=
    ⟨u, maximalUnipotentSubgroup_le_maximalParabolicSubgroup n r R hu⟩
  have huIn : uP ∈ maximalUnipotentInParabolic n r R := hu
  exact (normal_maximalUnipotentInParabolic n r R).conj_mem uP huIn pP

/-- Trivial intersection $M_{r, n-r}(R) \cap U_{r, n-r}(R) = \{1\}$ in $\mathrm{GL}_n(R)$. -/
@[simp, grind =]
theorem maximalLeviSubgroup_inf_maximalUnipotentSubgroup_eq_bot (n r : ℕ) (R : Type*)
    [CommRing R] :
    maximalLeviSubgroup n r R ⊓ maximalUnipotentSubgroup n r R = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨hM, hU⟩
  rw [Subgroup.mem_bot]
  ext i j
  by_cases hij : i.1 < r ↔ j.1 < r
  · exact hU.1 i j hij
  · have hne : i ≠ j := by
      intro hEq
      exact hij (by rw [hEq])
    rw [hM i j hij, Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply_ne hne]

/-- Left Levi decomposition: every $p \in P_{r, n-r}(R)$ factors as $p = m u$ with
$m \in M_{r, n-r}(R)$ and $u \in U_{r, n-r}(R)$. -/
theorem exists_levi_mul_unipotent_of_mem_parabolic {n r : ℕ} {R : Type*} [CommRing R]
    {p : Matrix.GeneralLinearGroup (Fin n) R} (hp : p ∈ maximalParabolicSubgroup n r R) :
    ∃ m ∈ maximalLeviSubgroup n r R, ∃ u ∈ maximalUnipotentSubgroup n r R, p = m * u := by
  let pP : maximalParabolicSubgroup n r R := ⟨p, hp⟩
  let m := maximalLeviProj n r R pP
  let mP : maximalParabolicSubgroup n r R :=
    ⟨m.1, maximalLeviSubgroup_le_maximalParabolicSubgroup n r R m.2⟩
  have hKer : mP⁻¹ * pP ∈ (maximalLeviProj n r R).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, maximalLeviProj_inl, inv_mul_cancel]
  have hu : (mP⁻¹ * pP).1 ∈ maximalUnipotentSubgroup n r R := by
    rwa [ker_maximalLeviProj] at hKer
  exact ⟨m.1, m.2, (mP⁻¹ * pP).1, hu, (mul_inv_cancel_left m.1 p).symm⟩

/-- Right Levi decomposition: every $p \in P_{r, n-r}(R)$ factors as $p = u m$ with
$u \in U_{r, n-r}(R)$ and $m \in M_{r, n-r}(R)$. -/
theorem exists_unipotent_mul_levi_of_mem_parabolic {n r : ℕ} {R : Type*} [CommRing R]
    {p : Matrix.GeneralLinearGroup (Fin n) R} (hp : p ∈ maximalParabolicSubgroup n r R) :
    ∃ u ∈ maximalUnipotentSubgroup n r R, ∃ m ∈ maximalLeviSubgroup n r R, p = u * m := by
  let pP : maximalParabolicSubgroup n r R := ⟨p, hp⟩
  let m := maximalLeviProj n r R pP
  let mP : maximalParabolicSubgroup n r R :=
    ⟨m.1, maximalLeviSubgroup_le_maximalParabolicSubgroup n r R m.2⟩
  have hKer : pP * mP⁻¹ ∈ (maximalLeviProj n r R).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, maximalLeviProj_inl, mul_inv_cancel]
  have hu : (pP * mP⁻¹).1 ∈ maximalUnipotentSubgroup n r R := by
    rwa [ker_maximalLeviProj] at hKer
  exact ⟨(pP * mP⁻¹).1, hu, m.1, m.2, (inv_mul_cancel_right p m.1).symm⟩

/-- Uniqueness of the semidirect factorization $p = m u$ with $m \in M_{r, n-r}(R)$ and
$u \in U_{r, n-r}(R)$. -/
theorem levi_mul_unipotent_unique {n r : ℕ} {R : Type*} [CommRing R]
    {m₁ m₂ u₁ u₂ : Matrix.GeneralLinearGroup (Fin n) R}
    (hm₁ : m₁ ∈ maximalLeviSubgroup n r R) (hm₂ : m₂ ∈ maximalLeviSubgroup n r R)
    (hu₁ : u₁ ∈ maximalUnipotentSubgroup n r R) (hu₂ : u₂ ∈ maximalUnipotentSubgroup n r R)
    (hEq : m₁ * u₁ = m₂ * u₂) :
    m₁ = m₂ ∧ u₁ = u₂ := by
  have hInter : m₂⁻¹ * m₁ ∈ maximalLeviSubgroup n r R ⊓ maximalUnipotentSubgroup n r R := by
    refine ⟨(maximalLeviSubgroup n r R).mul_mem ((maximalLeviSubgroup n r R).inv_mem hm₂) hm₁, ?_⟩
    have hEq' : m₂⁻¹ * m₁ = u₂ * u₁⁻¹ := by
      calc
        m₂⁻¹ * m₁ = m₂⁻¹ * (m₁ * u₁) * u₁⁻¹ := by simp [mul_assoc]
        _ = m₂⁻¹ * (m₂ * u₂) * u₁⁻¹ := by rw [hEq]
        _ = u₂ * u₁⁻¹ := by simp
    rw [hEq']
    exact (maximalUnipotentSubgroup n r R).mul_mem hu₂
      ((maximalUnipotentSubgroup n r R).inv_mem hu₁)
  rw [maximalLeviSubgroup_inf_maximalUnipotentSubgroup_eq_bot, Subgroup.mem_bot] at hInter
  have hmEq : m₁ = m₂ := inv_mul_eq_one.mp hInter |>.symm
  subst hmEq
  exact ⟨rfl, mul_left_cancel hEq⟩

/-- Exact setwise semidirect product factorization
$M_{r, n-r}(R) \cdot U_{r, n-r}(R) = P_{r, n-r}(R)$. -/
theorem levi_mul_unipotent_set_eq_parabolic (n r : ℕ) (R : Type*) [CommRing R] :
    (maximalLeviSubgroup n r R : Set (Matrix.GeneralLinearGroup (Fin n) R)) *
      (maximalUnipotentSubgroup n r R : Set (Matrix.GeneralLinearGroup (Fin n) R)) =
      (maximalParabolicSubgroup n r R : Set (Matrix.GeneralLinearGroup (Fin n) R)) := by
  ext p
  rw [Set.mem_mul]
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨m, hm, u, hu, rfl⟩
    exact (maximalParabolicSubgroup n r R).mul_mem
      (maximalLeviSubgroup_le_maximalParabolicSubgroup n r R hm)
      (maximalUnipotentSubgroup_le_maximalParabolicSubgroup n r R hu)
  · obtain ⟨m, hm, u, hu, rfl⟩ := exists_levi_mul_unipotent_of_mem_parabolic hp
    exact ⟨m, hm, u, hu, rfl⟩

/-- Exact opposite-order setwise semidirect product factorization
$U_{r, n-r}(R) \cdot M_{r, n-r}(R) = P_{r, n-r}(R)$. -/
theorem unipotent_mul_levi_set_eq_parabolic (n r : ℕ) (R : Type*) [CommRing R] :
    (maximalUnipotentSubgroup n r R : Set (Matrix.GeneralLinearGroup (Fin n) R)) *
      (maximalLeviSubgroup n r R : Set (Matrix.GeneralLinearGroup (Fin n) R)) =
      (maximalParabolicSubgroup n r R : Set (Matrix.GeneralLinearGroup (Fin n) R)) := by
  ext p
  rw [Set.mem_mul]
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨u, hu, m, hm, rfl⟩
    exact (maximalParabolicSubgroup n r R).mul_mem
      (maximalUnipotentSubgroup_le_maximalParabolicSubgroup n r R hu)
      (maximalLeviSubgroup_le_maximalParabolicSubgroup n r R hm)
  · obtain ⟨u, hu, m, hm, rfl⟩ := exists_unipotent_mul_levi_of_mem_parabolic hp
    exact ⟨u, hu, m, hm, rfl⟩

/-- Subgroup join identity $M_{r, n-r}(R) \vee U_{r, n-r}(R) = P_{r, n-r}(R)$. -/
@[simp, grind =]
theorem maximalLeviSubgroup_sup_maximalUnipotentSubgroup (n r : ℕ) (R : Type*) [CommRing R] :
    maximalLeviSubgroup n r R ⊔ maximalUnipotentSubgroup n r R =
      maximalParabolicSubgroup n r R := by
  apply le_antisymm
  · exact sup_le (maximalLeviSubgroup_le_maximalParabolicSubgroup n r R)
      (maximalUnipotentSubgroup_le_maximalParabolicSubgroup n r R)
  · intro p hp
    obtain ⟨m, hm, u, hu, rfl⟩ := exists_levi_mul_unipotent_of_mem_parabolic hp
    exact mul_mem (Subgroup.mem_sup_left hm) (Subgroup.mem_sup_right hu)

/-! ### Sharpness of $0 < r < n$ for non-triviality of the unipotent radical -/

/-- At $r = 0$, the unipotent radical $U_{0, n}(R)$ is trivial over any commutative ring $R$. -/
theorem subsingleton_maximalUnipotentSubgroup_zero (n : ℕ) (R : Type*) [CommRing R] :
    Subsingleton (maximalUnipotentSubgroup n 0 R) := by
  refine (maximalUnipotentMulEquiv n 0 R).symm.toEquiv.subsingleton_congr.mpr ?_
  refine Multiplicative.toAdd.subsingleton_congr.mpr ?_
  refine ⟨fun B₁ B₂ ↦ ?_⟩
  ext i
  exact False.elim (Nat.not_lt_zero i.1.1 i.2)

/-- Whenever $n \le r$, the unipotent radical $U_{r, n-r}(R)$ is trivial over any commutative
ring $R$. -/
theorem subsingleton_maximalUnipotentSubgroup_of_le {n r : ℕ} (hr : n ≤ r) (R : Type*)
    [CommRing R] :
    Subsingleton (maximalUnipotentSubgroup n r R) := by
  refine (maximalUnipotentMulEquiv n r R).symm.toEquiv.subsingleton_congr.mpr ?_
  refine Multiplicative.toAdd.subsingleton_congr.mpr ?_
  refine ⟨fun B₁ B₂ ↦ ?_⟩
  ext i j
  exact False.elim (not_lt_of_ge (le_trans hr j.2) j.1.2)

/-- At $r = n$, the unipotent radical $U_{n, 0}(R)$ is trivial over any commutative ring $R$. -/
theorem subsingleton_maximalUnipotentSubgroup_self (n : ℕ) (R : Type*) [CommRing R] :
    Subsingleton (maximalUnipotentSubgroup n n R) :=
  subsingleton_maximalUnipotentSubgroup_of_le le_rfl R

/-- Over any nontrivial commutative ring $R$, the unipotent radical $U_{r, n-r}(R)$ is nontrivial
whenever $0 < r < n$. -/
theorem nontrivial_maximalUnipotentSubgroup_of_pos_of_lt {n r : ℕ} (hr0 : 0 < r) (hrn : r < n)
    (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (maximalUnipotentSubgroup n r R) := by
  let i₀ : {i : Fin n // i.1 < r} := ⟨⟨0, lt_trans hr0 hrn⟩, hr0⟩
  let j₀ : {j : Fin n // r ≤ j.1} := ⟨⟨r, hrn⟩, le_rfl⟩
  let B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R :=
    Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else 0
  refine ⟨1, ⟨maximalUnipotentUnit n r B, maximalUnipotentUnit_mem_maximalUnipotentSubgroup n r B⟩,
    ?_⟩
  intro hEq
  have hMat := congrArg (fun u : maximalUnipotentSubgroup n r R ↦
    (u.1 : Matrix (Fin n) (Fin n) R) i₀.1 j₀.1) hEq
  have hij : i₀.1 ≠ j₀.1 := by
    intro hFin
    have _ : 0 = r := congrArg Fin.val hFin
    omega
  simp [val_maximalUnipotentUnit, maximalUnipotentMatrix_apply, upperRightEmbed_apply,
    i₀.2, j₀.2, Matrix.one_apply_ne hij, B] at hMat

/-- Exact rank-range characterization: over a nontrivial commutative ring $R$,
$U_{r, n-r}(R)$ is nontrivial if and only if $0 < r < n$. -/
theorem nontrivial_maximalUnipotentSubgroup_iff (n r : ℕ) (R : Type*) [CommRing R]
    [Nontrivial R] :
    Nontrivial (maximalUnipotentSubgroup n r R) ↔ 0 < r ∧ r < n := by
  refine ⟨fun hNontriv ↦ ?_, fun ⟨hr0, hrn⟩ ↦
    nontrivial_maximalUnipotentSubgroup_of_pos_of_lt hr0 hrn R⟩
  by_cases hr0 : r = 0
  · subst hr0
    have hSub := subsingleton_maximalUnipotentSubgroup_zero n R
    exact False.elim ((not_nontrivial_iff_subsingleton.mpr hSub) hNontriv)
  · by_cases hrn : r < n
    · exact ⟨Nat.pos_of_ne_zero hr0, hrn⟩
    · have hSub := subsingleton_maximalUnipotentSubgroup_of_le (not_lt.mp hrn) R
      exact False.elim ((not_nontrivial_iff_subsingleton.mpr hSub) hNontriv)

end ParabolicLeviStructure

end PaperLib.GodementJacquet.ParabolicRank

end

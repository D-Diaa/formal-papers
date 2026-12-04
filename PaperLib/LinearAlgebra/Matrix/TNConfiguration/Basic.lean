/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/-!
# $T_N$ Configurations of Matrices: Ordered Minors, Recurrence Weights, and $2 \times 2$ Adjugates

This module develops the foundational linear-algebraic and weighted-average infrastructure for
$T_N$ configurations of real $m \times n$ matrices (Székelyhidi 2005; De Lellis, De Philippis,
Kirchheim, and Tione 2021):

1. **Ordered $2 \times 2$ minors and rank-one matrices**: ordered $2 \times 2$ submatrix indices
   `Matrix.MinorIndex`, submatrices `Matrix.submatrixTwo`, minors `Matrix.minorTwo`, and the
   exact characterization `Matrix.rank_le_one_iff_forall_minorTwo_eq_zero` over any field.
2. **$T_N$ configurations and invariance**: `Matrix.IsTNConfig` together with translation and
   transpose invariance (`Matrix.isTNConfig_add_right`, `Matrix.isTNConfig_transpose`).
3. **Minor matrices and weighted-average recurrence identities**: minor matrices
   `Matrix.tnDetMatrix` ($A_Z^\mu$), normalization constants `Matrix.tnNormConst` ($\xi_i$),
   weight vectors `Matrix.tnWeight` ($t^i$), coefficients `Matrix.tnCoeff` ($k_i$), the kernel
   equivalence `Matrix.tnDetMatrix_mulVec_eq_zero_iff`, and the linear, quadratic, and minor
   recurrence identities `Matrix.sum_tnWeight_mul_eq`, `Matrix.sum_tnWeight_smul_eq`,
   `Matrix.sum_tnWeight_mul_mul_eq`, and `Matrix.sum_tnWeight_mul_minorTwo_sub`.
4. **Two-by-two adjugate–Frobenius calculus and semidefiniteness**: `Matrix.det_add_fin_two`,
   `Matrix.frobenius_inner_adjugate_self_fin_two`,
   `Matrix.IsSymm.posSemidef_or_neg_posSemidef_of_det_eq_zero`,
   `Matrix.IsSymm.posSemidef_smul_adjugate_of_det_eq_zero`, and
   `Matrix.PosSemidef.frobenius_inner_nonneg`.

## Main declarations

* `Matrix.MinorIndex`, `Matrix.submatrixTwo`, `Matrix.minorTwo`,
  `Matrix.rank_le_one_iff_forall_minorTwo_eq_zero`
* `Matrix.IsTNConfig`, `Matrix.isTNConfig_def`, `Matrix.isTNConfig_add_right`,
  `Matrix.isTNConfig_transpose`
* `Matrix.tnDetMatrix`, `Matrix.tnNormConst`, `Matrix.tnWeight`, `Matrix.tnCoeff`,
  `Matrix.tnDetMatrix_mulVec_eq_zero_iff`
* `Matrix.sum_tnWeight_mul_eq`, `Matrix.sum_tnWeight_smul_eq`, `Matrix.sum_tnWeight_mul_mul_eq`,
  `Matrix.sum_tnWeight_mul_minorTwo_sub`
* `Matrix.det_add_fin_two`, `Matrix.frobenius_inner_adjugate_self_fin_two`,
  `Matrix.IsSymm.posSemidef_or_neg_posSemidef_of_det_eq_zero`,
  `Matrix.IsSymm.posSemidef_smul_adjugate_of_det_eq_zero`,
  `Matrix.PosSemidef.frobenius_inner_nonneg`
-/

public section

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Matrix

section Minors

/-- An ordered $2 \times 2$ minor index for $m \times n$ matrices, consisting of strictly
increasing row and column embeddings `Fin 2 ↪o Fin m` and `Fin 2 ↪o Fin n`. -/
abbrev MinorIndex (m n : ℕ) := (Fin 2 ↪o Fin m) × (Fin 2 ↪o Fin n)

/-- The $2 \times 2$ submatrix of `M` indexed by an ordered minor index `Z`. -/
def submatrixTwo {R : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) R)
    (Z : MinorIndex m n) : Matrix (Fin 2) (Fin 2) R :=
  M.submatrix Z.1 Z.2

theorem submatrixTwo_def {R : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) R)
    (Z : MinorIndex m n) : M.submatrixTwo Z = M.submatrix Z.1 Z.2 := by rfl

@[simp]
theorem submatrixTwo_apply {R : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) R)
    (Z : MinorIndex m n) (a b : Fin 2) : M.submatrixTwo Z a b = M (Z.1 a) (Z.2 b) := by rfl

@[simp]
theorem submatrixTwo_add {R : Type*} [Add R] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) R)
    (Z : MinorIndex m n) : (A + B).submatrixTwo Z = A.submatrixTwo Z + B.submatrixTwo Z := by rfl

@[simp]
theorem submatrixTwo_sub {R : Type*} [Sub R] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) R)
    (Z : MinorIndex m n) : (A - B).submatrixTwo Z = A.submatrixTwo Z - B.submatrixTwo Z := by rfl

@[simp]
theorem submatrixTwo_smul {R S : Type*} [SMul R S] {m n : ℕ} (c : R)
    (M : Matrix (Fin m) (Fin n) S) (Z : MinorIndex m n) :
    (c • M).submatrixTwo Z = c • M.submatrixTwo Z := by rfl

@[simp]
theorem submatrixTwo_zero {R : Type*} [Zero R] {m n : ℕ} (Z : MinorIndex m n) :
    (0 : Matrix (Fin m) (Fin n) R).submatrixTwo Z = 0 := by rfl

@[simp]
theorem submatrixTwo_sum {R : Type*} [AddCommMonoid R] {ι : Type*} {m n : ℕ}
    (s : Finset ι) (f : ι → Matrix (Fin m) (Fin n) R) (Z : MinorIndex m n) :
    (∑ i ∈ s, f i).submatrixTwo Z = ∑ i ∈ s, (f i).submatrixTwo Z := by
  ext a b; simp only [submatrixTwo_apply, Matrix.sum_apply]

/-- The $2 \times 2$ minor of `M` indexed by an ordered minor index `Z`. -/
def minorTwo {R : Type*} [CommRing R] {m n : ℕ} (M : Matrix (Fin m) (Fin n) R)
    (Z : MinorIndex m n) : R :=
  (M.submatrixTwo Z).det

theorem minorTwo_def {R : Type*} [CommRing R] {m n : ℕ} (M : Matrix (Fin m) (Fin n) R)
    (Z : MinorIndex m n) : M.minorTwo Z = (M.submatrixTwo Z).det := by rfl

@[simp]
theorem minorTwo_zero {R : Type*} [CommRing R] {m n : ℕ} (Z : MinorIndex m n) :
    (0 : Matrix (Fin m) (Fin n) R).minorTwo Z = 0 := by simp [minorTwo_def]

@[simp]
theorem minorTwo_smul {R : Type*} [CommRing R] {m n : ℕ} (c : R)
    (M : Matrix (Fin m) (Fin n) R) (Z : MinorIndex m n) :
    (c • M).minorTwo Z = c ^ 2 * M.minorTwo Z := by simp [minorTwo_def]

private def pairOrderEmb {k : ℕ} {a b : Fin k} (hab : a < b) : Fin 2 ↪o Fin k :=
  OrderEmbedding.ofStrictMono ![a, b] <| by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma entry_mul_eq_of_forall_minorTwo_eq_zero {K : Type*} [Field K] {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) K} (hM : ∀ Z : MinorIndex m n, M.minorTwo Z = 0)
    (i₀ i : Fin m) (j₀ j : Fin n) :
    M i₀ j₀ * M i j = M i₀ j * M i j₀ := by
  have h0 : ∀ {k : ℕ} {a b : Fin k} (hab : a < b), pairOrderEmb hab 0 = a := fun _ ↦ rfl
  have h1 : ∀ {k : ℕ} {a b : Fin k} (hab : a < b), pairOrderEmb hab 1 = b := fun _ ↦ rfl
  rcases lt_trichotomy i₀ i with hi | rfl | hi
  · rcases lt_trichotomy j₀ j with hj | rfl | hj
    · have h := hM (pairOrderEmb hi, pairOrderEmb hj)
      rw [minorTwo_def, det_fin_two, submatrixTwo_apply, submatrixTwo_apply, submatrixTwo_apply,
        submatrixTwo_apply, h0, h0, h1, h1] at h
      exact sub_eq_zero.mp h
    · ring
    · have h := hM (pairOrderEmb hi, pairOrderEmb hj)
      rw [minorTwo_def, det_fin_two, submatrixTwo_apply, submatrixTwo_apply, submatrixTwo_apply,
        submatrixTwo_apply, h0, h0, h1, h1] at h
      linear_combination -h
  · ring
  · rcases lt_trichotomy j₀ j with hj | rfl | hj
    · have h := hM (pairOrderEmb hi, pairOrderEmb hj)
      rw [minorTwo_def, det_fin_two, submatrixTwo_apply, submatrixTwo_apply, submatrixTwo_apply,
        submatrixTwo_apply, h0, h0, h1, h1] at h
      linear_combination -h
    · ring
    · have h := hM (pairOrderEmb hi, pairOrderEmb hj)
      rw [minorTwo_def, det_fin_two, submatrixTwo_apply, submatrixTwo_apply, submatrixTwo_apply,
        submatrixTwo_apply, h0, h0, h1, h1] at h
      linear_combination h

/-- Over a field `K`, a matrix `M : Matrix (Fin m) (Fin n) K` has rank at most `1` if and only if
all of its ordered $2 \times 2$ minors vanish. -/
theorem rank_le_one_iff_forall_minorTwo_eq_zero {K : Type*} [Field K] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) K) :
    M.rank ≤ 1 ↔ ∀ Z : MinorIndex m n, M.minorTwo Z = 0 := by
  constructor
  · intro hrank Z
    have hsub : (M.submatrixTwo Z).rank ≤ 1 := (M.rank_submatrix_le Z.1 Z.2).trans hrank
    by_contra hdet
    have hunit : IsUnit (M.submatrixTwo Z).det := isUnit_iff_ne_zero.mpr hdet
    have hfull : (M.submatrixTwo Z).rank = Fintype.card (Fin 2) :=
      Matrix.rank_of_isUnit (M.submatrixTwo Z) ((isUnit_iff_isUnit_det _).mpr hunit)
    rw [Fintype.card_fin] at hfull
    omega
  · intro hM
    by_cases hzero : M = 0
    · simp [hzero]
    · have hex : ∃ i₀ j₀, M i₀ j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hzero (Matrix.ext hall)
      obtain ⟨i₀, j₀, hne⟩ := hex
      set u : Fin m → K := fun i ↦ M i j₀
      set v : Fin n → K := fun j ↦ M i₀ j / M i₀ j₀
      have hfac : M = Matrix.vecMulVec u v := by
        ext i j
        simp only [Matrix.vecMulVec_apply, u, v]
        have hrel := entry_mul_eq_of_forall_minorTwo_eq_zero hM i₀ i j₀ j
        rw [mul_div_assoc', eq_div_iff hne]
        linear_combination hrel
      rw [hfac, Matrix.rank]
      have hrange : LinearMap.range (Matrix.vecMulVec u v).mulVecLin ≤ Submodule.span K {u} := by
        rintro _ ⟨w, rfl⟩
        have hmv : (Matrix.vecMulVec u v).mulVecLin w = (v ⬝ᵥ w) • u := by
          ext i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
            Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hmv]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
      have hspan_le : Module.finrank K (Submodule.span K {u}) ≤ 1 := by
        simpa using finrank_span_le_card ({u} : Set (Fin m → K))
      exact (Submodule.finrank_mono hrange).trans hspan_le

end Minors

section TNConfig

/-- An ordered $N$-tuple `X : Fin N → Matrix (Fin m) (Fin n) ℝ` induces a $T_N$ configuration if
the matrices `X i` are pairwise distinct and there exist `Q`,
`D : Fin N → Matrix (Fin m) (Fin n) ℝ`, and `k : Fin N → ℝ` with `k i > 1`, `(D i).rank ≤ 1`,
`∑ i, D i = 0`, and `X i = Q + ∑_{j < i} D j + k i • D i` for all `i`. -/
def IsTNConfig {m n N : ℕ} (X : Fin N → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  Function.Injective X ∧
    ∃ (Q : Matrix (Fin m) (Fin n) ℝ) (D : Fin N → Matrix (Fin m) (Fin n) ℝ) (k : Fin N → ℝ),
      (∀ i, 1 < k i) ∧ (∀ i, (D i).rank ≤ 1) ∧ (∑ i, D i = 0) ∧
        (∀ i, X i = Q + (∑ j ∈ Finset.univ.filter (· < i), D j) + k i • D i)

theorem isTNConfig_def {m n N : ℕ} (X : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    IsTNConfig X ↔
      Function.Injective X ∧
        ∃ (Q : Matrix (Fin m) (Fin n) ℝ) (D : Fin N → Matrix (Fin m) (Fin n) ℝ) (k : Fin N → ℝ),
          (∀ i, 1 < k i) ∧ (∀ i, (D i).rank ≤ 1) ∧ (∑ i, D i = 0) ∧
            (∀ i, X i = Q + (∑ j ∈ Finset.univ.filter (· < i), D j) + k i • D i) := by
  rfl

private lemma isTNConfig_add_right_imp {m n N : ℕ} {X : Fin N → Matrix (Fin m) (Fin n) ℝ}
    (hX : IsTNConfig X) (A : Matrix (Fin m) (Fin n) ℝ) :
    IsTNConfig (fun i ↦ X i + A) := by
  rcases hX with ⟨hinj, Q, D, k, hk, hrank, hsum, hrec⟩
  refine ⟨fun i j hij ↦ hinj (add_right_cancel hij), Q + A, D, k, hk, hrank, hsum, fun i ↦ ?_⟩
  dsimp only
  rw [hrec i]
  abel

/-- Right-translating every matrix in `X` by a constant matrix `A` preserves `IsTNConfig`. -/
@[simp]
theorem isTNConfig_add_right {m n N : ℕ} (X : Fin N → Matrix (Fin m) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsTNConfig (fun i ↦ X i + A) ↔ IsTNConfig X :=
  ⟨fun h ↦ by simpa using isTNConfig_add_right_imp h (-A), fun h ↦ isTNConfig_add_right_imp h A⟩

private lemma isTNConfig_transpose_imp {m n N : ℕ} {X : Fin N → Matrix (Fin m) (Fin n) ℝ}
    (hX : IsTNConfig X) :
    IsTNConfig (fun i ↦ (X i)ᵀ) := by
  rcases hX with ⟨hinj, Q, D, k, hk, hrank, hsum, hrec⟩
  refine ⟨fun i j hij ↦ hinj (Matrix.transpose_inj.mp hij), Qᵀ, fun i ↦ (D i)ᵀ, k, hk,
    fun i ↦ by simpa [Matrix.rank_transpose] using hrank i, ?_, fun i ↦ ?_⟩
  · rw [← Matrix.transpose_sum, hsum, Matrix.transpose_zero]
  · simpa [Matrix.transpose_add, Matrix.transpose_sum, Matrix.transpose_smul] using
      congrArg Matrix.transpose (hrec i)

/-- Transposing every matrix in `X` preserves `IsTNConfig`. -/
@[simp]
theorem isTNConfig_transpose {m n N : ℕ} (X : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    IsTNConfig (fun i ↦ (X i)ᵀ) ↔ IsTNConfig X :=
  ⟨fun h ↦ by simpa using isTNConfig_transpose_imp h, isTNConfig_transpose_imp⟩

/-- The minor matrix $A_Z^\mu \in \mathbb{R}^{N \times N}$ associated with `X`, scalar `μ`, and
ordered $2 \times 2$ minor index `Z`. -/
def tnDetMatrix {m n N : ℕ} (X : Fin N → Matrix (Fin m) (Fin n) ℝ) (μ : ℝ)
    (Z : MinorIndex m n) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if j < i then μ * (X j - X i).minorTwo Z
    else if i < j then (X j - X i).minorTwo Z
    else 0

theorem tnDetMatrix_def {m n N : ℕ} (X : Fin N → Matrix (Fin m) (Fin n) ℝ) (μ : ℝ)
    (Z : MinorIndex m n) :
    tnDetMatrix X μ Z = Matrix.of fun i j ↦
      if j < i then μ * (X j - X i).minorTwo Z
      else if i < j then (X j - X i).minorTwo Z
      else 0 := by rfl

@[simp]
theorem tnDetMatrix_apply {m n N : ℕ} (X : Fin N → Matrix (Fin m) (Fin n) ℝ) (μ : ℝ)
    (Z : MinorIndex m n) (i j : Fin N) :
    tnDetMatrix X μ Z i j =
      if j < i then μ * (X j - X i).minorTwo Z
      else if i < j then (X j - X i).minorTwo Z
      else 0 := by rfl

/-- The normalizing constant $\xi_i = \mu \sum_{j < i} \lambda_j + \sum_{j \ge i} \lambda_j$. -/
def tnNormConst {N : ℕ} (μ : ℝ) (lam : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j, if j < i then μ * lam j else lam j

theorem tnNormConst_def {N : ℕ} (μ : ℝ) (lam : Fin N → ℝ) (i : Fin N) :
    tnNormConst μ lam i = ∑ j, if j < i then μ * lam j else lam j := by rfl

/-- The normalized weight $t^i_j$ associated with $(\mu, \lambda)$. -/
noncomputable def tnWeight {N : ℕ} (μ : ℝ) (lam : Fin N → ℝ) (i j : Fin N) : ℝ :=
  (tnNormConst μ lam i)⁻¹ * (if j < i then μ * lam j else lam j)

theorem tnWeight_def {N : ℕ} (μ : ℝ) (lam : Fin N → ℝ) (i j : Fin N) :
    tnWeight μ lam i j = (tnNormConst μ lam i)⁻¹ * (if j < i then μ * lam j else lam j) := by rfl

/-- The $T_N$ coefficient
$k_i = (\mu \sum_{j \le i} \lambda_j + \sum_{j > i} \lambda_j) / ((\mu - 1) \lambda_i)$. -/
noncomputable def tnCoeff {N : ℕ} (μ : ℝ) (lam : Fin N → ℝ) (i : Fin N) : ℝ :=
  (∑ j, if j ≤ i then μ * lam j else lam j) / ((μ - 1) * lam i)

theorem tnCoeff_def {N : ℕ} (μ : ℝ) (lam : Fin N → ℝ) (i : Fin N) :
    tnCoeff μ lam i = (∑ j, if j ≤ i then μ * lam j else lam j) / ((μ - 1) * lam i) := by rfl

/-- For `μ > 0` and strictly positive weights `lam`, every normalizing constant
`tnNormConst μ lam i` is strictly positive. -/
theorem tnNormConst_pos {N : ℕ} {μ : ℝ} {lam : Fin N → ℝ} (hμ : 0 < μ)
    (hlam : ∀ j, 0 < lam j) (i : Fin N) :
    0 < tnNormConst μ lam i := by
  rw [tnNormConst_def]
  refine Finset.sum_pos (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i⟩
  split_ifs
  · exact mul_pos hμ (hlam j)
  · exact hlam j

/-- For `μ > 0` and strictly positive weights `lam`, every normalized weight
`tnWeight μ lam i j` is strictly positive. -/
theorem tnWeight_pos {N : ℕ} {μ : ℝ} {lam : Fin N → ℝ} (hμ : 0 < μ)
    (hlam : ∀ j, 0 < lam j) (i j : Fin N) :
    0 < tnWeight μ lam i j := by
  rw [tnWeight_def]
  refine mul_pos (inv_pos.mpr (tnNormConst_pos hμ hlam i)) ?_
  split_ifs
  · exact mul_pos hμ (hlam j)
  · exact hlam j

/-- For `μ > 0` and strictly positive weights `lam`, the normalized weights `tnWeight μ lam i j`
sum to `1` over `j`. -/
@[simp]
theorem sum_tnWeight_eq_one {N : ℕ} {μ : ℝ} {lam : Fin N → ℝ} (hμ : 0 < μ)
    (hlam : ∀ j, 0 < lam j) (i : Fin N) :
    ∑ j, tnWeight μ lam i j = 1 := by
  simp only [tnWeight_def, ← Finset.mul_sum, ← tnNormConst_def]
  exact inv_mul_cancel₀ (tnNormConst_pos hμ hlam i).ne'

/-- Multiplying `tnWeight μ lam i j` by `tnNormConst μ lam i` recovers `μ * lam j` for `j < i`
and `lam j` for `i ≤ j`. -/
theorem tnNormConst_mul_tnWeight {N : ℕ} {μ : ℝ} {lam : Fin N → ℝ} (hμ : 0 < μ)
    (hlam : ∀ j, 0 < lam j) (i j : Fin N) :
    tnNormConst μ lam i * tnWeight μ lam i j = if j < i then μ * lam j else lam j := by
  rw [tnWeight_def, mul_inv_cancel_left₀ (tnNormConst_pos hμ hlam i).ne']

/-- For `μ > 1` and strictly positive weights `lam`, `tnCoeff μ lam i - 1` equals
`tnNormConst μ lam i / ((μ - 1) * lam i)`. -/
theorem tnCoeff_sub_one_eq {N : ℕ} {μ : ℝ} {lam : Fin N → ℝ} (hμ : 1 < μ)
    (hlam : ∀ j, 0 < lam j) (i : Fin N) :
    tnCoeff μ lam i - 1 = tnNormConst μ lam i / ((μ - 1) * lam i) := by
  have hden : (μ - 1) * lam i ≠ 0 := mul_ne_zero (sub_pos.mpr hμ).ne' (hlam i).ne'
  rw [tnCoeff_def, tnNormConst_def, div_sub_one hden]
  congr 1
  have hdiff : (∑ j : Fin N, if j ≤ i then μ * lam j else lam j) -
      (∑ j : Fin N, if j < i then μ * lam j else lam j) = (μ - 1) * lam i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [sub_mul]
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · simp [hlt, hlt.le]
      · simp [not_le.mpr hgt, not_lt.mpr hgt.le]
    · simp
  linarith

/-- For `μ > 1` and strictly positive weights `lam`, every $T_N$ coefficient `tnCoeff μ lam i` is
strictly greater than `1`. -/
theorem one_lt_tnCoeff {N : ℕ} {μ : ℝ} {lam : Fin N → ℝ} (hμ : 1 < μ)
    (hlam : ∀ j, 0 < lam j) (i : Fin N) :
    1 < tnCoeff μ lam i := by
  have hsub := tnCoeff_sub_one_eq hμ hlam i
  have hpos : 0 < tnNormConst μ lam i / ((μ - 1) * lam i) :=
    div_pos (tnNormConst_pos (zero_lt_one.trans hμ) hlam i) (mul_pos (sub_pos.mpr hμ) (hlam i))
  linarith

/-- The kernel condition `A_Z^μ *ᵥ λ = 0` holds if and only if the `t^i`-weighted sum of
`det(X_j^Z - X_i^Z)` vanishes for every `i`. -/
theorem tnDetMatrix_mulVec_eq_zero_iff {m n N : ℕ} {X : Fin N → Matrix (Fin m) (Fin n) ℝ}
    {μ : ℝ} {lam : Fin N → ℝ} (hμ : 0 < μ) (hlam : ∀ j, 0 < lam j) (Z : MinorIndex m n) :
    tnDetMatrix X μ Z *ᵥ lam = 0 ↔
      ∀ i, ∑ j, tnWeight μ lam i j * (X j - X i).minorTwo Z = 0 := by
  have hxi : ∀ i, tnNormConst μ lam i ≠ 0 := fun i ↦ (tnNormConst_pos hμ hlam i).ne'
  have hterm : ∀ i j : Fin N,
      tnDetMatrix X μ Z i j * lam j =
        tnNormConst μ lam i * (tnWeight μ lam i j * (X j - X i).minorTwo Z) := by
    intro i j
    rw [← mul_assoc, tnNormConst_mul_tnWeight hμ hlam i j, tnDetMatrix_apply]
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp only [hlt, ↓reduceIte]; ring
    · simp
    · simp only [not_lt.mpr hgt.le, ↓reduceIte, hgt]; ring
  constructor
  · intro h i
    have hi := congr_fun h i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    simp_rw [hterm i, ← Finset.mul_sum] at hi
    exact (mul_eq_zero.mp hi).resolve_left (hxi i)
  · intro h
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    simp_rw [hterm i, ← Finset.mul_sum, h i, mul_zero]

private lemma tnCoeff_mul_add_sum_gt {N : ℕ} {μ : ℝ} {lam : Fin N → ℝ} (hμ : 1 < μ)
    (hlam : ∀ j, 0 < lam j) (r : Fin N) :
    tnCoeff μ lam r * lam r + ∑ s ∈ Finset.univ.filter (r < ·), lam s =
      μ * (∑ s, lam s) / (μ - 1) := by
  have hμ1 : μ - 1 ≠ 0 := (sub_pos.mpr hμ).ne'
  have hlamr : lam r ≠ 0 := (hlam r).ne'
  rw [tnCoeff_def]
  have hmul : (∑ j, if j ≤ r then μ * lam j else lam j) / ((μ - 1) * lam r) * lam r =
      (∑ j, if j ≤ r then μ * lam j else lam j) / (μ - 1) := by field_simp [hμ1, hlamr]
  rw [hmul, eq_div_iff hμ1, add_mul, div_mul_cancel₀ _ hμ1, Finset.sum_filter, Finset.sum_mul,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ≤ r
  · simp [hj, not_lt.mpr hj]
  · simp only [hj, ↓reduceIte, lt_of_not_ge hj]; ring

private lemma tnCoeff_mul_add_sum_Ioo {N : ℕ} {μ : ℝ} {lam : Fin N → ℝ} (hμ : 1 < μ)
    (hlam : ∀ j, 0 < lam j) {r i : Fin N} (hri : r < i) :
    tnCoeff μ lam r * lam r + ∑ s ∈ Finset.univ.filter (fun s ↦ r < s ∧ s < i), lam s =
      tnNormConst μ lam i / (μ - 1) := by
  have hμ1 : μ - 1 ≠ 0 := (sub_pos.mpr hμ).ne'
  have hlamr : lam r ≠ 0 := (hlam r).ne'
  rw [tnCoeff_def, tnNormConst_def]
  have hmul : (∑ j, if j ≤ r then μ * lam j else lam j) / ((μ - 1) * lam r) * lam r =
      (∑ j, if j ≤ r then μ * lam j else lam j) / (μ - 1) := by field_simp [hμ1, hlamr]
  rw [hmul, eq_div_iff hμ1, add_mul, div_mul_cancel₀ _ hμ1, Finset.sum_filter, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjr : j ≤ r
  · simp [hjr, lt_of_le_of_lt hjr hri, not_lt.mpr hjr]
  · have hrj : r < j := lt_of_not_ge hjr
    by_cases hji : j < i
    · simp only [hjr, ↓reduceIte, hrj, hji, and_self]; ring
    · simp [hjr, hji]

private lemma linear_prefix_sum_eq {N : ℕ} (s : Finset (Fin N)) (k c : Fin N → ℝ)
    (hs : ∀ j ∈ s, ∀ a : Fin N, a < j → a ∈ s) (j : Fin N) (hj : j ∈ s) :
    (∑ a ∈ Finset.univ.filter (· < j), c a) + k j * c j =
      ∑ a ∈ s, (if a < j then (1 : ℝ) else if a = j then k j else 0) * c a := by
  have h1 : ∑ a ∈ Finset.univ.filter (· < j), c a =
      ∑ a ∈ s, (if a < j then (1 : ℝ) else 0) * c a := by
    rw [Finset.sum_filter]
    have hsub : ∑ a ∈ Finset.univ, (if a < j then c a else 0) =
        ∑ a ∈ s, (if a < j then c a else 0) :=
      (Finset.sum_subset (Finset.subset_univ s) fun a _ ha ↦
        ite_eq_right_iff.mpr (fun hlt ↦ absurd (hs j hj a hlt) ha)).symm
    rw [hsub]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> ring
  have h2 : k j * c j = ∑ a ∈ s, (if a = j then k j else 0) * c a := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro a _ haj; simp [haj]
    · intro hjm; exact absurd hj hjm
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases haj : a < j
  · simp [haj, haj.ne]
  · by_cases heq : a = j
    · simp [heq]
    · simp [haj, heq]

/-- General bilinear weighted sum over any downward-closed `s : Finset (Fin N)`. -/
private lemma sum_lam_mul_prefix_quad_on {N : ℕ} (s : Finset (Fin N)) (k lam c d : Fin N → ℝ)
    (B : ℝ) (hs : ∀ j ∈ s, ∀ a : Fin N, a < j → a ∈ s)
    (hB : ∀ r ∈ s, k r * lam r + ∑ t ∈ s.filter (r < ·), lam t = B) :
    ∑ j ∈ s, lam j *
        (((∑ a ∈ Finset.univ.filter (· < j), c a) + k j * c j) *
         ((∑ b ∈ Finset.univ.filter (· < j), d b) + k j * d j)) =
      (∑ a ∈ s, k a * (k a - 1) * lam a * (c a * d a)) +
        B * ((∑ a ∈ s, c a) * (∑ b ∈ s, d b)) := by
  let coeff : Fin N → Fin N → ℝ := fun j a ↦ if a < j then 1 else if a = j then k j else 0
  have hexp : ∀ j ∈ s,
      lam j * (((∑ a ∈ Finset.univ.filter (· < j), c a) + k j * c j) *
        ((∑ b ∈ Finset.univ.filter (· < j), d b) + k j * d j)) =
      ∑ a ∈ s, ∑ b ∈ s, (lam j * coeff j a * coeff j b) * (c a * d b) := by
    intro j hj
    rw [linear_prefix_sum_eq s k c hs j hj, linear_prefix_sum_eq s k d hs j hj,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [coeff]; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  have hinner : ∀ a ∈ s, ∀ b ∈ s,
      ∑ j ∈ s, lam j * coeff j a * coeff j b =
        (if a = b then k a * (k a - 1) * lam a else 0) + B := by
    intro a ha b hb
    have hcoeff_prod : ∀ j : Fin N,
        lam j * coeff j a * coeff j b =
          if max a b < j then lam j
          else if j = max a b then (if a = b then k j ^ 2 * lam j else k j * lam j)
          else 0 := by
      intro j
      rcases lt_trichotomy j (max a b) with hjm | rfl | hmj
      · have hnot : ¬ max a b < j := not_lt.mpr hjm.le
        rcases lt_max_iff.mp hjm with hja | hjb
        · simp [coeff, not_lt.mpr hja.le, hja.ne', hnot, hjm.ne]
        · simp [coeff, not_lt.mpr hjb.le, hjb.ne', hnot, hjm.ne]
      · by_cases hab : a = b
        · subst hab; simp only [coeff, max_self, lt_irrefl, ↓reduceIte]; ring
        · rcases lt_or_gt_of_ne hab with hlt | hgt
          · simp only [coeff, max_eq_right hlt.le, hlt, lt_irrefl, hlt.ne, ↓reduceIte]; ring
          · simp only [coeff, max_eq_left hgt.le, hgt, lt_irrefl, hgt.ne', ↓reduceIte]; ring
      · obtain ⟨haj, hbj⟩ := max_lt_iff.mp hmj
        simp only [coeff, hmj, haj, hbj, ↓reduceIte]; ring
    simp_rw [hcoeff_prod]
    set m := max a b
    have hm_mem : m ∈ s := by
      rcases le_total a b with h | h
      · simpa [m, max_eq_right h] using hb
      · simpa [m, max_eq_left h] using ha
    have hsplit : ∑ j ∈ s,
        (if m < j then lam j
          else if j = m then (if a = b then k j ^ 2 * lam j else k j * lam j) else 0) =
        (if a = b then k m ^ 2 * lam m else k m * lam m) + ∑ t ∈ s.filter (m < ·), lam t := by
      rw [Finset.sum_filter]
      have hdiag : (if a = b then k m ^ 2 * lam m else k m * lam m) =
          ∑ j ∈ s, if j = m then (if a = b then k j ^ 2 * lam j else k j * lam j) else 0 := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro j _ hjm; simp [hjm]
        · intro hmm; exact absurd hm_mem hmm
      rw [hdiag, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hmj : m < j
      · simp [hmj, hmj.ne']
      · by_cases heq : j = m
        · simp [heq]
        · simp [hmj, heq]
    rw [hsplit]
    have hBm := hB m hm_mem
    by_cases hab : a = b
    · subst hab
      have hm_eq : m = a := max_self a
      simp only [hm_eq, ↓reduceIte] at hBm ⊢
      linarith
    · simp only [hab, ↓reduceIte, zero_add]
      exact hBm
  have hstep : ∑ a ∈ s, ∑ b ∈ s, ∑ j ∈ s, (lam j * coeff j a * coeff j b) * (c a * d b) =
      ∑ a ∈ s, ∑ b ∈ s, ((if a = b then k a * (k a - 1) * lam a else 0) + B) * (c a * d b) := by
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    rw [← Finset.sum_mul, hinner a ha b hb]
  rw [hstep]
  simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Ne.symm hba]
    · intro ham; exact absurd ha ham
  · rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.mul_sum]

/-- General linear weighted sum over any downward-closed `s : Finset (Fin N)`. -/
private lemma sum_lam_mul_prefix_linear_on {N : ℕ} (s : Finset (Fin N)) (k lam c : Fin N → ℝ)
    (B : ℝ) (hs : ∀ j ∈ s, ∀ a : Fin N, a < j → a ∈ s)
    (hB : ∀ r ∈ s, k r * lam r + ∑ t ∈ s.filter (r < ·), lam t = B) :
    ∑ j ∈ s, lam j * ((∑ a ∈ Finset.univ.filter (· < j), c a) + k j * c j) =
      B * ∑ a ∈ s, c a := by
  let coeff : Fin N → Fin N → ℝ := fun j a ↦ if a < j then 1 else if a = j then k j else 0
  have hexp : ∀ j ∈ s,
      lam j * ((∑ a ∈ Finset.univ.filter (· < j), c a) + k j * c j) =
        ∑ a ∈ s, (lam j * coeff j a) * c a := by
    intro j hj
    rw [linear_prefix_sum_eq s k c hs j hj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [coeff]; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [← hB a ha, Finset.sum_filter]
  have hdiag : k a * lam a = ∑ j ∈ s, if j = a then k j * lam j else 0 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hja; simp [hja]
    · intro ham; exact absurd ha ham
  rw [hdiag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [coeff]
  by_cases haj : a < j
  · simp [haj, haj.ne']
  · by_cases heq : j = a
    · simp only [heq, lt_irrefl, ↓reduceIte]; ring
    · simp [haj, heq, Ne.symm heq]

/-- Scalar linear $T_N$ recurrence identity: if `x i = p + ∑_{j < i} c j + k_i c_i` with
`∑ j, c j = 0`, then `∑ j, t^i_j x_j = p + ∑_{j < i} c_j`. -/
theorem sum_tnWeight_mul_eq {N : ℕ} {μ : ℝ} {lam x c : Fin N → ℝ} {p : ℝ}
    (hμ : 1 < μ) (hlam : ∀ j, 0 < lam j) (hc : ∑ j, c j = 0)
    (hx : ∀ j, x j = p + (∑ a ∈ Finset.univ.filter (· < j), c a) + tnCoeff μ lam j * c j)
    (i : Fin N) :
    ∑ j, tnWeight μ lam i j * x j = p + ∑ a ∈ Finset.univ.filter (· < i), c a := by
  have hμ0 : 0 < μ := zero_lt_one.trans hμ
  have hxi : tnNormConst μ lam i ≠ 0 := (tnNormConst_pos hμ0 hlam i).ne'
  have hμ1 : μ - 1 ≠ 0 := (sub_pos.mpr hμ).ne'
  set u : Fin N → ℝ := fun j ↦ (∑ a ∈ Finset.univ.filter (· < j), c a) + tnCoeff μ lam j * c j
  have hxu : ∀ j, x j = p + u j := fun j ↦ by rw [hx j, add_assoc]
  have hshift : ∑ j, tnWeight μ lam i j * x j = p + ∑ j, tnWeight μ lam i j * u j := by
    simp_rw [hxu, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_tnWeight_eq_one hμ0 hlam i,
      one_mul]
  rw [hshift]
  congr 1
  have hdecomp : ∑ j, tnWeight μ lam i j * u j =
      (tnNormConst μ lam i)⁻¹ *
        ((μ - 1) * (∑ j ∈ Finset.univ.filter (· < i), lam j * u j) + ∑ j, lam j * u j) := by
    simp only [tnWeight_def, mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j < i <;> simp only [hji, ↓reduceIte] <;> ring
  have hfull : ∑ j, lam j * u j = 0 := by
    have h := sum_lam_mul_prefix_linear_on Finset.univ (tnCoeff μ lam) lam c
      (μ * (∑ s, lam s) / (μ - 1)) (fun _ _ _ _ ↦ Finset.mem_univ _)
      (fun r _ ↦ tnCoeff_mul_add_sum_gt hμ hlam r)
    rw [hc, mul_zero] at h
    exact h
  have hpart : ∑ j ∈ Finset.univ.filter (· < i), lam j * u j =
      (tnNormConst μ lam i / (μ - 1)) * ∑ a ∈ Finset.univ.filter (· < i), c a := by
    refine sum_lam_mul_prefix_linear_on (Finset.univ.filter (· < i)) (tnCoeff μ lam) lam c
      (tnNormConst μ lam i / (μ - 1))
      (fun j hj a haj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj.trans (Finset.mem_filter.mp hj).2⟩)
      (fun r hr ↦ ?_)
    have hfilt : (Finset.univ.filter (· < i)).filter (r < ·) =
        Finset.univ.filter (fun s ↦ r < s ∧ s < i) := by ext s; simp [and_comm]
    rw [hfilt]
    exact tnCoeff_mul_add_sum_Ioo hμ hlam (Finset.mem_filter.mp hr).2
  rw [hdecomp, hfull, add_zero, hpart]
  field_simp [hxi, hμ1]

/-- Matrix-valued linear $T_N$ recurrence identity: if
`X i = Q + ∑_{j < i} D j + k_i • D i` with `∑ j, D j = 0`, then
`∑ j, t^i_j • X j = Q + ∑_{j < i} D j`. -/
theorem sum_tnWeight_smul_eq {m n N : ℕ} {μ : ℝ} {lam : Fin N → ℝ}
    {Q : Matrix (Fin m) (Fin n) ℝ} {X D : Fin N → Matrix (Fin m) (Fin n) ℝ}
    (hμ : 1 < μ) (hlam : ∀ j, 0 < lam j) (hD : ∑ j, D j = 0)
    (hX : ∀ j, X j = Q + (∑ a ∈ Finset.univ.filter (· < j), D a) + tnCoeff μ lam j • D j)
    (i : Fin N) :
    ∑ j, tnWeight μ lam i j • X j = Q + ∑ a ∈ Finset.univ.filter (· < i), D a := by
  ext r s
  have hDs : ∑ j, D j r s = 0 := by simpa [Matrix.sum_apply] using congr_fun (congr_fun hD r) s
  have hXs : ∀ j, X j r s =
      Q r s + (∑ a ∈ Finset.univ.filter (· < j), D a r s) + tnCoeff μ lam j * D j r s := by
    intro j
    simpa [Matrix.sum_apply, smul_eq_mul] using congr_fun (congr_fun (hX j) r) s
  simpa [Matrix.sum_apply, smul_eq_mul] using sum_tnWeight_mul_eq hμ hlam hDs hXs i

/-- Scalar quadratic $T_N$ recurrence identity: if `x_j = p + ∑_{a < j} c_a + k_j c_j` and
`y_j = q + ∑_{a < j} d_a + k_j d_j` with `∑ c_j = ∑ d_j = 0`, then
`∑_j t^i_j x_j y_j = ∑_j k_j(k_j - 1) t^i_j c_j d_j + (p + ∑_{a < i} c_a)(q + ∑_{b < i} d_b)`. -/
theorem sum_tnWeight_mul_mul_eq {N : ℕ} {μ : ℝ} {lam x y c d : Fin N → ℝ} {p q : ℝ}
    (hμ : 1 < μ) (hlam : ∀ j, 0 < lam j) (hc : ∑ j, c j = 0) (hd : ∑ j, d j = 0)
    (hx : ∀ j, x j = p + (∑ a ∈ Finset.univ.filter (· < j), c a) + tnCoeff μ lam j * c j)
    (hy : ∀ j, y j = q + (∑ b ∈ Finset.univ.filter (· < j), d b) + tnCoeff μ lam j * d j)
    (i : Fin N) :
    ∑ j, tnWeight μ lam i j * (x j * y j) =
      (∑ j, tnCoeff μ lam j * (tnCoeff μ lam j - 1) * tnWeight μ lam i j * (c j * d j)) +
        (p + ∑ a ∈ Finset.univ.filter (· < i), c a) *
          (q + ∑ b ∈ Finset.univ.filter (· < i), d b) := by
  have hμ0 : 0 < μ := zero_lt_one.trans hμ
  have hxi : tnNormConst μ lam i ≠ 0 := (tnNormConst_pos hμ0 hlam i).ne'
  have hμ1 : μ - 1 ≠ 0 := (sub_pos.mpr hμ).ne'
  set u : Fin N → ℝ := fun j ↦ (∑ a ∈ Finset.univ.filter (· < j), c a) + tnCoeff μ lam j * c j
  set v : Fin N → ℝ := fun j ↦ (∑ b ∈ Finset.univ.filter (· < j), d b) + tnCoeff μ lam j * d j
  have hxu : ∀ j, x j = p + u j := fun j ↦ by rw [hx j, add_assoc]
  have hyv : ∀ j, y j = q + v j := fun j ↦ by rw [hy j, add_assoc]
  have hlin_u : ∑ j, tnWeight μ lam i j * u j = ∑ a ∈ Finset.univ.filter (· < i), c a := by
    simpa only [zero_add] using
      sum_tnWeight_mul_eq hμ hlam hc (p := 0) (fun j ↦ by simp only [zero_add, u]) i
  have hlin_v : ∑ j, tnWeight μ lam i j * v j = ∑ b ∈ Finset.univ.filter (· < i), d b := by
    simpa only [zero_add] using
      sum_tnWeight_mul_eq hμ hlam hd (p := 0) (fun j ↦ by simp only [zero_add, v]) i
  have hfull_uv : ∑ j, lam j * (u j * v j) =
      ∑ a, tnCoeff μ lam a * (tnCoeff μ lam a - 1) * lam a * (c a * d a) := by
    have h := sum_lam_mul_prefix_quad_on Finset.univ (tnCoeff μ lam) lam c d
      (μ * (∑ s, lam s) / (μ - 1)) (fun _ _ _ _ ↦ Finset.mem_univ _)
      (fun r _ ↦ tnCoeff_mul_add_sum_gt hμ hlam r)
    rw [hc, hd, zero_mul, mul_zero, add_zero] at h
    exact h
  have hpart_uv : ∑ j ∈ Finset.univ.filter (· < i), lam j * (u j * v j) =
      (∑ a ∈ Finset.univ.filter (· < i),
        tnCoeff μ lam a * (tnCoeff μ lam a - 1) * lam a * (c a * d a)) +
      (tnNormConst μ lam i / (μ - 1)) *
        ((∑ a ∈ Finset.univ.filter (· < i), c a) * (∑ b ∈ Finset.univ.filter (· < i), d b)) := by
    refine sum_lam_mul_prefix_quad_on (Finset.univ.filter (· < i)) (tnCoeff μ lam) lam c d
      (tnNormConst μ lam i / (μ - 1))
      (fun j hj a haj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj.trans (Finset.mem_filter.mp hj).2⟩)
      (fun r hr ↦ ?_)
    have hfilt : (Finset.univ.filter (· < i)).filter (r < ·) =
        Finset.univ.filter (fun s ↦ r < s ∧ s < i) := by ext s; simp [and_comm]
    rw [hfilt]
    exact tnCoeff_mul_add_sum_Ioo hμ hlam (Finset.mem_filter.mp hr).2
  have hquad_uv : ∑ j, tnWeight μ lam i j * (u j * v j) =
      (∑ j, tnCoeff μ lam j * (tnCoeff μ lam j - 1) * tnWeight μ lam i j * (c j * d j)) +
        (∑ a ∈ Finset.univ.filter (· < i), c a) * (∑ b ∈ Finset.univ.filter (· < i), d b) := by
    have hdecomp : ∑ j, tnWeight μ lam i j * (u j * v j) =
        (tnNormConst μ lam i)⁻¹ *
          ((μ - 1) * (∑ j ∈ Finset.univ.filter (· < i), lam j * (u j * v j)) +
            ∑ j, lam j * (u j * v j)) := by
      simp only [tnWeight_def, mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j < i <;> simp only [hji, ↓reduceIte] <;> ring
    rw [hdecomp, hfull_uv, hpart_uv]
    have hsum_combine :
        (tnNormConst μ lam i)⁻¹ *
          ((μ - 1) * (∑ a ∈ Finset.univ.filter (· < i),
              tnCoeff μ lam a * (tnCoeff μ lam a - 1) * lam a * (c a * d a)) +
            ∑ a, tnCoeff μ lam a * (tnCoeff μ lam a - 1) * lam a * (c a * d a)) =
        ∑ a, tnCoeff μ lam a * (tnCoeff μ lam a - 1) * tnWeight μ lam i a * (c a * d a) := by
      rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [tnWeight_def]
      by_cases hai : a < i <;> simp only [hai, ↓reduceIte] <;> ring
    have hcross : (tnNormConst μ lam i)⁻¹ *
        ((μ - 1) * ((tnNormConst μ lam i / (μ - 1)) *
          ((∑ a ∈ Finset.univ.filter (· < i), c a) * (∑ b ∈ Finset.univ.filter (· < i), d b)))) =
        (∑ a ∈ Finset.univ.filter (· < i), c a) * (∑ b ∈ Finset.univ.filter (· < i), d b) := by
      field_simp [hxi, hμ1]
    linear_combination hsum_combine + hcross
  have hxy : ∑ j, tnWeight μ lam i j * (x j * y j) =
      p * q * (∑ j, tnWeight μ lam i j) + p * (∑ j, tnWeight μ lam i j * v j) +
        q * (∑ j, tnWeight μ lam i j * u j) + ∑ j, tnWeight μ lam i j * (u j * v j) := by
    simp_rw [hxu, hyv, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hxy, sum_tnWeight_eq_one hμ0 hlam i, hlin_u, hlin_v, hquad_uv]
  ring

/-- Weighted $2 \times 2$ minor expansion along a $T_N$ recurrence: if `∑ j, D j = 0` and
`X j = Q + ∑_{a < j} D a + tnCoeff μ lam j • D j` for `μ > 1` and strictly positive `lam`, then
the `tnWeight μ lam i`-weighted sum of `(X j - X i).minorTwo Z` equals
`∑ j, k_j (k_j - 1) t^i_j (D j).minorTwo Z + k_i^2 (D i).minorTwo Z`. -/
theorem sum_tnWeight_mul_minorTwo_sub {m n N : ℕ} {μ : ℝ} {lam : Fin N → ℝ}
    {Q : Matrix (Fin m) (Fin n) ℝ} {X D : Fin N → Matrix (Fin m) (Fin n) ℝ}
    (hμ : 1 < μ) (hlam : ∀ j, 0 < lam j) (hD : ∑ j, D j = 0)
    (hX : ∀ j, X j = Q + (∑ a ∈ Finset.univ.filter (· < j), D a) + tnCoeff μ lam j • D j)
    (Z : MinorIndex m n) (i : Fin N) :
    ∑ j, tnWeight μ lam i j * (X j - X i).minorTwo Z =
      (∑ j, tnCoeff μ lam j * (tnCoeff μ lam j - 1) * tnWeight μ lam i j * (D j).minorTwo Z) +
        (tnCoeff μ lam i) ^ 2 * (D i).minorTwo Z := by
  have hsum_entry : ∀ a b : Fin 2, ∑ j, (D j).submatrixTwo Z a b = 0 := by
    intro a b
    have h := congr_fun (congr_fun (submatrixTwo_sum Finset.univ D Z) a) b
    rw [hD, submatrixTwo_zero] at h
    simpa [Matrix.sum_apply] using h.symm
  have hrec_entry : ∀ (a b : Fin 2) (j : Fin N),
      (X j - X i).submatrixTwo Z a b =
        (Q - X i).submatrixTwo Z a b +
          (∑ l ∈ Finset.univ.filter (· < j), (D l).submatrixTwo Z a b) +
          tnCoeff μ lam j * (D j).submatrixTwo Z a b := by
    intro a b j
    have hj := congr_fun (congr_fun (congrArg (fun M ↦ M.submatrixTwo Z) (hX j)) a) b
    simp only [submatrixTwo_add, submatrixTwo_sum, submatrixTwo_smul, submatrixTwo_sub,
      Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hj ⊢
    linarith
  have hpref_entry : ∀ a b : Fin 2,
      (Q - X i).submatrixTwo Z a b +
          (∑ l ∈ Finset.univ.filter (· < i), (D l).submatrixTwo Z a b) =
        -(tnCoeff μ lam i * (D i).submatrixTwo Z a b) := by
    intro a b
    have hi := hrec_entry a b i
    simp only [sub_self, submatrixTwo_zero, Matrix.zero_apply] at hi
    linarith
  have h1 := sum_tnWeight_mul_mul_eq hμ hlam (hsum_entry 0 0) (hsum_entry 1 1)
    (hrec_entry 0 0) (hrec_entry 1 1) i
  have h2 := sum_tnWeight_mul_mul_eq hμ hlam (hsum_entry 0 1) (hsum_entry 1 0)
    (hrec_entry 0 1) (hrec_entry 1 0) i
  have hdet_eq : ∀ j, (X j - X i).minorTwo Z =
      (X j - X i).submatrixTwo Z 0 0 * (X j - X i).submatrixTwo Z 1 1 -
        (X j - X i).submatrixTwo Z 0 1 * (X j - X i).submatrixTwo Z 1 0 :=
    fun _ ↦ by rw [minorTwo_def, det_fin_two]
  have hDdet : ∀ j, (D j).minorTwo Z =
      (D j).submatrixTwo Z 0 0 * (D j).submatrixTwo Z 1 1 -
        (D j).submatrixTwo Z 0 1 * (D j).submatrixTwo Z 1 0 :=
    fun _ ↦ by rw [minorTwo_def, det_fin_two]
  have hmul_sub_lhs :
      ∑ j, tnWeight μ lam i j * (X j - X i).minorTwo Z =
      (∑ j, tnWeight μ lam i j *
          ((X j - X i).submatrixTwo Z 0 0 * (X j - X i).submatrixTwo Z 1 1)) -
      (∑ j, tnWeight μ lam i j *
          ((X j - X i).submatrixTwo Z 0 1 * (X j - X i).submatrixTwo Z 1 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdet_eq j]; ring
  have hrhs_sum :
      ∑ j, tnCoeff μ lam j * (tnCoeff μ lam j - 1) * tnWeight μ lam i j * (D j).minorTwo Z =
      (∑ j, tnCoeff μ lam j * (tnCoeff μ lam j - 1) * tnWeight μ lam i j *
          ((D j).submatrixTwo Z 0 0 * (D j).submatrixTwo Z 1 1)) -
      (∑ j, tnCoeff μ lam j * (tnCoeff μ lam j - 1) * tnWeight μ lam i j *
          ((D j).submatrixTwo Z 0 1 * (D j).submatrixTwo Z 1 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hDdet j]; ring
  rw [hmul_sub_lhs, h1, h2, hpref_entry 0 0, hpref_entry 1 1, hpref_entry 0 1, hpref_entry 1 0,
    hrhs_sum, hDdet i]
  ring

end TNConfig

section AdjugateFinTwo

/-- Determinant of a sum of $2 \times 2$ real matrices via the Frobenius inner product with the
transposed adjugate. -/
theorem det_add_fin_two (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A + B).det = A.det + ⟪A.adjugateᵀ, B⟫_ℝ + B.det := by
  rw [det_fin_two, det_fin_two, det_fin_two, frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.transpose_apply, adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- For symmetric $2 \times 2$ real matrices, `(A + B).det = A.det + ⟪A.adjugate, B⟫_ℝ + B.det`. -/
theorem IsSymm.det_add_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (B : Matrix (Fin 2) (Fin 2) ℝ) : (A + B).det = A.det + ⟪A.adjugate, B⟫_ℝ + B.det := by
  have hadj : A.adjugateᵀ = A.adjugate := by rw [Matrix.adjugate_transpose, hA.eq]
  rw [Matrix.det_add_fin_two A B, hadj]

/-- For every $2 \times 2$ real matrix `A`, `⟪A.adjugateᵀ, A⟫_ℝ = 2 * A.det`. -/
theorem frobenius_inner_adjugate_self_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ⟪A.adjugateᵀ, A⟫_ℝ = 2 * A.det := by
  rw [frobenius_real_inner_eq_sum_mul, det_fin_two]
  simp only [Fin.sum_univ_two, Matrix.transpose_apply, adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- For every symmetric $2 \times 2$ real matrix `A`, `⟪A.adjugate, A⟫_ℝ = 2 * A.det`. -/
theorem IsSymm.frobenius_inner_adjugate_self_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsSymm) : ⟪A.adjugate, A⟫_ℝ = 2 * A.det := by
  have hadj : A.adjugateᵀ = A.adjugate := by rw [Matrix.adjugate_transpose, hA.eq]
  rw [← hadj, Matrix.frobenius_inner_adjugate_self_fin_two]

/-- Every symmetric $2 \times 2$ real matrix of determinant `0` is either positive semidefinite
or negative semidefinite. -/
theorem IsSymm.posSemidef_or_neg_posSemidef_of_det_eq_zero {C : Matrix (Fin 2) (Fin 2) ℝ}
    (hC : C.IsSymm) (hdet : C.det = 0) : C.PosSemidef ∨ (-C).PosSemidef := by
  have hH : C.IsHermitian := hC
  have hHneg : (-C).IsHermitian := hC.neg
  have hdet_neg : (-C).det = 0 := by simp [det_neg, hdet]
  rw [hH.posSemidef_iff_trace_nonneg_and_det_nonneg,
    hHneg.posSemidef_iff_trace_nonneg_and_det_nonneg, hdet, hdet_neg, trace_neg]
  rcases le_total 0 C.trace with h | h
  · left; exact ⟨h, le_rfl⟩
  · right; exact ⟨neg_nonneg.mpr h, le_rfl⟩

/-- For every symmetric $2 \times 2$ real matrix `C` with `C.det = 0`, the scaled adjugate
`C 0 0 • C.adjugate` is positive semidefinite. -/
theorem IsSymm.posSemidef_smul_adjugate_of_det_eq_zero {C : Matrix (Fin 2) (Fin 2) ℝ}
    (hC : C.IsSymm) (hdet : C.det = 0) : (C 0 0 • C.adjugate).PosSemidef := by
  have hsym : C 1 0 = C 0 1 := by simpa using congr_fun (congr_fun hC.eq 0) 1
  have hmul : C 0 0 * C 1 1 = C 0 1 * C 0 1 := by rw [det_fin_two, hsym] at hdet; linarith
  have hvec : C 0 0 • C.adjugate = Matrix.vecMulVec ![C 0 1, -C 0 0] ![C 0 1, -C 0 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [adjugate_fin_two, Matrix.vecMulVec_apply, hsym, hmul]; ring
  rw [hvec]; simpa using Matrix.posSemidef_vecMulVec_self_star ![C 0 1, -C 0 0]

/-- The Frobenius inner product of two real positive-semidefinite matrices is nonnegative. -/
theorem PosSemidef.frobenius_inner_nonneg {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ ⟪A, B⟫_ℝ := by
  classical
  set S : Matrix n n ℝ := CFC.sqrt A
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)
  have htrace : (A * B).trace = (S * B * Sᴴ).trace := by
    rw [hS.isHermitian.eq, ← hSS, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  rw [frobenius_inner_eq_trace_conjTranspose_mul, hA.isHermitian.eq, htrace]
  exact (hB.mul_mul_conjTranspose_same S).trace_nonneg

/-- Monotonicity of the Frobenius pairing in the Loewner order when paired with a
positive-semidefinite matrix. -/
theorem PosSemidef.frobenius_inner_mono_left {n : Type*} [Fintype n]
    {A₁ A₂ B : Matrix n n ℝ} (hA : A₁ ≤ A₂) (hB : B.PosSemidef) : ⟪A₁, B⟫_ℝ ≤ ⟪A₂, B⟫_ℝ := by
  have h0 : 0 ≤ ⟪A₂ - A₁, B⟫_ℝ := (Matrix.le_iff.mp hA).frobenius_inner_nonneg hB
  rw [inner_sub_left] at h0; linarith

/-- Antitonicity of the Frobenius pairing in the Loewner order when paired with a
negative-semidefinite matrix. -/
theorem PosSemidef.frobenius_inner_anti_left_of_neg {n : Type*} [Fintype n]
    {A₁ A₂ B : Matrix n n ℝ} (hA : A₁ ≤ A₂) (hB : (-B).PosSemidef) : ⟪A₂, B⟫_ℝ ≤ ⟪A₁, B⟫_ℝ := by
  have h := PosSemidef.frobenius_inner_mono_left hA hB
  rw [inner_neg_right, inner_neg_right] at h; linarith

end AdjugateFinTwo

end Matrix

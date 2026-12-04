/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.Optimization.Convex.HoffmanConstant.SurjectiveSubmatrix

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Singular Value Bounds and Sharpness Witnesses for the Hoffman Constant

This module develops the Güler–Hoffman–Rothblum (1995) singular-value upper bounds for the
norm-parameterized Hoffman constant of `A : Matrix (Fin m) (Fin n) ℝ` on top of canonical
`Matrix.minSingularValue`, together with row-submatrix singular-value monotonicity and concrete
`2 × 2` orthogonal-row sharpness witnesses:

1. **Row-space smallest singular value attainment, positivity, and submatrix monotonicity**:
   unit-vector attainment `PaperLib.Matrix.exists_norm_one_mulVec_eq_minSingularValue`, row linear
   independence equivalence
   `PaperLib.Matrix.transpose_minSingularValue_pos_iff_rows_linearIndependent`, antitonicity under
   row inclusion `PaperLib.Optimization.transpose_rowSubmatrix_minSingularValue_antitone`, and
   full-row-set evaluation `PaperLib.Optimization.transpose_rowSubmatrix_univ_minSingularValue`.
2. **Maximal row-independent subsets and Güler–Hoffman–Rothblum upper bounds**:
   `PaperLib.Optimization.fullRowRankSubmatrices`,
   `PaperLib.Optimization.maximalFullRowRankSubmatrices`, nonemptiness for nonzero matrices
   `PaperLib.Optimization.maximalFullRowRankSubmatrices_nonempty_of_ne_zero`, the zero-matrix case
   `PaperLib.Optimization.maximalFullRowRankSubmatrices_zero`, the Euclidean upper bound
   `PaperLib.Optimization.hoffmanConstant_l2_le_maximal_inv_minSingularValue`, and the uniform
   $\ell_\infty$ upper bound
   `PaperLib.Optimization.hoffmanConstant_linf_le_sqrt_card_maximal_inv_minSingularValue`.
3. **Concrete sharpness witnesses**: the `2 × 2` orthogonal-row matrix
   `PaperLib.Optimization.orthRowsTwoMatrix`, `PaperLib.Optimization.orthRowsTwoMatrix_ne_zero`,
   `PaperLib.Optimization.maximalFullRowRankSubmatrices_orthRowsTwoMatrix`,
   `PaperLib.Optimization.transpose_orthRowsTwoMatrix_minSingularValue`,
   `PaperLib.Optimization.hoffmanConstant_l2_orthRowsTwoMatrix`,
   `PaperLib.Optimization.hoffmanConstant_linf_orthRowsTwoMatrix`, and
   `PaperLib.Optimization.hoffmanConstant_linf_orthRowsTwoMatrix_gt_ghr_bound`.

## Main definitions

- `PaperLib.Optimization.fullRowRankSubmatrices`,
  `PaperLib.Optimization.maximalFullRowRankSubmatrices`: full-row-rank and inclusion-maximal
  full-row-rank row-index subset families.
- `PaperLib.Optimization.orthRowsTwoMatrix`: the `2 × 2` orthogonal-row sharpness witness matrix.

## Main results

- `PaperLib.Matrix.exists_norm_one_mulVec_eq_minSingularValue`,
  `PaperLib.Matrix.transpose_minSingularValue_pos_iff_rows_linearIndependent`,
  `PaperLib.Optimization.transpose_rowSubmatrix_minSingularValue_antitone`,
  `PaperLib.Optimization.transpose_rowSubmatrix_univ_minSingularValue`: unit-vector attainment,
  row linear independence characterization, and row-deletion monotonicity for
  `Matrix.minSingularValue`.
- `PaperLib.Optimization.maximalFullRowRankSubmatrices_nonempty_of_ne_zero`,
  `PaperLib.Optimization.maximalFullRowRankSubmatrices_zero`,
  `PaperLib.Optimization.hoffmanConstant_l2_le_maximal_inv_minSingularValue`,
  `PaperLib.Optimization.hoffmanConstant_linf_le_sqrt_card_maximal_inv_minSingularValue`: maximal
  full-row-rank submatrix existence and Güler–Hoffman–Rothblum $\ell_2 / \ell_\infty$ upper bounds.
- `PaperLib.Optimization.orthRowsTwoMatrix_ne_zero`,
  `PaperLib.Optimization.maximalFullRowRankSubmatrices_orthRowsTwoMatrix`,
  `PaperLib.Optimization.transpose_orthRowsTwoMatrix_minSingularValue`,
  `PaperLib.Optimization.hoffmanConstant_l2_orthRowsTwoMatrix`,
  `PaperLib.Optimization.hoffmanConstant_linf_orthRowsTwoMatrix`,
  `PaperLib.Optimization.hoffmanConstant_linf_orthRowsTwoMatrix_gt_ghr_bound`: exact $2 \times 2$
  orthogonal-row sharpness witnesses in $\ell_2$ and $\ell_\infty$.

## References

- O. Güler, A. J. Hoffman, and U. G. Rothblum, *Approximations to solutions to systems of linear
  inequalities*, SIAM Journal on Matrix Analysis and Applications **16** (1995), no. 2, 688–696,
  `doi:10.1137/s0895479892237744`.
- A. J. Hoffman, *On approximate solutions of systems of linear inequalities*, Journal of Research
  of the National Bureau of Standards **49** (1952), 263–265, `doi:10.6028/jres.049.027`.
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, 2012, `doi:10.56021/9781421407944`.
-/

public section

noncomputable section

open Metric Set
open scoped Matrix RealInnerProductSpace

namespace PaperLib.Matrix

/-- For any matrix `A : Matrix m n 𝕜` on a nonempty finite column index type `n`, there exists a
Euclidean unit vector `x : n → 𝕜` attaining `‖WithLp.toLp 2 (A *ᵥ x)‖ = A.minSingularValue`. -/
theorem exists_norm_one_mulVec_eq_minSingularValue {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n] (A : Matrix m n 𝕜) :
    ∃ x : n → 𝕜, ‖WithLp.toLp 2 x‖ = 1 ∧
      ‖WithLp.toLp 2 (A *ᵥ x)‖ = A.minSingularValue := by
  have hlt : Fintype.card n - 1 < Module.finrank 𝕜 (EuclideanSpace 𝕜 n) := by
    rw [finrank_euclideanSpace]
    exact Nat.sub_lt Fintype.card_pos Nat.one_pos
  let k : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) := ⟨Fintype.card n - 1, hlt⟩
  let u : EuclideanSpace 𝕜 n := A.toEuclideanLin.rightSingularBasis k
  have hu_norm : ‖WithLp.toLp 2 u.ofLp‖ = 1 := A.toEuclideanLin.rightSingularBasis.orthonormal.1 k
  refine ⟨u.ofLp, hu_norm, ?_⟩
  have hnorm := A.toEuclideanLin.norm_apply_rightSingularBasis k
  rw [Matrix.toLpLin_apply] at hnorm
  exact hnorm.trans (A.minSingularValue_def).symm

/-- For any real matrix `B : Matrix p q ℝ`, strict positivity `0 < (Bᵀ).minSingularValue` holds if
and only if `p` is nonempty and the rows of `B` are linearly independent over `ℝ`. -/
theorem transpose_minSingularValue_pos_iff_rows_linearIndependent {p q : Type*}
    [Fintype p] [Fintype q] [DecidableEq p] (B : Matrix p q ℝ) :
    0 < (Bᵀ).minSingularValue ↔ Nonempty p ∧ LinearIndependent ℝ (fun i : p ↦ B i) := by
  rw [(Bᵀ).minSingularValue_pos_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hinj g hg i
    have hmul : Bᵀ *ᵥ g = 0 := by
      ext j
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hg j
    have heq : (Bᵀ).toEuclideanLin (WithLp.toLp 2 g) = (Bᵀ).toEuclideanLin 0 := by
      rw [map_zero, Matrix.toLpLin_apply, WithLp.ofLp_toLp, hmul, WithLp.toLp_zero]
    exact congrFun (congrArg WithLp.ofLp (hinj heq)) i
  · intro hli u₁ u₂ hu
    have hsub : (Bᵀ).toEuclideanLin (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
    rw [Matrix.toLpLin_apply] at hsub
    have hmul : Bᵀ *ᵥ (u₁ - u₂).ofLp = 0 := by simpa using congrArg WithLp.ofLp hsub
    have hcomb : ∑ i : p, (u₁ - u₂).ofLp i • B i = 0 := by
      ext j
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hmul j
    have hzero := hli (u₁ - u₂).ofLp hcomb
    exact sub_eq_zero.mp ((WithLp.ofLp_injective 2) (funext hzero))

end PaperLib.Matrix

namespace PaperLib.Optimization

/-! ### 1. Row-submatrix singular-value monotonicity -/

section SubmatrixSingularValue

/-- **Row-submatrix singular-value monotonicity.** For any nonempty row subset `I ⊆ J ⊆ Fin m` of
`A : Matrix (Fin m) (Fin n) ℝ`,
`((rowSubmatrix A J)ᵀ).minSingularValue ≤ ((rowSubmatrix A I)ᵀ).minSingularValue`. -/
theorem transpose_rowSubmatrix_minSingularValue_antitone {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {I J : Finset (Fin m)} (hIJ : I ⊆ J) (hIne : I.Nonempty) :
    ((rowSubmatrix A J)ᵀ).minSingularValue ≤ ((rowSubmatrix A I)ᵀ).minSingularValue := by
  have : Nonempty I := hIne.to_subtype
  obtain ⟨w₀, hw₀_norm, hw₀_eq⟩ :=
    PaperLib.Matrix.exists_norm_one_mulVec_eq_minSingularValue ((rowSubmatrix A I)ᵀ)
  let wExt : J → ℝ := fun j ↦ if hj : j.1 ∈ I then w₀ ⟨j.1, hj⟩ else 0
  have hwExt_norm : ‖WithLp.toLp 2 wExt‖ = 1 := by
    rw [← hw₀_norm]
    have hsq : ‖WithLp.toLp 2 wExt‖ ^ 2 = ‖WithLp.toLp 2 w₀‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      have h1 : ∑ j : J, (WithLp.toLp 2 wExt j) ^ 2 =
          ∑ j ∈ J, (if hj : j ∈ I then w₀ ⟨j, hj⟩ else 0) ^ 2 :=
        Finset.sum_coe_sort J (fun j ↦ (if hj : j ∈ I then w₀ ⟨j, hj⟩ else 0) ^ 2)
      have h2 : ∑ j ∈ J, (if hj : j ∈ I then w₀ ⟨j, hj⟩ else 0) ^ 2 =
          ∑ i ∈ I, (if hi : i ∈ I then w₀ ⟨i, hi⟩ else 0) ^ 2 :=
        (Finset.sum_subset hIJ fun j _ hj ↦ by simp [hj]).symm
      have h3 : ∑ i ∈ I, (if hi : i ∈ I then w₀ ⟨i, hi⟩ else 0) ^ 2 =
          ∑ i : I, (WithLp.toLp 2 w₀ i) ^ 2 := by
        rw [← Finset.sum_coe_sort I (fun i ↦ (if hi : i ∈ I then w₀ ⟨i, hi⟩ else 0) ^ 2)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (if hi : i.1 ∈ I then w₀ ⟨i.1, hi⟩ else 0) ^ 2 = (w₀ i) ^ 2
        split_ifs with h
        · rfl
        · exact absurd i.2 h
      exact h1.trans (h2.trans h3)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact hsq
  have hmul_eq : (rowSubmatrix A J)ᵀ *ᵥ wExt = (rowSubmatrix A I)ᵀ *ᵥ w₀ := by
    rw [transpose_rowSubmatrix_mulVec, transpose_rowSubmatrix_mulVec]
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsum_J : ∑ j : J, wExt j * A j.1 k =
        ∑ j ∈ J, (if hj : j ∈ I then w₀ ⟨j, hj⟩ else 0) * A j k :=
      Finset.sum_coe_sort J (fun j ↦ (if hj : j ∈ I then w₀ ⟨j, hj⟩ else 0) * A j k)
    have hsum_sub : ∑ j ∈ J, (if hj : j ∈ I then w₀ ⟨j, hj⟩ else 0) * A j k =
        ∑ i ∈ I, (if hi : i ∈ I then w₀ ⟨i, hi⟩ else 0) * A i k :=
      (Finset.sum_subset hIJ fun j _ hj ↦ by simp [hj]).symm
    have hsum_I : ∑ i ∈ I, (if hi : i ∈ I then w₀ ⟨i, hi⟩ else 0) * A i k =
        ∑ i : I, w₀ i * A i.1 k := by
      rw [← Finset.sum_coe_sort I (fun i ↦ (if hi : i ∈ I then w₀ ⟨i, hi⟩ else 0) * A i k)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · rfl
      · exact absurd i.2 h
    exact hsum_J.trans (hsum_sub.trans hsum_I)
  have hle_min := ((rowSubmatrix A J)ᵀ).minSingularValue_mul_norm_le (WithLp.toLp 2 wExt)
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, hwExt_norm, mul_one, hmul_eq, hw₀_eq] at hle_min
  exact hle_min

/-- Restricting to `Finset.univ` preserves the row-space smallest singular value
`((rowSubmatrix A Finset.univ)ᵀ).minSingularValue = (Aᵀ).minSingularValue`. -/
@[simp]
theorem transpose_rowSubmatrix_univ_minSingularValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ((rowSubmatrix A Finset.univ)ᵀ).minSingularValue = (Aᵀ).minSingularValue := by
  by_cases hm : Nonempty (Fin m)
  · have : Nonempty (Fin m) := hm
    obtain ⟨i₀⟩ := hm
    have : Nonempty (Finset.univ : Finset (Fin m)) := ⟨⟨i₀, Finset.mem_univ i₀⟩⟩
    let eqv : (Finset.univ : Finset (Fin m)) ≃ Fin m :=
      { toFun := Subtype.val
        invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    obtain ⟨w₁, hw₁_norm, hw₁_eq⟩ :=
      PaperLib.Matrix.exists_norm_one_mulVec_eq_minSingularValue ((rowSubmatrix A Finset.univ)ᵀ)
    let w₁' : Fin m → ℝ := fun i ↦ w₁ (eqv.symm i)
    have hw₁'_norm : ‖WithLp.toLp 2 w₁'‖ = 1 := by
      rw [← hw₁_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp [w₁', eqv]
    have hmul₁ : (rowSubmatrix A Finset.univ)ᵀ *ᵥ w₁ = Aᵀ *ᵥ w₁' := by
      ext k
      simp [Matrix.mulVec, dotProduct, w₁', eqv]
    have hmin₁ : (Aᵀ).minSingularValue ≤ ((rowSubmatrix A Finset.univ)ᵀ).minSingularValue := by
      have h := (Aᵀ).minSingularValue_mul_norm_le (WithLp.toLp 2 w₁')
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, hw₁'_norm, mul_one, ← hmul₁, hw₁_eq] at h
      exact h
    obtain ⟨w₂, hw₂_norm, hw₂_eq⟩ := PaperLib.Matrix.exists_norm_one_mulVec_eq_minSingularValue (Aᵀ)
    let w₂' : ↥(Finset.univ : Finset (Fin m)) → ℝ := fun j ↦ w₂ j.1
    have hw₂'_norm : ‖WithLp.toLp 2 w₂'‖ = 1 := by
      rw [← hw₂_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp [w₂']
    have hmul₂ : Aᵀ *ᵥ w₂ = (rowSubmatrix A Finset.univ)ᵀ *ᵥ w₂' := by
      ext k
      simp [Matrix.mulVec, dotProduct, w₂']
    have hmin₂ : ((rowSubmatrix A Finset.univ)ᵀ).minSingularValue ≤ (Aᵀ).minSingularValue := by
      have h := ((rowSubmatrix A Finset.univ)ᵀ).minSingularValue_mul_norm_le (WithLp.toLp 2 w₂')
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, hw₂'_norm, mul_one, ← hmul₂, hw₂_eq] at h
      exact h
    exact le_antisymm hmin₂ hmin₁
  · have : IsEmpty (Fin m) := not_nonempty_iff.mp hm
    have : IsEmpty (Finset.univ : Finset (Fin m)) := ⟨fun j ↦ isEmptyElim j.1⟩
    rw [Matrix.minSingularValue_of_isEmpty, Matrix.minSingularValue_of_isEmpty]

end SubmatrixSingularValue

/-! ### 2. Maximal row-independent submatrices and Güler–Hoffman–Rothblum bounds -/

section GulerHoffmanRothblum

/-- Family `D(A)` of all nonempty row-linearly-independent subsets `I : Finset (Fin m)` of
`A : Matrix (Fin m) (Fin n) ℝ`. -/
def fullRowRankSubmatrices {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.filter fun I : Finset (Fin m) ↦
    I.Nonempty ∧ LinearIndependent ℝ (fun i : I ↦ A i.1)

/-- Definitional equality for `PaperLib.Optimization.fullRowRankSubmatrices`. -/
lemma fullRowRankSubmatrices_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    fullRowRankSubmatrices A = by
      classical
      exact Finset.univ.filter fun I : Finset (Fin m) ↦
        I.Nonempty ∧ LinearIndependent ℝ (fun i : I ↦ A i.1) := by
  rfl

/-- Membership characterization for `PaperLib.Optimization.fullRowRankSubmatrices`. -/
@[simp, grind =]
lemma mem_fullRowRankSubmatrices_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {I : Finset (Fin m)} :
    I ∈ fullRowRankSubmatrices A ↔ I.Nonempty ∧ LinearIndependent ℝ (fun i : I ↦ A i.1) := by
  classical
  rw [fullRowRankSubmatrices_def]
  simp

/-- Family `D*(A)` of inclusion-maximal nonempty row-linearly-independent subsets
`J : Finset (Fin m)` of `A : Matrix (Fin m) (Fin n) ℝ`. -/
def maximalFullRowRankSubmatrices {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Finset (Finset (Fin m)) := by
  classical
  exact (fullRowRankSubmatrices A).filter fun J : Finset (Fin m) ↦
    ∀ K ∈ fullRowRankSubmatrices A, J ⊆ K → K = J

/-- Definitional equality for `PaperLib.Optimization.maximalFullRowRankSubmatrices`. -/
lemma maximalFullRowRankSubmatrices_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    maximalFullRowRankSubmatrices A = by
      classical
      exact (fullRowRankSubmatrices A).filter fun J : Finset (Fin m) ↦
        ∀ K ∈ fullRowRankSubmatrices A, J ⊆ K → K = J := by
  rfl

/-- Membership characterization for `PaperLib.Optimization.maximalFullRowRankSubmatrices`. -/
@[grind =]
lemma mem_maximalFullRowRankSubmatrices_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {J : Finset (Fin m)} :
    J ∈ maximalFullRowRankSubmatrices A ↔
      J ∈ fullRowRankSubmatrices A ∧ ∀ K ∈ fullRowRankSubmatrices A, J ⊆ K → K = J := by
  classical
  rw [maximalFullRowRankSubmatrices_def]
  simp

/-- Every element `I ∈ fullRowRankSubmatrices A` is contained in some inclusion-maximal element
`J ∈ maximalFullRowRankSubmatrices A`. -/
theorem exists_mem_maximalFullRowRankSubmatrices_subset {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {I : Finset (Fin m)}
    (hI : I ∈ fullRowRankSubmatrices A) :
    ∃ J ∈ maximalFullRowRankSubmatrices A, I ⊆ J := by
  classical
  let S : Finset (Finset (Fin m)) := (fullRowRankSubmatrices A).filter fun K ↦ I ⊆ K
  have hSne : S.Nonempty := ⟨I, Finset.mem_filter.mpr ⟨hI, Finset.Subset.rfl⟩⟩
  obtain ⟨J, hJS, hJmax⟩ := Finset.exists_max_image S Finset.card hSne
  have hJ_mem : J ∈ fullRowRankSubmatrices A := (Finset.mem_filter.mp hJS).1
  have hIJ : I ⊆ J := (Finset.mem_filter.mp hJS).2
  refine ⟨J, mem_maximalFullRowRankSubmatrices_iff.mpr ⟨hJ_mem, fun K hK hJK ↦ ?_⟩, hIJ⟩
  have hKS : K ∈ S := Finset.mem_filter.mpr ⟨hK, hIJ.trans hJK⟩
  exact (Finset.eq_of_subset_of_card_le hJK (hJmax K hKS)).symm

/-- For any nonzero matrix `A : Matrix (Fin m) (Fin n) ℝ`, the family
`maximalFullRowRankSubmatrices A` is nonempty. -/
theorem maximalFullRowRankSubmatrices_nonempty_of_ne_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) :
    (maximalFullRowRankSubmatrices A).Nonempty := by
  have hrow : ∃ i : Fin m, A i ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hA
    ext i j
    exact congrFun (hnone i) j
  obtain ⟨i, hi⟩ := hrow
  have hli : LinearIndependent ℝ (fun j : ({i} : Finset (Fin m)) ↦ A j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hj : j = ⟨i, Finset.mem_singleton_self i⟩ := Subtype.ext (Finset.mem_singleton.mp j.2)
    subst hj
    have hsum : g ⟨i, Finset.mem_singleton_self i⟩ • A i = 0 := by
      have huniv :
          (Finset.univ : Finset ({i} : Finset (Fin m))) = {⟨i, Finset.mem_singleton_self i⟩} := by
        ext x
        exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp x.2)),
          fun _ ↦ Finset.mem_univ x⟩
      rw [← hg, ← Finset.sum_singleton (fun x : ({i} : Finset (Fin m)) ↦ g x • A x.1)
        ⟨i, Finset.mem_singleton_self i⟩, ← huniv]
    exact (smul_eq_zero.mp hsum).resolve_right hi
  have hsing : ({i} : Finset (Fin m)) ∈ fullRowRankSubmatrices A :=
    mem_fullRowRankSubmatrices_iff.mpr ⟨Finset.singleton_nonempty i, hli⟩
  obtain ⟨J, hJ, -⟩ := exists_mem_maximalFullRowRankSubmatrices_subset hsing
  exact ⟨J, hJ⟩

/-- For the zero matrix `0 : Matrix (Fin m) (Fin n) ℝ`, the maximal row-independent family
`maximalFullRowRankSubmatrices 0` is empty. -/
@[simp]
theorem maximalFullRowRankSubmatrices_zero (m n : ℕ) :
    maximalFullRowRankSubmatrices (0 : Matrix (Fin m) (Fin n) ℝ) = ∅ := by
  ext J
  simp only [mem_maximalFullRowRankSubmatrices_iff, mem_fullRowRankSubmatrices_iff,
    Finset.notMem_empty, iff_false, not_and]
  intro hJne _
  obtain ⟨⟨i, hi⟩, hli₀⟩ := hJne
  exact hli₀.ne_zero (⟨i, hi⟩ : J) rfl

private lemma exists_ghr_certificate_of_dist_pos {m n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (eX : (Fin n → ℝ) ≃ₗ[ℝ] X)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (Matrix.matrixPolyhedron A b).Nonempty) (u : Fin n → ℝ)
    (hr : 0 < pointPolyhedronDist eX (Matrix.matrixPolyhedron A b) u) :
    ∃ (I : Finset (Fin m)) (μ : I → ℝ),
      I ∈ fullRowRankSubmatrices A ∧
      (∀ i : I, 0 ≤ μ i) ∧
      0 < dotProduct μ (fun i : I ↦ (A *ᵥ u - b) i.1) ∧
      pointPolyhedronDist eX (Matrix.matrixPolyhedron A b) u *
        vecDualNorm eX ((rowSubmatrix A I)ᵀ *ᵥ μ) ≤
          dotProduct μ (fun i : I ↦ (A *ᵥ u - b) i.1) := by
  classical
  let r : ℝ := pointPolyhedronDist eX (Matrix.matrixPolyhedron A b) u
  let φX : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let eC : (Fin n → ℝ) ≃L[ℝ] X := eX.toContinuousLinearEquiv
  let φC : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := φX.toContinuousLinearEquiv
  have hinner_eq (i : Fin m) (x : Fin n → ℝ) : ⟪φX (A i), φX x⟫ = (A *ᵥ x) i := by
    rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  let U : Set (EuclideanSpace ℝ (Fin n)) := {z | ‖eX (u - φX.symm z)‖ < r}
  let P_E : Set (EuclideanSpace ℝ (Fin n)) := {z | ∀ i : Fin m, ⟪φX (A i), z⟫ ≤ b i}
  have hU_conv : Convex ℝ U := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, U] at hz₁ hz₂ ⊢
    have hlin : u - φX.symm (a • z₁ + b • z₂) =
        a • (u - φX.symm z₁) + b • (u - φX.symm z₂) := by
      calc u - φX.symm (a • z₁ + b • z₂)
          = (a + b) • u - (a • φX.symm z₁ + b • φX.symm z₂) := by
              rw [hab, one_smul, map_add, map_smul, map_smul]
        _ = a • (u - φX.symm z₁) + b • (u - φX.symm z₂) := by
              rw [add_smul, smul_sub, smul_sub]; abel
    rw [hlin, map_add, map_smul, map_smul]
    calc ‖a • eX (u - φX.symm z₁) + b • eX (u - φX.symm z₂)‖
        ≤ ‖a • eX (u - φX.symm z₁)‖ + ‖b • eX (u - φX.symm z₂)‖ := norm_add_le _ _
      _ = a * ‖eX (u - φX.symm z₁)‖ + b * ‖eX (u - φX.symm z₂)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * r + b * r := by
          rcases ha.eq_or_lt with rfl | ha_pos
          · rw [zero_add] at hab; subst hab; simpa using hz₂
          · rcases hb.eq_or_lt with rfl | hb_pos
            · rw [add_zero] at hab; subst hab; simpa using hz₁
            · exact add_lt_add (mul_lt_mul_of_pos_left hz₁ ha_pos)
                (mul_lt_mul_of_pos_left hz₂ hb_pos)
      _ = r := by linear_combination r * hab
  have hU_open : IsOpen U := by
    have heq : U = {z : EuclideanSpace ℝ (Fin n) | ‖eC (u - φC.symm z)‖ < r} := rfl
    rw [heq]
    exact isOpen_lt (by fun_prop) continuous_const
  have hPE_conv : Convex ℝ P_E :=
    (TauCeti.isConvexPolyhedron_halfspaceInter (fun i ↦ φX (A i)) b).convex
  have hdisj : Disjoint U P_E := by
    rw [Set.disjoint_left]
    intro z hzU hzP
    have hxP : φX.symm z ∈ Matrix.matrixPolyhedron A b := fun i ↦ by
      have := hzP i
      rwa [← φX.apply_symm_apply z, hinner_eq] at this
    exact not_lt_of_ge (pointPolyhedronDist_le eX hxP u) hzU
  obtain ⟨f, u_sep, hfU, hfP⟩ := geometric_hahn_banach_open hU_conv hU_open hPE_conv hdisj
  let w_E : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
  have hf_eq (z : EuclideanSpace ℝ (Fin n)) : f z = ⟪w_E, z⟫ := by simp [w_E]
  let w : Fin n → ℝ := φX.symm w_E
  have hw_dot (ξ : Fin n → ℝ) : dotProduct w ξ = ⟪w_E, φX ξ⟫ := by
    have hw_eq : φX w = w_E := φX.apply_symm_apply w_E
    rw [← hw_eq, PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  obtain ⟨xStar, hxStar, hxStar_dist⟩ :=
    exists_nearest_mem_of_isClosed eX (Matrix.isClosed_matrixPolyhedron A b) hne u
  let zStar : EuclideanSpace ℝ (Fin n) := φX xStar
  have hzStar_P : zStar ∈ P_E := fun i ↦ by rw [hinner_eq]; exact hxStar i
  have hf_le : ∀ z : EuclideanSpace ℝ (Fin n), ‖eX (u - φX.symm z)‖ ≤ r → f z ≤ u_sep := by
    intro z hz
    by_contra hgt
    push Not at hgt
    let ε : ℝ := f z - u_sep
    have hε : 0 < ε := sub_pos.mpr hgt
    let y : EuclideanSpace ℝ (Fin n) := z - φX u
    have hfz : f z = f (φX u) + f y := by
      have : z = φX u + y := by simp [y]
      rw [this, map_add]
    obtain ⟨k, hk⟩ := exists_nat_gt (|f y| / ε)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    let t : ℝ := (k : ℝ) / ((k : ℝ) + 1)
    have ht_nonneg : 0 ≤ t := div_nonneg (Nat.cast_nonneg k) hk1_pos.le
    have ht_lt : t < 1 := (div_lt_one hk1_pos).mpr (by linarith)
    let zt : EuclideanSpace ℝ (Fin n) := φX u + t • y
    have hzt_mem : zt ∈ U := by
      simp only [Set.mem_ofPred_eq, U]
      have hsub : u - φX.symm zt = t • (u - φX.symm z) := by
        simp only [zt, y, map_add, map_sub, map_smul, φX.symm_apply_apply]
        rw [smul_sub, smul_sub]; abel
      rw [hsub, map_smul, norm_smul, Real.norm_of_nonneg ht_nonneg]
      calc t * ‖eX (u - φX.symm z)‖ ≤ t * r := mul_le_mul_of_nonneg_left hz ht_nonneg
        _ < 1 * r := mul_lt_mul_of_pos_right ht_lt hr
        _ = r := one_mul r
    have hft : f zt < u_sep := hfU zt hzt_mem
    have hft_eq : f zt = f (φX u) + t * f y := by simp [zt]
    have h1t : 1 - t = 1 / ((k : ℝ) + 1) := by dsimp only [t]; field_simp [hk1_pos.ne']; ring
    have hprod_le : (1 / ((k : ℝ) + 1)) * f y ≤ |f y| / ((k : ℝ) + 1) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (le_abs_self _) hk1_pos.le
    have hdiv_lt : |f y| / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hk1_pos]
      have hk' : |f y| < ↑k * ε := (div_lt_iff₀ hε).mp hk
      nlinarith
    have hcomb : ε < (1 - t) * f y := by linarith [hft_eq, hfz]
    rw [h1t] at hcomb
    linarith [hcomb, hprod_le, hdiv_lt]
  have hf_zStar : f zStar = u_sep :=
    le_antisymm (hf_le zStar (by simpa [zStar] using hxStar_dist.le)) (hfP zStar hzStar_P)
  have hu_mem : φX u ∈ U := by
    simp only [Set.mem_ofPred_eq, U, φX.symm_apply_apply, sub_self, map_zero, norm_zero]
    exact hr
  have hw_pos : 0 < dotProduct w (xStar - u) := by
    have hlt : f (φX u) < f zStar := by rw [hf_zStar]; exact hfU (φX u) hu_mem
    have hdiff : f zStar - f (φX u) = dotProduct w (xStar - u) := by
      rw [hf_eq, hf_eq, ← inner_sub_right, ← map_sub, hw_dot]
    linarith
  have hdual_le : r * vecDualNorm eX w ≤ dotProduct w (xStar - u) := by
    rw [← le_div_iff₀' hr, vecDualNorm_def]
    refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    let zξ : EuclideanSpace ℝ (Fin n) := φX u + r • φX ξ
    have hzξ_le : ‖eX (u - φX.symm zξ)‖ ≤ r := by
      have hsub : u - φX.symm zξ = -(r • ξ) := by
        simp only [zξ, map_add, map_smul, φX.symm_apply_apply]; abel
      rw [hsub, map_neg, norm_neg, map_smul, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le hξ
    have hfzξ : f zξ ≤ u_sep := hf_le zξ hzξ_le
    have hfzξ_eq : f zξ = f (φX u) + r * f (φX ξ) := by simp [zξ]
    have hdiff : f zStar - f (φX u) = dotProduct w (xStar - u) := by
      rw [hf_eq, hf_eq, ← inner_sub_right, ← map_sub, hw_dot]
    have hξ_eq : f (φX ξ) = dotProduct w ξ := by rw [hf_eq, hw_dot]
    rw [hξ_eq] at hfzξ_eq
    rw [le_div_iff₀' hr]
    linarith [hf_zStar, hfzξ_eq, hdiff]
  obtain ⟨c₀, hc₀_nonneg, hc₀_inact, hv_sum⟩ :=
    TauCeti.mem_active_cone_of_forall_inner_le_zero (fun i ↦ φX (A i)) b
      (fun i ↦ by rw [hinner_eq]; exact hxStar i)
      (fun z hz ↦ by
        rw [inner_neg_left, neg_nonpos, inner_sub_right, ← hf_eq, ← hf_eq, hf_zStar]
        exact sub_nonneg.mpr (hfP z hz))
  obtain ⟨I, μ_full, hI_li_E, hμ_nonneg, hμ_notMem, hμ_supp, hvμ⟩ :=
    TauCeti.exists_linearIndependent_nonneg_sum_eq hc₀_nonneg hv_sum
  have hI_li : LinearIndependent ℝ (fun i : I ↦ A i.1) := by
    rw [Fintype.linearIndependent_iff] at hI_li_E ⊢
    intro g hg
    apply hI_li_E g
    have hmap : φX (∑ i : I, g i • A i.1) = 0 := by rw [hg, map_zero]
    simpa [map_sum, map_smul] using hmap
  let μ : I → ℝ := fun i ↦ μ_full i.1
  have hAv_eq : (rowSubmatrix A I)ᵀ *ᵥ μ = Aᵀ *ᵥ μ_full := by
    rw [transpose_rowSubmatrix_mulVec, Finset.sum_coe_sort I (fun i ↦ μ_full i • A i)]
    have hsum_all : ∑ i ∈ I, μ_full i • A i = ∑ i : Fin m, μ_full i • A i :=
      Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [hμ_notMem i hi]
    rw [hsum_all]
    ext k
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hw_eq_neg : w = -((rowSubmatrix A I)ᵀ *ᵥ μ) := by
    have hsymm := congrArg φX.symm hvμ
    simp only [map_neg, map_sum, map_smul, φX.symm_apply_apply] at hsymm
    have hsum_I : ∑ i ∈ I, μ_full i • A i = (rowSubmatrix A I)ᵀ *ᵥ μ := by
      rw [transpose_rowSubmatrix_mulVec, Finset.sum_coe_sort I (fun i ↦ μ_full i • A i)]
    rw [hsum_I] at hsymm
    exact neg_eq_iff_eq_neg.mp hsymm
  have hcomp_sum : dotProduct w (xStar - u) = dotProduct μ (fun i : I ↦ (A *ᵥ u - b) i.1) := by
    rw [hw_eq_neg, hAv_eq, neg_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    have hsub : -(μ_full ⬝ᵥ (A *ᵥ (xStar - u))) =
        ∑ i : Fin m, μ_full i * ((A *ᵥ u) i - (A *ᵥ xStar) i) := by
      rw [dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec_sub, Pi.sub_apply]
      ring
    rw [hsub]
    have hterm (i : Fin m) :
        μ_full i * ((A *ᵥ u) i - (A *ᵥ xStar) i) = μ_full i * ((A *ᵥ u) i - b i) := by
      rcases (hxStar i).eq_or_lt with heq | hlt
      · rw [heq]
      · have hc0 : c₀ i = 0 := hc₀_inact i (by rwa [hinner_eq])
        simp [hμ_supp i hc0]
    simp_rw [hterm]
    have hsum_I : ∑ i : Fin m, μ_full i * ((A *ᵥ u) i - b i) =
        ∑ i ∈ I, μ_full i * ((A *ᵥ u) i - b i) :=
      (Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [hμ_notMem i hi]).symm
    rw [hsum_I, ← Finset.sum_coe_sort I (fun i ↦ μ_full i * ((A *ᵥ u) i - b i))]
    rfl
  have hpos_dot : 0 < dotProduct μ (fun i : I ↦ (A *ᵥ u - b) i.1) := by rwa [← hcomp_sum]
  have hIne : I.Nonempty := by
    by_contra hnot
    rw [Finset.not_nonempty_iff_eq_empty] at hnot
    have hzero : dotProduct μ (fun i : I ↦ (A *ᵥ u - b) i.1) = 0 := by
      have : IsEmpty I := ⟨fun i ↦ by
        have hi : i.1 ∈ (∅ : Finset (Fin m)) := hnot ▸ i.2
        exact Finset.notMem_empty _ hi⟩
      simp [dotProduct]
    linarith
  refine ⟨I, μ, mem_fullRowRankSubmatrices_iff.mpr ⟨hIne, hI_li⟩, fun i ↦ hμ_nonneg i.1,
    hpos_dot, ?_⟩
  change r * vecDualNorm eX ((rowSubmatrix A I)ᵀ *ᵥ μ) ≤
    dotProduct μ (fun i : I ↦ (A *ᵥ u - b) i.1)
  rw [← hcomp_sum, ← vecDualNorm_neg eX ((rowSubmatrix A I)ᵀ *ᵥ μ), ← hw_eq_neg]
  exact hdual_le

private lemma vecDualNorm_withLp_two_eq {n : ℕ} (w : Fin n → ℝ) :
    vecDualNorm (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm w = ‖WithLp.toLp 2 w‖ := by
  let φ : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have hcs (x : Fin n → ℝ) : dotProduct w x ≤ ‖WithLp.toLp 2 w‖ * ‖φ x‖ := by
    have hdot : dotProduct w x = ⟪WithLp.toLp 2 w, WithLp.toLp 2 x⟫ := by
      rw [PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hdot]
    exact real_inner_le_norm (WithLp.toLp 2 w) (WithLp.toLp 2 x)
  refine le_antisymm ?_ ?_
  · rw [vecDualNorm_def]
    refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hcs x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  · rcases (norm_nonneg (WithLp.toLp 2 w)).eq_or_lt with h0 | hpos
    · rw [← h0]; exact vecDualNorm_nonneg φ w
    · let x : Fin n → ℝ := ‖WithLp.toLp 2 w‖⁻¹ • w
      have hx : ‖φ x‖ ≤ 1 := by
        have hfx : φ x = ‖WithLp.toLp 2 w‖⁻¹ • WithLp.toLp 2 w := rfl
        rw [hfx, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      have hdot : dotProduct w x = ‖WithLp.toLp 2 w‖ := by
        have h1 : dotProduct w x = ‖WithLp.toLp 2 w‖⁻¹ * dotProduct w w :=
          dotProduct_smul _ w w
        have hww : dotProduct w w = ‖WithLp.toLp 2 w‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [sq]
        rw [h1, hww, sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      rw [← hdot, vecDualNorm_def]
      exact le_csSup ⟨‖WithLp.toLp 2 w‖, by
        rintro _ ⟨y, hy, rfl⟩
        exact (hcs y).trans (mul_le_of_le_one_right (norm_nonneg _) hy)⟩ ⟨x, hx, rfl⟩

private lemma vecDualNorm_refl_eq_sum_abs {n : ℕ} (w : Fin n → ℝ) :
    vecDualNorm (LinearEquiv.refl ℝ (Fin n → ℝ)) w = ∑ i : Fin n, |w i| := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.refl ℝ (Fin n → ℝ)
  have hle_sum (x : Fin n → ℝ) (hx : ‖e x‖ ≤ 1) : dotProduct w x ≤ ∑ i : Fin n, |w i| := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxi : |x i| ≤ 1 := by
      have h1 : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
      rw [Real.norm_eq_abs] at h1
      exact h1.trans hx
    calc w i * x i ≤ |w i * x i| := le_abs_self _
      _ = |w i| * |x i| := abs_mul _ _
      _ ≤ |w i| * 1 := mul_le_mul_of_nonneg_left hxi (abs_nonneg _)
      _ = |w i| := mul_one _
  refine le_antisymm ?_ ?_
  · rw [vecDualNorm_def]
    refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hle_sum x hx
  · let s : Fin n → ℝ := fun i ↦ if 0 ≤ w i then 1 else -1
    have hs : ‖e s‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      dsimp only [e, LinearEquiv.refl_apply, s]
      split_ifs <;> simp
    have hdot : dotProduct w s = ∑ i : Fin n, |w i| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [s]
      split_ifs with hi
      · rw [mul_one, abs_of_nonneg hi]
      · push Not at hi
        rw [mul_neg_one, abs_of_neg hi]
    rw [← hdot, vecDualNorm_def]
    exact le_csSup ⟨∑ i : Fin n, |w i|, by
      rintro _ ⟨x, hx, rfl⟩
      exact hle_sum x hx⟩ ⟨s, hs, rfl⟩

private lemma rowSubmatrix_rows_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m)) :
    (fun i : I ↦ rowSubmatrix A I i) = fun i : I ↦ A i.1 := by
  ext i k; simp

/-- **Güler–Hoffman–Rothblum (1995) $\ell_2$ singular-value upper bound.** For any nonzero matrix
`A : Matrix (Fin m) (Fin n) ℝ`, the Euclidean Hoffman constant `H₂(A)` is bounded above by
`max_{J ∈ D*(A)} 1 / ((rowSubmatrix A J)ᵀ).minSingularValue`. -/
theorem hoffmanConstant_l2_le_maximal_inv_minSingularValue {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) :
    hoffmanConstant (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm A ≤
      (maximalFullRowRankSubmatrices A).sup'
        (maximalFullRowRankSubmatrices_nonempty_of_ne_zero A hA)
        fun J ↦ 1 / ((rowSubmatrix A J)ᵀ).minSingularValue := by
  let φX : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let φY : (Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
  let hDne := maximalFullRowRankSubmatrices_nonempty_of_ne_zero A hA
  let M : ℝ := (maximalFullRowRankSubmatrices A).sup' hDne
    fun J ↦ 1 / ((rowSubmatrix A J)ᵀ).minSingularValue
  have hM0 : 0 ≤ M := by
    obtain ⟨J₀, hJ₀⟩ := hDne
    exact le_trans (one_div_nonneg.mpr (Matrix.minSingularValue_nonneg _))
      (Finset.le_sup' (fun J ↦ 1 / ((rowSubmatrix A J)ᵀ).minSingularValue) hJ₀)
  refine hoffmanConstant_le_of_forall φX φY A hM0 fun b hne u ↦ ?_
  let r : ℝ := pointPolyhedronDist φX (Matrix.matrixPolyhedron A b) u
  rcases (pointPolyhedronDist_nonneg φX (Matrix.matrixPolyhedron A b) u).eq_or_lt with
    hr0 | hr_pos
  · rw [← hr0]; exact mul_nonneg hM0 (norm_nonneg _)
  · obtain ⟨I, μ, hI_mem, hμ0, hpos_dot, hcert⟩ :=
      exists_ghr_certificate_of_dist_pos φX A b hne u hr_pos
    obtain ⟨hIne, hIli⟩ := mem_fullRowRankSubmatrices_iff.mp hI_mem
    have hσI_pos : 0 < ((rowSubmatrix A I)ᵀ).minSingularValue :=
      (PaperLib.Matrix.transpose_minSingularValue_pos_iff_rows_linearIndependent
        (rowSubmatrix A I)).mpr
        ⟨hIne.to_subtype, (rowSubmatrix_rows_eq A I).symm ▸ hIli⟩
    have hμ_ne : μ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_dotProduct] at hpos_dot
      exact lt_irrefl 0 hpos_dot
    have hμ_norm_pos : 0 < ‖WithLp.toLp 2 μ‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ hμ_ne ?_
      ext i
      exact congrFun (congrArg WithLp.ofLp h0) i
    have hsv_le : ((rowSubmatrix A I)ᵀ).minSingularValue * ‖WithLp.toLp 2 μ‖ ≤
        vecDualNorm φX ((rowSubmatrix A I)ᵀ *ᵥ μ) := by
      rw [vecDualNorm_withLp_two_eq]
      have h := ((rowSubmatrix A I)ᵀ).minSingularValue_mul_norm_le (WithLp.toLp 2 μ)
      rwa [Matrix.toLpLin_apply, WithLp.ofLp_toLp] at h
    have hdot_le : dotProduct μ (fun i : I ↦ (A *ᵥ u - b) i.1) ≤
        ‖WithLp.toLp 2 μ‖ * ‖φY (posPartVec (A *ᵥ u - b))‖ := by
      have h1 : dotProduct μ (fun i : I ↦ (A *ᵥ u - b) i.1) ≤
          dotProduct μ (fun i : I ↦ posPartVec (A *ᵥ u - b) i.1) :=
        Finset.sum_le_sum fun i _ ↦ by
          dsimp only; rw [posPartVec_apply]
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hμ0 i)
      have h2 : dotProduct μ (fun i : I ↦ posPartVec (A *ᵥ u - b) i.1) ≤
          ‖WithLp.toLp 2 μ‖ *
            ‖WithLp.toLp 2 (fun i : I ↦ posPartVec (A *ᵥ u - b) i.1)‖ := by
        have hdot : dotProduct μ (fun i : I ↦ posPartVec (A *ᵥ u - b) i.1) =
            ⟪WithLp.toLp 2 μ, WithLp.toLp 2 (fun i : I ↦ posPartVec (A *ᵥ u - b) i.1)⟫ := by
          rw [PiLp.inner_apply, dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [RCLike.inner_apply, conj_trivial, mul_comm]
        rw [hdot]
        exact real_inner_le_norm _ _
      have h3 : ‖WithLp.toLp 2 (fun i : I ↦ posPartVec (A *ᵥ u - b) i.1)‖ ≤
          ‖φY (posPartVec (A *ᵥ u - b))‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt ?_
        have hsum_I : ∑ i : I, ‖posPartVec (A *ᵥ u - b) i.1‖ ^ 2 =
            ∑ i ∈ I, ‖posPartVec (A *ᵥ u - b) i‖ ^ 2 :=
          Finset.sum_coe_sort I (fun i ↦ ‖posPartVec (A *ᵥ u - b) i‖ ^ 2)
        rw [hsum_I]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)))
    have hmul_le : r * (((rowSubmatrix A I)ᵀ).minSingularValue * ‖WithLp.toLp 2 μ‖) ≤
        ‖WithLp.toLp 2 μ‖ * ‖φY (posPartVec (A *ᵥ u - b))‖ :=
      (mul_le_mul_of_nonneg_left hsv_le hr_pos.le).trans (hcert.trans hdot_le)
    have hr_le_I : r ≤ (1 / ((rowSubmatrix A I)ᵀ).minSingularValue) *
        ‖φY (posPartVec (A *ᵥ u - b))‖ := by
      have hmul' : (r * ((rowSubmatrix A I)ᵀ).minSingularValue) * ‖WithLp.toLp 2 μ‖ ≤
          ‖φY (posPartVec (A *ᵥ u - b))‖ * ‖WithLp.toLp 2 μ‖ := by linarith
      have hcancel := le_of_mul_le_mul_right hmul' hμ_norm_pos
      rw [one_div_mul_eq_div, le_div_iff₀ hσI_pos]
      exact hcancel
    obtain ⟨J, hJ_mem, hIJ⟩ := exists_mem_maximalFullRowRankSubmatrices_subset hI_mem
    obtain ⟨hJne, hJli⟩ :=
      mem_fullRowRankSubmatrices_iff.mp (mem_maximalFullRowRankSubmatrices_iff.mp hJ_mem).1
    have hσJ_pos : 0 < ((rowSubmatrix A J)ᵀ).minSingularValue :=
      (PaperLib.Matrix.transpose_minSingularValue_pos_iff_rows_linearIndependent
        (rowSubmatrix A J)).mpr
        ⟨hJne.to_subtype, (rowSubmatrix_rows_eq A J).symm ▸ hJli⟩
    have hanti : ((rowSubmatrix A J)ᵀ).minSingularValue ≤
        ((rowSubmatrix A I)ᵀ).minSingularValue :=
      transpose_rowSubmatrix_minSingularValue_antitone A hIJ hIne
    have hinv_le : 1 / ((rowSubmatrix A I)ᵀ).minSingularValue ≤
        1 / ((rowSubmatrix A J)ᵀ).minSingularValue :=
      one_div_le_one_div_of_le hσJ_pos hanti
    have hJ_le_M : 1 / ((rowSubmatrix A J)ᵀ).minSingularValue ≤ M :=
      Finset.le_sup' (fun K ↦ 1 / ((rowSubmatrix A K)ᵀ).minSingularValue) hJ_mem
    exact hr_le_I.trans (mul_le_mul_of_nonneg_right (hinv_le.trans hJ_le_M) (norm_nonneg _))

/-- **Güler–Hoffman–Rothblum (1995) $\ell_\infty$ singular-value upper bound.** For any nonzero
matrix `A : Matrix (Fin m) (Fin n) ℝ`, the $\ell_\infty$ Hoffman constant `H_∞(A)` is bounded above
by `max_{J ∈ D*(A)} Real.sqrt J.card / ((rowSubmatrix A J)ᵀ).minSingularValue`. -/
theorem hoffmanConstant_linf_le_sqrt_card_maximal_inv_minSingularValue {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) :
    hoffmanConstant (LinearEquiv.refl ℝ (Fin n → ℝ)) (LinearEquiv.refl ℝ (Fin m → ℝ)) A ≤
      (maximalFullRowRankSubmatrices A).sup'
        (maximalFullRowRankSubmatrices_nonempty_of_ne_zero A hA)
        fun J ↦ Real.sqrt (J.card : ℝ) / ((rowSubmatrix A J)ᵀ).minSingularValue := by
  let eX : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.refl ℝ (Fin n → ℝ)
  let eY : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) := LinearEquiv.refl ℝ (Fin m → ℝ)
  let hDne := maximalFullRowRankSubmatrices_nonempty_of_ne_zero A hA
  let M : ℝ := (maximalFullRowRankSubmatrices A).sup' hDne
    fun J ↦ Real.sqrt (J.card : ℝ) / ((rowSubmatrix A J)ᵀ).minSingularValue
  have hM0 : 0 ≤ M := by
    obtain ⟨J₀, hJ₀⟩ := hDne
    exact le_trans (div_nonneg (Real.sqrt_nonneg _) (Matrix.minSingularValue_nonneg _))
      (Finset.le_sup'
        (fun J ↦ Real.sqrt (J.card : ℝ) / ((rowSubmatrix A J)ᵀ).minSingularValue) hJ₀)
  refine hoffmanConstant_le_of_forall eX eY A hM0 fun b hne u ↦ ?_
  let r : ℝ := pointPolyhedronDist eX (Matrix.matrixPolyhedron A b) u
  rcases (pointPolyhedronDist_nonneg eX (Matrix.matrixPolyhedron A b) u).eq_or_lt with
    hr0 | hr_pos
  · rw [← hr0]; exact mul_nonneg hM0 (norm_nonneg _)
  · obtain ⟨I, μ, hI_mem, hμ0, hpos_dot, hcert⟩ :=
      exists_ghr_certificate_of_dist_pos eX A b hne u hr_pos
    obtain ⟨hIne, hIli⟩ := mem_fullRowRankSubmatrices_iff.mp hI_mem
    have hσI_pos : 0 < ((rowSubmatrix A I)ᵀ).minSingularValue :=
      (PaperLib.Matrix.transpose_minSingularValue_pos_iff_rows_linearIndependent
        (rowSubmatrix A I)).mpr
        ⟨hIne.to_subtype, (rowSubmatrix_rows_eq A I).symm ▸ hIli⟩
    have hμ_ne : μ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_dotProduct] at hpos_dot
      exact lt_irrefl 0 hpos_dot
    have hμ_norm_pos : 0 < ‖WithLp.toLp 2 μ‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ hμ_ne ?_
      ext i
      exact congrFun (congrArg WithLp.ofLp h0) i
    have hl2_le_l1 : ‖WithLp.toLp 2 ((rowSubmatrix A I)ᵀ *ᵥ μ)‖ ≤
        vecDualNorm eX ((rowSubmatrix A I)ᵀ *ᵥ μ) := by
      rw [vecDualNorm_refl_eq_sum_abs]
      have hsq : ‖WithLp.toLp 2 ((rowSubmatrix A I)ᵀ *ᵥ μ)‖ ^ 2 ≤
          (∑ k : Fin n, |((rowSubmatrix A I)ᵀ *ᵥ μ) k|) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hsum_sq : ∑ k : Fin n, (WithLp.toLp 2 ((rowSubmatrix A I)ᵀ *ᵥ μ) k) ^ 2 =
            ∑ k : Fin n, |((rowSubmatrix A I)ᵀ *ᵥ μ) k| ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by simp [sq_abs]
        rw [hsum_sq]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ abs_nonneg _
      exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)
    have hsv_le : ((rowSubmatrix A I)ᵀ).minSingularValue * ‖WithLp.toLp 2 μ‖ ≤
        vecDualNorm eX ((rowSubmatrix A I)ᵀ *ᵥ μ) := by
      have h := ((rowSubmatrix A I)ᵀ).minSingularValue_mul_norm_le (WithLp.toLp 2 μ)
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp] at h
      exact h.trans hl2_le_l1
    have hsum_μ : ∑ i : I, μ i ≤ Real.sqrt (I.card : ℝ) * ‖WithLp.toLp 2 μ‖ := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset I) μ (fun _ ↦ 1)
      have hones : Real.sqrt (∑ _i : I, (1 : ℝ) ^ 2) = Real.sqrt (I.card : ℝ) := by simp
      have hnorm : Real.sqrt (∑ i : I, (μ i) ^ 2) = ‖WithLp.toLp 2 μ‖ := by
        rw [EuclideanSpace.norm_eq]
        refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [Real.norm_eq_abs, sq_abs]
      calc ∑ i : I, μ i = ∑ i : I, μ i * 1 := by simp
        _ ≤ Real.sqrt (∑ i : I, (μ i) ^ 2) * Real.sqrt (∑ _i : I, (1 : ℝ) ^ 2) := hcs
        _ = Real.sqrt (I.card : ℝ) * ‖WithLp.toLp 2 μ‖ := by rw [hones, hnorm, mul_comm]
    have hdot_le : dotProduct μ (fun i : I ↦ (A *ᵥ u - b) i.1) ≤
        (Real.sqrt (I.card : ℝ) * ‖WithLp.toLp 2 μ‖) * ‖eY (posPartVec (A *ᵥ u - b))‖ := by
      have h1 : dotProduct μ (fun i : I ↦ (A *ᵥ u - b) i.1) ≤
          (∑ i : I, μ i) * ‖eY (posPartVec (A *ᵥ u - b))‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hpos_le : (A *ᵥ u - b) i.1 ≤ posPartVec (A *ᵥ u - b) i.1 := by
          rw [posPartVec_apply]; exact le_max_left _ _
        have hcoord : posPartVec (A *ᵥ u - b) i.1 ≤ ‖eY (posPartVec (A *ᵥ u - b))‖ := by
          have hnorm := norm_le_pi_norm (posPartVec (A *ᵥ u - b)) i.1
          rw [Real.norm_eq_abs, abs_of_nonneg (posPartVec_nonneg _ i.1)] at hnorm
          exact hnorm
        exact mul_le_mul_of_nonneg_left (hpos_le.trans hcoord) (hμ0 i)
      exact h1.trans (mul_le_mul_of_nonneg_right hsum_μ (norm_nonneg _))
    have hmul_le : r * (((rowSubmatrix A I)ᵀ).minSingularValue * ‖WithLp.toLp 2 μ‖) ≤
        (Real.sqrt (I.card : ℝ) * ‖WithLp.toLp 2 μ‖) * ‖eY (posPartVec (A *ᵥ u - b))‖ :=
      (mul_le_mul_of_nonneg_left hsv_le hr_pos.le).trans (hcert.trans hdot_le)
    have hr_le_I : r ≤ (Real.sqrt (I.card : ℝ) / ((rowSubmatrix A I)ᵀ).minSingularValue) *
        ‖eY (posPartVec (A *ᵥ u - b))‖ := by
      have hmul' : (r * ((rowSubmatrix A I)ᵀ).minSingularValue) * ‖WithLp.toLp 2 μ‖ ≤
          (Real.sqrt (I.card : ℝ) * ‖eY (posPartVec (A *ᵥ u - b))‖) * ‖WithLp.toLp 2 μ‖ := by
        linarith
      have hcancel := le_of_mul_le_mul_right hmul' hμ_norm_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ hσI_pos]
      exact hcancel
    obtain ⟨J, hJ_mem, hIJ⟩ := exists_mem_maximalFullRowRankSubmatrices_subset hI_mem
    obtain ⟨hJne, hJli⟩ :=
      mem_fullRowRankSubmatrices_iff.mp (mem_maximalFullRowRankSubmatrices_iff.mp hJ_mem).1
    have hσJ_pos : 0 < ((rowSubmatrix A J)ᵀ).minSingularValue :=
      (PaperLib.Matrix.transpose_minSingularValue_pos_iff_rows_linearIndependent
        (rowSubmatrix A J)).mpr
        ⟨hJne.to_subtype, (rowSubmatrix_rows_eq A J).symm ▸ hJli⟩
    have hanti : ((rowSubmatrix A J)ᵀ).minSingularValue ≤
        ((rowSubmatrix A I)ᵀ).minSingularValue :=
      transpose_rowSubmatrix_minSingularValue_antitone A hIJ hIne
    have hcard_le : Real.sqrt (I.card : ℝ) ≤ Real.sqrt (J.card : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (Finset.card_le_card hIJ))
    have hdiv_le : Real.sqrt (I.card : ℝ) / ((rowSubmatrix A I)ᵀ).minSingularValue ≤
        Real.sqrt (J.card : ℝ) / ((rowSubmatrix A J)ᵀ).minSingularValue :=
      div_le_div₀ (Real.sqrt_nonneg _) hcard_le hσJ_pos hanti
    have hJ_le_M : Real.sqrt (J.card : ℝ) / ((rowSubmatrix A J)ᵀ).minSingularValue ≤ M :=
      Finset.le_sup'
        (fun K ↦ Real.sqrt (K.card : ℝ) / ((rowSubmatrix A K)ᵀ).minSingularValue) hJ_mem
    exact hr_le_I.trans (mul_le_mul_of_nonneg_right (hdiv_le.trans hJ_le_M) (norm_nonneg _))

end GulerHoffmanRothblum

/-! ### 3. Concrete sharpness witnesses -/

section SharpnessWitnesses

/-- The `2 × 2` orthogonal-row matrix `[[1, 1], [1, -1]]`. -/
def orthRowsTwoMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1

/-- Definitional equality for `PaperLib.Optimization.orthRowsTwoMatrix`. -/
lemma orthRowsTwoMatrix_def :
    orthRowsTwoMatrix = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then -1 else 1 := by rfl

/-- Entry evaluation of `PaperLib.Optimization.orthRowsTwoMatrix`. -/
@[simp, grind =]
lemma orthRowsTwoMatrix_apply (i j : Fin 2) :
    orthRowsTwoMatrix i j = if i = 1 ∧ j = 1 then -1 else 1 := by rfl

/-- `orthRowsTwoMatrix` is nonzero. -/
theorem orthRowsTwoMatrix_ne_zero : orthRowsTwoMatrix ≠ 0 := by
  intro h0
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
  norm_num [orthRowsTwoMatrix_apply] at h00

private lemma linearIndependent_orthRowsTwoMatrix :
    LinearIndependent ℝ (fun i : (Finset.univ : Finset (Fin 2)) ↦ orthRowsTwoMatrix i.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    orthRowsTwoMatrix_apply, Pi.zero_apply] at h0 h1
  norm_num at h0 h1
  have h0' : g ⟨0, Finset.mem_univ 0⟩ = 0 := by linarith
  have h1' : g ⟨1, Finset.mem_univ 1⟩ = 0 := by linarith
  fin_cases i
  · exact h0'
  · exact h1'

/-- The maximal row-independent family `maximalFullRowRankSubmatrices orthRowsTwoMatrix` is the
singleton `{Finset.univ}`. -/
theorem maximalFullRowRankSubmatrices_orthRowsTwoMatrix :
    maximalFullRowRankSubmatrices orthRowsTwoMatrix = {Finset.univ} := by
  have huniv_full : (Finset.univ : Finset (Fin 2)) ∈
      fullRowRankSubmatrices orthRowsTwoMatrix :=
    mem_fullRowRankSubmatrices_iff.mpr
      ⟨Finset.univ_nonempty, linearIndependent_orthRowsTwoMatrix⟩
  ext J
  rw [mem_maximalFullRowRankSubmatrices_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hmax⟩
    exact (hmax Finset.univ huniv_full (Finset.subset_univ J)).symm
  · rintro rfl
    exact ⟨huniv_full, fun K _ hJK ↦ Finset.Subset.antisymm (Finset.subset_univ K) hJK⟩

/-- The row-space smallest singular value `(orthRowsTwoMatrixᵀ).minSingularValue` equals
`Real.sqrt 2`. -/
theorem transpose_orthRowsTwoMatrix_minSingularValue :
    (orthRowsTwoMatrixᵀ).minSingularValue = Real.sqrt 2 := by
  obtain ⟨w₀, hw₀_norm, hw₀_eq⟩ :=
    PaperLib.Matrix.exists_norm_one_mulVec_eq_minSingularValue (orthRowsTwoMatrixᵀ)
  have hsq : ‖WithLp.toLp 2 (orthRowsTwoMatrixᵀ *ᵥ w₀)‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
    have hnorm1 : w₀ 0 ^ 2 + w₀ 1 ^ 2 = 1 := by
      have h : ‖WithLp.toLp 2 w₀‖ ^ 2 = 1 ^ 2 := congrArg (fun t : ℝ ↦ t ^ 2) hw₀_norm
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at h
      exact h
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
    have hm0 : (orthRowsTwoMatrixᵀ *ᵥ w₀) 0 = w₀ 0 + w₀ 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hm1 : (orthRowsTwoMatrixᵀ *ᵥ w₀) 1 = w₀ 0 - w₀ 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    change ((orthRowsTwoMatrixᵀ *ᵥ w₀) 0) ^ 2 + ((orthRowsTwoMatrixᵀ *ᵥ w₀) 1) ^ 2 = 2
    rw [hm0, hm1]
    linarith
  rw [hw₀_eq, sq_eq_sq₀ (Matrix.minSingularValue_nonneg _) (Real.sqrt_nonneg _)] at hsq
  exact hsq

/-- Sharpness of the $\ell_2$ Güler–Hoffman–Rothblum upper bound on `orthRowsTwoMatrix`:
`H₂(orthRowsTwoMatrix) = (Real.sqrt 2)⁻¹`. -/
theorem hoffmanConstant_l2_orthRowsTwoMatrix :
    hoffmanConstant (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm orthRowsTwoMatrix = (Real.sqrt 2)⁻¹ := by
  let φ : (Fin 2 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
  refine le_antisymm ?_ ?_
  · have hghr := hoffmanConstant_l2_le_maximal_inv_minSingularValue orthRowsTwoMatrix
      orthRowsTwoMatrix_ne_zero
    have hsup : (maximalFullRowRankSubmatrices orthRowsTwoMatrix).sup'
        (maximalFullRowRankSubmatrices_nonempty_of_ne_zero orthRowsTwoMatrix
          orthRowsTwoMatrix_ne_zero)
        (fun J ↦ 1 / ((rowSubmatrix orthRowsTwoMatrix J)ᵀ).minSingularValue) =
        1 / ((rowSubmatrix orthRowsTwoMatrix Finset.univ)ᵀ).minSingularValue := by
      simp only [maximalFullRowRankSubmatrices_orthRowsTwoMatrix, Finset.sup'_singleton]
    change hoffmanConstant φ φ orthRowsTwoMatrix ≤ _ at hghr
    rw [hsup, transpose_rowSubmatrix_univ_minSingularValue,
      transpose_orthRowsTwoMatrix_minSingularValue, one_div] at hghr
    exact hghr
  · have hne0 : (Matrix.matrixPolyhedron orthRowsTwoMatrix 0).Nonempty :=
      ⟨0, by simp [Matrix.mem_matrixPolyhedron_iff]⟩
    let u : Fin 2 → ℝ := ![1, 0]
    have hbound := hoffman_bound φ φ orthRowsTwoMatrix hne0 u
    have hdist_ge :
        (1 : ℝ) ≤ pointPolyhedronDist φ (Matrix.matrixPolyhedron orthRowsTwoMatrix 0) u := by
      refine le_pointPolyhedronDist φ hne0 fun x hx ↦ ?_
      have hx0 : x 0 + x 1 ≤ 0 := by
        simpa [Matrix.mem_matrixPolyhedron_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          orthRowsTwoMatrix_apply] using hx 0
      have hx1 : x 0 - x 1 ≤ 0 := by
        have := hx 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, orthRowsTwoMatrix_apply,
          Pi.zero_apply] at this
        norm_num at this
        linarith
      have hx0_le : x 0 ≤ 0 := by linarith
      have hsq : 1 ≤ ‖φ (u - x)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        change 1 ≤ (u 0 - x 0) ^ 2 + (u 1 - x 1) ^ 2
        have hu0 : u 0 = 1 := rfl
        have hu1 : u 1 = 0 := rfl
        rw [hu0, hu1]
        have h1 : 1 ≤ (1 - x 0) ^ 2 := by nlinarith
        have h2 : 0 ≤ (0 - x 1) ^ 2 := sq_nonneg _
        linarith
      exact le_of_sq_le_sq (by simpa using hsq) (norm_nonneg _)
    have hres_eq : ‖φ (posPartVec (orthRowsTwoMatrix *ᵥ u - 0))‖ = Real.sqrt 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hrow0 : (orthRowsTwoMatrix *ᵥ u) 0 = 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, orthRowsTwoMatrix_apply, u]
      have hrow1 : (orthRowsTwoMatrix *ᵥ u) 1 = 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, orthRowsTwoMatrix_apply, u]
      change √(‖posPartVec (orthRowsTwoMatrix *ᵥ u - 0) 0‖ ^ 2 +
        ‖posPartVec (orthRowsTwoMatrix *ᵥ u - 0) 1‖ ^ 2) = √2
      simp only [posPartVec_apply, sub_zero, hrow0, hrow1]
      norm_num
    rw [hres_eq] at hbound
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [inv_eq_one_div, div_le_iff₀ hsqrt_pos]
    exact hdist_ge.trans hbound

/-- Sharpness of the $\ell_\infty$ Güler–Hoffman–Rothblum upper bound on `orthRowsTwoMatrix`:
`H_∞(orthRowsTwoMatrix) = 1`. -/
theorem hoffmanConstant_linf_orthRowsTwoMatrix :
    hoffmanConstant (LinearEquiv.refl ℝ (Fin 2 → ℝ)) (LinearEquiv.refl ℝ (Fin 2 → ℝ))
      orthRowsTwoMatrix = 1 := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.refl ℝ (Fin 2 → ℝ)
  refine le_antisymm ?_ ?_
  · have hghr := hoffmanConstant_linf_le_sqrt_card_maximal_inv_minSingularValue
      orthRowsTwoMatrix orthRowsTwoMatrix_ne_zero
    have hsup : (maximalFullRowRankSubmatrices orthRowsTwoMatrix).sup'
        (maximalFullRowRankSubmatrices_nonempty_of_ne_zero orthRowsTwoMatrix
          orthRowsTwoMatrix_ne_zero)
        (fun J ↦ Real.sqrt (J.card : ℝ) /
          ((rowSubmatrix orthRowsTwoMatrix J)ᵀ).minSingularValue) =
        Real.sqrt ((Finset.univ : Finset (Fin 2)).card : ℝ) /
          ((rowSubmatrix orthRowsTwoMatrix Finset.univ)ᵀ).minSingularValue := by
      simp only [maximalFullRowRankSubmatrices_orthRowsTwoMatrix, Finset.sup'_singleton]
    have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
    change hoffmanConstant e e orthRowsTwoMatrix ≤ _ at hghr
    rw [hsup, hcard, transpose_rowSubmatrix_univ_minSingularValue,
      transpose_orthRowsTwoMatrix_minSingularValue] at hghr
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simpa [div_self hsqrt_ne] using hghr
  · have hne0 : (Matrix.matrixPolyhedron orthRowsTwoMatrix 0).Nonempty :=
      ⟨0, by simp [Matrix.mem_matrixPolyhedron_iff]⟩
    let u : Fin 2 → ℝ := ![1, 0]
    have hbound := hoffman_bound e e orthRowsTwoMatrix hne0 u
    have hdist_ge :
        (1 : ℝ) ≤ pointPolyhedronDist e (Matrix.matrixPolyhedron orthRowsTwoMatrix 0) u := by
      refine le_pointPolyhedronDist e hne0 fun x hx ↦ ?_
      have hx0 : x 0 + x 1 ≤ 0 := by
        simpa [Matrix.mem_matrixPolyhedron_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          orthRowsTwoMatrix_apply] using hx 0
      have hx1 : x 0 - x 1 ≤ 0 := by
        have := hx 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, orthRowsTwoMatrix_apply,
          Pi.zero_apply] at this
        norm_num at this
        linarith
      have hx0_le : x 0 ≤ 0 := by linarith
      have h0 : |u 0 - x 0| ≤ ‖e (u - x)‖ := by
        have h := norm_le_pi_norm (u - x) 0
        simpa [e, Real.norm_eq_abs] using h
      have h1 : (1 : ℝ) ≤ |u 0 - x 0| := by
        have hu0 : u 0 = 1 := rfl
        rw [hu0, abs_of_nonneg (by linarith)]
        linarith
      exact h1.trans h0
    have hres_eq : ‖e (posPartVec (orthRowsTwoMatrix *ᵥ u - 0))‖ = 1 := by
      have hrow0 : (orthRowsTwoMatrix *ᵥ u) 0 = 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, orthRowsTwoMatrix_apply, u]
      have hrow1 : (orthRowsTwoMatrix *ᵥ u) 1 = 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, orthRowsTwoMatrix_apply, u]
      refine le_antisymm ?_ ?_
      · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
        fin_cases i
        · simp [e, posPartVec_apply, hrow0]
        · simp [e, posPartVec_apply, hrow1]
      · change 1 ≤ ‖posPartVec (orthRowsTwoMatrix *ᵥ u - 0)‖
        rw [sub_zero]
        have h := norm_le_pi_norm (posPartVec (orthRowsTwoMatrix *ᵥ u)) 0
        simp only [posPartVec_apply, hrow0, max_eq_left zero_le_one, norm_one] at h
        exact h
    rw [hres_eq, mul_one] at hbound
    exact hdist_ge.trans hbound

/-- Separation showing that the unscaled $\ell_2$ singular-value bound
`max_{J ∈ D*(A)} 1 / ((rowSubmatrix A J)ᵀ).minSingularValue` is strictly smaller than `H_∞(A)` on
`orthRowsTwoMatrix`. -/
theorem hoffmanConstant_linf_orthRowsTwoMatrix_gt_ghr_bound :
    (maximalFullRowRankSubmatrices orthRowsTwoMatrix).sup'
        (maximalFullRowRankSubmatrices_nonempty_of_ne_zero orthRowsTwoMatrix
          orthRowsTwoMatrix_ne_zero)
        (fun J ↦ 1 / ((rowSubmatrix orthRowsTwoMatrix J)ᵀ).minSingularValue) <
      hoffmanConstant (LinearEquiv.refl ℝ (Fin 2 → ℝ)) (LinearEquiv.refl ℝ (Fin 2 → ℝ))
        orthRowsTwoMatrix := by
  have hsup : (maximalFullRowRankSubmatrices orthRowsTwoMatrix).sup'
      (maximalFullRowRankSubmatrices_nonempty_of_ne_zero orthRowsTwoMatrix
        orthRowsTwoMatrix_ne_zero)
      (fun J ↦ 1 / ((rowSubmatrix orthRowsTwoMatrix J)ᵀ).minSingularValue) =
      1 / ((rowSubmatrix orthRowsTwoMatrix Finset.univ)ᵀ).minSingularValue := by
    simp only [maximalFullRowRankSubmatrices_orthRowsTwoMatrix, Finset.sup'_singleton]
  rw [hsup, transpose_rowSubmatrix_univ_minSingularValue,
    transpose_orthRowsTwoMatrix_minSingularValue, hoffmanConstant_linf_orthRowsTwoMatrix,
    div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end SharpnessWitnesses

end PaperLib.Optimization

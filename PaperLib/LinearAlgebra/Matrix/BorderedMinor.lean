/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Bordered-Minor Rank Equivalence, Combinatorial Counts, and Upper-Triangular Cholesky

Linear-algebraic infrastructure for bordered `(r + 1) × (r + 1)` minors of an arbitrary matrix
`M : Matrix m n K`, exact bordered-minor rank equivalence over a field `K`, combinatorial counts
comparing all `(r + 1) × (r + 1)` minor choices against complementary bordered pairs, and an
upper-triangular Cholesky bridge over `ℝ` via `TauCeti.cholesky`.

## Main declarations

* `PaperLib.Matrix.borderSubmatrix`, `PaperLib.Matrix.borderSubmatrix_def`,
  `PaperLib.Matrix.borderSubmatrix_apply`, `PaperLib.Matrix.borderSubmatrix_submatrix_castSucc`,
  `PaperLib.Matrix.transpose_borderSubmatrix`, `PaperLib.Matrix.map_borderSubmatrix`: bordered
  `(r + 1) × (r + 1)` submatrix around an `r × r` pivot `(r₀, c₀)` and its functoriality API.
* `PaperLib.Matrix.det_borderSubmatrix_eq_zero_of_mem_range_row`,
  `PaperLib.Matrix.det_borderSubmatrix_eq_zero_of_mem_range_col`,
  `PaperLib.Matrix.forall_borderSubmatrix_det_eq_zero_iff_compl`: vanishing of repeated-row/column
  borders and reduction to complementary pairs `(i ∉ Set.range r₀, j ∉ Set.range c₀)`.
* `PaperLib.Matrix.forall_submatrix_det_eq_zero_iff_forall_borderSubmatrix`,
  `PaperLib.Matrix.rank_le_iff_forall_borderSubmatrix_det_eq_zero`: over any field `K`, whenever
  `(M.submatrix r₀ c₀).det ≠ 0`, vanishing of all `(r + 1) × (r + 1)` minors (and hence
  `M.rank ≤ r` when `n` is finite) is equivalent to vanishing of the complementary bordered
  `(r + 1) × (r + 1)` minors.
* `PaperLib.Matrix.card_minorChoices_eq_choose_mul_choose`,
  `PaperLib.Matrix.card_borderPairs_eq_sub_mul_sub`: cardinality formulas
  `(|m| choose (r + 1)) * (|n| choose (r + 1))` for all minor index-set pairs and
  `(|m| - r) * (|n| - r)` for complementary bordered pairs.
* `PaperLib.Matrix.PosDef.exists_upperTriangular_transpose_mul_eq`,
  `PaperLib.Matrix.PosDef.exists_upperTriangular_transpose_mul_inv_eq`: upper-triangular
  positive-diagonal Cholesky factorizations `Lᵀ * L = A` and `Lᵀ * L = H⁻¹` with
  `(Lᵀ * L)⁻¹ = H` over `ℝ`.
* `PaperLib.Matrix.exists_rank_two_four_by_three_rat`,
  `PaperLib.Matrix.exists_rank_three_four_by_three_rat`,
  `PaperLib.Matrix.exists_upperTriangular_cholesky_fin_two`: explicit `4 × 3` rational rank
  witnesses and a non-diagonal `2 × 2` real positive-definite Cholesky witness.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  doi:10.1017/cbo9781139020411.
* F. R. Gantmacher, *The Theory of Matrices*, Chelsea Publishing Company (1959).
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, Johns Hopkins University Press (2013),
  doi:10.56021/9781421407944.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Bordered submatrices and repeated-index vanishing -/

section BorderSubmatrix

variable {m n K : Type*} {r : ℕ}

/-- The `(r + 1) × (r + 1)` submatrix of `M : Matrix m n K` obtained by bordering the `r × r`
pivot submatrix `(r₀, c₀)` with row `i : m` and column `j : n`. -/
@[expose]
def borderSubmatrix (M : Matrix m n K) (r₀ : Fin r ↪ m) (c₀ : Fin r ↪ n) (i : m) (j : n) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
  M.submatrix (Fin.snoc (α := fun _ ↦ m) r₀ i) (Fin.snoc (α := fun _ ↦ n) c₀ j)

/-- Definitional equation for `PaperLib.Matrix.borderSubmatrix`. -/
theorem borderSubmatrix_def (M : Matrix m n K) (r₀ : Fin r ↪ m) (c₀ : Fin r ↪ n) (i : m)
    (j : n) :
    borderSubmatrix M r₀ c₀ i j =
      M.submatrix (Fin.snoc (α := fun _ ↦ m) r₀ i) (Fin.snoc (α := fun _ ↦ n) c₀ j) := rfl

@[simp, grind =]
theorem borderSubmatrix_apply (M : Matrix m n K) (r₀ : Fin r ↪ m) (c₀ : Fin r ↪ n)
    (i : m) (j : n) (a b : Fin (r + 1)) :
    borderSubmatrix M r₀ c₀ i j a b =
      M (Fin.snoc (α := fun _ ↦ m) r₀ i a) (Fin.snoc (α := fun _ ↦ n) c₀ j b) := rfl

@[simp, grind =]
theorem borderSubmatrix_submatrix_castSucc (M : Matrix m n K) (r₀ : Fin r ↪ m)
    (c₀ : Fin r ↪ n) (i : m) (j : n) :
    (borderSubmatrix M r₀ c₀ i j).submatrix Fin.castSucc Fin.castSucc = M.submatrix r₀ c₀ := by
  ext a b
  simp only [submatrix_apply, borderSubmatrix_apply, Fin.snoc_castSucc]

@[simp, grind =]
theorem transpose_borderSubmatrix (M : Matrix m n K) (r₀ : Fin r ↪ m) (c₀ : Fin r ↪ n)
    (i : m) (j : n) :
    (borderSubmatrix M r₀ c₀ i j)ᵀ = borderSubmatrix Mᵀ c₀ r₀ j i := rfl

@[simp, grind =]
theorem map_borderSubmatrix {L : Type*} (f : K → L) (M : Matrix m n K)
    (r₀ : Fin r ↪ m) (c₀ : Fin r ↪ n) (i : m) (j : n) :
    (borderSubmatrix M r₀ c₀ i j).map f = borderSubmatrix (M.map f) r₀ c₀ i j := rfl

/-- If the bordering row `i` already lies in `Set.range r₀`, the bordered submatrix has two equal
rows and hence determinant `0`. -/
theorem det_borderSubmatrix_eq_zero_of_mem_range_row [CommRing K] (M : Matrix m n K)
    (r₀ : Fin r ↪ m) (c₀ : Fin r ↪ n) {i : m} (hi : i ∈ Set.range r₀) (j : n) :
    (borderSubmatrix M r₀ c₀ i j).det = 0 := by
  obtain ⟨k, hk⟩ := hi
  refine det_zero_of_row_eq (i := k.castSucc) (j := Fin.last r) (Fin.castSucc_lt_last k).ne ?_
  ext b
  simp only [borderSubmatrix_apply, Fin.snoc_castSucc, Fin.snoc_last, hk]

/-- If the bordering column `j` already lies in `Set.range c₀`, the bordered submatrix has two
equal columns and hence determinant `0`. -/
theorem det_borderSubmatrix_eq_zero_of_mem_range_col [CommRing K] (M : Matrix m n K)
    (r₀ : Fin r ↪ m) (c₀ : Fin r ↪ n) (i : m) {j : n} (hj : j ∈ Set.range c₀) :
    (borderSubmatrix M r₀ c₀ i j).det = 0 := by
  rw [← det_transpose, transpose_borderSubmatrix]
  exact det_borderSubmatrix_eq_zero_of_mem_range_row Mᵀ c₀ r₀ hj i

/-- Vanishing of all `(r + 1) × (r + 1)` bordered minors `(i, j) : m × n` reduces to the
complementary pairs `(i ∉ Set.range r₀, j ∉ Set.range c₀)`. -/
theorem forall_borderSubmatrix_det_eq_zero_iff_compl [CommRing K] (M : Matrix m n K)
    (r₀ : Fin r ↪ m) (c₀ : Fin r ↪ n) :
    (∀ (i : m) (j : n), (borderSubmatrix M r₀ c₀ i j).det = 0) ↔
      ∀ (i : {i : m // i ∉ Set.range r₀}) (j : {j : n // j ∉ Set.range c₀}),
        (borderSubmatrix M r₀ c₀ i.1 j.1).det = 0 := by
  classical
  refine ⟨fun h i j ↦ h i.1 j.1, fun h i j ↦ ?_⟩
  by_cases hi : i ∈ Set.range r₀
  · exact det_borderSubmatrix_eq_zero_of_mem_range_row M r₀ c₀ hi j
  by_cases hj : j ∈ Set.range c₀
  · exact det_borderSubmatrix_eq_zero_of_mem_range_col M r₀ c₀ i hj
  exact h ⟨i, hi⟩ ⟨j, hj⟩

end BorderSubmatrix

/-! ### 2. Bordered-minor rank equivalence over a field -/

section RankEquivalence

private def snocEmbedding {α : Type*} {r : ℕ} (f : Fin r ↪ α) {x : α} (hx : x ∉ Set.range f) :
    Fin (r + 1) ↪ α where
  toFun := Fin.snoc f x
  inj' a b hab := by
    rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc] at hab
      rw [f.injective hab]
    · exact absurd ⟨a', by simpa using hab⟩ hx
    · exact absurd ⟨b', by simpa using hab.symm⟩ hx
    · rfl

private lemma eq_sum_cramer_of_forall_borderSubmatrix_det_eq_zero {m n K : Type*} [Field K]
    {r : ℕ} (M : Matrix m n K) (r₀ : Fin r ↪ m) (c₀ : Fin r ↪ n)
    (hdet : (M.submatrix r₀ c₀).det ≠ 0)
    (hzero : ∀ (i : m) (j : n), (borderSubmatrix M r₀ c₀ i j).det = 0) :
    let u : n → Fin r → K := fun j ↦ (M.submatrix r₀ c₀)⁻¹ *ᵥ (fun a ↦ M (r₀ a) j)
    ∀ (i : m) (j : n), M i j = ∑ b : Fin r, M i (c₀ b) * u j b := by
  intro u i j
  let S : Matrix (Fin r) (Fin r) K := M.submatrix r₀ c₀
  have hSu : S *ᵥ u j = fun a ↦ M (r₀ a) j := by
    dsimp only [u, S]
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) K := borderSubmatrix M r₀ c₀ i j
  let U : Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
    of fun a b ↦ (if a = b then (1 : K) else 0) +
      Fin.lastCases (Fin.lastCases (0 : K) (fun b' ↦ -u j b') a) (fun _ ↦ 0) b
  have hU_tri : U.IsUpperTriangular := by
    intro a b hab
    have hne : a ≠ b := hab.ne'
    change (if a = b then (1 : K) else 0) +
      Fin.lastCases (Fin.lastCases (0 : K) (fun b' ↦ -u j b') a) (fun _ ↦ 0) b = 0
    simp only [hne, ↓reduceIte, zero_add]
    revert hab
    refine Fin.lastCases ?_ (fun _ _ ↦ by simp) b
    intro hlt
    exact absurd (Fin.le_last a) hlt.not_ge
  have hU_det : U.det = 1 := by
    rw [det_of_isUpperTriangular hU_tri]
    refine Finset.prod_eq_one fun a _ ↦ ?_
    change (if a = a then (1 : K) else 0) +
      Fin.lastCases (Fin.lastCases (0 : K) (fun b' ↦ -u j b') a) (fun _ ↦ 0) a = 1
    simp only [↓reduceIte]
    refine Fin.lastCases (by simp) (fun _ ↦ by simp) a
  let B : Matrix (Fin (r + 1)) (Fin (r + 1)) K := A * U
  have hB_left (a : Fin (r + 1)) (b : Fin r) : B a b.castSucc = A a b.castSucc := by
    simp only [B, Matrix.mul_apply, U, of_apply, Fin.lastCases_castSucc, add_zero]
    rw [Finset.sum_eq_single b.castSucc]
    · simp
    · intro k _ hne; simp [hne]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  have hB_last (a : Fin (r + 1)) :
      B a (Fin.last r) = A a (Fin.last r) - ∑ b : Fin r, A a b.castSucc * u j b := by
    simp only [B, Matrix.mul_apply, U, of_apply, Fin.lastCases_last, Fin.sum_univ_castSucc,
      Fin.castSucc_ne_last, ↓reduceIte, zero_add, Fin.lastCases_castSucc, mul_neg,
      Finset.sum_neg_distrib, add_zero, mul_one]
    ring
  have hB_last_cast (a : Fin r) : B a.castSucc (Fin.last r) = 0 := by
    rw [hB_last]
    have h1 : A a.castSucc (Fin.last r) = M (r₀ a) j := by
      simp [A]
    have h2 : (∑ b : Fin r, A a.castSucc b.castSucc * u j b) = (S *ᵥ u j) a := by
      simp [S, Matrix.mulVec, dotProduct, A]
    rw [h1, h2, hSu, sub_self]
  have hB_det : B.det = B (Fin.last r) (Fin.last r) * S.det := by
    rw [det_succ_column B (Fin.last r), Fin.sum_univ_castSucc]
    have hsum0 : (∑ a : Fin r, (-1 : K) ^ (a.castSucc.1 + (Fin.last r).1) *
        B a.castSucc (Fin.last r) *
        (B.submatrix a.castSucc.succAbove (Fin.last r).succAbove).det) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by rw [hB_last_cast a, mul_zero, zero_mul]
    rw [hsum0, zero_add]
    have hsign : (-1 : K) ^ ((Fin.last r).1 + (Fin.last r).1) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    have hsub : B.submatrix (Fin.last r).succAbove (Fin.last r).succAbove = S := by
      ext a b
      simp [Fin.succAbove_last, hB_left, A, S]
    rw [hsign, one_mul, hsub]
  have hB_det0 : B.det = 0 := by
    rw [det_mul, hzero i j, hU_det, mul_one]
  rw [hB_det] at hB_det0
  have hval0 : B (Fin.last r) (Fin.last r) = 0 := (mul_eq_zero.mp hB_det0).resolve_right hdet
  rw [hB_last] at hval0
  have hlast_eq : A (Fin.last r) (Fin.last r) = M i j := by simp [A]
  have hsum_eq : (∑ b : Fin r, A (Fin.last r) b.castSucc * u j b) =
      ∑ b : Fin r, M i (c₀ b) * u j b := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [A]
  rw [hlast_eq, hsum_eq, sub_eq_zero] at hval0
  exact hval0

/-- Over any field `K`, if the `r × r` submatrix `M.submatrix r₀ c₀` is nonsingular, then all
`(r + 1) × (r + 1)` minors of `M` vanish if and only if all `(r + 1) × (r + 1)` minors bordering
`(r₀, c₀)` at complementary indices `(i ∉ Set.range r₀, j ∉ Set.range c₀)` vanish. -/
theorem forall_submatrix_det_eq_zero_iff_forall_borderSubmatrix {m n K : Type*} [Field K]
    {r : ℕ} (M : Matrix m n K) (r₀ : Fin r ↪ m) (c₀ : Fin r ↪ n)
    (hdet : (M.submatrix r₀ c₀).det ≠ 0) :
    (∀ (row : Fin (r + 1) ↪ m) (col : Fin (r + 1) ↪ n), (M.submatrix row col).det = 0) ↔
      ∀ (i : {i : m // i ∉ Set.range r₀}) (j : {j : n // j ∉ Set.range c₀}),
        (borderSubmatrix M r₀ c₀ i.1 j.1).det = 0 := by
  refine ⟨fun h i j ↦ ?_, fun h row col ↦ ?_⟩
  · have hsub : borderSubmatrix M r₀ c₀ i.1 j.1 =
        M.submatrix (snocEmbedding r₀ i.2) (snocEmbedding c₀ j.2) := by
      rw [borderSubmatrix_def]
      rfl
    rw [hsub]
    exact h (snocEmbedding r₀ i.2) (snocEmbedding c₀ j.2)
  · have hzero := (forall_borderSubmatrix_det_eq_zero_iff_compl M r₀ c₀).mpr h
    let u : n → Fin r → K := fun j ↦ (M.submatrix r₀ c₀)⁻¹ *ᵥ (fun a ↦ M (r₀ a) j)
    have hfact := eq_sum_cramer_of_forall_borderSubmatrix_det_eq_zero M r₀ c₀ hdet hzero
    let L : Matrix (Fin (r + 1)) (Fin r) K := of fun a b ↦ M (row a) (c₀ b)
    let R : Matrix (Fin r) (Fin (r + 1)) K := of fun b c ↦ u (col c) b
    have hmul : M.submatrix row col = L * R := by
      ext a c
      simpa [L, R, Matrix.mul_apply] using hfact (row a) (col c)
    have hrank : (M.submatrix row col).rank ≤ r := by
      rw [hmul]
      exact (rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)
    by_contra hne
    have hfull := rank_of_det_ne_zero hne
    rw [Fintype.card_fin] at hfull
    omega

/-- **Bordered-minor rank criterion over a field.** If `M.submatrix r₀ c₀` is nonsingular, then
`M.rank ≤ r` if and only if every `(r + 1) × (r + 1)` minor bordering `(r₀, c₀)` at complementary
indices `(i ∉ Set.range r₀, j ∉ Set.range c₀)` vanishes. -/
theorem rank_le_iff_forall_borderSubmatrix_det_eq_zero {m n K : Type*} [Field K] [Fintype n]
    {r : ℕ} (M : Matrix m n K) (r₀ : Fin r ↪ m) (c₀ : Fin r ↪ n)
    (hdet : (M.submatrix r₀ c₀).det ≠ 0) :
    M.rank ≤ r ↔
      ∀ (i : {i : m // i ∉ Set.range r₀}) (j : {j : n // j ∉ Set.range c₀}),
        (borderSubmatrix M r₀ c₀ i.1 j.1).det = 0 := by
  refine ⟨fun hrank i j ↦ ?_, fun h ↦ ?_⟩
  · have hsub_le : (borderSubmatrix M r₀ c₀ i.1 j.1).rank ≤ r := by
      rw [borderSubmatrix_def]
      exact (rank_submatrix_le M _ _).trans hrank
    by_contra hne
    have hfull := rank_of_det_ne_zero hne
    rw [Fintype.card_fin] at hfull
    omega
  · have hzero := (forall_borderSubmatrix_det_eq_zero_iff_compl M r₀ c₀).mpr h
    let u : n → Fin r → K := fun j ↦ (M.submatrix r₀ c₀)⁻¹ *ᵥ (fun a ↦ M (r₀ a) j)
    have hfact := eq_sum_cramer_of_forall_borderSubmatrix_det_eq_zero M r₀ c₀ hdet hzero
    let L : Matrix m (Fin r) K := M.submatrix id c₀
    let R : Matrix (Fin r) n K := of fun b j ↦ u j b
    have hmul : M = L * R := by
      ext i j
      simpa [L, R, Matrix.mul_apply] using hfact i j
    rw [hmul]
    exact (rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)

end RankEquivalence

/-! ### 3. Combinatorial minor-choice and bordered-pair counts -/

section Counting

/-- The number of `(r + 1) × (r + 1)` minor index-set pairs in an `|m| × |n|` matrix is
`(|m| choose (r + 1)) * (|n| choose (r + 1))`. -/
theorem card_minorChoices_eq_choose_mul_choose {m n : Type*} [Fintype m] [Fintype n] (r : ℕ) :
    Fintype.card ({I : Finset m // I.card = r + 1} × {J : Finset n // J.card = r + 1}) =
      (Fintype.card m).choose (r + 1) * (Fintype.card n).choose (r + 1) := by
  rw [Fintype.card_prod, Fintype.card_finset_len, Fintype.card_finset_len]

private lemma card_subtype_not_mem_range {α : Type*} [Fintype α] {r : ℕ}
    (f : Fin r ↪ α) [Fintype {x : α // x ∉ Set.range f}] :
    Fintype.card {x : α // x ∉ Set.range f} = Fintype.card α - r := by
  classical
  rw [Fintype.card_subtype_compl (fun x ↦ x ∈ Set.range f),
    Fintype.card_congr (Equiv.ofInjective f f.injective).symm, Fintype.card_fin]

/-- The number of complementary bordered pairs `(i ∉ Set.range r₀, j ∉ Set.range c₀)` around an
`r × r` pivot `(r₀, c₀)` in an `|m| × |n|` matrix is `(|m| - r) * (|n| - r)`. -/
theorem card_borderPairs_eq_sub_mul_sub {m n : Type*} [Fintype m] [Fintype n]
    {r : ℕ} (r₀ : Fin r ↪ m) (c₀ : Fin r ↪ n)
    [Fintype {i : m // i ∉ Set.range r₀}] [Fintype {j : n // j ∉ Set.range c₀}] :
    Fintype.card ({i : m // i ∉ Set.range r₀} × {j : n // j ∉ Set.range c₀}) =
      (Fintype.card m - r) * (Fintype.card n - r) := by
  rw [Fintype.card_prod, card_subtype_not_mem_range r₀, card_subtype_not_mem_range c₀]

end Counting

/-! ### 4. Upper-triangular Cholesky bridge over `ℝ` -/

section UpperCholesky

/-- Every real positive-definite matrix `A` admits an upper-triangular Cholesky factorization
`Lᵀ * L = A` with strictly positive diagonal entries and unit determinant. -/
theorem PosDef.exists_upperTriangular_transpose_mul_eq {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) :
    ∃ L : Matrix (Fin p) (Fin p) ℝ,
      L.IsUpperTriangular ∧ (∀ i, 0 < L i i) ∧ Lᵀ * L = A ∧ IsUnit L.det := by
  let A' : TauCeti.PosDefMatrix p :=
    ⟨⟨A, isHermitian_iff_isSelfAdjoint.1 hA.isHermitian⟩, hA⟩
  let L₀ := TauCeti.cholesky A'
  have hL_tri : L₀.1ᵀ.IsUpperTriangular := L₀.2.1.transpose
  have hL_diag : ∀ i, 0 < L₀.1ᵀ i i := L₀.2.2
  refine ⟨L₀.1ᵀ, hL_tri, hL_diag, ?_, ?_⟩
  · simpa only [transpose_transpose] using TauCeti.cholesky_mul_transpose A'
  · rw [isUnit_iff_ne_zero]
    exact hL_tri.det_ne_zero_iff.mpr fun i ↦ (hL_diag i).ne'

/-- For any real positive-definite matrix `H`, its inverse `H⁻¹` is positive definite and admits an
upper-triangular Cholesky factorization `Lᵀ * L = H⁻¹` with strictly positive diagonal,
`(Lᵀ * L)⁻¹ = H`, and unit determinant. -/
theorem PosDef.exists_upperTriangular_transpose_mul_inv_eq {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hH : H.PosDef) :
    H⁻¹.PosDef ∧ ∃ L : Matrix (Fin p) (Fin p) ℝ,
      L.IsUpperTriangular ∧ (∀ i, 0 < L i i) ∧ Lᵀ * L = H⁻¹ ∧ (Lᵀ * L)⁻¹ = H ∧ IsUnit L.det := by
  have hHinv : H⁻¹.PosDef := hH.inv
  obtain ⟨L, htri, hdiag, hmul, hdet⟩ := PosDef.exists_upperTriangular_transpose_mul_eq hHinv
  refine ⟨hHinv, L, htri, hdiag, hmul, ?_, hdet⟩
  rw [hmul, nonsing_inv_nonsing_inv H (isUnit_iff_ne_zero.mpr hH.det_pos.ne')]

end UpperCholesky

/-! ### 5. Concrete `4 × 3` rational rank witnesses and real Cholesky witness -/

section Witnesses

/-- Rank-2 witness over `ℚ`: an explicit `4 × 3` matrix with nonzero top-left `2 × 2` minor and
both complementary `3 × 3` bordered minors equal to `0`, certifying `M.rank = 2` (and `M.rank ≤ 2`)
and that all `4` `3 × 3` minors vanish (compared against `2` bordered pairs). -/
theorem exists_rank_two_four_by_three_rat :
    ∃ (M : Matrix (Fin 4) (Fin 3) ℚ) (r₀ : Fin 2 ↪ Fin 4) (c₀ : Fin 2 ↪ Fin 3),
      (M.submatrix r₀ c₀).det ≠ 0 ∧
      (∀ (i : {i : Fin 4 // i ∉ Set.range r₀}) (j : {j : Fin 3 // j ∉ Set.range c₀}),
        (borderSubmatrix M r₀ c₀ i.1 j.1).det = 0) ∧
      M.rank = 2 ∧
      (∀ (row : Fin 3 ↪ Fin 4) (col : Fin 3 ↪ Fin 3), (M.submatrix row col).det = 0) ∧
      Fintype.card ({I : Finset (Fin 4) // I.card = 3} × {J : Finset (Fin 3) // J.card = 3}) = 4 ∧
      Fintype.card ({i : Fin 4 // i ∉ Set.range r₀} × {j : Fin 3 // j ∉ Set.range c₀}) = 2 := by
  let M : Matrix (Fin 4) (Fin 3) ℚ := of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 0 | 0, _ => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, _ => 1
    | 2, 0 => 1 | 2, 1 => 1 | 2, _ => 2
    | _, 0 => 2 | _, 1 => 1 | _, _ => 3
  let r₀ : Fin 2 ↪ Fin 4 := Fin.castLEEmb (by omega)
  let c₀ : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by omega)
  have hdet : (M.submatrix r₀ c₀).det ≠ 0 := by
    rw [det_fin_two]
    norm_num [M, r₀, c₀]
  have hbm : ∀ (i : {i : Fin 4 // i ∉ Set.range r₀}) (j : {j : Fin 3 // j ∉ Set.range c₀}),
      (borderSubmatrix M r₀ c₀ i.1 j.1).det = 0 := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi_ge : i = 2 ∨ i = 3 := by
      fin_cases i
      · exact absurd ⟨0, rfl⟩ hi
      · exact absurd ⟨1, rfl⟩ hi
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hj_eq : j = 2 := by
      fin_cases j
      · exact absurd ⟨0, rfl⟩ hj
      · exact absurd ⟨1, rfl⟩ hj
      · rfl
    subst hj_eq
    rcases hi_ge with rfl | rfl <;>
      · rw [borderSubmatrix_def, det_fin_three]
        simp [M, r₀, c₀, Fin.snoc]
        norm_num
  have hle : M.rank ≤ 2 :=
    (rank_le_iff_forall_borderSubmatrix_det_eq_zero M r₀ c₀ hdet).mpr hbm
  have hge : 2 ≤ M.rank :=
    le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨r₀, c₀, hdet⟩
  have hall : ∀ (row : Fin 3 ↪ Fin 4) (col : Fin 3 ↪ Fin 3), (M.submatrix row col).det = 0 :=
    (forall_submatrix_det_eq_zero_iff_forall_borderSubmatrix M r₀ c₀ hdet).mpr hbm
  have hcounts1 :
      Fintype.card ({I : Finset (Fin 4) // I.card = 3} × {J : Finset (Fin 3) // J.card = 3}) =
        4 := by
    rw [card_minorChoices_eq_choose_mul_choose]
    norm_num
  have hcounts2 :
      Fintype.card ({i : Fin 4 // i ∉ Set.range r₀} × {j : Fin 3 // j ∉ Set.range c₀}) = 2 := by
    rw [card_borderPairs_eq_sub_mul_sub]
    norm_num
  exact ⟨M, r₀, c₀, hdet, hbm, le_antisymm hle hge, hall, hcounts1, hcounts2⟩

/-- Rank-3 witness over `ℚ`: an explicit `4 × 3` matrix with nonzero top-left `2 × 2` minor and
a nonzero complementary `3 × 3` bordered minor, certifying `M.rank = 3`. -/
theorem exists_rank_three_four_by_three_rat :
    ∃ (M : Matrix (Fin 4) (Fin 3) ℚ) (r₀ : Fin 2 ↪ Fin 4) (c₀ : Fin 2 ↪ Fin 3)
      (i : {i : Fin 4 // i ∉ Set.range r₀}) (j : {j : Fin 3 // j ∉ Set.range c₀}),
      (M.submatrix r₀ c₀).det ≠ 0 ∧
      (borderSubmatrix M r₀ c₀ i.1 j.1).det ≠ 0 ∧
      M.rank = 3 := by
  let M : Matrix (Fin 4) (Fin 3) ℚ := of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 0 | 0, _ => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, _ => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, _ => 1
    | _, _ => 1
  let r₀ : Fin 2 ↪ Fin 4 := Fin.castLEEmb (by omega)
  let c₀ : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by omega)
  have hi2 : (2 : Fin 4) ∉ Set.range r₀ := by
    rintro ⟨k, hk⟩
    fin_cases k <;> simp [r₀] at hk
  have hj2 : (2 : Fin 3) ∉ Set.range c₀ := by
    rintro ⟨k, hk⟩
    fin_cases k <;> simp [c₀] at hk
  have hdet2 : (M.submatrix r₀ c₀).det ≠ 0 := by
    rw [det_fin_two]
    norm_num [M, r₀, c₀]
  have hdet3 : (borderSubmatrix M r₀ c₀ 2 2).det ≠ 0 := by
    rw [borderSubmatrix_def, det_fin_three]
    simp [M, r₀, c₀, Fin.snoc]
  have hgt : 2 < M.rank := by
    by_contra hle
    exact hdet3 ((rank_le_iff_forall_borderSubmatrix_det_eq_zero M r₀ c₀ hdet2).mp
      (not_lt.mp hle) ⟨2, hi2⟩ ⟨2, hj2⟩)
  exact ⟨M, r₀, c₀, ⟨2, hi2⟩, ⟨2, hj2⟩, hdet2, hdet3, le_antisymm M.rank_le_width hgt⟩

/-- Non-diagonal `2 × 2` real positive-definite witness exercising the upper-triangular Cholesky
inverse factorization `PaperLib.Matrix.PosDef.exists_upperTriangular_transpose_mul_inv_eq`. -/
theorem exists_upperTriangular_cholesky_fin_two :
    ∃ H L : Matrix (Fin 2) (Fin 2) ℝ,
      H.PosDef ∧ H⁻¹.PosDef ∧ L.IsUpperTriangular ∧ (∀ i, 0 < L i i) ∧
        Lᵀ * L = H⁻¹ ∧ (Lᵀ * L)⁻¹ = H ∧ IsUnit L.det := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := of fun i j ↦ if i = j then 2 else 1
  have hH_herm : H.IsHermitian := by
    ext i j
    simp [H, eq_comm]
  have hH : H.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hH_herm fun x hx ↦ ?_
    have hq : star x ⬝ᵥ H *ᵥ x = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [H, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0])
    rcases hne with h0 | h1
    · positivity
    · positivity
  obtain ⟨hHinv, L, htri, hdiag, hmul, hinv, hdet⟩ :=
    PosDef.exists_upperTriangular_transpose_mul_inv_eq hH
  exact ⟨H, L, hH, hHinv, htri, hdiag, hmul, hinv, hdet⟩

end Witnesses

end PaperLib.Matrix

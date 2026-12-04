module

public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Inverse Block Rank, Vertex-Separator Schur Bounds, and Generalized Nyström Recovery

This module develops four algebraic and rank-structural pillars underlying fast direct and
randomized solvers for sparse partitioned and block-tridiagonal linear systems inside
`namespace PaperLib.Matrix`:

1. **Fiedler–Markham and Gustafson–Robinson inverse block rank identities**:
   for an invertible `2 × 2` partitioned matrix `M = fromBlocks A B C D` over a field `K` with
   conformal inverse blocks `(W, X, Y, Z)`, the off-diagonal blocks conserve rank
   (`X.rank = B.rank`, `Y.rank = C.rank`), the opposite diagonal blocks obey exact rank-balance
   (complementary nullity) laws (`Fintype.card m + Z.rank = A.rank + Fintype.card n` and
   `W.rank + Fintype.card n = Fintype.card m + D.rank`), `Z` is invertible iff `A` is invertible,
   `W` is invertible iff `D` is invertible, and reindexing by `Equiv.sumCompl P` yields the
   complementary subset formulations for `(M⁻¹)_{P, Pᶜ}`, `(M⁻¹)_{Pᶜ, P}`, `(M⁻¹)_{Pᶜ, Pᶜ}`, and
   `(M⁻¹)_{P, P}`.
2. **Column/row support rank bounds and vertex-separator Schur-complement rank bounds**:
   clean finset column-support and row-support rank bounds (`rank_le_card_of_col_support_subset`,
   `rank_le_card_of_row_support_subset`), exact restriction of `L * N * R` to `(N)_{P, Pᶜ}` under
   separated coupling, and the vertex-separator off-diagonal Schur rank theorems
   (`rank_mul_inv_mul_le_card_col_separator`, `rank_mul_inv_mul_le_card_row_separator`) bounding
   `(L * M⁻¹ * R).rank ≤ Γ.card`.
3. **Matrix-free factored Schur-complement actions and exact generalized Nyström recovery**:
   forward and transpose matrix-free evaluations of `(D - B * M⁻¹ * C)` on sketch matrices via a
   factorization `M = L * U` (`sub_mul_inv_mul_of_eq_mul`, `transpose_sub_mul_inv_mul_of_eq_mul`,
   and their cascaded linear-solve forms), together with exact generalized Nyström recovery
   `(G * Ω) * (Ψᵀ * (G * Ω))⁻¹ * (Gᵀ * Ψ)ᵀ = G` over arbitrary commutative rings for factorized
   matrices `G = U * V` whenever `IsUnit (Ψᵀ * G * Ω)` (`generalized_nystrom_eq_of_eq_mul`) and
   over fields under `G.rank ≤ Fintype.card r` (`generalized_nystrom_eq_of_rank_le`).
4. **Concrete positive and sharpness witnesses over `ℚ`**:
   a `3 × 3` symmetric tridiagonal matrix over `ℚ` whose inverse has all nine entries strictly
   positive yet rank-`1` off-diagonal block on `{0}` vs `{1, 2}`, and a rank-`1` `2 × 2` matrix
   over `ℚ` with singular sketch `Ω = 0` where generalized Nyström recovery fails.

## Main results

* `PaperLib.Matrix.rank_toBlocks₁₂_inv`, `PaperLib.Matrix.rank_toBlocks₂₁_inv`,
  `PaperLib.Matrix.rank_toBlocks₂₂_inv_add_card`, `PaperLib.Matrix.rank_toBlocks₁₁_inv_add_card`,
  `PaperLib.Matrix.finrank_ker_toBlocks₂₂_inv_eq`, `PaperLib.Matrix.finrank_ker_toBlocks₁₁_inv_eq`,
  `PaperLib.Matrix.isUnit_toBlocks₂₂_inv_iff`, `PaperLib.Matrix.isUnit_toBlocks₁₁_inv_iff`:
  Fiedler–Markham / Gustafson–Robinson `2 × 2` inverse block rank, nullity, and complementary
  invertibility theorems.
* `PaperLib.Matrix.rank_submatrix_inv_compl_right`,
  `PaperLib.Matrix.rank_submatrix_inv_compl_left`,
  `PaperLib.Matrix.rank_submatrix_inv_compl_compl_add_card`,
  `PaperLib.Matrix.rank_submatrix_inv_self_add_card`: complementary subset rank conservation and
  diagonal balance for `M⁻¹`.
* `PaperLib.Matrix.rank_le_card_of_col_support_subset`,
  `PaperLib.Matrix.rank_le_card_of_row_support_subset`,
  `PaperLib.Matrix.mul_mul_eq_submatrix_compl_mul`,
  `PaperLib.Matrix.rank_mul_inv_mul_le_rank_submatrix_compl`,
  `PaperLib.Matrix.rank_mul_inv_mul_le_card_col_separator`,
  `PaperLib.Matrix.rank_mul_inv_mul_le_card_row_separator`: support bounds and vertex-separator
  rank bounds for off-diagonal Schur-complement products `L * M⁻¹ * R`.
* `PaperLib.Matrix.sub_mul_inv_mul_of_eq_mul`,
  `PaperLib.Matrix.transpose_sub_mul_inv_mul_of_eq_mul`,
  `PaperLib.Matrix.sub_mul_inv_mul_eq_of_eq_mul_isUnit`,
  `PaperLib.Matrix.transpose_sub_mul_inv_mul_eq_of_eq_mul_isUnit`,
  `PaperLib.Matrix.isUnit_transpose_mul_of_isUnit_sketch`,
  `PaperLib.Matrix.isUnit_mul_of_isUnit_sketch`,
  `PaperLib.Matrix.generalized_nystrom_eq_of_eq_mul`,
  `PaperLib.Matrix.rank_eq_card_of_rank_le_of_isUnit_sketch`,
  `PaperLib.Matrix.generalized_nystrom_eq_of_rank_le`: matrix-free factored Schur actions and
  exact generalized Nyström sketch recovery.
* `PaperLib.Matrix.exists_tridiag_fin_three_inv_dense_offDiag_rank_one`,
  `PaperLib.Matrix.exists_singular_sketch_nystrom_ne`: concrete positive and sharpness witnesses
  over `ℚ`.

## References

* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, DOI: `10.56021/9781421407944`.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, Philadelphia, PA, 2003,
  DOI: `10.1137/1.9780898718003`.
* M. Fiedler and T. L. Markham, *Completing a matrix when certain entries of its inverse are
  specified*, Linear Algebra Appl. (1986), DOI: `10.1016/0024-3795(86)90125-4`.
* G. Meurant, *A Review on the Inverse of Symmetric Tridiagonal and Block Tridiagonal Matrices*,
  SIAM J. Matrix Anal. Appl. (1992), DOI: `10.1137/0613045`.
* N. Halko, P.-G. Martinsson, and J. A. Tropp, *Finding Structure with Randomness: Probabilistic
  Algorithms for Constructing Approximate Matrix Decompositions*, SIAM Rev. (2011),
  DOI: `10.1137/090771806`.
* Y. Nakatsukasa, *Fast and stable randomized low-rank matrix approximation*, 2020,
  DOI: `10.48550/arxiv.2009.11392`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Fiedler–Markham and Gustafson–Robinson inverse block rank identities -/

section FiedlerMarkhamBlocks

variable {m n K : Type*} [Field K] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private theorem isUnit_iff_rank_eq_card_of_field {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k K) : IsUnit A ↔ A.rank = Fintype.card k := by
  refine ⟨rank_of_isUnit A, fun h ↦ ?_⟩
  exact (mulVec_injective_iff_isUnit.mp ((rank_eq_card_iff_mulVec_injective A).mp h))

private lemma mul_toBlocks_inv_eq {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K}
    {D : Matrix n n K} (hM : IsUnit (fromBlocks A B C D)) :
    (A * ((fromBlocks A B C D)⁻¹).toBlocks₁₁ + B * ((fromBlocks A B C D)⁻¹).toBlocks₂₁ = 1 ∧
      A * ((fromBlocks A B C D)⁻¹).toBlocks₁₂ + B * ((fromBlocks A B C D)⁻¹).toBlocks₂₂ = 0) ∧
    (C * ((fromBlocks A B C D)⁻¹).toBlocks₁₁ + D * ((fromBlocks A B C D)⁻¹).toBlocks₂₁ = 0 ∧
      C * ((fromBlocks A B C D)⁻¹).toBlocks₁₂ + D * ((fromBlocks A B C D)⁻¹).toBlocks₂₂ = 1) := by
  let M := fromBlocks A B C D
  have hmul : M * fromBlocks (M⁻¹).toBlocks₁₁ (M⁻¹).toBlocks₁₂ (M⁻¹).toBlocks₂₁
      (M⁻¹).toBlocks₂₂ = 1 := by
    rw [fromBlocks_toBlocks M⁻¹]
    exact mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM)
  rw [fromBlocks_multiply, ← fromBlocks_one] at hmul
  rcases fromBlocks_inj.mp hmul with ⟨h11, h12, h21, h22⟩
  exact ⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩

/-- **Fiedler–Markham `(1,2)` inverse block rank theorem**: over a field `K`, for any invertible
`2 × 2` block matrix `M = fromBlocks A B C D`, the upper-right block `(M⁻¹).toBlocks₁₂` of its
inverse has the same rank as `B`, without assuming invertibility of `A` or `D`. -/
theorem rank_toBlocks₁₂_inv {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K}
    {D : Matrix n n K} (hM : IsUnit (fromBlocks A B C D)) :
    ((fromBlocks A B C D)⁻¹).toBlocks₁₂.rank = B.rank := by
  obtain ⟨⟨-, hAX⟩, ⟨-, hCX⟩⟩ := mul_toBlocks_inv_eq hM
  have hMdet : IsUnit (fromBlocks A B C D).det := (isUnit_iff_isUnit_det _).mp hM
  have hprod : fromBlocks A B C D *
      fromBlocks ((fromBlocks A B C D)⁻¹).toBlocks₁₂ (0 : Matrix m n K)
        ((fromBlocks A B C D)⁻¹).toBlocks₂₂ (1 : Matrix n n K) =
      fromBlocks (0 : Matrix m n K) B (1 : Matrix n n K) D := by
    simp [fromBlocks_multiply, hAX, hCX]
  have hswap : (fromBlocks (1 : Matrix n n K) D (0 : Matrix m n K) B).submatrix
      (Equiv.sumComm m n) (Equiv.refl (n ⊕ n)) =
      fromBlocks (0 : Matrix m n K) B (1 : Matrix n n K) D := by
    ext (i | i) (j | j) <;> rfl
  have hr := congrArg Matrix.rank hprod
  rw [rank_mul_eq_right_of_isUnit_det _ _ hMdet,
    rank_fromBlocks_eq_add_card_of_isUnit₂₂ _ (0 : Matrix m n K) _ isUnit_one,
    ← hswap, rank_submatrix,
    rank_fromBlocks_eq_card_add_of_isUnit₁₁ D (0 : Matrix m n K) B isUnit_one] at hr
  simp only [Matrix.zero_mul, sub_zero] at hr
  omega

/-- **Fiedler–Markham `(2,1)` inverse block rank theorem**: over a field `K`, for any invertible
`2 × 2` block matrix `M = fromBlocks A B C D`, the lower-left block `(M⁻¹).toBlocks₂₁` of its
inverse has the same rank as `C`. -/
theorem rank_toBlocks₂₁_inv {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K}
    {D : Matrix n n K} (hM : IsUnit (fromBlocks A B C D)) :
    ((fromBlocks A B C D)⁻¹).toBlocks₂₁.rank = C.rank := by
  have hMT : IsUnit (fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ) := by
    rw [← fromBlocks_transpose, isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
    exact hM
  have hblock : (((fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ)⁻¹).toBlocks₁₂)ᵀ =
      ((fromBlocks A B C D)⁻¹).toBlocks₂₁ := by
    rw [← fromBlocks_transpose, ← transpose_nonsing_inv]
    rfl
  calc
    ((fromBlocks A B C D)⁻¹).toBlocks₂₁.rank
      = ((((fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ)⁻¹).toBlocks₁₂)ᵀ).rank := by rw [hblock]
    _ = ((fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ)⁻¹).toBlocks₁₂.rank := rank_transpose _
    _ = Cᵀ.rank := rank_toBlocks₁₂_inv hMT
    _ = C.rank := rank_transpose C

/-- **Gustafson–Robinson / Fiedler–Markham `(2,2)` inverse block rank-balance identity**: for any
invertible `M = fromBlocks A B C D` over a field `K`,
`Fintype.card m + ((M⁻¹).toBlocks₂₂).rank = A.rank + Fintype.card n`. -/
theorem rank_toBlocks₂₂_inv_add_card {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K}
    {D : Matrix n n K} (hM : IsUnit (fromBlocks A B C D)) :
    Fintype.card m + ((fromBlocks A B C D)⁻¹).toBlocks₂₂.rank = A.rank + Fintype.card n := by
  obtain ⟨⟨-, hAX⟩, ⟨-, hCX⟩⟩ := mul_toBlocks_inv_eq hM
  have hMdet : IsUnit (fromBlocks A B C D).det := (isUnit_iff_isUnit_det _).mp hM
  have hprod : fromBlocks A B C D *
      fromBlocks (1 : Matrix m m K) ((fromBlocks A B C D)⁻¹).toBlocks₁₂
        (0 : Matrix n m K) ((fromBlocks A B C D)⁻¹).toBlocks₂₂ =
      fromBlocks A (0 : Matrix m n K) C (1 : Matrix n n K) := by
    simp [fromBlocks_multiply, hAX, hCX]
  have hr := congrArg Matrix.rank hprod
  rw [rank_mul_eq_right_of_isUnit_det _ _ hMdet,
    rank_fromBlocks_eq_card_add_of_isUnit₁₁ _ (0 : Matrix n m K) _ isUnit_one,
    rank_fromBlocks_eq_add_card_of_isUnit₂₂ A (0 : Matrix m n K) C isUnit_one] at hr
  simpa only [Matrix.zero_mul, sub_zero] using hr

/-- **Gustafson–Robinson / Fiedler–Markham `(1,1)` inverse block rank-balance identity**: for any
invertible `M = fromBlocks A B C D` over a field `K`,
`((M⁻¹).toBlocks₁₁).rank + Fintype.card n = Fintype.card m + D.rank`. -/
theorem rank_toBlocks₁₁_inv_add_card {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K}
    {D : Matrix n n K} (hM : IsUnit (fromBlocks A B C D)) :
    ((fromBlocks A B C D)⁻¹).toBlocks₁₁.rank + Fintype.card n = Fintype.card m + D.rank := by
  obtain ⟨⟨hAW, -⟩, ⟨hCW, -⟩⟩ := mul_toBlocks_inv_eq hM
  have hMdet : IsUnit (fromBlocks A B C D).det := (isUnit_iff_isUnit_det _).mp hM
  have hprod : fromBlocks A B C D *
      fromBlocks ((fromBlocks A B C D)⁻¹).toBlocks₁₁ (0 : Matrix m n K)
        ((fromBlocks A B C D)⁻¹).toBlocks₂₁ (1 : Matrix n n K) =
      fromBlocks (1 : Matrix m m K) B (0 : Matrix n m K) D := by
    simp [fromBlocks_multiply, hAW, hCW]
  have hr := congrArg Matrix.rank hprod
  rw [rank_mul_eq_right_of_isUnit_det _ _ hMdet,
    rank_fromBlocks_eq_add_card_of_isUnit₂₂ _ (0 : Matrix m n K) _ isUnit_one,
    rank_fromBlocks_eq_card_add_of_isUnit₁₁ B (0 : Matrix n m K) D isUnit_one] at hr
  simpa only [Matrix.zero_mul, sub_zero] using hr

/-- **Complementary `(2,2)`–`(1,1)` nullity identity**: for any invertible `M = fromBlocks A B C D`
over a field `K`, the `(2,2)` block of `M⁻¹` has the same kernel dimension as `A`. -/
theorem finrank_ker_toBlocks₂₂_inv_eq {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K}
    {D : Matrix n n K} (hM : IsUnit (fromBlocks A B C D)) :
    Module.finrank K (LinearMap.ker ((fromBlocks A B C D)⁻¹).toBlocks₂₂.mulVecLin) =
      Module.finrank K (LinearMap.ker A.mulVecLin) := by
  have hbal := rank_toBlocks₂₂_inv_add_card hM
  have hZ := LinearMap.finrank_range_add_finrank_ker
    ((fromBlocks A B C D)⁻¹).toBlocks₂₂.mulVecLin
  have hA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hZ hA
  change ((fromBlocks A B C D)⁻¹).toBlocks₂₂.rank + _ = _ at hZ
  change A.rank + _ = _ at hA
  omega

/-- **Complementary `(1,1)`–`(2,2)` nullity identity**: for any invertible `M = fromBlocks A B C D`
over a field `K`, the `(1,1)` block of `M⁻¹` has the same kernel dimension as `D`. -/
theorem finrank_ker_toBlocks₁₁_inv_eq {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K}
    {D : Matrix n n K} (hM : IsUnit (fromBlocks A B C D)) :
    Module.finrank K (LinearMap.ker ((fromBlocks A B C D)⁻¹).toBlocks₁₁.mulVecLin) =
      Module.finrank K (LinearMap.ker D.mulVecLin) := by
  have hbal := rank_toBlocks₁₁_inv_add_card hM
  have hW := LinearMap.finrank_range_add_finrank_ker
    ((fromBlocks A B C D)⁻¹).toBlocks₁₁.mulVecLin
  have hD := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hW hD
  change ((fromBlocks A B C D)⁻¹).toBlocks₁₁.rank + _ = _ at hW
  change D.rank + _ = _ at hD
  omega

/-- **Complementary `(2,2)`–`(1,1)` block invertibility**: for an invertible `2 × 2` block matrix
`M = fromBlocks A B C D` over a field `K`, the `(2,2)` block of `M⁻¹` is invertible if and only if
`A` is invertible. -/
theorem isUnit_toBlocks₂₂_inv_iff {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K}
    {D : Matrix n n K} (hM : IsUnit (fromBlocks A B C D)) :
    IsUnit ((fromBlocks A B C D)⁻¹).toBlocks₂₂ ↔ IsUnit A := by
  rw [isUnit_iff_rank_eq_card_of_field, isUnit_iff_rank_eq_card_of_field]
  have hbal := rank_toBlocks₂₂_inv_add_card hM
  omega

/-- **Complementary `(1,1)`–`(2,2)` block invertibility**: for an invertible `2 × 2` block matrix
`M = fromBlocks A B C D` over a field `K`, the `(1,1)` block of `M⁻¹` is invertible if and only if
`D` is invertible. -/
theorem isUnit_toBlocks₁₁_inv_iff {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K}
    {D : Matrix n n K} (hM : IsUnit (fromBlocks A B C D)) :
    IsUnit ((fromBlocks A B C D)⁻¹).toBlocks₁₁ ↔ IsUnit D := by
  rw [isUnit_iff_rank_eq_card_of_field, isUnit_iff_rank_eq_card_of_field]
  have hbal := rank_toBlocks₁₁_inv_add_card hM
  omega

end FiedlerMarkhamBlocks

section FiedlerMarkhamSubmatrix

variable {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]

private lemma isUnit_fromBlocks_submatrix_equiv {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] {M : Matrix ι ι K} (e : p ⊕ q ≃ ι) (hM : IsUnit M) :
    IsUnit (fromBlocks (M.submatrix e e).toBlocks₁₁ (M.submatrix e e).toBlocks₁₂
      (M.submatrix e e).toBlocks₂₁ (M.submatrix e e).toBlocks₂₂) := by
  rw [fromBlocks_toBlocks]
  exact (isUnit_submatrix_equiv e e).mpr hM

/-- **Complementary off-diagonal subset rank conservation (`P × Pᶜ`)**: over a field `K`, for any
invertible matrix `M : Matrix ι ι K` and predicate `P : ι → Prop`, the `P × Pᶜ` off-diagonal
submatrix of `M⁻¹` has the same rank as the `P × Pᶜ` submatrix of `M`. -/
theorem rank_submatrix_inv_compl_right {M : Matrix ι ι K} (P : ι → Prop)
    [Fintype {j // ¬P j}] (hM : IsUnit M) :
    ((M⁻¹).submatrix (Subtype.val : {i // P i} → ι) (Subtype.val : {j // ¬P j} → ι)).rank =
      (M.submatrix (Subtype.val : {i // P i} → ι) (Subtype.val : {j // ¬P j} → ι)).rank := by
  have : Fintype {i // P i} := Fintype.ofFinite _
  let e : {i // P i} ⊕ {j // ¬P j} ≃ ι := @Equiv.sumCompl ι P (Classical.decPred P)
  have hr := rank_toBlocks₁₂_inv (isUnit_fromBlocks_submatrix_equiv e hM)
  rwa [fromBlocks_toBlocks, inv_submatrix_equiv M e e] at hr

/-- **Complementary off-diagonal subset rank conservation (`Pᶜ × P`)**: over a field `K`, for any
invertible matrix `M : Matrix ι ι K` and predicate `P : ι → Prop`, the `Pᶜ × P` off-diagonal
submatrix of `M⁻¹` has the same rank as the `Pᶜ × P` submatrix of `M`. -/
theorem rank_submatrix_inv_compl_left {M : Matrix ι ι K} (P : ι → Prop)
    [Fintype {j // P j}] (hM : IsUnit M) :
    ((M⁻¹).submatrix (Subtype.val : {i // ¬P i} → ι) (Subtype.val : {j // P j} → ι)).rank =
      (M.submatrix (Subtype.val : {i // ¬P i} → ι) (Subtype.val : {j // P j} → ι)).rank := by
  have : Fintype {i // ¬P i} := Fintype.ofFinite _
  let e : {j // P j} ⊕ {i // ¬P i} ≃ ι := @Equiv.sumCompl ι P (Classical.decPred P)
  have hr := rank_toBlocks₂₁_inv (isUnit_fromBlocks_submatrix_equiv e hM)
  rwa [fromBlocks_toBlocks, inv_submatrix_equiv M e e] at hr

/-- **Complementary principal subset rank balance (`Pᶜ × Pᶜ` vs `P × P`)**: over a field `K`, for
any invertible `M : Matrix ι ι K` and `P : ι → Prop`,
`Fintype.card {i // P i} + ((M⁻¹)_{Pᶜ, Pᶜ}).rank = (M_{P, P}).rank + Fintype.card {j // ¬P j}`. -/
theorem rank_submatrix_inv_compl_compl_add_card {M : Matrix ι ι K} (P : ι → Prop)
    [Fintype {i // P i}] [Fintype {j // ¬P j}] (hM : IsUnit M) :
    Fintype.card {i // P i} +
        ((M⁻¹).submatrix (Subtype.val : {j // ¬P j} → ι) (Subtype.val : {j // ¬P j} → ι)).rank =
      (M.submatrix (Subtype.val : {i // P i} → ι) (Subtype.val : {i // P i} → ι)).rank +
        Fintype.card {j // ¬P j} := by
  let e : {i // P i} ⊕ {j // ¬P j} ≃ ι := @Equiv.sumCompl ι P (Classical.decPred P)
  have hr := rank_toBlocks₂₂_inv_add_card (isUnit_fromBlocks_submatrix_equiv e hM)
  rwa [fromBlocks_toBlocks, inv_submatrix_equiv M e e] at hr

/-- **Complementary principal subset rank balance (`P × P` vs `Pᶜ × Pᶜ`)**: over a field `K`, for
any invertible `M : Matrix ι ι K` and `P : ι → Prop`,
`((M⁻¹)_{P, P}).rank + Fintype.card {j // ¬P j} = Fintype.card {i // P i} + (M_{Pᶜ, Pᶜ}).rank`. -/
theorem rank_submatrix_inv_self_add_card {M : Matrix ι ι K} (P : ι → Prop)
    [Fintype {i // P i}] [Fintype {j // ¬P j}] (hM : IsUnit M) :
    ((M⁻¹).submatrix (Subtype.val : {i // P i} → ι) (Subtype.val : {i // P i} → ι)).rank +
        Fintype.card {j // ¬P j} =
      Fintype.card {i // P i} +
        (M.submatrix (Subtype.val : {j // ¬P j} → ι) (Subtype.val : {j // ¬P j} → ι)).rank := by
  let e : {i // P i} ⊕ {j // ¬P j} ≃ ι := @Equiv.sumCompl ι P (Classical.decPred P)
  have hr := rank_toBlocks₁₁_inv_add_card (isUnit_fromBlocks_submatrix_equiv e hM)
  rwa [fromBlocks_toBlocks, inv_submatrix_equiv M e e] at hr

end FiedlerMarkhamSubmatrix

/-! ### 2. Column/row support rank bounds and vertex-separator Schur-complement rank bounds -/

section SupportRank

variable {m n R : Type*} [CommSemiring R] [StrongRankCondition R] [Fintype n]

/-- **Column-support rank bound**: over a commutative semiring satisfying the strong rank condition,
if every entry of `A : Matrix m n R` outside a column finset `s : Finset n` vanishes, then
`A.rank ≤ s.card`. -/
theorem rank_le_card_of_col_support_subset (A : Matrix m n R) (s : Finset n)
    (hs : ∀ i j, j ∉ s → A i j = 0) : A.rank ≤ s.card := by
  classical
  let E : Matrix {j // j ∈ s} n R := Matrix.of fun a j ↦ if (a : n) = j then 1 else 0
  have hAE : A.submatrix id Subtype.val * E = A := by
    ext i j
    simp only [E, Matrix.mul_apply, submatrix_apply, id_eq, of_apply]
    by_cases hj : j ∈ s
    · rw [Fintype.sum_eq_single (⟨j, hj⟩ : {x // x ∈ s})
        (fun a ha ↦ by rw [ite_eq_right (fun he ↦ ha (Subtype.ext he)), mul_zero]),
        ite_eq_left rfl, mul_one]
    · rw [hs i j hj, Finset.sum_eq_zero]
      intro a _
      rw [ite_eq_right (fun he : (a : n) = j ↦ hj (he ▸ a.2)), mul_zero]
  calc
    A.rank = (A.submatrix id Subtype.val * E).rank := by rw [hAE]
    _ ≤ (A.submatrix id Subtype.val).rank := rank_mul_le_left _ _
    _ ≤ Fintype.card {j // j ∈ s} := rank_le_card_width _
    _ = s.card := Fintype.card_coe s

/-- **Row-support rank bound**: over a commutative semiring satisfying the strong rank condition,
if every entry of `A : Matrix m n R` outside a row finset `s : Finset m` vanishes, then
`A.rank ≤ s.card`. -/
theorem rank_le_card_of_row_support_subset (A : Matrix m n R) (s : Finset m)
    (hs : ∀ i j, i ∉ s → A i j = 0) : A.rank ≤ s.card := by
  refine A.rank_le_card_of_support_subset s ?_
  rw [Function.support_subset_iff']
  intro i hi
  ext j
  exact hs i j hi

end SupportRank

section OffDiagCouplingProduct

variable {F ι B R : Type*} [Semiring R] [Fintype ι]

/-- **Separated boundary-coupling restriction**: over any semiring `R`, if `L : Matrix F ι R`
vanishes on `Pᶜ` and `R₀ : Matrix ι B R` vanishes on `P`, then `L * N * R₀` factors exclusively
through the `P × Pᶜ` off-diagonal submatrix of `N`. -/
theorem mul_mul_eq_submatrix_compl_mul {L : Matrix F ι R} (N : Matrix ι ι R) {R₀ : Matrix ι B R}
    (P : ι → Prop) [Fintype {i // P i}] [Fintype {j // ¬P j}]
    (hL : ∀ i k, ¬P k → L i k = 0) (hR : ∀ k j, P k → R₀ k j = 0) :
    L * N * R₀ =
      L.submatrix id (Subtype.val : {i // P i} → ι) *
        N.submatrix (Subtype.val : {i // P i} → ι) (Subtype.val : {j // ¬P j} → ι) *
        R₀.submatrix (Subtype.val : {j // ¬P j} → ι) id := by
  let e : {i // P i} ⊕ {j // ¬P j} ≃ ι := @Equiv.sumCompl ι P (Classical.decPred P)
  ext i j
  simp only [Matrix.mul_apply, submatrix_apply, id_eq]
  rw [← e.sum_comp]
  simp only [Fintype.sum_sum_type]
  have hright : ∑ x : {j // ¬P j}, (∑ k : ι, L i k * N k (e (Sum.inr x))) * R₀ (e (Sum.inr x)) j =
      ∑ x : {j // ¬P j}, (∑ y : {i // P i}, L i y.1 * N y.1 x.1) * R₀ x.1 j := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [e, Equiv.sumCompl_apply_inr]
    congr 1
    rw [← (@Equiv.sumCompl ι P (Classical.decPred P)).sum_comp, Fintype.sum_sum_type]
    simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {j // ¬P j}))
      (fun z _ ↦ by rw [hL i z.1 z.2, zero_mul]), add_zero]
  have hleft : ∑ x : {i // P i}, (∑ k : ι, L i k * N k (e (Sum.inl x))) * R₀ (e (Sum.inl x)) j =
      0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      simp only [e, Equiv.sumCompl_apply_inl]
      rw [hR x.1 j x.2, mul_zero]
  rw [hleft, zero_add, hright]

end OffDiagCouplingProduct

section SeparatorSchurRank

variable {F ι B K : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype B]

/-- **Off-diagonal Schur-complement rank reduction**: over a field `K`, if `M : Matrix ι ι K` is
invertible, `L` couples only to `P`, and `R` couples only from `Pᶜ`, then the rank of
`L * M⁻¹ * R` is bounded above by the rank of `M_{P, Pᶜ}`. -/
theorem rank_mul_inv_mul_le_rank_submatrix_compl {M : Matrix ι ι K} {L : Matrix F ι K}
    {R : Matrix ι B K} (P : ι → Prop) [Fintype {j // ¬P j}]
    (hM : IsUnit M) (hL : ∀ i k, ¬P k → L i k = 0) (hR : ∀ k j, P k → R k j = 0) :
    (L * M⁻¹ * R).rank ≤
      (M.submatrix (Subtype.val : {i // P i} → ι) (Subtype.val : {j // ¬P j} → ι)).rank := by
  have : Fintype {i // P i} := Fintype.ofFinite _
  rw [mul_mul_eq_submatrix_compl_mul M⁻¹ P hL hR]
  calc
    (L.submatrix id (Subtype.val : {i // P i} → ι) *
        (M⁻¹).submatrix (Subtype.val : {i // P i} → ι) (Subtype.val : {j // ¬P j} → ι) *
        R.submatrix (Subtype.val : {j // ¬P j} → ι) id).rank
      ≤ (L.submatrix id (Subtype.val : {i // P i} → ι) *
          (M⁻¹).submatrix (Subtype.val : {i // P i} → ι) (Subtype.val : {j // ¬P j} → ι)).rank :=
        rank_mul_le_left _ _
    _ ≤ ((M⁻¹).submatrix (Subtype.val : {i // P i} → ι) (Subtype.val : {j // ¬P j} → ι)).rank :=
        rank_mul_le_right _ _
    _ = (M.submatrix (Subtype.val : {i // P i} → ι) (Subtype.val : {j // ¬P j} → ι)).rank :=
        rank_submatrix_inv_compl_right P hM

/-- **Vertex-separator off-diagonal Schur rank theorem (column separator)**: over a field `K`, if
`M : Matrix ι ι K` is invertible, `L` vanishes outside `P`, `R` vanishes on `P`, and every nonzero
entry `M k₁ k₂ ≠ 0` from `k₁ ∈ P` to `k₂ ∉ P` satisfies `k₂ ∈ Γ`, then
`(L * M⁻¹ * R).rank ≤ Γ.card`. -/
theorem rank_mul_inv_mul_le_card_col_separator {M : Matrix ι ι K} {L : Matrix F ι K}
    {R : Matrix ι B K} {P : ι → Prop} {Γ : Finset ι} (hM : IsUnit M)
    (hL : ∀ i k, ¬P k → L i k = 0) (hR : ∀ k j, P k → R k j = 0)
    (hsep : ∀ k₁ k₂, P k₁ → ¬P k₂ → k₂ ∉ Γ → M k₁ k₂ = 0) :
    (L * M⁻¹ * R).rank ≤ Γ.card := by
  classical
  let Γc : Finset {j // ¬P j} := Finset.univ.filter fun j : {j // ¬P j} ↦ (j : ι) ∈ Γ
  have hcard : Γc.card ≤ Γ.card :=
    Finset.card_le_card_of_injOn Subtype.val
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
  refine (rank_mul_inv_mul_le_rank_submatrix_compl P hM hL hR).trans ?_
  refine (rank_le_card_of_col_support_subset _ Γc ?_).trans hcard
  intro i j hj
  have hjΓ : (j : ι) ∉ Γ := fun hmem ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩)
  exact hsep i.1 j.1 i.2 j.2 hjΓ

/-- **Vertex-separator off-diagonal Schur rank theorem (row separator)**: over a field `K`, if
`M : Matrix ι ι K` is invertible, `L` vanishes outside `P`, `R` vanishes on `P`, and every nonzero
entry `M k₁ k₂ ≠ 0` from `k₁ ∈ P` to `k₂ ∉ P` satisfies `k₁ ∈ Γ`, then
`(L * M⁻¹ * R).rank ≤ Γ.card`. -/
theorem rank_mul_inv_mul_le_card_row_separator {M : Matrix ι ι K} {L : Matrix F ι K}
    {R : Matrix ι B K} {P : ι → Prop} {Γ : Finset ι} (hM : IsUnit M)
    (hL : ∀ i k, ¬P k → L i k = 0) (hR : ∀ k j, P k → R k j = 0)
    (hsep : ∀ k₁ k₂, P k₁ → ¬P k₂ → k₁ ∉ Γ → M k₁ k₂ = 0) :
    (L * M⁻¹ * R).rank ≤ Γ.card := by
  classical
  let Γr : Finset {i // P i} := Finset.univ.filter fun i : {i // P i} ↦ (i : ι) ∈ Γ
  have hcard : Γr.card ≤ Γ.card :=
    Finset.card_le_card_of_injOn Subtype.val
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
  refine (rank_mul_inv_mul_le_rank_submatrix_compl P hM hL hR).trans ?_
  refine (rank_le_card_of_row_support_subset _ Γr ?_).trans hcard
  intro i j hi
  have hiΓ : (i : ι) ∉ Γ := fun hmem ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)
  exact hsep i.1 j.1 i.2 j.2 hiΓ

end SeparatorSchurRank

/-! ### 3. Matrix-free Schur action and generalized Nyström exact sketch recovery -/

section FactoredSchurAction

variable {ι m n R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- **Matrix-free forward Schur-complement action**: over any commutative ring `R`, if `M = L * U`
(such as a sparse LU factorization), then `(D - B * M⁻¹ * C) * Ω` evaluates via right-to-left
factored multiplications `D * Ω - B * (U⁻¹ * (L⁻¹ * (C * Ω)))` without forming `M⁻¹`. -/
theorem sub_mul_inv_mul_of_eq_mul {p : Type*} [Fintype n] (D : Matrix m n R) (B : Matrix m ι R)
    (C : Matrix ι n R) (Ω : Matrix n p R) {M L U : Matrix ι ι R} (hM : M = L * U) :
    (D - B * M⁻¹ * C) * Ω = D * Ω - B * (U⁻¹ * (L⁻¹ * (C * Ω))) := by
  rw [hM, Matrix.mul_inv_rev, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

/-- **Matrix-free transpose Schur-complement action**: over any commutative ring `R`, if
`M = L * U`, then `(D - B * M⁻¹ * C)ᵀ * Ψ = Dᵀ * Ψ - Cᵀ * ((L⁻¹)ᵀ * ((U⁻¹)ᵀ * (Bᵀ * Ψ)))`. -/
theorem transpose_sub_mul_inv_mul_of_eq_mul {q : Type*} [Fintype m] (D : Matrix m n R)
    (B : Matrix m ι R) (C : Matrix ι n R) (Ψ : Matrix m q R) {M L U : Matrix ι ι R}
    (hM : M = L * U) :
    (D - B * M⁻¹ * C)ᵀ * Ψ = Dᵀ * Ψ - Cᵀ * ((L⁻¹)ᵀ * ((U⁻¹)ᵀ * (Bᵀ * Ψ))) := by
  rw [hM, Matrix.mul_inv_rev, transpose_sub, transpose_mul, transpose_mul, transpose_mul,
    Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

/-- **Matrix-free forward Schur action via cascaded linear solves**: over a commutative ring `R`,
if `M = L * U` with `IsUnit L` and `IsUnit U`, and `Z, W` solve `L * Z = C * Ω` and `U * W = Z`,
then `(D - B * M⁻¹ * C) * Ω = D * Ω - B * W`. -/
theorem sub_mul_inv_mul_eq_of_eq_mul_isUnit {p : Type*} [Fintype n] (D : Matrix m n R)
    (B : Matrix m ι R) {C : Matrix ι n R} {Ω : Matrix n p R} {M L U : Matrix ι ι R}
    {Z W : Matrix ι p R} (hM : M = L * U) (hL : IsUnit L) (hU : IsUnit U)
    (hZ : L * Z = C * Ω) (hW : U * W = Z) :
    (D - B * M⁻¹ * C) * Ω = D * Ω - B * W := by
  have hLdet : IsUnit L.det := (isUnit_iff_isUnit_det L).mp hL
  have hUdet : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hU
  rw [sub_mul_inv_mul_of_eq_mul D B C Ω hM, ← hZ, nonsing_inv_mul_cancel_left L Z hLdet,
    ← hW, nonsing_inv_mul_cancel_left U W hUdet]

/-- **Matrix-free transpose Schur action via cascaded adjoint solves**: over a commutative ring `R`,
if `M = L * U` with `IsUnit L` and `IsUnit U`, and `Z, W` solve `Uᵀ * Z = Bᵀ * Ψ` and
`Lᵀ * W = Z`, then `(D - B * M⁻¹ * C)ᵀ * Ψ = Dᵀ * Ψ - Cᵀ * W`. -/
theorem transpose_sub_mul_inv_mul_eq_of_eq_mul_isUnit {q : Type*} [Fintype m] (D : Matrix m n R)
    {B : Matrix m ι R} (C : Matrix ι n R) {Ψ : Matrix m q R} {M L U : Matrix ι ι R}
    {Z W : Matrix ι q R} (hM : M = L * U) (hL : IsUnit L) (hU : IsUnit U)
    (hZ : Uᵀ * Z = Bᵀ * Ψ) (hW : Lᵀ * W = Z) :
    (D - B * M⁻¹ * C)ᵀ * Ψ = Dᵀ * Ψ - Cᵀ * W := by
  have hLTdet : IsUnit Lᵀ.det := by
    rw [det_transpose]
    exact (isUnit_iff_isUnit_det L).mp hL
  have hUTdet : IsUnit Uᵀ.det := by
    rw [det_transpose]
    exact (isUnit_iff_isUnit_det U).mp hU
  rw [transpose_sub_mul_inv_mul_of_eq_mul D B C Ψ hM, transpose_nonsing_inv, transpose_nonsing_inv,
    ← hZ, nonsing_inv_mul_cancel_left Uᵀ Z hUTdet, ← hW, nonsing_inv_mul_cancel_left Lᵀ W hLTdet]

end FactoredSchurAction

section GeneralizedNystromCommRing

variable {m n r R : Type*} [CommRing R] [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]

/-- If `G = U * V` over a commutative ring `R` and the `r × r` bilinear sketch `Ψᵀ * G * Ω` is a
unit, then the left compressed factor `Ψᵀ * U` is a unit. -/
theorem isUnit_transpose_mul_of_isUnit_sketch {G : Matrix m n R} {U : Matrix m r R}
    {V : Matrix r n R} {Ω : Matrix n r R} {Ψ : Matrix m r R} (hG : G = U * V)
    (hCore : IsUnit (Ψᵀ * G * Ω)) : IsUnit (Ψᵀ * U) := by
  have hfact : Ψᵀ * G * Ω = (Ψᵀ * U) * (V * Ω) := by
    rw [hG]
    simp only [Matrix.mul_assoc]
  have hdet : IsUnit ((Ψᵀ * U).det * (V * Ω).det) := by
    rw [← det_mul, ← hfact]
    exact (isUnit_iff_isUnit_det _).mp hCore
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hdet)

/-- If `G = U * V` over a commutative ring `R` and the `r × r` bilinear sketch `Ψᵀ * G * Ω` is a
unit, then the right compressed factor `V * Ω` is a unit. -/
theorem isUnit_mul_of_isUnit_sketch {G : Matrix m n R} {U : Matrix m r R}
    {V : Matrix r n R} {Ω : Matrix n r R} {Ψ : Matrix m r R} (hG : G = U * V)
    (hCore : IsUnit (Ψᵀ * G * Ω)) : IsUnit (V * Ω) := by
  have hfact : Ψᵀ * G * Ω = (Ψᵀ * U) * (V * Ω) := by
    rw [hG]
    simp only [Matrix.mul_assoc]
  have hdet : IsUnit ((Ψᵀ * U).det * (V * Ω).det) := by
    rw [← det_mul, ← hfact]
    exact (isUnit_iff_isUnit_det _).mp hCore
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hdet)

/-- **Exact generalized Nyström recovery over a commutative ring**: if `G : Matrix m n R` factors
through `r` as `G = U * V` and dual sketches `Ω : Matrix n r R`, `Ψ : Matrix m r R` have invertible
`r × r` core `Ψᵀ * G * Ω`, then `(G * Ω) * (Ψᵀ * (G * Ω))⁻¹ * (Gᵀ * Ψ)ᵀ = G`. -/
theorem generalized_nystrom_eq_of_eq_mul {G : Matrix m n R} {U : Matrix m r R}
    {V : Matrix r n R} {Ω : Matrix n r R} {Ψ : Matrix m r R} (hG : G = U * V)
    (hCore : IsUnit (Ψᵀ * G * Ω)) :
    (G * Ω) * (Ψᵀ * (G * Ω))⁻¹ * (Gᵀ * Ψ)ᵀ = G := by
  have hPU : IsUnit (Ψᵀ * U).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_of_isUnit_sketch hG hCore)
  have hVO : IsUnit (V * Ω).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_mul_of_isUnit_sketch hG hCore)
  have hfact : Ψᵀ * (G * Ω) = (Ψᵀ * U) * (V * Ω) := by
    rw [hG]
    simp only [Matrix.mul_assoc]
  calc
    (G * Ω) * (Ψᵀ * (G * Ω))⁻¹ * (Gᵀ * Ψ)ᵀ
      = (U * (V * Ω)) * ((V * Ω)⁻¹ * (Ψᵀ * U)⁻¹) * ((Ψᵀ * U) * V) := by
          rw [hfact, Matrix.mul_inv_rev, transpose_mul, transpose_transpose, hG]
          simp only [Matrix.mul_assoc]
    _ = U * (((V * Ω) * (V * Ω)⁻¹) * (((Ψᵀ * U)⁻¹ * (Ψᵀ * U)) * V)) := by
          simp only [Matrix.mul_assoc]
    _ = U * V := by
          rw [mul_nonsing_inv _ hVO, nonsing_inv_mul _ hPU, Matrix.one_mul, Matrix.one_mul]
    _ = G := hG.symm

end GeneralizedNystromCommRing

section GeneralizedNystromField

variable {m n r K : Type*} [Field K] [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]

/-- Over a field `K`, if `G.rank ≤ Fintype.card r` and `Ψᵀ * G * Ω : Matrix r r K` is invertible,
then `G` has exact rank `Fintype.card r`. -/
theorem rank_eq_card_of_rank_le_of_isUnit_sketch {G : Matrix m n K} {Ω : Matrix n r K}
    {Ψ : Matrix m r K} (hr : G.rank ≤ Fintype.card r) (hCore : IsUnit (Ψᵀ * G * Ω)) :
    G.rank = Fintype.card r := by
  refine le_antisymm hr ?_
  calc
    Fintype.card r = (Ψᵀ * G * Ω).rank := (rank_of_isUnit _ hCore).symm
    _ ≤ (Ψᵀ * G).rank := rank_mul_le_left _ _
    _ ≤ G.rank := rank_mul_le_right _ _

/-- **Exact generalized Nyström recovery for rank-bounded matrices over a field**: if
`G : Matrix m n K` satisfies `G.rank ≤ Fintype.card r` and dual sketches `Ω : Matrix n r K`,
`Ψ : Matrix m r K` satisfy `IsUnit (Ψᵀ * G * Ω)`, then
`(G * Ω) * (Ψᵀ * (G * Ω))⁻¹ * (Gᵀ * Ψ)ᵀ = G`. -/
theorem generalized_nystrom_eq_of_rank_le {G : Matrix m n K} {Ω : Matrix n r K}
    {Ψ : Matrix m r K} (hr : G.rank ≤ Fintype.card r) (hCore : IsUnit (Ψᵀ * G * Ω)) :
    (G * Ω) * (Ψᵀ * (G * Ω))⁻¹ * (Gᵀ * Ψ)ᵀ = G := by
  obtain ⟨U₀, V₀, hUV₀⟩ := G.exists_eq_mul_of_rank_le hr
  let e : r ≃ Fin (Fintype.card r) := Fintype.equivFin r
  let U : Matrix m r K := U₀.submatrix id e
  let V : Matrix r n K := V₀.submatrix e id
  have hG : G = U * V := by
    simpa only [U, V, submatrix_mul_equiv, submatrix_id_id] using hUV₀
  exact generalized_nystrom_eq_of_eq_mul hG hCore

end GeneralizedNystromField

/-! ### 4. Concrete positive and sharpness witnesses over `ℚ` -/

section Witnesses

private theorem rank_eq_zero_iff_of_rat {m n : Type*} [Fintype n] {A : Matrix m n ℚ} :
    A.rank = 0 ↔ A = 0 := by
  rw [← Nat.le_zero, A.rank_le_iff_exists_eq_mul 0]
  refine ⟨?_, fun h ↦ ⟨0, 0, by simp [h]⟩⟩
  rintro ⟨L, R, rfl⟩
  ext i j
  simp [Matrix.mul_apply]

/-- **Concrete `3 × 3` tridiagonal positive witness over `ℚ`**: the `3 × 3` discrete Dirichlet
Laplacian `M` is tridiagonal (`M 0 2 = M 2 0 = 0`) and invertible, every one of the nine entries of
`M⁻¹` is strictly positive, yet its complementary off-diagonal block on `{0}` against `{1, 2}` has
rank `1`. -/
theorem exists_tridiag_fin_three_inv_dense_offDiag_rank_one :
    ∃ M : Matrix (Fin 3) (Fin 3) ℚ,
      IsUnit M ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧
        (∀ i j : Fin 3, 0 < (M⁻¹) i j) ∧
        ((M⁻¹).submatrix (Subtype.val : {i : Fin 3 // i = 0} → Fin 3)
          (Subtype.val : {j : Fin 3 // j ≠ 0} → Fin 3)).rank = 1 := by
  let M : Matrix (Fin 3) (Fin 3) ℚ :=
    Matrix.of ![![2, -1, 0], ![-1, 2, -1], ![0, -1, 2]]
  let Minv : Matrix (Fin 3) (Fin 3) ℚ :=
    Matrix.of ![![3 / 4, 1 / 2, 1 / 4], ![1 / 2, 1, 1 / 2], ![1 / 4, 1 / 2, 3 / 4]]
  have hmul : M * Minv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M, Minv, Matrix.mul_apply, Fin.sum_univ_three]
  have hUnit : IsUnit M := ⟨⟨M, Minv, hmul, mul_eq_one_comm.mp hmul⟩, rfl⟩
  have hMdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hUnit
  have hinv_eq : M⁻¹ = Minv := by
    calc
      M⁻¹ = M⁻¹ * (M * Minv) := by rw [hmul, Matrix.mul_one]
      _ = (M⁻¹ * M) * Minv := (Matrix.mul_assoc _ _ _).symm
      _ = Minv := by rw [nonsing_inv_mul M hMdet, Matrix.one_mul]
  refine ⟨M, hUnit, rfl, rfl, ?_, ?_⟩
  · intro i j
    rw [hinv_eq]
    fin_cases i <;> fin_cases j <;> norm_num [Minv]
  · let S := (M⁻¹).submatrix (Subtype.val : {i : Fin 3 // i = 0} → Fin 3)
      (Subtype.val : {j : Fin 3 // j ≠ 0} → Fin 3)
    have hle : S.rank ≤ 1 := by
      have hcard : Fintype.card {i : Fin 3 // i = 0} = 1 := by decide
      exact S.rank_le_card_height.trans_eq hcard
    have hne : S ≠ 0 := by
      intro h0
      have hentry : S ⟨0, rfl⟩ ⟨1, by decide⟩ = 0 := by rw [h0]; rfl
      rw [show S ⟨0, rfl⟩ ⟨1, by decide⟩ = (M⁻¹) 0 1 from rfl, hinv_eq] at hentry
      norm_num [Minv] at hentry
    have hpos : S.rank ≠ 0 := fun hr0 ↦ hne (rank_eq_zero_iff_of_rat.mp hr0)
    have hS : S.rank = 1 := by omega
    exact hS

/-- **Singular-sketch sharpness witness over `ℚ`**: there exists a rank-`1` `2 × 2` matrix `G` over
`ℚ` and a degenerate sketch `Ω = 0` such that `Ψᵀ * G * Ω` is not invertible and the totalized
generalized Nyström formula evaluates to `0 ≠ G`. -/
theorem exists_singular_sketch_nystrom_ne :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℚ) (Ω Ψ : Matrix (Fin 2) (Fin 1) ℚ),
      G.rank = 1 ∧ Ω = 0 ∧ ¬IsUnit (Ψᵀ * G * Ω) ∧
        (G * Ω) * (Ψᵀ * (G * Ω))⁻¹ * (Gᵀ * Ψ)ᵀ ≠ G := by
  let U : Matrix (Fin 2) (Fin 1) ℚ := Matrix.of ![![1], ![0]]
  let V : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of ![![1, 0]]
  let G : Matrix (Fin 2) (Fin 2) ℚ := U * V
  let Ω : Matrix (Fin 2) (Fin 1) ℚ := 0
  let Ψ : Matrix (Fin 2) (Fin 1) ℚ := Matrix.of ![![1], ![0]]
  have hG00 : G 0 0 = 1 := by
    simp [G, U, V]
  have hGne : G ≠ 0 := fun h0 ↦ by
    have : G 0 0 = 0 := by rw [h0]; rfl
    linarith
  have hGrank : G.rank = 1 := by
    have hle : G.rank ≤ 1 := (rank_mul_le_left U V).trans (by simpa using U.rank_le_card_width)
    have hne0 : G.rank ≠ 0 := fun hr0 ↦ hGne (rank_eq_zero_iff_of_rat.mp hr0)
    omega
  have hnotUnit : ¬IsUnit (Ψᵀ * G * Ω) := by
    rw [show Ψᵀ * G * Ω = 0 by simp [Ω], isUnit_iff_isUnit_det]
    simp
  refine ⟨G, Ω, Ψ, hGrank, rfl, hnotUnit, ?_⟩
  simpa [Ω] using hGne.symm

end Witnesses

end PaperLib.Matrix

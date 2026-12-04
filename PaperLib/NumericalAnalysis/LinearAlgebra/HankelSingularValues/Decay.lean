/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.HankelSingularValues.VandermondeDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Attainment

/-!
# Beckermann–Townsend Exponential Singular-Value Decay for Hankel Matrices

This module proves the **Beckermann–Townsend singular-value decay theorem** for real positive
definite and positive semidefinite Hankel matrices under standard Lean axioms, together with
logarithmic-rank spectral approximation and sharpness of positive semidefiniteness:

1. **Gram singular-value squaring and anti-diagonal reversal**
   (`Matrix.singularValues_transpose_mul_self`, `Matrix.hankelRevPerm`,
   `Matrix.isSymm_hankelRevPerm`, `Matrix.isHankelMatrix_hankelRevPerm`,
   `Matrix.hankelRevPerm_mul_self`, `Matrix.hankelRevPerm_mem_unitaryGroup`): for every square
   matrix `A : Matrix (Fin n) (Fin n) ℝ`, `σ_k(Aᵀ * A) = σ_k(A) ^ 2`; the anti-diagonal reversal
   matrix `hankelRevPerm n` is symmetric, Hankel, involutive, and orthogonal.
2. **Unit-interval / reciprocal splitting on `[0, ∞)`**
   (`Matrix.exists_unit_interval_vandermonde_splitting`,
   `Matrix.singularValues_weightedVandermonde_gram_le`): splitting `[0, ∞)` nodes at `1` and mapping
   `x l > 1` to `(x l)⁻¹ ∈ [0, 1]` via `hankelRevPerm n` decomposes any nonnegative-node Vandermonde
   Gram matrix `Fᵀ * F` as `F₁ᵀ * F₁ + hankelRevPerm n * (F₂ᵀ * F₂) * hankelRevPerm n` with Loewner
   spectral-norm domination and half-line decay
   `σ_{4 q p}(Fᵀ * F) ≤ 2 * (1 / 81) ^ q * σ_0(Fᵀ * F)`.
3. **Beckermann–Townsend singular-value decay and low-rank approximation**
   (`Matrix.IsHankelMatrix.singularValues_le_of_posDef`,
   `Matrix.IsHankelMatrix.singularValues_le_of_posSemidef`,
   `Matrix.exists_hankel_posDef_singularValues_decay`,
   `Matrix.exists_hankel_posSemidef_singularValues_decay`,
   `Matrix.IsHankelMatrix.exists_rank_le_norm_toEuclideanCLM_sub_le`): every `n × n` (`2 ≤ n`)
   positive definite or positive semidefinite real Hankel matrix satisfies
   `σ_j(H) ≤ 324 * (3 ^ (1 / 18)) ^ (-(j + 1) / log n) * σ_0(H)` for all `j : ℕ`, yielding
   `O(log n · log(1 / ε))`-rank spectral approximations via right-singular orthogonal projection.
4. **Positive definite witness and orthogonal reversal sharpness counterexample**
   (`Matrix.singularValues_zero_vandermondeHankel_pos`,
   `Matrix.singularValues_vandermondeHankel_le`, `Matrix.singularValues_hankelRevPerm`,
   `Matrix.not_posSemidef_hankelRevPerm`, `Matrix.not_posDef_hankelRevPerm`,
   `Matrix.not_exists_hankel_singularValues_decay_without_posSemidef`): `vandermondeHankel n`
   (`2 ≤ n`) provides a non-degenerate positive definite witness, while `hankelRevPerm n` has all
   `n` singular values equal to `1` and is neither positive semidefinite nor positive definite for
   `2 ≤ n`, proving that positive (semi)definiteness cannot be dropped.

## Main definitions

* `Matrix.hankelRevPerm`: the `n × n` anti-diagonal reversal permutation matrix
  `(hankelRevPerm n) i j = 1` if `i = Fin.rev j` and `0` otherwise.

## Main results

* `Matrix.singularValues_transpose_mul_self`, `Matrix.isSymm_hankelRevPerm`,
  `Matrix.transpose_hankelRevPerm`, `Matrix.isHankelMatrix_hankelRevPerm`,
  `Matrix.hankelRevPerm_mul_self`, `Matrix.hankelRevPerm_mem_unitaryGroup`: Gram singular-value
  squaring and symmetry, Hankel structure, involution, and orthogonality of `hankelRevPerm n`.
* `Matrix.exists_unit_interval_vandermonde_splitting`,
  `Matrix.singularValues_weightedVandermonde_gram_le`: unit-interval / reciprocal splitting of
  nonnegative-node weighted Vandermonde Gram matrices and half-line Gram singular-value decay.
* `Matrix.IsHankelMatrix.singularValues_le_of_posDef`,
  `Matrix.IsHankelMatrix.singularValues_le_of_posSemidef`,
  `Matrix.exists_hankel_posDef_singularValues_decay`,
  `Matrix.exists_hankel_posSemidef_singularValues_decay`,
  `Matrix.IsHankelMatrix.singularValues_le_mul_of_posSemidef`,
  `Matrix.IsHankelMatrix.exists_rank_le_norm_toEuclideanCLM_sub_le`: Beckermann–Townsend
  exponential singular-value decay for positive definite and positive semidefinite real Hankel
  matrices and logarithmic-rank spectral approximation.
* `Matrix.singularValues_zero_vandermondeHankel_pos`, `Matrix.singularValues_vandermondeHankel_le`,
  `Matrix.singularValues_hankelRevPerm`, `Matrix.not_posSemidef_hankelRevPerm`,
  `Matrix.not_posDef_hankelRevPerm`,
  `Matrix.not_exists_hankel_singularValues_decay_without_posSemidef`: non-degenerate positive
  definite witness and orthogonal reversal sharpness counterexample.

## References

* B. Beckermann and A. Townsend, *On the Singular Values of Matrices with Displacement Structure*,
  SIAM J. Matrix Anal. Appl. **38** (2017), no. 4, 1227–1248, DOI `10.1137/16m1096426`.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, ISBN `978-1-4214-0794-4`, DOI `10.56021/9781421407944`.
* L. N. Trefethen and D. Bau III, *Numerical Linear Algebra*, SIAM, Philadelphia, PA, 1997,
  ISBN `978-0-89871-361-9`, DOI `10.1137/1.9780898719574`.

## Tags

Hankel matrix, singular values, Beckermann–Townsend decay, low-rank approximation
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. Gram singular-value squaring and anti-diagonal reversal permutation -/

section ReversalPerm

/-- For every `n × n` real matrix `A` and index `k : ℕ`, the `k`-th singular value of the Gram
matrix `Aᵀ * A` equals the square of the `k`-th singular value of `A`. -/
theorem singularValues_transpose_mul_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (toEuclideanLin (Aᵀ * A)).singularValues k = ((toEuclideanLin A).singularValues k) ^ 2 := by
  rcases lt_or_ge k n with hk | hk
  · obtain ⟨U, V, hA⟩ := exists_unitary_mul_diagonal_mul_unitary A
    let σ : Fin n → ℝ := fun i ↦ (toEuclideanLin A).singularValues i.val
    have hA_real : A = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal σ * V := by
      simpa only [σ, RCLike.ofReal_real_eq_id, id_eq] using hA
    have hUtU : (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * U = 1 := by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Unitary.star_mul_self_of_mem U.2
    have hgram : Aᵀ * A =
        ((star V : unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
          diagonal (fun i ↦ (σ i) ^ 2) * (V : Matrix (Fin n) (Fin n) ℝ) := by
      calc
        Aᵀ * A = ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * diagonal σ * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
            ((U : Matrix (Fin n) (Fin n) ℝ) * diagonal σ * V) := by
          rw [hA_real]; simp [Matrix.mul_assoc]
        _ = (V : Matrix (Fin n) (Fin n) ℝ)ᵀ *
            (diagonal σ * ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * U) * diagonal σ) * V := by
          simp only [Matrix.mul_assoc]
        _ = ((star V : unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
            diagonal (fun i ↦ (σ i) ^ 2) * V := by
          rw [hUtU, Matrix.mul_one, diagonal_mul_diagonal]
          simp only [Unitary.coe_star, star_eq_conjTranspose,
            conjTranspose_eq_transpose_of_trivial, sq]
    have hd_nonneg : ∀ i : Fin n, 0 ≤ (σ i) ^ 2 := fun i ↦ sq_nonneg _
    have hd_anti : Antitone (fun i : Fin n ↦ (σ i) ^ 2) := fun i j hij ↦
      pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ j.val)
        ((toEuclideanLin A).singularValues_antitone hij) 2
    exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      (Aᵀ * A) (fun i ↦ (σ i) ^ 2) hd_nonneg hd_anti (star V) V
      (by simpa only [RCLike.ofReal_real_eq_id, id_eq] using hgram) ⟨k, hk⟩
  · have h1 : (toEuclideanLin (Aᵀ * A)).singularValues k = 0 :=
      (toEuclideanLin (Aᵀ * A)).singularValues_of_finrank_le (by simpa using hk)
    have h2 : (toEuclideanLin A).singularValues k = 0 :=
      (toEuclideanLin A).singularValues_of_finrank_le (by simpa using hk)
    rw [h1, h2, zero_pow two_ne_zero]

/-- The `n × n` anti-diagonal reversal permutation matrix `(hankelRevPerm n) i j = 1` if
`i = Fin.rev j` and `0` otherwise. -/
@[expose] def hankelRevPerm (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = Fin.rev j then 1 else 0

/-- Definitional formula for `Matrix.hankelRevPerm`. -/
theorem hankelRevPerm_def (n : ℕ) :
    hankelRevPerm n = Matrix.of fun i j ↦ if i = Fin.rev j then 1 else 0 := rfl

@[simp, grind =]
theorem hankelRevPerm_apply (n : ℕ) (i j : Fin n) :
    hankelRevPerm n i j = if i = Fin.rev j then 1 else 0 := rfl

/-- `Matrix.hankelRevPerm n` is symmetric for every `n : ℕ`. -/
theorem isSymm_hankelRevPerm (n : ℕ) : (hankelRevPerm n).IsSymm := by
  ext i j
  simp only [transpose_apply, hankelRevPerm_apply]
  have heq : (j = i.rev) ↔ (i = j.rev) :=
    ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
  simp [heq]

@[simp]
theorem transpose_hankelRevPerm (n : ℕ) : (hankelRevPerm n)ᵀ = hankelRevPerm n :=
  isSymm_hankelRevPerm n

/-- `Matrix.hankelRevPerm n` is a Hankel matrix for every `n : ℕ`. -/
theorem isHankelMatrix_hankelRevPerm (n : ℕ) : (hankelRevPerm n).IsHankelMatrix := by
  intro i₁ i₂ j₁ j₂ hsum
  simp only [hankelRevPerm_apply]
  have hiff : ∀ a b : Fin n, a = b.rev ↔ a.val + b.val = n - 1 := fun a b ↦ by
    constructor
    · intro h
      subst h
      have := b.isLt
      simp only [Fin.val_rev]
      omega
    · intro h
      ext
      have := a.isLt
      have := b.isLt
      simp only [Fin.val_rev]
      omega
  have heq : (i₁ = j₁.rev) ↔ (i₂ = j₂.rev) := by rw [hiff, hiff, hsum]
  simp [heq]

@[simp]
theorem hankelRevPerm_mul_self (n : ℕ) : hankelRevPerm n * hankelRevPerm n = 1 := by
  ext i j
  rw [Matrix.one_apply, Matrix.mul_apply]
  rw [Fintype.sum_eq_single j.rev]
  · simp [Fin.rev_rev]
  · intro k hk
    simp [hk]

/-- `Matrix.hankelRevPerm n` belongs to `unitaryGroup (Fin n) ℝ` for every `n : ℕ`. -/
theorem hankelRevPerm_mem_unitaryGroup (n : ℕ) : hankelRevPerm n ∈ unitaryGroup (Fin n) ℝ := by
  rw [mem_unitaryGroup_iff]
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    transpose_hankelRevPerm] using hankelRevPerm_mul_self n

end ReversalPerm

/-! ### 2. Unit-interval / reciprocal splitting on `[0, ∞)` and half-line Gram decay -/

section UnitIntervalSplitting

private lemma hankelRevPerm_mul_mul_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (hankelRevPerm n * M * hankelRevPerm n) i j = M i.rev j.rev := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single j.rev]
  · simp only [hankelRevPerm_apply, ↓reduceIte, mul_one, Matrix.mul_apply]
    rw [Fintype.sum_eq_single i.rev]
    · simp [Fin.rev_rev]
    · intro k hk
      have hne : i ≠ k.rev := fun h ↦ hk (by rw [h, Fin.rev_rev])
      simp [hne]
  · intro k hk
    simp [hk]

private lemma posSemidef_transpose_mul_self {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Mᵀ * M).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · simpa only [isHermitian_iff_isSymm] using isSymm_transpose_mul_self M
  · rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((M *ᵥ x) i)

private lemma singularValues_toEuclideanLin_unitary_mul_unitary {n : ℕ}
    (U : unitaryGroup (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (toEuclideanLin ((U : Matrix (Fin n) (Fin n) ℝ) * M *
      (U : Matrix (Fin n) (Fin n) ℝ))).singularValues k =
      (toEuclideanLin M).singularValues k := by
  rw [singularValues_toEuclideanLin_mul_unitary, singularValues_toEuclideanLin_unitary_mul]

/-- **Unit-Interval / Reciprocal Splitting on `[0, ∞)`.** For nonnegative weights `w` and
nodes `x` on `Fin n`, splitting at `1` and mapping `1 < x l` to `(x l)⁻¹ ∈ [0, 1]` with weight
`w l * (x l) ^ (2 * (n - 1))` expresses `Fᵀ * F` as
`F₁ᵀ * F₁ + hankelRevPerm n * (F₂ᵀ * F₂) * hankelRevPerm n` with both `F₁, F₂` supported on
`[0, 1]` and spectrally dominated by `Fᵀ * F`. -/
theorem exists_unit_interval_vandermonde_splitting {n : ℕ}
    {w x : Fin n → ℝ} (hw : ∀ l : Fin n, 0 ≤ w l) (hx : ∀ l : Fin n, 0 ≤ x l) :
    ∃ (w₁ x₁ w₂ x₂ : Fin n → ℝ),
      (∀ l : Fin n, 0 ≤ w₁ l) ∧ (∀ l : Fin n, 0 ≤ x₁ l ∧ x₁ l ≤ 1) ∧
      (∀ l : Fin n, 0 ≤ w₂ l) ∧ (∀ l : Fin n, 0 ≤ x₂ l ∧ x₂ l ≤ 1) ∧
      (weightedVandermonde n w x)ᵀ * weightedVandermonde n w x =
        (weightedVandermonde n w₁ x₁)ᵀ * weightedVandermonde n w₁ x₁ +
          hankelRevPerm n *
            ((weightedVandermonde n w₂ x₂)ᵀ * weightedVandermonde n w₂ x₂) *
            hankelRevPerm n ∧
      (toEuclideanLin ((weightedVandermonde n w₁ x₁)ᵀ *
        weightedVandermonde n w₁ x₁)).singularValues 0 ≤
        (toEuclideanLin ((weightedVandermonde n w x)ᵀ *
          weightedVandermonde n w x)).singularValues 0 ∧
      (toEuclideanLin ((weightedVandermonde n w₂ x₂)ᵀ *
        weightedVandermonde n w₂ x₂)).singularValues 0 ≤
        (toEuclideanLin ((weightedVandermonde n w x)ᵀ *
          weightedVandermonde n w x)).singularValues 0 := by
  -- Step 1: Partition nodes at `1`, reflecting `(1, ∞)` nodes via `x ↦ x⁻¹`.
  let w₁ : Fin n → ℝ := fun l ↦ if x l ≤ 1 then w l else 0
  let x₁ : Fin n → ℝ := fun l ↦ if x l ≤ 1 then x l else 0
  let w₂ : Fin n → ℝ := fun l ↦ if x l ≤ 1 then 0 else w l * (x l) ^ (2 * (n - 1))
  let x₂ : Fin n → ℝ := fun l ↦ if x l ≤ 1 then 0 else (x l)⁻¹
  have hw₁ : ∀ l : Fin n, 0 ≤ w₁ l := fun l ↦ by
    dsimp only [w₁]; split_ifs <;> [exact hw l; exact le_rfl]
  have hx₁ : ∀ l : Fin n, 0 ≤ x₁ l ∧ x₁ l ≤ 1 := fun l ↦ by
    dsimp only [x₁]; split_ifs with h
    · exact ⟨hx l, h⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hw₂ : ∀ l : Fin n, 0 ≤ w₂ l := fun l ↦ by
    dsimp only [w₂]; split_ifs with h
    · exact le_rfl
    · exact mul_nonneg (hw l) (pow_nonneg (hx l) _)
  have hx₂ : ∀ l : Fin n, 0 ≤ x₂ l ∧ x₂ l ≤ 1 := fun l ↦ by
    dsimp only [x₂]; split_ifs with h
    · exact ⟨le_rfl, zero_le_one⟩
    · have hgt : 1 < x l := lt_of_not_ge h
      exact ⟨inv_nonneg.mpr (zero_le_one.trans hgt.le), inv_le_one_of_one_le₀ hgt.le⟩
  let F := weightedVandermonde n w x
  let F₁ := weightedVandermonde n w₁ x₁
  let F₂ := weightedVandermonde n w₂ x₂
  let J := hankelRevPerm n
  -- Step 2: Verify entrywise Gram identity `Fᵀ * F = F₁ᵀ * F₁ + J * (F₂ᵀ * F₂) * J`.
  have hsplit : Fᵀ * F = F₁ᵀ * F₁ + J * (F₂ᵀ * F₂) * J := by
    ext i j
    rw [Matrix.add_apply, transpose_weightedVandermonde_mul_self_apply n hw,
      transpose_weightedVandermonde_mul_self_apply n hw₁, hankelRevPerm_mul_mul_apply,
      transpose_weightedVandermonde_mul_self_apply n hw₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [w₁, x₁, w₂, x₂]
    split_ifs with hxl
    · simp
    · rw [zero_mul, zero_add]
      have hxl_pos : 0 < x l := lt_of_lt_of_le zero_lt_one (lt_of_not_ge hxl).le
      have hrev_sum : 2 * (n - 1) = (i.val + j.val) + (i.rev.val + j.rev.val) := by
        have := i.isLt
        have := j.isLt
        simp only [Fin.val_rev]
        omega
      rw [hrev_sum, mul_assoc]
      congr 1
      rw [pow_add (x l) (i.val + j.val), mul_assoc, ← mul_pow, mul_inv_cancel₀ hxl_pos.ne',
        one_pow, mul_one]
  -- Step 3: Deduce spectral-norm domination of both unit-interval Gram terms.
  have hσ₁ : (toEuclideanLin (F₁ᵀ * F₁)).singularValues 0 ≤
      (toEuclideanLin (Fᵀ * F)).singularValues 0 := by
    refine singularValues_zero_le_of_posSemidef_sub (posSemidef_transpose_mul_self F₁) ?_
    have hsub : Fᵀ * F - F₁ᵀ * F₁ = (F₂ * J)ᵀ * (F₂ * J) := by
      rw [hsplit, add_sub_cancel_left]
      simp only [transpose_mul, transpose_hankelRevPerm, Matrix.mul_assoc, J]
    rw [hsub]
    exact posSemidef_transpose_mul_self (F₂ * J)
  have hσ₂ : (toEuclideanLin (F₂ᵀ * F₂)).singularValues 0 ≤
      (toEuclideanLin (Fᵀ * F)).singularValues 0 := by
    let J_u : unitaryGroup (Fin n) ℝ := ⟨J, hankelRevPerm_mem_unitaryGroup n⟩
    have hJFJ : J * (Fᵀ * F) * J - F₂ᵀ * F₂ = (F₁ * J)ᵀ * (F₁ * J) := by
      have hJJ : J * J = 1 := hankelRevPerm_mul_self n
      calc
        J * (Fᵀ * F) * J - F₂ᵀ * F₂ =
            J * (F₁ᵀ * F₁) * J + (J * J) * (F₂ᵀ * F₂) * (J * J) - F₂ᵀ * F₂ := by
          rw [hsplit, Matrix.mul_add, Matrix.add_mul]
          simp only [Matrix.mul_assoc]
        _ = (F₁ * J)ᵀ * (F₁ * J) := by
          rw [hJJ, Matrix.one_mul, Matrix.mul_one, add_sub_cancel_right]
          simp only [transpose_mul, transpose_hankelRevPerm, Matrix.mul_assoc, J]
    have hle := singularValues_zero_le_of_posSemidef_sub (posSemidef_transpose_mul_self F₂)
      (hJFJ ▸ posSemidef_transpose_mul_self (F₁ * J))
    exact hle.trans_eq (singularValues_toEuclideanLin_unitary_mul_unitary J_u (Fᵀ * F) 0)
  exact ⟨w₁, x₁, w₂, x₂, hw₁, hx₁, hw₂, hx₂, hsplit, hσ₁, hσ₂⟩

private lemma singularValues_add_index_le_aux {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ)
    (a b : ℕ) :
    (toEuclideanLin (X + Y)).singularValues (a + b) ≤
      (toEuclideanLin X).singularValues a + (toEuclideanLin Y).singularValues b := by
  let TX := LinearMap.toContinuousLinearMap (toEuclideanLin X)
  let TY := LinearMap.toContinuousLinearMap (toEuclideanLin Y)
  have hadd : LinearMap.toContinuousLinearMap (toEuclideanLin (X + Y)) = TX + TY := by
    ext v; simp [TX, TY]
  have hnn : ((TX + TY).singularValue (a + b) : ℝ) ≤
      (TX.singularValue a : ℝ) + (TY.singularValue b : ℝ) := by
    exact_mod_cast TX.singularValue_add_index_le TY a b
  rwa [← hadd, ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
    ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
    ContinuousLinearMap.singularValue_eq_linearMap_singularValues] at hnn

/-- **Half-Line Weighted Vandermonde Gram Singular-Value Decay.** For `2 ≤ n`, nonnegative weights
`0 ≤ w` and nonnegative nodes `0 ≤ x` on `Fin n`, and every cycle count `q : ℕ`,
`σ_{4 q p}(Fᵀ * F) ≤ 2 * (1 / 81) ^ q * σ_0(Fᵀ * F)` where `p = vandermondeAdiSteps n`. -/
theorem singularValues_weightedVandermonde_gram_le {n : ℕ} (hn : 2 ≤ n)
    {w x : Fin n → ℝ} (hw : ∀ l : Fin n, 0 ≤ w l) (hx : ∀ l : Fin n, 0 ≤ x l) (q : ℕ) :
    (toEuclideanLin ((weightedVandermonde n w x)ᵀ * weightedVandermonde n w x)).singularValues
        (4 * q * vandermondeAdiSteps n) ≤
      2 * (1 / 81 : ℝ) ^ q *
        (toEuclideanLin ((weightedVandermonde n w x)ᵀ *
          weightedVandermonde n w x)).singularValues 0 := by
  obtain ⟨w₁, x₁, w₂, x₂, _, hx₁, _, hx₂, hsplit, hσ₁0, hσ₂0⟩ :=
    exists_unit_interval_vandermonde_splitting hw hx
  let F := weightedVandermonde n w x
  let F₁ := weightedVandermonde n w₁ x₁
  let F₂ := weightedVandermonde n w₂ x₂
  let J_u : unitaryGroup (Fin n) ℝ := ⟨hankelRevPerm n, hankelRevPerm_mem_unitaryGroup n⟩
  let k := 2 * q * vandermondeAdiSteps n
  have hk_add : 4 * q * vandermondeAdiSteps n = k + k := by dsimp only [k]; ring
  have hdec : ∀ (u t : Fin n → ℝ), (∀ l, 0 ≤ t l ∧ t l ≤ 1) →
      (toEuclideanLin ((weightedVandermonde n u t)ᵀ *
        weightedVandermonde n u t)).singularValues k ≤
        (1 / 81 : ℝ) ^ q *
          (toEuclideanLin ((weightedVandermonde n u t)ᵀ *
            weightedVandermonde n u t)).singularValues 0 := by
    intro u t ht
    rw [singularValues_transpose_mul_self, singularValues_transpose_mul_self]
    have hv := singularValues_weightedVandermonde_le hn u ht q
    have hsq := pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ k) hv 2
    calc
      ((toEuclideanLin (weightedVandermonde n u t)).singularValues k) ^ 2 ≤
          ((1 / 9 : ℝ) ^ q * (toEuclideanLin (weightedVandermonde n u t)).singularValues 0) ^ 2 :=
        hsq
      _ = (1 / 81 : ℝ) ^ q *
            ((toEuclideanLin (weightedVandermonde n u t)).singularValues 0) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm q 2, pow_mul]
        norm_num
  have hJ_sv : (toEuclideanLin (hankelRevPerm n * (F₂ᵀ * F₂) * hankelRevPerm n)).singularValues k =
      (toEuclideanLin (F₂ᵀ * F₂)).singularValues k :=
    singularValues_toEuclideanLin_unitary_mul_unitary J_u (F₂ᵀ * F₂) k
  rw [hk_add]
  calc
    (toEuclideanLin (Fᵀ * F)).singularValues (k + k) ≤
        (toEuclideanLin (F₁ᵀ * F₁)).singularValues k +
          (toEuclideanLin (hankelRevPerm n * (F₂ᵀ * F₂) * hankelRevPerm n)).singularValues k := by
      rw [hsplit]
      exact singularValues_add_index_le_aux _ _ k k
    _ = (toEuclideanLin (F₁ᵀ * F₁)).singularValues k +
          (toEuclideanLin (F₂ᵀ * F₂)).singularValues k := by rw [hJ_sv]
    _ ≤ (1 / 81 : ℝ) ^ q * (toEuclideanLin (F₁ᵀ * F₁)).singularValues 0 +
          (1 / 81 : ℝ) ^ q * (toEuclideanLin (F₂ᵀ * F₂)).singularValues 0 :=
      add_le_add (hdec w₁ x₁ hx₁) (hdec w₂ x₂ hx₂)
    _ ≤ (1 / 81 : ℝ) ^ q * (toEuclideanLin (Fᵀ * F)).singularValues 0 +
          (1 / 81 : ℝ) ^ q * (toEuclideanLin (Fᵀ * F)).singularValues 0 :=
      add_le_add (mul_le_mul_of_nonneg_left hσ₁0 (by positivity))
        (mul_le_mul_of_nonneg_left hσ₂0 (by positivity))
    _ = 2 * (1 / 81 : ℝ) ^ q * (toEuclideanLin (Fᵀ * F)).singularValues 0 := by ring

end UnitIntervalSplitting

/-! ### 3. Beckermann–Townsend singular-value decay and low-rank approximation -/

section BeckermannTownsend

private lemma one_lt_three_rpow_one_div_eighteen : (1 : ℝ) < (3 : ℝ) ^ ((1 : ℝ) / 18) := by
  calc
    (1 : ℝ) = (3 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 3).symm
    _ < (3 : ℝ) ^ ((1 : ℝ) / 18) :=
      (Real.rpow_lt_rpow_left_iff (by norm_num)).mpr (by norm_num)

/-- **Beckermann–Townsend Singular-Value Decay Theorem (`PosDef`).** For every `2 ≤ n`, every
positive definite `n × n` real Hankel matrix `H`, and every `j : ℕ`,
`σ_j(H) ≤ 324 * (3 ^ (1 / 18)) ^ (-(j + 1) / log n) * σ_0(H)`. -/
theorem IsHankelMatrix.singularValues_le_of_posDef {n : ℕ} (hn : 2 ≤ n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHankelMatrix) (hPos : H.PosDef) (j : ℕ) :
    (toEuclideanLin H).singularValues j ≤
      324 * ((3 : ℝ) ^ ((1 : ℝ) / 18)) ^ (-(j + 1 : ℝ) / Real.log (n : ℝ)) *
        (toEuclideanLin H).singularValues 0 := by
  -- Step 1: Split `H` into positive/negative half-line Vandermonde Gram matrices.
  obtain ⟨wPos, xPos, wNeg, xNeg, hwPos, hxPos, hwNeg, hxNeg, hsplit, hσPos0, hσNeg0⟩ :=
    hH.exists_half_line_splitting (by omega) hPos
  let H₁ := (weightedVandermonde n wPos xPos)ᵀ * weightedVandermonde n wPos xPos
  let H₂ := (weightedVandermonde n wNeg xNeg)ᵀ * weightedVandermonde n wNeg xNeg
  let D_u : unitaryGroup (Fin n) ℝ := ⟨hankelSignDiag n, hankelSignDiag_mem_unitaryGroup n⟩
  let p := vandermondeAdiSteps n
  have hp1 : 1 ≤ p := one_le_vandermondeAdiSteps hn
  let S : ℕ := 8 * p
  have hS_pos : 0 < S := by dsimp only [S]; omega
  let q : ℕ := j / S
  have h8qp_le : 8 * q * p ≤ j := by
    have hdiv : S * q ≤ j := Nat.mul_div_le j S
    dsimp only [S] at hdiv
    linarith
  -- Step 2: Combine Weyl index-subadditivity with half-line Gram decay at block size `8 * p`.
  have hD_sv : (toEuclideanLin (hankelSignDiag n * H₂ * hankelSignDiag n)).singularValues
      (4 * q * p) = (toEuclideanLin H₂).singularValues (4 * q * p) :=
    singularValues_toEuclideanLin_unitary_mul_unitary D_u H₂ (4 * q * p)
  have hσ_four_pow : (toEuclideanLin H).singularValues j ≤
      4 * (1 / 81 : ℝ) ^ q * (toEuclideanLin H).singularValues 0 := by
    have hanti := (toEuclideanLin H).singularValues_antitone h8qp_le
    have hadd_idx : 8 * q * p = 4 * q * p + 4 * q * p := by ring
    calc
      (toEuclideanLin H).singularValues j ≤
          (toEuclideanLin H).singularValues (4 * q * p + 4 * q * p) := by rwa [← hadd_idx]
      _ ≤ (toEuclideanLin H₁).singularValues (4 * q * p) +
            (toEuclideanLin (hankelSignDiag n * H₂ * hankelSignDiag n)).singularValues
              (4 * q * p) := by
        rw [hsplit]
        exact singularValues_add_index_le_aux _ _ _ _
      _ = (toEuclideanLin H₁).singularValues (4 * q * p) +
            (toEuclideanLin H₂).singularValues (4 * q * p) := by rw [hD_sv]
      _ ≤ 2 * (1 / 81 : ℝ) ^ q * (toEuclideanLin H₁).singularValues 0 +
            2 * (1 / 81 : ℝ) ^ q * (toEuclideanLin H₂).singularValues 0 :=
        add_le_add (singularValues_weightedVandermonde_gram_le hn hwPos hxPos q)
          (singularValues_weightedVandermonde_gram_le hn hwNeg hxNeg q)
      _ ≤ 2 * (1 / 81 : ℝ) ^ q * (toEuclideanLin H).singularValues 0 +
            2 * (1 / 81 : ℝ) ^ q * (toEuclideanLin H).singularValues 0 :=
        add_le_add (mul_le_mul_of_nonneg_left hσPos0 (by positivity))
          (mul_le_mul_of_nonneg_left hσNeg0 (by positivity))
      _ = 4 * (1 / 81 : ℝ) ^ q * (toEuclideanLin H).singularValues 0 := by ring
  -- Step 3: Convert `(1 / 81)^q` into the continuous exponential bound in `(j + 1) / log n`.
  let L : ℝ := Real.log (n : ℝ)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hL_pos : 0 < L := Real.log_pos hn1
  have hp_le : (p : ℝ) ≤ 9 * L := vandermondeAdiSteps_le_nine_mul_log hn
  have hj_lt_S : j + 1 ≤ S * (q + 1) := by
    have := Nat.mod_lt j hS_pos
    have := Nat.div_add_mod j S
    dsimp only [q]
    linarith
  have hj_real_le : (j + 1 : ℝ) ≤ 72 * L * ((q : ℝ) + 1) := by
    have hj_cast : (j + 1 : ℝ) ≤ (S : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hj_lt_S
    have hS_le : (S : ℝ) ≤ 72 * L := by
      have hSc : (S : ℝ) = 8 * (p : ℝ) := by dsimp only [S]; push_cast; ring
      linarith
    exact hj_cast.trans (mul_le_mul_of_nonneg_right hS_le (by positivity))
  have hexp_le : -4 * (q : ℝ) ≤ 4 + (1 / 18 : ℝ) * (-(j + 1 : ℝ) / L) := by
    have hdiv_le : (j + 1 : ℝ) / (18 * L) ≤ 4 * ((q : ℝ) + 1) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hrew : (1 / 18 : ℝ) * (-(j + 1 : ℝ) / L) = -((j + 1 : ℝ) / (18 * L)) := by ring
    rw [hrew]
    linarith
  have hcoef_le : 4 * (1 / 81 : ℝ) ^ q ≤
      324 * ((3 : ℝ) ^ ((1 : ℝ) / 18)) ^ (-(j + 1 : ℝ) / L) := by
    have h3_gt1 : (1 : ℝ) < 3 := by norm_num
    have h3_pos : (0 : ℝ) < 3 := by norm_num
    have h81 : (1 / 81 : ℝ) ^ q = (3 : ℝ) ^ (-4 * (q : ℝ)) := by
      have hbase : (1 / 81 : ℝ) = (3 : ℝ) ^ (-4 : ℝ) := by norm_num
      rw [hbase, ← Real.rpow_natCast, ← Real.rpow_mul h3_pos.le]
    have hrhs_pow : ((3 : ℝ) ^ ((1 : ℝ) / 18)) ^ (-(j + 1 : ℝ) / L) =
        (3 : ℝ) ^ ((1 / 18 : ℝ) * (-(j + 1 : ℝ) / L)) :=
      (Real.rpow_mul h3_pos.le _ _).symm
    have hmono : (3 : ℝ) ^ (-4 * (q : ℝ)) ≤
        (3 : ℝ) ^ (4 + (1 / 18 : ℝ) * (-(j + 1 : ℝ) / L)) :=
      (Real.rpow_le_rpow_left_iff h3_gt1).mpr hexp_le
    rw [h81, hrhs_pow]
    rw [Real.rpow_add h3_pos, show (3 : ℝ) ^ (4 : ℝ) = 81 by norm_num] at hmono
    linarith
  exact hσ_four_pow.trans
    (mul_le_mul_of_nonneg_right hcoef_le (LinearMap.singularValues_nonneg _ 0))

/-- **Beckermann–Townsend Singular-Value Decay Theorem (`PosSemidef`).** For every `2 ≤ n`, every
positive semidefinite `n × n` real Hankel matrix `H`, and every `j : ℕ`,
`σ_j(H) ≤ 324 * (3 ^ (1 / 18)) ^ (-(j + 1) / log n) * σ_0(H)`. -/
theorem IsHankelMatrix.singularValues_le_of_posSemidef {n : ℕ} (hn : 2 ≤ n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHankelMatrix) (hPos : H.PosSemidef) (j : ℕ) :
    (toEuclideanLin H).singularValues j ≤
      324 * ((3 : ℝ) ^ ((1 : ℝ) / 18)) ^ (-(j + 1 : ℝ) / Real.log (n : ℝ)) *
        (toEuclideanLin H).singularValues 0 := by
  let K : ℝ := 324 * ((3 : ℝ) ^ ((1 : ℝ) / 18)) ^ (-(j + 1 : ℝ) / Real.log (n : ℝ))
  have hK_pos : 0 < K := by
    dsimp only [K]
    exact mul_pos (by norm_num)
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by norm_num) _) _)
  let G := vandermondeHankel n
  let TG := LinearMap.toContinuousLinearMap (toEuclideanLin G)
  have hG_hankel : G.IsHankelMatrix := isHankelMatrix_vandermondeHankel n
  have hG_pos : G.PosDef := posDef_vandermondeHankel n
  -- Step 1: Perturb `H` by `ε • vandermondeHankel n` (`PosDef`) for arbitrary `δ > 0`.
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let denom : ℝ := (1 + K) * (‖TG‖ + 1)
  have hdenom_pos : 0 < denom := mul_pos (by linarith) (by positivity)
  let ε : ℝ := δ / denom
  have hε_pos : 0 < ε := div_pos hδ hdenom_pos
  let Hε : Matrix (Fin n) (Fin n) ℝ := H + ε • G
  have hHε_hankel : Hε.IsHankelMatrix := hH.add (hG_hankel.smul ε)
  have hHε_pos : Hε.PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
    · simpa only [isHermitian_iff_isSymm] using hHε_hankel.isSymm
    · have hHx := (posSemidef_iff_dotProduct_mulVec.mp hPos).2 x
      have hGx := (posDef_iff_dotProduct_mulVec.mp hG_pos).2 hx
      rw [star_trivial] at hHx hGx ⊢
      dsimp only [Hε]
      rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      nlinarith
  -- Step 2: Apply the `PosDef` bound to `Hε` and pass to the limit via Weyl's inequality.
  have hbt : (toEuclideanLin Hε).singularValues j ≤ K * (toEuclideanLin Hε).singularValues 0 :=
    hHε_hankel.singularValues_le_of_posDef hn hHε_pos j
  have hweyl_j : (toEuclideanLin H).singularValues j -
      (toEuclideanLin Hε).singularValues j ≤ ε * ‖TG‖ := by
    have hw := LinearMap.abs_singularValues_sub_singularValues_le
      (toEuclideanLin H) (toEuclideanLin Hε) j
    have hdiff : LinearMap.toContinuousLinearMap (toEuclideanLin H - toEuclideanLin Hε) =
        -(ε • TG) := by
      ext v; simp [Hε, TG]
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hε_pos.le] at hw
    exact (le_abs_self _).trans hw
  have hweyl_0 : (toEuclideanLin Hε).singularValues 0 -
      (toEuclideanLin H).singularValues 0 ≤ ε * ‖TG‖ := by
    have hw := LinearMap.abs_singularValues_sub_singularValues_le
      (toEuclideanLin Hε) (toEuclideanLin H) 0
    have hdiff : LinearMap.toContinuousLinearMap (toEuclideanLin Hε - toEuclideanLin H) =
        ε • TG := by
      ext v; simp [Hε, TG]
    rw [hdiff, norm_smul, Real.norm_of_nonneg hε_pos.le] at hw
    exact (le_abs_self _).trans hw
  have herr_lt : (1 + K) * (ε * ‖TG‖) < δ := by
    have hlt : (1 + K) * ‖TG‖ < denom := by dsimp only [denom]; linarith
    calc
      (1 + K) * (ε * ‖TG‖) = ε * ((1 + K) * ‖TG‖) := by ring
      _ < ε * denom := mul_lt_mul_of_pos_left hlt hε_pos
      _ = δ := div_mul_cancel₀ δ hdenom_pos.ne'
  nlinarith

/-- Universal-constant existential formulation of Beckermann–Townsend singular-value decay for
positive definite real Hankel matrices (`C = 324`, `ρ = 3 ^ (1 / 18)`). -/
theorem exists_hankel_posDef_singularValues_decay :
    ∃ C > (0 : ℝ), ∃ ρ > (1 : ℝ),
      ∀ (n : ℕ), 2 ≤ n → ∀ H : Matrix (Fin n) (Fin n) ℝ,
        H.IsHankelMatrix → H.PosDef → ∀ j : Fin n,
          (toEuclideanLin H).singularValues j.val ≤
            C * ρ ^ (-(j.val + 1 : ℝ) / Real.log (n : ℝ)) *
              (toEuclideanLin H).singularValues 0 :=
  ⟨324, by norm_num, (3 : ℝ) ^ ((1 : ℝ) / 18), one_lt_three_rpow_one_div_eighteen,
    fun _ hn _ hH hPos j ↦ hH.singularValues_le_of_posDef hn hPos j.val⟩

/-- Universal-constant existential formulation of Beckermann–Townsend singular-value decay for all
positive semidefinite real Hankel matrices (`C = 324`, `ρ = 3 ^ (1 / 18)`). -/
theorem exists_hankel_posSemidef_singularValues_decay :
    ∃ C > (0 : ℝ), ∃ ρ > (1 : ℝ),
      ∀ (n : ℕ), 2 ≤ n → ∀ H : Matrix (Fin n) (Fin n) ℝ,
        H.IsHankelMatrix → H.PosSemidef → ∀ j : Fin n,
          (toEuclideanLin H).singularValues j.val ≤
            C * ρ ^ (-(j.val + 1 : ℝ) / Real.log (n : ℝ)) *
              (toEuclideanLin H).singularValues 0 :=
  ⟨324, by norm_num, (3 : ℝ) ^ ((1 : ℝ) / 18), one_lt_three_rpow_one_div_eighteen,
    fun _ hn _ hH hPos j ↦ hH.singularValues_le_of_posSemidef hn hPos j.val⟩

/-- Once `(log n / log (3 ^ (1 / 18))) * log (324 / ε) ≤ r + 1` (`0 < ε`), the `r`-th singular
value of a positive semidefinite real Hankel matrix satisfies `σ_r(H) ≤ ε * σ_0(H)`. -/
theorem IsHankelMatrix.singularValues_le_mul_of_posSemidef {n r : ℕ} {ε : ℝ}
    (hn : 2 ≤ n) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHankelMatrix) (hPos : H.PosSemidef)
    (hε : 0 < ε)
    (hr : (Real.log (n : ℝ) / Real.log ((3 : ℝ) ^ ((1 : ℝ) / 18))) * Real.log (324 / ε) ≤
      (r + 1 : ℝ)) :
    (toEuclideanLin H).singularValues r ≤ ε * (toEuclideanLin H).singularValues 0 := by
  let ρ : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 18)
  have hρ1 : 1 < ρ := one_lt_three_rpow_one_div_eighteen
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ1
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hexp_bound : -(r + 1 : ℝ) / Real.log (n : ℝ) * Real.log ρ ≤ Real.log (ε / 324) := by
    have hmul := mul_le_mul_of_nonneg_right hr (div_pos hlogρ hlogn).le
    have hcancel :
        (Real.log (n : ℝ) / Real.log ρ) * Real.log (324 / ε) *
          (Real.log ρ / Real.log (n : ℝ)) = Real.log (324 / ε) := by
      field_simp [hlogn.ne', hlogρ.ne']
    rw [hcancel] at hmul
    have hneg : Real.log (ε / 324) = -Real.log (324 / ε) := by
      rw [Real.log_div hε.ne' (by norm_num), Real.log_div (by norm_num) hε.ne']
      ring
    rw [hneg]
    have hrew : -(r + 1 : ℝ) / Real.log (n : ℝ) * Real.log ρ =
        -((r + 1 : ℝ) * (Real.log ρ / Real.log (n : ℝ))) := by ring
    rw [hrew]
    linarith
  have hpow : ρ ^ (-(r + 1 : ℝ) / Real.log (n : ℝ)) ≤ ε / 324 := by
    rw [Real.rpow_def_of_pos hρ0, mul_comm (Real.log ρ)]
    exact (Real.exp_le_exp.mpr hexp_bound).trans_eq (Real.exp_log (div_pos hε (by norm_num)))
  calc
    (toEuclideanLin H).singularValues r ≤
        324 * ρ ^ (-(r + 1 : ℝ) / Real.log (n : ℝ)) * (toEuclideanLin H).singularValues 0 :=
      hH.singularValues_le_of_posSemidef hn hPos r
    _ ≤ 324 * (ε / 324) * (toEuclideanLin H).singularValues 0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num))
        (LinearMap.singularValues_nonneg _ 0)
    _ = ε * (toEuclideanLin H).singularValues 0 := by ring

/-- **Logarithmic-Rank Spectral Approximation for Positive Semidefinite Hankel Matrices.** Once
`(log n / log (3 ^ (1 / 18))) * log (324 / ε) ≤ r + 1` (`0 < ε`), `H` admits a matrix `Y` of rank
at most `r` (constructed via right-singular orthogonal projection) satisfying
`‖toEuclideanCLM (H - Y)‖ ≤ ε * ‖toEuclideanCLM H‖`. -/
theorem IsHankelMatrix.exists_rank_le_norm_toEuclideanCLM_sub_le {n r : ℕ} {ε : ℝ}
    (hn : 2 ≤ n) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHankelMatrix) (hPos : H.PosSemidef)
    (hε : 0 < ε)
    (hr : (Real.log (n : ℝ) / Real.log ((3 : ℝ) ^ ((1 : ℝ) / 18))) * Real.log (324 / ε) ≤
      (r + 1 : ℝ)) :
    ∃ Y : Matrix (Fin n) (Fin n) ℝ, Y.rank ≤ r ∧
      ‖toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (H - Y)‖ ≤
        ε * ‖toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H‖ := by
  -- Step 1: Project onto the top `r` right-singular vectors and bound `Y.rank ≤ r`.
  let L := toEuclideanLin H
  let v := L.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < r}
  let P_lin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    V.starProjection.toLinearMap
  let Y : Matrix (Fin n) (Fin n) ℝ := toEuclideanLin.symm (L ∘ₗ P_lin)
  have hYrank : Y.rank ≤ r := by
    have htr : toEuclideanLin Y = L ∘ₗ P_lin := toEuclideanLin.apply_symm_apply _
    rw [rank_eq_finrank_range_toEuclideanLin, htr, LinearMap.range_comp]
    have hV : LinearMap.range P_lin ≤ V := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.starProjection_apply_mem V x
    calc Module.finrank ℝ (Submodule.map L (LinearMap.range P_lin))
        ≤ Module.finrank ℝ (LinearMap.range P_lin) := Submodule.finrank_map_le _ _
      _ ≤ Module.finrank ℝ V := Submodule.finrank_mono hV
      _ = {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) | (i : ℕ) < r}.ncard :=
          v.finrank_spanIndices_set _
      _ ≤ r := by
          rw [← Finset.coe_filter_univ, Set.ncard_coe_finset, Fin.card_filter_val_lt]
          exact min_le_right _ _
  -- Step 2: Identify the residual operator norm with `σ_r(H)` and apply the decay threshold.
  refine ⟨Y, hYrank, ?_⟩
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H
  have hT_coe : (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = L :=
    coe_toEuclideanCLM_eq_toEuclideanLin H
  let P := ((T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).rightSingularBasis
    |>.spanIndices {i | (i : ℕ) < r}).starProjection
  have hdiff : toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (H - Y) = T - T ∘L P := by
    ext x
    simp [P, T, Y, L, P_lin, V, v, hT_coe, toEuclideanCLM_apply]
  have hnn := T.nnnorm_sub_comp_rightSingularBasis_starProjection r
  dsimp only at hnn
  have herr : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (H - Y)‖ = L.singularValues r := by
    rw [hdiff, ← coe_nnNorm, hnn, T.singularValue_eq_linearMap_singularValues r, hT_coe]
  have h0 : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H‖ = L.singularValues 0 := by
    rw [show toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H = LinearMap.toContinuousLinearMap L from
        ContinuousLinearMap.ext fun x ↦ toEuclideanCLM_apply H x,
      L.norm_toContinuousLinearMap_eq_singularValues_zero]
  rw [herr, h0]
  exact hH.singularValues_le_mul_of_posSemidef hn hPos hε hr

end BeckermannTownsend

/-! ### 4. Positive definite witness and orthogonal reversal sharpness counterexample -/

section Sharpness

/-- For `1 ≤ n`, the canonical positive definite Hankel matrix `vandermondeHankel n` has strictly
positive top singular value. -/
theorem singularValues_zero_vandermondeHankel_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (toEuclideanLin (vandermondeHankel n)).singularValues 0 := by
  rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  let T := LinearMap.toContinuousLinearMap (toEuclideanLin (vandermondeHankel n))
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn⟩ 1)
  have hv : T e₀ = 0 := by dsimp only [T]; rw [h0]; rfl
  have hv0 := congr_fun (congrArg WithLp.ofLp hv) ⟨0, hn⟩
  simp only [T, e₀, LinearMap.coe_toContinuousLinearMap', toLpLin_apply, mulVec_single_one,
    col_apply, vandermondeHankel_apply, add_zero, pow_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hv0
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact hn_ne hv0

/-- Concrete instantiation of Beckermann–Townsend's singular-value decay theorem on the strictly
positive definite integer-node Hankel family `vandermondeHankel n` (`2 ≤ n`). -/
theorem singularValues_vandermondeHankel_le {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    (toEuclideanLin (vandermondeHankel n)).singularValues j ≤
      324 * ((3 : ℝ) ^ ((1 : ℝ) / 18)) ^ (-(j + 1 : ℝ) / Real.log (n : ℝ)) *
        (toEuclideanLin (vandermondeHankel n)).singularValues 0 :=
  (isHankelMatrix_vandermondeHankel n).singularValues_le_of_posDef hn
    (posDef_vandermondeHankel n) j

/-- For every `j < n`, the `j`-th singular value of the orthogonal Hankel matrix `hankelRevPerm n`
equals `1`, exhibiting zero decay across all `n` singular values. -/
theorem singularValues_hankelRevPerm {n j : ℕ} (hj : j < n) :
    (toEuclideanLin (hankelRevPerm n)).singularValues j = 1 := by
  let J_u : unitaryGroup (Fin n) ℝ := ⟨hankelRevPerm n, hankelRevPerm_mem_unitaryGroup n⟩
  have hfac : hankelRevPerm n =
      (J_u : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun _ : Fin n ↦ ((1 : ℝ) : ℝ)) *
        (1 : unitaryGroup (Fin n) ℝ) := by
    simp [J_u, diagonal_one]
  exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (hankelRevPerm n) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ _ _ ↦ le_rfl) J_u 1 hfac ⟨j, hj⟩

/-- For `2 ≤ n`, the orthogonal Hankel matrix `hankelRevPerm n` is not positive semidefinite. -/
theorem not_posSemidef_hankelRevPerm {n : ℕ} (hn : 2 ≤ n) :
    ¬ (hankelRevPerm n).PosSemidef := by
  intro hPSD
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := i₀.rev
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    simp only [i₀, i₁, Fin.val_rev] at hv
    omega
  let v : Fin n → ℝ := Pi.single i₀ 1 - Pi.single i₁ 1
  have hnonneg := (posSemidef_iff_dotProduct_mulVec.mp hPSD).2 v
  rw [star_trivial] at hnonneg
  have hJ_single : ∀ k : Fin n, hankelRevPerm n *ᵥ Pi.single k (1 : ℝ) = Pi.single k.rev 1 := by
    intro k
    ext m
    rw [mulVec_single_one, col_apply, hankelRevPerm_apply]
    by_cases hm : m = k.rev
    · subst hm; simp
    · simp [hm]
  have hJv : hankelRevPerm n *ᵥ v = Pi.single i₁ 1 - Pi.single i₀ 1 := by
    dsimp only [v]
    rw [mulVec_sub, hJ_single i₀, hJ_single i₁]
    simp [i₁, Fin.rev_rev]
  have hdot : v ⬝ᵥ (hankelRevPerm n *ᵥ v) = -2 := by
    rw [hJv]
    dsimp only [v]
    simp only [dotProduct_sub, dotProduct_single, mul_one, Pi.sub_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne hi₀₁, Pi.single_eq_of_ne hi₀₁.symm]
    norm_num
  linarith

/-- For `2 ≤ n`, the orthogonal Hankel matrix `hankelRevPerm n` is not positive definite. -/
theorem not_posDef_hankelRevPerm {n : ℕ} (hn : 2 ≤ n) :
    ¬ (hankelRevPerm n).PosDef :=
  fun hPos ↦ not_posSemidef_hankelRevPerm hn hPos.posSemidef

/-- **Hypothesis-Sharpness of Positive (Semi)Definiteness.** There do NOT exist universal constants
`C > 0` and `ρ > 1` such that every real Hankel matrix `H` (`2 ≤ n`, without `PosSemidef`/`PosDef`)
satisfies `σ_j(H) ≤ C * ρ ^ (-(j + 1) / log n) * σ_0(H)` for all `j : Fin n`. -/
theorem not_exists_hankel_singularValues_decay_without_posSemidef :
    ¬ ∃ C > (0 : ℝ), ∃ ρ > (1 : ℝ),
      ∀ (n : ℕ), 2 ≤ n → ∀ H : Matrix (Fin n) (Fin n) ℝ,
        H.IsHankelMatrix → ∀ j : Fin n,
          (toEuclideanLin H).singularValues j.val ≤
            C * ρ ^ (-(j.val + 1 : ℝ) / Real.log (n : ℝ)) *
              (toEuclideanLin H).singularValues 0 := by
  rintro ⟨C, hC, ρ, hρ, hAll⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  -- Step 1: Choose `n ≥ 2` large enough that `n / log n > B := max 0 (log C / log ρ) + 1`.
  let B : ℝ := max 0 (Real.log C / Real.log ρ) + 1
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  let n : ℕ := max 2 ⌈(2 * B) ^ 2⌉₊
  have hn2 : 2 ≤ n := le_max_left _ _
  have hn_ge_sq : (2 * B) ^ 2 ≤ (n : ℝ) := by
    have hceil_le : ⌈(2 * B) ^ 2⌉₊ ≤ n := le_max_right 2 _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hsqrt_ge : 2 * B ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * B)]
    exact Real.sqrt_le_sqrt hn_ge_sq
  have hlog_lt_two_sqrt : Real.log (n : ℝ) < 2 * Real.sqrt (n : ℝ) := by
    have hexp := Real.add_one_lt_exp (show Real.log (n : ℝ) / 2 ≠ 0 by positivity)
    have hexp_val : Real.exp (Real.log (n : ℝ) / 2) = Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos]
      congr 1
      ring
    rw [hexp_val] at hexp
    linarith
  have hratio_gt : B < (n : ℝ) / Real.log (n : ℝ) := by
    rw [lt_div_iff₀ hlogn_pos]
    have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    nlinarith [Real.sqrt_pos.mpr hn_pos]
  -- Step 2: Evaluate the putative decay bound at `H = hankelRevPerm n`, `j = n - 1`.
  let jLast : Fin n := ⟨n - 1, by omega⟩
  have hinst := hAll n hn2 (hankelRevPerm n) (isHankelMatrix_hankelRevPerm n) jLast
  rw [singularValues_hankelRevPerm jLast.isLt, singularValues_hankelRevPerm (by omega : 0 < n),
    mul_one] at hinst
  have hj_cast : (jLast.val + 1 : ℝ) = (n : ℝ) := by
    dsimp only [jLast]
    have hn_sub : n - 1 + 1 = n := by omega
    exact_mod_cast hn_sub
  rw [hj_cast] at hinst
  have hexp_lt : C * ρ ^ (-(n : ℝ) / Real.log (n : ℝ)) < 1 := by
    have hlogC_lt : Real.log C / Real.log ρ < B := by
      dsimp only [B]
      linarith [le_max_right 0 (Real.log C / Real.log ρ)]
    have hlog_prod_lt : Real.log C + (-(n : ℝ) / Real.log (n : ℝ)) * Real.log ρ < 0 := by
      have h1 : Real.log C < B * Real.log ρ := (div_lt_iff₀ hlogρ).mp hlogC_lt
      have h2 : B * Real.log ρ < ((n : ℝ) / Real.log (n : ℝ)) * Real.log ρ :=
        mul_lt_mul_of_pos_right hratio_gt hlogρ
      have hrew : (-(n : ℝ) / Real.log (n : ℝ)) * Real.log ρ =
          -(((n : ℝ) / Real.log (n : ℝ)) * Real.log ρ) := by ring
      linarith
    calc
      C * ρ ^ (-(n : ℝ) / Real.log (n : ℝ)) =
          Real.exp (Real.log C) * Real.exp (Real.log ρ * (-(n : ℝ) / Real.log (n : ℝ))) := by
        rw [Real.exp_log hC, Real.rpow_def_of_pos hρ0]
      _ = Real.exp (Real.log C + (-(n : ℝ) / Real.log (n : ℝ)) * Real.log ρ) := by
        rw [← Real.exp_add]; ring_nf
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hlog_prod_lt
      _ = 1 := Real.exp_zero
  linarith

end Sharpness

end Matrix

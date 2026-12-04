/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition

/-!
# Matrix Squares, Square Roots, and Jordan Root Classification

Reusable theory of squares and square roots of invertible matrices via their Jordan normal forms:

1. **Truncated binomial square-root series**: `Matrix.sqrtTruncCoeff` defines the Taylor
   coefficients of $(1 + X)^{1/2}$ recursively over any field $K$ with `2 ≠ 0`
   (`[NeZero (2 : K)]`), satisfying $\sum_{i=0}^{k} c_i c_{k-i} = \mathbf{1}_{k \le 1}$.
2. **Jordan block and Jordan normal matrix square roots**: `Matrix.upperJordanBlockSqrt` and
   `Matrix.jordanNormalMatrixSqrt` construct explicit matrix square roots of invertible Jordan
   blocks `upperJordanBlock r (lam ^ 2)` and Jordan normal matrices over any field with `2 ≠ 0`,
   preserving similarity to `upperJordanBlock r lam` and `jordanNormalMatrix r lam hsum`. Over any
   algebraically closed field with `2 ≠ 0`, `Matrix.exists_sq_eq_of_isUnit` constructs a square
   root of every invertible square matrix.
3. **Jordan normal form of squares and arbitrary square roots**:
   `Matrix.isSimilar_upperJordanBlock_sq` and `Matrix.isSimilar_jordanNormalMatrix_sq` show that
   squaring preserves block sizes and squares eigenvalues whenever all eigenvalues are nonzero and
   `2 ≠ 0`. Consequently, `Matrix.exists_equiv_of_sq_eq_of_isSimilar_jordanNormalMatrix` classifies
   the Jordan normal form of any square root of an invertible matrix up to block permutation.
4. **Nontrivial low-dimensional witnesses**: `Fin 2` witnesses over `ℚ` exhibiting explicit
   block square roots and the obstruction that the nilpotent block `upperJordanBlock 2 0` has no
   square root.

## Main declarations

* `Matrix.sqrtTruncCoeff`, `Matrix.sqrtTruncCoeff_zero`, `Matrix.sqrtTruncCoeff_one`,
  `Matrix.sum_range_sqrtTruncCoeff_mul`: truncated power-series coefficients for $(1 + X)^{1/2}$.
* `Matrix.upperJordanBlockSqrt`, `Matrix.upperJordanBlockSqrt_def`,
  `Matrix.upperJordanBlockSqrt_sq`, `Matrix.isSimilar_upperJordanBlockSqrt`: explicit square root
  of `upperJordanBlock r (lam ^ 2)` and its similarity to `upperJordanBlock r lam`.
* `Matrix.jordanNormalMatrixSqrt`, `Matrix.jordanNormalMatrixSqrt_def`,
  `Matrix.jordanNormalMatrixSqrt_sq`, `Matrix.isSimilar_jordanNormalMatrixSqrt`: blockwise square
  root of a nonsingular Jordan normal matrix.
* `Matrix.exists_sq_eq_of_isUnit`: every invertible square matrix over an algebraically closed field
  with `2 ≠ 0` admits an invertible square root.
* `Matrix.isSimilar_upperJordanBlock_sq`, `Matrix.isSimilar_jordanNormalMatrix_sq`,
  `Matrix.exists_equiv_of_sq_eq_of_isSimilar_jordanNormalMatrix`: Jordan normal form of matrix
  squares and arbitrary square roots of invertible matrices.
* `Matrix.upperJordanBlockSqrt_rat_fin_two_witness`,
  `Matrix.not_exists_sq_eq_upperJordanBlock_zero_fin_two`: concrete `Fin 2` witnesses.
-/

@[expose] public section

open Finset
open scoped Polynomial

namespace Matrix

/-! ### 1. Truncated power-series square root coefficients -/

section Coeffs

/-- Recursive Maclaurin coefficients of $(1 + X)^{1/2}$ over a field `K`: `c 0 = 1`, `c 1 = 1 / 2`,
and for `k ≥ 2`, `2 * c k + ∑_{0 < a < k} c a * c (k - a) = 0`. -/
def sqrtTruncCoeff (K : Type*) [Field K] : ℕ → K
  | 0 => 1
  | m + 1 =>
    ((if m = 0 then (1 : K) else 0) -
      ∑ a : Fin (m + 1),
        if (0 : ℕ) < a.1 then
          sqrtTruncCoeff K a.1 * sqrtTruncCoeff K (m + 1 - a.1)
        else 0) / 2
  termination_by n => n
  decreasing_by
    · exact a.isLt
    · omega

/-- At index `0`, `Matrix.sqrtTruncCoeff K 0 = 1`. -/
@[simp]
theorem sqrtTruncCoeff_zero (K : Type*) [Field K] : sqrtTruncCoeff K 0 = 1 := by
  simp [sqrtTruncCoeff]

/-- At index `1`, `Matrix.sqrtTruncCoeff K 1 = 1 / 2`. -/
@[simp]
theorem sqrtTruncCoeff_one (K : Type*) [Field K] : sqrtTruncCoeff K 1 = 1 / 2 := by
  simp [sqrtTruncCoeff]

private theorem sum_range_eq_sum_fin {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ i ∈ Finset.range n, f i = ∑ i : Fin n, f i.1 :=
  (Fin.sum_univ_eq_sum_range f n).symm

/-- Cauchy-product identity for `Matrix.sqrtTruncCoeff`: for every `k : ℕ`,
`∑ i ∈ Finset.range (k + 1), c i * c (k - i)` equals `1` if `k ≤ 1` and `0` otherwise. -/
theorem sum_range_sqrtTruncCoeff_mul (K : Type*) [Field K] [NeZero (2 : K)] (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), sqrtTruncCoeff K i * sqrtTruncCoeff K (k - i) =
      if k ≤ 1 then 1 else 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rcases k with _ | m
  · simp
  · rw [Finset.sum_range_succ, Nat.sub_self, sqrtTruncCoeff_zero, mul_one,
      Finset.sum_range_succ', Nat.sub_zero, sqrtTruncCoeff_zero, one_mul]
    rcases m with _ | m'
    · simp only [Nat.zero_add, Finset.range_zero, Finset.sum_empty, le_refl,
        ↓reduceIte, sqrtTruncCoeff_one]
      field_simp [h2]
      norm_num
    · have hge : ¬ (m' + 1 + 1 ≤ 1) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hge)]
      have hshift :
          ∑ i ∈ Finset.range (m' + 1),
              sqrtTruncCoeff K (i + 1) * sqrtTruncCoeff K (m' + 1 + 1 - (i + 1)) =
            ∑ a : Fin (m' + 1 + 1),
              if (0 : ℕ) < a.1 then
                sqrtTruncCoeff K a.1 * sqrtTruncCoeff K (m' + 1 + 1 - a.1)
              else 0 := by
        rw [Fin.sum_univ_eq_sum_range
          (fun i ↦ if (0 : ℕ) < i then
            sqrtTruncCoeff K i * sqrtTruncCoeff K (m' + 1 + 1 - i) else 0)
          (m' + 1 + 1)]
        symm
        rw [Finset.sum_range_succ']
        simp only [lt_self_iff_false, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpos : (0 : ℕ) < i + 1 := Nat.succ_pos i
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
      rw [hshift]
      have hdef : sqrtTruncCoeff K (m' + 1 + 1) =
          -(∑ a : Fin (m' + 1 + 1),
            if (0 : ℕ) < a.1 then
              sqrtTruncCoeff K a.1 * sqrtTruncCoeff K (m' + 1 + 1 - a.1)
            else 0) / 2 := by
        rw [sqrtTruncCoeff]
        simp [Nat.add_eq_zero_iff]
      rw [hdef]
      field_simp [h2]
      ring

end Coeffs

/-! ### 2. Explicit square roots of Jordan blocks and invertible matrices -/

section JordanSqrt

variable {K : Type*} [Field K]

/-- Explicit square root of `Matrix.upperJordanBlock r (lam ^ 2)` over a field `K`:
`lam • ∑ k < r, (sqrtTruncCoeff K k * (lam ^ 2)⁻¹ ^ k) • (superdiagonalShift r) ^ k`. -/
def upperJordanBlockSqrt (r : ℕ) (lam : K) : Matrix (Fin r) (Fin r) K :=
  lam • ∑ k ∈ Finset.range r,
    (sqrtTruncCoeff K k * (lam ^ 2)⁻¹ ^ k) •
      (TauCeti.superdiagonalShift r : Matrix (Fin r) (Fin r) K) ^ k

/-- Definitional expansion of `Matrix.upperJordanBlockSqrt`. -/
theorem upperJordanBlockSqrt_def (r : ℕ) (lam : K) :
    upperJordanBlockSqrt r lam =
      lam • ∑ k ∈ Finset.range r,
        (sqrtTruncCoeff K k * (lam ^ 2)⁻¹ ^ k) •
          (TauCeti.superdiagonalShift r : Matrix (Fin r) (Fin r) K) ^ k :=
  rfl

private theorem sum_range_mul_sum_range_shift {r : ℕ} (f : ℕ → K) :
    let N := (TauCeti.superdiagonalShift r : Matrix (Fin r) (Fin r) K)
    (∑ i ∈ Finset.range r, f i • N ^ i) * (∑ j ∈ Finset.range r, f j • N ^ j) =
      ∑ k ∈ Finset.range r,
        (∑ i ∈ Finset.range (k + 1), f i * f (k - i)) • N ^ k := by
  intro N
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← pow_add]
  have hzero :
      ∑ x ∈ Finset.range r, ∑ y ∈ Finset.range r, (f x * f y) • N ^ (x + y) =
        ∑ x ∈ Finset.range r, ∑ y ∈ Finset.range r,
          if x + y < r then (f x * f y) • N ^ (x + y) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hlt
    · rfl
    · have hle : r ≤ x + y := Nat.le_of_not_lt hlt
      rw [PaperLib.Matrix.superdiagonalShift_pow_eq_zero_of_le (R := K) (n := r) hle, smul_zero]
  rw [hzero, ← Finset.sum_product']
  let S : Finset (ℕ × ℕ) := (Finset.range r ×ˢ Finset.range r).filter fun p ↦ p.1 + p.2 < r
  have hfilt :
      ∑ p ∈ Finset.range r ×ˢ Finset.range r,
          (if p.1 + p.2 < r then (f p.1 * f p.2) • N ^ (p.1 + p.2) else 0) =
        ∑ p ∈ S, (f p.1 * f p.2) • N ^ (p.1 + p.2) := by
    rw [Finset.sum_filter]
  rw [hfilt]
  have hfiber :
      ∑ p ∈ S, (f p.1 * f p.2) • N ^ (p.1 + p.2) =
        ∑ k ∈ Finset.range r,
          ∑ p ∈ S.filter (fun p ↦ p.1 + p.2 = k), (f p.1 * f p.2) • N ^ (p.1 + p.2) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2) _
  rw [hfiber]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < r := Finset.mem_range.mp hk
  rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2])]
  rw [← Finset.sum_smul]
  congr 1
  refine Finset.sum_nbij (fun p ↦ p.1) ?_ ?_ ?_ ?_
  · intro p hp
    have hpeq : p.1 + p.2 = k := (Finset.mem_filter.mp hp).2
    exact Finset.mem_range.mpr (by omega)
  · intro p₁ hp₁ p₂ hp₂ h1
    have hp₁' : p₁.1 + p₁.2 = k := (Finset.mem_filter.mp hp₁).2
    have hp₂' : p₂.1 + p₂.2 = k := (Finset.mem_filter.mp hp₂).2
    dsimp only at h1
    ext <;> [exact h1; omega]
  · intro i hi
    have hi_lt : i < k + 1 := Finset.mem_range.mp hi
    refine ⟨(i, k - i), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
        by omega⟩, by omega⟩, rfl⟩
  · intro p hp
    have hpeq : p.1 + p.2 = k := (Finset.mem_filter.mp hp).2
    have hp2 : p.2 = k - p.1 := by omega
    rw [hp2]

/-- Squaring `Matrix.upperJordanBlockSqrt r lam` recovers `Matrix.upperJordanBlock r (lam ^ 2)`
whenever `lam ≠ 0` and `2 ≠ 0` in `K`. -/
theorem upperJordanBlockSqrt_sq [NeZero (2 : K)] (r : ℕ) {lam : K} (hlam : lam ≠ 0) :
    upperJordanBlockSqrt r lam ^ 2 = upperJordanBlock r (lam ^ 2) := by
  have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  rw [upperJordanBlockSqrt_def, sq, smul_mul_smul_comm, ← sq]
  let f : ℕ → K := fun k ↦ sqrtTruncCoeff K k * (lam ^ 2)⁻¹ ^ k
  rw [sum_range_mul_sum_range_shift f]
  have hcoeff (k : ℕ) :
      ∑ i ∈ Finset.range (k + 1), f i * f (k - i) =
        (if k ≤ 1 then 1 else 0) * (lam ^ 2)⁻¹ ^ k := by
    have hpow (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
        f i * f (k - i) =
          (sqrtTruncCoeff K i * sqrtTruncCoeff K (k - i)) * (lam ^ 2)⁻¹ ^ k := by
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      dsimp only [f]
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hi_le]
    rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul, sum_range_sqrtTruncCoeff_mul]
  simp_rw [hcoeff]
  rcases r with _ | _ | m
  · ext i; exact Fin.elim0 i
  · rw [upperJordanBlock_one]
    ext i j
    fin_cases i; fin_cases j
    simp
  · have hrange :
        ∑ k ∈ Finset.range (m + 2),
            ((if k ≤ 1 then (1 : K) else 0) * (lam ^ 2)⁻¹ ^ k) •
              (TauCeti.superdiagonalShift (m + 2) : Matrix (Fin (m + 2)) (Fin (m + 2)) K) ^ k =
          (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) K) +
            (lam ^ 2)⁻¹ • TauCeti.superdiagonalShift (m + 2) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [pow_zero, mul_one, le_refl, ↓reduceIte, pow_one, Nat.zero_add]
      have hzero :
          ∑ k ∈ Finset.range m,
              ((if k + 1 + 1 ≤ 1 then (1 : K) else 0) * (lam ^ 2)⁻¹ ^ (k + 1 + 1)) •
                (TauCeti.superdiagonalShift (m + 2) :
                  Matrix (Fin (m + 2)) (Fin (m + 2)) K) ^ (k + 1 + 1) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hgt : ¬ (k + 1 + 1 ≤ 1) := by omega
        simp [hgt]
      rw [hzero, zero_add]
      simp [add_comm]
    rw [hrange, smul_add, smul_smul, mul_inv_cancel₀ hlam2, one_smul, upperJordanBlock_def]
    congr 1
    ext i j
    simp [Matrix.smul_apply, Matrix.one_apply, Matrix.scalar_apply, Matrix.diagonal_apply]

/-- `Matrix.upperJordanBlockSqrt r lam` is similar to `Matrix.upperJordanBlock r lam` whenever
`lam ≠ 0` and `2 ≠ 0` in `K`. -/
theorem isSimilar_upperJordanBlockSqrt [NeZero (2 : K)] (r : ℕ) {lam : K} (hlam : lam ≠ 0) :
    IsSimilar (upperJordanBlockSqrt r lam) (upperJordanBlock r lam) := by
  let B := upperJordanBlockSqrt r lam
  have htri : B.IsUpperTriangular := by
    intro i j hij
    dsimp only [B, upperJordanBlockSqrt_def]
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hzero :
        ∑ k ∈ Finset.range r,
          ((sqrtTruncCoeff K k * (lam ^ 2)⁻¹ ^ k) •
            ((TauCeti.superdiagonalShift r : Matrix (Fin r) (Fin r) K) ^ k)) i j = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Matrix.smul_apply, smul_eq_mul, PaperLib.Matrix.superdiagonalShift_pow_apply]
      split_ifs with h
      · have hij' : (j : ℕ) < (i : ℕ) := hij
        omega
      · simp
    rw [hzero, mul_zero]
  have hdiag (i : Fin r) : B i i = lam := by
    dsimp only [B, upperJordanBlockSqrt_def]
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    cases r with
    | zero => exact Fin.elim0 i
    | succ m =>
      rw [Finset.sum_range_succ']
      have hzero :
          ∑ k ∈ Finset.range m,
            ((sqrtTruncCoeff K (k + 1) * (lam ^ 2)⁻¹ ^ (k + 1)) •
              ((TauCeti.superdiagonalShift (m + 1) :
                Matrix (Fin (m + 1)) (Fin (m + 1)) K) ^ (k + 1))) i i = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Matrix.smul_apply, smul_eq_mul, PaperLib.Matrix.superdiagonalShift_pow_apply]
        split_ifs with h
        · omega
        · simp
      rw [hzero, zero_add, Matrix.smul_apply, smul_eq_mul, sqrtTruncCoeff_zero, pow_zero, pow_zero,
        Matrix.one_apply_eq, mul_one, mul_one, mul_one]
  have hsuper (i j : Fin r) (hij : (j : ℕ) = (i : ℕ) + 1) : B i j = 1 / (2 * lam) := by
    rcases r with _ | _ | m
    · exact Fin.elim0 i
    · have hi := i.isLt
      have hj := j.isLt
      omega
    · dsimp only [B, upperJordanBlockSqrt_def]
      rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.sum_range_succ',
        Finset.sum_range_succ']
      have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
      have h0 :
          ((sqrtTruncCoeff K 0 * (lam ^ 2)⁻¹ ^ 0) •
            ((TauCeti.superdiagonalShift (m + 2) :
              Matrix (Fin (m + 2)) (Fin (m + 2)) K) ^ 0)) i j = 0 := by
        rw [Matrix.smul_apply, smul_eq_mul, pow_zero]
        change _ * (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) K) i j = 0
        rw [Matrix.one_apply_ne hne, mul_zero]
      have hrest :
          ∑ k ∈ Finset.range m,
            ((sqrtTruncCoeff K (k + 1 + 1) * (lam ^ 2)⁻¹ ^ (k + 1 + 1)) •
              ((TauCeti.superdiagonalShift (m + 2) :
                Matrix (Fin (m + 2)) (Fin (m + 2)) K) ^ (k + 1 + 1))) i j = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Matrix.smul_apply, smul_eq_mul, PaperLib.Matrix.superdiagonalShift_pow_apply]
        split_ifs with h
        · omega
        · simp
      rw [h0, hrest, add_zero, zero_add, Matrix.smul_apply, smul_eq_mul,
        PaperLib.Matrix.superdiagonalShift_pow_apply]
      have hij' : (i : ℕ) + (0 + 1) = (j : ℕ) := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij' h), mul_one, sqrtTruncCoeff_one, pow_one]
      field_simp [hlam]
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hd_ne : (1 / (2 * lam) : K) ≠ 0 := one_div_ne_zero (mul_ne_zero h2 hlam)
  exact isSimilar_upperJordanBlock_of_superdiag_ne_zero B htri lam (1 / (2 * lam)) hdiag hsuper
    hd_ne

/-- Blockwise square root of a Jordan normal matrix with block eigenvalues `lam i ^ 2`. -/
def jordanNormalMatrixSqrt {p n : ℕ} (r : Fin p → ℕ) (lam : Fin p → K) (hsum : ∑ i, r i = n) :
    Matrix (Fin n) (Fin n) K :=
  sigmaBlockDiag r hsum (fun i ↦ upperJordanBlockSqrt (r i) (lam i))

/-- Definitional expansion of `Matrix.jordanNormalMatrixSqrt`. -/
theorem jordanNormalMatrixSqrt_def {p n : ℕ} (r : Fin p → ℕ) (lam : Fin p → K)
    (hsum : ∑ i, r i = n) :
    jordanNormalMatrixSqrt r lam hsum =
      sigmaBlockDiag r hsum (fun i ↦ upperJordanBlockSqrt (r i) (lam i)) :=
  rfl

/-- Squaring `Matrix.jordanNormalMatrixSqrt r lam hsum` yields
`Matrix.jordanNormalMatrix r (fun i ↦ lam i ^ 2) hsum` whenever all `lam i ≠ 0` and `2 ≠ 0`. -/
theorem jordanNormalMatrixSqrt_sq [NeZero (2 : K)] {p n : ℕ} (r : Fin p → ℕ) (lam : Fin p → K)
    (hsum : ∑ i, r i = n) (hlam : ∀ i, lam i ≠ 0) :
    jordanNormalMatrixSqrt r lam hsum ^ 2 =
      jordanNormalMatrix r (fun i ↦ lam i ^ 2) hsum := by
  rw [jordanNormalMatrixSqrt_def, ← sigmaBlockDiag_pow, jordanNormalMatrix_def]
  congr 1
  funext i
  exact upperJordanBlockSqrt_sq (r i) (hlam i)

/-- `Matrix.jordanNormalMatrixSqrt r lam hsum` is similar to `Matrix.jordanNormalMatrix r lam hsum`
whenever all `lam i ≠ 0` and `2 ≠ 0`. -/
theorem isSimilar_jordanNormalMatrixSqrt [NeZero (2 : K)] {p n : ℕ} (r : Fin p → ℕ)
    (lam : Fin p → K) (hsum : ∑ i, r i = n) (hlam : ∀ i, lam i ≠ 0) :
    IsSimilar (jordanNormalMatrixSqrt r lam hsum) (jordanNormalMatrix r lam hsum) :=
  isSimilar_sigmaBlockDiag r hsum (fun i ↦ isSimilar_upperJordanBlockSqrt (r i) (hlam i))

/-- Every invertible square matrix over an algebraically closed field with `2 ≠ 0` admits an
invertible square root. -/
theorem exists_sq_eq_of_isUnit [IsAlgClosed K] [NeZero (2 : K)] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) :
    ∃ S : Matrix (Fin n) (Fin n) K, IsUnit S ∧ S ^ 2 = A := by
  obtain ⟨p, r, μ, hsum, hr, hsim⟩ := exists_isSimilar_jordanNormalMatrix A
  obtain ⟨P, hP⟩ := isSimilar_iff.mp hsim
  have hJ_unit : IsUnit (jordanNormalMatrix r μ hsum) := hsim.isUnit_iff.mp hA
  have hJ_det : (jordanNormalMatrix r μ hsum).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hJ_unit).ne_zero
  have hμ : ∀ i : Fin p, μ i ≠ 0 := by
    intro i hi
    apply hJ_det
    rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_jordanNormalMatrix r μ hsum)]
    let a : Fin n := Fin.cast hsum (finSigmaFinEquiv ⟨i, ⟨0, hr i⟩⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    change jordanNormalMatrix r μ hsum a a = 0
    simp only [a, jordanNormalMatrix_apply_same, upperJordanBlock_apply_diag, hi]
  have hsqrt (i : Fin p) : ∃ lam : K, lam ^ 2 = μ i := by
    obtain ⟨lam, hlam⟩ := IsAlgClosed.isSquare (μ i)
    exact ⟨lam, by rw [sq, hlam]⟩
  choose lam hlam_sq using hsqrt
  have hlam_ne (i : Fin p) : lam i ≠ 0 := by
    intro h0
    apply hμ i
    rw [← hlam_sq i, h0]
    norm_num
  let SJ : Matrix (Fin n) (Fin n) K := jordanNormalMatrixSqrt r lam hsum
  have hSJ_sq : SJ ^ 2 = jordanNormalMatrix r μ hsum := by
    simpa only [SJ, hlam_sq] using jordanNormalMatrixSqrt_sq r lam hsum hlam_ne
  let S : Matrix (Fin n) (Fin n) K := P.inv * SJ * P.val
  have hS_sq : S ^ 2 = A := by
    calc
      S ^ 2 = P.inv * SJ * P.val * (P.inv * SJ * P.val) := sq S
      _ = P.inv * (SJ * (P.val * P.inv * SJ)) * P.val := by
        simp only [Matrix.mul_assoc]
      _ = P.inv * SJ ^ 2 * P.val := by
        rw [P.val_inv, Matrix.one_mul, ← sq SJ, Matrix.mul_assoc]
      _ = P.inv * (P.val * A * P.inv) * P.val := by rw [hSJ_sq, hP]
      _ = P.inv * P.val * A * (P.inv * P.val) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [P.inv_val, Matrix.one_mul, Matrix.mul_one]
  have hS_unit : IsUnit S := by
    have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    rw [← hS_sq, sq, Matrix.det_mul] at hA_det
    exact (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_of_mul_isUnit_left hA_det)
  exact ⟨S, hS_unit, hS_sq⟩

end JordanSqrt

/-! ### 3. Jordan normal form of squares and arbitrary square roots -/

section Classification

variable {K : Type*} [Field K]

/-- Squaring a nonsingular upper Jordan block `upperJordanBlock r μ` (`μ ≠ 0`) over a field with
`2 ≠ 0` preserves block size and squares the eigenvalue:
`IsSimilar ((upperJordanBlock r μ) ^ 2) (upperJordanBlock r (μ ^ 2))`. -/
theorem isSimilar_upperJordanBlock_sq [NeZero (2 : K)] (r : ℕ) {μ : K} (hμ : μ ≠ 0) :
    IsSimilar (upperJordanBlock r μ ^ 2) (upperJordanBlock r (μ ^ 2)) := by
  rcases r with _ | _ | m
  · have heq : upperJordanBlock 0 μ ^ 2 = upperJordanBlock 0 (μ ^ 2) := by
      ext i; exact Fin.elim0 i
    rw [heq]
  · have heq : upperJordanBlock 1 μ ^ 2 = upperJordanBlock 1 (μ ^ 2) := by
      ext i j; fin_cases i; fin_cases j; simp [sq]
    rw [heq]
  · have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    have hpoly : upperJordanBlock (m + 2) μ ^ 2 =
        Polynomial.aeval (upperJordanBlock (m + 2) μ) (Polynomial.X ^ 2 : K[X]) := by
      simp
    rw [hpoly]
    have hev : (Polynomial.X ^ 2 : K[X]).eval μ = μ ^ 2 := by simp
    rw [← hev, isSimilar_aeval_upperJordanBlock_iff (K := K) (n := m + 2) (by omega) μ]
    simp only [Polynomial.derivative_X_pow, Nat.cast_ofNat, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ne_eq]
    exact mul_ne_zero h2 (pow_ne_zero _ hμ)

/-- Squaring a nonsingular Jordan normal matrix over a field with `2 ≠ 0` produces a matrix similar
to the Jordan normal matrix with the same block sizes and squared eigenvalues. -/
theorem isSimilar_jordanNormalMatrix_sq [NeZero (2 : K)] {p n : ℕ} (r : Fin p → ℕ)
    (μ : Fin p → K) (hsum : ∑ i, r i = n) (hμ : ∀ i, μ i ≠ 0) :
    IsSimilar (jordanNormalMatrix r μ hsum ^ 2)
      (jordanNormalMatrix r (fun i ↦ μ i ^ 2) hsum) := by
  rw [jordanNormalMatrix_def, ← sigmaBlockDiag_pow, jordanNormalMatrix_def]
  exact isSimilar_sigmaBlockDiag r hsum fun i ↦ isSimilar_upperJordanBlock_sq (r i) (hμ i)

/-- **Classification of Jordan normal forms of square roots of invertible matrices.**
Over any field `K` with `2 ≠ 0`, if `M` is invertible with Jordan normal form
`jordanNormalMatrix r lam hsum` (positive block sizes `r i`) and `S` is any square root `S ^ 2 = M`
with Jordan normal form `jordanNormalMatrix l mu hsum'` (positive block sizes `l j`), then `S` and
`M` have the same number of Jordan blocks (`q = p`) and there exists a block permutation
`σ : Fin q ≃ Fin p` with `l j = r (σ j)` and `mu j ^ 2 = lam (σ j)` for every `j`. -/
theorem exists_equiv_of_sq_eq_of_isSimilar_jordanNormalMatrix [NeZero (2 : K)] {n p q : ℕ}
    {M S : Matrix (Fin n) (Fin n) K} (hM_unit : IsUnit M) (hsq : S ^ 2 = M)
    {r : Fin p → ℕ} {lam : Fin p → K} (hsum : ∑ i, r i = n) (hr : ∀ i, 0 < r i)
    (hM_jnf : IsSimilar M (jordanNormalMatrix r lam hsum))
    {l : Fin q → ℕ} {mu : Fin q → K} (hsum' : ∑ j, l j = n) (hl : ∀ j, 0 < l j)
    (hS_jnf : IsSimilar S (jordanNormalMatrix l mu hsum')) :
    ∃ σ : Fin q ≃ Fin p, ∀ j, l j = r (σ j) ∧ mu j ^ 2 = lam (σ j) := by
  have hS_unit : IsUnit S := by
    have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
    rw [← hsq, sq, Matrix.det_mul] at hM_det
    exact (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_of_mul_isUnit_left hM_det)
  have hJ_S_det : (jordanNormalMatrix l mu hsum').det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (hS_jnf.isUnit_iff.mp hS_unit)).ne_zero
  have hmu : ∀ j : Fin q, mu j ≠ 0 := by
    intro j hj
    apply hJ_S_det
    rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_jordanNormalMatrix l mu hsum')]
    let a : Fin n := Fin.cast hsum' (finSigmaFinEquiv ⟨j, ⟨0, hl j⟩⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    change jordanNormalMatrix l mu hsum' a a = 0
    simp only [a, jordanNormalMatrix_apply_same, upperJordanBlock_apply_diag, hj]
  have hsq_sim :
      IsSimilar (jordanNormalMatrix l (fun j ↦ mu j ^ 2) hsum')
        (jordanNormalMatrix r lam hsum) :=
    (isSimilar_jordanNormalMatrix_sq l mu hsum' hmu).symm.trans
      (((hS_jnf.pow 2).symm.trans (by rw [hsq]; exact hM_jnf)))
  obtain ⟨σ, hσ⟩ :=
    (isSimilar_jordanNormalMatrix_iff_exists_equiv hsum' hsum hl hr).mp hsq_sim
  exact ⟨σ, fun j ↦ ⟨(hσ j).1.symm, (hσ j).2.symm⟩⟩

end Classification

/-! ### 4. Nontrivial low-dimensional witnesses -/

section Witnesses

/-- Over `ℚ`, `upperJordanBlockSqrt 2 (1 : ℚ)` squares to `upperJordanBlock 2 1` and is similar
to `upperJordanBlock 2 1`. -/
theorem upperJordanBlockSqrt_rat_fin_two_witness :
    upperJordanBlockSqrt 2 (1 : ℚ) ^ 2 = upperJordanBlock 2 (1 : ℚ) ∧
      IsSimilar (upperJordanBlockSqrt 2 (1 : ℚ)) (upperJordanBlock 2 (1 : ℚ)) := by
  refine ⟨?_, isSimilar_upperJordanBlockSqrt 2 one_ne_zero⟩
  simpa using upperJordanBlockSqrt_sq 2 (one_ne_zero : (1 : ℚ) ≠ 0)

/-- Sharpness of invertibility: over any field `K`, the nilpotent Jordan block
`upperJordanBlock 2 0` admits no square root in `Matrix (Fin 2) (Fin 2) K`. -/
theorem not_exists_sq_eq_upperJordanBlock_zero_fin_two (K : Type*) [Field K] :
    ¬ ∃ S : Matrix (Fin 2) (Fin 2) K, S ^ 2 = upperJordanBlock 2 (0 : K) := by
  rintro ⟨S, hS⟩
  have hS_sq : S * S = upperJordanBlock 2 (0 : K) := by rwa [sq] at hS
  have hdet_sq : S.det * S.det = 0 := by
    rw [← Matrix.det_mul, hS_sq, upperJordanBlock_zero,
      Matrix.det_of_isUpperTriangular (by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [TauCeti.superdiagonalShift_apply] at hij ⊢)]
    simp [TauCeti.superdiagonalShift_apply]
  have hdet0 : S.det = 0 := mul_self_eq_zero.mp hdet_sq
  have hch := Matrix.aeval_self_charpoly S
  have hcp : S.charpoly = Polynomial.X ^ 2 - Polynomial.C S.trace * Polynomial.X +
      Polynomial.C S.det :=
    Matrix.charpoly_fin_two S
  rw [hcp, hdet0, map_zero, add_zero, map_sub, map_pow, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, sub_eq_zero] at hch
  have hS_sq' : S ^ 2 = S.trace • (1 : Matrix (Fin 2) (Fin 2) K) * S := hch
  rw [hS, smul_mul_assoc, Matrix.one_mul] at hS_sq'
  have htr : S.trace = 0 := by
    have h00 := congrFun (congrFun hS_sq' 0) 0
    have h11 := congrFun (congrFun hS_sq' 1) 1
    simp only [upperJordanBlock_apply, Fin.isValue, ↓reduceIte,
      Matrix.smul_apply, smul_eq_mul] at h00 h11
    have htr_eq : S.trace = S 0 0 + S 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
    have hsq0 : S.trace * S.trace = 0 := by
      calc
        S.trace * S.trace = S.trace * (S 0 0 + S 1 1) := by rw [htr_eq]
        _ = S.trace * S 0 0 + S.trace * S 1 1 := by ring
        _ = 0 + 0 := by rw [← h00, ← h11]
        _ = 0 := add_zero 0
    exact mul_self_eq_zero.mp hsq0
  rw [htr, zero_smul] at hS_sq'
  have h01 := congrFun (congrFun hS_sq' 0) 1
  simp [upperJordanBlock_apply] at h01

end Witnesses

end Matrix

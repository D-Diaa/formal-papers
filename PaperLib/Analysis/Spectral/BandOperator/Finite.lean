module

public import PaperLib.Analysis.Spectral.BandOperator.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Finite-Order $(r, q)$-Band Matrices, Finite-Rank Hankel Theory, and Cayley--Hamilton

Finite-order $(r, q)$-band matrices of order $L \ge \max(r, q)$, exact power support and boundary
diagonal formulas, finite left and right Krylov factorizations of the infinite generalized Hankel
matrix through $K^L$, exact leading Hankel determinant product and subdiagonal reconstruction
identities, finite Hankel rank characterization and equivalence with boundary-column and
boundary-row linear recurrences, Cayley--Hamilton moment recurrence and identification with
finite-rank coefficients for $q = 1$ and $r = 1$, diagonal-transpose similarity, and concrete
arithmetic witnesses.

## Main declarations

- `IsFiniteBandMatrix`, `finMoment`, `finMoment_of_lt`, `isFiniteBandMatrix_pow_upper`,
  `isFiniteBandMatrix_pow_lower`, `finPow_apply_superdiag`, `finPow_apply_subdiag`,
  `finPow_apply_subdiag_ne_zero`, `isNormalizedMoments_finMoment`: finite $(r, q)$-band matrices of
  order $L$, moment sequences, power support and extreme diagonals, and band-normalization.
- `finLeftKrylov`, `finRightKrylov`, `hankelEntry_finMoment_eq_sum`,
  `isLowerTriangular_finLeftKrylovBlock`, `finLeftKrylovBlock_diag`,
  `isUpperTriangular_finRightKrylovBlock`, `finRightKrylovBlock_diag`,
  `finRightKrylovBlock_diag_ne_zero`, `hankelDet_finMoment_eq_prod`,
  `hankelDet_finMoment_ne_zero`, `hankelDet_finMoment_lt_q`,
  `hankelDet_finMoment_add_q_eq_prod`, `finSubdiag_eq_hankelDet_div`,
  `rank_submatrix_hankelMatrix_finMoment_le`, `rank_hankelSubmatrix_finMoment`,
  `rank_leadingSubmatrix_hankelMatrix_finMoment`, `det_submatrix_hankelMatrix_finMoment_eq_zero`:
  finite Krylov factorization, leading Hankel determinants, subdiagonal recovery, and rank $L$.
- `HasFiniteHankelRank`, `hasFiniteHankelRank_iff_rowSpan`, `hasFiniteHankelRank_iff_rank_le`,
  `hasFiniteHankelRank_finMoment`, `existsUnique_rowFRC`, `hankelEntry_row_shift_of_rowFRC`,
  `existsUnique_colFRC`, `hankelEntry_col_shift_of_colFRC`, `finMoment_eq_sum_charpoly`,
  `eq_neg_charpoly_coeff_of_q_one`, `eq_neg_charpoly_coeff_of_r_one`,
  `colFRC_eq_neg_charpoly_coeff`, `rowFRC_eq_neg_charpoly_coeff`: finite Hankel rank equivalences,
  unique boundary-row/column finite-rank coefficients, and Cayley--Hamilton identification.
- `pow_apply_of_diag_conj_transpose`, `charpoly_eq_of_diag_conj_transpose`: finite
  diagonal-transpose similarity invariance of powers and characteristic polynomials.
- `witnessJacobiFin`, `isFiniteBandMatrix_witnessJacobiFin`, `hankelDet_witnessJacobiFin_zero`,
  `hankelDet_witnessJacobiFin_one`, `hankelDet_witnessJacobiFin_two`,
  `charpoly_witnessJacobiFin`, `witnessOneTwoFin`, `isFiniteBandMatrix_witnessOneTwoFin`,
  `witnessOneTwoFin_col4`, `witnessOneTwoFin_col5_ne`: concrete finite Jacobi and multi-residue
  $(1, 2)$-band witnesses.
-/

public section
noncomputable section
namespace BandOperator

/-! ### Finite $(r, q)$-Band Matrices and Power Support -/

section FiniteBandMatrix
variable {R : Type*}

/-- A finite `(r, q)`-band matrix `M : Matrix (Fin L) (Fin L) R` of order `L` satisfies `1 ≤ r`,
`1 ≤ q`, `r ≤ L`, `q ≤ L`, band support `-q ≤ k - i ≤ r`, unit `r`-th superdiagonal, and
nowhere-vanishing `q`-th subdiagonal. -/
def IsFiniteBandMatrix [Zero R] [One R] (r q L : ℕ) (M : Matrix (Fin L) (Fin L) R) : Prop :=
  1 ≤ r ∧ 1 ≤ q ∧ r ≤ L ∧ q ≤ L ∧
    (∀ i k : Fin L, i.1 + r < k.1 → M i k = 0) ∧ (∀ i k : Fin L, k.1 + q < i.1 → M i k = 0) ∧
    (∀ (i : ℕ) (hi : i + r < L), M ⟨i, by omega⟩ ⟨i + r, hi⟩ = 1) ∧
    (∀ (i : ℕ) (hi : i + q < L), M ⟨i + q, hi⟩ ⟨i, by omega⟩ ≠ 0)

theorem isFiniteBandMatrix_def [Zero R] [One R] (r q L : ℕ) (M : Matrix (Fin L) (Fin L) R) :
    IsFiniteBandMatrix r q L M = (1 ≤ r ∧ 1 ≤ q ∧ r ≤ L ∧ q ≤ L ∧
      (∀ i k : Fin L, i.1 + r < k.1 → M i k = 0) ∧ (∀ i k : Fin L, k.1 + q < i.1 → M i k = 0) ∧
      (∀ (i : ℕ) (hi : i + r < L), M ⟨i, by omega⟩ ⟨i + r, hi⟩ = 1) ∧
      (∀ (i : ℕ) (hi : i + q < L), M ⟨i + q, hi⟩ ⟨i, by omega⟩ ≠ 0)) := by rfl

@[simp, grind =]
theorem isFiniteBandMatrix_iff [Zero R] [One R] {r q L : ℕ} {M : Matrix (Fin L) (Fin L) R} :
    IsFiniteBandMatrix r q L M ↔ 1 ≤ r ∧ 1 ≤ q ∧ r ≤ L ∧ q ≤ L ∧
      (∀ i k : Fin L, i.1 + r < k.1 → M i k = 0) ∧ (∀ i k : Fin L, k.1 + q < i.1 → M i k = 0) ∧
      (∀ (i : ℕ) (hi : i + r < L), M ⟨i, by omega⟩ ⟨i + r, hi⟩ = 1) ∧
      (∀ (i : ℕ) (hi : i + q < L), M ⟨i + q, hi⟩ ⟨i, by omega⟩ ≠ 0) := Iff.rfl

section Projections
variable [Zero R] [One R] {r q L : ℕ} {M : Matrix (Fin L) (Fin L) R}
theorem IsFiniteBandMatrix.r_pos (hM : IsFiniteBandMatrix r q L M) : 0 < r := hM.1

theorem IsFiniteBandMatrix.q_pos (hM : IsFiniteBandMatrix r q L M) : 0 < q := hM.2.1

theorem IsFiniteBandMatrix.r_le (hM : IsFiniteBandMatrix r q L M) : r ≤ L := hM.2.2.1

theorem IsFiniteBandMatrix.q_le (hM : IsFiniteBandMatrix r q L M) : q ≤ L := hM.2.2.2.1

theorem IsFiniteBandMatrix.apply_eq_zero_of_upper (hM : IsFiniteBandMatrix r q L M)
    {i k : Fin L} (hik : i.1 + r < k.1) : M i k = 0 := hM.2.2.2.2.1 i k hik

theorem IsFiniteBandMatrix.apply_eq_zero_of_lower (hM : IsFiniteBandMatrix r q L M)
    {i k : Fin L} (hik : k.1 + q < i.1) : M i k = 0 := hM.2.2.2.2.2.1 i k hik

theorem IsFiniteBandMatrix.apply_superdiag (hM : IsFiniteBandMatrix r q L M)
    {i : ℕ} (hi : i + r < L) : M ⟨i, by omega⟩ ⟨i + r, hi⟩ = 1 := hM.2.2.2.2.2.2.1 i hi

theorem IsFiniteBandMatrix.apply_subdiag_ne_zero (hM : IsFiniteBandMatrix r q L M)
    {i : ℕ} (hi : i + q < L) : M ⟨i + q, hi⟩ ⟨i, by omega⟩ ≠ 0 := hM.2.2.2.2.2.2.2 i hi
end Projections

/-- The `k`-th moment entry `(M ^ k) m n` of a finite matrix `M : Matrix (Fin L) (Fin L) R`,
extended by `0` outside `Fin L × Fin L`. -/
def finMoment [Semiring R] {L : ℕ} (M : Matrix (Fin L) (Fin L) R) (k m n : ℕ) : R :=
  if hm : m < L then if hn : n < L then (M ^ k) ⟨m, hm⟩ ⟨n, hn⟩ else 0 else 0

theorem finMoment_def [Semiring R] {L : ℕ} (M : Matrix (Fin L) (Fin L) R) (k m n : ℕ) :
    finMoment M k m n =
      if hm : m < L then if hn : n < L then (M ^ k) ⟨m, hm⟩ ⟨n, hn⟩ else 0 else 0 := by rfl

@[simp, grind =]
theorem finMoment_of_lt [Semiring R] {L : ℕ} (M : Matrix (Fin L) (Fin L) R) (k : ℕ) {m n : ℕ}
    (hm : m < L) (hn : n < L) : finMoment M k m n = (M ^ k) ⟨m, hm⟩ ⟨n, hn⟩ := by
  simp [finMoment, hm, hn]

/-- Upper band vanishing of powers of a finite `(r, q)`-band matrix: `(M ^ k) i j = 0` for
`i.1 + k * r < j.1`. -/
theorem isFiniteBandMatrix_pow_upper [Semiring R] {r q L : ℕ} {M : Matrix (Fin L) (Fin L) R}
    (hM : IsFiniteBandMatrix r q L M) :
    ∀ k (i j : Fin L), i.1 + k * r < j.1 → (M ^ k) i j = 0 := by
  intro k; induction k with
  | zero => intro i j hij; rw [pow_zero]; exact Matrix.one_apply_ne fun h ↦ by simp [h] at hij
  | succ k ih =>
    intro i j hij; rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    rcases lt_or_ge (i.1 + k * r) s.1 with hs | hs
    · rw [ih i s hs, zero_mul]
    · rw [hM.apply_eq_zero_of_upper (by rw [Nat.succ_mul] at hij; omega), mul_zero]

/-- Lower band vanishing of powers of a finite `(r, q)`-band matrix: `(M ^ k) i j = 0` for
`j.1 + k * q < i.1`. -/
theorem isFiniteBandMatrix_pow_lower [Semiring R] {r q L : ℕ} {M : Matrix (Fin L) (Fin L) R}
    (hM : IsFiniteBandMatrix r q L M) :
    ∀ k (i j : Fin L), j.1 + k * q < i.1 → (M ^ k) i j = 0 := by
  intro k; induction k with
  | zero => intro i j hij; rw [pow_zero]; exact Matrix.one_apply_ne fun h ↦ by simp [h] at hij
  | succ k ih =>
    intro i j hij; rw [pow_succ', Matrix.mul_apply]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    rcases lt_or_ge (j.1 + k * q) s.1 with hs | hs
    · rw [ih s j hs, mul_zero]
    · rw [hM.apply_eq_zero_of_lower (by rw [Nat.succ_mul] at hij; omega), zero_mul]

/-- Exact `k * r`-th superdiagonal of `M ^ k` for a finite `(r, q)`-band matrix:
`(M ^ k) ⟨i, _⟩ ⟨i + k * r, hi⟩ = 1` whenever `i + k * r < L`. -/
theorem finPow_apply_superdiag [Semiring R] {r q L : ℕ} {M : Matrix (Fin L) (Fin L) R}
    (hM : IsFiniteBandMatrix r q L M) :
    ∀ k (i : ℕ) (hi : i + k * r < L), (M ^ k) ⟨i, by omega⟩ ⟨i + k * r, hi⟩ = 1 := by
  intro k; induction k with
  | zero => intro i hi; simp
  | succ k ih =>
    intro i hi; have hmul : (k + 1) * r = k * r + r := Nat.succ_mul k r
    have hkr : i + k * r < L := by omega
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single (⟨i + k * r, hkr⟩ : Fin L)]
    · rw [ih i hkr, one_mul]; have hsup := hM.apply_superdiag (i := i + k * r) (by omega)
      convert hsup using 2; ext; dsimp; omega
    · intro s _ hs; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hs) with hlt | hgt
      · rw [hM.apply_eq_zero_of_upper (by dsimp at hlt ⊢; omega), mul_zero]
      · rw [isFiniteBandMatrix_pow_upper hM k _ s hgt, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Exact `k * q`-th subdiagonal of `M ^ k` over a commutative ring for a finite `(r, q)`-band
matrix whenever `j + k * q < L`. -/
theorem finPow_apply_subdiag [CommRing R] {r q L : ℕ} {M : Matrix (Fin L) (Fin L) R}
    (hM : IsFiniteBandMatrix r q L M) :
    ∀ k (j : ℕ) (hj : j + k * q < L),
      (M ^ k) ⟨j + k * q, hj⟩ ⟨j, by omega⟩ =
        ∏ t ∈ Finset.range k,
          if ht : j + (t + 1) * q < L then
            M ⟨j + (t + 1) * q, ht⟩ ⟨j + t * q, by rw [Nat.succ_mul] at ht; omega⟩
          else 0 := by
  intro k; induction k with
  | zero => intro j hj; simp
  | succ k ih =>
    intro j hj; have hmul : (k + 1) * q = k * q + q := Nat.succ_mul k q
    have hkq : j + k * q < L := by omega
    rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single (⟨j + k * q, hkq⟩ : Fin L)]
    · rw [ih j hkq, Finset.prod_range_succ, mul_comm]; simp only [hj, ↓reduceDIte]
    · intro s _ hs; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hs) with hlt | hgt
      · rw [hM.apply_eq_zero_of_lower (by dsimp at hlt ⊢; omega), zero_mul]
      · rw [isFiniteBandMatrix_pow_lower hM k s _ hgt, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Over an integral domain, the `k * q`-th subdiagonal entry `(M ^ k) ⟨j + k * q, hj⟩ ⟨j, _⟩`
of a finite `(r, q)`-band matrix is nonzero whenever `j + k * q < L`. -/
theorem finPow_apply_subdiag_ne_zero [CommRing R] [IsDomain R] {r q L : ℕ}
    {M : Matrix (Fin L) (Fin L) R} (hM : IsFiniteBandMatrix r q L M) (k j : ℕ)
    (hj : j + k * q < L) : (M ^ k) ⟨j + k * q, hj⟩ ⟨j, by omega⟩ ≠ 0 := by
  rw [finPow_apply_subdiag hM k j hj, Finset.prod_ne_zero_iff]
  intro t ht; rw [Finset.mem_range] at ht
  have htq : (t + 1) * q ≤ k * q := Nat.mul_le_mul_right q (Nat.succ_le_of_lt ht)
  have hlt : j + (t + 1) * q < L := by omega
  have hmul : (t + 1) * q = t * q + q := Nat.succ_mul t q
  simp only [hlt, ↓reduceDIte]
  have hsub := hM.apply_subdiag_ne_zero (i := j + t * q) (by omega)
  convert hsub using 2; ext; dsimp; omega

/-- Every finite `(r, q)`-band matrix has band-normalized moment sequence `finMoment M`. -/
theorem isNormalizedMoments_finMoment [Semiring R] {r q L : ℕ} {M : Matrix (Fin L) (Fin L) R}
    (hM : IsFiniteBandMatrix r q L M) : IsNormalizedMoments r q (finMoment M) := by
  rw [isNormalizedMoments_iff]
  refine ⟨fun l m n hm hn hcond ↦ ?_, fun l m n hm hn hlt ↦ ?_⟩
  · have hmL : m < L := lt_of_lt_of_le hm hM.r_le
    have hnL : n < L := lt_of_lt_of_le hn hM.q_le
    rw [finMoment_of_lt M l hmL hnL]
    rcases hcond with rfl | hle
    · simp only [pow_zero, zero_mul, add_zero]
      by_cases hmn : m = n
      · subst hmn; simp
      · simp [hmn, Matrix.one_apply_ne (show (⟨m, hmL⟩ : Fin L) ≠ ⟨n, hnL⟩ by
          intro h; exact hmn (congrArg Fin.val h))]
    · by_cases hmn : m + l * r = n
      · simp only [hmn, ↓reduceIte]
        have hsup := finPow_apply_superdiag hM l m (by omega)
        convert hsup using 2; ext; exact hmn.symm
      · simp only [hmn, ↓reduceIte]
        exact isFiniteBandMatrix_pow_upper hM l ⟨m, hmL⟩ ⟨n, hnL⟩ (by dsimp; omega)
  · rw [finMoment_of_lt M l (lt_of_lt_of_le hm hM.r_le) (lt_of_lt_of_le hn hM.q_le)]
    exact isFiniteBandMatrix_pow_lower hM l _ _ hlt

end FiniteBandMatrix

/-! ### Finite Krylov Factorization, Leading Hankel Determinants, and Rank -/

section FiniteKrylovAndRank
variable {R : Type*}

/-- Finite left Krylov matrix `Â : ℕ → Fin L → R` associated to `M : Matrix (Fin L) (Fin L) R`. -/
def finLeftKrylov [Semiring R] (r : ℕ) {L : ℕ} (hr0 : 0 < r) (hr : r ≤ L)
    (M : Matrix (Fin L) (Fin L) R) (i : ℕ) (s : Fin L) : R :=
  (M ^ (i / r)) ⟨i % r, lt_of_lt_of_le (Nat.mod_lt i hr0) hr⟩ s

theorem finLeftKrylov_def [Semiring R] (r : ℕ) {L : ℕ} (hr0 : 0 < r) (hr : r ≤ L)
    (M : Matrix (Fin L) (Fin L) R) (i : ℕ) (s : Fin L) :
    finLeftKrylov r hr0 hr M i s =
      (M ^ (i / r)) ⟨i % r, lt_of_lt_of_le (Nat.mod_lt i hr0) hr⟩ s := by rfl

/-- Finite right Krylov matrix `B̂ : Fin L → ℕ → R` associated to `M : Matrix (Fin L) (Fin L) R`. -/
def finRightKrylov [Semiring R] (q : ℕ) {L : ℕ} (hq0 : 0 < q) (hq : q ≤ L)
    (M : Matrix (Fin L) (Fin L) R) (s : Fin L) (j : ℕ) : R :=
  (M ^ (j / q)) s ⟨j % q, lt_of_lt_of_le (Nat.mod_lt j hq0) hq⟩

theorem finRightKrylov_def [Semiring R] (q : ℕ) {L : ℕ} (hq0 : 0 < q) (hq : q ≤ L)
    (M : Matrix (Fin L) (Fin L) R) (s : Fin L) (j : ℕ) :
    finRightKrylov q hq0 hq M s j =
      (M ^ (j / q)) s ⟨j % q, lt_of_lt_of_le (Nat.mod_lt j hq0) hq⟩ := by rfl

/-- Exact rank-`L` Krylov factorization of the generalized Hankel array of `finMoment M`. -/
theorem hankelEntry_finMoment_eq_sum [Semiring R] {r q L : ℕ} (hr0 : 0 < r) (hq0 : 0 < q)
    (hr : r ≤ L) (hq : q ≤ L) (M : Matrix (Fin L) (Fin L) R) (i j : ℕ) :
    hankelEntry r q (finMoment M) i j =
      ∑ s : Fin L, finLeftKrylov r hr0 hr M i s * finRightKrylov q hq0 hq M s j := by
  have hi : i % r < L := lt_of_lt_of_le (Nat.mod_lt i hr0) hr
  have hj : j % q < L := lt_of_lt_of_le (Nat.mod_lt j hq0) hq
  rw [hankelEntry_def, finMoment_of_lt M (i / r + j / q) hi hj, pow_add, Matrix.mul_apply]; rfl

private lemma mod_add_div_mul (n d : ℕ) : n % d + (n / d) * d = n := by
  rw [add_comm, Nat.mul_comm, Nat.div_add_mod]

/-- Leading `L × L` block of `finLeftKrylov` is lower-triangular. -/
theorem isLowerTriangular_finLeftKrylovBlock [Semiring R] {r q L : ℕ}
    {M : Matrix (Fin L) (Fin L) R} (hM : IsFiniteBandMatrix r q L M) :
    (Matrix.of fun i s : Fin L ↦ finLeftKrylov r hM.r_pos hM.r_le M i.1 s).IsLowerTriangular := by
  intro i s his; have hlt : i.1 < s.1 := his; simp only [Matrix.of_apply, finLeftKrylov_def]
  have hdiv := mod_add_div_mul i.1 r
  exact isFiniteBandMatrix_pow_upper hM (i.1 / r) _ s (by dsimp; omega)

/-- Diagonal entries of the leading `L × L` block of `finLeftKrylov` equal `1`. -/
theorem finLeftKrylovBlock_diag [Semiring R] {r q L : ℕ} {M : Matrix (Fin L) (Fin L) R}
    (hM : IsFiniteBandMatrix r q L M) (i : Fin L) :
    finLeftKrylov r hM.r_pos hM.r_le M i.1 i = 1 := by
  rw [finLeftKrylov_def]; have hdiv := mod_add_div_mul i.1 r
  have hsup := finPow_apply_superdiag hM (i.1 / r) (i.1 % r) (by omega)
  convert hsup using 2; ext; exact hdiv.symm

/-- Leading `L × L` block of `finRightKrylov` is upper-triangular. -/
theorem isUpperTriangular_finRightKrylovBlock [Semiring R] {r q L : ℕ}
    {M : Matrix (Fin L) (Fin L) R} (hM : IsFiniteBandMatrix r q L M) :
    (Matrix.of fun s j : Fin L ↦ finRightKrylov q hM.q_pos hM.q_le M s j.1).IsUpperTriangular := by
  intro s j hjs; have hlt : j.1 < s.1 := hjs; simp only [Matrix.of_apply, finRightKrylov_def]
  have hdiv := mod_add_div_mul j.1 q
  exact isFiniteBandMatrix_pow_lower hM (j.1 / q) s _ (by dsimp; omega)

/-- Exact diagonal formula for the leading `L × L` block of `finRightKrylov`. -/
theorem finRightKrylovBlock_diag [CommRing R] {r q L : ℕ} {M : Matrix (Fin L) (Fin L) R}
    (hM : IsFiniteBandMatrix r q L M) (j : Fin L) :
    finRightKrylov q hM.q_pos hM.q_le M j j.1 =
      ∏ t ∈ Finset.range (j.1 / q),
        if ht : j.1 % q + (t + 1) * q < L then
          M ⟨j.1 % q + (t + 1) * q, ht⟩ ⟨j.1 % q + t * q, by rw [Nat.succ_mul] at ht; omega⟩
        else 0 := by
  rw [finRightKrylov_def]; have hdiv := mod_add_div_mul j.1 q
  have hsub := finPow_apply_subdiag hM (j.1 / q) (j.1 % q) (by omega)
  convert hsub using 2; ext; exact hdiv.symm

/-- Over an integral domain, every diagonal entry of the leading `L × L` block of `finRightKrylov`
is nonzero. -/
theorem finRightKrylovBlock_diag_ne_zero [CommRing R] [IsDomain R] {r q L : ℕ}
    {M : Matrix (Fin L) (Fin L) R} (hM : IsFiniteBandMatrix r q L M) (j : Fin L) :
    finRightKrylov q hM.q_pos hM.q_le M j j.1 ≠ 0 := by
  rw [finRightKrylov_def]; have hdiv := mod_add_div_mul j.1 q
  have hne := finPow_apply_subdiag_ne_zero hM (j.1 / q) (j.1 % q) (by omega)
  convert hne using 2; ext; exact hdiv.symm

private lemma finRightKrylovBlock_diag_add_q [CommRing R] {r q L : ℕ}
    {M : Matrix (Fin L) (Fin L) R} (hM : IsFiniteBandMatrix r q L M) {i : ℕ} (hi : i + q < L) :
    finRightKrylov q hM.q_pos hM.q_le M ⟨i + q, hi⟩ (i + q) =
      M ⟨i + q, hi⟩ ⟨i, by omega⟩ * finRightKrylov q hM.q_pos hM.q_le M ⟨i, by omega⟩ i := by
  let extM : ℕ → ℕ → R := fun a b ↦
    if ha : a < L then if hb : b < L then M ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0
  have hdiag : ∀ (n : ℕ) (hn : n < L),
      finRightKrylov q hM.q_pos hM.q_le M ⟨n, hn⟩ n =
        ∏ t ∈ Finset.range (n / q), extM (n % q + (t + 1) * q) (n % q + t * q) := fun n hn ↦ by
    rw [finRightKrylovBlock_diag hM ⟨n, hn⟩]; refine Finset.prod_congr rfl fun t _ ↦ ?_
    by_cases ht : n % q + (t + 1) * q < L
    · have ht' : n % q + t * q < L := by rw [Nat.succ_mul] at ht; omega
      simp [extM, ht, ht']
    · simp [extM, ht]
  rw [hdiag (i + q) hi, hdiag i (by omega), Nat.add_div_right i hM.q_pos, Nat.add_mod_right,
    Finset.prod_range_succ, mul_comm]; have hdiv := mod_add_div_mul i q
  rw [show i % q + (i / q + 1) * q = i + q by rw [add_mul, one_mul, ← add_assoc, hdiv], hdiv]
  simp [extM, hi, show i < L by omega]

/-- For `k < L`, the `k`-th leading Hankel determinant of `finMoment M` equals the product of the
first `k + 1` diagonal entries of `finRightKrylov`. -/
theorem hankelDet_finMoment_eq_prod [CommRing R] {r q L : ℕ} {M : Matrix (Fin L) (Fin L) R}
    (hM : IsFiniteBandMatrix r q L M) {k : ℕ} (hk : k < L) :
    hankelDet r q (finMoment M) k =
      ∏ j : Fin (k + 1), finRightKrylov q hM.q_pos hM.q_le M ⟨j.1, by omega⟩ j.1 := by
  let A_k : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    Matrix.of fun i s ↦ finLeftKrylov r hM.r_pos hM.r_le M i.1 ⟨s.1, by omega⟩
  let B_k : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    Matrix.of fun s j ↦ finRightKrylov q hM.q_pos hM.q_le M ⟨s.1, by omega⟩ j.1
  have hAk : A_k.IsLowerTriangular := fun i s his ↦
    isLowerTriangular_finLeftKrylovBlock hM (show (⟨i.1, by omega⟩ : Fin L) < ⟨s.1, by omega⟩
      from his)
  have hBk : B_k.IsUpperTriangular := fun s j hjs ↦
    isUpperTriangular_finRightKrylovBlock hM (show (⟨j.1, by omega⟩ : Fin L) < ⟨s.1, by omega⟩
      from hjs)
  have hsub : hankelSubmatrix r q (finMoment M) k = A_k * B_k := by
    ext i j
    rw [hankelSubmatrix_apply, hankelEntry_finMoment_eq_sum hM.r_pos hM.q_pos hM.r_le hM.q_le M,
      Matrix.mul_apply]
    let emb : Fin (k + 1) ↪ Fin L := ⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩
    have hsum : ∑ s : Fin (k + 1), A_k i s * B_k s j =
        ∑ s ∈ Finset.univ.map emb,
          finLeftKrylov r hM.r_pos hM.r_le M i.1 s * finRightKrylov q hM.q_pos hM.q_le M s j.1 := by
      rw [Finset.sum_map]; rfl
    rw [hsum]; symm; refine Finset.sum_subset (Finset.subset_univ _) fun s _ hnot ↦ ?_
    have hge : k + 1 ≤ s.1 := by
      by_contra hlt
      exact hnot (Finset.mem_map.mpr ⟨⟨s.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have h0 : finLeftKrylov r hM.r_pos hM.r_le M i.1 s = 0 :=
      isLowerTriangular_finLeftKrylovBlock hM (show (⟨i.1, by omega⟩ : Fin L) < s by
        change i.1 < s.1; omega)
    rw [h0, zero_mul]
  rw [hankelDet_def, hsub, Matrix.det_mul, Matrix.det_of_isLowerTriangular A_k hAk,
    Matrix.det_of_isUpperTriangular hBk,
    Finset.prod_eq_one fun i _ ↦ finLeftKrylovBlock_diag hM ⟨i.1, by omega⟩, one_mul]; rfl

/-- Over an integral domain, every leading Hankel determinant `hankelDet r q (finMoment M) k`
with `k < L` is nonzero. -/
theorem hankelDet_finMoment_ne_zero [CommRing R] [IsDomain R] {r q L : ℕ}
    {M : Matrix (Fin L) (Fin L) R} (hM : IsFiniteBandMatrix r q L M) {k : ℕ} (hk : k < L) :
    hankelDet r q (finMoment M) k ≠ 0 := by
  rw [hankelDet_finMoment_eq_prod hM hk, Finset.prod_ne_zero_iff]
  exact fun j _ ↦ finRightKrylovBlock_diag_ne_zero hM ⟨j.1, by omega⟩

/-- For `k < q`, `hankelDet r q (finMoment M) k = 1`. -/
theorem hankelDet_finMoment_lt_q [CommRing R] {r q L : ℕ} {M : Matrix (Fin L) (Fin L) R}
    (hM : IsFiniteBandMatrix r q L M) {k : ℕ} (hkq : k < q) :
    hankelDet r q (finMoment M) k = 1 :=
  hankelDet_eq_one_of_lt hM.r_pos (isNormalizedMoments_finMoment hM) hkq

/-- Exact product formula for `hankelDet r q (finMoment M) (i + q)` when `i + q < L`. -/
theorem hankelDet_finMoment_add_q_eq_prod [CommRing R] {r q L : ℕ} {M : Matrix (Fin L) (Fin L) R}
    (hM : IsFiniteBandMatrix r q L M) {i : ℕ} (hi : i + q < L) :
    hankelDet r q (finMoment M) (i + q) =
      ∏ s ∈ Finset.range (i + 1),
        (if hs : s + q < L then M ⟨s + q, hs⟩ ⟨s, by omega⟩ else 0) ^ (1 + (i - s) / q) := by
  let extM : ℕ → ℕ → R := fun a b ↦
    if ha : a < L then if hb : b < L then M ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0
  have hq : 0 < q := hM.q_pos
  have hprod : hankelDet r q (finMoment M) (i + q) =
      ∏ j ∈ Finset.range (i + q + 1),
        ∏ t ∈ Finset.range (j / q), extM (j % q + (t + 1) * q) (j % q + t * q) := by
    rw [hankelDet_finMoment_eq_prod hM hi]
    have h1 : ∏ j : Fin (i + q + 1), finRightKrylov q hM.q_pos hM.q_le M ⟨j.1, by omega⟩ j.1 =
        ∏ j ∈ Finset.range (i + q + 1),
          if hj : j < L then finRightKrylov q hM.q_pos hM.q_le M ⟨j, hj⟩ j else 0 :=
      (Finset.prod_congr rfl fun j _ ↦ by simp [show j.1 < L by omega]).trans
        (Fin.prod_univ_eq_prod_range
          (fun j ↦ if hj : j < L then finRightKrylov q hM.q_pos hM.q_le M ⟨j, hj⟩ j else 0) _)
    rw [h1]; refine Finset.prod_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    have hjL : j < L := by omega
    simp only [hjL, ↓reduceDIte, finRightKrylovBlock_diag hM ⟨j, hjL⟩]
    refine Finset.prod_congr rfl fun t ht ↦ ?_; rw [Finset.mem_range] at ht
    have hdiv : j % q + (j / q) * q = j := by rw [add_comm, Nat.mul_comm, Nat.div_add_mod]
    have htq : (t + 1) * q ≤ (j / q) * q := Nat.mul_le_mul_right q (Nat.succ_le_of_lt ht)
    have ha : j % q + (t + 1) * q < L := by omega
    have hb : j % q + t * q < L := by rw [Nat.succ_mul] at ha; omega
    simp [extM, ha, hb]
  rw [hprod, Finset.prod_sigma']
  have hrhs : ∏ s ∈ Finset.range (i + 1),
      (if hs : s + q < L then M ⟨s + q, hs⟩ ⟨s, by omega⟩ else 0) ^ (1 + (i - s) / q) =
      ∏ p ∈ (Finset.range (i + 1)).sigma (fun s ↦ Finset.range (1 + (i - s) / q)),
        extM (p.1 + q) p.1 := by
    rw [← Finset.prod_sigma' (Finset.range (i + 1)) (fun s ↦ Finset.range (1 + (i - s) / q))
      (fun s _ ↦ extM (s + q) s)]
    refine Finset.prod_congr rfl fun s hs ↦ ?_; rw [Finset.mem_range] at hs
    have hsL : s + q < L := by omega
    have hsL' : s < L := by omega
    rw [Finset.prod_const, Finset.card_range]; simp [extM, hsL, hsL']
  rw [hrhs]
  refine Finset.prod_nbij' (fun p ↦ ⟨p.1 % q + p.2 * q, p.1 / q - p.2 - 1⟩)
    (fun p' ↦ ⟨p'.1 + (p'.2 + 1) * q, p'.1 / q⟩)
    (fun p hp ↦ ?_) (fun p' hp' ↦ ?_) (fun p hp ↦ ?_) (fun p' _ ↦ ?_) fun p _ ↦ ?_
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    have hdiv : p.1 % q + (p.1 / q) * q = p.1 := by rw [add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hle : p.1 % q + p.2 * q + q ≤ p.1 := by
      have := Nat.add_le_add_left (Nat.mul_le_mul_right q hp.2) (p.1 % q); linarith
    have hm : (p.1 / q - p.2 - 1) * q ≤ i - (p.1 % q + p.2 * q) := by
      have : (p.1 / q - p.2 - 1) * q + p.2 * q + q = (p.1 / q) * q := by
        rw [show (p.1 / q - p.2 - 1) * q + p.2 * q + q = (p.1 / q - p.2 - 1 + p.2 + 1) * q by ring]
        congr 1; omega
      omega
    rw [add_comm 1]; exact ⟨by omega, Nat.lt_add_one_iff.mpr ((Nat.le_div_iff_mul_le hq).mpr hm)⟩
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp' ⊢
    have hm := (Nat.le_div_iff_mul_le hq).mp
      (Nat.lt_add_one_iff.mp (by rw [add_comm 1] at hp'; exact hp'.2))
    have hmul : p'.1 + (p'.2 + 1) * q = p'.1 + p'.2 * q + q := by ring
    have hdiv := Nat.add_mul_div_right p'.1 (p'.2 + 1) hq; exact ⟨by omega, by omega⟩
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hdiv : (p.1 % q + p.2 * q) / q = p.2 := by
      rw [Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt (Nat.mod_lt _ hq), zero_add]
    have hmod : p.1 % q + (p.1 / q) * q = p.1 := by rw [add_comm, Nat.mul_comm, Nat.div_add_mod]
    exact Sigma.ext (by
      rw [show p.1 % q + p.2 * q + (p.1 / q - p.2 - 1 + 1) * q =
        p.1 % q + (p.2 + (p.1 / q - p.2 - 1 + 1)) * q by ring,
        show p.2 + (p.1 / q - p.2 - 1 + 1) = p.1 / q by have := hp.2; omega, hmod])
      (heq_of_eq hdiv)
  · have hmod := Nat.add_mul_mod_self_right p'.1 (p'.2 + 1) q
    have hdiv := Nat.add_mul_div_right p'.1 (p'.2 + 1) hq
    exact Sigma.ext (by rw [hmod, add_comm, Nat.mul_comm, Nat.div_add_mod])
      (heq_of_eq (by dsimp only; rw [hdiv]; omega))
  · rw [show p.1 % q + p.2 * q + q = p.1 % q + (p.2 + 1) * q by ring]

/-- Subdiagonal reconstruction identity for finite `(r, q)`-band matrices over a field `K`:
for `i + q < L`, `M ⟨i + q, hi⟩ ⟨i, _⟩ = Δ_{i+q} * Δ_{i-1} / (Δ_{i+q-1} * Δ_i)`. -/
theorem finSubdiag_eq_hankelDet_div {K : Type*} [Field K] {r q L : ℕ}
    {M : Matrix (Fin L) (Fin L) K} (hM : IsFiniteBandMatrix r q L M) {i : ℕ} (hi : i + q < L) :
    M ⟨i + q, hi⟩ ⟨i, by omega⟩ =
      hankelDet r q (finMoment M) (i + q) * hankelDetExt r q (finMoment M) i /
        (hankelDetExt r q (finMoment M) (i + q) * hankelDet r q (finMoment M) i) := by
  have hq : 0 < q := hM.q_pos
  have hstep : ∀ n (hn : n < L),
      hankelDet r q (finMoment M) n =
        finRightKrylov q hM.q_pos hM.q_le M ⟨n, hn⟩ n * hankelDetExt r q (finMoment M) n := by
    intro n hn; cases n with
    | zero => rw [hankelDet_finMoment_eq_prod hM hn, hankelDetExt_zero, mul_one]; simp
    | succ m =>
      rw [hankelDet_finMoment_eq_prod hM hn, hankelDetExt_succ,
        hankelDet_finMoment_eq_prod hM (by omega), Fin.prod_univ_castSucc, mul_comm]; rfl
  have hExtAdd : hankelDetExt r q (finMoment M) (i + q) ≠ 0 := by
    rw [show i + q = (i + q - 1) + 1 by omega, hankelDetExt_succ]
    exact hankelDet_finMoment_ne_zero hM (by omega)
  refine (eq_div_iff (mul_ne_zero hExtAdd (hankelDet_finMoment_ne_zero hM (by omega)))).mpr ?_
  rw [hstep (i + q) hi, finRightKrylovBlock_diag_add_q hM hi, hstep i (by omega)]; ring

/-- Every finite submatrix of `hankelMatrix r q (finMoment M)` has rank at most `L`. -/
theorem rank_submatrix_hankelMatrix_finMoment_le {K : Type*} [Field K] {r q L a b : ℕ}
    {M : Matrix (Fin L) (Fin L) K} (hM : IsFiniteBandMatrix r q L M) (rows : Fin a → ℕ)
    (cols : Fin b → ℕ) :
    ((hankelMatrix r q (finMoment M)).submatrix rows cols).rank ≤ L := by
  let P : Matrix (Fin a) (Fin L) K :=
    Matrix.of fun i s ↦ finLeftKrylov r hM.r_pos hM.r_le M (rows i) s
  let Q : Matrix (Fin L) (Fin b) K :=
    Matrix.of fun s j ↦ finRightKrylov q hM.q_pos hM.q_le M s (cols j)
  have hfac : (hankelMatrix r q (finMoment M)).submatrix rows cols = P * Q := by
    ext i j
    simp only [Matrix.submatrix_apply, hankelMatrix_apply, Matrix.mul_apply, P, Q, Matrix.of_apply]
    exact hankelEntry_finMoment_eq_sum hM.r_pos hM.q_pos hM.r_le hM.q_le M (rows i) (cols j)
  rw [hfac]; exact (Matrix.rank_mul_le_left P Q).trans P.rank_le_width

/-- Every `(L + 1) × (L + 1)` submatrix of `hankelMatrix r q (finMoment M)` has determinant `0`. -/
theorem det_submatrix_hankelMatrix_finMoment_eq_zero {K : Type*} [Field K] {r q L : ℕ}
    {M : Matrix (Fin L) (Fin L) K} (hM : IsFiniteBandMatrix r q L M) (rows cols : Fin (L + 1) → ℕ) :
    ((hankelMatrix r q (finMoment M)).submatrix rows cols).det = 0 := by
  by_contra hne
  have hrk := Matrix.rank_of_det_ne_zero hne; rw [Fintype.card_fin] at hrk
  have hle := rank_submatrix_hankelMatrix_finMoment_le hM rows cols; omega

/-- The leading `L × L` Hankel submatrix `hankelSubmatrix r q (finMoment M) (L - 1)` has rank `L`.
-/
theorem rank_hankelSubmatrix_finMoment {K : Type*} [Field K] {r q L : ℕ}
    {M : Matrix (Fin L) (Fin L) K} (hM : IsFiniteBandMatrix r q L M) :
    (hankelSubmatrix r q (finMoment M) (L - 1)).rank = L := by
  have hL : 1 ≤ L := le_trans hM.1 hM.r_le
  have hdet : (hankelSubmatrix r q (finMoment M) (L - 1)).det ≠ 0 := by
    rw [← hankelDet_def]; exact hankelDet_finMoment_ne_zero hM (by omega)
  have hrk := Matrix.rank_of_det_ne_zero hdet; rw [Fintype.card_fin] at hrk; omega

/-- For any `N ≥ L`, the leading `N × N` submatrix of `hankelMatrix r q (finMoment M)` has rank
exactly `L`. -/
theorem rank_leadingSubmatrix_hankelMatrix_finMoment {K : Type*} [Field K] {r q L N : ℕ}
    {M : Matrix (Fin L) (Fin L) K} (hM : IsFiniteBandMatrix r q L M) (hLN : L ≤ N) :
    ((hankelMatrix r q (finMoment M)).submatrix (fun i : Fin N ↦ i.1)
      (fun j : Fin N ↦ j.1)).rank = L := by
  have hL : 1 ≤ L := le_trans hM.1 hM.r_le
  refine le_antisymm (rank_submatrix_hankelMatrix_finMoment_le hM _ _) ?_
  let A : Matrix (Fin N) (Fin N) K :=
    (hankelMatrix r q (finMoment M)).submatrix (fun i : Fin N ↦ i.1) (fun j : Fin N ↦ j.1)
  let f : Fin (L - 1 + 1) → Fin N := fun i ↦ ⟨i.1, by omega⟩
  have hsub : A.submatrix f f = hankelSubmatrix r q (finMoment M) (L - 1) := by ext i j; simp [A, f]
  have hle := Matrix.rank_submatrix_le A f f
  rwa [hsub, rank_hankelSubmatrix_finMoment hM] at hle

end FiniteKrylovAndRank

/-! ### Finite-Rank Coefficients and Cayley--Hamilton Identification -/

section FiniteRankAndCayleyHamilton
variable {K : Type*} [Field K]

/-- Column-span finite-rank predicate of order `L` for the generalized `(r, q)`-Hankel matrix of
`S`: every column `j` is a linear combination of the first `L` columns `0, ..., L - 1`. -/
def HasFiniteHankelRank (r q L : ℕ) (S : ℕ → ℕ → ℕ → K) : Prop :=
  ∀ j : ℕ, ∃ c : Fin L → K, ∀ i : ℕ,
    hankelEntry r q S i j = ∑ s : Fin L, c s * hankelEntry r q S i s.1

theorem hasFiniteHankelRank_def (r q L : ℕ) (S : ℕ → ℕ → ℕ → K) :
    HasFiniteHankelRank r q L S = (∀ j : ℕ, ∃ c : Fin L → K, ∀ i : ℕ,
      hankelEntry r q S i j = ∑ s : Fin L, c s * hankelEntry r q S i s.1) := by rfl

@[simp, grind =]
theorem hasFiniteHankelRank_iff {r q L : ℕ} {S : ℕ → ℕ → ℕ → K} :
    HasFiniteHankelRank r q L S ↔ ∀ j : ℕ, ∃ c : Fin L → K, ∀ i : ℕ,
      hankelEntry r q S i j = ∑ s : Fin L, c s * hankelEntry r q S i s.1 := Iff.rfl

private def leadingHankelBlock (r q L : ℕ) (S : ℕ → ℕ → ℕ → K) : Matrix (Fin L) (Fin L) K :=
  Matrix.of fun i j ↦ hankelEntry r q S i.1 j.1

private lemma isUnit_det_leadingHankelBlock {r q L : ℕ} {S : ℕ → ℕ → ℕ → K}
    (hL : 1 ≤ L) (hdet : hankelDet r q S (L - 1) ≠ 0) :
    IsUnit (leadingHankelBlock r q L S).det := by
  let e : Fin L ≃ Fin (L - 1 + 1) := finCongr (by omega)
  have heq : (leadingHankelBlock r q L S).submatrix e.symm e.symm =
      hankelSubmatrix r q S (L - 1) := by ext i j; simp [leadingHankelBlock, e]
  refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
  rw [hankelDet_def, ← heq, Matrix.det_submatrix_equiv_self] at hdet; exact hdet h0

private lemma inv_mulVec_of_eq {L : ℕ} {H : Matrix (Fin L) (Fin L) K} (hU : IsUnit H.det)
    {y c : Fin L → K} (hc : ∀ s, y s = ∑ u, c u * H s u) (t : Fin L) :
    ∑ s, H⁻¹ t s * y s = c t := by
  have hc' : ∀ s, y s = ∑ u, H s u * c u := fun s ↦ by
    rw [hc s]; exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
  simp_rw [hc', Finset.mul_sum]; rw [Finset.sum_comm]
  have h1 : ∀ u, ∑ s, H⁻¹ t s * (H s u * c u) = (1 : Matrix (Fin L) (Fin L) K) t u * c u :=
    fun u ↦ by
      rw [← Matrix.nonsing_inv_mul H hU, Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ ↦ (mul_assoc _ _ _).symm
  simp_rw [h1, Matrix.one_apply, ite_mul, one_mul, zero_mul]; simp

private lemma vecMul_inv_of_eq {L : ℕ} {H : Matrix (Fin L) (Fin L) K} (hU : IsUnit H.det)
    {y d : Fin L → K} (hd : ∀ s, y s = ∑ u, d u * H u s) (t : Fin L) :
    ∑ s, y s * H⁻¹ s t = d t := by
  simp_rw [hd, Finset.sum_mul]; rw [Finset.sum_comm]
  have h1 : ∀ u, ∑ s, d u * H u s * H⁻¹ s t = d u * (1 : Matrix (Fin L) (Fin L) K) u t :=
    fun u ↦ by
      rw [← Matrix.mul_nonsing_inv H hU, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ mul_assoc _ _ _
  simp_rw [h1, Matrix.one_apply, mul_ite, mul_one, mul_zero]; simp

/-- Under `1 ≤ L` and `hankelDet r q S (L - 1) ≠ 0`, `HasFiniteHankelRank r q L S` is equivalent
to the row-span condition: every row `i` is a linear combination of the first `L` rows. -/
theorem hasFiniteHankelRank_iff_rowSpan {r q L : ℕ} {S : ℕ → ℕ → ℕ → K}
    (hL : 1 ≤ L) (hdet : hankelDet r q S (L - 1) ≠ 0) :
    HasFiniteHankelRank r q L S ↔
      ∀ i : ℕ, ∃ d : Fin L → K, ∀ j : ℕ,
        hankelEntry r q S i j = ∑ s : Fin L, d s * hankelEntry r q S s.1 j := by
  let H0 := leadingHankelBlock r q L S
  have hU : IsUnit H0.det := isUnit_det_leadingHankelBlock hL hdet
  constructor
  · intro hcol i
    refine ⟨fun s ↦ ∑ t : Fin L, hankelEntry r q S i t.1 * H0⁻¹ t s, fun j ↦ ?_⟩
    obtain ⟨c, hc⟩ := hcol j; rw [hc i]
    have hmul := inv_mulVec_of_eq hU (y := fun s : Fin L ↦ hankelEntry r q S s.1 j)
      (fun s ↦ hc s.1)
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_comm (c t), ← hmul t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ (mul_assoc _ _ _).symm
  · intro hrow j
    refine ⟨fun s ↦ ∑ t : Fin L, H0⁻¹ s t * hankelEntry r q S t.1 j, fun i ↦ ?_⟩
    obtain ⟨d, hd⟩ := hrow i; rw [hd j]
    have hmul := vecMul_inv_of_eq hU (y := fun s : Fin L ↦ hankelEntry r q S i s.1)
      (fun s ↦ hd s.1)
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← hmul t, Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Under `1 ≤ L` and `hankelDet r q S (L - 1) ≠ 0`, `HasFiniteHankelRank r q L S` is equivalent
to every finite submatrix of `hankelMatrix r q S` having `Matrix.rank ≤ L`. -/
theorem hasFiniteHankelRank_iff_rank_le {r q L : ℕ} {S : ℕ → ℕ → ℕ → K}
    (hL : 1 ≤ L) (hdet : hankelDet r q S (L - 1) ≠ 0) :
    HasFiniteHankelRank r q L S ↔
      ∀ (a b : ℕ) (rows : Fin a → ℕ) (cols : Fin b → ℕ),
        ((hankelMatrix r q S).submatrix rows cols).rank ≤ L := by
  let H0 := leadingHankelBlock r q L S
  have hU : IsUnit H0.det := isUnit_det_leadingHankelBlock hL hdet
  constructor
  · intro hcol a b rows cols; choose c hc using hcol
    let P : Matrix (Fin a) (Fin L) K := Matrix.of fun i s ↦ hankelEntry r q S (rows i) s.1
    let Q : Matrix (Fin L) (Fin b) K := Matrix.of fun s j ↦ c (cols j) s
    have hfac : (hankelMatrix r q S).submatrix rows cols = P * Q := by
      ext i j; simp only [Matrix.submatrix_apply, hankelMatrix_apply, Matrix.mul_apply, P, Q,
        Matrix.of_apply]
      rw [hc (cols j) (rows i)]; exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    rw [hfac]; exact (Matrix.rank_mul_le_left P Q).trans P.rank_le_width
  · intro hrk j
    let c : Fin L → K := fun s ↦ ∑ t : Fin L, H0⁻¹ s t * hankelEntry r q S t.1 j
    refine ⟨c, fun i ↦ ?_⟩
    let rows : Fin (L + 1) → ℕ := Fin.lastCases i (fun s : Fin L ↦ s.1)
    let cols : Fin (L + 1) → ℕ := Fin.lastCases j (fun s : Fin L ↦ s.1)
    let Msub := (hankelMatrix r q S).submatrix rows cols
    have hdet0 : Msub.det = 0 := by
      by_contra hne
      have hcard := Matrix.rank_of_det_ne_zero hne; rw [Fintype.card_fin] at hcard
      have hle : Msub.rank ≤ L := hrk (L + 1) (L + 1) rows cols; omega
    let u : Matrix (Fin L) (Fin 1) K := Matrix.of fun s _ ↦ hankelEntry r q S s.1 j
    let v : Matrix (Fin 1) (Fin L) K := Matrix.of fun _ s ↦ hankelEntry r q S i s.1
    let d : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ hankelEntry r q S i j
    have hcast : ∀ s : Fin L, Fin.castAdd 1 s = s.castSucc := fun _ ↦ rfl
    have hlast : Fin.natAdd L (0 : Fin 1) = Fin.last L := Fin.ext (by simp)
    have hblk : Msub.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks H0 u v d := by
      ext x y; cases x with
      | inl x => cases y with
        | inl y => simp [Msub, rows, cols, H0, leadingHankelBlock, finSumFinEquiv, hcast]
        | inr y => fin_cases y; simp [Msub, rows, cols, u, finSumFinEquiv, hcast, hlast]
      | inr x => fin_cases x; cases y with
        | inl y => simp [Msub, rows, cols, v, finSumFinEquiv, hcast, hlast]
        | inr y => fin_cases y; simp [Msub, rows, cols, d, finSumFinEquiv, hlast]
    have hdet_blk : (Matrix.fromBlocks H0 u v d).det = 0 := by
      rw [← hblk, Matrix.det_submatrix_equiv_self]; exact hdet0
    let _ : Invertible H0 := (H0.isUnit_iff_isUnit_det.mpr hU).invertible
    rw [Matrix.det_fromBlocks₁₁ H0 u v d, mul_eq_zero] at hdet_blk
    have hschur : (d - v * ⅟H0 * u).det = 0 := hdet_blk.resolve_left hU.ne_zero
    rw [Matrix.det_fin_one, Matrix.invOf_eq_nonsing_inv] at hschur
    have hval : (v * H0⁻¹ * u) 0 0 = ∑ s : Fin L, c s * hankelEntry r q S i s.1 := by
      have h1 : (v * H0⁻¹ * u) 0 0 =
          ∑ t : Fin L, ∑ s : Fin L,
            hankelEntry r q S i s.1 * H0⁻¹ s t * hankelEntry r q S t.1 j := by
        simpa [Matrix.mul_apply, v, u] using
          Finset.sum_congr rfl fun t _ ↦ Finset.sum_mul _ _ (hankelEntry r q S t.1 j)
      rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    have hd0 : d 0 0 - (v * H0⁻¹ * u) 0 0 = 0 := hschur
    rw [sub_eq_zero, hval] at hd0; exact hd0

/-- Every finite `(r, q)`-band matrix has `HasFiniteHankelRank r q L (finMoment M)`. -/
theorem hasFiniteHankelRank_finMoment {r q L : ℕ} {M : Matrix (Fin L) (Fin L) K}
    (hM : IsFiniteBandMatrix r q L M) : HasFiniteHankelRank r q L (finMoment M) := by
  have hL : 1 ≤ L := le_trans hM.1 hM.r_le
  exact (hasFiniteHankelRank_iff_rank_le hL (hankelDet_finMoment_ne_zero hM (by omega))).mpr
    fun _ _ rows cols ↦ rank_submatrix_hankelMatrix_finMoment_le hM rows cols

private lemma sub_one_sub_rev {L : ℕ} (s : Fin L) : L - 1 - (Fin.revPerm s).1 = s.1 := by
  change L - 1 - s.rev.1 = s.1; rw [Fin.val_rev]; omega

/-- Unique boundary-row finite-rank coefficients (FRC) for any row `i₀`. -/
theorem existsUnique_rowFRC {r q L : ℕ} {S : ℕ → ℕ → ℕ → K} (hL : 1 ≤ L)
    (hdet : hankelDet r q S (L - 1) ≠ 0) (hrk : HasFiniteHankelRank r q L S) (i₀ : ℕ) :
    ∃! D : Fin L → K, ∀ j : ℕ,
      hankelEntry r q S i₀ j = ∑ v : Fin L, D v * hankelEntry r q S (L - 1 - v.1) j := by
  obtain ⟨d, hd⟩ := (hasFiniteHankelRank_iff_rowSpan hL hdet).mp hrk i₀
  let D₀ : Fin L → K := fun v ↦ d v.rev
  refine ⟨D₀, fun j ↦ ?_, fun D hD ↦ funext fun v ↦ ?_⟩
  · rw [hd j]; refine Fintype.sum_equiv Fin.revPerm _ _ fun s ↦ ?_
    rw [sub_one_sub_rev s]; simp [D₀]
  · let H0 := leadingHankelBlock r q L S
    have hdiff : ∀ j : Fin L, ∑ s : Fin L, (D s.rev - D₀ s.rev) * H0 s j = 0 := fun j ↦ by
      have hD' : ∑ v : Fin L, D v * hankelEntry r q S (L - 1 - v.1) j.1 =
          ∑ s : Fin L, D s.rev * H0 s j :=
        (Fintype.sum_equiv Fin.revPerm _ _ fun s ↦ by rw [sub_one_sub_rev s]; rfl).symm
      have hD0' : ∑ s : Fin L, D₀ s.rev * H0 s j = ∑ s : Fin L, d s * hankelEntry r q S s.1 j.1 :=
        Finset.sum_congr rfl fun s _ ↦ by simp [D₀, H0, leadingHankelBlock]
      simp_rw [sub_mul, Finset.sum_sub_distrib, hD0', ← hD', ← hD j.1, ← hd j.1, sub_self]
    have hv : D v.rev.rev - D₀ v.rev.rev = 0 := by
      have h0 := vecMul_inv_of_eq (isUnit_det_leadingHankelBlock hL hdet)
        (y := fun _ : Fin L ↦ (0 : K)) (fun j ↦ (hdiff j).symm) v.rev
      simpa using h0.symm
    rw [Fin.rev_rev] at hv; exact sub_eq_zero.mp hv

omit [Field K] in
private lemma hankelEntry_add_mul_shift {r q : ℕ} (hr : 0 < r) (hq : 0 < q)
    (S : ℕ → ℕ → ℕ → K) (a b t : ℕ) :
    hankelEntry r q S (a + t * r) b = hankelEntry r q S a (b + t * q) := by
  rw [hankelEntry_def, hankelEntry_def, Nat.add_mul_div_right _ _ hr,
    Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hq, Nat.add_mul_mod_self_right]
  congr 1; omega

/-- Propagation of row FRC by `r`-shifts. -/
theorem hankelEntry_row_shift_of_rowFRC {r q L : ℕ} (hr : 0 < r) (hq : 0 < q)
    {S : ℕ → ℕ → ℕ → K} {i₀ : ℕ} {D : Fin L → K}
    (hD : ∀ j : ℕ, hankelEntry r q S i₀ j = ∑ v : Fin L, D v * hankelEntry r q S (L - 1 - v.1) j)
    (t j : ℕ) :
    hankelEntry r q S (i₀ + t * r) j =
      ∑ v : Fin L, D v * hankelEntry r q S (L - 1 - v.1 + t * r) j := by
  rw [hankelEntry_add_mul_shift hr hq S i₀ j t, hD (j + t * q)]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [hankelEntry_add_mul_shift hr hq]

/-- Unique boundary-column finite-rank coefficients (FRC) for any column `j₀`. -/
theorem existsUnique_colFRC {r q L : ℕ} {S : ℕ → ℕ → ℕ → K} (hL : 1 ≤ L)
    (hdet : hankelDet r q S (L - 1) ≠ 0) (hrk : HasFiniteHankelRank r q L S) (j₀ : ℕ) :
    ∃! C : Fin L → K, ∀ i : ℕ,
      hankelEntry r q S i j₀ = ∑ v : Fin L, C v * hankelEntry r q S i (L - 1 - v.1) := by
  obtain ⟨c, hc⟩ := hrk j₀; let C₀ : Fin L → K := fun v ↦ c v.rev
  refine ⟨C₀, fun i ↦ ?_, fun C hC ↦ funext fun v ↦ ?_⟩
  · rw [hc i]; exact Fintype.sum_equiv Fin.revPerm _ _ fun s ↦ by rw [sub_one_sub_rev s]; simp [C₀]
  · let H0 := leadingHankelBlock r q L S
    have hdiff : ∀ i : Fin L, ∑ s : Fin L, (C s.rev - C₀ s.rev) * H0 i s = 0 := fun i ↦ by
      have hC' : ∑ v : Fin L, C v * hankelEntry r q S i.1 (L - 1 - v.1) =
          ∑ s : Fin L, C s.rev * H0 i s :=
        (Fintype.sum_equiv Fin.revPerm _ _ fun s ↦ by rw [sub_one_sub_rev s]; rfl).symm
      have hC0' : ∑ s : Fin L, C₀ s.rev * H0 i s = ∑ s : Fin L, c s * hankelEntry r q S i.1 s.1 :=
        Finset.sum_congr rfl fun s _ ↦ by simp [C₀, H0, leadingHankelBlock]
      simp_rw [sub_mul, Finset.sum_sub_distrib, hC0', ← hC', ← hC i.1, ← hc i.1, sub_self]
    have hv := inv_mulVec_of_eq (isUnit_det_leadingHankelBlock hL hdet)
      (y := fun _ : Fin L ↦ (0 : K)) (fun i ↦ (hdiff i).symm) v.rev
    simp only [Fin.rev_rev, mul_zero, Finset.sum_const_zero] at hv
    exact sub_eq_zero.mp hv.symm

/-- Propagation of column FRC by `q`-shifts. -/
theorem hankelEntry_col_shift_of_colFRC {r q L : ℕ} (hr : 0 < r) (hq : 0 < q)
    {S : ℕ → ℕ → ℕ → K} {j₀ : ℕ} {C : Fin L → K}
    (hC : ∀ i : ℕ, hankelEntry r q S i j₀ = ∑ v : Fin L, C v * hankelEntry r q S i (L - 1 - v.1))
    (t i : ℕ) :
    hankelEntry r q S i (j₀ + t * q) =
      ∑ v : Fin L, C v * hankelEntry r q S i (L - 1 - v.1 + t * q) := by
  rw [← hankelEntry_add_mul_shift hr hq S i j₀ t, hC (i + t * r)]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [← hankelEntry_add_mul_shift hr hq]

/-- Cayley--Hamilton moment recurrence for any square matrix `M : Matrix (Fin L) (Fin L) K`. -/
theorem finMoment_eq_sum_charpoly {L : ℕ} (M : Matrix (Fin L) (Fin L) K) {k : ℕ} (hk : L ≤ k)
    (m n : ℕ) :
    finMoment M k m n =
      ∑ v : Fin L, -(M.charpoly.coeff (L - 1 - v.1)) * finMoment M (k - v.1 - 1) m n := by
  have hch : M ^ L + ∑ v : Fin L, M.charpoly.coeff (L - 1 - v.1) • M ^ (L - 1 - v.1) = 0 := by
    have h0 := Matrix.aeval_self_charpoly M
    rw [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      Finset.sum_range_succ, add_comm] at h0
    have hlead : M.charpoly.coeff L = 1 := by
      have hmon := M.charpoly_monic
      rwa [Polynomial.Monic, Polynomial.leadingCoeff, Matrix.charpoly_natDegree_eq_dim,
        Fintype.card_fin] at hmon
    rw [hlead, one_smul] at h0
    have hsum : ∑ i ∈ Finset.range L, M.charpoly.coeff i • M ^ i =
        ∑ v : Fin L, M.charpoly.coeff (L - 1 - v.1) • M ^ (L - 1 - v.1) :=
      (Fin.sum_univ_eq_sum_range _ L).symm.trans
        (Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by rw [sub_one_sub_rev i])
    rwa [← hsum]
  have hpow : M ^ k =
      ∑ v : Fin L, -(M.charpoly.coeff (L - 1 - v.1)) • M ^ (k - v.1 - 1) := by
    have hML : M ^ L = ∑ v : Fin L, -(M.charpoly.coeff (L - 1 - v.1)) • M ^ (L - 1 - v.1) := by
      rw [eq_neg_of_add_eq_zero_left hch, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ (neg_smul _ _).symm
    rw [show M ^ k = M ^ (k - L) * M ^ L by rw [← pow_add, Nat.sub_add_cancel hk], hML,
      Matrix.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Matrix.mul_smul, ← pow_add, show k - L + (L - 1 - v.1) = k - v.1 - 1 by omega]
  by_cases hm : m < L
  · by_cases hn : n < L
    · simp only [finMoment_of_lt M _ hm hn]
      rw [congrFun (congrFun hpow ⟨m, hm⟩) ⟨n, hn⟩, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun v _ ↦ by simp
    · simp [finMoment_def, hm, hn]
  · simp [finMoment_def, hm]

private lemma add_sub_sub_one {a L v : ℕ} (hv : v < L) : a + L - v - 1 = a + (L - 1 - v) := by omega

private lemma add_sub_sub_one_left {a L v : ℕ} (hv : v < L) :
    L + a - v - 1 = L - 1 - v + a := by omega

/-- When `q = 1`, the unique column-`L` FRC of `hankelMatrix r 1 (finMoment M)` equals
`fun v ↦ -(M.charpoly.coeff (L - 1 - v.1))`. -/
theorem colFRC_eq_neg_charpoly_coeff {r L : ℕ} {M : Matrix (Fin L) (Fin L) K}
    (hM : IsFiniteBandMatrix r 1 L M) {C : Fin L → K}
    (hC : ∀ i : ℕ, hankelEntry r 1 (finMoment M) i L =
      ∑ v : Fin L, C v * hankelEntry r 1 (finMoment M) i (L - 1 - v.1)) :
    ∀ v : Fin L, C v = -(M.charpoly.coeff (L - 1 - v.1)) := by
  have hL : 1 ≤ L := le_trans hM.1 hM.r_le
  have huniq := existsUnique_colFRC hL (hankelDet_finMoment_ne_zero hM (by omega))
    (hasFiniteHankelRank_finMoment hM) L
  refine congrFun (huniq.unique hC fun i ↦ ?_)
  simp only [hankelEntry_def, Nat.div_one, Nat.mod_one]
  rw [finMoment_eq_sum_charpoly M (Nat.le_add_left L (i / r)) (i % r) 0]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [add_sub_sub_one v.isLt]

/-- Uniqueness of the Cayley--Hamilton moment recurrence when `q = 1`. -/
theorem eq_neg_charpoly_coeff_of_q_one {r L : ℕ} {M : Matrix (Fin L) (Fin L) K}
    (hM : IsFiniteBandMatrix r 1 L M) {C : Fin L → K}
    (hC : ∀ k, L ≤ k → ∀ m < r,
      finMoment M k m 0 = ∑ v : Fin L, C v * finMoment M (k - v.1 - 1) m 0) :
    ∀ v : Fin L, C v = -(M.charpoly.coeff (L - 1 - v.1)) :=
  colFRC_eq_neg_charpoly_coeff hM fun i ↦ by
    simp only [hankelEntry_def, Nat.div_one, Nat.mod_one]
    rw [hC (i / r + L) (Nat.le_add_left L _) (i % r) (Nat.mod_lt i hM.r_pos)]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [add_sub_sub_one v.isLt]

/-- When `r = 1`, the unique row-`L` FRC of `hankelMatrix 1 q (finMoment M)` equals
`fun v ↦ -(M.charpoly.coeff (L - 1 - v.1))`. -/
theorem rowFRC_eq_neg_charpoly_coeff {q L : ℕ} {M : Matrix (Fin L) (Fin L) K}
    (hM : IsFiniteBandMatrix 1 q L M) {D : Fin L → K}
    (hD : ∀ j : ℕ, hankelEntry 1 q (finMoment M) L j =
      ∑ v : Fin L, D v * hankelEntry 1 q (finMoment M) (L - 1 - v.1) j) :
    ∀ v : Fin L, D v = -(M.charpoly.coeff (L - 1 - v.1)) := by
  have hL : 1 ≤ L := le_trans hM.1 hM.r_le
  have huniq := existsUnique_rowFRC hL (hankelDet_finMoment_ne_zero hM (by omega))
    (hasFiniteHankelRank_finMoment hM) L
  refine congrFun (huniq.unique hD fun j ↦ ?_)
  simp only [hankelEntry_def, Nat.div_one, Nat.mod_one]
  rw [finMoment_eq_sum_charpoly M (Nat.le_add_right L (j / q)) 0 (j % q)]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [add_sub_sub_one_left v.isLt]

/-- Uniqueness of the Cayley--Hamilton moment recurrence when `r = 1`. -/
theorem eq_neg_charpoly_coeff_of_r_one {q L : ℕ} {M : Matrix (Fin L) (Fin L) K}
    (hM : IsFiniteBandMatrix 1 q L M) {D : Fin L → K}
    (hD : ∀ k, L ≤ k → ∀ n < q,
      finMoment M k 0 n = ∑ v : Fin L, D v * finMoment M (k - v.1 - 1) 0 n) :
    ∀ v : Fin L, D v = -(M.charpoly.coeff (L - 1 - v.1)) :=
  rowFRC_eq_neg_charpoly_coeff hM fun j ↦ by
    simp only [hankelEntry_def, Nat.div_one, Nat.mod_one]
    rw [hD (L + j / q) (Nat.le_add_right L _) (j % q) (Nat.mod_lt j hM.q_pos)]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [add_sub_sub_one_left v.isLt]

end FiniteRankAndCayleyHamilton

/-! ### Finite Diagonal-Transpose Similarity -/

section DiagTransposeSimilarity
variable {K : Type*} [Field K]

/-- If `(d i)⁻¹ * A i j * d j = B j i` for nowhere-vanishing `d : Fin L → K`, then the same
diagonal-transpose similarity holds for all matrix powers `A ^ k` and `B ^ k`. -/
theorem pow_apply_of_diag_conj_transpose {L : ℕ} {A B : Matrix (Fin L) (Fin L) K} {d : Fin L → K}
    (hd : ∀ i, d i ≠ 0) (hAB : ∀ i j, (d i)⁻¹ * A i j * d j = B j i) :
    ∀ (k : ℕ) (i j : Fin L), (B ^ k) j i = (d i)⁻¹ * (A ^ k) i j * d j := by
  intro k; induction k with
  | zero =>
    intro i j; by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (hd i)]
    · rw [pow_zero, pow_zero, Matrix.one_apply_ne (Ne.symm hij), Matrix.one_apply_ne hij,
        mul_zero, zero_mul]
  | succ k ih =>
    intro i j
    rw [pow_succ', pow_succ, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [← hAB s j, ih i s]
    calc (d s)⁻¹ * A s j * d j * ((d i)⁻¹ * (A ^ k) i s * d s)
        = (d i)⁻¹ * ((A ^ k) i s * A s j) * d j * (d s * (d s)⁻¹) := by ring
      _ = (d i)⁻¹ * ((A ^ k) i s * A s j) * d j := by rw [mul_inv_cancel₀ (hd s), mul_one]

/-- Diagonal-transpose similar finite matrices have identical characteristic polynomials. -/
theorem charpoly_eq_of_diag_conj_transpose {L : ℕ} {A B : Matrix (Fin L) (Fin L) K} {d : Fin L → K}
    (hd : ∀ i, d i ≠ 0) (hAB : ∀ i j, (d i)⁻¹ * A i j * d j = B j i) :
    A.charpoly = B.charpoly := by
  let D : (Matrix (Fin L) (Fin L) K)ˣ :=
    { val := Matrix.diagonal fun i ↦ (d i)⁻¹
      inv := Matrix.diagonal d
      val_inv := by rw [Matrix.diagonal_mul_diagonal]; ext i j
                    simp [Matrix.diagonal_apply, Matrix.one_apply, inv_mul_cancel₀ (hd i)]
      inv_val := by rw [Matrix.diagonal_mul_diagonal]; ext i j
                    simp [Matrix.diagonal_apply, Matrix.one_apply, mul_inv_cancel₀ (hd i)] }
  have hconj : (D : Matrix (Fin L) (Fin L) K) * A * (↑(D⁻¹) : Matrix (Fin L) (Fin L) K) =
      Matrix.transpose B := by
    ext i j; change ((Matrix.diagonal (fun i ↦ (d i)⁻¹) * A) * Matrix.diagonal d) i j = B j i
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; exact hAB i j
  rw [← Matrix.charpoly_transpose B, ← hconj, ← Matrix.charpoly_units_conj D A]; simp

end DiagTransposeSimilarity

/-! ### Concrete Finite Witnesses -/

section ConcreteWitnesses

/-- The `3 × 3` finite Jacobi `(1, 1)`-band matrix `[[0, 1, 0], [2, 0, 1], [0, 3, 0]]` over `ℚ`. -/
def witnessJacobiFin : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 1 then 1 else if i.1 = 1 ∧ j.1 = 0 then 2
    else if i.1 = 1 ∧ j.1 = 2 then 1 else if i.1 = 2 ∧ j.1 = 1 then 3 else 0

/-- `witnessJacobiFin` is a finite `(1, 1)`-band matrix of order `3`. -/
theorem isFiniteBandMatrix_witnessJacobiFin : IsFiniteBandMatrix 1 1 3 witnessJacobiFin := by
  rw [isFiniteBandMatrix_iff]
  refine ⟨le_refl 1, le_refl 1, by norm_num, by norm_num,
    fun i k hik ↦ by fin_cases i <;> fin_cases k <;> simp_all [witnessJacobiFin],
    fun i k hik ↦ by fin_cases i <;> fin_cases k <;> simp_all [witnessJacobiFin],
    fun i hi ↦ by have : i = 0 ∨ i = 1 := by omega
                  rcases this with rfl | rfl <;> norm_num [witnessJacobiFin],
    fun i hi ↦ by have : i = 0 ∨ i = 1 := by omega
                  rcases this with rfl | rfl <;> norm_num [witnessJacobiFin]⟩

/-- `Δ_0(witnessJacobiFin) = 1`. -/
theorem hankelDet_witnessJacobiFin_zero : hankelDet 1 1 (finMoment witnessJacobiFin) 0 = 1 :=
  hankelDet_finMoment_lt_q isFiniteBandMatrix_witnessJacobiFin zero_lt_one

/-- `Δ_1(witnessJacobiFin) = 2`. -/
theorem hankelDet_witnessJacobiFin_one : hankelDet 1 1 (finMoment witnessJacobiFin) 1 = 2 := by
  rw [hankelDet_finMoment_add_q_eq_prod isFiniteBandMatrix_witnessJacobiFin (i := 0) (by norm_num)]
  norm_num [witnessJacobiFin]

/-- `Δ_2(witnessJacobiFin) = 12`. -/
theorem hankelDet_witnessJacobiFin_two : hankelDet 1 1 (finMoment witnessJacobiFin) 2 = 12 := by
  rw [hankelDet_finMoment_add_q_eq_prod isFiniteBandMatrix_witnessJacobiFin (i := 1) (by norm_num),
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [witnessJacobiFin]

/-- Characteristic polynomial of `witnessJacobiFin`: `X ^ 3 - 5 * X`. -/
theorem charpoly_witnessJacobiFin :
    witnessJacobiFin.charpoly = Polynomial.X ^ 3 - Polynomial.C 5 * Polynomial.X := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, witnessJacobiFin, Matrix.of_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  norm_num; rw [show (5 : ℚ) = 2 + 3 by norm_num, map_add]; ring

/-- The `4 × 4` finite `(1, 2)`-band matrix `M_1` illustrating multi-residue column behavior. -/
def witnessOneTwoFin : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j ↦
    if (i.1 = 0 ∧ (j.1 = 0 ∨ j.1 = 1)) ∨ (i.1 = 1 ∧ j.1 = 2) ∨
        (i.1 = 2 ∧ (j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 3)) ∨ (i.1 = 3 ∧ j.1 = 1) then 1 else 0

/-- `witnessOneTwoFin` is a finite `(1, 2)`-band matrix of order `4`. -/
theorem isFiniteBandMatrix_witnessOneTwoFin : IsFiniteBandMatrix 1 2 4 witnessOneTwoFin := by
  rw [isFiniteBandMatrix_iff]
  refine ⟨le_refl 1, by norm_num, by norm_num, by norm_num,
    fun i k hik ↦ by fin_cases i <;> fin_cases k <;> simp_all [witnessOneTwoFin],
    fun i k hik ↦ by fin_cases i <;> fin_cases k <;> simp_all [witnessOneTwoFin],
    fun i hi ↦ by have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
                  rcases this with rfl | rfl | rfl <;> norm_num [witnessOneTwoFin],
    fun i hi ↦ by have : i = 0 ∨ i = 1 := by omega
                  rcases this with rfl | rfl <;> norm_num [witnessOneTwoFin]⟩

/-- In `witnessOneTwoFin`, column `4` equals column `1` plus column `2` (`C = (0, 1, 1, 0)`). -/
theorem witnessOneTwoFin_col4 (i : ℕ) :
    hankelEntry 1 2 (finMoment witnessOneTwoFin) i 4 =
      hankelEntry 1 2 (finMoment witnessOneTwoFin) i 1 +
        hankelEntry 1 2 (finMoment witnessOneTwoFin) i 2 := by
  have hcol : ∀ s : Fin 4, (witnessOneTwoFin ^ 2) s 0 =
      (1 : Matrix (Fin 4) (Fin 4) ℚ) s 1 + witnessOneTwoFin s 0 := fun s ↦ by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases s <;> norm_num [witnessOneTwoFin, Matrix.one_apply]
  have h1 : hankelEntry 1 2 (finMoment witnessOneTwoFin) i 4 =
      (witnessOneTwoFin ^ (i + 2)) 0 0 := by
    simp only [hankelEntry_def, Nat.div_one, Nat.mod_one]
    exact finMoment_of_lt witnessOneTwoFin (i + 2) zero_lt_four zero_lt_four
  have h2 : hankelEntry 1 2 (finMoment witnessOneTwoFin) i 1 = (witnessOneTwoFin ^ i) 0 1 := by
    simp only [hankelEntry_def, Nat.div_one, Nat.mod_one]
    exact finMoment_of_lt witnessOneTwoFin i zero_lt_four (by norm_num)
  have h3 : hankelEntry 1 2 (finMoment witnessOneTwoFin) i 2 =
      (witnessOneTwoFin ^ (i + 1)) 0 0 := by
    simp only [hankelEntry_def, Nat.div_one, Nat.mod_one]
    exact finMoment_of_lt witnessOneTwoFin (i + 1) zero_lt_four zero_lt_four
  rw [h1, h2, h3, pow_add, pow_add, pow_one, Matrix.mul_apply, Matrix.mul_apply]
  have hsum : ∑ s : Fin 4, (witnessOneTwoFin ^ i) 0 s * (witnessOneTwoFin ^ 2) s 0 =
      (∑ s : Fin 4, (witnessOneTwoFin ^ i) 0 s * (1 : Matrix (Fin 4) (Fin 4) ℚ) s 1) +
        ∑ s : Fin 4, (witnessOneTwoFin ^ i) 0 s * witnessOneTwoFin s 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hcol s, mul_add]
  rw [hsum]; congr 1; simp [Matrix.one_apply]

/-- The column-`4` relation `C = (0, 1, 1, 0)` fails at column `5` and row `0` for
`witnessOneTwoFin`: `H_{0, 5} = 1 ≠ 2 = H_{0, 2} + H_{0, 3}`. -/
theorem witnessOneTwoFin_col5_ne :
    hankelEntry 1 2 (finMoment witnessOneTwoFin) 0 5 ≠
      hankelEntry 1 2 (finMoment witnessOneTwoFin) 0 2 +
        hankelEntry 1 2 (finMoment witnessOneTwoFin) 0 3 := by
  simp only [hankelEntry_def, Nat.div_one, Nat.mod_one]; norm_num only
  rw [finMoment_of_lt _ _ zero_lt_four (by norm_num : (1 : ℕ) < 4),
    finMoment_of_lt _ _ zero_lt_four (by norm_num : (0 : ℕ) < 4),
    finMoment_of_lt _ _ zero_lt_four (by norm_num : (1 : ℕ) < 4),
    sq, pow_one, Matrix.mul_apply, Fin.sum_univ_four]
  norm_num [witnessOneTwoFin]

end ConcreteWitnesses
end BandOperator

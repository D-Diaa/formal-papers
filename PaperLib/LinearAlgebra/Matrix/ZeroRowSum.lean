module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic Inequalities for Zero-Row-Sum Matrices

Exact orthogonal sum-of-squares decompositions, sharp quadratic column-sum inequalities, equality
characterizations, skew-symmetry corollaries, and concrete low-dimensional witnesses for square
zero-diagonal zero-row-sum matrices (`A : Matrix ι ι K`, generalizing Dragnev–Musin, Lemma 5.1)
and rectangular cross-matrix pairs with zero row sums (`F : Matrix ι κ K`, `G : Matrix κ ι K`,
generalizing Dragnev–Musin, Lemma 5.2).

## Main declarations

- `Matrix.eq_zero_of_diag_zero_of_rowSum_zero_of_card_le_two`,
  `Matrix.sum_sq_add_transpose_eq_two_mul_sum_colSum_sq_of_card_eq_three`: low-dimensional cases.
- `Matrix.sum_sq_add_transpose_eq_of_diag_zero_of_rowSum_zero`,
  `Matrix.two_div_card_sub_two_mul_sum_colSum_sq_le_sum_sq_add_transpose`,
  `Matrix.one_div_card_sub_two_mul_sum_colSum_sq_le_sum_lt_sq_add_transpose`,
  `Matrix.sum_sq_add_transpose_eq_iff_of_diag_zero_of_rowSum_zero`: sharp `card ι - 2` bounds.
- `Matrix.add_transpose_eq_zero_of_sum_sq_eq_of_colSum_zero`,
  `Matrix.sum_sq_add_transpose_eq_two_div_card_sub_one_iff`: skew-symmetry & `card ι - 1` rigidity.
- `Matrix.sum_sq_add_transpose_rect_eq_of_rowSum_zero`,
  `Matrix.inv_card_mul_sum_colSum_sq_add_le_sum_sq_add_transpose_rect`,
  `Matrix.sum_sq_add_transpose_rect_eq_iff_of_rowSum_zero`: rectangular cross-matrix bounds.
-/

@[expose] public section

namespace Matrix

/-- Over any additive commutative monoid `R`, if `Fintype.card ι ≤ 2`, then every square matrix
`A : Matrix ι ι R` with zero diagonal and zero row sums vanishes identically. -/
theorem eq_zero_of_diag_zero_of_rowSum_zero_of_card_le_two {R ι : Type*} [AddCommMonoid R]
    [Fintype ι] {A : Matrix ι ι R} (hcard : Fintype.card ι ≤ 2) (hdiag : ∀ i, A i i = 0)
    (hrow : ∀ i, ∑ j, A i j = 0) : A = 0 := by
  classical
  ext i j; by_cases hij : i = j
  · simp [hij, hdiag]
  · have huniv : ({i, j} : Finset ι) = Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by simpa [Finset.card_pair hij] using hcard)
    have hsum : A i j = ∑ k, A i k := by rw [← huniv, Finset.sum_pair hij, hdiag i, zero_add]
    simpa [zero_apply] using hsum.trans (hrow i)

private lemma sum_colSum_eq_zero_of_rowSum_zero {R ι κ : Type*} [AddCommMonoid R] [Fintype ι]
    [Fintype κ] {M : Matrix ι κ R} (hrow : ∀ i, ∑ j, M i j = 0) : ∑ j, ∑ i, M i j = 0 := by
  rw [Finset.sum_comm]; simp [hrow]

private lemma sum_ite_eq_zero_else {R ι : Type*} [AddCommGroup R] [Fintype ι] [DecidableEq ι]
    (i : ι) (f : ι → R) : (∑ j, if i = j then (0 : R) else f j) = (∑ j, f j) - f i := by
  have hsplit : ∀ j, (if i = j then (0 : R) else f j) = f j - if i = j then f j else 0 := by
    intro j; split_ifs <;> simp
  simp [hsplit, Finset.sum_sub_distrib]

private lemma sum_bilinear_zero_of_rowSum_colSum_zero {R ι κ : Type*} [CommRing R] [Fintype ι]
    [Fintype κ] (a : ι → R) (b : κ → R) (w : ι → κ → R) (hrow : ∀ i, ∑ j, w i j = 0)
    (hcol : ∀ j, ∑ i, w i j = 0) : ∑ i, ∑ j, (a i * w i j + b j * w i j) = 0 := by
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hrow, mul_zero, Finset.sum_const_zero,
    zero_add]
  rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hcol, mul_zero, Finset.sum_const_zero]

private lemma sum_symm_diag_zero_eq_two_mul_sum_lt {R ι : Type*} [Semiring R] [Fintype ι]
    [LinearOrder ι] (f : ι → ι → R) (hdiag : ∀ i, f i i = 0) (hsymm : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = 2 * ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
  have hpt : ∀ i j, f i j = (if j < i then f i j else 0) + (if i < j then f i j else 0) := by
    intro i j; rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, lt_asymm hij]
    · simp [hdiag]
    · simp [hji, lt_asymm hji]
  have hswap : (∑ i, ∑ j, if j < i then f i j else 0) = ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsymm j i]
  calc (∑ i, ∑ j, f i j)
      = ∑ i, ∑ j, ((if j < i then f i j else 0) + (if i < j then f i j else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpt i j
    _ = 2 * ∑ i, ∑ j, if i < j then f i j else 0 := by
          simp_rw [Finset.sum_add_distrib]; rw [hswap, two_mul]
    _ = 2 * ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by simp_rw [Finset.sum_filter]

private lemma half_le_sum_lt_sq_add_transpose {K ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype ι] [LinearOrder ι] {A : Matrix ι ι K} {d : K}
    (hdiag : ∀ i, A i i = 0)
    (hfull : (2 / d) * ∑ j, (∑ i, A i j) ^ 2 ≤ ∑ i, ∑ j, (A i j + A j i) ^ 2) :
    (1 / d) * ∑ j, (∑ i, A i j) ^ 2 ≤
      ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), (A i j + A j i) ^ 2 := by
  rw [sum_symm_diag_zero_eq_two_mul_sum_lt (fun i j ↦ (A i j + A j i) ^ 2)
      (fun i ↦ by simp [hdiag]) (fun _ _ ↦ by ring)] at hfull
  have h2 : (2 / d) * ∑ j, (∑ i, A i j) ^ 2 = 2 * ((1 / d) * ∑ j, (∑ i, A i j) ^ 2) := by ring
  rw [h2] at hfull; exact le_of_mul_le_mul_left hfull zero_lt_two

private lemma sum_lt_sq_add_transpose_eq_iff_full {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    [LinearOrder ι] {A : Matrix ι ι K} (hdiag : ∀ i, A i i = 0) (d : K) :
    (∑ i, ∑ j ∈ Finset.univ.filter (i < ·), (A i j + A j i) ^ 2 = (1 / d) * ∑ j, (∑ i, A i j) ^ 2) ↔
      (∑ i, ∑ j, (A i j + A j i) ^ 2 = (2 / d) * ∑ j, (∑ i, A i j) ^ 2) := by
  rw [sum_symm_diag_zero_eq_two_mul_sum_lt (fun i j ↦ (A i j + A j i) ^ 2)
      (fun i ↦ by simp [hdiag]) (fun _ _ ↦ by ring)]
  exact ⟨fun h ↦ by rw [h]; ring, fun h ↦ mul_left_cancel₀ two_ne_zero (by rw [h]; ring)⟩

/-- **Exact orthogonal sum-of-squares decomposition for zero-diagonal zero-row-sum matrices.** -/
theorem sum_sq_add_transpose_eq_of_diag_zero_of_rowSum_zero {K ι : Type*} [Field K] [CharZero K]
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι K} (hcard : 3 ≤ Fintype.card ι)
    (hdiag : ∀ i, A i i = 0) (hrow : ∀ i, ∑ j, A i j = 0) :
    ∑ i, ∑ j, (A i j + A j i) ^ 2 =
      (∑ i, ∑ j, (if i = j then 0 else A i j + A j i -
          ((∑ k, A k i) + (∑ k, A k j)) / ((Fintype.card ι : K) - 2)) ^ 2) +
        (2 / ((Fintype.card ι : K) - 2)) * ∑ j, (∑ i, A i j) ^ 2 := by
  set c : K := (Fintype.card ι : K) - 2; set m : K := (Fintype.card ι : K)
  have hc : c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : Fintype.card ι ≠ 2))
  have hm : m = c + 2 := by simp [c, m]
  set x : ι → K := fun j ↦ ∑ k, A k j
  have hx_sum : ∑ j, x j = 0 := sum_colSum_eq_zero_of_rowSum_zero hrow
  set w : ι → ι → K := fun i j ↦ if i = j then 0 else A i j + A j i - (x i + x j) / c
  set u : ι → ι → K := fun i j ↦ if i = j then 0 else (x i + x j) / c
  have hdecomp : ∀ i j, A i j + A j i = w i j + u i j := fun i j ↦ by
    by_cases hij : i = j <;> simp [w, u, hij, hdiag]
  have hw_symm : ∀ i j, w i j = w j i := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [w, hij, Ne.symm hij, ↓reduceIte]; ring
  have hw_row : ∀ i, ∑ j, w i j = 0 := fun i ↦ by
    rw [sum_ite_eq_zero_else]
    have hsum_t : ∑ j, (A i j + A j i) = x i := by rw [Finset.sum_add_distrib, hrow i, zero_add]
    have hsum_p : ∑ j, (x i + x j) / c = (m * x i) / c := by
      simp_rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hx_sum, add_zero, m]
    rw [Finset.sum_sub_distrib, hsum_t, hsum_p, hdiag i, zero_add, hm]; field_simp [hc]; ring
  have hw_col : ∀ j, ∑ i, w i j = 0 := fun j ↦ by simp_rw [hw_symm _ j]; exact hw_row j
  have hcross : ∑ i, ∑ j, 2 * w i j * u i j = 0 := by
    have hpt : ∀ i j, 2 * w i j * u i j = (2 / c) * (x i * w i j + x j * w i j) := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp [w]
      · simp only [u, hij, ↓reduceIte]; ring
    simp_rw [hpt, ← Finset.mul_sum]
    rw [sum_bilinear_zero_of_rowSum_colSum_zero x x w hw_row hw_col, mul_zero]
  have hu_sq : ∑ i, ∑ j, u i j ^ 2 = (2 / c) * ∑ j, x j ^ 2 := by
    have hrow_u : ∀ i, ∑ j, u i j ^ 2 = ((m - 4) * x i ^ 2 + ∑ j, x j ^ 2) / c ^ 2 := fun i ↦ by
      have hite : ∀ j, u i j ^ 2 = if i = j then 0 else (x i + x j) ^ 2 / c ^ 2 := fun j ↦ by
        by_cases hij : i = j <;> simp [u, hij, div_pow]
      simp_rw [hite]; rw [sum_ite_eq_zero_else]
      have hsum_sq : ∑ j, (x i + x j) ^ 2 = m * x i ^ 2 + ∑ j, x j ^ 2 := by
        have hexp : ∀ j, (x i + x j) ^ 2 = x i ^ 2 + 2 * x i * x j + x j ^ 2 := fun _ ↦ by ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hx_sum, mul_zero, add_zero,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m]
      rw [← Finset.sum_div, hsum_sq]; field_simp [hc]; ring
    simp_rw [hrow_u, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change ((m - 4) * (∑ i, x i ^ 2) + m * (∑ j, x j ^ 2)) / c ^ 2 = (2 / c) * ∑ j, x j ^ 2
    rw [hm]; field_simp [hc]; ring
  calc ∑ i, ∑ j, (A i j + A j i) ^ 2
      = ∑ i, ∑ j, (w i j ^ 2 + 2 * w i j * u i j + u i j ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hdecomp i j]; ring
    _ = (∑ i, ∑ j, w i j ^ 2) + (2 / c) * ∑ j, x j ^ 2 := by
          simp_rw [Finset.sum_add_distrib]; rw [hcross, add_zero, hu_sq]

/-- **Exact order-three identity.** Over any characteristic-zero field `K`, if `Fintype.card ι = 3`
and `A : Matrix ι ι K` has zero diagonal and zero row sums, then
`∑ i, ∑ j, (A i j + A j i) ^ 2 = 2 * ∑ j, (∑ i, A i j) ^ 2` holds unconditionally. -/
theorem sum_sq_add_transpose_eq_two_mul_sum_colSum_sq_of_card_eq_three {K ι : Type*} [Field K]
    [CharZero K] [Fintype ι] {A : Matrix ι ι K} (hcard : Fintype.card ι = 3)
    (hdiag : ∀ i, A i i = 0) (hrow : ∀ i, ∑ j, A i j = 0) :
    ∑ i, ∑ j, (A i j + A j i) ^ 2 = 2 * ∑ j, (∑ i, A i j) ^ 2 := by
  classical
  rw [sum_sq_add_transpose_eq_of_diag_zero_of_rowSum_zero (by omega) hdiag hrow]
  have hc1 : ((Fintype.card ι : K) - 2) = 1 := by rw [hcard]; norm_num
  have hoff : ∀ i j, i ≠ j → A i j + A j i = (∑ m, A m i) + (∑ m, A m j) := fun i j hij ↦ by
    obtain ⟨k, -, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({i, j} : Finset ι)) (t := Finset.univ) (by simp [Finset.card_pair hij, hcard])
    have huniv : insert k ({i, j} : Finset ι) = Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by simp [hk_not, Finset.card_pair hij, hcard])
    have hk_row := hrow k
    rw [← huniv, Finset.sum_insert hk_not, Finset.sum_pair hij, hdiag k, zero_add] at hk_row
    rw [← huniv, Finset.sum_insert hk_not, Finset.sum_pair hij, Finset.sum_insert hk_not,
      Finset.sum_pair hij, hdiag i, hdiag j]
    calc A i j + A j i = (A k i + A k j) + (A i j + A j i) := by rw [hk_row, zero_add]
      _ = A k i + (0 + A j i) + (A k j + (A i j + 0)) := by ring
  have hw0 : ∀ i j, (if i = j then 0 else A i j + A j i -
      ((∑ k, A k i) + (∑ k, A k j)) / ((Fintype.card ι : K) - 2)) = 0 := fun i j ↦ by
    by_cases hij : i = j <;> simp [hij, hc1, hoff]
  simp_rw [hw0]; simp [hc1]

/-- **Exact centered sum-of-squares decomposition for rectangular zero-row-sum matrix pairs.** -/
theorem sum_sq_add_transpose_rect_eq_of_rowSum_zero {K ι κ : Type*} [Field K] [CharZero K]
    [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] {F : Matrix ι κ K} {G : Matrix κ ι K}
    (hF : ∀ i, ∑ j, F i j = 0) (hG : ∀ j, ∑ i, G j i = 0) :
    ∑ i, ∑ j, (F i j + G j i) ^ 2 =
      (∑ i, ∑ j, ((F i j + G j i) - (∑ i', F i' j) / (Fintype.card ι : K) -
          (∑ j', G j' i) / (Fintype.card κ : K)) ^ 2) +
        (1 / (Fintype.card ι : K)) * ∑ j, (∑ i, F i j) ^ 2 +
        (1 / (Fintype.card κ : K)) * ∑ i, (∑ j, G j i) ^ 2 := by
  set m : K := (Fintype.card ι : K); set n : K := (Fintype.card κ : K)
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set y : κ → K := fun j ↦ ∑ i', F i' j; set z : ι → K := fun i ↦ ∑ j', G j' i
  have hy_sum : ∑ j, y j = 0 := sum_colSum_eq_zero_of_rowSum_zero hF
  have hz_sum : ∑ i, z i = 0 := sum_colSum_eq_zero_of_rowSum_zero hG
  set r : ι → κ → K := fun i j ↦ (F i j + G j i) - y j / m - z i / n
  have hr_row : ∀ i, ∑ j, r i j = 0 := fun i ↦ by
    simp_rw [r, Finset.sum_sub_distrib, Finset.sum_add_distrib, hF i, zero_add, ← Finset.sum_div,
      hy_sum, zero_div, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change z i - n * z i / n = 0; field_simp [hn]; ring
  have hr_col : ∀ j, ∑ i, r i j = 0 := fun j ↦ by
    simp_rw [r, Finset.sum_sub_distrib, Finset.sum_add_distrib, hG j, add_zero, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, hz_sum, zero_div, sub_zero]
    change y j - m * (y j / m) = 0; field_simp [hm]; ring
  have hcross : ∑ i, ∑ j, 2 * r i j * (y j / m + z i / n) = 0 := by
    have hexp : ∀ i j, 2 * r i j * (y j / m + z i / n) =
        2 * ((z i / n) * r i j + (y j / m) * r i j) := fun _ _ ↦ by ring
    simp_rw [hexp, ← Finset.mul_sum]
    rw [sum_bilinear_zero_of_rowSum_colSum_zero _ _ r hr_row hr_col, mul_zero]
  have hmean_sq : ∑ i, ∑ j, (y j / m + z i / n) ^ 2 =
      (1 / m) * (∑ j, y j ^ 2) + (1 / n) * (∑ i, z i ^ 2) := by
    have hexp : ∀ i j, (y j / m + z i / n) ^ 2 =
        y j ^ 2 / m ^ 2 + 2 * (z i / n) * (y j / m) + z i ^ 2 / n ^ 2 := fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have hmid : ∑ i, ∑ j, 2 * (z i / n) * (y j / m) = 0 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_div, hy_sum, zero_div, mul_zero,
        Finset.sum_const_zero, mul_zero]
    have hy_term : ∑ _i : ι, ∑ j, y j ^ 2 / m ^ 2 = (1 / m) * ∑ j, y j ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div]
      change m * ((∑ j, y j ^ 2) / m ^ 2) = (1 / m) * ∑ j, y j ^ 2; field_simp [hm]
    have hz_term : ∑ i, ∑ _j : κ, z i ^ 2 / n ^ 2 = (1 / n) * ∑ i, z i ^ 2 := by
      rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div]
      change n * ((∑ i, z i ^ 2) / n ^ 2) = (1 / n) * ∑ i, z i ^ 2; field_simp [hn]
    rw [hmid, add_zero, hy_term, hz_term]
  calc ∑ i, ∑ j, (F i j + G j i) ^ 2
      = ∑ i, ∑ j, (r i j ^ 2 + 2 * r i j * (y j / m + z i / n) + (y j / m + z i / n) ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp only [r]; ring
    _ = (∑ i, ∑ j, r i j ^ 2) + (1 / m) * (∑ j, y j ^ 2) + (1 / n) * (∑ i, z i ^ 2) := by
          simp_rw [Finset.sum_add_distrib]; rw [hcross, add_zero, hmean_sq, add_assoc]

section OrderedField

variable {K ι κ : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] [Fintype κ]

/-- **Sharp `card ι - 2` quadratic column-sum inequality (full sum).** -/
theorem two_div_card_sub_two_mul_sum_colSum_sq_le_sum_sq_add_transpose {A : Matrix ι ι K}
    (hcard : 3 ≤ Fintype.card ι) (hdiag : ∀ i, A i i = 0) (hrow : ∀ i, ∑ j, A i j = 0) :
    (2 / ((Fintype.card ι : K) - 2)) * ∑ j, (∑ i, A i j) ^ 2 ≤ ∑ i, ∑ j, (A i j + A j i) ^ 2 := by
  classical
  rw [sum_sq_add_transpose_eq_of_diag_zero_of_rowSum_zero hcard hdiag hrow]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Sharp `card ι - 2` quadratic column-sum inequality (strict upper-triangular sum)**: over a
strictly linearly ordered field, for `3 ≤ Fintype.card ι`, a zero-diagonal zero-row-sum matrix `A`
satisfies `(1 / (card ι - 2)) * ∑_j (∑_i A_{ij})^2 ≤ ∑_{i < j} (A_{ij} + A_{ji})^2`. -/
theorem one_div_card_sub_two_mul_sum_colSum_sq_le_sum_lt_sq_add_transpose [LinearOrder ι]
    {A : Matrix ι ι K} (hcard : 3 ≤ Fintype.card ι) (hdiag : ∀ i, A i i = 0)
    (hrow : ∀ i, ∑ j, A i j = 0) : (1 / ((Fintype.card ι : K) - 2)) * ∑ j, (∑ i, A i j) ^ 2 ≤
      ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), (A i j + A j i) ^ 2 :=
  half_le_sum_lt_sq_add_transpose hdiag
    (two_div_card_sub_two_mul_sum_colSum_sq_le_sum_sq_add_transpose hcard hdiag hrow)

/-- **Equality characterization for the `card ι - 2` inequality (full sum).** -/
theorem sum_sq_add_transpose_eq_iff_of_diag_zero_of_rowSum_zero {A : Matrix ι ι K}
    (hcard : 3 ≤ Fintype.card ι) (hdiag : ∀ i, A i i = 0) (hrow : ∀ i, ∑ j, A i j = 0) :
    ∑ i, ∑ j, (A i j + A j i) ^ 2 = (2 / ((Fintype.card ι : K) - 2)) * ∑ j, (∑ i, A i j) ^ 2 ↔
      ∀ i j, i ≠ j →
        A i j + A j i = ((∑ k, A k i) + (∑ k, A k j)) / ((Fintype.card ι : K) - 2) := by
  classical
  rw [sum_sq_add_transpose_eq_of_diag_zero_of_rowSum_zero hcard hdiag hrow, add_eq_right,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h i j hij ↦ ?_, fun h i _ ↦ ?_⟩
  · simpa [hij, sub_eq_zero] using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
  · refine (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mpr fun j _ ↦ ?_
    by_cases hij : i = j <;> simp [hij, h]

/-- **Equality characterization for the `card ι - 2` inequality (strict upper-triangular sum).** -/
theorem sum_lt_sq_add_transpose_eq_iff_of_diag_zero_of_rowSum_zero [LinearOrder ι]
    {A : Matrix ι ι K} (hcard : 3 ≤ Fintype.card ι) (hdiag : ∀ i, A i i = 0)
    (hrow : ∀ i, ∑ j, A i j = 0) :
    ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), (A i j + A j i) ^ 2 =
        (1 / ((Fintype.card ι : K) - 2)) * ∑ j, (∑ i, A i j) ^ 2 ↔
      ∀ i j, i ≠ j → A i j + A j i = ((∑ k, A k i) + (∑ k, A k j)) / ((Fintype.card ι : K) - 2) :=
  (sum_lt_sq_add_transpose_eq_iff_full hdiag _).trans
    (sum_sq_add_transpose_eq_iff_of_diag_zero_of_rowSum_zero hcard hdiag hrow)

/-- **Zero-column-sum skew-symmetry corollary.** If equality holds in the `card ι - 2` quadratic
bound and every column sum of `A` vanishes, then `A + Aᵀ = 0`. -/
theorem add_transpose_eq_zero_of_sum_sq_eq_of_colSum_zero {A : Matrix ι ι K}
    (hcard : 3 ≤ Fintype.card ι) (hdiag : ∀ i, A i i = 0) (hrow : ∀ i, ∑ j, A i j = 0)
    (heq : ∑ i, ∑ j, (A i j + A j i) ^ 2 =
      (2 / ((Fintype.card ι : K) - 2)) * ∑ j, (∑ i, A i j) ^ 2)
    (hcol : ∀ j, ∑ i, A i j = 0) : A + Aᵀ = 0 := by
  classical
  ext i j; by_cases hij : i = j
  · subst hij; simp [hdiag]
  · simpa [hcol] using
      (sum_sq_add_transpose_eq_iff_of_diag_zero_of_rowSum_zero hcard hdiag hrow).mp heq i j hij

/-- **Uniform `card ι - 1` quadratic column-sum inequality for `2 ≤ card ι` (full sum).** -/
theorem two_div_card_sub_one_mul_sum_colSum_sq_le_sum_sq_add_transpose {A : Matrix ι ι K}
    (hcard : 2 ≤ Fintype.card ι) (hdiag : ∀ i, A i i = 0) (hrow : ∀ i, ∑ j, A i j = 0) :
    (2 / ((Fintype.card ι : K) - 1)) * ∑ j, (∑ i, A i j) ^ 2 ≤ ∑ i, ∑ j, (A i j + A j i) ^ 2 := by
  rcases eq_or_lt_of_le hcard with h2 | h3
  · simp [eq_zero_of_diag_zero_of_rowSum_zero_of_card_le_two (by omega) hdiag hrow]
  · have hc2 : (0 : K) < (Fintype.card ι : K) - 2 := sub_pos.mpr (by exact_mod_cast h3)
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_two hc2 (by linarith))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
      (two_div_card_sub_two_mul_sum_colSum_sq_le_sum_sq_add_transpose h3 hdiag hrow)

/-- **Uniform `card ι - 1` quadratic column-sum inequality for `2 ≤ card ι` (strict
upper-triangular sum).** -/
theorem one_div_card_sub_one_mul_sum_colSum_sq_le_sum_lt_sq_add_transpose [LinearOrder ι]
    {A : Matrix ι ι K} (hcard : 2 ≤ Fintype.card ι) (hdiag : ∀ i, A i i = 0)
    (hrow : ∀ i, ∑ j, A i j = 0) : (1 / ((Fintype.card ι : K) - 1)) * ∑ j, (∑ i, A i j) ^ 2 ≤
      ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), (A i j + A j i) ^ 2 :=
  half_le_sum_lt_sq_add_transpose hdiag
    (two_div_card_sub_one_mul_sum_colSum_sq_le_sum_sq_add_transpose hcard hdiag hrow)

/-- **Skew-symmetry characterization of equality in the `card ι - 1` bound (full sum).** -/
theorem sum_sq_add_transpose_eq_two_div_card_sub_one_iff {A : Matrix ι ι K}
    (hcard : 2 ≤ Fintype.card ι) (hdiag : ∀ i, A i i = 0) (hrow : ∀ i, ∑ j, A i j = 0) :
    ∑ i, ∑ j, (A i j + A j i) ^ 2 =
        (2 / ((Fintype.card ι : K) - 1)) * ∑ j, (∑ i, A i j) ^ 2 ↔ A + Aᵀ = 0 := by
  refine ⟨fun heq ↦ ?_, fun hskew ↦ ?_⟩
  · rcases eq_or_lt_of_le hcard with h2 | h3
    · simp [eq_zero_of_diag_zero_of_rowSum_zero_of_card_le_two (by omega) hdiag hrow]
    · set S : K := ∑ j, (∑ i, A i j) ^ 2
      have hc2 : (0 : K) < (Fintype.card ι : K) - 2 := sub_pos.mpr (by exact_mod_cast h3)
      have hc_lt : 2 / ((Fintype.card ι : K) - 1) < 2 / ((Fintype.card ι : K) - 2) :=
        div_lt_div_of_pos_left zero_lt_two hc2 (by linarith)
      have hle := two_div_card_sub_two_mul_sum_colSum_sq_le_sum_sq_add_transpose h3 hdiag hrow
      rw [heq] at hle
      have hS0 : S = 0 := by
        by_contra hSne
        exact not_lt_of_ge hle (mul_lt_mul_of_pos_right hc_lt
          (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hSne)))
      have hcol : ∀ j, ∑ i, A i j = 0 := fun j ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hS0 j (Finset.mem_univ j))
      exact add_transpose_eq_zero_of_sum_sq_eq_of_colSum_zero h3 hdiag hrow
        (by rw [heq, hS0]; simp [hcol]) hcol
  · have hentry : ∀ i j, A i j + A j i = 0 := fun i j ↦ by
      simpa [add_apply, transpose_apply] using congr_fun (congr_fun hskew i) j
    have hcol : ∀ j, ∑ i, A i j = 0 := fun j ↦ by
      have h0 : ∑ i, (A j i + A i j) = 0 := by simp [hentry]
      rwa [Finset.sum_add_distrib, hrow j, zero_add] at h0
    simp [hentry, hcol]

/-- **Skew-symmetry characterization of equality in the `card ι - 1` bound (strict
upper-triangular sum).** -/
theorem sum_lt_sq_add_transpose_eq_one_div_card_sub_one_iff [LinearOrder ι] {A : Matrix ι ι K}
    (hcard : 2 ≤ Fintype.card ι) (hdiag : ∀ i, A i i = 0) (hrow : ∀ i, ∑ j, A i j = 0) :
    ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), (A i j + A j i) ^ 2 =
        (1 / ((Fintype.card ι : K) - 1)) * ∑ j, (∑ i, A i j) ^ 2 ↔ A + Aᵀ = 0 :=
  (sum_lt_sq_add_transpose_eq_iff_full hdiag _).trans
    (sum_sq_add_transpose_eq_two_div_card_sub_one_iff hcard hdiag hrow)

/-- **Rectangular cross-matrix zero-row-sum quadratic inequality**: over a strictly linearly
ordered field, for finite nonempty `ι` and `κ`, matrices `F : Matrix ι κ K` and `G : Matrix κ ι K`
with zero row sums satisfy `(1 / |ι|) * ∑_j (∑_i F_{ij})^2 + (1 / |κ|) * ∑_i (∑_j G_{ji})^2 ≤
∑_{i, j} (F_{ij} + G_{ji})^2`. -/
theorem inv_card_mul_sum_colSum_sq_add_le_sum_sq_add_transpose_rect [Nonempty ι] [Nonempty κ]
    {F : Matrix ι κ K} {G : Matrix κ ι K} (hF : ∀ i, ∑ j, F i j = 0) (hG : ∀ j, ∑ i, G j i = 0) :
    (1 / (Fintype.card ι : K)) * ∑ j, (∑ i, F i j) ^ 2 +
      (1 / (Fintype.card κ : K)) * ∑ i, (∑ j, G j i) ^ 2 ≤ ∑ i, ∑ j, (F i j + G j i) ^ 2 := by
  rw [sum_sq_add_transpose_rect_eq_of_rowSum_zero hF hG, add_assoc]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Equality characterization for the rectangular zero-row-sum inequality.** -/
theorem sum_sq_add_transpose_rect_eq_iff_of_rowSum_zero [Nonempty ι] [Nonempty κ]
    {F : Matrix ι κ K} {G : Matrix κ ι K} (hF : ∀ i, ∑ j, F i j = 0) (hG : ∀ j, ∑ i, G j i = 0) :
    ∑ i, ∑ j, (F i j + G j i) ^ 2 =
        (1 / (Fintype.card ι : K)) * ∑ j, (∑ i, F i j) ^ 2 +
          (1 / (Fintype.card κ : K)) * ∑ i, (∑ j, G j i) ^ 2 ↔
      ∀ i j, F i j + G j i =
        (∑ i', F i' j) / (Fintype.card ι : K) + (∑ j', G j' i) / (Fintype.card κ : K) := by
  rw [sum_sq_add_transpose_rect_eq_of_rowSum_zero hF hG, add_assoc, add_eq_right,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h i j ↦ ?_, fun h i _ ↦ ?_⟩
  · simpa [sq_eq_zero_iff, sub_sub, sub_eq_zero] using
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
  · refine (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mpr fun j _ ↦ ?_
    rw [sub_sub, h i j, sub_self, sq_eq_zero_iff]

/-- **Rectangular zero-column-sum corollary.** If equality holds in the rectangular quadratic
bound and all column sums of `F` and `G` vanish, then `F + Gᵀ = 0`. -/
theorem add_transpose_rect_eq_zero_of_sum_sq_eq_of_colSum_zero [Nonempty ι] [Nonempty κ]
    {F : Matrix ι κ K} {G : Matrix κ ι K} (hF : ∀ i, ∑ j, F i j = 0) (hG : ∀ j, ∑ i, G j i = 0)
    (heq : ∑ i, ∑ j, (F i j + G j i) ^ 2 = (1 / (Fintype.card ι : K)) * ∑ j, (∑ i, F i j) ^ 2 +
      (1 / (Fintype.card κ : K)) * ∑ i, (∑ j, G j i) ^ 2)
    (hFcol : ∀ j, ∑ i, F i j = 0) (hGcol : ∀ i, ∑ j, G j i = 0) : F + Gᵀ = 0 := by
  ext i j
  simpa [hFcol, hGcol] using (sum_sq_add_transpose_rect_eq_iff_of_rowSum_zero hF hG).mp heq i j

/-- Positive `Fin 3` witness with nonzero column sums and `A + Aᵀ ≠ 0`, attaining equality in the
`card - 2` bound and strict inequality in the `card - 1` bound. -/
theorem exists_fin3_diag_zero_rowSum_zero_colSum_ne_zero_sum_sq_eq :
    ∃ A : Matrix (Fin 3) (Fin 3) K, (∀ i, A i i = 0) ∧ (∀ i, ∑ j, A i j = 0) ∧
      (∃ j, ∑ i, A i j ≠ 0) ∧ A + Aᵀ ≠ 0 ∧
      ∑ i, ∑ j, (A i j + A j i) ^ 2 =
        (2 / ((Fintype.card (Fin 3) : K) - 2)) * ∑ j, (∑ i, A i j) ^ 2 ∧
      (2 / ((Fintype.card (Fin 3) : K) - 1)) * ∑ j, (∑ i, A i j) ^ 2 <
        ∑ i, ∑ j, (A i j + A j i) ^ 2 := by
  let A : Matrix (Fin 3) (Fin 3) K := !![0, 0, 0; 1, 0, -1; 1, -1, 0]
  exact ⟨A, fun i ↦ by fin_cases i <;> simp [A],
    fun i ↦ by fin_cases i <;> simp [A, Fin.sum_univ_three], ⟨0, by simp [A, Fin.sum_univ_three]⟩,
    fun h ↦ by simpa [A] using congr_fun (congr_fun h 0) 1,
    by simp [A, Fin.sum_univ_three]; norm_num, by simp [A, Fin.sum_univ_three]; norm_num⟩

/-- Strict-inequality `Fin 4` witness in the `card - 2` bound. -/
theorem exists_fin4_diag_zero_rowSum_zero_strict_lt_sum_sq :
    ∃ A : Matrix (Fin 4) (Fin 4) K, (∀ i, A i i = 0) ∧ (∀ i, ∑ j, A i j = 0) ∧
      (2 / ((Fintype.card (Fin 4) : K) - 2)) * ∑ j, (∑ i, A i j) ^ 2 <
        ∑ i, ∑ j, (A i j + A j i) ^ 2 := by
  let A : Matrix (Fin 4) (Fin 4) K := !![0, 1, -1, 0; 1, 0, 0, -1; -1, 0, 0, 1; 0, -1, 1, 0]
  exact ⟨A, fun i ↦ by fin_cases i <;> simp [A],
    fun i ↦ by fin_cases i <;> simp [A, Fin.sum_univ_four],
    by simp [A, Fin.sum_univ_four]; norm_num⟩

/-- Hypothesis-sharpness witness on `Fin 3` when the zero-diagonal hypothesis is omitted. -/
theorem exists_fin3_rowSum_zero_not_le_sum_sq_of_diag_ne_zero :
    ∃ A : Matrix (Fin 3) (Fin 3) K, (∀ i, ∑ j, A i j = 0) ∧
      ¬ ((2 / ((Fintype.card (Fin 3) : K) - 2)) * ∑ j, (∑ i, A i j) ^ 2 ≤
          ∑ i, ∑ j, (A i j + A j i) ^ 2) :=
  ⟨!![1, -1, 0; 1, -1, 0; 0, 0, 0], fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three],
    by simp [Fin.sum_univ_three]; norm_num⟩

/-- Hypothesis-sharpness witness on `Fin 3` when the zero-row-sum hypothesis is omitted. -/
theorem exists_fin3_diag_zero_not_le_sum_sq_of_rowSum_ne_zero :
    ∃ A : Matrix (Fin 3) (Fin 3) K, (∀ i, A i i = 0) ∧
      ¬ ((2 / ((Fintype.card (Fin 3) : K) - 2)) * ∑ j, (∑ i, A i j) ^ 2 ≤
          ∑ i, ∑ j, (A i j + A j i) ^ 2) :=
  ⟨!![0, 1, 0; -1, 0, 0; 0, 1, 0], fun i ↦ by fin_cases i <;> simp,
    by simp [Fin.sum_univ_three]; norm_num⟩

/-- Rectangular `Fin 2 × Fin 2` equality witness with nonzero column sums. -/
theorem exists_fin2_rect_rowSum_zero_colSum_ne_zero_sum_sq_eq :
    ∃ F G : Matrix (Fin 2) (Fin 2) K, (∀ i, ∑ j, F i j = 0) ∧ (∀ j, ∑ i, G j i = 0) ∧
      (∃ j, ∑ i, F i j ≠ 0) ∧ (∃ i, ∑ j, G j i ≠ 0) ∧
      ∑ i, ∑ j, (F i j + G j i) ^ 2 = (1 / (Fintype.card (Fin 2) : K)) * ∑ j, (∑ i, F i j) ^ 2 +
        (1 / (Fintype.card (Fin 2) : K)) * ∑ i, (∑ j, G j i) ^ 2 := by
  let M : Matrix (Fin 2) (Fin 2) K := !![1, -1; 1, -1]
  exact ⟨M, M, fun i ↦ by fin_cases i <;> simp [M, Fin.sum_univ_two],
    fun j ↦ by fin_cases j <;> simp [M, Fin.sum_univ_two],
    ⟨0, by simp [M, Fin.sum_univ_two]⟩, ⟨0, by simp [M, Fin.sum_univ_two]⟩,
    by simp [M, Fin.sum_univ_two]; norm_num⟩

/-- Rectangular `Fin 2 × Fin 2` strict-inequality witness. -/
theorem exists_fin2_rect_rowSum_zero_strict_lt_sum_sq :
    ∃ F G : Matrix (Fin 2) (Fin 2) K, (∀ i, ∑ j, F i j = 0) ∧ (∀ j, ∑ i, G j i = 0) ∧
      (1 / (Fintype.card (Fin 2) : K)) * ∑ j, (∑ i, F i j) ^ 2 +
        (1 / (Fintype.card (Fin 2) : K)) * ∑ i, (∑ j, G j i) ^ 2 <
        ∑ i, ∑ j, (F i j + G j i) ^ 2 :=
  ⟨!![1, -1; -1, 1], 0, fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two],
    fun _ ↦ by simp, by simp [Fin.sum_univ_two]⟩

end OrderedField

end Matrix

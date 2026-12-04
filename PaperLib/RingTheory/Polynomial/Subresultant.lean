module

public import TauCeti.RingTheory.Polynomial.Subresultant.GCD
public import TauCeti.RingTheory.Polynomial.Subresultant.Polynomial

import TauCeti.RingTheory.Polynomial.Subresultant.FirstNonzero

/-!
# Descending Subresultant Matrices and Polynomial Remainder Sequences

This module provides reusable Layer 3 infrastructure for descending-degree Sylvester and
rectangular subresultant matrices over arbitrary semirings and commutative rings, an exact
bridge to the ascending-degree Layer 2 subresultants of `TauCeti.RingTheory.Polynomial.Subresultant`
and Layer 1 `Polynomial.resultant`, and canonical polynomial remainder sequences (PRSs) on
`List R[X]`:

1. **Descending Sylvester and rectangular subresultant matrices**:
   `Polynomial.descSylvesterMatrix` arranges the $n$ shifts $X^{n - 1} f, \dots, f$ and $m$ shifts
   $X^{m - 1} g, \dots, g$ in descending degree order $m + n - 1, \dots, 0$; more generally,
   `Polynomial.descSubresultantMatrix f g m n j` is the $(m + n - j) \times (m + n - 2j)$
   descending subresultant matrix, `Polynomial.descSubresultantMinorMatrix` extracts its square
   minors via `Polynomial.descSubresultantRowIndex`, and `Polynomial.descSubresultantPoly`
   assembles the $j$-th descending subresultant polynomial, with full specialization and scalar
   homogeneity APIs.
2. **Exact bridge to Layer 2 subresultants and Layer 1 resultant**: reversing both rows and
   columns by `Fin.revPerm` identifies `Polynomial.subresultantCoeffMatrix` entry-for-entry with
   `Polynomial.descSubresultantMinorMatrix`
   (`Polynomial.subresultantCoeffMatrix_eq_submatrix_descSubresultantMinorMatrix`).
   Since conjugation by `Fin.revPerm` preserves determinants with sign $+1$, the minors,
   subresultant polynomials (for $j < \min(m, n)$), and Sylvester determinant match
   `Polynomial.subresultantCoeff`, `Polynomial.subresultant`, and `Polynomial.resultant` on the
   nose (`Polynomial.det_descSubresultantMinorMatrix_eq_subresultantCoeff`,
   `Polynomial.descSubresultantPoly_eq_subresultant`,
   `Polynomial.det_descSylvesterMatrix_eq_resultant`), transferring the GCD degree nonvanishing
   and below-GCD vanishing criteria (`Polynomial.coeff_descSubresultantPoly_natDegree_gcd_ne_zero`,
   `Polynomial.descSubresultantPoly_eq_zero_of_lt_natDegree_gcd`).
3. **Canonical polynomial remainder sequences**: `Polynomial.IsRemainderSeq` and
   `Polynomial.IsCompleteRemainderSeq` encode pseudo-remainder sequences on `List R[X]` governed
   by nonzero scalar rules `List (R × R)` over any semiring `R`. Over an integral domain `R` with
   fraction field `FractionRing R`, common divisors are invariant along every step, the GCD of
   the initial pair is associated to the GCD of the final pair
   (`Polynomial.IsRemainderSeq.associated_gcd_first_last`), the last entry is associated to the
   GCD iff it divides the penultimate entry
   (`Polynomial.IsRemainderSeq.associated_last_gcd_iff_dvd_penult`), and complete sequences certify
   coprimality over `FractionRing R` (`Polynomial.IsCompleteRemainderSeq.associated_gcd_one`),
   together with positive and negative witnesses on `ℤ[X]`.

## Main declarations

- `Polynomial.descSylvesterMatrix`, `Polynomial.descSylvesterMatrix_def`,
  `Polynomial.descSylvesterMatrix_apply`, `Polynomial.descSylvesterMatrix_map`.
- `Polynomial.descSubresultantMatrix`, `Polynomial.descSubresultantMatrix_def`,
  `Polynomial.descSubresultantMatrix_apply`, `Polynomial.descSubresultantMatrix_zero`,
  `Polynomial.descSubresultantMatrix_map`.
- `Polynomial.descSubresultantRowIndex`, `Polynomial.descSubresultantMinorMatrix`,
  `Polynomial.det_descSubresultantMinorMatrix_map`,
  `Polynomial.det_descSubresultantMinorMatrix_C_mul_left`,
  `Polynomial.det_descSubresultantMinorMatrix_C_mul_right`,
  `Polynomial.det_descSubresultantMinorMatrix_C_mul`.
- `Polynomial.descSubresultantPoly`, `Polynomial.coeff_descSubresultantPoly`,
  `Polynomial.natDegree_descSubresultantPoly_le`, `Polynomial.descSubresultantPoly_map`,
  `Polynomial.descSubresultantPoly_C_mul_left`, `Polynomial.descSubresultantPoly_C_mul_right`,
  `Polynomial.descSubresultantPoly_C_mul`.
- `Polynomial.subresultantCoeffMatrix_eq_submatrix_descSubresultantMinorMatrix`,
  `Polynomial.det_descSubresultantMinorMatrix_eq_subresultantCoeff`,
  `Polynomial.det_descSubresultantMinorMatrix_self_eq_psc`,
  `Polynomial.descSubresultantPoly_eq_subresultant`,
  `Polynomial.det_descSylvesterMatrix_eq_resultant`,
  `Polynomial.descSubresultantPoly_eq_zero_of_lt_natDegree_commonDivisor`,
  `Polynomial.coeff_descSubresultantPoly_natDegree_gcd_ne_zero`,
  `Polynomial.descSubresultantPoly_eq_zero_of_lt_natDegree_gcd`.
- `Polynomial.IsRemainderSeq`, `Polynomial.IsCompleteRemainderSeq`,
  `Polynomial.IsRemainderSeq.common_dvd_step_iff`,
  `Polynomial.IsRemainderSeq.common_dvd_first_second_iff_penult_last`,
  `Polynomial.IsRemainderSeq.associated_gcd_first_last`,
  `Polynomial.IsRemainderSeq.associated_last_gcd_iff_dvd_penult`,
  `Polynomial.IsCompleteRemainderSeq.associated_gcd_one`,
  `Polynomial.exists_isCompleteRemainderSeq_int`, `Polynomial.exists_not_isRemainderSeq_int`.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace Polynomial

/-! ### Part A: Descending Sylvester and Rectangular Subresultant Matrices -/

section DescMatrixSemiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The `(m + n) × (m + n)` descending-degree Sylvester matrix of `f` and `g` with formal degree
bounds `m` and `n`. The first `n` columns record coefficients of `X^(n - 1 - c) * f` and the
remaining `m` columns record coefficients of `X^(m - 1 - c') * g`, with rows ordered by
descending degree `m + n - 1, ..., 0`. -/
def descSylvesterMatrix (f g : R[X]) (m n : ℕ) : Matrix (Fin (m + n)) (Fin (m + n)) R :=
  Matrix.of fun (r c : Fin (m + n)) ↦
    if (c : ℕ) < n then
      if (c : ℕ) ≤ r ∧ (r : ℕ) ≤ (c : ℕ) + m then f.coeff (m + (c : ℕ) - r) else 0
    else
      let c' := (c : ℕ) - n
      if c' ≤ r ∧ (r : ℕ) ≤ c' + n then g.coeff (n + c' - r) else 0

/-- Definitional unfolding of `Polynomial.descSylvesterMatrix`. -/
theorem descSylvesterMatrix_def (f g : R[X]) (m n : ℕ) :
    descSylvesterMatrix f g m n =
      Matrix.of fun (r c : Fin (m + n)) ↦
        if (c : ℕ) < n then
          if (c : ℕ) ≤ r ∧ (r : ℕ) ≤ (c : ℕ) + m then f.coeff (m + (c : ℕ) - r) else 0
        else
          let c' := (c : ℕ) - n
          if c' ≤ r ∧ (r : ℕ) ≤ c' + n then g.coeff (n + c' - r) else 0 := rfl

@[simp, grind =]
theorem descSylvesterMatrix_apply (f g : R[X]) (m n : ℕ) (r c : Fin (m + n)) :
    descSylvesterMatrix f g m n r c =
      if (c : ℕ) < n then
        if (c : ℕ) ≤ r ∧ (r : ℕ) ≤ (c : ℕ) + m then f.coeff (m + (c : ℕ) - r) else 0
      else
        let c' := (c : ℕ) - n
        if c' ≤ r ∧ (r : ℕ) ≤ c' + n then g.coeff (n + c' - r) else 0 := rfl

theorem descSylvesterMatrix_left_col_apply (f g : R[X]) (m n : ℕ) (r c : Fin (m + n))
    (hc : (c : ℕ) < n) :
    descSylvesterMatrix f g m n r c =
      if (c : ℕ) ≤ r ∧ (r : ℕ) ≤ (c : ℕ) + m then f.coeff (m + (c : ℕ) - r) else 0 := by
  simp [hc]

theorem descSylvesterMatrix_right_col_apply (f g : R[X]) (m n : ℕ) (r c : Fin (m + n))
    (hc : n ≤ (c : ℕ)) :
    descSylvesterMatrix f g m n r c =
      if (c : ℕ) - n ≤ r ∧ (r : ℕ) ≤ (c : ℕ) - n + n then
        g.coeff (n + ((c : ℕ) - n) - r)
      else 0 := by
  simp [Nat.not_lt.mpr hc]

/-- Mapping polynomial coefficients maps every entry of `Polynomial.descSylvesterMatrix`. -/
@[simp]
theorem descSylvesterMatrix_map (φ : R →+* S) (f g : R[X]) (m n : ℕ) :
    descSylvesterMatrix (f.map φ) (g.map φ) m n = φ.mapMatrix (descSylvesterMatrix f g m n) := by
  ext r c
  simp only [descSylvesterMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

/-- The `(m + n - j) × (m + n - 2 * j)` descending-degree rectangular subresultant matrix of
`f` and `g` at index `j` and formal degree bounds `m` and `n`. The first `n - j` columns hold
shifted coefficients of `f` and the remaining `m - j` columns hold shifted coefficients of `g`
in descending degree order `m + n - j - 1, ..., 0`. -/
def descSubresultantMatrix (f g : R[X]) (m n j : ℕ) :
    Matrix (Fin (m + n - j)) (Fin (m + n - 2 * j)) R :=
  Matrix.of fun (r : Fin (m + n - j)) (c : Fin (m + n - 2 * j)) ↦
    if (c : ℕ) < n - j then
      if (c : ℕ) ≤ r ∧ (r : ℕ) ≤ (c : ℕ) + m then f.coeff (m + (c : ℕ) - r) else 0
    else
      let c' := (c : ℕ) - (n - j)
      if c' < m - j ∧ c' ≤ r ∧ (r : ℕ) ≤ c' + n then g.coeff (n + c' - r) else 0

/-- Definitional unfolding of `Polynomial.descSubresultantMatrix`. -/
theorem descSubresultantMatrix_def (f g : R[X]) (m n j : ℕ) :
    descSubresultantMatrix f g m n j =
      Matrix.of fun (r : Fin (m + n - j)) (c : Fin (m + n - 2 * j)) ↦
        if (c : ℕ) < n - j then
          if (c : ℕ) ≤ r ∧ (r : ℕ) ≤ (c : ℕ) + m then f.coeff (m + (c : ℕ) - r) else 0
        else
          let c' := (c : ℕ) - (n - j)
          if c' < m - j ∧ c' ≤ r ∧ (r : ℕ) ≤ c' + n then g.coeff (n + c' - r) else 0 := rfl

@[simp, grind =]
theorem descSubresultantMatrix_apply (f g : R[X]) (m n j : ℕ)
    (r : Fin (m + n - j)) (c : Fin (m + n - 2 * j)) :
    descSubresultantMatrix f g m n j r c =
      if (c : ℕ) < n - j then
        if (c : ℕ) ≤ r ∧ (r : ℕ) ≤ (c : ℕ) + m then f.coeff (m + (c : ℕ) - r) else 0
      else
        let c' := (c : ℕ) - (n - j)
        if c' < m - j ∧ c' ≤ r ∧ (r : ℕ) ≤ c' + n then g.coeff (n + c' - r) else 0 := rfl

theorem descSubresultantMatrix_left_col_apply (f g : R[X]) (m n j : ℕ)
    (r : Fin (m + n - j)) (c : Fin (m + n - 2 * j)) (hc : (c : ℕ) < n - j) :
    descSubresultantMatrix f g m n j r c =
      if (c : ℕ) ≤ r ∧ (r : ℕ) ≤ (c : ℕ) + m then f.coeff (m + (c : ℕ) - r) else 0 := by
  simp [hc]

theorem descSubresultantMatrix_right_col_apply (f g : R[X]) (m n j : ℕ)
    (r : Fin (m + n - j)) (c : Fin (m + n - 2 * j)) (hc : n - j ≤ (c : ℕ)) :
    descSubresultantMatrix f g m n j r c =
      if (c : ℕ) - (n - j) < m - j ∧ (c : ℕ) - (n - j) ≤ r ∧
          (r : ℕ) ≤ (c : ℕ) - (n - j) + n then
        g.coeff (n + ((c : ℕ) - (n - j)) - r)
      else 0 := by
  simp [Nat.not_lt.mpr hc]

/-- At index `0`, the descending subresultant matrix coincides with the descending Sylvester
matrix. -/
@[simp]
theorem descSubresultantMatrix_zero (f g : R[X]) (m n : ℕ) :
    descSubresultantMatrix f g m n 0 = descSylvesterMatrix f g m n := by
  ext r c
  simp only [descSubresultantMatrix_apply, descSylvesterMatrix_apply, Nat.sub_zero]
  by_cases hc : (c : ℕ) < n
  · simp [hc]
  · have hcm : (c : ℕ) - n < m := by have := c.isLt; omega
    simp [hc, hcm]

/-- Mapping polynomial coefficients maps every entry of `Polynomial.descSubresultantMatrix`. -/
@[simp]
theorem descSubresultantMatrix_map (φ : R →+* S) (f g : R[X]) (m n j : ℕ) :
    descSubresultantMatrix (f.map φ) (g.map φ) m n j =
      (descSubresultantMatrix f g m n j).map φ := by
  ext r c
  simp only [descSubresultantMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

/-- Row-selection map extracting the square `(m + n - 2 * j) × (m + n - 2 * j)` minor of
`descSubresultantMatrix f g m n j` for degree `τ`: it keeps the first `m + n - 2 * j - 1` rows
unchanged and maps the last row to `m + n - j - 1 - τ`. -/
def descSubresultantRowIndex (m n j τ : ℕ) (r : Fin (m + n - 2 * j)) : Fin (m + n - j) :=
  if h : (r : ℕ) + 1 < m + n - 2 * j then
    ⟨r, by omega⟩
  else
    ⟨m + n - j - 1 - τ, by omega⟩

/-- Definitional unfolding of `Polynomial.descSubresultantRowIndex`. -/
theorem descSubresultantRowIndex_def (m n j τ : ℕ) (r : Fin (m + n - 2 * j)) :
    descSubresultantRowIndex m n j τ r =
      if h : (r : ℕ) + 1 < m + n - 2 * j then ⟨r, by omega⟩
      else ⟨m + n - j - 1 - τ, by omega⟩ := rfl

@[simp, grind =]
theorem val_descSubresultantRowIndex (m n j τ : ℕ) (r : Fin (m + n - 2 * j)) :
    (descSubresultantRowIndex m n j τ r : ℕ) =
      if (r : ℕ) + 1 < m + n - 2 * j then (r : ℕ) else m + n - j - 1 - τ := by
  rw [descSubresultantRowIndex_def]
  split_ifs <;> rfl

/-- The square `(m + n - 2 * j) × (m + n - 2 * j)` subresultant minor matrix obtained from
`descSubresultantMatrix f g m n j` by selecting rows via `descSubresultantRowIndex m n j τ`. -/
def descSubresultantMinorMatrix (f g : R[X]) (m n j τ : ℕ) :
    Matrix (Fin (m + n - 2 * j)) (Fin (m + n - 2 * j)) R :=
  (descSubresultantMatrix f g m n j).submatrix (descSubresultantRowIndex m n j τ) id

/-- Definitional unfolding of `Polynomial.descSubresultantMinorMatrix`. -/
theorem descSubresultantMinorMatrix_def (f g : R[X]) (m n j τ : ℕ) :
    descSubresultantMinorMatrix f g m n j τ =
      (descSubresultantMatrix f g m n j).submatrix (descSubresultantRowIndex m n j τ) id := rfl

@[grind =]
theorem descSubresultantMinorMatrix_apply (f g : R[X]) (m n j τ : ℕ)
    (r c : Fin (m + n - 2 * j)) :
    descSubresultantMinorMatrix f g m n j τ r c =
      descSubresultantMatrix f g m n j (descSubresultantRowIndex m n j τ r) c := rfl

/-- At `j = 0` and `τ = 0`, the descending subresultant minor matrix is the descending Sylvester
matrix. -/
@[simp]
theorem descSubresultantMinorMatrix_zero (f g : R[X]) (m n : ℕ) :
    descSubresultantMinorMatrix f g m n 0 0 = descSylvesterMatrix f g m n := by
  ext r c
  rw [descSubresultantMinorMatrix_apply, descSubresultantMatrix_zero]
  have hr : descSubresultantRowIndex m n 0 0 r = r := by
    apply Fin.ext
    rw [val_descSubresultantRowIndex]
    split_ifs <;> omega
  rw [hr]

/-- Mapping polynomial coefficients maps every entry of
`Polynomial.descSubresultantMinorMatrix`. -/
@[simp]
theorem descSubresultantMinorMatrix_map (φ : R →+* S) (f g : R[X]) (m n j τ : ℕ) :
    descSubresultantMinorMatrix (f.map φ) (g.map φ) m n j τ =
      φ.mapMatrix (descSubresultantMinorMatrix f g m n j τ) := by
  ext r c
  rw [descSubresultantMinorMatrix_apply, descSubresultantMatrix_map, Matrix.map_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, descSubresultantMinorMatrix_apply]

end DescMatrixSemiring

section DescMatrixCommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Mapping polynomial coefficients commutes with the determinant of every descending subresultant
minor matrix. -/
theorem det_descSubresultantMinorMatrix_map (φ : R →+* S) (f g : R[X]) (m n j τ : ℕ) :
    (descSubresultantMinorMatrix (f.map φ) (g.map φ) m n j τ).det =
      φ (descSubresultantMinorMatrix f g m n j τ).det := by
  rw [descSubresultantMinorMatrix_map, RingHom.map_det]

/-- Scaling the left polynomial `f` by `C r` scales the determinant of the `j`-th descending
subresultant minor matrix by `r ^ (n - j)` whenever `j ≤ m`. -/
theorem det_descSubresultantMinorMatrix_C_mul_left (f g : R[X]) (r : R) {m n j : ℕ} (hj : j ≤ m)
    (τ : ℕ) :
    (descSubresultantMinorMatrix (C r * f) g m n j τ).det =
      r ^ (n - j) * (descSubresultantMinorMatrix f g m n j τ).det := by
  have hmat : descSubresultantMinorMatrix (C r * f) g m n j τ =
      Matrix.of fun (i c : Fin (m + n - 2 * j)) ↦
        (if (c : ℕ) < n - j then r else 1) * descSubresultantMinorMatrix f g m n j τ i c := by
    ext i c
    simp only [descSubresultantMinorMatrix_apply, descSubresultantMatrix_apply, Matrix.of_apply]
    split_ifs <;> simp [coeff_C_mul]
  have hcard : (Finset.univ.filter fun c : Fin (m + n - 2 * j) ↦ (c : ℕ) < n - j).card = n - j := by
    rw [Fin.card_filter_val_lt]
    omega
  rw [hmat, Matrix.det_mul_row, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
    mul_one, hcard]

/-- Scaling the right polynomial `g` by `C r` scales the determinant of the `j`-th descending
subresultant minor matrix by `r ^ (m - j)` whenever `j ≤ n`. -/
theorem det_descSubresultantMinorMatrix_C_mul_right (f g : R[X]) (r : R) {m n j : ℕ} (hj : j ≤ n)
    (τ : ℕ) :
    (descSubresultantMinorMatrix f (C r * g) m n j τ).det =
      r ^ (m - j) * (descSubresultantMinorMatrix f g m n j τ).det := by
  have hmat : descSubresultantMinorMatrix f (C r * g) m n j τ =
      Matrix.of fun (i c : Fin (m + n - 2 * j)) ↦
        (if (c : ℕ) < n - j then 1 else r) * descSubresultantMinorMatrix f g m n j τ i c := by
    ext i c
    simp only [descSubresultantMinorMatrix_apply, descSubresultantMatrix_apply, Matrix.of_apply]
    split_ifs <;> simp [coeff_C_mul]
  have hlt : (Finset.univ.filter fun c : Fin (m + n - 2 * j) ↦ (c : ℕ) < n - j).card =
      min (m + n - 2 * j) (n - j) := Fin.card_filter_val_lt
  have hge : (Finset.univ.filter fun c : Fin (m + n - 2 * j) ↦ ¬ (c : ℕ) < n - j).card =
      m - j := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (m + n - 2 * j)))) (p := fun c ↦ (c : ℕ) < n - j)
    rw [Finset.card_univ, Fintype.card_fin, hlt] at hsum
    omega
  rw [hmat, Matrix.det_mul_row, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const,
    one_mul, hge]

/-- Scaling both `f` and `g` by `C r` scales the determinant of the `j`-th descending subresultant
minor matrix by `r ^ (m + n - 2 * j)`. -/
theorem det_descSubresultantMinorMatrix_C_mul (f g : R[X]) (r : R) (m n j τ : ℕ) :
    (descSubresultantMinorMatrix (C r * f) (C r * g) m n j τ).det =
      r ^ (m + n - 2 * j) * (descSubresultantMinorMatrix f g m n j τ).det := by
  have hmat : descSubresultantMinorMatrix (C r * f) (C r * g) m n j τ =
      r • descSubresultantMinorMatrix f g m n j τ := by
    ext i c
    simp only [descSubresultantMinorMatrix_apply, descSubresultantMatrix_apply, Matrix.smul_apply,
      smul_eq_mul]
    split_ifs <;> simp [coeff_C_mul]
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

/-- The `j`-th descending-degree subresultant polynomial of `f` and `g` with formal degree bounds
`m` and `n`, whose coefficient of `X^τ` (`0 ≤ τ ≤ j`) is the determinant of
`descSubresultantMinorMatrix f g m n j τ`. -/
noncomputable def descSubresultantPoly (f g : R[X]) (m n j : ℕ) : R[X] :=
  ∑ τ ∈ Finset.range (j + 1), monomial τ (descSubresultantMinorMatrix f g m n j τ).det

/-- Definitional unfolding of `Polynomial.descSubresultantPoly`. -/
theorem descSubresultantPoly_def (f g : R[X]) (m n j : ℕ) :
    descSubresultantPoly f g m n j =
      ∑ τ ∈ Finset.range (j + 1), monomial τ (descSubresultantMinorMatrix f g m n j τ).det := rfl

@[simp, grind =]
theorem coeff_descSubresultantPoly (f g : R[X]) (m n j τ : ℕ) :
    (descSubresultantPoly f g m n j).coeff τ =
      if τ ≤ j then (descSubresultantMinorMatrix f g m n j τ).det else 0 := by
  rw [descSubresultantPoly_def, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  simp

/-- The `j`-th descending subresultant polynomial has natural degree at most `j`. -/
theorem natDegree_descSubresultantPoly_le (f g : R[X]) (m n j : ℕ) :
    (descSubresultantPoly f g m n j).natDegree ≤ j := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_descSubresultantPoly, ite_eq_right (Nat.not_le.mpr hk)]

/-- Mapping coefficients commutes with `Polynomial.descSubresultantPoly` at fixed formal bounds. -/
@[simp]
theorem descSubresultantPoly_map (φ : R →+* S) (f g : R[X]) (m n j : ℕ) :
    descSubresultantPoly (f.map φ) (g.map φ) m n j = (descSubresultantPoly f g m n j).map φ := by
  ext τ
  rw [coeff_descSubresultantPoly, coeff_map, coeff_descSubresultantPoly]
  split_ifs
  · exact det_descSubresultantMinorMatrix_map φ f g m n j τ
  · exact (map_zero φ).symm

/-- Scaling `f` by `C r` scales `descSubresultantPoly f g m n j` by `C (r ^ (n - j))` whenever
`j ≤ m`. -/
theorem descSubresultantPoly_C_mul_left (f g : R[X]) (r : R) {m n j : ℕ} (hj : j ≤ m) :
    descSubresultantPoly (C r * f) g m n j = C (r ^ (n - j)) * descSubresultantPoly f g m n j := by
  ext τ
  rw [coeff_descSubresultantPoly, coeff_C_mul, coeff_descSubresultantPoly]
  split_ifs
  · exact det_descSubresultantMinorMatrix_C_mul_left f g r hj τ
  · simp

/-- Scaling `g` by `C r` scales `descSubresultantPoly f g m n j` by `C (r ^ (m - j))` whenever
`j ≤ n`. -/
theorem descSubresultantPoly_C_mul_right (f g : R[X]) (r : R) {m n j : ℕ} (hj : j ≤ n) :
    descSubresultantPoly f (C r * g) m n j = C (r ^ (m - j)) * descSubresultantPoly f g m n j := by
  ext τ
  rw [coeff_descSubresultantPoly, coeff_C_mul, coeff_descSubresultantPoly]
  split_ifs
  · exact det_descSubresultantMinorMatrix_C_mul_right f g r hj τ
  · simp

/-- Scaling both `f` and `g` by `C r` scales `descSubresultantPoly f g m n j` by
`C (r ^ (m + n - 2 * j))`. -/
theorem descSubresultantPoly_C_mul (f g : R[X]) (r : R) (m n j : ℕ) :
    descSubresultantPoly (C r * f) (C r * g) m n j =
      C (r ^ (m + n - 2 * j)) * descSubresultantPoly f g m n j := by
  ext τ
  rw [coeff_descSubresultantPoly, coeff_C_mul, coeff_descSubresultantPoly]
  split_ifs
  · exact det_descSubresultantMinorMatrix_C_mul f g r m n j τ
  · simp

end DescMatrixCommRing

/-! ### Part B: Exact Bridge to Layer 2 Subresultants and Layer 1 Resultant -/

section Bridge

/-- Reversing both rows and columns via `Fin.revPerm` identifies
`Polynomial.subresultantCoeffMatrix` entry-for-entry with `Polynomial.descSubresultantMinorMatrix`
whenever `j ≤ min m n` and `τ ≤ j`. -/
theorem subresultantCoeffMatrix_eq_submatrix_descSubresultantMinorMatrix {R : Type*} [Semiring R]
    (f g : R[X]) {m n j τ : ℕ} (hj : j ≤ min m n) (hτ : τ ≤ j) :
    subresultantCoeffMatrix f g m n j τ =
      (descSubresultantMinorMatrix f g m n j τ).submatrix
        (Fin.revPerm.trans (finCongr (by omega : (m - j) + (n - j) = m + n - 2 * j)))
        (Fin.revPerm.trans (finCongr (by omega : (m - j) + (n - j) = m + n - 2 * j))) := by
  have hjm : j ≤ m := le_trans hj (min_le_left m n)
  have hjn : j ≤ n := le_trans hj (min_le_right m n)
  ext i l
  have hi_lt : (i : ℕ) < (m - j) + (n - j) := i.isLt
  have hi_pos : 0 < m + n - 2 * j := by omega
  let e : Fin ((m - j) + (n - j)) ≃ Fin (m + n - 2 * j) :=
    Fin.revPerm.trans (finCongr (by omega : (m - j) + (n - j) = m + n - 2 * j))
  set d := if (i : ℕ) = 0 then τ else (i : ℕ) + j
  have hd_le : d ≤ m + n - j - 1 := by
    dsimp only [d]
    split_ifs <;> omega
  have hrow : (descSubresultantRowIndex m n j τ (e i) : ℕ) = m + n - j - 1 - d := by
    rw [val_descSubresultantRowIndex]
    simp only [e, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast, Fin.val_rev]
    dsimp only [d]
    split_ifs <;> omega
  rw [Matrix.submatrix_apply, descSubresultantMinorMatrix_apply]
  induction l using Fin.addCases with
  | left l₁ =>
    have hl₁ : (l₁ : ℕ) < m - j := l₁.isLt
    have hcol : (e (Fin.castAdd (n - j) l₁) : ℕ) = (n - j) + (m - j - 1 - (l₁ : ℕ)) := by
      simp only [e, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast, Fin.val_rev,
        Fin.val_castAdd]
      omega
    have hc : n - j ≤ (e (Fin.castAdd (n - j) l₁) : ℕ) := by omega
    rw [subresultantCoeffMatrix_castAdd]
    change (if (l₁ : ℕ) ≤ d ∧ d ≤ (l₁ : ℕ) + n then g.coeff (d - (l₁ : ℕ)) else 0) =
      descSubresultantMatrix f g m n j (descSubresultantRowIndex m n j τ (e i))
        (e (Fin.castAdd (n - j) l₁))
    rw [descSubresultantMatrix_right_col_apply f g m n j _ _ hc, hrow, hcol]
    have hcond : (l₁ : ℕ) ≤ d ∧ d ≤ (l₁ : ℕ) + n ↔
        (n - j + (m - j - 1 - (l₁ : ℕ)) - (n - j) < m - j ∧
          n - j + (m - j - 1 - (l₁ : ℕ)) - (n - j) ≤ m + n - j - 1 - d ∧
          m + n - j - 1 - d ≤ n - j + (m - j - 1 - (l₁ : ℕ)) - (n - j) + n) := by
      omega
    by_cases h1 : (l₁ : ℕ) ≤ d ∧ d ≤ (l₁ : ℕ) + n
    · rw [ite_eq_left h1, ite_eq_left (hcond.mp h1)]
      congr 1; omega
    · rw [ite_eq_right h1, ite_eq_right (mt hcond.mpr h1)]
  | right l₂ =>
    have hl₂ : (l₂ : ℕ) < n - j := l₂.isLt
    have hcol : (e (Fin.natAdd (m - j) l₂) : ℕ) = n - j - 1 - (l₂ : ℕ) := by
      simp only [e, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast, Fin.val_rev,
        Fin.val_natAdd]
      omega
    have hc : (e (Fin.natAdd (m - j) l₂) : ℕ) < n - j := by omega
    rw [subresultantCoeffMatrix_natAdd]
    change (if (l₂ : ℕ) ≤ d ∧ d ≤ (l₂ : ℕ) + m then f.coeff (d - (l₂ : ℕ)) else 0) =
      descSubresultantMatrix f g m n j (descSubresultantRowIndex m n j τ (e i))
        (e (Fin.natAdd (m - j) l₂))
    rw [descSubresultantMatrix_left_col_apply f g m n j _ _ hc, hrow, hcol]
    have hcond : (l₂ : ℕ) ≤ d ∧ d ≤ (l₂ : ℕ) + m ↔
        (n - j - 1 - (l₂ : ℕ) ≤ m + n - j - 1 - d ∧
          m + n - j - 1 - d ≤ n - j - 1 - (l₂ : ℕ) + m) := by
      omega
    by_cases h1 : (l₂ : ℕ) ≤ d ∧ d ≤ (l₂ : ℕ) + m
    · rw [ite_eq_left h1, ite_eq_left (hcond.mp h1)]
      congr 1; omega
    · rw [ite_eq_right h1, ite_eq_right (mt hcond.mpr h1)]

/-- Because row reversal and column reversal use the same permutation `Fin.revPerm`, the
determinant of `descSubresultantMinorMatrix f g m n j τ` equals `subresultantCoeff f g m n j τ`
with sign `+1` whenever `j ≤ min m n` and `τ ≤ j`. -/
theorem det_descSubresultantMinorMatrix_eq_subresultantCoeff {R : Type*} [CommRing R]
    (f g : R[X]) {m n j τ : ℕ} (hj : j ≤ min m n) (hτ : τ ≤ j) :
    (descSubresultantMinorMatrix f g m n j τ).det = subresultantCoeff f g m n j τ := by
  rw [subresultantCoeff_def,
    subresultantCoeffMatrix_eq_submatrix_descSubresultantMinorMatrix f g hj hτ,
    Matrix.det_submatrix_equiv_self]

/-- At `τ = j` with `j ≤ min m n`, the determinant of `descSubresultantMinorMatrix` equals the
principal subresultant coefficient `Polynomial.psc`. -/
theorem det_descSubresultantMinorMatrix_self_eq_psc {R : Type*} [CommRing R]
    (f g : R[X]) {m n j : ℕ} (hj : j ≤ min m n) :
    (descSubresultantMinorMatrix f g m n j j).det = psc f g m n j := by
  rw [det_descSubresultantMinorMatrix_eq_subresultantCoeff f g hj le_rfl, subresultantCoeff_self]

/-- For every strict index `j < min m n`, the descending subresultant polynomial coincides with
`TauCeti`'s fixed-bound `Polynomial.subresultant`. -/
theorem descSubresultantPoly_eq_subresultant {R : Type*} [CommRing R]
    (f g : R[X]) {m n j : ℕ} (hj : j < min m n) :
    descSubresultantPoly f g m n j = subresultant f g m n j := by
  ext τ
  rw [coeff_descSubresultantPoly, coeff_subresultant]
  by_cases hτ : τ ≤ j
  · simp only [hτ, hj, and_self, ↓reduceIte]
    exact det_descSubresultantMinorMatrix_eq_subresultantCoeff f g hj.le hτ
  · simp [hτ]

/-- The determinant of the descending Sylvester matrix equals Mathlib's `Polynomial.resultant`. -/
theorem det_descSylvesterMatrix_eq_resultant {R : Type*} [CommRing R]
    (f g : R[X]) (m n : ℕ) :
    (descSylvesterMatrix f g m n).det = Polynomial.resultant f g m n := by
  rw [← descSubresultantMinorMatrix_zero,
    det_descSubresultantMinorMatrix_self_eq_psc f g (Nat.zero_le _), psc_zero]

/-- Over an integral domain, every descending subresultant polynomial at a strict index
`j < min m n` below the degree of a common divisor vanishes. -/
theorem descSubresultantPoly_eq_zero_of_lt_natDegree_commonDivisor {R : Type*} [CommRing R]
    [IsDomain R] {f g d : R[X]} {m n j : ℕ} (hm : f.natDegree ≤ m) (hn : g.natDegree ≤ n)
    (hj : j < min m n) (hdf : d ∣ f) (hdg : d ∣ g) (hjd : j < d.natDegree) :
    descSubresultantPoly f g m n j = 0 := by
  rw [descSubresultantPoly_eq_subresultant f g hj]
  exact subresultant_eq_zero_of_lt_natDegree_commonDivisor hm hn hdf hdg hjd

/-- Over a field, for nonzero polynomials `f` and `g` with `f.natDegree = m` and
`g.natDegree ≤ n`, the degree-`d` coefficient of the `d`-th descending subresultant polynomial
is nonzero at `d = (EuclideanDomain.gcd f g).natDegree`. -/
theorem coeff_descSubresultantPoly_natDegree_gcd_ne_zero {K : Type*} [Field K] [DecidableEq K]
    {f g : K[X]} {m n : ℕ} (hf : f ≠ 0) (hg : g ≠ 0) (hm : f.natDegree = m)
    (hn : g.natDegree ≤ n) :
    (descSubresultantPoly f g m n (EuclideanDomain.gcd f g).natDegree).coeff
      (EuclideanDomain.gcd f g).natDegree ≠ 0 := by
  have hd_min : (EuclideanDomain.gcd f g).natDegree ≤ min m n :=
    le_min (hm ▸ natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left f g) hf)
      ((natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right f g) hg).trans hn)
  rw [coeff_descSubresultantPoly, ite_eq_left le_rfl,
    det_descSubresultantMinorMatrix_self_eq_psc f g hd_min]
  exact psc_natDegree_gcd_ne_zero hf hm hn

/-- Over a field, for nonzero polynomials `f` and `g` with `f.natDegree ≤ m` and
`g.natDegree ≤ n`, every descending subresultant polynomial at an index strictly below
`(EuclideanDomain.gcd f g).natDegree` vanishes. -/
theorem descSubresultantPoly_eq_zero_of_lt_natDegree_gcd {K : Type*} [Field K] [DecidableEq K]
    {f g : K[X]} {m n j : ℕ} (hf : f ≠ 0) (hg : g ≠ 0) (hm : f.natDegree ≤ m)
    (hn : g.natDegree ≤ n) (hj : j < (EuclideanDomain.gcd f g).natDegree) :
    descSubresultantPoly f g m n j = 0 := by
  have hd_min : (EuclideanDomain.gcd f g).natDegree ≤ min m n :=
    le_min ((natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left f g) hf).trans hm)
      ((natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right f g) hg).trans hn)
  exact descSubresultantPoly_eq_zero_of_lt_natDegree_commonDivisor hm hn (hj.trans_le hd_min)
    (EuclideanDomain.gcd_dvd_left f g) (EuclideanDomain.gcd_dvd_right f g) hj

end Bridge

/-! ### Part C: Canonical Polynomial Remainder Sequences (PRSs) -/

section RemainderSeqSemiring

variable {R : Type*} [Semiring R]

/-- A list `P : List R[X]` together with scalar-pair rules `rule : List (R × R)` is a *polynomial
remainder sequence* (PRS) for `(f, g)` if `P` has length at least `2` with `rule.length + 2 =
P.length`, begins with `P[0]? = some f` and `P[1]? = some g`, consists of nonzero polynomials of
strictly decreasing natural degrees, and satisfies `C α_k * P[k] = q * P[k + 1] + C β_k * P[k + 2]`
with nonzero scalars `α_k, β_k` at every step `k`. -/
def IsRemainderSeq (f g : R[X]) (P : List R[X]) (rule : List (R × R)) : Prop :=
  2 ≤ P.length ∧ rule.length + 2 = P.length ∧
    P[0]? = some f ∧ P[1]? = some g ∧
    (∀ p ∈ P, p ≠ 0) ∧
    (∀ (i : ℕ) (hi : i + 1 < P.length), P[i + 1].natDegree < P[i].natDegree) ∧
    (∀ (k : ℕ) (hk : k < rule.length) (hP : k + 2 < P.length),
      (rule[k]).1 ≠ 0 ∧ (rule[k]).2 ≠ 0 ∧
        ∃ q : R[X], C (rule[k]).1 * P[k] = q * P[k + 1] + C (rule[k]).2 * P[k + 2])

/-- Definitional unfolding of `Polynomial.IsRemainderSeq`. -/
theorem isRemainderSeq_def (f g : R[X]) (P : List R[X]) (rule : List (R × R)) :
    IsRemainderSeq f g P rule =
      (2 ≤ P.length ∧ rule.length + 2 = P.length ∧
        P[0]? = some f ∧ P[1]? = some g ∧
        (∀ p ∈ P, p ≠ 0) ∧
        (∀ (i : ℕ) (hi : i + 1 < P.length), P[i + 1].natDegree < P[i].natDegree) ∧
        (∀ (k : ℕ) (hk : k < rule.length) (hP : k + 2 < P.length),
          (rule[k]).1 ≠ 0 ∧ (rule[k]).2 ≠ 0 ∧
            ∃ q : R[X], C (rule[k]).1 * P[k] = q * P[k + 1] + C (rule[k]).2 * P[k + 2])) := rfl

theorem isRemainderSeq_iff (f g : R[X]) (P : List R[X]) (rule : List (R × R)) :
    IsRemainderSeq f g P rule ↔
      2 ≤ P.length ∧ rule.length + 2 = P.length ∧
        P[0]? = some f ∧ P[1]? = some g ∧
        (∀ p ∈ P, p ≠ 0) ∧
        (∀ (i : ℕ) (hi : i + 1 < P.length), P[i + 1].natDegree < P[i].natDegree) ∧
        (∀ (k : ℕ) (hk : k < rule.length) (hP : k + 2 < P.length),
          (rule[k]).1 ≠ 0 ∧ (rule[k]).2 ≠ 0 ∧
            ∃ q : R[X], C (rule[k]).1 * P[k] = q * P[k + 1] + C (rule[k]).2 * P[k + 2]) :=
  Iff.rfl

/-- A polynomial remainder sequence is *complete* if its final entry has natural degree `0`. -/
def IsCompleteRemainderSeq (f g : R[X]) (P : List R[X]) (rule : List (R × R)) : Prop :=
  IsRemainderSeq f g P rule ∧ ∀ p ∈ P.getLast?, p.natDegree = 0

/-- Definitional unfolding of `Polynomial.IsCompleteRemainderSeq`. -/
theorem isCompleteRemainderSeq_def (f g : R[X]) (P : List R[X]) (rule : List (R × R)) :
    IsCompleteRemainderSeq f g P rule =
      (IsRemainderSeq f g P rule ∧ ∀ p ∈ P.getLast?, p.natDegree = 0) := rfl

theorem isCompleteRemainderSeq_iff (f g : R[X]) (P : List R[X]) (rule : List (R × R)) :
    IsCompleteRemainderSeq f g P rule ↔
      IsRemainderSeq f g P rule ∧ ∀ p ∈ P.getLast?, p.natDegree = 0 := Iff.rfl

namespace IsRemainderSeq

variable {f g : R[X]} {P : List R[X]} {rule : List (R × R)}

/-- Every polynomial remainder sequence has length at least `2`. -/
theorem two_le_length (h : IsRemainderSeq f g P rule) : 2 ≤ P.length := h.1

/-- The rule list has length two less than the polynomial sequence. -/
theorem length_rule (h : IsRemainderSeq f g P rule) : rule.length + 2 = P.length := h.2.1

/-- The `0`-th optional entry of a polynomial remainder sequence for `(f, g)` is `some f`. -/
theorem getElem?_zero (h : IsRemainderSeq f g P rule) : P[0]? = some f := h.2.2.1

/-- The `1`-st optional entry of a polynomial remainder sequence for `(f, g)` is `some g`. -/
theorem getElem?_one (h : IsRemainderSeq f g P rule) : P[1]? = some g := h.2.2.2.1

/-- Every entry of a polynomial remainder sequence is nonzero. -/
theorem ne_zero_of_mem (h : IsRemainderSeq f g P rule) {p : R[X]} (hp : p ∈ P) : p ≠ 0 :=
  h.2.2.2.2.1 p hp

/-- Consecutive entries of a polynomial remainder sequence have strictly decreasing degrees. -/
theorem natDegree_succ_lt (h : IsRemainderSeq f g P rule) {i : ℕ} (hi : i + 1 < P.length) :
    P[i + 1].natDegree < P[i].natDegree := h.2.2.2.2.2.1 i hi

/-- The `k`-th step of a polynomial remainder sequence gives nonzero scalars and a pseudo-division
identity linking `P[k]`, `P[k + 1]`, and `P[k + 2]`. -/
theorem step (h : IsRemainderSeq f g P rule) {k : ℕ} (hP : k + 2 < P.length) :
    (rule[k]'(by have := h.length_rule; omega)).1 ≠ 0 ∧
      (rule[k]'(by have := h.length_rule; omega)).2 ≠ 0 ∧
      ∃ q : R[X],
        C (rule[k]'(by have := h.length_rule; omega)).1 * P[k] =
          q * P[k + 1] + C (rule[k]'(by have := h.length_rule; omega)).2 * P[k + 2] :=
  h.2.2.2.2.2.2 k (by have := h.length_rule; omega) hP

/-- The `0`-th entry of a polynomial remainder sequence for `(f, g)` equals `f`. -/
theorem getElem_zero (h : IsRemainderSeq f g P rule) :
    P[0]'(by have := h.two_le_length; omega) = f := by
  have h0 : P[0]? = some (P[0]'(by have := h.two_le_length; omega)) :=
    List.getElem?_eq_getElem (by have := h.two_le_length; omega)
  exact Option.some.inj (h0.symm.trans h.getElem?_zero)

/-- The `1`-st entry of a polynomial remainder sequence for `(f, g)` equals `g`. -/
theorem getElem_one (h : IsRemainderSeq f g P rule) :
    P[1]'(by have := h.two_le_length; omega) = g := by
  have h1 : P[1]? = some (P[1]'(by have := h.two_le_length; omega)) :=
    List.getElem?_eq_getElem (by have := h.two_le_length; omega)
  exact Option.some.inj (h1.symm.trans h.getElem?_one)

/-- Natural degrees along a polynomial remainder sequence are strictly decreasing. -/
theorem natDegree_strictAnti (h : IsRemainderSeq f g P rule) {i j : ℕ} (hij : i < j)
    (hj : j < P.length) :
    P[j].natDegree < P[i].natDegree := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
    · exact h.natDegree_succ_lt hj
    · exact (h.natDegree_succ_lt hj).trans (ih hlt (by omega))

/-- In any polynomial remainder sequence for `(f, g)`, one has `g.natDegree < f.natDegree`. -/
theorem natDegree_second_lt_first (h : IsRemainderSeq f g P rule) :
    g.natDegree < f.natDegree := by
  have hlt := h.natDegree_succ_lt (i := 0) (by have := h.two_le_length; omega)
  simpa [h.getElem_zero, h.getElem_one] using hlt

end IsRemainderSeq

namespace IsCompleteRemainderSeq

variable {f g : R[X]} {P : List R[X]} {rule : List (R × R)}

/-- Underlying `Polynomial.IsRemainderSeq` witness of a complete polynomial remainder sequence. -/
theorem isRemainderSeq (h : IsCompleteRemainderSeq f g P rule) : IsRemainderSeq f g P rule := h.1

/-- The final entry of a complete polynomial remainder sequence has natural degree `0`. -/
theorem natDegree_last (h : IsCompleteRemainderSeq f g P rule) :
    (P[P.length - 1]'(by have := h.1.two_le_length; omega)).natDegree = 0 := by
  have hlen : P.length - 1 < P.length := by have := h.1.two_le_length; omega
  have hne : P ≠ [] := List.ne_nil_of_length_pos (by have := h.1.two_le_length; omega)
  have hlast : P[P.length - 1]'hlen ∈ P.getLast? := by
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem, Option.mem_def]
  exact h.2 _ hlast

end IsCompleteRemainderSeq

end RemainderSeqSemiring

section RemainderSeqDomain

variable {R : Type*} [CommRing R] [IsDomain R]
variable {f g : R[X]} {P : List R[X]} {rule : List (R × R)}

/-- Over the fraction field of an integral domain `R`, each step of a polynomial remainder sequence
preserves the set of common divisors of consecutive terms. -/
theorem IsRemainderSeq.common_dvd_step_iff (h : IsRemainderSeq f g P rule) {k : ℕ}
    (hk : k + 2 < P.length) (d : (FractionRing R)[X]) :
    d ∣ P[k].map (algebraMap R (FractionRing R)) ∧
        d ∣ P[k + 1].map (algebraMap R (FractionRing R)) ↔
      d ∣ P[k + 1].map (algebraMap R (FractionRing R)) ∧
        d ∣ P[k + 2].map (algebraMap R (FractionRing R)) := by
  set ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hι : Function.Injective ι := IsFractionRing.injective R (FractionRing R)
  obtain ⟨hα, hβ, q, hrel⟩ := h.step hk
  have hrel' : C (ι (rule[k]'(by have := h.length_rule; omega)).1) * P[k].map ι =
      q.map ι * P[k + 1].map ι +
        C (ι (rule[k]'(by have := h.length_rule; omega)).2) * P[k + 2].map ι := by
    simpa [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C] using
      congrArg (Polynomial.map ι) hrel
  have huα : IsUnit (C (ι (rule[k]'(by have := h.length_rule; omega)).1)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 ↦ hα (hι (h0.trans (map_zero ι).symm))))
  have huβ : IsUnit (C (ι (rule[k]'(by have := h.length_rule; omega)).2)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 ↦ hβ (hι (h0.trans (map_zero ι).symm))))
  constructor
  · rintro ⟨hd0, hd1⟩
    refine ⟨hd1, huβ.dvd_mul_left.mp ?_⟩
    have hsub : C (ι (rule[k]'(by have := h.length_rule; omega)).2) * P[k + 2].map ι =
        C (ι (rule[k]'(by have := h.length_rule; omega)).1) * P[k].map ι -
          q.map ι * P[k + 1].map ι :=
      eq_sub_of_add_eq' hrel'.symm
    rw [hsub]
    exact dvd_sub (dvd_mul_of_dvd_right hd0 _) (dvd_mul_of_dvd_right hd1 _)
  · rintro ⟨hd1, hd2⟩
    refine ⟨huα.dvd_mul_left.mp ?_, hd1⟩
    rw [hrel']
    exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)

/-- Over the fraction field of an integral domain `R`, the common divisors of `(f, g)` coincide
with the common divisors of the penultimate and last entries of any polynomial remainder sequence
for `(f, g)`. -/
theorem IsRemainderSeq.common_dvd_first_second_iff_penult_last (h : IsRemainderSeq f g P rule)
    (d : (FractionRing R)[X]) :
    d ∣ f.map (algebraMap R (FractionRing R)) ∧ d ∣ g.map (algebraMap R (FractionRing R)) ↔
      d ∣ (P[P.length - 2]'(by have := h.two_le_length; omega)).map
          (algebraMap R (FractionRing R)) ∧
        d ∣ (P[P.length - 1]'(by have := h.two_le_length; omega)).map
          (algebraMap R (FractionRing R)) := by
  have hind : ∀ (k : ℕ) (hk : k + 1 < P.length),
      d ∣ (P[0]'(by have := h.two_le_length; omega)).map (algebraMap R (FractionRing R)) ∧
          d ∣ (P[1]'(by have := h.two_le_length; omega)).map (algebraMap R (FractionRing R)) ↔
        d ∣ P[k].map (algebraMap R (FractionRing R)) ∧
          d ∣ P[k + 1].map (algebraMap R (FractionRing R)) := by
    intro k
    induction k with
    | zero => intro _; exact Iff.rfl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (h.common_dvd_step_iff hk d)
  have hlen : P.length - 2 + 1 = P.length - 1 := by have := h.two_le_length; omega
  have hres := hind (P.length - 2) (by have := h.two_le_length; omega)
  rw [h.getElem_zero, h.getElem_one] at hres
  simpa only [hlen] using hres

section GCD

variable [DecidableEq (FractionRing R)]

/-- Over the fraction field of an integral domain `R`, the GCD of `(f, g)` is associated to the
GCD of the penultimate and last entries of any polynomial remainder sequence for `(f, g)`. -/
theorem IsRemainderSeq.associated_gcd_first_last (h : IsRemainderSeq f g P rule) :
    Associated
      (EuclideanDomain.gcd
        (f.map (algebraMap R (FractionRing R)))
        (g.map (algebraMap R (FractionRing R))))
      (EuclideanDomain.gcd
        ((P[P.length - 2]'(by have := h.two_le_length; omega)).map
          (algebraMap R (FractionRing R)))
        ((P[P.length - 1]'(by have := h.two_le_length; omega)).map
          (algebraMap R (FractionRing R)))) := by
  set ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  set g₁ := EuclideanDomain.gcd (f.map ι) (g.map ι)
  set g₂ := EuclideanDomain.gcd
    ((P[P.length - 2]'(by have := h.two_le_length; omega)).map ι)
    ((P[P.length - 1]'(by have := h.two_le_length; omega)).map ι)
  refine associated_of_dvd_dvd ?_ ?_
  · have hpair := (h.common_dvd_first_second_iff_penult_last g₁).mp
      ⟨EuclideanDomain.gcd_dvd_left _ _, EuclideanDomain.gcd_dvd_right _ _⟩
    exact EuclideanDomain.dvd_gcd hpair.1 hpair.2
  · have hpair := (h.common_dvd_first_second_iff_penult_last g₂).mpr
      ⟨EuclideanDomain.gcd_dvd_left _ _, EuclideanDomain.gcd_dvd_right _ _⟩
    exact EuclideanDomain.dvd_gcd hpair.1 hpair.2

/-- Over the fraction field of an integral domain `R`, the last entry of a polynomial remainder
sequence for `(f, g)` is associated to `gcd(f, g)` if and only if it divides the penultimate
entry. -/
theorem IsRemainderSeq.associated_last_gcd_iff_dvd_penult (h : IsRemainderSeq f g P rule) :
    Associated
        ((P[P.length - 1]'(by have := h.two_le_length; omega)).map
          (algebraMap R (FractionRing R)))
        (EuclideanDomain.gcd
          (f.map (algebraMap R (FractionRing R)))
          (g.map (algebraMap R (FractionRing R)))) ↔
      (P[P.length - 1]'(by have := h.two_le_length; omega)).map
          (algebraMap R (FractionRing R)) ∣
        (P[P.length - 2]'(by have := h.two_le_length; omega)).map
          (algebraMap R (FractionRing R)) := by
  set ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  set a := (P[P.length - 2]'(by have := h.two_le_length; omega)).map ι
  set b := (P[P.length - 1]'(by have := h.two_le_length; omega)).map ι
  constructor
  · intro hass
    have hbg : Associated b (EuclideanDomain.gcd a b) := hass.trans h.associated_gcd_first_last
    exact hbg.dvd.trans (EuclideanDomain.gcd_dvd_left a b)
  · intro hdvd
    have hbg : Associated b (EuclideanDomain.gcd a b) :=
      associated_of_dvd_dvd (EuclideanDomain.dvd_gcd hdvd dvd_rfl)
        (EuclideanDomain.gcd_dvd_right a b)
    exact hbg.trans h.associated_gcd_first_last.symm

/-- If `(P, rule)` is a complete polynomial remainder sequence for `(f, g)` over an integral
domain `R`, then `f` and `g` are coprime over `FractionRing R`, i.e., their GCD is associated
to `1`. -/
theorem IsCompleteRemainderSeq.associated_gcd_one (h : IsCompleteRemainderSeq f g P rule) :
    Associated
      (EuclideanDomain.gcd
        (f.map (algebraMap R (FractionRing R)))
        (g.map (algebraMap R (FractionRing R))))
      1 := by
  set ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hι : Function.Injective ι := IsFractionRing.injective R (FractionRing R)
  set p := P[P.length - 1]'(by have := h.1.two_le_length; omega)
  have hp_ne : p ≠ 0 := h.1.ne_zero_of_mem (List.getElem_mem _)
  have hp_deg : p.natDegree = 0 := h.natDegree_last
  have hp_eq : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hp_deg
  have hc0 : p.coeff 0 ≠ 0 := by
    intro h0
    apply hp_ne
    rw [hp_eq, h0, map_zero]
  have hu : IsUnit (p.map ι) := by
    rw [hp_eq, Polynomial.map_C]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 ↦ hc0 (hι (h0.trans (map_zero ι).symm))))
  have hass : Associated (p.map ι) (EuclideanDomain.gcd (f.map ι) (g.map ι)) :=
    (h.1.associated_last_gcd_iff_dvd_penult).mpr hu.dvd
  exact hass.symm.trans (associated_one_iff_isUnit.mpr hu)

end GCD

end RemainderSeqDomain

/-! ### Non-Vacuity and Negative Witnesses on `ℤ[X]` -/

section Witnesses

/-- Positive witness on `ℤ[X]`: `[X^2 + 1, X, 1]` with rule `[(1, 1)]` is a complete polynomial
remainder sequence for `(X^2 + 1, X)`. -/
theorem exists_isCompleteRemainderSeq_int :
    ∃ (f g : ℤ[X]) (P : List ℤ[X]) (rule : List (ℤ × ℤ)),
      IsCompleteRemainderSeq f g P rule := by
  refine ⟨X ^ 2 + 1, X, [X ^ 2 + 1, X, 1], [(1, 1)], ?_, ?_⟩
  · rw [isRemainderSeq_iff]
    refine ⟨by decide, by decide, rfl, rfl, ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · intro h0
        have := congrArg (fun q : ℤ[X] ↦ q.coeff 0) h0
        norm_num at this
      · exact X_ne_zero
      · exact one_ne_zero
    · intro i hi
      have hdeg2 : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
      have hdeg1 : (X : ℤ[X]).natDegree = 1 := natDegree_X
      have hdeg0 : (1 : ℤ[X]).natDegree = 0 := natDegree_one
      have hi' : i = 0 ∨ i = 1 := by simp only [List.length_cons, List.length_nil] at hi; omega
      rcases hi' with rfl | rfl <;> simp [hdeg2, hdeg1, hdeg0]
    · intro k hk hP
      have hk0 : k = 0 := by simp only [List.length_cons, List.length_nil] at hk; omega
      subst hk0
      refine ⟨one_ne_zero, one_ne_zero, X, ?_⟩
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, map_one, one_mul]
      ring
  · intro p hp
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at hp
    subst hp
    exact natDegree_one

/-- Negative witness on `ℤ[X]`: `[X^2, X, 1]` with the zero scalar rule `[(0, 0)]` fails
`Polynomial.IsRemainderSeq`. -/
theorem exists_not_isRemainderSeq_int :
    ∃ (f g : ℤ[X]) (P : List ℤ[X]) (rule : List (ℤ × ℤ)),
      ¬ IsRemainderSeq f g P rule := by
  refine ⟨X ^ 2, X, [X ^ 2, X, 1], [(0, 0)], fun h ↦ ?_⟩
  have h0 := h.step (k := 0) (by decide)
  exact h0.1 rfl

end Witnesses

end Polynomial

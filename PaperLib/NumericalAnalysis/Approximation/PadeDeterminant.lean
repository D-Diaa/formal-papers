/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.PadeToeplitz
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Polynomial.L1Norm

import PaperLib.LinearAlgebra.Determinant.Condensation
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Data.Fin.Basic

/-!
# Padé Determinantal Identities, Pole-Clearing Bounds, and Rational Exactness

Unscaled Cramer–Toeplitz denominator polynomials `PaperLib.PowerSeries.padeDenNum`, Sylvester and
Desnanot–Jacobi determinantal recurrences (`PaperLib.PowerSeries.det_padeAMatrix_sq_sub`,
`PaperLib.PowerSeries.padeDenNum_smul_sub_eq_det_mul_X_mul`) with `l1Norm` difference identities,
and Hadamard pole-clearing determinant and `l1Norm` upper bounds on meromorphic-plus-analytic
decompositions, proved under standard Lean axioms.

## Main definitions

* `PaperLib.PowerSeries.padeDenNum`: unscaled Cramer–Toeplitz `[m/n]`-Padé denominator
  polynomial over any commutative ring.

## Main results

* `PaperLib.PowerSeries.padeDenNum_def`, `PaperLib.PowerSeries.coeff_padeDenNum`,
  `PaperLib.PowerSeries.natDegree_padeDenNum_le`, `PaperLib.PowerSeries.coeff_zero_padeDenNum`,
  `PaperLib.PowerSeries.eval_zero_padeDenNum`, `PaperLib.PowerSeries.coeff_n_padeDenNum`,
  `PaperLib.PowerSeries.padeDenNum_eq_det_smul_padeDenPoly`,
  `PaperLib.PowerSeries.padeDenPoly_eq_inv_det_smul_padeDenNum`,
  `PaperLib.PowerSeries.padeTMatrix_mulVec_coeff_padeDenNum`,
  `PaperLib.PowerSeries.coeff_mul_padeDenNum_eq_zero`,
  `PaperLib.PowerSeries.coeff_mul_padeDenNum_eq_det`.
* `PaperLib.PowerSeries.det_padeAMatrix_sq_sub`: Desnanot–Jacobi identity for `padeAMatrix`.
* `PaperLib.PowerSeries.padeDenNum_smul_sub_eq_det_mul_X_mul`,
  `PaperLib.PowerSeries.l1Norm_padeDenNum_smul_sub_le`,
  `PaperLib.PowerSeries.l1Norm_padeDenNum_smul_sub`,
  `PaperLib.PowerSeries.padeDenPoly_sub_padeDenPoly_eq`,
  `PaperLib.PowerSeries.l1Norm_padeDenPoly_sub`,
  `PaperLib.PowerSeries.l1Norm_padeDenPoly_eq_div_norm_det`.
* `PaperLib.PowerSeries.norm_coeff_le_of_list_prod_one_sub_mul_eq_series`,
  `PaperLib.PowerSeries.norm_coeff_le_of_list_prod_one_sub_mul_eq`,
  `PaperLib.PowerSeries.norm_det_padeAMatrix_le_of_pole_clearing`,
  `PaperLib.PowerSeries.norm_det_padeTMatrix_submatrix_le_of_pole_clearing`,
  `PaperLib.PowerSeries.l1Norm_padeDenNum_le_of_pole_clearing`.

## References

* A. Edrei, *Angular distribution of the zeros of Padé polynomials*, J. Approx. Theory **24**
  (1978), no. 3, 251–265.
* G. A. Baker, Jr. and P. Graves-Morris, *Padé Approximants*, 2nd ed., Encyclopedia of Mathematics
  and its Applications **59**, Cambridge University Press, 1996.
-/

public section

open scoped Matrix Polynomial PowerSeries

open PowerSeries

namespace PaperLib.PowerSeries

/-! ### 1. Unscaled Cramer–Toeplitz denominator `padeDenNum` -/

section PadeDenNum

variable {R : Type*} [CommRing R]

/-- Unscaled Cramer–Toeplitz `[m/n]`-Padé denominator polynomial over any commutative ring `R`,
whose degree-`k` coefficient is `(-1)^k * det(T_m^{(n)}[k])`. -/
@[expose] noncomputable def padeDenNum (a : ℕ → R) (m n : ℕ) : R[X] :=
  ∑ k : Fin (n + 1),
    Polynomial.monomial (k : ℕ)
      ((-1 : R) ^ (k : ℕ) * ((padeTMatrix a m n).submatrix id k.succAbove).det)

/-- Definitional equation for `PaperLib.PowerSeries.padeDenNum`. -/
theorem padeDenNum_def (a : ℕ → R) (m n : ℕ) :
    padeDenNum a m n =
      ∑ k : Fin (n + 1),
        Polynomial.monomial (k : ℕ)
          ((-1 : R) ^ (k : ℕ) * ((padeTMatrix a m n).submatrix id k.succAbove).det) := rfl

private lemma coeff_sum_monomial_fin {N : ℕ} (v : Fin N → R) (k : ℕ) :
    (∑ j : Fin N, Polynomial.monomial (j : ℕ) (v j)).coeff k =
      if hk : k < N then v ⟨k, hk⟩ else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
  by_cases hk : k < N
  · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj; exact ite_eq_right (fun h ↦ hj (Fin.ext h))
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right hk]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)

/-- Coefficient formula for `PaperLib.PowerSeries.padeDenNum`. -/
@[simp, grind =]
theorem coeff_padeDenNum (a : ℕ → R) (m n k : ℕ) :
    (padeDenNum a m n).coeff k =
      if hk : k < n + 1 then
        (-1 : R) ^ k * ((padeTMatrix a m n).submatrix id (Fin.succAbove ⟨k, hk⟩)).det
      else 0 := by
  rw [padeDenNum_def, coeff_sum_monomial_fin]

/-- Degree bound `natDegree (padeDenNum a m n) ≤ n`. -/
theorem natDegree_padeDenNum_le (a : ℕ → R) (m n : ℕ) : (padeDenNum a m n).natDegree ≤ n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_padeDenNum, dite_eq_right (by omega)]

/-- Constant term of `padeDenNum a m n` equals `det A_m^{(n)}`. -/
theorem coeff_zero_padeDenNum (a : ℕ → R) (m n : ℕ) :
    (padeDenNum a m n).coeff 0 = (padeAMatrix a m n).det := by
  rw [coeff_padeDenNum, dite_eq_left (Nat.zero_lt_succ n), pow_zero, one_mul]
  exact congrArg Matrix.det (padeTMatrix_submatrix_succ a m n)

/-- Evaluation of `padeDenNum a m n` at `0` equals `det A_m^{(n)}`. -/
theorem eval_zero_padeDenNum (a : ℕ → R) (m n : ℕ) :
    (padeDenNum a m n).eval 0 = (padeAMatrix a m n).det := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_padeDenNum]

/-- Top degree-`n` coefficient of `padeDenNum a m n` equals `(-1)^n * det A_{m+1}^{(n)}`. -/
theorem coeff_n_padeDenNum (a : ℕ → R) (m n : ℕ) :
    (padeDenNum a m n).coeff n = (-1 : R) ^ n * (padeAMatrix a (m + 1) n).det := by
  rw [coeff_padeDenNum, dite_eq_left (Nat.lt_succ_self n)]
  change (-1 : R) ^ n * ((padeTMatrix a m n).submatrix id (Fin.last n).succAbove).det = _
  rw [Fin.succAbove_last, padeTMatrix_submatrix_castSucc]

/-- Over a field, when `det A_m^{(n)} ≠ 0`, `padeDenNum a m n = det A_m^{(n)} • padeDenPoly a m n`.
-/
theorem padeDenNum_eq_det_smul_padeDenPoly {K : Type*} [Field K] {a : ℕ → K} {m n : ℕ}
    (hA : (padeAMatrix a m n).det ≠ 0) :
    padeDenNum a m n = (padeAMatrix a m n).det • padeDenPoly a m n := by
  ext k
  rw [coeff_padeDenNum, AddMonoidAlgebra.coeff_smul_apply, coeff_padeDenPoly, smul_eq_mul]
  by_cases hk : k < n + 1
  · rw [dite_eq_left hk, dite_eq_left hk, padeDenVec_apply]
    have hmul := mul_div_cancel₀
      ((-1 : K) ^ k * ((padeTMatrix a m n).submatrix id (Fin.succAbove ⟨k, hk⟩)).det) hA
    exact hmul.symm
  · rw [dite_eq_right hk, dite_eq_right hk, mul_zero]

/-- Over a field, when `det A_m^{(n)} ≠ 0`,
`padeDenPoly a m n = (det A_m^{(n)})⁻¹ • padeDenNum a m n`. -/
theorem padeDenPoly_eq_inv_det_smul_padeDenNum {K : Type*} [Field K] {a : ℕ → K} {m n : ℕ}
    (hA : (padeAMatrix a m n).det ≠ 0) :
    padeDenPoly a m n = (padeAMatrix a m n).det⁻¹ • padeDenNum a m n := by
  rw [padeDenNum_eq_det_smul_padeDenPoly hA, smul_smul, inv_mul_cancel₀ hA, one_smul]

/-- The coefficient vector of `padeDenNum a m n` lies in the kernel of `T_m^{(n)}`. -/
theorem padeTMatrix_mulVec_coeff_padeDenNum (a : ℕ → R) (m n : ℕ) :
    padeTMatrix a m n *ᵥ (fun j : Fin (n + 1) ↦ (padeDenNum a m n).coeff j) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, coeff_padeDenNum, Fin.isLt, dite_eq_left, Pi.zero_apply]
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of (Fin.cons (padeTMatrix a m n i) (fun r ↦ padeTMatrix a m n r))
  have hM0 : M.det = 0 := Matrix.det_zero_of_row_eq (i := 0) (j := i.succ)
    (Fin.succ_ne_zero i).symm (by ext j; simp [M])
  have hMexp : M.det = ∑ j : Fin (n + 1), padeTMatrix a m n i j *
      ((-1 : R) ^ (j : ℕ) * ((padeTMatrix a m n).submatrix id j.succAbove).det) := by
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : M.submatrix Fin.succ j.succAbove = (padeTMatrix a m n).submatrix id j.succAbove :=
      rfl
    rw [hsub]
    change (-1 : R) ^ (j : ℕ) * padeTMatrix a m n i j *
      ((padeTMatrix a m n).submatrix id j.succAbove).det = _
    ring
  rw [← hMexp, hM0]

/-- Multiplication by `padeDenNum a m n` annihilates `PowerSeries.mk a` in degrees
`m + 1, ..., m + n`. -/
theorem coeff_mul_padeDenNum_eq_zero (a : ℕ → R) (m n : ℕ) {r : ℕ}
    (hm : m < r) (hr : r < m + n + 1) :
    ((padeDenNum a m n : R⟦X⟧) * PowerSeries.mk a).coeff r = 0 := by
  let qVec : Fin (n + 1) → R := fun j ↦ (padeDenNum a m n).coeff j
  let P : R[X] := ∑ i : Fin (m + 1), Polynomial.monomial (i : ℕ) ((padeCMatrix a m n *ᵥ qVec) i)
  have hP : P.natDegree ≤ m := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    dsimp [P]; rw [coeff_sum_monomial_fin, dite_eq_right (by omega)]
  have hC : padeCMatrix a m n *ᵥ qVec = fun i : Fin (m + 1) ↦ P.coeff i := by
    ext i; dsimp [P]; rw [coeff_sum_monomial_fin, dite_eq_left i.isLt]
  have hsys := (coeff_mul_mk_sub_eq_zero_iff_mulVec a hP (natDegree_padeDenNum_le a m n)).mpr
    ⟨hC, padeTMatrix_mulVec_coeff_padeDenNum a m n⟩
  have hr0 := hsys r hr
  rw [map_sub, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hm), sub_zero] at hr0
  exact hr0

/-- The `(m + k + 1)`-st coefficient of `(padeDenNum a m k) * PowerSeries.mk a` equals
`(-1)^k * det A_{m+1}^{(k+1)}`. -/
theorem coeff_mul_padeDenNum_eq_det (a : ℕ → R) (m k : ℕ) :
    ((padeDenNum a m k : R⟦X⟧) * PowerSeries.mk a).coeff (m + k + 1) =
      (-1 : R) ^ k * (padeAMatrix a (m + 1) (k + 1)).det := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsplit : (∑ j ∈ Finset.range (m + k + 2),
      ((padeDenNum a m k : R⟦X⟧).coeff j) * (PowerSeries.mk a).coeff (m + k + 1 - j)) =
      ∑ j : Fin (k + 1), (-1 : R) ^ (j : ℕ) *
        ((padeTMatrix a m k).submatrix id j.succAbove).det *
        seqCoeff a ((m + k + 1 : ℤ) - (j : ℤ)) := by
    have h1 : (∑ j ∈ Finset.range (m + k + 2),
        ((padeDenNum a m k : R⟦X⟧).coeff j) * (PowerSeries.mk a).coeff (m + k + 1 - j)) =
        ∑ j ∈ Finset.range (k + 1),
          ((padeDenNum a m k).coeff j) * a (m + k + 1 - j) := by
      rw [← Finset.sum_subset (s₁ := Finset.range (k + 1)) (Finset.range_mono (by omega))]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Polynomial.coeff_coe, PowerSeries.coeff_mk]
      · intro j hj hjk
        rw [Finset.mem_range] at hj hjk
        rw [Polynomial.coeff_coe, coeff_padeDenNum, dite_eq_right hjk, zero_mul]
    rw [h1, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_padeDenNum, dite_eq_left j.isLt]
    have hnn : (0 : ℤ) ≤ (m + k + 1 : ℤ) - (j : ℤ) := by omega
    rw [seqCoeff_of_nonneg a hnn]
    have hnat : ((m + k + 1 : ℤ) - (j : ℤ)).toNat = m + k + 1 - j := by omega
    rw [hnat]
  rw [hsplit]
  have hdet : (padeAMatrix a (m + 1) (k + 1)).det =
      ∑ j : Fin (k + 1), (-1 : R) ^ (k + (j : ℕ)) *
        seqCoeff a ((m + k + 1 : ℤ) - (j : ℤ)) *
        ((padeTMatrix a m k).submatrix id j.succAbove).det := by
    rw [Matrix.det_succ_row (padeAMatrix a (m + 1) (k + 1)) (Fin.last k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : (padeAMatrix a (m + 1) (k + 1)).submatrix (Fin.last k).succAbove j.succAbove =
        (padeTMatrix a m k).submatrix id j.succAbove := by
      ext r s
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.val_castSucc, id_eq,
        padeAMatrix_apply, padeTMatrix_apply]
      congr 1
    have hentry : padeAMatrix a (m + 1) (k + 1) (Fin.last k) j =
        seqCoeff a ((m + k + 1 : ℤ) - (j : ℤ)) := by
      simp only [padeAMatrix_apply, Fin.val_last]
      congr 1; omega
    rw [hsub, hentry, Fin.val_last]
  rw [hdet, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (-1 : R) ^ k * (-1 : R) ^ (k + (j : ℕ)) = (-1 : R) ^ (j : ℕ) := by
    rw [← pow_add, show k + (k + (j : ℕ)) = 2 * k + (j : ℕ) by omega, pow_add, pow_mul,
      neg_one_sq, one_pow, one_mul]
  calc (-1 : R) ^ (j : ℕ) * ((padeTMatrix a m k).submatrix id j.succAbove).det *
        seqCoeff a ((m + k + 1 : ℤ) - (j : ℤ))
      = ((-1 : R) ^ k * (-1 : R) ^ (k + (j : ℕ))) *
          seqCoeff a ((m + k + 1 : ℤ) - (j : ℤ)) *
          ((padeTMatrix a m k).submatrix id j.succAbove).det := by rw [hpow]; ring
    _ = (-1 : R) ^ k * ((-1 : R) ^ (k + (j : ℕ)) *
          seqCoeff a ((m + k + 1 : ℤ) - (j : ℤ)) *
          ((padeTMatrix a m k).submatrix id j.succAbove).det) := by ring

end PadeDenNum

/-! ### 2. Desnanot–Jacobi identity for `padeAMatrix` and `padeDenNum` -/

section CondensationIdentities

variable {R : Type*} [CommRing R]

/-- **Desnanot–Jacobi identity for Padé Toeplitz determinants**:
`(det A_{m+1}^{(k)}) * (det A_{m+1}^{(k+2)}) = (det A_{m+1}^{(k+1)})^2 -
(det A_m^{(k+1)}) * (det A_{m+2}^{(k+1)})`. -/
theorem det_padeAMatrix_sq_sub (a : ℕ → R) (m k : ℕ) :
    (padeAMatrix a (m + 1) k).det * (padeAMatrix a (m + 1) (k + 2)).det =
      (padeAMatrix a (m + 1) (k + 1)).det ^ 2 -
        (padeAMatrix a m (k + 1)).det * (padeAMatrix a (m + 2) (k + 1)).det := by
  let A := padeAMatrix a (m + 1) (k + 2)
  have hcore : Matrix.interiorCore A = padeAMatrix a (m + 1) k := by
    ext i j
    simp only [Matrix.interiorCore_apply, A, padeAMatrix_apply, Fin.val_succ, Fin.val_castSucc]
    congr 1; omega
  have hll : A.submatrix (Fin.last (k + 1)).succAbove (Fin.last (k + 1)).succAbove =
      padeAMatrix a (m + 1) (k + 1) := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, A, padeAMatrix_apply, Fin.val_castSucc]
  have h00 : A.submatrix (0 : Fin (k + 2)).succAbove (0 : Fin (k + 2)).succAbove =
      padeAMatrix a (m + 1) (k + 1) := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.zero_succAbove, A, padeAMatrix_apply, Fin.val_succ]
    congr 1; omega
  have hl0 : A.submatrix (Fin.last (k + 1)).succAbove (0 : Fin (k + 2)).succAbove =
      padeAMatrix a m (k + 1) := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.zero_succAbove, A,
      padeAMatrix_apply, Fin.val_castSucc, Fin.val_succ]
    congr 1; omega
  have h0l : A.submatrix (0 : Fin (k + 2)).succAbove (Fin.last (k + 1)).succAbove =
      padeAMatrix a (m + 2) (k + 1) := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.zero_succAbove, Fin.succAbove_last, A,
      padeAMatrix_apply, Fin.val_succ, Fin.val_castSucc]
    congr 1; omega
  have hdj := Matrix.det_interiorCore_mul_det A
  rw [hcore, hll, h00, hl0, h0l, ← sq] at hdj
  exact hdj

private lemma det_padeTMatrix_border_X (a : ℕ → R) (m k : ℕ) :
    (Matrix.of fun (i j : Fin (k + 1)) ↦
      if h : (i : ℕ) < k then
        Polynomial.C (padeTMatrix a m k ⟨i, h⟩ j)
      else Polynomial.X ^ (j : ℕ)).det =
      (-1 : R) ^ k • padeDenNum a m k := by
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) R[X] :=
    Matrix.of fun (i j : Fin (k + 1)) ↦
      if h : (i : ℕ) < k then
        Polynomial.C (padeTMatrix a m k ⟨i, h⟩ j)
      else Polynomial.X ^ (j : ℕ)
  change B.det = (-1 : R) ^ k • padeDenNum a m k
  rw [Matrix.det_succ_row B (Fin.last k)]
  have hsum : (∑ j : Fin (k + 1), (-1 : R[X]) ^ (Fin.last k + j : ℕ) *
      B (Fin.last k) j * (B.submatrix (Fin.last k).succAbove j.succAbove).det) =
      ∑ j : Fin (k + 1), Polynomial.C ((-1 : R) ^ (k + (j : ℕ)) *
        ((padeTMatrix a m k).submatrix id j.succAbove).det) * Polynomial.X ^ (j : ℕ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hBj : B (Fin.last k) j = Polynomial.X ^ (j : ℕ) := by simp [B]
    have hsub : B.submatrix (Fin.last k).succAbove j.succAbove =
        ((padeTMatrix a m k).submatrix id j.succAbove).map Polynomial.C := by
      ext r s
      simp [B, Matrix.submatrix_apply, Fin.succAbove_last, r.isLt]
    rw [hBj, hsub, ← Polynomial.C.mapMatrix_apply, ← RingHom.map_det, Fin.val_last]
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  rw [hsum, padeDenNum_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.smul_monomial, smul_eq_mul, ← mul_assoc ((-1 : R) ^ k), ← pow_add,
    ← Polynomial.C_mul_X_pow_eq_monomial]

/-- **Sylvester identity for adjacent Padé denominators**:
`(det A_m^{(k+1)}) • padeDenNum a (m + 1) (k + 1) -
(det A_{m+1}^{(k+1)}) • padeDenNum a m (k + 1) =
(det A_{m+1}^{(k+2)}) • (X * padeDenNum a m k)`. -/
theorem padeDenNum_smul_sub_eq_det_mul_X_mul (a : ℕ → R) (m k : ℕ) :
    (padeAMatrix a m (k + 1)).det • padeDenNum a (m + 1) (k + 1) -
        (padeAMatrix a (m + 1) (k + 1)).det • padeDenNum a m (k + 1) =
      (padeAMatrix a (m + 1) (k + 2)).det • (Polynomial.X * padeDenNum a m k) := by
  let A := padeAMatrix a (m + 1) (k + 2)
  let M : Matrix (Fin (k + 3)) (Fin (k + 3)) R[X] := Matrix.of fun i j ↦
    if hj : (j : ℕ) < k + 2 then
      if hi0 : (i : ℕ) = 0 then Polynomial.C (A (Fin.last (k + 1)) ⟨j, hj⟩)
      else if hi1 : (i : ℕ) = 1 then Polynomial.C (A 0 ⟨j, hj⟩)
      else if hil : (i : ℕ) < k + 2 then Polynomial.C (A ⟨i - 1, by omega⟩ ⟨j, hj⟩)
      else Polynomial.X ^ (j : ℕ)
    else
      if (i : ℕ) = 1 then 1 else 0
  have hcore : (Matrix.interiorCore M).det = Polynomial.C (padeAMatrix a m (k + 1)).det := by
    have hmat : Matrix.interiorCore M = (padeAMatrix a m (k + 1)).map Polynomial.C := by
      ext r s
      simp only [Matrix.interiorCore_apply, M, Fin.val_succ, Fin.val_castSucc, Matrix.of_apply,
        Matrix.map_apply]
      have hs : (s : ℕ) + 1 < k + 2 := by omega
      rw [dite_eq_left hs]
      rcases eq_or_ne (r : ℕ) 0 with hr0 | hr0
      · have hr1 : (r : ℕ) + 1 = 1 := by omega
        rw [dite_eq_right (by omega), dite_eq_left hr1]
        simp [A, padeAMatrix_apply, hr0]
      · have hr1 : (r : ℕ) + 1 ≠ 1 := by omega
        have hrl : (r : ℕ) + 1 < k + 2 := by omega
        rw [dite_eq_right (by omega), dite_eq_right hr1, dite_eq_left hrl]
        congr 1; simp [A, padeAMatrix_apply]; congr 1; omega
    rw [hmat, ← Polynomial.C.mapMatrix_apply, ← RingHom.map_det]
  have hMdet : M.det = (-1 : R) ^ k • padeDenNum a (m + 1) (k + 1) := by
    rw [Matrix.det_succ_column M (Fin.last (k + 2))]
    rw [Finset.sum_eq_single (1 : Fin (k + 3))]
    · have h1 : M 1 (Fin.last (k + 2)) = 1 := by simp [M]
      rw [h1, mul_one, Fin.val_one]
      let N := M.submatrix (1 : Fin (k + 3)).succAbove (Fin.last (k + 2)).succAbove
      have hN : N.det = (-1 : R[X]) * padeDenNum a (m + 1) (k + 1) := by
        rw [Matrix.det_succ_row N (Fin.last (k + 1))]
        have hsum : (∑ j : Fin (k + 2), (-1 : R[X]) ^ (Fin.last (k + 1) + j : ℕ) *
            N (Fin.last (k + 1)) j *
            (N.submatrix (Fin.last (k + 1)).succAbove j.succAbove).det) =
            ∑ j : Fin (k + 2), (-1 : R[X]) ^ (k + 1 + (j : ℕ)) * Polynomial.X ^ (j : ℕ) *
              Polynomial.C ((-1 : R) ^ k *
                ((padeTMatrix a (m + 1) (k + 1)).submatrix id j.succAbove).det) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hNj : N (Fin.last (k + 1)) j = Polynomial.X ^ (j : ℕ) := by
            simp only [N, Matrix.submatrix_apply, Fin.succAbove_last, Fin.val_castSucc, M,
              Matrix.of_apply, j.isLt, dite_eq_left]
            have h1s : (1 : Fin (k + 3)).succAbove (Fin.last (k + 1)) = Fin.last (k + 2) := by
              ext; simp [Fin.succAbove]
            rw [h1s]; simp
          have hsub : N.submatrix (Fin.last (k + 1)).succAbove j.succAbove =
              (((padeTMatrix a (m + 1) (k + 1)).submatrix id j.succAbove).submatrix
                (finRotate (k + 1)).symm id).map Polynomial.C := by
            ext r s
            simp only [N, Matrix.submatrix_apply, Fin.succAbove_last, Fin.val_castSucc,
              Matrix.map_apply, id_eq, M, Matrix.of_apply]
            have hs : ((j.succAbove s : Fin (k + 2)) : ℕ) < k + 2 := (j.succAbove s).isLt
            rw [dite_eq_left hs]
            rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
            · have h0 : ((1 : Fin (k + 3)).succAbove (0 : Fin (k + 1)).castSucc : ℕ) = 0 := by
                simp [Fin.succAbove]
              rw [dite_eq_left h0, Fin.finRotate_symm_zero]
              congr 1; simp [A, padeAMatrix_apply, padeTMatrix_apply]; congr 1
              have := (j.succAbove s).isLt; omega
            · have hrs : ((1 : Fin (k + 3)).succAbove r'.succ.castSucc : ℕ) = (r' : ℕ) + 2 := by
                simp [Fin.succAbove]
              rw [dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_left (by have := r'.isLt; omega), Fin.finRotate_symm_succ]
              congr 1; simp [A, padeAMatrix_apply, padeTMatrix_apply]; congr 1
              have := r'.isLt; have := (j.succAbove s).isLt; omega
          rw [hNj, hsub, ← Polynomial.C.mapMatrix_apply, ← RingHom.map_det,
            Matrix.det_permute,
            show ((finRotate (k + 1)).symm : Equiv.Perm (Fin (k + 1))) =
              (finRotate (k + 1))⁻¹ from rfl,
            Equiv.Perm.sign_inv, sign_finRotate, Nat.add_sub_cancel]
          simp only [Fin.val_last, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
            Int.cast_pow, Int.cast_neg, Int.cast_one, map_mul, map_pow, map_neg, map_one]
        rw [hsum, padeDenNum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [map_mul, map_pow, map_neg, map_one]
        have hpow : (-1 : R[X]) ^ (k + 1 + (j : ℕ)) * (-1 : R[X]) ^ k =
            (-1 : R[X]) * (-1 : R[X]) ^ (j : ℕ) := by
          rw [← pow_add, show k + 1 + (j : ℕ) + k = 2 * k + (1 + (j : ℕ)) by omega,
            pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_add, pow_one]
        calc (-1 : R[X]) ^ (k + 1 + (j : ℕ)) * Polynomial.X ^ (j : ℕ) *
              ((-1 : R[X]) ^ k *
                Polynomial.C (((padeTMatrix a (m + 1) (k + 1)).submatrix id j.succAbove).det))
            = ((-1 : R[X]) ^ (k + 1 + (j : ℕ)) * (-1 : R[X]) ^ k) * Polynomial.X ^ (j : ℕ) *
                Polynomial.C (((padeTMatrix a (m + 1) (k + 1)).submatrix id j.succAbove).det) :=
              by ring
          _ = (-1 : R[X]) * ((-1 : R[X]) ^ (j : ℕ) *
                Polynomial.C (((padeTMatrix a (m + 1) (k + 1)).submatrix id j.succAbove).det) *
                Polynomial.X ^ (j : ℕ)) := by rw [hpow]; ring
      change (-1 : R[X]) ^ (1 + (k + 2)) * N.det = _
      rw [hN, Polynomial.smul_eq_C_mul, map_pow, map_neg, map_one, ← mul_assoc]
      have hpow : (-1 : R[X]) ^ (1 + (k + 2)) * (-1 : R[X]) = (-1 : R[X]) ^ k := by
        rw [← pow_succ, show 1 + (k + 2) + 1 = 2 * 2 + k by omega, pow_add, pow_mul, neg_one_sq,
          one_pow, one_mul]
      rw [hpow]
    · intro i _ hi
      have hi1 : (i : ℕ) ≠ 1 := fun h ↦ hi (Fin.ext (by simpa using h))
      have hM0 : M i (Fin.last (k + 2)) = 0 := by simp [M, ite_eq_right hi1]
      rw [hM0, mul_zero, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hll : (M.submatrix (Fin.last (k + 2)).succAbove (Fin.last (k + 2)).succAbove).det =
      Polynomial.C ((-1 : R) ^ (k + 1) * A.det) := by
    have hsub : M.submatrix (Fin.last (k + 2)).succAbove (Fin.last (k + 2)).succAbove =
        ((A.map Polynomial.C).submatrix (finRotate (k + 2)).symm id) := by
      refine Matrix.ext fun r s ↦ ?_
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.val_castSucc, M, Matrix.of_apply,
        Matrix.map_apply, id_eq, s.isLt, dite_eq_left]
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
      · congr 1
      · rw [Fin.finRotate_symm_succ]
        rcases Fin.eq_zero_or_eq_succ r' with rfl | ⟨r'', rfl⟩
        · simp
        · have hrs : (r''.succ.succ.castSucc : ℕ) = (r'' : ℕ) + 2 := by simp
          have hr'' := r''.isLt
          rw [dite_eq_right (by simp), dite_eq_right (by simp), dite_eq_left (by simp)]
          simp [A, padeAMatrix_apply]
    rw [hsub, Matrix.det_permute,
      show ((finRotate (k + 2)).symm : Equiv.Perm (Fin (k + 2))) = (finRotate (k + 2))⁻¹ from rfl,
      Equiv.Perm.sign_inv, sign_finRotate, ← Polynomial.C.mapMatrix_apply, ← RingHom.map_det,
      show k + 2 - 1 = k + 1 by omega]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
      Int.cast_one, map_mul, map_pow, map_neg, map_one]
  have h00 : (M.submatrix (0 : Fin (k + 3)).succAbove (0 : Fin (k + 3)).succAbove).det =
      -(Polynomial.X * padeDenNum a m k) := by
    let M0 := M.submatrix (0 : Fin (k + 3)).succAbove (0 : Fin (k + 3)).succAbove
    rw [Matrix.det_succ_column M0 (Fin.last (k + 1))]
    rw [Finset.sum_eq_single (0 : Fin (k + 2))]
    · have hM01 : M0 0 (Fin.last (k + 1)) = 1 := by simp [M0, M]
      rw [hM01, mul_one, Fin.val_zero, zero_add, Fin.val_last]
      let N0 := M0.submatrix (0 : Fin (k + 2)).succAbove (Fin.last (k + 1)).succAbove
      have hN0 : N0.det = Polynomial.X * ((-1 : R) ^ k • padeDenNum a m k) := by
        have hN0eq : N0 = Matrix.of fun (i j : Fin (k + 1)) ↦
            if h : (i : ℕ) < k then
              Polynomial.C (padeTMatrix a m k ⟨i, h⟩ j)
            else Polynomial.X * Polynomial.X ^ (j : ℕ) := by
          refine Matrix.ext fun r s ↦ ?_
          simp only [N0, M0, Matrix.submatrix_apply, Fin.zero_succAbove, Fin.succAbove_last,
            M, Matrix.of_apply]
          have hs : (s.castSucc.succ : ℕ) < k + 2 := by simp; omega
          rw [dite_eq_left hs]
          by_cases hr : (r : ℕ) < k
          · have hr0 : ((r.succ.succ : Fin (k + 3)) : ℕ) ≠ 0 := by simp
            have hr1 : ((r.succ.succ : Fin (k + 3)) : ℕ) ≠ 1 := by simp
            have hrl : ((r.succ.succ : Fin (k + 3)) : ℕ) < k + 2 := by simp; omega
            rw [dite_eq_left hr, dite_eq_right hr0, dite_eq_right hr1, dite_eq_left hrl]
            simp [A, padeAMatrix_apply, padeTMatrix_apply]
            congr 1; omega
          · rw [dite_eq_right hr, dite_eq_right (by simp), dite_eq_right (by simp),
              dite_eq_right (by simp; omega)]
            simp [Fin.val_succ, Fin.val_castSucc, pow_succ']
        rw [hN0eq, Matrix.det_succ_row _ (Fin.last k)]
        have hsum : (∑ j : Fin (k + 1), (-1 : R[X]) ^ (Fin.last k + j : ℕ) *
            (Matrix.of fun (i j : Fin (k + 1)) ↦
              if h : (i : ℕ) < k then Polynomial.C (padeTMatrix a m k ⟨i, h⟩ j)
              else Polynomial.X * Polynomial.X ^ (j : ℕ)) (Fin.last k) j *
            ((Matrix.of fun (i j : Fin (k + 1)) ↦
              if h : (i : ℕ) < k then Polynomial.C (padeTMatrix a m k ⟨i, h⟩ j)
              else Polynomial.X * Polynomial.X ^ (j : ℕ)).submatrix
                (Fin.last k).succAbove j.succAbove).det) =
            Polynomial.X * (Matrix.of fun (i j : Fin (k + 1)) ↦
              if h : (i : ℕ) < k then Polynomial.C (padeTMatrix a m k ⟨i, h⟩ j)
              else Polynomial.X ^ (j : ℕ)).det := by
          rw [Matrix.det_succ_row _ (Fin.last k), Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hlt : ¬ ((Fin.last k : Fin (k + 1)) : ℕ) < k := by simp
          simp only [Matrix.of_apply, dite_eq_right hlt]
          have hsub : (Matrix.of fun (i j : Fin (k + 1)) ↦
              if h : (i : ℕ) < k then Polynomial.C (padeTMatrix a m k ⟨i, h⟩ j)
              else Polynomial.X * Polynomial.X ^ (j : ℕ)).submatrix
                (Fin.last k).succAbove j.succAbove =
              (Matrix.of fun (i j : Fin (k + 1)) ↦
                if h : (i : ℕ) < k then Polynomial.C (padeTMatrix a m k ⟨i, h⟩ j)
                else Polynomial.X ^ (j : ℕ)).submatrix (Fin.last k).succAbove j.succAbove := by
            refine Matrix.ext fun r s ↦ ?_
            simp [Matrix.submatrix_apply, Fin.succAbove_last, r.isLt]
          rw [hsub]; ring
        rw [hsum, det_padeTMatrix_border_X]
      rw [hN0, Polynomial.smul_eq_C_mul, map_pow, map_neg, map_one]
      have hpow : (-1 : R[X]) ^ (k + 1) * (-1 : R[X]) ^ k = -1 := by
        rw [← pow_add, show k + 1 + k = 2 * k + 1 by omega, pow_add, pow_mul, neg_one_sq,
          one_pow, one_mul, pow_one]
      calc (-1 : R[X]) ^ (k + 1) * (Polynomial.X * ((-1 : R[X]) ^ k * padeDenNum a m k))
          = ((-1 : R[X]) ^ (k + 1) * (-1 : R[X]) ^ k) * (Polynomial.X * padeDenNum a m k) :=
            by ring
        _ = -(Polynomial.X * padeDenNum a m k) := by rw [hpow, neg_one_mul]
    · intro i _ hi
      have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext (by simpa using h))
      have hM0 : M0 i (Fin.last (k + 1)) = 0 := by
        simp [M0, M]
        omega
      rw [hM0, mul_zero, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hl0 : (M.submatrix (Fin.last (k + 2)).succAbove (0 : Fin (k + 3)).succAbove).det =
      Polynomial.C (padeAMatrix a (m + 1) (k + 1)).det := by
    let Ml0 := M.submatrix (Fin.last (k + 2)).succAbove (0 : Fin (k + 3)).succAbove
    rw [Matrix.det_succ_column Ml0 (Fin.last (k + 1))]
    rw [Finset.sum_eq_single (1 : Fin (k + 2))]
    · have hMl01 : Ml0 1 (Fin.last (k + 1)) = 1 := by
        simp [Ml0, M, Fin.succAbove_last]
      rw [hMl01, mul_one, Fin.val_one, Fin.val_last]
      have hsub : Ml0.submatrix (1 : Fin (k + 2)).succAbove (Fin.last (k + 1)).succAbove =
          ((padeAMatrix a (m + 1) (k + 1)).map Polynomial.C).submatrix
            (finRotate (k + 1)).symm id := by
        refine Matrix.ext fun r s ↦ ?_
        simp only [Ml0, Matrix.submatrix_apply, Fin.succAbove_last, Fin.zero_succAbove,
          Fin.val_castSucc, Fin.val_succ, M, Matrix.of_apply, Matrix.map_apply, id_eq]
        have hs : (s : ℕ) + 1 < k + 2 := by omega
        rw [dite_eq_left hs]
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
        · have h0 : ((1 : Fin (k + 2)).succAbove 0 : ℕ) = 0 := by simp [Fin.succAbove]
          rw [dite_eq_left h0, Fin.finRotate_symm_zero]
          congr 1; simp [A, padeAMatrix_apply]; congr 1; have := s.isLt; omega
        · have hrs : ((1 : Fin (k + 2)).succAbove r'.succ : ℕ) = (r' : ℕ) + 2 := by
            simp [Fin.succAbove]
          have hr' := r'.isLt; have hs' := s.isLt
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega),
            Fin.finRotate_symm_succ]
          congr 1; simp [A, padeAMatrix_apply]; congr 1; omega
      rw [hsub, Matrix.det_permute,
        show ((finRotate (k + 1)).symm : Equiv.Perm (Fin (k + 1))) =
          (finRotate (k + 1))⁻¹ from rfl,
        Equiv.Perm.sign_inv, sign_finRotate, Nat.add_sub_cancel,
        ← Polynomial.C.mapMatrix_apply, ← RingHom.map_det]
      simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
        Int.cast_one]
      rw [← mul_assoc, ← pow_add, show 1 + (k + 1) + k = 2 * (k + 1) by omega,
        pow_mul, neg_one_sq, one_pow, one_mul]
    · intro i _ hi
      have hi1 : (i : ℕ) ≠ 1 := fun h ↦ hi (Fin.ext (by simpa using h))
      have hM0 : Ml0 i (Fin.last (k + 1)) = 0 := by
        simp [Ml0, M, Fin.succAbove_last, ite_eq_right hi1]
      rw [hM0, mul_zero, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have h0l : (M.submatrix (0 : Fin (k + 3)).succAbove (Fin.last (k + 2)).succAbove).det =
      (-1 : R) ^ (k + 1) • padeDenNum a m (k + 1) := by
    have hsub : M.submatrix (0 : Fin (k + 3)).succAbove (Fin.last (k + 2)).succAbove =
        Matrix.of fun (i j : Fin (k + 2)) ↦
          if h : (i : ℕ) < k + 1 then
            Polynomial.C (padeTMatrix a m (k + 1) ⟨i, h⟩ j)
          else Polynomial.X ^ (j : ℕ) := by
      refine Matrix.ext fun r s ↦ ?_
      simp only [Matrix.submatrix_apply, Fin.zero_succAbove, Fin.succAbove_last, Fin.val_castSucc,
        M, Matrix.of_apply, s.isLt, dite_eq_left]
      by_cases hr : (r : ℕ) < k + 1
      · rw [dite_eq_left hr]
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
        · have hr1 : ((0 : Fin (k + 2)).succ : ℕ) = 1 := by simp
          rw [dite_eq_right (by omega), dite_eq_left hr1]
          simp [A, padeAMatrix_apply, padeTMatrix_apply]
        · have hrs : ((r'.succ.succ : Fin (k + 3)) : ℕ) = (r' : ℕ) + 2 := by simp
          have hr' : (r' : ℕ) + 1 < k + 1 := by simpa [Fin.val_succ] using hr
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          simp [A, padeAMatrix_apply, padeTMatrix_apply]
      · have hr_eq : (r : ℕ) = k + 1 := by have := r.isLt; omega
        have hrs : ((r.succ : Fin (k + 3)) : ℕ) = k + 2 := by simp [hr_eq]
        rw [dite_eq_right hr, dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega)]
    rw [hsub, det_padeTMatrix_border_X]
  have hdj := Matrix.det_interiorCore_mul_det M
  rw [hcore, hMdet, hll, h00, hl0, h0l] at hdj
  have hdj' : Polynomial.C ((-1 : R) ^ k * (padeAMatrix a m (k + 1)).det) *
        padeDenNum a (m + 1) (k + 1) =
      Polynomial.C ((-1 : R) ^ k * A.det) * (Polynomial.X * padeDenNum a m k) +
        Polynomial.C ((-1 : R) ^ k * (padeAMatrix a (m + 1) (k + 1)).det) *
          padeDenNum a m (k + 1) := by
    simp only [Polynomial.smul_eq_C_mul, map_mul, map_pow, map_neg, map_one, pow_succ] at hdj ⊢
    linear_combination hdj
  have hmul := congrArg (fun P ↦ Polynomial.C ((-1 : R) ^ k) * P) hdj'
  simp only [mul_add, ← mul_assoc, ← map_mul] at hmul
  have hk2 (x : R) : (-1 : R) ^ k * ((-1 : R) ^ k * x) = x := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  simp only [mul_assoc, hk2] at hmul
  simp only [← Polynomial.smul_eq_C_mul] at hmul
  exact sub_eq_iff_eq_add.mpr hmul

end CondensationIdentities

/-! ### 3. `l1Norm` difference identities for `padeDenNum` and `padeDenPoly` -/

section NormDifferences

private lemma l1Norm_C_mul {R : Type*} [NormedRing R] [NormMulClass R]
    (a : R) (P : R[X]) : (Polynomial.C a * P).l1Norm = ‖a‖ * P.l1Norm := by
  classical
  have hsub : (Polynomial.C a * P).support ⊆ P.support := fun i hi ↦
    Polynomial.mem_support_iff.mpr fun h0 ↦
      Polynomial.mem_support_iff.mp hi (by simp [Polynomial.coeff_C_mul, h0])
  rw [Polynomial.l1Norm_eq_sum_of_support_subset _ hsub,
    Polynomial.l1Norm_eq_sum_support, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeff_C_mul, norm_mul]

/-- Exact `l1Norm` identity for the Sylvester difference of adjacent unscaled Padé
denominators. -/
theorem l1Norm_padeDenNum_smul_sub {R : Type*} [NormedCommRing R] [NormMulClass R]
    (a : ℕ → R) (m k : ℕ) :
    ((padeAMatrix a m (k + 1)).det • padeDenNum a (m + 1) (k + 1) -
        (padeAMatrix a (m + 1) (k + 1)).det • padeDenNum a m (k + 1)).l1Norm =
      ‖(padeAMatrix a (m + 1) (k + 2)).det‖ * (padeDenNum a m k).l1Norm := by
  rw [padeDenNum_smul_sub_eq_det_mul_X_mul, Polynomial.smul_eq_C_mul, l1Norm_C_mul,
    mul_comm Polynomial.X, ← pow_one Polynomial.X, Polynomial.l1Norm_mul_X_pow]

/-- `l1Norm` upper bound for the Sylvester difference of adjacent unscaled Padé denominators. -/
theorem l1Norm_padeDenNum_smul_sub_le {R : Type*} [NormedCommRing R] [NormMulClass R]
    (a : ℕ → R) (m k : ℕ) :
    ((padeAMatrix a m (k + 1)).det • padeDenNum a (m + 1) (k + 1) -
        (padeAMatrix a (m + 1) (k + 1)).det • padeDenNum a m (k + 1)).l1Norm ≤
      ‖(padeAMatrix a (m + 1) (k + 2)).det‖ * (padeDenNum a m k).l1Norm :=
  (l1Norm_padeDenNum_smul_sub a m k).le

/-- Exact difference identity between adjacent Baker–Padé denominators `padeDenPoly`. -/
theorem padeDenPoly_sub_padeDenPoly_eq {K : Type*} [Field K] {a : ℕ → K} {m k : ℕ}
    (h0 : (padeAMatrix a m (k + 1)).det ≠ 0)
    (h1 : (padeAMatrix a (m + 1) (k + 1)).det ≠ 0) :
    padeDenPoly a (m + 1) (k + 1) - padeDenPoly a m (k + 1) =
      ((padeAMatrix a (m + 1) (k + 2)).det /
        ((padeAMatrix a m (k + 1)).det * (padeAMatrix a (m + 1) (k + 1)).det)) •
        (Polynomial.X * padeDenNum a m k) := by
  let d0 := (padeAMatrix a m (k + 1)).det
  let d1 := (padeAMatrix a (m + 1) (k + 1)).det
  have hd0 : d0 ≠ 0 := h0
  have hd1 : d1 ≠ 0 := h1
  have hs1 : (d0 * d1)⁻¹ * d0 = d1⁻¹ := by field_simp [hd0, hd1]
  have hs2 : (d0 * d1)⁻¹ * d1 = d0⁻¹ := by field_simp [hd0, hd1]
  rw [padeDenPoly_eq_inv_det_smul_padeDenNum h1, padeDenPoly_eq_inv_det_smul_padeDenNum h0]
  calc
    d1⁻¹ • padeDenNum a (m + 1) (k + 1) - d0⁻¹ • padeDenNum a m (k + 1)
        = (d0 * d1)⁻¹ • (d0 • padeDenNum a (m + 1) (k + 1) -
            d1 • padeDenNum a m (k + 1)) := by
          rw [smul_sub, smul_smul, smul_smul, hs1, hs2]
    _ = ((padeAMatrix a (m + 1) (k + 2)).det / (d0 * d1)) •
          (Polynomial.X * padeDenNum a m k) := by
          rw [padeDenNum_smul_sub_eq_det_mul_X_mul, smul_smul, div_eq_inv_mul]

/-- Exact `l1Norm` difference formula between adjacent Baker–Padé denominators
`padeDenPoly`. -/
theorem l1Norm_padeDenPoly_sub {K : Type*} [NormedField K] {a : ℕ → K} {m k : ℕ}
    (h0 : (padeAMatrix a m (k + 1)).det ≠ 0)
    (h1 : (padeAMatrix a (m + 1) (k + 1)).det ≠ 0) :
    (padeDenPoly a (m + 1) (k + 1) - padeDenPoly a m (k + 1)).l1Norm =
      ‖(padeAMatrix a (m + 1) (k + 2)).det‖ * (padeDenNum a m k).l1Norm /
        (‖(padeAMatrix a m (k + 1)).det‖ * ‖(padeAMatrix a (m + 1) (k + 1)).det‖) := by
  rw [padeDenPoly_sub_padeDenPoly_eq h0 h1, Polynomial.smul_eq_C_mul, l1Norm_C_mul,
    mul_comm Polynomial.X, ← pow_one Polynomial.X, Polynomial.l1Norm_mul_X_pow,
    norm_div, norm_mul, div_mul_eq_mul_div]

/-- Exact `l1Norm` formula for `padeDenPoly` in terms of `padeDenNum` and `det A_m^{(n)}`. -/
theorem l1Norm_padeDenPoly_eq_div_norm_det {K : Type*} [NormedField K] {a : ℕ → K} {m n : ℕ}
    (hA : (padeAMatrix a m n).det ≠ 0) :
    (padeDenPoly a m n).l1Norm = (padeDenNum a m n).l1Norm / ‖(padeAMatrix a m n).det‖ := by
  rw [padeDenPoly_eq_inv_det_smul_padeDenNum hA, Polynomial.smul_eq_C_mul, l1Norm_C_mul,
    norm_inv, inv_mul_eq_div]

end NormDifferences

/-! ### 4. Hadamard pole-clearing bounds for `padeAMatrix` and `padeDenNum` -/

section PoleClearing

private lemma one_sub_C_mul_X_mul_geom {R : Type*} [CommRing R] (μ : R) :
    ((1 : R⟦X⟧) - C μ * X) * mk (fun j ↦ μ ^ j) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_mk]
  cases n with
  | zero => simp [coeff_mul]
  | succ k => rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_one, pow_succ']; simp

private lemma norm_coeff_le_of_one_sub_mul_eq {R : Type*} [NormedCommRing R] [NormOneClass R]
    (μ : R) {f u : R⟦X⟧} (hu : ((1 : R⟦X⟧) - C μ * X) * f = u) {α β M : ℝ} (hM : 0 ≤ M)
    (hα0 : 0 ≤ α) (hαβ : α < β) (hμ : ‖μ‖ ≤ α) (hubd : ∀ j : ℕ, ‖u.coeff j‖ ≤ M * β ^ j) :
    ∀ n : ℕ, ‖f.coeff n‖ ≤ (M * (1 - α / β)⁻¹) * β ^ n := by
  intro n
  have hβ_pos : 0 < β := lt_of_le_of_lt hα0 hαβ
  have hf_eq : f = mk (fun j ↦ μ ^ j) * u := by
    calc
      f = 1 * f := (one_mul f).symm
      _ = (mk (fun j ↦ μ ^ j) * ((1 : R⟦X⟧) - C μ * X)) * f := by
        rw [mul_comm (mk fun j ↦ μ ^ j), one_sub_C_mul_X_mul_geom]
      _ = mk (fun j ↦ μ ^ j) * (((1 : R⟦X⟧) - C μ * X) * f) := mul_assoc _ _ _
      _ = mk (fun j ↦ μ ^ j) * u := by rw [hu]
  have hcoeff : f.coeff n = ∑ j ∈ Finset.range (n + 1), μ ^ j * u.coeff (n - j) := by
    rw [hf_eq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hsum_bd : ‖f.coeff n‖ ≤
      ∑ j ∈ Finset.range (n + 1), (M * β ^ n) * (α / β) ^ j := by
    rw [hcoeff]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : β ^ j * β ^ (n - j) = β ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hj_le]
    have hdiv : α = β * (α / β) := (mul_div_cancel₀ α hβ_pos.ne').symm
    calc
      ‖μ ^ j * u.coeff (n - j)‖ ≤ ‖μ ^ j‖ * ‖u.coeff (n - j)‖ := norm_mul_le _ _
      _ ≤ ‖μ‖ ^ j * ‖u.coeff (n - j)‖ :=
        mul_le_mul_of_nonneg_right (norm_pow_le _ _) (norm_nonneg _)
      _ ≤ α ^ j * (M * β ^ (n - j)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hμ _) (hubd (n - j))
          (norm_nonneg _) (pow_nonneg hα0 _)
      _ = (M * (β ^ j * β ^ (n - j))) * (α / β) ^ j := by
        conv_lhs => rw [hdiv, mul_pow]
        ring
      _ = (M * β ^ n) * (α / β) ^ j := by rw [hpow]
  have hgeom : ∑ j ∈ Finset.range (n + 1), (α / β) ^ j ≤ (1 - α / β)⁻¹ := by
    have hlt1 : α / β < 1 := (div_lt_one hβ_pos).mpr hαβ
    have hnonneg : 0 ≤ α / β := div_nonneg hα0 hβ_pos.le
    rw [geom_sum_eq hlt1.ne]
    have hden_pos : 0 < 1 - α / β := sub_pos.mpr hlt1
    have hnum_le : 1 - (α / β) ^ (n + 1) ≤ 1 := sub_le_self 1 (pow_nonneg hnonneg _)
    calc
      ((α / β) ^ (n + 1) - 1) / (α / β - 1)
          = (1 - (α / β) ^ (n + 1)) / (1 - α / β) := by rw [← neg_div_neg_eq]; ring
      _ ≤ 1 / (1 - α / β) := div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ = (1 - α / β)⁻¹ := one_div _
  calc
    ‖f.coeff n‖ ≤ ∑ j ∈ Finset.range (n + 1), (M * β ^ n) * (α / β) ^ j := hsum_bd
    _ = (M * β ^ n) * ∑ j ∈ Finset.range (n + 1), (α / β) ^ j :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (M * β ^ n) * (1 - α / β)⁻¹ :=
      mul_le_mul_of_nonneg_left hgeom (mul_nonneg hM (pow_nonneg hβ_pos.le _))
    _ = (M * (1 - α / β)⁻¹) * β ^ n := by ring

/-- Coefficient growth bound after dividing by a list product `∏ μ ∈ L, (1 - C μ * X)` in
`R⟦X⟧`. -/
theorem norm_coeff_le_of_list_prod_one_sub_mul_eq_series {R : Type*} [NormedCommRing R]
    [NormOneClass R] :
    ∀ (L : List R) (f u : R⟦X⟧),
      ((L.map fun μ ↦ (1 : R⟦X⟧) - C μ * X).prod) * f = u →
      ∀ {α β M : ℝ}, 0 ≤ M → 0 ≤ α → α < β → (∀ μ ∈ L, ‖μ‖ ≤ α) →
      (∀ j : ℕ, ‖u.coeff j‖ ≤ M * β ^ j) →
      ∀ n : ℕ, ‖f.coeff n‖ ≤ (M * (1 - α / β)⁻¹ ^ L.length) * β ^ n
  | [], f, u, hu, _, _, _, hM, _, _, _, hubd, n => by
    simp only [List.map_nil, List.prod_nil, one_mul] at hu
    simpa [hu] using hubd n
  | μ :: L', f, u, hu, α, β, M, hM, hα0, hαβ, hμ, hubd, n => by
    simp only [List.map_cons, List.prod_cons, mul_assoc] at hu
    have hstep := norm_coeff_le_of_one_sub_mul_eq μ hu hM hα0 hαβ
      (hμ μ List.mem_cons_self) hubd
    have hM' : 0 ≤ M * (1 - α / β)⁻¹ :=
      mul_nonneg hM (inv_nonneg.mpr (sub_nonneg.mpr ((div_lt_one (lt_of_le_of_lt hα0 hαβ)).mpr
        hαβ).le))
    have hih := norm_coeff_le_of_list_prod_one_sub_mul_eq_series L' f
      (((L'.map fun ν ↦ (1 : R⟦X⟧) - C ν * X).prod) * f) rfl hM' hα0 hαβ
      (fun ν hν ↦ hμ ν (List.mem_cons_of_mem μ hν)) hstep n
    rw [List.length_cons, pow_succ]
    exact hih.trans_eq (by ring)

private lemma coe_list_prod_one_sub_C_mul_X {R : Type*} [CommRing R] :
    ∀ L : List R,
      (((L.map fun μ ↦ (1 - Polynomial.C μ * Polynomial.X : R[X])).prod : R[X]) : R⟦X⟧) =
        (L.map fun μ ↦ (1 : R⟦X⟧) - C μ * X).prod
  | [] => by simp
  | ν :: L' => by
    simp only [List.map_cons, List.prod_cons, Polynomial.coe_mul, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X]
    rw [coe_list_prod_one_sub_C_mul_X L']

/-- Polynomial-coerced version of `norm_coeff_le_of_list_prod_one_sub_mul_eq_series`. -/
theorem norm_coeff_le_of_list_prod_one_sub_mul_eq {R : Type*} [NormedCommRing R] [NormOneClass R] :
    ∀ (L : List R) {B : R[X]}, B = (L.map fun μ ↦ 1 - Polynomial.C μ * Polynomial.X).prod →
    ∀ {f u : R⟦X⟧}, (B : R⟦X⟧) * f = u → ∀ {α β M : ℝ}, 0 ≤ M → 0 ≤ α →
    α < β → (∀ μ ∈ L, ‖μ‖ ≤ α) → (∀ j : ℕ, ‖u.coeff j‖ ≤ M * β ^ j) →
    ∀ n : ℕ, ‖f.coeff n‖ ≤ (M * (1 - α / β)⁻¹ ^ L.length) * β ^ n := by
  intro L B hB f u hu α β M hM hα0 hαβ hμ hubd n
  subst hB
  exact norm_coeff_le_of_list_prod_one_sub_mul_eq_series L f u
    ((coe_list_prod_one_sub_C_mul_X L) ▸ hu) hM hα0 hαβ hμ hubd n

private lemma norm_perm_sign_smul {α R : Type*} [Fintype α] [DecidableEq α]
    [SeminormedAddCommGroup R] (σ : Equiv.Perm α) (x : R) :
    ‖Equiv.Perm.sign σ • x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]
  · rw [h, Units.neg_smul, one_smul, norm_neg]

private lemma norm_fin_prod_le {α R : Type*} [Fintype α] [NormedCommRing R] [NormOneClass R]
    (f : α → R) : ‖∏ i : α, f i‖ ≤ ∏ i : α, ‖f i‖ := by
  classical
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

private lemma prod_fin_min_split {k q : ℕ} (lam : Fin q → ℝ) (ε : ℝ) :
    (∏ i : Fin k, if h : (i : ℕ) < q then (1 + ε) * lam ⟨i, h⟩ else 1 + ε) =
      (1 + ε) ^ k * ∏ t : Fin (min k q), lam ⟨t, lt_of_lt_of_le t.isLt (min_le_right _ _)⟩ := by
  have hfactor : (∏ i : Fin k, if h : (i : ℕ) < q then (1 + ε) * lam ⟨i, h⟩ else 1 + ε) =
      ∏ i : Fin k, (1 + ε) * if h : (i : ℕ) < q then lam ⟨i, h⟩ else 1 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  congr 1
  by_cases hkq : k ≤ q
  · have hmin : min k q = k := min_eq_left hkq
    let e : Fin (min k q) ≃ Fin k := finCongr hmin
    rw [← Equiv.prod_comp e.symm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) < q := lt_of_lt_of_le i.isLt hkq
    rw [dite_eq_left hi]
    rfl
  · have hqk : q ≤ k := le_of_not_ge hkq
    have hmin : min k q = q := min_eq_right hqk
    rw [Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ if h : i < q then lam ⟨i, h⟩ else 1) k]
    have hrange : (∏ i ∈ Finset.range k, if h : i < q then lam ⟨i, h⟩ else 1) =
        ∏ i ∈ Finset.range q, if h : i < q then lam ⟨i, h⟩ else 1 := by
      symm
      refine Finset.prod_subset (Finset.range_mono hqk) fun i _ hiq ↦ ?_
      rw [Finset.mem_range] at hiq
      rw [dite_eq_right hiq]
    rw [hrange]
    have hqprod : (∏ i ∈ Finset.range q, if h : i < q then lam ⟨i, h⟩ else 1) =
        ∏ t : Fin q, lam t := by
      rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [dite_eq_left t.isLt]
    rw [hqprod]
    let e : Fin (min k q) ≃ Fin q := finCongr hmin
    rw [← Equiv.prod_comp e]
    rfl

private lemma det_shifted_matrix_le_of_pole_clearing {R : Type*} [NormedCommRing R] [NormOneClass R]
    (a : ℕ → R) {q k : ℕ} (lam : Fin q → R)
    (hlam_anti : ∀ i j : Fin q, i ≤ j → ‖lam j‖ ≤ ‖lam i‖)
    (hlam_gt1 : ∀ i : Fin q, 1 < ‖lam i‖)
    {C₀ ε : ℝ} (hC₀ : 0 ≤ C₀) (hε : 0 < ε)
    (hbound : ∀ n : ℕ, ‖((∏ t : Fin q, (1 - Polynomial.C (lam t) * Polynomial.X) : R[X]) *
      mk a : R⟦X⟧).coeff n‖ ≤ C₀ * (1 + ε) ^ n)
    (colShift : Fin k → ℕ) (hcol : ∀ j : Fin k, colShift j ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℕ, k ≤ s →
      ‖(Matrix.of fun i j : Fin k ↦ seqCoeff a ((s : ℤ) + (i : ℤ) - (colShift j : ℤ))).det‖ ≤
        C * ((1 + ε) ^ k *
          ∏ t : Fin (min k q), ‖lam ⟨t, lt_of_lt_of_le t.isLt (min_le_right _ _)⟩‖) ^ s := by
  let B_row : Fin k → R[X] := fun i ↦
    ∏ t : Fin (min (i : ℕ) q),
      (1 - Polynomial.C (lam ⟨t, lt_of_lt_of_le t.isLt (min_le_right _ _)⟩) * Polynomial.X)
  have hB_row_deg : ∀ i : Fin k, (B_row i).natDegree ≤ (i : ℕ) := fun i ↦ by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have h1 : ∀ t : Fin (min (i : ℕ) q),
        (1 - Polynomial.C (lam ⟨t, lt_of_lt_of_le t.isLt (min_le_right _ _)⟩) *
          Polynomial.X).natDegree ≤ 1 := fun t ↦ by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    refine (Finset.sum_le_sum fun t _ ↦ h1 t).trans ?_
    simp
  have hB_row_0 : ∀ i : Fin k, (B_row i).coeff 0 = 1 := fun i ↦ by
    dsimp [B_row]
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    exact Finset.prod_eq_one fun _ _ ↦ by simp
  have hrow_bd : ∀ i : Fin k, ∃ C_i : ℝ, 0 ≤ C_i ∧ ∀ n : ℕ,
      ‖((B_row i : R⟦X⟧) * mk a).coeff n‖ ≤
        C_i * (if h : (i : ℕ) < q then (1 + ε) * ‖lam ⟨i, h⟩‖ else 1 + ε) ^ n := by
    intro i
    by_cases hiq : (i : ℕ) < q
    · rw [dite_eq_left hiq]
      let B : R[X] := ∏ t : Fin q, (1 - Polynomial.C (lam t) * Polynomial.X)
      let L_list : List R := List.ofFn fun t : Fin (q - (i : ℕ)) ↦
        lam ⟨(i : ℕ) + (t : ℕ), by omega⟩
      let C_tail : R[X] := (L_list.map fun μ ↦ 1 - Polynomial.C μ * Polynomial.X).prod
      have hsplit : B = C_tail * B_row i := by
        dsimp [B, C_tail, B_row, L_list]
        rw [List.map_ofFn, List.prod_ofFn]
        have hmin : min (i : ℕ) q = (i : ℕ) := min_eq_left hiq.le
        have heq : (i : ℕ) + (q - (i : ℕ)) = q := Nat.add_sub_of_le hiq.le
        have hprod_split :
            (∏ t : Fin q, (1 - Polynomial.C (lam t) * Polynomial.X)) =
              (∏ t : Fin (i : ℕ), (1 - Polynomial.C (lam ⟨t, lt_of_lt_of_le t.isLt hiq.le⟩) *
                Polynomial.X)) *
              (∏ t : Fin (q - (i : ℕ)),
                (1 - Polynomial.C (lam ⟨(i : ℕ) + (t : ℕ), by omega⟩) * Polynomial.X)) := by
          rw [← Equiv.prod_comp (finCongr heq), Fin.prod_univ_add]
          congr 1
        rw [hprod_split, mul_comm]
        congr 1
        let e' : Fin (min (i : ℕ) q) ≃ Fin (i : ℕ) := finCongr hmin
        rw [← Equiv.prod_comp e']
        rfl
      have hmul : (C_tail : R⟦X⟧) * ((B_row i : R⟦X⟧) * mk a) = (B : R⟦X⟧) * mk a := by
        rw [← mul_assoc, ← Polynomial.coe_mul, ← hsplit]
      let α : ℝ := ‖lam ⟨i, hiq⟩‖
      let β : ℝ := (1 + ε) * α
      have hα1 : 1 < α := hlam_gt1 ⟨i, hiq⟩
      have hα0 : 0 ≤ α := (zero_lt_one.trans hα1).le
      have hαβ : α < β := lt_mul_of_one_lt_left (zero_lt_one.trans hα1) (lt_add_of_pos_right 1 hε)
      have hβ1 : 1 < β := hα1.trans hαβ
      have hμ : ∀ μ ∈ L_list, ‖μ‖ ≤ α := fun μ hmem ↦ by
        rw [List.mem_ofFn] at hmem
        obtain ⟨t, rfl⟩ := hmem
        exact hlam_anti ⟨i, hiq⟩ ⟨(i : ℕ) + (t : ℕ), by omega⟩ (Nat.le_add_right _ _)
      have hubd : ∀ j : ℕ, ‖((B : R⟦X⟧) * mk a).coeff j‖ ≤ C₀ * β ^ j := fun j ↦ by
        refine (hbound j).trans (mul_le_mul_of_nonneg_left ?_ hC₀)
        exact pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hα1.le) j
      have hres := norm_coeff_le_of_list_prod_one_sub_mul_eq L_list rfl hmul
        hC₀ hα0 hαβ hμ hubd
      refine ⟨C₀ * (1 - α / β)⁻¹ ^ L_list.length, mul_nonneg hC₀ (pow_nonneg ?_ _), hres⟩
      exact inv_nonneg.mpr (sub_nonneg.mpr ((div_lt_one (zero_lt_one.trans hβ1)).mpr hαβ).le)
    · rw [dite_eq_right hiq]
      have hmin : min (i : ℕ) q = q := min_eq_right (le_of_not_gt hiq)
      let e : Fin (min (i : ℕ) q) ≃ Fin q := finCongr hmin
      have hBeq : B_row i = ∏ t : Fin q, (1 - Polynomial.C (lam t) * Polynomial.X) := by
        dsimp [B_row]
        rw [← Equiv.prod_comp e.symm]
        rfl
      refine ⟨C₀, hC₀, fun n ↦ hBeq ▸ hbound n⟩
  choose C_row hC_row_nn hC_row_bd using hrow_bd
  let base_i : Fin k → ℝ := fun i ↦
    if h : (i : ℕ) < q then (1 + ε) * ‖lam ⟨i, h⟩‖ else 1 + ε
  have hbase_gt1 : ∀ i : Fin k, 1 < base_i i := fun i ↦ by
    dsimp [base_i]
    split_ifs with h
    · exact (one_mul (1 : ℝ)).symm.trans_lt
        (mul_lt_mul'' (lt_add_of_pos_right 1 hε) (hlam_gt1 ⟨i, h⟩) zero_le_one zero_le_one)
    · exact lt_add_of_pos_right 1 hε
  let C_tot : ℝ := (Nat.factorial k : ℝ) * ∏ i : Fin k, C_row i * (base_i i) ^ k
  refine ⟨C_tot, mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun i _ ↦ mul_nonneg (hC_row_nn i)
      (pow_nonneg (zero_lt_one.trans (hbase_gt1 i)).le k)), fun s hs ↦ ?_⟩
  let M : Matrix (Fin k) (Fin k) R :=
    Matrix.of fun i j ↦ seqCoeff a ((s : ℤ) + (i : ℤ) - (colShift j : ℤ))
  let L_mat : Matrix (Fin k) (Fin k) R :=
    Matrix.of fun i r ↦ if (r : ℕ) ≤ (i : ℕ) then (B_row i).coeff ((i : ℕ) - (r : ℕ)) else 0
  have hL_tri : L_mat.IsLowerTriangular := fun i r hir ↦ by
    dsimp [L_mat]
    exact ite_eq_right (not_le_of_gt hir)
  have hL_det : L_mat.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L_mat hL_tri]
    exact Finset.prod_eq_one fun i _ ↦ by simp [L_mat, hB_row_0]
  have hLM : ∀ i j : Fin k,
      (L_mat * M) i j = ((B_row i : R⟦X⟧) * mk a).coeff (s + (i : ℕ) - colShift j) := by
    intro i j
    rw [Matrix.mul_apply, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    let N := s + (i : ℕ) - colShift j
    have hi_le_N : (i : ℕ) ≤ N := by have := hcol j; omega
    have hsum1 : (∑ t ∈ Finset.range (N + 1), (B_row i : R⟦X⟧).coeff t * (mk a).coeff (N - t)) =
        ∑ t ∈ Finset.range ((i : ℕ) + 1), (B_row i).coeff t * a (N - t) := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi_le_N))]
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Polynomial.coeff_coe, coeff_mk]
      · intro t ht hti
        rw [Finset.mem_range] at ht hti
        rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (hB_row_deg i) (not_lt.mp hti)), zero_mul]
    rw [hsum1, ← Fin.sum_univ_eq_sum_range]
    have hsum2 : (∑ r : Fin k, L_mat i r * M r j) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ (r : ℕ) ≤ (i : ℕ)),
          (B_row i).coeff ((i : ℕ) - (r : ℕ)) * a (s + (r : ℕ) - colShift j) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin k ↦ (r : ℕ) ≤ (i : ℕ))]
      have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ ¬ (r : ℕ) ≤ (i : ℕ)),
          L_mat i r * M r j = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hnot := (Finset.mem_filter.mp hr).2
        dsimp [L_mat]
        rw [ite_eq_right hnot, zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hri : (r : ℕ) ≤ (i : ℕ) := (Finset.mem_filter.mp hr).2
      have hnn : (0 : ℤ) ≤ (s : ℤ) + (r : ℕ) - (colShift j : ℕ) := by
        have := hcol j; omega
      have hnat : ((s : ℤ) + (r : ℕ) - (colShift j : ℕ)).toNat = s + (r : ℕ) - colShift j := by
        have := hcol j; omega
      dsimp [L_mat, M]
      rw [ite_eq_left hri, seqCoeff_of_nonneg a hnn, hnat]
    rw [hsum2]
    refine Finset.sum_bij (fun r hr ↦ ⟨(i : ℕ) - (r : ℕ), by
        have := (Finset.mem_filter.mp hr).2; omega⟩) ?_ ?_ ?_ ?_
    · intro r _; simp
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Finset.mem_filter.mp hr₁).2
      have h2 := (Finset.mem_filter.mp hr₂).2
      have hval := congrArg Fin.val heq
      ext; dsimp at hval; omega
    · intro t _
      have ht : (t : ℕ) < (i : ℕ) + 1 := t.isLt
      have hi : (i : ℕ) < k := i.isLt
      refine ⟨⟨(i : ℕ) - (t : ℕ), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change (i : ℕ) - (t : ℕ) ≤ (i : ℕ); exact Nat.sub_le _ _
      · ext; dsimp; omega
    · intro r hr
      have hri := (Finset.mem_filter.mp hr).2
      have hcj := hcol j
      have hsub : N - ((i : ℕ) - (r : ℕ)) = s + (r : ℕ) - colShift j := by dsimp [N]; omega
      simp [hsub]
  have hMdet : M.det = (L_mat * M).det := by rw [Matrix.det_mul, hL_det, one_mul]
  rw [hMdet, Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hperm_bd : ∀ σ : Equiv.Perm (Fin k),
      ‖Equiv.Perm.sign σ • ∏ j : Fin k, (L_mat * M) (σ j) j‖ ≤
        (∏ i : Fin k, C_row i * (base_i i) ^ k) *
          ((1 + ε) ^ k * ∏ t : Fin (min k q),
            ‖lam ⟨t, lt_of_lt_of_le t.isLt (min_le_right _ _)⟩‖) ^ s := by
    intro σ
    rw [norm_perm_sign_smul]
    refine (norm_fin_prod_le _).trans ?_
    have hfac : ∀ j : Fin k, ‖(L_mat * M) (σ j) j‖ ≤
        (C_row (σ j) * (base_i (σ j)) ^ k) * (base_i (σ j)) ^ s := by
      intro j
      rw [hLM (σ j) j]
      refine (hC_row_bd (σ j) _).trans ?_
      have hexp : s + ((σ j : Fin k) : ℕ) - colShift j ≤ k + s := by omega
      have hpow : (base_i (σ j)) ^ (s + ((σ j : Fin k) : ℕ) - colShift j) ≤
          (base_i (σ j)) ^ (k + s) :=
        pow_le_pow_right₀ (hbase_gt1 (σ j)).le hexp
      rw [pow_add] at hpow
      calc
        C_row (σ j) * (base_i (σ j)) ^ (s + ((σ j : Fin k) : ℕ) - colShift j)
            ≤ C_row (σ j) * ((base_i (σ j)) ^ k * (base_i (σ j)) ^ s) :=
          mul_le_mul_of_nonneg_left hpow (hC_row_nn (σ j))
        _ = (C_row (σ j) * (base_i (σ j)) ^ k) * (base_i (σ j)) ^ s := by ring
    refine (Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ hfac j).trans ?_
    rw [Finset.prod_mul_distrib, Equiv.prod_comp σ (fun i ↦ C_row i * (base_i i) ^ k),
      Equiv.prod_comp σ (fun i ↦ (base_i i) ^ s), Finset.prod_pow]
    have hbase_prod : (∏ i : Fin k, base_i i) = (1 + ε) ^ k *
        ∏ t : Fin (min k q), ‖lam ⟨t, lt_of_lt_of_le t.isLt (min_le_right _ _)⟩‖ :=
      prod_fin_min_split (fun t ↦ ‖lam t‖) ε
    rw [hbase_prod]
  calc
    ∑ σ : Equiv.Perm (Fin k), ‖Equiv.Perm.sign σ • ∏ j : Fin k, (L_mat * M) (σ j) j‖
        ≤ ∑ _σ : Equiv.Perm (Fin k),
            (∏ i : Fin k, C_row i * (base_i i) ^ k) *
              ((1 + ε) ^ k * ∏ t : Fin (min k q),
                ‖lam ⟨t, lt_of_lt_of_le t.isLt (min_le_right _ _)⟩‖) ^ s :=
      Finset.sum_le_sum fun σ _ ↦ hperm_bd σ
    _ = C_tot * ((1 + ε) ^ k * ∏ t : Fin (min k q),
          ‖lam ⟨t, lt_of_lt_of_le t.isLt (min_le_right _ _)⟩‖) ^ s := by
      simp [C_tot, Fintype.card_perm, Fintype.card_fin, ← mul_assoc]

/-- Hadamard pole-clearing upper bound for `‖(padeAMatrix a m k).det‖` across all `m : ℕ`. -/
theorem norm_det_padeAMatrix_le_of_pole_clearing {R : Type*} [NormedCommRing R] [NormOneClass R]
    (a : ℕ → R) {q k : ℕ} (lam : Fin q → R)
    (hlam_anti : ∀ i j : Fin q, i ≤ j → ‖lam j‖ ≤ ‖lam i‖)
    (hlam_gt1 : ∀ i : Fin q, 1 < ‖lam i‖)
    {C₀ ε : ℝ} (hC₀ : 0 ≤ C₀) (hε : 0 < ε)
    (hbound : ∀ n : ℕ, ‖((∏ t : Fin q, (1 - Polynomial.C (lam t) * Polynomial.X) : R[X]) *
      mk a : R⟦X⟧).coeff n‖ ≤ C₀ * (1 + ε) ^ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      ‖(padeAMatrix a m k).det‖ ≤
        C * ((1 + ε) ^ k *
          ∏ t : Fin (min k q), ‖lam ⟨t, lt_of_lt_of_le t.isLt (min_le_right _ _)⟩‖) ^ m := by
  obtain ⟨C₁, hC₁, hbig⟩ := det_shifted_matrix_le_of_pole_clearing a lam hlam_anti hlam_gt1
    hC₀ hε hbound (fun j : Fin k ↦ (j : ℕ)) (fun j ↦ Nat.le_of_lt j.isLt)
  let base : ℝ := (1 + ε) ^ k *
    ∏ t : Fin (min k q), ‖lam ⟨t, lt_of_lt_of_le t.isLt (min_le_right _ _)⟩‖
  have hbase_pos : 0 < base := mul_pos (pow_pos (by linarith) k)
    (Finset.prod_pos fun t _ ↦ zero_lt_one.trans (hlam_gt1 _))
  let C_fin : ℝ := (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
    (fun m ↦ ‖(padeAMatrix a m k).det‖ / base ^ m)
  refine ⟨max C₁ C_fin, hC₁.trans (le_max_left _ _), fun m ↦ ?_⟩
  by_cases hm : k ≤ m
  · have hmat : padeAMatrix a m k =
        Matrix.of fun i j : Fin k ↦ seqCoeff a ((m : ℤ) + (i : ℤ) - ((j : ℕ) : ℤ)) := by
      ext i j; simp [padeAMatrix_apply]
    rw [hmat]
    exact (hbig m hm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg hbase_pos.le m))
  · have hm_lt : m < k + 1 := Nat.lt_succ_of_lt (Nat.lt_of_not_ge hm)
    have hle_fin : ‖(padeAMatrix a m k).det‖ / base ^ m ≤ C_fin :=
      Finset.le_sup' (fun j ↦ ‖(padeAMatrix a j k).det‖ / base ^ j) (Finset.mem_range.mpr hm_lt)
    have hpow_pos : 0 < base ^ m := pow_pos hbase_pos m
    calc
      ‖(padeAMatrix a m k).det‖ = (‖(padeAMatrix a m k).det‖ / base ^ m) * base ^ m :=
        (div_mul_cancel₀ _ hpow_pos.ne').symm
      _ ≤ max C₁ C_fin * base ^ m :=
        mul_le_mul_of_nonneg_right (hle_fin.trans (le_max_right _ _)) hpow_pos.le

/-- Hadamard pole-clearing upper bound for the column-deleted `padeTMatrix` minors. -/
theorem norm_det_padeTMatrix_submatrix_le_of_pole_clearing {R : Type*} [NormedCommRing R]
    [NormOneClass R] (a : ℕ → R) {q k : ℕ} (lam : Fin q → R)
    (hlam_anti : ∀ i j : Fin q, i ≤ j → ‖lam j‖ ≤ ‖lam i‖)
    (hlam_gt1 : ∀ i : Fin q, 1 < ‖lam i‖)
    {C₀ ε : ℝ} (hC₀ : 0 ≤ C₀) (hε : 0 < ε)
    (hbound : ∀ n : ℕ, ‖((∏ t : Fin q, (1 - Polynomial.C (lam t) * Polynomial.X) : R[X]) *
      mk a : R⟦X⟧).coeff n‖ ≤ C₀ * (1 + ε) ^ n)
    (r : Fin (k + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      ‖((padeTMatrix a m k).submatrix id r.succAbove).det‖ ≤
        C * ((1 + ε) ^ k *
          ∏ t : Fin (min k q), ‖lam ⟨t, lt_of_lt_of_le t.isLt (min_le_right _ _)⟩‖) ^ m := by
  let colShift : Fin k → ℕ := fun j ↦ (r.succAbove j : ℕ)
  have hcol : ∀ j : Fin k, colShift j ≤ k := fun j ↦ Nat.lt_succ_iff.mp (r.succAbove j).isLt
  obtain ⟨C₁, hC₁, hbig⟩ := det_shifted_matrix_le_of_pole_clearing a lam hlam_anti hlam_gt1
    hC₀ hε hbound colShift hcol
  let base : ℝ := (1 + ε) ^ k *
    ∏ t : Fin (min k q), ‖lam ⟨t, lt_of_lt_of_le t.isLt (min_le_right _ _)⟩‖
  have hbase_pos : 0 < base := mul_pos (pow_pos (by linarith) k)
    (Finset.prod_pos fun t _ ↦ zero_lt_one.trans (hlam_gt1 _))
  let C_fin : ℝ := (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
    (fun m ↦ ‖((padeTMatrix a m k).submatrix id r.succAbove).det‖ / base ^ m)
  refine ⟨max (C₁ * base) C_fin, (mul_nonneg hC₁ hbase_pos.le).trans (le_max_left _ _), fun m ↦ ?_⟩
  by_cases hm : k ≤ m + 1
  · have hmat : (padeTMatrix a m k).submatrix id r.succAbove =
        Matrix.of fun i j : Fin k ↦
          seqCoeff a (((m + 1 : ℕ) : ℤ) + (i : ℤ) - (colShift j : ℤ)) := by
      ext i j; simp [padeTMatrix_apply, colShift]
    rw [hmat]
    calc
      ‖(Matrix.of fun i j : Fin k ↦
          seqCoeff a (((m + 1 : ℕ) : ℤ) + (i : ℤ) - (colShift j : ℤ))).det‖
          ≤ C₁ * base ^ (m + 1) := hbig (m + 1) hm
      _ = (C₁ * base) * base ^ m := by rw [pow_succ]; ring
      _ ≤ max (C₁ * base) C_fin * base ^ m :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hbase_pos.le m)
  · have hm_lt : m < k + 1 := by omega
    have hle_fin : ‖((padeTMatrix a m k).submatrix id r.succAbove).det‖ / base ^ m ≤ C_fin :=
      Finset.le_sup' (fun j ↦ ‖((padeTMatrix a j k).submatrix id r.succAbove).det‖ / base ^ j)
        (Finset.mem_range.mpr hm_lt)
    have hpow_pos : 0 < base ^ m := pow_pos hbase_pos m
    calc
      ‖((padeTMatrix a m k).submatrix id r.succAbove).det‖
          = (‖((padeTMatrix a m k).submatrix id r.succAbove).det‖ / base ^ m) * base ^ m :=
        (div_mul_cancel₀ _ hpow_pos.ne').symm
      _ ≤ max (C₁ * base) C_fin * base ^ m :=
        mul_le_mul_of_nonneg_right (hle_fin.trans (le_max_right _ _)) hpow_pos.le

/-- Hadamard pole-clearing `l1Norm` upper bound for the unscaled Padé denominator
`padeDenNum a m k` across all `m : ℕ`. -/
theorem l1Norm_padeDenNum_le_of_pole_clearing {R : Type*} [NormedCommRing R] [NormOneClass R]
    (a : ℕ → R) {q k : ℕ} (lam : Fin q → R)
    (hlam_anti : ∀ i j : Fin q, i ≤ j → ‖lam j‖ ≤ ‖lam i‖)
    (hlam_gt1 : ∀ i : Fin q, 1 < ‖lam i‖)
    {C₀ ε : ℝ} (hC₀ : 0 ≤ C₀) (hε : 0 < ε)
    (hbound : ∀ n : ℕ, ‖((∏ t : Fin q, (1 - Polynomial.C (lam t) * Polynomial.X) : R[X]) *
      mk a : R⟦X⟧).coeff n‖ ≤ C₀ * (1 + ε) ^ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      (padeDenNum a m k).l1Norm ≤
        C * ((1 + ε) ^ k *
          ∏ t : Fin (min k q), ‖lam ⟨t, lt_of_lt_of_le t.isLt (min_le_right _ _)⟩‖) ^ m := by
  choose C_col hC_col_nn hC_col_bd using
    norm_det_padeTMatrix_submatrix_le_of_pole_clearing a lam hlam_anti hlam_gt1 hC₀ hε hbound
  refine ⟨∑ r : Fin (k + 1), C_col r, Finset.sum_nonneg fun r _ ↦ hC_col_nn r, fun m ↦ ?_⟩
  have hsupp : (padeDenNum a m k).support ⊆ Finset.range (k + 1) := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le <| by
      by_contra! hgt
      exact (Polynomial.mem_support_iff.mp hj)
        (Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_padeDenNum_le a m k) hgt)))
  rw [Polynomial.l1Norm_eq_sum_of_support_subset _ hsupp, ← Fin.sum_univ_eq_sum_range,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [coeff_padeDenNum, dite_eq_left r.isLt]
  rcases Nat.even_or_odd (r : ℕ) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hsign : (-1 : R) ^ (r : ℕ) = 1 := by
      rw [ht, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hsign, one_mul]
    exact hC_col_bd r m
  · have hsign : (-1 : R) ^ (r : ℕ) = -1 := by
      rw [ht, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    rw [hsign, neg_one_mul, norm_neg]
    exact hC_col_bd r m

end PoleClearing

end PaperLib.PowerSeries

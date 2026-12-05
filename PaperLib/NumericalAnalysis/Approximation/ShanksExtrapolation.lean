module

public import PaperLib.NumericalAnalysis.Approximation.PadeToeplitz
public import Mathlib.Analysis.Polynomial.Basic

import TauCeti.GroupTheory.Perm.Inversion

/-!
# Shanks Sequence Extrapolation, Bordered Padé Determinants, and Diagonal Strong-Coupling Limits

This module develops two closely linked extrapolation tools for sequences and formal power series:
the Aitken–Shanks sequence transformation (`NumericalAnalysis.shanksTransform`) and the
bordered-determinant and Hankel representations of univariate $[m/n]$-Padé approximants
(`PowerSeries.padeBorderedDenMatrix`, `PowerSeries.padeBorderedNumMatrix`,
`PowerSeries.seqHankelMatrix`, and `PowerSeries.borderedHankelMatrix`), culminating in the exact
Hankel determinant ratio for the diagonal $[n/n]$-Padé strong-coupling limit as $x \to +\infty$.

## Main declarations

* `NumericalAnalysis.shanksTransform`, `NumericalAnalysis.shanksTransform_def`,
  `NumericalAnalysis.shanksTransform_zero`, `NumericalAnalysis.shanksTransform_succ`,
  `NumericalAnalysis.shanksTransform_eq_aitken_succ`,
  `NumericalAnalysis.shanksTransform_eq_aitken_pred`,
  `NumericalAnalysis.shanksTransform_const_add`, `NumericalAnalysis.shanksTransform_smul`,
  `NumericalAnalysis.shanksTransform_geom`, `NumericalAnalysis.shanksTransform_const_add_geom_two`:
  three-term Shanks transformation over a field, Aitken $\Delta^2$ identities, exact geometric
  recovery on $L + Z q^k$, and exact two-exponential residual identity.
* `PowerSeries.padePartialSum`, `PowerSeries.padeBorderedDenMatrix`,
  `PowerSeries.padeBorderedNumMatrix`, `PowerSeries.padeBorderedDenMatrix_det_eq_sum`,
  `PowerSeries.padeBorderedNumMatrix_det_eq_sum`, `PowerSeries.padeBorderedDenMatrix_det`,
  `PowerSeries.padeBorderedNumMatrix_det`, `PowerSeries.padeBorderedDenMatrix_det_ne_zero_iff`,
  `PowerSeries.padeBorderedNum_div_den_eq`: bordered-determinant formulas for
  `PowerSeries.padeDenPoly` and `PowerSeries.padeNumPoly` and their ratio.
* `PowerSeries.seqHankelMatrix`, `PowerSeries.borderedHankelMatrix`,
  `PowerSeries.padeAMatrix_succ_det_eq_seqHankelMatrix`,
  `PowerSeries.padeAMatrix_diag_succ_det_eq_seqHankelMatrix`,
  `PowerSeries.seqHankelMatrix_succ_det_eq`, `PowerSeries.padeDiagonalStrongLimit_tendsto`,
  `PowerSeries.padeBorderedDiagonalStrongLimit_tendsto`,
  `PowerSeries.padeDiagonalStrongLimit_sub_const_eq_borderedHankel`: Toeplitz–Hankel
  identifications and diagonal $[n/n]$-Padé strong-coupling limit as $x \to +\infty$.
-/

public section

/-! ### 1. Aitken–Shanks sequence extrapolation -/

namespace NumericalAnalysis

section Shanks

variable {K : Type*} [Field K]

/-- Three-term Shanks (Aitken $\Delta^2$) sequence transformation of `a : ℕ → K` at index `n`,
returning `0` at `n = 0` and `(a (n + 1) * a (n - 1) - a n ^ 2) / (a (n + 1) + a (n - 1) - 2 * a n)`
for `n ≥ 1`. -/
def shanksTransform (a : ℕ → K) (n : ℕ) : K :=
  if n = 0 then 0 else
    (a (n + 1) * a (n - 1) - a n ^ 2) / (a (n + 1) + a (n - 1) - 2 * a n)

/-- Definitional formula for `NumericalAnalysis.shanksTransform`. -/
theorem shanksTransform_def (a : ℕ → K) (n : ℕ) :
    shanksTransform a n =
      if n = 0 then 0 else
        (a (n + 1) * a (n - 1) - a n ^ 2) / (a (n + 1) + a (n - 1) - 2 * a n) := by
  rfl

@[simp, grind =]
theorem shanksTransform_zero (a : ℕ → K) : shanksTransform a 0 = 0 := by
  simp [shanksTransform_def]

@[simp, grind =]
theorem shanksTransform_succ (a : ℕ → K) (n : ℕ) :
    shanksTransform a (n + 1) =
      (a (n + 2) * a n - a (n + 1) ^ 2) / (a (n + 2) + a n - 2 * a (n + 1)) := by
  rw [shanksTransform_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n),
    Nat.add_sub_cancel]

/-- Explicit formula for `shanksTransform a n` when `1 ≤ n`. -/
theorem shanksTransform_of_pos (a : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    shanksTransform a n =
      (a (n + 1) * a (n - 1) - a n ^ 2) / (a (n + 1) + a (n - 1) - 2 * a n) := by
  rw [shanksTransform_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hn)]

/-- Aitken $\Delta^2$ increment form centered at `a (n + 1)`. -/
theorem shanksTransform_eq_aitken_succ (a : ℕ → K) {n : ℕ} (hn : 1 ≤ n)
    (hden : a (n + 1) + a (n - 1) - 2 * a n ≠ 0) :
    shanksTransform a n =
      a (n + 1) - (a (n + 1) - a n) ^ 2 / (a (n + 1) + a (n - 1) - 2 * a n) := by
  rw [shanksTransform_of_pos a hn]
  have hid : a (n + 1) * a (n - 1) - a n ^ 2 =
      a (n + 1) * (a (n + 1) + a (n - 1) - 2 * a n) - (a (n + 1) - a n) ^ 2 := by ring
  rw [hid, sub_div, mul_div_cancel_right₀ _ hden]

/-- Aitken $\Delta^2$ increment form centered at `a (n - 1)`. -/
theorem shanksTransform_eq_aitken_pred (a : ℕ → K) {n : ℕ} (hn : 1 ≤ n)
    (hden : a (n + 1) + a (n - 1) - 2 * a n ≠ 0) :
    shanksTransform a n =
      a (n - 1) - (a n - a (n - 1)) ^ 2 / (a (n + 1) + a (n - 1) - 2 * a n) := by
  rw [shanksTransform_of_pos a hn]
  have hid : a (n + 1) * a (n - 1) - a n ^ 2 =
      a (n - 1) * (a (n + 1) + a (n - 1) - 2 * a n) - (a n - a (n - 1)) ^ 2 := by ring
  rw [hid, sub_div, mul_div_cancel_right₀ _ hden]

/-- Constant-shift equivariance of `shanksTransform` when the second difference is nonzero. -/
theorem shanksTransform_const_add (L : K) (a : ℕ → K) {n : ℕ} (hn : 1 ≤ n)
    (hden : a (n + 1) + a (n - 1) - 2 * a n ≠ 0) :
    shanksTransform (fun k ↦ L + a k) n = L + shanksTransform a n := by
  rw [shanksTransform_of_pos _ hn, shanksTransform_of_pos a hn]
  have hden' : (L + a (n + 1)) + (L + a (n - 1)) - 2 * (L + a n) =
      a (n + 1) + a (n - 1) - 2 * a n := by ring
  have hnum' : (L + a (n + 1)) * (L + a (n - 1)) - (L + a n) ^ 2 =
      L * (a (n + 1) + a (n - 1) - 2 * a n) + (a (n + 1) * a (n - 1) - a n ^ 2) := by ring
  rw [hden', hnum', add_div, mul_div_cancel_right₀ _ hden]

/-- Scalar homogeneity of `shanksTransform` over any field. -/
theorem shanksTransform_smul (c : K) (a : ℕ → K) (n : ℕ) :
    shanksTransform (fun k ↦ c * a k) n = c * shanksTransform a n := by
  rcases n with _ | n
  · simp
  · by_cases hc : c = 0
    · simp [hc]
    · simp only [shanksTransform_succ]
      rw [show c * a (n + 2) * (c * a n) - (c * a (n + 1)) ^ 2 =
          c * (c * (a (n + 2) * a n - a (n + 1) ^ 2)) by ring,
        show c * a (n + 2) + c * a n - 2 * (c * a (n + 1)) =
          c * (a (n + 2) + a n - 2 * a (n + 1)) by ring,
        mul_div_mul_left _ _ hc, mul_div_assoc]

/-- **Exact geometric extrapolation theorem**: for `a k = L + Z * q ^ k` with `Z ≠ 0`, `q ≠ 0`,
`q ≠ 1`, and `1 ≤ n`, the second difference `a (n + 1) + a (n - 1) - 2 * a n` is nonzero and
`shanksTransform a n = L` identically. -/
theorem shanksTransform_geom {a : ℕ → K} {L Z q : K} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ k, a k = L + Z * q ^ k) (hZ : Z ≠ 0) (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    a (n + 1) + a (n - 1) - 2 * a n ≠ 0 ∧ shanksTransform a n = L := by
  rcases n with _ | m
  · omega
  · have hden_eq : a (m + 2) + a m - 2 * a (m + 1) = Z * q ^ m * (q - 1) ^ 2 := by
      rw [ha (m + 2), ha m, ha (m + 1), pow_add, pow_add, pow_one]
      ring
    have hden_ne : a (m + 2) + a m - 2 * a (m + 1) ≠ 0 := by
      rw [hden_eq]
      exact mul_ne_zero (mul_ne_zero hZ (pow_ne_zero m hq0)) (pow_ne_zero 2 (sub_ne_zero.mpr hq1))
    refine ⟨hden_ne, ?_⟩
    rw [shanksTransform_succ, hden_eq]
    have hnum_eq : a (m + 2) * a m - a (m + 1) ^ 2 = L * (Z * q ^ m * (q - 1) ^ 2) := by
      rw [ha (m + 2), ha m, ha (m + 1), pow_add, pow_add, pow_one]
      ring
    rw [hnum_eq, mul_div_cancel_right₀ _ (hden_eq ▸ hden_ne)]

/-- Exact two-exponential error identity for the Shanks transform of
`a k = L + Z₁ * q₁ ^ k + Z₂ * q₂ ^ k` when `1 ≤ n` and the second difference is nonzero. -/
theorem shanksTransform_const_add_geom_two {a : ℕ → K} {L Z₁ Z₂ q₁ q₂ : K} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ k, a k = L + Z₁ * q₁ ^ k + Z₂ * q₂ ^ k)
    (hden : Z₁ * q₁ ^ (n - 1) * (q₁ - 1) ^ 2 + Z₂ * q₂ ^ (n - 1) * (q₂ - 1) ^ 2 ≠ 0) :
    shanksTransform a n - L =
      (Z₁ * Z₂ * q₁ ^ (n - 1) * q₂ ^ (n - 1) * (q₁ - q₂) ^ 2) /
        (Z₁ * q₁ ^ (n - 1) * (q₁ - 1) ^ 2 + Z₂ * q₂ ^ (n - 1) * (q₂ - 1) ^ 2) := by
  rcases n with _ | m
  · omega
  · simp only [Nat.add_sub_cancel] at hden ⊢
    have hden_eq : a (m + 2) + a m - 2 * a (m + 1) =
        Z₁ * q₁ ^ m * (q₁ - 1) ^ 2 + Z₂ * q₂ ^ m * (q₂ - 1) ^ 2 := by
      rw [ha (m + 2), ha m, ha (m + 1)]
      simp only [pow_add, pow_one]
      ring
    have hnum_eq : a (m + 2) * a m - a (m + 1) ^ 2 =
        L * (Z₁ * q₁ ^ m * (q₁ - 1) ^ 2 + Z₂ * q₂ ^ m * (q₂ - 1) ^ 2) +
          Z₁ * Z₂ * q₁ ^ m * q₂ ^ m * (q₁ - q₂) ^ 2 := by
      rw [ha (m + 2), ha m, ha (m + 1)]
      simp only [pow_add, pow_one]
      ring
    rw [shanksTransform_succ, hden_eq, hnum_eq, add_div, mul_div_cancel_right₀ _ hden,
      add_sub_cancel_left]

end Shanks

end NumericalAnalysis

/-! ### 2. Bordered-determinant formulas for $[m/n]$-Padé approximants -/

namespace PowerSeries

open scoped Matrix Polynomial PowerSeries

section BorderedPade

section
variable {R : Type*} [CommRing R]

/-- Truncated polynomial partial sum `∑_{p=0}^{L} a_p x^p` for `L ≥ 0`, and `0` for `L < 0`. -/
def padePartialSum (a : ℕ → R) (L : ℤ) (x : R) : R :=
  if 0 ≤ L then ∑ p ∈ Finset.range (L.toNat + 1), a p * x ^ p else 0

/-- Definitional expansion of `PowerSeries.padePartialSum`. -/
theorem padePartialSum_def (a : ℕ → R) (L : ℤ) (x : R) : padePartialSum a L x =
    if 0 ≤ L then ∑ p ∈ Finset.range (L.toNat + 1), a p * x ^ p else 0 := by rfl

@[simp, grind =]
theorem padePartialSum_of_nonneg (a : ℕ → R) {L : ℤ} (hL : 0 ≤ L) (x : R) :
    padePartialSum a L x = ∑ p ∈ Finset.range (L.toNat + 1), a p * x ^ p := by
  rw [padePartialSum_def, ite_eq_left_iff.mpr fun h ↦ absurd hL h]

@[simp, grind =]
theorem padePartialSum_of_neg (a : ℕ → R) {L : ℤ} (hL : L < 0) (x : R) :
    padePartialSum a L x = 0 := by
  rw [padePartialSum_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hL)]

/-- On `L : ℕ`, `padePartialSum a L x` is `∑ p ∈ Finset.range (L + 1), a p * x ^ p`. -/
theorem padePartialSum_ofNat (a : ℕ → R) (L : ℕ) (x : R) :
    padePartialSum a (L : ℤ) x = ∑ p ∈ Finset.range (L + 1), a p * x ^ p := by simp

/-- The `(n + 1) × (n + 1)` Baker–Graves-Morris bordered determinant matrix for the $[m/n]$-Padé
denominator polynomial evaluated at `x`. -/
def padeBorderedDenMatrix (a : ℕ → R) (m n : ℕ) (x : R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of (Fin.cons (fun j : Fin (n + 1) ↦ x ^ (n - (j : ℕ)))
    (fun (i : Fin n) (j : Fin (n + 1)) ↦
      seqCoeff a ((m : ℤ) - (n : ℤ) + 1 + (i : ℤ) + (j : ℤ))))

/-- Definitional expansion of `PowerSeries.padeBorderedDenMatrix`. -/
theorem padeBorderedDenMatrix_def (a : ℕ → R) (m n : ℕ) (x : R) :
    padeBorderedDenMatrix a m n x =
      Matrix.of (Fin.cons (fun j : Fin (n + 1) ↦ x ^ (n - (j : ℕ)))
        (fun (i : Fin n) (j : Fin (n + 1)) ↦
          seqCoeff a ((m : ℤ) - (n : ℤ) + 1 + (i : ℤ) + (j : ℤ)))) := by rfl

@[simp, grind =]
theorem padeBorderedDenMatrix_zero (a : ℕ → R) (m n : ℕ) (x : R) (j : Fin (n + 1)) :
    padeBorderedDenMatrix a m n x 0 j = x ^ (n - (j : ℕ)) := by rfl

@[simp, grind =]
theorem padeBorderedDenMatrix_succ (a : ℕ → R) (m n : ℕ) (x : R) (i : Fin n) (j : Fin (n + 1)) :
    padeBorderedDenMatrix a m n x i.succ j =
      seqCoeff a ((m : ℤ) - (n : ℤ) + 1 + (i : ℤ) + (j : ℤ)) := by rfl

/-- The `(n + 1) × (n + 1)` Baker–Graves-Morris bordered determinant matrix for the $[m/n]$-Padé
numerator polynomial evaluated at `x`. -/
def padeBorderedNumMatrix (a : ℕ → R) (m n : ℕ) (x : R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of (Fin.cons
    (fun j : Fin (n + 1) ↦
      x ^ (n - (j : ℕ)) * padePartialSum a ((m : ℤ) - (n : ℤ) + (j : ℤ)) x)
    (fun (i : Fin n) (j : Fin (n + 1)) ↦
      seqCoeff a ((m : ℤ) - (n : ℤ) + 1 + (i : ℤ) + (j : ℤ))))

/-- Definitional expansion of `PowerSeries.padeBorderedNumMatrix`. -/
theorem padeBorderedNumMatrix_def (a : ℕ → R) (m n : ℕ) (x : R) :
    padeBorderedNumMatrix a m n x =
      Matrix.of (Fin.cons
        (fun j : Fin (n + 1) ↦
          x ^ (n - (j : ℕ)) * padePartialSum a ((m : ℤ) - (n : ℤ) + (j : ℤ)) x)
        (fun (i : Fin n) (j : Fin (n + 1)) ↦
          seqCoeff a ((m : ℤ) - (n : ℤ) + 1 + (i : ℤ) + (j : ℤ)))) := by rfl

@[simp, grind =]
theorem padeBorderedNumMatrix_zero (a : ℕ → R) (m n : ℕ) (x : R) (j : Fin (n + 1)) :
    padeBorderedNumMatrix a m n x 0 j =
      x ^ (n - (j : ℕ)) * padePartialSum a ((m : ℤ) - (n : ℤ) + (j : ℤ)) x := by rfl

@[simp, grind =]
theorem padeBorderedNumMatrix_succ (a : ℕ → R) (m n : ℕ) (x : R) (i : Fin n) (j : Fin (n + 1)) :
    padeBorderedNumMatrix a m n x i.succ j =
      seqCoeff a ((m : ℤ) - (n : ℤ) + 1 + (i : ℤ) + (j : ℤ)) := by rfl

private lemma det_eq_neg_one_pow_mul_det_submatrix_revPerm {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    M.det = (-1 : R) ^ (n * (n - 1) / 2) * (M.submatrix id Fin.revPerm).det := by
  have hperm := Matrix.det_permute' (Fin.revPerm : Equiv.Perm (Fin n)) M
  rw [Fin.sign_revPerm, Nat.choose_two_right] at hperm
  have hcast : ((((-1 : ℤˣ) ^ (n * (n - 1) / 2) : ℤˣ) : ℤ) : R) =
      (-1 : R) ^ (n * (n - 1) / 2) := by push_cast; rfl
  rw [hcast] at hperm
  calc M.det = ((-1 : R) ^ (n * (n - 1) / 2) * (-1 : R) ^ (n * (n - 1) / 2)) * M.det := by
        rw [← mul_pow]; norm_num
    _ = (-1 : R) ^ (n * (n - 1) / 2) * (M.submatrix id Fin.revPerm).det := by
        rw [mul_assoc, ← hperm]

private lemma padeBorderedDenMatrix_submatrix_revPerm_zero (a : ℕ → R) (m n : ℕ) (x : R)
    (k : Fin (n + 1)) :
    (padeBorderedDenMatrix a m n x).submatrix id Fin.revPerm 0 k = x ^ (k : ℕ) := by
  simp only [Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, padeBorderedDenMatrix_zero,
    Fin.val_rev]
  congr 1; omega

private lemma padeBorderedMatrix_succ_revPerm (a : ℕ → R) (m n : ℕ) (i : Fin n)
    (k : Fin (n + 1)) :
    seqCoeff a ((m : ℤ) - (n : ℤ) + 1 + (i : ℤ) + ((Fin.revPerm k : Fin (n + 1)) : ℤ)) =
      padeTMatrix a m n i k := by
  simp only [Fin.revPerm_apply, Fin.val_rev, padeTMatrix_apply]; congr 1; omega

private lemma mul_padePartialSum_eq_sum_padeCMatrix (a : ℕ → R) (m n : ℕ) (x : R)
    (k : Fin (n + 1)) :
    x ^ (k : ℕ) * padePartialSum a ((m : ℤ) - (k : ℤ)) x =
      ∑ d : Fin (m + 1), x ^ (d : ℕ) * padeCMatrix a m n d k := by
  simp_rw [padeCMatrix_apply]
  by_cases hkm : (k : ℕ) ≤ m
  · have hnonneg : (0 : ℤ) ≤ (m : ℤ) - (k : ℤ) := by omega
    have htoNat : ((m : ℤ) - (k : ℤ)).toNat = m - k := by omega
    rw [padePartialSum_of_nonneg a hnonneg, htoNat, Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun d ↦ x ^ d * seqCoeff a ((d : ℤ) - (k : ℤ)))]
    have hfilter :
        (∑ d ∈ Finset.range (m + 1), x ^ d * seqCoeff a ((d : ℤ) - (k : ℤ))) =
        ∑ d ∈ Finset.range (m + 1), if (k : ℕ) ≤ d then x ^ d * a (d - k) else 0 := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hkd : (k : ℕ) ≤ d
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkd h, seqCoeff_of_nonneg a (by omega),
          show ((d : ℤ) - (k : ℤ)).toNat = d - k by omega]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkd, seqCoeff_of_neg a (by omega), mul_zero]
    rw [hfilter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ ↦ p + k) ?_ ?_ ?_ ?_
    · intro p hp; have hplt : p < m - k + 1 := Finset.mem_range.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    · intro p₁ _ p₂ _ hp; omega
    · intro d hd; obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
      have hdlt : d < m + 1 := Finset.mem_range.mp hd1
      exact ⟨d - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro p _; rw [Nat.add_sub_cancel, pow_add]; ring
  · rw [padePartialSum_of_neg a (by omega), mul_zero, eq_comm]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [seqCoeff_of_neg a (by omega), mul_zero]

private lemma padeBorderedNumMatrix_submatrix_revPerm_zero (a : ℕ → R) (m n : ℕ) (x : R)
    (k : Fin (n + 1)) :
    (padeBorderedNumMatrix a m n x).submatrix id Fin.revPerm 0 k =
      ∑ d : Fin (m + 1), x ^ (d : ℕ) * padeCMatrix a m n d k := by
  simp only [Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, padeBorderedNumMatrix_zero,
    Fin.val_rev]
  have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
  have h1 : n - (n + 1 - ((k : ℕ) + 1)) = (k : ℕ) := by omega
  have h2 : (m : ℤ) - (n : ℤ) + ((n + 1 - ((k : ℕ) + 1) : ℕ) : ℤ) = (m : ℤ) - (k : ℤ) := by
    omega
  rw [h1, h2]
  exact mul_padePartialSum_eq_sum_padeCMatrix a m n x k

/-- Unconditional Laplace expansion of `padeBorderedDenMatrix` over any commutative ring. -/
theorem padeBorderedDenMatrix_det_eq_sum (a : ℕ → R) (m n : ℕ) (x : R) :
    (padeBorderedDenMatrix a m n x).det =
      (-1 : R) ^ (n * (n + 1) / 2) *
        ∑ k : Fin (n + 1), (-1 : R) ^ (k : ℕ) * x ^ (k : ℕ) *
          ((padeTMatrix a m n).submatrix id k.succAbove).det := by
  rw [det_eq_neg_one_pow_mul_det_submatrix_revPerm, show (n + 1) * (n + 1 - 1) / 2 =
      n * (n + 1) / 2 by simp [Nat.mul_comm]]
  congr 1; rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [padeBorderedDenMatrix_submatrix_revPerm_zero]
  congr 2; ext i j; exact padeBorderedMatrix_succ_revPerm a m n i (k.succAbove j)

/-- Unconditional Laplace expansion of `padeBorderedNumMatrix` over any commutative ring. -/
theorem padeBorderedNumMatrix_det_eq_sum (a : ℕ → R) (m n : ℕ) (x : R) :
    (padeBorderedNumMatrix a m n x).det =
      (-1 : R) ^ (n * (n + 1) / 2) *
        ∑ d : Fin (m + 1), x ^ (d : ℕ) *
          ∑ k : Fin (n + 1), padeCMatrix a m n d k *
            ((-1 : R) ^ (k : ℕ) * ((padeTMatrix a m n).submatrix id k.succAbove).det) := by
  rw [det_eq_neg_one_pow_mul_det_submatrix_revPerm, show (n + 1) * (n + 1 - 1) / 2 =
      n * (n + 1) / 2 by simp [Nat.mul_comm]]
  congr 1; rw [Matrix.det_succ_row_zero]
  have hrow : ∀ k : Fin (n + 1),
      (-1 : R) ^ (k : ℕ) * (padeBorderedNumMatrix a m n x).submatrix id Fin.revPerm 0 k *
        (((padeBorderedNumMatrix a m n x).submatrix id Fin.revPerm).submatrix
          Fin.succ k.succAbove).det =
      ∑ d : Fin (m + 1), x ^ (d : ℕ) *
        (padeCMatrix a m n d k *
          ((-1 : R) ^ (k : ℕ) * ((padeTMatrix a m n).submatrix id k.succAbove).det)) := by
    intro k
    have hsub : ((padeBorderedNumMatrix a m n x).submatrix id Fin.revPerm).submatrix
        Fin.succ k.succAbove = (padeTMatrix a m n).submatrix id k.succAbove := by
      ext i j; exact padeBorderedMatrix_succ_revPerm a m n i (k.succAbove j)
    rw [padeBorderedNumMatrix_submatrix_revPerm_zero, hsub, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  simp_rw [hrow]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [← Finset.mul_sum]

end

/-- **Bordered-determinant formula for the $[m/n]$-Padé denominator**: when
`(padeAMatrix a m n).det ≠ 0`, `(padeBorderedDenMatrix a m n x).det` equals
`(-1) ^ (n * (n + 1) / 2) * (padeAMatrix a m n).det * (padeDenPoly a m n).eval x`. -/
theorem padeBorderedDenMatrix_det {K : Type*} [Field K] (a : ℕ → K) {m n : ℕ}
    (hA : (padeAMatrix a m n).det ≠ 0) (x : K) :
    (padeBorderedDenMatrix a m n x).det =
      (-1 : K) ^ (n * (n + 1) / 2) * (padeAMatrix a m n).det * (padeDenPoly a m n).eval x := by
  rw [padeBorderedDenMatrix_det_eq_sum, padeDenPoly_def]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [padeDenVec_apply]
  field_simp [hA]

/-- **Bordered-determinant formula for the $[m/n]$-Padé numerator**: when
`(padeAMatrix a m n).det ≠ 0`, `(padeBorderedNumMatrix a m n x).det` equals
`(-1) ^ (n * (n + 1) / 2) * (padeAMatrix a m n).det * (padeNumPoly a m n).eval x`. -/
theorem padeBorderedNumMatrix_det {K : Type*} [Field K] (a : ℕ → K) {m n : ℕ}
    (hA : (padeAMatrix a m n).det ≠ 0) (x : K) :
    (padeBorderedNumMatrix a m n x).det =
      (-1 : K) ^ (n * (n + 1) / 2) * (padeAMatrix a m n).det * (padeNumPoly a m n).eval x := by
  rw [padeBorderedNumMatrix_det_eq_sum, padeNumPoly_def]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [padeNumVec_def, Matrix.mulVec, dotProduct]
  have hinner : (∑ k : Fin (n + 1), padeCMatrix a m n d k *
      ((-1 : K) ^ (k : ℕ) * ((padeTMatrix a m n).submatrix id k.succAbove).det)) =
      (padeAMatrix a m n).det * ∑ k : Fin (n + 1), padeCMatrix a m n d k * padeDenVec a m n k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [padeDenVec_apply]
    field_simp [hA]
  rw [hinner]; ring

/-- Nonvanishing equivalence between the bordered denominator determinant and
`(padeDenPoly a m n).eval x` when `(padeAMatrix a m n).det ≠ 0`. -/
theorem padeBorderedDenMatrix_det_ne_zero_iff {K : Type*} [Field K] {a : ℕ → K} {m n : ℕ}
    (hA : (padeAMatrix a m n).det ≠ 0) (x : K) :
    (padeBorderedDenMatrix a m n x).det ≠ 0 ↔ (padeDenPoly a m n).eval x ≠ 0 := by
  rw [padeBorderedDenMatrix_det a hA x]
  have hsign : (-1 : K) ^ (n * (n + 1) / 2) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  simp [hsign, hA]

/-- **Bordered-determinant ratio identity**: whenever `(padeAMatrix a m n).det ≠ 0`, the ratio of
the bordered numerator and denominator determinants equals `(padeNumPoly a m n).eval x /
(padeDenPoly a m n).eval x`. -/
theorem padeBorderedNum_div_den_eq {K : Type*} [Field K] {a : ℕ → K} {m n : ℕ}
    (hA : (padeAMatrix a m n).det ≠ 0) (x : K) :
    (padeBorderedNumMatrix a m n x).det / (padeBorderedDenMatrix a m n x).det =
      (padeNumPoly a m n).eval x / (padeDenPoly a m n).eval x := by
  rw [padeBorderedNumMatrix_det a hA x, padeBorderedDenMatrix_det a hA x]
  have hpre : (-1 : K) ^ (n * (n + 1) / 2) * (padeAMatrix a m n).det ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hA
  exact mul_div_mul_left _ _ hpre

end BorderedPade

/-! ### 3. Hankel matrices and the diagonal strong-coupling limit -/

section HankelStrongCoupling

open Filter
open scoped Topology

/-- The `n × n` Hankel matrix `H_n(c)` with `(i, j)`-entry `c (i + j)`. -/
def seqHankelMatrix {R : Type*} (c : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦ c ((i : ℕ) + (j : ℕ))

/-- Definitional expansion of `PowerSeries.seqHankelMatrix`. -/
theorem seqHankelMatrix_def {R : Type*} (c : ℕ → R) (n : ℕ) :
    seqHankelMatrix c n = Matrix.of fun (i j : Fin n) ↦ c ((i : ℕ) + (j : ℕ)) := by rfl

@[simp, grind =]
theorem seqHankelMatrix_apply {R : Type*} (c : ℕ → R) (n : ℕ) (i j : Fin n) :
    seqHankelMatrix c n i j = c ((i : ℕ) + (j : ℕ)) := by rfl

@[simp]
theorem seqHankelMatrix_transpose {R : Type*} (c : ℕ → R) (n : ℕ) :
    (seqHankelMatrix c n)ᵀ = seqHankelMatrix c n := by ext i j; simp [add_comm]

/-- The `(n + 1) × (n + 1)` bordered Hankel matrix of `c : ℕ → R`, with `(0, 0)`-entry `0`,
`(0, j.succ)`-entry `c j`, `(i.succ, 0)`-entry `c i`, and `(i.succ, j.succ)`-entry
`c (i + j + 1)`. -/
def borderedHankelMatrix {R : Type*} [Zero R] (c : ℕ → R) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of (Fin.cons (Fin.cons 0 (fun j : Fin n ↦ c (j : ℕ)))
    (fun i : Fin n ↦ Fin.cons (c (i : ℕ)) (fun j : Fin n ↦ c ((i : ℕ) + (j : ℕ) + 1))))

/-- Definitional expansion of `PowerSeries.borderedHankelMatrix`. -/
theorem borderedHankelMatrix_def {R : Type*} [Zero R] (c : ℕ → R) (n : ℕ) :
    borderedHankelMatrix c n =
      Matrix.of (Fin.cons (Fin.cons 0 (fun j : Fin n ↦ c (j : ℕ)))
        (fun i : Fin n ↦ Fin.cons (c (i : ℕ)) (fun j : Fin n ↦ c ((i : ℕ) + (j : ℕ) + 1)))) := by
  rfl

@[simp, grind =]
theorem borderedHankelMatrix_zero_zero {R : Type*} [Zero R] (c : ℕ → R) (n : ℕ) :
    borderedHankelMatrix c n 0 0 = 0 := by rfl

@[simp, grind =]
theorem borderedHankelMatrix_zero_succ {R : Type*} [Zero R] (c : ℕ → R) (n : ℕ) (j : Fin n) :
    borderedHankelMatrix c n 0 j.succ = c (j : ℕ) := by rfl

@[simp, grind =]
theorem borderedHankelMatrix_succ_zero {R : Type*} [Zero R] (c : ℕ → R) (n : ℕ) (i : Fin n) :
    borderedHankelMatrix c n i.succ 0 = c (i : ℕ) := by rfl

@[simp, grind =]
theorem borderedHankelMatrix_succ_succ {R : Type*} [Zero R] (c : ℕ → R) (n : ℕ) (i j : Fin n) :
    borderedHankelMatrix c n i.succ j.succ = c ((i : ℕ) + (j : ℕ) + 1) := by rfl

@[simp]
theorem borderedHankelMatrix_transpose {R : Type*} [Zero R] (c : ℕ → R) (n : ℕ) :
    (borderedHankelMatrix c n)ᵀ = borderedHankelMatrix c n := by
  ext i j
  refine Fin.cases (Fin.cases ?_ (fun j' ↦ ?_) j) (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i <;>
    simp [add_comm]

/-- Column-reversal identification between `padeAMatrix a (n + 1) n` and
`seqHankelMatrix (fun k ↦ a (k + 2)) n`. -/
theorem padeAMatrix_succ_det_eq_seqHankelMatrix {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    (padeAMatrix a (n + 1) n).det =
      (-1 : R) ^ (n * (n - 1) / 2) * (seqHankelMatrix (fun k ↦ a (k + 2)) n).det := by
  rw [det_eq_neg_one_pow_mul_det_submatrix_revPerm]
  congr 2; ext i k
  simp only [Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, padeAMatrix_apply, Fin.val_rev,
    seqHankelMatrix_apply]
  have hk : (k : ℕ) < n := k.isLt
  rw [seqCoeff_of_nonneg a (by omega)]; congr 1; omega

/-- Column-reversal identification between `padeAMatrix a n (n + 1)` and
`seqHankelMatrix a (n + 1)`. -/
theorem padeAMatrix_diag_succ_det_eq_seqHankelMatrix {R : Type*} [CommRing R] (a : ℕ → R)
    (n : ℕ) :
    (padeAMatrix a n (n + 1)).det =
      (-1 : R) ^ (n * (n + 1) / 2) * (seqHankelMatrix a (n + 1)).det := by
  rw [det_eq_neg_one_pow_mul_det_submatrix_revPerm,
    show (n + 1) * (n + 1 - 1) / 2 = n * (n + 1) / 2 by simp [Nat.mul_comm]]
  congr 2; ext i k
  simp only [Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, padeAMatrix_apply, Fin.val_rev,
    seqHankelMatrix_apply]
  have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
  rw [seqCoeff_of_nonneg a (by omega)]; congr 1; omega

/-- Bordered Hankel expansion of `seqHankelMatrix a (n + 1)` isolating the constant term `a 0`. -/
theorem seqHankelMatrix_succ_det_eq {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    (seqHankelMatrix a (n + 1)).det =
      a 0 * (seqHankelMatrix (fun k ↦ a (k + 2)) n).det +
        (borderedHankelMatrix (fun k ↦ a (k + 1)) n).det := by
  let B := borderedHankelMatrix (fun k ↦ a (k + 1)) n
  let e0 : Fin (n + 1) → R := fun j ↦ if j = 0 then a 0 else 0
  have hH : seqHankelMatrix a (n + 1) = B.updateRow 0 (e0 + B 0) := by
    ext i j
    refine Fin.cases (Fin.cases ?_ (fun j' ↦ ?_) j) (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
    · simp [B, e0]
    · simp [B, e0]
    · simp [B]
    · simp only [seqHankelMatrix_apply, Matrix.updateRow_ne (Fin.succ_ne_zero i'), B,
        borderedHankelMatrix_succ_succ, Fin.val_succ]
      congr 1; omega
  have hsub : (B.updateRow 0 e0).submatrix Fin.succ Fin.succ =
      seqHankelMatrix (fun k ↦ a (k + 2)) n := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succ_ne_zero i), B,
      borderedHankelMatrix_succ_succ, seqHankelMatrix_apply]
  have hdet0 : (B.updateRow 0 e0).det = a 0 * (seqHankelMatrix (fun k ↦ a (k + 2)) n).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hrest : (∑ j : Fin n, (-1 : R) ^ (j.succ : ℕ) * (B.updateRow 0 e0) 0 j.succ *
        ((B.updateRow 0 e0).submatrix Fin.succ j.succ.succAbove).det) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [e0, Fin.succ_ne_zero]
    rw [hrest, add_zero, Matrix.updateRow_self]
    simp only [Fin.val_zero, pow_zero, one_mul, e0, ite_true, Fin.succAbove_zero, hsub]
  rw [hH, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, hdet0]

/-- Algebraic decomposition of the diagonal strong-coupling limit into `a 0` plus the bordered
Hankel determinant ratio. -/
theorem padeDiagonalStrongLimit_sub_const_eq_borderedHankel {K : Type*} [Field K] (a : ℕ → K)
    (n : ℕ) (hH2 : (seqHankelMatrix (fun k ↦ a (k + 2)) n).det ≠ 0) :
    (seqHankelMatrix a (n + 1)).det / (seqHankelMatrix (fun k ↦ a (k + 2)) n).det - a 0 =
      (borderedHankelMatrix (fun k ↦ a (k + 1)) n).det /
        (seqHankelMatrix (fun k ↦ a (k + 2)) n).det := by
  rw [seqHankelMatrix_succ_det_eq, add_div, mul_div_cancel_right₀ _ hH2, add_sub_cancel_left]

private lemma add_mul_pred_div_two (n : ℕ) : n + n * (n - 1) / 2 = n * (n + 1) / 2 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · cases k with
    | zero => simp
    | succ k =>
      have hsub : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
      have h1 : (k + 1 + (k + 1)) * (k + 1 + (k + 1) - 1) =
          2 * ((k + 1) * (2 * k + 1)) := by rw [hsub]; ring
      have h2 : (k + 1 + (k + 1)) * (k + 1 + (k + 1) + 1) =
          2 * ((k + 1) * (2 * k + 3)) := by ring
      rw [h1, h2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
      ring
  · have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    have h1 : (2 * k + 1) * (2 * k + 1 - 1) = 2 * (k * (2 * k + 1)) := by rw [hsub]; ring
    have h2 : (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) := by ring
    rw [h1, h2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
    ring

/-- **Diagonal Padé strong-coupling limit**: over `ℝ`, if `(padeAMatrix a n n).det ≠ 0` and
`(seqHankelMatrix (fun k ↦ a (k + 2)) n).det ≠ 0`, then `(padeNumPoly a n n).eval x /
(padeDenPoly a n n).eval x` converges as `x → +∞` to
`(seqHankelMatrix a (n + 1)).det / (seqHankelMatrix (fun k ↦ a (k + 2)) n).det`. -/
theorem padeDiagonalStrongLimit_tendsto (a : ℕ → ℝ) (n : ℕ)
    (hA : (padeAMatrix a n n).det ≠ 0)
    (hH2 : (seqHankelMatrix (fun k ↦ a (k + 2)) n).det ≠ 0) :
    Tendsto (fun x : ℝ ↦ (padeNumPoly a n n).eval x / (padeDenPoly a n n).eval x) atTop
      (𝓝 ((seqHankelMatrix a (n + 1)).det / (seqHankelMatrix (fun k ↦ a (k + 2)) n).det)) := by
  set P := padeNumPoly a n n
  set Q := padeDenPoly a n n
  have hA1 : (padeAMatrix a (n + 1) n).det ≠ 0 := by
    rw [padeAMatrix_succ_det_eq_seqHankelMatrix]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hH2
  have hQne : Q ≠ 0 := padeDenPoly_ne_zero hA
  have hQnat : Q.natDegree = n := natDegree_padeDenPoly hA hA1
  have hQdeg : Q.degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hQne, hQnat]
  have hQlead : Q.leadingCoeff =
      (-1 : ℝ) ^ (n * (n + 1) / 2) * (seqHankelMatrix (fun k ↦ a (k + 2)) n).det /
        (padeAMatrix a n n).det := by
    rw [Polynomial.leadingCoeff, hQnat, coeff_n_padeDenPoly,
      padeAMatrix_succ_det_eq_seqHankelMatrix,
      ← mul_assoc, ← pow_add, add_mul_pred_div_two]
  by_cases hH0 : (seqHankelMatrix a (n + 1)).det = 0
  · rw [hH0, zero_div]
    by_cases hPzero : P = 0
    · simp only [hPzero, Polynomial.eval_zero, zero_div]
      exact tendsto_const_nhds
    · have hPcoeff : P.coeff n = 0 := by
        rw [coeff_m_padeNumPoly, padeAMatrix_diag_succ_det_eq_seqHankelMatrix, hH0, mul_zero,
          zero_div]
      have hPne : P.natDegree ≠ n := fun h ↦ by
        have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPzero
        rw [Polynomial.leadingCoeff, h, hPcoeff] at hlc
        exact hlc rfl
      have hPlt : P.natDegree < n := lt_of_le_of_ne (natDegree_padeNumPoly_le a n n) hPne
      have hPdeg : P.degree < Q.degree := by
        rw [Polynomial.degree_eq_natDegree hPzero, hQdeg]
        exact WithBot.coe_lt_coe.mpr hPlt
      exact Polynomial.div_tendsto_atTop_zero_of_degree_lt hPdeg
  · have hAn1 : (padeAMatrix a n (n + 1)).det ≠ 0 := by
      rw [padeAMatrix_diag_succ_det_eq_seqHankelMatrix]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hH0
    have hPnat : P.natDegree = n := natDegree_padeNumPoly hA hAn1
    have hPne : P ≠ 0 := fun h ↦ by
      have hcn : P.coeff n ≠ 0 := by
        rw [coeff_m_padeNumPoly]
        exact div_ne_zero hAn1 hA
      simp [h] at hcn
    have hPdeg : P.degree = Q.degree := by
      rw [Polynomial.degree_eq_natDegree hPne, hPnat, hQdeg]
    have hPlead : P.leadingCoeff =
        (-1 : ℝ) ^ (n * (n + 1) / 2) * (seqHankelMatrix a (n + 1)).det /
          (padeAMatrix a n n).det := by
      rw [Polynomial.leadingCoeff, hPnat, coeff_m_padeNumPoly,
        padeAMatrix_diag_succ_det_eq_seqHankelMatrix]
    have hlim := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq hPdeg
    rw [hPlead, hQlead] at hlim
    have hpre : (-1 : ℝ) ^ (n * (n + 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hratio :
        ((-1 : ℝ) ^ (n * (n + 1) / 2) * (seqHankelMatrix a (n + 1)).det / (padeAMatrix a n n).det) /
          ((-1 : ℝ) ^ (n * (n + 1) / 2) * (seqHankelMatrix (fun k ↦ a (k + 2)) n).det /
            (padeAMatrix a n n).det) =
        (seqHankelMatrix a (n + 1)).det / (seqHankelMatrix (fun k ↦ a (k + 2)) n).det := by
      field_simp [hpre, hA, hH2]
    rwa [hratio] at hlim

/-- Bordered-determinant formulation of the diagonal Padé strong-coupling limit as `x → +∞`. -/
theorem padeBorderedDiagonalStrongLimit_tendsto (a : ℕ → ℝ) (n : ℕ)
    (hA : (padeAMatrix a n n).det ≠ 0)
    (hH2 : (seqHankelMatrix (fun k ↦ a (k + 2)) n).det ≠ 0) :
    Tendsto
      (fun x : ℝ ↦
        (padeBorderedNumMatrix a n n x).det / (padeBorderedDenMatrix a n n x).det)
      atTop
      (𝓝 ((seqHankelMatrix a (n + 1)).det / (seqHankelMatrix (fun k ↦ a (k + 2)) n).det)) := by
  simpa only [padeBorderedNum_div_den_eq hA] using padeDiagonalStrongLimit_tendsto a n hA hH2

end HankelStrongCoupling

end PowerSeries

/-! ### 4. Concrete witnesses under standard Lean axioms -/

namespace NumericalAnalysis

/-- Concrete witness for `shanksTransform_geom` on `a k = 2 + 3 * (1 / 2 : ℚ) ^ k`. -/
theorem shanksTransform_geom_witness :
    shanksTransform (fun k : ℕ ↦ (2 : ℚ) + 3 * (1 / 2 : ℚ) ^ k) 1 = 2 :=
  (shanksTransform_geom (K := ℚ) le_rfl (fun _ ↦ rfl) (by norm_num) (by norm_num)
    (by norm_num)).2

end NumericalAnalysis

namespace PowerSeries

open Filter
open scoped Topology

/-- Concrete witness of the bordered-determinant Padé ratio for the geometric series `a k = 1`
at `[0/1]`. -/
theorem padeBordered_geom_witness (x : ℚ) :
    (padeBorderedNumMatrix (fun _ : ℕ ↦ (1 : ℚ)) 0 1 x).det /
      (padeBorderedDenMatrix (fun _ : ℕ ↦ (1 : ℚ)) 0 1 x).det = 1 / (1 - x) := by
  have hA : (padeAMatrix (fun _ : ℕ ↦ (1 : ℚ)) 0 1).det ≠ 0 := by simp [padeAMatrix_apply]
  rw [padeBorderedNum_div_den_eq hA x, padeNumPoly_geom_one_sub, padeDenPoly_geom_one_sub]
  simp

/-- Concrete `[1/1]` strong-coupling witness for `f(x) = (2 + x) / (1 + x)` with coefficients
`a 0 = 2` and `a k = (-1)^k` for `k ≥ 1`, certifying joint non-vacuity of the hypotheses of
`padeDiagonalStrongLimit_tendsto` and `padeDiagonalStrongLimit_sub_const_eq_borderedHankel`. -/
theorem padeDiagonalStrongLimit_witness :
    let a : ℕ → ℝ := fun k ↦ if k = 0 then 2 else (-1 : ℝ) ^ k
    (padeAMatrix a 1 1).det ≠ 0 ∧
      (seqHankelMatrix (fun k ↦ a (k + 2)) 1).det ≠ 0 ∧
      Tendsto (fun x : ℝ ↦ (padeNumPoly a 1 1).eval x / (padeDenPoly a 1 1).eval x)
        atTop (𝓝 1) ∧
      (seqHankelMatrix a 2).det / (seqHankelMatrix (fun k ↦ a (k + 2)) 1).det - a 0 = -1 := by
  intro a
  have hA : (padeAMatrix a 1 1).det = -1 := by
    rw [Matrix.det_fin_one, padeAMatrix_apply, seqCoeff_of_nonneg a (by norm_num)]
    norm_num [a]
  have hH2 : (seqHankelMatrix (fun k ↦ a (k + 2)) 1).det = 1 := by
    rw [Matrix.det_fin_one]
    norm_num [a, seqHankelMatrix_apply]
  have hH0 : (seqHankelMatrix a 2).det = 1 := by
    rw [Matrix.det_fin_two]
    norm_num [a, seqHankelMatrix_apply]
  have hB : (borderedHankelMatrix (fun k ↦ a (k + 1)) 1).det = -1 := by
    rw [Matrix.det_fin_two]
    have h01 : (1 : Fin 2) = Fin.succ 0 := rfl
    rw [h01, borderedHankelMatrix_zero_zero, borderedHankelMatrix_zero_succ,
      borderedHankelMatrix_succ_zero, borderedHankelMatrix_succ_succ]
    norm_num [a]
  have hAne : (padeAMatrix a 1 1).det ≠ 0 := by rw [hA]; norm_num
  have hH2ne : (seqHankelMatrix (fun k ↦ a (k + 2)) 1).det ≠ 0 := by rw [hH2]; norm_num
  refine ⟨hAne, hH2ne, ?_, ?_⟩
  · have hlim := padeDiagonalStrongLimit_tendsto a 1 hAne hH2ne
    rwa [hH0, hH2, div_one] at hlim
  · rw [padeDiagonalStrongLimit_sub_const_eq_borderedHankel a 1 hH2ne, hB, hH2, div_one]

end PowerSeries

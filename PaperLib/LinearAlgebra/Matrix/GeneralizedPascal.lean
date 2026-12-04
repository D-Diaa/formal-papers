/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Generalized Pascal Matrices, Nilpotent Creation Operators, and Binomial Convolutions

This module develops generalized lower-triangular Pascal matrices
`PaperLib.Matrix.generalizedPascal R r z` on `Fin (r + 1)` over arbitrary commutative rings `R`,
their nilpotent creation generators `PaperLib.Matrix.creation R r` and shifted creation matrices
`PaperLib.Matrix.creationShift R r z`, their characteristic polynomials, algebraic and topological
matrix exponentials, binomial convolution and inversion, half-transposes via
`PaperLib.Matrix.reversal`, and binomial transfer matrices acting on monomial power vectors.

## Main declarations

* `PaperLib.Nat.fallingChooseRatio`, `PaperLib.Nat.fallingChooseRatio_zero`,
  `PaperLib.Nat.fallingChooseRatio_coeff_eq`: normalized falling-factorial binomial ratios and
  absorption-reindexing identity (with a private sharp `(4, 1, 1, 2)` counterexample when `m + p`
  is replaced by `m + 1`).
* `PaperLib.Nat.sum_neg_one_pow_choose_mul_sub_choose`: alternating Vandermonde-style binomial
  identity over `ℤ`.
* `PaperLib.Matrix.binomialConvolve`, `PaperLib.Matrix.binomialConvolve_eq_iff`,
  `PaperLib.Matrix.binomialConvolve_eq_iff_div`: finite binomial convolution and its exact and
  field-division inversion equivalences.
* `PaperLib.Matrix.generalizedPascal`, `PaperLib.Matrix.generalizedPascal_zero`,
  `PaperLib.Matrix.generalizedPascal_mul`, `PaperLib.Matrix.generalizedPascal_add`,
  `PaperLib.Matrix.generalizedPascal_neg`, `PaperLib.Matrix.det_generalizedPascal`,
  `PaperLib.Matrix.isUnit_generalizedPascal`, `PaperLib.Matrix.generalizedPascal_mulVec`:
  generalized Pascal matrices, one-parameter multiplicative law, inversion, and action by binomial
  convolution.
* `PaperLib.Matrix.creationShift`, `PaperLib.Matrix.creation`,
  `PaperLib.Matrix.creation_pow_apply`, `PaperLib.Matrix.creation_pow_succ_eq_zero`,
  `PaperLib.Matrix.isNilpotent_creation`, `PaperLib.Matrix.charpoly_creationShift`: shifted
  creation matrices, exact falling-factorial powers, nilpotency at index `r + 1`, and
  characteristic polynomial `(X - C z) ^ (r + 1)`.
* `PaperLib.Matrix.nilpotentExp`, `PaperLib.Matrix.nilpotentExp_eq_generalizedPascal`,
  `PaperLib.Matrix.nilpotentExp_zero`, `PaperLib.Matrix.nilpotentExp_add`,
  `PaperLib.Matrix.nilpotentExp_neg`, `PaperLib.Matrix.isUnit_nilpotentExp`,
  `PaperLib.Matrix.exp_smul_creation_eq_nilpotentExp`,
  `PaperLib.Matrix.exp_smul_creation_eq_generalizedPascal`: truncated algebraic and topological
  matrix exponentials of `z • creation`.
* `PaperLib.Matrix.leftHalfTranspose`, `PaperLib.Matrix.rightHalfTranspose`,
  `PaperLib.Matrix.leftHalfTranspose_transpose_rightHalfTranspose`,
  `PaperLib.Matrix.rightHalfTranspose_mul_leftHalfTranspose`: half-transposes via
  `PaperLib.Matrix.reversal`.
* `PaperLib.Matrix.binomialTransferMatrix`, `PaperLib.Matrix.monomialPowerVec`,
  `PaperLib.Matrix.binomialTransferMatrix_mulVec_monomialPowerVec`,
  `PaperLib.Matrix.generalizedPascal_mulVec_monomialPowerVec`: binomial transfer matrices and
  monomial power vectors.
* Low-dimensional nilpotency sharpness results (`r = 1, 2`):
  `PaperLib.Matrix.creation_fin_two_ne_zero`, `PaperLib.Matrix.creation_fin_three_sq_ne_zero`,
  `PaperLib.Matrix.creation_fin_three_char_two_sq_eq_zero` (together with private `r = 1, 2`
  evaluation witnesses).
-/

public section

/-! ### 1. Combinatorial coefficients and alternating binomial identities -/

namespace PaperLib.Nat

section FallingChooseRatio

/-- Normalized falling-factorial ratio `((r - l)! / r!) * ((m + l)! / m!)` in a field `K`, equal
to `((m + l).choose l) / (r.choose l)` when `l ≤ r` and `CharZero K`. -/
def fallingChooseRatio (K : Type*) [Field K] (r l m : ℕ) : K :=
  ((r - l).factorial : K) / (r.factorial : K) * (((m + l).factorial : K) / (m.factorial : K))

/-- Definitional expansion of `PaperLib.Nat.fallingChooseRatio`. -/
theorem fallingChooseRatio_def (K : Type*) [Field K] (r l m : ℕ) :
    fallingChooseRatio K r l m =
      ((r - l).factorial : K) / (r.factorial : K) *
        (((m + l).factorial : K) / (m.factorial : K)) := by
  rfl

/-- At `l = 0`, `PaperLib.Nat.fallingChooseRatio K r 0 m` equals `1`. -/
@[simp]
theorem fallingChooseRatio_zero_left {K : Type*} [Field K] [CharZero K] (r m : ℕ) :
    fallingChooseRatio K r 0 m = 1 := by
  have hr : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hm : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [fallingChooseRatio_def, Nat.sub_zero, Nat.add_zero, div_self hr, div_self hm, mul_one]

/-- At `m = 0` with `l ≤ r`, `PaperLib.Nat.fallingChooseRatio K r l 0` evaluates to
`(r.choose l : K)⁻¹`. -/
@[simp]
theorem fallingChooseRatio_zero {K : Type*} [Field K] [CharZero K] {r l : ℕ} (hl : l ≤ r) :
    fallingChooseRatio K r l 0 = (r.choose l : K)⁻¹ := by
  have hr : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hc : (r.choose l : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hl)
  have hmul : (r.choose l : K) * (l.factorial : K) * ((r - l).factorial : K) =
      (r.factorial : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl
  rw [fallingChooseRatio_def, Nat.zero_add, Nat.factorial_zero, Nat.cast_one, div_one]
  field_simp [hr, hc]
  rw [← hmul]
  ring

/-- When `l ≤ r`, `PaperLib.Nat.fallingChooseRatio K r l m` equals
`((m + l).choose l : K) / (r.choose l)`. -/
theorem fallingChooseRatio_eq_choose_div {K : Type*} [Field K] [CharZero K] {r l : ℕ}
    (hl : l ≤ r) (m : ℕ) :
    fallingChooseRatio K r l m = ((m + l).choose l : K) / (r.choose l : K) := by
  have hr : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hm : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hc : (r.choose l : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hl)
  have h1 : (r.choose l : K) * (l.factorial : K) * ((r - l).factorial : K) =
      (r.factorial : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl
  have h2 : ((m + l).choose l : K) * (m.factorial : K) * (l.factorial : K) =
      ((m + l).factorial : K) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial m l
  rw [fallingChooseRatio_def]
  field_simp [hr, hm, hc]
  calc
    ((r - l).factorial : K) * ((m + l).factorial : K) * (r.choose l : K)
      = ((r.choose l : K) * (l.factorial : K) * ((r - l).factorial : K)) *
          ((m + l).choose l : K) * (m.factorial : K) := by
        rw [← h2]; ring
    _ = (r.factorial : K) * (m.factorial : K) * ((m + l).choose l : K) := by
        rw [h1]; ring

/-- Reindexing absorption identity for `PaperLib.Nat.fallingChooseRatio`: for `l ≤ r` and
`m ≤ r - l`,
`((m + p).choose p : K) * fallingChooseRatio K r l (m + p) =
((r - l).choose m : K) * fallingChooseRatio K r (l + m) p`. -/
theorem fallingChooseRatio_coeff_eq {K : Type*} [Field K] [CharZero K] {r l m p : ℕ}
    (hl : l ≤ r) (hm : m ≤ r - l) :
    (Nat.choose (m + p) p : K) * fallingChooseRatio K r l (m + p) =
      ((r - l).choose m : K) * fallingChooseRatio K r (l + m) p := by
  have hlm : l + m ≤ r := by omega
  have hrl : (r.choose l : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hl)
  have hrlm : (r.choose (l + m) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hlm)
  have hlml : ((l + m).choose l : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (Nat.le_add_right l m))
  have hANat : r.choose (l + m) * (l + m).choose l = r.choose l * (r - l).choose m := by
    simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (Nat.le_add_right l m) (n := r)
  have hBNat :
      (m + p + l).choose (l + m) * (l + m).choose l =
        (m + p + l).choose l * (m + p).choose p := by
    have hmul := Nat.choose_mul (Nat.le_add_right l m) (n := m + p + l) (k := l + m)
    have hsub : m + p + l - l = m + p := by omega
    rw [hsub, Nat.add_sub_cancel_left, Nat.choose_symm_add (a := m) (b := p)] at hmul
    exact hmul
  have hA : (r.choose (l + m) : K) * ((l + m).choose l : K) =
      (r.choose l : K) * ((r - l).choose m : K) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, hANat]
  have hB : ((m + p + l).choose (l + m) : K) * ((l + m).choose l : K) =
      ((m + p + l).choose l : K) * ((m + p).choose p : K) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, hBNat]
  have hadd : m + p + l = p + (l + m) := by omega
  rw [fallingChooseRatio_eq_choose_div hl, fallingChooseRatio_eq_choose_div hlm]
  field_simp [hrl, hrlm]
  apply mul_right_cancel₀ hlml
  rw [← hadd]
  calc
    ((m + p).choose p : K) * ((m + p + l).choose l : K) * (r.choose (l + m) : K) *
        ((l + m).choose l : K)
      = (((m + p + l).choose l : K) * ((m + p).choose p : K)) *
          ((r.choose (l + m) : K) * ((l + m).choose l : K)) := by ring
    _ = (((m + p + l).choose (l + m) : K) * ((l + m).choose l : K)) *
          ((r.choose l : K) * ((r - l).choose m : K)) := by
        rw [hA, hB]
    _ = ((r - l).choose m : K) * ((m + p + l).choose (l + m) : K) * (r.choose l : K) *
          ((l + m).choose l : K) := by ring
  ring

/-- Concrete rational witness at `(r, l, m, p) = (4, 1, 1, 2)` showing
`PaperLib.Nat.fallingChooseRatio_coeff_eq` fails if `m + p` on the left-hand side is replaced by
`m + 1`. -/
private theorem fallingChooseRatio_coeff_succ_ne_witness :
    (Nat.choose (1 + 1) 2 : ℚ) * fallingChooseRatio ℚ 4 1 (1 + 1) ≠
      ((4 - 1).choose 1 : ℚ) * fallingChooseRatio ℚ 4 (1 + 1) 2 := by
  norm_num [fallingChooseRatio_def, Nat.factorial_succ]

end FallingChooseRatio

section AlternatingVandermonde

open Polynomial

/-- Alternating Vandermonde-style binomial identity over `ℤ`: for `k ≤ y` and `p ≤ y`,
`∑ l ∈ Finset.range (k + 1), (-1 : ℤ) ^ l * k.choose l * (y - l).choose p =
(y - k).choose (y - p)`. -/
theorem sum_neg_one_pow_choose_mul_sub_choose {k y p : ℕ} (hk : k ≤ y) (hp : p ≤ y) :
    ∑ l ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ l * (k.choose l : ℤ) * ((y - l).choose p : ℤ) =
      ((y - k).choose (y - p) : ℤ) := by
  have hpoly :
      (∑ l ∈ Finset.range (k + 1),
          ((-1 : ℤ) ^ l * (k.choose l : ℤ)) • ((1 : ℤ[X]) + X) ^ (y - l)) =
        ((1 : ℤ[X]) + X) ^ (y - k) * X ^ k := by
    have hbinom :
        X ^ k = ∑ l ∈ Finset.range (k + 1),
          ((-1 : ℤ) ^ l * (k.choose l : ℤ)) • ((1 : ℤ[X]) + X) ^ (k - l) := by
      have hadd := add_pow (-1 : ℤ[X]) (1 + X) k
      have hneg : (-1 : ℤ[X]) + (1 + X) = X := by ring
      rw [hneg] at hadd
      rw [hadd]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast]
      ring
    rw [hbinom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hyl : y - l = (y - k) + (k - l) := by omega
    rw [hyl, pow_add, mul_smul_comm]
  have hcoeff := congrArg (fun q : ℤ[X] ↦ q.coeff p) hpoly
  have hlhs :
      (∑ l ∈ Finset.range (k + 1),
          ((-1 : ℤ) ^ l * (k.choose l : ℤ)) • ((1 : ℤ[X]) + X) ^ (y - l)).coeff p =
        ∑ l ∈ Finset.range (k + 1), (-1 : ℤ) ^ l * (k.choose l : ℤ) * ((y - l).choose p : ℤ) := by
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, add_comm (1 : ℤ[X]) X, coeff_X_add_one_pow]
  rw [hlhs] at hcoeff
  rw [hcoeff, mul_comm (((1 : ℤ[X]) + X) ^ (y - k)) (X ^ k), coeff_X_pow_mul']
  split_ifs with hkp
  · rw [add_comm (1 : ℤ[X]) X, coeff_X_add_one_pow]
    have hsymm : (y - k).choose (p - k) = (y - k).choose (y - p) := by
      rw [← Nat.choose_symm (show p - k ≤ y - k by omega),
        show (y - k) - (p - k) = y - p by omega]
    simp [hsymm]
  · have hlt : y - k < y - p := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]

end AlternatingVandermonde

end PaperLib.Nat

/-! ### 2. Binomial convolution and generalized Pascal matrices -/

namespace PaperLib.Matrix

open scoped _root_.Matrix

section BinomialConvolve

variable {R : Type*} [CommRing R]

/-- Finite binomial convolution of `g : Fin (r + 1) → R` with parameter `z : R`, sending `n` to
`∑ k ≤ n.1, n.1.choose k * g k * z ^ (n.1 - k)`. -/
def binomialConvolve (r : ℕ) (g : Fin (r + 1) → R) (z : R) (n : Fin (r + 1)) : R :=
  ∑ k ∈ Finset.range (n.1 + 1),
    if hk : k < r + 1 then (n.1.choose k : R) * g ⟨k, hk⟩ * z ^ (n.1 - k) else 0

/-- Definitional expansion of `PaperLib.Matrix.binomialConvolve`. -/
theorem binomialConvolve_def (r : ℕ) (g : Fin (r + 1) → R) (z : R) (n : Fin (r + 1)) :
    binomialConvolve r g z n =
      ∑ k ∈ Finset.range (n.1 + 1),
        if hk : k < r + 1 then (n.1.choose k : R) * g ⟨k, hk⟩ * z ^ (n.1 - k) else 0 := by
  rfl

/-- Evaluating `PaperLib.Matrix.binomialConvolve` at index `0` returns `g 0`. -/
@[simp]
theorem binomialConvolve_zero (r : ℕ) (g : Fin (r + 1) → R) (z : R) :
    binomialConvolve r g z 0 = g 0 := by
  rw [binomialConvolve_def]
  simp [Fin.zero_eta]

/-- Evaluating `PaperLib.Matrix.binomialConvolve` at parameter `z = 0` returns `g`. -/
@[simp]
theorem binomialConvolve_at_zero (r : ℕ) (g : Fin (r + 1) → R) :
    binomialConvolve r g 0 = g := by
  ext n
  rw [binomialConvolve_def, Finset.sum_eq_single n.1]
  · simp [n.isLt]
  · intro k hk hne
    have hkn : k < n.1 := by
      have := Finset.mem_range.mp hk
      omega
    have hne0 : n.1 - k ≠ 0 := by omega
    simp [hne0]
  · intro hmem
    exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self n.1)))

/-- Expression of `PaperLib.Matrix.binomialConvolve` as a sum over `Fin (r + 1)`. -/
theorem binomialConvolve_eq_sum_fin (r : ℕ) (g : Fin (r + 1) → R) (z : R) (n : Fin (r + 1)) :
    binomialConvolve r g z n =
      ∑ k : Fin (r + 1),
        if (k : ℕ) ≤ n.1 then (n.1.choose k.1 : R) * g k * z ^ (n.1 - k.1) else 0 := by
  rw [binomialConvolve_def, ← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun k hk ↦ ⟨k, by have := Finset.mem_range.mp hk; have := n.isLt; omega⟩)
    (fun k _ ↦ k.1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have := Finset.mem_range.mp hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  · intro _ _
    rfl
  · intro k _
    exact Fin.ext rfl
  · intro k hk
    have hklt : k < r + 1 := by
      have := Finset.mem_range.mp hk
      have := n.isLt
      omega
    rw [dite_eq_left hklt]

/-- On `ℕ`-indexed sequences restricted to `Fin (r + 1)`, `PaperLib.Matrix.binomialConvolve`
drops the
bounds guard. -/
theorem binomialConvolve_eq_sum_nat (r : ℕ) (G : ℕ → R) (z : R) (n : Fin (r + 1)) :
    binomialConvolve r (fun k ↦ G k.1) z n =
      ∑ k ∈ Finset.range (n.1 + 1), (n.1.choose k : R) * G k * z ^ (n.1 - k) := by
  rw [binomialConvolve_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt : k < r + 1 := by
    have := Finset.mem_range.mp hk
    have := n.isLt
    omega
  rw [dite_eq_left hklt]

end BinomialConvolve

section GeneralizedPascal

/-- The `(r + 1) × (r + 1)` generalized lower-triangular Pascal matrix with `(i, j)`-entry
`i.1.choose j.1 * z ^ (i.1 - j.1)` when `j.1 ≤ i.1` and `0` otherwise. -/
def generalizedPascal (R : Type*) [CommRing R] (r : ℕ) (z : R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  Matrix.of fun i j ↦ if (j : ℕ) ≤ i then (i.1.choose j.1 : R) * z ^ (i.1 - j.1) else 0

/-- Definitional expansion of `PaperLib.Matrix.generalizedPascal`. -/
theorem generalizedPascal_def (R : Type*) [CommRing R] (r : ℕ) (z : R) :
    generalizedPascal R r z =
      Matrix.of fun (i j : Fin (r + 1)) ↦
        if (j : ℕ) ≤ i then (i.1.choose j.1 : R) * z ^ (i.1 - j.1) else 0 := by
  rfl

/-- Entrywise formula for `PaperLib.Matrix.generalizedPascal`. -/
@[simp, grind =]
theorem generalizedPascal_apply (R : Type*) [CommRing R] (r : ℕ) (z : R) (i j : Fin (r + 1)) :
    generalizedPascal R r z i j =
      if (j : ℕ) ≤ i then (i.1.choose j.1 : R) * z ^ (i.1 - j.1) else 0 := by
  rfl

/-- Diagonal entries of `PaperLib.Matrix.generalizedPascal R r z` equal `1`. -/
theorem generalizedPascal_diag (R : Type*) [CommRing R] (r : ℕ) (z : R) (i : Fin (r + 1)) :
    generalizedPascal R r z i i = 1 := by
  simp

/-- `PaperLib.Matrix.generalizedPascal R r z` is lower triangular. -/
theorem isLowerTriangular_generalizedPascal (R : Type*) [CommRing R] (r : ℕ) (z : R) :
    (generalizedPascal R r z).IsLowerTriangular := by
  intro i j hij
  have hij' : ¬ (j : ℕ) ≤ i := by
    have : (i : ℕ) < (j : ℕ) := hij
    omega
  simp [generalizedPascal_apply, hij']

/-- The determinant of `PaperLib.Matrix.generalizedPascal R r z` is `1`. -/
@[simp]
theorem det_generalizedPascal (R : Type*) [CommRing R] (r : ℕ) (z : R) :
    (generalizedPascal R r z).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_generalizedPascal R r z)]
  simp

/-- `PaperLib.Matrix.generalizedPascal R r z` at parameter `z = 0` is the identity matrix. -/
@[simp]
theorem generalizedPascal_zero (R : Type*) [CommRing R] (r : ℕ) :
    generalizedPascal R r 0 = 1 := by
  ext i j
  rw [generalizedPascal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    split_ifs with hle
    · have hsub : i.1 - j.1 ≠ 0 := by omega
      simp [hsub]
    · rfl

/-- Multiplicative addition law for generalized Pascal matrices:
`generalizedPascal R r z * generalizedPascal R r w = generalizedPascal R r (z + w)`. -/
theorem generalizedPascal_mul (R : Type*) [CommRing R] (r : ℕ) (z w : R) :
    generalizedPascal R r z * generalizedPascal R r w = generalizedPascal R r (z + w) := by
  ext i j
  rw [Matrix.mul_apply, generalizedPascal_apply]
  by_cases hji : (j : ℕ) ≤ i
  · rw [ite_eq_left hji]
    have hsum :
        (∑ k : Fin (r + 1), generalizedPascal R r z i k * generalizedPascal R r w k j) =
          ∑ k ∈ Finset.Icc j i,
            generalizedPascal R r z i k * generalizedPascal R r w k j := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro k _ hk
      simp only [Finset.mem_Icc, not_and, not_le] at hk
      by_cases hjk : (j : ℕ) ≤ k
      · have hki : (i : ℕ) < k := hk (Fin.le_def.mpr hjk)
        simp [generalizedPascal_apply, show ¬ (k : ℕ) ≤ i by omega]
      · simp [generalizedPascal_apply, hjk]
    rw [hsum]
    have hbij :
        (∑ k ∈ Finset.Icc j i, generalizedPascal R r z i k * generalizedPascal R r w k j) =
          ∑ l ∈ Finset.range (i.1 - j.1 + 1),
            (i.1.choose j.1 : R) *
              (w ^ l * z ^ ((i.1 - j.1) - l) * ((i.1 - j.1).choose l : R)) := by
      refine Finset.sum_bij' (fun k _ ↦ k.1 - j.1)
        (fun l hl ↦ ⟨j.1 + l, by have := Finset.mem_range.mp hl; have := i.isLt; omega⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        exact Finset.mem_range.mpr (by have : (k : ℕ) ≤ i := hk.2; omega)
      · intro l hl
        have hl' : l ≤ i.1 - j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        simp only [Finset.mem_Icc, Fin.le_def]
        exact ⟨by omega, by omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hjk : (j : ℕ) ≤ k := hk.1
        exact Fin.ext (by dsimp only; omega)
      · intro l _
        simp
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hjk : (j : ℕ) ≤ k := hk.1
        have hki : (k : ℕ) ≤ i := hk.2
        rw [generalizedPascal_apply, generalizedPascal_apply, ite_eq_left hki, ite_eq_left hjk]
        have hchooseNat : i.1.choose k.1 * k.1.choose j.1 =
            i.1.choose j.1 * (i.1 - j.1).choose (k.1 - j.1) := Nat.choose_mul hjk
        have hchoose : (i.1.choose k.1 : R) * (k.1.choose j.1 : R) =
            (i.1.choose j.1 : R) * ((i.1 - j.1).choose (k.1 - j.1) : R) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, hchooseNat]
        have hsub : i.1 - k.1 = (i.1 - j.1) - (k.1 - j.1) := by omega
        rw [hsub]
        calc
          (i.1.choose k.1 : R) * z ^ (i.1 - j.1 - (k.1 - j.1)) *
              ((k.1.choose j.1 : R) * w ^ (k.1 - j.1))
            = ((i.1.choose k.1 : R) * (k.1.choose j.1 : R)) *
                (w ^ (k.1 - j.1) * z ^ (i.1 - j.1 - (k.1 - j.1))) := by ring
          _ = (i.1.choose j.1 : R) *
                (w ^ (k.1 - j.1) * z ^ (i.1 - j.1 - (k.1 - j.1)) *
                  ((i.1 - j.1).choose (k.1 - j.1) : R)) := by
              rw [hchoose]; ring
    rw [hbij, ← Finset.mul_sum, ← add_pow w z (i.1 - j.1), add_comm w z]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hji)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : (k : ℕ) ≤ i
    · have hjk : ¬ (j : ℕ) ≤ k := by omega
      simp [generalizedPascal_apply, hjk]
    · simp [generalizedPascal_apply, hki]

/-- Additive-parameter law for `PaperLib.Matrix.generalizedPascal`:
`generalizedPascal R r (z + w) = generalizedPascal R r z * generalizedPascal R r w`. -/
theorem generalizedPascal_add (R : Type*) [CommRing R] (r : ℕ) (z w : R) :
    generalizedPascal R r (z + w) = generalizedPascal R r z * generalizedPascal R r w :=
  (generalizedPascal_mul R r z w).symm

/-- Right-inverse identity `generalizedPascal R r z * generalizedPascal R r (-z) = 1`. -/
theorem generalizedPascal_mul_neg (R : Type*) [CommRing R] (r : ℕ) (z : R) :
    generalizedPascal R r z * generalizedPascal R r (-z) = 1 := by
  rw [generalizedPascal_mul, add_neg_cancel, generalizedPascal_zero]

/-- Left-inverse identity `generalizedPascal R r (-z) * generalizedPascal R r z = 1`. -/
theorem generalizedPascal_neg_mul (R : Type*) [CommRing R] (r : ℕ) (z : R) :
    generalizedPascal R r (-z) * generalizedPascal R r z = 1 := by
  rw [generalizedPascal_mul, neg_add_cancel, generalizedPascal_zero]

/-- `PaperLib.Matrix.generalizedPascal R r z` is a unit over any commutative ring. -/
theorem isUnit_generalizedPascal (R : Type*) [CommRing R] (r : ℕ) (z : R) :
    IsUnit (generalizedPascal R r z) :=
  ⟨⟨generalizedPascal R r z, generalizedPascal R r (-z),
    generalizedPascal_mul_neg R r z, generalizedPascal_neg_mul R r z⟩, rfl⟩

/-- Negating the parameter inverts `PaperLib.Matrix.generalizedPascal`:
`generalizedPascal R r (-z) = (generalizedPascal R r z)⁻¹`. -/
theorem generalizedPascal_neg (R : Type*) [CommRing R] (r : ℕ) (z : R) :
    generalizedPascal R r (-z) = (generalizedPascal R r z)⁻¹ :=
  (Matrix.inv_eq_right_inv (generalizedPascal_mul_neg R r z)).symm

/-- Natural-number powers of `PaperLib.Matrix.generalizedPascal R r z` multiply the parameter by
`k`. -/
theorem generalizedPascal_pow (R : Type*) [CommRing R] (r : ℕ) (z : R) (k : ℕ) :
    (generalizedPascal R r z) ^ k = generalizedPascal R r ((k : R) * z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, generalizedPascal_mul, Nat.cast_succ, add_mul, one_mul]

/-- Left multiplication of `g` by `PaperLib.Matrix.generalizedPascal R r z` equals
`PaperLib.Matrix.binomialConvolve r g z`. -/
theorem generalizedPascal_mulVec (R : Type*) [CommRing R] (r : ℕ) (z : R) (g : Fin (r + 1) → R) :
    generalizedPascal R r z *ᵥ g = binomialConvolve r g z := by
  ext n
  rw [Matrix.mulVec, dotProduct, binomialConvolve_eq_sum_fin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [generalizedPascal_apply]
  split_ifs with hkn
  · ring
  · simp

end GeneralizedPascal

section BinomialConvolveInv

variable {R : Type*} [CommRing R]

/-- Binomial inversion in `PaperLib.Matrix.binomialConvolve` form:
`f = binomialConvolve r g z` pointwise iff `g = binomialConvolve r f (-z)` pointwise. -/
theorem binomialConvolve_eq_iff_neg (r : ℕ) (f g : Fin (r + 1) → R) (z : R) :
    (∀ n, f n = binomialConvolve r g z n) ↔ (∀ n, g n = binomialConvolve r f (-z) n) := by
  have h1 : (∀ n, f n = binomialConvolve r g z n) ↔ f = generalizedPascal R r z *ᵥ g := by
    rw [generalizedPascal_mulVec, funext_iff]
  have h2 : (∀ n, g n = binomialConvolve r f (-z) n) ↔ g = generalizedPascal R r (-z) *ᵥ f := by
    rw [generalizedPascal_mulVec, funext_iff]
  rw [h1, h2]
  constructor
  · intro hf
    rw [hf, Matrix.mulVec_mulVec, generalizedPascal_neg_mul, Matrix.one_mulVec]
  · intro hg
    rw [hg, Matrix.mulVec_mulVec, generalizedPascal_mul_neg, Matrix.one_mulVec]

/-- Explicit binomial inversion equivalence over any commutative ring `R`:
`(∀ n, f n = binomialConvolve r g z n)` if and only if
`g n = ∑ j ≤ n.1, (-1) ^ (n.1 - j) * n.1.choose j * f j * z ^ (n.1 - j)` for all `n`. -/
theorem binomialConvolve_eq_iff (r : ℕ) (f g : Fin (r + 1) → R) (z : R) :
    (∀ n, f n = binomialConvolve r g z n) ↔
      (∀ n, g n = ∑ j ∈ Finset.range (n.1 + 1),
        if hj : j < r + 1 then
          (-1 : R) ^ (n.1 - j) * (n.1.choose j : R) * f ⟨j, hj⟩ * z ^ (n.1 - j)
        else 0) := by
  rw [binomialConvolve_eq_iff_neg]
  refine forall_congr' fun n ↦ ?_
  rw [binomialConvolve_def]
  refine iff_of_eq (congrArg (g n = ·) (Finset.sum_congr rfl fun j _ ↦ ?_))
  split_ifs with hj
  · rw [neg_eq_neg_one_mul, mul_pow]
    ring
  · rfl

/-- `ℕ`-indexed binomial inversion equivalence on sequences restricted to `{0, ..., r}`. -/
theorem binomialConvolve_nat_eq_iff (r : ℕ) (F G : ℕ → R) (z : R) :
    (∀ n ≤ r, F n = ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * G k * z ^ (n - k)) ↔
      (∀ n ≤ r, G n = ∑ j ∈ Finset.range (n + 1),
        (-1 : R) ^ (n - j) * (n.choose j : R) * F j * z ^ (n - j)) := by
  let f : Fin (r + 1) → R := fun i ↦ F i.1
  let g : Fin (r + 1) → R := fun i ↦ G i.1
  have hiff := binomialConvolve_eq_iff r f g z
  have h1 : (∀ n ≤ r, F n = ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * G k * z ^ (n - k)) ↔
      (∀ n : Fin (r + 1), f n = binomialConvolve r g z n) := by
    constructor
    · intro h n
      rw [binomialConvolve_eq_sum_nat]
      exact h n.1 (Nat.le_of_lt_succ n.isLt)
    · intro h n hn
      have hn' := h ⟨n, Nat.lt_succ_of_le hn⟩
      rwa [binomialConvolve_eq_sum_nat] at hn'
  have h2 : (∀ n ≤ r, G n = ∑ j ∈ Finset.range (n + 1),
        (-1 : R) ^ (n - j) * (n.choose j : R) * F j * z ^ (n - j)) ↔
      (∀ n : Fin (r + 1), g n = ∑ j ∈ Finset.range (n.1 + 1),
        if hj : j < r + 1 then
          (-1 : R) ^ (n.1 - j) * (n.1.choose j : R) * f ⟨j, hj⟩ * z ^ (n.1 - j)
        else 0) := by
    constructor
    · intro h n
      dsimp only [g, f]
      rw [h n.1 (Nat.le_of_lt_succ n.isLt)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < r + 1 := by
        have := Finset.mem_range.mp hj
        have := n.isLt
        omega
      rw [dite_eq_left hjlt]
    · intro h n hn
      have hn' := h ⟨n, Nat.lt_succ_of_le hn⟩
      dsimp only [g, f] at hn'
      rw [hn']
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < r + 1 := by
        have := Finset.mem_range.mp hj
        omega
      rw [dite_eq_left hjlt]
  exact h1.trans (hiff.trans h2.symm)

section FieldDivision

variable {K : Type*} [Field K]

/-- Division form of `PaperLib.Matrix.binomialConvolve` when `z ≠ 0` over a field `K`. -/
theorem binomialConvolve_div_pow_eq (r : ℕ) (g : Fin (r + 1) → K) {z : K} (hz : z ≠ 0)
    (n : Fin (r + 1)) :
    binomialConvolve r g z n / z ^ n.1 =
      ∑ k ∈ Finset.range (n.1 + 1),
        if hk : k < r + 1 then (n.1.choose k : K) * (g ⟨k, hk⟩ / z ^ k) else 0 := by
  rw [binomialConvolve_def, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  split_ifs with hkr
  · have hpow : z ^ n.1 = z ^ k * z ^ (n.1 - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkn]
    have hzk : z ^ k ≠ 0 := pow_ne_zero k hz
    have hznk : z ^ (n.1 - k) ≠ 0 := pow_ne_zero (n.1 - k) hz
    rw [← div_eq_mul_inv, hpow]
    field_simp [hzk, hznk]
  · simp

/-- Division form of binomial inversion over a field `K` when `z ≠ 0`. -/
theorem binomialConvolve_eq_iff_div (r : ℕ) (f g : Fin (r + 1) → K) {z : K} (hz : z ≠ 0) :
    (∀ n, f n = binomialConvolve r g z n) ↔
      (∀ n, g n / z ^ n.1 = ∑ j ∈ Finset.range (n.1 + 1),
        if hj : j < r + 1 then
          (-1 : K) ^ (n.1 - j) * (n.1.choose j : K) * (f ⟨j, hj⟩ / z ^ j)
        else 0) := by
  rw [binomialConvolve_eq_iff]
  refine forall_congr' fun n ↦ ?_
  have hzn : z ^ n.1 ≠ 0 := pow_ne_zero n.1 hz
  have hsum :
      (∑ j ∈ Finset.range (n.1 + 1),
          if hj : j < r + 1 then
            (-1 : K) ^ (n.1 - j) * (n.1.choose j : K) * f ⟨j, hj⟩ * z ^ (n.1 - j)
          else 0) / z ^ n.1 =
        ∑ j ∈ Finset.range (n.1 + 1),
          if hj : j < r + 1 then
            (-1 : K) ^ (n.1 - j) * (n.1.choose j : K) * (f ⟨j, hj⟩ / z ^ j)
          else 0 := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    split_ifs with hjr
    · have hpow : z ^ n.1 = z ^ j * z ^ (n.1 - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hjn]
      have hzj : z ^ j ≠ 0 := pow_ne_zero j hz
      have hznj : z ^ (n.1 - j) ≠ 0 := pow_ne_zero (n.1 - j) hz
      rw [← div_eq_mul_inv, hpow]
      field_simp [hzj, hznj]
    · simp
  constructor
  · intro h
    rw [h, hsum]
  · intro h
    apply (div_left_inj₀ hzn).mp
    rw [h, hsum]

/-- Solved `g n` division form of binomial inversion over a field `K` when `z ≠ 0`. -/
theorem binomialConvolve_eq_iff_mul_div (r : ℕ) (f g : Fin (r + 1) → K) {z : K} (hz : z ≠ 0) :
    (∀ n, f n = binomialConvolve r g z n) ↔
      (∀ n, g n = z ^ n.1 * ∑ j ∈ Finset.range (n.1 + 1),
        if hj : j < r + 1 then
          (-1 : K) ^ (n.1 - j) * (n.1.choose j : K) * (f ⟨j, hj⟩ / z ^ j)
        else 0) := by
  rw [binomialConvolve_eq_iff_div r f g hz]
  refine forall_congr' fun n ↦ ?_
  have hzn : z ^ n.1 ≠ 0 := pow_ne_zero n.1 hz
  rw [div_eq_iff hzn, mul_comm]

end FieldDivision

end BinomialConvolveInv

/-! ### 3. Creation matrices, nilpotency, characteristic polynomials, and exponentials -/

section CreationAndExp

/-- The `(r + 1) × (r + 1)` shifted creation matrix with `z` on the diagonal, `i` on the
subdiagonal `(i, i - 1)` for `i ≥ 1`, and `0` elsewhere. -/
def creationShift (R : Type*) [CommRing R] (r : ℕ) (z : R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  Matrix.of fun (i j : Fin (r + 1)) ↦
    if i = j then z else if (i : ℕ) = j.1 + 1 then (i.1 : R) else 0

/-- Definitional expansion of `PaperLib.Matrix.creationShift`. -/
theorem creationShift_def (R : Type*) [CommRing R] (r : ℕ) (z : R) :
    creationShift R r z =
      Matrix.of fun (i j : Fin (r + 1)) ↦
        if i = j then z else if (i : ℕ) = j.1 + 1 then (i.1 : R) else 0 := by
  rfl

/-- Entrywise formula for `PaperLib.Matrix.creationShift`. -/
@[simp, grind =]
theorem creationShift_apply (R : Type*) [CommRing R] (r : ℕ) (z : R) (i j : Fin (r + 1)) :
    creationShift R r z i j =
      if i = j then z else if (i : ℕ) = j.1 + 1 then (i.1 : R) else 0 := by
  rfl

/-- `PaperLib.Matrix.creationShift R r z` is lower triangular. -/
theorem isLowerTriangular_creationShift (R : Type*) [CommRing R] (r : ℕ) (z : R) :
    (creationShift R r z).IsLowerTriangular := by
  intro i j hij
  have hij' : (i : ℕ) < (j : ℕ) := hij
  have hne : i ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hij'
  have hsucc : (i : ℕ) ≠ j.1 + 1 := by omega
  simp [creationShift_apply, hne, hsucc]

/-- The characteristic polynomial of `PaperLib.Matrix.creationShift R r z` is
`(X - C z) ^ (r + 1)`. -/
theorem charpoly_creationShift {R : Type*} [CommRing R] (r : ℕ) (z : R) :
    (creationShift R r z).charpoly = (Polynomial.X - Polynomial.C z) ^ (r + 1) := by
  rw [(isLowerTriangular_creationShift R r z).charpoly]
  have himg : Finset.image (OrderDual.toDual : Fin (r + 1) → (Fin (r + 1))ᵒᵈ) Finset.univ =
      Finset.univ := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨OrderDual.ofDual a, rfl⟩
  rw [himg]
  have hterm : ∀ a : (Fin (r + 1))ᵒᵈ,
      ((creationShift R r z).toSquareBlock OrderDual.toDual a).charpoly =
        Polynomial.X - Polynomial.C z := by
    intro a
    have : Unique { i : Fin (r + 1) // OrderDual.toDual i = a } :=
      ⟨⟨⟨OrderDual.ofDual a, rfl⟩⟩, fun x ↦ Subtype.ext x.2⟩
    rw [Matrix.charpoly, Matrix.det_unique]
    simp [Matrix.charmatrix_apply_eq, Matrix.toSquareBlock_def, creationShift_apply]
  rw [Finset.prod_congr rfl fun a _ ↦ hterm a, Finset.prod_const, Finset.card_univ,
    Fintype.card_orderDual, Fintype.card_fin]

/-- The `(r + 1) × (r + 1)` nilpotent creation matrix `creationShift R r 0`, with `i` at
`(i, i - 1)` for `i ≥ 1` and `0` elsewhere. -/
def creation (R : Type*) [CommRing R] (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  creationShift R r 0

/-- Definitional expansion of `PaperLib.Matrix.creation`. -/
theorem creation_def (R : Type*) [CommRing R] (r : ℕ) :
    creation R r = creationShift R r 0 := by
  rfl

/-- Entrywise formula for `PaperLib.Matrix.creation`. -/
@[simp, grind =]
theorem creation_apply (R : Type*) [CommRing R] (r : ℕ) (i j : Fin (r + 1)) :
    creation R r i j = if (i : ℕ) = j.1 + 1 then (i.1 : R) else 0 := by
  rw [creation_def, creationShift_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Decomposition `creationShift R r z = creation R r + z • 1`. -/
theorem creationShift_eq_creation_add_smul_one (R : Type*) [CommRing R] (r : ℕ) (z : R) :
    creationShift R r z = creation R r + z • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R) := by
  ext i j
  rw [creationShift_apply, Matrix.add_apply, Matrix.smul_apply, creation_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Exact falling-factorial entry formula for powers of `PaperLib.Matrix.creation`:
`((creation R r) ^ m) i j = if i.1 = j.1 + m then (i.1.descFactorial m : R) else 0`. -/
@[simp, grind =]
theorem creation_pow_apply {R : Type*} [CommRing R] (r m : ℕ) (i j : Fin (r + 1)) :
    ((creation R r) ^ m) i j = if (i : ℕ) = j.1 + m then (i.1.descFactorial m : R) else 0 := by
  induction m generalizing j with
  | zero =>
    simp [Matrix.one_apply, Fin.ext_iff]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hij : (i : ℕ) = j.1 + (m + 1)
    · have hl : j.1 + 1 < r + 1 := by
        have := i.isLt
        omega
      let l : Fin (r + 1) := ⟨j.1 + 1, hl⟩
      rw [ite_eq_left hij, Finset.sum_eq_single l]
      · have hil : (i : ℕ) = l.1 + m := by dsimp [l]; omega
        have hlj : (l : ℕ) = j.1 + 1 := rfl
        rw [ih, ite_eq_left hil, creation_apply, ite_eq_left hlj]
        have hdesc : i.1.descFactorial (m + 1) = i.1.descFactorial m * l.1 := by
          have him : i.1 - m = l.1 := by omega
          rw [Nat.descFactorial_succ, him, mul_comm]
        rw [hdesc, Nat.cast_mul]
      · intro k _ hk
        have hk' : (k : ℕ) ≠ j.1 + 1 := fun h ↦ hk (Fin.ext h)
        rw [creation_apply, ite_eq_right hk', mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ l))
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : (k : ℕ) = j.1 + 1
      · have hne : (i : ℕ) ≠ k.1 + m := by omega
        rw [ih, ite_eq_right hne, zero_mul]
      · rw [creation_apply, ite_eq_right hk, mul_zero]

/-- Every power of `PaperLib.Matrix.creation R r` of exponent `m ≥ r + 1` vanishes. -/
theorem creation_pow_eq_zero_of_le (R : Type*) [CommRing R] {r m : ℕ} (hm : r + 1 ≤ m) :
    (creation R r) ^ m = 0 := by
  ext i j
  rw [creation_pow_apply, Matrix.zero_apply, ite_eq_right_iff]
  intro hij
  have hi : (i : ℕ) < r + 1 := i.isLt
  omega

/-- The `(r + 1)`-th power of `PaperLib.Matrix.creation R r` vanishes. -/
@[simp]
theorem creation_pow_succ_eq_zero (R : Type*) [CommRing R] (r : ℕ) :
    (creation R r) ^ (r + 1) = 0 :=
  creation_pow_eq_zero_of_le R le_rfl

/-- `PaperLib.Matrix.creation R r` is nilpotent over any commutative ring. -/
theorem isNilpotent_creation (R : Type*) [CommRing R] (r : ℕ) : IsNilpotent (creation R r) :=
  ⟨r + 1, creation_pow_succ_eq_zero R r⟩

/-- Truncated algebraic nilpotent exponential of `z • Matrix.creation R r` over any commutative
`ℚ`-algebra `R`. -/
def nilpotentExp (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) (z : R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  ∑ m ∈ Finset.range (r + 1), algebraMap ℚ R (m.factorial : ℚ)⁻¹ • (z • creation R r) ^ m

/-- Definitional expansion of `PaperLib.Matrix.nilpotentExp`. -/
theorem nilpotentExp_def (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) (z : R) :
    nilpotentExp R r z =
      ∑ m ∈ Finset.range (r + 1), algebraMap ℚ R (m.factorial : ℚ)⁻¹ • (z • creation R r) ^ m := by
  rfl

/-- `PaperLib.Matrix.nilpotentExp R r z` coincides with Mathlib's
`IsNilpotent.exp (z • creation R r)`. -/
theorem nilpotentExp_eq_isNilpotent_exp {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (z : R) :
    nilpotentExp R r z = IsNilpotent.exp (z • creation R r) := by
  have hpow : (z • creation R r) ^ (r + 1) = 0 := by
    rw [smul_pow, creation_pow_succ_eq_zero, smul_zero]
  rw [nilpotentExp_def, IsNilpotent.exp_eq_sum hpow]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ext i j
  simp [Matrix.smul_apply, Algebra.smul_def]

/-- `PaperLib.Matrix.nilpotentExp R r z` equals `PaperLib.Matrix.generalizedPascal R r z`. -/
theorem nilpotentExp_eq_generalizedPascal {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (z : R) :
    nilpotentExp R r z = generalizedPascal R r z := by
  ext i j
  rw [nilpotentExp_def, Matrix.sum_apply, generalizedPascal_apply]
  simp only [Matrix.smul_apply, smul_pow, creation_pow_apply, smul_eq_mul]
  by_cases hji : (j : ℕ) ≤ i
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hji h)]
    have hmem : i.1 - j.1 ∈ Finset.range (r + 1) := by
      rw [Finset.mem_range]
      have := i.isLt
      omega
    rw [Finset.sum_eq_single (i.1 - j.1)]
    · have hij : (i : ℕ) = j.1 + (i.1 - j.1) := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
      have hdesc : i.1.descFactorial (i.1 - j.1) = (i.1 - j.1).factorial * i.1.choose j.1 := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm hji]
      have hfact_ne : ((i.1 - j.1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hinv : algebraMap ℚ R ((i.1 - j.1).factorial : ℚ)⁻¹ *
          ((i.1 - j.1).factorial : R) = 1 := by
        rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hfact_ne, map_one]
      rw [hdesc, Nat.cast_mul]
      calc
        algebraMap ℚ R ((i.1 - j.1).factorial : ℚ)⁻¹ *
            (z ^ (i.1 - j.1) * (((i.1 - j.1).factorial : R) * (i.1.choose j.1 : R)))
          = (algebraMap ℚ R ((i.1 - j.1).factorial : ℚ)⁻¹ * ((i.1 - j.1).factorial : R)) *
              ((i.1.choose j.1 : R) * z ^ (i.1 - j.1)) := by ring
        _ = (i.1.choose j.1 : R) * z ^ (i.1 - j.1) := by rw [hinv, one_mul]
    · intro m _ hm
      have hne : (i : ℕ) ≠ j.1 + m := by omega
      simp [hne]
    · intro hnmem
      exact False.elim (hnmem hmem)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hji)]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hne : (i : ℕ) ≠ j.1 + m := by omega
    simp [hne]

/-- `PaperLib.Matrix.nilpotentExp R r 0` is the identity matrix. -/
@[simp]
theorem nilpotentExp_zero (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) :
    nilpotentExp R r 0 = 1 := by
  rw [nilpotentExp_eq_generalizedPascal, generalizedPascal_zero]

/-- Addition law for `PaperLib.Matrix.nilpotentExp`:
`nilpotentExp R r (z + w) = nilpotentExp R r z * nilpotentExp R r w`. -/
theorem nilpotentExp_add {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (z w : R) :
    nilpotentExp R r (z + w) = nilpotentExp R r z * nilpotentExp R r w := by
  simp only [nilpotentExp_eq_generalizedPascal, generalizedPascal_mul]

/-- Negation-inversion law for `PaperLib.Matrix.nilpotentExp`:
`nilpotentExp R r (-z) = (nilpotentExp R r z)⁻¹`. -/
theorem nilpotentExp_neg {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (z : R) :
    nilpotentExp R r (-z) = (nilpotentExp R r z)⁻¹ := by
  simp only [nilpotentExp_eq_generalizedPascal, generalizedPascal_neg]

/-- `PaperLib.Matrix.nilpotentExp R r z` is a unit in the matrix ring. -/
theorem isUnit_nilpotentExp {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (z : R) :
    IsUnit (nilpotentExp R r z) := by
  rw [nilpotentExp_eq_generalizedPascal]
  exact isUnit_generalizedPascal R r z

section AnalyticExp

/-- Over a normed commutative `ℚ`-algebra `𝔸`, `NormedSpace.exp (z • creation 𝔸 r)` agrees
with `PaperLib.Matrix.nilpotentExp 𝔸 r z`. -/
theorem exp_smul_creation_eq_nilpotentExp {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℚ 𝔸]
    (r : ℕ) (z : 𝔸) :
    NormedSpace.exp (z • creation 𝔸 r) = nilpotentExp 𝔸 r z := by
  rw [NormedSpace.exp_eq_tsum_rat, nilpotentExp_def]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range (r + 1))]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    ext i j
    simp [Matrix.smul_apply, Algebra.smul_def]
  · intro m hm
    rw [Finset.mem_range, not_lt] at hm
    rw [smul_pow, creation_pow_eq_zero_of_le 𝔸 hm, smul_zero, smul_zero]

/-- Over a normed commutative `ℚ`-algebra `𝔸`, `NormedSpace.exp (z • creation 𝔸 r)` equals
`PaperLib.Matrix.generalizedPascal 𝔸 r z`. -/
theorem exp_smul_creation_eq_generalizedPascal {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℚ 𝔸]
    (r : ℕ) (z : 𝔸) :
    NormedSpace.exp (z • creation 𝔸 r) = generalizedPascal 𝔸 r z := by
  rw [exp_smul_creation_eq_nilpotentExp, nilpotentExp_eq_generalizedPascal]

/-- Over a normed complete commutative `ℚ`-algebra `𝔸`, `NormedSpace.exp (z • creation 𝔸 r)` is a
unit in the matrix ring. -/
theorem isUnit_exp_smul_creation {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℚ 𝔸]
    [CompleteSpace 𝔸] (r : ℕ) (z : 𝔸) :
    IsUnit (NormedSpace.exp (z • creation 𝔸 r)) :=
  Matrix.isUnit_exp (z • creation 𝔸 r)

end AnalyticExp

end CreationAndExp

/-! ### 4. Half-transpose matrices via anti-diagonal reversal -/

section HalfTranspose

section Semiring

variable {r : ℕ} {R : Type*} [Semiring R]

/-- Left half-transpose of a square matrix `M` on `Fin (r + 1)`, reversing rows via left
multiplication by `PaperLib.Matrix.reversal (r + 1) R`. -/
def leftHalfTranspose (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  PaperLib.Matrix.reversal (r + 1) R * M

/-- Definitional expansion of `PaperLib.Matrix.leftHalfTranspose`. -/
theorem leftHalfTranspose_def (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    leftHalfTranspose M = PaperLib.Matrix.reversal (r + 1) R * M := by
  rfl

/-- Entrywise formula for `PaperLib.Matrix.leftHalfTranspose M`. -/
@[simp, grind =]
theorem leftHalfTranspose_apply (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (i j : Fin (r + 1)) :
    leftHalfTranspose M i j = M i.rev j :=
  PaperLib.Matrix.reversal_mul_apply M i j

/-- Right half-transpose of a square matrix `M` on `Fin (r + 1)`, reversing columns via right
multiplication by `PaperLib.Matrix.reversal (r + 1) R`. -/
def rightHalfTranspose (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  M * PaperLib.Matrix.reversal (r + 1) R

/-- Definitional expansion of `PaperLib.Matrix.rightHalfTranspose`. -/
theorem rightHalfTranspose_def (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    rightHalfTranspose M = M * PaperLib.Matrix.reversal (r + 1) R := by
  rfl

/-- Entrywise formula for `PaperLib.Matrix.rightHalfTranspose M`. -/
@[simp, grind =]
theorem rightHalfTranspose_apply (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (i j : Fin (r + 1)) :
    rightHalfTranspose M i j = M i j.rev :=
  PaperLib.Matrix.mul_reversal_apply M i j

/-- `PaperLib.Matrix.leftHalfTranspose` is an involution. -/
@[simp]
theorem leftHalfTranspose_leftHalfTranspose (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    leftHalfTranspose (leftHalfTranspose M) = M := by
  rw [leftHalfTranspose_def, leftHalfTranspose_def, ← mul_assoc,
    PaperLib.Matrix.reversal_mul_self, one_mul]

/-- `PaperLib.Matrix.rightHalfTranspose` is an involution. -/
@[simp]
theorem rightHalfTranspose_rightHalfTranspose (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    rightHalfTranspose (rightHalfTranspose M) = M := by
  rw [rightHalfTranspose_def, rightHalfTranspose_def, mul_assoc,
    PaperLib.Matrix.reversal_mul_self, mul_one]

/-- `PaperLib.Matrix.leftHalfTranspose` and `PaperLib.Matrix.rightHalfTranspose` commute. -/
theorem leftHalfTranspose_rightHalfTranspose_comm (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    leftHalfTranspose (rightHalfTranspose M) = rightHalfTranspose (leftHalfTranspose M) := by
  rw [leftHalfTranspose_def, rightHalfTranspose_def, leftHalfTranspose_def, rightHalfTranspose_def,
    mul_assoc]

/-- Applying both half-transposes reverses both rows and columns. -/
theorem leftHalfTranspose_rightHalfTranspose_eq_submatrix
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    leftHalfTranspose (rightHalfTranspose M) = M.submatrix Fin.rev Fin.rev := by
  ext i j
  simp

/-- Applying both half-transposes to `Mᵀ` recovers `M.antitranspose`. -/
theorem leftHalfTranspose_transpose_rightHalfTranspose
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    leftHalfTranspose (rightHalfTranspose Mᵀ) = M.antitranspose := by
  rw [leftHalfTranspose_def, rightHalfTranspose_def, ← mul_assoc,
    PaperLib.Matrix.reversal_mul_transpose_mul_reversal]

/-- Multiplying a right half-transpose on the left of a left half-transpose cancels the shared
reversal matrix: `rightHalfTranspose M * leftHalfTranspose N = M * N`. -/
theorem rightHalfTranspose_mul_leftHalfTranspose
    (M N : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    rightHalfTranspose M * leftHalfTranspose N = M * N := by
  rw [rightHalfTranspose_def, leftHalfTranspose_def, mul_assoc,
    ← mul_assoc (PaperLib.Matrix.reversal (r + 1) R), PaperLib.Matrix.reversal_mul_self, one_mul]

end Semiring

section CommRing

/-- Entrywise formula for the left half-transpose of `PaperLib.Matrix.generalizedPascal R r z`. -/
theorem leftHalfTranspose_generalizedPascal_apply {R : Type*} [CommRing R] (r : ℕ) (z : R)
    (i j : Fin (r + 1)) :
    leftHalfTranspose (generalizedPascal R r z) i j =
      if (i : ℕ) + j.1 ≤ r then ((r - i.1).choose j.1 : R) * z ^ (r - i.1 - j.1) else 0 := by
  rw [leftHalfTranspose_apply, generalizedPascal_apply, Fin.val_rev]
  have hi : (i : ℕ) ≤ r := Nat.le_of_lt_succ i.isLt
  have h1 : r + 1 - (i.1 + 1) = r - i.1 := by omega
  have h2 : (j : ℕ) ≤ r - i.1 ↔ (i : ℕ) + j.1 ≤ r := by omega
  rw [h1]
  simp [h2]

/-- Entrywise formula for the right half-transpose of `PaperLib.Matrix.generalizedPascal R r z`. -/
theorem rightHalfTranspose_generalizedPascal_apply {R : Type*} [CommRing R] (r : ℕ) (z : R)
    (i j : Fin (r + 1)) :
    rightHalfTranspose (generalizedPascal R r z) i j =
      if r ≤ (i : ℕ) + j.1 then (i.1.choose (r - j.1) : R) * z ^ (i.1 + j.1 - r) else 0 := by
  rw [rightHalfTranspose_apply, generalizedPascal_apply, Fin.val_rev]
  have hj : (j : ℕ) ≤ r := Nat.le_of_lt_succ j.isLt
  have h1 : r + 1 - (j.1 + 1) = r - j.1 := by omega
  have h2 : r - j.1 ≤ i.1 ↔ r ≤ (i : ℕ) + j.1 := by omega
  have h3 : i.1 - (r - j.1) = i.1 + j.1 - r := by omega
  rw [h1, h3]
  simp [h2]

/-- Product of `rightHalfTranspose (generalizedPascal R r z)` and
`leftHalfTranspose (generalizedPascal R r w)` equals `generalizedPascal R r (z + w)`. -/
theorem rightHalfTranspose_generalizedPascal_mul_leftHalfTranspose {R : Type*} [CommRing R]
    (r : ℕ) (z w : R) :
    rightHalfTranspose (generalizedPascal R r z) * leftHalfTranspose (generalizedPascal R r w) =
      generalizedPascal R r (z + w) := by
  rw [rightHalfTranspose_mul_leftHalfTranspose, generalizedPascal_mul]

end CommRing

end HalfTranspose

/-! ### 5. Binomial transfer matrices and monomial power vectors -/

section BinomialTransfer

/-- Lower-triangular binomial transfer matrix attached to `g : Fin (r + 1) → R`, with `(i, j)`-entry
`i.1.choose j.1 * g (i.1 - j.1)` when `j.1 ≤ i.1` and `0` otherwise. -/
def binomialTransferMatrix {R : Type*} [CommRing R] (r : ℕ) (g : Fin (r + 1) → R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  Matrix.of fun (i j : Fin (r + 1)) ↦
    if (j : ℕ) ≤ i then (i.1.choose j.1 : R) * g ⟨i.1 - j.1, by have := i.isLt; omega⟩ else 0

/-- Definitional expansion of `PaperLib.Matrix.binomialTransferMatrix`. -/
theorem binomialTransferMatrix_def {R : Type*} [CommRing R] (r : ℕ) (g : Fin (r + 1) → R) :
    binomialTransferMatrix r g =
      Matrix.of fun (i j : Fin (r + 1)) ↦
        if (j : ℕ) ≤ i then
          (i.1.choose j.1 : R) * g ⟨i.1 - j.1, by have := i.isLt; omega⟩
        else 0 := by
  rfl

/-- Entrywise formula for `PaperLib.Matrix.binomialTransferMatrix`. -/
@[simp, grind =]
theorem binomialTransferMatrix_apply {R : Type*} [CommRing R] (r : ℕ) (g : Fin (r + 1) → R)
    (i j : Fin (r + 1)) :
    binomialTransferMatrix r g i j =
      if (j : ℕ) ≤ i then
        (i.1.choose j.1 : R) * g ⟨i.1 - j.1, by have := i.isLt; omega⟩
      else 0 := by
  rfl

/-- Monomial power vector `j ↦ z ^ j.1` on `Fin (r + 1)`. -/
def monomialPowerVec {R : Type*} [Semiring R] (r : ℕ) (z : R) : Fin (r + 1) → R :=
  fun j ↦ z ^ j.1

/-- Definitional expansion of `PaperLib.Matrix.monomialPowerVec`. -/
theorem monomialPowerVec_def {R : Type*} [Semiring R] (r : ℕ) (z : R) :
    monomialPowerVec r z = fun j ↦ z ^ j.1 := by
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.monomialPowerVec`. -/
@[simp, grind =]
theorem monomialPowerVec_apply {R : Type*} [Semiring R] (r : ℕ) (z : R) (j : Fin (r + 1)) :
    monomialPowerVec r z j = z ^ j.1 := by
  rfl

/-- At `g = monomialPowerVec r w`, `PaperLib.Matrix.binomialTransferMatrix r g` coincides with
`PaperLib.Matrix.generalizedPascal R r w`. -/
theorem binomialTransferMatrix_monomialPowerVec {R : Type*} [CommRing R] (r : ℕ) (w : R) :
    binomialTransferMatrix r (monomialPowerVec r w) = generalizedPascal R r w := by
  ext i j
  simp [binomialTransferMatrix_apply, generalizedPascal_apply, monomialPowerVec_apply]

/-- Multiplying `PaperLib.Matrix.binomialTransferMatrix r g` on the right by
`PaperLib.Matrix.monomialPowerVec r z` yields `PaperLib.Matrix.binomialConvolve r g z`. -/
theorem binomialTransferMatrix_mulVec_monomialPowerVec {R : Type*} [CommRing R] (r : ℕ)
    (g : Fin (r + 1) → R) (z : R) :
    binomialTransferMatrix r g *ᵥ monomialPowerVec r z = binomialConvolve r g z := by
  ext n
  rw [Matrix.mulVec, dotProduct, binomialConvolve_def]
  have hzero :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ ¬ (j : ℕ) ≤ n.1),
          binomialTransferMatrix r g n j * monomialPowerVec r z j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [binomialTransferMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hj), zero_mul]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (r + 1)))
    (fun j ↦ (j : ℕ) ≤ n.1) (fun j ↦ binomialTransferMatrix r g n j * monomialPowerVec r z j)
  rw [hzero, add_zero] at hsplit
  have hsum :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ (j : ℕ) ≤ n.1),
          binomialTransferMatrix r g n j * monomialPowerVec r z j) =
        ∑ j ∈ Finset.range (n.1 + 1),
          if hj : j < r + 1 then (n.1.choose j : R) * g ⟨n.1 - j, by omega⟩ * z ^ j else 0 := by
    refine Finset.sum_bij' (fun j _ ↦ j.1)
      (fun j hj ↦ ⟨j, by have := Finset.mem_range.mp hj; have := n.isLt; omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    · intro j hj
      have := Finset.mem_range.mp hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro j _
      exact Fin.ext rfl
    · intro _ _
      rfl
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjlt : j.1 < r + 1 := j.isLt
      rw [dite_eq_left hjlt, binomialTransferMatrix_apply,
        ite_eq_left hj, monomialPowerVec_apply]
  rw [← hsplit, hsum]
  refine Finset.sum_bij' (fun j _ ↦ n.1 - j) (fun k _ ↦ n.1 - k) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have := Finset.mem_range.mp hj
    exact Finset.mem_range.mpr (by omega)
  · intro k hk
    have := Finset.mem_range.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro j hj
    have := Finset.mem_range.mp hj
    omega
  · intro k hk
    have := Finset.mem_range.mp hk
    omega
  · intro j hj
    have hjn : j ≤ n.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjlt : j < r + 1 := by have := n.isLt; omega
    have hklt : n.1 - j < r + 1 := by have := n.isLt; omega
    rw [dite_eq_left hjlt, dite_eq_left hklt, Nat.choose_symm hjn, Nat.sub_sub_self hjn]

/-- Multiplying `PaperLib.Matrix.generalizedPascal R r z` on the right by
`PaperLib.Matrix.monomialPowerVec r w` yields `PaperLib.Matrix.monomialPowerVec r (z + w)`. -/
theorem generalizedPascal_mulVec_monomialPowerVec {R : Type*} [CommRing R] (r : ℕ) (z w : R) :
    generalizedPascal R r z *ᵥ monomialPowerVec r w = monomialPowerVec r (z + w) := by
  ext n
  rw [generalizedPascal_mulVec, monomialPowerVec_def, binomialConvolve_eq_sum_nat,
    monomialPowerVec_apply, add_comm z w, add_pow w z n.1]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

end BinomialTransfer

/-! ### 6. Concrete low-dimensional witnesses (`r = 1, 2`) -/

section Witnesses

/-- At `r = 1` over any nontrivial commutative ring `R`, `PaperLib.Matrix.creation R 1 ≠ 0` while
`(creation R 1) ^ 2 = 0` (exact nilpotency index `2`). -/
theorem creation_fin_two_ne_zero {R : Type*} [CommRing R] [Nontrivial R] :
    creation R 1 ≠ 0 ∧ (creation R 1) ^ 2 = 0 := by
  refine ⟨fun h ↦ ?_, creation_pow_succ_eq_zero R 1⟩
  have h10 := congrFun (congrFun h 1) 0
  rw [creation_apply, Matrix.zero_apply] at h10
  simp at h10

/-- Explicit `r = 1` (`Fin 2`) witness over `ℤ` for generalized Pascal entries, inversion, and
left half-transposition. -/
private theorem generalizedPascal_fin_two_int_witness :
    generalizedPascal ℤ 1 3 1 0 = 3 ∧
      generalizedPascal ℤ 1 3 * generalizedPascal ℤ 1 (-3) = 1 ∧
      leftHalfTranspose (generalizedPascal ℤ 1 3) 0 0 = 3 := by
  refine ⟨?_, generalizedPascal_mul_neg ℤ 1 3, ?_⟩
  · rw [generalizedPascal_apply]
    decide
  · rw [leftHalfTranspose_generalizedPascal_apply]
    decide

/-- Explicit `r = 1` (`Fin 2`) witness over `ℤ` for `PaperLib.Matrix.binomialConvolve` and its
inverse. -/
private theorem binomialConvolve_fin_two_int_witness :
    let g : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else 5
    let f : Fin 2 → ℤ := binomialConvolve 1 g 3
    f 1 = 11 ∧
      (∑ j ∈ Finset.range 2,
        if hj : j < 2 then
          (-1 : ℤ) ^ (1 - j) * (Nat.choose 1 j : ℤ) * f ⟨j, hj⟩ * (3 : ℤ) ^ (1 - j)
        else 0) = g 1 := by
  intro g f
  have hfor : ∀ n : Fin 2, f n = binomialConvolve 1 g 3 n := fun _ ↦ rfl
  have hinv := (binomialConvolve_eq_iff 1 f g 3).mp hfor 1
  refine ⟨?_, hinv.symm⟩
  dsimp [f]
  rw [binomialConvolve_def]
  decide

/-- At `r = 2` over any characteristic-zero commutative ring `R`,
`(PaperLib.Matrix.creation R 2) ^ 2 ≠ 0` (sharpness of the nilpotency index `3`). -/
theorem creation_fin_three_sq_ne_zero {R : Type*} [CommRing R] [CharZero R] :
    (creation R 2) ^ 2 ≠ 0 := by
  intro h
  have h20 := congrFun (congrFun h 2) 0
  rw [creation_pow_apply, Matrix.zero_apply] at h20
  simp [Nat.descFactorial_succ] at h20

/-- Over `ZMod 2`, `(PaperLib.Matrix.creation (ZMod 2) 2) ^ 2 = 0`, showing characteristic-zero (or
odd-characteristic) is essential for `(creation R 2) ^ 2 ≠ 0`. -/
theorem creation_fin_three_char_two_sq_eq_zero :
    (creation (ZMod 2) 2) ^ 2 = 0 := by
  ext i j
  rw [creation_pow_apply, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit `r = 2` (`Fin 3`) witness over `ℤ` and `ℝ` for generalized Pascal multiplication,
characteristic polynomial of `creationShift`, and the analytic matrix exponential. -/
private theorem generalizedPascal_fin_three_witness :
    generalizedPascal ℤ 2 2 2 0 = 4 ∧
      generalizedPascal ℤ 2 2 * generalizedPascal ℤ 2 3 = generalizedPascal ℤ 2 5 ∧
      (creationShift ℤ 2 7).charpoly = (Polynomial.X - Polynomial.C 7) ^ 3 ∧
      (NormedSpace.exp ((2 : ℝ) • creation ℝ 2)) 2 0 = 4 := by
  refine ⟨?_, ?_, charpoly_creationShift 2 7, ?_⟩
  · rw [generalizedPascal_apply]
    decide
  · rw [generalizedPascal_mul]
    norm_num
  · rw [exp_smul_creation_eq_generalizedPascal, generalizedPascal_apply]
    norm_num

/-- Explicit `r = 2` (`Fin 3`) witness over `ℤ` for `PaperLib.Matrix.binomialTransferMatrix` acting
on `PaperLib.Matrix.monomialPowerVec`. -/
private theorem binomialTransferMatrix_fin_three_int_witness :
    let g : Fin 3 → ℤ := fun k ↦ (k.1 : ℤ) + 1
    (binomialTransferMatrix 2 g *ᵥ monomialPowerVec 2 2) 2 = 15 := by
  intro g
  rw [binomialTransferMatrix_mulVec_monomialPowerVec, binomialConvolve_def]
  decide

end Witnesses

end PaperLib.Matrix

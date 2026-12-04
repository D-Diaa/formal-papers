/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.FirstInstability
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor

import PaperLib.Analysis.ODE.ComplexRouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The Routh Array and Arbitrary-Degree Real Routh–Hurwitz Stability

This module develops Edward John Routh's tabular stability recursion under standard Lean axioms
for monic real polynomials of arbitrary degree `n : ℕ`, connects the one-step Routh degree
reduction to the complex Bilharz–Frank degree reduction via `z = Complex.I * μ`, derives explicit
quartic and quintic stability criteria, and characterizes local asymptotic stability of
finite-dimensional linear autonomous differential equations:

1. **Monic real polynomials and the Routh array (`PaperLib.Polynomial`)**:
   `PaperLib.Polynomial.monicRealPoly`, `PaperLib.Polynomial.routhEntry`, active width vanishing
   `PaperLib.Polynomial.routhEntry_eq_zero_of_lt` (`n / 2 < j`), and
   `PaperLib.Polynomial.IsRouthStable`.
2. **One-step Routh reduction and arbitrary-degree Routh–Hurwitz theorem (`PaperLib.Polynomial`)**:
   `PaperLib.Polynomial.routhReducedCoeff`, exact row-scaling
   `PaperLib.Polynomial.routhEntry_succ_eq_mul_routhEntry`,
   `PaperLib.Polynomial.isRouthStable_succ_iff`, and the arbitrary-degree left half-plane
   equivalences `PaperLib.Polynomial.forall_re_neg_of_monicRealPoly_iff_isRouthStable` and
   `PaperLib.Polynomial.forall_re_neg_of_monic_iff_routhEntry_pos`.
3. **Quartic and quintic Routh–Hurwitz criteria (`PaperLib.Polynomial`)**:
   `PaperLib.Polynomial.isRouthStable_four_iff`,
   `PaperLib.Polynomial.forall_re_neg_of_quartic_routh_iff`,
   `PaperLib.Polynomial.quinticRouthQ4_eq`, `PaperLib.Polynomial.isRouthStable_five_iff`, and
   `PaperLib.Polynomial.forall_re_neg_of_quintic_routh_iff`.
4. **Matrix Routh criterion and autonomous ODE local asymptotic stability (`PaperLib.Matrix`,
   `PaperLib.ODE`)**:
   `PaperLib.Matrix.charpolyDescCoeff`,
   `PaperLib.Matrix.charpoly_eq_monicRealPoly_charpolyDescCoeff`,
   `PaperLib.Matrix.isHurwitzStable_iff_isRouthStable`, global-trajectory stability bridges
   (`PaperLib.ODE.isExpStableOn_of_hasFDerivAt_isHurwitzStable`,
   `PaperLib.ODE.isAsympStableOn_of_hasFDerivAt_isHurwitzStable`,
   `PaperLib.ODE.isLyapunovStableOn_of_hasFDerivAt_isHurwitzStable`), and the exact linear
   equivalence `PaperLib.ODE.isLocallyAsymptoticallyStable_mulVec_iff_isHurwitzStable` /
   `PaperLib.ODE.isLocallyAsymptoticallyStable_mulVec_iff_isRouthStable`.

## Main declarations

* `PaperLib.Polynomial.monicRealPoly`, `PaperLib.Polynomial.coeff_monicRealPoly`,
  `PaperLib.Polynomial.monic_monicRealPoly`, `PaperLib.Polynomial.natDegree_monicRealPoly`,
  `PaperLib.Polynomial.monicRealPoly_descCoeff`.
* `PaperLib.Polynomial.routhEntry`, `PaperLib.Polynomial.routhEntry_eq_zero_of_lt`,
  `PaperLib.Polynomial.IsRouthStable`, `PaperLib.Polynomial.routhReducedCoeff`,
  `PaperLib.Polynomial.routhEntry_succ_eq_mul_routhEntry`,
  `PaperLib.Polynomial.isRouthStable_succ_iff`.
* `PaperLib.Polynomial.forall_re_neg_of_monicRealPoly_iff_isRouthStable`,
  `PaperLib.Polynomial.forall_re_neg_of_monic_iff_routhEntry_pos`.
* `PaperLib.Polynomial.isRouthStable_four_iff`,
  `PaperLib.Polynomial.forall_re_neg_of_quartic_routh_iff`,
  `PaperLib.Polynomial.quinticRouthQ4_eq`, `PaperLib.Polynomial.isRouthStable_five_iff`,
  `PaperLib.Polynomial.forall_re_neg_of_quintic_routh_iff`.
* `PaperLib.Matrix.charpolyDescCoeff`,
  `PaperLib.Matrix.charpoly_eq_monicRealPoly_charpolyDescCoeff`,
  `PaperLib.Matrix.isHurwitzStable_iff_isRouthStable`,
  `PaperLib.ODE.isExpStableOn_of_hasFDerivAt_isHurwitzStable`,
  `PaperLib.ODE.isAsympStableOn_of_hasFDerivAt_isHurwitzStable`,
  `PaperLib.ODE.isLyapunovStableOn_of_hasFDerivAt_isHurwitzStable`,
  `PaperLib.ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isRouthStable`,
  `PaperLib.ODE.isLocallyAsymptoticallyStable_mulVec_iff_isHurwitzStable`,
  `PaperLib.ODE.isLocallyAsymptoticallyStable_mulVec_iff_isRouthStable`.
-/

public section

open Filter Matrix Metric Polynomial Set Topology

namespace PaperLib.Polynomial

/-! ### 1. Monic Real Polynomials and the Routh Array -/

section MonicRealPolyAndRouth

/-- Monic real polynomial `X ^ n + ∑ m ∈ Finset.Icc 1 n, C (c m) * X ^ (n - m)` of degree `n`
with descending coefficient sequence `c : ℕ → ℝ`. -/
@[expose]
noncomputable def monicRealPoly (n : ℕ) (c : ℕ → ℝ) : Polynomial ℝ :=
  X ^ n + ∑ m ∈ Finset.Icc 1 n, C (c m) * X ^ (n - m)

/-- Defining formula for `PaperLib.Polynomial.monicRealPoly`. -/
theorem monicRealPoly_def (n : ℕ) (c : ℕ → ℝ) :
    monicRealPoly n c = X ^ n + ∑ m ∈ Finset.Icc 1 n, C (c m) * X ^ (n - m) := rfl

/-- Coefficient evaluation of `Polynomial.monicRealPoly`. -/
@[simp, grind =]
theorem coeff_monicRealPoly (n : ℕ) (c : ℕ → ℝ) (k : ℕ) :
    (monicRealPoly n c).coeff k =
      if k = n then 1 else if k < n then c (n - k) else 0 := by
  rw [monicRealPoly_def, coeff_add, coeff_X_pow, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hkn : k = n
  · subst hkn
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have h0 : ∑ m ∈ Finset.Icc 1 k, (if k = k - m then c m else 0) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hmk⟩
        exact ite_eq_right (by omega)
    rw [h0, add_zero]
  · rw [ite_eq_right hkn, ite_eq_right hkn, zero_add]
    by_cases hlt : k < n
    · rw [ite_eq_left hlt, Finset.sum_eq_single (n - k)]
      · simp [Nat.sub_sub_self hlt.le]
      · intro m hm hne
        have hmn := (Finset.mem_Icc.mp hm).2
        exact ite_eq_right (by omega)
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
    · rw [ite_eq_right hlt]
      exact Finset.sum_eq_zero fun m hm ↦ by
        have hmn := (Finset.mem_Icc.mp hm).2
        exact ite_eq_right (by omega)

/-- `Polynomial.monicRealPoly n c` has degree `n`. -/
@[simp, grind =]
theorem natDegree_monicRealPoly (n : ℕ) (c : ℕ → ℝ) :
    (monicRealPoly n c).natDegree = n :=
  le_antisymm
    (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [coeff_monicRealPoly, ite_eq_right (by omega), ite_eq_right (by omega)])
    (le_natDegree_of_ne_zero (by rw [coeff_monicRealPoly, ite_eq_left rfl]; exact one_ne_zero))

/-- Every `Polynomial.monicRealPoly n c` is monic. -/
theorem monic_monicRealPoly (n : ℕ) (c : ℕ → ℝ) : (monicRealPoly n c).Monic := by
  rw [Monic, leadingCoeff, natDegree_monicRealPoly, coeff_monicRealPoly, ite_eq_left rfl]

/-- Real evaluation of `Polynomial.monicRealPoly`. -/
@[simp, grind =]
theorem eval_monicRealPoly (n : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    (monicRealPoly n c).eval x = x ^ n + ∑ m ∈ Finset.Icc 1 n, c m * x ^ (n - m) := by
  rw [monicRealPoly_def, eval_add, eval_pow, eval_X, eval_finsetSum]
  exact congrArg (x ^ n + ·) (Finset.sum_congr rfl fun _ _ ↦ by simp)

/-- Algebra evaluation of `Polynomial.monicRealPoly` over any `ℝ`-algebra `A`. -/
@[simp, grind =]
theorem aeval_monicRealPoly {A : Type*} [CommSemiring A] [Algebra ℝ A]
    (n : ℕ) (c : ℕ → ℝ) (z : A) :
    aeval z (monicRealPoly n c) =
      z ^ n + ∑ m ∈ Finset.Icc 1 n, algebraMap ℝ A (c m) * z ^ (n - m) := by
  rw [monicRealPoly_def, map_add, map_pow, aeval_X, map_sum]
  exact congrArg (z ^ n + ·) (Finset.sum_congr rfl fun _ _ ↦ by simp)

/-- Degree-`0` specialization of `Polynomial.monicRealPoly`. -/
@[simp, grind =]
theorem monicRealPoly_zero (c : ℕ → ℝ) : monicRealPoly 0 c = 1 := by
  simp [monicRealPoly_def]

/-- Reconstruction of any monic real polynomial `p` from its descending coefficients
`m ↦ p.coeff (p.natDegree - m)`. -/
theorem monicRealPoly_descCoeff {p : ℝ[X]} (hp : p.Monic) :
    monicRealPoly p.natDegree (fun m ↦ p.coeff (p.natDegree - m)) = p := by
  ext k
  rw [coeff_monicRealPoly]
  split_ifs with heq hlt
  · subst heq; exact hp.leadingCoeff.symm
  · congr 1; omega
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- The Routh array entry `routhEntry n c i j` at row `i` and column `j` for `monicRealPoly n c`. -/
@[expose]
noncomputable def routhEntry (n : ℕ) (c : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => if 2 * j ≤ n then (if j = 0 then 1 else c (2 * j)) else 0
  | 1, j => if 2 * j + 1 ≤ n then c (2 * j + 1) else 0
  | i + 2, j =>
      (routhEntry n c (i + 1) 0 * routhEntry n c i (j + 1) -
        routhEntry n c i 0 * routhEntry n c (i + 1) (j + 1)) / routhEntry n c (i + 1) 0

/-- Defining case split for `PaperLib.Polynomial.routhEntry`. -/
theorem routhEntry_def (n : ℕ) (c : ℕ → ℝ) (i j : ℕ) :
    routhEntry n c i j =
      match i with
      | 0 => if 2 * j ≤ n then (if j = 0 then 1 else c (2 * j)) else 0
      | 1 => if 2 * j + 1 ≤ n then c (2 * j + 1) else 0
      | k + 2 =>
          (routhEntry n c (k + 1) 0 * routhEntry n c k (j + 1) -
            routhEntry n c k 0 * routhEntry n c (k + 1) (j + 1)) / routhEntry n c (k + 1) 0 := by
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

/-- Row-`0` formula for `PaperLib.Polynomial.routhEntry`. -/
@[simp, grind =]
theorem routhEntry_zero (n : ℕ) (c : ℕ → ℝ) (j : ℕ) :
    routhEntry n c 0 j = if 2 * j ≤ n then (if j = 0 then 1 else c (2 * j)) else 0 := rfl

/-- Row-`1` formula for `PaperLib.Polynomial.routhEntry`. -/
@[simp, grind =]
theorem routhEntry_one (n : ℕ) (c : ℕ → ℝ) (j : ℕ) :
    routhEntry n c 1 j = if 2 * j + 1 ≤ n then c (2 * j + 1) else 0 := rfl

/-- Recursive row `i + 2` formula for `PaperLib.Polynomial.routhEntry`. -/
@[grind =]
theorem routhEntry_add_two (n : ℕ) (c : ℕ → ℝ) (i j : ℕ) :
    routhEntry n c (i + 2) j =
      (routhEntry n c (i + 1) 0 * routhEntry n c i (j + 1) -
        routhEntry n c i 0 * routhEntry n c (i + 1) (j + 1)) / routhEntry n c (i + 1) 0 := rfl

/-- Top-left Routh entry `routhEntry n c 0 0` is identically `1`. -/
theorem routhEntry_zero_zero (n : ℕ) (c : ℕ → ℝ) : routhEntry n c 0 0 = 1 := by simp

/-- First pivot `routhEntry n c 1 0` equals `c 1` whenever `0 < n`. -/
theorem routhEntry_one_zero {n : ℕ} (hn : 0 < n) (c : ℕ → ℝ) : routhEntry n c 1 0 = c 1 := by
  rw [routhEntry_one, ite_eq_left (by omega)]

/-- Active-width vanishing: every Routh array entry in column `j > n / 2` is zero, so each row
has at most `n / 2 + 1` active columns `0, 1, ..., n / 2`. -/
theorem routhEntry_eq_zero_of_lt (n : ℕ) (c : ℕ → ℝ) :
    ∀ i {j : ℕ}, n / 2 < j → routhEntry n c i j = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro j hj
    match i with
    | 0 => rw [routhEntry_zero, ite_eq_right (by omega)]
    | 1 => rw [routhEntry_one, ite_eq_right (by omega)]
    | k + 2 =>
      rw [routhEntry_add_two, ih k (by omega) (by omega : n / 2 < j + 1),
        ih (k + 1) (by omega) (by omega : n / 2 < j + 1)]
      simp

/-- Routh stability of `(n, c)`: every first-column pivot `routhEntry n c i 0` for `0 ≤ i ≤ n`
is strictly positive. -/
@[expose]
def IsRouthStable (n : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ i ≤ n, 0 < routhEntry n c i 0

/-- Defining formula for `PaperLib.Polynomial.IsRouthStable`. -/
theorem isRouthStable_def (n : ℕ) (c : ℕ → ℝ) :
    IsRouthStable n c = (∀ i ≤ n, 0 < routhEntry n c i 0) := rfl

/-- Equational characterization of `PaperLib.Polynomial.IsRouthStable`. -/
@[grind =]
theorem isRouthStable_iff (n : ℕ) (c : ℕ → ℝ) :
    IsRouthStable n c ↔ ∀ i ≤ n, 0 < routhEntry n c i 0 := Iff.rfl

/-- Degree `0` is unconditionally Routh stable. -/
theorem isRouthStable_zero (c : ℕ → ℝ) : IsRouthStable 0 c := by
  intro i hi
  obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
  simp

end MonicRealPolyAndRouth

/-! ### 2. One-Step Routh Reduction and Arbitrary-Degree Routh–Hurwitz Theorem -/

section RouthReductionAndGeneralTheorem

/-- One-step Routh reduced coefficient sequence reducing degree `n + 1` to degree `n`. -/
@[expose]
noncomputable def routhReducedCoeff (n : ℕ) (c : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m % 2 = 0 then
    (if 2 * (m / 2) + 1 ≤ n + 1 then c (2 * (m / 2) + 1) else 0) / c 1
  else
    ((if 2 * (m / 2) + 2 ≤ n + 1 then c (2 * (m / 2) + 2) else 0) -
      (if 2 * (m / 2) + 3 ≤ n + 1 then c (2 * (m / 2) + 3) else 0) / c 1) / c 1

/-- Defining formula for `PaperLib.Polynomial.routhReducedCoeff`. -/
theorem routhReducedCoeff_def (n : ℕ) (c : ℕ → ℝ) (m : ℕ) :
    routhReducedCoeff n c m =
      if m % 2 = 0 then
        (if 2 * (m / 2) + 1 ≤ n + 1 then c (2 * (m / 2) + 1) else 0) / c 1
      else
        ((if 2 * (m / 2) + 2 ≤ n + 1 then c (2 * (m / 2) + 2) else 0) -
          (if 2 * (m / 2) + 3 ≤ n + 1 then c (2 * (m / 2) + 3) else 0) / c 1) / c 1 := rfl

@[simp, grind =]
theorem routhReducedCoeff_even (n : ℕ) (c : ℕ → ℝ) (q : ℕ) :
    routhReducedCoeff n c (2 * q) =
      (if 2 * q + 1 ≤ n + 1 then c (2 * q + 1) else 0) / c 1 := by
  simp [routhReducedCoeff_def]

@[simp, grind =]
theorem routhReducedCoeff_odd (n : ℕ) (c : ℕ → ℝ) (q : ℕ) :
    routhReducedCoeff n c (2 * q + 1) =
      ((if 2 * q + 2 ≤ n + 1 then c (2 * q + 2) else 0) -
        (if 2 * q + 3 ≤ n + 1 then c (2 * q + 3) else 0) / c 1) / c 1 := by
  rw [routhReducedCoeff_def]
  simp [show (2 * q + 1) % 2 = 1 by omega, show (2 * q + 1) / 2 = q by omega]

/-- **One-step Routh array row-scaling identity**: when `c 1 ≠ 0`, row `i + 1` of the degree-`(n+1)`
Routh array equals `c 1` times row `i` of the degree-`n` Routh array of `routhReducedCoeff n c`
for every `i, j : ℕ` (including when intermediate pivots vanish under totalized `/ 0 = 0`). -/
theorem routhEntry_succ_eq_mul_routhEntry (n : ℕ) {c : ℕ → ℝ} (hc1 : c 1 ≠ 0) :
    ∀ i j : ℕ, routhEntry (n + 1) c (i + 1) j = c 1 * routhEntry n (routhReducedCoeff n c) i j := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro j
    match i with
    | 0 =>
      rw [routhEntry_one, routhEntry_zero]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · simp only [hj0, ↓reduceIte, routhReducedCoeff_even]
        have hiff : (2 * j ≤ n) ↔ (2 * j + 1 ≤ n + 1) := by omega
        by_cases hle : 2 * j ≤ n
        · rw [ite_eq_left hle, ite_eq_left (hiff.mp hle), mul_div_cancel₀ _ hc1]
        · rw [ite_eq_right hle, ite_eq_right (mt hiff.mpr hle), mul_zero]
    | 1 =>
      rw [routhEntry_add_two (n + 1) c 0 j, routhEntry_zero_zero, routhEntry_one_zero (by omega),
        routhEntry_zero, routhEntry_one, routhEntry_one, routhReducedCoeff_odd]
      simp only [Nat.succ_ne_zero, ↓reduceIte, show 2 * (j + 1) = 2 * j + 2 by omega, one_mul]
      rw [show 2 * j + 2 + 1 = 2 * j + 3 by omega]
      by_cases hle : 2 * j + 1 ≤ n
      · rw [ite_eq_left hle, ite_eq_left (by omega : 2 * j + 2 ≤ n + 1), mul_div_cancel₀ _ hc1]
        field_simp [hc1]
      · rw [ite_eq_right hle, ite_eq_right (by omega : ¬ (2 * j + 2 ≤ n + 1)),
          ite_eq_right (by omega : ¬ (2 * j + 3 ≤ n + 1))]
        simp
    | k + 2 =>
      rw [routhEntry_add_two (n + 1) c (k + 1) j, routhEntry_add_two n _ k j,
        ih k (by omega) 0, ih k (by omega) (j + 1),
        ih (k + 1) (by omega) 0, ih (k + 1) (by omega) (j + 1)]
      by_cases hp : routhEntry n (routhReducedCoeff n c) (k + 1) 0 = 0
      · simp [hp]
      · field_simp [hc1, hp]

/-- **One-step Routh stability reduction**: `IsRouthStable (n + 1) c` holds if and only if
`0 < c 1` and `IsRouthStable n (routhReducedCoeff n c)`. -/
theorem isRouthStable_succ_iff (n : ℕ) (c : ℕ → ℝ) :
    IsRouthStable (n + 1) c ↔ 0 < c 1 ∧ IsRouthStable n (routhReducedCoeff n c) := by
  constructor
  · intro h
    have hc1 : 0 < c 1 := by simpa [routhEntry_one_zero (Nat.succ_pos n)] using h 1 (by omega)
    refine ⟨hc1, fun i hi ↦ ?_⟩
    have hpos := h (i + 1) (by omega)
    rw [routhEntry_succ_eq_mul_routhEntry n hc1.ne' i 0] at hpos
    exact (mul_pos_iff_of_pos_left hc1).mp hpos
  · rintro ⟨hc1, hred⟩ i hi
    cases i with
    | zero => simp
    | succ i =>
      rw [routhEntry_succ_eq_mul_routhEntry n hc1.ne' i 0]
      exact mul_pos hc1 (hred i (by omega))

private def routhBilharzReal (n : ℕ) (c : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m % 2 = 0 then (-1 : ℝ) ^ (m / 2) * (if m = 0 then 1 else if m ≤ n then c m else 0) else 0

private def routhBilharzImag (n : ℕ) (c : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m % 2 = 0 then 0 else (-1 : ℝ) ^ (m / 2 + 1) * (if m ≤ n then c m else 0)

private lemma routhBilharzReal_zero (n : ℕ) (c : ℕ → ℝ) : routhBilharzReal n c 0 = 1 := by
  simp [routhBilharzReal]

private lemma routhBilharzImag_zero (n : ℕ) (c : ℕ → ℝ) : routhBilharzImag n c 0 = 0 := by
  simp [routhBilharzImag]

private lemma routhBilharzImag_one {n : ℕ} (hn : 1 ≤ n) (c : ℕ → ℝ) :
    routhBilharzImag n c 1 = -c 1 := by
  simp [routhBilharzImag, hn]

private lemma neg_I_pow_eq_routhBilharz {n m : ℕ} (hmn : m ≤ n) (c : ℕ → ℝ) :
    (-Complex.I) ^ m * (if m = 0 then (1 : ℂ) else (c m : ℂ)) =
      (routhBilharzReal n c m : ℂ) + Complex.I * (routhBilharzImag n c m : ℂ) := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have hm_eq : m = 2 * (m / 2) := by omega
    have hpow : (-Complex.I) ^ m = ((-1 : ℝ) ^ (m / 2) : ℂ) := by
      conv_lhs => rw [hm_eq, pow_mul]
      rw [show (-Complex.I) ^ 2 = (-1 : ℂ) by rw [neg_sq, Complex.I_sq]]
      push_cast; rfl
    rw [hpow]
    simp only [routhBilharzReal, routhBilharzImag, hm, ↓reduceIte, hmn, Complex.ofReal_zero,
      mul_zero, add_zero]
    split_ifs <;> push_cast <;> ring
  · have hm_eq : m = 2 * (m / 2) + 1 := by omega
    have hm0 : m ≠ 0 := by omega
    have hpow : (-Complex.I) ^ m = Complex.I * ((-1 : ℝ) ^ (m / 2 + 1) : ℂ) := by
      conv_lhs => rw [hm_eq, pow_succ, pow_mul]
      rw [show (-Complex.I) ^ 2 = (-1 : ℂ) by rw [neg_sq, Complex.I_sq], pow_succ]
      push_cast; ring
    rw [hpow]
    simp only [routhBilharzReal, routhBilharzImag, hm, one_ne_zero, ↓reduceIte, hm0, hmn,
      Complex.ofReal_zero, zero_add]
    push_cast; ring

private lemma neg_I_pow_mul_aeval_I_mul_monicRealPoly (n : ℕ) (c : ℕ → ℝ) (μ : ℂ) :
    (-Complex.I) ^ n * aeval (Complex.I * μ) (monicRealPoly n c) =
      (complexPoly n (routhBilharzReal n c) (routhBilharzImag n c)).eval μ := by
  have hnegI_I : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  have hsplit : ∀ m ≤ n,
      (-Complex.I) ^ n * ((Complex.I * μ) ^ (n - m)) = (-Complex.I) ^ m * μ ^ (n - m) := by
    intro m hm
    have hn_pow : (-Complex.I) ^ n = (-Complex.I) ^ m * (-Complex.I) ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_of_le hm]
    calc (-Complex.I) ^ n * ((Complex.I * μ) ^ (n - m))
        = (-Complex.I) ^ m * (-Complex.I) ^ (n - m) * (Complex.I ^ (n - m) * μ ^ (n - m)) := by
            rw [hn_pow, mul_pow]
      _ = (-Complex.I) ^ m * (((-Complex.I) * Complex.I) ^ (n - m)) * μ ^ (n - m) := by
            rw [← mul_pow]; ring
      _ = (-Complex.I) ^ m * μ ^ (n - m) := by rw [hnegI_I, one_pow, mul_one]
  rw [aeval_monicRealPoly, eval_complexPoly, Finset.range_eq_Ico]
  have hIco : Finset.Ico 0 (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIco, Finset.sum_insert (by simp), Nat.sub_zero, mul_add, Finset.mul_sum]
  congr 1
  · have h0 := hsplit 0 (Nat.zero_le n)
    rw [Nat.sub_zero] at h0
    have hc0 := neg_I_pow_eq_routhBilharz (Nat.zero_le n) c
    simp only [↓reduceIte, pow_zero, mul_one] at hc0
    rw [h0, pow_zero, one_mul, ← hc0, one_mul]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
    have hm0 : m ≠ 0 := by omega
    have hcm := neg_I_pow_eq_routhBilharz hmn c
    rw [ite_eq_right hm0] at hcm
    calc (-Complex.I) ^ n * (algebraMap ℝ ℂ (c m) * (Complex.I * μ) ^ (n - m))
        = algebraMap ℝ ℂ (c m) * ((-Complex.I) ^ n * (Complex.I * μ) ^ (n - m)) := by ring
      _ = ((-Complex.I) ^ m * (c m : ℂ)) * μ ^ (n - m) := by
            rw [hsplit m hmn, Complex.coe_algebraMap]; ring
      _ = ((routhBilharzReal n c m : ℂ) + Complex.I * (routhBilharzImag n c m : ℂ)) *
            μ ^ (n - m) := by rw [hcm]

private lemma routhBilharz_frank_phase_real (n : ℕ) {c : ℕ → ℝ} (hc1 : c 1 ≠ 0) (j : ℕ) :
    (0 : ℝ) *
        (routhBilharzReal (n + 1) c (j + 1) -
          (routhBilharzImag (n + 1) c 1)⁻¹ *
            (if j + 2 ≤ n + 1 then routhBilharzImag (n + 1) c (j + 2) else 0)) -
      (c 1)⁻¹ * routhBilharzImag (n + 1) c (j + 1) =
    routhBilharzReal n (routhReducedCoeff n c) j := by
  rw [zero_mul, zero_sub]
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · have hq : j = 2 * (j / 2) := by omega
    have hj1_mod : (j + 1) % 2 = 1 := by omega
    have hj1_div : (j + 1) / 2 = j / 2 := by omega
    simp only [routhBilharzImag, routhBilharzReal, hj1_mod, hj, one_ne_zero, ↓reduceIte, hj1_div]
    by_cases hj0 : j = 0
    · subst hj0; simp [hc1]
    · simp only [hj0, ↓reduceIte]
      have hrc : routhReducedCoeff n c j =
          (if 2 * (j / 2) + 1 ≤ n + 1 then c (2 * (j / 2) + 1) else 0) / c 1 := by
        conv_lhs => rw [hq]
        exact routhReducedCoeff_even n c (j / 2)
      rw [hrc, show j + 1 = 2 * (j / 2) + 1 by omega]
      have hiff : (j ≤ n) ↔ (2 * (j / 2) + 1 ≤ n + 1) := by omega
      by_cases hjn : j ≤ n
      · rw [ite_eq_left hjn, ite_eq_left (hiff.mp hjn), pow_succ]
        field_simp [hc1]
      · rw [ite_eq_right hjn, ite_eq_right (mt hiff.mpr hjn)]; ring
  · simp [routhBilharzImag, routhBilharzReal, hj, show (j + 1) % 2 = 0 by omega]

private lemma routhBilharz_frank_phase_imag (n : ℕ) {c : ℕ → ℝ} (hc1 : c 1 ≠ 0) (j : ℕ) :
    (c 1)⁻¹ *
        (routhBilharzReal (n + 1) c (j + 1) -
          (routhBilharzImag (n + 1) c 1)⁻¹ *
            (if j + 2 ≤ n + 1 then routhBilharzImag (n + 1) c (j + 2) else 0)) +
      (0 : ℝ) * routhBilharzImag (n + 1) c (j + 1) =
    routhBilharzImag n (routhReducedCoeff n c) j := by
  rw [zero_mul, add_zero, routhBilharzImag_one (by omega) c]
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · simp [routhBilharzReal, routhBilharzImag, hj,
      show (j + 1) % 2 = 1 by omega, show (j + 2) % 2 = 0 by omega]
  · have hq : j = 2 * (j / 2) + 1 := by omega
    simp only [routhBilharzReal, routhBilharzImag, hj, show (j + 1) % 2 = 0 by omega,
      show j + 1 ≠ 0 by omega, show (j + 1) / 2 = j / 2 + 1 by omega,
      show (j + 2) % 2 = 1 by omega, show (j + 2) / 2 = j / 2 + 1 by omega,
      one_ne_zero, ↓reduceIte]
    have hrc : routhReducedCoeff n c j =
        ((if 2 * (j / 2) + 2 ≤ n + 1 then c (2 * (j / 2) + 2) else 0) -
          (if 2 * (j / 2) + 3 ≤ n + 1 then c (2 * (j / 2) + 3) else 0) / c 1) / c 1 := by
      conv_lhs => rw [hq]
      exact routhReducedCoeff_odd n c (j / 2)
    rw [hrc, show j + 1 = 2 * (j / 2) + 2 by omega, show j + 2 = 2 * (j / 2) + 3 by omega]
    by_cases hjn : j ≤ n
    · rw [ite_eq_left hjn, ite_eq_left (by omega : 2 * (j / 2) + 2 ≤ n + 1)]
      by_cases h3le : 2 * (j / 2) + 3 ≤ n + 1
      · rw [ite_eq_left h3le, pow_succ]
        field_simp [hc1]; ring
      · simp only [ite_eq_right h3le]
        field_simp [hc1]; ring
    · rw [ite_eq_right hjn, ite_eq_right (by omega : ¬ (2 * (j / 2) + 2 ≤ n + 1)),
        ite_eq_right (by omega : ¬ (2 * (j / 2) + 3 ≤ n + 1))]
      simp

private theorem isBilharzStable_routhBilharz_iff_isRouthStable :
    ∀ {n : ℕ}, 0 < n → ∀ c : ℕ → ℝ,
      IsBilharzStable n (routhBilharzReal n c) (routhBilharzImag n c) ↔ IsRouthStable n c
  | 0, hn, _ => absurd hn (lt_irrefl 0)
  | 1, _, c => by
    rw [isBilharzStable_iff, isRouthStable_succ_iff]
    have hz : IsRouthStable 0 (routhReducedCoeff 0 c) := isRouthStable_zero _
    constructor
    · intro h
      have h1 := h 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
      rw [pow_one, bilharzMinor_one_monic le_rfl (routhBilharzReal_zero 1 c)
        (routhBilharzImag_zero 1 c), routhBilharzImag_one le_rfl c] at h1
      exact ⟨by linarith, hz⟩
    · rintro ⟨hc1, _⟩ k hk
      obtain rfl : k = 1 := by rcases Finset.mem_Icc.mp hk with ⟨_, _⟩; omega
      rw [pow_one, bilharzMinor_one_monic le_rfl (routhBilharzReal_zero 1 c)
        (routhBilharzImag_zero 1 c), routhBilharzImag_one le_rfl c]
      linarith
  | m + 2, _, c => by
    set n : ℕ := m + 1
    have hn_pos : 0 < n := Nat.succ_pos m
    rw [isBilharzStable_iff, isRouthStable_succ_iff n c,
      ← isBilharzStable_routhBilharz_iff_isRouthStable hn_pos (routhReducedCoeff n c),
      isBilharzStable_iff]
    let a := routhBilharzReal (n + 1) c
    let b := routhBilharzImag (n + 1) c
    have ha0 : a 0 = 1 := routhBilharzReal_zero (n + 1) c
    have hb0 : b 0 = 0 := routhBilharzImag_zero (n + 1) c
    have hb1_eq : b 1 = -c 1 := routhBilharzImag_one (by omega) c
    let a' : ℕ → ℝ := fun j ↦ a (j + 1) - (b 1)⁻¹ * (if j + 2 ≤ n + 1 then b (j + 2) else 0)
    let b' : ℕ → ℝ := fun j ↦ b (j + 1)
    constructor
    · intro hB
      have hc1 : 0 < c 1 := by
        have h1 := hB 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        rw [pow_one, bilharzMinor_one_monic (by omega) ha0 hb0, hb1_eq] at h1
        linarith
      have hb1_ne : b 1 ≠ 0 := by rw [hb1_eq]; linarith
      have ha_eq : (fun l : ℕ ↦ (0 : ℝ) * a' l - (c 1)⁻¹ * b' l) =
          routhBilharzReal n (routhReducedCoeff n c) :=
        _root_.funext fun l : ℕ ↦ routhBilharz_frank_phase_real n hc1.ne' l
      have hb_eq : (fun l : ℕ ↦ (c 1)⁻¹ * a' l + (0 : ℝ) * b' l) =
          routhBilharzImag n (routhReducedCoeff n c) :=
        _root_.funext fun l : ℕ ↦ routhBilharz_frank_phase_imag n hc1.ne' l
      refine ⟨hc1, fun j hj ↦ ?_⟩
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
      have hsucc := hB (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [neg_one_pow_mul_bilharzMinor_succ_monic n j ha0 hb0 hb1_ne] at hsucc
      have hneg_b1 : -b 1 = c 1 := by rw [hb1_eq, neg_neg]
      rw [hneg_b1] at hsucc
      have hfrank : 0 < (-1 : ℝ) ^ j * bilharzMinor n a' b' j :=
        (mul_pos_iff_of_pos_left hc1).mp hsucc
      have hphase := bilharzMinor_phase_mul n 0 (c 1)⁻¹ a' b' j
      rw [ha_eq, hb_eq] at hphase
      rw [hphase]
      exact mul_pos (pow_pos (by positivity) j) hfrank
    · rintro ⟨hc1, hred⟩ k hk
      have hb1_ne : b 1 ≠ 0 := by rw [hb1_eq]; linarith
      have ha_eq : (fun l : ℕ ↦ (0 : ℝ) * a' l - (c 1)⁻¹ * b' l) =
          routhBilharzReal n (routhReducedCoeff n c) :=
        _root_.funext fun l : ℕ ↦ routhBilharz_frank_phase_real n hc1.ne' l
      have hb_eq : (fun l : ℕ ↦ (c 1)⁻¹ * a' l + (0 : ℝ) * b' l) =
          routhBilharzImag n (routhReducedCoeff n c) :=
        _root_.funext fun l : ℕ ↦ routhBilharz_frank_phase_imag n hc1.ne' l
      by_cases hk1 : k = 1
      · subst hk1
        rw [pow_one, bilharzMinor_one_monic (by omega) ha0 hb0, hb1_eq]
        linarith
      · rcases Finset.mem_Icc.mp hk with ⟨_, _⟩
        let j : ℕ := k - 1
        rw [show k = j + 1 by omega, neg_one_pow_mul_bilharzMinor_succ_monic n j ha0 hb0 hb1_ne]
        have hneg_b1 : -b 1 = c 1 := by rw [hb1_eq, neg_neg]
        rw [hneg_b1]
        have hred_j := hred j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hphase := bilharzMinor_phase_mul n 0 (c 1)⁻¹ a' b' j
        rw [ha_eq, hb_eq] at hphase
        rw [hphase] at hred_j
        exact mul_pos hc1 ((mul_pos_iff_of_pos_left (pow_pos (by positivity) j)).mp hred_j)
termination_by n => n

/-- **Arbitrary-degree Real Routh–Hurwitz Theorem (`monicRealPoly` form)**:
every complex root `z : ℂ` of `monicRealPoly n c` lies in the open left half-plane `z.re < 0`
if and only if `IsRouthStable n c` (`0 < routhEntry n c i 0` for all `0 ≤ i ≤ n`). -/
theorem forall_re_neg_of_monicRealPoly_iff_isRouthStable (n : ℕ) (c : ℕ → ℝ) :
    (∀ z : ℂ, aeval z (monicRealPoly n c) = 0 → z.re < 0) ↔ IsRouthStable n c := by
  cases n with
  | zero => simp [isRouthStable_zero]
  | succ m =>
    set n := m + 1
    have hn_pos : 0 < n := Nat.succ_pos m
    have hnegI_ne : (-Complex.I) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr Complex.I_ne_zero)
    have hroots :
        (∀ z : ℂ, aeval z (monicRealPoly n c) = 0 → z.re < 0) ↔
          (∀ μ : ℂ,
            (complexPoly n (routhBilharzReal n c) (routhBilharzImag n c)).eval μ = 0 →
              (Complex.I * μ).re < 0) := by
      constructor
      · intro hz μ hμ
        rw [← neg_I_pow_mul_aeval_I_mul_monicRealPoly, mul_eq_zero] at hμ
        exact hz (Complex.I * μ) (hμ.resolve_left hnegI_ne)
      · intro hμ z hz
        have heq : Complex.I * (-Complex.I * z) = z := by
          rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
        have heval : (complexPoly n (routhBilharzReal n c) (routhBilharzImag n c)).eval
            (-Complex.I * z) = 0 := by
          rw [← neg_I_pow_mul_aeval_I_mul_monicRealPoly, heq, hz, mul_zero]
        simpa [heq] using hμ (-Complex.I * z) heval
    have hlead : (routhBilharzReal n c 0 : ℂ) + Complex.I * (routhBilharzImag n c 0 : ℂ) ≠ 0 := by
      rw [routhBilharzReal_zero, routhBilharzImag_zero]; simp
    rw [hroots, forall_re_I_mul_neg_of_complexPoly_iff_isBilharzStable hn_pos hlead,
      isBilharzStable_routhBilharz_iff_isRouthStable hn_pos c]

/-- **Arbitrary-degree Real Routh–Hurwitz Theorem (`Monic` polynomial form)**:
a monic real polynomial `p : ℝ[X]` has all complex roots in `{z : ℂ | z.re < 0}` if and only if
every first-column Routh entry `routhEntry p.natDegree (fun m ↦ p.coeff (p.natDegree - m)) i 0`
for `0 ≤ i ≤ p.natDegree` is strictly positive. -/
theorem forall_re_neg_of_monic_iff_routhEntry_pos {p : ℝ[X]} (hp : p.Monic) :
    (∀ z : ℂ, aeval z p = 0 → z.re < 0) ↔
      ∀ i ≤ p.natDegree,
        0 < routhEntry p.natDegree (fun m ↦ p.coeff (p.natDegree - m)) i 0 := by
  conv_lhs => rw [← monicRealPoly_descCoeff hp]
  rw [forall_re_neg_of_monicRealPoly_iff_isRouthStable, isRouthStable_iff]

end RouthReductionAndGeneralTheorem

/-! ### 3. Low-Degree (`n = 4, 5`) and Two-Timescale Asymptotic Quintic Criteria -/

section LowDegreeAndAsymptoticQuintic

private lemma isRouthStable_one_iff (c : ℕ → ℝ) : IsRouthStable 1 c ↔ 0 < c 1 := by
  rw [isRouthStable_succ_iff]
  exact and_iff_left (isRouthStable_zero _)

private lemma isRouthStable_two_iff (c : ℕ → ℝ) : IsRouthStable 2 c ↔ 0 < c 1 ∧ 0 < c 2 := by
  rw [isRouthStable_succ_iff, isRouthStable_one_iff]
  simp only [routhReducedCoeff_odd 1 c 0, show 2 * 0 + 2 ≤ 1 + 1 by decide,
    show ¬ (2 * 0 + 3 ≤ 1 + 1) by decide, ↓reduceIte, zero_div, sub_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (div_pos_iff_of_pos_right h1).mp h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, div_pos h2 h1⟩⟩

private lemma isRouthStable_three_iff (c : ℕ → ℝ) :
    IsRouthStable 3 c ↔ 0 < c 1 ∧ 0 < c 3 ∧ 0 < c 1 * c 2 - c 3 := by
  rw [isRouthStable_succ_iff, isRouthStable_two_iff]
  have he1 : routhReducedCoeff 2 c 1 = (c 2 - c 3 / c 1) / c 1 := by
    simpa using routhReducedCoeff_odd 2 c 0
  have he2 : routhReducedCoeff 2 c 2 = c 3 / c 1 := by
    simpa using routhReducedCoeff_even 2 c 1
  rw [he1, he2]
  constructor
  · rintro ⟨hc1, h1, h2⟩
    have hc3 : 0 < c 3 := (div_pos_iff_of_pos_right hc1).mp h2
    have hnum : 0 < c 2 - c 3 / c 1 := (div_pos_iff_of_pos_right hc1).mp h1
    have hq1 : 0 < c 1 * c 2 - c 3 := by
      have hm := mul_pos hc1 hnum
      have heq : c 1 * (c 2 - c 3 / c 1) = c 1 * c 2 - c 3 := by field_simp [hc1.ne']
      rwa [heq] at hm
    exact ⟨hc1, hc3, hq1⟩
  · rintro ⟨hc1, hc3, hq1⟩
    have hnum : 0 < c 2 - c 3 / c 1 := by
      have hd := div_pos hq1 hc1
      have heq : (c 1 * c 2 - c 3) / c 1 = c 2 - c 3 / c 1 := by field_simp [hc1.ne']
      rwa [heq] at hd
    exact ⟨hc1, div_pos hnum hc1, div_pos hc3 hc1⟩

/-- Explicit Routh-array stability characterization in degree `n = 4`. -/
theorem isRouthStable_four_iff (c : ℕ → ℝ) :
    IsRouthStable 4 c ↔
      0 < c 1 ∧ 0 < c 4 ∧ 0 < c 1 * c 2 - c 3 ∧
        0 < c 3 * (c 1 * c 2 - c 3) - c 1 ^ 2 * c 4 := by
  rw [isRouthStable_succ_iff, isRouthStable_three_iff]
  have he1 : routhReducedCoeff 3 c 1 = (c 2 - c 3 / c 1) / c 1 := by
    simpa using routhReducedCoeff_odd 3 c 0
  have he2 : routhReducedCoeff 3 c 2 = c 3 / c 1 := by
    simpa using routhReducedCoeff_even 3 c 1
  have he3 : routhReducedCoeff 3 c 3 = (c 4 - 0 / c 1) / c 1 := by
    simpa using routhReducedCoeff_odd 3 c 1
  rw [he1, he2, he3, zero_div, sub_zero]
  constructor
  · rintro ⟨hc1, h1, h3, hdet⟩
    have hc4 : 0 < c 4 := (div_pos_iff_of_pos_right hc1).mp h3
    have hnum : 0 < c 2 - c 3 / c 1 := (div_pos_iff_of_pos_right hc1).mp h1
    have hq1 : 0 < c 1 * c 2 - c 3 := by
      have hm := mul_pos hc1 hnum
      have heq : c 1 * (c 2 - c 3 / c 1) = c 1 * c 2 - c 3 := by field_simp [hc1.ne']
      rwa [heq] at hm
    have hq2 : 0 < c 3 * (c 1 * c 2 - c 3) - c 1 ^ 2 * c 4 := by
      have hm := mul_pos (pow_pos hc1 3) hdet
      have heq : c 1 ^ 3 * (((c 2 - c 3 / c 1) / c 1) * (c 3 / c 1) - c 4 / c 1) =
          c 3 * (c 1 * c 2 - c 3) - c 1 ^ 2 * c 4 := by field_simp [hc1.ne']
      rwa [heq] at hm
    exact ⟨hc1, hc4, hq1, hq2⟩
  · rintro ⟨hc1, hc4, hq1, hq2⟩
    have hnum : 0 < c 2 - c 3 / c 1 := by
      have hd := div_pos hq1 hc1
      have heq : (c 1 * c 2 - c 3) / c 1 = c 2 - c 3 / c 1 := by field_simp [hc1.ne']
      rwa [heq] at hd
    have hdet : 0 < ((c 2 - c 3 / c 1) / c 1) * (c 3 / c 1) - c 4 / c 1 := by
      have hd := div_pos hq2 (pow_pos hc1 3)
      have heq : (c 3 * (c 1 * c 2 - c 3) - c 1 ^ 2 * c 4) / c 1 ^ 3 =
          ((c 2 - c 3 / c 1) / c 1) * (c 3 / c 1) - c 4 / c 1 := by field_simp [hc1.ne']
      rwa [heq] at hd
    exact ⟨hc1, div_pos hnum hc1, div_pos hc4 hc1, hdet⟩

/-- **Quartic Routh–Hurwitz criterion** derived directly from the general Routh array. -/
theorem forall_re_neg_of_quartic_routh_iff (c₁ c₂ c₃ c₄ : ℝ) :
    (∀ z : ℂ, z ^ 4 + (c₁ : ℂ) * z ^ 3 + (c₂ : ℂ) * z ^ 2 + (c₃ : ℂ) * z + (c₄ : ℂ) = 0 →
      z.re < 0) ↔
      0 < c₁ ∧ 0 < c₄ ∧ 0 < c₁ * c₂ - c₃ ∧
        0 < c₃ * (c₁ * c₂ - c₃) - c₁ ^ 2 * c₄ := by
  let c : ℕ → ℝ := fun | 1 => c₁ | 2 => c₂ | 3 => c₃ | 4 => c₄ | _ => 0
  have haeval : ∀ z : ℂ, aeval z (monicRealPoly 4 c) =
      z ^ 4 + (c₁ : ℂ) * z ^ 3 + (c₂ : ℂ) * z ^ 2 + (c₃ : ℂ) * z + (c₄ : ℂ) := fun z ↦ by
    rw [aeval_monicRealPoly, show (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} by decide]
    simp [c]; ring
  simp_rw [← haeval]
  rw [forall_re_neg_of_monicRealPoly_iff_isRouthStable, isRouthStable_four_iff]
  rfl

/-- **Quintic fourth-minor polynomial factorization**: with `q₁ = c₁ * c₂ - c₃`,
`q₃ = c₁ * c₄ - c₅`, and `q₂ = c₃ * q₁ - c₁ * q₃`, the quantity `q₂ * q₃ - c₅ * q₁ ^ 2` factors
explicitly with an overall factor of `c₁`. -/
theorem quinticRouthQ4_eq (c₁ c₂ c₃ c₄ c₅ : ℝ) :
    let q₁ := c₁ * c₂ - c₃
    let q₃ := c₁ * c₄ - c₅
    let q₂ := c₃ * q₁ - c₁ * q₃
    q₂ * q₃ - c₅ * q₁ ^ 2 =
      c₁ * (c₁ * c₂ * c₃ * c₄ + c₂ * c₃ * c₅ + 2 * c₁ * c₄ * c₅ -
        c₃ ^ 2 * c₄ - c₁ ^ 2 * c₄ ^ 2 - c₁ * c₂ ^ 2 * c₅ - c₅ ^ 2) := by
  dsimp only; ring

/-- Explicit Routh-array stability characterization in degree `n = 5`. -/
theorem isRouthStable_five_iff (c : ℕ → ℝ) :
    IsRouthStable 5 c ↔
      0 < c 1 ∧
        0 < c 1 * c 2 - c 3 ∧
        0 < c 3 * (c 1 * c 2 - c 3) - c 1 * (c 1 * c 4 - c 5) ∧
        0 < (c 3 * (c 1 * c 2 - c 3) - c 1 * (c 1 * c 4 - c 5)) * (c 1 * c 4 - c 5) -
          c 5 * (c 1 * c 2 - c 3) ^ 2 ∧
        0 < c 5 := by
  rw [isRouthStable_succ_iff, isRouthStable_four_iff]
  have he1 : routhReducedCoeff 4 c 1 = (c 2 - c 3 / c 1) / c 1 := by
    simpa using routhReducedCoeff_odd 4 c 0
  have he2 : routhReducedCoeff 4 c 2 = c 3 / c 1 := by
    simpa using routhReducedCoeff_even 4 c 1
  have he3 : routhReducedCoeff 4 c 3 = (c 4 - c 5 / c 1) / c 1 := by
    simpa using routhReducedCoeff_odd 4 c 1
  have he4 : routhReducedCoeff 4 c 4 = c 5 / c 1 := by
    simpa using routhReducedCoeff_even 4 c 2
  rw [he1, he2, he3, he4]
  set q₁ := c 1 * c 2 - c 3
  set q₃ := c 1 * c 4 - c 5
  set q₂ := c 3 * q₁ - c 1 * q₃
  set q₄ := q₂ * q₃ - c 5 * q₁ ^ 2
  constructor
  · rintro ⟨hc1, hd1, hd4, hd_q2, hd_q4⟩
    have hc5 : 0 < c 5 := (div_pos_iff_of_pos_right hc1).mp hd4
    have hq1 : 0 < q₁ := by
      have hm := mul_pos (sq_pos_of_pos hc1) hd1
      have heq : c 1 ^ 2 * ((c 2 - c 3 / c 1) / c 1) = q₁ := by
        dsimp [q₁]; field_simp [hc1.ne']
      rwa [heq] at hm
    have hq2 : 0 < q₂ := by
      have hm := mul_pos (pow_pos hc1 3) hd_q2
      have heq :
          c 1 ^ 3 * (((c 2 - c 3 / c 1) / c 1) * (c 3 / c 1) - (c 4 - c 5 / c 1) / c 1) = q₂ := by
        dsimp [q₂, q₁, q₃]; field_simp [hc1.ne']
      rwa [heq] at hm
    have hq4 : 0 < q₄ := by
      have hm := mul_pos (pow_pos hc1 5) hd_q4
      have heq :
          c 1 ^ 5 * (((c 4 - c 5 / c 1) / c 1) *
            (((c 2 - c 3 / c 1) / c 1) * (c 3 / c 1) - (c 4 - c 5 / c 1) / c 1) -
            ((c 2 - c 3 / c 1) / c 1) ^ 2 * (c 5 / c 1)) = q₄ := by
        dsimp [q₄, q₂, q₁, q₃]; field_simp [hc1.ne']
      rwa [heq] at hm
    exact ⟨hc1, hq1, hq2, hq4, hc5⟩
  · rintro ⟨hc1, hq1, hq2, hq4, hc5⟩
    have hd1 : 0 < (c 2 - c 3 / c 1) / c 1 := by
      have hd := div_pos hq1 (sq_pos_of_pos hc1)
      have heq : q₁ / c 1 ^ 2 = (c 2 - c 3 / c 1) / c 1 := by
        dsimp [q₁]; field_simp [hc1.ne']
      rwa [heq] at hd
    have hd_q2 : 0 < ((c 2 - c 3 / c 1) / c 1) * (c 3 / c 1) - (c 4 - c 5 / c 1) / c 1 := by
      have hd := div_pos hq2 (pow_pos hc1 3)
      have heq : q₂ / c 1 ^ 3 =
          ((c 2 - c 3 / c 1) / c 1) * (c 3 / c 1) - (c 4 - c 5 / c 1) / c 1 := by
        dsimp [q₂, q₁, q₃]; field_simp [hc1.ne']
      rwa [heq] at hd
    have hd_q4 : 0 < ((c 4 - c 5 / c 1) / c 1) *
        (((c 2 - c 3 / c 1) / c 1) * (c 3 / c 1) - (c 4 - c 5 / c 1) / c 1) -
        ((c 2 - c 3 / c 1) / c 1) ^ 2 * (c 5 / c 1) := by
      have hd := div_pos hq4 (pow_pos hc1 5)
      have heq : q₄ / c 1 ^ 5 =
          ((c 4 - c 5 / c 1) / c 1) *
            (((c 2 - c 3 / c 1) / c 1) * (c 3 / c 1) - (c 4 - c 5 / c 1) / c 1) -
            ((c 2 - c 3 / c 1) / c 1) ^ 2 * (c 5 / c 1) := by
        dsimp [q₄, q₂, q₁, q₃]; field_simp [hc1.ne']
      rwa [heq] at hd
    exact ⟨hc1, hd1, div_pos hc5 hc1, hd_q2, hd_q4⟩

/-- **Quintic Routh–Hurwitz criterion**: every complex root `z : ℂ` of
`z ^ 5 + c₁ z ^ 4 + c₂ z ^ 3 + c₃ z ^ 2 + c₄ z + c₅ = 0` has strictly negative real part if and
only if all five Routh pivot numerators `c₁`, `c₁ c₂ - c₃`,
`c₃ (c₁ c₂ - c₃) - c₁ (c₁ c₄ - c₅)`,
`(c₃ (c₁ c₂ - c₃) - c₁ (c₁ c₄ - c₅)) (c₁ c₄ - c₅) - c₅ (c₁ c₂ - c₃) ^ 2`, and `c₅` are positive. -/
theorem forall_re_neg_of_quintic_routh_iff (c₁ c₂ c₃ c₄ c₅ : ℝ) :
    (∀ z : ℂ,
      z ^ 5 + (c₁ : ℂ) * z ^ 4 + (c₂ : ℂ) * z ^ 3 + (c₃ : ℂ) * z ^ 2 +
        (c₄ : ℂ) * z + (c₅ : ℂ) = 0 → z.re < 0) ↔
      0 < c₁ ∧
        0 < c₁ * c₂ - c₃ ∧
        0 < c₃ * (c₁ * c₂ - c₃) - c₁ * (c₁ * c₄ - c₅) ∧
        0 < (c₃ * (c₁ * c₂ - c₃) - c₁ * (c₁ * c₄ - c₅)) * (c₁ * c₄ - c₅) -
          c₅ * (c₁ * c₂ - c₃) ^ 2 ∧
        0 < c₅ := by
  let c : ℕ → ℝ := fun | 1 => c₁ | 2 => c₂ | 3 => c₃ | 4 => c₄ | 5 => c₅ | _ => 0
  have haeval : ∀ z : ℂ, aeval z (monicRealPoly 5 c) =
      z ^ 5 + (c₁ : ℂ) * z ^ 4 + (c₂ : ℂ) * z ^ 3 + (c₃ : ℂ) * z ^ 2 +
        (c₄ : ℂ) * z + (c₅ : ℂ) := fun z ↦ by
    rw [aeval_monicRealPoly, show (Finset.Icc 1 5 : Finset ℕ) = {1, 2, 3, 4, 5} by decide]
    simp [c]; ring
  simp_rw [← haeval]
  rw [forall_re_neg_of_monicRealPoly_iff_isRouthStable, isRouthStable_five_iff]
  rfl

private theorem isRouthStable_five_nonvacuity_and_hopf_sharpness :
    let cPos : ℕ → ℝ := fun | 1 => 3 | 2 => 6 | 3 => 7 | 4 => 5 | 5 => 2 | _ => 0
    let cHopf : ℕ → ℝ := fun | 1 => 2 | 2 => 3 | 3 => 3 | 4 => 2 | 5 => 1 | _ => 0
    IsRouthStable 5 cPos ∧
      (∀ z : ℂ, aeval z (monicRealPoly 5 cPos) = 0 → z.re < 0) ∧
      ¬ IsRouthStable 5 cHopf ∧
      aeval Complex.I (monicRealPoly 5 cHopf) = 0 := by
  intro cPos cHopf
  have hPos : IsRouthStable 5 cPos := by
    rw [isRouthStable_five_iff]
    norm_num [cPos]
  have hPosRoots : ∀ z : ℂ, aeval z (monicRealPoly 5 cPos) = 0 → z.re < 0 :=
    (forall_re_neg_of_monicRealPoly_iff_isRouthStable 5 cPos).mpr hPos
  have hHopf : ¬ IsRouthStable 5 cHopf := by
    rw [isRouthStable_five_iff]
    norm_num [cHopf]
  have hHopfRoot : aeval Complex.I (monicRealPoly 5 cHopf) = 0 := by
    rw [aeval_monicRealPoly, show (Finset.Icc 1 5 : Finset ℕ) = {1, 2, 3, 4, 5} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Complex.coe_algebraMap,
      cHopf]
    norm_num
    ring
  exact ⟨hPos, hPosRoots, hHopf, hHopfRoot⟩

end LowDegreeAndAsymptoticQuintic

end PaperLib.Polynomial

/-! ### 4. Matrix Routh Criterion and Autonomous ODE Local Asymptotic Stability -/

namespace PaperLib.Matrix

section MatrixRouthCriterion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Descending characteristic polynomial coefficient `(-1) ^ m * M.principalMinorSum m` of a
real square matrix `M`. -/
@[expose]
def charpolyDescCoeff (M : Matrix ι ι ℝ) (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * M.principalMinorSum m

/-- Defining formula for `PaperLib.Matrix.charpolyDescCoeff`. -/
theorem charpolyDescCoeff_def (M : Matrix ι ι ℝ) (m : ℕ) :
    charpolyDescCoeff M m = (-1 : ℝ) ^ m * M.principalMinorSum m := rfl

@[simp, grind =]
theorem charpolyDescCoeff_zero (M : Matrix ι ι ℝ) : charpolyDescCoeff M 0 = 1 := by
  simp [charpolyDescCoeff_def]

@[simp, grind =]
theorem charpolyDescCoeff_one (M : Matrix ι ι ℝ) : charpolyDescCoeff M 1 = -M.trace := by
  simp [charpolyDescCoeff_def]

@[simp, grind =]
theorem charpolyDescCoeff_card (M : Matrix ι ι ℝ) :
    charpolyDescCoeff M (Fintype.card ι) = (-1 : ℝ) ^ Fintype.card ι * M.det := by
  simp [charpolyDescCoeff_def]

/-- **Characteristic polynomial as `PaperLib.Polynomial.monicRealPoly`**: for every finite real
square matrix `M : Matrix ι ι ℝ`,
`M.charpoly = PaperLib.Polynomial.monicRealPoly (Fintype.card ι) (charpolyDescCoeff M)`. -/
theorem charpoly_eq_monicRealPoly_charpolyDescCoeff (M : Matrix ι ι ℝ) :
    M.charpoly = PaperLib.Polynomial.monicRealPoly (Fintype.card ι) (charpolyDescCoeff M) := by
  have hdeg : M.charpoly.natDegree = Fintype.card ι := M.charpoly_natDegree_eq_dim
  conv_lhs => rw [← PaperLib.Polynomial.monicRealPoly_descCoeff M.charpoly_monic]
  ext k
  simp only [PaperLib.Polynomial.coeff_monicRealPoly, hdeg]
  split_ifs with heq hlt
  · rfl
  · have hm : Fintype.card ι - k ≤ Fintype.card ι := by omega
    have hcoeff := M.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum hm
    exact hcoeff.trans (charpolyDescCoeff_def M (Fintype.card ι - k)).symm
  · rfl

/-- **Matrix Routh–Hurwitz criterion**: a real square matrix `M : Matrix ι ι ℝ` is Hurwitz stable
if and only if `(Fintype.card ι, charpolyDescCoeff M)` is Routh stable. -/
theorem isHurwitzStable_iff_isRouthStable (M : Matrix ι ι ℝ) :
    M.IsHurwitzStable ↔
      PaperLib.Polynomial.IsRouthStable (Fintype.card ι) (charpolyDescCoeff M) := by
  rw [_root_.Matrix.isHurwitzStable_iff, charpoly_eq_monicRealPoly_charpolyDescCoeff,
    PaperLib.Polynomial.forall_re_neg_of_monicRealPoly_iff_isRouthStable]

end MatrixRouthCriterion

end PaperLib.Matrix

namespace PaperLib.ODE

open _root_.ODE

section IndirectAndLinearStability

/-- **Poincaré–Lyapunov exponential stability on `Set.univ` (`ODE.IsExpStableOn`)**: if `f : E → E`
on a finite-dimensional real normed space satisfies `f x₀ = 0`, `HasFDerivAt f A x₀`, and
`A.IsHurwitzStable`, then `x₀` is exponentially stable on `Set.univ`. -/
theorem isExpStableOn_of_hasFDerivAt_isHurwitzStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀) (hA : A.IsHurwitzStable) :
    IsExpStableOn f univ x₀ := by
  obtain ⟨δ, hδ, K, hK, α, hα, hdec⟩ :=
    exists_localExpDecay_of_hasFDerivAt_isHurwitzStable hf0 hfderiv hA
  refine isExpStableOn_iff.mpr ⟨δ, hδ, K, by linarith, α, hα, fun y₀ _ hdist x hx t ht ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  rw [dist_eq_norm] at hdist
  have hx0 : ‖x 0 - x₀‖ < δ := by rwa [hx.apply_zero]
  have hb := hdec x hx.continuousOn (fun s hs ↦ hx.hasDerivWithinAt hs) hx0 t ht
  rw [hx.apply_zero] at hb
  linarith

/-- **Poincaré–Lyapunov asymptotic stability on `Set.univ` (`ODE.IsAsympStableOn`)** for a
Hurwitz-stable equilibrium on a finite-dimensional real normed space. -/
theorem isAsympStableOn_of_hasFDerivAt_isHurwitzStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀) (hA : A.IsHurwitzStable) :
    IsAsympStableOn f univ x₀ :=
  (isExpStableOn_of_hasFDerivAt_isHurwitzStable hf0 hfderiv hA).isAsympStableOn

/-- **Poincaré–Lyapunov global-trajectory Lyapunov stability on `Set.univ`
(`ODE.IsLyapunovStableOn`)** for a Hurwitz-stable equilibrium. -/
theorem isLyapunovStableOn_of_hasFDerivAt_isHurwitzStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀) (hA : A.IsHurwitzStable) :
    IsLyapunovStableOn f univ x₀ :=
  (isAsympStableOn_of_hasFDerivAt_isHurwitzStable hf0 hfderiv hA).1

/-- **Routh-array nonlinear indirect Lyapunov theorem on `ι → ℝ`**: if `f x₀ = 0`, `f` has
Jacobian matrix `J : Matrix ι ι ℝ` at `x₀`, and
`(Fintype.card ι, PaperLib.Matrix.charpolyDescCoeff J)` is Routh stable, then `x₀` is locally
asymptotically stable for `f`. -/
theorem isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isRouthStable
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {J : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0)
    (hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hrouth : PaperLib.Polynomial.IsRouthStable (Fintype.card ι)
      (PaperLib.Matrix.charpolyDescCoeff J)) :
    IsLocallyAsymptoticallyStable f x₀ :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable hf0 hfderiv
    ((PaperLib.Matrix.isHurwitzStable_iff_isRouthStable J).mpr hrouth)

private lemma mulVec_realPart_eq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (u : ι → ℂ) :
    (M *ᵥ fun j ↦ (u j).re) = fun i ↦ (((M.map (algebraMap ℝ ℂ)) *ᵥ u) i).re := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma exp_mul_sample_eq_real {z : ℂ} (k : ℕ) :
    let t : ℝ := if z.im = 0 then (k : ℝ) else 2 * Real.pi * (k : ℝ) / |z.im|
    0 ≤ t ∧ Complex.exp (z * (t : ℂ)) = (Real.exp (z.re * t) : ℂ) := by
  intro t
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]; split_ifs <;> positivity
  refine ⟨ht_nonneg, ?_⟩
  have hdecomp : z * (t : ℂ) = ((z.re * t : ℝ) : ℂ) + ((z.im * t : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hdecomp, Complex.exp_add, Complex.ofReal_exp]
  suffices hphase : Complex.exp (((z.im * t : ℝ) : ℂ) * Complex.I) = 1 by rw [hphase, mul_one]
  dsimp [t]
  split_ifs with him
  · simp [him]
  · rcases lt_or_gt_of_ne him with hneg | hpos
    · have hval : z.im * (2 * Real.pi * (k : ℝ) / |z.im|) = -(2 * Real.pi * (k : ℝ)) := by
        rw [abs_of_neg hneg]; field_simp [hneg.ne]
      rw [hval]
      have harg : ((-(2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) * Complex.I =
          -((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by push_cast; ring
      rw [harg, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]
    · have hval : z.im * (2 * Real.pi * (k : ℝ) / |z.im|) = 2 * Real.pi * (k : ℝ) := by
        rw [abs_of_pos hpos]; field_simp [hpos.ne']
      rw [hval]
      have harg : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I]

/-- **Exact linear autonomous ODE stability theorem**: for any finite index type `ι` and real
matrix `M : Matrix ι ι ℝ`, the origin `0 : ι → ℝ` is locally asymptotically stable for the linear
system `x' = M *ᵥ x` if and only if `M` is Hurwitz stable. -/
theorem isLocallyAsymptoticallyStable_mulVec_iff_isHurwitzStable
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    IsLocallyAsymptoticallyStable (fun x ↦ M *ᵥ x) 0 ↔ M.IsHurwitzStable := by
  constructor
  · intro hlas
    rw [_root_.Matrix.isHurwitzStable_iff_forall_eigenvector]
    by_contra hnot; push Not at hnot
    obtain ⟨z, v, hv_ne, hmv, hz_nonneg⟩ := hnot
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, v i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    let w : ι → ℂ := (starRingEnd ℂ (v i₀)) • v
    have hw_mv : (M.map (algebraMap ℝ ℂ)) *ᵥ w = z • w := by
      dsimp only [w]; rw [Matrix.mulVec_smul, hmv, smul_comm]
    have hwi₀_pos : 0 < (w i₀).re := by
      have heq : w i₀ = (Complex.normSq (v i₀) : ℂ) := by
        dsimp only [w, Pi.smul_apply, smul_eq_mul]; rw [mul_comm, Complex.mul_conj]
      rw [heq, Complex.ofReal_re]; exact Complex.normSq_pos.mpr hi₀
    obtain ⟨δ, hδ, hattr⟩ := (isLocallyAsymptoticallyStable_iff.mp hlas).2
    let wRe : ι → ℝ := fun i ↦ (w i).re
    let r : ℝ := δ / (2 * (‖wRe‖ + 1))
    have hr_pos : 0 < r := div_pos hδ (by positivity)
    let x : ℝ → ι → ℝ := fun t i ↦ r * (Complex.exp (z * (t : ℂ)) * w i).re
    have hx0_lt : ‖x 0 - 0‖ < δ := by
      have hx0_eq : x 0 = r • wRe := by ext i; simp [x, wRe]
      rw [sub_zero, hx0_eq, norm_smul, Real.norm_of_nonneg hr_pos.le]
      have h1 : r * ‖wRe‖ ≤ r * (‖wRe‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hr_pos.le
      have h2 : r * (‖wRe‖ + 1) = δ / 2 := by
        dsimp [r]; field_simp [show (‖wRe‖ + 1 : ℝ) ≠ 0 by positivity]
      linarith
    have hx_deriv : ∀ t : ℝ, HasDerivAt x (M *ᵥ x t) t := fun t ↦ by
      rw [hasDerivAt_pi]
      intro i
      have hzt : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z t := by
        simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul z
      have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)) * w i)
          (Complex.exp (z * (t : ℂ)) * z * w i) t := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using (hzt.cexp).mul_const (w i)
      have hre_raw : HasDerivAt (fun s : ℝ ↦ (Complex.exp (z * (s : ℂ)) * w i).re)
          (Complex.exp (z * (t : ℂ)) * (z * w i)).re t := by
        simpa [mul_assoc] using (hasDerivAt_const t Complex.reCLM).clm_apply hexp
      have hre : HasDerivAt (fun s : ℝ ↦ r * (Complex.exp (z * (s : ℂ)) * w i).re)
          (r * (Complex.exp (z * (t : ℂ)) * (z * w i)).re) t := hre_raw.const_mul r
      refine hre.congr_deriv ?_
      have hmw_i : ((M.map (algebraMap ℝ ℂ)) *ᵥ (fun j ↦ Complex.exp (z * (t : ℂ)) * w j)) i =
          Complex.exp (z * (t : ℂ)) * (z * w i) := by
        have hsmul : (fun j ↦ Complex.exp (z * (t : ℂ)) * w j) =
            Complex.exp (z * (t : ℂ)) • w := rfl
        rw [hsmul, Matrix.mulVec_smul, hw_mv]; simp
      have hmul : (M *ᵥ x t) i =
          r * (((M.map (algebraMap ℝ ℂ)) *ᵥ (fun j ↦ Complex.exp (z * (t : ℂ)) * w j)) i).re := by
        have hxt : x t = r • fun j ↦ (Complex.exp (z * (t : ℂ)) * w j).re := rfl
        rw [hxt, Matrix.mulVec_smul, mulVec_realPart_eq]; rfl
      rw [hmul, hmw_i]
    have hx_sol : IsGlobalForwardODESol (fun y ↦ M *ᵥ y) univ (x 0) x :=
      ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ (hx_deriv t).hasDerivWithinAt⟩
    have htend : Tendsto (fun t ↦ x t i₀) atTop (𝓝 0) :=
      tendsto_pi_nhds.mp (hattr x hx_sol hx0_lt) i₀
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (htend.eventually (Iio_mem_nhds (mul_pos hr_pos hwi₀_pos)))
    let k : ℕ := Nat.ceil (max 1 (N * (|z.im| + 1))) + 1
    let tk : ℝ := if z.im = 0 then (k : ℝ) else 2 * Real.pi * (k : ℝ) / |z.im|
    have hsample := exp_mul_sample_eq_real (z := z) k
    have htk0 : 0 ≤ tk := hsample.1
    have hexp_tk : Complex.exp (z * (tk : ℂ)) = (Real.exp (z.re * tk) : ℂ) := hsample.2
    have htk_ge : N ≤ tk := by
      have hk_ge : max 1 (N * (|z.im| + 1)) ≤ (k : ℝ) := by
        have hceil := Nat.le_ceil (max 1 (N * (|z.im| + 1)))
        push_cast [k]; linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith [le_max_left 1 (N * (|z.im| + 1))]
      have hN_bound : N * (|z.im| + 1) ≤ (k : ℝ) :=
        (le_max_right 1 (N * (|z.im| + 1))).trans hk_ge
      dsimp [tk]
      split_ifs with him
      · simpa [him] using hN_bound
      · have habs : 0 < |z.im| := abs_pos.mpr him
        have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
        rw [le_div_iff₀ habs]
        have h1 : N * |z.im| ≤ (k : ℝ) := by
          rcases le_or_gt 0 N with hN0 | hNneg
          · nlinarith
          · linarith [mul_neg_of_neg_of_pos hNneg habs]
        nlinarith
    have hupper : x tk i₀ < r * (w i₀).re := hN tk htk_ge
    have hval : x tk i₀ = r * Real.exp (z.re * tk) * (w i₀).re := by
      dsimp [x]; rw [hexp_tk]; simp only [Complex.re_ofReal_mul]; ring
    have hexp_ge : 1 ≤ Real.exp (z.re * tk) := Real.one_le_exp (mul_nonneg hz_nonneg htk0)
    linarith [show r * (w i₀).re ≤ x tk i₀ by rw [hval]; nlinarith [mul_pos hr_pos hwi₀_pos]]
  · intro hM
    let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap M.mulVecLin
    exact isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
      (Matrix.mulVec_zero M) L.hasFDerivAt hM

/-- **Routh-array linear autonomous ODE stability criterion**: the origin `0 : ι → ℝ` is locally
asymptotically stable for `x' = M *ᵥ x` if and only if
`(Fintype.card ι, PaperLib.Matrix.charpolyDescCoeff M)` is Routh stable. -/
theorem isLocallyAsymptoticallyStable_mulVec_iff_isRouthStable
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    IsLocallyAsymptoticallyStable (fun x ↦ M *ᵥ x) 0 ↔
      PaperLib.Polynomial.IsRouthStable (Fintype.card ι)
        (PaperLib.Matrix.charpolyDescCoeff M) :=
  (isLocallyAsymptoticallyStable_mulVec_iff_isHurwitzStable M).trans
    (PaperLib.Matrix.isHurwitzStable_iff_isRouthStable M)

end IndirectAndLinearStability

end PaperLib.ODE

module

public import PaperLib.Analysis.OrthogonalPolynomials.SturmLiouvilleDarboux
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Harmonic.Defs

import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Polynomial

/-!
# Algebraic Divided Differences and Nikishin--Sorokin Expansions for Orthogonal Polynomials

Develops the algebraic divided-difference polynomial `(P(X) - P(τ)) / (X - τ)` over arbitrary
commutative rings, the associated Stieltjes-numerator orthogonal polynomials
`associatedOrthoPoly ν P` for finite-moment measures `ν` on `ℝ`, the Nikishin--Sorokin orthogonal
expansion of divided differences, and the explicit Legendre specialization at `τ = -1`:

1. **Algebraic polynomial divided difference (`Polynomial.dividedDiffPoly`)**: defined over any
   `[CommRing R]` via the Horner/geometric expansion
   `∑ n ≤ deg P, P.coeff n * ∑ a < n, τ ^ (n - 1 - a) * X ^ a`, with linearity, `C`/`X`/`X ^ k`
   and `X * P` rules, the fundamental factorization
   `(X - C τ) * dividedDiffPoly P τ = P - C (P.eval τ)`, field division form
   `(P(t) - P(τ)) / (t - τ)` for `t ≠ τ`, exact sub-leading coefficient `P.coeff P.natDegree`,
   and strict degree drop `(dividedDiffPoly P τ).degree < P.degree` for `1 ≤ P.degree`.
2. **Associated orthogonal polynomials and Nikishin--Sorokin expansion
   (`Polynomial.associatedOrthoPoly`)**: for a Borel measure `ν` on `ℝ` with
   `MeasureTheory.HasFiniteMoments ν`, replaces `τ ^ m` by the `m`-th moment `∫ τ, τ ^ m ∂ν`,
   proving `(associatedOrthoPoly ν P).eval t = ∫ τ, (dividedDiffPoly P τ).eval t ∂ν` (and the
   division form when `ν {t} = 0`), exact degree `j - 1` when `P.natDegree = j ≥ 1` and
   `ν Set.univ ≠ 0`, and the Nikishin--Sorokin expansion
   `dividedDiffPoly (p i) τ = ∑ j < i, ((p j τ * q i τ - p i τ * q j τ) / h j) * p j`.
3. **Legendre specialization (`Polynomial.legendreSecondKindPoly`)**: instantiates `ν` as Lebesgue
   measure restricted to `[-1, 1]` and `p` as real Legendre polynomials `legendreR`, proving
   `legendreSecondKindPoly 0 = 0`, `legendreSecondKindPoly 1 = C 2`, the homogeneous three-term
   recurrence for `1 ≤ j`, the endpoint evaluation
   `(legendreSecondKindPoly j).eval (-1) = 2 * (-1) ^ (j - 1) * (harmonic j : ℝ)`, the
   harmonic-number divided-difference expansion at `τ = -1`, and concrete low-degree and sharpness
   witnesses.

## Main declarations

* `Polynomial.dividedDiffPoly`, `Polynomial.dividedDiffPoly_def`,
  `Polynomial.dividedDiffPoly_eq_sum_of_natDegree_lt`, `Polynomial.dividedDiffPoly_C`,
  `Polynomial.dividedDiffPoly_zero`, `Polynomial.dividedDiffPoly_X`,
  `Polynomial.dividedDiffPoly_X_pow`, `Polynomial.dividedDiffPoly_add`,
  `Polynomial.dividedDiffPoly_C_mul`, `Polynomial.dividedDiffPoly_smul`,
  `Polynomial.dividedDiffPoly_neg`, `Polynomial.dividedDiffPoly_sub`,
  `Polynomial.dividedDiffPoly_X_mul`, `Polynomial.X_sub_C_mul_dividedDiffPoly`,
  `Polynomial.mul_eval_dividedDiffPoly`, `Polynomial.eval_dividedDiffPoly_comm`,
  `Polynomial.eval_dividedDiffPoly_eq_div`, `Polynomial.natDegree_dividedDiffPoly_le`,
  `Polynomial.coeff_dividedDiffPoly_pred`, `Polynomial.degree_dividedDiffPoly_lt`.
* `Polynomial.associatedOrthoPoly`, `Polynomial.associatedOrthoPoly_def`,
  `Polynomial.associatedOrthoPoly_eq_sum_of_natDegree_lt`, `Polynomial.associatedOrthoPoly_C`,
  `Polynomial.associatedOrthoPoly_zero`, `Polynomial.associatedOrthoPoly_X`,
  `Polynomial.associatedOrthoPoly_add`, `Polynomial.associatedOrthoPoly_C_mul`,
  `Polynomial.associatedOrthoPoly_smul`, `Polynomial.associatedOrthoPoly_sub`,
  `Polynomial.associatedOrthoPoly_X_mul`, `Polynomial.eval_associatedOrthoPoly_eq_integral`,
  `Polynomial.eval_associatedOrthoPoly_eq_integral_div`,
  `Polynomial.natDegree_associatedOrthoPoly_le`, `Polynomial.coeff_associatedOrthoPoly_pred`,
  `Polynomial.degree_associatedOrthoPoly_of_natDegree_eq`,
  `Polynomial.poly_eq_sum_orthogonal`, `Polynomial.dividedDiffPoly_eq_sum_orthogonal`,
  `Polynomial.eval_dividedDiffPoly_eq_sum_orthogonal`,
  `Polynomial.sub_div_sub_eq_sum_orthogonal`.
* `Polynomial.legendreR`, `Polynomial.legendreIntervalMeasure`,
  `Polynomial.legendreSecondKindPoly`, `Polynomial.hasFiniteMoments_legendreIntervalMeasure`,
  `Polynomial.legendreIntervalMeasure_real_univ`, `Polynomial.integral_legendreR_mul`,
  `Polynomial.legendreSecondKindPoly_def`, `Polynomial.legendreSecondKindPoly_zero`,
  `Polynomial.legendreSecondKindPoly_one`, `Polynomial.legendreSecondKindPoly_recurrence`,
  `Polynomial.degree_legendreSecondKindPoly`,
  `Polynomial.eval_neg_one_legendreSecondKindPoly_zero`,
  `Polynomial.eval_neg_one_legendreSecondKindPoly`,
  `Polynomial.dividedDiffPoly_legendreR_neg_one`,
  `Polynomial.eval_legendreR_sub_neg_one_div`,
  `Polynomial.legendreSecondKindPoly_two`,
  `Polynomial.legendreSecondKindPoly_two_eval_neg_one`,
  `Polynomial.legendreSecondKindPoly_three_eval_neg_one`,
  `Polynomial.dividedDiffPoly_legendreR_two_neg_one`,
  `Polynomial.eval_legendreR_three_sub_neg_one_div_zero`,
  `Polynomial.eval_associatedOrthoPoly_dirac_ne_integral_div`.
-/

open PaperLib.Polynomial

noncomputable section

open Finset MeasureTheory
open scoped Nat

namespace Polynomial

section KernelHelpers

private def dividedDiffKernelSum {R : Type*} [CommRing R] (P : R[X]) (f : ℕ → R) (N : ℕ) :
    R[X] :=
  ∑ n ∈ Finset.range N,
    C (P.coeff n) * ∑ a ∈ Finset.range n, C (f (n - 1 - a)) * X ^ a

private lemma coeff_dividedDiffKernelSum {R : Type*} [CommRing R] (P : R[X]) (f : ℕ → R)
    (N k : ℕ) :
    (dividedDiffKernelSum P f N).coeff k =
      ∑ n ∈ Finset.range N,
        P.coeff n * ∑ a ∈ Finset.range n, if k = a then f (n - 1 - a) else 0 := by
  simp only [dividedDiffKernelSum, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
    mul_zero]

private lemma dividedDiffKernelSum_eq_of_natDegree_lt {R : Type*} [CommRing R] {P : R[X]}
    (f : ℕ → R) {N : ℕ} (hN : P.natDegree < N) :
    dividedDiffKernelSum P f (P.natDegree + 1) = dividedDiffKernelSum P f N := by
  ext k
  rw [coeff_dividedDiffKernelSum, coeff_dividedDiffKernelSum]
  refine Finset.sum_subset (Finset.range_subset.mpr fun m hm ↦ ?_) fun n hn hn_not ↦ ?_
  · rw [Finset.mem_range]
    omega
  · rw [Finset.mem_range] at hn hn_not
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

private lemma dividedDiffKernelSum_C {R : Type*} [CommRing R] (c : R) (f : ℕ → R) :
    dividedDiffKernelSum (C c) f ((C c).natDegree + 1) = 0 := by
  simp [dividedDiffKernelSum]

private lemma dividedDiffKernelSum_X {R : Type*} [CommRing R] (f : ℕ → R) :
    dividedDiffKernelSum (X : R[X]) f ((X : R[X]).natDegree + 1) = C (f 0) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · simp [dividedDiffKernelSum, Finset.sum_range_succ]

private lemma dividedDiffKernelSum_add {R : Type*} [CommRing R] (P Q : R[X]) (f : ℕ → R) :
    dividedDiffKernelSum (P + Q) f ((P + Q).natDegree + 1) =
      dividedDiffKernelSum P f (P.natDegree + 1) +
        dividedDiffKernelSum Q f (Q.natDegree + 1) := by
  let N : ℕ := max P.natDegree Q.natDegree + 1
  have hPQ : (P + Q).natDegree < N :=
    lt_of_le_of_lt (natDegree_add_le P Q) (Nat.lt_succ_self _)
  have hP : P.natDegree < N := lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self _)
  have hQ : Q.natDegree < N := lt_of_le_of_lt (le_max_right _ _) (Nat.lt_succ_self _)
  rw [dividedDiffKernelSum_eq_of_natDegree_lt f hPQ, dividedDiffKernelSum_eq_of_natDegree_lt f hP,
    dividedDiffKernelSum_eq_of_natDegree_lt f hQ]
  simp only [dividedDiffKernelSum, coeff_add, map_add, add_mul, Finset.sum_add_distrib]

private lemma dividedDiffKernelSum_C_mul {R : Type*} [CommRing R] (c : R) (P : R[X])
    (f : ℕ → R) :
    dividedDiffKernelSum (C c * P) f ((C c * P).natDegree + 1) =
      C c * dividedDiffKernelSum P f (P.natDegree + 1) := by
  have hN : (C c * P).natDegree < P.natDegree + 1 :=
    lt_of_le_of_lt (natDegree_C_mul_le c P) (Nat.lt_succ_self _)
  rw [dividedDiffKernelSum_eq_of_natDegree_lt f hN]
  simp only [dividedDiffKernelSum, coeff_C_mul, map_mul, Finset.mul_sum, mul_assoc]

private lemma natDegree_dividedDiffKernelSum_le {R : Type*} [CommRing R] (P : R[X]) (f : ℕ → R) :
    (dividedDiffKernelSum P f (P.natDegree + 1)).natDegree ≤ P.natDegree - 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_dividedDiffKernelSum]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [Finset.mem_range] at hn
  have hinner : ∑ a ∈ Finset.range n, (if k = a then f (n - 1 - a) else 0) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Finset.mem_range] at ha
    have hka : k ≠ a := by omega
    simp [hka]
  rw [hinner, mul_zero]

private lemma coeff_dividedDiffKernelSum_pred {R : Type*} [CommRing R] {P : R[X]}
    (hP : 1 ≤ P.natDegree) (f : ℕ → R) :
    (dividedDiffKernelSum P f (P.natDegree + 1)).coeff (P.natDegree - 1) =
      P.coeff P.natDegree * f 0 := by
  rw [coeff_dividedDiffKernelSum, Finset.sum_eq_single P.natDegree]
  · rw [Finset.sum_eq_single (P.natDegree - 1)]
    · simp
    · intro a _ ha
      simp [ha.symm]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · intro n hn hn_ne
    rw [Finset.mem_range] at hn
    have hinner : ∑ a ∈ Finset.range n, (if P.natDegree - 1 = a then f (n - 1 - a) else 0) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        rw [Finset.mem_range] at ha
        simp [show P.natDegree - 1 ≠ a by omega]
    rw [hinner, mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

end KernelHelpers

end Polynomial

public section

namespace Polynomial

/-! ### 1. Algebraic Polynomial Divided Differences -/

section AlgebraicDividedDiff

variable {R : Type*} [CommRing R]

/-- Algebraic divided-difference polynomial `(P(X) - P(τ)) / (X - τ)` over a commutative ring `R`,
defined explicitly as `∑ n ≤ deg P, P.coeff n * ∑ a < n, τ ^ (n - 1 - a) * X ^ a`. -/
@[expose]
def dividedDiffPoly (P : R[X]) (τ : R) : R[X] :=
  ∑ n ∈ Finset.range (P.natDegree + 1),
    C (P.coeff n) * ∑ a ∈ Finset.range n, C (τ ^ (n - 1 - a)) * X ^ a

/-- Definitional formula for `Polynomial.dividedDiffPoly`. -/
theorem dividedDiffPoly_def (P : R[X]) (τ : R) :
    dividedDiffPoly P τ = ∑ n ∈ Finset.range (P.natDegree + 1),
      C (P.coeff n) * ∑ a ∈ Finset.range n, C (τ ^ (n - 1 - a)) * X ^ a :=
  rfl

/-- Truncation invariance of `dividedDiffPoly` for any range bound `N > P.natDegree`. -/
theorem dividedDiffPoly_eq_sum_of_natDegree_lt {P : R[X]} {N : ℕ} (hN : P.natDegree < N)
    (τ : R) :
    dividedDiffPoly P τ = ∑ n ∈ Finset.range N,
      C (P.coeff n) * ∑ a ∈ Finset.range n, C (τ ^ (n - 1 - a)) * X ^ a :=
  dividedDiffKernelSum_eq_of_natDegree_lt (fun m ↦ τ ^ m) hN

/-- The divided difference of a constant polynomial is `0`. -/
@[simp, grind =]
theorem dividedDiffPoly_C (c τ : R) : dividedDiffPoly (C c) τ = 0 :=
  dividedDiffKernelSum_C c (fun m ↦ τ ^ m)

/-- The divided difference of `0` is `0`. -/
@[simp, grind =]
theorem dividedDiffPoly_zero (τ : R) : dividedDiffPoly (0 : R[X]) τ = 0 := by
  simpa using dividedDiffPoly_C (0 : R) τ

/-- The divided difference of `X` is `1`. -/
@[simp, grind =]
theorem dividedDiffPoly_X (τ : R) : dividedDiffPoly (X : R[X]) τ = 1 := by
  change dividedDiffKernelSum (X : R[X]) (fun m ↦ τ ^ m) ((X : R[X]).natDegree + 1) = 1
  simpa using dividedDiffKernelSum_X (fun m ↦ τ ^ m)

/-- Divided difference of a monomial `X ^ k`:
`dividedDiffPoly (X ^ k) τ = ∑ a ∈ Finset.range k, C (τ ^ (k - 1 - a)) * X ^ a`. -/
theorem dividedDiffPoly_X_pow (k : ℕ) (τ : R) :
    dividedDiffPoly (X ^ k : R[X]) τ =
      ∑ a ∈ Finset.range k, C (τ ^ (k - 1 - a)) * X ^ a := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · rw [dividedDiffPoly_def, natDegree_X_pow, Finset.sum_eq_single k]
    · simp
    · intro n hn hnk
      rw [Finset.mem_range] at hn
      simp [coeff_X_pow, hnk]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim

/-- Additivity of `dividedDiffPoly` in the polynomial argument. -/
@[simp, grind =]
theorem dividedDiffPoly_add (P Q : R[X]) (τ : R) :
    dividedDiffPoly (P + Q) τ = dividedDiffPoly P τ + dividedDiffPoly Q τ :=
  dividedDiffKernelSum_add P Q (fun m ↦ τ ^ m)

/-- Compatibility of `dividedDiffPoly` with left multiplication by a constant polynomial `C c`. -/
@[simp, grind =]
theorem dividedDiffPoly_C_mul (c : R) (P : R[X]) (τ : R) :
    dividedDiffPoly (C c * P) τ = C c * dividedDiffPoly P τ :=
  dividedDiffKernelSum_C_mul c P (fun m ↦ τ ^ m)

/-- Scalar homogeneity of `dividedDiffPoly`. -/
@[simp, grind =]
theorem dividedDiffPoly_smul (c : R) (P : R[X]) (τ : R) :
    dividedDiffPoly (c • P) τ = c • dividedDiffPoly P τ := by
  rw [smul_eq_C_mul, smul_eq_C_mul, dividedDiffPoly_C_mul]

/-- Negation compatibility of `dividedDiffPoly`. -/
@[simp, grind =]
theorem dividedDiffPoly_neg (P : R[X]) (τ : R) :
    dividedDiffPoly (-P) τ = -dividedDiffPoly P τ := by
  rw [← neg_one_smul R P, dividedDiffPoly_smul, neg_one_smul]

/-- Subtraction compatibility of `dividedDiffPoly`. -/
@[simp, grind =]
theorem dividedDiffPoly_sub (P Q : R[X]) (τ : R) :
    dividedDiffPoly (P - Q) τ = dividedDiffPoly P τ - dividedDiffPoly Q τ := by
  rw [sub_eq_add_neg, dividedDiffPoly_add, dividedDiffPoly_neg, sub_eq_add_neg]

private lemma X_sub_C_mul_geomSum (τ : R) (n : ℕ) :
    (X - C τ) * ∑ a ∈ Finset.range n, C (τ ^ (n - 1 - a)) * X ^ a = X ^ n - C (τ ^ n) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
    have h1 : ∑ a ∈ Finset.range (m + 1), X * (C (τ ^ (m + 1 - 1 - a)) * X ^ a) =
        (∑ a ∈ Finset.range m, C (τ ^ (m - a)) * X ^ (a + 1)) + X ^ (m + 1) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Nat.add_sub_cancel, pow_succ]; ring
      · simp [pow_succ']
    have h2 : ∑ a ∈ Finset.range (m + 1), C τ * (C (τ ^ (m + 1 - 1 - a)) * X ^ a) =
        C (τ ^ (m + 1)) + ∑ a ∈ Finset.range m, C (τ ^ (m - a)) * X ^ (a + 1) := by
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      · rw [Nat.add_sub_cancel, pow_zero, mul_one, ← C_mul, ← pow_succ', Nat.sub_zero]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.mem_range] at ha
        rw [Nat.add_sub_cancel, ← mul_assoc, ← C_mul, ← pow_succ',
          show m - (a + 1) + 1 = m - a by omega]
    rw [h1, h2]
    ring

/-- **Fundamental factorization identity** for polynomial divided differences:
`(X - C τ) * dividedDiffPoly P τ = P - C (P.eval τ)`. -/
theorem X_sub_C_mul_dividedDiffPoly (P : R[X]) (τ : R) :
    (X - C τ) * dividedDiffPoly P τ = P - C (P.eval τ) := by
  rw [dividedDiffPoly_def, Finset.mul_sum]
  have hterm : ∀ n ∈ Finset.range (P.natDegree + 1),
      (X - C τ) * (C (P.coeff n) * ∑ a ∈ Finset.range n, C (τ ^ (n - 1 - a)) * X ^ a) =
        C (P.coeff n) * X ^ n - C (P.coeff n * τ ^ n) := fun n _ ↦ by
    rw [← mul_assoc, mul_comm (X - C τ) (C _), mul_assoc, X_sub_C_mul_geomSum, mul_sub, ← C_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← map_sum]
  have hP : ∑ n ∈ Finset.range (P.natDegree + 1), C (P.coeff n) * X ^ n = P := by
    simp only [C_mul_X_pow_eq_monomial]
    exact (as_sum_range P).symm
  have hev : P.eval τ = ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n * τ ^ n := by
    simpa [eval_finsetSum] using congrArg (eval τ) hP.symm
  rw [hP, ← hev]

/-- Product-shift identity for divided differences:
`dividedDiffPoly (X * P) τ = X * dividedDiffPoly P τ + C (P.eval τ)`. -/
theorem dividedDiffPoly_X_mul (P : R[X]) (τ : R) :
    dividedDiffPoly (X * P) τ = X * dividedDiffPoly P τ + C (P.eval τ) := by
  have hmul : (X - C τ) * dividedDiffPoly (X * P) τ =
      (X - C τ) * (X * dividedDiffPoly P τ + C (P.eval τ)) := by
    rw [X_sub_C_mul_dividedDiffPoly, mul_add, ← mul_assoc, mul_comm (X - C τ) X, mul_assoc,
      X_sub_C_mul_dividedDiffPoly]
    simp only [eval_mul, eval_X, map_mul]
    ring
  exact (monic_X_sub_C τ).isRegular.left hmul

/-- Pointwise factorization identity:
`(t - τ) * (dividedDiffPoly P τ).eval t = P.eval t - P.eval τ`. -/
theorem mul_eval_dividedDiffPoly (P : R[X]) (τ t : R) :
    (t - τ) * (dividedDiffPoly P τ).eval t = P.eval t - P.eval τ := by
  have h := congrArg (eval t) (X_sub_C_mul_dividedDiffPoly P τ)
  simpa only [eval_mul, eval_sub, eval_X, eval_C] using h

/-- Symmetry of polynomial divided differences under swapping the evaluation and base points:
`(dividedDiffPoly P τ).eval s = (dividedDiffPoly P s).eval τ`. -/
theorem eval_dividedDiffPoly_comm (P : R[X]) (τ s : R) :
    (dividedDiffPoly P τ).eval s = (dividedDiffPoly P s).eval τ := by
  simp only [dividedDiffPoly_def, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  rw [← Finset.sum_range_reflect (fun a ↦ τ ^ (n - 1 - a) * s ^ a) n]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_range] at ha
  rw [Nat.sub_sub_self (by omega), mul_comm]

/-- Field division form of `dividedDiffPoly`: for `t ≠ τ` in a field `K`,
`(dividedDiffPoly P τ).eval t = (P.eval t - P.eval τ) / (t - τ)`. -/
theorem eval_dividedDiffPoly_eq_div {K : Type*} [Field K] (P : K[X]) {τ t : K} (ht : t ≠ τ) :
    (dividedDiffPoly P τ).eval t = (P.eval t - P.eval τ) / (t - τ) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr ht) (by rw [mul_comm]; exact mul_eval_dividedDiffPoly P τ t)

/-- Natural-degree bound for divided differences:
`(dividedDiffPoly P τ).natDegree ≤ P.natDegree - 1`. -/
theorem natDegree_dividedDiffPoly_le (P : R[X]) (τ : R) :
    (dividedDiffPoly P τ).natDegree ≤ P.natDegree - 1 :=
  natDegree_dividedDiffKernelSum_le P (fun m ↦ τ ^ m)

/-- Leading-order coefficient of `dividedDiffPoly P τ`: when `1 ≤ P.natDegree`,
`(dividedDiffPoly P τ).coeff (P.natDegree - 1) = P.coeff P.natDegree`. -/
theorem coeff_dividedDiffPoly_pred {P : R[X]} (hP : 1 ≤ P.natDegree) (τ : R) :
    (dividedDiffPoly P τ).coeff (P.natDegree - 1) = P.coeff P.natDegree := by
  change (dividedDiffKernelSum P (fun m ↦ τ ^ m) (P.natDegree + 1)).coeff (P.natDegree - 1) =
    P.coeff P.natDegree
  simpa using coeff_dividedDiffKernelSum_pred hP (fun m ↦ τ ^ m)

/-- Strict degree drop for divided differences: when `1 ≤ P.degree`,
`(dividedDiffPoly P τ).degree < P.degree`. -/
theorem degree_dividedDiffPoly_lt {P : R[X]} (hP : 1 ≤ P.degree) (τ : R) :
    (dividedDiffPoly P τ).degree < P.degree := by
  have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hP
  have hnat : 1 ≤ P.natDegree := by
    rw [degree_eq_natDegree hP0] at hP
    exact WithBot.coe_le_coe.mp hP
  rw [degree_eq_natDegree hP0]
  by_cases hd0 : dividedDiffPoly P τ = 0
  · simp [hd0]
  · rw [degree_eq_natDegree hd0]
    have hlt : (dividedDiffPoly P τ).natDegree < P.natDegree :=
      lt_of_le_of_lt (natDegree_dividedDiffPoly_le P τ) (by omega)
    exact WithBot.coe_lt_coe.mpr hlt

end AlgebraicDividedDiff

/-! ### 2. Associated Orthogonal Polynomials and Nikishin--Sorokin Expansion -/

section OrthogonalDividedDiff

/-- Associated Stieltjes-numerator polynomial `Q_P(X) = ∫ (P(X) - P(τ)) / (X - τ) dν(τ)` of `P`
with respect to a Borel measure `ν` on `ℝ`, defined algebraically via the moments of `ν`. -/
@[expose]
noncomputable def associatedOrthoPoly (ν : Measure ℝ) (P : ℝ[X]) : ℝ[X] :=
  ∑ n ∈ Finset.range (P.natDegree + 1),
    C (P.coeff n) * ∑ a ∈ Finset.range n, C (∫ τ, τ ^ (n - 1 - a) ∂ν) * X ^ a

/-- Definitional formula for `Polynomial.associatedOrthoPoly`. -/
theorem associatedOrthoPoly_def (ν : Measure ℝ) (P : ℝ[X]) :
    associatedOrthoPoly ν P = ∑ n ∈ Finset.range (P.natDegree + 1),
      C (P.coeff n) * ∑ a ∈ Finset.range n, C (∫ τ, τ ^ (n - 1 - a) ∂ν) * X ^ a :=
  rfl

/-- Truncation invariance of `associatedOrthoPoly` for any range bound `N > P.natDegree`. -/
theorem associatedOrthoPoly_eq_sum_of_natDegree_lt (ν : Measure ℝ) {P : ℝ[X]} {N : ℕ}
    (hN : P.natDegree < N) :
    associatedOrthoPoly ν P = ∑ n ∈ Finset.range N,
      C (P.coeff n) * ∑ a ∈ Finset.range n, C (∫ τ, τ ^ (n - 1 - a) ∂ν) * X ^ a :=
  dividedDiffKernelSum_eq_of_natDegree_lt (fun m ↦ ∫ τ, τ ^ m ∂ν) hN

/-- The associated polynomial of a constant polynomial is `0`. -/
@[simp, grind =]
theorem associatedOrthoPoly_C (ν : Measure ℝ) (c : ℝ) : associatedOrthoPoly ν (C c) = 0 :=
  dividedDiffKernelSum_C c (fun m ↦ ∫ τ, τ ^ m ∂ν)

/-- The associated polynomial of `0` is `0`. -/
@[simp, grind =]
theorem associatedOrthoPoly_zero (ν : Measure ℝ) : associatedOrthoPoly ν 0 = 0 := by
  simpa using associatedOrthoPoly_C ν 0

/-- The associated polynomial of `X` is the total mass constant `C (ν.real Set.univ)`. -/
@[simp, grind =]
theorem associatedOrthoPoly_X (ν : Measure ℝ) :
    associatedOrthoPoly ν X = C (ν.real Set.univ) := by
  change dividedDiffKernelSum (X : ℝ[X]) (fun m ↦ ∫ τ, τ ^ m ∂ν) ((X : ℝ[X]).natDegree + 1) =
    C (ν.real Set.univ)
  simpa using dividedDiffKernelSum_X (R := ℝ) (fun m ↦ ∫ τ, τ ^ m ∂ν)

/-- Additivity of `associatedOrthoPoly` in the polynomial argument. -/
@[simp, grind =]
theorem associatedOrthoPoly_add (ν : Measure ℝ) (P Q : ℝ[X]) :
    associatedOrthoPoly ν (P + Q) = associatedOrthoPoly ν P + associatedOrthoPoly ν Q :=
  dividedDiffKernelSum_add P Q (fun m ↦ ∫ τ, τ ^ m ∂ν)

/-- Compatibility of `associatedOrthoPoly` with left multiplication by `C c`. -/
@[simp, grind =]
theorem associatedOrthoPoly_C_mul (ν : Measure ℝ) (c : ℝ) (P : ℝ[X]) :
    associatedOrthoPoly ν (C c * P) = C c * associatedOrthoPoly ν P :=
  dividedDiffKernelSum_C_mul c P (fun m ↦ ∫ τ, τ ^ m ∂ν)

/-- Scalar homogeneity of `associatedOrthoPoly`. -/
@[simp, grind =]
theorem associatedOrthoPoly_smul (ν : Measure ℝ) (c : ℝ) (P : ℝ[X]) :
    associatedOrthoPoly ν (c • P) = c • associatedOrthoPoly ν P := by
  rw [smul_eq_C_mul, smul_eq_C_mul, associatedOrthoPoly_C_mul]

/-- Subtraction compatibility of `associatedOrthoPoly`. -/
@[simp, grind =]
theorem associatedOrthoPoly_sub (ν : Measure ℝ) (P Q : ℝ[X]) :
    associatedOrthoPoly ν (P - Q) = associatedOrthoPoly ν P - associatedOrthoPoly ν Q := by
  rw [sub_eq_add_neg, associatedOrthoPoly_add, ← neg_one_smul ℝ Q, associatedOrthoPoly_smul,
    neg_one_smul, sub_eq_add_neg]

/-- Integral representation of `associatedOrthoPoly ν P` as the `ν`-integral of the polynomial
divided difference `(dividedDiffPoly P τ).eval t` for any measure `ν` with finite moments. -/
theorem eval_associatedOrthoPoly_eq_integral {ν : Measure ℝ}
    (hν : MeasureTheory.HasFiniteMoments ν) (P : ℝ[X]) (t : ℝ) :
    (associatedOrthoPoly ν P).eval t = ∫ τ, (dividedDiffPoly P τ).eval t ∂ν := by
  have hfun : (fun τ : ℝ ↦ (dividedDiffPoly P τ).eval t) =
      fun τ : ℝ ↦ ∑ n ∈ Finset.range (P.natDegree + 1),
        ∑ a ∈ Finset.range n, (P.coeff n * t ^ a) * τ ^ (n - 1 - a) := by
    ext τ
    simp only [dividedDiffPoly_def, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hfun, integral_finsetSum]
  · simp only [associatedOrthoPoly_def, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_const_mul]
      ring
    · intro a _
      exact ((MeasureTheory.hasFiniteMoments_iff.mp hν) (n - 1 - a)).const_mul _
  · intro n _
    exact integrable_finsetSum (Finset.range n) fun a _ ↦
      ((MeasureTheory.hasFiniteMoments_iff.mp hν) (n - 1 - a)).const_mul _

/-- Field division integral representation of `associatedOrthoPoly ν P`: when `ν` has finite
moments and assigns zero measure to the singleton `{t}`,
`(associatedOrthoPoly ν P).eval t = ∫ τ, (P.eval t - P.eval τ) / (t - τ) ∂ν`. -/
theorem eval_associatedOrthoPoly_eq_integral_div {ν : Measure ℝ}
    (hν : MeasureTheory.HasFiniteMoments ν) (P : ℝ[X]) {t : ℝ} (ht : ν {t} = 0) :
    (associatedOrthoPoly ν P).eval t = ∫ τ, (P.eval t - P.eval τ) / (t - τ) ∂ν := by
  rw [eval_associatedOrthoPoly_eq_integral hν P t]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ τ ∂ν, τ ≠ t := ae_iff.mpr (by simpa using ht)
  filter_upwards [hae] with τ hτ
  exact eval_dividedDiffPoly_eq_div P hτ.symm

/-- Product-shift identity for `associatedOrthoPoly` when `ν` has finite moments:
`associatedOrthoPoly ν (X * P) = X * associatedOrthoPoly ν P + C (∫ τ, P.eval τ ∂ν)`. -/
theorem associatedOrthoPoly_X_mul {ν : Measure ℝ} (hν : MeasureTheory.HasFiniteMoments ν)
    (P : ℝ[X]) :
    associatedOrthoPoly ν (X * P) = X * associatedOrthoPoly ν P + C (∫ τ, P.eval τ ∂ν) := by
  apply Polynomial.funext
  intro t
  rw [eval_associatedOrthoPoly_eq_integral hν (X * P) t]
  simp_rw [dividedDiffPoly_X_mul, eval_add, eval_mul, eval_X, eval_C]
  have hint1 : Integrable (fun τ : ℝ ↦ t * (dividedDiffPoly P τ).eval t) ν := by
    have hfun : (fun τ : ℝ ↦ t * (dividedDiffPoly P τ).eval t) =
        fun τ : ℝ ↦ ∑ n ∈ Finset.range (P.natDegree + 1),
          ∑ a ∈ Finset.range n, (t * P.coeff n * t ^ a) * τ ^ (n - 1 - a) := by
      ext τ
      simp only [dividedDiffPoly_def, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    rw [hfun]
    exact integrable_finsetSum _ fun n _ ↦
      integrable_finsetSum _ fun a _ ↦
        ((MeasureTheory.hasFiniteMoments_iff.mp hν) (n - 1 - a)).const_mul _
  have hint2 : Integrable (fun τ : ℝ ↦ P.eval τ) ν :=
    MeasureTheory.integrable_eval_of_hasFiniteMoments hν P
  rw [integral_add hint1 hint2, integral_const_mul, ← eval_associatedOrthoPoly_eq_integral hν P t]

/-- Natural-degree bound for `associatedOrthoPoly`:
`(associatedOrthoPoly ν P).natDegree ≤ P.natDegree - 1`. -/
theorem natDegree_associatedOrthoPoly_le (ν : Measure ℝ) (P : ℝ[X]) :
    (associatedOrthoPoly ν P).natDegree ≤ P.natDegree - 1 :=
  natDegree_dividedDiffKernelSum_le P (fun m ↦ ∫ τ, τ ^ m ∂ν)

/-- Leading-order coefficient of `associatedOrthoPoly ν P`: when `1 ≤ P.natDegree`,
`(associatedOrthoPoly ν P).coeff (P.natDegree - 1) = P.coeff P.natDegree * ν.real Set.univ`. -/
theorem coeff_associatedOrthoPoly_pred (ν : Measure ℝ) {P : ℝ[X]} (hP : 1 ≤ P.natDegree) :
    (associatedOrthoPoly ν P).coeff (P.natDegree - 1) = P.coeff P.natDegree * ν.real Set.univ := by
  change (dividedDiffKernelSum P (fun m ↦ ∫ τ, τ ^ m ∂ν) (P.natDegree + 1)).coeff
    (P.natDegree - 1) = P.coeff P.natDegree * ν.real Set.univ
  simpa using coeff_dividedDiffKernelSum_pred hP (fun m ↦ ∫ τ, τ ^ m ∂ν)

/-- Exact degree of `associatedOrthoPoly ν P` when `P` has degree `j ≥ 1` and `ν` is a nonzero
finite-moment measure: `(associatedOrthoPoly ν P).degree = ((j - 1 : ℕ) : WithBot ℕ)`. -/
theorem degree_associatedOrthoPoly_of_natDegree_eq {ν : Measure ℝ}
    (hν : MeasureTheory.HasFiniteMoments ν) {P : ℝ[X]} {j : ℕ} (hdeg : P.natDegree = j)
    (hj : 1 ≤ j) (hcoeff : P.coeff j ≠ 0) (hνne : ν Set.univ ≠ 0) :
    (associatedOrthoPoly ν P).degree = ((j - 1 : ℕ) : WithBot ℕ) := by
  have hfin : IsFiniteMeasure ν := MeasureTheory.isFiniteMeasure_of_hasFiniteMoments hν
  have hν_pos : 0 < ν.real Set.univ :=
    ENNReal.toReal_pos hνne (measure_lt_top ν Set.univ).ne
  have hP1 : 1 ≤ P.natDegree := hdeg ▸ hj
  have hpred : (associatedOrthoPoly ν P).coeff (j - 1) ≠ 0 := by
    have hc := coeff_associatedOrthoPoly_pred ν hP1
    rw [hdeg] at hc
    rw [hc]
    exact mul_ne_zero hcoeff hν_pos.ne'
  have hne : associatedOrthoPoly ν P ≠ 0 := fun h0 ↦ by simp [h0] at hpred
  have hle : (associatedOrthoPoly ν P).natDegree ≤ j - 1 :=
    hdeg ▸ natDegree_associatedOrthoPoly_le ν P
  have hge : j - 1 ≤ (associatedOrthoPoly ν P).natDegree := le_natDegree_of_ne_zero hpred
  rw [degree_eq_natDegree hne, le_antisymm hle hge]

private lemma exists_poly_eq_sum_of_degree_lt {p : ℕ → ℝ[X]}
    (hdeg : ∀ j, (p j).degree = (j : WithBot ℕ)) :
    ∀ (i : ℕ) (R : ℝ[X]), R.degree < (i : WithBot ℕ) →
      ∃ c : ℕ → ℝ, R = ∑ j ∈ Finset.range i, C (c j) * p j := by
  intro i
  induction i with
  | zero =>
    intro R hR
    have hR0 : R = 0 := by
      by_contra hne
      rw [degree_eq_natDegree hne] at hR
      exact absurd (WithBot.coe_lt_coe.mp hR) (Nat.not_lt_zero _)
    exact ⟨fun _ ↦ 0, by simp [hR0]⟩
  | succ k ih =>
    intro R hR
    have hpk0 : p k ≠ 0 := fun h0 ↦ by have h := hdeg k; simp [h0] at h
    have hpknat : (p k).natDegree = k := natDegree_eq_of_degree_eq_some (hdeg k)
    have hpk_coeff : (p k).coeff k ≠ 0 := by
      have hlc := leadingCoeff_ne_zero.mpr hpk0
      rwa [leadingCoeff, hpknat] at hlc
    let ck : ℝ := R.coeff k / (p k).coeff k
    let R' : ℝ[X] := R - C ck * p k
    have hR' : R'.degree < (k : WithBot ℕ) := by
      refine (degree_lt_iff_coeff_zero R' k).mpr fun m hm ↦ ?_
      simp only [R', coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le hm with rfl | hkm
      · rw [div_mul_cancel₀ _ hpk_coeff, sub_self]
      · have hk1m_nat : k + 1 ≤ m := by omega
        have hk1m : ((k + 1 : ℕ) : WithBot ℕ) ≤ (m : WithBot ℕ) := Nat.cast_le.mpr hk1m_nat
        have hRm : R.coeff m = 0 := coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hR hk1m)
        have hpm : (p k).coeff m = 0 :=
          coeff_eq_zero_of_degree_lt (by rw [hdeg k]; exact Nat.cast_lt.mpr hkm)
        rw [hRm, hpm, mul_zero, sub_zero]
    obtain ⟨c', hc'⟩ := ih R' hR'
    refine ⟨fun j ↦ if j = k then ck else c' j, ?_⟩
    rw [Finset.sum_range_succ]
    have hsum : ∑ j ∈ Finset.range k, C (if j = k then ck else c' j) * p j = R' := by
      rw [hc']
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      simp [show j ≠ k by omega]
    rw [hsum]
    simp only [↓reduceIte]
    ring

private lemma integral_sum_mul_orthogonal {ν : Measure ℝ}
    (hν : MeasureTheory.HasFiniteMoments ν) {p : ℕ → ℝ[X]}
    (horth : ∀ j k, j ≠ k → ∫ t, (p j).eval t * (p k).eval t ∂ν = 0)
    (s : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) :
    ∫ t, (∑ j ∈ s, C (c j) * p j).eval t * (p k).eval t ∂ν =
      if k ∈ s then c k * ∫ t, (p k).eval t * (p k).eval t ∂ν else 0 := by
  rw [← MeasureTheory.polyInner_def, MeasureTheory.polyInner_sum_left hν]
  simp_rw [MeasureTheory.polyInner_C_mul_left, MeasureTheory.polyInner_def]
  by_cases hk : k ∈ s
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · intro j _ hjk
      rw [horth j k hjk, mul_zero]
    · intro hnot
      exact (hnot hk).elim
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
    rw [horth j k hjk, mul_zero]

/-- Orthogonal polynomial Fourier expansion: if `p : ℕ → ℝ[X]` is an orthogonal sequence with
respect to `ν` with `deg (p j) = j` and nonzero squared norms, then every polynomial `R` with
`R.degree < i` equals `∑ j < i, ((∫ R * p_j dν) / (∫ p_j^2 dν)) * p_j`. -/
theorem poly_eq_sum_orthogonal {ν : Measure ℝ} (hν : MeasureTheory.HasFiniteMoments ν)
    {p : ℕ → ℝ[X]} (hdeg : ∀ j, (p j).degree = (j : WithBot ℕ))
    (horth : ∀ j k, j ≠ k → ∫ t, (p j).eval t * (p k).eval t ∂ν = 0)
    (hnorm : ∀ j, ∫ t, (p j).eval t * (p j).eval t ∂ν ≠ 0)
    {R : ℝ[X]} {i : ℕ} (hR : R.degree < (i : WithBot ℕ)) :
    R = ∑ j ∈ Finset.range i,
      C ((∫ t, R.eval t * (p j).eval t ∂ν) / ∫ t, (p j).eval t * (p j).eval t ∂ν) * p j := by
  obtain ⟨c, hc⟩ := exists_poly_eq_sum_of_degree_lt hdeg i R hR
  conv_lhs => rw [hc]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hint := integral_sum_mul_orthogonal hν horth (Finset.range i) c j
  rw [← hc] at hint
  simp only [hj, ↓reduceIte] at hint
  rw [hint, mul_div_cancel_right₀ _ (hnorm j)]

private lemma integral_orthogonal_mul_of_degree_lt {ν : Measure ℝ}
    (hν : MeasureTheory.HasFiniteMoments ν) {p : ℕ → ℝ[X]}
    (hdeg : ∀ j, (p j).degree = (j : WithBot ℕ))
    (horth : ∀ j k, j ≠ k → ∫ t, (p j).eval t * (p k).eval t ∂ν = 0)
    {R : ℝ[X]} {i : ℕ} (hR : R.degree < (i : WithBot ℕ)) :
    ∫ t, (p i).eval t * R.eval t ∂ν = 0 := by
  obtain ⟨c, hc⟩ := exists_poly_eq_sum_of_degree_lt hdeg i R hR
  have hcomm : (fun t : ℝ ↦ (p i).eval t * R.eval t) = fun t : ℝ ↦ R.eval t * (p i).eval t := by
    ext t
    ring
  rw [hcomm, hc]
  simpa using integral_sum_mul_orthogonal hν horth (Finset.range i) c i

private lemma dividedDiffPoly_mul_eq {R : Type*} [CommRing R] (P Q : R[X]) (τ : R) :
    dividedDiffPoly P τ * Q =
      C (Q.eval τ) * dividedDiffPoly P τ - C (P.eval τ) * dividedDiffPoly Q τ +
        P * dividedDiffPoly Q τ := by
  have hmul : (X - C τ) * (dividedDiffPoly P τ * Q) =
      (X - C τ) * (C (Q.eval τ) * dividedDiffPoly P τ - C (P.eval τ) * dividedDiffPoly Q τ +
        P * dividedDiffPoly Q τ) := by
    calc (X - C τ) * (dividedDiffPoly P τ * Q)
        = ((X - C τ) * dividedDiffPoly P τ) * Q := by ring
      _ = (P - C (P.eval τ)) * Q := by rw [X_sub_C_mul_dividedDiffPoly]
      _ = C (Q.eval τ) * (P - C (P.eval τ)) - C (P.eval τ) * (Q - C (Q.eval τ)) +
            P * (Q - C (Q.eval τ)) := by ring
      _ = C (Q.eval τ) * ((X - C τ) * dividedDiffPoly P τ) -
            C (P.eval τ) * ((X - C τ) * dividedDiffPoly Q τ) +
            P * ((X - C τ) * dividedDiffPoly Q τ) := by
          rw [X_sub_C_mul_dividedDiffPoly P τ, X_sub_C_mul_dividedDiffPoly Q τ]
      _ = _ := by ring
  exact (monic_X_sub_C τ).isRegular.left hmul

/-- **Nikishin--Sorokin divided-difference expansion**: for an orthogonal polynomial system `p`
with respect to a finite-moment measure `ν` and associated polynomials
`q j = associatedOrthoPoly ν (p j)`,
`dividedDiffPoly (p i) τ = ∑ j < i, ((p_j(τ) q_i(τ) - p_i(τ) q_j(τ)) / h_j) * p_j`. -/
theorem dividedDiffPoly_eq_sum_orthogonal {ν : Measure ℝ} (hν : MeasureTheory.HasFiniteMoments ν)
    {p : ℕ → ℝ[X]} (hdeg : ∀ j, (p j).degree = (j : WithBot ℕ))
    (horth : ∀ j k, j ≠ k → ∫ t, (p j).eval t * (p k).eval t ∂ν = 0)
    (hnorm : ∀ j, ∫ t, (p j).eval t * (p j).eval t ∂ν ≠ 0) (i : ℕ) (τ : ℝ) :
    dividedDiffPoly (p i) τ = ∑ j ∈ Finset.range i,
      C (((p j).eval τ * (associatedOrthoPoly ν (p i)).eval τ -
        (p i).eval τ * (associatedOrthoPoly ν (p j)).eval τ) /
        ∫ t, (p j).eval t * (p j).eval t ∂ν) * p j := by
  have hdeg_dd : ∀ m, (dividedDiffPoly (p m) τ).degree < (m : WithBot ℕ) := fun m ↦ by
    cases m with
    | zero =>
      have hp0_nat : (p 0).natDegree = 0 := natDegree_eq_of_degree_eq_some (hdeg 0)
      rw [eq_C_of_natDegree_eq_zero hp0_nat, dividedDiffPoly_C, degree_zero]
      exact WithBot.bot_lt_coe 0
    | succ k =>
      have h1 : (1 : WithBot ℕ) ≤ (p (k + 1)).degree := by
        rw [hdeg (k + 1)]
        exact WithBot.coe_le_coe.mpr (Nat.succ_pos k)
      simpa only [hdeg (k + 1)] using degree_dividedDiffPoly_lt h1 τ
  rw [poly_eq_sum_orthogonal hν hdeg horth hnorm (hdeg_dd i)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hfun : ∀ s : ℝ, (dividedDiffPoly (p i) τ).eval s * (p j).eval s =
      (p j).eval τ * (dividedDiffPoly (p i) τ).eval s -
        (p i).eval τ * (dividedDiffPoly (p j) τ).eval s +
        (p i).eval s * (dividedDiffPoly (p j) τ).eval s := fun s ↦ by
    have h := congrArg (eval s) (dividedDiffPoly_mul_eq (p i) (p j) τ)
    simpa only [eval_add, eval_sub, eval_mul, eval_C] using h
  have hint1 : Integrable (fun s : ℝ ↦ (p j).eval τ * (dividedDiffPoly (p i) τ).eval s) ν :=
    (MeasureTheory.integrable_eval_of_hasFiniteMoments hν (dividedDiffPoly (p i) τ)).const_mul _
  have hint2 : Integrable (fun s : ℝ ↦ (p i).eval τ * (dividedDiffPoly (p j) τ).eval s) ν :=
    (MeasureTheory.integrable_eval_of_hasFiniteMoments hν (dividedDiffPoly (p j) τ)).const_mul _
  have hint3 : Integrable (fun s : ℝ ↦ (p i).eval s * (dividedDiffPoly (p j) τ).eval s) ν :=
    MeasureTheory.integrable_mul_eval_of_hasFiniteMoments hν (p i) (dividedDiffPoly (p j) τ)
  have hint12 : Integrable (fun s : ℝ ↦ (p j).eval τ * (dividedDiffPoly (p i) τ).eval s -
      (p i).eval τ * (dividedDiffPoly (p j) τ).eval s) ν := hint1.sub hint2
  have hzero : ∫ s, (p i).eval s * (dividedDiffPoly (p j) τ).eval s ∂ν = 0 :=
    integral_orthogonal_mul_of_degree_lt hν hdeg horth
      (lt_trans (hdeg_dd j) (Nat.cast_lt.mpr hj))
  simp_rw [hfun]
  rw [integral_add hint12 hint3, integral_sub hint1 hint2, integral_const_mul,
    integral_const_mul]
  have hi_int : ∫ s, (dividedDiffPoly (p i) τ).eval s ∂ν =
      (associatedOrthoPoly ν (p i)).eval τ := by
    rw [eval_associatedOrthoPoly_eq_integral hν (p i) τ]
    exact integral_congr_ae
      (Filter.Eventually.of_forall fun s ↦ eval_dividedDiffPoly_comm (p i) τ s)
  have hj_int : ∫ s, (dividedDiffPoly (p j) τ).eval s ∂ν =
      (associatedOrthoPoly ν (p j)).eval τ := by
    rw [eval_associatedOrthoPoly_eq_integral hν (p j) τ]
    exact integral_congr_ae
      (Filter.Eventually.of_forall fun s ↦ eval_dividedDiffPoly_comm (p j) τ s)
  rw [hi_int, hj_int, hzero, add_zero]

/-- Pointwise evaluation form of the Nikishin--Sorokin divided-difference expansion. -/
theorem eval_dividedDiffPoly_eq_sum_orthogonal {ν : Measure ℝ}
    (hν : MeasureTheory.HasFiniteMoments ν) {p : ℕ → ℝ[X]}
    (hdeg : ∀ j, (p j).degree = (j : WithBot ℕ))
    (horth : ∀ j k, j ≠ k → ∫ t, (p j).eval t * (p k).eval t ∂ν = 0)
    (hnorm : ∀ j, ∫ t, (p j).eval t * (p j).eval t ∂ν ≠ 0) (i : ℕ) (τ t : ℝ) :
    (dividedDiffPoly (p i) τ).eval t = ∑ j ∈ Finset.range i,
      ((p j).eval τ * (associatedOrthoPoly ν (p i)).eval τ -
        (p i).eval τ * (associatedOrthoPoly ν (p j)).eval τ) /
        (∫ s, (p j).eval s * (p j).eval s ∂ν) * (p j).eval t := by
  rw [dividedDiffPoly_eq_sum_orthogonal hν hdeg horth hnorm i τ]
  simp only [eval_finsetSum, eval_mul, eval_C]

/-- Divided-difference quotient form of the Nikishin--Sorokin expansion for `t ≠ τ`. -/
theorem sub_div_sub_eq_sum_orthogonal {ν : Measure ℝ}
    (hν : MeasureTheory.HasFiniteMoments ν) {p : ℕ → ℝ[X]}
    (hdeg : ∀ j, (p j).degree = (j : WithBot ℕ))
    (horth : ∀ j k, j ≠ k → ∫ t, (p j).eval t * (p k).eval t ∂ν = 0)
    (hnorm : ∀ j, ∫ t, (p j).eval t * (p j).eval t ∂ν ≠ 0)
    (i : ℕ) {t τ : ℝ} (htτ : t ≠ τ) :
    ((p i).eval t - (p i).eval τ) / (t - τ) = ∑ j ∈ Finset.range i,
      ((p j).eval τ * (associatedOrthoPoly ν (p i)).eval τ -
        (p i).eval τ * (associatedOrthoPoly ν (p j)).eval τ) /
        (∫ s, (p j).eval s * (p j).eval s ∂ν) * (p j).eval t := by
  rw [← eval_dividedDiffPoly_eq_div (p i) htτ]
  exact eval_dividedDiffPoly_eq_sum_orthogonal hν hdeg horth hnorm i τ t

end OrthogonalDividedDiff

/-! ### 3. Legendre Specialization and Left-Endpoint Divided Differences -/

section LegendreDividedDiff

/-- Real-coefficient classical Legendre polynomial `P_j ∈ ℝ[X]`. -/
noncomputable abbrev legendreR (j : ℕ) : ℝ[X] := (legendre j).map (algebraMap ℚ ℝ)

/-- Lebesgue measure on `ℝ` restricted to `[-1, 1]`. -/
noncomputable abbrev legendreIntervalMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)

/-- Associated Legendre polynomial of the second kind
`Q_j(X) = ∫_{-1}^1 (P_j(X) - P_j(τ)) / (X - τ) dτ`. -/
@[expose]
noncomputable def legendreSecondKindPoly (j : ℕ) : ℝ[X] :=
  associatedOrthoPoly legendreIntervalMeasure (legendreR j)

/-- Definitional formula for `Polynomial.legendreSecondKindPoly`. -/
theorem legendreSecondKindPoly_def (j : ℕ) :
    legendreSecondKindPoly j = associatedOrthoPoly legendreIntervalMeasure (legendreR j) :=
  rfl

/-- The restricted Lebesgue measure on `[-1, 1]` has finite moments. -/
theorem hasFiniteMoments_legendreIntervalMeasure :
    MeasureTheory.HasFiniteMoments legendreIntervalMeasure := by
  have hfin : IsFiniteMeasure legendreIntervalMeasure :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  exact MeasureTheory.hasFiniteMoments_of_ae_abs_le (R := 1)
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ abs_le.mpr hx)

/-- Total mass of `legendreIntervalMeasure` is `2`. -/
theorem legendreIntervalMeasure_real_univ : legendreIntervalMeasure.real Set.univ = 2 := by
  rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- Orthogonality and squared norms of `legendreR` with respect to `legendreIntervalMeasure`. -/
theorem integral_legendreR_mul (j k : ℕ) :
    ∫ t, (legendreR j).eval t * (legendreR k).eval t ∂legendreIntervalMeasure =
      if j = k then 2 / (2 * (j : ℝ) + 1) else 0 := by
  have hev : ∀ m (t : ℝ), (legendreR m).eval t = aeval t (legendre m) := fun m t ↦ by
    rw [eval_map, aeval_def]
  simp_rw [hev]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_aeval_legendre_mul]
  split_ifs with hjk <;> simp [hjk]

/-- Degree-`0` associated Legendre polynomial: `legendreSecondKindPoly 0 = 0`. -/
@[simp, grind =]
theorem legendreSecondKindPoly_zero : legendreSecondKindPoly 0 = 0 := by
  rw [legendreSecondKindPoly_def, legendreR, legendre_zero, Polynomial.map_one,
    ← C_1, associatedOrthoPoly_C]

/-- Degree-`1` associated Legendre polynomial: `legendreSecondKindPoly 1 = C 2`. -/
@[simp, grind =]
theorem legendreSecondKindPoly_one : legendreSecondKindPoly 1 = C 2 := by
  rw [legendreSecondKindPoly_def, legendreR, legendre_one, Polynomial.map_X,
    associatedOrthoPoly_X, legendreIntervalMeasure_real_univ]

/-- Homogeneous three-term recurrence for `legendreSecondKindPoly` for `1 ≤ j`:
`(j + 1) Q_{j + 1}(X) = (2j + 1) X Q_j(X) - j Q_{j - 1}(X)`. -/
theorem legendreSecondKindPoly_recurrence {j : ℕ} (hj : 1 ≤ j) :
    C ((j : ℝ) + 1) * legendreSecondKindPoly (j + 1) =
      C (2 * (j : ℝ) + 1) * X * legendreSecondKindPoly j -
        C (j : ℝ) * legendreSecondKindPoly (j - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hrec := map_legendre_mul_add_two (R := ℝ) m
  have hcast1 : ((m : ℝ) + 2) = (((m + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
  have hcast2 : (2 * (m : ℝ) + 3) = (2 * ((m + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
  have hcast3 : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast1, hcast2, hcast3, mul_assoc (C (2 * ((m + 1 : ℕ) : ℝ) + 1)) X] at hrec
  have happ := congrArg (associatedOrthoPoly legendreIntervalMeasure) hrec
  rw [associatedOrthoPoly_C_mul, associatedOrthoPoly_sub, associatedOrthoPoly_C_mul,
    associatedOrthoPoly_C_mul,
    associatedOrthoPoly_X_mul hasFiniteMoments_legendreIntervalMeasure (legendreR (m + 1))] at happ
  have hint0 : ∫ τ, (legendreR (m + 1)).eval τ ∂legendreIntervalMeasure = 0 := by
    have h0 : ∀ τ : ℝ, (legendreR (m + 1)).eval τ =
        (legendreR 0).eval τ * (legendreR (m + 1)).eval τ := fun τ ↦ by
      simp only [legendreR, legendre_zero, Polynomial.map_one, eval_one, one_mul]
    have hint_eq : ∫ τ, (legendreR (m + 1)).eval τ ∂legendreIntervalMeasure =
        ∫ τ, (legendreR 0).eval τ * (legendreR (m + 1)).eval τ ∂legendreIntervalMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall h0)
    rw [hint_eq, integral_legendreR_mul 0 (m + 1), ite_eq_right_iff.mpr (by omega)]
  rw [hint0, map_zero, add_zero, ← mul_assoc] at happ
  simpa only [legendreSecondKindPoly_def, Nat.add_sub_cancel] using happ

/-- Degree of `legendreSecondKindPoly j` for `1 ≤ j`. -/
theorem degree_legendreSecondKindPoly {j : ℕ} (hj : 1 ≤ j) :
    (legendreSecondKindPoly j).degree = ((j - 1 : ℕ) : WithBot ℕ) := by
  have hdeg : (legendreR j).natDegree = j := natDegree_map_legendre (R := ℝ) j
  have hne : legendreR j ≠ 0 := fun h0 ↦ by
    have hdeg0 : (legendreR j).degree = ⊥ := by simp [h0]
    rw [degree_map_legendre (R := ℝ) j] at hdeg0
    exact absurd hdeg0 (WithBot.natCast_ne_bot j)
  have hcoeff : (legendreR j).coeff j ≠ 0 := by
    have hlc := leadingCoeff_ne_zero.mpr hne
    rwa [leadingCoeff, hdeg] at hlc
  have hν_ne : legendreIntervalMeasure Set.univ ≠ 0 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    simp
  exact degree_associatedOrthoPoly_of_natDegree_eq hasFiniteMoments_legendreIntervalMeasure hdeg hj
    hcoeff hν_ne

/-- Left-endpoint value `(legendreSecondKindPoly 0).eval (-1) = 0`. -/
theorem eval_neg_one_legendreSecondKindPoly_zero :
    (legendreSecondKindPoly 0).eval (-1) = 0 := by
  simp

private lemma harmonic_one_real : (harmonic 1 : ℝ) = 1 := by
  rw [harmonic_succ, harmonic_zero]
  norm_num

private lemma harmonic_two_real : (harmonic 2 : ℝ) = 3 / 2 := by
  rw [harmonic_succ, harmonic_succ, harmonic_zero]
  norm_num

private lemma harmonic_three_real : (harmonic 3 : ℝ) = 11 / 6 := by
  rw [harmonic_succ, harmonic_succ, harmonic_succ, harmonic_zero]
  norm_num

private lemma eval_neg_one_legendreSecondKindPoly_all (j : ℕ) :
    (legendreSecondKindPoly j).eval (-1) = 2 * (-1 : ℝ) ^ (j - 1) * (harmonic j : ℝ) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [harmonic_zero]
  | one =>
    rw [legendreSecondKindPoly_one, eval_C, Nat.sub_self, pow_zero, mul_one, harmonic_one_real,
      mul_one]
  | more k ih0 ih1 =>
    have hrec := congrArg (eval (-1 : ℝ)) (legendreSecondKindPoly_recurrence (by omega : 1 ≤ k + 1))
    simp only [eval_mul, eval_sub, eval_C, eval_X, Nat.add_sub_cancel] at hrec
    rw [ih0, ih1] at hrec
    have hk2_ne : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    apply mul_left_cancel₀ hk2_ne
    rw [hrec]
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_self, pow_zero, mul_one, harmonic_zero, Rat.cast_zero,
        mul_zero, sub_zero, harmonic_one_real]
      rw [show (2 : ℕ) - 1 = 1 from rfl, harmonic_two_real]
      norm_num
    | succ m =>
      have hH1 : (harmonic (m + 2) : ℝ) = (harmonic (m + 1) : ℝ) + 1 / ((m : ℝ) + 2) := by
        rw [show m + 2 = (m + 1) + 1 by omega, harmonic_succ]
        push_cast; ring
      have hH2 : (harmonic (m + 3) : ℝ) =
          (harmonic (m + 1) : ℝ) + 1 / ((m : ℝ) + 2) + 1 / ((m : ℝ) + 3) := by
        rw [show m + 3 = (m + 2) + 1 by omega, harmonic_succ]
        push_cast
        rw [hH1]
        ring
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
      rw [show (m + 1 + 1 + 1 : ℕ) - 1 = m + 2 from rfl,
        show (m + 1 + 1 : ℕ) - 1 = m + 1 from rfl,
        show (m + 1 : ℕ) - 1 = m from rfl, hH1, hH2, pow_succ, pow_succ]
      push_cast
      field_simp [hm2, hm3]
      ring

/-- Left-endpoint value of `legendreSecondKindPoly j` at `-1` for `1 ≤ j`:
`(legendreSecondKindPoly j).eval (-1) = 2 * (-1) ^ (j - 1) * (harmonic j : ℝ)`. -/
theorem eval_neg_one_legendreSecondKindPoly {j : ℕ} (hj : 1 ≤ j) :
    (legendreSecondKindPoly j).eval (-1) = 2 * (-1 : ℝ) ^ (j - 1) * (harmonic j : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact eval_neg_one_legendreSecondKindPoly_all (m + 1)

/-- Harmonic-number Legendre expansion of `dividedDiffPoly (legendreR i) (-1)`:
`dividedDiffPoly (legendreR i) (-1) = ∑ j < i, -(-1) ^ (i + j) * (2 * j + 1) * (H_i - H_j) * P_j`.
-/
theorem dividedDiffPoly_legendreR_neg_one (i : ℕ) :
    dividedDiffPoly (legendreR i) (-1) = ∑ j ∈ Finset.range i,
      C (-((-1 : ℝ) ^ (i + j)) * (2 * (j : ℝ) + 1) *
        ((harmonic i : ℝ) - (harmonic j : ℝ))) * legendreR j := by
  have hdeg : ∀ j, (legendreR j).degree = (j : WithBot ℕ) := degree_map_legendre (R := ℝ)
  have horth : ∀ j k, j ≠ k →
      ∫ t, (legendreR j).eval t * (legendreR k).eval t ∂legendreIntervalMeasure = 0 :=
    fun j k hjk ↦ by
      rw [integral_legendreR_mul]
      split_ifs with h
      · exact absurd h hjk
      · rfl
  have hnorm : ∀ j,
      ∫ t, (legendreR j).eval t * (legendreR j).eval t ∂legendreIntervalMeasure ≠ 0 := fun j ↦ by
    rw [integral_legendreR_mul]
    simp only [↓reduceIte]
    positivity
  rw [dividedDiffPoly_eq_sum_orthogonal hasFiniteMoments_legendreIntervalMeasure hdeg horth hnorm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  congr 1
  have hpi : (legendreR i).eval (-1) = (-1 : ℝ) ^ i := by
    rw [eval_map, ← aeval_def, aeval_neg_one_legendre]
  have hpj : (legendreR j).eval (-1) = (-1 : ℝ) ^ j := by
    rw [eval_map, ← aeval_def, aeval_neg_one_legendre]
  have hqi : (associatedOrthoPoly legendreIntervalMeasure (legendreR i)).eval (-1) =
      2 * (-1 : ℝ) ^ (i - 1) * (harmonic i : ℝ) :=
    eval_neg_one_legendreSecondKindPoly_all i
  have hqj : (associatedOrthoPoly legendreIntervalMeasure (legendreR j)).eval (-1) =
      2 * (-1 : ℝ) ^ (j - 1) * (harmonic j : ℝ) :=
    eval_neg_one_legendreSecondKindPoly_all j
  have hnrm : ∫ t, (legendreR j).eval t * (legendreR j).eval t ∂legendreIntervalMeasure =
      2 / (2 * (j : ℝ) + 1) := by
    rw [integral_legendreR_mul]
    simp only [↓reduceIte]
  rw [hpi, hpj, hqi, hqj, hnrm]
  have hipow : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (i - 1) = -((-1 : ℝ) ^ (i + j)) := by
    rw [← pow_add, show i + j = (j + (i - 1)) + 1 by omega, pow_succ]
    ring
  have hjterm : (-1 : ℝ) ^ i * (2 * (-1 : ℝ) ^ (j - 1) * (harmonic j : ℝ)) =
      -2 * (-1 : ℝ) ^ (i + j) * (harmonic j : ℝ) := by
    cases j with
    | zero => simp [harmonic_zero]
    | succ m =>
      calc (-1 : ℝ) ^ i * (2 * (-1 : ℝ) ^ (m + 1 - 1) * (harmonic (m + 1) : ℝ))
          = 2 * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ m) * (harmonic (m + 1) : ℝ) := by
            rw [Nat.add_sub_cancel]; ring
        _ = -2 * (-1 : ℝ) ^ (i + (m + 1)) * (harmonic (m + 1) : ℝ) := by
            rw [← pow_add, show i + (m + 1) = (i + m) + 1 by omega, pow_succ]; ring
  have hnum : (-1 : ℝ) ^ j * (2 * (-1 : ℝ) ^ (i - 1) * (harmonic i : ℝ)) -
      (-1 : ℝ) ^ i * (2 * (-1 : ℝ) ^ (j - 1) * (harmonic j : ℝ)) =
      -2 * (-1 : ℝ) ^ (i + j) * ((harmonic i : ℝ) - (harmonic j : ℝ)) := by
    calc (-1 : ℝ) ^ j * (2 * (-1 : ℝ) ^ (i - 1) * (harmonic i : ℝ)) -
          (-1 : ℝ) ^ i * (2 * (-1 : ℝ) ^ (j - 1) * (harmonic j : ℝ))
        = 2 * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (i - 1)) * (harmonic i : ℝ) -
            (-1 : ℝ) ^ i * (2 * (-1 : ℝ) ^ (j - 1) * (harmonic j : ℝ)) := by ring
      _ = -2 * (-1 : ℝ) ^ (i + j) * ((harmonic i : ℝ) - (harmonic j : ℝ)) := by
            rw [hipow, hjterm]; ring
  rw [hnum]
  have hden : (2 : ℝ) / (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hden]

/-- Divided quotient form of the Legendre expansion at `-1`: for `x ≠ -1`,
`((legendreR i).eval x - (legendreR i).eval (-1)) / (x + 1) =
  ∑ j < i, -(-1) ^ (i + j) * (2 * j + 1) * (H_i - H_j) * (legendreR j).eval x`. -/
theorem eval_legendreR_sub_neg_one_div (i : ℕ) {x : ℝ} (hx : x ≠ -1) :
    ((legendreR i).eval x - (legendreR i).eval (-1)) / (x + 1) =
      ∑ j ∈ Finset.range i,
        -((-1 : ℝ) ^ (i + j)) * (2 * (j : ℝ) + 1) * ((harmonic i : ℝ) - (harmonic j : ℝ)) *
          (legendreR j).eval x := by
  have hdiv := eval_dividedDiffPoly_eq_div (legendreR i) hx
  rw [show x - (-1 : ℝ) = x + 1 by ring] at hdiv
  rw [← hdiv, dividedDiffPoly_legendreR_neg_one i]
  simp only [eval_finsetSum, eval_mul, eval_C]

/-- Concrete witness: `legendreSecondKindPoly 2 = C 3 * X`. -/
theorem legendreSecondKindPoly_two : legendreSecondKindPoly 2 = C 3 * X := by
  have hrec := legendreSecondKindPoly_recurrence (j := 1) le_rfl
  simp only [Nat.cast_one, Nat.sub_self, legendreSecondKindPoly_zero, legendreSecondKindPoly_one,
    mul_zero, sub_zero] at hrec
  have h2 : (C (2 : ℝ) * C (2⁻¹ : ℝ) : ℝ[X]) = 1 := by rw [← C_mul]; norm_num
  have hleft : C (2⁻¹ : ℝ) * (C ((1 : ℝ) + 1) * legendreSecondKindPoly (1 + 1)) =
      legendreSecondKindPoly 2 := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, ← mul_assoc, mul_comm (C (2⁻¹ : ℝ)), h2, one_mul]
  rw [← hleft, hrec]
  have h3 : C (2⁻¹ : ℝ) * (C (2 * (1 : ℝ) + 1) * X * C 2) = C 3 * X := by
    calc C (2⁻¹ : ℝ) * (C (2 * (1 : ℝ) + 1) * X * C 2)
        = (C (2 : ℝ) * C (2⁻¹ : ℝ)) * (C (2 * (1 : ℝ) + 1) * X) := by ring
      _ = C 3 * X := by rw [h2, one_mul]; norm_num
  exact h3

/-- Concrete endpoint witness: `(legendreSecondKindPoly 2).eval (-1) = -3`. -/
theorem legendreSecondKindPoly_two_eval_neg_one :
    (legendreSecondKindPoly 2).eval (-1) = -3 := by
  rw [eval_neg_one_legendreSecondKindPoly (by decide : 1 ≤ 2), harmonic_two_real]
  norm_num

/-- Concrete endpoint witness: `(legendreSecondKindPoly 3).eval (-1) = 11 / 3`. -/
theorem legendreSecondKindPoly_three_eval_neg_one :
    (legendreSecondKindPoly 3).eval (-1) = 11 / 3 := by
  rw [eval_neg_one_legendreSecondKindPoly (by decide : 1 ≤ 3), harmonic_three_real]
  norm_num

/-- Concrete divided-difference witness at `i = 2`, `τ = -1`:
`dividedDiffPoly (legendreR 2) (-1) = C (3 / 2) * legendreR 1 - C (3 / 2) * legendreR 0`. -/
theorem dividedDiffPoly_legendreR_two_neg_one :
    dividedDiffPoly (legendreR 2) (-1) =
      C (3 / 2 : ℝ) * legendreR 1 - C (3 / 2 : ℝ) * legendreR 0 := by
  rw [dividedDiffPoly_legendreR_neg_one 2, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, add_zero, harmonic_zero, Rat.cast_zero, sub_zero,
    harmonic_one_real, harmonic_two_real]
  norm_num
  ring

/-- Concrete divided-quotient witness at `i = 3`, `x = 0`, `τ = -1`:
`((legendreR 3).eval 0 - (legendreR 3).eval (-1)) / (0 + 1) = 1`. -/
theorem eval_legendreR_three_sub_neg_one_div_zero :
    ((legendreR 3).eval 0 - (legendreR 3).eval (-1)) / (0 + 1 : ℝ) = 1 := by
  rw [eval_legendreR_sub_neg_one_div 3 (by norm_num : (0 : ℝ) ≠ -1)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hP0 : (legendreR 0).eval 0 = 1 := by simp [legendreR]
  have hP1 : (legendreR 1).eval 0 = 0 := by simp [legendreR]
  have hP2 : (legendreR 2).eval 0 = -1 / 2 := by
    rw [legendreR, legendre_two, eval_map, ← aeval_def]
    simp
    norm_num
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero, harmonic_zero, Rat.cast_zero,
    sub_zero, harmonic_one_real, harmonic_two_real, harmonic_three_real, hP0, hP1, hP2]
  norm_num

/-- Sharpness witness for `eval_associatedOrthoPoly_eq_integral_div`: when `ν = Measure.dirac 0`
assigns nonzero measure to `{0}`, totalized division `(X(0) - X(τ)) / (0 - τ)` vanishes at `τ = 0`
whereas `(associatedOrthoPoly (Measure.dirac 0) X).eval 0 = 1`. -/
theorem eval_associatedOrthoPoly_dirac_ne_integral_div :
    (associatedOrthoPoly (MeasureTheory.Measure.dirac (0 : ℝ)) X).eval 0 ≠
      ∫ τ, ((X : ℝ[X]).eval 0 - (X : ℝ[X]).eval τ) / (0 - τ) ∂
        (MeasureTheory.Measure.dirac (0 : ℝ)) := by
  rw [associatedOrthoPoly_X, eval_C, integral_dirac]
  simp

end LegendreDividedDiff

end Polynomial

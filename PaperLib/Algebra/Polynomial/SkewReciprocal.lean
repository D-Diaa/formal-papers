module

public import PaperLib.Analysis.Polynomial.EulerRayleigh
public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem

/-!
# Skew-Reciprocal Polynomials, Integer Newton Power Sums, and Perron Polynomials

This module develops four reusable algebraic and analytic tools for univariate polynomials:

1. **Skew-reciprocal polynomials and the skew-Joukowsky lift**: `Polynomial.IsSkewReciprocal n P`
   encodes $P(x) = (-1)^n x^{2n} P(-x^{-1})$. We prove closure properties, unit-root duality,
   multiset pairing `(P.map f).roots.map (fun z ↦ -z⁻¹) = (P.map f).roots`, and the lift
   `Polynomial.skewReciprocalLift` satisfying $P(z) = z^n Q(z - z^{-1})$.
2. **Computable integer Newton power sums**: `Polynomial.intPowerSum` and `Polynomial.coeffPowerSum`
   / `Polynomial.coeffPowerSums` compute $p_k(P) \in \mathbb{Z}$ in $O(k \cdot \deg P)$ operations
   and agree with complex root power sums for monic $P$.
3. **Liechti–Strenner power-sum bounds**: $|p_k(P)| \le n (R^k - R^{-k})$ for odd $k$ and
   $|p_k(P)| \le n (R^k + R^{-k})$ for even $k$ when all roots lie in $\{|z| \le R\}$ ($R \ge 1$).
4. **Polynomial spectral radius and Perron polynomials**: `Polynomial.spectralRadius` and
   `Polynomial.IsPerronPoly`, with attainment, multiplicativity, IVT lower bounds, and the bridge to
   `Real.IsPerron` (`PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem`).

## Main declarations

* `Polynomial.IsSkewReciprocal`, `Polynomial.IsSkewReciprocal.roots_map_neg_inv`,
  `Polynomial.skewReciprocalLift`, `Polynomial.aeval_skewReciprocalLift`
* `Polynomial.intListDot`, `Polynomial.coeffPowerSumsRev`, `Polynomial.coeffPowerSums`,
  `Polynomial.coeffPowerSum`, `Polynomial.subLeadingCoeffs`, `Polynomial.intPowerSum`,
  `Polynomial.intPowerSum_eq_coeffPowerSum`, `Polynomial.rootPowerSum_map_intCast`,
  `Polynomial.intPowerSum_mul`, `Polynomial.intPowerSum_pow`
* `Polynomial.abs_intPowerSum_le_of_odd`, `Polynomial.abs_intPowerSum_le_of_even`,
  `Polynomial.abs_intPowerSum_lt_of_odd`, `Polynomial.abs_intPowerSum_lt_of_even`
* `Polynomial.spectralRadius`, `Polynomial.IsPerronPoly`,
  `Polynomial.IsPerronPoly.isPerron_spectralRadius`
-/

@[expose] public section

open Filter Topology
open scoped Polynomial

namespace Polynomial

/-! ### Section 1: Skew-reciprocal (antisymplectic) polynomials and skew-Joukowsky lift -/

section SkewReciprocal

variable {R : Type*} [CommRing R]

/-- A polynomial `P : R[X]` over a commutative ring `R` is *skew-reciprocal* (antisymplectic) of
half-degree `n` if `P.natDegree ≤ 2 * n` and `P.coeff (2 * n - k) = (-1) ^ (n + k) * P.coeff k`
for all `k ≤ 2 * n`, corresponding to $P(x) = (-1)^n x^{2n} P(-x^{-1})$. -/
def IsSkewReciprocal (n : ℕ) (P : R[X]) : Prop :=
  P.natDegree ≤ 2 * n ∧ ∀ k ≤ 2 * n, P.coeff (2 * n - k) = (-1 : R) ^ (n + k) * P.coeff k

/-- Definitional unfolding of `Polynomial.IsSkewReciprocal`. -/
theorem isSkewReciprocal_def (n : ℕ) (P : R[X]) :
    P.IsSkewReciprocal n ↔
      P.natDegree ≤ 2 * n ∧ ∀ k ≤ 2 * n, P.coeff (2 * n - k) = (-1 : R) ^ (n + k) * P.coeff k :=
  Iff.rfl

/-- Coefficient-pairing characterization of `Polynomial.IsSkewReciprocal`. -/
@[simp, grind =]
theorem isSkewReciprocal_iff {n : ℕ} {P : R[X]} :
    P.IsSkewReciprocal n ↔
      P.natDegree ≤ 2 * n ∧ ∀ k ≤ 2 * n, P.coeff (2 * n - k) = (-1 : R) ^ (n + k) * P.coeff k :=
  Iff.rfl

/-- A skew-reciprocal polynomial of half-degree `n` has degree at most `2 * n`. -/
theorem IsSkewReciprocal.natDegree_le {n : ℕ} {P : R[X]} (hP : P.IsSkewReciprocal n) :
    P.natDegree ≤ 2 * n := hP.1

/-- Coefficient pairing for a skew-reciprocal polynomial of half-degree `n`. -/
theorem IsSkewReciprocal.coeff_sub {n : ℕ} {P : R[X]} (hP : P.IsSkewReciprocal n) {k : ℕ}
    (hk : k ≤ 2 * n) : P.coeff (2 * n - k) = (-1 : R) ^ (n + k) * P.coeff k := hP.2 k hk

/-- The zero polynomial is skew-reciprocal of any half-degree `n`. -/
theorem isSkewReciprocal_zero (n : ℕ) : (0 : R[X]).IsSkewReciprocal n :=
  ⟨Nat.zero_le _, fun _ _ ↦ by simp⟩

/-- Every constant polynomial `C a : R[X]` is skew-reciprocal of half-degree `0`. -/
theorem isSkewReciprocal_C (a : R) : (C a : R[X]).IsSkewReciprocal 0 :=
  ⟨by simp, fun k hk ↦ by obtain rfl : k = 0 := by omega
                          simp⟩

/-- The unit polynomial `1 : R[X]` is skew-reciprocal of half-degree `0`. -/
theorem isSkewReciprocal_one : (1 : R[X]).IsSkewReciprocal 0 := by
  rw [← C_1]; exact isSkewReciprocal_C 1

/-- The quadratic polynomial `X ^ 2 - 1 : R[X]` is skew-reciprocal of half-degree `1`. -/
theorem isSkewReciprocal_X_sq_sub_one : (X ^ 2 - 1 : R[X]).IsSkewReciprocal 1 := by
  refine ⟨by compute_degree!, fun k hk ↦ ?_⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    simp [coeff_X_pow, coeff_one]; ring

/-- The golden-ratio polynomial `X ^ 2 - X - 1 : R[X]` is skew-reciprocal of half-degree `1`. -/
theorem isSkewReciprocal_X_sq_sub_X_sub_one : (X ^ 2 - X - 1 : R[X]).IsSkewReciprocal 1 := by
  refine ⟨by compute_degree!, fun k hk ↦ ?_⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    simp [coeff_X_pow, coeff_X, coeff_one]; ring

/-- Skew-reciprocal polynomials of the same half-degree `n` are closed under addition. -/
theorem IsSkewReciprocal.add {n : ℕ} {P Q : R[X]} (hP : P.IsSkewReciprocal n)
    (hQ : Q.IsSkewReciprocal n) : (P + Q).IsSkewReciprocal n :=
  ⟨(natDegree_add_le P Q).trans (max_le hP.1 hQ.1), fun k hk ↦ by
    rw [coeff_add, coeff_add, hP.coeff_sub hk, hQ.coeff_sub hk, mul_add]⟩

/-- Skew-reciprocal polynomials of half-degree `n` are closed under negation. -/
theorem IsSkewReciprocal.neg {n : ℕ} {P : R[X]} (hP : P.IsSkewReciprocal n) :
    (-P).IsSkewReciprocal n :=
  ⟨by rw [natDegree_neg]; exact hP.1, fun k hk ↦ by
    rw [coeff_neg, coeff_neg, hP.coeff_sub hk, mul_neg]⟩

/-- Skew-reciprocal polynomials of the same half-degree `n` are closed under subtraction. -/
theorem IsSkewReciprocal.sub {n : ℕ} {P Q : R[X]} (hP : P.IsSkewReciprocal n)
    (hQ : Q.IsSkewReciprocal n) : (P - Q).IsSkewReciprocal n := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

/-- Skew-reciprocal polynomials of half-degree `n` are closed under `C c *`. -/
theorem IsSkewReciprocal.C_mul {n : ℕ} {P : R[X]} (hP : P.IsSkewReciprocal n) (c : R) :
    (C c * P).IsSkewReciprocal n :=
  ⟨(natDegree_C_mul_le c P).trans hP.1, fun k hk ↦ by
    rw [coeff_C_mul, coeff_C_mul, hP.coeff_sub hk]; ring⟩

/-- Multiplying a half-degree-`n` skew-reciprocal polynomial by `X` yields a half-degree-`n + 1`
skew-reciprocal polynomial. -/
theorem IsSkewReciprocal.X_mul {n : ℕ} {P : R[X]} (hP : P.IsSkewReciprocal n) :
    (X * P).IsSkewReciprocal (n + 1) := by
  refine ⟨natDegree_mul_le.trans (by have := hP.1; have := natDegree_X_le (R := R); omega),
    fun k hk ↦ ?_⟩
  rcases k with _ | k
  · rw [Nat.sub_zero, mul_comm, coeff_mul_X_zero, mul_zero,
      show 2 * (n + 1) = (2 * n + 1) + 1 by omega, coeff_mul_X,
      coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega)]
  · by_cases hk' : k ≤ 2 * n
    · rw [show 2 * (n + 1) - (k + 1) = (2 * n - k) + 1 by omega, mul_comm, coeff_mul_X,
        coeff_mul_X, hP.coeff_sub hk', show n + 1 + (k + 1) = (n + k) + 2 by omega, pow_add]
      ring
    · obtain rfl : k = 2 * n + 1 := by omega
      rw [show 2 * (n + 1) - (2 * n + 1 + 1) = 0 by omega, mul_comm, coeff_mul_X_zero, coeff_mul_X,
        coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega), mul_zero]

private lemma coeff_mul_eq_double_sum {m n : ℕ} {P Q : R[X]} (hP : P.natDegree ≤ m)
    (hQ : Q.natDegree ≤ n) (r : ℕ) :
    (P * Q).coeff r =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
        if i + j = r then P.coeff i * Q.coeff j else 0 := by
  have hPsum := P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hP)
  have hQsum := Q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hQ)
  conv_lhs => rw [hPsum, hQsum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  change (lcoeff R r) _ = _
  simp_rw [map_sum, lcoeff_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : C (P.coeff i) * X ^ i * (C (Q.coeff j) * X ^ j) =
      C (P.coeff i * Q.coeff j) * X ^ (i + j) := by rw [map_mul, pow_add]; ring
  rw [hterm, coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1

/-- The product of skew-reciprocal polynomials of half-degrees `m` and `n` is skew-reciprocal of
half-degree `m + n`. -/
theorem IsSkewReciprocal.mul {m n : ℕ} {P Q : R[X]} (hP : P.IsSkewReciprocal m)
    (hQ : Q.IsSkewReciprocal n) : (P * Q).IsSkewReciprocal (m + n) := by
  refine ⟨natDegree_mul_le.trans (by have := hP.1; have := hQ.1; omega), fun k hk ↦ ?_⟩
  rw [coeff_mul_eq_double_sum hP.1 hQ.1 (2 * (m + n) - k),
    coeff_mul_eq_double_sum hP.1 hQ.1 k, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Nat.add_sub_cancel]
  have hcond : (2 * m - i) + (2 * n - j) = 2 * (m + n) - k ↔ i + j = k := by omega
  by_cases hij : i + j = k
  · rw [ite_eq_left (hcond.mpr hij), ite_eq_left hij, hP.coeff_sub hi', hQ.coeff_sub hj', ← hij,
      show m + n + (i + j) = (m + i) + (n + j) by omega, pow_add]; ring
  · rw [ite_eq_right (mt hcond.mp hij), ite_eq_right hij, mul_zero]

/-- Any natural power `P ^ k` of a half-degree-`n` skew-reciprocal polynomial is skew-reciprocal of
half-degree `k * n`. -/
theorem IsSkewReciprocal.pow {n : ℕ} {P : R[X]} (hP : P.IsSkewReciprocal n) (k : ℕ) :
    (P ^ k).IsSkewReciprocal (k * n) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact isSkewReciprocal_one
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hP

/-- The quartic polynomial `(X ^ 2 + 1) ^ 2 : R[X]` is skew-reciprocal of half-degree `2`. -/
theorem isSkewReciprocal_X_sq_add_one_sq : ((X ^ 2 + 1) ^ 2 : R[X]).IsSkewReciprocal 2 := by
  have hexp : ((X ^ 2 + 1) ^ 2 : R[X]) = X ^ 4 + C 2 * X ^ 2 + 1 := by rw [map_ofNat]; ring
  rw [hexp]
  refine ⟨by compute_degree!, fun k hk ↦ ?_⟩
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl <;> simp [coeff_X_pow, coeff_one] <;> ring

/-- Skew-reciprocity is preserved by coefficientwise application of any ring homomorphism. -/
theorem IsSkewReciprocal.map {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ} {P : R[X]}
    (hP : P.IsSkewReciprocal n) : (P.map f).IsSkewReciprocal n :=
  ⟨natDegree_map_le.trans hP.1, fun k hk ↦ by
    rw [coeff_map, coeff_map, hP.coeff_sub hk, map_mul, map_pow, map_neg, map_one]⟩

/-- The constant coefficient of a half-degree-`n` skew-reciprocal polynomial satisfies
`P.coeff 0 = (-1) ^ n * P.coeff (2 * n)`. -/
theorem IsSkewReciprocal.coeff_zero_eq {n : ℕ} {P : R[X]} (hP : P.IsSkewReciprocal n) :
    P.coeff 0 = (-1 : R) ^ n * P.coeff (2 * n) := by
  have h := hP.coeff_sub (k := 2 * n) le_rfl
  rw [Nat.sub_self, pow_add, pow_mul, neg_one_sq, one_pow, mul_one] at h
  exact h

/-- A monic skew-reciprocal polynomial of degree `2 * n` has constant coefficient `(-1) ^ n`. -/
theorem IsSkewReciprocal.coeff_zero_eq_neg_one_pow {n : ℕ} {P : R[X]} (hP : P.IsSkewReciprocal n)
    (hm : P.Monic) (hdeg : P.natDegree = 2 * n) : P.coeff 0 = (-1 : R) ^ n := by
  rw [hP.coeff_zero_eq, ← hdeg, hm.coeff_natDegree, mul_one]

/-- A skew-reciprocal polynomial of half-degree `n` with nonzero constant coefficient has exact
degree `2 * n`. -/
theorem IsSkewReciprocal.natDegree_eq_two_mul_of_coeff_zero_ne_zero {n : ℕ} {P : R[X]}
    (hP : P.IsSkewReciprocal n) (h0 : P.coeff 0 ≠ 0) : P.natDegree = 2 * n :=
  le_antisymm hP.1
    (le_natDegree_of_ne_zero fun hz ↦ h0 (by rw [hP.coeff_zero_eq, hz, mul_zero]))

/-- A skew-reciprocal polynomial of half-degree `n` with unit constant term over a nontrivial
commutative ring has exact degree `2 * n`. -/
theorem IsSkewReciprocal.natDegree_eq_two_mul_of_isUnit_coeff_zero [Nontrivial R] {n : ℕ} {P : R[X]}
    (hP : P.IsSkewReciprocal n) (h0 : IsUnit (P.coeff 0)) : P.natDegree = 2 * n :=
  hP.natDegree_eq_two_mul_of_coeff_zero_ne_zero h0.ne_zero

/-- A nonzero half-degree-`n` skew-reciprocal polynomial has degree `2 * n` if and only if its
constant coefficient is nonzero. -/
theorem IsSkewReciprocal.natDegree_eq_two_mul_iff {n : ℕ} {P : R[X]} (hP : P.IsSkewReciprocal n)
    (hP0 : P ≠ 0) : P.natDegree = 2 * n ↔ P.coeff 0 ≠ 0 := by
  refine ⟨fun hdeg h0 ↦ ?_, hP.natDegree_eq_two_mul_of_coeff_zero_ne_zero⟩
  have hlc : P.coeff (2 * n) ≠ 0 := hdeg ▸ leadingCoeff_ne_zero.mpr hP0
  have hmul := congrArg ((-1 : R) ^ n * ·) hP.coeff_zero_eq
  rw [h0, mul_zero, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul] at hmul
  exact hlc hmul.symm

/-- A monic skew-reciprocal polynomial of degree `2 * n` over a nontrivial commutative ring does not
vanish at `0`. -/
theorem IsSkewReciprocal.eval_zero_ne_zero [Nontrivial R] {n : ℕ} {P : R[X]}
    (hP : P.IsSkewReciprocal n) (hm : P.Monic) (hdeg : P.natDegree = 2 * n) : P.eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero, hP.coeff_zero_eq_neg_one_pow hm hdeg]
  exact fun hz ↦ one_ne_zero (α := R) <| by
    calc (1 : R) = ((-1 : R) ^ 2) ^ n := by rw [neg_one_sq, one_pow]
      _ = (-1 : R) ^ n * (-1 : R) ^ n := by rw [← pow_mul, mul_comm, pow_mul, sq]
      _ = 0 := by rw [hz, mul_zero]

/-- Over any nontrivial commutative ring `R`, `X : R[X]` is skew-reciprocal of half-degree `n` if
and only if `n = 1` (since $X = (-1)^1 X^2 (-X^{-1})$). In particular, for `n ≠ 1`, `X` is not
skew-reciprocal of half-degree `n`. -/
theorem not_isSkewReciprocal_X_of_ne_one [Nontrivial R] {n : ℕ} (hn : n ≠ 1) :
    ¬ (X : R[X]).IsSkewReciprocal n := by
  intro h; rcases n with _ | _ | n
  · have := h.1; rw [natDegree_X] at this; omega
  · exact hn rfl
  · have h1 := h.coeff_sub (k := 1) (by omega)
    rw [coeff_X_one, mul_one, coeff_X, ite_eq_right (by omega)] at h1
    have hpow := congrArg ((-1 : R) ^ (n + 2 + 1) * ·) h1
    rw [mul_zero, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow] at hpow
    exact one_ne_zero hpow.symm

/-- Non-tautology witness: over any nontrivial commutative ring `R`, `X + 1` is not skew-reciprocal
of any half-degree `n`. -/
theorem not_isSkewReciprocal_X_add_one [Nontrivial R] (n : ℕ) :
    ¬ (X + 1 : R[X]).IsSkewReciprocal n := by
  intro h; have hdeg : (X + 1 : R[X]).natDegree = 1 := by compute_degree!
  rcases n with _ | n
  · have := h.1; omega
  · have h0 := h.coeff_zero_eq
    rw [show (X + 1 : R[X]).coeff 0 = 1 by simp,
      coeff_eq_zero_of_natDegree_lt (by omega), mul_zero] at h0
    exact one_ne_zero h0

/-- Non-vacuity witness: over any nontrivial commutative ring `R`, `X ^ 2 - 1` is a positive-degree
skew-reciprocal polynomial. -/
theorem exists_isSkewReciprocal_of_nontrivial [Nontrivial R] :
    ∃ P : R[X], 0 < P.natDegree ∧ P.IsSkewReciprocal 1 :=
  ⟨X ^ 2 - 1, by rw [show (X ^ 2 - 1 : R[X]).natDegree = 2 by compute_degree!]; omega,
    isSkewReciprocal_X_sq_sub_one⟩

/-- Non-tautology witness: over any nontrivial commutative ring `R`, `X + 1` is not skew-reciprocal
of any half-degree. -/
theorem exists_not_isSkewReciprocal_of_nontrivial [Nontrivial R] :
    ∃ P : R[X], ∀ n : ℕ, ¬ P.IsSkewReciprocal n :=
  ⟨X + 1, not_isSkewReciprocal_X_add_one⟩

/-- Functional equation for a skew-reciprocal polynomial `P : R[X]` in any field `R`-algebra `K`:
for `z ≠ 0`, `z ^ (2 * n) * aeval (-z⁻¹) P = (-1) ^ n * aeval z P`. -/
theorem IsSkewReciprocal.pow_mul_aeval_neg_inv {K : Type*} [Field K] [Algebra R K] {n : ℕ}
    {P : R[X]} (hP : P.IsSkewReciprocal n) {z : K} (hz : z ≠ 0) :
    z ^ (2 * n) * aeval (-z⁻¹) P = (-1 : K) ^ n * aeval z P := by
  have hlt : P.natDegree < 2 * n + 1 := Nat.lt_succ_of_le hP.1
  rw [aeval_eq_sum_range' hlt, aeval_eq_sum_range' hlt, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Nat.add_sub_cancel, Algebra.smul_def]
  rw [hP.coeff_sub hk', map_mul, map_pow, map_neg, map_one, neg_eq_neg_one_mul z⁻¹, mul_pow,
    inv_pow]
  have hpow : z ^ (2 * n) * (z ^ (2 * n - k))⁻¹ = z ^ k := by
    calc z ^ (2 * n) * (z ^ (2 * n - k))⁻¹
        = z ^ k * (z ^ (2 * n - k) * (z ^ (2 * n - k))⁻¹) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk']
      _ = z ^ k := by rw [mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one]
  have hsign : (-1 : K) ^ (n + k) * (-1 : K) ^ (2 * n - k) = (-1 : K) ^ n := by
    rw [← pow_add, show n + k + (2 * n - k) = n + 2 * n by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, mul_one]
  calc z ^ (2 * n) * (((-1 : K) ^ (n + k) * algebraMap R K (P.coeff k)) *
        ((-1 : K) ^ (2 * n - k) * (z ^ (2 * n - k))⁻¹))
      = ((-1 : K) ^ (n + k) * (-1 : K) ^ (2 * n - k)) * algebraMap R K (P.coeff k) *
        (z ^ (2 * n) * (z ^ (2 * n - k))⁻¹) := by ring
    _ = (-1 : K) ^ n * (algebraMap R K (P.coeff k) * z ^ k) := by rw [hsign, hpow]; ring

/-- Root duality for a skew-reciprocal polynomial over any field `R`-algebra `K`: for `z ≠ 0`,
`z` is a root of `P` if and only if `-z⁻¹` is a root of `P`. -/
theorem IsSkewReciprocal.aeval_neg_inv_eq_zero_iff {K : Type*} [Field K] [Algebra R K] {n : ℕ}
    {P : R[X]} (hP : P.IsSkewReciprocal n) {z : K} (hz : z ≠ 0) :
    aeval z P = 0 ↔ aeval (-z⁻¹) P = 0 := by
  have hfn := hP.pow_mul_aeval_neg_inv hz
  refine ⟨fun h0 ↦ (mul_eq_zero.mp (by rw [h0, mul_zero] at hfn; exact hfn)).resolve_left
    (pow_ne_zero _ hz), fun h0 ↦
      (mul_eq_zero.mp (by rw [h0, mul_zero] at hfn; exact hfn.symm)).resolve_left
        (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))⟩

private lemma coeff_comp_neg_X {K : Type*} [Field K] (Q : K[X]) (k : ℕ) :
    (Q.comp (-X)).coeff k = (-1 : K) ^ k * Q.coeff k := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial n a =>
    rw [monomial_comp, neg_eq_neg_one_mul, mul_pow, ← C_1, ← map_neg, ← map_pow, ← mul_assoc,
      ← map_mul, coeff_C_mul_X_pow, coeff_monomial]
    split_ifs with h1 <;> simp_all; ring

private lemma reflect_comp_neg_X_eq {K : Type*} [Field K] {n : ℕ} {Q : K[X]}
    (hQ : Q.IsSkewReciprocal n) :
    (Q.comp (-X)).reflect (2 * n) = C ((-1 : K) ^ n) * Q := by
  ext k
  by_cases hk : k ≤ 2 * n
  · rw [coeff_reflect, revAt_le hk, coeff_comp_neg_X, hQ.coeff_sub hk, coeff_C_mul, ← mul_assoc,
      ← pow_add, show 2 * n - k + (n + k) = n + 2 * n by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, mul_one]
  · rw [not_le] at hk
    have hdegc : (Q.comp (-X)).natDegree ≤ 2 * n := by
      calc (Q.comp (-X)).natDegree ≤ Q.natDegree * (-X : K[X]).natDegree := natDegree_comp_le
        _ ≤ 2 * n * 1 := by rw [natDegree_neg, natDegree_X]; exact Nat.mul_le_mul_right 1 hQ.1
        _ = 2 * n := Nat.mul_one _
    rw [coeff_reflect, revAt_eq_self_of_lt hk, coeff_eq_zero_of_natDegree_lt (hdegc.trans_lt hk),
      coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hQ.1.trans_lt hk), mul_zero]

private lemma reflect_multiset_prod_neg_X_sub_C {K : Type*} [Field K] (M : Multiset K)
    (hM0 : (0 : K) ∉ M) :
    ((M.map fun a ↦ -(X + C a)).prod).reflect M.card =
      C ((M.map fun a ↦ -a).prod) * (M.map fun a ↦ X - C (-a⁻¹)).prod := by
  induction M using Multiset.induction_on with
  | empty => simp [reflect_one]
  | cons a s ih =>
    have ha0 : a ≠ 0 := fun h ↦ hM0 (h ▸ Multiset.mem_cons_self a s)
    have hs0 : (0 : K) ∉ s := fun h ↦ hM0 (Multiset.mem_cons_of_mem h)
    have hlin_deg : (-(X + C a)).natDegree ≤ 1 := by
      rw [natDegree_neg]; exact (natDegree_X_add_C a).le
    have hprod_deg : ((s.map fun b ↦ -(X + C b)).prod).natDegree ≤ s.card := by
      clear ih hM0 hs0
      induction s using Multiset.induction_on with
      | empty => simp
      | cons b t iht =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
        have hb : (-(X + C b)).natDegree ≤ 1 := by
          rw [natDegree_neg]; exact (natDegree_X_add_C b).le
        exact natDegree_mul_le.trans (by omega)
    have hlin_ref : (-(X + C a)).reflect 1 = C (-a) * (X - C (-a⁻¹)) := by
      ext k
      have hk_cases : k = 0 ∨ k = 1 ∨ 1 < k := by omega
      rcases hk_cases with rfl | rfl | hk
      · simp [mul_inv_cancel₀ ha0]
      · simp [coeff_one]
      · rw [coeff_reflect, revAt_eq_self_of_lt hk,
          coeff_eq_zero_of_natDegree_lt (hlin_deg.trans_lt hk), coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X_sub_C]; exact hk), mul_zero]
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [add_comm, reflect_mul _ _ hlin_deg hprod_deg, hlin_ref, ih hs0, map_mul]; ring

/-- Multiset root pairing for a monic skew-reciprocal polynomial `P : R[X]` of degree `2 * n` whose
image under `f : R →+* K` splits over a field `K`: `z ↦ -z⁻¹` preserves `(P.map f).roots` with
exact multiplicities. -/
theorem IsSkewReciprocal.roots_map_neg_inv {K : Type*} [Field K] (f : R →+* K) {n : ℕ} {P : R[X]}
    (hP : P.IsSkewReciprocal n) (hm : P.Monic) (hdeg : P.natDegree = 2 * n)
    (hs : (P.map f).Splits) :
    (P.map f).roots.map (fun z : K ↦ -z⁻¹) = (P.map f).roots := by
  set Q : K[X] := P.map f
  have hQskew : Q.IsSkewReciprocal n := hP.map f
  have hQm : Q.Monic := hm.map f
  have hQdeg : Q.natDegree = 2 * n := by rw [hm.natDegree_map f, hdeg]
  have hcard : Q.roots.card = 2 * n := by rw [← hs.natDegree_eq_card_roots, hQdeg]
  have hQprod : Q = (Q.roots.map fun a ↦ X - C a).prod := hs.eq_prod_roots_of_monic hQm
  have h0not : (0 : K) ∉ Q.roots := by
    rw [mem_roots hQm.ne_zero, IsRoot.def]; exact hQskew.eval_zero_ne_zero hQm hQdeg
  have hcomp : Q.comp (-X) = (Q.roots.map fun a ↦ -(X + C a)).prod := by
    conv_lhs => rw [hQprod]
    rw [multiset_prod_comp, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ ?_)
    simp only [Function.comp_apply, sub_comp, X_comp, C_comp]; ring
  have hprod0 : (Q.roots.map fun a ↦ -a).prod = (-1 : K) ^ n := by
    have hev := congrArg (eval 0) hQprod
    rw [← coeff_zero_eq_eval_zero, hQskew.coeff_zero_eq_neg_one_pow hQm hQdeg,
      eval_multiset_prod, Multiset.map_map] at hev
    simpa [Function.comp_def] using hev.symm
  have href := reflect_comp_neg_X_eq hQskew
  rw [hcomp, ← hcard, reflect_multiset_prod_neg_X_sub_C Q.roots h0not, hprod0] at href
  have hQeq : (Q.roots.map fun a ↦ X - C (-a⁻¹)).prod = Q := by
    have hmul := congrArg (C ((-1 : K) ^ n) * ·) href
    simp only [← mul_assoc, ← map_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
      map_one, one_mul] at hmul
    exact hmul
  have hroots := congrArg roots hQeq
  rw [show (Q.roots.map fun a ↦ X - C (-a⁻¹)) =
      ((Q.roots.map fun z : K ↦ -z⁻¹).map fun a ↦ X - C a) by rw [Multiset.map_map]; rfl,
    roots_multiset_prod_X_sub_C] at hroots
  exact hroots

/-! #### Skew-Joukowsky lift -/

/-- The order-`n` skew-Joukowsky lift of `Q : R[X]`, defined by
$\widetilde{\mathcal{L}}_n(Q)(X) = \sum_{j = 0}^n Q_j X^{n - j} (X^2 - 1)^j$, satisfying
$\widetilde{\mathcal{L}}_n(Q)(z) = z^n Q(z - z^{-1})$ for nonzero $z$. -/
noncomputable def skewReciprocalLift (n : ℕ) (Q : R[X]) : R[X] :=
  ∑ j ∈ Finset.range (n + 1), C (Q.coeff j) * X ^ (n - j) * (X ^ 2 - 1) ^ j

/-- Definitional unfolding of `Polynomial.skewReciprocalLift`. -/
theorem skewReciprocalLift_def (n : ℕ) (Q : R[X]) :
    skewReciprocalLift n Q =
      ∑ j ∈ Finset.range (n + 1), C (Q.coeff j) * X ^ (n - j) * (X ^ 2 - 1) ^ j := rfl

/-- At `n = 0`, `skewReciprocalLift 0 Q = C (Q.coeff 0)`. -/
@[simp, grind =]
theorem skewReciprocalLift_zero (Q : R[X]) : skewReciprocalLift 0 Q = C (Q.coeff 0) := by
  simp [skewReciprocalLift]

/-- Step recurrence for `Polynomial.skewReciprocalLift`. -/
theorem skewReciprocalLift_succ (n : ℕ) (Q : R[X]) :
    skewReciprocalLift (n + 1) Q =
      X * skewReciprocalLift n Q + C (Q.coeff (n + 1)) * (X ^ 2 - 1) ^ (n + 1) := by
  rw [skewReciprocalLift, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    skewReciprocalLift, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]; ring

/-- `skewReciprocalLift n Q` is always skew-reciprocal of half-degree `n`. -/
theorem isSkewReciprocal_skewReciprocalLift (n : ℕ) (Q : R[X]) :
    (skewReciprocalLift n Q).IsSkewReciprocal n := by
  induction n with
  | zero => rw [skewReciprocalLift_zero]; exact isSkewReciprocal_C _
  | succ n ih =>
    rw [skewReciprocalLift_succ]
    refine ih.X_mul.add ?_
    have hpow := (isSkewReciprocal_X_sq_sub_one (R := R)).pow (n + 1)
    rw [mul_one] at hpow; exact hpow.C_mul _

/-- Degree upper bound `(skewReciprocalLift n Q).natDegree ≤ 2 * n`. -/
theorem natDegree_skewReciprocalLift_le (n : ℕ) (Q : R[X]) :
    (skewReciprocalLift n Q).natDegree ≤ 2 * n :=
  (isSkewReciprocal_skewReciprocalLift n Q).natDegree_le

/-- The degree-`2 * n` coefficient of `skewReciprocalLift n Q` equals `Q.coeff n`. -/
@[simp, grind =]
theorem coeff_two_mul_skewReciprocalLift (n : ℕ) (Q : R[X]) :
    (skewReciprocalLift n Q).coeff (2 * n) = Q.coeff n := by
  induction n with
  | zero => simp
  | succ n _ =>
    rw [skewReciprocalLift_succ, coeff_add]
    have hlt : (X * skewReciprocalLift n Q).natDegree < 2 * (n + 1) :=
      natDegree_mul_le.trans_lt
        (by have := natDegree_skewReciprocalLift_le n Q; have := natDegree_X_le (R := R); omega)
    rw [coeff_eq_zero_of_natDegree_lt hlt, zero_add, coeff_C_mul]
    have hmon1 : (X ^ 2 - 1 : R[X]).Monic := monic_X_pow_sub_C 1 (by omega)
    have hmon : ((X ^ 2 - 1 : R[X]) ^ (n + 1)).Monic := hmon1.pow (n + 1)
    nontriviality R
    have hdeg : ((X ^ 2 - 1 : R[X]) ^ (n + 1)).natDegree = 2 * (n + 1) := by
      rw [hmon1.natDegree_pow, show (X ^ 2 - 1 : R[X]).natDegree = 2 by compute_degree!, mul_comm]
    rw [← hdeg, hmon.coeff_natDegree, mul_one]

/-- If `Q.coeff n ≠ 0`, then `(skewReciprocalLift n Q).natDegree = 2 * n`. -/
theorem natDegree_skewReciprocalLift {n : ℕ} {Q : R[X]} (hQ : Q.coeff n ≠ 0) :
    (skewReciprocalLift n Q).natDegree = 2 * n :=
  le_antisymm (natDegree_skewReciprocalLift_le n Q)
    (le_natDegree_of_ne_zero (by rw [coeff_two_mul_skewReciprocalLift]; exact hQ))

/-- If `Q` is monic of degree `n`, then `skewReciprocalLift n Q` is monic. -/
theorem monic_skewReciprocalLift {n : ℕ} {Q : R[X]} (hQm : Q.Monic) (hQdeg : Q.natDegree = n) :
    (skewReciprocalLift n Q).Monic := by
  nontriviality R
  have hcn : Q.coeff n = 1 := hQdeg ▸ hQm.coeff_natDegree
  rw [Monic, leadingCoeff, natDegree_skewReciprocalLift (hcn.symm ▸ one_ne_zero),
    coeff_two_mul_skewReciprocalLift, hcn]

/-- Evaluation identity for `skewReciprocalLift` in any field `R`-algebra `K`: if `Q.natDegree ≤ n`
and `z ≠ 0`, then `aeval z (skewReciprocalLift n Q) = z ^ n * aeval (z - z⁻¹) Q`. -/
theorem aeval_skewReciprocalLift {K : Type*} [Field K] [Algebra R K] {n : ℕ} {Q : R[X]}
    (hQ : Q.natDegree ≤ n) {z : K} (hz : z ≠ 0) :
    aeval z (skewReciprocalLift n Q) = z ^ n * aeval (z - z⁻¹) Q := by
  rw [skewReciprocalLift, map_sum, aeval_eq_sum_range' (Nat.lt_succ_of_le hQ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [map_mul, map_pow, map_sub, map_one, aeval_C, aeval_X, Algebra.smul_def]
  rw [show z ^ 2 - 1 = z * (z - z⁻¹) by rw [mul_sub, sq, mul_inv_cancel₀ hz], mul_pow]
  calc algebraMap R K (Q.coeff j) * z ^ (n - j) * (z ^ j * (z - z⁻¹) ^ j)
      = (z ^ (n - j) * z ^ j) * (algebraMap R K (Q.coeff j) * (z - z⁻¹) ^ j) := by ring
    _ = z ^ n * (algebraMap R K (Q.coeff j) * (z - z⁻¹) ^ j) := by
      rw [← pow_add, Nat.sub_add_cancel hj']

/-- Evaluation identity for `skewReciprocalLift` over a field `K`. -/
theorem eval_skewReciprocalLift {K : Type*} [Field K] {n : ℕ} {Q : K[X]} (hQ : Q.natDegree ≤ n)
    {z : K} (hz : z ≠ 0) :
    eval z (skewReciprocalLift n Q) = z ^ n * eval (z - z⁻¹) Q := by
  simpa [aeval_def, eval₂_id] using aeval_skewReciprocalLift (R := K) (K := K) hQ hz

end SkewReciprocal

/-! ### Section 2: Computable integer Newton power sums -/

section IntPowerSum

/-- Tail-recursive truncated dot product of two integer lists. -/
def intListDot : List ℤ → List ℤ → ℤ → ℤ
  | a :: as, b :: bs, acc => intListDot as bs (acc + a * b)
  | _, _, acc => acc

/-- Evaluation of `Polynomial.intListDot` when the first list is empty. -/
@[simp, grind =] theorem intListDot_nil_left (bs : List ℤ) (acc : ℤ) :
    intListDot [] bs acc = acc := rfl

/-- Evaluation of `Polynomial.intListDot` when the second list is empty. -/
@[simp, grind =] theorem intListDot_nil_right (as : List ℤ) (acc : ℤ) :
    intListDot as [] acc = acc := by cases as <;> rfl

/-- Evaluation of `Polynomial.intListDot` on two nonempty lists. -/
@[simp, grind =] theorem intListDot_cons (a : ℤ) (as : List ℤ) (b : ℤ) (bs : List ℤ) (acc : ℤ) :
    intListDot (a :: as) (b :: bs) acc = intListDot as bs (acc + a * b) := rfl

private lemma intListDot_eq_add_sum (as bs : List ℤ) (acc : ℤ) :
    intListDot as bs acc =
      acc + ∑ j ∈ Finset.range (min as.length bs.length), as.getD j 0 * bs.getD j 0 := by
  induction as generalizing bs acc with
  | nil => simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      have hmin : min (as.length + 1) (bs.length + 1) = min as.length bs.length + 1 := by omega
      rw [intListDot_cons, ih, List.length_cons, List.length_cons, hmin, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]; ring

/-- Reversed list `[p_N, p_{N - 1}, ..., p_1]` of the first `N` Newton power sums determined by
the sub-leading coefficient list `cs = [a_{d - 1}, a_{d - 2}, ..., a_0]` of a monic polynomial. -/
def coeffPowerSumsRev (cs : List ℤ) : ℕ → List ℤ
  | 0 => []
  | k + 1 =>
    let prev := coeffPowerSumsRev cs k
    (-((k + 1 : ℕ) : ℤ) * cs.getD k 0 - intListDot cs prev 0) :: prev

/-- Evaluation of `Polynomial.coeffPowerSumsRev` at `0`. -/
@[simp, grind =] theorem coeffPowerSumsRev_zero (cs : List ℤ) :
    coeffPowerSumsRev cs 0 = [] := rfl

/-- Step equation for `Polynomial.coeffPowerSumsRev`. -/
theorem coeffPowerSumsRev_succ (cs : List ℤ) (k : ℕ) :
    coeffPowerSumsRev cs (k + 1) =
      (-((k + 1 : ℕ) : ℤ) * cs.getD k 0 - intListDot cs (coeffPowerSumsRev cs k) 0) ::
        coeffPowerSumsRev cs k := rfl

/-- List `[p_0, p_1, ..., p_N]` of the first `N + 1` Newton power sums determined by the
sub-leading coefficient list `cs = [a_{d - 1}, a_{d - 2}, ..., a_0]` (`p_0 = cs.length`). -/
def coeffPowerSums (cs : List ℤ) (N : ℕ) : List ℤ :=
  (cs.length : ℤ) :: (coeffPowerSumsRev cs N).reverse

/-- Definitional unfolding of `Polynomial.coeffPowerSums`. -/
theorem coeffPowerSums_def (cs : List ℤ) (N : ℕ) :
    coeffPowerSums cs N = (cs.length : ℤ) :: (coeffPowerSumsRev cs N).reverse := rfl

/-- The `k`-th Newton power sum determined by the sub-leading coefficient list
`cs = [a_{d - 1}, a_{d - 2}, ..., a_0]` (`p_0 = cs.length`), computed in $O(k \cdot d)$
integer operations via `coeffPowerSumsRev` (evaluated in `< 1 ms` by `decide +kernel`). -/
def coeffPowerSum (cs : List ℤ) : ℕ → ℤ
  | 0 => cs.length
  | k + 1 => (coeffPowerSumsRev cs (k + 1)).headD 0

/-- Evaluation of `Polynomial.coeffPowerSum` at `0`. -/
@[simp, grind =] theorem coeffPowerSum_zero (cs : List ℤ) : coeffPowerSum cs 0 = cs.length := rfl

/-- Length of `Polynomial.coeffPowerSumsRev cs k` is `k`. -/
@[simp, grind =] theorem length_coeffPowerSumsRev (cs : List ℤ) (k : ℕ) :
    (coeffPowerSumsRev cs k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [coeffPowerSumsRev, ih]

/-- Length of `Polynomial.coeffPowerSums cs N` is `N + 1`. -/
@[simp, grind =] theorem length_coeffPowerSums (cs : List ℤ) (N : ℕ) :
    (coeffPowerSums cs N).length = N + 1 := by simp [coeffPowerSums]

/-- Entry `j < k` of `Polynomial.coeffPowerSumsRev cs k` is `coeffPowerSum cs (k - j)`. -/
theorem getD_coeffPowerSumsRev (cs : List ℤ) (k j : ℕ) (hj : j < k) :
    (coeffPowerSumsRev cs k).getD j 0 = coeffPowerSum cs (k - j) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [coeffPowerSum, coeffPowerSumsRev]
    | succ j =>
      rw [coeffPowerSumsRev, List.getD_cons_succ, Nat.succ_sub_succ]
      exact ih j (Nat.lt_of_succ_lt_succ hj)

/-- Entry `j ≤ N` of `Polynomial.coeffPowerSums cs N` is `coeffPowerSum cs j`. -/
theorem getD_coeffPowerSums (cs : List ℤ) (N j : ℕ) (hj : j ≤ N) :
    (coeffPowerSums cs N).getD j 0 = coeffPowerSum cs j := by
  cases j with
  | zero => simp [coeffPowerSums]
  | succ j =>
    have hjlt : j < (coeffPowerSumsRev cs N).reverse.length := by simp; omega
    have hidx : N - 1 - j < (coeffPowerSumsRev cs N).length := by simp; omega
    have h1 := getD_coeffPowerSumsRev cs N (N - 1 - j) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at h1
    rw [coeffPowerSums, List.getD_cons_succ, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hjlt, Option.getD_some, List.getElem_reverse]
    simpa [length_coeffPowerSumsRev, show N - (N - 1 - j) = j + 1 by omega] using h1

/-- Step recurrence for `Polynomial.coeffPowerSum`. -/
theorem coeffPowerSum_succ (cs : List ℤ) (k : ℕ) :
    coeffPowerSum cs (k + 1) =
      -((k + 1 : ℕ) : ℤ) * cs.getD k 0 -
        ∑ i ∈ Finset.Icc 1 (min k cs.length), cs.getD (i - 1) 0 * coeffPowerSum cs (k + 1 - i) := by
  rw [coeffPowerSum, coeffPowerSumsRev, List.headD_cons]
  congr 1
  rw [intListDot_eq_add_sum, zero_add, length_coeffPowerSumsRev, min_comm]
  refine Finset.sum_nbij' (fun j ↦ j + 1) (fun i ↦ i - 1)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega)
    (fun j _ ↦ by omega) (fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega) (fun j hj ↦ ?_)
  rw [Finset.mem_range] at hj
  rw [Nat.add_sub_cancel, Nat.succ_sub_succ, getD_coeffPowerSumsRev cs k j (by omega)]

/-- The sub-leading coefficient list `[P.coeff (d - 1), ..., P.coeff 0]` of `P : ℤ[X]`. -/
def subLeadingCoeffs (P : ℤ[X]) : List ℤ :=
  List.ofFn fun i : Fin P.natDegree ↦ P.coeff (P.natDegree - (i.1 + 1))

/-- Definitional unfolding of `Polynomial.subLeadingCoeffs`. -/
theorem subLeadingCoeffs_def (P : ℤ[X]) :
    P.subLeadingCoeffs = List.ofFn fun i : Fin P.natDegree ↦ P.coeff (P.natDegree - (i.1 + 1)) :=
  rfl

/-- Computable `k`-th integer Newton power sum of `P : ℤ[X]`, matching the sum of `k`-th powers of
the complex roots when `P` is monic. -/
def intPowerSum (P : ℤ[X]) (k : ℕ) : ℤ := coeffPowerSum P.subLeadingCoeffs k

/-- Definitional unfolding of `Polynomial.intPowerSum`. -/
theorem intPowerSum_def (P : ℤ[X]) (k : ℕ) :
    P.intPowerSum k = coeffPowerSum P.subLeadingCoeffs k := rfl

/-- Length of `Polynomial.subLeadingCoeffs P` equals `P.natDegree`. -/
@[simp, grind =] theorem length_subLeadingCoeffs (P : ℤ[X]) :
    P.subLeadingCoeffs.length = P.natDegree := List.length_ofFn

/-- Entry `j` of `Polynomial.subLeadingCoeffs P` (defaulting to `0` for `j ≥ P.natDegree`). -/
theorem getD_subLeadingCoeffs (P : ℤ[X]) (j : ℕ) :
    P.subLeadingCoeffs.getD j 0 =
      if j < P.natDegree then P.coeff (P.natDegree - (j + 1)) else 0 := by
  unfold subLeadingCoeffs; rw [List.getD_eq_getElem?_getD]
  split_ifs with hj
  · rw [List.getElem?_ofFn, dite_eq_left hj]; rfl
  · rw [List.getElem?_ofFn, dite_eq_right hj]; rfl

/-- The `0`-th integer Newton power sum of `P : ℤ[X]` equals `P.natDegree`. -/
@[simp, grind =]
theorem intPowerSum_zero (P : ℤ[X]) : P.intPowerSum 0 = P.natDegree := by
  rw [intPowerSum, coeffPowerSum, length_subLeadingCoeffs]

/-- Newton's recurrence for `Polynomial.intPowerSum`. -/
theorem intPowerSum_succ (P : ℤ[X]) (k : ℕ) :
    P.intPowerSum (k + 1) =
      -(if k + 1 ≤ P.natDegree then ((k + 1 : ℕ) : ℤ) * P.coeff (P.natDegree - (k + 1)) else 0) -
        ∑ i ∈ Finset.Icc 1 (min k P.natDegree),
          P.coeff (P.natDegree - i) * P.intPowerSum (k + 1 - i) := by
  rw [intPowerSum, coeffPowerSum_succ, length_subLeadingCoeffs, getD_subLeadingCoeffs]
  congr 1
  · split_ifs with h1 h2 h2 <;> first | omega | ring
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [getD_subLeadingCoeffs, ite_eq_left (by omega), Nat.sub_add_cancel hi.1, intPowerSum]

/-- Bridge from `Polynomial.intPowerSum` to `Polynomial.coeffPowerSum` on an explicit coefficient
list `cs` matching the sub-leading coefficients of `P` (enabling fast `decide` evaluation). -/
theorem intPowerSum_eq_coeffPowerSum {P : ℤ[X]} {cs : List ℤ} (hlen : cs.length = P.natDegree)
    (hget : ∀ j < P.natDegree, cs.getD j 0 = P.coeff (P.natDegree - (j + 1))) (k : ℕ) :
    P.intPowerSum k = coeffPowerSum cs k := by
  have hcs : P.subLeadingCoeffs = cs := by
    refine List.ext_getElem (by rw [length_subLeadingCoeffs, hlen]) fun j hj1 hj2 ↦ ?_
    have hj : j < P.natDegree := by rwa [length_subLeadingCoeffs] at hj1
    have h1 := getD_subLeadingCoeffs P j
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some,
      ite_eq_left hj] at h1
    have h2 := hget j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some] at h2
    exact h1.trans h2.symm
  rw [intPowerSum, hcs]

/-- Bridge to complex root power sums: for any monic `P : ℤ[X]`,
`(P.map (Int.castRingHom ℂ)).rootPowerSum k = (P.intPowerSum k : ℂ)`. -/
theorem rootPowerSum_map_intCast {P : ℤ[X]} (hm : P.Monic) (k : ℕ) :
    (P.map (Int.castRingHom ℂ)).rootPowerSum k = (P.intPowerSum k : ℂ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    set Q : ℂ[X] := P.map (Int.castRingHom ℂ)
    have hQm : Q.Monic := hm.map (Int.castRingHom ℂ)
    have hQs : Q.Splits := IsAlgClosed.splits Q
    have hQdeg : Q.natDegree = P.natDegree := hm.natDegree_map (Int.castRingHom ℂ)
    rcases k with _ | k
    · rw [hQs.rootPowerSum_zero, hQdeg, intPowerSum_zero, Int.cast_natCast]
    · have hN := hQs.rootPowerSum_add_sum_Icc_min_altCoeff_eq_zero hQm (r := k + 1) (by omega)
      rw [Nat.add_sub_cancel, hQdeg] at hN
      have hsq : ∀ m : ℕ, (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := fun m ↦ by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hsum : ∑ i ∈ Finset.Icc 1 (min k P.natDegree),
          (-1 : ℂ) ^ i * Q.rootPowerSum (k + 1 - i) * Q.altCoeff i =
          ∑ i ∈ Finset.Icc 1 (min k P.natDegree),
            ((P.coeff (P.natDegree - i) : ℂ) * (P.intPowerSum (k + 1 - i) : ℂ)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        rw [altCoeff_of_le (by omega : i ≤ Q.natDegree), hQdeg, coeff_map, eq_intCast,
          ih (k + 1 - i) (by omega)]
        calc (-1 : ℂ) ^ i * (P.intPowerSum (k + 1 - i) : ℂ) *
              ((-1 : ℂ) ^ i * (P.coeff (P.natDegree - i) : ℂ))
            = ((-1 : ℂ) ^ i * (-1 : ℂ) ^ i) *
              ((P.coeff (P.natDegree - i) : ℂ) * (P.intPowerSum (k + 1 - i) : ℂ)) := by ring
          _ = (P.coeff (P.natDegree - i) : ℂ) * (P.intPowerSum (k + 1 - i) : ℂ) := by
            rw [hsq i, one_mul]
      have hlead : (-1 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) * Q.altCoeff (k + 1) =
          if k + 1 ≤ P.natDegree then
            ((k + 1 : ℕ) : ℂ) * (P.coeff (P.natDegree - (k + 1)) : ℂ)
          else 0 := by
        by_cases hk : k + 1 ≤ P.natDegree
        · rw [ite_eq_left hk, altCoeff_of_le (hQdeg.symm ▸ hk), hQdeg, coeff_map, eq_intCast]
          calc (-1 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) *
                ((-1 : ℂ) ^ (k + 1) * (P.coeff (P.natDegree - (k + 1)) : ℂ))
              = ((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1)) *
                (((k + 1 : ℕ) : ℂ) * (P.coeff (P.natDegree - (k + 1)) : ℂ)) := by ring
            _ = ((k + 1 : ℕ) : ℂ) * (P.coeff (P.natDegree - (k + 1)) : ℂ) := by rw [hsq, one_mul]
        · rw [ite_eq_right hk, altCoeff_of_gt (by omega), mul_zero]
      rw [hsum, hlead] at hN; rw [intPowerSum_succ]; push_cast at hN ⊢
      split_ifs at hN ⊢ <;> linear_combination hN

/-- The integer Newton power sums of `1 : ℤ[X]` all vanish. -/
@[simp, grind =] theorem intPowerSum_one (k : ℕ) : (1 : ℤ[X]).intPowerSum k = 0 := by
  have h := rootPowerSum_map_intCast (monic_one (R := ℤ)) k
  simp [rootPowerSum_def] at h; exact_mod_cast h.symm

/-- Additivity of `Polynomial.intPowerSum` on products of monic integer polynomials. -/
theorem intPowerSum_mul {P Q : ℤ[X]} (hP : P.Monic) (hQ : Q.Monic) (k : ℕ) :
    (P * Q).intPowerSum k = P.intPowerSum k + Q.intPowerSum k := by
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_add, ← rootPowerSum_map_intCast (hP.mul hQ), ← rootPowerSum_map_intCast hP,
    ← rootPowerSum_map_intCast hQ, Polynomial.map_mul, rootPowerSum_def, rootPowerSum_def,
    rootPowerSum_def, roots_mul ((hP.map _).mul (hQ.map _)).ne_zero, Multiset.map_add,
    Multiset.sum_add]

/-- Scaling of `Polynomial.intPowerSum` on powers of a monic integer polynomial. -/
theorem intPowerSum_pow {P : ℤ[X]} (hP : P.Monic) (m k : ℕ) :
    (P ^ m).intPowerSum k = (m : ℤ) * P.intPowerSum k := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, intPowerSum_mul (hP.pow m) hP, ih, Nat.cast_succ]; ring

/-- Closed form for the integer Newton power sums of `X ^ 2 - 1 : ℤ[X]`. -/
theorem intPowerSum_X_sq_sub_one (k : ℕ) :
    (X ^ 2 - 1 : ℤ[X]).intPowerSum k = if Even k then 2 else 0 := by
  have hm : (X ^ 2 - 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 (by omega)
  apply Int.cast_injective (α := ℂ)
  rw [← rootPowerSum_map_intCast hm, rootPowerSum_def]
  have hfac : (X ^ 2 - 1 : ℤ[X]).map (Int.castRingHom ℂ) =
      (({(1 : ℂ), (-1 : ℂ)} : Multiset ℂ).map fun a ↦ X - C a).prod := by
    simp [Multiset.insert_eq_cons]; ring
  rw [hfac, roots_multiset_prod_X_sub_C]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, one_pow]
  split_ifs with hk
  · rw [hk.neg_one_pow]; norm_num
  · rw [(Nat.not_even_iff_odd.mp hk).neg_one_pow]; norm_num

/-- Closed form for the integer Newton power sums of `X ^ 2 + 1 : ℤ[X]`. -/
theorem intPowerSum_X_sq_add_one (k : ℕ) :
    (X ^ 2 + 1 : ℤ[X]).intPowerSum k = if Even k then 2 * (-1 : ℤ) ^ (k / 2) else 0 := by
  have hm : (X ^ 2 + 1 : ℤ[X]).Monic := monic_X_pow_add_C 1 (by omega)
  apply Int.cast_injective (α := ℂ)
  rw [← rootPowerSum_map_intCast hm, rootPowerSum_def]
  have hfac : (X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom ℂ) =
      (({Complex.I, -Complex.I} : Multiset ℂ).map fun a ↦ X - C a).prod := by
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_one,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton, map_neg]
    have hI2 : (C Complex.I : ℂ[X]) ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
    linear_combination hI2
  rw [hfac, roots_multiset_prod_X_sub_C]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton]
  split_ifs with hk
  · obtain ⟨m, hm'⟩ := hk
    rw [show k = 2 * m by omega, Nat.mul_div_right m (by omega), pow_mul, pow_mul, neg_sq,
      Complex.I_sq]; push_cast; ring
  · obtain ⟨m, hm'⟩ := Nat.not_even_iff_odd.mp hk
    rw [hm', pow_succ, pow_succ, pow_mul, pow_mul, neg_sq]; push_cast; ring

end IntPowerSum

/-! ### Section 3: Liechti–Strenner power-sum bounds for skew-reciprocal polynomials -/

section LiechtiStrenner

private lemma re_pow_add_neg_inv_pow (z : ℂ) (hz : z ≠ 0) (k : ℕ) :
    (z ^ k + (-z⁻¹) ^ k).re =
      (‖z‖ ^ k + (-1 : ℝ) ^ k * ‖z‖⁻¹ ^ k) * ((z / (‖z‖ : ℂ)) ^ k).re := by
  set r : ℝ := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  set u : ℂ := z / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by simp [u, r, div_self hr.ne']
  have hz_eq : z = (r : ℂ) * u := by simp [u, mul_div_cancel₀ _ hrC]
  have hu_inv : u⁻¹ = starRingEnd ℂ u := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hu_norm]; simp
  have hneg_inv : -z⁻¹ = ((-1 : ℝ) * r⁻¹ : ℝ) * starRingEnd ℂ u := by
    rw [hz_eq, mul_inv, hu_inv]; push_cast; ring
  rw [Complex.add_re, hneg_inv, hz_eq, mul_pow, mul_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    ← map_pow, Complex.conj_re, mul_pow]
  ring

private lemma abs_re_pow_add_neg_inv_pow_le (z : ℂ) (hz : z ≠ 0) (k : ℕ) :
    |(z ^ k + (-z⁻¹) ^ k).re| ≤ |‖z‖ ^ k + (-1 : ℝ) ^ k * ‖z‖⁻¹ ^ k| := by
  rw [re_pow_add_neg_inv_pow z hz k, abs_mul]
  have hu : ‖(z / (‖z‖ : ℂ)) ^ k‖ = 1 := by
    rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz), one_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_re_le_norm _).trans_eq hu)

private lemma abs_sub_inv_pow_le {r R : ℝ} {k : ℕ} (hr : 0 < r) (hR : 1 ≤ R)
    (hle : r ≤ R) (hge : R⁻¹ ≤ r) : |r ^ k - r⁻¹ ^ k| ≤ R ^ k - R⁻¹ ^ k := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have h1 : r⁻¹ ^ k ≤ R ^ k :=
    pow_le_pow_left₀ (inv_nonneg.mpr hr.le) ((inv_le_comm₀ hr hRpos).mpr hge) k
  have h2 : R⁻¹ ^ k ≤ r ^ k := pow_le_pow_left₀ (inv_nonneg.mpr hRpos.le) hge k
  have h3 : r ^ k ≤ R ^ k := pow_le_pow_left₀ hr.le hle k
  have h4 : R⁻¹ ^ k ≤ r⁻¹ ^ k := pow_le_pow_left₀ (inv_nonneg.mpr hRpos.le) (inv_anti₀ hr hle) k
  rw [abs_le]; constructor <;> linarith

private lemma abs_sub_inv_pow_lt {r R : ℝ} {k : ℕ} (hk : 0 < k) (hr : 0 < r) (hR : 1 < R)
    (hlt : r < R) (hgt : R⁻¹ < r) : |r ^ k - r⁻¹ ^ k| < R ^ k - R⁻¹ ^ k := by
  have hRpos : 0 < R := zero_lt_one.trans hR
  have h1 : r⁻¹ ^ k < R ^ k :=
    pow_lt_pow_left₀ ((inv_lt_comm₀ hr hRpos).mpr hgt) (inv_nonneg.mpr hr.le) hk.ne'
  have h2 : R⁻¹ ^ k < r ^ k := pow_lt_pow_left₀ hgt (inv_nonneg.mpr hRpos.le) hk.ne'
  have h3 : r ^ k < R ^ k := pow_lt_pow_left₀ hlt hr.le hk.ne'
  have h4 : R⁻¹ ^ k < r⁻¹ ^ k :=
    pow_lt_pow_left₀ (inv_strictAnti₀ hr hlt) (inv_nonneg.mpr hRpos.le) hk.ne'
  rw [abs_lt]; constructor <;> linarith

private lemma add_inv_pow_diff_eq {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (k : ℕ) :
    (R ^ k - r ^ k) * (R ^ k * r ^ k - 1) / (R ^ k * r ^ k) =
      (R ^ k + R⁻¹ ^ k) - (r ^ k + r⁻¹ ^ k) := by
  rw [inv_pow, inv_pow]; field_simp [(pow_pos hR k).ne', (pow_pos hr k).ne']; ring

private lemma add_inv_pow_le {r R : ℝ} {k : ℕ} (hr : 0 < r) (hR : 1 ≤ R)
    (hle : r ≤ R) (hge : R⁻¹ ≤ r) : r ^ k + r⁻¹ ^ k ≤ R ^ k + R⁻¹ ^ k := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have h1 : 0 ≤ R ^ k - r ^ k := sub_nonneg.mpr (pow_le_pow_left₀ hr.le hle k)
  have h2 : 0 ≤ R ^ k * r ^ k - 1 :=
    sub_nonneg.mpr (by rw [← mul_pow]; exact one_le_pow₀ ((inv_le_iff_one_le_mul₀' hRpos).mp hge))
  have hdiv : 0 ≤ (R ^ k - r ^ k) * (R ^ k * r ^ k - 1) / (R ^ k * r ^ k) :=
    div_nonneg (mul_nonneg h1 h2) (mul_pos (pow_pos hRpos k) (pow_pos hr k)).le
  linarith [add_inv_pow_diff_eq hr hRpos k]

private lemma add_inv_pow_lt {r R : ℝ} {k : ℕ} (hk : 0 < k) (hr : 0 < r) (hR : 1 < R)
    (hlt : r < R) (hgt : R⁻¹ < r) : r ^ k + r⁻¹ ^ k < R ^ k + R⁻¹ ^ k := by
  have hRpos : 0 < R := zero_lt_one.trans hR
  have h1 : 0 < R ^ k - r ^ k := sub_pos.mpr (pow_lt_pow_left₀ hlt hr.le hk.ne')
  have h2 : 0 < R ^ k * r ^ k - 1 := sub_pos.mpr (by
    rw [← mul_pow]; exact one_lt_pow₀ ((inv_lt_iff_one_lt_mul₀' hRpos).mp hgt) hk.ne')
  have hdiv : 0 < (R ^ k - r ^ k) * (R ^ k * r ^ k - 1) / (R ^ k * r ^ k) :=
    div_pos (mul_pos h1 h2) (mul_pos (pow_pos hRpos k) (pow_pos hr k))
  linarith [add_inv_pow_diff_eq hr hRpos k]

private lemma re_multiset_sum (M : Multiset ℂ) : M.sum.re = (M.map Complex.re).sum := by
  induction M using Multiset.induction_on <;> simp [*]

private lemma abs_sum_multiset_le (M : Multiset ℝ) : |M.sum| ≤ (M.map abs).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.sum_cons, Multiset.map_cons]
    exact (abs_add_le a s.sum).trans (add_le_add le_rfl ih)

private lemma two_mul_abs_intPowerSum_le {n : ℕ} {P : ℤ[X]} (hm : P.Monic)
    (hdeg : P.natDegree = 2 * n) (hskew : P.IsSkewReciprocal n) (k : ℕ) :
    2 * |(P.intPowerSum k : ℝ)| ≤
      ((P.map (Int.castRingHom ℂ)).roots.map fun z ↦ |(z ^ k + (-z⁻¹) ^ k).re|).sum := by
  set M := (P.map (Int.castRingHom ℂ)).roots
  have hsym : M.map (fun z : ℂ ↦ -z⁻¹) = M :=
    hskew.roots_map_neg_inv (Int.castRingHom ℂ) hm hdeg (IsAlgClosed.splits _)
  have hre : (P.intPowerSum k : ℝ) = (M.map fun z ↦ (z ^ k).re).sum := by
    have h := congrArg Complex.re (rootPowerSum_map_intCast hm k)
    rw [Complex.intCast_re, rootPowerSum_def, re_multiset_sum, Multiset.map_map] at h
    exact h.symm
  have hre2 : (P.intPowerSum k : ℝ) = (M.map fun z ↦ ((-z⁻¹) ^ k).re).sum := by
    conv_lhs => rw [hre, ← hsym]
    rw [Multiset.map_map]; rfl
  have hadd : (M.map fun z ↦ (z ^ k + (-z⁻¹) ^ k).re).sum =
      (M.map fun z ↦ (z ^ k).re).sum + (M.map fun z ↦ ((-z⁻¹) ^ k).re).sum := by
    clear hsym hre hre2
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp; ring
  calc 2 * |(P.intPowerSum k : ℝ)| = |2 * (P.intPowerSum k : ℝ)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ = |(M.map fun z ↦ (z ^ k + (-z⁻¹) ^ k).re).sum| := by rw [hadd, ← hre, ← hre2, two_mul]
    _ ≤ ((M.map fun z ↦ (z ^ k + (-z⁻¹) ^ k).re).map abs).sum := abs_sum_multiset_le _
    _ = (M.map fun z ↦ |(z ^ k + (-z⁻¹) ^ k).re|).sum := by rw [Multiset.map_map]; rfl

private lemma multiset_map_sum_le_card_mul {α : Type*} (M : Multiset α) (f : α → ℝ) (B : ℝ)
    (hf : ∀ a ∈ M, f a ≤ B) : (M.map f).sum ≤ (M.card : ℝ) * B := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    linarith [hf a (Multiset.mem_cons_self a s), ih fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb)]

private lemma multiset_map_sum_lt_card_mul {α : Type*} (M : Multiset α) (hM : M ≠ 0) (f : α → ℝ)
    (B : ℝ) (hf : ∀ a ∈ M, f a < B) : (M.map f).sum < (M.card : ℝ) * B := by
  induction M using Multiset.induction_on with
  | empty => exact absurd rfl hM
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have ha : f a < B := hf a (Multiset.mem_cons_self a s)
    rcases eq_or_ne s 0 with rfl | hs0
    · simpa using ha
    · linarith [ih hs0 fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb)]

private lemma mem_roots_skew_ne_zero {n : ℕ} {P : ℤ[X]} (hm : P.Monic)
    (hdeg : P.natDegree = 2 * n) (hskew : P.IsSkewReciprocal n) {z : ℂ}
    (hz : z ∈ (P.map (Int.castRingHom ℂ)).roots) :
    z ≠ 0 ∧ aeval z P = 0 ∧ aeval (-z⁻¹) P = 0 := by
  have hQne : P.map (Int.castRingHom ℂ) ≠ 0 := (hm.map _).ne_zero
  have haev : aeval z P = 0 := by rw [aeval_def, ← eval_map]; exact (mem_roots hQne).mp hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact (hskew.map (Int.castRingHom ℂ)).eval_zero_ne_zero (hm.map _)
      (by rw [hm.natDegree_map, hdeg]) ((mem_roots hQne).mp hz)
  exact ⟨hz0, haev, (hskew.aeval_neg_inv_eq_zero_iff hz0).mp haev⟩

private lemma abs_intPowerSum_le_of_term_le {n k : ℕ} {P : ℤ[X]} (hm : P.Monic)
    (hdeg : P.natDegree = 2 * n) (hskew : P.IsSkewReciprocal n) {R B : ℝ} (hR : 1 ≤ R)
    (hbound : ∀ z : ℂ, aeval z P = 0 → ‖z‖ ≤ R)
    (hterm : ∀ r : ℝ, 0 < r → r ≤ R → R⁻¹ ≤ r → |r ^ k + (-1 : ℝ) ^ k * r⁻¹ ^ k| ≤ B) :
    |(P.intPowerSum k : ℝ)| ≤ (n : ℝ) * B := by
  set M := (P.map (Int.castRingHom ℂ)).roots
  have hcard : M.card = 2 * n := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, hm.natDegree_map, hdeg]
  have hsum_le : (M.map fun z ↦ |(z ^ k + (-z⁻¹) ^ k).re|).sum ≤ (M.card : ℝ) * B := by
    refine multiset_map_sum_le_card_mul M _ _ fun z hz ↦ ?_
    obtain ⟨hz0, haev, hneg⟩ := mem_roots_skew_ne_zero hm hdeg hskew hz
    have hinv_le : ‖z‖⁻¹ ≤ R := by simpa [norm_neg, norm_inv] using hbound (-z⁻¹) hneg
    have hge : R⁻¹ ≤ ‖z‖ :=
      (inv_le_comm₀ (norm_pos_iff.mpr hz0) (zero_lt_one.trans_le hR)).mp hinv_le
    exact (abs_re_pow_add_neg_inv_pow_le z hz0 k).trans
      (hterm ‖z‖ (norm_pos_iff.mpr hz0) (hbound z haev) hge)
  rw [hcard, Nat.cast_mul, Nat.cast_ofNat] at hsum_le
  linarith [two_mul_abs_intPowerSum_le hm hdeg hskew k]

private lemma abs_intPowerSum_lt_of_term_lt {n k : ℕ} {P : ℤ[X]} (hn : 0 < n) (hm : P.Monic)
    (hdeg : P.natDegree = 2 * n) (hskew : P.IsSkewReciprocal n) {R B : ℝ} (hR : 1 < R)
    (hbound : ∀ z : ℂ, aeval z P = 0 → ‖z‖ < R)
    (hterm : ∀ r : ℝ, 0 < r → r < R → R⁻¹ < r → |r ^ k + (-1 : ℝ) ^ k * r⁻¹ ^ k| < B) :
    |(P.intPowerSum k : ℝ)| < (n : ℝ) * B := by
  set M := (P.map (Int.castRingHom ℂ)).roots
  have hcard : M.card = 2 * n := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, hm.natDegree_map, hdeg]
  have hMne : M ≠ 0 := by intro h0; rw [h0, Multiset.card_zero] at hcard; omega
  have hsum_lt : (M.map fun z ↦ |(z ^ k + (-z⁻¹) ^ k).re|).sum < (M.card : ℝ) * B := by
    refine multiset_map_sum_lt_card_mul M hMne _ _ fun z hz ↦ ?_
    obtain ⟨hz0, haev, hneg⟩ := mem_roots_skew_ne_zero hm hdeg hskew hz
    have hinv_lt : ‖z‖⁻¹ < R := by simpa [norm_neg, norm_inv] using hbound (-z⁻¹) hneg
    have hgt : R⁻¹ < ‖z‖ := (inv_lt_comm₀ (norm_pos_iff.mpr hz0) (zero_lt_one.trans hR)).mp hinv_lt
    exact (abs_re_pow_add_neg_inv_pow_le z hz0 k).trans_lt
      (hterm ‖z‖ (norm_pos_iff.mpr hz0) (hbound z haev) hgt)
  rw [hcard, Nat.cast_mul, Nat.cast_ofNat] at hsum_lt
  linarith [two_mul_abs_intPowerSum_le hm hdeg hskew k]

/-- **Liechti–Strenner odd power-sum bound**: for a monic skew-reciprocal polynomial `P : ℤ[X]` of
degree `2 * n` whose complex roots all have modulus `≤ R` (`1 ≤ R`), every odd `k` satisfies
`|(P.intPowerSum k : ℝ)| ≤ n * (R ^ k - R⁻¹ ^ k)`. -/
theorem abs_intPowerSum_le_of_odd {n k : ℕ} {P : ℤ[X]} (hm : P.Monic) (hdeg : P.natDegree = 2 * n)
    (hskew : P.IsSkewReciprocal n) {R : ℝ} (hR : 1 ≤ R)
    (hbound : ∀ z : ℂ, aeval z P = 0 → ‖z‖ ≤ R) (hk : Odd k) :
    |(P.intPowerSum k : ℝ)| ≤ (n : ℝ) * (R ^ k - R⁻¹ ^ k) :=
  abs_intPowerSum_le_of_term_le hm hdeg hskew hR hbound fun r hr hle hge ↦ by
    rw [hk.neg_one_pow, neg_one_mul, ← sub_eq_add_neg]; exact abs_sub_inv_pow_le hr hR hle hge

/-- **Liechti–Strenner even power-sum bound**: for a monic skew-reciprocal polynomial `P : ℤ[X]` of
degree `2 * n` whose complex roots all have modulus `≤ R` (`1 ≤ R`), every even `k` (including
`k = 0`) satisfies `|(P.intPowerSum k : ℝ)| ≤ n * (R ^ k + R⁻¹ ^ k)`. -/
theorem abs_intPowerSum_le_of_even {n k : ℕ} {P : ℤ[X]} (hm : P.Monic) (hdeg : P.natDegree = 2 * n)
    (hskew : P.IsSkewReciprocal n) {R : ℝ} (hR : 1 ≤ R)
    (hbound : ∀ z : ℂ, aeval z P = 0 → ‖z‖ ≤ R) (hk : Even k) :
    |(P.intPowerSum k : ℝ)| ≤ (n : ℝ) * (R ^ k + R⁻¹ ^ k) :=
  abs_intPowerSum_le_of_term_le hm hdeg hskew hR hbound fun r hr hle hge ↦ by
    rw [hk.neg_one_pow, one_mul, abs_of_nonneg (by positivity)]
    exact add_inv_pow_le hr hR hle hge

/-- **Strict Liechti–Strenner odd power-sum bound**: when `0 < n`, `0 < k`, `1 < R`, and every
complex root of `P` has modulus `< R`, every odd `k` satisfies
`|(P.intPowerSum k : ℝ)| < n * (R ^ k - R⁻¹ ^ k)`. -/
theorem abs_intPowerSum_lt_of_odd {n k : ℕ} {P : ℤ[X]} (hn : 0 < n) (hkpos : 0 < k)
    (hm : P.Monic) (hdeg : P.natDegree = 2 * n) (hskew : P.IsSkewReciprocal n) {R : ℝ}
    (hR : 1 < R) (hbound : ∀ z : ℂ, aeval z P = 0 → ‖z‖ < R) (hk : Odd k) :
    |(P.intPowerSum k : ℝ)| < (n : ℝ) * (R ^ k - R⁻¹ ^ k) :=
  abs_intPowerSum_lt_of_term_lt hn hm hdeg hskew hR hbound fun r hr hlt hgt ↦ by
    rw [hk.neg_one_pow, neg_one_mul, ← sub_eq_add_neg]; exact abs_sub_inv_pow_lt hkpos hr hR hlt hgt

/-- **Strict Liechti–Strenner even power-sum bound**: when `0 < n`, `0 < k`, `1 < R`, and every
complex root of `P` has modulus `< R`, every even `k` satisfies
`|(P.intPowerSum k : ℝ)| < n * (R ^ k + R⁻¹ ^ k)`. -/
theorem abs_intPowerSum_lt_of_even {n k : ℕ} {P : ℤ[X]} (hn : 0 < n) (hkpos : 0 < k)
    (hm : P.Monic) (hdeg : P.natDegree = 2 * n) (hskew : P.IsSkewReciprocal n) {R : ℝ}
    (hR : 1 < R) (hbound : ∀ z : ℂ, aeval z P = 0 → ‖z‖ < R) (hk : Even k) :
    |(P.intPowerSum k : ℝ)| < (n : ℝ) * (R ^ k + R⁻¹ ^ k) :=
  abs_intPowerSum_lt_of_term_lt hn hm hdeg hskew hR hbound fun r hr hlt hgt ↦ by
    rw [hk.neg_one_pow, one_mul, abs_of_nonneg (by positivity)]
    exact add_inv_pow_lt hkpos hr hR hlt hgt

end LiechtiStrenner

/-! ### Section 4: Polynomial spectral radius and Perron polynomials -/

section SpectralRadiusAndPerron

/-- The spectral radius of an integer polynomial `P : ℤ[X]`, defined as the supremum of `0` and
the moduli `‖z‖` of all complex roots `z : ℂ` of `P`. -/
noncomputable def spectralRadius (P : ℤ[X]) : ℝ :=
  sSup ({0} ∪ (fun z : ℂ ↦ ‖z‖) '' {z : ℂ | aeval z P = 0})

/-- Definitional unfolding of `Polynomial.spectralRadius`. -/
theorem spectralRadius_def (P : ℤ[X]) :
    P.spectralRadius = sSup ({0} ∪ (fun z : ℂ ↦ ‖z‖) '' {z : ℂ | aeval z P = 0}) := rfl

private lemma map_intCast_ne_zero {P : ℤ[X]} (hP : P ≠ 0) : P.map (Int.castRingHom ℂ) ≠ 0 :=
  fun h ↦ hP (Polynomial.map_injective _ Int.cast_injective (by simpa using h))

private lemma spectralRadiusSet_finite {P : ℤ[X]} (hP : P ≠ 0) :
    ({0} ∪ (fun z : ℂ ↦ ‖z‖) '' {z : ℂ | aeval z P = 0}).Finite := by
  have hroots_eq : {z : ℂ | aeval z P = 0} =
      ((P.map (Int.castRingHom ℂ)).roots.toFinset : Set ℂ) := by
    ext z; simp [aeval_def, ← eval_map, mem_roots (map_intCast_ne_zero hP)]
  rw [hroots_eq]
  exact (Set.finite_singleton 0).union ((Finset.finite_toSet _).image _)

private lemma spectralRadiusSet_nonempty (P : ℤ[X]) :
    ({0} ∪ (fun z : ℂ ↦ ‖z‖) '' {z : ℂ | aeval z P = 0}).Nonempty := ⟨0, Or.inl rfl⟩

/-- The spectral radius of any integer polynomial is nonnegative. -/
theorem spectralRadius_nonneg (P : ℤ[X]) : 0 ≤ P.spectralRadius := by
  by_cases hP : P = 0
  · subst hP
    have hnot : ¬ BddAbove ({0} ∪ (fun z : ℂ ↦ ‖z‖) '' {z : ℂ | aeval z (0 : ℤ[X]) = 0}) := by
      rintro ⟨M, hM⟩
      have hle := hM (Or.inr ⟨((max M 0 + 1 : ℝ) : ℂ), by simp, rfl⟩)
      dsimp only at hle
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
      linarith [le_max_left M 0]
    rw [spectralRadius, Real.sSup_of_not_bddAbove hnot]
  · exact le_csSup (spectralRadiusSet_finite hP).bddAbove (Or.inl rfl)

/-- Every complex root `z` of a nonzero `P : ℤ[X]` satisfies `‖z‖ ≤ P.spectralRadius`. -/
theorem norm_le_spectralRadius_of_aeval_eq_zero {P : ℤ[X]} (hP : P ≠ 0) {z : ℂ}
    (hz : aeval z P = 0) : ‖z‖ ≤ P.spectralRadius :=
  le_csSup (spectralRadiusSet_finite hP).bddAbove (Or.inr ⟨z, hz, rfl⟩)

/-- Upper-bound characterization of `Polynomial.spectralRadius`. -/
theorem spectralRadius_le_iff {P : ℤ[X]} (hP : P ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    P.spectralRadius ≤ R ↔ ∀ z : ℂ, aeval z P = 0 → ‖z‖ ≤ R := by
  rw [spectralRadius, csSup_le_iff (spectralRadiusSet_finite hP).bddAbove
    (spectralRadiusSet_nonempty P)]
  exact ⟨fun h z hz ↦ h ‖z‖ (Or.inr ⟨z, hz, rfl⟩),
    fun h x hx ↦ hx.elim (fun h0 ↦ h0 ▸ hR) fun ⟨z, hz, hzx⟩ ↦ hzx ▸ h z hz⟩

/-- Strict upper-bound characterization of `Polynomial.spectralRadius`. -/
theorem spectralRadius_lt_iff {P : ℤ[X]} (hP : P ≠ 0) {R : ℝ} (hR : 0 < R) :
    P.spectralRadius < R ↔ ∀ z : ℂ, aeval z P = 0 → ‖z‖ < R := by
  have hfin := spectralRadiusSet_finite hP
  have hmem : P.spectralRadius ∈ ({0} ∪ (fun z : ℂ ↦ ‖z‖) '' {z : ℂ | aeval z P = 0}) :=
    hfin.isClosed.csSup_mem (spectralRadiusSet_nonempty P) hfin.bddAbove
  refine ⟨fun hlt z hz ↦ (norm_le_spectralRadius_of_aeval_eq_zero hP hz).trans_lt hlt, fun h ↦ ?_⟩
  rcases hmem with h0 | ⟨z, hz, hz_eq⟩
  · rw [Set.mem_singleton_iff.mp h0]; exact hR
  · rw [← hz_eq]; exact h z hz

/-- Any integer polynomial `P` of degree `≥ 1` attains its spectral radius at a complex root. -/
theorem exists_aeval_eq_zero_norm_eq_spectralRadius {P : ℤ[X]} (hdeg : 1 ≤ P.natDegree) :
    ∃ z : ℂ, aeval z P = 0 ∧ ‖z‖ = P.spectralRadius := by
  have hP : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hfin := spectralRadiusSet_finite hP
  have hmem : P.spectralRadius ∈ ({0} ∪ (fun z : ℂ ↦ ‖z‖) '' {z : ℂ | aeval z P = 0}) :=
    hfin.isClosed.csSup_mem (spectralRadiusSet_nonempty P) hfin.bddAbove
  rcases hmem with h0 | ⟨z, hz, hz_eq⟩
  · have hsr0 : P.spectralRadius = 0 := Set.mem_singleton_iff.mp h0
    set Q : ℂ[X] := P.map (Int.castRingHom ℂ)
    have hcard : 1 ≤ Q.roots.card := by
      rw [← (IsAlgClosed.splits Q).natDegree_eq_card_roots,
        natDegree_map_eq_of_injective Int.cast_injective]; exact hdeg
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Q.roots.card)
    have haev : aeval z P = 0 := by
      rw [aeval_def, ← eval_map]; exact (mem_roots (map_intCast_ne_zero hP)).mp hz
    exact ⟨z, haev, (le_antisymm (hsr0 ▸ norm_le_spectralRadius_of_aeval_eq_zero hP haev)
      (norm_nonneg z)).trans hsr0.symm⟩
  · exact ⟨z, hz, hz_eq⟩

/-- The spectral radius of a product of nonzero integer polynomials is the maximum of their
spectral radii. -/
theorem spectralRadius_mul {P Q : ℤ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).spectralRadius = max P.spectralRadius Q.spectralRadius := by
  have hPQ : P * Q ≠ 0 := mul_ne_zero hP hQ
  apply le_antisymm
  · rw [spectralRadius_le_iff hPQ (le_max_of_le_left (spectralRadius_nonneg P))]
    intro z hz; rw [map_mul, mul_eq_zero] at hz
    exact hz.elim (fun h ↦ (norm_le_spectralRadius_of_aeval_eq_zero hP h).trans (le_max_left _ _))
      fun h ↦ (norm_le_spectralRadius_of_aeval_eq_zero hQ h).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [spectralRadius_le_iff hP (spectralRadius_nonneg _)]
      exact fun z hz ↦ norm_le_spectralRadius_of_aeval_eq_zero hPQ (by rw [map_mul, hz, zero_mul])
    · rw [spectralRadius_le_iff hQ (spectralRadius_nonneg _)]
      exact fun z hz ↦ norm_le_spectralRadius_of_aeval_eq_zero hPQ (by rw [map_mul, hz, mul_zero])

private lemma aeval_ofReal_eq_zero {P : ℤ[X]} {x : ℝ} (hx : aeval x P = 0) :
    aeval (x : ℂ) P = 0 := by
  have h : ((Algebra.ofId ℝ ℂ).restrictScalars ℤ) (aeval x P) = 0 := by simp [hx]
  rwa [← aeval_algHom_apply] at h

private lemma exists_real_root_ge_of_aeval_le_zero {P : ℤ[X]} (hm : P.Monic) {R : ℝ}
    (hval : aeval R P ≤ 0) : ∃ x : ℝ, R ≤ x ∧ aeval x P = 0 := by
  have hdeg_pos : 0 < P.natDegree := by
    by_contra h0
    have hP1 : P = 1 := eq_one_of_monic_natDegree_zero hm (by omega)
    subst hP1; simp at hval; linarith
  set Q : ℝ[X] := P.map (Int.castRingHom ℝ)
  have hQm : Q.Monic := hm.map (Int.castRingHom ℝ)
  have hQdeg : 0 < Q.degree := by
    rw [degree_eq_natDegree hQm.ne_zero, hm.natDegree_map]; exact_mod_cast hdeg_pos
  have htend : Tendsto (fun x : ℝ ↦ Q.eval x) atTop atTop :=
    Q.tendsto_atTop_of_leadingCoeff_nonneg hQdeg (by rw [hQm.leadingCoeff]; exact zero_le_one)
  obtain ⟨M, hM0, hMR⟩ := ((tendsto_atTop.mp htend 0).and (eventually_ge_atTop R)).exists
  have hRval : Q.eval R ≤ 0 := by simpa [Q, aeval_def, eval_map] using hval
  obtain ⟨x, ⟨hxR, _⟩, hx0⟩ :=
    intermediate_value_Icc hMR Q.continuous.continuousOn ⟨hRval, hM0⟩
  exact ⟨x, hxR, by simpa [Q, aeval_def, eval_map] using hx0⟩

/-- Intermediate-value lower bound: for monic `P : ℤ[X]` and `R ≥ 0`, if `aeval R P ≤ 0` then
`R ≤ P.spectralRadius`. -/
theorem le_spectralRadius_of_aeval_le_zero {P : ℤ[X]} (hm : P.Monic) {R : ℝ} (hR : 0 ≤ R)
    (hval : aeval R P ≤ 0) : R ≤ P.spectralRadius := by
  obtain ⟨x, hxR, hx0⟩ := exists_real_root_ge_of_aeval_le_zero hm hval
  calc R ≤ x := hxR
    _ = ‖(x : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (hR.trans hxR)]
    _ ≤ P.spectralRadius :=
      norm_le_spectralRadius_of_aeval_eq_zero hm.ne_zero (aeval_ofReal_eq_zero hx0)

/-- Strict intermediate-value lower bound: for monic `P : ℤ[X]` and `R ≥ 0`, if `aeval R P < 0`
then `R < P.spectralRadius`. -/
theorem lt_spectralRadius_of_aeval_lt_zero {P : ℤ[X]} (hm : P.Monic) {R : ℝ} (hR : 0 ≤ R)
    (hval : aeval R P < 0) : R < P.spectralRadius := by
  obtain ⟨x, hxR, hx0⟩ := exists_real_root_ge_of_aeval_le_zero hm hval.le
  have hxgt : R < x := lt_of_le_of_ne hxR fun h ↦ by rw [← h] at hx0; linarith
  calc R < x := hxgt
    _ = ‖(x : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (hR.trans hxR)]
    _ ≤ P.spectralRadius :=
      norm_le_spectralRadius_of_aeval_eq_zero hm.ne_zero (aeval_ofReal_eq_zero hx0)

private lemma norm_multiset_prod_complex (M : Multiset ℂ) : ‖M.prod‖ = (M.map norm).prod := by
  induction M using Multiset.induction_on <;> simp [*]

private lemma multiset_map_norm_prod_le (M : Multiset ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ a ∈ M, ‖a‖ ≤ B) : (M.map norm).prod ≤ B ^ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_le_mul (hM a (Multiset.mem_cons_self a s))
      (ih fun b hb ↦ hM b (Multiset.mem_cons_of_mem hb))
      (Multiset.prod_nonneg fun x hx ↦ by
        obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg b) hB

/-- Every monic integer polynomial of degree `≥ 1` with nonzero constant term has spectral radius
at least `1`. -/
theorem one_le_spectralRadius_of_monic {P : ℤ[X]} (hm : P.Monic) (hdeg : 1 ≤ P.natDegree)
    (h0 : P.coeff 0 ≠ 0) : 1 ≤ P.spectralRadius := by
  set Q : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hQm : Q.Monic := hm.map (Int.castRingHom ℂ)
  have hQs : Q.Splits := IsAlgClosed.splits Q
  have hQdeg : Q.natDegree = P.natDegree := hm.natDegree_map (Int.castRingHom ℂ)
  have hnorm_prod : ‖(P.coeff 0 : ℂ)‖ = (Q.roots.map norm).prod := by
    have h1 := congrArg norm (hQs.coeff_zero_eq_prod_roots_of_monic hQm)
    rw [coeff_map, eq_intCast, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_multiset_prod_complex] at h1
    exact h1
  have h1le : (1 : ℝ) ≤ ‖(P.coeff 0 : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs h0
  have hprod_le : (Q.roots.map norm).prod ≤ P.spectralRadius ^ Q.roots.card :=
    multiset_map_norm_prod_le Q.roots (spectralRadius_nonneg P) fun a ha ↦
      norm_le_spectralRadius_of_aeval_eq_zero hm.ne_zero (by
        rw [aeval_def, ← eval_map]; exact (mem_roots hQm.ne_zero).mp ha)
  have hpow : (1 : ℝ) ≤ P.spectralRadius ^ P.natDegree := by
    rw [← hQdeg, hQs.natDegree_eq_card_roots]; exact h1le.trans (hnorm_prod.trans_le hprod_le)
  by_contra hlt; push Not at hlt
  linarith [(pow_lt_pow_left₀ hlt (spectralRadius_nonneg P)
    (by omega : P.natDegree ≠ 0)).trans_eq (one_pow _)]

/-- A monic integer polynomial of positive degree with nonzero constant term whose complex roots are
all `m`-th roots of unity (`0 < m`) has spectral radius `1`. -/
theorem spectralRadius_eq_one_of_root_pow {P : ℤ[X]} (hm : P.Monic) (hd : 0 < P.natDegree)
    (hc0 : P.coeff 0 ≠ 0) {m : ℕ} (hm0 : 0 < m)
    (hpow : ∀ z : ℂ, aeval z P = 0 → z ^ m = 1) : P.spectralRadius = 1 := by
  apply le_antisymm
  · rw [spectralRadius_le_iff hm.ne_zero zero_le_one]
    intro z hz
    have hzm : ‖z‖ ^ m = 1 := by rw [← norm_pow, hpow z hz, norm_one]
    by_contra! hgt
    have : 1 < ‖z‖ ^ m := one_lt_pow₀ hgt hm0.ne'
    linarith
  · exact one_le_spectralRadius_of_monic hm hd hc0

/-- Liechti–Strenner odd power-sum bound stated in terms of `P.spectralRadius ≤ R`. -/
theorem abs_intPowerSum_le_of_odd_spectralRadius {n k : ℕ} {P : ℤ[X]} (hm : P.Monic)
    (hdeg : P.natDegree = 2 * n) (hskew : P.IsSkewReciprocal n) {R : ℝ} (hR : 1 ≤ R)
    (hSR : P.spectralRadius ≤ R) (hk : Odd k) :
    |(P.intPowerSum k : ℝ)| ≤ (n : ℝ) * (R ^ k - R⁻¹ ^ k) :=
  abs_intPowerSum_le_of_odd hm hdeg hskew hR
    ((spectralRadius_le_iff hm.ne_zero (zero_le_one.trans hR)).mp hSR) hk

/-- Liechti–Strenner even power-sum bound stated in terms of `P.spectralRadius ≤ R`. -/
theorem abs_intPowerSum_le_of_even_spectralRadius {n k : ℕ} {P : ℤ[X]} (hm : P.Monic)
    (hdeg : P.natDegree = 2 * n) (hskew : P.IsSkewReciprocal n) {R : ℝ} (hR : 1 ≤ R)
    (hSR : P.spectralRadius ≤ R) (hk : Even k) :
    |(P.intPowerSum k : ℝ)| ≤ (n : ℝ) * (R ^ k + R⁻¹ ^ k) :=
  abs_intPowerSum_le_of_even hm hdeg hskew hR
    ((spectralRadius_le_iff hm.ne_zero (zero_le_one.trans hR)).mp hSR) hk

/-- Strict Liechti–Strenner odd power-sum bound stated in terms of `P.spectralRadius < R`. -/
theorem abs_intPowerSum_lt_of_odd_spectralRadius {n k : ℕ} {P : ℤ[X]} (hn : 0 < n) (hkpos : 0 < k)
    (hm : P.Monic) (hdeg : P.natDegree = 2 * n) (hskew : P.IsSkewReciprocal n) {R : ℝ}
    (hR : 1 < R) (hSR : P.spectralRadius < R) (hk : Odd k) :
    |(P.intPowerSum k : ℝ)| < (n : ℝ) * (R ^ k - R⁻¹ ^ k) :=
  abs_intPowerSum_lt_of_odd hn hkpos hm hdeg hskew hR
    ((spectralRadius_lt_iff hm.ne_zero (zero_lt_one.trans hR)).mp hSR) hk

/-- Strict Liechti–Strenner even power-sum bound stated in terms of `P.spectralRadius < R`. -/
theorem abs_intPowerSum_lt_of_even_spectralRadius {n k : ℕ} {P : ℤ[X]} (hn : 0 < n) (hkpos : 0 < k)
    (hm : P.Monic) (hdeg : P.natDegree = 2 * n) (hskew : P.IsSkewReciprocal n) {R : ℝ}
    (hR : 1 < R) (hSR : P.spectralRadius < R) (hk : Even k) :
    |(P.intPowerSum k : ℝ)| < (n : ℝ) * (R ^ k + R⁻¹ ^ k) :=
  abs_intPowerSum_lt_of_even hn hkpos hm hdeg hskew hR
    ((spectralRadius_lt_iff hm.ne_zero (zero_lt_one.trans hR)).mp hSR) hk

/-! #### Perron polynomials -/

/-- A polynomial `P : ℤ[X]` is a *Perron polynomial* if it is monic of degree `≥ 1` and admits a
simple real root `lam > 1` strictly dominating all other complex roots of `P`. -/
def IsPerronPoly (P : ℤ[X]) : Prop :=
  P.Monic ∧ 1 ≤ P.natDegree ∧
    ∃ lam : ℝ, 1 < lam ∧ aeval lam P = 0 ∧
      (P.map (Int.castRingHom ℂ)).rootMultiplicity (lam : ℂ) = 1 ∧
      ∀ z : ℂ, aeval z P = 0 → z ≠ (lam : ℂ) → ‖z‖ < lam

/-- Definitional unfolding of `Polynomial.IsPerronPoly`. -/
theorem isPerronPoly_def (P : ℤ[X]) :
    P.IsPerronPoly ↔
      P.Monic ∧ 1 ≤ P.natDegree ∧
        ∃ lam : ℝ, 1 < lam ∧ aeval lam P = 0 ∧
          (P.map (Int.castRingHom ℂ)).rootMultiplicity (lam : ℂ) = 1 ∧
          ∀ z : ℂ, aeval z P = 0 → z ≠ (lam : ℂ) → ‖z‖ < lam := Iff.rfl

@[simp, grind =]
theorem isPerronPoly_iff (P : ℤ[X]) :
    P.IsPerronPoly ↔ P.Monic ∧ 1 ≤ P.natDegree ∧ ∃ lam : ℝ, 1 < lam ∧ aeval lam P = 0 ∧
      (P.map (Int.castRingHom ℂ)).rootMultiplicity (lam : ℂ) = 1 ∧
      ∀ z : ℂ, aeval z P = 0 → z ≠ (lam : ℂ) → ‖z‖ < lam := Iff.rfl

/-- Every Perron polynomial is monic. -/
theorem IsPerronPoly.monic {P : ℤ[X]} (hP : P.IsPerronPoly) : P.Monic := hP.1

/-- Every Perron polynomial has degree at least `1`. -/
theorem IsPerronPoly.natDegree_pos {P : ℤ[X]} (hP : P.IsPerronPoly) : 1 ≤ P.natDegree := hP.2.1

private lemma IsPerronPoly.spectralRadius_eq {P : ℤ[X]} (hP : P.IsPerronPoly) {lam : ℝ}
    (h1 : 1 < lam) (hroot : aeval lam P = 0)
    (hdom : ∀ z : ℂ, aeval z P = 0 → z ≠ (lam : ℂ) → ‖z‖ < lam) :
    P.spectralRadius = lam := by
  have hlam_pos : 0 < lam := zero_lt_one.trans h1
  apply le_antisymm
  · rw [spectralRadius_le_iff hP.monic.ne_zero hlam_pos.le]
    intro z hz
    by_cases hzeq : z = (lam : ℂ)
    · rw [hzeq, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
    · exact (hdom z hz hzeq).le
  · calc lam = ‖(lam : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
      _ ≤ P.spectralRadius :=
        norm_le_spectralRadius_of_aeval_eq_zero hP.monic.ne_zero (aeval_ofReal_eq_zero hroot)

/-- The spectral radius of a Perron polynomial is strictly greater than `1`. -/
theorem IsPerronPoly.one_lt_spectralRadius {P : ℤ[X]} (hP : P.IsPerronPoly) :
    1 < P.spectralRadius := by
  obtain ⟨lam, h1, hroot, _, hdom⟩ := hP.2.2
  rwa [hP.spectralRadius_eq h1 hroot hdom]

/-- The spectral radius of a Perron polynomial is a real root of `P`. -/
theorem IsPerronPoly.aeval_spectralRadius_eq_zero {P : ℤ[X]} (hP : P.IsPerronPoly) :
    aeval P.spectralRadius P = 0 := by
  obtain ⟨lam, h1, hroot, _, hdom⟩ := hP.2.2
  rwa [hP.spectralRadius_eq h1 hroot hdom]

/-- The spectral radius of a Perron polynomial is a simple complex root of `P`. -/
theorem IsPerronPoly.rootMultiplicity_spectralRadius {P : ℤ[X]} (hP : P.IsPerronPoly) :
    (P.map (Int.castRingHom ℂ)).rootMultiplicity (P.spectralRadius : ℂ) = 1 := by
  obtain ⟨lam, h1, hroot, hmult, hdom⟩ := hP.2.2
  rwa [hP.spectralRadius_eq h1 hroot hdom]

/-- Every complex root of a Perron polynomial other than its spectral radius has strictly smaller
modulus. -/
theorem IsPerronPoly.norm_lt_spectralRadius_of_ne {P : ℤ[X]} (hP : P.IsPerronPoly) {z : ℂ}
    (hz : aeval z P = 0) (hne : z ≠ (P.spectralRadius : ℂ)) : ‖z‖ < P.spectralRadius := by
  obtain ⟨lam, h1, hroot, _, hdom⟩ := hP.2.2
  have heq := hP.spectralRadius_eq h1 hroot hdom
  rw [heq] at hne ⊢
  exact hdom z hz hne

/-- The spectral radius of any Perron polynomial is a Perron number (`Real.IsPerron`). -/
theorem IsPerronPoly.isPerron_spectralRadius {P : ℤ[X]} (hP : P.IsPerronPoly) :
    P.spectralRadius.IsPerron := by
  rw [Real.isPerron_iff]
  refine ⟨hP.one_lt_spectralRadius, ⟨P, hP.monic, hP.aeval_spectralRadius_eq_zero⟩,
    fun γ hγ hne ↦ hP.norm_lt_spectralRadius_of_ne ?_ hne⟩
  have hQ : aeval P.spectralRadius (P.map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap]; exact hP.aeval_spectralRadius_eq_zero
  obtain ⟨S, hS⟩ := minpoly.dvd ℚ P.spectralRadius hQ
  have hγQ : aeval γ (P.map (algebraMap ℤ ℚ)) = 0 := by
    rw [hS, map_mul, (mem_rootSet.mp hγ).2, zero_mul]
  rwa [aeval_map_algebraMap] at hγQ

/-- Positive witness: `X ^ 2 - X - 1 : ℤ[X]` is a Perron polynomial (with spectral radius the
golden ratio $(1 + \sqrt{5}) / 2$). -/
theorem isPerronPoly_X_sq_sub_X_sub_one : (X ^ 2 - X - 1 : ℤ[X]).IsPerronPoly := by
  have hm : (X ^ 2 - X - 1 : ℤ[X]).Monic := by
    rw [show (X ^ 2 - X - 1 : ℤ[X]) = X ^ 2 + (-X - 1) by ring]
    exact (monic_X_pow 2).add_of_left (by compute_degree!)
  have hdeg : (X ^ 2 - X - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  set ψ : ℝ := (1 - Real.sqrt 5) / 2
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgt1 : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hφ_ne_ψ : (φ : ℂ) ≠ (ψ : ℂ) := fun heq ↦ by
    have := Complex.ofReal_injective heq; simp only [φ, ψ] at this; linarith
  have hfac : (X ^ 2 - X - 1 : ℤ[X]).map (Int.castRingHom ℂ) =
      (X - C (φ : ℂ)) * (X - C (ψ : ℂ)) := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]
    have hsumC : C (φ : ℂ) + C (ψ : ℂ) = 1 := by
      rw [← map_add, ← Complex.ofReal_add, show φ + ψ = 1 by simp only [φ, ψ]; ring,
        Complex.ofReal_one, map_one]
    have hprodC : C (φ : ℂ) * C (ψ : ℂ) = -1 := by
      rw [← map_mul, ← Complex.ofReal_mul, show φ * ψ = -1 by simp only [φ, ψ]; nlinarith [hsq5],
        Complex.ofReal_neg, Complex.ofReal_one, map_neg, map_one]
    calc X ^ 2 - X - 1 = X ^ 2 - (C (φ : ℂ) + C (ψ : ℂ)) * X + C (φ : ℂ) * C (ψ : ℂ) := by
          rw [hsumC, hprodC]; ring
      _ = (X - C (φ : ℂ)) * (X - C (ψ : ℂ)) := by ring
  refine ⟨hm, by omega, φ, by simp only [φ]; linarith,
    by simp only [map_sub, map_pow, aeval_X, map_one, φ]; nlinarith [hsq5], ?_, ?_⟩
  · rw [hfac, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      rootMultiplicity_X_sub_C, ite_eq_left rfl, rootMultiplicity_X_sub_C, ite_eq_right hφ_ne_ψ]
  · intro z hz hne
    have hzr : eval z ((X ^ 2 - X - 1 : ℤ[X]).map (Int.castRingHom ℂ)) = 0 := by
      rw [eval_map]; exact hz
    rw [hfac, eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C, mul_eq_zero,
      sub_eq_zero, sub_eq_zero] at hzr
    rw [hzr.resolve_left hne, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by simp only [ψ]; linarith)]
    simp only [φ, ψ]; linarith

/-- Negative witness: `X ^ 2 - 1 : ℤ[X]` is not a Perron polynomial. -/
theorem not_isPerronPoly_X_sq_sub_one : ¬ (X ^ 2 - 1 : ℤ[X]).IsPerronPoly := by
  rintro ⟨_, _, lam, h1, hroot, _, _⟩
  simp only [map_sub, map_pow, aeval_X, map_one] at hroot
  nlinarith

/-- Non-vacuity witness for `Polynomial.IsPerronPoly`. -/
theorem exists_isPerronPoly : ∃ P : ℤ[X], P.IsPerronPoly :=
  ⟨X ^ 2 - X - 1, isPerronPoly_X_sq_sub_X_sub_one⟩

/-- Non-tautology witness for `Polynomial.IsPerronPoly`. -/
theorem exists_not_isPerronPoly : ∃ P : ℤ[X], ¬ P.IsPerronPoly :=
  ⟨X ^ 2 - 1, not_isPerronPoly_X_sq_sub_one⟩

end SpectralRadiusAndPerron

end Polynomial

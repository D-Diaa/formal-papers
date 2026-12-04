module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Vieta

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Interval.Set.Monotone
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Euler–Rayleigh Method and Alternating-Sign Newton Identities for Polynomials

This module develops the general algebraic and analytic theory of alternating-sign polynomial
coefficients, root power sums, alternating Newton identities, and the Euler–Rayleigh monotone
enclosures for the largest positive root of a split real polynomial:

1. **Alternating-sign coefficients and Vieta bridge (`Polynomial.altCoeff`)**: for `P : R[X]` over
   a commutative ring `R`, `P.altCoeff i` equals `(-1)^i * P.coeff (n - i)` for `i ≤ n`
   (`n = P.natDegree`) and `0` otherwise, recovering the alternating expansion
   `P = ∑ i ∈ range (n + 1), C ((-1)^i * b_i) * X^(n - i)` (`Polynomial.as_sum_range_altCoeff`)
   and identifying `P.altCoeff i = P.roots.esymm i` for monic split `P` over an integral domain
   (`Polynomial.Splits.altCoeff_eq_esymm_roots`, with `Polynomial.Splits.eq_prod_roots_of_monic`).
2. **Root power sums and alternating Newton identities (`Polynomial.rootPowerSum`)**: over an
   integral domain `R`, `P.rootPowerSum k = (P.roots.map (· ^ k)).sum` satisfies the alternating
   Newton recursion `p_r + ∑_{i=1}^{min(r-1, n)} (-1)^i p_{r-i} b_i + (-1)^r r b_r = 0`
   (`Polynomial.Splits.rootPowerSum_add_sum_Icc_min_altCoeff_eq_zero`, derived from
   `Multiset.mul_esymm_eq_sum`), its degree-free form, and explicit closed-form expressions for
   `p₁, p₂, p₃, p₄`.
3. **Extremal real roots and Euler–Rayleigh sequences**: for `P : ℝ[X]`, `Polynomial.maxRealRoot`
   and `Polynomial.minRealRoot` extract the largest and smallest real roots, while
   `Polynomial.eulerRayleighLower P k = p_k / p_{k-1}` and
   `Polynomial.eulerRayleighUpper P k = p_k^(1/k)` satisfy `ℓ_k(P) ≤ maxRealRoot P ≤ u_k(P)`,
   monotonicity on `Set.Ici 1`, and convergence to `maxRealRoot P` whenever `P` splits with degree
   `≥ 1` and positive roots, and strict inequalities and strict monotonicity when `P` has `≥ 2`
   simple positive roots.
4. **Sharpness and non-vacuity witnesses**: `X - 1` witnesses degree-1 equality throughout, while
   `(X - 1) * (X - 2)` witnesses strict inequalities and strict monotonicity in degree 2.

## Main declarations

- `Polynomial.altCoeff`, `Polynomial.altCoeff_def`, `Polynomial.as_sum_range_altCoeff`,
  `Polynomial.Splits.altCoeff_eq_esymm_roots`
- `Polynomial.rootPowerSum`, `Polynomial.rootPowerSum_def`, `Polynomial.Splits.rootPowerSum_zero`,
  `Polynomial.rootPowerSum_eq_sum_rootMultiplicity`
- `Polynomial.Splits.rootPowerSum_add_sum_Icc_min_altCoeff_eq_zero`,
  `Polynomial.Splits.rootPowerSum_add_sum_Icc_altCoeff_eq_zero`,
  `Polynomial.Splits.rootPowerSum_one_eq_altCoeff`,
  `Polynomial.Splits.rootPowerSum_two_eq_altCoeff`,
  `Polynomial.Splits.rootPowerSum_three_eq_altCoeff`,
  `Polynomial.Splits.rootPowerSum_four_eq_altCoeff`
- `Polynomial.maxRealRoot`, `Polynomial.minRealRoot`,
  `Polynomial.eulerRayleighLower`, `Polynomial.eulerRayleighUpper`
- `Polynomial.Splits.eulerRayleighLower_le_maxRealRoot`,
  `Polynomial.Splits.maxRealRoot_le_eulerRayleighUpper`,
  `Polynomial.Splits.monotoneOn_eulerRayleighLower`,
  `Polynomial.Splits.antitoneOn_eulerRayleighUpper`,
  `Polynomial.Splits.tendsto_eulerRayleighLower_maxRealRoot`,
  `Polynomial.Splits.tendsto_eulerRayleighUpper_maxRealRoot`
- `Polynomial.Splits.eulerRayleighLower_lt_maxRealRoot`,
  `Polynomial.Splits.maxRealRoot_lt_eulerRayleighUpper`,
  `Polynomial.Splits.strictMonoOn_eulerRayleighLower`,
  `Polynomial.Splits.strictAntiOn_eulerRayleighUpper`
- `Polynomial.eulerRayleighLower_X_sub_one`, `Polynomial.eulerRayleighUpper_X_sub_one`,
  `Polynomial.eulerRayleigh_witness_deg_two`
-/

@[expose] public section

open Filter Topology
open scoped Polynomial

namespace Polynomial

/-! ### Alternating-sign coefficients and Vieta bridge -/

section AltCoeff

variable {R : Type*} [CommRing R]

/-- The $i$-th alternating-sign coefficient $b_i(P)$ of a polynomial $P \in R[X]$ of degree $n$,
defined by $b_i(P) = (-1)^i [X^{n - i}] P$ for $i \le n$ and $b_i(P) = 0$ for $i > n$, so that
$P(X) = \sum_{i = 0}^n (-1)^i b_i(P) X^{n - i}$. -/
def altCoeff (P : R[X]) (i : ℕ) : R :=
  if i ≤ P.natDegree then (-1 : R) ^ i * P.coeff (P.natDegree - i) else 0

/-- Definitional unfolding of `Polynomial.altCoeff`. -/
theorem altCoeff_def (P : R[X]) (i : ℕ) :
    P.altCoeff i = if i ≤ P.natDegree then (-1 : R) ^ i * P.coeff (P.natDegree - i) else 0 := rfl

@[simp, grind =]
theorem altCoeff_of_le {P : R[X]} {i : ℕ} (hi : i ≤ P.natDegree) :
    P.altCoeff i = (-1 : R) ^ i * P.coeff (P.natDegree - i) :=
  ite_eq_left hi

@[simp, grind =]
theorem altCoeff_of_gt {P : R[X]} {i : ℕ} (hi : P.natDegree < i) : P.altCoeff i = 0 :=
  ite_eq_right (not_le.mpr hi)

@[grind =]
theorem altCoeff_zero (P : R[X]) : P.altCoeff 0 = P.leadingCoeff := by simp

@[grind =]
theorem Monic.altCoeff_zero {P : R[X]} (hP : P.Monic) : P.altCoeff 0 = 1 := by
  rw [Polynomial.altCoeff_zero, hP.leadingCoeff]

/-- Recovering a polynomial coefficient from its alternating-sign coefficient. -/
theorem coeff_natDegree_sub_eq_neg_one_pow_mul_altCoeff {P : R[X]} {i : ℕ} (hi : i ≤ P.natDegree) :
    P.coeff (P.natDegree - i) = (-1 : R) ^ i * P.altCoeff i := by
  rw [altCoeff_of_le hi, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Alternating-sign expansion $P(X) = \sum_{i = 0}^{\deg P} (-1)^i b_i(P) X^{\deg P - i}$. -/
theorem as_sum_range_altCoeff (P : R[X]) :
    P = ∑ i ∈ Finset.range (P.natDegree + 1),
      C ((-1 : R) ^ i * P.altCoeff i) * X ^ (P.natDegree - i) := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.add_sub_add_right, Nat.sub_zero, coeff_natDegree_sub_eq_neg_one_pow_mul_altCoeff hle]

/-- Vieta's identity in alternating-sign form: for a monic split polynomial $P$ over an integral
domain, `P.altCoeff i` equals the $i$-th elementary symmetric function of `P.roots` for every
`i : ℕ` (including `i > P.natDegree`, where both sides vanish). -/
theorem Splits.altCoeff_eq_esymm_roots [IsDomain R] {P : R[X]} (hs : P.Splits) (hm : P.Monic)
    (i : ℕ) : P.altCoeff i = P.roots.esymm i := by
  by_cases hi : i ≤ P.natDegree
  · have hcoeff := Polynomial.coeff_eq_esymm_roots_of_card hs.natDegree_eq_card_roots.symm
      (Nat.sub_le P.natDegree i)
    rw [hm.leadingCoeff, one_mul, Nat.sub_sub_self hi] at hcoeff
    rw [altCoeff_of_le hi, hcoeff, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_mul]
  · have hlt : P.natDegree < i := not_le.mp hi
    rw [altCoeff_of_gt hlt, Multiset.esymm_of_card_lt (hs.natDegree_eq_card_roots ▸ hlt)]

end AltCoeff

/-! ### Root power sums and alternating Newton identities -/

section RootPowerSum

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The $k$-th power sum $p_k(P) = \sum_{x \in \mathrm{roots}(P)} x^k$ of the roots of $P \in R[X]$
counted with multiplicity. -/
noncomputable def rootPowerSum (P : R[X]) (k : ℕ) : R :=
  (P.roots.map (· ^ k)).sum

/-- Definitional unfolding of `Polynomial.rootPowerSum`. -/
theorem rootPowerSum_def (P : R[X]) (k : ℕ) :
    P.rootPowerSum k = (P.roots.map (· ^ k)).sum := rfl

@[simp, grind =]
theorem rootPowerSum_zero_right (P : R[X]) : P.rootPowerSum 0 = (P.roots.card : R) := by
  simp [rootPowerSum_def]

/-- For a split polynomial $P$, the $0$-th root power sum equals its degree. -/
theorem Splits.rootPowerSum_zero {P : R[X]} (hs : P.Splits) :
    P.rootPowerSum 0 = (P.natDegree : R) := by
  rw [rootPowerSum_zero_right, hs.natDegree_eq_card_roots]

@[simp, grind =]
theorem rootPowerSum_one (P : R[X]) : P.rootPowerSum 1 = P.roots.sum := by
  simp [rootPowerSum_def]

/-- Rewriting `rootPowerSum` as a finite sum over distinct roots weighted by multiplicity. -/
theorem rootPowerSum_eq_sum_rootMultiplicity [DecidableEq R] (P : R[X]) (k : ℕ) :
    P.rootPowerSum k = ∑ x ∈ P.roots.toFinset, (P.rootMultiplicity x : R) * x ^ k := by
  rw [rootPowerSum_def, Finset.sum_multiset_map_count]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [P.count_roots, nsmul_eq_mul]

private lemma sum_antidiagonal_lt_eq_sum_Icc {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) {r : ℕ} (hr : 1 ≤ r) :
    (∑ a ∈ Finset.antidiagonal r with a.1 < r, f a.1 a.2) =
      f 0 r + ∑ i ∈ Finset.Icc 1 (r - 1), f i (r - i) := by
  have h1 : (∑ a ∈ Finset.antidiagonal r with a.1 < r, f a.1 a.2) =
      ∑ i ∈ Finset.range r, f i (r - i) := by
    refine Finset.sum_nbij' (fun a ↦ a.1) (fun i ↦ (i, r - i))
      (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
      (fun i hi ↦ by
        rw [Finset.mem_range] at hi; rw [Finset.mem_filter, Finset.mem_antidiagonal]
        exact ⟨Nat.add_sub_of_le hi.le, hi⟩)
      (fun a ha ↦ by
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha; ext <;> [rfl; (dsimp; omega)])
      (fun _ _ ↦ rfl)
      (fun a ha ↦ by
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha; rw [show a.2 = r - a.1 by omega])
  have hrange : Finset.range r = insert 0 (Finset.Icc 1 (r - 1)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [h1, hrange, Finset.sum_insert (by simp), Nat.sub_zero]

/-- **Alternating-sign Newton identities** (degree-free form): for any monic split polynomial
$P \in R[X]$ over an integral domain and any $r \ge 1$,
$p_r(P) + \sum_{i = 1}^{r - 1} (-1)^i p_{r - i}(P)\, b_i(P) + (-1)^r r\, b_r(P) = 0$. -/
theorem Splits.rootPowerSum_add_sum_Icc_altCoeff_eq_zero {P : R[X]} (hs : P.Splits) (hm : P.Monic)
    {r : ℕ} (hr : 1 ≤ r) :
    P.rootPowerSum r +
      ∑ i ∈ Finset.Icc 1 (r - 1), (-1 : R) ^ i * P.rootPowerSum (r - i) * P.altCoeff i +
      (-1 : R) ^ r * (r : R) * P.altCoeff r = 0 := by
  have hN := P.roots.mul_esymm_eq_sum r
  rw [sum_antidiagonal_lt_eq_sum_Icc (fun i j ↦ (-1 : R) ^ i * P.roots.esymm i *
    (P.roots.map (· ^ j)).sum) hr] at hN
  simp only [pow_zero, Multiset.esymm_zero, one_mul, ← rootPowerSum_def] at hN
  have hmul : (-1 : R) ^ (r + 1) * ((r : R) * P.roots.esymm r) =
      P.rootPowerSum r +
        ∑ i ∈ Finset.Icc 1 (r - 1), (-1 : R) ^ i * P.roots.esymm i * P.rootPowerSum (r - i) := by
    rw [hN, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have hsum : ∑ i ∈ Finset.Icc 1 (r - 1),
      (-1 : R) ^ i * P.rootPowerSum (r - i) * P.altCoeff i =
      ∑ i ∈ Finset.Icc 1 (r - 1),
      (-1 : R) ^ i * P.roots.esymm i * P.rootPowerSum (r - i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hs.altCoeff_eq_esymm_roots hm i]; ring
  rw [hsum, hs.altCoeff_eq_esymm_roots hm r, ← hmul, pow_succ]; ring

/-- **Alternating-sign Newton identities** (truncated at $\deg P$): for any monic split polynomial
$P \in R[X]$ of degree $n$ over an integral domain and any $r \ge 1$,
$p_r(P) + \sum_{i = 1}^{\min(r - 1, n)} (-1)^i p_{r - i}(P)\, b_i(P) + (-1)^r r\, b_r(P) = 0$. -/
theorem Splits.rootPowerSum_add_sum_Icc_min_altCoeff_eq_zero {P : R[X]} (hs : P.Splits)
    (hm : P.Monic) {r : ℕ} (hr : 1 ≤ r) :
    P.rootPowerSum r +
      ∑ i ∈ Finset.Icc 1 (min (r - 1) P.natDegree),
        (-1 : R) ^ i * P.rootPowerSum (r - i) * P.altCoeff i +
      (-1 : R) ^ r * (r : R) * P.altCoeff r = 0 := by
  have hsub : Finset.Icc 1 (min (r - 1) P.natDegree) ⊆ Finset.Icc 1 (r - 1) :=
    Finset.Icc_subset_Icc_right (min_le_left _ _)
  have hsum_eq : ∑ i ∈ Finset.Icc 1 (min (r - 1) P.natDegree),
      (-1 : R) ^ i * P.rootPowerSum (r - i) * P.altCoeff i =
      ∑ i ∈ Finset.Icc 1 (r - 1),
      (-1 : R) ^ i * P.rootPowerSum (r - i) * P.altCoeff i := by
    refine Finset.sum_subset hsub fun i hi hni ↦ ?_
    rw [Finset.mem_Icc] at hi hni
    rw [altCoeff_of_gt (by omega), mul_zero]
  rw [hsum_eq]
  exact hs.rootPowerSum_add_sum_Icc_altCoeff_eq_zero hm hr

/-- First root power sum: $p_1(P) = b_1(P)$ for any monic split polynomial $P$ (holding without
degree restriction because both sides vanish when $\deg P = 0$). -/
theorem Splits.rootPowerSum_one_eq_altCoeff {P : R[X]} (hs : P.Splits) (hm : P.Monic) :
    P.rootPowerSum 1 = P.altCoeff 1 := by
  rw [rootPowerSum_one, hs.altCoeff_eq_esymm_roots hm 1, Multiset.esymm_one]

/-- Second root power sum: $p_2(P) = b_1(P)^2 - 2 b_2(P)$ for any monic split polynomial $P$. -/
theorem Splits.rootPowerSum_two_eq_altCoeff {P : R[X]} (hs : P.Splits) (hm : P.Monic) :
    P.rootPowerSum 2 = P.altCoeff 1 ^ 2 - 2 * P.altCoeff 2 := by
  rw [rootPowerSum_def, P.roots.sum_map_pow_two_eq_esymm,
    hs.altCoeff_eq_esymm_roots hm 1, hs.altCoeff_eq_esymm_roots hm 2]

/-- Third root power sum: $p_3(P) = b_1(P)^3 - 3 b_1(P) b_2(P) + 3 b_3(P)$ for any monic split
polynomial $P$. -/
theorem Splits.rootPowerSum_three_eq_altCoeff {P : R[X]} (hs : P.Splits) (hm : P.Monic) :
    P.rootPowerSum 3 =
      P.altCoeff 1 ^ 3 - 3 * P.altCoeff 1 * P.altCoeff 2 + 3 * P.altCoeff 3 := by
  rw [rootPowerSum_def, P.roots.sum_map_pow_three_eq_esymm,
    hs.altCoeff_eq_esymm_roots hm 1, hs.altCoeff_eq_esymm_roots hm 2,
    hs.altCoeff_eq_esymm_roots hm 3]

/-- Fourth root power sum:
$p_4(P) = b_1(P)^4 - 4 b_1(P)^2 b_2(P) + 2 b_2(P)^2 + 4 b_1(P) b_3(P) - 4 b_4(P)$
for any monic split polynomial $P$. -/
theorem Splits.rootPowerSum_four_eq_altCoeff {P : R[X]} (hs : P.Splits) (hm : P.Monic) :
    P.rootPowerSum 4 =
      P.altCoeff 1 ^ 4 - 4 * P.altCoeff 1 ^ 2 * P.altCoeff 2 + 2 * P.altCoeff 2 ^ 2 +
        4 * P.altCoeff 1 * P.altCoeff 3 - 4 * P.altCoeff 4 := by
  have h4 := hs.rootPowerSum_add_sum_Icc_altCoeff_eq_zero hm (r := 4) (by omega)
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [show 4 - 1 = 3 from rfl, hIcc] at h4
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Nat.reduceSub,
    hs.rootPowerSum_one_eq_altCoeff hm, hs.rootPowerSum_two_eq_altCoeff hm,
    hs.rootPowerSum_three_eq_altCoeff hm] at h4
  linear_combination h4

/-- Explicit first root power sum under $1 \le \deg P$ in raw polynomial coefficients. -/
theorem Splits.rootPowerSum_one_eq_altCoeff_of_le {P : R[X]} (hs : P.Splits) (hm : P.Monic)
    (hdeg : 1 ≤ P.natDegree) : P.rootPowerSum 1 = (-1 : R) * P.coeff (P.natDegree - 1) := by
  rw [hs.rootPowerSum_one_eq_altCoeff hm, altCoeff_of_le hdeg, pow_one]

/-- Explicit second root power sum under $2 \le \deg P$ in raw polynomial coefficients. -/
theorem Splits.rootPowerSum_two_eq_altCoeff_of_le {P : R[X]} (hs : P.Splits) (hm : P.Monic)
    (hdeg : 2 ≤ P.natDegree) :
    P.rootPowerSum 2 =
      ((-1 : R) * P.coeff (P.natDegree - 1)) ^ 2 - 2 * P.coeff (P.natDegree - 2) := by
  rw [hs.rootPowerSum_two_eq_altCoeff hm, altCoeff_of_le (by omega : 1 ≤ P.natDegree),
    altCoeff_of_le hdeg, pow_one]; ring

/-- Explicit third root power sum under $3 \le \deg P$ in raw polynomial coefficients. -/
theorem Splits.rootPowerSum_three_eq_altCoeff_of_le {P : R[X]} (hs : P.Splits) (hm : P.Monic)
    (hdeg : 3 ≤ P.natDegree) :
    P.rootPowerSum 3 =
      ((-1 : R) * P.coeff (P.natDegree - 1)) ^ 3 -
        3 * ((-1 : R) * P.coeff (P.natDegree - 1)) * P.coeff (P.natDegree - 2) +
        3 * ((-1 : R) * P.coeff (P.natDegree - 3)) := by
  rw [hs.rootPowerSum_three_eq_altCoeff hm, altCoeff_of_le (by omega : 1 ≤ P.natDegree),
    altCoeff_of_le (by omega : 2 ≤ P.natDegree), altCoeff_of_le hdeg, pow_one]; ring

/-- Explicit fourth root power sum under $4 \le \deg P$ in raw polynomial coefficients. -/
theorem Splits.rootPowerSum_four_eq_altCoeff_of_le {P : R[X]} (hs : P.Splits) (hm : P.Monic)
    (hdeg : 4 ≤ P.natDegree) :
    P.rootPowerSum 4 =
      ((-1 : R) * P.coeff (P.natDegree - 1)) ^ 4 -
        4 * ((-1 : R) * P.coeff (P.natDegree - 1)) ^ 2 * P.coeff (P.natDegree - 2) +
        2 * P.coeff (P.natDegree - 2) ^ 2 +
        4 * ((-1 : R) * P.coeff (P.natDegree - 1)) * ((-1 : R) * P.coeff (P.natDegree - 3)) -
        4 * P.coeff (P.natDegree - 4) := by
  rw [hs.rootPowerSum_four_eq_altCoeff hm, altCoeff_of_le (by omega : 1 ≤ P.natDegree),
    altCoeff_of_le (by omega : 2 ≤ P.natDegree), altCoeff_of_le (by omega : 3 ≤ P.natDegree),
    altCoeff_of_le hdeg, pow_one]; ring

end RootPowerSum

/-! ### Extremal real roots and Euler–Rayleigh sequences -/

section RealEulerRayleigh

/-- The largest real root of a polynomial $P \in \mathbb{R}[X]$, defaulting to $0$ when $P$ has no
real roots. -/
noncomputable def maxRealRoot (P : ℝ[X]) : ℝ :=
  if h : P.roots.toFinset.Nonempty then P.roots.toFinset.max' h else 0

/-- The smallest real root of a polynomial $P \in \mathbb{R}[X]$, defaulting to $0$ when $P$ has no
real roots. -/
noncomputable def minRealRoot (P : ℝ[X]) : ℝ :=
  if h : P.roots.toFinset.Nonempty then P.roots.toFinset.min' h else 0

/-- Definitional unfolding of `Polynomial.maxRealRoot`. -/
theorem maxRealRoot_def (P : ℝ[X]) :
    P.maxRealRoot = if h : P.roots.toFinset.Nonempty then P.roots.toFinset.max' h else 0 := rfl

/-- Definitional unfolding of `Polynomial.minRealRoot`. -/
theorem minRealRoot_def (P : ℝ[X]) :
    P.minRealRoot = if h : P.roots.toFinset.Nonempty then P.roots.toFinset.min' h else 0 := rfl

/-- A split real polynomial of positive degree has a nonempty set of real roots. -/
theorem Splits.roots_toFinset_nonempty {P : ℝ[X]} (hs : P.Splits) (hdeg : 1 ≤ P.natDegree) :
    P.roots.toFinset.Nonempty := by
  have hcard : 0 < P.roots.card := by rw [← hs.natDegree_eq_card_roots]; omega
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  exact ⟨x, Multiset.mem_toFinset.mpr hx⟩

/-- For a split real polynomial of degree at least $1$, `P.maxRealRoot` is a root of `P`. -/
theorem Splits.maxRealRoot_mem_roots {P : ℝ[X]} (hs : P.Splits) (hdeg : 1 ≤ P.natDegree) :
    P.maxRealRoot ∈ P.roots := by
  have hne := hs.roots_toFinset_nonempty hdeg
  rw [maxRealRoot_def, dite_eq_left hne]
  exact Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)

/-- Every root of $P \in \mathbb{R}[X]$ is bounded above by `P.maxRealRoot`. -/
theorem le_maxRealRoot_of_mem_roots {P : ℝ[X]} {x : ℝ} (hx : x ∈ P.roots) : x ≤ P.maxRealRoot := by
  have hne : P.roots.toFinset.Nonempty := ⟨x, Multiset.mem_toFinset.mpr hx⟩
  rw [maxRealRoot_def, dite_eq_left hne]
  exact Finset.le_max' _ x (Multiset.mem_toFinset.mpr hx)

/-- If a split real polynomial of degree $\ge 1$ has strictly positive roots, then `P.maxRealRoot`
is strictly positive. -/
theorem Splits.maxRealRoot_pos {P : ℝ[X]} (hs : P.Splits) (hdeg : 1 ≤ P.natDegree)
    (hpos : ∀ x ∈ P.roots, 0 < x) : 0 < P.maxRealRoot :=
  hpos _ (hs.maxRealRoot_mem_roots hdeg)

/-- For a split real polynomial of degree at least $1$, `P.minRealRoot` is a root of `P`. -/
theorem Splits.minRealRoot_mem_roots {P : ℝ[X]} (hs : P.Splits) (hdeg : 1 ≤ P.natDegree) :
    P.minRealRoot ∈ P.roots := by
  have hne := hs.roots_toFinset_nonempty hdeg
  rw [minRealRoot_def, dite_eq_left hne]
  exact Multiset.mem_toFinset.mp (Finset.min'_mem _ hne)

/-- `P.minRealRoot` is a lower bound for every root of $P \in \mathbb{R}[X]$. -/
theorem minRealRoot_le_of_mem_roots {P : ℝ[X]} {x : ℝ} (hx : x ∈ P.roots) : P.minRealRoot ≤ x := by
  have hne : P.roots.toFinset.Nonempty := ⟨x, Multiset.mem_toFinset.mpr hx⟩
  rw [minRealRoot_def, dite_eq_left hne]
  exact Finset.min'_le _ x (Multiset.mem_toFinset.mpr hx)

/-- If a split real polynomial of degree $\ge 1$ has strictly positive roots, then `P.minRealRoot`
is strictly positive. -/
theorem Splits.minRealRoot_pos {P : ℝ[X]} (hs : P.Splits) (hdeg : 1 ≤ P.natDegree)
    (hpos : ∀ x ∈ P.roots, 0 < x) : 0 < P.minRealRoot :=
  hpos _ (hs.minRealRoot_mem_roots hdeg)

/-- A split real polynomial of degree at least $2$ with simple roots admits a root strictly smaller
than `P.maxRealRoot`. -/
theorem Splits.exists_mem_roots_lt_maxRealRoot {P : ℝ[X]} (hs : P.Splits) (hnodup : P.roots.Nodup)
    (hdeg : 2 ≤ P.natDegree) : ∃ y ∈ P.roots, y < P.maxRealRoot := by
  have hcard : 2 ≤ P.roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hs.natDegree_eq_card_roots]; exact hdeg
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < P.roots.toFinset.card)
  rw [Multiset.mem_toFinset] at ha hb
  rcases lt_or_eq_of_le (le_maxRealRoot_of_mem_roots ha) with hlt | heq
  · exact ⟨a, ha, hlt⟩
  · exact ⟨b, hb, lt_of_le_of_ne (le_maxRealRoot_of_mem_roots hb) (by rw [← heq]; exact hab.symm)⟩

/-- The $k$-th lower Euler–Rayleigh approximant $\ell_k(P) = p_k(P) / p_{k - 1}(P)$ for
$P \in \mathbb{R}[X]$ and $k \in \mathbb{N}$ (intended for $k \ge 1$). -/
noncomputable def eulerRayleighLower (P : ℝ[X]) (k : ℕ) : ℝ :=
  P.rootPowerSum k / P.rootPowerSum (k - 1)

/-- The $k$-th upper Euler–Rayleigh approximant $u_k(P) = p_k(P)^{1/k}$ for
$P \in \mathbb{R}[X]$ and $k \in \mathbb{N}$ (intended for $k \ge 1$). -/
noncomputable def eulerRayleighUpper (P : ℝ[X]) (k : ℕ) : ℝ :=
  (P.rootPowerSum k) ^ ((k : ℝ)⁻¹)

/-- Definitional unfolding of `Polynomial.eulerRayleighLower`. -/
theorem eulerRayleighLower_def (P : ℝ[X]) (k : ℕ) :
    P.eulerRayleighLower k = P.rootPowerSum k / P.rootPowerSum (k - 1) := rfl

/-- Definitional unfolding of `Polynomial.eulerRayleighUpper`. -/
theorem eulerRayleighUpper_def (P : ℝ[X]) (k : ℕ) :
    P.eulerRayleighUpper k = (P.rootPowerSum k) ^ ((k : ℝ)⁻¹) := rfl

/-- Every root power sum $p_k(P)$ of a split positive-root real polynomial of degree $\ge 1$ is
strictly positive. -/
theorem Splits.rootPowerSum_pos {P : ℝ[X]} (hs : P.Splits) (hdeg : 1 ≤ P.natDegree)
    (hpos : ∀ x ∈ P.roots, 0 < x) (k : ℕ) : 0 < P.rootPowerSum k := by
  have hx := hs.maxRealRoot_mem_roots hdeg
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hx
  rw [rootPowerSum_def, ht, Multiset.map_cons, Multiset.sum_cons]
  have h1 : 0 < P.maxRealRoot ^ k := pow_pos (hpos _ hx) k
  have h2 : 0 ≤ (t.map (· ^ k)).sum := Multiset.sum_nonneg fun y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
    exact pow_nonneg (hpos z (ht ▸ Multiset.mem_cons_of_mem hz)).le k
  linarith

/-- For any polynomial $P \in \mathbb{R}[X]$ with nonnegative roots, $x^k \le p_k(P)$ for every
root $x \in P.\mathrm{roots}$. -/
theorem pow_le_rootPowerSum_of_mem_roots {P : ℝ[X]} (hnonneg : ∀ y ∈ P.roots, 0 ≤ y) {x : ℝ}
    (hx : x ∈ P.roots) (k : ℕ) : x ^ k ≤ P.rootPowerSum k := by
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hx
  rw [rootPowerSum_def, ht, Multiset.map_cons, Multiset.sum_cons]
  have h2 : 0 ≤ (t.map (· ^ k)).sum := Multiset.sum_nonneg fun y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
    exact pow_nonneg (hnonneg z (ht ▸ Multiset.mem_cons_of_mem hz)) k
  linarith

private lemma rootPowerSum_le_maxRealRoot_mul {P : ℝ[X]} (hpos : ∀ x ∈ P.roots, 0 < x)
    {k : ℕ} (hk : 1 ≤ k) : P.rootPowerSum k ≤ P.maxRealRoot * P.rootPowerSum (k - 1) := by
  rw [rootPowerSum_eq_sum_rootMultiplicity, rootPowerSum_eq_sum_rootMultiplicity, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have hxm : x ∈ P.roots := Multiset.mem_toFinset.mp hx
  have hpow : x ^ k = x * x ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [hpow, show P.maxRealRoot * ((P.rootMultiplicity x : ℝ) * x ^ (k - 1)) =
    (P.rootMultiplicity x : ℝ) * (P.maxRealRoot * x ^ (k - 1)) by ring, ← mul_assoc,
    mul_assoc (P.rootMultiplicity x : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_maxRealRoot_of_mem_roots hxm) (pow_nonneg (hpos x hxm).le _))
    (Nat.cast_nonneg _)

/-- Non-strict lower Euler–Rayleigh bound: $\ell_k(P) \le x_{\max}(P)$ for every $k \ge 1$ and
every split real polynomial $P$ of degree $\ge 1$ with positive roots. -/
theorem Splits.eulerRayleighLower_le_maxRealRoot {P : ℝ[X]} (hs : P.Splits)
    (hdeg : 1 ≤ P.natDegree) (hpos : ∀ x ∈ P.roots, 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    P.eulerRayleighLower k ≤ P.maxRealRoot := by
  rw [eulerRayleighLower_def, div_le_iff₀ (hs.rootPowerSum_pos hdeg hpos (k - 1))]
  exact rootPowerSum_le_maxRealRoot_mul hpos hk

/-- Non-strict upper Euler–Rayleigh bound: $x_{\max}(P) \le u_k(P)$ for every $k \ge 1$ and
every split real polynomial $P$ of degree $\ge 1$ with positive roots. -/
theorem Splits.maxRealRoot_le_eulerRayleighUpper {P : ℝ[X]} (hs : P.Splits)
    (hdeg : 1 ≤ P.natDegree) (hpos : ∀ x ∈ P.roots, 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    P.maxRealRoot ≤ P.eulerRayleighUpper k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hmpos : 0 < P.maxRealRoot := hs.maxRealRoot_pos hdeg hpos
  have hpow : P.maxRealRoot ^ k ≤ P.rootPowerSum k :=
    pow_le_rootPowerSum_of_mem_roots (fun y hy ↦ (hpos y hy).le) (hs.maxRealRoot_mem_roots hdeg) k
  rw [eulerRayleighUpper_def]
  calc P.maxRealRoot
      = (P.maxRealRoot ^ (k : ℝ)) ^ ((k : ℝ)⁻¹) := by
          rw [Real.rpow_rpow_inv hmpos.le hkpos.ne']
    _ = (P.maxRealRoot ^ k) ^ ((k : ℝ)⁻¹) := by rw [Real.rpow_natCast]
    _ ≤ (P.rootPowerSum k) ^ ((k : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg hmpos.le k) hpow (inv_nonneg.mpr hkpos.le)

/-- Lagrange's identity for the Cauchy–Schwarz gap `p_{k-1} p_{k+1} - p_k^2` on root power sums. -/
private lemma rootPowerSum_cauchy_gap (P : ℝ[X]) {k : ℕ} (hk : 1 ≤ k) :
    2 * (P.rootPowerSum (k - 1) * P.rootPowerSum (k + 1) - P.rootPowerSum k ^ 2) =
      ∑ x ∈ P.roots.toFinset, ∑ y ∈ P.roots.toFinset,
        (P.rootMultiplicity x : ℝ) * (P.rootMultiplicity y : ℝ) *
          x ^ (k - 1) * y ^ (k - 1) * (x - y) ^ 2 := by
  have hk0 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hk1 : k - 1 + 2 = k + 1 := by omega
  have hterm : ∀ x y : ℝ,
      (P.rootMultiplicity x : ℝ) * (P.rootMultiplicity y : ℝ) *
        x ^ (k - 1) * y ^ (k - 1) * (x - y) ^ 2 =
      ((P.rootMultiplicity x : ℝ) * x ^ (k + 1)) * ((P.rootMultiplicity y : ℝ) * y ^ (k - 1)) +
      ((P.rootMultiplicity x : ℝ) * x ^ (k - 1)) * ((P.rootMultiplicity y : ℝ) * y ^ (k + 1)) -
      2 * (((P.rootMultiplicity x : ℝ) * x ^ k) * ((P.rootMultiplicity y : ℝ) * y ^ k)) := by
    intro x y
    have hx1 : x ^ k = x ^ (k - 1) * x := by rw [← pow_succ, hk0]
    have hx2 : x ^ (k + 1) = x ^ (k - 1) * x ^ 2 := by rw [← pow_add, hk1]
    have hy1 : y ^ k = y ^ (k - 1) * y := by rw [← pow_succ, hk0]
    have hy2 : y ^ (k + 1) = y ^ (k - 1) * y ^ 2 := by rw [← pow_add, hk1]
    rw [hx1, hx2, hy1, hy2]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← rootPowerSum_eq_sum_rootMultiplicity]
  ring

private lemma rootPowerSum_sq_le {P : ℝ[X]} (hpos : ∀ x ∈ P.roots, 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    P.rootPowerSum k ^ 2 ≤ P.rootPowerSum (k - 1) * P.rootPowerSum (k + 1) := by
  have hnonneg : 0 ≤ ∑ x ∈ P.roots.toFinset, ∑ y ∈ P.roots.toFinset,
      (P.rootMultiplicity x : ℝ) * (P.rootMultiplicity y : ℝ) *
        x ^ (k - 1) * y ^ (k - 1) * (x - y) ^ 2 := by
    refine Finset.sum_nonneg fun x hx ↦ Finset.sum_nonneg fun y hy ↦ ?_
    have hxp : 0 < x := hpos x (Multiset.mem_toFinset.mp hx)
    have hyp : 0 < y := hpos y (Multiset.mem_toFinset.mp hy)
    positivity
  linarith [rootPowerSum_cauchy_gap P hk]

private lemma rootPowerSum_sq_lt {P : ℝ[X]} (hs : P.Splits) (hnodup : P.roots.Nodup)
    (hdeg : 2 ≤ P.natDegree) (hpos : ∀ x ∈ P.roots, 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    P.rootPowerSum k ^ 2 < P.rootPowerSum (k - 1) * P.rootPowerSum (k + 1) := by
  obtain ⟨y, hy, hylt⟩ := hs.exists_mem_roots_lt_maxRealRoot hnodup hdeg
  have hx := hs.maxRealRoot_mem_roots (by omega)
  let f : ℝ → ℝ → ℝ := fun a b ↦
    (P.rootMultiplicity a : ℝ) * (P.rootMultiplicity b : ℝ) *
      a ^ (k - 1) * b ^ (k - 1) * (a - b) ^ 2
  have hf_nonneg : ∀ a ∈ P.roots.toFinset, ∀ b ∈ P.roots.toFinset, 0 ≤ f a b := fun a ha b hb ↦ by
    have := hpos a (Multiset.mem_toFinset.mp ha); have := hpos b (Multiset.mem_toFinset.mp hb)
    dsimp [f]; positivity
  have hPne : P ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hpos_term : 0 < f P.maxRealRoot y := by
    have : (0 : ℝ) < (P.rootMultiplicity P.maxRealRoot : ℝ) :=
      Nat.cast_pos.mpr ((rootMultiplicity_pos hPne).mpr (isRoot_of_mem_roots hx))
    have : (0 : ℝ) < (P.rootMultiplicity y : ℝ) :=
      Nat.cast_pos.mpr ((rootMultiplicity_pos hPne).mpr (isRoot_of_mem_roots hy))
    have := hpos _ hx; have := hpos y hy; have := sub_pos.mpr hylt
    dsimp [f]; positivity
  have hinner := Finset.single_le_sum
    (fun b hb ↦ hf_nonneg P.maxRealRoot (Multiset.mem_toFinset.mpr hx) b hb)
    (Multiset.mem_toFinset.mpr hy)
  have houter := Finset.single_le_sum
    (fun a ha ↦ Finset.sum_nonneg fun b hb ↦ hf_nonneg a ha b hb)
    (Multiset.mem_toFinset.mpr hx)
  linarith [rootPowerSum_cauchy_gap P hk, lt_of_lt_of_le hpos_term (hinner.trans houter)]

/-- For a split real polynomial of degree $\ge 1$ with positive roots, the lower Euler–Rayleigh
sequence $k \mapsto \ell_k(P)$ is monotone nondecreasing on $\{k \in \mathbb{N} \mid k \ge 1\}$. -/
theorem Splits.monotoneOn_eulerRayleighLower {P : ℝ[X]} (hs : P.Splits)
    (hdeg : 1 ≤ P.natDegree) (hpos : ∀ x ∈ P.roots, 0 < x) :
    MonotoneOn P.eulerRayleighLower (Set.Ici 1) := by
  refine monotoneOn_of_le_succ Set.ordConnected_Ici fun k _ hk _ ↦ ?_
  change P.eulerRayleighLower k ≤ P.eulerRayleighLower (k + 1)
  rw [eulerRayleighLower_def, eulerRayleighLower_def, Nat.add_sub_cancel,
    div_le_div_iff₀ (hs.rootPowerSum_pos hdeg hpos (k - 1)) (hs.rootPowerSum_pos hdeg hpos k)]
  linarith [rootPowerSum_sq_le hpos hk]

private lemma eulerRayleighUpper_pow_mul_succ {P : ℝ[X]} (hs : P.Splits)
    (hdeg : 1 ≤ P.natDegree) (hpos : ∀ x ∈ P.roots, 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    P.eulerRayleighUpper (k + 1) ^ ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) =
      P.rootPowerSum (k + 1) ^ k ∧
    P.eulerRayleighUpper k ^ ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) =
      P.rootPowerSum k ^ (k + 1) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkspos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · rw [eulerRayleighUpper_def, ← Real.rpow_mul (hs.rootPowerSum_pos hdeg hpos (k + 1)).le,
      show (((k + 1 : ℕ) : ℝ))⁻¹ * ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) = (k : ℝ) by field_simp,
      Real.rpow_natCast]
  · rw [eulerRayleighUpper_def, ← Real.rpow_mul (hs.rootPowerSum_pos hdeg hpos k).le,
      show (k : ℝ)⁻¹ * ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) by field_simp,
      Real.rpow_natCast]

/-- For a split real polynomial of degree $\ge 1$ with positive roots, the upper Euler–Rayleigh
sequence $k \mapsto u_k(P)$ is antitone (nonincreasing) on $\{k \in \mathbb{N} \mid k \ge 1\}$. -/
theorem Splits.antitoneOn_eulerRayleighUpper {P : ℝ[X]} (hs : P.Splits)
    (hdeg : 1 ≤ P.natDegree) (hpos : ∀ x ∈ P.roots, 0 < x) :
    AntitoneOn P.eulerRayleighUpper (Set.Ici 1) := by
  refine antitoneOn_of_succ_le Set.ordConnected_Ici fun k _ hk _ ↦ ?_
  have hk1 : 1 ≤ k := hk
  change P.eulerRayleighUpper (k + 1) ≤ P.eulerRayleighUpper k
  have hp_k := hs.rootPowerSum_pos hdeg hpos k
  have hp_s := hs.rootPowerSum_pos hdeg hpos (k + 1)
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hprod : (0 : ℝ) < (k : ℝ) * ((k + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨hlhs, hrhs⟩ := eulerRayleighUpper_pow_mul_succ hs hdeg hpos hk1
  have hu_k : 0 < P.eulerRayleighUpper k := Real.rpow_pos_of_pos hp_k _
  have hu_s : 0 < P.eulerRayleighUpper (k + 1) := Real.rpow_pos_of_pos hp_s _
  rw [← Real.rpow_le_rpow_iff hu_s.le hu_k.le hprod, hlhs, hrhs]
  have hmul : P.rootPowerSum (k + 1) ≤ P.eulerRayleighUpper k * P.rootPowerSum k :=
    (rootPowerSum_le_maxRealRoot_mul hpos (Nat.succ_le_succ (Nat.zero_le k))).trans
      (mul_le_mul_of_nonneg_right (hs.maxRealRoot_le_eulerRayleighUpper hdeg hpos hk1) hp_k.le)
  have hu_pow : P.eulerRayleighUpper k ^ k = P.rootPowerSum k := by
    rw [eulerRayleighUpper_def, ← Real.rpow_natCast, Real.rpow_inv_rpow hp_k.le hkpos.ne']
  calc P.rootPowerSum (k + 1) ^ k
      ≤ (P.eulerRayleighUpper k * P.rootPowerSum k) ^ k := pow_le_pow_left₀ hp_s.le hmul k
    _ = P.eulerRayleighUpper k ^ k * P.rootPowerSum k ^ k := mul_pow _ _ k
    _ = P.rootPowerSum k ^ (k + 1) := by rw [hu_pow, ← pow_succ']

/-- Convergence of the upper Euler–Rayleigh sequence: $u_k(P) \to x_{\max}(P)$ as $k \to \infty$
for every split real polynomial of degree $\ge 1$ with positive roots. -/
theorem Splits.tendsto_eulerRayleighUpper_maxRealRoot {P : ℝ[X]} (hs : P.Splits)
    (hdeg : 1 ≤ P.natDegree) (hpos : ∀ x ∈ P.roots, 0 < x) :
    Tendsto P.eulerRayleighUpper atTop (𝓝 P.maxRealRoot) := by
  have hmpos : 0 < P.maxRealRoot := hs.maxRealRoot_pos hdeg hpos
  have hnpos : (0 : ℝ) < (P.natDegree : ℝ) := by positivity
  have hupper_lim : Tendsto (fun k : ℕ ↦ ((P.natDegree : ℝ) ^ ((k : ℝ)⁻¹)) * P.maxRealRoot)
      atTop (𝓝 P.maxRealRoot) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ)⁻¹)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hrpow : Tendsto (fun k : ℕ ↦ (P.natDegree : ℝ) ^ ((k : ℝ)⁻¹)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.rpow_zero] using
        (Real.continuousAt_const_rpow (a := (P.natDegree : ℝ)) (b := 0) hnpos.ne').tendsto.comp
          hinv
    simpa only [one_mul] using hrpow.mul tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (by filter_upwards [eventually_ge_atTop 1] with k hk
        exact hs.maxRealRoot_le_eulerRayleighUpper hdeg hpos hk) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hpk_le : P.rootPowerSum k ≤ (P.natDegree : ℝ) * P.maxRealRoot ^ k := by
    rw [rootPowerSum_eq_sum_rootMultiplicity]
    calc ∑ x ∈ P.roots.toFinset, (P.rootMultiplicity x : ℝ) * x ^ k
        ≤ ∑ x ∈ P.roots.toFinset, (P.rootMultiplicity x : ℝ) * P.maxRealRoot ^ k :=
          Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hpos x (Multiset.mem_toFinset.mp hx)).le
              (le_maxRealRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)) k) (Nat.cast_nonneg _)
      _ = (P.natDegree : ℝ) * P.maxRealRoot ^ k := by
          have h0 := P.rootPowerSum_eq_sum_rootMultiplicity 0
          simp only [pow_zero, mul_one] at h0
          rw [← Finset.sum_mul, ← h0, hs.rootPowerSum_zero]
  rw [eulerRayleighUpper_def]
  calc (P.rootPowerSum k) ^ ((k : ℝ)⁻¹)
      ≤ ((P.natDegree : ℝ) * P.maxRealRoot ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (hs.rootPowerSum_pos hdeg hpos k).le hpk_le (inv_nonneg.mpr hkpos.le)
    _ = (P.natDegree : ℝ) ^ ((k : ℝ)⁻¹) * (P.maxRealRoot ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.mul_rpow hnpos.le (pow_nonneg hmpos.le k)
    _ = (P.natDegree : ℝ) ^ ((k : ℝ)⁻¹) * P.maxRealRoot := by
        rw [← Real.rpow_natCast, Real.rpow_rpow_inv hmpos.le hkpos.ne']

/-- Convergence of the lower Euler–Rayleigh sequence: $\ell_k(P) \to x_{\max}(P)$ as $k \to \infty$
for every split real polynomial of degree $\ge 1$ with positive roots. -/
theorem Splits.tendsto_eulerRayleighLower_maxRealRoot {P : ℝ[X]} (hs : P.Splits)
    (hdeg : 1 ≤ P.natDegree) (hpos : ∀ x ∈ P.roots, 0 < x) :
    Tendsto P.eulerRayleighLower atTop (𝓝 P.maxRealRoot) := by
  have hmpos : 0 < P.maxRealRoot := hs.maxRealRoot_pos hdeg hpos
  let f : ℕ → ℝ := fun k ↦
    ∑ x ∈ P.roots.toFinset, (P.rootMultiplicity x : ℝ) * (x / P.maxRealRoot) ^ k
  have hf_eq : ∀ k : ℕ, P.rootPowerSum k = P.maxRealRoot ^ k * f k := fun k ↦ by
    rw [rootPowerSum_eq_sum_rootMultiplicity, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [div_pow, show P.maxRealRoot ^ k * ((P.rootMultiplicity x : ℝ) * (x ^ k / P.maxRealRoot ^ k))
      = (P.rootMultiplicity x : ℝ) * x ^ k by field_simp]
  have hPne : P ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hmult_pos : (0 : ℝ) < (P.rootMultiplicity P.maxRealRoot : ℝ) :=
    Nat.cast_pos.mpr ((rootMultiplicity_pos hPne).mpr
      (isRoot_of_mem_roots (hs.maxRealRoot_mem_roots hdeg)))
  have hf_lim : Tendsto f atTop (𝓝 (P.rootMultiplicity P.maxRealRoot : ℝ)) := by
    have hsum_lim : Tendsto (fun k : ℕ ↦ ∑ x ∈ P.roots.toFinset,
        (P.rootMultiplicity x : ℝ) * (x / P.maxRealRoot) ^ k) atTop
        (𝓝 (∑ x ∈ P.roots.toFinset,
          if x = P.maxRealRoot then (P.rootMultiplicity x : ℝ) else 0)) := by
      refine tendsto_finsetSum P.roots.toFinset fun x hx ↦ ?_
      by_cases hxeq : x = P.maxRealRoot
      · subst hxeq; simp only [div_self hmpos.ne', one_pow, mul_one, ↓reduceIte]
        exact tendsto_const_nhds
      · simp only [hxeq, ↓reduceIte]
        have hxm : x ∈ P.roots := Multiset.mem_toFinset.mp hx
        have hlt : x / P.maxRealRoot < 1 :=
          (div_lt_one hmpos).mpr (lt_of_le_of_ne (le_maxRealRoot_of_mem_roots hxm) hxeq)
        have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hpos x hxm).le hmpos.le) hlt
        simpa only [mul_zero] using tendsto_const_nhds.mul hpow
    rwa [Finset.sum_ite_eq' _ _ (fun x ↦ (P.rootMultiplicity x : ℝ)),
      ite_eq_left (Multiset.mem_toFinset.mpr (hs.maxRealRoot_mem_roots hdeg))] at hsum_lim
  have hf_shift : Tendsto (fun k : ℕ ↦ f (k - 1)) atTop
      (𝓝 (P.rootMultiplicity P.maxRealRoot : ℝ)) :=
    hf_lim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun a ha ↦ by omega⟩)
  have hdiv : Tendsto (fun k : ℕ ↦ P.maxRealRoot * (f k / f (k - 1))) atTop (𝓝 P.maxRealRoot) := by
    have hq : Tendsto (fun k : ℕ ↦ f k / f (k - 1)) atTop (𝓝 1) := by
      have hq' := hf_lim.div hf_shift hmult_pos.ne'
      rwa [div_self hmult_pos.ne'] at hq'
    simpa only [mul_one] using tendsto_const_nhds.mul hq
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [eulerRayleighLower_def, hf_eq k, hf_eq (k - 1),
    show P.maxRealRoot ^ k = P.maxRealRoot * P.maxRealRoot ^ (k - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hk]]
  have hmk : P.maxRealRoot ^ (k - 1) ≠ 0 := pow_ne_zero _ hmpos.ne'
  field_simp

/-- Strict lower Euler–Rayleigh bound: $\ell_k(P) < x_{\max}(P)$ for every $k \ge 1$ when $P$
splits with degree $\ge 2$ and simple positive roots. -/
theorem Splits.eulerRayleighLower_lt_maxRealRoot {P : ℝ[X]} (hs : P.Splits)
    (hnodup : P.roots.Nodup) (hdeg : 2 ≤ P.natDegree) (hpos : ∀ x ∈ P.roots, 0 < x)
    {k : ℕ} (hk : 1 ≤ k) : P.eulerRayleighLower k < P.maxRealRoot := by
  have hdeg1 : 1 ≤ P.natDegree := by omega
  rw [eulerRayleighLower_def, div_lt_iff₀ (hs.rootPowerSum_pos hdeg1 hpos (k - 1))]
  obtain ⟨y, hy, hylt⟩ := hs.exists_mem_roots_lt_maxRealRoot hnodup hdeg
  have hPne : P ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hmy : (0 : ℝ) < (P.rootMultiplicity y : ℝ) :=
    Nat.cast_pos.mpr ((rootMultiplicity_pos hPne).mpr (isRoot_of_mem_roots hy))
  rw [rootPowerSum_eq_sum_rootMultiplicity, rootPowerSum_eq_sum_rootMultiplicity, Finset.mul_sum]
  refine Finset.sum_lt_sum ?_ ⟨y, Multiset.mem_toFinset.mpr hy, ?_⟩
  · intro x hx
    have hxm : x ∈ P.roots := Multiset.mem_toFinset.mp hx
    rw [show x ^ k = x * x ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk],
      show P.maxRealRoot * ((P.rootMultiplicity x : ℝ) * x ^ (k - 1)) =
        (P.rootMultiplicity x : ℝ) * (P.maxRealRoot * x ^ (k - 1)) by ring,
      ← mul_assoc, mul_assoc (P.rootMultiplicity x : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_maxRealRoot_of_mem_roots hxm) (pow_nonneg (hpos x hxm).le _))
      (Nat.cast_nonneg _)
  · rw [show y ^ k = y * y ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk],
      show P.maxRealRoot * ((P.rootMultiplicity y : ℝ) * y ^ (k - 1)) =
        (P.rootMultiplicity y : ℝ) * (P.maxRealRoot * y ^ (k - 1)) by ring,
      ← mul_assoc, mul_assoc (P.rootMultiplicity y : ℝ)]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hylt (pow_pos (hpos y hy) _)) hmy

/-- Shifted strict lower Euler–Rayleigh bound $\ell_{k+1}(P) < x_{\max}(P)$ for all $k : \mathbb{N}$
when $P$ splits with degree $\ge 2$ and simple positive roots. -/
theorem Splits.eulerRayleighLower_succ_lt_maxRealRoot {P : ℝ[X]} (hs : P.Splits)
    (hnodup : P.roots.Nodup) (hdeg : 2 ≤ P.natDegree) (hpos : ∀ x ∈ P.roots, 0 < x) (k : ℕ) :
    P.eulerRayleighLower (k + 1) < P.maxRealRoot :=
  hs.eulerRayleighLower_lt_maxRealRoot hnodup hdeg hpos (Nat.succ_le_succ (Nat.zero_le k))

/-- Strict upper Euler–Rayleigh bound: $x_{\max}(P) < u_k(P)$ for every $k \ge 1$ when $P$
splits with degree $\ge 2$ and simple positive roots. -/
theorem Splits.maxRealRoot_lt_eulerRayleighUpper {P : ℝ[X]} (hs : P.Splits)
    (hnodup : P.roots.Nodup) (hdeg : 2 ≤ P.natDegree) (hpos : ∀ x ∈ P.roots, 0 < x)
    {k : ℕ} (hk : 1 ≤ k) : P.maxRealRoot < P.eulerRayleighUpper k := by
  have hdeg1 : 1 ≤ P.natDegree := by omega
  have hmpos : 0 < P.maxRealRoot := hs.maxRealRoot_pos hdeg1 hpos
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  obtain ⟨y, hy, hylt⟩ := hs.exists_mem_roots_lt_maxRealRoot hnodup hdeg
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (hs.maxRealRoot_mem_roots hdeg1)
  obtain ⟨s, hs'⟩ := Multiset.exists_cons_of_mem
    ((Multiset.mem_cons.mp (ht ▸ hy)).resolve_left hylt.ne)
  have hlt : P.maxRealRoot ^ k < P.rootPowerSum k := by
    rw [rootPowerSum_def, ht, hs', Multiset.map_cons, Multiset.map_cons,
      Multiset.sum_cons, Multiset.sum_cons]
    have hyp : 0 < y ^ k := pow_pos (hpos y hy) k
    have hs_nonneg : 0 ≤ (s.map (· ^ k)).sum := Multiset.sum_nonneg fun z hz ↦ by
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
      exact pow_nonneg (hpos w (ht ▸ Multiset.mem_cons_of_mem
        (hs' ▸ Multiset.mem_cons_of_mem hw))).le k
    linarith
  rw [eulerRayleighUpper_def]
  calc P.maxRealRoot
      = (P.maxRealRoot ^ (k : ℝ)) ^ ((k : ℝ)⁻¹) := by
          rw [Real.rpow_rpow_inv hmpos.le hkpos.ne']
    _ = (P.maxRealRoot ^ k) ^ ((k : ℝ)⁻¹) := by rw [Real.rpow_natCast]
    _ < (P.rootPowerSum k) ^ ((k : ℝ)⁻¹) :=
          Real.rpow_lt_rpow (pow_nonneg hmpos.le k) hlt (inv_pos.mpr hkpos)

/-- Strict monotonicity of the lower Euler–Rayleigh sequence on $\{k \in \mathbb{N} \mid k \ge 1\}$
when $P$ splits with degree $\ge 2$ and simple positive roots. -/
theorem Splits.strictMonoOn_eulerRayleighLower {P : ℝ[X]} (hs : P.Splits)
    (hnodup : P.roots.Nodup) (hdeg : 2 ≤ P.natDegree) (hpos : ∀ x ∈ P.roots, 0 < x) :
    StrictMonoOn P.eulerRayleighLower (Set.Ici 1) := by
  have hdeg1 : 1 ≤ P.natDegree := by omega
  refine strictMonoOn_of_lt_succ Set.ordConnected_Ici fun k _ hk _ ↦ ?_
  change P.eulerRayleighLower k < P.eulerRayleighLower (k + 1)
  rw [eulerRayleighLower_def, eulerRayleighLower_def, Nat.add_sub_cancel,
    div_lt_div_iff₀ (hs.rootPowerSum_pos hdeg1 hpos (k - 1)) (hs.rootPowerSum_pos hdeg1 hpos k)]
  linarith [rootPowerSum_sq_lt hs hnodup hdeg hpos hk]

/-- Strict antitonicity of the upper Euler–Rayleigh sequence on $\{k \in \mathbb{N} \mid k \ge 1\}$
when $P$ splits with degree $\ge 2$ and simple positive roots. -/
theorem Splits.strictAntiOn_eulerRayleighUpper {P : ℝ[X]} (hs : P.Splits)
    (hnodup : P.roots.Nodup) (hdeg : 2 ≤ P.natDegree) (hpos : ∀ x ∈ P.roots, 0 < x) :
    StrictAntiOn P.eulerRayleighUpper (Set.Ici 1) := by
  have hdeg1 : 1 ≤ P.natDegree := by omega
  refine strictAntiOn_of_succ_lt Set.ordConnected_Ici fun k _ hk _ ↦ ?_
  have hk1 : 1 ≤ k := hk
  change P.eulerRayleighUpper (k + 1) < P.eulerRayleighUpper k
  have hp_k := hs.rootPowerSum_pos hdeg1 hpos k
  have hp_s := hs.rootPowerSum_pos hdeg1 hpos (k + 1)
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hprod : (0 : ℝ) < (k : ℝ) * ((k + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨hlhs, hrhs⟩ := eulerRayleighUpper_pow_mul_succ hs hdeg1 hpos hk1
  have hu_k : 0 < P.eulerRayleighUpper k := Real.rpow_pos_of_pos hp_k _
  have hu_s : 0 < P.eulerRayleighUpper (k + 1) := Real.rpow_pos_of_pos hp_s _
  rw [← Real.rpow_lt_rpow_iff hu_s.le hu_k.le hprod, hlhs, hrhs]
  have hmul : P.rootPowerSum (k + 1) < P.eulerRayleighUpper k * P.rootPowerSum k :=
    (rootPowerSum_le_maxRealRoot_mul hpos (Nat.succ_le_succ (Nat.zero_le k))).trans_lt
      (mul_lt_mul_of_pos_right (hs.maxRealRoot_lt_eulerRayleighUpper hnodup hdeg hpos hk1) hp_k)
  have hu_pow : P.eulerRayleighUpper k ^ k = P.rootPowerSum k := by
    rw [eulerRayleighUpper_def, ← Real.rpow_natCast, Real.rpow_inv_rpow hp_k.le hkpos.ne']
  calc P.rootPowerSum (k + 1) ^ k
      < (P.eulerRayleighUpper k * P.rootPowerSum k) ^ k :=
        pow_lt_pow_left₀ hmul hp_s.le (by omega)
    _ = P.eulerRayleighUpper k ^ k * P.rootPowerSum k ^ k := mul_pow _ _ k
    _ = P.rootPowerSum k ^ (k + 1) := by rw [hu_pow, ← pow_succ']

end RealEulerRayleigh

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma roots_X_sub_one_real : (X - 1 : ℝ[X]).roots = {1} := by
  simpa [map_one] using Polynomial.roots_X_sub_C (1 : ℝ)

/-- Every root power sum of $X - 1 \in \mathbb{R}[X]$ equals $1$. -/
theorem rootPowerSum_X_sub_one (k : ℕ) : (X - 1 : ℝ[X]).rootPowerSum k = 1 := by
  simp [rootPowerSum_def, roots_X_sub_one_real]

/-- The largest real root of $X - 1 \in \mathbb{R}[X]$ is $1$. -/
theorem maxRealRoot_X_sub_one : (X - 1 : ℝ[X]).maxRealRoot = 1 := by
  simp [maxRealRoot_def, roots_X_sub_one_real]

/-- The smallest real root of $X - 1 \in \mathbb{R}[X]$ is $1$. -/
theorem minRealRoot_X_sub_one : (X - 1 : ℝ[X]).minRealRoot = 1 := by
  simp [minRealRoot_def, roots_X_sub_one_real]

/-- Degree-1 sharpness witness: $\ell_k(X - 1) = 1 = x_{\max}(X - 1)$ for all $k \in \mathbb{N}$,
showing strict inequality fails when $\deg P = 1$. -/
theorem eulerRayleighLower_X_sub_one (k : ℕ) : (X - 1 : ℝ[X]).eulerRayleighLower k = 1 := by
  simp [eulerRayleighLower_def, rootPowerSum_X_sub_one]

/-- Degree-1 sharpness witness: $u_k(X - 1) = 1 = x_{\max}(X - 1)$ for all $k \in \mathbb{N}$,
showing strict inequality fails when $\deg P = 1$. -/
theorem eulerRayleighUpper_X_sub_one (k : ℕ) : (X - 1 : ℝ[X]).eulerRayleighUpper k = 1 := by
  simp [eulerRayleighUpper_def, rootPowerSum_X_sub_one]

/-- Degree-2 non-vacuity and strictness witness: $P(X) = (X - 1)(X - 2) \in \mathbb{R}[X]$ splits
with simple positive roots $\{1, 2\}$, satisfies $x_{\max}(P) = 2$, $x_{\min}(P) = 1$,
$\ell_1(P) < \ell_2(P) < x_{\max}(P) < u_2(P) < u_1(P)$, and realizes all strict Euler–Rayleigh
conclusions. -/
theorem eulerRayleigh_witness_deg_two :
    let P : ℝ[X] := (X - C 1) * (X - C 2)
    P.Splits ∧ P.roots.Nodup ∧ P.natDegree = 2 ∧ (∀ x ∈ P.roots, 0 < x) ∧
      P.maxRealRoot = 2 ∧ P.minRealRoot = 1 ∧
      P.eulerRayleighLower 1 < P.eulerRayleighLower 2 ∧
      P.eulerRayleighLower 2 < P.maxRealRoot ∧
      P.maxRealRoot < P.eulerRayleighUpper 2 ∧
      P.eulerRayleighUpper 2 < P.eulerRayleighUpper 1 := by
  intro P
  have hroots : P.roots = (1 : ℝ) ::ₘ {(2 : ℝ)} := by
    rw [Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero 2)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Multiset.singleton_add]
  have hsplits : P.Splits := (Polynomial.Splits.X_sub_C 1).mul (Polynomial.Splits.X_sub_C 2)
  have hnodup : P.roots.Nodup := by
    rw [hroots, Multiset.nodup_cons]
    exact ⟨by norm_num, Multiset.nodup_singleton 2⟩
  have hdeg : P.natDegree = 2 := by rw [hsplits.natDegree_eq_card_roots, hroots]; rfl
  have hpos : ∀ x ∈ P.roots, 0 < x := by
    intro x hx
    rw [hroots, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> norm_num
  have htoFinset : P.roots.toFinset = ({1, 2} : Finset ℝ) := by rw [hroots]; ext x; simp
  have hne : ({1, 2} : Finset ℝ).Nonempty := ⟨1, by simp⟩
  have hmax : P.maxRealRoot = 2 := by
    rw [maxRealRoot_def]; simp only [htoFinset, dite_eq_left hne]
    refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_) (Finset.le_max' _ 2 (by simp))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> norm_num
  have hmin : P.minRealRoot = 1 := by
    rw [minRealRoot_def]; simp only [htoFinset, dite_eq_left hne]
    refine le_antisymm (Finset.min'_le _ 1 (by simp)) (Finset.le_min' _ _ _ fun y hy ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> norm_num
  refine ⟨hsplits, hnodup, hdeg, hpos, hmax, hmin,
    hsplits.strictMonoOn_eulerRayleighLower hnodup hdeg.ge hpos (by simp) (by simp) (by omega),
    hsplits.eulerRayleighLower_lt_maxRealRoot hnodup hdeg.ge hpos (by omega),
    hsplits.maxRealRoot_lt_eulerRayleighUpper hnodup hdeg.ge hpos (by omega),
    hsplits.strictAntiOn_eulerRayleighUpper hnodup hdeg.ge hpos (by simp) (by simp) (by omega)⟩

end Witnesses

end Polynomial

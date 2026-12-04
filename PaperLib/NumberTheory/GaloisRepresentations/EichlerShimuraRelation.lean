module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Eichler-Shimura Congruence Relation and Hecke Eigenplane Invariants

This module develops the algebraic and linear-operator theory of the Eichler-Shimura congruence
relation $\mathrm{Frob}_\ell^2 - T_\ell \circ \mathrm{Frob}_\ell + \ell^{k-1}\langle\ell\rangle = 0$
for a good modular prime $\ell \nmid N p$ acting on a parabolic cohomology representation $W$ of
weight $k \ge 2$ and level $N \ge 1$ over a characteristic-zero coefficient field $K$:
good-prime arithmetic, quadratic Hecke and local Euler polynomials with Binet and Newton trace
recurrences, operator factorization and automatic invertibility of $\mathrm{Frob}_\ell$,
contragredient congruence, two-dimensional simultaneous eigenplane Cayley-Hamilton rigidity, two
fieldwise-distinct realizations on `Fin 4 → ℚ`, and bad-prime/residual/scalar sharpness barriers.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.EichlerShimuraRelation

open scoped BigOperators

/-! ### 1. Good Modular Prime Arithmetic -/

/-- Level-adic arithmetic condition $N \ge 1$ with prime $p$-adic residue characteristic $p$. -/
def IsAdicLevel (N p : ℕ) : Prop :=
  1 ≤ N ∧ Nat.Prime p

/-- Good modular prime condition at level $N$ and $p$-adic prime $p$: $(N, p)$ is an adic level,
$\ell \ge 2$ is prime, and $\gcd(\ell, N p) = 1$. -/
def IsGoodPrime (N p l : ℕ) : Prop :=
  IsAdicLevel N p ∧ 2 ≤ l ∧ Nat.Prime l ∧ Nat.Coprime l (N * p)

/-- Lower bound $2 \le p$ from `IsAdicLevel`. -/
theorem IsAdicLevel.two_le_adic {N p : ℕ} (h : IsAdicLevel N p) : 2 ≤ p := h.2.two_le

/-- Positive level $1 \le N$ for a good modular prime triple. -/
theorem IsGoodPrime.level_pos {N p l : ℕ} (h : IsGoodPrime N p l) : 1 ≤ N := h.1.1

/-- Lower bound $2 \le p$ on the $p$-adic prime of a good modular prime triple. -/
theorem IsGoodPrime.two_le_adic {N p l : ℕ} (h : IsGoodPrime N p l) : 2 ≤ p := h.1.2.two_le

/-- Lower bound $2 \le \ell$ on a good modular prime $\ell$. -/
theorem IsGoodPrime.two_le_good {N p l : ℕ} (h : IsGoodPrime N p l) : 2 ≤ l := h.2.1

/-- Primality of a good modular prime $\ell$. -/
theorem IsGoodPrime.prime_good {N p l : ℕ} (h : IsGoodPrime N p l) : Nat.Prime l := h.2.2.1

/-- Coprimality of a good modular prime $\ell$ with the modular level $N$. -/
theorem IsGoodPrime.coprime_level {N p l : ℕ} (h : IsGoodPrime N p l) : Nat.Coprime l N :=
  (Nat.coprime_mul_iff_right.mp h.2.2.2).1

/-- A good modular prime $\ell$ never equals the $p$-adic prime $p$. -/
theorem IsGoodPrime.ne_adic {N p l : ℕ} (h : IsGoodPrime N p l) : l ≠ p := by
  intro heq
  have hcop : Nat.Coprime p p := heq ▸ (Nat.coprime_mul_iff_right.mp h.2.2.2).2
  rw [Nat.coprime_self] at hcop
  have htwo : 2 ≤ p := h.two_le_adic
  omega

/-- A good modular prime $\ell$ does not divide the modular level $N$. -/
theorem IsGoodPrime.not_dvd_level {N p l : ℕ} (h : IsGoodPrime N p l) : ¬ l ∣ N := by
  intro hdvd
  have hgcd : l ∣ Nat.gcd l N := Nat.dvd_gcd dvd_rfl hdvd
  rw [h.coprime_level.gcd_eq_one] at hgcd
  have hone : l ≤ 1 := Nat.le_of_dvd Nat.one_pos hgcd
  have htwo : 2 ≤ l := h.two_le_good
  omega

/-- Equivalence of `IsGoodPrime N p l` with `IsAdicLevel N p`, primality of $\ell$, coprimality
$\gcd(\ell, N) = 1$, and $\ell \ne p$. -/
theorem isGoodPrime_iff_coprime_ne (N p l : ℕ) :
    IsGoodPrime N p l ↔ IsAdicLevel N p ∧ Nat.Prime l ∧ Nat.Coprime l N ∧ l ≠ p := by
  refine ⟨fun h => ⟨h.1, h.prime_good, h.coprime_level, h.ne_adic⟩, ?_⟩
  rintro ⟨hadic, hl, hcopN, hne⟩
  refine ⟨hadic, hl.two_le, hl, Nat.coprime_mul_iff_right.mpr ⟨hcopN, ?_⟩⟩
  rw [hl.coprime_iff_not_dvd]
  exact fun hdvd => hne ((Nat.prime_dvd_prime_iff_eq hl hadic.2).mp hdvd)

/-- In any characteristic-zero field $K$, a good modular prime $\ell$ casts to a nonzero scalar. -/
theorem IsGoodPrime.cast_ne_zero (K : Type*) [Field K] [CharZero K] {N p l : ℕ}
    (h : IsGoodPrime N p l) : (l : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr h.prime_good.ne_zero

/-- In any characteristic-zero field $K$, the power $\ell^{k-1}$ is nonzero for every $k \ge 2$. -/
theorem IsGoodPrime.pow_weight_ne_zero (K : Type*) [Field K] [CharZero K] {N p l k : ℕ}
    (h : IsGoodPrime N p l) (hk : 2 ≤ k) : (l : K) ^ (k - 1) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact pow_ne_zero (2 + m - 1) (h.cast_ne_zero K)

/-- For weight $k \ge 2$ and good prime $\ell$, the real power $\ell^{k-1}$ strictly exceeds $1$. -/
theorem IsGoodPrime.one_lt_real_pow {N p l k : ℕ}
    (h : IsGoodPrime N p l) (hk : 2 ≤ k) : (1 : ℝ) < (l : ℝ) ^ (k - 1) := by
  have hl2 : (1 : ℝ) < (l : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) h.two_le_good
  exact one_lt_pow₀ hl2 (by omega)

/-- Sharpness at primes dividing the level: if $\ell \mid N$, then $\ell$ is not a good prime. -/
theorem not_isGoodPrime_of_dvd_level {N p l : ℕ} (hdvd : l ∣ N) : ¬ IsGoodPrime N p l :=
  fun h => h.not_dvd_level hdvd

/-- Sharpness at the residual prime: $\ell = p$ is never a good prime for any level $N$. -/
theorem not_isGoodPrime_self (N p : ℕ) : ¬ IsGoodPrime N p p := fun h => h.ne_adic rfl

/-- Sharpness at degenerate level $N = 0$: `IsGoodPrime 0 p l` is false for all $p, \ell$. -/
theorem not_isGoodPrime_zero_level (p l : ℕ) : ¬ IsGoodPrime 0 p l := fun h => by
  have hpos : 1 ≤ 0 := h.level_pos
  omega

/-- Concrete ground witness that $(N, p) = (11, 7)$ satisfies `IsAdicLevel`. -/
theorem isAdicLevel_eleven_seven : IsAdicLevel 11 7 := ⟨by decide, by decide⟩

/-- Second distinct ground witness that $(N, p) = (5, 3)$ satisfies `IsAdicLevel`. -/
theorem isAdicLevel_five_three : IsAdicLevel 5 3 := ⟨by decide, by decide⟩

/-- Concrete ground witness that $(N, p, \ell) = (11, 7, 3)$ satisfies `IsGoodPrime`. -/
theorem isGoodPrime_eleven_seven_three : IsGoodPrime 11 7 3 :=
  ⟨isAdicLevel_eleven_seven, by decide, by decide, by decide⟩

/-- Second distinct ground witness that $(N, p, \ell) = (5, 3, 2)$ satisfies `IsGoodPrime`. -/
theorem isGoodPrime_five_three_two : IsGoodPrime 5 3 2 :=
  ⟨isAdicLevel_five_three, by decide, by decide, by decide⟩

/-! ### 2. Hecke Characteristic Polynomial, Local Euler Factor, and Power Recurrences -/

/-- Weight-scaling factor $\sigma_K(\ell, k)$ matching $\ell^{k-1}$ for all $k \ge 1$
and equal to $1$ at $k = 0$. -/
def heckeScale (K : Type*) [CommRing K] (l : ℕ) : ℕ → K
  | 0 => 1
  | m + 1 => (l : K) ^ m

/-- At weight $0$, `heckeScale K l 0` evaluates to $1$. -/
@[scoped simp] theorem heckeScale_zero (K : Type*) [CommRing K] (l : ℕ) : heckeScale K l 0 = 1 :=
  rfl

/-- At successor weight $m + 1$, `heckeScale K l (m + 1)` evaluates to $\ell^m$. -/
@[scoped simp] theorem heckeScale_succ (K : Type*) [CommRing K] (l m : ℕ) :
    heckeScale K l (m + 1) = (l : K) ^ m := rfl

/-- For every weight $k \ge 2$, `heckeScale K l k` equals $(\ell : K)^{k - 1}$. -/
theorem heckeScale_eq_pow {K : Type*} [CommRing K] (l k : ℕ) (hk : 2 ≤ k) :
    heckeScale K l k = (l : K) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hm : 2 + m = (m + 1) + 1 := by omega
  rw [hm]
  simp

/-- In characteristic zero, `heckeScale K l k` is nonzero for a good prime $\ell$ and $k \ge 2$. -/
theorem heckeScale_ne_zero {K : Type*} [Field K] [CharZero K] {N p l k : ℕ}
    (h : IsGoodPrime N p l) (hk : 2 ≤ k) : heckeScale K l k ≠ 0 := by
  rw [heckeScale_eq_pow l k hk]
  exact h.pow_weight_ne_zero K hk

/-- Monic quadratic Eichler-Shimura characteristic polynomial
$P_{a, d, \ell, k}(X) = X^2 - a X + d \sigma_K(\ell, k) \in K[X]$. -/
noncomputable def heckeCharPoly (K : Type*) [CommRing K] (a d : K) (l k : ℕ) : Polynomial K :=
  Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C (d * heckeScale K l k)

/-- Explicit $\ell^{k-1}$ formula for `heckeCharPoly` whenever $k \ge 2$. -/
theorem heckeCharPoly_eq_pow {K : Type*} [CommRing K] (a d : K) (l k : ℕ) (hk : 2 ≤ k) :
    heckeCharPoly K a d l k =
      Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C (d * (l : K) ^ (k - 1)) := by
  rw [heckeCharPoly, heckeScale_eq_pow l k hk]

/-- Reciprocal local Euler factor polynomial
$L_{a, d, \ell, k}(X) = 1 - a X + d \sigma_K(\ell, k) X^2 \in K[X]$. -/
noncomputable def localEulerPoly (K : Type*) [CommRing K] (a d : K) (l k : ℕ) : Polynomial K :=
  1 - Polynomial.C a * Polynomial.X + Polynomial.C (d * heckeScale K l k) * Polynomial.X ^ 2

/-- Explicit $\ell^{k-1}$ formula for `localEulerPoly` whenever $k \ge 2$. -/
theorem localEulerPoly_eq_pow {K : Type*} [CommRing K] (a d : K) (l k : ℕ) (hk : 2 ≤ k) :
    localEulerPoly K a d l k =
      1 - Polynomial.C a * Polynomial.X + Polynomial.C (d * (l : K) ^ (k - 1)) * Polynomial.X ^ 2 :=
  by rw [localEulerPoly, heckeScale_eq_pow l k hk]

/-- Evaluation of `heckeCharPoly` at any scalar $x \in K$. -/
@[scoped simp] theorem eval_heckeCharPoly {K : Type*} [CommRing K] (a d : K) (l k : ℕ) (x : K) :
    (heckeCharPoly K a d l k).eval x = x ^ 2 - a * x + d * heckeScale K l k := by
  simp [heckeCharPoly]

/-- Evaluation of `heckeCharPoly` for weight $k \ge 2$ in terms of $\ell^{k-1}$. -/
theorem eval_heckeCharPoly_pow {K : Type*} [CommRing K] (a d : K) (l k : ℕ) (hk : 2 ≤ k) (x : K) :
    (heckeCharPoly K a d l k).eval x = x ^ 2 - a * x + d * (l : K) ^ (k - 1) := by
  rw [eval_heckeCharPoly, heckeScale_eq_pow l k hk]

/-- Evaluation of `localEulerPoly` at any scalar $x \in K$. -/
@[scoped simp] theorem eval_localEulerPoly {K : Type*} [CommRing K] (a d : K) (l k : ℕ) (x : K) :
    (localEulerPoly K a d l k).eval x = 1 - a * x + d * heckeScale K l k * x ^ 2 := by
  simp [localEulerPoly]

/-- Constant term normalization $L_{a, d, \ell, k}(0) = 1$ of the local Euler polynomial. -/
@[scoped simp] theorem eval_localEulerPoly_zero {K : Type*} [CommRing K] (a d : K) (l k : ℕ) :
    (localEulerPoly K a d l k).eval 0 = 1 := by simp

private lemma degree_hecke_tail {K : Type*} [CommRing K] (a d : K) (l k : ℕ) :
    (-(Polynomial.C a * Polynomial.X) + Polynomial.C (d * heckeScale K l k)).degree <
      ((2 : ℕ) : WithBot ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
  rw [max_lt_iff, Polynomial.degree_neg]
  exact ⟨lt_of_le_of_lt (Polynomial.degree_C_mul_X_le a) (by norm_num),
    lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)⟩

/-- The Eichler-Shimura quadratic polynomial `heckeCharPoly` is monic over any commutative ring. -/
theorem monic_heckeCharPoly {K : Type*} [CommRing K] (a d : K) (l k : ℕ) :
    (heckeCharPoly K a d l k).Monic := by
  rw [heckeCharPoly, sub_eq_add_neg, add_assoc]
  exact Polynomial.monic_X_pow_add (degree_hecke_tail a d l k)

/-- Over any nontrivial commutative ring, `heckeCharPoly` has exact polynomial degree $2$. -/
theorem degree_heckeCharPoly {K : Type*} [CommRing K] [Nontrivial K] (a d : K) (l k : ℕ) :
    (heckeCharPoly K a d l k).degree = 2 := by
  rw [heckeCharPoly, sub_eq_add_neg, add_assoc]
  have hlt : (-(Polynomial.C a * Polynomial.X) + Polynomial.C (d * heckeScale K l k)).degree <
      (Polynomial.X ^ 2 : Polynomial K).degree := by
    rw [Polynomial.degree_X_pow]
    exact degree_hecke_tail a d l k
  rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
  rfl

/-- Explicit coefficients of `heckeCharPoly` in degrees $0, 1, 2$ for weight $k \ge 2$. -/
theorem coeff_heckeCharPoly {K : Type*} [CommRing K] (a d : K) (l k : ℕ) (hk : 2 ≤ k) :
    (heckeCharPoly K a d l k).coeff 0 = d * (l : K) ^ (k - 1) ∧
      (heckeCharPoly K a d l k).coeff 1 = -a ∧ (heckeCharPoly K a d l k).coeff 2 = 1 := by
  rw [heckeCharPoly_eq_pow a d l k hk]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num

/-- Reciprocal evaluation identity $x^2 L_{a, d, \ell, k}(x^{-1}) = P_{a, d, \ell, k}(x)$. -/
theorem reciprocal_eval_hecke {K : Type*} [Field K] (a d : K) (l k : ℕ) {x : K} (hx : x ≠ 0) :
    x ^ 2 * (localEulerPoly K a d l k).eval x⁻¹ = (heckeCharPoly K a d l k).eval x := by
  rw [eval_localEulerPoly, eval_heckeCharPoly]
  field_simp [hx]

/-- Satake root factorization of `heckeCharPoly` when $a = r_1 + r_2$, $d \sigma = r_1 r_2$. -/
theorem heckeCharPoly_factor_roots {K : Type*} [CommRing K] (a d r₁ r₂ : K) (l k : ℕ)
    (ha : a = r₁ + r₂) (hd : d * heckeScale K l k = r₁ * r₂) :
    heckeCharPoly K a d l k = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) :=
  by
  rw [heckeCharPoly, ha, hd]
  simp only [map_add, map_mul]
  ring

/-- Satake reciprocal root factorization of `localEulerPoly`. -/
theorem localEulerPoly_factor_roots {K : Type*} [CommRing K] (a d r₁ r₂ : K) (l k : ℕ)
    (ha : a = r₁ + r₂) (hd : d * heckeScale K l k = r₁ * r₂) :
    localEulerPoly K a d l k =
      (1 - Polynomial.C r₁ * Polynomial.X) * (1 - Polynomial.C r₂ * Polynomial.X) := by
  rw [localEulerPoly, ha, hd]
  simp only [map_add, map_mul]
  ring

/-- Discriminant $\Delta_{a, d, \ell, k} = a^2 - 4 d \sigma_K(\ell, k)$ of `heckeCharPoly`. -/
def heckeDiscriminant (K : Type*) [CommRing K] (a d : K) (l k : ℕ) : K :=
  a ^ 2 - 4 * (d * heckeScale K l k)

/-- Explicit $\ell^{k-1}$ formula for `heckeDiscriminant` for weight $k \ge 2$. -/
theorem heckeDiscriminant_eq_pow {K : Type*} [CommRing K] (a d : K) (l k : ℕ) (hk : 2 ≤ k) :
    heckeDiscriminant K a d l k = a ^ 2 - 4 * d * (l : K) ^ (k - 1) := by
  rw [heckeDiscriminant, heckeScale_eq_pow l k hk]
  ring

/-- Root-difference square formula $(r_1 - r_2)^2$ for `heckeDiscriminant`. -/
theorem heckeDiscriminant_roots {K : Type*} [CommRing K] (a d r₁ r₂ : K) (l k : ℕ)
    (ha : a = r₁ + r₂) (hd : d * heckeScale K l k = r₁ * r₂) :
    heckeDiscriminant K a d l k = (r₁ - r₂) ^ 2 := by
  rw [heckeDiscriminant, ha, hd]
  ring

/-- Completed-square identity $4 P_{a, d, \ell, k}(x) = (2x - a)^2 - \Delta_{a, d, \ell, k}$. -/
theorem four_mul_eval_heckeCharPoly {K : Type*} [CommRing K] (a d x : K) (l k : ℕ) :
    4 * (heckeCharPoly K a d l k).eval x = (2 * x - a) ^ 2 - heckeDiscriminant K a d l k := by
  rw [eval_heckeCharPoly, heckeDiscriminant]
  ring

/-- Formal prime-power Hecke coefficient sequence $c_m$ defined by $c_0 = 1$, $c_1 = a$, and
$c_{m+2} = a c_{m+1} - d \sigma_K(\ell, k) c_m$. -/
def heckePowerSeq (K : Type*) [CommRing K] (a d : K) (l k : ℕ) : ℕ → K
  | 0 => 1
  | 1 => a
  | m + 2 =>
      a * heckePowerSeq K a d l k (m + 1) - d * heckeScale K l k * heckePowerSeq K a d l k m

/-- Initial value $c_0 = 1$ of `heckePowerSeq`. -/
@[scoped simp] theorem heckePowerSeq_zero (K : Type*) [CommRing K] (a d : K) (l k : ℕ) :
    heckePowerSeq K a d l k 0 = 1 := rfl

/-- Degree-one value $c_1 = a$ of `heckePowerSeq`. -/
@[scoped simp] theorem heckePowerSeq_one (K : Type*) [CommRing K] (a d : K) (l k : ℕ) :
    heckePowerSeq K a d l k 1 = a := rfl

/-- Two-term recurrence step for `heckePowerSeq`. -/
@[scoped simp] theorem heckePowerSeq_add_two (K : Type*) [CommRing K] (a d : K) (l k m : ℕ) :
    heckePowerSeq K a d l k (m + 2) =
      a * heckePowerSeq K a d l k (m + 1) - d * heckeScale K l k * heckePowerSeq K a d l k m := rfl

/-- Prime-square Hecke eigenvalue formula $c_2 = a^2 - d \ell^{k-1}$ for weight $k \ge 2$. -/
theorem heckePowerSeq_two {K : Type*} [CommRing K] (a d : K) (l k : ℕ) (hk : 2 ≤ k) :
    heckePowerSeq K a d l k 2 = a ^ 2 - d * (l : K) ^ (k - 1) := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, heckePowerSeq_add_two, heckePowerSeq_one, heckePowerSeq_zero,
    heckeScale_eq_pow l k hk]
  ring

/-- Truncated Euler-series partial sum $\sum_{m=0}^M c_m X^m \in K[X]$. -/
noncomputable def eulerPartialSum (K : Type*) [CommRing K] (a d : K) (l k M : ℕ) : Polynomial K :=
  ∑ m ∈ Finset.range (M + 1), Polynomial.C (heckePowerSeq K a d l k m) * Polynomial.X ^ m

/-- Exact polynomial telescoping identity for `localEulerPoly * eulerPartialSum`. -/
theorem localEulerPoly_mul_partialSum {K : Type*} [CommRing K] (a d : K) (l k M : ℕ) :
    localEulerPoly K a d l k * eulerPartialSum K a d l k M =
      1 - Polynomial.C (heckePowerSeq K a d l k (M + 1)) * Polynomial.X ^ (M + 1) +
        Polynomial.C (d * heckeScale K l k * heckePowerSeq K a d l k M) *
          Polynomial.X ^ (M + 2) := by
  induction M with
  | zero =>
    simp only [eulerPartialSum, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one, mul_one,
      heckePowerSeq_zero, map_one, localEulerPoly, zero_add, heckePowerSeq_one]
  | succ M ih =>
    have hsplit : eulerPartialSum K a d l k (M + 1) = eulerPartialSum K a d l k M +
        Polynomial.C (heckePowerSeq K a d l k (M + 1)) * Polynomial.X ^ (M + 1) := by
      simp [eulerPartialSum, Finset.sum_range_succ]
    rw [hsplit, mul_add, ih, localEulerPoly, heckePowerSeq_add_two]
    simp only [map_sub, map_mul]
    ring

private lemma binet_pair {K : Type*} [CommRing K] (a d r₁ r₂ : K) (l k : ℕ)
    (ha : a = r₁ + r₂) (hd : d * heckeScale K l k = r₁ * r₂) (m : ℕ) :
    r₁ ^ (m + 1) - r₂ ^ (m + 1) = (r₁ - r₂) * heckePowerSeq K a d l k m ∧
      r₁ ^ (m + 2) - r₂ ^ (m + 2) = (r₁ - r₂) * heckePowerSeq K a d l k (m + 1) := by
  induction m with
  | zero =>
    refine ⟨by simp, ?_⟩
    simp [ha]
    ring
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have h1 : (r₁ - r₂) * (a * heckePowerSeq K a d l k (m + 1)) =
        a * ((r₁ - r₂) * heckePowerSeq K a d l k (m + 1)) := by ring
    have h2 : (r₁ - r₂) * (d * heckeScale K l k * heckePowerSeq K a d l k m) =
        (d * heckeScale K l k) * ((r₁ - r₂) * heckePowerSeq K a d l k m) := by ring
    rw [heckePowerSeq_add_two, mul_sub, h1, h2, ← ih.2, ← ih.1, ha, hd]
    ring

/-- Binet root-power identity $r_1^{m+1} - r_2^{m+1} = (r_1 - r_2) c_m$ for `heckePowerSeq`. -/
theorem binet_heckePowerSeq {K : Type*} [CommRing K] (a d r₁ r₂ : K) (l k : ℕ)
    (ha : a = r₁ + r₂) (hd : d * heckeScale K l k = r₁ * r₂) (m : ℕ) :
    r₁ ^ (m + 1) - r₂ ^ (m + 1) = (r₁ - r₂) * heckePowerSeq K a d l k m :=
  (binet_pair a d r₁ r₂ l k ha hd m).1

/-- Newton power-sum sequence $p_m$: $p_0 = 2$, $p_1 = a$, $p_{m+2} = a p_{m+1} - d \sigma p_m$. -/
def newtonPowerSum (K : Type*) [CommRing K] (a d : K) (l k : ℕ) : ℕ → K
  | 0 => 2
  | 1 => a
  | m + 2 =>
      a * newtonPowerSum K a d l k (m + 1) - d * heckeScale K l k * newtonPowerSum K a d l k m

/-- Initial value $p_0 = 2$ of `newtonPowerSum`. -/
@[scoped simp] theorem newtonPowerSum_zero (K : Type*) [CommRing K] (a d : K) (l k : ℕ) :
    newtonPowerSum K a d l k 0 = 2 := rfl

/-- Degree-one value $p_1 = a$ of `newtonPowerSum`. -/
@[scoped simp] theorem newtonPowerSum_one (K : Type*) [CommRing K] (a d : K) (l k : ℕ) :
    newtonPowerSum K a d l k 1 = a := rfl

/-- Two-term recurrence step for `newtonPowerSum`. -/
@[scoped simp] theorem newtonPowerSum_add_two (K : Type*) [CommRing K] (a d : K) (l k m : ℕ) :
    newtonPowerSum K a d l k (m + 2) =
      a * newtonPowerSum K a d l k (m + 1) - d * heckeScale K l k * newtonPowerSum K a d l k m :=
  rfl

private lemma newton_pair {K : Type*} [CommRing K] (a d r₁ r₂ : K) (l k : ℕ)
    (ha : a = r₁ + r₂) (hd : d * heckeScale K l k = r₁ * r₂) (m : ℕ) :
    newtonPowerSum K a d l k m = r₁ ^ m + r₂ ^ m ∧
      newtonPowerSum K a d l k (m + 1) = r₁ ^ (m + 1) + r₂ ^ (m + 1) := by
  induction m with
  | zero =>
    exact ⟨by norm_num, by simp [ha]⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [newtonPowerSum_add_two, ih.2, ih.1, ha, hd]
    ring

/-- Newton root-sum identity $p_m = r_1^m + r_2^m$ whenever $a = r_1 + r_2$ and
$d \sigma_K(\ell, k) = r_1 r_2$. -/
theorem newtonPowerSum_eq_root_sum {K : Type*} [CommRing K] (a d r₁ r₂ : K) (l k : ℕ)
    (ha : a = r₁ + r₂) (hd : d * heckeScale K l k = r₁ * r₂) (m : ℕ) :
    newtonPowerSum K a d l k m = r₁ ^ m + r₂ ^ m :=
  (newton_pair a d r₁ r₂ l k ha hd m).1

private lemma newton_hecke_pair {K : Type*} [CommRing K] (a d : K) (l k m : ℕ) :
    newtonPowerSum K a d l k (m + 1) =
        2 * heckePowerSeq K a d l k (m + 1) - a * heckePowerSeq K a d l k m ∧
      newtonPowerSum K a d l k (m + 2) =
        2 * heckePowerSeq K a d l k (m + 2) - a * heckePowerSeq K a d l k (m + 1) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp
      ring
    · simp [newtonPowerSum_add_two, heckePowerSeq_add_two]
      ring
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [newtonPowerSum_add_two, ih.2, ih.1, heckePowerSeq_add_two K a d l k (m + 1),
      heckePowerSeq_add_two K a d l k m]
    ring

/-- Exact algebraic relation expressing `newtonPowerSum` in terms of consecutive `heckePowerSeq`
entries: $p_{m+2} = c_{m+2} - d \sigma_K(\ell, k) c_m$. -/
theorem newtonPowerSum_eq_hecke_diff {K : Type*} [CommRing K] (a d : K) (l k m : ℕ) :
    newtonPowerSum K a d l k (m + 2) =
      heckePowerSeq K a d l k (m + 2) - d * heckeScale K l k * heckePowerSeq K a d l k m := by
  rw [(newton_hecke_pair a d l k m).2, heckePowerSeq_add_two]
  ring

/-! ### 3. Parabolic Hecke Action and Eichler-Shimura Operator Congruence -/

/-- Pure-data carrier for a $K$-linear parabolic cohomology representation $W$ of weight $k$,
level $N$, $p$-adic prime $p$, and good prime $\ell$, equipped with Frobenius $\mathrm{Frob}_\ell$,
Hecke operator $T_\ell$, and diamond operator $\langle\ell\rangle$ in `Module.End K W`. -/
@[scoped ext]
structure ParabolicHeckeAction (K W : Type*) [Field K] [AddCommGroup W] [Module K W] where
  /-- Modular weight $k$. -/
  weight : ℕ
  /-- Modular level $N$. -/
  level : ℕ
  /-- Residual $p$-adic prime $p$ of the cohomology coefficient field. -/
  adicPrime : ℕ
  /-- Unramified good prime $\ell$ at which Frobenius and $T_\ell$ act. -/
  goodPrime : ℕ
  /-- Frobenius endomorphism $\mathrm{Frob}_\ell \in \mathrm{End}_K(W)$. -/
  frobenius : Module.End K W
  /-- Hecke endomorphism $T_\ell \in \mathrm{End}_K(W)$. -/
  heckeOp : Module.End K W
  /-- Diamond endomorphism $\langle\ell\rangle \in \mathrm{End}_K(W)$. -/
  diamondOp : Module.End K W

/-- Canonical `Inhabited` instance on `ParabolicHeckeAction K W`. -/
noncomputable scoped instance instInhabitedParabolicHeckeAction
    (K W : Type*) [Field K] [AddCommGroup W] [Module K W] :
    Inhabited (ParabolicHeckeAction K W) :=
  ⟨⟨2, 1, 2, 3, 1, 0, 1⟩⟩

/-- Quadratic Eichler-Shimura operator residual
$\mathrm{Frob}_\ell^2 - T_\ell \circ \mathrm{Frob}_\ell + \ell^{k-1}\langle\ell\rangle$. -/
def congruenceResidual {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (A : ParabolicHeckeAction K W) : Module.End K W :=
  A.frobenius ^ 2 - A.heckeOp * A.frobenius + ((A.goodPrime : K) ^ (A.weight - 1)) • A.diamondOp

/-- Equivalence of `congruenceResidual A` with `heckeScale` for weight $k \ge 2$. -/
theorem congruenceResidual_eq_scale {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (A : ParabolicHeckeAction K W) (hk : 2 ≤ A.weight) :
    congruenceResidual A = A.frobenius ^ 2 - A.heckeOp * A.frobenius +
      (heckeScale K A.goodPrime A.weight) • A.diamondOp := by
  rw [congruenceResidual, heckeScale_eq_pow A.goodPrime A.weight hk]

/-- Pointwise evaluation of `congruenceResidual A` on a cohomology class $w \in W$. -/
@[scoped simp]
theorem congruenceResidual_apply {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (A : ParabolicHeckeAction K W) (w : W) :
    congruenceResidual A w = A.frobenius (A.frobenius w) - A.heckeOp (A.frobenius w) +
      ((A.goodPrime : K) ^ (A.weight - 1)) • A.diamondOp w := by
  simp [congruenceResidual, sq]

/-- Predicate asserting that $f \in \mathrm{End}_K(W)$ is not a scalar multiple of the identity. -/
def IsNonScalarEndo {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (f : Module.End K W) : Prop :=
  ∀ c : K, f ≠ c • (1 : Module.End K W)

/-- Pairwise commutativity of $(\mathrm{Frob}_\ell, T_\ell, \langle\ell\rangle)$ together with
invertibility of the diamond operator $\langle\ell\rangle$. -/
def IsCommutingHeckeTriple {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (A : ParabolicHeckeAction K W) : Prop :=
  A.frobenius * A.heckeOp = A.heckeOp * A.frobenius ∧
    A.frobenius * A.diamondOp = A.diamondOp * A.frobenius ∧
    A.heckeOp * A.diamondOp = A.diamondOp * A.heckeOp ∧ IsUnit A.diamondOp

/-- Full Eichler-Shimura operator predicate: $k \ge 2$, good prime $\ell \nmid N p$, commuting
Hecke triple with invertible $\langle\ell\rangle$, and `congruenceResidual A = 0`. -/
def IsEichlerShimuraAction {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (A : ParabolicHeckeAction K W) : Prop :=
  2 ≤ A.weight ∧ IsGoodPrime A.level A.adicPrime A.goodPrime ∧
    IsCommutingHeckeTriple A ∧ congruenceResidual A = 0

/-- Genuine non-scalarity of the operators $\mathrm{Frob}_\ell, T_\ell, \langle\ell\rangle$. -/
def IsNonScalarTriple {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (A : ParabolicHeckeAction K W) : Prop :=
  IsNonScalarEndo A.frobenius ∧ IsNonScalarEndo A.heckeOp ∧ IsNonScalarEndo A.diamondOp

/-! ### 4. Operator Factorization, Frobenius Invertibility, and Dual Congruence -/

/-- Under `IsEichlerShimuraAction A`, $\mathrm{Frob}_\ell^2 = T_\ell \circ \mathrm{Frob}_\ell -
\ell^{k-1}\langle\ell\rangle$. -/
theorem frobenius_sq_eq {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {A : ParabolicHeckeAction K W} (hES : IsEichlerShimuraAction A) :
    A.frobenius ^ 2 =
      A.heckeOp * A.frobenius - ((A.goodPrime : K) ^ (A.weight - 1)) • A.diamondOp := by
  have hres : congruenceResidual A = 0 := hES.2.2.2
  rw [congruenceResidual] at hres
  calc
    A.frobenius ^ 2 = (A.frobenius ^ 2 - A.heckeOp * A.frobenius +
        ((A.goodPrime : K) ^ (A.weight - 1)) • A.diamondOp) +
        (A.heckeOp * A.frobenius - ((A.goodPrime : K) ^ (A.weight - 1)) • A.diamondOp) := by abel
    _ = A.heckeOp * A.frobenius - ((A.goodPrime : K) ^ (A.weight - 1)) • A.diamondOp := by
      rw [hres, zero_add]

/-- Left factorization $(T_\ell - \mathrm{Frob}_\ell) \circ \mathrm{Frob}_\ell =
\ell^{k-1}\langle\ell\rangle$ from vanishing `congruenceResidual`. -/
theorem hecke_sub_mul_frobenius {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {A : ParabolicHeckeAction K W} (hES : IsEichlerShimuraAction A) :
    (A.heckeOp - A.frobenius) * A.frobenius =
      ((A.goodPrime : K) ^ (A.weight - 1)) • A.diamondOp := by
  rw [sub_mul, ← sq, frobenius_sq_eq hES]
  abel

/-- Right factorization $\mathrm{Frob}_\ell \circ (T_\ell - \mathrm{Frob}_\ell) =
\ell^{k-1}\langle\ell\rangle$ using commutativity of $\mathrm{Frob}_\ell$ and $T_\ell$. -/
theorem frobenius_mul_hecke_sub {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {A : ParabolicHeckeAction K W} (hES : IsEichlerShimuraAction A) :
    A.frobenius * (A.heckeOp - A.frobenius) =
      ((A.goodPrime : K) ^ (A.weight - 1)) • A.diamondOp := by
  rw [mul_sub, hES.2.2.1.1, ← sq, frobenius_sq_eq hES]
  abel

/-- Explicit guarded inverse operator $\ell^{-(k-1)} \langle\ell\rangle^{-1}
(T_\ell - \mathrm{Frob}_\ell)$ when $2 \le \ell$ and $2 \le k$. -/
noncomputable def frobeniusInverse {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (A : ParabolicHeckeAction K W) (diamInv : Module.End K W) : Module.End K W :=
  if 2 ≤ A.goodPrime ∧ 2 ≤ A.weight then
    ((A.goodPrime : K)⁻¹ ^ (A.weight - 1)) • (diamInv * (A.heckeOp - A.frobenius))
  else 0

/-- Unfolding formula for `frobeniusInverse` whenever $2 \le \ell$ and $2 \le k$. -/
theorem frobeniusInverse_of_le {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (A : ParabolicHeckeAction K W) (diamInv : Module.End K W) (hl : 2 ≤ A.goodPrime)
    (hk : 2 ≤ A.weight) : frobeniusInverse A diamInv =
      ((A.goodPrime : K)⁻¹ ^ (A.weight - 1)) • (diamInv * (A.heckeOp - A.frobenius)) := by
  simp [frobeniusInverse, hl, hk]

private lemma commute_of_left_right_inv {R : Type*} [Ring R] {u v x : R}
    (hcomm : x * u = u * x) (huv : u * v = 1) (hvu : v * u = 1) : x * v = v * x := by
  calc
    x * v = (v * u) * (x * v) := by rw [hvu, one_mul]
    _ = v * (u * x) * v := by simp [mul_assoc]
    _ = v * (x * u) * v := by rw [hcomm]
    _ = v * x * (u * v) := by simp [mul_assoc]
    _ = v * x := by rw [huv, mul_one]

/-- Left-inverse identity `frobeniusInverse A diamInv * A.frobenius = 1`. -/
theorem frobeniusInverse_mul_self {K W : Type*} [Field K] [CharZero K] [AddCommGroup W]
    [Module K W] {A : ParabolicHeckeAction K W} (hES : IsEichlerShimuraAction A)
    (diamInv : Module.End K W) (hdiamL : diamInv * A.diamondOp = 1) :
    frobeniusInverse A diamInv * A.frobenius = 1 := by
  rw [frobeniusInverse_of_le A diamInv hES.2.1.two_le_good hES.1, smul_mul_assoc, mul_assoc]
  rw [hecke_sub_mul_frobenius hES, mul_smul_comm, hdiamL, smul_smul]
  rw [← mul_pow, inv_mul_cancel₀ (hES.2.1.cast_ne_zero K), one_pow, one_smul]

/-- Right-inverse identity `A.frobenius * frobeniusInverse A diamInv = 1`. -/
theorem self_mul_frobeniusInverse {K W : Type*} [Field K] [CharZero K] [AddCommGroup W]
    [Module K W] {A : ParabolicHeckeAction K W} (hES : IsEichlerShimuraAction A)
    (diamInv : Module.End K W) (hdiamR : A.diamondOp * diamInv = 1)
    (hdiamL : diamInv * A.diamondOp = 1) : A.frobenius * frobeniusInverse A diamInv = 1 := by
  have hcomm_inv := commute_of_left_right_inv hES.2.2.1.2.1 hdiamR hdiamL
  rw [frobeniusInverse_of_le A diamInv hES.2.1.two_le_good hES.1, mul_smul_comm, ← mul_assoc]
  rw [hcomm_inv, mul_assoc, frobenius_mul_hecke_sub hES, mul_smul_comm, hdiamL, smul_smul]
  rw [← mul_pow, inv_mul_cancel₀ (hES.2.1.cast_ne_zero K), one_pow, one_smul]

/-- Automatic invertibility of $\mathrm{Frob}_\ell$ in `Module.End K W` in characteristic zero. -/
theorem isUnit_frobenius_of_es {K W : Type*} [Field K] [CharZero K] [AddCommGroup W] [Module K W]
    {A : ParabolicHeckeAction K W} (hES : IsEichlerShimuraAction A) : IsUnit A.frobenius := by
  obtain ⟨u, hu⟩ := hES.2.2.1.2.2.2
  have hdiamR : A.diamondOp * (↑(u⁻¹) : Module.End K W) = 1 := hu ▸ u.mul_inv
  have hdiamL : (↑(u⁻¹) : Module.End K W) * A.diamondOp = 1 := hu ▸ u.inv_mul
  exact ⟨⟨A.frobenius, frobeniusInverse A ↑(u⁻¹),
    self_mul_frobeniusInverse hES _ hdiamR hdiamL, frobeniusInverse_mul_self hES _ hdiamL⟩, rfl⟩

/-- Bijectivity of $\mathrm{Frob}_\ell$ on $W$ for any Eichler-Shimura action in char. zero. -/
theorem bijective_frobenius_of_es {K W : Type*} [Field K] [CharZero K] [AddCommGroup W]
    [Module K W] {A : ParabolicHeckeAction K W} (hES : IsEichlerShimuraAction A) :
    Function.Bijective A.frobenius := by
  obtain ⟨u, hu⟩ := isUnit_frobenius_of_es hES
  exact hu ▸ (LinearMap.GeneralLinearGroup.toLinearEquiv u).bijective

/-- Nonvanishing of `LinearMap.det A.frobenius` for any Eichler-Shimura action in char. zero. -/
theorem det_frobenius_ne_zero {K W : Type*} [Field K] [CharZero K] [AddCommGroup W] [Module K W]
    {A : ParabolicHeckeAction K W} (hES : IsEichlerShimuraAction A) :
    LinearMap.det A.frobenius ≠ 0 :=
  (LinearMap.isUnit_det A.frobenius (isUnit_frobenius_of_es hES)).ne_zero

/-- Dual (contragredient) quadratic operator residual
$\ell^{k-1} \langle\ell\rangle \circ (\mathrm{Frob}_\ell^{-1})^2 - T_\ell \circ
\mathrm{Frob}_\ell^{-1} + 1$. -/
def dualResidual {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (A : ParabolicHeckeAction K W) (frobInv : Module.End K W) : Module.End K W :=
  ((A.goodPrime : K) ^ (A.weight - 1)) • (A.diamondOp * frobInv ^ 2) - A.heckeOp * frobInv + 1

/-- Any right-inverse `frobInv` of `A.frobenius` under `IsEichlerShimuraAction A` satisfies the
contragredient quadratic congruence relation `dualResidual A frobInv = 0`. -/
theorem dualResidual_eq_zero {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {A : ParabolicHeckeAction K W} (hES : IsEichlerShimuraAction A)
    (frobInv : Module.End K W) (hR : A.frobenius * frobInv = 1) :
    dualResidual A frobInv = 0 := by
  have hmul : congruenceResidual A * frobInv ^ 2 = 0 := by rw [hES.2.2.2, zero_mul]
  have hf2 : A.frobenius ^ 2 * frobInv ^ 2 = 1 := by
    rw [sq, sq, mul_assoc A.frobenius A.frobenius (frobInv * frobInv)]
    rw [← mul_assoc A.frobenius frobInv frobInv, hR, one_mul, hR]
  have htf : (A.heckeOp * A.frobenius) * frobInv ^ 2 = A.heckeOp * frobInv := by
    rw [sq, mul_assoc A.heckeOp A.frobenius (frobInv * frobInv)]
    rw [← mul_assoc A.frobenius frobInv frobInv, hR, one_mul]
  rw [congruenceResidual, add_mul, sub_mul, hf2, htf, smul_mul_assoc] at hmul
  rw [dualResidual, ← hmul]
  abel

/-- Specialization of `dualResidual_eq_zero` to the explicit operator `frobeniusInverse`. -/
theorem dualResidual_frobeniusInverse {K W : Type*} [Field K] [CharZero K] [AddCommGroup W]
    [Module K W] {A : ParabolicHeckeAction K W} (hES : IsEichlerShimuraAction A)
    (diamInv : Module.End K W) (hdiamR : A.diamondOp * diamInv = 1)
    (hdiamL : diamInv * A.diamondOp = 1) : dualResidual A (frobeniusInverse A diamInv) = 0 :=
  dualResidual_eq_zero hES _ (self_mul_frobeniusInverse hES diamInv hdiamR hdiamL)

/-! ### 5. Simultaneous Hecke Eigenspaces and Two-Dimensional Trace-Determinant Rigidity -/

/-- Simultaneous $(T_\ell = a, \langle\ell\rangle = d)$-eigenspace inside $W$, cut out as the
intersection of kernels $\ker(T_\ell - a \cdot \mathrm{id}_W) \cap
\ker(\langle\ell\rangle - d \cdot \mathrm{id}_W)$. -/
def jointHeckeEigenspace {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (A : ParabolicHeckeAction K W) (a d : K) : Submodule K W :=
  LinearMap.ker (A.heckeOp - a • (1 : Module.End K W)) ⊓
    LinearMap.ker (A.diamondOp - d • (1 : Module.End K W))

/-- Membership characterization for `jointHeckeEigenspace A a d`. -/
@[scoped simp]
theorem mem_jointHeckeEigenspace {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {A : ParabolicHeckeAction K W} {a d : K} {w : W} :
    w ∈ jointHeckeEigenspace A a d ↔ A.heckeOp w = a • w ∧ A.diamondOp w = d • w := by
  simp only [jointHeckeEigenspace, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero]

/-- Invariance of `jointHeckeEigenspace A a d` under `A.frobenius` for any commuting triple. -/
theorem frobenius_mem_jointEigenspace {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (A : ParabolicHeckeAction K W) (a d : K) (hcomm : IsCommutingHeckeTriple A)
    {w : W} (hw : w ∈ jointHeckeEigenspace A a d) :
    A.frobenius w ∈ jointHeckeEigenspace A a d := by
  rw [mem_jointHeckeEigenspace] at hw ⊢
  have hFT : A.heckeOp (A.frobenius w) = A.frobenius (A.heckeOp w) := by
    simpa using LinearMap.congr_fun hcomm.1.symm w
  have hFD : A.diamondOp (A.frobenius w) = A.frobenius (A.diamondOp w) := by
    simpa using LinearMap.congr_fun hcomm.2.1.symm w
  rw [hFT, hw.1, map_smul, hFD, hw.2, map_smul]
  exact ⟨rfl, rfl⟩

/-- Disjointness of distinct simultaneous Hecke-diamond eigenspaces whenever $a_1 \ne a_2$ or
$d_1 \ne d_2$. -/
theorem disjoint_jointHeckeEigenspace {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (A : ParabolicHeckeAction K W) {a₁ d₁ a₂ d₂ : K} (hne : a₁ ≠ a₂ ∨ d₁ ≠ d₂) :
    Disjoint (jointHeckeEigenspace A a₁ d₁) (jointHeckeEigenspace A a₂ d₂) := by
  rw [Submodule.disjoint_def]
  intro w hw₁ hw₂
  rw [mem_jointHeckeEigenspace] at hw₁ hw₂
  rcases hne with ha | hd
  · have hdiff : (a₁ - a₂) • w = 0 := by rw [sub_smul, ← hw₁.1, ← hw₂.1, sub_self]
    exact (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr ha)
  · have hdiff : (d₁ - d₂) • w = 0 := by rw [sub_smul, ← hw₁.2, ← hw₂.2, sub_self]
    exact (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hd)

/-- Restriction of `A.frobenius` to the invariant simultaneous eigenspace
`jointHeckeEigenspace A a d`. -/
def restrictedFrobenius {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (A : ParabolicHeckeAction K W) (a d : K) (hcomm : IsCommutingHeckeTriple A) :
    Module.End K (jointHeckeEigenspace A a d) :=
  LinearMap.restrict A.frobenius (fun _ hw => frobenius_mem_jointEigenspace A a d hcomm hw)

/-- Coercion of `restrictedFrobenius` back to the ambient cohomology module $W$. -/
@[scoped simp]
theorem coe_restrictedFrobenius {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (A : ParabolicHeckeAction K W) (a d : K) (hcomm : IsCommutingHeckeTriple A)
    (u : jointHeckeEigenspace A a d) :
    ((restrictedFrobenius A a d hcomm u : jointHeckeEigenspace A a d) : W) =
      A.frobenius u :=
  rfl

/-- Pointwise quadratic relation $\mathrm{Frob}_\ell^2 w = a \mathrm{Frob}_\ell w -
(d \ell^{k-1}) w$ on `jointHeckeEigenspace A a d`. -/
theorem frobenius_sq_on_eigenspace {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {A : ParabolicHeckeAction K W} (hES : IsEichlerShimuraAction A) {a d : K}
    {w : W} (hw : w ∈ jointHeckeEigenspace A a d) :
    (A.frobenius ^ 2) w =
      a • A.frobenius w - (d * (A.goodPrime : K) ^ (A.weight - 1)) • w := by
  have hFw : A.frobenius w ∈ jointHeckeEigenspace A a d :=
    frobenius_mem_jointEigenspace A a d hES.2.2.1 hw
  rw [mem_jointHeckeEigenspace] at hw hFw
  have hsq := LinearMap.congr_fun (frobenius_sq_eq hES) w
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at hsq
  rw [hsq, hFw.1, hw.2, smul_smul, mul_comm ((A.goodPrime : K) ^ (A.weight - 1)) d]

private lemma aeval_heckeCharPoly_endo {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : Module.End K V) (a d : K) (l k : ℕ) :
    Polynomial.aeval F (heckeCharPoly K a d l k) =
      F ^ 2 - a • F + (d * heckeScale K l k) • (1 : Module.End K V) := by
  rw [heckeCharPoly, Polynomial.aeval_add, Polynomial.aeval_sub, Polynomial.aeval_X_pow,
    Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C]
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- Annihilation of every vector $w \in \mathrm{jointHeckeEigenspace}\,A\,a\,d$ under polynomial
evaluation `Polynomial.aeval A.frobenius (heckeCharPoly K a d A.goodPrime A.weight)`. -/
theorem aeval_frobenius_eigenspace {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {A : ParabolicHeckeAction K W} (hES : IsEichlerShimuraAction A) {a d : K}
    {w : W} (hw : w ∈ jointHeckeEigenspace A a d) :
    (Polynomial.aeval A.frobenius (heckeCharPoly K a d A.goodPrime A.weight)) w = 0 := by
  rw [aeval_heckeCharPoly_endo, heckeScale_eq_pow A.goodPrime A.weight hES.1]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  rw [frobenius_sq_on_eigenspace hES hw]
  abel

/-- Exact `Polynomial.aeval` annihilation of `restrictedFrobenius` on `jointHeckeEigenspace A a d`
by `heckeCharPoly`. -/
theorem aeval_restrictedFrobenius {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {A : ParabolicHeckeAction K W} (hES : IsEichlerShimuraAction A) (a d : K) :
    Polynomial.aeval (restrictedFrobenius A a d hES.2.2.1)
        (heckeCharPoly K a d A.goodPrime A.weight) = 0 := by
  rw [aeval_heckeCharPoly_endo, heckeScale_eq_pow A.goodPrime A.weight hES.1]
  ext u
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    one_apply_eq_self, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
    Submodule.coe_zero]
  have hsq_coe :
      (((restrictedFrobenius A a d hES.2.2.1 ^ 2) u : jointHeckeEigenspace A a d) : W) =
        (A.frobenius ^ 2) u.1 := by
    simp [sq]
  rw [hsq_coe, coe_restrictedFrobenius, frobenius_sq_on_eigenspace hES u.2]
  abel

/-- Higher Frobenius power reduction on `jointHeckeEigenspace A a d`: for every $m \in \mathbb{N}$,
$\mathrm{Frob}_\ell^{m+2} w = c_{m+1} \mathrm{Frob}_\ell w - d \sigma_K(\ell, k) c_m w$. -/
theorem frobenius_pow_on_eigenspace {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {A : ParabolicHeckeAction K W} (hES : IsEichlerShimuraAction A) {a d : K}
    {w : W} (hw : w ∈ jointHeckeEigenspace A a d) (m : ℕ) :
    (A.frobenius ^ (m + 2)) w =
      (heckePowerSeq K a d A.goodPrime A.weight (m + 1)) • A.frobenius w -
        (d * heckeScale K A.goodPrime A.weight *
          heckePowerSeq K a d A.goodPrime A.weight m) • w := by
  induction m with
  | zero =>
    simp only [zero_add, heckePowerSeq_one, heckePowerSeq_zero, mul_one]
    rw [heckeScale_eq_pow A.goodPrime A.weight hES.1]
    exact frobenius_sq_on_eigenspace hES hw
  | succ m ih =>
    have hstep : (A.frobenius ^ (m + 3)) w = A.frobenius ((A.frobenius ^ (m + 2)) w) := by
      rw [show m + 3 = 1 + (m + 2) by omega, pow_add, pow_one]
      rfl
    rw [hstep, ih, map_sub, map_smul, map_smul]
    have hsq : A.frobenius (A.frobenius w) =
        a • A.frobenius w - (d * heckeScale K A.goodPrime A.weight) • w := by
      rw [heckeScale_eq_pow A.goodPrime A.weight hES.1]
      simpa [sq] using frobenius_sq_on_eigenspace hES hw
    rw [hsq, smul_sub, smul_smul, smul_smul, heckePowerSeq_add_two]
    rw [sub_smul, mul_comm (heckePowerSeq K a d A.goodPrime A.weight (m + 1)) a]
    rw [mul_comm (heckePowerSeq K a d A.goodPrime A.weight (m + 1))
      (d * heckeScale K A.goodPrime A.weight)]
    abel

/-- Explicit entrywise non-scalarity predicate on $2 \times 2$ matrices over $K$. -/
def IsNonScalarMatTwo {K : Type*} [CommRing K] (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  M 0 1 ≠ 0 ∨ M 1 0 ≠ 0 ∨ M 0 0 ≠ M 1 1

/-- Explicit $2 \times 2$ matrix constructor avoiding semicolon matrix notation. -/
def finTwoMat {R : Type*} (m00 m01 m10 m11 : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then m00 else m01) else (if j = 0 then m10 else m11)

/-- Companion matrix realization $\begin{pmatrix} 0 & -d \sigma_K(\ell, k) \\ 1 & a \end{pmatrix}$
of `heckeCharPoly K a d l k`. -/
def companionMat (K : Type*) [CommRing K] (a d : K) (l k : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  finTwoMat 0 (-(d * heckeScale K l k)) 1 a

/-- Over any nontrivial commutative ring, `companionMat K a d l k` satisfies `IsNonScalarMatTwo`. -/
theorem isNonScalar_companionMat {K : Type*} [CommRing K] [Nontrivial K] (a d : K) (l k : ℕ) :
    IsNonScalarMatTwo (companionMat K a d l k) := by
  right
  left
  simp [companionMat, finTwoMat]

/-- Concrete ground witness for `IsNonScalarMatTwo` over $\mathbb{Q}$. -/
theorem isNonScalarMatTwo_levelEleven :
    IsNonScalarMatTwo (companionMat ℚ (-1) 1 3 2) :=
  isNonScalar_companionMat (-1) 1 3 2

/-- Trace and determinant of `companionMat K a d l k` for weight $k \ge 2$. -/
theorem trace_det_companionMat {K : Type*} [CommRing K] (a d : K) (l k : ℕ) (hk : 2 ≤ k) :
    Matrix.trace (companionMat K a d l k) = a ∧
      Matrix.det (companionMat K a d l k) = d * (l : K) ^ (k - 1) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace_fin_two]
    simp [companionMat, finTwoMat]
  · rw [Matrix.det_fin_two]
    dsimp only [companionMat, finTwoMat]
    rw [heckeScale_eq_pow l k hk]
    simp

/-- Cayley-Hamilton quadratic identity $M^2 - (\mathrm{tr}\,M) M + (\det M) I_2 = 0$ for any
$2 \times 2$ matrix over a commutative ring $K$. -/
theorem cayley_hamilton_matTwo {K : Type*} [CommRing K] (M : Matrix (Fin 2) (Fin 2) K) :
    M ^ 2 - M.trace • M + M.det • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
  ext i j
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  fin_cases i
  · fin_cases j
    · simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
      ring
  · fin_cases j
    · simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
      ring

/-- Over a field $K$, any non-scalar $2 \times 2$ matrix $M$ satisfying
$M^2 - a M + d \ell^{k-1} I_2 = 0$ has $\mathrm{tr}(M) = a$, $\det(M) = d \ell^{k-1}$, and
characteristic polynomial `heckeCharPoly K a d l k`. -/
theorem trace_det_of_quad_matTwo {K : Type*} [Field K] {M : Matrix (Fin 2) (Fin 2) K}
    (hns : IsNonScalarMatTwo M) {a d : K} {l k : ℕ} (hk : 2 ≤ k)
    (hquad : M ^ 2 - a • M + (d * (l : K) ^ (k - 1)) • (1 : Matrix (Fin 2) (Fin 2) K) = 0) :
    Matrix.trace M = a ∧
      Matrix.det M = d * (l : K) ^ (k - 1) ∧
      M.charpoly = heckeCharPoly K a d l k := by
  have hch := cayley_hamilton_matTwo M
  have hdiff : (a - M.trace) • M =
      (d * (l : K) ^ (k - 1) - M.det) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    have hlin :
        (a - M.trace) • M - (d * (l : K) ^ (k - 1) - M.det) • (1 : Matrix (Fin 2) (Fin 2) K) =
          (M ^ 2 - M.trace • M + M.det • (1 : Matrix (Fin 2) (Fin 2) K)) -
            (M ^ 2 - a • M + (d * (l : K) ^ (k - 1)) • (1 : Matrix (Fin 2) (Fin 2) K)) := by
      rw [sub_smul, sub_smul]
      abel
    rw [hch, hquad, sub_zero] at hlin
    exact sub_eq_zero.mp hlin
  have htr_sub : a - M.trace = 0 := by
    by_contra hne
    have h01 : (a - M.trace) * M 0 1 = 0 := by simpa using congr_fun (congr_fun hdiff 0) 1
    have h10 : (a - M.trace) * M 1 0 = 0 := by simpa using congr_fun (congr_fun hdiff 1) 0
    have h00 : (a - M.trace) * M 0 0 = d * (l : K) ^ (k - 1) - M.det := by
      simpa using congr_fun (congr_fun hdiff 0) 0
    have h11 : (a - M.trace) * M 1 1 = d * (l : K) ^ (k - 1) - M.det := by
      simpa using congr_fun (congr_fun hdiff 1) 1
    rcases hns with c1 | c2 | c3
    · exact c1 ((mul_eq_zero.mp h01).resolve_left hne)
    · exact c2 ((mul_eq_zero.mp h10).resolve_left hne)
    · exact c3 (mul_left_cancel₀ hne (h00.trans h11.symm))
  have htr : M.trace = a := (sub_eq_zero.mp htr_sub).symm
  rw [htr_sub, zero_smul] at hdiff
  have hdet0 : 0 = d * (l : K) ^ (k - 1) - M.det := by
    simpa using congr_fun (congr_fun hdiff 0) 0
  have hdet : M.det = d * (l : K) ^ (k - 1) := (sub_eq_zero.mp hdet0.symm).symm
  refine ⟨htr, hdet, ?_⟩
  rw [Matrix.charpoly_fin_two, htr, hdet, heckeCharPoly_eq_pow a d l k hk]

private lemma isNonScalarMatTwo_toMatrix {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : Module.Basis (Fin 2) K V) {F : Module.End K V} (hns : IsNonScalarEndo F) :
    IsNonScalarMatTwo (LinearMap.toMatrix b b F) := by
  by_contra hnot
  have h01 : LinearMap.toMatrix b b F 0 1 = 0 :=
    Classical.byContradiction fun hc => hnot (Or.inl hc)
  have h10 : LinearMap.toMatrix b b F 1 0 = 0 :=
    Classical.byContradiction fun hc => hnot (Or.inr (Or.inl hc))
  have h00 : LinearMap.toMatrix b b F 0 0 = LinearMap.toMatrix b b F 1 1 :=
    Classical.byContradiction fun hc => hnot (Or.inr (Or.inr hc))
  have hmat : LinearMap.toMatrix b b F =
      LinearMap.toMatrix b b ((LinearMap.toMatrix b b F 0 0) • (1 : Module.End K V)) := by
    rw [map_smul, LinearMap.toMatrix_one]
    ext i j
    fin_cases i
    · fin_cases j
      · simp
      · simp [h01]
    · fin_cases j
      · simp [h10]
      · simp [h00]
  exact hns (LinearMap.toMatrix b b F 0 0) ((LinearMap.toMatrix b b).injective hmat)

/-- Abstract two-dimensional Eichler-Shimura trace, determinant, and characteristic polynomial
theorem: on any $2$-dimensional $K$-vector space $V$, a non-scalar endomorphism $F$ annihilated by
`heckeCharPoly K a d l k` ($k \ge 2$) satisfies $\mathrm{tr}(F) = a$, $\det(F) = d \ell^{k-1}$,
and `F.charpoly = heckeCharPoly K a d l k`. -/
theorem trace_det_of_quad_finrank_two {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hdim : Module.finrank K V = 2) {F : Module.End K V}
    (hns : IsNonScalarEndo F) {a d : K} {l k : ℕ} (hk : 2 ≤ k)
    (haeval : Polynomial.aeval F (heckeCharPoly K a d l k) = 0) :
    LinearMap.trace K V F = a ∧ LinearMap.det F = d * (l : K) ^ (k - 1) ∧
      LinearMap.charpoly F = heckeCharPoly K a d l k := by
  let b : Module.Basis (Fin 2) K V := Module.finBasisOfFinrankEq K V hdim
  let M : Matrix (Fin 2) (Fin 2) K := LinearMap.toMatrix b b F
  have hFquad : F ^ 2 - a • F + (d * (l : K) ^ (k - 1)) • (1 : Module.End K V) = 0 := by
    rwa [aeval_heckeCharPoly_endo, heckeScale_eq_pow l k hk] at haeval
  have hMquad : M ^ 2 - a • M + (d * (l : K) ^ (k - 1)) • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
    have hm := congr_arg (LinearMap.toMatrix b b) hFquad
    rwa [map_add, map_sub, map_smul, map_smul, map_zero, sq, LinearMap.toMatrix_mul, ← sq,
      LinearMap.toMatrix_one] at hm
  obtain ⟨htr, hdet, hcp⟩ := trace_det_of_quad_matTwo (isNonScalarMatTwo_toMatrix b hns) hk hMquad
  exact ⟨(LinearMap.trace_eq_matrix_trace K b F).trans htr,
    (LinearMap.det_toMatrix b F).symm.trans hdet, (LinearMap.charpoly_toMatrix F b).symm.trans hcp⟩

/-- Main Eichler-Shimura trace, determinant, and characteristic polynomial corollary on a
two-dimensional simultaneous Hecke eigenspace (`jointHeckeEigenspace A a d`) whose restricted
Frobenius acts non-scalarly. -/
theorem eichlerShimura_plane_trace_det {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {A : ParabolicHeckeAction K W} (hES : IsEichlerShimuraAction A) (a d : K)
    [FiniteDimensional K (jointHeckeEigenspace A a d)]
    (hdim : Module.finrank K (jointHeckeEigenspace A a d) = 2)
    (hns : IsNonScalarEndo (restrictedFrobenius A a d hES.2.2.1)) :
    LinearMap.trace K (jointHeckeEigenspace A a d) (restrictedFrobenius A a d hES.2.2.1) = a ∧
      LinearMap.det (restrictedFrobenius A a d hES.2.2.1) =
        d * (A.goodPrime : K) ^ (A.weight - 1) ∧
      LinearMap.charpoly (restrictedFrobenius A a d hES.2.2.1) =
        heckeCharPoly K a d A.goodPrime A.weight :=
  trace_det_of_quad_finrank_two hdim hns hES.1 (aeval_restrictedFrobenius hES a d)

private lemma trace_pow_pair_finrank_two {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hdim : Module.finrank K V = 2) {F : Module.End K V}
    (hns : IsNonScalarEndo F) {a d : K} {l k : ℕ} (hk : 2 ≤ k)
    (haeval : Polynomial.aeval F (heckeCharPoly K a d l k) = 0) (m : ℕ) :
    LinearMap.trace K V (F ^ m) = newtonPowerSum K a d l k m ∧
      LinearMap.trace K V (F ^ (m + 1)) = newtonPowerSum K a d l k (m + 1) := by
  have htd := trace_det_of_quad_finrank_two hdim hns hk haeval
  have hFsq : F ^ 2 = a • F - (d * heckeScale K l k) • (1 : Module.End K V) := by
    have h0 : F ^ 2 - a • F + (d * heckeScale K l k) • (1 : Module.End K V) = 0 := by
      rwa [aeval_heckeCharPoly_endo] at haeval
    calc
      F ^ 2 = (F ^ 2 - a • F + (d * heckeScale K l k) • (1 : Module.End K V)) +
          (a • F - (d * heckeScale K l k) • (1 : Module.End K V)) := by abel
      _ = a • F - (d * heckeScale K l k) • (1 : Module.End K V) := by rw [h0, zero_add]
  induction m with
  | zero =>
    refine ⟨?_, by rw [zero_add, pow_one, htd.1, newtonPowerSum_one]⟩
    rw [pow_zero, LinearMap.trace_one, hdim]
    simp
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hpow : F ^ (m + 2) = a • (F ^ (m + 1)) - (d * heckeScale K l k) • (F ^ m) := by
      rw [pow_add, hFsq, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← pow_succ]
    rw [hpow, map_sub, map_smul, map_smul, ih.2, ih.1, newtonPowerSum_add_two]
    simp [smul_eq_mul]

/-- Lefschetz-Hecke power-trace identity on a two-dimensional simultaneous eigenspace: for every
$m \in \mathbb{N}$, $\mathrm{tr}(\mathrm{Frob}_\ell^m \mid V_{a, d}) = p_m(a, d, \ell, k)$. -/
theorem trace_pow_restrictedFrobenius {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {A : ParabolicHeckeAction K W} (hES : IsEichlerShimuraAction A) (a d : K)
    [FiniteDimensional K (jointHeckeEigenspace A a d)]
    (hdim : Module.finrank K (jointHeckeEigenspace A a d) = 2)
    (hns : IsNonScalarEndo (restrictedFrobenius A a d hES.2.2.1)) (m : ℕ) :
    LinearMap.trace K (jointHeckeEigenspace A a d)
        ((restrictedFrobenius A a d hES.2.2.1) ^ m) =
      newtonPowerSum K a d A.goodPrime A.weight m :=
  (trace_pow_pair_finrank_two hdim hns hES.1 (aeval_restrictedFrobenius hES a d) m).1

/-! ### 6. Concrete Pairwise-Distinct Ground Realizations on `Fin 4 → ℚ` -/

/-- Block-diagonal $4 \times 4$ matrix assembled from two $2 \times 2$ blocks $B_1$ on $\{0, 1\}$
and $B_2$ on $\{2, 3\}$. -/
def blockDiagFour {R : Type*} [Zero R]
    (B₁ B₂ : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R
  | 0, 0 => B₁ 0 0
  | 0, 1 => B₁ 0 1
  | 1, 0 => B₁ 1 0
  | 1, 1 => B₁ 1 1
  | 2, 2 => B₂ 0 0
  | 2, 3 => B₂ 0 1
  | 3, 2 => B₂ 1 0
  | 3, 3 => B₂ 1 1
  | _, _ => 0

/-- Diagonal $4 \times 4$ matrix with scalar $c_1$ on $\{0, 1\}$ and scalar $c_2$ on $\{2, 3\}$. -/
def diagTwoTwo {R : Type*} [Zero R] (c₁ c₂ : R) : Matrix (Fin 4) (Fin 4) R :=
  blockDiagFour (finTwoMat c₁ 0 0 c₁) (finTwoMat c₂ 0 0 c₂)

/-- Standard basis vector $e_i \in \mathrm{Fin}\,4 \to \mathbb{Q}$ with $1$ at coordinate $i$. -/
def basisVecFour (i : Fin 4) : Fin 4 → ℚ := fun j => if j = i then 1 else 0

private lemma toLin'_mul_end (M N : Matrix (Fin 4) (Fin 4) ℚ) :
    Matrix.toLin' M * Matrix.toLin' N = Matrix.toLin' (M * N) := (Matrix.toLin'_mul M N).symm

/-- Block-diagonal multiplication law `blockDiagFour A₁ A₂ * blockDiagFour B₁ B₂ =
blockDiagFour (A₁ * B₁) (A₂ * B₂)`. -/
theorem blockDiagFour_mul {R : Type*} [CommRing R] (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    blockDiagFour A₁ A₂ * blockDiagFour B₁ B₂ = blockDiagFour (A₁ * B₁) (A₂ * B₂) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i
  · fin_cases j
    · simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [blockDiagFour]
    · simp [blockDiagFour]
  · fin_cases j
    · simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [blockDiagFour]
    · simp [blockDiagFour]
  · fin_cases j
    · simp [blockDiagFour]
    · simp [blockDiagFour]
    · simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases j
    · simp [blockDiagFour]
    · simp [blockDiagFour]
    · simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_two]

/-- Additivity of trace across `blockDiagFour`:
$\mathrm{tr}(\mathrm{blockDiagFour}\,B_1\,B_2) = \mathrm{tr}(B_1) + \mathrm{tr}(B_2)$. -/
theorem trace_blockDiagFour {R : Type*} [CommRing R] (B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace (blockDiagFour B₁ B₂) = Matrix.trace B₁ + Matrix.trace B₂ := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, Fin.sum_univ_two, blockDiagFour]
  ring

/-- Multiplicativity of determinant across `blockDiagFour`:
$\det(\mathrm{blockDiagFour}\,B_1\,B_2) = \det(B_1) \det(B_2)$. -/
theorem det_blockDiagFour {R : Type*} [CommRing R] (B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    Matrix.det (blockDiagFour B₁ B₂) = Matrix.det B₁ * Matrix.det B₂ := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h02 : blockDiagFour B₁ B₂ 0 2 = 0 := rfl
  have h03 : blockDiagFour B₁ B₂ 0 3 = 0 := rfl
  rw [h02, h03]
  simp only [mul_zero, zero_mul]
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero, Fin.sum_univ_three, Fin.sum_univ_three]
  have hs11 : ((blockDiagFour B₁ B₂).submatrix Fin.succ (Fin.succAbove 0)) 0 1 = 0 := rfl
  have hs12 : ((blockDiagFour B₁ B₂).submatrix Fin.succ (Fin.succAbove 0)) 0 2 = 0 := rfl
  have hs21 : ((blockDiagFour B₁ B₂).submatrix Fin.succ (Fin.succAbove 1)) 0 1 = 0 := rfl
  have hs22 : ((blockDiagFour B₁ B₂).submatrix Fin.succ (Fin.succAbove 1)) 0 2 = 0 := rfl
  rw [hs11, hs12, hs21, hs22]
  simp only [mul_zero, zero_mul]
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.det_fin_two B₁, Matrix.det_fin_two B₂]
  have ha0 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have ha1 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have ha2 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have hs3 : (2 : Fin 3).succ = 3 := rfl
  simp only [Fin.isValue, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.succAbove_zero, ha0, ha1, ha2, hs3, blockDiagFour]
  norm_num
  ring

private lemma finTwoMat_scalar_comm {R : Type*} [CommRing R] (B : Matrix (Fin 2) (Fin 2) R)
    (c : R) : B * finTwoMat c 0 0 c = finTwoMat c 0 0 c * B := by
  ext i j
  fin_cases i
  · fin_cases j
    · simp [finTwoMat, Matrix.mul_apply]
      ring
    · simp [finTwoMat, Matrix.mul_apply]
      ring
  · fin_cases j
    · simp [finTwoMat, Matrix.mul_apply]
      ring
    · simp [finTwoMat, Matrix.mul_apply]
      ring

private lemma blockDiagFour_comm_diag {R : Type*} [CommRing R]
    (B₁ B₂ : Matrix (Fin 2) (Fin 2) R) (c₁ c₂ : R) :
    blockDiagFour B₁ B₂ * diagTwoTwo c₁ c₂ = diagTwoTwo c₁ c₂ * blockDiagFour B₁ B₂ := by
  rw [diagTwoTwo, blockDiagFour_mul, blockDiagFour_mul]
  rw [finTwoMat_scalar_comm B₁ c₁, finTwoMat_scalar_comm B₂ c₂]

private lemma toLin'_comm_of_eq {M N : Matrix (Fin 4) (Fin 4) ℚ} (h : M * N = N * M) :
    Matrix.toLin' M * Matrix.toLin' N = Matrix.toLin' N * Matrix.toLin' M := by
  rw [toLin'_mul_end, toLin'_mul_end, h]

private lemma isUnit_diagTwoTwo {c₁ c₂ : ℚ} (h₁ : c₁ * c₁ = 1) (h₂ : c₂ * c₂ = 1) :
    IsUnit (Matrix.toLin' (diagTwoTwo c₁ c₂)) := by
  let D : Module.End ℚ (Fin 4 → ℚ) := Matrix.toLin' (diagTwoTwo c₁ c₂)
  have hsq : D * D = 1 := by
    refine LinearMap.ext fun v => funext fun i => ?_
    rw [mul_apply_eq_comp, one_apply_eq_self]
    dsimp only [Function.comp_apply, D, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    simp only [Fin.sum_univ_four]
    fin_cases i
    · simp [diagTwoTwo, blockDiagFour, finTwoMat, ← mul_assoc, h₁]
    · simp [diagTwoTwo, blockDiagFour, finTwoMat, ← mul_assoc, h₁]
    · simp [diagTwoTwo, blockDiagFour, finTwoMat, ← mul_assoc, h₂]
    · simp [diagTwoTwo, blockDiagFour, finTwoMat, ← mul_assoc, h₂]
  exact ⟨⟨D, D, hsq, hsq⟩, rfl⟩

private lemma congruence_block_companion (a₁ d₁ a₂ d₂ q : ℚ) :
    Matrix.toLin'
        (blockDiagFour (finTwoMat 0 (-(d₁ * q)) 1 a₁) (finTwoMat 0 (-(d₂ * q)) 1 a₂)) ^ 2 -
      Matrix.toLin' (diagTwoTwo a₁ a₂) *
        Matrix.toLin'
          (blockDiagFour (finTwoMat 0 (-(d₁ * q)) 1 a₁) (finTwoMat 0 (-(d₂ * q)) 1 a₂)) +
      q • Matrix.toLin' (diagTwoTwo d₁ d₂) = 0 := by
  refine LinearMap.ext fun v => funext fun i => ?_
  rw [LinearMap.add_apply, LinearMap.sub_apply, sq, mul_apply_eq_comp, mul_apply_eq_comp,
    LinearMap.smul_apply, LinearMap.zero_apply]
  dsimp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  simp only [Fin.sum_univ_four, smul_eq_mul]
  fin_cases i
  · simp [diagTwoTwo, blockDiagFour, finTwoMat]
    ring
  · simp [diagTwoTwo, blockDiagFour, finTwoMat]
    ring
  · simp [diagTwoTwo, blockDiagFour, finTwoMat]
    ring
  · simp [diagTwoTwo, blockDiagFour, finTwoMat]
    ring

private lemma diagTwoTwo_basis0 (c₁ c₂ : ℚ) :
    Matrix.toLin' (diagTwoTwo c₁ c₂) (basisVecFour 0) = c₁ • basisVecFour 0 := by
  ext i
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  fin_cases i
  · simp [diagTwoTwo, blockDiagFour, finTwoMat, basisVecFour]
  · simp [diagTwoTwo, blockDiagFour, finTwoMat, basisVecFour]
  · simp [diagTwoTwo, blockDiagFour, basisVecFour]
  · simp [diagTwoTwo, blockDiagFour, basisVecFour]

private lemma diagTwoTwo_basis2 (c₁ c₂ : ℚ) :
    Matrix.toLin' (diagTwoTwo c₁ c₂) (basisVecFour 2) = c₂ • basisVecFour 2 := by
  ext i
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  fin_cases i
  · simp [diagTwoTwo, blockDiagFour, basisVecFour]
  · simp [diagTwoTwo, blockDiagFour, basisVecFour]
  · simp [diagTwoTwo, blockDiagFour, finTwoMat, basisVecFour]
  · simp [diagTwoTwo, blockDiagFour, finTwoMat, basisVecFour]

private lemma basisVecFour_ne_zero (i : Fin 4) : basisVecFour i ≠ 0 := fun h => by
  have hi : basisVecFour i i = 0 := congr_fun h i
  simp [basisVecFour] at hi

private lemma toLin'_basis (M : Matrix (Fin 4) (Fin 4) ℚ) (i j : Fin 4) :
    Matrix.toLin' M (basisVecFour j) i = M i j := by
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, basisVecFour]

private lemma toLin'_ne_entry {M N : Matrix (Fin 4) (Fin 4) ℚ} (i j : Fin 4)
    (hne : M i j ≠ N i j) : Matrix.toLin' M ≠ Matrix.toLin' N := fun h =>
  hne ((toLin'_basis M i j).symm.trans
    ((congr_fun (LinearMap.congr_fun h (basisVecFour j)) i).trans (toLin'_basis N i j)))

private lemma isNonScalar_diagTwoTwo {c₁ c₂ : ℚ} (hne : c₁ ≠ c₂) :
    IsNonScalarEndo (Matrix.toLin' (diagTwoTwo c₁ c₂)) := fun c hc => by
  have h0 := (toLin'_basis (diagTwoTwo c₁ c₂) 0 0).symm.trans
    (congr_fun (LinearMap.congr_fun hc (basisVecFour 0)) 0)
  have h2 := (toLin'_basis (diagTwoTwo c₁ c₂) 2 2).symm.trans
    (congr_fun (LinearMap.congr_fun hc (basisVecFour 2)) 2)
  simp only [diagTwoTwo, blockDiagFour, finTwoMat, LinearMap.smul_apply, one_apply_eq_self,
    Pi.smul_apply, basisVecFour, Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one] at h0 h2
  exact hne (h0.trans h2.symm)

private lemma isNonScalar_entry10 {M : Matrix (Fin 4) (Fin 4) ℚ} (hne : M 1 0 ≠ 0) :
    IsNonScalarEndo (Matrix.toLin' M) := fun c hc => by
  have hval := (toLin'_basis M 1 0).symm.trans
    (congr_fun (LinearMap.congr_fun hc (basisVecFour 0)) 1)
  have hrhs : (c • (1 : Module.End ℚ (Fin 4 → ℚ))) (basisVecFour 0) 1 = 0 := by
    simp [basisVecFour]
  exact hne (hval.trans hrhs)

private lemma det_toLin_blockDiag (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℚ) :
    LinearMap.det (Matrix.toLin' (blockDiagFour B₁ B₂)) =
      (B₁ 0 0 * B₁ 1 1 - B₁ 0 1 * B₁ 1 0) * (B₂ 0 0 * B₂ 1 1 - B₂ 0 1 * B₂ 1 0) := by
  rw [LinearMap.det_toLin', det_blockDiagFour, Matrix.det_fin_two, Matrix.det_fin_two]

/-- Ground producer 1 on `Fin 4 → ℚ`: weight $k = 2$, level $N = 11$, $p = 7$, good prime
$\ell = 3$ ($\ell^{k-1} = 3$), with $(a_1, \varepsilon_1) = (-1, 1)$ and $(a_2, \varepsilon_2) =
(2, -1)$. -/
noncomputable def levelElevenWeightTwoAction : ParabolicHeckeAction ℚ (Fin 4 → ℚ) where
  weight := 2
  level := 11
  adicPrime := 7
  goodPrime := 3
  frobenius := Matrix.toLin' (blockDiagFour (finTwoMat 0 (-3) 1 (-1)) (finTwoMat 0 3 1 2))
  heckeOp := Matrix.toLin' (diagTwoTwo (-1) 2)
  diamondOp := Matrix.toLin' (diagTwoTwo 1 (-1))

/-- Ground producer 2 on `Fin 4 → ℚ`: weight $k = 4$, level $N = 5$, $p = 3$, good prime
$\ell = 2$ ($\ell^{k-1} = 8$), with $(a_1, \varepsilon_1) = (3, -1)$ and $(a_2, \varepsilon_2) =
(-4, 1)$. -/
noncomputable def levelFiveWeightFourAction : ParabolicHeckeAction ℚ (Fin 4 → ℚ) where
  weight := 4
  level := 5
  adicPrime := 3
  goodPrime := 2
  frobenius := Matrix.toLin' (blockDiagFour (finTwoMat 0 8 1 3) (finTwoMat 0 (-8) 1 (-4)))
  heckeOp := Matrix.toLin' (diagTwoTwo 3 (-4))
  diamondOp := Matrix.toLin' (diagTwoTwo (-1) 1)

/-- Direct-head producer: `levelElevenWeightTwoAction` satisfies `IsCommutingHeckeTriple`. -/
theorem isCommuting_levelEleven : IsCommutingHeckeTriple levelElevenWeightTwoAction :=
  ⟨toLin'_comm_of_eq (blockDiagFour_comm_diag _ _ _ _),
    toLin'_comm_of_eq (blockDiagFour_comm_diag _ _ _ _),
    toLin'_comm_of_eq (blockDiagFour_comm_diag _ _ _ _),
    isUnit_diagTwoTwo (by norm_num) (by norm_num)⟩

/-- Direct-head producer: `levelElevenWeightTwoAction` satisfies `IsEichlerShimuraAction`. -/
theorem isEichlerShimura_levelEleven : IsEichlerShimuraAction levelElevenWeightTwoAction := by
  refine ⟨by decide, isGoodPrime_eleven_seven_three, isCommuting_levelEleven, ?_⟩
  dsimp only [congruenceResidual, levelElevenWeightTwoAction]
  have hpow : ((3 : ℕ) : ℚ) ^ (2 - 1) = 3 := by norm_num
  have h1 : (-(1 * 3) : ℚ) = -3 := by norm_num
  have h2 : (-((-1) * 3) : ℚ) = 3 := by norm_num
  have hc := congruence_block_companion (-1) 1 2 (-1) 3
  rw [h1, h2] at hc
  rw [hpow]
  exact hc

/-- Direct-head producer: `levelElevenWeightTwoAction.frobenius` satisfies `IsNonScalarEndo`. -/
theorem isNonScalarEndo_eleven_frob : IsNonScalarEndo levelElevenWeightTwoAction.frobenius :=
  isNonScalar_entry10 (by norm_num [blockDiagFour, finTwoMat])

/-- Direct-head producer: `levelElevenWeightTwoAction` satisfies `IsNonScalarTriple`. -/
theorem isNonScalarTriple_levelEleven : IsNonScalarTriple levelElevenWeightTwoAction :=
  ⟨isNonScalarEndo_eleven_frob, isNonScalar_diagTwoTwo (by norm_num),
    isNonScalar_diagTwoTwo (by norm_num)⟩

/-- Direct-head producer: `levelFiveWeightFourAction` satisfies `IsCommutingHeckeTriple`. -/
theorem isCommuting_levelFive : IsCommutingHeckeTriple levelFiveWeightFourAction :=
  ⟨toLin'_comm_of_eq (blockDiagFour_comm_diag _ _ _ _),
    toLin'_comm_of_eq (blockDiagFour_comm_diag _ _ _ _),
    toLin'_comm_of_eq (blockDiagFour_comm_diag _ _ _ _),
    isUnit_diagTwoTwo (by norm_num) (by norm_num)⟩

/-- Direct-head producer: `levelFiveWeightFourAction` satisfies `IsEichlerShimuraAction`. -/
theorem isEichlerShimura_levelFive : IsEichlerShimuraAction levelFiveWeightFourAction := by
  refine ⟨by decide, isGoodPrime_five_three_two, isCommuting_levelFive, ?_⟩
  dsimp only [congruenceResidual, levelFiveWeightFourAction]
  have hpow : ((2 : ℕ) : ℚ) ^ (4 - 1) = 8 := by norm_num
  have h1 : (-((-1) * 8) : ℚ) = 8 := by norm_num
  have h2 : (-(1 * 8) : ℚ) = -8 := by norm_num
  have hc := congruence_block_companion 3 (-1) (-4) 1 8
  rw [h1, h2] at hc
  rw [hpow]
  exact hc

/-- Direct-head producer: `levelFiveWeightFourAction` satisfies `IsNonScalarTriple`. -/
theorem isNonScalarTriple_levelFive : IsNonScalarTriple levelFiveWeightFourAction :=
  ⟨isNonScalar_entry10 (by norm_num [blockDiagFour, finTwoMat]),
    isNonScalar_diagTwoTwo (by norm_num), isNonScalar_diagTwoTwo (by norm_num)⟩

/-- Invertibility, trace, and determinant of `levelElevenWeightTwoAction.frobenius`. -/
theorem invariants_levelEleven :
    IsUnit levelElevenWeightTwoAction.frobenius ∧
      LinearMap.trace ℚ (Fin 4 → ℚ) levelElevenWeightTwoAction.frobenius = 1 ∧
      LinearMap.det levelElevenWeightTwoAction.frobenius = -9 := by
  refine ⟨isUnit_frobenius_of_es isEichlerShimura_levelEleven, ?_, ?_⟩
  · dsimp only [levelElevenWeightTwoAction]
    rw [Matrix.trace_toLin'_eq, trace_blockDiagFour, Matrix.trace_fin_two, Matrix.trace_fin_two]
    norm_num [finTwoMat]
  · dsimp only [levelElevenWeightTwoAction]
    rw [det_toLin_blockDiag]
    norm_num [finTwoMat]

/-- Invertibility, trace, and determinant of `levelFiveWeightFourAction.frobenius`. -/
theorem invariants_levelFive :
    IsUnit levelFiveWeightFourAction.frobenius ∧
      LinearMap.trace ℚ (Fin 4 → ℚ) levelFiveWeightFourAction.frobenius = -1 ∧
      LinearMap.det levelFiveWeightFourAction.frobenius = -64 := by
  refine ⟨isUnit_frobenius_of_es isEichlerShimura_levelFive, ?_, ?_⟩
  · dsimp only [levelFiveWeightFourAction]
    rw [Matrix.trace_toLin'_eq, trace_blockDiagFour, Matrix.trace_fin_two, Matrix.trace_fin_two]
    norm_num [finTwoMat]
  · dsimp only [levelFiveWeightFourAction]
    rw [det_toLin_blockDiag]
    norm_num [finTwoMat]

/-- Nonzero basis vectors in the two simultaneous eigenspaces of `levelElevenWeightTwoAction`. -/
theorem eigenspace_basis_levelEleven :
    basisVecFour 0 ∈ jointHeckeEigenspace levelElevenWeightTwoAction (-1) 1 ∧
      basisVecFour 2 ∈ jointHeckeEigenspace levelElevenWeightTwoAction 2 (-1) ∧
      basisVecFour 0 ≠ 0 :=
  ⟨mem_jointHeckeEigenspace.mpr ⟨diagTwoTwo_basis0 (-1) 2, diagTwoTwo_basis0 1 (-1)⟩,
    mem_jointHeckeEigenspace.mpr ⟨diagTwoTwo_basis2 (-1) 2, diagTwoTwo_basis2 1 (-1)⟩,
    basisVecFour_ne_zero 0⟩

/-- Nonzero basis vectors in the two simultaneous eigenspaces of `levelFiveWeightFourAction`. -/
theorem eigenspace_basis_levelFive :
    basisVecFour 0 ∈ jointHeckeEigenspace levelFiveWeightFourAction 3 (-1) ∧
      basisVecFour 2 ∈ jointHeckeEigenspace levelFiveWeightFourAction (-4) 1 ∧
      basisVecFour 2 ≠ 0 :=
  ⟨mem_jointHeckeEigenspace.mpr ⟨diagTwoTwo_basis0 3 (-4), diagTwoTwo_basis0 (-1) 1⟩,
    mem_jointHeckeEigenspace.mpr ⟨diagTwoTwo_basis2 3 (-4), diagTwoTwo_basis2 (-1) 1⟩,
    basisVecFour_ne_zero 2⟩

/-- Fieldwise distinctness of all four arithmetic parameters across the two ground producers. -/
theorem distinct_arithmetic_fields :
    levelElevenWeightTwoAction.weight ≠ levelFiveWeightFourAction.weight ∧
      levelElevenWeightTwoAction.level ≠ levelFiveWeightFourAction.level ∧
      levelElevenWeightTwoAction.adicPrime ≠ levelFiveWeightFourAction.adicPrime ∧
      levelElevenWeightTwoAction.goodPrime ≠ levelFiveWeightFourAction.goodPrime :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Fieldwise distinctness of all three operator fields across the two ground producers. -/
theorem distinct_operator_fields :
    levelElevenWeightTwoAction.frobenius ≠ levelFiveWeightFourAction.frobenius ∧
      levelElevenWeightTwoAction.heckeOp ≠ levelFiveWeightFourAction.heckeOp ∧
      levelElevenWeightTwoAction.diamondOp ≠ levelFiveWeightFourAction.diamondOp :=
  ⟨toLin'_ne_entry 0 1 (by norm_num [blockDiagFour, finTwoMat]),
    toLin'_ne_entry 0 0 (by norm_num [diagTwoTwo, blockDiagFour, finTwoMat]),
    toLin'_ne_entry 0 0 (by norm_num [diagTwoTwo, blockDiagFour, finTwoMat])⟩

/-! ### 7. Bad-Reduction Steinberg, Residual-Prime, and Scalar Sharpness Barriers -/

/-- Steinberg bad-reduction counterexample at $(N, p, \ell) = (6, 5, 3)$ where $\ell = 3 \mid 6 =
N$ and local Frobenius has a nontrivial singular kernel. -/
noncomputable def badPrimeSteinbergAction : ParabolicHeckeAction ℚ (Fin 4 → ℚ) where
  weight := 2
  level := 6
  adicPrime := 5
  goodPrime := 3
  frobenius := Matrix.toLin' (blockDiagFour (finTwoMat 1 1 0 0) (finTwoMat 0 (-3) 1 2))
  heckeOp := Matrix.toLin' (diagTwoTwo 1 2)
  diamondOp := Matrix.toLin' (diagTwoTwo 1 (-1))

/-- At the level-dividing prime $\ell = 3 \mid 6$, `badPrimeSteinbergAction` violates both
`IsGoodPrime` and `IsEichlerShimuraAction`, and its Frobenius endomorphism is non-invertible with
determinant $0$. -/
theorem badPrimeSteinberg_sharpness :
    ¬ IsGoodPrime badPrimeSteinbergAction.level badPrimeSteinbergAction.adicPrime
        badPrimeSteinbergAction.goodPrime ∧
      ¬ IsEichlerShimuraAction badPrimeSteinbergAction ∧
      LinearMap.det badPrimeSteinbergAction.frobenius = 0 ∧
      ¬ IsUnit badPrimeSteinbergAction.frobenius := by
  have hng : ¬ IsGoodPrime badPrimeSteinbergAction.level badPrimeSteinbergAction.adicPrime
      badPrimeSteinbergAction.goodPrime := not_isGoodPrime_of_dvd_level (by decide)
  have hdet0 : LinearMap.det badPrimeSteinbergAction.frobenius = 0 := by
    dsimp only [badPrimeSteinbergAction]
    rw [det_toLin_blockDiag]
    norm_num [finTwoMat]
  exact ⟨hng, fun hES => hng hES.2.1, hdet0, fun hu => (LinearMap.isUnit_det _ hu).ne_zero hdet0⟩

/-- Residual-prime singular counterexample at $(N, p, \ell) = (11, 3, 3)$ ($\ell = p = 3$) with
vanishing $\bmod\,p$ diamond action $\langle p \rangle = 0$ and rank-$2$ idempotent Frobenius. -/
noncomputable def residualSingularAction : ParabolicHeckeAction ℚ (Fin 4 → ℚ) where
  weight := 2
  level := 11
  adicPrime := 3
  goodPrime := 3
  frobenius := Matrix.toLin' (blockDiagFour (finTwoMat 1 0 0 0) (finTwoMat 2 0 0 0))
  heckeOp := Matrix.toLin' (diagTwoTwo 1 2)
  diamondOp := 0

/-- Although `congruenceResidual residualSingularAction = 0` holds, the failure of $\ell \ne p$
and diamond invertibility allows `residualSingularAction.frobenius` to be singular (`¬ IsUnit`),
demonstrating sharpness of `IsGoodPrime` and `IsUnit A.diamondOp` in `isUnit_frobenius_of_es`. -/
theorem residualSingular_sharpness :
    congruenceResidual residualSingularAction = 0 ∧
      ¬ IsGoodPrime residualSingularAction.level residualSingularAction.adicPrime
        residualSingularAction.goodPrime ∧
      ¬ IsEichlerShimuraAction residualSingularAction ∧
      ¬ IsUnit residualSingularAction.frobenius := by
  have hres : congruenceResidual residualSingularAction = 0 := by
    dsimp only [congruenceResidual, residualSingularAction]
    rw [smul_zero, add_zero]
    refine LinearMap.ext fun v => funext fun i => ?_
    rw [LinearMap.sub_apply, sq, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.zero_apply]
    dsimp only [Function.comp_apply, Pi.sub_apply, Pi.zero_apply,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    simp only [Fin.sum_univ_four]
    fin_cases i
    · simp [diagTwoTwo, blockDiagFour, finTwoMat]
    · simp [diagTwoTwo, blockDiagFour, finTwoMat]
    · simp [diagTwoTwo, blockDiagFour, finTwoMat]
    · simp [diagTwoTwo, blockDiagFour, finTwoMat]
  have hng := not_isGoodPrime_self 11 3
  refine ⟨hres, hng, fun hES => hng hES.2.1, fun hu => ?_⟩
  have hdet0 : LinearMap.det residualSingularAction.frobenius = 0 := by
    dsimp only [residualSingularAction]
    rw [det_toLin_blockDiag]
    norm_num [finTwoMat]
  exact (LinearMap.isUnit_det _ hu).ne_zero hdet0

/-- Scalar $2 \times 2$ matrix $3 I_2$ over $\mathbb{Q}$ demonstrating sharpness of
`IsNonScalarMatTwo` in `trace_det_of_quad_matTwo`: $M = 3 I_2$ satisfies
$M^2 - 4 M + 3 I_2 = 0$, yet $\mathrm{tr}(M) = 6 \ne 4$ and $\det(M) = 9 \ne 3$. -/
theorem scalar_matTwo_sharpness :
    ¬ IsNonScalarMatTwo (finTwoMat (3 : ℚ) 0 0 3) ∧
      (finTwoMat (3 : ℚ) 0 0 3) ^ 2 - (4 : ℚ) • finTwoMat (3 : ℚ) 0 0 3 +
        ((1 : ℚ) * (3 : ℚ) ^ (2 - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℚ) = 0 ∧
      Matrix.trace (finTwoMat (3 : ℚ) 0 0 3) ≠ 4 ∧
      Matrix.det (finTwoMat (3 : ℚ) 0 0 3) ≠ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hns
    rcases hns with h1 | h2 | h3
    · exact h1 rfl
    · exact h2 rfl
    · exact h3 rfl
  · ext i j
    fin_cases i
    · fin_cases j
      · norm_num [sq, finTwoMat, Matrix.mul_apply, Fin.sum_univ_two]
      · norm_num [sq, finTwoMat, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · norm_num [sq, finTwoMat, Matrix.mul_apply, Fin.sum_univ_two]
      · norm_num [sq, finTwoMat, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.trace_fin_two]
    norm_num [finTwoMat]
  · rw [Matrix.det_fin_two]
    norm_num [finTwoMat]

end NumberTheory.GaloisRepresentations.EichlerShimuraRelation

end

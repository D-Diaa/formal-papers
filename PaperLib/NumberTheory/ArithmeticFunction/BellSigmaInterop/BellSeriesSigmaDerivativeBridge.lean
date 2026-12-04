module

public import PaperLib.NumberTheory.ArithmeticFunction.ArithmeticDerivative
public import PaperLib.NumberTheory.ArithmeticFunction.BellSeries
public import PaperLib.NumberTheory.DirichletCharacter.PrimitiveCount
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.NumberTheory.ArithmeticFunction.Independence
public import TauCeti.NumberTheory.ArithmeticFunction.PrimeRecurrence
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Congruence

import PaperLib.NumberTheory.ArithmeticFunction.JordanTotient
import Mathlib.Tactic.LinearCombination

/-!
# Bell Series, Rational Functions, Hecke Recurrences, and Arithmetic Derivative Bridges

This module unifies four interlocking parts of multiplicative arithmetic function theory:

1. **Rational Bell series in formal power series and `RatFunc` / `LaurentSeries`**: expresses
   the Bell series of $\zeta$, $\mu$, $\mathrm{pow}_k$, $\mathrm{id}$, Euler's totient $\varphi$,
   and divisor power sums $\sigma_k$ as explicit inverses in $K\llbracket X \rrbracket$ and as
   rational functions in $K(X) \hookrightarrow K(\!(X)\!)$ via `RatFunc.coeToLaurentSeries` and
   `RatFunc.coe_coe`.
2. **Dirichlet convolution and inverse Bell-series bridge**: unifies
   `ArithmeticFunction.bellSeries_mul`, `ArithmeticFunction.bellSeriesAlgHom`, and
   `ArithmeticFunction.bellSeries_inverse` with the classical convolutions
   $\mu * \sigma_k = \mathrm{pow}_k$, $\varphi * \zeta = \mathrm{id}$, and
   $\varphi * \sigma_0 = \sigma_1$ (together with a concrete separation witness at $n = 2$ showing
   $\varphi * \sigma_0 \neq \mathrm{id}$).
3. **Second-order prime-power recurrences and Ramanujan–Silverman congruences**: derives
   `ArithmeticFunction.HasPrimePowerRec (σ k) (fun p ↦ p ^ k)` from
   `ArithmeticFunction.sigma_prime_pow_succ`, establishes the coprime Hecke multiplication
   recurrence via `TauCeti.prime_mul_eq_of_prime_pow_recurrence_of_coprime_mul_eq`, and pairs the
   quadratic Bell-series characterization with the modular congruence
   $12 \mid 5\,\sigma_k(n) + 7\,\sigma_{k+2}(n)$ for $k \ge 2$ from
   `TauCeti.twelve_dvd_five_mul_sigma_add_seven_mul_sigma_add_two`.
4. **Arithmetic-derivative weight and logarithmic derivatives**: defines the completely additive
   arithmetic function `arithDerivWeight` ($\delta_D(n) = \sum_{p \mid n} v_p(n) / p$) over any
   field `K` of characteristic zero, bridges it with `Nat.arithmeticDerivative`,
   `ArithmeticFunction.pmul`, and `ArithmeticFunction.logDeriv`, and derives the multiplicative
   logarithmic-derivative formula.
5. **Fixed points of the arithmetic derivative**: classifies all nonzero fixed points of
   `Nat.arithmeticDerivative` as precisely $n = p^p$ for primes $p$ (and all fixed points as
   $n = 0$ or $n = p^p$), with concrete positive and negative witnesses.

All results are proved under standard Lean axioms.

## Main declarations

- `NumberTheory.ArithSieveInterop.bellSeries_sigma_powerSeries_inv_eq`,
  `NumberTheory.ArithSieveInterop.bellSeries_sigma_rationalFunction_eq`: closed-form rational
  Bell series for $\sigma_k$, $\varphi$, and $\mu$.
- `NumberTheory.ArithSieveInterop.bellSeries_dirichletMul_eq_mul_bridge`: unified Dirichlet
  convolution Bell-series bridge.
- `NumberTheory.ArithSieveInterop.hasPrimePowerRec_sigma`,
  `NumberTheory.ArithSieveInterop.sigma_prime_mul_eq_of_coprime`,
  `NumberTheory.ArithSieveInterop.sigma_primeRecurrence_ramanujan_congruence`,
  `NumberTheory.ArithSieveInterop.ramanujan_sigma_congruence_sharpness_witness`: prime-power and
  Hecke recurrences for $\sigma_k$, the Ramanujan–Silverman congruence modulo $12$, and boundary
  sharpness witnesses at $k = 0, 1$.
- `NumberTheory.ArithSieveInterop.arithDerivWeight`,
  `NumberTheory.ArithSieveInterop.isCompletelyAdditive_arithDerivWeight`,
  `NumberTheory.ArithSieveInterop.arithDeriv_logFormula_multiplicative_weight`: the completely
  additive weight $\delta_D$ and its logarithmic-derivative bridge.
- `NumberTheory.ArithSieveInterop.arithDeriv_fixedPoint_eq_p_pow_p`,
  `NumberTheory.ArithSieveInterop.arithDeriv_fixedPoint_iff`: classification of fixed points of
  `Nat.arithmeticDerivative`.
-/

public section

namespace NumberTheory.ArithSieveInterop

open ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.sigma
open scoped LaurentSeries RatFunc

/-! ### Rational Bell series in `PowerSeries` and `RatFunc` / `LaurentSeries` -/

section RationalBellSeries

private lemma one_sub_X_poly_toPowerSeries (R : Type*) [CommRing R] :
    ((1 - Polynomial.X : Polynomial R) : PowerSeries R) = 1 - PowerSeries.X := by
  simp

private lemma one_sub_C_mul_X_poly_toPowerSeries (R : Type*) [CommRing R] (c : R) :
    ((1 - Polynomial.C c * Polynomial.X : Polynomial R) : PowerSeries R) =
      1 - PowerSeries.C c * PowerSeries.X := by
  simp

private lemma one_sub_X_poly_toRatFunc (K : Type*) [Field K] :
    ((1 - Polynomial.X : Polynomial K) : RatFunc K) = 1 - RatFunc.X := by
  rw [RatFunc.coePolynomial_eq_algebraMap, map_sub, map_one, RatFunc.algebraMap_X]

private lemma one_sub_C_mul_X_poly_toRatFunc (K : Type*) [Field K] (c : K) :
    ((1 - Polynomial.C c * Polynomial.X : Polynomial K) : RatFunc K) =
      1 - RatFunc.C c * RatFunc.X := by
  rw [RatFunc.coePolynomial_eq_algebraMap, map_sub, map_one, map_mul,
    RatFunc.algebraMap_C, RatFunc.algebraMap_X]

private lemma polynomial_mul_powerSeries_to_laurentSeries {K : Type*} [Field K]
    {P Q : Polynomial K} {f : PowerSeries K} (hP : (P : RatFunc K) ≠ 0)
    (hmul : (P : PowerSeries K) * f = (Q : PowerSeries K)) :
    ((f : PowerSeries K) : LaurentSeries K) =
      (((Q : RatFunc K) / (P : RatFunc K) : RatFunc K) : LaurentSeries K) := by
  have hL :
      ((P : RatFunc K) : LaurentSeries K) * ((f : PowerSeries K) : LaurentSeries K) =
        ((Q : RatFunc K) : LaurentSeries K) := by
    rw [← RatFunc.coe_coe P, ← RatFunc.coe_coe Q, ← PowerSeries.coe_mul, hmul]
  have hP_ne : ((P : RatFunc K) : LaurentSeries K) ≠ 0 := by
    change algebraMap (RatFunc K) (LaurentSeries K) (P : RatFunc K) ≠ 0
    exact (map_ne_zero _).mpr hP
  have hdiv :
      ((f : PowerSeries K) : LaurentSeries K) =
        ((Q : RatFunc K) : LaurentSeries K) / ((P : RatFunc K) : LaurentSeries K) :=
    (eq_div_iff hP_ne).mpr (by rw [mul_comm]; exact hL)
  change ((f : PowerSeries K) : LaurentSeries K) =
    algebraMap (RatFunc K) (LaurentSeries K) ((Q : RatFunc K) / (P : RatFunc K))
  rw [map_div₀]
  exact hdiv

private lemma one_sub_X_ratFunc_ne_zero (K : Type*) [Field K] :
    (1 - RatFunc.X : RatFunc K) ≠ 0 := by
  intro h
  have hL : ((1 - PowerSeries.X : PowerSeries K) : LaurentSeries K) = 0 := by
    rw [← one_sub_X_poly_toPowerSeries, RatFunc.coe_coe, one_sub_X_poly_toRatFunc]
    change algebraMap (RatFunc K) (LaurentSeries K) (1 - RatFunc.X) = 0
    rw [h, _root_.map_zero]
  have h0 : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries K) = 0 := by
    have hc := congrArg (fun x : LaurentSeries K ↦ x.coeff 0) hL
    simp at hc
  simp at h0

private lemma one_sub_C_mul_X_ratFunc_ne_zero (K : Type*) [Field K] (c : K) :
    (1 - RatFunc.C c * RatFunc.X : RatFunc K) ≠ 0 := by
  intro h
  have hL : ((1 - PowerSeries.C c * PowerSeries.X : PowerSeries K) : LaurentSeries K) = 0 := by
    rw [← one_sub_C_mul_X_poly_toPowerSeries, RatFunc.coe_coe, one_sub_C_mul_X_poly_toRatFunc]
    change algebraMap (RatFunc K) (LaurentSeries K) (1 - RatFunc.C c * RatFunc.X) = 0
    rw [h, _root_.map_zero]
  have h0 : PowerSeries.constantCoeff
      (1 - PowerSeries.C c * PowerSeries.X : PowerSeries K) = 0 := by
    have hc := congrArg (fun x : LaurentSeries K ↦ x.coeff 0) hL
    simp at hc
  simp at h0

/-- Closed-form formal power series inverse for the Bell series of `ζ` at any prime `p` over a
field `K`: `bellSeries p ζ = (1 - X)⁻¹`. -/
theorem bellSeries_zeta_powerSeries_inv_eq {K : Type*} [Field K] {p : ℕ} (hp : p.Prime) :
    bellSeries p (ζ : ArithmeticFunction K) = (1 - PowerSeries.X)⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr ?_
  rw [mul_comm]
  exact one_sub_X_mul_bellSeries_zeta hp

/-- Closed-form rational Bell series for `ζ` inside `LaurentSeries K`:
`bellSeries p ζ = 1 / (1 - X)`. -/
theorem bellSeries_zeta_rationalFunction_eq {K : Type*} [Field K] {p : ℕ} (hp : p.Prime) :
    ((bellSeries p (ζ : ArithmeticFunction K) : PowerSeries K) : LaurentSeries K) =
      (((1 : RatFunc K) / (1 - RatFunc.X) : RatFunc K) : LaurentSeries K) := by
  have h := polynomial_mul_powerSeries_to_laurentSeries
    (P := 1 - Polynomial.X) (Q := 1) (f := bellSeries p (ζ : ArithmeticFunction K))
    (by rw [one_sub_X_poly_toRatFunc]; exact one_sub_X_ratFunc_ne_zero K)
    (by
      rw [one_sub_X_poly_toPowerSeries, Polynomial.coe_one]
      exact one_sub_X_mul_bellSeries_zeta hp)
  rw [one_sub_X_poly_toRatFunc, RatFunc.coePolynomial_eq_algebraMap, map_one] at h
  exact h

/-- Closed-form rational Bell series for the Möbius function `μ` inside `LaurentSeries K`:
`bellSeries p μ = 1 - X`. -/
theorem bellSeries_moebius_rationalFunction_eq {K : Type*} [Field K] {p : ℕ} (hp : p.Prime) :
    ((bellSeries p (μ : ArithmeticFunction K) : PowerSeries K) : LaurentSeries K) =
      ((1 - RatFunc.X : RatFunc K) : LaurentSeries K) := by
  rw [bellSeries_moebius hp, ← one_sub_X_poly_toPowerSeries, RatFunc.coe_coe,
    one_sub_X_poly_toRatFunc]

/-- Closed-form formal power series inverse for the Bell series of `ArithmeticFunction.pow k` at
any prime `p` over a field `K`: `bellSeries p (pow k) = (1 - C (p ^ k) * X)⁻¹`. -/
theorem bellSeries_pow_powerSeries_inv_eq {K : Type*} [Field K] {p : ℕ} (hp : p.Prime)
    (k : ℕ) :
    bellSeries p (ArithmeticFunction.pow k : ArithmeticFunction K) =
      (1 - PowerSeries.C ((p : K) ^ k) * PowerSeries.X)⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr ?_
  rw [mul_comm]
  exact one_sub_C_pow_mul_X_mul_bellSeries_pow hp k

/-- Closed-form rational Bell series for `ArithmeticFunction.pow k` inside `LaurentSeries K`:
`bellSeries p (pow k) = 1 / (1 - C (p ^ k) * X)`. -/
theorem bellSeries_pow_rationalFunction_eq {K : Type*} [Field K] {p : ℕ} (hp : p.Prime)
    (k : ℕ) :
    ((bellSeries p (ArithmeticFunction.pow k : ArithmeticFunction K) : PowerSeries K) :
        LaurentSeries K) =
      (((1 : RatFunc K) / (1 - RatFunc.C ((p : K) ^ k) * RatFunc.X) : RatFunc K) :
        LaurentSeries K) := by
  have h := polynomial_mul_powerSeries_to_laurentSeries
    (P := 1 - Polynomial.C ((p : K) ^ k) * Polynomial.X) (Q := 1)
    (f := bellSeries p (ArithmeticFunction.pow k : ArithmeticFunction K))
    (by
      rw [one_sub_C_mul_X_poly_toRatFunc]
      exact one_sub_C_mul_X_ratFunc_ne_zero K ((p : K) ^ k))
    (by
      rw [one_sub_C_mul_X_poly_toPowerSeries, Polynomial.coe_one]
      exact one_sub_C_pow_mul_X_mul_bellSeries_pow hp k)
  rw [one_sub_C_mul_X_poly_toRatFunc, RatFunc.coePolynomial_eq_algebraMap, map_one] at h
  exact h

/-- For every `p : ℕ` over any ring `R`, the Bell series of `ArithmeticFunction.id` satisfies
`(1 - C p * X) * bellSeries p id = 1`. -/
theorem one_sub_C_mul_X_mul_bellSeries_id {R : Type*} [Ring R] (p : ℕ) :
    (1 - PowerSeries.C (p : R) * PowerSeries.X) *
      bellSeries p (ArithmeticFunction.id : ArithmeticFunction R) = 1 := by
  have hid : (ArithmeticFunction.id : ArithmeticFunction R).IsCompletelyMultiplicative :=
    isCompletelyMultiplicative_id.natCast
  simpa using hid.one_sub_C_mul_X_mul_bellSeries p

/-- Closed-form formal power series inverse for the Bell series of `ArithmeticFunction.id` over a
field `K`: `bellSeries p id = (1 - C p * X)⁻¹`. -/
theorem bellSeries_id_powerSeries_inv_eq {K : Type*} [Field K] (p : ℕ) :
    bellSeries p (ArithmeticFunction.id : ArithmeticFunction K) =
      (1 - PowerSeries.C (p : K) * PowerSeries.X)⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr ?_
  rw [mul_comm]
  exact one_sub_C_mul_X_mul_bellSeries_id p

/-- Closed-form rational Bell series for `ArithmeticFunction.id` inside `LaurentSeries K`:
`bellSeries p id = 1 / (1 - C p * X)`. -/
theorem bellSeries_id_rationalFunction_eq {K : Type*} [Field K] (p : ℕ) :
    ((bellSeries p (ArithmeticFunction.id : ArithmeticFunction K) : PowerSeries K) :
        LaurentSeries K) =
      (((1 : RatFunc K) / (1 - RatFunc.C (p : K) * RatFunc.X) : RatFunc K) :
        LaurentSeries K) := by
  have h := polynomial_mul_powerSeries_to_laurentSeries
    (P := 1 - Polynomial.C (p : K) * Polynomial.X) (Q := 1)
    (f := bellSeries p (ArithmeticFunction.id : ArithmeticFunction K))
    (by
      rw [one_sub_C_mul_X_poly_toRatFunc]
      exact one_sub_C_mul_X_ratFunc_ne_zero K (p : K))
    (by
      rw [one_sub_C_mul_X_poly_toPowerSeries, Polynomial.coe_one]
      exact one_sub_C_mul_X_mul_bellSeries_id p)
  rw [one_sub_C_mul_X_poly_toRatFunc, RatFunc.coePolynomial_eq_algebraMap, map_one] at h
  exact h

/-- At every prime `p` over a commutative ring `R`, Euler's totient satisfies the rational
Bell-series equation `(1 - C p * X) * bellSeries p totient = 1 - X`. -/
theorem one_sub_C_mul_X_mul_bellSeries_totient {R : Type*} [CommRing R] {p : ℕ}
    (hp : p.Prime) :
    (1 - PowerSeries.C (p : R) * PowerSeries.X) *
      bellSeries p (ArithmeticFunction.totient : ArithmeticFunction R) =
      1 - PowerSeries.X := by
  have htot : (ArithmeticFunction.totient : ArithmeticFunction R) =
      (ArithmeticFunction.id : ArithmeticFunction R) * (μ : ArithmeticFunction R) := by
    rw [← coe_coe, coe_totient_int_eq_id_mul_moebius, intCoe_mul, coe_coe]
  rw [htot, bellSeries_mul hp, bellSeries_moebius hp, ← mul_assoc,
    one_sub_C_mul_X_mul_bellSeries_id p, one_mul]

/-- Closed-form power series expression for the Bell series of Euler's totient at a prime `p`
over a field `K`: `bellSeries p totient = (1 - X) * (1 - C p * X)⁻¹`. -/
theorem bellSeries_totient_powerSeries_eq {K : Type*} [Field K] {p : ℕ} (hp : p.Prime) :
    bellSeries p (ArithmeticFunction.totient : ArithmeticFunction K) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (p : K) * PowerSeries.X)⁻¹ := by
  refine (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).mpr ?_
  rw [mul_comm]
  exact one_sub_C_mul_X_mul_bellSeries_totient hp

/-- Closed-form rational Bell series for Euler's totient `ArithmeticFunction.totient` inside
`LaurentSeries K`: `bellSeries p totient = (1 - X) / (1 - C p * X)`. -/
theorem bellSeries_totient_rationalFunction_eq {K : Type*} [Field K] {p : ℕ} (hp : p.Prime) :
    ((bellSeries p (ArithmeticFunction.totient : ArithmeticFunction K) : PowerSeries K) :
        LaurentSeries K) =
      (((1 - RatFunc.X) / (1 - RatFunc.C (p : K) * RatFunc.X) : RatFunc K) :
        LaurentSeries K) := by
  have h := polynomial_mul_powerSeries_to_laurentSeries
    (P := 1 - Polynomial.C (p : K) * Polynomial.X) (Q := 1 - Polynomial.X)
    (f := bellSeries p (ArithmeticFunction.totient : ArithmeticFunction K))
    (by
      rw [one_sub_C_mul_X_poly_toRatFunc]
      exact one_sub_C_mul_X_ratFunc_ne_zero K (p : K))
    (by
      rw [one_sub_C_mul_X_poly_toPowerSeries, one_sub_X_poly_toPowerSeries]
      exact one_sub_C_mul_X_mul_bellSeries_totient hp)
  rw [one_sub_C_mul_X_poly_toRatFunc, one_sub_X_poly_toRatFunc] at h
  exact h

/-- Closed-form formal power series inverse for the Bell series of `σ k` at any prime `p` over a
field `K`: `bellSeries p (σ k) = ((1 - X) * (1 - C (p ^ k) * X))⁻¹`. -/
theorem bellSeries_sigma_powerSeries_inv_eq {K : Type*} [Field K] {p : ℕ} (hp : p.Prime)
    (k : ℕ) :
    bellSeries p (σ k : ArithmeticFunction K) =
      ((1 - PowerSeries.X) * (1 - PowerSeries.C ((p : K) ^ k) * PowerSeries.X))⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr ?_
  rw [mul_comm]
  exact one_sub_X_mul_one_sub_C_pow_mul_X_mul_bellSeries_sigma hp k

/-- Closed-form rational Bell series for `σ k` inside `LaurentSeries K` via
`RatFunc.coeToLaurentSeries` and `RatFunc.coe_coe`:
`bellSeries p (σ k) = 1 / ((1 - X) * (1 - C (p ^ k) * X))`. -/
theorem bellSeries_sigma_rationalFunction_eq {K : Type*} [Field K] {p : ℕ} (hp : p.Prime)
    (k : ℕ) :
    ((bellSeries p (σ k : ArithmeticFunction K) : PowerSeries K) : LaurentSeries K) =
      (((1 : RatFunc K) / ((1 - RatFunc.X) * (1 - RatFunc.C ((p : K) ^ k) * RatFunc.X)) :
        RatFunc K) : LaurentSeries K) := by
  have hP_ne :
      (((1 - Polynomial.X) * (1 - Polynomial.C ((p : K) ^ k) * Polynomial.X) : Polynomial K) :
        RatFunc K) ≠ 0 := by
    rw [RatFunc.coePolynomial_eq_algebraMap, map_mul, ← RatFunc.coePolynomial_eq_algebraMap,
      ← RatFunc.coePolynomial_eq_algebraMap, one_sub_X_poly_toRatFunc,
      one_sub_C_mul_X_poly_toRatFunc]
    exact mul_ne_zero (one_sub_X_ratFunc_ne_zero K)
      (one_sub_C_mul_X_ratFunc_ne_zero K ((p : K) ^ k))
  have hmul :
      (((1 - Polynomial.X) * (1 - Polynomial.C ((p : K) ^ k) * Polynomial.X) : Polynomial K) :
          PowerSeries K) *
        bellSeries p (σ k : ArithmeticFunction K) = ((1 : Polynomial K) : PowerSeries K) := by
    rw [Polynomial.coe_mul, one_sub_X_poly_toPowerSeries, one_sub_C_mul_X_poly_toPowerSeries,
      Polynomial.coe_one]
    exact one_sub_X_mul_one_sub_C_pow_mul_X_mul_bellSeries_sigma hp k
  have h := polynomial_mul_powerSeries_to_laurentSeries hP_ne hmul
  have h1 : ((1 : Polynomial K) : RatFunc K) = 1 := by
    rw [RatFunc.coePolynomial_eq_algebraMap, map_one]
  have h2 :
      (((1 - Polynomial.X) * (1 - Polynomial.C ((p : K) ^ k) * Polynomial.X) : Polynomial K) :
        RatFunc K) = (1 - RatFunc.X) * (1 - RatFunc.C ((p : K) ^ k) * RatFunc.X) := by
    rw [RatFunc.coePolynomial_eq_algebraMap, map_mul, ← RatFunc.coePolynomial_eq_algebraMap,
      ← RatFunc.coePolynomial_eq_algebraMap, one_sub_X_poly_toRatFunc,
      one_sub_C_mul_X_poly_toRatFunc]
  rw [h1, h2] at h
  exact h

/-- Sharpness witness for the primality hypothesis in `one_sub_C_mul_X_mul_bellSeries_totient`:
at the composite index `4`, `(1 - C 4 * X) * bellSeries 4 totient ≠ 1 - X` in `ℤ⟦X⟧`. -/
theorem one_sub_C_mul_X_mul_bellSeries_totient_composite_witness :
    (1 - PowerSeries.C (4 : ℤ) * PowerSeries.X) *
      bellSeries 4 (ArithmeticFunction.totient : ArithmeticFunction ℤ) ≠
        1 - PowerSeries.X := by
  intro h
  have hc := congrArg (PowerSeries.coeff 1) h
  rw [sub_mul, one_mul, mul_assoc, PowerSeries.X_mul, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_bellSeries, coeff_bellSeries, _root_.pow_one, natCoe_apply, natCoe_apply,
    totient_apply, totient_apply, Nat.totient_one, show Nat.totient 4 = 2 by decide] at hc
  simp at hc

end RationalBellSeries

/-! ### Dirichlet convolution and Bell-series bridge -/

section DirichletBridge

/-- Over any commutative ring `R`, `(μ : ArithmeticFunction R) * (σ k : ArithmeticFunction R) =
(ArithmeticFunction.pow k : ArithmeticFunction R)`. -/
theorem coe_moebius_mul_coe_sigma {R : Type*} [CommRing R] (k : ℕ) :
    (μ : ArithmeticFunction R) * (σ k : ArithmeticFunction R) =
      (ArithmeticFunction.pow k : ArithmeticFunction R) := by
  have hσ : (σ k : ArithmeticFunction R) =
      (ζ : ArithmeticFunction R) * (ArithmeticFunction.pow k : ArithmeticFunction R) := by
    rw [← natCoe_mul, zeta_mul_pow_eq_sigma]
  rw [hσ, ← mul_assoc, coe_moebius_mul_coe_zeta, one_mul]

/-- Over any semiring `R`, Gauss's divisor-sum identity lifts to
`(ArithmeticFunction.totient : ArithmeticFunction R) * (ζ : ArithmeticFunction R) =
(ArithmeticFunction.id : ArithmeticFunction R)`. -/
theorem coe_totient_mul_coe_zeta {R : Type*} [Semiring R] :
    (ArithmeticFunction.totient : ArithmeticFunction R) * (ζ : ArithmeticFunction R) =
      (ArithmeticFunction.id : ArithmeticFunction R) := by
  rw [← natCoe_mul, totient_mul_zeta]

/-- Over `ℕ`, the Dirichlet convolution of Euler's totient with `σ 0` equals `σ 1`. -/
theorem totient_mul_sigma_zero : ArithmeticFunction.totient * σ 0 = σ 1 := by
  have h0 : σ 0 = ζ * ζ := by
    rw [← zeta_mul_pow_eq_sigma (k := 0), pow_zero_eq_zeta]
  have h1 : σ 1 = ArithmeticFunction.id * ζ := by
    rw [← zeta_mul_pow_eq_sigma (k := 1), pow_one_eq_id, mul_comm]
  rw [h0, ← mul_assoc, totient_mul_zeta, h1]

/-- Over any semiring `R`, the convolution of Euler's totient with the divisor-count
function `σ 0` equals the divisor-sum function `σ 1`:
`(ArithmeticFunction.totient : ArithmeticFunction R) * (σ 0 : ArithmeticFunction R) =
(σ 1 : ArithmeticFunction R)`. -/
theorem coe_totient_mul_coe_sigma_zero {R : Type*} [Semiring R] :
    (ArithmeticFunction.totient : ArithmeticFunction R) * (σ 0 : ArithmeticFunction R) =
      (σ 1 : ArithmeticFunction R) := by
  rw [← natCoe_mul, totient_mul_sigma_zero]

/-- Evaluation witness at `n = 2`: `(totient * σ 0) 2 = 3` (whereas `id 2 = 2`). -/
theorem totient_mul_sigma_zero_two :
    ((ArithmeticFunction.totient : ArithmeticFunction ℕ) * σ 0) 2 = 3 := by
  rw [totient_mul_sigma_zero]
  decide

/-- Separation witness over any nontrivial ring `R`: `(totient * σ 0 : ArithmeticFunction R) ≠
(ArithmeticFunction.id : ArithmeticFunction R)` because at `n = 2` the left-hand side evaluates to
`3` while the right-hand side evaluates to `2`. -/
theorem coe_totient_mul_coe_sigma_zero_ne_id (R : Type*) [Ring R] [Nontrivial R] :
    (ArithmeticFunction.totient : ArithmeticFunction R) * (σ 0 : ArithmeticFunction R) ≠
      (ArithmeticFunction.id : ArithmeticFunction R) := by
  intro heq
  have h2 := DFunLike.congr_fun heq 2
  rw [← natCoe_mul, natCoe_apply, natCoe_apply, totient_mul_sigma_zero_two, id_apply] at h2
  have h1 : (1 : R) = 0 := by
    have h3 : ((3 : ℕ) : R) = ((2 : ℕ) : R) + 1 := by norm_num
    have h2' : ((2 : ℕ) : R) + 1 = ((2 : ℕ) : R) + 0 := by
      rw [← h3, add_zero]
      exact h2
    exact add_left_cancel h2'
  exact one_ne_zero h1

/-- At every prime `p` over a commutative ring `R`, the Bell series of `μ * σ k` splits as
`bellSeries p μ * bellSeries p (σ k)` and equals `bellSeries p (pow k)`. -/
theorem bellSeries_moebius_mul_sigma {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (k : ℕ) :
    bellSeries p ((μ : ArithmeticFunction R) * (σ k : ArithmeticFunction R)) =
        bellSeries p (μ : ArithmeticFunction R) * bellSeries p (σ k : ArithmeticFunction R) ∧
      bellSeries p ((μ : ArithmeticFunction R) * (σ k : ArithmeticFunction R)) =
        bellSeries p (ArithmeticFunction.pow k : ArithmeticFunction R) :=
  ⟨bellSeries_mul hp _ _, by rw [coe_moebius_mul_coe_sigma]⟩

/-- At every prime `p` over a semiring `R`, the Bell series of `totient * ζ` splits as
`bellSeries p totient * bellSeries p ζ` and equals `bellSeries p id`. -/
theorem bellSeries_totient_mul_zeta {R : Type*} [Semiring R] {p : ℕ} (hp : p.Prime) :
    bellSeries p ((ArithmeticFunction.totient : ArithmeticFunction R) *
          (ζ : ArithmeticFunction R)) =
        bellSeries p (ArithmeticFunction.totient : ArithmeticFunction R) *
          bellSeries p (ζ : ArithmeticFunction R) ∧
      bellSeries p ((ArithmeticFunction.totient : ArithmeticFunction R) *
          (ζ : ArithmeticFunction R)) =
        bellSeries p (ArithmeticFunction.id : ArithmeticFunction R) :=
  ⟨bellSeries_mul hp _ _, by rw [coe_totient_mul_coe_zeta]⟩

/-- At every prime `p` over a semiring `R`, the Bell series of `totient * σ 0` splits
as `bellSeries p totient * bellSeries p (σ 0)` and equals `bellSeries p (σ 1)`. -/
theorem bellSeries_totient_mul_sigma_zero {R : Type*} [Semiring R] {p : ℕ} (hp : p.Prime) :
    bellSeries p ((ArithmeticFunction.totient : ArithmeticFunction R) *
          (σ 0 : ArithmeticFunction R)) =
        bellSeries p (ArithmeticFunction.totient : ArithmeticFunction R) *
          bellSeries p (σ 0 : ArithmeticFunction R) ∧
      bellSeries p ((ArithmeticFunction.totient : ArithmeticFunction R) *
          (σ 0 : ArithmeticFunction R)) =
        bellSeries p (σ 1 : ArithmeticFunction R) :=
  ⟨bellSeries_mul hp _ _, by rw [coe_totient_mul_coe_sigma_zero]⟩

/-- At every prime `p` over a commutative ring `R`, the Bell series of the Dirichlet inverse of
`σ k` is the quadratic polynomial `(1 - X) * (1 - C (p ^ k) * X)`. -/
theorem bellSeries_sigma_inverse {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (k : ℕ) :
    bellSeries p (Ring.inverse (σ k : ArithmeticFunction R)) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C ((p : R) ^ k) * PowerSeries.X) := by
  have hunit : IsUnit ((σ k : ArithmeticFunction R) 1) := by simp
  have h1 : Ring.inverse (bellSeries p (σ k : ArithmeticFunction R)) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C ((p : R) ^ k) * PowerSeries.X) := by
    have hmul := one_sub_X_mul_one_sub_C_pow_mul_X_mul_bellSeries_sigma (R := R) hp k
    have hunitB : IsUnit (bellSeries p (σ k : ArithmeticFunction R)) :=
      isUnit_iff_exists_inv'.mpr ⟨_, hmul⟩
    exact (one_mul _).symm.trans ((Ring.eq_mul_inverse_iff_mul_eq _ 1 _ hunitB).mpr hmul).symm
  rw [bellSeries_inverse hp hunit, h1]

/-- Unified Dirichlet convolution and Bell-series bridge: connects `bellSeries_mul`,
`bellSeriesAlgHom`, `bellSeries_inverse`, the classical Dirichlet identities `μ * σ k = pow k`,
`totient * ζ = id`, and `totient * σ 0 = σ 1`, and their Bell-series identities at any prime
`p`. -/
theorem bellSeries_dirichletMul_eq_mul_bridge {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (k : ℕ) (f g : ArithmeticFunction R) (hf : IsUnit (f 1)) :
    bellSeriesAlgHom R hp (f * g) = bellSeries p f * bellSeries p g ∧
      bellSeries p (Ring.inverse f) = Ring.inverse (bellSeries p f) ∧
      ((μ : ArithmeticFunction R) * (σ k : ArithmeticFunction R) =
        (ArithmeticFunction.pow k : ArithmeticFunction R) ∧
        bellSeries p ((μ : ArithmeticFunction R) * (σ k : ArithmeticFunction R)) =
          bellSeries p (μ : ArithmeticFunction R) * bellSeries p (σ k : ArithmeticFunction R) ∧
        bellSeries p ((μ : ArithmeticFunction R) * (σ k : ArithmeticFunction R)) =
          bellSeries p (ArithmeticFunction.pow k : ArithmeticFunction R)) ∧
      ((ArithmeticFunction.totient : ArithmeticFunction R) * (ζ : ArithmeticFunction R) =
        (ArithmeticFunction.id : ArithmeticFunction R) ∧
        bellSeries p ((ArithmeticFunction.totient : ArithmeticFunction R) *
          (ζ : ArithmeticFunction R)) =
          bellSeries p (ArithmeticFunction.totient : ArithmeticFunction R) *
            bellSeries p (ζ : ArithmeticFunction R) ∧
        bellSeries p ((ArithmeticFunction.totient : ArithmeticFunction R) *
          (ζ : ArithmeticFunction R)) =
          bellSeries p (ArithmeticFunction.id : ArithmeticFunction R)) ∧
      ((ArithmeticFunction.totient : ArithmeticFunction R) * (σ 0 : ArithmeticFunction R) =
        (σ 1 : ArithmeticFunction R) ∧
        bellSeries p ((ArithmeticFunction.totient : ArithmeticFunction R) *
          (σ 0 : ArithmeticFunction R)) =
          bellSeries p (ArithmeticFunction.totient : ArithmeticFunction R) *
            bellSeries p (σ 0 : ArithmeticFunction R) ∧
        bellSeries p ((ArithmeticFunction.totient : ArithmeticFunction R) *
          (σ 0 : ArithmeticFunction R)) = bellSeries p (σ 1 : ArithmeticFunction R)) := by
  refine ⟨?_, bellSeries_inverse hp hf, ?_, ?_, ?_⟩
  · rw [bellSeriesAlgHom_apply, bellSeries_mul hp]
  · exact ⟨coe_moebius_mul_coe_sigma k, bellSeries_moebius_mul_sigma hp k⟩
  · exact ⟨coe_totient_mul_coe_zeta, bellSeries_totient_mul_zeta hp⟩
  · exact ⟨coe_totient_mul_coe_sigma_zero, bellSeries_totient_mul_sigma_zero hp⟩

end DirichletBridge

/-! ### Prime-power recurrences, Hecke relations, and Ramanujan–Silverman congruences -/

section SigmaRecurrenceCongruence

private lemma sigma_prime_apply {k p : ℕ} (hp : p.Prime) : σ k p = p ^ k + 1 := by
  simpa using sigma_prime_pow_succ (j := k) hp 0

/-- Second-order prime-power recurrence for `σ k` in `ℕ`:
`σ k (p ^ (r + 2)) + p ^ k * σ k (p ^ r) = σ k p * σ k (p ^ (r + 1))`. -/
theorem sigma_prime_pow_two_step {k p : ℕ} (hp : p.Prime) (r : ℕ) :
    σ k (p ^ (r + 2)) + p ^ k * σ k (p ^ r) = σ k p * σ k (p ^ (r + 1)) := by
  rw [sigma_prime_pow_succ (j := k) hp (r + 1), sigma_prime_pow_succ (j := k) hp r,
    sigma_prime_apply hp]
  ring

/-- Over any commutative ring `R`, the second-order prime-power recurrence for `σ k` at any prime
`p` and exponent `r`. -/
theorem coe_sigma_prime_pow_rec {R : Type*} [CommRing R] (k : ℕ) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (σ k : ArithmeticFunction R) (p ^ (r + 2)) =
      (σ k : ArithmeticFunction R) p * (σ k : ArithmeticFunction R) (p ^ (r + 1)) -
        (p : R) ^ k * (σ k : ArithmeticFunction R) (p ^ r) := by
  have hnat := congrArg (Nat.cast (R := R)) (sigma_prime_pow_two_step (k := k) hp r)
  push_cast at hnat
  rw [natCoe_apply, natCoe_apply, natCoe_apply, natCoe_apply]
  exact eq_sub_of_add_eq hnat

/-- Over any commutative ring `R`, the divisor power sum `σ k` satisfies the second-order
prime-power recurrence `HasPrimePowerRec (σ k) (fun p ↦ (p : R) ^ k)`. -/
theorem hasPrimePowerRec_sigma {R : Type*} [CommRing R] (k : ℕ) :
    HasPrimePowerRec (σ k : ArithmeticFunction R) (fun p ↦ (p : R) ^ k) := by
  rw [hasPrimePowerRec_iff_bellSeries (f := (σ k : ArithmeticFunction R)) (by simp)]
  intro p hp
  exact (prime_pow_rec_iff_bellSeries (f := (σ k : ArithmeticFunction R)) (by simp) p
    ((p : R) ^ k)).mp (coe_sigma_prime_pow_rec k hp)

/-- Hecke-type prime-multiplication recurrence for `σ k` away from a level `L`, derived via
`TauCeti.prime_mul_eq_of_prime_pow_recurrence_of_coprime_mul_eq`. -/
theorem sigma_prime_mul_eq_of_coprime {R : Type*} [CommRing R] {L p : ℕ} (hp : p.Prime)
    (hpL : Nat.Coprime p L) (k : ℕ) {m : ℕ} (hm0 : m ≠ 0) (hmL : Nat.Coprime m L) :
    (σ k : ArithmeticFunction R) (p * m) =
      (σ k : ArithmeticFunction R) p * (σ k : ArithmeticFunction R) m -
        if p ∣ m then (p : R) ^ k * (σ k : ArithmeticFunction R) (m / p) else 0 :=
  TauCeti.prime_mul_eq_of_prime_pow_recurrence_of_coprime_mul_eq (R := R) hp hpL
    (fun _ _ huv _ _ ↦ (isMultiplicative_sigma.natCast (R := R)).map_mul_of_coprime huv)
    (coe_sigma_prime_pow_rec k hp) m hm0 hmL

/-- Unconditional prime-multiplication recurrence for `σ k` over `ℤ` (at level `L = 1`). -/
theorem sigma_prime_mul_eq_int {p : ℕ} (hp : p.Prime) (k : ℕ) {m : ℕ} (hm0 : m ≠ 0) :
    (σ k (p * m) : ℤ) =
      (σ k p : ℤ) * (σ k m : ℤ) -
        if p ∣ m then (p : ℤ) ^ k * (σ k (m / p) : ℤ) else 0 := by
  simpa using sigma_prime_mul_eq_of_coprime (R := ℤ) (L := 1) hp (Nat.coprime_one_right p) k
    hm0 (Nat.coprime_one_right m)

/-- Equivalence in `ZMod 12` of the Ramanujan–Silverman congruence: for `2 ≤ k` and every `n`,
`((5 * σ k n + 7 * σ (k + 2) n : ℕ) : ZMod 12) = 0`. -/
theorem zmod_twelve_five_sigma_add_seven_sigma_add_two {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ((5 * σ k n + 7 * σ (k + 2) n : ℕ) : ZMod 12) = 0 :=
  (ZMod.natCast_eq_zero_iff _ 12).mpr
    (TauCeti.twelve_dvd_five_mul_sigma_add_seven_mul_sigma_add_two hk n)

/-- Specialization of the Ramanujan–Silverman congruence to weights `3` and `5`:
`12 ∣ 5 * σ 3 n + 7 * σ 5 n` and `((5 * σ 3 n + 7 * σ 5 n : ℕ) : ZMod 12) = 0`. -/
theorem ramanujan_sigma_3_5_congruence (n : ℕ) :
    12 ∣ 5 * σ 3 n + 7 * σ 5 n ∧ ((5 * σ 3 n + 7 * σ 5 n : ℕ) : ZMod 12) = 0 :=
  ⟨TauCeti.twelve_dvd_five_mul_sigma_add_seven_mul_sigma_add_two (by decide : 2 ≤ 3) n,
    zmod_twelve_five_sigma_add_seven_sigma_add_two (by decide : 2 ≤ 3) n⟩

/-- Sharpness witnesses for the lower bound `2 ≤ k` in
`TauCeti.twelve_dvd_five_mul_sigma_add_seven_mul_sigma_add_two`: at `k = 0` and `k = 1` with
`n = 2`, divisibility by `12` fails (`45` and `78` respectively). -/
theorem ramanujan_sigma_congruence_sharpness_witness :
    ¬ 12 ∣ 5 * σ 0 2 + 7 * σ 2 2 ∧ ¬ 12 ∣ 5 * σ 1 2 + 7 * σ 3 2 := by
  exact ⟨by decide, by decide⟩

/-- Unification of the second-order prime-power recurrence for `σ k`, its Bell-series quadratic
denominator characterization, the coprime Hecke multiplication recurrence, and the
Ramanujan–Silverman modular congruence modulo `12`. -/
theorem sigma_primeRecurrence_ramanujan_congruence {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    HasPrimePowerRec (σ k : ArithmeticFunction ℤ) (fun p ↦ (p : ℤ) ^ k) ∧
      (∀ p : ℕ, p.Prime →
        (1 - PowerSeries.C (σ k p : ℤ) * PowerSeries.X +
            PowerSeries.C ((p : ℤ) ^ k) * PowerSeries.X ^ 2) *
          bellSeries p (σ k : ArithmeticFunction ℤ) = 1) ∧
      (∀ (L p m : ℕ), p.Prime → Nat.Coprime p L → m ≠ 0 → Nat.Coprime m L →
        (σ k (p * m) : ℤ) =
          (σ k p : ℤ) * (σ k m : ℤ) -
            if p ∣ m then (p : ℤ) ^ k * (σ k (m / p) : ℤ) else 0) ∧
      (12 ∣ 5 * σ k n + 7 * σ (k + 2) n ∧
        ((5 * σ k n + 7 * σ (k + 2) n : ℕ) : ZMod 12) = 0) ∧
      (12 ∣ 5 * σ 3 n + 7 * σ 5 n ∧
        ((5 * σ 3 n + 7 * σ 5 n : ℕ) : ZMod 12) = 0) := by
  have hrec : HasPrimePowerRec (σ k : ArithmeticFunction ℤ) (fun p ↦ (p : ℤ) ^ k) :=
    hasPrimePowerRec_sigma k
  refine ⟨hrec, ?_, ?_, ?_, ramanujan_sigma_3_5_congruence n⟩
  · have hbell := (hasPrimePowerRec_iff_bellSeries (f := (σ k : ArithmeticFunction ℤ))
      (by simp) (fun p ↦ (p : ℤ) ^ k)).mp hrec
    simpa [natCoe_apply] using hbell
  · intro L p m hp hpL hm0 hmL
    simpa [natCoe_apply] using sigma_prime_mul_eq_of_coprime (R := ℤ) hp hpL k hm0 hmL
  · exact ⟨TauCeti.twelve_dvd_five_mul_sigma_add_seven_mul_sigma_add_two hk n,
      zmod_twelve_five_sigma_add_seven_sigma_add_two hk n⟩

end SigmaRecurrenceCongruence

/-! ### Arithmetic-derivative weight and logarithmic-derivative bridge -/

section ArithDerivLogBridge

/-- The logarithmic arithmetic-derivative weight $\delta_D(n) = \sum_{p \mid n} v_p(n) / p$
valued in a field `K` of characteristic zero. -/
@[expose] noncomputable def arithDerivWeight (K : Type*) [Field K] [CharZero K] :
    ArithmeticFunction K where
  toFun n := ∑ p ∈ n.primeFactors, (n.factorization p : K) / (p : K)
  map_zero' := by simp

/-- Definitional unfolding of `arithDerivWeight`. -/
theorem arithDerivWeight_def (K : Type*) [Field K] [CharZero K] :
    arithDerivWeight K =
      ⟨fun n ↦ ∑ p ∈ n.primeFactors, (n.factorization p : K) / (p : K), by simp⟩ := by
  rfl

/-- Pointwise evaluation of `arithDerivWeight K`. -/
@[grind =]
theorem arithDerivWeight_apply (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    arithDerivWeight K n = ∑ p ∈ n.primeFactors, (n.factorization p : K) / (p : K) := by
  rfl

/-- `arithDerivWeight K` vanishes at `0`. -/
@[grind =]
theorem arithDerivWeight_zero (K : Type*) [Field K] [CharZero K] :
    arithDerivWeight K 0 = 0 := by
  simp

/-- `arithDerivWeight K` vanishes at `1`. -/
@[simp, grind =]
theorem arithDerivWeight_one (K : Type*) [Field K] [CharZero K] :
    arithDerivWeight K 1 = 0 := by
  simp [arithDerivWeight_apply]

/-- At any prime `p`, `arithDerivWeight K p = (p : K)⁻¹`. -/
@[simp, grind =]
theorem arithDerivWeight_prime (K : Type*) [Field K] [CharZero K] {p : ℕ} (hp : p.Prime) :
    arithDerivWeight K p = (p : K)⁻¹ := by
  rw [arithDerivWeight_apply, hp.primeFactors, Finset.sum_singleton, hp.factorization_self]
  simp [one_div]

/-- At any prime power `p ^ k`, `arithDerivWeight K (p ^ k) = (k : K) / (p : K)`. -/
@[simp, grind =]
theorem arithDerivWeight_prime_pow (K : Type*) [Field K] [CharZero K] {p : ℕ} (hp : p.Prime)
    (k : ℕ) :
    arithDerivWeight K (p ^ k) = (k : K) / (p : K) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [arithDerivWeight_apply, Nat.primeFactors_pow p hk, hp.primeFactors, Finset.sum_singleton,
      hp.factorization_pow, Finsupp.single_eq_same]

/-- Factorization expansion of `arithDerivWeight K n`. -/
theorem arithDerivWeight_eq_sum_factorization (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    arithDerivWeight K n = n.factorization.sum fun p e ↦ (e : K) / (p : K) := by
  rw [arithDerivWeight_apply, Finsupp.sum, Nat.support_factorization]

/-- Multiplicative-to-additive property of `arithDerivWeight K` on nonzero arguments:
`arithDerivWeight K (m * n) = arithDerivWeight K m + arithDerivWeight K n`. -/
theorem arithDerivWeight_mul (K : Type*) [Field K] [CharZero K] {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) :
    arithDerivWeight K (m * n) = arithDerivWeight K m + arithDerivWeight K n := by
  rw [arithDerivWeight_eq_sum_factorization, arithDerivWeight_eq_sum_factorization,
    arithDerivWeight_eq_sum_factorization, Nat.factorization_mul hm hn]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_div])

/-- `arithDerivWeight K` is a completely additive arithmetic function. -/
theorem isCompletelyAdditive_arithDerivWeight (K : Type*) [Field K] [CharZero K] :
    (arithDerivWeight K).IsCompletelyAdditive :=
  isCompletelyAdditive_iff.mpr ⟨arithDerivWeight_one K, fun hm hn ↦ arithDerivWeight_mul K hm hn⟩

/-- Scaling `arithDerivWeight K n` by `(n : K)` recovers the arithmetic derivative
`(n.arithmeticDerivative : K)`. -/
theorem arithDerivWeight_mul_cast (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (n : K) * arithDerivWeight K n = (n.arithmeticDerivative : K) := by
  rw [arithDerivWeight_apply, Nat.cast_arithmeticDerivative_eq_mul_sum_of_charZero]

/-- For every nonzero `n : ℕ`, `arithDerivWeight K n = (n.arithmeticDerivative : K) / (n : K)`. -/
theorem arithDerivWeight_eq_div (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : n ≠ 0) :
    arithDerivWeight K n = (n.arithmeticDerivative : K) / (n : K) := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  exact (eq_div_iff hnK).mpr (by rw [mul_comm]; exact arithDerivWeight_mul_cast K n)

/-- Pointwise evaluation of `(arithDerivWeight K).pmul id` at `n : ℕ` equals
`(n.arithmeticDerivative : K)`. -/
theorem arithDerivWeight_pmul_id_apply (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ((arithDerivWeight K).pmul (ArithmeticFunction.id : ArithmeticFunction K)) n =
      (n.arithmeticDerivative : K) := by
  rw [pmul_apply, natCoe_apply, id_apply, mul_comm, arithDerivWeight_mul_cast]

/-- Pointwise multiplication of `arithDerivWeight K` by `ArithmeticFunction.id` is the arithmetic
derivative cast to `K`: `(arithDerivWeight K).pmul id = ⟨fun n ↦ (n.arithmeticDerivative : K), _⟩`.
-/
theorem arithDerivWeight_pmul_id (K : Type*) [Field K] [CharZero K] :
    (arithDerivWeight K).pmul (ArithmeticFunction.id : ArithmeticFunction K) =
      ⟨fun n ↦ (n.arithmeticDerivative : K), by simp⟩ := by
  ext n
  exact arithDerivWeight_pmul_id_apply K n

/-- For any `f : ArithmeticFunction K` and `n ≠ 0`,
`((arithDerivWeight K).pmul f) n = ((n.arithmeticDerivative : K) / (n : K)) * f n`. -/
theorem arithDerivWeight_pmul_apply (K : Type*) [Field K] [CharZero K]
    (f : ArithmeticFunction K) {n : ℕ} (hn : n ≠ 0) :
    ((arithDerivWeight K).pmul f) n = ((n.arithmeticDerivative : K) / (n : K)) * f n := by
  rw [pmul_apply, arithDerivWeight_eq_div K hn]

/-- The formal logarithmic derivative of `ζ` with respect to `arithDerivWeight K` equals
`additiveVonMangoldt (arithDerivWeight K)` (taking value `(p : K)⁻¹` at prime powers `p ^ r`,
`r ≥ 1`). -/
theorem arithDerivWeight_logDeriv_zeta (K : Type*) [Field K] [CharZero K] :
    ArithmeticFunction.logDeriv (arithDerivWeight K) (ζ : ArithmeticFunction K) =
      additiveVonMangoldt (arithDerivWeight K) := by
  have hinv : Ring.inverse (ζ : ArithmeticFunction K) = (μ : ArithmeticFunction K) := by
    rw [← coe_zetaUnit (R := K), Ring.inverse_unit, inv_zetaUnit]
  have hpmul : (arithDerivWeight K).pmul (ζ : ArithmeticFunction K) = arithDerivWeight K := by
    simp
  rw [logDeriv_def, hpmul, hinv,
    (isCompletelyAdditive_arithDerivWeight K).mul_moebius_eq_additiveVonMangoldt]

/-- Bridge unifying `Nat.arithmeticDerivative`, `arithDerivWeight`, `ArithmeticFunction.pmul`,
and `ArithmeticFunction.logDeriv` on multiplicative weights `f` and `g`, together with the
divisor-sum specialization `σ k`. -/
theorem arithDeriv_logFormula_multiplicative_weight {K : Type*} [Field K] [CharZero K]
    {f g : ArithmeticFunction K} (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) :
    ((∀ n : ℕ, n ≠ 0 →
        ((arithDerivWeight K).pmul f) n = ((n.arithmeticDerivative : K) / (n : K)) * f n) ∧
      ((arithDerivWeight K).pmul f) 0 = 0) ∧
      (arithDerivWeight K).pmul (f * g) =
        (arithDerivWeight K).pmul f * g + f * (arithDerivWeight K).pmul g ∧
      ArithmeticFunction.logDeriv (arithDerivWeight K) (f * g) =
        ArithmeticFunction.logDeriv (arithDerivWeight K) f +
          ArithmeticFunction.logDeriv (arithDerivWeight K) g ∧
      (∀ (k n : ℕ), n ≠ 0 →
        ((arithDerivWeight K).pmul (σ k : ArithmeticFunction K)) n =
          ((n.arithmeticDerivative : K) / (n : K)) * (σ k n : K)) := by
  have hD := isCompletelyAdditive_arithDerivWeight K
  have hf1 : IsUnit (f 1) := by rw [hf.map_one]; exact isUnit_one
  have hg1 : IsUnit (g 1) := by rw [hg.map_one]; exact isUnit_one
  refine ⟨⟨fun n hn ↦ arithDerivWeight_pmul_apply K f hn, by simp⟩, hD.pmul_mul f g,
    hD.logDeriv_mul hf1 hg1, fun k n hn ↦ ?_⟩
  simpa [natCoe_apply] using
    arithDerivWeight_pmul_apply K (σ k : ArithmeticFunction K) hn

/-- Concrete evaluation witness: `arithDerivWeight ℚ 12 = 4 / 3` (matching `D(12) / 12 = 16 / 12`)
and `((arithDerivWeight ℚ).pmul (σ 1 : ArithmeticFunction ℚ)) 6 = 10`. -/
theorem arithDerivWeight_concrete_witness :
    arithDerivWeight ℚ 12 = 4 / 3 ∧
      ((arithDerivWeight ℚ).pmul (σ 1 : ArithmeticFunction ℚ)) 6 = 10 := by
  constructor
  · rw [arithDerivWeight_eq_div ℚ (by decide), Nat.arithmeticDerivative_twelve]
    norm_num
  · rw [arithDerivWeight_pmul_apply ℚ (σ 1 : ArithmeticFunction ℚ) (by decide),
      Nat.arithmeticDerivative_six, natCoe_apply, show σ 1 6 = 12 by decide]
    norm_num

end ArithDerivLogBridge

/-! ### Classification of fixed points of the arithmetic derivative -/

section FixedPoints

private lemma prime_dvd_factorization_of_arithmeticDerivative_eq {n p : ℕ} (hn : n ≠ 0)
    (hfix : n.arithmeticDerivative = n) (hp : p ∈ n.primeFactors) :
    p ∣ n.factorization p ∧ p ≤ n.factorization p := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  set a := n.factorization p
  have ha_pos : 0 < a :=
    hp_prime.dvd_iff_one_le_factorization hn |>.mp hp_dvd
  set m := n / p ^ a
  have hpa_mul : p ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp_prime hn
  have hpa_dvd : p ^ a ∣ n := ⟨m, hpa_mul.symm⟩
  have hS_dvd : p ^ a ∣ ∑ q ∈ n.primeFactors.erase p, n.factorization q * (n / q) := by
    refine Finset.dvd_sum fun q hq ↦ ?_
    have hqp : q ≠ p := Finset.ne_of_mem_erase hq
    have hq_mem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
    have hcop : Nat.Coprime (p ^ a) q :=
      ((Nat.coprime_primes hp_prime hq_prime).mpr hqp.symm).pow_left a
    have hmul_eq : p ^ a ∣ q * (n / q) := by
      rw [Nat.mul_div_cancel' hq_dvd]
      exact hpa_dvd
    exact dvd_mul_of_dvd_right (hcop.dvd_of_dvd_mul_left hmul_eq) _
  have hsum_split :
      a * (n / p) + ∑ q ∈ n.primeFactors.erase p, n.factorization q * (n / q) = n := by
    calc
      a * (n / p) + ∑ q ∈ n.primeFactors.erase p, n.factorization q * (n / q)
        = ∑ q ∈ n.primeFactors, n.factorization q * (n / q) :=
          Finset.add_sum_erase n.primeFactors (fun q ↦ n.factorization q * (n / q)) hp
      _ = n.arithmeticDerivative := (Nat.arithmeticDerivative_def n).symm
      _ = n := hfix
  have hterm_dvd : p ^ a ∣ a * (n / p) :=
    (Nat.dvd_add_left hS_dvd).mp (hsum_split.symm ▸ hpa_dvd)
  have ha_split : p ^ a = p ^ (a - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel ha_pos]
  have hn_div_p : n / p = p ^ (a - 1) * m := by
    have hn_eq : n = p * (p ^ (a - 1) * m) := by
      rw [← hpa_mul, ha_split]
      ring
    rw [hn_eq, Nat.mul_div_cancel_left _ hp_prime.pos]
  have hdvd_am : p ^ (a - 1) * p ∣ p ^ (a - 1) * (a * m) := by
    rw [← ha_split]
    calc
      p ^ a ∣ a * (n / p) := hterm_dvd
      _ = p ^ (a - 1) * (a * m) := by rw [hn_div_p]; ring
  have hp_dvd_am : p ∣ a * m :=
    (Nat.mul_dvd_mul_iff_left (pow_pos hp_prime.pos (a - 1))).mp hdvd_am
  have hp_dvd_a : p ∣ a := (hp_prime.dvd_mul.mp hp_dvd_am).resolve_right hpm
  exact ⟨hp_dvd_a, Nat.le_of_dvd ha_pos hp_dvd_a⟩

/-- Complete classification of nonzero fixed points of `Nat.arithmeticDerivative`: for `n ≠ 0`,
`n.arithmeticDerivative = n` if and only if `n = p ^ p` for some prime `p`. -/
theorem arithDeriv_fixedPoint_eq_p_pow_p {n : ℕ} (hn : n ≠ 0) :
    n.arithmeticDerivative = n ↔ ∃ p : ℕ, p.Prime ∧ n = p ^ p := by
  refine ⟨fun hfix ↦ ?_, ?_⟩
  · have hn_gt_one : 1 < n := by
      by_contra hle
      push Not at hle
      have hn1 : n = 1 := by omega
      subst hn1
      simp at hfix
    have hterm_ge : ∀ p ∈ n.primeFactors, n ≤ n.factorization p * (n / p) := fun p hp ↦ by
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hle := (prime_dvd_factorization_of_arithmeticDerivative_eq hn hfix hp).2
      calc
        n = p * (n / p) := (Nat.mul_div_cancel' hp_dvd).symm
        _ ≤ n.factorization p * (n / p) := Nat.mul_le_mul_right _ hle
    have hcard_mul_le : n.primeFactors.card * n ≤ n := by
      calc
        n.primeFactors.card * n = ∑ _ ∈ n.primeFactors, n := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ p ∈ n.primeFactors, n.factorization p * (n / p) := Finset.sum_le_sum hterm_ge
        _ = n := by rw [← Nat.arithmeticDerivative_def, hfix]
    have hcard_pos : 0 < n.primeFactors.card :=
      Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn_gt_one)
    have hcard_le_one : n.primeFactors.card ≤ 1 := by
      nlinarith [Nat.pos_of_ne_zero hn]
    have hcard_eq_one : n.primeFactors.card = 1 := le_antisymm hcard_le_one hcard_pos
    obtain ⟨p, hp_set⟩ := Finset.card_eq_one.mp hcard_eq_one
    have hp_mem : p ∈ n.primeFactors := by rw [hp_set]; exact Finset.mem_singleton_self p
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hsum_eq : n.factorization p * (n / p) = n := by
      have := hfix
      rw [Nat.arithmeticDerivative_def, hp_set, Finset.sum_singleton] at this
      exact this
    have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp_dvd)
      hp_prime.pos
    have hmul_eq : n.factorization p * (n / p) = p * (n / p) := by
      rw [hsum_eq, Nat.mul_div_cancel' hp_dvd]
    have hfac_eq : n.factorization p = p := Nat.mul_right_cancel hdiv_pos hmul_eq
    refine ⟨p, hp_prime, ?_⟩
    calc
      n = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
          Nat.prod_primeFactors_pow_factorization hn
      _ = p ^ n.factorization p := by rw [hp_set, Finset.prod_singleton]
      _ = p ^ p := by rw [hfac_eq]
  · rintro ⟨p, hp, rfl⟩
    exact hp.arithmeticDerivative_pow_self

/-- Complete classification of all fixed points of `Nat.arithmeticDerivative`:
`n.arithmeticDerivative = n` if and only if `n = 0` or `n = p ^ p` for some prime `p`. -/
theorem arithDeriv_fixedPoint_iff (n : ℕ) :
    n.arithmeticDerivative = n ↔ n = 0 ∨ ∃ p : ℕ, p.Prime ∧ n = p ^ p := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, arithDeriv_fixedPoint_eq_p_pow_p hn]

/-- Positive fixed-point witness at `n = 4 = 2 ^ 2`. -/
theorem arithDeriv_fixedPoint_four :
    Nat.arithmeticDerivative 4 = 4 ∧ Nat.Prime 2 ∧ (4 : ℕ) = 2 ^ 2 :=
  ⟨Nat.arithmeticDerivative_four, Nat.prime_two, by norm_num⟩

/-- Positive fixed-point witness at `n = 27 = 3 ^ 3`. -/
theorem arithDeriv_fixedPoint_twentySeven :
    Nat.arithmeticDerivative 27 = 27 ∧ Nat.Prime 3 ∧ (27 : ℕ) = 3 ^ 3 := by
  have h27 : Nat.arithmeticDerivative 27 = 27 := by
    rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
    exact Nat.prime_three.arithmeticDerivative_pow_self
  exact ⟨h27, Nat.prime_three, by norm_num⟩

/-- Negative fixed-point witness at `n = 1`: `D(1) = 0 ≠ 1` and `1` is not of the form `p ^ p`. -/
theorem arithDeriv_not_fixedPoint_one :
    Nat.arithmeticDerivative 1 ≠ 1 ∧ ¬ ∃ p : ℕ, p.Prime ∧ (1 : ℕ) = p ^ p := by
  have hne : Nat.arithmeticDerivative 1 ≠ 1 := by simp
  refine ⟨hne, fun ⟨p, hp, h1⟩ ↦ ?_⟩
  have hgt : 1 < p ^ p := one_lt_pow₀ hp.one_lt hp.ne_zero
  omega

/-- Negative fixed-point witness at `n = 6`: `D(6) = 5 ≠ 6` and `6` is not of the form `p ^ p`. -/
theorem arithDeriv_not_fixedPoint_six :
    Nat.arithmeticDerivative 6 ≠ 6 ∧ ¬ ∃ p : ℕ, p.Prime ∧ (6 : ℕ) = p ^ p := by
  have hne : Nat.arithmeticDerivative 6 ≠ 6 := by
    rw [Nat.arithmeticDerivative_six]
    decide
  exact ⟨hne, (arithDeriv_fixedPoint_eq_p_pow_p (by decide)).not.mp hne⟩

/-- Sharpness witness for the nonzero guard in `arithDeriv_fixedPoint_eq_p_pow_p`: at `n = 0`,
`D(0) = 0` holds although `0` is not of the form `p ^ p`. -/
theorem arithDeriv_fixedPoint_zero_witness :
    Nat.arithmeticDerivative 0 = 0 ∧ ¬ ∃ p : ℕ, p.Prime ∧ (0 : ℕ) = p ^ p := by
  refine ⟨Nat.arithmeticDerivative_zero, fun ⟨p, hp, h0⟩ ↦ ?_⟩
  exact pow_ne_zero p hp.ne_zero h0.symm

end FixedPoints

end NumberTheory.ArithSieveInterop

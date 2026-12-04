module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre

import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Gegenbauer Parameter Shifts, Convolution, and Legendre Bridges

Develops the algebraic bridge between classical Gegenbauer polynomials
`Polynomial.gegenbauerPoly K (1 / 2) n` and classical Legendre polynomials
`PaperLib.Polynomial.legendre n`,
the shifted-binomial representation of `legendre n` over arbitrary (possibly non-commutative)
algebras, parity-zero coefficient vanishing, explicit endpoint derivative values at `1` for
Legendre and `λ = 3 / 2` Gegenbauer polynomials, the parameter-shift recurrence (DLMF 18.9.7), and
the universal Gegenbauer parameter-addition convolution identity proved via a formal first-order
differential equation in `PowerSeries K[X]`.

## Main declarations

* Legendre–Gegenbauer bridge:
  `Polynomial.gegenbauerPoly_half_eq_map_legendre`,
  `Polynomial.eval_one_gegenbauerPoly_half`,
  `Polynomial.aeval_legendre_eq_eval_gegenbauerPoly`.
* Shifted-binomial Legendre representation over arbitrary algebras:
  `Polynomial.legendre_eq_sum_choose_sub_one_div_two`,
  `Polynomial.map_legendre_eq_sum_choose`,
  `Polynomial.aeval_map_legendre_eq_sum_choose`,
  `Polynomial.aeval_one_add_two_smul_map_legendre`.
* Parity-zero coefficients:
  `Polynomial.coeff_gegenbauerPoly_of_odd_sub`,
  `Polynomial.coeff_gegenbauerPoly_sub_one`,
  `Polynomial.coeff_legendre_sub_one`.
* Endpoint derivative values at `1`:
  `Polynomial.eval_one_derivative_gegenbauerPoly`,
  `Polynomial.eval_one_derivative_legendre`,
  `Polynomial.eval_one_derivative_derivative_legendre`,
  `Polynomial.eval_one_gegenbauerPoly_three_halves`,
  `Polynomial.eval_one_derivative_gegenbauerPoly_three_halves`,
  `Polynomial.eval_one_derivative_derivative_gegenbauerPoly_three_halves`.
* Parameter-shift recurrence and convolution identity:
  `Polynomial.gegenbauerPoly_param_shift_cleared`,
  `Polynomial.gegenbauerPoly_param_shift`,
  `Polynomial.gegenbauerPoly_three_halves_succ`,
  `Polynomial.gegenbauerPoly_add_param`,
  `Polynomial.gegenbauerPoly_one_eq_sum_half`.
* Concrete positive and sharpness witnesses:
  `Polynomial.gegenbauerPoly_three_halves_two`,
  `Polynomial.gegenbauerPoly_three_halves_three`,
  `Polynomial.gegenbauerPoly_one_two_eq_sum_half`,
  `Polynomial.gegenbauerPoly_one_three_eq_sum_half`,
  `Polynomial.gegenbauerPoly_param_shift_pole_one`.
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset

namespace Polynomial

section LegendreBridge

/-- The Gegenbauer polynomial at `lam = 1 / 2` over any characteristic-zero field `K` coincides
with the classical Legendre polynomial mapped via `Rat.castHom K`. -/
theorem gegenbauerPoly_half_eq_map_legendre (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    gegenbauerPoly K (1 / 2 : K) n = (legendre n).map (Rat.castHom K) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [gegenbauerPoly_add_two, legendre_add_two, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
        Polynomial.map_X, ih (k + 1) (by omega), ih k (by omega)]
      simp only [map_div₀, map_add, map_mul, map_natCast, map_ofNat, map_one]
      have h1 : 2 * ((k : K) + 1 + 1 / 2) = 2 * (k : K) + 3 := by ring
      have h2 : (k : K) + 2 * (1 / 2 : K) = (k : K) + 1 := by ring
      rw [h1, h2]

/-- Endpoint value of `C_n^{1/2}` at `1` over any characteristic-zero field `K`:
`C_n^{1/2}(1) = 1`. -/
theorem eval_one_gegenbauerPoly_half (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (gegenbauerPoly K (1 / 2 : K) n).eval 1 = 1 := by
  rw [gegenbauerPoly_half_eq_map_legendre, ← map_one (Rat.castHom K), eval_map_apply,
    legendre_eval_one, map_one]

/-- Over any characteristic-zero field `K` equipped with `Algebra ℚ K`, `aeval t (legendre n)`
agrees with `(gegenbauerPoly K (1 / 2) n).eval t`. -/
theorem aeval_legendre_eq_eval_gegenbauerPoly {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (n : ℕ) (t : K) :
    aeval t (legendre n) = (gegenbauerPoly K (1 / 2) n).eval t := by
  have hhom : algebraMap ℚ K = Rat.castHom K := Subsingleton.elim _ _
  rw [gegenbauerPoly_half_eq_map_legendre, aeval_def, ← hhom, eval_map]

end LegendreBridge

section ShiftedBinomial

/-- Shifted-binomial expansion of the classical Legendre polynomial `legendre n` in powers of
`(X - 1) / 2`. -/
theorem legendre_eq_sum_choose_sub_one_div_two (n : ℕ) :
    legendre n = ∑ k ∈ Finset.range (n + 1),
      C ((n.choose k : ℚ) * ((n + k).choose k : ℚ)) * (C (1 / 2 : ℚ) * (X - 1)) ^ k := by
  have hshift : shiftedLegendre n =
      ∑ k ∈ Finset.range (n + 1),
        C ((-1 : ℤ) ^ k * (n.choose k : ℤ) * ((n + k).choose n : ℤ)) * X ^ k := by
    rw [as_sum_range_C_mul_X_pow (shiftedLegendre n), natDegree_shiftedLegendre]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [coeff_shiftedLegendre]
  rw [legendre_def, hshift, Polynomial.map_sum, sum_comp]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, mul_comp, C_comp,
    pow_comp, X_comp, Nat.choose_symm_add]
  have hcoeff : C ((Int.castRingHom ℚ) ((-1 : ℤ) ^ k * (n.choose k : ℤ) * ((n + k).choose k : ℤ))) =
      C ((n.choose k : ℚ) * ((n + k).choose k : ℚ)) * (-1 : ℚ[X]) ^ k := by
    simp only [eq_intCast, Int.cast_natCast, map_mul, map_pow, map_neg, map_one]
    ring
  rw [hcoeff, mul_assoc, ← mul_pow,
    show (-1 : ℚ[X]) * (C (1 / 2 : ℚ) * (1 - X)) = C (1 / 2 : ℚ) * (X - 1) by ring]

/-- Shifted-binomial expansion of `(legendre n).map (Rat.castHom K)` over any characteristic-zero
field `K`. -/
theorem map_legendre_eq_sum_choose (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (legendre n).map (Rat.castHom K) =
      ∑ k ∈ Finset.range (n + 1),
        C ((n.choose k : K) * ((n + k).choose k : K)) * (C (1 / 2 : K) * (X - 1)) ^ k := by
  rw [legendre_eq_sum_choose_sub_one_div_two, Polynomial.map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
  simp only [map_mul, map_div₀, map_natCast, map_one, map_ofNat]

/-- Shifted-binomial evaluation of `(legendre n).map (Rat.castHom K)` at an element `a` of any
(possibly non-commutative) `K`-algebra `A`. -/
theorem aeval_map_legendre_eq_sum_choose (K : Type*) [Field K] [CharZero K]
    {A : Type*} [Ring A] [Algebra K A] (n : ℕ) (a : A) :
    aeval a ((legendre n).map (Rat.castHom K)) =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : K) * ((n + k).choose k : K)) • ((1 / 2 : K) • (a - 1)) ^ k := by
  rw [map_legendre_eq_sum_choose, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [map_mul (aeval a), aeval_C, map_pow, map_mul (aeval a), aeval_C, map_sub, aeval_X, map_one,
    ← Algebra.smul_def, ← Algebra.smul_def]

/-- Evaluation of `(legendre n).map (Rat.castHom K)` at `1 + (2 : K) • b` in any (possibly
non-commutative) `K`-algebra `A`. -/
theorem aeval_one_add_two_smul_map_legendre (K : Type*) [Field K] [CharZero K]
    {A : Type*} [Ring A] [Algebra K A] (n : ℕ) (b : A) :
    aeval (1 + (2 : K) • b) ((legendre n).map (Rat.castHom K)) =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : K) * ((n + k).choose k : K)) • b ^ k := by
  rw [aeval_map_legendre_eq_sum_choose]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [add_sub_cancel_left, smul_smul, show (1 / 2 : K) * 2 = 1 by ring, one_smul]

end ShiftedBinomial

section ParityCoefficients

private lemma coeff_comp_neg_X_eq {R : Type*} [CommRing R] (p : R[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1 : R) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, neg_pow,
      show C a * ((-1 : R[X]) ^ n * X ^ n) = C ((-1 : R) ^ n * a) * X ^ n by simp; ring,
      coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h <;> simp [h]

/-- Parity vanishing of Gegenbauer coefficients: whenever `k ≤ n` and `n - k` is odd, the `k`-th
coefficient of `C_n^λ` vanishes. -/
theorem coeff_gegenbauerPoly_of_odd_sub (K : Type*) [Field K] [CharZero K] (lam : K)
    {n k : ℕ} (hkn : k ≤ n) (hodd : Odd (n - k)) :
    (gegenbauerPoly K lam n).coeff k = 0 := by
  have hcomp := congrArg (fun p : K[X] ↦ p.coeff k) (gegenbauerPoly_comp_neg_X K lam n)
  rw [coeff_comp_neg_X_eq, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hcomp
  have hpow : (-1 : K) ^ n = -((-1 : K) ^ k) := by
    rw [← Nat.add_sub_of_le hkn, pow_add, hodd.neg_one_pow, mul_neg_one]
  rw [hpow, neg_mul] at hcomp
  have hne : (-1 : K) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hneg : (gegenbauerPoly K lam n).coeff k = -(gegenbauerPoly K lam n).coeff k := by
    apply mul_left_cancel₀ hne
    linear_combination hcomp
  have h2 : (2 : K) * (gegenbauerPoly K lam n).coeff k = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The subleading coefficient `[X^(n - 1)] C_n^λ` vanishes for every `1 ≤ n`. -/
theorem coeff_gegenbauerPoly_sub_one (K : Type*) [Field K] [CharZero K] (lam : K)
    {n : ℕ} (hn : 1 ≤ n) :
    (gegenbauerPoly K lam n).coeff (n - 1) = 0 :=
  coeff_gegenbauerPoly_of_odd_sub K lam (Nat.sub_le n 1)
    (by rw [show n - (n - 1) = 1 by omega]; exact odd_one)

/-- The subleading coefficient `[X^(n - 1)] P_n` of the classical Legendre polynomial vanishes for
every `1 ≤ n`. -/
theorem coeff_legendre_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (legendre n).coeff (n - 1) = 0 := by
  have h := gegenbauerPoly_half_eq_map_legendre ℚ n
  rw [show Rat.castHom ℚ = RingHom.id ℚ from Subsingleton.elim _ _, Polynomial.map_id] at h
  rw [← h]
  exact coeff_gegenbauerPoly_sub_one ℚ (1 / 2) hn

end ParityCoefficients

section DerivativesAtOne

private lemma eval_one_mul_derivative_gegenbauerPoly (K : Type*) [Field K] [CharZero K]
    (lam : K) (n : ℕ) :
    (2 * lam + 1) * (gegenbauerPoly K lam n).derivative.eval 1 =
      (n : K) * ((n : K) + 2 * lam) * (gegenbauerPoly K lam n).eval 1 := by
  have h := congrArg (eval (1 : K)) (gegenbauerPoly_ode K lam n)
  simp only [eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C, eval_zero,
    one_pow, sub_self, zero_mul, mul_one] at h
  linear_combination -h

private lemma eval_one_mul_derivative_derivative_gegenbauerPoly (K : Type*) [Field K] [CharZero K]
    (lam : K) (n : ℕ) :
    (2 * lam + 3) * (gegenbauerPoly K lam n).derivative.derivative.eval 1 =
      ((n : K) - 1) * ((n : K) + 2 * lam + 1) * (gegenbauerPoly K lam n).derivative.eval 1 := by
  have hdiff := congrArg (fun p : K[X] ↦ p.derivative.eval 1) (gegenbauerPoly_ode K lam n)
  rw [derivative_add, derivative_sub, derivative_mul, derivative_sub, derivative_one,
    derivative_X_sq, zero_sub, derivative_mul, derivative_C_mul, derivative_X, mul_one,
    derivative_C_mul, derivative_zero] at hdiff
  simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_one, eval_pow, eval_X, eval_C,
    eval_zero, one_pow, sub_self, zero_mul, mul_one] at hdiff
  linear_combination -hdiff

/-- First derivative at `1` of `gegenbauerPoly K lam (n + 1)`:
`(C_{n + 1}^λ)'(1) = 2λ * Ring.choose (n + 2λ + 1) n`. -/
theorem eval_one_derivative_gegenbauerPoly (K : Type*) [Field K] [CharZero K]
    (lam : K) (n : ℕ) :
    (gegenbauerPoly K lam (n + 1)).derivative.eval 1 =
      2 * lam * Ring.choose ((n : K) + 2 * lam + 1) n := by
  rw [derivative_gegenbauerPoly, eval_mul, eval_C, eval_one_gegenbauerPoly,
    show (n : K) + 2 * (lam + 1) - 1 = (n : K) + 2 * lam + 1 by ring]

/-- First derivative at `1` of the classical Legendre polynomial: `P_n'(1) = n (n + 1) / 2`. -/
theorem eval_one_derivative_legendre (n : ℕ) :
    (legendre n).derivative.eval 1 = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
  have hbridge : gegenbauerPoly ℚ (1 / 2 : ℚ) n = legendre n := by
    simpa [show Rat.castHom ℚ = RingHom.id ℚ from Subsingleton.elim _ _] using
      gegenbauerPoly_half_eq_map_legendre ℚ n
  have h := eval_one_mul_derivative_gegenbauerPoly ℚ (1 / 2 : ℚ) n
  rw [hbridge, legendre_eval_one] at h
  linarith

/-- Second derivative at `1` of the classical Legendre polynomial:
`P_n''(1) = (n - 1) n (n + 1) (n + 2) / 8`. -/
theorem eval_one_derivative_derivative_legendre (n : ℕ) :
    (legendre n).derivative.derivative.eval 1 =
      ((n : ℚ) - 1) * (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) / 8 := by
  have hbridge : gegenbauerPoly ℚ (1 / 2 : ℚ) n = legendre n := by
    simpa [show Rat.castHom ℚ = RingHom.id ℚ from Subsingleton.elim _ _] using
      gegenbauerPoly_half_eq_map_legendre ℚ n
  have h := eval_one_mul_derivative_derivative_gegenbauerPoly ℚ (1 / 2 : ℚ) n
  rw [hbridge, eval_one_derivative_legendre] at h
  linarith

/-- Endpoint value at `1` of the `λ = 3 / 2` Gegenbauer polynomial:
`C_n^{3/2}(1) = (n + 1) (n + 2) / 2`. -/
theorem eval_one_gegenbauerPoly_three_halves (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (gegenbauerPoly K (3 / 2 : K) n).eval 1 = ((n : K) + 1) * ((n : K) + 2) / 2 := by
  rw [eval_one_gegenbauerPoly,
    show (n : K) + 2 * (3 / 2 : K) - 1 = ((n + 2 : ℕ) : K) by push_cast; ring,
    Ring.choose_natCast]
  have hnat : 2 * (n + 2).choose n = (n + 1) * (n + 2) := by
    rw [← Nat.choose_symm (show n ≤ n + 2 by omega), show n + 2 - n = 2 by omega,
      Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega, mul_comm (n + 2),
      Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one (n + 1))]
  have hcast : (2 : K) * ((n + 2).choose n : K) = ((n : K) + 1) * ((n : K) + 2) := by
    exact_mod_cast hnat
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  linear_combination hcast

/-- First derivative at `1` of the `λ = 3 / 2` Gegenbauer polynomial:
`(C_n^{3/2})'(1) = n (n + 1) (n + 2) (n + 3) / 8`. -/
theorem eval_one_derivative_gegenbauerPoly_three_halves (K : Type*) [Field K] [CharZero K]
    (n : ℕ) :
    (gegenbauerPoly K (3 / 2 : K) n).derivative.eval 1 =
      (n : K) * ((n : K) + 1) * ((n : K) + 2) * ((n : K) + 3) / 8 := by
  have h := eval_one_mul_derivative_gegenbauerPoly K (3 / 2 : K) n
  rw [eval_one_gegenbauerPoly_three_halves] at h
  have h4 : (4 : K) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h4
  linear_combination h

/-- Second derivative at `1` of the `λ = 3 / 2` Gegenbauer polynomial:
`(C_n^{3/2})''(1) = (n - 1) n (n + 1) (n + 2) (n + 3) (n + 4) / 48`. -/
theorem eval_one_derivative_derivative_gegenbauerPoly_three_halves (K : Type*) [Field K]
    [CharZero K] (n : ℕ) :
    (gegenbauerPoly K (3 / 2 : K) n).derivative.derivative.eval 1 =
      ((n : K) - 1) * (n : K) * ((n : K) + 1) * ((n : K) + 2) * ((n : K) + 3) * ((n : K) + 4) /
        48 := by
  have h := eval_one_mul_derivative_derivative_gegenbauerPoly K (3 / 2 : K) n
  rw [eval_one_derivative_gegenbauerPoly_three_halves] at h
  have h6 : (6 : K) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h6
  linear_combination h

end DerivativesAtOne

section FormalGeneratingSeries

private lemma powerSeries_derivative_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    PowerSeries.derivative (f * g) =
      f * PowerSeries.derivative g + g * PowerSeries.derivative f := by
  simp [smul_eq_mul]

private def gegenbauerSeries (K : Type*) [Field K] [CharZero K] (lam : K) : PowerSeries K[X] :=
  PowerSeries.mk (gegenbauerPoly K lam)

private def gegenbauerQuad (K : Type*) [Field K] : PowerSeries K[X] :=
  1 - PowerSeries.C (2 * X) * PowerSeries.X + PowerSeries.X ^ 2

private lemma coeff_gegenbauerQuad_mul (K : Type*) [Field K] (F : PowerSeries K[X]) (n : ℕ) :
    PowerSeries.coeff n (gegenbauerQuad K * F) =
      PowerSeries.coeff n F -
        (if n = 0 then 0 else 2 * X * PowerSeries.coeff (n - 1) F) +
        (if n < 2 then 0 else PowerSeries.coeff (n - 2) F) := by
  have hmul : gegenbauerQuad K * F =
      F - PowerSeries.C (2 * X) * (PowerSeries.X * F) +
        PowerSeries.X * (PowerSeries.X * F) := by
    dsimp only [gegenbauerQuad]; ring
  rw [hmul, map_add, map_sub, PowerSeries.coeff_C_mul]
  rcases n with _ | _ | m
  · simp
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, show m + 1 + 1 - 1 = m + 1 by omega,
      show ¬(m + 1 + 1 < 2) by omega, show m + 1 + 1 - 2 = m by omega,
      PowerSeries.coeff_succ_X_mul]

private lemma coeff_rhs_ode (K : Type*) [Field K] (lam : K) (F : PowerSeries K[X]) (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.C (C (2 * lam)) * (PowerSeries.C X - PowerSeries.X) * F) =
      C (2 * lam) * (X * PowerSeries.coeff n F -
        if n = 0 then 0 else PowerSeries.coeff (n - 1) F) := by
  have hmul : PowerSeries.C (C (2 * lam)) * (PowerSeries.C X - PowerSeries.X) * F =
      PowerSeries.C (C (2 * lam)) * (PowerSeries.C X * F - PowerSeries.X * F) := by ring
  rw [hmul, PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul]
  rcases n with _ | m
  · simp
  · simp [PowerSeries.coeff_succ_X_mul]

private lemma gegenbauerSeries_ode (K : Type*) [Field K] [CharZero K] (lam : K) :
    gegenbauerQuad K * PowerSeries.derivative (gegenbauerSeries K lam) =
      PowerSeries.C (C (2 * lam)) * (PowerSeries.C X - PowerSeries.X) *
        gegenbauerSeries K lam := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_gegenbauerQuad_mul, coeff_rhs_ode]
  simp only [PowerSeries.coeff_derivative, gegenbauerSeries, PowerSeries.coeff_mk]
  rcases n with _ | m
  · simp
  · have hrec := gegenbauerPoly_recurrence K lam m
    rw [smul_eq_C_mul] at hrec
    have hlast : (if m + 1 < 2 then (0 : K[X]) else
        gegenbauerPoly K lam (m + 1 - 2 + 1) * (((m + 1 - 2 : ℕ) : K[X]) + 1)) =
        gegenbauerPoly K lam m * (m : K[X]) := by
      rcases m with _ | m'
      · simp
      · simp only [show ¬(m' + 1 + 1 < 2) by omega, ↓reduceIte,
          show m' + 1 + 1 - 2 = m' by omega, Nat.cast_add, Nat.cast_one]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hlast]
    simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_natCast, map_ofNat,
      map_one] at hrec ⊢
    linear_combination hrec

private lemma gegenbauerSeries_eq_of_ode (K : Type*) [Field K] [CharZero K] (lam : K)
    {F : PowerSeries K[X]}
    (hode : gegenbauerQuad K * PowerSeries.derivative F =
      PowerSeries.C (C (2 * lam)) * (PowerSeries.C X - PowerSeries.X) * F)
    (h0 : PowerSeries.constantCoeff F = 1) :
    F = gegenbauerSeries K lam := by
  set H : PowerSeries K[X] := F - gegenbauerSeries K lam
  have hH_ode : gegenbauerQuad K * PowerSeries.derivative H =
      PowerSeries.C (C (2 * lam)) * (PowerSeries.C X - PowerSeries.X) * H := by
    have hG := gegenbauerSeries_ode K lam
    dsimp only [H]
    rw [map_sub, mul_sub, mul_sub, hode, hG]
  have hH0 : PowerSeries.coeff 0 H = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [H, h0, gegenbauerSeries]
  have hH : ∀ n : ℕ, PowerSeries.coeff n H = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases n with _ | m
      · exact hH0
      · have hc := congrArg (PowerSeries.coeff m) hH_ode
        rw [coeff_gegenbauerQuad_mul, coeff_rhs_ode] at hc
        simp only [PowerSeries.coeff_derivative] at hc
        have ht1 : (if m = 0 then (0 : K[X]) else
            2 * X * (PowerSeries.coeff (m - 1 + 1) H * (((m - 1 : ℕ) : K[X]) + 1))) = 0 := by
          split_ifs with hm
          · rfl
          · rw [ih (m - 1 + 1) (by omega), zero_mul, mul_zero]
        have ht2 : (if m < 2 then (0 : K[X]) else
            PowerSeries.coeff (m - 2 + 1) H * (((m - 2 : ℕ) : K[X]) + 1)) = 0 := by
          split_ifs with hm
          · rfl
          · rw [ih (m - 2 + 1) (by omega), zero_mul]
        have ht3 : (if m = 0 then (0 : K[X]) else PowerSeries.coeff (m - 1) H) = 0 := by
          split_ifs with hm
          · rfl
          · exact ih (m - 1) (by omega)
        rw [ht1, ht2, ht3, ih m (by omega), mul_zero, sub_zero, add_zero, sub_zero, mul_zero] at hc
        have hm1 : ((m : K[X]) + 1) ≠ 0 := by
          rw [show (m : K[X]) + 1 = C ((m : K) + 1) by simp]
          exact C_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero m)
        exact (mul_eq_zero.mp hc).resolve_right hm1
  exact PowerSeries.ext fun n ↦ sub_eq_zero.mp (hH n)

private lemma derivative_gegenbauerQuad (K : Type*) [Field K] :
    PowerSeries.derivative (gegenbauerQuad K) =
      -(2 : PowerSeries K[X]) * (PowerSeries.C X - PowerSeries.X) := by
  dsimp only [gegenbauerQuad]
  rw [map_add, map_sub, PowerSeries.derivative_one, powerSeries_derivative_mul,
    PowerSeries.derivative_C, PowerSeries.derivative_X, PowerSeries.derivative_pow,
    PowerSeries.derivative_X]
  simp only [mul_one, mul_zero, add_zero, Nat.cast_ofNat,
    show (2 : ℕ) - 1 = 1 by rfl, pow_one, map_mul, map_ofNat]
  ring

private lemma gegenbauerQuad_mul_gegenbauerSeries (K : Type*) [Field K] [CharZero K] (lam : K) :
    gegenbauerQuad K * gegenbauerSeries K lam = gegenbauerSeries K (lam - 1) := by
  apply gegenbauerSeries_eq_of_ode K (lam - 1)
  · rw [powerSeries_derivative_mul]
    have hG := gegenbauerSeries_ode K lam
    have hQ := derivative_gegenbauerQuad K
    have hC : PowerSeries.C (C (2 * (lam - 1))) =
        PowerSeries.C (C (2 * lam)) - (2 : PowerSeries K[X]) := by
      rw [show (2 : PowerSeries K[X]) = PowerSeries.C (C 2) by simp [map_ofNat],
        ← map_sub, ← map_sub]
      congr 2; ring
    rw [hC, mul_add, ← mul_assoc (gegenbauerQuad K), mul_comm (gegenbauerQuad K) (gegenbauerQuad K),
      mul_assoc, hG, hQ]
    ring
  · simp [gegenbauerQuad, gegenbauerSeries]

private lemma gegenbauerSeries_mul (K : Type*) [Field K] [CharZero K] (lam mu : K) :
    gegenbauerSeries K lam * gegenbauerSeries K mu = gegenbauerSeries K (lam + mu) := by
  apply gegenbauerSeries_eq_of_ode K (lam + mu)
  · rw [powerSeries_derivative_mul]
    have hG1 := gegenbauerSeries_ode K lam
    have hG2 := gegenbauerSeries_ode K mu
    have hC : PowerSeries.C (C (2 * (lam + mu))) =
        PowerSeries.C (C (2 * lam)) + PowerSeries.C (C (2 * mu)) := by
      rw [← map_add, ← map_add]; congr 2; ring
    calc gegenbauerQuad K *
            (gegenbauerSeries K lam * PowerSeries.derivative (gegenbauerSeries K mu) +
              gegenbauerSeries K mu * PowerSeries.derivative (gegenbauerSeries K lam))
        = gegenbauerSeries K lam *
            (gegenbauerQuad K * PowerSeries.derivative (gegenbauerSeries K mu)) +
          gegenbauerSeries K mu *
            (gegenbauerQuad K * PowerSeries.derivative (gegenbauerSeries K lam)) := by ring
      _ = gegenbauerSeries K lam *
            (PowerSeries.C (C (2 * mu)) * (PowerSeries.C X - PowerSeries.X) *
              gegenbauerSeries K mu) +
          gegenbauerSeries K mu *
            (PowerSeries.C (C (2 * lam)) * (PowerSeries.C X - PowerSeries.X) *
              gegenbauerSeries K lam) := by rw [hG1, hG2]
      _ = PowerSeries.C (C (2 * (lam + mu))) * (PowerSeries.C X - PowerSeries.X) *
            (gegenbauerSeries K lam * gegenbauerSeries K mu) := by rw [hC]; ring
  · simp [gegenbauerSeries]

end FormalGeneratingSeries

section ParameterShiftAndConvolution

variable (K : Type*) [Field K] [CharZero K]

/-- Denominator-cleared Gegenbauer parameter-shift recurrence (pole-free for all `lam : K` and
`n : ℕ`):
`(2λ - 2) C_{n + 1}^λ = (2λ - 2) X C_n^λ + (2λ + n - 1) C_{n + 1}^{λ - 1}`. -/
theorem gegenbauerPoly_param_shift_cleared (lam : K) (n : ℕ) :
    C (2 * lam - 2) * gegenbauerPoly K lam (n + 1) =
      C (2 * lam - 2) * (X * gegenbauerPoly K lam n) +
        C (2 * lam + (n : K) - 1) * gegenbauerPoly K (lam - 1) (n + 1) := by
  rcases n with _ | m
  · simp only [Nat.zero_add, Nat.cast_zero, add_zero, gegenbauerPoly_one, gegenbauerPoly_zero,
      mul_one, map_sub, map_mul, map_ofNat, map_one]; ring
  · have hq := congrArg (PowerSeries.coeff (m + 2)) (gegenbauerQuad_mul_gegenbauerSeries K lam)
    rw [coeff_gegenbauerQuad_mul] at hq
    simp only [gegenbauerSeries, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte,
      show m + 2 - 1 = m + 1 by omega, show ¬(m + 2 < 2) by omega,
      show m + 2 - 2 = m by omega] at hq
    have hrec := gegenbauerPoly_recurrence K lam m
    rw [smul_eq_C_mul] at hrec
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_sub, map_mul, map_natCast, map_ofNat,
      map_one] at hrec ⊢
    linear_combination ((m : K[X]) + 2 * C lam) * hq - hrec

/-- Gegenbauer parameter-shift recurrence for `lam ≠ 1`:
`C_{n + 1}^λ = X C_n^λ + ((2λ + n - 1) / (2λ - 2)) C_{n + 1}^{λ - 1}`. -/
theorem gegenbauerPoly_param_shift {lam : K} (hlam : lam ≠ 1) (n : ℕ) :
    gegenbauerPoly K lam (n + 1) =
      X * gegenbauerPoly K lam n +
        C ((2 * lam + (n : K) - 1) / (2 * lam - 2)) * gegenbauerPoly K (lam - 1) (n + 1) := by
  have h2 : (2 * lam - 2 : K) ≠ 0 := by
    intro h0
    apply hlam
    have hmul : (2 : K) * (lam - 1) = 0 := by linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left two_ne_zero)
  apply mul_left_cancel₀ (C_ne_zero.mpr h2)
  rw [gegenbauerPoly_param_shift_cleared, mul_add, ← mul_assoc (C (2 * lam - 2)) (C _), ← C_mul,
    mul_div_cancel₀ _ h2]

/-- Specialization of the parameter-shift recurrence to `λ = 3 / 2`:
`C_{n + 1}^{3/2} = X C_n^{3/2} + (n + 2) C_{n + 1}^{1/2}`. -/
theorem gegenbauerPoly_three_halves_succ (n : ℕ) :
    gegenbauerPoly K (3 / 2 : K) (n + 1) =
      X * gegenbauerPoly K (3 / 2 : K) n +
        C ((n : K) + 2) * gegenbauerPoly K (1 / 2 : K) (n + 1) := by
  have h := gegenbauerPoly_param_shift K (lam := (3 / 2 : K)) (by norm_num) n
  rw [show (2 * (3 / 2 : K) + (n : K) - 1) / (2 * (3 / 2 : K) - 2) = (n : K) + 2 by ring,
    show (3 / 2 : K) - 1 = 1 / 2 by ring] at h
  exact h

/-- Universal Gegenbauer parameter-addition convolution identity over any characteristic-zero
field `K`:
`C_n^{λ + μ} = ∑_{k=0}^n C_k^λ C_{n - k}^μ`. -/
theorem gegenbauerPoly_add_param (lam mu : K) (n : ℕ) :
    gegenbauerPoly K (lam + mu) n =
      ∑ k ∈ Finset.range (n + 1),
        gegenbauerPoly K lam k * gegenbauerPoly K mu (n - k) := by
  have h := congrArg (PowerSeries.coeff n) (gegenbauerSeries_mul K lam mu).symm
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (gegenbauerSeries K lam) *
      PowerSeries.coeff j (gegenbauerSeries K mu)) n] at h
  simpa only [gegenbauerSeries, PowerSeries.coeff_mk] using h

/-- Specialization of parameter-addition convolution to `λ = μ = 1 / 2`:
`C_n^1 = ∑_{k=0}^n C_k^{1/2} C_{n - k}^{1/2}`. -/
theorem gegenbauerPoly_one_eq_sum_half (n : ℕ) :
    gegenbauerPoly K 1 n =
      ∑ k ∈ Finset.range (n + 1),
        gegenbauerPoly K (1 / 2 : K) k * gegenbauerPoly K (1 / 2 : K) (n - k) := by
  have h := gegenbauerPoly_add_param K (1 / 2 : K) (1 / 2 : K) n
  rwa [show (1 / 2 : K) + 1 / 2 = 1 by ring] at h

end ParameterShiftAndConvolution

section ConcreteWitnesses

/-- Concrete degree-2 evaluation at `λ = 3 / 2` over `ℚ`:
`C_2^{3/2}(X) = (15 / 2) X^2 - 3 / 2`. -/
theorem gegenbauerPoly_three_halves_two :
    gegenbauerPoly ℚ (3 / 2) 2 = C (15 / 2) * X ^ 2 - C (3 / 2) := by
  rw [gegenbauerPoly_three_halves_succ ℚ 1, gegenbauerPoly_one, gegenbauerPoly_half_two]
  simp only [Nat.cast_one, show (1 : ℚ) + 2 = 3 by norm_num,
    show 2 * (3 / 2 : ℚ) = 3 by norm_num]
  have h1 : C (3 : ℚ) * C (3 / 2 : ℚ) = C (9 / 2 : ℚ) := by rw [← C_mul]; norm_num
  have h2 : C (3 : ℚ) * C (1 / 2 : ℚ) = C (3 / 2 : ℚ) := by rw [← C_mul]; norm_num
  have h3 : C (3 : ℚ) + C (9 / 2 : ℚ) = C (15 / 2 : ℚ) := by rw [← C_add]; norm_num
  linear_combination X ^ 2 * h1 - h2 + X ^ 2 * h3

/-- Concrete degree-3 evaluation at `λ = 3 / 2` over `ℚ`:
`C_3^{3/2}(X) = (35 / 2) X^3 - (15 / 2) X`. -/
theorem gegenbauerPoly_three_halves_three :
    gegenbauerPoly ℚ (3 / 2) 3 = C (35 / 2) * X ^ 3 - C (15 / 2) * X := by
  rw [gegenbauerPoly_three_halves_succ ℚ 2, gegenbauerPoly_three_halves_two,
    gegenbauerPoly_half_eq_map_legendre,
    show Rat.castHom ℚ = RingHom.id ℚ from Subsingleton.elim _ _, Polynomial.map_id,
    legendre_three]
  simp only [Nat.cast_ofNat, show (2 : ℚ) + 2 = 4 by norm_num]
  have h1 : C (4 : ℚ) * C (5 / 2 : ℚ) = C (10 : ℚ) := by rw [← C_mul]; norm_num
  have h2 : C (4 : ℚ) * C (3 / 2 : ℚ) = C (6 : ℚ) := by rw [← C_mul]; norm_num
  have h3 : C (15 / 2 : ℚ) + C (10 : ℚ) = C (35 / 2 : ℚ) := by rw [← C_add]; norm_num
  have h4 : C (3 / 2 : ℚ) + C (6 : ℚ) = C (15 / 2 : ℚ) := by rw [← C_add]; norm_num
  linear_combination X ^ 3 * h1 - X * h2 + X ^ 3 * h3 - X * h4

/-- Concrete degree-2 convolution witness for `λ = 1 / 2 + 1 / 2 = 1` over `ℚ`:
`C_2^1(X) = ∑_{k=0}^2 C_k^{1/2}(X) C_{2 - k}^{1/2}(X) = 4 X^2 - 1`. -/
theorem gegenbauerPoly_one_two_eq_sum_half :
    gegenbauerPoly ℚ 1 2 = C 4 * X ^ 2 - 1 ∧
      ∑ k ∈ Finset.range 3,
        gegenbauerPoly ℚ (1 / 2) k * gegenbauerPoly ℚ (1 / 2) (2 - k) = C 4 * X ^ 2 - 1 := by
  have h2 : gegenbauerPoly ℚ 1 2 = C 4 * X ^ 2 - 1 := by
    rw [gegenbauerPoly_add_two, gegenbauerPoly_one, gegenbauerPoly_zero]
    simp only [Nat.cast_zero, zero_add, mul_one]
    have hc1 : C (2 * ((1 : ℚ) + 1) / 2) * C (2 : ℚ) = C 4 := by rw [← C_mul]; norm_num
    have hc2 : C ((2 : ℚ) / 2) = 1 := by norm_num
    linear_combination X ^ 2 * hc1 - hc2
  exact ⟨h2, (gegenbauerPoly_one_eq_sum_half ℚ 2).symm.trans h2⟩

/-- Concrete degree-3 convolution witness for `λ = 1 / 2 + 1 / 2 = 1` over `ℚ`:
`C_3^1(X) = ∑_{k=0}^3 C_k^{1/2}(X) C_{3 - k}^{1/2}(X) = 8 X^3 - 4 X`. -/
theorem gegenbauerPoly_one_three_eq_sum_half :
    gegenbauerPoly ℚ 1 3 = C 8 * X ^ 3 - C 4 * X ∧
      ∑ k ∈ Finset.range 4,
        gegenbauerPoly ℚ (1 / 2) k * gegenbauerPoly ℚ (1 / 2) (3 - k) = C 8 * X ^ 3 - C 4 * X := by
  have h3 : gegenbauerPoly ℚ 1 3 = C 8 * X ^ 3 - C 4 * X := by
    rw [gegenbauerPoly_add_two, gegenbauerPoly_one_two_eq_sum_half.1, gegenbauerPoly_one]
    simp only [Nat.cast_one]
    have hc1 : C (2 * ((1 : ℚ) + 1 + 1) / (1 + 2)) * C (4 : ℚ) = C 8 := by
      rw [← C_mul]; norm_num
    have hc2 : C (2 * ((1 : ℚ) + 1 + 1) / (1 + 2)) +
        C (((1 : ℚ) + 2 * 1) / (1 + 2)) * C (2 * (1 : ℚ)) = C 4 := by
      rw [← C_mul, ← C_add]; norm_num
    linear_combination X ^ 3 * hc1 - X * hc2
  exact ⟨h3, (gegenbauerPoly_one_eq_sum_half ℚ 3).symm.trans h3⟩

/-- Sharpness witness for the `lam ≠ 1` pole guard in `gegenbauerPoly_param_shift`: at `lam = 1`,
the denominator `2 * lam - 2` vanishes and `C_2^{1 - 1} = 0`, whereas `C_2^1 ≠ X * C_1^1`. -/
theorem gegenbauerPoly_param_shift_pole_one (K : Type*) [Field K] [CharZero K] :
    (2 * (1 : K) - 2 = 0) ∧
      gegenbauerPoly K ((1 : K) - 1) 2 = 0 ∧
      gegenbauerPoly K 1 2 ≠ X * gegenbauerPoly K 1 1 := by
  refine ⟨by ring, ?_, ?_⟩
  · rw [sub_self]; exact gegenbauerPoly_zero_param_succ K 1
  · intro heq
    have h0 := congrArg (eval (0 : K)) heq
    rw [gegenbauerPoly_add_two, gegenbauerPoly_one, gegenbauerPoly_zero] at h0
    simp only [Nat.cast_zero, zero_add, mul_one, eval_sub, eval_mul, eval_C, eval_X,
      mul_zero, zero_sub] at h0
    rw [div_self two_ne_zero] at h0
    exact neg_ne_zero.mpr one_ne_zero h0

end ConcreteWitnesses

end Polynomial

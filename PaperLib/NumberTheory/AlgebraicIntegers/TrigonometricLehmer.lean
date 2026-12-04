module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.NumberTheory.Niven

/-!
# Lehmer's Trigonometric Integrality Theorem and Waring–Dickson Power-Sum Recurrences

This module develops three interconnected prerequisites in algebraic number theory and symmetric
polynomial recurrences on top of `Mathlib.NumberTheory.Niven` and
`Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic`:
1. **Rescaled Chebyshev Monicity & Lehmer's Trigonometric Integrality**: rational multiples of `π`
   (`Real.IsRationalPiMultiple`), monicity and degree of the rescaled Vieta–Lucas Chebyshev
   polynomials `Polynomial.Chebyshev.C`, explicit Chebyshev-annihilation of `2 * Real.cos (r * π)`,
   and algebraic integrality over `ℤ` of `2 * Real.cos θ` and `2 * Real.sin θ` for every rational
   multiple `θ` of `π`.
2. **Prime-Power Square-Root Integrality Obstruction and Frobenius Angle Irrationality**:
   non-integrality over `ℤ` of `a / Real.sqrt (p ^ k)` whenever `p` is prime, `1 ≤ k`, and
   `¬ (p : ℤ) ∣ a`, and irrationality relative to `π` (`¬ Real.IsRationalPiMultiple β`) of any real
   angle `β` satisfying `Real.cos β = -a / (2 * Real.sqrt (p ^ k))` or
   `Real.cos β = -a / (2 * Real.sqrt (q ^ g))` for `q = p ^ r` (`1 ≤ r`, `1 ≤ g`).
3. **Waring–Dickson Symmetric Power-Sum Binomial Recurrence**: the binomial pairing expansion of
   `(x + y) ^ n` in terms of `(x * y) ^ i` and `symmetricPowerWeight`, the signed symmetric
   power-sum recurrence sequence `signedPowerSumSeq`, its root-power closed form
   `signedPowerSumSeq (-(x + y)) (x * y) n = -(x ^ n + y ^ n)` for `1 ≤ n`, and its unit and field
   specializations.

## Main declarations

* `Polynomial.Chebyshev.monic_C_natCast`, `Polynomial.Chebyshev.degree_C_natCast`,
  `Polynomial.Chebyshev.natDegree_C_natCast`, `Polynomial.Chebyshev.monic_C_sub_C`: monicity and
  degree `n` of rescaled Chebyshev polynomials of the first kind over nontrivial commutative rings.
* `Real.IsRationalPiMultiple`, `Real.isRationalPiMultiple_iff`,
  `Real.aeval_two_mul_cos_rat_mul_pi_chebyshev_sub_two`,
  `Real.IsRationalPiMultiple.isIntegral_two_mul_cos`,
  `Real.IsRationalPiMultiple.isIntegral_two_mul_sin`: rational multiples of `π`, explicit monic
  Chebyshev annihilation of `2 * Real.cos (r * π)`, and Lehmer's trigonometric integrality theorem.
* `Real.not_isIntegral_intCast_div_sqrt_prime_pow`,
  `Real.not_isRationalPiMultiple_of_cos_eq_neg_div_two_mul_sqrt_prime_pow`,
  `Real.not_isRationalPiMultiple_of_cos_eq_neg_div_two_mul_sqrt_prime_pow_pow`,
  `Real.not_isRationalPiMultiple_arccos_neg_one_div_two_mul_sqrt_two`: prime-power square-root
  non-integrality and Archimedean Frobenius angle irrationality.
* `symmetricPowerWeight`, `add_pow_eq_add_pow_add_sum_symmetricPowerWeight`, `signedPowerSumSeq`,
  `signedPowerSumSeq_rec`, `signedPowerSumSeq_neg_add_mul`,
  `signedPowerSumSeq_neg_add_mul_units_inv`, `signedPowerSumSeq_neg_add_div`: the Waring–Dickson
  symmetric power-sum binomial recurrence and its root-power identities.
-/

@[expose] public section

section ChebyshevMonic

namespace Polynomial.Chebyshev

private lemma monic_and_degree_C_natCast (R : Type*) [CommRing R] [Nontrivial R] :
    ∀ n : ℕ, 1 ≤ n → (C R n).Monic ∧ (C R n).degree = (n : WithBot ℕ)
  | 0, h => by omega
  | 1, _ => by simp
  | 2, _ => by
    have h2 : C R (2 : ℕ) = X ^ 2 - Polynomial.C 2 := by
      rw [Nat.cast_ofNat, C_two, C_ofNat]
    have hlt : (Polynomial.C (2 : R)).degree < (X ^ 2 : R[X]).degree :=
      lt_of_le_of_lt degree_C_le (by simp)
    rw [h2]
    exact ⟨(monic_X_pow 2).sub_of_left hlt, (degree_sub_eq_left_of_degree_lt hlt).trans (by simp)⟩
  | n + 3, _ => by
    obtain ⟨hm1, hd1⟩ := monic_and_degree_C_natCast R (n + 2) (by omega)
    obtain ⟨_, hd2⟩ := monic_and_degree_C_natCast R (n + 1) (by omega)
    have hstep : C R ((n + 3 : ℕ) : ℤ) =
        X * C R ((n + 2 : ℕ) : ℤ) - C R ((n + 1 : ℕ) : ℤ) := by
      simp [show ((n + 3 : ℕ) : ℤ) = (n + 1 : ℕ) + 2 by omega,
        show ((n + 2 : ℕ) : ℤ) = (n + 1 : ℕ) + 1 by omega]
    have hdeg_mul : (X * C R ((n + 2 : ℕ) : ℤ)).degree = ((n + 3 : ℕ) : WithBot ℕ) := by
      rw [mul_comm, degree_mul_X, hd1]
      norm_cast
    have hlt : (C R ((n + 1 : ℕ) : ℤ)).degree < (X * C R ((n + 2 : ℕ) : ℤ)).degree := by
      rw [hd2, hdeg_mul]
      norm_cast
      omega
    rw [hstep]
    exact ⟨(monic_X.mul hm1).sub_of_left hlt, (degree_sub_eq_left_of_degree_lt hlt).trans hdeg_mul⟩

/-- Over any nontrivial commutative ring `R`, the `n`-th rescaled Chebyshev polynomial of the first
kind `C R n` is monic for every integer `1 ≤ n`. -/
theorem monic_C_natCast (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    (C R n).Monic :=
  (monic_and_degree_C_natCast R n hn).1

/-- Over any nontrivial commutative ring `R`, the degree of the `n`-th rescaled Chebyshev
polynomial of the first kind `C R n` equals `n` for every `1 ≤ n`. -/
theorem degree_C_natCast (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    (C R n).degree = (n : WithBot ℕ) :=
  (monic_and_degree_C_natCast R n hn).2

/-- Over any nontrivial commutative ring `R`, the natural degree of the `n`-th rescaled Chebyshev
polynomial of the first kind `C R n` equals `n` for every `1 ≤ n`. -/
theorem natDegree_C_natCast (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    (C R n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_C_natCast R hn)

/-- Over any nontrivial commutative ring `R`, subtracting a constant polynomial from `C R n`
preserves monicity whenever `1 ≤ n`. -/
theorem monic_C_sub_C (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) (a : R) :
    (C R n - Polynomial.C a).Monic := by
  refine (monic_C_natCast R hn).sub_of_left ?_
  calc (Polynomial.C a).degree ≤ 0 := degree_C_le
    _ < (n : WithBot ℕ) := by norm_cast
    _ = (C R n).degree := (degree_C_natCast R hn).symm

end Polynomial.Chebyshev

end ChebyshevMonic

section RationalPiMultiplesAndLehmer

open Polynomial

namespace Real

/-- A real angle `θ : ℝ` is a *rational multiple of `π`* if there exists a rational number `r : ℚ`
such that `θ = r * Real.pi`. -/
def IsRationalPiMultiple (θ : ℝ) : Prop :=
  ∃ r : ℚ, θ = (r : ℝ) * Real.pi

/-- Unfolding characterization of `Real.IsRationalPiMultiple`. -/
@[simp, grind =]
theorem isRationalPiMultiple_iff {θ : ℝ} :
    θ.IsRationalPiMultiple ↔ ∃ r : ℚ, θ = (r : ℝ) * Real.pi :=
  Iff.rfl

/-- Every rational multiple `r * Real.pi` (`r : ℚ`) satisfies `Real.IsRationalPiMultiple`. -/
theorem isRationalPiMultiple_ratCast_mul_pi (r : ℚ) :
    ((r : ℝ) * Real.pi).IsRationalPiMultiple :=
  ⟨r, rfl⟩

/-- The angle `0 : ℝ` is a rational multiple of `π`. -/
theorem isRationalPiMultiple_zero : (0 : ℝ).IsRationalPiMultiple :=
  ⟨0, by simp⟩

/-- The angle `Real.pi` is a rational multiple of `π`. -/
theorem isRationalPiMultiple_pi : Real.pi.IsRationalPiMultiple :=
  ⟨1, by simp⟩

/-- Rational multiples of `π` are closed under negation. -/
theorem IsRationalPiMultiple.neg {θ : ℝ} (hθ : θ.IsRationalPiMultiple) :
    (-θ).IsRationalPiMultiple := by
  rcases hθ with ⟨r, rfl⟩
  exact ⟨-r, by push_cast; ring⟩

/-- Rational multiples of `π` are closed under addition. -/
theorem IsRationalPiMultiple.add {θ₁ θ₂ : ℝ} (h₁ : θ₁.IsRationalPiMultiple)
    (h₂ : θ₂.IsRationalPiMultiple) : (θ₁ + θ₂).IsRationalPiMultiple := by
  rcases h₁ with ⟨r₁, rfl⟩
  rcases h₂ with ⟨r₂, rfl⟩
  exact ⟨r₁ + r₂, by push_cast; ring⟩

/-- Rational multiples of `π` are closed under subtraction. -/
theorem IsRationalPiMultiple.sub {θ₁ θ₂ : ℝ} (h₁ : θ₁.IsRationalPiMultiple)
    (h₂ : θ₂.IsRationalPiMultiple) : (θ₁ - θ₂).IsRationalPiMultiple := by
  rcases h₁ with ⟨r₁, rfl⟩
  rcases h₂ with ⟨r₂, rfl⟩
  exact ⟨r₁ - r₂, by push_cast; ring⟩

/-- Rational multiples of `π` are closed under multiplication by rational scalars. -/
theorem IsRationalPiMultiple.ratCast_mul {θ : ℝ} (hθ : θ.IsRationalPiMultiple) (q : ℚ) :
    ((q : ℝ) * θ).IsRationalPiMultiple := by
  rcases hθ with ⟨r, rfl⟩
  exact ⟨q * r, by push_cast; ring⟩

/-- Rational multiples of `π` are closed under multiplication by integer scalars. -/
theorem IsRationalPiMultiple.intCast_mul {θ : ℝ} (hθ : θ.IsRationalPiMultiple) (m : ℤ) :
    ((m : ℝ) * θ).IsRationalPiMultiple := by
  simpa using hθ.ratCast_mul (m : ℚ)

/-- Rational multiples of `π` are closed under multiplication by natural-number scalars. -/
theorem IsRationalPiMultiple.natCast_mul {θ : ℝ} (hθ : θ.IsRationalPiMultiple) (n : ℕ) :
    ((n : ℝ) * θ).IsRationalPiMultiple := by
  simpa using hθ.ratCast_mul (n : ℚ)

/-- Rational multiples of `π` are closed under division by natural numbers (including `n = 0` via
total division by zero). -/
theorem IsRationalPiMultiple.div_natCast {θ : ℝ} (hθ : θ.IsRationalPiMultiple) (n : ℕ) :
    (θ / (n : ℝ)).IsRationalPiMultiple := by
  rcases hθ with ⟨r, rfl⟩
  exact ⟨r / (n : ℚ), by push_cast; ring⟩

/-- Rational multiples of `π` are closed under the reflection `θ ↦ Real.pi / 2 - θ`. -/
theorem IsRationalPiMultiple.pi_div_two_sub {θ : ℝ} (hθ : θ.IsRationalPiMultiple) :
    (Real.pi / 2 - θ).IsRationalPiMultiple := by
  have hhalf : (Real.pi / 2).IsRationalPiMultiple := ⟨1 / 2, by push_cast; ring⟩
  exact hhalf.sub hθ

/-- Positive non-vacuity witness: there exists a real angle satisfying
`Real.IsRationalPiMultiple`. -/
theorem exists_isRationalPiMultiple : ∃ θ : ℝ, θ.IsRationalPiMultiple :=
  ⟨Real.pi, isRationalPiMultiple_pi⟩

/-- Positive unit non-vacuity witness: there exists a nonzero real unit `u : ℝˣ` whose underlying
real angle satisfies `Real.IsRationalPiMultiple`. -/
theorem exists_units_isRationalPiMultiple : ∃ u : ℝˣ, (u : ℝ).IsRationalPiMultiple :=
  ⟨Units.mk0 Real.pi Real.pi_ne_zero, isRationalPiMultiple_pi⟩

/-- **Lehmer's Chebyshev annihilation identity**: for every rational number `r : ℚ`, the real
number `2 * Real.cos (r * Real.pi)` is a root of the monic integer polynomial
`Polynomial.Chebyshev.C ℤ (2 * r.den) - 2`. -/
theorem aeval_two_mul_cos_rat_mul_pi_chebyshev_sub_two (r : ℚ) :
    aeval (2 * Real.cos ((r : ℝ) * Real.pi))
      (Polynomial.Chebyshev.C ℤ ((2 * r.den : ℕ) : ℤ) - Polynomial.C 2) = 0 := by
  rw [map_sub, Polynomial.Chebyshev.aeval_C, Polynomial.Chebyshev.C_two_mul_real_cos, aeval_C]
  have harg : (((2 * r.den : ℕ) : ℤ) : ℝ) * ((r : ℝ) * Real.pi) =
      (r.num : ℝ) * (2 * Real.pi) := by
    have hd : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    rw [Rat.cast_def]
    push_cast
    field_simp [hd]
  rw [harg, Real.cos_int_mul_two_pi]
  norm_num

/-- For every rational number `r : ℚ`, the real number `2 * Real.cos (2 * r * Real.pi)` is integral
over `ℤ`. -/
theorem isIntegral_two_mul_cos_two_mul_rat_mul_pi (r : ℚ) :
    IsIntegral ℤ (2 * Real.cos (2 * (r : ℝ) * Real.pi)) := by
  have hrew : 2 * (r : ℝ) * Real.pi = (((2 * r : ℚ) : ℝ)) * Real.pi := by push_cast; ring
  rw [hrew]
  exact isIntegral_two_mul_cos_rat_mul_pi (2 * r)

/-- For every rational number `r : ℚ`, the real number `2 * Real.sin (2 * r * Real.pi)` is integral
over `ℤ`. -/
theorem isIntegral_two_mul_sin_two_mul_rat_mul_pi (r : ℚ) :
    IsIntegral ℤ (2 * Real.sin (2 * (r : ℝ) * Real.pi)) := by
  have hrew : 2 * (r : ℝ) * Real.pi = (((2 * r : ℚ) : ℝ)) * Real.pi := by push_cast; ring
  rw [hrew]
  exact isIntegral_two_mul_sin_rat_mul_pi (2 * r)

/-- If `θ : ℝ` is a rational multiple of `π`, then `2 * Real.cos θ` is integral over `ℤ`. -/
theorem IsRationalPiMultiple.isIntegral_two_mul_cos {θ : ℝ} (hθ : θ.IsRationalPiMultiple) :
    IsIntegral ℤ (2 * Real.cos θ) := by
  rcases hθ with ⟨r, rfl⟩
  exact isIntegral_two_mul_cos_rat_mul_pi r

/-- If `θ : ℝ` is a rational multiple of `π`, then `2 * Real.sin θ` is integral over `ℤ`. -/
theorem IsRationalPiMultiple.isIntegral_two_mul_sin {θ : ℝ} (hθ : θ.IsRationalPiMultiple) :
    IsIntegral ℤ (2 * Real.sin θ) := by
  rcases hθ with ⟨r, rfl⟩
  exact isIntegral_two_mul_sin_rat_mul_pi r

/-- **Niven's theorem** via `Real.IsRationalPiMultiple`: the only rational values of `Real.cos θ` at
rational multiples `θ` of `π` are `{-1, -1 / 2, 0, 1 / 2, 1}`. -/
theorem IsRationalPiMultiple.cos_mem_of_exists_rat {θ : ℝ} (hθ : θ.IsRationalPiMultiple)
    (hcos : ∃ q : ℚ, Real.cos θ = q) :
    Real.cos θ ∈ ({-1, -1 / 2, 0, 1 / 2, 1} : Set ℝ) :=
  niven hθ hcos

end Real

end RationalPiMultiplesAndLehmer

section PrimePowerSqrtObstructionAndFrobeniusAngles

namespace Real

/-- Let `p` be a prime natural number, `1 ≤ k` be an exponent, and `a : ℤ` be an integer not
divisible by `p`. Then `a / Real.sqrt (p ^ k)` is not integral over `ℤ`. -/
theorem not_isIntegral_intCast_div_sqrt_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {a : ℤ} (hpa : ¬ ((p : ℤ) ∣ a)) :
    ¬ IsIntegral ℤ ((a : ℝ) / Real.sqrt ((p : ℝ) ^ k)) := by
  intro hint
  have hsq : IsIntegral ℤ (((a : ℝ) / Real.sqrt ((p : ℝ) ^ k)) ^ 2) := hint.pow 2
  have hpk_nonneg : (0 : ℝ) ≤ (p : ℝ) ^ k := by positivity
  have hsq_eq :
      (((a : ℝ) / Real.sqrt ((p : ℝ) ^ k)) ^ 2) =
        algebraMap ℚ ℝ ((a ^ 2 : ℚ) / ((p : ℚ) ^ k)) := by
    rw [div_pow, Real.sq_sqrt hpk_nonneg]
    simp
  rw [hsq_eq, isIntegral_algebraMap_iff] at hsq
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hsq
  have hpk_ne : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hm_mul : (m : ℚ) * ((p : ℚ) ^ k) = (a ^ 2 : ℚ) := (eq_div_iff hpk_ne).mp hm
  have hm_int : m * (p : ℤ) ^ k = a ^ 2 := by exact_mod_cast hm_mul
  have hdvd_pow : (p : ℤ) ^ k ∣ a ^ 2 := ⟨m, by linarith⟩
  have hdvd_sq : (p : ℤ) ∣ a ^ 2 :=
    dvd_trans (dvd_pow_self (p : ℤ) (by omega)) hdvd_pow
  have hnat : p ∣ (a ^ 2).natAbs := Int.natCast_dvd.mp hdvd_sq
  rw [Int.natAbs_pow] at hnat
  exact hpa (Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hnat))

/-- Let `p` be a prime natural number, `1 ≤ k` be an exponent, and `a : ℤ` satisfy
`Nat.Coprime a.natAbs p`. Then `a / Real.sqrt (p ^ k)` is not integral over `ℤ`. -/
theorem not_isIntegral_intCast_div_sqrt_prime_pow_of_coprime {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {a : ℤ} (hcop : Nat.Coprime a.natAbs p) :
    ¬ IsIntegral ℤ ((a : ℝ) / Real.sqrt ((p : ℝ) ^ k)) := by
  refine not_isIntegral_intCast_div_sqrt_prime_pow hp hk fun hdvd ↦ ?_
  have hnat : p ∣ a.natAbs := Int.natCast_dvd.mp hdvd
  exact hp.ne_one (Nat.dvd_one.mp (hcop.symm.dvd_of_dvd_mul_left (by simpa using hnat)))

/-- Let `p` be a prime natural number, `1 ≤ k` be an exponent, and `a : ℤ` be coprime to `p` in
`ℤ`. Then `a / Real.sqrt (p ^ k)` is not integral over `ℤ`. -/
theorem not_isIntegral_intCast_div_sqrt_prime_pow_of_isCoprime {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) {a : ℤ} (hcop : IsCoprime a (p : ℤ)) :
    ¬ IsIntegral ℤ ((a : ℝ) / Real.sqrt ((p : ℝ) ^ k)) := by
  refine not_isIntegral_intCast_div_sqrt_prime_pow hp hk fun hdvd ↦ ?_
  have hunit : IsUnit (p : ℤ) := hcop.isUnit_of_dvd' hdvd dvd_rfl
  rcases Int.isUnit_iff.mp hunit with h | h <;> have := hp.two_le <;> omega

/-- **Archimedean Frobenius Angle Irrationality Theorem** (prime-power form): if `p` is prime,
`1 ≤ k`, `¬ (p : ℤ) ∣ a`, and `β : ℝ` satisfies `Real.cos β = -a / (2 * Real.sqrt (p ^ k))`, then
`β` is not a rational multiple of `π`. -/
theorem not_isRationalPiMultiple_of_cos_eq_neg_div_two_mul_sqrt_prime_pow {p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) {a : ℤ} (hpa : ¬ ((p : ℤ) ∣ a)) {β : ℝ}
    (hcos : Real.cos β = -(a : ℝ) / (2 * Real.sqrt ((p : ℝ) ^ k))) :
    ¬ β.IsRationalPiMultiple := by
  intro hβ
  have hint : IsIntegral ℤ (-(2 * Real.cos β)) := hβ.isIntegral_two_mul_cos.neg
  have hsqrt_ne : Real.sqrt ((p : ℝ) ^ k) ≠ 0 := by
    refine Real.sqrt_ne_zero'.mpr ?_
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    positivity
  have hval : -(2 * Real.cos β) = (a : ℝ) / Real.sqrt ((p : ℝ) ^ k) := by
    rw [hcos]
    field_simp [hsqrt_ne]
  rw [hval] at hint
  exact not_isIntegral_intCast_div_sqrt_prime_pow hp hk hpa hint

/-- If `p` is prime, `1 ≤ k`, `¬ (p : ℤ) ∣ a`, and `Real.cos β = -a / (2 * Real.sqrt (p ^ k))`, then
`β ≠ s * Real.pi` for every rational number `s : ℚ`. -/
theorem rat_mul_pi_ne_of_cos_eq_neg_div_two_mul_sqrt_prime_pow {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) {a : ℤ} (hpa : ¬ ((p : ℤ) ∣ a)) {β : ℝ}
    (hcos : Real.cos β = -(a : ℝ) / (2 * Real.sqrt ((p : ℝ) ^ k))) (s : ℚ) :
    β ≠ (s : ℝ) * Real.pi := by
  intro hβ
  exact not_isRationalPiMultiple_of_cos_eq_neg_div_two_mul_sqrt_prime_pow hp hk hpa hcos ⟨s, hβ⟩

/-- **Archimedean Frobenius Angle Irrationality Theorem** (`q = p ^ r` specialization): if `p` is
prime, `q = p ^ r` with `1 ≤ r` and `1 ≤ g`, `¬ (p : ℤ) ∣ a`, and `β : ℝ` satisfies
`Real.cos β = -a / (2 * Real.sqrt (q ^ g))`, then `β` is not a rational multiple of `π`. -/
theorem not_isRationalPiMultiple_of_cos_eq_neg_div_two_mul_sqrt_prime_pow_pow {p r g q : ℕ}
    (hp : p.Prime) (hr : 1 ≤ r) (hg : 1 ≤ g) (hq : q = p ^ r) {a : ℤ}
    (hpa : ¬ ((p : ℤ) ∣ a)) {β : ℝ}
    (hcos : Real.cos β = -(a : ℝ) / (2 * Real.sqrt ((q : ℝ) ^ g))) :
    ¬ β.IsRationalPiMultiple := by
  have hrg : 1 ≤ r * g := Nat.mul_pos hr hg
  have hcos' : Real.cos β = -(a : ℝ) / (2 * Real.sqrt ((p : ℝ) ^ (r * g))) := by
    rw [hcos, hq]
    push_cast
    rw [← pow_mul]
  exact not_isRationalPiMultiple_of_cos_eq_neg_div_two_mul_sqrt_prime_pow hp hrg hpa hcos'

/-- If `p` is prime, `q = p ^ r` with `1 ≤ r` and `1 ≤ g`, `¬ (p : ℤ) ∣ a`, and
`Real.cos β = -a / (2 * Real.sqrt (q ^ g))`, then `β ≠ s * Real.pi` for every `s : ℚ`. -/
theorem rat_mul_pi_ne_of_cos_eq_neg_div_two_mul_sqrt_prime_pow_pow {p r g q : ℕ}
    (hp : p.Prime) (hr : 1 ≤ r) (hg : 1 ≤ g) (hq : q = p ^ r) {a : ℤ}
    (hpa : ¬ ((p : ℤ) ∣ a)) {β : ℝ}
    (hcos : Real.cos β = -(a : ℝ) / (2 * Real.sqrt ((q : ℝ) ^ g))) (s : ℚ) :
    β ≠ (s : ℝ) * Real.pi := by
  intro hβ
  exact not_isRationalPiMultiple_of_cos_eq_neg_div_two_mul_sqrt_prime_pow_pow
    hp hr hg hq hpa hcos ⟨s, hβ⟩

/-- Concrete instance (`p = 2`, `k = 1`, `a = 1`): the real angle
`Real.arccos (-1 / (2 * Real.sqrt 2))` is not a rational multiple of `π`. -/
theorem not_isRationalPiMultiple_arccos_neg_one_div_two_mul_sqrt_two :
    ¬ (Real.arccos (-1 / (2 * Real.sqrt 2))).IsRationalPiMultiple := by
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hlo : (-1 : ℝ) ≤ -1 / (2 * Real.sqrt 2) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hhi : -1 / (2 * Real.sqrt 2) ≤ (1 : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hcos : Real.cos (Real.arccos (-1 / (2 * Real.sqrt 2))) =
      -((1 : ℤ) : ℝ) / (2 * Real.sqrt (((2 : ℕ) : ℝ) ^ 1)) := by
    rw [Real.cos_arccos hlo hhi]
    norm_num
  have hndvd : ¬ (((2 : ℕ) : ℤ) ∣ (1 : ℤ)) := by omega
  exact not_isRationalPiMultiple_of_cos_eq_neg_div_two_mul_sqrt_prime_pow
    Nat.prime_two (le_refl 1) hndvd hcos

/-- Negative non-tautology witness: there exists a real angle that is not a rational multiple of
`π`. -/
theorem exists_not_isRationalPiMultiple : ∃ θ : ℝ, ¬ θ.IsRationalPiMultiple :=
  ⟨Real.arccos (-1 / (2 * Real.sqrt 2)),
    not_isRationalPiMultiple_arccos_neg_one_div_two_mul_sqrt_two⟩

end Real

end PrimePowerSqrtObstructionAndFrobeniusAngles

section SymmetricPowerWeight

private lemma sum_Icc_reflect {M : Type*} [AddCommMonoid M] {a b n : ℕ} (han : a ≤ n) (hbn : b ≤ n)
    (g : ℕ → M) :
    ∑ j ∈ Finset.Icc (n - b) (n - a), g j = ∑ i ∈ Finset.Icc a b, g (n - i) := by
  refine (Finset.sum_bij (fun i _ ↦ n - i) ?_ ?_ ?_ ?_).symm
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨n - j, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro i _
    rfl

/-- Symmetric power-sum weight `w_m(x, y)` in a semiring `R`, defined by `w_0(x, y) = 1` and
`w_m(x, y) = x ^ m + y ^ m` for `1 ≤ m`. -/
def symmetricPowerWeight {R : Type*} [Semiring R] (x y : R) : ℕ → R
  | 0 => 1
  | m + 1 => x ^ (m + 1) + y ^ (m + 1)

/-- Definitional pattern-matching equation for `symmetricPowerWeight` in any semiring `R`. -/
theorem symmetricPowerWeight_def {R : Type*} [Semiring R] (x y : R) (m : ℕ) :
    symmetricPowerWeight x y m =
      match m with
      | 0 => 1
      | m + 1 => x ^ (m + 1) + y ^ (m + 1) :=
  rfl

/-- Conditional expression for `symmetricPowerWeight x y m` in any semiring `R`. -/
theorem symmetricPowerWeight_eq_ite {R : Type*} [Semiring R] (x y : R) (m : ℕ) :
    symmetricPowerWeight x y m = if m = 0 then 1 else x ^ m + y ^ m := by
  cases m <;> rfl

/-- At index `0`, `symmetricPowerWeight x y 0 = 1` in any semiring `R`. -/
@[simp, grind =]
theorem symmetricPowerWeight_zero {R : Type*} [Semiring R] (x y : R) :
    symmetricPowerWeight x y 0 = 1 :=
  rfl

/-- At successor index `m + 1`, `symmetricPowerWeight x y (m + 1) = x ^ (m + 1) + y ^ (m + 1)`. -/
@[simp, grind =]
theorem symmetricPowerWeight_succ {R : Type*} [Semiring R] (x y : R) (m : ℕ) :
    symmetricPowerWeight x y (m + 1) = x ^ (m + 1) + y ^ (m + 1) :=
  rfl

/-- For any integer `1 ≤ m`, `symmetricPowerWeight x y m` equals `x ^ m + y ^ m`. -/
theorem symmetricPowerWeight_of_one_le {R : Type*} [Semiring R] (x y : R) {m : ℕ} (hm : 1 ≤ m) :
    symmetricPowerWeight x y m = x ^ m + y ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rfl

/-- Semiring homomorphisms preserve `symmetricPowerWeight`. -/
@[simp, grind =]
theorem map_symmetricPowerWeight {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (x y : R)
    (m : ℕ) :
    f (symmetricPowerWeight x y m) = symmetricPowerWeight (f x) (f y) m := by
  cases m <;> simp

/-- **Binomial Pairing Identity for Symmetric Power Sums**: in any commutative semiring `R`, for
all `x, y : R` and every integer `1 ≤ n`,
`(x + y) ^ n = (x ^ n + y ^ n) + ∑ i ∈ Finset.Icc 1 (n / 2),`
`(n.choose i : R) * ((x * y) ^ i * symmetricPowerWeight x y (n - 2 * i))`. -/
theorem add_pow_eq_add_pow_add_sum_symmetricPowerWeight {R : Type*} [CommSemiring R] (x y : R)
    {n : ℕ} (hn : 1 ≤ n) :
    (x + y) ^ n = (x ^ n + y ^ n) +
      ∑ i ∈ Finset.Icc 1 (n / 2),
        (n.choose i : R) * ((x * y) ^ i * symmetricPowerWeight x y (n - 2 * i)) := by
  rw [add_pow]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_succ]
  have hrange : Finset.range (m + 1) = Insert.insert 0 (Finset.Icc 1 m) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  have hedge0 : x ^ 0 * y ^ (m + 1 - 0) * ((m + 1).choose 0 : R) = y ^ (m + 1) := by simp
  have hedgen : x ^ (m + 1) * y ^ (m + 1 - (m + 1)) * ((m + 1).choose (m + 1) : R) =
      x ^ (m + 1) := by simp
  rw [hedge0, hedgen]
  suffices hmid :
      ∑ k ∈ Finset.Icc 1 m, x ^ k * y ^ (m + 1 - k) * ((m + 1).choose k : R) =
        ∑ i ∈ Finset.Icc 1 ((m + 1) / 2),
          ((m + 1).choose i : R) * ((x * y) ^ i * symmetricPowerWeight x y (m + 1 - 2 * i)) by
    rw [hmid]
    abel
  have hpair : ∀ i : ℕ, 2 * i < m + 1 →
      x ^ i * y ^ (m + 1 - i) * ((m + 1).choose i : R) +
        x ^ (m + 1 - i) * y ^ (m + 1 - (m + 1 - i)) * ((m + 1).choose (m + 1 - i) : R) =
          ((m + 1).choose i : R) * ((x * y) ^ i * symmetricPowerWeight x y (m + 1 - 2 * i)) := by
    intro i hi
    have hsub1 : m + 1 - i = i + (m + 1 - 2 * i) := by omega
    have hsub2 : m + 1 - (m + 1 - i) = i := by omega
    have hchoose : (m + 1).choose (m + 1 - i) = (m + 1).choose i :=
      Nat.choose_symm (by omega)
    rw [hsub2, hchoose, hsub1, pow_add, pow_add, mul_pow,
      symmetricPowerWeight_of_one_le x y (by omega)]
    ring
  rcases Nat.even_or_odd' (m + 1) with ⟨k, hk | hk⟩
  · have hdiv : (m + 1) / 2 = k := by omega
    have hsplit : Finset.Icc 1 m =
        Finset.Icc 1 (k - 1) ∪ Insert.insert k (Finset.Icc (k + 1) m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]
      omega
    have hdisj1 : Disjoint (Finset.Icc 1 (k - 1))
        (Insert.insert k (Finset.Icc (k + 1) m)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Icc, Finset.mem_insert] at hj1 hj2
      omega
    rw [hdiv, hsplit, Finset.sum_union hdisj1, Finset.sum_insert (by simp)]
    have href : Finset.Icc (k + 1) m = Finset.Icc ((m + 1) - (k - 1)) ((m + 1) - 1) := by
      congr 1
      omega
    rw [href, sum_Icc_reflect (by omega) (by omega)]
    have hsum_combine :
        (∑ i ∈ Finset.Icc 1 (k - 1), x ^ i * y ^ (m + 1 - i) * ((m + 1).choose i : R)) +
          (x ^ k * y ^ (m + 1 - k) * ((m + 1).choose k : R) +
            ∑ i ∈ Finset.Icc 1 (k - 1),
              x ^ (m + 1 - i) * y ^ (m + 1 - (m + 1 - i)) *
                ((m + 1).choose (m + 1 - i) : R)) =
        (∑ i ∈ Finset.Icc 1 (k - 1),
          (x ^ i * y ^ (m + 1 - i) * ((m + 1).choose i : R) +
            x ^ (m + 1 - i) * y ^ (m + 1 - (m + 1 - i)) *
              ((m + 1).choose (m + 1 - i) : R))) +
          x ^ k * y ^ (m + 1 - k) * ((m + 1).choose k : R) := by
      rw [Finset.sum_add_distrib]
      abel
    rw [hsum_combine]
    have hcongr :
        ∑ i ∈ Finset.Icc 1 (k - 1),
          (x ^ i * y ^ (m + 1 - i) * ((m + 1).choose i : R) +
            x ^ (m + 1 - i) * y ^ (m + 1 - (m + 1 - i)) *
              ((m + 1).choose (m + 1 - i) : R)) =
        ∑ i ∈ Finset.Icc 1 (k - 1),
          ((m + 1).choose i : R) * ((x * y) ^ i * symmetricPowerWeight x y (m + 1 - 2 * i)) := by
      refine Finset.sum_congr rfl fun i hi ↦ hpair i ?_
      rw [Finset.mem_Icc] at hi
      omega
    have hmid_k :
        x ^ k * y ^ (m + 1 - k) * ((m + 1).choose k : R) =
          ((m + 1).choose k : R) * ((x * y) ^ k * symmetricPowerWeight x y (m + 1 - 2 * k)) := by
      have hmk : m + 1 - k = k := by omega
      have hm2k : m + 1 - 2 * k = 0 := by omega
      rw [hmk, hm2k, symmetricPowerWeight_zero, mul_pow]
      ring
    have hrhs_split : Finset.Icc 1 k = Insert.insert k (Finset.Icc 1 (k - 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k ∉ Finset.Icc 1 (k - 1) := by
      rw [Finset.mem_Icc]
      omega
    rw [hcongr, hmid_k, hrhs_split, Finset.sum_insert hnotmem, add_comm]
  · have hdiv : (m + 1) / 2 = k := by omega
    have hsplit : Finset.Icc 1 m = Finset.Icc 1 k ∪ Finset.Icc (k + 1) m := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) m) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Icc] at hj1 hj2
      omega
    rw [hdiv, hsplit, Finset.sum_union hdisj]
    have href : Finset.Icc (k + 1) m = Finset.Icc ((m + 1) - k) ((m + 1) - 1) := by
      congr 1
      omega
    rw [href, sum_Icc_reflect (by omega) (by omega), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ hpair i ?_
    rw [Finset.mem_Icc] at hi
    omega

end SymmetricPowerWeight

section SignedPowerSumRecurrence

/-- The Waring–Dickson signed symmetric power-sum recurrence sequence `c_n(c₁, z)` in a ring `R`,
defined by `c_0 = -1` and, for `1 ≤ n`,
`c_n = (-1) ^ (n + 1) * c₁ ^ n - ∑ i ∈ Finset.Icc 1 (n / 2),`
`(n.choose i : R) * c_{n - 2 * i} * z ^ i`. -/
def signedPowerSumSeq {R : Type*} [Ring R] (c₁ z : R) : ℕ → R :=
  Nat.strongRec fun m ih ↦
    match m with
    | 0 => -1
    | m + 1 =>
        (-1) ^ (m + 2) * c₁ ^ (m + 1) -
          ∑ j ∈ Finset.range ((m + 1) / 2),
            ((m + 1).choose (j + 1) : R) * ih (m + 1 - 2 * (j + 1)) (by omega) * z ^ (j + 1)

/-- Definitional strong-recursion equation for `signedPowerSumSeq` in any ring `R`. -/
theorem signedPowerSumSeq_def {R : Type*} [Ring R] (c₁ z : R) (n : ℕ) :
    signedPowerSumSeq c₁ z n =
      Nat.strongRec (fun m ih ↦
        match m with
        | 0 => -1
        | m + 1 =>
            (-1) ^ (m + 2) * c₁ ^ (m + 1) -
              ∑ j ∈ Finset.range ((m + 1) / 2),
                ((m + 1).choose (j + 1) : R) *
                  ih (m + 1 - 2 * (j + 1)) (by omega) * z ^ (j + 1)) n :=
  rfl

/-- Initial value `signedPowerSumSeq c₁ z 0 = -1` in any ring `R`. -/
@[simp, grind =]
theorem signedPowerSumSeq_zero {R : Type*} [Ring R] (c₁ z : R) :
    signedPowerSumSeq c₁ z 0 = -1 := by
  rw [signedPowerSumSeq_def, Nat.strongRec_eq]

/-- Successor recurrence step for `signedPowerSumSeq c₁ z (n + 1)` in any ring `R`. -/
@[simp, grind =]
theorem signedPowerSumSeq_succ {R : Type*} [Ring R] (c₁ z : R) (n : ℕ) :
    signedPowerSumSeq c₁ z (n + 1) =
      (-1) ^ (n + 2) * c₁ ^ (n + 1) -
        ∑ j ∈ Finset.range ((n + 1) / 2),
          ((n + 1).choose (j + 1) : R) *
            signedPowerSumSeq c₁ z (n + 1 - 2 * (j + 1)) * z ^ (j + 1) := by
  rw [signedPowerSumSeq_def, Nat.strongRec_eq]
  rfl

/-- Defining recurrence for `signedPowerSumSeq` in any ring `R` for all `1 ≤ n`. -/
theorem signedPowerSumSeq_rec {R : Type*} [Ring R] (c₁ z : R) {n : ℕ} (hn : 1 ≤ n) :
    signedPowerSumSeq c₁ z n =
      (-1) ^ (n + 1) * c₁ ^ n -
        ∑ i ∈ Finset.Icc 1 (n / 2),
          (n.choose i : R) * signedPowerSumSeq c₁ z (n - 2 * i) * z ^ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [signedPowerSumSeq_succ]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ h
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    rfl

/-- Conditional characterization of `signedPowerSumSeq c₁ z n` across `n = 0` and `1 ≤ n`. -/
theorem signedPowerSumSeq_eq_ite {R : Type*} [Ring R] (c₁ z : R) (n : ℕ) :
    signedPowerSumSeq c₁ z n =
      if n = 0 then -1
      else (-1) ^ (n + 1) * c₁ ^ n -
        ∑ i ∈ Finset.Icc 1 (n / 2),
          (n.choose i : R) * signedPowerSumSeq c₁ z (n - 2 * i) * z ^ i := by
  split_ifs with hn
  · subst hn
    exact signedPowerSumSeq_zero c₁ z
  · exact signedPowerSumSeq_rec c₁ z (Nat.one_le_iff_ne_zero.mpr hn)

/-- First value of `signedPowerSumSeq`: `c_1(c₁, z) = c₁`. -/
theorem signedPowerSumSeq_one {R : Type*} [Ring R] (c₁ z : R) :
    signedPowerSumSeq c₁ z 1 = c₁ := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, signedPowerSumSeq_succ]
  simp

/-- Second value of `signedPowerSumSeq`: `c_2(c₁, z) = -c₁ ^ 2 + 2 * z`. -/
theorem signedPowerSumSeq_two {R : Type*} [Ring R] (c₁ z : R) :
    signedPowerSumSeq c₁ z 2 = -c₁ ^ 2 + 2 * z := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, signedPowerSumSeq_succ]
  norm_num

/-- Third value of `signedPowerSumSeq`: `c_3(c₁, z) = c₁ ^ 3 - 3 * c₁ * z`. -/
theorem signedPowerSumSeq_three {R : Type*} [Ring R] (c₁ z : R) :
    signedPowerSumSeq c₁ z 3 = c₁ ^ 3 - 3 * c₁ * z := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, signedPowerSumSeq_succ]
  norm_num

/-- Ring homomorphisms preserve `signedPowerSumSeq`. -/
@[simp, grind =]
theorem map_signedPowerSumSeq {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (c₁ z : R) (n : ℕ) :
    f (signedPowerSumSeq c₁ z n) = signedPowerSumSeq (f c₁) (f z) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · simp
    · simp only [signedPowerSumSeq_succ, map_sub, map_mul, map_pow, map_neg, map_one,
        map_sum, map_natCast]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [ih (m + 1 - 2 * (j + 1)) (by omega)]

private lemma signedPowerSumSeq_eq_neg_symmetricPowerWeight {R : Type*} [CommRing R] (x y : R)
    (n : ℕ) :
    signedPowerSumSeq (-(x + y)) (x * y) n = -symmetricPowerWeight x y n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · simp
    · rw [signedPowerSumSeq_rec (-(x + y)) (x * y) (by omega : 1 ≤ m + 1)]
      have hsign : (-1 : R) ^ (m + 2) * (-(x + y)) ^ (m + 1) = -(x + y) ^ (m + 1) := by
        rw [neg_eq_neg_one_mul (x + y), mul_pow, ← mul_assoc, ← pow_add]
        have hpow : (-1 : R) ^ ((m + 2) + (m + 1)) = -1 := by
          rw [show (m + 2) + (m + 1) = 2 * (m + 1) + 1 by omega, pow_add, pow_mul]
          simp
        rw [hpow]
        ring
      have hsum :
          ∑ i ∈ Finset.Icc 1 ((m + 1) / 2),
            ((m + 1).choose i : R) *
              signedPowerSumSeq (-(x + y)) (x * y) (m + 1 - 2 * i) * (x * y) ^ i =
          -∑ i ∈ Finset.Icc 1 ((m + 1) / 2),
            ((m + 1).choose i : R) * ((x * y) ^ i * symmetricPowerWeight x y (m + 1 - 2 * i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : m + 1 - 2 * i < m + 1 := by
          rw [Finset.mem_Icc] at hi
          omega
        rw [ih (m + 1 - 2 * i) hi_lt]
        ring
      rw [hsign, hsum, add_pow_eq_add_pow_add_sum_symmetricPowerWeight x y (by omega : 1 ≤ m + 1),
        symmetricPowerWeight_succ]
      ring

/-- **Waring–Dickson Root-Power Formula**: in any commutative ring `R`, for all `x, y : R` and
every integer `1 ≤ n`, `signedPowerSumSeq (-(x + y)) (x * y) n = -(x ^ n + y ^ n)`. -/
theorem signedPowerSumSeq_neg_add_mul {R : Type*} [CommRing R] (x y : R) {n : ℕ} (hn : 1 ≤ n) :
    signedPowerSumSeq (-(x + y)) (x * y) n = -(x ^ n + y ^ n) := by
  rw [signedPowerSumSeq_eq_neg_symmetricPowerWeight, symmetricPowerWeight_of_one_le x y hn]

/-- **Waring–Dickson Root-Power Formula** (unit specialization): in any commutative ring `R`, for
every unit `u : Rˣ`, element `z : R`, and integer `1 ≤ n`,
`signedPowerSumSeq (-((u : R) + z * ↑u⁻¹)) z n = -((u : R) ^ n + (z * ↑u⁻¹) ^ n)`. -/
theorem signedPowerSumSeq_neg_add_mul_units_inv {R : Type*} [CommRing R] (u : Rˣ) (z : R)
    {n : ℕ} (hn : 1 ≤ n) :
    signedPowerSumSeq (-((u : R) + z * ↑u⁻¹)) z n = -((u : R) ^ n + (z * ↑u⁻¹) ^ n) := by
  have h := signedPowerSumSeq_neg_add_mul (u : R) (z * ↑u⁻¹) hn
  have hmul : (u : R) * (z * ↑u⁻¹) = z := by
    rw [← mul_assoc, mul_comm (u : R) z, mul_assoc, u.mul_inv, mul_one]
  rwa [hmul] at h

/-- **Waring–Dickson Root-Power Formula** (field specialization): in any field `K`, for all
`x, z : K` with `x ≠ 0` and every integer `1 ≤ n`,
`signedPowerSumSeq (-(x + z / x)) z n = -(x ^ n + (z / x) ^ n)`. -/
theorem signedPowerSumSeq_neg_add_div {K : Type*} [Field K] {x : K} (hx : x ≠ 0) (z : K)
    {n : ℕ} (hn : 1 ≤ n) :
    signedPowerSumSeq (-(x + z / x)) z n = -(x ^ n + (z / x) ^ n) := by
  have h := signedPowerSumSeq_neg_add_mul x (z / x) hn
  rwa [mul_div_cancel₀ z hx] at h

end SignedPowerSumRecurrence

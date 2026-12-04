module

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Hyperbolic Generating Series, Euler and Bernoulli Recurrences, and Negative Zeta Values

This module develops formal exponential generating power series and convergent real hyperbolic
Taylor series for the classical Euler numbers and rescaled even Bernoulli numbers, derives the even
Euler and rescaled Bernoulli binomial recurrences over commutative $\mathbb{Q}$-algebras, and
records the real and complex special values of `riemannZeta` at nonpositive integers, following:
* formal power series `PowerSeries.euler`, `PowerSeries.cosh`, `PowerSeries.sinh`, and
  `PowerSeries.rescaledBernoulli` in $R\llbracket X \rrbracket$, with $\cosh(X)\mathcal{E}(X) = 1$
  and $\cosh(X)\mathcal{B}_{\mathrm{resc}}(X) = -\sinh(X)$;
* even Euler and rescaled Bernoulli factorial and binomial recurrences over $\mathbb{Q}$ and $R$;
* real hyperbolic Bernoulli identities, factorial bounds $|E_n| \le n!$ and $|B_{2m}| \le
  (2m)! / (2\pi)^{2m-1}$, convergent Taylor series for $1 / \cosh x$ and $-\tanh x$, and real and
  complex values of `riemannZeta` at $-k$ and $-1 - 2m$.

## Main declarations

- `PowerSeries.euler`, `PowerSeries.cosh`, `PowerSeries.sinh`, `PowerSeries.rescaledBernoulli`,
  `PowerSeries.cosh_mul_euler`, `PowerSeries.cosh_mul_rescaledBernoulli`: formal generating series
- `sum_choose_two_mul_eulerNumber`, `Bernoulli.one_add_sum_bernoulli_four_sub_sixteen_factorial`,
  `Bernoulli.one_add_sum_choose_bernoulli_four_sub_sixteen`: Euler and Bernoulli recurrences
- `Real.exp_bernoulli_combination_eq_neg_tanh`,
  `Real.cosh_mul_exp_bernoulli_combination_eq_neg_sinh`, `hasSum_eulerNumber_div_factorial`,
  `Bernoulli.hasSum_rescaled_bernoulli_div_factorial`: real hyperbolic series and bounds
- `riemannZeta_neg_nat_im`, `riemannZeta_neg_nat_re`, `riemannZeta_neg_two_mul_sub_one`,
  `riemannZeta_neg_two_mul_sub_one_re`: negative-integer values of `riemannZeta`
-/

@[expose] public section

private lemma choose_cast_eq_factorial_div {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (h : k ≤ n) :
    (n.choose k : K) =
      (Nat.factorial n : K) / ((Nat.factorial k : K) * (Nat.factorial (n - k) : K)) := by
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

section FormalHyperbolicSeries

open Finset Nat

namespace PowerSeries

section SingleRing

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Exponential generating power series $\sum_{n=0}^\infty \frac{E_n}{n!} X^n$ of Euler numbers. -/
noncomputable def euler : PowerSeries R :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (eulerNumber n / (n ! : ℚ))

/-- Definitional formula for `PowerSeries.euler`. -/
theorem euler_def : PowerSeries.euler R =
    PowerSeries.mk fun n ↦ algebraMap ℚ R (eulerNumber n / (n ! : ℚ)) := rfl

/-- Extracting the $n$-th coefficient of `PowerSeries.euler R` yields $E_n / n!$ in $R$. -/
@[simp, grind =] theorem coeff_euler (n : ℕ) :
    coeff n (PowerSeries.euler R) = algebraMap ℚ R (eulerNumber n / (n ! : ℚ)) := coeff_mk _ _

/-- Constant term of `PowerSeries.euler R`: $[X^0] \mathcal{E}(X) = 1$. -/
@[simp, grind =] theorem constantCoeff_euler : constantCoeff (PowerSeries.euler R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_euler, eulerNumber_zero, factorial_zero,
    Nat.cast_one, div_one, map_one]

/-- Every odd-degree coefficient of `PowerSeries.euler R` vanishes. -/
theorem coeff_euler_two_mul_add_one (m : ℕ) : coeff (2 * m + 1) (PowerSeries.euler R) = 0 := by
  rw [coeff_euler, eulerNumber_two_mul_add_one, zero_div, map_zero]

/-- Formal hyperbolic cosine power series $\cosh(X) = \frac{1}{2}(\exp(X) + \exp(-X))$. -/
noncomputable def cosh : PowerSeries R :=
  PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
    (PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R))

/-- Definitional formula for `PowerSeries.cosh`. -/
theorem cosh_def : PowerSeries.cosh R = PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
    (PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R)) := rfl

/-- Coefficient formula for `PowerSeries.cosh R`: $1 / n!$ for even $n$, and $0$ for odd $n$. -/
@[simp, grind =] theorem coeff_cosh (n : ℕ) :
    coeff n (PowerSeries.cosh R) = if Even n then algebraMap ℚ R (1 / (n ! : ℚ)) else 0 := by
  rw [cosh_def, coeff_C_mul, map_add, coeff_exp, evalNegHom, coeff_rescale, coeff_exp]
  rcases Nat.even_or_odd n with heven | hodd
  · rw [ite_eq_left heven, heven.neg_one_pow, one_mul, ← two_mul, ← map_ofNat (algebraMap ℚ R) 2,
      ← map_mul, ← map_mul]; congr 1; ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), hodd.neg_one_pow, neg_one_mul,
      add_neg_cancel, mul_zero]

/-- Constant term of `PowerSeries.cosh R`: $[X^0] \cosh(X) = 1$. -/
@[simp, grind =] theorem constantCoeff_cosh : constantCoeff (PowerSeries.cosh R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_cosh]; simp

/-- Even-degree coefficient of `PowerSeries.cosh R`: $[X^{2j}] \cosh(X) = \frac{1}{(2j)!}$. -/
theorem coeff_cosh_two_mul (j : ℕ) :
    coeff (2 * j) (PowerSeries.cosh R) = algebraMap ℚ R (1 / ((2 * j)! : ℚ)) := by
  rw [coeff_cosh, ite_eq_left (even_two_mul j)]

/-- Odd-degree coefficient of `PowerSeries.cosh R`: $[X^{2j+1}] \cosh(X) = 0$. -/
theorem coeff_cosh_two_mul_add_one (j : ℕ) : coeff (2 * j + 1) (PowerSeries.cosh R) = 0 := by
  rw [coeff_cosh, ite_eq_right (Nat.not_even_two_mul_add_one j)]

/-- Formal hyperbolic sine power series $\sinh(X) = \frac{1}{2}(\exp(X) - \exp(-X))$. -/
noncomputable def sinh : PowerSeries R :=
  PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
    (PowerSeries.exp R - PowerSeries.evalNegHom (PowerSeries.exp R))

/-- Definitional formula for `PowerSeries.sinh`. -/
theorem sinh_def : PowerSeries.sinh R = PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
    (PowerSeries.exp R - PowerSeries.evalNegHom (PowerSeries.exp R)) := rfl

/-- Coefficient formula for `PowerSeries.sinh R`: $1 / n!$ for odd $n$, and $0$ for even $n$. -/
@[simp, grind =] theorem coeff_sinh (n : ℕ) :
    coeff n (PowerSeries.sinh R) = if Odd n then algebraMap ℚ R (1 / (n ! : ℚ)) else 0 := by
  rw [sinh_def, coeff_C_mul, map_sub, coeff_exp, evalNegHom, coeff_rescale, coeff_exp]
  rcases Nat.even_or_odd n with heven | hodd
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr heven), heven.neg_one_pow, one_mul, sub_self,
      mul_zero]
  · rw [ite_eq_left hodd, hodd.neg_one_pow, neg_one_mul, sub_neg_eq_add, ← two_mul,
      ← map_ofNat (algebraMap ℚ R) 2, ← map_mul, ← map_mul]; congr 1; ring

/-- Constant term of `PowerSeries.sinh R`: $[X^0] \sinh(X) = 0$. -/
@[simp, grind =] theorem constantCoeff_sinh : constantCoeff (PowerSeries.sinh R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_sinh]; simp

/-- Even-degree coefficient of `PowerSeries.sinh R`: $[X^{2j}] \sinh(X) = 0$. -/
theorem coeff_sinh_two_mul (j : ℕ) : coeff (2 * j) (PowerSeries.sinh R) = 0 := by
  rw [coeff_sinh, ite_eq_right (Nat.not_odd_iff_even.mpr (even_two_mul j))]

/-- Odd-degree coefficient of `PowerSeries.sinh R`: $[X^{2j+1}] \sinh(X) = \frac{1}{(2j+1)!}$. -/
theorem coeff_sinh_two_mul_add_one (j : ℕ) :
    coeff (2 * j + 1) (PowerSeries.sinh R) = algebraMap ℚ R (1 / ((2 * j + 1)! : ℚ)) := by
  rw [coeff_sinh, ite_eq_left (odd_two_mul_add_one j)]

/-- Rescaled even-Bernoulli odd power series
$\sum_{m=0}^\infty \frac{B_{2m+2}(4^{m+1} - 16^{m+1})}{(2m+2)!} X^{2m+1}$. -/
noncomputable def rescaledBernoulli : PowerSeries R :=
  PowerSeries.mk fun n ↦ if Odd n then algebraMap ℚ R
    (_root_.bernoulli (n + 1) * ((4 : ℚ) ^ (n / 2 + 1) - (16 : ℚ) ^ (n / 2 + 1)) / ((n + 1)! : ℚ))
  else 0

/-- Definitional formula for `PowerSeries.rescaledBernoulli`. -/
theorem rescaledBernoulli_def :
    PowerSeries.rescaledBernoulli R = PowerSeries.mk fun n ↦ if Odd n then algebraMap ℚ R
      (_root_.bernoulli (n + 1) * ((4 : ℚ) ^ (n / 2 + 1) - (16 : ℚ) ^ (n / 2 + 1)) /
        ((n + 1)! : ℚ)) else 0 := rfl

/-- Extracting the $n$-th coefficient of `PowerSeries.rescaledBernoulli R`. -/
@[simp, grind =] theorem coeff_rescaledBernoulli (n : ℕ) :
    coeff n (PowerSeries.rescaledBernoulli R) = if Odd n then algebraMap ℚ R
      (_root_.bernoulli (n + 1) * ((4 : ℚ) ^ (n / 2 + 1) - (16 : ℚ) ^ (n / 2 + 1)) /
        ((n + 1)! : ℚ)) else 0 := coeff_mk _ _

/-- Constant term of `PowerSeries.rescaledBernoulli R` vanishes. -/
@[simp, grind =] theorem constantCoeff_rescaledBernoulli :
    constantCoeff (PowerSeries.rescaledBernoulli R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_rescaledBernoulli]; simp

/-- Even-degree coefficient of `PowerSeries.rescaledBernoulli R` vanishes. -/
theorem coeff_rescaledBernoulli_two_mul (m : ℕ) :
    coeff (2 * m) (PowerSeries.rescaledBernoulli R) = 0 := by
  rw [coeff_rescaledBernoulli, ite_eq_right (Nat.not_odd_iff_even.mpr (even_two_mul m))]

/-- Odd-degree coefficient of `PowerSeries.rescaledBernoulli R`:
$[X^{2m+1}] \mathcal{B}_{\mathrm{resc}}(X) = \frac{B_{2m+2}(4^{m+1} - 16^{m+1})}{(2m+2)!}$. -/
theorem coeff_rescaledBernoulli_two_mul_add_one (m : ℕ) :
    coeff (2 * m + 1) (PowerSeries.rescaledBernoulli R) = algebraMap ℚ R
      (_root_.bernoulli (2 * m + 2) * ((4 : ℚ) ^ (m + 1) - (16 : ℚ) ^ (m + 1)) /
        ((2 * m + 2)! : ℚ)) := by
  rw [coeff_rescaledBernoulli, ite_eq_left (odd_two_mul_add_one m),
    (by omega : (2 * m + 1) / 2 = m)]

end SingleRing

section Functoriality

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (f : R →+* S)

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `PowerSeries.euler`. -/
@[simp, grind =] theorem map_euler :
    PowerSeries.map f (PowerSeries.euler R) = PowerSeries.euler S := by
  ext n; simp only [coeff_map, coeff_euler, RingHom.map_rat_algebraMap]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `PowerSeries.cosh`. -/
@[simp, grind =] theorem map_cosh :
    PowerSeries.map f (PowerSeries.cosh R) = PowerSeries.cosh S := by
  ext n; rw [coeff_map, coeff_cosh, coeff_cosh]; split_ifs <;> simp [RingHom.map_rat_algebraMap]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `PowerSeries.sinh`. -/
@[simp, grind =] theorem map_sinh :
    PowerSeries.map f (PowerSeries.sinh R) = PowerSeries.sinh S := by
  ext n; rw [coeff_map, coeff_sinh, coeff_sinh]; split_ifs <;> simp [RingHom.map_rat_algebraMap]

/-- Ring homomorphisms of $\mathbb{Q}$-algebras preserve `PowerSeries.rescaledBernoulli`. -/
@[simp, grind =] theorem map_rescaledBernoulli :
    PowerSeries.map f (PowerSeries.rescaledBernoulli R) = PowerSeries.rescaledBernoulli S := by
  ext n; rw [coeff_map, coeff_rescaledBernoulli, coeff_rescaledBernoulli]
  split_ifs <;> simp [RingHom.map_rat_algebraMap]

end Functoriality

private lemma sum_choose_eulerNumber_signed (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℚ) * eulerNumber k * (1 ^ (n - k) + (-1 : ℚ) ^ (n - k)) =
      if n = 0 then 2 else 0 := by
  have h1 := Polynomial.aeval_euler_add (R := ℚ) n (1 / 2) (1 / 2)
  have h2 := Polynomial.aeval_euler_add (R := ℚ) n (1 / 2) (-1 / 2)
  simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at h1 h2
  rw [(by ring : (1 / 2 : ℚ) + 1 / 2 = 1)] at h1; rw [(by ring : (1 / 2 : ℚ) + -1 / 2 = 0)] at h2
  have hsum : (Polynomial.euler n).eval 1 + (Polynomial.euler n).eval 0 = 2 * (0 : ℚ) ^ n := by
    simpa using Polynomial.aeval_euler_add_one_add (R := ℚ) n (0 : ℚ)
  have hlhs := congr_arg ((2 : ℚ) ^ n * ·) (hsum.symm.trans (congr_arg₂ (· + ·) h1 h2))
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] at hlhs
  have hterm : ∀ k ∈ range (n + 1),
      (2 : ℚ) ^ n * ((n.choose k : ℚ) * (Polynomial.euler k).eval (1 / 2) * (1 / 2 : ℚ) ^ (n - k)) +
        (2 : ℚ) ^ n *
          ((n.choose k : ℚ) * (Polynomial.euler k).eval (1 / 2) * (-1 / 2 : ℚ) ^ (n - k)) =
      (n.choose k : ℚ) * eulerNumber k * (1 ^ (n - k) + (-1 : ℚ) ^ (n - k)) := by
    intro k hk
    have hkn : k ≤ n := mem_range_succ_iff.mp hk
    have hpow1 : (2 : ℚ) ^ (n - k) * (1 / 2 : ℚ) ^ (n - k) = 1 ^ (n - k) := by
      rw [← mul_pow]; norm_num
    have hpow2 : (2 : ℚ) ^ (n - k) * (-1 / 2 : ℚ) ^ (n - k) = (-1 : ℚ) ^ (n - k) := by
      rw [← mul_pow]; norm_num
    rw [eulerNumber_def, show (2 : ℚ) ^ n = (2 : ℚ) ^ k * (2 : ℚ) ^ (n - k) by
      rw [← pow_add, Nat.add_sub_of_le hkn]]
    linear_combination
      (n.choose k : ℚ) * ((2 : ℚ) ^ k * (Polynomial.euler k).eval (1 / 2)) * hpow1 +
      (n.choose k : ℚ) * ((2 : ℚ) ^ k * (Polynomial.euler k).eval (1 / 2)) * hpow2
  rw [sum_congr rfl hterm] at hlhs; rw [← hlhs]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, zero_pow hn]

/-- Reciprocal formal power series identity for Euler numbers:
$\cosh(X) \sum_{n=0}^\infty \frac{E_n}{n!} X^n = 1$ in $R\llbracket X \rrbracket$. -/
theorem cosh_mul_euler (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.cosh R * PowerSeries.euler R = 1 := by
  suffices hQ : PowerSeries.cosh ℚ * PowerSeries.euler ℚ = 1 by
    simpa only [map_mul, map_cosh, map_euler, map_one] using
      congr_arg (PowerSeries.map (algebraMap ℚ R)) hQ
  ext n; rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one]
  have hsum : (∑ m ∈ range (n + 1),
      coeff m (PowerSeries.cosh ℚ) * coeff (n - m) (PowerSeries.euler ℚ)) =
      (1 / (2 * (n ! : ℚ))) * ∑ k ∈ range (n + 1),
        (n.choose k : ℚ) * eulerNumber k * (1 ^ (n - k) + (-1 : ℚ) ^ (n - k)) := by
    have hsymm : (∑ m ∈ range (n + 1),
        coeff m (PowerSeries.cosh ℚ) * coeff (n - m) (PowerSeries.euler ℚ)) =
        ∑ k ∈ range (n + 1),
          coeff (n - k) (PowerSeries.cosh ℚ) * coeff k (PowerSeries.euler ℚ) := by
      rw [← sum_range_reflect]
      exact sum_congr rfl fun k hk ↦ by
        rw [Nat.add_sub_cancel, Nat.sub_sub_self (mem_range_succ_iff.mp hk)]
    rw [hsymm, Finset.mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := mem_range_succ_iff.mp hk
    rw [cosh_def, coeff_C_mul, map_add, coeff_exp, evalNegHom, coeff_rescale, coeff_exp,
      coeff_euler]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, one_pow]
    rw [choose_cast_eq_factorial_div hkn]
    field_simp [show (n ! : ℚ) ≠ 0 from mod_cast factorial_ne_zero n,
      show (k ! : ℚ) ≠ 0 from mod_cast factorial_ne_zero k,
      show ((n - k)! : ℚ) ≠ 0 from mod_cast factorial_ne_zero (n - k)]
  rw [hsum, sum_choose_eulerNumber_signed]
  rcases eq_or_ne n 0 with rfl | hn <;> simp [*]

/-- Commuted reciprocal formal power series identity for Euler numbers:
$\bigl(\sum_{n=0}^\infty \frac{E_n}{n!} X^n\bigr) \cosh(X) = 1$ in $R\llbracket X \rrbracket$. -/
theorem euler_mul_cosh (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.euler R * PowerSeries.cosh R = 1 := by rw [mul_comm, cosh_mul_euler]

/-- In $R\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra $R$,
$2 X \mathcal{B}_{\mathrm{resc}}(X) = B(2X) + B(-2X) - B(4X) - B(-4X)$. -/
theorem two_mul_X_mul_rescaledBernoulli (R : Type*) [CommRing R] [Algebra ℚ R] :
    2 * X * PowerSeries.rescaledBernoulli R =
      rescale (2 : R) (bernoulliPowerSeries R) + rescale (-2 : R) (bernoulliPowerSeries R) -
        rescale (4 : R) (bernoulliPowerSeries R) - rescale (-4 : R) (bernoulliPowerSeries R) := by
  suffices hQ : 2 * X * PowerSeries.rescaledBernoulli ℚ =
      rescale (2 : ℚ) (bernoulliPowerSeries ℚ) + rescale (-2 : ℚ) (bernoulliPowerSeries ℚ) -
        rescale (4 : ℚ) (bernoulliPowerSeries ℚ) - rescale (-4 : ℚ) (bernoulliPowerSeries ℚ) by
    have hres : ∀ c : ℚ, PowerSeries.map (algebraMap ℚ R) (rescale c (bernoulliPowerSeries ℚ)) =
        rescale (algebraMap ℚ R c) (bernoulliPowerSeries R) := fun c ↦ by
      ext n; simp only [coeff_map, coeff_rescale, bernoulliPowerSeries, coeff_mk,
        Algebra.algebraMap_self, RingHom.id_apply, map_mul, map_pow]
    simpa only [map_mul, map_add, map_sub, map_ofNat, map_X, map_rescaledBernoulli, hres,
      map_neg] using congr_arg (PowerSeries.map (algebraMap ℚ R)) hQ
  ext n; cases n with
  | zero =>
    simp only [map_sub, map_add, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, mul_zero, zero_mul]; ring
  | succ n =>
    rw [mul_assoc, ← map_ofNat C 2, coeff_C_mul, coeff_succ_X_mul]
    simp only [map_sub, map_add, coeff_rescale, bernoulliPowerSeries, coeff_mk,
      Algebra.algebraMap_self, RingHom.id_apply]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [(by omega : m + m = 2 * m), coeff_rescaledBernoulli_two_mul, mul_zero]
      rcases eq_or_ne m 0 with rfl | hm0
      · norm_num [_root_.bernoulli_one]
      · simp [bernoulli_eq_zero_of_odd (odd_two_mul_add_one m) (by omega : 1 < 2 * m + 1)]
    · rw [coeff_rescaledBernoulli_two_mul_add_one]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      have hp2 : (-2 : ℚ) ^ (2 * (m + 1)) = (4 : ℚ) ^ (m + 1) := by rw [pow_mul, neg_sq]; norm_num
      have hp4 : (-4 : ℚ) ^ (2 * (m + 1)) = (16 : ℚ) ^ (m + 1) := by rw [pow_mul, neg_sq]; norm_num
      have h4 : (2 : ℚ) ^ (2 * (m + 1)) = (4 : ℚ) ^ (m + 1) := by rw [pow_mul]; norm_num
      have h16 : (4 : ℚ) ^ (2 * (m + 1)) = (16 : ℚ) ^ (m + 1) := by rw [pow_mul]; norm_num
      rw [(by omega : 2 * m + 1 + 1 = 2 * (m + 1)), hp2, hp4, h4, h16]; ring

/-- Formal hyperbolic generating identity:
$\cosh(X) \mathcal{B}_{\mathrm{resc}}(X) = -\sinh(X)$ in $R\llbracket X \rrbracket$. -/
theorem cosh_mul_rescaledBernoulli (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.cosh R * PowerSeries.rescaledBernoulli R = -PowerSeries.sinh R := by
  suffices hQ : PowerSeries.cosh ℚ * PowerSeries.rescaledBernoulli ℚ = -PowerSeries.sinh ℚ by
    simpa only [map_mul, map_neg, map_cosh, map_rescaledBernoulli, map_sinh] using
      congr_arg (PowerSeries.map (algebraMap ℚ R)) hQ
  set E := PowerSeries.exp ℚ; set Em := PowerSeries.evalNegHom E
  have hunit : E * Em = 1 := PowerSeries.exp_mul_exp_neg_eq_one
  have hE2 : rescale (2 : ℚ) E = E ^ 2 := (PowerSeries.exp_pow_eq_rescale_exp 2).symm
  have hE4 : rescale (4 : ℚ) E = E ^ 4 := (PowerSeries.exp_pow_eq_rescale_exp 4).symm
  have hEm2 : rescale (-2 : ℚ) E = Em ^ 2 := by
    have h := PowerSeries.exp_mul_exp_eq_exp_add (-1 : ℚ) (-1 : ℚ)
    norm_num at h; rw [← h, sq]; rfl
  have hEm4 : rescale (-4 : ℚ) E = Em ^ 4 := by
    have h := PowerSeries.exp_mul_exp_eq_exp_add (-2 : ℚ) (-2 : ℚ)
    norm_num at h; rw [← h, hEm2]; ring
  have hb : ∀ c : ℚ, rescale c (bernoulliPowerSeries ℚ) * (rescale c E - 1) = C c * X := fun c ↦ by
    simpa only [map_mul, map_sub, map_one, rescale_X] using
      congr_arg (rescale c) (bernoulliPowerSeries_mul_exp_sub_one ℚ)
  have hb2 := hb 2; have hbm2 := hb (-2); have hb4 := hb 4; have hbm4 := hb (-4)
  rw [hE2] at hb2; rw [hEm2] at hbm2; rw [hE4] at hb4; rw [hEm4] at hbm4
  have hbm2' :
      rescale (-2 : ℚ) (bernoulliPowerSeries ℚ) * (1 - E ^ 2) = C (-2 : ℚ) * X * E ^ 2 := by
    linear_combination E ^ 2 * hbm2 -
      rescale (-2 : ℚ) (bernoulliPowerSeries ℚ) * (E * Em + 1) * hunit
  have hbm4' :
      rescale (-4 : ℚ) (bernoulliPowerSeries ℚ) * (1 - E ^ 4) = C (-4 : ℚ) * X * E ^ 4 := by
    linear_combination E ^ 4 * hbm4 -
      rescale (-4 : ℚ) (bernoulliPowerSeries ℚ) * ((E * Em) ^ 2 + 1) * (E * Em + 1) * hunit
  have hcomb : 2 * X * PowerSeries.rescaledBernoulli ℚ * (E ^ 4 - 1) =
      X * (-2 * (E ^ 2 - 1) ^ 2) := by
    rw [two_mul_X_mul_rescaledBernoulli ℚ]
    simp only [map_neg, map_ofNat] at hb2 hbm2' hb4 hbm4'
    linear_combination (E ^ 2 + 1) * hb2 - (E ^ 2 + 1) * hbm2' - hb4 + hbm4'
  have hcosh_sinh : PowerSeries.cosh ℚ * (E ^ 2 - 1) = PowerSeries.sinh ℚ * (E ^ 2 + 1) := by
    rw [cosh_def, sinh_def, show PowerSeries.exp ℚ = E from rfl,
      show PowerSeries.evalNegHom E = Em from rfl]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    linear_combination C (1 / 2 : ℚ) * 2 * E * hunit
  have hprod : X * (2 * (PowerSeries.cosh ℚ * PowerSeries.rescaledBernoulli ℚ +
      PowerSeries.sinh ℚ) * (E ^ 4 - 1)) = 0 := by
    have hfac : E ^ 4 - 1 = (E ^ 2 - 1) * (E ^ 2 + 1) := by ring
    linear_combination PowerSeries.cosh ℚ * hcomb - 2 * X * (E ^ 2 - 1) * hcosh_sinh +
      2 * X * PowerSeries.sinh ℚ * hfac
  set U := PowerSeries.mk (fun n ↦ (4 : ℚ) ^ (n + 1) / ((n + 1)! : ℚ))
  have he4 : E ^ 4 - 1 = X * U := by
    rw [← hE4]; ext n; cases n with
    | zero =>
      simp only [map_sub, map_one, coeff_rescale, pow_zero, one_mul,
        coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul, E, constantCoeff_exp,
        sub_self]
    | succ n =>
      rw [coeff_succ_X_mul, coeff_mk, map_sub, coeff_rescale, coeff_exp]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, coeff_one, Nat.succ_ne_zero,
        ↓reduceIte, sub_zero, div_eq_mul_inv, one_mul]
  have hU_unit : IsUnit U := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff, coeff_mk]; norm_num
  have hcancelX : ∀ {f : PowerSeries ℚ}, X * f = 0 → f = 0 := fun {f} hf ↦ by
    ext n; simpa only [coeff_succ_X_mul, map_zero] using congr_arg (coeff (n + 1)) hf
  rw [he4] at hprod
  have hprod1 : X * (X * (2 *
      (PowerSeries.cosh ℚ * PowerSeries.rescaledBernoulli ℚ + PowerSeries.sinh ℚ) * U)) = 0 := by
    linear_combination hprod
  have hprod3 := hU_unit.mul_left_eq_zero.mp (hcancelX (hcancelX hprod1))
  have h2 : C (1 / 2 : ℚ) * (2 : PowerSeries ℚ) = 1 := by rw [← map_ofNat C 2, ← map_mul]; norm_num
  exact eq_neg_of_add_eq_zero_left (by
    linear_combination C (1 / 2 : ℚ) * hprod3 -
      (PowerSeries.cosh ℚ * PowerSeries.rescaledBernoulli ℚ + PowerSeries.sinh ℚ) * h2)

end PowerSeries

end FormalHyperbolicSeries

section BinomialRecurrences

open Finset Nat PowerSeries

private lemma sum_range_two_mul_add_one_eq_of_odd_zero {M : Type*} [AddCommMonoid M]
    (g : ℕ → M) (hodd : ∀ m : ℕ, g (2 * m + 1) = 0) (j : ℕ) :
    (∑ k ∈ range (2 * j + 1), g k) = ∑ m ∈ range (j + 1), g (2 * m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [(by omega : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1), sum_range_succ _ (2 * j + 1 + 1),
      sum_range_succ _ (2 * j + 1), hodd j, add_zero, ih,
      (by omega : 2 * j + 1 + 1 = 2 * (j + 1)), sum_range_succ _ (j + 1)]

/-- Even-index binomial recurrence for Euler numbers in $\mathbb{Q}$:
$\sum_{m=0}^j \binom{2j}{2m} E_{2m} = \delta_{j,0}$. -/
theorem sum_choose_two_mul_eulerNumber_rat (j : ℕ) :
    (∑ m ∈ range (j + 1), ((2 * j).choose (2 * m) : ℚ) * eulerNumber (2 * m)) =
      if j = 0 then 1 else 0 := by
  have hc := congr_arg (coeff (2 * j)) (PowerSeries.euler_mul_cosh ℚ)
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one,
    sum_range_two_mul_add_one_eq_of_odd_zero
      (fun k ↦ coeff k (PowerSeries.euler ℚ) * coeff (2 * j - k) (PowerSeries.cosh ℚ))
      (fun m ↦ by rw [PowerSeries.coeff_euler_two_mul_add_one, zero_mul]) j] at hc
  have hmul := congr_arg (((2 * j)! : ℚ) * ·) hc; rw [Finset.mul_sum] at hmul
  have hterm : ∀ m ∈ range (j + 1),
      ((2 * j)! : ℚ) *
        (coeff (2 * m) (PowerSeries.euler ℚ) * coeff (2 * j - 2 * m) (PowerSeries.cosh ℚ)) =
      ((2 * j).choose (2 * m) : ℚ) * eulerNumber (2 * m) := by
    intro m hm
    have hmj : m ≤ j := mem_range_succ_iff.mp hm
    have h2mj : 2 * m ≤ 2 * j := by omega
    rw [PowerSeries.coeff_euler, (by omega : 2 * j - 2 * m = 2 * (j - m)),
      PowerSeries.coeff_cosh_two_mul, (by omega : 2 * (j - m) = 2 * j - 2 * m)]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [choose_cast_eq_factorial_div h2mj]
    field_simp [show ((2 * m)! : ℚ) ≠ 0 from mod_cast factorial_ne_zero (2 * m),
      show ((2 * j - 2 * m)! : ℚ) ≠ 0 from mod_cast factorial_ne_zero (2 * j - 2 * m)]
  rw [sum_congr rfl hterm] at hmul; rw [hmul]
  rcases eq_or_ne j 0 with rfl | hj <;> simp [*]

/-- Even-index binomial recurrence for Euler numbers over a commutative $\mathbb{Q}$-algebra $R$:
$\sum_{m=0}^j \binom{2j}{2m} E_{2m} = \delta_{j,0}$. -/
theorem sum_choose_two_mul_eulerNumber {R : Type*} [CommRing R] [Algebra ℚ R] (j : ℕ) :
    (∑ m ∈ range (j + 1), ((2 * j).choose (2 * m) : R) * algebraMap ℚ R (eulerNumber (2 * m))) =
      if j = 0 then 1 else 0 := by
  have h := congr_arg (algebraMap ℚ R) (sum_choose_two_mul_eulerNumber_rat j)
  rw [map_sum] at h; simp only [map_mul, map_natCast] at h; rw [h]; split_ifs <;> simp

/-- For $j \ne 0$ and any commutative $\mathbb{Q}$-algebra $R$,
$\sum_{m=0}^j \binom{2j}{2m} E_{2m} = 0$. -/
theorem sum_choose_two_mul_eulerNumber_eq_zero {R : Type*} [CommRing R] [Algebra ℚ R] {j : ℕ}
    (hj : j ≠ 0) : (∑ m ∈ range (j + 1),
      ((2 * j).choose (2 * m) : R) * algebraMap ℚ R (eulerNumber (2 * m))) = 0 := by
  rw [sum_choose_two_mul_eulerNumber, ite_eq_right hj]

/-- Separated-$m=0$ Euler-number recurrence over $R$ for $j \ge 1$:
$1 + \sum_{m=1}^j \binom{2j}{2m} E_{2m} = 0$. -/
theorem one_add_sum_Icc_choose_two_mul_eulerNumber {R : Type*} [CommRing R] [Algebra ℚ R] {j : ℕ}
    (hj : 1 ≤ j) : 1 + (∑ m ∈ Icc 1 j,
      ((2 * j).choose (2 * m) : R) * algebraMap ℚ R (eulerNumber (2 * m))) = 0 := by
  have h := sum_choose_two_mul_eulerNumber_eq_zero (R := R) (Nat.one_le_iff_ne_zero.mp hj)
  have hrange : range (j + 1) = insert 0 (Icc 1 j) := by
    ext m; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hrange, sum_insert (by simp)] at h; simpa using h

namespace Bernoulli

private lemma sum_range_two_mul_add_two_eq_of_even_zero {M : Type*} [AddCommMonoid M]
    (g : ℕ → M) (heven : ∀ m : ℕ, g (2 * m) = 0) (j : ℕ) :
    (∑ k ∈ range (2 * j + 2), g k) = ∑ m ∈ range (j + 1), g (2 * m + 1) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero, zero_add, sum_range_succ, sum_range_one, sum_range_one, heven 0, zero_add]
  | succ j ih =>
    rw [(by omega : 2 * (j + 1) + 2 = (2 * j + 2) + 1 + 1), sum_range_succ _ (2 * j + 2 + 1),
      sum_range_succ _ (2 * j + 2), ih, (by omega : 2 * j + 2 = 2 * (j + 1)), heven (j + 1),
      add_zero, sum_range_succ _ (j + 1)]

/-- Factorial-form rescaled Bernoulli recurrence in $\mathbb{Q}$:
$1 + \sum_{m=0}^j \frac{B_{2m+2}(4^{m+1} - 16^{m+1})(2j+1)!}{(2j - 2m)!(2m + 2)!} = 0$. -/
theorem one_add_sum_bernoulli_four_sub_sixteen_factorial_rat (j : ℕ) :
    1 + (∑ m ∈ range (j + 1),
      _root_.bernoulli (2 * m + 2) * ((4 : ℚ) ^ (m + 1) - (16 : ℚ) ^ (m + 1)) *
        ((2 * j + 1)! : ℚ) / (((2 * j - 2 * m)! : ℚ) * ((2 * m + 2)! : ℚ))) = 0 := by
  have hc := congr_arg (coeff (2 * j + 1))
    (mul_comm (PowerSeries.cosh ℚ) (PowerSeries.rescaledBernoulli ℚ) ▸
      PowerSeries.cosh_mul_rescaledBernoulli ℚ)
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_neg,
    PowerSeries.coeff_sinh_two_mul_add_one] at hc
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hc
  rw [sum_range_two_mul_add_two_eq_of_even_zero
    (fun k ↦ coeff k (PowerSeries.rescaledBernoulli ℚ) * coeff (2 * j + 1 - k) (PowerSeries.cosh ℚ))
    (fun m ↦ by rw [PowerSeries.coeff_rescaledBernoulli_two_mul, zero_mul]) j] at hc
  have hmul := congr_arg (((2 * j + 1)! : ℚ) * ·) hc; rw [Finset.mul_sum] at hmul
  have hterm : ∀ m ∈ range (j + 1),
      ((2 * j + 1)! : ℚ) *
        (coeff (2 * m + 1) (PowerSeries.rescaledBernoulli ℚ) *
          coeff (2 * j + 1 - (2 * m + 1)) (PowerSeries.cosh ℚ)) =
      _root_.bernoulli (2 * m + 2) * ((4 : ℚ) ^ (m + 1) - (16 : ℚ) ^ (m + 1)) *
        ((2 * j + 1)! : ℚ) / (((2 * j - 2 * m)! : ℚ) * ((2 * m + 2)! : ℚ)) := by
    intro m hm
    have hmj : m ≤ j := mem_range_succ_iff.mp hm
    rw [PowerSeries.coeff_rescaledBernoulli_two_mul_add_one,
      (by omega : 2 * j + 1 - (2 * m + 1) = 2 * (j - m)), PowerSeries.coeff_cosh_two_mul,
      (by omega : 2 * (j - m) = 2 * j - 2 * m)]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring
  rw [sum_congr rfl hterm] at hmul
  have hrhs : ((2 * j + 1)! : ℚ) * -(1 / ((2 * j + 1)! : ℚ)) = -1 := by
    field_simp [show ((2 * j + 1)! : ℚ) ≠ 0 from mod_cast factorial_ne_zero (2 * j + 1)]
  rw [hrhs] at hmul; linarith

/-- Factorial-form rescaled Bernoulli recurrence over a commutative $\mathbb{Q}$-algebra $R$. -/
theorem one_add_sum_bernoulli_four_sub_sixteen_factorial {R : Type*} [CommRing R] [Algebra ℚ R]
    (j : ℕ) : 1 + (∑ m ∈ range (j + 1), algebraMap ℚ R (_root_.bernoulli (2 * m + 2) *
      ((4 : ℚ) ^ (m + 1) - (16 : ℚ) ^ (m + 1)) * ((2 * j + 1)! : ℚ) /
        (((2 * j - 2 * m)! : ℚ) * ((2 * m + 2)! : ℚ)))) = 0 := by
  simpa only [map_add, map_one, map_sum, map_zero] using
    congr_arg (algebraMap ℚ R) (one_add_sum_bernoulli_four_sub_sixteen_factorial_rat j)

/-- Binomial-coefficient form of the rescaled Bernoulli recurrence in $\mathbb{Q}$:
$1 + \frac{1}{2j+2} \sum_{m=0}^j \binom{2j+2}{2m+2} B_{2m+2} (4^{m+1} - 16^{m+1}) = 0$. -/
theorem one_add_sum_choose_bernoulli_four_sub_sixteen_rat (j : ℕ) :
    1 + 1 / (2 * (j : ℚ) + 2) *
      (∑ m ∈ range (j + 1), ((2 * j + 2).choose (2 * m + 2) : ℚ) *
        _root_.bernoulli (2 * m + 2) * ((4 : ℚ) ^ (m + 1) - (16 : ℚ) ^ (m + 1))) = 0 := by
  rw [← one_add_sum_bernoulli_four_sub_sixteen_factorial_rat j]; congr 1; rw [Finset.mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmj : m ≤ j := mem_range_succ_iff.mp hm
  have hle : 2 * m + 2 ≤ 2 * j + 2 := by omega
  have hfac : ((2 * j + 2)! : ℚ) = (2 * (j : ℚ) + 2) * ((2 * j + 1)! : ℚ) := by
    exact_mod_cast factorial_succ (2 * j + 1)
  rw [choose_cast_eq_factorial_div hle, (by omega : 2 * j + 2 - (2 * m + 2) = 2 * j - 2 * m), hfac]
  field_simp [show (2 : ℚ) * (j : ℚ) + 2 ≠ 0 by positivity,
    show ((2 * m + 2)! : ℚ) ≠ 0 from mod_cast factorial_ne_zero (2 * m + 2),
    show ((2 * j - 2 * m)! : ℚ) ≠ 0 from mod_cast factorial_ne_zero (2 * j - 2 * m)]

/-- Binomial-coefficient form of the rescaled Bernoulli recurrence over a commutative
$\mathbb{Q}$-algebra $R$. -/
theorem one_add_sum_choose_bernoulli_four_sub_sixteen {R : Type*} [CommRing R] [Algebra ℚ R]
    (j : ℕ) : 1 + algebraMap ℚ R (1 / (2 * (j : ℚ) + 2)) * (∑ m ∈ range (j + 1),
      ((2 * j + 2).choose (2 * m + 2) : R) * algebraMap ℚ R (_root_.bernoulli (2 * m + 2)) *
        ((4 : R) ^ (m + 1) - (16 : R) ^ (m + 1))) = 0 := by
  simpa only [map_add, map_one, map_mul, map_sum, map_natCast, map_sub, map_pow, map_ofNat,
    map_zero] using congr_arg (algebraMap ℚ R) (one_add_sum_choose_bernoulli_four_sub_sixteen_rat j)

end Bernoulli

end BinomialRecurrences

section AnalyticHyperbolicSeries

open Finset Nat Real

/-- Pointwise hyperbolic identity for the exponential-Bernoulli rational combination for $x \ne 0$:
$\frac{2x}{e^{2x} - 1} + \frac{-2x}{e^{-2x} - 1} - \frac{4x}{e^{4x} - 1} -
\frac{-4x}{e^{-4x} - 1} = -2 x \tanh x$. -/
theorem Real.exp_bernoulli_combination_eq_neg_tanh {x : ℝ} (hx : x ≠ 0) :
    2 * x / (exp (2 * x) - 1) + (-2 * x) / (exp (-2 * x) - 1) -
      4 * x / (exp (4 * x) - 1) - (-4 * x) / (exp (-4 * x) - 1) = -2 * x * tanh x := by
  have hexp_ne : ∀ y : ℝ, y ≠ 0 → exp y - 1 ≠ 0 := fun y hy h ↦
    hy (exp_injective (by rw [exp_zero]; exact sub_eq_zero.mp h))
  have h2x : exp (2 * x) = exp x ^ 2 := by rw [two_mul, exp_add, sq]
  have hm2x : exp (-2 * x) = (exp x)⁻¹ ^ 2 := by
    rw [(by ring : -2 * x = -x + -x), exp_add, exp_neg, sq]
  have h4x : exp (4 * x) = exp x ^ 4 := by
    rw [(by ring : 4 * x = 2 * x + 2 * x), exp_add, h2x]; ring
  have hm4x : exp (-4 * x) = (exp x)⁻¹ ^ 4 := by
    rw [(by ring : -4 * x = -2 * x + -2 * x), exp_add, hm2x]; ring
  have he2 : exp x ^ 2 - 1 ≠ 0 := h2x ▸ hexp_ne (2 * x) (mul_ne_zero two_ne_zero hx)
  have hem2 : (exp x)⁻¹ ^ 2 - 1 ≠ 0 := hm2x ▸ hexp_ne (-2 * x) (mul_ne_zero (by norm_num) hx)
  have he4 : exp x ^ 4 - 1 ≠ 0 := h4x ▸ hexp_ne (4 * x) (mul_ne_zero (by norm_num) hx)
  have hem4 : (exp x)⁻¹ ^ 4 - 1 ≠ 0 := hm4x ▸ hexp_ne (-4 * x) (mul_ne_zero (by norm_num) hx)
  have he2' : 1 - exp x ^ 2 ≠ 0 := fun h ↦ he2 (by linarith)
  have he4' : 1 - exp x ^ 4 ≠ 0 := fun h ↦ he4 (by linarith)
  rw [tanh_eq, h2x, hm2x, h4x, hm4x, exp_neg]
  field_simp [he2, hem2, he4, hem4, he2', he4', (exp_pos x).ne',
    show exp x + (exp x)⁻¹ ≠ 0 by positivity]; ring

/-- Pointwise $\cosh$–$\sinh$ identity for the exponential-Bernoulli combination ($x \ne 0$). -/
theorem Real.cosh_mul_exp_bernoulli_combination_eq_neg_sinh {x : ℝ} (hx : x ≠ 0) :
    cosh x * ((1 / (2 * x)) *
      (2 * x / (exp (2 * x) - 1) + (-2 * x) / (exp (-2 * x) - 1) -
        4 * x / (exp (4 * x) - 1) - (-4 * x) / (exp (-4 * x) - 1))) = -sinh x := by
  rw [Real.exp_bernoulli_combination_eq_neg_tanh hx, tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos x).ne', mul_ne_zero (two_ne_zero (α := ℝ)) hx]

/-- Normalized pointwise $\cosh$–$\sinh$ generating identity on $\mathbb{R} \setminus \{0\}$. -/
theorem Real.cosh_mul_half_exp_bernoulli_combination_eq_neg_sinh {z : ℝ} (hz : z ≠ 0) :
    cosh z * ((1 / z) *
      (z / (exp (2 * z) - 1) - z / (exp (-2 * z) - 1) -
        2 * z / (exp (4 * z) - 1) + 2 * z / (exp (-4 * z) - 1))) = -sinh z := by
  rw [← Real.cosh_mul_exp_bernoulli_combination_eq_neg_sinh hz]; congr 1; field_simp [hz]; ring

/-- Factorial upper bound on even-indexed classical Euler numbers: $|E_{2j}| \le (2j)!$. -/
theorem abs_eulerNumber_two_mul_le_factorial (j : ℕ) :
    |(eulerNumber (2 * j) : ℝ)| ≤ ((2 * j)! : ℝ) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · have hrec := sum_choose_two_mul_eulerNumber_eq_zero (R := ℝ) hj
      rw [sum_range_succ] at hrec
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Algebra.algebraMap_eq_smul_one,
        Rat.smul_one_eq_cast] at hrec
      rw [eq_neg_of_add_eq_zero_right hrec, abs_neg]
      calc |∑ m ∈ range j, ((2 * j).choose (2 * m) : ℝ) * (eulerNumber (2 * m) : ℝ)|
        _ ≤ ∑ m ∈ range j, |((2 * j).choose (2 * m) : ℝ) * (eulerNumber (2 * m) : ℝ)| :=
          abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ range j, ((2 * j)! : ℝ) * (1 / 2 : ℝ) ^ (j - m) := by
          refine sum_le_sum fun m hm ↦ ?_
          have hmj : m < j := mem_range.mp hm
          have hle : 2 * m ≤ 2 * j := by omega
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hstep1 : ((2 * j).choose (2 * m) : ℝ) * |(eulerNumber (2 * m) : ℝ)| ≤
              ((2 * j)! : ℝ) / ((2 * j - 2 * m)! : ℝ) := by
            refine (mul_le_mul_of_nonneg_left (ih m hmj) (Nat.cast_nonneg _)).trans_eq ?_
            rw [choose_cast_eq_factorial_div hle]
            field_simp [show ((2 * m)! : ℝ) ≠ 0 from mod_cast factorial_ne_zero (2 * m),
              show ((2 * j - 2 * m)! : ℝ) ≠ 0 from mod_cast factorial_ne_zero (2 * j - 2 * m)]
          have hpow : (2 : ℝ) ^ (j - m) ≤ ((2 * j - 2 * m)! : ℝ) := by
            rw [(by omega : 2 * j - 2 * m = 2 * (j - m))]
            exact_mod_cast (Nat.le_mul_of_pos_right _ (factorial_pos _)).trans
              (Nat.two_pow_mul_factorial_le_factorial_two_mul (j - m))
          rw [one_div_pow, mul_one_div]
          exact hstep1.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hpow)
        _ = ((2 * j)! : ℝ) * ∑ m ∈ range j, (1 / 2 : ℝ) ^ (j - m) := (Finset.mul_sum _ _ _).symm
        _ ≤ ((2 * j)! : ℝ) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [← sum_range_reflect]
          have hgeom : (∑ k ∈ range j, (1 / 2 : ℝ) ^ (j - (j - 1 - k))) =
              1 - (1 / 2 : ℝ) ^ j := by
            have href : (∑ k ∈ range j, (1 / 2 : ℝ) ^ (j - (j - 1 - k))) =
                ∑ k ∈ range j, (1 / 2 : ℝ) ^ (k + 1) :=
              sum_congr rfl fun k hk ↦ by have := mem_range.mp hk; congr 1; omega
            rw [href]; clear ih hj hrec href
            induction j with
            | zero => simp
            | succ r ihr => rw [sum_range_succ, ihr]; ring
          rw [hgeom]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j by positivity]
        _ = ((2 * j)! : ℝ) := mul_one _

/-- Factorial upper bound on classical Euler numbers for all $n \in \mathbb{N}$: $|E_n| \le n!$. -/
theorem abs_eulerNumber_le_factorial (n : ℕ) : |(eulerNumber n : ℝ)| ≤ (n ! : ℝ) := by
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [(by omega : j + j = 2 * j)]; exact abs_eulerNumber_two_mul_le_factorial j
  · rw [eulerNumber_two_mul_add_one, Rat.cast_zero, abs_zero]; positivity

private lemma hasSum_exp_real (x : ℝ) : HasSum (fun n : ℕ ↦ x ^ n / (n ! : ℝ)) (exp x) := by
  simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

private lemma hasSum_coeff_cosh (x : ℝ) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (PowerSeries.cosh ℝ) * x ^ n) (cosh x) := by
  have hsum := ((hasSum_exp_real x).add (hasSum_exp_real (-x))).mul_left (1 / 2 : ℝ)
  rw [(by rw [cosh_eq]; ring : (1 / 2 : ℝ) * (exp x + exp (-x)) = cosh x)] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [PowerSeries.cosh_def, PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_exp,
    PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [one_div, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_inv,
    Rat.cast_natCast, Rat.cast_ofNat]; ring

private lemma hasSum_coeff_sinh (x : ℝ) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (PowerSeries.sinh ℝ) * x ^ n) (sinh x) := by
  have hsum := ((hasSum_exp_real x).sub (hasSum_exp_real (-x))).mul_left (1 / 2 : ℝ)
  rw [(by rw [sinh_eq]; ring : (1 / 2 : ℝ) * (exp x - exp (-x)) = sinh x)] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [PowerSeries.sinh_def, PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_exp,
    PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [one_div, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_inv,
    Rat.cast_natCast, Rat.cast_ofNat]; ring

private lemma summable_norm_coeff_cosh (x : ℝ) :
    Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n (PowerSeries.cosh ℝ) * x ^ n‖) := by
  refine (Real.summable_pow_div_factorial |x|).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, PowerSeries.coeff_cosh]
  split_ifs
  · simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]; push_cast
    rw [one_div, abs_inv, abs_of_nonneg (Nat.cast_nonneg (n !)), div_eq_inv_mul]
  · rw [abs_zero, zero_mul]; positivity

private lemma sum_range_mul_pow_eq_coeff_mul (f g : PowerSeries ℝ) (x : ℝ) (n : ℕ) :
    (∑ k ∈ range (n + 1),
      (PowerSeries.coeff k f * x ^ k) * (PowerSeries.coeff (n - k) g * x ^ (n - k))) =
    PowerSeries.coeff n (f * g) * x ^ n := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (mem_range_succ_iff.mp hk)]

/-- Convergent exponential generating series for Euler numbers on $|x| < 1$:
$\sum_{n=0}^\infty \frac{E_n}{n!} x^n = \frac{1}{\cosh x}$. -/
theorem hasSum_eulerNumber_div_factorial {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (eulerNumber n : ℝ) * x ^ n / (n ! : ℝ)) (1 / cosh x) := by
  have hg_norm : Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n (PowerSeries.euler ℝ) * x ^ n‖) := by
    refine (summable_geometric_of_lt_one (abs_nonneg x) hx).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hfn : (0 : ℝ) < (n ! : ℝ) := by positivity
    rw [Real.norm_eq_abs, PowerSeries.coeff_euler, Algebra.algebraMap_eq_smul_one,
      Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_natCast, abs_mul, abs_div, abs_of_pos hfn,
      abs_pow, div_mul_eq_mul_div, div_le_iff₀ hfn, mul_comm (|x| ^ n)]
    exact mul_le_mul_of_nonneg_right (abs_eulerNumber_le_factorial n) (pow_nonneg (abs_nonneg x) n)
  have hcauchy := hasSum_sum_range_mul_of_summable_norm (summable_norm_coeff_cosh x) hg_norm
  rw [(hasSum_coeff_cosh x).tsum_eq] at hcauchy
  simp_rw [sum_range_mul_pow_eq_coeff_mul, PowerSeries.cosh_mul_euler ℝ,
    PowerSeries.coeff_one] at hcauchy
  have h1 : HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℝ) else 0) * x ^ n) 1 :=
    (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn <;> simp [*]
  have hprod : cosh x * (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.euler ℝ) * x ^ n) = 1 :=
    hcauchy.unique h1
  have htsum : (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.euler ℝ) * x ^ n) = 1 / cosh x := by
    field_simp [(cosh_pos x).ne']; linarith
  have hg := hg_norm.of_norm.hasSum; rw [htsum] at hg
  refine hg.congr_fun fun n ↦ ?_
  rw [PowerSeries.coeff_euler, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div,
    Rat.cast_natCast, div_mul_eq_mul_div]

/-- Product identity for the convergent Euler generating series on $|x| < 1$:
$\cosh x \cdot \sum_{n=0}^\infty \frac{E_n}{n!} x^n = 1$. -/
theorem cosh_mul_tsum_eulerNumber_div_factorial {x : ℝ} (hx : |x| < 1) :
    cosh x * (∑' n : ℕ, (eulerNumber n : ℝ) * x ^ n / (n ! : ℝ)) = 1 := by
  rw [(hasSum_eulerNumber_div_factorial hx).tsum_eq]; exact mul_one_div_cancel (cosh_pos x).ne'

namespace Bernoulli

/-- Factorial-and-power upper bound on even Bernoulli numbers:
$|B_{2m}| \le \frac{(2m)!}{(2\pi)^{2m-1}}$. -/
theorem abs_bernoulli_le_factorial (m : ℕ) :
    |(_root_.bernoulli (2 * m) : ℝ)| ≤ ((2 * m)! : ℝ) / (2 * π) ^ (2 * m - 1) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hzeta := hasSum_zeta_nat hm
    have hle : (∑ n ∈ range 2, (1 : ℝ) / (n : ℝ) ^ (2 * m)) ≤
        (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * π ^ (2 * m) *
          (_root_.bernoulli (2 * m) : ℝ) / ((2 * m)! : ℝ) := by
      rw [← hzeta.tsum_eq]; exact hzeta.summable.sum_le_tsum (range 2) (fun _ _ ↦ by positivity)
    have hlow : (1 : ℝ) ≤ ∑ n ∈ range 2, (1 : ℝ) / (n : ℝ) ^ (2 * m) := by
      rw [sum_range_succ, sum_range_one]; simp [zero_pow (by omega : 2 * m ≠ 0)]
    have hupper : (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * π ^ (2 * m) *
        (_root_.bernoulli (2 * m) : ℝ) / ((2 * m)! : ℝ) ≤ π ^ 2 / 6 := by
      rw [← hzeta.tsum_eq, ← hasSum_zeta_two.tsum_eq]
      refine hzeta.summable.tsum_le_tsum (fun n ↦ ?_) hasSum_zeta_two.summable
      rcases eq_or_ne n 0 with rfl | hn
      · simp [zero_pow (by omega : 2 * m ≠ 0)]
      · exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (by omega))
    have hden : (0 : ℝ) < ((2 * m)! : ℝ) := by positivity
    have hpos_val : 0 < (-1 : ℝ) ^ (m + 1) * (_root_.bernoulli (2 * m) : ℝ) := by
      have hmul : 0 < ((-1 : ℝ) ^ (m + 1) * (_root_.bernoulli (2 * m) : ℝ)) *
          ((2 : ℝ) ^ (2 * m - 1) * π ^ (2 * m)) := by
        have := (le_div_iff₀ hden).mp (hlow.trans hle); linarith
      exact pos_of_mul_pos_left hmul (by positivity)
    have habs : |(_root_.bernoulli (2 * m) : ℝ)| =
        (-1 : ℝ) ^ (m + 1) * (_root_.bernoulli (2 * m) : ℝ) := by
      rw [← (by simp [abs_mul] : |(-1 : ℝ) ^ (m + 1) * (_root_.bernoulli (2 * m) : ℝ)| =
        |(_root_.bernoulli (2 * m) : ℝ)|), abs_of_pos hpos_val]
    rw [habs, le_div_iff₀ (by positivity : (0 : ℝ) < (2 * π) ^ (2 * m - 1))]
    have hrew : ((-1 : ℝ) ^ (m + 1) * (_root_.bernoulli (2 * m) : ℝ)) * (2 * π) ^ (2 * m - 1) =
        ((-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * π ^ (2 * m) *
          (_root_.bernoulli (2 * m) : ℝ) / ((2 * m)! : ℝ)) * (((2 * m)! : ℝ) / π) := by
      rw [mul_pow, show π ^ (2 * m) = π ^ (2 * m - 1) * π by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      field_simp [pi_pos.ne', hden.ne']
    rw [hrew]
    have hstep := mul_le_mul_of_nonneg_right hupper (div_nonneg hden.le pi_pos.le)
    rw [(by field_simp [pi_pos.ne'] : (π ^ 2 / 6) * (((2 * m)! : ℝ) / π) =
      ((2 * m)! : ℝ) * (π / 6))] at hstep
    exact hstep.trans ((mul_le_mul_of_nonneg_left (by linarith [pi_le_four]) hden.le).trans_eq
      (mul_one _))

/-- Convergent Taylor expansion for $-\tanh x$ on $|x| < \pi / 2$:
$\sum_{m=0}^\infty \frac{B_{2m+2}(4^{m+1} - 16^{m+1})}{(2m+2)!} x^{2m+1} = -\tanh x$. -/
theorem hasSum_rescaled_bernoulli_div_factorial {x : ℝ} (hx : |x| < π / 2) :
    HasSum (fun m : ℕ ↦ (_root_.bernoulli (2 * m + 2) : ℝ) *
      ((4 : ℝ) ^ (m + 1) - (16 : ℝ) ^ (m + 1)) / ((2 * m + 2)! : ℝ) * x ^ (2 * m + 1))
      (-tanh x) := by
  set r : ℝ := 2 * |x| / π
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := by rw [div_lt_one pi_pos]; linarith
  have hg_norm : Summable (fun n : ℕ ↦
      ‖PowerSeries.coeff n (PowerSeries.rescaledBernoulli ℝ) * x ^ n‖) := by
    refine ((summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left 4).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [(by omega : m + m = 2 * m), PowerSeries.coeff_rescaledBernoulli_two_mul, zero_mul,
        norm_zero]; positivity
    · rw [PowerSeries.coeff_rescaledBernoulli_two_mul_add_one, Real.norm_eq_abs,
        Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]
      push_cast
      have hden : (0 : ℝ) < ((2 * m + 2)! : ℝ) := by positivity
      rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos hden]
      have hb := abs_bernoulli_le_factorial (m + 1)
      rw [(by omega : 2 * (m + 1) = 2 * m + 2), (by omega : 2 * m + 2 - 1 = 2 * m + 1)] at hb
      have hdiff : |(4 : ℝ) ^ (m + 1) - (16 : ℝ) ^ (m + 1)| ≤ (16 : ℝ) ^ (m + 1) := by
        have hle4 : (4 : ℝ) ^ (m + 1) ≤ (16 : ℝ) ^ (m + 1) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) (m + 1)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle4)]
        linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ (m + 1) by positivity]
      calc |(_root_.bernoulli (2 * m + 2) : ℝ)| * |(4 : ℝ) ^ (m + 1) - (16 : ℝ) ^ (m + 1)| /
            ((2 * m + 2)! : ℝ) * |x| ^ (2 * m + 1)
        _ ≤ (((2 * m + 2)! : ℝ) / (2 * π) ^ (2 * m + 1)) * (16 : ℝ) ^ (m + 1) /
            ((2 * m + 2)! : ℝ) * |x| ^ (2 * m + 1) := by gcongr
        _ = 4 * r ^ (2 * m + 1) := by
          have h16 : (16 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ (2 * m + 1) := by
            rw [(by norm_num : (16 : ℝ) = 4 ^ 2), ← pow_mul]; ring
          have h4pow : (4 : ℝ) ^ (2 * m + 1) =
              (2 : ℝ) ^ (2 * m + 1) * (2 : ℝ) ^ (2 * m + 1) := by
            rw [(by norm_num : (4 : ℝ) = 2 * 2), mul_pow]
          rw [h16, mul_pow 2 π (2 * m + 1), div_pow, mul_pow, h4pow]
          field_simp [hden.ne', pi_pos.ne']
  have hcauchy := hasSum_sum_range_mul_of_summable_norm (summable_norm_coeff_cosh x) hg_norm
  rw [(hasSum_coeff_cosh x).tsum_eq] at hcauchy
  simp_rw [sum_range_mul_pow_eq_coeff_mul, PowerSeries.cosh_mul_rescaledBernoulli ℝ, map_neg,
    neg_mul] at hcauchy
  have hprod : cosh x *
      (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.rescaledBernoulli ℝ) * x ^ n) = -sinh x :=
    hcauchy.unique (hasSum_coeff_sinh x).neg
  have htsum : (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.rescaledBernoulli ℝ) * x ^ n) =
      -tanh x := by rw [tanh_eq_sinh_div_cosh]; field_simp [(cosh_pos x).ne']; linarith
  have hg := hg_norm.of_norm.hasSum; rw [htsum] at hg
  have hg2 : HasSum (fun m : ℕ ↦
      PowerSeries.coeff (2 * m + 1) (PowerSeries.rescaledBernoulli ℝ) * x ^ (2 * m + 1))
      (-tanh x) := by
    refine ((Nat.divModEquiv 2).symm.hasSum_iff.mpr hg).prod_fiberwise fun m ↦ ?_
    convert hasSum_fintype (_ : Fin 2 → ℝ) using 1
    rw [Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [Function.comp_def, Nat.divModEquiv_symm_apply, Fin.val_zero, Fin.succ_zero_eq_one,
      Fin.val_one, add_zero, mul_comm m 2, PowerSeries.coeff_rescaledBernoulli_two_mul, zero_mul,
      zero_add]
  refine hg2.congr_fun fun m ↦ ?_
  rw [PowerSeries.coeff_rescaledBernoulli_two_mul_add_one, Algebra.algebraMap_eq_smul_one,
    Rat.smul_one_eq_cast]
  push_cast; rfl

/-- Product identity for the convergent rescaled Bernoulli series on $|x| < \pi / 2$:
$\cosh x \cdot \sum_{m=0}^\infty \frac{B_{2m+2}(4^{m+1} - 16^{m+1})}{(2m+2)!} x^{2m+1} =
-\sinh x$. -/
theorem cosh_mul_tsum_rescaled_bernoulli_div_factorial {x : ℝ} (hx : |x| < π / 2) :
    cosh x * (∑' m : ℕ, (_root_.bernoulli (2 * m + 2) : ℝ) *
      ((4 : ℝ) ^ (m + 1) - (16 : ℝ) ^ (m + 1)) / ((2 * m + 2)! : ℝ) * x ^ (2 * m + 1)) =
      -sinh x := by
  rw [(hasSum_rescaled_bernoulli_div_factorial hx).tsum_eq, tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos x).ne']

end Bernoulli

end AnalyticHyperbolicSeries

section RiemannZetaNegativeValues

private lemma riemannZeta_neg_nat_eq_ofReal (k : ℕ) :
    riemannZeta (-(k : ℂ)) =
      (((-1 : ℝ) ^ k * (_root_.bernoulli (k + 1) : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ) := by
  rw [riemannZeta_neg_nat_eq_bernoulli]; push_cast; rfl

/-- At every nonpositive integer $-k$ ($k \in \mathbb{N}$), $\zeta(-k)$ has zero imaginary part. -/
@[simp, grind =] theorem riemannZeta_neg_nat_im (k : ℕ) : (riemannZeta (-(k : ℂ))).im = 0 := by
  rw [riemannZeta_neg_nat_eq_ofReal, Complex.ofReal_im]

/-- Real part of `riemannZeta` at $-k$ ($k \in \mathbb{N}$):
$\mathrm{Re}\,\zeta(-k) = (-1)^k \frac{B_{k+1}}{k + 1}$. -/
theorem riemannZeta_neg_nat_re (k : ℕ) : (riemannZeta (-(k : ℂ))).re =
    (-1 : ℝ) ^ k * (_root_.bernoulli (k + 1) : ℝ) / ((k : ℝ) + 1) := by
  rw [riemannZeta_neg_nat_eq_ofReal, Complex.ofReal_re]

/-- At every nonpositive integer $-k$, $\zeta(-k)$ equals the complex cast of its real part. -/
theorem ofReal_riemannZeta_neg_nat_re (k : ℕ) :
    ((riemannZeta (-(k : ℂ))).re : ℂ) = riemannZeta (-(k : ℂ)) :=
  Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, riemannZeta_neg_nat_im])

/-- Complex special value of `riemannZeta` at negative odd integers $-1 - 2m$:
$\zeta(-1 - 2m) = -\frac{B_{2m+2}}{2m + 2}$. -/
theorem riemannZeta_neg_two_mul_sub_one (m : ℕ) :
    riemannZeta (-1 - 2 * (m : ℂ)) = -(_root_.bernoulli (2 * m + 2) : ℂ) / (2 * (m : ℂ) + 2) := by
  rw [(by push_cast; ring : (-1 - 2 * (m : ℂ)) = -((2 * m + 1 : ℕ) : ℂ)),
    riemannZeta_neg_nat_eq_bernoulli (2 * m + 1), (odd_two_mul_add_one m).neg_one_pow,
    (by omega : 2 * m + 1 + 1 = 2 * m + 2)]
  push_cast; ring

/-- Integer-cast form of the negative-odd-integer value of `riemannZeta`:
$\zeta((-1 - 2m : \mathbb{Z})) = -\frac{B_{2m+2}}{2m + 2}$. -/
theorem riemannZeta_intCast_neg_one_sub_two_mul (m : ℕ) :
    riemannZeta (((-1 - 2 * (m : ℤ)) : ℤ) : ℂ) =
      -(_root_.bernoulli (2 * m + 2) : ℂ) / (2 * (m : ℂ) + 2) := by
  rw [(by push_cast; ring : (((-1 - 2 * (m : ℤ)) : ℤ) : ℂ) = -1 - 2 * (m : ℂ)),
    riemannZeta_neg_two_mul_sub_one]

/-- At negative odd integers $-1 - 2m$, $\zeta(-1 - 2m)$ has zero imaginary part. -/
@[simp, grind =] theorem riemannZeta_neg_two_mul_sub_one_im (m : ℕ) :
    (riemannZeta (-1 - 2 * (m : ℂ))).im = 0 := by
  rw [(by push_cast; ring : (-1 - 2 * (m : ℂ)) = -((2 * m + 1 : ℕ) : ℂ)), riemannZeta_neg_nat_im]

/-- At integer-cast negative odd integers $(-1 - 2m : \mathbb{Z})$, $\mathrm{Im}\,\zeta = 0$. -/
theorem riemannZeta_intCast_neg_one_sub_two_mul_im (m : ℕ) :
    (riemannZeta (((-1 - 2 * (m : ℤ)) : ℤ) : ℂ)).im = 0 := by
  rw [(by push_cast; ring : (((-1 - 2 * (m : ℤ)) : ℤ) : ℂ) = -1 - 2 * (m : ℂ)),
    riemannZeta_neg_two_mul_sub_one_im]

/-- Real special value of `riemannZeta` at negative odd integers $-1 - 2m$:
$\mathrm{Re}\,\zeta(-1 - 2m) = -\frac{B_{2m+2}}{2m + 2}$. -/
theorem riemannZeta_neg_two_mul_sub_one_re (m : ℕ) : (riemannZeta (-1 - 2 * (m : ℂ))).re =
    -(_root_.bernoulli (2 * m + 2) : ℝ) / (2 * (m : ℝ) + 2) := by
  have hval : -(_root_.bernoulli (2 * m + 2) : ℂ) / (2 * (m : ℂ) + 2) =
      ((-(_root_.bernoulli (2 * m + 2) : ℝ) / (2 * (m : ℝ) + 2) : ℝ) : ℂ) := by push_cast; rfl
  rw [riemannZeta_neg_two_mul_sub_one, hval, Complex.ofReal_re]

/-- Integer-cast form of the real special value of `riemannZeta` at negative odd integers:
$\mathrm{Re}\,\zeta((-1 - 2m : \mathbb{Z})) = -\frac{B_{2m+2}}{2m + 2}$. -/
theorem riemannZeta_intCast_neg_one_sub_two_mul_re (m : ℕ) :
    (riemannZeta (((-1 - 2 * (m : ℤ)) : ℤ) : ℂ)).re =
      -(_root_.bernoulli (2 * m + 2) : ℝ) / (2 * (m : ℝ) + 2) := by
  rw [(by push_cast; ring : (((-1 - 2 * (m : ℤ)) : ℤ) : ℂ) = -1 - 2 * (m : ℂ)),
    riemannZeta_neg_two_mul_sub_one_re]

end RiemannZetaNegativeValues

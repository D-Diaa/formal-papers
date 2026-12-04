module

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials

import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Carlitz Degenerate Bernoulli Numbers and Polynomials

This module develops Carlitz's degenerate Bernoulli numbers $\beta_n(\lambda)$ and polynomials
$\beta_n(\lambda, x)$ over commutative $\mathbb{Q}$-algebras and $\mathbb{R}$, following: the
shifted formal degenerate
exponential `PowerSeries.degExpShift` and its inverse `PowerSeries.degenerateBernoulliNumberSeries`,
the generating series `PowerSeries.degenerateBernoulliSeries`, Carlitz's polynomials and numbers
(`Bernoulli.degenerateBernoulli`, `Bernoulli.degenerateBernoulliNum`), Appell and triangular
recurrences, $\lambda = 0$ classical specializations, real continuity and $\lambda \to 0$ limits,
the real-analytic generating function `Real.degenerateBernoulliGenFun`, and concrete witnesses.

## Main declarations

- `PowerSeries.degExpShift`, `PowerSeries.degExpShift_def`, `PowerSeries.coeff_degExpShift`,
  `PowerSeries.constantCoeff_degExpShift`, `PowerSeries.X_mul_degExpShift`,
  `PowerSeries.map_degExpShift`, `PowerSeries.degenerateBernoulliNumberSeries`,
  `PowerSeries.degenerateBernoulliNumberSeries_mul_degExpShift`,
  `PowerSeries.degenerateBernoulliNumberSeries_mul_degExp_sub_one`,
  `PowerSeries.degenerateBernoulliSeries`, `PowerSeries.degenerateBernoulliSeries_zero_right`,
  `PowerSeries.degenerateBernoulliSeries_mul_degExp_sub_one`,
  `PowerSeries.coeff_degenerateBernoulliSeries`: shifted degenerate exponential and formal
  Carlitz degenerate Bernoulli generating series
- `Bernoulli.degenerateBernoulli`, `Bernoulli.degenerateBernoulliNum`,
  `RingHom.map_degenerateBernoulli`, `RingHom.map_degenerateBernoulliNum`,
  `Bernoulli.degenerateBernoulli_zero`, `Bernoulli.degenerateBernoulli_one`,
  `Bernoulli.degenerateBernoulliNum_zero`, `Bernoulli.degenerateBernoulliNum_one`,
  `Bernoulli.degenerateBernoulliNum_two`, `Bernoulli.degenerateBernoulli_eq_sum_choose`,
  `Bernoulli.degenerateBernoulli_add`, `Bernoulli.degenerateBernoulli_eq_sub_sum`,
  `Bernoulli.sum_choose_degenerateDescFactorial_mul_degenerateBernoulli`,
  `Bernoulli.degenerateBernoulli_zero_left`, `Bernoulli.degenerateBernoulliNum_zero_left`:
  Carlitz polynomials/numbers, recurrences, and $\lambda = 0$ classical specializations
- `Real.continuous_degenerateBernoulli`, `Real.tendsto_degenerateBernoulli_zero`,
  `Real.tendsto_degenerateBernoulliNum_zero`, `Real.degenerateBernoulliGenFun`,
  `Real.analyticAt_degenerateBernoulliGenFun_zero`, `Real.eventually_hasSum_degenerateBernoulli`,
  `Real.eventually_hasSum_degenerateBernoulli_ne_zero`,
  `Bernoulli.exists_degenerateBernoulli_witness`: real continuity, $\lambda \to 0$ limits,
  real-analytic generating function, and witnesses
-/

@[expose] public section

open Finset
open scoped PowerSeries

/-! ### Formal shifted degenerate exponential and generating power series -/

namespace PowerSeries

section FormalDegenerateSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The shifted formal degenerate exponential series
$\frac{e_\lambda^1(X) - 1}{X}
= \sum_{n=0}^{\infty} \frac{(1)_{n + 1, \lambda}}{(n + 1)!} X^n \in R\llbracket X \rrbracket$
over a commutative $\mathbb{Q}$-algebra $R$. -/
def degExpShift (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) * degenerateDescFactorial lam 1 (n + 1)

/-- Definitional formula for `PowerSeries.degExpShift`. -/
theorem degExpShift_def (lam : R) :
    degExpShift lam =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) * degenerateDescFactorial lam 1 (n + 1) := rfl

/-- Extracting the $n$-th coefficient of `PowerSeries.degExpShift lam` yields
$\frac{(1)_{n + 1, \lambda}}{(n + 1)!}$. -/
@[simp, grind =]
theorem coeff_degExpShift (lam : R) (n : ℕ) :
    coeff n (degExpShift lam) =
      algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) * degenerateDescFactorial lam 1 (n + 1) :=
  coeff_mk n _

/-- Constant term of `PowerSeries.degExpShift lam`: $[X^0]\,\frac{e_\lambda^1(X) - 1}{X} = 1$. -/
@[simp]
theorem constantCoeff_degExpShift (lam : R) : constantCoeff (degExpShift lam) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_degExpShift]
  simp

/-- Multiplication identity $X \cdot \mathrm{degExpShift}(\lambda) = e_\lambda^1(X) - 1$ in
$R\llbracket X \rrbracket$. -/
theorem X_mul_degExpShift (lam : R) : (X : R⟦X⟧) * degExpShift lam = degExp lam 1 - 1 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, map_sub, coeff_zero_eq_constantCoeff, constantCoeff_degExp,
      constantCoeff_one, sub_self]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_degExpShift, map_sub, coeff_degExp, coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), sub_zero, Algebra.smul_def]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PowerSeries.degExpShift`. -/
@[simp]
theorem map_degExpShift {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (lam : R) :
    map f (degExpShift lam) = degExpShift (f lam) := by
  ext n
  rw [coeff_map, coeff_degExpShift, coeff_degExpShift, map_mul, RingHom.map_rat_algebraMap,
    RingHom.map_degenerateDescFactorial, map_one]

/-- Formal generating power series
$\sum_{n=0}^{\infty} \frac{\beta_n(\lambda)}{n!} X^n \in R\llbracket X \rrbracket$ of the
Carlitz degenerate Bernoulli numbers, defined as the multiplicative inverse of
`PowerSeries.degExpShift lam`. -/
noncomputable def degenerateBernoulliNumberSeries (lam : R) : R⟦X⟧ :=
  PowerSeries.invOfUnit (degExpShift lam) 1

/-- Definitional formula for `PowerSeries.degenerateBernoulliNumberSeries`. -/
theorem degenerateBernoulliNumberSeries_def (lam : R) :
    degenerateBernoulliNumberSeries lam = PowerSeries.invOfUnit (degExpShift lam) 1 := rfl

/-- Constant term of `PowerSeries.degenerateBernoulliNumberSeries lam` equals $1$. -/
@[simp]
theorem constantCoeff_degenerateBernoulliNumberSeries (lam : R) :
    constantCoeff (degenerateBernoulliNumberSeries lam) = 1 := by
  rw [degenerateBernoulliNumberSeries_def, constantCoeff_invOfUnit]
  simp

/-- Inverse product relation
$\mathrm{degenerateBernoulliNumberSeries}(\lambda) \cdot \mathrm{degExpShift}(\lambda) = 1$ in
$R\llbracket X \rrbracket$. -/
theorem degenerateBernoulliNumberSeries_mul_degExpShift (lam : R) :
    degenerateBernoulliNumberSeries lam * degExpShift lam = 1 :=
  invOfUnit_mul (degExpShift lam) 1 (by simp)

/-- Generating functional equation for Carlitz degenerate Bernoulli numbers:
$\mathrm{degenerateBernoulliNumberSeries}(\lambda) \cdot (e_\lambda^1(X) - 1) = X$. -/
theorem degenerateBernoulliNumberSeries_mul_degExp_sub_one (lam : R) :
    degenerateBernoulliNumberSeries lam * (degExp lam 1 - 1) = X := by
  rw [← X_mul_degExpShift, mul_left_comm, degenerateBernoulliNumberSeries_mul_degExpShift, mul_one]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PowerSeries.degenerateBernoulliNumberSeries`. -/
@[simp]
theorem map_degenerateBernoulliNumberSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) :
    map f (degenerateBernoulliNumberSeries lam) = degenerateBernoulliNumberSeries (f lam) := by
  have hmul : map f (degenerateBernoulliNumberSeries lam) * degExpShift (f lam) = 1 := by
    rw [← map_degExpShift, ← map_mul, degenerateBernoulliNumberSeries_mul_degExpShift, map_one]
  calc
    map f (degenerateBernoulliNumberSeries lam)
        = map f (degenerateBernoulliNumberSeries lam) *
            (degExpShift (f lam) * degenerateBernoulliNumberSeries (f lam)) := by
          rw [mul_comm (degExpShift (f lam)), degenerateBernoulliNumberSeries_mul_degExpShift,
            mul_one]
    _ = (map f (degenerateBernoulliNumberSeries lam) * degExpShift (f lam)) *
          degenerateBernoulliNumberSeries (f lam) := by ring
    _ = degenerateBernoulliNumberSeries (f lam) := by rw [hmul, one_mul]

/-- Formal exponential generating power series
$\sum_{n=0}^{\infty} \frac{\beta_n(\lambda, x)}{n!} X^n \in R\llbracket X \rrbracket$ of the
Carlitz degenerate Bernoulli polynomials evaluated at $x \in R$. -/
noncomputable def degenerateBernoulliSeries (lam x : R) : R⟦X⟧ :=
  degenerateBernoulliNumberSeries lam * degExp lam x

/-- Definitional formula for `PowerSeries.degenerateBernoulliSeries`. -/
theorem degenerateBernoulliSeries_def (lam x : R) :
    degenerateBernoulliSeries lam x = degenerateBernoulliNumberSeries lam * degExp lam x := rfl

/-- Constant term of `PowerSeries.degenerateBernoulliSeries lam x` equals $1$. -/
@[simp]
theorem constantCoeff_degenerateBernoulliSeries (lam x : R) :
    constantCoeff (degenerateBernoulliSeries lam x) = 1 := by
  rw [degenerateBernoulliSeries_def, map_mul, constantCoeff_degenerateBernoulliNumberSeries,
    constantCoeff_degExp, mul_one]

/-- Generating functional equation for Carlitz degenerate Bernoulli polynomials:
$\mathrm{degenerateBernoulliSeries}(\lambda, x) \cdot (e_\lambda^1(X) - 1) = X\, e_\lambda^x(X)$.
-/
theorem degenerateBernoulliSeries_mul_degExp_sub_one (lam x : R) :
    degenerateBernoulliSeries lam x * (degExp lam 1 - 1) = X * degExp lam x := by
  rw [degenerateBernoulliSeries_def, mul_right_comm,
    degenerateBernoulliNumberSeries_mul_degExp_sub_one]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PowerSeries.degenerateBernoulliSeries`. -/
@[simp]
theorem map_degenerateBernoulliSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam x : R) :
    map f (degenerateBernoulliSeries lam x) = degenerateBernoulliSeries (f lam) (f x) := by
  rw [degenerateBernoulliSeries_def, degenerateBernoulliSeries_def, map_mul,
    map_degenerateBernoulliNumberSeries, map_degExp]

/-- Specialization of `PowerSeries.degenerateBernoulliSeries` at $x = 0$ recovers
`PowerSeries.degenerateBernoulliNumberSeries`. -/
theorem degenerateBernoulliSeries_zero_right (lam : R) :
    degenerateBernoulliSeries lam 0 = degenerateBernoulliNumberSeries lam := by
  rw [degenerateBernoulliSeries_def, degExp_zero_right, mul_one]

/-- Addition law for `PowerSeries.degenerateBernoulliSeries`:
$\mathcal{B}_\lambda(x + y, X) = \mathcal{B}_\lambda(x, X)\, e_\lambda^y(X)$. -/
theorem degenerateBernoulliSeries_add (lam x y : R) :
    degenerateBernoulliSeries lam (x + y) = degenerateBernoulliSeries lam x * degExp lam y := by
  rw [degenerateBernoulliSeries_def, degExp_add, ← mul_assoc, ← degenerateBernoulliSeries_def]

end FormalDegenerateSeries

end PowerSeries

/-! ### Carlitz degenerate Bernoulli polynomials and numbers -/

namespace Bernoulli

section AlgebraAPI

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $n$-th Carlitz degenerate Bernoulli polynomial $\beta_n(\lambda, x)$ evaluated at
$(\lambda, x)$ in a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def degenerateBernoulli (lam x : R) (n : ℕ) : R :=
  algebraMap ℚ R (n.factorial : ℚ) *
    PowerSeries.coeff n (PowerSeries.degenerateBernoulliSeries lam x)

/-- Definitional formula for `Bernoulli.degenerateBernoulli`. -/
theorem degenerateBernoulli_def (lam x : R) (n : ℕ) :
    degenerateBernoulli lam x n =
      algebraMap ℚ R (n.factorial : ℚ) *
        PowerSeries.coeff n (PowerSeries.degenerateBernoulliSeries lam x) := rfl

/-- The $n$-th Carlitz degenerate Bernoulli number $\beta_n(\lambda) = \beta_n(\lambda, 0)$ in
a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def degenerateBernoulliNum (lam : R) (n : ℕ) : R :=
  degenerateBernoulli lam 0 n

/-- Definitional formula for `Bernoulli.degenerateBernoulliNum`. -/
theorem degenerateBernoulliNum_def (lam : R) (n : ℕ) :
    degenerateBernoulliNum lam n = degenerateBernoulli lam 0 n := rfl

end AlgebraAPI

end Bernoulli

section RingHomMaps

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`Bernoulli.degenerateBernoulli`. -/
theorem RingHom.map_degenerateBernoulli (f : R →+* S) (lam x : R) (n : ℕ) :
    f (Bernoulli.degenerateBernoulli lam x n) =
      Bernoulli.degenerateBernoulli (f lam) (f x) n := by
  rw [Bernoulli.degenerateBernoulli_def, Bernoulli.degenerateBernoulli_def, map_mul,
    RingHom.map_rat_algebraMap, ← PowerSeries.coeff_map,
    PowerSeries.map_degenerateBernoulliSeries]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`Bernoulli.degenerateBernoulliNum`. -/
theorem RingHom.map_degenerateBernoulliNum (f : R →+* S) (lam : R) (n : ℕ) :
    f (Bernoulli.degenerateBernoulliNum lam n) =
      Bernoulli.degenerateBernoulliNum (f lam) n := by
  rw [Bernoulli.degenerateBernoulliNum_def, Bernoulli.degenerateBernoulliNum_def,
    f.map_degenerateBernoulli, map_zero]

end RingHomMaps

section CoefficientsAndIdentities

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Extracting the $n$-th coefficient of `PowerSeries.degenerateBernoulliSeries lam x` yields
$(n!)^{-1} \beta_n(\lambda, x)$. -/
@[simp, grind =]
theorem PowerSeries.coeff_degenerateBernoulliSeries (lam x : R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.degenerateBernoulliSeries lam x) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Bernoulli.degenerateBernoulli lam x n := by
  rw [Bernoulli.degenerateBernoulli_def, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

namespace Bernoulli

/-- Zeroth Carlitz degenerate Bernoulli polynomial: $\beta_0(\lambda, x) = 1$. -/
@[simp, grind =]
theorem degenerateBernoulli_zero (lam x : R) : degenerateBernoulli lam x 0 = 1 := by
  rw [degenerateBernoulli_def, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.constantCoeff_degenerateBernoulliSeries]
  simp

/-- Zeroth Carlitz degenerate Bernoulli number: $\beta_0(\lambda) = 1$. -/
@[simp, grind =]
theorem degenerateBernoulliNum_zero (lam : R) : degenerateBernoulliNum lam 0 = 1 := by
  rw [degenerateBernoulliNum_def, degenerateBernoulli_zero]

private lemma algebraMap_factorial_mul_inv_eq {n k : ℕ} (hkn : k ≤ n) :
    algebraMap ℚ R (n.factorial : ℚ) * algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
        algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹) =
      (n.choose k : R) := by
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  rw [← map_mul, ← map_mul, ← map_natCast (algebraMap ℚ R)]
  congr 1
  field_simp [hk0, hnk0]
  linarith

/-- Binomial/Appell expansion of Carlitz degenerate Bernoulli polynomials in terms of degenerate
falling factorials and degenerate Bernoulli numbers:
$\beta_n(\lambda, x) = \sum_{k=0}^n \binom{n}{k} (x)_{n-k, \lambda}\, \beta_k(\lambda)$. -/
theorem degenerateBernoulli_eq_sum_choose (lam x : R) (n : ℕ) :
    degenerateBernoulli lam x n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateDescFactorial lam x (n - k) *
          degenerateBernoulliNum lam k := by
  rw [degenerateBernoulli_def, PowerSeries.degenerateBernoulliSeries_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← PowerSeries.degenerateBernoulliSeries_zero_right,
    PowerSeries.coeff_degenerateBernoulliSeries, ← degenerateBernoulliNum_def,
    PowerSeries.coeff_degExp, Algebra.smul_def]
  have hfac := algebraMap_factorial_mul_inv_eq (R := R) hkn
  linear_combination
    degenerateDescFactorial lam x (n - k) * degenerateBernoulliNum lam k * hfac

/-- Addition law for Carlitz degenerate Bernoulli polynomials:
$\beta_n(\lambda, x + y) = \sum_{k=0}^n \binom{n}{k} (y)_{n-k, \lambda}\, \beta_k(\lambda, x)$. -/
theorem degenerateBernoulli_add (lam x y : R) (n : ℕ) :
    degenerateBernoulli lam (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateDescFactorial lam y (n - k) *
          degenerateBernoulli lam x k := by
  rw [degenerateBernoulli_def, PowerSeries.degenerateBernoulliSeries_add, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [PowerSeries.coeff_degenerateBernoulliSeries, PowerSeries.coeff_degExp, Algebra.smul_def]
  have hfac := algebraMap_factorial_mul_inv_eq (R := R) hkn
  linear_combination
    degenerateDescFactorial lam y (n - k) * degenerateBernoulli lam x k * hfac

/-- Triangular identity for Carlitz degenerate Bernoulli polynomials:
$\sum_{k=0}^{n} \binom{n + 1}{k} (1)_{n + 1 - k, \lambda}\, \beta_k(\lambda, x) =
(n + 1)\, (x)_{n, \lambda}$. -/
theorem sum_choose_degenerateDescFactorial_mul_degenerateBernoulli (lam x : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ((n + 1).choose k : R) * degenerateDescFactorial lam 1 (n + 1 - k) *
          degenerateBernoulli lam x k =
      (n + 1 : R) * degenerateDescFactorial lam x n := by
  have hps := congr_arg (PowerSeries.coeff (n + 1))
    (PowerSeries.degenerateBernoulliSeries_mul_degExp_sub_one lam x)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Nat.sub_self, map_sub, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.constantCoeff_degExp, PowerSeries.constantCoeff_one, sub_self, mul_zero,
    add_zero, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_degExp, Algebra.smul_def] at hps
  have hmul := congr_arg (algebraMap ℚ R ((n + 1).factorial : ℚ) * ·) hps
  rw [Finset.mul_sum] at hmul
  have hlhs :
      ∑ k ∈ Finset.range (n + 1),
          algebraMap ℚ R ((n + 1).factorial : ℚ) *
            (PowerSeries.coeff k (PowerSeries.degenerateBernoulliSeries lam x) *
              PowerSeries.coeff (n + 1 - k) (PowerSeries.degExp lam 1 - 1)) =
        ∑ k ∈ Finset.range (n + 1),
          ((n + 1).choose k : R) * degenerateDescFactorial lam 1 (n + 1 - k) *
            degenerateBernoulli lam x k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < n + 1 := Finset.mem_range.mp hk
    have hkn1 : k ≤ n + 1 := hklt.le
    have hne : n + 1 - k ≠ 0 := by omega
    rw [PowerSeries.coeff_degenerateBernoulliSeries, map_sub, PowerSeries.coeff_degExp,
      PowerSeries.coeff_one, ite_eq_right hne, sub_zero, Algebra.smul_def]
    have hfac := algebraMap_factorial_mul_inv_eq (R := R) hkn1
    linear_combination
      degenerateDescFactorial lam 1 (n + 1 - k) * degenerateBernoulli lam x k * hfac
  have hrhs :
      algebraMap ℚ R ((n + 1).factorial : ℚ) *
          (algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * degenerateDescFactorial lam x n) =
        (n + 1 : R) * degenerateDescFactorial lam x n := by
    have hrat : ((n + 1).factorial : ℚ) * (n.factorial : ℚ)⁻¹ = (n + 1 : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
    rw [← mul_assoc, ← map_mul, hrat, map_add, map_natCast, map_one]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- Triangular recurrence expressing $\beta_n(\lambda, x)$ in terms of $(x)_{n, \lambda}$ and
lower-degree values $\beta_k(\lambda, x)$ ($k < n$). -/
theorem degenerateBernoulli_eq_sub_sum (lam x : R) (n : ℕ) :
    degenerateBernoulli lam x n =
      degenerateDescFactorial lam x n -
        ∑ k ∈ Finset.range n,
          algebraMap ℚ R (((n + 1).choose k : ℚ) / (n + 1 : ℚ)) *
            degenerateDescFactorial lam 1 (n + 1 - k) * degenerateBernoulli lam x k := by
  have hsum := sum_choose_degenerateDescFactorial_mul_degenerateBernoulli lam x n
  rw [Finset.sum_range_succ, Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
    degenerateDescFactorial_one, mul_one, Nat.cast_add, Nat.cast_one] at hsum
  have hn0 : (n + 1 : ℚ) ≠ 0 := by positivity
  have hinv : algebraMap ℚ R ((n + 1 : ℚ)⁻¹) * (n + 1 : R) = 1 := by
    rw [← map_one (algebraMap ℚ R), ← map_natCast (algebraMap ℚ R) n, ← map_add, ← map_mul,
      inv_mul_cancel₀ hn0, map_one]
  have hmul := congr_arg (algebraMap ℚ R ((n + 1 : ℚ)⁻¹) * ·) hsum
  rw [mul_add, Finset.mul_sum, ← mul_assoc, hinv, one_mul, ← mul_assoc, hinv, one_mul] at hmul
  have hterms :
      ∑ k ∈ Finset.range n,
          algebraMap ℚ R ((n + 1 : ℚ)⁻¹) *
            (((n + 1).choose k : R) * degenerateDescFactorial lam 1 (n + 1 - k) *
              degenerateBernoulli lam x k) =
        ∑ k ∈ Finset.range n,
          algebraMap ℚ R (((n + 1).choose k : ℚ) / (n + 1 : ℚ)) *
            degenerateDescFactorial lam 1 (n + 1 - k) * degenerateBernoulli lam x k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul, div_eq_inv_mul]
  rw [hterms] at hmul
  exact eq_sub_of_add_eq' hmul

/-- First Carlitz degenerate Bernoulli polynomial:
$\beta_1(\lambda, x) = x + \frac{1}{2}(\lambda - 1)$. -/
theorem degenerateBernoulli_one (lam x : R) :
    degenerateBernoulli lam x 1 = x + algebraMap ℚ R (1 / 2) * (lam - 1) := by
  rw [degenerateBernoulli_eq_sub_sum, Finset.sum_range_one, degenerateDescFactorial_one,
    degenerateBernoulli_zero, mul_one, show (1 + 1 - 0 : ℕ) = 2 by rfl,
    degenerateDescFactorial_two, Nat.choose_zero_right]
  have hhalf : algebraMap ℚ R ((1 : ℚ) / (1 + 1 : ℚ)) = algebraMap ℚ R (1 / 2) := by
    congr 1; norm_num
  rw [Nat.cast_one, hhalf]
  ring

/-- First Carlitz degenerate Bernoulli number:
$\beta_1(\lambda) = \frac{1}{2}(\lambda - 1)$. -/
theorem degenerateBernoulliNum_one (lam : R) :
    degenerateBernoulliNum lam 1 = algebraMap ℚ R (1 / 2) * (lam - 1) := by
  rw [degenerateBernoulliNum_def, degenerateBernoulli_one, zero_add]

/-- Second Carlitz degenerate Bernoulli number:
$\beta_2(\lambda) = \frac{1}{6}(1 - \lambda^2)$. -/
theorem degenerateBernoulliNum_two (lam : R) :
    degenerateBernoulliNum lam 2 = algebraMap ℚ R (1 / 6) * (1 - lam ^ 2) := by
  rw [degenerateBernoulliNum_def, degenerateBernoulli_eq_sub_sum,
    degenerateDescFactorial_zero_arg_succ, Finset.sum_range_succ, Finset.sum_range_one, zero_sub]
  rw [show (2 + 1 - 0 : ℕ) = 3 by rfl, show (2 + 1 - 1 : ℕ) = 2 by rfl,
    show (3 : ℕ) = 2 + 1 by rfl, degenerateDescFactorial_succ, degenerateDescFactorial_two,
    degenerateBernoulli_zero, degenerateBernoulli_one, zero_add]
  have hc0 : (((2 + 1).choose 0 : ℕ) : ℚ) / (((2 : ℕ) : ℚ) + 1) = 1 / 3 := by norm_num
  have hc1 : (((2 + 1).choose 1 : ℕ) : ℚ) / (((2 : ℕ) : ℚ) + 1) = 1 := by norm_num
  rw [hc0, hc1, map_one, one_mul, mul_one]
  have h13 : algebraMap ℚ R (1 / 3) = 2 * algebraMap ℚ R (1 / 6) := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; congr 1; norm_num
  have h12 : algebraMap ℚ R (1 / 2) = 3 * algebraMap ℚ R (1 / 6) := by
    rw [← map_ofNat (algebraMap ℚ R) 3, ← map_mul]; congr 1; norm_num
  rw [h13, h12]
  push_cast
  ring

/-- At $\lambda = 0$, `Bernoulli.degenerateBernoulli` specializes to the classical Bernoulli
polynomial evaluation $B_n(x)$. -/
theorem degenerateBernoulli_zero_left (x : R) (n : ℕ) :
    degenerateBernoulli (0 : R) x n = Polynomial.aeval x (Polynomial.bernoulli n) := by
  let B : R⟦X⟧ :=
    PowerSeries.mk fun k ↦ Polynomial.aeval x ((1 / (k.factorial : ℚ)) • Polynomial.bernoulli k)
  have hB : B * (PowerSeries.exp R - 1) =
      PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp R) :=
    Polynomial.bernoulli_generating_function x
  have hD : PowerSeries.degenerateBernoulliSeries (0 : R) x * (PowerSeries.exp R - 1) =
      PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp R) := by
    simpa [PowerSeries.degExp_zero_left, PowerSeries.rescale_one] using
      PowerSeries.degenerateBernoulliSeries_mul_degExp_sub_one (0 : R) x
  have hexp : PowerSeries.exp R - 1 = PowerSeries.X * PowerSeries.degExpShift (0 : R) := by
    simpa [PowerSeries.degExp_zero_left, PowerSeries.rescale_one] using
      (PowerSeries.X_mul_degExpShift (0 : R)).symm
  have hX : PowerSeries.X * (PowerSeries.degenerateBernoulliSeries (0 : R) x *
      PowerSeries.degExpShift (0 : R)) =
      PowerSeries.X * (B * PowerSeries.degExpShift (0 : R)) := by
    calc
      PowerSeries.X * (PowerSeries.degenerateBernoulliSeries (0 : R) x *
          PowerSeries.degExpShift (0 : R))
          = PowerSeries.degenerateBernoulliSeries (0 : R) x *
              (PowerSeries.X * PowerSeries.degExpShift (0 : R)) := by ring
      _ = PowerSeries.degenerateBernoulliSeries (0 : R) x * (PowerSeries.exp R - 1) := by
            rw [hexp]
      _ = B * (PowerSeries.exp R - 1) := by rw [hD, hB]
      _ = PowerSeries.X * (B * PowerSeries.degExpShift (0 : R)) := by rw [hexp]; ring
  have hshift := PowerSeries.X_mul_inj.mp hX
  have hmul := congr_arg (· * PowerSeries.degenerateBernoulliNumberSeries (0 : R)) hshift
  have hinv : PowerSeries.degExpShift (0 : R) *
      PowerSeries.degenerateBernoulliNumberSeries (0 : R) = 1 := by
    rw [mul_comm, PowerSeries.degenerateBernoulliNumberSeries_mul_degExpShift]
  rw [mul_assoc, hinv, mul_one, mul_assoc, hinv, mul_one] at hmul
  have hc := congr_arg (fun f ↦ algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n f) hmul
  rw [← degenerateBernoulli_def] at hc
  rw [hc]
  simp only [B, PowerSeries.coeff_mk, Algebra.smul_def, Polynomial.algebraMap_eq, map_mul,
    Polynomial.aeval_C]
  rw [← mul_assoc, ← map_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    map_one, one_mul]

/-- At $\lambda = 0$, `Bernoulli.degenerateBernoulliNum` specializes to the classical Bernoulli
number $B_n$. -/
theorem degenerateBernoulliNum_zero_left (n : ℕ) :
    degenerateBernoulliNum (0 : R) n = algebraMap ℚ R (_root_.bernoulli n) := by
  rw [degenerateBernoulliNum_def, degenerateBernoulli_zero_left, ← Polynomial.eval_map_algebraMap,
    Polynomial.eval_zero_map, Polynomial.bernoulli_eval_zero]

end Bernoulli

end CoefficientsAndIdentities

/-! ### Real continuity, classical limit, and analytic generating function -/

namespace Real

open Topology
open scoped NNReal ENNReal

private lemma continuous_degenerateDescFactorial (x : ℝ) (n : ℕ) :
    Continuous (fun lam : ℝ ↦ degenerateDescFactorial lam x n) := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp_rw [degenerateDescFactorial_succ]
    exact ih.mul (continuous_const.sub (continuous_const.mul continuous_id))

/-- For fixed $x \in \mathbb{R}$ and $n \in \mathbb{N}$, the map
$\lambda \mapsto \beta_n(\lambda, x)$ is continuous on $\mathbb{R}$. -/
theorem continuous_degenerateBernoulli (x : ℝ) (n : ℕ) :
    Continuous (fun lam : ℝ ↦ Bernoulli.degenerateBernoulli lam x n) := by
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  have heq : (fun lam : ℝ ↦ Bernoulli.degenerateBernoulli lam x n) =
      fun lam : ℝ ↦ degenerateDescFactorial lam x n -
        ∑ k ∈ Finset.range n,
          (((n + 1).choose k : ℝ) / (n + 1 : ℝ)) *
            degenerateDescFactorial lam 1 (n + 1 - k) *
            Bernoulli.degenerateBernoulli lam x k := by
    ext lam
    rw [Bernoulli.degenerateBernoulli_eq_sub_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eq_ratCast]; push_cast; rfl
  have hsum : ∀ m ≤ n, Continuous fun lam : ℝ ↦
      ∑ k ∈ Finset.range m,
        (((n + 1).choose k : ℝ) / (n + 1 : ℝ)) *
          degenerateDescFactorial lam 1 (n + 1 - k) *
          Bernoulli.degenerateBernoulli lam x k := fun m hm ↦ by
    induction m with
    | zero => simp [continuous_const]
    | succ m ihm =>
      simp_rw [Finset.sum_range_succ]
      exact (ihm (Nat.le_of_succ_le hm)).add
        ((continuous_const.mul (continuous_degenerateDescFactorial 1 (n + 1 - m))).mul
          (ih m hm))
  rw [heq]
  exact (continuous_degenerateDescFactorial x n).sub (hsum n le_rfl)

/-- Classical limit $\lim_{\lambda \to 0} \beta_n(\lambda, x) = B_n(x)$ for every $x \in
\mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem tendsto_degenerateBernoulli_zero (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ Bernoulli.degenerateBernoulli lam x n) (𝓝 0)
      (𝓝 (Polynomial.aeval x (Polynomial.bernoulli n))) := by
  simpa [Bernoulli.degenerateBernoulli_zero_left] using
    (Real.continuous_degenerateBernoulli x n).tendsto 0

/-- Classical limit $\lim_{\lambda \to 0} \beta_n(\lambda) = B_n$ for every
$n \in \mathbb{N}$. -/
theorem tendsto_degenerateBernoulliNum_zero (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ Bernoulli.degenerateBernoulliNum lam n) (𝓝 0)
      (𝓝 (_root_.bernoulli n : ℝ)) := by
  simpa [Bernoulli.degenerateBernoulliNum_def, ← Polynomial.eval_map_algebraMap,
    Polynomial.eval_zero_map, Polynomial.bernoulli_eval_zero] using
    Real.tendsto_degenerateBernoulli_zero 0 n

/-- The real exponential generating function of the Carlitz degenerate Bernoulli polynomials,
equal to $1$ at $t = 0$ and $\frac{t}{e_\lambda^1(t) - 1} e_\lambda^x(t)$ for $t \neq 0$. -/
noncomputable def degenerateBernoulliGenFun (lam x t : ℝ) : ℝ :=
  if t = 0 then 1 else t / (Real.degenerateExp lam 1 t - 1) * Real.degenerateExp lam x t

/-- Definitional formula for `Real.degenerateBernoulliGenFun`. -/
theorem degenerateBernoulliGenFun_def (lam x t : ℝ) :
    Real.degenerateBernoulliGenFun lam x t =
      if t = 0 then 1 else t / (Real.degenerateExp lam 1 t - 1) * Real.degenerateExp lam x t := rfl

/-- At $t = 0$, `Real.degenerateBernoulliGenFun` evaluates to $1$. -/
@[simp, grind =]
theorem degenerateBernoulliGenFun_zero (lam x : ℝ) :
    Real.degenerateBernoulliGenFun lam x 0 = 1 := by
  simp [degenerateBernoulliGenFun_def]

/-- Away from $t = 0$, `Real.degenerateBernoulliGenFun` equals
$\frac{t}{e_\lambda^1(t) - 1} e_\lambda^x(t)$. -/
theorem degenerateBernoulliGenFun_of_ne_zero (lam x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    Real.degenerateBernoulliGenFun lam x t =
      t / (Real.degenerateExp lam 1 t - 1) * Real.degenerateExp lam x t := by
  simp [degenerateBernoulliGenFun_def, ht]

private lemma abs_mul_lt_one_of_lt_inv_norm_add_one {lam t : ℝ} (ht : |t| < (|lam| + 1)⁻¹) :
    |lam * t| < 1 := by
  have hpos : 0 < |lam| + 1 := by positivity
  have hmul : (|lam| + 1) * |t| < 1 := calc
    (|lam| + 1) * |t| < (|lam| + 1) * (|lam| + 1)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hpos.ne'
  rw [abs_mul]
  nlinarith [abs_nonneg t]

private lemma hasFPowerSeriesOnBall_degenerateExp (lam x : ℝ) :
    HasFPowerSeriesOnBall (Real.degenerateExp lam x)
      (.ofScalars ℝ fun k ↦ degenerateDescFactorial lam x k / (k.factorial : ℝ))
      0 (((‖lam‖₊ + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  let r0 : ℝ≥0 := (‖lam‖₊ + 1)⁻¹
  let p := FormalMultilinearSeries.ofScalars ℝ
    fun k ↦ degenerateDescFactorial lam x k / (k.factorial : ℝ)
  have hr0_pos : (0 : ℝ≥0) < r0 := by dsimp only [r0]; positivity
  have hrad : (r0 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_real : (r : ℝ) < (|lam| + 1)⁻¹ := by
      simpa [r0, Real.norm_eq_abs] using (mod_cast hr : (r : ℝ) < r0)
    have hlt : |lam * (r : ℝ)| < 1 := abs_mul_lt_one_of_lt_inv_norm_add_one
      (by simpa [abs_of_nonneg r.coe_nonneg] using hr_real)
    have hnorm := (Real.hasSum_degenerateExp (x := x) hlt).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at hnorm
    refine p.le_radius_of_tendsto (l := 0) (hnorm.congr fun n ↦ ?_)
    dsimp only [p]
    simp only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_div, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg r.coe_nonneg n), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    ring
  refine ⟨hrad, ENNReal.coe_pos.mpr hr0_pos, fun {y} hy ↦ ?_⟩
  rw [zero_add]
  have hy_lt : |y| < (|lam| + 1)⁻¹ := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr0_pos)]
      at hy
    simpa [r0, coe_nnNorm, Real.norm_eq_abs] using hy
  have hlt := abs_mul_lt_one_of_lt_inv_norm_add_one hy_lt
  exact (Real.hasSum_degenerateExp hlt).congr_fun fun k ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; ring

private lemma taylorSeries_degenerateExp (lam x : ℝ) :
    TauCeti.taylorSeries (Real.degenerateExp lam x) 0 = PowerSeries.degExp lam x := by
  have hp := (hasFPowerSeriesOnBall_degenerateExp lam x).hasFPowerSeriesAt
  ext k
  rw [hp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_degExp,
    Algebra.smul_def, eq_ratCast]
  push_cast; ring

private lemma analyticAt_dslope_degenerateExp_one (lam : ℝ) :
    AnalyticAt ℝ (dslope (Real.degenerateExp lam 1) 0) 0 ∧
      dslope (Real.degenerateExp lam 1) 0 0 = 1 ∧
      TauCeti.taylorSeries (dslope (Real.degenerateExp lam 1) 0) 0 =
        PowerSeries.degExpShift lam := by
  have hd := (hasFPowerSeriesOnBall_degenerateExp lam 1).hasFPowerSeriesAt.dslope_fslope
  have h0 : dslope (Real.degenerateExp lam 1) 0 0 = 1 := by
    rw [← hd.coeff_zero 1, ← FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff_fslope,
      FormalMultilinearSeries.coeff_ofScalars, degenerateDescFactorial_one, Nat.factorial_one,
      Nat.cast_one, div_one]
  refine ⟨hd.analyticAt, h0, ?_⟩
  ext k
  rw [hd.coeff_taylorSeries, FormalMultilinearSeries.coeff_fslope,
    FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_degExpShift, eq_ratCast]
  push_cast; ring

private lemma degenerateBernoulliGenFun_eq_inv_dslope_mul (lam x : ℝ) :
    Real.degenerateBernoulliGenFun lam x =
      (dslope (Real.degenerateExp lam 1) 0)⁻¹ * Real.degenerateExp lam x := by
  ext t
  simp only [Pi.mul_apply, Pi.inv_apply]
  by_cases ht : t = 0
  · subst ht
    rw [Real.degenerateBernoulliGenFun_zero,
      (analyticAt_dslope_degenerateExp_one lam).2.1, inv_one, one_mul,
      Real.degenerateExp_zero_arg]
  · rw [Real.degenerateBernoulliGenFun_of_ne_zero lam x ht, dslope_of_ne _ ht, slope_def_field,
      sub_zero, Real.degenerateExp_zero_arg, inv_div]

private lemma taylorSeries_degenerateBernoulliGenFun (lam x : ℝ) :
    TauCeti.taylorSeries (Real.degenerateBernoulliGenFun lam x) 0 =
      PowerSeries.degenerateBernoulliSeries lam x := by
  obtain ⟨ha_g, hg0, htg⟩ := analyticAt_dslope_degenerateExp_one lam
  have ha_inv : AnalyticAt ℝ (dslope (Real.degenerateExp lam 1) 0)⁻¹ 0 :=
    ha_g.inv (by rw [hg0]; exact one_ne_zero)
  have hev : ((dslope (Real.degenerateExp lam 1) 0)⁻¹ * dslope (Real.degenerateExp lam 1) 0) =ᶠ[𝓝 0]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    filter_upwards [ha_g.continuousAt.eventually_ne (by rw [hg0]; exact one_ne_zero)] with t ht
    exact inv_mul_cancel₀ ht
  have hprod :
      TauCeti.taylorSeries (dslope (Real.degenerateExp lam 1) 0)⁻¹ 0 *
          TauCeti.taylorSeries (dslope (Real.degenerateExp lam 1) 0) 0 = 1 := by
    rw [← TauCeti.taylorSeries_mul ha_inv ha_g, TauCeti.taylorSeries_congr hev,
      TauCeti.taylorSeries_const, map_one]
  have hts_inv :
      TauCeti.taylorSeries (dslope (Real.degenerateExp lam 1) 0)⁻¹ 0 =
        PowerSeries.degenerateBernoulliNumberSeries lam := by
    have hmul := congr_arg (· * PowerSeries.degenerateBernoulliNumberSeries lam) hprod
    rw [htg, mul_assoc, mul_comm (PowerSeries.degExpShift lam),
      PowerSeries.degenerateBernoulliNumberSeries_mul_degExpShift, mul_one, one_mul] at hmul
    exact hmul
  rw [degenerateBernoulliGenFun_eq_inv_dslope_mul lam x,
    TauCeti.taylorSeries_mul ha_inv (hasFPowerSeriesOnBall_degenerateExp lam x).analyticAt,
    hts_inv, taylorSeries_degenerateExp, PowerSeries.degenerateBernoulliSeries_def]

/-- For all $\lambda, x \in \mathbb{R}$, the generating function
$t \mapsto \mathrm{degenerateBernoulliGenFun}(\lambda, x, t)$ is real analytic at $t = 0$. -/
theorem analyticAt_degenerateBernoulliGenFun_zero (lam x : ℝ) :
    AnalyticAt ℝ (Real.degenerateBernoulliGenFun lam x) 0 := by
  obtain ⟨ha_g, hg0, _⟩ := analyticAt_dslope_degenerateExp_one lam
  rw [degenerateBernoulliGenFun_eq_inv_dslope_mul]
  exact (ha_g.inv (by rw [hg0]; exact one_ne_zero)).mul
    (hasFPowerSeriesOnBall_degenerateExp lam x).analyticAt

/-- Convergent Taylor expansion of `Real.degenerateBernoulliGenFun lam x` around $t = 0$:
there exists $r > 0$ such that for all $|t| < r$,
$\sum_{n=0}^\infty \beta_n(\lambda, x) \frac{t^n}{n!} =
\mathrm{degenerateBernoulliGenFun}(\lambda, x, t)$. -/
theorem eventually_hasSum_degenerateBernoulli (lam x : ℝ) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun n : ℕ ↦ Bernoulli.degenerateBernoulli lam x n * t ^ n / (n.factorial : ℝ))
        (Real.degenerateBernoulliGenFun lam x t) := by
  obtain ⟨p, r, hp⟩ := analyticAt_degenerateBernoulliGenFun_zero lam x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Metric.eball_mem_nhds (0 : ℝ) hp.r_pos)
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have ht_mem : t ∈ Metric.eball (0 : ℝ) r :=
    hball (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  have hs := hp.hasSum ht_mem
  rw [zero_add] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, ← hp.hasFPowerSeriesAt.coeff_taylorSeries,
    taylorSeries_degenerateBernoulliGenFun, PowerSeries.coeff_degenerateBernoulliSeries, eq_ratCast]
  push_cast; ring

/-- Punctured-neighborhood Taylor expansion of `Real.degenerateBernoulliGenFun`:
there exists $r > 0$ such that for all $t \neq 0$ with $|t| < r$,
$\sum_{n=0}^\infty \beta_n(\lambda, x) \frac{t^n}{n!} =
\frac{t}{e_\lambda^1(t) - 1} e_\lambda^x(t)$. -/
theorem eventually_hasSum_degenerateBernoulli_ne_zero (lam x : ℝ) :
    ∃ r > 0, ∀ t : ℝ, t ≠ 0 → |t| < r →
      HasSum (fun n : ℕ ↦ Bernoulli.degenerateBernoulli lam x n * t ^ n / (n.factorial : ℝ))
        (t / (Real.degenerateExp lam 1 t - 1) * Real.degenerateExp lam x t) := by
  obtain ⟨r, hr, hsum⟩ := eventually_hasSum_degenerateBernoulli lam x
  exact ⟨r, hr, fun t ht0 ht ↦ by
    simpa [Real.degenerateBernoulliGenFun_of_ne_zero lam x ht0] using hsum t ht⟩

end Real

/-! ### Non-vacuity and sharpness witnesses -/

namespace Bernoulli

/-- Non-vacuity and sharpness witness on $\mathbb{Q}$, $\mathbb{Q}\llbracket X \rrbracket$, and
$\mathbb{R}$: exhibits explicit evaluations and $\lambda$-separation for Carlitz degenerate
Bernoulli polynomials, numbers, and formal generating series, together with sharpness of $t \neq 0$
when evaluating $\frac{t}{e_\lambda^1(t) - 1} e_\lambda^x(t)$ directly at $t = 0$. -/
theorem exists_degenerateBernoulli_witness :
    Nontrivial ℚ ∧ Nontrivial ℝ ∧
      degenerateBernoulli (2 : ℚ) 3 1 = 7 / 2 ∧
      degenerateBernoulli (0 : ℚ) 3 1 = 5 / 2 ∧
      degenerateBernoulliNum (2 : ℚ) 1 = 1 / 2 ∧
      degenerateBernoulliNum (0 : ℚ) 1 = -1 / 2 ∧
      degenerateBernoulliNum (2 : ℚ) 2 = -1 / 2 ∧
      degenerateBernoulliNum (0 : ℚ) 2 = 1 / 6 ∧
      degenerateBernoulli (2 : ℝ) 3 1 = 7 / 2 ∧
      degenerateBernoulli (0 : ℝ) 3 1 = 5 / 2 ∧
      degenerateBernoulli (2 : ℚ) 3 1 ≠ degenerateBernoulli (0 : ℚ) 3 1 ∧
      PowerSeries.degenerateBernoulliSeries (2 : ℚ) 3 ≠
        PowerSeries.degenerateBernoulliSeries (0 : ℚ) 3 ∧
      (0 : ℝ) / (Real.degenerateExp 2 1 0 - 1) * Real.degenerateExp 2 3 0 = 0 ∧
      (∑' n : ℕ,
        degenerateBernoulli (2 : ℝ) 3 n * (0 : ℝ) ^ n / (n.factorial : ℝ)) = 1 ∧
      (0 : ℝ) ≠ 1 := by
  have hq2 : degenerateBernoulli (2 : ℚ) 3 1 = 7 / 2 := by rw [degenerateBernoulli_one]; norm_num
  have hq0 : degenerateBernoulli (0 : ℚ) 3 1 = 5 / 2 := by rw [degenerateBernoulli_one]; norm_num
  have hps : PowerSeries.degenerateBernoulliSeries (2 : ℚ) 3 ≠
      PowerSeries.degenerateBernoulliSeries (0 : ℚ) 3 := fun h ↦ by
    have hc := congr_arg (PowerSeries.coeff 1) h
    rw [PowerSeries.coeff_degenerateBernoulliSeries, PowerSeries.coeff_degenerateBernoulliSeries]
      at hc
    norm_num [hq2, hq0] at hc
  have htsum :
      (∑' n : ℕ, degenerateBernoulli (2 : ℝ) 3 n * (0 : ℝ) ^ n / (n.factorial : ℝ)) = 1 := by
    rw [tsum_eq_single 0] <;> simp +contextual [zero_pow]
  refine ⟨inferInstance, inferInstance, hq2, hq0,
    by rw [degenerateBernoulliNum_one]; norm_num, by rw [degenerateBernoulliNum_one]; norm_num,
    by rw [degenerateBernoulliNum_two]; norm_num, by rw [degenerateBernoulliNum_two]; norm_num,
    by rw [degenerateBernoulli_one, eq_ratCast]; norm_num,
    by rw [degenerateBernoulli_one, eq_ratCast]; norm_num,
    by rw [hq2, hq0]; norm_num, hps, by simp, htsum, zero_ne_one⟩

end Bernoulli

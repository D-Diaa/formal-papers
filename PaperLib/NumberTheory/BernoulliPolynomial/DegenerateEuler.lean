module

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.NumberTheory.BernoulliPolynomial.DegenerateBernoulli
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating

/-!
# Carlitz Degenerate Euler Polynomials and Reciprocal-Integer Taylor Identities

This module develops Carlitz's degenerate Euler generating series, numbers, and polynomials over
arbitrary commutative $\mathbb{Q}$-algebras under standard Lean axioms, together with the exact
binomial power identity and rescaled Taylor generating identities for both degenerate Bernoulli and
degenerate Euler numbers at reciprocal-integer parameters $\lambda = 1 / m$ ($m \in \mathbb{N}$,
$m > 0$). Given a commutative $\mathbb{Q}$-algebra $R$ and parameter $\lambda \in R$, the formal
degenerate exponential $e_\lambda^x(X) = \sum_{k=0}^\infty (x)_{k,\lambda} X^k / k!$ defines
$$
  \frac{2}{e_\lambda^1(X) + 1}\, e_\lambda^x(X)
    = \sum_{n=0}^\infty \mathcal{E}_n(\lambda, x) \frac{X^n}{n!} \in R\llbracket X \rrbracket,
$$
constructed algebraically via `PowerSeries.invOfUnit` without analytic inversion, and specializing
at $\lambda = 0$ to `PowerSeries.eulerPoly` and `Polynomial.euler`.

## Main declarations

- `PowerSeries.degenerateEulerPoly`: formal exponential generating series
  $\mathcal{E}_\lambda(x, X)$ with functional equation
  $(e_\lambda^1(X) + 1)\mathcal{E}_\lambda(x, X) = 2 e_\lambda^x(X)$, mean-difference law,
  ring-homomorphism functoriality, and $\lambda = 0$ specialization to `PowerSeries.eulerPoly`.
- `Bernoulli.degenerateEulerNumber`: Carlitz degenerate Euler numbers $\mathcal{E}_n(\lambda)$,
  coefficient extraction, functoriality, $\lambda = 0$ reduction, and closed forms for
  $n = 0, 1, 2$.
- `Polynomial.degenerateEuler`: Carlitz degenerate Euler polynomials $\mathcal{E}_n(\lambda, X)$ in
  $R[X]$, generating-series coefficient identities, $\lambda = 0$ specialization to
  `Polynomial.euler`, mean-difference equation, and Chu--Vandermonde addition formula.
- `PowerSeries.degExp_one_div_natCast`, `PowerSeries.degExp_one_div_zero_ne_one`,
  `PowerSeries.one_sub_one_sub_X_pow_mul_degenerateBernoulliNum`,
  `PowerSeries.one_add_one_sub_X_pow_mul_degenerateEuler`: exact binomial power formula
  $e_{1/m}^1(X) = (1 + \frac{1}{m} X)^m$ for $m > 0$ (with sharpness witness at $m = 0$) and
  rescaled Taylor generating series identities at $\lambda = 1 / m$.
-/

public section

open Finset Polynomial
open scoped PowerSeries

private lemma natCast_factorial_mul_inv {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹ = 1 := by
  rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

private lemma inv_mul_natCast_factorial {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.factorial : R) = 1 := by
  rw [mul_comm, natCast_factorial_mul_inv]

/-! ### Formal power series generating function for degenerate Euler polynomials -/

namespace PowerSeries

section GeneratingSeries

private lemma map_invOfUnit_one {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {φ : R⟦X⟧} (hφ : constantCoeff φ = 1) :
    map f (invOfUnit φ 1) = invOfUnit (map f φ) 1 := by
  have hmap : constantCoeff (map f φ) = (↑(1 : Sˣ) : S) := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hφ, map_one,
      Units.val_one]
  have hφ' : constantCoeff φ = (↑(1 : Rˣ) : R) := by rw [hφ, Units.val_one]
  calc map f (invOfUnit φ 1)
    _ = (invOfUnit (map f φ) 1 * map f φ) * map f (invOfUnit φ 1) := by
          rw [invOfUnit_mul _ 1 hmap, one_mul]
    _ = invOfUnit (map f φ) 1 * map f (φ * invOfUnit φ 1) := by rw [map_mul, mul_assoc]
    _ = invOfUnit (map f φ) 1 := by rw [mul_invOfUnit _ 1 hφ', map_one, mul_one]

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

private lemma isUnit_degExp_add_one (lam : R) : IsUnit (degExp lam 1 + 1) := by
  rw [isUnit_iff_constantCoeff, map_add, constantCoeff_degExp, map_one, one_add_one_eq_two]
  simpa only [map_ofNat] using (by norm_num : IsUnit (2 : ℚ)).map (algebraMap ℚ R)

private lemma constantCoeff_half_degExp_add_one (lam : R) :
    constantCoeff ((1 / 2 : ℚ) • (degExp lam 1 + 1)) = 1 := by
  rw [constantCoeff_smul, map_add, constantCoeff_degExp, map_one, Algebra.smul_def,
    one_add_one_eq_two, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num

private lemma two_mul_half_degExp_add_one (lam : R) :
    (2 : R⟦X⟧) * ((1 / 2 : ℚ) • (degExp lam 1 + 1)) = degExp lam 1 + 1 := by
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply, ← map_ofNat C 2, ← mul_assoc, ← map_mul,
    ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num

/-- Formal exponential generating series $\frac{2}{e_\lambda^1(X) + 1} e_\lambda^x(X) \in
R\llbracket X \rrbracket$ of Carlitz's degenerate Euler polynomials. -/
noncomputable def degenerateEulerPoly (lam x : R) : R⟦X⟧ :=
  PowerSeries.invOfUnit ((1 / 2 : ℚ) • (PowerSeries.degExp lam 1 + 1)) 1 *
    PowerSeries.degExp lam x

/-- Unfolding identity for `PowerSeries.degenerateEulerPoly`. -/
theorem degenerateEulerPoly_def (lam x : R) :
    degenerateEulerPoly lam x =
      PowerSeries.invOfUnit ((1 / 2 : ℚ) • (PowerSeries.degExp lam 1 + 1)) 1 *
        PowerSeries.degExp lam x := by rfl

@[simp, grind =] theorem constantCoeff_degenerateEulerPoly (lam x : R) :
    constantCoeff (degenerateEulerPoly lam x) = 1 := by
  rw [degenerateEulerPoly_def, map_mul, constantCoeff_invOfUnit, constantCoeff_degExp, inv_one,
    Units.val_one, mul_one]

/-- Factorization $\mathcal{E}_\lambda(x, X) = \mathcal{E}_\lambda(0, X)\, e_\lambda^x(X)$. -/
theorem degenerateEulerPoly_eq_mul_degExp (lam x : R) :
    degenerateEulerPoly lam x = degenerateEulerPoly lam 0 * degExp lam x := by
  rw [degenerateEulerPoly_def, degenerateEulerPoly_def, degExp_zero_right, mul_one]

/-- Defining identity $(e_\lambda^1(X) + 1)\,\mathcal{E}_\lambda(x, X) = 2\, e_\lambda^x(X)$. -/
theorem degExp_add_one_mul_degenerateEulerPoly (lam x : R) :
    (degExp lam 1 + 1) * degenerateEulerPoly lam x = 2 * degExp lam x := by
  have h1 : constantCoeff ((1 / 2 : ℚ) • (degExp lam 1 + 1)) = (↑(1 : Rˣ) : R) := by
    rw [constantCoeff_half_degExp_add_one, Units.val_one]
  calc (degExp lam 1 + 1) * degenerateEulerPoly lam x
    _ = (2 * ((1 / 2 : ℚ) • (degExp lam 1 + 1))) *
          (invOfUnit ((1 / 2 : ℚ) • (degExp lam 1 + 1)) 1 * degExp lam x) := by
          rw [two_mul_half_degExp_add_one, degenerateEulerPoly_def]
    _ = 2 * (((1 / 2 : ℚ) • (degExp lam 1 + 1)) *
          invOfUnit ((1 / 2 : ℚ) • (degExp lam 1 + 1)) 1) * degExp lam x := by ring
    _ = 2 * degExp lam x := by rw [mul_invOfUnit _ 1 h1, mul_one]

/-- Functional equation at $0$: $(e_\lambda^1(X) + 1)\,\mathcal{E}_\lambda(0, X) = 2$. -/
theorem degExp_add_one_mul_degenerateEulerPoly_zero (lam : R) :
    (degExp lam 1 + 1) * degenerateEulerPoly lam 0 = 2 := by
  simpa using degExp_add_one_mul_degenerateEulerPoly lam 0

/-- Mean difference identity
$\mathcal{E}_\lambda(x + 1, X) + \mathcal{E}_\lambda(x, X) = 2\, e_\lambda^x(X)$. -/
theorem degenerateEulerPoly_add_one_add (lam x : R) :
    degenerateEulerPoly lam (x + 1) + degenerateEulerPoly lam x = 2 * degExp lam x := by
  rw [← degExp_add_one_mul_degenerateEulerPoly,
    degenerateEulerPoly_eq_mul_degExp lam (x + 1),
    degenerateEulerPoly_eq_mul_degExp lam x, degExp_add lam x 1]; ring

@[simp, grind =] theorem map_degenerateEulerPoly (f : R →+* S) (lam x : R) :
    map f (degenerateEulerPoly lam x) = degenerateEulerPoly (f lam) (f x) := by
  have hsmul : map f ((1 / 2 : ℚ) • (degExp lam 1 + 1)) =
      (1 / 2 : ℚ) • (degExp (f lam) 1 + 1) := by
    ext k; simp [Algebra.smul_def, RingHom.map_rat_algebraMap]
  rw [degenerateEulerPoly_def, degenerateEulerPoly_def, map_mul,
    map_invOfUnit_one f (constantCoeff_half_degExp_add_one lam), hsmul, map_degExp]

@[simp, grind =] theorem degenerateEulerPoly_zero_left (x : R) :
    degenerateEulerPoly (0 : R) x = eulerPoly x := by
  have h1 := degExp_add_one_mul_degenerateEulerPoly (0 : R) x
  have h2 := exp_add_one_mul_eulerPoly x
  rw [degExp_zero_left, degExp_zero_left, rescale_one, RingHom.id_apply] at h1
  have hu : IsUnit (exp R + 1) := by
    simpa [degExp_zero_left, rescale_one] using isUnit_degExp_add_one (0 : R)
  exact hu.mul_right_injective (h1.trans h2.symm)

end GeneratingSeries
end PowerSeries

/-! ### Carlitz degenerate Euler numbers -/

namespace Bernoulli
section EulerNumbers

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

/-- Carlitz's $n$-th degenerate Euler number $\mathcal{E}_n(\lambda) \in R$. -/
noncomputable def degenerateEulerNumber (lam : R) (n : ℕ) : R :=
  (n.factorial : R) * PowerSeries.coeff n (PowerSeries.degenerateEulerPoly lam 0)

/-- Unfolding identity for `Bernoulli.degenerateEulerNumber`. -/
theorem degenerateEulerNumber_def (lam : R) (n : ℕ) :
    degenerateEulerNumber lam n =
      (n.factorial : R) * PowerSeries.coeff n (PowerSeries.degenerateEulerPoly lam 0) := by rfl

/-- Ring homomorphisms preserve `Bernoulli.degenerateEulerNumber`. -/
theorem map_degenerateEulerNumber (f : R →+* S) (lam : R) (n : ℕ) :
    f (degenerateEulerNumber lam n) = degenerateEulerNumber (f lam) n := by
  rw [degenerateEulerNumber_def, degenerateEulerNumber_def, map_mul, map_natCast,
    ← PowerSeries.coeff_map, PowerSeries.map_degenerateEulerPoly, map_zero]

@[simp, grind =] theorem degenerateEulerNumber_zero_left (n : ℕ) :
    degenerateEulerNumber (0 : R) n = Polynomial.aeval (0 : R) (Polynomial.euler n) := by
  rw [degenerateEulerNumber_def, PowerSeries.degenerateEulerPoly_zero_left,
    PowerSeries.coeff_eulerPoly, Algebra.smul_def, ← mul_assoc, natCast_factorial_mul_inv,
    one_mul]

@[simp, grind =] theorem degenerateEulerNumber_zero (lam : R) :
    degenerateEulerNumber lam 0 = 1 := by
  rw [degenerateEulerNumber_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_degenerateEulerPoly]

@[simp, grind =] theorem degenerateEulerNumber_one (lam : R) :
    degenerateEulerNumber lam 1 = algebraMap ℚ R (-1 / 2) := by
  have hmul := congrArg (PowerSeries.coeff 1)
    (PowerSeries.degExp_add_one_mul_degenerateEulerPoly_zero lam)
  rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hmul
  norm_num [Finset.sum_range_succ, PowerSeries.coeff_degExp, PowerSeries.coeff_one,
    PowerSeries.coeff_zero_eq_constantCoeff] at hmul
  rw [degenerateEulerNumber_def, Nat.factorial_one, Nat.cast_one, one_mul,
    show algebraMap ℚ R (-1 / 2) = -algebraMap ℚ R (1 / 2) by rw [← map_neg]; norm_num]
  have hu : (2 : R) * algebraMap ℚ R (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  linear_combination algebraMap ℚ R (1 / 2) * hmul -
    PowerSeries.coeff 1 (PowerSeries.degenerateEulerPoly lam 0) * hu

/-- Second degenerate Euler number: $\mathcal{E}_2(\lambda) = \frac{1}{2} \lambda$. -/
theorem degenerateEulerNumber_two (lam : R) :
    degenerateEulerNumber lam 2 = algebraMap ℚ R (1 / 2) * lam := by
  have hmul := congrArg (PowerSeries.coeff 2)
    (PowerSeries.degExp_add_one_mul_degenerateEulerPoly_zero lam)
  have hc1 : PowerSeries.coeff 1 (PowerSeries.degenerateEulerPoly lam 0) =
      algebraMap ℚ R (-1 / 2) := by
    simpa [degenerateEulerNumber_def] using degenerateEulerNumber_one lam
  rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hmul
  norm_num [Finset.sum_range_succ, PowerSeries.coeff_degExp, PowerSeries.coeff_one,
    Algebra.smul_def, degenerateDescFactorial_two, hc1,
    PowerSeries.coeff_zero_eq_constantCoeff] at hmul
  rw [degenerateEulerNumber_def, show (2 : ℕ).factorial = 2 from rfl, Nat.cast_ofNat]
  linear_combination hmul

end EulerNumbers
end Bernoulli

/-! ### Carlitz degenerate Euler polynomials -/

namespace Polynomial
section DegenerateEulerPolynomial

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

/-- Carlitz's $n$-th degenerate Euler polynomial $\mathcal{E}_n(\lambda, X) \in R[X]$. -/
noncomputable def degenerateEuler (lam : R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1),
    C ((n.choose k : R) * Bernoulli.degenerateEulerNumber lam (n - k)) *
      degenerateDescPochhammer R lam k

/-- Unfolding identity for `Polynomial.degenerateEuler`. -/
theorem degenerateEuler_def (lam : R) (n : ℕ) :
    degenerateEuler lam n =
      ∑ k ∈ Finset.range (n + 1),
        C ((n.choose k : R) * Bernoulli.degenerateEulerNumber lam (n - k)) *
          degenerateDescPochhammer R lam k := by rfl

/-- Evaluation formula for `Polynomial.degenerateEuler` via degenerate falling factorials. -/
theorem eval_degenerateEuler (lam x : R) (n : ℕ) :
    (degenerateEuler lam n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * Bernoulli.degenerateEulerNumber lam (n - k) *
          degenerateDescFactorial lam x k := by simp [degenerateEuler_def, eval_finsetSum]

@[simp, grind =] theorem eval_zero_degenerateEuler (lam : R) (n : ℕ) :
    (degenerateEuler lam n).eval 0 = Bernoulli.degenerateEulerNumber lam n := by
  rw [eval_degenerateEuler, Finset.sum_range_succ']; simp

@[simp, grind =] theorem map_degenerateEuler (f : R →+* S) (lam : R) (n : ℕ) :
    (degenerateEuler lam n).map f = degenerateEuler (f lam) n := by
  rw [degenerateEuler_def, degenerateEuler_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, map_mul, map_natCast,
    Bernoulli.map_degenerateEulerNumber, map_degenerateDescPochhammer]

@[simp, grind =] theorem degenerateEuler_zero (lam : R) : degenerateEuler lam 0 = 1 := by
  simp [degenerateEuler_def]

/-- First degenerate Euler polynomial: $\mathcal{E}_1(\lambda, X) = X - \frac{1}{2}$. -/
theorem degenerateEuler_one (lam : R) :
    degenerateEuler lam 1 = X - C (algebraMap ℚ R (1 / 2)) := by
  rw [degenerateEuler_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    Bernoulli.degenerateEulerNumber_one, degenerateDescPochhammer_zero, mul_one, Nat.choose_self,
    Nat.sub_self, Bernoulli.degenerateEulerNumber_zero, map_one, degenerateDescPochhammer_one]
  have hneg : algebraMap ℚ R (-1 / 2) = -algebraMap ℚ R (1 / 2) := by rw [← map_neg]; norm_num
  rw [hneg, map_neg]; ring

end DegenerateEulerPolynomial
end Polynomial

private lemma coeff_mul_degExp_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (φ : R⟦X⟧) (lam x : R) (n : ℕ) :
    PowerSeries.coeff n (φ * PowerSeries.degExp lam x) =
      (n.factorial : ℚ)⁻¹ •
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (((n - k).factorial : R) * PowerSeries.coeff (n - k) φ) *
            degenerateDescFactorial lam x k := by
  rw [mul_comm φ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [PowerSeries.coeff_degExp, Algebra.smul_def, Algebra.smul_def]
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrat : (k.factorial : ℚ)⁻¹ =
      (n.factorial : ℚ)⁻¹ * (n.choose k : ℚ) * ((n - k).factorial : ℚ) := by
    field_simp [hk0, hn0]; linarith
  have hmap : algebraMap ℚ R (k.factorial : ℚ)⁻¹ =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.choose k : R) * ((n - k).factorial : R) := by
    rw [hrat, map_mul, map_mul, map_natCast, map_natCast]
  rw [hmap]; ring

namespace PowerSeries
section EulerCoeffBridges

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Extracting the $n$-th coefficient of `PowerSeries.degenerateEulerPoly lam 0` yields
$(n!)^{-1} \mathcal{E}_n(\lambda)$. -/
theorem coeff_degenerateEulerPoly_zero (lam : R) (n : ℕ) :
    coeff n (degenerateEulerPoly lam 0) =
      (n.factorial : ℚ)⁻¹ • Bernoulli.degenerateEulerNumber lam n := by
  rw [Bernoulli.degenerateEulerNumber_def, Algebra.smul_def, ← mul_assoc,
    inv_mul_natCast_factorial, one_mul]

@[simp, grind =] theorem coeff_degenerateEulerPoly (lam x : R) (n : ℕ) :
    coeff n (degenerateEulerPoly lam x) =
      (n.factorial : ℚ)⁻¹ • (Polynomial.degenerateEuler lam n).eval x := by
  rw [degenerateEulerPoly_eq_mul_degExp, coeff_mul_degExp_eq, Polynomial.eval_degenerateEuler]
  rfl

/-- Multiplying the $n$-th coefficient of `PowerSeries.degenerateEulerPoly lam x` by $n!$
yields $\mathcal{E}_n(\lambda, x)$. -/
theorem factorial_mul_coeff_degenerateEulerPoly (lam x : R) (n : ℕ) :
    (n.factorial : R) * coeff n (degenerateEulerPoly lam x) =
      (Polynomial.degenerateEuler lam n).eval x := by
  rw [coeff_degenerateEulerPoly, Algebra.smul_def, ← mul_assoc, natCast_factorial_mul_inv,
    one_mul]

end EulerCoeffBridges
end PowerSeries

namespace Polynomial
section DegenerateEulerIdentities

variable {R : Type*} [CommRing R] [Algebra ℚ R]

@[simp, grind =] theorem degenerateEuler_zero_rat (n : ℕ) :
    degenerateEuler (0 : ℚ) n = Polynomial.euler n := by
  refine Polynomial.funext fun x ↦ ?_
  rw [← PowerSeries.factorial_mul_coeff_degenerateEulerPoly,
    PowerSeries.degenerateEulerPoly_zero_left, PowerSeries.coeff_eulerPoly, smul_eq_mul,
    aeval_def, Algebra.algebraMap_self, eval₂_id,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Over any commutative $\mathbb{Q}$-algebra $R$, `Polynomial.degenerateEuler (0 : R) n` is the
base-changed classical Euler polynomial. -/
theorem degenerateEuler_zero_left (n : ℕ) :
    degenerateEuler (0 : R) n = (Polynomial.euler n).map (algebraMap ℚ R) := by
  rw [← degenerateEuler_zero_rat n, map_degenerateEuler, map_zero]

/-- Defining mean difference identity for degenerate Euler polynomials:
$\mathcal{E}_n(\lambda, x + 1) + \mathcal{E}_n(\lambda, x) = 2 (x)_{n,\lambda}$. -/
theorem eval_degenerateEuler_add_one_add (lam x : R) (n : ℕ) :
    (degenerateEuler lam n).eval (x + 1) + (degenerateEuler lam n).eval x =
      2 * degenerateDescFactorial lam x n := by
  have hps := congrArg (fun φ ↦ (n.factorial : R) * PowerSeries.coeff n φ)
    (PowerSeries.degenerateEulerPoly_add_one_add lam x)
  rwa [map_add, mul_add, PowerSeries.factorial_mul_coeff_degenerateEulerPoly,
    PowerSeries.factorial_mul_coeff_degenerateEulerPoly, ← map_ofNat PowerSeries.C 2,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_degExp, Algebra.smul_def,
    mul_left_comm (n.factorial : R), ← mul_assoc (n.factorial : R), natCast_factorial_mul_inv,
    one_mul] at hps

/-- Chu--Vandermonde addition formula for degenerate Euler polynomials:
$\mathcal{E}_n(\lambda, x + y) =
\sum_{k=0}^n \binom{n}{k} \mathcal{E}_k(\lambda, x)\, (y)_{n-k,\lambda}$. -/
theorem eval_degenerateEuler_add (lam x y : R) (n : ℕ) :
    (degenerateEuler lam n).eval (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (degenerateEuler lam k).eval x *
          degenerateDescFactorial lam y (n - k) := by
  have hps : PowerSeries.degenerateEulerPoly lam (x + y) =
      PowerSeries.degenerateEulerPoly lam x * PowerSeries.degExp lam y := by
    rw [PowerSeries.degenerateEulerPoly_eq_mul_degExp lam (x + y),
      PowerSeries.degenerateEulerPoly_eq_mul_degExp lam x, PowerSeries.degExp_add, mul_assoc]
  rw [← PowerSeries.factorial_mul_coeff_degenerateEulerPoly lam (x + y) n, hps,
    coeff_mul_degExp_eq, Algebra.smul_def, ← mul_assoc, natCast_factorial_mul_inv, one_mul,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.add_succ_sub_one, add_zero, Nat.sub_sub_self hkn, Nat.choose_symm hkn,
    PowerSeries.factorial_mul_coeff_degenerateEulerPoly]

end DegenerateEulerIdentities
end Polynomial

/-! ### Reciprocal-integer parameter $\lambda = 1 / m$ Taylor identities -/

namespace PowerSeries
section ReciprocalNat

private lemma degenerateDescFactorial_one_natCast_rat (m k : ℕ) :
    degenerateDescFactorial (1 : ℚ) (m : ℚ) k = (k.factorial : ℚ) * (m.choose k : ℚ) := by
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [degenerateDescFactorial_succ, ih, Nat.descFactorial_succ, Nat.cast_mul]
    rcases le_or_gt k m with hkm | hmk
    · rw [Nat.cast_sub hkm]; ring
    · rw [Nat.sub_eq_zero_of_le hmk.le, Nat.descFactorial_of_lt hmk, Nat.cast_zero]; ring

private lemma coeff_one_add_C_mul_X_pow {R : Type*} [CommRing R] (a : R) (m k : ℕ) :
    coeff k ((1 + C a * X : R⟦X⟧) ^ m) = (m.choose k : R) * a ^ k := by
  rw [add_comm, add_pow, map_sum]
  have hterm : ∀ i, coeff k ((C a * X : R⟦X⟧) ^ i * 1 ^ (m - i) * (m.choose i : R⟦X⟧)) =
      if k = i then (m.choose i : R) * a ^ i else 0 := fun i ↦ by
    have heq : (C a * X : R⟦X⟧) ^ i * 1 ^ (m - i) * (m.choose i : R⟦X⟧) =
        C ((m.choose i : R) * a ^ i) * X ^ i := by
      rw [one_pow, mul_one, mul_pow, ← map_pow C a, ← map_natCast C (m.choose i), map_mul C]; ring
    rw [heq, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k), Nat.cast_zero, zero_mul]

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- For every positive integer $m > 0$ and commutative $\mathbb{Q}$-algebra $R$,
$e_{1/m}^1(X) = \left(1 + \frac{1}{m} X\right)^m$ in $R\llbracket X \rrbracket$. -/
theorem degExp_one_div_natCast {m : ℕ} (hm : 0 < m) :
    degExp (algebraMap ℚ R (1 / (m : ℚ))) 1 =
      ((1 + C (algebraMap ℚ R (1 / (m : ℚ))) * X) ^ m : R⟦X⟧) := by
  have hQ : degExp (1 / (m : ℚ)) (1 : ℚ) = ((1 + C (1 / (m : ℚ)) * X) ^ m : ℚ⟦X⟧) := by
    ext k; rw [coeff_degExp, coeff_one_add_C_mul_X_pow, smul_eq_mul]
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hmk0 : (m : ℚ) ^ k ≠ 0 := pow_ne_zero k hm0
    have hscale := pow_mul_degenerateDescFactorial (m : ℚ) (1 / (m : ℚ)) 1 k
    rw [mul_one_div_cancel hm0, mul_one, degenerateDescFactorial_one_natCast_rat] at hscale
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    apply mul_left_cancel₀ hmk0
    calc (m : ℚ) ^ k * ((k.factorial : ℚ)⁻¹ * degenerateDescFactorial (1 / (m : ℚ)) 1 k)
      _ = (k.factorial : ℚ)⁻¹ * ((m : ℚ) ^ k * degenerateDescFactorial (1 / (m : ℚ)) 1 k) := by
            ring
      _ = (m.choose k : ℚ) := by rw [hscale, inv_mul_cancel_left₀ hk0]
      _ = (m : ℚ) ^ k * ((m.choose k : ℚ) * (1 / (m : ℚ)) ^ k) := by
            rw [one_div, inv_pow, mul_left_comm, mul_inv_cancel₀ hmk0, mul_one]
  simpa only [map_degExp, map_one, map_pow, map_add, map_mul, map_C, map_X] using
    congrArg (map (algebraMap ℚ R)) hQ

/-- Sharpness of `0 < m` in `PowerSeries.degExp_one_div_natCast`: at $m = 0$, totalized rational
division gives $1 / 0 = 0$, so $e_0^1(X) = \exp(X) \ne 1 = (1 + 0 \cdot X)^0$. -/
theorem degExp_one_div_zero_ne_one [Nontrivial R] :
    degExp (algebraMap ℚ R (1 / (0 : ℚ))) 1 ≠
      ((1 + C (algebraMap ℚ R (1 / (0 : ℚ))) * X) ^ 0 : R⟦X⟧) := by
  intro h; have hc := congrArg (coeff 1) h; simp at hc

private lemma rescale_neg_natCast_degExp_one_div {m : ℕ} (hm : 0 < m) :
    rescale (-(m : R)) (degExp (algebraMap ℚ R (1 / (m : ℚ))) 1) = (1 - X : R⟦X⟧) ^ m := by
  have hrc : rescale (-(m : R)) (C (algebraMap ℚ R (1 / (m : ℚ)))) =
      C (algebraMap ℚ R (1 / (m : ℚ))) := by ext n; cases n <;> simp
  rw [degExp_one_div_natCast hm, map_pow, map_add, map_one, map_mul, hrc, rescale_X,
    ← mul_assoc, ← map_mul C]
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hcancel : algebraMap ℚ R (1 / (m : ℚ)) * -(m : R) = -1 := by
    rw [← map_natCast (algebraMap ℚ R) m, ← map_neg, ← map_mul, mul_neg, one_div_mul_cancel hm0,
      map_neg, map_one]
  rw [hcancel, map_neg, map_one, neg_one_mul, sub_eq_add_neg]

/-- Formal Taylor generating identity for degenerate Bernoulli numbers at $\lambda = 1 / m$:
$\bigl(1 - (1 - X)^m\bigr) \sum_{k=0}^\infty (-1)^k m^k \beta_k(1 / m) \frac{X^k}{k!} = m X$. -/
theorem one_sub_one_sub_X_pow_mul_degenerateBernoulliNum {m : ℕ} (hm : 0 < m) :
    (1 - (1 - X : R⟦X⟧) ^ m) *
        (PowerSeries.mk fun k ↦
          (-1 : R) ^ k * (m : R) ^ k *
            (k.factorial : ℚ)⁻¹ •
              Bernoulli.degenerateBernoulliNum (algebraMap ℚ R (1 / (m : ℚ))) k) =
      (m : R) • X := by
  let lam : R := algebraMap ℚ R (1 / (m : ℚ))
  have hfun : (degExp lam 1 - 1) * degenerateBernoulliNumberSeries lam = X := by
    rw [mul_comm, degenerateBernoulliNumberSeries_mul_degExp_sub_one lam]
  have hres := congrArg (rescale (-(m : R))) hfun
  rw [map_mul, map_sub, map_one, rescale_neg_natCast_degExp_one_div hm, rescale_X, map_neg,
    neg_mul, ← smul_eq_C_mul] at hres
  have hser : rescale (-(m : R)) (degenerateBernoulliNumberSeries lam) =
      PowerSeries.mk fun k ↦ (-1 : R) ^ k * (m : R) ^ k *
        (k.factorial : ℚ)⁻¹ • Bernoulli.degenerateBernoulliNum lam k := by
    ext k
    rw [coeff_rescale, coeff_mk, ← degenerateBernoulliSeries_zero_right,
      coeff_degenerateBernoulliSeries, ← Bernoulli.degenerateBernoulliNum_def,
      Algebra.smul_def, neg_eq_neg_one_mul (m : R), mul_pow]
  rw [hser] at hres; linear_combination -hres

/-- Formal Taylor generating identity for degenerate Euler numbers at $\lambda = 1 / m$:
$\bigl(1 + (1 - X)^m\bigr) \sum_{k=0}^\infty (-1)^k m^k \mathcal{E}_k(1 / m) \frac{X^k}{k!} =
2$. -/
theorem one_add_one_sub_X_pow_mul_degenerateEuler {m : ℕ} (hm : 0 < m) :
    (1 + (1 - X : R⟦X⟧) ^ m) *
        (PowerSeries.mk fun k ↦
          (-1 : R) ^ k * (m : R) ^ k *
            (k.factorial : ℚ)⁻¹ •
              Bernoulli.degenerateEulerNumber (algebraMap ℚ R (1 / (m : ℚ))) k) =
      2 := by
  let lam : R := algebraMap ℚ R (1 / (m : ℚ))
  have hres := congrArg (rescale (-(m : R)))
    (degExp_add_one_mul_degenerateEulerPoly_zero lam)
  rw [map_mul, map_add, map_one, rescale_neg_natCast_degExp_one_div hm, map_ofNat] at hres
  have hser : rescale (-(m : R)) (degenerateEulerPoly lam 0) =
      PowerSeries.mk fun k ↦ (-1 : R) ^ k * (m : R) ^ k *
        (k.factorial : ℚ)⁻¹ • Bernoulli.degenerateEulerNumber lam k := by
    ext k; rw [coeff_rescale, coeff_mk, coeff_degenerateEulerPoly_zero,
      neg_eq_neg_one_mul (m : R), mul_pow]
  rwa [hser, add_comm ((1 - X : R⟦X⟧) ^ m) 1] at hres

end ReciprocalNat
end PowerSeries

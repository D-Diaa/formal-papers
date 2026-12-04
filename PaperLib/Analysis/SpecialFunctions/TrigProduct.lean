module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Finite Cosine Trigonometric Products and Cyclotomic Polynomial Factorizations

This module establishes the classical cyclotomic polynomial factorizations over $\mathbb{C}$ in
trigonometric form together with the closed-form finite cosine product identity:

1. **Roots-of-unity polynomial factorizations over $\mathbb{C}$**:
   $$X^n - 1 = \prod_{k=0}^{n-1} \left(X - e^{2\pi i k / n}\right), \qquad
     X^{2n} - 1 = (X - 1)(X + 1) \prod_{k=1}^{n-1}
       \left(X^2 - 2\cos\!\left(\frac{\pi k}{n}\right) X + 1\right)$$
   for every integer $n \ge 1$, together with the evaluation at $X = 1$ after cancelling $X - 1$:
   $$\prod_{k=1}^{n-1} \left(1 - e^{2\pi i k / n}\right) = n.$$
2. **Finite cosine product identity**: for every integer $n \ge 1$,
   $$\prod_{k=1}^{n-1} \cos\!\left(\frac{\pi k}{n}\right)
     = \frac{\sin(\pi n / 2)}{2^{n-1}},$$
   proved by evaluating the quadratic cosine factorization of $X^{2n} - 1$ at $X = i$ and splitting
   according to the parity of $n$. (The companion finite sine product identity is already proved in
   `PaperLib.Analysis.SpecialFunctions.GammaMultiplication` as `Real.prod_Ico_sin_pi_div`.)
3. **Non-vacuity and sharpness witnesses**: concrete evaluations at $n = 1, 2, 3, 4$ and
   counterexamples at $n = 0$ demonstrating that the hypothesis $1 \le n$ cannot be omitted.

## Main declarations

* `Complex.X_pow_sub_one_eq_prod_exp`: factorization of $X^n - 1$ over the complex $n$-th roots
  of unity for $1 \le n$.
* `Complex.X_pow_two_mul_sub_one_eq_prod_cos`: paired quadratic cosine factorization of
  $X^{2n} - 1$ over $\mathbb{C}$ for $1 \le n$.
* `Complex.prod_Ico_one_sub_exp_two_pi_I_div`: evaluation $\prod_{k=1}^{n-1} (1 - e^{2\pi ik/n})
  = n$ for $1 \le n$.
* `Real.prod_Ico_cos_div_pi`, `Real.prod_Icc_cos_div_pi`: finite cosine product identities over
  `Finset.Ico 1 n` and `Finset.Icc 1 (n - 1)` for $1 \le n$.
* `Complex.X_pow_two_mul_sub_one_eq_prod_cos_two`, `Complex.prod_Ico_one_sub_exp_two_pi_I_div_two`,
  `Real.prod_Ico_cos_div_pi_one`, `Real.prod_Ico_cos_div_pi_two`,
  `Real.prod_Ico_cos_div_pi_three`, `Real.prod_Ico_cos_div_pi_four`: non-vacuity evaluations.
* `Complex.X_pow_sub_one_ne_prod_exp_zero`, `Complex.X_pow_two_mul_sub_one_ne_prod_cos_zero`,
  `Complex.prod_Ico_one_sub_exp_two_pi_I_div_zero_ne`, `Real.prod_Ico_cos_div_pi_zero_ne`:
  sharpness counterexamples at $n = 0$.
-/

public section

namespace Complex

open Polynomial

/-! ### Roots-of-Unity Polynomial Factorizations over `ℂ` -/

private lemma nthRootsFinset_one_eq_image_exp (n : ℕ) (hn : 1 ≤ n) :
    Polynomial.nthRootsFinset n (1 : ℂ) =
      (Finset.range n).image (fun k : ℕ ↦ exp (2 * Real.pi * I * k / n)) := by
  let ζ : ℂ := exp (2 * Real.pi * I / n)
  have hζ : IsPrimitiveRoot ζ n := isPrimitiveRoot_exp n (by omega)
  have hpos : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  ext η
  rw [Polynomial.mem_nthRootsFinset hpos (1 : ℂ), Finset.mem_image]
  constructor
  · intro hη
    obtain ⟨k, hk, rfl⟩ := hζ.eq_pow_of_pow_eq_one hη
    refine ⟨k, Finset.mem_range.mpr hk, ?_⟩
    simp only [ζ, ← exp_nat_mul]
    congr 1
    ring
  · rintro ⟨k, _, rfl⟩
    have hpow : exp (2 * Real.pi * I * k / n) = ζ ^ k := by
      simp only [ζ, ← exp_nat_mul]
      congr 1
      ring
    rw [hpow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

/-- Factorization of `X ^ n - 1` over `ℂ` into linear factors at the `n`-th roots of unity
`exp (2 * π * I * k / n)` for `1 ≤ n`. -/
theorem X_pow_sub_one_eq_prod_exp (n : ℕ) (hn : 1 ≤ n) :
    (X ^ n - 1 : ℂ[X]) =
      ∏ k ∈ Finset.range n, (X - C (exp (2 * Real.pi * I * k / n))) := by
  let ζ : ℂ := exp (2 * Real.pi * I / n)
  have hζ : IsPrimitiveRoot ζ n := isPrimitiveRoot_exp n (by omega)
  have hinj : Set.InjOn (fun k : ℕ ↦ exp (2 * Real.pi * I * k / n)) (Finset.range n) := by
    intro a ha b hb hab
    have hpow : ∀ k : ℕ, exp (2 * Real.pi * I * k / n) = ζ ^ k := by
      intro k
      simp only [ζ, ← exp_nat_mul]
      congr 1
      ring
    dsimp only at hab
    rw [hpow a, hpow b] at hab
    exact hζ.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  rw [Polynomial.X_pow_sub_one_eq_prod hn hζ, nthRootsFinset_one_eq_image_exp n hn,
    Finset.prod_image (fun a ha b hb hab ↦ hinj ha hb hab)]

private lemma exp_two_pi_I_sub_div (n k : ℕ) (hn : 1 ≤ n) (hk : k ∈ Finset.Ico 1 n) :
    exp (2 * Real.pi * I * ((2 * n - k : ℕ) : ℂ) / ((2 * n : ℕ) : ℂ)) =
      exp (-(2 * Real.pi * I * (k : ℂ) / ((2 * n : ℕ) : ℂ))) := by
  have hkn : k ≤ 2 * n := by
    rw [Finset.mem_Ico] at hk
    omega
  have hn0 : ((2 * n : ℕ) : ℂ) ≠ 0 := by
    norm_cast
    omega
  have hexp :
      2 * Real.pi * I * ((2 * n - k : ℕ) : ℂ) / ((2 * n : ℕ) : ℂ) =
        2 * Real.pi * I + -(2 * Real.pi * I * (k : ℂ) / ((2 * n : ℕ) : ℂ)) := by
    rw [Nat.cast_sub hkn]
    field_simp
    ring
  rw [hexp, exp_add, exp_two_pi_mul_I, one_mul]

private lemma linear_pair_eq_quad_cos (n k : ℕ) (hn : 1 ≤ n) (hk : k ∈ Finset.Ico 1 n) :
    (X - C (exp (2 * Real.pi * I * (k : ℂ) / ((2 * n : ℕ) : ℂ)))) *
      (X - C (exp (2 * Real.pi * I * ((2 * n - k : ℕ) : ℂ) / ((2 * n : ℕ) : ℂ)))) =
      X ^ 2 - C (2 * Real.cos (Real.pi * k / n) : ℂ) * X + 1 := by
  rw [exp_two_pi_I_sub_div n k hn hk]
  set θ : ℂ := ((Real.pi * k / n : ℝ) : ℂ)
  have hθ : 2 * Real.pi * I * (k : ℂ) / ((2 * n : ℕ) : ℂ) = θ * I := by
    simp only [θ]
    push_cast
    ring
  rw [hθ]
  have hprod : exp (θ * I) * exp (-(θ * I)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hsum : exp (θ * I) + exp (-(θ * I)) = (2 * Real.cos (Real.pi * k / n) : ℂ) := by
    have h1 : exp (θ * I) + exp (-(θ * I)) = 2 * Complex.cos θ := by
      rw [Complex.cos, neg_mul]
      ring
    rw [h1]
    simp only [θ, ← ofReal_cos]
  calc
    (X - C (exp (θ * I))) * (X - C (exp (-(θ * I))))
        = X ^ 2 - C (exp (θ * I) + exp (-(θ * I))) * X + C (exp (θ * I) * exp (-(θ * I))) := by
          simp only [map_add, map_mul]
          ring
    _ = X ^ 2 - C (2 * Real.cos (Real.pi * k / n) : ℂ) * X + 1 := by
          rw [hsum, hprod, map_one]

/-- Paired quadratic cosine factorization of `X ^ (2 * n) - 1` over `ℂ` for `1 ≤ n`. -/
theorem X_pow_two_mul_sub_one_eq_prod_cos (n : ℕ) (hn : 1 ≤ n) :
    (X ^ (2 * n) - 1 : ℂ[X]) =
      (X - 1) * (X + 1) *
        ∏ k ∈ Finset.Ico 1 n,
          (X ^ 2 - C (2 * Real.cos (Real.pi * k / n) : ℂ) * X + 1) := by
  rw [X_pow_sub_one_eq_prod_exp (2 * n) (by omega)]
  let f : ℕ → ℂ[X] :=
    fun k ↦ X - C (exp (2 * Real.pi * I * (k : ℂ) / ((2 * n : ℕ) : ℂ)))
  have hsplit : Finset.range (2 * n) =
      insert 0 (insert n (Finset.Ico 1 n ∪ Finset.Ico (n + 1) (2 * n))) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]
    omega
  have h0_mem : (0 : ℕ) ∉ insert n (Finset.Ico 1 n ∪ Finset.Ico (n + 1) (2 * n)) := by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]
    omega
  have hn_mem : n ∉ Finset.Ico 1 n ∪ Finset.Ico (n + 1) (2 * n) := by
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.Ico 1 n) (Finset.Ico (n + 1) (2 * n)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_Ico] at hk1 hk2
    omega
  change ∏ k ∈ Finset.range (2 * n), f k = _
  rw [hsplit, Finset.prod_insert h0_mem, Finset.prod_insert hn_mem,
    Finset.prod_union hdisj]
  have hf0 : f 0 = X - 1 := by
    simp only [f, Nat.cast_zero, mul_zero, zero_div, exp_zero, map_one]
  have hfn : f n = X + 1 := by
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : 2 * Real.pi * I * (n : ℂ) / ((2 * n : ℕ) : ℂ) = Real.pi * I := by
      push_cast
      field_simp
    simp only [f, harg, exp_pi_mul_I, map_neg, map_one, sub_neg_eq_add]
  have hrefl :
      ∏ k ∈ Finset.Ico (n + 1) (2 * n), f k =
        ∏ k ∈ Finset.Ico 1 n, f (2 * n - k) := by
    refine Finset.prod_bij' (fun k _ ↦ 2 * n - k) (fun k _ ↦ 2 * n - k)
      (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_Ico] at hk ⊢; omega
    · rw [Finset.mem_Ico] at hk ⊢; omega
    · rw [Finset.mem_Ico] at hk; omega
    · rw [Finset.mem_Ico] at hk; omega
    · rw [Finset.mem_Ico] at hk
      rw [show 2 * n - (2 * n - k) = k by omega]
  rw [hf0, hfn, hrefl, ← mul_assoc (X - 1) (X + 1)]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  exact linear_pair_eq_quad_cos n k hn hk

/-- Cyclotomic product evaluation at `1`: for every `n ≥ 1`,
`∏ k ∈ Finset.Ico 1 n, (1 - Complex.exp (2 * Real.pi * Complex.I * k / n)) = n`. -/
theorem prod_Ico_one_sub_exp_two_pi_I_div (n : ℕ) (hn : 1 ≤ n) :
    ∏ k ∈ Finset.Ico 1 n, (1 - exp (2 * Real.pi * I * k / n)) = (n : ℂ) := by
  have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hpoly :
      (X - 1 : ℂ[X]) * ∏ k ∈ Finset.Ico 1 n, (X - C (exp (2 * Real.pi * I * k / n))) =
        (X - 1 : ℂ[X]) * ∑ j ∈ Finset.range n, X ^ j := by
    rw [mul_geom_sum, X_pow_sub_one_eq_prod_exp n hn, hrange,
      Finset.prod_insert (by simp)]
    simp only [Nat.cast_zero, mul_zero, zero_div, exp_zero, map_one]
  have hcancel :
      ∏ k ∈ Finset.Ico 1 n, (X - C (exp (2 * Real.pi * I * k / n))) =
        ∑ j ∈ Finset.range n, X ^ j := by
    have hX1 : (X - 1 : ℂ[X]) ≠ 0 := by
      simpa only [map_one] using Polynomial.X_sub_C_ne_zero (1 : ℂ)
    exact mul_left_cancel₀ hX1 hpoly
  have hlhs :
      Polynomial.eval (1 : ℂ)
          (∏ k ∈ Finset.Ico 1 n, (X - C (exp (2 * Real.pi * I * k / n)))) =
        ∏ k ∈ Finset.Ico 1 n, (1 - exp (2 * Real.pi * I * k / n)) := by
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hrhs : Polynomial.eval (1 : ℂ) (∑ j ∈ Finset.range n, X ^ j) = (n : ℂ) := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp
  exact hlhs.symm.trans ((congrArg (Polynomial.eval (1 : ℂ)) hcancel).trans hrhs)

end Complex

namespace Real

/-! ### Finite Cosine Product Identity -/

/-- Finite cosine product identity over `Finset.Ico 1 n`: for every `n ≥ 1`,
`∏ k ∈ Finset.Ico 1 n, Real.cos (Real.pi * k / n) = Real.sin (Real.pi * n / 2) / 2 ^ (n - 1)`. -/
theorem prod_Ico_cos_div_pi {n : ℕ} (hn : 1 ≤ n) :
    ∏ k ∈ Finset.Ico 1 n, cos (π * k / n) = sin (π * n / 2) / 2 ^ (n - 1) := by
  have heval := congrArg (Polynomial.eval Complex.I)
    (Complex.X_pow_two_mul_sub_one_eq_prod_cos n hn)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_prod, Polynomial.eval_C] at heval
  have hlhs : Complex.I ^ (2 * n) - 1 = (-1 : ℂ) ^ n - 1 := by
    rw [pow_mul, Complex.I_sq]
  have hpref : (Complex.I - 1) * (Complex.I + 1) = (-2 : ℂ) := by
    calc (Complex.I - 1) * (Complex.I + 1) = Complex.I ^ 2 - 1 := by ring
      _ = -1 - 1 := by rw [Complex.I_sq]
      _ = -2 := by ring
  have hrhs_term : ∀ k ∈ Finset.Ico 1 n,
      Complex.I ^ 2 - (2 * cos (π * k / n) : ℂ) * Complex.I + 1 =
        (-2 * Complex.I) * (cos (π * k / n) : ℂ) := by
    intro k _
    rw [Complex.I_sq]
    push_cast
    ring
  rw [hlhs, hpref, Finset.prod_congr rfl hrhs_term, Finset.prod_mul_distrib,
    Finset.prod_const, Nat.card_Ico] at heval
  set P : ℝ := ∏ k ∈ Finset.Ico 1 n, cos (π * k / n)
  have hP_eq : (-1 : ℂ) ^ n - 1 = (-2 : ℂ) * ((-2 * Complex.I) ^ (n - 1) * (P : ℂ)) := by
    simpa only [P, Complex.ofReal_prod, Complex.ofReal_cos, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc] using heval
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst hr
    have hLHS0 : (-1 : ℂ) ^ (r + r) - 1 = 0 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow, sub_self]
    rw [hLHS0] at hP_eq
    have hP_c : (P : ℂ) = 0 := by
      have hne1 : (-2 : ℂ) ≠ 0 := by norm_num
      have hne2 : (-2 * Complex.I) ^ (r + r - 1) ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hP_eq.symm).resolve_left hne1)).resolve_left hne2
    have hP0 : P = 0 := Complex.ofReal_eq_zero.mp hP_c
    have hsin0 : sin (π * ((r + r : ℕ) : ℝ) / 2) = 0 := by
      have harg : π * ((r + r : ℕ) : ℝ) / 2 = (r : ℝ) * π := by
        push_cast
        ring
      rw [harg]
      exact sin_nat_mul_pi r
    rw [hP0, hsin0, zero_div]
  · subst hr
    have hLHS2 : (-1 : ℂ) ^ (2 * r + 1) - 1 = (-2 : ℂ) := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      norm_num
    have hpow2r : (-2 * Complex.I) ^ (2 * r + 1 - 1) = (-1 : ℂ) ^ r * (2 : ℂ) ^ (2 * r) := by
      rw [Nat.add_sub_cancel, pow_mul]
      have hsq : (-2 * Complex.I) ^ 2 = (-1 : ℂ) * (2 : ℂ) ^ 2 := by
        calc (-2 * Complex.I) ^ 2 = 4 * Complex.I ^ 2 := by ring
          _ = 4 * (-1) := by rw [Complex.I_sq]
          _ = (-1) * (2 : ℂ) ^ 2 := by ring
      rw [hsq, mul_pow, ← pow_mul]
    rw [hLHS2, hpow2r] at hP_eq
    have hcancel : (1 : ℂ) = (-1 : ℂ) ^ r * (2 : ℂ) ^ (2 * r) * (P : ℂ) := by
      have hne : (-2 : ℂ) ≠ 0 := by norm_num
      apply mul_left_cancel₀ hne
      calc (-2 : ℂ) * 1 = -2 := mul_one _
        _ = (-2 : ℂ) * ((-1 : ℂ) ^ r * (2 : ℂ) ^ (2 * r) * (P : ℂ)) := by
            simpa only [mul_assoc] using hP_eq
    have hP_r : (2 : ℝ) ^ (2 * r) * P = (-1 : ℝ) ^ r := by
      have := congrArg (fun z : ℂ ↦ (-1 : ℂ) ^ r * z) hcancel
      simp only [mul_one, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_mul] at this
      rw [← pow_mul] at this
      exact_mod_cast this.symm
    have hsin : sin (π * ((2 * r + 1 : ℕ) : ℝ) / 2) = (-1 : ℝ) ^ r := by
      have harg : π * ((2 * r + 1 : ℕ) : ℝ) / 2 = π / 2 + (r : ℝ) * π := by
        push_cast
        ring
      rw [harg, sin_add_nat_mul_pi, sin_pi_div_two, mul_one]
    have h2pow : (2 : ℝ) ^ (2 * r) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, hsin, eq_div_iff h2pow, mul_comm]
    exact hP_r

/-- Finite cosine product identity over `Finset.Icc 1 (n - 1)` for `1 ≤ n`. -/
theorem prod_Icc_cos_div_pi {n : ℕ} (hn : 1 ≤ n) :
    ∏ k ∈ Finset.Icc 1 (n - 1), cos (π * k / n) = sin (π * n / 2) / 2 ^ (n - 1) := by
  have hset : Finset.Icc 1 (n - 1) = Finset.Ico 1 n := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hset]
  exact prod_Ico_cos_div_pi hn

end Real

/-! ### Non-Vacuity and Sharpness Witnesses -/

namespace Complex

open Polynomial

/-- Non-vacuity witness at `n = 2` for `Complex.X_pow_two_mul_sub_one_eq_prod_cos`:
`X ^ 4 - 1 = (X - 1) * (X + 1) * (X ^ 2 + 1)`. -/
theorem X_pow_two_mul_sub_one_eq_prod_cos_two :
    (X ^ (2 * 2) - 1 : ℂ[X]) = (X - 1) * (X + 1) * (X ^ 2 + 1) := by
  have h := X_pow_two_mul_sub_one_eq_prod_cos 2 (by omega)
  rw [show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton] at h
  simpa using h

/-- Non-vacuity witness at `n = 2` for `Complex.prod_Ico_one_sub_exp_two_pi_I_div`:
`1 - exp (π * I) = 2`. -/
theorem prod_Ico_one_sub_exp_two_pi_I_div_two :
    ∏ k ∈ Finset.Ico (1 : ℕ) 2, (1 - exp (2 * Real.pi * I * k / (2 : ℕ))) = (2 : ℂ) :=
  prod_Ico_one_sub_exp_two_pi_I_div 2 (by omega)

/-- Sharpness witness showing `1 ≤ n` cannot be omitted from
`Complex.X_pow_sub_one_eq_prod_exp`. -/
theorem X_pow_sub_one_ne_prod_exp_zero :
    (X ^ 0 - 1 : ℂ[X]) ≠
      ∏ k ∈ Finset.range 0, (X - C (exp (2 * Real.pi * I * k / (0 : ℕ)))) := by
  simp

/-- Sharpness witness showing `1 ≤ n` cannot be omitted from
`Complex.X_pow_two_mul_sub_one_eq_prod_cos`. -/
theorem X_pow_two_mul_sub_one_ne_prod_cos_zero :
    (X ^ (2 * 0) - 1 : ℂ[X]) ≠
      (X - 1) * (X + 1) *
        ∏ k ∈ Finset.Ico (1 : ℕ) 0,
          (X ^ 2 - C (2 * Real.cos (Real.pi * k / (0 : ℕ)) : ℂ) * X + 1) := by
  rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty, mul_one, mul_zero, pow_zero, sub_self]
  intro h
  have heval := congrArg (Polynomial.eval (0 : ℂ)) h
  norm_num at heval

/-- Sharpness witness showing `1 ≤ n` cannot be omitted from
`Complex.prod_Ico_one_sub_exp_two_pi_I_div`. -/
theorem prod_Ico_one_sub_exp_two_pi_I_div_zero_ne :
    ∏ k ∈ Finset.Ico (1 : ℕ) 0, (1 - exp (2 * Real.pi * I * k / (0 : ℕ))) ≠ (0 : ℂ) := by
  rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty]
  exact one_ne_zero

end Complex

namespace Real

/-- Concrete evaluation of the cosine product at `n = 1` (empty product equals `1`). -/
theorem prod_Ico_cos_div_pi_one :
    ∏ k ∈ Finset.Ico (1 : ℕ) 1, cos (π * k / (1 : ℕ)) = 1 := by
  rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty]

/-- Concrete evaluation of the cosine product at `n = 2`: `cos (π / 2) = 0`. -/
theorem prod_Ico_cos_div_pi_two :
    ∏ k ∈ Finset.Ico (1 : ℕ) 2, cos (π * k / (2 : ℕ)) = 0 := by
  rw [prod_Ico_cos_div_pi (n := 2) (by omega)]
  norm_num

/-- Concrete evaluation of the cosine product at `n = 3`:
`cos (π / 3) * cos (2 * π / 3) = -(1 / 4)`. -/
theorem prod_Ico_cos_div_pi_three :
    ∏ k ∈ Finset.Ico (1 : ℕ) 3, cos (π * k / (3 : ℕ)) = -(1 / 4) := by
  rw [prod_Ico_cos_div_pi (n := 3) (by omega)]
  have hsin : sin (π * (3 : ℕ) / 2) = -1 := by
    rw [Nat.cast_ofNat, show π * 3 / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  rw [hsin]
  norm_num

/-- Concrete evaluation of the cosine product at `n = 4`:
`cos (π / 4) * cos (π / 2) * cos (3 * π / 4) = 0`. -/
theorem prod_Ico_cos_div_pi_four :
    ∏ k ∈ Finset.Ico (1 : ℕ) 4, cos (π * k / (4 : ℕ)) = 0 := by
  rw [prod_Ico_cos_div_pi (n := 4) (by omega)]
  have hsin : sin (π * (4 : ℕ) / 2) = 0 := by
    rw [Nat.cast_ofNat, show π * 4 / 2 = 2 * π by ring, sin_two_pi]
  rw [hsin, zero_div]

/-- Sharpness witness showing `1 ≤ n` cannot be omitted from `Real.prod_Ico_cos_div_pi`. -/
theorem prod_Ico_cos_div_pi_zero_ne :
    ∏ k ∈ Finset.Ico (1 : ℕ) 0, cos (π * k / (0 : ℕ)) ≠
      sin (π * (0 : ℕ) / 2) / (2 : ℝ) ^ ((0 : ℕ) - 1) := by
  rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty]
  norm_num

end Real

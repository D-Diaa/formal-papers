module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction

/-!
# Space-Time Hermite Polynomials, Backward Heat Equations, and Brownian Martingales

This module develops the space-time scaled probabilists' Hermite polynomials `scaledHermite n t x`,
their exponential generating series, parabolic recurrences, exact backward heat equation, binomial
increment convolution, and the martingale and `L²`-chaos orthogonality theory of Brownian Hermite
processes `hermiteProcess n W`:

1. **Space-time scaled Hermite polynomials and Hermite processes**
   (`ProbabilityTheory.scaledHermite`, `ProbabilityTheory.hermiteProcess`): monomial substitution
   into `Polynomial.hermite n`, equivalence with the alternating factorial expansion over
   `m ∈ Finset.range (n / 2 + 1)`, and pathwise composition `hermiteProcess n W t ω`.
2. **Algebraic identities, generating series, backward heat PDE, and binomial convolution**:
   low-degree closed forms (`n = 0, 1, 2, 3, 4` and `t = 0`), parabolic homogeneity, spatial
   parity, univariate Gaussian scaling, unconditional real exponential generating series, smoothness
   on `ℝ × ℝ`, three-term recurrence, partial derivatives, annihilation of the backward heat
   operator `∂_t + (1 / 2) ∂_{xx}`, and binomial increment convolution.
3. **Brownian Hermite martingales, chaos orthogonality, and standard Wiener witnesses**: finite
   `Lᵖ` moments for all `p ≠ ∞`, zero mean for `n ≥ 1`, exact `L²(P)` orthogonality
   `δ_{m,n} n! t^n`, conditional expectation and martingale laws for all degrees `n : ℕ` (with
   closed-form specializations for `n = 1, 2, 3, 4`), failure of the martingale property for the
   uncompensated square `W_t^2`, and nontrivial positive and negative witnesses on
   `ℕ → C(unitInterval, ℝ)` under `stdWienerInfinitePi`.

## Main declarations

* `ProbabilityTheory.scaledHermite`, `ProbabilityTheory.scaledHermite_def`,
  `ProbabilityTheory.scaledHermite_eq_sum_factorial`.
* `ProbabilityTheory.hermiteProcess`, `ProbabilityTheory.hermiteProcess_def`,
  `ProbabilityTheory.hermiteProcess_apply`.
* `ProbabilityTheory.scaledHermite_zero`, `ProbabilityTheory.scaledHermite_one`,
  `ProbabilityTheory.scaledHermite_two`, `ProbabilityTheory.scaledHermite_three`,
  `ProbabilityTheory.scaledHermite_four`, `ProbabilityTheory.scaledHermite_zero_left`.
* `ProbabilityTheory.scaledHermite_scale`, `ProbabilityTheory.scaledHermite_neg_right`,
  `ProbabilityTheory.scaledHermite_one_left`, `ProbabilityTheory.scaledHermite_one_left_hermiteℝ`,
  `ProbabilityTheory.scaledHermite_of_pos`.
* `ProbabilityTheory.hasSum_scaledHermite`, `ProbabilityTheory.summable_norm_scaledHermite`,
  `ProbabilityTheory.tsum_scaledHermite`.
* `ProbabilityTheory.contDiff_scaledHermite`, `ProbabilityTheory.scaledHermite_add_two`,
  `ProbabilityTheory.hasDerivAt_scaledHermite_right`, `ProbabilityTheory.deriv_scaledHermite_right`,
  `ProbabilityTheory.hasDerivAt_scaledHermite_left`, `ProbabilityTheory.deriv_scaledHermite_left`,
  `ProbabilityTheory.deriv_scaledHermite_add_half_deriv_deriv_eq_zero`,
  `ProbabilityTheory.scaledHermite_add`.
* `ProbabilityTheory.IsPreBrownianReal.memLp_hermiteProcess`,
  `ProbabilityTheory.IsPreBrownianReal.integral_hermiteProcess`,
  `ProbabilityTheory.IsPreBrownianReal.integral_hermiteProcess_mul`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.condExp_hermiteProcess`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_hermiteProcess`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_hermiteProcess_one`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_hermiteProcess_two`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_hermiteProcess_three`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_hermiteProcess_four`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_eval_eq_hermiteProcess_one`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_sq_sub_eq_hermiteProcess_two`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_cube_sub_three_mul`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_pow_four_sub_six_mul_add_three`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.not_martingale_sq`.
* `ProbabilityTheory.gluedWienerNaturalFiltration`,
  `ProbabilityTheory.isFilteredPreBrownianReal_gluedWienerProcess`,
  `ProbabilityTheory.martingale_hermiteProcess_gluedWienerProcess`,
  `ProbabilityTheory.not_martingale_sq_gluedWienerProcess`,
  `ProbabilityTheory.exists_nontrivial_hermiteProcess_martingale_and_not_sq`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set
open scoped ENNReal Nat NNReal Topology

namespace ProbabilityTheory

/-! ### Space-time scaled Hermite polynomials and Brownian Hermite processes -/

section ScaledHermite

private def scaledHermiteAux {R : Type*} [CommRing R] (n : ℕ) (t x : R) : R :=
  ∑ k ∈ Finset.range (n + 1), ((Polynomial.hermite n).coeff k : R) * t ^ ((n - k) / 2) * x ^ k

private lemma scaledHermiteAux_zero_left {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    scaledHermiteAux n 0 x = x ^ n := by
  rw [scaledHermiteAux, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro k hk
    rw [Finset.mem_range] at hk
    rcases Nat.even_or_odd (n + k) with heven | hodd
    · have hle : k ≤ n := by omega
      have heven_sub : Even (n - k) := by
        rw [Nat.even_add, ← Nat.even_sub hle] at heven; exact heven
      obtain ⟨m, hm⟩ := heven_sub
      have hm_pos : 0 < (n - k) / 2 := by omega
      rw [zero_pow hm_pos.ne']; ring
    · simp [Polynomial.coeff_hermite_of_odd_add hodd]

private lemma scaledHermiteAux_scale {R : Type*} [CommRing R] (n : ℕ) (c t x : R) :
    scaledHermiteAux n (c ^ 2 * t) (c * x) = c ^ n * scaledHermiteAux n t x := by
  rw [scaledHermiteAux, scaledHermiteAux, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rcases Nat.even_or_odd (n + k) with heven | hodd
  · have hle : k ≤ n := by omega
    have heven_sub : Even (n - k) := by
      rw [Nat.even_add, ← Nat.even_sub hle] at heven; exact heven
    obtain ⟨m, hm⟩ := heven_sub
    have hdiv : (n - k) / 2 = m := by omega
    have hn_eq : c ^ n = c ^ (2 * m) * c ^ k := by rw [← pow_add]; congr 1; omega
    rw [hdiv, mul_pow, mul_pow, ← pow_mul, hn_eq]; ring
  · simp [Polynomial.coeff_hermite_of_odd_add hodd]

private lemma scaledHermiteAux_one_left {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    scaledHermiteAux n 1 x = Polynomial.aeval x (Polynomial.hermite n) := by
  rw [scaledHermiteAux, aeval_eq_sum_range, natDegree_hermite]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Algebra.smul_def]

/-- The `n`-th **space-time scaled probabilists' Hermite polynomial**
$\mathcal{H}_n(t, x) = \sum_{k=0}^{n} c_{n,k}\,t^{(n-k)/2}\,x^k$, where $c_{n,k}$ is the `k`-th
coefficient of `Polynomial.hermite n`. -/
def scaledHermite (n : ℕ) (t x : ℝ) : ℝ :=
  scaledHermiteAux n t x

/-- Unfolding identity for `scaledHermite` as a monomial sum over the coefficients of
`Polynomial.hermite n`. -/
theorem scaledHermite_def (n : ℕ) (t x : ℝ) :
    scaledHermite n t x =
      ∑ k ∈ Finset.range (n + 1),
        ((Polynomial.hermite n).coeff k : ℝ) * t ^ ((n - k) / 2) * x ^ k := by
  rfl

/-- Explicit alternating factorial formula for the space-time scaled Hermite polynomial:
$\mathcal{H}_n(t, x) = \sum_{m=0}^{\lfloor n/2 \rfloor}
\frac{(-1)^m n!}{m!\,(n - 2m)!\,2^m}\,t^m\,x^{n - 2m}$. -/
theorem scaledHermite_eq_sum_factorial (n : ℕ) (t x : ℝ) :
    scaledHermite n t x =
      ∑ m ∈ Finset.range (n / 2 + 1),
        ((-1 : ℝ) ^ m * (n ! : ℝ) / ((m ! : ℝ) * ((n - 2 * m)! : ℝ) * 2 ^ m)) *
          t ^ m * x ^ (n - 2 * m) := by
  rw [scaledHermite_def]
  have hodd_zero : ∀ k ∈ Finset.range (n + 1), Odd (n + k) →
      ((Polynomial.hermite n).coeff k : ℝ) * t ^ ((n - k) / 2) * x ^ k = 0 :=
    fun k _ hodd ↦ by simp [Polynomial.coeff_hermite_of_odd_add hodd]
  rw [← Finset.sum_filter_of_ne (p := fun k ↦ Even (n + k))]
  · symm
    refine Finset.sum_bij (fun m _ ↦ n - 2 * m) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by rw [Nat.even_iff]; omega⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_range] at hm₁ hm₂; omega
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨hk_lt, heven⟩ := hk
      have hle : k ≤ n := by omega
      have heven_sub : Even (n - k) := by
        rw [Nat.even_add, ← Nat.even_sub hle] at heven; exact heven
      refine ⟨(n - k) / 2, Finset.mem_range.mpr (by omega), ?_⟩
      obtain ⟨m, hm⟩ := heven_sub; omega
    · intro m hm
      rw [Finset.mem_range] at hm
      have hsub : n - (n - 2 * m) = 2 * m := by omega
      have hdiv : (n - (n - 2 * m)) / 2 = m := by omega
      have hn_eq : n = 2 * m + (n - 2 * m) := by omega
      have hcoeff : (Polynomial.hermite n).coeff (n - 2 * m) =
          (-1) ^ m * (2 * m - 1)‼ * Nat.choose n (n - 2 * m) := by
        have hc := Polynomial.coeff_hermite_explicit m (n - 2 * m)
        rwa [← hn_eq] at hc
      rw [hdiv, hcoeff]
      have hdf_nat : (2 * m)! = (2 * m - 1)‼ * (2 ^ m * m !) := by
        cases m with
        | zero => simp
        | succ r =>
          have h2r : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
          rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, h2r,
            Nat.factorial_eq_mul_doubleFactorial (2 * r + 1), ← h2r,
            Nat.doubleFactorial_two_mul (r + 1), mul_comm]
      have hdf : ((2 * m)! : ℝ) = ((2 * m - 1)‼ : ℝ) * (2 ^ m * (m ! : ℝ)) :=
        mod_cast hdf_nat
      have hchoose : (n ! : ℝ) =
          (Nat.choose n (n - 2 * m) : ℝ) * ((n - 2 * m)! : ℝ) * ((2 * m)! : ℝ) := by
        have hc := Nat.choose_mul_factorial_mul_factorial (show n - 2 * m ≤ n by omega)
        rw [hsub] at hc; exact_mod_cast hc.symm
      push_cast; rw [hchoose, hdf]
      have hne1 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hne2 : ((n - 2 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne3 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
      field_simp [hne1, hne2, hne3]
  · intro k hk hne
    by_contra hnot
    exact hne (hodd_zero k hk (Nat.not_even_iff_odd.mp hnot))

/-- The `n`-th **Brownian Hermite process**
$\mathcal{M}_n(W)_t(\omega) = \mathcal{H}_n(t, W_t(\omega))$ associated with a real-valued
stochastic process `W : ℝ≥0 → Ω → ℝ`. -/
def hermiteProcess {Ω : Type*} (n : ℕ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  scaledHermite n (t : ℝ) (W t ω)

/-- Unfolding identity for `hermiteProcess`. -/
theorem hermiteProcess_def {Ω : Type*} (n : ℕ) (W : ℝ≥0 → Ω → ℝ) :
    hermiteProcess n W = fun (t : ℝ≥0) ω ↦ scaledHermite n (t : ℝ) (W t ω) := by
  rfl

/-- Pointwise evaluation of `hermiteProcess`:
`hermiteProcess n W t ω = scaledHermite n (t : ℝ) (W t ω)`. -/
@[simp, grind =]
theorem hermiteProcess_apply {Ω : Type*} (n : ℕ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    hermiteProcess n W t ω = scaledHermite n (t : ℝ) (W t ω) := by
  rfl

/-! ### Low-degree closed forms, scaling, parity, and recurrence -/

/-- Degree-`0` closed form: $\mathcal{H}_0(t, x) = 1$. -/
@[simp, grind =]
theorem scaledHermite_zero (t x : ℝ) : scaledHermite 0 t x = 1 := by
  simp [scaledHermite_def]

/-- Degree-`1` closed form: $\mathcal{H}_1(t, x) = x$. -/
@[simp, grind =]
theorem scaledHermite_one (t x : ℝ) : scaledHermite 1 t x = x := by
  simp [scaledHermite_def, coeff_X]

/-- Three-term recurrence for space-time scaled Hermite polynomials:
$\mathcal{H}_{n+2}(t, x) = x\,\mathcal{H}_{n+1}(t, x) - (n + 1)\,t\,\mathcal{H}_n(t, x)$. -/
theorem scaledHermite_add_two (n : ℕ) (t x : ℝ) :
    scaledHermite (n + 2) t x =
      x * scaledHermite (n + 1) t x - ((n + 1 : ℕ) : ℝ) * t * scaledHermite n t x := by
  rw [scaledHermite_def, scaledHermite_def, scaledHermite_def]
  have hrec := Polynomial.hermite_add_two n
  rw [Finset.sum_range_succ' _ (n + 2)]
  have hc0 : ((Polynomial.hermite (n + 2)).coeff 0 : ℝ) =
      -((n + 1 : ℕ) : ℝ) * ((Polynomial.hermite n).coeff 0 : ℝ) := by
    have h0 := congrArg (fun p ↦ p.coeff 0) hrec
    rw [coeff_sub, coeff_X_mul_zero, AddMonoidAlgebra.coeff_smul_apply, nsmul_eq_mul, zero_sub,
      ← neg_mul] at h0
    exact_mod_cast h0
  have hck (k : ℕ) : ((Polynomial.hermite (n + 2)).coeff (k + 1) : ℝ) =
      ((Polynomial.hermite (n + 1)).coeff k : ℝ) -
        ((n + 1 : ℕ) : ℝ) * ((Polynomial.hermite n).coeff (k + 1) : ℝ) := by
    have hk := congrArg (fun p ↦ p.coeff (k + 1)) hrec
    rw [coeff_sub, coeff_X_mul, AddMonoidAlgebra.coeff_smul_apply, nsmul_eq_mul] at hk
    exact_mod_cast hk
  have hexpk (k : ℕ) :
      ((Polynomial.hermite n).coeff (k + 1) : ℝ) * t ^ ((n + 2 - (k + 1)) / 2) =
        t * (((Polynomial.hermite n).coeff (k + 1) : ℝ) * t ^ ((n - (k + 1)) / 2)) := by
    by_cases hlt : n < k + 1
    · simp [Polynomial.coeff_hermite_of_lt hlt]
    · rw [show (n + 2 - (k + 1)) / 2 = (n - (k + 1)) / 2 + 1 by omega, pow_succ]; ring
  have hsum_split :
      ∑ k ∈ Finset.range (n + 2),
        ((Polynomial.hermite (n + 2)).coeff (k + 1) : ℝ) *
          t ^ ((n + 2 - (k + 1)) / 2) * x ^ (k + 1) =
      (∑ k ∈ Finset.range (n + 2),
        x * (((Polynomial.hermite (n + 1)).coeff k : ℝ) * t ^ ((n + 1 - k) / 2) * x ^ k)) -
      ∑ k ∈ Finset.range (n + 2),
        ((n + 1 : ℕ) : ℝ) * t *
          (((Polynomial.hermite n).coeff (k + 1) : ℝ) *
            t ^ ((n - (k + 1)) / 2) * x ^ (k + 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : n + 2 - (k + 1) = n + 1 - k := by omega
    rw [hck k]
    calc (((Polynomial.hermite (n + 1)).coeff k : ℝ) -
            ((n + 1 : ℕ) : ℝ) * ((Polynomial.hermite n).coeff (k + 1) : ℝ)) *
          t ^ ((n + 2 - (k + 1)) / 2) * x ^ (k + 1)
        = x * (((Polynomial.hermite (n + 1)).coeff k : ℝ) *
            t ^ ((n + 2 - (k + 1)) / 2) * x ^ k) -
          ((n + 1 : ℕ) : ℝ) * (((Polynomial.hermite n).coeff (k + 1) : ℝ) *
            t ^ ((n + 2 - (k + 1)) / 2)) * x ^ (k + 1) := by ring
      _ = _ := by rw [hexpk k, hsub]; ring
  rw [hsum_split, hc0]
  simp only [Nat.sub_zero, pow_zero, mul_one]
  have hlast : ∑ k ∈ Finset.range (n + 2),
      ((n + 1 : ℕ) : ℝ) * t *
        (((Polynomial.hermite n).coeff (k + 1) : ℝ) * t ^ ((n - (k + 1)) / 2) * x ^ (k + 1)) =
      ∑ k ∈ Finset.range n,
      ((n + 1 : ℕ) : ℝ) * t *
        (((Polynomial.hermite n).coeff (k + 1) : ℝ) * t ^ ((n - (k + 1)) / 2) * x ^ (k + 1)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp [Polynomial.coeff_hermite_of_lt (show n < n + 1 by omega),
      Polynomial.coeff_hermite_of_lt (show n < n + 2 by omega)]
  rw [hlast, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_succ' _ n]
  simp only [Nat.sub_zero, pow_zero, mul_one]
  have hexp0 : -((n + 1 : ℕ) : ℝ) * ((Polynomial.hermite n).coeff 0 : ℝ) * t ^ ((n + 2) / 2) =
      -((n + 1 : ℕ) : ℝ) * t * (((Polynomial.hermite n).coeff 0 : ℝ) * t ^ (n / 2)) := by
    rw [show (n + 2) / 2 = n / 2 + 1 by omega, pow_succ]; ring
  rw [hexp0]; ring

/-- Degree-`2` closed form: $\mathcal{H}_2(t, x) = x^2 - t$. -/
theorem scaledHermite_two (t x : ℝ) : scaledHermite 2 t x = x ^ 2 - t := by
  rw [scaledHermite_add_two 0, scaledHermite_one, scaledHermite_zero]; ring

/-- Degree-`3` closed form: $\mathcal{H}_3(t, x) = x^3 - 3 t x$. -/
theorem scaledHermite_three (t x : ℝ) : scaledHermite 3 t x = x ^ 3 - 3 * t * x := by
  rw [scaledHermite_add_two 1, scaledHermite_two, scaledHermite_one]; push_cast; ring

/-- Degree-`4` closed form: $\mathcal{H}_4(t, x) = x^4 - 6 t x^2 + 3 t^2$. -/
theorem scaledHermite_four (t x : ℝ) :
    scaledHermite 4 t x = x ^ 4 - 6 * t * x ^ 2 + 3 * t ^ 2 := by
  rw [scaledHermite_add_two 2, scaledHermite_three, scaledHermite_two]; push_cast; ring

/-- Boundary evaluation at `t = 0`: $\mathcal{H}_n(0, x) = x^n$ for all `n : ℕ` and `x : ℝ`. -/
@[simp, grind =]
theorem scaledHermite_zero_left (n : ℕ) (x : ℝ) : scaledHermite n 0 x = x ^ n :=
  scaledHermiteAux_zero_left n x

/-- Parabolic homogeneity of space-time scaled Hermite polynomials:
$\mathcal{H}_n(c^2 t, c x) = c^n \mathcal{H}_n(t, x)$ for all `c, t, x : ℝ`. -/
theorem scaledHermite_scale (n : ℕ) (c t x : ℝ) :
    scaledHermite n (c ^ 2 * t) (c * x) = c ^ n * scaledHermite n t x :=
  scaledHermiteAux_scale n c t x

/-- Spatial parity of space-time scaled Hermite polynomials:
$\mathcal{H}_n(t, -x) = (-1)^n \mathcal{H}_n(t, x)$. -/
@[simp]
theorem scaledHermite_neg_right (n : ℕ) (t x : ℝ) :
    scaledHermite n t (-x) = (-1) ^ n * scaledHermite n t x := by
  simpa using scaledHermite_scale n (-1) t x

/-- Evaluation at unit variance `t = 1` recovers the univariate probabilists' Hermite polynomial
`Polynomial.aeval x (Polynomial.hermite n)`. -/
@[simp, grind =]
theorem scaledHermite_one_left (n : ℕ) (x : ℝ) :
    scaledHermite n 1 x = Polynomial.aeval x (Polynomial.hermite n) :=
  scaledHermiteAux_one_left n x

/-- Evaluation at unit variance `t = 1` expressed via `TauCeti.hermiteℝ`. -/
theorem scaledHermite_one_left_hermiteℝ (n : ℕ) (x : ℝ) :
    scaledHermite n 1 x = (TauCeti.hermiteℝ n).eval x := by
  rw [scaledHermite_one_left, TauCeti.eval_hermiteℝ]

/-- Univariate scaling formula for positive variance `0 < t`:
$\mathcal{H}_n(t, x) = t^{n/2}\,H_n(x / \sqrt{t})$. -/
theorem scaledHermite_of_pos (n : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    scaledHermite n t x =
      t ^ ((n : ℝ) / 2) * Polynomial.aeval (x / √t) (Polynomial.hermite n) := by
  have hsqrt_pos : 0 < √t := Real.sqrt_pos.mpr ht
  have h1 : t = (√t) ^ 2 * 1 := by rw [mul_one, Real.sq_sqrt ht.le]
  have h2 : x = √t * (x / √t) := (mul_div_cancel₀ x hsqrt_pos.ne').symm
  conv_lhs => rw [h1, h2]
  rw [scaledHermite_scale, scaledHermite_one_left]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  ring_nf

/-! ### Exponential generating series and binomial increment convolution -/

private lemma scaledHermiteAux_ofReal (n : ℕ) (t x : ℝ) :
    scaledHermiteAux n (t : ℂ) (x : ℂ) = (scaledHermite n t x : ℂ) := by
  simp [scaledHermiteAux, scaledHermite_def]

private lemma hasSum_scaledHermiteℂ (t x θ : ℂ) :
    HasSum (fun n : ℕ ↦ scaledHermiteAux n t x * θ ^ n / (n ! : ℂ))
      (cexp (θ * x - θ ^ 2 * t / 2)) := by
  by_cases ht : t = 0
  · subst ht
    rw [Complex.exp_eq_exp_ℂ, show θ * x - θ ^ 2 * 0 / 2 = x * θ by ring]
    refine (NormedSpace.expSeries_div_hasSum_exp (x * θ)).congr_fun fun n ↦ ?_
    rw [scaledHermiteAux_zero_left, mul_pow]
  · let c : ℂ := cexp (Complex.log t / 2)
    have hc2 : c ^ 2 = t := by
      dsimp only [c]; rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log ht]
    have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
    have hxt (n : ℕ) : scaledHermiteAux n t x = c ^ n * aeval (x / c) (hermite n) := by
      rw [← scaledHermiteAux_one_left, ← scaledHermiteAux_scale, hc2, mul_one,
        mul_div_cancel₀ _ hc_ne]
    have hgen := Polynomial.hasSum_hermite_generating_function (x / c) (c * θ)
    convert hgen using 1
    · ext n; rw [hxt n, mul_pow]; ring
    · congr 1
      have h1 : x / c * (c * θ) = θ * x := by field_simp [hc_ne]
      have h2 : (c * θ) ^ 2 = θ ^ 2 * t := by rw [mul_pow, hc2]; ring
      rw [h1, h2]

private lemma radius_ofScalars_eq_top_of_forall_hasSum {c : ℕ → ℝ} {g : ℝ → ℝ}
    (hsum : ∀ θ : ℝ, HasSum (fun n ↦ c n * θ ^ n) (g θ)) :
    (FormalMultilinearSeries.ofScalars ℝ c).radius = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦
    (FormalMultilinearSeries.ofScalars ℝ c).le_radius_of_tendsto (l := 0) ?_
  have hs := ((hsum (r : ℝ)).summable.tendsto_atTop_zero).norm
  rw [norm_zero] at hs
  refine hs.congr fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm, norm_mul,
    Real.norm_of_nonneg (pow_nonneg r.coe_nonneg n)]

/-- **Exponential generating series of space-time scaled Hermite polynomials (`HasSum` form)**:
for all `(t, x, θ) ∈ ℝ³`, the series $\sum_{n=0}^\infty \mathcal{H}_n(t, x)\,\theta^n / n!$
converges to $\exp(\theta x - \theta^2 t / 2)$. -/
theorem hasSum_scaledHermite (t x θ : ℝ) :
    HasSum (fun n : ℕ ↦ scaledHermite n t x * θ ^ n / (n ! : ℝ))
      (Real.exp (θ * x - θ ^ 2 * t / 2)) := by
  refine Complex.hasSum_ofReal.mp ?_
  convert hasSum_scaledHermiteℂ t x θ using 1
  · ext n; push_cast; rw [scaledHermiteAux_ofReal]
  · simp

/-- **Absolute convergence of the space-time Hermite generating series**: for all
`(t, x, θ) ∈ ℝ³`,
$\sum_{n=0}^\infty \lVert \mathcal{H}_n(t, x)\,\theta^n / n! \rVert < \infty$. -/
theorem summable_norm_scaledHermite (t x θ : ℝ) :
    Summable fun n : ℕ ↦ ‖scaledHermite n t x * θ ^ n / (n ! : ℝ)‖ := by
  let c : ℕ → ℝ := fun n ↦ scaledHermite n t x / (n ! : ℝ)
  have hrad : (FormalMultilinearSeries.ofScalars ℝ c).radius = ⊤ :=
    radius_ofScalars_eq_top_of_forall_hasSum (g := fun u ↦ Real.exp (u * x - u ^ 2 * t / 2))
      fun u ↦ by simpa [c, div_mul_eq_mul_div] using hasSum_scaledHermite t x u
  have hmem : θ ∈ Metric.eball (0 : ℝ) (FormalMultilinearSeries.ofScalars ℝ c).radius := by
    simp [hrad]
  refine ((FormalMultilinearSeries.ofScalars ℝ c).summable_norm_apply hmem).congr fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  dsimp only [c]; rw [div_mul_eq_mul_div]

/-- **Exponential generating series of space-time scaled Hermite polynomials (`tsum` form)**:
for all `(t, x, θ) ∈ ℝ³`,
$\sum_{n=0}^\infty \mathcal{H}_n(t, x)\,\theta^n / n! = \exp(\theta x - \theta^2 t / 2)$. -/
theorem tsum_scaledHermite (t x θ : ℝ) :
    ∑' n : ℕ, scaledHermite n t x * θ ^ n / (n ! : ℝ) = Real.exp (θ * x - θ ^ 2 * t / 2) :=
  (hasSum_scaledHermite t x θ).tsum_eq

/-- **Binomial increment convolution for space-time scaled Hermite polynomials**: for all
`s, t, x, y : ℝ` and `n : ℕ`,
$\mathcal{H}_n(s + t, x + y) =
\sum_{k=0}^n \binom{n}{k}\,\mathcal{H}_k(s, x)\,\mathcal{H}_{n-k}(t, y)$. -/
theorem scaledHermite_add (n : ℕ) (s t x y : ℝ) :
    scaledHermite n (s + t) (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * scaledHermite k s x * scaledHermite (n - k) t y := by
  let a : ℕ → ℝ := fun m ↦ scaledHermite m (s + t) (x + y) / (m ! : ℝ)
  let b : ℕ → ℝ := fun m ↦
    (∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * scaledHermite k s x * scaledHermite (m - k) t y) / (m ! : ℝ)
  let g : ℝ → ℝ := fun θ ↦ Real.exp (θ * (x + y) - θ ^ 2 * (s + t) / 2)
  have ha_sum (θ : ℝ) : HasSum (fun m ↦ a m * θ ^ m) (g θ) := by
    simpa only [a, g, div_mul_eq_mul_div] using hasSum_scaledHermite (s + t) (x + y) θ
  have hb_sum (θ : ℝ) : HasSum (fun m ↦ b m * θ ^ m) (g θ) := by
    have hcauchy := hasSum_sum_range_mul_of_summable_norm
      (summable_norm_scaledHermite s x θ) (summable_norm_scaledHermite t y θ)
    rw [(hasSum_scaledHermite s x θ).tsum_eq, (hasSum_scaledHermite t y θ).tsum_eq,
      ← Real.exp_add, show θ * x - θ ^ 2 * s / 2 + (θ * y - θ ^ 2 * t / 2) =
        θ * (x + y) - θ ^ 2 * (s + t) / 2 by ring] at hcauchy
    refine hcauchy.congr_fun fun m ↦ ?_
    dsimp only [b]
    rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hchoose : (m ! : ℝ) = (m.choose k : ℝ) * (k ! : ℝ) * ((m - k)! : ℝ) :=
      mod_cast (Nat.choose_mul_factorial_mul_factorial hle).symm
    have hpow : θ ^ m = θ ^ k * θ ^ (m - k) := by rw [← pow_add]; congr 1; omega
    have hne0 : (m.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
    have hne1 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hne2 : ((m - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hchoose, hpow]; field_simp [hne0, hne1, hne2]
  let pa := FormalMultilinearSeries.ofScalars ℝ a
  let pb := FormalMultilinearSeries.ofScalars ℝ b
  have hpa : HasFPowerSeriesOnBall g pa 0 ⊤ :=
    { r_le := (radius_ofScalars_eq_top_of_forall_hasSum ha_sum).symm.le
      r_pos := ENNReal.coe_lt_top
      hasSum := fun {θ} _ ↦ by
        dsimp only [pa]
        simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq', smul_eq_mul]
          using ha_sum θ }
  have hpb : HasFPowerSeriesOnBall g pb 0 ⊤ :=
    { r_le := (radius_ofScalars_eq_top_of_forall_hasSum hb_sum).symm.le
      r_pos := ENNReal.coe_lt_top
      hasSum := fun {θ} _ ↦ by
        dsimp only [pb]
        simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq', smul_eq_mul]
          using hb_sum θ }
  have heq : pa = pb := hpa.hasFPowerSeriesAt.eq_formalMultilinearSeries hpb.hasFPowerSeriesAt
  have hab : a n = b n :=
    congrFun ((FormalMultilinearSeries.ofScalars_series_eq_iff ℝ a b).mp heq) n
  dsimp only [a, b] at hab
  exact (div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mp hab

/-! ### Smoothness, partial derivatives, and backward heat equation -/

/-- Joint smoothness of `(t, x) ↦ scaledHermite n t x` on `ℝ × ℝ`. -/
theorem contDiff_scaledHermite (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ scaledHermite n p.1 p.2) := by
  simp_rw [scaledHermite_def]
  exact ContDiff.sum fun k _ ↦ by fun_prop

/-- Continuity of `x ↦ scaledHermite n t x` for fixed `t : ℝ`. -/
@[fun_prop]
theorem continuous_scaledHermite_right (n : ℕ) (t : ℝ) :
    Continuous (fun x ↦ scaledHermite n t x) :=
  (contDiff_scaledHermite n).continuous.comp (continuous_const.prodMk continuous_id)

/-- First spatial partial derivative of `scaledHermite (n + 1)`:
$\partial_x \mathcal{H}_{n+1}(t, x) = (n + 1)\,\mathcal{H}_n(t, x)$. -/
theorem hasDerivAt_scaledHermite_right (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun y ↦ scaledHermite (n + 1) t y)
      (((n + 1 : ℕ) : ℝ) * scaledHermite n t x) x := by
  let g (k : ℕ) (y : ℝ) : ℝ :=
    ((Polynomial.hermite (n + 1)).coeff k : ℝ) * t ^ ((n + 1 - k) / 2) * y ^ k
  have hg (k : ℕ) : HasDerivAt (g k)
      (((Polynomial.hermite (n + 1)).coeff k : ℝ) * t ^ ((n + 1 - k) / 2) *
        ((k : ℝ) * x ^ (k - 1))) x := by
    dsimp only [g]
    have hp := (hasDerivAt_pow k x).const_mul
      (((Polynomial.hermite (n + 1)).coeff k : ℝ) * t ^ ((n + 1 - k) / 2))
    exact hp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hsum := HasDerivAt.sum (u := Finset.range (n + 2)) (A := g) fun k _ ↦ hg k
  have hfun : (∑ k ∈ Finset.range (n + 2), g k) = fun y ↦ scaledHermite (n + 1) t y := by
    ext y; simp [g, scaledHermite_def]
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  rw [Finset.sum_range_succ' _ (n + 1)]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  rw [scaledHermite_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoeff : ((Polynomial.hermite (n + 1)).coeff (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * ((Polynomial.hermite n).coeff k : ℝ) := by
    have hd := congrArg (fun p ↦ p.coeff k) (Polynomial.derivative_hermite_succ n)
    rw [coeff_derivative, AddMonoidAlgebra.coeff_smul_apply, nsmul_eq_mul] at hd; exact_mod_cast hd
  rw [show n + 1 - (k + 1) = n - k by omega, show k + 1 - 1 = k by omega]
  calc ((Polynomial.hermite (n + 1)).coeff (k + 1) : ℝ) * t ^ ((n - k) / 2) *
        (((k + 1 : ℕ) : ℝ) * x ^ k)
      = (((Polynomial.hermite (n + 1)).coeff (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
          t ^ ((n - k) / 2) * x ^ k := by ring
    _ = ((n + 1 : ℕ) : ℝ) *
          (((Polynomial.hermite n).coeff k : ℝ) * t ^ ((n - k) / 2) * x ^ k) := by
        rw [hcoeff]; ring

/-- `deriv` form of the spatial lowering identity
$\partial_x \mathcal{H}_{n+1}(t, x) = (n + 1)\,\mathcal{H}_n(t, x)$. -/
theorem deriv_scaledHermite_right (n : ℕ) (t x : ℝ) :
    deriv (fun y ↦ scaledHermite (n + 1) t y) x =
      ((n + 1 : ℕ) : ℝ) * scaledHermite n t x :=
  (hasDerivAt_scaledHermite_right n t x).deriv

/-- First temporal partial derivative of `scaledHermite (n + 2)`:
$\partial_t \mathcal{H}_{n+2}(t, x) = -\frac{(n + 2)(n + 1)}{2}\,\mathcal{H}_n(t, x)$. -/
theorem hasDerivAt_scaledHermite_left (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun s ↦ scaledHermite (n + 2) s x)
      (-(((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / 2) * scaledHermite n t x) t := by
  let g (m : ℕ) (s : ℝ) : ℝ :=
    ((-1 : ℝ) ^ m * ((n + 2)! : ℝ) / ((m ! : ℝ) * ((n + 2 - 2 * m)! : ℝ) * 2 ^ m)) *
      x ^ (n + 2 - 2 * m) * s ^ m
  have hg (m : ℕ) : HasDerivAt (g m)
      (((-1 : ℝ) ^ m * ((n + 2)! : ℝ) / ((m ! : ℝ) * ((n + 2 - 2 * m)! : ℝ) * 2 ^ m)) *
        x ^ (n + 2 - 2 * m) * ((m : ℝ) * t ^ (m - 1))) t :=
    (hasDerivAt_pow m t).const_mul _
  have hsum := HasDerivAt.sum (u := Finset.range ((n + 2) / 2 + 1)) (A := g) fun m _ ↦ hg m
  have hfun :
      (∑ m ∈ Finset.range ((n + 2) / 2 + 1), g m) = fun s ↦ scaledHermite (n + 2) s x := by
    ext s; rw [scaledHermite_eq_sum_factorial]; simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [g]; ring
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  rw [show (n + 2) / 2 = n / 2 + 1 by omega, Finset.sum_range_succ' _ (n / 2 + 1)]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  rw [scaledHermite_eq_sum_factorial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfac1 : ((n + 2)! : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n ! : ℝ) := by
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]; push_cast; ring
  have hfac2 : ((r + 1)! : ℝ) = ((r + 1 : ℕ) : ℝ) * (r ! : ℝ) := by
    rw [Nat.factorial_succ r]; push_cast; ring
  have hne1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne2 : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hne3 : ((n - 2 * r)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne4 : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero r two_ne_zero
  rw [show n + 2 - 2 * (r + 1) = n - 2 * r by omega, show r + 1 - 1 = r by omega,
    hfac1, hfac2, pow_succ (-1 : ℝ), pow_succ (2 : ℝ)]
  field_simp [hne1, hne2, hne3, hne4]

/-- `deriv` form of the temporal lowering identity
$\partial_t \mathcal{H}_{n+2}(t, x) = -\frac{(n + 2)(n + 1)}{2}\,\mathcal{H}_n(t, x)$. -/
theorem deriv_scaledHermite_left (n : ℕ) (t x : ℝ) :
    deriv (fun s ↦ scaledHermite (n + 2) s x) t =
      -(((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / 2) * scaledHermite n t x :=
  (hasDerivAt_scaledHermite_left n t x).deriv

/-- **Backward heat equation for space-time scaled Hermite polynomials**: for every `n : ℕ` and
`(t, x) ∈ ℝ²`,
$\partial_t \mathcal{H}_n(t, x) + \frac{1}{2}\,\partial_{xx} \mathcal{H}_n(t, x) = 0$. -/
theorem deriv_scaledHermite_add_half_deriv_deriv_eq_zero (n : ℕ) (t x : ℝ) :
    deriv (fun s ↦ scaledHermite n s x) t +
      (1 / 2 : ℝ) * deriv (deriv (fun y ↦ scaledHermite n t y)) x = 0 := by
  match n with
  | 0 => simp
  | 1 => simp
  | m + 2 =>
    have hd1 : deriv (fun y ↦ scaledHermite (m + 2) t y) =
        fun y ↦ ((m + 2 : ℕ) : ℝ) * scaledHermite (m + 1) t y :=
      funext fun y ↦ deriv_scaledHermite_right (m + 1) t y
    rw [deriv_scaledHermite_left m t x, hd1,
      ((hasDerivAt_scaledHermite_right m t x).const_mul ((m + 2 : ℕ) : ℝ)).deriv]
    ring

end ScaledHermite

end ProbabilityTheory

/-! ### Moments, expectation zero, and degreewise `L²`-orthogonality under pre-Brownian motion -/

namespace ProbabilityTheory.IsPreBrownianReal

open TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- For every pre-Brownian motion `W`, degree `n : ℕ`, time `t : ℝ≥0`, and finite exponent
`p ≠ ∞`, the Hermite process evaluation `hermiteProcess n W t` belongs to `Lᵖ(P)`. -/
theorem memLp_hermiteProcess (hW : IsPreBrownianReal W P) (n : ℕ) (t : ℝ≥0) {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp (hermiteProcess n W t) p P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  let term (k : ℕ) (ω : Ω) : ℝ :=
    ((Polynomial.hermite n).coeff k : ℝ) * (t : ℝ) ^ ((n - k) / 2) * W t ω ^ k
  have heq : hermiteProcess n W t = ∑ k ∈ Finset.range (n + 1), term k := by
    ext ω; simp [term, hermiteProcess_apply, scaledHermite_def]
  rw [heq]
  refine memLp_finsetSum' (Finset.range (n + 1)) fun k _ ↦ ?_
  have hpow : MemLp (fun ω ↦ W t ω ^ k) p P := by
    cases k with
    | zero => simpa using memLp_const (1 : ℝ)
    | succ k =>
      have hk : (k + 1 : ℝ≥0∞) ≠ 0 := by positivity
      have hk_top : (k + 1 : ℝ≥0∞) ≠ ∞ := by finiteness
      have h := (hW.memLp_eval t (p := p * (k + 1)) (by finiteness)).norm_rpow_div (k + 1)
      rw [ENNReal.mul_div_cancel_right hk hk_top] at h
      have hmeas : AEStronglyMeasurable (fun ω ↦ W t ω ^ (k + 1)) P :=
        (hW.aemeasurable t).aestronglyMeasurable.pow (k + 1)
      refine h.congr_norm hmeas ?_
      filter_upwards with ω
      have hts : ((k : ℝ≥0∞) + 1).toReal = ((k + 1 : ℕ) : ℝ) := by
        rw [← ENNReal.coe_natCast, ← ENNReal.coe_one, ← ENNReal.coe_add, ENNReal.coe_toReal]
        push_cast; rfl
      rw [hts, Real.rpow_natCast]
      simp [norm_pow]
  exact hpow.const_mul (((Polynomial.hermite n).coeff k : ℝ) * (t : ℝ) ^ ((n - k) / 2))

/-- **Degreewise `L²(P)`-orthogonality of Brownian Hermite processes**: for any pre-Brownian motion
`W`, all degrees `m, n : ℕ`, and every `t : ℝ≥0`,
$\mathbb{E}[\mathcal{H}_m(t, W_t)\,\mathcal{H}_n(t, W_t)] = \delta_{m,n}\,n!\,t^n$. -/
theorem integral_hermiteProcess_mul (hW : IsPreBrownianReal W P) (m n : ℕ) (t : ℝ≥0) :
    ∫ ω, hermiteProcess m W t ω * hermiteProcess n W t ω ∂P =
      if m = n then (n ! : ℝ) * (t : ℝ) ^ n else 0 := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  by_cases ht : t = 0
  · subst ht
    have hae : ∀ᵐ ω ∂P,
        hermiteProcess m W 0 ω * hermiteProcess n W 0 ω = 0 ^ m * 0 ^ n := by
      filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
      simp [hω]
    rw [integral_congr_ae hae, integral_const]
    simp only [probReal_univ, one_smul, NNReal.coe_zero]
    rcases m with _ | m <;> rcases n with _ | n <;> simp
  · have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    have hZ_law : HasLaw (fun ω ↦ W t ω / √(t : ℝ)) (gaussianReal 0 1) P := by
      have hdiv := gaussianReal_div_const (hW.hasLaw_eval t) √(t : ℝ)
      have hvar : t / NNReal.mk (√(t : ℝ) ^ 2) (sq_nonneg _) = 1 := by
        ext; simp only [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_one]
        rw [Real.sq_sqrt ht_pos.le, div_self ht_pos.ne']
      rwa [zero_div, hvar] at hdiv
    have hfun : (fun ω ↦ hermiteProcess m W t ω * hermiteProcess n W t ω) =
        fun ω ↦ ((t : ℝ) ^ ((m : ℝ) / 2) * (t : ℝ) ^ ((n : ℝ) / 2)) *
          (aeval (W t ω / √(t : ℝ)) (hermite m) *
            aeval (W t ω / √(t : ℝ)) (hermite n)) := by
      ext ω; simp only [hermiteProcess_apply, scaledHermite_of_pos _ ht_pos]; ring
    rw [hfun, integral_const_mul]
    have hint_eq := hZ_law.integral_comp
      (f := fun z : ℝ ↦ aeval z (hermite m) * aeval z (hermite n))
      ((Polynomial.continuous_aeval (hermite m)).mul
        (Polynomial.continuous_aeval (hermite n))).aestronglyMeasurable
    dsimp only [Function.comp_def] at hint_eq
    rw [hint_eq, TauCeti.integral_hermite_mul_hermite_gaussianReal]
    split_ifs with hmn
    · subst hmn; rw [← Real.rpow_add ht_pos, add_halves, Real.rpow_natCast, mul_comm]
    · simp

/-- **Mean of Brownian Hermite processes**: for any pre-Brownian motion `W`, degree `n : ℕ`, and
`t : ℝ≥0`, $\mathbb{E}[\mathcal{H}_n(t, W_t)] = 1$ if `n = 0` and `0` if `n ≥ 1`. -/
theorem integral_hermiteProcess (hW : IsPreBrownianReal W P) (n : ℕ) (t : ℝ≥0) :
    ∫ ω, hermiteProcess n W t ω ∂P = if n = 0 then 1 else 0 := by
  have h := hW.integral_hermiteProcess_mul 0 n t
  have hfun :
      (fun ω ↦ hermiteProcess 0 W t ω * hermiteProcess n W t ω) = hermiteProcess n W t := by
    ext ω; simp
  rw [hfun] at h
  change ∫ ω, hermiteProcess n W t ω ∂P =
    if 0 = n then (n ! : ℝ) * (t : ℝ) ^ n else 0 at h
  rw [h]
  cases n with
  | zero => simp
  | succ m => simp

end ProbabilityTheory.IsPreBrownianReal

/-! ### Filtered Brownian Hermite martingales and uncompensated non-martingale -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

open ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- Every Hermite process `hermiteProcess n W` of an `ℱ`-filtered pre-Brownian motion is strongly
adapted to `ℱ`. -/
theorem stronglyAdapted_hermiteProcess (hW : IsFilteredPreBrownianReal ℱ W P) (n : ℕ) :
    StronglyAdapted ℱ (hermiteProcess n W) := fun t ↦
  ((continuous_scaledHermite_right n (t : ℝ)).measurable.comp (hW.adapted t)).stronglyMeasurable

/-- **Conditional expectation identity for Brownian Hermite processes**: for any `ℱ`-filtered
pre-Brownian motion `W`, degree `n : ℕ`, and `s ≤ t`,
$\mathbb{E}[\mathcal{H}_n(t, W_t) \mid \mathcal{F}_s] = \mathcal{H}_n(s, W_s)$ `P`-almost surely. -/
theorem condExp_hermiteProcess (hW : IsFilteredPreBrownianReal ℱ W P) (n : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[hermiteProcess n W t | ℱ s] =ᵐ[P] hermiteProcess n W s := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  let term (k : ℕ) (ω : Ω) : ℝ :=
    ((n.choose k : ℝ) * hermiteProcess k W s ω) *
      scaledHermite (n - k) ((t - s : ℝ≥0) : ℝ) (W t ω - W s ω)
  have hsum_eq : hermiteProcess n W t = ∑ k ∈ Finset.range (n + 1), term k := by
    ext ω
    dsimp only [term]
    simp only [Finset.sum_apply, hermiteProcess_apply]
    have ht_eq : (t : ℝ) = (s : ℝ) + ((t - s : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_sub hst]; ring
    have hw_eq : W t ω = W s ω + (W t ω - W s ω) := by ring
    conv_lhs => rw [ht_eq, hw_eq]
    exact scaledHermite_add n (s : ℝ) ((t - s : ℝ≥0) : ℝ) (W s ω) (W t ω - W s ω)
  have hshift := hW.toIsPreBrownianReal.shift s
  have hinc_eq (k : ℕ) :
      (fun ω ↦ scaledHermite (n - k) ((t - s : ℝ≥0) : ℝ) (W t ω - W s ω)) =
        hermiteProcess (n - k) (fun u ω ↦ W (s + u) ω - W s ω) (t - s) := by
    ext ω; simp [add_tsub_cancel_of_le hst]
  have hL2_left (k : ℕ) : MemLp (fun ω ↦ (n.choose k : ℝ) * hermiteProcess k W s ω) 2 P :=
    (hW.memLp_hermiteProcess k s (by simp)).const_mul _
  have hL2_right (k : ℕ) :
      MemLp (fun ω ↦ scaledHermite (n - k) ((t - s : ℝ≥0) : ℝ) (W t ω - W s ω)) 2 P := by
    rw [hinc_eq]; exact hshift.memLp_hermiteProcess (n - k) (t - s) (by simp)
  have hint_term (k : ℕ) : Integrable (term k) P :=
    (hL2_left k).integrable_mul (hL2_right k)
  have hsm_left (k : ℕ) :
      StronglyMeasurable[ℱ s] (fun ω ↦ (n.choose k : ℝ) * hermiteProcess k W s ω) :=
    (hW.stronglyAdapted_hermiteProcess k s).const_mul (n.choose k : ℝ)
  have hcond_term (k : ℕ) :
      P[term k | ℱ s] =ᵐ[P]
        fun ω ↦ (n.choose k : ℝ) * hermiteProcess k W s ω *
          if n - k = 0 then 1 else 0 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ s) (hsm_left k)
      (hint_term k) ((hL2_right k).integrable (by norm_num))
    have hind := hW.condExp_comp_sub_eq_integral hst
      (continuous_scaledHermite_right (n - k) ((t - s : ℝ≥0) : ℝ)).stronglyMeasurable
    have hmean : ∫ ω, scaledHermite (n - k) ((t - s : ℝ≥0) : ℝ) (W t ω - W s ω) ∂P =
        if n - k = 0 then 1 else 0 := by
      have h := hshift.integral_hermiteProcess (n - k) (t - s)
      rwa [← hinc_eq k] at h
    filter_upwards [hpull, hind] with ω hp hi
    dsimp only [Pi.mul_apply] at hp
    exact hp.trans (by rw [hi, hmean])
  rw [hsum_eq]
  have hcond_sum := condExp_finsetSum (μ := P) (s := Finset.range (n + 1))
    (fun k _ ↦ hint_term k) (ℱ s)
  have hae_all : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range (n + 1),
      P[term k | ℱ s] ω =
        (n.choose k : ℝ) * hermiteProcess k W s ω * if n - k = 0 then 1 else 0 :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hcond_term k
  filter_upwards [hcond_sum, hae_all] with ω hcs hall
  rw [hcs, Finset.sum_apply, Finset.sum_congr rfl fun k hk ↦ hall k hk,
    Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro k hk
    rw [Finset.mem_range] at hk
    simp [show n - k ≠ 0 by omega]

/-- **Brownian Hermite martingale theorem**: for every `ℱ`-filtered pre-Brownian motion `W` and
degree `n : ℕ`, the Hermite process `hermiteProcess n W` is an `ℱ`-martingale under `P`. -/
theorem martingale_hermiteProcess (hW : IsFilteredPreBrownianReal ℱ W P) (n : ℕ) :
    Martingale (hermiteProcess n W) ℱ P :=
  ⟨hW.stronglyAdapted_hermiteProcess n, fun _ _ hst ↦ hW.condExp_hermiteProcess n hst⟩

/-- Degree-`1` Hermite martingale specialization (`hermiteProcess 1 W = W`). -/
theorem martingale_hermiteProcess_one (hW : IsFilteredPreBrownianReal ℱ W P) :
    Martingale (hermiteProcess 1 W) ℱ P :=
  hW.martingale_hermiteProcess 1

/-- Degree-`2` Hermite martingale specialization (`hermiteProcess 2 W`). -/
theorem martingale_hermiteProcess_two (hW : IsFilteredPreBrownianReal ℱ W P) :
    Martingale (hermiteProcess 2 W) ℱ P :=
  hW.martingale_hermiteProcess 2

/-- Degree-`3` Hermite martingale specialization (`hermiteProcess 3 W`). -/
theorem martingale_hermiteProcess_three (hW : IsFilteredPreBrownianReal ℱ W P) :
    Martingale (hermiteProcess 3 W) ℱ P :=
  hW.martingale_hermiteProcess 3

/-- Degree-`4` Hermite martingale specialization (`hermiteProcess 4 W`). -/
theorem martingale_hermiteProcess_four (hW : IsFilteredPreBrownianReal ℱ W P) :
    Martingale (hermiteProcess 4 W) ℱ P :=
  hW.martingale_hermiteProcess 4

/-- Explicit linear Brownian martingale $W_t$ coinciding with `hermiteProcess 1 W`. -/
theorem martingale_eval_eq_hermiteProcess_one (hW : IsFilteredPreBrownianReal ℱ W P) :
    hermiteProcess 1 W = W ∧ Martingale W ℱ P := by
  have heq : hermiteProcess 1 W = W := by ext t ω; simp
  exact ⟨heq, heq ▸ hW.martingale_hermiteProcess 1⟩

/-- Explicit quadratic Brownian martingale $W_t^2 - t$ coinciding with `hermiteProcess 2 W`. -/
theorem martingale_sq_sub_eq_hermiteProcess_two (hW : IsFilteredPreBrownianReal ℱ W P) :
    (hermiteProcess 2 W = fun t ω ↦ W t ω ^ 2 - (t : ℝ)) ∧
      Martingale (fun t ω ↦ W t ω ^ 2 - (t : ℝ)) ℱ P := by
  have heq : hermiteProcess 2 W = fun t ω ↦ W t ω ^ 2 - (t : ℝ) := by
    ext t ω; exact scaledHermite_two (t : ℝ) (W t ω)
  exact ⟨heq, heq ▸ hW.martingale_hermiteProcess 2⟩

/-- Explicit cubic Brownian martingale $W_t^3 - 3 t W_t$ obtained from `hermiteProcess 3 W`. -/
theorem martingale_cube_sub_three_mul (hW : IsFilteredPreBrownianReal ℱ W P) :
    Martingale (fun t ω ↦ W t ω ^ 3 - 3 * (t : ℝ) * W t ω) ℱ P := by
  have heq : hermiteProcess 3 W = fun t ω ↦ W t ω ^ 3 - 3 * (t : ℝ) * W t ω := by
    ext t ω; exact scaledHermite_three (t : ℝ) (W t ω)
  exact heq ▸ hW.martingale_hermiteProcess 3

/-- Explicit quartic Brownian martingale $W_t^4 - 6 t W_t^2 + 3 t^2$ obtained from
`hermiteProcess 4 W`. -/
theorem martingale_pow_four_sub_six_mul_add_three (hW : IsFilteredPreBrownianReal ℱ W P) :
    Martingale
      (fun t ω ↦ W t ω ^ 4 - 6 * (t : ℝ) * W t ω ^ 2 + 3 * (t : ℝ) ^ 2) ℱ P := by
  have heq : hermiteProcess 4 W =
      fun t ω ↦ W t ω ^ 4 - 6 * (t : ℝ) * W t ω ^ 2 + 3 * (t : ℝ) ^ 2 := by
    ext t ω; exact scaledHermite_four (t : ℝ) (W t ω)
  exact heq ▸ hW.martingale_hermiteProcess 4

/-- **Failure of the martingale property for uncompensated Brownian squares**: for every
`ℱ`-filtered pre-Brownian motion `W`, the process `t ↦ W_t^2` is not an `ℱ`-martingale under
`P` because $\mathbb{E}[W_1^2] = 1 \ne 0 = \mathbb{E}[W_0^2]$. -/
theorem not_martingale_sq (hW : IsFilteredPreBrownianReal ℱ W P) :
    ¬ Martingale (fun t ω ↦ W t ω ^ 2) ℱ P := by
  intro hm
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hset := hm.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ 1) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hset
  have h0 : ∫ ω, W 0 ω ^ 2 ∂P = 0 := by
    have hae : ∀ᵐ ω ∂P, W 0 ω ^ 2 = 0 := by
      filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω; simp [hω]
    rw [integral_congr_ae hae, integral_zero]
  have h1 : ∫ ω, W 1 ω ^ 2 ∂P = 1 := by
    have hl := (hW.hasLaw_eval 1).integral_comp (f := fun x : ℝ ↦ x ^ 2)
      (continuous_pow 2).aestronglyMeasurable
    simpa [TauCeti.Probability.integral_sq_gaussianReal] using hl
  linarith

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### Concrete `[Nontrivial]` witnesses on `ℕ → C(unitInterval, ℝ)` -/

namespace ProbabilityTheory

open TauCeti.Probability

section GluedWienerWitness

/-- Natural filtration of `gluedWienerProcess` on the canonical path space
`ℕ → C(unitInterval, ℝ)`. -/
def gluedWienerNaturalFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → C(unitInterval, ℝ))) :=
  Filtration.natural gluedWienerProcess
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable

/-- Unfolding identity for `gluedWienerNaturalFiltration`. -/
theorem gluedWienerNaturalFiltration_def :
    gluedWienerNaturalFiltration =
      Filtration.natural gluedWienerProcess
        fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable := by
  rfl

/-- `gluedWienerProcess` is a filtered pre-Brownian motion relative to
`gluedWienerNaturalFiltration` under `stdWienerInfinitePi`. -/
theorem isFilteredPreBrownianReal_gluedWienerProcess :
    IsFilteredPreBrownianReal gluedWienerNaturalFiltration gluedWienerProcess
      stdWienerInfinitePi :=
  isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable

/-- Positive witness: for every `n : ℕ`, `hermiteProcess n gluedWienerProcess` is a martingale
relative to `gluedWienerNaturalFiltration` under `stdWienerInfinitePi`. -/
theorem martingale_hermiteProcess_gluedWienerProcess (n : ℕ) :
    Martingale (hermiteProcess n gluedWienerProcess) gluedWienerNaturalFiltration
      stdWienerInfinitePi :=
  isFilteredPreBrownianReal_gluedWienerProcess.martingale_hermiteProcess n

/-- Negative witness: the uncompensated square `t ↦ (gluedWienerProcess t ω)^2` is not a
martingale relative to `gluedWienerNaturalFiltration` under `stdWienerInfinitePi`. -/
theorem not_martingale_sq_gluedWienerProcess :
    ¬ Martingale (fun t ω ↦ gluedWienerProcess t ω ^ 2) gluedWienerNaturalFiltration
        stdWienerInfinitePi :=
  isFilteredPreBrownianReal_gluedWienerProcess.not_martingale_sq

/-- Combined domain-authentic `[Nontrivial]` witness on `ℕ → C(unitInterval, ℝ)`: exhibits a
standard pathwise-continuous filtered Brownian motion whose compensated Hermite processes of every
degree `n : ℕ` are martingales while its uncompensated square fails to be a martingale. -/
theorem exists_nontrivial_hermiteProcess_martingale_and_not_sq :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      @IsBrownianReal Ω mΩ W P ∧
      @IsFilteredPreBrownianReal Ω mΩ ℱ W P ∧
      (∀ n : ℕ, @Martingale Ω ℝ ℝ≥0 _ mΩ _ _ (hermiteProcess n W) ℱ P) ∧
      ¬ @Martingale Ω ℝ ℝ≥0 _ mΩ _ _ (fun t ω ↦ W t ω ^ 2) ℱ P :=
  ⟨ℕ → C(unitInterval, ℝ), inferInstance, inferInstance, stdWienerInfinitePi, inferInstance,
    gluedWienerNaturalFiltration, gluedWienerProcess, isBrownianReal_gluedWienerProcess,
    isFilteredPreBrownianReal_gluedWienerProcess, martingale_hermiteProcess_gluedWienerProcess,
    not_martingale_sq_gluedWienerProcess⟩

end GluedWienerWitness

end ProbabilityTheory

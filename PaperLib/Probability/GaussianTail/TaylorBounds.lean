module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Alternating Exponential and Gaussian Integral Taylor Enclosures

This module develops the alternating Maclaurin partial sums of $e^{-t}$ (`Real.expNegTaylorPoly`),
their termwise Gaussian integral antiderivatives (`Real.gaussianTailTaylorPoly`) for
$\int_0^x e^{-u^2 / 2}\,\mathrm{d}u$, strict and non-strict even/odd Taylor enclosures on
$[0, \infty)$ with negative-axis reversal witnesses, and certified ten-digit rational enclosures for
the standard normal normalization constants $\sqrt{2\pi}$, $(\sqrt{2\pi})^{-1}$, and
$\sqrt{2 / \pi}$.

## Main declarations

- `Real.expNegTaylorPoly`: alternating Maclaurin partial sum
  $\sum_{k=0}^{n-1} (-t)^k / k!$ of $e^{-t}$.
- `Real.hasDerivAt_expNegTaylorPoly`, `Real.deriv_expNegTaylorPoly`: derivative recurrence
  $\frac{\mathrm{d}}{\mathrm{d}t} T_{n+1}(t) = -T_n(t)$.
- `Real.neg_one_pow_mul_exp_neg_sub_expNegTaylorPoly_nonneg`,
  `Real.neg_one_pow_mul_exp_neg_sub_expNegTaylorPoly_pos`: alternating remainder sign on
  $[0, \infty)$ and $(0, \infty)$.
- `Real.expNegTaylorPoly_even_le_exp_neg`, `Real.expNegTaylorPoly_even_lt_exp_neg`,
  `Real.exp_neg_le_expNegTaylorPoly_odd`, `Real.exp_neg_lt_expNegTaylorPoly_odd`: even-order lower
  and odd-order upper enclosures for $e^{-t}$, paired with the negative-axis sharpness witness
  `Real.not_exp_neg_le_expNegTaylorPoly_odd_neg_one`.
- `Real.gaussianTailTaylorPoly`: odd-degree Taylor polynomial
  $\sum_{k=0}^{n-1} (-1)^k x^{2k+1} / (2^k k! (2k+1))$ for $\int_0^x e^{-u^2/2}\,\mathrm{d}u$.
- `Real.hasDerivAt_gaussianTailTaylorPoly`, `Real.intervalIntegral_expNegTaylorPoly_sq_div_two`:
  antiderivative and interval-integral identities linking `Real.gaussianTailTaylorPoly` and
  `Real.expNegTaylorPoly`.
- `Real.gaussianTailTaylorPoly_even_le_integral`, `Real.gaussianTailTaylorPoly_even_lt_integral`,
  `Real.integral_le_gaussianTailTaylorPoly_odd`, `Real.integral_lt_gaussianTailTaylorPoly_odd`,
  `Real.not_integral_le_gaussianTailTaylorPoly_odd_neg_one`: Gaussian integral Taylor enclosures on
  $[0, \infty)$ and $(0, \infty)$ with negative-axis reversal witness.
- `Real.sqrt_two_pi_gt`, `Real.sqrt_two_pi_lt`, `Real.inv_sqrt_two_pi_gt`,
  `Real.inv_sqrt_two_pi_lt`, `Real.sqrt_two_div_pi_gt`, `Real.sqrt_two_div_pi_lt`: certified
  rational enclosures for $\sqrt{2\pi}$, $(\sqrt{2\pi})^{-1}$, and $\sqrt{2 / \pi}$.
-/

public section

noncomputable section

namespace Real

section ExpNegTaylor

/-- Alternating Maclaurin partial sum $\sum_{k=0}^{n-1} (-t)^k / k!$ of order $n$ for $e^{-t}$. -/
def expNegTaylorPoly (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-t) ^ k / (k.factorial : ℝ)

/-- Explicit finite-sum representation of `Real.expNegTaylorPoly`. -/
theorem expNegTaylorPoly_def (n : ℕ) (t : ℝ) :
    expNegTaylorPoly n t = ∑ k ∈ Finset.range n, (-t) ^ k / (k.factorial : ℝ) := by
  rfl

/-- The zero-term alternating Maclaurin sum `Real.expNegTaylorPoly 0 t` vanishes for every
$t \in \mathbb{R}$. -/
@[simp, grind =]
theorem expNegTaylorPoly_zero (t : ℝ) : expNegTaylorPoly 0 t = 0 := by
  simp [expNegTaylorPoly]

/-- Step recurrence appending the $n$-th Maclaurin term $(-t)^n / n!$ to
`Real.expNegTaylorPoly n t`. -/
theorem expNegTaylorPoly_succ (n : ℕ) (t : ℝ) :
    expNegTaylorPoly (n + 1) t = expNegTaylorPoly n t + (-t) ^ n / (n.factorial : ℝ) :=
  Finset.sum_range_succ _ n

/-- Every nonempty alternating Maclaurin partial sum `Real.expNegTaylorPoly (n + 1)` evaluates to
$1$ at $t = 0$. -/
@[simp, grind =]
theorem expNegTaylorPoly_zero_right (n : ℕ) : expNegTaylorPoly (n + 1) 0 = 1 := by
  induction n with
  | zero => simp [expNegTaylorPoly_succ]
  | succ k ih =>
    rw [expNegTaylorPoly_succ, ih]
    simp

private lemma hasDerivAt_neg_pow_div_succ_factorial (k : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (-u) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (-((-t) ^ k / (k.factorial : ℝ))) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (-u) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (-t) ^ k * (-1)) t :=
    ((hasDerivAt_id t).neg.pow (k + 1)).congr_deriv (by simp)
  refine (h1.div_const ((k + 1).factorial : ℝ)).congr_deriv ?_
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp [hk1]

/-- For every $n \in \mathbb{N}$ and $t \in \mathbb{R}$, `Real.expNegTaylorPoly (n + 1)` has
derivative `-Real.expNegTaylorPoly n t` at $t$. -/
theorem hasDerivAt_expNegTaylorPoly (n : ℕ) (t : ℝ) :
    HasDerivAt (expNegTaylorPoly (n + 1)) (-expNegTaylorPoly n t) t := by
  induction n with
  | zero =>
    have hconst : expNegTaylorPoly 1 = fun _ : ℝ ↦ (1 : ℝ) := by
      ext u
      simp [expNegTaylorPoly_succ]
    rw [hconst, expNegTaylorPoly_zero, neg_zero]
    exact hasDerivAt_const t 1
  | succ k ih =>
    have hfun : expNegTaylorPoly (k + 2) =
        fun u ↦ expNegTaylorPoly (k + 1) u + (-u) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      ext u
      exact expNegTaylorPoly_succ (k + 1) u
    rw [hfun, expNegTaylorPoly_succ, neg_add]
    exact ih.add (hasDerivAt_neg_pow_div_succ_factorial k t)

/-- Derivative formula $\frac{\mathrm{d}}{\mathrm{d}t} \mathrm{expNegTaylorPoly}_{n+1}(t) =
-\mathrm{expNegTaylorPoly}_n(t)$ for all $n \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
@[simp]
theorem deriv_expNegTaylorPoly (n : ℕ) (t : ℝ) :
    deriv (expNegTaylorPoly (n + 1)) t = -expNegTaylorPoly n t :=
  (hasDerivAt_expNegTaylorPoly n t).deriv

/-- Continuity of `Real.expNegTaylorPoly n` on $\mathbb{R}$ for every $n \in \mathbb{N}$. -/
@[fun_prop]
theorem continuous_expNegTaylorPoly (n : ℕ) : Continuous (expNegTaylorPoly n) := by
  rw [funext (expNegTaylorPoly_def n)]
  fun_prop

private lemma intervalIntegral_expNegRemainder (n : ℕ) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, (-1 : ℝ) ^ n * (Real.exp (-u) - expNegTaylorPoly n u)) =
      (-1 : ℝ) ^ (n + 1) * (Real.exp (-t) - expNegTaylorPoly (n + 1) t) := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun v ↦ (-1 : ℝ) ^ (n + 1) * (Real.exp (-v) - expNegTaylorPoly (n + 1) v))
        ((-1 : ℝ) ^ n * (Real.exp (-u) - expNegTaylorPoly n u)) u := by
    intro u _
    have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    refine ((hexp.sub (hasDerivAt_expNegTaylorPoly n u)).const_mul
      ((-1 : ℝ) ^ (n + 1))).congr_deriv ?_
    rw [pow_succ]
    ring
  have hint : IntervalIntegrable
      (fun u ↦ (-1 : ℝ) ^ n * (Real.exp (-u) - expNegTaylorPoly n u)) MeasureTheory.volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- Alternating remainder sign for $e^{-t}$: for every $n \in \mathbb{N}$ and $t \ge 0$,
$(-1)^n (e^{-t} - \mathrm{expNegTaylorPoly}_n(t)) \ge 0$. -/
theorem neg_one_pow_mul_exp_neg_sub_expNegTaylorPoly_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (-1 : ℝ) ^ n * (Real.exp (-t) - expNegTaylorPoly n t) := by
  induction n generalizing t with
  | zero => simp [(Real.exp_pos (-t)).le]
  | succ k ih =>
    rw [← intervalIntegral_expNegRemainder k t]
    exact intervalIntegral.integral_nonneg ht fun u hu ↦ ih hu.1

/-- Strict alternating remainder sign for $e^{-t}$: for every $n \in \mathbb{N}$ and $t > 0$,
$(-1)^n (e^{-t} - \mathrm{expNegTaylorPoly}_n(t)) > 0$. -/
theorem neg_one_pow_mul_exp_neg_sub_expNegTaylorPoly_pos (n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < (-1 : ℝ) ^ n * (Real.exp (-t) - expNegTaylorPoly n t) := by
  induction n generalizing t with
  | zero => simp [Real.exp_pos (-t)]
  | succ k ih =>
    rw [← intervalIntegral_expNegRemainder k t]
    refine intervalIntegral.integral_pos ht (Continuous.continuousOn (by fun_prop))
      (fun u hu ↦ neg_one_pow_mul_exp_neg_sub_expNegTaylorPoly_nonneg k hu.1.le)
      ⟨t, Set.right_mem_Icc.mpr ht.le, ih ht⟩

/-- Even-order Maclaurin partial sums bound $e^{-t}$ from below for all $m \in \mathbb{N}$ and
$t \ge 0$. -/
theorem expNegTaylorPoly_even_le_exp_neg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    expNegTaylorPoly (2 * m) t ≤ Real.exp (-t) := by
  have h := neg_one_pow_mul_exp_neg_sub_expNegTaylorPoly_nonneg (2 * m) ht
  have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
  linarith [hpow ▸ h]

/-- Strict even-order lower bound $\mathrm{expNegTaylorPoly}_{2m}(t) < e^{-t}$ for all
$m \in \mathbb{N}$ and $t > 0$. -/
theorem expNegTaylorPoly_even_lt_exp_neg (m : ℕ) {t : ℝ} (ht : 0 < t) :
    expNegTaylorPoly (2 * m) t < Real.exp (-t) := by
  have h := neg_one_pow_mul_exp_neg_sub_expNegTaylorPoly_pos (2 * m) ht
  have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
  linarith [hpow ▸ h]

/-- Odd-order Maclaurin partial sums bound $e^{-t}$ from above for all $m \in \mathbb{N}$ and
$t \ge 0$. -/
theorem exp_neg_le_expNegTaylorPoly_odd (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ expNegTaylorPoly (2 * m + 1) t := by
  have h := neg_one_pow_mul_exp_neg_sub_expNegTaylorPoly_nonneg (2 * m + 1) ht
  have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
  linarith [hpow ▸ h]

/-- Strict odd-order upper bound $e^{-t} < \mathrm{expNegTaylorPoly}_{2m+1}(t)$ for all
$m \in \mathbb{N}$ and $t > 0$. -/
theorem exp_neg_lt_expNegTaylorPoly_odd (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) < expNegTaylorPoly (2 * m + 1) t := by
  have h := neg_one_pow_mul_exp_neg_sub_expNegTaylorPoly_pos (2 * m + 1) ht
  have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
  linarith [hpow ▸ h]

/-- Domain sharpness witness on $\mathbb{R}$: at $t = -1 < 0$, the odd-order upper bound
$e^{-t} \le \mathrm{expNegTaylorPoly}_1(t)$ fails because $e^1 > 1$. -/
theorem not_exp_neg_le_expNegTaylorPoly_odd_neg_one :
    ¬ Real.exp (-(-1 : ℝ)) ≤ expNegTaylorPoly 1 (-1) := by
  rw [not_le, neg_neg]
  have hpoly : expNegTaylorPoly 1 (-1) = 1 := by simp [expNegTaylorPoly_succ]
  rw [hpoly]
  exact Real.one_lt_exp_iff.mpr zero_lt_one

end ExpNegTaylor

section GaussianTailTaylor

/-- Odd-degree Taylor polynomial
$\sum_{k=0}^{n-1} (-1)^k x^{2k+1} / (2^k k! (2k+1))$ obtained by integrating
`Real.expNegTaylorPoly n (u ^ 2 / 2)` termwise on $[0, x]$. -/
def gaussianTailTaylorPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 ^ k * k.factorial * (2 * k + 1) : ℕ) : ℝ)

/-- Explicit finite-sum representation of `Real.gaussianTailTaylorPoly`. -/
theorem gaussianTailTaylorPoly_def (n : ℕ) (x : ℝ) :
    gaussianTailTaylorPoly n x =
      ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 ^ k * k.factorial * (2 * k + 1) : ℕ) : ℝ) := by
  rfl

/-- The zero-term Gaussian integral Taylor polynomial vanishes identically on $\mathbb{R}$. -/
@[simp, grind =]
theorem gaussianTailTaylorPoly_zero (x : ℝ) : gaussianTailTaylorPoly 0 x = 0 := by
  simp [gaussianTailTaylorPoly]

/-- Step recurrence appending the degree-$(2n + 1)$ term to `Real.gaussianTailTaylorPoly n x`. -/
theorem gaussianTailTaylorPoly_succ (n : ℕ) (x : ℝ) :
    gaussianTailTaylorPoly (n + 1) x =
      gaussianTailTaylorPoly n x +
        (-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 ^ n * n.factorial * (2 * n + 1) : ℕ) : ℝ) :=
  Finset.sum_range_succ _ n

/-- Every `Real.gaussianTailTaylorPoly n` vanishes at the origin $x = 0$. -/
@[simp, grind =]
theorem gaussianTailTaylorPoly_zero_right (n : ℕ) : gaussianTailTaylorPoly n 0 = 0 := by
  simp [gaussianTailTaylorPoly]

/-- Odd symmetry `Real.gaussianTailTaylorPoly n (-x) = -Real.gaussianTailTaylorPoly n x` for all
$n \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem gaussianTailTaylorPoly_neg (n : ℕ) (x : ℝ) :
    gaussianTailTaylorPoly n (-x) = -gaussianTailTaylorPoly n x := by
  simp only [gaussianTailTaylorPoly, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hodd : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := Odd.neg_pow ⟨k, rfl⟩ x
  rw [hodd]
  ring

private lemma hasDerivAt_gaussianTailTerm (k : ℕ) (x : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 ^ k * k.factorial * (2 * k + 1) : ℕ) : ℝ))
      ((-(x ^ 2 / 2)) ^ k / (k.factorial : ℝ)) x := by
  have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (2 * k + 1)) (((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k)) x := by
    simpa using hasDerivAt_pow (2 * k + 1) x
  refine ((hpow.const_mul ((-1 : ℝ) ^ k)).div_const
    ((2 ^ k * k.factorial * (2 * k + 1) : ℕ) : ℝ)).congr_deriv ?_
  have h2k1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have htwo : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k two_ne_zero
  push_cast
  have hxpow : x ^ (2 * k) = (x ^ 2) ^ k := by rw [← pow_mul]
  have hneg : (-(x ^ 2 / 2)) ^ k = (-1 : ℝ) ^ k * (x ^ 2) ^ k / (2 : ℝ) ^ k := by
    rw [← neg_one_mul, mul_pow, div_pow, mul_div_assoc]
  rw [hxpow, hneg]
  field_simp [h2k1, hfac, htwo]

/-- For every $n \in \mathbb{N}$ and $x \in \mathbb{R}$, `Real.gaussianTailTaylorPoly n` has
derivative `Real.expNegTaylorPoly n (x ^ 2 / 2)` at $x$. -/
theorem hasDerivAt_gaussianTailTaylorPoly (n : ℕ) (x : ℝ) :
    HasDerivAt (gaussianTailTaylorPoly n) (expNegTaylorPoly n (x ^ 2 / 2)) x := by
  induction n with
  | zero =>
    have h0 : gaussianTailTaylorPoly 0 = fun _ : ℝ ↦ (0 : ℝ) := by
      ext u
      exact gaussianTailTaylorPoly_zero u
    rw [h0, expNegTaylorPoly_zero]
    exact hasDerivAt_const x 0
  | succ k ih =>
    have hfun : gaussianTailTaylorPoly (k + 1) = fun u ↦ gaussianTailTaylorPoly k u +
        (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 ^ k * k.factorial * (2 * k + 1) : ℕ) : ℝ) := by
      ext u
      exact gaussianTailTaylorPoly_succ k u
    rw [hfun, expNegTaylorPoly_succ]
    exact ih.add (hasDerivAt_gaussianTailTerm k x)

/-- Derivative identity $\frac{\mathrm{d}}{\mathrm{d}x} \mathrm{gaussianTailTaylorPoly}_n(x) =
\mathrm{expNegTaylorPoly}_n(x^2 / 2)$ for all $n \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
@[simp]
theorem deriv_gaussianTailTaylorPoly (n : ℕ) (x : ℝ) :
    deriv (gaussianTailTaylorPoly n) x = expNegTaylorPoly n (x ^ 2 / 2) :=
  (hasDerivAt_gaussianTailTaylorPoly n x).deriv

/-- Continuity of `Real.gaussianTailTaylorPoly n` on $\mathbb{R}$ for every $n \in \mathbb{N}$. -/
@[fun_prop]
theorem continuous_gaussianTailTaylorPoly (n : ℕ) : Continuous (gaussianTailTaylorPoly n) := by
  rw [funext (gaussianTailTaylorPoly_def n)]
  fun_prop

/-- Fundamental-theorem-of-calculus identity
$\int_0^x \mathrm{expNegTaylorPoly}_n(u^2 / 2)\,\mathrm{d}u =
\mathrm{gaussianTailTaylorPoly}_n(x)$ for all $n \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem intervalIntegral_expNegTaylorPoly_sq_div_two (n : ℕ) (x : ℝ) :
    (∫ u in (0 : ℝ)..x, expNegTaylorPoly n (u ^ 2 / 2)) = gaussianTailTaylorPoly n x := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (gaussianTailTaylorPoly n) (expNegTaylorPoly n (u ^ 2 / 2)) u :=
    fun u _ ↦ hasDerivAt_gaussianTailTaylorPoly n u
  have hint : IntervalIntegrable (fun u ↦ expNegTaylorPoly n (u ^ 2 / 2))
      MeasureTheory.volume 0 x :=
    Continuous.intervalIntegrable (by fun_prop) 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    gaussianTailTaylorPoly_zero_right, sub_zero]

private lemma exp_neg_sq_div_two_eq (u : ℝ) :
    Real.exp (-u ^ 2 / 2) = Real.exp (-(u ^ 2 / 2)) := by
  ring_nf

/-- Even-order Gaussian Taylor polynomials bound $\int_0^x e^{-u^2 / 2}\,\mathrm{d}u$ from below for
all $m \in \mathbb{N}$ and $x \ge 0$. -/
theorem gaussianTailTaylorPoly_even_le_integral (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    gaussianTailTaylorPoly (2 * m) x ≤ ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) := by
  rw [← intervalIntegral_expNegTaylorPoly_sq_div_two]
  refine intervalIntegral.integral_mono_on hx
    (Continuous.intervalIntegrable (by fun_prop) 0 x)
    (Continuous.intervalIntegrable (by fun_prop) 0 x) fun u _ ↦ ?_
  rw [exp_neg_sq_div_two_eq]
  exact expNegTaylorPoly_even_le_exp_neg m (by positivity)

/-- Strict even-order Gaussian Taylor lower bound for all $m \in \mathbb{N}$ and $x > 0$. -/
theorem gaussianTailTaylorPoly_even_lt_integral (m : ℕ) {x : ℝ} (hx : 0 < x) :
    gaussianTailTaylorPoly (2 * m) x < ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) := by
  rw [← intervalIntegral_expNegTaylorPoly_sq_div_two]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hx
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
    (fun u _ ↦ ?_) ⟨x, Set.right_mem_Icc.mpr hx.le, ?_⟩
  · rw [exp_neg_sq_div_two_eq]
    exact expNegTaylorPoly_even_le_exp_neg m (by positivity)
  · rw [exp_neg_sq_div_two_eq]
    exact expNegTaylorPoly_even_lt_exp_neg m (by positivity)

/-- Odd-order Gaussian Taylor polynomials bound $\int_0^x e^{-u^2 / 2}\,\mathrm{d}u$ from above for
all $m \in \mathbb{N}$ and $x \ge 0$. -/
theorem integral_le_gaussianTailTaylorPoly_odd (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2)) ≤ gaussianTailTaylorPoly (2 * m + 1) x := by
  rw [← intervalIntegral_expNegTaylorPoly_sq_div_two]
  refine intervalIntegral.integral_mono_on hx
    (Continuous.intervalIntegrable (by fun_prop) 0 x)
    (Continuous.intervalIntegrable (by fun_prop) 0 x) fun u _ ↦ ?_
  rw [exp_neg_sq_div_two_eq]
  exact exp_neg_le_expNegTaylorPoly_odd m (by positivity)

/-- Strict odd-order Gaussian Taylor upper bound for all $m \in \mathbb{N}$ and $x > 0$. -/
theorem integral_lt_gaussianTailTaylorPoly_odd (m : ℕ) {x : ℝ} (hx : 0 < x) :
    (∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2)) < gaussianTailTaylorPoly (2 * m + 1) x := by
  rw [← intervalIntegral_expNegTaylorPoly_sq_div_two]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hx
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
    (fun u _ ↦ ?_) ⟨x, Set.right_mem_Icc.mpr hx.le, ?_⟩
  · rw [exp_neg_sq_div_two_eq]
    exact exp_neg_le_expNegTaylorPoly_odd m (by positivity)
  · rw [exp_neg_sq_div_two_eq]
    exact exp_neg_lt_expNegTaylorPoly_odd m (by positivity)

/-- Domain sharpness witness on $\mathbb{R}$: at $x = -1 < 0$, the odd-order upper bound
$\int_0^x e^{-u^2 / 2}\,\mathrm{d}u \le \mathrm{gaussianTailTaylorPoly}_1(x)$ reverses strictly. -/
theorem not_integral_le_gaussianTailTaylorPoly_odd_neg_one :
    ¬ (∫ u in (0 : ℝ)..(-1 : ℝ), Real.exp (-u ^ 2 / 2)) ≤ gaussianTailTaylorPoly 1 (-1) := by
  rw [not_le]
  have hlt : (∫ u in (0 : ℝ)..(1 : ℝ), Real.exp (-u ^ 2 / 2)) < gaussianTailTaylorPoly 1 1 :=
    integral_lt_gaussianTailTaylorPoly_odd 0 zero_lt_one
  have hint : (∫ u in (0 : ℝ)..(-1 : ℝ), Real.exp (-u ^ 2 / 2)) =
      -(∫ u in (0 : ℝ)..(1 : ℝ), Real.exp (-u ^ 2 / 2)) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 : ℝ))
      (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2))
    simp only [neg_sq, neg_zero] at hcomp
    rw [hcomp, intervalIntegral.integral_symm]
  rw [gaussianTailTaylorPoly_neg, hint]
  exact neg_lt_neg hlt

end GaussianTailTaylor

section NormalConstants

/-- Certified ten-decimal lower bound $2.5066282746 < \sqrt{2\pi}$. -/
theorem sqrt_two_pi_gt : (2.5066282746 : ℝ) < Real.sqrt (2 * Real.pi) := by
  rw [Real.lt_sqrt (by norm_num)]
  calc (2.5066282746 : ℝ) ^ 2 < 2 * 3.14159265358979323846 := by norm_num
    _ < 2 * Real.pi := by linarith [Real.pi_gt_d20]

/-- Certified ten-decimal upper bound $\sqrt{2\pi} < 2.5066282747$. -/
theorem sqrt_two_pi_lt : Real.sqrt (2 * Real.pi) < (2.5066282747 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  calc 2 * Real.pi < 2 * 3.14159265358979323847 := by linarith [Real.pi_lt_d20]
    _ < (2.5066282747 : ℝ) ^ 2 := by norm_num

/-- Certified ten-decimal lower bound $0.3989422804 < (\sqrt{2\pi})^{-1}$. -/
theorem inv_sqrt_two_pi_gt : (0.3989422804 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
  have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  rw [← Real.sqrt_inv, Real.lt_sqrt (by norm_num), ← one_div, lt_div_iff₀ h2pi]
  calc (0.3989422804 : ℝ) ^ 2 * (2 * Real.pi)
      < (0.3989422804 : ℝ) ^ 2 * (2 * 3.14159265358979323847) := by
        gcongr
        exact Real.pi_lt_d20
    _ < 1 := by norm_num

/-- Certified ten-decimal upper bound $(\sqrt{2\pi})^{-1} < 0.3989422805$. -/
theorem inv_sqrt_two_pi_lt : (Real.sqrt (2 * Real.pi))⁻¹ < (0.3989422805 : ℝ) := by
  have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  rw [← Real.sqrt_inv, Real.sqrt_lt' (by norm_num), ← one_div, div_lt_iff₀ h2pi]
  calc (1 : ℝ) < (0.3989422805 : ℝ) ^ 2 * (2 * 3.14159265358979323846) := by norm_num
    _ < (0.3989422805 : ℝ) ^ 2 * (2 * Real.pi) := by
        gcongr
        exact Real.pi_gt_d20

/-- Certified ten-decimal lower bound $0.7978845608 < \sqrt{2 / \pi}$. -/
theorem sqrt_two_div_pi_gt : (0.7978845608 : ℝ) < Real.sqrt (2 / Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hpi]
  calc (0.7978845608 : ℝ) ^ 2 * Real.pi
      < (0.7978845608 : ℝ) ^ 2 * 3.14159265358979323847 := by
        gcongr
        exact Real.pi_lt_d20
    _ < 2 := by norm_num

/-- Certified ten-decimal upper bound $\sqrt{2 / \pi} < 0.7978845609$. -/
theorem sqrt_two_div_pi_lt : Real.sqrt (2 / Real.pi) < (0.7978845609 : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hpi]
  calc (2 : ℝ) < (0.7978845609 : ℝ) ^ 2 * 3.14159265358979323846 := by norm_num
    _ < (0.7978845609 : ℝ) ^ 2 * Real.pi := by
        gcongr
        exact Real.pi_gt_d20

end NormalConstants

end Real

end

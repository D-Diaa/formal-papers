module

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.PSeries

/-!
# Complementary Exponential Integral, Riemann's $R$-Function, and Prime-Power Counting

This module develops three classical special functions from Riemann's memoir on the distribution of
prime numbers:

1. **The entire complementary exponential integral** $\mathrm{Ein}(s)$
   (`Complex.complementaryExpIntegral`):
   \[
     \mathrm{Ein}(s) = \sum_{n=0}^\infty \frac{(-1)^n s^{n+1}}{(n + 1)(n + 1)!},
   \]
   with absolute summability, holomorphicity, differential equation
   $s\,\mathrm{Ein}'(s) = 1 - e^{-s}$, identification
   $\mathrm{Ein}(x) = -S(-x)$ with `Real.expIntegralSeries`, and Sweeney's relation
   $E_1(x) = -\gamma - \log x + \mathrm{Re}(\mathrm{Ein}(x))$ for $x > 0$.
2. **Gram's entire series** $\mathrm{ERi}(s)$ (`Complex.riemannERi`) and **Riemann's function**
   $\mathrm{Ri}(x)$ (`Real.riemannR`):
   \[
     \mathrm{ERi}(s) = 1 + \sum_{n=0}^\infty \frac{s^{n+1}}{(n + 1)(n + 1)!\,\zeta(n + 2)},
     \qquad
     \mathrm{Ri}(x) = \mathrm{Re}(\mathrm{ERi}(\log x)) \quad (x > 0),
   \]
   with absolute convergence for all $s \in \mathbb{C}$, real series expansion for $x > 0$, lower
   bound $\mathrm{Ri}(x) \ge 1$ on $[1, \infty)$, and strict monotonicity on $[1, \infty)$.
3. **Riemann's prime-power counting function** $\Pi(x)$ (`Real.riemannPrimeCounting`):
   \[
     \Pi(x) = \sum_{k=1}^\infty \frac{1}{k}\,\pi(x^{1/k}) \quad (x \ge 0),
   \]
   totalized to $0$ for $x < 0$, together with finite support, explicit finite-sum truncation,
   vanishing for $x < 2$, normalization $\Pi(2) = 1$, nonnegativity, global monotonicity on
   $\mathbb{R}$, and comparison $\pi(\lfloor x \rfloor) \le \Pi(x)$.

Every theorem in this module is proved unconditionally under standard Lean axioms.

## Main declarations

- `Complex.complementaryExpIntegral`, `Complex.complementaryExpIntegral_def`,
  `Complex.complementaryExpIntegral_apply`, `Complex.summable_norm_complementaryExpIntegral_term`,
  `Complex.summable_complementaryExpIntegral_term`, `Complex.hasSum_complementaryExpIntegral`,
  `Complex.complementaryExpIntegral_zero`,
  `Complex.complementaryExpIntegral_eq_neg_complexExpIntegralSeries_neg`,
  `Complex.differentiable_complementaryExpIntegral`,
  `Complex.mul_deriv_complementaryExpIntegral`, `Complex.ofReal_expIntegralSeries_neg`,
  `Complex.complementaryExpIntegral_ofReal`, `Complex.complementaryExpIntegral_ofReal_re`,
  `Complex.complementaryExpIntegral_ofReal_im`,
  `Real.expIntegralE1_eq_sub_add_complementaryExpIntegral`: entire complementary exponential
  integral $\mathrm{Ein}(s)$ and bridges to `Real.expIntegralSeries` and `Real.expIntegralE1`.
- `Complex.riemannERi`, `Complex.riemannERi_def`, `Complex.riemannERi_apply`,
  `Complex.summable_norm_riemannERi_term`, `Complex.summable_riemannERi_term`,
  `Complex.hasSum_riemannERi_sub_one`, `Complex.riemannERi_zero`, `Complex.riemannERi_ofReal_im`:
  Gram's entire series $\mathrm{ERi}(s)$.
- `Real.riemannR`, `Real.riemannR_def`, `Real.riemannR_of_pos`, `Real.riemannR_of_nonpos`,
  `Real.riemannR_zero`, `Real.riemannR_one`, `Real.summable_riemannR_term`,
  `Real.riemannR_eq_tsum`, `Real.one_le_riemannR_of_one_le`,
  `Real.strictMonoOn_riemannR_Ici_one`: Riemann's function $\mathrm{Ri}(x)$ and its real series
  and monotonicity properties.
- `Real.riemannPrimeCounting`, `Real.riemannPrimeCounting_def`,
  `Real.riemannPrimeCounting_of_nonneg`, `Real.riemannPrimeCounting_of_nonpos`,
  `Real.riemannPrimeCounting_term_eq_zero_of_lt_pow`, `Real.summable_riemannPrimeCounting_term`,
  `Real.riemannPrimeCounting_eq_finset_sum`, `Real.riemannPrimeCounting_of_lt_two`,
  `Real.riemannPrimeCounting_zero`, `Real.riemannPrimeCounting_one`,
  `Real.riemannPrimeCounting_two`, `Real.riemannPrimeCounting_nonneg`,
  `Real.riemannPrimeCounting_mono`, `Real.primeCounting_le_riemannPrimeCounting`: Riemann's
  prime-power counting function $\Pi(x)$.
-/

public section

/-! ### 1. The Entire Complementary Exponential Integral $\mathrm{Ein}(s)$ -/

namespace Complex

/-- The entire complementary exponential integral
$\mathrm{Ein}(s) = \sum_{n=0}^\infty \frac{(-1)^n s^{n+1}}{(n + 1)(n + 1)!}$. -/
noncomputable def complementaryExpIntegral (s : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n * s ^ (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ))

/-- Definitional unfolding lemma for `Complex.complementaryExpIntegral`. -/
lemma complementaryExpIntegral_def :
    complementaryExpIntegral =
      fun s : ℂ ↦
        ∑' n : ℕ, (-1 : ℂ) ^ n * s ^ (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ)) := by
  rfl

/-- Pointwise `tsum` evaluation of `Complex.complementaryExpIntegral`. -/
lemma complementaryExpIntegral_apply (s : ℂ) :
    complementaryExpIntegral s =
      ∑' n : ℕ, (-1 : ℂ) ^ n * s ^ (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ)) := by
  rfl

/-- Absolute summability of the series defining `Complex.complementaryExpIntegral`. -/
theorem summable_norm_complementaryExpIntegral_term (s : ℂ) :
    Summable (fun n : ℕ ↦
      ‖(-1 : ℂ) ^ n * s ^ (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ))‖) := by
  have hmaj : Summable (fun n : ℕ ↦ ‖s‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ‖s‖).comp_injective Nat.succ_injective
  refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast, Complex.norm_natCast]
  have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h1_le : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hden : ((n + 1).factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
    nlinarith
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg s) _) hfac_pos hden

/-- Unconditional summability of the series defining `Complex.complementaryExpIntegral`. -/
theorem summable_complementaryExpIntegral_term (s : ℂ) :
    Summable (fun n : ℕ ↦
      (-1 : ℂ) ^ n * s ^ (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ))) :=
  (summable_norm_complementaryExpIntegral_term s).of_norm

/-- `HasSum` characterization of `Complex.complementaryExpIntegral`. -/
theorem hasSum_complementaryExpIntegral (s : ℂ) :
    HasSum
      (fun n : ℕ ↦ (-1 : ℂ) ^ n * s ^ (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ)))
      (complementaryExpIntegral s) :=
  (summable_complementaryExpIntegral_term s).hasSum

/-- At the origin $s = 0$, the complementary exponential integral vanishes:
$\mathrm{Ein}(0) = 0$. -/
@[simp, grind =]
theorem complementaryExpIntegral_zero : complementaryExpIntegral 0 = 0 := by
  simp [complementaryExpIntegral_apply]

/-- Identification of `Complex.complementaryExpIntegral` with the negated complex exponential
integral series at $-s$: $\mathrm{Ein}(s) = -E(-s)$. -/
theorem complementaryExpIntegral_eq_neg_complexExpIntegralSeries_neg (s : ℂ) :
    complementaryExpIntegral s = -SiegelShidlovsky.complexExpIntegralSeries (-s) := by
  rw [complementaryExpIntegral_apply, SiegelShidlovsky.complexExpIntegralSeries_apply, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rw [neg_pow s (n + 1), pow_succ (-1 : ℂ) n]
  ring

/-- `Complex.complementaryExpIntegral` is an entire function on $\mathbb{C}$. -/
theorem differentiable_complementaryExpIntegral : Differentiable ℂ complementaryExpIntegral := by
  have hfun : complementaryExpIntegral =
      fun s : ℂ ↦ -SiegelShidlovsky.complexExpIntegralSeries (-s) :=
    funext complementaryExpIntegral_eq_neg_complexExpIntegralSeries_neg
  rw [hfun]
  exact (SiegelShidlovsky.differentiable_complexExpIntegralSeries.comp differentiable_neg).neg

/-- Defining first-order differential equation $s\,\mathrm{Ein}'(s) = 1 - e^{-s}$ for every
$s \in \mathbb{C}$. -/
theorem mul_deriv_complementaryExpIntegral (s : ℂ) :
    s * deriv complementaryExpIntegral s = 1 - Complex.exp (-s) := by
  have hfun : complementaryExpIntegral =
      fun z : ℂ ↦ -SiegelShidlovsky.complexExpIntegralSeries (-z) :=
    funext complementaryExpIntegral_eq_neg_complexExpIntegralSeries_neg
  have hd : HasDerivAt complementaryExpIntegral
      (deriv SiegelShidlovsky.complexExpIntegralSeries (-s)) s := by
    rw [hfun]
    have h1 := (SiegelShidlovsky.differentiable_complexExpIntegralSeries (-s)).hasDerivAt.comp s
      (hasDerivAt_neg s)
    exact h1.neg.congr_deriv (by ring)
  rw [hd.deriv]
  have hE := SiegelShidlovsky.mul_deriv_complexExpIntegralSeries (-s)
  linear_combination -hE

/-- Bridge between `Real.expIntegralSeries` at $-x$ and `Complex.complementaryExpIntegral` at
$(x : \mathbb{C})$: $(S(-x) : \mathbb{C}) = -\mathrm{Ein}(x)$. -/
theorem ofReal_expIntegralSeries_neg (x : ℝ) :
    (Real.expIntegralSeries (-x) : ℂ) = -complementaryExpIntegral (x : ℂ) := by
  rw [complementaryExpIntegral_eq_neg_complexExpIntegralSeries_neg, neg_neg,
    ← SiegelShidlovsky.complexExpIntegralSeries_ofReal (-x), Complex.ofReal_neg]

/-- Real-argument evaluation of `Complex.complementaryExpIntegral`:
$\mathrm{Ein}(x) = -(S(-x) : \mathbb{C})$. -/
theorem complementaryExpIntegral_ofReal (x : ℝ) :
    complementaryExpIntegral (x : ℂ) = -(Real.expIntegralSeries (-x) : ℂ) := by
  rw [ofReal_expIntegralSeries_neg, neg_neg]

/-- Real part of `Complex.complementaryExpIntegral` on the real axis:
$\mathrm{Re}(\mathrm{Ein}(x)) = -S(-x)$. -/
theorem complementaryExpIntegral_ofReal_re (x : ℝ) :
    (complementaryExpIntegral (x : ℂ)).re = -Real.expIntegralSeries (-x) := by
  rw [complementaryExpIntegral_ofReal, Complex.neg_re, Complex.ofReal_re]

/-- Imaginary part of `Complex.complementaryExpIntegral` vanishes on the real axis. -/
theorem complementaryExpIntegral_ofReal_im (x : ℝ) :
    (complementaryExpIntegral (x : ℂ)).im = 0 := by
  rw [complementaryExpIntegral_ofReal, Complex.neg_im, Complex.ofReal_im, neg_zero]

end Complex

namespace Real

/-- Relation between `Real.expIntegralE1` and `Complex.complementaryExpIntegral` for $x > 0$:
$E_1(x) = -\gamma - \log x + \mathrm{Re}(\mathrm{Ein}(x))$. -/
theorem expIntegralE1_eq_sub_add_complementaryExpIntegral {x : ℝ} (hx : 0 < x) :
    expIntegralE1 x =
      -eulerMascheroniConstant - log x + (Complex.complementaryExpIntegral (x : ℂ)).re := by
  rw [expIntegralE1_eq_series hx, Complex.complementaryExpIntegral_ofReal_re]
  ring

end Real

/-! ### 2. Gram's Entire Series $\mathrm{ERi}(s)$ and Riemann's Function $\mathrm{Ri}(x)$ -/

private lemma summable_one_div_nat_add_one_pow {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℝ) ^ k)) := by
  have h1 : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) ^ k)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have h2 := (summable_nat_add_iff 1).mpr h1
  simpa [Nat.cast_add, Nat.cast_one] using h2

private lemma riemannZeta_nat_eq_ofReal_tsum {k : ℕ} (hk : 2 ≤ k) :
    riemannZeta (k : ℂ) = ((∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℝ) ^ k) : ℝ) : ℂ) := by
  have hre : 1 < ((k : ℂ)).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < k)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, Complex.ofReal_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [Complex.cpow_natCast]
  push_cast
  rfl

private lemma im_riemannZeta_nat {k : ℕ} (hk : 2 ≤ k) :
    (riemannZeta (k : ℂ)).im = 0 := by
  rw [riemannZeta_nat_eq_ofReal_tsum hk, Complex.ofReal_im]

private lemma coe_re_riemannZeta_nat {k : ℕ} (hk : 2 ≤ k) :
    (((riemannZeta (k : ℂ)).re : ℝ) : ℂ) = riemannZeta (k : ℂ) := by
  apply Complex.ext
  · simp
  · simp [im_riemannZeta_nat hk]

private lemma one_le_re_riemannZeta_nat {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ (riemannZeta (k : ℂ)).re := by
  rw [riemannZeta_nat_eq_ofReal_tsum hk, Complex.ofReal_re]
  calc (1 : ℝ) = (1 : ℝ) / (((0 : ℕ) + 1 : ℝ) ^ k) := by simp
    _ ≤ ∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℝ) ^ k) :=
      (summable_one_div_nat_add_one_pow hk).le_tsum 0 fun m _ ↦ by positivity

private lemma one_le_norm_riemannZeta_nat {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ ‖riemannZeta (k : ℂ)‖ :=
  (one_le_re_riemannZeta_nat hk).trans (Complex.re_le_norm _)

namespace Complex

/-- Gram's entire series for Riemann's prime-counting approximation:
$\mathrm{ERi}(s) = 1 + \sum_{n=0}^\infty \frac{s^{n+1}}{(n + 1)(n + 1)!\,\zeta(n + 2)}$. -/
noncomputable def riemannERi (s : ℂ) : ℂ :=
  1 + ∑' n : ℕ,
    s ^ (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ) * riemannZeta ((n + 2 : ℕ) : ℂ))

/-- Definitional unfolding lemma for `Complex.riemannERi`. -/
lemma riemannERi_def :
    riemannERi = fun s : ℂ ↦
      1 + ∑' n : ℕ,
        s ^ (n + 1) /
          (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ) * riemannZeta ((n + 2 : ℕ) : ℂ)) := by
  rfl

/-- Pointwise evaluation of `Complex.riemannERi`. -/
lemma riemannERi_apply (s : ℂ) :
    riemannERi s =
      1 + ∑' n : ℕ,
        s ^ (n + 1) /
          (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ) * riemannZeta ((n + 2 : ℕ) : ℂ)) := by
  rfl

/-- Absolute summability of the series defining `Complex.riemannERi` for every
$s \in \mathbb{C}$. -/
theorem summable_norm_riemannERi_term (s : ℂ) :
    Summable (fun n : ℕ ↦
      ‖s ^ (n + 1) /
        (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ) * riemannZeta ((n + 2 : ℕ) : ℂ))‖) := by
  have hmaj : Summable (fun n : ℕ ↦ ‖s‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ‖s‖).comp_injective Nat.succ_injective
  refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h1_le_n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have h1_le_z : (1 : ℝ) ≤ ‖riemannZeta ((n + 2 : ℕ) : ℂ)‖ :=
    one_le_norm_riemannZeta_nat (by omega)
  have hprod : ((n + 1).factorial : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) * ‖riemannZeta ((n + 2 : ℕ) : ℂ)‖ := by
    have h1 : ((n + 1).factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
      nlinarith
    nlinarith
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg s) _) hfac_pos hprod

/-- Unconditional summability of the series defining `Complex.riemannERi` for every
$s \in \mathbb{C}$. -/
theorem summable_riemannERi_term (s : ℂ) :
    Summable (fun n : ℕ ↦
      s ^ (n + 1) /
        (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ) * riemannZeta ((n + 2 : ℕ) : ℂ))) :=
  (summable_norm_riemannERi_term s).of_norm

/-- `HasSum` characterization of $\mathrm{ERi}(s) - 1$. -/
theorem hasSum_riemannERi_sub_one (s : ℂ) :
    HasSum
      (fun n : ℕ ↦
        s ^ (n + 1) /
          (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ) * riemannZeta ((n + 2 : ℕ) : ℂ)))
      (riemannERi s - 1) := by
  simpa [riemannERi_apply] using (summable_riemannERi_term s).hasSum

/-- At the origin $s = 0$, Gram's entire series takes the value $\mathrm{ERi}(0) = 1$. -/
@[simp, grind =]
theorem riemannERi_zero : riemannERi 0 = 1 := by
  simp [riemannERi_apply]

/-- For every real $x$, $\mathrm{ERi}(x)$ has vanishing imaginary part. -/
theorem riemannERi_ofReal_im (x : ℝ) : (riemannERi (x : ℂ)).im = 0 := by
  rw [riemannERi_apply, Complex.add_im, Complex.one_im, zero_add,
    Complex.im_tsum (summable_riemannERi_term (x : ℂ))]
  have hterm : ∀ n : ℕ,
      ((x : ℂ) ^ (n + 1) /
        (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ) * riemannZeta ((n + 2 : ℕ) : ℂ))).im = 0 := by
    intro n
    rw [← coe_re_riemannZeta_nat (by omega : 2 ≤ n + 2)]
    have hcast :
        (x : ℂ) ^ (n + 1) /
          (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ) *
            (((riemannZeta ((n + 2 : ℕ) : ℂ)).re : ℝ) : ℂ)) =
        (((x ^ (n + 1) /
          (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) *
            (riemannZeta ((n + 2 : ℕ) : ℂ)).re)) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_im]
  rw [tsum_congr hterm, tsum_zero]

end Complex

namespace Real

/-- Riemann's prime-counting approximation $\mathrm{Ri}(x) = \mathrm{Re}(\mathrm{ERi}(\log x))$
for $x > 0$, totalized to $0$ for $x \le 0$. -/
noncomputable def riemannR (x : ℝ) : ℝ :=
  if 0 < x then (Complex.riemannERi (log x : ℂ)).re else 0

/-- Definitional unfolding lemma for `Real.riemannR`. -/
lemma riemannR_def :
    riemannR = fun x : ℝ ↦ if 0 < x then (Complex.riemannERi (log x : ℂ)).re else 0 := by
  rfl

/-- Evaluation of `Real.riemannR` on $(0, \infty)$. -/
theorem riemannR_of_pos {x : ℝ} (hx : 0 < x) :
    riemannR x = (Complex.riemannERi (log x : ℂ)).re := by
  simp [riemannR_def, hx]

/-- Totalized value of `Real.riemannR` on $(-\infty, 0]$. -/
theorem riemannR_of_nonpos {x : ℝ} (hx : x ≤ 0) : riemannR x = 0 := by
  simp [riemannR_def, not_lt.mpr hx]

/-- Totalized value `Real.riemannR 0 = 0`. -/
@[simp, grind =]
theorem riemannR_zero : riemannR 0 = 0 :=
  riemannR_of_nonpos le_rfl

/-- Value of Riemann's function at $x = 1$: $\mathrm{Ri}(1) = 1$. -/
@[simp, grind =]
theorem riemannR_one : riemannR 1 = 1 := by
  rw [riemannR_of_pos zero_lt_one, log_one, Complex.ofReal_zero, Complex.riemannERi_zero,
    Complex.one_re]

private lemma re_riemannERi_term_ofReal (y : ℝ) (n : ℕ) :
    ((y : ℂ) ^ (n + 1) /
      (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ) * riemannZeta ((n + 2 : ℕ) : ℂ))).re =
    y ^ (n + 1) /
      (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) * (riemannZeta ((n + 2 : ℕ) : ℂ)).re) := by
  have hcast :
      (y : ℂ) ^ (n + 1) /
        (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ) * riemannZeta ((n + 2 : ℕ) : ℂ)) =
      (((y ^ (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) *
          (riemannZeta ((n + 2 : ℕ) : ℂ)).re)) : ℝ) : ℂ) := by
    rw [← coe_re_riemannZeta_nat (by omega : 2 ≤ n + 2)]
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

/-- Summability of the real Gram series defining `Real.riemannR`. -/
theorem summable_riemannR_term (x : ℝ) :
    Summable (fun n : ℕ ↦
      (log x) ^ (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) * (riemannZeta ((n + 2 : ℕ) : ℂ)).re)) := by
  have hre := Complex.reCLM.summable (Complex.summable_riemannERi_term (log x : ℂ))
  refine hre.congr fun n ↦ ?_
  exact re_riemannERi_term_ofReal (log x) n

/-- Real Gram series expansion of `Real.riemannR` for every $x > 0$:
$\mathrm{Ri}(x) = 1 + \sum_{n=0}^\infty \frac{(\log x)^{n+1}}{(n + 1)(n + 1)!\,\zeta(n + 2)}$. -/
theorem riemannR_eq_tsum {x : ℝ} (hx : 0 < x) :
    riemannR x = 1 + ∑' n : ℕ,
      (log x) ^ (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) * (riemannZeta ((n + 2 : ℕ) : ℂ)).re) := by
  rw [riemannR_of_pos hx, Complex.riemannERi_apply, Complex.add_re, Complex.one_re,
    Complex.re_tsum (Complex.summable_riemannERi_term (log x : ℂ))]
  congr 1
  exact tsum_congr fun n ↦ re_riemannERi_term_ofReal (log x) n

/-- For every $x \ge 1$, Riemann's function satisfies $\mathrm{Ri}(x) \ge 1$. -/
theorem one_le_riemannR_of_one_le {x : ℝ} (hx : 1 ≤ x) : 1 ≤ riemannR x := by
  rw [riemannR_eq_tsum (zero_lt_one.trans_le hx)]
  have hlog : 0 ≤ log x := log_nonneg hx
  have hnn : 0 ≤ ∑' n : ℕ,
      (log x) ^ (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) * (riemannZeta ((n + 2 : ℕ) : ℂ)).re) := by
    refine tsum_nonneg fun n ↦ ?_
    have hz : 0 < (riemannZeta ((n + 2 : ℕ) : ℂ)).re :=
      zero_lt_one.trans_le (one_le_re_riemannZeta_nat (by omega))
    positivity
  linarith

/-- Strict monotonicity of `Real.riemannR` on $[1, \infty)$. -/
theorem strictMonoOn_riemannR_Ici_one : StrictMonoOn riemannR (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  rw [riemannR_eq_tsum hx0, riemannR_eq_tsum hy0]
  have hlogx : 0 ≤ log x := log_nonneg hx
  have hloglt : log x < log y := log_lt_log hx0 hxy
  have hden_pos : ∀ n : ℕ,
      0 < (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) * (riemannZeta ((n + 2 : ℕ) : ℂ)).re) := by
    intro n
    have hz : 0 < (riemannZeta ((n + 2 : ℕ) : ℂ)).re :=
      zero_lt_one.trans_le (one_le_re_riemannZeta_nat (by omega))
    positivity
  have hsum_lt :
      (∑' n : ℕ, (log x) ^ (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) * (riemannZeta ((n + 2 : ℕ) : ℂ)).re)) <
      ∑' n : ℕ, (log y) ^ (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) * (riemannZeta ((n + 2 : ℕ) : ℂ)).re) := by
    refine (summable_riemannR_term x).tsum_lt_tsum (i := 0) ?_ ?_ (summable_riemannR_term y)
    · intro n
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hlogx hloglt.le _) (hden_pos n).le
    · exact div_lt_div_of_pos_right (by simpa using hloglt) (hden_pos 0)
  linarith

/-! ### 3. Riemann's Prime-Power Counting Function $\Pi(x)$ -/

/-- Riemann's prime-power counting function
$\Pi(x) = \sum_{k=1}^\infty \frac{1}{k}\,\pi(x^{1/k})$ for $x \ge 0$, totalized to $0$ for
$x < 0$. -/
noncomputable def riemannPrimeCounting (x : ℝ) : ℝ :=
  if 0 ≤ x then
    ∑' k : ℕ,
      (Nat.primeCounting ⌊x ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊ : ℝ) / ((k + 1 : ℕ) : ℝ)
  else 0

/-- Definitional unfolding lemma for `Real.riemannPrimeCounting`. -/
lemma riemannPrimeCounting_def :
    riemannPrimeCounting = fun x : ℝ ↦
      if 0 ≤ x then
        ∑' k : ℕ,
          (Nat.primeCounting ⌊x ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊ : ℝ) / ((k + 1 : ℕ) : ℝ)
      else 0 := by
  rfl

/-- Evaluation of `Real.riemannPrimeCounting` on $[0, \infty)$. -/
theorem riemannPrimeCounting_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    riemannPrimeCounting x =
      ∑' k : ℕ,
        (Nat.primeCounting ⌊x ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊ : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  simp [riemannPrimeCounting_def, hx]

/-- Vanishing of `Real.riemannPrimeCounting` on $(-\infty, 0]$. -/
theorem riemannPrimeCounting_of_nonpos {x : ℝ} (hx : x ≤ 0) : riemannPrimeCounting x = 0 := by
  rcases eq_or_lt_of_le hx with rfl | hxneg
  · rw [riemannPrimeCounting_of_nonneg le_rfl]
    have hzero : ∀ k : ℕ,
        (Nat.primeCounting ⌊(0 : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊ : ℝ) /
          ((k + 1 : ℕ) : ℝ) = 0 := by
      intro k
      have hpos : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Real.zero_rpow hpos, Nat.floor_zero, Nat.primeCounting_zero, Nat.cast_zero, zero_div]
    rw [tsum_congr hzero, tsum_zero]
  · simp [riemannPrimeCounting_def, not_le.mpr hxneg]

private lemma rpow_inv_nat_lt_two_of_abs_lt {x : ℝ} {k : ℕ} (hk : |x| < (2 : ℝ) ^ (k + 1)) :
    x ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) < 2 := by
  have hexp_pos : (0 : ℝ) < (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
  have h2pow : ((2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) = 2 := by
    rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul : (((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) = 1 := by
      field_simp
    rw [hmul, Real.rpow_one]
  have habs_lt : |x| ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) < 2 := by
    calc |x| ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))
      _ < ((2 : ℝ) ^ (k + 1)) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
        Real.rpow_lt_rpow (abs_nonneg x) hk hexp_pos
      _ = 2 := h2pow
  by_cases hx0 : 0 ≤ x
  · rwa [abs_of_nonneg hx0] at habs_lt
  · have hxneg : x < 0 := not_le.mp hx0
    rw [Real.rpow_def_of_neg hxneg]
    have hlog : Real.log x = Real.log (-x) := by rw [← Real.log_neg_eq_log]
    have hle : Real.exp (Real.log x * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) *
        Real.cos (((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) * Real.pi) ≤
        (-x) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      rw [hlog, ← Real.rpow_def_of_pos (neg_pos.mpr hxneg)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (neg_pos.mpr hxneg).le _) (Real.cos_le_one _)
    rw [abs_of_neg hxneg] at habs_lt
    exact hle.trans_lt habs_lt

/-- Every term of `Real.riemannPrimeCounting` with $x < 2^{k+1}$ (for $x \ge 0$) vanishes. -/
theorem riemannPrimeCounting_term_eq_zero_of_lt_pow {x : ℝ} (hx : 0 ≤ x) {k : ℕ}
    (hk : x < (2 : ℝ) ^ (k + 1)) :
    (Nat.primeCounting ⌊x ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊ : ℝ) / ((k + 1 : ℕ) : ℝ) = 0 := by
  have hlt : x ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) < 2 :=
    rpow_inv_nat_lt_two_of_abs_lt (by rwa [abs_of_nonneg hx])
  have hfl : ⌊x ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊ < 2 :=
    (Nat.floor_lt' (by norm_num : 2 ≠ 0)).mpr (by simpa using hlt)
  have hpc : Nat.primeCounting ⌊x ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊ = 0 :=
    Nat.primeCounting_eq_zero_iff.mpr (by omega)
  rw [hpc, Nat.cast_zero, zero_div]

/-- The series defining `Real.riemannPrimeCounting` has finite support and is therefore summable
for every $x \in \mathbb{R}$. -/
theorem summable_riemannPrimeCounting_term (x : ℝ) :
    Summable (fun k : ℕ ↦
      (Nat.primeCounting ⌊x ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊ : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
  let K : ℕ := ⌊|x|⌋₊
  refine summable_of_ne_finset_zero (s := Finset.range K) fun k hk ↦ ?_
  have hKk : K ≤ k := by simpa [Finset.mem_range] using hk
  have habs_lt : |x| < (2 : ℝ) ^ (k + 1) := by
    have h1 : |x| < (K : ℝ) + 1 := Nat.lt_floor_add_one |x|
    have h2 : K + 1 < 2 ^ (K + 1) := Nat.lt_two_pow_self
    have h3 : ((K + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (K + 1) := by exact_mod_cast h2
    have h4 : (2 : ℝ) ^ (K + 1) ≤ (2 : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.add_le_add_right hKk 1)
    push_cast at h3
    linarith
  have hlt : x ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) < 2 := rpow_inv_nat_lt_two_of_abs_lt habs_lt
  have hfl : ⌊x ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊ < 2 :=
    (Nat.floor_lt' (by norm_num : 2 ≠ 0)).mpr (by simpa using hlt)
  have hpc : Nat.primeCounting ⌊x ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊ = 0 :=
    Nat.primeCounting_eq_zero_iff.mpr (by omega)
  rw [hpc, Nat.cast_zero, zero_div]

/-- Exact finite-sum truncation of `Real.riemannPrimeCounting` for $0 \le x < 2^{K+1}$:
$\Pi(x) = \sum_{k=0}^{K-1} \frac{1}{k+1}\,\pi(\lfloor x^{1/(k+1)} \rfloor)$. -/
theorem riemannPrimeCounting_eq_finset_sum {x : ℝ} (hx : 0 ≤ x) {K : ℕ}
    (hK : x < (2 : ℝ) ^ (K + 1)) :
    riemannPrimeCounting x =
      ∑ k ∈ Finset.range K,
        (Nat.primeCounting ⌊x ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊ : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  rw [riemannPrimeCounting_of_nonneg hx]
  refine tsum_eq_sum fun k hk ↦ ?_
  have hKk : K ≤ k := by simpa [Finset.mem_range] using hk
  have hpow : (2 : ℝ) ^ (K + 1) ≤ (2 : ℝ) ^ (k + 1) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.add_le_add_right hKk 1)
  exact riemannPrimeCounting_term_eq_zero_of_lt_pow hx (hK.trans_le hpow)

/-- Vanishing of `Real.riemannPrimeCounting` for every $x < 2$: $\Pi(x) = 0$. -/
theorem riemannPrimeCounting_of_lt_two {x : ℝ} (hx : x < 2) : riemannPrimeCounting x = 0 := by
  by_cases hx0 : 0 ≤ x
  · have hK : x < (2 : ℝ) ^ (0 + 1) := by simpa using hx
    simpa using riemannPrimeCounting_eq_finset_sum hx0 hK
  · exact riemannPrimeCounting_of_nonpos (le_of_not_ge hx0)

/-- Value `Real.riemannPrimeCounting 0 = 0`. -/
@[simp, grind =]
theorem riemannPrimeCounting_zero : riemannPrimeCounting 0 = 0 :=
  riemannPrimeCounting_of_lt_two (by norm_num)

/-- Value `Real.riemannPrimeCounting 1 = 0`. -/
@[simp, grind =]
theorem riemannPrimeCounting_one : riemannPrimeCounting 1 = 0 :=
  riemannPrimeCounting_of_lt_two (by norm_num)

/-- Normalization `Real.riemannPrimeCounting 2 = 1`. -/
@[simp, grind =]
theorem riemannPrimeCounting_two : riemannPrimeCounting 2 = 1 := by
  have h := riemannPrimeCounting_eq_finset_sum (by norm_num : (0 : ℝ) ≤ 2) (K := 1)
    (by norm_num : (2 : ℝ) < (2 : ℝ) ^ (1 + 1))
  rw [h, Finset.sum_range_one]
  norm_num [Nat.primeCounting_eq_primeCounting'_succ]
  decide

/-- Nonnegativity $\Pi(x) \ge 0$ for every $x \in \mathbb{R}$. -/
theorem riemannPrimeCounting_nonneg (x : ℝ) : 0 ≤ riemannPrimeCounting x := by
  by_cases hx : 0 ≤ x
  · rw [riemannPrimeCounting_of_nonneg hx]
    exact tsum_nonneg fun k ↦ by positivity
  · rw [riemannPrimeCounting_of_nonpos (le_of_not_ge hx)]

/-- Global monotonicity of `Real.riemannPrimeCounting` on $\mathbb{R}$. -/
theorem riemannPrimeCounting_mono : Monotone riemannPrimeCounting := by
  intro x y hxy
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := hx.trans hxy
    rw [riemannPrimeCounting_of_nonneg hx, riemannPrimeCounting_of_nonneg hy]
    refine (summable_riemannPrimeCounting_term x).tsum_le_tsum (fun k ↦ ?_)
      (summable_riemannPrimeCounting_term y)
    have hrpow : x ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ y ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow hx hxy (by positivity)
    have hfl : ⌊x ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊ ≤ ⌊y ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊ :=
      Nat.floor_mono hrpow
    have hpc : Nat.primeCounting ⌊x ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊ ≤
        Nat.primeCounting ⌊y ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊ :=
      Nat.monotone_primeCounting hfl
    exact div_le_div_of_nonneg_right (by exact_mod_cast hpc) (by positivity)
  · rw [riemannPrimeCounting_of_nonpos (le_of_not_ge hx)]
    exact riemannPrimeCounting_nonneg y

/-- Lower comparison with the classical prime counting function:
$\pi(\lfloor x \rfloor) \le \Pi(x)$ for every $x \in \mathbb{R}$. -/
theorem primeCounting_le_riemannPrimeCounting (x : ℝ) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ riemannPrimeCounting x := by
  by_cases hx : 0 ≤ x
  · rw [riemannPrimeCounting_of_nonneg hx]
    have h0 : (Nat.primeCounting ⌊x⌋₊ : ℝ) =
        (Nat.primeCounting ⌊x ^ ((1 : ℝ) / ((0 + 1 : ℕ) : ℝ))⌋₊ : ℝ) / ((0 + 1 : ℕ) : ℝ) := by
      simp
    rw [h0]
    exact (summable_riemannPrimeCounting_term x).le_tsum 0 fun k _ ↦ by positivity
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos (le_of_not_ge hx)
    rw [hfl, Nat.primeCounting_zero, Nat.cast_zero]
    exact riemannPrimeCounting_nonneg x

end Real

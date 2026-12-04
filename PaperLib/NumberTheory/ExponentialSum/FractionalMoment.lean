module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fractional-Power Taylor Remainders and Six-Variable Moment Cancellation

This module formalizes the second- and third-order fractional-power Taylor remainders of
$(N_0 + m)^{3/2}$ and $(N_0 + m)^{1/2}$ around a base scale $N_0$, proves their differentiability,
continuity, derivative formulas, and quantitative Taylor remainder bounds on $|m| \le N_0 / 2$,
defines the alternating six-variable sign vector $\sigma = (1, 1, 1, -1, -1, -1)$ together with
the Prouhet--Tarry--Escott vector $(1, 5, 6, 2, 3, 7)$, and proves the exact cancellation of
lower-order polynomial terms under first- and second-moment matching, isolating the cubic moment
$\sum_{i=0}^5 \sigma_i n_i^3$.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.NumberTheory.ExponentialSum.fractionalCubicRemainder`: second-order Taylor remainder
  of $(N_0 + m)^{3/2}$ around $N_0$.
- `PaperLib.NumberTheory.ExponentialSum.fractionalQuarticRemainder`: third-order Taylor remainder
  of $(N_0 + m)^{1/2}$ around $N_0$.
- `PaperLib.NumberTheory.ExponentialSum.sixVarSign`: alternating six-variable sign vector
  $(1, 1, 1, -1, -1, -1) : \mathrm{Fin}\,6 \to \mathbb{R}$.
- `PaperLib.NumberTheory.ExponentialSum.tarryEscottVec`: Prouhet--Tarry--Escott vector
  $(1, 5, 6, 2, 3, 7) : \mathrm{Fin}\,6 \to \mathbb{R}$.

## Main results

- `PaperLib.NumberTheory.ExponentialSum.rpow_three_halves_eq_fractionalCubicRemainder`,
  `PaperLib.NumberTheory.ExponentialSum.hasDerivAt_fractionalCubicRemainder`,
  `PaperLib.NumberTheory.ExponentialSum.differentiableAt_fractionalCubicRemainder`,
  `PaperLib.NumberTheory.ExponentialSum.continuousAt_fractionalCubicRemainder`,
  `PaperLib.NumberTheory.ExponentialSum.deriv_fractionalCubicRemainder`,
  `PaperLib.NumberTheory.ExponentialSum.abs_fractionalCubicRemainder_le`: algebraic expansion,
  regularity, derivative formula, and cubic Taylor remainder bound on $|m| \le N_0 / 2$ for
  $(N_0 + m)^{3/2}$.
- `PaperLib.NumberTheory.ExponentialSum.rpow_one_half_eq_fractionalQuarticRemainder`,
  `PaperLib.NumberTheory.ExponentialSum.hasDerivAt_fractionalQuarticRemainder`,
  `PaperLib.NumberTheory.ExponentialSum.differentiableAt_fractionalQuarticRemainder`,
  `PaperLib.NumberTheory.ExponentialSum.continuousAt_fractionalQuarticRemainder`,
  `PaperLib.NumberTheory.ExponentialSum.deriv_fractionalQuarticRemainder`,
  `PaperLib.NumberTheory.ExponentialSum.abs_fractionalQuarticRemainder_le`: algebraic expansion,
  regularity, derivative formula, and quartic Taylor remainder bound on $|m| \le N_0 / 2$ for
  $(N_0 + m)^{1/2}$.
- `PaperLib.NumberTheory.ExponentialSum.sum_sixVarSign_rpow_three_halves_eq`,
  `PaperLib.NumberTheory.ExponentialSum.abs_sum_sixVarSign_rpow_three_halves_le_iff`,
  `PaperLib.NumberTheory.ExponentialSum.sum_sixVarSign_rpow_one_half_eq`,
  `PaperLib.NumberTheory.ExponentialSum.abs_sum_sixVarSign_cube_le_of_rpow_one_half`:
  six-variable moment cancellation identities and quantitative cubic moment extraction bound.
- `PaperLib.NumberTheory.ExponentialSum.sum_sixVarSign_mul_tarryEscottVec`,
  `PaperLib.NumberTheory.ExponentialSum.sum_sixVarSign_mul_tarryEscottVec_sq`,
  `PaperLib.NumberTheory.ExponentialSum.sum_sixVarSign_mul_tarryEscottVec_cube`,
  `PaperLib.NumberTheory.ExponentialSum.abs_mul_tarryEscottVec_le_half`,
  `PaperLib.NumberTheory.ExponentialSum.sum_sixVarSign_mul_scaled_tarryEscottVec`,
  `PaperLib.NumberTheory.ExponentialSum.sum_sixVarSign_mul_scaled_tarryEscottVec_sq`,
  `PaperLib.NumberTheory.ExponentialSum.sum_sixVarSign_mul_scaled_tarryEscottVec_cube_ne_zero`:
  first and second signed moment vanishing, non-vanishing cubic moment, and scaled admissibility of
  `tarryEscottVec`.

## References

* E. Bombieri and H. Iwaniec, *On the order of $\zeta(\frac{1}{2} + i t)$* (1986), Ann. Scuola Norm.
  Sup. Pisa Cl. Sci. (4) **13**, no. 3, 449--472.
* S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums* (1991), London
  Math. Soc. Lecture Note Ser. **126**, Cambridge Univ. Press.
* [L.-K. Hua, *Introduction to Number Theory*][hua1982house] (1982), Springer.
* [E. T. Whittaker and G. N. Watson, *A course of modern analysis*][WW21] (2021), 5th ed.,
  Cambridge Univ. Press, doi:10.1017/9781009004091, ISBN 978-1-316-51893-9, Zbl 1468.30001.

## Tags

exponential sum, Bombieri-Iwaniec method, Taylor remainder, Prouhet-Tarry-Escott, moment
cancellation
-/

public section

namespace PaperLib.NumberTheory.ExponentialSum

section FractionalTaylorRemainder

open Set

/-- For $N_0, m \in \mathbb{R}$, the second-order Taylor remainder in the fractional-power
expansion of $(N_0 + m)^{3/2}$ around $N_0$:
$(N_0 + m)^{3/2} - (N_0^{3/2} + \frac{3}{2} N_0^{1/2} m + \frac{3}{8} N_0^{-1/2} m^2)$. -/
noncomputable def fractionalCubicRemainder (N₀ m : ℝ) : ℝ :=
  (N₀ + m) ^ ((3 : ℝ) / 2) -
    (N₀ ^ ((3 : ℝ) / 2) + (3 / 2) * N₀ ^ ((1 : ℝ) / 2) * m +
      (3 / 8) * N₀ ^ (-(1 : ℝ) / 2) * m ^ 2)

/-- Pointwise evaluation of `fractionalCubicRemainder` at $(N_0, m) \in \mathbb{R}^2$. -/
lemma fractionalCubicRemainder_apply (N₀ m : ℝ) :
    fractionalCubicRemainder N₀ m =
      (N₀ + m) ^ ((3 : ℝ) / 2) -
        (N₀ ^ ((3 : ℝ) / 2) + (3 / 2) * N₀ ^ ((1 : ℝ) / 2) * m +
          (3 / 8) * N₀ ^ (-(1 : ℝ) / 2) * m ^ 2) := by
  rfl

/-- For every $N_0 \in \mathbb{R}$, `fractionalCubicRemainder` vanishes at $m = 0$. -/
@[simp, grind =]
lemma fractionalCubicRemainder_zero (N₀ : ℝ) :
    fractionalCubicRemainder N₀ 0 = 0 := by
  rw [fractionalCubicRemainder_apply]
  ring

/-- Exact second-order fractional-power decomposition of $(N_0 + m)^{3/2}$ around $N_0$ for all
$N_0, m \in \mathbb{R}$. -/
theorem rpow_three_halves_eq_fractionalCubicRemainder (N₀ m : ℝ) :
    (N₀ + m) ^ ((3 : ℝ) / 2) =
      N₀ ^ ((3 : ℝ) / 2) + (3 / 2) * N₀ ^ ((1 : ℝ) / 2) * m +
        (3 / 8) * N₀ ^ (-(1 : ℝ) / 2) * m ^ 2 + fractionalCubicRemainder N₀ m := by
  rw [fractionalCubicRemainder_apply]
  ring

/-- For $N_0, m \in \mathbb{R}$, the third-order Taylor remainder in the fractional-power
expansion of $(N_0 + m)^{1/2}$ around $N_0$:
$(N_0 + m)^{1/2} - (N_0^{1/2} + \frac{1}{2} N_0^{-1/2} m - \frac{1}{8} N_0^{-3/2} m^2 +
\frac{1}{16} N_0^{-5/2} m^3)$. -/
noncomputable def fractionalQuarticRemainder (N₀ m : ℝ) : ℝ :=
  (N₀ + m) ^ ((1 : ℝ) / 2) -
    (N₀ ^ ((1 : ℝ) / 2) + (1 / 2) * N₀ ^ (-(1 : ℝ) / 2) * m -
      (1 / 8) * N₀ ^ (-(3 : ℝ) / 2) * m ^ 2 + (1 / 16) * N₀ ^ (-(5 : ℝ) / 2) * m ^ 3)

/-- Pointwise evaluation of `fractionalQuarticRemainder` at $(N_0, m) \in \mathbb{R}^2$. -/
lemma fractionalQuarticRemainder_apply (N₀ m : ℝ) :
    fractionalQuarticRemainder N₀ m =
      (N₀ + m) ^ ((1 : ℝ) / 2) -
        (N₀ ^ ((1 : ℝ) / 2) + (1 / 2) * N₀ ^ (-(1 : ℝ) / 2) * m -
          (1 / 8) * N₀ ^ (-(3 : ℝ) / 2) * m ^ 2 + (1 / 16) * N₀ ^ (-(5 : ℝ) / 2) * m ^ 3) := by
  rfl

/-- For every $N_0 \in \mathbb{R}$, `fractionalQuarticRemainder` vanishes at $m = 0$. -/
@[simp, grind =]
lemma fractionalQuarticRemainder_zero (N₀ : ℝ) :
    fractionalQuarticRemainder N₀ 0 = 0 := by
  rw [fractionalQuarticRemainder_apply]
  ring

/-- Exact third-order fractional-power decomposition of $(N_0 + m)^{1/2}$ around $N_0$ for all
$N_0, m \in \mathbb{R}$. -/
theorem rpow_one_half_eq_fractionalQuarticRemainder (N₀ m : ℝ) :
    (N₀ + m) ^ ((1 : ℝ) / 2) =
      N₀ ^ ((1 : ℝ) / 2) + (1 / 2) * N₀ ^ (-(1 : ℝ) / 2) * m -
        (1 / 8) * N₀ ^ (-(3 : ℝ) / 2) * m ^ 2 + (1 / 16) * N₀ ^ (-(5 : ℝ) / 2) * m ^ 3 +
        fractionalQuarticRemainder N₀ m := by
  rw [fractionalQuarticRemainder_apply]
  ring

private lemma hasDerivAt_shift_rpow {N₀ p m : ℝ} (hpos : 0 < N₀ + m) :
    HasDerivAt (fun s : ℝ ↦ (N₀ + s) ^ p) (p * (N₀ + m) ^ (p - 1)) m := by
  have h1 : HasDerivAt (fun s : ℝ ↦ N₀ + s) 1 m := by
    simpa using (hasDerivAt_id m).const_add N₀
  convert h1.rpow_const (Or.inl hpos.ne') using 1
  ring

private lemma hasDerivAt_const_mul_shift_rpow_eq {N₀ c p d q s : ℝ} (hpos : 0 < N₀ + s)
    (hd : d = c * p) (hq : q = p - 1) :
    HasDerivAt (fun u : ℝ ↦ c * (N₀ + u) ^ p) (d * (N₀ + s) ^ q) s := by
  subst hd hq
  convert (hasDerivAt_shift_rpow (p := p) hpos).const_mul c using 1
  ring

private lemma hasDerivAt_const_add_mul (a b s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ a + b * u) b s := by
  simpa using ((hasDerivAt_id s).const_mul b).const_add a

private lemma hasDerivAt_const_mul_sq (c q : ℝ) {d : ℝ} (hd : d = 2 * c) {N₀ : ℝ} (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c * N₀ ^ q * u ^ 2) (d * N₀ ^ q * s) s := by
  subst hd
  convert (hasDerivAt_pow 2 s).const_mul (c * N₀ ^ q) using 1
  push_cast
  ring

/-- Derivative of `fractionalCubicRemainder` in its second argument at any $m \in \mathbb{R}$
with $N_0 + m > 0$, confirming that the linear and quadratic coefficients $\frac{3}{2} N_0^{1/2}$
and $\frac{3}{8} N_0^{-1/2}$ match the first and second Taylor coefficients of
$s \mapsto (N_0 + s)^{3/2}$ at $s = 0$ when $N_0 > 0$. -/
theorem hasDerivAt_fractionalCubicRemainder {N₀ m : ℝ} (hpos : 0 < N₀ + m) :
    HasDerivAt (fractionalCubicRemainder N₀)
      ((3 / 2) * (N₀ + m) ^ ((1 : ℝ) / 2) -
        ((3 / 2) * N₀ ^ ((1 : ℝ) / 2) + (3 / 4) * N₀ ^ (-(1 : ℝ) / 2) * m)) m := by
  rw [funext (fractionalCubicRemainder_apply N₀)]
  have h0 : HasDerivAt (fun s : ℝ ↦ (N₀ + s) ^ ((3 : ℝ) / 2))
      ((3 / 2) * (N₀ + m) ^ ((1 : ℝ) / 2)) m := by
    convert hasDerivAt_shift_rpow (p := (3 : ℝ) / 2) hpos using 1
    rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by ring]
  exact h0.sub ((hasDerivAt_const_add_mul _ _ m).add (hasDerivAt_const_mul_sq _ _ (by norm_num) m))

/-- Differentiability of `fractionalCubicRemainder` in its second argument at any
$m \in \mathbb{R}$ satisfying $N_0 + m > 0$. -/
@[fun_prop]
theorem differentiableAt_fractionalCubicRemainder {N₀ m : ℝ} (hpos : 0 < N₀ + m) :
    DifferentiableAt ℝ (fractionalCubicRemainder N₀) m :=
  (hasDerivAt_fractionalCubicRemainder hpos).differentiableAt

/-- Continuity of `fractionalCubicRemainder` in its second argument at any $m \in \mathbb{R}$
satisfying $N_0 + m > 0$. -/
@[fun_prop]
theorem continuousAt_fractionalCubicRemainder {N₀ m : ℝ} (hpos : 0 < N₀ + m) :
    ContinuousAt (fractionalCubicRemainder N₀) m :=
  (differentiableAt_fractionalCubicRemainder hpos).continuousAt

/-- Pointwise `deriv` formula for `fractionalCubicRemainder` at any $m \in \mathbb{R}$
satisfying $N_0 + m > 0$. -/
theorem deriv_fractionalCubicRemainder {N₀ m : ℝ} (hpos : 0 < N₀ + m) :
    deriv (fractionalCubicRemainder N₀) m =
      (3 / 2) * (N₀ + m) ^ ((1 : ℝ) / 2) -
        ((3 / 2) * N₀ ^ ((1 : ℝ) / 2) + (3 / 4) * N₀ ^ (-(1 : ℝ) / 2) * m) :=
  (hasDerivAt_fractionalCubicRemainder hpos).deriv

/-- Derivative of `fractionalQuarticRemainder` in its second argument at any
$m \in \mathbb{R}$ with $N_0 + m > 0$, confirming that the linear, quadratic, and cubic
coefficients $\frac{1}{2} N_0^{-1/2}$, $-\frac{1}{8} N_0^{-3/2}$, and $\frac{1}{16} N_0^{-5/2}$
match the Taylor coefficients of $s \mapsto (N_0 + s)^{1/2}$ at $s = 0$ when $N_0 > 0$. -/
theorem hasDerivAt_fractionalQuarticRemainder {N₀ m : ℝ} (hpos : 0 < N₀ + m) :
    HasDerivAt (fractionalQuarticRemainder N₀)
      ((1 / 2) * (N₀ + m) ^ (-(1 : ℝ) / 2) -
        ((1 / 2) * N₀ ^ (-(1 : ℝ) / 2) - (1 / 4) * N₀ ^ (-(3 : ℝ) / 2) * m +
          (3 / 16) * N₀ ^ (-(5 : ℝ) / 2) * m ^ 2)) m := by
  rw [funext (fractionalQuarticRemainder_apply N₀)]
  have h0 : HasDerivAt (fun s : ℝ ↦ (N₀ + s) ^ ((1 : ℝ) / 2))
      ((1 / 2) * (N₀ + m) ^ (-(1 : ℝ) / 2)) m := by
    convert hasDerivAt_shift_rpow (p := (1 : ℝ) / 2) hpos using 1
    rw [show (1 : ℝ) / 2 - 1 = -1 / 2 by ring]
  have h3 : HasDerivAt (fun s : ℝ ↦ (1 / 16) * N₀ ^ (-(5 : ℝ) / 2) * s ^ 3)
      ((3 / 16) * N₀ ^ (-(5 : ℝ) / 2) * m ^ 2) m := by
    convert (hasDerivAt_pow 3 m).const_mul ((1 / 16) * N₀ ^ (-(5 : ℝ) / 2)) using 1
    push_cast
    ring
  exact h0.sub (((hasDerivAt_const_add_mul _ _ m).sub
    (hasDerivAt_const_mul_sq _ _ (by norm_num) m)).add h3)

/-- Differentiability of `fractionalQuarticRemainder` in its second argument at any
$m \in \mathbb{R}$ satisfying $N_0 + m > 0$. -/
@[fun_prop]
theorem differentiableAt_fractionalQuarticRemainder {N₀ m : ℝ} (hpos : 0 < N₀ + m) :
    DifferentiableAt ℝ (fractionalQuarticRemainder N₀) m :=
  (hasDerivAt_fractionalQuarticRemainder hpos).differentiableAt

/-- Continuity of `fractionalQuarticRemainder` in its second argument at any $m \in \mathbb{R}$
satisfying $N_0 + m > 0$. -/
@[fun_prop]
theorem continuousAt_fractionalQuarticRemainder {N₀ m : ℝ} (hpos : 0 < N₀ + m) :
    ContinuousAt (fractionalQuarticRemainder N₀) m :=
  (differentiableAt_fractionalQuarticRemainder hpos).continuousAt

/-- Pointwise `deriv` formula for `fractionalQuarticRemainder` at any $m \in \mathbb{R}$
satisfying $N_0 + m > 0$. -/
theorem deriv_fractionalQuarticRemainder {N₀ m : ℝ} (hpos : 0 < N₀ + m) :
    deriv (fractionalQuarticRemainder N₀) m =
      (1 / 2) * (N₀ + m) ^ (-(1 : ℝ) / 2) -
        ((1 / 2) * N₀ ^ (-(1 : ℝ) / 2) - (1 / 4) * N₀ ^ (-(3 : ℝ) / 2) * m +
          (3 / 16) * N₀ ^ (-(5 : ℝ) / 2) * m ^ 2) :=
  (hasDerivAt_fractionalQuarticRemainder hpos).deriv

private lemma abs_le_abs_of_mem_uIcc_zero {m s : ℝ} (hs : s ∈ uIcc 0 m) : |s| ≤ |m| := by
  rw [mem_uIcc] at hs
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
    exact h2
  · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
    linarith

private lemma abs_le_mul_pow_succ_of_hasDerivAt {f f' : ℝ → ℝ} {m B : ℝ} {k : ℕ}
    (hf0 : f 0 = 0) (hB : 0 ≤ B)
    (hderiv : ∀ x ∈ uIcc 0 m, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ uIcc 0 m, |f' x| ≤ B * |m| ^ k)
    {s : ℝ} (hs : s ∈ uIcc 0 m) :
    |f s| ≤ B * |m| ^ (k + 1) := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hderiv x hx).hasDerivWithinAt)
    (fun x hx ↦ by rw [Real.norm_eq_abs]; exact hbound x hx)
    (convex_uIcc 0 m) left_mem_uIcc hs
  rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  calc
    |f s| ≤ (B * |m| ^ k) * |s| := hmv
    _ ≤ (B * |m| ^ k) * |m| := mul_le_mul_of_nonneg_left (abs_le_abs_of_mem_uIcc_zero hs)
      (by positivity)
    _ = B * |m| ^ (k + 1) := by ring

private lemma add_ge_half_of_mem_uIcc {N₀ m s : ℝ} (hm : |m| ≤ N₀ / 2) (hs : s ∈ uIcc 0 m) :
    N₀ / 2 ≤ N₀ + s := by
  have hs_ge : -s ≤ N₀ / 2 :=
    (neg_le_abs s).trans ((abs_le_abs_of_mem_uIcc_zero hs).trans hm)
  linarith

private lemma add_pos_of_mem_uIcc {N₀ m s : ℝ} (hN₀ : 0 < N₀) (hm : |m| ≤ N₀ / 2)
    (hs : s ∈ uIcc 0 m) :
    0 < N₀ + s :=
  lt_of_lt_of_le (by linarith) (add_ge_half_of_mem_uIcc hm hs)

private lemma abs_neg_mul_shift_rpow_le_of_mem_uIcc {N₀ m s c q k B : ℝ} (hN₀ : 0 < N₀)
    (hm : |m| ≤ N₀ / 2) (hs : s ∈ uIcc 0 m) (hc : 0 < c) (hq : q ≤ 0) (hk : -q ≤ k)
    (hB : c * (2 : ℝ) ^ k ≤ B) :
    |-c * (N₀ + s) ^ q| ≤ B * N₀ ^ q := by
  rw [abs_mul, abs_neg, abs_of_pos hc,
    abs_of_pos (Real.rpow_pos_of_pos (add_pos_of_mem_uIcc hN₀ hm hs) _)]
  have h_rpow : (N₀ + s) ^ q ≤ (N₀ / 2) ^ q :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (add_ge_half_of_mem_uIcc hm hs) hq
  have h_div : (N₀ / 2) ^ q ≤ (2 : ℝ) ^ k * N₀ ^ q := by
    rw [div_eq_mul_inv, Real.mul_rpow hN₀.le (by norm_num),
      ← Real.rpow_neg_one 2, ← Real.rpow_mul (by norm_num), neg_one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hk) (Real.rpow_pos_of_pos hN₀ q).le
  nlinarith [Real.rpow_pos_of_pos hN₀ q]

/-- Quantitative cubic Taylor remainder bound on $|m| \le N_0 / 2$ for $N_0 > 0$: the modulus of
`fractionalCubicRemainder` at $(N_0, m)$ is at most $\frac{3}{2} N_0^{-3/2} |m|^3$. -/
theorem abs_fractionalCubicRemainder_le {N₀ m : ℝ} (hN₀ : 0 < N₀) (hm : |m| ≤ N₀ / 2) :
    |fractionalCubicRemainder N₀ m| ≤ (3 / 2) * N₀ ^ (-(3 : ℝ) / 2) * |m| ^ 3 := by
  let f1 : ℝ → ℝ := fun s ↦
    (3 / 2) * (N₀ + s) ^ ((1 : ℝ) / 2) -
      ((3 / 2) * N₀ ^ ((1 : ℝ) / 2) + (3 / 4) * N₀ ^ (-(1 : ℝ) / 2) * s)
  let f2 : ℝ → ℝ := fun s ↦
    (3 / 4) * (N₀ + s) ^ (-(1 : ℝ) / 2) - (3 / 4) * N₀ ^ (-(1 : ℝ) / 2)
  let f3 : ℝ → ℝ := fun s ↦ -(3 / 8) * (N₀ + s) ^ (-(3 : ℝ) / 2)
  -- Step 1: Differentiate the successive remainder derivatives on the segment `uIcc 0 m`.
  have hd2 : ∀ s ∈ uIcc 0 m, HasDerivAt f2 (f3 s) s := fun s hs ↦
    (hasDerivAt_const_mul_shift_rpow_eq (add_pos_of_mem_uIcc hN₀ hm hs)
      (by norm_num) (by norm_num)).sub_const _
  have hd1 : ∀ s ∈ uIcc 0 m, HasDerivAt f1 (f2 s) s := fun s hs ↦
    (hasDerivAt_const_mul_shift_rpow_eq (c := 3 / 2) (p := (1 : ℝ) / 2)
      (d := 3 / 4) (q := -(1 : ℝ) / 2) (add_pos_of_mem_uIcc hN₀ hm hs)
      (by norm_num) (by norm_num)).sub (hasDerivAt_const_add_mul _ _ s)
  -- Step 2: Bound the third derivative uniformly on `uIcc 0 m` and integrate via three MVT steps.
  have hb3 : ∀ s ∈ uIcc 0 m, |f3 s| ≤ ((3 / 2) * N₀ ^ (-(3 : ℝ) / 2)) * |m| ^ 0 := fun s hs ↦ by
    rw [pow_zero, mul_one]
    exact abs_neg_mul_shift_rpow_le_of_mem_uIcc hN₀ hm hs (k := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb2 : ∀ s ∈ uIcc 0 m, |f2 s| ≤ ((3 / 2) * N₀ ^ (-(3 : ℝ) / 2)) * |m| ^ 1 :=
    fun s hs ↦ abs_le_mul_pow_succ_of_hasDerivAt (by simp [f2]) (by positivity) hd2 hb3 hs
  have hb1 : ∀ s ∈ uIcc 0 m, |f1 s| ≤ ((3 / 2) * N₀ ^ (-(3 : ℝ) / 2)) * |m| ^ 2 :=
    fun s hs ↦ abs_le_mul_pow_succ_of_hasDerivAt (by simp [f1]) (by positivity) hd1 hb2 hs
  exact abs_le_mul_pow_succ_of_hasDerivAt (fractionalCubicRemainder_zero N₀) (by positivity)
    (fun s hs ↦ hasDerivAt_fractionalCubicRemainder (add_pos_of_mem_uIcc hN₀ hm hs))
    hb1 right_mem_uIcc

/-- Quantitative quartic Taylor remainder bound on $|m| \le N_0 / 2$ for $N_0 > 0$: the modulus of
`fractionalQuarticRemainder` at $(N_0, m)$ is at most $15 N_0^{-7/2} |m|^4$. -/
theorem abs_fractionalQuarticRemainder_le {N₀ m : ℝ} (hN₀ : 0 < N₀) (hm : |m| ≤ N₀ / 2) :
    |fractionalQuarticRemainder N₀ m| ≤ 15 * N₀ ^ (-(7 : ℝ) / 2) * |m| ^ 4 := by
  let g1 : ℝ → ℝ := fun s ↦
    (1 / 2) * (N₀ + s) ^ (-(1 : ℝ) / 2) -
      ((1 / 2) * N₀ ^ (-(1 : ℝ) / 2) - (1 / 4) * N₀ ^ (-(3 : ℝ) / 2) * s +
        (3 / 16) * N₀ ^ (-(5 : ℝ) / 2) * s ^ 2)
  let g2 : ℝ → ℝ := fun s ↦
    -(1 / 4) * (N₀ + s) ^ (-(3 : ℝ) / 2) -
      (-(1 / 4) * N₀ ^ (-(3 : ℝ) / 2) + (3 / 8) * N₀ ^ (-(5 : ℝ) / 2) * s)
  let g3 : ℝ → ℝ := fun s ↦
    (3 / 8) * (N₀ + s) ^ (-(5 : ℝ) / 2) - (3 / 8) * N₀ ^ (-(5 : ℝ) / 2)
  let g4 : ℝ → ℝ := fun s ↦ -(15 / 16) * (N₀ + s) ^ (-(7 : ℝ) / 2)
  -- Step 1: Differentiate the successive remainder derivatives on the segment `uIcc 0 m`.
  have hd3 : ∀ s ∈ uIcc 0 m, HasDerivAt g3 (g4 s) s := fun s hs ↦
    (hasDerivAt_const_mul_shift_rpow_eq (add_pos_of_mem_uIcc hN₀ hm hs)
      (by norm_num) (by norm_num)).sub_const _
  have hd2 : ∀ s ∈ uIcc 0 m, HasDerivAt g2 (g3 s) s := fun s hs ↦
    (hasDerivAt_const_mul_shift_rpow_eq (c := -(1 / 4)) (p := -(3 : ℝ) / 2)
      (d := 3 / 8) (q := -(5 : ℝ) / 2) (add_pos_of_mem_uIcc hN₀ hm hs)
      (by norm_num) (by norm_num)).sub (hasDerivAt_const_add_mul _ _ s)
  have hd1 : ∀ s ∈ uIcc 0 m, HasDerivAt g1 (g2 s) s := fun s hs ↦ by
    have h0 := hasDerivAt_const_mul_shift_rpow_eq (c := 1 / 2) (p := -(1 : ℝ) / 2)
      (d := -(1 / 4)) (q := -(3 : ℝ) / 2) (add_pos_of_mem_uIcc hN₀ hm hs)
      (by norm_num) (by norm_num)
    have h1 : HasDerivAt
        (fun u : ℝ ↦ (1 / 2) * N₀ ^ (-(1 : ℝ) / 2) - (1 / 4) * N₀ ^ (-(3 : ℝ) / 2) * u)
        (-(1 / 4) * N₀ ^ (-(3 : ℝ) / 2)) s := by
      simpa using ((hasDerivAt_id s).const_mul ((1 / 4) * N₀ ^ (-(3 : ℝ) / 2))).const_sub
        ((1 / 2) * N₀ ^ (-(1 : ℝ) / 2))
    exact h0.sub (h1.add (hasDerivAt_const_mul_sq _ _ (by norm_num) s))
  -- Step 2: Bound the fourth derivative uniformly on `uIcc 0 m` and integrate via four MVT steps.
  have hb4 : ∀ s ∈ uIcc 0 m, |g4 s| ≤ (15 * N₀ ^ (-(7 : ℝ) / 2)) * |m| ^ 0 := fun s hs ↦ by
    rw [pow_zero, mul_one]
    exact abs_neg_mul_shift_rpow_le_of_mem_uIcc hN₀ hm hs (k := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb3 : ∀ s ∈ uIcc 0 m, |g3 s| ≤ (15 * N₀ ^ (-(7 : ℝ) / 2)) * |m| ^ 1 :=
    fun s hs ↦ abs_le_mul_pow_succ_of_hasDerivAt (by simp [g3]) (by positivity) hd3 hb4 hs
  have hb2 : ∀ s ∈ uIcc 0 m, |g2 s| ≤ (15 * N₀ ^ (-(7 : ℝ) / 2)) * |m| ^ 2 :=
    fun s hs ↦ abs_le_mul_pow_succ_of_hasDerivAt (by simp [g2]) (by positivity) hd2 hb3 hs
  have hb1 : ∀ s ∈ uIcc 0 m, |g1 s| ≤ (15 * N₀ ^ (-(7 : ℝ) / 2)) * |m| ^ 3 :=
    fun s hs ↦ abs_le_mul_pow_succ_of_hasDerivAt (by simp [g1]) (by positivity) hd1 hb2 hs
  exact abs_le_mul_pow_succ_of_hasDerivAt (fractionalQuarticRemainder_zero N₀) (by positivity)
    (fun s hs ↦ hasDerivAt_fractionalQuarticRemainder (add_pos_of_mem_uIcc hN₀ hm hs))
    hb1 right_mem_uIcc

end FractionalTaylorRemainder

section MomentCancellation

/-- Alternating six-variable sign $\sigma_i = 1$ for $i \in \{0, 1, 2\}$ and $\sigma_i = -1$
for $i \in \{3, 4, 5\}$, corresponding to $(m_0 + m_1 + m_2) - (m_3 + m_4 + m_5)$. -/
def sixVarSign (i : Fin 6) : ℝ :=
  if i.val < 3 then 1 else -1

/-- Coordinate evaluation of `sixVarSign` at $i \in \mathrm{Fin}\,6$. -/
lemma sixVarSign_apply (i : Fin 6) :
    sixVarSign i = if i.val < 3 then 1 else -1 := by
  rfl

/-- For indices $i \in \{0, 1, 2\}$, `sixVarSign i = 1`. -/
@[simp]
lemma sixVarSign_of_lt {i : Fin 6} (hi : i.val < 3) : sixVarSign i = 1 := by
  simp only [sixVarSign_apply, hi, ↓reduceIte]

/-- For indices $i \in \{3, 4, 5\}$, `sixVarSign i = -1`. -/
@[simp]
lemma sixVarSign_of_three_le {i : Fin 6} (hi : 3 ≤ i.val) : sixVarSign i = -1 := by
  simp only [sixVarSign_apply, Nat.not_lt_of_ge hi, ↓reduceIte]

/-- Each component of the six-variable sign vector `sixVarSign` has unit modulus
$|\sigma_i| = 1$. -/
@[simp, grind =]
lemma abs_sixVarSign (i : Fin 6) : |sixVarSign i| = 1 := by
  rw [sixVarSign_apply]
  split_ifs <;> norm_num

/-- Each component of `sixVarSign` squares to $1$. -/
@[simp, grind =]
lemma sixVarSign_sq (i : Fin 6) : sixVarSign i ^ 2 = 1 := by
  rw [sixVarSign_apply]
  split_ifs <;> norm_num

/-- Self-product identity $\sigma_i \cdot \sigma_i = 1$ for `sixVarSign`. -/
@[simp]
lemma sixVarSign_mul_self (i : Fin 6) : sixVarSign i * sixVarSign i = 1 := by
  rw [← sq, sixVarSign_sq]

/-- Every component of `sixVarSign` is nonzero. -/
@[simp]
lemma sixVarSign_ne_zero (i : Fin 6) : sixVarSign i ≠ 0 := by
  rw [← abs_pos, abs_sixVarSign]
  exact one_pos

/-- The six-variable sign vector `sixVarSign` has zero sum $\sum_{i=0}^5 \sigma_i = 0$. -/
@[simp, grind =]
lemma sum_sixVarSign : ∑ i : Fin 6, sixVarSign i = 0 := by
  norm_num [Fin.sum_univ_six, sixVarSign_apply]

/-- Six-variable moment cancellation for $(N_0 + m_i)^{3/2}$: when the first and second signed
power sums $\sum_{i=0}^5 \sigma_i m_i = 0$ and $\sum_{i=0}^5 \sigma_i m_i^2 = 0$ vanish, the
constant, linear, and quadratic Taylor terms of $(N_0 + m_i)^{3/2}$ cancel identically, leaving
only the cubic remainder sum. -/
theorem sum_sixVarSign_rpow_three_halves_eq (N₀ : ℝ) (m : Fin 6 → ℝ)
    (hm1 : ∑ i : Fin 6, sixVarSign i * m i = 0)
    (hm2 : ∑ i : Fin 6, sixVarSign i * m i ^ 2 = 0) :
    ∑ i : Fin 6, sixVarSign i * (N₀ + m i) ^ ((3 : ℝ) / 2) =
      ∑ i : Fin 6, sixVarSign i * fractionalCubicRemainder N₀ (m i) := by
  have hterm : ∀ i : Fin 6, sixVarSign i * (N₀ + m i) ^ ((3 : ℝ) / 2) =
      N₀ ^ ((3 : ℝ) / 2) * sixVarSign i +
        ((3 / 2) * N₀ ^ ((1 : ℝ) / 2)) * (sixVarSign i * m i) +
        ((3 / 8) * N₀ ^ (-(1 : ℝ) / 2)) * (sixVarSign i * m i ^ 2) +
        sixVarSign i * fractionalCubicRemainder N₀ (m i) := by
    intro i
    rw [rpow_three_halves_eq_fractionalCubicRemainder N₀ (m i)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sixVarSign, hm1, hm2]
  ring

/-- Equivalence between the six-variable fractional moment bound for $(N_0 + m_i)^{3/2}$ and the
remainder bound when $\sum_{i=0}^5 \sigma_i m_i = 0$ and $\sum_{i=0}^5 \sigma_i m_i^2 = 0$. -/
theorem abs_sum_sixVarSign_rpow_three_halves_le_iff (N₀ B : ℝ) (m : Fin 6 → ℝ)
    (hm1 : ∑ i : Fin 6, sixVarSign i * m i = 0)
    (hm2 : ∑ i : Fin 6, sixVarSign i * m i ^ 2 = 0) :
    |∑ i : Fin 6, sixVarSign i * (N₀ + m i) ^ ((3 : ℝ) / 2)| ≤ B ↔
      |∑ i : Fin 6, sixVarSign i * fractionalCubicRemainder N₀ (m i)| ≤ B := by
  rw [sum_sixVarSign_rpow_three_halves_eq N₀ m hm1 hm2]

/-- Six-variable moment cancellation for $(N_0 + n_i)^{1/2}$: when the first and second signed
power sums $\sum_{i=0}^5 \sigma_i n_i = 0$ and $\sum_{i=0}^5 \sigma_i n_i^2 = 0$ vanish, the
constant, linear, and quadratic Taylor terms of $(N_0 + n_i)^{1/2}$ cancel identically, leaving
the leading cubic moment $\frac{1}{16} N_0^{-5/2} \sum_{i=0}^5 \sigma_i n_i^3$ plus the quartic
remainder sum. -/
theorem sum_sixVarSign_rpow_one_half_eq (N₀ : ℝ) (n : Fin 6 → ℝ)
    (hn1 : ∑ i : Fin 6, sixVarSign i * n i = 0)
    (hn2 : ∑ i : Fin 6, sixVarSign i * n i ^ 2 = 0) :
    ∑ i : Fin 6, sixVarSign i * (N₀ + n i) ^ ((1 : ℝ) / 2) =
      (1 / 16) * N₀ ^ (-(5 : ℝ) / 2) * (∑ i : Fin 6, sixVarSign i * n i ^ 3) +
        ∑ i : Fin 6, sixVarSign i * fractionalQuarticRemainder N₀ (n i) := by
  have hterm : ∀ i : Fin 6, sixVarSign i * (N₀ + n i) ^ ((1 : ℝ) / 2) =
      N₀ ^ ((1 : ℝ) / 2) * sixVarSign i +
        ((1 / 2) * N₀ ^ (-(1 : ℝ) / 2)) * (sixVarSign i * n i) +
        (-(1 / 8) * N₀ ^ (-(3 : ℝ) / 2)) * (sixVarSign i * n i ^ 2) +
        ((1 / 16) * N₀ ^ (-(5 : ℝ) / 2)) * (sixVarSign i * n i ^ 3) +
        sixVarSign i * fractionalQuarticRemainder N₀ (n i) := by
    intro i
    rw [rpow_one_half_eq_fractionalQuarticRemainder N₀ (n i)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sixVarSign, hn1, hn2]
  ring

/-- Quantitative cubic moment bound extracted from the $(N_0 + n_i)^{1/2}$ fractional moment
inequality when $N_0 > 0$, $\sum_{i=0}^5 \sigma_i n_i = 0$, and
$\sum_{i=0}^5 \sigma_i n_i^2 = 0$. -/
theorem abs_sum_sixVarSign_cube_le_of_rpow_one_half {N₀ E₁ E₂ : ℝ} (hN₀ : 0 < N₀) (n : Fin 6 → ℝ)
    (hn1 : ∑ i : Fin 6, sixVarSign i * n i = 0)
    (hn2 : ∑ i : Fin 6, sixVarSign i * n i ^ 2 = 0)
    (hsum : |∑ i : Fin 6, sixVarSign i * (N₀ + n i) ^ ((1 : ℝ) / 2)| ≤ E₁)
    (hrem : ∀ i : Fin 6, |fractionalQuarticRemainder N₀ (n i)| ≤ E₂) :
    |∑ i : Fin 6, sixVarSign i * n i ^ 3| ≤ 16 * N₀ ^ ((5 : ℝ) / 2) * (E₁ + 6 * E₂) := by
  -- Step 1: Bound the total quartic remainder sum via the triangle inequality and `|σ_i| = 1`.
  have hrem_sum : |∑ i : Fin 6, sixVarSign i * fractionalQuarticRemainder N₀ (n i)| ≤ 6 * E₂ := by
    calc
      |∑ i : Fin 6, sixVarSign i * fractionalQuarticRemainder N₀ (n i)| ≤
          ∑ i : Fin 6, |sixVarSign i * fractionalQuarticRemainder N₀ (n i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 6, E₂ := by
          gcongr with i
          rw [abs_mul, abs_sixVarSign, one_mul]
          exact hrem i
      _ = 6 * E₂ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
  -- Step 2: Isolate the leading cubic term and rescale by `16 * N₀ ^ (5 / 2)`.
  have hlead : |(1 / 16) * N₀ ^ (-(5 : ℝ) / 2) * (∑ i : Fin 6, sixVarSign i * n i ^ 3)| ≤
      E₁ + 6 * E₂ := by
    have heq : (1 / 16) * N₀ ^ (-(5 : ℝ) / 2) * (∑ i : Fin 6, sixVarSign i * n i ^ 3) =
        (∑ i : Fin 6, sixVarSign i * (N₀ + n i) ^ ((1 : ℝ) / 2)) -
          ∑ i : Fin 6, sixVarSign i * fractionalQuarticRemainder N₀ (n i) := by
      rw [sum_sixVarSign_rpow_one_half_eq N₀ n hn1 hn2]
      ring
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add hsum hrem_sum)
  have hpos : 0 < N₀ ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hN₀ _
  have hpos_neg : 0 < N₀ ^ (-(5 : ℝ) / 2) := Real.rpow_pos_of_pos hN₀ _
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16),
    abs_of_pos hpos_neg] at hlead
  have hmul_rpow : N₀ ^ ((5 : ℝ) / 2) * N₀ ^ (-(5 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hN₀]
    norm_num
  have hscale := mul_le_mul_of_nonneg_left hlead (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hpos.le)
  calc
    |∑ i : Fin 6, sixVarSign i * n i ^ 3| =
        16 * (N₀ ^ ((5 : ℝ) / 2) * N₀ ^ (-(5 : ℝ) / 2)) * (1 / 16) *
          |∑ i : Fin 6, sixVarSign i * n i ^ 3| := by rw [hmul_rpow]; ring
    _ = 16 * N₀ ^ ((5 : ℝ) / 2) *
          (1 / 16 * N₀ ^ (-(5 : ℝ) / 2) * |∑ i : Fin 6, sixVarSign i * n i ^ 3|) := by ring
    _ ≤ 16 * N₀ ^ ((5 : ℝ) / 2) * (E₁ + 6 * E₂) := hscale

/-- The Prouhet--Tarry--Escott vector $(1, 5, 6, 2, 3, 7) \in \mathbb{R}^6$, whose first two
signed power sums with `sixVarSign` vanish while its cubic signed power sum equals $-36$. -/
def tarryEscottVec : Fin 6 → ℝ :=
  ![1, 5, 6, 2, 3, 7]

/-- Coordinate evaluation of `tarryEscottVec` at $i \in \mathrm{Fin}\,6$. -/
lemma tarryEscottVec_apply (i : Fin 6) :
    tarryEscottVec i = ![1, 5, 6, 2, 3, 7] i := by
  rfl

/-- Every coordinate of `tarryEscottVec` is strictly positive. -/
lemma tarryEscottVec_pos (i : Fin 6) : 0 < tarryEscottVec i := by
  fin_cases i <;> norm_num [tarryEscottVec_apply]

/-- Every coordinate of `tarryEscottVec` is nonnegative. -/
lemma tarryEscottVec_nonneg (i : Fin 6) : 0 ≤ tarryEscottVec i :=
  (tarryEscottVec_pos i).le

/-- Every coordinate of `tarryEscottVec` is at most $7$. -/
lemma tarryEscottVec_le_seven (i : Fin 6) : tarryEscottVec i ≤ 7 := by
  fin_cases i <;> norm_num [tarryEscottVec_apply]

/-- The first signed power sum of `tarryEscottVec` vanishes:
$\sum_{i=0}^5 \sigma_i w_i = 0$. -/
theorem sum_sixVarSign_mul_tarryEscottVec :
    ∑ i : Fin 6, sixVarSign i * tarryEscottVec i = 0 := by
  norm_num [Fin.sum_univ_six, sixVarSign_apply, tarryEscottVec_apply]

/-- The second signed power sum of `tarryEscottVec` vanishes:
$\sum_{i=0}^5 \sigma_i w_i^2 = 0$. -/
theorem sum_sixVarSign_mul_tarryEscottVec_sq :
    ∑ i : Fin 6, sixVarSign i * tarryEscottVec i ^ 2 = 0 := by
  norm_num [Fin.sum_univ_six, sixVarSign_apply, tarryEscottVec_apply]

/-- The cubic signed power sum of `tarryEscottVec` equals $-36$:
$\sum_{i=0}^5 \sigma_i w_i^3 = -36$. -/
theorem sum_sixVarSign_mul_tarryEscottVec_cube :
    ∑ i : Fin 6, sixVarSign i * tarryEscottVec i ^ 3 = -36 := by
  norm_num [Fin.sum_univ_six, sixVarSign_apply, tarryEscottVec_apply]

/-- For every $N_0 > 0$ and $i \in \mathrm{Fin}\,6$, the scaled Prouhet--Tarry--Escott coordinate
$(N_0 / 14) w_i$ satisfies $|(N_0 / 14) w_i| \le N_0 / 2$. -/
theorem abs_mul_tarryEscottVec_le_half {N₀ : ℝ} (hN₀ : 0 < N₀) (i : Fin 6) :
    |(N₀ / 14) * tarryEscottVec i| ≤ N₀ / 2 := by
  rw [abs_of_nonneg (mul_nonneg (by positivity) (tarryEscottVec_nonneg i))]
  nlinarith [tarryEscottVec_le_seven i]

private lemma sum_sixVarSign_mul_const_mul_pow (c : ℝ) (w : Fin 6 → ℝ) (k : ℕ) :
    ∑ i : Fin 6, sixVarSign i * (c * w i) ^ k =
      c ^ k * ∑ i : Fin 6, sixVarSign i * w i ^ k := by
  have h : ∀ i : Fin 6, sixVarSign i * (c * w i) ^ k = c ^ k * (sixVarSign i * w i ^ k) :=
    fun i ↦ by rw [mul_pow]; ring
  simp_rw [h, ← Finset.mul_sum]

/-- For every $N_0 \in \mathbb{R}$, the scaled Prouhet--Tarry--Escott vector
$i \mapsto (N_0 / 14) w_i$ has vanishing first signed power sum. -/
theorem sum_sixVarSign_mul_scaled_tarryEscottVec (N₀ : ℝ) :
    ∑ i : Fin 6, sixVarSign i * ((N₀ / 14) * tarryEscottVec i) = 0 := by
  have h := sum_sixVarSign_mul_const_mul_pow (N₀ / 14) tarryEscottVec 1
  simp only [pow_one, sum_sixVarSign_mul_tarryEscottVec, mul_zero] at h
  exact h

/-- For every $N_0 \in \mathbb{R}$, the scaled Prouhet--Tarry--Escott vector
$i \mapsto (N_0 / 14) w_i$ has vanishing second signed power sum. -/
theorem sum_sixVarSign_mul_scaled_tarryEscottVec_sq (N₀ : ℝ) :
    ∑ i : Fin 6, sixVarSign i * ((N₀ / 14) * tarryEscottVec i) ^ 2 = 0 := by
  rw [sum_sixVarSign_mul_const_mul_pow (N₀ / 14) tarryEscottVec 2,
    sum_sixVarSign_mul_tarryEscottVec_sq, mul_zero]

/-- For every $N_0 > 0$, the scaled Prouhet--Tarry--Escott vector $i \mapsto (N_0 / 14) w_i$ has
non-vanishing cubic signed power sum. -/
theorem sum_sixVarSign_mul_scaled_tarryEscottVec_cube_ne_zero {N₀ : ℝ} (hN₀ : 0 < N₀) :
    ∑ i : Fin 6, sixVarSign i * ((N₀ / 14) * tarryEscottVec i) ^ 3 ≠ 0 := by
  rw [sum_sixVarSign_mul_const_mul_pow (N₀ / 14) tarryEscottVec 3,
    sum_sixVarSign_mul_tarryEscottVec_cube]
  have hpos : 0 < (N₀ / 14) ^ 3 := by positivity
  linarith

-- Sanity check: at N₀ = 14, the scaled Prouhet--Tarry--Escott vector satisfies the `|n_i| ≤ N₀ / 2`
-- domain condition, linear and quadratic moment cancellation, and the uniform quartic bound.
example :
    let N₀ : ℝ := 14
    let n : Fin 6 → ℝ := fun i ↦ (N₀ / 14) * tarryEscottVec i
    (∀ i : Fin 6, |n i| ≤ N₀ / 2) ∧
      (∑ i : Fin 6, sixVarSign i * n i = 0) ∧
      (∑ i : Fin 6, sixVarSign i * n i ^ 2 = 0) ∧
      (∀ i : Fin 6, |fractionalQuarticRemainder N₀ (n i)| ≤
        15 * N₀ ^ (-(7 : ℝ) / 2) * (N₀ / 2) ^ 4) ∧
      |∑ i : Fin 6, sixVarSign i * n i ^ 3| = 36 := by
  intro N₀ n
  have hbd : ∀ i : Fin 6, |n i| ≤ N₀ / 2 := fun i ↦ abs_mul_tarryEscottVec_le_half (by norm_num) i
  have hrem : ∀ i : Fin 6, |fractionalQuarticRemainder N₀ (n i)| ≤
      15 * N₀ ^ (-(7 : ℝ) / 2) * (N₀ / 2) ^ 4 := fun i ↦
    (abs_fractionalQuarticRemainder_le (by norm_num) (hbd i)).trans (by
      gcongr
      exact hbd i)
  refine ⟨hbd, sum_sixVarSign_mul_scaled_tarryEscottVec N₀,
    sum_sixVarSign_mul_scaled_tarryEscottVec_sq N₀, hrem, ?_⟩
  have hnw : n = tarryEscottVec := funext fun i ↦ by
    dsimp only [n, N₀]
    norm_num
  rw [hnw, sum_sixVarSign_mul_tarryEscottVec_cube]
  norm_num

end MomentCancellation

end PaperLib.NumberTheory.ExponentialSum

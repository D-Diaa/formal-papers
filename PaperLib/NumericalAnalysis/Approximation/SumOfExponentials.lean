module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Sum-of-Exponentials Approximation of Negative Fractional Powers

This module develops positive sum-of-exponentials (SOE) approximations
$$S(x) = \sum_{s = 1}^{N} \theta_s e^{-\lambda_s x} \qquad (\lambda_s > 0,\ \theta_s > 0)$$
to negative power kernels $x^{-\beta}$ ($0 < \beta < 1$) and $x^{1 - \alpha}$ ($1 < \alpha < 2$)
on compact positive intervals $[\Delta x, X]$, together with quantitative complexity upper bounds
and matching Pigeonhole and half-open interval lower bounds.

1. **Evaluator (`Approximation.evalSOE`)**: basic evaluation (`evalSOE_def`, `evalSOE_apply`),
   zero-term evaluation (`evalSOE_zero`), positivity (`evalSOE_pos`, `evalSOE_nonneg`), and
   monotonicity (`evalSOE_antitone`, `evalSOE_strictAnti`).
2. **Jiang–Zhang–Zhang–Zhang approximation (`Approximation.exists_sumOfExponentials_rpow_neg`)**:
   splits Euler's Gamma integral $x^{-\beta} = \Gamma(\beta)^{-1} \int_0^\infty t^{\beta - 1}
   e^{-x t}\,\mathrm{d}t$ into $[0, 1/X]$ (Gauss–Jacobi quadrature + Taylor remainder), dyadic
   quarters on $[2^j/X, 2^{j+1}/X]$ ($0 \le j < J_1 + J_2$, $(M+1)$-point Gauss–Legendre
   quadrature + Leibniz rule), and tail $[2^J/X, \infty)$, proving uniform error $\le \varepsilon$
   with term count $O\bigl(\log(1/\varepsilon)(\log\log(1/\varepsilon) + \log(X/\Delta x)) +
   \log(1/\Delta x)(\log\log(1/\varepsilon) + \log(1/\Delta x))\bigr)$, plus specializations
   `Approximation.exists_sumOfExponentials_rpow_one_sub` and
   `Approximation.exists_sumOfExponentials_rpow_one_sub_of_le` for $x^{1 - \alpha}$
   ($1 < \alpha < 2$).
3. **Sharpness and lower bounds**: `Approximation.not_exists_sumOfExponentials_Ioc` rules out
   uniform positive SOE approximation on $(0, X]$, and
   `Approximation.log_inv_le_card_mul_log_of_sumOfExponentials` /
   `Approximation.exists_lt_card_of_sumOfExponentials` prove $\log(1/\Delta x) \le 30 N \log(N+1)$
   and $N \to \infty$ as $\Delta x \to 0^+$.
-/

@[expose] public section

open Finset MeasureTheory Real Set
open scoped Nat Polynomial Topology

namespace Approximation

/-! ### 1. Sum-of-Exponentials Evaluator and Basic Properties -/

section EvalSOE

/-- Evaluation of an `N`-term sum of exponentials `∑ s, theta s * Real.exp (-lam s * x)` at
`x : ℝ`. -/
noncomputable def evalSOE {N : ℕ} (lam theta : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ s : Fin N, theta s * Real.exp (-lam s * x)

/-- Definitional unfolding of `Approximation.evalSOE`. -/
theorem evalSOE_def {N : ℕ} (lam theta : Fin N → ℝ) (x : ℝ) :
    evalSOE lam theta x = ∑ s : Fin N, theta s * Real.exp (-lam s * x) :=
  rfl

/-- Pointwise evaluation formula for `Approximation.evalSOE`. -/
@[simp, grind =]
theorem evalSOE_apply {N : ℕ} (lam theta : Fin N → ℝ) (x : ℝ) :
    evalSOE lam theta x = ∑ s : Fin N, theta s * Real.exp (-lam s * x) :=
  rfl

/-- A zero-term sum of exponentials evaluates to `0`. -/
theorem evalSOE_zero (lam theta : Fin 0 → ℝ) (x : ℝ) :
    evalSOE lam theta x = 0 := by
  simp [evalSOE_apply]

/-- Strict positivity of a nonempty sum of exponentials with strictly positive weights. -/
theorem evalSOE_pos {N : ℕ} (hN : 0 < N) {lam theta : Fin N → ℝ}
    (htheta : ∀ s, 0 < theta s) (x : ℝ) :
    0 < evalSOE lam theta x := by
  rw [evalSOE_apply]
  exact Finset.sum_pos (fun s _ ↦ mul_pos (htheta s) (Real.exp_pos _))
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩

/-- Nonnegativity of a sum of exponentials with nonnegative weights. -/
theorem evalSOE_nonneg {N : ℕ} {lam theta : Fin N → ℝ}
    (htheta : ∀ s, 0 ≤ theta s) (x : ℝ) :
    0 ≤ evalSOE lam theta x := by
  rw [evalSOE_apply]
  exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (htheta s) (Real.exp_pos _).le

/-- Antitonicity on `ℝ` of a sum of exponentials with nonnegative exponents and weights. -/
theorem evalSOE_antitone {N : ℕ} {lam theta : Fin N → ℝ}
    (hlam : ∀ s, 0 ≤ lam s) (htheta : ∀ s, 0 ≤ theta s) :
    Antitone (evalSOE lam theta) := by
  intro x y hxy
  simp only [evalSOE_apply, neg_mul]
  exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxy (hlam s)))) (htheta s)

/-- Strict antitonicity on `ℝ` of a nonempty sum of exponentials with strictly positive exponents
and weights. -/
theorem evalSOE_strictAnti {N : ℕ} (hN : 0 < N) {lam theta : Fin N → ℝ}
    (hlam : ∀ s, 0 < lam s) (htheta : ∀ s, 0 < theta s) :
    StrictAnti (evalSOE lam theta) := by
  intro x y hxy
  simp only [evalSOE_apply, neg_mul]
  refine Finset.sum_lt_sum (fun s _ ↦ ?_) ⟨⟨0, hN⟩, Finset.mem_univ _, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxy.le (hlam s).le)))
      (htheta s).le
  · exact mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left hxy (hlam ⟨0, hN⟩))))
      (htheta ⟨0, hN⟩)

end EvalSOE

/-! ### 2. Analytic and Quadrature Helpers for the Jiang–Zhang–Zhang–Zhang Construction -/

section JZZZHelpers

private lemma two_pow_le_two_mul_factorial (n : ℕ) : (2 : ℝ) ^ n ≤ ((2 * n)! : ℝ) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h12 : (2 : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast; nlinarith
    have hfac : ((2 * (k + 1))! : ℝ) =
        ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * ((2 * k)! : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    rw [pow_succ, hfac, mul_comm ((2 : ℝ) ^ k) 2]
    exact mul_le_mul h12 ih (by positivity) (by positivity)

private noncomputable def natLog2Ceil (y : ℝ) : ℕ :=
  Nat.clog 2 (Nat.ceil y)

private lemma le_two_pow_natLog2Ceil {y : ℝ} :
    y ≤ (2 : ℝ) ^ natLog2Ceil y :=
  (Nat.le_ceil y).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two (Nat.ceil y))

private lemma two_pow_clog_sub_one_lt {n : ℕ} (hn : 1 < n) : 2 ^ (Nat.clog 2 n - 1) < n :=
  lt_of_not_ge (mt (Nat.clog_le_iff_le_pow one_lt_two).mpr
    (Nat.sub_lt (Nat.clog_pos one_lt_two hn) Nat.zero_lt_one).not_ge)

private lemma two_pow_natLog2Ceil_sub_one_lt {y : ℝ} (hy : 1 ≤ y) (hc : 1 < Nat.ceil y) :
    (2 : ℝ) ^ (natLog2Ceil y - 1) < 2 * y := by
  have h1 : ((2 ^ (natLog2Ceil y - 1) : ℕ) : ℝ) < (Nat.ceil y : ℝ) :=
    Nat.cast_lt.mpr (two_pow_clog_sub_one_lt hc)
  have h2 : (Nat.ceil y : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
  push_cast at h1; linarith

private lemma natLog2Ceil_le_log_div_add {y : ℝ} (hy : 1 ≤ y) :
    (natLog2Ceil y : ℝ) ≤ Real.log y / Real.log 2 + 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_cases hc : Nat.ceil y ≤ 1
  · rw [show natLog2Ceil y = 0 from Nat.clog_of_right_le_one hc 2, Nat.cast_zero]
    exact add_nonneg (div_nonneg (Real.log_nonneg hy) hlog2.le) zero_le_two
  · push Not at hc
    have hpos : 0 < natLog2Ceil y := Nat.clog_pos one_lt_two hc
    have hlog := Real.log_lt_log (by positivity) (two_pow_natLog2Ceil_sub_one_lt hy hc)
    rw [Real.log_pow, Real.log_mul two_ne_zero (by linarith), Nat.cast_sub hpos,
      Nat.cast_one] at hlog
    have hdiv : ((natLog2Ceil y : ℝ) - 1) ≤ (Real.log 2 + Real.log y) / Real.log 2 :=
      (le_div_iff₀ hlog2).mpr (by linarith)
    have hsimp : (Real.log 2 + Real.log y) / Real.log 2 = Real.log y / Real.log 2 + 1 := by
      field_simp [hlog2.ne']; ring
    linarith

private lemma two_pow_natLog2Ceil_le {y : ℝ} (hy : 1 ≤ y) :
    (2 : ℝ) ^ natLog2Ceil y ≤ 4 * y := by
  by_cases hc : Nat.ceil y ≤ 1
  · rw [show natLog2Ceil y = 0 from Nat.clog_of_right_le_one hc 2, pow_zero]; linarith
  · push Not at hc
    have hpos : 0 < natLog2Ceil y := Nat.clog_pos one_lt_two hc
    have hltR := two_pow_natLog2Ceil_sub_one_lt hy hc
    have hpow : (2 : ℝ) ^ natLog2Ceil y = 2 * (2 : ℝ) ^ (natLog2Ceil y - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    linarith

private lemma natLog2Ceil_natCast_pow_three_le (N : ℕ) (hN : 1 ≤ N) :
    (natLog2Ceil (((N : ℝ) + 1) ^ 3) : ℝ) ≤
      3 * Real.log ((N : ℝ) + 1) / Real.log 2 + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hceil : Nat.ceil (((N : ℝ) + 1) ^ 3) = (N + 1) ^ 3 := by
    rw [show ((N : ℝ) + 1) ^ 3 = (((N + 1) ^ 3 : ℕ) : ℝ) by push_cast; rfl, Nat.ceil_natCast]
  have h2 : 2 ≤ (N + 1) ^ 3 := by
    have : 2 ^ 3 ≤ (N + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3; omega
  have hpos : 0 < natLog2Ceil (((N : ℝ) + 1) ^ 3) := by
    rw [natLog2Ceil, hceil]; exact Nat.clog_pos one_lt_two h2
  have hnat : 2 ^ (natLog2Ceil (((N : ℝ) + 1) ^ 3) - 1) < (N + 1) ^ 3 := by
    rw [natLog2Ceil, hceil]; exact two_pow_clog_sub_one_lt h2
  have hltR : (2 : ℝ) ^ (natLog2Ceil (((N : ℝ) + 1) ^ 3) - 1) < ((N : ℝ) + 1) ^ 3 := by
    exact_mod_cast hnat
  have hlog := Real.log_lt_log (by positivity) hltR
  rw [Real.log_pow, Real.log_pow, Nat.cast_sub hpos, Nat.cast_one] at hlog; push_cast at hlog
  have hdiv : ((natLog2Ceil (((N : ℝ) + 1) ^ 3) : ℝ) - 1) ≤
      3 * Real.log ((N : ℝ) + 1) / Real.log 2 := (le_div_iff₀ hlog2).mpr (by linarith)
  linarith

private lemma integral_rpow_sub_one_mul_exp_Ioi {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (β - 1) * Real.exp (-x * t) = Real.Gamma β * x ^ (-β) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hβ hx
  rw [one_div, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, mul_comm] at h
  simpa [neg_mul] using h

private lemma integral_rpow_sub_one_mul_exp_split {β x X : ℝ} (hβ : 0 < β) (hx : 0 < x)
    (hX : 0 < X) {J : ℕ} :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (β - 1) * Real.exp (-x * t) =
      (∫ t in (0 : ℝ)..(1 / X), t ^ (β - 1) * Real.exp (-x * t)) +
        (∑ j ∈ Finset.range J,
          ∑ q : Fin 4,
            ∫ t in ((2 : ℝ) ^ j / X + (q : ℝ) * ((2 : ℝ) ^ j / X / 4))..
                (((2 : ℝ) ^ j / X + (q : ℝ) * ((2 : ℝ) ^ j / X / 4)) +
                  (2 : ℝ) ^ j / X / 4),
              t ^ (β - 1) * Real.exp (-x * t)) +
        ∫ t in Set.Ioi ((2 : ℝ) ^ J / X), t ^ (β - 1) * Real.exp (-x * t) := by
  let f : ℝ → ℝ := fun t ↦ t ^ (β - 1) * Real.exp (-x * t)
  have hint : IntegrableOn f (Set.Ioi 0) := by
    simpa [f, neg_mul] using TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hβ hx
  have hintIcc : ∀ u v : ℝ, 0 ≤ u → u ≤ v → IntervalIntegrable f volume u v :=
    fun u v hu huv ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
      (hint.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hu)))
  have ha0 : (0 : ℝ) ≤ 1 / X := by positivity
  have hab : 1 / X ≤ (2 : ℝ) ^ J / X :=
    div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hX.le
  have hsplit1 : ∫ t in Set.Ioi (0 : ℝ), f t =
      (∫ t in Set.Ioc (0 : ℝ) (1 / X), f t) + ∫ t in Set.Ioi (1 / X), f t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi ha0, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
      (hint.mono_set (Set.Ioi_subset_Ioi ha0))]
  have hsplit2 : ∫ t in Set.Ioi (1 / X), f t =
      (∫ t in Set.Ioc (1 / X) ((2 : ℝ) ^ J / X), f t) +
        ∫ t in Set.Ioi ((2 : ℝ) ^ J / X), f t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hab, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi ha0)))
      (hint.mono_set (Set.Ioi_subset_Ioi (ha0.trans hab)))]
  have hdyadic : ∀ n : ℕ, ∫ t in (1 / X)..((2 : ℝ) ^ n / X), f t =
      ∑ j ∈ Finset.range n, ∫ t in ((2 : ℝ) ^ j / X)..((2 : ℝ) ^ (j + 1) / X), f t := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hintIcc (1 / X) ((2 : ℝ) ^ k / X) (by positivity)
          (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hX.le))
        (hintIcc ((2 : ℝ) ^ k / X) ((2 : ℝ) ^ (k + 1) / X) (by positivity)
          (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
            hX.le))).symm
  have hquarters : ∀ a : ℝ, 0 ≤ a →
      ∫ t in a..(2 * a), f t =
        ∑ q : Fin 4, ∫ t in (a + (q : ℝ) * (a / 4))..((a + (q : ℝ) * (a / 4)) + a / 4), f t := by
    intro a ha
    have h3 : (((3 : Fin 4) : ℕ) : ℝ) = 3 := by norm_num
    rw [Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      CharP.cast_eq_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, add_zero]
    have adj : ∀ u v w : ℝ, 0 ≤ u → u ≤ v → v ≤ w →
        (∫ t in u..v, f t) + ∫ t in v..w, f t = ∫ t in u..w, f t :=
      fun u v w hu huv hvw ↦ intervalIntegral.integral_add_adjacent_intervals
        (hintIcc u v hu huv) (hintIcc v w (hu.trans huv) hvw)
    rw [h3, show a + 1 * (a / 4) = a + a / 4 by ring,
      show a + a / 4 + a / 4 = a + 2 * (a / 4) by ring,
      adj a (a + a / 4) (a + 2 * (a / 4)) ha (by linarith) (by linarith),
      show a + 2 * (a / 4) + a / 4 = a + 3 * (a / 4) by ring,
      adj a (a + 2 * (a / 4)) (a + 3 * (a / 4)) ha (by linarith) (by linarith),
      show a + 3 * (a / 4) + a / 4 = 2 * a by ring,
      adj a (a + 3 * (a / 4)) (2 * a) ha (by linarith) (by linarith)]
  change ∫ t in Set.Ioi (0 : ℝ), f t = _
  rw [hsplit1, hsplit2, ← intervalIntegral.integral_of_le ha0,
    ← intervalIntegral.integral_of_le hab, hdyadic J]
  have hsum_q : ∑ j ∈ Finset.range J, ∫ t in ((2 : ℝ) ^ j / X)..((2 : ℝ) ^ (j + 1) / X), f t =
      ∑ j ∈ Finset.range J, ∑ q : Fin 4,
        ∫ t in ((2 : ℝ) ^ j / X + (q : ℝ) * ((2 : ℝ) ^ j / X / 4))..
            (((2 : ℝ) ^ j / X + (q : ℝ) * ((2 : ℝ) ^ j / X / 4)) + (2 : ℝ) ^ j / X / 4), f t := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (2 : ℝ) ^ (j + 1) / X = 2 * ((2 : ℝ) ^ j / X) by rw [pow_succ]; ring]
    exact hquarters ((2 : ℝ) ^ j / X) (by positivity)
  rw [hsum_q, add_assoc]

private lemma integral_initial_eq_jacobi {β x X : ℝ} (hX : 0 < X) :
    ∫ t in (0 : ℝ)..(1 / X), t ^ (β - 1) * Real.exp (-x * t) =
      (2 * X) ^ (-β) *
        ∫ u in (-1 : ℝ)..1,
          Polynomial.jacobiWeight 0 (β - 1) u * Real.exp (-x * (1 + u) / (2 * X)) := by
  have hc : (1 / (2 * X) : ℝ) ≠ 0 := by positivity
  have hcomp := intervalIntegral.integral_comp_mul_add
    (f := fun t : ℝ ↦ t ^ (β - 1) * Real.exp (-x * t)) (a := (-1 : ℝ)) (b := 1)
    hc (1 / (2 * X))
  rw [show (1 / (2 * X)) * (-1 : ℝ) + 1 / (2 * X) = 0 by ring,
    show (1 / (2 * X)) * (1 : ℝ) + 1 / (2 * X) = 1 / X by ring,
    one_div, inv_inv, smul_eq_mul] at hcomp
  have hinv : ∫ t in (0 : ℝ)..(1 / X), t ^ (β - 1) * Real.exp (-x * t) =
      (2 * X)⁻¹ * (2 * X * ∫ t in (0 : ℝ)..(1 / X), t ^ (β - 1) * Real.exp (-x * t)) := by
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (2 * X) ≠ 0), one_mul]
  rw [hinv, ← hcomp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ u ∂volume, u ∈ Set.Ioo (-1 : ℝ) 1 →
      (2 * X)⁻¹ * (((2 * X)⁻¹ * u + (2 * X)⁻¹) ^ (β - 1) *
        Real.exp (-x * ((2 * X)⁻¹ * u + (2 * X)⁻¹))) =
      (2 * X) ^ (-β) * (Polynomial.jacobiWeight 0 (β - 1) u *
        Real.exp (-x * (1 + u) / (2 * X))) := by
    filter_upwards with u hu
    have hu1 : 0 < 1 + u := by linarith [hu.1]
    have h2X : 0 < 2 * X := by positivity
    rw [show (2 * X)⁻¹ * u + (2 * X)⁻¹ = (1 + u) / (2 * X) by ring,
      Polynomial.jacobiWeight_def, Real.rpow_zero, one_mul,
      Real.div_rpow hu1.le h2X.le,
      show -x * (1 + u) / (2 * X) = -x * ((1 + u) / (2 * X)) by ring,
      show (2 * X) ^ (-β) = (2 * X)⁻¹ * ((2 * X) ^ (β - 1))⁻¹ by
        rw [Real.rpow_sub h2X, Real.rpow_one, Real.rpow_neg h2X.le, inv_div, div_eq_mul_inv,
          ← mul_assoc, inv_mul_cancel₀ h2X.ne', one_mul]]
    rw [div_eq_mul_inv]; ring
  rw [← MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le (by norm_num)]
  exact MeasureTheory.ae_restrict_of_ae_eq_of_ae_restrict MeasureTheory.Ioo_ae_eq_Ioc
    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr hae)

private lemma abs_integral_initial_sub_gaussJacobi_le {β x X : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx0 : 0 < x) (hxX : x ≤ X) (hX : 1 ≤ X) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) :
    |(∫ t in (0 : ℝ)..(1 / X), t ^ (β - 1) * Real.exp (-x * t)) -
      ∑ s : Fin m₀,
        ((2 * X) ^ (-β) * Polynomial.gaussJacobiWeight 0 (β - 1) m₀ s) *
          Real.exp (-((1 + Polynomial.jacobiZero 0 (β - 1) m₀ s) / (2 * X)) * x)| ≤
      4 * Polynomial.jacobiNormSq 0 (β - 1) 0 / ((2 * m₀)! : ℝ) := by
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hα : (-1 : ℝ) < 0 := by norm_num
  have hβ' : (-1 : ℝ) < β - 1 := by linarith
  rw [integral_initial_eq_jacobi hXpos]
  let P : ℝ[X] := ∑ k ∈ Finset.range (2 * m₀),
    Polynomial.C ((-x / (2 * X)) ^ k / (k ! : ℝ)) * (Polynomial.X + 1) ^ k
  have hP_deg : P.natDegree < 2 * m₀ := by
    refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_).trans_lt
      (Nat.sub_lt (by omega) Nat.zero_lt_one)
    have hk_lt : k < 2 * m₀ := Finset.mem_range.mp hk
    have hX1 : (Polynomial.X + 1 : ℝ[X]).natDegree ≤ 1 := by compute_degree!
    have hdegk : (Polynomial.C ((-x / (2 * X)) ^ k / (k ! : ℝ)) *
        (Polynomial.X + 1) ^ k).natDegree ≤ k :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_pow_le).trans (mul_le_of_le_one_right (Nat.zero_le k) hX1))
    omega
  have hP_eval : ∀ u : ℝ, P.eval u =
      ∑ k ∈ Finset.range (2 * m₀), (-x * (1 + u) / (2 * X)) ^ k / (k ! : ℝ) := fun u ↦ by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [div_mul_eq_mul_div, ← mul_pow]; congr 2; ring
  have hquad := Polynomial.integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight_of_natDegree_lt
    hα hβ' hP_deg
  have hrem_pt : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      |Real.exp (-x * (1 + u) / (2 * X)) - P.eval u| ≤ 2 / ((2 * m₀)! : ℝ) := by
    intro u hu; rw [hP_eval u]
    set z : ℝ := -x * (1 + u) / (2 * X)
    have hz_abs : |z| ≤ 1 := by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos hx0, abs_of_nonneg (by linarith [hu.1]),
        abs_of_pos (by positivity : 0 < 2 * X), div_le_one (by positivity)]
      nlinarith [hu.2]
    have hbd := Real.exp_bound hz_abs (n := 2 * m₀) (by omega)
    have hpow1 : |z| ^ (2 * m₀) ≤ 1 := pow_le_one₀ (abs_nonneg z) hz_abs
    have hfac_pos : (0 : ℝ) < ((2 * m₀)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hm2 : (2 : ℝ) ≤ 2 * (m₀ : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * m₀)
    have hratio : ((2 * m₀).succ : ℝ) / (((2 * m₀)! : ℝ) * ((2 * m₀ : ℕ) : ℝ)) ≤
        2 / ((2 * m₀)! : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hfac_pos, Nat.succ_eq_add_one]; push_cast
      have hprod : (2 * (m₀ : ℝ) + 1) * ((2 * m₀)! : ℝ) ≤
          (2 * (2 * (m₀ : ℝ))) * ((2 * m₀)! : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hfac_pos.le
      linarith
    exact hbd.trans ((mul_le_mul hpow1 hratio (by positivity) zero_le_one).trans_eq (one_mul _))
  let g : ℝ → ℝ := fun u ↦ Real.exp (-x * (1 + u) / (2 * X))
  have hint_g : IntervalIntegrable (fun u ↦ Polynomial.jacobiWeight 0 (β - 1) u * g u)
      volume (-1) 1 := by
    simp_rw [Polynomial.jacobiWeight_def]
    exact Polynomial.intervalIntegrable_jacobiWeight_mul hα hβ'
      (by fun_prop : Continuous g).continuousOn
  have hint_P : IntervalIntegrable (fun u ↦ Polynomial.jacobiWeight 0 (β - 1) u * P.eval u)
      volume (-1) 1 := by
    simp_rw [Polynomial.jacobiWeight_def]
    exact Polynomial.intervalIntegrable_jacobiWeight_mul hα hβ' P.continuous.continuousOn
  have hint_w : IntervalIntegrable (fun u ↦ Polynomial.jacobiWeight 0 (β - 1) u)
      volume (-1) 1 := by
    simpa [Polynomial.jacobiWeight_def] using Polynomial.intervalIntegrable_jacobiWeight_mul hα hβ'
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-1) 1))
  have hw_int : ∫ u in (-1 : ℝ)..1, Polynomial.jacobiWeight 0 (β - 1) u =
      Polynomial.jacobiNormSq 0 (β - 1) 0 := by simp [Polynomial.jacobiNormSq_def]
  have hw_sum : ∑ s : Fin m₀, Polynomial.gaussJacobiWeight 0 (β - 1) m₀ s =
      Polynomial.jacobiNormSq 0 (β - 1) 0 := Polynomial.sum_gaussJacobiWeight hα hβ' hm₀
  have hint_err : |∫ u in (-1 : ℝ)..1, Polynomial.jacobiWeight 0 (β - 1) u * (g u - P.eval u)| ≤
      Polynomial.jacobiNormSq 0 (β - 1) 0 * (2 / ((2 * m₀)! : ℝ)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    refine (intervalIntegral.integral_mono_on (by norm_num)
      (hint_g.sub hint_P |>.congr_ae (ae_of_all _ fun u ↦ by simp [mul_sub])).abs
      (hint_w.mul_const _) fun u hu ↦ ?_).trans_eq
        (by rw [intervalIntegral.integral_mul_const, hw_int])
    rw [abs_mul, abs_of_nonneg (Polynomial.jacobiWeight_nonneg 0 (β - 1) hu)]
    exact mul_le_mul_of_nonneg_left (hrem_pt u hu) (Polynomial.jacobiWeight_nonneg 0 (β - 1) hu)
  have hsum_err :
      |∑ s : Fin m₀, Polynomial.gaussJacobiWeight 0 (β - 1) m₀ s *
        (g (Polynomial.jacobiZero 0 (β - 1) m₀ s) -
          P.eval (Polynomial.jacobiZero 0 (β - 1) m₀ s))| ≤
      Polynomial.jacobiNormSq 0 (β - 1) 0 * (2 / ((2 * m₀)! : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun s _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hw_sum])
    have hwpos := Polynomial.gaussJacobiWeight_pos hα hβ' m₀ s
    rw [abs_mul, abs_of_pos hwpos]
    exact mul_le_mul_of_nonneg_left
      (hrem_pt _ (Set.Ioo_subset_Icc_self (Polynomial.jacobiZero_mem_Ioo hα hβ' m₀ s))) hwpos.le
  have h2X_le : (2 * X) ^ (-β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr hβ0.le)
  have h2X_pos : 0 < (2 * X) ^ (-β) := Real.rpow_pos_of_pos (by linarith) _
  have h1 : ∫ u in (-1 : ℝ)..1, Polynomial.jacobiWeight 0 (β - 1) u * (g u - P.eval u) =
      (∫ u in (-1 : ℝ)..1, Polynomial.jacobiWeight 0 (β - 1) u * g u) -
        ∫ u in (-1 : ℝ)..1, Polynomial.jacobiWeight 0 (β - 1) u * P.eval u := by
    simp_rw [mul_sub]; exact intervalIntegral.integral_sub hint_g hint_P
  have h2 : ∑ s : Fin m₀, Polynomial.gaussJacobiWeight 0 (β - 1) m₀ s *
      (g (Polynomial.jacobiZero 0 (β - 1) m₀ s) -
        P.eval (Polynomial.jacobiZero 0 (β - 1) m₀ s)) =
      (∑ s : Fin m₀, Polynomial.gaussJacobiWeight 0 (β - 1) m₀ s *
        g (Polynomial.jacobiZero 0 (β - 1) m₀ s)) -
      ∑ s : Fin m₀, Polynomial.gaussJacobiWeight 0 (β - 1) m₀ s *
        P.eval (Polynomial.jacobiZero 0 (β - 1) m₀ s) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have h3 : ∑ s : Fin m₀,
      ((2 * X) ^ (-β) * Polynomial.gaussJacobiWeight 0 (β - 1) m₀ s) *
        Real.exp (-((1 + Polynomial.jacobiZero 0 (β - 1) m₀ s) / (2 * X)) * x) =
      (2 * X) ^ (-β) * ∑ s : Fin m₀, Polynomial.gaussJacobiWeight 0 (β - 1) m₀ s *
        g (Polynomial.jacobiZero 0 (β - 1) m₀ s) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_; simp only [g]; ring_nf
  have hdiff_eq :
      (2 * X) ^ (-β) * (∫ u in (-1 : ℝ)..1, Polynomial.jacobiWeight 0 (β - 1) u * g u) -
        ∑ s : Fin m₀,
          ((2 * X) ^ (-β) * Polynomial.gaussJacobiWeight 0 (β - 1) m₀ s) *
            Real.exp (-((1 + Polynomial.jacobiZero 0 (β - 1) m₀ s) / (2 * X)) * x) =
      (2 * X) ^ (-β) *
        ((∫ u in (-1 : ℝ)..1, Polynomial.jacobiWeight 0 (β - 1) u * (g u - P.eval u)) -
          ∑ s : Fin m₀, Polynomial.gaussJacobiWeight 0 (β - 1) m₀ s *
            (g (Polynomial.jacobiZero 0 (β - 1) m₀ s) -
              P.eval (Polynomial.jacobiZero 0 (β - 1) m₀ s))) := by
    rw [h1, h2, hquad, h3]; ring
  change |(2 * X) ^ (-β) * (∫ u in (-1 : ℝ)..1, Polynomial.jacobiWeight 0 (β - 1) u * g u) - _| ≤ _
  rw [hdiff_eq, abs_mul, abs_of_pos h2X_pos]
  exact ((mul_le_mul h2X_le (abs_sub _ _) (abs_nonneg _) zero_le_one).trans
    (mul_le_mul_of_nonneg_left (add_le_add hint_err hsum_err) zero_le_one)).trans_eq (by ring)

private lemma iteratedDeriv_rpow_const_of_pos (m : ℕ) (p : ℝ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv m (fun t : ℝ ↦ t ^ p) s =
      (∏ i ∈ Finset.range m, (p - (i : ℝ))) * s ^ (p - (m : ℝ)) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : (fun t : ℝ ↦ iteratedDeriv m (fun u : ℝ ↦ u ^ p) t) =ᶠ[𝓝 s]
        fun t : ℝ ↦ (∏ i ∈ Finset.range m, (p - (i : ℝ))) * t ^ (p - (m : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht; exact ih ht
    rw [hev.deriv_eq]
    have hd : HasDerivAt
        (fun t : ℝ ↦ (∏ i ∈ Finset.range m, (p - (i : ℝ))) * t ^ (p - (m : ℝ)))
        ((∏ i ∈ Finset.range m, (p - (i : ℝ))) * ((p - (m : ℝ)) * s ^ (p - (m : ℝ) - 1))) s :=
      (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul _
    rw [hd.deriv, Finset.prod_range_succ]; push_cast; ring_nf

private lemma iteratedDeriv_exp_neg_mul (r : ℕ) (x s : ℝ) :
    iteratedDeriv r (fun t : ℝ ↦ Real.exp (-x * t)) s = (-x) ^ r * Real.exp (-x * s) := by
  induction r generalizing s with
  | zero => simp
  | succ r ih =>
    have hfn : iteratedDeriv r (fun t : ℝ ↦ Real.exp (-x * t)) =
        fun t : ℝ ↦ (-x) ^ r * Real.exp (-x * t) := funext ih
    rw [iteratedDeriv_succ, hfn]
    have hd : HasDerivAt (fun t : ℝ ↦ (-x) ^ r * Real.exp (-x * t))
        ((-x) ^ r * (Real.exp (-x * s) * (-x * 1))) s :=
      ((hasDerivAt_id s).const_mul (-x)).exp.const_mul ((-x) ^ r)
    rw [hd.deriv, pow_succ]; ring

private lemma abs_prod_sub_le_factorial (m : ℕ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    |∏ i ∈ Finset.range m, ((β - 1) - (i : ℝ))| ≤ (m ! : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, abs_mul, Nat.factorial_succ]; push_cast
    have hterm : |(β - 1) - (k : ℝ)| ≤ (k : ℝ) + 1 := by
      rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) k])]; linarith
    rw [mul_comm ((k : ℝ) + 1) (k ! : ℝ)]
    exact mul_le_mul ih hterm (abs_nonneg _) (by positivity)

private lemma abs_iteratedDerivWithin_rpow_mul_exp_le {β x a t₀ dt s : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 0 < x) (ha : 0 < a) (hat : a ≤ t₀) (hdt : 0 < dt)
    (hs : s ∈ Set.Icc t₀ (t₀ + dt)) (k : ℕ) :
    |iteratedDerivWithin k (fun t : ℝ ↦ t ^ (β - 1) * Real.exp (-x * t))
        (Set.Icc t₀ (t₀ + dt)) s| ≤
      (k ! : ℝ) * a ^ (β - 1 - (k : ℝ)) := by
  have hs_pos : 0 < s := lt_of_lt_of_le (lt_of_lt_of_le ha hat) hs.1
  have has : a ≤ s := hat.trans hs.1
  have hu : ContDiffAt ℝ k (fun t : ℝ ↦ t ^ (β - 1)) s :=
    Real.contDiffAt_rpow_const_of_ne hs_pos.ne'
  have hv : ContDiffAt ℝ k (fun t : ℝ ↦ Real.exp (-x * t)) s :=
    ((contDiff_const.mul contDiff_id).exp).contDiffAt
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith)) (hu.mul hv) hs]
  change |iteratedDeriv k ((fun t : ℝ ↦ t ^ (β - 1)) * (fun t : ℝ ↦ Real.exp (-x * t))) s| ≤ _
  rw [iteratedDeriv_mul hu hv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m ∈ Finset.range (k + 1),
        |(k.choose m : ℝ) * iteratedDeriv m (fun t : ℝ ↦ t ^ (β - 1)) s *
          iteratedDeriv (k - m) (fun t : ℝ ↦ Real.exp (-x * t)) s|
      ≤ ∑ m ∈ Finset.range (k + 1),
          (k ! : ℝ) * a ^ (β - 1 - (k : ℝ)) * Real.exp (-x * a) *
            ((x * a) ^ (k - m) / ((k - m)! : ℝ)) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [iteratedDeriv_rpow_const_of_pos m (β - 1) hs_pos,
          iteratedDeriv_exp_neg_mul (k - m) x s, abs_mul, abs_mul, abs_mul, abs_mul,
          Nat.abs_cast, abs_of_pos (Real.rpow_pos_of_pos hs_pos _), abs_pow, abs_neg,
          abs_of_pos hx, abs_of_pos (Real.exp_pos _)]
        have hprod_bd := abs_prod_sub_le_factorial m hβ0 hβ1
        have hs_bd : s ^ (β - 1 - (m : ℝ)) ≤ a ^ (β - 1 - (m : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos ha has (by linarith [Nat.cast_nonneg (α := ℝ) m])
        have hexp_bd : Real.exp (-x * s) ≤ Real.exp (-x * a) := by
          rw [neg_mul, neg_mul]
          exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left has hx.le))
        have harpow : a ^ (β - 1 - (m : ℝ)) =
            a ^ (β - 1 - (k : ℝ)) * a ^ ((k - m : ℕ) : ℝ) := by
          rw [← Real.rpow_add ha, Nat.cast_sub hmk]; congr 1; ring
        have hchoose : (k.choose m : ℝ) * (m ! : ℝ) = (k ! : ℝ) / ((k - m)! : ℝ) :=
          eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            (by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk)
        refine (by gcongr : (k.choose m : ℝ) *
            (|∏ i ∈ Finset.range m, ((β - 1) - (i : ℝ))| * s ^ (β - 1 - (m : ℝ))) *
            (x ^ (k - m) * Real.exp (-x * s)) ≤
          (k.choose m : ℝ) * ((m ! : ℝ) * a ^ (β - 1 - (m : ℝ))) *
            (x ^ (k - m) * Real.exp (-x * a))).trans_eq ?_
        rw [harpow, Real.rpow_natCast, mul_pow,
          ← mul_assoc (k.choose m : ℝ) (m ! : ℝ), hchoose]; ring
    _ = (k ! : ℝ) * a ^ (β - 1 - (k : ℝ)) * Real.exp (-x * a) *
          ∑ r ∈ Finset.range (k + 1), (x * a) ^ r / (r ! : ℝ) := by
        rw [← Finset.mul_sum, ← Finset.sum_range_reflect (fun r ↦ (x * a) ^ r / (r ! : ℝ)) (k + 1)]
        simp_rw [Nat.add_sub_cancel]
    _ ≤ (k ! : ℝ) * a ^ (β - 1 - (k : ℝ)) * Real.exp (-x * a) * Real.exp (x * a) := by
        gcongr; exact Real.sum_le_exp_of_nonneg (mul_nonneg hx.le ha.le) (k + 1)
    _ = (k ! : ℝ) * a ^ (β - 1 - (k : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add, show -x * a + x * a = 0 by ring, Real.exp_zero, mul_one]

private lemma abs_integral_dyadic_sub_gaussLegendre_le {β x a : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 0 < x) (ha : 0 < a) (M : ℕ) :
    |(∑ q : Fin 4,
        ∫ t in (a + (q : ℝ) * (a / 4))..((a + (q : ℝ) * (a / 4)) + a / 4),
          t ^ (β - 1) * Real.exp (-x * t)) -
      ∑ q : Fin 4,
        ∑ r : Fin (M + 1),
          ((a / 4) * (Quadrature.gaussLegendreUnitRule M).weights r *
            ((a + (q : ℝ) * (a / 4)) + (a / 4) *
              (Quadrature.gaussLegendreUnitRule M).nodes r) ^ (β - 1)) *
            Real.exp (-((a + (q : ℝ) * (a / 4)) + (a / 4) *
              (Quadrature.gaussLegendreUnitRule M).nodes r) * x)| ≤
      (1 / 8 : ℝ) * a ^ β * (16 : ℝ) ^ (-(M : ℝ)) := by
  let f : ℝ → ℝ := fun t ↦ t ^ (β - 1) * Real.exp (-x * t)
  let Q := Quadrature.gaussLegendreUnitRule M
  have hQ_mem : Q.IsInUnitInterval := Quadrature.isInUnitInterval_gaussLegendreUnitRule M
  have hQ_deg : Q.IsExactOfDegree (2 * M + 1) := Quadrature.isExactOfDegree_gaussLegendreUnitRule M
  have hQ_wn : Q.weightNorm = 1 := Quadrature.weightNorm_gaussLegendreUnitRule M
  have hdt : 0 < a / 4 := by positivity
  have hquarter : ∀ q : Fin 4,
      |(∫ t in (a + (q : ℝ) * (a / 4))..((a + (q : ℝ) * (a / 4)) + a / 4), f t) -
        Q.evalInterval (a + (q : ℝ) * (a / 4)) (a / 4) f| ≤
      (1 / 32 : ℝ) * a ^ β * (16 : ℝ) ^ (-(M : ℝ)) := by
    intro q
    set t₀ : ℝ := a + (q : ℝ) * (a / 4)
    have hat : a ≤ t₀ := by
      dsimp only [t₀]; have hqa : 0 ≤ (q : ℝ) * (a / 4) := mul_nonneg (Nat.cast_nonneg _) hdt.le
      linarith
    have hf_cd : ContDiffOn ℝ ((2 * M + 1) + 1) f (Set.Icc t₀ (t₀ + a / 4)) := fun s hs ↦
      ((Real.contDiffAt_rpow_const_of_ne (lt_of_lt_of_le (lt_of_lt_of_le ha hat) hs.1).ne').mul
        ((contDiff_const.mul contDiff_id).exp).contDiffAt).contDiffWithinAt
    set k : ℕ := (2 * M + 1) + 1
    set B : ℝ := (k ! : ℝ) * a ^ (β - 1 - (k : ℝ))
    have hB : ∀ s ∈ Set.Icc t₀ (t₀ + a / 4),
        ‖iteratedDerivWithin k f (Set.Icc t₀ (t₀ + a / 4)) s‖ ≤ B := fun s hs ↦ by
      rw [Real.norm_eq_abs]
      exact abs_iteratedDerivWithin_rpow_mul_exp_le hβ0 hβ1 hx ha hat hdt hs k
    have hquad := Quadrature.UnitRule.norm_integral_sub_evalInterval_le_of_contDiff
      hQ_mem hQ_deg hdt hf_cd hB
    rw [Real.norm_eq_abs, hQ_wn] at hquad
    have hfac_ne : ((k : ℕ)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    refine hquad.trans_eq ?_
    rw [show (2 * M + 1) + 2 = k + 1 by omega]; rw [div_pow]
    have harpow : a ^ (β - 1 - (k : ℝ)) * a ^ (k + 1) = a ^ β := by
      rw [← Real.rpow_natCast a (k + 1), ← Real.rpow_add ha]; push_cast; congr 1; ring
    have h4pow : ((4 : ℝ) ^ (k + 1))⁻¹ = (1 / 64 : ℝ) * (16 : ℝ) ^ (-(M : ℝ)) := by
      have h16 : (16 : ℝ) ^ (M : ℝ) = (4 : ℝ) ^ (2 * M) := by
        rw [Real.rpow_natCast, show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul]
      rw [show k + 1 = 2 * M + 3 by omega, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16), h16, pow_add]
      norm_num
    calc (1 + (1 : ℝ)) * ((k ! : ℝ) * a ^ (β - 1 - (k : ℝ))) / (k ! : ℝ) *
          (a ^ (k + 1) / (4 : ℝ) ^ (k + 1))
        = 2 * ((k ! : ℝ) / (k ! : ℝ)) * (a ^ (β - 1 - (k : ℝ)) * a ^ (k + 1)) *
            ((4 : ℝ) ^ (k + 1))⁻¹ := by ring
      _ = (1 / 32 : ℝ) * a ^ β * (16 : ℝ) ^ (-(M : ℝ)) := by
            rw [div_self hfac_ne, harpow, h4pow]; ring
  have hsum_eq :
      ∑ q : Fin 4, Q.evalInterval (a + (q : ℝ) * (a / 4)) (a / 4) f =
      ∑ q : Fin 4, ∑ r : Fin (M + 1),
        ((a / 4) * Q.weights r *
          ((a + (q : ℝ) * (a / 4)) + (a / 4) * Q.nodes r) ^ (β - 1)) *
          Real.exp (-((a + (q : ℝ) * (a / 4)) + (a / 4) * Q.nodes r) * x) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Quadrature.UnitRule.evalInterval_apply, smul_eq_mul, Finset.mul_sum, f]
    exact Finset.sum_congr rfl fun r _ ↦ by ring_nf
  rw [← hsum_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ q : Fin 4,
        |(∫ t in (a + (q : ℝ) * (a / 4))..((a + (q : ℝ) * (a / 4)) + a / 4), f t) -
          Q.evalInterval (a + (q : ℝ) * (a / 4)) (a / 4) f|
      ≤ ∑ _q : Fin 4, (1 / 32 : ℝ) * a ^ β * (16 : ℝ) ^ (-(M : ℝ)) :=
        Finset.sum_le_sum fun q _ ↦ hquarter q
    _ = (1 / 8 : ℝ) * a ^ β * (16 : ℝ) ^ (-(M : ℝ)) := by simp; ring

private lemma abs_integral_tail_le {β x Δx T : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hΔx : 0 < Δx) (hx : Δx ≤ x) (hT1 : 1 ≤ T) :
    |∫ t in Set.Ioi T, t ^ (β - 1) * Real.exp (-x * t)| ≤ Real.exp (-Δx * T) / Δx := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  have hx0 : 0 < x := hΔx.trans_le hx
  have hint_f : IntegrableOn (fun t : ℝ ↦ t ^ (β - 1) * Real.exp (-x * t)) (Set.Ioi T) := by
    simpa [neg_mul] using
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hβ0 hx0).mono_set (Set.Ioi_subset_Ioi hT0.le)
  have hnonneg : 0 ≤ ∫ t in Set.Ioi T, t ^ (β - 1) * Real.exp (-x * t) :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (hT0.trans ht).le _) (Real.exp_pos _).le
  have hmono : ∫ t in Set.Ioi T, t ^ (β - 1) * Real.exp (-x * t) ≤
      ∫ t in Set.Ioi T, Real.exp (-Δx * t) := by
    refine MeasureTheory.setIntegral_mono_on hint_f
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hΔx) T) measurableSet_Ioi fun t ht ↦ ?_
    have hrpow : t ^ (β - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hT1.trans ht.le) (by linarith)
    have hexp : Real.exp (-x * t) ≤ Real.exp (-Δx * t) := by
      rw [neg_mul, neg_mul]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hx (hT0.trans ht).le))
    exact (mul_le_mul hrpow hexp (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
  rw [show ∫ t in Set.Ioi T, Real.exp (-Δx * t) = Real.exp (-Δx * T) / Δx by
    rw [integral_exp_mul_Ioi (neg_neg_of_pos hΔx) T]; ring] at hmono
  exact (abs_of_nonneg hnonneg).symm ▸ hmono

private lemma sum_dyadic_rpow_le (K : ℕ) {β c : ℝ} (hβ : 0 < β) (hc : 0 ≤ c)
    {a : ℕ → ℝ} (ha0 : ∀ j ∈ Finset.range K, 0 ≤ a j)
    (ha : ∀ j ∈ Finset.range K, a j ≤ c * (2 : ℝ) ^ (-((K - 1 - j : ℕ) : ℝ))) :
    ∑ j ∈ Finset.range K, (a j) ^ β ≤ c ^ β / (1 - (2 : ℝ) ^ (-β)) := by
  have hr_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-β) := (Real.rpow_pos_of_pos two_pos _).le
  have hr_lt : (2 : ℝ) ^ (-β) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hβ)
  calc ∑ j ∈ Finset.range K, (a j) ^ β
      ≤ ∑ j ∈ Finset.range K, c ^ β * ((2 : ℝ) ^ (-β)) ^ (K - 1 - j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        refine (Real.rpow_le_rpow (ha0 j hj) (ha j hj) hβ.le).trans_eq ?_
        rw [Real.mul_rpow hc (Real.rpow_nonneg zero_le_two _), ← Real.rpow_mul zero_le_two,
          ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 2; ring
    _ = c ^ β * ∑ m ∈ Finset.range K, ((2 : ℝ) ^ (-β)) ^ m := by
        rw [← Finset.mul_sum, Finset.sum_range_reflect (fun m ↦ ((2 : ℝ) ^ (-β)) ^ m) K]
    _ ≤ c ^ β * (1 / (1 - (2 : ℝ) ^ (-β))) := by
        gcongr; rw [geom_sum_eq hr_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        exact div_le_div_of_nonneg_right
          (sub_le_self 1 (pow_nonneg hr_nonneg K)) (sub_pos.mpr hr_lt).le
    _ = c ^ β / (1 - (2 : ℝ) ^ (-β)) := by ring

private noncomputable def dyadicQuadSum (β x X : ℝ) (j₀ K M : ℕ) : ℝ :=
  ∑ k : Fin K, ∑ q : Fin 4, ∑ r : Fin (M + 1),
    let a := (2 : ℝ) ^ (j₀ + (k : ℕ)) / X
    let t := (a + (q : ℝ) * (a / 4)) + (a / 4) * (Quadrature.gaussLegendreUnitRule M).nodes r
    ((a / 4) * (Quadrature.gaussLegendreUnitRule M).weights r * t ^ (β - 1)) * Real.exp (-t * x)

private lemma abs_sum_dyadic_sub_gaussLegendre_le {β x X c : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 0 < x) (hX : 0 < X) (hc : 0 ≤ c)
    (j₀ K M : ℕ)
    (hbd : ∀ k ∈ Finset.range K,
      (2 : ℝ) ^ (j₀ + k) / X ≤ c * (2 : ℝ) ^ (-((K - 1 - k : ℕ) : ℝ))) :
    |(∑ k : Fin K, ∑ q : Fin 4,
        ∫ t in ((2 : ℝ) ^ (j₀ + (k : ℕ)) / X +
            (q : ℝ) * ((2 : ℝ) ^ (j₀ + (k : ℕ)) / X / 4))..
            (((2 : ℝ) ^ (j₀ + (k : ℕ)) / X +
              (q : ℝ) * ((2 : ℝ) ^ (j₀ + (k : ℕ)) / X / 4)) +
              (2 : ℝ) ^ (j₀ + (k : ℕ)) / X / 4),
          t ^ (β - 1) * Real.exp (-x * t)) -
      dyadicQuadSum β x X j₀ K M| ≤
      (1 / 8 : ℝ) * (c ^ β / (1 - (2 : ℝ) ^ (-β))) * (16 : ℝ) ^ (-(M : ℝ)) := by
  dsimp only [dyadicQuadSum]
  rw [← Finset.sum_sub_distrib]
  have hgeom := sum_dyadic_rpow_le K hβ0 hc (fun k _ ↦ by positivity) hbd
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k : Fin K, |(∑ q : Fin 4, _) - (∑ q : Fin 4, ∑ r : Fin (M + 1), _)|
      ≤ ∑ k : Fin K,
          (1 / 8 : ℝ) * ((2 : ℝ) ^ (j₀ + (k : ℕ)) / X) ^ β * (16 : ℝ) ^ (-(M : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦
          abs_integral_dyadic_sub_gaussLegendre_le hβ0 hβ1 hx (by positivity) M
    _ = (1 / 8 : ℝ) * (∑ k ∈ Finset.range K, ((2 : ℝ) ^ (j₀ + k) / X) ^ β) *
          (16 : ℝ) ^ (-(M : ℝ)) := by
        rw [Fin.sum_univ_eq_sum_range
          (fun k ↦ (1 / 8 : ℝ) * ((2 : ℝ) ^ (j₀ + k) / X) ^ β * (16 : ℝ) ^ (-(M : ℝ))) K,
          Finset.mul_sum, Finset.sum_mul]
    _ ≤ (1 / 8 : ℝ) * (c ^ β / (1 - (2 : ℝ) ^ (-β))) * (16 : ℝ) ^ (-(M : ℝ)) := by gcongr

private lemma exists_jzzz_params {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C > (0 : ℝ), ∀ {ε Δx X : ℝ},
      0 < ε → ε ≤ Real.exp (-Real.exp 1) → 0 < Δx → Δx ≤ 1 → 1 ≤ X →
      ∃ (m₀ J₁ J₂ M₁ M₂ : ℕ), 1 ≤ m₀ ∧
        4 * Polynomial.jacobiNormSq 0 (β - 1) 0 / ((2 * m₀)! : ℝ) ≤ Real.Gamma β * ε / 4 ∧
        (∀ j ∈ Finset.range J₁,
          (2 : ℝ) ^ (0 + j) / X ≤ 4 * (2 : ℝ) ^ (-((J₁ - 1 - j : ℕ) : ℝ))) ∧
        (1 / 8 : ℝ) * ((4 : ℝ) ^ β / (1 - (2 : ℝ) ^ (-β))) * (16 : ℝ) ^ (-(M₁ : ℝ)) ≤
          Real.Gamma β * ε / 4 ∧
        (∀ k ∈ Finset.range J₂,
          (2 : ℝ) ^ (J₁ + k) / X ≤
            ((2 : ℝ) ^ (J₁ + J₂) / X) * (2 : ℝ) ^ (-((J₂ - 1 - k : ℕ) : ℝ))) ∧
        (1 / 8 : ℝ) * (((2 : ℝ) ^ (J₁ + J₂) / X) ^ β / (1 - (2 : ℝ) ^ (-β))) *
          (16 : ℝ) ^ (-(M₂ : ℝ)) ≤ Real.Gamma β * ε / 4 ∧
        1 ≤ (2 : ℝ) ^ (J₁ + J₂) / X ∧
        Real.exp (-Δx * ((2 : ℝ) ^ (J₁ + J₂) / X)) / Δx ≤ Real.Gamma β * ε / 4 ∧
        ((m₀ : ℝ) + ((J₁ : ℝ) * (4 * ((M₁ : ℝ) + 1)) + (J₂ : ℝ) * (4 * ((M₂ : ℝ) + 1)))) ≤
          C * (Real.log (1 / ε) * (Real.log (Real.log (1 / ε)) + Real.log (X / Δx)) +
            Real.log (1 / Δx) * (Real.log (Real.log (1 / ε)) + Real.log (1 / Δx))) := by
  have hW₀ : 0 < Polynomial.jacobiNormSq 0 (β - 1) 0 :=
    Polynomial.jacobiNormSq_pos (by norm_num) (by linarith) 0
  have hΓβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have hsub_pos : 0 < 1 - (2 : ℝ) ^ (-β) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hβ0))
  have hGβ : 0 < (1 - (2 : ℝ) ^ (-β))⁻¹ := inv_pos.mpr hsub_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let W₀ := Polynomial.jacobiNormSq 0 (β - 1) 0
  let Γβ := Real.Gamma β
  let Gβ := (1 - (2 : ℝ) ^ (-β))⁻¹
  let K₀ := 16 * W₀ / Γβ
  let A₀ := max 1 (Real.log (4 / Γβ) + 1)
  let K₁ := max 1 (2 * Gβ / Γβ)
  let K₂ := max 1 (4 * Gβ * (1 + A₀) / Γβ)
  let Cm₀ := (Real.log (max 1 K₀) / Real.log 2 + 3) / 2 + 1 / Real.log 2
  let CM₁ := (Real.log K₁ / Real.log 2 + 2) / 2 + 1 / Real.log 2 + 1 / 2
  let Cgrp1 := 4 * (1 / Real.log 2 + 3) * CM₁
  let CJ₂ := max ((Real.log (4 * (1 + A₀)) + 1) / Real.log 2) (2 / Real.log 2)
  let CM₂ := max ((Real.log K₂ / Real.log 2 + 3) / 2 + 2 / Real.log 2) (2 / Real.log 2)
  let C := Cm₀ + Cgrp1 + 4 * CJ₂ * CM₂
  have hK₀ : 0 < K₀ := by positivity
  have hA₀ : 1 ≤ A₀ := le_max_left _ _
  have hK₁ : 1 ≤ K₁ := le_max_left _ _
  have hK₂ : 1 ≤ K₂ := le_max_left _ _
  have hCm₀ : 0 < Cm₀ := by have := Real.log_nonneg (le_max_left (1 : ℝ) K₀); positivity
  have hCM₁ : 0 < CM₁ := by have := Real.log_nonneg hK₁; positivity
  have hCgrp1 : 0 < Cgrp1 := by positivity
  have hCJ₂ : 0 < CJ₂ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hCM₂ : 0 < CM₂ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, by positivity, fun {ε Δx X} hε0 hε1 hΔx0 hΔx1 hX ↦ ?_⟩
  let u : ℝ := Real.log (1 / ε); let v : ℝ := Real.log (1 / Δx); let w : ℝ := Real.log (X / Δx)
  have hexp1_le_u : Real.exp 1 ≤ u := by
    rw [Real.le_log_iff_exp_le (one_div_pos.mpr hε0), one_div]
    exact (by rw [Real.exp_neg, inv_inv] :
      Real.exp (Real.exp 1) = (Real.exp (-Real.exp 1))⁻¹).trans_le (inv_anti₀ hε0 hε1)
  have hu2 : 2 ≤ u :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans hexp1_le_u
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hlogu1 : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr hexp1_le_u
  have hlogu_le : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
  have hv0 : 0 ≤ v := Real.log_nonneg ((one_le_div hΔx0).mpr hΔx1)
  have hvw : v ≤ w := Real.log_le_log (one_div_pos.mpr hΔx0) (div_le_div_of_nonneg_right hX hΔx0.le)
  have hw0 : 0 ≤ w := hv0.trans hvw
  have hexpv : Real.exp v = 1 / Δx := Real.exp_log (one_div_pos.mpr hΔx0)
  have h1_div_ε : 1 ≤ 1 / ε :=
    (one_le_div hε0).mpr (hε1.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos 1).le)))
  have h1_div_Δx : 1 ≤ 1 / Δx := (one_le_div hΔx0).mpr hΔx1
  let y₀ : ℝ := max 1 (K₀ / ε); let m₀ : ℕ := natLog2Ceil y₀ + 1
  have hm₀1 : 1 ≤ m₀ := Nat.le_add_left 1 _
  have hm₀_pow : K₀ / ε ≤ (2 : ℝ) ^ m₀ :=
    (le_max_right _ _).trans (le_two_pow_natLog2Ceil.trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)))
  have hm₀_bound : (m₀ : ℝ) ≤ Cm₀ * u := by
    have hy₀_le : y₀ ≤ max 1 K₀ * (1 / ε) := max_le
      (one_le_mul_of_one_le_of_one_le (le_max_left _ _) h1_div_ε)
      ((div_eq_mul_one_div K₀ ε).symm ▸
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hlogy₀ : Real.log y₀ ≤ Real.log (max 1 K₀) + u :=
      (Real.log_le_log (by positivity) hy₀_le).trans_eq
        (Real.log_mul (by positivity) (one_div_pos.mpr hε0).ne')
    have hceil := natLog2Ceil_le_log_div_add (le_max_left (1 : ℝ) (K₀ / ε))
    have hnn : 0 ≤ Real.log (max 1 K₀) / Real.log 2 + 3 := by
      have := Real.log_nonneg (le_max_left (1 : ℝ) K₀); positivity
    calc (m₀ : ℝ) ≤ (Real.log (max 1 K₀) + u) / Real.log 2 + 3 := by
          have : (m₀ : ℝ) = (natLog2Ceil y₀ : ℝ) + 1 := by push_cast [m₀]; rfl
          have : Real.log y₀ / Real.log 2 ≤ (Real.log (max 1 K₀) + u) / Real.log 2 :=
            div_le_div_of_nonneg_right hlogy₀ hlog2.le
          linarith
      _ ≤ (Real.log (max 1 K₀) / Real.log 2 + 3) * (u / 2) + u / Real.log 2 := by
          rw [add_div, add_assoc, add_comm (u / Real.log 2), ← add_assoc]
          exact add_le_add_left (le_mul_of_one_le_right hnn (by linarith)) _
      _ = Cm₀ * u := by dsimp only [Cm₀]; ring
  let J₁ : ℕ := natLog2Ceil X + 1
  have hJ₁1 : 1 ≤ J₁ := Nat.le_add_left 1 _
  have hX_le_J₁ : X ≤ (2 : ℝ) ^ (J₁ - 1) := by
    simpa [J₁] using le_two_pow_natLog2Ceil
  have hJ₁_le_4X : (2 : ℝ) ^ (J₁ - 1) ≤ 4 * X := by simpa [J₁] using two_pow_natLog2Ceil_le hX
  have hJ₁_bound : (J₁ : ℝ) ≤ (1 / Real.log 2 + 3) * (Real.log u + w) := by
    have hceil := natLog2Ceil_le_log_div_add hX
    have hlogX_w : Real.log X ≤ w := Real.log_le_log (by positivity)
      ((div_one X).symm.trans_le (div_le_div_of_nonneg_left (by positivity) hΔx0 hΔx1))
    have h1 : w / Real.log 2 ≤ (1 / Real.log 2 + 3) * w := by
      rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) hw0
    have h2 : 3 ≤ (1 / Real.log 2 + 3) * Real.log u :=
      (by ring : (3 : ℝ) = (0 + 3) * 1).trans_le
        (mul_le_mul (add_le_add (by positivity) le_rfl) hlogu1 zero_le_one (by positivity))
    calc (J₁ : ℝ) ≤ w / Real.log 2 + 3 := by
          have : (J₁ : ℝ) = (natLog2Ceil X : ℝ) + 1 := by push_cast [J₁]; rfl
          have : Real.log X / Real.log 2 ≤ w / Real.log 2 :=
            div_le_div_of_nonneg_right hlogX_w hlog2.le
          linarith
      _ ≤ (1 / Real.log 2 + 3) * w + (1 / Real.log 2 + 3) * Real.log u := add_le_add h1 h2
      _ = (1 / Real.log 2 + 3) * (Real.log u + w) := by ring
  let B_tail : ℝ := (X / Δx) * (v + u + A₀)
  have hB_tail1 : 1 ≤ B_tail :=
    one_le_mul_of_one_le_of_one_le ((one_le_div hΔx0).mpr (hΔx1.trans hX)) (by linarith)
  let J_raw : ℕ := natLog2Ceil B_tail
  let J : ℕ := max J₁ J_raw
  let J₂ : ℕ := J - J₁
  have hJ₁J : J₁ ≤ J := le_max_left _ _
  have hJ_add : J₁ + J₂ = J := Nat.add_sub_cancel' hJ₁J
  have hB_le_J : B_tail ≤ (2 : ℝ) ^ J :=
    le_two_pow_natLog2Ceil.trans
      (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  have hJ_le_8B : (2 : ℝ) ^ J ≤ 8 * B_tail := by
    rcases le_total J₁ J_raw with hle | hle
    · dsimp only [J]; rw [max_eq_right hle]
      exact (two_pow_natLog2Ceil_le hB_tail1).trans (by linarith)
    · dsimp only [J]; rw [max_eq_left hle]
      have hJ₁_succ : (2 : ℝ) ^ J₁ = 2 * (2 : ℝ) ^ (J₁ - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hJ₁1, pow_succ']
      have hXB : X ≤ B_tail := by
        have h1 : 1 ≤ (1 / Δx) * (v + u + A₀) :=
          one_le_mul_of_one_le_of_one_le h1_div_Δx (by linarith)
        calc X = X * 1 := (mul_one X).symm
          _ ≤ X * ((1 / Δx) * (v + u + A₀)) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = B_tail := by simp only [B_tail]; ring
      linarith
  have hvuA : v + u + A₀ ≤ (1 + A₀) * u / Δx := by
    have h1v : 1 + v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
    have hA_le : A₀ ≤ u * A₀ :=
      (one_mul A₀).symm.trans_le (mul_le_mul_of_nonneg_right hu1 (by positivity))
    have hv_le : v ≤ u * v := (one_mul v).symm.trans_le (mul_le_mul_of_nonneg_right hu1 hv0)
    have huvA : 0 ≤ u * A₀ * v := by positivity
    have hprod : v + u + A₀ ≤ u * (1 + A₀) * (1 + v) := by linarith
    exact (hprod.trans (mul_le_mul_of_nonneg_left h1v (by positivity))).trans_eq
      (by rw [hexpv]; ring)
  have hJ₂_bound : (J₂ : ℝ) ≤ CJ₂ * (Real.log u + v) := by
    by_cases hJ₂0 : J₂ = 0
    · rw [hJ₂0, Nat.cast_zero]; exact mul_nonneg hCJ₂.le (by linarith)
    · have h2J₁ : 2 * X ≤ (2 : ℝ) ^ J₁ := by
        have hJ₁_succ : (2 : ℝ) ^ J₁ = 2 * (2 : ℝ) ^ (J₁ - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hJ₁1, pow_succ']
        linarith
      have h2J_split : (2 : ℝ) ^ J = (2 : ℝ) ^ J₁ * (2 : ℝ) ^ J₂ := by rw [← hJ_add, pow_add]
      have h2J₂_le : (2 : ℝ) ^ J₂ ≤ 4 * (1 + A₀) * u / Δx ^ 2 := by
        have h1 : (2 : ℝ) ^ J₂ ≤ (2 : ℝ) ^ J / (2 * X) := (le_div_iff₀ (by positivity)).mpr
          ((mul_le_mul_of_nonneg_left h2J₁ (by positivity)).trans_eq (by rw [h2J_split, mul_comm]))
        have h2 : (2 : ℝ) ^ J / (2 * X) ≤ 4 * (v + u + A₀) / Δx := by
          rw [div_le_div_iff₀ (by positivity) hΔx0]
          exact (mul_le_mul_of_nonneg_right hJ_le_8B hΔx0.le).trans_eq
            (by simp only [B_tail]; field_simp [hΔx0.ne']; ring)
        exact (h1.trans h2).trans ((div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hvuA (by norm_num)) hΔx0.le).trans_eq (by ring))
      have hlog := Real.log_le_log (by positivity) h2J₂_le
      rw [Real.log_pow, Real.log_div (by positivity) (sq_pos_of_pos hΔx0).ne',
        Real.log_mul (by positivity) hu0.ne', Real.log_pow, Nat.cast_ofNat] at hlog
      have hv_neg : Real.log Δx = -v := by dsimp only [v]; rw [one_div, Real.log_inv, neg_neg]
      rw [hv_neg] at hlog
      have hJ₂_div : (J₂ : ℝ) ≤ (Real.log (4 * (1 + A₀)) + Real.log u + 2 * v) / Real.log 2 :=
        (le_div_iff₀ hlog2).mpr (by linarith)
      have hlog_const_nn : 0 ≤ Real.log (4 * (1 + A₀)) := Real.log_nonneg (by linarith)
      have hlog_prod : Real.log (4 * (1 + A₀)) ≤ Real.log (4 * (1 + A₀)) * Real.log u :=
        (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hlogu1 hlog_const_nn)
      calc (J₂ : ℝ) ≤ (Real.log (4 * (1 + A₀)) * Real.log u + Real.log u + 2 * v) / Real.log 2 :=
            hJ₂_div.trans (by gcongr)
        _ = ((Real.log (4 * (1 + A₀)) + 1) / Real.log 2) * Real.log u +
              (2 / Real.log 2) * v := by ring
        _ ≤ CJ₂ * Real.log u + CJ₂ * v := by gcongr; exacts [le_max_left _ _, le_max_right _ _]
        _ = CJ₂ * (Real.log u + v) := by ring
  let M₁ : ℕ := natLog2Ceil (K₁ / ε)
  have hM₁_pow : 2 * Gβ / (Γβ * ε) ≤ (16 : ℝ) ^ M₁ := by
    have h1 : 2 * Gβ / (Γβ * ε) ≤ K₁ / ε := by
      rw [div_mul_eq_div_div, div_le_div_iff_of_pos_right hε0]; exact le_max_right _ _
    exact h1.trans (le_two_pow_natLog2Ceil.trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) M₁))
  have hM₁_bound : (M₁ : ℝ) + 1 ≤ CM₁ * u := by
    have hK₁ε : 1 ≤ K₁ / ε := by
      rw [div_eq_mul_one_div]; exact one_le_mul_of_one_le_of_one_le hK₁ h1_div_ε
    have hceil := natLog2Ceil_le_log_div_add hK₁ε
    rw [Real.log_div (by positivity) hε0.ne', sub_eq_add_neg, ← Real.log_inv, ← one_div,
      add_div] at hceil
    have hnn : 0 ≤ Real.log K₁ / Real.log 2 + 2 := by have := Real.log_nonneg hK₁; positivity
    have hu_half : 1 ≤ u / 2 := by linarith
    calc (M₁ : ℝ) + 1 ≤ (Real.log K₁ / Real.log 2 + 2) * 1 + u / Real.log 2 + 1 := by
          change (natLog2Ceil (K₁ / ε) : ℝ) + 1 ≤ _; linarith
      _ ≤ (Real.log K₁ / Real.log 2 + 2) * (u / 2) + u / Real.log 2 + (u / 2) := by gcongr
      _ = CM₁ * u := by dsimp only [CM₁]; ring
  let aJ : ℝ := (2 : ℝ) ^ J / X
  have haJ_gt : 1 < aJ := by
    rw [one_lt_div (by positivity)]
    have hJ₁_succ : (2 : ℝ) ^ J₁ = 2 * (2 : ℝ) ^ (J₁ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hJ₁1, pow_succ']
    have hpow : (2 : ℝ) ^ J₁ ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hJ₁J
    linarith
  have haJ_le : aJ ≤ 8 * (1 + A₀) * u / Δx ^ 2 := by
    calc aJ ≤ (8 * B_tail) / X := div_le_div_of_nonneg_right hJ_le_8B (by positivity)
      _ = 8 * (v + u + A₀) / Δx := by
          simp only [B_tail]; field_simp [hΔx0.ne', (by positivity : X ≠ 0)]
      _ ≤ 8 * ((1 + A₀) * u / Δx) / Δx := by gcongr
      _ = 8 * (1 + A₀) * u / Δx ^ 2 := by ring
  let M₂ : ℕ := natLog2Ceil (K₂ * u / (ε * Δx ^ 2))
  have hM₂_pow : Gβ * aJ / (2 * Γβ * ε) ≤ (16 : ℝ) ^ M₂ := by
    have h1 : Gβ * aJ / (2 * Γβ * ε) ≤ (4 * Gβ * (1 + A₀) / Γβ) * u / (ε * Δx ^ 2) := by
      calc Gβ * aJ / (2 * Γβ * ε) ≤ Gβ * (8 * (1 + A₀) * u / Δx ^ 2) / (2 * Γβ * ε) := by gcongr
        _ = (4 * Gβ * (1 + A₀) / Γβ) * u / (ε * Δx ^ 2) := by ring
    have h2 : (4 * Gβ * (1 + A₀) / Γβ) * u / (ε * Δx ^ 2) ≤ K₂ * u / (ε * Δx ^ 2) := by
      gcongr; exact le_max_right _ _
    exact h1.trans (h2.trans (le_two_pow_natLog2Ceil.trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) M₂)))
  have hM₂_bound : (M₂ : ℝ) + 1 ≤ CM₂ * (u + v) := by
    have harg1 : 1 ≤ K₂ * u / (ε * Δx ^ 2) := by
      have hK₂u : 1 ≤ K₂ * u := one_le_mul_of_one_le_of_one_le hK₂ hu1
      have hεΔ : ε * Δx ^ 2 ≤ 1 := (mul_le_mul ((one_le_div hε0).mp h1_div_ε)
        (pow_le_one₀ hΔx0.le hΔx1) (sq_nonneg Δx) zero_le_one).trans_eq (one_mul 1)
      exact (one_le_div (by positivity)).mpr (hεΔ.trans hK₂u)
    have hceil := natLog2Ceil_le_log_div_add harg1
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hu0.ne',
      Real.log_mul hε0.ne' (sq_pos_of_pos hΔx0).ne', Real.log_pow, Nat.cast_ofNat] at hceil
    have hε_neg : Real.log ε = -u := by dsimp only [u]; rw [one_div, Real.log_inv, neg_neg]
    have hΔ_neg : Real.log Δx = -v := by dsimp only [v]; rw [one_div, Real.log_inv, neg_neg]
    rw [hε_neg, hΔ_neg] at hceil
    have hdiv_eq : (Real.log K₂ + Real.log u - (-u + 2 * -v)) / Real.log 2 =
        (Real.log K₂ + Real.log u + u + 2 * v) / Real.log 2 := by ring
    rw [hdiv_eq] at hceil
    have hnn : 0 ≤ Real.log K₂ / Real.log 2 + 3 := by have := Real.log_nonneg hK₂; positivity
    have hu_half : 1 ≤ u / 2 := by linarith
    calc (M₂ : ℝ) + 1 ≤ (Real.log K₂ + u + u + 2 * v) / Real.log 2 + 3 := by
          change (natLog2Ceil (K₂ * u / (ε * Δx ^ 2)) : ℝ) + 1 ≤ _
          have : (Real.log K₂ + Real.log u + u + 2 * v) / Real.log 2 ≤
              (Real.log K₂ + u + u + 2 * v) / Real.log 2 := by gcongr
          linarith
      _ = (Real.log K₂ / Real.log 2 + 3) * 1 +
            (2 / Real.log 2) * u + (2 / Real.log 2) * v := by ring
      _ ≤ (Real.log K₂ / Real.log 2 + 3) * (u / 2) +
            (2 / Real.log 2) * u + (2 / Real.log 2) * v := by gcongr
      _ = ((Real.log K₂ / Real.log 2 + 3) / 2 + 2 / Real.log 2) * u +
            (2 / Real.log 2) * v := by ring
      _ ≤ CM₂ * u + CM₂ * v := by gcongr; exacts [le_max_left _ _, le_max_right _ _]
      _ = CM₂ * (u + v) := by ring
  refine ⟨m₀, J₁, J₂, M₁, M₂, hm₀1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc 4 * W₀ / ((2 * m₀)! : ℝ) ≤ 4 * W₀ / (2 : ℝ) ^ m₀ :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (two_pow_le_two_mul_factorial m₀)
      _ ≤ 4 * W₀ / (K₀ / ε) := div_le_div_of_nonneg_left (by positivity) (by positivity) hm₀_pow
      _ = Γβ * ε / 4 := by
          have hnum : 4 * W₀ * ε * Γβ = W₀ * (4 * ε * Γβ) := by ring
          have hden : (16 * W₀ : ℝ) = W₀ * 16 := by ring
          dsimp only [K₀]; rw [div_div_eq_mul_div, div_div_eq_mul_div, hnum, hden,
            mul_div_mul_left _ _ hW₀.ne']; ring
  · intro j hj
    have hj_lt : j < J₁ := Finset.mem_range.mp hj
    have hpow_eq : (2 : ℝ) ^ (0 + j) =
        (2 : ℝ) ^ (J₁ - 1) * (2 : ℝ) ^ (-((J₁ - 1 - j : ℕ) : ℝ)) := by
      rw [zero_add, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_natCast (2 : ℝ) (J₁ - 1),
        ← Real.rpow_add two_pos]
      have hsub1 : ((J₁ - 1 : ℕ) : ℝ) = (J₁ : ℝ) - 1 := by rw [Nat.cast_sub hJ₁1, Nat.cast_one]
      have hsub2 : ((J₁ - 1 - j : ℕ) : ℝ) = ((J₁ - 1 : ℕ) : ℝ) - (j : ℝ) :=
        Nat.cast_sub (by omega)
      congr 1; rw [hsub2, hsub1]; ring
    rw [hpow_eq, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hJ₁_le_4X)
      (Real.rpow_nonneg zero_le_two _)
  · have h4 : (4 : ℝ) ^ β ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1.le).trans_eq (Real.rpow_one 4)
    calc (1 / 8 : ℝ) * ((4 : ℝ) ^ β / (1 - (2 : ℝ) ^ (-β))) * (16 : ℝ) ^ (-(M₁ : ℝ))
        ≤ (1 / 8 : ℝ) * (4 / (1 - (2 : ℝ) ^ (-β))) * (16 : ℝ) ^ (-(M₁ : ℝ)) := by gcongr
      _ = Gβ / (2 * (16 : ℝ) ^ M₁) := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16), Real.rpow_natCast]; dsimp only [Gβ]; ring
      _ ≤ Gβ / (2 * (2 * Gβ / (Γβ * ε))) := by gcongr
      _ = Γβ * ε / 4 := by
          rw [mul_div_assoc', div_div_eq_mul_div, show 2 * (2 * Gβ) = Gβ * 4 by ring,
            mul_div_mul_left _ _ hGβ.ne']
  · intro k hk
    have hk_lt : k < J₂ := Finset.mem_range.mp hk
    have hpow_eq : (2 : ℝ) ^ (J₁ + k) =
        (2 : ℝ) ^ J * (2 : ℝ) ^ (-((J₂ - 1 - k : ℕ) : ℝ)) * (2 : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_natCast (2 : ℝ) (J₁ + k), ← Real.rpow_natCast (2 : ℝ) J,
        ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 1
      have hJ_nat : (J : ℝ) = (J₁ : ℝ) + (J₂ : ℝ) := by exact_mod_cast hJ_add.symm
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega), hJ_nat, Nat.cast_one]
      ring
    rw [hJ_add]
    calc (2 : ℝ) ^ (J₁ + k) / X
        = aJ * (2 : ℝ) ^ (-((J₂ - 1 - k : ℕ) : ℝ)) * (2 : ℝ) ^ (-1 : ℝ) := by
          rw [hpow_eq]; simp only [aJ]; ring
      _ ≤ aJ * (2 : ℝ) ^ (-((J₂ - 1 - k : ℕ) : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = aJ * (2 : ℝ) ^ (-((J₂ - 1 - k : ℕ) : ℝ)) := mul_one _
  · rw [hJ_add]
    change (1 / 8 : ℝ) * (aJ ^ β / (1 - (2 : ℝ) ^ (-β))) * (16 : ℝ) ^ (-(M₂ : ℝ)) ≤ Γβ * ε / 4
    have haJ_rpow : aJ ^ β ≤ aJ :=
      (Real.rpow_le_rpow_of_exponent_le haJ_gt.le hβ1.le).trans_eq (Real.rpow_one aJ)
    calc (1 / 8 : ℝ) * (aJ ^ β / (1 - (2 : ℝ) ^ (-β))) * (16 : ℝ) ^ (-(M₂ : ℝ))
        ≤ (1 / 8 : ℝ) * (aJ / (1 - (2 : ℝ) ^ (-β))) * (16 : ℝ) ^ (-(M₂ : ℝ)) := by gcongr
      _ = (Gβ * aJ / (2 * Γβ * ε)) * (Γβ * ε / 4) / (16 : ℝ) ^ M₂ := by
          have h1 : (1 - (2 : ℝ) ^ (-β))⁻¹ * aJ / (2 * Γβ * ε) * (Γβ * ε / 4) / (16 : ℝ) ^ M₂ =
              (1 - (2 : ℝ) ^ (-β))⁻¹ * aJ * ((Γβ * ε) / (Γβ * ε)) / 8 / (16 : ℝ) ^ M₂ := by ring
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16), Real.rpow_natCast]
          dsimp only [Gβ]; rw [h1, div_self (mul_ne_zero hΓβ.ne' hε0.ne')]; ring
      _ ≤ (16 : ℝ) ^ M₂ * (Γβ * ε / 4) / (16 : ℝ) ^ M₂ := by gcongr
      _ = Γβ * ε / 4 := mul_div_cancel_left₀ _ (by positivity)
  · rw [hJ_add]; exact haJ_gt.le
  · rw [hJ_add]
    change Real.exp (-Δx * aJ) / Δx ≤ Γβ * ε / 4
    have haJ_ge : (v + u + A₀) / Δx ≤ aJ :=
      (show (v + u + A₀) / Δx = B_tail / X by simp only [B_tail]; field_simp [hΔx0.ne']).trans_le
        (div_le_div_of_nonneg_right hB_le_J (by positivity))
    have hexp_le : Real.exp (-Δx * aJ) ≤ Γβ * ε * Δx / 4 := by
      have harg : Real.log (4 / (Γβ * ε * Δx)) ≤ Δx * aJ := by
        have h1 : Real.log (4 / (Γβ * ε * Δx)) = Real.log (4 / Γβ) + u + v := by
          rw [show 4 / (Γβ * ε * Δx) = (4 / Γβ) * (1 / ε) * (1 / Δx) by ring,
            Real.log_mul (by positivity) (one_div_pos.mpr hΔx0).ne',
            Real.log_mul (by positivity) (one_div_pos.mpr hε0).ne']
        have h2 : Real.log (4 / Γβ) ≤ A₀ :=
          (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
        have h3 : v + u + A₀ ≤ Δx * aJ := (div_le_iff₀' hΔx0).mp haJ_ge
        linarith
      exact (Real.exp_le_exp.mpr
        (by linarith : -Δx * aJ ≤ -Real.log (4 / (Γβ * ε * Δx)))).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
    exact (div_le_div_of_nonneg_right hexp_le hΔx0.le).trans_eq (by field_simp [hΔx0.ne'])
  · change (m₀ : ℝ) + ((J₁ : ℝ) * (4 * ((M₁ : ℝ) + 1)) + (J₂ : ℝ) * (4 * ((M₂ : ℝ) + 1))) ≤
      C * (u * (Real.log u + w) + v * (Real.log u + v))
    have hS_nn : 0 ≤ v * (Real.log u + v) := mul_nonneg hv0 (by linarith)
    have hm₀_term : (m₀ : ℝ) ≤ Cm₀ * (u * (Real.log u + w) + v * (Real.log u + v)) := by
      have h1 : u ≤ u * (Real.log u + w) :=
        (mul_one u).symm.trans_le (mul_le_mul_of_nonneg_left (by linarith) hu0.le)
      exact hm₀_bound.trans (mul_le_mul_of_nonneg_left (by linarith) hCm₀.le)
    have hgrp1_term : (J₁ : ℝ) * (4 * ((M₁ : ℝ) + 1)) ≤
        Cgrp1 * (u * (Real.log u + w) + v * (Real.log u + v)) := by
      have h1 : (J₁ : ℝ) * (4 * ((M₁ : ℝ) + 1)) ≤ Cgrp1 * (u * (Real.log u + w)) :=
        (mul_le_mul hJ₁_bound (mul_le_mul_of_nonneg_left hM₁_bound (by norm_num))
          (by positivity) (by positivity)).trans_eq (by dsimp only [Cgrp1]; ring)
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hCgrp1.le)
    have hgrp2_term : (J₂ : ℝ) * (4 * ((M₂ : ℝ) + 1)) ≤
        4 * CJ₂ * CM₂ * (u * (Real.log u + w) + v * (Real.log u + v)) := by
      have hprod : (Real.log u + v) * (u + v) ≤ u * (Real.log u + w) + v * (Real.log u + v) := by
        have huv : u * v ≤ u * w := mul_le_mul_of_nonneg_left hvw hu0.le
        linarith
      have h1 : (J₂ : ℝ) * (4 * ((M₂ : ℝ) + 1)) ≤ 4 * CJ₂ * CM₂ * ((Real.log u + v) * (u + v)) :=
        (mul_le_mul hJ₂_bound (mul_le_mul_of_nonneg_left hM₂_bound (by norm_num))
          (by positivity) (by positivity)).trans_eq (by ring)
      exact h1.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
    exact (add_le_add hm₀_term (add_le_add hgrp1_term hgrp2_term)).trans_eq
      (by dsimp only [C]; ring)

end JZZZHelpers

/-! ### 3. Jiang–Zhang–Zhang–Zhang Approximation and Complexity Upper Bounds -/

section MainApproximation

/-- **Jiang–Zhang–Zhang–Zhang sum-of-exponentials approximation**: for any `0 < β < 1`, there
exists `C > 0` such that for all `0 < ε ≤ exp (-exp 1)`, `0 < Δx ≤ 1`, and `1 ≤ X`, there exists
an `N`-term positive sum of exponentials approximating `x ^ (-β)` uniformly within `ε` on
`[Δx, X]` with term count
`N ≤ C * (log (1 / ε) * (log (log (1 / ε)) + log (X / Δx)) +
  log (1 / Δx) * (log (log (1 / ε)) + log (1 / Δx)))`. -/
theorem exists_sumOfExponentials_rpow_neg {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C > (0 : ℝ), ∀ {ε Δx X : ℝ},
      0 < ε → ε ≤ Real.exp (-Real.exp 1) → 0 < Δx → Δx ≤ 1 → 1 ≤ X →
      ∃ (N : ℕ) (lam theta : Fin N → ℝ),
        1 ≤ N ∧
        (∀ s, 0 < lam s) ∧
        (∀ s, 0 < theta s) ∧
        (∀ x ∈ Set.Icc Δx X, |x ^ (-β) - evalSOE lam theta x| ≤ ε) ∧
        (N : ℝ) ≤ C * (Real.log (1 / ε) * (Real.log (Real.log (1 / ε)) + Real.log (X / Δx)) +
          Real.log (1 / Δx) * (Real.log (Real.log (1 / ε)) + Real.log (1 / Δx))) := by
  obtain ⟨C, hCpos, hparams⟩ := exists_jzzz_params hβ0 hβ1
  refine ⟨C, hCpos, fun {ε Δx X} hε0 hε1 hΔx0 hΔx1 hX ↦ ?_⟩
  obtain ⟨m₀, J₁, J₂, M₁, M₂, hm₀1, herr0_bd, hbd1, herr1_bd, hbd2, herr2_bd,
    htail_ge, htail_bd, hcard_bd⟩ := hparams hε0 hε1 hΔx0 hΔx1 hX
  have hα : (-1 : ℝ) < 0 := by norm_num
  have hβ' : (-1 : ℝ) < β - 1 := by linarith
  have hΓβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  let Q₁ := Quadrature.gaussLegendreUnitRule M₁
  let Q₂ := Quadrature.gaussLegendreUnitRule M₂
  let ι := Fin m₀ ⊕ (Fin J₁ × Fin 4 × Fin (M₁ + 1)) ⊕ (Fin J₂ × Fin 4 × Fin (M₂ + 1))
  let N : ℕ := Fintype.card ι
  let e : Fin N ≃ ι := (Fintype.equivFin ι).symm
  let lamι : ι → ℝ
    | Sum.inl s => (1 + Polynomial.jacobiZero 0 (β - 1) m₀ s) / (2 * X)
    | Sum.inr (Sum.inl (j, q, r)) =>
        let a := (2 : ℝ) ^ (j : ℕ) / X
        (a + (q : ℝ) * (a / 4)) + (a / 4) * Q₁.nodes r
    | Sum.inr (Sum.inr (k, q, r)) =>
        let a := (2 : ℝ) ^ (J₁ + (k : ℕ)) / X
        (a + (q : ℝ) * (a / 4)) + (a / 4) * Q₂.nodes r
  let thetaι : ι → ℝ
    | Sum.inl s =>
        (Real.Gamma β)⁻¹ * ((2 * X) ^ (-β) * Polynomial.gaussJacobiWeight 0 (β - 1) m₀ s)
    | Sum.inr (Sum.inl (j, q, r)) =>
        let a := (2 : ℝ) ^ (j : ℕ) / X
        let t := (a + (q : ℝ) * (a / 4)) + (a / 4) * Q₁.nodes r
        (Real.Gamma β)⁻¹ * ((a / 4) * Q₁.weights r * t ^ (β - 1))
    | Sum.inr (Sum.inr (k, q, r)) =>
        let a := (2 : ℝ) ^ (J₁ + (k : ℕ)) / X
        let t := (a + (q : ℝ) * (a / 4)) + (a / 4) * Q₂.nodes r
        (Real.Gamma β)⁻¹ * ((a / 4) * Q₂.weights r * t ^ (β - 1))
  let lam : Fin N → ℝ := fun s ↦ lamι (e s)
  let theta : Fin N → ℝ := fun s ↦ thetaι (e s)
  have hlamι_pos : ∀ i : ι, 0 < lamι i := by
    rintro (s | ⟨j, q, r⟩ | ⟨k, q, r⟩)
    · have : 0 < 1 + Polynomial.jacobiZero 0 (β - 1) m₀ s := by
        linarith [(Polynomial.jacobiZero_mem_Ioo hα hβ' m₀ s).1]
      positivity
    · have : (0 : ℝ) ≤ Q₁.nodes r := (Quadrature.isInUnitInterval_gaussLegendreUnitRule M₁ r).1
      dsimp only [lamι]; positivity
    · have : (0 : ℝ) ≤ Q₂.nodes r := (Quadrature.isInUnitInterval_gaussLegendreUnitRule M₂ r).1
      dsimp only [lamι]; positivity
  have hthetaι_pos : ∀ i : ι, 0 < thetaι i := by
    rintro (s | ⟨j, q, r⟩ | ⟨k, q, r⟩)
    · have := Polynomial.gaussJacobiWeight_pos hα hβ' m₀ s
      have := Real.rpow_pos_of_pos (by linarith : 0 < 2 * X) (-β)
      positivity
    · have := Real.rpow_pos_of_pos (hlamι_pos (Sum.inr (Sum.inl (j, q, r)))) (β - 1)
      have := Quadrature.isPositive_gaussLegendreUnitRule M₁ r
      dsimp only [thetaι]; positivity
    · have := Real.rpow_pos_of_pos (hlamι_pos (Sum.inr (Sum.inr (k, q, r)))) (β - 1)
      have := Quadrature.isPositive_gaussLegendreUnitRule M₂ r
      dsimp only [thetaι]; positivity
  have hN_card : N = m₀ + (J₁ * (4 * (M₁ + 1)) + J₂ * (4 * (M₂ + 1))) := by
    simp [N, ι, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  refine ⟨N, lam, theta, by omega, fun s ↦ hlamι_pos (e s), fun s ↦ hthetaι_pos (e s), ?_, ?_⟩
  · intro x hx
    have hx0 : 0 < x := hΔx0.trans_le hx.1
    let segInt : ℕ → ℝ := fun j ↦ ∑ q : Fin 4,
      ∫ t in ((2 : ℝ) ^ j / X + (q : ℝ) * ((2 : ℝ) ^ j / X / 4))..
          (((2 : ℝ) ^ j / X + (q : ℝ) * ((2 : ℝ) ^ j / X / 4)) + (2 : ℝ) ^ j / X / 4),
        t ^ (β - 1) * Real.exp (-x * t)
    have hsoe_split : evalSOE lam theta x =
        (Real.Gamma β)⁻¹ * (
          (∑ s : Fin m₀,
            ((2 * X) ^ (-β) * Polynomial.gaussJacobiWeight 0 (β - 1) m₀ s) *
              Real.exp (-((1 + Polynomial.jacobiZero 0 (β - 1) m₀ s) / (2 * X)) * x)) +
          dyadicQuadSum β x X 0 J₁ M₁ +
          dyadicQuadSum β x X J₁ J₂ M₂) := by
      rw [evalSOE_apply, Equiv.sum_comp e (fun i ↦ thetaι i * Real.exp (-lamι i * x))]
      dsimp only [ι, dyadicQuadSum]; rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp_rw [Fintype.sum_prod_type]
      simp only [lamι, thetaι, Q₁, Q₂, mul_assoc, ← Finset.mul_sum, ← add_assoc, zero_add]
      rw [← mul_add, ← mul_add]
    have hx_int : x ^ (-β) =
        (Real.Gamma β)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), t ^ (β - 1) * Real.exp (-x * t) := by
      rw [integral_rpow_sub_one_mul_exp_Ioi hβ0 hx0, inv_mul_cancel_left₀ hΓβ.ne']
    have hsplit_int : ∫ t in Set.Ioi (0 : ℝ), t ^ (β - 1) * Real.exp (-x * t) =
        (∫ t in (0 : ℝ)..(1 / X), t ^ (β - 1) * Real.exp (-x * t)) +
          (∑ j ∈ Finset.range (J₁ + J₂), segInt j) +
          ∫ t in Set.Ioi ((2 : ℝ) ^ (J₁ + J₂) / X), t ^ (β - 1) * Real.exp (-x * t) :=
      integral_rpow_sub_one_mul_exp_split hβ0 hx0 (by linarith : 0 < X) (J := J₁ + J₂)
    have hdyadic_split : ∑ j ∈ Finset.range (J₁ + J₂), segInt j =
        (∑ j : Fin J₁, segInt (j : ℕ)) + (∑ k : Fin J₂, segInt (J₁ + (k : ℕ))) := by
      rw [Finset.sum_range_add]
      exact congr_arg₂ (· + ·) (Fin.sum_univ_eq_sum_range segInt J₁).symm
        (Fin.sum_univ_eq_sum_range (fun k ↦ segInt (J₁ + k)) J₂).symm
    have herr0 := (abs_integral_initial_sub_gaussJacobi_le hβ0 hβ1 hx0 hx.2 hX hm₀1).trans herr0_bd
    have herr1 := (abs_sum_dyadic_sub_gaussLegendre_le hβ0 hβ1 hx0 (by linarith)
      (by norm_num : (0 : ℝ) ≤ 4) 0 J₁ M₁ hbd1).trans herr1_bd
    simp only [zero_add] at herr1
    have herr2 := (abs_sum_dyadic_sub_gaussLegendre_le hβ0 hβ1 hx0 (by linarith)
      (zero_le_one.trans htail_ge) J₁ J₂ M₂ hbd2).trans herr2_bd
    have herr3 := (abs_integral_tail_le hβ0 hβ1 hΔx0 hx.1 htail_ge).trans htail_bd
    rw [hx_int, hsoe_split, hsplit_int, hdyadic_split, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hΓβ)]
    have hcomb : ∀ a b c d e f g : ℝ,
        |(a + (c + e) + g) - (b + d + f)| ≤ (|a - b| + |c - d|) + (|e - f| + |g|) :=
      fun a b c d e f g ↦ by
        rw [show (a + (c + e) + g) - (b + d + f) = ((a - b) + (c - d)) + ((e - f) + g) by ring]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    refine ((mul_le_mul_of_nonneg_left (hcomb _ _ _ _ _ _ _) (inv_pos.mpr hΓβ).le).trans
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add herr0 herr1) (add_le_add herr2 herr3))
        (inv_pos.mpr hΓβ).le)).trans_eq ?_
    field_simp [hΓβ.ne']; ring
  · rw [hN_card]; push_cast; exact hcard_bd

/-- Specialization of `Approximation.exists_sumOfExponentials_rpow_neg` to `x ^ (1 - α)` for
`1 < α < 2`. -/
theorem exists_sumOfExponentials_rpow_one_sub {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ∃ C > (0 : ℝ), ∀ {ε Δx X : ℝ},
      0 < ε → ε ≤ Real.exp (-Real.exp 1) → 0 < Δx → Δx ≤ 1 → 1 ≤ X →
      ∃ (N : ℕ) (lam theta : Fin N → ℝ),
        1 ≤ N ∧
        (∀ s, 0 < lam s) ∧
        (∀ s, 0 < theta s) ∧
        (∀ x ∈ Set.Icc Δx X, |x ^ (1 - α) - evalSOE lam theta x| ≤ ε) ∧
        (N : ℝ) ≤ C * (Real.log (1 / ε) * (Real.log (Real.log (1 / ε)) + Real.log (X / Δx)) +
          Real.log (1 / Δx) * (Real.log (Real.log (1 / ε)) + Real.log (1 / Δx))) := by
  simpa [show -(α - 1) = 1 - α by ring] using
    exists_sumOfExponentials_rpow_neg (β := α - 1) (by linarith) (by linarith)

/-- Specialization of `Approximation.exists_sumOfExponentials_rpow_one_sub` when `ε ≤ Δx`,
replacing the second outer factor `Real.log (1 / Δx)` with `Real.log (1 / ε)`. -/
theorem exists_sumOfExponentials_rpow_one_sub_of_le {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ∃ C > (0 : ℝ), ∀ {ε Δx X : ℝ},
      0 < ε → ε ≤ Real.exp (-Real.exp 1) → 0 < Δx → Δx ≤ 1 → ε ≤ Δx → 1 ≤ X →
      ∃ (N : ℕ) (lam theta : Fin N → ℝ),
        1 ≤ N ∧
        (∀ s, 0 < lam s) ∧
        (∀ s, 0 < theta s) ∧
        (∀ x ∈ Set.Icc Δx X, |x ^ (1 - α) - evalSOE lam theta x| ≤ ε) ∧
        (N : ℝ) ≤ C * (Real.log (1 / ε) * (Real.log (Real.log (1 / ε)) + Real.log (X / Δx)) +
          Real.log (1 / ε) * (Real.log (Real.log (1 / ε)) + Real.log (1 / Δx))) := by
  obtain ⟨C, hCpos, hC⟩ := exists_sumOfExponentials_rpow_one_sub hα1 hα2
  refine ⟨C, hCpos, fun {ε Δx X} hε0 hε1 hΔx0 hΔx1 hεΔx hX ↦ ?_⟩
  obtain ⟨N, lam, theta, hN, hlam, htheta, happrox, hbound⟩ := hC hε0 hε1 hΔx0 hΔx1 hX
  refine ⟨N, lam, theta, hN, hlam, htheta, happrox, hbound.trans ?_⟩
  have hlog_le : Real.log (1 / Δx) ≤ Real.log (1 / ε) :=
    Real.log_le_log (one_div_pos.mpr hΔx0) (one_div_le_one_div_of_le hε0 hεΔx)
  have hlog_log_nn : 0 ≤ Real.log (Real.log (1 / ε)) := Real.log_nonneg <| by
    have hexp1 : Real.exp 1 ≤ Real.log (1 / ε) := by
      rw [Real.le_log_iff_exp_le (one_div_pos.mpr hε0), one_div]
      exact (by rw [Real.exp_neg, inv_inv] :
        Real.exp (Real.exp 1) = (Real.exp (-Real.exp 1))⁻¹).trans_le (inv_anti₀ hε0 hε1)
    exact le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hexp1
  have hinner_nn : 0 ≤ Real.log (Real.log (1 / ε)) + Real.log (1 / Δx) :=
    add_nonneg hlog_log_nn (Real.log_nonneg ((one_le_div hΔx0).mpr hΔx1))
  gcongr

end MainApproximation

/-! ### 4. Half-Open Non-Existence and Pigeonhole Complexity Lower Bounds -/

section LowerBounds

/-- No finite positive sum of exponentials can approximate `x ^ (-β)` (`β > 0`) uniformly within
`ε > 0` on the half-open interval `(0, X]` (`X > 0`). -/
theorem not_exists_sumOfExponentials_Ioc {β X ε : ℝ}
    (hβ : 0 < β) (hX : 0 < X) (hε : 0 < ε) :
    ¬ ∃ (N : ℕ) (lam theta : Fin N → ℝ),
      (∀ s, 0 < lam s) ∧ (∀ s, 0 < theta s) ∧
      ∀ x ∈ Set.Ioc (0 : ℝ) X, |x ^ (-β) - evalSOE lam theta x| ≤ ε := by
  rintro ⟨N, lam, theta, hlam, htheta, happrox⟩
  let M : ℝ := ∑ s : Fin N, theta s
  let x : ℝ := min X ((M + ε + 1) ^ (-1 / β))
  have hM : 0 ≤ M := Finset.sum_nonneg fun s _ ↦ (htheta s).le
  have hx_pos : 0 < x := lt_min hX (Real.rpow_pos_of_pos (by linarith) _)
  have hrpow_ge : M + ε + 1 ≤ x ^ (-β) :=
    (by rw [← Real.rpow_mul (by linarith), show (-1 / β) * (-β) = (1 : ℝ) by field_simp [hβ.ne'],
      Real.rpow_one] : M + ε + 1 = ((M + ε + 1) ^ (-1 / β)) ^ (-β)).trans_le
      (Real.rpow_le_rpow_of_nonpos hx_pos (min_le_right _ _) (neg_nonpos.mpr hβ.le))
  have hsoe_le : evalSOE lam theta x ≤ M := Finset.sum_le_sum fun s _ ↦
    (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [hlam s, hx_pos]))
      (htheta s).le).trans_eq (mul_one _)
  linarith [le_abs_self (x ^ (-β) - evalSOE lam theta x), happrox x ⟨hx_pos, min_le_left _ _⟩]

private lemma quarter_pow_rpow_neg_half (k : ℕ) :
    ((1 / 4 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h14 : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg,
        show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [pow_succ, Real.mul_rpow (by positivity) (by positivity), ih, h14, ← pow_succ]

/-- Elementary Pigeonhole lower bound: any `N`-term positive sum of exponentials approximating
`x ^ (-1 / 2)` uniformly within `1 / 8` on `[Δx, 1]` (`0 < Δx ≤ 1`) satisfies
`Real.log (1 / Δx) ≤ 30 * (N : ℝ) * Real.log ((N : ℝ) + 1)`. -/
theorem log_inv_le_card_mul_log_of_sumOfExponentials
    {Δx : ℝ} (hΔx0 : 0 < Δx) (hΔx1 : Δx ≤ 1)
    {N : ℕ} {lam theta : Fin N → ℝ}
    (hlam : ∀ s, 0 < lam s) (htheta : ∀ s, 0 < theta s)
    (happrox : ∀ x ∈ Set.Icc Δx 1,
      |x ^ (-(1 / 2 : ℝ)) - evalSOE lam theta x| ≤ 1 / 8) :
    Real.log (1 / Δx) ≤ 30 * (N : ℝ) * Real.log ((N : ℝ) + 1) := by
  have hN1 : 1 ≤ N := by
    by_contra hN0
    obtain rfl : N = 0 := by omega
    have h1 := happrox 1 ⟨hΔx1, le_rfl⟩
    simp only [Real.one_rpow, evalSOE_zero, sub_zero, abs_one] at h1; norm_num at h1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogN1 : Real.log 2 ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log (by norm_num) (by linarith)
  by_cases hsmall : 1 / 64 < Δx
  · have hlog_lt : Real.log (1 / Δx) ≤ 6 * Real.log 2 := by
      have h := Real.log_le_log (one_div_pos.mpr hΔx0)
        ((div_lt_iff₀ hΔx0).mpr (by linarith : 1 < (2 : ℝ) ^ 6 * Δx)).le
      rwa [Real.log_pow] at h
    calc Real.log (1 / Δx) ≤ 6 * 1 * Real.log 2 := by linarith
      _ ≤ 30 * (N : ℝ) * Real.log ((N : ℝ) + 1) := by gcongr; linarith
  · push Not at hsmall
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlog64 : 3 * Real.log 4 ≤ Real.log (1 / Δx) := by
      have h := Real.log_le_log (by norm_num)
        ((le_div_iff₀ hΔx0).mpr (by linarith : (64 : ℝ) * Δx ≤ 1))
      rwa [show (64 : ℝ) = 4 ^ (3 : ℕ) by norm_num, Real.log_pow] at h
    let K : ℕ := Nat.floor (Real.log (1 / Δx) / Real.log 4)
    have hK3 : 3 ≤ K := Nat.le_floor ((le_div_iff₀ hlog4).mpr (by linarith))
    let xpt : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ k
    have hxpt_pos : ∀ k, 0 < xpt k := fun k ↦ pow_pos (by norm_num) k
    have hxpt_mem : ∀ k ≤ K, xpt k ∈ Set.Icc Δx 1 := fun k hk ↦
      ⟨by
        have hk_log : (k : ℝ) * Real.log 4 ≤ Real.log (1 / Δx) := (le_div_iff₀ hlog4).mp
          ((Nat.cast_le.mpr hk).trans (Nat.floor_le (div_nonneg
            (Real.log_nonneg ((one_le_div hΔx0).mpr hΔx1)) hlog4.le)))
        have h4k : (4 : ℝ) ^ k * Δx ≤ 1 := by
          rw [← le_div_iff₀ hΔx0, ← Real.exp_log (by positivity : (0 : ℝ) < (4 : ℝ) ^ k),
            Real.log_pow]
          exact (Real.exp_le_exp.mpr hk_log).trans_eq (Real.exp_log (one_div_pos.mpr hΔx0))
        calc Δx = ((4 : ℝ) ^ k * Δx) * (1 / 4 : ℝ) ^ k := by
              rw [mul_assoc, mul_comm Δx, ← mul_assoc, ← mul_pow]; norm_num
          _ ≤ xpt k := (mul_le_mul_of_nonneg_right h4k (by positivity)).trans_eq (one_mul _),
        pow_le_one₀ (by norm_num) (by norm_num)⟩
    let u : Fin N → ℝ → ℝ := fun s x ↦ theta s * Real.exp (-lam s * x)
    have hu_pos : ∀ s x, 0 < u s x := fun s x ↦ mul_pos (htheta s) (Real.exp_pos _)
    have hu_upper : ∀ k ≤ K, ∀ s : Fin N, u s (xpt k) ≤ (2 : ℝ) ^ k + 1 / 8 := fun k hk s ↦ by
      have h1 := Finset.single_le_sum (fun r _ ↦ (hu_pos r (xpt k)).le) (Finset.mem_univ s)
      have h2 := (abs_sub_le_iff.mp (happrox (xpt k) (hxpt_mem k hk))).2
      rw [quarter_pow_rpow_neg_half k, evalSOE_apply] at h2; linarith
    have hexists_s : ∀ k ≤ K, ∃ s : Fin N, ((2 : ℝ) ^ k - 1 / 8) / N ≤ u s (xpt k) := fun k hk ↦ by
      have h1 := (abs_sub_le_iff.mp (happrox (xpt k) (hxpt_mem k hk))).1
      rw [quarter_pow_rpow_neg_half k, evalSOE_apply] at h1
      by_contra hlt; push Not at hlt
      have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hN1⟩, Finset.mem_univ _⟩ fun s _ ↦ hlt s
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hNpos.ne'] at hsum
      linarith
    have htwo_scale : ∀ {s : Fin N} {i j : ℕ}, 1 ≤ i → i < j → j ≤ K →
        ((2 : ℝ) ^ (i - 1) - 1 / 8) / N ≤ u s (xpt (i - 1)) →
        ((2 : ℝ) ^ j - 1 / 8) / N ≤ u s (xpt j) →
        ((2 : ℝ) ^ (j - i)) ^ 3 < 32 * (N : ℝ) ^ 4 := by
      intro s i j hi hij hjK hlow_i hlow_j
      have hup_i := hu_upper i (hij.le.trans hjK) s
      have h2i_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ i := by
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hi : 2 ^ 1 ≤ 2 ^ i)
      have h2i1_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (i - 1) := one_le_pow₀ (by norm_num)
      have h2j_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ j := by
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ 2 ≤ 2 ^ j)
      have h2ji_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (j - i) := by
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ 1 ≤ 2 ^ (j - i))
      have hlow_j_pos : 0 < ((2 : ℝ) ^ j - 1 / 8) / N := div_pos (by linarith) hNpos
      have hratio1 : 1 / (4 * (N : ℝ)) ≤ u s (xpt (i - 1)) / u s (xpt i) := by
        have hnum : (2 : ℝ) ^ i + 1 / 8 ≤ 4 * ((2 : ℝ) ^ (i - 1) - 1 / 8) := by
          have h2eq : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hi, pow_succ']
          linarith
        have hstep1 :
            1 / (4 * (N : ℝ)) ≤ ((2 : ℝ) ^ (i - 1) - 1 / 8) / N / ((2 : ℝ) ^ i + 1 / 8) := by
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        exact hstep1.trans (div_le_div₀ (hu_pos _ _).le hlow_i (hu_pos s (xpt i)) hup_i)
      have hratio2 : u s (xpt i) / u s (xpt j) ≤ 2 * (N : ℝ) / (2 : ℝ) ^ (j - i) := by
        have hstep1 := div_le_div₀ (by positivity) hup_i hlow_j_pos hlow_j
        have hstep2 : ((2 : ℝ) ^ i + 1 / 8) / (((2 : ℝ) ^ j - 1 / 8) / N) ≤
            2 * (N : ℝ) / (2 : ℝ) ^ (j - i) := by
          have h2j_eq : (2 : ℝ) ^ j = (2 : ℝ) ^ i * (2 : ℝ) ^ (j - i) := by
            rw [← pow_add, Nat.add_sub_cancel' hij.le]
          rw [div_div_eq_mul_div, div_le_div_iff₀ (by linarith) (by positivity), h2j_eq]
          have hAB : 2 * (2 : ℝ) ^ (j - i) ≤ (2 : ℝ) ^ i * (2 : ℝ) ^ (j - i) :=
            mul_le_mul_of_nonneg_right h2i_ge2 (by positivity)
          nlinarith
        exact hstep1.trans hstep2
      have hexp_lt : u s (xpt (i - 1)) / u s (xpt i) < (u s (xpt i) / u s (xpt j)) ^ 3 := by
        have hdiv1 : u s (xpt (i - 1)) / u s (xpt i) =
            Real.exp (-lam s * (xpt (i - 1) - xpt i)) := by
          simp only [u]; rw [mul_div_mul_left _ _ (htheta s).ne', ← Real.exp_sub]; congr 1; ring
        have hdiv2 : (u s (xpt i) / u s (xpt j)) ^ 3 =
            Real.exp (-lam s * (3 * (xpt i - xpt j))) := by
          simp only [u]
          rw [mul_div_mul_left _ _ (htheta s).ne', ← Real.exp_sub, ← Real.exp_nat_mul]
          congr 1; ring
        rw [hdiv1, hdiv2, Real.exp_lt_exp]
        have hdiff_i : xpt (i - 1) - xpt i = 3 * xpt i := by
          have hpow : xpt (i - 1) = 4 * xpt i := by
            simp only [xpt]; conv_rhs => rw [← Nat.sub_add_cancel hi, pow_succ']
            rw [← mul_assoc]; norm_num
          linarith
        nlinarith [hlam s, hxpt_pos j]
      have hpow_lt : 1 / (4 * (N : ℝ)) < (2 * (N : ℝ) / (2 : ℝ) ^ (j - i)) ^ 3 :=
        hratio1.trans_lt (hexp_lt.trans_le
          (pow_le_pow_left₀ (div_nonneg (hu_pos _ _).le (hu_pos _ _).le) hratio2 3))
      rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hpow_lt; nlinarith
    let m : ℕ := natLog2Ceil (((N : ℝ) + 1) ^ 3) + 1
    have hm2 : 2 ≤ m := by
      have hc : Nat.ceil (((N : ℝ) + 1) ^ 3) = (N + 1) ^ 3 := by
        rw [show (((N : ℝ) + 1) ^ 3) = (((N + 1) ^ 3 : ℕ) : ℝ) by push_cast; rfl, Nat.ceil_natCast]
      have h8 : 2 ^ 3 ≤ (N + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hpos : 0 < natLog2Ceil (((N : ℝ) + 1) ^ 3) := by
        rw [natLog2Ceil, hc]; exact Nat.clog_pos one_lt_two (by omega)
      omega
    have hm1 : 1 ≤ m := by omega
    have hm_pow : 32 * (N : ℝ) ^ 4 ≤ ((2 : ℝ) ^ (m - 1)) ^ 3 := by
      have h1 : ((N : ℝ) + 1) ^ 3 ≤ (2 : ℝ) ^ (m - 1) := by
        simpa [m] using le_two_pow_natLog2Ceil
      have h32 : (32 : ℝ) ≤ ((N : ℝ) + 1) ^ 5 :=
        (by norm_num : (32 : ℝ) = 2 ^ 5).trans_le (pow_le_pow_left₀ (by norm_num) (by linarith) 5)
      have hN4 : (N : ℝ) ^ 4 ≤ ((N : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      exact ((mul_le_mul h32 hN4 (by positivity) (by positivity)).trans_eq (by ring)).trans
        (pow_le_pow_left₀ (by positivity) h1 3)
    let R : ℕ := (K - 1) / m + 1
    have hk_mem : ∀ r : Fin R, 1 + (r : ℕ) * m ≤ K := fun r ↦ by
      have hmul := Nat.mul_le_mul_right m (Nat.lt_succ_iff.mp r.isLt)
      have hdiv := Nat.div_mul_le_self (K - 1) m
      omega
    choose s_of hs_of using fun r : Fin R ↦ hexists_s (1 + (r : ℕ) * m) (hk_mem r)
    have hpair : ∀ r₁ r₂ : Fin R, (r₁ : ℕ) < (r₂ : ℕ) → s_of r₁ ≠ s_of r₂ := by
      intro r₁ r₂ hlt heq
      set p := (r₁ : ℕ) * m; set q := (r₂ : ℕ) * m
      have hmul : p + m ≤ q := by simpa [p, q, add_mul, one_mul] using Nat.mul_le_mul_right m hlt
      have hij : (1 + p) + 1 < 1 + q := by omega
      have h2sub : ((2 : ℝ) ^ (m - 1)) ^ 3 ≤ ((2 : ℝ) ^ ((1 + q) - ((1 + p) + 1))) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)) 3
      have hlt_pow :=
        htwo_scale (by omega) hij (hk_mem r₂) (by simpa [p] using hs_of r₁) (heq ▸ hs_of r₂)
      linarith
    have hs_inj : Function.Injective s_of := fun r₁ r₂ heq ↦ by
      by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact hpair r₁ r₂ hlt heq
      · exact hpair r₂ r₁ hlt heq.symm
    have hlt1 : K - 1 < R * m := by
      simpa [R, Nat.mul_comm] using Nat.lt_mul_div_succ (K - 1) (by omega : 0 < m)
    have hRN : R ≤ N := by simpa using Fintype.card_le_of_injective s_of hs_inj
    have hK_lt_Nm : K - 1 < N * m := hlt1.trans_le (Nat.mul_le_mul_right m hRN)
    have hm_le : (m : ℝ) ≤ 5 * Real.log ((N : ℝ) + 1) / Real.log 2 := by
      have hceil := natLog2Ceil_natCast_pow_three_le N hN1
      have h1 : 1 ≤ Real.log ((N : ℝ) + 1) / Real.log 2 := (one_le_div hlog2).mpr hlogN1
      have hm_nat : (m : ℝ) = (natLog2Ceil (((N : ℝ) + 1) ^ 3) : ℝ) + 1 := by push_cast [m]; rfl
      rw [show 5 * Real.log ((N : ℝ) + 1) / Real.log 2 =
        3 * Real.log ((N : ℝ) + 1) / Real.log 2 + 2 * (Real.log ((N : ℝ) + 1) / Real.log 2) by ring]
      linarith
    have hK_lt_real : Real.log (1 / Δx) / (3 * Real.log 4) ≤ (K : ℝ) - 1 := by
      have hK_gt := Nat.sub_one_lt_floor (Real.log (1 / Δx) / Real.log 4)
      have hthird : 1 ≤ Real.log (1 / Δx) / (3 * Real.log 4) :=
        (one_le_div (by positivity)).mpr hlog64
      have hdiff : Real.log (1 / Δx) / Real.log 4 - Real.log (1 / Δx) / (3 * Real.log 4) =
          2 * (Real.log (1 / Δx) / (3 * Real.log 4)) := by field_simp [hlog4.ne']; ring
      linarith
    have hK_Nm_real : (K : ℝ) - 1 < (N : ℝ) * (m : ℝ) := by
      have h : ((K - 1 : ℕ) : ℝ) < (N : ℝ) * (m : ℝ) := by exact_mod_cast hK_lt_Nm
      rwa [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one] at h
    have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    calc Real.log (1 / Δx)
        = (3 * Real.log 4) * (Real.log (1 / Δx) / (3 * Real.log 4)) := by field_simp [hlog4.ne']
      _ ≤ (3 * Real.log 4) * ((N : ℝ) * (m : ℝ)) := by gcongr; linarith
      _ ≤ (3 * (2 * Real.log 2)) * ((N : ℝ) * (5 * Real.log ((N : ℝ) + 1) / Real.log 2)) := by
          rw [hlog4_eq]; gcongr
      _ = 30 * (N : ℝ) * Real.log ((N : ℝ) + 1) := by field_simp [hlog2.ne']; ring

/-- Divergence `N → ∞` as `Δx → 0⁺` for positive sum-of-exponentials approximations to
`x ^ (-1 / 2)` within `1 / 8` on `[Δx, 1]`. -/
theorem exists_lt_card_of_sumOfExponentials (M : ℕ) :
    ∃ δ > (0 : ℝ), ∀ {Δx : ℝ}, 0 < Δx → Δx < δ →
      ∀ {N : ℕ} {lam theta : Fin N → ℝ},
        (∀ s, 0 < lam s) → (∀ s, 0 < theta s) →
        (∀ x ∈ Set.Icc Δx 1, |x ^ (-(1 / 2 : ℝ)) - evalSOE lam theta x| ≤ 1 / 8) →
        M < N := by
  let B : ℝ := 30 * (M : ℝ) * Real.log ((M : ℝ) + 1)
  refine ⟨min 1 (Real.exp (-B)), lt_min zero_lt_one (Real.exp_pos _),
    fun {Δx} hΔx0 hΔx_lt {N} lam theta hlam htheta happrox ↦ ?_⟩
  have hB_lt : B < Real.log (1 / Δx) := by
    rw [Real.lt_log_iff_exp_lt (one_div_pos.mpr hΔx0), one_div,
      lt_inv_comm₀ (Real.exp_pos _) hΔx0, ← Real.exp_neg]
    exact hΔx_lt.trans_le (min_le_right _ _)
  have hlow := log_inv_le_card_mul_log_of_sumOfExponentials hΔx0
    (hΔx_lt.trans_le (min_le_left _ _)).le hlam htheta happrox
  by_contra hle; push Not at hle
  have hleR : (N : ℝ) ≤ M := Nat.cast_le.mpr hle
  have hlog_le :=
    Real.log_le_log (by positivity : (0 : ℝ) < N + 1) (by linarith : (N : ℝ) + 1 ≤ M + 1)
  have hlogN_nn := Real.log_nonneg (by linarith : (1 : ℝ) ≤ N + 1)
  have hmono : 30 * (N : ℝ) * Real.log ((N : ℝ) + 1) ≤ B := by dsimp only [B]; gcongr
  linarith
end LowerBounds
end Approximation

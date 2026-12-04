module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Approximation of the Exponential Function

This module constructs explicit rational Taylor polynomial approximations of the real exponential
function `Real.exp` on bounded intervals `[0, B]` and `[-B, B]` with the optimal asymptotic
degree `g = Θ(max(log (1 / ε) / log (log (1 / ε) / B), B))` of Aggarwal and Alman [AA22],
proved entirely under standard Lean axioms.

## Main definitions

* `PaperLib.NumericalAnalysis.expTaylorPoly`: the degree-`< g` rational Taylor polynomial
  `∑ m ∈ Finset.range g, (1 / m!) X ^ m : Polynomial ℚ`.
* `PaperLib.NumericalAnalysis.expApproxScale`: the Aggarwal–Alman degree scale
  `max (Real.log (1 / ε) / Real.log (Real.log (1 / ε) / B)) B`.
* `PaperLib.NumericalAnalysis.expApproxOptScale`: the regularized degree scale
  `max (Real.log (1 / ε) / max 1 (Real.log (Real.log (1 / ε) / B))) B`.

## Main results

* `PaperLib.NumericalAnalysis.abs_exp_sub_aeval_expTaylorPoly_le`: uniform Taylor remainder bound
  `|Real.exp x - aeval x (expTaylorPoly g)| ≤ 2 * |x| ^ g / g!` for `2 * |x| ≤ g + 1`.
* `PaperLib.NumericalAnalysis.expTaylorPoly_coeff_den_le`: every coefficient denominator of
  `expTaylorPoly g` divides `m!` and is bounded by `g ^ g` (hence has `O(g log g)` bits).
* `PaperLib.NumericalAnalysis.exists_exp_poly_approx`: existence of a rational polynomial `P` of
  degree `g = Θ(expApproxScale B ε)` with `|aeval x P - Real.exp x| < ε` for all `x ∈ [0, B]`.
* `PaperLib.NumericalAnalysis.exists_exp_poly_approx_symm`: the symmetric version on `[-B, B]`.

## References

* A. Aggarwal and J. Alman, *Optimal-degree polynomial approximations for exponentials and
  Gaussian kernel density estimation*, Proceedings of the 37th Computational Complexity
  Conference (CCC 2022), pp. 1–23, 2022.
-/

public section

namespace PaperLib.NumericalAnalysis

open Polynomial Finset

/-- The `g`-term rational Taylor polynomial `∑_{m=0}^{g-1} (1 / m!) X^m` approximating `exp`. -/
noncomputable def expTaylorPoly (g : ℕ) : Polynomial ℚ :=
  ∑ m ∈ Finset.range g, Polynomial.C ((m.factorial : ℚ)⁻¹) * Polynomial.X ^ m

/-- The Aggarwal–Alman exponential approximation degree scale
`max (log (1 / ε) / log (log (1 / ε) / B)) B`. -/
noncomputable def expApproxScale (B ε : ℝ) : ℝ :=
  max (Real.log (1 / ε) / Real.log (Real.log (1 / ε) / B)) B

/-- Regularized Aggarwal–Alman degree scale avoiding the small-positive pole near
`log (1 / ε) = B`. -/
noncomputable def expApproxOptScale (B ε : ℝ) : ℝ :=
  max (Real.log (1 / ε) / max 1 (Real.log (Real.log (1 / ε) / B))) B

/-- Characterization of `expApproxOptScale`. -/
theorem expApproxOptScale_eq (B ε : ℝ) :
    expApproxOptScale B ε =
      max (Real.log (1 / ε) / max 1 (Real.log (Real.log (1 / ε) / B))) B := by rfl

/-- Evaluating `expTaylorPoly g` in `ℝ` gives the `g`-term Taylor sum of `Real.exp`. -/
theorem aeval_expTaylorPoly (g : ℕ) (x : ℝ) :
    Polynomial.aeval x (expTaylorPoly g) =
      ∑ m ∈ Finset.range g, x ^ m / (m.factorial : ℝ) := by
  simp only [expTaylorPoly, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
    eq_ratCast, Rat.cast_inv, Rat.cast_natCast, inv_mul_eq_div]

/-- Coefficient `m` of `expTaylorPoly g` is `(m!)⁻¹` for `m < g` and `0` otherwise. -/
theorem coeff_expTaylorPoly (g m : ℕ) :
    (expTaylorPoly g).coeff m = if m < g then (m.factorial : ℚ)⁻¹ else 0 := by
  simp only [expTaylorPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range g) m]
  simp only [Finset.mem_range]

/-- `expTaylorPoly 0 = 0`. -/
@[simp] theorem expTaylorPoly_zero : expTaylorPoly 0 = 0 := by
  simp [expTaylorPoly]

/-- `expTaylorPoly 1 = 1`. -/
@[simp] theorem expTaylorPoly_one : expTaylorPoly 1 = 1 := by
  simp [expTaylorPoly]

/-- The degree of `expTaylorPoly (g + 1)` is `g`. -/
@[simp] theorem natDegree_expTaylorPoly_succ (g : ℕ) :
    (expTaylorPoly (g + 1)).natDegree = g := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_sum_le_of_forall_le (Finset.range (g + 1)) _ fun m hm => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  · rw [coeff_expTaylorPoly, ite_eq_left (Nat.lt_succ_self g)]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero g))

/-- Coefficient denominators of `expTaylorPoly g` are bounded by `g ^ g` for `g ≥ 1`. -/
theorem expTaylorPoly_coeff_den_le {g m : ℕ} :
    ((expTaylorPoly g).coeff m).den ≤ g ^ g := by
  rw [coeff_expTaylorPoly]
  split_ifs with h
  · have h1 : ((m.factorial : ℚ)⁻¹).den ≤ m.factorial := by
      have hinv : (m.factorial : ℚ)⁻¹ = Rat.divInt 1 m.factorial := by
        simp [Rat.divInt_eq_div]
      rw [hinv]
      exact Nat.le_of_dvd (Nat.factorial_pos m)
        (Int.natCast_dvd_natCast.mp (Rat.den_dvd 1 m.factorial))
    calc ((m.factorial : ℚ)⁻¹).den ≤ m.factorial := h1
      _ ≤ m ^ m := Nat.factorial_le_pow m
      _ ≤ g ^ m := Nat.pow_le_pow_left h.le m
      _ ≤ g ^ g := Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by omega)) h.le
  · simp only [Rat.den_zero]
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    · exact Nat.one_le_pow g g (Nat.pos_of_ne_zero hg)

/-- Coefficient numerator of `expTaylorPoly g` has absolute value at most `1`. -/
theorem expTaylorPoly_coeff_num_abs_le (g m : ℕ) :
    |((expTaylorPoly g).coeff m).num| ≤ 1 := by
  rw [coeff_expTaylorPoly]
  split_ifs with h
  · have hq : (m.factorial : ℚ)⁻¹ = Rat.divInt 1 m.factorial := by
      simp [Rat.divInt_eq_div]
    rw [hq]
    have hdvd : (Rat.divInt 1 m.factorial).num ∣ 1 :=
      Rat.num_dvd 1 (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero m))
    have hle : ((Rat.divInt 1 m.factorial).num).natAbs ≤ 1 :=
      Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hdvd)
    rw [← Int.natCast_natAbs]
    exact_mod_cast hle
  · simp

/-- Uniform Taylor remainder bound for `expTaylorPoly g` on `[-B, B]` when `2 * |x| ≤ g + 1`. -/
theorem abs_exp_sub_aeval_expTaylorPoly_le {g : ℕ} {x : ℝ} (hx : 2 * |x| ≤ (g : ℝ) + 1) :
    |Real.exp x - Polynomial.aeval x (expTaylorPoly g)| ≤
      |x| ^ g / (g.factorial : ℝ) * 2 := by
  have hnorm : ‖(x : ℂ)‖ / (g.succ : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast [Nat.succ_eq_add_one]
    linarith
  have hC := Complex.exp_bound' hnorm
  rw [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_exp] at hC
  have hsum : (∑ m ∈ Finset.range g, (x : ℂ) ^ m / (m.factorial : ℂ)) =
      ((Polynomial.aeval x (expTaylorPoly g) : ℝ) : ℂ) := by
    rw [aeval_expTaylorPoly]
    push_cast
    rfl
  rw [hsum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hC
  exact hC

/-- Elementary factorial lower bound `(g : ℝ) ^ g ≤ Real.exp g * g!` via the Taylor sum of
`Real.exp g`. -/
theorem pow_le_exp_mul_factorial (g : ℕ) :
    (g : ℝ) ^ g ≤ Real.exp (g : ℝ) * (g.factorial : ℝ) := by
  have h1 : (g : ℝ) ^ g / (g.factorial : ℝ) ≤
      ∑ m ∈ Finset.range (g + 1), (g : ℝ) ^ m / (m.factorial : ℝ) :=
    Finset.single_le_sum (f := fun m => (g : ℝ) ^ m / (m.factorial : ℝ))
      (fun m _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self g))
  have h2 := h1.trans (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg g) (g + 1))
  rwa [div_le_iff₀ (by positivity)] at h2

/-- Quotient bound `B ^ g / g! ≤ (e * B / g) ^ g` for `B ≥ 0` and `g ≥ 1`. -/
theorem pow_div_factorial_le_exp_mul_div_pow {B : ℝ} (hB : 0 ≤ B) {g : ℕ} (hg : 1 ≤ g) :
    B ^ g / (g.factorial : ℝ) ≤ (Real.exp 1 * B / (g : ℝ)) ^ g := by
  have hgpos : (0 : ℝ) < g := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hfac : (g : ℝ) ^ g ≤ Real.exp (g : ℝ) * (g.factorial : ℝ) := pow_le_exp_mul_factorial g
  have hfac_pos : (0 : ℝ) < g.factorial := Nat.cast_pos.mpr (Nat.factorial_pos g)
  rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one, div_le_div_iff₀ hfac_pos (by positivity)]
  calc B ^ g * (g : ℝ) ^ g
      ≤ B ^ g * (Real.exp (g : ℝ) * (g.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = Real.exp (g : ℝ) * B ^ g * (g.factorial : ℝ) := by ring

/-- The regularized scale `expApproxOptScale B ε` is always bounded above by
`expApproxScale B ε` for `B > 1` and `ε ∈ (0, 0.1)`. -/
theorem expApproxOptScale_le_expApproxScale {B ε : ℝ} (hB : 1 < B) (hε0 : 0 < ε)
    (hε1 : ε < 1 / 10) : expApproxOptScale B ε ≤ expApproxScale B ε := by
  unfold expApproxOptScale expApproxScale
  refine max_le ?_ (le_max_right _ _)
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  by_cases hL : Real.log (1 / ε) / B ≤ 1
  · have hlogL : Real.log (Real.log (1 / ε) / B) ≤ 0 :=
      Real.log_nonpos (by positivity) hL
    have hmax : max 1 (Real.log (Real.log (1 / ε) / B)) = 1 := max_eq_left (by linarith)
    rw [hmax, div_one]
    have hleB : Real.log (1 / ε) ≤ B := (div_le_one (by linarith)).mp hL
    exact hleB.trans (le_max_right _ _)
  · push Not at hL
    have hlogL_pos : 0 < Real.log (Real.log (1 / ε) / B) := Real.log_pos hL
    by_cases h1 : 1 ≤ Real.log (Real.log (1 / ε) / B)
    · rw [max_eq_right h1]
      exact le_max_left _ _
    · push Not at h1
      rw [max_eq_left h1.le, div_one]
      have : Real.log (1 / ε) ≤ Real.log (1 / ε) / Real.log (Real.log (1 / ε) / B) :=
        (le_div_iff₀ hlogL_pos).mpr (by nlinarith)
      exact this.trans (le_max_left _ _)

/-- Core quantitative bound: if `g ≥ 4 * e² * expApproxOptScale B ε`, then `expTaylorPoly (g + 1)`
approximates `Real.exp` within `< ε` uniformly on `[-B, B]`. -/
theorem abs_exp_sub_aeval_expTaylorPoly_lt_of_ge {B ε : ℝ} (hB : 1 < B) (hε0 : 0 < ε)
    (hε1 : ε < 1 / 10) {g : ℕ} (hg : 4 * Real.exp 2 * expApproxOptScale B ε ≤ (g : ℝ)) :
    ∀ x : ℝ, |x| ≤ B → |Real.exp x - Polynomial.aeval x (expTaylorPoly (g + 1))| < ε := by
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he1_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hscale_ge_B : B ≤ expApproxOptScale B ε := le_max_right _ _
  have hgB : 4 * Real.exp 2 * B ≤ (g : ℝ) :=
    (mul_le_mul_of_nonneg_left hscale_ge_B (by positivity)).trans hg
  have hg1 : 1 ≤ g := by
    have : (1 : ℝ) < (g : ℝ) := by nlinarith [he2]
    exact_mod_cast this.le
  have hg_succ : 4 * Real.exp 2 * expApproxOptScale B ε ≤ ((g + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  intro x hx
  have hx_bound : 2 * |x| ≤ ((g + 1 : ℕ) : ℝ) + 1 := by
    have he2_ge1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    push_cast; nlinarith
  have hstep1 := (abs_exp_sub_aeval_expTaylorPoly_le hx_bound).trans
    (mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx (g + 1))
        (by positivity)).trans
        (pow_div_factorial_le_exp_mul_div_pow (by linarith) (by omega))) (by norm_num))
  -- Simplify `(e * B / (g + 1)) ^ (g + 1) * 2 < ε`
  suffices hpow : (Real.exp 1 * B / ((g + 1 : ℕ) : ℝ)) ^ (g + 1) * 2 < ε by
    exact hstep1.trans_lt hpow
  set N : ℕ := g + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_ge : 4 * Real.exp 2 * expApproxOptScale B ε ≤ (N : ℝ) := hg_succ
  have hN_ge_B : 4 * Real.exp 2 * B ≤ (N : ℝ) :=
    (mul_le_mul_of_nonneg_left hscale_ge_B (by positivity)).trans hN_ge
  set L : ℝ := Real.log (1 / ε) / B
  have hL_pos : 0 < L := by positivity
  by_cases hL : L ≤ Real.exp 2
  · -- Case 1: `log (1 / ε) ≤ e² * B`, so `N ≥ 4 * e² * B` gives `e * B / N ≤ e⁻²`.
    have hlog_le : Real.log (1 / ε) ≤ Real.exp 2 * B := (div_le_iff₀ (by linarith)).mp hL
    have hratio : Real.exp 1 * B / (N : ℝ) ≤ Real.exp (-2) := by
      rw [div_le_iff₀ hN_pos, Real.exp_neg]
      have hmul : Real.exp 1 * B * Real.exp 2 ≤ 4 * Real.exp 2 * B := by
        nlinarith [he1_lt, Real.exp_pos (2 : ℝ)]
      have hdiv : Real.exp 1 * B ≤ (Real.exp 2)⁻¹ * (4 * Real.exp 2 * B) := by
        rw [inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 2)]
        linarith
      exact hdiv.trans (mul_le_mul_of_nonneg_left hN_ge_B (by positivity))
    have hpow_le : (Real.exp 1 * B / (N : ℝ)) ^ N ≤ Real.exp (-2 * (N : ℝ)) := by
      calc (Real.exp 1 * B / (N : ℝ)) ^ N
          ≤ (Real.exp (-2)) ^ N := pow_le_pow_left₀ (by positivity) hratio N
        _ = Real.exp ((N : ℝ) * (-2)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-2 * (N : ℝ)) := by ring_nf
    have hexp_le : Real.exp (-2 * (N : ℝ)) ≤ ε ^ 2 := by
      have harg : -2 * (N : ℝ) ≤ Real.log (ε ^ 2) := by
        rw [Real.log_pow]
        have h2 : -(Real.log ε) ≤ Real.exp 2 * B := by
          rw [Real.log_div one_ne_zero hε0.ne', Real.log_one, zero_sub] at hlog_le
          exact hlog_le
        push_cast
        nlinarith [he2]
      calc Real.exp (-2 * (N : ℝ)) ≤ Real.exp (Real.log (ε ^ 2)) :=
            Real.exp_le_exp.mpr harg
        _ = ε ^ 2 := Real.exp_log (by positivity)
    have hlt : ε ^ 2 * 2 < ε := by nlinarith
    exact (mul_le_mul_of_nonneg_right (hpow_le.trans hexp_le) (by norm_num)).trans_lt hlt
  · -- Case 2: `L > e²`, so `log L > 2` and `N ≥ 4 * e² * B * L / log L`.
    push Not at hL
    have hlogL_gt : 2 < Real.log L := by
      have := Real.log_lt_log (Real.exp_pos 2) hL
      rwa [Real.log_exp] at this
    have hlogL_pos : 0 < Real.log L := by linarith
    have hscale_L : Real.log (1 / ε) / Real.log L ≤ expApproxOptScale B ε := by
      unfold expApproxOptScale
      rw [max_eq_right (by linarith : (1 : ℝ) ≤ Real.log L)]
      exact le_max_left _ _
    have hN_L : 4 * Real.exp 2 * (Real.log (1 / ε) / Real.log L) ≤ (N : ℝ) :=
      (mul_le_mul_of_nonneg_left hscale_L (by positivity)).trans hN_ge
    have hsqrt_le : Real.sqrt L ≤ (N : ℝ) / (Real.exp 1 * B) := by
      have hlog_sqrt : Real.log (Real.sqrt L) < Real.sqrt L := by
        have hpos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
        linarith [Real.log_le_sub_one_of_pos hpos]
      have hlogL_eq : Real.log L = 2 * Real.log (Real.sqrt L) := by
        rw [Real.log_sqrt hL_pos.le]; ring
      have hlogL_lt : Real.log L < 2 * Real.sqrt L := by linarith
      rw [le_div_iff₀ (by positivity)]
      have hBL : B * L = Real.log (1 / ε) := mul_div_cancel₀ _ (by linarith)
      have h1 : Real.sqrt L * (Real.exp 1 * B) * Real.log L <
          2 * L * (Real.exp 1 * B) := by
        have hsq : Real.sqrt L * (2 * Real.sqrt L) = 2 * L := by
          rw [← mul_assoc, mul_comm (Real.sqrt L) 2, mul_assoc, Real.mul_self_sqrt hL_pos.le]
        have hmul := mul_lt_mul_of_pos_left hlogL_lt
          (show 0 < Real.sqrt L * (Real.exp 1 * B) by positivity)
        have hring : Real.sqrt L * (Real.exp 1 * B) * (2 * Real.sqrt L) =
            Real.sqrt L * (2 * Real.sqrt L) * (Real.exp 1 * B) := by ring
        rw [hring, hsq] at hmul
        exact hmul
      have h2 : 2 * L * (Real.exp 1 * B) ≤ 4 * Real.exp 2 * Real.log (1 / ε) := by
        rw [← hBL]
        have hBL_nn : 0 ≤ B * L := by positivity
        have hcoeff : 2 * Real.exp 1 ≤ 4 * Real.exp 2 := by nlinarith [he1, he2]
        nlinarith
      have h4 : 4 * Real.exp 2 * Real.log (1 / ε) ≤ (N : ℝ) * Real.log L := by
        have hmul := mul_le_mul_of_nonneg_right hN_L hlogL_pos.le
        rwa [mul_assoc, div_mul_cancel₀ _ hlogL_pos.ne'] at hmul
      have h3 : Real.sqrt L * (Real.exp 1 * B) * Real.log L ≤ (N : ℝ) * Real.log L := by
        linarith
      exact le_of_mul_le_mul_right h3 hlogL_pos
    have hlog_ratio : (1 / 2 : ℝ) * Real.log L ≤ Real.log ((N : ℝ) / (Real.exp 1 * B)) := by
      have h1 : Real.log (Real.sqrt L) ≤ Real.log ((N : ℝ) / (Real.exp 1 * B)) :=
        Real.log_le_log (Real.sqrt_pos.mpr hL_pos) hsqrt_le
      have h2 : Real.log L = 2 * Real.log (Real.sqrt L) := by
        rw [Real.log_sqrt hL_pos.le]; ring
      linarith
    have hprod_ge : 2 * Real.log (1 / ε) ≤ (N : ℝ) * Real.log ((N : ℝ) / (Real.exp 1 * B)) := by
      have h1 : 4 * Real.exp 2 * Real.log (1 / ε) ≤ (N : ℝ) * Real.log L := by
        have := (mul_le_mul_of_nonneg_right hN_L hlogL_pos.le)
        rwa [mul_assoc, div_mul_cancel₀ _ hlogL_pos.ne'] at this
      have h2 : (1 / 2 : ℝ) * ((N : ℝ) * Real.log L) ≤
          (N : ℝ) * Real.log ((N : ℝ) / (Real.exp 1 * B)) := by
        have := mul_le_mul_of_nonneg_left hlog_ratio hN_pos.le
        linarith
      have h3 : 2 * Real.exp 2 * Real.log (1 / ε) ≤ (1 / 2 : ℝ) * ((N : ℝ) * Real.log L) := by
        linarith
      have h4 : 2 * Real.log (1 / ε) ≤ 2 * Real.exp 2 * Real.log (1 / ε) := by
        have he2_ge1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
        nlinarith
      linarith
    have hpow_eq : (Real.exp 1 * B / (N : ℝ)) ^ N =
        Real.exp (-(N : ℝ) * Real.log ((N : ℝ) / (Real.exp 1 * B))) := by
      have hpos : 0 < Real.exp 1 * B / (N : ℝ) := by positivity
      rw [← Real.exp_log (pow_pos hpos N), Real.log_pow, ← inv_div, Real.log_inv]
      ring_nf
    have hpow_le : (Real.exp 1 * B / (N : ℝ)) ^ N ≤ ε ^ 2 := by
      rw [hpow_eq]
      have harg : -(N : ℝ) * Real.log ((N : ℝ) / (Real.exp 1 * B)) ≤ Real.log (ε ^ 2) := by
        rw [Real.log_pow]
        have h1 : Real.log (1 / ε) = -Real.log ε := by
          rw [Real.log_div one_ne_zero hε0.ne', Real.log_one, zero_sub]
        linarith
      calc Real.exp (-(N : ℝ) * Real.log ((N : ℝ) / (Real.exp 1 * B)))
          ≤ Real.exp (Real.log (ε ^ 2)) := Real.exp_le_exp.mpr harg
        _ = ε ^ 2 := Real.exp_log (by positivity)
    have hlt : ε ^ 2 * 2 < ε := by nlinarith
    exact (mul_le_mul_of_nonneg_right hpow_le (by norm_num)).trans_lt hlt

/-- **Aggarwal–Alman Exponential Polynomial Approximation on `[0, B]`** [AA22]:
For `B > 1` and `ε ∈ (0, 0.1)`, there exists a rational polynomial `P : Polynomial ℚ` of degree
`g = Θ(expApproxScale B ε)` whose coefficients have numerator `|num| ≤ 1` and denominator `≤ g ^ g`,
such that `|aeval x P - Real.exp x| < ε` for all `x ∈ [0, B]`. -/
theorem exists_exp_poly_approx {B ε : ℝ} (hB : 1 < B) (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ∃ (g : ℕ) (P : Polynomial ℚ),
      P.natDegree = g ∧
      expApproxScale B ε ≤ (g : ℝ) ∧
      (g : ℝ) ≤ 4 * Real.exp 2 * expApproxScale B ε + 1 ∧
      (∀ m : ℕ, |(P.coeff m).num| ≤ 1 ∧ (P.coeff m).den ≤ (g + 1) ^ (g + 1)) ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ B → |Polynomial.aeval x P - Real.exp x| < ε := by
  let g : ℕ := ⌈4 * Real.exp 2 * expApproxScale B ε⌉₊
  have hg_ge : 4 * Real.exp 2 * expApproxScale B ε ≤ (g : ℝ) := Nat.le_ceil _
  have hg_opt : 4 * Real.exp 2 * expApproxOptScale B ε ≤ (g : ℝ) :=
    (mul_le_mul_of_nonneg_left (expApproxOptScale_le_expApproxScale hB hε0 hε1)
      (by positivity)).trans hg_ge
  have hscale_pos : 0 ≤ expApproxScale B ε := (by linarith : (0 : ℝ) ≤ B).trans (le_max_right _ _)
  have hg_le : (g : ℝ) ≤ 4 * Real.exp 2 * expApproxScale B ε + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hscale_le_g : expApproxScale B ε ≤ (g : ℝ) := by
    have he2 : (1 : ℝ) ≤ 4 * Real.exp 2 := by
      have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      linarith
    nlinarith
  refine ⟨g, expTaylorPoly (g + 1), natDegree_expTaylorPoly_succ g, hscale_le_g, hg_le,
    fun m => ⟨expTaylorPoly_coeff_num_abs_le (g + 1) m, expTaylorPoly_coeff_den_le⟩,
    fun x hx0 hxB => ?_⟩
  rw [abs_sub_comm]
  exact abs_exp_sub_aeval_expTaylorPoly_lt_of_ge hB hε0 hε1 hg_opt x
    (by rw [abs_of_nonneg hx0]; exact hxB)

/-- **Symmetric Aggarwal–Alman Exponential Polynomial Approximation on `[-B, B]`**:
same rational polynomial approximation on the symmetric interval `[-B, B]`, with optimal
regularized degree `g = Θ(expApproxOptScale B ε)`. -/
theorem exists_exp_poly_approx_symm {B ε : ℝ} (hB : 1 < B) (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ∃ (g : ℕ) (P : Polynomial ℚ),
      P.natDegree = g ∧
      expApproxOptScale B ε ≤ (g : ℝ) ∧
      (g : ℝ) ≤ 4 * Real.exp 2 * expApproxOptScale B ε + 1 ∧
      (∀ m : ℕ, |(P.coeff m).num| ≤ 1 ∧ (P.coeff m).den ≤ (g + 1) ^ (g + 1)) ∧
      ∀ x : ℝ, |x| ≤ B → |Polynomial.aeval x P - Real.exp x| < ε := by
  let g : ℕ := ⌈4 * Real.exp 2 * expApproxOptScale B ε⌉₊
  have hg_ge : 4 * Real.exp 2 * expApproxOptScale B ε ≤ (g : ℝ) := Nat.le_ceil _
  have hscale_pos : 0 ≤ expApproxOptScale B ε :=
    (by linarith : (0 : ℝ) ≤ B).trans (le_max_right _ _)
  have hg_le : (g : ℝ) ≤ 4 * Real.exp 2 * expApproxOptScale B ε + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hscale_le_g : expApproxOptScale B ε ≤ (g : ℝ) := by
    have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    nlinarith
  refine ⟨g, expTaylorPoly (g + 1), natDegree_expTaylorPoly_succ g, hscale_le_g, hg_le,
    fun m => ⟨expTaylorPoly_coeff_num_abs_le (g + 1) m, expTaylorPoly_coeff_den_le⟩,
    fun x hx => ?_⟩
  rw [abs_sub_comm]
  exact abs_exp_sub_aeval_expTaylorPoly_lt_of_ge hB hε0 hε1 hg_ge x hx

-- Non-vacuity and sharpness examples (private to keep public API clean)
example : (expTaylorPoly 3).natDegree = 2 := natDegree_expTaylorPoly_succ 2

example : ∃ (g : ℕ) (P : Polynomial ℚ), P.natDegree = g ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ 2 → |Polynomial.aeval x P - Real.exp x| < 1 / 20 := by
  obtain ⟨g, P, hdeg, -, -, -, happrox⟩ :=
    exists_exp_poly_approx (B := 2) (ε := 1 / 20) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨g, P, hdeg, happrox⟩

end PaperLib.NumericalAnalysis

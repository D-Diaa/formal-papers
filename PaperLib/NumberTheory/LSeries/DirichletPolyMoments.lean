/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.LSeries.LittlewoodArgIntegral

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import PaperLib.NumberTheory.Analytic.DirichletMoment
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ZetaMoments.CosineDiagonal
import TauCeti.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.SumPrimePow

/-!
# Dirichlet Polynomial Moments for Selberg's Formula

This module develops the uniform high-moment bounds for the Dirichlet and cosine polynomials
appearing in Selberg's explicit approximation to `Complex.selbergS1` in
`namespace PaperLib.LSeries`:

1. **Selberg cutoff weight `selbergLambdaWeight` and prime-power cosine polynomial
   `selbergRawPoly`**: unit-interval bounds and continuity.
2. **Critical-line Taylor Dirichlet polynomials `selbergTaylorDirichletPoly`**: pointwise Taylor
   domination on horizontal strips `σ ≥ 1/2` (`norm_sum_selbergLambdaWeight_div_cpow_le`) and
   uniform `2q`-th moment bounds `O_q(T * (log x) ^ (2 * q))` across all Taylor indices `k : ℕ`
   (`exists_selbergTaylorDirichletPoly_moment_le`).
3. **Full smooth cosine approximant `selbergFullCosineApprox`**: cancellation of `[2, ⌊x⌋₊]` with
   `selbergRawPoly ⌊x⌋₊` via `integral_weight_rpow_add_tail_coeff` and `O_q(T / (log x) ^ (2 * q))`
   even-moment bound for the ramp and Euler-tail remainder
   (`exists_selbergFullCosineApprox_sub_raw_moment_le`).

## Main definitions

- `PaperLib.LSeries.selbergLambdaWeight`: smooth von Mangoldt cutoff on `[1, x^2]`.
- `PaperLib.LSeries.selbergRawPoly`: Selberg's raw prime-power cosine polynomial `P_N(t)`.
- `PaperLib.LSeries.selbergTaylorDirichletPoly`: `k`-th critical-line Taylor Dirichlet polynomial.
- `PaperLib.LSeries.selbergFullCosineApprox`: combined critical-strip + Euler-tail cosine sum.

## Main results

- `PaperLib.LSeries.norm_sum_selbergLambdaWeight_div_cpow_le`: horizontal Taylor domination.
- `PaperLib.LSeries.exists_selbergTaylorDirichletPoly_moment_le`: uniform `2q`-th moment bound.
- `PaperLib.LSeries.exists_selbergFullCosineApprox_sub_raw_moment_le`: ramp + tail `2q`-th moment.

## References

- A. Selberg, *Contributions to the theory of the Riemann zeta-function*, Arch. Math. Naturv. B
  **48** (1946), no. 5, 89–155, Lemmas 12–16 and Theorem 9.
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed. (rev. D. R. Heath-Brown),
  Oxford University Press, 1986, ISBN 978-0-19-853369-6, §14.22–14.24.
-/

public section

open ArithmeticFunction Complex Filter Finset MeasureTheory Real Set Topology
open scoped Interval

namespace PaperLib.LSeries

/-! ### 1. Selberg Cutoff Weight and Raw Cosine Polynomial -/

/-- Selberg's piecewise-logarithmic von Mangoldt cutoff weight `w_x(n)` on `[1, x^2]`. -/
@[expose] noncomputable def selbergLambdaWeight (x : ℝ) (n : ℕ) : ℝ :=
  if (n : ℝ) ≤ x then 1
  else if (n : ℝ) ≤ x ^ 2 then Real.log (x ^ 2 / (n : ℝ)) / Real.log x
  else 0

/-- Definitional unfolding of `selbergLambdaWeight`. -/
theorem selbergLambdaWeight_def (x : ℝ) (n : ℕ) :
    selbergLambdaWeight x n =
      if (n : ℝ) ≤ x then 1
      else if (n : ℝ) ≤ x ^ 2 then Real.log (x ^ 2 / (n : ℝ)) / Real.log x
      else 0 :=
  rfl

/-- For `(n : ℝ) ≤ x`, `selbergLambdaWeight x n = 1`. -/
theorem selbergLambdaWeight_of_le {x : ℝ} {n : ℕ} (hnx : (n : ℝ) ≤ x) :
    selbergLambdaWeight x n = 1 := by
  simp [selbergLambdaWeight, hnx]

/-- Non-negativity of `selbergLambdaWeight x n` for `1 < x` and `1 ≤ n`. -/
theorem selbergLambdaWeight_nonneg {x : ℝ} {n : ℕ} (hx : 1 < x) (hn : 1 ≤ n) :
    0 ≤ selbergLambdaWeight x n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlogx : 0 < Real.log x := Real.log_pos hx
  rw [selbergLambdaWeight_def]
  split_ifs with h1 h2
  · exact zero_le_one
  · exact div_nonneg (Real.log_nonneg ((one_le_div hn_pos).mpr h2)) hlogx.le
  · exact le_rfl

/-- Upper bound `selbergLambdaWeight x n ≤ 1` for `1 < x` and `1 ≤ n`. -/
theorem selbergLambdaWeight_le_one {x : ℝ} {n : ℕ} (hx : 1 < x) (hn : 1 ≤ n) :
    selbergLambdaWeight x n ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlogx : 0 < Real.log x := Real.log_pos hx
  rw [selbergLambdaWeight_def]
  split_ifs with h1 h2
  · exact le_rfl
  · push Not at h1
    rw [div_le_one hlogx]
    refine Real.log_le_log (div_pos (by positivity) hn_pos) ?_
    rw [div_le_iff₀ hn_pos]
    nlinarith
  · exact zero_le_one

/-- Selberg's raw prime-power cosine polynomial `P_N(t)`. -/
@[expose] noncomputable def selbergRawPoly (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N,
    ((1 / Real.pi) * ArithmeticFunction.vonMangoldt n /
      ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ))) *
      Real.cos (t * Real.log (n : ℝ))

/-- Definitional unfolding of `selbergRawPoly`. -/
theorem selbergRawPoly_def (N : ℕ) (t : ℝ) :
    selbergRawPoly N t =
      ∑ n ∈ Finset.Icc 2 N,
        ((1 / Real.pi) * ArithmeticFunction.vonMangoldt n /
          ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ))) *
          Real.cos (t * Real.log (n : ℝ)) :=
  rfl

/-- `selbergRawPoly N` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_selbergRawPoly (N : ℕ) : Continuous (selbergRawPoly N) := by
  unfold selbergRawPoly
  fun_prop

/-! ### 2. Shared Algebraic and Prime-Power Regrouping Helpers -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (a + b) ^ m ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := by
  rcases le_total a b with hab | hba
  · calc (a + b) ^ m ≤ (2 * b) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      _ = (2 : ℝ) ^ m * b ^ m := mul_pow 2 b m
      _ ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) :=
        mul_le_mul_of_nonneg_left (by linarith [pow_nonneg ha m]) (by positivity)
  · calc (a + b) ^ m ≤ (2 * a) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      _ = (2 : ℝ) ^ m * a ^ m := mul_pow 2 a m
      _ ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) :=
        mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hb m]) (by positivity)

private lemma continuous_natCast_cpow_neg_I_mul {n : ℕ} (hn : 0 < n) :
    Continuous fun t : ℝ ↦ (n : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have heq : (fun t : ℝ ↦ (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) =
      fun t : ℝ ↦ Complex.exp (Complex.log (n : ℂ) * -(Complex.I * (t : ℂ))) := by
    ext t
    exact Complex.cpow_def_of_ne_zero hn_ne _
  rw [heq]
  fun_prop

private lemma norm_natCast_cpow_neg_I_mul {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm,
    Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
    show (-(Complex.I * (t : ℂ))).re = 0 by simp, Real.rpow_zero]

private lemma re_natCast_cpow_neg_I_mul {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ((n : ℂ) ^ (-(Complex.I * (t : ℂ)))).re = Real.cos (t * Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
    ← Complex.ofReal_log hn_pos.le,
    show ((Real.log (n : ℝ) : ℂ) * -(Complex.I * (t : ℂ))) =
      ((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma primePow_sum_eq_primes_add_higher {g : ℕ → ℂ} (hg1 : g 1 = 0)
    (hgnp : ∀ n, ¬IsPrimePow n → g n = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, g n =
      (∑ p ∈ Nat.primesLE N, g p) +
        ∑ p ∈ Nat.primesLE N, ∑ m ∈ Finset.Icc 2 (p.log N), g (p ^ m) := by
  have h12 : ∑ n ∈ Finset.Icc 2 N, g n = ∑ n ∈ Finset.Icc 1 N, g n := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hins : insert 1 (Finset.Icc 2 N) = Finset.Icc 1 N := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [← hins, Finset.sum_insert (by simp), hg1, zero_add]
  rw [h12, Nat.sum_Icc_eq_sum_primesLE_sum_Icc_log hgnp N, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_pr := Nat.prime_of_mem_primesLE hp
  have hp_le := Nat.le_of_mem_primesLE hp
  have hlog_pos : 1 ≤ p.log N := Nat.log_pos hp_pr.one_lt hp_le
  have hins : insert 1 (Finset.Icc 2 (p.log N)) = Finset.Icc 1 (p.log N) := by
    ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [← hins, Finset.sum_insert (by simp), pow_one]

private lemma sqrt_pow_nat {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    Real.sqrt (x ^ m) = (Real.sqrt x) ^ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih, pow_succ]

private lemma inv_sqrt_le_three_fourths {p : ℕ} (hp : 2 ≤ p) :
    (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 3 / 4 := by
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hsq : (4 / 3 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [div_le_iff₀ (by linarith)]
  linarith

private lemma sum_Icc_two_inv_sqrt_pow_le {p L : ℕ} (hp : 2 ≤ p) :
    ∑ m ∈ Finset.Icc 2 L, (1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m ≤ 4 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hsp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have h34 := inv_sqrt_le_three_fourths hp
  have hterm : ∀ m ∈ Finset.Icc 2 L,
      (1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m ≤ (1 / (p : ℝ)) * (3 / 4 : ℝ) ^ (m - 2) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hsplit : (Real.sqrt (p : ℝ)) ^ m = (p : ℝ) * (Real.sqrt (p : ℝ)) ^ (m - 2) := by
      conv_lhs => rw [show m = 2 + (m - 2) by omega, pow_add, Real.sq_sqrt hp_pos.le]
    rw [hsplit, ← one_div_mul_one_div, ← one_div_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h34 (m - 2)) (by positivity)
  calc ∑ m ∈ Finset.Icc 2 L, (1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m
      ≤ ∑ m ∈ Finset.Icc 2 L, (1 / (p : ℝ)) * (3 / 4 : ℝ) ^ (m - 2) := Finset.sum_le_sum hterm
    _ = (1 / (p : ℝ)) * ∑ m ∈ Finset.Icc 2 L, (3 / 4 : ℝ) ^ (m - 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / (p : ℝ)) * ∑ j ∈ Finset.range L, (3 / 4 : ℝ) ^ j := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hinj : Set.InjOn (fun m : ℕ ↦ m - 2) (Finset.Icc 2 L) := by
          intro a ha b hb hab
          dsimp only at hab
          have ha2 := (Finset.mem_Icc.mp ha).1
          have hb2 := (Finset.mem_Icc.mp hb).1
          omega
        have himg := Finset.sum_image (f := fun j : ℕ ↦ (3 / 4 : ℝ) ^ j) hinj
        rw [← himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
        intro j hj
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
        have hm' := Finset.mem_Icc.mp hm
        exact Finset.mem_range.mpr (by omega)
    _ ≤ (1 / (p : ℝ)) * 4 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1) L]
        have hpow_nn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ L := by positivity
        have hgeom_eq : ((3 / 4 : ℝ) ^ L - 1) / (3 / 4 - 1) = 4 * (1 - (3 / 4 : ℝ) ^ L) := by ring
        linarith
    _ = 4 / (p : ℝ) := by ring

private lemma sum_Icc_three_inv_sqrt_pow_le {p L : ℕ} (hp : 2 ≤ p) :
    ∑ m ∈ Finset.Icc 3 L, (1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m ≤
      4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hsp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hterm : ∀ m ∈ Finset.Icc 3 L,
      (1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m =
        (1 / Real.sqrt (p : ℝ)) * ((1 : ℝ) / (Real.sqrt (p : ℝ)) ^ (m - 1)) := by
    intro m hm
    have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hm).1
    conv_lhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one]
    ring
  calc ∑ m ∈ Finset.Icc 3 L, (1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m
      = (1 / Real.sqrt (p : ℝ)) * ∑ m ∈ Finset.Icc 3 L, (1 : ℝ) / (Real.sqrt (p : ℝ)) ^ (m -
        1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hterm
    _ ≤ (1 / Real.sqrt (p : ℝ)) * ∑ k ∈ Finset.Icc 2 L, (1 : ℝ) / (Real.sqrt (p : ℝ)) ^ k := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hinj : Set.InjOn (fun m : ℕ ↦ m - 1) (Finset.Icc 3 L) := by
          intro a ha b hb hab
          dsimp only at hab
          have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
        have himg := Finset.sum_image (f := fun k : ℕ ↦ (1 : ℝ) / (Real.sqrt (p : ℝ)) ^ k) hinj
        rw [← himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
        intro k hk
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
        have hm' := Finset.mem_Icc.mp hm
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    _ ≤ (1 / Real.sqrt (p : ℝ)) * (4 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_two_inv_sqrt_pow_le hp) (by positivity)
    _ = 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring

private lemma sum_primesLE_sq_log_div_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x ^ 2⌋₊, Real.log (p : ℝ) / (p : ℝ) ≤ 16 * Real.log x := by
  have hx2 : 2 ≤ x ^ 2 := by nlinarith
  have h := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hx2)).2
  have hlog_sq : Real.log (x ^ 2) = 2 * Real.log x := by rw [Real.log_pow]; ring
  have hlogx : 1 / 2 ≤ Real.log x := half_le_log_two.trans (Real.log_le_log zero_lt_two hx)
  linarith

/-! ### 3. Taylor-Weighted Critical-Line Dirichlet Polynomials -/

/-- `k`-th Taylor-weighted critical-line Dirichlet polynomial `Q_{x,k}(t)`. -/
@[expose] noncomputable def selbergTaylorDirichletPoly (x : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 ⌊x ^ 2⌋₊,
    ((selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n *
        (Real.log (n : ℝ) / (2 * Real.log x)) ^ k / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      (n : ℂ) ^ (-(Complex.I * (t : ℂ)))

/-- Definitional unfolding of `selbergTaylorDirichletPoly`. -/
theorem selbergTaylorDirichletPoly_def (x : ℝ) (k : ℕ) (t : ℝ) :
    selbergTaylorDirichletPoly x k t =
      ∑ n ∈ Finset.Icc 2 ⌊x ^ 2⌋₊,
        ((selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n *
            (Real.log (n : ℝ) / (2 * Real.log x)) ^ k / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(Complex.I * (t : ℂ))) :=
  rfl

private lemma norm_selbergTaylorDirichletPoly_le_sum {x : ℝ} (hx : 2 ≤ x) (k : ℕ) (t : ℝ) :
    ‖selbergTaylorDirichletPoly x k t‖ ≤
      ∑ n ∈ Finset.Icc 2 ⌊x ^ 2⌋₊, ArithmeticFunction.vonMangoldt n := by
  rw [selbergTaylorDirichletPoly_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_le : (n : ℝ) ≤ x ^ 2 :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity))
  have hx1 : 1 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hratio_nn : 0 ≤ Real.log (n : ℝ) / (2 * Real.log x) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
  have hratio_le : Real.log (n : ℝ) / (2 * Real.log x) ≤ 1 := by
    rw [div_le_one (by positivity), show 2 * Real.log x =
      Real.log (x ^ 2) by rw [Real.log_pow]; ring]
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hn_le
  have hw_nn := selbergLambdaWeight_nonneg (x := x) (n := n) hx1 (by omega)
  have hw_le := selbergLambdaWeight_le_one (x := x) (n := n) hx1 (by omega)
  have hsqrt_ge : 1 ≤ Real.sqrt (n : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
  rw [norm_mul, norm_natCast_cpow_neg_I_mul (by omega), mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n *
        (Real.log (n : ℝ) / (2 * Real.log x)) ^ k / Real.sqrt (n : ℝ)
      ≤ selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n *
          (Real.log (n : ℝ) / (2 * Real.log x)) ^ k / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one hsqrt_ge
    _ ≤ 1 * ArithmeticFunction.vonMangoldt n * 1 := by
        rw [div_one]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hw_le ArithmeticFunction.vonMangoldt_nonneg)
          (pow_le_one₀ hratio_nn hratio_le) (by positivity)
          (mul_nonneg zero_le_one ArithmeticFunction.vonMangoldt_nonneg)
    _ = ArithmeticFunction.vonMangoldt n := by ring

/-- Summability of `k ↦ (1 / 2) ^ k * ‖selbergTaylorDirichletPoly x k t‖` for `2 ≤ x`. -/
theorem summable_half_pow_mul_norm_selbergTaylorDirichletPoly {x : ℝ} (hx : 2 ≤ x) (t : ℝ) :
    Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * ‖selbergTaylorDirichletPoly x k t‖ := by
  refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_right
      (∑ n ∈ Finset.Icc 2 ⌊x ^ 2⌋₊, ArithmeticFunction.vonMangoldt n)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ ?_
  exact mul_le_mul_of_nonneg_left (norm_selbergTaylorDirichletPoly_le_sum hx k t) (by positivity)

/-- **Pointwise horizontal Taylor domination**: for `2 ≤ x`, `1 / 2 ≤ σ`, and `t : ℝ`,
the horizontal Dirichlet sum at `σ + t * I` is bounded by `x ^ (4 * (σ - 1 / 2))` times
`∑' k, (1 / 2) ^ k * ‖selbergTaylorDirichletPoly x k t‖`. -/
theorem norm_sum_selbergLambdaWeight_div_cpow_le {x σ : ℝ} (hx : 2 ≤ x) (hσ : 1 / 2 ≤ σ)
    (t : ℝ) :
    ‖∑ n ∈ Finset.Icc 2 ⌊x ^ 2⌋₊,
        ((selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
          (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      x ^ (4 * (σ - 1 / 2)) *
        ∑' k : ℕ, (1 / 2 : ℝ) ^ k * ‖selbergTaylorDirichletPoly x k t‖ := by
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  set u : ℝ := σ - 1 / 2
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hsumm_z : ∀ z : ℝ, Summable fun k : ℕ ↦ z ^ k / (k.factorial : ℝ) := fun z ↦ by
    refine Summable.of_norm ?_
    refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_right (Real.exp (2 * |z|))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hfac_abs : |(k.factorial : ℝ)| = (k.factorial : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr k.factorial_pos)
    have hhalf_eq : |z| ^ k / (k.factorial : ℝ) =
        (1 / 2 : ℝ) ^ k * ((2 * |z|) ^ k / (k.factorial : ℝ)) := by
      rw [← mul_div_assoc, ← mul_pow]
      congr 1; congr 1; ring
    rw [Real.norm_eq_abs, abs_div, abs_pow, hfac_abs, hhalf_eq]
    exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) k)
      (by positivity)
  have hexp_hs : ∀ z : ℝ, HasSum (fun k : ℕ ↦ z ^ k / (k.factorial : ℝ)) (Real.exp z) := fun z ↦ by
    have hts := (hsumm_z z).hasSum
    rwa [← congrFun NormedSpace.exp_eq_tsum_div z, ← Real.exp_eq_exp_ℝ] at hts
  let c_k : ℕ → ℂ := fun k ↦ (((-2 * u * Real.log x) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)
  have hterm_hs : ∀ n ∈ Finset.Icc 2 ⌊x ^ 2⌋₊,
      HasSum (fun k : ℕ ↦ c_k k *
        (((selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n *
            (Real.log (n : ℝ) / (2 * Real.log x)) ^ k / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(Complex.I * (t : ℂ)))))
        (((selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
          (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsqrt_exp : (1 / Real.sqrt (n : ℝ) : ℝ) =
        Real.exp (-(1 / 2 : ℝ) * Real.log (n : ℝ)) := by
      rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, Real.rpow_def_of_pos hn_pos,
        mul_comm]
    have hlog_c : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
    have hpow_eq :
        ((selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
            (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) =
          (((selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n /
              Real.sqrt (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) *
            (Real.exp (-u * Real.log (n : ℝ)) : ℂ) := by
      rw [div_eq_mul_inv,
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)),
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)),
        hlog_c, ← Complex.exp_neg,
        show selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) =
          selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n *
            (1 / Real.sqrt (n : ℝ)) by ring,
        hsqrt_exp]
      simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat, mul_assoc, ← Complex.exp_add]
      congr 3
      dsimp [u]
      push_cast
      ring
    rw [hpow_eq]
    have h1 := ((Complex.ofRealCLM.hasSum (hexp_hs (-u * Real.log (n : ℝ)))).mul_left
      (((selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n /
          Real.sqrt (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))))
    refine h1.congr_fun fun k ↦ ?_
    dsimp only [c_k, Complex.ofRealCLM_apply]
    have halg : (-u * Real.log (n : ℝ)) ^ k =
        (-2 * u * Real.log x) ^ k * (Real.log (n : ℝ) / (2 * Real.log x)) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp [hlogx.ne']
    rw [halg]
    push_cast
    ring
  have hsum_all := hasSum_sum hterm_hs
  have hsum_congr : (fun k : ℕ ↦ ∑ n ∈ Finset.Icc 2 ⌊x ^ 2⌋₊,
      c_k k * (((selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n *
          (Real.log (n : ℝ) / (2 * Real.log x)) ^ k / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        (n : ℂ) ^ (-(Complex.I * (t : ℂ))))) =
      fun k : ℕ ↦ c_k k * selbergTaylorDirichletPoly x k t := by
    ext k
    rw [selbergTaylorDirichletPoly_def, Finset.mul_sum]
  rw [hsum_congr] at hsum_all
  have hck_le : ∀ k : ℕ, ‖c_k k‖ ≤ x ^ (4 * u) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hfac_abs : |(k.factorial : ℝ)| = (k.factorial : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr k.factorial_pos)
    dsimp [c_k]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, hfac_abs,
      show |-2 * u * Real.log x| = (1 / 2 : ℝ) * (4 * u * Real.log x) by
        rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_nonneg hu,
          abs_of_pos hlogx]; ring,
      mul_pow, mul_div_assoc, mul_comm ((1 / 2 : ℝ) ^ k)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x)]
    exact Real.pow_div_factorial_le_exp _ (by positivity) k
  have hdom_summ : Summable fun k : ℕ ↦ ‖c_k k * selbergTaylorDirichletPoly x k t‖ :=
    ((summable_half_pow_mul_norm_selbergTaylorDirichletPoly hx t).mul_left
      (x ^ (4 * u))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hck_le k) (norm_nonneg _)
  rw [← hsum_all.tsum_eq]
  calc ‖∑' k : ℕ, c_k k * selbergTaylorDirichletPoly x k t‖
      ≤ ∑' k : ℕ, ‖c_k k * selbergTaylorDirichletPoly x k t‖ :=
        norm_tsum_le_tsum_norm hdom_summ
    _ ≤ ∑' k : ℕ, x ^ (4 * u) * ((1 / 2 : ℝ) ^ k * ‖selbergTaylorDirichletPoly x k t‖) :=
        hdom_summ.tsum_le_tsum
          (fun k ↦ by
            rw [norm_mul, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hck_le k) (norm_nonneg _))
          ((summable_half_pow_mul_norm_selbergTaylorDirichletPoly hx t).mul_left (x ^ (4 * u)))
    _ = x ^ (4 * u) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k * ‖selbergTaylorDirichletPoly x k t‖ :=
        tsum_mul_left

/-- **Uniform `2q`-th moment bound for `selbergTaylorDirichletPoly`**: for every `q ≥ 1`, there
exists `C_q > 0` such that for all `2 ≤ x`, all `T ≥ x ^ (2 * q)`, and all `k : ℕ`,
`∫ t in T..(2 * T), ‖selbergTaylorDirichletPoly x k t‖ ^ (2 * q) ≤
  C_q * T * (Real.log x) ^ (2 * q)`. -/
theorem exists_selbergTaylorDirichletPoly_moment_le {q : ℕ} (_hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x T : ℝ}, 2 ≤ x → x ^ (2 * q) ≤ T → ∀ k : ℕ,
      (∫ t in T..(2 * T), ‖selbergTaylorDirichletPoly x k t‖ ^ (2 * q)) ≤
        C * T * (Real.log x) ^ (2 * q) := by
  let C_q : ℝ := (2 : ℝ) ^ (2 * q) *
    (9 * (q.factorial : ℝ) * (32 : ℝ) ^ q + (64 : ℝ) ^ (2 * q)) + 1
  refine ⟨C_q, by positivity, fun {x T} hx hxT k ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hxT
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  set N₂ : ℕ := ⌊x ^ 2⌋₊
  have hN₂_ge : 4 ≤ N₂ := Nat.le_floor (by push_cast; nlinarith)
  have hN₂_pos : 0 < N₂ := by omega
  have hN₂_le : (N₂ : ℝ) ≤ x ^ 2 := Nat.floor_le (by positivity)
  let c_fun : ℕ → ℝ := fun n ↦
    selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n *
      (Real.log (n : ℝ) / (2 * Real.log x)) ^ k / Real.sqrt (n : ℝ)
  have hc_bd : ∀ n ∈ Finset.Icc 2 N₂,
      0 ≤ c_fun n ∧ c_fun n ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_le : (n : ℝ) ≤ x ^ 2 := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans hN₂_le
    have hratio_nn : 0 ≤ Real.log (n : ℝ) / (2 * Real.log x) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
    have hratio_le : Real.log (n : ℝ) / (2 * Real.log x) ≤ 1 := by
      rw [div_le_one (by positivity), show 2 * Real.log x =
        Real.log (x ^ 2) by rw [Real.log_pow]; ring]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hn_le
    have hw_nn := selbergLambdaWeight_nonneg (x := x) (n := n) hx1 (by omega)
    have hw_le := selbergLambdaWeight_le_one (x := x) (n := n) hx1 (by omega)
    refine ⟨by dsimp [c_fun]; positivity, ?_⟩
    dsimp [c_fun]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n *
          (Real.log (n : ℝ) / (2 * Real.log x)) ^ k
        ≤ 1 * ArithmeticFunction.vonMangoldt n * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hw_le ArithmeticFunction.vonMangoldt_nonneg)
            (pow_le_one₀ hratio_nn hratio_le) (by positivity)
            (mul_nonneg zero_le_one ArithmeticFunction.vonMangoldt_nonneg)
      _ = ArithmeticFunction.vonMangoldt n := by ring
  let S₁ : ℝ → ℂ := fun t ↦
    ∑ p ∈ Nat.primesLE N₂, (c_fun p : ℂ) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))
  let S₂ : ℝ → ℂ := fun t ↦
    ∑ p ∈ Nat.primesLE N₂, ∑ m ∈ Finset.Icc 2 (p.log N₂),
      (c_fun (p ^ m) : ℂ) * ((p ^ m : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))
  have hsplit_t : ∀ t : ℝ, selbergTaylorDirichletPoly x k t = S₁ t + S₂ t := fun t ↦ by
    rw [selbergTaylorDirichletPoly_def]
    exact primePow_sum_eq_primes_add_higher
      (by simp)
      (fun n hnp ↦ by simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp]) N₂
  -- Bound `S₁` via `intervalIntegral_norm_sum_prime_cpow_pow_two_mul_le`.
  have hS₁_int : (∫ t in T..(2 * T), ‖S₁ t‖ ^ (2 * q)) ≤
      9 * (q.factorial : ℝ) * (32 : ℝ) ^ q * T * (Real.log x) ^ (2 * q) := by
    have hm := AnalyticNumberTheory.intervalIntegral_norm_sum_prime_cpow_pow_two_mul_le
      (s := Nat.primesLE N₂) (q := q) (M := N₂)
      (fun p hp ↦ Nat.prime_of_mem_primesLE hp)
      (fun p hp ↦ Nat.le_of_mem_primesLE hp) hN₂_pos (fun p ↦ (c_fun p : ℂ))
      (a := T) (b := 2 * T) (by linarith)
    have hN₂q : (N₂ : ℝ) ^ q ≤ T := by
      calc (N₂ : ℝ) ^ q ≤ (x ^ 2) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) hN₂_le q
        _ = x ^ (2 * q) := (pow_mul x 2 q).symm
        _ ≤ T := hxT
    have hcoef_sq : ∑ p ∈ Nat.primesLE N₂, ‖(c_fun p : ℂ)‖ ^ 2 ≤ 32 * (Real.log x) ^ 2 := by
      calc ∑ p ∈ Nat.primesLE N₂, ‖(c_fun p : ℂ)‖ ^ 2
          ≤ ∑ p ∈ Nat.primesLE N₂, (2 * Real.log x) * (Real.log (p : ℝ) / (p : ℝ)) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hp_pr := Nat.prime_of_mem_primesLE hp
            have hp_le := Nat.le_of_mem_primesLE hp
            have hp_mem : p ∈ Finset.Icc 2 N₂ := Finset.mem_Icc.mpr ⟨hp_pr.two_le, hp_le⟩
            obtain ⟨hc0, hcle⟩ := hc_bd p hp_mem
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
            rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr] at hcle
            rw [Complex.norm_real, Real.norm_of_nonneg hc0]
            have hsq : c_fun p ^ 2 ≤ (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by
              calc c_fun p ^ 2 ≤ (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) ^ 2 :=
                    pow_le_pow_left₀ hc0 hcle 2
                _ = (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by
                    rw [div_pow, Real.sq_sqrt hp_pos.le]
            have hlogp : Real.log (p : ℝ) ≤ 2 * Real.log x := by
              rw [show 2 * Real.log x = Real.log (x ^ 2) by rw [Real.log_pow]; ring]
              exact Real.log_le_log hp_pos ((Nat.cast_le.mpr hp_le).trans hN₂_le)
            calc c_fun p ^ 2 ≤ (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := hsq
              _ = Real.log (p : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
              _ ≤ (2 * Real.log x) * (Real.log (p : ℝ) / (p : ℝ)) :=
                  mul_le_mul_of_nonneg_right hlogp
                    (div_nonneg (Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)) hp_pos.le)
        _ = (2 * Real.log x) * ∑ p ∈ Nat.primesLE N₂, Real.log (p : ℝ) / (p : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * Real.log x) * (16 * Real.log x) :=
            mul_le_mul_of_nonneg_left (sum_primesLE_sq_log_div_le hx) (by positivity)
        _ = 32 * (Real.log x) ^ 2 := by ring
    calc (∫ t in T..(2 * T), ‖S₁ t‖ ^ (2 * q))
        ≤ (2 * T - T + 2 * Real.pi * (N₂ : ℝ) ^ q) * (q.factorial : ℝ) *
            (∑ p ∈ Nat.primesLE N₂, ‖(c_fun p : ℂ)‖ ^ 2) ^ q := hm
      _ ≤ (9 * T) * (q.factorial : ℝ) * (32 * (Real.log x) ^ 2) ^ q := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hcoef_sq q)
            (by positivity) (by positivity)
          have hpi_bd : 2 * Real.pi * (N₂ : ℝ) ^ q ≤ 8 * T :=
            mul_le_mul (by linarith [Real.pi_lt_four]) hN₂q (by positivity) (by norm_num)
          linarith
      _ = 9 * (q.factorial : ℝ) * (32 : ℝ) ^ q * T * (Real.log x) ^ (2 * q) := by
          rw [mul_pow, ← pow_mul]; ring
  -- Bound `S₂` pointwise by `64 * Real.log x`.
  have hS₂_pt : ∀ t : ℝ, ‖S₂ t‖ ≤ 64 * Real.log x := fun t ↦ by
    dsimp only [S₂]
    calc ‖∑ p ∈ Nat.primesLE N₂, ∑ m ∈ Finset.Icc 2 (p.log N₂),
            (c_fun (p ^ m) : ℂ) * ((p ^ m : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))‖
        ≤ ∑ p ∈ Nat.primesLE N₂, ∑ m ∈ Finset.Icc 2 (p.log N₂),
            ‖(c_fun (p ^ m) : ℂ) * ((p ^ m : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ p ∈ Nat.primesLE N₂, 4 * (Real.log (p : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_pr := Nat.prime_of_mem_primesLE hp
          have hpm_le : ∀ m ∈ Finset.Icc 2 (p.log N₂),
              ‖(c_fun (p ^ m) : ℂ) * ((p ^ m : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤
                Real.log (p : ℝ) * ((1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m) := by
            intro m hm
            obtain ⟨hm2, hmL⟩ := Finset.mem_Icc.mp hm
            have hpm_ge2 : 2 ≤ p ^ m := le_trans hp_pr.two_le
              (Nat.le_self_pow (by omega : m ≠ 0) p)
            have hpm_N₂ : p ^ m ≤ N₂ := Nat.pow_le_of_le_log hN₂_pos.ne' hmL
            obtain ⟨hc0, hcle⟩ := hc_bd (p ^ m) (Finset.mem_Icc.mpr ⟨hpm_ge2, hpm_N₂⟩)
            rw [norm_mul, norm_natCast_cpow_neg_I_mul (by omega), mul_one,
              Complex.norm_real, Real.norm_of_nonneg hc0]
            have hvm : ArithmeticFunction.vonMangoldt (p ^ m) = Real.log (p : ℝ) :=
              ArithmeticFunction.vonMangoldt_apply_pow (by omega : m ≠ 0)
                |>.trans (ArithmeticFunction.vonMangoldt_apply_prime hp_pr)
            have hsqp : Real.sqrt ((p ^ m : ℕ) : ℝ) = (Real.sqrt (p : ℝ)) ^ m := by
              rw [Nat.cast_pow, sqrt_pow_nat (Nat.cast_nonneg p)]
            rw [hvm, hsqp] at hcle
            simpa [div_eq_mul_inv] using hcle
          calc ∑ m ∈ Finset.Icc 2 (p.log N₂), _
              ≤ ∑ m ∈ Finset.Icc 2 (p.log N₂),
                  Real.log (p : ℝ) * ((1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m) :=
                Finset.sum_le_sum hpm_le
            _ = Real.log (p : ℝ) * ∑ m ∈ Finset.Icc 2 (p.log N₂),
                  (1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m := (Finset.mul_sum _ _ _).symm
            _ ≤ Real.log (p : ℝ) * (4 / (p : ℝ)) :=
                mul_le_mul_of_nonneg_left (sum_Icc_two_inv_sqrt_pow_le hp_pr.two_le)
                  (Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le))
            _ = 4 * (Real.log (p : ℝ) / (p : ℝ)) := by ring
      _ = 4 * ∑ p ∈ Nat.primesLE N₂, Real.log (p : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (16 * Real.log x) := mul_le_mul_of_nonneg_left (sum_primesLE_sq_log_div_le hx)
          (by norm_num)
      _ = 64 * Real.log x := by ring
  have hcS₁ : Continuous S₁ :=
    continuous_finsetSum _ fun p hp ↦
      continuous_const.mul (continuous_natCast_cpow_neg_I_mul (Nat.prime_of_mem_primesLE hp).pos)
  have hcS₂ : Continuous S₂ :=
    continuous_finsetSum _ fun p hp ↦ continuous_finsetSum _ fun m _ ↦
      continuous_const.mul (continuous_natCast_cpow_neg_I_mul
        (pow_pos (Nat.prime_of_mem_primesLE hp).pos m))
  have hcQ : Continuous (selbergTaylorDirichletPoly x k) := by
    rw [funext hsplit_t]; exact hcS₁.add hcS₂
  have hcQ_pow : Continuous (fun t : ℝ ↦ ‖selbergTaylorDirichletPoly x k t‖ ^ (2 * q)) :=
    hcQ.norm.pow (2 * q)
  have hcS₁_pow : Continuous (fun t : ℝ ↦ ‖S₁ t‖ ^ (2 * q)) := hcS₁.norm.pow (2 * q)
  have hcS₂_pow : Continuous (fun t : ℝ ↦ ‖S₂ t‖ ^ (2 * q)) := hcS₂.norm.pow (2 * q)
  have hdom_int := intervalIntegral.integral_mono_on (μ := volume) (by linarith : T ≤ 2 * T)
    (hcQ_pow.intervalIntegrable (μ := volume) T (2 * T))
    (((hcS₁_pow.add hcS₂_pow).const_mul
      ((2 : ℝ) ^ (2 * q))).intervalIntegrable (μ := volume) T (2 * T))
    fun t _ ↦ by
      dsimp only [Pi.add_apply]
      rw [hsplit_t t]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) (2 * q)).trans
        (add_pow_le_two_pow_mul (norm_nonneg _) (norm_nonneg _) (2 * q))
  rw [intervalIntegral.integral_const_mul] at hdom_int
  dsimp only [Pi.add_apply] at hdom_int
  rw [intervalIntegral.integral_add (hcS₁_pow.intervalIntegrable (μ := volume) T (2 * T))
      (hcS₂_pow.intervalIntegrable (μ := volume) T (2 * T))] at hdom_int
  have hS₂_int : (∫ t in T..(2 * T), ‖S₂ t‖ ^ (2 * q)) ≤
      (64 : ℝ) ^ (2 * q) * T * (Real.log x) ^ (2 * q) := by
    calc (∫ t in T..(2 * T), ‖S₂ t‖ ^ (2 * q))
        ≤ ∫ _t in T..(2 * T), (64 * Real.log x) ^ (2 * q) :=
          intervalIntegral.integral_mono_on (μ := volume) (by linarith)
            (hcS₂_pow.intervalIntegrable (μ := volume) T (2 * T))
            intervalIntegrable_const
            fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hS₂_pt t) (2 * q)
      _ = (64 : ℝ) ^ (2 * q) * T * (Real.log x) ^ (2 * q) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_pow]; ring
  calc (∫ t in T..(2 * T), ‖selbergTaylorDirichletPoly x k t‖ ^ (2 * q))
      ≤ (2 : ℝ) ^ (2 * q) *
          (9 * (q.factorial : ℝ) * (32 : ℝ) ^ q * T * (Real.log x) ^ (2 * q) +
            (64 : ℝ) ^ (2 * q) * T * (Real.log x) ^ (2 * q)) :=
        hdom_int.trans (mul_le_mul_of_nonneg_left (add_le_add hS₁_int hS₂_int) (by positivity))
    _ ≤ C_q * T * (Real.log x) ^ (2 * q) := by
        dsimp [C_q]
        nlinarith [mul_pos hT_pos (pow_pos hlogx (2 * q))]

/-! ### 4. Full Smooth Cosine Approximant vs. `selbergRawPoly ⌊x⌋₊` -/

/-- Combined critical-strip and Euler-tail cosine approximant `A_x(t)`. -/
@[expose] noncomputable def selbergFullCosineApprox (x t : ℝ) : ℝ :=
  (1 / Real.pi) *
    (∑ n ∈ Finset.Icc 2 ⌊x ^ 2⌋₊,
      selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n *
        (∫ σ in (1 / 2 : ℝ)..2, (σ - 1 / 2) * (n : ℝ) ^ (-σ)) *
        Real.cos (t * Real.log (n : ℝ))) +
    (1 / Real.pi) * selbergTailSeries t

/-- Definitional unfolding of `selbergFullCosineApprox`. -/
theorem selbergFullCosineApprox_def (x t : ℝ) :
    selbergFullCosineApprox x t =
      (1 / Real.pi) *
        (∑ n ∈ Finset.Icc 2 ⌊x ^ 2⌋₊,
          selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n *
            (∫ σ in (1 / 2 : ℝ)..2, (σ - 1 / 2) * (n : ℝ) ^ (-σ)) *
            Real.cos (t * Real.log (n : ℝ))) +
        (1 / Real.pi) * selbergTailSeries t :=
  rfl

private lemma abs_selbergTailSeries_after_le {N : ℕ} (hN : 4 ≤ N) (t : ℝ) :
    |(selbergTailSeries t) -
      ∑ n ∈ Finset.Icc 2 N,
        ArithmeticFunction.vonMangoldt n *
          (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2) *
          (n : ℝ) ^ (-2 : ℝ) * Real.cos (t * Real.log (n : ℝ))| ≤
      4 / (N : ℝ) := by
  let f : ℕ → ℝ := fun n ↦
    if 2 ≤ n then
      ArithmeticFunction.vonMangoldt n *
        (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2) *
        (n : ℝ) ^ (-2 : ℝ) * Real.cos (t * Real.log (n : ℝ))
    else 0
  have hf_sum : Summable f := (abs_selbergTailSeries_le t).1
  have htail_def : selbergTailSeries t = ∑' n : ℕ, f n := rfl
  have hsplit := (hf_sum.sum_add_tsum_nat_add (N + 1)).symm
  have hrange_eq : ∑ n ∈ Finset.range (N + 1), f n =
      ∑ n ∈ Finset.Icc 2 N,
        ArithmeticFunction.vonMangoldt n *
          (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2) *
          (n : ℝ) ^ (-2 : ℝ) * Real.cos (t * Real.log (n : ℝ)) := by
    have hsub : Finset.Icc 2 N ⊆ Finset.range (N + 1) := fun n hn ↦
      Finset.mem_range.mpr (by linarith [(Finset.mem_Icc.mp hn).2])
    rw [← Finset.sum_subset hsub (fun n _ hn2 ↦ by
      have hlt : ¬ 2 ≤ n := fun hge ↦ hn2 (Finset.mem_Icc.mpr
        ⟨hge, by linarith [Finset.mem_range.mp ‹_›]⟩)
      simp [f, hlt])]
    exact Finset.sum_congr rfl fun n hn ↦ by simp [f, (Finset.mem_Icc.mp hn).1]
  rw [htail_def, hsplit, hrange_eq, add_sub_cancel_left, ← Real.norm_eq_abs]
  have htele : HasSum (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + (N : ℝ)) * ((k : ℝ) + (N : ℝ) + 1)))
      (1 / (N : ℝ)) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h1 : ∀ k : ℕ, (1 : ℝ) / (((k : ℝ) + (N : ℝ)) * ((k : ℝ) + (N : ℝ) + 1)) =
        1 / ((k : ℝ) + (N : ℝ)) - 1 / ((k : ℝ) + (N : ℝ) + 1) := fun k ↦ by
      have ha : (k : ℝ) + (N : ℝ) ≠ 0 := by positivity
      have hb : (k : ℝ) + (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    simp_rw [h1]
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by rw [← h1 k]; positivity) _).mpr ?_
    have hpar : ∀ M : ℕ, ∑ k ∈ Finset.range M,
          (1 / ((k : ℝ) + (N : ℝ)) - 1 / ((k : ℝ) + (N : ℝ) + 1)) =
        1 / (N : ℝ) - 1 / ((M : ℝ) + (N : ℝ)) := by
      intro M
      induction M with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
    simp_rw [hpar]
    have ht0 : Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((M : ℝ) + (N : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub ht0
  have hterm_le : ∀ k : ℕ, ‖f (k + (N + 1))‖ ≤
      4 * ((1 : ℝ) / (((k : ℝ) + (N : ℝ)) * ((k : ℝ) + (N : ℝ) + 1))) := fun k ↦ by
    set n : ℕ := k + (N + 1)
    have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
      half_le_log_two.trans (Real.log_le_log zero_lt_two (by exact_mod_cast hn2))
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hcoeff : ArithmeticFunction.vonMangoldt n *
        (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2) ≤ 4 := by
      calc ArithmeticFunction.vonMangoldt n *
            (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2)
          ≤ Real.log (n : ℝ) * (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (by positivity)
        _ = 3 / 2 + 1 / Real.log (n : ℝ) := by field_simp [hlog_pos.ne']
        _ ≤ 3 / 2 + 1 / (1 / 2) :=
          add_le_add le_rfl (one_div_le_one_div_of_le (by norm_num) hlog_ge)
        _ ≤ 4 := by norm_num
    dsimp only [f]
    simp only [hn2, ↓reduceIte]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ 3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2),
      abs_of_nonneg (Real.rpow_nonneg hn_pos.le (-2 : ℝ)),
      Real.rpow_neg hn_pos.le, Real.rpow_two]
    have hden : ((k : ℝ) + (N : ℝ)) * ((k : ℝ) + (N : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by
      have : (n : ℝ) = (k : ℝ) + (N : ℝ) + 1 := by dsimp [n]; push_cast; ring
      rw [this]; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) N]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    calc ArithmeticFunction.vonMangoldt n *
          (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2) *
          ((n : ℝ) ^ 2)⁻¹ * |Real.cos (t * Real.log (n : ℝ))|
        ≤ 4 * ((n : ℝ) ^ 2)⁻¹ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hcoeff (by positivity))
            (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = 4 * (1 / (n : ℝ) ^ 2) := by ring
      _ ≤ 4 * (1 / (((k : ℝ) + (N : ℝ)) * ((k : ℝ) + (N : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hden) (by norm_num)
  have hfn_summ : Summable fun k : ℕ ↦ ‖f (k + (N + 1))‖ :=
    (htele.summable.mul_left 4).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  calc ‖∑' k : ℕ, f (k + (N + 1))‖
      ≤ ∑' k : ℕ, ‖f (k + (N + 1))‖ := norm_tsum_le_tsum_norm hfn_summ
    _ ≤ ∑' k : ℕ, 4 * (1 / (((k : ℝ) + (N : ℝ)) * ((k : ℝ) + (N : ℝ) + 1))) :=
        hfn_summ.tsum_le_tsum hterm_le (htele.summable.mul_left 4)
    _ = 4 * (1 / (N : ℝ)) := by rw [tsum_mul_left, htele.tsum_eq]
    _ = 4 / (N : ℝ) := by ring

/-- **Even-moment bound for the ramp and Euler-tail difference**: for every `q ≥ 1`, there exists
`C_q > 0` such that for all `4 ≤ x` and all `T ≥ x ^ (2 * q)`,
`∫ t in T..(2 * T), |selbergFullCosineApprox x t - selbergRawPoly ⌊x⌋₊ t| ^ (2 * q) ≤
  C_q * T / (Real.log x) ^ (2 * q)`. -/
theorem exists_selbergFullCosineApprox_sub_raw_moment_le {q : ℕ} (_hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x T : ℝ}, 4 ≤ x → x ^ (2 * q) ≤ T →
      (∫ t in T..(2 * T), |selbergFullCosineApprox x t - selbergRawPoly ⌊x⌋₊ t| ^ (2 * q)) ≤
        C * T / (Real.log x) ^ (2 * q) := by
  have hhas32 : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)))
      (riemannZeta (3 / 2)).re := by
    simpa using TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 3 / 2) (by norm_num)
  let Z32 : ℝ := max 1 (riemannZeta (3 / 2)).re
  have hZ32_pos : 0 < Z32 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_pt : ℝ := 4 + 32 + 4 * Z32
  let C_q : ℝ := (4 : ℝ) ^ (2 * q) *
    (9 * (q.factorial : ℝ) * (32 : ℝ) ^ q + C_pt ^ (2 * q)) + 1
  refine ⟨C_q, by positivity, fun {x T} hx hxT ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hxT
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    have hlog4 : 1 ≤ Real.log 4 := by rw [h4, Real.log_pow]; push_cast; linarith [half_le_log_two]
    exact hlog4.trans (Real.log_le_log (by norm_num) hx)
  have hlogx : 0 < Real.log x := by linarith
  set N₁ : ℕ := ⌊x⌋₊
  set N₂ : ℕ := ⌊x ^ 2⌋₊
  have hN₁_le_N₂ : N₁ ≤ N₂ := Nat.floor_mono (by nlinarith)
  have hN₂_ge : 16 ≤ N₂ := Nat.le_floor (by push_cast; nlinarith)
  have hN₂_pos : 0 < N₂ := by omega
  have hN₂_le : (N₂ : ℝ) ≤ x ^ 2 := Nat.floor_le (by positivity)
  let γ_n : ℕ → ℝ := fun n ↦
    if N₁ < n ∧ n ≤ N₂ then
      (1 / Real.pi) * ArithmeticFunction.vonMangoldt n *
        (selbergLambdaWeight x n * (∫ σ in (1 / 2 : ℝ)..2, (σ - 1 / 2) * (n : ℝ) ^ (-σ)) +
          (n : ℝ) ^ (-2 : ℝ) * (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2))
    else 0
  have hγ_bd : ∀ n : ℕ, 0 ≤ γ_n n ∧
      (2 ≤ n → γ_n n ≤ (1 / Real.pi) * ArithmeticFunction.vonMangoldt n /
        ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ))) := by
    intro n
    dsimp only [γ_n]
    split_ifs with hcond
    · have hn2 : 2 ≤ n := by
        have hN₁_ge : 4 ≤ N₁ := Nat.le_floor (by push_cast; linarith)
        omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hint_nn : 0 ≤ ∫ σ in (1 / 2 : ℝ)..2, (σ - 1 / 2) * (n : ℝ) ^ (-σ) := by
        rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)]
        exact setIntegral_nonneg measurableSet_Ioc fun σ hσ ↦
          mul_nonneg (by linarith [hσ.1]) (Real.rpow_nonneg hn_pos.le _)
      have hw_nn := selbergLambdaWeight_nonneg (x := x) (n := n) hx1 (by omega)
      have hw_le := selbergLambdaWeight_le_one (x := x) (n := n) hx1 (by omega)
      refine ⟨by positivity, fun _ ↦ ?_⟩
      calc (1 / Real.pi) * ArithmeticFunction.vonMangoldt n *
            (selbergLambdaWeight x n * (∫ σ in (1 / 2 : ℝ)..2, (σ - 1 / 2) * (n : ℝ) ^ (-σ)) +
              (n : ℝ) ^ (-2 : ℝ) * (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2))
          ≤ (1 / Real.pi) * ArithmeticFunction.vonMangoldt n *
              ((∫ σ in (1 / 2 : ℝ)..2, (σ - 1 / 2) * (n : ℝ) ^ (-σ)) +
                (n : ℝ) ^ (-2 : ℝ) * (3 / (2 * Real.log (n : ℝ)) +
                  1 / (Real.log (n : ℝ)) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [mul_le_of_le_one_left hint_nn hw_le]
        _ = (1 / Real.pi) * ArithmeticFunction.vonMangoldt n /
              ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ)) := by
            rw [integral_weight_rpow_add_tail_coeff hn2, mul_one_div]
    · exact ⟨le_rfl, fun _ ↦ by positivity⟩
  -- Pointwise decomposition of `selbergFullCosineApprox x t - selbergRawPoly N₁ t` into
  -- ramp sum + Euler tail (`n > N₂`).
  let R_ramp : ℝ → ℝ := fun t ↦ ∑ n ∈ Finset.Icc 2 N₂, γ_n n * Real.cos (t * Real.log (n : ℝ))
  let R_tail : ℝ → ℝ := fun t ↦ selbergFullCosineApprox x t - selbergRawPoly N₁ t - R_ramp t
  have hR_tail_bd : ∀ t : ℝ, |R_tail t| ≤ 4 / Real.log x := fun t ↦ by
    have hsplit_Icc : Finset.Icc 2 N₁ ⊆ Finset.Icc 2 N₂ :=
      Finset.Icc_subset_Icc_right hN₁_le_N₂
    have hsum_eq :
        (1 / Real.pi) *
            (∑ n ∈ Finset.Icc 2 N₂,
              selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n *
                (∫ σ in (1 / 2 : ℝ)..2, (σ - 1 / 2) * (n : ℝ) ^ (-σ)) *
                Real.cos (t * Real.log (n : ℝ))) +
          (1 / Real.pi) *
            (∑ n ∈ Finset.Icc 2 N₂,
              ArithmeticFunction.vonMangoldt n *
                (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2) *
                (n : ℝ) ^ (-2 : ℝ) * Real.cos (t * Real.log (n : ℝ))) =
          selbergRawPoly N₁ t + R_ramp t := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum,
        selbergRawPoly_def]
      have hraw_ext :
          ∑ n ∈ Finset.Icc 2 N₁,
              ((1 / Real.pi) * ArithmeticFunction.vonMangoldt n /
                ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ))) *
                Real.cos (t * Real.log (n : ℝ)) =
            ∑ n ∈ Finset.Icc 2 N₂,
              if n ≤ N₁ then
                ((1 / Real.pi) * ArithmeticFunction.vonMangoldt n /
                  ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ))) *
                  Real.cos (t * Real.log (n : ℝ))
              else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext n; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [hraw_ext]
      dsimp only [R_ramp]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      obtain ⟨hn2, hnN₂⟩ := Finset.mem_Icc.mp hn
      by_cases hn1 : n ≤ N₁
      · have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn1).trans (Nat.floor_le hx_pos.le)
        have hnot : ¬(N₁ < n ∧ n ≤ N₂) := by omega
        simp only [hn1, ↓reduceIte, γ_n, hnot, zero_mul, add_zero]
        rw [selbergLambdaWeight_of_le hnx]
        have hid := integral_weight_rpow_add_tail_coeff hn2
        linear_combination (1 / Real.pi) * ArithmeticFunction.vonMangoldt n *
          Real.cos (t * Real.log (n : ℝ)) * hid
      · have hgt : N₁ < n ∧ n ≤ N₂ := ⟨by omega, hnN₂⟩
        simp only [hn1, ↓reduceIte, zero_add, γ_n, hgt, and_self]
        ring
    have hdiff : R_tail t = (1 / Real.pi) *
        (selbergTailSeries t - ∑ n ∈ Finset.Icc 2 N₂,
          ArithmeticFunction.vonMangoldt n *
            (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2) *
            (n : ℝ) ^ (-2 : ℝ) * Real.cos (t * Real.log (n : ℝ))) := by
      dsimp only [R_tail]
      rw [selbergFullCosineApprox_def]
      linarith
    rw [hdiff, abs_mul, abs_of_pos (by positivity)]
    have htail_le := abs_selbergTailSeries_after_le (by omega : 4 ≤ N₂) t
    have hN₂_log : Real.log x ≤ (N₂ : ℝ) := by
      have h1 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx_pos).trans (by linarith)
      have h2 : x ≤ (N₂ : ℝ) := by
        have := Nat.lt_floor_add_one (x ^ 2)
        have : x + 1 ≤ x ^ 2 := by nlinarith
        linarith
      exact h1.trans h2
    calc (1 / Real.pi) * |selbergTailSeries t - _|
        ≤ 1 * (4 / (N₂ : ℝ)) :=
          mul_le_mul (by rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi])
          htail_le (abs_nonneg _) zero_le_one
      _ ≤ 4 / Real.log x := by
        rw [one_mul]; exact div_le_div_of_nonneg_left (by norm_num) hlogx hN₂_log
  -- Complex exponential lift of `R_ramp t`: `|R_ramp t| ≤ ‖S_ramp t‖`.
  let S_p1 : ℝ → ℂ := fun t ↦
    ∑ p ∈ Nat.primesLE N₂, (γ_n p : ℂ) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))
  let S_p2 : ℝ → ℂ := fun t ↦
    ∑ p ∈ Nat.primesLE N₂, ∑ m ∈ Finset.Icc 2 (p.log N₂),
      (γ_n (p ^ m) : ℂ) * ((p ^ m : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))
  have hR_ramp_le : ∀ t : ℝ, |R_ramp t| ≤ ‖S_p1 t + S_p2 t‖ := fun t ↦ by
    have hre_eq : R_ramp t =
        (∑ n ∈ Finset.Icc 2 N₂, (γ_n n : ℂ) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))).re := by
      dsimp only [R_ramp]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        re_natCast_cpow_neg_I_mul (by linarith [(Finset.mem_Icc.mp hn).1])]
    rw [hre_eq, primePow_sum_eq_primes_add_higher (by simp [γ_n])
      (fun n hnp ↦ by simp [γ_n, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp]) N₂]
    exact Complex.abs_re_le_norm _
  -- Bound `2q`-th moment of `S_p1`.
  have hSp1_int : (∫ t in T..(2 * T), ‖S_p1 t‖ ^ (2 * q)) ≤
      9 * (q.factorial : ℝ) * (32 : ℝ) ^ q * T / (Real.log x) ^ (2 * q) := by
    have hm := AnalyticNumberTheory.intervalIntegral_norm_sum_prime_cpow_pow_two_mul_le
      (s := Nat.primesLE N₂) (q := q) (M := N₂)
      (fun p hp ↦ Nat.prime_of_mem_primesLE hp)
      (fun p hp ↦ Nat.le_of_mem_primesLE hp) hN₂_pos (fun p ↦ (γ_n p : ℂ))
      (a := T) (b := 2 * T) (by linarith)
    have hN₂q : (N₂ : ℝ) ^ q ≤ T := by
      calc (N₂ : ℝ) ^ q ≤ (x ^ 2) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) hN₂_le q
        _ = x ^ (2 * q) := (pow_mul x 2 q).symm
        _ ≤ T := hxT
    have hcoef_sq : ∑ p ∈ Nat.primesLE N₂, ‖(γ_n p : ℂ)‖ ^ 2 ≤ 32 / (Real.log x) ^ 2 := by
      let P_flt := (Nat.primesBelow (N₂ + 1)).filter (fun p : ℕ ↦ x < (p : ℝ))
      calc ∑ p ∈ Nat.primesLE N₂, ‖(γ_n p : ℂ)‖ ^ 2
          ≤ ∑ p ∈ P_flt, (1 / (Real.log x) ^ 2) * (1 / (p : ℝ)) := by
            have hsub_zero : ∑ p ∈ Nat.primesLE N₂, ‖(γ_n p : ℂ)‖ ^ 2 =
                ∑ p ∈ (Nat.primesLE N₂).filter (fun p ↦ N₁ < p), ‖(γ_n p : ℂ)‖ ^ 2 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              split_ifs with hgt
              · rfl
              · simp [γ_n, hgt]
            rw [hsub_zero]
            have hset_eq : (Nat.primesLE N₂).filter (fun p ↦ N₁ < p) = P_flt := by
              ext p
              simp only [P_flt, Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primesBelow,
                Nat.lt_succ_iff, Nat.floor_lt hx_pos.le, N₁]
            rw [hset_eq]
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hp_flt := Finset.mem_filter.mp hp
            have hp_pr := (Nat.mem_primesBelow.mp hp_flt.1).2
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
            have hlogp_gt : Real.log x < Real.log (p : ℝ) := Real.log_lt_log hx_pos hp_flt.2
            obtain ⟨h0, hle⟩ := hγ_bd p
            have h1 := hle hp_pr.two_le
            rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr] at h1
            have h2 : γ_n p ≤ 1 / (Real.log x * Real.sqrt (p : ℝ)) := by
              calc γ_n p ≤ (1 / Real.pi) * Real.log (p : ℝ) /
                      ((Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ)) := h1
                _ ≤ 1 * Real.log (p : ℝ) / ((Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ)) := by
                    gcongr; rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi]
                _ = 1 / (Real.log (p : ℝ) * Real.sqrt (p : ℝ)) := by
                    field_simp [(hlogx.trans hlogp_gt).ne', (Real.sqrt_pos.mpr hp_pos).ne']
                _ ≤ 1 / (Real.log x * Real.sqrt (p : ℝ)) :=
                    one_div_le_one_div_of_le (by positivity)
                      (mul_le_mul_of_nonneg_right hlogp_gt.le (by positivity))
            rw [Complex.norm_real, Real.norm_of_nonneg h0]
            calc γ_n p ^ 2 ≤ (1 / (Real.log x * Real.sqrt (p : ℝ))) ^ 2 :=
                  pow_le_pow_left₀ h0 h2 2
              _ = (1 / (Real.log x) ^ 2) * (1 / (p : ℝ)) := by
                  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hp_pos.le]; ring
        _ = (1 / (Real.log x) ^ 2) * ∑ p ∈ P_flt, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / (Real.log x) ^ 2) * 32 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hioc := AnalyticNumberTheory.sum_inv_primes_Ioc_le (by linarith : 2 ≤ x)
              (by nlinarith : x ≤ x ^ 2)
            have hl2 : Real.log (Real.log (x ^ 2) / Real.log x) = Real.log 2 := by
              rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ hlogx.ne']
            have hlog2_lt : Real.log 2 ≤ 1 :=
              (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
            have h30 : 30 / Real.log x ≤ 30 := div_le_self (by norm_num) hlogx_ge1
            dsimp [P_flt, N₂]; linarith
        _ = 32 / (Real.log x) ^ 2 := by ring
    calc (∫ t in T..(2 * T), ‖S_p1 t‖ ^ (2 * q))
        ≤ (2 * T - T + 2 * Real.pi * (N₂ : ℝ) ^ q) * (q.factorial : ℝ) *
            (∑ p ∈ Nat.primesLE N₂, ‖(γ_n p : ℂ)‖ ^ 2) ^ q := hm
      _ ≤ (9 * T) * (q.factorial : ℝ) * (32 / (Real.log x) ^ 2) ^ q := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hcoef_sq q)
            (by positivity) (by positivity)
          have hpi_bd : 2 * Real.pi * (N₂ : ℝ) ^ q ≤ 8 * T :=
            mul_le_mul (by linarith [Real.pi_lt_four]) hN₂q (by positivity) (by norm_num)
          linarith
      _ = 9 * (q.factorial : ℝ) * (32 : ℝ) ^ q * T / (Real.log x) ^ (2 * q) := by
          rw [div_pow, ← pow_mul]; ring
  -- Bound `S_p2 t` pointwise by `(32 + 4 * Z32) / Real.log x`.
  have hSp2_pt : ∀ t : ℝ, ‖S_p2 t‖ ≤ (32 + 4 * Z32) / Real.log x := fun t ↦ by
    dsimp only [S_p2]
    have hsplit_23 : ∀ p ∈ Nat.primesLE N₂,
        ∑ m ∈ Finset.Icc 2 (p.log N₂),
            ‖(γ_n (p ^ m) : ℂ) * ((p ^ m : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤
          γ_n (p ^ 2) + (4 / Real.log x) * ((1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
      intro p hp
      have hp_pr := Nat.prime_of_mem_primesLE hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      by_cases hL2 : 2 ≤ p.log N₂
      · have hins : Finset.Icc 2 (p.log N₂) = insert 2 (Finset.Icc 3 (p.log N₂)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp)]
        have h2_norm : ‖(γ_n (p ^ 2) : ℂ) * ((p ^ 2 : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ =
            γ_n (p ^ 2) := by
          rw [norm_mul, norm_natCast_cpow_neg_I_mul (pow_pos hp_pr.pos 2), mul_one,
            Complex.norm_real, Real.norm_of_nonneg (hγ_bd (p ^ 2)).1]
        rw [h2_norm]
        refine add_le_add le_rfl ?_
        calc ∑ m ∈ Finset.Icc 3 (p.log N₂), _
            ≤ ∑ m ∈ Finset.Icc 3 (p.log N₂),
                (1 / Real.log x) * ((1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              obtain ⟨hm3, _⟩ := Finset.mem_Icc.mp hm
              rw [norm_mul, norm_natCast_cpow_neg_I_mul (pow_pos hp_pr.pos m), mul_one,
                Complex.norm_real, Real.norm_of_nonneg (hγ_bd (p ^ m)).1]
              by_cases hact : N₁ < p ^ m ∧ p ^ m ≤ N₂
              · have hpm_gt : x < ((p ^ m : ℕ) : ℝ) := (Nat.floor_lt hx_pos.le).mp hact.1
                have hlog_gt : Real.log x < Real.log ((p ^ m : ℕ) : ℝ) :=
                  Real.log_lt_log hx_pos hpm_gt
                have hpm_ge2 : 2 ≤ p ^ m := le_trans hp_pr.two_le
                  (Nat.le_self_pow (by omega : m ≠ 0) p)
                have hbd := (hγ_bd (p ^ m)).2 hpm_ge2
                have hvm := ArithmeticFunction.vonMangoldt_le_log (n := p ^ m)
                have hsqp : Real.sqrt ((p ^ m : ℕ) : ℝ) = (Real.sqrt (p : ℝ)) ^ m := by
                  rw [Nat.cast_pow, sqrt_pow_nat (Nat.cast_nonneg p)]
                calc γ_n (p ^ m)
                    ≤ 1 * Real.log ((p ^ m : ℕ) : ℝ) /
                        ((Real.log ((p ^ m : ℕ) : ℝ)) ^ 2 * (Real.sqrt (p : ℝ)) ^ m) := by
                      rw [← hsqp]
                      exact hbd.trans (div_le_div_of_nonneg_right
                        (mul_le_mul (by rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi])
                          hvm ArithmeticFunction.vonMangoldt_nonneg zero_le_one) (by positivity))
                  _ = (1 / Real.log ((p ^ m : ℕ) : ℝ)) * ((1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m) := by
                      field_simp [(hlogx.trans hlog_gt).ne',
                        (pow_pos (Real.sqrt_pos.mpr hp_pos) m).ne']
                  _ ≤ (1 / Real.log x) * ((1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m) :=
                      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hlogx hlog_gt.le)
                        (by positivity)
              · simp only [γ_n, hact, ↓reduceIte]; positivity
          _ = (1 / Real.log x) * ∑ m ∈ Finset.Icc 3 (p.log N₂),
                (1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m := (Finset.mul_sum _ _ _).symm
          _ ≤ (1 / Real.log x) * (4 / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
              mul_le_mul_of_nonneg_left (sum_Icc_three_inv_sqrt_pow_le hp_pr.two_le) (by positivity)
          _ = (4 / Real.log x) * ((1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) := by ring
      · have hemp : Finset.Icc 2 (p.log N₂) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        have := (hγ_bd (p ^ 2)).1
        positivity
    have hsum_p2 : ∑ p ∈ Nat.primesLE N₂, γ_n (p ^ 2) ≤ 32 / Real.log x := by
      let P_sq := (Nat.primesBelow (⌊x⌋₊ + 1)).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ))
      have hsub_sq : ∑ p ∈ Nat.primesLE N₂, γ_n (p ^ 2) ≤
          ∑ p ∈ P_sq, (1 / (2 * Real.log x)) * (1 / (p : ℝ)) := by
        have hflt : ∑ p ∈ Nat.primesLE N₂, γ_n (p ^ 2) =
            ∑ p ∈ (Nat.primesLE N₂).filter (fun p ↦ N₁ < p ^ 2 ∧ p ^ 2 ≤ N₂), γ_n (p ^ 2) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs with h
          · rfl
          · simp [γ_n, h]
        rw [hflt]
        have hsub_set : (Nat.primesLE N₂).filter (fun p ↦ N₁ < p ^ 2 ∧ p ^ 2 ≤ N₂) ⊆ P_sq := by
          intro p hp
          obtain ⟨hp_mem, hp_gt, hp_le⟩ := Finset.mem_filter.mp hp
          have hp_pr := Nat.prime_of_mem_primesLE hp_mem
          have hx_lt_p2 : x < ((p ^ 2 : ℕ) : ℝ) := (Nat.floor_lt hx_pos.le).mp hp_gt
          have hp2_le_x2 : ((p ^ 2 : ℕ) : ℝ) ≤ x ^ 2 := (Nat.cast_le.mpr hp_le).trans hN₂_le
          have hp_gt_sq : Real.sqrt x < (p : ℝ) := by
            rw [← Real.sqrt_sq (Nat.cast_nonneg p)]
            exact Real.sqrt_lt_sqrt hx_pos.le (by simpa [Nat.cast_pow] using hx_lt_p2)
          have hp_le_x : (p : ℝ) ≤ x := by
            nlinarith [show (p : ℝ) ^ 2 ≤ x ^ 2 by simpa [Nat.cast_pow] using hp2_le_x2,
              Nat.cast_nonneg (α := ℝ) p]
          exact Finset.mem_filter.mpr
            ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (Nat.le_floor hp_le_x), hp_pr⟩, hp_gt_sq⟩
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_set
          (fun p _ _ ↦ (hγ_bd (p ^ 2)).1)).trans (Finset.sum_le_sum fun p hp ↦ ?_)
        obtain ⟨hp_bel, hp_gt⟩ := Finset.mem_filter.mp hp
        have hp_pr := (Nat.mem_primesBelow.mp hp_bel).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
        have hlogp_gt : Real.log x / 2 < Real.log (p : ℝ) := by
          have := Real.log_lt_log (Real.sqrt_pos.mpr hx_pos) hp_gt
          rwa [Real.log_sqrt hx_pos.le] at this
        have hbd := (hγ_bd (p ^ 2)).2 (by nlinarith [hp_pr.two_le])
        have hvm : ArithmeticFunction.vonMangoldt (p ^ 2) = Real.log (p : ℝ) :=
          (ArithmeticFunction.vonMangoldt_apply_pow two_ne_zero).trans
            (ArithmeticFunction.vonMangoldt_apply_prime hp_pr)
        have hsq2 : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by
          rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg p)]
        have hlogp2 : Real.log ((p ^ 2 : ℕ) : ℝ) = 2 * Real.log (p : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]; ring
        rw [hvm, hsq2, hlogp2] at hbd
        calc γ_n (p ^ 2)
            ≤ 1 * Real.log (p : ℝ) / ((2 * Real.log (p : ℝ)) ^ 2 * (p : ℝ)) := by
              refine hbd.trans (div_le_div_of_nonneg_right ?_ (by positivity))
              exact mul_le_mul (by rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi]) le_rfl
                (by positivity) zero_le_one
          _ = 1 / (4 * Real.log (p : ℝ) * (p : ℝ)) := by
              field_simp [(by linarith : 0 < Real.log (p : ℝ)).ne', hp_pos.ne']; ring
          _ ≤ (1 / (2 * Real.log x)) * (1 / (p : ℝ)) := by
              rw [one_div_mul_one_div]
              exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      calc ∑ p ∈ Nat.primesLE N₂, γ_n (p ^ 2)
          ≤ (1 / (2 * Real.log x)) * ∑ p ∈ P_sq, (1 / (p : ℝ)) :=
            hsub_sq.trans_eq (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / (2 * Real.log x)) * 64 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsq_ge2 : 2 ≤ Real.sqrt x := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
              exact Real.sqrt_le_sqrt (by linarith)
            have hsq_le_x : Real.sqrt x ≤ x := by
              nlinarith [Real.sq_sqrt hx_pos.le, Real.sqrt_nonneg x]
            have hioc := AnalyticNumberTheory.sum_inv_primes_Ioc_le hsq_ge2 hsq_le_x
            have hdiv2 : Real.log x / (Real.log x / 2) = 2 := by field_simp [hlogx.ne']
            have hl2 : Real.log (Real.log x / Real.log (Real.sqrt x)) = Real.log 2 := by
              rw [Real.log_sqrt hx_pos.le, hdiv2]
            have hlog2_lt : Real.log 2 ≤ 1 :=
              (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
            have hlog_sq_ge : 1 / 2 ≤ Real.log (Real.sqrt x) := by
              rw [Real.log_sqrt hx_pos.le]; linarith
            have h30 : 30 / Real.log (Real.sqrt x) ≤ 60 := by
              rw [div_le_iff₀ (by linarith)]; linarith
            dsimp [P_sq]; linarith
        _ = 32 / Real.log x := by ring
    have hsum_p3 : ∑ p ∈ Nat.primesLE N₂, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ Z32 := by
      have hterm_eq : ∀ p ∈ Nat.primesLE N₂,
          (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) = (((p - 1 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
        intro p hp
        have hp_pr := Nat.prime_of_mem_primesLE hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
        have hp1 : (((p - 1 : ℕ) : ℝ) + 1) = (p : ℝ) := by
          have : p - 1 + 1 = p := Nat.sub_add_cancel hp_pr.pos
          exact_mod_cast this
        rw [hp1, Real.rpow_neg hp_pos.le,
          show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp_pos, Real.rpow_one,
          ← Real.sqrt_eq_rpow, one_div]
      rw [Finset.sum_congr rfl hterm_eq]
      have hinj : Set.InjOn (fun p : ℕ ↦ p - 1) (Nat.primesLE N₂) := by
        intro a ha b hb hab
        dsimp only at hab
        have := (Nat.prime_of_mem_primesLE ha).pos
        have := (Nat.prime_of_mem_primesLE hb).pos
        omega
      have himg := Finset.sum_image (f := fun j : ℕ ↦ ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))) hinj
      rw [← himg]
      exact (hhas32.summable.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans
        (hhas32.tsum_eq.le.trans (le_max_right _ _))
    calc ‖S_p2 t‖
        ≤ ∑ p ∈ Nat.primesLE N₂, ∑ m ∈ Finset.Icc 2 (p.log N₂),
            ‖(γ_n (p ^ m) : ℂ) * ((p ^ m : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ p ∈ Nat.primesLE N₂,
            (γ_n (p ^ 2) + (4 / Real.log x) * ((1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)))) :=
          Finset.sum_le_sum hsplit_23
      _ = (∑ p ∈ Nat.primesLE N₂, γ_n (p ^ 2)) +
            (4 / Real.log x) * ∑ p ∈ Nat.primesLE N₂, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 32 / Real.log x + (4 / Real.log x) * Z32 :=
          add_le_add hsum_p2 (mul_le_mul_of_nonneg_left hsum_p3 (by positivity))
      _ = (32 + 4 * Z32) / Real.log x := by ring
  -- Combine `S_p1`, `S_p2`, and `R_tail`.
  have hcA : Continuous (selbergFullCosineApprox x) := by
    unfold selbergFullCosineApprox
    fun_prop
  have hcDiff_pow : Continuous
      (fun t : ℝ ↦ |selbergFullCosineApprox x t - selbergRawPoly N₁ t| ^ (2 * q)) :=
    ((hcA.sub (continuous_selbergRawPoly N₁)).abs).pow (2 * q)
  have hcSp1_pow : Continuous (fun t : ℝ ↦ ‖S_p1 t‖ ^ (2 * q)) :=
    ((continuous_finsetSum _ fun p hp ↦
      continuous_const.mul (continuous_natCast_cpow_neg_I_mul
        (Nat.prime_of_mem_primesLE hp).pos)).norm).pow (2 * q)
  have hpt_comb : ∀ t : ℝ,
      |selbergFullCosineApprox x t - selbergRawPoly N₁ t| ^ (2 * q) ≤
        (4 : ℝ) ^ (2 * q) * (‖S_p1 t‖ ^ (2 * q) + (C_pt / Real.log x) ^ (2 * q)) := fun t ↦ by
    have htri : |selbergFullCosineApprox x t - selbergRawPoly N₁ t| ≤
        ‖S_p1 t‖ + C_pt / Real.log x := by
      have heq : selbergFullCosineApprox x t - selbergRawPoly N₁ t = R_ramp t + R_tail t := by
        dsimp [R_tail]; ring
      have h1 := (abs_add_le (R_ramp t) (R_tail t)).trans
        (add_le_add ((hR_ramp_le t).trans (norm_add_le _ _)) (hR_tail_bd t))
      rw [← heq] at h1
      have h2 := hSp2_pt t
      have h3 : (32 + 4 * Z32) / Real.log x + 4 / Real.log x = C_pt / Real.log x := by
        dsimp [C_pt]; ring
      linarith
    have hpow := (pow_le_pow_left₀ (abs_nonneg _) htri (2 * q)).trans
      (add_pow_le_two_pow_mul (norm_nonneg _) (by positivity) (2 * q))
    have h24 : (2 : ℝ) ^ (2 * q) ≤ (4 : ℝ) ^ (2 * q) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (2 * q)
    exact hpow.trans (mul_le_mul_of_nonneg_right h24 (by positivity))
  have hint_le := intervalIntegral.integral_mono_on (μ := volume) (by linarith : T ≤ 2 * T)
    (hcDiff_pow.intervalIntegrable (μ := volume) T (2 * T))
    (((hcSp1_pow.add continuous_const).const_mul
      ((4 : ℝ) ^ (2 * q))).intervalIntegrable (μ := volume) T (2 * T))
    fun t _ ↦ hpt_comb t
  rw [intervalIntegral.integral_const_mul] at hint_le
  dsimp only [Pi.add_apply] at hint_le
  rw [intervalIntegral.integral_add (hcSp1_pow.intervalIntegrable (μ := volume) T (2 * T))
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hint_le
  calc (∫ t in T..(2 * T), |selbergFullCosineApprox x t - selbergRawPoly N₁ t| ^ (2 * q))
      ≤ (4 : ℝ) ^ (2 * q) *
          (9 * (q.factorial : ℝ) * (32 : ℝ) ^ q * T / (Real.log x) ^ (2 * q) +
            (2 * T - T) * (C_pt / Real.log x) ^ (2 * q)) :=
        hint_le.trans (mul_le_mul_of_nonneg_left (add_le_add hSp1_int le_rfl) (by positivity))
    _ = (4 : ℝ) ^ (2 * q) *
          (9 * (q.factorial : ℝ) * (32 : ℝ) ^ q + C_pt ^ (2 * q)) *
          T / (Real.log x) ^ (2 * q) := by
        rw [div_pow]; ring
    _ ≤ C_q * T / (Real.log x) ^ (2 * q) := by
        dsimp [C_q]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith

end PaperLib.LSeries

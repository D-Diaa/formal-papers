/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.PushSumConsensus.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbed Push-Sum Consensus Dynamics, Running-Sum Bounds, and Convergence Rates

Perturbed push-sum trajectories, exact algebraic decompositions, Nedić–Olshevsky consensus error
bounds, deterministic and $L^1(P)$ running-sum bounds, pointwise and $L^2(P)$ $O(t^{-1/2})$
consensus rates, and a concrete 3-vertex switching-digraph witness:

1. **Perturbed push-sum trajectory, ratio estimate, and network average**:
   `PaperLib.Optimization.perturbedPushSumX`, `PaperLib.Optimization.pushSumRatio`, and
   `PaperLib.Optimization.networkAvg`, with exact backward-transition expansions
   `PaperLib.Optimization.perturbedPushSumX_eq`,
   `PaperLib.Optimization.networkAvg_perturbedPushSumX_eq`, and
   `PaperLib.Optimization.pushSumRatio_sub_networkAvg_eq` in terms of `PaperLib.Matrix.rightProd`.
2. **Nedić–Olshevsky perturbed push-sum consensus bounds**:
   `PaperLib.Optimization.norm_pushSumRatio_sub_networkAvg_le` under explicit `(δ, lam)`
   contraction hypotheses, together with
   `PaperLib.Optimization.norm_pushSumRatio_sub_networkAvg_le_of_window` and
   `PaperLib.Optimization.exists_contraction_norm_pushSumRatio_sub_networkAvg_le` under uniform
   joint strong connectivity (`Digraph.IsUniformlyJointlyStronglyConnected`) and push-sum weight
   lower bounds.
3. **Running-sum consensus error bounds (deterministic and in expectation)**:
   `PaperLib.Optimization.sum_norm_pushSumRatio_sub_networkAvg_le` (both
   `2 * D * m / (1 - lam) * √τ` and `(2 * D) * m / (1 - lam) * (1 + √τ)` forms, on `Finset.range τ`
   and `Finset.Icc 1 τ`) and its Bochner expectation counterpart
   `PaperLib.Optimization.integral_sum_norm_pushSumRatio_sub_networkAvg_le` over any probability
   space.
4. **Pointwise and $L^2(P)$ $O(t^{-1/2})$ consensus rates**:
   `PaperLib.Optimization.norm_pushSumRatio_sub_networkAvg_le_inv_sqrt` and
   `PaperLib.Optimization.eLpNorm_pushSumRatio_sub_networkAvg_le_inv_sqrt`.
5. **Periodic 3-vertex switching-digraph witness**:
   a concrete 3-vertex switching-digraph `example` witness using `Digraph.cycleStepFinThree` and
   `Digraph.isUniformlyJointlyStronglyConnected_cycleStepFinThree`, showing non-preconnectivity of
   every snapshot and non-row-stochasticity of
   `PaperLib.Digraph.pushSumMatrix (Digraph.cycleStepFinThree 0)` alongside geometric and
   $O(t^{-1/2})$ consensus convergence.

## Main declarations

- `PaperLib.Optimization.perturbedPushSumX`, `PaperLib.Optimization.pushSumRatio`,
  `PaperLib.Optimization.networkAvg`
- `PaperLib.Optimization.perturbedPushSumX_eq`,
  `PaperLib.Optimization.networkAvg_perturbedPushSumX_eq`,
  `PaperLib.Optimization.pushSumRatio_sub_networkAvg_eq`
- `PaperLib.Optimization.norm_pushSumRatio_sub_networkAvg_le`,
  `PaperLib.Optimization.norm_pushSumRatio_sub_networkAvg_le_of_window`,
  `PaperLib.Optimization.exists_contraction_norm_pushSumRatio_sub_networkAvg_le`
- `PaperLib.Optimization.sum_norm_pushSumRatio_sub_networkAvg_le`,
  `PaperLib.Optimization.sum_norm_pushSumRatio_sub_networkAvg_le_one_add_sqrt`,
  `PaperLib.Optimization.sum_Icc_norm_pushSumRatio_sub_networkAvg_le`,
  `PaperLib.Optimization.integral_sum_norm_pushSumRatio_sub_networkAvg_le`
- `PaperLib.Optimization.norm_pushSumRatio_sub_networkAvg_le_inv_sqrt`,
  `PaperLib.Optimization.eLpNorm_pushSumRatio_sub_networkAvg_le_inv_sqrt`,
  `PaperLib.Optimization.eLpNorm_pushSumRatio_sub_networkAvg_le_inv_sqrt_of_memLp`

## References

- X. Chen, L. Huang, K. Ding, S. Dey, and L. Shi, *Privacy-Preserving Push-Sum Average Consensus
  via State Decomposition*, IEEE Transactions on Automatic Control (2023),
  DOI `10.1109/tac.2023.3256479`.
- A. Nedić, A. Olshevsky, and W. Shi, *Achieving Geometric Convergence for Distributed Optimization
  Over Time-Varying Graphs*, SIAM Journal on Optimization 27 (2017), no. 4, 2597–2633,
  DOI `10.1137/16m1084316`.
- E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, 1981,
  DOI `10.1007/0-387-32792-4`.
- V. I. Bogachev, *Measure Theory*, Springer, 2007, DOI `10.1007/978-3-540-34514-5`.
-/

public section

open BigOperators Finset MeasureTheory
open scoped ENNReal

namespace PaperLib.Optimization

private lemma finset_Icc_one_succ (t : ℕ) :
    Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
  ext s
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma sum_range_pow_le_inv_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, x ^ k ≤ (1 - x)⁻¹ := by
  rw [geom_sum_eq hx1.ne]
  have hne1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1.ne
  have hne2 : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.ne'
  have h1 : (x ^ n - 1) / (x - 1) = (1 - x ^ n) / (1 - x) := by
    rw [div_eq_div_iff hne1 hne2]
    ring
  rw [h1, ← one_div]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hx0 n)) (sub_pos.mpr hx1).le

private lemma sum_Icc_pow_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (a b u : ℕ)
    (hbu : b ≤ u) :
    ∑ s ∈ Finset.Icc a b, x ^ (u - s) ≤ (1 - x)⁻¹ := by
  have hinj : Set.InjOn (fun s ↦ u - s) (Finset.Icc a b : Set ℕ) := by
    intro s₁ hs₁ s₂ hs₂ heq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hs₁ hs₂
    dsimp only at heq
    omega
  have himg : (Finset.Icc a b).image (fun s ↦ u - s) ⊆ Finset.range (u + 1) := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨s, hs, rfl⟩
    rw [Finset.mem_Icc] at hs
    rw [Finset.mem_range]
    omega
  have hle : ∑ s ∈ Finset.Icc a b, x ^ (u - s) ≤ ∑ k ∈ Finset.range (u + 1), x ^ k :=
    Finset.sum_le_sum_of_injOn (fun s ↦ u - s) hinj himg
      (fun _ _ ↦ le_rfl) (fun k _ _ ↦ pow_nonneg hx0 k)
  exact hle.trans (sum_range_pow_le_inv_one_sub hx0 hx1 (u + 1))

private lemma inv_sqrt_le_two_mul_sub {s : ℕ} (hs : 1 ≤ s) :
    (Real.sqrt s)⁻¹ ≤ 2 * (Real.sqrt s - Real.sqrt ((s - 1 : ℕ) : ℝ)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub hs, Nat.cast_one]
  have hsqrt_le : Real.sqrt ((s - 1 : ℕ) : ℝ) ≤ Real.sqrt s :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le s 1))
  have hsub_nn : 0 ≤ Real.sqrt s - Real.sqrt ((s - 1 : ℕ) : ℝ) := sub_nonneg.mpr hsqrt_le
  have hdiff_sq : (Real.sqrt s + Real.sqrt ((s - 1 : ℕ) : ℝ)) *
      (Real.sqrt s - Real.sqrt ((s - 1 : ℕ) : ℝ)) = 1 := by
    have hsq1 : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs_pos.le
    have hsq2 : Real.sqrt ((s - 1 : ℕ) : ℝ) * Real.sqrt ((s - 1 : ℕ) : ℝ) =
        ((s - 1 : ℕ) : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc
      (Real.sqrt s + Real.sqrt ((s - 1 : ℕ) : ℝ)) *
          (Real.sqrt s - Real.sqrt ((s - 1 : ℕ) : ℝ))
        = Real.sqrt s * Real.sqrt s -
            Real.sqrt ((s - 1 : ℕ) : ℝ) * Real.sqrt ((s - 1 : ℕ) : ℝ) := by ring
      _ = (s : ℝ) - ((s : ℝ) - 1) := by rw [hsq1, hsq2, hcast]
      _ = 1 := by ring
  have hsum_le : Real.sqrt s + Real.sqrt ((s - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt s := by linarith
  have hmul : 1 ≤ Real.sqrt s * (2 * (Real.sqrt s - Real.sqrt ((s - 1 : ℕ) : ℝ))) := by
    calc
      1 = (Real.sqrt s + Real.sqrt ((s - 1 : ℕ) : ℝ)) *
          (Real.sqrt s - Real.sqrt ((s - 1 : ℕ) : ℝ)) := hdiff_sq.symm
      _ ≤ (2 * Real.sqrt s) * (Real.sqrt s - Real.sqrt ((s - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum_le hsub_nn
      _ = Real.sqrt s * (2 * (Real.sqrt s - Real.sqrt ((s - 1 : ℕ) : ℝ))) := by ring
  rw [← one_div, div_le_iff₀' hsqrt_pos]
  exact hmul

private lemma sum_Icc_inv_sqrt_le (τ : ℕ) :
    ∑ s ∈ Finset.Icc 1 τ, (Real.sqrt s)⁻¹ ≤ 2 * Real.sqrt τ := by
  have htel : ∀ n : ℕ,
      ∑ s ∈ Finset.Icc 1 n, (2 * Real.sqrt s - 2 * Real.sqrt ((s - 1 : ℕ) : ℝ)) =
        2 * Real.sqrt n := by
    intro n
    induction n with
    | zero => simp
    | @succ n' ih =>
      rw [finset_Icc_one_succ n', Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
      ring
  have hterm : ∑ s ∈ Finset.Icc 1 τ, (Real.sqrt s)⁻¹ ≤
      ∑ s ∈ Finset.Icc 1 τ, (2 * Real.sqrt s - 2 * Real.sqrt ((s - 1 : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have h := inv_sqrt_le_two_mul_sub hs1
    linarith
  exact hterm.trans_eq (htel τ)

private lemma nat_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (q : ℕ) :
    (q : ℝ) * x ^ q ≤ x / (1 - x) := by
  cases q with
  | zero =>
    simp only [Nat.cast_zero, pow_zero, mul_one]
    exact div_nonneg hx0 (sub_pos.mpr hx1).le
  | succ k =>
    have hsum : ((k + 1 : ℕ) : ℝ) * x ^ k ≤ ∑ j ∈ Finset.range (k + 1), x ^ j := by
      have hconst : ∑ _j ∈ Finset.range (k + 1), x ^ k = ((k + 1 : ℕ) : ℝ) * x ^ k := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← hconst]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      exact pow_le_pow_of_le_one hx0 hx1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hgeom : ∑ j ∈ Finset.range (k + 1), x ^ j ≤ (1 - x)⁻¹ :=
      sum_range_pow_le_inv_one_sub hx0 hx1 (k + 1)
    calc
      ((k + 1 : ℕ) : ℝ) * x ^ (k + 1) = x * (((k + 1 : ℕ) : ℝ) * x ^ k) := by
        rw [pow_succ']
        ring
      _ ≤ x * (1 - x)⁻¹ := mul_le_mul_of_nonneg_left (hsum.trans hgeom) hx0
      _ = x / (1 - x) := (div_eq_mul_inv x (1 - x)).symm

private lemma pow_le_div_sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {q : ℕ} (hq : 1 ≤ q) :
    x ^ q ≤ (x / (1 - x)) / Real.sqrt q := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq_ge : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hsqrt_le : Real.sqrt q ≤ q :=
    Real.sqrt_le_iff.mpr ⟨hq_pos.le, by nlinarith⟩
  rw [le_div_iff₀ hsqrt_pos]
  calc
    x ^ q * Real.sqrt q ≤ x ^ q * q := mul_le_mul_of_nonneg_left hsqrt_le (pow_nonneg hx0 q)
    _ = (q : ℝ) * x ^ q := mul_comm _ _
    _ ≤ x / (1 - x) := nat_mul_pow_le hx0 hx1 q

private lemma sum_Icc_pow_div_sqrt_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ Finset.Icc 1 t, x ^ (t - s) / Real.sqrt s ≤ (2 / (1 - x) ^ 2) / Real.sqrt t := by
  let h : ℕ := t / 2
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hsqrt_t_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have h1sub_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hsplit : ∑ s ∈ Finset.Icc 1 t, x ^ (t - s) / Real.sqrt s =
      (∑ s ∈ Finset.Icc 1 h, x ^ (t - s) / Real.sqrt s) +
        (∑ s ∈ Finset.Icc (h + 1) t, x ^ (t - s) / Real.sqrt s) := by
    have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) t) :=
      Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
        rw [Finset.mem_Icc] at hs1 hs2
        omega
    have hunion : Finset.Icc 1 h ∪ Finset.Icc (h + 1) t = Finset.Icc 1 t := by
      ext s
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    rw [← hunion, Finset.sum_union hdisj]
  have hfirst : ∑ s ∈ Finset.Icc 1 h, x ^ (t - s) / Real.sqrt s ≤
      (2 * x / (1 - x) ^ 2) / Real.sqrt t := by
    rcases Nat.eq_zero_or_pos h with hh0 | hh_pos
    · rw [hh0]
      simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty]
      positivity
    · let q : ℕ := t - h
      have hq_pos : 1 ≤ q := by omega
      have hq_real_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
      have hsqrt_q_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_real_pos
      have hterm1 : ∀ s ∈ Finset.Icc 1 h,
          x ^ (t - s) / Real.sqrt s ≤ x ^ q * x ^ (h - s) := fun s hs ↦ by
        rw [Finset.mem_Icc] at hs
        have hs_ge : (1 : ℝ) ≤ Real.sqrt s := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hs.1)
        have hdiv_le : x ^ (t - s) / Real.sqrt s ≤ x ^ (t - s) :=
          div_le_self (pow_nonneg hx0 _) hs_ge
        have hexp : t - s = q + (h - s) := by omega
        nth_rw 2 [hexp] at hdiv_le
        rw [pow_add] at hdiv_le
        exact hdiv_le
      have hsum1 : ∑ s ∈ Finset.Icc 1 h, x ^ (t - s) / Real.sqrt s ≤ x ^ q * (1 - x)⁻¹ := by
        calc
          ∑ s ∈ Finset.Icc 1 h, x ^ (t - s) / Real.sqrt s
            ≤ ∑ s ∈ Finset.Icc 1 h, x ^ q * x ^ (h - s) := Finset.sum_le_sum hterm1
          _ = x ^ q * ∑ s ∈ Finset.Icc 1 h, x ^ (h - s) := (Finset.mul_sum _ _ _).symm
          _ ≤ x ^ q * (1 - x)⁻¹ :=
              mul_le_mul_of_nonneg_left (sum_Icc_pow_sub_le hx0 hx1 1 h h le_rfl)
                (pow_nonneg hx0 q)
      have hq_bound : x ^ q ≤ (x / (1 - x)) / Real.sqrt q :=
        pow_le_div_sqrt hx0 hx1 hq_pos
      have hsqrt_tq : Real.sqrt t ≤ 2 * Real.sqrt q := by
        have ht_le_4q : (t : ℝ) ≤ 4 * (q : ℝ) := by
          have : t ≤ 4 * q := by omega
          exact_mod_cast this
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt q),
          show (2 * Real.sqrt q) ^ 2 = 4 * (Real.sqrt q * Real.sqrt q) by ring,
          Real.mul_self_sqrt hq_real_pos.le]
        exact Real.sqrt_le_sqrt ht_le_4q
      have hinv_q : (Real.sqrt q)⁻¹ ≤ 2 / Real.sqrt t := by
        rw [← one_div, div_le_div_iff₀ hsqrt_q_pos hsqrt_t_pos]
        linarith
      calc
        ∑ s ∈ Finset.Icc 1 h, x ^ (t - s) / Real.sqrt s
          ≤ x ^ q * (1 - x)⁻¹ := hsum1
        _ ≤ ((x / (1 - x)) / Real.sqrt q) * (1 - x)⁻¹ :=
            mul_le_mul_of_nonneg_right hq_bound (inv_nonneg.mpr h1sub_pos.le)
        _ = (x / (1 - x) ^ 2) * (Real.sqrt q)⁻¹ := by
            field_simp [h1sub_pos.ne', hsqrt_q_pos.ne']
        _ ≤ (x / (1 - x) ^ 2) * (2 / Real.sqrt t) :=
            mul_le_mul_of_nonneg_left hinv_q (by positivity)
        _ = (2 * x / (1 - x) ^ 2) / Real.sqrt t := by
            field_simp [h1sub_pos.ne', hsqrt_t_pos.ne']
  have hsecond : ∑ s ∈ Finset.Icc (h + 1) t, x ^ (t - s) / Real.sqrt s ≤
      (2 / (1 - x)) / Real.sqrt t := by
    have hterm2 : ∀ s ∈ Finset.Icc (h + 1) t,
        x ^ (t - s) / Real.sqrt s ≤ (2 / Real.sqrt t) * x ^ (t - s) := fun s hs ↦ by
      rw [Finset.mem_Icc] at hs
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
      have hsqrt_s_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
      have ht_le_4s : (t : ℝ) ≤ 4 * (s : ℝ) := by
        have : t ≤ 4 * s := by omega
        exact_mod_cast this
      have hsqrt_ts : Real.sqrt t ≤ 2 * Real.sqrt s := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt s),
          show (2 * Real.sqrt s) ^ 2 = 4 * (Real.sqrt s * Real.sqrt s) by ring,
          Real.mul_self_sqrt hs_pos.le]
        exact Real.sqrt_le_sqrt ht_le_4s
      have hinv_s : (Real.sqrt s)⁻¹ ≤ 2 / Real.sqrt t := by
        rw [← one_div, div_le_div_iff₀ hsqrt_s_pos hsqrt_t_pos]
        linarith
      rw [div_eq_mul_inv, mul_comm (x ^ (t - s))]
      exact mul_le_mul_of_nonneg_right hinv_s (pow_nonneg hx0 _)
    calc
      ∑ s ∈ Finset.Icc (h + 1) t, x ^ (t - s) / Real.sqrt s
        ≤ ∑ s ∈ Finset.Icc (h + 1) t, (2 / Real.sqrt t) * x ^ (t - s) :=
          Finset.sum_le_sum hterm2
      _ = (2 / Real.sqrt t) * ∑ s ∈ Finset.Icc (h + 1) t, x ^ (t - s) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / Real.sqrt t) * (1 - x)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_Icc_pow_sub_le hx0 hx1 (h + 1) t t le_rfl)
            (by positivity)
      _ = (2 / (1 - x)) / Real.sqrt t := by
          field_simp [h1sub_pos.ne', hsqrt_t_pos.ne']
  have hcombine : (2 * x / (1 - x) ^ 2) / Real.sqrt t + (2 / (1 - x)) / Real.sqrt t =
      (2 / (1 - x) ^ 2) / Real.sqrt t := by
    field_simp [h1sub_pos.ne', hsqrt_t_pos.ne']
    ring
  rw [hsplit]
  exact (add_le_add hfirst hsecond).trans_eq hcombine

private lemma aestronglyMeasurable_sum_fn {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup F] {ι : Type*} (s : Finset ι) {f : ι → Ω → F}
    (hf : ∀ k ∈ s, AEStronglyMeasurable (f k) P) :
    AEStronglyMeasurable (fun ω ↦ ∑ k ∈ s, f k ω) P := by
  have h : (fun ω ↦ ∑ k ∈ s, f k ω) = ∑ k ∈ s, f k := by
    ext ω
    simp
  rw [h]
  exact Finset.aestronglyMeasurable_sum s hf

private lemma integrable_sum {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup F] {ι : Type*} (s : Finset ι)
    {f : ι → Ω → F} (hf : ∀ k ∈ s, Integrable (f k) P) :
    Integrable (fun ω ↦ ∑ k ∈ s, f k ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero Ω F P
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma integral_sum {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι)
    {f : ι → Ω → F} (hf : ∀ k ∈ s, Integrable (f k) P) :
    ∫ ω, (∑ k ∈ s, f k ω) ∂P = ∑ k ∈ s, ∫ ω, f k ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum s fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

/-! ### 1. Perturbed push-sum trajectories and exact algebraic expansions -/

section AlgebraicExpansion

variable {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Perturbed push-sum trajectory `x 0 = x₀`,
`x (t + 1) i = (∑ j, A t i j • x t j) + ε (t + 1) i` over a real module `E`. -/
@[expose] def perturbedPushSumX (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (x₀ : Fin m → E)
    (ε : ℕ → Fin m → E) : ℕ → Fin m → E
  | 0 => x₀
  | t + 1 => fun i ↦ (∑ j, A t i j • perturbedPushSumX A x₀ ε t j) + ε (t + 1) i

/-- Initial condition `perturbedPushSumX A x₀ ε 0 = x₀`. -/
@[simp] theorem perturbedPushSumX_zero (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (x₀ : Fin m → E)
    (ε : ℕ → Fin m → E) :
    perturbedPushSumX A x₀ ε 0 = x₀ :=
  rfl

/-- Step recurrence for `PaperLib.Optimization.perturbedPushSumX`. -/
@[simp] theorem perturbedPushSumX_succ (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (x₀ : Fin m → E)
    (ε : ℕ → Fin m → E) (t : ℕ) (i : Fin m) :
    perturbedPushSumX A x₀ ε (t + 1) i =
      (∑ j, A t i j • perturbedPushSumX A x₀ ε t j) + ε (t + 1) i :=
  rfl

/-- Push-sum ratio estimate `(pushSumWeight A (t + 1) i)⁻¹ • ∑ j, A t i j • x t j`. -/
@[expose] noncomputable def pushSumRatio (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (x : ℕ → Fin m → E)
    (t : ℕ) (i : Fin m) : E :=
  (pushSumWeight A (t + 1) i)⁻¹ • ∑ j, A t i j • x t j

/-- Definitional unfolding of `PaperLib.Optimization.pushSumRatio`. -/
lemma pushSumRatio_def (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (x : ℕ → Fin m → E)
    (t : ℕ) (i : Fin m) :
    pushSumRatio A x t i = (pushSumWeight A (t + 1) i)⁻¹ • ∑ j, A t i j • x t j :=
  rfl

/-- Evaluation of `PaperLib.Optimization.pushSumRatio`. -/
@[simp, grind =] theorem pushSumRatio_apply (A : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Fin m → E) (t : ℕ) (i : Fin m) :
    pushSumRatio A x t i = (pushSumWeight A (t + 1) i)⁻¹ • ∑ j, A t i j • x t j :=
  rfl

/-- Network average `(m : ℝ)⁻¹ • ∑ j, x j` of a configuration `x : Fin m → E`. -/
@[expose] noncomputable def networkAvg (x : Fin m → E) : E :=
  (m : ℝ)⁻¹ • ∑ j, x j

/-- Definitional unfolding of `PaperLib.Optimization.networkAvg`. -/
lemma networkAvg_def (x : Fin m → E) :
    networkAvg x = (m : ℝ)⁻¹ • ∑ j, x j :=
  rfl

/-- Evaluation of `PaperLib.Optimization.networkAvg`. -/
@[simp, grind =] theorem networkAvg_apply (x : Fin m → E) :
    networkAvg x = (m : ℝ)⁻¹ • ∑ j, x j :=
  rfl

private lemma sum_mat_smul_rightProd (A : ℕ → Matrix (Fin m) (Fin m) ℝ) {t s : ℕ} (hst : s ≤ t)
    (y : Fin m → E) (i : Fin m) :
    (∑ k, A t i k • ∑ j, Matrix.rightProd A t s k j • y j) =
      ∑ j, Matrix.rightProd A (t + 1) s i j • y j := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, ← Matrix.mul_apply, ← Matrix.rightProd_succ A hst]

private lemma sum_mat_smul_Icc_rightProd (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (t : ℕ)
    (ε : ℕ → Fin m → E) (i : Fin m) :
    (∑ k, A t i k • ∑ s ∈ Finset.Icc 1 t, ∑ j, Matrix.rightProd A t s k j • ε s j) =
      ∑ s ∈ Finset.Icc 1 t, ∑ j, Matrix.rightProd A (t + 1) s i j • ε s j := by
  simp_rw [Finset.smul_sum (r := A t i _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have h := sum_mat_smul_rightProd A (Finset.mem_Icc.mp hs).2 (ε s) i
  simp_rw [Finset.smul_sum] at h
  exact h

/-- **Exact algebraic expansion of `perturbedPushSumX`**:
`x t i = (∑ j, rightProd A t 0 i j • x₀ j) +`
`∑ s ∈ Finset.Icc 1 t, ∑ j, rightProd A t s i j • ε s j`. -/
theorem perturbedPushSumX_eq (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (x₀ : Fin m → E)
    (ε : ℕ → Fin m → E) (t : ℕ) (i : Fin m) :
    perturbedPushSumX A x₀ ε t i =
      (∑ j, Matrix.rightProd A t 0 i j • x₀ j) +
        ∑ s ∈ Finset.Icc 1 t, ∑ j, Matrix.rightProd A t s i j • ε s j := by
  induction t generalizing i with
  | zero =>
    simp [Matrix.one_apply]
  | @succ t ih =>
    rw [perturbedPushSumX_succ]
    have hsplit : (∑ k, A t i k • perturbedPushSumX A x₀ ε t k) =
        (∑ k, A t i k • ∑ j, Matrix.rightProd A t 0 k j • x₀ j) +
          ∑ k, A t i k • ∑ s ∈ Finset.Icc 1 t, ∑ j, Matrix.rightProd A t s k j • ε s j := by
      simp_rw [ih, smul_add, Finset.sum_add_distrib]
    have hlast : ε (t + 1) i =
        ∑ j, Matrix.rightProd A (t + 1) (t + 1) i j • ε (t + 1) j := by
      simp [Matrix.one_apply]
    rw [hsplit, sum_mat_smul_rightProd A (Nat.zero_le t) x₀ i,
      sum_mat_smul_Icc_rightProd A t ε i, hlast, finset_Icc_one_succ t, Finset.sum_insert (by simp)]
    abel

private lemma sum_row_smul_perturbedPushSumX (A : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (x₀ : Fin m → E) (ε : ℕ → Fin m → E) (t : ℕ) (i : Fin m) :
    (∑ k, A t i k • perturbedPushSumX A x₀ ε t k) =
      (∑ j, Matrix.rightProd A (t + 1) 0 i j • x₀ j) +
        ∑ s ∈ Finset.Icc 1 t, ∑ j, Matrix.rightProd A (t + 1) s i j • ε s j := by
  simp_rw [perturbedPushSumX_eq, smul_add, Finset.sum_add_distrib]
  rw [sum_mat_smul_rightProd A (Nat.zero_le t) x₀ i, sum_mat_smul_Icc_rightProd A t ε i]

/-- **Exact network-average expansion**: for column-stochastic `A t`,
`networkAvg (x t) = (m : ℝ)⁻¹ • ∑ j, x₀ j + ∑ s ∈ Finset.Icc 1 t, (m : ℝ)⁻¹ • ∑ j, ε s j`. -/
theorem networkAvg_perturbedPushSumX_eq {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ k, A k ∈ Matrix.colStochastic ℝ (Fin m)) (x₀ : Fin m → E)
    (ε : ℕ → Fin m → E) (t : ℕ) :
    networkAvg (perturbedPushSumX A x₀ ε t) =
      (m : ℝ)⁻¹ • ∑ j, x₀ j + ∑ s ∈ Finset.Icc 1 t, (m : ℝ)⁻¹ • ∑ j, ε s j := by
  rw [networkAvg_apply]
  have hsum_x : (∑ i, perturbedPushSumX A x₀ ε t i) =
      (∑ j, x₀ j) + ∑ s ∈ Finset.Icc 1 t, ∑ j, ε s j := by
    simp_rw [perturbedPushSumX_eq, Finset.sum_add_distrib]
    have h0 : (∑ i, ∑ j, Matrix.rightProd A t 0 i j • x₀ j) = ∑ j, x₀ j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul, Matrix.sum_col_rightProd hA t 0 j, one_smul]
    have hε : (∑ i, ∑ s ∈ Finset.Icc 1 t, ∑ j, Matrix.rightProd A t s i j • ε s j) =
        ∑ s ∈ Finset.Icc 1 t, ∑ j, ε s j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul, Matrix.sum_col_rightProd hA t s j, one_smul]
    rw [h0, hε]
  rw [hsum_x, smul_add]
  simp_rw [Finset.smul_sum]

end AlgebraicExpansion

/-! ### 2. Nedić–Olshevsky perturbed push-sum consensus bounds -/

section ConsensusBounds

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact difference identity between `pushSumRatio A x t i` and `networkAvg (x t)` for
column-stochastic `A`. -/
theorem pushSumRatio_sub_networkAvg_eq {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ k, A k ∈ Matrix.colStochastic ℝ (Fin m)) (x₀ : Fin m → E)
    (ε : ℕ → Fin m → E) (t : ℕ) (i : Fin m) :
    pushSumRatio A (perturbedPushSumX A x₀ ε) t i -
        networkAvg (perturbedPushSumX A x₀ ε t) =
      (∑ j, (Matrix.rightProd A (t + 1) 0 i j / pushSumWeight A (t + 1) i - (m : ℝ)⁻¹) • x₀ j) +
        ∑ s ∈ Finset.Icc 1 t,
          ∑ j, (Matrix.rightProd A (t + 1) s i j / pushSumWeight A (t + 1) i - (m : ℝ)⁻¹) •
            ε s j := by
  rw [pushSumRatio_apply, networkAvg_perturbedPushSumX_eq hA,
    sum_row_smul_perturbedPushSumX, smul_add]
  have hsmul0 : (pushSumWeight A (t + 1) i)⁻¹ •
        (∑ j, Matrix.rightProd A (t + 1) 0 i j • x₀ j) =
      ∑ j, (Matrix.rightProd A (t + 1) 0 i j / pushSumWeight A (t + 1) i) • x₀ j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, div_eq_inv_mul, mul_comm]
  have hsmulε : (pushSumWeight A (t + 1) i)⁻¹ •
        (∑ s ∈ Finset.Icc 1 t, ∑ j, Matrix.rightProd A (t + 1) s i j • ε s j) =
      ∑ s ∈ Finset.Icc 1 t,
        ∑ j, (Matrix.rightProd A (t + 1) s i j / pushSumWeight A (t + 1) i) • ε s j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, div_eq_inv_mul, mul_comm]
  rw [hsmul0, hsmulε, Finset.smul_sum]
  simp_rw [Finset.smul_sum, sub_smul, Finset.sum_sub_distrib]
  abel

/-- **Nedić–Olshevsky Perturbed Push-Sum Consensus Bound (`λ ^ (t + 1)` form)**:
under column-stochasticity of `A` and entrywise contraction rate `(8 / δ) * lam ^ (t - s)`
(`0 < δ`), for all `t : ℕ` and `i : Fin m`,
`‖pushSumRatio A x t i - networkAvg (x t)‖ ≤`
`(8 / δ) * (lam ^ (t + 1) * ∑ j, ‖x₀ j‖ + ∑ s ∈ Finset.Icc 1 t, lam ^ (t + 1 - s) * ∑ j, ‖ε s j‖)`.
-/
theorem norm_pushSumRatio_sub_networkAvg_le_succ
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {δ lam : ℝ} (_hδ : 0 < δ)
    (hA : ∀ t, A t ∈ Matrix.colStochastic ℝ (Fin m))
    (hcontract : ∀ s t : ℕ, s ≤ t → ∀ i j : Fin m,
      |Matrix.rightProd A t s i j / pushSumWeight A t i - (m : ℝ)⁻¹| ≤
        (8 / δ) * lam ^ (t - s))
    (x₀ : Fin m → E) (ε : ℕ → Fin m → E) (t : ℕ) (i : Fin m) :
    ‖pushSumRatio A (perturbedPushSumX A x₀ ε) t i -
        networkAvg (perturbedPushSumX A x₀ ε t)‖ ≤
      (8 / δ) * (lam ^ (t + 1) * ∑ j, ‖x₀ j‖ +
        ∑ s ∈ Finset.Icc 1 t, lam ^ (t + 1 - s) * ∑ j, ‖ε s j‖) := by
  rw [pushSumRatio_sub_networkAvg_eq hA]
  have h0 : ‖∑ j, (Matrix.rightProd A (t + 1) 0 i j / pushSumWeight A (t + 1) i -
        (m : ℝ)⁻¹) • x₀ j‖ ≤
      (8 / δ) * (lam ^ (t + 1) * ∑ j, ‖x₀ j‖) := by
    calc
      ‖∑ j, (Matrix.rightProd A (t + 1) 0 i j / pushSumWeight A (t + 1) i -
            (m : ℝ)⁻¹) • x₀ j‖
        ≤ ∑ j, ‖(Matrix.rightProd A (t + 1) 0 i j / pushSumWeight A (t + 1) i -
            (m : ℝ)⁻¹) • x₀ j‖ := norm_sum_le _ _
      _ = ∑ j, |Matrix.rightProd A (t + 1) 0 i j / pushSumWeight A (t + 1) i -
            (m : ℝ)⁻¹| * ‖x₀ j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j, ((8 / δ) * lam ^ (t + 1)) * ‖x₀ j‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hc := hcontract 0 (t + 1) (Nat.zero_le (t + 1)) i j
          rw [Nat.sub_zero] at hc
          exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ = (8 / δ) * (lam ^ (t + 1) * ∑ j, ‖x₀ j‖) := by
          rw [← Finset.mul_sum, mul_assoc]
  have hε : ‖∑ s ∈ Finset.Icc 1 t,
        ∑ j, (Matrix.rightProd A (t + 1) s i j / pushSumWeight A (t + 1) i - (m : ℝ)⁻¹) •
          ε s j‖ ≤
      (8 / δ) * ∑ s ∈ Finset.Icc 1 t, lam ^ (t + 1 - s) * ∑ j, ‖ε s j‖ := by
    calc
      ‖∑ s ∈ Finset.Icc 1 t,
            ∑ j, (Matrix.rightProd A (t + 1) s i j / pushSumWeight A (t + 1) i - (m : ℝ)⁻¹) •
              ε s j‖
        ≤ ∑ s ∈ Finset.Icc 1 t,
            ‖∑ j, (Matrix.rightProd A (t + 1) s i j / pushSumWeight A (t + 1) i - (m : ℝ)⁻¹) •
              ε s j‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ Finset.Icc 1 t,
            ∑ j, ‖(Matrix.rightProd A (t + 1) s i j / pushSumWeight A (t + 1) i - (m : ℝ)⁻¹) •
              ε s j‖ := Finset.sum_le_sum fun s _ ↦ norm_sum_le _ _
      _ = ∑ s ∈ Finset.Icc 1 t,
            ∑ j, |Matrix.rightProd A (t + 1) s i j / pushSumWeight A (t + 1) i - (m : ℝ)⁻¹| *
              ‖ε s j‖ := by
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ s ∈ Finset.Icc 1 t,
            ∑ j, ((8 / δ) * lam ^ (t + 1 - s)) * ‖ε s j‖ := by
          refine Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hst : s ≤ t + 1 := Nat.le_succ_of_le (Finset.mem_Icc.mp hs).2
          exact mul_le_mul_of_nonneg_right (hcontract s (t + 1) hst i j) (norm_nonneg _)
      _ = (8 / δ) * ∑ s ∈ Finset.Icc 1 t, lam ^ (t + 1 - s) * ∑ j, ‖ε s j‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.mul_sum, mul_assoc]
  exact (norm_add_le _ _).trans ((add_le_add h0 hε).trans_eq (mul_add _ _ _).symm)

/-- **Nedić–Olshevsky Perturbed Push-Sum Consensus Bound** (explicit `(δ, lam)` form):
`‖pushSumRatio A x t i - networkAvg (x t)‖ ≤`
`(8 / δ) * (lam ^ t * ∑ j, ‖x₀ j‖ + ∑ s ∈ Finset.Icc 1 t, lam ^ (t - s) * ∑ j, ‖ε s j‖)`. -/
theorem norm_pushSumRatio_sub_networkAvg_le
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {δ lam : ℝ} (hδ : 0 < δ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hA : ∀ t, A t ∈ Matrix.colStochastic ℝ (Fin m))
    (hcontract : ∀ s t : ℕ, s ≤ t → ∀ i j : Fin m,
      |Matrix.rightProd A t s i j / pushSumWeight A t i - (m : ℝ)⁻¹| ≤
        (8 / δ) * lam ^ (t - s))
    (x₀ : Fin m → E) (ε : ℕ → Fin m → E) (t : ℕ) (i : Fin m) :
    ‖pushSumRatio A (perturbedPushSumX A x₀ ε) t i -
        networkAvg (perturbedPushSumX A x₀ ε t)‖ ≤
      (8 / δ) * (lam ^ t * ∑ j, ‖x₀ j‖ +
        ∑ s ∈ Finset.Icc 1 t, lam ^ (t - s) * ∑ j, ‖ε s j‖) := by
  have hsucc := norm_pushSumRatio_sub_networkAvg_le_succ hδ hA hcontract x₀ ε t i
  have h8δ : 0 ≤ 8 / δ := div_nonneg (by norm_num) hδ.le
  refine hsucc.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) h8δ)
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hlam0 hlam1 (Nat.le_succ t))
      (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)
  · refine Finset.sum_le_sum fun s hs ↦ ?_
    have hst : s ≤ t := (Finset.mem_Icc.mp hs).2
    have hexp : t - s ≤ t + 1 - s := by omega
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hlam0 hlam1 hexp)
      (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)

/-- **Nedić–Olshevsky Perturbed Push-Sum Consensus Bound** (explicit window `B` digraph form):
for a `B`-strongly-connected switching digraph sequence `G : ℕ → Digraph (Fin m)` (`[NeZero m]`,
`1 ≤ B`) and column-stochastic matrices `A t` with diagonal and arc entries at least `(m : ℝ)⁻¹`,
the consensus bound holds with `δ = (m : ℝ)⁻¹ ^ (m * B)` and `lam = (1 - δ) ^ ((m * B : ℝ)⁻¹)`. -/
theorem norm_pushSumRatio_sub_networkAvg_le_of_window {B : ℕ} [NeZero m] (hB : 1 ≤ B)
    {G : ℕ → Digraph (Fin m)}
    (hG : ∀ k : ℕ, (Digraph.jointInterval G (k * B) ((k + 1) * B)).IsStronglyConnected)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ t, A t ∈ Matrix.colStochastic ℝ (Fin m))
    (hdiag : ∀ t i, (m : ℝ)⁻¹ ≤ A t i i)
    (hadj : ∀ t j i, (G t).Adj j i → (m : ℝ)⁻¹ ≤ A t i j)
    (x₀ : Fin m → E) (ε : ℕ → Fin m → E) (t : ℕ) (i : Fin m) :
    let δ : ℝ := (m : ℝ)⁻¹ ^ (m * B)
    let lam : ℝ := (1 - δ) ^ ((m * B : ℝ)⁻¹)
    ‖pushSumRatio A (perturbedPushSumX A x₀ ε) t i -
        networkAvg (perturbedPushSumX A x₀ ε t)‖ ≤
      (8 / δ) * (lam ^ t * ∑ j, ‖x₀ j‖ +
        ∑ s ∈ Finset.Icc 1 t, lam ^ (t - s) * ∑ j, ‖ε s j‖) := by
  obtain ⟨hδ_pos, hlam_nn, hlam_lt⟩ := delta_pos_and_contractionRate_mem_Ico m B hB
  exact norm_pushSumRatio_sub_networkAvg_le hδ_pos hlam_nn hlam_lt.le hA
    (fun s t hst i j ↦ abs_rightProd_div_pushSumWeight_sub_inv_le_eight hB hG hA hdiag hadj hst i j)
    x₀ ε t i

/-- **Nedić–Olshevsky Perturbed Push-Sum Consensus Bound** (`IsUniformlyJointlyStronglyConnected`
form): whenever `G : ℕ → Digraph (Fin m)` (`[NeZero m]`) is uniformly jointly strongly connected and
`A t` is column-stochastic with diagonal and arc entries at least `(m : ℝ)⁻¹`, there exist
`δ > 0` and `lam ∈ Set.Ico 0 1` satisfying the perturbed push-sum consensus bound for all `x₀`,
`ε`, `t`, and `i`. -/
theorem exists_contraction_norm_pushSumRatio_sub_networkAvg_le [NeZero m]
    {G : ℕ → Digraph (Fin m)} (hG : Digraph.IsUniformlyJointlyStronglyConnected G)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ t, A t ∈ Matrix.colStochastic ℝ (Fin m))
    (hdiag : ∀ t i, (m : ℝ)⁻¹ ≤ A t i i)
    (hadj : ∀ t j i, (G t).Adj j i → (m : ℝ)⁻¹ ≤ A t i j) :
    ∃ δ > 0, ∃ lam ∈ Set.Ico (0 : ℝ) 1,
      ∀ (x₀ : Fin m → E) (ε : ℕ → Fin m → E) (t : ℕ) (i : Fin m),
        ‖pushSumRatio A (perturbedPushSumX A x₀ ε) t i -
            networkAvg (perturbedPushSumX A x₀ ε t)‖ ≤
          (8 / δ) * (lam ^ t * ∑ j, ‖x₀ j‖ +
            ∑ s ∈ Finset.Icc 1 t, lam ^ (t - s) * ∑ j, ‖ε s j‖) := by
  obtain ⟨B, hB, hconn⟩ := Digraph.isUniformlyJointlyStronglyConnected_iff.mp hG
  have hblock : ∀ k : ℕ, (Digraph.jointInterval G (k * B) ((k + 1) * B)).IsStronglyConnected := by
    intro k
    rw [add_mul, one_mul]
    exact hconn (k * B)
  obtain ⟨hδ_pos, hlam_mem⟩ := delta_pos_and_contractionRate_mem_Ico m B hB
  refine ⟨(m : ℝ)⁻¹ ^ (m * B), hδ_pos,
    (1 - (m : ℝ)⁻¹ ^ (m * B)) ^ ((m * B : ℝ)⁻¹), hlam_mem, fun x₀ ε t i ↦ ?_⟩
  exact norm_pushSumRatio_sub_networkAvg_le_of_window hB hblock hA hdiag hadj x₀ ε t i

end ConsensusBounds

/-! ### 3. Running-sum consensus error bounds (deterministic and in expectation) -/

section RunningSum

private lemma sum_norm_le_mul_div_sqrt {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    {ε : ℕ → Fin m → E} {D : ℝ} {τ : ℕ}
    (hε : ∀ s ∈ Finset.Icc 1 τ, ∀ j : Fin m, ‖ε s j‖ ≤ D / Real.sqrt s)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 τ) :
    (∑ j : Fin m, ‖ε s j‖) ≤ (D * m) / Real.sqrt s := by
  calc
    ∑ j : Fin m, ‖ε s j‖ ≤ ∑ _j : Fin m, D / Real.sqrt s :=
      Finset.sum_le_sum fun j _ ↦ hε s hs j
    _ = m * (D / Real.sqrt s) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = (D * m) / Real.sqrt s := by ring

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma sum_range_pow_succ_mul_le {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (τ : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (∑ t ∈ Finset.range τ, lam ^ (t + 1) * a) ≤ (lam / (1 - lam)) * a := by
  have hpow : ∑ t ∈ Finset.range τ, lam ^ (t + 1) ≤ lam / (1 - lam) := by
    simp_rw [pow_succ']
    rw [← Finset.mul_sum, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub hlam0 hlam1 τ) hlam0
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hpow ha

private lemma sum_range_Icc_pow_mul_le {lam D : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hD : 0 ≤ D) (m τ : ℕ) {b : ℕ → ℝ}
    (hb : ∀ s ∈ Finset.Icc 1 τ, b s ≤ (D * m) / Real.sqrt s) :
    (∑ t ∈ Finset.range τ, ∑ s ∈ Finset.Icc 1 (t + 1), lam ^ (t + 1 - s) * b s) ≤
      (2 * D * m / (1 - lam)) * Real.sqrt τ := by
  have hinner : ∀ t ∈ Finset.range τ,
      (∑ s ∈ Finset.Icc 1 (t + 1), lam ^ (t + 1 - s) * b s) ≤
        ∑ s ∈ Finset.Icc 1 τ,
          (if s ≤ t + 1 then lam ^ (t + 1 - s) else 0) * ((D * m) / Real.sqrt s) := by
    intro t ht
    have ht_lt : t < τ := Finset.mem_range.mp ht
    have hsub : Finset.Icc 1 (t + 1) = (Finset.Icc 1 τ).filter (fun s ↦ s ≤ t + 1) := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    split_ifs with hst
    · exact mul_le_mul_of_nonneg_left (hb s hs) (pow_nonneg hlam0 _)
    · simp
  have hswap : (∑ t ∈ Finset.range τ,
        ∑ s ∈ Finset.Icc 1 τ,
          (if s ≤ t + 1 then lam ^ (t + 1 - s) else 0) * ((D * m) / Real.sqrt s)) =
      ∑ s ∈ Finset.Icc 1 τ,
        (∑ t ∈ Finset.range τ, if s ≤ t + 1 then lam ^ (t + 1 - s) else 0) *
          ((D * m) / Real.sqrt s) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_mul]
  have hgeom_s : ∀ s ∈ Finset.Icc 1 τ,
      (∑ t ∈ Finset.range τ, if s ≤ t + 1 then lam ^ (t + 1 - s) else 0) ≤ (1 - lam)⁻¹ := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hinj : Set.InjOn (fun t ↦ t + 1 - s)
        ((Finset.range τ).filter (fun t ↦ s ≤ t + 1) : Set ℕ) := by
      intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ht₁ ht₂
      dsimp only at heq
      omega
    have himg : ((Finset.range τ).filter (fun t ↦ s ≤ t + 1)).image (fun t ↦ t + 1 - s) ⊆
        Finset.range (τ + 1) := by
      intro k hk
      rw [Finset.mem_image] at hk
      rcases hk with ⟨t, ht, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
      omega
    rw [← Finset.sum_filter]
    have hle : (∑ t ∈ (Finset.range τ).filter (fun t ↦ s ≤ t + 1), lam ^ (t + 1 - s)) ≤
        ∑ k ∈ Finset.range (τ + 1), lam ^ k :=
      Finset.sum_le_sum_of_injOn (fun t ↦ t + 1 - s) hinj himg
        (fun _ _ ↦ le_rfl) (fun k _ _ ↦ pow_nonneg hlam0 k)
    exact hle.trans (sum_range_pow_le_inv_one_sub hlam0 hlam1 (τ + 1))
  calc
    ∑ t ∈ Finset.range τ, ∑ s ∈ Finset.Icc 1 (t + 1), lam ^ (t + 1 - s) * b s
      ≤ ∑ t ∈ Finset.range τ,
          ∑ s ∈ Finset.Icc 1 τ,
            (if s ≤ t + 1 then lam ^ (t + 1 - s) else 0) * ((D * m) / Real.sqrt s) :=
        Finset.sum_le_sum hinner
    _ = ∑ s ∈ Finset.Icc 1 τ,
          (∑ t ∈ Finset.range τ, if s ≤ t + 1 then lam ^ (t + 1 - s) else 0) *
            ((D * m) / Real.sqrt s) := hswap
    _ ≤ ∑ s ∈ Finset.Icc 1 τ, (1 - lam)⁻¹ * ((D * m) / Real.sqrt s) := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        exact mul_le_mul_of_nonneg_right (hgeom_s s hs) (by positivity)
    _ = ((D * m) / (1 - lam)) * ∑ s ∈ Finset.Icc 1 τ, (Real.sqrt s)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        ring
    _ ≤ ((D * m) / (1 - lam)) * (2 * Real.sqrt τ) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_sqrt_le τ) (by positivity)
    _ = (2 * D * m / (1 - lam)) * Real.sqrt τ := by ring

private lemma sum_range_consensus_scalar_bound {δ lam D : ℝ} (hδ : 0 < δ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hD : 0 ≤ D) (m τ : ℕ)
    {a : ℝ} (ha : 0 ≤ a) {b : ℕ → ℝ} (hb_nn : ∀ s, 0 ≤ b s)
    (hb : ∀ s ∈ Finset.Icc 1 τ, b s ≤ (D * m) / Real.sqrt s) :
    ∑ t ∈ Finset.range τ,
        (8 / δ) * (lam ^ (t + 1) * a + ∑ s ∈ Finset.Icc 1 t, lam ^ (t + 1 - s) * b s) ≤
      (8 / δ) * (lam / (1 - lam)) * a +
        (8 / δ) * (2 * D * m / (1 - lam)) * Real.sqrt τ := by
  have h8δ : 0 ≤ 8 / δ := div_nonneg (by norm_num) hδ.le
  have hterm1 := sum_range_pow_succ_mul_le hlam0 hlam1 τ a ha
  have hsub : (∑ t ∈ Finset.range τ, ∑ s ∈ Finset.Icc 1 t, lam ^ (t + 1 - s) * b s) ≤
      ∑ t ∈ Finset.range τ, ∑ s ∈ Finset.Icc 1 (t + 1), lam ^ (t + 1 - s) * b s := by
    refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro s hs
      rw [Finset.mem_Icc] at hs ⊢
      exact ⟨hs.1, Nat.le_succ_of_le hs.2⟩
    · intro s _ _
      exact mul_nonneg (pow_nonneg hlam0 _) (hb_nn s)
  have hterm2 := hsub.trans (sum_range_Icc_pow_mul_le hlam0 hlam1 hD m τ hb)
  calc
    ∑ t ∈ Finset.range τ,
        (8 / δ) * (lam ^ (t + 1) * a + ∑ s ∈ Finset.Icc 1 t, lam ^ (t + 1 - s) * b s)
      = (8 / δ) * ((∑ t ∈ Finset.range τ, lam ^ (t + 1) * a) +
          ∑ t ∈ Finset.range τ, ∑ s ∈ Finset.Icc 1 t, lam ^ (t + 1 - s) * b s) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (8 / δ) * ((lam / (1 - lam)) * a + (2 * D * m / (1 - lam)) * Real.sqrt τ) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) h8δ
    _ = (8 / δ) * (lam / (1 - lam)) * a + (8 / δ) * (2 * D * m / (1 - lam)) * Real.sqrt τ := by
          ring

/-- **Running-Sum Consensus Error Bound** (`√τ` form):
when perturbations satisfy `‖ε s j‖ ≤ D / Real.sqrt s` for `1 ≤ s ≤ τ`, the running sum of
consensus errors over `t ∈ Finset.range τ` satisfies
`∑ t ∈ Finset.range τ, ‖pushSumRatio A x t i - networkAvg (x t)‖ ≤`
`(8 / δ) * (lam / (1 - lam)) * ∑ j, ‖x₀ j‖ + (8 / δ) * (2 * D * m / (1 - lam)) * Real.sqrt τ`.
-/
theorem sum_norm_pushSumRatio_sub_networkAvg_le
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {δ lam D : ℝ} (hδ : 0 < δ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hD : 0 ≤ D)
    (hA : ∀ t, A t ∈ Matrix.colStochastic ℝ (Fin m))
    (hcontract : ∀ s t : ℕ, s ≤ t → ∀ i j : Fin m,
      |Matrix.rightProd A t s i j / pushSumWeight A t i - (m : ℝ)⁻¹| ≤
        (8 / δ) * lam ^ (t - s))
    (x₀ : Fin m → E) (ε : ℕ → Fin m → E) (τ : ℕ)
    (hε : ∀ s ∈ Finset.Icc 1 τ, ∀ j : Fin m, ‖ε s j‖ ≤ D / Real.sqrt s)
    (i : Fin m) :
    ∑ t ∈ Finset.range τ,
        ‖pushSumRatio A (perturbedPushSumX A x₀ ε) t i -
          networkAvg (perturbedPushSumX A x₀ ε t)‖ ≤
      (8 / δ) * (lam / (1 - lam)) * ∑ j, ‖x₀ j‖ +
        (8 / δ) * (2 * D * m / (1 - lam)) * Real.sqrt τ := by
  have hpoint : ∑ t ∈ Finset.range τ,
        ‖pushSumRatio A (perturbedPushSumX A x₀ ε) t i -
          networkAvg (perturbedPushSumX A x₀ ε t)‖ ≤
      ∑ t ∈ Finset.range τ,
        (8 / δ) * (lam ^ (t + 1) * ∑ j, ‖x₀ j‖ +
          ∑ s ∈ Finset.Icc 1 t, lam ^ (t + 1 - s) * ∑ j, ‖ε s j‖) :=
    Finset.sum_le_sum fun t _ ↦
      norm_pushSumRatio_sub_networkAvg_le_succ hδ hA hcontract x₀ ε t i
  exact hpoint.trans (sum_range_consensus_scalar_bound hδ hlam0 hlam1 hD m τ
    (Finset.sum_nonneg fun j _ ↦ norm_nonneg (x₀ j))
    (fun s ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg (ε s j))
    (fun s hs ↦ sum_norm_le_mul_div_sqrt hε hs))

/-- **Running-Sum Consensus Error Bound** (`1 + √τ` form with `D' = 2 * D`):
`∑ t ∈ Finset.range τ, ‖pushSumRatio A x t i - networkAvg (x t)‖ ≤`
`(8 / δ) * (lam / (1 - lam)) * ∑ j, ‖x₀ j‖ +`
`(8 / δ) * ((2 * D) * m / (1 - lam)) * (1 + Real.sqrt τ)`. -/
theorem sum_norm_pushSumRatio_sub_networkAvg_le_one_add_sqrt
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {δ lam D : ℝ} (hδ : 0 < δ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hD : 0 ≤ D)
    (hA : ∀ t, A t ∈ Matrix.colStochastic ℝ (Fin m))
    (hcontract : ∀ s t : ℕ, s ≤ t → ∀ i j : Fin m,
      |Matrix.rightProd A t s i j / pushSumWeight A t i - (m : ℝ)⁻¹| ≤
        (8 / δ) * lam ^ (t - s))
    (x₀ : Fin m → E) (ε : ℕ → Fin m → E) (τ : ℕ)
    (hε : ∀ s ∈ Finset.Icc 1 τ, ∀ j : Fin m, ‖ε s j‖ ≤ D / Real.sqrt s)
    (i : Fin m) :
    ∑ t ∈ Finset.range τ,
        ‖pushSumRatio A (perturbedPushSumX A x₀ ε) t i -
          networkAvg (perturbedPushSumX A x₀ ε t)‖ ≤
      (8 / δ) * (lam / (1 - lam)) * ∑ j, ‖x₀ j‖ +
        (8 / δ) * ((2 * D) * m / (1 - lam)) * (1 + Real.sqrt τ) := by
  have hbase := sum_norm_pushSumRatio_sub_networkAvg_le hδ hlam0 hlam1 hD hA hcontract x₀ ε τ hε i
  have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam1
  have hcoeff : 0 ≤ (8 / δ) * ((2 * D) * m / (1 - lam)) :=
    mul_nonneg (div_nonneg (by norm_num) hδ.le)
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD) (Nat.cast_nonneg _)) h1lam_pos.le)
  have hsqrt : Real.sqrt τ ≤ 1 + Real.sqrt τ := le_add_of_nonneg_left zero_le_one
  have hmul : (8 / δ) * (2 * D * m / (1 - lam)) * Real.sqrt τ ≤
      (8 / δ) * ((2 * D) * m / (1 - lam)) * (1 + Real.sqrt τ) :=
    mul_le_mul_of_nonneg_left hsqrt hcoeff
  exact hbase.trans (add_le_add_right hmul _)

/-- **Running-Sum Consensus Error Bound** on `Finset.Icc 1 τ`:
`∑ t ∈ Finset.Icc 1 τ, ‖pushSumRatio A x t i - networkAvg (x t)‖ ≤`
`(8 / δ) * (lam / (1 - lam)) * ∑ j, ‖x₀ j‖ + (8 / δ) * (2 * D * m / (1 - lam)) * Real.sqrt τ`.
-/
theorem sum_Icc_norm_pushSumRatio_sub_networkAvg_le
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {δ lam D : ℝ} (hδ : 0 < δ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hD : 0 ≤ D)
    (hA : ∀ t, A t ∈ Matrix.colStochastic ℝ (Fin m))
    (hcontract : ∀ s t : ℕ, s ≤ t → ∀ i j : Fin m,
      |Matrix.rightProd A t s i j / pushSumWeight A t i - (m : ℝ)⁻¹| ≤
        (8 / δ) * lam ^ (t - s))
    (x₀ : Fin m → E) (ε : ℕ → Fin m → E) (τ : ℕ)
    (hε : ∀ s ∈ Finset.Icc 1 τ, ∀ j : Fin m, ‖ε s j‖ ≤ D / Real.sqrt s)
    (i : Fin m) :
    ∑ t ∈ Finset.Icc 1 τ,
        ‖pushSumRatio A (perturbedPushSumX A x₀ ε) t i -
          networkAvg (perturbedPushSumX A x₀ ε t)‖ ≤
      (8 / δ) * (lam / (1 - lam)) * ∑ j, ‖x₀ j‖ +
        (8 / δ) * (2 * D * m / (1 - lam)) * Real.sqrt τ := by
  have hIcc_eq : ∀ n : ℕ,
      ∑ t ∈ Finset.Icc 1 n,
          ‖pushSumRatio A (perturbedPushSumX A x₀ ε) t i -
            networkAvg (perturbedPushSumX A x₀ ε t)‖ =
        ∑ t ∈ Finset.range n,
          ‖pushSumRatio A (perturbedPushSumX A x₀ ε) (t + 1) i -
            networkAvg (perturbedPushSumX A x₀ ε (t + 1))‖ := by
    intro n
    induction n with
    | zero => simp
    | @succ n' ih =>
      rw [finset_Icc_one_succ n', Finset.sum_insert (by simp), Finset.sum_range_succ, ih, add_comm]
  have hpoint : ∑ t ∈ Finset.range τ,
        ‖pushSumRatio A (perturbedPushSumX A x₀ ε) (t + 1) i -
          networkAvg (perturbedPushSumX A x₀ ε (t + 1))‖ ≤
      ∑ t ∈ Finset.range τ,
        (8 / δ) * (lam ^ (t + 1) * ∑ j, ‖x₀ j‖ +
          ∑ s ∈ Finset.Icc 1 (t + 1), lam ^ (t + 1 - s) * ∑ j, ‖ε s j‖) :=
    Finset.sum_le_sum fun t _ ↦
      norm_pushSumRatio_sub_networkAvg_le hδ hlam0 hlam1.le hA hcontract x₀ ε (t + 1) i
  have h8δ : 0 ≤ 8 / δ := div_nonneg (by norm_num) hδ.le
  have hterm1 := sum_range_pow_succ_mul_le hlam0 hlam1 τ (∑ j, ‖x₀ j‖)
    (Finset.sum_nonneg fun j _ ↦ norm_nonneg (x₀ j))
  have hterm2 := sum_range_Icc_pow_mul_le hlam0 hlam1 hD m τ
    (fun s hs ↦ sum_norm_le_mul_div_sqrt hε hs)
  rw [hIcc_eq τ]
  calc
    ∑ t ∈ Finset.range τ,
        ‖pushSumRatio A (perturbedPushSumX A x₀ ε) (t + 1) i -
          networkAvg (perturbedPushSumX A x₀ ε (t + 1))‖
      ≤ ∑ t ∈ Finset.range τ,
          (8 / δ) * (lam ^ (t + 1) * ∑ j, ‖x₀ j‖ +
            ∑ s ∈ Finset.Icc 1 (t + 1), lam ^ (t + 1 - s) * ∑ j, ‖ε s j‖) := hpoint
    _ = (8 / δ) * ((∑ t ∈ Finset.range τ, lam ^ (t + 1) * ∑ j, ‖x₀ j‖) +
          ∑ t ∈ Finset.range τ,
            ∑ s ∈ Finset.Icc 1 (t + 1), lam ^ (t + 1 - s) * ∑ j, ‖ε s j‖) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (8 / δ) * ((lam / (1 - lam)) * ∑ j, ‖x₀ j‖ +
          (2 * D * m / (1 - lam)) * Real.sqrt τ) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) h8δ
    _ = (8 / δ) * (lam / (1 - lam)) * ∑ j, ‖x₀ j‖ +
          (8 / δ) * (2 * D * m / (1 - lam)) * Real.sqrt τ := by
          ring

/-- **Expectation / $L^1(P)$ Running-Sum Consensus Error Bound**:
on any measure space `(Ω, P)`, if initial coordinates `x₀ · j` and perturbations
`ε s · j` (`1 ≤ s ≤ τ`) are Bochner integrable with `∫ ω, ‖ε s ω j‖ ∂P ≤ D / Real.sqrt s`, then
`∫ ω, (∑ t ∈ Finset.range τ, ‖pushSumRatio A (x ω) t i - networkAvg (x ω t)‖) ∂P ≤`
`(8 / δ) * (lam / (1 - lam)) * ∑ j, ∫ ω, ‖x₀ ω j‖ ∂P +`
`(8 / δ) * (2 * D * m / (1 - lam)) * Real.sqrt τ`. -/
theorem integral_sum_norm_pushSumRatio_sub_networkAvg_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {δ lam D : ℝ} (hδ : 0 < δ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hD : 0 ≤ D)
    (hA : ∀ t, A t ∈ Matrix.colStochastic ℝ (Fin m))
    (hcontract : ∀ s t : ℕ, s ≤ t → ∀ i j : Fin m,
      |Matrix.rightProd A t s i j / pushSumWeight A t i - (m : ℝ)⁻¹| ≤
        (8 / δ) * lam ^ (t - s))
    (x₀ : Ω → Fin m → E) (ε : ℕ → Ω → Fin m → E) (τ : ℕ)
    (hx₀ : ∀ j : Fin m, Integrable (fun ω ↦ x₀ ω j) P)
    (hε_int : ∀ s ∈ Finset.Icc 1 τ, ∀ j : Fin m, Integrable (fun ω ↦ ε s ω j) P)
    (hε_bound : ∀ s ∈ Finset.Icc 1 τ, ∀ j : Fin m, ∫ ω, ‖ε s ω j‖ ∂P ≤ D / Real.sqrt s)
    (i : Fin m) :
    ∫ ω, (∑ t ∈ Finset.range τ,
        ‖pushSumRatio A (perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω)) t i -
          networkAvg (perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω) t)‖) ∂P ≤
      (8 / δ) * (lam / (1 - lam)) * ∑ j, ∫ ω, ‖x₀ ω j‖ ∂P +
        (8 / δ) * (2 * D * m / (1 - lam)) * Real.sqrt τ := by
  have hx_int : ∀ t : ℕ, t < τ → ∀ k : Fin m,
      Integrable (fun ω ↦ perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω) t k) P := by
    intro t ht k
    simp_rw [perturbedPushSumX_eq]
    refine Integrable.add ?_ ?_
    · exact integrable_sum Finset.univ fun j _ ↦ (hx₀ j).smul _
    · refine integrable_sum (Finset.Icc 1 t) fun s hs ↦ integrable_sum Finset.univ fun j _ ↦ ?_
      have hs_mem : s ∈ Finset.Icc 1 τ :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, by have := (Finset.mem_Icc.mp hs).2; omega⟩
      exact (hε_int s hs_mem j).smul _
  have hlhs_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range τ,
      ‖pushSumRatio A (perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω)) t i -
        networkAvg (perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω) t)‖) P := by
    refine integrable_sum (Finset.range τ) fun t ht ↦ ?_
    have ht_lt : t < τ := Finset.mem_range.mp ht
    refine Integrable.norm (Integrable.sub ?_ ?_)
    · simp_rw [pushSumRatio_apply]
      exact (integrable_sum Finset.univ fun j _ ↦ (hx_int t ht_lt j).smul _).smul _
    · simp_rw [networkAvg_apply]
      exact (integrable_sum Finset.univ fun j _ ↦ hx_int t ht_lt j).smul _
  have hrhs_term_int : ∀ t ∈ Finset.range τ,
      Integrable (fun ω ↦
        (8 / δ) * (lam ^ (t + 1) * ∑ j, ‖x₀ ω j‖ +
          ∑ s ∈ Finset.Icc 1 t, lam ^ (t + 1 - s) * ∑ j, ‖ε s ω j‖)) P := by
    intro t ht
    have ht_lt : t < τ := Finset.mem_range.mp ht
    refine Integrable.const_mul (Integrable.add ?_ ?_) _
    · exact (integrable_sum Finset.univ fun j _ ↦ (hx₀ j).norm).const_mul _
    · refine integrable_sum (Finset.Icc 1 t) fun s hs ↦ Integrable.const_mul ?_ _
      have hs_mem : s ∈ Finset.Icc 1 τ :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, by have := (Finset.mem_Icc.mp hs).2; omega⟩
      exact integrable_sum Finset.univ fun j _ ↦ (hε_int s hs_mem j).norm
  have hrhs_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range τ,
      (8 / δ) * (lam ^ (t + 1) * ∑ j, ‖x₀ ω j‖ +
        ∑ s ∈ Finset.Icc 1 t, lam ^ (t + 1 - s) * ∑ j, ‖ε s ω j‖)) P :=
    integrable_sum (Finset.range τ) hrhs_term_int
  have hpoint : ∀ ω : Ω, (∑ t ∈ Finset.range τ,
        ‖pushSumRatio A (perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω)) t i -
          networkAvg (perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω) t)‖) ≤
      ∑ t ∈ Finset.range τ,
        (8 / δ) * (lam ^ (t + 1) * ∑ j, ‖x₀ ω j‖ +
          ∑ s ∈ Finset.Icc 1 t, lam ^ (t + 1 - s) * ∑ j, ‖ε s ω j‖) := fun ω ↦
    Finset.sum_le_sum fun t _ ↦
      norm_pushSumRatio_sub_networkAvg_le_succ hδ hA hcontract (x₀ ω) (fun s ↦ ε s ω) t i
  have hint_le : ∫ ω, (∑ t ∈ Finset.range τ,
        ‖pushSumRatio A (perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω)) t i -
          networkAvg (perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω) t)‖) ∂P ≤
      ∑ t ∈ Finset.range τ,
        (8 / δ) * (lam ^ (t + 1) * (∑ j, ∫ ω, ‖x₀ ω j‖ ∂P) +
          ∑ s ∈ Finset.Icc 1 t, lam ^ (t + 1 - s) * (∑ j, ∫ ω, ‖ε s ω j‖ ∂P)) := by
    refine (integral_mono hlhs_int hrhs_int hpoint).trans_eq ?_
    rw [integral_sum (Finset.range τ) hrhs_term_int]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_lt : t < τ := Finset.mem_range.mp ht
    have hε_s_int : ∀ s ∈ Finset.Icc 1 t,
        Integrable (fun ω ↦ lam ^ (t + 1 - s) * ∑ j, ‖ε s ω j‖) P := fun s hs ↦
      Integrable.const_mul (integrable_sum Finset.univ fun j _ ↦
        (hε_int s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
          by have := (Finset.mem_Icc.mp hs).2; omega⟩) j).norm) _
    rw [integral_const_mul, integral_add
      ((integrable_sum Finset.univ fun j _ ↦ (hx₀ j).norm).const_mul _)
      (integrable_sum (Finset.Icc 1 t) hε_s_int),
      integral_const_mul, integral_sum Finset.univ fun j _ ↦ (hx₀ j).norm,
      integral_sum (Finset.Icc 1 t) hε_s_int]
    congr 2
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_mem : s ∈ Finset.Icc 1 τ :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, by have := (Finset.mem_Icc.mp hs).2; omega⟩
    rw [integral_const_mul, integral_sum Finset.univ fun j _ ↦ (hε_int s hs_mem j).norm]
  have ha_nn : 0 ≤ ∑ j, ∫ ω, ‖x₀ ω j‖ ∂P :=
    Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ norm_nonneg (x₀ ω j)
  have hb_nn : ∀ s, 0 ≤ ∑ j, ∫ ω, ‖ε s ω j‖ ∂P :=
    fun s ↦ Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ norm_nonneg (ε s ω j)
  have hb : ∀ s ∈ Finset.Icc 1 τ, (∑ j : Fin m, ∫ ω, ‖ε s ω j‖ ∂P) ≤ (D * m) / Real.sqrt s := by
    intro s hs
    calc
      ∑ j : Fin m, ∫ ω, ‖ε s ω j‖ ∂P ≤ ∑ _j : Fin m, D / Real.sqrt s :=
        Finset.sum_le_sum fun j _ ↦ hε_bound s hs j
      _ = m * (D / Real.sqrt s) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = (D * m) / Real.sqrt s := by ring
  exact hint_le.trans (sum_range_consensus_scalar_bound hδ hlam0 hlam1 hD m τ ha_nn hb_nn hb)

end RunningSum

/-! ### 4. Pointwise and L²(P) O(t⁻¹/²) consensus convergence rates -/

section InvSqrtRate

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Pointwise $O(t^{-1/2})$ Consensus Rate**:
for `1 ≤ t` and perturbations bounded by `‖ε s j‖ ≤ D / Real.sqrt s` (`1 ≤ s ≤ t`),
`‖pushSumRatio A x t i - networkAvg (x t)‖ ≤`
`((8 / δ) * ((lam / (1 - lam)) * ∑ j, ‖x₀ j‖ + 2 * D * m / (1 - lam) ^ 2)) / Real.sqrt t`. -/
theorem norm_pushSumRatio_sub_networkAvg_le_inv_sqrt
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {δ lam D : ℝ} (hδ : 0 < δ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hD : 0 ≤ D)
    (hA : ∀ t, A t ∈ Matrix.colStochastic ℝ (Fin m))
    (hcontract : ∀ s t : ℕ, s ≤ t → ∀ i j : Fin m,
      |Matrix.rightProd A t s i j / pushSumWeight A t i - (m : ℝ)⁻¹| ≤
        (8 / δ) * lam ^ (t - s))
    (x₀ : Fin m → E) (ε : ℕ → Fin m → E) {t : ℕ} (ht : 1 ≤ t)
    (hε : ∀ s ∈ Finset.Icc 1 t, ∀ j : Fin m, ‖ε s j‖ ≤ D / Real.sqrt s)
    (i : Fin m) :
    ‖pushSumRatio A (perturbedPushSumX A x₀ ε) t i -
        networkAvg (perturbedPushSumX A x₀ ε t)‖ ≤
      ((8 / δ) * ((lam / (1 - lam)) * ∑ j, ‖x₀ j‖ +
        2 * D * m / (1 - lam) ^ 2)) / Real.sqrt t := by
  have hbase := norm_pushSumRatio_sub_networkAvg_le hδ hlam0 hlam1.le hA hcontract x₀ ε t i
  have h8δ : 0 ≤ 8 / δ := div_nonneg (by norm_num) hδ.le
  have _h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam1
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have _hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hinit : lam ^ t * ∑ j, ‖x₀ j‖ ≤ ((lam / (1 - lam)) * ∑ j, ‖x₀ j‖) / Real.sqrt t := by
    have hpow := pow_le_div_sqrt hlam0 hlam1 ht
    calc
      lam ^ t * ∑ j, ‖x₀ j‖
        ≤ ((lam / (1 - lam)) / Real.sqrt t) * ∑ j, ‖x₀ j‖ :=
          mul_le_mul_of_nonneg_right hpow (Finset.sum_nonneg fun j _ ↦ norm_nonneg (x₀ j))
      _ = ((lam / (1 - lam)) * ∑ j, ‖x₀ j‖) / Real.sqrt t := by ring
  have hpert : (∑ s ∈ Finset.Icc 1 t, lam ^ (t - s) * ∑ j, ‖ε s j‖) ≤
      (2 * D * m / (1 - lam) ^ 2) / Real.sqrt t := by
    calc
      ∑ s ∈ Finset.Icc 1 t, lam ^ (t - s) * ∑ j, ‖ε s j‖
        ≤ ∑ s ∈ Finset.Icc 1 t, lam ^ (t - s) * ((D * m) / Real.sqrt s) :=
          Finset.sum_le_sum fun s hs ↦
            mul_le_mul_of_nonneg_left (sum_norm_le_mul_div_sqrt hε hs) (pow_nonneg hlam0 _)
      _ = (D * m) * ∑ s ∈ Finset.Icc 1 t, lam ^ (t - s) / Real.sqrt s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          ring
      _ ≤ (D * m) * ((2 / (1 - lam) ^ 2) / Real.sqrt t) :=
          mul_le_mul_of_nonneg_left (sum_Icc_pow_div_sqrt_le hlam0 hlam1 ht) (by positivity)
      _ = (2 * D * m / (1 - lam) ^ 2) / Real.sqrt t := by ring
  calc
    ‖pushSumRatio A (perturbedPushSumX A x₀ ε) t i -
        networkAvg (perturbedPushSumX A x₀ ε t)‖
      ≤ (8 / δ) * (lam ^ t * ∑ j, ‖x₀ j‖ +
          ∑ s ∈ Finset.Icc 1 t, lam ^ (t - s) * ∑ j, ‖ε s j‖) := hbase
    _ ≤ (8 / δ) * (((lam / (1 - lam)) * ∑ j, ‖x₀ j‖) / Real.sqrt t +
          (2 * D * m / (1 - lam) ^ 2) / Real.sqrt t) :=
          mul_le_mul_of_nonneg_left (add_le_add hinit hpert) h8δ
    _ = ((8 / δ) * ((lam / (1 - lam)) * ∑ j, ‖x₀ j‖ +
          2 * D * m / (1 - lam) ^ 2)) / Real.sqrt t := by ring

/-- **$L^2(P)$ $O(t^{-1/2})$ Consensus Rate**:
on any measure space `(Ω, P)`, for `1 ≤ t` and a.e. strongly measurable `x₀ · j` and
`ε s · j` (`1 ≤ s ≤ t`) satisfying
`eLpNorm (fun ω ↦ ε s ω j) 2 P ≤ ENNReal.ofReal (D / Real.sqrt s)`, the $L^2(P)$ seminorm of
`pushSumRatio A (x ω) t i - networkAvg (x ω t)` satisfies
`eLpNorm ... 2 P ≤ ENNReal.ofReal ((8 / δ) / Real.sqrt t) *`
`(ENNReal.ofReal (lam / (1 - lam)) * ∑ j, eLpNorm (fun ω ↦ x₀ ω j) 2 P +`
`ENNReal.ofReal (2 * D * m / (1 - lam) ^ 2))`. -/
theorem eLpNorm_pushSumRatio_sub_networkAvg_le_inv_sqrt
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {δ lam D : ℝ} (hδ : 0 < δ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hD : 0 ≤ D)
    (hA : ∀ t, A t ∈ Matrix.colStochastic ℝ (Fin m))
    (hcontract : ∀ s t : ℕ, s ≤ t → ∀ i j : Fin m,
      |Matrix.rightProd A t s i j / pushSumWeight A t i - (m : ℝ)⁻¹| ≤
        (8 / δ) * lam ^ (t - s))
    (x₀ : Ω → Fin m → E) (ε : ℕ → Ω → Fin m → E) {t : ℕ} (ht : 1 ≤ t)
    (hx₀ : ∀ j : Fin m, AEStronglyMeasurable (fun ω ↦ x₀ ω j) P)
    (hε_meas : ∀ s ∈ Finset.Icc 1 t, ∀ j : Fin m, AEStronglyMeasurable (fun ω ↦ ε s ω j) P)
    (hε : ∀ s ∈ Finset.Icc 1 t, ∀ j : Fin m,
      MeasureTheory.eLpNorm (fun ω ↦ ε s ω j) 2 P ≤ ENNReal.ofReal (D / Real.sqrt s))
    (i : Fin m) :
    MeasureTheory.eLpNorm
        (fun ω ↦ pushSumRatio A (perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω)) t i -
          networkAvg (perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω) t)) 2 P ≤
      ENNReal.ofReal ((8 / δ) / Real.sqrt t) *
        (ENNReal.ofReal (lam / (1 - lam)) *
            ∑ j, MeasureTheory.eLpNorm (fun ω ↦ x₀ ω j) 2 P +
          ENNReal.ofReal (2 * D * m / (1 - lam) ^ 2)) := by
  have hx_meas : ∀ u : ℕ, u ≤ t → ∀ k : Fin m,
      AEStronglyMeasurable (fun ω ↦ perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω) u k) P := by
    intro u hu k
    simp_rw [perturbedPushSumX_eq]
    refine AEStronglyMeasurable.add ?_ ?_
    · exact aestronglyMeasurable_sum_fn Finset.univ fun j _ ↦
        (hx₀ j).const_smul (Matrix.rightProd A u 0 k j)
    · refine aestronglyMeasurable_sum_fn (Finset.Icc 1 u) fun s hs ↦
        aestronglyMeasurable_sum_fn Finset.univ fun j _ ↦ ?_
      have hs_mem : s ∈ Finset.Icc 1 t :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans hu⟩
      exact (hε_meas s hs_mem j).const_smul (Matrix.rightProd A u s k j)
  have hdiff_meas : AEStronglyMeasurable
      (fun ω ↦ pushSumRatio A (perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω)) t i -
        networkAvg (perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω) t)) P := by
    refine AEStronglyMeasurable.sub ?_ ?_
    · simp_rw [pushSumRatio_apply]
      exact (aestronglyMeasurable_sum_fn Finset.univ fun j _ ↦
        (hx_meas t le_rfl j).const_smul (A t i j)).const_smul (pushSumWeight A (t + 1) i)⁻¹
    · simp_rw [networkAvg_apply]
      exact (aestronglyMeasurable_sum_fn Finset.univ fun j _ ↦
        hx_meas t le_rfl j).const_smul ((m : ℝ)⁻¹)
  let g : Ω → ℝ := fun ω ↦
    (8 / δ) * (lam ^ t * ∑ j, ‖x₀ ω j‖ +
      ∑ s ∈ Finset.Icc 1 t, lam ^ (t - s) * ∑ j, ‖ε s ω j‖)
  have hpoint : ∀ᵐ ω ∂P,
      ‖pushSumRatio A (perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω)) t i -
        networkAvg (perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω) t)‖ ≤ ‖g ω‖ := by
    refine ae_of_all P fun ω ↦ ?_
    have h1 := norm_pushSumRatio_sub_networkAvg_le hδ hlam0 hlam1.le hA hcontract
      (x₀ ω) (fun s ↦ ε s ω) t i
    exact h1.trans (le_abs_self _)
  have hp2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hmono : MeasureTheory.eLpNorm
      (fun ω ↦ pushSumRatio A (perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω)) t i -
        networkAvg (perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω) t)) 2 P ≤
      MeasureTheory.eLpNorm g 2 P :=
    eLpNorm_mono_ae hdiff_meas hpoint
  have h8δ : 0 ≤ 8 / δ := div_nonneg (by norm_num) hδ.le
  have _h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam1
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have _hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hsmul_real : ∀ (c : ℝ), 0 ≤ c → ∀ (u : Ω → ℝ),
      MeasureTheory.eLpNorm (fun ω ↦ c * u ω) 2 P ≤
        ENNReal.ofReal c * MeasureTheory.eLpNorm u 2 P := fun c hc u ↦ by
    have hsm := eLpNorm_const_smul_le (c := c) (f := u) (p := 2) (μ := P)
    change MeasureTheory.eLpNorm (fun ω ↦ c * u ω) 2 P ≤ ‖c‖ₑ * MeasureTheory.eLpNorm u 2 P at hsm
    simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc] using hsm
  have hsum_eLpNorm : ∀ {ι : Type} (s : Finset ι) (u : ι → Ω → ℝ),
      MeasureTheory.eLpNorm (fun ω ↦ ∑ k ∈ s, u k ω) 2 P ≤
        ∑ k ∈ s, MeasureTheory.eLpNorm (u k) 2 P := by
    intro ι s u
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (eLpNorm_add_le hp2).trans (add_le_add_right ih _)
  have hg_le : MeasureTheory.eLpNorm g 2 P ≤
      ENNReal.ofReal (8 / δ) *
        (ENNReal.ofReal (lam ^ t) * ∑ j, MeasureTheory.eLpNorm (fun ω ↦ x₀ ω j) 2 P +
          ∑ s ∈ Finset.Icc 1 t,
            ENNReal.ofReal (lam ^ (t - s)) *
              ∑ j, MeasureTheory.eLpNorm (fun ω ↦ ε s ω j) 2 P) := by
    dsimp only [g]
    refine (hsmul_real (8 / δ) h8δ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (eLpNorm_add_le hp2).trans (add_le_add ?_ ?_)
    · refine (hsmul_real (lam ^ t) (pow_nonneg hlam0 t) _).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine (hsum_eLpNorm (Finset.univ : Finset (Fin m)) (fun j ω ↦ ‖x₀ ω j‖)).trans ?_
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact (eLpNorm_norm (x₀ · j) (hx₀ j)).le
    · refine (hsum_eLpNorm (Finset.Icc 1 t)
          (fun s ω ↦ lam ^ (t - s) * ∑ j, ‖ε s ω j‖)).trans ?_
      refine Finset.sum_le_sum fun s hs ↦ ?_
      refine (hsmul_real (lam ^ (t - s)) (pow_nonneg hlam0 _) _).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine (hsum_eLpNorm (Finset.univ : Finset (Fin m)) (fun j ω ↦ ‖ε s ω j‖)).trans ?_
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact (eLpNorm_norm (ε s · j) (hε_meas s hs j)).le
  have hterm1 : ENNReal.ofReal (lam ^ t) * ∑ j, MeasureTheory.eLpNorm (fun ω ↦ x₀ ω j) 2 P ≤
      ENNReal.ofReal (1 / Real.sqrt t) *
        (ENNReal.ofReal (lam / (1 - lam)) * ∑ j, MeasureTheory.eLpNorm (fun ω ↦ x₀ ω j) 2 P) := by
    have hpow := pow_le_div_sqrt hlam0 hlam1 ht
    have hofReal : ENNReal.ofReal (lam ^ t) ≤
        ENNReal.ofReal (1 / Real.sqrt t) * ENNReal.ofReal (lam / (1 - lam)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hpow.trans_eq (by ring))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hofReal (by positivity)
  have hterm2 : (∑ s ∈ Finset.Icc 1 t,
        ENNReal.ofReal (lam ^ (t - s)) * ∑ j, MeasureTheory.eLpNorm (fun ω ↦ ε s ω j) 2 P) ≤
      ENNReal.ofReal (1 / Real.sqrt t) * ENNReal.ofReal (2 * D * m / (1 - lam) ^ 2) := by
    have h1 : (∑ s ∈ Finset.Icc 1 t,
          ENNReal.ofReal (lam ^ (t - s)) * ∑ j, MeasureTheory.eLpNorm (fun ω ↦ ε s ω j) 2 P) ≤
        ENNReal.ofReal (∑ s ∈ Finset.Icc 1 t, lam ^ (t - s) * ((D * m) / Real.sqrt s)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hsum_j : (∑ _j : Fin m, ENNReal.ofReal (D / Real.sqrt s)) =
          ENNReal.ofReal ((D * m) / Real.sqrt s) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        congr 1
        ring
      calc
        ENNReal.ofReal (lam ^ (t - s)) * ∑ j, MeasureTheory.eLpNorm (fun ω ↦ ε s ω j) 2 P
          ≤ ENNReal.ofReal (lam ^ (t - s)) * ∑ _j : Fin m, ENNReal.ofReal (D / Real.sqrt s) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hε s hs j) (by positivity)
        _ = ENNReal.ofReal (lam ^ (t - s)) * ENNReal.ofReal ((D * m) / Real.sqrt s) := by
            rw [hsum_j]
        _ = ENNReal.ofReal (lam ^ (t - s) * ((D * m) / Real.sqrt s)) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg hlam0 _)]
    have h3 : (∑ s ∈ Finset.Icc 1 t, lam ^ (t - s) * ((D * m) / Real.sqrt s)) ≤
        (1 / Real.sqrt t) * (2 * D * m / (1 - lam) ^ 2) := by
      calc
        ∑ s ∈ Finset.Icc 1 t, lam ^ (t - s) * ((D * m) / Real.sqrt s)
          = (D * m) * ∑ s ∈ Finset.Icc 1 t, lam ^ (t - s) / Real.sqrt s := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              ring
        _ ≤ (D * m) * ((2 / (1 - lam) ^ 2) / Real.sqrt t) :=
              mul_le_mul_of_nonneg_left (sum_Icc_pow_div_sqrt_le hlam0 hlam1 ht) (by positivity)
        _ = (1 / Real.sqrt t) * (2 * D * m / (1 - lam) ^ 2) := by ring
    exact h1.trans ((ENNReal.ofReal_le_ofReal h3).trans_eq (ENNReal.ofReal_mul (by positivity)))
  calc
    MeasureTheory.eLpNorm
        (fun ω ↦ pushSumRatio A (perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω)) t i -
          networkAvg (perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω) t)) 2 P
      ≤ MeasureTheory.eLpNorm g 2 P := hmono
    _ ≤ ENNReal.ofReal (8 / δ) *
          (ENNReal.ofReal (lam ^ t) * ∑ j, MeasureTheory.eLpNorm (fun ω ↦ x₀ ω j) 2 P +
            ∑ s ∈ Finset.Icc 1 t,
              ENNReal.ofReal (lam ^ (t - s)) *
                ∑ j, MeasureTheory.eLpNorm (fun ω ↦ ε s ω j) 2 P) := hg_le
    _ ≤ ENNReal.ofReal (8 / δ) *
          (ENNReal.ofReal (1 / Real.sqrt t) *
              (ENNReal.ofReal (lam / (1 - lam)) * ∑ j, MeasureTheory.eLpNorm (fun ω ↦ x₀ ω j) 2 P) +
            ENNReal.ofReal (1 / Real.sqrt t) * ENNReal.ofReal (2 * D * m / (1 - lam) ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
    _ = ENNReal.ofReal ((8 / δ) / Real.sqrt t) *
          (ENNReal.ofReal (lam / (1 - lam)) *
              ∑ j, MeasureTheory.eLpNorm (fun ω ↦ x₀ ω j) 2 P +
            ENNReal.ofReal (2 * D * m / (1 - lam) ^ 2)) := by
          rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul h8δ]
          congr 2
          ring

/-- **$L^2(P)$ $O(t^{-1/2})$ Consensus Rate** (`MemLp` single-`ENNReal.ofReal` form):
when each initial coordinate `x₀ · j` belongs to `MemLp (·) 2 P`, the $L^2(P)$ bound collapses
into a single `ENNReal.ofReal (...)` matching the deterministic rate expression. -/
theorem eLpNorm_pushSumRatio_sub_networkAvg_le_inv_sqrt_of_memLp
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {δ lam D : ℝ} (hδ : 0 < δ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hD : 0 ≤ D)
    (hA : ∀ t, A t ∈ Matrix.colStochastic ℝ (Fin m))
    (hcontract : ∀ s t : ℕ, s ≤ t → ∀ i j : Fin m,
      |Matrix.rightProd A t s i j / pushSumWeight A t i - (m : ℝ)⁻¹| ≤
        (8 / δ) * lam ^ (t - s))
    (x₀ : Ω → Fin m → E) (ε : ℕ → Ω → Fin m → E) {t : ℕ} (ht : 1 ≤ t)
    (hx₀ : ∀ j : Fin m, MemLp (fun ω ↦ x₀ ω j) 2 P)
    (hε_meas : ∀ s ∈ Finset.Icc 1 t, ∀ j : Fin m, AEStronglyMeasurable (fun ω ↦ ε s ω j) P)
    (hε : ∀ s ∈ Finset.Icc 1 t, ∀ j : Fin m,
      MeasureTheory.eLpNorm (fun ω ↦ ε s ω j) 2 P ≤ ENNReal.ofReal (D / Real.sqrt s))
    (i : Fin m) :
    MeasureTheory.eLpNorm
        (fun ω ↦ pushSumRatio A (perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω)) t i -
          networkAvg (perturbedPushSumX A (x₀ ω) (fun s ↦ ε s ω) t)) 2 P ≤
      ENNReal.ofReal (((8 / δ) * ((lam / (1 - lam)) *
        ∑ j, (MeasureTheory.eLpNorm (fun ω ↦ x₀ ω j) 2 P).toReal +
          2 * D * m / (1 - lam) ^ 2)) / Real.sqrt t) := by
  have hbase := eLpNorm_pushSumRatio_sub_networkAvg_le_inv_sqrt P hδ hlam0 hlam1 hD hA hcontract
    x₀ ε ht (fun j ↦ (hx₀ j).aestronglyMeasurable) hε_meas hε i
  have hsum_eq : (∑ j : Fin m, MeasureTheory.eLpNorm (fun ω ↦ x₀ ω j) 2 P) =
      ENNReal.ofReal (∑ j : Fin m, (MeasureTheory.eLpNorm (fun ω ↦ x₀ ω j) 2 P).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun (_ : Fin m) _ ↦ ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (ENNReal.ofReal_toReal (hx₀ j).eLpNorm_ne_top).symm
  have h8δ : 0 ≤ 8 / δ := div_nonneg (by norm_num) hδ.le
  have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam1
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)
  refine hbase.trans_eq ?_
  rw [hsum_eq, ← ENNReal.ofReal_mul (div_nonneg hlam0 h1lam_pos.le),
    ← ENNReal.ofReal_add (mul_nonneg (div_nonneg hlam0 h1lam_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)) (by positivity),
    ← ENNReal.ofReal_mul (div_nonneg h8δ hsqrt_pos.le)]
  congr 1
  ring

end InvSqrtRate

/-! ### 5. Periodic 3-vertex switching-digraph witness -/

section CycleStepWitness

/- **Periodic 3-vertex switching-digraph push-sum witness**:
for `A t := PaperLib.Digraph.pushSumMatrix (Digraph.cycleStepFinThree t)` on `Fin 3`, every
individual time slice `Digraph.cycleStepFinThree t` fails weak preconnectivity and `A 0` fails
row-stochasticity, yet uniform joint strong connectivity (`B = 3`) yields column-stochastic
mixing matrices with `δ = (3 : ℝ)⁻¹ ^ 9 > 0` and `lam = (1 - δ) ^ ((9 : ℝ)⁻¹) ∈ (0, 1)`
satisfying the Nedić–Olshevsky perturbed consensus bound, unperturbed geometric consensus, and
the `O(t⁻¹/²)` consensus rate over any real normed space `E`. -/
example :
    let A : ℕ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun t ↦ Digraph.pushSumMatrix (Digraph.cycleStepFinThree t)
    let δ : ℝ := (3 : ℝ)⁻¹ ^ 9
    let lam : ℝ := (1 - δ) ^ ((9 : ℝ)⁻¹)
    (0 < δ ∧ lam ∈ Set.Ioo (0 : ℝ) 1) ∧
      Digraph.IsUniformlyJointlyStronglyConnected Digraph.cycleStepFinThree ∧
      (∀ t : ℕ, ¬ (Digraph.cycleStepFinThree t).toSimpleGraphInclusive.Preconnected) ∧
      ¬ (A 0 ∈ Matrix.rowStochastic ℝ (Fin 3)) ∧
      (∀ t : ℕ, A t ∈ Matrix.colStochastic ℝ (Fin 3)) ∧
      (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
          (x₀ : Fin 3 → E) (ε : ℕ → Fin 3 → E) (t : ℕ) (i : Fin 3),
        ‖pushSumRatio A (perturbedPushSumX A x₀ ε) t i -
            networkAvg (perturbedPushSumX A x₀ ε t)‖ ≤
          (8 / δ) * (lam ^ t * ∑ j, ‖x₀ j‖ +
            ∑ s ∈ Finset.Icc 1 t, lam ^ (t - s) * ∑ j, ‖ε s j‖)) ∧
      (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
          (x₀ : Fin 3 → E) (t : ℕ) (i : Fin 3),
        ‖pushSumRatio A (perturbedPushSumX A x₀ 0) t i -
            networkAvg (perturbedPushSumX A x₀ 0 t)‖ ≤
          (8 / δ) * lam ^ t * ∑ j, ‖x₀ j‖) ∧
      (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
          (x₀ : Fin 3 → E) (ε : ℕ → Fin 3 → E) {D : ℝ}, 0 ≤ D →
          ∀ {t : ℕ}, 1 ≤ t →
          (∀ s ∈ Finset.Icc 1 t, ∀ j : Fin 3, ‖ε s j‖ ≤ D / Real.sqrt s) →
          ∀ (i : Fin 3),
        ‖pushSumRatio A (perturbedPushSumX A x₀ ε) t i -
            networkAvg (perturbedPushSumX A x₀ ε t)‖ ≤
          ((8 / δ) * ((lam / (1 - lam)) * ∑ j, ‖x₀ j‖ +
            2 * D * 3 / (1 - lam) ^ 2)) / Real.sqrt t) := by
  intro A δ lam
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt : δ < 1 := by dsimp [δ]; norm_num
  have h1sub_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos h1sub_pos _
  have hlam_lt : lam < 1 := Real.rpow_lt_one h1sub_pos.le (sub_lt_self 1 hδ_pos) (by norm_num)
  have hnot_row : ¬ (A 0 ∈ Matrix.rowStochastic ℝ (Fin 3)) := by
    intro hrow
    have hsum1 := Matrix.sum_row_of_mem_rowStochastic hrow 1
    have hcard : ∀ (j : Fin 3) (S : Finset (Fin 3)),
        (∀ x : Fin 3, (x = j ∨ (j = 0 ∧ x = 1)) ↔ x ∈ S) →
        (Digraph.closedOutFinset (Digraph.cycleStepFinThree 0) j).card = S.card := by
      intro j S h
      congr 1
      ext x
      rw [Digraph.mem_closedOutFinset_iff, Digraph.cycleStepFinThree_adj]
      exact h x
    have ha10 : A 0 1 0 = (2 : ℝ)⁻¹ := by
      dsimp [A]
      rw [Digraph.pushSumMatrix_apply_of_adj _
        (.inr ((Digraph.cycleStepFinThree_adj 0 0 1).mpr ⟨rfl, rfl⟩)),
        hcard 0 {0, 1} (by decide)]
      norm_num
    have ha11 : A 0 1 1 = 1 := by
      dsimp [A]
      rw [Digraph.pushSumMatrix_apply_of_adj _ (.inl rfl), hcard 1 {1} (by decide)]
      norm_num
    have ha12 : A 0 1 2 = 0 := by
      dsimp [A]
      apply Digraph.pushSumMatrix_apply_of_notMem
      rw [Digraph.cycleStepFinThree_adj]
      decide
    rw [Fin.sum_univ_three, ha10, ha11, ha12] at hsum1
    norm_num at hsum1
  have hcol : ∀ t : ℕ, A t ∈ Matrix.colStochastic ℝ (Fin 3) :=
    fun t ↦ Digraph.pushSumMatrix_mem_colStochastic (Digraph.cycleStepFinThree t)
  have hdiag : ∀ t (i : Fin 3), (3 : ℝ)⁻¹ ≤ A t i i :=
    fun t i ↦ Digraph.inv_card_le_pushSumMatrix_diag (Digraph.cycleStepFinThree t) i
  have hadj : ∀ t (j i : Fin 3), (Digraph.cycleStepFinThree t).Adj j i → (3 : ℝ)⁻¹ ≤ A t i j :=
    fun t j i h ↦ Digraph.inv_card_le_pushSumMatrix_of_adj (Digraph.cycleStepFinThree t) (.inr h)
  have hconn : ∀ k : ℕ,
      (Digraph.jointInterval Digraph.cycleStepFinThree (k * 3)
        ((k + 1) * 3)).IsStronglyConnected := by
    intro k
    have hof : ∀ r : ℕ, Fin.ofNat 3 (k * 3 + r) = Fin.ofNat 3 r := fun r ↦ by
      rw [Fin.ext_iff, Fin.val_ofNat, Fin.val_ofNat, Nat.add_mod, Nat.mul_mod_left, zero_add,
        Nat.mod_mod]
    rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
    have h01 : (Digraph.jointInterval Digraph.cycleStepFinThree (k * 3) ((k + 1) * 3)).Adj 0 1 := by
      refine (Digraph.jointInterval_adj _ _ _ 0 1).mpr
        ⟨k * 3 + 0, le_rfl, by omega, (Digraph.cycleStepFinThree_adj _ 0 1).mpr ?_⟩
      rw [hof 0]
      decide
    have h12 : (Digraph.jointInterval Digraph.cycleStepFinThree (k * 3) ((k + 1) * 3)).Adj 1 2 := by
      refine (Digraph.jointInterval_adj _ _ _ 1 2).mpr
        ⟨k * 3 + 1, by omega, by omega, (Digraph.cycleStepFinThree_adj _ 1 2).mpr ?_⟩
      rw [hof 1]
      decide
    have h20 : (Digraph.jointInterval Digraph.cycleStepFinThree (k * 3) ((k + 1) * 3)).Adj 2 0 := by
      refine (Digraph.jointInterval_adj _ _ _ 2 0).mpr
        ⟨k * 3 + 2, by omega, by omega, (Digraph.cycleStepFinThree_adj _ 2 0).mpr ?_⟩
      rw [hof 2]
      decide
    intro u v
    fin_cases u <;> fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h01
    · exact (Relation.ReflTransGen.single h01).tail h12
    · exact (Relation.ReflTransGen.single h12).tail h20
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h12
    · exact Relation.ReflTransGen.single h20
    · exact (Relation.ReflTransGen.single h20).tail h01
    · exact Relation.ReflTransGen.refl
  have hcontract : ∀ s t : ℕ, s ≤ t → ∀ i j : Fin 3,
      |Matrix.rightProd A t s i j / pushSumWeight A t i - (3 : ℝ)⁻¹| ≤
        (8 / δ) * lam ^ (t - s) := by
    intro s t hst i j
    have h := abs_rightProd_div_pushSumWeight_sub_inv_le_eight (B := 3) (by norm_num) hconn
      hcol hdiag hadj hst i j
    have h9 : ((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) = 9 := by norm_num
    dsimp [δ, lam]
    rwa [h9] at h
  refine ⟨⟨hδ_pos, hlam_pos, hlam_lt⟩,
    Digraph.isUniformlyJointlyStronglyConnected_cycleStepFinThree,
    Digraph.not_preconnected_cycleStepFinThree, hnot_row, hcol, ?_, ?_, ?_⟩
  · intro E _ _ x₀ ε t i
    exact norm_pushSumRatio_sub_networkAvg_le hδ_pos hlam_pos.le hlam_lt.le hcol hcontract x₀ ε t i
  · intro E _ _ x₀ t i
    have h := norm_pushSumRatio_sub_networkAvg_le hδ_pos hlam_pos.le hlam_lt.le hcol hcontract
      x₀ (0 : ℕ → Fin 3 → E) t i
    simpa [mul_assoc] using h
  · intro E _ _ x₀ ε D hD t ht hε i
    exact norm_pushSumRatio_sub_networkAvg_le_inv_sqrt hδ_pos hlam_pos.le hlam_lt hD hcol
      hcontract x₀ ε ht hε i

end CycleStepWitness

end PaperLib.Optimization

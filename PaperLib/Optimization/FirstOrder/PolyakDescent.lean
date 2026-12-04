/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Optimization.FirstOrder.DescentRecurrence
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity

/-!
# Time-Varying Polyak Power-Law Recurrences and Exact Asymptotic Iteration

Deterministic analysis of time-varying nonnegative power-law descent recurrences (Polyak) and
exact first-order asymptotics of perturbed power-law fixed-point iterations (de Bruijn), verified
under standard Lean axioms:

1. **Polyak's time-varying power-law descent recurrence**: for $u_k, \alpha_k \ge 0$ satisfying
   $u_{k + 1} \le u_k - \alpha_k u_k^{1 + \zeta}$ ($\zeta > 0$) for $k \ge k_0$, we establish
   antitonicity, inverse-power telescoping, anchored closed-form bounds over `Finset.Ico`,
   `Finset.range`, and `Finset.Icc`, initial-value-free universal bounds, and $u_n \to 0$ when
   $\alpha$ is not summable.
2. **Power-stepsize partial-sum lower bounds**: $\frac{1}{1 - \nu}((t + 1)^{1 - \nu} - 1) \le
   \sum_{s = 1}^t s^{-\nu}$ ($0 \le \nu < 1$) and $\log(t + 1) \le \sum_{s = 1}^t s^{-1}$.
3. **Exact asymptotics of perturbed power-law fixed-point iterations**: Cesàro increment limit
   $a_{n + 1} - a_n \to L \implies a_n / n \to L$, reciprocal-power jump
   $(f(x))^{-r} - x^{-r} \to c r$ as $x \to 0^+$, and local/global-basin exact rates
   $t^{1 / r} u_t \to (c r)^{-1 / r}$, $u_t \sim (c r t)^{-1 / r}$, and $u_t = \Theta(t^{-1 / r})$.
4. **Witnesses and sharpness counterexample**: global $1 / t$ asymptotics for $x / (1 + x)$ and a
   summable geometric-stepsize counterexample staying bounded below by $1 / 2$.

## Main results

- `PaperLib.Optimization.polyak_power_descent_le_of_le`,
  `PaperLib.Optimization.inv_rpow_add_sum_le_inv_rpow_of_power_descent`,
  `PaperLib.Optimization.polyak_power_descent_le_anchored_Ico`,
  `PaperLib.Optimization.polyak_power_descent_le_anchored`,
  `PaperLib.Optimization.polyak_power_descent_le_anchored_Icc`,
  `PaperLib.Optimization.polyak_power_descent_le_universal_Ico`,
  `PaperLib.Optimization.polyak_power_descent_le_universal`,
  `PaperLib.Optimization.tendsto_zero_of_polyak_power_descent_of_not_summable`.
- `PaperLib.Optimization.div_mul_rpow_sub_one_le_sum_Icc_rpow_neg`,
  `PaperLib.Optimization.log_add_one_le_sum_Icc_inv`.
- `PaperLib.Optimization.tendsto_div_nat_of_tendsto_sub`,
  `PaperLib.Optimization.tendsto_rpow_neg_sub_of_isLittleO_sub_rpow`,
  `PaperLib.Optimization.isEquivalent_of_tendsto_rpow_mul`,
  `PaperLib.Optimization.exists_delta_asymptotics_of_isLittleO_sub_rpow`,
  `PaperLib.Optimization.exists_delta_forall_Ici_asymptotics_of_isLittleO_sub_rpow`,
  `PaperLib.Optimization.exists_delta_asymptotics_Ici_of_isLittleO_sub_rpow`,
  `PaperLib.Optimization.asymptotics_of_continuousOn_lt_self_isLittleO_sub_rpow`,
  `PaperLib.Optimization.asymptotics_Ici_of_continuousOn_lt_self_isLittleO_sub_rpow`.
- `PaperLib.Optimization.isLittleO_div_one_add_sub_sq`,
  `PaperLib.Optimization.asymptotics_div_one_add_iter`,
  `PaperLib.Optimization.exists_summable_polyak_quad_descent_lower_bound`.

## References

- B. T. Polyak, *Introduction to Optimization*, Optimization Software, Inc., 1987 (see also
  *Gradient methods for the minimisation of functionals*, USSR Comput. Math. Math. Phys. 3 (1963),
  doi:10.1016/0041-5553(63)90382-3).
- N. G. de Bruijn, *Asymptotic Methods in Analysis*, North-Holland, 1958.
- Yu. Nesterov, *Introductory Lectures on Convex Optimization*, Springer, 2004,
  doi:10.1007/978-1-4419-8853-9.
- L. Bottou, F. E. Curtis, and J. Nocedal, *Optimization Methods for Large-Scale Machine Learning*,
  SIAM Review 60 (2018), doi:10.1137/16m1080173.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, Springer, 2006,
  doi:10.1007/978-0-387-40065-5.
-/

public section

open Filter Set Optimization

namespace PaperLib.Optimization

/-! ### 1. Polyak's time-varying nonnegative power-law descent recurrence -/

/-- Monotonicity of a nonnegative sequence satisfying a time-varying power-law descent inequality
`u (k + 1) ≤ u k - α k * (u k) ^ (1 + ζ)` with nonnegative stepsizes `α k ≥ 0` from index `k₀`. -/
theorem polyak_power_descent_le_of_le {ζ : ℝ} {k₀ m n : ℕ} {u α : ℕ → ℝ}
    (hu : ∀ k ≥ k₀, 0 ≤ u k) (hα : ∀ k ≥ k₀, 0 ≤ α k)
    (hstep : ∀ k ≥ k₀, u (k + 1) ≤ u k - α k * (u k) ^ (1 + ζ))
    (hm : k₀ ≤ m) (hmn : m ≤ n) : u n ≤ u m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hge : k₀ ≤ m + d := by omega
    have hnonneg : 0 ≤ α (m + d) * (u (m + d)) ^ (1 + ζ) :=
      mul_nonneg (hα _ hge) (Real.rpow_nonneg (hu _ hge) _)
    exact (show u (m + d + 1) ≤ u (m + d) by linarith [hstep (m + d) hge]).trans
      (ih (Nat.le_add_right m d))

/-- Inverse-power telescoping lower bound for a time-varying Polyak power-law descent recurrence:
if `ζ > 0`, `u k ≥ 0`, `α k ≥ 0`, and `u (k + 1) ≤ u k - α k * (u k) ^ (1 + ζ)` for all `k ≥ k₀`,
then whenever `k₀ ≤ n` and `0 < u n`,
`(u k₀) ^ (-ζ) + ζ * ∑ k ∈ Finset.Ico k₀ n, α k ≤ (u n) ^ (-ζ)`. -/
theorem inv_rpow_add_sum_le_inv_rpow_of_power_descent {ζ : ℝ} (hζ : 0 < ζ) {k₀ n : ℕ}
    {u α : ℕ → ℝ} (hu : ∀ k ≥ k₀, 0 ≤ u k) (hα : ∀ k ≥ k₀, 0 ≤ α k)
    (hstep : ∀ k ≥ k₀, u (k + 1) ≤ u k - α k * (u k) ^ (1 + ζ))
    (hn : k₀ ≤ n) (hpos : 0 < u n) :
    (u k₀) ^ (-ζ) + ζ * ∑ k ∈ Finset.Ico k₀ n, α k ≤ (u n) ^ (-ζ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => simp
  | succ d ih =>
    have hge : k₀ ≤ k₀ + d := Nat.le_add_right k₀ d
    have hpos_d : 0 < u (k₀ + d) :=
      hpos.trans_le (polyak_power_descent_le_of_le hu hα hstep hge (Nat.le_succ _))
    have hih := ih hge hpos_d
    rw [show k₀ + (d + 1) = k₀ + d + 1 by omega] at hpos ⊢
    have hj := inv_rpow_add_mul_le_inv_rpow_of_sub_ge hζ (hα _ hge) (hu _ hge) hpos
      (by linarith [hstep (k₀ + d) hge])
    rw [Finset.sum_Ico_succ_top hge, mul_add]; linarith

/-- Anchored closed-form upper bound for a time-varying Polyak power-law descent recurrence on
`Finset.Ico k₀ n`: if `ζ > 0`, `u k ≥ 0`, `α k ≥ 0`, and
`u (k + 1) ≤ u k - α k * (u k) ^ (1 + ζ)` for all `k ≥ k₀`, then for every `n ≥ k₀`,
`u n ≤ u k₀ / (1 + ζ * (u k₀) ^ ζ * ∑ k ∈ Finset.Ico k₀ n, α k) ^ (1 / ζ)`. -/
theorem polyak_power_descent_le_anchored_Ico {ζ : ℝ} (hζ : 0 < ζ) {k₀ n : ℕ} {u α : ℕ → ℝ}
    (hu : ∀ k ≥ k₀, 0 ≤ u k) (hα : ∀ k ≥ k₀, 0 ≤ α k)
    (hstep : ∀ k ≥ k₀, u (k + 1) ≤ u k - α k * (u k) ^ (1 + ζ)) (hn : k₀ ≤ n) :
    u n ≤ u k₀ / (1 + ζ * (u k₀) ^ ζ * ∑ k ∈ Finset.Ico k₀ n, α k) ^ (1 / ζ) := by
  have hu0 : 0 ≤ u k₀ := hu k₀ le_rfl
  set S : ℝ := ∑ k ∈ Finset.Ico k₀ n, α k
  have hS : 0 ≤ S := Finset.sum_nonneg fun k hk ↦ hα k (Finset.mem_Ico.mp hk).1
  have hden_base_pos : 0 < 1 + ζ * (u k₀) ^ ζ * S := by
    linarith [show 0 ≤ ζ * (u k₀) ^ ζ * S by positivity]
  have hden_pos : 0 < (1 + ζ * (u k₀) ^ ζ * S) ^ (1 / ζ) :=
    Real.rpow_pos_of_pos hden_base_pos _
  rcases eq_or_lt_of_le (hu n hn) with hzero | hpos
  · rw [← hzero]; exact div_nonneg hu0 hden_pos.le
  · have hpos0 : 0 < u k₀ :=
      hpos.trans_le (polyak_power_descent_le_of_le hu hα hstep le_rfl hn)
    have htele := inv_rpow_add_sum_le_inv_rpow_of_power_descent hζ hu hα hstep hn hpos
    have h0_pos : 0 < (u k₀) ^ ζ := Real.rpow_pos_of_pos hpos0 ζ
    have hmul := mul_le_mul_of_nonneg_left htele h0_pos.le
    have hcancel : (u k₀) ^ ζ * (u k₀) ^ (-ζ) = 1 := by
      rw [← Real.rpow_add hpos0, add_neg_cancel, Real.rpow_zero]
    have hratio : (u k₀) ^ ζ * (u n) ^ (-ζ) = (u k₀ / u n) ^ ζ := by
      rw [Real.div_rpow hpos0.le hpos.le ζ, Real.rpow_neg hpos.le, div_eq_mul_inv]
    have hle_pow : 1 + ζ * (u k₀) ^ ζ * S ≤ (u k₀ / u n) ^ ζ := by
      linarith [show (u k₀) ^ ζ * ((u k₀) ^ (-ζ) + ζ * S) = 1 + ζ * (u k₀) ^ ζ * S by
        rw [mul_add, hcancel]; ring]
    have hpow_inv : (1 + ζ * (u k₀) ^ ζ * S) ^ (1 / ζ) ≤ u k₀ / u n := by
      calc (1 + ζ * (u k₀) ^ ζ * S) ^ (1 / ζ)
          ≤ ((u k₀ / u n) ^ ζ) ^ (1 / ζ) :=
            Real.rpow_le_rpow hden_base_pos.le hle_pow (by positivity)
        _ = u k₀ / u n := by
            rw [← Real.rpow_mul (div_pos hpos0 hpos).le, mul_one_div_cancel hζ.ne', Real.rpow_one]
    rw [le_div_iff₀ hden_pos]; rw [le_div_iff₀ hpos] at hpow_inv; linarith

/-- Zero-indexed anchored closed-form upper bound for a time-varying Polyak power-law descent
recurrence: if `ζ > 0`, `u k ≥ 0`, `α k ≥ 0`, and `u (k + 1) ≤ u k - α k * (u k) ^ (1 + ζ)` for
all `k`, then for every `n : ℕ`,
`u n ≤ u 0 / (1 + ζ * (u 0) ^ ζ * ∑ k ∈ Finset.range n, α k) ^ (1 / ζ)`. -/
theorem polyak_power_descent_le_anchored {ζ : ℝ} (hζ : 0 < ζ) {u α : ℕ → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hα : ∀ k, 0 ≤ α k)
    (hstep : ∀ k, u (k + 1) ≤ u k - α k * (u k) ^ (1 + ζ)) (n : ℕ) :
    u n ≤ u 0 / (1 + ζ * (u 0) ^ ζ * ∑ k ∈ Finset.range n, α k) ^ (1 / ζ) := by
  rw [← Nat.Ico_zero_eq_range]
  exact polyak_power_descent_le_anchored_Ico hζ (fun k _ ↦ hu k) (fun k _ ↦ hα k)
    (fun k _ ↦ hstep k) (Nat.zero_le n)

/-- One-indexed anchored closed-form upper bound for a time-varying Polyak power-law descent
recurrence: if `ζ > 0`, `u s ≥ 0`, `α s ≥ 0`, and `u (s + 1) ≤ u s - α s * (u s) ^ (1 + ζ)` for
all `s ≥ 1`, then for every `t : ℕ`,
`u (t + 1) ≤ u 1 / (1 + ζ * (u 1) ^ ζ * ∑ s ∈ Finset.Icc 1 t, α s) ^ (1 / ζ)`. -/
theorem polyak_power_descent_le_anchored_Icc {ζ : ℝ} (hζ : 0 < ζ) {u α : ℕ → ℝ}
    (hu : ∀ s ≥ 1, 0 ≤ u s) (hα : ∀ s ≥ 1, 0 ≤ α s)
    (hstep : ∀ s ≥ 1, u (s + 1) ≤ u s - α s * (u s) ^ (1 + ζ)) (t : ℕ) :
    u (t + 1) ≤ u 1 / (1 + ζ * (u 1) ^ ζ * ∑ s ∈ Finset.Icc 1 t, α s) ^ (1 / ζ) := by
  rw [← Finset.Ico_add_one_right_eq_Icc]
  exact polyak_power_descent_le_anchored_Ico hζ hu hα hstep (Nat.succ_pos t)

/-- Initial-value-free universal upper bound for a time-varying Polyak power-law descent
recurrence on `Finset.Ico k₀ n`: if `ζ > 0`, `u k ≥ 0`, `α k ≥ 0`, and
`u (k + 1) ≤ u k - α k * (u k) ^ (1 + ζ)` for all `k ≥ k₀`, and
`0 < ∑ k ∈ Finset.Ico k₀ n, α k`, then
`u n ≤ (ζ * ∑ k ∈ Finset.Ico k₀ n, α k) ^ (-1 / ζ)`. -/
theorem polyak_power_descent_le_universal_Ico {ζ : ℝ} (hζ : 0 < ζ) {k₀ n : ℕ} {u α : ℕ → ℝ}
    (hu : ∀ k ≥ k₀, 0 ≤ u k) (hα : ∀ k ≥ k₀, 0 ≤ α k)
    (hstep : ∀ k ≥ k₀, u (k + 1) ≤ u k - α k * (u k) ^ (1 + ζ))
    (hsum : 0 < ∑ k ∈ Finset.Ico k₀ n, α k) :
    u n ≤ (ζ * ∑ k ∈ Finset.Ico k₀ n, α k) ^ (-1 / ζ) := by
  have hn : k₀ ≤ n := by
    by_contra hlt; rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty] at hsum
    exact lt_irrefl 0 hsum
  have hbase_pos : 0 < ζ * ∑ k ∈ Finset.Ico k₀ n, α k := mul_pos hζ hsum
  rcases eq_or_lt_of_le (hu n hn) with hzero | hpos
  · rw [← hzero]; exact (Real.rpow_pos_of_pos hbase_pos _).le
  · have hpos0 : 0 < u k₀ :=
      hpos.trans_le (polyak_power_descent_le_of_le hu hα hstep le_rfl hn)
    have htele := inv_rpow_add_sum_le_inv_rpow_of_power_descent hζ hu hα hstep hn hpos
    have hle : ζ * ∑ k ∈ Finset.Ico k₀ n, α k ≤ (u n) ^ (-ζ) := by
      linarith [Real.rpow_pos_of_pos hpos0 (-ζ)]
    calc u n
        = ((u n) ^ (-ζ)) ^ (-1 / ζ) := by
            rw [← Real.rpow_mul hpos.le, show (-ζ) * (-1 / ζ) = 1 by field_simp [hζ.ne'],
              Real.rpow_one]
      _ ≤ (ζ * ∑ k ∈ Finset.Ico k₀ n, α k) ^ (-1 / ζ) :=
            Real.rpow_le_rpow_of_nonpos hbase_pos hle
              (div_nonpos_of_nonpos_of_nonneg (by norm_num) hζ.le)

/-- Zero-indexed initial-value-free universal upper bound for a time-varying Polyak power-law
descent recurrence when `0 < ∑ k ∈ Finset.range n, α k`. -/
theorem polyak_power_descent_le_universal {ζ : ℝ} (hζ : 0 < ζ) {n : ℕ} {u α : ℕ → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hα : ∀ k, 0 ≤ α k)
    (hstep : ∀ k, u (k + 1) ≤ u k - α k * (u k) ^ (1 + ζ))
    (hsum : 0 < ∑ k ∈ Finset.range n, α k) :
    u n ≤ (ζ * ∑ k ∈ Finset.range n, α k) ^ (-1 / ζ) := by
  rw [← Nat.Ico_zero_eq_range] at hsum ⊢
  exact polyak_power_descent_le_universal_Ico hζ (fun k _ ↦ hu k) (fun k _ ↦ hα k)
    (fun k _ ↦ hstep k) hsum

/-- Convergence to zero of a time-varying Polyak power-law descent sequence under nonsummable
nonnegative stepsizes `¬ Summable α`. -/
theorem tendsto_zero_of_polyak_power_descent_of_not_summable {ζ : ℝ} (hζ : 0 < ζ) {k₀ : ℕ}
    {u α : ℕ → ℝ} (hu : ∀ k ≥ k₀, 0 ≤ u k) (hα : ∀ k ≥ k₀, 0 ≤ α k)
    (hstep : ∀ k ≥ k₀, u (k + 1) ≤ u k - α k * (u k) ^ (1 + ζ)) (hnsum : ¬ Summable α) :
    Tendsto u atTop (nhds 0) := by
  have hnsum_shift : ¬ Summable (fun j ↦ α (k₀ + j)) := fun hs ↦
    hnsum ((summable_nat_add_iff k₀).mp (hs.congr fun j ↦ by rw [Nat.add_comm]))
  have hdiv : Tendsto (fun d ↦ ∑ j ∈ Finset.range d, α (k₀ + j)) atTop atTop :=
    not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j ↦ hα (k₀ + j) (Nat.le_add_right k₀ j))
      |>.mp hnsum_shift
  have hIco_atTop : Tendsto (fun n ↦ ∑ k ∈ Finset.Ico k₀ n, α k) atTop atTop := by
    refine (hdiv.comp (tendsto_sub_atTop_nat k₀)).congr' ?_
    filter_upwards [eventually_ge_atTop k₀] with n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [Function.comp_apply, Nat.add_sub_cancel_left]
    clear hn; induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, ih, show k₀ + (d + 1) = k₀ + d + 1 by omega,
        Finset.sum_Ico_succ_top (Nat.le_add_right k₀ d)]
  have hbound_zero :
      Tendsto (fun n ↦ (ζ * ∑ k ∈ Finset.Ico k₀ n, α k) ^ (-1 / ζ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (div_pos one_pos hζ)).comp (Tendsto.const_mul_atTop hζ hIco_atTop)
      |>.congr fun _ ↦ by dsimp; rw [neg_div]
  refine squeeze_zero' (eventually_ge_atTop k₀ |>.mono fun n hn ↦ hu n hn) ?_ hbound_zero
  filter_upwards [hIco_atTop.eventually_gt_atTop 0] with n hpos
  exact polyak_power_descent_le_universal_Ico hζ hu hα hstep hpos

/-! ### 2. Power-stepsize partial-sum lower bounds -/

private lemma sum_Icc_one_sub_eq (g : ℕ → ℝ) (n : ℕ) :
    ∑ s ∈ Finset.Icc 1 n, (g (s + 1) - g s) = g (n + 1) - g 1 := by
  induction n with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_Icc_succ_top (by omega), ihm]
    ring

/-- Lower bound on diminishing power-stepsize partial sums for `0 ≤ ν < 1`: for every `t : ℕ`,
`(1 / (1 - ν)) * ((t + 1 : ℝ) ^ (1 - ν) - 1) ≤ ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (-ν)`. -/
theorem div_mul_rpow_sub_one_le_sum_Icc_rpow_neg {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) (t : ℕ) :
    (1 / (1 - ν)) * ((t + 1 : ℝ) ^ (1 - ν) - 1) ≤ ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (-ν) := by
  set p : ℝ := 1 - ν
  have hp0 : 0 < p := sub_pos.mpr hν1
  have hstep : ∀ s ∈ Finset.Icc 1 t,
      (((s : ℝ) + 1) ^ p - (s : ℝ) ^ p) / p ≤ (s : ℝ) ^ (-ν) := fun s hs ↦ by
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hs).1
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hp0.le (show 0 ≤ 1 - p by linarith)
      (by positivity : 0 ≤ 1 + 1 / (s : ℝ)) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one] at hamgm
    have hmul := mul_le_mul_of_nonneg_left
      (show (1 + 1 / (s : ℝ)) ^ p ≤ 1 + p * (1 / (s : ℝ)) by linarith)
      (Real.rpow_nonneg hs_pos.le p)
    have hlhs : (s : ℝ) ^ p * (1 + 1 / (s : ℝ)) ^ p = ((s : ℝ) + 1) ^ p := by
      rw [← Real.mul_rpow hs_pos.le (by positivity)]; congr 1; field_simp [hs_pos.ne']
    have hrhs : (s : ℝ) ^ p * (1 + p * (1 / (s : ℝ))) = (s : ℝ) ^ p + p * (s : ℝ) ^ (-ν) := by
      have hexp : (s : ℝ) ^ p * (1 / (s : ℝ)) = (s : ℝ) ^ (-ν) := by
        rw [one_div, ← Real.rpow_neg_one (s : ℝ), ← Real.rpow_add hs_pos]; congr 1; dsimp [p]; ring
      rw [mul_add, mul_one, ← mul_assoc, mul_comm ((s : ℝ) ^ p) p, mul_assoc, hexp]
    rw [div_le_iff₀ hp0]; linarith
  have htel :
      ∑ s ∈ Finset.Icc 1 t, (((s : ℝ) + 1) ^ p - (s : ℝ) ^ p) = ((t : ℝ) + 1) ^ p - 1 := by
    simpa [Nat.cast_add, Nat.cast_one, Real.one_rpow] using
      sum_Icc_one_sub_eq (fun s : ℕ ↦ (s : ℝ) ^ p) t
  calc (1 / p) * (((t : ℝ) + 1) ^ p - 1)
      = ∑ s ∈ Finset.Icc 1 t, (((s : ℝ) + 1) ^ p - (s : ℝ) ^ p) / p := by
          rw [← htel, one_div, inv_mul_eq_div, div_eq_mul_inv, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ (div_eq_mul_inv _ _).symm
    _ ≤ ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (-ν) := Finset.sum_le_sum hstep

/-- Logarithmic lower bound on harmonic partial sums (`ν = 1`): for every `t : ℕ`,
`Real.log (t + 1) ≤ ∑ s ∈ Finset.Icc 1 t, (s : ℝ)⁻¹`. -/
theorem log_add_one_le_sum_Icc_inv (t : ℕ) :
    Real.log (t + 1) ≤ ∑ s ∈ Finset.Icc 1 t, (s : ℝ)⁻¹ := by
  have hstep : ∀ s ∈ Finset.Icc 1 t, Real.log ((s : ℝ) + 1) - Real.log (s : ℝ) ≤ (s : ℝ)⁻¹ := by
    intro s hs
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hs).1
    have hlog_eq : Real.log ((s : ℝ) + 1) - Real.log (s : ℝ) = Real.log (1 + (s : ℝ)⁻¹) := by
      rw [← Real.log_div (by positivity) hs_pos.ne']; congr 1; field_simp [hs_pos.ne']
    rw [hlog_eq]; linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (s : ℝ)⁻¹)]
  have htel :
      ∑ s ∈ Finset.Icc 1 t, (Real.log ((s : ℝ) + 1) - Real.log (s : ℝ)) = Real.log (t + 1) := by
    simpa [Nat.cast_add, Nat.cast_one, Real.log_one, sub_zero] using
      sum_Icc_one_sub_eq (fun s : ℕ ↦ Real.log (s : ℝ)) t
  rw [← htel]; exact Finset.sum_le_sum hstep

/-! ### 3. Exact asymptotics of perturbed power-law fixed-point iterations -/

/-- Cesàro increment limit: if the forward differences `a (n + 1) - a n` converge to `L`, then
`a n / n` converges to `L` as `n → ∞`. -/
theorem tendsto_div_nat_of_tendsto_sub {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n ↦ a (n + 1) - a n) atTop (nhds L)) :
    Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop (nhds L) := by
  have hsum := h.cesaro.add (tendsto_const_nhds (x := a 0).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hsum
  exact hsum.congr fun n ↦ by rw [Finset.sum_range_sub]; ring

private lemma exists_delta_basin_bounds {f : ℝ → ℝ} {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hf : (fun x ↦ f x - (x - c * x ^ (1 + r))) =o[nhdsWithin 0 (Set.Ioi 0)]
      (fun x ↦ x ^ (1 + r))) :
    ∃ δ > 0, ∀ x ∈ Set.Ioo 0 δ,
      0 < f x ∧ f x < x ∧
      x - (3 * c / 2) * x ^ (1 + r) ≤ f x ∧ f x ≤ x - (c / 2) * x ^ (1 + r) := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hf.bound (half_pos hc))
  set δ₂ : ℝ := (1 / (2 * c)) ^ (1 / r)
  have hδ₂_pos : 0 < δ₂ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := hx.1
  have hnorm : ‖f x - (x - c * x ^ (1 + r))‖ ≤ c / 2 * ‖x ^ (1 + r)‖ :=
    hδ₁ ⟨hx_pos, hx.2.trans_le (min_le_left _ _)⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx_pos (1 + r))] at hnorm
  obtain ⟨hlow_abs, hhigh_abs⟩ := abs_le.mp hnorm
  have hlow : x - (3 * c / 2) * x ^ (1 + r) ≤ f x := by linarith
  have hhigh : f x ≤ x - (c / 2) * x ^ (1 + r) := by linarith
  have hlt_x : f x < x := by
    linarith [mul_pos (half_pos hc) (Real.rpow_pos_of_pos hx_pos (1 + r))]
  have hxr_lt : x ^ r < 1 / (2 * c) := by
    calc x ^ r < δ₂ ^ r := Real.rpow_lt_rpow hx_pos.le (hx.2.trans_le (min_le_right _ _)) hr
      _ = 1 / (2 * c) := by
          dsimp [δ₂]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one]
  have hmul_lt : (3 * c / 2) * x ^ r < 1 := by
    calc (3 * c / 2) * x ^ r < (3 * c / 2) * (1 / (2 * c)) :=
          mul_lt_mul_of_pos_left hxr_lt (by positivity)
      _ = 3 / 4 := by field_simp [hc.ne']; ring
      _ < 1 := by norm_num
  have hpos_fx : 0 < f x := by
    have : 0 < x * (1 - (3 * c / 2) * x ^ r) := mul_pos hx_pos (by linarith)
    nlinarith [hlow, show x ^ (1 + r) = x * x ^ r by rw [Real.rpow_add hx_pos 1 r, Real.rpow_one]]
  exact ⟨hpos_fx, hlt_x, hlow, hhigh⟩

/-- Right-hand reciprocal-power jump limit: if `c > 0`, `r > 0`, and
`f x - (x - c * x ^ (1 + r)) = o(x ^ (1 + r))` as `x → 0⁺`, then
`(f x) ^ (-r) - x ^ (-r) → c * r` as `x → 0⁺`. -/
theorem tendsto_rpow_neg_sub_of_isLittleO_sub_rpow {f : ℝ → ℝ} {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hf : (fun x ↦ f x - (x - c * x ^ (1 + r))) =o[nhdsWithin 0 (Set.Ioi 0)]
      (fun x ↦ x ^ (1 + r))) :
    Tendsto (fun x ↦ (f x) ^ (-r) - x ^ (-r)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (c * r)) := by
  -- Step 1: establish the relative increment `q x = f x / x - 1` and its limits `q x / x^r → -c`
  -- and `q x → 0` inside `{0}ᶜ` on the local basin `(0, δ)`.
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_basin_bounds hc hr hf
  set q : ℝ → ℝ := fun x ↦ f x / x - 1
  have hq_div : Tendsto (fun x ↦ q x / x ^ r) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-c)) := by
    have hadd := tendsto_const_nhds (x := -c).add hf.tendsto_div_nhds_zero
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    dsimp [q]
    rw [Real.rpow_add hx 1 r, Real.rpow_one]
    field_simp [hx.ne', (Real.rpow_pos_of_pos hx r).ne']; ring
  have hxr_zero : Tendsto (fun x : ℝ ↦ x ^ r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [Real.zero_rpow hr.ne'] using
      (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto.mono_left nhdsWithin_le_nhds
  have hq_zero : Tendsto q (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hmul := hq_div.mul hxr_zero; rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact div_mul_cancel₀ (q x) (Real.rpow_pos_of_pos hx r).ne'
  have hIoo_mem : Set.Ioo 0 δ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨δ, hδ_pos, Subset.rfl⟩
  have hq_nhdsNe : Tendsto q (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within q hq_zero ?_
    filter_upwards [hIoo_mem] with x hx
    rw [Set.mem_compl_singleton_iff]
    have hdiv_lt : f x / x < 1 := (div_lt_one hx.1).mpr (hδ x hx).2.1
    dsimp [q]; linarith
  -- Step 2: combine the derivative slope of `(1 + y) ^ (-r)` at `0` with `q x / x ^ r → -c`.
  have hderiv : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ (-r)) (-r) 0 := by
    have hone_add : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    simpa using hone_add.rpow_const (p := -r) (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))
  have hslope : Tendsto (fun y : ℝ ↦ y⁻¹ * ((1 + y) ^ (-r) - 1))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-r)) := by
    simpa using hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hprod := (hslope.comp hq_nhdsNe).mul hq_div
  rw [show -r * -c = c * r by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [hIoo_mem] with x hx
  obtain ⟨hfx_pos, hfx_lt, _, _⟩ := hδ x hx
  have hx_pos : 0 < x := hx.1
  have hq_ne : q x ≠ 0 := by
    have := (div_lt_one hx_pos).mpr hfx_lt; dsimp [q]; linarith
  dsimp [Function.comp]
  rw [show 1 + q x = f x / x by dsimp [q]; ring, inv_mul_eq_div, div_mul_div_cancel₀ hq_ne,
    Real.div_rpow hfx_pos.le hx_pos.le (-r), Real.rpow_neg hx_pos.le r, Real.rpow_neg hfx_pos.le r]
  field_simp [(Real.rpow_pos_of_pos hx_pos r).ne']

/-- Asymptotic equivalence `u t ~ (c * r * t) ^ (-1 / r)` from the rescaled limit
`t ^ (1 / r) * u t → (c * r) ^ (-1 / r)` for `c > 0` and `r > 0`. -/
theorem isEquivalent_of_tendsto_rpow_mul {c r : ℝ} (hc : 0 < c) (hr : 0 < r) {u : ℕ → ℝ}
    (h : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (1 / r) * u t) atTop (nhds ((c * r) ^ (-1 / r)))) :
    Asymptotics.IsEquivalent atTop u (fun t : ℕ ↦ (c * r * (t : ℝ)) ^ (-1 / r)) := by
  have hcr_pos : 0 < c * r := mul_pos hc hr
  have hlim_pos : 0 < (c * r) ^ (-1 / r) := Real.rpow_pos_of_pos hcr_pos _
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hdiv := h.div_const ((c * r) ^ (-1 / r))
  rw [div_self hlim_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  dsimp
  rw [Real.mul_rpow hcr_pos.le ht_pos.le, neg_div (r) 1, Real.rpow_neg ht_pos.le]
  field_simp [hlim_pos.ne', (Real.rpow_pos_of_pos ht_pos (1 / r)).ne']

private lemma isTheta_rpow_of_isEquivalent {c r : ℝ} (hc : 0 < c) (hr : 0 < r) {u : ℕ → ℝ}
    (heq : Asymptotics.IsEquivalent atTop u (fun t : ℕ ↦ (c * r * (t : ℝ)) ^ (-1 / r))) :
    u =Θ[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 / r)) := by
  have hcr_pos : 0 < c * r := mul_pos hc hr
  have hlim_ne : (c * r) ^ (-1 / r) ≠ 0 := (Real.rpow_pos_of_pos hcr_pos _).ne'
  have hfun : (fun t : ℕ ↦ (c * r * (t : ℝ)) ^ (-1 / r)) =
      fun t : ℕ ↦ (c * r) ^ (-1 / r) * (t : ℝ) ^ (-1 / r) := by
    ext t
    exact Real.mul_rpow hcr_pos.le (Nat.cast_nonneg t)
  exact heq.isTheta.trans (hfun ▸ (Asymptotics.isTheta_const_mul_left hlim_ne).mpr
    (Asymptotics.isTheta_refl _ _))

/-- Local-basin exact asymptotics for a perturbed power-law fixed-point iteration: if `c > 0`,
`r > 0`, and `f x - (x - c * x ^ (1 + r)) = o(x ^ (1 + r))` as `x → 0⁺`, then there exists `δ > 0`
such that every orbit `u (t + 1) = f (u t)` starting in `(0, δ)` remains in `(0, δ)`, is strictly
decreasing, converges to `0`, and satisfies `t ^ (1 / r) * u t → (c * r) ^ (-1 / r)`,
`u t ~ (c * r * t) ^ (-1 / r)`, and `u t = Θ(t ^ (-1 / r))`. -/
theorem exists_delta_asymptotics_of_isLittleO_sub_rpow {f : ℝ → ℝ} {c r : ℝ}
    (hc : 0 < c) (hr : 0 < r)
    (hf : (fun x ↦ f x - (x - c * x ^ (1 + r))) =o[nhdsWithin 0 (Set.Ioi 0)]
      (fun x ↦ x ^ (1 + r))) :
    ∃ δ > 0, ∀ u : ℕ → ℝ, u 0 ∈ Set.Ioo 0 δ → (∀ t, u (t + 1) = f (u t)) →
      (∀ t, u t ∈ Set.Ioo 0 δ) ∧ StrictAnti u ∧ Tendsto u atTop (nhds 0) ∧
      Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (1 / r) * u t) atTop (nhds ((c * r) ^ (-1 / r))) ∧
      Asymptotics.IsEquivalent atTop u (fun t : ℕ ↦ (c * r * (t : ℝ)) ^ (-1 / r)) ∧
      u =Θ[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 / r)) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_basin_bounds hc hr hf
  have hjump := tendsto_rpow_neg_sub_of_isLittleO_sub_rpow hc hr hf
  refine ⟨δ, hδ_pos, fun u hu0 hiter ↦ ?_⟩
  -- Step 1: basin invariance `(0, δ)` and strict decrease along the orbit.
  have hmem : ∀ t, u t ∈ Set.Ioo 0 δ := fun t ↦ by
    induction t with
    | zero => exact hu0
    | succ t ih => rw [hiter t]; exact ⟨(hδ (u t) ih).1, (hδ (u t) ih).2.1.trans ih.2⟩
  have hanti : StrictAnti u :=
    strictAnti_nat_of_succ_lt fun t ↦ by rw [hiter t]; exact (hδ (u t) (hmem t)).2.1
  -- Step 2: convergence `u t → 0` from Polyak's nonsummable power-law descent theorem.
  have hu_zero : Tendsto u atTop (nhds 0) := by
    have hstep : ∀ k, u (k + 1) ≤ u k - (c / 2) * (u k) ^ (1 + r) := fun k ↦ by
      rw [hiter k]; exact (hδ (u k) (hmem k)).2.2.2
    refine tendsto_zero_of_polyak_power_descent_of_not_summable hr (k₀ := 0)
      (fun k _ ↦ (hmem k).1.le) (fun _ _ ↦ (half_pos hc).le) (fun k _ ↦ hstep k) ?_
    exact mt Summable.tendsto_atTop_zero fun h0 ↦
      (half_pos hc).ne' (tendsto_nhds_unique tendsto_const_nhds h0)
  -- Step 3: reciprocal-power Cesàro average `(u t) ^ (-r) / t → c * r`.
  have hu_nhdsWithin : Tendsto u atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_zero
      (Eventually.of_forall fun t ↦ (hmem t).1)
  have hdiv : Tendsto (fun t : ℕ ↦ (u t) ^ (-r) / (t : ℝ)) atTop (nhds (c * r)) :=
    tendsto_div_nat_of_tendsto_sub ((hjump.comp hu_nhdsWithin).congr fun t ↦ by dsimp; rw [hiter t])
  -- Step 4: invert power `-r` to obtain `t ^ (1 / r) * u t → (c * r) ^ (-1 / r)`, `~`, and `=Θ`.
  have hrpow_cont : ContinuousAt (fun y : ℝ ↦ y ^ (-1 / r)) (c * r) :=
    Real.continuousAt_rpow_const (c * r) (-1 / r) (Or.inl (mul_pos hc hr).ne')
  have hscale :
      Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (1 / r) * u t) atTop (nhds ((c * r) ^ (-1 / r))) := by
    refine (hrpow_cont.tendsto.comp hdiv).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hut_pos : 0 < u t := (hmem t).1
    dsimp [Function.comp]
    rw [Real.div_rpow (Real.rpow_nonneg hut_pos.le (-r)) ht_pos.le (-1 / r),
      ← Real.rpow_mul hut_pos.le,
      show (-r) * (-1 / r) = 1 by field_simp [hr.ne'],
      Real.rpow_one, neg_div r 1, Real.rpow_neg ht_pos.le, div_inv_eq_mul, mul_comm]
  have hequiv := isEquivalent_of_tendsto_rpow_mul hc hr hscale
  exact ⟨hmem, hanti, hu_zero, hscale, hequiv, isTheta_rpow_of_isEquivalent hc hr hequiv⟩

private lemma tendsto_rpow_mul_of_shift {r L : ℝ} {u : ℕ → ℝ} (T : ℕ)
    (h : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (1 / r) * u (t + T)) atTop (nhds L)) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (1 / r) * u t) atTop (nhds L) := by
  have hsub_lim :
      Tendsto (fun t : ℕ ↦ ((t - T : ℕ) : ℝ) ^ (1 / r) * u (t - T + T)) atTop (nhds L) :=
    h.comp (tendsto_sub_atTop_nat T)
  have hratio_one : Tendsto (fun t : ℕ ↦ ((t : ℝ) / ((t - T : ℕ) : ℝ)) ^ (1 / r))
      atTop (nhds 1) := by
    have hT_div : Tendsto (fun d : ℕ ↦ 1 + (T : ℝ) / (d : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := (T : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have hbase : Tendsto (fun t : ℕ ↦ (t : ℝ) / ((t - T : ℕ) : ℝ)) atTop (nhds 1) := by
      refine (hT_div.comp (tendsto_sub_atTop_nat T)).congr' ?_
      filter_upwards [eventually_gt_atTop T] with t ht
      dsimp [Function.comp]
      have hd_pos : (0 : ℝ) < ((t - T : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht)
      have ht_eq : (t : ℝ) = ((t - T : ℕ) : ℝ) + (T : ℝ) := by
        exact_mod_cast (Nat.sub_add_cancel ht.le).symm
      rw [ht_eq]; field_simp [hd_pos.ne']
    have hlim := (Real.continuousAt_rpow_const 1 (1 / r) (Or.inl one_ne_zero)).tendsto.comp hbase
    rw [Real.one_rpow] at hlim; exact hlim.congr fun _ ↦ rfl
  have hmul := hratio_one.mul hsub_lim; rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop T] with t ht
  have hd_pos : (0 : ℝ) < ((t - T : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le T) ht)
  rw [Nat.sub_add_cancel ht.le, Real.div_rpow ht_pos.le hd_pos.le (1 / r)]
  field_simp [(Real.rpow_pos_of_pos hd_pos (1 / r)).ne']

private lemma shifted_asymptotics_of_zero {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    {k₀ : ℕ} {u : ℕ → ℝ}
    (hanti : StrictAnti fun t ↦ u (t + k₀))
    (hzero : Tendsto (fun t ↦ u (t + k₀)) atTop (nhds 0))
    (hscale :
      Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (1 / r) * u (t + k₀)) atTop (nhds ((c * r) ^ (-1 / r)))) :
    StrictAntiOn u (Set.Ici k₀) ∧ Tendsto u atTop (nhds 0) ∧
    Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (1 / r) * u t) atTop (nhds ((c * r) ^ (-1 / r))) ∧
    Asymptotics.IsEquivalent atTop u (fun t : ℕ ↦ (c * r * (t : ℝ)) ^ (-1 / r)) ∧
    u =Θ[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 / r)) := by
  have hu_anti : StrictAntiOn u (Set.Ici k₀) := fun a ha b hb hab ↦ by
    obtain ⟨da, rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨db, rfl⟩ := Nat.exists_eq_add_of_le hb
    simpa [Nat.add_comm] using hanti (show da < db by omega)
  have hu_zero : Tendsto u atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat k₀).mp hzero
  have hu_scale := tendsto_rpow_mul_of_shift k₀ hscale
  have hequiv := isEquivalent_of_tendsto_rpow_mul hc hr hu_scale
  exact ⟨hu_anti, hu_zero, hu_scale, hequiv, isTheta_rpow_of_isEquivalent hc hr hequiv⟩

/-- Uniform shifted-index (`∀ k₀ : ℕ, t ≥ k₀`) local-basin exact asymptotics for a perturbed
power-law fixed-point iteration `u (t + 1) = f (u t)` (`t ≥ k₀`), with `δ > 0` independent of
`k₀`. -/
theorem exists_delta_forall_Ici_asymptotics_of_isLittleO_sub_rpow {f : ℝ → ℝ} {c r : ℝ}
    (hc : 0 < c) (hr : 0 < r)
    (hf : (fun x ↦ f x - (x - c * x ^ (1 + r))) =o[nhdsWithin 0 (Set.Ioi 0)]
      (fun x ↦ x ^ (1 + r))) :
    ∃ δ > 0, ∀ (k₀ : ℕ) (u : ℕ → ℝ),
      u k₀ ∈ Set.Ioo 0 δ → (∀ t ≥ k₀, u (t + 1) = f (u t)) →
      (∀ t ≥ k₀, u t ∈ Set.Ioo 0 δ) ∧ StrictAntiOn u (Set.Ici k₀) ∧ Tendsto u atTop (nhds 0) ∧
      Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (1 / r) * u t) atTop (nhds ((c * r) ^ (-1 / r))) ∧
      Asymptotics.IsEquivalent atTop u (fun t : ℕ ↦ (c * r * (t : ℝ)) ^ (-1 / r)) ∧
      u =Θ[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 / r)) := by
  obtain ⟨δ, hδ_pos, hloc⟩ := exists_delta_asymptotics_of_isLittleO_sub_rpow hc hr hf
  refine ⟨δ, hδ_pos, fun k₀ u huk₀ hiter ↦ ?_⟩
  set v : ℕ → ℝ := fun t ↦ u (t + k₀)
  have hv_iter : ∀ t, v (t + 1) = f (v t) := fun t ↦ by
    dsimp [v]; rw [Nat.add_right_comm]; exact hiter (t + k₀) (Nat.le_add_left k₀ t)
  obtain ⟨hv_mem, hv_anti, hv_zero, hv_scale, _, _⟩ := hloc v (by simpa [v] using huk₀) hv_iter
  have hu_mem : ∀ t ≥ k₀, u t ∈ Set.Ioo 0 δ := fun t ht ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht; simpa [v, Nat.add_comm] using hv_mem d
  exact ⟨hu_mem, shifted_asymptotics_of_zero hc hr hv_anti hv_zero hv_scale⟩

/-- Shifted-index (`t ≥ k₀`) local-basin exact asymptotics for a perturbed power-law fixed-point
iteration `u (t + 1) = f (u t)` (`t ≥ k₀`). -/
theorem exists_delta_asymptotics_Ici_of_isLittleO_sub_rpow {f : ℝ → ℝ} {c r : ℝ}
    (hc : 0 < c) (hr : 0 < r)
    (hf : (fun x ↦ f x - (x - c * x ^ (1 + r))) =o[nhdsWithin 0 (Set.Ioi 0)]
      (fun x ↦ x ^ (1 + r))) (k₀ : ℕ) :
    ∃ δ > 0, ∀ u : ℕ → ℝ, u k₀ ∈ Set.Ioo 0 δ → (∀ t ≥ k₀, u (t + 1) = f (u t)) →
      (∀ t ≥ k₀, u t ∈ Set.Ioo 0 δ) ∧ StrictAntiOn u (Set.Ici k₀) ∧ Tendsto u atTop (nhds 0) ∧
      Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (1 / r) * u t) atTop (nhds ((c * r) ^ (-1 / r))) ∧
      Asymptotics.IsEquivalent atTop u (fun t : ℕ ↦ (c * r * (t : ℝ)) ^ (-1 / r)) ∧
      u =Θ[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 / r)) := by
  obtain ⟨δ, hδ_pos, hfor⟩ := exists_delta_forall_Ici_asymptotics_of_isLittleO_sub_rpow hc hr hf
  exact ⟨δ, hδ_pos, hfor k₀⟩

/-- Global-basin exact asymptotics for a perturbed power-law fixed-point iteration: if `c > 0`,
`r > 0`, `f x - (x - c * x ^ (1 + r)) = o(x ^ (1 + r))` as `x → 0⁺`, `f` is continuous on `(0, ∞)`,
and `0 < f x < x` for all `x > 0`, then every orbit `u (t + 1) = f (u t)` starting at any
`u 0 > 0` (without smallness restriction) is strictly decreasing, converges to `0`, and satisfies
`t ^ (1 / r) * u t → (c * r) ^ (-1 / r)`, `u t ~ (c * r * t) ^ (-1 / r)`, and
`u t = Θ(t ^ (-1 / r))`. -/
theorem asymptotics_of_continuousOn_lt_self_isLittleO_sub_rpow {f : ℝ → ℝ} {c r : ℝ}
    (hc : 0 < c) (hr : 0 < r)
    (hf : (fun x ↦ f x - (x - c * x ^ (1 + r))) =o[nhdsWithin 0 (Set.Ioi 0)]
      (fun x ↦ x ^ (1 + r)))
    (hcont : ContinuousOn f (Set.Ioi 0)) (hmap : ∀ x > 0, 0 < f x ∧ f x < x)
    {u : ℕ → ℝ} (hu0 : 0 < u 0) (hiter : ∀ t, u (t + 1) = f (u t)) :
    StrictAnti u ∧ Tendsto u atTop (nhds 0) ∧
    Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (1 / r) * u t) atTop (nhds ((c * r) ^ (-1 / r))) ∧
    Asymptotics.IsEquivalent atTop u (fun t : ℕ ↦ (c * r * (t : ℝ)) ^ (-1 / r)) ∧
    u =Θ[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 / r)) := by
  -- Step 1: global positivity and strict decrease of the orbit.
  have hu_pos : ∀ t, 0 < u t := fun t ↦ by
    induction t with
    | zero => exact hu0
    | succ t ih => rw [hiter t]; exact (hmap (u t) ih).1
  have hanti : StrictAnti u :=
    strictAnti_nat_of_succ_lt fun t ↦ by rw [hiter t]; exact (hmap (u t) (hu_pos t)).2
  -- Step 2: convergence `u t → 0` by continuity of `f` on `(0, ∞)` and `f x < x`.
  set L : ℝ := ⨅ t, u t
  have hlim_L : Tendsto u atTop (nhds L) :=
    tendsto_atTop_ciInf hanti.antitone ⟨0, fun _ ⟨t, ht⟩ ↦ ht ▸ (hu_pos t).le⟩
  have hL_eq_zero : L = 0 := by
    rcases eq_or_lt_of_le (Real.iInf_nonneg fun t ↦ (hu_pos t).le) with h0 | hL_pos
    · exact h0.symm
    · have hfL := (hcont.continuousAt (isOpen_Ioi.mem_nhds hL_pos)).tendsto.comp hlim_L
        |>.congr fun t ↦ (hiter t).symm
      exact absurd (tendsto_nhds_unique hfL (hlim_L.comp (tendsto_add_atTop_nat 1)))
        (hmap L hL_pos).2.ne
  have hu_zero : Tendsto u atTop (nhds 0) := hL_eq_zero ▸ hlim_L
  -- Step 3: enter the local basin `(0, δ)` at some finite index `T` and unshift the rate.
  obtain ⟨δ, hδ_pos, hloc⟩ := exists_delta_asymptotics_of_isLittleO_sub_rpow hc hr hf
  obtain ⟨T, hT⟩ := (hu_zero.eventually (gt_mem_nhds hδ_pos)).exists
  have hv_iter : ∀ t, u (t + 1 + T) = f (u (t + T)) := fun t ↦ by
    rw [Nat.add_right_comm]; exact hiter (t + T)
  obtain ⟨_, _, _, hv_scale, _, _⟩ :=
    hloc (fun t ↦ u (t + T)) (by simpa using (⟨hu_pos T, hT⟩ : u T ∈ Set.Ioo 0 δ)) hv_iter
  have hu_scale := tendsto_rpow_mul_of_shift T hv_scale
  have hequiv := isEquivalent_of_tendsto_rpow_mul hc hr hu_scale
  exact ⟨hanti, hu_zero, hu_scale, hequiv, isTheta_rpow_of_isEquivalent hc hr hequiv⟩

/-- Shifted-index (`t ≥ k₀`) global-basin exact asymptotics for a perturbed power-law fixed-point
iteration when `f` is continuous on `(0, ∞)` and satisfies `0 < f x < x` for all `x > 0`. -/
theorem asymptotics_Ici_of_continuousOn_lt_self_isLittleO_sub_rpow {f : ℝ → ℝ} {c r : ℝ}
    (hc : 0 < c) (hr : 0 < r)
    (hf : (fun x ↦ f x - (x - c * x ^ (1 + r))) =o[nhdsWithin 0 (Set.Ioi 0)]
      (fun x ↦ x ^ (1 + r)))
    (hcont : ContinuousOn f (Set.Ioi 0)) (hmap : ∀ x > 0, 0 < f x ∧ f x < x)
    {k₀ : ℕ} {u : ℕ → ℝ} (huk₀ : 0 < u k₀) (hiter : ∀ t ≥ k₀, u (t + 1) = f (u t)) :
    StrictAntiOn u (Set.Ici k₀) ∧ Tendsto u atTop (nhds 0) ∧
    Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (1 / r) * u t) atTop (nhds ((c * r) ^ (-1 / r))) ∧
    Asymptotics.IsEquivalent atTop u (fun t : ℕ ↦ (c * r * (t : ℝ)) ^ (-1 / r)) ∧
    u =Θ[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 / r)) := by
  set v : ℕ → ℝ := fun t ↦ u (t + k₀)
  have hv_iter : ∀ t, v (t + 1) = f (v t) := fun t ↦ by
    dsimp [v]; rw [Nat.add_right_comm]; exact hiter (t + k₀) (Nat.le_add_left k₀ t)
  obtain ⟨hv_anti, hv_zero, hv_scale, _, _⟩ :=
    asymptotics_of_continuousOn_lt_self_isLittleO_sub_rpow hc hr hf hcont hmap
      (by simpa [v] using huk₀) hv_iter
  exact shifted_asymptotics_of_zero hc hr hv_anti hv_zero hv_scale

/-! ### 4. Nontrivial witnesses and sharpness counterexample -/

/-- Positive asymptotic-expansion witness: the rational map `x ↦ x / (1 + x)` satisfies
`x / (1 + x) - (x - x ^ (1 + 1)) = o(x ^ (1 + 1))` as `x → 0⁺`. -/
theorem isLittleO_div_one_add_sub_sq :
    (fun x : ℝ ↦ x / (1 + x) - (x - 1 * x ^ ((1 : ℝ) + 1))) =o[nhdsWithin 0 (Set.Ioi 0)]
      (fun x : ℝ ↦ x ^ ((1 : ℝ) + 1)) := by
  rw [Asymptotics.isLittleO_iff_exists_eq_mul]
  refine ⟨fun x ↦ x / (1 + x), ?_, ?_⟩
  · have hcont : ContinuousAt (fun x : ℝ ↦ x / (1 + x)) 0 :=
      continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    dsimp; rw [show x ^ ((1 : ℝ) + 1) = x ^ 2 by norm_num]
    field_simp [(by linarith : 1 + x ≠ 0)]; ring

/-- Global `1 / t` asymptotic witness for the rational fixed-point iteration
`u (t + 1) = u t / (1 + u t)` from any initial value `u 0 > 0`. -/
theorem asymptotics_div_one_add_iter {u : ℕ → ℝ} (hu0 : 0 < u 0)
    (hiter : ∀ t, u (t + 1) = u t / (1 + u t)) :
    StrictAnti u ∧ Tendsto u atTop (nhds 0) ∧
    Tendsto (fun t : ℕ ↦ (t : ℝ) * u t) atTop (nhds 1) ∧
    Asymptotics.IsEquivalent atTop u (fun t : ℕ ↦ (t : ℝ)⁻¹) ∧
    u =Θ[atTop] (fun t : ℕ ↦ (t : ℝ)⁻¹) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x / (1 + x)) (Set.Ioi 0) :=
    continuousOn_id.div (continuousOn_const.add continuousOn_id) fun x (hx : 0 < x) ↦ by linarith
  have hmap : ∀ x : ℝ, x > 0 → 0 < x / (1 + x) ∧ x / (1 + x) < x := fun x hx ↦
    ⟨div_pos hx (by linarith), div_lt_self hx (by linarith)⟩
  obtain ⟨hanti, hzero, hscale, hequiv, htheta⟩ :=
    asymptotics_of_continuousOn_lt_self_isLittleO_sub_rpow one_pos one_pos
      isLittleO_div_one_add_sub_sq hcont hmap hu0 hiter
  have hinv_eq : (fun t : ℕ ↦ ((1 : ℝ) * 1 * (t : ℝ)) ^ (-(1 : ℝ) / 1)) =
      fun t : ℕ ↦ (t : ℝ)⁻¹ := funext fun t ↦ by simp [Real.rpow_neg_one]
  exact ⟨hanti, hzero, by simpa using hscale, hinv_eq ▸ hequiv,
    by simpa [Real.rpow_neg_one] using htheta⟩

/-- Sharpness counterexample showing nonsummability of `α` is required for convergence to `0` in
Polyak's recurrence: for geometric stepsizes `α k = (1 / 2) ^ (k + 2)` (`∑' k, α k = 1 / 2`), the
quadratic descent sequence `u 0 = 1`, `u (k + 1) = u k - α k * (u k) ^ 2` satisfies all Polyak
hypotheses with `ζ = 1` yet stays bounded away from `0` (`∀ k, 1 / 2 ≤ u k`). -/
theorem exists_summable_polyak_quad_descent_lower_bound :
    ∃ u α : ℕ → ℝ,
      (∀ k, 0 < α k) ∧ Summable α ∧ (∑' k, α k = 1 / 2) ∧
      u 0 = 1 ∧ (∀ k, 0 ≤ u k) ∧
      (∀ k, u (k + 1) = u k - α k * (u k) ^ 2) ∧
      (∀ k, u (k + 1) ≤ u k - α k * (u k) ^ ((1 : ℝ) + 1)) ∧
      (∀ k, 1 / 2 ≤ u k) ∧ ¬ Tendsto u atTop (nhds 0) := by
  let α : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 2)
  let u : ℕ → ℝ := fun k ↦ Nat.rec 1 (fun j uj ↦ uj - α j * uj ^ 2) k
  have hα_pos : ∀ k, 0 < α k := fun k ↦ by positivity
  -- Step 1: evaluate partial sums and the total sum `∑' k, α k = 1 / 2`.
  have hpart : ∀ k : ℕ, ∑ j ∈ Finset.range k, α j = 1 / 2 - (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; dsimp [α]; ring
  have hhasSum : HasSum α (1 / 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ (hα_pos k).le]
    have hpow0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have hsub := tendsto_const_nhds (x := (1 / 2 : ℝ)).sub hpow0
    rw [sub_zero] at hsub; exact hsub.congr fun k ↦ (hpart k).symm
  -- Step 2: inductively maintain `1 - ∑_{j < k} α_j ≤ u k ≤ 1`, forcing `1 / 2 ≤ u k`.
  have hu_bounds : ∀ k : ℕ, 1 - ∑ j ∈ Finset.range k, α j ≤ u k ∧ u k ≤ 1 := fun k ↦ by
    induction k with
    | zero => simp [u]
    | succ k ih =>
      have hsum_le : ∑ j ∈ Finset.range k, α j ≤ 1 / 2 := by
        rw [hpart k]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) by positivity]
      have huk_nonneg : 0 ≤ u k := by linarith [ih.1]
      have hstep_le : α k * (u k) ^ 2 ≤ α k :=
        mul_le_of_le_one_right (hα_pos k).le (by nlinarith [ih.2, huk_nonneg])
      have hstep_nonneg : 0 ≤ α k * (u k) ^ 2 := by positivity
      change 1 - ∑ j ∈ Finset.range (k + 1), α j ≤ u k - α k * (u k) ^ 2 ∧
        u k - α k * (u k) ^ 2 ≤ 1
      rw [Finset.sum_range_succ]; exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
  have hu_half : ∀ k, 1 / 2 ≤ u k := fun k ↦ by
    have h := (hu_bounds k).1; rw [hpart k] at h
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) by positivity]
  have hnot_zero : ¬ Tendsto u atTop (nhds 0) := fun h0 ↦ by
    have hle := le_of_tendsto_of_tendsto tendsto_const_nhds h0 (Eventually.of_forall hu_half)
    norm_num at hle
  refine ⟨u, α, hα_pos, hhasSum.summable, hhasSum.tsum_eq, rfl,
    fun k ↦ by linarith [hu_half k], fun _ ↦ rfl, fun k ↦ ?_, hu_half, hnot_zero⟩
  have hpow : (u k) ^ ((1 : ℝ) + 1) = (u k) ^ 2 := by norm_num
  rw [hpow]

end PaperLib.Optimization

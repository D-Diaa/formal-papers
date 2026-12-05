/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.AcceleratedGradientFlow.SingularDampedFlow
public import PaperLib.Optimization.AcceleratedGradientFlow.GeneralizedProximalRate
public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.UniformSpace.Compact

/-!
# Accelerated Gradient Step-Size Scaling Limits, Momentum Asymptotics, and Euler Stability
Discrete accelerated gradient schemes and singular damped flow `X'' + (r / t) X' + g(X) = 0`:
* `Optimization.nesterovTheta`, `Optimization.nesterovThetaMomentum`, logarithmic drift,
  `O(log k / k^2)` remainder, summability, and `Optimization.not_bigO_inv_sq_nesterovThetaMomentum`.
* `Optimization.dampedNesterovIter`, `Optimization.thetaNesterovIter`, and
  `Optimization.smoothedEulerPos`: velocity bounds, `O(δ^2) + o_s(1)` error, and scaling limits.
* `Optimization.eulerCharPoly`, Schur–Jury criteria, and `2 / L < 2 / √L` step-size separation.

## Main declarations

- `Optimization.nesterovTheta`, `Optimization.nesterovThetaMomentum`,
  `Optimization.exists_abs_nesterovThetaMomentum_sub_le_log_div_sq`,
  `Optimization.summable_abs_nesterovThetaMomentum_sub`,
  `Optimization.not_bigO_inv_sq_nesterovThetaMomentum`.
- `Optimization.dampedNesterovIter`, `Optimization.thetaNesterovIter`,
  `Optimization.smoothedEulerPos`, `Optimization.smoothedEulerVel`.
- `Optimization.tendsto_max_norm_dampedNesterovIter_sub_singularDampedFlow`,
  `Optimization.tendsto_max_norm_thetaNesterovIter_sub_singularDampedFlow`,
  `Optimization.eulerCharPoly`, `Optimization.gradEulerMultiplier`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace Optimization

/-! ### 1. Classical `θ_k` Momentum Sequence and Logarithmic Second-Order Drift -/

section ThetaMomentum

/-- Classical Nesterov inverse weight parameter `θ_k = (TauCeti.nesterovWeight k)⁻¹`. -/
def nesterovTheta (k : ℕ) : ℝ := (TauCeti.nesterovWeight k)⁻¹

/-- Defining formula for `Optimization.nesterovTheta`. -/
theorem nesterovTheta_def (k : ℕ) : nesterovTheta k = (TauCeti.nesterovWeight k)⁻¹ := rfl

/-- Initial value `nesterovTheta 0 = 1`. -/
@[simp] theorem nesterovTheta_zero : nesterovTheta 0 = 1 := by
  rw [nesterovTheta_def, TauCeti.nesterovWeight_zero, inv_one]

/-- Strict positivity `0 < nesterovTheta k`. -/
theorem nesterovTheta_pos (k : ℕ) : 0 < nesterovTheta k := inv_pos.2 (TauCeti.nesterovWeight_pos k)

/-- Upper bound `nesterovTheta k ≤ 1`. -/
theorem nesterovTheta_le_one (k : ℕ) : nesterovTheta k ≤ 1 :=
  inv_le_one_of_one_le₀ (TauCeti.one_le_nesterovWeight k)

/-- Exact quartic algebraic recurrence for `Optimization.nesterovTheta`. -/
theorem nesterovTheta_succ_eq (k : ℕ) : nesterovTheta (k + 1) = (Real.sqrt (nesterovTheta k ^ 4 + 4
    * nesterovTheta k ^ 2) - nesterovTheta k ^ 2) / 2 := by
  rw [nesterovTheta_def, nesterovTheta_def, TauCeti.nesterovWeight_succ]
  set t := TauCeti.nesterovWeight k; have ht : 0 < t := TauCeti.nesterovWeight_pos k
  set s := Real.sqrt (1 + 4 * t ^ 2); have hs_pos : 0 < 1 + s := by positivity
  have hs_sq : s ^ 2 = 1 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
  have hsqrt : Real.sqrt ((t⁻¹) ^ 4 + 4 * (t⁻¹) ^ 2) = (t ^ 2)⁻¹ * s := by
    rw [show (t⁻¹) ^ 4 + 4 * (t⁻¹) ^ 2 = (t ^ 2)⁻¹ ^ 2 * (1 + 4 * t ^ 2) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsqrt]; field_simp [hs_pos.ne', ht.ne']; nlinarith [hs_sq]

/-- Classical `θ_k` momentum sequence (`0` at `0`, `θ_k * (θ_{k-1}⁻¹ - 1)` for `k ≥ 1`). -/
def nesterovThetaMomentum : ℕ → ℝ
  | 0 => 0
  | k + 1 => nesterovTheta (k + 1) * ((nesterovTheta k)⁻¹ - 1)

/-- Recursive characterization of `Optimization.nesterovThetaMomentum`. -/
theorem nesterovThetaMomentum_def (k : ℕ) : nesterovThetaMomentum k = Nat.casesOn k 0 fun m ↦
    nesterovTheta (m + 1) * ((nesterovTheta m)⁻¹ - 1) := by cases k <;> rfl

/-- Initial value `nesterovThetaMomentum 0 = 0`. -/
@[simp] theorem nesterovThetaMomentum_zero : nesterovThetaMomentum 0 = 0 := rfl

/-- Successor formula for `nesterovThetaMomentum (k + 1)`. -/
@[simp] theorem nesterovThetaMomentum_succ (k : ℕ) : nesterovThetaMomentum (k + 1) = nesterovTheta
    (k + 1) * ((nesterovTheta k)⁻¹ - 1) := rfl

/-- Shifted index formula for `nesterovThetaMomentum k` when `1 ≤ k`. -/
theorem nesterovThetaMomentum_of_pos {k : ℕ} (hk : 1 ≤ k) : nesterovThetaMomentum k = nesterovTheta
    k * ((nesterovTheta (k - 1))⁻¹ - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Weight-ratio representation `(nesterovWeight (k - 1) - 1) / nesterovWeight k` for `1 ≤ k`. -/
theorem nesterovThetaMomentum_eq_nesterovWeight_ratio {k : ℕ} (hk : 1 ≤ k) : nesterovThetaMomentum k
    = (TauCeti.nesterovWeight (k - 1) - 1) / TauCeti.nesterovWeight k := by
  rw [nesterovThetaMomentum_of_pos hk, nesterovTheta_def, nesterovTheta_def,
    inv_inv, inv_mul_eq_div]

/-- Every momentum coefficient `nesterovThetaMomentum k` lies in `[0, 1)`. -/
theorem nesterovThetaMomentum_mem_Ico (k : ℕ) : nesterovThetaMomentum k ∈ Ico (0 : ℝ) 1 := by
  cases k with | zero => simp | succ m =>
    rw [nesterovThetaMomentum_succ, nesterovTheta_def, nesterovTheta_def, inv_inv, inv_mul_eq_div]
    have hpos : 0 < TauCeti.nesterovWeight (m + 1) := TauCeti.nesterovWeight_pos (m + 1)
    exact ⟨div_nonneg (by linarith [TauCeti.one_le_nesterovWeight m]) hpos.le,
      (div_lt_one hpos).2 (by linarith [TauCeti.nesterovWeight_strictMono (Nat.lt_succ_self m)])⟩

/-- Exact one-step increment identity for `TauCeti.nesterovWeight`. -/
theorem nesterovWeight_succ_sub_eq (k : ℕ) : TauCeti.nesterovWeight (k + 1) - TauCeti.nesterovWeight
    k = 1 / 2 + 1 / (2 * (Real.sqrt (1 + 4 * TauCeti.nesterovWeight k ^ 2) + 2 *
    TauCeti.nesterovWeight k)) := by
  rw [TauCeti.nesterovWeight_succ]
  set t := TauCeti.nesterovWeight k; have ht : 0 < t := TauCeti.nesterovWeight_pos k
  set s := Real.sqrt (1 + 4 * t ^ 2); have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
  have hs2t : s + 2 * t ≠ 0 := (by positivity); field_simp [hs2t]; nlinarith [hs_sq]

private lemma nesterovWeight_le_add_one (k : ℕ) : TauCeti.nesterovWeight k ≤ (k : ℝ) + 1 := by
  induction k with | zero => simp | succ m ih =>
    rw [TauCeti.nesterovWeight_succ, Nat.cast_add, Nat.cast_one]
    have ht : 0 < TauCeti.nesterovWeight m := TauCeti.nesterovWeight_pos m
    have hsq : 1 + 4 * TauCeti.nesterovWeight m ^ 2 ≤ (1 + 2 * TauCeti.nesterovWeight m) ^ 2 := by
      nlinarith
    linarith [(Real.sqrt_le_left (by positivity)).2 hsq]

private lemma log_succ_sub_log_bounds (j : ℕ) : 1 / ((j : ℝ) + 2) ≤ Real.log ((j : ℝ) + 2) -
    Real.log ((j : ℝ) + 1) ∧ Real.log ((j : ℝ) + 2) - Real.log ((j : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
    by
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := (by positivity)
  have hj2 : (0 : ℝ) < (j : ℝ) + 2 := (by positivity); refine ⟨?_, ?_⟩
  · have hexp := Real.add_one_le_exp (-(1 / ((j : ℝ) + 2)))
    rw [show -(1 / ((j : ℝ) + 2)) + 1 = ((j : ℝ) + 1) / ((j : ℝ) + 2) by field_simp; ring] at hexp
    have hlog := Real.log_le_log (by positivity) hexp
    rw [Real.log_div hj1.ne' hj2.ne', Real.log_exp] at hlog; linarith
  · have hexp := Real.add_one_le_exp (1 / ((j : ℝ) + 1))
    rw [show 1 / ((j : ℝ) + 1) + 1 = ((j : ℝ) + 2) / ((j : ℝ) + 1) by field_simp; ring] at hexp
    have hlog := Real.log_le_log (by positivity) hexp
    rw [Real.log_div hj2.ne' hj1.ne', Real.log_exp] at hlog; linarith

private lemma nesterovWeight_step_excess_bounds (j : ℕ) : 1 / (10 * ((j : ℝ) + 1)) ≤
    TauCeti.nesterovWeight (j + 1) - TauCeti.nesterovWeight j - 1 / 2 ∧ TauCeti.nesterovWeight (j +
    1) - TauCeti.nesterovWeight j - 1 / 2 ≤ 1 / (4 * ((j : ℝ) + 2)) := by
  set t := TauCeti.nesterovWeight j; have ht : 0 < t := TauCeti.nesterovWeight_pos j
  have ht_lo : ((j : ℝ) + 2) / 2 ≤ t := TauCeti.half_add_two_le_nesterovWeight j
  have ht_hi : t ≤ (j : ℝ) + 1 := nesterovWeight_le_add_one j; set s := Real.sqrt (1 + 4 * t ^ 2)
  have hs_lo : 2 * t ≤ s := (Real.le_sqrt (by positivity) (by positivity)).2 (by linarith)
  have hs_hi : s ≤ 1 + 2 * t := (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  rw [show TauCeti.nesterovWeight (j + 1) - t - 1 / 2 = 1 / (2 * (s + 2 * t)) by
    linarith [nesterovWeight_succ_sub_eq j]]
  exact ⟨one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j]),
    one_div_le_one_div_of_le (by positivity) (by linarith)⟩

/-- Two-sided logarithmic second-order asymptotics of `TauCeti.nesterovWeight`. -/
theorem nesterovWeight_sub_half_add_two_bounds (k : ℕ) : 1 / 10 * Real.log ((k : ℝ) + 1) ≤
    TauCeti.nesterovWeight k - ((k : ℝ) + 2) / 2 ∧ TauCeti.nesterovWeight k - ((k : ℝ) + 2) / 2 ≤ 1
    / 4 * Real.log ((k : ℝ) + 1) := by
  induction k with | zero => simp | succ j ih =>
    have hlog := log_succ_sub_log_bounds j; have hex := nesterovWeight_step_excess_bounds j
    have hdiv1 : 1 / (10 * ((j : ℝ) + 1)) = 1 / 10 * (1 / ((j : ℝ) + 1)) := (by field_simp)
    have hdiv2 : 1 / (4 * ((j : ℝ) + 2)) = 1 / 4 * (1 / ((j : ℝ) + 2)) := (by field_simp)
    rw [Nat.cast_add, Nat.cast_one, show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring,
      show (j : ℝ) + 1 + 2 = (j : ℝ) + 3 by ring,
      show TauCeti.nesterovWeight (j + 1) - ((j : ℝ) + 3) / 2 =
        (TauCeti.nesterovWeight j - ((j : ℝ) + 2) / 2) +
          (TauCeti.nesterovWeight (j + 1) - TauCeti.nesterovWeight j - 1 / 2) by ring]
    exact ⟨by linarith [ih.1, hex.1, hlog.2, hdiv1], by linarith [ih.2, hex.2, hlog.1, hdiv2]⟩

private lemma nesterovThetaMomentum_sub_formula (m : ℕ) : nesterovThetaMomentum (m + 1) - (1 - 3 /
    ((m + 1 : ℕ) : ℝ)) = (3 + 3 * (TauCeti.nesterovWeight (m + 1) - (((m + 1 : ℕ) : ℝ) + 2) / 2) -
    ((m + 1 : ℕ) : ℝ) * (TauCeti.nesterovWeight (m + 1) - TauCeti.nesterovWeight m - 1 / 2)) / (((m
    + 1 : ℕ) : ℝ) * TauCeti.nesterovWeight (m + 1)) := by
  rw [nesterovThetaMomentum_succ, nesterovTheta_def, nesterovTheta_def, inv_inv, inv_mul_eq_div]
  have hkm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
  have htk : TauCeti.nesterovWeight (m + 1) ≠ 0 := (TauCeti.nesterovWeight_pos (m + 1)).ne'
  field_simp; ring

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hexp := Real.add_one_le_exp (Real.sqrt x - 1); rw [sub_add_cancel] at hexp
  have hlog := Real.log_le_log (Real.sqrt_pos.2 hx) hexp
  rw [Real.log_sqrt hx.le, Real.log_exp] at hlog; linarith

/-- Explicit logarithmic second-order bound (`|β_k - (1 - 3 / k)| ≤ 15 * log k / k^2`). -/
theorem abs_nesterovThetaMomentum_sub_le {k : ℕ} (hk : 2 ≤ k) : |nesterovThetaMomentum k - (1 - 3 /
    (k : ℝ))| ≤ 15 * Real.log (k : ℝ) / (k : ℝ) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  rw [nesterovThetaMomentum_sub_formula m]; set kr : ℝ := ((m + 1 : ℕ) : ℝ)
  have hkr_ge2 : (2 : ℝ) ≤ kr := (by dsimp [kr]; exact_mod_cast hk)
  have hkr_pos : 0 < kr := (by linarith); have hR := nesterovWeight_sub_half_add_two_bounds (m + 1)
  have hex := nesterovWeight_step_excess_bounds m
  have hex_mul : kr * (TauCeti.nesterovWeight (m + 1) - TauCeti.nesterovWeight m - 1 / 2) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hex.2 hkr_pos.le).trans
      (by dsimp [kr]; rw [Nat.cast_add, Nat.cast_one, mul_one_div,
        div_le_iff₀ (by positivity)]; linarith)
  have hR_nn : 0 ≤ TauCeti.nesterovWeight (m + 1) - (kr + 2) / 2 :=
    le_trans (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))) hR.1
  have hden_pos : 0 < kr * TauCeti.nesterovWeight (m + 1) :=
    mul_pos hkr_pos (TauCeti.nesterovWeight_pos (m + 1))
  rw [abs_of_nonneg (div_nonneg (by linarith) hden_pos.le)]
  have hexp1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
  rw [show -(1 / 2 : ℝ) + 1 = (2 : ℝ)⁻¹ by norm_num] at hexp1
  have hlog2 := Real.log_le_log (by positivity) hexp1; rw [Real.log_inv, Real.log_exp] at hlog2
  have hlog_kr : (1 / 2 : ℝ) ≤ Real.log kr :=
    (by linarith : (1 / 2 : ℝ) ≤ Real.log 2).trans (Real.log_le_log (by positivity) hkr_ge2)
  have hlog_k1 : Real.log (kr + 1) ≤ 2 * Real.log kr := (Real.log_le_log (by positivity)
    (by nlinarith : kr + 1 ≤ kr ^ 2)).trans_eq (by rw [Real.log_pow]; norm_num)
  have hex_nn : 0 ≤ kr * (TauCeti.nesterovWeight (m + 1) - TauCeti.nesterovWeight m - 1 / 2) :=
    mul_nonneg hkr_pos.le (le_trans (by positivity) hex.1)
  have hnum_le : 3 + 3 * (TauCeti.nesterovWeight (m + 1) - (kr + 2) / 2) -
      kr * (TauCeti.nesterovWeight (m + 1) - TauCeti.nesterovWeight m - 1 / 2) ≤
      15 / 2 * Real.log kr := by linarith [hR.2]
  have hden_lo : kr ^ 2 / 2 ≤ kr * TauCeti.nesterovWeight (m + 1) := by
    nlinarith [TauCeti.half_add_two_le_nesterovWeight (m + 1)]
  exact (div_le_div₀ (by positivity) hnum_le (by positivity) hden_lo).trans_eq (by ring)

/-- Logarithmic second-order momentum approximation (`O(log k / k^2)` remainder). -/
theorem exists_abs_nesterovThetaMomentum_sub_le_log_div_sq : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 2 ≤ k →
    |nesterovThetaMomentum k - (1 - 3 / (k : ℝ))| ≤ C * Real.log (k : ℝ) / (k : ℝ) ^ 2 :=
  ⟨15, by positivity, fun _ hk ↦ abs_nesterovThetaMomentum_sub_le hk⟩

/-- First-order friction limit `k * (1 - nesterovThetaMomentum k) → 3` as `k → ∞`. -/
theorem tendsto_mul_one_sub_nesterovThetaMomentum : Tendsto (fun k : ℕ ↦ (k : ℝ) * (1 -
    nesterovThetaMomentum k)) atTop (𝓝 3) := by
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt ((30 / ε) ^ 2 + 2)
  refine ⟨N, fun k hk ↦ ?_⟩
  have h2_lt_N : (2 : ℝ) < N := lt_of_le_of_lt (by linarith [sq_nonneg (30 / ε)]) hN
  have h2N : 2 < N := (by exact_mod_cast h2_lt_N); have hk2 : 2 ≤ k := (by omega)
  have hkr_pos : (0 : ℝ) < k := (by positivity)
  rw [Real.dist_eq, show (k : ℝ) * (1 - nesterovThetaMomentum k) - 3 =
    -((k : ℝ) * (nesterovThetaMomentum k - (1 - 3 / (k : ℝ)))) by field_simp; ring,
    abs_neg, abs_mul, abs_of_pos hkr_pos]
  have hlog : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := log_le_two_sqrt hkr_pos
  have hsqrt_gt : 30 / ε < Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 30 / ε)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Nat.cast_le (α := ℝ).2 hk])
  calc (k : ℝ) * |nesterovThetaMomentum k - (1 - 3 / (k : ℝ))|
      ≤ (k : ℝ) * (15 * (2 * Real.sqrt (k : ℝ)) / (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left
          ((abs_nesterovThetaMomentum_sub_le hk2).trans (by gcongr)) hkr_pos.le
    _ = 30 / Real.sqrt (k : ℝ) := by
        field_simp [hkr_pos.ne', (Real.sqrt_pos.2 hkr_pos).ne']
        nlinarith [Real.mul_self_sqrt hkr_pos.le]
    _ < ε := (div_lt_iff₀ (Real.sqrt_pos.2 hkr_pos)).2 (by linarith [(div_lt_iff₀ hε).1 hsqrt_gt])

/-- Summability of the second-order momentum remainder `|nesterovThetaMomentum k - (1 - 3 / k)|`. -/
theorem summable_abs_nesterovThetaMomentum_sub : Summable fun k : ℕ ↦ |nesterovThetaMomentum k - (1
    - 3 / (k : ℝ))| := by
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_one_div_nat_rpow.2 (by norm_num : 1 < (3 / 2 : ℝ))).mul_left 30) ?_
  rw [Filter.eventually_atTop]; refine ⟨2, fun k hk ↦ ?_⟩
  have hkr_pos : (0 : ℝ) < k := (by positivity)
  rw [Real.norm_of_nonneg (abs_nonneg _)]; have hlog := log_le_two_sqrt hkr_pos
  calc |nesterovThetaMomentum k - (1 - 3 / (k : ℝ))|
      ≤ 15 * (2 * Real.sqrt (k : ℝ)) / (k : ℝ) ^ 2 :=
        (abs_nesterovThetaMomentum_sub_le hk).trans (by gcongr)
    _ = 30 * (1 / (k : ℝ) ^ (3 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_natCast, Nat.cast_ofNat,
          ← Real.rpow_neg hkr_pos.le,
          show 15 * (2 * (k : ℝ) ^ (1 / 2 : ℝ)) * (k : ℝ) ^ (-(2 : ℝ)) =
            30 * ((k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-(2 : ℝ))) by ring,
          ← Real.rpow_add hkr_pos, show (1 / 2 : ℝ) + -2 = -(3 / 2 : ℝ) by norm_num,
          Real.rpow_neg hkr_pos.le, one_div]

/-- **Refutation of naive `O(1 / k^2)` decay for `nesterovThetaMomentum`.** -/
theorem not_bigO_inv_sq_nesterovThetaMomentum (C : ℝ) : ∃ k : ℕ, 1 ≤ k ∧ C / (k : ℝ) ^ 2 <
    |nesterovThetaMomentum k - (1 - 3 / (k : ℝ))| := by
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (Real.exp (20 * max C 0 / 3 + 1) + 1)
  have h1_lt_k : (1 : ℝ) < k :=
    lt_of_le_of_lt (by linarith [Real.exp_pos (20 * max C 0 / 3 + 1)]) hk_gt
  have h1k : 1 < k := (by exact_mod_cast h1_lt_k); have hk1 : 1 ≤ k := (by omega)
  refine ⟨k, hk1, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1; rw [nesterovThetaMomentum_sub_formula m]
  set kr : ℝ := ((m + 1 : ℕ) : ℝ); have hkr_pos : 0 < kr := by positivity
  have hex_mul : kr * (TauCeti.nesterovWeight (m + 1) - TauCeti.nesterovWeight m - 1 / 2) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (nesterovWeight_step_excess_bounds m).2 hkr_pos.le).trans
      (by dsimp [kr]; rw [Nat.cast_add, Nat.cast_one, mul_one_div,
        div_le_iff₀ (by positivity)]; linarith)
  have hexp_lt : Real.exp (20 * max C 0 / 3 + 1) < kr + 1 := (by linarith [hk_gt])
  have hlog_gt : 20 * max C 0 / 3 + 1 < Real.log (kr + 1) := by
    have h := Real.log_lt_log (Real.exp_pos _) hexp_lt; rwa [Real.log_exp] at h
  have hnum_gt : 2 * max C 0 + 2 < 3 + 3 * (TauCeti.nesterovWeight (m + 1) - (kr + 2) / 2) -
      kr * (TauCeti.nesterovWeight (m + 1) - TauCeti.nesterovWeight m - 1 / 2) := by
    linarith [(nesterovWeight_sub_half_add_two_bounds (m + 1)).1, hex_mul, hlog_gt]
  have hden_pos : 0 < kr * TauCeti.nesterovWeight (m + 1) :=
    mul_pos hkr_pos (TauCeti.nesterovWeight_pos (m + 1))
  have hden_le : kr * TauCeti.nesterovWeight (m + 1) ≤ 2 * kr ^ 2 := by
    have h1 : (1 : ℝ) ≤ kr := (by dsimp [kr]; exact_mod_cast hk1)
    nlinarith [nesterovWeight_le_add_one (m + 1)]
  rw [abs_of_nonneg (div_nonneg (by linarith [le_max_right C 0]) hden_pos.le)]
  calc C / kr ^ 2 ≤ max C 0 / kr ^ 2 := div_le_div_of_nonneg_right (le_max_left C 0) (by positivity)
    _ < (2 * max C 0 + 2) / (2 * kr ^ 2) := by
        rw [show (2 * max C 0 + 2) / (2 * kr ^ 2) = ((2 * max C 0 + 2) / 2) / kr ^ 2 by ring]
        exact div_lt_div_of_pos_right (by linarith) (by positivity)
    _ ≤ (2 * max C 0 + 2) / (kr * TauCeti.nesterovWeight (m + 1)) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    _ < _ := div_lt_div_of_pos_right hnum_gt hden_pos

end ThetaMomentum

/-! ### 2. Discrete Accelerated Gradient and Smoothed Forward-Euler Schemes -/

section DiscreteSchemes

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
/-- Coupled state recursion `(x_k, y_k)` for the smooth generalized Nesterov scheme. -/
def dampedNesterovState (r s : ℝ) (g : H → H) (x₀ : H) : ℕ → H × H
  | 0 => (x₀, x₀)
  | k + 1 =>
    let p := dampedNesterovState r s g x₀ k; let xNext := p.2 - s • g p.2
    (xNext, xNext + ((k : ℝ) / ((k : ℝ) + r)) • (xNext - p.1))

/-- Recursive characterization of `Optimization.dampedNesterovState`. -/
theorem dampedNesterovState_def (r s : ℝ) (g : H → H) (x₀ : H) (k : ℕ) :
    dampedNesterovState r s g x₀ k = Nat.casesOn k (x₀, x₀) fun m ↦
      let p := dampedNesterovState r s g x₀ m; let xNext := p.2 - s • g p.2
      (xNext, xNext + ((m : ℝ) / ((m : ℝ) + r)) • (xNext - p.1)) := by cases k <;> rfl

/-- Initial state `dampedNesterovState r s g x₀ 0 = (x₀, x₀)`. -/
@[simp] theorem dampedNesterovState_zero (r s : ℝ) (g : H → H) (x₀ : H) : dampedNesterovState r s g
    x₀ 0 = (x₀, x₀) := rfl

/-- Successor formula for `dampedNesterovState r s g x₀ (k + 1)`. -/
@[simp] theorem dampedNesterovState_succ (r s : ℝ) (g : H → H) (x₀ : H) (k : ℕ) :
    dampedNesterovState r s g x₀ (k + 1) =
      let p := dampedNesterovState r s g x₀ k; let xNext := p.2 - s • g p.2
      (xNext, xNext + ((k : ℝ) / ((k : ℝ) + r)) • (xNext - p.1)) := rfl

/-- Primal iterate sequence `x_k` of the smooth generalized Nesterov scheme. -/
def dampedNesterovIter (r s : ℝ) (g : H → H) (x₀ : H) (k : ℕ) : H :=
  (dampedNesterovState r s g x₀ k).1

/-- Defining formula for `Optimization.dampedNesterovIter`. -/
theorem dampedNesterovIter_def (r s : ℝ) (g : H → H) (x₀ : H) (k : ℕ) : dampedNesterovIter r s g x₀
    k = (dampedNesterovState r s g x₀ k).1 := rfl

/-- Initial primal iterate `dampedNesterovIter r s g x₀ 0 = x₀`. -/
@[simp] theorem dampedNesterovIter_zero (r s : ℝ) (g : H → H) (x₀ : H) : dampedNesterovIter r s g x₀
    0 = x₀ := rfl

/-- Shifted extrapolation formula for `(dampedNesterovState r s g x₀ k).2` (`1 ≤ k`). -/
theorem dampedNesterovState_snd_of_pos (r s : ℝ) (g : H → H) (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    (dampedNesterovState r s g x₀ k).2 = dampedNesterovIter r s g x₀ k + (((k : ℝ) - 1) / ((k : ℝ) +
    r - 1)) • (dampedNesterovIter r s g x₀ k - dampedNesterovIter r s g x₀ (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [dampedNesterovState_succ, dampedNesterovIter_def, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; congr 2; ring

/-- Coupled state recursion `(x_k, y_k)` for the classical `θ_k`-momentum Nesterov scheme. -/
def thetaNesterovState (s : ℝ) (g : H → H) (x₀ : H) : ℕ → H × H
  | 0 => (x₀, x₀)
  | k + 1 =>
    let p := thetaNesterovState s g x₀ k; let xNext := p.2 - s • g p.2
    (xNext, xNext + nesterovThetaMomentum (k + 1) • (xNext - p.1))

/-- Recursive characterization of `Optimization.thetaNesterovState`. -/
theorem thetaNesterovState_def (s : ℝ) (g : H → H) (x₀ : H) (k : ℕ) :
    thetaNesterovState s g x₀ k = Nat.casesOn k (x₀, x₀) fun m ↦
      let p := thetaNesterovState s g x₀ m; let xNext := p.2 - s • g p.2
      (xNext, xNext + nesterovThetaMomentum (m + 1) • (xNext - p.1)) := by cases k <;> rfl

/-- Initial state `thetaNesterovState s g x₀ 0 = (x₀, x₀)`. -/
@[simp] theorem thetaNesterovState_zero (s : ℝ) (g : H → H) (x₀ : H) : thetaNesterovState s g x₀ 0 =
    (x₀, x₀) := rfl

/-- Successor formula for `thetaNesterovState s g x₀ (k + 1)`. -/
@[simp] theorem thetaNesterovState_succ (s : ℝ) (g : H → H) (x₀ : H) (k : ℕ) :
    thetaNesterovState s g x₀ (k + 1) =
      let p := thetaNesterovState s g x₀ k; let xNext := p.2 - s • g p.2
      (xNext, xNext + nesterovThetaMomentum (k + 1) • (xNext - p.1)) := rfl

/-- Primal iterate sequence `x_k` of the classical `θ_k`-momentum Nesterov scheme. -/
def thetaNesterovIter (s : ℝ) (g : H → H) (x₀ : H) (k : ℕ) : H := (thetaNesterovState s g x₀ k).1

/-- Defining formula for `Optimization.thetaNesterovIter`. -/
theorem thetaNesterovIter_def (s : ℝ) (g : H → H) (x₀ : H) (k : ℕ) : thetaNesterovIter s g x₀ k =
    (thetaNesterovState s g x₀ k).1 := rfl

/-- Initial primal iterate `thetaNesterovIter s g x₀ 0 = x₀`. -/
@[simp] theorem thetaNesterovIter_zero (s : ℝ) (g : H → H) (x₀ : H) : thetaNesterovIter s g x₀ 0 =
    x₀ := rfl

/-- Compatibility of `dampedNesterovIter` with `TauCeti.fistaX` at zero composite regularizer. -/
theorem dampedNesterovIter_eq_fistaX {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 1 < r) {s : ℝ≥0} (hs : 0 < s) (g : E → E) (x₀ : E) (k : ℕ) :
    dampedNesterovIter r (s : ℝ) g x₀ k = TauCeti.fistaX g 0 s (TauCeti.chambolleDossalWeight (r -
    1)) x₀ k := by
  suffices hst : ∀ n : ℕ, dampedNesterovState r (s : ℝ) g x₀ n =
      TauCeti.fistaState g 0 s (TauCeti.chambolleDossalWeight (r - 1)) x₀ n by
    rw [dampedNesterovIter_def, TauCeti.fistaX_def, hst k]
  intro n; induction n with | zero => simp | succ m ih =>
    rw [dampedNesterovState_succ, TauCeti.fistaState_succ, ih,
      TauCeti.proxGradStep_eq_sub_smul_gradMapping g 0 hs,
      TauCeti.gradMapping_zero_regularizer g hs, genNesterovWeight_momentum_ratio hr m]

/-- Compatibility of `thetaNesterovIter` with `TauCeti.fistaX` at zero composite regularizer. -/
theorem thetaNesterovIter_eq_fistaX {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : ℝ≥0} (hs : 0 < s) (g : E → E) (x₀ : E) (k : ℕ) : thetaNesterovIter (s :
    ℝ) g x₀ k = TauCeti.fistaX g 0 s TauCeti.nesterovWeight x₀ k := by
  suffices hst : ∀ n : ℕ, thetaNesterovState (s : ℝ) g x₀ n =
      TauCeti.fistaState g 0 s TauCeti.nesterovWeight x₀ n by
    rw [thetaNesterovIter_def, TauCeti.fistaX_def, hst k]
  intro n; induction n with | zero => simp | succ m ih =>
    rw [thetaNesterovState_succ, TauCeti.fistaState_succ, ih,
      TauCeti.proxGradStep_eq_sub_smul_gradMapping g 0 hs, TauCeti.gradMapping_zero_regularizer g
      hs, nesterovThetaMomentum_succ, nesterovTheta_def, nesterovTheta_def, inv_inv, inv_mul_eq_div]

/-- Coupled state recursion `(X_k^δ, Z_k^δ)` for the smoothed forward-Euler scheme. -/
def smoothedEulerState (r δ Δt : ℝ) (g : H → H) (x₀ : H) : ℕ → H × H
  | 0 => (x₀, 0)
  | k + 1 =>
    let p := smoothedEulerState r δ Δt g x₀ k
    (p.1 + Δt • p.2, (1 - r * Δt / max δ ((k : ℝ) * Δt)) • p.2 - Δt • g p.1)

/-- Recursive characterization of `Optimization.smoothedEulerState`. -/
theorem smoothedEulerState_def (r δ Δt : ℝ) (g : H → H) (x₀ : H) (k : ℕ) :
    smoothedEulerState r δ Δt g x₀ k = Nat.casesOn k (x₀, 0) fun m ↦
      let p := smoothedEulerState r δ Δt g x₀ m
      (p.1 + Δt • p.2, (1 - r * Δt / max δ ((m : ℝ) * Δt)) • p.2 - Δt • g p.1) := by cases k <;> rfl

/-- Initial state `smoothedEulerState r δ Δt g x₀ 0 = (x₀, 0)`. -/
@[simp] theorem smoothedEulerState_zero (r δ Δt : ℝ) (g : H → H) (x₀ : H) : smoothedEulerState r δ
    Δt g x₀ 0 = (x₀, 0) := rfl

/-- Successor formula for `smoothedEulerState r δ Δt g x₀ (k + 1)`. -/
@[simp] theorem smoothedEulerState_succ (r δ Δt : ℝ) (g : H → H) (x₀ : H) (k : ℕ) :
    smoothedEulerState r δ Δt g x₀ (k + 1) =
      let p := smoothedEulerState r δ Δt g x₀ k
      (p.1 + Δt • p.2, (1 - r * Δt / max δ ((k : ℝ) * Δt)) • p.2 - Δt • g p.1) := rfl

/-- Position iterate `X_k^δ` of the smoothed forward-Euler scheme. -/
def smoothedEulerPos (r δ Δt : ℝ) (g : H → H) (x₀ : H) (k : ℕ) : H :=
  (smoothedEulerState r δ Δt g x₀ k).1

/-- Defining formula for `Optimization.smoothedEulerPos`. -/
theorem smoothedEulerPos_def (r δ Δt : ℝ) (g : H → H) (x₀ : H) (k : ℕ) : smoothedEulerPos r δ Δt g
    x₀ k = (smoothedEulerState r δ Δt g x₀ k).1 := rfl

/-- Velocity iterate `Z_k^δ` of the smoothed forward-Euler scheme. -/
def smoothedEulerVel (r δ Δt : ℝ) (g : H → H) (x₀ : H) (k : ℕ) : H :=
  (smoothedEulerState r δ Δt g x₀ k).2

/-- Defining formula for `Optimization.smoothedEulerVel`. -/
theorem smoothedEulerVel_def (r δ Δt : ℝ) (g : H → H) (x₀ : H) (k : ℕ) : smoothedEulerVel r δ Δt g
    x₀ k = (smoothedEulerState r δ Δt g x₀ k).2 := rfl

/-- Initial position `smoothedEulerPos r δ Δt g x₀ 0 = x₀`. -/
@[simp] theorem smoothedEulerPos_zero (r δ Δt : ℝ) (g : H → H) (x₀ : H) : smoothedEulerPos r δ Δt g
    x₀ 0 = x₀ := rfl

/-- Initial velocity `smoothedEulerVel r δ Δt g x₀ 0 = 0`. -/
@[simp] theorem smoothedEulerVel_zero (r δ Δt : ℝ) (g : H → H) (x₀ : H) : smoothedEulerVel r δ Δt g
    x₀ 0 = 0 := rfl

/-- Position step `X_{k + 1}^δ = X_k^δ + Δt • Z_k^δ`. -/
@[simp] theorem smoothedEulerPos_succ (r δ Δt : ℝ) (g : H → H) (x₀ : H) (k : ℕ) : smoothedEulerPos r
    δ Δt g x₀ (k + 1) = smoothedEulerPos r δ Δt g x₀ k + Δt • smoothedEulerVel r δ Δt g x₀ k := rfl

/-- Velocity step `Z_{k + 1}^δ = (1 - r * Δt / max δ (k * Δt)) • Z_k^δ - Δt • g(X_k^δ)`. -/
@[simp] theorem smoothedEulerVel_succ (r δ Δt : ℝ) (g : H → H) (x₀ : H) (k : ℕ) : smoothedEulerVel r
    δ Δt g x₀ (k + 1) = (1 - r * Δt / max δ ((k : ℝ) * Δt)) • smoothedEulerVel r δ Δt g x₀ k - Δt •
    g (smoothedEulerPos r δ Δt g x₀ k) := rfl

end DiscreteSchemes

/-! ### 3. Velocity Slope Bounds, Smoothed-Euler Error, and Step-Size Scaling Limit -/

section ScalingLimit

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
private def momGradState (β : ℕ → ℝ) (s : ℝ) (g : H → H) (x₀ : H) : ℕ → H × H
  | 0 => (x₀, x₀)
  | k + 1 =>
    let p := momGradState β s g x₀ k; let xNext := p.2 - s • g p.2
    (xNext, xNext + β k • (xNext - p.1))

private def momGradVel (β : ℕ → ℝ) (h : ℝ) (g : H → H) (x₀ : H) (k : ℕ) : H :=
  h⁻¹ • ((momGradState β (h ^ 2) g x₀ (k + 1)).1 - (momGradState β (h ^ 2) g x₀ k).1)

private lemma dampedNesterovState_eq_momGradState (r s : ℝ) (g : H → H) (x₀ : H) (k : ℕ) :
    dampedNesterovState r s g x₀ k = momGradState (fun m ↦ (m : ℝ) / ((m : ℝ) + r)) s g x₀ k := by
  induction k with | zero => rfl | succ m ih => simp [momGradState, ih]

private lemma thetaNesterovState_eq_momGradState (s : ℝ) (g : H → H) (x₀ : H) (k : ℕ) :
    thetaNesterovState s g x₀ k = momGradState (fun m ↦ nesterovThetaMomentum (m + 1)) s g x₀ k :=
    by
  induction k with | zero => rfl | succ m ih => simp [momGradState, ih]

private def discVelConst (L T g0 : ℝ) : ℝ := g0 * Real.exp (L * (T + 2) * T)

omit [NormedSpace ℝ H] in
private lemma vec_vel_envelope_le {L T h : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hh0 : 0 < h) (hh1 : h ≤ 1)
    {g : H → H} (hg_lip : ∀ u w : H, ‖g u - g w‖ ≤ L * ‖u - w‖) (x₀ : H) {x y z : ℕ → H} (hx0 : x 0
    = x₀) (hz0 : ‖z 0‖ ≤ ‖g x₀‖ * h) (hx_step : ∀ j : ℕ, ‖x (j + 1) - x j‖ ≤ h * ‖z j‖) (hy_dist : ∀
    j : ℕ, ‖y j - x j‖ ≤ 2 * h * ‖z j‖) (hz_step : ∀ j : ℕ, ‖z (j + 1)‖ ≤ ‖z j‖ + h * ‖g (y j)‖) : ∀
    k : ℕ, (k : ℝ) * h ≤ T → ‖z k‖ ≤ discVelConst L T ‖g x₀‖ * ((k : ℝ) + 1) * h := by
  have hx_le : ∀ n : ℕ, ‖x n - x₀‖ ≤ ∑ m ∈ Finset.range n, h * ‖z m‖ := fun n ↦ by
    induction n with | zero => simp [hx0] | succ j ih =>
      have htri : ‖x (j + 1) - x₀‖ ≤ ‖x j - x₀‖ + ‖x (j + 1) - x j‖ := by
        simpa [sub_add_sub_cancel'] using norm_add_le (x j - x₀) (x (j + 1) - x j)
      rw [Finset.sum_range_succ]; linarith [hx_step j]
  set g0 : ℝ := ‖g x₀‖; have hg0 : 0 ≤ g0 := norm_nonneg _
  have hv_step : ∀ j : ℕ, ‖z (j + 1)‖ ≤
      ‖z j‖ + h * g0 + L * h * ((∑ m ∈ Finset.range j, h * ‖z m‖) + 2 * h * ‖z j‖) := fun j ↦ by
    have htri : ‖y j - x₀‖ ≤ ‖x j - x₀‖ + ‖y j - x j‖ := by
      simpa [sub_add_sub_cancel'] using norm_add_le (x j - x₀) (y j - x j)
    have ht := norm_add_le (g x₀) (g (y j) - g x₀); rw [add_sub_cancel] at ht
    have hL1 := mul_le_mul_of_nonneg_left (htri.trans (add_le_add (hx_le j) (hy_dist j))) hL
    have hgy : ‖g (y j)‖ ≤ g0 + L * ((∑ m ∈ Finset.range j, h * ‖z m‖) + 2 * h * ‖z j‖) := by
      linarith [hg_lip (y j) x₀]
    linarith [hz_step j, mul_le_mul_of_nonneg_left hgy hh0.le]
  let W : ℕ → ℝ := fun j ↦ g0 * ((j : ℝ) + 1) * h * Real.exp (L * (T + 2) * ((j : ℝ) * h))
  have hW_nn : ∀ j : ℕ, 0 ≤ W j := fun j ↦ by dsimp only [W]; positivity
  have hW_mono : ∀ m j : ℕ, m ≤ j → W m ≤ W j := fun m j hmj ↦ by
    have hm_le : (m : ℝ) ≤ j := (by exact_mod_cast hmj); dsimp only [W]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hg0)
      hh0.le) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hm_le hh0.le) (by positivity))) (by positivity) (by positivity)
  have hind : ∀ k : ℕ, (k : ℝ) * h ≤ T → ∀ m : ℕ, m ≤ k → ‖z m‖ ≤ W m := by
    intro k; induction k with
    | zero => intro _ m hm; obtain rfl := Nat.le_zero.1 hm; simpa [W] using hz0
    | succ j ih =>
      intro hk m hm
      have hj : (j : ℝ) * h ≤ T :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hh0.le) hk
      rcases Nat.of_le_succ hm with hmj | rfl
      · exact ih hj m hmj
      · have hzj : ‖z j‖ ≤ W j := ih hj j le_rfl
        have hsum_le : ∑ idx ∈ Finset.range j, h * ‖z idx‖ ≤ T * W j := ((Finset.sum_le_sum fun idx
          hidx ↦ mul_le_mul_of_nonneg_left ((ih hj idx (Nat.le_of_lt (Finset.mem_range.1
          hidx))).trans (hW_mono idx j (Nat.le_of_lt (Finset.mem_range.1 hidx)))) hh0.le).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])).trans ((by ring : (j : ℝ) *
          (h * W j) = ((j : ℝ) * h) * W j).trans_le (mul_le_mul_of_nonneg_right hj (hW_nn j)))
        have h2_le : 2 * h * ‖z j‖ ≤ 2 * W j := by
          nlinarith [mul_le_mul hh1 hzj (norm_nonneg _) zero_le_one]
        have hs : (∑ idx ∈ Finset.range j, h * ‖z idx‖) + 2 * h * ‖z j‖ ≤ (T + 2) * W j := by
          linarith
        have hL_le : L * h * ((∑ idx ∈ Finset.range j, h * ‖z idx‖) + 2 * h * ‖z j‖) ≤ (L * (T + 2)
          * h) * W j := (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)
        have hg_exp : h * g0 ≤ g0 * h * Real.exp (L * (T + 2) * ((j : ℝ) * h)) := by
          rw [mul_comm h g0]
          exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
        have hnn : 0 ≤ (L * (T + 2) * h) * (g0 * h * Real.exp (L * (T + 2) * ((j : ℝ) * h))) := by
          positivity
        have hstep1 : ‖z (j + 1)‖ ≤
            (1 + L * (T + 2) * h) * (W j + g0 * h * Real.exp (L * (T + 2) * ((j : ℝ) * h))) := by
          linarith [hv_step j]
        have hexp : 1 + L * (T + 2) * h ≤ Real.exp (L * (T + 2) * h) := by
          linarith [Real.add_one_le_exp (L * (T + 2) * h)]
        refine (hstep1.trans (mul_le_mul_of_nonneg_right hexp (by positivity))).trans_eq ?_
        dsimp only [W]
        rw [show g0 * ((j : ℝ) + 1) * h * Real.exp (L * (T + 2) * ((j : ℝ) * h)) +
          g0 * h * Real.exp (L * (T + 2) * ((j : ℝ) * h)) =
          g0 * (((j + 1 : ℕ) : ℝ) + 1) * h * Real.exp (L * (T + 2) * ((j : ℝ) * h)) by
          push_cast; ring, mul_left_comm, ← Real.exp_add]; congr 2; push_cast; ring
  intro k hk
  exact (hind k hk k le_rfl).trans ((by dsimp only [W, discVelConst]; ring : W k = g0 * Real.exp (L
    * (T + 2) * ((k : ℝ) * h)) * ((k : ℝ) + 1) * h).trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left hk (by positivity))) hg0) (by positivity)) hh0.le))

private lemma momGrad_vel_recurrence {β : ℕ → ℝ} (hβ : ∀ k : ℕ, |β k| ≤ 1) {h : ℝ} (hh : 0 < h) (g :
    H → H) (x₀ : H) : momGradVel β h g x₀ 0 = -(h • g x₀) ∧ (∀ k : ℕ, (momGradState β (h ^ 2) g x₀
    (k + 1)).1 - (momGradState β (h ^ 2) g x₀ k).1 = h • momGradVel β h g x₀ k) ∧ (∀ k : ℕ,
    ‖(momGradState β (h ^ 2) g x₀ (k + 1)).2 - (momGradState β (h ^ 2) g x₀ k).1‖ ≤ 2 * h *
    ‖momGradVel β h g x₀ k‖) ∧ ∀ k : ℕ, momGradVel β h g x₀ (k + 1) = β k • momGradVel β h g x₀ k -
    h • g (momGradState β (h ^ 2) g x₀ (k + 1)).2 := by
  have hh_ne : h ≠ 0 := hh.ne'
  refine ⟨by simp [momGradVel, momGradState, sq, mul_smul, inv_smul_smul₀ hh_ne],
    fun k ↦ (smul_inv_smul₀ hh_ne _).symm, fun k ↦ ?_, fun k ↦ ?_⟩
  · have heq : (momGradState β (h ^ 2) g x₀ (k + 1)).2 - (momGradState β (h ^ 2) g x₀ k).1 =
        ((1 + β k) * h) • momGradVel β h g x₀ k := by
      symm; rw [momGradVel, add_mul, one_mul, add_smul, smul_inv_smul₀ hh_ne, mul_smul,
        smul_inv_smul₀ hh_ne]; simp [momGradState, add_sub_right_comm]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hh.le]; have hb := abs_le.1 (hβ k)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hh.le) (norm_nonneg _)
  · rw [momGradVel, momGradVel,
      show (momGradState β (h ^ 2) g x₀ (k + 2)).1 - (momGradState β (h ^ 2) g x₀ (k + 1)).1 =
        β k • ((momGradState β (h ^ 2) g x₀ (k + 1)).1 - (momGradState β (h ^ 2) g x₀ k).1) -
          (h ^ 2) • g (momGradState β (h ^ 2) g x₀ (k + 1)).2 by simp only [momGradState]; abel,
      smul_sub, smul_comm h⁻¹ (β k), sq, mul_smul, inv_smul_smul₀ hh_ne]

private lemma momGrad_vel_slope_le {β : ℕ → ℝ} (hβ : ∀ k : ℕ, |β k| ≤ 1) {L T h : ℝ} (hL : 0 ≤ L)
    (hT : 0 ≤ T) (hh0 : 0 < h) (hh1 : h ≤ 1) {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x -
    y‖) (x₀ : H) : ∀ k : ℕ, (k : ℝ) * h ≤ T → ‖momGradVel β h g x₀ k‖ ≤ discVelConst L T ‖g x₀‖ *
    ((k : ℝ) + 1) * h := by
  obtain ⟨hz0, hstep, hy_bd, hz_succ⟩ := momGrad_vel_recurrence hβ hh0 g x₀
  refine vec_vel_envelope_le hL hT hh0 hh1 hg_lip x₀
    (x := fun j ↦ (momGradState β (h ^ 2) g x₀ j).1)
    (y := fun j ↦ (momGradState β (h ^ 2) g x₀ (j + 1)).2) (z := momGradVel β h g x₀) rfl
    (by rw [hz0, norm_neg, norm_smul, Real.norm_of_nonneg hh0.le, mul_comm])
    (fun j ↦ by rw [hstep j, norm_smul, Real.norm_of_nonneg hh0.le]) hy_bd fun j ↦ ?_
  rw [hz_succ j]
  have h1 := norm_sub_le (β j • momGradVel β h g x₀ j)
    (h • g (momGradState β (h ^ 2) g x₀ (j + 1)).2)
  rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hh0.le] at h1
  linarith [mul_le_of_le_one_left (norm_nonneg (momGradVel β h g x₀ j)) (hβ j)]

/-- **Convexity-free discrete velocity slope bound.** -/
theorem exists_norm_dampedNesterovIter_sub_le {r L T : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) (hT : 0 ≤ T) {g
    : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ ⦃s :
    ℝ⦄, 0 < s → s ≤ 1 → ∀ k : ℕ, (k : ℝ) * Real.sqrt s ≤ T → ‖(Real.sqrt s)⁻¹ • (dampedNesterovIter
    r s g x₀ (k + 1) - dampedNesterovIter r s g x₀ k)‖ ≤ C₁ * ((k : ℝ) + 1) * Real.sqrt s := by
  refine ⟨discVelConst L T ‖g x₀‖, by unfold discVelConst; positivity, fun s hs0 hs1 k hk ↦ ?_⟩
  set h := Real.sqrt s; have hh0 : 0 < h := Real.sqrt_pos.2 hs0
  have hh1 : h ≤ 1 := (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs1)
  have hs_sq : s = h ^ 2 := (Real.sq_sqrt hs0.le).symm
  have hβ : ∀ m : ℕ, |(m : ℝ) / ((m : ℝ) + r)| ≤ 1 := fun m ↦ by
    rw [abs_of_nonneg (by positivity)]
    rcases eq_or_lt_of_le (add_nonneg (Nat.cast_nonneg m) hr) with h0 | hpos
    · simp [show (m : ℝ) = 0 by linarith [Nat.cast_nonneg (α := ℝ) m]]
    · rw [div_le_one hpos]; linarith
  rw [dampedNesterovIter_def, dampedNesterovIter_def, dampedNesterovState_eq_momGradState,
    dampedNesterovState_eq_momGradState, hs_sq]
  exact momGrad_vel_slope_le hβ hL hT hh0 hh1 hg_lip x₀ k hk

private lemma smoothedEulerVel_slope_le {r δ L T h : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (hL : 0 ≤ L) (hT :
    0 ≤ T) (hh0 : 0 < h) (hh1 : h ≤ 1) (hrh : r * h ≤ δ) {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g
    y‖ ≤ L * ‖x - y‖) (x₀ : H) : ∀ k : ℕ, (k : ℝ) * h ≤ T → ‖smoothedEulerVel r δ h g x₀ k‖ ≤
    discVelConst L T ‖g x₀‖ * ((k : ℝ) + 1) * h := by
  refine vec_vel_envelope_le hL hT hh0 hh1 hg_lip x₀ (x := smoothedEulerPos r δ h g x₀)
    (y := smoothedEulerPos r δ h g x₀) (z := smoothedEulerVel r δ h g x₀) rfl
      (by simp only [smoothedEulerVel_zero, norm_zero]; positivity)
    (fun j ↦ by
      rw [smoothedEulerPos_succ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh0.le])
    (fun j ↦ by simp only [sub_self, norm_zero]; positivity) fun j ↦ ?_
  have hmax_pos : 0 < max δ ((j : ℝ) * h) := lt_of_lt_of_le hδ (le_max_left _ _)
  have hα_abs : |1 - r * h / max δ ((j : ℝ) * h)| ≤ 1 :=
    abs_le.2 ⟨by linarith [(div_le_one hmax_pos).2 (hrh.trans (le_max_left _ _))],
      by linarith [show 0 ≤ r * h / max δ ((j : ℝ) * h) by positivity]⟩
  rw [smoothedEulerVel_succ]
  have h1 := norm_sub_le ((1 - r * h / max δ ((j : ℝ) * h)) • smoothedEulerVel r δ h g x₀ j)
    (h • g (smoothedEulerPos r δ h g x₀ j))
  rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hh0.le] at h1
  linarith [mul_le_of_le_one_left (norm_nonneg (smoothedEulerVel r δ h g x₀ j)) hα_abs]

private lemma smoothedEulerState_succ_eq_field (r δ Δt : ℝ) (g : H → H) (x₀ : H) (j : ℕ) :
    smoothedEulerState r δ Δt g x₀ (j + 1) = smoothedEulerState r δ Δt g x₀ j + Δt •
    smoothedDampedField r δ g ((j : ℝ) * Δt) (smoothedEulerState r δ Δt g x₀ j) := by
  ext
  · simp [smoothedEulerState_succ, smoothedDampedField_fst]
  · simp only [smoothedEulerState_succ, Prod.snd_add, Prod.smul_snd, smoothedDampedField_snd,
      max_comm ((j : ℝ) * Δt) δ]
    rw [sub_smul, one_smul, smul_sub, neg_smul, smul_neg, smul_smul,
      show Δt * (r / max δ ((j : ℝ) * Δt)) = r * Δt / max δ ((j : ℝ) * Δt) by ring]; abel

/-- Uniform finite-horizon convergence of `smoothedEulerState` to `smoothedDampedState`. -/
theorem eventually_norm_smoothedEulerState_sub_smoothedDampedState_lt [CompleteSpace H] {r δ L T :
    ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ :
    H) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ Δt in 𝓝[>] (0 : ℝ), ∀ k : ℕ, (k : ℝ) * Δt ≤ T → ‖smoothedEulerState
    r δ Δt g x₀ k - smoothedDampedState r δ g x₀ ((k : ℝ) * Δt)‖ < ε := by
  have hinit0 : smoothedDampedState r δ g x₀ 0 = (x₀, 0) :=
    Prod.ext ((smoothedDampedFlow_def r δ g x₀ 0).symm.trans (smoothedDampedFlow_zero r δ g x₀))
      ((smoothedDampedVel_def r δ g x₀ 0).symm.trans (smoothedDampedVel_zero r δ g x₀))
  set F := smoothedDampedField r δ g; set γ := smoothedDampedState r δ g x₀
  set K : ℝ := max 1 (|r| / δ + L)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hγ_cont : Continuous γ := by
    rw [show γ = fun t ↦ (smoothedDampedFlow r δ g x₀ t, smoothedDampedVel r δ g x₀ t) from
      funext fun t ↦ Prod.ext (smoothedDampedFlow_def r δ g x₀ t).symm
        (smoothedDampedVel_def r δ g x₀ t).symm]
    exact (continuous_smoothedDampedFlow hδ hL hg_lip x₀).prodMk
      (continuous_smoothedDampedVel hδ hL hg_lip x₀)
  let φ : ℝ → H × H := fun u ↦ F u (γ u)
  have hφ_cont : Continuous φ := (continuous_uncurry_smoothedDampedField hδ
    (continuous_of_lipschitz_bound hL hg_lip)).comp (continuous_id.prodMk hγ_cont)
  set ε₀ : ℝ := ε * K / (2 * Real.exp (K * T)); have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_Icc (a := (0 : ℝ)) (b :=
    T)).uniformContinuousOn_of_continuous hφ_cont.continuousOn) ε₀ hε₀_pos
  rw [eventually_nhdsWithin_iff]; filter_upwards [gt_mem_nhds hη_pos] with Δt hΔt_lt hΔt_pos k hk
  have hΔt0 : 0 < Δt := hΔt_pos
  have hind : ∀ m : ℕ, m ≤ k → ‖smoothedEulerState r δ Δt g x₀ m - γ ((m : ℝ) * Δt)‖ + ε₀ / K ≤
      ε₀ / K * Real.exp (K * ((m : ℝ) * Δt)) := by
    intro m hm; induction m with | zero => simp [γ, hinit0] | succ j ih =>
      have hj1_le : ((j + 1 : ℕ) : ℝ) * Δt ≤ T :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hΔt0.le) hk
      have hj_le : (j : ℝ) * Δt ≤ ((j + 1 : ℕ) : ℝ) * Δt :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hΔt0.le
      have hint_eq : γ (((j + 1 : ℕ) : ℝ) * Δt) - γ ((j : ℝ) * Δt) = ∫ u in ((j : ℝ) * Δt)..(((j + 1
        : ℕ) : ℝ) * Δt), φ u := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦
        hasDerivAt_smoothedDampedState hδ hL hg_lip x₀ u) (hφ_cont.intervalIntegrable _ _)).symm
      have hloc_err : ‖(γ (((j + 1 : ℕ) : ℝ) * Δt) - γ ((j : ℝ) * Δt)) -
          Δt • φ ((j : ℝ) * Δt)‖ ≤ ε₀ * Δt := by
        rw [hint_eq, ← show ∫ u in ((j : ℝ) * Δt)..(((j + 1 : ℕ) : ℝ) * Δt), φ ((j : ℝ) * Δt) =
          Δt • φ ((j : ℝ) * Δt) by rw [intervalIntegral.integral_const]; congr 1; push_cast; ring,
          ← intervalIntegral.integral_sub (hφ_cont.intervalIntegrable _ _) intervalIntegrable_const]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hj_le
          (f := fun u ↦ φ u - φ ((j : ℝ) * Δt)) (g := fun _ ↦ ε₀)
          (Eventually.of_forall fun u hu ↦ by
            have h2 := hu.2; push_cast at h2
            have hdist : dist u ((j : ℝ) * Δt) < η := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1.le)]; linarith
            rw [← dist_eq_norm]
            exact (hη u ⟨le_trans (by positivity) hu.1.le, hu.2.trans hj1_le⟩
              _ ⟨by positivity, hj_le.trans hj1_le⟩ hdist).le) intervalIntegrable_const
        rwa [intervalIntegral.integral_const, smul_eq_mul,
          show ((j + 1 : ℕ) : ℝ) * Δt - (j : ℝ) * Δt = Δt by push_cast; ring, mul_comm Δt ε₀] at hbd
      set Pj := smoothedEulerState r δ Δt g x₀ j
      have hF_lip : ‖Δt • (F ((j : ℝ) * Δt) Pj - φ ((j : ℝ) * Δt))‖ ≤
          Δt * (K * ‖Pj - γ ((j : ℝ) * Δt)‖) := by
        rw [norm_smul, Real.norm_of_nonneg hΔt0.le]
        exact mul_le_mul_of_nonneg_left
          (norm_smoothedDampedField_sub_le hδ hL hg_lip _ Pj (γ ((j : ℝ) * Δt))) hΔt0.le
      have hsplit : smoothedEulerState r δ Δt g x₀ (j + 1) - γ (((j + 1 : ℕ) : ℝ) * Δt) =
          (Pj - γ ((j : ℝ) * Δt)) + Δt • (F ((j : ℝ) * Δt) Pj - φ ((j : ℝ) * Δt)) -
            ((γ (((j + 1 : ℕ) : ℝ) * Δt) - γ ((j : ℝ) * Δt)) - Δt • φ ((j : ℝ) * Δt)) := by
        dsimp only [Pj, F, φ]; rw [smoothedEulerState_succ_eq_field, smul_sub]; abel
      have hstep_norm : ‖smoothedEulerState r δ Δt g x₀ (j + 1) - γ (((j + 1 : ℕ) : ℝ) * Δt)‖ +
          ε₀ / K ≤ (1 + K * Δt) * (‖Pj - γ ((j : ℝ) * Δt)‖ + ε₀ / K) := by
        rw [hsplit, show (1 + K * Δt) * (‖Pj - γ ((j : ℝ) * Δt)‖ + ε₀ / K) =
          (1 + K * Δt) * ‖Pj - γ ((j : ℝ) * Δt)‖ + ε₀ * Δt + ε₀ / K by
          field_simp [hK_pos.ne']; ring]
        nlinarith [norm_sub_le ((Pj - γ ((j : ℝ) * Δt)) + Δt • (F ((j : ℝ) * Δt) Pj - φ ((j : ℝ) *
          Δt))) ((γ (((j + 1 : ℕ) : ℝ) * Δt) - γ ((j : ℝ) * Δt)) - Δt • φ ((j : ℝ) * Δt)),
          norm_add_le (Pj - γ ((j : ℝ) * Δt)) (Δt • (F ((j : ℝ) * Δt) Pj - φ ((j : ℝ) * Δt)))]
      have hexp : 1 + K * Δt ≤ Real.exp (K * Δt) := (by linarith [Real.add_one_le_exp (K * Δt)])
      exact (hstep_norm.trans (mul_le_mul hexp (ih (Nat.le_of_succ_le hm)) (by positivity)
        (by positivity))).trans_eq (by rw [mul_left_comm, ← Real.exp_add]; congr 2; push_cast; ring)
  have h1 := (hind k le_rfl).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hk hK_pos.le)) (by positivity))
  have hhalf : ε₀ / K * Real.exp (K * T) = ε / 2 := by
    dsimp [ε₀]; field_simp [hK_pos.ne', (Real.exp_pos (K * T)).ne']
  linarith [half_lt_self hε, show 0 ≤ ε₀ / K by positivity]

private lemma succ_rpow_mul_sub_div_le {r : ℝ} (hr : 0 < r) {k : ℕ} (hkr : r < (k : ℝ)) : ((k : ℝ) +
    1) ^ r * (((k : ℝ) - r) / (k : ℝ)) ≤ (k : ℝ) ^ r := by
  have hk : (0 : ℝ) < k := lt_trans hr hkr
  have he1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (k : ℝ))]
  have h1 : (1 + 1 / (k : ℝ)) ^ r ≤ Real.exp (r / (k : ℝ)) := (Real.rpow_le_rpow (by positivity) he1
    hr.le).trans_eq (by rw [← Real.exp_mul, one_div_mul_eq_div])
  have h2 : ((k : ℝ) - r) / (k : ℝ) ≤ Real.exp (-(r / (k : ℝ))) := by
    rw [show ((k : ℝ) - r) / (k : ℝ) = -(r / (k : ℝ)) + 1 by field_simp; ring]
    exact Real.add_one_le_exp _
  have hprod : (1 + 1 / (k : ℝ)) ^ r * (((k : ℝ) - r) / (k : ℝ)) ≤ 1 :=
    (mul_le_mul h1 h2 (div_nonneg (by linarith) hk.le) (by positivity)).trans_eq
      (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  rw [show ((k : ℝ) + 1) ^ r = (k : ℝ) ^ r * (1 + 1 / (k : ℝ)) ^ r by
    rw [← Real.mul_rpow hk.le (by positivity)]; congr 1; field_simp, mul_assoc]
  exact mul_le_of_le_one_right (by positivity) hprod

private lemma sum_Ico_div_rpow_le_of_two_le {r : ℝ} (hr : 2 ≤ r) {k₀ : ℕ} (hk₀ : 2 ≤ k₀) (n : ℕ) : ∑
    k ∈ Finset.Ico k₀ n, ((k₀ : ℝ) / (k : ℝ)) ^ r ≤ 2 * (k₀ : ℝ) := by
  rcases le_or_gt n k₀ with hnk | hnk
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
  have hk₀_ge2 : (2 : ℝ) ≤ k₀ := (by exact_mod_cast hk₀)
  have hterm : ∀ k ∈ Finset.Ico k₀ n, ((k₀ : ℝ) / (k : ℝ)) ^ r ≤
      (k₀ : ℝ) ^ 2 * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := fun k hk_mem ↦ by
    have hk_ge : k₀ ≤ k := (Finset.mem_Ico.1 hk_mem).1
    have hk_ge2 : (2 : ℝ) ≤ k := (by exact_mod_cast le_trans hk₀ hk_ge)
    have hk_pos : (0 : ℝ) < k := (by linarith)
    have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := (by linarith)
    have hr2 : ((k₀ : ℝ) / (k : ℝ)) ^ r ≤ ((k₀ : ℝ) / (k : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
        ((div_le_one hk_pos).2 (by exact_mod_cast hk_ge)) hr
    refine hr2.trans ?_
    rw [div_pow, show (k₀ : ℝ) ^ 2 * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
      (k₀ : ℝ) ^ 2 / (((k : ℝ) - 1) * (k : ℝ)) by field_simp; ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have htele : ∑ k ∈ Finset.Ico k₀ n, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
      1 / ((k₀ : ℝ) - 1) - 1 / ((n : ℝ) - 1) := by
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le hnk.le; subst hm_eq; clear hnk hterm
    induction m with
    | zero => simp
    | succ d ih => rw [Nat.add_succ, Finset.sum_Ico_succ_top (by omega), ih]; push_cast; ring
  have hn_ge2 : (2 : ℝ) ≤ n := (by exact_mod_cast le_trans hk₀ hnk.le)
  have hn_inv : 0 ≤ 1 / ((n : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
  calc ∑ k ∈ Finset.Ico k₀ n, ((k₀ : ℝ) / (k : ℝ)) ^ r
      ≤ (k₀ : ℝ) ^ 2 * (1 / ((k₀ : ℝ) - 1) - 1 / ((n : ℝ) - 1)) :=
        (Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.mul_sum, htele])
    _ ≤ (k₀ : ℝ) ^ 2 / ((k₀ : ℝ) - 1) := by
        rw [mul_sub, mul_one_div]; linarith [mul_nonneg (sq_nonneg (k₀ : ℝ)) hn_inv]
    _ ≤ 2 * (k₀ : ℝ) := (div_le_iff₀ (by linarith)).2 (by nlinarith)

private lemma momGrad_sub_smoothedEuler_step_le {β : ℕ → ℝ} (hβ : ∀ k : ℕ, |β k| ≤ 1) {r δ L h : ℝ}
    (hδ : 0 < δ) (hL : 0 ≤ L) (hh0 : 0 < h) (hrh : r * h ≤ δ) {g : H → H} (hg_lip : ∀ x y : H, ‖g x
    - g y‖ ≤ L * ‖x - y‖) (x₀ : H) : ‖smoothedEulerPos r δ h g x₀ 0 - (momGradState β (h ^ 2) g x₀
    0).1‖ = 0 ∧ (∀ k : ℕ, ‖smoothedEulerPos r δ h g x₀ (k + 1) - (momGradState β (h ^ 2) g x₀ (k +
    1)).1‖ ≤ ‖smoothedEulerPos r δ h g x₀ k - (momGradState β (h ^ 2) g x₀ k).1‖ + h *
    ‖smoothedEulerVel r δ h g x₀ k - momGradVel β h g x₀ k‖) ∧ ∀ k : ℕ, δ < (k : ℝ) * h →
    ‖smoothedEulerVel r δ h g x₀ (k + 1) - momGradVel β h g x₀ (k + 1)‖ ≤ ((k : ℝ) - r) / (k : ℝ) *
    ‖smoothedEulerVel r δ h g x₀ k - momGradVel β h g x₀ k‖ + L * h * ‖smoothedEulerPos r δ h g x₀ k
    - (momGradState β (h ^ 2) g x₀ k).1‖ + (|(1 - r / (k : ℝ)) - β k| + 2 * L * h ^ 2) * ‖momGradVel
    β h g x₀ k‖ := by
  obtain ⟨_, hstep, hy_bd, hz_succ⟩ := momGrad_vel_recurrence hβ hh0 g x₀
  refine ⟨by simp [momGradState], fun k ↦ ?_, fun k hkδ ↦ ?_⟩
  · rw [show smoothedEulerPos r δ h g x₀ (k + 1) - (momGradState β (h ^ 2) g x₀ (k + 1)).1 =
      (smoothedEulerPos r δ h g x₀ k - (momGradState β (h ^ 2) g x₀ k).1) +
        h • (smoothedEulerVel r δ h g x₀ k - momGradVel β h g x₀ k) by
      rw [smoothedEulerPos_succ, smul_sub, ← hstep k]; abel]
    exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hh0.le])
  · have hk_pos : (0 : ℝ) < k := (mul_pos_iff_of_pos_right hh0).1 (lt_trans hδ hkδ)
    have hmax : max δ ((k : ℝ) * h) = (k : ℝ) * h := max_eq_right hkδ.le
    have hα : 1 - r * h / max δ ((k : ℝ) * h) = 1 - r / (k : ℝ) := by
      rw [hmax, mul_div_mul_right _ _ hh0.ne']
    have hkr_nn : 0 ≤ 1 - r / (k : ℝ) := by
      rw [← hα, hmax]; linarith [(div_le_one (lt_trans hδ hkδ)).2 (hrh.trans hkδ.le)]
    set Zk := smoothedEulerVel r δ h g x₀ k; set zk := momGradVel β h g x₀ k
    set Xk := smoothedEulerPos r δ h g x₀ k; set xk := (momGradState β (h ^ 2) g x₀ k).1
    set yk1 := (momGradState β (h ^ 2) g x₀ (k + 1)).2
    rw [show smoothedEulerVel r δ h g x₀ (k + 1) - momGradVel β h g x₀ (k + 1) =
        (1 - r / (k : ℝ)) • (Zk - zk) + ((1 - r / (k : ℝ)) - β k) • zk - h • (g Xk - g yk1) by
      rw [smoothedEulerVel_succ, hα, hz_succ k]; dsimp only [Zk, zk, Xk, yk1]
      simp only [smul_sub, sub_smul, one_smul]; abel]
    have htri1 := norm_sub_le ((1 - r / (k : ℝ)) • (Zk - zk) + ((1 - r / (k : ℝ)) - β k) • zk)
      (h • (g Xk - g yk1))
    have htri2 := norm_add_le ((1 - r / (k : ℝ)) • (Zk - zk)) (((1 - r / (k : ℝ)) - β k) • zk)
    rw [norm_smul, Real.norm_of_nonneg hh0.le] at htri1
    rw [norm_smul, Real.norm_of_nonneg hkr_nn, norm_smul, Real.norm_eq_abs] at htri2
    have h1 : ‖Xk - yk1‖ ≤ ‖Xk - xk‖ + ‖yk1 - xk‖ := by
      simpa [sub_sub_sub_cancel_right, norm_sub_rev] using norm_sub_le (Xk - xk) (yk1 - xk)
    have hg_bd : ‖g Xk - g yk1‖ ≤ L * ‖Xk - xk‖ + 2 * L * h * ‖zk‖ := by
      nlinarith [hg_lip Xk yk1, hy_bd k]
    rw [← show 1 - r / (k : ℝ) = ((k : ℝ) - r) / (k : ℝ) by field_simp [hk_pos.ne']]; nlinarith

private lemma weighted_vel_err_bound {r L T h ε_h : ℝ} {k₀ : ℕ} {a b : ℕ → ℝ} (hr : 0 < r) (hL : 0 ≤
    L) (hh0 : 0 < h) (hε_nn : 0 ≤ ε_h) (hk₀_gt_r : r < (k₀ : ℝ)) (ha_nn : ∀ k : ℕ, 0 ≤ a k) (hb_nn :
    ∀ k : ℕ, 0 ≤ b k) (hb_step : ∀ k : ℕ, k₀ ≤ k → (k : ℝ) * h ≤ T → b (k + 1) ≤ ((k : ℝ) - r) / (k
    : ℝ) * b k + L * h * a k + ε_h * h) : ∀ k : ℕ, k₀ ≤ k → (k : ℝ) * h ≤ T → b k ≤ ((k₀ : ℝ) / (k :
    ℝ)) ^ r * b k₀ + L * h * (∑ j ∈ Finset.range k, a j) + T * ε_h := by
  have hk₀_pos : (0 : ℝ) < k₀ := lt_trans hr hk₀_gt_r
  intro k hk_ge hkT; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk_ge; clear hk_ge
  suffices hind : ∀ m : ℕ, ((k₀ + m : ℕ) : ℝ) * h ≤ T → b (k₀ + m) ≤
      ((k₀ : ℝ) / ((k₀ + m : ℕ) : ℝ)) ^ r * b k₀ +
        L * h * (∑ j ∈ Finset.range (k₀ + m), a j) + ((k₀ + m : ℕ) : ℝ) * h * ε_h by
    linarith [hind d hkT, mul_le_mul_of_nonneg_right hkT hε_nn]
  intro m; induction m with
  | zero =>
    intro _; simp only [Nat.add_zero, div_self hk₀_pos.ne', Real.one_rpow, one_mul]
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range k₀, a j := Finset.sum_nonneg fun j _ ↦ ha_nn j
    linarith [mul_nonneg (mul_nonneg hL hh0.le) hsum0, show 0 ≤ (k₀ : ℝ) * h * ε_h by positivity]
  | succ j ih =>
    intro hj1T; set n := k₀ + j
    have hnT : (n : ℝ) * h ≤ T :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hh0.le) hj1T
    have hn_gt_r : r < (n : ℝ) := lt_of_lt_of_le hk₀_gt_r (by exact_mod_cast Nat.le_add_right k₀ j)
    have hn_pos : (0 : ℝ) < n := lt_trans hr hn_gt_r; set α : ℝ := ((n : ℝ) - r) / (n : ℝ)
    have hα_nn : 0 ≤ α := div_nonneg (by linarith) hn_pos.le
    have hα_le1 : α ≤ 1 := (div_le_one hn_pos).2 (by linarith)
    have hpow : α * ((k₀ : ℝ) / (n : ℝ)) ^ r ≤ ((k₀ : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ r := by
      rw [Real.div_rpow hk₀_pos.le hn_pos.le, Real.div_rpow hk₀_pos.le (by positivity),
        show α * ((k₀ : ℝ) ^ r / (n : ℝ) ^ r) = (α * (k₀ : ℝ) ^ r) / (n : ℝ) ^ r by ring,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos r) (Real.rpow_pos_of_pos (by positivity) r),
        Nat.cast_add, Nat.cast_one,
        show α * (k₀ : ℝ) ^ r * ((n : ℝ) + 1) ^ r = (k₀ : ℝ) ^ r * (((n : ℝ) + 1) ^ r * α) by ring]
      exact mul_le_mul_of_nonneg_left (succ_rpow_mul_sub_div_le hr hn_gt_r) (by positivity)
    have hrem_nn : 0 ≤ L * h * (∑ i ∈ Finset.range n, a i) + (n : ℝ) * h * ε_h := add_nonneg
      (mul_nonneg (mul_nonneg hL hh0.le) (Finset.sum_nonneg fun i _ ↦ ha_nn i)) (by positivity)
    have hstep := hb_step n (Nat.le_add_right k₀ j) hnT
    have hmul := mul_le_mul_of_nonneg_left (ih hnT) hα_nn
    have hshr := mul_le_of_le_one_left hrem_nn hα_le1
    have hpow_b := mul_le_mul_of_nonneg_right hpow (hb_nn k₀)
    rw [Nat.add_succ, Finset.sum_range_succ,
      show ((n + 1 : ℕ) : ℝ) * h * ε_h = (n : ℝ) * h * ε_h + ε_h * h by push_cast; ring]
    linarith

private lemma disc_gronwall_sum {L T h Φ : ℝ} (hL : 0 ≤ L) (hT : 0 < T) (hh0 : 0 < h) (hΦ_nn : 0 ≤
    Φ) {a : ℕ → ℝ} (ha_nn : ∀ k : ℕ, 0 ≤ a k) (ha_le : ∀ m : ℕ, (m : ℝ) * h ≤ T → a m ≤ Φ + L * T *
    h * ∑ k ∈ Finset.range m, a k) : ∀ n : ℕ, (n : ℝ) * h ≤ T → a n ≤ Φ * Real.exp (L * T ^ 2) := by
  let U : ℕ → ℝ := fun m ↦ Φ + L * T * h * ∑ k ∈ Finset.range m, a k
  have hU_exp : ∀ m : ℕ, (m : ℝ) * h ≤ T → U m ≤ Φ * Real.exp (L * T * ((m : ℝ) * h)) := by
    intro m hmT; induction m with | zero => simp [U] | succ j ih =>
      have hjT : (j : ℝ) * h ≤ T :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hh0.le) hmT
      have hm1 := mul_le_mul_of_nonneg_left (ha_le j hjT) (by positivity : 0 ≤ L * T * h)
      have hU_succ : U (j + 1) ≤ (1 + L * T * h) * U j := by
        dsimp only [U] at hm1 ⊢; rw [Finset.sum_range_succ]; linarith
      have hexp : 1 + L * T * h ≤ Real.exp (L * T * h) := by
        linarith [Real.add_one_le_exp (L * T * h)]
      exact (hU_succ.trans (mul_le_mul hexp (ih hjT) (le_trans (ha_nn j) (ha_le j hjT))
        (by positivity))).trans_eq (by rw [mul_left_comm, ← Real.exp_add]; congr 2; push_cast; ring)
  intro n hnT
  have hLT : L * T * ((n : ℝ) * h) ≤ L * T ^ 2 :=
    (mul_le_mul_of_nonneg_left hnT (by positivity)).trans_eq (by ring)
  exact ((ha_le n hnT).trans (hU_exp n hnT)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hLT) hΦ_nn)

private lemma floor_div_succ_bounds {r δ h : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (hh0 : 0 < h) (hh_r : (r +
    3) * h ≤ δ) : δ < ((⌊δ / h⌋₊ + 1 : ℕ) : ℝ) * h ∧ ((⌊δ / h⌋₊ + 1 : ℕ) : ℝ) * h ≤ 2 * δ ∧ r + 3 <
    ((⌊δ / h⌋₊ + 1 : ℕ) : ℝ) ∧ 3 < ⌊δ / h⌋₊ + 1 := by
  have hgt : δ < ((⌊δ / h⌋₊ + 1 : ℕ) : ℝ) * h :=
    (div_lt_iff₀ hh0).1 (by push_cast; exact Nat.lt_floor_add_one (δ / h))
  have hle : (⌊δ / h⌋₊ : ℝ) * h ≤ δ := (le_div_iff₀ hh0).1 (Nat.floor_le (by positivity))
  have hh_le : h ≤ δ := (by nlinarith)
  have hr3 : r + 3 < ((⌊δ / h⌋₊ + 1 : ℕ) : ℝ) :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt hh_r hgt) hh0.le
  have h3 : (3 : ℝ) < ((⌊δ / h⌋₊ + 1 : ℕ) : ℝ) := (by linarith)
  exact ⟨hgt, by push_cast; linarith, hr3, by exact_mod_cast h3⟩

private lemma momGrad_sub_smoothedEuler_master_le {β : ℕ → ℝ} (hβ : ∀ m : ℕ, |β m| ≤ 1) {r δ L T h
    ε_h S_bd : ℝ} (hr : 0 < r) (hδ0 : 0 < δ) (hL : 0 ≤ L) (hT : 0 < T) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hh_r : (r + 3) * h ≤ δ) (hε_nn : 0 ≤ ε_h) (hS_nn : 0 ≤ S_bd) {g : H → H} (hg_lip : ∀ x y : H,
    ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H) (hpert : ∀ j : ℕ, ⌊δ / h⌋₊ + 1 ≤ j → (j : ℝ) * h ≤ T → (|(1
    - r / (j : ℝ)) - β j| + 2 * L * h ^ 2) * ‖momGradVel β h g x₀ j‖ ≤ ε_h * h) (hS_le : ∀ n : ℕ, (n
    : ℝ) * h ≤ T → h * ∑ j ∈ Finset.Ico (⌊δ / h⌋₊ + 1) n, (((⌊δ / h⌋₊ + 1 : ℕ) : ℝ) / (j : ℝ)) ^ r ≤
    S_bd) : ∀ k : ℕ, (k : ℝ) * h ≤ T → ‖smoothedEulerPos r δ h g x₀ k - (momGradState β (h ^ 2) g x₀
    k).1‖ ≤ (8 * discVelConst L T ‖g x₀‖ * δ ^ 2 + 6 * discVelConst L T ‖g x₀‖ * δ * S_bd + T ^ 2 *
    ε_h) * Real.exp (L * T ^ 2) := by
  set C₁ := discVelConst L T ‖g x₀‖
  have hC₁_nn : 0 ≤ C₁ := (by dsimp [C₁, discVelConst]; positivity)
  have hrh : r * h ≤ δ := (by linarith)
  have hh_le_δ : h ≤ δ := (by linarith [mul_nonneg hr.le hh0.le])
  obtain ⟨ha0, ha_succ, hb_succ⟩ := momGrad_sub_smoothedEuler_step_le hβ hδ0 hL hh0 hrh hg_lip x₀
  set a : ℕ → ℝ := fun m ↦ ‖smoothedEulerPos r δ h g x₀ m - (momGradState β (h ^ 2) g x₀ m).1‖
  set b : ℕ → ℝ := fun m ↦ ‖smoothedEulerVel r δ h g x₀ m - momGradVel β h g x₀ m‖
  set k₀ : ℕ := ⌊δ / h⌋₊ + 1
  obtain ⟨hk₀_gt_δ, hk₀_le_2δ, hk₀_hr3, _⟩ := floor_div_succ_bounds hr.le hδ0 hh0 hh_r
  have hb_raw : ∀ j : ℕ, (j : ℝ) * h ≤ T → b j ≤ 2 * C₁ * ((j : ℝ) + 1) * h := fun j hj ↦ by
    have hZ := smoothedEulerVel_slope_le hr.le hδ0 hL hT.le hh0 hh1 hrh hg_lip x₀ j hj
    have hz := momGrad_vel_slope_le hβ hL hT.le hh0 hh1 hg_lip x₀ j hj; dsimp [C₁, b] at hZ hz ⊢
    linarith [norm_sub_le (smoothedEulerVel r δ h g x₀ j) (momGradVel β h g x₀ j)]
  have ha_short : ∀ m : ℕ, m ≤ k₀ → (m : ℝ) * h ≤ T → a m ≤ 8 * C₁ * δ ^ 2 := fun m hm hmT ↦ by
    have hlin : a m ≤ (m : ℝ) * (4 * C₁ * δ * h) := by
      induction m with | zero => simp [a, ha0] | succ j ih =>
        have hjT : (j : ℝ) * h ≤ T :=
          le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hh0.le) hmT
        have hj1 : ((j : ℝ) + 1) * h ≤ 2 * δ :=
          le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hh0.le) hk₀_le_2δ
        have hbj : h * b j ≤ 4 * C₁ * δ * h := by
          nlinarith [hb_raw j hjT, mul_le_mul_of_nonneg_left hj1 (by positivity : 0 ≤ 2 * C₁ * h)]
        push_cast; linarith [ha_succ j, ih (Nat.le_of_succ_le hm) hjT]
    have hm_le_2δ : (m : ℝ) * h ≤ 2 * δ :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hh0.le) hk₀_le_2δ
    nlinarith [mul_le_mul_of_nonneg_left hm_le_2δ (by positivity : 0 ≤ 4 * C₁ * δ)]
  have hb_above := weighted_vel_err_bound hr hL hh0 hε_nn (by linarith : r < (k₀ : ℝ))
    (a := a) (b := b) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) fun j hj_ge hjT ↦ by
      have hj_δ : δ < (j : ℝ) * h :=
        lt_of_lt_of_le hk₀_gt_δ (mul_le_mul_of_nonneg_right (by exact_mod_cast hj_ge) hh0.le)
      linarith [hb_succ j hj_δ, hpert j hj_ge hjT]
  refine disc_gronwall_sum hL hT hh0 (by positivity) (fun _ ↦ norm_nonneg _) fun m hmT ↦ ?_
  rcases le_or_gt m k₀ with hmk | hmk
  · have hsum_nn : 0 ≤ L * T * h * ∑ idx ∈ Finset.range m, a idx :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    linarith [ha_short m hmk hmT, show 0 ≤ 6 * C₁ * δ * S_bd + T ^ 2 * ε_h by positivity]
  · have hk₀T : (k₀ : ℝ) * h ≤ T :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmk.le) hh0.le) hmT
    have hbk₀ : b k₀ ≤ 6 * C₁ * δ := by
      have h2 : ((k₀ : ℝ) + 1) * h ≤ 3 * δ := (by rw [add_mul, one_mul]; linarith)
      nlinarith [hb_raw k₀ hk₀T]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk.le; clear hmk
    have hd_ind : ∀ n : ℕ, ((k₀ + n : ℕ) : ℝ) * h ≤ T → a (k₀ + n) ≤ a k₀ +
        6 * C₁ * δ * (h * ∑ j ∈ Finset.Ico k₀ (k₀ + n), ((k₀ : ℝ) / (j : ℝ)) ^ r) +
          ((n : ℝ) * h) * (L * h * ∑ idx ∈ Finset.range (k₀ + n), a idx + T * ε_h) := by
      intro n; induction n with | zero => intro _; simp | succ j ih =>
        intro hj1T
        have hqT : ((k₀ + j : ℕ) : ℝ) * h ≤ T :=
          le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (k₀ + j)) hh0.le) hj1T
        have hbj := mul_le_mul_of_nonneg_left (hb_above (k₀ + j) (Nat.le_add_right k₀ j) hqT) hh0.le
        have hbk_r := mul_le_mul_of_nonneg_left hbk₀
          (by positivity : 0 ≤ h * ((k₀ : ℝ) / ((k₀ + j : ℕ) : ℝ)) ^ r)
        have haq_nn : 0 ≤ ((j : ℝ) * h + h) * (L * h * a (k₀ + j)) :=
          mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hL hh0.le) (norm_nonneg _))
        have hih := ih hqT
        have hstep : a (k₀ + j + 1) ≤ a (k₀ + j) + h * b (k₀ + j) := ha_succ (k₀ + j)
        rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right k₀ j), Finset.sum_range_succ,
          Nat.cast_add j 1, Nat.cast_one, add_mul, one_mul]
        linarith
    have hd_le_T : (d : ℝ) * h ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left d k₀) hh0.le).trans hmT
    have hnn : 0 ≤ L * h * ∑ idx ∈ Finset.range (k₀ + d), a idx + T * ε_h := add_nonneg (mul_nonneg
      (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (by positivity)
    have hrem : ((d : ℝ) * h) * (L * h * ∑ idx ∈ Finset.range (k₀ + d), a idx + T * ε_h) ≤
        L * T * h * ∑ idx ∈ Finset.range (k₀ + d), a idx + T ^ 2 * ε_h :=
      (mul_le_mul_of_nonneg_right hd_le_T hnn).trans_eq (by ring)
    have hS6 := mul_le_mul_of_nonneg_left (hS_le (k₀ + d) hmT) (by positivity : 0 ≤ 6 * C₁ * δ)
    linarith [hd_ind d hmT, ha_short k₀ le_rfl hk₀T]

private lemma eventually_momGrad_sub_smoothedEuler_le {β : ℕ → ℝ} (hβ : ∀ m : ℕ, |β m| ≤ 1) {r δ L T
    B_β q : ℝ} (S_bd ε' : ℝ) (hr : 0 < r) (hδ0 : 0 < δ) (hL : 0 ≤ L) (hT : 0 < T) (hB_nn : 0 ≤ B_β)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hS_nn : 0 ≤ S_bd) (hε' : 0 < ε') (hβ_diff : ∀ j : ℕ, 2 ≤ j → |(1 -
    r / (j : ℝ)) - β j| ≤ B_β / ((j : ℝ) ^ q * ((j : ℝ) + 1))) {g : H → H} (hg_lip : ∀ x y : H, ‖g x
    - g y‖ ≤ L * ‖x - y‖) (x₀ : H) (hS_le : ∀ ⦃h : ℝ⦄, 0 < h → (r + 3) * h ≤ δ → ∀ n : ℕ, (n : ℝ) *
    h ≤ T → h * ∑ j ∈ Finset.Ico (⌊δ / h⌋₊ + 1) n, (((⌊δ / h⌋₊ + 1 : ℕ) : ℝ) / (j : ℝ)) ^ r ≤ S_bd)
    : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ k : ℕ, (k : ℝ) * Real.sqrt s ≤ T → ‖smoothedEulerPos r δ (Real.sqrt s)
    g x₀ k - (momGradState β s g x₀ k).1‖ ≤ (8 * discVelConst L T ‖g x₀‖ * δ ^ 2 + 6 * discVelConst
    L T ‖g x₀‖ * δ * S_bd) * Real.exp (L * T ^ 2) + ε' := by
  set C₁ := discVelConst L T ‖g x₀‖; have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁, discVelConst]; positivity
  set M_δ : ℝ := (B_β / δ ^ q + 2 * L * (T + 1)) * C₁; have hM_nn : 0 ≤ M_δ := by positivity
  set η_eps : ℝ := ε' / (2 * (T ^ 2 * (M_δ + 1) * Real.exp (L * T ^ 2)))
  set h_max : ℝ := min 1 (min (δ / (r + 3)) (η_eps ^ (1 / q)))
  have hh_max_pos : 0 < h_max := (by positivity); rw [eventually_nhdsWithin_iff]
  filter_upwards [gt_mem_nhds (sq_pos_of_pos hh_max_pos)] with s hs_lt hs_pos k hk
  set h := Real.sqrt s; have hh0 : 0 < h := Real.sqrt_pos.2 hs_pos
  have hs_sq : s = h ^ 2 := (Real.sq_sqrt hs_pos.le).symm
  have hh_lt : h < h_max := by
    rw [← Real.sqrt_sq hh_max_pos.le]; exact Real.sqrt_lt_sqrt hs_pos.le hs_lt
  have hh1 : h ≤ 1 := hh_lt.le.trans (min_le_left _ _)
  have hh_r : (r + 3) * h ≤ δ := by
    linarith [(le_div_iff₀ (by positivity : 0 < r + 3)).1
      (hh_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _)))]
  have hpert : ∀ j : ℕ, ⌊δ / h⌋₊ + 1 ≤ j → (j : ℝ) * h ≤ T →
      (|(1 - r / (j : ℝ)) - β j| + 2 * L * h ^ 2) * ‖momGradVel β h g x₀ j‖ ≤
        (M_δ * h ^ q) * h := fun j hj_ge hjT ↦ by
    obtain ⟨hk₀_gt_δ, _, _, hk₀_gt3⟩ := floor_div_succ_bounds hr.le hδ0 hh0 hh_r
    have hj_gt_δ : δ < (j : ℝ) * h :=
      lt_of_lt_of_le hk₀_gt_δ (mul_le_mul_of_nonneg_right (by exact_mod_cast hj_ge) hh0.le)
    have hj_ge2 : 2 ≤ j := (by omega)
    have hj_pos : (0 : ℝ) < j := (by exact_mod_cast (by omega : 0 < j))
    have hz := momGrad_vel_slope_le hβ hL hT.le hh0 hh1 hg_lip x₀ j hjT
    have hjq_ratio : 1 / (j : ℝ) ^ q ≤ h ^ q / δ ^ q := by
      rw [one_div, inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hj_pos q)
        (Real.rpow_pos_of_pos hδ0 q), one_mul, mul_comm (h ^ q), ← Real.mul_rpow hj_pos.le hh0.le]
      exact Real.rpow_le_rpow hδ0.le hj_gt_δ.le hq0.le
    have h1 : |(1 - r / (j : ℝ)) - β j| * (C₁ * ((j : ℝ) + 1) * h) ≤ (B_β / δ ^ q) * C₁ * h ^ q * h
      := ((mul_le_mul_of_nonneg_right (hβ_diff j hj_ge2) (by positivity)).trans_eq
      (by field_simp [(Real.rpow_pos_of_pos hj_pos q).ne'])).trans ((by gcongr : B_β * (1 / (j : ℝ)
      ^ q) * C₁ * h ≤ B_β * (h ^ q / δ ^ q) * C₁ * h).trans_eq (by ring))
    have hjt : ((j : ℝ) + 1) * h ≤ T + 1 := (by rw [add_mul, one_mul]; linarith)
    have hhq : h ≤ h ^ q := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hh0 hh1 hq1
    have h2 : 2 * L * h ^ 2 * (C₁ * ((j : ℝ) + 1) * h) ≤ 2 * L * (T + 1) * C₁ * h ^ q * h :=
      (by ring : 2 * L * h ^ 2 * (C₁ * ((j : ℝ) + 1) * h) =
        2 * L * (((j : ℝ) + 1) * h) * C₁ * h * h).trans_le (by gcongr)
    exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans (by dsimp [M_δ]; nlinarith)
  have hmaster := momGrad_sub_smoothedEuler_master_le hβ hr hδ0 hL hT hh0 hh1 hh_r
    (by positivity : 0 ≤ M_δ * h ^ q) hS_nn hg_lip x₀ hpert (hS_le hh0 hh_r) k hk
  have hhq_le : h ^ q ≤ η_eps :=
    (Real.rpow_le_rpow hh0.le (hh_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
      hq0.le).trans_eq (by rw [← Real.rpow_mul (by dsimp [η_eps]; positivity),
        one_div_mul_cancel hq0.ne', Real.rpow_one])
  have heps_part : T ^ 2 * (M_δ * h ^ q) * Real.exp (L * T ^ 2) ≤ ε' := by
    nlinarith [(le_div_iff₀ (by positivity :
      0 < 2 * (T ^ 2 * (M_δ + 1) * Real.exp (L * T ^ 2)))).1 hhq_le, Real.exp_pos (L * T ^ 2)]
  rw [hs_sq]
  linarith [hmaster, show (8 * C₁ * δ ^ 2 + 6 * C₁ * δ * S_bd + T ^ 2 * (M_δ * h ^ q)) *
    Real.exp (L * T ^ 2) = (8 * C₁ * δ ^ 2 + 6 * C₁ * δ * S_bd) * Real.exp (L * T ^ 2) +
      T ^ 2 * (M_δ * h ^ q) * Real.exp (L * T ^ 2) by ring]

private lemma dampedNesterov_beta_pert {r : ℝ} (hr : 0 < r) : (∀ m : ℕ, |(m : ℝ) / ((m : ℝ) + r)| ≤
    1) ∧ ∀ j : ℕ, 2 ≤ j → |(1 - r / (j : ℝ)) - (j : ℝ) / ((j : ℝ) + r)| ≤ 2 * r ^ 2 / ((j : ℝ) ^ (1
    : ℝ) * ((j : ℝ) + 1)) := by
  refine ⟨fun m ↦ ?_, fun j hj ↦ ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) m])
  · have hj_ge2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have hj_pos : (0 : ℝ) < j := (by linarith)
    rw [Real.rpow_one, show (1 - r / (j : ℝ)) - (j : ℝ) / ((j : ℝ) + r) =
        -(r ^ 2 / ((j : ℝ) * ((j : ℝ) + r))) by field_simp; ring, abs_neg,
      abs_of_nonneg (by positivity), show r ^ 2 / ((j : ℝ) * ((j : ℝ) + r)) =
        2 * r ^ 2 / (2 * (j : ℝ) * ((j : ℝ) + r)) by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

private lemma thetaNesterov_beta_pert : (∀ m : ℕ, |nesterovThetaMomentum (m + 1)| ≤ 1) ∧ ∀ j : ℕ, 2
    ≤ j → |(1 - 3 / (j : ℝ)) - nesterovThetaMomentum (j + 1)| ≤ 33 / ((j : ℝ) ^ (1 / 2 : ℝ) * ((j :
    ℝ) + 1)) := by
  refine ⟨fun m ↦ abs_le.2 ⟨by linarith [(nesterovThetaMomentum_mem_Ico (m + 1)).1],
    (nesterovThetaMomentum_mem_Ico (m + 1)).2.le⟩, fun j hj ↦ ?_⟩
  have hj_ge2 : (2 : ℝ) ≤ j := (by exact_mod_cast hj); have hj_pos : (0 : ℝ) < j := (by linarith)
  rw [← Real.sqrt_eq_rpow]
  have htri : |(1 - 3 / (j : ℝ)) - nesterovThetaMomentum (j + 1)| ≤
      |(1 - 3 / (j : ℝ)) - (1 - 3 / ((j + 1 : ℕ) : ℝ))| +
        |nesterovThetaMomentum (j + 1) - (1 - 3 / ((j + 1 : ℕ) : ℝ))| := by
    rw [abs_sub_comm (nesterovThetaMomentum (j + 1))]; exact abs_sub_le _ _ _
  have hp1 : |(1 - 3 / (j : ℝ)) - (1 - 3 / ((j + 1 : ℕ) : ℝ))| ≤
      3 / (Real.sqrt (j : ℝ) * ((j : ℝ) + 1)) := by
    push_cast
    rw [show (1 - 3 / (j : ℝ)) - (1 - 3 / ((j : ℝ) + 1)) =
      -(3 / ((j : ℝ) * ((j : ℝ) + 1))) by field_simp; ring, abs_neg, abs_of_nonneg (by positivity)]
    have h1 : 1 ≤ Real.sqrt (j : ℝ) := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (by nlinarith [Real.mul_self_sqrt hj_pos.le]) (by positivity))
  set jr1 : ℝ := ((j + 1 : ℕ) : ℝ); have hjr1_eq : jr1 = (j : ℝ) + 1 := by simp [jr1]
  have hjr1_pos : 0 < jr1 := (by rw [hjr1_eq]; positivity)
  have hlog : Real.log jr1 ≤ 2 * Real.sqrt jr1 := log_le_two_sqrt hjr1_pos
  have hp2 : |nesterovThetaMomentum (j + 1) - (1 - 3 / jr1)| ≤
      30 / (Real.sqrt (j : ℝ) * ((j : ℝ) + 1)) := by
    calc |nesterovThetaMomentum (j + 1) - (1 - 3 / jr1)|
        ≤ 15 * (2 * Real.sqrt jr1) / jr1 ^ 2 :=
          (abs_nesterovThetaMomentum_sub_le (by omega)).trans (by gcongr)
      _ = 30 / (Real.sqrt jr1 * jr1) := by
          field_simp [hjr1_pos.ne', (Real.sqrt_pos.2 hjr1_pos).ne']
          nlinarith [Real.mul_self_sqrt hjr1_pos.le]
      _ ≤ 30 / (Real.sqrt (j : ℝ) * ((j : ℝ) + 1)) := by
          rw [← hjr1_eq]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by rw [hjr1_eq]; linarith)) hjr1_pos.le)
  linarith [show 3 / (Real.sqrt (j : ℝ) * ((j : ℝ) + 1)) +
    30 / (Real.sqrt (j : ℝ) * ((j : ℝ) + 1)) = 33 / (Real.sqrt (j : ℝ) * ((j : ℝ) + 1)) by ring]

/-- **Quantitative discrete-to-smoothed-Euler `O(δ^2) + o_s(1)` error bound (`2 ≤ r`).** -/
theorem exists_eventually_norm_smoothedEulerPos_sub_dampedNesterovIter_le {r L T : ℝ} (hr : 2 ≤ r)
    (hL : 0 ≤ L) (hT : 0 < T) {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ k : ℕ, (k : ℝ) *
    Real.sqrt s ≤ T → ‖smoothedEulerPos r δ (Real.sqrt s) g x₀ k - dampedNesterovIter r s g x₀ k‖ ≤
    C * δ ^ 2 + ε := by
  have hr_pos : 0 < r := (by linarith); obtain ⟨hβ, hdiff⟩ := dampedNesterov_beta_pert hr_pos
  set C₁ := discVelConst L T ‖g x₀‖
  have hC₁_nn : 0 ≤ C₁ := (by dsimp [C₁, discVelConst]; positivity)
  refine ⟨32 * C₁ * Real.exp (L * T ^ 2), by positivity, fun δ hδ ε hε ↦ ?_⟩
  have hev := eventually_momGrad_sub_smoothedEuler_le hβ (4 * δ) ε hr_pos hδ.1 hL hT
    (by positivity) zero_lt_one le_rfl (by linarith [hδ.1]) hε hdiff hg_lip x₀
    fun h hh0 hh_r n _ ↦ by
      obtain ⟨_, hk₀_le_2δ, _, hk₀_gt3⟩ := floor_div_succ_bounds hr_pos.le hδ.1 hh0 hh_r
      exact (mul_le_mul_of_nonneg_left
        (sum_Ico_div_rpow_le_of_two_le hr (by omega) n) hh0.le).trans (by linarith)
  filter_upwards [hev] with s hs k hk
  simpa only [dampedNesterovIter_def, dampedNesterovState_eq_momGradState] using
    (hs k hk).trans_eq (by dsimp [C₁]; ring)

private lemma momGrad_scaling_limit [CompleteSpace H] {β : ℕ → ℝ} (hβ : ∀ m : ℕ, |β m| ≤ 1) {r L T
    B_β q : ℝ} (hr : 0 < r) (hL : 0 ≤ L) (hT : 0 ≤ T) (hB_nn : 0 ≤ B_β) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hβ_diff : ∀ j : ℕ, 2 ≤ j → |(1 - r / (j : ℝ)) - β j| ≤ B_β / ((j : ℝ) ^ q * ((j : ℝ) + 1))) {g
    : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H) : Tendsto (fun s : ℝ ↦
    (Finset.Iic ⌊T / Real.sqrt s⌋₊).sup' Finset.nonempty_Iic fun k ↦ ‖(momGradState β s g x₀ k).1 -
    singularDampedFlow r g x₀ ((k : ℝ) * Real.sqrt s)‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ k : ℕ, (k : ℝ) * Real.sqrt s ≤ T →
      ‖(momGradState β s g x₀ k).1 - singularDampedFlow r g x₀ ((k : ℝ) * Real.sqrt s)‖ < ε := by
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · refine eventually_nhdsWithin_of_forall fun s hs k hk ↦ ?_
      have hs_pos : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
      have hk0 : k = 0 := by
        by_contra hne; have h1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hne
        nlinarith
      subst hk0; simpa [momGradState] using hε
    set C₁ := discVelConst L T ‖g x₀‖
    have hC₁_nn : 0 ≤ C₁ := (by dsimp [C₁, discVelConst]; positivity)
    set K_δ : ℝ := (8 * C₁ + 6 * C₁ * T) * Real.exp (L * T ^ 2) + 1
    have hK_pos : 0 < K_δ := (by positivity)
    have hflow := (Metric.tendsto_nhds.1 (tendsto_sSup_smoothedDampedFlow_sub hr hL hg_lip x₀
      hT_pos.le)) (ε / 3) (by positivity)
    rw [eventually_nhdsWithin_iff] at hflow
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.1 hflow
    set δ : ℝ := min (min 1 (ε / (9 * K_δ))) (δ₁ / 2); have hδ_pos : 0 < δ := by positivity
    have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_lt_eps : δ ≤ ε / (9 * K_δ) := (min_le_left _ _).trans (min_le_right _ _)
    have hdist_δ : dist δ 0 < δ₁ := by
      rw [Real.dist_0_eq_abs, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁_pos)
    have hsSup_lt := hδ₁ hdist_δ hδ_pos
    have hbdd : BddAbove ((fun t : ℝ ↦ ‖smoothedDampedFlow r δ g x₀ t - singularDampedFlow r g x₀
      t‖) '' Icc 0 T) := (isCompact_Icc.image_of_continuousOn (((continuous_smoothedDampedFlow
      hδ_pos hL hg_lip x₀).continuousOn.sub ((isSingularDampedGradSol_singularDampedFlow hr hL
      hg_lip x₀).continuousOn_pos.mono Icc_subset_Ici_self)).norm)).bddAbove
    have hdisc := eventually_momGrad_sub_smoothedEuler_le hβ T (ε / 9) hr hδ_pos hL hT_pos hB_nn
      hq0 hq1 hT_pos.le (by positivity) hβ_diff hg_lip x₀ fun h hh0 _ n hnT ↦ by
        have hsum_le : ∑ j ∈ Finset.Ico (⌊δ / h⌋₊ + 1) n,
            (((⌊δ / h⌋₊ + 1 : ℕ) : ℝ) / (j : ℝ)) ^ r ≤ n := by
          refine ((Finset.sum_le_sum fun j hj ↦ ?_).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])).trans ?_
          · have hj_ge : ⌊δ / h⌋₊ + 1 ≤ j := (Finset.mem_Ico.1 hj).1
            have hj_pos : (0 : ℝ) < j := (by exact_mod_cast (by omega : 0 < j))
            exact (Real.rpow_le_rpow (by positivity)
              ((div_le_one hj_pos).2 (by exact_mod_cast hj_ge)) hr.le).trans_eq (Real.one_rpow r)
          · rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le n (⌊δ / h⌋₊ + 1)
        exact (mul_le_mul_of_nonneg_left hsum_le hh0.le).trans (by linarith)
    have heuler_dt := eventually_norm_smoothedEulerState_sub_smoothedDampedState_lt
      (r := r) (T := T) hδ_pos hL hg_lip x₀ (ε := ε / 3) (by positivity)
    have hsqrt_0 : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto
    have hsqrt_tendsto : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hsqrt_0.mono_left
      nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun s hs ↦ Real.sqrt_pos.2 hs)
    filter_upwards [self_mem_nhdsWithin, hdisc, hsqrt_tendsto.eventually heuler_dt] with
      s hs_pos hs_d hs_e k hk
    have hδ_sq : δ ^ 2 ≤ δ := (by nlinarith)
    have hK_bd : (8 * C₁ * δ ^ 2 + 6 * C₁ * δ * T) * Real.exp (L * T ^ 2) ≤ K_δ * δ :=
      (mul_le_mul_of_nonneg_right (by nlinarith : 8 * C₁ * δ ^ 2 + 6 * C₁ * δ * T ≤
        (8 * C₁ + 6 * C₁ * T) * δ) (by positivity)).trans (by dsimp [K_δ]; linarith)
    have h1 :
        ‖(momGradState β s g x₀ k).1 - smoothedEulerPos r δ (Real.sqrt s) g x₀ k‖ < ε / 3 := by
      rw [norm_sub_rev]; have hd := hs_d k hk; dsimp [C₁] at hK_bd
      linarith [(le_div_iff₀ (by positivity : 0 < 9 * K_δ)).1 hδ_lt_eps]
    have h2 : ‖smoothedEulerPos r δ (Real.sqrt s) g x₀ k -
        smoothedDampedFlow r δ g x₀ ((k : ℝ) * Real.sqrt s)‖ < ε / 3 := by
      rw [smoothedEulerPos_def, smoothedDampedFlow_def, ← Prod.fst_sub]
      exact lt_of_le_of_lt (norm_fst_le (smoothedEulerState r δ (Real.sqrt s) g x₀ k -
        smoothedDampedState r δ g x₀ ((k : ℝ) * Real.sqrt s))) (hs_e k hk)
    have hle := le_csSup hbdd ⟨(k : ℝ) * Real.sqrt s, ⟨by positivity, hk⟩, rfl⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg (le_trans (norm_nonneg _) hle)] at hsSup_lt
    have htri1 := norm_add_le ((momGradState β s g x₀ k).1 - smoothedEulerPos r δ (Real.sqrt s) g x₀
      k) (smoothedEulerPos r δ (Real.sqrt s) g x₀ k - singularDampedFlow r g x₀ ((k : ℝ) * Real.sqrt
      s))
    have htri2 := norm_add_le (smoothedEulerPos r δ (Real.sqrt s) g x₀ k - smoothedDampedFlow r δ g
      x₀ ((k : ℝ) * Real.sqrt s)) (smoothedDampedFlow r δ g x₀ ((k : ℝ) * Real.sqrt s) -
      singularDampedFlow r g x₀ ((k : ℝ) * Real.sqrt s))
    simp only [sub_add_sub_cancel] at htri1 htri2; linarith
  filter_upwards [self_mem_nhdsWithin, hev] with s hs_pos hs
  have hh0 : 0 < Real.sqrt s := Real.sqrt_pos.2 hs_pos
  have hnn : 0 ≤ (Finset.Iic ⌊T / Real.sqrt s⌋₊).sup' Finset.nonempty_Iic
      fun k ↦ ‖(momGradState β s g x₀ k).1 - singularDampedFlow r g x₀ ((k : ℝ) * Real.sqrt s)‖ :=
    le_trans (norm_nonneg _) (Finset.le_sup'
      (fun k ↦ ‖(momGradState β s g x₀ k).1 - singularDampedFlow r g x₀ ((k : ℝ) * Real.sqrt s)‖)
      (Finset.mem_Iic.2 (Nat.zero_le _)))
  rw [Real.dist_0_eq_abs, abs_of_nonneg hnn]
  refine (Finset.sup'_lt_iff Finset.nonempty_Iic).2 fun k hk_mem ↦ hs k ?_
  exact (le_div_iff₀ hh0).1 ((Nat.cast_le.2 (Finset.mem_Iic.1 hk_mem)).trans
    (Nat.floor_le (by positivity)))

/-- **Uniform finite-horizon step-size scaling limit for generalized Nesterov acceleration.** -/
theorem tendsto_max_norm_dampedNesterovIter_sub_singularDampedFlow [CompleteSpace H] {r L T : ℝ} (hr
    : 0 < r) (hL : 0 ≤ L) (hT : 0 ≤ T) {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (x₀ : H) : Tendsto (fun s : ℝ ↦ (Finset.Iic ⌊T / Real.sqrt s⌋₊).sup' Finset.nonempty_Iic fun k ↦
    ‖dampedNesterovIter r s g x₀ k - singularDampedFlow r g x₀ ((k : ℝ) * Real.sqrt s)‖) (𝓝[>] (0 :
    ℝ)) (𝓝 0) := by
  obtain ⟨hβ, hdiff⟩ := dampedNesterov_beta_pert hr
  simpa only [dampedNesterovIter_def, dampedNesterovState_eq_momGradState] using
    momGrad_scaling_limit hβ hr hL hT (by positivity) zero_lt_one le_rfl hdiff hg_lip x₀

/-- **Uniform finite-horizon step-size scaling limit for the classical `θ_k` Nesterov scheme.** -/
theorem tendsto_max_norm_thetaNesterovIter_sub_singularDampedFlow [CompleteSpace H] {L T : ℝ} (hL :
    0 ≤ L) (hT : 0 ≤ T) {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H) :
    Tendsto (fun s : ℝ ↦ (Finset.Iic ⌊T / Real.sqrt s⌋₊).sup' Finset.nonempty_Iic fun k ↦
    ‖thetaNesterovIter s g x₀ k - singularDampedFlow 3 g x₀ ((k : ℝ) * Real.sqrt s)‖) (𝓝[>] (0 : ℝ))
    (𝓝 0) := by
  obtain ⟨hβ, hdiff⟩ := thetaNesterov_beta_pert
  simpa only [thetaNesterovIter_def, thetaNesterovState_eq_momGradState] using momGrad_scaling_limit
    hβ (by norm_num : (0 : ℝ) < 3) hL hT (by positivity) (by norm_num) (by norm_num) hdiff hg_lip x₀

end ScalingLimit

/-! ### 4. Forward-Euler Root-Locus Numerical Stability -/

section RootLocusStability

private lemma quad_complex_factorization_real {b c : ℝ} (hΔ : 4 * c ≤ b ^ 2) :
    let s := Real.sqrt (b ^ 2 - 4 * c); let r₁ := (b - s) / 2; let r₂ := (b + s) / 2
    0 ≤ s ∧ s ^ 2 = b ^ 2 - 4 * c ∧ r₁ * r₂ = c ∧ r₁ + r₂ = b ∧
      ∀ z : ℂ, z ^ 2 - (b : ℂ) * z + (c : ℂ) = 0 ↔ z = (r₁ : ℂ) ∨ z = (r₂ : ℂ) := by
  set s := Real.sqrt (b ^ 2 - 4 * c)
  have hs_sq : s ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt (by linarith)
  set r₁ : ℝ := (b - s) / 2; set r₂ : ℝ := (b + s) / 2
  have hprod : r₁ * r₂ = c := (by dsimp [r₁, r₂]; nlinarith [hs_sq])
  have hsum : r₁ + r₂ = b := (by dsimp [r₁, r₂]; ring)
  refine ⟨Real.sqrt_nonneg _, hs_sq, hprod, hsum, fun z ↦ ?_⟩
  rw [show z ^ 2 - (b : ℂ) * z + (c : ℂ) = (z - (r₁ : ℂ)) * (z - (r₂ : ℂ)) by
    rw [← hsum, ← hprod]; push_cast; ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma norm_sq_add_mul_I (x y : ℝ) : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 :=
    by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]; ring

private lemma quad_complex_factorization_conj {b c : ℝ} (hΔ : b ^ 2 < 4 * c) : 0 < c ∧ (∃ z₁ : ℂ, z₁
    ^ 2 - (b : ℂ) * z₁ + (c : ℂ) = 0 ∧ ‖z₁‖ ^ 2 = c) ∧ ∀ z : ℂ, z ^ 2 - (b : ℂ) * z + (c : ℂ) = 0 →
    ‖z‖ ^ 2 = c := by
  set s := Real.sqrt (4 * c - b ^ 2)
  have hs_sq : s ^ 2 = 4 * c - b ^ 2 := Real.sq_sqrt (by linarith)
  set z₁ : ℂ := ((b / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I
  set z₂ : ℂ := ((b / 2 : ℝ) : ℂ) + ((-s / 2 : ℝ) : ℂ) * Complex.I
  have hfac : ∀ z : ℂ, z ^ 2 - (b : ℂ) * z + (c : ℂ) = (z - z₁) * (z - z₂) := fun z ↦ by
    rw [show (z - z₁) * (z - z₂) = (z - ((b / 2 : ℝ) : ℂ)) ^ 2 -
        ((s / 2 : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 by dsimp [z₁, z₂]; push_cast; ring,
      Complex.I_sq, show (c : ℂ) = (((b ^ 2 + s ^ 2) / 4 : ℝ) : ℂ) by congr 1; linarith [hs_sq]]
    push_cast; ring
  have hnorm1 : ‖z₁‖ ^ 2 = c := (by dsimp [z₁]; rw [norm_sq_add_mul_I]; linarith [hs_sq])
  have hnorm2 : ‖z₂‖ ^ 2 = c := (by dsimp [z₂]; rw [norm_sq_add_mul_I]; linarith [hs_sq])
  refine ⟨by nlinarith [sq_nonneg b], ⟨z₁, by rw [hfac]; simp, hnorm1⟩, fun z hz ↦ ?_⟩
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz; rcases hz with rfl | rfl <;> assumption

private lemma quad_complex_roots_lt_one_iff (b c : ℝ) : (∀ z : ℂ, z ^ 2 - (b : ℂ) * z + (c : ℂ) = 0
    → ‖z‖ < 1) ↔ |c| < 1 ∧ |b| < 1 + c := by
  rcases le_or_gt (4 * c) (b ^ 2) with hΔ | hΔ
  · obtain ⟨hs_nn, hs_sq, hprod, hsum, hfac⟩ := quad_complex_factorization_real hΔ
    set s := Real.sqrt (b ^ 2 - 4 * c); set r₁ : ℝ := (b - s) / 2; set r₂ : ℝ := (b + s) / 2
    rw [show (∀ z : ℂ, z ^ 2 - (b : ℂ) * z + (c : ℂ) = 0 → ‖z‖ < 1) ↔ |r₁| < 1 ∧ |r₂| < 1 from
      ⟨fun h ↦ ⟨by simpa [Complex.norm_real] using h r₁ ((hfac r₁).2 (Or.inl rfl)),
        by simpa [Complex.norm_real] using h r₂ ((hfac r₂).2 (Or.inr rfl))⟩,
      fun ⟨h1, h2⟩ z hz ↦ by rcases (hfac z).1 hz with rfl | rfl <;> simpa [Complex.norm_real]⟩]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hc, hb⟩ ↦ ?_⟩
    · have ha1 := abs_lt.1 h1; have ha2 := abs_lt.1 h2
      refine ⟨by rw [← hprod, abs_mul]; nlinarith [abs_nonneg r₁, abs_nonneg r₂],
        abs_lt.2 ⟨by nlinarith [mul_pos (by linarith : 0 < 1 + r₁) (by linarith : 0 < 1 + r₂)],
          by nlinarith [mul_pos (by linarith : 0 < 1 - r₁) (by linarith : 0 < 1 - r₂)]⟩⟩
    · have hb_pair := abs_lt.1 hb; have hc_pair := abs_lt.1 hc
      have hsq_lt : s ^ 2 < (2 - |b|) ^ 2 := by
        rcases le_or_gt 0 b with hb0 | hb0
        · rw [abs_of_nonneg hb0]; nlinarith [hs_sq, hb_pair.1, hb_pair.2]
        · rw [abs_of_neg hb0]; nlinarith [hs_sq, hb_pair.1, hb_pair.2]
      have hsr := Real.sqrt_lt_sqrt (sq_nonneg s) hsq_lt
      rw [Real.sqrt_sq hs_nn, Real.sqrt_sq (by linarith [hc_pair.2] : 0 ≤ 2 - |b|)] at hsr
      have habs1 := neg_abs_le b; have habs2 := le_abs_self b
      exact ⟨abs_lt.2 ⟨by dsimp [r₁]; linarith, by dsimp [r₁]; linarith⟩,
        abs_lt.2 ⟨by dsimp [r₂]; linarith, by dsimp [r₂]; linarith⟩⟩
  · obtain ⟨hc_pos, ⟨z₁, hz₁_root, hz₁_norm⟩, hnorm_all⟩ := quad_complex_factorization_conj hΔ
    refine ⟨fun h ↦ ?_, fun ⟨hc, _⟩ z hz ↦
      by nlinarith [hnorm_all z hz, (abs_lt.1 hc).2, norm_nonneg z]⟩
    have hc_lt1 : c < 1 := (by nlinarith [h z₁ hz₁_root, hz₁_norm, norm_nonneg z₁])
    have hsq : |b| ^ 2 < (1 + c) ^ 2 := (by rw [sq_abs]; nlinarith [sq_nonneg (1 - c)])
    exact ⟨abs_lt.2 ⟨by linarith, hc_lt1⟩, by nlinarith [abs_nonneg b]⟩

private lemma quad_complex_roots_le_one_iff (b c : ℝ) : (∀ z : ℂ, z ^ 2 - (b : ℂ) * z + (c : ℂ) = 0
    → ‖z‖ ≤ 1) ↔ |c| ≤ 1 ∧ |b| ≤ 1 + c := by
  rcases le_or_gt (4 * c) (b ^ 2) with hΔ | hΔ
  · obtain ⟨hs_nn, hs_sq, hprod, hsum, hfac⟩ := quad_complex_factorization_real hΔ
    set s := Real.sqrt (b ^ 2 - 4 * c); set r₁ : ℝ := (b - s) / 2; set r₂ : ℝ := (b + s) / 2
    rw [show (∀ z : ℂ, z ^ 2 - (b : ℂ) * z + (c : ℂ) = 0 → ‖z‖ ≤ 1) ↔ |r₁| ≤ 1 ∧ |r₂| ≤ 1 from
      ⟨fun h ↦ ⟨by simpa [Complex.norm_real] using h r₁ ((hfac r₁).2 (Or.inl rfl)),
        by simpa [Complex.norm_real] using h r₂ ((hfac r₂).2 (Or.inr rfl))⟩,
      fun ⟨h1, h2⟩ z hz ↦ by rcases (hfac z).1 hz with rfl | rfl <;> simpa [Complex.norm_real]⟩]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hc, hb⟩ ↦ ?_⟩
    · have ha1 := abs_le.1 h1; have ha2 := abs_le.1 h2
      refine ⟨by rw [← hprod, abs_mul]; nlinarith [abs_nonneg r₁, abs_nonneg r₂],
        abs_le.2 ⟨by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + r₁) (by linarith : 0 ≤ 1 + r₂)],
          by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - r₁) (by linarith : 0 ≤ 1 - r₂)]⟩⟩
    · have hb_pair := abs_le.1 hb; have hc_pair := abs_le.1 hc
      have hsq_le : s ^ 2 ≤ (2 - |b|) ^ 2 := by
        rcases le_or_gt 0 b with hb0 | hb0
        · rw [abs_of_nonneg hb0]; nlinarith [hs_sq, hb_pair.1, hb_pair.2]
        · rw [abs_of_neg hb0]; nlinarith [hs_sq, hb_pair.1, hb_pair.2]
      have hs_le : s ≤ 2 - |b| := (Real.sqrt_sq hs_nn).symm.trans_le
        ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by linarith [hc_pair.2])))
      have habs1 := neg_abs_le b; have habs2 := le_abs_self b
      exact ⟨abs_le.2 ⟨by dsimp [r₁]; linarith, by dsimp [r₁]; linarith⟩,
        abs_le.2 ⟨by dsimp [r₂]; linarith, by dsimp [r₂]; linarith⟩⟩
  · obtain ⟨hc_pos, ⟨z₁, hz₁_root, hz₁_norm⟩, hnorm_all⟩ := quad_complex_factorization_conj hΔ
    refine ⟨fun h ↦ ?_, fun ⟨hc, _⟩ z hz ↦
      by nlinarith [hnorm_all z hz, (abs_le.1 hc).2, norm_nonneg z]⟩
    have hc_le1 : c ≤ 1 := (by nlinarith [h z₁ hz₁_root, hz₁_norm, norm_nonneg z₁])
    have hsq : |b| ^ 2 ≤ (1 + c) ^ 2 := (by rw [sq_abs]; nlinarith [sq_nonneg (1 - c)])
    exact ⟨abs_le.2 ⟨by linarith, hc_le1⟩, by nlinarith [abs_nonneg b]⟩

/-- Quadratic characteristic polynomial `z^2 - (2 - Δt^2 * eig - damp) * z + (1 - damp)`. -/
def eulerCharPoly (Δt damp eig : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 - ((2 - Δt ^ 2 * eig - damp : ℝ) : ℂ) * z + ((1 - damp : ℝ) : ℂ)

/-- Defining formula for `Optimization.eulerCharPoly`. -/
theorem eulerCharPoly_def (Δt damp eig : ℝ) (z : ℂ) : eulerCharPoly Δt damp eig z = z ^ 2 - ((2 - Δt
    ^ 2 * eig - damp : ℝ) : ℂ) * z + ((1 - damp : ℝ) : ℂ) := rfl

/-- Constant term evaluation `eulerCharPoly Δt damp eig 0 = (1 - damp : ℂ)`. -/
@[simp] theorem eulerCharPoly_zero (Δt damp eig : ℝ) : eulerCharPoly Δt damp eig 0 = ((1 - damp : ℝ)
    : ℂ) := by simp [eulerCharPoly_def]

/-- Exact open-unit-disk Schur–Jury root-locus stability criterion. -/
theorem norm_root_eulerCharPoly_lt_one_iff {Δt damp eig : ℝ} : (∀ z : ℂ, eulerCharPoly Δt damp eig z
    = 0 → ‖z‖ < 1) ↔ 0 < damp ∧ 0 < Δt ^ 2 * eig ∧ Δt ^ 2 * eig < 4 - 2 * damp := by
  simp only [eulerCharPoly_def]; rw [quad_complex_roots_lt_one_iff, abs_lt, abs_lt]
  exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩

/-- Exact closed-unit-disk Schur–Jury root-locus stability criterion. -/
theorem norm_root_eulerCharPoly_le_one_iff {Δt damp eig : ℝ} : (∀ z : ℂ, eulerCharPoly Δt damp eig z
    = 0 → ‖z‖ ≤ 1) ↔ 0 ≤ damp ∧ 0 ≤ Δt ^ 2 * eig ∧ Δt ^ 2 * eig ≤ 4 - 2 * damp := by
  simp only [eulerCharPoly_def]; rw [quad_complex_roots_le_one_iff, abs_le, abs_le]
  exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩

/-- Asymptotic root-locus stability below the `2 / √L` step-size threshold. -/
theorem norm_root_eulerCharPoly_lt_one_of_lt_two_div_sqrt {Δt damp eig L : ℝ} (hL : 0 < L) (hΔt_pos
    : 0 < Δt) (hΔt : Δt < 2 / Real.sqrt L) (hdamp_pos : 0 < damp) (hdamp : damp < 2 - Δt ^ 2 * L /
    2) (heig : eig ∈ Ioc 0 L) : ∀ z : ℂ, eulerCharPoly Δt damp eig z = 0 → ‖z‖ < 1 := by
  rw [norm_root_eulerCharPoly_lt_one_iff]
  have h1 : (Δt * Real.sqrt L) ^ 2 < 2 ^ 2 :=
    pow_lt_pow_left₀ ((lt_div_iff₀ (Real.sqrt_pos.2 hL)).1 hΔt) (by positivity) (by norm_num)
  rw [mul_pow, Real.sq_sqrt hL.le] at h1
  exact ⟨hdamp_pos, mul_pos (sq_pos_of_pos hΔt_pos) heig.1,
    by linarith [mul_le_mul_of_nonneg_left heig.2 (sq_nonneg Δt)]⟩

/-- Root-locus numerical instability above the `2 / √L` step-size threshold. -/
theorem exists_root_eulerCharPoly_gt_one_of_two_div_sqrt_lt {Δt damp L : ℝ} (hL : 0 < L) (hΔt : 2 /
    Real.sqrt L < Δt) (hdamp_nn : 0 ≤ damp) : ∃ r : ℝ, r < -1 ∧ eulerCharPoly Δt damp L (r : ℂ) = 0
    ∧ 1 < ‖(r : ℂ)‖ := by
  have h2_lt : 2 < Δt * Real.sqrt L := (div_lt_iff₀ (Real.sqrt_pos.2 hL)).1 hΔt
  have hsq : 2 ^ 2 < (Δt * Real.sqrt L) ^ 2 := pow_lt_pow_left₀ h2_lt (by positivity) (by norm_num)
  rw [mul_pow, Real.sq_sqrt hL.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
  set b : ℝ := 2 - Δt ^ 2 * L - damp; set c : ℝ := 1 - damp
  have hdisc_gt : (b + 2) ^ 2 < b ^ 2 - 4 * c := (by dsimp [b, c]; linarith)
  set s := Real.sqrt (b ^ 2 - 4 * c); set r : ℝ := (b - s) / 2
  have hs_sq : s ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt (le_trans (sq_nonneg _) hdisc_gt.le)
  have hs_gt : |b + 2| < s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc_gt
  have hr_lt : r < -1 := (by dsimp [r]; linarith [le_abs_self (b + 2)]); refine ⟨r, hr_lt, ?_, ?_⟩
  · rw [eulerCharPoly_def]
    have hcast : ((r ^ 2 - b * r + c : ℝ) : ℂ) = 0 := by
      rw [show r ^ 2 - b * r + c = 0 by dsimp [r]; nlinarith [hs_sq], Complex.ofReal_zero]
    push_cast at hcast; exact hcast
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith

/-- One-step amplification multiplier `1 - Δt * eig` of forward-Euler gradient descent. -/
def gradEulerMultiplier (Δt eig : ℝ) : ℝ := 1 - Δt * eig

/-- Defining formula for `Optimization.gradEulerMultiplier`. -/
theorem gradEulerMultiplier_def (Δt eig : ℝ) : gradEulerMultiplier Δt eig = 1 - Δt * eig := rfl

/-- Zero-eigenvalue multiplier `gradEulerMultiplier Δt 0 = 1`. -/
@[simp] theorem gradEulerMultiplier_zero_right (Δt : ℝ) : gradEulerMultiplier Δt 0 = 1 := by
  simp [gradEulerMultiplier_def]

/-- Worst-case stability threshold for vanilla gradient-flow forward Euler: `Δt ≤ 2 / L`. -/
theorem abs_gradEulerMultiplier_le_one_iff {Δt L : ℝ} (hΔt : 0 < Δt) (hL : 0 < L) : (∀ eig ∈ Icc 0
    L, |gradEulerMultiplier Δt eig| ≤ 1) ↔ Δt ≤ 2 / L := by
  refine ⟨fun h ↦ (le_div_iff₀ hL).2 ?_, fun h eig heig ↦ ?_⟩
  · have htop := abs_le.1 (h L ⟨hL.le, le_rfl⟩); rw [gradEulerMultiplier_def] at htop; linarith
  · rw [gradEulerMultiplier_def, abs_le]
    have hp := (mul_le_mul_of_nonneg_left heig.2 hΔt.le).trans ((le_div_iff₀ hL).1 h)
    exact ⟨by linarith [mul_nonneg hΔt.le heig.1], by linarith [mul_nonneg hΔt.le heig.1]⟩

/-- Strict separation of maximum stable Euler step sizes for `1 < L`: `2 / L < 2 / √L`. -/
theorem two_div_lt_two_div_sqrt {L : ℝ} (hL : 1 < L) : 2 / L < 2 / Real.sqrt L := by
  have hL_pos : 0 < L := (by positivity)
  have h1 : 1 < Real.sqrt L := (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hL)
  exact div_lt_div_of_pos_left (by positivity) (Real.sqrt_pos.2 hL_pos)
    (by nlinarith [Real.mul_self_sqrt hL_pos.le])

/-- Concrete non-vacuity witness on any nontrivial complete real normed space `H`. -/
theorem exists_nontrivial_dampedNesterovIter_scaling_limit {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] [Nontrivial H] : ∃ (g : H → H) (x₀ : H), (∀ x y : H, ‖g x -
    g y‖ ≤ 0 * ‖x - y‖) ∧ dampedNesterovIter 3 1 g x₀ 1 ≠ x₀ ∧ Tendsto (fun s : ℝ ↦ (Finset.Iic ⌊(2
    : ℝ) / Real.sqrt s⌋₊).sup' Finset.nonempty_Iic fun k ↦ ‖dampedNesterovIter 3 s g x₀ k -
    singularDampedFlow 3 g x₀ ((k : ℝ) * Real.sqrt s)‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  exact ⟨fun _ ↦ v₀, 0, fun _ _ ↦ by simp, by simp [dampedNesterovIter_def, hv₀],
    tendsto_max_norm_dampedNesterovIter_sub_singularDampedFlow (by norm_num) le_rfl (by norm_num)
      (fun _ _ ↦ by simp) 0⟩

end RootLocusStability

end Optimization

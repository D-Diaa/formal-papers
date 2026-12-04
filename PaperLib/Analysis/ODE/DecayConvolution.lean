module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Decay Convolution Estimates and Abstract Serrin Periodic-Limit Convergence

This module provides reusable analytic decay estimates for time-convolution integrals and an
abstract Serrin periodic-limit convergence theorem on complete metric spaces:

1. **Elementary power–exponential decay and half-interval integral bounds**:
   - `ODE.exists_rpow_mul_exp_neg_le_one_add_rpow_neg`: for `γ ≥ 0`, `c > 0`, `A > 0`, there exists
     `C > 0` such that `a ^ γ * exp (-c * a * t) ≤ C * (1 + t) ^ (-γ)` for all `a ∈ (0, A]` and
     `t ≥ 0` (low-frequency heat/dissipative semigroup decay).
   - `ODE.integral_one_add_rpow_neg_le`: for `α < 1` and `t ≥ 0`,
     `∫ τ in (0 : ℝ)..t, (1 + τ) ^ (-α) ≤ (1 - α)⁻¹ * (1 + t) ^ (1 - α)`.
   - `ODE.integral_one_add_rpow_neg_le_of_one_lt`: for `α > 1` and `t ≥ 0`,
     `∫ τ in (0 : ℝ)..t, (1 + τ) ^ (-α) ≤ (α - 1)⁻¹`.
2. **Polynomial–polynomial convolution decay**:
   - `ODE.exists_integral_one_add_rpow_neg_mul_le_of_lt_one`: for `α < 1`, `β < 1`, there exists
     `C > 0` such that for all `t ≥ 0`,
     `∫ τ in (0 : ℝ)..t, (1 + τ) ^ (-α) * (1 + t - τ) ^ (-β) ≤ C * (1 + t) ^ (1 - α - β)`.
   - `ODE.exists_integral_one_add_rpow_neg_mul_le_of_one_lt_left` and
     `ODE.exists_integral_one_add_rpow_neg_mul_le_of_one_lt_right`: for `α > 1`, `β ≥ 0` (and
     symmetrically `α ≥ 0`, `β > 1`), there exists `C > 0` such that for all `t ≥ 0`,
     `∫ τ in (0 : ℝ)..t, (1 + τ) ^ (-α) * (1 + t - τ) ^ (-β) ≤ C * (1 + t) ^ (-min α β)`.
3. **Exponential–polynomial convolution decay**:
   - `ODE.exists_integral_exp_neg_mul_one_add_rpow_neg_le`: for `lam > 0`, `γ ≥ 0`, there exists
     `C > 0` such that for all `t ≥ 0`,
     `∫ τ in (0 : ℝ)..t, exp (-lam * τ) * (1 + t - τ) ^ (-γ) ≤ C * (1 + t) ^ (-γ)`.
4. **Abstract Serrin periodic-limit convergence and autonomous stationarity**:
   - `ODE.cauchySeq_of_dist_add_mul_le_rpow_neg`: on a metric space `X`, if a trajectory
     `f : ℝ → X` satisfies `dist (f (t + k * T)) (f t) ≤ C * (1 + t) ^ (-γ)` for all `t ≥ 0` and
     `k : ℕ` (`T > 0`, `γ > 0`), then `n ↦ f (n * T)` is Cauchy.
   - `ODE.exists_tendsto_periodic_limit_of_decay`: on a complete metric space `X`, the sequence
     `n ↦ f (n * T)` converges to a limit `x∞`, and any global trajectory `fT : ℝ → X` starting at
     `fT 0 = x∞` that satisfies the stability comparison
     `dist (fT t) (f (t + n * T)) ≤ C₁ * dist (fT 0) (f (n * T))` for `t ≥ 0` is `T`-periodic
     on `[0, ∞)` (`ODE.periodic_on_nonneg_of_stability_tendsto`) and globally on `ℝ` if `fT` is
     `T`-periodic whenever `fT T = fT 0` (`ODE.periodic_of_stability_tendsto`).
   - `ODE.eq_const_of_autonomous_shift_stability`: if moreover every time-shift satisfies the
     asymptotic decay estimate (autonomous invariance), then `fT` is constant (stationary).
   - `ODE.eq_of_periodic_of_decay`: uniqueness of `T`-periodic trajectories under decaying
     stability.
5. **Nontrivial positive and negative witnesses** on `ℝ` via the damped linear ODE.

## Main declarations

* `ODE.exists_rpow_mul_exp_neg_le_one_add_rpow_neg`
* `ODE.integral_one_add_rpow_neg_le`, `ODE.integral_one_add_rpow_neg_le_of_one_lt`,
  `ODE.integral_one_add_rpow_neg_half_le`
* `ODE.exists_integral_one_add_rpow_neg_mul_le_of_lt_one`,
  `ODE.exists_integral_one_add_rpow_neg_mul_le_of_one_lt_left`,
  `ODE.exists_integral_one_add_rpow_neg_mul_le_of_one_lt_right`
* `ODE.exists_integral_exp_neg_mul_one_add_rpow_neg_le`
* `ODE.cauchySeq_of_dist_add_mul_le_rpow_neg`,
  `ODE.exists_tendsto_periodic_limit_of_decay`,
  `ODE.periodic_on_nonneg_of_stability_tendsto`,
  `ODE.periodic_of_stability_tendsto`,
  `ODE.eq_const_of_autonomous_shift_stability`,
  `ODE.eq_of_periodic_of_decay`
* `ODE.exists_serrin_periodic_witness`, `ODE.exists_non_periodic_without_decay_witness`
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace ODE

/-! ### 1. Low-Frequency Exponential–Power Decay and Elementary Integral Bounds -/

private lemma rpow_mul_exp_neg_le_const {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x → x ^ γ * exp (-x) ≤ K := by
  by_cases hγ0 : γ = 0
  · subst hγ0
    refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    rw [rpow_zero, one_mul]
    exact exp_le_one_iff.2 (by linarith)
  · have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
    set n : ℕ := ⌈γ⌉₊
    have hn : γ ≤ (n : ℝ) := Nat.le_ceil γ
    refine ⟨max 1 (n.factorial : ℝ), lt_max_of_lt_left zero_lt_one, fun x hx ↦ ?_⟩
    by_cases hx1 : x ≤ 1
    · have hpow : x ^ γ ≤ 1 := rpow_le_one hx hx1 hγ
      have hexp : exp (-x) ≤ 1 := exp_le_one_iff.2 (by linarith)
      exact (mul_le_mul hpow hexp (exp_nonneg _) zero_le_one).trans
        (by rw [mul_one]; exact le_max_left (1 : ℝ) (n.factorial : ℝ))
    · push Not at hx1
      have hpow : x ^ γ ≤ x ^ n := by
        rw [← rpow_natCast x n]
        exact rpow_le_rpow_of_exponent_le hx1.le hn
      have hexp : x ^ n / (n.factorial : ℝ) ≤ exp x := Real.pow_div_factorial_le_exp x hx n
      have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
      have hxn : x ^ n * exp (-x) ≤ (n.factorial : ℝ) := by
        rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos x)]
        have := (div_le_iff₀ hfac).1 hexp
        linarith
      exact (mul_le_mul_of_nonneg_right hpow (exp_nonneg _)).trans
        (hxn.trans (le_max_right (1 : ℝ) (n.factorial : ℝ)))

/-- **Low-frequency dissipative decay**: for `γ ≥ 0`, `c > 0`, and `A > 0`, there exists `C > 0`
such that `a ^ γ * exp (-c * a * t) ≤ C * (1 + t) ^ (-γ)` for all `a ∈ (0, A]` and `t ≥ 0`. -/
theorem exists_rpow_mul_exp_neg_le_one_add_rpow_neg {γ c A : ℝ} (hγ : 0 ≤ γ) (hc : 0 < c)
    (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a t : ℝ}, 0 < a → a ≤ A → 0 ≤ t →
      a ^ γ * exp (-c * a * t) ≤ C * (1 + t) ^ (-γ) := by
  obtain ⟨K, hK, hKbound⟩ := rpow_mul_exp_neg_le_const hγ
  set C : ℝ := max (A ^ γ * (2 : ℝ) ^ γ) ((2 : ℝ) ^ γ * K * c ^ (-γ))
  have hC : 0 < C := lt_max_of_lt_left (mul_pos (rpow_pos_of_pos hA γ) (rpow_pos_of_pos two_pos γ))
  refine ⟨C, hC, fun {a t} ha haA ht ↦ ?_⟩
  have h1t : 0 < 1 + t := by linarith
  by_cases ht1 : t ≤ 1
  · have h1t2 : 1 + t ≤ 2 := by linarith
    have hpow : (2 : ℝ) ^ (-γ) ≤ (1 + t) ^ (-γ) :=
      rpow_le_rpow_of_nonpos h1t h1t2 (neg_nonpos.2 hγ)
    have haγ : a ^ γ ≤ A ^ γ := rpow_le_rpow ha.le haA hγ
    have hexp : exp (-c * a * t) ≤ 1 := by
      have hnonneg : 0 ≤ c * a * t := by positivity
      exact exp_le_one_iff.2 (by linarith)
    calc a ^ γ * exp (-c * a * t)
        ≤ A ^ γ * 1 := mul_le_mul haγ hexp (exp_nonneg _) (rpow_nonneg hA.le γ)
      _ = (A ^ γ * (2 : ℝ) ^ γ) * (2 : ℝ) ^ (-γ) := by
          rw [mul_one, mul_assoc, ← rpow_add two_pos, add_neg_cancel, rpow_zero, mul_one]
      _ ≤ C * (1 + t) ^ (-γ) :=
          mul_le_mul (le_max_left _ _) hpow (rpow_nonneg zero_le_two _) hC.le
  · push Not at ht1
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    have h1t_le : 1 + t ≤ 2 * t := by linarith
    have hpow_t : (2 * t) ^ (-γ) ≤ (1 + t) ^ (-γ) :=
      rpow_le_rpow_of_nonpos h1t h1t_le (neg_nonpos.2 hγ)
    have hx := hKbound (c * a * t) (by positivity)
    have hcat : (c * a * t) ^ γ * exp (-c * a * t) ≤ K := by
      simpa [neg_mul] using hx
    have hsplit : (c * a * t) ^ γ = c ^ γ * a ^ γ * t ^ γ := by
      rw [mul_rpow (mul_nonneg hc.le ha.le) ht, mul_rpow hc.le ha.le]
    rw [hsplit] at hcat
    have hcγ : 0 < c ^ γ := rpow_pos_of_pos hc γ
    have htγ : 0 < t ^ γ := rpow_pos_of_pos ht_pos γ
    have hstep : a ^ γ * exp (-c * a * t) ≤ K * c ^ (-γ) * t ^ (-γ) := by
      rw [rpow_neg hc.le, rpow_neg ht]
      have h1 : (c ^ γ * t ^ γ) * (a ^ γ * exp (-c * a * t)) ≤ K := by linarith
      have h2 := (le_div_iff₀' (mul_pos hcγ htγ)).2 h1
      simpa [div_eq_mul_inv, mul_inv, mul_assoc, mul_left_comm, mul_comm] using h2
    calc a ^ γ * exp (-c * a * t)
        ≤ K * c ^ (-γ) * t ^ (-γ) := hstep
      _ = ((2 : ℝ) ^ γ * K * c ^ (-γ)) * ((2 : ℝ) ^ (-γ) * t ^ (-γ)) := by
          have h2 : (2 : ℝ) ^ γ * (2 : ℝ) ^ (-γ) = 1 := by
            rw [← rpow_add two_pos, add_neg_cancel, rpow_zero]
          calc K * c ^ (-γ) * t ^ (-γ)
              = 1 * (K * c ^ (-γ) * t ^ (-γ)) := (one_mul _).symm
            _ = ((2 : ℝ) ^ γ * (2 : ℝ) ^ (-γ)) * (K * c ^ (-γ) * t ^ (-γ)) := by rw [h2]
            _ = ((2 : ℝ) ^ γ * K * c ^ (-γ)) * ((2 : ℝ) ^ (-γ) * t ^ (-γ)) := by ring
      _ = ((2 : ℝ) ^ γ * K * c ^ (-γ)) * (2 * t) ^ (-γ) := by
          rw [mul_rpow zero_le_two ht]
      _ ≤ C * (1 + t) ^ (-γ) :=
          mul_le_mul (le_max_right _ _) hpow_t (rpow_nonneg (by positivity) _) hC.le

private lemma integral_one_add_rpow_eq {α t : ℝ} (hα : α ≠ 1) (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, (1 + τ) ^ (-α) = ((1 + t) ^ (1 - α) - 1) / (1 - α) := by
  have hsub : ∫ τ in (0 : ℝ)..t, (1 + τ) ^ (-α) =
      ∫ u in (1 : ℝ)..(1 + t), u ^ (-α) := by
    simpa [add_zero, add_comm] using
      intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u ^ (-α)) (1 : ℝ) (a := (0 : ℝ)) (b := t)
  rw [hsub]
  have h0not : (0 : ℝ) ∉ uIcc (1 : ℝ) (1 + t) := by
    rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ 1 + t), mem_Icc]
    intro h; linarith
  have hne : -α ≠ -1 := fun h ↦ hα (by linarith)
  rw [integral_rpow (Or.inr ⟨hne, h0not⟩)]
  have hexp : -α + 1 = 1 - α := by ring
  rw [hexp, one_rpow]

/-- Exact upper bound for `∫₀ᵗ (1 + τ)^{-α} dτ` when `α < 1`. -/
theorem integral_one_add_rpow_neg_le {α t : ℝ} (hα : α < 1) (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, (1 + τ) ^ (-α) ≤ (1 - α)⁻¹ * (1 + t) ^ (1 - α) := by
  rw [integral_one_add_rpow_eq hα.ne ht, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 (sub_pos.2 hα).le)

/-- Half-interval integral bound: for `α < 1` and `t ≥ 0`,
`∫₀^{t/2} (1 + τ)^{-α} dτ ≤ (1 - α)⁻¹ * (1 + t)^{1 - α}`. -/
theorem integral_one_add_rpow_neg_half_le {α t : ℝ} (hα : α < 1) (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..(t / 2), (1 + τ) ^ (-α) ≤ (1 - α)⁻¹ * (1 + t) ^ (1 - α) := by
  have h1 := integral_one_add_rpow_neg_le hα (div_nonneg ht zero_le_two)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sub_pos.2 hα).le))
  exact rpow_le_rpow (by linarith) (by linarith) (sub_pos.2 hα).le

/-- Exact uniform upper bound for `∫₀ᵗ (1 + τ)^{-α} dτ` when `α > 1`. -/
theorem integral_one_add_rpow_neg_le_of_one_lt {α t : ℝ} (hα : 1 < α) (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, (1 + τ) ^ (-α) ≤ (α - 1)⁻¹ := by
  rw [integral_one_add_rpow_eq hα.ne' ht]
  have hpos : 0 < α - 1 := sub_pos.2 hα
  have hpow : 0 ≤ (1 + t) ^ (1 - α) := rpow_nonneg (by linarith) _
  calc ((1 + t) ^ (1 - α) - 1) / (1 - α)
      = (1 - (1 + t) ^ (1 - α)) * (α - 1)⁻¹ := by
        rw [← div_eq_mul_inv, ← neg_div_neg_eq]; congr 1 <;> ring
    _ ≤ 1 * (α - 1)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hpos.le)
    _ = (α - 1)⁻¹ := one_mul _

/-! ### 2. Polynomial–Polynomial Convolution Decay Estimates -/

private lemma half_mem_uIcc {t : ℝ} (ht : 0 ≤ t) : t / 2 ∈ uIcc (0 : ℝ) t := by
  rw [uIcc_of_le ht]
  exact ⟨by linarith, by linarith⟩

private lemma continuousOn_one_add_rpow_mul {α β t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun τ : ℝ ↦ (1 + τ) ^ (-α) * (1 + t - τ) ^ (-β)) (uIcc 0 t) := by
  rw [uIcc_of_le ht]
  refine ContinuousOn.mul ?_ ?_
  · exact (continuousOn_const.add continuousOn_id).rpow_const fun τ hτ ↦
      Or.inl (ne_of_gt (by dsimp; linarith [hτ.1]))
  · exact (continuousOn_const.sub continuousOn_id).rpow_const fun τ hτ ↦
      Or.inl (ne_of_gt (by dsimp; linarith [hτ.2]))

private lemma integral_conv_split_half {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (uIcc 0 t)) :
    ∫ τ in (0 : ℝ)..t, f τ =
      (∫ τ in (0 : ℝ)..(t / 2), f τ) + ∫ τ in (t / 2)..t, f τ := by
  have h1 : IntervalIntegrable f volume 0 (t / 2) :=
    (hf.mono (uIcc_subset_uIcc_left (half_mem_uIcc ht))).intervalIntegrable
  have h2 : IntervalIntegrable f volume (t / 2) t :=
    (hf.mono (uIcc_subset_uIcc_right (half_mem_uIcc ht))).intervalIntegrable
  exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm

private lemma integral_one_add_rpow_symm {α β t : ℝ} :
    ∫ τ in (t / 2)..t, (1 + τ) ^ (-α) * (1 + t - τ) ^ (-β) =
      ∫ s in (0 : ℝ)..(t / 2), (1 + t - s) ^ (-α) * (1 + s) ^ (-β) := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun s : ℝ ↦ (1 + t - s) ^ (-α) * (1 + s) ^ (-β)) t (a := (t / 2)) (b := t)
  simp only [sub_self, show t - t / 2 = t / 2 by ring] at h
  have heq : ∀ x : ℝ, (1 + t - (t - x)) ^ (-α) * (1 + (t - x)) ^ (-β) =
      (1 + x) ^ (-α) * (1 + t - x) ^ (-β) := fun x ↦ by
    congr 1 <;> congr 1 <;> ring
  simp_rw [heq] at h
  exact h

private lemma one_add_sub_ge_half {t τ : ℝ} (hτ : τ ≤ t / 2) :
    (1 + t) / 2 ≤ 1 + t - τ := by linarith

private lemma one_add_rpow_neg_le_on_half {γ t τ : ℝ} (ht : 0 ≤ t) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ t / 2) :
    (1 + t - τ) ^ (-γ) ≤ max 1 ((2 : ℝ) ^ γ) * (1 + t) ^ (-γ) := by
  have hpos1 : 0 < (1 + t) / 2 := by linarith
  have hpos2 : 0 < 1 + t - τ := by linarith
  have hpos3 : 0 < 1 + t := by linarith
  rcases le_total 0 γ with hγ | hγ
  · have hle : (1 + t - τ) ^ (-γ) ≤ ((1 + t) / 2) ^ (-γ) :=
      rpow_le_rpow_of_nonpos hpos1 (one_add_sub_ge_half hτ) (neg_nonpos.2 hγ)
    have hdiv : ((1 + t) / 2) ^ (-γ) = (2 : ℝ) ^ γ * (1 + t) ^ (-γ) := by
      rw [div_rpow hpos3.le zero_le_two, rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
    rw [hdiv] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hpos3.le _))
  · have hle : (1 + t - τ) ^ (-γ) ≤ (1 + t) ^ (-γ) :=
      rpow_le_rpow hpos2.le (by linarith) (neg_nonneg.2 hγ)
    exact hle.trans (le_mul_of_one_le_left (rpow_nonneg hpos3.le _) (le_max_left 1 ((2 : ℝ) ^ γ)))

/-- **Polynomial–polynomial convolution decay (both exponents `< 1`)**: for `α < 1` and `β < 1`,
there exists `C > 0` such that for all `t ≥ 0`,
`∫₀ᵗ (1 + τ)^{-α} (1 + t - τ)^{-β} dτ ≤ C (1 + t)^{1 - α - β}`. -/
theorem exists_integral_one_add_rpow_neg_mul_le_of_lt_one {α β : ℝ} (hα : α < 1) (hβ : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ∫ τ in (0 : ℝ)..t, (1 + τ) ^ (-α) * (1 + t - τ) ^ (-β) ≤ C * (1 + t) ^ (1 - α - β) := by
  set Mβ : ℝ := max 1 ((2 : ℝ) ^ β)
  set Mα : ℝ := max 1 ((2 : ℝ) ^ α)
  set C : ℝ := Mβ * (1 - α)⁻¹ + Mα * (1 - β)⁻¹
  have hMβ : 0 < Mβ := lt_max_of_lt_left zero_lt_one
  have hMα : 0 < Mα := lt_max_of_lt_left zero_lt_one
  have hC : 0 < C := add_pos (mul_pos hMβ (inv_pos.2 (sub_pos.2 hα)))
    (mul_pos hMα (inv_pos.2 (sub_pos.2 hβ)))
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have ht2 : 0 ≤ t / 2 := div_nonneg ht zero_le_two
  have hcont := continuousOn_one_add_rpow_mul (α := α) (β := β) ht
  rw [integral_conv_split_half ht hcont, integral_one_add_rpow_symm]
  have h1t : 0 < 1 + t := by linarith
  have hint_left : ∫ τ in (0 : ℝ)..(t / 2), (1 + τ) ^ (-α) * (1 + t - τ) ^ (-β) ≤
      Mβ * (1 - α)⁻¹ * (1 + t) ^ (1 - α - β) := by
    have hcont_l : ContinuousOn (fun τ : ℝ ↦ (1 + τ) ^ (-α) * (1 + t - τ) ^ (-β))
        (uIcc 0 (t / 2)) :=
      hcont.mono (uIcc_subset_uIcc_left (half_mem_uIcc ht))
    have hcont_r : ContinuousOn (fun τ : ℝ ↦ (1 + τ) ^ (-α) * (Mβ * (1 + t) ^ (-β)))
        (uIcc 0 (t / 2)) :=
      ((continuousOn_const.add continuousOn_id).rpow_const fun τ hτ ↦ by
        rw [uIcc_of_le ht2] at hτ; exact Or.inl (ne_of_gt (by dsimp; linarith [hτ.1]))).mul
        continuousOn_const
    have hmono := intervalIntegral.integral_mono_on ht2
      (hcont_l.intervalIntegrable (μ := (volume : Measure ℝ)))
      (hcont_r.intervalIntegrable (μ := (volume : Measure ℝ))) fun τ hτ ↦
      mul_le_mul_of_nonneg_left (one_add_rpow_neg_le_on_half ht hτ.1 hτ.2)
        (rpow_nonneg (by linarith [hτ.1]) _)
    rw [intervalIntegral.integral_mul_const] at hmono
    refine hmono.trans ?_
    have hhalf := integral_one_add_rpow_neg_half_le hα ht
    calc (∫ τ in (0 : ℝ)..(t / 2), (1 + τ) ^ (-α)) * (Mβ * (1 + t) ^ (-β))
        ≤ ((1 - α)⁻¹ * (1 + t) ^ (1 - α)) * (Mβ * (1 + t) ^ (-β)) :=
          mul_le_mul_of_nonneg_right hhalf (mul_nonneg hMβ.le (rpow_nonneg h1t.le _))
      _ = Mβ * (1 - α)⁻¹ * ((1 + t) ^ (1 - α) * (1 + t) ^ (-β)) := by ring
      _ = Mβ * (1 - α)⁻¹ * (1 + t) ^ (1 - α - β) := by
          rw [← rpow_add h1t, show (1 - α) + (-β) = 1 - α - β by ring]
  have hint_right : ∫ s in (0 : ℝ)..(t / 2), (1 + t - s) ^ (-α) * (1 + s) ^ (-β) ≤
      Mα * (1 - β)⁻¹ * (1 + t) ^ (1 - α - β) := by
    have hcont_l : ContinuousOn (fun s : ℝ ↦ (1 + t - s) ^ (-α) * (1 + s) ^ (-β))
        (uIcc 0 (t / 2)) := by
      rw [uIcc_of_le ht2]
      exact ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
        Or.inl (ne_of_gt (by dsimp; linarith [hs.2]))).mul
        ((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
          Or.inl (ne_of_gt (by dsimp; linarith [hs.1])))
    have hcont_r : ContinuousOn (fun s : ℝ ↦ (Mα * (1 + t) ^ (-α)) * (1 + s) ^ (-β))
        (uIcc 0 (t / 2)) :=
      continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦ by
        rw [uIcc_of_le ht2] at hs; exact Or.inl (ne_of_gt (by dsimp; linarith [hs.1])))
    have hmono := intervalIntegral.integral_mono_on ht2
      (hcont_l.intervalIntegrable (μ := (volume : Measure ℝ)))
      (hcont_r.intervalIntegrable (μ := (volume : Measure ℝ))) fun s hs ↦
      mul_le_mul_of_nonneg_right (one_add_rpow_neg_le_on_half ht hs.1 hs.2)
        (rpow_nonneg (by linarith [hs.1]) _)
    rw [intervalIntegral.integral_const_mul] at hmono
    refine hmono.trans ?_
    have hhalf := integral_one_add_rpow_neg_half_le hβ ht
    calc (Mα * (1 + t) ^ (-α)) * ∫ s in (0 : ℝ)..(t / 2), (1 + s) ^ (-β)
        ≤ (Mα * (1 + t) ^ (-α)) * ((1 - β)⁻¹ * (1 + t) ^ (1 - β)) :=
          mul_le_mul_of_nonneg_left hhalf (mul_nonneg hMα.le (rpow_nonneg h1t.le _))
      _ = Mα * (1 - β)⁻¹ * ((1 + t) ^ (-α) * (1 + t) ^ (1 - β)) := by ring
      _ = Mα * (1 - β)⁻¹ * (1 + t) ^ (1 - α - β) := by
          rw [← rpow_add h1t, show (-α) + (1 - β) = 1 - α - β by ring]
  calc (∫ τ in (0 : ℝ)..(t / 2), (1 + τ) ^ (-α) * (1 + t - τ) ^ (-β)) +
        ∫ s in (0 : ℝ)..(t / 2), (1 + t - s) ^ (-α) * (1 + s) ^ (-β)
      ≤ Mβ * (1 - α)⁻¹ * (1 + t) ^ (1 - α - β) + Mα * (1 - β)⁻¹ * (1 + t) ^ (1 - α - β) :=
        add_le_add hint_left hint_right
    _ = C * (1 + t) ^ (1 - α - β) := by dsimp only [C]; ring

/-- **Polynomial–polynomial convolution decay (`α > 1`, `β ≥ 0`)**: there exists `C > 0` such that
for all `t ≥ 0`, `∫₀ᵗ (1 + τ)^{-α} (1 + t - τ)^{-β} dτ ≤ C (1 + t)^{-min α β}`. -/
theorem exists_integral_one_add_rpow_neg_mul_le_of_one_lt_left {α β : ℝ} (hα : 1 < α)
    (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ∫ τ in (0 : ℝ)..t, (1 + τ) ^ (-α) * (1 + t - τ) ^ (-β) ≤ C * (1 + t) ^ (-min α β) := by
  have hMβ : 0 < (2 : ℝ) ^ β := rpow_pos_of_pos two_pos β
  have hMα : 0 < (2 : ℝ) ^ α := rpow_pos_of_pos two_pos α
  by_cases hβ1 : 1 < β
  · set C : ℝ := (2 : ℝ) ^ β * (α - 1)⁻¹ + (2 : ℝ) ^ α * (β - 1)⁻¹
    have hC : 0 < C := add_pos (mul_pos hMβ (inv_pos.2 (sub_pos.2 hα)))
      (mul_pos hMα (inv_pos.2 (sub_pos.2 hβ1)))
    refine ⟨C, hC, fun t ht ↦ ?_⟩
    have ht2 : 0 ≤ t / 2 := div_nonneg ht zero_le_two
    have hcont := continuousOn_one_add_rpow_mul (α := α) (β := β) ht
    rw [integral_conv_split_half ht hcont, integral_one_add_rpow_symm]
    have h1t : 1 ≤ 1 + t := by linarith
    have h1t_pos : 0 < 1 + t := by linarith
    have hleft : ∫ τ in (0 : ℝ)..(t / 2), (1 + τ) ^ (-α) * (1 + t - τ) ^ (-β) ≤
        (2 : ℝ) ^ β * (α - 1)⁻¹ * (1 + t) ^ (-min α β) := by
      have hcont_l : ContinuousOn (fun τ : ℝ ↦ (1 + τ) ^ (-α) * (1 + t - τ) ^ (-β))
          (uIcc 0 (t / 2)) :=
        hcont.mono (uIcc_subset_uIcc_left (half_mem_uIcc ht))
      have hcont_r : ContinuousOn (fun τ : ℝ ↦ (1 + τ) ^ (-α) * ((2 : ℝ) ^ β * (1 + t) ^ (-β)))
          (uIcc 0 (t / 2)) :=
        ((continuousOn_const.add continuousOn_id).rpow_const fun τ hτ ↦ by
          rw [uIcc_of_le ht2] at hτ; exact Or.inl (ne_of_gt (by dsimp; linarith [hτ.1]))).mul
          continuousOn_const
      have hmono := intervalIntegral.integral_mono_on ht2
        (hcont_l.intervalIntegrable (μ := (volume : Measure ℝ)))
        (hcont_r.intervalIntegrable (μ := (volume : Measure ℝ))) fun τ hτ ↦ by
        have h := one_add_rpow_neg_le_on_half (γ := β) ht hτ.1 hτ.2
        rw [max_eq_right (one_le_rpow one_le_two hβ)] at h
        exact mul_le_mul_of_nonneg_left h (rpow_nonneg (by linarith [hτ.1]) _)
      rw [intervalIntegral.integral_mul_const] at hmono
      have hpow : (1 + t) ^ (-β) ≤ (1 + t) ^ (-min α β) :=
        rpow_le_rpow_of_exponent_le h1t (neg_le_neg (min_le_right α β))
      calc ∫ τ in (0 : ℝ)..(t / 2), (1 + τ) ^ (-α) * (1 + t - τ) ^ (-β)
          ≤ (∫ τ in (0 : ℝ)..(t / 2), (1 + τ) ^ (-α)) * ((2 : ℝ) ^ β * (1 + t) ^ (-β)) := hmono
        _ ≤ (α - 1)⁻¹ * ((2 : ℝ) ^ β * (1 + t) ^ (-min α β)) :=
            mul_le_mul (integral_one_add_rpow_neg_le_of_one_lt hα ht2)
              (mul_le_mul_of_nonneg_left hpow hMβ.le)
              (mul_nonneg hMβ.le (rpow_nonneg h1t_pos.le _)) (inv_nonneg.2 (sub_pos.2 hα).le)
        _ = (2 : ℝ) ^ β * (α - 1)⁻¹ * (1 + t) ^ (-min α β) := by ring
    have hright : ∫ s in (0 : ℝ)..(t / 2), (1 + t - s) ^ (-α) * (1 + s) ^ (-β) ≤
        (2 : ℝ) ^ α * (β - 1)⁻¹ * (1 + t) ^ (-min α β) := by
      have hcont_l : ContinuousOn (fun s : ℝ ↦ (1 + t - s) ^ (-α) * (1 + s) ^ (-β))
          (uIcc 0 (t / 2)) := by
        rw [uIcc_of_le ht2]
        exact ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
          Or.inl (ne_of_gt (by dsimp; linarith [hs.2]))).mul
          ((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
            Or.inl (ne_of_gt (by dsimp; linarith [hs.1])))
      have hcont_r : ContinuousOn (fun s : ℝ ↦ ((2 : ℝ) ^ α * (1 + t) ^ (-α)) * (1 + s) ^ (-β))
          (uIcc 0 (t / 2)) :=
        continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦ by
          rw [uIcc_of_le ht2] at hs; exact Or.inl (ne_of_gt (by dsimp; linarith [hs.1])))
      have hmono := intervalIntegral.integral_mono_on ht2
        (hcont_l.intervalIntegrable (μ := (volume : Measure ℝ)))
        (hcont_r.intervalIntegrable (μ := (volume : Measure ℝ))) fun s hs ↦ by
        have h := one_add_rpow_neg_le_on_half (γ := α) ht hs.1 hs.2
        rw [max_eq_right (one_le_rpow one_le_two (by linarith))] at h
        exact mul_le_mul_of_nonneg_right h (rpow_nonneg (by linarith [hs.1]) _)
      rw [intervalIntegral.integral_const_mul] at hmono
      have hpow : (1 + t) ^ (-α) ≤ (1 + t) ^ (-min α β) :=
        rpow_le_rpow_of_exponent_le h1t (neg_le_neg (min_le_left α β))
      calc ∫ s in (0 : ℝ)..(t / 2), (1 + t - s) ^ (-α) * (1 + s) ^ (-β)
          ≤ ((2 : ℝ) ^ α * (1 + t) ^ (-α)) * ∫ s in (0 : ℝ)..(t / 2), (1 + s) ^ (-β) := hmono
        _ ≤ ((2 : ℝ) ^ α * (1 + t) ^ (-min α β)) * (β - 1)⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow hMα.le)
              (integral_one_add_rpow_neg_le_of_one_lt hβ1 ht2)
              (intervalIntegral.integral_nonneg ht2 fun s hs ↦
                rpow_nonneg (by linarith [hs.1]) _)
              (mul_nonneg hMα.le (rpow_nonneg h1t_pos.le _))
        _ = (2 : ℝ) ^ α * (β - 1)⁻¹ * (1 + t) ^ (-min α β) := by ring
    linarith
  · push Not at hβ1
    have hmin : min α β = β := min_eq_right (hβ1.trans hα.le)
    rw [hmin]
    set ε : ℝ := (α - 1) / 2
    have hε : 0 < ε := half_pos (sub_pos.2 hα)
    have hβ_sub : β - ε < 1 := by linarith
    set C : ℝ := (2 : ℝ) ^ β * (α - 1)⁻¹ + (2 : ℝ) ^ α * (1 - (β - ε))⁻¹
    have hC : 0 < C := add_pos (mul_pos hMβ (inv_pos.2 (sub_pos.2 hα)))
      (mul_pos hMα (inv_pos.2 (sub_pos.2 hβ_sub)))
    refine ⟨C, hC, fun t ht ↦ ?_⟩
    have ht2 : 0 ≤ t / 2 := div_nonneg ht zero_le_two
    have hcont := continuousOn_one_add_rpow_mul (α := α) (β := β) ht
    rw [integral_conv_split_half ht hcont, integral_one_add_rpow_symm]
    have h1t : 1 ≤ 1 + t := by linarith
    have h1t_pos : 0 < 1 + t := by linarith
    have hleft : ∫ τ in (0 : ℝ)..(t / 2), (1 + τ) ^ (-α) * (1 + t - τ) ^ (-β) ≤
        (2 : ℝ) ^ β * (α - 1)⁻¹ * (1 + t) ^ (-β) := by
      have hcont_l : ContinuousOn (fun τ : ℝ ↦ (1 + τ) ^ (-α) * (1 + t - τ) ^ (-β))
          (uIcc 0 (t / 2)) :=
        hcont.mono (uIcc_subset_uIcc_left (half_mem_uIcc ht))
      have hcont_r : ContinuousOn (fun τ : ℝ ↦ (1 + τ) ^ (-α) * ((2 : ℝ) ^ β * (1 + t) ^ (-β)))
          (uIcc 0 (t / 2)) :=
        ((continuousOn_const.add continuousOn_id).rpow_const fun τ hτ ↦ by
          rw [uIcc_of_le ht2] at hτ; exact Or.inl (ne_of_gt (by dsimp; linarith [hτ.1]))).mul
          continuousOn_const
      have hmono := intervalIntegral.integral_mono_on ht2
        (hcont_l.intervalIntegrable (μ := (volume : Measure ℝ)))
        (hcont_r.intervalIntegrable (μ := (volume : Measure ℝ))) fun τ hτ ↦ by
        have h := one_add_rpow_neg_le_on_half (γ := β) ht hτ.1 hτ.2
        rw [max_eq_right (one_le_rpow one_le_two hβ)] at h
        exact mul_le_mul_of_nonneg_left h (rpow_nonneg (by linarith [hτ.1]) _)
      rw [intervalIntegral.integral_mul_const] at hmono
      calc ∫ τ in (0 : ℝ)..(t / 2), (1 + τ) ^ (-α) * (1 + t - τ) ^ (-β)
          ≤ (∫ τ in (0 : ℝ)..(t / 2), (1 + τ) ^ (-α)) * ((2 : ℝ) ^ β * (1 + t) ^ (-β)) := hmono
        _ ≤ (α - 1)⁻¹ * ((2 : ℝ) ^ β * (1 + t) ^ (-β)) :=
            mul_le_mul_of_nonneg_right
              (integral_one_add_rpow_neg_le_of_one_lt hα ht2)
              (mul_nonneg hMβ.le (rpow_nonneg h1t_pos.le _))
        _ = (2 : ℝ) ^ β * (α - 1)⁻¹ * (1 + t) ^ (-β) := by ring
    have hright : ∫ s in (0 : ℝ)..(t / 2), (1 + t - s) ^ (-α) * (1 + s) ^ (-β) ≤
        (2 : ℝ) ^ α * (1 - (β - ε))⁻¹ * (1 + t) ^ (-β) := by
      have hcont_l : ContinuousOn (fun s : ℝ ↦ (1 + t - s) ^ (-α) * (1 + s) ^ (-β))
          (uIcc 0 (t / 2)) := by
        rw [uIcc_of_le ht2]
        exact ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
          Or.inl (ne_of_gt (by dsimp; linarith [hs.2]))).mul
          ((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
            Or.inl (ne_of_gt (by dsimp; linarith [hs.1])))
      have hcont_r : ContinuousOn
          (fun s : ℝ ↦ ((2 : ℝ) ^ α * (1 + t) ^ (-α)) * (1 + s) ^ (-(β - ε)))
          (uIcc 0 (t / 2)) :=
        continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦ by
          rw [uIcc_of_le ht2] at hs; exact Or.inl (ne_of_gt (by dsimp; linarith [hs.1])))
      have hmono := intervalIntegral.integral_mono_on ht2
        (hcont_l.intervalIntegrable (μ := (volume : Measure ℝ)))
        (hcont_r.intervalIntegrable (μ := (volume : Measure ℝ))) fun s hs ↦ by
        have h1 := one_add_rpow_neg_le_on_half (γ := α) ht hs.1 hs.2
        rw [max_eq_right (one_le_rpow one_le_two (by linarith))] at h1
        have h2 : (1 + s) ^ (-β) ≤ (1 + s) ^ (-(β - ε)) :=
          rpow_le_rpow_of_exponent_le (by linarith [hs.1]) (by linarith)
        exact mul_le_mul h1 h2 (rpow_nonneg (by linarith [hs.1]) _)
          (mul_nonneg hMα.le (rpow_nonneg h1t_pos.le _))
      rw [intervalIntegral.integral_const_mul] at hmono
      have hhalf := integral_one_add_rpow_neg_half_le hβ_sub ht
      have hexp : (1 + t) ^ (-α) * (1 + t) ^ (1 - (β - ε)) ≤ (1 + t) ^ (-β) := by
        rw [← rpow_add h1t_pos]
        exact rpow_le_rpow_of_exponent_le h1t (by dsimp only [ε]; linarith)
      calc ∫ s in (0 : ℝ)..(t / 2), (1 + t - s) ^ (-α) * (1 + s) ^ (-β)
          ≤ ((2 : ℝ) ^ α * (1 + t) ^ (-α)) *
              ∫ s in (0 : ℝ)..(t / 2), (1 + s) ^ (-(β - ε)) := hmono
        _ ≤ ((2 : ℝ) ^ α * (1 + t) ^ (-α)) *
              ((1 - (β - ε))⁻¹ * (1 + t) ^ (1 - (β - ε))) :=
            mul_le_mul_of_nonneg_left hhalf (mul_nonneg hMα.le (rpow_nonneg h1t_pos.le _))
        _ = (2 : ℝ) ^ α * (1 - (β - ε))⁻¹ * ((1 + t) ^ (-α) * (1 + t) ^ (1 - (β - ε))) := by ring
        _ ≤ (2 : ℝ) ^ α * (1 - (β - ε))⁻¹ * (1 + t) ^ (-β) :=
            mul_le_mul_of_nonneg_left hexp (mul_nonneg hMα.le (inv_nonneg.2 (sub_pos.2 hβ_sub).le))
    calc (∫ τ in (0 : ℝ)..(t / 2), (1 + τ) ^ (-α) * (1 + t - τ) ^ (-β)) +
          ∫ s in (0 : ℝ)..(t / 2), (1 + t - s) ^ (-α) * (1 + s) ^ (-β)
        ≤ (2 : ℝ) ^ β * (α - 1)⁻¹ * (1 + t) ^ (-β) +
            (2 : ℝ) ^ α * (1 - (β - ε))⁻¹ * (1 + t) ^ (-β) := add_le_add hleft hright
      _ = C * (1 + t) ^ (-β) := by dsimp only [C]; ring

/-- **Polynomial–polynomial convolution decay (`α ≥ 0`, `β > 1`)**: symmetric counterpart of
`exists_integral_one_add_rpow_neg_mul_le_of_one_lt_left`. -/
theorem exists_integral_one_add_rpow_neg_mul_le_of_one_lt_right {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 1 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ∫ τ in (0 : ℝ)..t, (1 + τ) ^ (-α) * (1 + t - τ) ^ (-β) ≤ C * (1 + t) ^ (-min α β) := by
  obtain ⟨C, hC, h⟩ := exists_integral_one_add_rpow_neg_mul_le_of_one_lt_left hβ hα
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have hsymm : ∫ τ in (0 : ℝ)..t, (1 + τ) ^ (-α) * (1 + t - τ) ^ (-β) =
      ∫ s in (0 : ℝ)..t, (1 + s) ^ (-β) * (1 + t - s) ^ (-α) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ ↦ (1 + s) ^ (-β) * (1 + t - s) ^ (-α)) t (a := (0 : ℝ)) (b := t)
    simp only [sub_zero, sub_self] at hcomp
    have heq : ∀ x : ℝ, (1 + (t - x)) ^ (-β) * (1 + t - (t - x)) ^ (-α) =
        (1 + x) ^ (-α) * (1 + t - x) ^ (-β) := fun x ↦ by
      rw [mul_comm]; congr 1 <;> congr 1 <;> ring
    simp_rw [heq] at hcomp
    exact hcomp
  rw [hsymm, min_comm]
  exact h t ht

/-! ### 3. Exponential–Polynomial Convolution Decay -/

/-- **Exponential–polynomial convolution decay**: for `lam > 0` and `γ ≥ 0`, there exists `C > 0`
such that for all `t ≥ 0`, `∫₀ᵗ exp (-lam * τ) * (1 + t - τ)^{-γ} dτ ≤ C * (1 + t)^{-γ}`. -/
theorem exists_integral_exp_neg_mul_one_add_rpow_neg_le {lam γ : ℝ} (hlam : 0 < lam)
    (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ∫ τ in (0 : ℝ)..t, exp (-lam * τ) * (1 + t - τ) ^ (-γ) ≤ C * (1 + t) ^ (-γ) := by
  obtain ⟨K, hK, hKbound⟩ := rpow_mul_exp_neg_le_const (γ := γ + 1) (by linarith)
  set C₁ : ℝ := (2 : ℝ) ^ γ * lam⁻¹
  set C₂ : ℝ := (2 : ℝ) ^ (γ + 1) * K * (lam / 2) ^ (-(γ + 1)) * (lam / 2)⁻¹
  have hlam2 : 0 < lam / 2 := half_pos hlam
  have hC₁ : 0 < C₁ := mul_pos (rpow_pos_of_pos two_pos γ) (inv_pos.2 hlam)
  have hC₂ : 0 < C₂ := by positivity
  set C : ℝ := C₁ + max ((2 : ℝ) ^ (γ + 1) * lam⁻¹) C₂
  have hC : 0 < C := add_pos hC₁ (lt_max_of_lt_left (by positivity))
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have ht2 : 0 ≤ t / 2 := div_nonneg ht zero_le_two
  have h1t : 0 < 1 + t := by linarith
  have hcont_exp : ∀ s : Set ℝ, ContinuousOn (fun τ : ℝ ↦ exp (-lam * τ)) s := fun s ↦
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
  have hcont : ContinuousOn (fun τ : ℝ ↦ exp (-lam * τ) * (1 + t - τ) ^ (-γ)) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    exact (hcont_exp _).mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun τ hτ ↦
        Or.inl (ne_of_gt (by dsimp; linarith [hτ.2])))
  rw [integral_conv_split_half ht hcont]
  have hint_exp : ∀ a b : ℝ, a ≤ b →
      ∫ τ in a..b, exp (-lam * τ) = (exp (-lam * a) - exp (-lam * b)) / lam := fun a b _ ↦ by
    have hderiv : ∀ x ∈ uIcc a b,
        HasDerivAt (fun τ : ℝ ↦ -exp (-lam * τ) / lam) (exp (-lam * x)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun τ : ℝ ↦ -lam * τ) (-lam) x := by
        simpa using (hasDerivAt_id x).const_mul (-lam)
      have h2 := h1.exp.neg.div_const lam
      convert h2 using 1
      field_simp [hlam.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_exp _).intervalIntegrable]
    ring
  have hleft : ∫ τ in (0 : ℝ)..(t / 2), exp (-lam * τ) * (1 + t - τ) ^ (-γ) ≤
      C₁ * (1 + t) ^ (-γ) := by
    have hcont_l : ContinuousOn (fun τ : ℝ ↦ exp (-lam * τ) * (1 + t - τ) ^ (-γ))
        (uIcc 0 (t / 2)) :=
      hcont.mono (uIcc_subset_uIcc_left (half_mem_uIcc ht))
    have hcont_r : ContinuousOn (fun τ : ℝ ↦ exp (-lam * τ) * ((2 : ℝ) ^ γ * (1 + t) ^ (-γ)))
        (uIcc 0 (t / 2)) :=
      (hcont_exp _).mul continuousOn_const
    have hmono := intervalIntegral.integral_mono_on ht2
      (hcont_l.intervalIntegrable (μ := (volume : Measure ℝ)))
      (hcont_r.intervalIntegrable (μ := (volume : Measure ℝ))) fun τ hτ ↦ by
      have h := one_add_rpow_neg_le_on_half (γ := γ) ht hτ.1 hτ.2
      rw [max_eq_right (one_le_rpow one_le_two hγ)] at h
      exact mul_le_mul_of_nonneg_left h (exp_nonneg _)
    rw [intervalIntegral.integral_mul_const, hint_exp 0 (t / 2) ht2, mul_zero,
      exp_zero] at hmono
    have hexp_le : (1 - exp (-lam * (t / 2))) / lam ≤ lam⁻¹ := by
      calc (1 - exp (-lam * (t / 2))) / lam
          = (1 - exp (-lam * (t / 2))) * lam⁻¹ := div_eq_mul_inv _ _
        _ ≤ 1 * lam⁻¹ :=
            mul_le_mul_of_nonneg_right
              (by linarith [exp_pos (-lam * (t / 2))]) (inv_nonneg.2 hlam.le)
        _ = lam⁻¹ := one_mul _
    calc ∫ τ in (0 : ℝ)..(t / 2), exp (-lam * τ) * (1 + t - τ) ^ (-γ)
        ≤ ((1 - exp (-lam * (t / 2))) / lam) * ((2 : ℝ) ^ γ * (1 + t) ^ (-γ)) := hmono
      _ ≤ lam⁻¹ * ((2 : ℝ) ^ γ * (1 + t) ^ (-γ)) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = C₁ * (1 + t) ^ (-γ) := by dsimp only [C₁]; ring
  have hright : ∫ τ in (t / 2)..t, exp (-lam * τ) * (1 + t - τ) ^ (-γ) ≤
      max ((2 : ℝ) ^ (γ + 1) * lam⁻¹) C₂ * (1 + t) ^ (-γ) := by
    have hcont_l : ContinuousOn (fun τ : ℝ ↦ exp (-lam * τ) * (1 + t - τ) ^ (-γ))
        (uIcc (t / 2) t) :=
      hcont.mono (uIcc_subset_uIcc_right (half_mem_uIcc ht))
    have hcont_r : ContinuousOn (fun τ : ℝ ↦ exp (-lam * τ)) (uIcc (t / 2) t) :=
      hcont_exp _
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      (hcont_l.intervalIntegrable (μ := (volume : Measure ℝ)))
      (hcont_r.intervalIntegrable (μ := (volume : Measure ℝ))) fun τ hτ ↦ by
      have h1 : (1 + t - τ) ^ (-γ) ≤ 1 := by
        calc (1 + t - τ) ^ (-γ) ≤ (1 : ℝ) ^ (-γ) :=
              rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hτ.2]) (neg_nonpos.2 hγ)
          _ = 1 := one_rpow _
      simpa using mul_le_mul_of_nonneg_left h1 (exp_nonneg (-lam * τ))
    rw [hint_exp (t / 2) t (by linarith)] at hmono
    have hsub : (exp (-lam * (t / 2)) - exp (-lam * t)) / lam ≤ exp (-lam * (t / 2)) * lam⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith [exp_pos (-lam * t)]) (inv_nonneg.2 hlam.le)
    refine (hmono.trans hsub).trans ?_
    by_cases ht1 : t ≤ 1
    · have h1t2 : 1 + t ≤ 2 := by linarith
      have hpow : (2 : ℝ) ^ (-γ) ≤ (1 + t) ^ (-γ) :=
        rpow_le_rpow_of_nonpos h1t h1t2 (neg_nonpos.2 hγ)
      have h2le : (2 : ℝ) ^ γ ≤ (2 : ℝ) ^ (γ + 1) :=
        rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have hexp1 : exp (-lam * (t / 2)) ≤ 1 := by
        have hnonneg : 0 ≤ lam * (t / 2) := by positivity
        exact exp_le_one_iff.2 (by linarith)
      calc exp (-lam * (t / 2)) * lam⁻¹
          ≤ 1 * lam⁻¹ := mul_le_mul_of_nonneg_right hexp1 (inv_nonneg.2 hlam.le)
        _ = ((2 : ℝ) ^ γ * lam⁻¹) * (2 : ℝ) ^ (-γ) := by
            rw [one_mul, mul_right_comm, ← rpow_add two_pos, add_neg_cancel, rpow_zero, one_mul]
        _ ≤ ((2 : ℝ) ^ (γ + 1) * lam⁻¹) * (1 + t) ^ (-γ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2le (inv_nonneg.2 hlam.le))
              hpow (rpow_nonneg zero_le_two _) (by positivity)
        _ ≤ max ((2 : ℝ) ^ (γ + 1) * lam⁻¹) C₂ * (1 + t) ^ (-γ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg h1t.le _)
    · push Not at ht1
      have ht_pos : 0 < t := zero_lt_one.trans ht1
      have hx := hKbound (lam / 2 * t) (by positivity)
      have hrew : -(lam / 2 * t) = -lam * (t / 2) := by ring
      rw [hrew, mul_rpow hlam2.le ht] at hx
      have hbound : exp (-lam * (t / 2)) ≤ K * (lam / 2) ^ (-(γ + 1)) * t ^ (-(γ + 1)) := by
        rw [rpow_neg hlam2.le, rpow_neg ht]
        have hpos : 0 < (lam / 2) ^ (γ + 1) * t ^ (γ + 1) :=
          mul_pos (rpow_pos_of_pos hlam2 _) (rpow_pos_of_pos ht_pos _)
        have h1 := (le_div_iff₀' hpos).2 (by linarith :
          ((lam / 2) ^ (γ + 1) * t ^ (γ + 1)) * exp (-lam * (t / 2)) ≤ K)
        simpa [div_eq_mul_inv, mul_inv, mul_assoc, mul_left_comm, mul_comm] using h1
      have h1t_le : 1 + t ≤ 2 * t := by linarith
      have ht_ge : (2 * t) ^ (-(γ + 1)) ≤ (1 + t) ^ (-(γ + 1)) :=
        rpow_le_rpow_of_nonpos h1t h1t_le (by linarith)
      have h1t_dec : (1 + t) ^ (-(γ + 1)) ≤ (1 + t) ^ (-γ) :=
        rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hlam_inv : lam⁻¹ ≤ (lam / 2)⁻¹ :=
        inv_anti₀ hlam2 (by linarith)
      calc exp (-lam * (t / 2)) * lam⁻¹
          ≤ (K * (lam / 2) ^ (-(γ + 1)) * t ^ (-(γ + 1))) * (lam / 2)⁻¹ :=
            mul_le_mul hbound hlam_inv (inv_nonneg.2 hlam.le) (by positivity)
        _ = ((2 : ℝ) ^ (γ + 1) * K * (lam / 2) ^ (-(γ + 1)) * (lam / 2)⁻¹) *
              ((2 : ℝ) ^ (-(γ + 1)) * t ^ (-(γ + 1))) := by
            have h2 : (2 : ℝ) ^ (γ + 1) * (2 : ℝ) ^ (-(γ + 1)) = 1 := by
              rw [← rpow_add two_pos, add_neg_cancel, rpow_zero]
            calc (K * (lam / 2) ^ (-(γ + 1)) * t ^ (-(γ + 1))) * (lam / 2)⁻¹
                = 1 * ((K * (lam / 2) ^ (-(γ + 1)) * t ^ (-(γ + 1))) * (lam / 2)⁻¹) :=
                  (one_mul _).symm
              _ = ((2 : ℝ) ^ (γ + 1) * (2 : ℝ) ^ (-(γ + 1))) *
                    ((K * (lam / 2) ^ (-(γ + 1)) * t ^ (-(γ + 1))) * (lam / 2)⁻¹) := by rw [h2]
              _ = ((2 : ℝ) ^ (γ + 1) * K * (lam / 2) ^ (-(γ + 1)) * (lam / 2)⁻¹) *
                    ((2 : ℝ) ^ (-(γ + 1)) * t ^ (-(γ + 1))) := by ring
        _ = C₂ * (2 * t) ^ (-(γ + 1)) := by rw [mul_rpow zero_le_two ht]
        _ ≤ C₂ * (1 + t) ^ (-γ) :=
            mul_le_mul_of_nonneg_left (ht_ge.trans h1t_dec) hC₂.le
        _ ≤ max ((2 : ℝ) ^ (γ + 1) * lam⁻¹) C₂ * (1 + t) ^ (-γ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg h1t.le _)
  calc (∫ τ in (0 : ℝ)..(t / 2), exp (-lam * τ) * (1 + t - τ) ^ (-γ)) +
        ∫ τ in (t / 2)..t, exp (-lam * τ) * (1 + t - τ) ^ (-γ)
      ≤ C₁ * (1 + t) ^ (-γ) + max ((2 : ℝ) ^ (γ + 1) * lam⁻¹) C₂ * (1 + t) ^ (-γ) :=
        add_le_add hleft hright
    _ = C * (1 + t) ^ (-γ) := by dsimp only [C]; ring

/-! ### 4. Abstract Serrin Periodic-Limit Convergence and Autonomous Stationarity -/

section SerrinPeriodic

variable {X : Type*} [MetricSpace X]

/-- **Serrin Cauchy criterion along period multiples**: if `f : ℝ → X` satisfies the uniform
polynomial-decay comparison `dist (f (t + k * T)) (f t) ≤ C * (1 + t) ^ (-γ)` for all `t ≥ 0`
and `k : ℕ` (`T > 0`, `γ > 0`), then `n ↦ f (n * T)` is a Cauchy sequence in `X`. -/
theorem cauchySeq_of_dist_add_mul_le_rpow_neg {f : ℝ → X} {T C γ : ℝ} (hT : 0 < T)
    (hγ : 0 < γ) (hdec : ∀ (t : ℝ) (k : ℕ), 0 ≤ t →
      dist (f (t + (k : ℝ) * T)) (f t) ≤ C * (1 + t) ^ (-γ)) :
    CauchySeq fun n : ℕ ↦ f ((n : ℝ) * T) := by
  have hC : 0 ≤ C := by
    have h0 := hdec 0 0 le_rfl
    simp only [Nat.cast_zero, zero_mul, add_zero, dist_self, one_rpow, mul_one] at h0
    exact h0
  rw [Metric.cauchySeq_iff]
  intro ε hε
  by_cases hC0 : C = 0
  · refine ⟨0, fun m _ n _ ↦ ?_⟩
    rcases le_total m n with hmn | hmn
    · have h := hdec ((m : ℝ) * T) (n - m) (by positivity)
      rw [hC0, zero_mul] at h
      have heq : (m : ℝ) * T + ((n - m : ℕ) : ℝ) * T = (n : ℝ) * T := by
        rw [Nat.cast_sub hmn]; ring
      rw [heq, dist_comm] at h
      exact h.trans_lt hε
    · have h := hdec ((n : ℝ) * T) (m - n) (by positivity)
      rw [hC0, zero_mul] at h
      have heq : (n : ℝ) * T + ((m - n : ℕ) : ℝ) * T = (m : ℝ) * T := by
        rw [Nat.cast_sub hmn]; ring
      rw [heq] at h
      exact h.trans_lt hε
  · have hlim : Tendsto (fun n : ℕ ↦ C * (1 + (n : ℝ) * T) ^ (-γ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ) * T) atTop atTop :=
        tendsto_atTop_add_const_left _ 1 (tendsto_natCast_atTop_atTop.atTop_mul_const hT)
      have h2 : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ) * T) ^ (-γ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hγ).comp h1
      simpa using h2.const_mul C
    obtain ⟨N, hN⟩ := (tendsto_order.1 hlim).2 ε hε |>.exists_forall_of_atTop
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hmn
    · have h := hdec ((m : ℝ) * T) (n - m) (by positivity)
      have heq : (m : ℝ) * T + ((n - m : ℕ) : ℝ) * T = (n : ℝ) * T := by
        rw [Nat.cast_sub hmn]; ring
      rw [heq, dist_comm] at h
      exact h.trans_lt (hN m hm)
    · have h := hdec ((n : ℝ) * T) (m - n) (by positivity)
      have heq : (n : ℝ) * T + ((m - n : ℕ) : ℝ) * T = (m : ℝ) * T := by
        rw [Nat.cast_sub hmn]; ring
      rw [heq] at h
      exact h.trans_lt (hN n hn)

/-- **Serrin periodic-limit convergence on a complete metric space**: under the uniform decay
hypothesis `dist (f (t + k * T)) (f t) ≤ C * (1 + t) ^ (-γ)`, the period-sampled sequence
`n ↦ f (n * T)` converges to a limit `x_lim : X`. -/
theorem exists_tendsto_periodic_limit_of_decay [CompleteSpace X] {f : ℝ → X} {T C γ : ℝ}
    (hT : 0 < T) (hγ : 0 < γ)
    (hdec : ∀ (t : ℝ) (k : ℕ), 0 ≤ t →
      dist (f (t + (k : ℝ) * T)) (f t) ≤ C * (1 + t) ^ (-γ)) :
    ∃ x_lim : X, Tendsto (fun n : ℕ ↦ f ((n : ℝ) * T)) atTop (𝓝 x_lim) :=
  cauchySeq_tendsto_of_complete (cauchySeq_of_dist_add_mul_le_rpow_neg hT hγ hdec)

/-- **Periodicity of the Serrin limit trajectory on `[0, ∞)`**: if `0 ≤ T`, `f (n * T) → x_lim`,
`fT 0 = x_lim`, and `fT` satisfies the forward stability bound
`dist (fT t) (f (t + n * T)) ≤ C₁ * dist (fT 0) (f (n * T))` for all `t ≥ 0` and `n : ℕ`, then
`fT (t + T) = fT t` for every `t ≥ 0` (in particular `fT T = fT 0`). -/
theorem periodic_on_nonneg_of_stability_tendsto {f fT : ℝ → X} {x_lim : X} {T C₁ : ℝ} (hT : 0 ≤ T)
    (hlim : Tendsto (fun n : ℕ ↦ f ((n : ℝ) * T)) atTop (𝓝 x_lim))
    (hinit : fT 0 = x_lim)
    (hstab : ∀ (t : ℝ) (n : ℕ), 0 ≤ t →
      dist (fT t) (f (t + (n : ℝ) * T)) ≤ C₁ * dist (fT 0) (f ((n : ℝ) * T))) :
    ∀ t : ℝ, 0 ≤ t → fT (t + T) = fT t := by
  intro t ht
  have hdist_lim : Tendsto (fun n : ℕ ↦ dist (fT 0) (f ((n : ℝ) * T))) atTop (𝓝 0) := by
    rw [hinit]; exact (tendsto_iff_dist_tendsto_zero.1 hlim).congr fun n ↦ dist_comm _ _
  have hbound : ∀ n : ℕ, dist (fT (t + T)) (fT t) ≤
      C₁ * dist (fT 0) (f ((n : ℝ) * T)) + C₁ * dist (fT 0) (f (((n + 1 : ℕ) : ℝ) * T)) := by
    intro n
    have h1 := hstab (t + T) n (add_nonneg ht hT)
    have h2 := hstab t (n + 1) ht
    have heq : t + T + (n : ℝ) * T = t + ((n + 1 : ℕ) : ℝ) * T := by push_cast; ring
    rw [heq] at h1
    calc dist (fT (t + T)) (fT t)
        ≤ dist (fT (t + T)) (f (t + ((n + 1 : ℕ) : ℝ) * T)) +
            dist (f (t + ((n + 1 : ℕ) : ℝ) * T)) (fT t) := dist_triangle _ _ _
      _ ≤ C₁ * dist (fT 0) (f ((n : ℝ) * T)) +
            C₁ * dist (fT 0) (f (((n + 1 : ℕ) : ℝ) * T)) := by
          rw [dist_comm (f _)]; exact add_le_add h1 h2
  have hrhs : Tendsto (fun n : ℕ ↦
      C₁ * dist (fT 0) (f ((n : ℝ) * T)) +
        C₁ * dist (fT 0) (f (((n + 1 : ℕ) : ℝ) * T))) atTop (𝓝 0) := by
    have h1 := hdist_lim.const_mul C₁
    have h2 := (hdist_lim.comp (tendsto_add_atTop_nat 1)).const_mul C₁
    simpa using h1.add h2
  exact dist_eq_zero.1 (le_antisymm (ge_of_tendsto' hrhs hbound) dist_nonneg)

/-- **Full-line periodicity from stability and periodic continuation**: if `f (n * T) → x_lim`
(`0 ≤ T`), `fT 0 = x_lim`, `fT` satisfies forward stability on `[0, ∞)`, and `fT` is invariant under
shifting by `T` whenever its endpoint matches (`fT T = fT 0 → ∀ t, fT (t + T) = fT t`), then
`fT (t + T) = fT t` for all `t : ℝ`. -/
theorem periodic_of_stability_tendsto {f fT : ℝ → X} {x_lim : X} {T C₁ : ℝ} (hT : 0 ≤ T)
    (hlim : Tendsto (fun n : ℕ ↦ f ((n : ℝ) * T)) atTop (𝓝 x_lim))
    (hinit : fT 0 = x_lim)
    (hstab : ∀ (t : ℝ) (n : ℕ), 0 ≤ t →
      dist (fT t) (f (t + (n : ℝ) * T)) ≤ C₁ * dist (fT 0) (f ((n : ℝ) * T)))
    (hcont : fT T = fT 0 → ∀ t : ℝ, fT (t + T) = fT t) :
    ∀ t : ℝ, fT (t + T) = fT t := by
  have h0 : fT T = fT 0 := by
    have hdist_lim : Tendsto (fun n : ℕ ↦ dist (fT 0) (f ((n : ℝ) * T))) atTop (𝓝 0) := by
      rw [hinit]; exact (tendsto_iff_dist_tendsto_zero.1 hlim).congr fun n ↦ dist_comm _ _
    have hbound : ∀ n : ℕ, dist (fT T) (fT 0) ≤
        C₁ * dist (fT 0) (f ((n : ℝ) * T)) + dist (f (((n + 1 : ℕ) : ℝ) * T)) (fT 0) := by
      intro n
      have h1 := hstab T n hT
      have heq : T + (n : ℝ) * T = ((n + 1 : ℕ) : ℝ) * T := by push_cast; ring
      rw [heq] at h1
      exact (dist_triangle _ (f (((n + 1 : ℕ) : ℝ) * T)) _).trans
        (add_le_add h1 le_rfl)
    have hrhs : Tendsto (fun n : ℕ ↦
        C₁ * dist (fT 0) (f ((n : ℝ) * T)) + dist (f (((n + 1 : ℕ) : ℝ) * T)) (fT 0))
        atTop (𝓝 0) := by
      have h1 := hdist_lim.const_mul C₁
      have h2 : Tendsto (fun n : ℕ ↦ dist (f (((n + 1 : ℕ) : ℝ) * T)) (fT 0)) atTop (𝓝 0) :=
        (hdist_lim.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ dist_comm _ _
      simpa using h1.add h2
    exact dist_eq_zero.1 (le_antisymm (ge_of_tendsto' hrhs hbound) dist_nonneg)
  exact hcont h0

/-- **Uniqueness of periodic trajectories under decaying stability**: if `u, v : ℝ → X` are both
`T`-periodic (`T > 0`) and satisfy `dist (u (t + k * T)) (v (t + k * T)) → 0` as `k → ∞` (for
instance via polynomial decay `dist (u s) (v s) ≤ C * (1 + s) ^ (-γ)` for `s ≥ 0`), then
`u = v`. -/
theorem eq_of_periodic_of_decay {u v : ℝ → X} {T C γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hu : ∀ t : ℝ, u (t + T) = u t) (hv : ∀ t : ℝ, v (t + T) = v t)
    (hdec : ∀ s : ℝ, 0 ≤ s → dist (u s) (v s) ≤ C * (1 + s) ^ (-γ)) :
    u = v := by
  have hu_k : ∀ (t : ℝ) (k : ℕ), u (t + (k : ℝ) * T) = u t := fun t k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hu, ih]
  have hv_k : ∀ (t : ℝ) (k : ℕ), v (t + (k : ℝ) * T) = v t := fun t k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hv, ih]
  funext t
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (-t / T)
  have ht_shift : ∀ k : ℕ, k₀ ≤ k → 0 ≤ t + (k : ℝ) * T := fun k hk ↦ by
    have hk' : -t / T < (k : ℝ) := hk₀.trans_le (Nat.cast_le.2 hk)
    linarith [(div_lt_iff₀ hT).1 hk']
  have hlim : Tendsto (fun k : ℕ ↦ C * (1 + (t + (k : ℝ) * T)) ^ (-γ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 + (t + (k : ℝ) * T)) atTop atTop :=
      tendsto_atTop_add_const_left _ 1
        (tendsto_atTop_add_const_left _ t (tendsto_natCast_atTop_atTop.atTop_mul_const hT))
    simpa using ((tendsto_rpow_neg_atTop hγ).comp h1).const_mul C
  have hle : ∀ᶠ k : ℕ in atTop, dist (u t) (v t) ≤ C * (1 + (t + (k : ℝ) * T)) ^ (-γ) := by
    filter_upwards [eventually_ge_atTop k₀] with k hk
    rw [← hu_k t k, ← hv_k t k]
    exact hdec (t + (k : ℝ) * T) (ht_shift k hk)
  exact dist_eq_zero.1 (le_antisymm (ge_of_tendsto hlim hle) dist_nonneg)

/-- **Autonomous time-shift stationarity**: if a `T`-periodic trajectory `u : ℝ → X` (`T > 0`)
belongs to an autonomous evolution whose every time-shift `t ↦ u (t + τ)` satisfies the same
asymptotic decay bound `dist (u (s + τ)) (u s) ≤ C * (1 + s) ^ (-γ)` (`γ > 0`), then `u` is
constant (`∀ t, u t = u 0`). -/
theorem eq_const_of_autonomous_shift_stability {u : ℝ → X} {T C γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hu : ∀ t : ℝ, u (t + T) = u t)
    (hshift : ∀ (τ s : ℝ), 0 ≤ s → dist (u (s + τ)) (u s) ≤ C * (1 + s) ^ (-γ)) :
    ∀ t : ℝ, u t = u 0 := by
  intro t
  have heq : (fun s : ℝ ↦ u (s + t)) = u :=
    eq_of_periodic_of_decay hT hγ
      (fun s ↦ by rw [show s + T + t = s + t + T by ring, hu])
      hu
      (fun s hs ↦ hshift t s hs)
  simpa using congrFun heq 0

end SerrinPeriodic

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

/-- **Positive witness**: on `ℝ`, the damped periodic trajectory `f(t) = e^{-t} + sin(2π t)`
decays to the `1`-periodic orbit `fT(t) = sin(2π t)` and satisfies every hypothesis of the Serrin
periodic-limit theorem with `T = 1`, `γ = 1`. -/
theorem exists_serrin_periodic_witness :
    ∃ (f fT : ℝ → ℝ) (x_lim C γ : ℝ), 0 < C ∧ 0 < γ ∧
      (∀ (t : ℝ) (k : ℕ), 0 ≤ t → dist (f (t + (k : ℝ) * 1)) (f t) ≤ C * (1 + t) ^ (-γ)) ∧
      Tendsto (fun n : ℕ ↦ f ((n : ℝ) * 1)) atTop (𝓝 x_lim) ∧
      fT 0 = x_lim ∧
      (∀ t : ℝ, fT (t + 1) = fT t) ∧
      fT (1 / 4) ≠ fT 0 := by
  let f : ℝ → ℝ := fun t ↦ exp (-t) + sin (2 * π * t)
  let fT : ℝ → ℝ := fun t ↦ sin (2 * π * t)
  have hsin_per : ∀ (t : ℝ) (k : ℕ), sin (2 * π * (t + (k : ℝ) * 1)) = sin (2 * π * t) := by
    intro t k
    rw [mul_one, mul_add, mul_comm (2 * π) (k : ℝ)]
    exact Real.sin_add_nat_mul_two_pi (2 * π * t) k
  refine ⟨f, fT, 0, 2, 1, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro t k ht
    dsimp only [f]
    rw [hsin_per t k, Real.dist_eq, add_sub_add_right_eq_sub, mul_one, rpow_neg_one]
    have hle1 : exp (-(t + (k : ℝ))) ≤ exp (-t) :=
      exp_le_exp.2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have habs : |exp (-(t + (k : ℝ))) - exp (-t)| ≤ exp (-t) := by
      rw [abs_of_nonpos (sub_nonpos.2 hle1), neg_sub]
      linarith [exp_pos (-(t + (k : ℝ)))]
    have hexp : exp (-t) ≤ (1 + t)⁻¹ := by
      rw [exp_neg]
      exact inv_anti₀ (by linarith) (add_one_le_exp t |> fun h ↦ by linarith)
    calc |exp (-(t + (k : ℝ))) - exp (-t)|
        ≤ exp (-t) := habs
      _ ≤ (1 + t)⁻¹ := hexp
      _ ≤ 2 * (1 + t)⁻¹ := by linarith [inv_nonneg.2 (by linarith : (0 : ℝ) ≤ 1 + t)]
  · have hrew : (fun n : ℕ ↦ f ((n : ℝ) * 1)) = fun n : ℕ ↦ exp (-(n : ℝ)) := by
      funext n
      dsimp only [f]
      rw [mul_one, show 2 * π * (n : ℝ) = ((2 * n : ℕ) : ℝ) * π by push_cast; ring,
        Real.sin_nat_mul_pi, add_zero]
    rw [hrew]
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  · simp [fT]
  · intro t
    dsimp only [fT]
    simp [mul_add]
  · dsimp only [fT]
    rw [mul_zero, sin_zero, show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, sin_pi_div_two]
    exact one_ne_zero

/-- **Negative (sharpness) witness**: without the decay hypothesis (`γ > 0`), the linear drift
`f(t) = t` on `ℝ` fails to converge along period multiples `n ↦ f(n * T)` for every `T > 0`. -/
theorem exists_non_periodic_without_decay_witness {T : ℝ} (hT : 0 < T) :
    ∃ f : ℝ → ℝ, ¬ ∃ x_lim : ℝ, Tendsto (fun n : ℕ ↦ f ((n : ℝ) * T)) atTop (𝓝 x_lim) := by
  refine ⟨id, fun ⟨x_lim, hx⟩ ↦ ?_⟩
  have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) * T) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hT
  exact not_tendsto_nhds_of_tendsto_atTop hdiv x_lim hx

end ODE

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erlang Stationary Waiting-Time Distribution and Calculus for $M/D/1$ Queues

This module defines Erlang's stationary waiting-time cumulative distribution function (CDF) and
complementary cumulative distribution function (CCDF) for a deterministic-service $M/D/1$ queue,
establishes branch formulas on $(-\infty, 0)$, $[0, 1]$, and $[1, 2]$, proves piecewise smoothness
and Erlang's delay-differential equation on each open unit interval $(k, k + 1)$, proves
non-differentiability at $T = T_{\mathrm{s}}$, establishes strict concavity on
$[0, T_{\mathrm{s}}]$, and computes the second derivative on $(T_{\mathrm{s}}, 2 T_{\mathrm{s}})$
with non-convexity on $[T_{\mathrm{s}}, \infty)$ for $\ln 2 < \rho < 1$.

## Main declarations

- `ProbabilityTheory.md1NormalizedWaitCDF`, `ProbabilityTheory.md1NormalizedWaitCCDF`,
  `ProbabilityTheory.md1WaitCDF`, `ProbabilityTheory.md1WaitCCDF`: normalized and unnormalized
  Erlang $M/D/1$ stationary waiting-time CDFs and CCDFs.
- `ProbabilityTheory.md1NormalizedWaitCDF_of_neg`, `ProbabilityTheory.md1NormalizedWaitCDF_zero`,
  `ProbabilityTheory.md1NormalizedWaitCCDF_zero`, `ProbabilityTheory.md1NormalizedWaitCDF_one`,
  `ProbabilityTheory.md1NormalizedWaitCCDF_one`,
  `ProbabilityTheory.md1NormalizedWaitCDF_of_Icc_zero_one`,
  `ProbabilityTheory.md1NormalizedWaitCDF_of_Icc_one_two`: branch evaluations.
- `ProbabilityTheory.hasDerivAt_md1NormalizedWaitCDF_of_Ioo`,
  `ProbabilityTheory.hasDerivAt_md1WaitCDF_of_Ioo`,
  `ProbabilityTheory.not_differentiableAt_md1NormalizedWaitCDF_one`,
  `ProbabilityTheory.not_differentiableAt_md1WaitCCDF_self`: piecewise delay-differential
  equation and kink non-differentiability at $t = 1$ ($T = T_{\mathrm{s}}$).
- `ProbabilityTheory.strictConcaveOn_md1NormalizedWaitCCDF_Icc_zero_one`,
  `ProbabilityTheory.strictConcaveOn_md1WaitCCDF_Icc_zero_self`,
  `ProbabilityTheory.hasDerivAt_deriv_md1NormalizedWaitCCDF_of_Ioo_one_two`,
  `ProbabilityTheory.strictConcaveOn_md1NormalizedWaitCCDF_Icc_one`,
  `ProbabilityTheory.not_convexOn_md1NormalizedWaitCCDF_Ici_one`,
  `ProbabilityTheory.not_convexOn_md1WaitCCDF_Ici`: curvature analysis on $[0, T_{\mathrm{s}}]$
  and $(T_{\mathrm{s}}, 2 T_{\mathrm{s}})$ and non-convexity on $[T_{\mathrm{s}}, \infty)$.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Erlang stationary waiting-time CDF and CCDF definitions -/

/-- Normalized Erlang stationary waiting-time cumulative distribution function
$F_{\mathrm{M/D/1}}(\rho, t)$ for load parameter $\rho$ and normalized waiting threshold
$t = T / T_{\mathrm{s}}$. -/
def md1NormalizedWaitCDF (ρ t : ℝ) : ℝ :=
  if t < 0 then 0 else
    (1 - ρ) * ∑ ν ∈ Finset.range (Nat.floor t + 1),
      (ρ * ((ν : ℝ) - t)) ^ ν / (ν.factorial : ℝ) * Real.exp (-ρ * ((ν : ℝ) - t))

/-- Definitional equation for `ProbabilityTheory.md1NormalizedWaitCDF`. -/
theorem md1NormalizedWaitCDF_def (ρ t : ℝ) :
    md1NormalizedWaitCDF ρ t =
      if t < 0 then 0 else
        (1 - ρ) * ∑ ν ∈ Finset.range (Nat.floor t + 1),
          (ρ * ((ν : ℝ) - t)) ^ ν / (ν.factorial : ℝ) * Real.exp (-ρ * ((ν : ℝ) - t)) :=
  rfl

/-- Normalized Erlang stationary waiting-time complementary cumulative distribution function
$\bar{F}_{\mathrm{M/D/1}}(\rho, t) = 1 - F_{\mathrm{M/D/1}}(\rho, t)$. -/
def md1NormalizedWaitCCDF (ρ t : ℝ) : ℝ :=
  1 - md1NormalizedWaitCDF ρ t

/-- Definitional equation for `ProbabilityTheory.md1NormalizedWaitCCDF`. -/
theorem md1NormalizedWaitCCDF_def (ρ t : ℝ) :
    md1NormalizedWaitCCDF ρ t = 1 - md1NormalizedWaitCDF ρ t :=
  rfl

/-- Unnormalized Erlang $M/D/1$ stationary waiting-time cumulative distribution function
$W_{\mathrm{M/D/1}}(\rho, T_{\mathrm{s}}, T) = F_{\mathrm{M/D/1}}(\rho, T / T_{\mathrm{s}})$. -/
def md1WaitCDF (ρ Ts T : ℝ) : ℝ :=
  md1NormalizedWaitCDF ρ (T / Ts)

/-- Definitional equation for `ProbabilityTheory.md1WaitCDF`. -/
theorem md1WaitCDF_def (ρ Ts T : ℝ) :
    md1WaitCDF ρ Ts T = md1NormalizedWaitCDF ρ (T / Ts) :=
  rfl

/-- Unnormalized Erlang $M/D/1$ stationary waiting-time complementary cumulative distribution
function $\bar{W}_{\mathrm{M/D/1}}(\rho, T_{\mathrm{s}}, T) = \bar{F}_{\mathrm{M/D/1}}(\rho,
T / T_{\mathrm{s}})$. -/
def md1WaitCCDF (ρ Ts T : ℝ) : ℝ :=
  md1NormalizedWaitCCDF ρ (T / Ts)

/-- Definitional equation for `ProbabilityTheory.md1WaitCCDF`. -/
theorem md1WaitCCDF_def (ρ Ts T : ℝ) :
    md1WaitCCDF ρ Ts T = md1NormalizedWaitCCDF ρ (T / Ts) :=
  rfl

/-! ### Branch evaluations -/

/-- For negative normalized threshold `t < 0`, `md1NormalizedWaitCDF ρ t = 0`. -/
@[simp, grind =]
theorem md1NormalizedWaitCDF_of_neg (ρ : ℝ) {t : ℝ} (ht : t < 0) :
    md1NormalizedWaitCDF ρ t = 0 := by
  rw [md1NormalizedWaitCDF_def, ite_eq_left ht]

/-- For negative normalized threshold `t < 0`, `md1NormalizedWaitCCDF ρ t = 1`. -/
@[simp, grind =]
theorem md1NormalizedWaitCCDF_of_neg (ρ : ℝ) {t : ℝ} (ht : t < 0) :
    md1NormalizedWaitCCDF ρ t = 1 := by
  rw [md1NormalizedWaitCCDF_def, md1NormalizedWaitCDF_of_neg ρ ht, sub_zero]

/-- For nonnegative normalized threshold `0 ≤ t`, `md1NormalizedWaitCDF ρ t` evaluates as the
finite Erlang sum up to `Nat.floor t`. -/
theorem md1NormalizedWaitCDF_of_nonneg (ρ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    md1NormalizedWaitCDF ρ t =
      (1 - ρ) * ∑ ν ∈ Finset.range (Nat.floor t + 1),
        (ρ * ((ν : ℝ) - t)) ^ ν / (ν.factorial : ℝ) * Real.exp (-ρ * ((ν : ℝ) - t)) := by
  rw [md1NormalizedWaitCDF_def, ite_eq_right ht.not_gt]

/-- On any interval `[k, k + 1]` (`k : ℕ`), `md1NormalizedWaitCDF ρ t` agrees with the `k`-th
partial Erlang sum because the `(k + 1)`-th summand vanishes at the right endpoint `t = k + 1`. -/
theorem md1NormalizedWaitCDF_eq_sum_of_Icc (ρ : ℝ) (k : ℕ) {t : ℝ}
    (ht0 : (k : ℝ) ≤ t) (ht1 : t ≤ (k : ℝ) + 1) :
    md1NormalizedWaitCDF ρ t =
      (1 - ρ) * ∑ ν ∈ Finset.range (k + 1),
        (ρ * ((ν : ℝ) - t)) ^ ν / (ν.factorial : ℝ) * Real.exp (-ρ * ((ν : ℝ) - t)) := by
  have ht_nn : 0 ≤ t := (Nat.cast_nonneg k).trans ht0
  rw [md1NormalizedWaitCDF_of_nonneg ρ ht_nn]
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · have hfl : Nat.floor ((k : ℝ) + 1) = k + 1 := by
      rw [← Nat.cast_succ, Nat.floor_natCast]
    rw [hfl, Finset.sum_range_succ]
    simp
  · have hfl : Nat.floor t = k :=
      (Nat.floor_eq_iff ht_nn).2 ⟨ht0, by exact_mod_cast ht_lt⟩
    rw [hfl]

/-- Evaluation of `md1NormalizedWaitCDF` on `[0, 1]`. -/
theorem md1NormalizedWaitCDF_of_Icc_zero_one (ρ : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    md1NormalizedWaitCDF ρ t = (1 - ρ) * Real.exp (ρ * t) := by
  rw [md1NormalizedWaitCDF_eq_sum_of_Icc ρ 0 (by simpa using ht0) (by simpa using ht1)]
  simp [mul_comm]

/-- Evaluation of `md1NormalizedWaitCCDF` on `[0, 1]`. -/
theorem md1NormalizedWaitCCDF_of_Icc_zero_one (ρ : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    md1NormalizedWaitCCDF ρ t = 1 - (1 - ρ) * Real.exp (ρ * t) := by
  rw [md1NormalizedWaitCCDF_def, md1NormalizedWaitCDF_of_Icc_zero_one ρ ht0 ht1]

/-- Evaluation of `md1WaitCCDF` on `[0, Ts]` for `0 < Ts`. -/
theorem md1WaitCCDF_of_Icc_zero_self (ρ : ℝ) {Ts T : ℝ}
    (hTs : 0 < Ts) (hT0 : 0 ≤ T) (hT1 : T ≤ Ts) :
    md1WaitCCDF ρ Ts T = 1 - (1 - ρ) * Real.exp (ρ * (T / Ts)) :=
  md1NormalizedWaitCCDF_of_Icc_zero_one ρ (div_nonneg hT0 hTs.le) ((div_le_one hTs).2 hT1)

/-- At `t = 0`, `md1NormalizedWaitCDF ρ 0 = 1 - ρ`. -/
@[simp, grind =]
theorem md1NormalizedWaitCDF_zero (ρ : ℝ) : md1NormalizedWaitCDF ρ 0 = 1 - ρ := by
  simp [md1NormalizedWaitCDF_of_Icc_zero_one ρ le_rfl zero_le_one]

/-- At `t = 0`, `md1NormalizedWaitCCDF ρ 0 = ρ`. -/
@[simp, grind =]
theorem md1NormalizedWaitCCDF_zero (ρ : ℝ) : md1NormalizedWaitCCDF ρ 0 = ρ := by
  simp [md1NormalizedWaitCCDF_def]

/-- At `T = 0`, `md1WaitCDF ρ Ts 0 = 1 - ρ`. -/
@[simp, grind =]
theorem md1WaitCDF_zero (ρ Ts : ℝ) : md1WaitCDF ρ Ts 0 = 1 - ρ := by
  simp [md1WaitCDF_def]

/-- At `T = 0`, `md1WaitCCDF ρ Ts 0 = ρ`. -/
@[simp, grind =]
theorem md1WaitCCDF_zero (ρ Ts : ℝ) : md1WaitCCDF ρ Ts 0 = ρ := by
  simp [md1WaitCCDF_def]

/-- At `t = 1`, `md1NormalizedWaitCDF ρ 1 = (1 - ρ) * Real.exp ρ`. -/
@[simp, grind =]
theorem md1NormalizedWaitCDF_one (ρ : ℝ) :
    md1NormalizedWaitCDF ρ 1 = (1 - ρ) * Real.exp ρ := by
  simpa using md1NormalizedWaitCDF_of_Icc_zero_one ρ zero_le_one le_rfl

/-- At `t = 1`, `md1NormalizedWaitCCDF ρ 1 = 1 - (1 - ρ) * Real.exp ρ`. -/
@[simp, grind =]
theorem md1NormalizedWaitCCDF_one (ρ : ℝ) :
    md1NormalizedWaitCCDF ρ 1 = 1 - (1 - ρ) * Real.exp ρ := by
  simp [md1NormalizedWaitCCDF_def]

/-- Evaluation of `md1NormalizedWaitCDF` on `[1, 2]`. -/
theorem md1NormalizedWaitCDF_of_Icc_one_two (ρ : ℝ) {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    md1NormalizedWaitCDF ρ t =
      (1 - ρ) * (Real.exp (ρ * t) + ρ * (1 - t) * Real.exp (ρ * (t - 1))) := by
  rw [md1NormalizedWaitCDF_eq_sum_of_Icc ρ 1 (by simpa using ht1) (by norm_num; exact ht2)]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero,
    zero_sub, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, neg_mul, one_mul,
    Nat.factorial_one, pow_one]
  ring_nf

/-- Evaluation of `md1NormalizedWaitCCDF` on `[1, 2]`. -/
theorem md1NormalizedWaitCCDF_of_Icc_one_two (ρ : ℝ) {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    md1NormalizedWaitCCDF ρ t =
      1 - (1 - ρ) * (Real.exp (ρ * t) + ρ * (1 - t) * Real.exp (ρ * (t - 1))) := by
  rw [md1NormalizedWaitCCDF_def, md1NormalizedWaitCDF_of_Icc_one_two ρ ht1 ht2]

/-! ### Piecewise delay-differential equation and kink at $t = 1$ -/

private lemma hasDerivAt_exp_linear (a b t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (a * x + b)) (a * Real.exp (a * t + b)) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ a * x + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (a * t + b)).comp t hlin

private def md1Summand (ρ : ℝ) (ν : ℕ) (t : ℝ) : ℝ :=
  (ρ * ((ν : ℝ) - t)) ^ ν / (ν.factorial : ℝ) * Real.exp (-ρ * ((ν : ℝ) - t))

private lemma md1Summand_shift (ρ : ℝ) (m : ℕ) (t : ℝ) :
    md1Summand ρ m (t - 1) =
      (ρ * ((m + 1 : ℕ) - t)) ^ m / (m.factorial : ℝ) *
        Real.exp (-ρ * ((m + 1 : ℕ) - t)) := by
  simp only [md1Summand, Nat.cast_add, Nat.cast_one]
  ring_nf

private lemma hasDerivAt_md1Summand_zero (ρ t : ℝ) :
    HasDerivAt (md1Summand ρ 0) (ρ * md1Summand ρ 0 t) t := by
  have h : md1Summand ρ 0 = fun x : ℝ ↦ Real.exp (ρ * x + 0) := by
    ext x
    simp [md1Summand, mul_comm]
  rw [h]
  have hd := hasDerivAt_exp_linear ρ 0 t
  exact hd.congr_deriv (by simp)

private lemma hasDerivAt_md1Summand_succ (ρ : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (md1Summand ρ (m + 1))
      (ρ * md1Summand ρ (m + 1) t - ρ * md1Summand ρ m (t - 1)) t := by
  let c : ℝ := ((m + 1 : ℕ) : ℝ)
  let u : ℝ → ℝ := fun x ↦ ρ * (c - x)
  have hu : ∀ x, HasDerivAt u (-ρ) x := fun x ↦
    ((hasDerivAt_id x).const_sub c).const_mul ρ |>.congr_deriv (by ring)
  have hp : HasDerivAt (fun x ↦ u x ^ (m + 1) / ((m + 1).factorial : ℝ))
      (((m + 1 : ℕ) : ℝ) * u t ^ m * (-ρ) / ((m + 1).factorial : ℝ)) t :=
    ((hu t).pow (m + 1)).div_const _
  have he : HasDerivAt (fun x ↦ Real.exp (ρ * x + (-ρ * c)))
      (ρ * Real.exp (ρ * t + (-ρ * c))) t :=
    hasDerivAt_exp_linear ρ (-ρ * c) t
  have hfun : md1Summand ρ (m + 1) =
      fun x ↦ (u x ^ (m + 1) / ((m + 1).factorial : ℝ)) * Real.exp (ρ * x + (-ρ * c)) := by
    ext x
    simp only [md1Summand, u, c]
    congr 2
    ring
  rw [hfun]
  have hmul := hp.mul he
  refine hmul.congr_deriv ?_
  rw [md1Summand_shift]
  simp only [u, c, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hexp : Real.exp (ρ * t + -ρ * ((m : ℝ) + 1)) =
      Real.exp (-ρ * ((m : ℝ) + 1 - t)) := by
    ring_nf
  rw [hexp]
  field_simp
  ring

private lemma hasDerivAt_sum_md1Summand (ρ : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x ↦ ∑ ν ∈ Finset.range (k + 1), md1Summand ρ ν x)
      (ρ * (∑ ν ∈ Finset.range (k + 1), md1Summand ρ ν t -
        ∑ m ∈ Finset.range k, md1Summand ρ m (t - 1))) t := by
  induction k with
  | zero =>
    simpa using hasDerivAt_md1Summand_zero ρ t
  | succ k ih =>
    have hfun : (fun x ↦ ∑ ν ∈ Finset.range (k + 2), md1Summand ρ ν x) =
        fun x ↦ (∑ ν ∈ Finset.range (k + 1), md1Summand ρ ν x) + md1Summand ρ (k + 1) x := by
      ext x
      rw [Finset.sum_range_succ]
    rw [hfun]
    have hadd := ih.add (hasDerivAt_md1Summand_succ ρ k t)
    refine hadd.congr_deriv ?_
    simp only [Finset.sum_range_succ]
    ring

/-- On every open unit interval `(k, k + 1)` (`k : ℕ`), `md1NormalizedWaitCDF ρ` is differentiable
and satisfies Erlang's delay-differential equation
`d/dt F(ρ, t) = ρ * (F(ρ, t) - F(ρ, t - 1))`. -/
theorem hasDerivAt_md1NormalizedWaitCDF_of_Ioo (ρ : ℝ) (k : ℕ) {t : ℝ}
    (ht0 : (k : ℝ) < t) (ht1 : t < (k : ℝ) + 1) :
    HasDerivAt (md1NormalizedWaitCDF ρ)
      (ρ * (md1NormalizedWaitCDF ρ t - md1NormalizedWaitCDF ρ (t - 1))) t := by
  have hev : md1NormalizedWaitCDF ρ =ᶠ[𝓝 t]
      fun x ↦ (1 - ρ) * ∑ ν ∈ Finset.range (k + 1), md1Summand ρ ν x := by
    filter_upwards [Ioo_mem_nhds ht0 ht1] with x hx
    exact md1NormalizedWaitCDF_eq_sum_of_Icc ρ k hx.1.le hx.2.le
  have hd := (hasDerivAt_sum_md1Summand ρ k t).const_mul (1 - ρ)
  refine hd.congr_of_eventuallyEq hev |>.congr_deriv ?_
  rw [md1NormalizedWaitCDF_eq_sum_of_Icc ρ k ht0.le ht1.le]
  cases k with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_add] at ht1
    have ht_neg : t - 1 < 0 := by linarith
    simp [md1Summand, md1NormalizedWaitCDF_of_neg ρ ht_neg]
    ring
  | succ m =>
    have htm1_0 : ((m : ℕ) : ℝ) ≤ t - 1 := by
      push_cast at ht0 ⊢
      linarith
    have htm1_1 : t - 1 ≤ ((m : ℕ) : ℝ) + 1 := by
      push_cast at ht1 ⊢
      linarith
    rw [md1NormalizedWaitCDF_eq_sum_of_Icc ρ m htm1_0 htm1_1]
    simp only [md1Summand]
    ring

/-- Unnormalized delay-differential equation: on `(k * Ts, (k + 1) * Ts)` (`0 < Ts`),
`d/dT W(ρ, Ts, T) = (ρ / Ts) * (W(ρ, Ts, T) - W(ρ, Ts, T - Ts))`. -/
theorem hasDerivAt_md1WaitCDF_of_Ioo (ρ : ℝ) {Ts : ℝ} (hTs : 0 < Ts) (k : ℕ) {T : ℝ}
    (hT0 : (k : ℝ) * Ts < T) (hT1 : T < ((k : ℝ) + 1) * Ts) :
    HasDerivAt (md1WaitCDF ρ Ts)
      ((ρ / Ts) * (md1WaitCDF ρ Ts T - md1WaitCDF ρ Ts (T - Ts))) T := by
  have ht0 : (k : ℝ) < T / Ts := (lt_div_iff₀ hTs).2 hT0
  have ht1 : T / Ts < (k : ℝ) + 1 := (div_lt_iff₀ hTs).2 hT1
  have hscale : HasDerivAt (fun x : ℝ ↦ x / Ts) (1 / Ts) T := by
    simpa using (hasDerivAt_id T).div_const Ts
  have hd := (hasDerivAt_md1NormalizedWaitCDF_of_Ioo ρ k ht0 ht1).comp T hscale
  refine hd.congr_deriv ?_
  simp only [md1WaitCDF_def, sub_div, div_self hTs.ne']
  ring

/-- Left derivative of `md1NormalizedWaitCDF ρ` at `t = 1` equals `ρ * (1 - ρ) * Real.exp ρ`. -/
theorem hasDerivWithinAt_md1NormalizedWaitCDF_Iio_one (ρ : ℝ) :
    HasDerivWithinAt (md1NormalizedWaitCDF ρ) (ρ * (1 - ρ) * Real.exp ρ) (Iio 1) 1 := by
  have hd : HasDerivAt (fun x : ℝ ↦ (1 - ρ) * Real.exp (ρ * x + 0))
      (ρ * (1 - ρ) * Real.exp ρ) 1 := by
    have h0 := (hasDerivAt_exp_linear ρ 0 1).const_mul (1 - ρ)
    exact h0.congr_deriv (by simp; ring)
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_
    (by simp [md1NormalizedWaitCDF_of_Icc_zero_one])
  rw [eventuallyEq_nhdsWithin_iff]
  filter_upwards [Ioi_mem_nhds zero_lt_one] with x hx hlt
  simpa using md1NormalizedWaitCDF_of_Icc_zero_one ρ hx.le hlt.le

/-- Right derivative of `md1NormalizedWaitCDF ρ` at `t = 1` equals
`ρ * (1 - ρ) * (Real.exp ρ - 1)`. -/
theorem hasDerivWithinAt_md1NormalizedWaitCDF_Ioi_one (ρ : ℝ) :
    HasDerivWithinAt (md1NormalizedWaitCDF ρ)
      (ρ * (1 - ρ) * (Real.exp ρ - 1)) (Ioi 1) 1 := by
  have hd : HasDerivAt
      (fun x : ℝ ↦
        (1 - ρ) * (Real.exp (ρ * x + 0) + ρ * (1 - x) * Real.exp (ρ * x + (-ρ))))
      (ρ * (1 - ρ) * (Real.exp ρ - 1)) 1 := by
    have h1 := hasDerivAt_exp_linear ρ 0 1
    have h2 : HasDerivAt (fun x : ℝ ↦ ρ * (1 - x)) (-ρ) 1 :=
      ((hasDerivAt_id 1).const_sub (1 : ℝ)).const_mul ρ |>.congr_deriv (by ring)
    have h3 := hasDerivAt_exp_linear ρ (-ρ) 1
    have hcomb := (h1.add (h2.mul h3)).const_mul (1 - ρ)
    exact hcomb.congr_deriv (by simp; ring)
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)] with x hx hgt
    rw [md1NormalizedWaitCDF_of_Icc_one_two ρ hgt.le hx.le]
    ring_nf
  · simp [md1NormalizedWaitCDF_of_Icc_one_two]

/-- At `t = 1`, `md1NormalizedWaitCDF ρ` fails to be differentiable whenever `0 < ρ` and
`ρ < 1`, because its left and right derivatives differ by `ρ * (1 - ρ) > 0`. -/
theorem not_differentiableAt_md1NormalizedWaitCDF_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ¬ DifferentiableAt ℝ (md1NormalizedWaitCDF ρ) 1 := by
  intro hdiff
  have hf' := hasDerivAt_deriv_iff.2 hdiff
  have hL := (hasDerivWithinAt_md1NormalizedWaitCDF_Iio_one ρ).derivWithin
    (uniqueDiffWithinAt_Iio 1)
  have hL' := hf'.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 1)
  have hR := (hasDerivWithinAt_md1NormalizedWaitCDF_Ioi_one ρ).derivWithin
    (uniqueDiffWithinAt_Ioi 1)
  have hR' := hf'.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 1)
  have heq : ρ * (1 - ρ) * Real.exp ρ = ρ * (1 - ρ) * (Real.exp ρ - 1) := by
    linarith
  have hpos : 0 < ρ * (1 - ρ) := mul_pos hρ0 (sub_pos.mpr hρ1)
  linarith

/-- At `t = 1`, `md1NormalizedWaitCCDF ρ` fails to be differentiable whenever `0 < ρ` and
`ρ < 1`. -/
theorem not_differentiableAt_md1NormalizedWaitCCDF_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ¬ DifferentiableAt ℝ (md1NormalizedWaitCCDF ρ) 1 := by
  intro hdiff
  apply not_differentiableAt_md1NormalizedWaitCDF_one hρ0 hρ1
  have hsub : md1NormalizedWaitCDF ρ = fun t ↦ 1 - md1NormalizedWaitCCDF ρ t := by
    ext t
    simp [md1NormalizedWaitCCDF_def]
  rw [hsub]
  exact (differentiableAt_const 1).sub hdiff

/-- At `T = Ts` (`0 < Ts`), `md1WaitCCDF ρ Ts` fails to be differentiable whenever `0 < ρ` and
`ρ < 1`. -/
theorem not_differentiableAt_md1WaitCCDF_self {ρ Ts : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hTs : 0 < Ts) :
    ¬ DifferentiableAt ℝ (md1WaitCCDF ρ Ts) Ts := by
  intro hdiff
  have hf' := hasDerivAt_deriv_iff.2 hdiff
  apply not_differentiableAt_md1NormalizedWaitCCDF_one hρ0 hρ1
  have hcomp : md1NormalizedWaitCCDF ρ = fun t ↦ md1WaitCCDF ρ Ts (Ts * t) := by
    ext t
    simp [md1WaitCCDF_def, mul_div_cancel_left₀ _ hTs.ne']
  rw [hcomp]
  have hd : HasDerivAt (fun t : ℝ ↦ Ts * t) Ts 1 := by
    simpa using (hasDerivAt_id 1).const_mul Ts
  exact (hf'.comp_of_eq 1 hd (mul_one Ts).symm).differentiableAt

/-! ### Curvature on $[0, T_{\mathrm{s}}]$ and $(T_{\mathrm{s}}, 2 T_{\mathrm{s}})$ -/

/-- On `[0, 1]`, `md1NormalizedWaitCCDF ρ` is strictly concave whenever `0 < ρ` and `ρ < 1`. -/
theorem strictConcaveOn_md1NormalizedWaitCCDF_Icc_zero_one
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    StrictConcaveOn ℝ (Icc 0 1) (md1NormalizedWaitCCDF ρ) := by
  let g : ℝ → ℝ := fun t ↦ 1 - (1 - ρ) * Real.exp (ρ * t + 0)
  have hg_cont : Continuous g := by fun_prop
  have hg'_deriv : ∀ t, HasDerivAt g (-(1 - ρ) * ρ * Real.exp (ρ * t)) t := fun t ↦ by
    refine ((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_exp_linear ρ 0 t).const_mul (1 - ρ))).congr_deriv ?_
    simp
    ring
  have hg_sc : StrictConcaveOn ℝ univ g :=
    strictConcaveOn_of_deriv2_neg convex_univ hg_cont.continuousOn fun t _ ↦ by
      have hd1 : deriv g = fun x ↦ -(1 - ρ) * ρ * Real.exp (ρ * x + 0) := by
        ext x
        simpa using (hg'_deriv x).deriv
      have hd2 : HasDerivAt (deriv g) (-(1 - ρ) * ρ ^ 2 * Real.exp (ρ * t)) t := by
        rw [hd1]
        refine ((hasDerivAt_exp_linear ρ 0 t).const_mul (-(1 - ρ) * ρ)).congr_deriv ?_
        simp
        ring
      rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hd2.deriv]
      have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
      have hpos : 0 < (1 - ρ) * ρ ^ 2 * Real.exp (ρ * t) := by positivity
      linarith
  have hg_sub : StrictConcaveOn ℝ (Icc 0 1) g :=
    ⟨convex_Icc 0 1, fun x _ y _ hxy a b ha hb hab ↦
      hg_sc.2 (mem_univ x) (mem_univ y) hxy ha hb hab⟩
  refine hg_sub.congr ?_
  intro t ht
  simpa [g] using (md1NormalizedWaitCCDF_of_Icc_zero_one ρ ht.1 ht.2).symm

/-- On `[0, Ts]` (`0 < Ts`), `md1WaitCCDF ρ Ts` is strictly concave whenever `0 < ρ` and
`ρ < 1`. -/
theorem strictConcaveOn_md1WaitCCDF_Icc_zero_self {ρ Ts : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hTs : 0 < Ts) :
    StrictConcaveOn ℝ (Icc 0 Ts) (md1WaitCCDF ρ Ts) := by
  refine ⟨convex_Icc 0 Ts, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hx' : x / Ts ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx.1 hTs.le, (div_le_one hTs).2 hx.2⟩
  have hy' : y / Ts ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hy.1 hTs.le, (div_le_one hTs).2 hy.2⟩
  have hxy' : x / Ts ≠ y / Ts := fun h ↦ hxy ((div_left_inj₀ hTs.ne').1 h)
  have hsc := (strictConcaveOn_md1NormalizedWaitCCDF_Icc_zero_one hρ0 hρ1).2 hx' hy' hxy' ha hb hab
  simpa [md1WaitCCDF_def, add_div, mul_div_assoc] using hsc

private def md1SecondBranch (ρ t : ℝ) : ℝ :=
  1 - (1 - ρ) * (Real.exp (ρ * t + 0) + ρ * (1 - t) * Real.exp (ρ * t + (-ρ)))

private def md1SecondBranchDeriv (ρ t : ℝ) : ℝ :=
  -(1 - ρ) * ρ * Real.exp (ρ * t + (-ρ)) * (Real.exp ρ - 1 + ρ * (1 - t))

private def md1SecondBranchDeriv2 (ρ t : ℝ) : ℝ :=
  -(1 - ρ) * ρ ^ 2 * Real.exp (ρ * (t - 1)) * (Real.exp ρ - 2 - ρ * (t - 1))

private lemma hasDerivAt_md1SecondBranch (ρ t : ℝ) :
    HasDerivAt (md1SecondBranch ρ) (md1SecondBranchDeriv ρ t) t := by
  have h1 := hasDerivAt_exp_linear ρ 0 t
  have h2 : HasDerivAt (fun x : ℝ ↦ ρ * (1 - x)) (-ρ) t :=
    ((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul ρ |>.congr_deriv (by ring)
  have h3 := hasDerivAt_exp_linear ρ (-ρ) t
  have hcomb := (hasDerivAt_const t (1 : ℝ)).sub ((h1.add (h2.mul h3)).const_mul (1 - ρ))
  refine hcomb.congr_deriv ?_
  simp only [md1SecondBranchDeriv]
  have hexp : Real.exp (ρ * t + 0) = Real.exp ρ * Real.exp (ρ * t + (-ρ)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp]
  ring

private lemma hasDerivAt_md1SecondBranchDeriv (ρ t : ℝ) :
    HasDerivAt (md1SecondBranchDeriv ρ) (md1SecondBranchDeriv2 ρ t) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -(1 - ρ) * ρ * Real.exp (ρ * x + (-ρ)))
      (-(1 - ρ) * ρ * (ρ * Real.exp (ρ * t + (-ρ)))) t :=
    (hasDerivAt_exp_linear ρ (-ρ) t).const_mul (-(1 - ρ) * ρ)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp ρ - 1 + ρ * (1 - x)) (-ρ) t := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    exact ((hasDerivAt_const t (Real.exp ρ - 1)).add (hsub.const_mul ρ)).congr_deriv (by ring)
  refine (h1.mul h2).congr_deriv ?_
  simp only [md1SecondBranchDeriv2]
  have hexp : Real.exp (ρ * t + (-ρ)) = Real.exp (ρ * (t - 1)) := by
    ring_nf
  rw [hexp]
  ring

/-- On the open interval `(1, 2)`, the second derivative of `md1NormalizedWaitCCDF ρ` equals
`-(1 - ρ) * ρ ^ 2 * Real.exp (ρ * (t - 1)) * (Real.exp ρ - 2 - ρ * (t - 1))`. -/
theorem hasDerivAt_deriv_md1NormalizedWaitCCDF_of_Ioo_one_two (ρ : ℝ) {t : ℝ}
    (ht1 : 1 < t) (ht2 : t < 2) :
    HasDerivAt (deriv (md1NormalizedWaitCCDF ρ))
      (-(1 - ρ) * ρ ^ 2 * Real.exp (ρ * (t - 1)) * (Real.exp ρ - 2 - ρ * (t - 1))) t := by
  have hev_deriv : deriv (md1NormalizedWaitCCDF ρ) =ᶠ[𝓝 t] md1SecondBranchDeriv ρ := by
    filter_upwards [Ioo_mem_nhds ht1 ht2] with x hx
    have hev : md1NormalizedWaitCCDF ρ =ᶠ[𝓝 x] md1SecondBranch ρ := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [md1NormalizedWaitCCDF_of_Icc_one_two ρ hy.1.le hy.2.le, md1SecondBranch]
      ring_nf
    rw [hev.deriv_eq, (hasDerivAt_md1SecondBranch ρ x).deriv]
  exact (hasDerivAt_md1SecondBranchDeriv ρ t).congr_of_eventuallyEq hev_deriv

/-- For `Real.log 2 < ρ < 1`, the threshold `1 + (Real.exp ρ - 2) / ρ` lies strictly between `1`
and `2`. -/
theorem one_lt_add_exp_sub_two_div_lt_two {ρ : ℝ} (hρ_low : Real.log 2 < ρ) (hρ1 : ρ < 1) :
    1 < 1 + (Real.exp ρ - 2) / ρ ∧ 1 + (Real.exp ρ - 2) / ρ < 2 := by
  have hρ0 : 0 < ρ := (Real.log_pos one_lt_two).trans hρ_low
  have hexp_gt : 2 < Real.exp ρ := by
    simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr hρ_low
  have hleft : 1 < 1 + (Real.exp ρ - 2) / ρ := by
    linarith [div_pos (sub_pos.mpr hexp_gt) hρ0]
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (sub_nonneg.mpr hρ1.le) hρ0.le (by ring)
  have hexp_bound : Real.exp ρ ≤ 1 + (Real.exp 1 - 1) * ρ := by
    simp only [smul_eq_mul, mul_zero, mul_one, Real.exp_zero, zero_add] at hconv
    linarith
  have hexp1_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp_lt : Real.exp ρ < 2 + ρ := by
    have hmul : (Real.exp 1 - 2) * ρ < 1 := by
      nlinarith
    linarith
  have hdiv : (Real.exp ρ - 2) / ρ < 1 := (div_lt_one hρ0).2 (by linarith)
  exact ⟨hleft, by linarith⟩

/-- Whenever `Real.log 2 < ρ < 1`, `md1NormalizedWaitCCDF ρ` is strictly concave on
`[1, 1 + (Real.exp ρ - 2) / ρ]`. -/
theorem strictConcaveOn_md1NormalizedWaitCCDF_Icc_one
    {ρ : ℝ} (hρ_low : Real.log 2 < ρ) (hρ1 : ρ < 1) :
    StrictConcaveOn ℝ (Icc 1 (1 + (Real.exp ρ - 2) / ρ)) (md1NormalizedWaitCCDF ρ) := by
  have hρ0 : 0 < ρ := (Real.log_pos one_lt_two).trans hρ_low
  obtain ⟨_, hb_lt⟩ := one_lt_add_exp_sub_two_div_lt_two hρ_low hρ1
  set b : ℝ := 1 + (Real.exp ρ - 2) / ρ
  have hsub : Icc 1 b ⊆ Icc 1 2 := Icc_subset_Icc_right hb_lt.le
  have hcont : ContinuousOn (md1NormalizedWaitCCDF ρ) (Icc 1 b) := by
    have hcont2 : ContinuousOn (md1SecondBranch ρ) (Icc 1 2) := by
      unfold md1SecondBranch
      fun_prop
    refine (hcont2.congr fun t ht ↦ ?_).mono hsub
    rw [md1NormalizedWaitCCDF_of_Icc_one_two ρ ht.1 ht.2, md1SecondBranch]
    ring_nf
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 1 b) hcont ?_
  intro t ht
  rw [interior_Icc] at ht
  have ht2 : t < 2 := ht.2.trans hb_lt
  have hd2 := hasDerivAt_deriv_md1NormalizedWaitCCDF_of_Ioo_one_two ρ ht.1 ht2
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hd2.deriv]
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hpos1 : 0 < (1 - ρ) * ρ ^ 2 * Real.exp (ρ * (t - 1)) := by positivity
  have hpos2 : 0 < Real.exp ρ - 2 - ρ * (t - 1) := by
    have hlt : ρ * (t - 1) < Real.exp ρ - 2 := by
      rw [mul_comm]
      exact (lt_div_iff₀ hρ0).1 (by linarith [ht.2])
    linarith
  nlinarith

/-- Whenever `Real.log 2 < ρ < 1`, `md1NormalizedWaitCCDF ρ` is not convex on `[1, ∞)`. -/
theorem not_convexOn_md1NormalizedWaitCCDF_Ici_one
    {ρ : ℝ} (hρ_low : Real.log 2 < ρ) (hρ1 : ρ < 1) :
    ¬ ConvexOn ℝ (Ici 1) (md1NormalizedWaitCCDF ρ) := by
  intro hconv
  obtain ⟨hb_gt, _⟩ := one_lt_add_exp_sub_two_div_lt_two hρ_low hρ1
  set b : ℝ := 1 + (Real.exp ρ - 2) / ρ
  have hsc := (strictConcaveOn_md1NormalizedWaitCCDF_Icc_one hρ_low hρ1).2
    (mem_Icc.2 ⟨le_rfl, hb_gt.le⟩) (mem_Icc.2 ⟨hb_gt.le, le_rfl⟩) hb_gt.ne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hcv := hconv.2 (mem_Ici.2 le_rfl) (mem_Ici.2 hb_gt.le)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  linarith

/-- Whenever `Real.log 2 < ρ < 1` and `0 < Ts`, `md1WaitCCDF ρ Ts` is not convex on `[Ts, ∞)`. -/
theorem not_convexOn_md1WaitCCDF_Ici
    {ρ Ts : ℝ} (hρ_low : Real.log 2 < ρ) (hρ1 : ρ < 1) (hTs : 0 < Ts) :
    ¬ ConvexOn ℝ (Ici Ts) (md1WaitCCDF ρ Ts) := by
  intro hconv
  apply not_convexOn_md1NormalizedWaitCCDF_Ici_one hρ_low hρ1
  refine ⟨convex_Ici 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx' : Ts * x ∈ Ici Ts := le_mul_of_one_le_right hTs.le hx
  have hy' : Ts * y ∈ Ici Ts := le_mul_of_one_le_right hTs.le hy
  have hcv := hconv.2 hx' hy' ha hb hab
  have h1 : (a * (Ts * x) + b * (Ts * y)) / Ts = a * x + b * y := by
    field_simp
  simpa [md1WaitCCDF_def, h1, mul_div_cancel_left₀ x hTs.ne',
    mul_div_cancel_left₀ y hTs.ne'] using hcv

end ProbabilityTheory

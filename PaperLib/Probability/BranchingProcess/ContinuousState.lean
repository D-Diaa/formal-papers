/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Process.Adapted

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Alpha-Stable Continuous-State Branching Processes and Lamperti Time-Change Clocks

This module develops the analytical and probabilistic foundations (under standard Lean axioms) of
`α`-stable continuous-state branching processes (CSBPs) and additive-functional Lamperti clock
inverses:

1. **Power branching mechanism and cumulant semigroup
   (`PaperLib.ProbabilityTheory.stableBranchingMechanism`,
   `PaperLib.ProbabilityTheory.stableCSBPCumulant`)**:
   explicit Bernoulli–Riccati cumulant flow `u_t(λ) = (λ^{1 - α} + b t)^{1 / (1 - α)}` for `α > 1`
   and `b ≥ 0`, initial condition `u_0(λ) = λ`, exact semigroup law `u_s(u_t(λ)) = u_{s + t}(λ)`,
   scaling homogeneity, and exact autonomous differential equation
   `∂_t u_t(λ) = -(b / (α - 1)) u_t(λ)^α` (specializing for `b = (α - 1) c` to
   `∂_t u_t(λ) = -ψ_{α, c}(u_t(λ))` with `ψ_{α, c}(λ) = c λ^α`).
2. **Extinction-time survival law (`PaperLib.ProbabilityTheory.stableCSBPSurvivalProb`,
   `PaperLib.ProbabilityTheory.tendsto_stableCSBPCumulant_atTop`)**:
   high-frequency limit `lim_{λ → ∞} u_t(λ) = (b t)^{1 / (1 - α)}` for `b > 0, t > 0` and the
   resulting survival probability formula `1 - exp(-y₀ (b t)^{-1 / (α - 1)})` (guarded to equal `1`
   for `y₀ > 0` at the `b = 0` or `t = 0` boundary).
3. **Filtered `α`-stable CSBP characterization (`PaperLib.ProbabilityTheory.IsAlphaStableCSBP`)**:
   conditional Laplace-transform characterization on filtered probability spaces for `1 < α ≤ 2`
   (including the `α = 2` Feller branching diffusion), unconditional Laplace identity,
   non-degenerate zero-rate realization, and a dominated-convergence non-conservativity obstruction
   for the `α < 1` Bernoulli formula.
4. **Generalized right-continuous additive-functional clock inverse
   (`PaperLib.ProbabilityTheory.rightContClockInv`)**:
   `s(t) = inf {r ≥ 0 : t < A(r)}` in `ℝ≥0∞`, monotonicity, Galois hitting-time bounds,
   right-continuity `ContinuousWithinAt (rightContClockInv A) (Ici t₀) t₀`, and exact bijection
   identities for continuous strictly increasing unbounded clocks `A` with `A(0) = 0`.

## Main definitions

* `PaperLib.ProbabilityTheory.stableBranchingMechanism`: power branching mechanism `c * λ ^ α` on
  `[0, ∞)`.
* `PaperLib.ProbabilityTheory.stableCSBPCumulant`: explicit cumulant semigroup `u_t(λ)` for an
  `α`-stable CSBP.
* `PaperLib.ProbabilityTheory.stableCSBPSurvivalProb`: extinction-time survival probability formula
  `1 - exp(-y₀ (b t)^{-1 / (α - 1)})` for `b > 0, t > 0` (and `1` for `y₀ > 0` when `b = 0` or
  `t = 0`).
* `PaperLib.ProbabilityTheory.IsAlphaStableCSBP`: filtered conditional Laplace-transform predicate
  characterizing an `α`-stable CSBP for `1 < α ≤ 2`.
* `PaperLib.ProbabilityTheory.rightContClockInv`: generalized right-continuous inverse
  `s(t) = inf {r ≥ 0 : t < A(r)}` in `ℝ≥0∞`.

## Main results

* `PaperLib.ProbabilityTheory.stableCSBPCumulant_zero_time`,
  `PaperLib.ProbabilityTheory.stableCSBPCumulant_pos`,
  `PaperLib.ProbabilityTheory.stableCSBPCumulant_semigroup`,
  `PaperLib.ProbabilityTheory.stableCSBPCumulant_scale`: initial condition, strict positivity,
  exact semigroup law, and scaling homogeneity for `stableCSBPCumulant`.
* `PaperLib.ProbabilityTheory.hasDerivAt_stableCSBPCumulant`,
  `PaperLib.ProbabilityTheory.hasDerivAt_stableCSBPCumulant_branching`: autonomous
  Riccati–Bernoulli and branching-mechanism ODEs for `stableCSBPCumulant`.
* `PaperLib.ProbabilityTheory.tendsto_stableCSBPCumulant_atTop`,
  `PaperLib.ProbabilityTheory.tendsto_one_sub_exp_stableCSBPCumulant`,
  `PaperLib.ProbabilityTheory.tendsto_one_sub_exp_stableCSBPCumulant_of_nonneg`: high-frequency
  cumulant and survival-probability limits as `λ → ∞`.
* `PaperLib.ProbabilityTheory.IsAlphaStableCSBP.integral_exp_neg_mul`,
  `PaperLib.ProbabilityTheory.isAlphaStableCSBP_const_zeroRate`,
  `PaperLib.ProbabilityTheory.not_forall_integral_exp_neg_eq_exp_sublinear`: unconditional Laplace
  identity, zero-rate realization (covering `1 < α ≤ 2`), and `α < 1` non-conservativity
  obstruction.
* `PaperLib.ProbabilityTheory.rightContClockInv_mono`,
  `PaperLib.ProbabilityTheory.rightContClockInv_of_lt_zero`,
  `PaperLib.ProbabilityTheory.rightContClockInv_le_of_lt`,
  `PaperLib.ProbabilityTheory.le_rightContClockInv_of_le`,
  `PaperLib.ProbabilityTheory.lt_apply_of_rightContClockInv_lt`,
  `PaperLib.ProbabilityTheory.continuousWithinAt_rightContClockInv_Ici`,
  `PaperLib.ProbabilityTheory.rightContClockInv_eq_of_strictMono`,
  `PaperLib.ProbabilityTheory.exists_rightContClockInv_eq_of_tendsto`: monotonicity, boundary
  vanishing, Galois bounds, right-continuity, left-inverse identity, and surjectivity of
  `rightContClockInv`.

## References

* J. Bertoin, *Lévy Processes* (1996), Cambridge Tracts in Mathematics 121, Ch. VII & Ch. VIII, ISBN
  0-521-56243-0.
* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications: Introductory Lectures* (2014),
  Universitext, Ch. 12, §12.1–§12.3, doi:10.1007/978-3-642-37632-0, ISBN 978-3-642-37631-3.
* [O. Kallenberg, *Foundations of modern probability*][kallenberg2021] (2021), Probability Theory
  and Stochastic Modelling 99, Ch. 8, Ch. 10 & Ch. 19, doi:10.1007/978-3-030-61871-1, ISBN
  978-3-030-61870-4.

## Tags

branching process, continuous-state branching process, cumulant semigroup, Lamperti time change
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Power Branching Mechanism and Cumulant Semigroup -/

/-- Power branching mechanism `ψ_{α, c}(λ) = c λ^α` on `[0, ∞)` (extended by `0` on `(-∞, 0)`). -/
def stableBranchingMechanism (α c lam : ℝ) : ℝ :=
  if 0 ≤ lam then c * lam ^ α else 0

/-- Definitional unfolding of `stableBranchingMechanism`. -/
theorem stableBranchingMechanism_def (α c lam : ℝ) :
    stableBranchingMechanism α c lam = if 0 ≤ lam then c * lam ^ α else 0 := by
  rfl

/-- Evaluation of `stableBranchingMechanism` on `[0, ∞)`. -/
@[simp, grind =]
theorem stableBranchingMechanism_of_nonneg (α c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    stableBranchingMechanism α c lam = c * lam ^ α := by
  simp [stableBranchingMechanism, hlam]

/-- Cumulant flow `u_t(λ) = (λ^{1 - α} + b t)^{1 / (1 - α)}` for an `α`-stable continuous-state
branching process (`α > 1`, `b ≥ 0`, `t ≥ 0`, `λ > 0`; `0` outside the domain). -/
def stableCSBPCumulant (α b t lam : ℝ) : ℝ :=
  if 0 < lam ∧ 0 ≤ t ∧ 1 < α ∧ 0 ≤ b then
    (lam ^ (1 - α) + b * t) ^ (1 / (1 - α))
  else 0

/-- Definitional unfolding of `stableCSBPCumulant`. -/
theorem stableCSBPCumulant_def (α b t lam : ℝ) :
    stableCSBPCumulant α b t lam =
      if 0 < lam ∧ 0 ≤ t ∧ 1 < α ∧ 0 ≤ b then
        (lam ^ (1 - α) + b * t) ^ (1 / (1 - α))
      else 0 := by
  rfl

/-- Evaluation of `stableCSBPCumulant` on its valid parameter domain. -/
@[simp, grind =]
theorem stableCSBPCumulant_of_domain {α b t lam : ℝ} (hα : 1 < α) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hlam : 0 < lam) :
    stableCSBPCumulant α b t lam = (lam ^ (1 - α) + b * t) ^ (1 / (1 - α)) := by
  simp [stableCSBPCumulant, hlam, ht, hα, hb]

/-- Initial condition `u_0(λ) = λ` for `α > 1`, `b ≥ 0`, and `λ > 0`. -/
@[grind =]
theorem stableCSBPCumulant_zero_time {α b lam : ℝ} (hα : 1 < α) (hb : 0 ≤ b) (hlam : 0 < lam) :
    stableCSBPCumulant α b 0 lam = lam := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.ne
  rw [stableCSBPCumulant_of_domain hα hb le_rfl hlam, mul_zero, add_zero,
    ← rpow_mul hlam.le, mul_one_div_cancel h1α, rpow_one]

/-- Strict positivity `0 < u_t(λ)` on the valid parameter domain. -/
theorem stableCSBPCumulant_pos {α b t lam : ℝ} (hα : 1 < α) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hlam : 0 < lam) :
    0 < stableCSBPCumulant α b t lam := by
  rw [stableCSBPCumulant_of_domain hα hb ht hlam]
  have hbase : 0 < lam ^ (1 - α) + b * t :=
    add_pos_of_pos_of_nonneg (rpow_pos_of_pos hlam _) (mul_nonneg hb ht)
  exact rpow_pos_of_pos hbase _

/-- Exact semigroup property `u_s(u_t(λ)) = u_{s + t}(λ)` for `s, t ≥ 0` and `λ > 0`. -/
theorem stableCSBPCumulant_semigroup {α b s t lam : ℝ} (hα : 1 < α) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hlam : 0 < lam) :
    stableCSBPCumulant α b s (stableCSBPCumulant α b t lam) =
      stableCSBPCumulant α b (s + t) lam := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.ne
  have hut_pos := stableCSBPCumulant_pos hα hb ht hlam
  rw [stableCSBPCumulant_of_domain hα hb hs hut_pos,
    stableCSBPCumulant_of_domain hα hb ht hlam,
    stableCSBPCumulant_of_domain hα hb (add_nonneg hs ht) hlam]
  have hbase_nn : 0 ≤ lam ^ (1 - α) + b * t :=
    add_nonneg (rpow_nonneg hlam.le _) (mul_nonneg hb ht)
  rw [← rpow_mul hbase_nn, one_div_mul_cancel h1α, rpow_one]
  congr 1
  ring

/-- Self-similarity scaling `u_{a^{α - 1} t}(λ / a) = u_t(λ) / a` for `a > 0`. -/
theorem stableCSBPCumulant_scale {α b t lam a : ℝ} (hα : 1 < α) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hlam : 0 < lam) (ha : 0 < a) :
    stableCSBPCumulant α b (a ^ (α - 1) * t) (lam / a) =
      stableCSBPCumulant α b t lam / a := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.ne
  have hat : 0 ≤ a ^ (α - 1) * t := mul_nonneg (rpow_nonneg ha.le _) ht
  rw [stableCSBPCumulant_of_domain hα hb hat (div_pos hlam ha),
    stableCSBPCumulant_of_domain hα hb ht hlam, div_rpow hlam.le ha.le]
  have ha_pow : (a ^ (1 - α))⁻¹ = a ^ (α - 1) := by
    rw [← rpow_neg ha.le, neg_sub]
  have hinside : lam ^ (1 - α) / a ^ (1 - α) + b * (a ^ (α - 1) * t) =
      a ^ (α - 1) * (lam ^ (1 - α) + b * t) := by
    rw [div_eq_mul_inv, ha_pow]
    ring
  have hbase_pos : 0 < lam ^ (1 - α) + b * t :=
    add_pos_of_pos_of_nonneg (rpow_pos_of_pos hlam _) (mul_nonneg hb ht)
  rw [hinside, mul_rpow (rpow_nonneg ha.le _) hbase_pos.le, ← rpow_mul ha.le]
  have hexp : (α - 1) * (1 / (1 - α)) = -1 := by
    have : α - 1 = -(1 - α) := by ring
    rw [this, neg_mul, mul_one_div_cancel h1α]
  rw [hexp, rpow_neg_one, inv_mul_eq_div]

/-- Autonomous Riccati–Bernoulli ODE `∂_t u_t(λ) = -(b / (α - 1)) u_t(λ)^α` for `t > 0`. -/
theorem hasDerivAt_stableCSBPCumulant {α b t lam : ℝ} (hα : 1 < α) (hb : 0 ≤ b) (ht : 0 < t)
    (hlam : 0 < lam) :
    HasDerivAt (fun s ↦ stableCSBPCumulant α b s lam)
      (-(b / (α - 1)) * stableCSBPCumulant α b t lam ^ α) t := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.ne
  have hbase_pos : 0 < lam ^ (1 - α) + b * t :=
    add_pos_of_pos_of_nonneg (rpow_pos_of_pos hlam _) (mul_nonneg hb ht.le)
  have hlin : HasDerivAt (fun s : ℝ ↦ lam ^ (1 - α) + b * s) b t := by
    simpa using (hasDerivAt_id t).const_mul b |>.const_add (lam ^ (1 - α))
  have hrpow := hlin.rpow_const (Or.inl hbase_pos.ne') (p := 1 / (1 - α))
  have hcongr : (fun s ↦ stableCSBPCumulant α b s lam) =ᶠ[𝓝 t]
      (fun s ↦ (lam ^ (1 - α) + b * s) ^ (1 / (1 - α))) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact stableCSBPCumulant_of_domain hα hb hs.le hlam
  refine (hrpow.congr_of_eventuallyEq hcongr).congr_deriv ?_
  rw [stableCSBPCumulant_of_domain hα hb ht.le hlam, ← rpow_mul hbase_pos.le]
  have hexp : 1 / (1 - α) - 1 = (1 / (1 - α)) * α := by
    field_simp [h1α]
    ring
  have hcoef : b * (1 / (1 - α)) = -(b / (α - 1)) := by
    have : 1 - α = -(α - 1) := by ring
    rw [this, one_div_neg_eq_neg_one_div]
    ring
  rw [hexp, hcoef]

/-- Branching-mechanism ODE `∂_t u_t(λ) = -ψ_{α, c}(u_t(λ))` when `b = (α - 1) c` (`c ≥ 0`). -/
theorem hasDerivAt_stableCSBPCumulant_branching {α c t lam : ℝ} (hα : 1 < α) (hc : 0 ≤ c)
    (ht : 0 < t) (hlam : 0 < lam) :
    HasDerivAt (fun s ↦ stableCSBPCumulant α ((α - 1) * c) s lam)
      (-stableBranchingMechanism α c (stableCSBPCumulant α ((α - 1) * c) t lam)) t := by
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα
  have hb : 0 ≤ (α - 1) * c := mul_nonneg hα_sub.le hc
  have hu_pos := stableCSBPCumulant_pos hα hb ht.le hlam
  rw [stableBranchingMechanism_of_nonneg α c hu_pos.le]
  refine (hasDerivAt_stableCSBPCumulant hα hb ht hlam).congr_deriv ?_
  have : (α - 1) * c / (α - 1) = c := mul_div_cancel_left₀ c hα_sub.ne'
  rw [this, neg_mul]

/-! ### 2. Extinction-Time Survival Law -/

/-- Survival probability `P(ζ > t)` of an `α`-stable CSBP started from `y₀ ≥ 0` at time `t ≥ 0`:
`1 - exp(-y₀ (b t)^{-1 / (α - 1)})` when `b > 0` and `t > 0`, and `1` when `b = 0` or `t = 0`
with `y₀ > 0` (extended by `0` when `y₀ ≤ 0` at the `b = 0` or `t = 0` boundary, avoiding the
totalization `0 ^ neg = 0`). -/
def stableCSBPSurvivalProb (α b y₀ t : ℝ) : ℝ :=
  if 0 < b ∧ 0 < t then
    1 - Real.exp (-y₀ * (b * t) ^ (-(1 / (α - 1))))
  else if 0 < y₀ then 1 else 0

/-- Definitional unfolding of `stableCSBPSurvivalProb`. -/
theorem stableCSBPSurvivalProb_def (α b y₀ t : ℝ) :
    stableCSBPSurvivalProb α b y₀ t =
      if 0 < b ∧ 0 < t then
        1 - Real.exp (-y₀ * (b * t) ^ (-(1 / (α - 1))))
      else if 0 < y₀ then 1 else 0 := by
  rfl

/-- Evaluation of `stableCSBPSurvivalProb` for strictly positive rate `b > 0` and time `t > 0`. -/
@[simp, grind =]
theorem stableCSBPSurvivalProb_of_pos (α : ℝ) {b : ℝ} (y₀ : ℝ) {t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    stableCSBPSurvivalProb α b y₀ t = 1 - Real.exp (-y₀ * (b * t) ^ (-(1 / (α - 1)))) := by
  simp [stableCSBPSurvivalProb, hb, ht]

/-- Boundary evaluation of `stableCSBPSurvivalProb` at `t = 0`: `1` for `y₀ > 0` and `0` for
`y₀ ≤ 0`. -/
@[simp, grind =]
theorem stableCSBPSurvivalProb_zero_time (α b y₀ : ℝ) :
    stableCSBPSurvivalProb α b y₀ 0 = if 0 < y₀ then 1 else 0 := by
  simp [stableCSBPSurvivalProb]

/-- Boundary evaluation of `stableCSBPSurvivalProb` at zero branching rate `b = 0`: `1` for
`y₀ > 0` and `0` for `y₀ ≤ 0`. -/
@[simp, grind =]
theorem stableCSBPSurvivalProb_zero_rate (α y₀ t : ℝ) :
    stableCSBPSurvivalProb α 0 y₀ t = if 0 < y₀ then 1 else 0 := by
  simp [stableCSBPSurvivalProb]

/-- Nonnegativity of `stableCSBPSurvivalProb` whenever `y₀ ≥ 0`. -/
theorem stableCSBPSurvivalProb_nonneg (α b : ℝ) {y₀ : ℝ} (hy₀ : 0 ≤ y₀) (t : ℝ) :
    0 ≤ stableCSBPSurvivalProb α b y₀ t := by
  by_cases hbt : 0 < b ∧ 0 < t
  · rw [stableCSBPSurvivalProb_of_pos α y₀ hbt.1 hbt.2, sub_nonneg, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy₀)
      (rpow_nonneg (mul_pos hbt.1 hbt.2).le _)
  · simp only [stableCSBPSurvivalProb, hbt, ↓reduceIte]
    split_ifs <;> norm_num

/-- Upper bound `stableCSBPSurvivalProb α b y₀ t ≤ 1`. -/
theorem stableCSBPSurvivalProb_le_one (α b y₀ t : ℝ) :
    stableCSBPSurvivalProb α b y₀ t ≤ 1 := by
  by_cases hbt : 0 < b ∧ 0 < t
  · rw [stableCSBPSurvivalProb_of_pos α y₀ hbt.1 hbt.2]
    linarith [Real.exp_pos (-y₀ * (b * t) ^ (-(1 / (α - 1))))]
  · simp only [stableCSBPSurvivalProb, hbt, ↓reduceIte]
    split_ifs <;> norm_num

/-- High-frequency cumulant limit `lim_{λ → ∞} u_t(λ) = (b t)^{-1 / (α - 1)}` for `α > 1`, `b > 0`,
and `t > 0`. -/
theorem tendsto_stableCSBPCumulant_atTop {α b t : ℝ} (hα : 1 < α) (hb : 0 < b) (ht : 0 < t) :
    Tendsto (fun lam : ℝ ↦ stableCSBPCumulant α b t lam) atTop
      (𝓝 ((b * t) ^ (-(1 / (α - 1))))) := by
  have hbt_pos : 0 < b * t := mul_pos hb ht
  have hpow0 : Tendsto (fun lam : ℝ ↦ lam ^ (1 - α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
      rw [neg_sub])
  have hinside : Tendsto (fun lam : ℝ ↦ lam ^ (1 - α) + b * t) atTop (𝓝 (b * t)) := by
    simpa [zero_add] using hpow0.add_const (b * t)
  have hrpow : Tendsto (fun lam : ℝ ↦ (lam ^ (1 - α) + b * t) ^ (1 / (1 - α))) atTop
      (𝓝 ((b * t) ^ (1 / (1 - α)))) :=
    (continuousAt_rpow_const (b * t) (1 / (1 - α)) (Or.inl hbt_pos.ne')).tendsto.comp hinside
  have hexp : 1 / (1 - α) = -(1 / (α - 1)) := by
    have : 1 - α = -(α - 1) := by ring
    rw [this, one_div_neg_eq_neg_one_div]
  rw [← hexp]
  refine hrpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact (stableCSBPCumulant_of_domain hα hb.le ht.le hlam).symm

/-- Laplace-transform survival limit for `b > 0` and `t > 0`:
`lim_{λ → ∞} (1 - exp(-y₀ u_t(λ))) = stableCSBPSurvivalProb α b y₀ t`. -/
theorem tendsto_one_sub_exp_stableCSBPCumulant {α b y₀ t : ℝ} (hα : 1 < α) (hb : 0 < b)
    (ht : 0 < t) :
    Tendsto (fun lam : ℝ ↦ 1 - Real.exp (-y₀ * stableCSBPCumulant α b t lam)) atTop
      (𝓝 (stableCSBPSurvivalProb α b y₀ t)) := by
  rw [stableCSBPSurvivalProb_of_pos α y₀ hb ht]
  exact tendsto_const_nhds.sub
    (Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_stableCSBPCumulant_atTop hα hb ht).const_mul (-y₀)))

/-- Laplace-transform survival limit across all non-negative parameters `b ≥ 0`, `t ≥ 0`, `y₀ ≥ 0`,
including the boundary `b = 0` or `t = 0`. -/
theorem tendsto_one_sub_exp_stableCSBPCumulant_of_nonneg {α b y₀ t : ℝ} (hα : 1 < α)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hy₀ : 0 ≤ y₀) :
    Tendsto (fun lam : ℝ ↦ 1 - Real.exp (-y₀ * stableCSBPCumulant α b t lam)) atTop
      (𝓝 (stableCSBPSurvivalProb α b y₀ t)) := by
  by_cases hbt : 0 < b ∧ 0 < t
  · exact tendsto_one_sub_exp_stableCSBPCumulant hα hbt.1 hbt.2
  · have hbt_zero : b * t = 0 := by
      rcases lt_or_eq_of_le hb with hb_pos | rfl
      · rcases lt_or_eq_of_le ht with ht_pos | rfl
        · exact False.elim (hbt ⟨hb_pos, ht_pos⟩)
        · ring
      · ring
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.ne
    have hcongr : (fun lam : ℝ ↦ 1 - Real.exp (-y₀ * stableCSBPCumulant α b t lam)) =ᶠ[atTop]
        (fun lam : ℝ ↦ 1 - Real.exp (-y₀ * lam)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      rw [stableCSBPCumulant_of_domain hα hb ht hlam, hbt_zero, add_zero, ← rpow_mul hlam.le,
        mul_one_div_cancel h1α, rpow_one]
    refine Tendsto.congr' hcongr.symm ?_
    simp only [stableCSBPSurvivalProb, hbt, ↓reduceIte]
    rcases lt_or_eq_of_le hy₀ with hy₀_pos | rfl
    · simp only [hy₀_pos, ↓reduceIte]
      have hneg : Tendsto (fun lam : ℝ ↦ -y₀ * lam) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hy₀_pos)
      simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hneg)
    · simp

/-! ### 3. Filtered Alpha-Stable CSBPs and Non-Conservativity Obstruction -/

/-- Filtered conditional Laplace characterization of a non-negative `α`-stable continuous-state
branching process `(Y_t)_{t ≥ 0}` (`1 < α ≤ 2`, including the `α = 2` Feller branching diffusion,
and `b ≥ 0`). -/
structure IsAlphaStableCSBP {Ω : Type*} [MeasurableSpace Ω] (α b : ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (Y : ℝ≥0 → Ω → ℝ) : Prop where
  /-- Superlinear lower stability index `1 < α`. -/
  one_lt_α : 1 < α
  /-- Stable upper index `α ≤ 2` (including the `α = 2` Feller branching diffusion). -/
  α_le_two : α ≤ 2
  /-- Non-negative branching rate `0 ≤ b`. -/
  b_nonneg : 0 ≤ b
  /-- Process `Y` is adapted to `ℱ`. -/
  adapted : Adapted ℱ Y
  /-- Sample paths take values in `[0, ∞)`. -/
  nonneg : ∀ (t : ℝ≥0) (ω : Ω), 0 ≤ Y t ω
  /-- Conditional Laplace-transform Markov branching identity. -/
  condExp_exp_neg : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ ⦃lam : ℝ⦄, 0 < lam →
    P[fun ω ↦ Real.exp (-lam * Y t ω) | ℱ s] =ᵐ[P]
      fun ω ↦ Real.exp (-Y s ω * stableCSBPCumulant α b ((t : ℝ) - (s : ℝ)) lam)

/-- Logical equivalence unfolding of `IsAlphaStableCSBP`. -/
theorem isAlphaStableCSBP_iff {Ω : Type*} [MeasurableSpace Ω] (α b : ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (Y : ℝ≥0 → Ω → ℝ) :
    IsAlphaStableCSBP α b P ℱ Y ↔
      1 < α ∧ α ≤ 2 ∧ 0 ≤ b ∧ Adapted ℱ Y ∧
      (∀ (t : ℝ≥0) (ω : Ω), 0 ≤ Y t ω) ∧
      ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ ⦃lam : ℝ⦄, 0 < lam →
        P[fun ω ↦ Real.exp (-lam * Y t ω) | ℱ s] =ᵐ[P]
          fun ω ↦ Real.exp (-Y s ω * stableCSBPCumulant α b ((t : ℝ) - (s : ℝ)) lam) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Unconditional Laplace transform identity
`E[exp(-λ Y_t)] = E[exp(-Y_0 u_t(λ))]` for any `IsAlphaStableCSBP`. -/
theorem IsAlphaStableCSBP.integral_exp_neg_mul {Ω : Type*} [MeasurableSpace Ω] {α b : ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {Y : ℝ≥0 → Ω → ℝ} (hY : IsAlphaStableCSBP α b P ℱ Y) (t : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) :
    ∫ ω, Real.exp (-lam * Y t ω) ∂P =
      ∫ ω, Real.exp (-Y 0 ω * stableCSBPCumulant α b (t : ℝ) lam) ∂P := by
  have hcond := hY.condExp_exp_neg (zero_le : (0 : ℝ≥0) ≤ t) hlam
  rw [NNReal.coe_zero, sub_zero] at hcond
  calc ∫ ω, Real.exp (-lam * Y t ω) ∂P
      = ∫ ω, P[fun ω ↦ Real.exp (-lam * Y t ω) | ℱ 0] ω ∂P :=
          (integral_condExp (ℱ.le 0)).symm
    _ = ∫ ω, Real.exp (-Y 0 ω * stableCSBPCumulant α b (t : ℝ) lam) ∂P :=
          integral_congr_ae hcond

/-- Non-degenerate realization: at zero branching rate `b = 0`, any `ℱ_0`-measurable
non-negative initial profile `Y₀ : Ω → ℝ` defines a constant-mass `IsAlphaStableCSBP` for every
`α ∈ (1, 2]` (including the `α = 2` boundary). -/
theorem isAlphaStableCSBP_const_zeroRate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    {Y₀ : Ω → ℝ} (hY₀_meas : Measurable[ℱ 0] Y₀) (hY₀_nn : ∀ ω, 0 ≤ Y₀ ω) :
    IsAlphaStableCSBP α 0 P ℱ (fun _ ω ↦ Y₀ ω) := by
  refine
    { one_lt_α := hα1
      α_le_two := hα2
      b_nonneg := le_rfl
      adapted := fun _ ↦ hY₀_meas.mono (ℱ.mono zero_le) le_rfl
      nonneg := fun _ ω ↦ hY₀_nn ω
      condExp_exp_neg := ?_ }
  intro s t hst lam hlam
  have ht_sub : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have hu : stableCSBPCumulant α 0 ((t : ℝ) - (s : ℝ)) lam = lam := by
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne
    rw [stableCSBPCumulant_of_domain hα1 le_rfl ht_sub hlam, zero_mul, add_zero,
      ← rpow_mul hlam.le, mul_one_div_cancel h1α, rpow_one]
  have hmeas_s : Measurable[ℱ s] (fun ω ↦ Real.exp (-lam * Y₀ ω)) :=
    Real.continuous_exp.measurable.comp ((hY₀_meas.mono (ℱ.mono zero_le) le_rfl).const_mul (-lam))
  have hsm : StronglyMeasurable[ℱ s] (fun ω ↦ Real.exp (-lam * Y₀ ω)) :=
    hmeas_s.stronglyMeasurable
  have hint : Integrable (fun ω ↦ Real.exp (-lam * Y₀ ω)) P := by
    refine Integrable.of_bound (hsm.mono (ℱ.le s)).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [hY₀_nn ω]
  rw [condExp_of_stronglyMeasurable (ℱ.le s) hsm hint]
  filter_upwards with ω
  rw [hu]
  congr 1
  ring

/-- Non-conservativity obstruction for `α < 1`: for `α < 1`, `b > 0`, `t > 0`, and `y₀ > 0`,
no non-negative random variable `Y` on a probability space can satisfy
`E[exp(-λ Y)] = exp(-y₀ (λ^{1 - α} + b t)^{1 / (1 - α)})` for all `λ > 0`, because as `λ → 0⁺`
the left-hand side converges to `1` by dominated convergence whereas the right-hand side converges
to `exp(-y₀ (b t)^{1 / (1 - α)}) < 1`. -/
theorem not_forall_integral_exp_neg_eq_exp_sublinear {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α b t y₀ : ℝ}
    (hα : α < 1) (hb : 0 < b) (ht : 0 < t) (hy₀ : 0 < y₀)
    {Y : Ω → ℝ} (hY_meas : AEMeasurable Y P) (hY_nn : ∀ᵐ ω ∂P, 0 ≤ Y ω) :
    ¬ ∀ lam > 0, ∫ ω, Real.exp (-lam * Y ω) ∂P =
      Real.exp (-y₀ * (lam ^ (1 - α) + b * t) ^ (1 / (1 - α))) := by
  intro h
  have h_lhs : Tendsto (fun lam : ℝ ↦ ∫ ω, Real.exp (-lam * Y ω) ∂P) (𝓝[>] 0) (𝓝 1) := by
    have hmeas : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
        AEStronglyMeasurable (fun ω ↦ Real.exp (-lam * Y ω)) P :=
      Eventually.of_forall fun lam ↦
        (Real.continuous_exp.aemeasurable.comp_aemeasurable
          (hY_meas.const_mul (-lam))).aestronglyMeasurable
    have hbound : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
        ∀ᵐ ω ∂P, ‖Real.exp (-lam * Y ω)‖ ≤ (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
      filter_upwards [hY_nn] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith
    have hlim : ∀ᵐ ω ∂P,
        Tendsto (fun lam : ℝ ↦ Real.exp (-lam * Y ω)) (𝓝[>] 0) (𝓝 1) := by
      filter_upwards with ω
      have hcont : Continuous (fun lam : ℝ ↦ Real.exp (-lam * Y ω)) :=
        Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      hmeas hbound (integrable_const 1) hlim
  have h_rhs : Tendsto (fun lam : ℝ ↦ Real.exp (-y₀ * (lam ^ (1 - α) + b * t) ^ (1 / (1 - α))))
      (𝓝[>] 0) (𝓝 (Real.exp (-y₀ * (b * t) ^ (1 / (1 - α))))) := by
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα
    have hpow : Tendsto (fun lam : ℝ ↦ lam ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow h1α_pos.ne'] using
        (continuousAt_rpow_const (0 : ℝ) (1 - α) (Or.inr h1α_pos.le)).tendsto.mono_left
          nhdsWithin_le_nhds
    have hadd : Tendsto (fun lam : ℝ ↦ lam ^ (1 - α) + b * t) (𝓝[>] 0) (𝓝 (b * t)) := by
      simpa using hpow.add_const (b * t)
    have hbt_pos : 0 < b * t := mul_pos hb ht
    have houter : Tendsto (fun lam : ℝ ↦ (lam ^ (1 - α) + b * t) ^ (1 / (1 - α)))
        (𝓝[>] 0) (𝓝 ((b * t) ^ (1 / (1 - α)))) :=
      (continuousAt_rpow_const (b * t) (1 / (1 - α)) (Or.inl hbt_pos.ne')).tendsto.comp hadd
    exact Real.continuous_exp.continuousAt.tendsto.comp (houter.const_mul (-y₀))
  have heq : (fun lam : ℝ ↦ ∫ ω, Real.exp (-lam * Y ω) ∂P) =ᶠ[𝓝[>] 0]
      (fun lam : ℝ ↦ Real.exp (-y₀ * (lam ^ (1 - α) + b * t) ^ (1 / (1 - α)))) := by
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    exact h lam hlam
  have h_uniq := tendsto_nhds_unique (h_lhs.congr' heq) h_rhs
  have h_lt : Real.exp (-y₀ * (b * t) ^ (1 / (1 - α))) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hy₀) (rpow_pos_of_pos (mul_pos hb ht) _)
  exact h_lt.ne h_uniq.symm

/-! ### 4. Generalized Right-Continuous Additive-Functional Clock Inverses -/

/-- Generalized right-continuous inverse `s(t) = inf {r ≥ 0 : t < A(r)}` in `ℝ≥0∞` of an additive
functional clock `A : ℝ≥0 → ℝ`. -/
def rightContClockInv (A : ℝ≥0 → ℝ) (t : ℝ) : ℝ≥0∞ :=
  sInf ((fun r : ℝ≥0 ↦ (r : ℝ≥0∞)) '' {r : ℝ≥0 | t < A r})

/-- Definitional unfolding of `rightContClockInv`. -/
theorem rightContClockInv_def (A : ℝ≥0 → ℝ) (t : ℝ) :
    rightContClockInv A t = sInf ((fun r : ℝ≥0 ↦ (r : ℝ≥0∞)) '' {r : ℝ≥0 | t < A r}) := by
  rfl

/-- Monotonicity of `rightContClockInv A` in the target clock level `t`. -/
theorem rightContClockInv_mono (A : ℝ≥0 → ℝ) : Monotone (rightContClockInv A) := by
  intro t₁ t₂ ht
  apply sInf_le_sInf
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨r, ht.trans_lt hr, rfl⟩

/-- Boundary vanishing: `rightContClockInv A t = 0` whenever `t < A 0`. -/
@[simp, grind =]
theorem rightContClockInv_of_lt_zero {A : ℝ≥0 → ℝ} {t : ℝ} (ht : t < A 0) :
    rightContClockInv A t = 0 := by
  apply le_antisymm _ zero_le
  rw [rightContClockInv]
  exact sInf_le ⟨0, ht, ENNReal.coe_zero⟩

/-- Upper hitting-time bound: if `t < A r`, then `rightContClockInv A t ≤ r`. -/
theorem rightContClockInv_le_of_lt {A : ℝ≥0 → ℝ} {t : ℝ} {r : ℝ≥0} (ht : t < A r) :
    rightContClockInv A t ≤ (r : ℝ≥0∞) :=
  sInf_le ⟨r, ht, rfl⟩

/-- Lower hitting-time bound for monotone clocks: if `A` is monotone and `A r ≤ t`, then
`r ≤ rightContClockInv A t`. -/
theorem le_rightContClockInv_of_le {A : ℝ≥0 → ℝ} (hmono : Monotone A) {t : ℝ} {r : ℝ≥0}
    (ht : A r ≤ t) :
    (r : ℝ≥0∞) ≤ rightContClockInv A t := by
  apply le_sInf
  rintro _ ⟨u, hu, rfl⟩
  exact ENNReal.coe_le_coe.mpr (hmono.reflect_lt (ht.trans_lt hu)).le

/-- Strict hitting-time Galois implication for monotone clocks: if `A` is monotone and
`rightContClockInv A t < r`, then `t < A r`. -/
theorem lt_apply_of_rightContClockInv_lt {A : ℝ≥0 → ℝ} (hmono : Monotone A) {t : ℝ} {r : ℝ≥0}
    (hlt : rightContClockInv A t < (r : ℝ≥0∞)) :
    t < A r := by
  by_contra! hle
  exact hlt.not_ge (le_rightContClockInv_of_le hmono hle)

/-- Right-continuity of `rightContClockInv A` at every clock level `t₀ : ℝ`. -/
theorem continuousWithinAt_rightContClockInv_Ici (A : ℝ≥0 → ℝ) (t₀ : ℝ) :
    ContinuousWithinAt (rightContClockInv A) (Ici t₀) t₀ := by
  rw [ContinuousWithinAt, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ha.trans_le (rightContClockInv_mono A ht)
  · have hnot : ¬ b ≤ rightContClockInv A t₀ := hb.not_ge
    rw [rightContClockInv] at hnot
    simp only [le_sInf_iff, mem_image, mem_ofPred_eq, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, not_forall, not_le] at hnot
    obtain ⟨r, hr, hrb⟩ := hnot
    have hmem : Ico t₀ (A r) ∈ 𝓝[Ici t₀] t₀ :=
      inter_mem_nhdsWithin (Ici t₀) (Iio_mem_nhds hr)
    filter_upwards [hmem] with t ht
    exact (rightContClockInv_le_of_lt ht.2).trans_lt hrb

/-- Exact inverse identity: for any strictly increasing clock `A : ℝ≥0 → ℝ`,
`rightContClockInv A (A r) = r` for all `r : ℝ≥0`. -/
@[simp]
theorem rightContClockInv_eq_of_strictMono {A : ℝ≥0 → ℝ} (hmono : StrictMono A) (r : ℝ≥0) :
    rightContClockInv A (A r) = (r : ℝ≥0∞) := by
  apply le_antisymm _ (le_rightContClockInv_of_le hmono.monotone le_rfl)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hr : r < r + ε := lt_add_of_pos_right r hε
  calc rightContClockInv A (A r)
      ≤ ((r + ε : ℝ≥0) : ℝ≥0∞) := rightContClockInv_le_of_lt (hmono hr)
    _ = (r : ℝ≥0∞) + (ε : ℝ≥0∞) := ENNReal.coe_add r ε

/-- Boundary vanishing for strictly increasing clocks: `rightContClockInv A t = 0` whenever
`t ≤ A 0`. -/
theorem rightContClockInv_of_le_zero_of_strictMono {A : ℝ≥0 → ℝ} (hmono : StrictMono A)
    {t : ℝ} (ht : t ≤ A 0) :
    rightContClockInv A t = 0 := by
  apply le_antisymm _ zero_le
  calc rightContClockInv A t
      ≤ rightContClockInv A (A 0) := rightContClockInv_mono A ht
    _ = 0 := by rw [rightContClockInv_eq_of_strictMono hmono 0, ENNReal.coe_zero]

/-- Surjectivity onto finite clock times `[0, ∞)` when `A` is continuous, strictly increasing,
satisfies `A 0 = 0`, and tends to `∞`. -/
theorem exists_rightContClockInv_eq_of_tendsto {A : ℝ≥0 → ℝ} (h0 : A 0 = 0)
    (hcont : Continuous A) (hmono : StrictMono A) (htop : Tendsto A atTop atTop)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ r : ℝ≥0, A r = t ∧ rightContClockInv A t = (r : ℝ≥0∞) := by
  obtain ⟨R, hR⟩ := (tendsto_atTop.mp htop t).exists_forall_of_atTop
  have hmem : t ∈ Icc (A 0) (A R) := ⟨by simpa [h0] using ht, hR R le_rfl⟩
  obtain ⟨r, _, hAr⟩ := intermediate_value_Icc zero_le hcont.continuousOn hmem
  exact ⟨r, hAr, hAr ▸ rightContClockInv_eq_of_strictMono hmono r⟩

/-! ### 5. Non-Vacuity and Flat-Clock Consistency Checks -/

private example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) :
    IsAlphaStableCSBP 2 0 P ℱ (fun _ _ ↦ (1 : ℝ)) :=
  isAlphaStableCSBP_const_zeroRate one_lt_two le_rfl ℱ measurable_const fun _ ↦ zero_le_one

private example (t : ℝ) (ht : 0 ≤ t) :
    rightContClockInv (fun r : ℝ≥0 ↦ max (0 : ℝ) ((r : ℝ) - 1)) t =
      ((Real.toNNReal (t + 1) : ℝ≥0) : ℝ≥0∞) := by
  let A : ℝ≥0 → ℝ := fun r ↦ max 0 ((r : ℝ) - 1)
  let r₀ : ℝ≥0 := Real.toNNReal (t + 1)
  have hr₀ : (r₀ : ℝ) = t + 1 := Real.coe_toNNReal (t + 1) (by linarith)
  have hmono : Monotone A :=
    fun _ _ h ↦ max_le_max_left 0 (sub_le_sub_right (NNReal.coe_le_coe.mpr h) 1)
  have hval : A r₀ = t := by
    simp [A, hr₀, ht]
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε' : (0 : ℝ) < (ε : ℝ) := hε
    have hlt : t < A (r₀ + ε) := by
      simp only [A, NNReal.coe_add, hr₀]
      exact lt_max_of_lt_right (by linarith)
    calc rightContClockInv A t
        ≤ ((r₀ + ε : ℝ≥0) : ℝ≥0∞) := rightContClockInv_le_of_lt hlt
      _ = (r₀ : ℝ≥0∞) + (ε : ℝ≥0∞) := ENNReal.coe_add r₀ ε
  · exact le_rightContClockInv_of_le hmono hval.le

end PaperLib.ProbabilityTheory

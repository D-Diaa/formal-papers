/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PlanarHamiltonian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Positive Potential Wells, Turning Branches, and ACP / Bidaut-Véron–Bouhar Convexity

Unified theory of positive potential wells around `c = |μ| ^ (1 / (q - 1))`, turning-point
branches `y(s) < c < z(s)`, and the fourth-order convexity method of Aronson–Crandall–Peletier and
Bidaut-Véron–Bouhar for `U(x) = μ x² - (2 ε / (q + 1)) |x| ^ (q + 1)` across BOTH positive-orbit
regimes simultaneously (`0 < μ * (1 - q)`, `0 < q`, `ε * |μ| = μ`):
- **Sublinear focusing**: `ε = +1, μ > 0, 0 < q < 1`.
- **Superlinear defocusing (Bidaut-Véron–Bouhar)**: `ε = -1, μ < 0, 1 < q`.

The positive-orbit period map `ODE.positiveOrbitTimeMap`, its nonsingular integral representation,
strict monotonicity, endpoint limits, exact ranges, and integer-mode classifications are developed
in `PaperLib.Analysis.PlanarHamiltonian.PositiveTimeMap`.

## Main declarations

- **Energy offset & derivatives**: `ODE.positiveEnergyOffset`, `ODE.planarPotentialUDeriv1`,
  `ODE.planarPotentialUDeriv2`, `ODE.planarPotentialUDeriv3`, `ODE.planarPotentialUDeriv4`,
  `ODE.planarInflectionPoint` with `_def`/`_apply`, `HasDerivAt` chains, signs, and monotonicity.
- **Turning branches**: `ODE.IsTurningBranchPair`, `ODE.lowerTurningBranch`,
  `ODE.upperTurningBranch`, `ODE.turningBranchSecondDeriv`, uniqueness, strict monotonicity,
  endpoint limits, `C²` regularity, explicit first/second derivatives, and Taylor limits at `0⁺`.
- **ACP / Bidaut-Véron–Bouhar 4th-order convexity**: `ODE.acpConvexityF`, `ODE.acpConvexityH`,
  `ODE.acpConvexityK`, `ODE.turningBranchSecondDeriv_add_const_eq` (with exact factor `3`),
  `ODE.turningBranchSecondDeriv_add_untripled_ne`,
  `ODE.counterexample_turningBranchSecondDeriv_untripled`, `ODE.acpConvexityF_pos`,
  `ODE.acp_secondDeriv_ineq`, `ODE.turningBranchSecondDeriv_sub_pos`,
  `ODE.strictMonoOn_turningBranchDerivDiff`, and `ODE.exists_isTurningBranchPair_witnesses`.
-/

@[expose] public section

namespace ODE

open Filter Set Topology

/-! ### 1. Potential Offset, Derivatives, and Unified Well Geometry -/

/-- Potential energy offset `U(x) - U(c)` above the positive equilibrium `c = |μ|^{1/(q - 1)}`. -/
noncomputable def positiveEnergyOffset (μ ε q x : ℝ) : ℝ :=
  planarPotentialU μ ε q x - planarPotentialU μ ε q (planarCriticalPoint μ q)

theorem positiveEnergyOffset_def (μ ε q : ℝ) : positiveEnergyOffset μ ε q =
    fun x ↦ planarPotentialU μ ε q x - planarPotentialU μ ε q (planarCriticalPoint μ q) := rfl

@[simp, grind =] theorem positiveEnergyOffset_apply (μ ε q x : ℝ) : positiveEnergyOffset μ ε q x =
    planarPotentialU μ ε q x - planarPotentialU μ ε q (planarCriticalPoint μ q) := rfl

theorem positiveEnergyOffset_planarCriticalPoint (μ ε q : ℝ) :
    positiveEnergyOffset μ ε q (planarCriticalPoint μ q) = 0 := sub_self _

/-- First derivative formula `U'(x) = 2 μ x - 2 ε x ^ q` of `planarPotentialU` on `(0, ∞)`. -/
noncomputable def planarPotentialUDeriv1 (μ ε q x : ℝ) : ℝ := 2 * μ * x - 2 * ε * x ^ q

theorem planarPotentialUDeriv1_def (μ ε q : ℝ) :
    planarPotentialUDeriv1 μ ε q = fun x ↦ 2 * μ * x - 2 * ε * x ^ q := rfl

@[simp, grind =] theorem planarPotentialUDeriv1_apply (μ ε q x : ℝ) :
    planarPotentialUDeriv1 μ ε q x = 2 * μ * x - 2 * ε * x ^ q := rfl

/-- Second derivative formula `U''(x) = 2 μ - 2 ε q x ^ (q - 1)` on `(0, ∞)`. -/
noncomputable def planarPotentialUDeriv2 (μ ε q x : ℝ) : ℝ := 2 * μ - 2 * ε * q * x ^ (q - 1)

theorem planarPotentialUDeriv2_def (μ ε q : ℝ) :
    planarPotentialUDeriv2 μ ε q = fun x ↦ 2 * μ - 2 * ε * q * x ^ (q - 1) := rfl

@[simp, grind =] theorem planarPotentialUDeriv2_apply (μ ε q x : ℝ) :
    planarPotentialUDeriv2 μ ε q x = 2 * μ - 2 * ε * q * x ^ (q - 1) := rfl

/-- Third derivative formula `U'''(x) = 2 ε q (1 - q) x ^ (q - 2)` on `(0, ∞)`. -/
noncomputable def planarPotentialUDeriv3 (ε q x : ℝ) : ℝ := 2 * ε * q * (1 - q) * x ^ (q - 2)

theorem planarPotentialUDeriv3_def (ε q : ℝ) :
    planarPotentialUDeriv3 ε q = fun x ↦ 2 * ε * q * (1 - q) * x ^ (q - 2) := rfl

@[simp, grind =] theorem planarPotentialUDeriv3_apply (ε q x : ℝ) :
    planarPotentialUDeriv3 ε q x = 2 * ε * q * (1 - q) * x ^ (q - 2) := rfl

/-- Fourth derivative formula `U''''(x) = 2 ε q (1 - q) (q - 2) x ^ (q - 3)` on `(0, ∞)`. -/
noncomputable def planarPotentialUDeriv4 (ε q x : ℝ) : ℝ :=
  2 * ε * q * (1 - q) * (q - 2) * x ^ (q - 3)

theorem planarPotentialUDeriv4_def (ε q : ℝ) :
    planarPotentialUDeriv4 ε q = fun x ↦ 2 * ε * q * (1 - q) * (q - 2) * x ^ (q - 3) := rfl

@[simp, grind =] theorem planarPotentialUDeriv4_apply (ε q x : ℝ) :
    planarPotentialUDeriv4 ε q x = 2 * ε * q * (1 - q) * (q - 2) * x ^ (q - 3) := rfl

/-- Positive inflection point `x₀ = q ^ (1 / (1 - q)) * c` where `U''(x₀) = 0`. -/
noncomputable def planarInflectionPoint (μ q : ℝ) : ℝ :=
  q ^ (1 / (1 - q)) * planarCriticalPoint μ q

theorem planarInflectionPoint_def (μ : ℝ) :
    planarInflectionPoint μ = fun q ↦ q ^ (1 / (1 - q)) * planarCriticalPoint μ q := rfl

@[simp, grind =] theorem planarInflectionPoint_apply (μ q : ℝ) :
    planarInflectionPoint μ q = q ^ (1 / (1 - q)) * planarCriticalPoint μ q := rfl

theorem hasDerivAt_planarPotentialU_of_pos (μ ε : ℝ) {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    HasDerivAt (planarPotentialU μ ε q) (planarPotentialUDeriv1 μ ε q x) x :=
  (hasDerivAt_planarPotentialU μ ε hq x).congr_deriv (by
    rw [planarForceQ_of_pos hx, planarPotentialUDeriv1_apply]; ring)

theorem hasDerivAt_positiveEnergyOffset_of_pos (μ ε : ℝ) {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    HasDerivAt (positiveEnergyOffset μ ε q) (planarPotentialUDeriv1 μ ε q x) x :=
  (hasDerivAt_planarPotentialU_of_pos μ ε hq hx).sub_const _

theorem hasDerivAt_planarPotentialUDeriv1 (μ ε q : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (planarPotentialUDeriv1 μ ε q) (planarPotentialUDeriv2 μ ε q x) x :=
  (((hasDerivAt_id x).const_mul (2 * μ)).fun_sub
    ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hx.ne')).const_mul (2 * ε))).congr_deriv
    (by rw [planarPotentialUDeriv2_apply]; ring)

theorem hasDerivAt_planarPotentialUDeriv2 (μ ε q : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (planarPotentialUDeriv2 μ ε q) (planarPotentialUDeriv3 ε q x) x :=
  ((hasDerivAt_const x (2 * μ)).fun_sub ((Real.hasDerivAt_rpow_const (p := q - 1)
    (Or.inl hx.ne')).const_mul (2 * ε * q))).congr_deriv (by
      rw [planarPotentialUDeriv3_apply, show q - 1 - 1 = q - 2 by ring]; ring)

theorem hasDerivAt_planarPotentialUDeriv3 (ε q : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (planarPotentialUDeriv3 ε q) (planarPotentialUDeriv4 ε q x) x :=
  ((Real.hasDerivAt_rpow_const (p := q - 2) (Or.inl hx.ne')).const_mul
    (2 * ε * q * (1 - q))).congr_deriv (by
      rw [planarPotentialUDeriv4_apply, show q - 2 - 1 = q - 3 by ring]; ring)

private lemma mu_ne_zero {μ q : ℝ} (hμq : 0 < μ * (1 - q)) : μ ≠ 0 :=
  fun h ↦ by simp [h] at hμq

private lemma q_ne_one {μ q : ℝ} (hμq : 0 < μ * (1 - q)) : q ≠ 1 :=
  fun h ↦ by simp [h] at hμq

private lemma regime_cases {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hε : ε * |μ| = μ) :
    (ε = 1 ∧ 0 < μ ∧ q < 1) ∨ (ε = -1 ∧ μ < 0 ∧ 1 < q) := by
  rcases lt_trichotomy μ 0 with hμ | hμ | hμ
  · right; rw [abs_of_neg hμ] at hε; exact ⟨by nlinarith, hμ, by nlinarith⟩
  · exact False.elim (mu_ne_zero hμq hμ)
  · left; rw [abs_of_pos hμ] at hε; exact ⟨by nlinarith, hμ, by nlinarith⟩

private lemma eps_mul_one_sub_pos {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hε : ε * |μ| = μ) :
    0 < ε * (1 - q) := by rcases regime_cases hμq hε with ⟨rfl, _, hq⟩ | ⟨rfl, _, hq⟩ <;> linarith

private lemma rpow_factor_pos {x q : ℝ} (hx : 0 < x) : x ^ q = x * x ^ (q - 1) := by
  conv_lhs => rw [show q = 1 + (q - 1) by ring]
  rw [Real.rpow_add hx, Real.rpow_one]

theorem planarCriticalPoint_lt_planarZeroIntercept {μ q : ℝ} (hμ : μ ≠ 0) (hq0 : 0 < q)
    (hq1 : q ≠ 1) : planarCriticalPoint μ q < planarZeroIntercept μ q := by
  rw [planarCriticalPoint_apply, planarZeroIntercept_apply]
  have hμa : 0 < |μ| := abs_pos.mpr hμ
  have hbase : 0 < (q + 1) * |μ| / 2 := by positivity
  rcases lt_or_gt_of_ne hq1 with hlt | hgt
  · exact Real.rpow_lt_rpow_of_neg hbase (by nlinarith)
      (div_neg_of_pos_of_neg one_pos (by linarith))
  · exact Real.rpow_lt_rpow hμa.le (by nlinarith) (div_pos one_pos (by linarith))

theorem planarInflectionPoint_pos {μ q : ℝ} (hμ : μ ≠ 0) (hq0 : 0 < q) :
    0 < planarInflectionPoint μ q :=
  mul_pos (Real.rpow_pos_of_pos hq0 _) (planarCriticalPoint_pos hμ)

theorem planarInflectionPoint_lt_planarCriticalPoint {μ q : ℝ} (hμ : μ ≠ 0) (hq0 : 0 < q)
    (hq1 : q ≠ 1) : planarInflectionPoint μ q < planarCriticalPoint μ q := by
  rw [planarInflectionPoint_apply]
  have hc : 0 < planarCriticalPoint μ q := planarCriticalPoint_pos hμ
  have hfac : q ^ (1 / (1 - q)) < 1 := by
    rcases lt_or_gt_of_ne hq1 with hlt | hgt
    · exact Real.rpow_lt_one hq0.le hlt (div_pos one_pos (by linarith))
    · simpa using Real.rpow_lt_rpow_of_neg one_pos hgt
        (div_neg_of_pos_of_neg one_pos (by linarith : 1 - q < 0))
  nlinarith

theorem planarPotentialU_planarZeroIntercept {μ ε q : ℝ} (hμ : μ ≠ 0) (hq0 : -1 < q)
    (hq1 : q ≠ 1) (hε : ε * |μ| = μ) : planarPotentialU μ ε q (planarZeroIntercept μ q) = 0 := by
  rw [planarPotentialU_eq_zero_iff (by linarith),
    abs_of_pos (planarZeroIntercept_pos hμ hq0), planarZeroIntercept_rpow_sub_one μ hq0 hq1]
  right; have hq : q + 1 ≠ 0 := by linarith
  calc 2 * ε / (q + 1) * ((q + 1) * |μ| / 2) = ε * |μ| := by field_simp [hq]
    _ = μ := hε

theorem planarPotentialU_planarCriticalPoint_neg {μ ε q : ℝ} (hμq : 0 < μ * (1 - q))
    (hq0 : 0 < q) (hε : ε * |μ| = μ) : planarPotentialU μ ε q (planarCriticalPoint μ q) < 0 := by
  rcases regime_cases hμq hε with ⟨rfl, hμ, hq⟩ | ⟨rfl, hμ, hq⟩
  · rw [planarPotentialU_pos_one_planarCriticalPoint hμ hq.ne (by linarith)]
    have hc := sq_pos_of_pos (planarCriticalPoint_pos hμ.ne' (q := q))
    nlinarith [mul_pos (div_pos (sub_pos.mpr hq) (by linarith : 0 < q + 1)) hμ,
      show (q - 1) / (q + 1) * μ = -((1 - q) / (q + 1) * μ) by ring]
  · rw [planarPotentialU_neg_one_planarCriticalPoint hμ hq.ne' (by linarith)]
    have hc := sq_pos_of_pos (planarCriticalPoint_pos hμ.ne (q := q))
    nlinarith [mul_pos (div_pos (sub_pos.mpr hq) (by linarith : 0 < q + 1)) (neg_pos.mpr hμ)]

theorem sq_planarThresholdGamma_eq_neg_planarPotentialU {μ ε q : ℝ} (hμq : 0 < μ * (1 - q))
    (hq0 : 0 < q) (hε : ε * |μ| = μ) :
    planarThresholdGamma μ ε q ^ 2 = -planarPotentialU μ ε q (planarCriticalPoint μ q) := by
  rw [planarThresholdGamma_apply, Real.sq_sqrt (abs_nonneg _),
    abs_of_neg (planarPotentialU_planarCriticalPoint_neg hμq hq0 hε)]

theorem planarThresholdGamma_pos_of_well {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) : 0 < planarThresholdGamma μ ε q :=
  planarThresholdGamma_apply _ _ _ ▸ Real.sqrt_pos.mpr
    (abs_pos.mpr (planarPotentialU_planarCriticalPoint_neg hμq hq0 hε).ne)

theorem positiveEnergyOffset_zero {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) : positiveEnergyOffset μ ε q 0 = planarThresholdGamma μ ε q ^ 2 := by
  rw [positiveEnergyOffset_apply, planarPotentialU_zero (by linarith), zero_sub,
    sq_planarThresholdGamma_eq_neg_planarPotentialU hμq hq0 hε]

theorem positiveEnergyOffset_planarZeroIntercept {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    positiveEnergyOffset μ ε q (planarZeroIntercept μ q) = planarThresholdGamma μ ε q ^ 2 := by
  rw [positiveEnergyOffset_apply,
    planarPotentialU_planarZeroIntercept (mu_ne_zero hμq) (by linarith) (q_ne_one hμq) hε,
    zero_sub, sq_planarThresholdGamma_eq_neg_planarPotentialU hμq hq0 hε]

theorem planarPotentialUDeriv1_planarCriticalPoint {μ ε q : ℝ} (hμ : μ ≠ 0) (hq : q ≠ 1)
    (hε : ε * |μ| = μ) : planarPotentialUDeriv1 μ ε q (planarCriticalPoint μ q) = 0 := by
  rw [planarPotentialUDeriv1_apply, rpow_factor_pos (planarCriticalPoint_pos hμ),
    planarCriticalPoint_rpow_sub_one μ hq]; linear_combination -2 * planarCriticalPoint μ q * hε

theorem planarPotentialUDeriv2_planarCriticalPoint {μ ε q : ℝ} (hq : q ≠ 1) (hε : ε * |μ| = μ) :
    planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) = 2 * μ * (1 - q) := by
  rw [planarPotentialUDeriv2_apply, planarCriticalPoint_rpow_sub_one μ hq]
  linear_combination -2 * q * hε

theorem planarPotentialUDeriv2_planarInflectionPoint {μ ε q : ℝ} (hμ : μ ≠ 0) (hq0 : 0 < q)
    (hq1 : q ≠ 1) (hε : ε * |μ| = μ) :
    planarPotentialUDeriv2 μ ε q (planarInflectionPoint μ q) = 0 := by
  have hc : 0 < planarCriticalPoint μ q := planarCriticalPoint_pos hμ
  rw [planarPotentialUDeriv2_apply, planarInflectionPoint_apply,
    Real.mul_rpow (Real.rpow_nonneg hq0.le _) hc.le, ← Real.rpow_mul hq0.le,
    planarCriticalPoint_rpow_sub_one μ hq1]
  have h1q : 1 - q ≠ 0 := fun h ↦ hq1 (by linarith)
  rw [show 1 / (1 - q) * (q - 1) = -1 by field_simp [h1q]; ring, Real.rpow_neg_one]
  calc 2 * μ - 2 * ε * q * (q⁻¹ * |μ|) = 2 * μ - 2 * (ε * |μ|) * (q * q⁻¹) := by ring
    _ = 0 := by rw [hε, mul_inv_cancel₀ hq0.ne']; ring

theorem planarPotentialUDeriv3_pos {μ ε q x : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hx : 0 < x) : 0 < planarPotentialUDeriv3 ε q x := by
  rw [planarPotentialUDeriv3_apply,
    show 2 * ε * q * (1 - q) * x ^ (q - 2) = 2 * q * (ε * (1 - q)) * x ^ (q - 2) by ring]
  exact mul_pos (mul_pos (mul_pos two_pos hq0) (eps_mul_one_sub_pos hμq hε))
    (Real.rpow_pos_of_pos hx _)

theorem planarPotentialUDeriv1_neg_of_lt_planarCriticalPoint {μ ε q x : ℝ}
    (hμq : 0 < μ * (1 - q)) (hε : ε * |μ| = μ) (hx0 : 0 < x)
    (hxc : x < planarCriticalPoint μ q) : planarPotentialUDeriv1 μ ε q x < 0 := by
  rw [planarPotentialUDeriv1_apply, rpow_factor_pos hx0,
    show 2 * μ * x - 2 * ε * (x * x ^ (q - 1)) = 2 * x * (μ - ε * x ^ (q - 1)) by ring]
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  rcases regime_cases hμq hε with ⟨rfl, hμ, hq⟩ | ⟨rfl, hμ, hq⟩
  · have := Real.rpow_lt_rpow_of_neg hx0 hxc (by linarith : q - 1 < 0)
    rw [planarCriticalPoint_rpow_sub_one μ hq.ne, abs_of_pos hμ] at this; linarith
  · have := Real.rpow_lt_rpow hx0.le hxc (by linarith : 0 < q - 1)
    rw [planarCriticalPoint_rpow_sub_one μ hq.ne', abs_of_neg hμ] at this; linarith

theorem planarPotentialUDeriv1_pos_of_planarCriticalPoint_lt {μ ε q x : ℝ}
    (hμq : 0 < μ * (1 - q)) (hε : ε * |μ| = μ) (hcx : planarCriticalPoint μ q < x) :
    0 < planarPotentialUDeriv1 μ ε q x := by
  have hc : 0 < planarCriticalPoint μ q := planarCriticalPoint_pos (mu_ne_zero hμq)
  rw [planarPotentialUDeriv1_apply, rpow_factor_pos (hc.trans hcx),
    show 2 * μ * x - 2 * ε * (x * x ^ (q - 1)) = 2 * x * (μ - ε * x ^ (q - 1)) by ring]
  refine mul_pos (mul_pos two_pos (hc.trans hcx)) ?_
  rcases regime_cases hμq hε with ⟨rfl, hμ, hq⟩ | ⟨rfl, hμ, hq⟩
  · have := Real.rpow_lt_rpow_of_neg hc hcx (by linarith : q - 1 < 0)
    rw [planarCriticalPoint_rpow_sub_one μ hq.ne, abs_of_pos hμ] at this; linarith
  · have := Real.rpow_lt_rpow hc.le hcx (by linarith : 0 < q - 1)
    rw [planarCriticalPoint_rpow_sub_one μ hq.ne', abs_of_neg hμ] at this; linarith

theorem strictMonoOn_planarPotentialUDeriv2 {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) : StrictMonoOn (planarPotentialUDeriv2 μ ε q) (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ hx ↦ (hasDerivAt_planarPotentialUDeriv2 μ ε q hx).continuousAt.continuousWithinAt)
    fun _ hx ↦ by
      rw [interior_Ioi] at hx; rw [(hasDerivAt_planarPotentialUDeriv2 μ ε q hx).deriv]
      exact planarPotentialUDeriv3_pos hμq hq0 hε hx

theorem planarPotentialUDeriv2_neg_of_lt_inflection {μ ε q x : ℝ} (hμq : 0 < μ * (1 - q))
    (hq0 : 0 < q) (hε : ε * |μ| = μ) (hx0 : 0 < x) (hxi : x < planarInflectionPoint μ q) :
    planarPotentialUDeriv2 μ ε q x < 0 := by
  rw [← planarPotentialUDeriv2_planarInflectionPoint (mu_ne_zero hμq) hq0 (q_ne_one hμq) hε]
  exact strictMonoOn_planarPotentialUDeriv2 hμq hq0 hε hx0
    (planarInflectionPoint_pos (mu_ne_zero hμq) hq0) hxi

theorem planarPotentialUDeriv2_pos_of_inflection_lt {μ ε q x : ℝ} (hμq : 0 < μ * (1 - q))
    (hq0 : 0 < q) (hε : ε * |μ| = μ) (hix : planarInflectionPoint μ q < x) :
    0 < planarPotentialUDeriv2 μ ε q x := by
  have hi := planarInflectionPoint_pos (mu_ne_zero hμq) hq0
  rw [← planarPotentialUDeriv2_planarInflectionPoint (mu_ne_zero hμq) hq0 (q_ne_one hμq) hε]
  exact strictMonoOn_planarPotentialUDeriv2 hμq hq0 hε hi (hi.trans hix) hix

private lemma continuous_positiveEnergyOffset (μ ε : ℝ) {q : ℝ} (hq : 0 < q) :
    Continuous (positiveEnergyOffset μ ε q) :=
  (continuous_planarPotentialU_of_neg_one_lt μ ε (by linarith)).sub continuous_const

theorem strictAntiOn_positiveEnergyOffset {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    StrictAntiOn (positiveEnergyOffset μ ε q) (Icc 0 (planarCriticalPoint μ q)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (continuous_positiveEnergyOffset μ ε hq0).continuousOn fun _ hx ↦ by
      rw [interior_Icc] at hx; rw [(hasDerivAt_positiveEnergyOffset_of_pos μ ε hq0 hx.1).deriv]
      exact planarPotentialUDeriv1_neg_of_lt_planarCriticalPoint hμq hε hx.1 hx.2

theorem strictMonoOn_positiveEnergyOffset {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    StrictMonoOn (positiveEnergyOffset μ ε q) (Ici (planarCriticalPoint μ q)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _)
    (continuous_positiveEnergyOffset μ ε hq0).continuousOn fun _ hx ↦ by
      rw [interior_Ici] at hx
      have hc : 0 < planarCriticalPoint μ q := planarCriticalPoint_pos (mu_ne_zero hμq)
      rw [(hasDerivAt_positiveEnergyOffset_of_pos μ ε hq0 (hc.trans hx)).deriv]
      exact planarPotentialUDeriv1_pos_of_planarCriticalPoint_lt hμq hε hx

theorem positiveEnergyOffset_pos_of_ne_critical {μ ε q x : ℝ} (hμq : 0 < μ * (1 - q))
    (hq0 : 0 < q) (hε : ε * |μ| = μ) (hx0 : 0 < x) (hne : x ≠ planarCriticalPoint μ q) :
    0 < positiveEnergyOffset μ ε q x := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc : 0 < planarCriticalPoint μ q := planarCriticalPoint_pos (mu_ne_zero hμq)
    simpa using strictAntiOn_positiveEnergyOffset hμq hq0 hε ⟨hx0.le, hlt.le⟩ ⟨hc.le, le_rfl⟩ hlt
  · simpa using strictMonoOn_positiveEnergyOffset hμq hq0 hε le_rfl hgt.le hgt

/-! ### 2. Turning Branches and `C²` Regularity -/

/-- Predicate characterizing `(y, z)` with `0 < y < c < z < x_*` and energy offset `s ^ 2`. -/
def IsTurningBranchPair (μ ε q s y z : ℝ) : Prop :=
  0 < y ∧ y < planarCriticalPoint μ q ∧ planarCriticalPoint μ q < z ∧
    z < planarZeroIntercept μ q ∧ positiveEnergyOffset μ ε q y = s ^ 2 ∧
    positiveEnergyOffset μ ε q z = s ^ 2

theorem isTurningBranchPair_def (μ ε q s y z : ℝ) : IsTurningBranchPair μ ε q s y z =
    (0 < y ∧ y < planarCriticalPoint μ q ∧ planarCriticalPoint μ q < z ∧
      z < planarZeroIntercept μ q ∧ positiveEnergyOffset μ ε q y = s ^ 2 ∧
      positiveEnergyOffset μ ε q z = s ^ 2) := rfl

@[simp, grind =] theorem isTurningBranchPair_iff (μ ε q s y z : ℝ) :
    IsTurningBranchPair μ ε q s y z ↔
      0 < y ∧ y < planarCriticalPoint μ q ∧ planarCriticalPoint μ q < z ∧
        z < planarZeroIntercept μ q ∧ positiveEnergyOffset μ ε q y = s ^ 2 ∧
        positiveEnergyOffset μ ε q z = s ^ 2 := Iff.rfl

/-- Lower positive turning branch `y(s) ∈ (0, c)` solving `U(y(s)) - U(c) = s ^ 2`. -/
noncomputable def lowerTurningBranch (μ ε q s : ℝ) : ℝ := by
  classical
  exact if h : ∃ y ∈ Ioo 0 (planarCriticalPoint μ q), positiveEnergyOffset μ ε q y = s ^ 2 then
    Classical.choose h else planarCriticalPoint μ q

theorem lowerTurningBranch_def (μ ε q s : ℝ)
    [Decidable (∃ y ∈ Ioo 0 (planarCriticalPoint μ q), positiveEnergyOffset μ ε q y = s ^ 2)] :
    lowerTurningBranch μ ε q s =
      if h : ∃ y ∈ Ioo 0 (planarCriticalPoint μ q), positiveEnergyOffset μ ε q y = s ^ 2 then
        Classical.choose h else planarCriticalPoint μ q := by
  dsimp only [lowerTurningBranch]; convert rfl

/-- Upper positive turning branch `z(s) ∈ (c, x_*)` solving `U(z(s)) - U(c) = s ^ 2`. -/
noncomputable def upperTurningBranch (μ ε q s : ℝ) : ℝ := by
  classical
  exact if h : ∃ z ∈ Ioo (planarCriticalPoint μ q) (planarZeroIntercept μ q),
      positiveEnergyOffset μ ε q z = s ^ 2 then Classical.choose h else planarCriticalPoint μ q

theorem upperTurningBranch_def (μ ε q s : ℝ)
    [Decidable (∃ z ∈ Ioo (planarCriticalPoint μ q) (planarZeroIntercept μ q),
      positiveEnergyOffset μ ε q z = s ^ 2)] :
    upperTurningBranch μ ε q s =
      if h : ∃ z ∈ Ioo (planarCriticalPoint μ q) (planarZeroIntercept μ q),
          positiveEnergyOffset μ ε q z = s ^ 2 then
        Classical.choose h else planarCriticalPoint μ q := by
  dsimp only [upperTurningBranch]; convert rfl

theorem existsUnique_lowerTurningBranch {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q) :
    ∃! y : ℝ, y ∈ Ioo 0 (planarCriticalPoint μ q) ∧ positiveEnergyOffset μ ε q y = s ^ 2 := by
  have hc : 0 < planarCriticalPoint μ q := planarCriticalPoint_pos (mu_ne_zero hμq)
  have h0 := positiveEnergyOffset_zero hμq hq0 hε
  obtain ⟨y, hy_m, hy_eq⟩ := intermediate_value_Icc' hc.le
    (continuous_positiveEnergyOffset μ ε hq0).continuousOn (by
      rw [positiveEnergyOffset_planarCriticalPoint, h0]; exact ⟨sq_nonneg s, by nlinarith⟩)
  have hy0 : 0 < y := lt_of_le_of_ne hy_m.1 fun h ↦ by rw [← h, h0] at hy_eq; nlinarith
  have hyc : y < planarCriticalPoint μ q := lt_of_le_of_ne hy_m.2 fun h ↦ by
    rw [h, positiveEnergyOffset_planarCriticalPoint] at hy_eq; nlinarith [sq_pos_of_pos hs0]
  exact ⟨y, ⟨⟨hy0, hyc⟩, hy_eq⟩, fun y' ⟨hy', hy'_eq⟩ ↦
    (strictAntiOn_positiveEnergyOffset hμq hq0 hε).injOn
      ⟨hy'.1.le, hy'.2.le⟩ ⟨hy0.le, hyc.le⟩ (hy'_eq.trans hy_eq.symm)⟩

theorem existsUnique_upperTurningBranch {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q) :
    ∃! z : ℝ, z ∈ Ioo (planarCriticalPoint μ q) (planarZeroIntercept μ q) ∧
      positiveEnergyOffset μ ε q z = s ^ 2 := by
  have hcx := planarCriticalPoint_lt_planarZeroIntercept (mu_ne_zero hμq) hq0 (q_ne_one hμq)
  have hx := positiveEnergyOffset_planarZeroIntercept hμq hq0 hε
  obtain ⟨z, hz_m, hz_eq⟩ := intermediate_value_Icc hcx.le
    (continuous_positiveEnergyOffset μ ε hq0).continuousOn (by
      rw [positiveEnergyOffset_planarCriticalPoint, hx]; exact ⟨sq_nonneg s, by nlinarith⟩)
  have hcz : planarCriticalPoint μ q < z := lt_of_le_of_ne hz_m.1 fun h ↦ by
    rw [← h, positiveEnergyOffset_planarCriticalPoint] at hz_eq; nlinarith [sq_pos_of_pos hs0]
  have hzx : z < planarZeroIntercept μ q := lt_of_le_of_ne hz_m.2 fun h ↦ by
    rw [h, hx] at hz_eq; nlinarith
  exact ⟨z, ⟨⟨hcz, hzx⟩, hz_eq⟩, fun z' ⟨hz', hz'_eq⟩ ↦
    (strictMonoOn_positiveEnergyOffset hμq hq0 hε).injOn
      hz'.1.le hcz.le (hz'_eq.trans hz_eq.symm)⟩

theorem lowerTurningBranch_spec {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q) :
    lowerTurningBranch μ ε q s ∈ Ioo 0 (planarCriticalPoint μ q) ∧
      positiveEnergyOffset μ ε q (lowerTurningBranch μ ε q s) = s ^ 2 := by
  have hex : ∃ y ∈ Ioo 0 (planarCriticalPoint μ q), positiveEnergyOffset μ ε q y = s ^ 2 :=
    let ⟨y, hy, _⟩ := existsUnique_lowerTurningBranch hμq hq0 hε hs0 hsγ; ⟨y, hy.1, hy.2⟩
  rw [lowerTurningBranch]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex

theorem upperTurningBranch_spec {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q) :
    upperTurningBranch μ ε q s ∈ Ioo (planarCriticalPoint μ q) (planarZeroIntercept μ q) ∧
      positiveEnergyOffset μ ε q (upperTurningBranch μ ε q s) = s ^ 2 := by
  have hex : ∃ z ∈ Ioo (planarCriticalPoint μ q) (planarZeroIntercept μ q),
      positiveEnergyOffset μ ε q z = s ^ 2 :=
    let ⟨z, hz, _⟩ := existsUnique_upperTurningBranch hμq hq0 hε hs0 hsγ; ⟨z, hz.1, hz.2⟩
  rw [upperTurningBranch]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex

theorem lowerTurningBranch_eq_of_mem_Ioo {μ ε q s y : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q)
    (hy : y ∈ Ioo 0 (planarCriticalPoint μ q)) (hEq : positiveEnergyOffset μ ε q y = s ^ 2) :
    lowerTurningBranch μ ε q s = y :=
  (existsUnique_lowerTurningBranch hμq hq0 hε hs0 hsγ).unique
    (lowerTurningBranch_spec hμq hq0 hε hs0 hsγ) ⟨hy, hEq⟩

theorem upperTurningBranch_eq_of_mem_Ioo {μ ε q s z : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q)
    (hz : z ∈ Ioo (planarCriticalPoint μ q) (planarZeroIntercept μ q))
    (hEq : positiveEnergyOffset μ ε q z = s ^ 2) : upperTurningBranch μ ε q s = z :=
  (existsUnique_upperTurningBranch hμq hq0 hε hs0 hsγ).unique
    (upperTurningBranch_spec hμq hq0 hε hs0 hsγ) ⟨hz, hEq⟩

theorem isTurningBranchPair_lowerTurningBranch_upperTurningBranch {μ ε q s : ℝ}
    (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q) (hε : ε * |μ| = μ) (hs0 : 0 < s)
    (hsγ : s < planarThresholdGamma μ ε q) :
    IsTurningBranchPair μ ε q s (lowerTurningBranch μ ε q s) (upperTurningBranch μ ε q s) :=
  let ⟨⟨hy0, hyc⟩, hEy⟩ := lowerTurningBranch_spec hμq hq0 hε hs0 hsγ
  let ⟨⟨hcz, hzx⟩, hEz⟩ := upperTurningBranch_spec hμq hq0 hε hs0 hsγ
  ⟨hy0, hyc, hcz, hzx, hEy, hEz⟩

theorem existsUnique_turningBranchPair {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q) :
    ∃! p : ℝ × ℝ, IsTurningBranchPair μ ε q s p.1 p.2 :=
  ⟨(lowerTurningBranch μ ε q s, upperTurningBranch μ ε q s),
    isTurningBranchPair_lowerTurningBranch_upperTurningBranch hμq hq0 hε hs0 hsγ,
    fun ⟨_, _⟩ ⟨hy0, hyc, hcz, hzx, hEy, hEz⟩ ↦ Prod.ext
      (lowerTurningBranch_eq_of_mem_Ioo hμq hq0 hε hs0 hsγ ⟨hy0, hyc⟩ hEy).symm
      (upperTurningBranch_eq_of_mem_Ioo hμq hq0 hε hs0 hsγ ⟨hcz, hzx⟩ hEz).symm⟩

theorem strictAntiOn_lowerTurningBranch {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    StrictAntiOn (lowerTurningBranch μ ε q) (Ioo 0 (planarThresholdGamma μ ε q)) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have h1 := lowerTurningBranch_spec hμq hq0 hε hs₁.1 hs₁.2
  have h2 := lowerTurningBranch_spec hμq hq0 hε hs₂.1 hs₂.2
  by_contra hle; push Not at hle
  have hE := (strictAntiOn_positiveEnergyOffset hμq hq0 hε).antitoneOn
    ⟨h1.1.1.le, h1.1.2.le⟩ ⟨h2.1.1.le, h2.1.2.le⟩ hle
  rw [h1.2, h2.2] at hE; nlinarith [hs₁.1, hs₂.1]

theorem strictMonoOn_upperTurningBranch {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    StrictMonoOn (upperTurningBranch μ ε q) (Ioo 0 (planarThresholdGamma μ ε q)) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have h1 := upperTurningBranch_spec hμq hq0 hε hs₁.1 hs₁.2
  have h2 := upperTurningBranch_spec hμq hq0 hε hs₂.1 hs₂.2
  by_contra hle; push Not at hle
  have hE := (strictMonoOn_positiveEnergyOffset hμq hq0 hε).monotoneOn h2.1.1.le h1.1.1.le hle
  rw [h1.2, h2.2] at hE; nlinarith [hs₁.1, hs₂.1]

theorem image_lowerTurningBranch_Ioo {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    lowerTurningBranch μ ε q '' Ioo 0 (planarThresholdGamma μ ε q) =
      Ioo 0 (planarCriticalPoint μ q) := by
  ext y; refine ⟨fun ⟨s, hs, h⟩ ↦ h ▸ (lowerTurningBranch_spec hμq hq0 hε hs.1 hs.2).1, fun hy ↦ ?_⟩
  have hc : 0 < planarCriticalPoint μ q := planarCriticalPoint_pos (mu_ne_zero hμq)
  have hEp := positiveEnergyOffset_pos_of_ne_critical hμq hq0 hε hy.1 hy.2.ne
  have hsγ : Real.sqrt (positiveEnergyOffset μ ε q y) < planarThresholdGamma μ ε q := by
    rw [← Real.sqrt_sq (planarThresholdGamma_pos_of_well hμq hq0 hε).le]
    refine Real.sqrt_lt_sqrt hEp.le (positiveEnergyOffset_zero hμq hq0 hε ▸
      strictAntiOn_positiveEnergyOffset hμq hq0 hε ⟨le_rfl, hc.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1)
  exact ⟨_, ⟨Real.sqrt_pos.mpr hEp, hsγ⟩, lowerTurningBranch_eq_of_mem_Ioo hμq hq0 hε
    (Real.sqrt_pos.mpr hEp) hsγ hy (Real.sq_sqrt hEp.le).symm⟩

theorem image_upperTurningBranch_Ioo {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    upperTurningBranch μ ε q '' Ioo 0 (planarThresholdGamma μ ε q) =
      Ioo (planarCriticalPoint μ q) (planarZeroIntercept μ q) := by
  ext z; refine ⟨fun ⟨s, hs, h⟩ ↦ h ▸ (upperTurningBranch_spec hμq hq0 hε hs.1 hs.2).1, fun hz ↦ ?_⟩
  have hc : 0 < planarCriticalPoint μ q := planarCriticalPoint_pos (mu_ne_zero hμq)
  have hEp := positiveEnergyOffset_pos_of_ne_critical hμq hq0 hε (hc.trans hz.1) hz.1.ne'
  have hsγ : Real.sqrt (positiveEnergyOffset μ ε q z) < planarThresholdGamma μ ε q := by
    rw [← Real.sqrt_sq (planarThresholdGamma_pos_of_well hμq hq0 hε).le]
    refine Real.sqrt_lt_sqrt hEp.le (positiveEnergyOffset_planarZeroIntercept hμq hq0 hε ▸
      strictMonoOn_positiveEnergyOffset hμq hq0 hε hz.1.le (hz.1.trans hz.2).le hz.2)
  exact ⟨_, ⟨Real.sqrt_pos.mpr hEp, hsγ⟩, upperTurningBranch_eq_of_mem_Ioo hμq hq0 hε
    (Real.sqrt_pos.mpr hEp) hsγ hz (Real.sq_sqrt hEp.le).symm⟩

private lemma continuousAt_of_strictMonoOn_Ioo {f : ℝ → ℝ} {a b c d s : ℝ}
    (hmono : StrictMonoOn f (Ioo a b)) (himg : f '' Ioo a b = Ioo c d) (hs : s ∈ Ioo a b) :
    ContinuousAt f s := by
  have hfs : f s ∈ Ioo c d := himg ▸ ⟨s, hs, rfl⟩
  rw [Metric.continuousAt_iff]; intro δ hδ
  have hlo : max ((c + f s) / 2) (f s - δ / 2) ∈ Ioo c d :=
    ⟨lt_max_of_lt_left (by linarith [hfs.1]),
      (max_lt (by linarith [hfs.1]) (by linarith)).trans hfs.2⟩
  have hhi : min ((f s + d) / 2) (f s + δ / 2) ∈ Ioo c d :=
    ⟨hfs.1.trans (lt_min (by linarith [hfs.2]) (by linarith)),
      (min_le_left _ _).trans_lt (by linarith [hfs.2])⟩
  rw [← himg] at hlo hhi; obtain ⟨s₁, hs₁, e₁⟩ := hlo; obtain ⟨s₂, hs₂, e₂⟩ := hhi
  have hs₁_lt : s₁ < s := by
    by_contra h; push Not at h
    have hm := hmono.monotoneOn hs hs₁ h
    have hlt : f s₁ < f s := e₁.symm ▸ max_lt (by linarith [hfs.1]) (by linarith)
    linarith
  have hs₂_gt : s < s₂ := by
    by_contra h; push Not at h
    have hm := hmono.monotoneOn hs₂ hs h
    have hlt : f s < f s₂ := e₂.symm ▸ lt_min (by linarith [hfs.2]) (by linarith)
    linarith
  refine ⟨min (s - s₁) (s₂ - s), lt_min (by linarith) (by linarith), fun t ht ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at ht
  have ht1 : s₁ < t := by linarith [min_le_left (s - s₁) (s₂ - s)]
  have ht2 : t < s₂ := by linarith [min_le_right (s - s₁) (s₂ - s)]
  have htm : t ∈ Ioo a b := ⟨hs₁.1.trans ht1, ht2.trans hs₂.2⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [e₁ ▸ hmono hs₁ htm ht1, le_max_right ((c + f s) / 2) (f s - δ / 2)],
    by linarith [e₂ ▸ hmono htm hs₂ ht2, min_le_right ((f s + d) / 2) (f s + δ / 2)]⟩

private lemma tendsto_left_of_strictMonoOn_Ioo {f : ℝ → ℝ} {a b c d : ℝ} (hcd : c < d)
    (hmono : StrictMonoOn f (Ioo a b)) (himg : f '' Ioo a b = Ioo c d) :
    Tendsto f (𝓝[>] a) (𝓝 c) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
  have hy : min ((c + d) / 2) (c + δ / 2) ∈ Ioo c d :=
    ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩
  rw [← himg] at hy; obtain ⟨s₀, hs₀, heq⟩ := hy
  refine ⟨s₀ - a, sub_pos.mpr hs₀.1, fun t (ht : a < t) hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht)] at hdist
  have hts : t < s₀ := by linarith
  have hft : f t ∈ Ioo c d := himg ▸ ⟨t, ⟨ht, hts.trans hs₀.2⟩, rfl⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hft.1)]
  linarith [heq ▸ hmono ⟨ht, hts.trans hs₀.2⟩ hs₀ hts, min_le_right ((c + d) / 2) (c + δ / 2)]

private lemma tendsto_right_of_strictMonoOn_Ioo {f : ℝ → ℝ} {a b c d : ℝ} (hcd : c < d)
    (hmono : StrictMonoOn f (Ioo a b)) (himg : f '' Ioo a b = Ioo c d) :
    Tendsto f (𝓝[<] b) (𝓝 d) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
  have hy : max ((c + d) / 2) (d - δ / 2) ∈ Ioo c d :=
    ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) (by linarith)⟩
  rw [← himg] at hy; obtain ⟨s₀, hs₀, heq⟩ := hy
  refine ⟨b - s₀, sub_pos.mpr hs₀.2, fun t (ht : t < b) hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht)] at hdist
  have hst : s₀ < t := by linarith
  have hft : f t ∈ Ioo c d := himg ▸ ⟨t, ⟨hs₀.1.trans hst, ht⟩, rfl⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hft.2)]
  linarith [heq ▸ hmono hs₀ ⟨hs₀.1.trans hst, ht⟩ hst, le_max_right ((c + d) / 2) (d - δ / 2)]

private lemma neg_image_Ioo {f : ℝ → ℝ} {a b c d : ℝ} (himg : f '' Ioo a b = Ioo c d) :
    (fun s ↦ -f s) '' Ioo a b = Ioo (-d) (-c) := by
  ext y; refine ⟨fun ⟨s, hs, h⟩ ↦ ?_, fun hy ↦ ?_⟩
  · have hm : f s ∈ Ioo c d := himg ▸ ⟨s, hs, rfl⟩
    subst h; exact ⟨neg_lt_neg hm.2, neg_lt_neg hm.1⟩
  · have hm : -y ∈ Ioo c d := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [← himg] at hm; obtain ⟨s, hs, h⟩ := hm; exact ⟨s, hs, by linarith⟩

theorem continuousOn_lowerTurningBranch {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    ContinuousOn (lowerTurningBranch μ ε q) (Ioo 0 (planarThresholdGamma μ ε q)) := fun _ hs ↦
  (((continuousAt_of_strictMonoOn_Ioo (strictAntiOn_lowerTurningBranch hμq hq0 hε).neg
    (neg_image_Ioo (image_lowerTurningBranch_Ioo hμq hq0 hε)) hs).neg).congr
      (Eventually.of_forall fun _ ↦ by simp)).continuousWithinAt

theorem continuousOn_upperTurningBranch {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    ContinuousOn (upperTurningBranch μ ε q) (Ioo 0 (planarThresholdGamma μ ε q)) := fun _ hs ↦
  (continuousAt_of_strictMonoOn_Ioo (strictMonoOn_upperTurningBranch hμq hq0 hε)
    (image_upperTurningBranch_Ioo hμq hq0 hε) hs).continuousWithinAt

theorem tendsto_lowerTurningBranch_zero {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    Tendsto (lowerTurningBranch μ ε q) (𝓝[>] 0) (𝓝 (planarCriticalPoint μ q)) := by
  have hc : 0 < planarCriticalPoint μ q := planarCriticalPoint_pos (mu_ne_zero hμq)
  simpa using (tendsto_left_of_strictMonoOn_Ioo (by linarith : -planarCriticalPoint μ q < -0)
    (strictAntiOn_lowerTurningBranch hμq hq0 hε).neg
    (neg_image_Ioo (image_lowerTurningBranch_Ioo hμq hq0 hε))).neg

theorem tendsto_upperTurningBranch_zero {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    Tendsto (upperTurningBranch μ ε q) (𝓝[>] 0) (𝓝 (planarCriticalPoint μ q)) :=
  tendsto_left_of_strictMonoOn_Ioo
    (planarCriticalPoint_lt_planarZeroIntercept (mu_ne_zero hμq) hq0 (q_ne_one hμq))
    (strictMonoOn_upperTurningBranch hμq hq0 hε) (image_upperTurningBranch_Ioo hμq hq0 hε)

theorem tendsto_lowerTurningBranch_gamma {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    Tendsto (lowerTurningBranch μ ε q) (𝓝[<] planarThresholdGamma μ ε q) (𝓝 0) := by
  have hc : 0 < planarCriticalPoint μ q := planarCriticalPoint_pos (mu_ne_zero hμq)
  simpa using (tendsto_right_of_strictMonoOn_Ioo (by linarith : -planarCriticalPoint μ q < -0)
    (strictAntiOn_lowerTurningBranch hμq hq0 hε).neg
    (neg_image_Ioo (image_lowerTurningBranch_Ioo hμq hq0 hε))).neg

theorem tendsto_upperTurningBranch_gamma {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    Tendsto (upperTurningBranch μ ε q) (𝓝[<] planarThresholdGamma μ ε q)
      (𝓝 (planarZeroIntercept μ q)) :=
  tendsto_right_of_strictMonoOn_Ioo
    (planarCriticalPoint_lt_planarZeroIntercept (mu_ne_zero hμq) hq0 (q_ne_one hμq))
    (strictMonoOn_upperTurningBranch hμq hq0 hε) (image_upperTurningBranch_Ioo hμq hq0 hε)

private lemma hasDerivAt_branch_aux {μ ε q s : ℝ} {b : ℝ → ℝ} (hq0 : 0 < q) (hs0 : 0 < s)
    (hb0 : 0 < b s) (hU1 : planarPotentialUDeriv1 μ ε q (b s) ≠ 0) (hcont : ContinuousAt b s)
    (heq : ∀ᶠ t in 𝓝 s, positiveEnergyOffset μ ε q (b t) = t ^ 2 ∧ 0 < t) :
    HasDerivAt b (2 * s / planarPotentialUDeriv1 μ ε q (b s)) s := by
  have hEs := heq.self_of_nhds.1
  have hφ : HasDerivAt (fun u ↦ Real.sqrt (positiveEnergyOffset μ ε q u))
      (planarPotentialUDeriv1 μ ε q (b s) / (2 * s)) (b s) :=
    ((hasDerivAt_positiveEnergyOffset_of_pos μ ε hq0 hb0).sqrt
      (by rw [hEs]; exact (sq_pos_of_pos hs0).ne')).congr_deriv (by rw [hEs, Real.sqrt_sq hs0.le])
  exact (hφ.of_local_left_inverse hcont (div_ne_zero hU1 (by positivity))
    (heq.mono fun _ ⟨ht, ht0⟩ ↦ by rw [ht, Real.sqrt_sq ht0.le])).congr_deriv (by rw [inv_div])

theorem hasDerivAt_lowerTurningBranch {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q) :
    HasDerivAt (lowerTurningBranch μ ε q)
      (2 * s / planarPotentialUDeriv1 μ ε q (lowerTurningBranch μ ε q s)) s := by
  have hspec := lowerTurningBranch_spec hμq hq0 hε hs0 hsγ
  refine hasDerivAt_branch_aux hq0 hs0 hspec.1.1
    (planarPotentialUDeriv1_neg_of_lt_planarCriticalPoint hμq hε hspec.1.1 hspec.1.2).ne
    ((continuousOn_lowerTurningBranch hμq hq0 hε).continuousAt (Ioo_mem_nhds hs0 hsγ)) ?_
  filter_upwards [Ioo_mem_nhds hs0 hsγ] with t ht
  exact ⟨(lowerTurningBranch_spec hμq hq0 hε ht.1 ht.2).2, ht.1⟩

theorem hasDerivAt_upperTurningBranch {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q) :
    HasDerivAt (upperTurningBranch μ ε q)
      (2 * s / planarPotentialUDeriv1 μ ε q (upperTurningBranch μ ε q s)) s := by
  have hc : 0 < planarCriticalPoint μ q := planarCriticalPoint_pos (mu_ne_zero hμq)
  have hspec := upperTurningBranch_spec hμq hq0 hε hs0 hsγ
  refine hasDerivAt_branch_aux hq0 hs0 (hc.trans hspec.1.1)
    (planarPotentialUDeriv1_pos_of_planarCriticalPoint_lt hμq hε hspec.1.1).ne'
    ((continuousOn_upperTurningBranch hμq hq0 hε).continuousAt (Ioo_mem_nhds hs0 hsγ)) ?_
  filter_upwards [Ioo_mem_nhds hs0 hsγ] with t ht
  exact ⟨(upperTurningBranch_spec hμq hq0 hε ht.1 ht.2).2, ht.1⟩

theorem deriv_lowerTurningBranch_neg {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q) :
    deriv (lowerTurningBranch μ ε q) s < 0 := by
  rw [(hasDerivAt_lowerTurningBranch hμq hq0 hε hs0 hsγ).deriv]
  have h := lowerTurningBranch_spec hμq hq0 hε hs0 hsγ
  exact div_neg_of_pos_of_neg (by positivity)
    (planarPotentialUDeriv1_neg_of_lt_planarCriticalPoint hμq hε h.1.1 h.1.2)

theorem deriv_upperTurningBranch_pos {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q) :
    0 < deriv (upperTurningBranch μ ε q) s := by
  rw [(hasDerivAt_upperTurningBranch hμq hq0 hε hs0 hsγ).deriv]
  exact div_pos (by positivity) (planarPotentialUDeriv1_pos_of_planarCriticalPoint_lt hμq hε
    (upperTurningBranch_spec hμq hq0 hε hs0 hsγ).1.1)

/-- Second-derivative rational expression `2 * (U'(u)^2 - 2 (U(u) - U(c)) U''(u)) / U'(u)^3`. -/
noncomputable def turningBranchSecondDeriv (μ ε q u : ℝ) : ℝ :=
  2 * (planarPotentialUDeriv1 μ ε q u ^ 2 -
      2 * positiveEnergyOffset μ ε q u * planarPotentialUDeriv2 μ ε q u) /
    planarPotentialUDeriv1 μ ε q u ^ 3

theorem turningBranchSecondDeriv_def (μ ε q : ℝ) : turningBranchSecondDeriv μ ε q = fun u ↦
    2 * (planarPotentialUDeriv1 μ ε q u ^ 2 -
        2 * positiveEnergyOffset μ ε q u * planarPotentialUDeriv2 μ ε q u) /
      planarPotentialUDeriv1 μ ε q u ^ 3 := rfl

@[simp, grind =] theorem turningBranchSecondDeriv_apply (μ ε q u : ℝ) :
    turningBranchSecondDeriv μ ε q u =
      2 * (planarPotentialUDeriv1 μ ε q u ^ 2 -
          2 * positiveEnergyOffset μ ε q u * planarPotentialUDeriv2 μ ε q u) /
        planarPotentialUDeriv1 μ ε q u ^ 3 := rfl

private lemma hasDerivAt_deriv_branch_aux {μ ε q s : ℝ} {b : ℝ → ℝ}
    (hb0 : 0 < b s) (hU1 : planarPotentialUDeriv1 μ ε q (b s) ≠ 0)
    (hEs : positiveEnergyOffset μ ε q (b s) = s ^ 2)
    (hb' : HasDerivAt b (2 * s / planarPotentialUDeriv1 μ ε q (b s)) s)
    (hev : deriv b =ᶠ[𝓝 s] fun t ↦ 2 * t / planarPotentialUDeriv1 μ ε q (b t)) :
    HasDerivAt (deriv b) (turningBranchSecondDeriv μ ε q (b s)) s := by
  have hden := (hasDerivAt_planarPotentialUDeriv1 μ ε q hb0).comp s hb'
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
  refine ((hnum.fun_div hden hU1).congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [Function.comp_apply]; rw [turningBranchSecondDeriv_apply, hEs]; field_simp [hU1]

theorem hasDerivAt_deriv_lowerTurningBranch {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q) :
    HasDerivAt (deriv (lowerTurningBranch μ ε q))
      (turningBranchSecondDeriv μ ε q (lowerTurningBranch μ ε q s)) s := by
  have hspec := lowerTurningBranch_spec hμq hq0 hε hs0 hsγ
  refine hasDerivAt_deriv_branch_aux hspec.1.1
    (planarPotentialUDeriv1_neg_of_lt_planarCriticalPoint hμq hε hspec.1.1 hspec.1.2).ne hspec.2
    (hasDerivAt_lowerTurningBranch hμq hq0 hε hs0 hsγ) ?_
  filter_upwards [Ioo_mem_nhds hs0 hsγ] with t ht
  exact (hasDerivAt_lowerTurningBranch hμq hq0 hε ht.1 ht.2).deriv

theorem hasDerivAt_deriv_upperTurningBranch {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q) :
    HasDerivAt (deriv (upperTurningBranch μ ε q))
      (turningBranchSecondDeriv μ ε q (upperTurningBranch μ ε q s)) s := by
  have hc : 0 < planarCriticalPoint μ q := planarCriticalPoint_pos (mu_ne_zero hμq)
  have hspec := upperTurningBranch_spec hμq hq0 hε hs0 hsγ
  refine hasDerivAt_deriv_branch_aux (hc.trans hspec.1.1)
    (planarPotentialUDeriv1_pos_of_planarCriticalPoint_lt hμq hε hspec.1.1).ne' hspec.2
    (hasDerivAt_upperTurningBranch hμq hq0 hε hs0 hsγ) ?_
  filter_upwards [Ioo_mem_nhds hs0 hsγ] with t ht
  exact (hasDerivAt_upperTurningBranch hμq hq0 hε ht.1 ht.2).deriv

private lemma continuousOn_turningBranchSecondDeriv_comp {μ ε q γ : ℝ} (hq0 : 0 < q) {b : ℝ → ℝ}
    (hb_cont : ContinuousOn b (Ioo 0 γ)) (hb_pos : ∀ s ∈ Ioo 0 γ, 0 < b s)
    (hb_ne : ∀ s ∈ Ioo 0 γ, planarPotentialUDeriv1 μ ε q (b s) ≠ 0) :
    ContinuousOn (fun s ↦ turningBranchSecondDeriv μ ε q (b s)) (Ioo 0 γ) := fun s hs ↦ by
  have h1 := (hasDerivAt_planarPotentialUDeriv1 μ ε q (hb_pos s hs)).continuousAt
  have h2 := (hasDerivAt_planarPotentialUDeriv2 μ ε q (hb_pos s hs)).continuousAt
  have hE := (hasDerivAt_positiveEnergyOffset_of_pos μ ε hq0 (hb_pos s hs)).continuousAt
  exact (((continuousAt_const.mul ((h1.pow 2).sub ((continuousAt_const.mul hE).mul h2))).div
    (h1.pow 3) (pow_ne_zero 3 (hb_ne s hs))).comp
    (hb_cont.continuousAt (Ioo_mem_nhds hs.1 hs.2))).continuousWithinAt

private lemma contDiffOn_two_branch_aux {μ ε q γ : ℝ} {b : ℝ → ℝ} (hq0 : 0 < q)
    (hb_pos : ∀ s ∈ Ioo 0 γ, 0 < b s) (hU1 : ∀ s ∈ Ioo 0 γ, planarPotentialUDeriv1 μ ε q (b s) ≠ 0)
    (hcont : ContinuousOn b (Ioo 0 γ)) (hd1 : ∀ s ∈ Ioo 0 γ, DifferentiableAt ℝ b s)
    (hd2 : ∀ s ∈ Ioo 0 γ, HasDerivAt (deriv b) (turningBranchSecondDeriv μ ε q (b s)) s) :
    ContDiffOn ℝ 2 b (Ioo 0 γ) := by
  rw [show (2 : WithTop (ENat)) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun s hs ↦ (hd1 s hs).differentiableWithinAt, by simp, ?_⟩
  rw [show (1 : WithTop (ENat)) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun s hs ↦ (hd2 s hs).differentiableAt.differentiableWithinAt, by simp,
    contDiffOn_zero.mpr ((continuousOn_turningBranchSecondDeriv_comp hq0 hcont hb_pos hU1).congr
      fun s hs ↦ (hd2 s hs).deriv)⟩

/-- `lowerTurningBranch` is `C²` on `(0, γ)`. -/
theorem contDiffOn_two_lowerTurningBranch {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    ContDiffOn ℝ 2 (lowerTurningBranch μ ε q) (Ioo 0 (planarThresholdGamma μ ε q)) :=
  contDiffOn_two_branch_aux hq0 (fun _ hs ↦ (lowerTurningBranch_spec hμq hq0 hε hs.1 hs.2).1.1)
    (fun _ hs ↦ (planarPotentialUDeriv1_neg_of_lt_planarCriticalPoint hμq hε
      (lowerTurningBranch_spec hμq hq0 hε hs.1 hs.2).1.1
      (lowerTurningBranch_spec hμq hq0 hε hs.1 hs.2).1.2).ne)
    (continuousOn_lowerTurningBranch hμq hq0 hε)
    (fun _ hs ↦ (hasDerivAt_lowerTurningBranch hμq hq0 hε hs.1 hs.2).differentiableAt)
    (fun _ hs ↦ hasDerivAt_deriv_lowerTurningBranch hμq hq0 hε hs.1 hs.2)

/-- `upperTurningBranch` is `C²` on `(0, γ)`. -/
theorem contDiffOn_two_upperTurningBranch {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    ContDiffOn ℝ 2 (upperTurningBranch μ ε q) (Ioo 0 (planarThresholdGamma μ ε q)) :=
  contDiffOn_two_branch_aux hq0
    (fun _ hs ↦ (planarCriticalPoint_pos (mu_ne_zero hμq)).trans
      (upperTurningBranch_spec hμq hq0 hε hs.1 hs.2).1.1)
    (fun _ hs ↦ (planarPotentialUDeriv1_pos_of_planarCriticalPoint_lt hμq hε
      (upperTurningBranch_spec hμq hq0 hε hs.1 hs.2).1.1).ne')
    (continuousOn_upperTurningBranch hμq hq0 hε)
    (fun _ hs ↦ (hasDerivAt_upperTurningBranch hμq hq0 hε hs.1 hs.2).differentiableAt)
    (fun _ hs ↦ hasDerivAt_deriv_upperTurningBranch hμq hq0 hε hs.1 hs.2)

private lemma tendsto_deriv1_div_sub {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hε : ε * |μ| = μ) :
    Tendsto (fun u ↦ planarPotentialUDeriv1 μ ε q u / (u - planarCriticalPoint μ q))
      (𝓝[≠] planarCriticalPoint μ q) (𝓝 (2 * μ * (1 - q))) := by
  have hc := planarCriticalPoint_pos (mu_ne_zero hμq) (q := q)
  have hhd := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_planarPotentialUDeriv1 μ ε q hc)
  rw [planarPotentialUDeriv2_planarCriticalPoint (q_ne_one hμq) hε] at hhd
  exact hhd.congr fun u ↦ by
    rw [slope_def_field, planarPotentialUDeriv1_planarCriticalPoint (mu_ne_zero hμq)
      (q_ne_one hμq) hε, sub_zero]

private lemma tendsto_positiveEnergyOffset_div_sq {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    Tendsto (fun u ↦ positiveEnergyOffset μ ε q u / (u - planarCriticalPoint μ q) ^ 2)
      (𝓝[≠] planarCriticalPoint μ q) (𝓝 (μ * (1 - q))) := by
  set c := planarCriticalPoint μ q; have hc : 0 < c := planarCriticalPoint_pos (mu_ne_zero hμq)
  have hf : ∀ᶠ u in 𝓝[≠] c,
      HasDerivAt (positiveEnergyOffset μ ε q) (planarPotentialUDeriv1 μ ε q u) u := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hc)] with u hu
    exact hasDerivAt_positiveEnergyOffset_of_pos μ ε hq0 hu
  have hg : ∀ᶠ u in 𝓝[≠] c, HasDerivAt (fun x ↦ (x - c) ^ 2) (2 * (u - c)) u :=
    Eventually.of_forall fun u ↦ (((hasDerivAt_id u).sub_const c).fun_pow 2).congr_deriv
      (by dsimp only [id_eq]; ring)
  have hg' : ∀ᶠ u in 𝓝[≠] c, 2 * (u - c) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ c)
    exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr hu)
  have hslope : Tendsto (fun u ↦ planarPotentialUDeriv1 μ ε q u / (2 * (u - c)))
      (𝓝[≠] c) (𝓝 (μ * (1 - q))) := by
    have h := (tendsto_deriv1_div_sub hμq hε).const_mul (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * (2 * μ * (1 - q)) = μ * (1 - q) by ring] at h
    exact h.congr fun u ↦ by dsimp only [c]; rw [one_div, inv_mul_eq_div, div_div]; ring_nf
  refine HasDerivAt.lhopital_zero_nhdsNE hf hg hg' ?_ ?_ hslope
  · have hcont := (hasDerivAt_positiveEnergyOffset_of_pos μ ε hq0 hc).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {c}ᶜ))
    rwa [positiveEnergyOffset_planarCriticalPoint] at hcont
  · have hcont : Continuous (fun x : ℝ ↦ (x - c) ^ 2) := (continuous_id.sub continuous_const).pow 2
    simpa only [sub_self, zero_pow two_ne_zero] using
      (hcont.tendsto c).mono_left (nhdsWithin_le_nhds (s := {c}ᶜ))

private lemma tendsto_deriv_branch_zero_aux {μ ε q sgn : ℝ} {b : ℝ → ℝ} (hμq : 0 < μ * (1 - q))
    (hq0 : 0 < q) (hε : ε * |μ| = μ) (hb : Tendsto b (𝓝[>] 0) (𝓝[≠] planarCriticalPoint μ q))
    (hev : ∀ᶠ s in 𝓝[>] 0, deriv b s = sgn * 2 *
      Real.sqrt (positiveEnergyOffset μ ε q (b s) / (b s - planarCriticalPoint μ q) ^ 2) /
      (planarPotentialUDeriv1 μ ε q (b s) / (b s - planarCriticalPoint μ q))) :
    Tendsto (deriv b) (𝓝[>] 0) (𝓝 (sgn / Real.sqrt (μ * (1 - q)))) := by
  have hratio := (((tendsto_positiveEnergyOffset_div_sq hμq hq0 hε).sqrt).const_mul
    (sgn * 2)).div (tendsto_deriv1_div_sub hμq hε) (by linarith)
  have hval : sgn * 2 * Real.sqrt (μ * (1 - q)) / (2 * μ * (1 - q)) =
      sgn / Real.sqrt (μ * (1 - q)) := by
    have hsq : Real.sqrt (μ * (1 - q)) ≠ 0 := (Real.sqrt_pos.mpr hμq).ne'
    have hmul : 2 * μ * (1 - q) = 2 * (Real.sqrt (μ * (1 - q)) * Real.sqrt (μ * (1 - q))) := by
      rw [Real.mul_self_sqrt hμq.le]; ring
    rw [hmul]; field_simp [hsq]
  rw [← hval]; exact (hratio.comp hb).congr' (hev.mono fun _ h ↦ h.symm)

/-- Taylor limit of `y'(s)` as `s → 0⁺`: `y'(s) → -1 / √(μ (1 - q))`. -/
theorem tendsto_deriv_lowerTurningBranch_zero {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    Tendsto (deriv (lowerTurningBranch μ ε q)) (𝓝[>] 0) (𝓝 (-1 / Real.sqrt (μ * (1 - q)))) := by
  have hγ := planarThresholdGamma_pos_of_well hμq hq0 hε
  refine tendsto_deriv_branch_zero_aux hμq hq0 hε
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_lowerTurningBranch_zero hμq hq0 hε) (by
        filter_upwards [Ioo_mem_nhdsGT hγ] with s hs
        exact (lowerTurningBranch_spec hμq hq0 hε hs.1 hs.2).1.2.ne)) ?_
  filter_upwards [Ioo_mem_nhdsGT hγ] with s hs
  have hspec := lowerTurningBranch_spec hμq hq0 hε hs.1 hs.2
  rw [(hasDerivAt_lowerTurningBranch hμq hq0 hε hs.1 hs.2).deriv, hspec.2,
    Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs.1.le,
    show (lowerTurningBranch μ ε q s - planarCriticalPoint μ q) ^ 2 =
      (planarCriticalPoint μ q - lowerTurningBranch μ ε q s) ^ 2 by ring,
    Real.sqrt_sq (sub_pos.mpr hspec.1.2).le]
  have h1 : planarCriticalPoint μ q - lowerTurningBranch μ ε q s ≠ 0 := (sub_pos.mpr hspec.1.2).ne'
  have h2 : lowerTurningBranch μ ε q s - planarCriticalPoint μ q ≠ 0 := (sub_neg.mpr hspec.1.2).ne
  have hU1 := (planarPotentialUDeriv1_neg_of_lt_planarCriticalPoint hμq hε hspec.1.1 hspec.1.2).ne
  field_simp [h1, h2, hU1]; ring

/-- Taylor limit of `z'(s)` as `s → 0⁺`: `z'(s) → 1 / √(μ (1 - q))`. -/
theorem tendsto_deriv_upperTurningBranch_zero {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    Tendsto (deriv (upperTurningBranch μ ε q)) (𝓝[>] 0) (𝓝 (1 / Real.sqrt (μ * (1 - q)))) := by
  have hγ := planarThresholdGamma_pos_of_well hμq hq0 hε
  refine tendsto_deriv_branch_zero_aux hμq hq0 hε
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_upperTurningBranch_zero hμq hq0 hε) (by
        filter_upwards [Ioo_mem_nhdsGT hγ] with s hs
        exact (upperTurningBranch_spec hμq hq0 hε hs.1 hs.2).1.1.ne')) ?_
  filter_upwards [Ioo_mem_nhdsGT hγ] with s hs
  have hspec := upperTurningBranch_spec hμq hq0 hε hs.1 hs.2
  rw [(hasDerivAt_upperTurningBranch hμq hq0 hε hs.1 hs.2).deriv, hspec.2,
    Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs.1.le, Real.sqrt_sq (sub_pos.mpr hspec.1.1).le]
  have hne : upperTurningBranch μ ε q s - planarCriticalPoint μ q ≠ 0 := (sub_pos.mpr hspec.1.1).ne'
  have hU1 := (planarPotentialUDeriv1_pos_of_planarCriticalPoint_lt hμq hε hspec.1.1).ne'
  field_simp [hne, hU1]

/-- Exact Taylor limit of `turningBranchSecondDeriv` at `c`:
`lim_{u → c} turningBranchSecondDeriv μ ε q u = -2 * U'''(c) / (3 * U''(c)^2)`. -/
theorem tendsto_turningBranchSecondDeriv_planarCriticalPoint {μ ε q : ℝ} (hμq : 0 < μ * (1 - q))
    (hq0 : 0 < q) (hε : ε * |μ| = μ) :
    Tendsto (turningBranchSecondDeriv μ ε q) (𝓝[≠] planarCriticalPoint μ q)
      (𝓝 (-2 * planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
        (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2))) := by
  set c := planarCriticalPoint μ q; have hc : 0 < c := planarCriticalPoint_pos (mu_ne_zero hμq)
  have hU1c := planarPotentialUDeriv1_planarCriticalPoint (mu_ne_zero hμq) (q_ne_one hμq) hε
  have hU2c := planarPotentialUDeriv2_planarCriticalPoint (q_ne_one hμq) hε
  have hU2c_pos : 0 < planarPotentialUDeriv2 μ ε q c := by rw [hU2c]; linarith
  let num : ℝ → ℝ := fun u ↦ 2 * (planarPotentialUDeriv1 μ ε q u ^ 2 -
    2 * positiveEnergyOffset μ ε q u * planarPotentialUDeriv2 μ ε q u)
  let den : ℝ → ℝ := fun u ↦ planarPotentialUDeriv1 μ ε q u ^ 3
  let num' : ℝ → ℝ := fun u ↦ -4 * positiveEnergyOffset μ ε q u * planarPotentialUDeriv3 ε q u
  let den' : ℝ → ℝ := fun u ↦
    3 * planarPotentialUDeriv1 μ ε q u ^ 2 * planarPotentialUDeriv2 μ ε q u
  have hnf : ∀ᶠ u in 𝓝[≠] c, HasDerivAt num (num' u) u := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hc)] with u hu
    exact ((((hasDerivAt_planarPotentialUDeriv1 μ ε q hu).fun_pow 2).fun_sub
      (((hasDerivAt_positiveEnergyOffset_of_pos μ ε hq0 hu).const_mul 2).fun_mul
        (hasDerivAt_planarPotentialUDeriv2 μ ε q hu))).const_mul 2).congr_deriv (by ring)
  have hdg : ∀ᶠ u in 𝓝[≠] c, HasDerivAt den (den' u) u := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hc)] with u hu
    exact ((hasDerivAt_planarPotentialUDeriv1 μ ε q hu).fun_pow 3).congr_deriv (by ring)
  have hi := planarInflectionPoint_lt_planarCriticalPoint (mu_ne_zero hμq) hq0 (q_ne_one hμq)
  have hden'_ne : ∀ᶠ u in 𝓝[≠] c, den' u ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hi), self_mem_nhdsWithin] with u hu hne
    have hU1 : planarPotentialUDeriv1 μ ε q u ≠ 0 := (lt_or_gt_of_ne hne).elim
      (fun h ↦ (planarPotentialUDeriv1_neg_of_lt_planarCriticalPoint hμq hε
        ((planarInflectionPoint_pos (mu_ne_zero hμq) hq0).trans hu) h).ne)
      (fun h ↦ (planarPotentialUDeriv1_pos_of_planarCriticalPoint_lt hμq hε h).ne')
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hU1))
      (planarPotentialUDeriv2_pos_of_inflection_lt hμq hq0 hε hu).ne'
  have hlim : Tendsto (fun u ↦ num' u / den' u) (𝓝[≠] c)
      (𝓝 (-2 * planarPotentialUDeriv3 ε q c / (3 * planarPotentialUDeriv2 μ ε q c ^ 2))) := by
    have hprod := ((((tendsto_positiveEnergyOffset_div_sq hμq hq0 hε).const_mul (-4)).mul
      ((hasDerivAt_planarPotentialUDeriv3 ε q hc).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)).div ((((tendsto_deriv1_div_sub hμq hε).pow 2).const_mul 3).mul
        ((hasDerivAt_planarPotentialUDeriv2 μ ε q hc).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds))
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (by linarith))) hU2c_pos.ne'))
    have hval : (-4 * (μ * (1 - q)) * planarPotentialUDeriv3 ε q c) /
        (3 * (2 * μ * (1 - q)) ^ 2 * planarPotentialUDeriv2 μ ε q c) =
        -2 * planarPotentialUDeriv3 ε q c / (3 * planarPotentialUDeriv2 μ ε q c ^ 2) := by
      rw [hU2c]; have : μ * (1 - q) ≠ 0 := hμq.ne'; field_simp [this]; ring
    rw [← hval]; refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hne : u ≠ c)
    have hsub : u - planarCriticalPoint μ q ≠ 0 := sub_ne_zero.mpr hne
    dsimp only [Pi.div_apply, num', den']; rw [div_pow]; field_simp [hsub]
  refine HasDerivAt.lhopital_zero_nhdsNE hnf hdg hden'_ne ?_ ?_ hlim
  · have hE := (hasDerivAt_positiveEnergyOffset_of_pos μ ε hq0 hc).continuousAt
    have h1 := (hasDerivAt_planarPotentialUDeriv1 μ ε q hc).continuousAt
    have h2 := (hasDerivAt_planarPotentialUDeriv2 μ ε q hc).continuousAt
    have hcont : ContinuousAt num c := (continuousAt_const.mul ((h1.fun_pow 2).sub
      ((continuousAt_const.mul hE).mul h2)))
    have h0 : num c = 0 := by
      dsimp only [num]; rw [hU1c, positiveEnergyOffset_planarCriticalPoint]; ring
    simpa only [h0] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {c}ᶜ))
  · have hcont : ContinuousAt den c :=
      (hasDerivAt_planarPotentialUDeriv1 μ ε q hc).continuousAt.fun_pow 3
    have h0 : den c = 0 := by dsimp only [den]; rw [hU1c]; ring
    simpa only [h0] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {c}ᶜ))

/-! ### 3. ACP / Bidaut-Véron–Bouhar 4th-Order Convexity Lemma (`F`, `H`, `K`) -/

/-- ACP / Bidaut-Véron–Bouhar auxiliary function
`F(u) = U'(u)^2 - 2 (U(u) - U(c)) U''(u) + (U'''(c) / (3 U''(c)^2)) U'(u)^3`. -/
noncomputable def acpConvexityF (μ ε q u : ℝ) : ℝ :=
  planarPotentialUDeriv1 μ ε q u ^ 2 -
    2 * positiveEnergyOffset μ ε q u * planarPotentialUDeriv2 μ ε q u +
    planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
      (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2) *
      planarPotentialUDeriv1 μ ε q u ^ 3

theorem acpConvexityF_def (μ ε q : ℝ) : acpConvexityF μ ε q = fun u ↦
    planarPotentialUDeriv1 μ ε q u ^ 2 -
      2 * positiveEnergyOffset μ ε q u * planarPotentialUDeriv2 μ ε q u +
      planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
        (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2) *
        planarPotentialUDeriv1 μ ε q u ^ 3 := rfl

@[simp, grind =] theorem acpConvexityF_apply (μ ε q u : ℝ) : acpConvexityF μ ε q u =
    planarPotentialUDeriv1 μ ε q u ^ 2 -
      2 * positiveEnergyOffset μ ε q u * planarPotentialUDeriv2 μ ε q u +
      planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
        (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2) *
        planarPotentialUDeriv1 μ ε q u ^ 3 := rfl

/-- ACP auxiliary quotient `H(u) = -F(u) / U''(u)` on `(x₀, ∞)`. -/
noncomputable def acpConvexityH (μ ε q u : ℝ) : ℝ :=
  -acpConvexityF μ ε q u / planarPotentialUDeriv2 μ ε q u

theorem acpConvexityH_def (μ ε q : ℝ) :
    acpConvexityH μ ε q = fun u ↦ -acpConvexityF μ ε q u / planarPotentialUDeriv2 μ ε q u := rfl

@[simp, grind =] theorem acpConvexityH_apply (μ ε q u : ℝ) :
    acpConvexityH μ ε q u = -acpConvexityF μ ε q u / planarPotentialUDeriv2 μ ε q u := rfl

/-- ACP auxiliary function
`K(u) = -1 + (U'''(c) / (3 U''(c)^2)) * (3 U''(u)^2 / U'''(u) - U'(u))`. -/
noncomputable def acpConvexityK (μ ε q u : ℝ) : ℝ :=
  -1 + planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
    (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2) *
    (3 * planarPotentialUDeriv2 μ ε q u ^ 2 / planarPotentialUDeriv3 ε q u -
      planarPotentialUDeriv1 μ ε q u)

theorem acpConvexityK_def (μ ε q : ℝ) : acpConvexityK μ ε q = fun u ↦
    -1 + planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
      (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2) *
      (3 * planarPotentialUDeriv2 μ ε q u ^ 2 / planarPotentialUDeriv3 ε q u -
        planarPotentialUDeriv1 μ ε q u) := rfl

@[simp, grind =] theorem acpConvexityK_apply (μ ε q u : ℝ) : acpConvexityK μ ε q u =
    -1 + planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
      (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2) *
      (3 * planarPotentialUDeriv2 μ ε q u ^ 2 / planarPotentialUDeriv3 ε q u -
        planarPotentialUDeriv1 μ ε q u) := rfl

/-- Exact second-derivative shift identity with factor `3` in the denominator:
`u''(s) + 2 U'''(c) / (3 U''(c)^2) = 2 F(u) / U'(u)^3`. -/
theorem turningBranchSecondDeriv_add_const_eq {μ ε q u : ℝ}
    (hU1 : planarPotentialUDeriv1 μ ε q u ≠ 0) :
    turningBranchSecondDeriv μ ε q u +
      2 * planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
        (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2) =
      2 * acpConvexityF μ ε q u / planarPotentialUDeriv1 μ ε q u ^ 3 := by
  rw [turningBranchSecondDeriv_apply, acpConvexityF_apply]; field_simp [pow_ne_zero 3 hU1]

/-- Refutation of the untripled denominator: omitting the factor `3` in
`2 U'''(c) / (3 U''(c)^2)` leaves a strictly positive error `4 U'''(c) / (3 U''(c)^2)`. -/
theorem turningBranchSecondDeriv_add_untripled_ne {μ ε q u : ℝ} (hμq : 0 < μ * (1 - q))
    (hq0 : 0 < q) (hε : ε * |μ| = μ) (hu0 : 0 < u) (hne : u ≠ planarCriticalPoint μ q) :
    turningBranchSecondDeriv μ ε q u +
      2 * planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
        planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2 ≠
      2 * acpConvexityF μ ε q u / planarPotentialUDeriv1 μ ε q u ^ 3 := by
  have hU1 : planarPotentialUDeriv1 μ ε q u ≠ 0 := (lt_or_gt_of_ne hne).elim
    (fun h ↦ (planarPotentialUDeriv1_neg_of_lt_planarCriticalPoint hμq hε hu0 h).ne)
    (fun h ↦ (planarPotentialUDeriv1_pos_of_planarCriticalPoint_lt hμq hε h).ne')
  have hcorr := turningBranchSecondDeriv_add_const_eq (μ := μ) (ε := ε) (q := q) hU1
  have hU3 := planarPotentialUDeriv3_pos hμq hq0 hε
    (planarCriticalPoint_pos (q := q) (mu_ne_zero hμq))
  have hU2 : 0 < planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) := by
    rw [planarPotentialUDeriv2_planarCriticalPoint (q_ne_one hμq) hε]; linarith
  have herr : 0 < 4 * planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
      (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2) := by positivity
  intro heq
  have hdiff : 2 * planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
        planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2 -
      2 * planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
        (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2) = 0 := by linarith
  exact herr.ne' (by linear_combination hdiff)

/-- Concrete untripled-denominator counterexample at `μ = 1, ε = 1, q = 1/2, u = 4 > c = 1`. -/
theorem counterexample_turningBranchSecondDeriv_untripled :
    turningBranchSecondDeriv 1 1 (1 / 2) 4 +
      2 * planarPotentialUDeriv3 1 (1 / 2) (planarCriticalPoint 1 (1 / 2)) /
        planarPotentialUDeriv2 1 1 (1 / 2) (planarCriticalPoint 1 (1 / 2)) ^ 2 ≠
      2 * acpConvexityF 1 1 (1 / 2) 4 / planarPotentialUDeriv1 1 1 (1 / 2) 4 ^ 3 := by
  have hc : planarCriticalPoint 1 (1 / 2) = 1 := by simp [planarCriticalPoint_apply]
  exact turningBranchSecondDeriv_add_untripled_ne (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hc]; norm_num)

/-- Pure algebraic factorization of the 4th-order convexity numerator `5 (U''')^2 - 3 U'''' U''`. -/
theorem five_sq_deriv3_sub_three_deriv4_mul_deriv2_eq (μ ε q : ℝ) {u : ℝ} (hu : 0 < u) :
    5 * planarPotentialUDeriv3 ε q u ^ 2 -
      3 * planarPotentialUDeriv4 ε q u * planarPotentialUDeriv2 μ ε q u =
      4 * ε * q * (1 - q) * u ^ (q - 3) *
        (5 * μ * (1 - q) + (2 * q + 1) / 2 * planarPotentialUDeriv2 μ ε q u) := by
  rw [planarPotentialUDeriv2_apply, planarPotentialUDeriv3_apply, planarPotentialUDeriv4_apply]
  have hrpow : (u ^ (q - 2)) ^ 2 = u ^ (q - 3) * u ^ (q - 1) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hu.le, ← Real.rpow_add hu]; congr 1; ring
  linear_combination 20 * ε ^ 2 * q ^ 2 * (1 - q) ^ 2 * hrpow

theorem hasDerivAt_acpConvexityF {μ ε q u : ℝ} (hq0 : 0 < q) (hu : 0 < u) :
    HasDerivAt (acpConvexityF μ ε q)
      (-2 * positiveEnergyOffset μ ε q u * planarPotentialUDeriv3 ε q u +
        planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
          planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2 *
          planarPotentialUDeriv1 μ ε q u ^ 2 * planarPotentialUDeriv2 μ ε q u) u :=
  ((((hasDerivAt_planarPotentialUDeriv1 μ ε q hu).fun_pow 2).fun_sub
    (((hasDerivAt_positiveEnergyOffset_of_pos μ ε hq0 hu).const_mul 2).fun_mul
      (hasDerivAt_planarPotentialUDeriv2 μ ε q hu))).fun_add
    (((hasDerivAt_planarPotentialUDeriv1 μ ε q hu).fun_pow 3).const_mul
      (planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
        (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2)))).congr_deriv
    (by ring)

theorem hasDerivAt_acpConvexityH {μ ε q u : ℝ} (hq0 : 0 < q) (hu : 0 < u)
    (hU2 : planarPotentialUDeriv2 μ ε q u ≠ 0) (hU3 : planarPotentialUDeriv3 ε q u ≠ 0) :
    HasDerivAt (acpConvexityH μ ε q)
      (-acpConvexityK μ ε q u * planarPotentialUDeriv1 μ ε q u ^ 2 *
        planarPotentialUDeriv3 ε q u / planarPotentialUDeriv2 μ ε q u ^ 2) u := by
  refine ((hasDerivAt_acpConvexityF (μ := μ) (ε := ε) hq0 hu).fun_neg.fun_div
    (hasDerivAt_planarPotentialUDeriv2 μ ε q hu) hU2).congr_deriv ?_
  rw [acpConvexityF_apply, acpConvexityK_apply]; field_simp [hU2, hU3]; ring

theorem hasDerivAt_acpConvexityK {μ ε q u : ℝ} (hu : 0 < u)
    (hU3 : planarPotentialUDeriv3 ε q u ≠ 0) :
    HasDerivAt (acpConvexityK μ ε q)
      (planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
        (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2) *
        planarPotentialUDeriv2 μ ε q u *
        (5 * planarPotentialUDeriv3 ε q u ^ 2 -
          3 * planarPotentialUDeriv4 ε q u * planarPotentialUDeriv2 μ ε q u) /
        planarPotentialUDeriv3 ε q u ^ 2) u := by
  have hq := (((hasDerivAt_planarPotentialUDeriv2 μ ε q hu).fun_pow 2).const_mul 3).fun_div
    (hasDerivAt_planarPotentialUDeriv3 ε q hu) hU3
  refine ((hasDerivAt_const u (-1 : ℝ)).fun_add
    ((hq.fun_sub (hasDerivAt_planarPotentialUDeriv1 μ ε q hu)).const_mul
      (planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
        (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2)))).congr_deriv ?_
  field_simp [hU3]; ring

theorem acpConvexityF_planarCriticalPoint {μ ε q : ℝ} (hμ : μ ≠ 0) (hq : q ≠ 1)
    (hε : ε * |μ| = μ) : acpConvexityF μ ε q (planarCriticalPoint μ q) = 0 := by
  rw [acpConvexityF_apply, planarPotentialUDeriv1_planarCriticalPoint hμ hq hε,
    positiveEnergyOffset_planarCriticalPoint]; ring

theorem acpConvexityH_planarCriticalPoint {μ ε q : ℝ} (hμ : μ ≠ 0) (hq : q ≠ 1)
    (hε : ε * |μ| = μ) : acpConvexityH μ ε q (planarCriticalPoint μ q) = 0 := by
  rw [acpConvexityH_apply, acpConvexityF_planarCriticalPoint hμ hq hε, neg_zero, zero_div]

theorem acpConvexityK_planarCriticalPoint {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) : acpConvexityK μ ε q (planarCriticalPoint μ q) = 0 := by
  have hU3 := (planarPotentialUDeriv3_pos hμq hq0 hε
    (planarCriticalPoint_pos (q := q) (mu_ne_zero hμq))).ne'
  have hU2 : planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ≠ 0 := by
    rw [planarPotentialUDeriv2_planarCriticalPoint (q_ne_one hμq) hε]; linarith
  rw [acpConvexityK_apply,
    planarPotentialUDeriv1_planarCriticalPoint (mu_ne_zero hμq) (q_ne_one hμq) hε, sub_zero]
  field_simp [hU2, hU3]; ring

/-- Key positivity theorem of Aronson–Crandall–Peletier / Bidaut-Véron–Bouhar:
`acpConvexityF μ ε q u > 0` for all `u > 0` with `u ≠ c` in BOTH positive-orbit regimes. -/
theorem acpConvexityF_pos {μ ε q u : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hu0 : 0 < u) (hne : u ≠ planarCriticalPoint μ q) :
    0 < acpConvexityF μ ε q u := by
  set c := planarCriticalPoint μ q; set x₀ := planarInflectionPoint μ q
  have hμne := mu_ne_zero hμq; have hqne := q_ne_one hμq
  have hx₀_pos : 0 < x₀ := planarInflectionPoint_pos hμne hq0
  have hx₀_lt : x₀ < c := planarInflectionPoint_lt_planarCriticalPoint hμne hq0 hqne
  have hc_pos : 0 < c := planarCriticalPoint_pos hμne
  have hU2c : 0 < planarPotentialUDeriv2 μ ε q c := by
    rw [planarPotentialUDeriv2_planarCriticalPoint hqne hε]; linarith
  have hC_pos : 0 < planarPotentialUDeriv3 ε q c / (3 * planarPotentialUDeriv2 μ ε q c ^ 2) :=
    div_pos (planarPotentialUDeriv3_pos hμq hq0 hε hc_pos)
      (mul_pos (by norm_num) (sq_pos_of_pos hU2c))
  have hK_mono : StrictMonoOn (acpConvexityK μ ε q) (Ioi x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi x₀) (fun x hx ↦
      (hasDerivAt_acpConvexityK (hx₀_pos.trans hx)
        (planarPotentialUDeriv3_pos hμq hq0 hε (hx₀_pos.trans hx)).ne').continuousAt
        |>.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ioi] at hx; have hx0 : 0 < x := hx₀_pos.trans hx
    have hU3x := planarPotentialUDeriv3_pos hμq hq0 hε hx0
    have hU2x := planarPotentialUDeriv2_pos_of_inflection_lt hμq hq0 hε hx
    rw [(hasDerivAt_acpConvexityK hx0 hU3x.ne').deriv,
      five_sq_deriv3_sub_three_deriv4_mul_deriv2_eq μ ε q hx0,
      show 4 * ε * q * (1 - q) * x ^ (q - 3) = 4 * q * (ε * (1 - q)) * x ^ (q - 3) by ring]
    have h1 : 0 < 4 * q * (ε * (1 - q)) * x ^ (q - 3) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hq0) (eps_mul_one_sub_pos hμq hε))
        (Real.rpow_pos_of_pos hx0 _)
    exact div_pos (mul_pos (mul_pos hC_pos hU2x)
      (mul_pos h1 (add_pos (by linarith) (mul_pos (by linarith) hU2x)))) (sq_pos_of_pos hU3x)
  have hKc := acpConvexityK_planarCriticalPoint hμq hq0 hε
  have hHc := acpConvexityH_planarCriticalPoint hμne hqne hε
  have hH_cont : ContinuousOn (acpConvexityH μ ε q) (Ioi x₀) := fun x hx ↦
    (hasDerivAt_acpConvexityH hq0 (hx₀_pos.trans hx)
      (planarPotentialUDeriv2_pos_of_inflection_lt hμq hq0 hε hx).ne'
      (planarPotentialUDeriv3_pos hμq hq0 hε (hx₀_pos.trans hx)).ne').continuousAt
      |>.continuousWithinAt
  have hF_gt : ∀ x, x₀ < x → x ≠ c → 0 < acpConvexityF μ ε q x := by
    intro x hx hxc
    have hU2x := planarPotentialUDeriv2_pos_of_inflection_lt hμq hq0 hε hx
    have hHx : acpConvexityH μ ε q x < 0 := by
      rcases lt_or_gt_of_ne hxc with hlt | hgt
      · have hmono : StrictMonoOn (acpConvexityH μ ε q) (Ioc x₀ c) :=
          strictMonoOn_of_deriv_pos (convex_Ioc x₀ c) (hH_cont.mono Ioc_subset_Ioi_self)
            fun y hy ↦ by
              rw [interior_Ioc] at hy; have hy0 := hx₀_pos.trans hy.1
              have hU2y := planarPotentialUDeriv2_pos_of_inflection_lt hμq hq0 hε hy.1
              have hU3y := planarPotentialUDeriv3_pos hμq hq0 hε hy0
              have hU1y := planarPotentialUDeriv1_neg_of_lt_planarCriticalPoint hμq hε hy0 hy.2
              have hKy : acpConvexityK μ ε q y < 0 := hKc ▸ hK_mono hy.1 hx₀_lt hy.2
              rw [(hasDerivAt_acpConvexityH hq0 hy0 hU2y.ne' hU3y.ne').deriv]
              exact div_pos (mul_pos (mul_pos (neg_pos.mpr hKy)
                (by nlinarith [sq_pos_of_pos (neg_pos.mpr hU1y)])) hU3y) (sq_pos_of_pos hU2y)
        rw [← hHc]; exact hmono ⟨hx, hlt.le⟩ ⟨hx₀_lt, le_rfl⟩ hlt
      · have hanti : StrictAntiOn (acpConvexityH μ ε q) (Ici c) :=
          strictAntiOn_of_deriv_neg (convex_Ici c) (hH_cont.mono fun _ hy ↦ hx₀_lt.trans_le hy)
            fun y hy ↦ by
              rw [interior_Ici] at hy
              have hy_gt := hx₀_lt.trans hy; have hy0 := hx₀_pos.trans hy_gt
              have hU2y := planarPotentialUDeriv2_pos_of_inflection_lt hμq hq0 hε hy_gt
              have hU3y := planarPotentialUDeriv3_pos hμq hq0 hε hy0
              have hU1y := planarPotentialUDeriv1_pos_of_planarCriticalPoint_lt hμq hε hy
              have hKy : 0 < acpConvexityK μ ε q y := hKc ▸ hK_mono hx₀_lt hy_gt hy
              rw [(hasDerivAt_acpConvexityH hq0 hy0 hU2y.ne' hU3y.ne').deriv]
              exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
                (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hKy) (sq_pos_of_pos hU1y)) hU3y)
                (sq_pos_of_pos hU2y)
        rw [← hHc]; exact hanti le_rfl hgt.le hgt
    rw [acpConvexityH_apply] at hHx
    linarith [((div_neg_iff.mp hHx).resolve_left fun h ↦ by linarith).1]
  have hFx₀_nn : 0 ≤ acpConvexityF μ ε q x₀ :=
    ge_of_tendsto ((hasDerivAt_acpConvexityF hq0 hx₀_pos).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi x₀))) (by
        filter_upwards [Ioo_mem_nhdsGT hx₀_lt] with x hx; exact (hF_gt x hx.1 hx.2.ne).le)
  rcases lt_trichotomy u x₀ with hlt | rfl | hgt
  · have hanti : StrictAntiOn (acpConvexityF μ ε q) (Ioc 0 x₀) :=
      strictAntiOn_of_deriv_neg (convex_Ioc 0 x₀)
        (fun x hx ↦ (hasDerivAt_acpConvexityF hq0 hx.1).continuousAt.continuousWithinAt)
        fun x hx ↦ by
          rw [interior_Ioc] at hx; rw [(hasDerivAt_acpConvexityF hq0 hx.1).deriv]
          have h1 : 0 ≤ planarPotentialUDeriv3 ε q c / planarPotentialUDeriv2 μ ε q c ^ 2 *
              planarPotentialUDeriv1 μ ε q x ^ 2 := by
            have := planarPotentialUDeriv3_pos hμq hq0 hε hc_pos; positivity
          nlinarith [mul_pos (positiveEnergyOffset_pos_of_ne_critical hμq hq0 hε hx.1
            (hx.2.trans hx₀_lt).ne) (planarPotentialUDeriv3_pos hμq hq0 hε hx.1),
            mul_nonpos_of_nonneg_of_nonpos h1
              (planarPotentialUDeriv2_neg_of_lt_inflection hμq hq0 hε hx.1 hx.2).le]
    exact hFx₀_nn.trans_lt (hanti ⟨hu0, hlt.le⟩ ⟨hx₀_pos, le_rfl⟩ hlt)
  · have hFx₀_d : deriv (acpConvexityF μ ε q) x₀ < 0 := by
      rw [(hasDerivAt_acpConvexityF hq0 hx₀_pos).deriv,
        planarPotentialUDeriv2_planarInflectionPoint hμne hq0 hqne hε, mul_zero, add_zero]
      nlinarith [mul_pos (positiveEnergyOffset_pos_of_ne_critical hμq hq0 hε hx₀_pos hx₀_lt.ne)
        (planarPotentialUDeriv3_pos hμq hq0 hε hx₀_pos)]
    refine lt_of_le_of_ne hFx₀_nn fun heq ↦ ?_
    have hslope := (hasDerivAt_iff_tendsto_slope.mp
      (hasDerivAt_acpConvexityF (μ := μ) (ε := ε) hq0 hx₀_pos)).mono_left
      (nhdsWithin_mono x₀ (s := Ioi x₀) fun _ (hx : x₀ < _) ↦ hx.ne')
    rw [← (hasDerivAt_acpConvexityF (μ := μ) (ε := ε) hq0 hx₀_pos).deriv] at hslope
    have hnn : 0 ≤ deriv (acpConvexityF μ ε q) x₀ := ge_of_tendsto hslope (by
      filter_upwards [Ioo_mem_nhdsGT hx₀_lt] with x hx
      rw [slope_def_field, ← heq, sub_zero]
      exact div_nonneg (hF_gt x hx.1 hx.2.ne).le (sub_pos.mpr hx.1).le)
    linarith
  · exact hF_gt u hgt hne

theorem turningBranchSecondDeriv_gt_of_planarCriticalPoint_lt {μ ε q u : ℝ}
    (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q) (hε : ε * |μ| = μ)
    (hcu : planarCriticalPoint μ q < u) :
    -2 * planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
      (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2) <
      turningBranchSecondDeriv μ ε q u := by
  have hc : 0 < planarCriticalPoint μ q := planarCriticalPoint_pos (mu_ne_zero hμq)
  have hU1 := planarPotentialUDeriv1_pos_of_planarCriticalPoint_lt hμq hε hcu
  have hF := acpConvexityF_pos hμq hq0 hε (hc.trans hcu) hcu.ne'
  linarith [turningBranchSecondDeriv_add_const_eq (μ := μ) (ε := ε) (q := q) hU1.ne',
    div_pos (mul_pos two_pos hF) (pow_pos hU1 3),
    show -2 * planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
      (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2) =
      -(2 * planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
        (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2)) by ring]

theorem turningBranchSecondDeriv_lt_of_lt_planarCriticalPoint {μ ε q u : ℝ}
    (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q) (hε : ε * |μ| = μ) (hu0 : 0 < u)
    (huc : u < planarCriticalPoint μ q) :
    turningBranchSecondDeriv μ ε q u <
      -2 * planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
        (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2) := by
  have hU1 := planarPotentialUDeriv1_neg_of_lt_planarCriticalPoint hμq hε hu0 huc
  have hF := acpConvexityF_pos hμq hq0 hε hu0 huc.ne
  have hpow : planarPotentialUDeriv1 μ ε q u ^ 3 < 0 := by
    linarith [pow_pos (neg_pos.mpr hU1) 3,
      show (-planarPotentialUDeriv1 μ ε q u) ^ 3 = -(planarPotentialUDeriv1 μ ε q u ^ 3) by ring]
  linarith [turningBranchSecondDeriv_add_const_eq (μ := μ) (ε := ε) (q := q) hU1.ne,
    div_neg_of_pos_of_neg (mul_pos two_pos hF) hpow,
    show -2 * planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
      (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2) =
      -(2 * planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
        (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2)) by ring]

/-- **Exact ACP / Bidaut-Véron–Bouhar second-derivative separation inequality** (with exact
factor `3` in the denominator): `y''(s) < -2 U'''(c) / (3 U''(c)^2) < z''(s)` on `(0, γ)`. -/
theorem acp_secondDeriv_ineq {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q) :
    deriv (deriv (lowerTurningBranch μ ε q)) s <
        -2 * planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
          (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2) ∧
      -2 * planarPotentialUDeriv3 ε q (planarCriticalPoint μ q) /
        (3 * planarPotentialUDeriv2 μ ε q (planarCriticalPoint μ q) ^ 2) <
        deriv (deriv (upperTurningBranch μ ε q)) s := by
  have hy := lowerTurningBranch_spec hμq hq0 hε hs0 hsγ
  have hz := upperTurningBranch_spec hμq hq0 hε hs0 hsγ
  rw [(hasDerivAt_deriv_lowerTurningBranch hμq hq0 hε hs0 hsγ).deriv,
    (hasDerivAt_deriv_upperTurningBranch hμq hq0 hε hs0 hsγ).deriv]
  exact ⟨turningBranchSecondDeriv_lt_of_lt_planarCriticalPoint hμq hq0 hε hy.1.1 hy.1.2,
    turningBranchSecondDeriv_gt_of_planarCriticalPoint_lt hμq hq0 hε hz.1.1⟩

/-- Strict positivity `z''(s) - y''(s) > 0` for all `s ∈ (0, γ)`. -/
theorem turningBranchSecondDeriv_sub_pos {μ ε q s : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) (hs0 : 0 < s) (hsγ : s < planarThresholdGamma μ ε q) :
    0 < deriv (deriv (upperTurningBranch μ ε q)) s -
      deriv (deriv (lowerTurningBranch μ ε q)) s := by
  have ⟨h1, h2⟩ := acp_secondDeriv_ineq hμq hq0 hε hs0 hsγ; linarith

/-- Strict monotonicity of `s ↦ z'(s) - y'(s)` on `(0, γ)`. -/
theorem strictMonoOn_turningBranchDerivDiff {μ ε q : ℝ} (hμq : 0 < μ * (1 - q)) (hq0 : 0 < q)
    (hε : ε * |μ| = μ) :
    StrictMonoOn (fun s ↦ deriv (upperTurningBranch μ ε q) s - deriv (lowerTurningBranch μ ε q) s)
      (Ioo 0 (planarThresholdGamma μ ε q)) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ hs ↦ ((hasDerivAt_deriv_upperTurningBranch hμq hq0 hε hs.1 hs.2).fun_sub
      (hasDerivAt_deriv_lowerTurningBranch hμq hq0 hε hs.1 hs.2)).continuousAt.continuousWithinAt)
    fun _ hs ↦ by
      rw [interior_Ioo] at hs
      rw [((hasDerivAt_deriv_upperTurningBranch hμq hq0 hε hs.1 hs.2).fun_sub
        (hasDerivAt_deriv_lowerTurningBranch hμq hq0 hε hs.1 hs.2)).deriv]
      have h1 := (hasDerivAt_deriv_upperTurningBranch hμq hq0 hε hs.1 hs.2).deriv
      have h2 := (hasDerivAt_deriv_lowerTurningBranch hμq hq0 hε hs.1 hs.2).deriv
      linarith [turningBranchSecondDeriv_sub_pos hμq hq0 hε hs.1 hs.2]

/-- Non-vacuity and non-tautology witnesses for `ODE.IsTurningBranchPair` in BOTH positive-orbit
regimes (`μ = 3, ε = 1, q = 1/2` and `μ = -1, ε = -1, q = 3`). -/
theorem exists_isTurningBranchPair_witnesses :
    (∃ s ∈ Ioo 0 (planarThresholdGamma 3 1 (1 / 2)),
      IsTurningBranchPair 3 1 (1 / 2) s
        (lowerTurningBranch 3 1 (1 / 2) s) (upperTurningBranch 3 1 (1 / 2) s)) ∧
    (∃ s ∈ Ioo 0 (planarThresholdGamma (-1) (-1) 3),
      IsTurningBranchPair (-1) (-1) 3 s
        (lowerTurningBranch (-1) (-1) 3 s) (upperTurningBranch (-1) (-1) 3 s)) ∧
    ¬ IsTurningBranchPair 1 1 (1 / 2) (1 / 2) 0 0 := by
  refine ⟨?_, ?_, fun h ↦ lt_irrefl 0 h.1⟩
  · have hγ : 0 < planarThresholdGamma 3 1 (1 / 2) :=
      planarThresholdGamma_pos_of_well (by norm_num) (by norm_num) (by norm_num)
    have hs : planarThresholdGamma 3 1 (1 / 2) / 2 ∈ Ioo 0 (planarThresholdGamma 3 1 (1 / 2)) :=
      ⟨by linarith, by linarith⟩
    exact ⟨_, hs, isTurningBranchPair_lowerTurningBranch_upperTurningBranch
      (by norm_num) (by norm_num) (by norm_num) hs.1 hs.2⟩
  · have hγ : 0 < planarThresholdGamma (-1) (-1) 3 :=
      planarThresholdGamma_pos_of_well (by norm_num) (by norm_num) (by norm_num)
    have hs : planarThresholdGamma (-1) (-1) 3 / 2 ∈ Ioo 0 (planarThresholdGamma (-1) (-1) 3) :=
      ⟨by linarith, by linarith⟩
    exact ⟨_, hs, isTurningBranchPair_lowerTurningBranch_upperTurningBranch
      (by norm_num) (by norm_num) (by norm_num) hs.1 hs.2⟩

end ODE

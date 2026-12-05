/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.SemigroupCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Two-Scale Volume Regularity, Symmetric Heat Kernels, Sub-Gaussian Bounds, and Weak Bakry–Émery

Foundational metric-measure-space predicates and two-scale profile calculus (in Lean with standard
axioms) for two-scale volume regularity $\mathrm{VR}(\alpha_1, \alpha_2)$, symmetric conservative
heat kernels $(T_t, p_t)$, two-scale sub-Gaussian heat kernel estimates
$\mathrm{HKE}(\alpha_1, \alpha_2, \beta_1, \beta_2)$, and the weak Bakry–Émery caloric Hölder
condition $\mathrm{wBE}(\kappa_1, \kappa_2)$:

* `ProbabilityTheory.twoScaleProfile`: the two-scale growth profile
  $\sigma_{\alpha,\beta}(r) = r^\alpha \mathbf{1}_{(0,1]}(r) + r^\beta \mathbf{1}_{(1,\infty)}(r)$
  (guarded $0$ for $r \le 0$), with monotonicity, scaling/multiplication bounds, power and
  inversion laws, ratio comparisons, and finite-sum equivalence.
* `ProbabilityTheory.HasTwoScaleVolumeRegularity`: two-scale Ahlfors volume regularity
  $c \sigma_{\alpha_1, \alpha_2}(r) \le \mu(B(x, r)) \le C \sigma_{\alpha_1, \alpha_2}(r)$ on a
  metric measure space, automatically yielding local finiteness, full support, and volume doubling.
* `ProbabilityTheory.heatKernelOp` and `ProbabilityTheory.IsSymmetricHeatKernel`: pointwise Markov
  integral operator $P_t f(x) = \int_X p_t(x, y) f(y)\,d\mu(y)$ and compatibility of a
  measurable, symmetric, nonnegative, conservative Chapman–Kolmogorov transition density $p_t$ with
  a strongly continuous symmetric contraction semigroup $T$ on $L^2(X, \mu)$.
* `ProbabilityTheory.HasTwoScaleSubGaussianHKE`: two-sided two-scale sub-Gaussian upper and lower
  bounds for $p_t(x, y)$ with $0 < \alpha_i$, $2 \le \beta_i \le 1 + \alpha_i$, and equivalence to
  the piecewise off-diagonal exponential form ($t < d(x, y)$ vs. $d(x, y) \le t$).
* `ProbabilityTheory.SatisfiesWeakBE`: weak Bakry–Émery caloric Hölder estimate
  $\mathrm{wBE}(\kappa_1, \kappa_2)$ on bounded measurable functions and its $L^\infty$
  (`eLpNorm f ∞ μ`) equivalence.

## Main declarations

* `ProbabilityTheory.twoScaleProfile`, `ProbabilityTheory.monotone_twoScaleProfile`,
  `ProbabilityTheory.strictMonoOn_twoScaleProfile`, `ProbabilityTheory.continuous_twoScaleProfile`
* `ProbabilityTheory.HasTwoScaleVolumeRegularity`,
  `ProbabilityTheory.HasTwoScaleVolumeRegularity.measure_ball_two_mul_le`
* `ProbabilityTheory.heatKernelOp`, `ProbabilityTheory.IsSymmetricHeatKernel`,
  `ProbabilityTheory.IsSymmetricHeatKernel.heatKernelOp_add_time`
* `ProbabilityTheory.HasTwoScaleSubGaussianHKE`,
  `ProbabilityTheory.hasTwoScaleSubGaussianHKE_iff_piecewise`
* `ProbabilityTheory.SatisfiesWeakBE`,
  `ProbabilityTheory.SatisfiesWeakBE.satisfiesWeakBE_iff_eLpNorm`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Two-Scale Profile Function `twoScaleProfile` -/

section TwoScaleProfile

/-- Two-scale profile $\sigma_{\alpha, \beta}(r) = r^\alpha \mathbf{1}_{(0, 1]}(r) +
r^\beta \mathbf{1}_{(1, \infty)}(r)$, guarded $0$ for $r \le 0$. When $\alpha > 0$, it agrees
with $r^\alpha$ on $[0, 1]$. -/
noncomputable def twoScaleProfile (α β r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else if r ≤ 1 then r ^ α else r ^ β

/-- Definitional unfolding of `ProbabilityTheory.twoScaleProfile`. -/
lemma twoScaleProfile_def (α β r : ℝ) :
    twoScaleProfile α β r = if r ≤ 0 then 0 else if r ≤ 1 then r ^ α else r ^ β := rfl

/-- Evaluation formula for `ProbabilityTheory.twoScaleProfile`. -/
lemma twoScaleProfile_apply (α β r : ℝ) :
    twoScaleProfile α β r = if r ≤ 0 then 0 else if r ≤ 1 then r ^ α else r ^ β := rfl

/-- For $r \le 0$, `twoScaleProfile` vanishes. -/
@[simp, grind =]
lemma twoScaleProfile_of_nonpos (α β : ℝ) {r : ℝ} (hr : r ≤ 0) :
    twoScaleProfile α β r = 0 := by
  simp [twoScaleProfile_def, hr]

/-- At $r = 0$, `twoScaleProfile` vanishes. -/
lemma twoScaleProfile_zero (α β : ℝ) : twoScaleProfile α β 0 = 0 :=
  twoScaleProfile_of_nonpos α β le_rfl

/-- For $r \in (0, 1]$, `twoScaleProfile α β r = r ^ α`. -/
@[simp, grind =]
lemma twoScaleProfile_of_mem_Ioc (α β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    twoScaleProfile α β r = r ^ α := by
  simp [twoScaleProfile_def, not_le.mpr hr.1, hr.2]

/-- For $0 < r \le 1$, `twoScaleProfile α β r = r ^ α`. -/
lemma twoScaleProfile_of_pos_le_one (α β : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    twoScaleProfile α β r = r ^ α :=
  twoScaleProfile_of_mem_Ioc α β ⟨hr0, hr1⟩

/-- For $\alpha \neq 0$ and $0 \le r \le 1$, `twoScaleProfile α β r = r ^ α`. -/
lemma twoScaleProfile_of_nonneg_le_one {α : ℝ} (hα : α ≠ 0) (β : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    twoScaleProfile α β r = r ^ α := by
  rcases hr0.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow hα]
  · exact twoScaleProfile_of_mem_Ioc α β ⟨hpos, hr1⟩

/-- For $1 < r$, `twoScaleProfile α β r = r ^ β`. -/
@[simp, grind =]
lemma twoScaleProfile_of_one_lt (α β : ℝ) {r : ℝ} (hr : 1 < r) :
    twoScaleProfile α β r = r ^ β := by
  simp [twoScaleProfile_def, not_le.mpr (zero_lt_one.trans hr), not_le.mpr hr]

/-- At $r = 1$, `twoScaleProfile α β 1 = 1` for all exponents $\alpha, \beta \in \mathbb{R}$. -/
lemma twoScaleProfile_one (α β : ℝ) : twoScaleProfile α β 1 = 1 := by
  rw [twoScaleProfile_of_mem_Ioc α β ⟨zero_lt_one, le_rfl⟩, Real.one_rpow]

/-- Strict positivity of `twoScaleProfile α β r` for $r > 0$. -/
lemma twoScaleProfile_pos (α β : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < twoScaleProfile α β r := by
  by_cases hr1 : r ≤ 1
  · rw [twoScaleProfile_of_mem_Ioc α β ⟨hr, hr1⟩]
    exact Real.rpow_pos_of_pos hr α
  · rw [twoScaleProfile_of_one_lt α β (not_le.mp hr1)]
    exact Real.rpow_pos_of_pos hr β

/-- Nonnegativity of `twoScaleProfile α β r` for every $r \in \mathbb{R}$. -/
lemma twoScaleProfile_nonneg (α β r : ℝ) : 0 ≤ twoScaleProfile α β r := by
  by_cases hr : r ≤ 0
  · simp [hr]
  · exact (twoScaleProfile_pos α β (not_le.mp hr)).le

/-- When both exponents coincide and $r > 0$, `twoScaleProfile α α r = r ^ α`. -/
lemma twoScaleProfile_self_of_pos (α : ℝ) {r : ℝ} (hr : 0 < r) :
    twoScaleProfile α α r = r ^ α := by
  by_cases hr1 : r ≤ 1
  · exact twoScaleProfile_of_mem_Ioc α α ⟨hr, hr1⟩
  · exact twoScaleProfile_of_one_lt α α (not_le.mp hr1)

/-- When both exponents coincide ($\alpha \neq 0$) and $r \ge 0$,
`twoScaleProfile α α r = r ^ α`. -/
@[simp, grind =]
lemma twoScaleProfile_self {α : ℝ} (hα : α ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    twoScaleProfile α α r = r ^ α := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow hα]
  · exact twoScaleProfile_self_of_pos α hpos

/-- Monotonicity of `twoScaleProfile α β` on $\mathbb{R}$ whenever $\alpha, \beta \ge 0$. -/
theorem monotone_twoScaleProfile {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    Monotone (twoScaleProfile α β) := by
  intro r₁ r₂ hr
  by_cases hr₁ : r₁ ≤ 0
  · rw [twoScaleProfile_of_nonpos α β hr₁]
    exact twoScaleProfile_nonneg α β r₂
  · push Not at hr₁
    have hr₂ : 0 < r₂ := hr₁.trans_le hr
    by_cases hr₁1 : r₁ ≤ 1
    · rw [twoScaleProfile_of_mem_Ioc α β ⟨hr₁, hr₁1⟩]
      by_cases hr₂1 : r₂ ≤ 1
      · rw [twoScaleProfile_of_mem_Ioc α β ⟨hr₂, hr₂1⟩]
        exact Real.rpow_le_rpow hr₁.le hr hα
      · push Not at hr₂1
        rw [twoScaleProfile_of_one_lt α β hr₂1]
        exact (Real.rpow_le_one hr₁.le hr₁1 hα).trans (Real.one_le_rpow hr₂1.le hβ)
    · push Not at hr₁1
      rw [twoScaleProfile_of_one_lt α β hr₁1, twoScaleProfile_of_one_lt α β (hr₁1.trans_le hr)]
      exact Real.rpow_le_rpow hr₁.le hr hβ

/-- Strict monotonicity of `twoScaleProfile α β` on $[0, \infty)$ when $\alpha, \beta > 0$. -/
theorem strictMonoOn_twoScaleProfile {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (twoScaleProfile α β) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ _ hlt
  have h1 : r₁ ∈ Set.Ici (0 : ℝ) := hr₁
  rcases h1.eq_or_lt with rfl | hr₁_pos
  · rw [twoScaleProfile_zero]
    exact twoScaleProfile_pos α β hlt
  · have hr₂_pos : 0 < r₂ := hr₁_pos.trans hlt
    by_cases hr₁1 : r₁ ≤ 1
    · rw [twoScaleProfile_of_mem_Ioc α β ⟨hr₁_pos, hr₁1⟩]
      by_cases hr₂1 : r₂ ≤ 1
      · rw [twoScaleProfile_of_mem_Ioc α β ⟨hr₂_pos, hr₂1⟩]
        exact Real.rpow_lt_rpow hr₁_pos.le hlt hα
      · push Not at hr₂1
        rw [twoScaleProfile_of_one_lt α β hr₂1]
        exact (Real.rpow_le_one hr₁_pos.le hr₁1 hα.le).trans_lt (Real.one_lt_rpow hr₂1 hβ)
    · push Not at hr₁1
      rw [twoScaleProfile_of_one_lt α β hr₁1, twoScaleProfile_of_one_lt α β (hr₁1.trans hlt)]
      exact Real.rpow_lt_rpow hr₁_pos.le hlt hβ

private lemma rpow_mul_rpow_sub_between {r s α β : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hs1 : s ≤ 1) (hrs : 1 < r * s) :
    min (r ^ α) (r ^ β) ≤ r ^ β * s ^ (β - α) ∧
      r ^ β * s ^ (β - α) ≤ max (r ^ α) (r ^ β) := by
  have hs_inv : r⁻¹ < s := by
    rw [inv_lt_iff_one_lt_mul₀ hr, mul_comm]
    exact hrs
  have hr1 : 1 < r := by
    by_contra hle
    push Not at hle
    have hmul : r * s ≤ 1 := (mul_le_mul_of_nonneg_right hle hs.le).trans (by simpa using hs1)
    linarith
  rcases le_total α β with hαβ | hβα
  · have h1 : s ^ (β - α) ≤ 1 := Real.rpow_le_one hs.le hs1 (sub_nonneg.mpr hαβ)
    have h2 : r ^ (α - β) ≤ s ^ (β - α) := by
      rw [show α - β = -(β - α) by ring, Real.rpow_neg hr.le, ← Real.inv_rpow hr.le]
      exact Real.rpow_le_rpow (inv_pos.mpr hr).le hs_inv.le (sub_nonneg.mpr hαβ)
    have h_lo : r ^ α ≤ r ^ β * s ^ (β - α) := by
      calc r ^ α = r ^ β * r ^ (α - β) := by
            rw [← Real.rpow_add hr, show β + (α - β) = α by ring]
        _ ≤ r ^ β * s ^ (β - α) := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hr.le _)
    have h_hi : r ^ β * s ^ (β - α) ≤ r ^ β :=
      mul_le_of_le_one_right (Real.rpow_nonneg hr.le _) h1
    have hrαβ : r ^ α ≤ r ^ β := Real.rpow_le_rpow_of_exponent_le hr1.le hαβ
    rw [min_eq_left hrαβ, max_eq_right hrαβ]
    exact ⟨h_lo, h_hi⟩
  · have h1 : 1 ≤ s ^ (β - α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs1
      (sub_nonpos.mpr hβα)
    have h2 : s ^ (β - α) ≤ r ^ (α - β) := by
      rw [show α - β = -(β - α) by ring, Real.rpow_neg hr.le, ← Real.inv_rpow hr.le]
      exact Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hr) hs_inv.le (sub_nonpos.mpr hβα)
    have h_lo : r ^ β ≤ r ^ β * s ^ (β - α) :=
      le_mul_of_one_le_right (Real.rpow_nonneg hr.le _) h1
    have h_hi : r ^ β * s ^ (β - α) ≤ r ^ α := by
      calc r ^ β * s ^ (β - α) ≤ r ^ β * r ^ (α - β) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hr.le _)
        _ = r ^ α := by rw [← Real.rpow_add hr, show β + (α - β) = α by ring]
    have hrβα : r ^ β ≤ r ^ α := Real.rpow_le_rpow_of_exponent_le hr1.le hβα
    rw [min_eq_right hrβα, max_eq_left hrβα]
    exact ⟨h_lo, h_hi⟩

private lemma rpow_mul_rpow_sub_between_ge {r s α β : ℝ} (hr : 0 < r) (hs1 : 1 < s)
    (hrs : r * s ≤ 1) :
    min (r ^ α) (r ^ β) ≤ r ^ α * s ^ (α - β) ∧
      r ^ α * s ^ (α - β) ≤ max (r ^ α) (r ^ β) := by
  have hs : 0 < s := zero_lt_one.trans hs1
  have hr_le_inv : r ≤ s⁻¹ := by
    rw [← one_div, le_div_iff₀ hs]
    exact hrs
  have hr1 : r < 1 := by
    by_contra hge
    push Not at hge
    have hmul : 1 < r * s := one_lt_mul_of_le_of_lt hge hs1
    linarith
  rcases le_total α β with hαβ | hβα
  · have h1 : s ^ (α - β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs1.le (sub_nonpos.mpr hαβ)
    have h2 : r ^ (β - α) ≤ s ^ (α - β) := by
      rw [show α - β = -(β - α) by ring, Real.rpow_neg hs.le, ← Real.inv_rpow hs.le]
      exact Real.rpow_le_rpow hr.le hr_le_inv (sub_nonneg.mpr hαβ)
    have h_lo : r ^ β ≤ r ^ α * s ^ (α - β) := by
      calc r ^ β = r ^ α * r ^ (β - α) := by
            rw [← Real.rpow_add hr, show α + (β - α) = β by ring]
        _ ≤ r ^ α * s ^ (α - β) := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hr.le _)
    have h_hi : r ^ α * s ^ (α - β) ≤ r ^ α :=
      mul_le_of_le_one_right (Real.rpow_nonneg hr.le _) h1
    have hrβα : r ^ β ≤ r ^ α := Real.rpow_le_rpow_of_exponent_ge hr hr1.le hαβ
    rw [min_eq_right hrβα, max_eq_left hrβα]
    exact ⟨h_lo, h_hi⟩
  · have h1 : 1 ≤ s ^ (α - β) := Real.one_le_rpow hs1.le (sub_nonneg.mpr hβα)
    have h2 : s ^ (α - β) ≤ r ^ (β - α) := by
      rw [show α - β = -(β - α) by ring, Real.rpow_neg hs.le, ← Real.inv_rpow hs.le]
      exact Real.rpow_le_rpow_of_nonpos hr hr_le_inv (sub_nonpos.mpr hβα)
    have h_lo : r ^ α ≤ r ^ α * s ^ (α - β) :=
      le_mul_of_one_le_right (Real.rpow_nonneg hr.le _) h1
    have h_hi : r ^ α * s ^ (α - β) ≤ r ^ β := by
      calc r ^ α * s ^ (α - β) ≤ r ^ α * r ^ (β - α) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hr.le _)
        _ = r ^ β := by rw [← Real.rpow_add hr, show α + (β - α) = β by ring]
    have hrαβ : r ^ α ≤ r ^ β := Real.rpow_le_rpow_of_exponent_ge hr hr1.le hβα
    rw [min_eq_left hrαβ, max_eq_right hrαβ]
    exact ⟨h_lo, h_hi⟩

/-- Sharp two-sided scaling comparison for `twoScaleProfile α β (r * s)`:
$\min(r^\alpha, r^\beta) \sigma_{\alpha,\beta}(s) \le \sigma_{\alpha,\beta}(r s) \le
\max(r^\alpha, r^\beta) \sigma_{\alpha,\beta}(s)$ for all $r > 0$, $s \ge 0$, and
$\alpha, \beta \in \mathbb{R}$. -/
theorem twoScaleProfile_mul_bounds (α β : ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    min (r ^ α) (r ^ β) * twoScaleProfile α β s ≤ twoScaleProfile α β (r * s) ∧
      twoScaleProfile α β (r * s) ≤ max (r ^ α) (r ^ β) * twoScaleProfile α β s := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp
  · have hrs : 0 < r * s := mul_pos hr hs_pos
    by_cases hs1 : s ≤ 1
    · rw [twoScaleProfile_of_mem_Ioc α β ⟨hs_pos, hs1⟩]
      by_cases hrs1 : r * s ≤ 1
      · rw [twoScaleProfile_of_mem_Ioc α β ⟨hrs, hrs1⟩, Real.mul_rpow hr.le hs_pos.le]
        exact ⟨mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hs_pos.le _),
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs_pos.le _)⟩
      · push Not at hrs1
        rw [twoScaleProfile_of_one_lt α β hrs1, Real.mul_rpow hr.le hs_pos.le]
        have heq : r ^ β * s ^ β = (r ^ β * s ^ (β - α)) * s ^ α := by
          rw [mul_assoc, ← Real.rpow_add hs_pos, sub_add_cancel]
        rw [heq]
        obtain ⟨hlo, hhi⟩ := rpow_mul_rpow_sub_between hr hs_pos hs1 hrs1
        exact ⟨mul_le_mul_of_nonneg_right hlo (Real.rpow_nonneg hs_pos.le _),
          mul_le_mul_of_nonneg_right hhi (Real.rpow_nonneg hs_pos.le _)⟩
    · push Not at hs1
      rw [twoScaleProfile_of_one_lt α β hs1]
      by_cases hrs1 : r * s ≤ 1
      · rw [twoScaleProfile_of_mem_Ioc α β ⟨hrs, hrs1⟩, Real.mul_rpow hr.le hs_pos.le]
        have heq : r ^ α * s ^ α = (r ^ α * s ^ (α - β)) * s ^ β := by
          rw [mul_assoc, ← Real.rpow_add hs_pos, sub_add_cancel]
        rw [heq]
        obtain ⟨hlo, hhi⟩ := rpow_mul_rpow_sub_between_ge hr hs1 hrs1
        exact ⟨mul_le_mul_of_nonneg_right hlo (Real.rpow_nonneg hs_pos.le _),
          mul_le_mul_of_nonneg_right hhi (Real.rpow_nonneg hs_pos.le _)⟩
      · push Not at hrs1
        rw [twoScaleProfile_of_one_lt α β hrs1, Real.mul_rpow hr.le hs_pos.le]
        exact ⟨mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hs_pos.le _),
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs_pos.le _)⟩

/-- Upper scaling bound `twoScaleProfile α β (r * s) ≤ max (r ^ α) (r ^ β) * twoScaleProfile α β s`
for $r > 0$ and $s \ge 0$. -/
theorem twoScaleProfile_mul_le (α β : ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    twoScaleProfile α β (r * s) ≤ max (r ^ α) (r ^ β) * twoScaleProfile α β s :=
  (twoScaleProfile_mul_bounds α β hr hs).2

/-- Lower scaling bound `min (r ^ α) (r ^ β) * twoScaleProfile α β s ≤ twoScaleProfile α β (r * s)`
for $r > 0$ and $s \ge 0$. -/
theorem le_twoScaleProfile_mul (α β : ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    min (r ^ α) (r ^ β) * twoScaleProfile α β s ≤ twoScaleProfile α β (r * s) :=
  (twoScaleProfile_mul_bounds α β hr hs).1

/-- Exact multiplicativity of `twoScaleProfile` when both arguments lie in $[0, 1]$ and
$\alpha \neq 0$. -/
theorem twoScaleProfile_mul_of_le_one {α : ℝ} (hα : α ≠ 0) (β : ℝ) {r s : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    twoScaleProfile α β (r * s) = twoScaleProfile α β r * twoScaleProfile α β s := by
  have hrs1 : r * s ≤ 1 := (mul_le_mul_of_nonneg_right hr1 hs0).trans (by simpa using hs1)
  rw [twoScaleProfile_of_nonneg_le_one hα β (mul_nonneg hr0 hs0) hrs1,
    twoScaleProfile_of_nonneg_le_one hα β hr0 hr1,
    twoScaleProfile_of_nonneg_le_one hα β hs0 hs1,
    Real.mul_rpow hr0 hs0]

/-- Exact multiplicativity of `twoScaleProfile` when both arguments lie in $[1, \infty)$. -/
theorem twoScaleProfile_mul_of_one_le (α β : ℝ) {r s : ℝ} (hr1 : 1 ≤ r) (hs1 : 1 ≤ s) :
    twoScaleProfile α β (r * s) = twoScaleProfile α β r * twoScaleProfile α β s := by
  rcases hr1.eq_or_lt with rfl | hr_lt
  · simp
  rcases hs1.eq_or_lt with rfl | hs_lt
  · simp
  have hrs : 1 < r * s := by nlinarith
  rw [twoScaleProfile_of_one_lt α β hrs, twoScaleProfile_of_one_lt α β hr_lt,
    twoScaleProfile_of_one_lt α β hs_lt,
    Real.mul_rpow (zero_le_one.trans hr1) (zero_le_one.trans hs1)]

/-- Exact multiplicativity of `twoScaleProfile` when both exponents coincide ($\alpha \neq 0$). -/
theorem twoScaleProfile_mul {α : ℝ} (hα : α ≠ 0) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    twoScaleProfile α α (r * s) = twoScaleProfile α α r * twoScaleProfile α α s := by
  rw [twoScaleProfile_self hα (mul_nonneg hr hs), twoScaleProfile_self hα hr,
    twoScaleProfile_self hα hs, Real.mul_rpow hr hs]

/-- Power law `(twoScaleProfile α β r) ^ p = twoScaleProfile (p * α) (p * β) r` for $p > 0$
and $r \ge 0$. -/
theorem twoScaleProfile_rpow (α β : ℝ) {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) :
    twoScaleProfile α β r ^ p = twoScaleProfile (p * α) (p * β) r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Real.zero_rpow hp.ne']
  · by_cases hr1 : r ≤ 1
    · rw [twoScaleProfile_of_mem_Ioc α β ⟨hr_pos, hr1⟩,
        twoScaleProfile_of_mem_Ioc (p * α) (p * β) ⟨hr_pos, hr1⟩,
        ← Real.rpow_mul hr_pos.le, mul_comm α p]
    · push Not at hr1
      rw [twoScaleProfile_of_one_lt α β hr1, twoScaleProfile_of_one_lt (p * α) (p * β) hr1,
        ← Real.rpow_mul hr_pos.le, mul_comm β p]

/-- Argument power law `twoScaleProfile α β (r ^ p) = twoScaleProfile (p * α) (p * β) r` for
$p > 0$ and $r \ge 0$. -/
theorem twoScaleProfile_rpow_arg (α β : ℝ) {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) :
    twoScaleProfile α β (r ^ p) = twoScaleProfile (p * α) (p * β) r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Real.zero_rpow hp.ne']
  · have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr_pos p
    by_cases hr1 : r ≤ 1
    · have hrp1 : r ^ p ≤ 1 := Real.rpow_le_one hr_pos.le hr1 hp.le
      rw [twoScaleProfile_of_mem_Ioc α β ⟨hrp_pos, hrp1⟩,
        twoScaleProfile_of_mem_Ioc (p * α) (p * β) ⟨hr_pos, hr1⟩,
        ← Real.rpow_mul hr_pos.le]
    · push Not at hr1
      have hrp1 : 1 < r ^ p := Real.one_lt_rpow hr1 hp
      rw [twoScaleProfile_of_one_lt α β hrp1, twoScaleProfile_of_one_lt (p * α) (p * β) hr1,
        ← Real.rpow_mul hr_pos.le]

/-- General composition identity for `twoScaleProfile` when inner exponents $\gamma_1, \gamma_2 > 0$
and $t \ge 0$. -/
theorem twoScaleProfile_comp (α₁ α₂ : ℝ) {γ₁ γ₂ t : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (ht : 0 ≤ t) :
    twoScaleProfile α₁ α₂ (twoScaleProfile γ₁ γ₂ t) =
      twoScaleProfile (α₁ * γ₁) (α₂ * γ₂) t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · by_cases ht1 : t ≤ 1
    · have hgt : twoScaleProfile γ₁ γ₂ t = t ^ γ₁ := twoScaleProfile_of_mem_Ioc γ₁ γ₂ ⟨ht_pos, ht1⟩
      have h_pos : 0 < t ^ γ₁ := Real.rpow_pos_of_pos ht_pos γ₁
      have h_le : t ^ γ₁ ≤ 1 := Real.rpow_le_one ht_pos.le ht1 hγ₁.le
      rw [hgt, twoScaleProfile_of_mem_Ioc α₁ α₂ ⟨h_pos, h_le⟩,
        twoScaleProfile_of_mem_Ioc (α₁ * γ₁) (α₂ * γ₂) ⟨ht_pos, ht1⟩,
        ← Real.rpow_mul ht_pos.le, mul_comm γ₁ α₁]
    · push Not at ht1
      have hgt : twoScaleProfile γ₁ γ₂ t = t ^ γ₂ := twoScaleProfile_of_one_lt γ₁ γ₂ ht1
      have h_lt : 1 < t ^ γ₂ := Real.one_lt_rpow ht1 hγ₂
      rw [hgt, twoScaleProfile_of_one_lt α₁ α₂ h_lt,
        twoScaleProfile_of_one_lt (α₁ * γ₁) (α₂ * γ₂) ht1,
        ← Real.rpow_mul ht_pos.le, mul_comm γ₂ α₂]

/-- Left-inversion identity `twoScaleProfile α β (twoScaleProfile α⁻¹ β⁻¹ t) = t` for
$\alpha, \beta > 0$ and $t \ge 0$. -/
@[simp, grind =]
theorem twoScaleProfile_comp_inv {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 ≤ t) :
    twoScaleProfile α β (twoScaleProfile α⁻¹ β⁻¹ t) = t := by
  rw [twoScaleProfile_comp α β (inv_pos.mpr hα) (inv_pos.mpr hβ) ht,
    mul_inv_cancel₀ hα.ne', mul_inv_cancel₀ hβ.ne']
  exact (twoScaleProfile_self one_ne_zero ht).trans (Real.rpow_one t)

/-- Right-inversion identity `twoScaleProfile α⁻¹ β⁻¹ (twoScaleProfile α β t) = t` for
$\alpha, \beta > 0$ and $t \ge 0$. -/
@[simp, grind =]
theorem twoScaleProfile_comp_inv_symm {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 ≤ t) :
    twoScaleProfile α⁻¹ β⁻¹ (twoScaleProfile α β t) = t := by
  simpa only [inv_inv] using twoScaleProfile_comp_inv (inv_pos.mpr hα) (inv_pos.mpr hβ) ht

/-- Exact quotient identity `twoScaleProfile α₁ α₂ r / twoScaleProfile β₁ β₂ r =
twoScaleProfile (α₁ - β₁) (α₂ - β₂) r`. -/
theorem twoScaleProfile_div_eq (α₁ α₂ β₁ β₂ r : ℝ) :
    twoScaleProfile α₁ α₂ r / twoScaleProfile β₁ β₂ r =
      twoScaleProfile (α₁ - β₁) (α₂ - β₂) r := by
  by_cases hr0 : r ≤ 0
  · simp [hr0]
  · push Not at hr0
    by_cases hr1 : r ≤ 1
    · rw [twoScaleProfile_of_mem_Ioc α₁ α₂ ⟨hr0, hr1⟩,
        twoScaleProfile_of_mem_Ioc β₁ β₂ ⟨hr0, hr1⟩,
        twoScaleProfile_of_mem_Ioc (α₁ - β₁) (α₂ - β₂) ⟨hr0, hr1⟩,
        Real.rpow_sub hr0]
    · push Not at hr1
      rw [twoScaleProfile_of_one_lt α₁ α₂ hr1, twoScaleProfile_of_one_lt β₁ β₂ hr1,
        twoScaleProfile_of_one_lt (α₁ - β₁) (α₂ - β₂) hr1, Real.rpow_sub hr0]

/-- Sharp two-sided ratio bounds for `twoScaleProfile α β r / twoScaleProfile α β s` across all
$r, s > 0$. -/
theorem twoScaleProfile_ratio_bounds (α β : ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    min ((r / s) ^ α) ((r / s) ^ β) ≤ twoScaleProfile α β r / twoScaleProfile α β s ∧
      twoScaleProfile α β r / twoScaleProfile α β s ≤ max ((r / s) ^ α) ((r / s) ^ β) := by
  have hrs_pos : 0 < r / s := div_pos hr hs
  have hs_pos_val : 0 < twoScaleProfile α β s := twoScaleProfile_pos α β hs
  obtain ⟨hlo, hhi⟩ := twoScaleProfile_mul_bounds α β hrs_pos hs.le
  rw [div_mul_cancel₀ r hs.ne'] at hlo hhi
  exact ⟨(le_div_iff₀ hs_pos_val).mpr hlo, (div_le_iff₀ hs_pos_val).mpr hhi⟩

/-- Monotonicity-assisted two-sided ratio bounds when $0 < c_1 s \le r \le c_2 s$ and
$\alpha, \beta \ge 0$. -/
theorem twoScaleProfile_ratio_bounds_of_bounds {α β c₁ c₂ r s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hc₁ : 0 < c₁) (hs : 0 ≤ s) (hlo : c₁ * s ≤ r) (hhi : r ≤ c₂ * s) :
    min (c₁ ^ α) (c₁ ^ β) * twoScaleProfile α β s ≤ twoScaleProfile α β r ∧
      twoScaleProfile α β r ≤ max (c₂ ^ α) (c₂ ^ β) * twoScaleProfile α β s := by
  have hmono := monotone_twoScaleProfile hα hβ
  have h1 : min (c₁ ^ α) (c₁ ^ β) * twoScaleProfile α β s ≤ twoScaleProfile α β r :=
    (le_twoScaleProfile_mul α β hc₁ hs).trans (hmono hlo)
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp only [mul_zero, twoScaleProfile_zero] at h1 hhi ⊢
    exact ⟨h1, by rw [show r = 0 by linarith]; simp⟩
  · have hc₂ : 0 < c₂ := by
      by_contra hle
      push Not at hle
      have h0 : c₂ * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hs_pos.le
      linarith [mul_pos hc₁ hs_pos]
    have h2 : twoScaleProfile α β r ≤ max (c₂ ^ α) (c₂ ^ β) * twoScaleProfile α β s :=
      (hmono hhi).trans (twoScaleProfile_mul_le α β hc₂ hs_pos.le)
    exact ⟨h1, h2⟩

/-- Doubling bound `twoScaleProfile α β (2 * r) ≤ 2 ^ max α β * twoScaleProfile α β r` for all
$\alpha, \beta \in \mathbb{R}$ and $r \ge 0$. -/
theorem twoScaleProfile_double_le (α β : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    twoScaleProfile α β (2 * r) ≤ (2 : ℝ) ^ max α β * twoScaleProfile α β r := by
  have h := twoScaleProfile_mul_le α β two_pos hr
  have hmax : max ((2 : ℝ) ^ α) ((2 : ℝ) ^ β) = (2 : ℝ) ^ max α β := by
    rcases le_total α β with hle | hle
    · rw [max_eq_right hle, max_eq_right (Real.rpow_le_rpow_of_exponent_le one_le_two hle)]
    · rw [max_eq_left hle, max_eq_left (Real.rpow_le_rpow_of_exponent_le one_le_two hle)]
  rwa [hmax] at h

/-- Lower comparison on a binary sum:
$\sigma_{\alpha,\beta}(a) + \sigma_{\alpha,\beta}(b) \le 2\,\sigma_{\alpha,\beta}(a + b)$ for
$\alpha, \beta \ge 0$ and $a, b \ge 0$. -/
theorem add_twoScaleProfile_le {α β a b : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    twoScaleProfile α β a + twoScaleProfile α β b ≤ 2 * twoScaleProfile α β (a + b) := by
  have hm := monotone_twoScaleProfile hα hβ
  have h1 : twoScaleProfile α β a ≤ twoScaleProfile α β (a + b) := hm (le_add_of_nonneg_right hb)
  have h2 : twoScaleProfile α β b ≤ twoScaleProfile α β (a + b) := hm (le_add_of_nonneg_left ha)
  linarith

/-- Upper comparison on a binary sum:
$\sigma_{\alpha,\beta}(a + b) \le 2^{\max(\alpha, \beta)}(\sigma_{\alpha,\beta}(a) +
\sigma_{\alpha,\beta}(b))$ for $\alpha, \beta \ge 0$ and $a, b \ge 0$. -/
theorem twoScaleProfile_add_le {α β a b : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    twoScaleProfile α β (a + b) ≤
      (2 : ℝ) ^ max α β * (twoScaleProfile α β a + twoScaleProfile α β b) := by
  have hm := monotone_twoScaleProfile hα hβ
  have h2max : 0 ≤ (2 : ℝ) ^ max α β := Real.rpow_nonneg zero_le_two _
  rcases le_total a b with hab | hba
  · calc twoScaleProfile α β (a + b) ≤ twoScaleProfile α β (2 * b) := hm (by linarith)
      _ ≤ (2 : ℝ) ^ max α β * twoScaleProfile α β b := twoScaleProfile_double_le α β hb
      _ ≤ (2 : ℝ) ^ max α β * (twoScaleProfile α β a + twoScaleProfile α β b) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (twoScaleProfile_nonneg α β a)) h2max
  · calc twoScaleProfile α β (a + b) ≤ twoScaleProfile α β (2 * a) := hm (by linarith)
      _ ≤ (2 : ℝ) ^ max α β * twoScaleProfile α β a := twoScaleProfile_double_le α β ha
      _ ≤ (2 : ℝ) ^ max α β * (twoScaleProfile α β a + twoScaleProfile α β b) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (twoScaleProfile_nonneg α β b)) h2max

/-- Equivalence of `twoScaleProfile` on finite sums of nonnegative terms with the sum of
`twoScaleProfile` values. -/
theorem sum_twoScaleProfile_equiv {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (∑ i ∈ s, twoScaleProfile α β (a i)) ≤
        (s.card : ℝ) * twoScaleProfile α β (∑ i ∈ s, a i) ∧
      twoScaleProfile α β (∑ i ∈ s, a i) ≤
        (s.card : ℝ) ^ max α β * ∑ i ∈ s, twoScaleProfile α β (a i) := by
  have hm := monotone_twoScaleProfile hα hβ
  have hlo : (∑ i ∈ s, twoScaleProfile α β (a i)) ≤
      (s.card : ℝ) * twoScaleProfile α β (∑ i ∈ s, a i) := by
    calc ∑ i ∈ s, twoScaleProfile α β (a i)
        ≤ ∑ _i ∈ s, twoScaleProfile α β (∑ j ∈ s, a j) := by
          refine Finset.sum_le_sum fun i hi ↦ hm ?_
          exact Finset.single_le_sum ha hi
      _ = (s.card : ℝ) * twoScaleProfile α β (∑ j ∈ s, a j) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  refine ⟨hlo, ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨i₀, hi₀, hi₀_max⟩ := s.exists_max_image a hne
    have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hne.card_pos
    have hcard_ge1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hne.card_pos
    have hsum_le : (∑ i ∈ s, a i) ≤ (s.card : ℝ) * a i₀ := by
      calc ∑ i ∈ s, a i ≤ ∑ _i ∈ s, a i₀ := Finset.sum_le_sum hi₀_max
        _ = (s.card : ℝ) * a i₀ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hmax_le : max ((s.card : ℝ) ^ α) ((s.card : ℝ) ^ β) = (s.card : ℝ) ^ max α β := by
      rcases le_total α β with hle | hle
      · rw [max_eq_right hle, max_eq_right (Real.rpow_le_rpow_of_exponent_le hcard_ge1 hle)]
      · rw [max_eq_left hle, max_eq_left (Real.rpow_le_rpow_of_exponent_le hcard_ge1 hle)]
    calc twoScaleProfile α β (∑ i ∈ s, a i)
        ≤ twoScaleProfile α β ((s.card : ℝ) * a i₀) := hm hsum_le
      _ ≤ max ((s.card : ℝ) ^ α) ((s.card : ℝ) ^ β) * twoScaleProfile α β (a i₀) :=
          twoScaleProfile_mul_le α β hcard_pos (ha i₀ hi₀)
      _ = (s.card : ℝ) ^ max α β * twoScaleProfile α β (a i₀) := by rw [hmax_le]
      _ ≤ (s.card : ℝ) ^ max α β * ∑ i ∈ s, twoScaleProfile α β (a i) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hcard_pos.le _)
          exact Finset.single_le_sum (fun i _ ↦ twoScaleProfile_nonneg α β (a i)) hi₀

/-- Borel measurability of `twoScaleProfile α β`. -/
theorem measurable_twoScaleProfile (α β : ℝ) : Measurable (twoScaleProfile α β) := by
  have hfun : twoScaleProfile α β =
      fun r ↦ if r ∈ Set.Iic (0 : ℝ) then 0 else
        if r ∈ Set.Iic (1 : ℝ) then r ^ α else r ^ β := by
    ext r; simp only [twoScaleProfile_def, mem_Iic]
  rw [hfun]
  exact Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iic (measurable_id.pow_const α) (measurable_id.pow_const β))

/-- Continuity of `twoScaleProfile α β` on $(0, \infty)$ for arbitrary
$\alpha, \beta \in \mathbb{R}$. -/
theorem continuousOn_twoScaleProfile (α β : ℝ) :
    ContinuousOn (twoScaleProfile α β) (Set.Ioi 0) := by
  intro x hx
  have hx0 : 0 < x := hx
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · have hnhds : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 x := Ioo_mem_nhds hx0 hx1
    have hcont : ContinuousAt (fun r : ℝ ↦ r ^ α) x :=
      continuousAt_id.rpow_const (Or.inl hx0.ne')
    refine (hcont.congr ?_).continuousWithinAt
    filter_upwards [hnhds] with r hr
    exact (twoScaleProfile_of_mem_Ioc α β ⟨hr.1, hr.2.le⟩).symm
  · have hleft : ContinuousWithinAt (twoScaleProfile α β) (Set.Iic 1) 1 := by
      have hcont : ContinuousWithinAt (fun r : ℝ ↦ r ^ α) (Set.Iic 1) 1 :=
        (continuousAt_id.rpow_const (Or.inl one_ne_zero)).continuousWithinAt
      refine hcont.congr_of_eventuallyEq ?_ (by simp)
      filter_upwards [inter_mem_nhdsWithin (Set.Iic 1) (Ioi_mem_nhds zero_lt_one)] with r hr
      exact twoScaleProfile_of_mem_Ioc α β ⟨hr.2, hr.1⟩
    have hright : ContinuousWithinAt (twoScaleProfile α β) (Set.Ici 1) 1 := by
      have hcont : ContinuousWithinAt (fun r : ℝ ↦ r ^ β) (Set.Ici 1) 1 :=
        (continuousAt_id.rpow_const (Or.inl one_ne_zero)).continuousWithinAt
      refine hcont.congr_of_eventuallyEq ?_ (by simp)
      filter_upwards [self_mem_nhdsWithin] with r hr
      rcases hr.eq_or_lt with rfl | hgt
      · simp
      · exact twoScaleProfile_of_one_lt α β hgt
    have hunion := hleft.union hright
    rw [Iic_union_Ici, continuousWithinAt_univ] at hunion
    exact hunion.continuousWithinAt
  · have hnhds : Set.Ioi (1 : ℝ) ∈ 𝓝 x := Ioi_mem_nhds hx1
    have hcont : ContinuousAt (fun r : ℝ ↦ r ^ β) x :=
      continuousAt_id.rpow_const (Or.inl hx0.ne')
    refine (hcont.congr ?_).continuousWithinAt
    filter_upwards [hnhds] with r hr
    exact (twoScaleProfile_of_one_lt α β hr).symm

/-- Global continuity of `twoScaleProfile α β` on $\mathbb{R}$ whenever $\alpha > 0$. -/
theorem continuous_twoScaleProfile {α : ℝ} (hα : 0 < α) (β : ℝ) :
    Continuous (twoScaleProfile α β) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hx0] with r hr
    exact (twoScaleProfile_of_nonpos α β hr.le).symm
  · have hleft : ContinuousWithinAt (twoScaleProfile α β) (Set.Iic 0) 0 := by
      refine continuousWithinAt_const.congr ?_ (twoScaleProfile_zero α β)
      intro r hr
      exact twoScaleProfile_of_nonpos α β hr
    have hright : ContinuousWithinAt (twoScaleProfile α β) (Set.Ici 0) 0 := by
      have hcont : ContinuousWithinAt (fun r : ℝ ↦ r ^ α) (Set.Ici 0) 0 :=
        (Real.continuous_rpow_const hα.le).continuousAt.continuousWithinAt
      refine hcont.congr_of_eventuallyEq ?_ (by simp [Real.zero_rpow hα.ne'])
      filter_upwards [inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds one_pos)] with r hr
      exact twoScaleProfile_of_nonneg_le_one hα.ne' β hr.1 hr.2.le
    have hunion := hleft.union hright
    rwa [Iic_union_Ici, continuousWithinAt_univ] at hunion
  · exact (continuousOn_twoScaleProfile α β).continuousAt (Ioi_mem_nhds hx0)

end TwoScaleProfile

/-! ### 2. Two-Scale Volume Regularity `HasTwoScaleVolumeRegularity` -/

section VolumeRegularity

/-- Two-scale Ahlfors volume regularity $\mathrm{VR}(\alpha_1, \alpha_2)$ for a measure $\mu$ on a
metric space $X$: $\alpha_1, \alpha_2 > 0$ and there exist $0 < c, C$ such that for all $x \in X$
and $r > 0$,
$c\,\sigma_{\alpha_1, \alpha_2}(r) \le \mu(B(x, r)) \le C\,\sigma_{\alpha_1, \alpha_2}(r)$. -/
def HasTwoScaleVolumeRegularity {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (α₁ α₂ : ℝ) : Prop :=
  0 < α₁ ∧ 0 < α₂ ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (x : X) {r : ℝ}, 0 < r →
        ENNReal.ofReal (c * twoScaleProfile α₁ α₂ r) ≤ μ (Metric.ball x r) ∧
          μ (Metric.ball x r) ≤ ENNReal.ofReal (C * twoScaleProfile α₁ α₂ r)

/-- Definitional characterization of `ProbabilityTheory.HasTwoScaleVolumeRegularity`. -/
@[simp, grind =]
lemma hasTwoScaleVolumeRegularity_iff {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (α₁ α₂ : ℝ) :
    HasTwoScaleVolumeRegularity μ α₁ α₂ ↔
      0 < α₁ ∧ 0 < α₂ ∧
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ (x : X) {r : ℝ}, 0 < r →
            ENNReal.ofReal (c * twoScaleProfile α₁ α₂ r) ≤ μ (Metric.ball x r) ∧
              μ (Metric.ball x r) ≤ ENNReal.ofReal (C * twoScaleProfile α₁ α₂ r) :=
  Iff.rfl

namespace HasTwoScaleVolumeRegularity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {α₁ α₂ : ℝ}

/-- Positivity of the small-scale volume exponent $\alpha_1$. -/
lemma alpha_one_pos (h : HasTwoScaleVolumeRegularity μ α₁ α₂) : 0 < α₁ := h.1

/-- Positivity of the large-scale volume exponent $\alpha_2$. -/
lemma alpha_two_pos (h : HasTwoScaleVolumeRegularity μ α₁ α₂) : 0 < α₂ := h.2.1

/-- Extraction of the lower and upper Ahlfors volume constants $c, C > 0$. -/
lemma exists_bounds (h : HasTwoScaleVolumeRegularity μ α₁ α₂) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (x : X) {r : ℝ}, 0 < r →
        ENNReal.ofReal (c * twoScaleProfile α₁ α₂ r) ≤ μ (Metric.ball x r) ∧
          μ (Metric.ball x r) ≤ ENNReal.ofReal (C * twoScaleProfile α₁ α₂ r) :=
  h.2.2

/-- Every open metric ball of positive radius has strictly positive $\mu$-measure. -/
theorem measure_ball_pos (h : HasTwoScaleVolumeRegularity μ α₁ α₂) (x : X) {r : ℝ} (hr : 0 < r) :
    0 < μ (Metric.ball x r) := by
  obtain ⟨c, _, hc, _, hbd⟩ := h.exists_bounds
  have hpos : 0 < c * twoScaleProfile α₁ α₂ r := mul_pos hc (twoScaleProfile_pos α₁ α₂ hr)
  exact (ENNReal.ofReal_pos.mpr hpos).trans_le (hbd x hr).1

/-- Every open metric ball of positive radius has finite $\mu$-measure. -/
theorem measure_ball_lt_top (h : HasTwoScaleVolumeRegularity μ α₁ α₂) (x : X) {r : ℝ}
    (hr : 0 < r) : μ (Metric.ball x r) < ⊤ := by
  obtain ⟨_, C, _, _, hbd⟩ := h.exists_bounds
  exact (hbd x hr).2.trans_lt ENNReal.ofReal_lt_top

/-- Every metric ball of any radius has finite $\mu$-measure. -/
theorem measure_ball_lt_top_of_any (h : HasTwoScaleVolumeRegularity μ α₁ α₂) (x : X) (r : ℝ) :
    μ (Metric.ball x r) < ⊤ := by
  by_cases hr : 0 < r
  · exact h.measure_ball_lt_top x hr
  · rw [Metric.ball_eq_empty.mpr (not_lt.mp hr), measure_empty]
    exact ENNReal.zero_lt_top

/-- Two-sided bounds for the real-valued ball measure $\mu_{\mathbb{R}}(B(x, r))$. -/
theorem measureReal_ball_bounds (h : HasTwoScaleVolumeRegularity μ α₁ α₂) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (x : X) {r : ℝ}, 0 < r →
        c * twoScaleProfile α₁ α₂ r ≤ μ.real (Metric.ball x r) ∧
          μ.real (Metric.ball x r) ≤ C * twoScaleProfile α₁ α₂ r := by
  obtain ⟨c, C, hc, hC, hbd⟩ := h.exists_bounds
  refine ⟨c, C, hc, hC, fun x {r} hr ↦ ?_⟩
  have hlt := h.measure_ball_lt_top x hr
  have h1 : ENNReal.ofReal (c * twoScaleProfile α₁ α₂ r) ≤ μ (Metric.ball x r) := (hbd x hr).1
  have h2 : μ (Metric.ball x r) ≤ ENNReal.ofReal (C * twoScaleProfile α₁ α₂ r) := (hbd x hr).2
  refine ⟨?_, ?_⟩
  · have htr := ENNReal.toReal_mono hlt.ne h1
    rwa [ENNReal.toReal_ofReal (mul_nonneg hc.le (twoScaleProfile_nonneg α₁ α₂ r))] at htr
  · exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC.le (twoScaleProfile_nonneg α₁ α₂ r)) h2

/-- A measure satisfying two-scale volume regularity is automatically locally finite. -/
theorem isLocallyFiniteMeasure (h : HasTwoScaleVolumeRegularity μ α₁ α₂) :
    IsLocallyFiniteMeasure μ :=
  ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, h.measure_ball_lt_top x one_pos⟩⟩

/-- A measure satisfying two-scale volume regularity automatically gives positive measure to every
nonempty open set. -/
theorem isOpenPosMeasure (h : HasTwoScaleVolumeRegularity μ α₁ α₂) :
    Measure.IsOpenPosMeasure μ := by
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  exact ne_of_gt ((h.measure_ball_pos x hr).trans_le (measure_mono hsub))

/-- Metric volume doubling implied by `HasTwoScaleVolumeRegularity`. -/
theorem measure_ball_two_mul_le (h : HasTwoScaleVolumeRegularity μ α₁ α₂) :
    ∃ D : ℝ, 0 < D ∧ ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal D * μ (Metric.ball x r) := by
  obtain ⟨c, C, hc, hC, hbd⟩ := h.exists_bounds
  refine ⟨(C / c) * (2 : ℝ) ^ max α₁ α₂, by positivity, fun x {r} hr ↦ ?_⟩
  have h2r : 0 < 2 * r := mul_pos two_pos hr
  have h_dbl : twoScaleProfile α₁ α₂ (2 * r) ≤ (2 : ℝ) ^ max α₁ α₂ * twoScaleProfile α₁ α₂ r :=
    twoScaleProfile_double_le α₁ α₂ hr.le
  have h_num : C * twoScaleProfile α₁ α₂ (2 * r) ≤
      ((C / c) * (2 : ℝ) ^ max α₁ α₂) * (c * twoScaleProfile α₁ α₂ r) := by
    have hmul := mul_le_mul_of_nonneg_left h_dbl hC.le
    calc C * twoScaleProfile α₁ α₂ (2 * r)
        ≤ C * ((2 : ℝ) ^ max α₁ α₂ * twoScaleProfile α₁ α₂ r) := hmul
      _ = ((C / c) * (2 : ℝ) ^ max α₁ α₂) * (c * twoScaleProfile α₁ α₂ r) := by
          field_simp [hc.ne']
  calc μ (Metric.ball x (2 * r))
      ≤ ENNReal.ofReal (C * twoScaleProfile α₁ α₂ (2 * r)) := (hbd x h2r).2
    _ ≤ ENNReal.ofReal (((C / c) * (2 : ℝ) ^ max α₁ α₂) * (c * twoScaleProfile α₁ α₂ r)) :=
        ENNReal.ofReal_le_ofReal h_num
    _ = ENNReal.ofReal ((C / c) * (2 : ℝ) ^ max α₁ α₂) *
          ENNReal.ofReal (c * twoScaleProfile α₁ α₂ r) := ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal ((C / c) * (2 : ℝ) ^ max α₁ α₂) * μ (Metric.ball x r) :=
        mul_le_mul_right (hbd x hr).1 _

end HasTwoScaleVolumeRegularity

end VolumeRegularity

/-! ### 3. Pointwise Heat-Kernel Operator and Symmetric Heat Kernels -/

section SymmetricHeatKernel

/-- Pointwise Markov integral operator $P_t f(x) = \int_X p(t, x, y) f(y)\,d\mu(y)$. -/
noncomputable def heatKernelOp {X : Type*} [MeasurableSpace X]
    (p : ℝ → X → X → ℝ) (μ : Measure X) (t : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∫ y, p t x y * f y ∂μ

/-- Definitional equation for `ProbabilityTheory.heatKernelOp`. -/
lemma heatKernelOp_def {X : Type*} [MeasurableSpace X]
    (p : ℝ → X → X → ℝ) (μ : Measure X) (t : ℝ) (f : X → ℝ) (x : X) :
    heatKernelOp p μ t f x = ∫ y, p t x y * f y ∂μ := rfl

/-- Evaluation formula for `ProbabilityTheory.heatKernelOp`. -/
@[simp, grind =]
lemma heatKernelOp_apply {X : Type*} [MeasurableSpace X]
    (p : ℝ → X → X → ℝ) (μ : Measure X) (t : ℝ) (f : X → ℝ) (x : X) :
    heatKernelOp p μ t f x = ∫ y, p t x y * f y ∂μ := rfl

/-- `heatKernelOp` vanishes on the zero function. -/
lemma heatKernelOp_zero {X : Type*} [MeasurableSpace X]
    (p : ℝ → X → X → ℝ) (μ : Measure X) (t : ℝ) (x : X) :
    heatKernelOp p μ t 0 x = 0 := by
  simp only [heatKernelOp_def, Pi.zero_apply, mul_zero, integral_zero]

/-- Homogeneity of `heatKernelOp` under scalar multiplication. -/
lemma heatKernelOp_smul {X : Type*} [MeasurableSpace X]
    (p : ℝ → X → X → ℝ) (μ : Measure X) (t c : ℝ) (f : X → ℝ) (x : X) :
    heatKernelOp p μ t (fun y ↦ c * f y) x = c * heatKernelOp p μ t f x := by
  simp only [heatKernelOp_def]
  rw [← integral_const_mul]
  congr 1 with y
  ring

/-- Specification that $(T, p)$ is a symmetric conservative heat kernel on $(X, \mu)$:
$p$ is jointly Borel measurable, nonnegative and symmetric for $t > 0$, conservative
($\int p_t(x, y)\,d\mu(y) = 1$), satisfies the Chapman–Kolmogorov identity for $s, t > 0$, and
agrees with the strongly continuous symmetric contraction semigroup $T$ on $L^2(\mu)$ via
$(T_t f)(x) = \int p_t(x, y) f(y)\,d\mu(y)$ for $\mu$-a.e. $x$. -/
def IsSymmetricHeatKernel {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (T : SymmetricContractionSemigroup (Lp ℝ 2 μ))
    (p : ℝ → X → X → ℝ) : Prop :=
  Measurable (fun q : ℝ × X × X ↦ p q.1 q.2.1 q.2.2) ∧
    (∀ {t : ℝ}, 0 < t → ∀ x y : X, 0 ≤ p t x y) ∧
    (∀ {t : ℝ}, 0 < t → ∀ x y : X, p t x y = p t y x) ∧
    (∀ {t : ℝ}, 0 < t → ∀ x : X, Integrable (fun y ↦ p t x y) μ ∧ ∫ y, p t x y ∂μ = 1) ∧
    (∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y : X,
      Integrable (fun z ↦ p s x z * p t z y) μ ∧ p (s + t) x y = ∫ z, p s x z * p t z y ∂μ) ∧
    (∀ {t : ℝ}, 0 < t → ∀ f : Lp ℝ 2 μ,
      (T.op t f : X → ℝ) =ᵐ[μ] heatKernelOp p μ t (f : X → ℝ))

/-- Definitional characterization of `ProbabilityTheory.IsSymmetricHeatKernel`. -/
@[simp, grind =]
lemma isSymmetricHeatKernel_iff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (T : SymmetricContractionSemigroup (Lp ℝ 2 μ)) (p : ℝ → X → X → ℝ) :
    IsSymmetricHeatKernel μ T p ↔
      Measurable (fun q : ℝ × X × X ↦ p q.1 q.2.1 q.2.2) ∧
        (∀ {t : ℝ}, 0 < t → ∀ x y : X, 0 ≤ p t x y) ∧
        (∀ {t : ℝ}, 0 < t → ∀ x y : X, p t x y = p t y x) ∧
        (∀ {t : ℝ}, 0 < t → ∀ x : X, Integrable (fun y ↦ p t x y) μ ∧ ∫ y, p t x y ∂μ = 1) ∧
        (∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y : X,
          Integrable (fun z ↦ p s x z * p t z y) μ ∧ p (s + t) x y = ∫ z, p s x z * p t z y ∂μ) ∧
        (∀ {t : ℝ}, 0 < t → ∀ f : Lp ℝ 2 μ,
          (T.op t f : X → ℝ) =ᵐ[μ] heatKernelOp p μ t (f : X → ℝ)) :=
  Iff.rfl

namespace IsSymmetricHeatKernel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {T : SymmetricContractionSemigroup (Lp ℝ 2 μ)} {p : ℝ → X → X → ℝ}

/-- Joint measurability of $(t, x, y) \mapsto p(t, x, y)$. -/
lemma measurable (h : IsSymmetricHeatKernel μ T p) :
    Measurable (fun q : ℝ × X × X ↦ p q.1 q.2.1 q.2.2) := h.1

/-- Nonnegativity $0 \le p(t, x, y)$ for $t > 0$. -/
lemma nonneg (h : IsSymmetricHeatKernel μ T p) {t : ℝ} (ht : 0 < t) (x y : X) :
    0 ≤ p t x y := h.2.1 ht x y

/-- Spatial symmetry $p(t, x, y) = p(t, y, x)$ for $t > 0$. -/
lemma symm (h : IsSymmetricHeatKernel μ T p) {t : ℝ} (ht : 0 < t) (x y : X) :
    p t x y = p t y x := h.2.2.1 ht x y

/-- Integrability of $y \mapsto p(t, x, y)$ with respect to $\mu$ for $t > 0$. -/
lemma integrable (h : IsSymmetricHeatKernel μ T p) {t : ℝ} (ht : 0 < t) (x : X) :
    Integrable (fun y ↦ p t x y) μ := (h.2.2.2.1 ht x).1

/-- Conservativity $\int_X p(t, x, y)\,d\mu(y) = 1$ for $t > 0$. -/
lemma integral_eq_one (h : IsSymmetricHeatKernel μ T p) {t : ℝ} (ht : 0 < t) (x : X) :
    ∫ y, p t x y ∂μ = 1 := (h.2.2.2.1 ht x).2

/-- Integrability of $z \mapsto p(s, x, z) p(t, z, y)$ for $s, t > 0$. -/
lemma integrable_mul (h : IsSymmetricHeatKernel μ T p) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : X) : Integrable (fun z ↦ p s x z * p t z y) μ := (h.2.2.2.2.1 hs ht x y).1

/-- Chapman–Kolmogorov semigroup identity $p(s + t, x, y) = \int_X p(s, x, z) p(t, z, y)\,d\mu(z)$
for $s, t > 0$. -/
lemma chapmanKolmogorov (h : IsSymmetricHeatKernel μ T p) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : X) : p (s + t) x y = ∫ z, p s x z * p t z y ∂μ := (h.2.2.2.2.1 hs ht x y).2

/-- Compatibility of the $L^2(\mu)$-semigroup `T` with `heatKernelOp p μ`. -/
lemma op_ae_eq (h : IsSymmetricHeatKernel μ T p) {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 μ) :
    (T.op t f : X → ℝ) =ᵐ[μ] heatKernelOp p μ t (f : X → ℝ) := h.2.2.2.2.2 ht f

/-- Slice measurability of $y \mapsto p(t, x, y)$. -/
lemma measurable_right (h : IsSymmetricHeatKernel μ T p) (t : ℝ) (x : X) :
    Measurable (fun y ↦ p t x y) :=
  h.measurable.comp ((measurable_const (a := t)).prodMk ((measurable_const (a := x)).prodMk
    measurable_id))

/-- Each kernel slice $y \mapsto p(t, x, y)$ lies in $L^2(\mu)$ for $t > 0$. -/
theorem memLp_two_kernel (h : IsSymmetricHeatKernel μ T p) {t : ℝ} (ht : 0 < t) (x : X) :
    MemLp (fun y ↦ p t x y) 2 μ := by
  have hm : AEStronglyMeasurable (fun y ↦ p t x y) μ :=
    (h.measurable_right t x).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  refine (h.integrable_mul ht ht x x).congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [h.symm ht y x, sq]

/-- Integrability of $y \mapsto p(t, x, y) f(y)$ whenever $f \in L^2(\mu)$ and $t > 0$. -/
theorem integrable_mul_of_memLp_two (h : IsSymmetricHeatKernel μ T p) {t : ℝ} (ht : 0 < t)
    (x : X) {f : X → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun y ↦ p t x y * f y) μ :=
  (h.memLp_two_kernel ht x).integrable_mul hf

/-- Integrability of $y \mapsto p(t, x, y) f(y)$ whenever $f$ is measurable and essentially
bounded. -/
theorem integrable_mul_of_ae_bound (h : IsSymmetricHeatKernel μ T p) {t : ℝ} (ht : 0 < t)
    (x : X) {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {M : ℝ} (hM : ∀ᵐ y ∂μ, |f y| ≤ M) :
    Integrable (fun y ↦ p t x y * f y) μ := by
  have hm : AEStronglyMeasurable (fun y ↦ p t x y * f y) μ :=
    (h.measurable_right t x).aestronglyMeasurable.mul hf
  refine ((h.integrable ht x).const_mul (max M 0)).mono' hm ?_
  filter_upwards [hM] with y hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg ht x y), mul_comm (max M 0)]
  exact mul_le_mul_of_nonneg_left (hy.trans (le_max_left M 0)) (h.nonneg ht x y)

/-- Conservation of constants: `heatKernelOp p μ t (fun _ ↦ c) x = c` for $t > 0$. -/
theorem heatKernelOp_const (h : IsSymmetricHeatKernel μ T p) {t : ℝ} (ht : 0 < t) (c : ℝ)
    (x : X) : heatKernelOp p μ t (fun _ ↦ c) x = c := by
  rw [heatKernelOp_def, show (fun y ↦ p t x y * c) = (fun y ↦ c * p t x y) from
    funext fun y ↦ mul_comm _ _, integral_const_mul, h.integral_eq_one ht x, mul_one]

/-- Linearity of `heatKernelOp` on essentially bounded measurable functions. -/
theorem heatKernelOp_add (h : IsSymmetricHeatKernel μ T p) {t : ℝ} (ht : 0 < t)
    {f g : X → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {Mf Mg : ℝ} (hMf : ∀ᵐ y ∂μ, |f y| ≤ Mf) (hMg : ∀ᵐ y ∂μ, |g y| ≤ Mg) (x : X) :
    heatKernelOp p μ t (fun y ↦ f y + g y) x =
      heatKernelOp p μ t f x + heatKernelOp p μ t g x := by
  simp only [heatKernelOp_def, mul_add]
  exact integral_add (h.integrable_mul_of_ae_bound ht x hf hMf)
    (h.integrable_mul_of_ae_bound ht x hg hMg)

/-- Subtraction formula for `heatKernelOp` on essentially bounded measurable functions. -/
theorem heatKernelOp_sub (h : IsSymmetricHeatKernel μ T p) {t : ℝ} (ht : 0 < t)
    {f g : X → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {Mf Mg : ℝ} (hMf : ∀ᵐ y ∂μ, |f y| ≤ Mf) (hMg : ∀ᵐ y ∂μ, |g y| ≤ Mg) (x : X) :
    heatKernelOp p μ t (fun y ↦ f y - g y) x =
      heatKernelOp p μ t f x - heatKernelOp p μ t g x := by
  simp only [heatKernelOp_def, mul_sub]
  exact integral_sub (h.integrable_mul_of_ae_bound ht x hf hMf)
    (h.integrable_mul_of_ae_bound ht x hg hMg)

/-- Pointwise $L^\infty$-contraction of `heatKernelOp`: if $|f| \le M$ $\mu$-a.e.,
then $|(P_t f)(x)| \le M$ for every $t > 0$ and $x \in X$. -/
theorem abs_heatKernelOp_le (h : IsSymmetricHeatKernel μ T p) {t : ℝ} (ht : 0 < t)
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {M : ℝ}
    (hM : ∀ᵐ y ∂μ, |f y| ≤ M) (x : X) :
    |heatKernelOp p μ t f x| ≤ M := by
  rw [heatKernelOp_def]
  calc |∫ y, p t x y * f y ∂μ| ≤ ∫ y, |p t x y * f y| ∂μ :=
        Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ y, M * p t x y ∂μ := by
        refine integral_mono_ae
          (h.integrable_mul_of_ae_bound ht x hf hM).abs ((h.integrable ht x).const_mul M) ?_
        filter_upwards [hM] with y hy
        rw [abs_mul, abs_of_nonneg (h.nonneg ht x y), mul_comm M]
        exact mul_le_mul_of_nonneg_left hy (h.nonneg ht x y)
    _ = M := by rw [integral_const_mul, h.integral_eq_one ht x, mul_one]

/-- Positivity / monotonicity of `heatKernelOp` on essentially bounded measurable functions. -/
theorem heatKernelOp_mono (h : IsSymmetricHeatKernel μ T p) {t : ℝ} (ht : 0 < t)
    {f g : X → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {Mf Mg : ℝ} (hMf : ∀ᵐ y ∂μ, |f y| ≤ Mf) (hMg : ∀ᵐ y ∂μ, |g y| ≤ Mg)
    (hfg : ∀ᵐ y ∂μ, f y ≤ g y) (x : X) :
    heatKernelOp p μ t f x ≤ heatKernelOp p μ t g x := by
  refine integral_mono_ae (h.integrable_mul_of_ae_bound ht x hf hMf)
    (h.integrable_mul_of_ae_bound ht x hg hMg) ?_
  filter_upwards [hfg] with y hy
  exact mul_le_mul_of_nonneg_left hy (h.nonneg ht x y)

/-- Semigroup composition law for `heatKernelOp` on essentially bounded measurable functions:
$P_{s+t} f(x) = P_s (P_t f)(x)$ for $s, t > 0$. -/
theorem heatKernelOp_add_time [SFinite μ] (h : IsSymmetricHeatKernel μ T p)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {f : X → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ᵐ y ∂μ, |f y| ≤ M) (x : X) :
    heatKernelOp p μ (s + t) f x = heatKernelOp p μ s (heatKernelOp p μ t f) x := by
  have hp_meas : Measurable (fun q : X × X ↦ p s x q.1 * (p t q.1 q.2 * f q.2)) :=
    (h.measurable.comp ((measurable_const (a := s)).prodMk
      ((measurable_const (a := x)).prodMk measurable_fst))).mul
      ((h.measurable.comp ((measurable_const (a := t)).prodMk measurable_id)).mul
        (hf.comp measurable_snd))
  have hint_prod : Integrable (fun q : X × X ↦ p s x q.1 * (p t q.1 q.2 * f q.2))
      (μ.prod μ) := by
    rw [integrable_prod_iff hp_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z ↦ (h.integrable_mul_of_ae_bound ht z hf.aestronglyMeasurable
        hM).const_mul (p s x z), ?_⟩
    refine ((h.integrable hs x).const_mul M).mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · exact ((hp_meas.stronglyMeasurable.norm).integral_prod_right).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hz_int : Integrable (fun y ↦ p s x z * (p t z y * f y)) μ :=
        (h.integrable_mul_of_ae_bound ht z hf.aestronglyMeasurable hM).const_mul (p s x z)
      calc ∫ y, ‖p s x z * (p t z y * f y)‖ ∂μ
          ≤ ∫ y, M * (p s x z * p t z y) ∂μ := by
            refine integral_mono_ae hz_int.norm (((h.integrable ht z).const_mul _).const_mul _) ?_
            filter_upwards [hM] with y hy
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (h.nonneg hs x z),
              abs_of_nonneg (h.nonneg ht z y)]
            calc p s x z * (p t z y * |f y|) ≤ p s x z * (p t z y * M) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hy (h.nonneg ht z y)) (h.nonneg hs x z)
              _ = M * (p s x z * p t z y) := by ring
        _ = M * p s x z := by
            rw [integral_const_mul, integral_const_mul, h.integral_eq_one ht z, mul_one]
  calc heatKernelOp p μ (s + t) f x
      = ∫ y, (∫ z, p s x z * p t z y ∂μ) * f y ∂μ := by
        simp only [heatKernelOp_def]
        congr 1 with y
        rw [h.chapmanKolmogorov hs ht x y]
    _ = ∫ y, (∫ z, p s x z * (p t z y * f y) ∂μ) ∂μ := by
        congr 1 with y
        rw [← integral_mul_const]
        congr 1 with z
        ring
    _ = ∫ z, (∫ y, p s x z * (p t z y * f y) ∂μ) ∂μ := (integral_integral_swap hint_prod).symm
    _ = heatKernelOp p μ s (heatKernelOp p μ t f) x := by
        rw [heatKernelOp_def]
        congr 1 with z
        rw [integral_const_mul, heatKernelOp_def]

end IsSymmetricHeatKernel

end SymmetricHeatKernel

/-! ### 4. Two-Scale Sub-Gaussian Heat Kernel Bounds and Weak Bakry–Émery -/

section SubGaussianAndWeakBE

/-- Two-sided two-scale sub-Gaussian heat kernel estimate $\mathrm{HKE}(\alpha_1, \alpha_2,
\beta_1, \beta_2)$ for a transition density $p$ on a metric space $X$:
$0 < \alpha_1, \alpha_2$, $2 \le \beta_i \le 1 + \alpha_i$, and there exist positive constants
$c_1, c_2, C_1, C_2$ such that for all $t > 0$ and $x, y \in X$,
$$c_1\,\sigma_{\alpha_1/\beta_1, \alpha_2/\beta_2}(t)^{-1}
\exp\!\bigl(-c_2 t\,\sigma_{\beta_2/(\beta_2 - 1), \beta_1/(\beta_1 - 1)}(d(x, y)/t)\bigr)
\le p(t, x, y) \le
C_1\,\sigma_{\alpha_1/\beta_1, \alpha_2/\beta_2}(t)^{-1}
\exp\!\bigl(-C_2 t\,\sigma_{\beta_2/(\beta_2 - 1), \beta_1/(\beta_1 - 1)}(d(x, y)/t)\bigr).$$ -/
def HasTwoScaleSubGaussianHKE {X : Type*} [PseudoMetricSpace X]
    (p : ℝ → X → X → ℝ) (α₁ α₂ β₁ β₂ : ℝ) : Prop :=
  0 < α₁ ∧ 0 < α₂ ∧ 2 ≤ β₁ ∧ β₁ ≤ 1 + α₁ ∧ 2 ≤ β₂ ∧ β₂ ≤ 1 + α₂ ∧
    ∃ c₁ c₂ C₁ C₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {t : ℝ}, 0 < t → ∀ x y : X,
        c₁ * (twoScaleProfile (α₁ / β₁) (α₂ / β₂) t)⁻¹ *
            Real.exp (-c₂ * t *
              twoScaleProfile (β₂ / (β₂ - 1)) (β₁ / (β₁ - 1)) (dist x y / t)) ≤ p t x y ∧
          p t x y ≤
            C₁ * (twoScaleProfile (α₁ / β₁) (α₂ / β₂) t)⁻¹ *
              Real.exp (-C₂ * t *
                twoScaleProfile (β₂ / (β₂ - 1)) (β₁ / (β₁ - 1)) (dist x y / t))

/-- Definitional characterization of `ProbabilityTheory.HasTwoScaleSubGaussianHKE`. -/
@[simp, grind =]
lemma hasTwoScaleSubGaussianHKE_iff {X : Type*} [PseudoMetricSpace X]
    (p : ℝ → X → X → ℝ) (α₁ α₂ β₁ β₂ : ℝ) :
    HasTwoScaleSubGaussianHKE p α₁ α₂ β₁ β₂ ↔
      0 < α₁ ∧ 0 < α₂ ∧ 2 ≤ β₁ ∧ β₁ ≤ 1 + α₁ ∧ 2 ≤ β₂ ∧ β₂ ≤ 1 + α₂ ∧
        ∃ c₁ c₂ C₁ C₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C₁ ∧ 0 < C₂ ∧
          ∀ {t : ℝ}, 0 < t → ∀ x y : X,
            c₁ * (twoScaleProfile (α₁ / β₁) (α₂ / β₂) t)⁻¹ *
                Real.exp (-c₂ * t *
                  twoScaleProfile (β₂ / (β₂ - 1)) (β₁ / (β₁ - 1)) (dist x y / t)) ≤ p t x y ∧
              p t x y ≤
                C₁ * (twoScaleProfile (α₁ / β₁) (α₂ / β₂) t)⁻¹ *
                  Real.exp (-C₂ * t *
                    twoScaleProfile (β₂ / (β₂ - 1)) (β₁ / (β₁ - 1)) (dist x y / t)) :=
  Iff.rfl

/-- Exact algebraic equivalence between the two-scale off-diagonal argument
$t\,\sigma_{\beta_2/(\beta_2 - 1), \beta_1/(\beta_1 - 1)}(d / t)$ and its piecewise form
$(d^{\beta_1}/t)^{1/(\beta_1 - 1)}$ (when $t < d$) versus $(d^{\beta_2}/t)^{1/(\beta_2 - 1)}$
(when $d \le t$). -/
theorem twoScaleHKE_exp_eq_piecewise {β₁ β₂ d t : ℝ} (hβ₁ : 1 < β₁) (hβ₂ : 1 < β₂)
    (hd : 0 ≤ d) (ht : 0 < t) :
    t * twoScaleProfile (β₂ / (β₂ - 1)) (β₁ / (β₁ - 1)) (d / t) =
      if t < d then (d ^ β₁ / t) ^ (1 / (β₁ - 1)) else (d ^ β₂ / t) ^ (1 / (β₂ - 1)) := by
  have hβ₁_sub : 0 < β₁ - 1 := sub_pos.mpr hβ₁
  have hβ₂_sub : 0 < β₂ - 1 := sub_pos.mpr hβ₂
  have rpow_ident : ∀ {β : ℝ}, 1 < β → 0 < d →
      t * (d / t) ^ (β / (β - 1)) = (d ^ β / t) ^ (1 / (β - 1)) := by
    intro β hβ hd_pos
    have hsub : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
    have hdt : (d / t) ^ (β / (β - 1)) = d ^ (β / (β - 1)) / t ^ (β / (β - 1)) :=
      Real.div_rpow hd_pos.le ht.le _
    have hnum : (d ^ β / t) ^ (1 / (β - 1)) = d ^ (β / (β - 1)) / t ^ (1 / (β - 1)) := by
      rw [Real.div_rpow (Real.rpow_nonneg hd_pos.le β) ht.le, ← Real.rpow_mul hd_pos.le]
      congr 2
      ring
    rw [hdt, hnum, mul_div_assoc', div_eq_div_iff (Real.rpow_pos_of_pos ht _).ne'
      (Real.rpow_pos_of_pos ht _).ne']
    have hexp : 1 + 1 / (β - 1) = β / (β - 1) := by field_simp [hsub]; ring
    have ht_pow : t * t ^ (1 / (β - 1)) = t ^ (β / (β - 1)) := by
      calc t * t ^ (1 / (β - 1)) = t ^ (1 : ℝ) * t ^ (1 / (β - 1)) := by rw [Real.rpow_one]
        _ = t ^ (1 + 1 / (β - 1)) := (Real.rpow_add ht _ _).symm
        _ = t ^ (β / (β - 1)) := by rw [hexp]
    calc t * d ^ (β / (β - 1)) * t ^ (1 / (β - 1))
        = d ^ (β / (β - 1)) * (t * t ^ (1 / (β - 1))) := by ring
      _ = d ^ (β / (β - 1)) * t ^ (β / (β - 1)) := by rw [ht_pow]
  rcases hd.eq_or_lt with rfl | hd_pos
  · simp only [zero_div, twoScaleProfile_zero, mul_zero, not_lt.mpr ht.le, ↓reduceIte,
      Real.zero_rpow (zero_lt_one.trans hβ₂).ne', Real.zero_rpow (div_pos one_pos hβ₂_sub).ne']
  · split_ifs with htd
    · have h1 : 1 < d / t := (one_lt_div ht).mpr htd
      rw [twoScaleProfile_of_one_lt _ _ h1, rpow_ident hβ₁ hd_pos]
    · push Not at htd
      have h1 : d / t ≤ 1 := (div_le_one ht).mpr htd
      have h0 : 0 < d / t := div_pos hd_pos ht
      rw [twoScaleProfile_of_mem_Ioc _ _ ⟨h0, h1⟩, rpow_ident hβ₂ hd_pos]

/-- Equivalence of `HasTwoScaleSubGaussianHKE` to the piecewise off-diagonal exponential
formulation (`t < dist x y` vs `dist x y ≤ t`). -/
theorem hasTwoScaleSubGaussianHKE_iff_piecewise {X : Type*} [PseudoMetricSpace X]
    (p : ℝ → X → X → ℝ) (α₁ α₂ β₁ β₂ : ℝ) :
    HasTwoScaleSubGaussianHKE p α₁ α₂ β₁ β₂ ↔
      0 < α₁ ∧ 0 < α₂ ∧ 2 ≤ β₁ ∧ β₁ ≤ 1 + α₁ ∧ 2 ≤ β₂ ∧ β₂ ≤ 1 + α₂ ∧
        ∃ c₁ c₂ C₁ C₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C₁ ∧ 0 < C₂ ∧
          ∀ {t : ℝ}, 0 < t → ∀ x y : X,
            c₁ * (twoScaleProfile (α₁ / β₁) (α₂ / β₂) t)⁻¹ *
                Real.exp (-c₂ * (if t < dist x y
                  then (dist x y ^ β₁ / t) ^ (1 / (β₁ - 1))
                  else (dist x y ^ β₂ / t) ^ (1 / (β₂ - 1)))) ≤ p t x y ∧
              p t x y ≤
                C₁ * (twoScaleProfile (α₁ / β₁) (α₂ / β₂) t)⁻¹ *
                  Real.exp (-C₂ * (if t < dist x y
                    then (dist x y ^ β₁ / t) ^ (1 / (β₁ - 1))
                    else (dist x y ^ β₂ / t) ^ (1 / (β₂ - 1)))) := by
  rw [hasTwoScaleSubGaussianHKE_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun hβ₁ ↦ and_congr_right fun _ ↦
      and_congr_right fun hβ₂ ↦ and_congr_right fun _ ↦ ?_
  have h1β₁ : 1 < β₁ := by linarith
  have h1β₂ : 1 < β₂ := by linarith
  refine exists₄_congr fun c₁ c₂ C₁ C₂ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₃_congr fun t ht x ↦ forall_congr' fun y ↦ ?_
  have heq := twoScaleHKE_exp_eq_piecewise h1β₁ h1β₂ dist_nonneg ht (d := dist x y)
  simp only [mul_assoc, heq]

namespace HasTwoScaleSubGaussianHKE

variable {X : Type*} [PseudoMetricSpace X] {p : ℝ → X → X → ℝ} {α₁ α₂ β₁ β₂ : ℝ}

/-- Positivity of the small-scale volume exponent $\alpha_1$. -/
lemma alpha_one_pos (h : HasTwoScaleSubGaussianHKE p α₁ α₂ β₁ β₂) : 0 < α₁ := h.1

/-- Positivity of the large-scale volume exponent $\alpha_2$. -/
lemma alpha_two_pos (h : HasTwoScaleSubGaussianHKE p α₁ α₂ β₁ β₂) : 0 < α₂ := h.2.1

/-- Small-scale walk dimension bound $2 \le \beta_1$. -/
lemma two_le_beta_one (h : HasTwoScaleSubGaussianHKE p α₁ α₂ β₁ β₂) : 2 ≤ β₁ := h.2.2.1

/-- Small-scale resistance-dimension constraint $\beta_1 \le 1 + \alpha_1$. -/
lemma beta_one_le_one_add (h : HasTwoScaleSubGaussianHKE p α₁ α₂ β₁ β₂) : β₁ ≤ 1 + α₁ := h.2.2.2.1

/-- Large-scale walk dimension bound $2 \le \beta_2$. -/
lemma two_le_beta_two (h : HasTwoScaleSubGaussianHKE p α₁ α₂ β₁ β₂) : 2 ≤ β₂ := h.2.2.2.2.1

/-- Large-scale resistance-dimension constraint $\beta_2 \le 1 + \alpha_2$. -/
lemma beta_two_le_one_add (h : HasTwoScaleSubGaussianHKE p α₁ α₂ β₁ β₂) : β₂ ≤ 1 + α₂ :=
  h.2.2.2.2.2.1

/-- Strict positivity of $\beta_1 - 1$ (since $\beta_1 \ge 2$). -/
lemma one_lt_beta_one (h : HasTwoScaleSubGaussianHKE p α₁ α₂ β₁ β₂) : 1 < β₁ := by
  linarith [h.two_le_beta_one]

/-- Strict positivity of $\beta_2 - 1$ (since $\beta_2 \ge 2$). -/
lemma one_lt_beta_two (h : HasTwoScaleSubGaussianHKE p α₁ α₂ β₁ β₂) : 1 < β₂ := by
  linarith [h.two_le_beta_two]

/-- Every $p(t, x, y)$ satisfying `HasTwoScaleSubGaussianHKE` is strictly positive for $t > 0$. -/
theorem pos (h : HasTwoScaleSubGaussianHKE p α₁ α₂ β₁ β₂) {t : ℝ} (ht : 0 < t) (x y : X) :
    0 < p t x y := by
  obtain ⟨c₁, c₂, _, _, hc₁, _, _, _, hbd⟩ := h.2.2.2.2.2.2
  have hlo := (hbd ht x y).1
  have hprof : 0 < (twoScaleProfile (α₁ / β₁) (α₂ / β₂) t)⁻¹ :=
    inv_pos.mpr (twoScaleProfile_pos _ _ ht)
  exact lt_of_lt_of_le (by positivity) hlo

/-- On-diagonal two-sided transition-density bounds for $t > 0$. -/
theorem onDiag_bounds (h : HasTwoScaleSubGaussianHKE p α₁ α₂ β₁ β₂) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ {t : ℝ}, 0 < t → ∀ x : X,
      c₁ * (twoScaleProfile (α₁ / β₁) (α₂ / β₂) t)⁻¹ ≤ p t x x ∧
        p t x x ≤ C₁ * (twoScaleProfile (α₁ / β₁) (α₂ / β₂) t)⁻¹ := by
  obtain ⟨c₁, c₂, C₁, C₂, hc₁, _, hC₁, _, hbd⟩ := h.2.2.2.2.2.2
  refine ⟨c₁, C₁, hc₁, hC₁, fun {t} ht x ↦ ?_⟩
  simpa using hbd ht x x

end HasTwoScaleSubGaussianHKE

/-- Weak Bakry–Émery caloric Hölder estimate $\mathrm{wBE}(\kappa_1, \kappa_2)$ for a transition
density $p$ on $(X, \mu)$ at walk dimensions $\beta_1, \beta_2 > 0$ and Hölder exponents
$\kappa_1, \kappa_2 > 0$: there exists $C > 0$ such that for all measurable $f : X \to \mathbb{R}$
with $|f| \le M$ $\mu$-a.e. ($M \ge 0$), all $t > 0$, and all $x, y \in X$,
$$|P_t f(x) - P_t f(y)| \le
C\,\frac{\sigma_{\kappa_1, \kappa_2}(d(x, y))}{\sigma_{\kappa_1/\beta_1, \kappa_2/\beta_2}(t)}\,M.$$
-/
def SatisfiesWeakBE {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (p : ℝ → X → X → ℝ) (β₁ β₂ κ₁ κ₂ : ℝ) : Prop :=
  0 < β₁ ∧ 0 < β₂ ∧ 0 < κ₁ ∧ 0 < κ₂ ∧
    ∃ C > 0, ∀ f : X → ℝ, Measurable f → ∀ M : ℝ, 0 ≤ M → (∀ᵐ z ∂μ, |f z| ≤ M) →
      ∀ {t : ℝ}, 0 < t → ∀ x y : X,
        |heatKernelOp p μ t f x - heatKernelOp p μ t f y| ≤
          C * (twoScaleProfile κ₁ κ₂ (dist x y) /
            twoScaleProfile (κ₁ / β₁) (κ₂ / β₂) t) * M

/-- Definitional characterization of `ProbabilityTheory.SatisfiesWeakBE`. -/
@[simp, grind =]
lemma satisfiesWeakBE_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (p : ℝ → X → X → ℝ) (β₁ β₂ κ₁ κ₂ : ℝ) :
    SatisfiesWeakBE μ p β₁ β₂ κ₁ κ₂ ↔
      0 < β₁ ∧ 0 < β₂ ∧ 0 < κ₁ ∧ 0 < κ₂ ∧
        ∃ C > 0, ∀ f : X → ℝ, Measurable f → ∀ M : ℝ, 0 ≤ M → (∀ᵐ z ∂μ, |f z| ≤ M) →
          ∀ {t : ℝ}, 0 < t → ∀ x y : X,
            |heatKernelOp p μ t f x - heatKernelOp p μ t f y| ≤
              C * (twoScaleProfile κ₁ κ₂ (dist x y) /
                twoScaleProfile (κ₁ / β₁) (κ₂ / β₂) t) * M :=
  Iff.rfl

namespace SatisfiesWeakBE

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
variable {μ : Measure X} {p : ℝ → X → X → ℝ} {β₁ β₂ κ₁ κ₂ : ℝ}

/-- Positivity of the small-scale walk dimension $\beta_1$. -/
lemma beta_one_pos (h : SatisfiesWeakBE μ p β₁ β₂ κ₁ κ₂) : 0 < β₁ := h.1

/-- Positivity of the large-scale walk dimension $\beta_2$. -/
lemma beta_two_pos (h : SatisfiesWeakBE μ p β₁ β₂ κ₁ κ₂) : 0 < β₂ := h.2.1

/-- Positivity of the small-scale caloric Hölder exponent $\kappa_1$. -/
lemma kappa_one_pos (h : SatisfiesWeakBE μ p β₁ β₂ κ₁ κ₂) : 0 < κ₁ := h.2.2.1

/-- Positivity of the large-scale caloric Hölder exponent $\kappa_2$. -/
lemma kappa_two_pos (h : SatisfiesWeakBE μ p β₁ β₂ κ₁ κ₂) : 0 < κ₂ := h.2.2.2.1

/-- Extraction of the uniform constant $C > 0$ from `SatisfiesWeakBE`. -/
lemma exists_const (h : SatisfiesWeakBE μ p β₁ β₂ κ₁ κ₂) :
    ∃ C > 0, ∀ f : X → ℝ, Measurable f → ∀ M : ℝ, 0 ≤ M → (∀ᵐ z ∂μ, |f z| ≤ M) →
      ∀ {t : ℝ}, 0 < t → ∀ x y : X,
        |heatKernelOp p μ t f x - heatKernelOp p μ t f y| ≤
          C * (twoScaleProfile κ₁ κ₂ (dist x y) /
            twoScaleProfile (κ₁ / β₁) (κ₂ / β₂) t) * M :=
  h.2.2.2.2

/-- Equivalence of `SatisfiesWeakBE` with its `eLpNorm f ∞ μ` formulation for all
`AEStronglyMeasurable` $L^\infty(\mu)$ functions. -/
theorem satisfiesWeakBE_iff_eLpNorm :
    SatisfiesWeakBE μ p β₁ β₂ κ₁ κ₂ ↔
      0 < β₁ ∧ 0 < β₂ ∧ 0 < κ₁ ∧ 0 < κ₂ ∧
        ∃ C > 0, ∀ f : X → ℝ, AEStronglyMeasurable f μ → eLpNorm f ∞ μ ≠ ⊤ →
          ∀ {t : ℝ}, 0 < t → ∀ x y : X,
            |heatKernelOp p μ t f x - heatKernelOp p μ t f y| ≤
              C * (twoScaleProfile κ₁ κ₂ (dist x y) /
                twoScaleProfile (κ₁ / β₁) (κ₂ / β₂) t) * (eLpNorm f ∞ μ).toReal := by
  constructor
  · intro h
    obtain ⟨C, hC, hbd⟩ := h.exists_const
    refine ⟨h.beta_one_pos, h.beta_two_pos, h.kappa_one_pos, h.kappa_two_pos, C, hC, ?_⟩
    intro f hf htop t ht x y
    let g : X → ℝ := hf.mk f
    have hg_meas : Measurable g := hf.stronglyMeasurable_mk.measurable
    have hfg : f =ᵐ[μ] g := hf.ae_eq_mk
    have hbound_f : ∀ᵐ z ∂μ, |f z| ≤ (eLpNorm f ∞ μ).toReal := by
      have h_ess := eNorm_ae_le_eLpNormEssSup f μ
      rw [← eLpNorm_exponent_top hf] at h_ess
      filter_upwards [h_ess] with z hz
      simpa only [Real.norm_eq_abs, toReal_eNorm] using ENNReal.toReal_mono htop hz
    have hbound_g : ∀ᵐ z ∂μ, |g z| ≤ (eLpNorm f ∞ μ).toReal := by
      filter_upwards [hfg, hbound_f] with z h1 h2
      rwa [← h1]
    have hop_x : heatKernelOp p μ t f x = heatKernelOp p μ t g x :=
      integral_congr_ae (hfg.mono fun z hz ↦ by simp [hz])
    have hop_y : heatKernelOp p μ t f y = heatKernelOp p μ t g y :=
      integral_congr_ae (hfg.mono fun z hz ↦ by simp [hz])
    rw [hop_x, hop_y]
    exact hbd g hg_meas (eLpNorm f ∞ μ).toReal ENNReal.toReal_nonneg hbound_g ht x y
  · rintro ⟨hβ₁, hβ₂, hκ₁, hκ₂, C, hC, hbd⟩
    refine ⟨hβ₁, hβ₂, hκ₁, hκ₂, C, hC, ?_⟩
    intro f hf M hM0 hM t ht x y
    have htop : eLpNorm f ∞ μ ≠ ⊤ := by
      have hle : eLpNorm f ∞ μ ≤ ENNReal.ofReal M := by
        rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
        refine eLpNormEssSup_le_of_ae_bound ?_
        filter_upwards [hM] with z hz
        simpa only [Real.norm_eq_abs] using hz
      exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
    have htoReal_le : (eLpNorm f ∞ μ).toReal ≤ M := by
      have hle : eLpNorm f ∞ μ ≤ ENNReal.ofReal M := by
        rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
        refine eLpNormEssSup_le_of_ae_bound ?_
        filter_upwards [hM] with z hz
        simpa only [Real.norm_eq_abs] using hz
      exact ENNReal.toReal_le_of_le_ofReal hM0 hle
    have hfac_nn : 0 ≤ C * (twoScaleProfile κ₁ κ₂ (dist x y) /
        twoScaleProfile (κ₁ / β₁) (κ₂ / β₂) t) := by
      refine mul_nonneg hC.le (div_nonneg (twoScaleProfile_nonneg _ _ _)
        (twoScaleProfile_nonneg _ _ _))
    exact (hbd f hf.aestronglyMeasurable htop ht x y).trans
      (mul_le_mul_of_nonneg_left htoReal_le hfac_nn)

/-- Direct $L^\infty$ bound extraction from `SatisfiesWeakBE` via `eLpNorm f ∞ μ`. -/
theorem abs_sub_le_of_memLp_top (h : SatisfiesWeakBE μ p β₁ β₂ κ₁ κ₂) :
    ∃ C > 0, ∀ f : X → ℝ, MemLp f ∞ μ → ∀ {t : ℝ}, 0 < t → ∀ x y : X,
      |heatKernelOp p μ t f x - heatKernelOp p μ t f y| ≤
        C * (twoScaleProfile κ₁ κ₂ (dist x y) /
          twoScaleProfile (κ₁ / β₁) (κ₂ / β₂) t) * (eLpNorm f ∞ μ).toReal := by
  obtain ⟨_, _, _, _, C, hC, hbd⟩ := satisfiesWeakBE_iff_eLpNorm.mp h
  exact ⟨C, hC, fun f hf t ht x y ↦ hbd f hf.aestronglyMeasurable hf.eLpNorm_ne_top ht x y⟩

/-- Specialization of `SatisfiesWeakBE` to indicator functions of measurable sets. -/
theorem abs_sub_le_indicator (h : SatisfiesWeakBE μ p β₁ β₂ κ₁ κ₂) :
    ∃ C > 0, ∀ {A : Set X}, MeasurableSet A → ∀ {t : ℝ}, 0 < t → ∀ x y : X,
      |heatKernelOp p μ t (A.indicator (fun _ ↦ 1)) x -
        heatKernelOp p μ t (A.indicator (fun _ ↦ 1)) y| ≤
        C * (twoScaleProfile κ₁ κ₂ (dist x y) /
          twoScaleProfile (κ₁ / β₁) (κ₂ / β₂) t) := by
  obtain ⟨C, hC, hbd⟩ := h.exists_const
  refine ⟨C, hC, fun {A} hA {t} ht x y ↦ ?_⟩
  have hind_meas : Measurable (A.indicator (fun _ : X ↦ (1 : ℝ))) :=
    measurable_const.indicator hA
  have hind_bd : ∀ᵐ z ∂μ, |A.indicator (fun _ : X ↦ (1 : ℝ)) z| ≤ 1 :=
    ae_of_all _ fun z ↦ by
      by_cases hz : z ∈ A <;> simp [hz]
  simpa only [mul_one] using hbd _ hind_meas 1 zero_le_one hind_bd ht x y

end SatisfiesWeakBE

end SubGaussianAndWeakBE

end ProbabilityTheory

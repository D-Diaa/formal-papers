/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Tsallis Deformed Logarithm, Deformed Exponential, and Scalar Variational Calculus

Deformed logarithm $\ln_r(v)$, deformed exponential $\exp_r(v)$, and scalar Tsallis divergence
generator $g_r(t) = t \ln_r(t)$ across real orders $r \in \mathbb{R}$, together with their
inversion laws, deformed multiplication rule, monotonicity, continuity and sharpness of $r \ge 1$
for global continuity/monotonicity of $\exp_r$, Borel measurability, Shannon limits as $r \to 1$,
and the scalar Gibbs supporting-line and Karush–Kuhn–Tucker optimality inequalities across both
regimes $r > 1$ and $0 < r < 1$.

## Main definitions

- `PaperLib.InformationTheory.tsallisLog`: Tsallis deformed logarithm $\ln_r(v)$.
- `PaperLib.InformationTheory.tsallisExp`: Tsallis deformed exponential $\exp_r(v)$.
- `PaperLib.InformationTheory.tsallisGen`: scalar Tsallis divergence generator
  $g_r(t) = t \ln_r(t)$.

## Main results

- `PaperLib.InformationTheory.tsallisLog_def`, `PaperLib.InformationTheory.tsallisLog_one`,
  `PaperLib.InformationTheory.tsallisLog_of_ne_one`,
  `PaperLib.InformationTheory.tsallisLog_one_right`, `PaperLib.InformationTheory.tsallisLog_two`.
- `PaperLib.InformationTheory.tsallisExp_def`, `PaperLib.InformationTheory.tsallisExp_one`,
  `PaperLib.InformationTheory.tsallisExp_of_ne_one`, `PaperLib.InformationTheory.tsallisExp_zero`,
  `PaperLib.InformationTheory.tsallisExp_nonneg`,
  `PaperLib.InformationTheory.tsallisExp_pos_of_pos`,
  `PaperLib.InformationTheory.tsallisExp_pos_iff_of_ne_one`,
  `PaperLib.InformationTheory.tsallisExp_eq_zero_of_nonpos`,
  `PaperLib.InformationTheory.tsallisExp_two`.
- `PaperLib.InformationTheory.tsallisGen_def`, `PaperLib.InformationTheory.tsallisGen_zero`,
  `PaperLib.InformationTheory.tsallisGen_one_right`, `PaperLib.InformationTheory.tsallisGen_one`,
  `PaperLib.InformationTheory.tsallisGen_of_ne_one`.
- `PaperLib.InformationTheory.one_add_sub_one_mul_tsallisLog`,
  `PaperLib.InformationTheory.tsallisExp_tsallisLog`,
  `PaperLib.InformationTheory.tsallisLog_tsallisExp`, `PaperLib.InformationTheory.tsallisLog_mul`,
  `PaperLib.InformationTheory.strictMonoOn_tsallisLog`,
  `PaperLib.InformationTheory.strictMonoOn_tsallisExp`,
  `PaperLib.InformationTheory.monotone_tsallisExp`,
  `PaperLib.InformationTheory.continuous_tsallisExp`,
  `PaperLib.InformationTheory.continuousOn_tsallisExp`,
  `PaperLib.InformationTheory.measurable_tsallisLog`,
  `PaperLib.InformationTheory.measurable_tsallisExp`,
  `PaperLib.InformationTheory.tendsto_tsallisLog_one`,
  `PaperLib.InformationTheory.tendsto_tsallisExp_one`.
- `PaperLib.InformationTheory.tsallisGen_sub_sub_one_nonneg`,
  `PaperLib.InformationTheory.tsallisGen_sub_sub_one_eq_zero_iff`,
  `PaperLib.InformationTheory.tsallis_scalar_kkt_of_one_lt`,
  `PaperLib.InformationTheory.tsallis_scalar_kkt_eq_iff_of_one_lt`,
  `PaperLib.InformationTheory.tsallis_scalar_kkt_of_lt_one`,
  `PaperLib.InformationTheory.tsallis_scalar_kkt_eq_iff_of_lt_one`,
  `PaperLib.InformationTheory.rpow_max_mul_sub_eq_mul_tsallisExp`,
  `PaperLib.InformationTheory.rpow_max_sub_eq_mul_tsallisExp`,
  `PaperLib.InformationTheory.rpow_sub_eq_mul_tsallisExp_of_lt_one`,
  `PaperLib.InformationTheory.not_continuous_tsallisExp_of_lt_one`,
  `PaperLib.InformationTheory.not_continuous_tsallisExp_half`,
  `PaperLib.InformationTheory.not_monotone_tsallisExp_of_lt_one`,
  `PaperLib.InformationTheory.not_monotone_tsallisExp_half`.

## References

- Constantino Tsallis, "Possible generalization of Boltzmann-Gibbs statistics",
  *Journal of Statistical Physics* **52** (1988), 479–487, `doi:10.1007/bf01016429`.
- Shigeru Furuichi, Kenjiro Yanagi, and Ken Kuriyama, "Fundamental properties of Tsallis
  relative entropy", *Journal of Mathematical Physics* **45** (2004), 4868–4877,
  `doi:10.1063/1.1805729`.
- Shun-ichi Amari, *Information Geometry and Its Applications*, Springer, Tokyo, 2016,
  `doi:10.1007/978-4-431-55978-8`.
- Stephen P. Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press,
  2004, `doi:10.1017/cbo9780511804441`, ISBN `978-0-521-83378-3`.
-/

public section

noncomputable section

open scoped Topology
open Filter Set

namespace PaperLib.InformationTheory

/-! ### 1. Deformed logarithm, deformed exponential, and scalar Tsallis generator -/

section Definitions

/-- The Tsallis deformed logarithm $\ln_r(v)$ of order $r \in \mathbb{R}$, equal to $\log v$ at
$r = 1$ and $(v^{r - 1} - 1) / (r - 1)$ for $r \ne 1$. -/
def tsallisLog (r v : ℝ) : ℝ :=
  if r = 1 then Real.log v else (v ^ (r - 1) - 1) / (r - 1)

/-- Definitional unfolding of `PaperLib.InformationTheory.tsallisLog`. -/
theorem tsallisLog_def (r v : ℝ) :
    tsallisLog r v = if r = 1 then Real.log v else (v ^ (r - 1) - 1) / (r - 1) := by rfl

@[simp, grind =]
theorem tsallisLog_one (v : ℝ) : tsallisLog 1 v = Real.log v := by
  simp [tsallisLog_def]

@[simp, grind =]
theorem tsallisLog_of_ne_one {r : ℝ} (hr : r ≠ 1) (v : ℝ) :
    tsallisLog r v = (v ^ (r - 1) - 1) / (r - 1) := by
  simp [tsallisLog_def, hr]

@[simp, grind =]
theorem tsallisLog_one_right (r : ℝ) : tsallisLog r 1 = 0 := by
  by_cases hr : r = 1 <;> simp [hr]

/-- The Tsallis deformed exponential $\exp_r(v)$ of order $r \in \mathbb{R}$, equal to $\exp(v)$
at $r = 1$ and $(\max(0, 1 + (r - 1) v))^{1 / (r - 1)}$ for $r \ne 1$. -/
def tsallisExp (r v : ℝ) : ℝ :=
  if r = 1 then Real.exp v else (max 0 (1 + (r - 1) * v)) ^ (1 / (r - 1))

/-- Definitional unfolding of `PaperLib.InformationTheory.tsallisExp`. -/
theorem tsallisExp_def (r v : ℝ) :
    tsallisExp r v = if r = 1 then Real.exp v else (max 0 (1 + (r - 1) * v)) ^ (1 / (r - 1)) := by
  rfl

@[simp, grind =]
theorem tsallisExp_one (v : ℝ) : tsallisExp 1 v = Real.exp v := by
  simp [tsallisExp_def]

@[simp, grind =]
theorem tsallisExp_of_ne_one {r : ℝ} (hr : r ≠ 1) (v : ℝ) :
    tsallisExp r v = (max 0 (1 + (r - 1) * v)) ^ (1 / (r - 1)) := by
  simp [tsallisExp_def, hr]

@[simp, grind =]
theorem tsallisExp_zero (r : ℝ) : tsallisExp r 0 = 1 := by
  by_cases hr : r = 1 <;> simp [hr]

/-- The Tsallis deformed exponential is everywhere nonnegative. -/
theorem tsallisExp_nonneg (r v : ℝ) : 0 ≤ tsallisExp r v := by
  by_cases hr : r = 1
  · simp [hr, Real.exp_nonneg]
  · rw [tsallisExp_of_ne_one hr]
    exact Real.rpow_nonneg (le_max_left _ _) _

/-- Whenever $1 + (r - 1) v > 0$, the Tsallis deformed exponential $\exp_r(v)$ is strictly
positive. -/
theorem tsallisExp_pos_of_pos {r v : ℝ} (h : 0 < 1 + (r - 1) * v) : 0 < tsallisExp r v := by
  by_cases hr : r = 1
  · simp [hr, Real.exp_pos]
  · rw [tsallisExp_of_ne_one hr, max_eq_right h.le]
    exact Real.rpow_pos_of_pos h _

/-- Outside the open support $\{v \mid 1 + (r - 1) v > 0\}$ for $r \ne 1$, the Tsallis deformed
exponential vanishes. -/
theorem tsallisExp_eq_zero_of_nonpos {r v : ℝ} (hr : r ≠ 1) (h : 1 + (r - 1) * v ≤ 0) :
    tsallisExp r v = 0 := by
  rw [tsallisExp_of_ne_one hr, max_eq_left h,
    Real.zero_rpow (one_div_ne_zero (sub_ne_zero.mpr hr))]

/-- For $r \ne 1$, $\exp_r(v) > 0$ holds if and only if $1 + (r - 1) v > 0$. -/
theorem tsallisExp_pos_iff_of_ne_one {r v : ℝ} (hr : r ≠ 1) :
    0 < tsallisExp r v ↔ 0 < 1 + (r - 1) * v :=
  ⟨fun hpos ↦ lt_of_not_ge fun hle ↦ (ne_of_gt hpos) (tsallisExp_eq_zero_of_nonpos hr hle),
    tsallisExp_pos_of_pos⟩

/-- The scalar Tsallis divergence generator $g_r(t) = t \ln_r(t)$. -/
def tsallisGen (r t : ℝ) : ℝ :=
  t * tsallisLog r t

/-- Definitional unfolding of `PaperLib.InformationTheory.tsallisGen`. -/
theorem tsallisGen_def (r t : ℝ) : tsallisGen r t = t * tsallisLog r t := by rfl

@[simp, grind =]
theorem tsallisGen_zero (r : ℝ) : tsallisGen r 0 = 0 := by
  simp [tsallisGen_def]

@[simp, grind =]
theorem tsallisGen_one_right (r : ℝ) : tsallisGen r 1 = 0 := by
  simp [tsallisGen_def]

@[simp, grind =]
theorem tsallisGen_one (t : ℝ) : tsallisGen 1 t = t * Real.log t := by
  simp [tsallisGen_def]

/-- For $r > 0$ with $r \ne 1$ and $t \ge 0$, the scalar Tsallis generator equals
$(t^r - t) / (r - 1)$. -/
theorem tsallisGen_of_ne_one {r t : ℝ} (hr₀ : 0 < r) (hr : r ≠ 1) (ht : 0 ≤ t) :
    tsallisGen r t = (t ^ r - t) / (r - 1) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow hr₀.ne']
  · rw [tsallisGen_def, tsallisLog_of_ne_one hr, mul_div_assoc', mul_sub, mul_one]
    congr 2
    rw [mul_comm t (t ^ (r - 1)), ← Real.rpow_add_one ht_pos.ne', sub_add_cancel]

end Definitions

/-! ### 2. Algebraic laws, regularity, and Shannon ($r \to 1$) limits -/

section Calculus

/-- Affine-power identity $1 + (r - 1) \ln_r(v) = v^{r - 1}$ for $r \ne 1$. -/
theorem one_add_sub_one_mul_tsallisLog {r v : ℝ} (hr : r ≠ 1) :
    1 + (r - 1) * tsallisLog r v = v ^ (r - 1) := by
  rw [tsallisLog_of_ne_one hr, mul_div_cancel₀ _ (sub_ne_zero.mpr hr)]
  ring

/-- Right-inverse identity $\exp_r(\ln_r(v)) = v$ for $v > 0$. -/
theorem tsallisExp_tsallisLog {r v : ℝ} (hv : 0 < v) :
    tsallisExp r (tsallisLog r v) = v := by
  by_cases hr : r = 1
  · simp [hr, Real.exp_log hv]
  · rw [tsallisExp_of_ne_one hr, one_add_sub_one_mul_tsallisLog hr,
      max_eq_right (Real.rpow_nonneg hv.le _), ← Real.rpow_mul hv.le,
      mul_one_div_cancel (sub_ne_zero.mpr hr), Real.rpow_one]

/-- Left-inverse identity $\ln_r(\exp_r(v)) = v$ whenever $r = 1$ or $1 + (r - 1) v > 0$. -/
theorem tsallisLog_tsallisExp {r v : ℝ} (h : r = 1 ∨ 0 < 1 + (r - 1) * v) :
    tsallisLog r (tsallisExp r v) = v := by
  rcases eq_or_ne r 1 with rfl | hr
  · simp
  · have hpos : 0 < 1 + (r - 1) * v := h.resolve_left hr
    have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr
    rw [tsallisLog_of_ne_one hr, tsallisExp_of_ne_one hr, max_eq_right hpos.le,
      ← Real.rpow_mul hpos.le, one_div_mul_cancel hne, Real.rpow_one,
      add_sub_cancel_left, mul_div_cancel_left₀ _ hne]

/-- Non-additive product law $\ln_r(u v) = \ln_r(u) + \ln_r(v) + (r - 1) \ln_r(u) \ln_r(v)$ for
$u, v > 0$. -/
theorem tsallisLog_mul {r u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    tsallisLog r (u * v) =
      tsallisLog r u + tsallisLog r v + (r - 1) * tsallisLog r u * tsallisLog r v := by
  by_cases hr : r = 1
  · simp [hr, Real.log_mul hu.ne' hv.ne']
  · have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr
    rw [tsallisLog_of_ne_one hr, tsallisLog_of_ne_one hr, tsallisLog_of_ne_one hr,
      Real.mul_rpow hu.le hv.le]
    field_simp
    ring

/-- For every real order $r \in \mathbb{R}$, $\ln_r$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_tsallisLog (r : ℝ) : StrictMonoOn (tsallisLog r) (Set.Ioi 0) := by
  intro u hu v _ huv
  rcases lt_trichotomy r 1 with hr | rfl | hr
  · have hneg : r - 1 < 0 := sub_neg.mpr hr
    rw [tsallisLog_of_ne_one hr.ne, tsallisLog_of_ne_one hr.ne, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_neg_right
      (sub_lt_sub_right (Real.rpow_lt_rpow_of_neg hu huv hneg) 1) (inv_lt_zero.mpr hneg)
  · simpa using Real.log_lt_log hu huv
  · have hpos : 0 < r - 1 := sub_pos.mpr hr
    rw [tsallisLog_of_ne_one hr.ne', tsallisLog_of_ne_one hr.ne']
    exact div_lt_div_of_pos_right (sub_lt_sub_right (Real.rpow_lt_rpow hu.le huv hpos) 1) hpos

/-- For every real order $r \in \mathbb{R}$, $\exp_r$ is strictly increasing on its open positive
domain $\{v \mid 1 + (r - 1) v > 0\}$. -/
theorem strictMonoOn_tsallisExp (r : ℝ) :
    StrictMonoOn (tsallisExp r) {v | 0 < 1 + (r - 1) * v} := by
  intro u hu v hv huv
  rcases lt_trichotomy r 1 with hr | rfl | hr
  · have hneg : r - 1 < 0 := sub_neg.mpr hr
    rw [tsallisExp_of_ne_one hr.ne, tsallisExp_of_ne_one hr.ne,
      max_eq_right (le_of_lt hu), max_eq_right (le_of_lt hv)]
    refine Real.rpow_lt_rpow_of_neg hv ?_ (one_div_neg.mpr hneg)
    linarith [mul_lt_mul_of_neg_left huv hneg]
  · simpa using Real.exp_lt_exp.mpr huv
  · have hpos : 0 < r - 1 := sub_pos.mpr hr
    rw [tsallisExp_of_ne_one hr.ne', tsallisExp_of_ne_one hr.ne',
      max_eq_right (le_of_lt hu), max_eq_right (le_of_lt hv)]
    refine Real.rpow_lt_rpow (le_of_lt hu) ?_ (one_div_pos.mpr hpos)
    linarith [mul_lt_mul_of_pos_left huv hpos]

/-- For $r \ge 1$, the Tsallis deformed exponential $\exp_r$ is globally monotone on
$\mathbb{R}$. -/
theorem monotone_tsallisExp {r : ℝ} (hr : 1 ≤ r) : Monotone (tsallisExp r) := by
  intro u v huv
  rcases eq_or_lt_of_le hr with rfl | hr_gt
  · simpa using Real.exp_monotone huv
  · have hpos : 0 < r - 1 := sub_pos.mpr hr_gt
    rw [tsallisExp_of_ne_one hr_gt.ne', tsallisExp_of_ne_one hr_gt.ne']
    refine Real.rpow_le_rpow (le_max_left _ _) (max_le_max_left 0 ?_) (one_div_nonneg.mpr hpos.le)
    linarith [mul_le_mul_of_nonneg_left huv hpos.le]

/-- For $r \ge 1$, the Tsallis deformed exponential $\exp_r$ is globally continuous on
$\mathbb{R}$. -/
theorem continuous_tsallisExp {r : ℝ} (hr : 1 ≤ r) : Continuous (tsallisExp r) := by
  rcases eq_or_lt_of_le hr with rfl | hr_gt
  · rw [show tsallisExp 1 = Real.exp from funext tsallisExp_one]
    exact Real.continuous_exp
  · have hpos : 0 ≤ 1 / (r - 1) := one_div_nonneg.mpr (sub_pos.mpr hr_gt).le
    rw [show tsallisExp r = fun v ↦ (max 0 (1 + (r - 1) * v)) ^ (1 / (r - 1)) from
      funext (tsallisExp_of_ne_one hr_gt.ne')]
    exact (continuous_const.max
      (continuous_const.add (continuous_const.mul continuous_id))).rpow_const fun _ ↦ Or.inr hpos

/-- For every $r \in \mathbb{R}$, $\exp_r$ is continuous on $\{v \mid 1 + (r - 1) v > 0\}$. -/
theorem continuousOn_tsallisExp (r : ℝ) :
    ContinuousOn (tsallisExp r) {v | 0 < 1 + (r - 1) * v} := by
  by_cases hr : r = 1
  · rw [hr, show tsallisExp 1 = Real.exp from funext tsallisExp_one]
    exact Real.continuous_exp.continuousOn
  · rw [show tsallisExp r = fun v ↦ (max 0 (1 + (r - 1) * v)) ^ (1 / (r - 1)) from
      funext (tsallisExp_of_ne_one hr)]
    refine ContinuousOn.rpow_const
      (continuous_const.max
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
      fun v hv ↦ Or.inl ?_
    exact ne_of_gt (lt_of_lt_of_le hv (le_max_right _ _))

/-- For every $r \in \mathbb{R}$, $\ln_r$ is Borel measurable. -/
@[fun_prop]
theorem measurable_tsallisLog (r : ℝ) : Measurable (tsallisLog r) := by
  by_cases hr : r = 1
  · rw [hr, show tsallisLog 1 = Real.log from funext tsallisLog_one]
    exact Real.measurable_log
  · rw [show tsallisLog r = fun v ↦ (v ^ (r - 1) - 1) / (r - 1) from
      funext (tsallisLog_of_ne_one hr)]
    exact ((measurable_id.pow_const (r - 1)).sub measurable_const).div_const (r - 1)

/-- For every $r \in \mathbb{R}$, $\exp_r$ is Borel measurable. -/
@[fun_prop]
theorem measurable_tsallisExp (r : ℝ) : Measurable (tsallisExp r) := by
  by_cases hr : r = 1
  · rw [hr, show tsallisExp 1 = Real.exp from funext tsallisExp_one]
    exact Real.measurable_exp
  · rw [show tsallisExp r = fun v ↦ (max 0 (1 + (r - 1) * v)) ^ (1 / (r - 1)) from
      funext (tsallisExp_of_ne_one hr)]
    exact (continuous_const.max
      (continuous_const.add (continuous_const.mul continuous_id))).measurable.pow_const
      (1 / (r - 1))

/-- Pointwise convergence $\lim_{r \to 1} \ln_r(v) = \log v$ for $v > 0$. -/
theorem tendsto_tsallisLog_one {v : ℝ} (hv : 0 < v) :
    Filter.Tendsto (fun r ↦ tsallisLog r v) (nhds 1) (nhds (Real.log v)) := by
  let g : ℝ → ℝ := fun r ↦ r - 1
  have hd₀ : HasDerivAt (fun s : ℝ ↦ v ^ s) (Real.log v) (g 1) := by
    simpa [g] using (Real.hasStrictDerivAt_const_rpow hv 0).hasDerivAt
  have hd := hd₀.comp (1 : ℝ) ((hasDerivAt_id' (1 : ℝ)).sub_const 1)
  rw [mul_one] at hd
  have hwithin : ContinuousWithinAt (fun r ↦ tsallisLog r v) {1}ᶜ 1 := by
    rw [ContinuousWithinAt, tsallisLog_one]
    refine hd.tendsto_slope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [tsallisLog_of_ne_one hr, slope_def_field]
    simp [g, div_eq_inv_mul]
  simpa [ContinuousAt, tsallisLog_one] using continuousWithinAt_compl_self.mp hwithin

/-- Pointwise convergence $\lim_{r \to 1} \exp_r(v) = \exp(v)$ for every $v \in \mathbb{R}$. -/
theorem tendsto_tsallisExp_one (v : ℝ) :
    Filter.Tendsto (fun r ↦ tsallisExp r v) (nhds 1) (nhds (Real.exp v)) := by
  have haff : HasDerivAt (fun r : ℝ ↦ 1 + (r - 1) * v) v 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).mul_const v).const_add 1
  have hg : HasDerivAt (fun r : ℝ ↦ Real.log (1 + (r - 1) * v)) v 1 := by
    simpa using haff.log (by norm_num)
  have hpos_ev : ∀ᶠ r : ℝ in 𝓝 1, 0 < 1 + (r - 1) * v :=
    haff.continuousAt.eventually (lt_mem_nhds (by norm_num))
  have hwithin : ContinuousWithinAt (fun r ↦ tsallisExp r v) {1}ᶜ 1 := by
    rw [ContinuousWithinAt, tsallisExp_one]
    refine ((Real.continuous_exp.tendsto v).comp hg.tendsto_slope).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hpos_ev] with r hr hpos
    simp only [Function.comp_apply, slope_def_field, sub_self, zero_mul, add_zero, Real.log_one,
      sub_zero]
    rw [tsallisExp_of_ne_one hr, max_eq_right hpos.le, Real.rpow_def_of_pos hpos]
    ring_nf
  simpa [ContinuousAt, tsallisExp_one] using continuousWithinAt_compl_self.mp hwithin

end Calculus

/-! ### 3. Scalar Gibbs inequality, KKT variational optimality, and sharpness benchmarks -/

section VariationalKKT

private lemma hasDerivAt_tsallisGen_sub_sub_one {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    HasDerivAt (fun u ↦ tsallisGen r u - (u - 1)) (r * tsallisLog r x) x := by
  by_cases hr1 : r = 1
  · subst hr1
    have hd : HasDerivAt (fun u : ℝ ↦ u * Real.log u - (u - 1))
        ((1 * Real.log x + x * x⁻¹) - 1) x :=
      ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hx.ne')).fun_sub
        ((hasDerivAt_id' x).sub_const 1)
    have heq : (1 * Real.log x + x * x⁻¹) - 1 = (1 : ℝ) * tsallisLog 1 x := by
      rw [tsallisLog_one, mul_inv_cancel₀ hx.ne']
      ring
    rw [heq] at hd
    simpa only [tsallisGen_one] using hd
  · have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
    have hd : HasDerivAt (fun u : ℝ ↦ (u ^ r - u) / (r - 1) - (u - 1))
        ((r * x ^ (r - 1) - 1) / (r - 1) - 1) x :=
      (((Real.hasDerivAt_rpow_const (p := r) (Or.inl hx.ne')).fun_sub
        (hasDerivAt_id' x)).div_const (r - 1)).fun_sub ((hasDerivAt_id' x).sub_const 1)
    have heq : (r * x ^ (r - 1) - 1) / (r - 1) - 1 = r * tsallisLog r x := by
      rw [tsallisLog_of_ne_one hr1]
      field_simp
      ring
    rw [heq] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with u hu
    rw [tsallisGen_of_ne_one hr hr1 (le_of_lt hu)]

private lemma tsallisGen_sub_sub_one_pos_of_ne_one {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (hne : t ≠ 1) : 0 < tsallisGen r t - (t - 1) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · set f : ℝ → ℝ := fun u ↦ tsallisGen r u - (u - 1)
    have hf1 : f 1 = 0 := by simp [f]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcont : ContinuousOn f (Set.Icc t 1) := fun u hu ↦
        (hasDerivAt_tsallisGen_sub_sub_one hr
          (lt_of_lt_of_le ht_pos hu.1)).continuousAt.continuousWithinAt
      have hdiff : ∀ u ∈ Set.Ioo t 1, HasDerivAt f (r * tsallisLog r u) u := fun u hu ↦
        hasDerivAt_tsallisGen_sub_sub_one hr (lt_trans ht_pos hu.1)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont hdiff
      have hc_pos : 0 < c := lt_trans ht_pos hc.1
      have hlog_neg : tsallisLog r c < 0 := by
        simpa using strictMonoOn_tsallisLog r hc_pos zero_lt_one hc.2
      have hft : f t = (1 - t) * (r * (-tsallisLog r c)) := by
        have h1 : 1 - t ≠ 0 := sub_ne_zero.mpr hlt.ne'
        rw [hf1, zero_sub, eq_div_iff h1] at hslope
        linarith
      change 0 < f t
      rw [hft]
      exact mul_pos (sub_pos.mpr hlt) (mul_pos hr (neg_pos.mpr hlog_neg))
    · have hcont : ContinuousOn f (Set.Icc 1 t) := fun u hu ↦
        (hasDerivAt_tsallisGen_sub_sub_one hr
          (lt_of_lt_of_le zero_lt_one hu.1)).continuousAt.continuousWithinAt
      have hdiff : ∀ u ∈ Set.Ioo 1 t, HasDerivAt f (r * tsallisLog r u) u := fun u hu ↦
        hasDerivAt_tsallisGen_sub_sub_one hr (lt_trans zero_lt_one hu.1)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hgt hcont hdiff
      have hc_pos : 0 < c := lt_trans zero_lt_one hc.1
      have hlog_pos : 0 < tsallisLog r c := by
        simpa using strictMonoOn_tsallisLog r zero_lt_one hc_pos hc.1
      have hft : f t = (t - 1) * (r * tsallisLog r c) := by
        have h1 : t - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
        rw [hf1, sub_zero, eq_div_iff h1] at hslope
        linarith
      change 0 < f t
      rw [hft]
      exact mul_pos (sub_pos.mpr hgt) (mul_pos hr hlog_pos)

/-- **Scalar Gibbs supporting-line inequality**: for $r > 0$ and $t \ge 0$,
$g_r(t) - (t - 1) \ge 0$. -/
theorem tsallisGen_sub_sub_one_nonneg {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    0 ≤ tsallisGen r t - (t - 1) := by
  by_cases h : t = 1
  · simp [h]
  · exact (tsallisGen_sub_sub_one_pos_of_ne_one hr ht h).le

/-- Equality holds in the scalar Gibbs supporting-line inequality $g_r(t) - (t - 1) \ge 0$
($r > 0$, $t \ge 0$) if and only if $t = 1$. -/
theorem tsallisGen_sub_sub_one_eq_zero_iff {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    tsallisGen r t - (t - 1) = 0 ↔ t = 1 :=
  ⟨fun h ↦ by_contra fun hne ↦ (tsallisGen_sub_sub_one_pos_of_ne_one hr ht hne).ne' h,
    fun h ↦ by simp [h]⟩

private lemma kkt_diff_eq_s_rpow_mul_tsallisGen {r α s t : ℝ} (hr₀ : 0 < r) (hr : r ≠ 1)
    (hs : 0 < s) (hs_pow : s ^ (r - 1) = (r - 1) / r * α) (ht : 0 ≤ t) :
    ((t ^ r - 1) / (r - 1) - α * t) - ((s ^ r - 1) / (r - 1) - α * s) =
      s ^ r * (tsallisGen r (t / s) - (t / s - 1)) := by
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hr_ne : r ≠ 0 := hr₀.ne'
  set w : ℝ := t / s
  have hw : 0 ≤ w := div_nonneg ht hs.le
  have ht_eq : t = s * w := (mul_div_cancel₀ t hs.ne').symm
  have htr : t ^ r = s ^ r * w ^ r := by rw [ht_eq, Real.mul_rpow hs.le hw]
  have hα : α = r / (r - 1) * s ^ (r - 1) := by
    rw [hs_pow]
    field_simp
  have hsr : s ^ (r - 1) * s = s ^ r := by
    rw [← Real.rpow_add_one hs.ne', sub_add_cancel]
  have hαs : α * s = r / (r - 1) * s ^ r := by rw [hα, mul_assoc, hsr]
  have hαt : α * t = r / (r - 1) * s ^ r * w := by rw [ht_eq, ← mul_assoc, hαs]
  rw [htr, hαt, hαs, tsallisGen_of_ne_one hr₀ hr hw]
  field_simp
  ring

/-- **Scalar KKT optimality for $r > 1$**: for $r > 1$, real scalars $\rho, J_0, \nu$, and
$s = ((r - 1) / r \cdot \max(0, \nu - J_0 / \rho))^{1 / (r - 1)} \ge 0$, every $t \ge 0$ satisfies
$\frac{J_0}{\rho} s + \frac{s^r - 1}{r - 1} - \nu s \le
\frac{J_0}{\rho} t + \frac{t^r - 1}{r - 1} - \nu t$. -/
theorem tsallis_scalar_kkt_of_one_lt {r : ℝ} (hr : 1 < r) (ρ J₀ ν : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let s := ((r - 1) / r * max 0 (ν - J₀ / ρ)) ^ (1 / (r - 1))
    J₀ / ρ * s + (s ^ r - 1) / (r - 1) - ν * s ≤
      J₀ / ρ * t + (t ^ r - 1) / (r - 1) - ν * t := by
  intro s
  have hr₀ : 0 < r := lt_trans zero_lt_one hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  rcases le_or_gt (ν - J₀ / ρ) 0 with hle | hpos
  · have hs0 : s = 0 := by
      change ((r - 1) / r * max 0 (ν - J₀ / ρ)) ^ (1 / (r - 1)) = 0
      rw [max_eq_left hle, mul_zero, Real.zero_rpow (one_div_ne_zero hr1.ne')]
    rw [hs0, Real.zero_rpow hr₀.ne']
    have hlin : 0 ≤ (J₀ / ρ - ν) * t := mul_nonneg (by linarith) ht
    have hpow : 0 ≤ t ^ r / (r - 1) := div_nonneg (Real.rpow_nonneg ht r) hr1.le
    have hdiff : (J₀ / ρ * t + (t ^ r - 1) / (r - 1) - ν * t) -
        (J₀ / ρ * 0 + (0 - 1) / (r - 1) - ν * 0) = (J₀ / ρ - ν) * t + t ^ r / (r - 1) := by ring
    linarith
  · have hu : 0 < (r - 1) / r * (ν - J₀ / ρ) := mul_pos (div_pos hr1 hr₀) hpos
    have hs_eq : s = ((r - 1) / r * (ν - J₀ / ρ)) ^ (1 / (r - 1)) := by
      simp [s, max_eq_right hpos.le]
    have hs_pos : 0 < s := by rw [hs_eq]; exact Real.rpow_pos_of_pos hu _
    have hs_pow : s ^ (r - 1) = (r - 1) / r * (ν - J₀ / ρ) := by
      rw [hs_eq, ← Real.rpow_mul hu.le, one_div_mul_cancel hr1.ne', Real.rpow_one]
    have hdiff := kkt_diff_eq_s_rpow_mul_tsallisGen hr₀ hr.ne' hs_pos hs_pow ht
    have hnonneg : 0 ≤ s ^ r * (tsallisGen r (t / s) - (t / s - 1)) :=
      mul_nonneg (Real.rpow_nonneg hs_pos.le r)
        (tsallisGen_sub_sub_one_nonneg hr₀ (div_nonneg ht hs_pos.le))
    linarith

/-- **Unique scalar KKT minimizer for $r > 1$**: for $r > 1$, real scalars $\rho, J_0, \nu$,
$s = ((r - 1) / r \cdot \max(0, \nu - J_0 / \rho))^{1 / (r - 1)}$, and $t \ge 0$, equality holds
in `PaperLib.InformationTheory.tsallis_scalar_kkt_of_one_lt` if and only if $t = s$. -/
theorem tsallis_scalar_kkt_eq_iff_of_one_lt {r : ℝ} (hr : 1 < r) (ρ J₀ ν : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    (let s := ((r - 1) / r * max 0 (ν - J₀ / ρ)) ^ (1 / (r - 1))
    J₀ / ρ * s + (s ^ r - 1) / (r - 1) - ν * s =
      J₀ / ρ * t + (t ^ r - 1) / (r - 1) - ν * t) ↔
      t = ((r - 1) / r * max 0 (ν - J₀ / ρ)) ^ (1 / (r - 1)) := by
  dsimp only
  set s := ((r - 1) / r * max 0 (ν - J₀ / ρ)) ^ (1 / (r - 1))
  refine ⟨fun heq ↦ ?_, fun hts ↦ by rw [hts]⟩
  have hr₀ : 0 < r := lt_trans zero_lt_one hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  rcases le_or_gt (ν - J₀ / ρ) 0 with hle | hpos
  · have hs0 : s = 0 := by
      change ((r - 1) / r * max 0 (ν - J₀ / ρ)) ^ (1 / (r - 1)) = 0
      rw [max_eq_left hle, mul_zero, Real.zero_rpow (one_div_ne_zero hr1.ne')]
    rw [hs0] at heq ⊢
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rfl
    · rw [Real.zero_rpow hr₀.ne'] at heq
      have hlin : 0 ≤ (J₀ / ρ - ν) * t := mul_nonneg (by linarith) ht
      have hpow : 0 < t ^ r / (r - 1) := div_pos (Real.rpow_pos_of_pos ht_pos r) hr1
      have hdiff : (J₀ / ρ * t + (t ^ r - 1) / (r - 1) - ν * t) -
          (J₀ / ρ * 0 + (0 - 1) / (r - 1) - ν * 0) = (J₀ / ρ - ν) * t + t ^ r / (r - 1) := by ring
      linarith
  · have hu : 0 < (r - 1) / r * (ν - J₀ / ρ) := mul_pos (div_pos hr1 hr₀) hpos
    have hs_eq : s = ((r - 1) / r * (ν - J₀ / ρ)) ^ (1 / (r - 1)) := by
      simp [s, max_eq_right hpos.le]
    have hs_pos : 0 < s := by rw [hs_eq]; exact Real.rpow_pos_of_pos hu _
    have hs_pow : s ^ (r - 1) = (r - 1) / r * (ν - J₀ / ρ) := by
      rw [hs_eq, ← Real.rpow_mul hu.le, one_div_mul_cancel hr1.ne', Real.rpow_one]
    have hdiff := kkt_diff_eq_s_rpow_mul_tsallisGen hr₀ hr.ne' hs_pos hs_pow ht
    have hzero : s ^ r * (tsallisGen r (t / s) - (t / s - 1)) = 0 := by linarith
    have hgen : tsallisGen r (t / s) - (t / s - 1) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (Real.rpow_pos_of_pos hs_pos r).ne'
    have hdiv : t / s = 1 :=
      (tsallisGen_sub_sub_one_eq_zero_iff hr₀ (div_nonneg ht hs_pos.le)).mp hgen
    exact (div_eq_one_iff_eq hs_pos.ne').mp hdiv

/-- **Scalar KKT optimality for $0 < r < 1$**: for $0 < r < 1$, real scalars $\rho, J_0, \nu$ with
$\nu < J_0 / \rho$, and $s = ((r - 1) / r \cdot (\nu - J_0 / \rho))^{1 / (r - 1)} > 0$, every
$t \ge 0$ satisfies
$\frac{J_0}{\rho} s + \frac{s^r - 1}{r - 1} - \nu s \le
\frac{J_0}{\rho} t + \frac{t^r - 1}{r - 1} - \nu t$. -/
theorem tsallis_scalar_kkt_of_lt_one {r ρ J₀ ν : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hν : ν < J₀ / ρ) {t : ℝ} (ht : 0 ≤ t) :
    let s := ((r - 1) / r * (ν - J₀ / ρ)) ^ (1 / (r - 1))
    J₀ / ρ * s + (s ^ r - 1) / (r - 1) - ν * s ≤
      J₀ / ρ * t + (t ^ r - 1) / (r - 1) - ν * t := by
  intro s
  have hr_neg : r - 1 < 0 := sub_neg.mpr hr₁
  have hu : 0 < (r - 1) / r * (ν - J₀ / ρ) :=
    mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos hr_neg hr₀) (sub_neg.mpr hν)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hu _
  have hs_pow : s ^ (r - 1) = (r - 1) / r * (ν - J₀ / ρ) := by
    rw [← Real.rpow_mul hu.le, one_div_mul_cancel hr_neg.ne, Real.rpow_one]
  have hdiff := kkt_diff_eq_s_rpow_mul_tsallisGen hr₀ hr₁.ne hs_pos hs_pow ht
  have hnonneg : 0 ≤ s ^ r * (tsallisGen r (t / s) - (t / s - 1)) :=
    mul_nonneg (Real.rpow_nonneg hs_pos.le r)
      (tsallisGen_sub_sub_one_nonneg hr₀ (div_nonneg ht hs_pos.le))
  linarith

/-- **Unique scalar KKT minimizer for $0 < r < 1$**: for $0 < r < 1$, real scalars $\rho, J_0, \nu$
with $\nu < J_0 / \rho$, $s = ((r - 1) / r \cdot (\nu - J_0 / \rho))^{1 / (r - 1)}$, and
$t \ge 0$, equality holds in `PaperLib.InformationTheory.tsallis_scalar_kkt_of_lt_one` if and
only if $t = s$. -/
theorem tsallis_scalar_kkt_eq_iff_of_lt_one {r ρ J₀ ν : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hν : ν < J₀ / ρ) {t : ℝ} (ht : 0 ≤ t) :
    (let s := ((r - 1) / r * (ν - J₀ / ρ)) ^ (1 / (r - 1))
    J₀ / ρ * s + (s ^ r - 1) / (r - 1) - ν * s =
      J₀ / ρ * t + (t ^ r - 1) / (r - 1) - ν * t) ↔
      t = ((r - 1) / r * (ν - J₀ / ρ)) ^ (1 / (r - 1)) := by
  set s := ((r - 1) / r * (ν - J₀ / ρ)) ^ (1 / (r - 1))
  refine ⟨fun heq ↦ ?_, fun hts ↦ by rw [hts]⟩
  have hr_neg : r - 1 < 0 := sub_neg.mpr hr₁
  have hu : 0 < (r - 1) / r * (ν - J₀ / ρ) :=
    mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos hr_neg hr₀) (sub_neg.mpr hν)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hu _
  have hs_pow : s ^ (r - 1) = (r - 1) / r * (ν - J₀ / ρ) := by
    rw [← Real.rpow_mul hu.le, one_div_mul_cancel hr_neg.ne, Real.rpow_one]
  have hdiff := kkt_diff_eq_s_rpow_mul_tsallisGen hr₀ hr₁.ne hs_pos hs_pow ht
  have hzero : s ^ r * (tsallisGen r (t / s) - (t / s - 1)) = 0 := by linarith
  have hgen : tsallisGen r (t / s) - (t / s - 1) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (Real.rpow_pos_of_pos hs_pos r).ne'
  have hdiv : t / s = 1 :=
    (tsallisGen_sub_sub_one_eq_zero_iff hr₀ (div_nonneg ht hs_pos.le)).mp hgen
  exact (div_eq_one_iff_eq hs_pos.ne').mp hdiv

/-- **Unified Gibbs–Tsallis exponential factorization**: for $r > 0$ with $r \ne 1$, $\rho > 0$,
and $(r - 1) \nu > 0$, the positive-part KKT profile factors through `tsallisExp`:
$(\max(0, (r - 1) / r \cdot (\nu - J_0 / \rho)))^{1 / (r - 1)} =
((r - 1) \nu / r)^{1 / (r - 1)} \exp_r(-(\nu (r - 1) \rho)^{-1} J_0)$. -/
theorem rpow_max_mul_sub_eq_mul_tsallisExp {r ρ ν J₀ : ℝ} (hr₀ : 0 < r) (hr : r ≠ 1)
    (hρ : 0 < ρ) (hν : 0 < (r - 1) * ν) :
    (max 0 ((r - 1) / r * (ν - J₀ / ρ))) ^ (1 / (r - 1)) =
      ((r - 1) * ν / r) ^ (1 / (r - 1)) * tsallisExp r (-((ν * (r - 1) * ρ)⁻¹) * J₀) := by
  have hc : 0 < (r - 1) * ν / r := div_pos hν hr₀
  have hr1_ne : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hν_ne : ν ≠ 0 := fun h0 ↦ by simp [h0] at hν
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  have halg : (r - 1) / r * (ν - J₀ / ρ) =
      ((r - 1) * ν / r) * (1 + (r - 1) * (-((ν * (r - 1) * ρ)⁻¹) * J₀)) := by
    field_simp
    ring
  have hmax : max 0 ((r - 1) / r * (ν - J₀ / ρ)) =
      ((r - 1) * ν / r) * max 0 (1 + (r - 1) * (-((ν * (r - 1) * ρ)⁻¹) * J₀)) := by
    rw [halg, mul_max_of_nonneg _ _ hc.le, mul_zero]
  rw [hmax, Real.mul_rpow hc.le (le_max_left _ _), tsallisExp_of_ne_one hr]

/-- **Gibbs–Tsallis exponential factorization for $r > 1$**: for $r > 1$, $\rho > 0$, and
$\nu > 0$, the KKT minimizer $s = ((r - 1) / r \cdot \max(0, \nu - J_0 / \rho))^{1 / (r - 1)}$
equals $((r - 1) \nu / r)^{1 / (r - 1)} \exp_r(-(\nu (r - 1) \rho)^{-1} J_0)$. -/
theorem rpow_max_sub_eq_mul_tsallisExp {r ρ ν J₀ : ℝ} (hr : 1 < r) (hρ : 0 < ρ)
    (hν : 0 < ν) :
    ((r - 1) / r * max 0 (ν - J₀ / ρ)) ^ (1 / (r - 1)) =
      ((r - 1) * ν / r) ^ (1 / (r - 1)) * tsallisExp r (-((ν * (r - 1) * ρ)⁻¹) * J₀) := by
  have hr₀ : 0 < r := lt_trans zero_lt_one hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hc : 0 ≤ (r - 1) / r := div_nonneg hr1.le hr₀.le
  rw [mul_max_of_nonneg _ _ hc, mul_zero]
  exact rpow_max_mul_sub_eq_mul_tsallisExp hr₀ hr.ne' hρ (mul_pos hr1 hν)

/-- **Gibbs–Tsallis exponential factorization for $0 < r < 1$**: for $0 < r < 1$, $\rho > 0$, and
$\nu < \min(0, J_0 / \rho)$ (i.e., $\nu < 0$ and $\nu < J_0 / \rho$), the KKT minimizer
$s = ((r - 1) / r \cdot (\nu - J_0 / \rho))^{1 / (r - 1)}$ equals
$((r - 1) \nu / r)^{1 / (r - 1)} \exp_r(-(\nu (r - 1) \rho)^{-1} J_0)$. -/
theorem rpow_sub_eq_mul_tsallisExp_of_lt_one {r ρ ν J₀ : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hρ : 0 < ρ) (hν : ν < 0) (hJ : ν < J₀ / ρ) :
    ((r - 1) / r * (ν - J₀ / ρ)) ^ (1 / (r - 1)) =
      ((r - 1) * ν / r) ^ (1 / (r - 1)) * tsallisExp r (-((ν * (r - 1) * ρ)⁻¹) * J₀) := by
  have hr_neg : r - 1 < 0 := sub_neg.mpr hr₁
  have hu : 0 < (r - 1) / r * (ν - J₀ / ρ) :=
    mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos hr_neg hr₀) (sub_neg.mpr hJ)
  rw [← max_eq_right hu.le]
  exact rpow_max_mul_sub_eq_mul_tsallisExp hr₀ hr₁.ne hρ (mul_pos_of_neg_of_neg hr_neg hν)

/-- Concrete evaluation at $r = 2$: $\ln_2(v) = v - 1$ for every $v \in \mathbb{R}$. -/
theorem tsallisLog_two (v : ℝ) : tsallisLog 2 v = v - 1 := by
  rw [tsallisLog_of_ne_one (by norm_num)]
  norm_num

/-- Concrete evaluation at $r = 2$: $\exp_2(v) = \max(0, 1 + v)$ for every $v \in \mathbb{R}$. -/
theorem tsallisExp_two (v : ℝ) : tsallisExp 2 v = max 0 (1 + v) := by
  rw [tsallisExp_of_ne_one (by norm_num)]
  norm_num

/-- **Sharpness of $r \ge 1$ for global monotonicity**: for every $r < 1$, $\exp_r$ is not
globally monotone on $\mathbb{R}$ due to its cutoff at $v_0 = 1 / (1 - r) > 0$. -/
theorem not_monotone_tsallisExp_of_lt_one {r : ℝ} (hr : r < 1) :
    ¬ Monotone (tsallisExp r) := by
  intro hmono
  set v₀ : ℝ := 1 / (1 - r)
  have hv₀ : 0 < v₀ := one_div_pos.mpr (sub_pos.mpr hr)
  have hzero : tsallisExp r v₀ = 0 := by
    refine tsallisExp_eq_zero_of_nonpos hr.ne ?_
    have h1 : 1 - r ≠ 0 := (sub_pos.mpr hr).ne'
    have heq : 1 + (r - 1) * v₀ = 0 := by
      simp only [v₀]
      field_simp
      ring
    linarith
  have hle := hmono hv₀.le
  rw [tsallisExp_zero, hzero] at hle
  linarith

/-- Concrete monotonicity sharpness witness at $r = 1 / 2$: $\exp_{1/2}$ is not globally monotone
on $\mathbb{R}$. -/
theorem not_monotone_tsallisExp_half : ¬ Monotone (tsallisExp (1 / 2)) :=
  not_monotone_tsallisExp_of_lt_one (by norm_num)

/-- **Sharpness of $r \ge 1$ for global continuity**: for every $r < 1$, $\exp_r$ is not continuous
on $\mathbb{R}$ (it blows up from the left at $v_0 = 1 / (1 - r)$ and drops to $0$ at $v_0$). -/
theorem not_continuous_tsallisExp_of_lt_one {r : ℝ} (hr : r < 1) :
    ¬ Continuous (tsallisExp r) := by
  intro hcont
  set v₀ : ℝ := 1 / (1 - r)
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  have hv₀ : 0 < v₀ := one_div_pos.mpr h1r
  have hzero : tsallisExp r v₀ = 0 := by
    refine tsallisExp_eq_zero_of_nonpos hr.ne ?_
    have h1 : 1 - r ≠ 0 := h1r.ne'
    have heq : 1 + (r - 1) * v₀ = 0 := by
      simp only [v₀]
      field_simp
      ring
    linarith
  have htend : Tendsto (tsallisExp r) (𝓝[<] v₀) (𝓝 0) := by
    have ht := (hcont.continuousAt (x := v₀)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio v₀))
    rwa [hzero] at ht
  have hev : ∀ᶠ v in 𝓝[<] v₀, 1 ≤ tsallisExp r v := by
    filter_upwards [Ioo_mem_nhdsLT hv₀] with v hv
    have hv_dom : 0 < 1 + (r - 1) * v := by
      have hmul : (1 - r) * v < 1 := by
        calc (1 - r) * v < (1 - r) * v₀ := mul_lt_mul_of_pos_left hv.2 h1r
        _ = 1 := mul_one_div_cancel h1r.ne'
      linarith
    have h0_dom : 0 < 1 + (r - 1) * (0 : ℝ) := by norm_num
    have hlt := strictMonoOn_tsallisExp r h0_dom hv_dom hv.1
    rw [tsallisExp_zero] at hlt
    exact hlt.le
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto htend hev
  linarith

/-- Concrete continuity sharpness witness at $r = 1 / 2$: $\exp_{1/2}$ is not continuous on
$\mathbb{R}$. -/
theorem not_continuous_tsallisExp_half : ¬ Continuous (tsallisExp (1 / 2)) :=
  not_continuous_tsallisExp_of_lt_one (by norm_num)

end VariationalKKT

end PaperLib.InformationTheory

module

public import PaperLib.Statistics.Survival.Defs
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Inverted-Logistic Extreme-Value Survival Copula on Standard Laplace Margins

This module defines the bivariate inverted-logistic (asymmetric/logistic extreme-value survival)
distribution with standard Laplace margins `TauCeti.Probability.laplaceMeasure 0 1` and dependence
parameter `ξ ∈ (0, 1]`, together with its closed-form mixed partial density, probability measure on
`ℝ × ℝ`, marginal identifications, and residual tail-dependence coefficient.

## Main declarations

* `ProbabilityTheory.laplaceExpTransform`: the cumulative hazard transformation
  `t(x) = -log S_Laplace(x)` mapping `ℝ` onto `(0, ∞)` (`Real.log 2 - Real.log (2 - Real.exp x)`
  for `x < 0` and `Real.log 2 + x` for `0 ≤ x`), together with positivity, continuity, strict
  monotonicity, endpoint limits, survival identity `survivalFun_laplaceMeasure_zero_one`, and
  derivative `hasDerivAt_laplaceExpTransform`.
* `ProbabilityTheory.invLogisticLaplaceJointSurvival`: the bivariate survival function
  `exp (-((t(x))^(1/ξ) + (t(y))^(1/ξ))^ξ)` and its diagonal specialization
  `invLogisticLaplaceJointSurvival_diag`.
* `ProbabilityTheory.invLogisticLaplaceDensityReal` and
  `ProbabilityTheory.invLogisticLaplaceMeasure`: the closed-form mixed partial derivative density
  and induced Borel measure on `ℝ × ℝ`, together with upper-orthant evaluation
  `invLogisticLaplaceMeasure_measureReal_Ioi_prod_Ioi`, total probability mass
  `isProbabilityMeasure_invLogisticLaplaceMeasure`, standard Laplace marginals
  `invLogisticLaplaceMeasure_fst` and `invLogisticLaplaceMeasure_snd`, and asymptotic
  independence rate `tendsto_invLogisticLaplace_asympIndep` with residual tail-dependence
  coefficient `2 ^ (-ξ)`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Cumulative hazard transformation of the standard Laplace distribution -/

/-- Cumulative hazard transformation `t(x) = -log S(x)` of the standard Laplace law
`TauCeti.Probability.laplaceMeasure 0 1`, mapping `ℝ` onto `(0, ∞)`. -/
def laplaceExpTransform (x : ℝ) : ℝ :=
  if x < 0 then Real.log 2 - Real.log (2 - Real.exp x) else Real.log 2 + x

/-- Definitional unfolding of `ProbabilityTheory.laplaceExpTransform`. -/
theorem laplaceExpTransform_def (x : ℝ) :
    laplaceExpTransform x =
      if x < 0 then Real.log 2 - Real.log (2 - Real.exp x) else Real.log 2 + x := (rfl)

/-- On the negative half-line `x < 0`, `laplaceExpTransform x = log 2 - log (2 - exp x)`. -/
theorem laplaceExpTransform_of_neg {x : ℝ} (hx : x < 0) :
    laplaceExpTransform x = Real.log 2 - Real.log (2 - Real.exp x) := by
  rw [laplaceExpTransform_def]
  split_ifs
  rfl

/-- On the nonnegative half-line `0 ≤ x`, `laplaceExpTransform x = log 2 + x`. -/
theorem laplaceExpTransform_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    laplaceExpTransform x = Real.log 2 + x := by
  rw [laplaceExpTransform_def]
  split_ifs with h
  · exact (not_lt.mpr hx h).elim
  · rfl

/-- At `0`, `laplaceExpTransform 0 = log 2`. -/
@[simp, grind =]
theorem laplaceExpTransform_zero : laplaceExpTransform 0 = Real.log 2 := by
  rw [laplaceExpTransform_of_nonneg le_rfl, add_zero]

private lemma two_sub_exp_pos_of_nonpos {x : ℝ} (hx : x ≤ 0) : 0 < 2 - Real.exp x := by
  have hexp : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
  linarith

/-- `laplaceExpTransform` takes strictly positive values everywhere on `ℝ`. -/
theorem laplaceExpTransform_pos (x : ℝ) : 0 < laplaceExpTransform x := by
  by_cases hx : x < 0
  · rw [laplaceExpTransform_of_neg hx, sub_pos]
    have h1 : 0 < 2 - Real.exp x := two_sub_exp_pos_of_nonpos hx.le
    have h2 : 2 - Real.exp x < 2 := by linarith [Real.exp_pos x]
    exact Real.log_lt_log h1 h2
  · have hx' : 0 ≤ x := not_lt.mp hx
    rw [laplaceExpTransform_of_nonneg hx']
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith

/-- `laplaceExpTransform` is everywhere nonnegative on `ℝ`. -/
theorem laplaceExpTransform_nonneg (x : ℝ) : 0 ≤ laplaceExpTransform x :=
  (laplaceExpTransform_pos x).le

/-- `laplaceExpTransform` is continuous on `ℝ`. -/
theorem continuous_laplaceExpTransform : Continuous laplaceExpTransform := by
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
  · have h1 : ContinuousOn (fun x : ℝ ↦ Real.log 2 - Real.log (2 - Real.exp x)) {x | x ≤ 0} := by
      refine continuousOn_const.sub ?_
      refine ContinuousOn.log ?_ fun x hx ↦ (two_sub_exp_pos_of_nonpos hx).ne'
      exact (continuous_const.sub Real.continuous_exp).continuousOn
    refine h1.congr fun x (hx : x ≤ 0) ↦ ?_
    rcases hx.eq_or_lt with rfl | hlt
    · simp only [laplaceExpTransform_zero, Real.exp_zero]
      norm_num
    · exact laplaceExpTransform_of_neg hlt
  · have h2 : ContinuousOn (fun x : ℝ ↦ Real.log 2 + x) {x | 0 ≤ x} :=
      (continuous_const.add continuous_id).continuousOn
    exact h2.congr fun x (hx : 0 ≤ x) ↦ laplaceExpTransform_of_nonneg hx

/-- `laplaceExpTransform` is Borel measurable. -/
@[fun_prop]
theorem measurable_laplaceExpTransform : Measurable laplaceExpTransform :=
  continuous_laplaceExpTransform.measurable

/-- `laplaceExpTransform` is strictly increasing on `ℝ`. -/
theorem strictMono_laplaceExpTransform : StrictMono laplaceExpTransform := by
  intro x y hxy
  by_cases hy : y < 0
  · have hx : x < 0 := hxy.trans hy
    rw [laplaceExpTransform_of_neg hx, laplaceExpTransform_of_neg hy, sub_lt_sub_iff_left]
    exact Real.log_lt_log (two_sub_exp_pos_of_nonpos hy.le)
      (sub_lt_sub_left (Real.exp_lt_exp.mpr hxy) 2)
  · have hy' : 0 ≤ y := not_lt.mp hy
    by_cases hx : x < 0
    · have hlt0 : laplaceExpTransform x < laplaceExpTransform 0 := by
        rw [laplaceExpTransform_of_neg hx, laplaceExpTransform_zero, sub_lt_self_iff]
        refine Real.log_pos ?_
        have hexp : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx
        linarith
      have hle0 : laplaceExpTransform 0 ≤ laplaceExpTransform y := by
        rw [laplaceExpTransform_zero, laplaceExpTransform_of_nonneg hy']
        linarith
      exact hlt0.trans_le hle0
    · have hx' : 0 ≤ x := not_lt.mp hx
      rw [laplaceExpTransform_of_nonneg hx', laplaceExpTransform_of_nonneg hy']
      linarith

/-- As `x → -∞`, `laplaceExpTransform x → 0`. -/
theorem tendsto_laplaceExpTransform_atBot : Tendsto laplaceExpTransform atBot (𝓝 0) := by
  have hev : laplaceExpTransform =ᶠ[atBot]
      fun x : ℝ ↦ Real.log 2 - Real.log (2 - Real.exp x) := by
    filter_upwards [Iio_mem_atBot (0 : ℝ)] with x hx
    exact laplaceExpTransform_of_neg hx
  rw [tendsto_congr' hev]
  have hsub : Tendsto (fun x : ℝ ↦ 2 - Real.exp x) atBot (𝓝 (2 - 0)) :=
    tendsto_const_nhds.sub Real.tendsto_exp_atBot
  rw [sub_zero] at hsub
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (2 - Real.exp x)) atBot (𝓝 (Real.log 2)) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp hsub
  have hdiff : Tendsto (fun x : ℝ ↦ Real.log 2 - Real.log (2 - Real.exp x)) atBot
      (𝓝 (Real.log 2 - Real.log 2)) :=
    (tendsto_const_nhds (x := Real.log 2)).sub hlog
  rwa [sub_self] at hdiff

/-- As `x → +∞`, `laplaceExpTransform x → +∞`. -/
theorem tendsto_laplaceExpTransform_atTop : Tendsto laplaceExpTransform atTop atTop := by
  have hev : laplaceExpTransform =ᶠ[atTop] fun x : ℝ ↦ Real.log 2 + x := by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
    exact laplaceExpTransform_of_nonneg hx
  rw [tendsto_congr' hev]
  exact (tendsto_const_nhds (x := Real.log 2)).add_atTop
    (tendsto_id : Tendsto (fun x : ℝ ↦ x) atTop atTop)

/-- Survival function identity for the standard Laplace law
`TauCeti.Probability.laplaceMeasure 0 1`:
`survivalFun (laplaceMeasure 0 1) x = Real.exp (-laplaceExpTransform x)`. -/
theorem survivalFun_laplaceMeasure_zero_one (x : ℝ) :
    survivalFun (TauCeti.Probability.laplaceMeasure 0 1) x =
      Real.exp (-laplaceExpTransform x) := by
  rw [survivalFun_def, TauCeti.Probability.cdf_laplaceMeasure_eq zero_lt_one 0 x]
  by_cases hx : x < 0
  · rw [laplaceExpTransform_of_neg hx]
    split_ifs
    have hpos : 0 < 2 - Real.exp x := two_sub_exp_pos_of_nonpos hx.le
    rw [neg_sub, Real.exp_sub, Real.exp_log hpos, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp only [sub_zero, div_one]
    ring
  · have hx' : 0 ≤ x := not_lt.mp hx
    rw [laplaceExpTransform_of_nonneg hx']
    split_ifs
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp only [sub_zero, div_one]
    ring

private def laplaceExpTransformDeriv (x : ℝ) : ℝ :=
  TauCeti.Probability.laplacePDFReal 0 1 x * Real.exp (laplaceExpTransform x)

private lemma laplaceExpTransformDeriv_eq_of_neg {x : ℝ} (hx : x < 0) :
    laplaceExpTransformDeriv x = Real.exp x / (2 - Real.exp x) := by
  rw [laplaceExpTransformDeriv, TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one,
    laplaceExpTransform_of_neg hx]
  simp only [sub_zero, div_one, abs_of_neg hx, neg_neg]
  rw [Real.exp_sub, Real.exp_log (two_sub_exp_pos_of_nonpos hx.le),
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  ring

private lemma laplaceExpTransformDeriv_eq_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    laplaceExpTransformDeriv x = 1 := by
  rw [laplaceExpTransformDeriv, TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one,
    laplaceExpTransform_of_nonneg hx]
  simp only [sub_zero, div_one, abs_of_nonneg hx]
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hexp : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith [show (2 : ℝ)⁻¹ * Real.exp (-x) * (2 * Real.exp x) =
      Real.exp (-x) * Real.exp x by ring]

private lemma hasDerivAt_neg_log_two_sub_exp {x : ℝ} (hx : x ≤ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.log 2 - Real.log (2 - Real.exp y))
      (Real.exp x / (2 - Real.exp x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 - Real.exp y) (-Real.exp x) x :=
    (Real.hasDerivAt_exp x).const_sub 2
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (2 - Real.exp y))
      ((-Real.exp x) / (2 - Real.exp x)) x :=
    h1.log (two_sub_exp_pos_of_nonpos hx).ne'
  have h3 := h2.const_sub (Real.log 2)
  convert h3 using 1
  ring

/-- `laplaceExpTransform` is differentiable everywhere on `ℝ` with derivative
`TauCeti.Probability.laplacePDFReal 0 1 x * Real.exp (laplaceExpTransform x)`. -/
theorem hasDerivAt_laplaceExpTransform (x : ℝ) :
    HasDerivAt laplaceExpTransform
      (TauCeti.Probability.laplacePDFReal 0 1 x * Real.exp (laplaceExpTransform x)) x := by
  change HasDerivAt laplaceExpTransform (laplaceExpTransformDeriv x) x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [laplaceExpTransformDeriv_eq_of_neg hx]
    refine (hasDerivAt_neg_log_two_sub_exp hx.le).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact laplaceExpTransform_of_neg hy
  · rw [laplaceExpTransformDeriv_eq_of_nonneg le_rfl]
    have h0 : Real.exp (0 : ℝ) / (2 - Real.exp (0 : ℝ)) = 1 := by norm_num
    have hleft : HasDerivWithinAt laplaceExpTransform 1 (Set.Iic 0) 0 := by
      have hd : HasDerivWithinAt (fun y : ℝ ↦ Real.log 2 - Real.log (2 - Real.exp y)) 1
          (Set.Iic 0) 0 := by
        rw [← h0]
        exact (hasDerivAt_neg_log_two_sub_exp le_rfl).hasDerivWithinAt
      refine hd.congr (fun y (hy : y ≤ 0) ↦ ?_) (by norm_num)
      rcases hy.eq_or_lt with rfl | hlt
      · norm_num
      · exact laplaceExpTransform_of_neg hlt
    have hright : HasDerivWithinAt laplaceExpTransform 1 (Set.Ici 0) 0 := by
      have hd : HasDerivWithinAt (fun y : ℝ ↦ Real.log 2 + y) 1 (Set.Ici 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (Real.log 2)).hasDerivWithinAt
      exact hd.congr (fun y (hy : 0 ≤ y) ↦ laplaceExpTransform_of_nonneg hy) (by simp)
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
    exact hleft.union hright
  · rw [laplaceExpTransformDeriv_eq_of_nonneg hx.le]
    have hd : HasDerivAt (fun y : ℝ ↦ Real.log 2 + y) 1 x := by
      simpa using (hasDerivAt_id x).const_add (Real.log 2)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact laplaceExpTransform_of_nonneg hy.le

/-- Pointwise derivative value `deriv laplaceExpTransform x`. -/
theorem deriv_laplaceExpTransform (x : ℝ) :
    deriv laplaceExpTransform x =
      TauCeti.Probability.laplacePDFReal 0 1 x * Real.exp (laplaceExpTransform x) :=
  (hasDerivAt_laplaceExpTransform x).deriv

/-! ### Inverted-logistic joint survival function on standard Laplace margins -/

/-- Bivariate inverted-logistic extreme-value survival function with standard Laplace margins
and dependence parameter `ξ ∈ (0, 1]`:
`S_ξ(x, y) = exp (-((t(x))^(1/ξ) + (t(y))^(1/ξ))^ξ)`. -/
def invLogisticLaplaceJointSurvival (ξ x y : ℝ) : ℝ :=
  Real.exp (-((laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ)) ^ ξ)

/-- Definitional unfolding of `ProbabilityTheory.invLogisticLaplaceJointSurvival`. -/
theorem invLogisticLaplaceJointSurvival_def (ξ x y : ℝ) :
    invLogisticLaplaceJointSurvival ξ x y =
      Real.exp (-((laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ)) ^ ξ) :=
  (rfl)

/-- `invLogisticLaplaceJointSurvival` is strictly positive everywhere. -/
theorem invLogisticLaplaceJointSurvival_pos (ξ x y : ℝ) :
    0 < invLogisticLaplaceJointSurvival ξ x y :=
  Real.exp_pos _

/-- Symmetry of `invLogisticLaplaceJointSurvival` in its two spatial arguments. -/
theorem invLogisticLaplaceJointSurvival_comm (ξ x y : ℝ) :
    invLogisticLaplaceJointSurvival ξ x y = invLogisticLaplaceJointSurvival ξ y x := by
  simp only [invLogisticLaplaceJointSurvival_def, add_comm]

/-- At `ξ = 1`, `invLogisticLaplaceJointSurvival 1` factors into the product of standard Laplace
marginal survival functions. -/
theorem invLogisticLaplaceJointSurvival_one (x y : ℝ) :
    invLogisticLaplaceJointSurvival 1 x y =
      survivalFun (TauCeti.Probability.laplaceMeasure 0 1) x *
        survivalFun (TauCeti.Probability.laplaceMeasure 0 1) y := by
  rw [invLogisticLaplaceJointSurvival_def, survivalFun_laplaceMeasure_zero_one,
    survivalFun_laplaceMeasure_zero_one, div_one, Real.rpow_one, Real.rpow_one, Real.rpow_one,
    neg_add, Real.exp_add]

/-- Closed-form evaluation of `invLogisticLaplaceJointSurvival ξ u u` along the positive diagonal
`0 ≤ u` for `0 < ξ`. -/
theorem invLogisticLaplaceJointSurvival_diag {ξ : ℝ} (hξ : 0 < ξ) {u : ℝ} (hu : 0 ≤ u) :
    invLogisticLaplaceJointSurvival ξ u u =
      (2 : ℝ) ^ (-(2 : ℝ) ^ ξ) * Real.exp (-(2 : ℝ) ^ ξ * u) := by
  rw [invLogisticLaplaceJointSurvival_def, laplaceExpTransform_of_nonneg hu]
  set t := Real.log 2 + u
  have ht : 0 < t := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hsum : t ^ (1 / ξ) + t ^ (1 / ξ) = 2 * t ^ (1 / ξ) := by ring
  rw [hsum, Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht.le _),
    ← Real.rpow_mul ht.le, one_div_mul_cancel hξ.ne', Real.rpow_one]
  have hexp : -((2 : ℝ) ^ ξ * t) = Real.log 2 * (-(2 : ℝ) ^ ξ) + (-(2 : ℝ) ^ ξ * u) := by
    dsimp only [t]; ring
  rw [hexp, Real.exp_add, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- As `y → -∞`, `invLogisticLaplaceJointSurvival ξ x y` converges to the marginal standard Laplace
survival function at `x`. -/
theorem tendsto_invLogisticLaplaceJointSurvival_right_atBot {ξ : ℝ} (hξ : 0 < ξ) (x : ℝ) :
    Tendsto (fun y ↦ invLogisticLaplaceJointSurvival ξ x y) atBot
      (𝓝 (survivalFun (TauCeti.Probability.laplaceMeasure 0 1) x)) := by
  have hp : 0 < 1 / ξ := one_div_pos.mpr hξ
  have hty : Tendsto (fun y ↦ (laplaceExpTransform y) ^ (1 / ξ)) atBot (𝓝 0) := by
    have h0 : (0 : ℝ) ^ (1 / ξ) = 0 := Real.zero_rpow hp.ne'
    rw [← h0]
    exact (Real.continuous_rpow_const hp.le).tendsto 0 |>.comp tendsto_laplaceExpTransform_atBot
  have hsum : Tendsto
      (fun y ↦ (laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ))
      atBot (𝓝 ((laplaceExpTransform x) ^ (1 / ξ))) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (laplaceExpTransform x) ^ (1 / ξ))).add hty
  have hpow : Tendsto
      (fun y ↦ ((laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ)) ^ ξ)
      atBot (𝓝 (laplaceExpTransform x)) := by
    have hback : ((laplaceExpTransform x) ^ (1 / ξ)) ^ ξ = laplaceExpTransform x := by
      rw [← Real.rpow_mul (laplaceExpTransform_nonneg x), one_div_mul_cancel hξ.ne',
        Real.rpow_one]
    conv_rhs => rw [← hback]
    exact (Real.continuous_rpow_const hξ.le).tendsto _ |>.comp hsum
  rw [survivalFun_laplaceMeasure_zero_one]
  exact Real.continuous_exp.tendsto _ |>.comp hpow.neg

/-- As `x → -∞`, `invLogisticLaplaceJointSurvival ξ x y` converges to the marginal standard Laplace
survival function at `y`. -/
theorem tendsto_invLogisticLaplaceJointSurvival_left_atBot {ξ : ℝ} (hξ : 0 < ξ) (y : ℝ) :
    Tendsto (fun x ↦ invLogisticLaplaceJointSurvival ξ x y) atBot
      (𝓝 (survivalFun (TauCeti.Probability.laplaceMeasure 0 1) y)) := by
  simpa only [invLogisticLaplaceJointSurvival_comm] using
    tendsto_invLogisticLaplaceJointSurvival_right_atBot hξ y

/-- Along the diagonal `t ↦ (t, t)` as `t → -∞`, `invLogisticLaplaceJointSurvival ξ t t → 1`. -/
theorem tendsto_invLogisticLaplaceJointSurvival_diag_atBot {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun t ↦ invLogisticLaplaceJointSurvival ξ t t) atBot (𝓝 1) := by
  have hp : 0 < 1 / ξ := one_div_pos.mpr hξ
  have ht1 : Tendsto (fun t ↦ (laplaceExpTransform t) ^ (1 / ξ)) atBot (𝓝 0) := by
    have h0 : (0 : ℝ) ^ (1 / ξ) = 0 := Real.zero_rpow hp.ne'
    rw [← h0]
    exact (Real.continuous_rpow_const hp.le).tendsto 0 |>.comp tendsto_laplaceExpTransform_atBot
  have hsum : Tendsto
      (fun t ↦ (laplaceExpTransform t) ^ (1 / ξ) + (laplaceExpTransform t) ^ (1 / ξ))
      atBot (𝓝 0) := by
    simpa only [add_zero] using ht1.add ht1
  have hpow : Tendsto
      (fun t ↦ ((laplaceExpTransform t) ^ (1 / ξ) + (laplaceExpTransform t) ^ (1 / ξ)) ^ ξ)
      atBot (𝓝 0) := by
    have h0 : (0 : ℝ) ^ ξ = 0 := Real.zero_rpow hξ.ne'
    rw [← h0]
    exact (Real.continuous_rpow_const hξ.le).tendsto 0 |>.comp hsum
  have hexp : Tendsto (fun t ↦ invLogisticLaplaceJointSurvival ξ t t) atBot (𝓝 (Real.exp (-0))) :=
    Real.continuous_exp.tendsto _ |>.comp hpow.neg
  simpa only [neg_zero, Real.exp_zero] using hexp

/-- As `y → +∞`, `invLogisticLaplaceJointSurvival ξ x y → 0`. -/
theorem tendsto_invLogisticLaplaceJointSurvival_right_atTop {ξ : ℝ} (hξ : 0 < ξ) (x : ℝ) :
    Tendsto (fun y ↦ invLogisticLaplaceJointSurvival ξ x y) atTop (𝓝 0) := by
  have hp : 0 < 1 / ξ := one_div_pos.mpr hξ
  have hty : Tendsto (fun y ↦ (laplaceExpTransform y) ^ (1 / ξ)) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_laplaceExpTransform_atTop
  have hsum : Tendsto
      (fun y ↦ (laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ))
      atTop atTop :=
    (tendsto_const_nhds (x := (laplaceExpTransform x) ^ (1 / ξ))).add_atTop hty
  have hpow : Tendsto
      (fun y ↦ ((laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ)) ^ ξ)
      atTop atTop :=
    (tendsto_rpow_atTop hξ).comp hsum
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpow)

/-- As `x → +∞`, `invLogisticLaplaceJointSurvival ξ x y → 0`. -/
theorem tendsto_invLogisticLaplaceJointSurvival_left_atTop {ξ : ℝ} (hξ : 0 < ξ) (y : ℝ) :
    Tendsto (fun x ↦ invLogisticLaplaceJointSurvival ξ x y) atTop (𝓝 0) := by
  simpa only [invLogisticLaplaceJointSurvival_comm] using
    tendsto_invLogisticLaplaceJointSurvival_right_atTop hξ y

/-! ### Bivariate probability density and measure on `ℝ × ℝ` -/

/-- Real-valued bivariate probability density of the inverted-logistic distribution on standard
Laplace margins for `ξ ∈ (0, 1]`, equal to the mixed second partial derivative
`∂_x ∂_y invLogisticLaplaceJointSurvival ξ x y` on `0 < ξ ∧ ξ ≤ 1` and `0` outside. -/
def invLogisticLaplaceDensityReal (ξ x y : ℝ) : ℝ :=
  if 0 < ξ ∧ ξ ≤ 1 then
    let tx := laplaceExpTransform x
    let ty := laplaceExpTransform y
    let tx' := TauCeti.Probability.laplacePDFReal 0 1 x * Real.exp tx
    let ty' := TauCeti.Probability.laplacePDFReal 0 1 y * Real.exp ty
    let u := tx ^ (1 / ξ) + ty ^ (1 / ξ)
    tx' * ty' * (tx * ty) ^ (1 / ξ - 1) * u ^ (ξ - 2) * (u ^ ξ + (1 - ξ) / ξ) *
      Real.exp (-u ^ ξ)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.invLogisticLaplaceDensityReal`. -/
theorem invLogisticLaplaceDensityReal_def (ξ x y : ℝ) :
    invLogisticLaplaceDensityReal ξ x y =
      if 0 < ξ ∧ ξ ≤ 1 then
        let tx := laplaceExpTransform x
        let ty := laplaceExpTransform y
        let tx' := TauCeti.Probability.laplacePDFReal 0 1 x * Real.exp tx
        let ty' := TauCeti.Probability.laplacePDFReal 0 1 y * Real.exp ty
        let u := tx ^ (1 / ξ) + ty ^ (1 / ξ)
        tx' * ty' * (tx * ty) ^ (1 / ξ - 1) * u ^ (ξ - 2) * (u ^ ξ + (1 - ξ) / ξ) *
          Real.exp (-u ^ ξ)
      else 0 := (rfl)

/-- Outside `0 < ξ ∧ ξ ≤ 1`, `invLogisticLaplaceDensityReal` vanishes. -/
theorem invLogisticLaplaceDensityReal_of_not_mem_Ioc {ξ : ℝ} (hξ : ¬ (0 < ξ ∧ ξ ≤ 1))
    (x y : ℝ) : invLogisticLaplaceDensityReal ξ x y = 0 := by
  rw [invLogisticLaplaceDensityReal_def]
  split_ifs
  rfl

/-- For `0 < ξ` and `ξ ≤ 1`, `invLogisticLaplaceDensityReal` expands to the closed-form
mixed partial derivative formula. -/
theorem invLogisticLaplaceDensityReal_of_mem_Ioc {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (x y : ℝ) :
    invLogisticLaplaceDensityReal ξ x y =
      let tx := laplaceExpTransform x
      let ty := laplaceExpTransform y
      let tx' := TauCeti.Probability.laplacePDFReal 0 1 x * Real.exp tx
      let ty' := TauCeti.Probability.laplacePDFReal 0 1 y * Real.exp ty
      let u := tx ^ (1 / ξ) + ty ^ (1 / ξ)
      tx' * ty' * (tx * ty) ^ (1 / ξ - 1) * u ^ (ξ - 2) * (u ^ ξ + (1 - ξ) / ξ) *
        Real.exp (-u ^ ξ) := by
  rw [invLogisticLaplaceDensityReal_def]
  split_ifs with h
  · rfl
  · exact (h ⟨hξ0, hξ1⟩).elim

/-- `invLogisticLaplaceDensityReal` is everywhere nonnegative on `ℝ × ℝ`. -/
theorem invLogisticLaplaceDensityReal_nonneg (ξ x y : ℝ) :
    0 ≤ invLogisticLaplaceDensityReal ξ x y := by
  by_cases hξ : 0 < ξ ∧ ξ ≤ 1
  · rcases hξ with ⟨hξ0, hξ1⟩
    rw [invLogisticLaplaceDensityReal_of_mem_Ioc hξ0 hξ1]
    dsimp only
    have htx : 0 < laplaceExpTransform x := laplaceExpTransform_pos x
    have hty : 0 < laplaceExpTransform y := laplaceExpTransform_pos y
    have htx' : 0 ≤ TauCeti.Probability.laplacePDFReal 0 1 x *
        Real.exp (laplaceExpTransform x) :=
      mul_nonneg (TauCeti.Probability.laplacePDFReal_nonneg 0 1 x) (Real.exp_pos _).le
    have hty' : 0 ≤ TauCeti.Probability.laplacePDFReal 0 1 y *
        Real.exp (laplaceExpTransform y) :=
      mul_nonneg (TauCeti.Probability.laplacePDFReal_nonneg 0 1 y) (Real.exp_pos _).le
    have hu : 0 < (laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ) :=
      add_pos (Real.rpow_pos_of_pos htx _) (Real.rpow_pos_of_pos hty _)
    have h1 : 0 < ((laplaceExpTransform x) * (laplaceExpTransform y)) ^ (1 / ξ - 1) :=
      Real.rpow_pos_of_pos (mul_pos htx hty) _
    have h2 : 0 < ((laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ)) ^
        (ξ - 2) :=
      Real.rpow_pos_of_pos hu _
    have h3 : 0 < ((laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ)) ^ ξ +
        (1 - ξ) / ξ := by
      have hp1 : 0 < ((laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ)) ^ ξ :=
        Real.rpow_pos_of_pos hu _
      have hp2 : 0 ≤ (1 - ξ) / ξ := div_nonneg (sub_nonneg.mpr hξ1) hξ0.le
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg htx' hty') h1.le) h2.le)
      h3.le) (Real.exp_pos _).le
  · rw [invLogisticLaplaceDensityReal_of_not_mem_Ioc hξ]

/-- For `ξ ∈ (0, 1]`, `invLogisticLaplaceDensityReal ξ x y` is strictly positive everywhere. -/
theorem invLogisticLaplaceDensityReal_pos {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (x y : ℝ) :
    0 < invLogisticLaplaceDensityReal ξ x y := by
  rw [invLogisticLaplaceDensityReal_of_mem_Ioc hξ0 hξ1]
  dsimp only
  have htx : 0 < laplaceExpTransform x := laplaceExpTransform_pos x
  have hty : 0 < laplaceExpTransform y := laplaceExpTransform_pos y
  have htx' : 0 < TauCeti.Probability.laplacePDFReal 0 1 x *
      Real.exp (laplaceExpTransform x) :=
    mul_pos (TauCeti.Probability.laplacePDFReal_pos zero_lt_one 0 x) (Real.exp_pos _)
  have hty' : 0 < TauCeti.Probability.laplacePDFReal 0 1 y *
      Real.exp (laplaceExpTransform y) :=
    mul_pos (TauCeti.Probability.laplacePDFReal_pos zero_lt_one 0 y) (Real.exp_pos _)
  have hu : 0 < (laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ) :=
    add_pos (Real.rpow_pos_of_pos htx _) (Real.rpow_pos_of_pos hty _)
  have h1 : 0 < ((laplaceExpTransform x) * (laplaceExpTransform y)) ^ (1 / ξ - 1) :=
    Real.rpow_pos_of_pos (mul_pos htx hty) _
  have h2 : 0 < ((laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ)) ^
      (ξ - 2) :=
    Real.rpow_pos_of_pos hu _
  have h3 : 0 < ((laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ)) ^ ξ +
      (1 - ξ) / ξ := by
    have hp1 : 0 < ((laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ)) ^ ξ :=
      Real.rpow_pos_of_pos hu _
    have hp2 : 0 ≤ (1 - ξ) / ξ := div_nonneg (sub_nonneg.mpr hξ1) hξ0.le
    linarith
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos htx' hty') h1) h2) h3) (Real.exp_pos _)

/-- Symmetry of `invLogisticLaplaceDensityReal` in `(x, y)`. -/
theorem invLogisticLaplaceDensityReal_comm (ξ x y : ℝ) :
    invLogisticLaplaceDensityReal ξ x y = invLogisticLaplaceDensityReal ξ y x := by
  by_cases hξ : 0 < ξ ∧ ξ ≤ 1
  · rcases hξ with ⟨hξ0, hξ1⟩
    rw [invLogisticLaplaceDensityReal_of_mem_Ioc hξ0 hξ1,
      invLogisticLaplaceDensityReal_of_mem_Ioc hξ0 hξ1]
    dsimp only
    rw [add_comm ((laplaceExpTransform x) ^ (1 / ξ)), mul_comm (laplaceExpTransform x)]
    ring
  · rw [invLogisticLaplaceDensityReal_of_not_mem_Ioc hξ,
      invLogisticLaplaceDensityReal_of_not_mem_Ioc hξ]

/-- At `ξ = 1`, `invLogisticLaplaceDensityReal 1` equals the product of standard Laplace
densities. -/
theorem invLogisticLaplaceDensityReal_one (x y : ℝ) :
    invLogisticLaplaceDensityReal 1 x y =
      TauCeti.Probability.laplacePDFReal 0 1 x * TauCeti.Probability.laplacePDFReal 0 1 y := by
  rw [invLogisticLaplaceDensityReal_of_mem_Ioc zero_lt_one le_rfl]
  dsimp only
  have hu : 0 < laplaceExpTransform x + laplaceExpTransform y :=
    add_pos (laplaceExpTransform_pos x) (laplaceExpTransform_pos y)
  have h1 : (1 : ℝ) / 1 - 1 = 0 := by norm_num
  have h2 : ((1 : ℝ) - 1) / 1 = 0 := by norm_num
  rw [h1, h2, div_one, Real.rpow_one, Real.rpow_one, Real.rpow_one, Real.rpow_zero, mul_one,
    add_zero]
  have hinv : ((laplaceExpTransform x + laplaceExpTransform y) ^ ((1 : ℝ) - 2)) *
      (laplaceExpTransform x + laplaceExpTransform y) = 1 := by
    conv_rhs => rw [← Real.rpow_zero (laplaceExpTransform x + laplaceExpTransform y)]
    conv_lhs => rhs; rw [← Real.rpow_one (laplaceExpTransform x + laplaceExpTransform y)]
    rw [← Real.rpow_add hu]
    norm_num
  have hexp : Real.exp (laplaceExpTransform x) * Real.exp (laplaceExpTransform y) *
      Real.exp (-(laplaceExpTransform x + laplaceExpTransform y)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have h0 : laplaceExpTransform x + laplaceExpTransform y +
        -(laplaceExpTransform x + laplaceExpTransform y) = 0 := by ring
    rw [h0, Real.exp_zero]
  calc
    TauCeti.Probability.laplacePDFReal 0 1 x * Real.exp (laplaceExpTransform x) *
        (TauCeti.Probability.laplacePDFReal 0 1 y * Real.exp (laplaceExpTransform y)) *
        (laplaceExpTransform x + laplaceExpTransform y) ^ ((1 : ℝ) - 2) *
        (laplaceExpTransform x + laplaceExpTransform y) *
        Real.exp (-(laplaceExpTransform x + laplaceExpTransform y))
      = TauCeti.Probability.laplacePDFReal 0 1 x * TauCeti.Probability.laplacePDFReal 0 1 y *
          (((laplaceExpTransform x + laplaceExpTransform y) ^ ((1 : ℝ) - 2)) *
            (laplaceExpTransform x + laplaceExpTransform y)) *
          (Real.exp (laplaceExpTransform x) * Real.exp (laplaceExpTransform y) *
            Real.exp (-(laplaceExpTransform x + laplaceExpTransform y))) := by ring
    _ = TauCeti.Probability.laplacePDFReal 0 1 x * TauCeti.Probability.laplacePDFReal 0 1 y := by
      rw [hinv, hexp, mul_one, mul_one]

/-- Joint Borel measurability of `invLogisticLaplaceDensityReal ξ` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_invLogisticLaplaceDensityReal (ξ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ invLogisticLaplaceDensityReal ξ p.1 p.2) := by
  by_cases hξ : 0 < ξ ∧ ξ ≤ 1
  · rcases hξ with ⟨hξ0, hξ1⟩
    have heq : (fun p : ℝ × ℝ ↦ invLogisticLaplaceDensityReal ξ p.1 p.2) =
        fun p : ℝ × ℝ ↦
          let tx := laplaceExpTransform p.1
          let ty := laplaceExpTransform p.2
          let tx' := TauCeti.Probability.laplacePDFReal 0 1 p.1 * Real.exp tx
          let ty' := TauCeti.Probability.laplacePDFReal 0 1 p.2 * Real.exp ty
          let u := tx ^ (1 / ξ) + ty ^ (1 / ξ)
          tx' * ty' * (tx * ty) ^ (1 / ξ - 1) * u ^ (ξ - 2) * (u ^ ξ + (1 - ξ) / ξ) *
            Real.exp (-u ^ ξ) := by
      ext p; exact invLogisticLaplaceDensityReal_of_mem_Ioc hξ0 hξ1 p.1 p.2
    rw [heq]
    dsimp only
    have htx : Measurable fun p : ℝ × ℝ ↦ laplaceExpTransform p.1 :=
      measurable_laplaceExpTransform.comp measurable_fst
    have hty : Measurable fun p : ℝ × ℝ ↦ laplaceExpTransform p.2 :=
      measurable_laplaceExpTransform.comp measurable_snd
    have htx' : Measurable fun p : ℝ × ℝ ↦
        TauCeti.Probability.laplacePDFReal 0 1 p.1 * Real.exp (laplaceExpTransform p.1) :=
      ((TauCeti.Probability.measurable_laplacePDFReal 0 1).comp measurable_fst).mul htx.exp
    have hty' : Measurable fun p : ℝ × ℝ ↦
        TauCeti.Probability.laplacePDFReal 0 1 p.2 * Real.exp (laplaceExpTransform p.2) :=
      ((TauCeti.Probability.measurable_laplacePDFReal 0 1).comp measurable_snd).mul hty.exp
    have hu : Measurable fun p : ℝ × ℝ ↦
        (laplaceExpTransform p.1) ^ (1 / ξ) + (laplaceExpTransform p.2) ^ (1 / ξ) :=
      (htx.pow_const _).add (hty.pow_const _)
    exact (((((htx'.mul hty').mul ((htx.mul hty).pow_const _)).mul
      (hu.pow_const _)).mul ((hu.pow_const _).add measurable_const)).mul
      (hu.pow_const _).neg.exp)
  · have heq : (fun p : ℝ × ℝ ↦ invLogisticLaplaceDensityReal ξ p.1 p.2) = fun _ ↦ (0 : ℝ) := by
      ext p; exact invLogisticLaplaceDensityReal_of_not_mem_Ioc hξ p.1 p.2
    rw [heq]
    exact measurable_const

/-- The bivariate inverted-logistic extreme-value measure on `ℝ × ℝ` with standard Laplace
margins and dependence parameter `ξ ∈ (0, 1]`. -/
def invLogisticLaplaceMeasure (ξ : ℝ) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity fun p ↦ ENNReal.ofReal (invLogisticLaplaceDensityReal ξ p.1 p.2)

/-- Definitional unfolding of `ProbabilityTheory.invLogisticLaplaceMeasure`. -/
theorem invLogisticLaplaceMeasure_def (ξ : ℝ) :
    invLogisticLaplaceMeasure ξ =
      (volume.prod volume).withDensity fun p ↦
        ENNReal.ofReal (invLogisticLaplaceDensityReal ξ p.1 p.2) := (rfl)

/-- Outside `0 < ξ ∧ ξ ≤ 1`, `invLogisticLaplaceMeasure ξ` is the zero measure. -/
theorem invLogisticLaplaceMeasure_of_not_mem_Ioc {ξ : ℝ} (hξ : ¬ (0 < ξ ∧ ξ ≤ 1)) :
    invLogisticLaplaceMeasure ξ = 0 := by
  have hd : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (invLogisticLaplaceDensityReal ξ p.1 p.2)) = 0 := by
    ext p
    rw [invLogisticLaplaceDensityReal_of_not_mem_Ioc hξ, ENNReal.ofReal_zero, Pi.zero_apply]
  rw [invLogisticLaplaceMeasure_def, hd, withDensity_zero]

/-! ### Upper-orthant evaluation, total mass, marginals, and asymptotic independence -/

private def invLogisticPartialRight (ξ x y : ℝ) : ℝ :=
  let tx := laplaceExpTransform x
  let ty := laplaceExpTransform y
  let ty' := TauCeti.Probability.laplacePDFReal 0 1 y * Real.exp ty
  let u := tx ^ (1 / ξ) + ty ^ (1 / ξ)
  ty' * ty ^ (1 / ξ - 1) * u ^ (ξ - 1) * Real.exp (-u ^ ξ)

private def invLogisticPartialLeft (ξ x y : ℝ) : ℝ :=
  invLogisticPartialRight ξ y x

private lemma invLogisticPartialRight_nonneg (ξ x y : ℝ) :
    0 ≤ invLogisticPartialRight ξ x y := by
  dsimp only [invLogisticPartialRight]
  have htx : 0 < laplaceExpTransform x := laplaceExpTransform_pos x
  have hty : 0 < laplaceExpTransform y := laplaceExpTransform_pos y
  have hty' : 0 ≤ TauCeti.Probability.laplacePDFReal 0 1 y *
      Real.exp (laplaceExpTransform y) :=
    mul_nonneg (TauCeti.Probability.laplacePDFReal_nonneg 0 1 y) (Real.exp_pos _).le
  have hu : 0 < (laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ) :=
    add_pos (Real.rpow_pos_of_pos htx _) (Real.rpow_pos_of_pos hty _)
  exact mul_nonneg (mul_nonneg (mul_nonneg hty' (Real.rpow_pos_of_pos hty _).le)
    (Real.rpow_pos_of_pos hu _).le) (Real.exp_pos _).le

private lemma invLogisticPartialLeft_nonneg (ξ x y : ℝ) :
    0 ≤ invLogisticPartialLeft ξ x y :=
  invLogisticPartialRight_nonneg ξ y x

private lemma hasDerivAt_neg_jointSurvival_right {ξ : ℝ} (hξ0 : 0 < ξ) (x y : ℝ) :
    HasDerivAt (fun v ↦ -invLogisticLaplaceJointSurvival ξ x v)
      (invLogisticPartialRight ξ x y) y := by
  have htx : 0 < laplaceExpTransform x := laplaceExpTransform_pos x
  have hty : 0 < laplaceExpTransform y := laplaceExpTransform_pos y
  have hu : 0 < (laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ) :=
    add_pos (Real.rpow_pos_of_pos htx _) (Real.rpow_pos_of_pos hty _)
  have hd_ty : HasDerivAt laplaceExpTransform (laplaceExpTransformDeriv y) y :=
    hasDerivAt_laplaceExpTransform y
  have hd_pow : HasDerivAt (fun v ↦ (laplaceExpTransform v) ^ (1 / ξ))
      (laplaceExpTransformDeriv y * (1 / ξ) * (laplaceExpTransform y) ^ (1 / ξ - 1)) y :=
    hd_ty.rpow_const (Or.inl hty.ne')
  have hd_u : HasDerivAt
      (fun v ↦ (laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform v) ^ (1 / ξ))
      (laplaceExpTransformDeriv y * (1 / ξ) * (laplaceExpTransform y) ^ (1 / ξ - 1)) y :=
    hd_pow.const_add _
  have hd_S : HasDerivAt
      (fun v ↦ ((laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform v) ^ (1 / ξ)) ^ ξ)
      (laplaceExpTransformDeriv y * (1 / ξ) * (laplaceExpTransform y) ^ (1 / ξ - 1) *
        ξ * ((laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ)) ^ (ξ - 1)) y :=
    hd_u.rpow_const (Or.inl hu.ne')
  have hd_exp : HasDerivAt (fun v ↦ -invLogisticLaplaceJointSurvival ξ x v)
      (-(Real.exp (-((laplaceExpTransform x) ^ (1 / ξ) +
        (laplaceExpTransform y) ^ (1 / ξ)) ^ ξ) *
        (-(laplaceExpTransformDeriv y * (1 / ξ) * (laplaceExpTransform y) ^ (1 / ξ - 1) *
          ξ * ((laplaceExpTransform x) ^ (1 / ξ) +
            (laplaceExpTransform y) ^ (1 / ξ)) ^ (ξ - 1))))) y :=
    hd_S.neg.exp.neg
  convert hd_exp using 1
  dsimp only [invLogisticPartialRight, laplaceExpTransformDeriv]
  have hξ_ne : ξ ≠ 0 := hξ0.ne'
  field_simp

private lemma hasDerivAt_neg_jointSurvival_left {ξ : ℝ} (hξ0 : 0 < ξ) (x y : ℝ) :
    HasDerivAt (fun u ↦ -invLogisticLaplaceJointSurvival ξ u y)
      (invLogisticPartialLeft ξ x y) x := by
  have hcongr : (fun u ↦ -invLogisticLaplaceJointSurvival ξ u y) =
      fun u ↦ -invLogisticLaplaceJointSurvival ξ y u := by
    ext u; rw [invLogisticLaplaceJointSurvival_comm]
  rw [hcongr]
  exact hasDerivAt_neg_jointSurvival_right hξ0 y x

private lemma hasDerivAt_neg_partialRight_left {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (x y : ℝ) :
    HasDerivAt (fun u ↦ -invLogisticPartialRight ξ u y)
      (invLogisticLaplaceDensityReal ξ x y) x := by
  have htx : 0 < laplaceExpTransform x := laplaceExpTransform_pos x
  have hty : 0 < laplaceExpTransform y := laplaceExpTransform_pos y
  have hu : 0 < (laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ) :=
    add_pos (Real.rpow_pos_of_pos htx _) (Real.rpow_pos_of_pos hty _)
  have hd_tx : HasDerivAt laplaceExpTransform (laplaceExpTransformDeriv x) x :=
    hasDerivAt_laplaceExpTransform x
  have hd_pow : HasDerivAt (fun u ↦ (laplaceExpTransform u) ^ (1 / ξ))
      (laplaceExpTransformDeriv x * (1 / ξ) * (laplaceExpTransform x) ^ (1 / ξ - 1)) x :=
    hd_tx.rpow_const (Or.inl htx.ne')
  have hd_u : HasDerivAt
      (fun u ↦ (laplaceExpTransform u) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ))
      (laplaceExpTransformDeriv x * (1 / ξ) * (laplaceExpTransform x) ^ (1 / ξ - 1)) x :=
    hd_pow.add_const _
  have hd_u1 : HasDerivAt
      (fun u ↦ ((laplaceExpTransform u) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ)) ^ (ξ - 1))
      (laplaceExpTransformDeriv x * (1 / ξ) * (laplaceExpTransform x) ^ (1 / ξ - 1) *
        (ξ - 1) * ((laplaceExpTransform x) ^ (1 / ξ) +
          (laplaceExpTransform y) ^ (1 / ξ)) ^ (ξ - 1 - 1)) x :=
    hd_u.rpow_const (Or.inl hu.ne')
  have hd_uξ : HasDerivAt
      (fun u ↦ ((laplaceExpTransform u) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ)) ^ ξ)
      (laplaceExpTransformDeriv x * (1 / ξ) * (laplaceExpTransform x) ^ (1 / ξ - 1) *
        ξ * ((laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ)) ^ (ξ - 1)) x :=
    hd_u.rpow_const (Or.inl hu.ne')
  have hd_prod := hd_u1.mul hd_uξ.neg.exp
  set C := TauCeti.Probability.laplacePDFReal 0 1 y * Real.exp (laplaceExpTransform y) *
    (laplaceExpTransform y) ^ (1 / ξ - 1)
  have hd_full : HasDerivAt (fun u ↦ -invLogisticPartialRight ξ u y)
      (-(C * ((laplaceExpTransformDeriv x * (1 / ξ) * (laplaceExpTransform x) ^ (1 / ξ - 1) *
        (ξ - 1) * ((laplaceExpTransform x) ^ (1 / ξ) +
          (laplaceExpTransform y) ^ (1 / ξ)) ^ (ξ - 1 - 1)) *
        Real.exp (-((laplaceExpTransform x) ^ (1 / ξ) +
          (laplaceExpTransform y) ^ (1 / ξ)) ^ ξ) +
        ((laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ)) ^ (ξ - 1) *
        (Real.exp (-((laplaceExpTransform x) ^ (1 / ξ) +
          (laplaceExpTransform y) ^ (1 / ξ)) ^ ξ) *
          (-(laplaceExpTransformDeriv x * (1 / ξ) * (laplaceExpTransform x) ^ (1 / ξ - 1) *
            ξ * ((laplaceExpTransform x) ^ (1 / ξ) +
              (laplaceExpTransform y) ^ (1 / ξ)) ^ (ξ - 1))))))) x := by
    have hcongr : (fun u ↦ -invLogisticPartialRight ξ u y) =
        fun u ↦ -(C * (((laplaceExpTransform u) ^ (1 / ξ) +
          (laplaceExpTransform y) ^ (1 / ξ)) ^ (ξ - 1) *
          Real.exp (-((laplaceExpTransform u) ^ (1 / ξ) +
            (laplaceExpTransform y) ^ (1 / ξ)) ^ ξ))) := by
      ext u; dsimp only [invLogisticPartialRight, C]; ring
    rw [hcongr]
    exact (hd_prod.const_mul C).neg
  convert hd_full using 1
  rw [invLogisticLaplaceDensityReal_of_mem_Ioc hξ0 hξ1]
  dsimp only [C, laplaceExpTransformDeriv]
  set U := (laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform y) ^ (1 / ξ)
  have hsub2 : ξ - 1 - 1 = ξ - 2 := by ring
  have hrpow_xy : (laplaceExpTransform x * laplaceExpTransform y) ^ (1 / ξ - 1) =
      (laplaceExpTransform x) ^ (1 / ξ - 1) * (laplaceExpTransform y) ^ (1 / ξ - 1) :=
    Real.mul_rpow htx.le hty.le
  have hrpow_U : U ^ (ξ - 1) * U ^ (ξ - 1) = U ^ (ξ - 2) * U ^ ξ := by
    rw [← Real.rpow_add hu, ← Real.rpow_add hu]
    congr 1; ring
  rw [hsub2, hrpow_xy]
  have hξ_ne : ξ ≠ 0 := hξ0.ne'
  calc
    TauCeti.Probability.laplacePDFReal 0 1 x * Real.exp (laplaceExpTransform x) *
        (TauCeti.Probability.laplacePDFReal 0 1 y * Real.exp (laplaceExpTransform y)) *
        ((laplaceExpTransform x) ^ (1 / ξ - 1) * (laplaceExpTransform y) ^ (1 / ξ - 1)) *
        U ^ (ξ - 2) * (U ^ ξ + (1 - ξ) / ξ) * Real.exp (-U ^ ξ)
      = (TauCeti.Probability.laplacePDFReal 0 1 x * Real.exp (laplaceExpTransform x)) *
          (TauCeti.Probability.laplacePDFReal 0 1 y * Real.exp (laplaceExpTransform y)) *
          (laplaceExpTransform x) ^ (1 / ξ - 1) * (laplaceExpTransform y) ^ (1 / ξ - 1) *
          Real.exp (-U ^ ξ) * (U ^ (ξ - 2) * U ^ ξ + ((1 - ξ) / ξ) * U ^ (ξ - 2)) := by ring
    _ = (TauCeti.Probability.laplacePDFReal 0 1 x * Real.exp (laplaceExpTransform x)) *
          (TauCeti.Probability.laplacePDFReal 0 1 y * Real.exp (laplaceExpTransform y)) *
          (laplaceExpTransform x) ^ (1 / ξ - 1) * (laplaceExpTransform y) ^ (1 / ξ - 1) *
          Real.exp (-U ^ ξ) * (U ^ (ξ - 1) * U ^ (ξ - 1) + ((1 - ξ) / ξ) * U ^ (ξ - 2)) := by
      rw [hrpow_U]
    _ = -(TauCeti.Probability.laplacePDFReal 0 1 y * Real.exp (laplaceExpTransform y) *
          (laplaceExpTransform y) ^ (1 / ξ - 1) *
          ((TauCeti.Probability.laplacePDFReal 0 1 x * Real.exp (laplaceExpTransform x) *
            (1 / ξ) * (laplaceExpTransform x) ^ (1 / ξ - 1) * (ξ - 1) * U ^ (ξ - 2)) *
            Real.exp (-U ^ ξ) +
            U ^ (ξ - 1) * (Real.exp (-U ^ ξ) *
              (-(TauCeti.Probability.laplacePDFReal 0 1 x *
                Real.exp (laplaceExpTransform x) * (1 / ξ) *
                (laplaceExpTransform x) ^ (1 / ξ - 1) * ξ * U ^ (ξ - 1)))))) := by
      field_simp; ring

private lemma hasDerivAt_neg_partialLeft_right {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (x y : ℝ) :
    HasDerivAt (fun v ↦ -invLogisticPartialLeft ξ x v)
      (invLogisticLaplaceDensityReal ξ x y) y := by
  rw [invLogisticLaplaceDensityReal_comm]
  exact hasDerivAt_neg_partialRight_left hξ0 hξ1 y x

private lemma tendsto_invLogisticPartialRight_atTop {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (x : ℝ) : Tendsto (fun v ↦ invLogisticPartialRight ξ x v) atTop (𝓝 0) := by
  have htx : 0 < laplaceExpTransform x := laplaceExpTransform_pos x
  have hbound : ∀ᶠ v : ℝ in atTop,
      invLogisticPartialRight ξ x v ∈ Set.Icc 0 (Real.exp (-laplaceExpTransform v)) := by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with v (hv : 0 ≤ v)
    refine ⟨invLogisticPartialRight_nonneg ξ x v, ?_⟩
    dsimp only [invLogisticPartialRight]
    have htv : 0 < laplaceExpTransform v := laplaceExpTransform_pos v
    have hv' : TauCeti.Probability.laplacePDFReal 0 1 v *
        Real.exp (laplaceExpTransform v) = 1 :=
      laplaceExpTransformDeriv_eq_of_nonneg hv
    rw [hv', one_mul]
    set U := (laplaceExpTransform x) ^ (1 / ξ) + (laplaceExpTransform v) ^ (1 / ξ)
    have htv_le_U : (laplaceExpTransform v) ^ (1 / ξ) ≤ U :=
      le_add_of_nonneg_left (Real.rpow_nonneg htx.le _)
    have hpow1 : U ^ (ξ - 1) ≤ ((laplaceExpTransform v) ^ (1 / ξ)) ^ (ξ - 1) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos htv _) htv_le_U (sub_nonpos.mpr hξ1)
    have hpow1_eq : ((laplaceExpTransform v) ^ (1 / ξ)) ^ (ξ - 1) =
        (laplaceExpTransform v) ^ (1 - 1 / ξ) := by
      rw [← Real.rpow_mul htv.le]
      congr 1
      have hξ_ne : ξ ≠ 0 := hξ0.ne'
      field_simp
    have hprod_le : (laplaceExpTransform v) ^ (1 / ξ - 1) * U ^ (ξ - 1) ≤ 1 := by
      calc
        (laplaceExpTransform v) ^ (1 / ξ - 1) * U ^ (ξ - 1)
          ≤ (laplaceExpTransform v) ^ (1 / ξ - 1) * (laplaceExpTransform v) ^ (1 - 1 / ξ) := by
            gcongr; exact hpow1.trans_eq hpow1_eq
        _ = (laplaceExpTransform v) ^ ((1 / ξ - 1) + (1 - 1 / ξ)) :=
            (Real.rpow_add htv _ _).symm
        _ = 1 := by simp
    have hUξ : laplaceExpTransform v ≤ U ^ ξ := by
      have hback : ((laplaceExpTransform v) ^ (1 / ξ)) ^ ξ = laplaceExpTransform v := by
        rw [← Real.rpow_mul htv.le, one_div_mul_cancel hξ0.ne', Real.rpow_one]
      conv_lhs => rw [← hback]
      exact Real.rpow_le_rpow (Real.rpow_nonneg htv.le _) htv_le_U hξ0.le
    have hexp_le : Real.exp (-U ^ ξ) ≤ Real.exp (-laplaceExpTransform v) :=
      Real.exp_le_exp.mpr (neg_le_neg hUξ)
    calc
      (laplaceExpTransform v) ^ (1 / ξ - 1) * U ^ (ξ - 1) * Real.exp (-U ^ ξ)
        ≤ 1 * Real.exp (-laplaceExpTransform v) :=
          mul_le_mul hprod_le hexp_le (Real.exp_pos _).le zero_le_one
      _ = Real.exp (-laplaceExpTransform v) := one_mul _
  have hlim_upper : Tendsto (fun v ↦ Real.exp (-laplaceExpTransform v)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_laplaceExpTransform_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_upper
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

private lemma tendsto_invLogisticPartialLeft_right_atTop {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (u : ℝ) : Tendsto (fun v ↦ invLogisticPartialLeft ξ u v) atTop (𝓝 0) := by
  have htu : 0 < laplaceExpTransform u := laplaceExpTransform_pos u
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C := (TauCeti.Probability.laplacePDFReal 0 1 u * Real.exp (laplaceExpTransform u)) *
    (laplaceExpTransform u) ^ (1 / ξ - 1) * ((Real.log 2) ^ (1 / ξ)) ^ (ξ - 1)
  have hbound : ∀ᶠ v : ℝ in atTop,
      invLogisticPartialLeft ξ u v ∈ Set.Icc 0 (C * Real.exp (-laplaceExpTransform v)) := by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with v (hv : 0 ≤ v)
    refine ⟨invLogisticPartialLeft_nonneg ξ u v, ?_⟩
    dsimp only [invLogisticPartialLeft, invLogisticPartialRight]
    have htv : 0 < laplaceExpTransform v := laplaceExpTransform_pos v
    have hlog2_le_tv : Real.log 2 ≤ laplaceExpTransform v := by
      rw [laplaceExpTransform_of_nonneg hv]; linarith
    set U := (laplaceExpTransform v) ^ (1 / ξ) + (laplaceExpTransform u) ^ (1 / ξ)
    have hlog2_le_U : (Real.log 2) ^ (1 / ξ) ≤ U :=
      (Real.rpow_le_rpow hlog2.le hlog2_le_tv (one_div_nonneg.mpr hξ0.le)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg htu.le _))
    have htv_le_U : (laplaceExpTransform v) ^ (1 / ξ) ≤ U :=
      le_add_of_nonneg_right (Real.rpow_nonneg htu.le _)
    have hpow1 : U ^ (ξ - 1) ≤ ((Real.log 2) ^ (1 / ξ)) ^ (ξ - 1) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hlog2 _) hlog2_le_U
        (sub_nonpos.mpr hξ1)
    have hUξ : laplaceExpTransform v ≤ U ^ ξ := by
      have hback : ((laplaceExpTransform v) ^ (1 / ξ)) ^ ξ = laplaceExpTransform v := by
        rw [← Real.rpow_mul htv.le, one_div_mul_cancel hξ0.ne', Real.rpow_one]
      conv_lhs => rw [← hback]
      exact Real.rpow_le_rpow (Real.rpow_nonneg htv.le _) htv_le_U hξ0.le
    have hexp_le : Real.exp (-U ^ ξ) ≤ Real.exp (-laplaceExpTransform v) :=
      Real.exp_le_exp.mpr (neg_le_neg hUξ)
    have hpref_nn : 0 ≤ TauCeti.Probability.laplacePDFReal 0 1 u *
        Real.exp (laplaceExpTransform u) * (laplaceExpTransform u) ^ (1 / ξ - 1) :=
      mul_nonneg (mul_nonneg (TauCeti.Probability.laplacePDFReal_nonneg 0 1 u)
        (Real.exp_pos _).le) (Real.rpow_pos_of_pos htu _).le
    have hstep1 : TauCeti.Probability.laplacePDFReal 0 1 u * Real.exp (laplaceExpTransform u) *
        (laplaceExpTransform u) ^ (1 / ξ - 1) * U ^ (ξ - 1) ≤ C := by
      dsimp only [C]
      exact mul_le_mul_of_nonneg_left hpow1 hpref_nn
    have hC_nn : 0 ≤ C := by
      dsimp only [C]
      exact mul_nonneg hpref_nn (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hlog2 _) _).le
    exact mul_le_mul hstep1 hexp_le (Real.exp_pos _).le hC_nn
  have hlim_upper : Tendsto (fun v ↦ C * Real.exp (-laplaceExpTransform v)) atTop (𝓝 0) :=
    mul_zero C ▸ (tendsto_const_nhds (x := C)).mul
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_laplaceExpTransform_atTop))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_upper
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

private lemma setLIntegral_invLogisticLaplaceDensityReal_Ioi_Ioi {ξ : ℝ} (hξ0 : 0 < ξ)
    (hξ1 : ξ ≤ 1) (x y : ℝ) :
    (invLogisticLaplaceMeasure ξ) (Set.Ioi x ×ˢ Set.Ioi y) =
      ENNReal.ofReal (invLogisticLaplaceJointSurvival ξ x y) := by
  rw [invLogisticLaplaceMeasure_def,
    withDensity_apply _ (measurableSet_Ioi.prod measurableSet_Ioi),
    setLIntegral_prod _ (measurable_invLogisticLaplaceDensityReal ξ).ennreal_ofReal.aemeasurable]
  have hinner : ∀ u : ℝ,
      ∫⁻ v in Set.Ioi y, ENNReal.ofReal (invLogisticLaplaceDensityReal ξ u v) =
        ENNReal.ofReal (invLogisticPartialLeft ξ u y) := by
    intro u
    have hftc : ∫ v in Set.Ioi y, invLogisticLaplaceDensityReal ξ u v =
        invLogisticPartialLeft ξ u y := by
      have h0 := integral_Ioi_of_hasDerivAt_of_nonneg' (a := y)
        (fun v _ ↦ hasDerivAt_neg_partialLeft_right hξ0 hξ1 u v)
        (fun v _ ↦ invLogisticLaplaceDensityReal_nonneg ξ u v)
        (tendsto_invLogisticPartialLeft_right_atTop hξ0 hξ1 u).neg
      simpa only [neg_zero, sub_neg_eq_add, zero_add] using h0
    have hint : IntegrableOn (fun v ↦ invLogisticLaplaceDensityReal ξ u v) (Set.Ioi y) :=
      integrableOn_Ioi_deriv_of_nonneg'
        (fun v _ ↦ hasDerivAt_neg_partialLeft_right hξ0 hξ1 u v)
        (fun v _ ↦ invLogisticLaplaceDensityReal_nonneg ξ u v)
        (tendsto_invLogisticPartialLeft_right_atTop hξ0 hξ1 u).neg
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun v ↦ invLogisticLaplaceDensityReal_nonneg ξ u v), hftc]
  simp_rw [hinner]
  have hftc_outer : ∫ u in Set.Ioi x, invLogisticPartialLeft ξ u y =
      invLogisticLaplaceJointSurvival ξ x y := by
    have h0 := integral_Ioi_of_hasDerivAt_of_nonneg' (a := x)
      (fun u _ ↦ hasDerivAt_neg_jointSurvival_left hξ0 u y)
      (fun u _ ↦ invLogisticPartialLeft_nonneg ξ u y)
      (tendsto_invLogisticLaplaceJointSurvival_left_atTop hξ0 y).neg
    simpa only [neg_zero, sub_neg_eq_add, zero_add] using h0
  have hint_outer : IntegrableOn (fun u ↦ invLogisticPartialLeft ξ u y) (Set.Ioi x) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun u _ ↦ hasDerivAt_neg_jointSurvival_left hξ0 u y)
      (fun u _ ↦ invLogisticPartialLeft_nonneg ξ u y)
      (tendsto_invLogisticLaplaceJointSurvival_left_atTop hξ0 y).neg
  rw [← ofReal_integral_eq_lintegral_ofReal hint_outer
    (ae_of_all _ fun u ↦ invLogisticPartialLeft_nonneg ξ u y), hftc_outer]

/-- For `ξ ∈ (0, 1]`, the upper-orthant probability `(invLogisticLaplaceMeasure ξ).real
(Set.Ioi x ×ˢ Set.Ioi y)` equals `invLogisticLaplaceJointSurvival ξ x y`. -/
theorem invLogisticLaplaceMeasure_measureReal_Ioi_prod_Ioi {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (x y : ℝ) :
    (invLogisticLaplaceMeasure ξ).real (Set.Ioi x ×ˢ Set.Ioi y) =
      invLogisticLaplaceJointSurvival ξ x y := by
  rw [measureReal_def, setLIntegral_invLogisticLaplaceDensityReal_Ioi_Ioi hξ0 hξ1 x y,
    ENNReal.toReal_ofReal (invLogisticLaplaceJointSurvival_pos ξ x y).le]

/-- For `ξ ∈ (0, 1]`, `invLogisticLaplaceMeasure ξ` is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_invLogisticLaplaceMeasure {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    IsProbabilityMeasure (invLogisticLaplaceMeasure ξ) := by
  let E : ℕ → Set (ℝ × ℝ) := fun n ↦ Set.Ioi (-(n : ℝ)) ×ˢ Set.Ioi (-(n : ℝ))
  have hmono : Monotone E := by
    intro m n hmn
    have hle : -(n : ℝ) ≤ -(m : ℝ) := neg_le_neg (Nat.cast_le.mpr hmn)
    exact Set.prod_mono (Set.Ioi_subset_Ioi hle) (Set.Ioi_subset_Ioi hle)
  have hunion : (⋃ n : ℕ, E n) = Set.univ := by
    ext ⟨a, b⟩
    simp only [mem_iUnion, mem_prod, mem_Ioi, mem_univ, iff_true, E]
    obtain ⟨n, hn⟩ := exists_nat_gt (max (-a) (-b))
    refine ⟨n, ?_, ?_⟩
    · have : -a < (n : ℝ) := (le_max_left _ _).trans_lt hn; linarith
    · have : -b < (n : ℝ) := (le_max_right _ _).trans_lt hn; linarith
  have hlim1 : Tendsto (fun n : ℕ ↦ (invLogisticLaplaceMeasure ξ) (E n)) atTop
      (𝓝 ((invLogisticLaplaceMeasure ξ) Set.univ)) := by
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop hmono
  have hbot : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hlim2 : Tendsto (fun n : ℕ ↦ (invLogisticLaplaceMeasure ξ) (E n)) atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ (invLogisticLaplaceMeasure ξ) (E n)) =
        fun n : ℕ ↦ ENNReal.ofReal (invLogisticLaplaceJointSurvival ξ (-(n : ℝ)) (-(n : ℝ))) := by
      ext n; exact setLIntegral_invLogisticLaplaceDensityReal_Ioi_Ioi hξ0 hξ1 _ _
    rw [heq, ← ENNReal.ofReal_one]
    exact ENNReal.continuous_ofReal.tendsto 1 |>.comp
      ((tendsto_invLogisticLaplaceJointSurvival_diag_atBot hξ0).comp hbot)
  exact ⟨tendsto_nhds_unique hlim1 hlim2⟩

/-- For `ξ ∈ (0, 1]`, the first marginal `(invLogisticLaplaceMeasure ξ).fst` is the standard
Laplace probability measure `TauCeti.Probability.laplaceMeasure 0 1`. -/
theorem invLogisticLaplaceMeasure_fst {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    (invLogisticLaplaceMeasure ξ).fst = TauCeti.Probability.laplaceMeasure 0 1 := by
  let _ : IsProbabilityMeasure (invLogisticLaplaceMeasure ξ) :=
    isProbabilityMeasure_invLogisticLaplaceMeasure hξ0 hξ1
  let _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  rw [← survivalFun_eq_iff]
  intro x
  have hpre : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.Ioi x = Set.Ioi x ×ˢ Set.univ := by
    ext ⟨a, b⟩; simp
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def, Measure.fst_apply measurableSet_Ioi, hpre]
  let E : ℕ → Set (ℝ × ℝ) := fun n ↦ Set.Ioi x ×ˢ Set.Ioi (-(n : ℝ))
  have hmono : Monotone E := fun m n hmn ↦
    Set.prod_mono le_rfl (Set.Ioi_subset_Ioi (neg_le_neg (Nat.cast_le.mpr hmn)))
  have hunion : (⋃ n : ℕ, E n) = Set.Ioi x ×ˢ Set.univ := by
    ext ⟨a, b⟩
    simp only [mem_iUnion, mem_prod, mem_Ioi, mem_univ, and_true, E]
    refine ⟨fun ⟨_, ha, _⟩ ↦ ha, fun ha ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (-b)
    exact ⟨n, ha, by linarith⟩
  have hlim1 : Tendsto (fun n : ℕ ↦ (invLogisticLaplaceMeasure ξ) (E n)) atTop
      (𝓝 ((invLogisticLaplaceMeasure ξ) (Set.Ioi x ×ˢ Set.univ))) := by
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop hmono
  have hbot : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hlim2 : Tendsto (fun n : ℕ ↦ (invLogisticLaplaceMeasure ξ) (E n)) atTop
      (𝓝 (ENNReal.ofReal (survivalFun (TauCeti.Probability.laplaceMeasure 0 1) x))) := by
    have heq : (fun n : ℕ ↦ (invLogisticLaplaceMeasure ξ) (E n)) =
        fun n : ℕ ↦ ENNReal.ofReal (invLogisticLaplaceJointSurvival ξ x (-(n : ℝ))) := by
      ext n; exact setLIntegral_invLogisticLaplaceDensityReal_Ioi_Ioi hξ0 hξ1 x (-(n : ℝ))
    rw [heq]
    exact ENNReal.continuous_ofReal.tendsto _ |>.comp
      ((tendsto_invLogisticLaplaceJointSurvival_right_atBot hξ0 x).comp hbot)
  have hmeas : (invLogisticLaplaceMeasure ξ) (Set.Ioi x ×ˢ Set.univ) =
      ENNReal.ofReal (survivalFun (TauCeti.Probability.laplaceMeasure 0 1) x) :=
    tendsto_nhds_unique hlim1 hlim2
  rw [hmeas,
    ENNReal.toReal_ofReal (survivalFun_nonneg (TauCeti.Probability.laplaceMeasure 0 1) x)]

/-- For `ξ ∈ (0, 1]`, the second marginal `(invLogisticLaplaceMeasure ξ).snd` is the standard
Laplace probability measure `TauCeti.Probability.laplaceMeasure 0 1`. -/
theorem invLogisticLaplaceMeasure_snd {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    (invLogisticLaplaceMeasure ξ).snd = TauCeti.Probability.laplaceMeasure 0 1 := by
  let _ : IsProbabilityMeasure (invLogisticLaplaceMeasure ξ) :=
    isProbabilityMeasure_invLogisticLaplaceMeasure hξ0 hξ1
  let _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  rw [← survivalFun_eq_iff]
  intro y
  have hpre : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Set.Ioi y = Set.univ ×ˢ Set.Ioi y := by
    ext ⟨a, b⟩; simp
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def, Measure.snd_apply measurableSet_Ioi, hpre]
  let E : ℕ → Set (ℝ × ℝ) := fun n ↦ Set.Ioi (-(n : ℝ)) ×ˢ Set.Ioi y
  have hmono : Monotone E := fun m n hmn ↦
    Set.prod_mono (Set.Ioi_subset_Ioi (neg_le_neg (Nat.cast_le.mpr hmn))) le_rfl
  have hunion : (⋃ n : ℕ, E n) = Set.univ ×ˢ Set.Ioi y := by
    ext ⟨a, b⟩
    simp only [mem_iUnion, mem_prod, mem_Ioi, mem_univ, true_and, E]
    refine ⟨fun ⟨_, _, hb⟩ ↦ hb, fun hb ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (-a)
    exact ⟨n, by linarith, hb⟩
  have hlim1 : Tendsto (fun n : ℕ ↦ (invLogisticLaplaceMeasure ξ) (E n)) atTop
      (𝓝 ((invLogisticLaplaceMeasure ξ) (Set.univ ×ˢ Set.Ioi y))) := by
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop hmono
  have hbot : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hlim2 : Tendsto (fun n : ℕ ↦ (invLogisticLaplaceMeasure ξ) (E n)) atTop
      (𝓝 (ENNReal.ofReal (survivalFun (TauCeti.Probability.laplaceMeasure 0 1) y))) := by
    have heq : (fun n : ℕ ↦ (invLogisticLaplaceMeasure ξ) (E n)) =
        fun n : ℕ ↦ ENNReal.ofReal (invLogisticLaplaceJointSurvival ξ (-(n : ℝ)) y) := by
      ext n; exact setLIntegral_invLogisticLaplaceDensityReal_Ioi_Ioi hξ0 hξ1 (-(n : ℝ)) y
    rw [heq]
    exact ENNReal.continuous_ofReal.tendsto _ |>.comp
      ((tendsto_invLogisticLaplaceJointSurvival_left_atBot hξ0 y).comp hbot)
  have hmeas : (invLogisticLaplaceMeasure ξ) (Set.univ ×ˢ Set.Ioi y) =
      ENNReal.ofReal (survivalFun (TauCeti.Probability.laplaceMeasure 0 1) y) :=
    tendsto_nhds_unique hlim1 hlim2
  rw [hmeas,
    ENNReal.toReal_ofReal (survivalFun_nonneg (TauCeti.Probability.laplaceMeasure 0 1) y)]

/-- Asymptotic independence rate (Ledford–Tawn residual tail dependence coefficient `η = 2 ^ (-ξ)`)
for the bivariate inverted-logistic distribution on standard Laplace margins with `ξ ∈ (0, 1]`:
`(-u) / log P(X > u, Y > u) → 2 ^ (-ξ)` as `u → +∞`. -/
theorem tendsto_invLogisticLaplace_asympIndep {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    Tendsto
      (fun u ↦ (-u) / Real.log ((invLogisticLaplaceMeasure ξ).real (Set.Ioi u ×ˢ Set.Ioi u)))
      atTop (𝓝 ((2 : ℝ) ^ (-ξ))) := by
  have hev : (fun u ↦ (-u) / Real.log ((invLogisticLaplaceMeasure ξ).real (Set.Ioi u ×ˢ Set.Ioi u)))
      =ᶠ[atTop] fun u ↦ (2 : ℝ) ^ (-ξ) * (1 - Real.log 2 / (Real.log 2 + u)) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu : 0 < u)
    rw [invLogisticLaplaceMeasure_measureReal_Ioi_prod_Ioi hξ0 hξ1 u u,
      invLogisticLaplaceJointSurvival_diag hξ0 hu.le]
    have h1 : (2 : ℝ) ^ (-(2 : ℝ) ^ ξ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have h2 : Real.exp (-(2 : ℝ) ^ ξ * u) ≠ 0 := (Real.exp_pos _).ne'
    rw [Real.log_mul h1 h2, Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_exp]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hden : Real.log 2 + u ≠ 0 := by linarith
    have hpow_ne : (2 : ℝ) ^ ξ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hlog_eq : -(2 : ℝ) ^ ξ * Real.log 2 + -(2 : ℝ) ^ ξ * u =
        -((2 : ℝ) ^ ξ * (Real.log 2 + u)) := by ring
    rw [hlog_eq, neg_div_neg_eq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    ring
  rw [tendsto_congr' hev]
  have hadd : Tendsto (fun u : ℝ ↦ Real.log 2 + u) atTop atTop :=
    (tendsto_const_nhds (x := Real.log 2)).add_atTop
      (tendsto_id : Tendsto (fun u : ℝ ↦ u) atTop atTop)
  have hdiv : Tendsto (fun u : ℝ ↦ Real.log 2 / (Real.log 2 + u)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hadd
  have hsub : Tendsto (fun u : ℝ ↦ 1 - Real.log 2 / (Real.log 2 + u)) atTop (𝓝 (1 - 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  rw [sub_zero] at hsub
  simpa only [mul_one] using (tendsto_const_nhds (x := (2 : ℝ) ^ (-ξ))).mul hsub

end ProbabilityTheory

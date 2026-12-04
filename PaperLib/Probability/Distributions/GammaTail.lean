module

public import PaperLib.Probability.Distributions.GammaConvolution
public import TauCeti.Probability.Distributions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.IncompleteGammaTail
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Left-Tail Chernoff Bounds and Upper-Tail Mills Asymptotics for Gamma Laws

This module establishes non-asymptotic left-tail Chernoff and sub-exponential upper bounds for
Gamma distributions (`ProbabilityTheory.gammaMeasure` and `ProbabilityTheory.gammaScaleMeasure`),
together with a counterexample witnessing failure of a putative `2 * a * β` denominator in the
left-tail exponent, as well as two-sided Mills-type bounds and exact asymptotic equivalents for
the upper incomplete-Gamma tail integral and the Gamma survival probability when the shape
parameter satisfies `1 ≤ α`.

## Main declarations

* `Real.le_integral_Ioi_rpow_mul_exp_neg_mul`,
  `Real.integral_Ioi_rpow_mul_exp_neg_mul_bounds`,
  `Real.tendsto_integral_Ioi_rpow_mul_exp_neg_div_atTop`:
  Mills-type lower and two-sided bounds and exact upper-tail asymptotic equivalence for
  `∫ t in Set.Ioi x, t ^ (α - 1) * Real.exp (-(β * t))` when `1 ≤ α` and `0 < β`.
* `ProbabilityTheory.gammaMeasure_Iic_le_chernoff`,
  `ProbabilityTheory.gammaMeasure_Iic_le_exp_sharp`,
  `ProbabilityTheory.gammaMeasure_Iic_le_exp`:
  Chernoff left-tail bound and sub-exponential Gaussian-type left-tail bounds (constants `1/2`
  and `1/4`) for `ProbabilityTheory.gammaMeasure α r` on `(-∞, a]` when `a ≤ α / r`.
* `ProbabilityTheory.gammaScaleMeasure_Iic_le_chernoff`,
  `ProbabilityTheory.gammaScaleMeasure_Iic_le_exp_sharp`,
  `ProbabilityTheory.gammaScaleMeasure_Iic_le_exp`:
  shape--scale counterparts for `ProbabilityTheory.gammaScaleMeasure α β` when `a ≤ α * β`.
* `ProbabilityTheory.not_gammaScaleMeasure_Iic_le_exp_two_mul`:
  strict counterexample at `(α, β, a) = (1, 1, 1/10)` refuting the stronger exponent
  `-((α * β - a) ^ 2 / (2 * a * β))`.
* `ProbabilityTheory.le_gammaMeasure_Ici`, `ProbabilityTheory.gammaMeasure_Ici_le`,
  `ProbabilityTheory.tendsto_gammaMeasure_Ici_div_atTop`:
  two-sided Mills-type survival bounds and exact upper-tail asymptotic equivalence for
  `(gammaMeasure α r).real (Set.Ici x)` when `1 ≤ α` and `0 < r`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

namespace Real

/-! ### Mills-Type Tail Integral Bounds and Asymptotics -/

/-- Mills-type lower bound on the unnormalized incomplete-Gamma tail integral: for `1 ≤ α`,
`0 < β`, and `0 < x`,
`x ^ (α - 1) * exp (-(β * x)) / β ≤ ∫ t in Ioi x, t ^ (α - 1) * exp (-(β * t))`. -/
theorem le_integral_Ioi_rpow_mul_exp_neg_mul {α β : ℝ} (ha : 1 ≤ α) (hb : 0 < β)
    {x : ℝ} (hx : 0 < x) :
    x ^ (α - 1) * Real.exp (-(β * x)) / β ≤
      ∫ t in Set.Ioi x, t ^ (α - 1) * Real.exp (-(β * t)) := by
  have hint_exp :
      IntegrableOn (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * Real.exp (-(β * t))) (Set.Ioi x) :=
    integrableOn_rpow_mul_exp_neg_mul_Ioi hb hx
  have hint_lhs : IntegrableOn (fun t : ℝ ↦ x ^ (α - 1) * Real.exp (-(β * t))) (Set.Ioi x) := by
    refine IntegrableOn.congr_fun (hint_exp.const_mul (x ^ (α - 1))) ?_ measurableSet_Ioi
    intro t _
    dsimp only
    rw [sub_self, rpow_zero, one_mul]
  have hint_rhs : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * Real.exp (-(β * t))) (Set.Ioi x) :=
    integrableOn_rpow_mul_exp_neg_mul_Ioi hb hx
  have hmono : ∫ t in Set.Ioi x, x ^ (α - 1) * Real.exp (-(β * t)) ≤
      ∫ t in Set.Ioi x, t ^ (α - 1) * Real.exp (-(β * t)) := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun t (ht : x < t) ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow hx.le ht.le (sub_nonneg.mpr ha)) (exp_nonneg _)
  have heval : ∫ t in Set.Ioi x, x ^ (α - 1) * Real.exp (-(β * t)) =
      x ^ (α - 1) * Real.exp (-(β * x)) / β := by
    have hcongr : ∫ t in Set.Ioi x, x ^ (α - 1) * Real.exp (-(β * t)) =
        x ^ (α - 1) * ∫ t in Set.Ioi x, t ^ ((1 : ℝ) - 1) * Real.exp (-(β * t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [sub_self, rpow_zero, one_mul]
    rw [hcongr, integral_Ioi_rpow_mul_exp_neg_mul 1 hb hx.le,
      upperIncompleteGamma_one_left (mul_nonneg hb.le hx.le), rpow_neg hb.le, rpow_one]
    ring
  exact heval ▸ hmono

/-- Two-sided Mills-type bounds on the unnormalized incomplete-Gamma tail integral: for `1 ≤ α`,
`0 < β`, and `(α - 1) / β < x`,
`x ^ (α - 1) * exp (-(β * x)) / β ≤ ∫ t in Ioi x, t ^ (α - 1) * exp (-(β * t))` and
`∫ t in Ioi x, t ^ (α - 1) * exp (-(β * t)) ≤ x ^ (α - 1) * exp (-(β * x)) / (β - (α - 1) / x)`.
-/
theorem integral_Ioi_rpow_mul_exp_neg_mul_bounds {α β : ℝ} (ha : 1 ≤ α) (hb : 0 < β) {x : ℝ}
    (hx : (α - 1) / β < x) :
    x ^ (α - 1) * Real.exp (-(β * x)) / β ≤
        (∫ t in Set.Ioi x, t ^ (α - 1) * Real.exp (-(β * t))) ∧
      (∫ t in Set.Ioi x, t ^ (α - 1) * Real.exp (-(β * t))) ≤
        x ^ (α - 1) * Real.exp (-(β * x)) / (β - (α - 1) / x) := by
  have hx0 : 0 < x := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr ha) hb.le) hx
  refine ⟨le_integral_Ioi_rpow_mul_exp_neg_mul ha hb hx0, ?_⟩
  have hbx : α - 1 < β * x := by
    have := (div_lt_iff₀ hb).mp hx
    linarith
  have hden : 0 < β - (α - 1) / x := by
    rw [sub_pos, div_lt_iff₀ hx0]
    linarith
  have hden' : 0 < β * x - α + 1 := by linarith
  have hgam := upperIncompleteGamma_le_div_mul_rpow_mul_exp ha hbx
  rw [integral_Ioi_rpow_mul_exp_neg_mul α hb hx0.le]
  have hstep := mul_le_mul_of_nonneg_left hgam (rpow_nonneg hb.le (-α))
  refine hstep.trans_eq ?_
  rw [mul_rpow hb.le hx0.le, rpow_neg hb.le]
  have hrpow : (β ^ α)⁻¹ * (β * x / (β * x - α + 1)) * (β ^ (α - 1) * x ^ (α - 1)) =
      x ^ (α - 1) / (β - (α - 1) / x) := by
    have hpow_add : β ^ (α - 1) * β = β ^ α := by
      rw [← rpow_add_one hb.ne' (α - 1), sub_add_cancel]
    have hβa : β ^ α ≠ 0 := (rpow_pos_of_pos hb α).ne'
    rw [← hpow_add]
    field_simp [hb.ne', hx0.ne', hden.ne', hden'.ne']
    ring
  calc
    (β ^ α)⁻¹ * (β * x / (β * x - α + 1) * (β ^ (α - 1) * x ^ (α - 1)) * Real.exp (-(β * x)))
      = (β ^ α)⁻¹ * (β * x / (β * x - α + 1)) * (β ^ (α - 1) * x ^ (α - 1)) *
          Real.exp (-(β * x)) := by ring
    _ = x ^ (α - 1) / (β - (α - 1) / x) * Real.exp (-(β * x)) := by rw [hrpow]
    _ = x ^ (α - 1) * Real.exp (-(β * x)) / (β - (α - 1) / x) := by ring

/-- Exact upper-tail asymptotic equivalence for the unnormalized incomplete-Gamma integral: for
`1 ≤ α` and `0 < β`,
`(∫ t in Set.Ioi x, t ^ (α - 1) * exp (-(β * t))) / (x ^ (α - 1) * exp (-(β * x)) / β) → 1`
as `x → ∞`. -/
theorem tendsto_integral_Ioi_rpow_mul_exp_neg_div_atTop {α β : ℝ} (ha : 1 ≤ α) (hb : 0 < β) :
    Filter.Tendsto
      (fun x : ℝ ↦
        (∫ t in Set.Ioi x, t ^ (α - 1) * Real.exp (-(β * t))) /
          (x ^ (α - 1) * Real.exp (-(β * x)) / β))
      Filter.atTop (nhds 1) := by
  have hupper : Filter.Tendsto (fun x : ℝ ↦ β / (β - (α - 1) / x)) Filter.atTop (nhds 1) := by
    have hdiv : Filter.Tendsto (fun x : ℝ ↦ (α - 1) / x) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsub : Filter.Tendsto (fun x : ℝ ↦ β - (α - 1) / x) Filter.atTop (nhds β) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
    have hquot :
        Filter.Tendsto (fun x : ℝ ↦ β / (β - (α - 1) / x)) Filter.atTop (nhds (β / β)) :=
      (tendsto_const_nhds (x := β)).div hsub hb.ne'
    simpa only [div_self hb.ne'] using hquot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop ((α - 1) / β)] with x hx
    have hx0 : 0 < x := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr ha) hb.le) hx
    have hD : 0 < x ^ (α - 1) * Real.exp (-(β * x)) / β :=
      div_pos (mul_pos (rpow_pos_of_pos hx0 _) (exp_pos _)) hb
    exact (le_div_iff₀ hD).mpr (by
      simpa only [one_mul] using (integral_Ioi_rpow_mul_exp_neg_mul_bounds ha hb hx).1)
  · filter_upwards [eventually_gt_atTop ((α - 1) / β)] with x hx
    have hx0 : 0 < x := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr ha) hb.le) hx
    have hnum : 0 < x ^ (α - 1) * Real.exp (-(β * x)) :=
      mul_pos (rpow_pos_of_pos hx0 _) (exp_pos _)
    have hD : 0 < x ^ (α - 1) * Real.exp (-(β * x)) / β := div_pos hnum hb
    have hden : 0 < β - (α - 1) / x := by
      rw [sub_pos, div_lt_iff₀ hx0]
      linarith [(div_lt_iff₀ hb).mp hx]
    have hle : ∫ t in Set.Ioi x, t ^ (α - 1) * Real.exp (-(β * t)) ≤
        β / (β - (α - 1) / x) * (x ^ (α - 1) * Real.exp (-(β * x)) / β) := by
      refine (integral_Ioi_rpow_mul_exp_neg_mul_bounds ha hb hx).2.trans_eq ?_
      field_simp [hb.ne', hden.ne']
    exact (div_le_iff₀ hD).mpr hle

end Real

namespace ProbabilityTheory

/-! ### Left-Tail Chernoff and Sub-Exponential Bounds for Gamma Laws -/

private lemma quadratic_le_sub_log_sub_one {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    (1 - u) ^ 2 / 2 ≤ u - Real.log u - 1 := by
  let g : ℝ → ℝ := fun t ↦ t - Real.log t - 1 - (1 - t) ^ 2 / 2
  have hcont : ContinuousOn g (Set.Ioc 0 1) := by
    refine ContinuousOn.sub ?_ (ContinuousOn.div_const (ContinuousOn.pow (by fun_prop) 2) 2)
    refine ContinuousOn.sub (ContinuousOn.sub continuousOn_id ?_) continuousOn_const
    exact continuousOn_log.mono fun t ht ↦ ht.1.ne'
  have hanti : AntitoneOn g (Set.Ioc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) hcont ?_ ?_
    · rw [interior_Ioc]
      refine DifferentiableOn.fun_sub ?_ (DifferentiableOn.div_const
        (DifferentiableOn.fun_pow (by fun_prop) 2) 2)
      refine DifferentiableOn.fun_sub (DifferentiableOn.fun_sub differentiableOn_id ?_)
        (differentiableOn_const (1 : ℝ))
      exact differentiableOn_log.mono fun t ht ↦ ht.1.ne'
    · rw [interior_Ioc]
      intro t ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have hd1 : HasDerivAt (fun s : ℝ ↦ s - Real.log s - 1) (1 - t⁻¹) t := by
        simpa only [sub_zero] using ((hasDerivAt_id' t).fun_sub (hasDerivAt_log ht0)).fun_sub
          (hasDerivAt_const t (1 : ℝ))
      have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2 / 2) (-(1 - t)) t := by
        have h1s : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
        have hsq := (h1s.fun_pow 2).div_const 2
        refine hsq.congr_deriv ?_
        ring
      have hdg : HasDerivAt g (-((1 - t) ^ 2 / t)) t := by
        refine (hd1.fun_sub hd2).congr_deriv ?_
        field_simp [ht0]
        ring
      rw [hdg.deriv]
      exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) ht.1.le)
  have hg1 : g 1 = 0 := by simp [g]
  have hle : g 1 ≤ g u := hanti ⟨hu0, hu1⟩ ⟨zero_lt_one, le_rfl⟩ hu1
  rw [hg1] at hle
  dsimp only [g] at hle
  linarith

/-- Left-tail Chernoff upper bound for `ProbabilityTheory.gammaMeasure`: for `0 < α`, `0 < r`,
and `0 < a < α / r`,
`(gammaMeasure α r).real (Set.Iic a) ≤ exp (-α * (r * a / α - log (r * a / α) - 1))`. -/
theorem gammaMeasure_Iic_le_chernoff {α r a : ℝ} (ha : 0 < α) (hr : 0 < r) (ha0 : 0 < a)
    (hal : a < α / r) :
    (gammaMeasure α r).real (Set.Iic a) ≤
      Real.exp (-α * (r * a / α - Real.log (r * a / α) - 1)) := by
  have _ : IsProbabilityMeasure (gammaMeasure α r) := isProbabilityMeasure_gammaMeasure ha hr
  let lam : ℝ := α / a - r
  have hlam : 0 < lam := by
    dsimp only [lam]
    rw [sub_pos, lt_div_iff₀ ha0]
    linarith [(lt_div_iff₀ hr).mp hal]
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-lam * x)) (gammaMeasure α r) := by
    simpa only [neg_mul] using
      TauCeti.Probability.integrable_exp_mul_id_gammaMeasure ha hr (t := -lam) (by linarith)
  have hmarkov : Real.exp (-lam * a) * (gammaMeasure α r).real (Set.Iic a) ≤
      ∫ x, Real.exp (-lam * x) ∂gammaMeasure α r := by
    calc
      Real.exp (-lam * a) * (gammaMeasure α r).real (Set.Iic a)
        = ∫ _ in Set.Iic a, Real.exp (-lam * a) ∂gammaMeasure α r := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Set.Iic a, Real.exp (-lam * x) ∂gammaMeasure α r := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
            measurableSet_Iic fun x (hx : x ≤ a) ↦ ?_
          exact Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ ∫ x, Real.exp (-lam * x) ∂gammaMeasure α r :=
          setIntegral_le_integral hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hmgf : ∫ x, Real.exp (-lam * x) ∂gammaMeasure α r = (1 + lam / r) ^ (-α) := by
    have h := TauCeti.Probability.mgf_id_gammaMeasure ha hr (t := -lam) (by linarith)
    rw [mgf] at h
    simp only [id_eq] at h
    rw [h]
    congr 1
    ring
  have h1lam : 1 + lam / r = (r * a / α)⁻¹ := by
    dsimp only [lam]
    field_simp [ha.ne', hr.ne', ha0.ne']
    ring
  have hpow : (1 + lam / r) ^ (-α) = Real.exp (α * Real.log (r * a / α)) := by
    rw [h1lam, inv_rpow (div_pos (mul_pos hr ha0) ha).le,
      rpow_neg (div_pos (mul_pos hr ha0) ha).le,
      inv_inv, rpow_def_of_pos (div_pos (mul_pos hr ha0) ha)]
    ring_nf
  have hle : (gammaMeasure α r).real (Set.Iic a) ≤
      Real.exp (lam * a) * Real.exp (α * Real.log (r * a / α)) := by
    rw [hmgf, hpow] at hmarkov
    calc
      (gammaMeasure α r).real (Set.Iic a)
        = Real.exp (lam * a) * (Real.exp (-lam * a) * (gammaMeasure α r).real (Set.Iic a)) := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (lam * a) * Real.exp (α * Real.log (r * a / α)) :=
          mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos _).le
  refine hle.trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  dsimp only [lam]
  field_simp [ha.ne', ha0.ne']
  ring

/-- Sharp sub-exponential left-tail upper bound for `ProbabilityTheory.gammaMeasure`: for `0 < α`,
`0 < r`, and `a ≤ α / r`,
`(gammaMeasure α r).real (Set.Iic a) ≤ exp (-((α - r * a) ^ 2 / (2 * α)))`. -/
theorem gammaMeasure_Iic_le_exp_sharp {α r a : ℝ} (ha : 0 < α) (hr : 0 < r) (hal : a ≤ α / r) :
    (gammaMeasure α r).real (Set.Iic a) ≤ Real.exp (-((α - r * a) ^ 2 / (2 * α))) := by
  have _ : IsProbabilityMeasure (gammaMeasure α r) := isProbabilityMeasure_gammaMeasure ha hr
  rcases le_or_gt a 0 with ha0 | ha0
  · have hzero : gammaMeasure α r (Set.Iic a) = 0 :=
      measure_mono_null (fun x (hx : x ≤ a) ↦ show ¬ (0 < x) by linarith)
        (ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure α r))
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · rcases eq_or_lt_of_le hal with rfl | hal'
    · have hexp : -((α - r * (α / r)) ^ 2 / (2 * α)) = 0 := by
        rw [mul_div_cancel₀ _ hr.ne', sub_self, zero_pow two_ne_zero, zero_div, neg_zero]
      rw [hexp, Real.exp_zero]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    · have hu0 : 0 < r * a / α := div_pos (mul_pos hr ha0) ha
      have hu1 : r * a / α ≤ 1 := by
        rw [div_le_one ha]
        linarith [(le_div_iff₀ hr).mp hal]
      have hquad := quadratic_le_sub_log_sub_one hu0 hu1
      have hchern := gammaMeasure_Iic_le_chernoff ha hr ha0 hal'
      refine hchern.trans (Real.exp_le_exp.mpr ?_)
      have hmul : α * ((1 - r * a / α) ^ 2 / 2) ≤ α * (r * a / α - Real.log (r * a / α) - 1) :=
        mul_le_mul_of_nonneg_left hquad ha.le
      have halg : α * ((1 - r * a / α) ^ 2 / 2) = (α - r * a) ^ 2 / (2 * α) := by
        field_simp [ha.ne']
      linarith

/-- Sub-exponential left-tail upper bound (with constant `1 / 4`) for
`ProbabilityTheory.gammaMeasure`: for `0 < α`, `0 < r`, and `a ≤ α / r`,
`(gammaMeasure α r).real (Set.Iic a) ≤ exp (-((α - r * a) ^ 2 / (4 * α)))`. -/
theorem gammaMeasure_Iic_le_exp {α r a : ℝ} (ha : 0 < α) (hr : 0 < r) (hal : a ≤ α / r) :
    (gammaMeasure α r).real (Set.Iic a) ≤ Real.exp (-((α - r * a) ^ 2 / (4 * α))) := by
  refine (gammaMeasure_Iic_le_exp_sharp ha hr hal).trans (Real.exp_le_exp.mpr ?_)
  have hnonneg : 0 ≤ (α - r * a) ^ 2 := sq_nonneg _
  have hle : (α - r * a) ^ 2 / (4 * α) ≤ (α - r * a) ^ 2 / (2 * α) :=
    div_le_div_of_nonneg_left hnonneg (by positivity) (by linarith)
  linarith

/-- Left-tail Chernoff upper bound for `ProbabilityTheory.gammaScaleMeasure`: for `0 < α`, `0 < β`,
and `0 < a < α * β`,
`(gammaScaleMeasure α β).real (Set.Iic a) ≤ exp (-α * (a / (α * β) - log (a / (α * β)) - 1))`.
-/
theorem gammaScaleMeasure_Iic_le_chernoff {α β a : ℝ} (ha : 0 < α) (hb : 0 < β) (ha0 : 0 < a)
    (hal : a < α * β) :
    (gammaScaleMeasure α β).real (Set.Iic a) ≤
      Real.exp (-α * (a / (α * β) - Real.log (a / (α * β)) - 1)) := by
  rw [gammaScaleMeasure_def]
  have hal' : a < α / β⁻¹ := by simpa only [div_inv_eq_mul] using hal
  have h := gammaMeasure_Iic_le_chernoff ha (inv_pos.mpr hb) ha0 hal'
  refine h.trans_eq ?_
  congr 2
  have hrat : β⁻¹ * a / α = a / (α * β) := by
    field_simp [ha.ne', hb.ne']
  rw [hrat]

/-- Sharp sub-exponential left-tail upper bound for `ProbabilityTheory.gammaScaleMeasure`: for
`0 < α`, `0 < β`, and `a ≤ α * β`,
`(gammaScaleMeasure α β).real (Set.Iic a) ≤ exp (-((α * β - a) ^ 2 / (2 * α * β ^ 2)))`. -/
theorem gammaScaleMeasure_Iic_le_exp_sharp {α β a : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hal : a ≤ α * β) :
    (gammaScaleMeasure α β).real (Set.Iic a) ≤
      Real.exp (-((α * β - a) ^ 2 / (2 * α * β ^ 2))) := by
  rw [gammaScaleMeasure_def]
  have hal' : a ≤ α / β⁻¹ := by simpa only [div_inv_eq_mul] using hal
  have h := gammaMeasure_Iic_le_exp_sharp ha (inv_pos.mpr hb) hal'
  refine h.trans_eq ?_
  congr 2
  field_simp [ha.ne', hb.ne']

/-- Sub-exponential left-tail upper bound (with constant `1 / 4`) for
`ProbabilityTheory.gammaScaleMeasure`: for `0 < α`, `0 < β`, and `a ≤ α * β`,
`(gammaScaleMeasure α β).real (Set.Iic a) ≤ exp (-((α * β - a) ^ 2 / (4 * α * β ^ 2)))`. -/
theorem gammaScaleMeasure_Iic_le_exp {α β a : ℝ} (ha : 0 < α) (hb : 0 < β) (hal : a ≤ α * β) :
    (gammaScaleMeasure α β).real (Set.Iic a) ≤
      Real.exp (-((α * β - a) ^ 2 / (4 * α * β ^ 2))) := by
  rw [gammaScaleMeasure_def]
  have hal' : a ≤ α / β⁻¹ := by simpa only [div_inv_eq_mul] using hal
  have h := gammaMeasure_Iic_le_exp ha (inv_pos.mpr hb) hal'
  refine h.trans_eq ?_
  congr 2
  field_simp [ha.ne', hb.ne']

/-- Counterexample demonstrating that replacing the denominator `2 * α * β ^ 2` by `2 * a * β` in
the Gamma left-tail sub-exponential bound fails for small `a`: at `(α, β, a) = (1, 1, 1 / 10)`,
the true left-tail probability `1 - exp (-1 / 10)` strictly exceeds `exp (-81 / 20)`. -/
theorem not_gammaScaleMeasure_Iic_le_exp_two_mul :
    ¬ ((gammaScaleMeasure 1 1).real (Set.Iic (1 / 10 : ℝ)) ≤
      Real.exp (-((1 * 1 - (1 / 10 : ℝ)) ^ 2 / (2 * (1 / 10) * 1)))) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hmeas : (gammaScaleMeasure 1 1).real (Set.Iic (1 / 10 : ℝ)) =
      1 - Real.exp (-(1 / 10 : ℝ)) := by
    rw [gammaScaleMeasure_one_eq_expMeasure, inv_one, ← cdf_eq_real,
      cdf_expMeasure_eq one_pos (1 / 10 : ℝ)]
    simp only [one_mul, show (0 : ℝ) ≤ 1 / 10 by norm_num, ↓reduceIte]
  have hexp_lhs : Real.exp (-(1 / 10 : ℝ)) < 10 / 11 := by
    have hgt : (11 / 10 : ℝ) < Real.exp (1 / 10 : ℝ) := by
      have h1 := Real.add_one_lt_exp (by norm_num : (1 / 10 : ℝ) ≠ 0)
      linarith
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    nlinarith
  have hlhs : (1 / 11 : ℝ) < (gammaScaleMeasure 1 1).real (Set.Iic (1 / 10 : ℝ)) := by
    rw [hmeas]
    linarith
  have hexp_rhs : Real.exp (-((1 * 1 - (1 / 10 : ℝ)) ^ 2 / (2 * (1 / 10) * 1))) < 1 / 16 := by
    have hpow4 : (16 : ℝ) ≤ Real.exp 4 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := by gcongr
      rw [← Real.exp_nat_mul] at h4
      norm_num at h4 ⊢
      exact h4
    have h81 : (16 : ℝ) < Real.exp (81 / 20 : ℝ) :=
      lt_of_le_of_lt hpow4 (Real.exp_lt_exp.mpr (by norm_num))
    have hneg : Real.exp (-(81 / 20 : ℝ)) < 1 / 16 := by
      rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
      nlinarith
    have hval : -((1 * 1 - (1 / 10 : ℝ)) ^ 2 / (2 * (1 / 10) * 1)) = -(81 / 20 : ℝ) := by norm_num
    rw [hval]
    exact hneg
  linarith

/-! ### Gamma Upper-Tail Mills-Type Bounds and Asymptotics -/

private lemma gammaMeasure_Ici_eq_mul_integral {α r x : ℝ} (ha : 0 < α) (hr : 0 < r) (hx : 0 ≤ x) :
    (gammaMeasure α r).real (Set.Ici x) =
      r ^ α * (∫ t in Set.Ioi x, t ^ (α - 1) * Real.exp (-(r * t))) / Real.Gamma α := by
  have _ : IsProbabilityMeasure (gammaMeasure α r) := isProbabilityMeasure_gammaMeasure ha hr
  have hiic : (gammaMeasure α r).real (Set.Ici x) = (gammaMeasure α r).real (Set.Ioi x) := by
    have hsplit : Set.Ici x = {x} ∪ Set.Ioi x := by ext t; simp [le_iff_eq_or_lt]
    rw [hsplit, measureReal_union (by simp) measurableSet_Ioi,
      Measure.real, measure_singleton, ENNReal.toReal_zero, zero_add]
  rw [hiic, TauCeti.Probability.measureReal_Ioi_gammaMeasure ha hr x,
    ← Real.regularizedUpperGamma_eq_one_sub ha, Real.regularizedUpperGamma_of_pos_left ha,
    Real.integral_Ioi_rpow_mul_exp_neg_mul α hr hx, ← mul_assoc, ← Real.rpow_add hr,
    add_neg_cancel, Real.rpow_zero, one_mul]

/-- Lower Mills-type bound on the Gamma survival probability: for `1 ≤ α`, `0 < r`, and `0 < x`,
`r ^ (α - 1) * x ^ (α - 1) * exp (-(r * x)) / Gamma α ≤ (gammaMeasure α r).real (Set.Ici x)`. -/
theorem le_gammaMeasure_Ici {α r : ℝ} (ha : 1 ≤ α) (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    r ^ (α - 1) * x ^ (α - 1) * Real.exp (-(r * x)) / Real.Gamma α ≤
      (gammaMeasure α r).real (Set.Ici x) := by
  have ha0 : 0 < α := lt_of_lt_of_le zero_lt_one ha
  rw [gammaMeasure_Ici_eq_mul_integral ha0 hr hx.le]
  have hint := Real.le_integral_Ioi_rpow_mul_exp_neg_mul ha hr hx
  have hconst : 0 ≤ r ^ α / Real.Gamma α :=
    div_nonneg (Real.rpow_nonneg hr.le α) (Real.Gamma_pos_of_pos ha0).le
  have hstep := mul_le_mul_of_nonneg_left hint hconst
  refine le_trans ?_ (hstep.trans_eq (by ring))
  have hrpow : r ^ α = r ^ (α - 1) * r := by
    rw [← Real.rpow_add_one hr.ne' (α - 1), sub_add_cancel]
  rw [hrpow]
  field_simp [hr.ne', (Real.Gamma_pos_of_pos ha0).ne']
  exact le_rfl

/-- Upper Mills-type bound on the Gamma survival probability: for `1 ≤ α`, `0 < r`, and
`(α - 1) / r < x`, `(gammaMeasure α r).real (Set.Ici x)` is bounded above by
`r ^ α * x ^ (α - 1) * exp (-(r * x)) / (Gamma α * (r - (α - 1) / x))`. -/
theorem gammaMeasure_Ici_le {α r : ℝ} (ha : 1 ≤ α) (hr : 0 < r) {x : ℝ} (hx : (α - 1) / r < x) :
    (gammaMeasure α r).real (Set.Ici x) ≤
      r ^ α * x ^ (α - 1) * Real.exp (-(r * x)) / (Real.Gamma α * (r - (α - 1) / x)) := by
  have ha0 : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hx0 : 0 < x := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr ha) hr.le) hx
  rw [gammaMeasure_Ici_eq_mul_integral ha0 hr hx0.le]
  have hint := (Real.integral_Ioi_rpow_mul_exp_neg_mul_bounds ha hr hx).2
  have hconst : 0 ≤ r ^ α / Real.Gamma α :=
    div_nonneg (Real.rpow_nonneg hr.le α) (Real.Gamma_pos_of_pos ha0).le
  have hstep := mul_le_mul_of_nonneg_left hint hconst
  refine (le_trans (le_of_eq (by ring)) hstep).trans_eq ?_
  rw [div_mul_div_comm]
  ring

/-- Exact upper-tail asymptotic equivalence for the Gamma survival probability: for `1 ≤ α` and
`0 < r`,
`(gammaMeasure α r).real (Set.Ici x) / (r ^ (α - 1) * x ^ (α - 1) * exp (-(r * x)) / Gamma α) → 1`
as `x → ∞`. -/
theorem tendsto_gammaMeasure_Ici_div_atTop {α r : ℝ} (ha : 1 ≤ α) (hr : 0 < r) :
    Filter.Tendsto
      (fun x : ℝ ↦
        (gammaMeasure α r).real (Set.Ici x) /
          (r ^ (α - 1) * x ^ (α - 1) * Real.exp (-(r * x)) / Real.Gamma α))
      Filter.atTop (nhds 1) := by
  have ha0 : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos ha0).ne'
  have hrpow : r ^ α = r ^ (α - 1) * r := by
    rw [← Real.rpow_add_one hr.ne' (α - 1), sub_add_cancel]
  have hrpow0 : r ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hr (α - 1)).ne'
  refine (Real.tendsto_integral_Ioi_rpow_mul_exp_neg_div_atTop ha hr).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [gammaMeasure_Ici_eq_mul_integral ha0 hr hx.le, hrpow]
  field_simp [hr.ne', hG, hrpow0]

end ProbabilityTheory

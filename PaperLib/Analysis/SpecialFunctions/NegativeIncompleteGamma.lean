module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Small-Argument Limits and Bounds for Negative-Shape Incomplete Gamma

This module establishes quantitative two-sided bounds and small-argument limit theorems for the
real upper incomplete Gamma function `Real.upperIncompleteGamma` ($\Gamma(s, x)$) and its scaled
Laplace-tail form `Real.scaledUpperGamma`
($\Psi(s, x) = x^{-s}\Gamma(s, x) = \int_1^\infty t^{s - 1}\mathrm{e}^{-x t}\,\mathrm{d}t$,
reusing `Real.upperIncompleteGamma_add_one_of_pos_right` and
`Real.integral_Ioi_one_rpow_mul_exp_neg_mul`) in the negative-shape regime $s < 0$.

## Main declarations

* `Real.scaledUpperGamma_eq_neg_div_exp_add`: shifted recurrence identity
  $\Psi(s, x) = -\frac{1}{s}\mathrm{e}^{-x} + \frac{1}{s}x^{-s}\Gamma(s + 1, x)$ for $s \ne 0$
  and $x > 0$.
* `Real.scaledUpperGamma_le_neg_div_exp`, `Real.scaledUpperGamma_le_neg_inv`:
  uniform upper bounds $\Psi(s, x) \le -\frac{1}{s}\mathrm{e}^{-x} \le -\frac{1}{s}$ for $s < 0$
  and $x > 0$.
* `Real.upperIncompleteGamma_le_neg_rpow_div`:
  tail bound $\Gamma(a, x) \le -x^a / a$ for $a < 0$ and $x > 0$.
* `Real.neg_div_exp_sub_le_scaledUpperGamma`:
  uniform lower bound $-\frac{1}{s}\mathrm{e}^{-x} - \frac{x}{(-s)(-(s + 1))} \le \Psi(s, x)$ for
  $s < -1$ and $x > 0$.
* `Real.tendsto_scaledUpperGamma_nhdsWithin_zero`:
  small-argument limit $\lim_{x \to 0^+} \Psi(s, x) = -1 / s$ for every fixed $s < 0$.
* `Real.tendsto_mul_scaledUpperGamma_one_sub`:
  simultaneous asymptotic
  $\lim_{\alpha, \mathcal{F}} (s_\alpha - 1)\Psi(1 - s_\alpha, x_\alpha) = 1$ along any nontrivial
  filter $\mathcal{F}$ with $s_\alpha \to +\infty$ and $x_\alpha \to 0^+$.
* `Real.scaledUpperGamma_neg_one_one_le`, `Real.upperIncompleteGamma_neg_one_two_le`,
  `Real.scaledUpperGamma_neg_two_one_bounds`: concrete witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Shifted recurrence and quantitative bounds for negative-shape incomplete Gamma -/

/-- Shifted recurrence identity for the scaled upper incomplete Gamma function: for `s ≠ 0` and
`0 < x`, `scaledUpperGamma s x = -(1 / s) * exp (-x) + (1 / s) * (x ^ (-s) * Γ(s + 1, x))`. -/
theorem scaledUpperGamma_eq_neg_div_exp_add {s x : ℝ} (hs : s ≠ 0) (hx : 0 < x) :
    scaledUpperGamma s x =
      -(1 / s) * Real.exp (-x) + (1 / s) * (x ^ (-s) * upperIncompleteGamma (s + 1) x) := by
  have hpow : x ^ (-s) * x ^ s = 1 := by
    rw [← rpow_add hx, neg_add_cancel, rpow_zero]
  have hs_inv : (1 / s) * s = 1 := one_div_mul_cancel hs
  rw [upperIncompleteGamma_add_one_of_pos_right s hx, scaledUpperGamma_def]
  calc
    x ^ (-s) * upperIncompleteGamma s x
      = 1 * (x ^ (-s) * upperIncompleteGamma s x) := (one_mul _).symm
    _ = ((1 / s) * s) * (x ^ (-s) * upperIncompleteGamma s x) := by rw [hs_inv]
    _ = -(1 / s) * Real.exp (-x) +
          (1 / s) * (s * (x ^ (-s) * upperIncompleteGamma s x) +
            1 * Real.exp (-x)) := by ring
    _ = -(1 / s) * Real.exp (-x) +
          (1 / s) * (x ^ (-s) * (s * upperIncompleteGamma s x + x ^ s * Real.exp (-x))) := by
        rw [← hpow]
        ring

/-- Exponentially weighted upper bound on `scaledUpperGamma` for negative shape: for `s < 0` and
`0 < x`, `scaledUpperGamma s x ≤ -(1 / s) * exp (-x)`. -/
theorem scaledUpperGamma_le_neg_div_exp {s x : ℝ} (hs : s < 0) (hx : 0 < x) :
    scaledUpperGamma s x ≤ -(1 / s) * Real.exp (-x) := by
  rw [scaledUpperGamma_eq_neg_div_exp_add hs.ne hx]
  have hnonneg : 0 ≤ x ^ (-s) * upperIncompleteGamma (s + 1) x :=
    mul_nonneg (rpow_nonneg hx.le (-s)) (upperIncompleteGamma_nonneg (s + 1) x)
  have hnonpos : (1 / s) * (x ^ (-s) * upperIncompleteGamma (s + 1) x) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (one_div_neg.2 hs).le hnonneg
  linarith

/-- Uniform constant upper bound on `scaledUpperGamma` for negative shape: for `s < 0` and `0 < x`,
`scaledUpperGamma s x ≤ -(1 / s)`. -/
theorem scaledUpperGamma_le_neg_inv {s x : ℝ} (hs : s < 0) (hx : 0 < x) :
    scaledUpperGamma s x ≤ -(1 / s) := by
  refine (scaledUpperGamma_le_neg_div_exp hs hx).trans ?_
  exact mul_le_of_le_one_right (neg_pos.2 (one_div_neg.2 hs)).le
    (exp_le_one_iff.2 (neg_nonpos.2 hx.le))

/-- Elementary power upper bound on `upperIncompleteGamma` for negative shape: for `a < 0` and
`0 < x`, `upperIncompleteGamma a x ≤ -(x ^ a / a)`. -/
theorem upperIncompleteGamma_le_neg_rpow_div {a x : ℝ} (ha : a < 0) (hx : 0 < x) :
    upperIncompleteGamma a x ≤ -(x ^ a / a) := by
  have hderiv : ∀ t ∈ Ici x, HasDerivAt (fun u : ℝ ↦ u ^ a / a) (t ^ (a - 1)) t := by
    intro t ht
    have h1 := (hasDerivAt_rpow_const (p := a) (Or.inl (hx.trans_le ht).ne')).div_const a
    simpa only [mul_div_cancel_left₀ _ ha.ne] using h1
  have hnonneg : ∀ t ∈ Ioi x, 0 ≤ t ^ (a - 1) :=
    fun t ht ↦ rpow_nonneg (hx.trans ht).le (a - 1)
  have htend : Tendsto (fun t : ℝ ↦ t ^ a / a) atTop (𝓝 0) := by
    simpa only [neg_neg, zero_div] using (tendsto_rpow_neg_atTop (neg_pos.2 ha)).div_const a
  have hint_rpow : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1)) (Ioi x) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend
  have hint_val : ∫ t in Ioi x, t ^ (a - 1) = -(x ^ a / a) := by
    simpa only [zero_sub] using integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  rw [upperIncompleteGamma_eq_integral hx.le, ← hint_val]
  refine setIntegral_mono_on (integrableOn_rpow_mul_exp_neg_Ioi hx) hint_rpow measurableSet_Ioi
    fun t (ht : x < t) ↦ ?_
  exact mul_le_of_le_one_right (rpow_nonneg (hx.trans ht).le (a - 1))
    (exp_le_one_iff.2 (neg_nonpos.2 (hx.trans ht).le))

/-- Uniform lower bound on `scaledUpperGamma` for `s < -1` and `0 < x`:
`-(1 / s) * exp (-x) - x / ((-s) * (-(s + 1))) ≤ scaledUpperGamma s x`. -/
theorem neg_div_exp_sub_le_scaledUpperGamma {s x : ℝ} (hs : s < -1) (hx : 0 < x) :
    -(1 / s) * Real.exp (-x) - x / ((-s) * (-(s + 1))) ≤ scaledUpperGamma s x := by
  have hs0 : s ≠ 0 := by linarith
  have hs_neg : s < 0 := by linarith
  have hs1_neg : s + 1 < 0 := by linarith
  have hs1_ne : s + 1 ≠ 0 := hs1_neg.ne
  have hub : x ^ (-s) * upperIncompleteGamma (s + 1) x ≤ x / (-(s + 1)) := by
    have h1 := mul_le_mul_of_nonneg_left
      (upperIncompleteGamma_le_neg_rpow_div hs1_neg hx) (rpow_nonneg hx.le (-s))
    have hpow : x ^ (-s) * x ^ (s + 1) = x := by
      rw [← rpow_add hx, show -s + (s + 1) = 1 by ring, rpow_one]
    refine h1.trans_eq ?_
    calc
      x ^ (-s) * -(x ^ (s + 1) / (s + 1))
        = -((x ^ (-s) * x ^ (s + 1)) / (s + 1)) := by
            field_simp [hs1_ne]
      _ = x / (-(s + 1)) := by
            rw [hpow]
            field_simp [hs1_ne]
  have hmul := mul_le_mul_of_nonpos_left hub (one_div_neg.2 hs_neg).le
  rw [scaledUpperGamma_eq_neg_div_exp_add hs0 hx]
  have halg : (1 / s) * (x / (-(s + 1))) = -(x / ((-s) * (-(s + 1)))) := by
    field_simp [hs0, hs1_ne]
  linarith

/-! ### Small-argument limits for negative-shape scaled upper incomplete Gamma -/

private lemma upperIncompleteGamma_zero_le_neg_log_add {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    upperIncompleteGamma 0 x ≤ -Real.log x + upperIncompleteGamma 0 1 := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ ((0 : ℝ) - 1) * Real.exp (-t)) (Ioi x) :=
    integrableOn_rpow_mul_exp_neg_Ioi hx0
  have hunion :
      ∫ t in Ioi x, t ^ ((0 : ℝ) - 1) * Real.exp (-t) =
        (∫ t in Ioc x 1, t ^ ((0 : ℝ) - 1) * Real.exp (-t)) +
          ∫ t in Ioi 1, t ^ ((0 : ℝ) - 1) * Real.exp (-t) := by
    have h := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx1.le))
    rwa [Ioc_union_Ioi_eq_Ioi hx1.le] at h
  have hint_inv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc x 1) :=
    (continuousOn_inv₀.mono fun t (ht : t ∈ Icc x 1) ↦
      (hx0.trans_le ht.1).ne').integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmono : ∫ t in Ioc x 1, t ^ ((0 : ℝ) - 1) * Real.exp (-t) ≤ ∫ t in Ioc x 1, t⁻¹ := by
    refine setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self) hint_inv measurableSet_Ioc
      fun t (ht : t ∈ Ioc x 1) ↦ ?_
    have ht0 : 0 < t := hx0.trans ht.1
    rw [show (0 : ℝ) - 1 = -1 by ring, rpow_neg_one]
    exact mul_le_of_le_one_right (inv_nonneg.2 ht0.le) (exp_le_one_iff.2 (neg_nonpos.2 ht0.le))
  have hlog : ∫ t in Ioc x 1, t⁻¹ = -Real.log x := by
    rw [← intervalIntegral.integral_of_le hx1.le, integral_inv_of_pos hx0 zero_lt_one, one_div,
      Real.log_inv]
  rw [upperIncompleteGamma_eq_integral hx0.le, upperIncompleteGamma_eq_integral zero_le_one]
  calc
    ∫ t in Ioi x, t ^ ((0 : ℝ) - 1) * Real.exp (-t)
      = (∫ t in Ioc x 1, t ^ ((0 : ℝ) - 1) * Real.exp (-t)) +
          ∫ t in Ioi 1, t ^ ((0 : ℝ) - 1) * Real.exp (-t) := hunion
    _ ≤ (∫ t in Ioc x 1, t⁻¹) +
          ∫ t in Ioi (1 : ℝ), t ^ ((0 : ℝ) - 1) * Real.exp (-t) := by
        gcongr
    _ = -Real.log x + ∫ t in Ioi (1 : ℝ), t ^ ((0 : ℝ) - 1) * Real.exp (-t) := by
        rw [hlog]

private lemma tendsto_rpow_neg_mul_upperIncompleteGamma_add_one {s : ℝ} (hs : s < 0) :
    Tendsto (fun x : ℝ ↦ x ^ (-s) * upperIncompleteGamma (s + 1) x)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hid : Tendsto (fun x : ℝ ↦ x) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := nhdsWithin_le_nhds
  rcases lt_trichotomy s (-1) with hs1 | rfl | hs1
  · have hs1_ne : s + 1 ≠ 0 := by linarith
    have htend : Tendsto (fun x : ℝ ↦ x / (-(s + 1))) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      simpa only [zero_div] using hid.div_const (-(s + 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with x (hx : 0 < x)
      exact mul_nonneg (rpow_nonneg hx.le (-s)) (upperIncompleteGamma_nonneg (s + 1) x)
    · filter_upwards [eventually_mem_nhdsWithin] with x (hx : 0 < x)
      have h1 := mul_le_mul_of_nonneg_left
        (upperIncompleteGamma_le_neg_rpow_div (by linarith : s + 1 < 0) hx)
        (rpow_nonneg hx.le (-s))
      have hpow : x ^ (-s) * x ^ (s + 1) = x := by
        rw [← rpow_add hx, show -s + (s + 1) = 1 by ring, rpow_one]
      refine h1.trans_eq ?_
      calc
        x ^ (-s) * -(x ^ (s + 1) / (s + 1))
          = -((x ^ (-s) * x ^ (s + 1)) / (s + 1)) := by field_simp [hs1_ne]
        _ = x / (-(s + 1)) := by
              rw [hpow]
              field_simp [hs1_ne]
  · have hlog : Tendsto (fun x : ℝ ↦ Real.log x * x ^ (1 : ℝ))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
      tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have hlin : Tendsto (fun x : ℝ ↦ x * upperIncompleteGamma 0 1)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      simpa only [zero_mul] using hid.mul_const (upperIncompleteGamma 0 1)
    have htend : Tendsto
        (fun x : ℝ ↦ -(Real.log x * x ^ (1 : ℝ)) + x * upperIncompleteGamma 0 1)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      simpa only [neg_zero, zero_add] using hlog.neg.add hlin
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with x (hx : 0 < x)
      exact mul_nonneg (rpow_nonneg hx.le _) (upperIncompleteGamma_nonneg _ x)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      have hle := mul_le_mul_of_nonneg_left
        (upperIncompleteGamma_zero_le_neg_log_add hx.1 hx.2) hx.1.le
      rw [neg_neg, neg_add_cancel, rpow_one]
      exact hle.trans_eq (by ring)
  · have hs1_pos : 0 < s + 1 := by linarith
    have hns_pos : 0 < -s := by linarith
    have hrpow : Tendsto (fun x : ℝ ↦ x ^ (-s)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      have hcont := (continuousAt_rpow_const 0 (-s) (Or.inr hns_pos.le)).tendsto
      rw [zero_rpow hns_pos.ne'] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    have htend : Tendsto (fun x : ℝ ↦ x ^ (-s) * Real.Gamma (s + 1))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      simpa only [zero_mul] using hrpow.mul_const (Real.Gamma (s + 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with x (hx : 0 < x)
      exact mul_nonneg (rpow_nonneg hx.le (-s)) (upperIncompleteGamma_nonneg (s + 1) x)
    · filter_upwards [eventually_mem_nhdsWithin] with x (hx : 0 < x)
      exact mul_le_mul_of_nonneg_left (upperIncompleteGamma_le_gamma hs1_pos x)
        (rpow_nonneg hx.le (-s))

/-- Small-argument right limit of `scaledUpperGamma s`: for every fixed `s < 0`,
`scaledUpperGamma s x → -(1 / s)` as `x → 0⁺`. -/
theorem tendsto_scaledUpperGamma_nhdsWithin_zero {s : ℝ} (hs : s < 0) :
    Tendsto (scaledUpperGamma s) (nhdsWithin 0 (Ioi 0)) (𝓝 (-(1 / s))) := by
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x)) (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    have hcont := (continuous_exp.comp continuous_neg).tendsto (0 : ℝ)
    simp only [Function.comp_apply, neg_zero, exp_zero] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun x : ℝ ↦ -(1 / s) * Real.exp (-x))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (-(1 / s))) := by
    simpa only [mul_one] using hexp.const_mul (-(1 / s))
  have h2 := (tendsto_rpow_neg_mul_upperIncompleteGamma_add_one hs).const_mul (1 / s)
  rw [mul_zero] at h2
  have hsum : Tendsto
      (fun x : ℝ ↦ -(1 / s) * Real.exp (-x) + (1 / s) * (x ^ (-s) * upperIncompleteGamma (s + 1) x))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (-(1 / s))) := by
    simpa only [add_zero] using h1.add h2
  refine hsum.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with x (hx : 0 < x)
  exact (scaledUpperGamma_eq_neg_div_exp_add hs.ne hx).symm

/-- Simultaneous asymptotic limit along any filter `l`: if `s a → +∞` and `x a → 0⁺`
along `l`, then `(s a - 1) * scaledUpperGamma (1 - s a) (x a) → 1`. -/
theorem tendsto_mul_scaledUpperGamma_one_sub {α : Type*} {l : Filter α}
    {s x : α → ℝ} (hs : Tendsto s l atTop) (hx : Tendsto x l (nhdsWithin 0 (Ioi 0))) :
    Tendsto (fun a ↦ (s a - 1) * scaledUpperGamma (1 - s a) (x a)) l (𝓝 1) := by
  have hx0 : Tendsto x l (𝓝 0) := hx.mono_right nhdsWithin_le_nhds
  have hexp : Tendsto (fun a ↦ Real.exp (-x a)) l (𝓝 1) := by
    have hcont := (continuous_exp.comp continuous_neg).tendsto (0 : ℝ)
    simp only [Function.comp_apply, neg_zero, exp_zero] at hcont
    exact hcont.comp hx0
  have hs2 : Tendsto (fun a ↦ s a - 2) l atTop :=
    tendsto_atTop_add_const_right l (-2) hs
  have hdiv : Tendsto (fun a ↦ x a / (s a - 2)) l (𝓝 0) := hx0.div_atTop hs2
  have hlow : Tendsto (fun a ↦ Real.exp (-x a) - x a / (s a - 2)) l (𝓝 1) := by
    simpa only [sub_zero] using hexp.sub hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hexp ?_ ?_
  · filter_upwards [hs.eventually (eventually_gt_atTop (2 : ℝ)),
      hx.eventually eventually_mem_nhdsWithin] with a hsa (hxa : 0 < x a)
    have h1sa : 1 - s a < -1 := by linarith
    have hsa1_pos : 0 < s a - 1 := by linarith
    have h1sa_ne : 1 - s a ≠ 0 := by linarith
    have hsa2_ne : s a - 2 ≠ 0 := by linarith
    have hlb := mul_le_mul_of_nonneg_left
      (neg_div_exp_sub_le_scaledUpperGamma h1sa hxa) hsa1_pos.le
    refine le_trans ?_ hlb
    have h1 : (s a - 1) * (-(1 / (1 - s a)) * Real.exp (-x a)) = Real.exp (-x a) := by
      field_simp [h1sa_ne]
      ring
    have h2 : (s a - 1) * (x a / ((-(1 - s a)) * (-((1 - s a) + 1)))) = x a / (s a - 2) := by
      have hden : (-(1 - s a)) * (-((1 - s a) + 1)) = (s a - 1) * (s a - 2) := by ring
      rw [hden]
      field_simp [hsa1_pos.ne', hsa2_ne]
    rw [mul_sub, h1, h2]
  · filter_upwards [hs.eventually (eventually_gt_atTop (2 : ℝ)),
      hx.eventually eventually_mem_nhdsWithin] with a hsa (hxa : 0 < x a)
    have h1sa : 1 - s a < 0 := by linarith
    have hsa1_pos : 0 < s a - 1 := by linarith
    have h1sa_ne : 1 - s a ≠ 0 := by linarith
    have hub := mul_le_mul_of_nonneg_left
      (scaledUpperGamma_le_neg_div_exp h1sa hxa) hsa1_pos.le
    refine hub.trans_eq ?_
    field_simp [h1sa_ne]
    ring

/-! ### Concrete evaluation and bound witnesses -/

/-- Concrete exponential bound witness: `scaledUpperGamma (-1) 1 ≤ exp (-1)`. -/
theorem scaledUpperGamma_neg_one_one_le : scaledUpperGamma (-1) 1 ≤ Real.exp (-1) := by
  simpa using scaledUpperGamma_le_neg_div_exp (s := -1) (x := 1) (by norm_num) zero_lt_one

/-- Concrete power-tail bound witness: `upperIncompleteGamma (-1) 2 ≤ 1 / 2`. -/
theorem upperIncompleteGamma_neg_one_two_le : upperIncompleteGamma (-1) 2 ≤ 1 / 2 := by
  have h := upperIncompleteGamma_le_neg_rpow_div (a := -1) (x := 2) (by norm_num) (by norm_num)
  rwa [rpow_neg_one, show -((2 : ℝ)⁻¹ / (-1 : ℝ)) = 1 / 2 by norm_num] at h

/-- Concrete two-sided quantitative witness at `(s, x) = (-2, 1)`. -/
theorem scaledUpperGamma_neg_two_one_bounds :
    Real.exp (-1) / 2 - 1 / 2 ≤ scaledUpperGamma (-2) 1 ∧
      scaledUpperGamma (-2) 1 ≤ Real.exp (-1) / 2 := by
  refine ⟨?_, ?_⟩
  · have h := neg_div_exp_sub_le_scaledUpperGamma (s := -2) (x := 1)
      (by norm_num) zero_lt_one
    convert h using 1
    ring
  · have h := scaledUpperGamma_le_neg_div_exp (s := -2) (x := 1) (by norm_num) zero_lt_one
    convert h using 1
    ring

end Real

end

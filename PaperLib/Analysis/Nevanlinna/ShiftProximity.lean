module

public import PaperLib.Analysis.MeromorphicDifference.CharacteristicShift
public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.IteratedOrderAsymptotics
public import PaperLib.Analysis.Nevanlinna.SubnormalShift

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.PoissonJensen
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Shifted Characteristic Sandwiches and Shift-Quotient Proximity Bounds

This module establishes unconditional additive-shift inequalities for the Nevanlinna counting
and characteristic functions, the Goldberg--Ostrovskii `(1 + o(1))` shifted characteristic
sandwich for nonconstant meromorphic functions, generalized fractional inverse-distance circle
average bounds, and quantitative proximity estimates for shifted quotients `f(z + ξ₁) / f(z + ξ₂)`
of finite `(p, q)`-order meromorphic functions:

1. **Unconditional additive shift bounds (`r + ‖c‖`) and Goldberg--Ostrovskii sandwich**:
   The Stieltjes integral identity for nonnegative locally finitely supported divisors yields
   `logCounting_translate_le_add`, `logCounting_shift_le_add`, and the unconditional bound
   `characteristic_shift_top_le_add` (requiring no nonconstancy assumption), together with
   `characteristic_shift_top_le_one_add_eps`, `eventually_characteristic_shift_sandwich`,
   `tendsto_characteristic_shift_div`, and `exists_characteristic_shift_sandwich` for nonconstant
   meromorphic functions.
2. **Fractional `posLog` and inverse-distance circle averages**:
   `Real.posLog_one_add_le_rpow_div` bounds `log⁺ (1 + t) ≤ t ^ α / α` for `t ≥ 0`,
   `α ∈ (0, 1]`, and `circleIntegrable_norm_sub_rpow_neg`, `circleAverage_norm_sub_rpow_neg_le`
   bound the circle average of `‖w - u‖ ^ (-α)` for all `α ∈ (0, 1)`.
3. **Shift-quotient proximity bounds (`(1, 1)` and `(p, q)` with `p ≥ q ≥ 2`)**:
   `isBigO_proximity_shift_div_rpow_of_pqOrder_one_one` gives
   `m(r, f(z + ξ₁) / f(z + ξ₂)) = O(r ^ (ρ - 1 + ε))` when `pqOrder 1 1 f < ⊤`, and
   `isBigO_proximity_shift_div_iteratedExp_of_pqOrder` gives
   `m(r, f(z + ξ₁) / f(z + ξ₂)) = O(exp_{p-1}((log_{q-1} r) ^ (ρ + ε)))` when `p ≥ q ≥ 2`
   and `pqOrder p q f < ⊤`.

## Main declarations

* `Real.posLog_one_add_le_rpow_div`
* `ValueDistribution.logCounting_translate_le_add`
* `ValueDistribution.logCounting_shift_le_add`
* `ValueDistribution.characteristic_shift_top_le_add`
* `ValueDistribution.characteristic_top_le_shift_add`
* `ValueDistribution.characteristic_shift_top_le_one_add_eps`
* `ValueDistribution.eventually_characteristic_shift_sandwich`
* `ValueDistribution.tendsto_characteristic_shift_div`
* `ValueDistribution.exists_characteristic_shift_sandwich`
* `ValueDistribution.circleIntegrable_norm_sub_rpow_neg`
* `ValueDistribution.circleAverage_norm_sub_rpow_neg_le`
* `ValueDistribution.isBigO_proximity_shift_div_rpow_of_pqOrder_one_one`
* `ValueDistribution.isBigO_proximity_shift_div_iteratedExp_of_pqOrder`
-/

public section

namespace Real

/-- Elementary fractional upper bound on `posLog (1 + t)`: for `t ≥ 0` and `0 < α ≤ 1`,
`posLog (1 + t) ≤ t ^ α / α`. -/
theorem posLog_one_add_le_rpow_div {t α : ℝ} (ht : 0 ≤ t) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    posLog (1 + t) ≤ t ^ α / α := by
  have h1t : 1 ≤ 1 + t := by linarith
  have hpow : (1 + t) ^ α ≤ 1 + t ^ α := by
    simpa [one_rpow] using rpow_add_le_add_rpow zero_le_one ht hα₀.le hα₁
  have hlog : α * log (1 + t) ≤ t ^ α := by
    have h1 := log_le_sub_one_of_pos (rpow_pos_of_pos (by linarith : 0 < 1 + t) α)
    rw [log_rpow (by linarith : 0 < 1 + t)] at h1
    linarith
  rw [posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact h1t)]
  exact (le_div_iff₀ hα₀).mpr (by linarith)

end Real

namespace ValueDistribution

open Asymptotics Filter MeasureTheory MeromorphicOn Metric Real Set Topology

/-! ### Section 1: Additive Shift Bounds and the Goldberg--Ostrovskii Sandwich -/

section AdditiveShift

private noncomputable def divisorCounting {E : Type*} [NormedAddCommGroup E]
    (D : Function.locallyFinsupp E ℤ) (t : ℝ) : ℝ :=
  ∑ᶠ z ∈ closedBall (0 : E) t, (D z : ℝ)

private lemma divisorCounting_nonneg {E : Type*} [NormedAddCommGroup E]
    {D : Function.locallyFinsupp E ℤ} (hD : 0 ≤ D) (t : ℝ) :
    0 ≤ divisorCounting D t :=
  finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ Int.cast_nonneg (hD _)

private lemma finite_divisor_support_closedBall {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] (D : Function.locallyFinsupp E ℤ) (r : ℝ) :
    {z : E | z ∈ closedBall (0 : E) r ∧ D z ≠ 0}.Finite := by
  refine (Function.locallyFinsuppWithin.finiteSupport (D.toClosedBall r)
    (isCompact_closedBall (0 : E) |r|)).subset fun z hz ↦ ?_
  have hzr : z ∈ closedBall (0 : E) |r| :=
    closedBall_subset_closedBall (le_abs_self r) hz.1
  rw [Function.mem_support, Function.locallyFinsuppWithin.toClosedBall_eval_within _ hzr]
  exact hz.2

private lemma divisorCounting_eq_sum_of_subset {E : Type*} [NormedAddCommGroup E]
    (D : Function.locallyFinsupp E ℤ) (t : ℝ) {s : Finset E}
    (hs : {z : E | z ∈ closedBall (0 : E) t ∧ D z ≠ 0} ⊆ s) :
    divisorCounting D t =
      ∑ z ∈ s, (closedBall (0 : E) t).indicator (fun w ↦ (D w : ℝ)) z := by
  classical
  rw [divisorCounting, finsum_mem_eq_sum_of_subset _ (t := s.filter (· ∈ closedBall (0 : E) t))
    (fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨hs ⟨hz.1, Int.cast_ne_zero.mp (Function.mem_support.mp hz.2)⟩, hz.1⟩))
    (fun z hz ↦ (Finset.mem_filter.mp hz).2), Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ ↦ by
    by_cases hmem : z ∈ closedBall (0 : E) t <;> simp [Set.indicator, hmem]

private lemma divisorCounting_shift_le {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {D : Function.locallyFinsupp E ℤ} (hD : 0 ≤ D) (c : E) (t : ℝ) :
    divisorCounting (Function.locallyFinsupp.translate c D) t ≤
      divisorCounting D (t + ‖c‖) := by
  classical
  have hfin := finite_divisor_support_closedBall D (t + ‖c‖)
  have hsub : {z : E | z ∈ closedBall (0 : E) t ∧
      Function.locallyFinsupp.translate c D z ≠ 0} ⊆ hfin.toFinset.image (· - c) :=
    fun z hz ↦ by
      have hzc : z + c ∈ closedBall (0 : E) (t + ‖c‖) := by
        rw [mem_closedBall_zero_iff]
        linarith [mem_closedBall_zero_iff.mp hz.1, norm_add_le z c]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨z + c, hfin.mem_toFinset.mpr ⟨hzc, by simpa using hz.2⟩, add_sub_cancel_right z c⟩)
  rw [divisorCounting_eq_sum_of_subset _ t hsub,
    divisorCounting_eq_sum_of_subset D (t + ‖c‖) (fun w hw ↦ hfin.mem_toFinset.mpr hw),
    Finset.sum_image (fun x _ y _ hxy ↦ sub_left_inj.mp hxy)]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  by_cases hmem : w - c ∈ closedBall (0 : E) t
  · have hw : w ∈ closedBall (0 : E) (t + ‖c‖) := by
      rw [mem_closedBall_zero_iff] at hmem ⊢
      linarith [sub_add_cancel w c ▸ norm_add_le (w - c) c]
    simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hw,
      Function.locallyFinsupp.translate_apply]
  · simp only [Set.indicator_of_notMem hmem]
    exact Set.indicator_nonneg (fun _ _ ↦ Int.cast_nonneg (hD _)) w

private lemma logCounting_eq_sum_of_subset {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [DecidableEq E] (D : Function.locallyFinsupp E ℤ) {r : ℝ} (hr : 0 < r) {s : Finset E}
    (h0 : (0 : E) ∈ s) (hs : {z : E | z ∈ closedBall (0 : E) r ∧ D z ≠ 0} ⊆ s) :
    Function.locallyFinsuppWithin.logCounting D r =
      ∑ z ∈ s, if z = 0 then (D 0 : ℝ) * Real.log r
        else if ‖z‖ ≤ r then (D z : ℝ) * Real.log (r / ‖z‖) else 0 := by
  rw [Function.locallyFinsuppWithin.logCounting, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have habs : |r| = r := abs_of_pos hr
  have hsupp : Function.support (fun z : E ↦
      (D.toClosedBall r z : ℝ) * Real.log (r * ‖z‖⁻¹)) ⊆ s := by
    intro z hz
    rw [Function.mem_support] at hz
    have hmem : z ∈ closedBall (0 : E) r := by
      by_contra hnot
      have hnot' : z ∉ closedBall (0 : E) |r| := by rwa [habs]
      simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnot'] at hz
    have hmem' : z ∈ closedBall (0 : E) |r| := by rwa [habs]
    rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _ hmem'] at hz
    exact hs ⟨hmem, fun h0' ↦ hz (by simp [h0'])⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hsplit : ∑ z ∈ s, (if z = 0 then (D 0 : ℝ) * Real.log r
      else if ‖z‖ ≤ r then (D z : ℝ) * Real.log (r / ‖z‖) else 0) =
      (∑ z ∈ s, if z = 0 then 0 else if ‖z‖ ≤ r then
        (D z : ℝ) * Real.log (r / ‖z‖) else 0) + (D 0 : ℝ) * Real.log r := by
    have hrew : ∀ z ∈ s, (if z = 0 then (D 0 : ℝ) * Real.log r
        else if ‖z‖ ≤ r then (D z : ℝ) * Real.log (r / ‖z‖) else 0) =
        (if z = 0 then 0 else if ‖z‖ ≤ r then
          (D z : ℝ) * Real.log (r / ‖z‖) else 0) +
        (if z = 0 then (D 0 : ℝ) * Real.log r else 0) :=
      fun z _ ↦ by by_cases hz : z = 0 <;> simp [hz]
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_ite_eq' s 0]
    simp [h0]
  rw [hsplit]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz0 : z = 0
  · simp [hz0]
  · simp only [hz0, ↓reduceIte]
    by_cases hzr : ‖z‖ ≤ r
    · have hmem : z ∈ closedBall (0 : E) |r| := by
        rw [mem_closedBall_zero_iff, habs]; exact hzr
      simp only [hzr, ↓reduceIte,
        Function.locallyFinsuppWithin.toClosedBall_eval_within _ hmem, div_eq_mul_inv]
    · have hnot : z ∉ closedBall (0 : E) |r| := by
        rw [mem_closedBall_zero_iff, habs]; exact hzr
      simp only [hzr, ↓reduceIte,
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnot, Int.cast_zero, zero_mul]

private lemma eqOn_indicator_div_zero {a c : ℝ} :
    (uIoo a (max a c)).EqOn (fun t : ℝ ↦ (if c ≤ t then (1 : ℝ) else 0) / t) (fun _ ↦ 0) := by
  intro x hx
  rw [uIoo_of_le (le_max_left a c)] at hx
  have hxc : ¬ c ≤ x := fun hcx ↦ by
    rcases le_total c a with hca | hac
    · linarith [max_eq_left hca, hx.1, hx.2]
    · linarith [max_eq_right hac, hx.2]
  simp [hxc]

private lemma intervalIntegrable_indicator_div {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (if c ≤ t then (1 : ℝ) else 0) / t) volume a b := by
  by_cases hcb : c ≤ b
  · set m := max a c
    have hmb : m ≤ b := max_le hab hcb
    have hm_pos : 0 < m := ha.trans_le (le_max_left a c)
    exact ((intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo
        eqOn_indicator_div_zero.symm).trans
      ((ContinuousOn.intervalIntegrable fun x hx ↦
        (continuousAt_inv₀ (by
          rw [uIcc_of_le hmb] at hx; exact (hm_pos.trans_le hx.1).ne')).continuousWithinAt
        ).congr_uIoo fun x hx ↦ by
        rw [uIoo_of_le hmb] at hx; simp [(le_max_right a c).trans hx.1.le, one_div])
  · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun x hx ↦ by
      rw [uIoo_of_le hab] at hx; simp [show ¬ c ≤ x from fun h ↦ hcb (h.trans hx.2.le)]

private lemma intervalIntegral_indicator_div {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (if c ≤ t then (1 : ℝ) else 0) / t =
      (if c ≤ b then Real.log b - Real.log (max a c) else 0) := by
  have hb : 0 < b := ha.trans_le hab
  by_cases hcb : c ≤ b
  · simp only [hcb, ↓reduceIte]
    set m := max a c
    have hmb : m ≤ b := max_le hab hcb
    have hm_pos : 0 < m := ha.trans_le (le_max_left a c)
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_indicator_div ha (le_max_left a c))
        (intervalIntegrable_indicator_div hm_pos hmb),
      intervalIntegral.integral_congr_uIoo eqOn_indicator_div_zero,
      intervalIntegral.integral_zero, zero_add,
      intervalIntegral.integral_congr_uIoo (g := fun t : ℝ ↦ t⁻¹) fun t ht ↦ by
        rw [uIoo_of_le hmb] at ht; simp [(le_max_right a c).trans ht.1.le, one_div],
      integral_inv_of_pos hm_pos hb, Real.log_div hb.ne' hm_pos.ne']
  · simp only [hcb, ↓reduceIte]
    rw [intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
      rw [uIoo_of_le hab] at ht; simp [show ¬ c ≤ t from fun h ↦ hcb (h.trans ht.2.le)],
      intervalIntegral.integral_zero]

private lemma intervalIntegrable_divisorCounting_div_eq_logCounting_sub
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (D : Function.locallyFinsupp E ℤ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ divisorCounting D t / t) volume a b ∧
      ∫ t in a..b, divisorCounting D t / t =
        Function.locallyFinsuppWithin.logCounting D b -
          Function.locallyFinsuppWithin.logCounting D a := by
  classical
  have hb : 0 < b := ha.trans_le hab
  have hfin := finite_divisor_support_closedBall D b
  let s : Finset E := insert 0 hfin.toFinset
  have h0s : (0 : E) ∈ s := Finset.mem_insert_self 0 _
  have hsub_t : ∀ t ∈ uIcc a b,
      {z : E | z ∈ closedBall (0 : E) t ∧ D z ≠ 0} ⊆ s := fun t ht z hz ↦ by
    rw [uIcc_of_le hab] at ht
    exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr
      ⟨closedBall_subset_closedBall ht.2 hz.1, hz.2⟩))
  have hcongr : (uIcc a b).EqOn (fun t ↦ divisorCounting D t / t)
      (fun t ↦ ∑ z ∈ s, (D z : ℝ) * ((if ‖z‖ ≤ t then (1 : ℝ) else 0) / t)) := by
    intro t ht; dsimp only
    rw [divisorCounting_eq_sum_of_subset D t (hsub_t t ht), Finset.sum_div]
    exact Finset.sum_congr rfl fun z _ ↦ by
      by_cases hzt : ‖z‖ ≤ t <;> simp [hzt, div_eq_mul_inv]
  have hint_sum : IntervalIntegrable
      (fun t : ℝ ↦ ∑ z ∈ s, (D z : ℝ) * ((if ‖z‖ ≤ t then (1 : ℝ) else 0) / t)) volume a b := by
    have heq : (fun t : ℝ ↦ ∑ z ∈ s, (D z : ℝ) * ((if ‖z‖ ≤ t then (1 : ℝ) else 0) / t)) =
        ∑ z ∈ s, fun t : ℝ ↦ (D z : ℝ) * ((if ‖z‖ ≤ t then (1 : ℝ) else 0) / t) := by
      ext t; simp [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum s fun z _ ↦
      (intervalIntegrable_indicator_div (c := ‖z‖) ha hab).const_mul _
  refine ⟨hint_sum.congr (fun t ht ↦ (hcongr (uIoc_subset_uIcc ht)).symm), ?_⟩
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_finsetSum fun z _ ↦
      (intervalIntegrable_indicator_div (c := ‖z‖) ha hab).const_mul _,
    logCounting_eq_sum_of_subset D hb h0s
      (hsub_t b (by rw [uIcc_of_le hab]; exact ⟨hab, le_rfl⟩)),
    logCounting_eq_sum_of_subset D ha h0s
      (hsub_t a (by rw [uIcc_of_le hab]; exact ⟨le_rfl, hab⟩)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral_indicator_div ha hab]
  by_cases hz0 : z = 0
  · subst hz0; simp [hb.le, ha.le]; ring
  · simp only [hz0, ↓reduceIte]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    by_cases hzb : ‖z‖ ≤ b
    · simp only [hzb, ↓reduceIte]
      by_cases hza : ‖z‖ ≤ a
      · simp only [hza, ↓reduceIte, max_eq_left hza, Real.log_div hb.ne' hz_pos.ne',
          Real.log_div ha.ne' hz_pos.ne']; ring
      · simp only [hza, ↓reduceIte, sub_zero, max_eq_right (le_of_not_ge hza),
          Real.log_div hb.ne' hz_pos.ne']
    · simp [hzb, show ¬ ‖z‖ ≤ a from fun h ↦ hzb (h.trans hab)]

/-- **Additive radial shift bound for divisor counting functions**: for any proper normed additive
commutative group `E`, nonnegative `D : Function.locallyFinsupp E ℤ`, shift `c : E`, and
`1 ≤ R₀ ≤ r`, `logCounting (translate c D) r` is at most
`(1 + ‖c‖ / R₀) * logCounting D (r + ‖c‖) + logCounting (translate c D) R₀`. -/
theorem logCounting_translate_le_add {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {D : Function.locallyFinsupp E ℤ} (hD : 0 ≤ D) (c : E) {R₀ r : ℝ}
    (hR₀ : 1 ≤ R₀) (hr : R₀ ≤ r) :
    Function.locallyFinsuppWithin.logCounting (Function.locallyFinsupp.translate c D) r ≤
      (1 + ‖c‖ / R₀) * Function.locallyFinsuppWithin.logCounting D (r + ‖c‖) +
        Function.locallyFinsuppWithin.logCounting (Function.locallyFinsupp.translate c D) R₀ := by
  set s := ‖c‖
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀
  have hs_nn : 0 ≤ s := norm_nonneg c
  have h1 := intervalIntegrable_divisorCounting_div_eq_logCounting_sub
    (Function.locallyFinsupp.translate c D) hR₀_pos hr
  have h2 := intervalIntegrable_divisorCounting_div_eq_logCounting_sub
    D (by linarith : 0 < R₀ + s) (by linarith : R₀ + s ≤ r + s)
  have hint_shift : IntervalIntegrable (fun t : ℝ ↦ divisorCounting D (t + s) / (t + s))
      volume R₀ r := by
    simpa [add_sub_cancel_right] using h2.1.comp_add_right s
  have hmono : ∫ t in R₀..r,
        divisorCounting (Function.locallyFinsupp.translate c D) t / t ≤
      ∫ t in R₀..r, (1 + s / R₀) * (divisorCounting D (t + s) / (t + s)) := by
    refine intervalIntegral.integral_mono_on hr h1.1 (hint_shift.const_mul (1 + s / R₀))
      fun t ht ↦ ?_
    have ht_pos : 0 < t := hR₀_pos.trans_le ht.1
    have hts_pos : 0 < t + s := by linarith
    have hfrac : (t + s) / t ≤ 1 + s / R₀ := by
      rw [add_div, div_self ht_pos.ne']
      linarith [div_le_div_of_nonneg_left hs_nn hR₀_pos ht.1]
    calc divisorCounting (Function.locallyFinsupp.translate c D) t / t
        ≤ divisorCounting D (t + s) / t :=
          div_le_div_of_nonneg_right (divisorCounting_shift_le hD c t) ht_pos.le
      _ = ((t + s) / t) * (divisorCounting D (t + s) / (t + s)) := by
          field_simp [ht_pos.ne', hts_pos.ne']
      _ ≤ (1 + s / R₀) * (divisorCounting D (t + s) / (t + s)) :=
          mul_le_mul_of_nonneg_right hfrac
            (div_nonneg (divisorCounting_nonneg hD (t + s)) hts_pos.le)
  rw [h1.2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ divisorCounting D u / u) s, h2.2]
    at hmono
  have hN_nn : 0 ≤ Function.locallyFinsuppWithin.logCounting D (R₀ + s) :=
    Function.locallyFinsuppWithin.logCounting_nonneg hD (by linarith)
  have hk_nn : 0 ≤ 1 + s / R₀ := by positivity
  nlinarith

/-- **Additive radial shift bound for `ValueDistribution.logCounting`**: for any `f : 𝕜 → F`,
`a : WithTop F`, `c : 𝕜`, and `1 ≤ R₀ ≤ r`, `logCounting (fun z ↦ f (z + c)) a r` is at most
`(1 + ‖c‖ / R₀) * logCounting f a (r + ‖c‖) + logCounting (fun z ↦ f (z + c)) a R₀`. -/
theorem logCounting_shift_le_add {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : 𝕜 → F) (a : WithTop F) (c : 𝕜)
    {R₀ r : ℝ} (hR₀ : 1 ≤ R₀) (hr : R₀ ≤ r) :
    logCounting (fun z ↦ f (z + c)) a r ≤
      (1 + ‖c‖ / R₀) * logCounting f a (r + ‖c‖) +
        logCounting (fun z ↦ f (z + c)) a R₀ := by
  cases a with
  | top =>
    simp only [logCounting_top, divisor_shift_univ, Function.locallyFinsupp.negPart_translate]
    exact logCounting_translate_le_add (negPart_nonneg _) c hR₀ hr
  | coe a₀ =>
    have hshift : divisor (fun z ↦ f (z + c) - a₀) Set.univ =
        Function.locallyFinsupp.translate c (divisor (fun z ↦ f z - a₀) Set.univ) :=
      divisor_shift_univ (fun z ↦ f z - a₀) c
    simp only [logCounting_coe, hshift, Function.locallyFinsupp.posPart_translate]
    exact logCounting_translate_le_add (posPart_nonneg _) c hR₀ hr

/-- **Unconditional additive shift bound for `characteristic`**: for any meromorphic `f : ℂ → ℂ`,
shift `c : ℂ`, and `1 ≤ R₀ ≤ r`, `characteristic (fun z ↦ f (z + c)) ⊤ r` is at most
`(1 + ‖c‖ / R₀) * characteristic f ⊤ (r + ‖c‖)` plus
`characteristic (fun z ↦ f (z + c)) ⊤ R₀ - (1 + ‖c‖ / R₀) * cartanConstant f`. -/
theorem characteristic_shift_top_le_add {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ)
    {R₀ r : ℝ} (hR₀ : 1 ≤ R₀) (hr : R₀ ≤ r) :
    characteristic (fun z ↦ f (z + c)) ⊤ r ≤
      (1 + ‖c‖ / R₀) * characteristic f ⊤ (r + ‖c‖) +
        (characteristic (fun z ↦ f (z + c)) ⊤ R₀ - (1 + ‖c‖ / R₀) * cartanConstant f) := by
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀
  have hr_pos : 0 < r := hR₀_pos.trans_le hr
  have hrs_pos : 0 < r + ‖c‖ := by linarith [norm_nonneg c]
  have hf_shift : Meromorphic (fun z ↦ f (z + c)) :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  rw [characteristic_top_eq_circleAverage_add_cartanConstant hf_shift hr_pos.ne',
    characteristic_top_eq_circleAverage_add_cartanConstant hf hrs_pos.ne',
    characteristic_top_eq_circleAverage_add_cartanConstant hf_shift hR₀_pos.ne']
  have hint₁ : CircleIntegrable (logCounting (fun z ↦ f (z + c)) · r) 0 1 :=
    circleIntegrable_logCounting hf_shift
  have hint₂ : CircleIntegrable (logCounting f · (r + ‖c‖)) 0 1 :=
    circleIntegrable_logCounting hf
  have hint₃ : CircleIntegrable (logCounting (fun z ↦ f (z + c)) · R₀) 0 1 :=
    circleIntegrable_logCounting hf_shift
  set k : ℝ := 1 + ‖c‖ / R₀
  have havg : circleAverage (logCounting (fun z ↦ f (z + c)) · r) 0 1 ≤
      k * circleAverage (logCounting f · (r + ‖c‖)) 0 1 +
        circleAverage (logCounting (fun z ↦ f (z + c)) · R₀) 0 1 := by
    have hsmul : CircleIntegrable (k • fun a : ℂ ↦ logCounting f a (r + ‖c‖)) 0 1 :=
      hint₂.const_smul (a := k)
    rw [← smul_eq_mul, ← circleAverage_smul, ← circleAverage_add hsmul hint₃]
    exact circleAverage_mono hint₁ (hsmul.add hint₃) fun a _ ↦
      logCounting_shift_le_add f a c hR₀ hr
  linarith

/-- Symmetric unconditional additive shift lower bound for `characteristic` obtained by applying
`characteristic_shift_top_le_add` to `z ↦ f (z + c)` with shift `-c`. -/
theorem characteristic_top_le_shift_add {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ)
    {R₀ r : ℝ} (hR₀ : 1 ≤ R₀) (hr : R₀ ≤ r) :
    characteristic f ⊤ r ≤
      (1 + ‖c‖ / R₀) * characteristic (fun z ↦ f (z + c)) ⊤ (r + ‖c‖) +
        (characteristic f ⊤ R₀ - (1 + ‖c‖ / R₀) * cartanConstant (fun z ↦ f (z + c))) := by
  have hf_shift : Meromorphic (fun z ↦ f (z + c)) :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  have h := characteristic_shift_top_le_add hf_shift (-c) hR₀ hr
  have heq : (fun z ↦ f (z + c + -c)) = f := by ext z; simp
  simpa [heq, norm_neg] using h

private lemma eventually_codiscrete_comp_add {P : ℂ → Prop} (c : ℂ)
    (h : ∀ᶠ w in codiscrete ℂ, P w) : ∀ᶠ z in codiscrete ℂ, P (z + c) := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE] at h ⊢
  intro z
  have hmem : ∀ᶠ w in 𝓝[≠] (z + c), P w := h (z + c)
  change ∀ᶠ w in 𝓝[≠] z, P (w + c)
  rw [eventually_nhdsWithin_iff] at hmem ⊢
  have hcont : ContinuousAt (fun w : ℂ ↦ w + c) z := continuousAt_id.add continuousAt_const
  filter_upwards [hcont.preimage_mem_nhds hmem] with w hw hne
  exact hw (by simpa using hne)

private lemma not_eventuallyEq_codiscrete_const_shift {f : ℂ → ℂ}
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (c : ℂ) :
    ¬ ∃ w : ℂ, (fun z ↦ f (z + c)) =ᶠ[codiscrete ℂ] fun _ ↦ w := by
  rintro ⟨w, hw⟩
  refine hne ⟨w, ?_⟩
  have h1 := eventually_codiscrete_comp_add (-c) hw
  filter_upwards [h1] with z hz
  simpa using hz

/-- For a nonconstant meromorphic function `f : ℂ → ℂ`, every shift `c : ℂ`, and every `ε > 0`,
`characteristic (fun z ↦ f (z + c)) ⊤ r ≤ (1 + ε) * characteristic f ⊤ (r + ‖c‖)` eventually as
`r → +∞`. -/
theorem characteristic_shift_top_le_one_add_eps {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop,
      characteristic (fun z ↦ f (z + c)) ⊤ r ≤ (1 + ε) * characteristic f ⊤ (r + ‖c‖) := by
  set R₀ : ℝ := max 1 (2 * ‖c‖ / ε)
  have hR₀ : 1 ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀
  have hfrac : ‖c‖ / R₀ ≤ ε / 2 := by
    have h2 : 2 * ‖c‖ / ε ≤ R₀ := le_max_right _ _
    rw [div_le_iff₀ hR₀_pos]
    nlinarith [(div_le_iff₀ hε).mp h2]
  set K : ℝ :=
    characteristic (fun z ↦ f (z + c)) ⊤ R₀ - (1 + ‖c‖ / R₀) * cartanConstant f
  have hlim : Tendsto (fun r : ℝ ↦ characteristic f ⊤ (r + ‖c‖)) atTop atTop :=
    (tendsto_characteristic_top_atTop hf hne).comp
      (tendsto_id.atTop_add tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop R₀, hlim.eventually_ge_atTop (max 0 (2 * K / ε))] with
    r hr hT
  have hT_nn : 0 ≤ characteristic f ⊤ (r + ‖c‖) := (le_max_left 0 _).trans hT
  have hK_le : K ≤ (ε / 2) * characteristic f ⊤ (r + ‖c‖) := by
    nlinarith [(div_le_iff₀ hε).mp ((le_max_right 0 _).trans hT)]
  have hbase := characteristic_shift_top_le_add hf c hR₀ hr
  have hmul : (1 + ‖c‖ / R₀) * characteristic f ⊤ (r + ‖c‖) ≤
      (1 + ε / 2) * characteristic f ⊤ (r + ‖c‖) :=
    mul_le_mul_of_nonneg_right (by linarith) hT_nn
  linarith

/-- **Goldberg--Ostrovskii `(1 ± ε)` shifted characteristic sandwich**: for any
nonconstant meromorphic function `f : ℂ → ℂ`, shift `ξ : ℂ`, and `ε > 0`, eventually
`(1 - ε) * characteristic f ⊤ (r - ‖ξ‖) ≤ characteristic (fun z ↦ f (z + ξ)) ⊤ r` and
`characteristic (fun z ↦ f (z + ξ)) ⊤ r ≤ (1 + ε) * characteristic f ⊤ (r + ‖ξ‖)`. -/
theorem eventually_characteristic_shift_sandwich {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (ξ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop,
      (1 - ε) * characteristic f ⊤ (r - ‖ξ‖) ≤ characteristic (fun z ↦ f (z + ξ)) ⊤ r ∧
        characteristic (fun z ↦ f (z + ξ)) ⊤ r ≤ (1 + ε) * characteristic f ⊤ (r + ‖ξ‖) := by
  have hf_shift : Meromorphic (fun z ↦ f (z + ξ)) :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  have hne_shift := not_eventuallyEq_codiscrete_const_shift hne ξ
  have hupper := characteristic_shift_top_le_one_add_eps hf hne ξ hε
  have hlower_u := characteristic_shift_top_le_one_add_eps hf_shift hne_shift (-ξ) hε
  have hsub_tend : Tendsto (fun r : ℝ ↦ r - ‖ξ‖) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -‖ξ‖))
  have hlower_r := hsub_tend.eventually hlower_u
  filter_upwards [eventually_ge_atTop (1 + ‖ξ‖), hupper, hlower_r] with r hr hup hlo
  refine ⟨?_, hup⟩
  have heq : (fun z ↦ f (z + ξ + -ξ)) = f := by ext z; simp
  have hr_sub : 1 ≤ r - ‖ξ‖ := by linarith
  have hr1 : 1 ≤ r := by linarith [norm_nonneg ξ]
  have hTf_nn : 0 ≤ characteristic f ⊤ (r - ‖ξ‖) := characteristic_nonneg hr_sub
  have hTg_nn : 0 ≤ characteristic (fun z ↦ f (z + ξ)) ⊤ r := characteristic_nonneg hr1
  have hlo' : characteristic f ⊤ (r - ‖ξ‖) ≤
      (1 + ε) * characteristic (fun z ↦ f (z + ξ)) ⊤ r := by
    simpa [heq, norm_neg, sub_add_cancel] using hlo
  rcases le_or_gt (1 - ε) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg hTf_nn).trans hTg_nn
  · calc (1 - ε) * characteristic f ⊤ (r - ‖ξ‖)
        ≤ (1 - ε) * ((1 + ε) * characteristic (fun z ↦ f (z + ξ)) ⊤ r) :=
          mul_le_mul_of_nonneg_left hlo' hpos.le
      _ = (1 - ε ^ 2) * characteristic (fun z ↦ f (z + ξ)) ⊤ r := by ring
      _ ≤ 1 * characteristic (fun z ↦ f (z + ξ)) ⊤ r :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε]) hTg_nn
      _ = characteristic (fun z ↦ f (z + ξ)) ⊤ r := one_mul _

/-- **Goldberg--Ostrovskii one-sided characteristic quotient limits**: for any nonconstant
meromorphic function `f : ℂ → ℂ` and shift `ξ : ℂ`, the upper excess
`max 0 (T(r, f(· + ξ)) / T(r + ‖ξ‖, f) - 1)` and lower deficit
`min 0 (T(r, f(· + ξ)) / T(r - ‖ξ‖, f) - 1)` both tend to `0` as `r → +∞`. -/
theorem tendsto_characteristic_shift_div {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (ξ : ℂ) :
    Tendsto (fun r : ℝ ↦
        max 0 (characteristic (fun z ↦ f (z + ξ)) ⊤ r / characteristic f ⊤ (r + ‖ξ‖) - 1))
        atTop (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦
        min 0 (characteristic (fun z ↦ f (z + ξ)) ⊤ r / characteristic f ⊤ (r - ‖ξ‖) - 1))
        atTop (𝓝 0) := by
  have hlim_add : Tendsto (fun r : ℝ ↦ characteristic f ⊤ (r + ‖ξ‖)) atTop atTop :=
    (tendsto_characteristic_top_atTop hf hne).comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hlim_sub : Tendsto (fun r : ℝ ↦ characteristic f ⊤ (r - ‖ξ‖)) atTop atTop :=
    (tendsto_characteristic_top_atTop hf hne).comp
      (by simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -‖ξ‖)))
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      ((eventually_characteristic_shift_sandwich hf hne ξ (half_pos hε)).and
        (hlim_add.eventually_gt_atTop 0))
    refine ⟨R, fun r hr ↦ ?_⟩
    obtain ⟨⟨_, hup⟩, hTpos⟩ := hR r hr
    have hdiv : characteristic (fun z ↦ f (z + ξ)) ⊤ r / characteristic f ⊤ (r + ‖ξ‖) - 1 ≤
        ε / 2 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hTpos]; linarith
    have hnn : 0 ≤ max 0
        (characteristic (fun z ↦ f (z + ξ)) ⊤ r / characteristic f ⊤ (r + ‖ξ‖) - 1) :=
      le_max_left _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact (max_le (half_pos hε).le hdiv).trans_lt (half_lt_self hε)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      ((eventually_characteristic_shift_sandwich hf hne ξ (half_pos hε)).and
        (hlim_sub.eventually_gt_atTop 0))
    refine ⟨R, fun r hr ↦ ?_⟩
    obtain ⟨⟨hlo, _⟩, hTpos⟩ := hR r hr
    have hdiv : -(ε / 2) ≤
        characteristic (fun z ↦ f (z + ξ)) ⊤ r / characteristic f ⊤ (r - ‖ξ‖) - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hTpos]; linarith
    have hnp : min 0
        (characteristic (fun z ↦ f (z + ξ)) ⊤ r / characteristic f ⊤ (r - ‖ξ‖) - 1) ≤ 0 :=
      min_le_left _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonpos hnp]
    have hmin_ge : -(ε / 2) ≤ min 0
        (characteristic (fun z ↦ f (z + ξ)) ⊤ r / characteristic f ⊤ (r - ‖ξ‖) - 1) :=
      le_min (by linarith) hdiv
    linarith

/-- **Goldberg--Ostrovskii `(1 + o(1))` shifted characteristic sandwich**: for any nonconstant
meromorphic function `f : ℂ → ℂ` and shift `ξ : ℂ`, there exist `η₁, η₂ : ℝ → ℝ` tending to `0`
such that eventually `(1 + η₁ r) * characteristic f ⊤ (r - ‖ξ‖) ≤
characteristic (fun z ↦ f (z + ξ)) ⊤ r ≤ (1 + η₂ r) * characteristic f ⊤ (r + ‖ξ‖)`. -/
theorem exists_characteristic_shift_sandwich {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (ξ : ℂ) :
    ∃ η₁ η₂ : ℝ → ℝ, Tendsto η₁ atTop (𝓝 0) ∧ Tendsto η₂ atTop (𝓝 0) ∧
      ∀ᶠ r in atTop,
        (1 + η₁ r) * characteristic f ⊤ (r - ‖ξ‖) ≤ characteristic (fun z ↦ f (z + ξ)) ⊤ r ∧
          characteristic (fun z ↦ f (z + ξ)) ⊤ r ≤
            (1 + η₂ r) * characteristic f ⊤ (r + ‖ξ‖) := by
  let η₁ : ℝ → ℝ := fun r ↦
    min 0 (characteristic (fun z ↦ f (z + ξ)) ⊤ r / characteristic f ⊤ (r - ‖ξ‖) - 1)
  let η₂ : ℝ → ℝ := fun r ↦
    max 0 (characteristic (fun z ↦ f (z + ξ)) ⊤ r / characteristic f ⊤ (r + ‖ξ‖) - 1)
  obtain ⟨hlim₂, hlim₁⟩ := tendsto_characteristic_shift_div hf hne ξ
  refine ⟨η₁, η₂, hlim₁, hlim₂, ?_⟩
  have hlim_add : Tendsto (fun r : ℝ ↦ characteristic f ⊤ (r + ‖ξ‖)) atTop atTop :=
    (tendsto_characteristic_top_atTop hf hne).comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hlim_sub : Tendsto (fun r : ℝ ↦ characteristic f ⊤ (r - ‖ξ‖)) atTop atTop :=
    (tendsto_characteristic_top_atTop hf hne).comp
      (by simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -‖ξ‖)))
  filter_upwards [hlim_sub.eventually_gt_atTop 0, hlim_add.eventually_gt_atTop 0] with r hT₁ hT₂
  refine ⟨?_, ?_⟩
  · have h1 : η₁ r ≤
        characteristic (fun z ↦ f (z + ξ)) ⊤ r / characteristic f ⊤ (r - ‖ξ‖) - 1 :=
      min_le_right _ _
    rw [← le_div_iff₀ hT₁]; linarith
  · have h2 : characteristic (fun z ↦ f (z + ξ)) ⊤ r / characteristic f ⊤ (r + ‖ξ‖) - 1 ≤
        η₂ r :=
      le_max_right _ _
    rw [← div_le_iff₀ hT₂]; linarith

end AdditiveShift

/-! ### Section 2: Generalized Fractional Inverse-Distance Circle Average Bounds -/

section FractionalCircleAverage

private lemma half_mul_abs_sin_le_norm_circleMap_sub_nonneg {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (θ : ℝ) : r / 2 * |Real.sin (θ / 2)| ≤ ‖circleMap 0 r θ - (a : ℂ)‖ := by
  have hsq : (r / 2 * |Real.sin (θ / 2)|) ^ 2 ≤ ‖circleMap 0 r θ - (a : ℂ)‖ ^ 2 := by
    have hc2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul_eq_one_sub (θ / 2)
      rwa [show 2 * (θ / 2) = θ by ring] at h
    have hnormSq : ‖circleMap 0 r θ - (a : ℂ)‖ ^ 2 =
        (r - a) ^ 2 + 4 * r * a * Real.sin (θ / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply,
        (show (circleMap 0 r θ - (a : ℂ)).re = r * Real.cos θ - a by simp [circleMap]),
        (show (circleMap 0 r θ - (a : ℂ)).im = r * Real.sin θ by simp [circleMap])]
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ - 2 * r * a * hc2
    rw [hnormSq, mul_pow, sq_abs]
    have hs_le : Real.sin (θ / 2) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2), sq_nonneg (Real.cos (θ / 2))]
    rcases le_or_gt (r / 2) a with har | har
    · nlinarith [sq_nonneg (r - a), sq_nonneg (Real.sin (θ / 2))]
    · nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * r) ha)
        (sq_nonneg (Real.sin (θ / 2)))]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)

private lemma intervalIntegrable_and_integral_norm_circleMap_sub_rpow_neg_le
    {α r a : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hr : 0 < r) (ha : 0 ≤ a) :
    IntervalIntegrable (fun θ ↦ ‖circleMap 0 r θ - (a : ℂ)‖ ^ (-α)) volume 0 (2 * π) ∧
      ∫ θ in 0..2 * π, ‖circleMap 0 r θ - (a : ℂ)‖ ^ (-α) ≤
        (2 * π) * ((2 ^ α / (1 - α)) * r ^ (-α)) := by
  let f : ℝ → ℝ := fun θ ↦ ‖circleMap 0 r θ - (a : ℂ)‖ ^ (-α)
  let g₁ : ℝ → ℝ := fun θ ↦ (r / (2 * π)) ^ (-α) * θ ^ (-α)
  have hg₁_int : IntervalIntegrable g₁ volume 0 π :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < -α)).const_mul _
  have hf_meas : Measurable f :=
    (show Continuous fun θ : ℝ ↦ ‖circleMap 0 r θ - (a : ℂ)‖ by fun_prop).measurable.pow_const _
  have hle₁ : ∀ θ ∈ Ioc (0 : ℝ) π, f θ ≤ g₁ θ := fun θ hθ ↦ by
    have hsin : θ / π ≤ Real.sin (θ / 2) := by
      simpa [show 2 / π * (θ / 2) = θ / π by ring] using
        Real.mul_le_sin (x := θ / 2) (by linarith [hθ.1]) (by linarith [hθ.2])
    have hbound : r / (2 * π) * θ ≤ ‖circleMap 0 r θ - (a : ℂ)‖ :=
      (show r / (2 * π) * θ = r / 2 * (θ / π) by ring).le.trans <|
        (mul_le_mul_of_nonneg_left (hsin.trans (le_abs_self _)) (by positivity)).trans
          (half_mul_abs_sin_le_norm_circleMap_sub_nonneg hr ha θ)
    exact (Real.rpow_le_rpow_of_nonpos
      (mul_pos (div_pos hr (mul_pos zero_lt_two Real.pi_pos)) hθ.1)
      hbound (by linarith)).trans_eq (Real.mul_rpow (by positivity) hθ.1.le)
  have hf_int₁ : IntervalIntegrable f volume 0 π := by
    refine hg₁_int.mono_fun' hf_meas.aestronglyMeasurable ?_
    rw [uIoc_of_le Real.pi_pos.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hle₁ θ hθ
  have hsymm : ∀ θ : ℝ, f (2 * π - θ) = f θ := fun θ ↦ by
    change ‖circleMap 0 r (2 * π - θ) - (a : ℂ)‖ ^ (-α) = ‖circleMap 0 r θ - (a : ℂ)‖ ^ (-α)
    have hconj : starRingEnd ℂ (circleMap 0 r θ - (a : ℂ)) =
        circleMap 0 r (2 * π - θ) - (a : ℂ) := by
      rw [map_sub, Complex.conj_ofReal, conj_circleMap_zero]
      have hper := periodic_circleMap 0 r (-θ)
      rw [neg_add_eq_sub] at hper
      rw [← hper]
    rw [← hconj, RCLike.norm_conj]
  have hf_int₂ : IntervalIntegrable f volume π (2 * π) := by
    have hcomp := hf_int₁.comp_sub_left (2 * π)
    rw [show (2 * π - 0 : ℝ) = 2 * π by ring, show (2 * π - π : ℝ) = π by ring] at hcomp
    simpa only [hsymm] using hcomp.symm
  refine ⟨hf_int₁.trans hf_int₂, ?_⟩
  have hint_eq : ∫ θ in π..2 * π, f θ = ∫ θ in 0..π, f θ := by
    have h := intervalIntegral.integral_comp_sub_left f (2 * π) (a := π) (b := 2 * π)
    rw [show (2 * π - 2 * π : ℝ) = 0 by ring, show (2 * π - π : ℝ) = π by ring] at h
    simpa only [hsymm] using h
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα₁
  have hg₁_eval :
      ∫ θ in 0..π, g₁ θ = π * ((2 ^ α / (1 - α)) * r ^ (-α)) := by
    change ∫ θ in 0..π, (r / (2 * π)) ^ (-α) * θ ^ (-α) = π * ((2 ^ α / (1 - α)) * r ^ (-α))
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      show -α + 1 = 1 - α by ring, Real.zero_rpow h1α_pos.ne', sub_zero]
    have h2pi_nn : (0 : ℝ) ≤ 2 * π := by positivity
    have hbase : (r / (2 * π)) ^ (-α) = r ^ (-α) * (2 ^ α * π ^ α) := by
      rw [Real.div_rpow hr.le h2pi_nn, Real.rpow_neg h2pi_nn α, div_inv_eq_mul,
        Real.mul_rpow (by norm_num) Real.pi_pos.le]
    have hpi : π ^ (1 - α) = π / π ^ α := by
      rw [Real.rpow_sub Real.pi_pos, Real.rpow_one]
    have hpi_pow_ne : π ^ α ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos α).ne'
    rw [hbase, hpi]
    field_simp [Real.pi_ne_zero, h1α_pos.ne', hpi_pow_ne]
  have hint₁_le : ∫ θ in 0..π, f θ ≤ π * ((2 ^ α / (1 - α)) * r ^ (-α)) :=
    (intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le hf_int₁ hg₁_int fun θ hθ ↦
      hle₁ θ ⟨hθ.1, hθ.2.le⟩).trans_eq hg₁_eval
  change ∫ θ in 0..2 * π, f θ ≤ (2 * π) * ((2 ^ α / (1 - α)) * r ^ (-α))
  rw [← intervalIntegral.integral_add_adjacent_intervals hf_int₁ hf_int₂, hint_eq]
  exact (add_le_add hint₁_le hint₁_le).trans_eq (by ring)

private lemma circleIntegrable_and_circleAverage_norm_sub_rpow_neg_le
    {α r : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hr : 0 < r) (u : ℂ) :
    CircleIntegrable (fun w ↦ ‖w - u‖ ^ (-α)) 0 r ∧
      circleAverage (fun w ↦ ‖w - u‖ ^ (-α)) 0 r ≤ (2 ^ α / (1 - α)) * r ^ (-α) := by
  let h : ℂ → ℝ := fun w ↦ ‖w - u‖ ^ (-α)
  let h₀ : ℂ → ℝ := fun w ↦ ‖w - (‖u‖ : ℂ)‖ ^ (-α)
  obtain ⟨hh₀_int, hh₀_le⟩ := intervalIntegrable_and_integral_norm_circleMap_sub_rpow_neg_le
    hα₀ hα₁ hr (norm_nonneg u)
  have hrot : ∀ θ : ℝ, h (circleMap 0 r (θ + Complex.arg u)) = h₀ (circleMap 0 r θ) := fun θ ↦ by
    change ‖circleMap 0 r (θ + Complex.arg u) - u‖ ^ (-α) = ‖circleMap 0 r θ - (‖u‖ : ℂ)‖ ^ (-α)
    have hmul : circleMap 0 1 (Complex.arg u) * (circleMap 0 r θ - (‖u‖ : ℂ)) =
        circleMap 0 r (θ + Complex.arg u) - u := by
      have hc1 : circleMap 0 1 (Complex.arg u) * circleMap 0 r θ =
          circleMap 0 r (θ + Complex.arg u) := by
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_add]
        rw [add_mul, Complex.exp_add]; ring
      have hc2 : circleMap 0 1 (Complex.arg u) * (‖u‖ : ℂ) = u := by
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
        rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I u
      rw [mul_sub, hc1, hc2]
    rw [← hmul, norm_mul, norm_circleMap_zero, abs_one, one_mul]
  have hh_int : CircleIntegrable h 0 r := by
    rw [circleIntegrable_def]
    have hper : Function.Periodic (fun θ ↦ h (circleMap 0 r θ)) (2 * π) :=
      (periodic_circleMap 0 r).comp h
    have hper_int := hper.intervalIntegrable_iff (t₁ := Complex.arg u) (t₂ := 0)
    rw [zero_add] at hper_int
    refine hper_int.mp ?_
    have hh_rot : IntervalIntegrable (fun θ ↦ h (circleMap 0 r (θ + Complex.arg u)))
        volume 0 (2 * π) := by simpa only [hrot] using hh₀_int
    simpa only [neg_add_cancel_right, zero_sub, neg_neg, sub_neg_eq_add, zero_add,
      add_comm (2 * π) (Complex.arg u)] using hh_rot.comp_add_right (-Complex.arg u)
  refine ⟨hh_int, ?_⟩
  change circleAverage h 0 r ≤ (2 ^ α / (1 - α)) * r ^ (-α)
  rw [circleAverage_eq_integral_add (Complex.arg u), smul_eq_mul,
    intervalIntegral.integral_congr fun θ _ ↦ hrot θ]
  exact (mul_le_mul_of_nonneg_left hh₀_le (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq
    (by field_simp [Real.pi_ne_zero])

/-- Circle integrability of `w ↦ ‖w - u‖ ^ (-α)` on `sphere 0 r` for all `α ∈ (0, 1)`, `0 < r`,
and `u : ℂ`. -/
theorem circleIntegrable_norm_sub_rpow_neg {α r : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hr : 0 < r) (u : ℂ) : CircleIntegrable (fun w ↦ ‖w - u‖ ^ (-α)) 0 r :=
  (circleIntegrable_and_circleAverage_norm_sub_rpow_neg_le hα₀ hα₁ hr u).1

/-- Scale-homogeneous fractional inverse-distance circle average bound: for all `α ∈ (0, 1)`,
`0 < r`, and `u : ℂ`, `circleAverage (fun w ↦ ‖w - u‖ ^ (-α)) 0 r ≤ (2 ^ α / (1 - α)) * r ^ (-α)`.
-/
theorem circleAverage_norm_sub_rpow_neg_le {α r : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hr : 0 < r) (u : ℂ) :
    circleAverage (fun w ↦ ‖w - u‖ ^ (-α)) 0 r ≤ (2 ^ α / (1 - α)) * r ^ (-α) :=
  (circleIntegrable_and_circleAverage_norm_sub_rpow_neg_le hα₀ hα₁ hr u).2

end FractionalCircleAverage

/-! ### Section 3: Quantitative Shift-Quotient Proximity Bounds -/

section ShiftProximityPQ

private lemma circleAverage_mono_codiscreteWithin {f₁ f₂ : ℂ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hf₁ : CircleIntegrable f₁ 0 r) (hf₂ : CircleIntegrable f₂ 0 r)
    (h : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|), f₁ z ≤ f₂ z) :
    circleAverage f₁ 0 r ≤ circleAverage f₂ 0 r := by
  have hcongr : f₁ =ᶠ[codiscreteWithin (sphere (0 : ℂ) |r|)] fun z ↦ min (f₁ z) (f₂ z) :=
    h.mono fun _ hz ↦ (min_eq_left hz).symm
  have hmin_int : CircleIntegrable (fun z ↦ min (f₁ z) (f₂ z)) 0 r := by
    have hinf : (fun z ↦ min (f₁ z) (f₂ z)) =
        fun z ↦ (2 : ℝ)⁻¹ • (f₁ z + f₂ z - |f₁ z - f₂ z|) := by
      ext z; rw [smul_eq_mul]
      rcases le_total (f₁ z) (f₂ z) with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    rw [hinf]
    exact ((hf₁.add hf₂).sub (hf₁.sub hf₂).abs).const_smul (a := (2 : ℝ)⁻¹)
  rw [circleAverage_congr_codiscreteWithin hcongr hr]
  exact circleAverage_mono hmin_int hf₂ fun _ _ ↦ min_le_right _ _

private lemma divisor_eq_zero_of_analyticAt_ne_zero {f : ℂ → ℂ} {R : ℝ} {w : ℂ}
    (hf : Meromorphic f) (hw : w ∈ closedBall (0 : ℂ) R)
    (han : AnalyticAt ℂ f w) (hw0 : f w ≠ 0) :
    divisor f (closedBall (0 : ℂ) R) w = 0 := by
  have hord : meromorphicOrderAt f w = 0 :=
    (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero han.meromorphicAt).mp
      ⟨f w, hw0, han.continuousAt.continuousWithinAt.tendsto⟩
  rw [divisor_apply hf.meromorphicOn hw, hord]
  rfl

private lemma log_norm_blaschkeDenom_ratio_le {R : ℝ} {a w₁ w₂ : ℂ} (hR : 0 < R)
    (ha : ‖a‖ < R) (hw₁ : ‖w₁‖ ≤ 2 * R / 3) (hw₂ : ‖w₂‖ ≤ 2 * R / 3) :
    Real.log (‖(R : ℂ) ^ 2 - starRingEnd ℂ a * w₁‖ /
        ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * w₂‖) ≤
      3 * ‖w₁ - w₂‖ / R := by
  set d₁ := (R : ℂ) ^ 2 - starRingEnd ℂ a * w₁
  set d₂ := (R : ℂ) ^ 2 - starRingEnd ℂ a * w₂
  have hd₂_ge : R ^ 2 / 3 ≤ ‖d₂‖ := by
    have hnorm_sq : ‖(R : ℂ) ^ 2‖ = R ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    have htri : ‖(R : ℂ) ^ 2‖ ≤ ‖d₂‖ + ‖starRingEnd ℂ a * w₂‖ := by
      simpa [d₂] using norm_add_le d₂ (starRingEnd ℂ a * w₂)
    have hmul : ‖starRingEnd ℂ a * w₂‖ ≤ R * (2 * R / 3) := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul ha.le hw₂ (norm_nonneg _) hR.le
    linarith
  have hd₂_pos : 0 < ‖d₂‖ := lt_of_lt_of_le (by positivity) hd₂_ge
  have hdiff : ‖d₁‖ - ‖d₂‖ ≤ R * ‖w₁ - w₂‖ := by
    have h1 : d₁ = d₂ - starRingEnd ℂ a * (w₁ - w₂) := by dsimp [d₁, d₂]; ring
    have h2 : ‖d₁‖ ≤ ‖d₂‖ + ‖starRingEnd ℂ a * (w₁ - w₂)‖ := by rw [h1]; exact norm_sub_le _ _
    have h3 : ‖starRingEnd ℂ a * (w₁ - w₂)‖ ≤ R * ‖w₁ - w₂‖ := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)
    linarith
  have hd₁_pos : 0 < ‖d₁‖ := by
    have hnorm_sq : ‖(R : ℂ) ^ 2‖ = R ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    have htri : ‖(R : ℂ) ^ 2‖ ≤ ‖d₁‖ + ‖starRingEnd ℂ a * w₁‖ := by
      simpa [d₁] using norm_add_le d₁ (starRingEnd ℂ a * w₁)
    have hmul : ‖starRingEnd ℂ a * w₁‖ ≤ R * (2 * R / 3) := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul ha.le hw₁ (norm_nonneg _) hR.le
    linarith [show (0 : ℝ) < R ^ 2 / 3 by positivity]
  have hratio : ‖d₁‖ / ‖d₂‖ ≤ 1 + 3 * ‖w₁ - w₂‖ / R := by
    calc ‖d₁‖ / ‖d₂‖ ≤ (‖d₂‖ + R * ‖w₁ - w₂‖) / ‖d₂‖ :=
          div_le_div_of_nonneg_right (by linarith) hd₂_pos.le
      _ = 1 + (R * ‖w₁ - w₂‖) / ‖d₂‖ := by rw [add_div, div_self hd₂_pos.ne']
      _ ≤ 1 + (R * ‖w₁ - w₂‖) / (R ^ 2 / 3) := by gcongr
      _ = 1 + 3 * ‖w₁ - w₂‖ / R := by congr 1; field_simp [hR.ne']
  calc Real.log (‖d₁‖ / ‖d₂‖) ≤ Real.log (1 + 3 * ‖w₁ - w₂‖ / R) :=
        Real.log_le_log (div_pos hd₁_pos hd₂_pos) hratio
    _ ≤ 3 * ‖w₁ - w₂‖ / R := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 3 * ‖w₁ - w₂‖ / R)]

private lemma log_norm_sub_le_rpow_neg {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {w₁ w₂ a : ℂ} (h₁ : w₁ ≠ a) (h₂ : w₂ ≠ a) :
    Real.log ‖w₁ - a‖ - Real.log ‖w₂ - a‖ ≤
      (‖w₁ - w₂‖ ^ α / α) * ‖w₂ - a‖ ^ (-α) := by
  have hn₁ : 0 < ‖w₁ - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h₁)
  have hn₂ : 0 < ‖w₂ - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h₂)
  have htri : ‖w₁ - a‖ ≤ ‖w₂ - a‖ + ‖w₁ - w₂‖ := by
    simpa [show (w₂ - a) + (w₁ - w₂) = w₁ - a by ring] using norm_add_le (w₂ - a) (w₁ - w₂)
  have hdiv : ‖w₁ - a‖ / ‖w₂ - a‖ ≤ 1 + ‖w₁ - w₂‖ / ‖w₂ - a‖ := by
    calc ‖w₁ - a‖ / ‖w₂ - a‖ ≤ (‖w₂ - a‖ + ‖w₁ - w₂‖) / ‖w₂ - a‖ :=
          div_le_div_of_nonneg_right htri hn₂.le
      _ = 1 + ‖w₁ - w₂‖ / ‖w₂ - a‖ := by rw [add_div, div_self hn₂.ne']
  have h1 := Real.log_le_log (div_pos hn₁ hn₂) hdiv
  have h2 : Real.log (1 + ‖w₁ - w₂‖ / ‖w₂ - a‖) ≤
      Real.posLog (1 + ‖w₁ - w₂‖ / ‖w₂ - a‖) := by
    rw [Real.posLog_def, Pi.sup_apply, Pi.zero_apply]
    exact le_sup_right
  have h3 := Real.posLog_one_add_le_rpow_div (div_nonneg (norm_nonneg (w₁ - w₂)) hn₂.le) hα₀ hα₁
  have hrpow : (‖w₁ - w₂‖ / ‖w₂ - a‖) ^ α / α = (‖w₁ - w₂‖ ^ α / α) * ‖w₂ - a‖ ^ (-α) := by
    rw [Real.div_rpow (norm_nonneg (w₁ - w₂)) hn₂.le, Real.rpow_neg hn₂.le, div_eq_mul_inv]
    ring
  rw [← Real.log_div hn₁.ne' hn₂.ne']
  linarith

private lemma divisor_mul_blaschke_diff_le {r R α : ℝ} {c a z : ℂ} (d : ℤ)
    (hr : 0 < r) (hcr : ‖c‖ < r) (hrR : 3 * r < R) (ha : ‖a‖ < R)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hz : ‖z‖ = r) (hza : z ≠ a) (hzca : z + c ≠ a) :
    (d : ℝ) * (Real.log ‖blaschkeFactor R a (z + c)‖ - Real.log ‖blaschkeFactor R a z‖) ≤
      |(d : ℝ)| * (3 * ‖c‖ / R +
        (‖c‖ ^ α / α) * (‖z - a‖ ^ (-α) + ‖z - (a - c)‖ ^ (-α))) := by
  have hR : 0 < R := by linarith
  have hz_le : ‖z‖ ≤ 2 * R / 3 := by linarith
  have hzc_le : ‖z + c‖ ≤ 2 * R / 3 := (norm_add_le z c).trans (by linarith)
  have hzc_leR : ‖z + c‖ ≤ R := hzc_le.trans (by linarith)
  have hz_leR : ‖z‖ ≤ R := hz_le.trans (by linarith)
  have hdz : (R : ℂ) ^ 2 - starRingEnd ℂ a * z ≠ 0 := denom_blaschkeFactor_ne_zero hR ha hz_leR
  have hdzc : (R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c) ≠ 0 :=
    denom_blaschkeFactor_ne_zero hR ha hzc_leR
  have hlog_z : Real.log ‖blaschkeFactor R a z‖ =
      Real.log R + Real.log ‖z - a‖ - Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ := by
    rw [blaschkeFactor_def, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Real.log_div (mul_ne_zero hR.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza)))
        (norm_ne_zero_iff.mpr hdz),
      Real.log_mul hR.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza))]
  have hlog_zc : Real.log ‖blaschkeFactor R a (z + c)‖ =
      Real.log R + Real.log ‖z + c - a‖ -
        Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c)‖ := by
    rw [blaschkeFactor_def, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Real.log_div (mul_ne_zero hR.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzca)))
        (norm_ne_zero_iff.mpr hdzc),
      Real.log_mul hR.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzca))]
  have hnum₁ : Real.log ‖z + c - a‖ - Real.log ‖z - a‖ ≤ (‖c‖ ^ α / α) * ‖z - a‖ ^ (-α) := by
    simpa [add_sub_cancel_left] using log_norm_sub_le_rpow_neg hα₀ hα₁ hzca hza
  have hnum₂ : Real.log ‖z - a‖ - Real.log ‖z + c - a‖ ≤
      (‖c‖ ^ α / α) * ‖z - (a - c)‖ ^ (-α) := by
    have h := log_norm_sub_le_rpow_neg hα₀ hα₁ hza hzca
    have hsub1 : z - (z + c) = -c := by ring
    have hsub2 : z + c - a = z - (a - c) := by ring
    simpa [hsub1, hsub2, norm_neg] using h
  have hden₁ : Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ -
      Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c)‖ ≤ 3 * ‖c‖ / R := by
    rw [← Real.log_div (norm_ne_zero_iff.mpr hdz) (norm_ne_zero_iff.mpr hdzc)]
    simpa [show z - (z + c) = -c by ring, norm_neg] using
      log_norm_blaschkeDenom_ratio_le hR ha hz_le hzc_le
  have hden₂ : Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c)‖ -
      Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ ≤ 3 * ‖c‖ / R := by
    rw [← Real.log_div (norm_ne_zero_iff.mpr hdzc) (norm_ne_zero_iff.mpr hdz)]
    simpa [add_sub_cancel_left] using log_norm_blaschkeDenom_ratio_le hR ha hzc_le hz_le
  have h1_nn : 0 ≤ (‖c‖ ^ α / α) * ‖z - a‖ ^ (-α) :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg c) α) hα₀.le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have h2_nn : 0 ≤ (‖c‖ ^ α / α) * ‖z - (a - c)‖ ^ (-α) :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg c) α) hα₀.le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  rcases le_or_gt 0 d with hd | hd
  · have hd_eq : (d : ℝ) = |(d : ℝ)| := (abs_of_nonneg (Int.cast_nonneg hd)).symm
    conv_lhs => rw [hd_eq]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    linarith
  · have hd_eq : (d : ℝ) = -|(d : ℝ)| := by
      rw [abs_of_neg (Int.cast_lt_zero.mpr hd), neg_neg]
    calc (d : ℝ) * (Real.log ‖blaschkeFactor R a (z + c)‖ - Real.log ‖blaschkeFactor R a z‖)
        = |(d : ℝ)| *
            (Real.log ‖blaschkeFactor R a z‖ - Real.log ‖blaschkeFactor R a (z + c)‖) := by
          conv_lhs => rw [hd_eq]
          ring
      _ ≤ |(d : ℝ)| *
            (3 * ‖c‖ / R + (‖c‖ ^ α / α) * (‖z - a‖ ^ (-α) + ‖z - (a - c)‖ ^ (-α))) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          linarith

private lemma circleIntegrable_abs_planarPoissonIntegral_sub {f : ℂ → ℂ} {r R : ℝ} {c : ℂ}
    (hf : Meromorphic f) (hr : 0 < r) (hcR : r + ‖c‖ < R) :
    CircleIntegrable (fun z ↦
      |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R (z + c) -
        TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R z|) 0 r := by
  have hR : 0 < R := by linarith [norm_nonneg c]
  have hharm := TauCeti.harmonicOnNhd_planarPoissonIntegral (c := (0 : ℂ)) (R := R)
    hf.meromorphicOn.circleIntegrable_log_norm
  have hcont_p : ContinuousOn (TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R)
      (ball (0 : ℂ) R) := fun w hw ↦
    (hharm w (by
      rw [mem_compl_iff, mem_sphere_zero_iff_norm, abs_of_pos hR]
      exact (mem_ball_zero_iff.mp hw).ne)).1.continuousAt.continuousWithinAt
  have hcont : Continuous (fun θ : ℝ ↦
      |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R (circleMap 0 r θ + c) -
        TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R (circleMap 0 r θ)|) :=
    ((hcont_p.comp_continuous ((continuous_circleMap 0 r).add continuous_const) fun θ ↦ by
        rw [mem_ball_zero_iff]
        exact (norm_add_le _ _).trans_lt (by simpa [abs_of_pos hr] using hcR)).sub
      (hcont_p.comp_continuous (continuous_circleMap 0 r) fun θ ↦ by
        rw [mem_ball_zero_iff]; have : ‖circleMap 0 r θ‖ = r := by simp [abs_of_pos hr]
        linarith [norm_nonneg c])).abs
  exact hcont.intervalIntegrable 0 (2 * π)

private lemma proximity_shift_div_le_rpow_of_ne_top {f : ℂ → ℂ} (hf : Meromorphic f)
    (hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤) (c : ℂ) {α r : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hr : max 1 (‖c‖ + 1) ≤ r) :
    proximity (fun z ↦ f (z + c) / f z) ⊤ r ≤
      (4 * ‖c‖ + 4 * (‖c‖ ^ α / α) * (2 ^ α / (1 - α))) * r ^ (-α) *
        (2 * characteristic f ⊤ (8 * r) +
          max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) := by
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hcr : ‖c‖ < r := by linarith [(le_max_right 1 (‖c‖ + 1)).trans hr]
  obtain ⟨R, hR_Ioo, hR_sph⟩ :=
    exists_radius_no_divisor_on_sphere hf (by linarith : 0 < 3 * r) (by linarith : 3 * r < 4 * r)
  have hR_gt : 3 * r < R := hR_Ioo.1
  have hR_lt : R < 4 * r := hR_Ioo.2
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hcR : r + ‖c‖ < R := by linarith
  let D := divisor f (closedBall (0 : ℂ) R)
  have hD_eq : ∀ u ∈ closedBall (0 : ℂ) R, D u = divisor f Set.univ u := fun u hu ↦ by
    rw [divisor_apply hf.meromorphicOn hu, divisor_apply hf.meromorphicOn (mem_univ u)]
  have hsph_cb : ∀ ζ ∈ sphere (0 : ℂ) R, D ζ = 0 := fun ζ hζ ↦ by
    rw [hD_eq ζ (sphere_subset_closedBall hζ), hR_sph ζ hζ]
  have hD_fin : D.support.Finite := D.finiteSupport (isCompact_closedBall 0 R)
  let S : Finset ℂ := hD_fin.toFinset
  have hS_iff : ∀ a, a ∈ S ↔ a ∈ D.support := fun a ↦ hD_fin.mem_toFinset
  have hS_ball : ∀ a ∈ S, ‖a‖ < R := by
    intro a ha
    have ha_supp : a ∈ D.support := (hS_iff a).mp ha
    have ha_le : ‖a‖ ≤ R := by
      simpa [mem_closedBall, dist_zero_right] using D.supportWithinDomain ha_supp
    refine lt_of_le_of_ne ha_le fun heq ↦ ha_supp (hsph_cb a ?_)
    simpa [mem_sphere, dist_zero_right] using heq
  have hcod_an : ∀ᶠ w in codiscrete ℂ, AnalyticAt ℂ f w :=
    hf.meromorphicOn.analyticAt_mem_codiscreteWithin
  have hcod_f : ∀ᶠ w in codiscrete ℂ, AnalyticAt ℂ f w ∧ f w ≠ 0 :=
    hcod_an.and (hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun u _ ↦ hntop u)
  have hcod_sph : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|),
      z ∈ sphere (0 : ℂ) |r| ∧ (AnalyticAt ℂ f z ∧ f z ≠ 0) ∧
        (AnalyticAt ℂ f (z + c) ∧ f (z + c) ≠ 0) :=
    Filter.Eventually.and (self_mem_codiscreteWithin _)
      ((hcod_f.and (eventually_codiscrete_comp_add c hcod_f)).filter_mono
        (codiscreteWithin_mono (subset_univ _)))
  let P : ℂ → ℝ := TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R
  let G : ℂ → ℂ → ℝ := fun a z ↦
    |(D a : ℝ)| * (3 * ‖c‖ / R + (‖c‖ ^ α / α) * (‖z - a‖ ^ (-α) + ‖z - (a - c)‖ ^ (-α)))
  have hpoint : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|),
      Real.posLog ‖f (z + c) / f z‖ ≤ |P (z + c) - P z| + ∑ a ∈ S, G a z := by
    filter_upwards [hcod_sph] with z ⟨hz_sph, ⟨hfz_an, hfz0⟩, ⟨hfzc_an, hfzc0⟩⟩
    have hz_norm : ‖z‖ = r := by
      simpa [mem_sphere, dist_zero_right, abs_of_pos hr_pos] using hz_sph
    have hz_ball : z ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, hz_norm]; linarith
    have hzc_ball : z + c ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]; exact (norm_add_le z c).trans_lt (by linarith)
    have hpj_z := poisson_jensen_formula hR_pos hf.meromorphicOn (fun u _ ↦ hntop u) hsph_cb
      hz_ball hfz_an hfz0
    have hpj_zc := poisson_jensen_formula hR_pos hf.meromorphicOn (fun u _ ↦ hntop u) hsph_cb
      hzc_ball hfzc_an hfzc0
    have hfinsum_eq : ∀ w : ℂ,
        (∑ᶠ a ∈ ball (0 : ℂ) R, (D a : ℝ) * Real.log ‖blaschkeFactor R a w‖) =
          ∑ a ∈ S, (D a : ℝ) * Real.log ‖blaschkeFactor R a w‖ := fun w ↦ by
      refine finsum_mem_eq_sum_of_subset _ (fun a ha ↦ ?_)
        (fun a ha ↦ mem_ball_zero_iff.mpr (hS_ball a ha))
      simp only [mem_inter_iff, Function.mem_support, mul_ne_zero_iff, Int.cast_ne_zero] at ha
      exact (hS_iff a).mpr ha.2.1
    rw [hfinsum_eq z] at hpj_z; rw [hfinsum_eq (z + c)] at hpj_zc
    have hsum_le : ∑ a ∈ S, (D a : ℝ) *
          (Real.log ‖blaschkeFactor R a (z + c)‖ - Real.log ‖blaschkeFactor R a z‖) ≤
        ∑ a ∈ S, G a z := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have hza : z ≠ a := fun heq ↦ ((hS_iff a).mp ha) <| by
        rw [← heq]
        exact divisor_eq_zero_of_analyticAt_ne_zero hf (ball_subset_closedBall hz_ball)
          hfz_an hfz0
      have hzca : z + c ≠ a := fun heq ↦ ((hS_iff a).mp ha) <| by
        rw [← heq]
        exact divisor_eq_zero_of_analyticAt_ne_zero hf
          (ball_subset_closedBall hzc_ball) hfzc_an hfzc0
      exact divisor_mul_blaschke_diff_le (D a) hr_pos hcr hR_gt (hS_ball a ha)
        hα₀ hα₁.le hz_norm hza hzca
    have hG_nn : 0 ≤ |P (z + c) - P z| + ∑ a ∈ S, G a z := by
      refine add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun a _ ↦ ?_)
      have h3 : 0 ≤ 3 * ‖c‖ / R := by positivity
      have h4 : 0 ≤ (‖c‖ ^ α / α) * (‖z - a‖ ^ (-α) + ‖z - (a - c)‖ ^ (-α)) :=
        mul_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg c) α) hα₀.le)
          (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
      exact mul_nonneg (abs_nonneg _) (add_nonneg h3 h4)
    have hdiff : Real.log ‖f (z + c) / f z‖ = (P (z + c) - P z) + ∑ a ∈ S, (D a : ℝ) *
        (Real.log ‖blaschkeFactor R a (z + c)‖ - Real.log ‖blaschkeFactor R a z‖) := by
      rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hfzc0) (norm_ne_zero_iff.mpr hfz0)]
      have hsum : ∑ a ∈ S, (D a : ℝ) * Real.log ‖blaschkeFactor R a (z + c)‖ -
          ∑ a ∈ S, (D a : ℝ) * Real.log ‖blaschkeFactor R a z‖ =
          ∑ a ∈ S, (D a : ℝ) *
            (Real.log ‖blaschkeFactor R a (z + c)‖ - Real.log ‖blaschkeFactor R a z‖) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by ring
      linarith
    rw [Real.posLog_def, Pi.sup_apply, Pi.zero_apply, hdiff]
    exact sup_le hG_nn (by linarith [le_abs_self (P (z + c) - P z)])
  have hint_lhs : CircleIntegrable (fun z ↦ Real.posLog ‖f (z + c) / f z‖) 0 r :=
    ((Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf).div
      hf).meromorphicOn.circleIntegrable_posLog_norm
  have hint_P : CircleIntegrable (fun z ↦ |P (z + c) - P z|) 0 r :=
    circleIntegrable_abs_planarPoissonIntegral_sub hf hr_pos hcR
  have hint_G : ∀ a ∈ S, CircleIntegrable (G a) 0 r := fun a _ ↦ by
    have hG_eq : G a = |(D a : ℝ)| • ((fun _ : ℂ ↦ 3 * ‖c‖ / R) +
        (‖c‖ ^ α / α) • ((fun z ↦ ‖z - a‖ ^ (-α)) + fun z ↦ ‖z - (a - c)‖ ^ (-α))) := by
      ext z; simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hG_eq]
    exact ((circleIntegrable_const _ 0 r).add
      (((circleIntegrable_norm_sub_rpow_neg hα₀ hα₁ hr_pos a).add
        (circleIntegrable_norm_sub_rpow_neg hα₀ hα₁ hr_pos (a - c))).const_smul)).const_smul
  have hint_sum : CircleIntegrable (fun z ↦ ∑ a ∈ S, G a z) 0 r := by
    have heq : (fun z ↦ ∑ a ∈ S, G a z) = ∑ a ∈ S, G a := by ext z; simp [Finset.sum_apply]
    rw [heq]; exact CircleIntegrable.sum S hint_G
  have havg_G : ∀ a ∈ S, circleAverage (G a) 0 r ≤
      |(D a : ℝ)| * (3 * ‖c‖ / R + 2 * (‖c‖ ^ α / α) * (2 ^ α / (1 - α)) * r ^ (-α)) := by
    intro a _
    have hi1 : CircleIntegrable (fun _ : ℂ ↦ 3 * ‖c‖ / R) 0 r := circleIntegrable_const _ 0 r
    have hi2a := circleIntegrable_norm_sub_rpow_neg hα₀ hα₁ hr_pos a
    have hi2b := circleIntegrable_norm_sub_rpow_neg hα₀ hα₁ hr_pos (a - c)
    have hi2 : CircleIntegrable
        ((‖c‖ ^ α / α) • ((fun z ↦ ‖z - a‖ ^ (-α)) + fun z ↦ ‖z - (a - c)‖ ^ (-α))) 0 r :=
      (hi2a.add hi2b).const_smul
    have heqG : circleAverage (G a) 0 r = |(D a : ℝ)| * (3 * ‖c‖ / R + (‖c‖ ^ α / α) *
        (circleAverage (fun z ↦ ‖z - a‖ ^ (-α)) 0 r +
          circleAverage (fun z ↦ ‖z - (a - c)‖ ^ (-α)) 0 r)) := by
      have h1 : G a = |(D a : ℝ)| • ((fun _ : ℂ ↦ 3 * ‖c‖ / R) +
          (‖c‖ ^ α / α) • ((fun z ↦ ‖z - a‖ ^ (-α)) + fun z ↦ ‖z - (a - c)‖ ^ (-α))) := by
        ext z; simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [h1, circleAverage_smul, circleAverage_add hi1 hi2, circleAverage_const,
        circleAverage_smul, circleAverage_add hi2a hi2b, smul_eq_mul, smul_eq_mul]
    rw [heqG]
    have hb1 := circleAverage_norm_sub_rpow_neg_le hα₀ hα₁ hr_pos a
    have hb2 := circleAverage_norm_sub_rpow_neg_le hα₀ hα₁ hr_pos (a - c)
    have hcoeff_nn : 0 ≤ ‖c‖ ^ α / α := div_nonneg (Real.rpow_nonneg (norm_nonneg c) α) hα₀.le
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    nlinarith
  set K := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  set M_S := ∑ a ∈ S, |(D a : ℝ)|
  have hT_mono : characteristic f ⊤ R ≤ characteristic f ⊤ (8 * r) :=
    characteristic_monotoneOn hf (mem_Ioi.mpr hR_pos) (mem_Ioi.mpr (by linarith)) (by linarith)
  have hT2_mono : characteristic f ⊤ (2 * R) ≤ characteristic f ⊤ (8 * r) :=
    characteristic_monotoneOn hf (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith))
      (by linarith)
  have hprox_top : proximity f ⊤ R ≤ characteristic f ⊤ R := by
    have hN : 0 ≤ logCounting f ⊤ R := logCounting_nonneg hR1
    change proximity f ⊤ R ≤ proximity f ⊤ R + logCounting f ⊤ R; linarith
  have hprox_zero : proximity f 0 R ≤ characteristic f ⊤ R + K := by
    have hN : 0 ≤ logCounting f⁻¹ ⊤ R := logCounting_nonneg hR1
    have hinv : characteristic f⁻¹ ⊤ R ≤ characteristic f ⊤ R + K := by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := R))).1]
    rw [← proximity_inv]
    have : proximity f⁻¹ ⊤ R ≤ proximity f⁻¹ ⊤ R + logCounting f⁻¹ ⊤ R := by linarith
    exact this.trans hinv
  have hP_bd : circleAverage (fun z ↦ |P (z + c) - P z|) 0 r ≤
      (2 * ‖c‖ / r) * (2 * characteristic f ⊤ (8 * r) + K) := by
    have hp1 := circleAverage_abs_planarPoissonIntegral_log_norm_sub_le hf hr_pos hcR
    have hcoeff : 2 * ‖c‖ / (R - r - ‖c‖) ≤ 2 * ‖c‖ / r :=
      div_le_div_of_nonneg_left (by positivity) hr_pos (by linarith)
    have hsum_nn : 0 ≤ proximity f ⊤ R + proximity f 0 R :=
      add_nonneg (proximity_nonneg (f := f) (a := ⊤) R) (proximity_nonneg (f := f) (a := 0) R)
    calc circleAverage (fun z ↦ |P (z + c) - P z|) 0 r
        ≤ (2 * ‖c‖ / (R - r - ‖c‖)) * (proximity f ⊤ R + proximity f 0 R) := hp1
      _ ≤ (2 * ‖c‖ / r) * (2 * characteristic f ⊤ (8 * r) + K) :=
          mul_le_mul hcoeff (by linarith) hsum_nn (by positivity)
  have hMS_bd : M_S ≤ 2 * (2 * characteristic f ⊤ (8 * r) + K) := by
    have h2R := (sum_abs_divisor_closedBall_le_characteristic hf hR1 (by linarith : R < 2 * R)
      hD_fin).2
    have h2R_eq : (2 * R) / (2 * R - R) = 2 := by
      rw [show 2 * R - R = R by ring, mul_div_cancel_right₀ _ hR_pos.ne']
    rw [h2R_eq] at h2R
    exact h2R.trans (mul_le_mul_of_nonneg_left (by linarith) zero_le_two)
  have hG_bd : ∑ a ∈ S, circleAverage (G a) 0 r ≤
      (2 * ‖c‖ / r + 4 * (‖c‖ ^ α / α) * (2 ^ α / (1 - α)) * r ^ (-α)) *
        (2 * characteristic f ⊤ (8 * r) + K) := by
    have h3c : 3 * ‖c‖ / R ≤ ‖c‖ / r := by
      calc 3 * ‖c‖ / R ≤ 3 * ‖c‖ / (3 * r) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hR_gt.le
        _ = ‖c‖ / r := by field_simp [hr_pos.ne']
    have hfac_nn : 0 ≤ ‖c‖ / r + 2 * (‖c‖ ^ α / α) * (2 ^ α / (1 - α)) * r ^ (-α) := by
      have h1α : 0 < 1 - α := sub_pos.mpr hα₁
      positivity
    calc ∑ a ∈ S, circleAverage (G a) 0 r
        ≤ ∑ a ∈ S, |(D a : ℝ)| *
            (3 * ‖c‖ / R + 2 * (‖c‖ ^ α / α) * (2 ^ α / (1 - α)) * r ^ (-α)) :=
          Finset.sum_le_sum havg_G
      _ = (3 * ‖c‖ / R + 2 * (‖c‖ ^ α / α) * (2 ^ α / (1 - α)) * r ^ (-α)) * M_S := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ (‖c‖ / r + 2 * (‖c‖ ^ α / α) * (2 ^ α / (1 - α)) * r ^ (-α)) *
            (2 * (2 * characteristic f ⊤ (8 * r) + K)) :=
          mul_le_mul (by linarith) hMS_bd (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hfac_nn
      _ = (2 * ‖c‖ / r + 4 * (‖c‖ ^ α / α) * (2 ^ α / (1 - α)) * r ^ (-α)) *
            (2 * characteristic f ⊤ (8 * r) + K) := by ring
  have hinv_le : r⁻¹ ≤ r ^ (-α) := by
    rw [← Real.rpow_neg_one r]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have hTK_nn : 0 ≤ 2 * characteristic f ⊤ (8 * r) + K := by
    have hT0 : 0 ≤ characteristic f ⊤ (8 * r) := characteristic_nonneg (by linarith)
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (le_max_left _ _)
    linarith
  have hprox_top_eq : proximity (fun z ↦ f (z + c) / f z) ⊤ r =
      circleAverage (fun z ↦ Real.posLog ‖f (z + c) / f z‖) 0 r := by rw [proximity_top]
  rw [hprox_top_eq]
  calc circleAverage (fun z ↦ Real.posLog ‖f (z + c) / f z‖) 0 r
      ≤ circleAverage (fun z ↦ |P (z + c) - P z| + ∑ a ∈ S, G a z) 0 r :=
        circleAverage_mono_codiscreteWithin hr_pos.ne' hint_lhs (hint_P.add hint_sum) hpoint
    _ = circleAverage (fun z ↦ |P (z + c) - P z|) 0 r + ∑ a ∈ S, circleAverage (G a) 0 r := by
        rw [circleAverage_fun_add hint_P hint_sum, circleAverage_fun_sum hint_G]
    _ ≤ (2 * ‖c‖ / r) * (2 * characteristic f ⊤ (8 * r) + K) +
          (2 * ‖c‖ / r + 4 * (‖c‖ ^ α / α) * (2 ^ α / (1 - α)) * r ^ (-α)) *
            (2 * characteristic f ⊤ (8 * r) + K) := add_le_add hP_bd hG_bd
    _ = (4 * ‖c‖ / r + 4 * (‖c‖ ^ α / α) * (2 ^ α / (1 - α)) * r ^ (-α)) *
          (2 * characteristic f ⊤ (8 * r) + K) := by ring
    _ ≤ (4 * ‖c‖ + 4 * (‖c‖ ^ α / α) * (2 ^ α / (1 - α))) * r ^ (-α) *
          (2 * characteristic f ⊤ (8 * r) + K) := by
        refine mul_le_mul_of_nonneg_right ?_ hTK_nn
        have h4c : 4 * ‖c‖ / r ≤ 4 * ‖c‖ * r ^ (-α) := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
        linarith

private lemma isBigO_proximity_shift_div_rpow_of_pqOrder_one_one_aux
    {f : ℂ → ℂ} (hf : Meromorphic f) (hfin : pqOrder 1 1 f < ⊤) (c : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    (fun r ↦ proximity (fun z ↦ f (z + c) / f z) ⊤ r) =O[atTop]
      fun r ↦ r ^ ((pqOrder 1 1 f).toReal - 1 + ε) := by
  by_cases hzero : f =ᶠ[codiscrete ℂ] 0
  · refine Asymptotics.isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hdiv : (fun z ↦ f (z + c) / f z) =ᶠ[codiscrete ℂ] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hzero] with z hz; simp [hz]
    rw [proximity_congr_codiscrete hdiv hr.ne', proximity_const, norm_zero, Real.posLog_zero,
      norm_zero, zero_mul]
  · have hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤ := fun u hu ↦
      hzero ((Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf).mp ⟨u, hu⟩)
    set ρ : ℝ := (pqOrder 1 1 f).toReal
    have hρ_nn : 0 ≤ ρ := ENNReal.toReal_nonneg
    set δ : ℝ := min (ε / 4) (1 / 4)
    have hδ₀ : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ₁ : δ ≤ 1 / 4 := min_le_right _ _
    have hδε : δ ≤ ε / 4 := min_le_left _ _
    set α : ℝ := 1 - δ
    have hα₀ : 0 < α := by dsimp [α]; linarith
    have hα₁ : α < 1 := by dsimp [α]; linarith
    set σ : ℝ := ρ + ε / 4
    have hlt_σ : pqOrder 1 1 f < ENNReal.ofReal σ := by
      have hρ_eq : pqOrder 1 1 f = ENNReal.ofReal ρ := (ENNReal.ofReal_toReal hfin.ne).symm
      rw [hρ_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [σ]; linarith)).mpr (by dsimp [σ]; linarith)
    have hev_T : ∀ᶠ r : ℝ in atTop, characteristic f ⊤ (8 * r) ≤ 8 ^ σ * r ^ σ := by
      have hbase := (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 8)).eventually
        (eventually_characteristic_le_iteratedExp_of_pqOrder_lt hlt_σ)
      filter_upwards [eventually_gt_atTop (0 : ℝ), hbase] with r hr hle
      dsimp only [id] at hle
      have h8r : 0 < 8 * r := by positivity
      rw [Real.iteratedExp_one, Real.iteratedLog_one, mul_comm σ _,
        ← Real.rpow_def_of_pos h8r, Real.mul_rpow (by norm_num) hr.le] at hle
      exact hle
    set C₀ : ℝ := 4 * ‖c‖ + 4 * (‖c‖ ^ α / α) * (2 ^ α / (1 - α))
    set K : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    have hC₀_nn : 0 ≤ C₀ := by
      have h1α : 0 < 1 - α := sub_pos.mpr hα₁
      positivity
    have hK_nn : 0 ≤ K := (abs_nonneg _).trans (le_max_left _ _)
    refine Asymptotics.isBigO_iff.mpr ⟨2 * C₀ * 8 ^ σ + C₀ * K, ?_⟩
    filter_upwards [eventually_ge_atTop (max 1 (‖c‖ + 1)), hev_T] with r hr hTr
    have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hprox := proximity_shift_div_le_rpow_of_ne_top hf hntop c hα₀ hα₁ hr
    have h1 : C₀ * r ^ (-α) * (2 * characteristic f ⊤ (8 * r) + K) ≤
        2 * C₀ * 8 ^ σ * r ^ (σ - α) + C₀ * K * r ^ (-α) := by
      have hrα_nn : 0 ≤ r ^ (-α) := Real.rpow_nonneg hr_pos.le _
      have hstep : C₀ * r ^ (-α) * (2 * characteristic f ⊤ (8 * r) + K) ≤
          C₀ * r ^ (-α) * (2 * (8 ^ σ * r ^ σ) + K) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₀_nn hrα_nn)
      have hradd : r ^ (-α) * r ^ σ = r ^ (σ - α) := by
        rw [← Real.rpow_add hr_pos]; ring_nf
      calc C₀ * r ^ (-α) * (2 * characteristic f ⊤ (8 * r) + K)
          ≤ C₀ * r ^ (-α) * (2 * (8 ^ σ * r ^ σ) + K) := hstep
        _ = 2 * C₀ * 8 ^ σ * (r ^ (-α) * r ^ σ) + C₀ * K * r ^ (-α) := by ring
        _ = 2 * C₀ * 8 ^ σ * r ^ (σ - α) + C₀ * K * r ^ (-α) := by rw [hradd]
    have hexp₁ : r ^ (σ - α) ≤ r ^ (ρ - 1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by dsimp [σ, α]; linarith)
    have hexp₂ : r ^ (-α) ≤ r ^ (ρ - 1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by dsimp [α]; linarith)
    have hprox_nn : 0 ≤ proximity (fun z ↦ f (z + c) / f z) ⊤ r :=
      proximity_nonneg (f := fun z ↦ f (z + c) / f z) (a := ⊤) r
    have hrpow_nn : 0 ≤ r ^ (ρ - 1 + ε) := Real.rpow_nonneg hr_pos.le _
    rw [Real.norm_of_nonneg hprox_nn, Real.norm_of_nonneg hrpow_nn]
    have hcomb : 2 * C₀ * 8 ^ σ * r ^ (σ - α) + C₀ * K * r ^ (-α) ≤
        (2 * C₀ * 8 ^ σ + C₀ * K) * r ^ (ρ - 1 + ε) := by
      have hc1 : 0 ≤ 2 * C₀ * 8 ^ σ := by positivity
      have hc2 : 0 ≤ C₀ * K := mul_nonneg hC₀_nn hK_nn
      nlinarith
    exact hprox.trans (h1.trans hcomb)

/-- **Difference-lemma proximity bound at `(1, 1)`-order**: for any meromorphic
function `f : ℂ → ℂ` of finite classical order (`pqOrder 1 1 f < ⊤`), any shifts
`ξ₁ ξ₂ : ℂ`, and any `ε > 0`, `proximity (fun z ↦ f (z + ξ₁) / f (z + ξ₂)) ⊤` is
`O(r ^ ((pqOrder 1 1 f).toReal - 1 + ε))` as `r → +∞`. -/
theorem isBigO_proximity_shift_div_rpow_of_pqOrder_one_one {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfin : pqOrder 1 1 f < ⊤) (ξ₁ ξ₂ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    (fun r ↦ proximity (fun z ↦ f (z + ξ₁) / f (z + ξ₂)) ⊤ r) =O[atTop]
      fun r ↦ r ^ ((pqOrder 1 1 f).toReal - 1 + ε) := by
  let g : ℂ → ℂ := fun z ↦ f (z + ξ₂)
  have hg : Meromorphic g := Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  have hord : pqOrder 1 1 g = pqOrder 1 1 f := pqOrder_shift 1 1 le_rfl le_rfl hf ξ₂
  have hfin_g : pqOrder 1 1 g < ⊤ := hord ▸ hfin
  have heq : (fun z ↦ f (z + ξ₁) / f (z + ξ₂)) = fun z ↦ g (z + (ξ₁ - ξ₂)) / g z := by
    ext z; simp only [g, add_assoc, sub_add_cancel]
  rw [heq, ← hord]
  exact isBigO_proximity_shift_div_rpow_of_pqOrder_one_one_aux hg hfin_g (ξ₁ - ξ₂) hε

private lemma proximity_shift_div_le_mul_characteristic {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ) :
    ∃ A K : ℝ, 0 ≤ A ∧ 0 ≤ K ∧ ∀ᶠ r : ℝ in atTop,
      proximity (fun z ↦ f (z + c) / f z) ⊤ r ≤ A * characteristic f ⊤ (4 * r) + K := by
  set K₀ : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  have hK₀_nn : 0 ≤ K₀ := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨8 * ‖c‖ + 20, (4 * ‖c‖ + 10) * K₀, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (2 * ‖c‖ + 1))] with r hr
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have h2cr : 2 * ‖c‖ + 1 ≤ r := (le_max_right _ _).trans hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  obtain ⟨R, hR_Ioo, hR_sph⟩ :=
    exists_radius_no_divisor_on_sphere hf (by linarith : 0 < 2 * r) (by linarith : 2 * r < 3 * r)
  have hR_gt : 2 * r < R := hR_Ioo.1
  have hR_lt : R < 3 * r := hR_Ioo.2
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hbase := proximity_shift_div_le hf hr_pos (by linarith) hR_sph
  have hT_mono : characteristic f ⊤ R ≤ characteristic f ⊤ (4 * r) :=
    characteristic_monotoneOn hf (mem_Ioi.mpr hR_pos) (mem_Ioi.mpr (by linarith)) (by linarith)
  have hprox_top : proximity f ⊤ R ≤ characteristic f ⊤ R := by
    have hN : 0 ≤ logCounting f ⊤ R := logCounting_nonneg hR1
    change proximity f ⊤ R ≤ proximity f ⊤ R + logCounting f ⊤ R; linarith
  have hprox_zero : proximity f 0 R ≤ characteristic f ⊤ R + K₀ := by
    have hN : 0 ≤ logCounting f⁻¹ ⊤ R := logCounting_nonneg hR1
    have hinv : characteristic f⁻¹ ⊤ R ≤ characteristic f ⊤ R + K₀ := by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := R))).1]
    rw [← proximity_inv]
    have : proximity f⁻¹ ⊤ R ≤ proximity f⁻¹ ⊤ R + logCounting f⁻¹ ⊤ R := by linarith
    exact this.trans hinv
  have hterm1 : (2 * ‖c‖ / (R - r - ‖c‖)) * (proximity f ⊤ R + proximity f 0 R) ≤
      (4 * ‖c‖) * (2 * characteristic f ⊤ (4 * r) + K₀) := by
    have hden : r / 2 ≤ R - r - ‖c‖ := by linarith
    have hcoeff : 2 * ‖c‖ / (R - r - ‖c‖) ≤ 4 * ‖c‖ := by
      calc 2 * ‖c‖ / (R - r - ‖c‖) ≤ 2 * ‖c‖ / (r / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 4 * ‖c‖ / r := by ring
        _ ≤ 4 * ‖c‖ := div_le_self (by positivity) hr1
    have hsum_nn : 0 ≤ proximity f ⊤ R + proximity f 0 R :=
      add_nonneg (proximity_nonneg (f := f) (a := ⊤) R) (proximity_nonneg (f := f) (a := 0) R)
    exact mul_le_mul hcoeff (by linarith) hsum_nn (by positivity)
  have hn_top : unintegratedCounting f R ≤ 4 * characteristic f ⊤ (4 * r) := by
    have h1 := unintegratedCounting_le_mul_logCounting_sub f hR_pos (by linarith : R < 4 * r)
    have hN_nn : 0 ≤ logCounting f ⊤ R := logCounting_nonneg hR1
    have hNT : logCounting f ⊤ (4 * r) ≤ characteristic f ⊤ (4 * r) := by
      have hm : 0 ≤ proximity f ⊤ (4 * r) := proximity_nonneg (f := f) (a := ⊤) (4 * r)
      change logCounting f ⊤ (4 * r) ≤ proximity f ⊤ (4 * r) + logCounting f ⊤ (4 * r); linarith
    have hfrac : (4 * r) / (4 * r - R) ≤ 4 := by
      calc (4 * r) / (4 * r - R) ≤ (4 * r) / r :=
            div_le_div_of_nonneg_left (by positivity) hr_pos (by linarith)
        _ = 4 := by field_simp [hr_pos.ne']
    have hdiff_nn : 0 ≤ logCounting f ⊤ (4 * r) - logCounting f ⊤ R :=
      sub_nonneg.mpr (logCounting_monotoneOn (mem_Ioi.mpr hR_pos) (mem_Ioi.mpr (by linarith))
        (by linarith))
    have hdiff_le : logCounting f ⊤ (4 * r) - logCounting f ⊤ R ≤ characteristic f ⊤ (4 * r) := by
      linarith
    exact h1.trans ((mul_le_mul hfrac hdiff_le hdiff_nn zero_le_four).trans (by linarith))
  have hn_zero : unintegratedCounting f⁻¹ R ≤ 4 * (characteristic f ⊤ (4 * r) + K₀) := by
    have h1 := unintegratedCounting_le_mul_logCounting_sub f⁻¹ hR_pos (by linarith : R < 4 * r)
    have hN_nn : 0 ≤ logCounting f⁻¹ ⊤ R := logCounting_nonneg hR1
    have hNT : logCounting f⁻¹ ⊤ (4 * r) ≤ characteristic f⁻¹ ⊤ (4 * r) := by
      have hm : 0 ≤ proximity f⁻¹ ⊤ (4 * r) := proximity_nonneg (f := f⁻¹) (a := ⊤) (4 * r)
      change logCounting f⁻¹ ⊤ (4 * r) ≤ proximity f⁻¹ ⊤ (4 * r) + logCounting f⁻¹ ⊤ (4 * r)
      linarith
    have hinv : characteristic f⁻¹ ⊤ (4 * r) ≤ characteristic f ⊤ (4 * r) + K₀ := by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := 4 * r))).1]
    have hfrac : (4 * r) / (4 * r - R) ≤ 4 := by
      calc (4 * r) / (4 * r - R) ≤ (4 * r) / r :=
            div_le_div_of_nonneg_left (by positivity) hr_pos (by linarith)
        _ = 4 := by field_simp [hr_pos.ne']
    have hdiff_nn : 0 ≤ logCounting f⁻¹ ⊤ (4 * r) - logCounting f⁻¹ ⊤ R :=
      sub_nonneg.mpr (logCounting_monotoneOn (mem_Ioi.mpr hR_pos) (mem_Ioi.mpr (by linarith))
        (by linarith))
    have hdiff_le :
        logCounting f⁻¹ ⊤ (4 * r) - logCounting f⁻¹ ⊤ R ≤ characteristic f ⊤ (4 * r) + K₀ := by
      linarith
    exact h1.trans (mul_le_mul hfrac hdiff_le hdiff_nn zero_le_four)
  have hcoeff2 : (R - r + ‖c‖) / r ≤ 5 / 2 := by
    rw [div_le_iff₀ hr_pos]; linarith
  have hn_nn : 0 ≤ unintegratedCounting f R + unintegratedCounting f⁻¹ R :=
    add_nonneg (unintegratedCounting_nonneg f R) (unintegratedCounting_nonneg f⁻¹ R)
  have hterm2 : ((R - r + ‖c‖) / r) * (unintegratedCounting f R + unintegratedCounting f⁻¹ R) ≤
      (5 / 2) * (4 * (2 * characteristic f ⊤ (4 * r) + K₀)) :=
    mul_le_mul hcoeff2 (by linarith) hn_nn (by norm_num)
  linarith

private lemma isBigO_proximity_shift_div_iteratedExp_of_pqOrder_aux
    {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfin : pqOrder p q f < ⊤) (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    (fun r ↦ proximity (fun z ↦ f (z + c) / f z) ⊤ r) =O[atTop]
      fun r ↦ Real.iteratedExp (p - 1)
        ((Real.iteratedLog (q - 1) r) ^ ((pqOrder p q f).toReal + ε)) := by
  obtain ⟨A, K, hA, hK, hprox⟩ := proximity_shift_div_le_mul_characteristic hf c
  set ρ : ℝ := (pqOrder p q f).toReal
  have hρ_nn : 0 ≤ ρ := ENNReal.toReal_nonneg
  set σ : ℝ := ρ + ε / 2
  have hlt_σ : pqOrder p q f < ENNReal.ofReal σ := by
    have hρ_eq : pqOrder p q f = ENNReal.ofReal ρ := (ENNReal.ofReal_toReal hfin.ne).symm
    rw [hρ_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [σ]; linarith)).mpr (by dsimp [σ]; linarith)
  have hT_bd : ∀ᶠ r : ℝ in atTop,
      characteristic f ⊤ (4 * r) ≤
        Real.iteratedExp (p - 1) ((Real.iteratedLog (q - 1) (4 * r)) ^ σ) :=
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).eventually
      (eventually_characteristic_le_iteratedExp_rpow_of_pqOrder_lt (by omega) (by omega) hlt_σ)
  have hratio :
      Tendsto (fun r : ℝ ↦ Real.iteratedLog (q - 1) (4 * r) / Real.iteratedLog (q - 1) r)
        atTop (𝓝 1) :=
    Real.tendsto_iteratedLog_const_mul_div (q - 1) (by omega) (by norm_num)
  have hlog4_pos : ∀ᶠ r : ℝ in atTop, 0 < Real.iteratedLog (q - 1) (4 * r) :=
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).eventually
      ((Real.tendsto_iteratedLog_atTop (q - 1)).eventually_gt_atTop 0)
  have hpow_atTop : Tendsto (fun r : ℝ ↦ (Real.iteratedLog (q - 1) r) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ε / 2)).comp (Real.tendsto_iteratedLog_atTop (q - 1))
  have hexp_ge_one : ∀ᶠ r : ℝ in atTop,
      1 ≤ Real.iteratedExp (p - 1) ((Real.iteratedLog (q - 1) r) ^ (ρ + ε)) := by
    filter_upwards [(Real.tendsto_iteratedLog_atTop (q - 1)).eventually_ge_atTop 1] with r hr1
    have hpow1 : 1 ≤ (Real.iteratedLog (q - 1) r) ^ (ρ + ε) :=
      Real.one_le_rpow hr1 (by linarith)
    exact (Real.one_le_iteratedExp_one (p - 1)).trans
      ((Real.strictMono_iteratedExp (p - 1)).monotone hpow1)
  refine Asymptotics.isBigO_iff.mpr ⟨A + K, ?_⟩
  filter_upwards [hprox, hT_bd, (Real.tendsto_iteratedLog_atTop (q - 1)).eventually_gt_atTop 0,
    hlog4_pos, hratio.eventually_le_const (by norm_num : (1 : ℝ) < 2),
    hpow_atTop.eventually_ge_atTop (2 ^ σ), hexp_ge_one] with
    r hr_prox hr_T hr_log_pos hr_log4_pos hr_ratio hr_pow hr_one
  have hr_log_nn : 0 ≤ Real.iteratedLog (q - 1) r := hr_log_pos.le
  have hlog4_le : Real.iteratedLog (q - 1) (4 * r) ≤ 2 * Real.iteratedLog (q - 1) r :=
    (div_le_iff₀ hr_log_pos).mp hr_ratio
  have hlog4_nn : 0 ≤ Real.iteratedLog (q - 1) (4 * r) := hr_log4_pos.le
  have hrpow_le : (Real.iteratedLog (q - 1) (4 * r)) ^ σ ≤
      (Real.iteratedLog (q - 1) r) ^ (ρ + ε) := by
    calc (Real.iteratedLog (q - 1) (4 * r)) ^ σ
        ≤ (2 * Real.iteratedLog (q - 1) r) ^ σ :=
          Real.rpow_le_rpow hlog4_nn hlog4_le (by dsimp [σ]; linarith)
      _ = 2 ^ σ * (Real.iteratedLog (q - 1) r) ^ σ := Real.mul_rpow zero_le_two hr_log_nn
      _ ≤ (Real.iteratedLog (q - 1) r) ^ (ε / 2) * (Real.iteratedLog (q - 1) r) ^ σ :=
          mul_le_mul_of_nonneg_right hr_pow (Real.rpow_nonneg hr_log_nn _)
      _ = (Real.iteratedLog (q - 1) r) ^ (ρ + ε) := by
          rw [← Real.rpow_add hr_log_pos]; dsimp [σ]; ring_nf
  have hiter_le : Real.iteratedExp (p - 1) ((Real.iteratedLog (q - 1) (4 * r)) ^ σ) ≤
      Real.iteratedExp (p - 1) ((Real.iteratedLog (q - 1) r) ^ (ρ + ε)) :=
    (Real.strictMono_iteratedExp (p - 1)).monotone hrpow_le
  have hprox_nn : 0 ≤ proximity (fun z ↦ f (z + c) / f z) ⊤ r :=
    proximity_nonneg (f := fun z ↦ f (z + c) / f z) (a := ⊤) r
  rw [Real.norm_of_nonneg hprox_nn, Real.norm_of_nonneg (zero_le_one.trans hr_one)]
  nlinarith

/-- **Difference-lemma proximity bound for higher `(p, q)`-orders (`p ≥ q ≥ 2`)**:
for any meromorphic function `f : ℂ → ℂ` with `pqOrder p q f < ⊤`, any shifts `ξ₁ ξ₂ : ℂ`, and any
`ε > 0`, `proximity (fun z ↦ f (z + ξ₁) / f (z + ξ₂)) ⊤` is
`O(Real.iteratedExp (p - 1) ((Real.iteratedLog (q - 1) r) ^ ((pqOrder p q f).toReal + ε)))`
as `r → +∞`. -/
theorem isBigO_proximity_shift_div_iteratedExp_of_pqOrder {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {f : ℂ → ℂ} (hf : Meromorphic f) (hfin : pqOrder p q f < ⊤) (ξ₁ ξ₂ : ℂ) {ε : ℝ}
    (hε : 0 < ε) :
    (fun r ↦ proximity (fun z ↦ f (z + ξ₁) / f (z + ξ₂)) ⊤ r) =O[atTop]
      fun r ↦ Real.iteratedExp (p - 1)
        ((Real.iteratedLog (q - 1) r) ^ ((pqOrder p q f).toReal + ε)) := by
  let g : ℂ → ℂ := fun z ↦ f (z + ξ₂)
  have hg : Meromorphic g := Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  have hord : pqOrder p q g = pqOrder p q f := pqOrder_shift p q (by omega) (by omega) hf ξ₂
  have hfin_g : pqOrder p q g < ⊤ := hord ▸ hfin
  have heq : (fun z ↦ f (z + ξ₁) / f (z + ξ₂)) = fun z ↦ g (z + (ξ₁ - ξ₂)) / g z := by
    ext z; simp only [g, add_assoc, sub_add_cancel]
  rw [heq, ← hord]
  exact isBigO_proximity_shift_div_iteratedExp_of_pqOrder_aux hp hq hg hfin_g (ξ₁ - ξ₂) hε

end ShiftProximityPQ

end ValueDistribution
